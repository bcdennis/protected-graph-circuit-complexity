/-
  FcKernel/R34_E2Collapse.lean
  Formalization of Round-3 Result 6 (`BASE_E2_COLLAPSE`):
  Global Excess-Fanout `E = 2` Formula-Collapse / Pigeonhole Theorem.

  For ANY Boolean function `f` supported on `n ≥ 5` essential variables such that every
  single-variable restriction `f|_{v=b}` (all `2n` cofactors) still depends on all `n - 1`
  remaining variables:
    `FcLB f (n + 2)`.

  Zero sorry, zero admit, zero axiom, zero native_decide.
-/

import FcKernel.R34_CascadeThreshold

namespace FcKernel

open Classical

/-! ### Section 1: Minimum-Circuit Non-Output Fanout & GatePath Severing Helpers -/

/-- In any minimum circuit `C` for `f`, every gate `u < C.size` with `C.out.wire ≠ .gate u`
    must have `1 ≤ fanout C (.gate u)` (proved in 10 lines via `deletedUnder_lb` under `∅`). -/
theorem min_non_out_gate_fanout_pos {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {u : Nat} (hu : u < C.size) (hne : C.out.wire ≠ .gate u) :
    1 ≤ fanout C (.gate u) := by
  let σ0 : α → Option Bool := fun _ => none
  have hres : restrictPartial f σ0 = f := by
    funext env
    have hap : applyPartial σ0 env = env := by funext y; rfl
    simp [restrictPartial, hap]
  have hlb : FcLB (restrictPartial f σ0) C.size := by
    rw [hres]; exact hmin.2.2
  have hdel := deletedUnder_lb hmin.1 hmin.2.1 σ0 hlb
  have hdel0 : countTrue (deletedUnder C σ0) C.size = 0 := by omega
  have hdu_false : deletedUnder C σ0 u = false := by
    cases hdu : deletedUnder C σ0 u
    · rfl
    · have hge : 1 ≤ countTrue (deletedUnder C σ0) C.size := by
        have h := sumNat_ge_of_elem (f := fun i => if deletedUnder C σ0 i = true then 1 else 0) hu
        rw [sumNat_eq_countTrue] at h
        simp [hdu] at h; omega
      omega
  have hreach : ReachesOutAfter C σ0 u := by
    simp only [deletedUnder, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hdu_false
    exact hdu_false.2
  cases hreach with
  | direct _ _ ho => exact (hne ho).elim
  | step _ hv _ _ huse _ => exact fanout_pos_of_uses hv huse

/-- If a variable `x` only enters gate `g`, every gate along `GatePath C g t` (strictly below `t`)
    has `fanout ≤ 1`, `C.out.wire` is neither `.var x` nor any gate strictly below `t` on the path,
    and `t` becomes constant under `σ`, then `restrictPartial C.eval σ` does not depend on `x`! -/
private theorem not_dependsOn_of_gatePath_const {α : Type} [DecidableEq α]
    {C : Circuit α} (hwf : C.WellFormed)
    (hfo_g : ∀ u < C.size, fanout C (.gate u) ≤ 1)
    {x : α} {g t : Nat} (σ : α → Option Bool)
    (honly_x : ∀ u < C.size, (C.gate u).usesWire (.var x) → u = g)
    (hno_out_x : C.out.wire ≠ .var x)
    (hno_out_lt : ∀ u < C.size, GatePath C g u → u < t → C.out.wire ≠ .gate u)
    (ht_lt : t < C.size) (hpath : GatePath C g t)
    (hconst_t : constUnder C σ t = true) :
    ¬ DependsOn (restrictPartial C.eval σ) x := by
  -- Every gate `u` along `GatePath C g t` with `u < t` has a UNIQUE consumer `v` which STILL satisfies `GatePath C v t`!
  have hpath_step_unique : ∀ u < C.size, GatePath C g u → u < t →
      ∀ v < C.size, (C.gate v).usesWire (.gate u) → GatePath C v t := by
    intro u hu hgu hut v hv hv_use
    have hgu_t : GatePath C u t := by
      -- Since `GatePath C g u` and `GatePath C g t`, linearity gives `GatePath C u t ∨ GatePath C t u`.
      have hlin := gatePath_linear hfo_g (C.size - g) g u t rfl (Nat.lt_of_le_of_lt hgu.le hu) hu ht_lt hgu hpath
      rcases hlin with h1 | h2
      · exact h1
      · have := h2.le; omega
    cases hgu_t with
    | refl _ => omega
    | step huw huse_w hwt =>
      have hw_lt : _ < C.size := Nat.lt_of_le_of_lt hwt.le ht_lt
      have hvw : v = _ := unique_consumer_of_fanout_le_one (hfo_g u hu) hv hw_lt hv_use huse_w
      subst hvw; exact hwt
  rw [constUnder_iff] at hconst_t
  rcases hconst_t with ⟨bt, hbt⟩
  rintro ⟨env, hne⟩
  let e0 := applyPartial σ (update env x false)
  let e1 := applyPartial σ (update env x true)
  -- Every gate `u < C.size` that is NOT strictly on the path (`¬ (GatePath C g u ∧ u < t)`) evaluates identically under `e0, e1`!
  have hgate_eq : ∀ u < C.size, ¬ (GatePath C g u ∧ u < t) → C.evalGate e0 u = C.evalGate e1 u := by
    intro u
    induction u using Nat.strongRecOn with
    | _ u ih =>
      intro hu hnot
      by_cases hut : u = t
      · subst hut
        exact (hbt (update env x false)).trans (hbt (update env x true)).symm
      · rw [Circuit.evalGate_eq hwf e0 hu, Circuit.evalGate_eq hwf e1 hu]
        have ⟨hl, hr⟩ := hwf.1 u hu
        have hW : ∀ w : Wire α, w.lt u → (C.gate u).usesWire w → C.evalWire e0 w = C.evalWire e1 w := by
          intro w hw huse_w
          cases w with
          | const _ => rfl
          | var y =>
            have hyx : y ≠ x := by
              intro heq; subst heq
              have hug : u = g := honly_x u hu huse_w
              subst hug
              have hle := hpath.le
              exact hnot ⟨GatePath.refl u, by omega⟩
            simp [Circuit.evalWire, e0, e1, applyPartial, update_other env hyx]
          | gate j =>
            have hj : j < u := hw
            have hjC : j < C.size := Nat.lt_trans hj hu
            have hnot_j : ¬ (GatePath C g j ∧ j < t) := by
              rintro ⟨hgj, hjt⟩
              have hut' : GatePath C u t := hpath_step_unique j hjC hgj hjt u hu huse_w
              have hgu' : GatePath C g u := hgj.trans (GatePath.step hj huse_w (GatePath.refl u))
              have hle := hut'.le
              exact hnot ⟨hgu', by omega⟩
            exact ih j hj hjC hnot_j
        simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr (Or.inr rfl)]
  apply hne
  simp only [restrictPartial, Circuit.eval, Circuit.evalLit]
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const _ => rfl
  | var y =>
    have hyx : y ≠ x := fun e => hno_out_x (by rw [ho, e])
    simp [Circuit.evalWire, applyPartial, update_other env hyx]
  | gate j =>
    rw [ho] at hwf2
    have hnot_j : ¬ (GatePath C g j ∧ j < t) := fun ⟨hgj, hjt⟩ => hno_out_lt j hwf2 hgj hjt ho
    simp only [Circuit.evalWire]
    exact congrArg (fun v => xor v C.out.neg) (hgate_eq j hwf2 hnot_j)

/-! ### Section 2: Formula Cone `{x, y}` Slot Counting -/

/-- Total `{x, y}` variable-input slots inside the cone of gate `u` (`{v < C.size | GatePath C v u}`). -/
private noncomputable def coneXYSlots {α : Type} [DecidableEq α] (C : Circuit α) (x y : α) (u : Nat) : Nat :=
  sumNat (fun v => if decide (GatePath C v u) then
    slotUses (C.gate v) (.var x) + slotUses (C.gate v) (.var y) else 0) C.size

/-- In a formula (`∀ g < C.size, fanout C (.gate g) ≤ 1`) with distinct gate inputs,
    every gate `u < C.size` whose cone uses ONLY variables `{x, y}` (no constants, no other variables)
    satisfies `2 ≤ coneXYSlots C x y u`! -/
private theorem two_le_coneXYSlots_of_only_xy {α : Type} [DecidableEq α]
    {C : Circuit α} {f : BoolFn α} (hmin : IsMinCircuit C f)
    {x y : α} :
    ∀ u < C.size,
      (∀ v < C.size, GatePath C v u → ∀ z, (C.gate v).usesWire (.var z) → z = x ∨ z = y) →
      2 ≤ coneXYSlots C x y u := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro hu honly
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 u hu
    have hdis := min_distinct_inputs hmin hu
    let wSlots (v : Nat) : Nat := slotUses (C.gate v) (.var x) + slotUses (C.gate v) (.var y)
    cases hlw : (C.gate u).lhs.wire with
    | const b => exact (min_no_const_lhs hmin hu b hlw).elim
    | var a =>
      have ha : a = x ∨ a = y := honly u hu (GatePath.refl u) a (Or.inl hlw)
      cases hrw : (C.gate u).rhs.wire with
      | const b => exact (min_no_const_rhs hmin hu b hrw).elim
      | var b =>
        have hb : b = x ∨ b = y := honly u hu (GatePath.refl u) b (Or.inr hrw)
        have hab : a ≠ b := fun e => hdis (by rw [hlw, hrw, e])
        have hu_ge2 : 2 ≤ wSlots u := by
          dsimp only [wSlots, slotUses]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [hlw, hrw, hab, Ne.symm hab]
          · simp [hlw, hrw, hab, Ne.symm hab]
          · exact (hab rfl).elim
        have h1 := sumNat_ge_of_elem
          (f := fun v => if decide (GatePath C v u) then wSlots v else 0) hu
        simp only [GatePath.refl u, decide_true, ite_true] at h1
        exact Nat.le_trans hu_ge2 h1
      | gate k =>
        have hk_lt : k < u := by rw [hrw] at hr_lt; exact hr_lt
        have hkC : k < C.size := Nat.lt_trans hk_lt hu
        have hih_k : 2 ≤ coneXYSlots C x y k := ih k hk_lt hkC (fun v hv hvk z hz =>
          honly v hv (hvk.trans (GatePath.step hk_lt (Or.inr hrw) (GatePath.refl u))) z hz)
        have hle : coneXYSlots C x y k ≤ coneXYSlots C x y u := by
          unfold coneXYSlots
          apply sumNat_le; intro v _
          by_cases hvk : GatePath C v k
          · have hvu : GatePath C v u := hvk.trans (GatePath.step hk_lt (Or.inr hrw) (GatePath.refl u))
            simp [hvk, hvu]
          · simp [hvk]
        exact Nat.le_trans hih_k hle
    | gate j =>
      have hj_lt : j < u := by rw [hlw] at hl_lt; exact hl_lt
      have hjC : j < C.size := Nat.lt_trans hj_lt hu
      have hih_j : 2 ≤ coneXYSlots C x y j := ih j hj_lt hjC (fun v hv hvj z hz =>
        honly v hv (hvj.trans (GatePath.step hj_lt (Or.inl hlw) (GatePath.refl u))) z hz)
      have hle : coneXYSlots C x y j ≤ coneXYSlots C x y u := by
        unfold coneXYSlots
        apply sumNat_le; intro v _
        by_cases hvj : GatePath C v j
        · have hvu : GatePath C v u := hvj.trans (GatePath.step hj_lt (Or.inl hlw) (GatePath.refl u))
          simp [hvj, hvu]
        · simp [hvj]
      exact Nat.le_trans hih_j hle

/-! ### Section 3: Main Theorem — Round-3 Result 6 (`BASE_E2_COLLAPSE`) -/

/-- **Round-3 Result 6 (`BASE_E2_COLLAPSE`, Global Excess-Fanout `E = 2` Formula-Collapse / Pigeonhole):**
    Let `f` be ANY Boolean function whose exact set of essential variables is a nodup list `vars`
    of length `n ≥ 5`, such that ALL `2n` single-variable restrictions `restrictFn f v b` still
    depend on ALL `n - 1` remaining variables.
    Then `FcLB f (vars.length + 2)` holds unconditionally! -/
theorem base_e2_collapse_ge_n_plus_2 {α : Type} [DecidableEq α]
    {f : BoolFn α} {vars : List α}
    (hnd : vars.Nodup)
    (hlen : 5 ≤ vars.length)
    (hess : ∀ v ∈ vars, DependsOn f v)
    (hsupp : ∀ v, DependsOn f v → v ∈ vars)
    (hcof : ∀ v ∈ vars, ∀ b : Bool, ∀ w ∈ vars, w ≠ v → DependsOn (restrictFn f v b) w) :
    FcLB f (vars.length + 2) := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  -- Every `v ∈ vars` is essential with non-constant cofactor, so `1 ≤ fanout C (.var v)` and `0 < C.size`.
  have hex_other : ∀ v ∈ vars, ∃ w ∈ vars, w ≠ v := by
    intro v hv
    cases hvs : vars with
    | nil => simp [hvs] at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [hvs] at hlen
      | cons b tail =>
        rw [hvs, List.nodup_cons] at hnd
        by_cases hva : a = v
        · subst hva; exact ⟨b, by simp, fun e => hnd.1 (e ▸ List.mem_cons_self ..)⟩
        · exact ⟨a, by simp, hva⟩
  have hnc_cof : ∀ v ∈ vars, ∀ b : Bool, NonConst (restrictFn f v b) := by
    intro v hv b
    rcases hex_other v hv with ⟨w, hw, hwv⟩
    exact dependsOn_nonConst (hcof v hv b w hw hwv)
  have hfo_ge1 : ∀ v ∈ vars, 1 ≤ fanout C (.var v) := by
    intro v hv
    rcases essential_var_in_gate hmin.1 hmin.2.1 (hess v hv) ⟨false, hnc_cof v hv false⟩ with ⟨g, hg, huse⟩
    exact fanout_pos_of_uses hg huse
  have hpos : 0 < C.size := by
    cases hvs : vars with
    | nil => simp [hvs] at hlen
    | cons v _ =>
      have hv : v ∈ vars := by rw [hvs]; exact List.mem_cons_self ..
      rcases essential_var_in_gate hmin.1 hmin.2.1 (hess v hv) ⟨false, hnc_cof v hv false⟩ with ⟨g, hg, _⟩
      omega
  -- `C.out.wire` must be a gate `o < C.size` (cannot be `.const` or `.var` since `vars.length ≥ 5`).
  have hex_out : ∃ o, o < C.size ∧ C.out.wire = .gate o := by
    have hwf2 := hmin.1.2
    cases ho : C.out.wire with
    | const c =>
      cases hvs : vars with
      | nil => simp [hvs] at hlen
      | cons v _ =>
        have hv : v ∈ vars := by rw [hvs]; exact List.mem_cons_self ..
        rcases hess v hv with ⟨env, hne⟩
        exfalso; apply hne
        rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire]
    | var z =>
      -- Pick any `w ∈ vars` with `w ≠ z`
      have hex_w : ∃ w ∈ vars, w ≠ z := by
        cases hvs : vars with
        | nil => simp [hvs] at hlen
        | cons a rest =>
          cases rest with
          | nil => simp [hvs] at hlen
          | cons b tail =>
            rw [hvs, List.nodup_cons] at hnd
            by_cases haz : a = z
            · subst haz; exact ⟨b, by simp, fun e => hnd.1 (e ▸ List.mem_cons_self ..)⟩
            · exact ⟨a, by simp, haz⟩
      rcases hex_w with ⟨w, hw, hwz⟩
      rcases hess w hw with ⟨env, hne⟩
      exfalso; apply hne
      rw [← hmin.2.1]; simp [Circuit.eval, Circuit.evalLit, ho, Circuit.evalWire, update_other env (Ne.symm hwz)]
    | gate o =>
      rw [ho] at hwf2
      exact ⟨o, hwf2, rfl⟩
  rcases hex_out with ⟨o, ho_lt, ho_eq⟩
  -- Step 1: Gate 0 has two distinct variables `x ≠ y ∈ vars`, BOTH forced to have `fanout ≥ 2`!
  rcases min_gate0_vars hmin hpos with ⟨x, y, hxy, hlx, hry⟩
  have hx_mem : x ∈ vars := hsupp x (min_var_in_gate_essential hmin hpos (Or.inl hlx))
  have hy_mem : y ∈ vars := hsupp y (min_var_in_gate_essential hmin hpos (Or.inr hry))
  have hfo_x_ge2 : 2 ≤ fanout C (.var x) :=
    gate0_fo_ge_two hmin hpos (Or.inl hlx) (Or.inr hry) rfl
      (hcof y hy_mem _ x hx_mem hxy)
  have hfo_y_ge2 : 2 ≤ fanout C (.var y) :=
    gate0_fo_ge_two hmin hpos (Or.inr hry) (Or.inl hlx) rfl
      (hcof x hx_mem _ y hy_mem hxy.symm)
  -- Step 2: Global wire counting (`E = 2`) forces exact equalities & formula collapse!
  -- Sum of variable fanouts is at least `vars.length + 2` (and strictly more if any excess beyond `x=2, y=2, z=1`).
  have hsum_v_decomp : (vars.map (fun v => fanout C (.var v))).sum =
      vars.length + (vars.map (fun v => fanout C (.var v) - 1)).sum := by
    have haux : ∀ L : List α, (∀ v ∈ L, 1 ≤ fanout C (.var v)) →
        (L.map (fun v => fanout C (.var v))).sum = L.length + (L.map (fun v => fanout C (.var v) - 1)).sum := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro h1
        have ha := h1 a (List.mem_cons_self ..)
        have hih := ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact haux vars hfo_ge1
  have hex_xy_ge2 : (fanout C (.var x) - 1) + (fanout C (.var y) - 1) ≤
      (vars.map (fun v => fanout C (.var v) - 1)).sum := by
    have haux : ∀ L : List α, L.Nodup → x ∈ L → y ∈ L →
        (fanout C (.var x) - 1) + (fanout C (.var y) - 1) ≤ (L.map (fun v => fanout C (.var v) - 1)).sum := by
      intro L; induction L with
      | nil => intro _ hx; simp at hx
      | cons a rest ih =>
        intro hndL hxL hyL
        rw [List.nodup_cons] at hndL
        rw [List.mem_cons] at hxL hyL
        simp only [List.map_cons, List.sum_cons]
        have hmem_le : ∀ z ∈ rest, fanout C (.var z) - 1 ≤ (rest.map (fun v => fanout C (.var v) - 1)).sum := by
          clear ih hndL hxL hyL
          intro z hz
          induction rest with
          | nil => simp at hz
          | cons b t iht =>
            rw [List.mem_cons] at hz
            simp only [List.map_cons, List.sum_cons]
            rcases hz with rfl | ht
            · omega
            · have := iht ht; omega
        rcases hxL with rfl | hx'
        · rcases hyL with rfl | hy'
          · exact (hxy rfl).elim
          · have := hmem_le y hy'; omega
        · rcases hyL with rfl | hy'
          · have := hmem_le x hx'; omega
          · have := ih hndL.2 hx' hy'; omega
    exact haux vars hnd hx_mem hy_mem
  -- Sum of gate fanouts is at least `C.size - 1`, and equals `(C.size - 1) + fo(o) + ∑_{u≠o} (fo(u) - 1)`.
  have hgate_ge1 : ∀ u < C.size, u ≠ o → 1 ≤ fanout C (.gate u) := fun u hu hne =>
    min_non_out_gate_fanout_pos hmin hu (by rw [ho_eq]; intro h; exact hne (Wire.gate.inj h).symm)
  have hsum_g_decomp : sumNat (fun u => fanout C (.gate u)) C.size =
      (C.size - 1) + fanout C (.gate o) +
      sumNat (fun u => if u = o then 0 else fanout C (.gate u) - 1) C.size := by
    have haux : ∀ n ≤ C.size,
        sumNat (fun u => fanout C (.gate u)) n =
        (if o < n then n - 1 else n) + (if o < n then fanout C (.gate o) else 0) +
        sumNat (fun u => if u = o then 0 else fanout C (.gate u) - 1) n := by
      intro n; induction n with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        simp only [sumNat, hih]
        by_cases hmo : m = o
        · subst hmo
          have h1 : ¬ (m < m) := Nat.lt_irrefl m
          have h2 : m < m + 1 := Nat.lt_succ_self m
          simp [h1, h2]; omega
        · have hm_ge1 := hgate_ge1 m (by omega) hmo
          by_cases hlt : o < m
          · have hlt' : o < m + 1 := by omega
            simp [hlt, hlt', hmo]; omega
          · have hlt' : ¬ (o < m + 1) := by omega
            simp [hlt, hlt', hmo]; omega
    have h := haux C.size (Nat.le_refl _)
    simp only [ho_lt, ite_true] at h
    exact h
  have htot_wc := total_fanout_le_two_size C vars hnd
  have hsz_eq : C.size = vars.length + 1 := by omega
  have hfo_x_eq : fanout C (.var x) = 2 := by omega
  have hfo_y_eq : fanout C (.var y) = 2 := by omega
  have hfo_o_eq : fanout C (.gate o) = 0 := by omega
  have hgate_excess_zero : sumNat (fun u => if u = o then 0 else fanout C (.gate u) - 1) C.size = 0 := by omega
  have hsum0 : ∀ (fn : Nat → Nat) (n : Nat), sumNat fn n = 0 → ∀ u < n, fn u = 0 := by
    intro fn n; induction n with
    | zero => intro _ u hu; omega
    | succ m ih =>
      intro h0 u hu; simp only [sumNat] at h0
      by_cases hum : u = m
      · subst hum; omega
      · exact ih (by omega) u (by omega)
  have hfo_g : ∀ u < C.size, fanout C (.gate u) ≤ 1 := by
    intro u hu
    by_cases huo : u = o
    · subst huo; omega
    · have h0 := hsum0 _ C.size hgate_excess_zero u hu
      simp [huo] at h0; omega
  have hfo_z_eq1 : ∀ z ∈ vars, z ≠ x → z ≠ y → fanout C (.var z) = 1 := by
    intro z hz hzx hzy
    have hmem_le : ∀ (L : List α) (q : α), q ∈ L →
        fanout C (.var q) - 1 ≤ (L.map (fun w => fanout C (.var w) - 1)).sum := by
      intro L; induction L with
      | nil => intro _ hq; simp at hq
      | cons c s ihs =>
        intro q hq; rw [List.mem_cons] at hq; simp only [List.map_cons, List.sum_cons]
        rcases hq with rfl | hs
        · omega
        · have := ihs q hs; omega
    have hpair_le : ∀ (L : List α), L.Nodup → ∀ {u v : α}, u ≠ v → u ∈ L → v ∈ L →
        (fanout C (.var u) - 1) + (fanout C (.var v) - 1) ≤
        (L.map (fun w => fanout C (.var w) - 1)).sum := by
      intro L; induction L with
      | nil => intro _ _ _ _ hu; simp at hu
      | cons b t iht =>
        intro hndL u v huv huR hvR
        rw [List.nodup_cons] at hndL
        rw [List.mem_cons] at huR hvR
        simp only [List.map_cons, List.sum_cons]
        rcases huR with rfl | hu'
        · rcases hvR with rfl | hv'
          · exact (huv rfl).elim
          · have := hmem_le t v hv'; omega
        · rcases hvR with rfl | hv'
          · have := hmem_le t u hu'; omega
          · have := iht hndL.2 huv hu' hv'; omega
    have hex_z : (fanout C (.var x) - 1) + (fanout C (.var y) - 1) + (fanout C (.var z) - 1) ≤
        (vars.map (fun v => fanout C (.var v) - 1)).sum := by
      have haux : ∀ L : List α, L.Nodup → x ∈ L → y ∈ L → z ∈ L →
          (fanout C (.var x) - 1) + (fanout C (.var y) - 1) + (fanout C (.var z) - 1) ≤
          (L.map (fun v => fanout C (.var v) - 1)).sum := by
        intro L; induction L with
        | nil => intro _ hx; simp at hx
        | cons a rest ih =>
          intro hndL hxL hyL hzL
          rw [List.nodup_cons] at hndL
          rw [List.mem_cons] at hxL hyL hzL
          simp only [List.map_cons, List.sum_cons]
          rcases hxL with rfl | hx'
          · rcases hyL with rfl | hy'
            · exact (hxy rfl).elim
            · rcases hzL with rfl | hz'
              · exact (hzx rfl).elim
              · have := hpair_le rest hndL.2 (Ne.symm hzy) hy' hz'; omega
          · rcases hyL with rfl | hy'
            · rcases hzL with rfl | hz'
              · exact (hzy rfl).elim
              · have := hpair_le rest hndL.2 (Ne.symm hzx) hx' hz'; omega
            · rcases hzL with rfl | hz'
              · have := hpair_le rest hndL.2 hxy hx' hy'; omega
              · have := ih hndL.2 hx' hy' hz'; omega
      exact haux vars hnd hx_mem hy_mem hz
    have h1 := hfo_ge1 z hz
    omega
  -- Step 3: Let `B := vars.filter (fun z => decide (z ≠ x ∧ z ≠ y))`. Then `B.Nodup` and `B.length ≥ 3`!
  let pB : α → Bool := fun z => decide (z ≠ x ∧ z ≠ y)
  let B : List α := vars.filter pB
  have hnd_B : B.Nodup := by
    have haux : ∀ L : List α, L.Nodup → (L.filter pB).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a rest ih =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.filter_cons]
        split
        · rw [List.nodup_cons]
          exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
        · exact ih h.2
    exact haux vars hnd
  have hlen_B : 3 ≤ B.length := by
    have haux : ∀ L : List α, L.Nodup →
        L.length ≤ (L.filter pB).length +
                   (if x ∈ L then 1 else 0) + (if y ∈ L then 1 else 0) := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h; rw [List.nodup_cons] at h
        have hih := ih h.2
        simp only [List.length_cons, List.filter_cons, List.mem_cons]
        by_cases hax : a = x
        · subst hax
          have hp : pB a = false := by simp [pB]
          simp only [hp, Bool.false_eq_true, ite_false, true_or, ite_true, Ne.symm hxy, false_or]
          have hnx : ¬ (a ∈ rest) := h.1
          simp only [hnx, ite_false] at hih
          omega
        · by_cases hay : a = y
          · subst hay
            have hp : pB a = false := by simp [pB]
            simp only [hp, Bool.false_eq_true, ite_false, true_or, ite_true, hxy, false_or]
            have hny : ¬ (a ∈ rest) := h.1
            simp only [hny, ite_false] at hih
            omega
          · have hp : pB a = true := decide_eq_true_eq.mpr ⟨hax, hay⟩
            have hax' : x ≠ a := Ne.symm hax
            have hay' : y ≠ a := Ne.symm hay
            simp only [hp, ite_true, List.length_cons, hax', hay', false_or]
            omega
    have h := haux vars hnd
    simp only [hx_mem, hy_mem, ite_true] at h
    change 3 ≤ (vars.filter pB).length
    omega
  -- Step 4: Every `z ∈ B` enters a unique gate `g(z)` paired with a GATE sibling `u(z)`,
  -- and NO variable `z' ∈ B` lies in `Cone(u(z))`!
  have hz_struct : ∀ z ∈ B,
      ∃ g u : Nat, g < C.size ∧ u < g ∧
        (C.gate g).usesWire (.var z) ∧
        (C.gate g).usesWire (.gate u) ∧
        (∀ w < C.size, (C.gate w).usesWire (.var z) → w = g) ∧
        (∀ v < C.size, GatePath C v u → ∀ z', (C.gate v).usesWire (.var z') → z' = x ∨ z' = y) := by
    intro z hzB
    have hz_mem : z ∈ vars := (List.mem_filter.mp hzB).1
    have ⟨hzx, hzy⟩ : z ≠ x ∧ z ≠ y := decide_eq_true_eq.mp (List.mem_filter.mp hzB).2
    have hfoz : fanout C (.var z) = 1 := hfo_z_eq1 z hz_mem hzx hzy
    rcases essential_var_in_gate hmin.1 hmin.2.1 (hess z hz_mem) ⟨false, hnc_cof z hz_mem false⟩
      with ⟨g, hg, huse_z⟩
    have honly_z : ∀ w < C.size, (C.gate w).usesWire (.var z) → w = g := fun w hw hw_use =>
      unique_consumer_of_fanout_le_one (by omega) hw hg hw_use huse_z
    have hdis := min_distinct_inputs hmin hg
    -- Find sibling wire of `.var z` at gate `g`: must be `.gate u` (`u < g`)!
    have hex_sib : ∃ u, u < g ∧ (C.gate g).usesWire (.gate u) := by
      have ⟨hl_lt, hr_lt⟩ := hmin.1.1 g hg
      have hnot_var_sib : ∀ w, w ≠ z → ¬ (C.gate g).usesWire (.var w) := by
        intro w hwz huse_w
        have hw_mem : w ∈ vars := hsupp w (min_var_in_gate_essential hmin hg huse_w)
        let bw := (C.gate g).ctrlOfWire (.var w)
        have hcg : constUnder C (assign1 w bw) g = true :=
          constUnder_of_ctrl_var hmin.1 (assign1 w bw) hg huse_w (by simp [assign1, bw])
        have hndep := not_dependsOn_of_unique_gate_const hmin.1 (assign1 w bw) hg honly_z
          (by rw [ho_eq]; simp) hcg
        rw [hmin.2.1, restrictPartial_assign1] at hndep
        exact hndep (hcof w hw_mem bw z hz_mem (Ne.symm hwz))
      rcases huse_z with hlz | hrz
      · cases hrw : (C.gate g).rhs.wire with
        | const b => exact (min_no_const_rhs hmin hg b hrw).elim
        | var w =>
          have hwz : w ≠ z := fun e => hdis (by rw [hlz, hrw, e])
          exact (hnot_var_sib w hwz (Or.inr hrw)).elim
        | gate u =>
          rw [hrw] at hr_lt
          exact ⟨u, hr_lt, Or.inr hrw⟩
      · cases hlw : (C.gate g).lhs.wire with
        | const b => exact (min_no_const_lhs hmin hg b hlw).elim
        | var w =>
          have hwz : w ≠ z := fun e => hdis (by rw [hlw, hrz, e])
          exact (hnot_var_sib w hwz (Or.inl hlw)).elim
        | gate u =>
          rw [hlw] at hl_lt
          exact ⟨u, hl_lt, Or.inl hlw⟩
    rcases hex_sib with ⟨u, hug, huse_u⟩
    refine ⟨g, u, hg, hug, huse_z, huse_u, honly_z, ?_⟩
    -- Prove NO variable `z' ∉ {x, y}` appears in `Cone(u)`!
    intro v hv hvu z' hz'_use
    have hz'_mem : z' ∈ vars := hsupp z' (min_var_in_gate_essential hmin hv hz'_use)
    by_cases h1 : z' = x
    · exact Or.inl h1
    · by_cases h2 : z' = y
      · exact Or.inr h2
      · exfalso
        have hz'z : z' ≠ z := by
          intro heq; subst heq
          have hvg := honly_z v hv hz'_use
          have := hvu.le; omega
        have hfoz' : fanout C (.var z') = 1 := hfo_z_eq1 z' hz'_mem h1 h2
        have honly_z' : ∀ w < C.size, (C.gate w).usesWire (.var z') → w = v := fun w hw hw_use =>
          unique_consumer_of_fanout_le_one (by omega) hw hv hw_use hz'_use
        have hvg_path : GatePath C v g :=
          hvu.trans (GatePath.step hug huse_u (GatePath.refl g))
        let bz := (C.gate g).ctrlOfWire (.var z)
        have hcg : constUnder C (assign1 z bz) g = true :=
          constUnder_of_ctrl_var hmin.1 (assign1 z bz) hg huse_z (by simp [assign1, bz])
        have hno_out_lt : ∀ w < C.size, GatePath C v w → w < g → C.out.wire ≠ .gate w := by
          intro w hw hvw hwg ho_w
          rw [ho_eq] at ho_w
          have hwo : w = o := (Wire.gate.inj ho_w).symm
          subst hwo
          have hlin := gatePath_linear hfo_g (C.size - v) v w g rfl hv hw hg hvw hvg_path
          rcases hlin with hwg_p | hgw_p
          · cases hwg_p with
            | refl _ => omega
            | @step _ q _ _ huse_q hqg =>
              have hq_lt : q < C.size := Nat.lt_of_le_of_lt hqg.le hg
              have := fanout_pos_of_uses hq_lt huse_q
              omega
          · have := hgw_p.le; omega
        have hndep := not_dependsOn_of_gatePath_const hmin.1 hfo_g (assign1 z bz) honly_z'
          (by rw [ho_eq]; simp) hno_out_lt hg hvg_path hcg
        rw [hmin.2.1, restrictPartial_assign1] at hndep
        exact hndep (hcof z hz_mem bz z' hz'_mem hz'z)
  -- Step 5: Pick 3 distinct variables `z1, z2, z3 ∈ B` and prove their sibling cones are pairwise disjoint!
  have hdisj_cones : ∀ {z1 z2 : α} {g1 u1 g2 u2 : Nat},
      z1 ∈ B → z2 ∈ B → z1 ≠ z2 →
      g1 < C.size → u1 < g1 → (C.gate g1).usesWire (.var z1) → (C.gate g1).usesWire (.gate u1) →
      (∀ v < C.size, GatePath C v u1 → ∀ z', (C.gate v).usesWire (.var z') → z' = x ∨ z' = y) →
      g2 < C.size → u2 < g2 → (C.gate g2).usesWire (.var z2) → (C.gate g2).usesWire (.gate u2) →
      (∀ v < C.size, GatePath C v u2 → ∀ z', (C.gate v).usesWire (.var z') → z' = x ∨ z' = y) →
      ∀ v < C.size, ¬ (GatePath C v u1 ∧ GatePath C v u2) := by
    intro z1 z2 g1 u1 g2 u2 hz1B hz2B hz12 hg1 hu1 hz1_use hu1_use honly1 hg2 hu2 hz2_use hu2_use honly2 v hv ⟨hv1, hv2⟩
    have hu1C : u1 < C.size := Nat.lt_trans hu1 hg1
    have hu2C : u2 < C.size := Nat.lt_trans hu2 hg2
    have hlin := gatePath_linear hfo_g (C.size - v) v u1 u2 rfl hv hu1C hu2C hv1 hv2
    have hcontra : ∀ {za zb : α} {ga ua gb ub : Nat},
        za ∈ B → za ≠ zb → ga < C.size → ua < ga → gb < C.size → ub < gb →
        (C.gate ga).usesWire (.var za) → (C.gate ga).usesWire (.gate ua) →
        (C.gate gb).usesWire (.var zb) → (C.gate gb).usesWire (.gate ub) →
        (∀ w < C.size, GatePath C w ub → ∀ z', (C.gate w).usesWire (.var z') → z' = x ∨ z' = y) →
        GatePath C ua ub → False := by
      intro za zb ga ua gb ub hzaB hzab hga hua hgb hub hza_u hua_u hzb_u hub_u honlyb hpath
      cases hpath with
      | refl _ =>
        -- `ua = ub`: since `fanout C (.gate ua) ≤ 1`, `ga = gb`, so `C.gate ga` uses `.var za`, `.var zb`, AND `.gate ua` (3 distinct wires in 2 slots)!
        have hgg : ga = gb := unique_consumer_of_fanout_le_one (hfo_g ua (Nat.lt_trans hua hga)) hga hgb hua_u hub_u
        subst hgg
        rcases hza_u with hl1 | hr1 <;> rcases hzb_u with hl2 | hr2
        · rw [hl1] at hl2; exact hzab (Wire.var.inj hl2)
        · rcases hua_u with hlu | hru
          · rw [hl1] at hlu; cases hlu
          · rw [hr2] at hru; cases hru
        · rcases hua_u with hlu | hru
          · rw [hl2] at hlu; cases hlu
          · rw [hr1] at hru; cases hru
        · rw [hr1] at hr2; exact hzab (Wire.var.inj hr2)
      | @step _ w _ huaw huse_w hwub =>
        have hwC : w < C.size := Nat.lt_of_le_of_lt hwub.le (Nat.lt_trans hub hgb)
        have hwg : w = ga := unique_consumer_of_fanout_le_one (hfo_g ua (Nat.lt_trans hua hga)) hwC hga huse_w hua_u
        subst hwg
        have hza_xy := honlyb w hwC hwub za hza_u
        have ⟨hzax, hzay⟩ : za ≠ x ∧ za ≠ y := decide_eq_true_eq.mp (List.mem_filter.mp hzaB).2
        rcases hza_xy with h | h
        · exact hzax h
        · exact hzay h
    rcases hlin with h12 | h21
    · exact hcontra hz1B hz12 hg1 hu1 hg2 hu2 hz1_use hu1_use hz2_use hu2_use honly2 h12
    · exact hcontra hz2B (Ne.symm hz12) hg2 hu2 hg1 hu1 hz2_use hu2_use hz1_use hu1_use honly1 h21
  -- Extract 3 distinct elements from `B` (`B.length ≥ 3`, `B.Nodup`)
  rcases (show ∃ z1 z2 z3, z1 ∈ B ∧ z2 ∈ B ∧ z3 ∈ B ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 by
    cases hB : B with
    | nil => simp [hB] at hlen_B
    | cons z1 r1 =>
      cases r1 with
      | nil => simp [hB] at hlen_B
      | cons z2 r2 =>
        cases r2 with
        | nil => simp [hB] at hlen_B
        | cons z3 r3 =>
          rw [hB, List.nodup_cons, List.nodup_cons] at hnd_B
          refine ⟨z1, z2, z3, by simp, by simp, by simp,
                  fun e => hnd_B.1 (e ▸ List.mem_cons_self ..),
                  fun e => hnd_B.1 (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self ..)),
                  fun e => hnd_B.2.1 (e ▸ List.mem_cons_self ..)⟩)
    with ⟨z1, z2, z3, hz1, hz2, hz3, h12, h13, h23⟩
  rcases hz_struct z1 hz1 with ⟨g1, u1, hg1, hu1, hz1_u, hu1_u, _, honly1⟩
  rcases hz_struct z2 hz2 with ⟨g2, u2, hg2, hu2, hz2_u, hu2_u, _, honly2⟩
  rcases hz_struct z3 hz3 with ⟨g3, u3, hg3, hu3, hz3_u, hu3_u, _, honly3⟩
  have hge1 : 2 ≤ coneXYSlots C x y u1 := two_le_coneXYSlots_of_only_xy hmin u1 (Nat.lt_trans hu1 hg1) honly1
  have hge2 : 2 ≤ coneXYSlots C x y u2 := two_le_coneXYSlots_of_only_xy hmin u2 (Nat.lt_trans hu2 hg2) honly2
  have hge3 : 2 ≤ coneXYSlots C x y u3 := two_le_coneXYSlots_of_only_xy hmin u3 (Nat.lt_trans hu3 hg3) honly3
  have hd12 := hdisj_cones hz1 hz2 h12 hg1 hu1 hz1_u hu1_u honly1 hg2 hu2 hz2_u hu2_u honly2
  have hd13 := hdisj_cones hz1 hz3 h13 hg1 hu1 hz1_u hu1_u honly1 hg3 hu3 hz3_u hu3_u honly3
  have hd23 := hdisj_cones hz2 hz3 h23 hg2 hu2 hz2_u hu2_u honly2 hg3 hu3 hz3_u hu3_u honly3
  -- Sum of the 3 disjoint cones ≤ `fanout C (.var x) + fanout C (.var y) = 4`, contradicting `2 + 2 + 2 = 6`!
  have hsum_cones_le : coneXYSlots C x y u1 + coneXYSlots C x y u2 + coneXYSlots C x y u3 ≤
      fanout C (.var x) + fanout C (.var y) := by
    unfold coneXYSlots fanout
    rw [← sumNat_add, ← sumNat_add, ← sumNat_add]
    apply sumNat_le
    intro v hv
    by_cases hp1 : GatePath C v u1
    · have hp2 : ¬ GatePath C v u2 := fun h => hd12 v hv ⟨hp1, h⟩
      have hp3 : ¬ GatePath C v u3 := fun h => hd13 v hv ⟨hp1, h⟩
      simp [hp1, hp2, hp3]
    · by_cases hp2 : GatePath C v u2
      · have hp3 : ¬ GatePath C v u3 := fun h => hd23 v hv ⟨hp2, h⟩
        simp [hp1, hp2, hp3]
      · by_cases hp3 : GatePath C v u3 <;> simp [hp1, hp2, hp3]
  omega

end FcKernel
