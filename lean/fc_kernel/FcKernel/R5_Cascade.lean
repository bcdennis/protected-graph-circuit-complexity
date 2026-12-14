/-
  FcKernel/R5_Cascade.lean
  Pure Lean 4.36.0 formalization (Init/Std only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`) of:
    1. **Round 4 Theorem 1 (`f1_semantic_cascade_rule`):** The `2r` Semantic Fanout-1 Cascade
       Theorem for arbitrary `r ≥ 1` in general free-complement (`FC`) circuits, plus
       **Proposition 1b (`f1_xess_pair_rule`)** for `r = 2` without JNC, and
       **Proposition 1a (`hasJncCNF_sound`)** exact monotone-CNF JNC checker.
    2. Pure-kernel CNF term-mode wrappers (`r5_cnf_rename`, `r5_cnf_f1_xess_pair`,
       `r5_cnf_f1_cascade`) for fast DAG certificate replay of finite bases `K_{2,5}^+` and `B_5^+`.
    3. Graph families `K2mGraph m` and `bookGraph m`, plus the infinite bare lower bound
       **`K2m_bare_ge_3m_sub_1`** (`∀ m ≥ 3, FcLB (coverFn (K2mGraph m)) (3 * m - 1)`),
       proved via 1-step `first_gate_rule` reducing every cofactor to a protected or hub-pinned
       star `K_{1, m-1}` closed by `theorem_7_forest_exact` and `theorem_7_pinned_forest_exact`.
-/

import FcKernel.R5_BareTrees
import FcKernel.CertHelpers

namespace FcKernel

open Classical

/-! ============================================================================
    SECTION 1: Pure-Kernel Variable Relabeling & List Restrictions
    ============================================================================ -/

/-- General `FcLB` transfer along a variable relabeling `ψ : β → α` when `f (env ∘ ψ) = g env`
    Wait: if `C` computes `g` (`BoolFn β`) and `f env = g (fun b => env (φ b))` with `ψ (φ a) = a`
    on `f`'s variables — even simpler: if `g env = f (fun a => env (φ a))` and `ψ` is ANY right-inverse
    of `φ` (`∀ a, φ (ψ a)`? No: `∀ b, (mapCircuit ψ C).eval env = C.eval (env ∘ ψ) = g (env ∘ ψ) = f (env ∘ ψ ∘ φ)`)!
    So we only need `∀ env, g (fun b => env (ψ b)) = f env`! -/
theorem fcLB_of_var_map {α β : Type} {f : BoolFn α} {g : BoolFn β} {k : Nat}
    (ψ : β → α) (heq : ∀ env, g (fun b => env (ψ b)) = f env) (hlb : FcLB f k) :
    FcLB g k := by
  intro C hwf hev
  let D := mapCircuit ψ C
  have hDwf : D.WellFormed := mapCircuit_wf ψ hwf
  have hDev : D.eval = f := by
    funext env
    rw [mapCircuit_eval ψ hwf env, hev, heq env]
  exact hlb D hDwf hDev

/-- Lookup in an association list `[(k, v), ...]` (defaulting to `0`). -/
def lookupNat (mp : List (Nat × Nat)) (k : Nat) : Nat :=
  match mp with
  | [] => 0
  | (a, b) :: rest => if a == k then b else lookupNat rest k

/-- Check that every clause `c ∈ f` mapped by `φ` has the exact same set of variables as some clause in `g`,
    and conversely every clause in `g` equals the image of some clause in `f` under `φ`. -/
def clauseImgEq (φ : Nat → Nat) (c d : Clause) : Bool :=
  c.all (fun x => d.contains (φ x)) && d.all (fun y => c.any (fun x => φ x == y))

def cnfRenameEquiv (φ : Nat → Nat) (f g : CNF) : Bool :=
  f.all (fun c => g.any (fun d => clauseImgEq φ c d)) &&
  g.all (fun d => f.any (fun c => clauseImgEq φ c d))

theorem evalClause_of_clauseImgEq {φ : Nat → Nat} {c d : Clause}
    (h : clauseImgEq φ c d = true) (env : Nat → Bool) :
    evalClause d env = evalClause c (fun x => env (φ x)) := by
  simp only [clauseImgEq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
             List.any_eq_true, beq_iff_eq] at h
  apply Bool.eq_iff_iff.mpr
  rw [evalClause_iff, evalClause_iff]
  constructor
  · rintro ⟨y, hyd, hy⟩
    rcases h.2 y hyd with ⟨x, hxc, rfl⟩
    exact ⟨x, hxc, hy⟩
  · rintro ⟨x, hxc, hx⟩
    exact ⟨φ x, h.1 x hxc, hx⟩

theorem evalCNF_of_cnfRenameEquiv {φ : Nat → Nat} {f g : CNF}
    (h : cnfRenameEquiv φ f g = true) (env : Nat → Bool) :
    evalCNF g env = evalCNF f (fun x => env (φ x)) := by
  simp only [cnfRenameEquiv, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  constructor
  · intro hg c hc
    rcases h.1 c hc with ⟨d, hd, hcd⟩
    rw [← evalClause_of_clauseImgEq hcd env]
    exact hg d hd
  · intro hf d hd
    rcases h.2 d hd with ⟨c, hc, hcd⟩
    rw [evalClause_of_clauseImgEq hcd env]
    exact hf c hc

/-- Pure-kernel DAG transfer rule: if `g` is obtained from `f` by renaming variables via `φ`
    and `ψ` is a left-inverse of `φ` on every variable occurring in `f` (`f.all (·.all (fun x => ψ (φ x) == x))`),
    then `FcLB (evalCNF f) k → FcLB (evalCNF g) k` (all side conditions discharged by `rfl`!). -/
theorem r5_cnf_rename {f g : CNF} {k : Nat} (mpFwd mpBwd : List (Nat × Nat))
    (heq : cnfRenameEquiv (lookupNat mpFwd) f g = true)
    (hinv : f.all (fun c => c.all (fun x => lookupNat mpBwd (lookupNat mpFwd x) == x)) = true)
    (hlb : FcLB (evalCNF f) k) :
    FcLB (evalCNF g) k := by
  apply fcLB_of_var_map (lookupNat mpBwd) _ hlb
  intro env
  rw [evalCNF_of_cnfRenameEquiv heq]
  simp only [List.all_eq_true, beq_iff_eq] at hinv
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_iff, evalCNF_iff]
  constructor
  · intro h c hc
    have hcl := h c hc
    rw [evalClause_iff] at hcl ⊢
    rcases hcl with ⟨x, hxc, hx⟩
    rw [hinv c hc x hxc] at hx
    exact ⟨x, hxc, hx⟩
  · intro h c hc
    have hcl := h c hc
    rw [evalClause_iff] at hcl ⊢
    rcases hcl with ⟨x, hxc, hx⟩
    exact ⟨x, hxc, by rw [hinv c hc x hxc]; exact hx⟩

/-- Partial assignment from a list of `(variable, Bool)` pairs. -/
def r5AssignList {α : Type} [DecidableEq α] : List (α × Bool) → α → Option Bool
  | [], _ => none
  | (v, a) :: rest, x => if x = v then some a else r5AssignList rest x

/-- Iterated restriction of a Boolean function by a list of `(variable, Bool)` pairs. -/
def r5RestrictList {α : Type} [DecidableEq α] (f : BoolFn α) : List (α × Bool) → BoolFn α
  | [] => f
  | (v, a) :: rest => r5RestrictList (restrictFn f v a) rest

theorem assignList_mem {α : Type} [DecidableEq α] :
    ∀ {pairs : List (α × Bool)}, (pairs.map Prod.fst).Nodup →
      ∀ {v : α} {a : Bool}, (v, a) ∈ pairs → r5AssignList pairs v = some a := by
  intro pairs
  induction pairs with
  | nil => intro _ _ _ h; simp at h
  | cons p rest ih =>
    intro hnd v a hm
    rcases p with ⟨v0, a0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hm
    rcases hm with hEq | hRest
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp [r5AssignList]
    · have hne : v ≠ v0 := fun e => hnd.1 (by rw [← e]; exact List.mem_map.mpr ⟨(v, a), hRest, rfl⟩)
      simp only [r5AssignList, hne, ite_false]
      exact ih hnd.2 hRest

theorem restrictPartial_assignList {α : Type} [DecidableEq α] :
    ∀ (pairs : List (α × Bool)) (f : BoolFn α), (pairs.map Prod.fst).Nodup →
      restrictPartial f (r5AssignList pairs) = r5RestrictList f pairs := by
  intro pairs
  induction pairs with
  | nil =>
    intro f _
    funext env; unfold restrictPartial r5RestrictList; congr 1
  | cons p rest ih =>
    intro f hnd
    rcases p with ⟨v0, a0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [r5RestrictList, ← ih (restrictFn f v0 a0) hnd.2]
    funext env
    unfold restrictPartial restrictFn
    congr 1; funext x
    by_cases hxv : x = v0
    · subst hxv
      have hnone : r5AssignList rest x = none := by
        have haux : ∀ (L : List (α × Bool)), x ∉ L.map Prod.fst → r5AssignList L x = none := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons q r ihr =>
            intro hn
            simp only [List.map_cons, List.mem_cons, not_or] at hn
            simp only [r5AssignList, hn.1, ite_false]
            exact ihr hn.2
        exact haux rest hnd.1
      simp only [applyPartial, r5AssignList, ite_true, hnone, update]
    · simp only [applyPartial, r5AssignList, hxv, ite_false]
      cases h : r5AssignList rest x <;> simp [applyPartial, h, update, hxv]

/-! ============================================================================
    SECTION 2: Round 4 Theorem 1 (`f1_semantic_cascade_rule`) & Prop 1b (`f1_xess_pair_rule`)
    ============================================================================ -/

/-- **Joint Non-Control Witness (JNC):**
    There exists an environment `env` such that flipping `v1` (at some fixed `v2 = b2`) changes `f`,
    AND at `v1 = !a1` flipping `v2` changes `f`. -/
def R5HasJNC {α : Type} [DecidableEq α] (f : BoolFn α) (v1 : α) (a1 : Bool) (v2 : α) : Prop :=
  ∃ env : α → Bool,
    (∃ b2 : Bool, f (update (update env v2 b2) v1 false) ≠ f (update (update env v2 b2) v1 true)) ∧
    f (update (update env v1 (!a1)) v2 false) ≠ f (update (update env v1 (!a1)) v2 true)

/-- Helper: general choke-set invariance for arbitrary circuits (`C.WellFormed` only, no monotonicity). -/
theorem fc_eval_eq_of_choke {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    (v_src : α) (S choke : Nat → Bool) {e1 e2 : α → Bool}
    (heq_var : ∀ w, w ≠ v_src → e1 w = e2 w)
    (hout_v : C.out.wire ≠ .var v_src)
    (hout_S : ∀ i < C.size, S i = true → C.out.wire ≠ .gate i)
    (hsrc : ∀ j < C.size, (C.gate j).usesWire (.var v_src) → S j = true ∨ choke j = true)
    (hstep : ∀ i < C.size, S i = true → ∀ j < C.size, (C.gate j).usesWire (.gate i) → S j = true ∨ choke j = true)
    (hchoke : ∀ k < C.size, choke k = true → C.evalGate e1 k = C.evalGate e2 k) :
    (∀ k < C.size, S k = false → C.evalGate e1 k = C.evalGate e2 k) ∧ C.eval e1 = C.eval e2 := by
  have hgates : ∀ k < C.size, S k = false → C.evalGate e1 k = C.evalGate e2 k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk hSk
      by_cases hck : choke k = true
      · exact hchoke k hk hck
      · have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w → C.evalWire e1 w = C.evalWire e2 w := by
          intro w hw huse
          cases w with
          | const _ => rfl
          | var z =>
            by_cases hzv : z = v_src
            · subst hzv
              rcases hsrc k hk huse with h1 | h2
              · rw [h1] at hSk; cases hSk
              · exact (hck h2).elim
            · exact heq_var z hzv
          | gate j =>
            have hjk : j < k := hw
            have hj_lt : j < C.size := Nat.lt_trans hjk hk
            cases hSj : S j
            · exact ih j hjk hj_lt hSj
            · rcases hstep j hj_lt hSj k hk huse with h1 | h2
              · rw [h1] at hSk; cases hSk
              · exact (hck h2).elim
        rw [Circuit.evalGate_eq hwf e1 hk, Circuit.evalGate_eq hwf e2 hk]
        have ⟨hl, hr⟩ := hwf.1 k hk
        simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr (Or.inr rfl)]
  refine ⟨hgates, ?_⟩
  simp only [Circuit.eval, Circuit.evalLit]
  congr 1
  have ho := hwf.2
  cases hw : C.out.wire with
  | const _ => rfl
  | var z =>
    by_cases hzv : z = v_src
    · exact (hout_v (hw.trans (congrArg Wire.var hzv))).elim
    · exact heq_var z hzv
  | gate j =>
    rw [hw] at ho
    cases hSj : S j
    · exact hgates j ho hSj
    · exact (hout_S j ho hSj hw).elim

/-- Helper: evaluating a gate `g` when one of its input wires takes its controlling value gives `op.ctrlVal`. -/
theorem evalGate_eq_ctrlVal_of_wire {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {g : Nat} (hg : g < C.size) {w : Wire α}
    (huse : (C.gate g).usesWire w) {env : α → Bool}
    (hval : C.evalWire env w = (C.gate g).ctrlOfWire w) :
    C.evalGate env g = (C.gate g).op.ctrlVal := by
  rw [Circuit.evalGate_eq hwf env hg]
  by_cases hl : (C.gate g).lhs.wire = w
  · have hc : ctrlOfLit (C.gate g).op (C.gate g).lhs = (C.gate g).ctrlOfWire w := by
      simp [Gate.ctrlOfWire, hl]
    simp only [Circuit.evalLit, hl, hval, ← hc, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_left _ _
  · have hr : (C.gate g).rhs.wire = w := by
      rcases huse with h | h; exact (hl h).elim; exact h
    have hc : ctrlOfLit (C.gate g).op (C.gate g).rhs = (C.gate g).ctrlOfWire w := by
      simp [Gate.ctrlOfWire, hl]
    simp only [Circuit.evalLit, hr, hval, ← hc, evalLit_ctrlOfLit]
    exact GateOp.eval_ctrl_right _ _

/-- Helper: if `g` is constant `c` under `σ` and `h` uses `.gate g`, then `deadUnder C σ h = true`. -/
theorem r5_fc_deadUnder_of_uses_const {α : Type} {C : Circuit α}
    (σ : α → Option Bool) {g h : Nat} (hg : g < C.size)
    (hcg : constUnder C σ g = true) (huse : (C.gate h).usesWire (.gate g)) :
    deadUnder C σ h = true := by
  have hwg : wireConstUnder C σ (.gate g) = true := by simp [wireConstUnder, hg, hcg]
  cases hch : constUnder C σ h
  · simp only [deadUnder, hch, Bool.false_or, frontierUnder, Bool.not_false, Bool.true_and, Bool.or_eq_true]
    rcases huse with hl | hr
    · exact Or.inl (hl ▸ hwg)
    · exact Or.inr (hr ▸ hwg)
  · simp [deadUnder, hch]

/-- Helper: `constUnder C σ g` is monotone in `σ`. -/
theorem constUnder_of_sub {α : Type} {C : Circuit α} {σ1 σ2 : α → Option Bool}
    (hsub : ∀ x b, σ1 x = some b → σ2 x = some b) {g : Nat} (hc : constUnder C σ1 g = true) :
    constUnder C σ2 g = true := by
  rw [constUnder_iff] at hc ⊢
  rcases hc with ⟨b, hb⟩
  refine ⟨b, fun env => ?_⟩
  have heq : applyPartial σ1 (applyPartial σ2 env) = applyPartial σ2 env := by
    funext x
    cases h1 : σ1 x with
    | none => simp [applyPartial, h1]
    | some v => simp [applyPartial, h1, hsub x v h1]
  rw [← heq]; exact hb (applyPartial σ2 env)

/-- Helper: core semantic non-sharing / non-feeding contradiction lemma (used in BOTH Step 2 and Step 3 of Theorem 1!).
    Suppose:
    - `v1 ≠ v2`, `g1, g2, h < C.size`, `h` uses `.gate g1`.
    - `v1` has fanout 1 solely into `g1` (with `ctrl = a1`, `C.out.wire ≠ .var v1`).
    - Every path from `v2` to `C.out` passes through `h` via a choke set `S2` (either `S2 = ∅, h = g2` in Step 2,
      or `S2 = {g2}, h = unique consumer of g2` in Step 3), with `g1 ∉ S2` and `g1 < h`!
    - `DependsOn (restrictFn f v1 a1) v2` and `R5HasJNC f v1 a1 v2`.
    Then `False`! -/
theorem semantic_no_feed_core {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {v1 v2 : α} (hvne : v1 ≠ v2) {a1 : Bool}
    {g1 h : Nat} (hg1 : g1 < C.size) (hh : h < C.size)
    (hfo1 : fanout C (.var v1) = 1) (hno_o1 : C.out.wire ≠ .var v1)
    (huse1 : (C.gate g1).usesWire (.var v1)) (hctrl1 : (C.gate g1).ctrlOfWire (.var v1) = a1)
    (hno_o2 : C.out.wire ≠ .var v2)
    (S2 : Nat → Bool)
    (hS2_g1 : S2 g1 = false)
    (hS2_out : ∀ i < C.size, S2 i = true → C.out.wire ≠ .gate i)
    (hS2_src : ∀ j < C.size, (C.gate j).usesWire (.var v2) → S2 j = true ∨ j = h)
    (hS2_step : ∀ i < C.size, S2 i = true → ∀ j < C.size, (C.gate j).usesWire (.gate i) → S2 j = true ∨ j = h)
    (huse_g1_h : (C.gate h).usesWire (.gate g1))
    (hxess : DependsOn (restrictFn f v1 a1) v2)
    (hjnc : R5HasJNC f v1 a1 v2) :
    False := by
  let c1 : Bool := (C.gate g1).op.ctrlVal
  have hg1_a1 : ∀ env, env v1 = a1 → C.evalGate env g1 = c1 := fun env hv =>
    evalGate_eq_ctrlVal_of_wire hmin.1 hg1 huse1 (by simp [Circuit.evalWire, hv, hctrl1])
  have honly1 : ∀ j < C.size, (C.gate j).usesWire (.var v1) → j = g1 :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg1 hu huse1
  -- Case split on whether `c1` is controlling for `h` on wire `.gate g1`!
  by_cases hctrl_h : (C.gate h).ctrlOfWire (.gate g1) = c1
  · -- Controlling: under `v1 = a1`, `h` is constant, choking `v2` and contradicting `hxess`!
    rcases hxess with ⟨env, hne⟩
    have hh_const : ∀ e : α → Bool, e v1 = a1 → C.evalGate e h = (C.gate h).op.ctrlVal := fun e hv =>
      evalGate_eq_ctrlVal_of_wire hmin.1 hh huse_g1_h (by simp [Circuit.evalWire, hg1_a1 e hv, hctrl_h])
    let e0 := update (update env v2 false) v1 a1
    let e1 := update (update env v2 true) v1 a1
    have heq := (fc_eval_eq_of_choke hmin.1 v2 S2 (fun k => k == h) (e1 := e0) (e2 := e1)
      (fun w hw => by
        by_cases hw1 : w = v1
        · subst hw1; simp [e0, e1, update]
        · simp [e0, e1, update, hw1, hw])
      hno_o2 hS2_out
      (fun j hj hu => by rcases hS2_src j hj hu with hs | rfl; exact Or.inl hs; exact Or.inr (by simp))
      (fun i hi hSi j hj hu => by rcases hS2_step i hi hSi j hj hu with hs | rfl; exact Or.inl hs; exact Or.inr (by simp))
      (fun k _ hk => by
        simp only [beq_iff_eq] at hk; subst hk
        rw [hh_const e0 (by simp [e0, update]), hh_const e1 (by simp [e1, update])])).2
    rw [hmin.2.1] at heq
    exact hne heq
  · -- Non-controlling: `(C.gate h).ctrlOfWire (.gate g1) = !c1`! Use JNC witness `hjnc`!
    have hnc_h : (C.gate h).ctrlOfWire (.gate g1) = !c1 := by
      cases h1 : (C.gate h).ctrlOfWire (.gate g1) <;> cases h2 : (C.gate g1).op.ctrlVal
      · exfalso; exact hctrl_h (by simp only [c1, h1, h2])
      · simp [c1, h2]
      · simp [c1, h2]
      · exfalso; exact hctrl_h (by simp only [c1, h1, h2])
    rcases hjnc with ⟨env, ⟨b2, hne_v1⟩, hne_v2⟩
    -- Key fact: `g1` ignores `v2` completely (since `g1 < h`, `S2 g1 = false`, and `v2` only exits `S2` at `h`)!
    have hg1_lt_h : g1 < h := by
      have ⟨hl, hr⟩ := hmin.1.1 h hh
      rcases huse_g1_h with h1 | h1
      · rw [h1] at hl; exact hl
      · rw [h1] at hr; exact hr
    have hg1_indep_v2 : ∀ e : α → Bool, C.evalGate (update e v2 false) g1 = C.evalGate (update e v2 true) g1 := by
      intro e
      have hlt : ∀ k < h, S2 k = false → C.evalGate (update e v2 false) k = C.evalGate (update e v2 true) k := by
        intro k; induction k using Nat.strongRecOn with
        | _ k ih =>
          intro hkh hSk
          have hk : k < C.size := Nat.lt_trans hkh hh
          rw [Circuit.evalGate_eq hmin.1 _ hk, Circuit.evalGate_eq hmin.1 _ hk]
          have hW : ∀ w : Wire α, w.lt k → (C.gate k).usesWire w →
              C.evalWire (update e v2 false) w = C.evalWire (update e v2 true) w := by
            intro w hw hu
            cases w with
            | const _ => rfl
            | var t =>
              by_cases htv : t = v2
              · subst htv
                rcases hS2_src k hk hu with hs | hkh'
                · rw [hs] at hSk; cases hSk
                · omega
              · simp [Circuit.evalWire, update, htv]
            | gate j =>
              have hjk : j < k := hw
              have hj_lt : j < C.size := Nat.lt_trans hjk hk
              cases hSj : S2 j
              · exact ih j hjk (Nat.lt_trans hjk hkh) hSj
              · rcases hS2_step j hj_lt hSj k hk hu with hs | hkh'
                · rw [hs] at hSk; cases hSk
                · omega
          have ⟨hl, hr⟩ := hmin.1.1 k hk
          simp only [Circuit.evalLit, hW _ hl (Or.inl rfl), hW _ hr (Or.inr rfl)]
      exact hlt g1 hg1_lt_h hS2_g1
    -- At `e_f := update (update env v1 (!a1)) v2 false`, `g1` CANNOT equal `!c1` (else `h` is constant across `v2`)!
    let e_f := update (update env v1 (!a1)) v2 false
    let e_t := update (update env v1 (!a1)) v2 true
    have hg1_ft : C.evalGate e_f g1 = C.evalGate e_t g1 := hg1_indep_v2 (update env v1 (!a1))
    have hg1_ef : C.evalGate e_f g1 = c1 := by
      cases hval : C.evalGate e_f g1
      · cases hc1 : c1
        · rfl
        · exfalso
          have hval_nc : C.evalGate e_f g1 = (C.gate h).ctrlOfWire (.gate g1) := by
            rw [hval, hnc_h, hc1]; rfl
          have hval_nc_t : C.evalGate e_t g1 = (C.gate h).ctrlOfWire (.gate g1) := by
            rw [← hg1_ft]; exact hval_nc
          have heq := (fc_eval_eq_of_choke hmin.1 v2 S2 (fun k => k == h) (e1 := e_f) (e2 := e_t)
            (fun w hw => by simp [e_f, e_t, update, hw]) hno_o2 hS2_out
            (fun j hj hu => by rcases hS2_src j hj hu with hs | rfl; exact Or.inl hs; exact Or.inr (by simp))
            (fun i hi hSi j hj hu => by rcases hS2_step i hi hSi j hj hu with hs | rfl; exact Or.inl hs; exact Or.inr (by simp))
            (fun k _ hk => by
              simp only [beq_iff_eq] at hk; subst hk
              rw [evalGate_eq_ctrlVal_of_wire hmin.1 hh huse_g1_h hval_nc,
                  evalGate_eq_ctrlVal_of_wire hmin.1 hh huse_g1_h hval_nc_t])).2
          rw [hmin.2.1] at heq; exact hne_v2 heq
      · cases hc1 : c1
        · exfalso
          have hval_nc : C.evalGate e_f g1 = (C.gate h).ctrlOfWire (.gate g1) := by
            rw [hval, hnc_h, hc1]; rfl
          have hval_nc_t : C.evalGate e_t g1 = (C.gate h).ctrlOfWire (.gate g1) := by
            rw [← hg1_ft]; exact hval_nc
          have heq := (fc_eval_eq_of_choke hmin.1 v2 S2 (fun k => k == h) (e1 := e_f) (e2 := e_t)
            (fun w hw => by simp [e_f, e_t, update, hw]) hno_o2 hS2_out
            (fun j hj hu => by rcases hS2_src j hj hu with hs | rfl; exact Or.inl hs; exact Or.inr (by simp))
            (fun i hi hSi j hj hu => by rcases hS2_step i hi hSi j hj hu with hs | rfl; exact Or.inl hs; exact Or.inr (by simp))
            (fun k _ hk => by
              simp only [beq_iff_eq] at hk; subst hk
              rw [evalGate_eq_ctrlVal_of_wire hmin.1 hh huse_g1_h hval_nc,
                  evalGate_eq_ctrlVal_of_wire hmin.1 hh huse_g1_h hval_nc_t])).2
          rw [hmin.2.1] at heq; exact hne_v2 heq
        · rfl
    -- Now compare `u0 := update (update env v2 b2) v1 false` and `u1 := update (update env v2 b2) v1 true`!
    -- Both evaluate `g1` to `c1`!
    let u0 := update (update env v2 b2) v1 false
    let u1 := update (update env v2 b2) v1 true
    have hg1_at_na1 : C.evalGate (update (update env v2 b2) v1 (!a1)) g1 = c1 := by
      rw [update_comm env hvne.symm]
      cases b2
      · exact hg1_ef
      · rw [← hg1_ft]; exact hg1_ef
    have hg1_u01 : C.evalGate u0 g1 = C.evalGate u1 g1 := by
      cases a1
      · have h0 : C.evalGate u0 g1 = c1 := hg1_a1 u0 (by simp [u0, update])
        have h1 : C.evalGate u1 g1 = c1 := hg1_at_na1
        rw [h0, h1]
      · have h0 : C.evalGate u0 g1 = c1 := hg1_at_na1
        have h1 : C.evalGate u1 g1 = c1 := hg1_a1 u1 (by simp [u1, update])
        rw [h0, h1]
    have heq := (fc_eval_eq_of_choke hmin.1 v1 (fun _ => false) (fun k => k == g1) (e1 := u0) (e2 := u1)
      (fun w hw => by simp [u0, u1, update, hw]) hno_o1 (fun _ _ h => by cases h)
      (fun j hj hu => Or.inr (by rw [honly1 j hj hu]; simp))
      (fun _ _ h => by cases h)
      (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; exact hg1_u01)).2
    rw [hmin.2.1] at heq; exact hne_v1 heq

/-- Helper: `countTrue P n` is additive over disjoint predicates. -/
theorem countTrue_disjoint_add {P Q : Nat → Bool} {n : Nat}
    (hdis : ∀ i < n, P i = true → Q i = false) :
    countTrue (fun i => P i || Q i) n = countTrue P n + countTrue Q n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countTrue, ih (fun i hi => hdis i (by omega))]
    by_cases hP : P m = true
    · have hQ : Q m = false := hdis m (Nat.lt_succ_self m) hP
      simp [hP, hQ]; omega
    · have hPf : P m = false := by cases h : P m <;> simp_all
      by_cases hQ : Q m = true
      · simp [hPf, hQ]; omega
      · have hQf : Q m = false := by cases h : Q m <;> simp_all
        simp [hPf, hQf]

/-- Helper: if `∀ i < n, P i = true → Q i = true`, then `countTrue P n ≤ countTrue Q n`. -/
theorem countTrue_mono_le {P Q : Nat → Bool} {n : Nat}
    (h : ∀ i < n, P i = true → Q i = true) :
    countTrue P n ≤ countTrue Q n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countTrue]
    have hih := ih (fun i hi => h i (by omega))
    cases hP : P m
    · simp only [Bool.false_eq_true, ite_false]; split <;> omega
    · simp only [h m (Nat.lt_succ_self m) hP, ite_true]; omega

/-- Helper: double-sum swap `∑_{u ∈ L} ∑_{h < n} F u h = ∑_{h < n} ∑_{u ∈ L} F u h`. -/
theorem list_sum_sumNat_comm (L : List Nat) (F : Nat → Nat → Nat) (n : Nat) :
    (L.map (fun u => sumNat (F u) n)).sum = sumNat (fun h => (L.map (fun u => F u h)).sum) n := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm; exact sumNat_zero n
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sumNat_add]

/-- Helper: `∑_{u ∈ L} slotUses (C.gate h) (.gate u) ≤ 2` for any nodup list `L` of gates. -/
theorem sum_slotUses_gate_le_two {α : Type} [DecidableEq α] (C : Circuit α) (h : Nat)
    {L : List Nat} (hnd : L.Nodup) :
    (L.map (fun u => slotUses (C.gate h) (.gate u))).sum ≤ 2 := by
  have h1 : ∀ w : Wire α, (L.map (fun u => if w = .gate u then 1 else 0)).sum ≤ 1 := by
    intro w
    cases w with
    | const b =>
      have : L.map (fun u => if (Wire.const b : Wire α) = .gate u then 1 else 0) = L.map (fun _ => 0) := by simp
      rw [this, list_sum_map_zero]; exact Nat.zero_le 1
    | var y =>
      have : L.map (fun u => if (Wire.var y : Wire α) = .gate u then 1 else 0) = L.map (fun _ => 0) := by simp
      rw [this, list_sum_map_zero]; exact Nat.zero_le 1
    | gate k =>
      have : L.map (fun u => if (Wire.gate k : Wire α) = .gate u then 1 else 0) =
             L.map (fun u => if k = u then 1 else 0) := by congr 1; funext u; simp
      rw [this, list_sum_eq_one_of_mem_nodup hnd]; split <;> omega
  have hsplit : ∀ R : List Nat, (R.map (fun u => slotUses (C.gate h) (.gate u))).sum =
      (R.map (fun u => if (C.gate h).lhs.wire = .gate u then 1 else 0)).sum +
      (R.map (fun u => if (C.gate h).rhs.wire = .gate u then 1 else 0)).sum := by
    intro R; induction R with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp only [slotUses]; omega
  rw [hsplit L]
  have hl := h1 (C.gate h).lhs.wire
  have hr := h1 (C.gate h).rhs.wire
  omega

/-- Helper: `countTrue P n` is bounded below by the length of any nodup list of elements `< n` satisfying `P`. -/
theorem r5_list_length_le_countTrue {P : Nat → Bool} (n : Nat) :
    ∀ {L : List Nat}, L.Nodup → (∀ x ∈ L, x < n ∧ P x = true) → L.length ≤ countTrue P n := by
  intro L
  induction n generalizing L with
  | zero =>
    intro _ hall
    cases L with
    | nil => exact Nat.le_refl 0
    | cons a _ => have := (hall a (List.mem_cons_self ..)).1; omega
  | succ m ih =>
    intro hnd hall
    simp only [countTrue]
    let L' := L.filter (fun x => decide (x ≠ m))
    have hnd' : L'.Nodup := nodup_filter _ hnd
    have hall' : ∀ x ∈ L', x < m ∧ P x = true := by
      intro x hx; rw [List.mem_filter] at hx
      have hxm : x ≠ m := of_decide_eq_true hx.2
      have hx1 := hall x hx.1; exact ⟨by omega, hx1.2⟩
    have hih := ih hnd' hall'
    by_cases hm : m ∈ L
    · have hPm : P m = true := (hall m hm).2
      have hlen : L.length ≤ L'.length + 1 := by
        have haux : ∀ R : List Nat, R.Nodup → R.length ≤ (R.filter (fun x => decide (x ≠ m))).length + 1 := by
          intro R; induction R with
          | nil => intro _; simp
          | cons a r ihr =>
            intro hndR; rw [List.nodup_cons] at hndR
            simp only [List.filter_cons, List.length_cons]
            by_cases ham : a = m
            · subst ham
              have hfilt_eq : r.filter (fun x => decide (x ≠ a)) = r := by
                apply List.filter_eq_self.mpr
                intro x hx; exact decide_eq_true (fun e => hndR.1 (e ▸ hx))
              rw [show decide (a ≠ a) = false by simp, hfilt_eq]; simp
            · simp only [decide_eq_true ham, ite_true, List.length_cons]
              have := ihr hndR.2; omega
        exact haux L hnd
      simp only [hPm, ite_true]; omega
    · have hfilt_eq : L' = L := by
        apply List.filter_eq_self.mpr
        intro x hx; exact decide_eq_true (fun e => hm (e ▸ hx))
      rw [hfilt_eq] at hih; omega

/-- **Round 4 Theorem 1 (`f1_semantic_cascade_rule`):**
    The `2r` Semantic Fanout-1 Cascade Theorem for ANY `r ≥ 0` in general free-complement (`FC`) circuits! -/
theorem f1_semantic_cascade_rule {α : Type} [DecidableEq α] {f : BoolFn α}
    {pairs : List (α × Bool)} {need lb_all : Nat}
    (hnd : (pairs.map Prod.fst).Nodup)
    (hdep : ∀ p ∈ pairs, DependsOn f p.1)
    (hnc_na : ∀ p ∈ pairs, NonConst (restrictFn f p.1 (!p.2)))
    (hlb_na : ∀ p ∈ pairs, FcLB (restrictFn f p.1 (!p.2)) (need - 2))
    (hxess : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1.1 ≠ p2.1 → DependsOn (restrictFn f p1.1 p1.2) p2.1)
    (hjnc : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1.1 ≠ p2.1 → R5HasJNC f p1.1 p1.2 p2.1)
    (hnc_all : NonConst (r5RestrictList f pairs))
    (hlb_all : FcLB (r5RestrictList f pairs) lb_all)
    (hle : need ≤ lb_all + 2 * pairs.length) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  -- For each `p ∈ pairs`, extract its unique gate `g(p)` with `fo = 1` and `ctrl = p.2`!
  have hfo_ex : ∀ p ∈ pairs, ∃ g < C.size,
      fanout C (.var p.1) = 1 ∧ C.out.wire ≠ .var p.1 ∧
      (C.gate g).usesWire (.var p.1) ∧ (C.gate g).ctrlOfWire (.var p.1) = p.2 :=
    fun p hp => fanout1_of_restrict_lb hmin hsz (hdep p hp) (hnc_na p hp) (hlb_na p hp)
  let gOf : α × Bool → Nat := fun p =>
    if hp : p ∈ pairs then Classical.choose (hfo_ex p hp) else 0
  have hgOf : ∀ p ∈ pairs,
      gOf p < C.size ∧ fanout C (.var p.1) = 1 ∧ C.out.wire ≠ .var p.1 ∧
      (C.gate (gOf p)).usesWire (.var p.1) ∧ (C.gate (gOf p)).ctrlOfWire (.var p.1) = p.2 := by
    intro p hp
    simp only [gOf, hp, dite_true]
    exact Classical.choose_spec (hfo_ex p hp)
  -- Helper: distinct pairs in `pairs` have distinct first coordinates!
  have hp_fst_inj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1.1 = p2.1 → p1 = p2 := by
    have haux : ∀ L : List (α × Bool), (L.map Prod.fst).Nodup →
        ∀ p1 ∈ L, ∀ p2 ∈ L, p1.1 = p2.1 → p1 = p2 := by
      intro L; induction L with
      | nil => intro _ _ h; simp at h
      | cons q rest ih =>
        intro hL p1 h1 p2 h2 hfst
        simp only [List.map_cons, List.nodup_cons] at hL
        rw [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1r <;> rcases h2 with rfl | h2r
        · rfl
        · exact (hL.1 (hfst ▸ List.mem_map.mpr ⟨p2, h2r, rfl⟩)).elim
        · exact (hL.1 (hfst.symm ▸ List.mem_map.mpr ⟨p1, h1r, rfl⟩)).elim
        · exact ih hL.2 p1 h1r p2 h2r hfst
    exact haux pairs hnd
  -- Step 1: Distinctness — `gOf p1 ≠ gOf p2` for `p1.1 ≠ p2.1`!
  have hg_inj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1.1 ≠ p2.1 → gOf p1 ≠ gOf p2 := by
    intro p1 hp1 p2 hp2 hne heq
    have ⟨hg1, hfo1, hno1, hu1, hc1⟩ := hgOf p1 hp1
    have ⟨hg2, hfo2, hno2, hu2, hc2⟩ := hgOf p2 hp2
    exact f1_pair_gates_ne hmin hsz hne hg1 hg2 hfo1 hno1 hu1 hc1 hfo2 hno2 hu2 hc2
      (Or.inl (Or.inl (hxess p1 hp1 p2 hp2 hne))) heq
  -- Step 2: Semantic No-Feeding — `¬ (C.gate (gOf p2)).usesWire (.gate (gOf p1))` for all `p1, p2 ∈ pairs`!
  have hno_feed : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, ¬ (C.gate (gOf p2)).usesWire (.gate (gOf p1)) := by
    intro p1 hp1 p2 hp2 huse
    have ⟨hg1, hfo1, hno1, hu1, hc1⟩ := hgOf p1 hp1
    have ⟨hg2, hfo2, hno2, hu2, _⟩ := hgOf p2 hp2
    by_cases h12 : p1.1 = p2.1
    · have hp_eq := hp_fst_inj p1 hp1 p2 hp2 h12
      subst hp_eq
      have ⟨hl, hr⟩ := hmin.1.1 (gOf p1) hg1
      have hlt : gOf p1 < gOf p1 := by rcases huse with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
      omega
    · have honly2 : ∀ j < C.size, (C.gate j).usesWire (.var p2.1) → j = gOf p2 :=
        fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg2 hu hu2
      exact semantic_no_feed_core hmin h12 hg1 hg2 hfo1 hno1 hu1 hc1 hno2
        (fun _ => false) rfl (fun _ _ h => by cases h)
        (fun j hj hu => Or.inr (honly2 j hj hu))
        (fun _ _ h => by cases h) huse
        (hxess p1 hp1 p2 hp2 h12) (hjnc p1 hp1 p2 hp2 h12)
  -- Every `gOf p` is constant under `σall := r5AssignList pairs` and NOT `C.out.wire`!
  let σall := r5AssignList pairs
  have hnc_σall : NonConst (restrictPartial f σall) := by
    rw [restrictPartial_assignList pairs f hnd]; exact hnc_all
  have hconst_g : ∀ p ∈ pairs, constUnder C σall (gOf p) = true := by
    intro p hp
    have ⟨hg, _, _, hu, hc⟩ := hgOf p hp
    exact constUnder_of_ctrl_var hmin.1 σall hg hu (by simp only [σall]; rw [assignList_mem hnd hp, hc])
  have hno_out_g : ∀ p ∈ pairs, C.out.wire ≠ .gate (gOf p) :=
    fun p hp => constUnder_not_out hmin.2.1 σall hnc_σall (hconst_g p hp)
  -- Step 3: Shared-Child Fanout-2 Lemma!
  have hno_share_fo1 : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1.1 ≠ p2.1 →
      fanout C (.gate (gOf p2)) = 1 →
      ∀ h < C.size, (C.gate h).usesWire (.gate (gOf p1)) → (C.gate h).usesWire (.gate (gOf p2)) → False := by
    intro p1 hp1 p2 hp2 h12 hfo_g2 h hh hu_g1_h hu_g2_h
    have ⟨hg1, hfo1, hno1, hu1, hc1⟩ := hgOf p1 hp1
    have ⟨hg2, hfo2, hno2, hu2, _⟩ := hgOf p2 hp2
    have hne_g : gOf p1 ≠ gOf p2 := hg_inj p1 hp1 p2 hp2 h12
    have honly2 : ∀ j < C.size, (C.gate j).usesWire (.var p2.1) → j = gOf p2 :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hg2 hu hu2
    have honly_g2 : ∀ j < C.size, (C.gate j).usesWire (.gate (gOf p2)) → j = h :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hh hu hu_g2_h
    exact semantic_no_feed_core hmin h12 hg1 hh hfo1 hno1 hu1 hc1 hno2
      (fun i => i == gOf p2)
      (by simp [hne_g])
      (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_out_g p2 hp2)
      (fun j hj hu => Or.inl (by rw [honly2 j hj hu]; simp))
      (fun i _ hi j hj hu => by simp only [beq_iff_eq] at hi; subst hi; exact Or.inr (honly_g2 j hj hu))
      hu_g1_h (hxess p1 hp1 p2 hp2 h12) (hjnc p1 hp1 p2 hp2 h12)
  -- Step 4: Bipartite Edge Accounting!
  let G_list : List Nat := pairs.map gOf
  have hG_len : G_list.length = pairs.length := List.length_map _
  have hG_nd : G_list.Nodup := by
    have haux : ∀ L : List (α × Bool), (L.map Prod.fst).Nodup → (∀ p ∈ L, p ∈ pairs) → (L.map gOf).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons q rest ih =>
        intro hL hsub
        simp only [List.map_cons, List.nodup_cons] at hL ⊢
        refine ⟨fun hm => ?_, ih hL.2 (fun p hp => hsub p (List.mem_cons_of_mem _ hp))⟩
        rcases List.mem_map.mp hm with ⟨p, hpr, hgp⟩
        have hqp : q.1 ≠ p.1 := fun e => hL.1 (e ▸ List.mem_map.mpr ⟨p, hpr, rfl⟩)
        exact hg_inj p (hsub p (List.mem_cons_of_mem _ hpr)) q (hsub q (List.mem_cons_self ..)) hqp.symm hgp
    exact haux pairs hnd (fun _ h => h)
  have hG_lt : ∀ u ∈ G_list, u < C.size := by
    intro u hu; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (hgOf p hp).1
  have hG_const : ∀ u ∈ G_list, constUnder C σall u = true := by
    intro u hu; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hconst_g p hp
  have hG_no_out : ∀ u ∈ G_list, C.out.wire ≠ .gate u := by
    intro u hu; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hno_out_g p hp
  have hG_no_feed : ∀ u ∈ G_list, ∀ v ∈ G_list, ¬ (C.gate v).usesWire (.gate u) := by
    intro u hu v hv
    rcases List.mem_map.mp hu with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hv with ⟨p2, hp2, rfl⟩
    exact hno_feed p1 hp1 p2 hp2
  have hG_no_share : ∀ u1 ∈ G_list, ∀ u2 ∈ G_list, u1 ≠ u2 →
      fanout C (.gate u2) = 1 → ∀ h < C.size,
      (C.gate h).usesWire (.gate u1) → (C.gate h).usesWire (.gate u2) → False := by
    intro u1 hu1 u2 hu2 hne hfo2 h hh h1 h2
    rcases List.mem_map.mp hu1 with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hu2 with ⟨p2, hp2, rfl⟩
    have h12 : p1.1 ≠ p2.1 := fun e => hne (congrArg gOf (hp_fst_inj p1 hp1 p2 hp2 e))
    exact hno_share_fo1 p1 hp1 p2 hp2 h12 hfo2 h hh h1 h2
  let inG : Nat → Bool := fun u => G_list.contains u
  let inH : Nat → Bool := fun h => decide (h < C.size ∧ inG h = false ∧ ∃ u ∈ G_list, (C.gate h).usesWire (.gate u))
  have hinG_cnt : countTrue inG C.size = pairs.length := by
    rw [← hG_len]; exact countTrue_mem_nodup G_list C.size hG_nd hG_lt
  -- Partition `G_list` into `G1` (`fo = 1`) and `G2` (`fo ≥ 2`)!
  let G1 := G_list.filter (fun u => fanout C (.gate u) == 1)
  let G2 := G_list.filter (fun u => !(fanout C (.gate u) == 1))
  have hG12_len : G1.length + G2.length = pairs.length := by
    have haux : ∀ (L : List Nat) (P : Nat → Bool), (L.filter P).length + (L.filter (fun x => !P x)).length = L.length := by
      intro L P; induction L with
      | nil => rfl
      | cons a r ih =>
        simp only [List.filter_cons, List.length_cons]
        cases P a <;> simp <;> omega
    rw [← hG_len]; exact haux G_list _
  have hG1_nd : G1.Nodup := nodup_filter _ hG_nd
  have hG2_nd : G2.Nodup := nodup_filter _ hG_nd
  let inH1 : Nat → Bool := fun h => decide (inH h = true ∧ ∃ u ∈ G1, (C.gate h).usesWire (.gate u))
  let inH2 : Nat → Bool := fun h => inH h && !inH1 h
  -- `G1.length ≤ countTrue inH1 C.size`: each `u ∈ G1` has a live child `h_u ∈ inH1`, and `u ↦ h_u` is injective!
  have hG1_le_H1 : G1.length ≤ countTrue inH1 C.size := by
    have hex_child : ∀ u ∈ G1, ∃ h < C.size, (C.gate h).usesWire (.gate u) := by
      intro u hu
      have huG : u ∈ G_list := (List.mem_filter.mp hu).1
      rcases min_gate_live hmin (hG_lt u huG) with ho | ⟨h, _, hh, huse⟩
      · exact (hG_no_out u huG ho).elim
      · exact ⟨h, hh, huse⟩
    let chOf : Nat → Nat := fun u => if hu : u ∈ G1 then Classical.choose (hex_child u hu) else 0
    have hchOf : ∀ u ∈ G1, chOf u < C.size ∧ (C.gate (chOf u)).usesWire (.gate u) := fun u hu => by
      simp only [chOf, hu, dite_true]; exact Classical.choose_spec (hex_child u hu)
    let H1_list := G1.map chOf
    have hH1_nd : H1_list.Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ u ∈ L, u ∈ G1) → (L.map chOf).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a r ih =>
          intro hL hsub; rw [List.nodup_cons] at hL
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hL.2 (fun u hu => hsub u (List.mem_cons_of_mem _ hu))⟩
          rcases List.mem_map.mp hm with ⟨b, hbr, hba⟩
          have ha1 := hsub a (List.mem_cons_self ..)
          have hb1 := hsub b (List.mem_cons_of_mem _ hbr)
          have hne : b ≠ a := fun e => hL.1 (e ▸ hbr)
          have haG : a ∈ G_list := (List.mem_filter.mp ha1).1
          have hbG : b ∈ G_list := (List.mem_filter.mp hb1).1
          have hfo_a : fanout C (.gate a) = 1 := beq_iff_eq.mp (List.mem_filter.mp ha1).2
          have ⟨hha, hua⟩ := hchOf a ha1
          have ⟨_, hub⟩ := hchOf b hb1
          exact hG_no_share b hbG a haG hne hfo_a (chOf a) hha (hba ▸ hub) hua
      exact haux G1 hG1_nd (fun _ h => h)
    have hH1_all : ∀ h ∈ H1_list, h < C.size ∧ inH1 h = true := by
      intro h hh
      rcases List.mem_map.mp hh with ⟨u, hu1, rfl⟩
      have huG : u ∈ G_list := (List.mem_filter.mp hu1).1
      have ⟨hch_lt, hch_use⟩ := hchOf u hu1
      have hnotG : inG (chOf u) = false := by
        cases h' : inG (chOf u)
        · rfl
        · exact (hG_no_feed u huG (chOf u) (List.contains_iff_mem.mp h') hch_use).elim
      have hinH_ch : inH (chOf u) = true := decide_eq_true ⟨hch_lt, hnotG, u, huG, hch_use⟩
      exact ⟨hch_lt, decide_eq_true ⟨hinH_ch, u, hu1, hch_use⟩⟩
    have hlen := r5_list_length_le_countTrue C.size hH1_nd hH1_all
    simpa [H1_list, List.length_map] using hlen
  -- `G2.length ≤ countTrue inH2 C.size`: double count `2 * |G2| ≤ E(G2, H2) ≤ 2 * |H2|`!
  have hG2_le_H2 : G2.length ≤ countTrue inH2 C.size := by
    have hfo_ge2 : ∀ u ∈ G2, 2 ≤ fanout C (.gate u) := by
      intro u hu
      have hfilt := List.mem_filter.mp hu
      have hne1 : fanout C (.gate u) ≠ 1 := by simpa using hfilt.2
      rcases min_gate_live hmin (hG_lt u hfilt.1) with ho | ⟨h, _, hh, huse⟩
      · exact (hG_no_out u hfilt.1 ho).elim
      · have hpos := fanout_pos_of_uses hh huse; omega
    have hlow : 2 * G2.length ≤ (G2.map (fun u => fanout C (.gate u))).sum := by
      have haux : ∀ L : List Nat, (∀ u ∈ L, 2 ≤ fanout C (.gate u)) → 2 * L.length ≤ (L.map (fun u => fanout C (.gate u))).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := h a (List.mem_cons_self ..)
          have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
          omega
      exact haux G2 hfo_ge2
    have hswap : (G2.map (fun u => fanout C (.gate u))).sum =
        sumNat (fun h => (G2.map (fun u => slotUses (C.gate h) (.gate u))).sum) C.size :=
      list_sum_sumNat_comm G2 (fun u h => slotUses (C.gate h) (.gate u)) C.size
    have hup : sumNat (fun h => (G2.map (fun u => slotUses (C.gate h) (.gate u))).sum) C.size ≤
        sumNat (fun h => if inH2 h then 2 else 0) C.size := by
      apply sumNat_le
      intro h hh
      by_cases hH2 : inH2 h = true
      · simp only [hH2, ite_true]; exact sum_slotUses_gate_le_two C h hG2_nd
      · simp only [hH2]
        -- Show every `u ∈ G2` has `slotUses (C.gate h) (.gate u) = 0`!
        have hzero : ∀ u ∈ G2, slotUses (C.gate h) (.gate u) = 0 := by
          intro u hu
          have huG : u ∈ G_list := (List.mem_filter.mp hu).1
          by_cases huse : (C.gate h).usesWire (.gate u)
          · exfalso; apply hH2
            have hnotG : inG h = false := by
              cases h' : inG h; rfl
              exact (hG_no_feed u huG h (List.contains_iff_mem.mp h') huse).elim
            have hinH_h : inH h = true := decide_eq_true ⟨hh, hnotG, u, huG, huse⟩
            have hnotH1 : inH1 h = false := by
              cases h' : inH1 h; rfl
              rcases (of_decide_eq_true h').2 with ⟨u1, hu1, hu1_use⟩
              have hu1G : u1 ∈ G_list := (List.mem_filter.mp hu1).1
              have hfo1 : fanout C (.gate u1) = 1 := beq_iff_eq.mp (List.mem_filter.mp hu1).2
              have hne : u ≠ u1 := fun e => by
                have hne1 : fanout C (.gate u) ≠ 1 := by simpa using (List.mem_filter.mp hu).2
                exact hne1 (e ▸ hfo1)
              exact (hG_no_share u huG u1 hu1G hne hfo1 h hh huse hu1_use).elim
            simp [inH2, hinH_h, hnotH1]
          · cases h1 : (C.gate h).lhs.wire == .gate u
            · cases h2 : (C.gate h).rhs.wire == .gate u
              · simp [slotUses, show (C.gate h).lhs.wire ≠ .gate u by simpa using h1,
                      show (C.gate h).rhs.wire ≠ .gate u by simpa using h2]
              · exact (huse (Or.inr (beq_iff_eq.mp h2))).elim
            · exact (huse (Or.inl (beq_iff_eq.mp h1))).elim
        have hsum0 : ∀ L : List Nat, (∀ u ∈ L, slotUses (C.gate h) (.gate u) = 0) →
            (L.map (fun u => slotUses (C.gate h) (.gate u))).sum = 0 := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons a r ih =>
            intro hz; simp [hz a (List.mem_cons_self ..), ih (fun u hu => hz u (List.mem_cons_of_mem _ hu))]
        rw [hsum0 G2 hzero]; exact Nat.le_refl 0
    have h2cnt : ∀ n, sumNat (fun h => if inH2 h then 2 else 0) n = 2 * countTrue inH2 n := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => simp only [sumNat, countTrue, ih]; cases inH2 m <;> simp <;> omega
    rw [h2cnt C.size] at hup
    omega
  -- Combine `|inH| = |inH1| + |inH2| ≥ |G1| + |G2| = r` and `|deadUnder| ≥ |inG| + |inH| ≥ 2r`!
  have hinH_eq : countTrue inH C.size = countTrue inH1 C.size + countTrue inH2 C.size := by
    have hcongr : countTrue inH C.size = countTrue (fun h => inH1 h || inH2 h) C.size := by
      apply countTrue_congr; intro h _
      cases hH : inH h
      · have h1 : inH1 h = false := by simp [inH1, hH]
        simp [inH2, hH, h1]
      · cases h1 : inH1 h <;> simp [inH2, hH, h1]
    rw [hcongr]
    exact countTrue_disjoint_add (fun h _ h1 => by simp [inH2, h1])
  have hdead_ge : countTrue inG C.size + countTrue inH C.size ≤ countTrue (deadUnder C σall) C.size := by
    rw [← countTrue_disjoint_add (fun h _ hG => by
      cases hH : inH h; rfl
      have := (of_decide_eq_true hH).2.1; rw [hG] at this; cases this)]
    apply countTrue_mono_le
    intro h hh hGH
    simp only [Bool.or_eq_true] at hGH
    rcases hGH with hG | hH
    · have hch := hG_const h (List.contains_iff_mem.mp hG)
      simp [deadUnder, hch]
    · rcases (of_decide_eq_true hH).2.2 with ⟨u, huG, huse⟩
      exact r5_fc_deadUnder_of_uses_const σall (hG_lt u huG) (hG_const u huG) huse
  have hlb_dead := deadUnder_lb hmin.1 hmin.2.1 σall (by rw [restrictPartial_assignList pairs f hnd]; exact hlb_all)
  omega

/-- **Round 4 Proposition 1b (`f1_xess_pair_rule`):**
    Special case `r = 2` requiring ONLY pairwise Cross-Essentiality (NO JNC needed!),
    guaranteeing `|deadUnder C (assign2 v1 a1 v2 a2)| ≥ 4`! -/
theorem f1_xess_pair_rule {α : Type} [DecidableEq α] {f : BoolFn α}
    {v1 v2 : α} {a1 a2 : Bool} {need lb_aa : Nat}
    (hvne : v1 ≠ v2)
    (hdep1 : DependsOn f v1) (hdep2 : DependsOn f v2)
    (hnc1 : NonConst (restrictFn f v1 (!a1))) (hnc2 : NonConst (restrictFn f v2 (!a2)))
    (hlb1 : FcLB (restrictFn f v1 (!a1)) (need - 2))
    (hlb2 : FcLB (restrictFn f v2 (!a2)) (need - 2))
    (hx12 : DependsOn (restrictFn f v1 a1) v2) (hx21 : DependsOn (restrictFn f v2 a2) v1)
    (hnc_aa : NonConst (restrictFn (restrictFn f v1 a1) v2 a2))
    (hlb_aa : FcLB (restrictFn (restrictFn f v1 a1) v2 a2) lb_aa)
    (hle : need ≤ lb_aa + 4) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep1 hnc1 hlb1 with ⟨g1, hg1, hfo1, hno1, hu1, hc1⟩
  rcases fanout1_of_restrict_lb hmin hsz hdep2 hnc2 hlb2 with ⟨g2, hg2, hfo2, hno2, hu2, hc2⟩
  have hne_g : g1 ≠ g2 :=
    f1_pair_gates_ne hmin hsz hvne hg1 hg2 hfo1 hno1 hu1 hc1 hfo2 hno2 hu2 hc2 (Or.inl (Or.inl hx12))
  let σ := assign2 v1 a1 v2 a2
  have hnc_σ : NonConst (restrictPartial f σ) := by rw [restrictPartial_assign2 f hvne]; exact hnc_aa
  have hcg1_a1 : constUnder C (assign1 v1 a1) g1 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 v1 a1) hg1 hu1 (by simp [assign1, hc1])
  have hcg2_a2 : constUnder C (assign1 v2 a2) g2 = true :=
    constUnder_of_ctrl_var hmin.1 (assign1 v2 a2) hg2 hu2 (by simp [assign1, hc2])
  have hcg1 : constUnder C σ g1 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg1 hu1 (by simp [σ, assign2, hc1])
  have hcg2 : constUnder C σ g2 = true :=
    constUnder_of_ctrl_var hmin.1 σ hg2 hu2 (by simp [σ, assign2, hvne.symm, hc2])
  have hno_og1 : C.out.wire ≠ .gate g1 := constUnder_not_out hmin.2.1 σ hnc_σ hcg1
  have hno_og2 : C.out.wire ≠ .gate g2 := constUnder_not_out hmin.2.1 σ hnc_σ hcg2
  -- Neither `g1` nor `g2` can have its ONLY consumer be the other!
  have hex_out : ∀ {a b : α} {va vb : Bool} {ga gb : Nat},
      ga < C.size → gb < C.size → ga ≠ gb →
      fanout C (.var a) = 1 → C.out.wire ≠ .var a → (C.gate ga).usesWire (.var a) →
      C.out.wire ≠ .gate ga → constUnder C (assign1 b vb) gb = true →
      DependsOn (restrictFn f b vb) a →
      ∃ h < C.size, h ≠ gb ∧ (C.gate h).usesWire (.gate ga) := by
    intro a b va vb ga gb hga hgb hne hfoa hnoa hua hno_oga hcgb hxab
    apply Classical.byContradiction; intro hno
    rcases hxab with ⟨env, hne_ev⟩
    have honlya : ∀ j < C.size, (C.gate j).usesWire (.var a) → j = ga :=
      fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hga hu hua
    rw [constUnder_iff] at hcgb
    rcases hcgb with ⟨cb, hcb⟩
    have heq := (fc_eval_eq_of_choke hmin.1 a (fun i => i == ga) (fun i => i == gb)
      (e1 := applyPartial (assign1 b vb) (update env a false))
      (e2 := applyPartial (assign1 b vb) (update env a true))
      (fun w hw => by simp [applyPartial, assign1, update, hw])
      hnoa
      (fun i _ hi => by simp only [beq_iff_eq] at hi; subst hi; exact hno_oga)
      (fun j hj hu => Or.inl (by rw [honlya j hj hu]; simp))
      (fun i _ hi j hj hu => by
        simp only [beq_iff_eq] at hi; subst hi
        by_cases hjb : j = gb; exact Or.inr (by simp [hjb]); exact (hno ⟨j, hj, hjb, hu⟩).elim)
      (fun k _ hk => by simp only [beq_iff_eq] at hk; subst hk; rw [hcb, hcb])).2
    rw [hmin.2.1] at heq
    change restrictPartial f (assign1 b vb) (update env a false) = restrictPartial f (assign1 b vb) (update env a true) at heq
    rw [restrictPartial_assign1] at heq; exact hne_ev heq
  rcases hex_out (va := a1) hg1 hg2 hne_g hfo1 hno1 hu1 hno_og1 hcg2_a2 hx21 with ⟨h1, hh1, hh1_ne_g2, hu_g1_h1⟩
  rcases hex_out (va := a2) hg2 hg1 hne_g.symm hfo2 hno2 hu2 hno_og2 hcg1_a1 hx12 with ⟨h2, hh2, hh2_ne_g1, hu_g2_h2⟩
  have hg1_lt_h1 : g1 < h1 := by
    have ⟨hl, hr⟩ := hmin.1.1 h1 hh1; rcases hu_g1_h1 with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
  have hg2_lt_h2 : g2 < h2 := by
    have ⟨hl, hr⟩ := hmin.1.1 h2 hh2; rcases hu_g2_h2 with h | h; rw [h] at hl; exact hl; rw [h] at hr; exact hr
  have h4 : 4 ≤ countTrue (deadUnder C σ) C.size := by
    by_cases hh12 : h1 = h2
    · subst h2
      -- Both inputs of `h1` are `.gate g1` and `.gate g2`, so `h1` is constant under `σ`, hence feeds a 4th gate `q`!
      have hch1 : constUnder C σ h1 = true := by
        have hwl : wireConstUnder C σ (C.gate h1).lhs.wire = true := by
          rcases hu_g1_h1 with hl | hr <;> rcases hu_g2_h2 with hl2 | hr2
          · rw [hl]; simp [wireConstUnder, hg1, hcg1]
          · rw [hl]; simp [wireConstUnder, hg1, hcg1]
          · rw [hl2]; simp [wireConstUnder, hg2, hcg2]
          · exact (hne_g (Wire.gate.inj (hr.symm.trans hr2))).elim
        have hwr : wireConstUnder C σ (C.gate h1).rhs.wire = true := by
          rcases hu_g1_h1 with hl | hr <;> rcases hu_g2_h2 with hl2 | hr2
          · exact (hne_g (Wire.gate.inj (hl.symm.trans hl2))).elim
          · rw [hr2]; simp [wireConstUnder, hg2, hcg2]
          · rw [hr]; simp [wireConstUnder, hg1, hcg1]
          · exact (hne_g (Wire.gate.inj (hr.symm.trans hr2))).elim
        exact constUnder_of_both_wireConst hmin.1 σ hh1 hwl hwr
      have hno_oh1 := constUnder_not_out hmin.2.1 σ hnc_σ hch1
      rcases min_gate_live hmin hh1 with ho | ⟨q, hh1q, hq, huq⟩
      · exact (hno_oh1 ho).elim
      have hnd4 : [g1, g2, h1, q].Nodup := by
        simp [hne_g, Nat.ne_of_lt hg1_lt_h1, show g1 ≠ q by omega,
              hh1_ne_g2.symm, show g2 ≠ q by omega, Nat.ne_of_lt hh1q]
      have hlen := r5_list_length_le_countTrue (P := deadUnder C σ) C.size hnd4 (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨hg1, by simp [deadUnder, hcg1]⟩
        · exact ⟨hg2, by simp [deadUnder, hcg2]⟩
        · exact ⟨hh1, by simp [deadUnder, hch1]⟩
        · exact ⟨hq, r5_fc_deadUnder_of_uses_const σ hh1 hch1 huq⟩)
      simpa using hlen
    · have hnd4 : [g1, g2, h1, h2].Nodup := by
        simp [hne_g, Nat.ne_of_lt hg1_lt_h1, hh2_ne_g1.symm,
              hh1_ne_g2.symm, Nat.ne_of_lt hg2_lt_h2, hh12]
      have hlen := r5_list_length_le_countTrue (P := deadUnder C σ) C.size hnd4 (fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨hg1, by simp [deadUnder, hcg1]⟩
        · exact ⟨hg2, by simp [deadUnder, hcg2]⟩
        · exact ⟨hh1, r5_fc_deadUnder_of_uses_const σ hg1 hcg1 hu_g1_h1⟩
        · exact ⟨hh2, r5_fc_deadUnder_of_uses_const σ hg2 hcg2 hu_g2_h2⟩)
      simpa using hlen
  have hlb_dead := deadUnder_lb hmin.1 hmin.2.1 σ (by rw [restrictPartial_assign2 f hvne]; exact hlb_aa)
  omega

/-! ============================================================================
    SECTION 3: Proposition 1a (`hasJncCNF_sound`) & CNF Term-Mode Rule Wrappers
    ============================================================================ -/

/-- Computable exact monotone-CNF JNC checker (Round 4 Proposition 1a). -/
def hasJncCNF (cnf : CNF) (vi : Nat) (ai : Bool) (vj : Nat) : Bool :=
  if ai then
    cnf.any (fun c => clauseContains c vi && clauseContains c vj)
  else
    cnf.any (fun ci =>
      clauseContains ci vi && !clauseContains ci vj &&
      cnf.any (fun cj =>
        clauseContains cj vj && !clauseContains cj vi &&
        !cnf.any (fun c => c.all (fun u => (u != vi && clauseContains ci u) || (u != vj && clauseContains cj u)))))

theorem hasJncCNF_sound {cnf : CNF} (hn : isNormCNF cnf = true) {vi vj : Nat} (hne : vi ≠ vj)
    {ai : Bool} (hj : hasJncCNF cnf vi ai vj = true) :
    R5HasJNC (evalCNF cnf) vi ai vj := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  cases ai
  · -- `ai = false`: clauses `ci` (`vi ∈ ci, vj ∉ ci`) and `cj` (`vj ∈ cj, vi ∉ cj`) with no clause inside `(ci \ {vi}) ∪ (cj \ {vj})`!
    simp only [hasJncCNF, Bool.false_eq_true, ite_false, List.any_eq_true, Bool.and_eq_true,
               Bool.not_eq_true'] at hj
    rcases hj with ⟨ci, hci_mem, ⟨hvi_ci, hvj_nci⟩, cj, hcj_mem, ⟨hvj_cj, hvi_ncj⟩, hno_sub⟩
    have hvi_in_ci : vi ∈ ci := (clauseContains_iff_mem (hs ci hci_mem) vi).mp hvi_ci
    have hvj_not_ci : vj ∉ ci := fun h => by rw [(clauseContains_iff_mem (hs ci hci_mem) vj).mpr h] at hvj_nci; cases hvj_nci
    have hvj_in_cj : vj ∈ cj := (clauseContains_iff_mem (hs cj hcj_mem) vj).mp hvj_cj
    have hvi_not_cj : vi ∉ cj := fun h => by rw [(clauseContains_iff_mem (hs cj hcj_mem) vi).mpr h] at hvi_ncj; cases hvi_ncj
    -- Define `env u := false` iff `u ∈ (ci \ {vi}) ∪ (cj \ {vj})`!
    let inBad : Nat → Bool := fun u => (u != vi && clauseContains ci u) || (u != vj && clauseContains cj u)
    let env : Nat → Bool := fun u => !inBad u
    have hsat_11 : evalCNF cnf (update (update env vi true) vj true) = true := by
      rw [evalCNF_iff]
      intro c hc
      rw [evalClause_iff]
      have hnot_all : c.all inBad = false := by
        cases h : c.all inBad
        · rfl
        · exfalso
          have : cnf.any (fun c => c.all inBad) = true := List.any_eq_true.mpr ⟨c, hc, h⟩
          rw [this] at hno_sub; cases hno_sub
      have hex : ∃ u ∈ c, inBad u = false := by
        apply Classical.byContradiction; intro hno
        have hall : c.all inBad = true := List.all_eq_true.mpr (fun u hu => by
          cases h : inBad u; exact (hno ⟨u, hu, h⟩).elim; rfl)
        rw [hall] at hnot_all; cases hnot_all
      rcases hex with ⟨u, huc, hub⟩
      refine ⟨u, huc, ?_⟩
      by_cases huj : u = vj
      · subst huj; simp [update]
      · by_cases hui : u = vi
        · subst hui; simp [update, huj]
        · simp [update, huj, hui, env, hub]
    have hci_false : evalCNF cnf (update (update env vj true) vi false) = false := by
      cases h : evalCNF cnf (update (update env vj true) vi false)
      · rfl
      · exfalso
        have hce := (evalCNF_iff cnf _).mp h ci hci_mem
        rcases (evalClause_iff ci _).mp hce with ⟨u, huci, hu⟩
        by_cases hui : u = vi
        · subst hui; simp [update] at hu
        · have huj : u ≠ vj := fun e => hvj_not_ci (e ▸ huci)
          simp only [update, hui, huj, ite_false, env, inBad,
                     (clauseContains_iff_mem (hs ci hci_mem) u).mpr huci] at hu
          simp [hui] at hu
    have hcj_false : evalCNF cnf (update (update env vi true) vj false) = false := by
      cases h : evalCNF cnf (update (update env vi true) vj false)
      · rfl
      · exfalso
        have hce := (evalCNF_iff cnf _).mp h cj hcj_mem
        rcases (evalClause_iff cj _).mp hce with ⟨u, hucj, hu⟩
        by_cases huj : u = vj
        · subst huj; simp [update] at hu
        · have hui : u ≠ vi := fun e => hvi_not_cj (e ▸ hucj)
          simp only [update, huj, hui, ite_false, env, inBad,
                     (clauseContains_iff_mem (hs cj hcj_mem) u).mpr hucj] at hu
          simp [huj] at hu
    refine ⟨env, ⟨true, ?_⟩, ?_⟩
    · rw [hci_false, update_comm env hne.symm, hsat_11]; simp
    · simp only [Bool.not_false]; rw [hcj_false, hsat_11]; simp
  · -- `ai = true`: single clause `c0 ∈ cnf` with `{vi, vj} ⊆ c0`!
    simp only [hasJncCNF, ite_true, List.any_eq_true, Bool.and_eq_true] at hj
    rcases hj with ⟨c0, hc0_mem, hvi_c0, hvj_c0⟩
    have hvi_in : vi ∈ c0 := (clauseContains_iff_mem (hs c0 hc0_mem) vi).mp hvi_c0
    have hvj_in : vj ∈ c0 := (clauseContains_iff_mem (hs c0 hc0_mem) vj).mp hvj_c0
    let env : Nat → Bool := fun u => !clauseContains c0 u
    have h00_false : evalCNF cnf (update (update env vi false) vj false) = false := by
      cases h : evalCNF cnf (update (update env vi false) vj false)
      · rfl
      · exfalso
        have hce := (evalCNF_iff cnf _).mp h c0 hc0_mem
        rcases (evalClause_iff c0 _).mp hce with ⟨u, huc0, hu⟩
        by_cases huj : u = vj
        · subst huj; simp [update] at hu
        · by_cases hui : u = vi
          · subst hui; simp [update, huj] at hu
          · simp [update, huj, hui, env, (clauseContains_iff_mem (hs c0 hc0_mem) u).mpr huc0] at hu
    have hsat_of : ∀ e : Nat → Bool, (∀ u, u ∉ c0 → e u = true) → (e vi = true ∨ e vj = true) → evalCNF cnf e = true := by
      intro e hout hdisj
      rw [evalCNF_iff]
      intro c hc
      rw [evalClause_iff]
      by_cases hcc0 : c = c0
      · subst hcc0
        rcases hdisj with hi | hj
        · exact ⟨vi, hvi_in, hi⟩
        · exact ⟨vj, hvj_in, hj⟩
      · have hnirr := isNormCNF_irredundant hn c0 hc0_mem c hc hcc0
        have hex : ∃ u ∈ c, u ∉ c0 := Classical.byContradiction fun hno =>
          hnirr (fun u huc => Classical.byContradiction fun hnot => hno ⟨u, huc, hnot⟩)
        rcases hex with ⟨u, huc, hunc⟩
        exact ⟨u, huc, hout u hunc⟩
    have hout_upd : ∀ (b1 b2 : Bool) (u : Nat), u ∉ c0 → update (update env vi b1) vj b2 u = true := by
      intro b1 b2 u hunc
      have hui : u ≠ vi := fun e => hunc (e ▸ hvi_in)
      have huj : u ≠ vj := fun e => hunc (e ▸ hvj_in)
      have hcc : clauseContains c0 u = false := by
        cases h : clauseContains c0 u; rfl; exact (hunc ((clauseContains_iff_mem (hs c0 hc0_mem) u).mp h)).elim
      simp [update, huj, hui, env, hcc]
    have h10_true : evalCNF cnf (update (update env vj false) vi true) = true := by
      rw [update_comm env hne.symm]
      exact hsat_of _ (hout_upd true false) (Or.inl (by simp [update, hne]))
    have h01_true : evalCNF cnf (update (update env vi false) vj true) = true :=
      hsat_of _ (hout_upd false true) (Or.inr (by simp [update]))
    refine ⟨env, ⟨false, ?_⟩, ?_⟩
    · rw [update_comm env hne.symm, h00_false, h10_true]; simp
    · simp only [Bool.not_true]; rw [h00_false, h01_true]; simp

/-- Pure-kernel CNF wrapper for `F1_XESS_PAIR` (Proposition 1b). -/
theorem r5_cnf_f1_xess_pair {f fn1 fn2 fc1 fc2 faa : CNF} {v1 v2 : Nat} {a1 a2 : Bool}
    {need n1 n2 naa : Nat}
    (hvne : (v1 != v2) = true)
    (hn : isNormCNF f = true) (hnc1_n : isNormCNF fc1 = true) (hnc2_n : isNormCNF fc2 = true)
    (hdep1 : cnfDependsOn f v1 = true) (hdep2 : cnfDependsOn f v2 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrn2 : restrictCNF f v2 (!a2) = fn2)
    (hrc1 : restrictCNF f v1 a1 = fc1) (hrc2 : restrictCNF f v2 a2 = fc2)
    (hraa : restrictCNF fc1 v2 a2 = faa)
    (hx12 : cnfDependsOn fc1 v2 = true) (hx21 : cnfDependsOn fc2 v1 = true)
    (hnc_n1 : cnfNonConst fn1 = true) (hnc_n2 : cnfNonConst fn2 = true) (hnc_aa : cnfNonConst faa = true)
    (hle1 : Nat.ble (need - 2) n1 = true) (hle2 : Nat.ble (need - 2) n2 = true)
    (hle : Nat.ble need (naa + 4) = true)
    (hpr1 : FcLB (evalCNF fn1) n1) (hpr2 : FcLB (evalCNF fn2) n2) (hpaa : FcLB (evalCNF faa) naa) :
    FcLB (evalCNF f) need := by
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hs1 := fun c hc => (isNormCNF_clauses hnc1_n c hc).2
  have hs2 := fun c hc => (isNormCNF_clauses hnc2_n c hc).2
  have heq_n1 := restrictFn_eq_evalCNF hn hrn1
  have heq_n2 := restrictFn_eq_evalCNF hn hrn2
  have heq_c1 := restrictFn_eq_evalCNF hn hrc1
  have heq_c2 := restrictFn_eq_evalCNF hn hrc2
  have heq_aa : restrictFn (restrictFn (evalCNF f) v1 a1) v2 a2 = evalCNF faa := by
    rw [heq_c1]; exact restrictFn_eq_evalCNF hnc1_n hraa
  apply f1_xess_pair_rule (bne_iff_ne.mp hvne)
    ((isNormCNF_dependsOn_iff hn v1).mpr ((cnfDependsOn_iff_mem_essVars hs v1).mp hdep1))
    ((isNormCNF_dependsOn_iff hn v2).mpr ((cnfDependsOn_iff_mem_essVars hs v2).mp hdep2))
    (by rw [heq_n1]; exact cnfNonConst_sound hnc_n1)
    (by rw [heq_n2]; exact cnfNonConst_sound hnc_n2)
    (by rw [heq_n1]; exact fcLB_mono hpr1 (Nat.le_of_ble_eq_true hle1))
    (by rw [heq_n2]; exact fcLB_mono hpr2 (Nat.le_of_ble_eq_true hle2))
    (by rw [heq_c1]; exact (isNormCNF_dependsOn_iff hnc1_n v2).mpr ((cnfDependsOn_iff_mem_essVars hs1 v2).mp hx12))
    (by rw [heq_c2]; exact (isNormCNF_dependsOn_iff hnc2_n v1).mpr ((cnfDependsOn_iff_mem_essVars hs2 v1).mp hx21))
    (by rw [heq_aa]; exact cnfNonConst_sound hnc_aa)
    (by rw [heq_aa]; exact hpaa)
    (Nat.le_of_ble_eq_true hle)

/-- Iterated `restrictCNF` along a list of `(var, Bool)` pairs, plus computable sortedness/normality checker. -/
def r5RestrictCNFList (f : CNF) : List (Nat × Bool) → CNF
  | [] => f
  | (v, a) :: rest => r5RestrictCNFList (restrictCNF f v a) rest

def checkRestrictListNorm (f : CNF) : List (Nat × Bool) → Bool
  | [] => isNormCNF f
  | (v, a) :: rest => isNormCNF f && checkRestrictListNorm (restrictCNF f v a) rest

theorem restrictList_eq_evalCNFList :
    ∀ (pairs : List (Nat × Bool)) (f : CNF), checkRestrictListNorm f pairs = true →
      r5RestrictList (evalCNF f) pairs = evalCNF (r5RestrictCNFList f pairs) := by
  intro pairs
  induction pairs with
  | nil => intro f _; rfl
  | cons p rest ih =>
    intro f hn
    rcases p with ⟨v, a⟩
    simp only [checkRestrictListNorm, Bool.and_eq_true] at hn
    simp only [r5RestrictList, r5RestrictCNFList]
    rw [restrictFn_eq_evalCNF hn.1 rfl]
    exact ih (restrictCNF f v a) hn.2

/-- Computable `Nodup` check on `List Nat`. -/
def r5CheckNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && r5CheckNodupNat xs

theorem r5_nodup_of_checkNodupNat : ∀ {L : List Nat}, r5CheckNodupNat L = true → L.Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [r5CheckNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    rw [List.contains_iff_mem.mpr hm] at h; cases h.1

/-- Computable pairwise Cross-Essentiality + JNC check for `F1_CASCADE` on normalized CNF! -/
def checkCascadePairs (f : CNF) (pairs : List (Nat × Bool)) : Bool :=
  r5CheckNodupNat (pairs.map Prod.fst) &&
  checkRestrictListNorm f pairs &&
  pairs.all (fun p => cnfDependsOn f p.1 && cnfNonConst (restrictCNF f p.1 (!p.2))) &&
  pairs.all (fun p1 =>
    let fc1 := restrictCNF f p1.1 p1.2
    isNormCNF fc1 &&
    pairs.all (fun p2 =>
      (p1.1 == p2.1) || (cnfDependsOn fc1 p2.1 && hasJncCNF f p1.1 p1.2 p2.1)))

/-- Pure-kernel CNF wrapper for `F1_CASCADE` (`f1_semantic_cascade_rule`)! -/
theorem r5_cnf_f1_cascade {f fall : CNF} {pairs : List (Nat × Bool)} {need lb_all : Nat}
    (hn : isNormCNF f = true)
    (hchk : checkCascadePairs f pairs = true)
    (hrall : r5RestrictCNFList f pairs = fall)
    (hnc_all : cnfNonConst fall = true)
    (hle : Nat.ble need (lb_all + 2 * pairs.length) = true)
    (hlb_na : ∀ p ∈ pairs, FcLB (evalCNF (restrictCNF f p.1 (!p.2))) (need - 2))
    (hlb_all : FcLB (evalCNF fall) lb_all) :
    FcLB (evalCNF f) need := by
  simp only [checkCascadePairs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  have hs := fun c hc => (isNormCNF_clauses hn c hc).2
  have hnd : (pairs.map Prod.fst).Nodup := r5_nodup_of_checkNodupNat hchk.1.1.1
  have heq_all : r5RestrictList (evalCNF f) pairs = evalCNF fall := by
    rw [restrictList_eq_evalCNFList pairs f hchk.1.1.2, hrall]
  apply f1_semantic_cascade_rule hnd
    (fun p hp => (isNormCNF_dependsOn_iff hn p.1).mpr ((cnfDependsOn_iff_mem_essVars hs p.1).mp (hchk.1.2 p hp).1))
    (fun p hp => by rw [restrictFn_eq_evalCNF hn rfl]; exact cnfNonConst_sound (hchk.1.2 p hp).2)
    (fun p hp => by rw [restrictFn_eq_evalCNF hn rfl]; exact hlb_na p hp)
    (fun p1 hp1 p2 hp2 hne => by
      have hnc1 : isNormCNF (restrictCNF f p1.1 p1.2) = true := (hchk.2 p1 hp1).1
      have h12 := ((hchk.2 p1 hp1).2 p2 hp2).resolve_left hne
      have hs1 := fun c hc => (isNormCNF_clauses hnc1 c hc).2
      rw [restrictFn_eq_evalCNF hn rfl]
      exact (isNormCNF_dependsOn_iff hnc1 p2.1).mpr ((cnfDependsOn_iff_mem_essVars hs1 p2.1).mp h12.1))
    (fun p1 hp1 p2 hp2 hne => by
      have h12 := ((hchk.2 p1 hp1).2 p2 hp2).resolve_left hne
      exact hasJncCNF_sound hn hne h12.2)
    (by rw [heq_all]; exact cnfNonConst_sound hnc_all)
    (by rw [heq_all]; exact hlb_all)
    (Nat.le_of_ble_eq_true hle)

/-! ============================================================================
    SECTION 4: `K2mGraph`, `bookGraph`, `r5StarGraph`, and `K2m_bare_ge_3m_sub_1`
    ============================================================================ -/

/-- Complete bipartite graph `K_{2, m}`:
    - Vertices: `0, 1` on the left; `2, ..., m + 1` on the right (`n = m + 2`).
    - Edges: `0 .. m - 1` are `(0, 2 + i)` (`a_i`); `m .. 2 * m - 1` are `(1, 2 + i)` (`b_i`). -/
def K2mGraph (m : Nat) : FinGraph where
  n := m + 2
  edges := (List.range m).map (fun i => (0, 2 + i)) ++ (List.range m).map (fun i => (1, 2 + i))
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
      have := List.mem_range.mp hi; omega
    · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
      have := List.mem_range.mp hi; omega
  wf_nodup := by
    have hnd1 : ((List.range m).map (fun i => (0, 2 + i))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (0, 2 + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro h; rw [List.nodup_cons] at h
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have hba : b = a := by have := congrArg Prod.snd hab; omega
          exact h.1 (hba ▸ hb)
      exact haux _ List.nodup_range
    have hnd2 : ((List.range m).map (fun i => (1, 2 + i))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (1, 2 + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro h; rw [List.nodup_cons] at h
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have hba : b = a := by have := congrArg Prod.snd hab; omega
          exact h.1 (hba ▸ hb)
      exact haux _ List.nodup_range
    refine List.nodup_append.mpr ⟨hnd1, hnd2, fun e1 h1 e2 h2 => ?_⟩
    rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
    intro heq; cases congrArg Prod.fst heq
  wf_no_rev := by
    intro e he
    rw [List.mem_append] at he ⊢
    rcases he with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
      rintro (h | h)
      · rcases List.mem_map.mp h with ⟨j, _, hj⟩; have := congrArg Prod.fst hj; omega
      · rcases List.mem_map.mp h with ⟨j, _, hj⟩; have := congrArg Prod.fst hj; omega
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      rintro (h | h)
      · rcases List.mem_map.mp h with ⟨j, _, hj⟩; have := congrArg Prod.fst hj; omega
      · rcases List.mem_map.mp h with ⟨j, _, hj⟩; have := congrArg Prod.fst hj; omega

/-- Book graph `B_m` (`m` triangles sharing the spine edge `(0, 1)`):
    - Vertices: `0, 1` (spine endpoints); `2, ..., m + 1` (page tips), `n = m + 2`.
    - Edges: `0` is `(0, 1)` (spine); `1 .. m` are `(0, 2 + i)`; `m + 1 .. 2 * m` are `(1, 2 + i)`. -/
def bookGraph (m : Nat) : FinGraph where
  n := m + 2
  edges := (0, 1) :: (K2mGraph m).edges
  wf_lt := by
    intro e he; rw [List.mem_cons] at he
    rcases he with rfl | h
    · omega
    · exact (K2mGraph m).wf_lt e h
  wf_nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, (K2mGraph m).wf_nodup⟩
    simp only [K2mGraph, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨i, _, h⟩ | ⟨i, _, h⟩
    · have := congrArg Prod.snd h; omega
    · have := congrArg Prod.fst h; omega
  wf_no_rev := by
    intro e he; rw [List.mem_cons] at he
    rcases he with rfl | h
    · rw [List.mem_cons]
      rintro (h0 | h1)
      · cases congrArg Prod.fst h0
      · simp only [K2mGraph, List.mem_append, List.mem_map] at h1
        rcases h1 with ⟨i, _, h'⟩ | ⟨i, _, h'⟩
        · have := congrArg Prod.fst h'; omega
        · have := congrArg Prod.snd h'; omega
    · rw [List.mem_cons]
      rintro (h0 | h1)
      · simp only [K2mGraph, List.mem_append, List.mem_map] at h
        rcases h with ⟨i, _, h'⟩ | ⟨i, _, h'⟩
        · have := congrArg Prod.fst h0; have := congrArg Prod.snd h'; omega
        · have := congrArg Prod.fst h0; have := congrArg Prod.snd h'; omega
      · exact (K2mGraph m).wf_no_rev e h h1

/-- Star graph `K_{1, k}`: hub `0`, leaves `1 .. k` (`n = k + 1`, edges `(0, 1 + i)` for `i < k`). -/
def r5StarGraph (k : Nat) : FinGraph where
  n := k + 1
  edges := (List.range k).map (fun i => (0, 1 + i))
  wf_lt := by
    intro e he; rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi; omega
  wf_nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (0, 1 + i))).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih h.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba : b = a := by have := congrArg Prod.snd hab; omega
        exact h.1 (hba ▸ hb)
    exact haux _ List.nodup_range
  wf_no_rev := by
    intro e he; rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    intro hm; rcases List.mem_map.mp hm with ⟨j, _, hj⟩
    have := congrArg Prod.fst hj; omega

theorem r5StarGraph_isForest (k : Nat) : IsForest (r5StarGraph k) := by
  rintro ⟨u, v, L, hlen, hsp, hhead, hlast, hclose⟩
  have hadj_iff : ∀ a b, (r5StarGraph k).adj a b ↔
      (a = 0 ∧ 1 ≤ b ∧ b ≤ k) ∨ (b = 0 ∧ 1 ≤ a ∧ a ≤ k) := by
    intro a b
    simp only [FinGraph.adj, r5StarGraph, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, by omega, by omega⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, by omega, by omega⟩
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · exact Or.inl ⟨b - 1, by omega, Prod.ext rfl (by omega)⟩
      · exact Or.inr ⟨a - 1, by omega, Prod.ext rfl (by omega)⟩
  cases L with
  | nil => simp at hlen
  | cons a r1 =>
    cases r1 with
    | nil => simp at hlen
    | cons b r2 =>
      cases r2 with
      | nil => simp at hlen
      | cons c r3 =>
        have hnd := hsp.1
        have hch := hsp.2.2
        simp only [IsWalk] at hch
        have h01 := (hadj_iff a b).mp hch.1
        have h12 := (hadj_iff b c).mp hch.2.1
        rw [List.nodup_cons] at hnd
        have hac : a ≠ c := fun e => hnd.1 (by simp [e])
        rcases h01 with ⟨ha0, hb1, _⟩ | ⟨hb0, ha1, _⟩
        · rcases h12 with ⟨hb0, _, _⟩ | ⟨hc0, _, _⟩
          · omega
          · exact hac (ha0.trans hc0.symm)
        · cases r3 with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            subst hhead; subst hlast
            have hca := (hadj_iff c a).mp hclose
            rcases h12 with ⟨_, hc1, _⟩ | ⟨hc0, _, _⟩
            · rcases hca with ⟨hc0, _, _⟩ | ⟨ha0, _, _⟩ <;> omega
            · omega
          | cons d r4 =>
            have h23 := (hadj_iff c d).mp hch.2.2.1
            have hnd1 := hnd.2
            rw [List.nodup_cons] at hnd1
            have hbd : b ≠ d := fun e => hnd1.1 (by simp [e])
            rcases h12 with ⟨_, hc1, _⟩ | ⟨hc0, _, _⟩
            · rcases h23 with ⟨hc0, _, _⟩ | ⟨hd0, _, _⟩
              · omega
              · exact hbd (hb0.trans hd0.symm)
            · omega

theorem r5StarGraph_nu {k : Nat} (hk : 1 ≤ k) : (r5StarGraph k).nu = 1 := by
  apply Nat.le_antisymm
  · rcases exists_max_matching (r5StarGraph k) with ⟨M, hM, hlen⟩
    rw [← hlen]
    cases M with
    | nil => simp
    | cons j1 rest =>
      cases rest with
      | nil => simp
      | cons j2 tail =>
        exfalso
        have hj1 := hM.2.1 j1 (List.mem_cons_self ..)
        have hj2 := hM.2.1 j2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne : j1 ≠ j2 := by
          have hnd := hM.1; rw [List.nodup_cons] at hnd
          intro e; subst e; exact hnd.1 (List.mem_cons_self ..)
        have hdisj := hM.2.2 j1 (List.mem_cons_self ..) j2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hne hj1 hj2
        have he1 : ((r5StarGraph k).edges[j1]'hj1).1 = 0 := by
          simp [r5StarGraph]
        have he2 : ((r5StarGraph k).edges[j2]'hj2).1 = 0 := by
          simp [r5StarGraph]
        exact hdisj.1 (he1.trans he2.symm)
  · have hM : (r5StarGraph k).IsMatching [0] := by
      refine ⟨by simp, fun j hj => ?_, fun j1 h1 j2 h2 hne => ?_⟩
      · simp at hj; subst hj; simp [r5StarGraph]; omega
      · simp at h1 h2; subst h1; subst h2; exact (hne rfl).elim
    exact matching_le_nu hM

theorem r5StarGraph_phi {k : Nat} (hk : 1 ≤ k) : (r5StarGraph k).phi = 3 * k - 1 := by
  unfold FinGraph.phi
  rw [r5StarGraph_nu hk]
  simp only [r5StarGraph, List.length_map, List.length_range]
  omega

theorem r5StarGraph_deg_leaf {k i : Nat} (hi : i < k) : (r5StarGraph k).deg (1 + i) = 1 := by
  have heq : incidentEdgeIdxsAux (r5StarGraph k).edges 0 (1 + i) = [i] := by
    have haux : ∀ (n : Nat) (idx : Nat),
        incidentEdgeIdxsAux ((List.range n).map (fun t => (0, 1 + idx + t))) idx (1 + i) =
        if idx ≤ i ∧ i < idx + n then [i] else [] := by
      intro n; induction n with
      | zero => intro idx; simp [incidentEdgeIdxsAux]
      | succ n ih =>
        intro idx
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        have hmap : List.map ((fun t => (0, 1 + idx + t)) ∘ Nat.succ) (List.range n) =
                    (List.range n).map (fun t => (0, 1 + (idx + 1) + t)) := by
          apply List.map_congr_left; intro t _; exact Prod.ext rfl (by simp only [Function.comp]; omega)
        rw [hmap, incidentEdgeIdxsAux, ih (idx + 1)]
        by_cases h : idx = i
        · subst h
          have hinc : edgeIncident (0, 1 + idx) (1 + idx) = true := by simp [edgeIncident]
          have h1 : idx ≤ idx ∧ idx < idx + (n + 1) := by omega
          have h2 : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + n) := by omega
          simp [hinc, h1, h2]
        · have hinc : edgeIncident (0, 1 + idx) (1 + i) = false := by
            simp [edgeIncident]; omega
          have hiff : (idx + 1 ≤ i ∧ i < idx + 1 + n) ↔ (idx ≤ i ∧ i < idx + (n + 1)) := by omega
          simp [hinc, hiff]
    simpa [r5StarGraph, hi] using haux k 0
  simp [FinGraph.deg, incidentEdgeIdxs, heq]

theorem r5StarGraph_deg_hub {k : Nat} : (r5StarGraph k).deg 0 = k := by
  have haux : ∀ (L : List Nat) (idx : Nat),
      (incidentEdgeIdxsAux (L.map (fun t => (0, 1 + t))) idx 0).length = L.length := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons a r ih =>
      intro idx; simp [incidentEdgeIdxsAux, edgeIncident, ih (idx + 1)]
  simpa [FinGraph.deg, incidentEdgeIdxs, r5StarGraph] using haux (List.range k) 0

theorem r5StarGraph_protected_iff (k : Nat) (env : Nat → Bool) :
    protectedFn (r5StarGraph k) env = true ↔
      (env 0 = true ∨ ∃ i < k, env (k + 1 + i) = true) ∧
      (∀ i < k, env (1 + i) = true ∨ env (k + 1 + i) = true) := by
  rw [protectedFn_iff]
  simp only [r5StarGraph, List.length_map, List.length_range]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · rcases h 0 (by omega) with h0 | ⟨j, hj, hinc, hev⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, hj, hev⟩
    · rcases h (1 + i) (by omega) with hi' | ⟨j, hj, hinc, hev⟩
      · exact Or.inl hi'
      · simp only [List.getElem_map, List.getElem_range, edgeIncident, Bool.or_eq_true, beq_iff_eq] at hinc
        have hji : j = i := by omega
        subst hji; exact Or.inr hev
  · rintro ⟨h0, hL⟩ v hv
    by_cases hv0 : v = 0
    · subst hv0
      rcases h0 with h0' | ⟨i, hi, hev⟩
      · exact Or.inl h0'
      · exact Or.inr ⟨i, hi, by simp [edgeIncident], hev⟩
    · rcases hL (v - 1) (by omega) with hlv | hev
      · exact Or.inl (by simpa [show 1 + (v - 1) = v by omega] using hlv)
      · exact Or.inr ⟨v - 1, by omega, by simp [edgeIncident]; omega, hev⟩

theorem K2mGraph_edges_len (m : Nat) : (K2mGraph m).edges.length = 2 * m := by
  simp [K2mGraph]; omega

theorem K2mGraph_edge_a {m i : Nat} (hi : i < m) (h : i < (K2mGraph m).edges.length) :
    (K2mGraph m).edges[i]'h = (0, 2 + i) := by
  simp only [K2mGraph]
  rw [List.getElem_append_left (by simp; exact hi)]
  simp

theorem K2mGraph_edge_b {m i : Nat} (h : m + i < (K2mGraph m).edges.length) :
    (K2mGraph m).edges[m + i]'h = (1, 2 + i) := by
  simp only [K2mGraph]
  rw [List.getElem_append_right (by simp)]
  simp [Nat.add_sub_cancel_left]

theorem K2mGraph_edge_ge {m j : Nat} (hge : m ≤ j) (h : j < (K2mGraph m).edges.length) :
    (K2mGraph m).edges[j]'h = (1, 2 + (j - m)) := by
  simp only [K2mGraph]
  rw [List.getElem_append_right (by simp; exact hge)]
  simp

theorem coverFn_K2mGraph_iff (m : Nat) (env : Nat → Bool) :
    coverFn (K2mGraph m) env = true ↔
      (∃ i < m, env i = true) ∧
      (∃ i < m, env (m + i) = true) ∧
      (∀ i < m, env i = true ∨ env (m + i) = true) := by
  rw [coverFn_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rcases h 0 (by simp [K2mGraph]) with ⟨j, hj, hinc, hev⟩
      by_cases hjm : j < m
      · exact ⟨j, hjm, hev⟩
      · rw [K2mGraph_edge_ge (by omega) hj] at hinc
        simp [edgeIncident] at hinc
    · rcases h 1 (by simp [K2mGraph]) with ⟨j, hj, hinc, hev⟩
      have hj2 : j < 2 * m := by rw [K2mGraph_edges_len] at hj; exact hj
      by_cases hjm : j < m
      · rw [K2mGraph_edge_a hjm] at hinc; simp [edgeIncident] at hinc; omega
      · exact ⟨j - m, by omega, by simpa [show m + (j - m) = j by omega] using hev⟩
    · rcases h (2 + i) (by simp [K2mGraph]; omega) with ⟨j, hj, hinc, hev⟩
      have hj2 : j < 2 * m := by rw [K2mGraph_edges_len] at hj; exact hj
      by_cases hjm : j < m
      · rw [K2mGraph_edge_a hjm] at hinc
        simp only [edgeIncident, Bool.or_eq_true, beq_iff_eq] at hinc
        have hji : j = i := by omega
        subst hji; exact Or.inl hev
      · rw [K2mGraph_edge_ge (by omega) hj] at hinc
        simp only [edgeIncident, Bool.or_eq_true, beq_iff_eq] at hinc
        have hji : j - m = i := by omega
        exact Or.inr (by simpa [show m + i = j by omega] using hev)
  · rintro ⟨⟨i0, hi0, h0⟩, ⟨i1, hi1, h1⟩, hp⟩ v hv
    simp only [K2mGraph] at hv
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨i0, by rw [K2mGraph_edges_len]; omega, by rw [K2mGraph_edge_a hi0]; simp [edgeIncident], h0⟩
    · by_cases hv1 : v = 1
      · subst hv1
        exact ⟨m + i1, by rw [K2mGraph_edges_len]; omega, by rw [K2mGraph_edge_b]; simp [edgeIncident], h1⟩
      · have hi : v - 2 < m := by omega
        rcases hp (v - 2) hi with ha | hb
        · exact ⟨v - 2, by rw [K2mGraph_edges_len]; omega,
            by rw [K2mGraph_edge_a hi]; simp [edgeIncident]; omega, ha⟩
        · exact ⟨m + (v - 2), by rw [K2mGraph_edges_len]; omega,
            by rw [K2mGraph_edge_b]; simp [edgeIncident]; omega, hb⟩

/-- **Infinite Bare `K_{2,m}` Lower Bound (Round 5 Theorem 7A):**
    For all `m ≥ 3`, `FcLB (coverFn (K2mGraph m)) (3 * m - 1)`. -/
theorem K2m_bare_ge_3m_sub_1 (m : Nat) (hm : 3 ≤ m) :
    FcLB (coverFn (K2mGraph m)) (3 * m - 1) := by
  let f := coverFn (K2mGraph m)
  -- Helper: swapping sides `(a_i ↔ b_i)` is an automorphism of `coverFn (K2mGraph m)`!
  let swapSide : Nat → Nat := fun v => if v < m then m + v else if v < 2 * m then v - m else v
  have hswap_inv : ∀ v, swapSide (swapSide v) = v := by
    intro v; simp only [swapSide]
    by_cases h1 : v < m
    · simp [h1, show ¬ (m + v < m) by omega, show m + v < 2 * m by omega]
    · by_cases h2 : v < 2 * m
      · simp [h1, h2, show v - m < m by omega]; omega
      · simp [h1, h2]
  have hswap_eq : ∀ env, f (fun v => env (swapSide v)) = f env := by
    intro env; apply Bool.eq_iff_iff.mpr
    rw [coverFn_K2mGraph_iff, coverFn_K2mGraph_iff]
    constructor
    · rintro ⟨⟨i0, hi0, h0⟩, ⟨i1, hi1, h1⟩, hp⟩
      simp only [swapSide, hi0, ite_true, show ¬ (m + i1 < m) by omega,
                 show m + i1 < 2 * m by omega, ite_false, Nat.add_sub_cancel_left] at h0 h1
      refine ⟨⟨i1, hi1, h1⟩, ⟨i0, hi0, h0⟩, fun i hi => ?_⟩
      rcases hp i hi with ha | hb
      · simp only [swapSide, hi, ite_true] at ha; exact Or.inr ha
      · simp only [swapSide, show ¬ (m + i < m) by omega, show m + i < 2 * m by omega,
                   ite_false, ite_true, Nat.add_sub_cancel_left] at hb
        exact Or.inl hb
    · rintro ⟨⟨i0, hi0, h0⟩, ⟨i1, hi1, h1⟩, hp⟩
      refine ⟨⟨i1, hi1, by simp [swapSide, hi1, h1]⟩,
              ⟨i0, hi0, by simp [swapSide, show ¬ (m + i0 < m) by omega, show m + i0 < 2 * m by omega, h0]⟩,
              fun i hi => ?_⟩
      rcases hp i hi with ha | hb
      · exact Or.inr (by simp [swapSide, show ¬ (m + i < m) by omega, show m + i < 2 * m by omega, ha])
      · exact Or.inl (by simp [swapSide, hi, hb])
  -- Helper: `a_i = true` cofactor has `FcLB ≥ 3 * m - 4` AND is `NonConst` (via `r5StarGraph (m - 1)`!)
  have ha_true : ∀ i < m, NonConst (restrictFn f i true) ∧ FcLB (restrictFn f i true) (3 * m - 4) := by
    intro i hi
    -- Map `r5StarGraph (m - 1)` variables into `K2mGraph m` variables:
    -- `0` (hub switch) ↦ `m + i` (`b_i`)
    -- `1 + k` (leaf switch, `k < m - 1`) ↦ `skip i k` (`a_j`, `j ≠ i`)
    -- `m + k` (star edge, `k < m - 1`) ↦ `m + skip i k` (`b_j`, `j ≠ i`)
    let skip : Nat → Nat := fun k => if k < i then k else k + 1
    let unskip : Nat → Nat := fun j => if j < i then j else j - 1
    have hskip_lt : ∀ k < m - 1, skip k < m ∧ skip k ≠ i := fun k hk => by
      simp only [skip]; split <;> omega
    have hunskip_lt : ∀ j < m, j ≠ i → unskip j < m - 1 ∧ skip (unskip j) = j := fun j hj hji => by
      simp only [unskip, skip]; split <;> (try split) <;> omega
    -- Inverse map `ψ : Nat → Nat` sending `K2mGraph` vars to `r5StarGraph (m - 1)` vars:
    let ψ : Nat → Nat := fun v =>
      if v < m then (if v = i then 0 else 1 + unskip v)
      else if v < 2 * m then (if v - m = i then 0 else m + unskip (v - m))
      else 0
    have heq_star : ∀ env, restrictFn f i true (fun v => env (ψ v)) = protectedFn (r5StarGraph (m - 1)) env := by
      intro env; apply Bool.eq_iff_iff.mpr
      rw [restrictFn, coverFn_K2mGraph_iff, r5StarGraph_protected_iff]
      have hmn : m - 1 + 1 = m := by omega
      simp only [hmn]
      constructor
      · rintro ⟨_, ⟨j1, hj1, h1⟩, hp⟩
        refine ⟨?_, fun k hk => ?_⟩
        · by_cases hj1i : j1 = i
          · subst hj1i
            simp only [update, show m + j1 ≠ j1 by omega, ite_false, ψ,
                       show ¬ (m + j1 < m) by omega, show m + j1 < 2 * m by omega,
                       Nat.add_sub_cancel_left, ite_true] at h1
            exact Or.inl h1
          · simp only [update, show m + j1 ≠ i by omega, ite_false, ψ,
                       show ¬ (m + j1 < m) by omega, show m + j1 < 2 * m by omega,
                       Nat.add_sub_cancel_left, hj1i, ite_true] at h1
            exact Or.inr ⟨unskip j1, (hunskip_lt j1 hj1 hj1i).1, h1⟩
        · have ⟨hsk_lt, hsk_ne⟩ := hskip_lt k hk
          have hun_sk : unskip (skip k) = k := by simp only [unskip, skip]; split <;> (try split) <;> omega
          rcases hp (skip k) hsk_lt with ha | hb
          · simp only [update, hsk_ne, ite_false, ψ, hsk_lt, ite_true, hun_sk] at ha
            exact Or.inl ha
          · simp only [update, show m + skip k ≠ i by omega, ite_false, ψ,
                       show ¬ (m + skip k < m) by omega, show m + skip k < 2 * m by omega,
                       Nat.add_sub_cancel_left, hsk_ne, ite_true, hun_sk] at hb
            exact Or.inr hb
      · rintro ⟨h0, hL⟩
        refine ⟨⟨i, hi, by simp [update]⟩, ?_, fun j hj => ?_⟩
        · rcases h0 with h0' | ⟨k, hk, hev⟩
          · exact ⟨i, hi, by simp [update, show m ≠ 0 by omega, ψ,
              show ¬ (m + i < m) by omega, show m + i < 2 * m by omega, h0']⟩
          · have ⟨hsk_lt, hsk_ne⟩ := hskip_lt k hk
            have hun_sk : unskip (skip k) = k := by simp only [unskip, skip]; split <;> (try split) <;> omega
            exact ⟨skip k, hsk_lt, by simp [update, show m + skip k ≠ i by omega, ψ,
              show ¬ (m + skip k < m) by omega, show m + skip k < 2 * m by omega, hsk_ne, hun_sk, hev]⟩
        · by_cases hji : j = i
          · subst hji; exact Or.inl (by simp [update])
          · have ⟨hu_lt, _⟩ := hunskip_lt j hj hji
            rcases hL (unskip j) hu_lt with hlv | hev
            · exact Or.inl (by simp [update, hji, ψ, hj, hlv])
            · exact Or.inr (by simp [update, show m + j ≠ i by omega, ψ,
                show ¬ (m + j < m) by omega, show m + j < 2 * m by omega, hji, hev])
    have hlb_star : FcLB (protectedFn (r5StarGraph (m - 1))) (3 * m - 4) := by
      have h := (theorem_7_forest_exact (T := r5StarGraph (m - 1)) (by simp [r5StarGraph]) (r5StarGraph_isForest (m - 1))).1
      rw [r5StarGraph_phi (by omega)] at h
      exact fcLB_mono h (by omega)
    have hnc_star : NonConst (protectedFn (r5StarGraph (m - 1))) := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      have h0 : protectedFn (r5StarGraph (m - 1)) (fun _ => false) = false := by
        cases h : protectedFn (r5StarGraph (m - 1)) (fun _ => false); rfl
        rw [r5StarGraph_protected_iff] at h; rcases h.1 with hc | ⟨_, _, hc⟩ <;> cases hc
      have h1 : protectedFn (r5StarGraph (m - 1)) (fun _ => true) = true := by
        rw [r5StarGraph_protected_iff]; exact ⟨Or.inl rfl, fun _ _ => Or.inl rfl⟩
      rw [h0, h1]; simp
    exact ⟨nonConst_of_var_equiv ψ hnc_star heq_star, fcLB_of_var_map ψ heq_star hlb_star⟩
  -- Helper: `a_i = false` cofactor has `FcLB ≥ 3 * m - 4` AND is `NonConst` (via `PIN_1(b_i = 1)` + hub-pinned `r5StarGraph (m - 1)`!)
  have ha_false : ∀ i < m, NonConst (restrictFn f i false) ∧ FcLB (restrictFn f i false) (3 * m - 4) := by
    intro i hi
    -- First show `f|_{a_i=0, b_i=1}` maps to `pinSwitches (protectedFn (r5StarGraph (m - 1))) [0]`!
    let skip : Nat → Nat := fun k => if k < i then k else k + 1
    let unskip : Nat → Nat := fun j => if j < i then j else j - 1
    have hskip_lt : ∀ k < m - 1, skip k < m ∧ skip k ≠ i := fun k hk => by
      simp only [skip]; split <;> omega
    have hunskip_lt : ∀ j < m, j ≠ i → unskip j < m - 1 ∧ skip (unskip j) = j := fun j hj hji => by
      simp only [unskip, skip]; split <;> (try split) <;> omega
    let ψ : Nat → Nat := fun v =>
      if v < m then (if v = i then 0 else m + unskip v)
      else if v < 2 * m then (if v - m = i then 0 else 1 + unskip (v - m))
      else 0
    let gStarPin := pinSwitches (protectedFn (r5StarGraph (m - 1))) [0]
    have heq_pin : ∀ env, restrictFn (restrictFn f i false) (m + i) true (fun v => env (ψ v)) = gStarPin env := by
      intro env; apply Bool.eq_iff_iff.mpr
      rw [restrictFn, restrictFn, coverFn_K2mGraph_iff]
      simp only [gStarPin, pinSwitches_eval, r5StarGraph_protected_iff, List.mem_singleton, ite_true]
      have hmn : m - 1 + 1 = m := by omega
      simp only [hmn]
      constructor
      · rintro ⟨⟨j0, hj0, h0⟩, _, hp⟩
        refine ⟨?_, fun k hk => ?_⟩
        · by_cases hj0i : j0 = i
          · subst hj0i; simp [update] at h0
          · simp only [update, hj0i, show j0 ≠ m + i by omega, ite_false, ψ, hj0, ite_true] at h0
            exact Or.inr ⟨unskip j0, (hunskip_lt j0 hj0 hj0i).1, by simp [show m ≠ 0 by omega, h0]⟩
        · have ⟨hsk_lt, hsk_ne⟩ := hskip_lt k hk
          have hun_sk : unskip (skip k) = k := by simp only [unskip, skip]; split <;> (try split) <;> omega
          rcases hp (skip k) hsk_lt with ha | hb
          · simp only [update, hsk_ne, show skip k ≠ m + i by omega, ite_false, ψ, hsk_lt, ite_true, hun_sk] at ha
            exact Or.inr (by simp [show m ≠ 0 by omega, ha])
          · simp only [update, show m + skip k ≠ i by omega, show m + skip k ≠ m + i by omega, ite_false,
                       ψ, show ¬ (m + skip k < m) by omega, show m + skip k < 2 * m by omega,
                       Nat.add_sub_cancel_left, hsk_ne, ite_true, hun_sk] at hb
            exact Or.inl (by simp [hb])
      · rintro ⟨h0, hL⟩
        have h0' : ∃ k < m - 1, env (m + k) = true := by
          rcases h0 with hc | ⟨k, hk, hev⟩
          · cases hc
          · simp only [show m + k ≠ 0 by omega, ite_false] at hev; exact ⟨k, hk, hev⟩
        rcases h0' with ⟨k0, hk0, hev0⟩
        have ⟨hsk0_lt, hsk0_ne⟩ := hskip_lt k0 hk0
        have hun0 : unskip (skip k0) = k0 := by simp only [unskip, skip]; split <;> (try split) <;> omega
        refine ⟨⟨skip k0, hsk0_lt, by simp [update, hsk0_ne, show skip k0 ≠ m + i by omega, ψ, hsk0_lt, hun0, hev0]⟩,
                ⟨i, hi, by simp [update, show m ≠ 0 by omega]⟩, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact Or.inr (by simp [update, show m ≠ 0 by omega])
        · have ⟨hu_lt, _⟩ := hunskip_lt j hj hji
          rcases hL (unskip j) hu_lt with hlv | hev
          · simp only [show 1 + unskip j ≠ 0 by omega, ite_false] at hlv
            exact Or.inr (by simp [update, show m + j ≠ i by omega, ψ,
              show ¬ (m + j < m) by omega, show m + j < 2 * m by omega, hji, hlv])
          · simp only [show m + unskip j ≠ 0 by omega, ite_false] at hev
            exact Or.inl (by simp [update, hji, show j ≠ m + i by omega, ψ, hj, hev])
    have hS_valid : ValidPinnedSet (r5StarGraph (m - 1)) [0] := by
      refine ⟨by simp, fun v hv => ?_⟩
      simp at hv; subst hv
      refine ⟨by simp [r5StarGraph], by rw [r5StarGraph_deg_hub]; omega,
              1, by simp [r5StarGraph]; omega,
              Or.inl (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩),
              by simpa using r5StarGraph_deg_leaf (k := m - 1) (i := 0) (by omega)⟩
    have hlb_pin : FcLB gStarPin (3 * m - 5) := by
      have h := (theorem_7_pinned_forest_exact (T := r5StarGraph (m - 1)) (by simp [r5StarGraph])
        (r5StarGraph_isForest (m - 1)) hS_valid).1
      rw [r5StarGraph_phi (by omega)] at h
      exact fcLB_mono h (by simp; omega)
    have hnc_pin : NonConst gStarPin := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      have h0 : gStarPin (fun _ => false) = false := by
        cases h : gStarPin (fun _ => false); rfl
        simp only [gStarPin, pinSwitches_eval, r5StarGraph_protected_iff, List.mem_singleton, ite_true] at h
        rcases h.1 with hc | ⟨k, _, hc⟩
        · cases hc
        · simp at hc
      have h1 : gStarPin (fun _ => true) = true := by
        simp only [gStarPin, pinSwitches_eval, r5StarGraph_protected_iff, List.mem_singleton, ite_true]
        exact ⟨Or.inr ⟨0, by omega, by simp⟩, fun k _ => Or.inl (by simp)⟩
      rw [h0, h1]; simp
    have hdep_bi : DependsOn (restrictFn f i false) (m + i) := by
      refine ⟨fun _ => true, ?_⟩
      have hf0 : restrictFn f i false (update (fun _ => true) (m + i) false) = false := by
        cases h : restrictFn f i false (update (fun _ => true) (m + i) false); rfl
        rw [restrictFn, coverFn_K2mGraph_iff] at h
        rcases h.2.2 i hi with ha | hb
        · simp [update] at ha
        · simp [update] at hb
      have hf1 : restrictFn f i false (update (fun _ => true) (m + i) true) = true := by
        rw [restrictFn, coverFn_K2mGraph_iff]
        have hmod_lt : (i + 1) % m < m := Nat.mod_lt _ (by omega)
        refine ⟨⟨(i + 1) % m, hmod_lt, ?_⟩, ⟨i, hi, by simp [update, show m ≠ 0 by omega]⟩, fun j hj => ?_⟩
        · have hne : (i + 1) % m ≠ i := by
            by_cases hlast : i + 1 = m; rw [hlast, Nat.mod_self]; omega
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [update, hne, show (i + 1) % m ≠ m + i by omega]
        · exact Or.inr (by simp [update, show m + j ≠ i by omega])
      rw [hf0, hf1]; simp
    have hnc_a0 : NonConst (restrictFn f i false) := by
      rcases hdep_bi with ⟨e, hne⟩; exact ⟨_, _, hne⟩
    have hlb_a0 : FcLB (restrictFn f i false) (3 * m - 4) :=
      pin1_rule (a := true) (need := 3 * m - 4) hdep_bi (nonConst_of_var_equiv ψ hnc_pin heq_pin)
        (fcLB_mono (fcLB_of_var_map ψ heq_pin hlb_pin) (by omega))
    exact ⟨hnc_a0, hlb_a0⟩
  -- Extend `ha_true` and `ha_false` to ALL `v < 2 * m` by `swapSide`!
  have hall_cof : ∀ v < 2 * m, ∀ a : Bool, NonConst (restrictFn f v a) ∧ FcLB (restrictFn f v a) (3 * m - 4) := by
    intro v hv a
    by_cases hvm : v < m
    · cases a; exact ha_false v hvm; exact ha_true v hvm
    · have hlt : v - m < m := by omega
      have hsw : ∀ env, restrictFn f v a (fun w => env (swapSide w)) = restrictFn f (v - m) a env := by
        intro env
        simp only [restrictFn]
        rw [← hswap_eq (update env (v - m) a)]
        congr 1; funext w
        by_cases hwv : w = v
        · subst hwv; simp [update, swapSide, hvm, hv]
        · have hsw_ne : swapSide w ≠ v - m := by
            intro heq; apply hwv
            have := congrArg swapSide heq
            rw [hswap_inv] at this
            simp only [swapSide, hlt, ite_true] at this
            omega
          simp [update, hwv, hsw_ne]
      have ⟨hnc, hlb⟩ : NonConst (restrictFn f (v - m) a) ∧ FcLB (restrictFn f (v - m) a) (3 * m - 4) := by
        cases a; exact ha_false (v - m) hlt; exact ha_true (v - m) hlt
      exact ⟨nonConst_of_var_equiv swapSide hnc hsw, fcLB_of_var_map swapSide hsw hlb⟩
  -- Every variable `x < 2 * m` remains essential in `restrictFn f y b` for EVERY `y < 2 * m`, `y ≠ x`, `b : Bool`!
  have hdep_after : ∀ x < 2 * m, ∀ y < 2 * m, x ≠ y → ∀ b : Bool, DependsOn (restrictFn f y b) x := by
    have haux_a : ∀ i < m, ∀ y < 2 * m, i ≠ y → ∀ b : Bool, DependsOn (restrictFn f y b) i := by
      intro i hi y hy hiy b
      -- Pick another index `k ≠ i` (`k < m`) with `y ≠ k` and `y ≠ m + k` (possible since `m ≥ 3`!).
      have hex_k : ∃ k < m, k ≠ i ∧ k ≠ y ∧ m + k ≠ y := by
        have hy_idx : y % m < m := Nat.mod_lt y (by omega)
        -- Among `0, 1, 2 < m`, at least one differs from both `i` and `y % m`!
        by_cases h0 : 0 ≠ i ∧ 0 ≠ y % m
        · refine ⟨0, by omega, h0.1, ?_, ?_⟩
          · intro e; subst e; exact h0.2 (by simp)
          · intro e; rw [← e] at h0; exact h0.2 (by simp)
        · by_cases h1 : 1 ≠ i ∧ 1 ≠ y % m
          · refine ⟨1, by omega, h1.1, ?_, ?_⟩
            · intro e; rw [← e] at h1; exact h1.2 (Nat.mod_eq_of_lt (by omega)).symm
            · intro e; rw [← e] at h1
              have hm1 : (m + 1) % m = 1 := by
                rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
              exact h1.2 hm1.symm
          · refine ⟨2, by omega, by omega, ?_, ?_⟩
            · intro e; rw [← e] at h0 h1; have : 2 % m = 2 := Nat.mod_eq_of_lt (by omega); omega
            · intro e; rw [← e] at h0 h1
              have : (m + 2) % m = 2 := by rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
              omega
      rcases hex_k with ⟨k, hk, hki, hky, hmky⟩
      by_cases hy_partner : y = m + i
      · subst hy_partner
        cases b
        · -- `b_i = false`: `{a_i, b_i}` becomes unit `{a_i}`! Set all others `true`!
          refine ⟨fun _ => true, ?_⟩
          have hf0 : restrictFn f (m + i) false (update (fun _ => true) i false) = false := by
            cases h : restrictFn f (m + i) false (update (fun _ => true) i false); rfl
            rw [restrictFn, coverFn_K2mGraph_iff] at h
            rcases h.2.2 i hi with ha | hb
            · simp [update] at ha
            · simp [update] at hb
          have hf1 : restrictFn f (m + i) false (update (fun _ => true) i true) = true := by
            rw [restrictFn, coverFn_K2mGraph_iff]
            refine ⟨⟨i, hi, by simp [update, show m ≠ 0 by omega]⟩,
                    ⟨k, hk, by simp [update, hki]⟩, fun j hj => ?_⟩
            by_cases hji : j = i
            · subst hji; exact Or.inl (by simp [update, show m ≠ 0 by omega])
            · exact Or.inr (by simp [update, hji])
          rw [hf0, hf1]; simp
        · -- `b_i = true`: set all `a_j = false` (`j ≠ i`), all `b_j = true`! Then vertex 0's clause is ONLY `a_i`!
          let env : Nat → Bool := fun v => if v < m then false else true
          refine ⟨env, ?_⟩
          have hf0 : restrictFn f (m + i) true (update env i false) = false := by
            cases h : restrictFn f (m + i) true (update env i false); rfl
            rw [restrictFn, coverFn_K2mGraph_iff] at h
            rcases h.1 with ⟨j, hj, hja⟩
            simp [update, show j ≠ m + i by omega, env, hj] at hja
          have hf1 : restrictFn f (m + i) true (update env i true) = true := by
            rw [restrictFn, coverFn_K2mGraph_iff]
            refine ⟨⟨i, hi, by simp [update, show m ≠ 0 by omega]⟩,
                    ⟨i, hi, by simp [update]⟩,
                    fun j hj => Or.inr (by simp [update, env, show ¬ (m + j < m) by omega])⟩
          rw [hf0, hf1]; simp
      · -- `y ≠ m + i`: set `b_i = false`, all other `a_j, b_j = true` (except `y = b`)!
        let env : Nat → Bool := fun v => if v = m + i then false else true
        refine ⟨env, ?_⟩
        have hf0 : restrictFn f y b (update env i false) = false := by
          cases h : restrictFn f y b (update env i false); rfl
          rw [restrictFn, coverFn_K2mGraph_iff] at h
          rcases h.2.2 i hi with ha | hb
          · simp [update, hiy] at ha
          · simp [update, Ne.symm hy_partner, env] at hb
        have hf1 : restrictFn f y b (update env i true) = true := by
          rw [restrictFn, coverFn_K2mGraph_iff]
          refine ⟨⟨k, hk, by simp [update, hky, hki, env, show k ≠ m + i by omega]⟩,
                  ⟨k, hk, by simp [update, hmky, show m + k ≠ i by omega, env, hki]⟩,
                  fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; exact Or.inl (by simp [update, hiy])
          · by_cases hjy : j = y
            · exact Or.inr (by simp [update, show m + j ≠ y by omega, show m + j ≠ i by omega, env, hji])
            · exact Or.inl (by simp [update, hjy, hji, env, show j ≠ m + i by omega])
        rw [hf0, hf1]; simp
    intro x hx y hy hxy b
    by_cases hxm : x < m
    · exact haux_a x hxm y hy hxy b
    · have hx' : x - m < m := by omega
      have hsy_lt : swapSide y < 2 * m := by
        simp only [swapSide]; split <;> (try split) <;> omega
      have hne' : x - m ≠ swapSide y := by
        intro heq; apply hxy
        have := congrArg swapSide heq
        rw [hswap_inv] at this
        simp only [swapSide, hx', ite_true] at this
        omega
      rcases haux_a (x - m) hx' (swapSide y) hsy_lt hne' b with ⟨env, hne_ev⟩
      refine ⟨fun w => env (swapSide w), ?_⟩
      intro heq; apply hne_ev
      have hrew : ∀ c : Bool, restrictFn f y b (update (fun w => env (swapSide w)) x c) =
          restrictFn f (swapSide y) b (update env (x - m) c) := fun c => by
        simp only [restrictFn]
        rw [← hswap_eq (update (update env (x - m) c) (swapSide y) b)]
        congr 1; funext w
        by_cases hwy : w = y
        · subst hwy; simp [update]
        · have hsw_y : swapSide w ≠ swapSide y := fun e => hwy (by have := congrArg swapSide e; rwa [hswap_inv, hswap_inv] at this)
          by_cases hwx : w = x
          · subst hwx
            have hswx : swapSide w = w - m := by simp [swapSide, hxm, hx]
            simp [update, hwy, hswx, hne']
          · have hsw_x : swapSide w ≠ x - m := fun e => hwx (by
              have := congrArg swapSide e; rw [hswap_inv] at this
              simp only [swapSide, hx', ite_true] at this; omega)
            simp [update, hwy, hwx, hsw_y, hsw_x]
      rw [hrew false, hrew true] at heq; exact heq
  -- Apply 1-step `first_gate_rule` on `List.range (2 * m)` with `FirstGateKill.km1 2` (`CTRL_X`, `d = 2`)!
  have hess : ∀ x ∈ List.range (2 * m), DependsOn f x := fun x hx => by
    have hxl := List.mem_range.mp hx
    let y := (x + 1) % (2 * m)
    have hyl : y < 2 * m := Nat.mod_lt _ (by omega)
    have hxy : x ≠ y := by
      simp only [y]
      by_cases hlast : x + 1 = 2 * m; rw [hlast, Nat.mod_self]; omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rcases hdep_after x hxl y hyl hxy true with ⟨env, hne⟩
    refine ⟨update env y true, ?_⟩
    unfold restrictFn at hne
    rw [update_comm env hxy.symm, update_comm env hxy.symm]; exact hne
  have hge2 : 2 ≤ (List.range (2 * m)).length := by rw [List.length_range]; omega
  apply first_gate_rule List.nodup_range hess (fun x hdep => by
    apply Classical.byContradiction; intro hnot
    rcases hdep with ⟨env, hne⟩
    apply hne; apply Bool.eq_iff_iff.mpr
    rw [coverFn_K2mGraph_iff, coverFn_K2mGraph_iff]
    have hx_ge : 2 * m ≤ x := by simp [List.mem_range] at hnot; omega
    have hupd : ∀ i < 2 * m, ∀ b : Bool, update env x b i = env i :=
      fun i hi b => update_other env (by omega) b
    constructor <;> rintro ⟨⟨i0, hi0, h0⟩, ⟨i1, hi1, h1⟩, hp⟩
    · refine ⟨⟨i0, hi0, by rwa [hupd i0 (by omega) true, ← hupd i0 (by omega) false]⟩,
              ⟨i1, hi1, by rwa [hupd (m + i1) (by omega) true, ← hupd (m + i1) (by omega) false]⟩,
              fun i hi => ?_⟩
      rcases hp i hi with ha | hb
      · exact Or.inl (by rwa [hupd i (by omega) true, ← hupd i (by omega) false])
      · exact Or.inr (by rwa [hupd (m + i) (by omega) true, ← hupd (m + i) (by omega) false])
    · refine ⟨⟨i0, hi0, by rwa [hupd i0 (by omega) false, ← hupd i0 (by omega) true]⟩,
              ⟨i1, hi1, by rwa [hupd (m + i1) (by omega) false, ← hupd (m + i1) (by omega) true]⟩,
              fun i hi => ?_⟩
      rcases hp i hi with ha | hb
      · exact Or.inl (by rwa [hupd i (by omega) false, ← hupd i (by omega) true])
      · exact Or.inr (by rwa [hupd (m + i) (by omega) false, ← hupd (m + i) (by omega) true])) hge2
  intro x hx y hy hxy a b
  have hxl := List.mem_range.mp hx
  have hyl := List.mem_range.mp hy
  have ⟨hnc_xa, hlb_xa⟩ := hall_cof x hxl a
  exact FirstGateKill.km1 2 (Or.inr ⟨rfl, hdep_after x hxl y hyl (Nat.ne_of_lt hxy) b⟩)
    hnc_xa (fcLB_mono hlb_xa (by omega))

end FcKernel
