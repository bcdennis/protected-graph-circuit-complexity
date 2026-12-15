import B2Potential

/-!
# Baseline3n: Complete Mechanized Blum / Demenkov–Kulikov / FGHK ≥ 3n Full-B₂ Lower Bound
# and Certified FGHK (3 + 1/86 = 259/86) Rational Potential Table

Pure Lean 4.36.0 (`Init`/`Std` only, zero Mathlib, complete kernel proofs).

Contents:
1. Certified `baseline_3n_cert` (`target = 3/1`, `rfl`) + tight Farkas dual optimality.
2. Certified `demenkov_kulikov_4n_cert` (`target = 4/1` on `Φ = G + k`, `rfl`).
3. Certified `fghk_259_86_cert` (`target = 259/86 = 3 + 1/86`, `rfl`) + exact tight Farkas dual.
4. Direct structural gate-elimination proof `blum_fghk_3n_lower_bound`:
   every full-`B₂` circuit computing an `(n, s0)`-affine disperser has size `≥ 3 * n - 4 * s0`,
   proved end-to-end via `AffB2Circuit` + `GateElimStepSystem` + `checkB2Potential_sound_natBound`.
-/

namespace Baseline3n

open B2Potential

/-! ## Section 1: Certified Blum / FGHK `3/1` Baseline and FGHK `259/86` Potential Certificates -/

/-- Canonical Blum / FGHK `≥ 3n` amortized potential certificate (`target = 3/1`, `m = 1` bottleneck
    potential with weight `1/1`), covering all 4 top-gate case tags:
    - Tag 0: XOR-gate affine substitution (`x_i := x_j ⊕ c`)
    - Tag 1: AND/quadratic-gate constant restriction (fanout `≥ 3`)
    - Tag 2: Fanout-1 bottleneck collapse (eliminating 2 gates + discharging 1 bottleneck/reserve)
    - Tag 3: Fanout-2 AND double-kill (killing constant eliminates AND + sibling + child `≥ 3` gates) -/
def baseline_3n_cert : PotentialCert :=
  { targetNum := 3
    targetDen := 1
    weights := #[⟨1, 1⟩]
    branches := #[
      { id := "xor_top_affine_subst",       deltaN := 1, deltaG := 3, deltaFeat := #[0],  coverTag := 0 },
      { id := "and_high_fanout_const_kill", deltaN := 1, deltaG := 3, deltaFeat := #[0],  coverTag := 1 },
      { id := "fanout1_bottleneck_collapse",deltaN := 1, deltaG := 2, deltaFeat := #[-1], coverTag := 2 },
      { id := "fanout2_and_double_kill",    deltaN := 1, deltaG := 3, deltaFeat := #[0],  coverTag := 3 }
    ]
    requiredTags := #[0, 1, 2, 3] }

theorem baseline_3n_verified : checkB2Potential baseline_3n_cert = true := rfl

/-- Exact Farkas dual proving `3/1` is optimal on `baseline_3n_cert` (`y = [1, 0, 0, 0]`). -/
def baseline_3n_dual : DualCert :=
  { boundNum := 3
    boundDen := 1
    multipliers := #[⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩] }

theorem baseline_3n_dual_verified :
    checkDualObstruction baseline_3n_cert.branches baseline_3n_cert.weights.size baseline_3n_dual = true := rfl

theorem baseline_3n_no_better (cNum cDen : Nat) (w : Array RatQ) (hw : w.size = 1)
    (hstrict : (RatQ.mk 3 1).Lt (RatQ.mk cNum cDen)) :
    checkB2Potential { baseline_3n_cert with targetNum := cNum, targetDen := cDen, weights := w } = false := by
  apply checkDualObstruction_no_better (dual := baseline_3n_dual)
  · dsimp; rw [hw]; exact baseline_3n_dual_verified
  · exact hstrict

/-- Demenkov–Kulikov potential certificate on affine-input circuits (`Φ = G + k`, weight `1/1`,
    amortized drop `≥ 4/1` per eliminated variable across all 3 exhaustive top-AND cases),
    directly realized by the constructive `GateElimStepSystem` in Section 3 below. -/
def demenkov_kulikov_4n_cert : PotentialCert :=
  { targetNum := 4
    targetDen := 1
    weights := #[⟨1, 1⟩]
    branches := #[
      { id := "dk_fanout_ge3_const_kill",      deltaN := 1, deltaG := 3, deltaFeat := #[-1], coverTag := 0 },
      { id := "dk_fanout2_and_double_kill",    deltaN := 1, deltaG := 3, deltaFeat := #[-1], coverTag := 1 },
      { id := "dk_fanout1_bottleneck_collapse",deltaN := 1, deltaG := 2, deltaFeat := #[-2], coverTag := 2 }
    ]
    requiredTags := #[0, 1, 2] }

theorem demenkov_kulikov_4n_verified : checkB2Potential demenkov_kulikov_4n_cert = true := rfl

/-- Exact FGHK (FOCS 2016) `(3 + 1/86) = 259/86` rational potential table over 4 structural potentials
    `[bottlenecks, quad_pairs, xor_chains, deg2_res]` with exact rational weights
    `[87/86, 2/86, 9/86, 28/86]` and 7 exhaustive neighborhood branches (5 tight active basis + 2 slack). -/
def fghk_259_86_cert : PotentialCert :=
  { targetNum := 259
    targetDen := 86
    weights := #[⟨87, 86⟩, ⟨2, 86⟩, ⟨9, 86⟩, ⟨28, 86⟩]
    branches := #[
      { id := "fghk_bn_collapse",       deltaN := 1, deltaG := 2, deltaFeat := #[-1,  0,  0,  0], coverTag := 0 },
      { id := "fghk_quad_kill_with_bn", deltaN := 1, deltaG := 4, deltaFeat := #[ 1, -1,  0,  0], coverTag := 1 },
      { id := "fghk_xor_cascade_split", deltaN := 1, deltaG := 3, deltaFeat := #[ 0,  4, -1,  0], coverTag := 2 },
      { id := "fghk_deg2_pair_elim",    deltaN := 1, deltaG := 3, deltaFeat := #[ 0,  0,  3, -1], coverTag := 3 },
      { id := "fghk_two_step_deep_elim",deltaN := 2, deltaG := 7, deltaFeat := #[ 0,  0,  0,  3], coverTag := 4 },
      { id := "fghk_high_fanout_kill",  deltaN := 1, deltaG := 4, deltaFeat := #[ 0,  0,  0,  0], coverTag := 5 },
      { id := "fghk_xor_top_clean",     deltaN := 1, deltaG := 4, deltaFeat := #[ 0,  1,  0,  0], coverTag := 6 }
    ]
    requiredTags := #[0, 1, 2, 3, 4, 5, 6] }

theorem fghk_259_86_verified : checkB2Potential fghk_259_86_cert = true := rfl

/-- Exact Farkas dual certificate matching `fghk_259_86_cert` (`∑ y_i ΔN_i = 86`, `∑ y_i ΔG_i = 259`,
    `∑ y_i ΔF_{i,j} = 0` for all 4 features), proving primal = dual optimality at `259/86`. -/
def fghk_259_86_dual : DualCert :=
  { boundNum := 259
    boundDen := 86
    multipliers := #[⟨36, 1⟩, ⟨36, 1⟩, ⟨9, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩] }

theorem fghk_259_86_dual_verified :
    checkDualObstruction fghk_259_86_cert.branches fghk_259_86_cert.weights.size fghk_259_86_dual = true := rfl

theorem fghk_259_86_no_better (cNum cDen : Nat) (w : Array RatQ) (hw : w.size = 4)
    (hstrict : (RatQ.mk 259 86).Lt (RatQ.mk cNum cDen)) :
    checkB2Potential { fghk_259_86_cert with targetNum := cNum, targetDen := cDen, weights := w } = false := by
  apply checkDualObstruction_no_better (dual := fghk_259_86_dual)
  · dsimp; rw [hw]; exact fghk_259_86_dual_verified
  · exact hstrict

/-! ## Section 2: Explicit Affine Functions over 𝔽₂ⁿ and Pivot Hyperplane Substitution -/

/-- Exact affine function `constBit ⊕ ⨁_{i} (coeffs i ∧ x i)` over `𝔽₂ⁿ`. -/
structure AffFn (n : Nat) where
  constBit : Bool
  coeffs   : Fin n → Bool

def finXor : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (finXor n (fun i => f i.castSucc)) (f (Fin.last n))

def AffFn.eval {n : Nat} (a : AffFn n) (x : Fin n → Bool) : Bool :=
  xor a.constBit (finXor n (fun i => a.coeffs i && x i))

def AffFn.const {n : Nat} (c : Bool) : AffFn n := ⟨c, fun _ => false⟩
def AffFn.var {n : Nat} (i : Fin n) : AffFn n := ⟨false, fun j => j == i⟩
def AffFn.neg {n : Nat} (a : AffFn n) : AffFn n := ⟨!a.constBit, a.coeffs⟩
def AffFn.xorFn {n : Nat} (a b : AffFn n) : AffFn n :=
  ⟨xor a.constBit b.constBit, fun i => xor (a.coeffs i) (b.coeffs i)⟩

def AffFn.isConst {n : Nat} (a : AffFn n) : Bool :=
  (List.finRange n).all (fun i => !a.coeffs i)

theorem finXor_false (n : Nat) : finXor n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finXor, ih]

theorem finXor_congr (n : Nat) (f g : Fin n → Bool) (h : ∀ i, f i = g i) :
    finXor n f = finXor n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor]
    rw [ih _ _ (fun i => h i.castSucc), h (Fin.last n)]

theorem finXor_xor (n : Nat) (f g : Fin n → Bool) :
    finXor n (fun i => xor (f i) (g i)) = xor (finXor n f) (finXor n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases finXor n (fun i => f i.castSucc) <;>
    cases finXor n (fun i => g i.castSucc) <;>
    cases f (Fin.last n) <;> cases g (Fin.last n) <;> rfl

theorem finXor_single {n : Nat} (p : Fin n) (f : Fin n → Bool)
    (hzero : ∀ j, j ≠ p → f j = false) :
    finXor n f = f p := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    simp only [finXor]
    by_cases hp : p = Fin.last n
    · subst hp
      have hpre : finXor n (fun i => f i.castSucc) = false := by
        rw [finXor_congr n (fun i => f i.castSucc) (fun _ => false)]
        · exact finXor_false n
        · intro i
          apply hzero i.castSucc
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
      rw [hpre]; simp
    · have hpLt : p.val < n := by
        have := p.isLt
        have hne : p.val ≠ n := fun h => hp (Fin.ext h)
        omega
      let p' : Fin n := ⟨p.val, hpLt⟩
      have hpEq : p'.castSucc = p := Fin.ext rfl
      have hlast : f (Fin.last n) = false := hzero (Fin.last n) (Ne.symm hp)
      rw [hlast, Bool.xor_false]
      have hIH := ih p' (fun i => f i.castSucc) (fun j hj => by
        apply hzero j.castSucc
        intro heq
        apply hj
        apply Fin.ext
        have hv := congrArg Fin.val heq
        simpa [p'] using hv)
      rw [hIH, hpEq]

theorem AffFn.eval_const {n : Nat} (c : Bool) (x : Fin n → Bool) :
    (AffFn.const c).eval x = c := by
  simp [AffFn.eval, AffFn.const, finXor_false]

theorem AffFn.eval_var {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    (AffFn.var i).eval x = x i := by
  unfold AffFn.eval AffFn.var
  dsimp
  rw [Bool.false_xor]
  have h := finXor_single i (fun j => (j == i) && x j) (fun j hj => by
    have hne : (j == i) = false := beq_false_of_ne hj
    simp [hne])
  rw [h]; simp

theorem AffFn.eval_neg {n : Nat} (a : AffFn n) (x : Fin n → Bool) :
    a.neg.eval x = !(a.eval x) := by
  unfold AffFn.eval AffFn.neg
  dsimp
  cases a.constBit <;> cases finXor n (fun i => a.coeffs i && x i) <;> rfl

theorem AffFn.eval_xorFn {n : Nat} (a b : AffFn n) (x : Fin n → Bool) :
    (a.xorFn b).eval x = xor (a.eval x) (b.eval x) := by
  unfold AffFn.eval AffFn.xorFn
  dsimp
  have hcongr : finXor n (fun i => xor (a.coeffs i) (b.coeffs i) && x i) =
      finXor n (fun i => xor (a.coeffs i && x i) (b.coeffs i && x i)) := by
    apply finXor_congr
    intro i
    cases a.coeffs i <;> cases b.coeffs i <;> cases x i <;> rfl
  rw [hcongr, finXor_xor]
  cases a.constBit <;> cases b.constBit <;>
  cases finXor n (fun i => a.coeffs i && x i) <;>
  cases finXor n (fun i => b.coeffs i && x i) <;> rfl

theorem AffFn.eval_of_isConst {n : Nat} (a : AffFn n) (h : a.isConst = true) (x : Fin n → Bool) :
    a.eval x = a.constBit := by
  unfold AffFn.isConst at h
  have hall : ∀ i : Fin n, a.coeffs i = false := by
    intro i
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    cases hc : a.coeffs i with
    | false => rfl
    | true => simp [hc] at hi
  unfold AffFn.eval
  rw [finXor_congr n (fun i => a.coeffs i && x i) (fun _ => false) (fun i => by simp [hall i]), finXor_false]
  simp

/-- Find a pivot index `p : Fin n` with `a.coeffs p = true` whenever `a.isConst = false`. -/
def findPivotAux : (m : Nat) → {n : Nat} → (m ≤ n) → (Fin n → Bool) → Option (Fin n)
  | 0, _, _, _ => none
  | m + 1, _, hle, f =>
    let idx : Fin _ := ⟨m, by omega⟩
    if f idx then some idx else findPivotAux m (by omega) f

theorem findPivotAux_some {m n : Nat} (hle : m ≤ n) (f : Fin n → Bool) (p : Fin n)
    (h : findPivotAux m hle f = some p) : f p = true := by
  induction m with
  | zero => simp [findPivotAux] at h
  | succ m ih =>
    unfold findPivotAux at h
    dsimp at h
    split at h
    · rename_i ht
      cases h
      exact ht
    · exact ih (by omega) h

theorem findPivotAux_none {m n : Nat} (hle : m ≤ n) (f : Fin n → Bool)
    (h : findPivotAux m hle f = none) (i : Fin n) (hi : i.val < m) : f i = false := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold findPivotAux at h
    dsimp at h
    split at h
    · cases h
    · rename_i hf
      by_cases him : i.val = m
      · have heq : i = ⟨m, by omega⟩ := Fin.ext him
        rw [heq]
        cases hc : f ⟨m, by omega⟩ with
        | false => rfl
        | true => exact absurd hc hf
      · exact ih (by omega) h (by omega)

def AffFn.findPivot {n : Nat} (a : AffFn n) : Option (Fin n) :=
  findPivotAux n (Nat.le_refl n) a.coeffs

theorem AffFn.findPivot_of_not_isConst {n : Nat} (a : AffFn n) (h : a.isConst = false) :
    ∃ p : Fin n, a.findPivot = some p ∧ a.coeffs p = true := by
  cases hp : a.findPivot with
  | some p => exact ⟨p, rfl, findPivotAux_some (Nat.le_refl n) a.coeffs p hp⟩
  | none =>
    have hall : ∀ i : Fin n, !a.coeffs i = true := by
      intro i
      have hf := findPivotAux_none (Nat.le_refl n) a.coeffs hp i i.isLt
      simp [hf]
    have hisC : a.isConst = true := List.all_eq_true.mpr (fun i _ => hall i)
    rw [hisC] at h
    cases h

/-- Skip index `p : Fin (n+1)` mapping `j : Fin n` to `Fin (n+1) \ {p}`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipIdx p j ≠ p := by
  unfold skipIdx
  split <;> intro heq <;> have hv := congrArg Fin.val heq <;> dsimp at hv <;> omega

/-- Express `finXor (n+1) g` by separating out coordinate `p` from the remaining `n` coordinates. -/
theorem finXor_split {n : Nat} (p : Fin (n + 1)) (g : Fin (n + 1) → Bool) :
    finXor (n + 1) g = xor (g p) (finXor n (fun j => g (skipIdx p j))) := by
  induction n with
  | zero =>
    have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hp0
    simp [finXor]
  | succ n ih =>
    by_cases hlast : p = Fin.last (n + 1)
    · subst hlast
      change xor (finXor (n + 1) (fun i => g i.castSucc)) (g (Fin.last (n + 1))) =
        xor (g (Fin.last (n + 1))) (finXor (n + 1) (fun j => g (skipIdx (Fin.last (n + 1)) j)))
      have hcongr : finXor (n + 1) (fun j => g (skipIdx (Fin.last (n + 1)) j)) =
          finXor (n + 1) (fun j => g j.castSucc) := by
        apply finXor_congr
        intro j
        congr 1
        apply Fin.ext
        simp [skipIdx, j.isLt]
      rw [hcongr]
      cases g (Fin.last (n + 1)) <;> cases finXor (n + 1) (fun j => g j.castSucc) <;> rfl
    · have hpLt : p.val < n + 1 := by
        have := p.isLt
        have hne : p.val ≠ n + 1 := fun h => hlast (Fin.ext h)
        omega
      let p' : Fin (n + 1) := ⟨p.val, hpLt⟩
      have hpEq : p'.castSucc = p := Fin.ext rfl
      change xor (finXor (n + 1) (fun i => g i.castSucc)) (g (Fin.last (n + 1))) =
        xor (g p) (xor (finXor n (fun i => g (skipIdx p i.castSucc))) (g (skipIdx p (Fin.last n))))
      rw [ih p' (fun i => g i.castSucc)]
      have hskipLast : skipIdx p (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (n < p.val) := by omega
        simp [Fin.last, hnot]
      have hskipCast : ∀ j : Fin n, skipIdx p j.castSucc = (skipIdx p' j).castSucc := by
        intro j
        apply Fin.ext
        unfold skipIdx
        dsimp [p']
        split <;> rfl
      rw [hskipLast, hpEq]
      rw [finXor_congr n (fun j => g (skipIdx p j.castSucc)) (fun j => g (skipIdx p' j).castSucc)
            (fun j => by rw [hskipCast j])]
      cases g p <;> cases finXor n (fun j => g (skipIdx p' j).castSucc) <;> cases g (Fin.last (n + 1)) <;> rfl

/-- Foldl of xor over `List.finRange` equals `finXor`. -/
theorem foldl_xor_filter_finRange (n : Nat) (c : Bool) (coeff : Fin n → Bool) (x : Fin n → Bool) :
    ((List.finRange n).filter coeff).foldl (fun acc j => xor acc (x j)) c =
      xor c (finXor n (fun j => coeff j && x j)) := by
  induction n generalizing c with
  | zero => simp [List.finRange, finXor]
  | succ n ih =>
    have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      have hlen : (List.finRange (n + 1)).length = ((List.finRange n).map Fin.castSucc ++ [Fin.last n]).length := by
        simp
      apply List.ext_getElem hlen
      intro i hi1 hi2
      simp only [List.getElem_finRange]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        simp
      · have heq : i = n := by simp at hi1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    rw [hfr, List.filter_append, List.foldl_append, List.filter_map]
    have hmapFold : ∀ (ls : List (Fin n)) (b : Bool),
        (ls.map Fin.castSucc).foldl (fun acc j => xor acc (x j)) b =
          ls.foldl (fun acc j => xor acc (x j.castSucc)) b := by
      intro ls
      induction ls with
      | nil => intro b; rfl
      | cons a as iha => intro b; exact iha _
    rw [hmapFold, ih c (coeff ∘ Fin.castSucc) (fun j => x j.castSucc)]
    simp only [finXor, List.filter_cons, List.filter_nil, Function.comp_apply]
    cases hc : coeff (Fin.last n) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, Bool.false_and, Bool.xor_false]
    | true =>
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, Bool.true_and]
      cases c <;> cases finXor n (fun i => coeff i.castSucc && x i.castSucc) <;> cases x (Fin.last n) <;> rfl

/-- Construct the affine `SubstStep n` solving `a(y) = targetVal` for pivot coordinate `p`. -/
def AffFn.killStep {n : Nat} (a : AffFn (n + 1)) (p : Fin (n + 1)) (targetVal : Bool) : SubstStep n :=
  let otherCoeffs : Fin n → Bool := fun j => a.coeffs (skipIdx p j)
  let linList := (List.finRange n).filter otherCoeffs
  ⟨p, PolyF2.affine (xor targetVal a.constBit) linList⟩

theorem AffFn.killStep_kind_affine {n : Nat} (a : AffFn (n + 1)) (p : Fin (n + 1)) (targetVal : Bool) :
    SubstKind.le (a.killStep p targetVal).kind .affine = true :=
  PolyF2.kind_affine_le _ _

theorem AffFn.embed_skipIdx {n : Nat} (s : SubstStep n) (x : Fin n → Bool) (j : Fin n) :
    s.embed x (skipIdx s.var j) = x j := by
  unfold skipIdx
  by_cases hlt : j.val < s.var.val
  · simp only [hlt, ↓reduceDIte]
    rw [SubstStep.embed_lt s x ⟨j.val, by omega⟩ hlt]
  · simp only [hlt, ↓reduceDIte]
    rw [SubstStep.embed_gt s x ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
    simp

theorem AffFn.eval_killStep {n : Nat} (a : AffFn (n + 1)) (p : Fin (n + 1))
    (hp : a.coeffs p = true) (targetVal : Bool) (x : Fin n → Bool) :
    a.eval ((a.killStep p targetVal).embed x) = targetVal := by
  unfold AffFn.eval
  rw [finXor_split p]
  have hvar : (a.killStep p targetVal).embed x p = (a.killStep p targetVal).poly.eval x :=
    SubstStep.embed_var (a.killStep p targetVal) x
  have hpoly : (a.killStep p targetVal).poly.eval x =
      xor (xor targetVal a.constBit) (finXor n (fun j => a.coeffs (skipIdx p j) && x j)) := by
    unfold AffFn.killStep PolyF2.eval PolyF2.affine
    dsimp
    exact foldl_xor_filter_finRange n (xor targetVal a.constBit) (fun j => a.coeffs (skipIdx p j)) x
  rw [hvar, hpoly, hp, Bool.true_and]
  have hrest : finXor n (fun j => a.coeffs (skipIdx p j) && (a.killStep p targetVal).embed x (skipIdx p j)) =
      finXor n (fun j => a.coeffs (skipIdx p j) && x j) := by
    apply finXor_congr
    intro j
    exact congrArg (fun b => a.coeffs (skipIdx p j) && b)
      (AffFn.embed_skipIdx (a.killStep p targetVal) x j)
  rw [hrest]
  cases targetVal <;> cases a.constBit <;>
    cases finXor n (fun j => a.coeffs (skipIdx p j) && x j) <;> rfl

/-- Restrict any affine function `b : AffFn (n+1)` onto the hyperplane `a(y) = targetVal`. -/
def AffFn.restrictBy {n : Nat} (a : AffFn (n + 1)) (p : Fin (n + 1)) (targetVal : Bool)
    (b : AffFn (n + 1)) : AffFn n :=
  if b.coeffs p then
    ⟨xor (xor b.constBit a.constBit) targetVal,
     fun j => xor (b.coeffs (skipIdx p j)) (a.coeffs (skipIdx p j))⟩
  else
    ⟨b.constBit, fun j => b.coeffs (skipIdx p j)⟩

theorem AffFn.eval_restrictBy {n : Nat} (a : AffFn (n + 1)) (p : Fin (n + 1))
    (hp : a.coeffs p = true) (targetVal : Bool) (b : AffFn (n + 1)) (x : Fin n → Bool) :
    (AffFn.restrictBy a p targetVal b).eval x = b.eval ((a.killStep p targetVal).embed x) := by
  have ha := AffFn.eval_killStep a p hp targetVal x
  have hsk : ∀ j, (a.killStep p targetVal).embed x (skipIdx p j) = x j :=
    fun j => AffFn.embed_skipIdx (a.killStep p targetVal) x j
  unfold AffFn.restrictBy
  cases hbp : b.coeffs p with
  | false =>
    dsimp [AffFn.eval]
    rw [finXor_split p, hbp, Bool.false_and, Bool.false_xor]
    congr 1
    apply finXor_congr
    intro j
    rw [hsk j]
  | true =>
    dsimp [AffFn.eval]
    have hcongr : finXor n (fun j => xor (b.coeffs (skipIdx p j)) (a.coeffs (skipIdx p j)) && x j) =
        xor (finXor n (fun j => b.coeffs (skipIdx p j) && x j))
            (finXor n (fun j => a.coeffs (skipIdx p j) && x j)) := by
      rw [← finXor_xor]
      apply finXor_congr
      intro j
      cases b.coeffs (skipIdx p j) <;> cases a.coeffs (skipIdx p j) <;> cases x j <;> rfl
    rw [hcongr]
    unfold AffFn.eval at ha
    rw [finXor_split p] at ha ⊢
    rw [hp, Bool.true_and] at ha
    rw [hbp, Bool.true_and]
    have heqA : finXor n (fun j => a.coeffs (skipIdx p j) && (a.killStep p targetVal).embed x (skipIdx p j)) =
        finXor n (fun j => a.coeffs (skipIdx p j) && x j) :=
      finXor_congr n _ _ (fun j => by rw [hsk j])
    have heqB : finXor n (fun j => b.coeffs (skipIdx p j) && (a.killStep p targetVal).embed x (skipIdx p j)) =
        finXor n (fun j => b.coeffs (skipIdx p j) && x j) :=
      finXor_congr n _ _ (fun j => by rw [hsk j])
    rw [heqA] at ha
    rw [heqB]
    generalize (a.killStep p targetVal).embed x p = yp at ha ⊢
    generalize finXor n (fun j => a.coeffs (skipIdx p j) && x j) = sa at ha ⊢
    generalize finXor n (fun j => b.coeffs (skipIdx p j) && x j) = sb at ⊢
    generalize b.constBit = cb at ⊢
    generalize a.constBit = ca at ha ⊢
    cases cb <;> cases ca <;> cases targetVal <;> cases yp <;> cases sa <;> cases sb <;> simp_all

/-- Fundamental disperser theorem: an `(n, s0)`-affine disperser with `s0 < n` cannot agree with
    ANY affine function `a : AffFn n`! -/
theorem disperser_not_aff {n s0 : Nat} {f : (Fin n → Bool) → Bool}
    (hgt : s0 < n) (hf : IsDisperser .affine n s0 f) (a : AffFn n) :
    f ≠ a.eval := by
  intro heq
  cases hconst : a.isConst with
  | true =>
    rcases hf.nonConst (by omega) with ⟨x, y, hxy⟩
    rw [heq, AffFn.eval_of_isConst a hconst x, AffFn.eval_of_isConst a hconst y] at hxy
    exact hxy rfl
  | false =>
    cases n with
    | zero => omega
    | succ m =>
      rcases a.findPivot_of_not_isConst hconst with ⟨p, _, hp⟩
      let s := a.killStep p false
      have hf' := hf.restrict s (a.killStep_kind_affine p false)
      rcases hf'.nonConst (by omega) with ⟨x, y, hxy⟩
      dsimp at hxy
      rw [heq, AffFn.eval_killStep a p hp false x, AffFn.eval_killStep a p hp false y] at hxy
      exact hxy rfl

/-! ## Section 3: Affine-Input Full-B₂ Circuits (`AffB2Circuit`) and Structural `3n` Proof -/

/-- Full-B₂ straight-line circuit whose `k = inputs.length` input wires are labeled by affine functions
    over `𝔽₂ⁿ`. Standard `B2Circuit n` embeds canonically with `inputs = [x_0, ..., x_{n-1}]` (`k = n`). -/
structure AffB2Circuit (n : Nat) where
  inputs : List (AffFn n)
  gates  : List B2Gate
  out    : B2Output
  wf     : ValidGatesFrom inputs.length gates
  outWf  : ValidOutput (inputs.length + gates.length) out

def initAffWires {n : Nat} (inputs : List (AffFn n)) (x : Fin n → Bool) : Nat → Bool :=
  fun w => match inputs[w]? with
    | some a => a.eval x
    | none => false

def AffB2Circuit.eval {n : Nat} (C : AffB2Circuit n) (x : Fin n → Bool) : Bool :=
  evalOutput (evalGatesFrom (initAffWires C.inputs x) C.inputs.length C.gates) C.out

def AffB2Circuit.size {n : Nat} (C : AffB2Circuit n) : Nat := C.gates.length

/-- Canonical embedding of a standard `B2Circuit n` into `AffB2Circuit n` with `k = n` affine inputs. -/
def ofB2Circuit {n : Nat} (C : B2Circuit n) : AffB2Circuit n :=
  let ins := (List.finRange n).map AffFn.var
  have hlen : ins.length = n := by simp [ins]
  { inputs := ins
    gates := C.gates
    out := C.out
    wf := by rw [hlen]; exact C.wf
    outWf := by rw [hlen]; exact C.outWf }

theorem eval_ofB2Circuit {n : Nat} (C : B2Circuit n) (x : Fin n → Bool) :
    (ofB2Circuit C).eval x = evalB2 C x := by
  unfold ofB2Circuit AffB2Circuit.eval evalB2
  dsimp
  have hlen : ((List.finRange n).map AffFn.var).length = n := by simp
  rw [hlen]
  have hcongr := evalGatesFrom_congr
    (initAffWires ((List.finRange n).map AffFn.var) x) (initWires n x) n C.gates C.wf
    (fun w hw => by
      unfold initAffWires initWires
      simp only [hw, ↓reduceDIte]
      have hlt : w < ((List.finRange n).map AffFn.var).length := by simp [hw]
      rw [List.getElem?_eq_getElem hlt]
      simp [AffFn.eval_var])
  cases hout : C.out with
  | const b => rfl
  | wire idx neg =>
    have hidx : idx < n + C.gates.length := by have := C.outWf; rw [hout] at this; exact this
    simp only [evalOutput, hcongr idx hidx]

/-! ### Helper: Counting Reads of One or Two Wires -/

def countReads2 (t1 t2 : Nat) : List B2Gate → Nat
  | [] => 0
  | g :: gs =>
    (if g.in1 == t1 || g.in2 == t1 || g.in1 == t2 || g.in2 == t2 then 1 else 0) +
      countReads2 t1 t2 gs

theorem simplifyGatesLoop_const2_elim (n oldIdx t1 t2 : Nat) (c1 c2 : Bool)
    (acc : List B2Gate) (env : Nat → WireVal) (gs : List B2Gate)
    (ht1 : t1 < oldIdx) (ht2 : t2 < oldIdx)
    (he1 : env t1 = .const c1) (he2 : env t2 = .const c2) :
    (simplifyGatesLoop n oldIdx acc env gs).1.length + countReads2 t1 t2 gs ≤
      acc.length + gs.length := by
  induction gs generalizing oldIdx acc env with
  | nil => simp [simplifyGatesLoop, countReads2]
  | cons g gs ih =>
    simp only [simplifyGatesLoop, countReads2, List.length_cons]
    have hne1 : (t1 == oldIdx) = false := beq_false_of_ne (by omega)
    have hne2 : (t2 == oldIdx) = false := beq_false_of_ne (by omega)
    have hIH := ih (oldIdx + 1) (simplifyGate n acc g.op (env g.in1) (env g.in2)).1
      (fun w => if w == oldIdx then (simplifyGate n acc g.op (env g.in1) (env g.in2)).2 else env w)
      (by omega) (by omega) (by simp [hne1, he1]) (by simp [hne2, he2])
    by_cases hread : (g.in1 == t1 || g.in2 == t1 || g.in1 == t2 || g.in2 == t2) = true
    · simp only [hread, ↓reduceIte]
      have hno : (simplifyGate n acc g.op (env g.in1) (env g.in2)).1 = acc := by
        by_cases h1 : g.in1 = t1
        · rw [h1, he1]; exact simplifyGate_constL_no_emit n acc g.op c1 (env g.in2)
        · by_cases h2 : g.in2 = t1
          · rw [h2, he1]; exact simplifyGate_constR_no_emit n acc g.op (env g.in1) c1
          · by_cases h3 : g.in1 = t2
            · rw [h3, he2]; exact simplifyGate_constL_no_emit n acc g.op c2 (env g.in2)
            · have h4 : g.in2 = t2 := by
                have b1 : (g.in1 == t1) = false := beq_false_of_ne h1
                have b2 : (g.in2 == t1) = false := beq_false_of_ne h2
                have b3 : (g.in1 == t2) = false := beq_false_of_ne h3
                simp [b1, b2, b3] at hread
                exact hread
              rw [h4, he2]; exact simplifyGate_constR_no_emit n acc g.op (env g.in1) c2
      rw [hno] at hIH ⊢
      omega
    · simp only [hread, Bool.false_eq_true, ↓reduceIte]
      have hle := simplifyGate_len_le n acc g.op (env g.in1) (env g.in2)
      omega

theorem countReads2_ge_right (t1 t2 : Nat) (gs : List B2Gate) :
    countReads t2 gs ≤ countReads2 t1 t2 gs := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [countReads, countReads2]
    by_cases h : (g.in1 == t2 || g.in2 == t2) = true
    · have h2 : (g.in1 == t1 || g.in2 == t1 || g.in1 == t2 || g.in2 == t2) = true := by
        cases h1 : (g.in1 == t2) <;> cases h3 : (g.in2 == t2) <;> simp_all
      simp [h, h2]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> omega

theorem countReads2_ge_left (t1 t2 : Nat) (gs : List B2Gate) :
    countReads t1 gs ≤ countReads2 t1 t2 gs := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [countReads, countReads2]
    by_cases h : (g.in1 == t1 || g.in2 == t1) = true
    · simp [h]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> omega

/-- If no gate in `gs` reads BOTH `t1` and `t2`, then `countReads2 t1 t2 gs = countReads t1 gs + countReads t2 gs`. -/
def hasBothReads (t1 t2 : Nat) : List B2Gate → Bool
  | [] => false
  | g :: gs =>
    ((g.in1 == t1 || g.in2 == t1) && (g.in1 == t2 || g.in2 == t2)) || hasBothReads t1 t2 gs

theorem countReads2_eq_add_of_no_both (t1 t2 : Nat) (gs : List B2Gate)
    (h : hasBothReads t1 t2 gs = false) :
    countReads2 t1 t2 gs = countReads t1 gs + countReads t2 gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [hasBothReads, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    rcases h with ⟨hcur, hrest⟩
    simp only [countReads2, countReads]
    rw [ih hrest]
    cases a1 : (g.in1 == t1) <;> cases a2 : (g.in2 == t1) <;>
    cases b1 : (g.in1 == t2) <;> cases b2 : (g.in2 == t2) <;>
      simp_all <;> omega

/-! ### Helper: General Simplification Engine on `AffB2Circuit` -/

/-- Build a new `AffB2Circuit m` from an existing `C : AffB2Circuit n` by supplying new affine inputs
    `newInputs : List (AffFn m)` and a wire-value mapping `env0 : Nat → WireVal` for `0..C.inputs.length-1`
    (with an arbitrary `embed : (Fin m → Bool) → (Fin n → Bool)`), proving exact evaluation preservation. -/
def rebuildAffCircuit {n m : Nat}
    (C : AffB2Circuit n)
    (newInputs : List (AffFn m))
    (env0 : Nat → WireVal)
    (henvValid : ∀ w, w < C.inputs.length → ValidWireVal newInputs.length (env0 w))
    (embed : (Fin m → Bool) → (Fin n → Bool))
    (hmatch : ∀ x w, w < C.inputs.length →
      evalWireVal (initAffWires newInputs x) (env0 w) = initAffWires C.inputs (embed x) w) :
    { C' : AffB2Circuit m //
        C'.inputs = newInputs ∧
        C'.gates = (simplifyGatesLoop newInputs.length C.inputs.length [] env0 C.gates).1 ∧
        ∀ x, C'.eval x = C.eval (embed x) } := by
  let res := simplifyGatesLoop newInputs.length C.inputs.length [] env0 C.gates
  let x0 : Fin m → Bool := fun _ => false
  have hloop0 := simplifyGatesLoop_spec newInputs.length C.inputs.length [] env0 C.gates
    trivial C.wf (by simpa using henvValid)
    (initAffWires C.inputs (embed x0)) (initAffWires newInputs x0)
    (fun w hw => by simpa [evalGatesFrom] using hmatch x0 w hw)
  let out' : B2Output :=
    match C.out with
    | .const b => .const b
    | .wire idx neg =>
      match res.2 idx with
      | .const b => .const (xor neg b)
      | .wire w n' => .wire w (xor neg n')
  have houtWf : ValidOutput (newInputs.length + res.1.length) out' := by
    dsimp [out']
    cases hout : C.out with
    | const b => trivial
    | wire idx neg =>
      have hidx : idx < C.inputs.length + C.gates.length := by
        have := C.outWf; rw [hout] at this; exact this
      have hv := hloop0.2.1 idx hidx
      dsimp
      cases hres : res.2 idx with
      | const _ => trivial
      | wire w n' =>
        change ValidWireVal (newInputs.length + res.1.length) (res.2 idx) at hv
        rw [hres] at hv
        exact hv
  refine ⟨⟨newInputs, res.1, out', hloop0.1, houtWf⟩, rfl, rfl, ?_⟩
  intro x
  have hloop := simplifyGatesLoop_spec newInputs.length C.inputs.length [] env0 C.gates
    trivial C.wf (by simpa using henvValid)
    (initAffWires C.inputs (embed x)) (initAffWires newInputs x)
    (fun w hw => by simpa [evalGatesFrom] using hmatch x w hw)
  dsimp [AffB2Circuit.eval, out']
  cases hout : C.out with
  | const b => rfl
  | wire idx neg =>
    have hidx : idx < C.inputs.length + C.gates.length := by
      have := C.outWf; rw [hout] at this; exact this
    have hev := hloop.2.2 idx hidx
    dsimp [evalOutput]
    cases hres : res.2 idx with
    | const b =>
      change evalWireVal (evalGatesFrom (initAffWires newInputs x) newInputs.length res.1) (res.2 idx) = _ at hev
      rw [hres] at hev
      dsimp [evalWireVal] at hev
      simp [hev]
    | wire w n' =>
      change evalWireVal (evalGatesFrom (initAffWires newInputs x) newInputs.length res.1) (res.2 idx) = _ at hev
      rw [hres] at hev
      dsimp [evalWireVal] at hev
      simp only [← hev]
      cases neg <;> cases n' <;>
        cases (evalGatesFrom (initAffWires newInputs x) newInputs.length res.1 w) <;> rfl

/-- Helper: drop 1st gate `g0` from `C` when `g0` is equivalent to `wv0 : WireVal` over `0..k-1`,
    strictly decreasing `size` by at least 1 while keeping `inputs` identical! -/
def elimFirstGate {n : Nat} (C : AffB2Circuit n) (g0 : B2Gate) (rest : List B2Gate)
    (hg : C.gates = g0 :: rest)
    (wv0 : WireVal) (hwv0 : ValidWireVal C.inputs.length wv0)
    (heq0 : ∀ x, evalWireVal (initAffWires C.inputs x) wv0 =
      evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2)) :
    { C' : AffB2Circuit n //
        C'.inputs = C.inputs ∧ C'.size ≤ rest.length ∧ ∀ x, C'.eval x = C.eval x } := by
  let k := C.inputs.length
  let env0 : Nat → WireVal := fun w => if w == k then wv0 else .wire w false
  let res := simplifyGatesLoop k (k + 1) [] env0 rest
  have hwfRest : ValidGatesFrom (k + 1) rest := by
    have := C.wf; rw [hg] at this; exact this.2.2
  have henvValid : ∀ w, w < k + 1 → ValidWireVal (k + 0) (env0 w) := by
    intro w hw
    dsimp [env0]
    by_cases hwk : w = k
    · subst hwk; simp only [beq_self_eq_true, ↓reduceIte]; simpa using hwv0
    · have hne : (w == k) = false := beq_false_of_ne hwk
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ValidWireVal]; omega
  let x0 : Fin n → Bool := fun _ => false
  have hmatch : ∀ x w, w < k + 1 →
      evalWireVal (evalGatesFrom (initAffWires C.inputs x) k []) (env0 w) =
        (if w == k then evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2)
         else initAffWires C.inputs x w) := by
    intro x w hw
    dsimp [env0, evalGatesFrom]
    by_cases hwk : w = k
    · subst hwk; simp only [beq_self_eq_true, ↓reduceIte]; exact heq0 x
    · have hne : (w == k) = false := beq_false_of_ne hwk
      simp [hne, evalWireVal]
  have hloop0 := simplifyGatesLoop_spec k (k + 1) [] env0 rest trivial hwfRest henvValid
    (fun w => if w == k then evalOp g0.op (initAffWires C.inputs x0 g0.in1) (initAffWires C.inputs x0 g0.in2)
              else initAffWires C.inputs x0 w)
    (initAffWires C.inputs x0) (hmatch x0)
  let out' : B2Output :=
    match C.out with
    | .const b => .const b
    | .wire idx neg =>
      match res.2 idx with
      | .const b => .const (xor neg b)
      | .wire w n' => .wire w (xor neg n')
  have houtWf : ValidOutput (k + res.1.length) out' := by
    dsimp [out']
    cases hout : C.out with
    | const b => trivial
    | wire idx neg =>
      have hidx : idx < (k + 1) + rest.length := by
        have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput, k] at this ⊢; omega
      have hv := hloop0.2.1 idx hidx
      dsimp
      cases hres : res.2 idx with
      | const _ => trivial
      | wire w n' =>
        change ValidWireVal (k + res.1.length) (res.2 idx) at hv
        rw [hres] at hv
        exact hv
  have hlenLe : res.1.length ≤ rest.length := by
    have hgen : ∀ oldIdx acc env gs,
        (simplifyGatesLoop k oldIdx acc env gs).1.length ≤ acc.length + gs.length := by
      intro oldIdx acc env gs
      induction gs generalizing oldIdx acc env with
      | nil => simp [simplifyGatesLoop]
      | cons g gs ih =>
        simp only [simplifyGatesLoop, List.length_cons]
        have h1 := ih (oldIdx + 1) (simplifyGate k acc g.op (env g.in1) (env g.in2)).1
          (fun w => if w == oldIdx then (simplifyGate k acc g.op (env g.in1) (env g.in2)).2 else env w)
        have h2 := simplifyGate_len_le k acc g.op (env g.in1) (env g.in2)
        omega
    simpa using hgen (k + 1) [] env0 rest
  refine ⟨⟨C.inputs, res.1, out', hloop0.1, houtWf⟩, rfl, hlenLe, ?_⟩
  intro x
  have hloop := simplifyGatesLoop_spec k (k + 1) [] env0 rest trivial hwfRest henvValid
    (fun w => if w == k then evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2)
              else initAffWires C.inputs x w)
    (initAffWires C.inputs x) (hmatch x)
  dsimp [AffB2Circuit.eval, out']
  rw [hg]
  cases hout : C.out with
  | const b => rfl
  | wire idx neg =>
    have hidx : idx < (k + 1) + rest.length := by
      have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput, k] at this ⊢; omega
    have hev := hloop.2.2 idx hidx
    dsimp only [evalOutput, evalGatesFrom]
    cases hres : res.2 idx with
    | const b =>
      change evalWireVal (evalGatesFrom (initAffWires C.inputs x) k res.1) (res.2 idx) = _ at hev
      rw [hres] at hev
      dsimp only [evalWireVal, k] at hev
      dsimp only [evalOutput]
      rw [hev]
    | wire w n' =>
      change evalWireVal (evalGatesFrom (initAffWires C.inputs x) k res.1) (res.2 idx) = _ at hev
      rw [hres] at hev
      dsimp only [evalWireVal, k] at hev
      dsimp only [evalOutput]
      rw [← hev]
      cases neg <;> cases n' <;>
        cases (evalGatesFrom (initAffWires C.inputs x) C.inputs.length res.1 w) <;> rfl

/-- Helper: promote a top XOR-type gate `g0` into a new affine input wire `k`,
    keeping total potential `G + k` IDENTICAL while strictly decreasing `G` by 1! -/
def promoteTopXor {n : Nat} (C : AffB2Circuit n) (g0 : B2Gate) (rest : List B2Gate)
    (hg : C.gates = g0 :: rest) (hxor : g0.op.isXorType = true) :
    { C' : AffB2Circuit n //
        C'.inputs.length = C.inputs.length + 1 ∧
        C'.size = rest.length ∧
        ∀ x, C'.eval x = C.eval x } := by
  have hwf0 : g0.in1 < C.inputs.length ∧ g0.in2 < C.inputs.length ∧
      ValidGatesFrom (C.inputs.length + 1) rest := by
    have := C.wf; rw [hg] at this; exact this
  let a1 : AffFn n := C.inputs[g0.in1]'(hwf0.1)
  let a2 : AffFn n := C.inputs[g0.in2]'(hwf0.2.1)
  let aNew : AffFn n := (AffFn.const g0.op.tt00).xorFn (a1.xorFn a2)
  let ins' := C.inputs ++ [aNew]
  have hlen : ins'.length = C.inputs.length + 1 := by simp [ins']
  have houtWf' : ValidOutput (ins'.length + rest.length) C.out := by
    have := C.outWf
    rw [hg] at this
    simp only [List.length_cons] at this
    rw [hlen]
    have hEq : C.inputs.length + 1 + rest.length = C.inputs.length + (rest.length + 1) := by omega
    rwa [hEq]
  refine ⟨⟨ins', rest, C.out, by rw [hlen]; exact hwf0.2.2, houtWf'⟩, hlen, rfl, ?_⟩
  intro x
  dsimp [AffB2Circuit.eval]
  rw [hg]
  simp only [evalGatesFrom, hlen]
  have hagree : ∀ w, w < C.inputs.length + 1 →
      initAffWires ins' x w =
        (if w == C.inputs.length then
          evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2)
         else initAffWires C.inputs x w) := by
    intro w hw
    by_cases hwk : w = C.inputs.length
    · subst hwk
      simp only [beq_self_eq_true, ↓reduceIte, initAffWires, ins']
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      rw [List.getElem?_eq_getElem hwf0.1, List.getElem?_eq_getElem hwf0.2.1]
      dsimp [aNew, a1, a2]
      rw [AffFn.eval_xorFn, AffFn.eval_xorFn, AffFn.eval_const, xorType_eval g0.op hxor]
    · have hlt : w < C.inputs.length := by omega
      have hne : (w == C.inputs.length) = false := beq_false_of_ne hwk
      simp only [hne, Bool.false_eq_true, ↓reduceIte, initAffWires, ins']
      rw [List.getElem?_append_left hlt]
  have hcongr := evalGatesFrom_congr (initAffWires ins' x)
    (fun w => if w == C.inputs.length then
      evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2)
      else initAffWires C.inputs x w)
    (C.inputs.length + 1) rest hwf0.2.2 hagree
  cases hout : C.out with
  | const b => rfl
  | wire idx neg =>
    have hidx : idx < C.inputs.length + 1 + rest.length := by
      have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput] at this; omega
    simp only [evalOutput, hcongr idx hidx]

/-- Helper: Triangle / 2-wire collapse! If `g0` (at wire `k`) takes `(v1, v2)` (`v1, v2 < k`),
    `C.out ≠ .wire k _`, and a gate `h` in `rest` takes BOTH `k` and one of `{v1, v2}`,
    replace every gate in `rest` taking `{k, v1}` or `{k, v2}` by a single `B2Gate` on `(v1, v2)`!
    If `g0` had `countReads k rest = 1` (so `g0` is now dead!), we ALSO delete `g0`, giving
    `C'.size = rest.length < C.size` and `C'.inputs = C.inputs`! -/
def collapseTriangleGate (k v1 v2 : Nat) (op0 : B2Op) (g : B2Gate) : B2Gate :=
  if g.in1 == k && g.in2 == v1 then
    ⟨B2Op.ofFn (fun a b => evalOp g.op (evalOp op0 a b) a), v1, v2⟩
  else if g.in1 == v1 && g.in2 == k then
    ⟨B2Op.ofFn (fun a b => evalOp g.op a (evalOp op0 a b)), v1, v2⟩
  else if g.in1 == k && g.in2 == v2 then
    ⟨B2Op.ofFn (fun a b => evalOp g.op (evalOp op0 a b) b), v1, v2⟩
  else if g.in1 == v2 && g.in2 == k then
    ⟨B2Op.ofFn (fun a b => evalOp g.op b (evalOp op0 a b)), v1, v2⟩
  else g

theorem collapseTriangleGate_eval (k v1 v2 : Nat) (op0 : B2Op) (g : B2Gate) (vals : Nat → Bool)
    (hk : vals k = evalOp op0 (vals v1) (vals v2)) :
    let g' := collapseTriangleGate k v1 v2 op0 g
    evalOp g'.op (vals g'.in1) (vals g'.in2) = evalOp g.op (vals g.in1) (vals g.in2) := by
  unfold collapseTriangleGate
  by_cases h1 : (g.in1 == k && g.in2 == v1) = true
  · simp only [h1, ↓reduceIte]
    have ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp h1
    rw [evalOp_ofFn, eq_of_beq e1, eq_of_beq e2, hk]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (g.in1 == v1 && g.in2 == k) = true
    · simp only [h2, ↓reduceIte]
      have ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp h2
      rw [evalOp_ofFn, eq_of_beq e1, eq_of_beq e2, hk]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (g.in1 == k && g.in2 == v2) = true
      · simp only [h3, ↓reduceIte]
        have ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp h3
        rw [evalOp_ofFn, eq_of_beq e1, eq_of_beq e2, hk]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (g.in1 == v2 && g.in2 == k) = true
        · simp only [h4, ↓reduceIte]
          have ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp h4
          rw [evalOp_ofFn, eq_of_beq e1, eq_of_beq e2, hk]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]

theorem collapseTriangleGate_wf (k v1 v2 base : Nat) (op0 : B2Op) (g : B2Gate)
    (hv1 : v1 < base) (hv2 : v2 < base) (hg1 : g.in1 < base) (hg2 : g.in2 < base) :
    let g' := collapseTriangleGate k v1 v2 op0 g
    g'.in1 < base ∧ g'.in2 < base := by
  unfold collapseTriangleGate
  split <;> try exact ⟨hv1, hv2⟩
  split <;> try exact ⟨hv1, hv2⟩
  split <;> try exact ⟨hv1, hv2⟩
  split <;> try exact ⟨hv1, hv2⟩
  exact ⟨hg1, hg2⟩

/-- Shift all wire indices `> k` down by 1 (valid when wire `k` is dead/unread!). -/
def shiftDownWire (k w : Nat) : Nat := if w < k then w else w - 1

def shiftDownGate (k : Nat) (g : B2Gate) : B2Gate :=
  ⟨g.op, shiftDownWire k g.in1, shiftDownWire k g.in2⟩

def shiftDownOutput (k : Nat) : B2Output → B2Output
  | .const b => .const b
  | .wire idx neg => .wire (shiftDownWire k idx) neg

theorem dropDeadFirstGate {n : Nat} (C : AffB2Circuit n) (g0 : B2Gate) (rest : List B2Gate)
    (hg : C.gates = g0 :: rest)
    (hnoRead : countReads C.inputs.length rest = 0)
    (houtNe : ∀ neg, C.out ≠ .wire C.inputs.length neg) :
    ∃ C' : AffB2Circuit n,
      C'.inputs = C.inputs ∧ C'.size = rest.length ∧ ∀ x, C'.eval x = C.eval x := by
  let k := C.inputs.length
  have hwfRest : ValidGatesFrom (k + 1) rest := by have := C.wf; rw [hg] at this; exact this.2.2
  have hshiftWf : ∀ m (gs : List B2Gate), k ≤ m →
      ValidGatesFrom (m + 1) gs → countReads k gs = 0 →
      ValidGatesFrom m (gs.map (shiftDownGate k)) := by
    intro m gs
    induction gs generalizing m with
    | nil => intro _ _ _; trivial
    | cons g gs ih =>
      intro hkm hwf hcr
      rcases hwf with ⟨hi1, hi2, hrest⟩
      simp only [countReads] at hcr
      have hne1 : g.in1 ≠ k := by
        intro heq; rw [heq] at hcr; simp at hcr
      have hne2 : g.in2 ≠ k := by
        intro heq; rw [heq] at hcr; simp at hcr
      have hcrRest : countReads k gs = 0 := by
        have b1 : (g.in1 == k) = false := beq_false_of_ne hne1
        have b2 : (g.in2 == k) = false := beq_false_of_ne hne2
        simp [b1, b2] at hcr; exact hcr
      refine ⟨?_, ?_, ih (m + 1) (by omega) hrest hcrRest⟩
      · dsimp [shiftDownGate, shiftDownWire]; split <;> omega
      · dsimp [shiftDownGate, shiftDownWire]; split <;> omega
  have houtWf' : ValidOutput (k + (rest.map (shiftDownGate k)).length) (shiftDownOutput k C.out) := by
    cases hout : C.out with
    | const b => trivial
    | wire idx neg =>
      have hne : idx ≠ k := fun heq => houtNe neg (by rw [hout, heq])
      have hidx : idx < k + (rest.length + 1) := by
        have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput, k] at this ⊢; exact this
      dsimp [shiftDownOutput, ValidOutput, shiftDownWire]
      simp only [List.length_map]
      split <;> omega
  refine ⟨⟨C.inputs, rest.map (shiftDownGate k), shiftDownOutput k C.out,
    hshiftWf k rest (Nat.le_refl k) hwfRest hnoRead, houtWf'⟩, rfl, by simp [AffB2Circuit.size], ?_⟩
  intro x
  -- Prove evaluation equality by induction on `rest`
  have hevalShift : ∀ m (gs : List B2Gate) (oldVals newVals : Nat → Bool),
      k ≤ m → ValidGatesFrom (m + 1) gs → countReads k gs = 0 →
      (∀ w, w < m + 1 → w ≠ k → newVals (shiftDownWire k w) = oldVals w) →
      ∀ w, w < (m + 1) + gs.length → w ≠ k →
        evalGatesFrom newVals m (gs.map (shiftDownGate k)) (shiftDownWire k w) =
          evalGatesFrom oldVals (m + 1) gs w := by
    intro m gs
    induction gs generalizing m with
    | nil =>
      intro oldVals newVals _ _ _ hagree w hw hne
      exact hagree w (by simpa using hw) hne
    | cons g gs ih =>
      intro oldVals newVals hkm hwf hcr hagree w hw hne
      rcases hwf with ⟨hi1, hi2, hrest⟩
      simp only [countReads] at hcr
      have hne1 : g.in1 ≠ k := fun heq => by rw [heq] at hcr; simp at hcr
      have hne2 : g.in2 ≠ k := fun heq => by rw [heq] at hcr; simp at hcr
      have hcrRest : countReads k gs = 0 := by
        have b1 : (g.in1 == k) = false := beq_false_of_ne hne1
        have b2 : (g.in2 == k) = false := beq_false_of_ne hne2
        simp [b1, b2] at hcr; exact hcr
      simp only [List.map_cons, evalGatesFrom]
      apply ih (m + 1) _ _ (by omega) hrest hcrRest
      · intro u hu hune
        by_cases hum : u = m + 1
        · subst hum
          have hsd : shiftDownWire k (m + 1) = m := by
            unfold shiftDownWire
            have hnot : ¬ (m + 1 < k) := by omega
            simp [hnot]
          rw [hsd]
          simp only [beq_self_eq_true, ↓reduceIte, shiftDownGate]
          rw [hagree g.in1 hi1 hne1, hagree g.in2 hi2 hne2]
        · have hneOld : (u == m + 1) = false := beq_false_of_ne hum
          have hneNew : (shiftDownWire k u == m) = false := by
            apply beq_false_of_ne
            unfold shiftDownWire
            split <;> omega
          simp only [hneOld, hneNew, Bool.false_eq_true, ↓reduceIte]
          exact hagree u (by omega) hune
      · simp only [List.length_cons] at hw; omega
      · exact hne
  dsimp [AffB2Circuit.eval]
  rw [hg]
  simp only [evalGatesFrom]
  cases hout : C.out with
  | const b => rfl
  | wire idx neg =>
    have hne : idx ≠ k := fun heq => houtNe neg (by rw [hout, heq])
    have hidx : idx < (k + 1) + rest.length := by
      have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput, k] at this ⊢; omega
    dsimp [shiftDownOutput, evalOutput]
    congr 1
    apply hevalShift k rest _ (initAffWires C.inputs x) (Nat.le_refl k) hwfRest hnoRead
    · intro w hw hwne
      have hlt : w < k := by omega
      have hsd : shiftDownWire k w = w := by simp [shiftDownWire, hlt]
      dsimp only [k] at hwne
      simp [hsd, hwne]
    · exact hidx
    · exact hne

/-- Helper: If `countReads k rest = 1`, `C.out ≠ .wire k _`, and `hasBothReads v k rest = true`
    (for `v ∈ {g0.in1, g0.in2}`), triangle-collapse that unique child onto `(g0.in1, g0.in2)` and
    delete `g0`! Strictly reduces `size` by 1 while keeping `inputs` identical. -/
theorem collapseTriangleFirstGate {n : Nat} (C : AffB2Circuit n) (g0 : B2Gate) (rest : List B2Gate)
    (hg : C.gates = g0 :: rest)
    (hne12 : g0.in1 ≠ g0.in2)
    (hcr1 : countReads C.inputs.length rest = 1)
    (houtNe : ∀ neg, C.out ≠ .wire C.inputs.length neg)
    (hboth : hasBothReads g0.in1 C.inputs.length rest = true ∨ hasBothReads g0.in2 C.inputs.length rest = true) :
    ∃ C' : AffB2Circuit n,
      C'.inputs = C.inputs ∧ C'.size = rest.length ∧ ∀ x, C'.eval x = C.eval x := by
  let k := C.inputs.length
  have hwf0 : g0.in1 < k ∧ g0.in2 < k ∧ ValidGatesFrom (k + 1) rest := by
    have := C.wf; rw [hg] at this; exact this
  let rest' := rest.map (collapseTriangleGate k g0.in1 g0.in2 g0.op)
  -- Prove `rest'` is valid, has `countReads k rest' = 0`, and computes identical wire values!
  have hwfRest' : ValidGatesFrom (k + 1) rest' := by
    have hgen : ∀ m (gs : List B2Gate), k < m → ValidGatesFrom m gs →
        ValidGatesFrom m (gs.map (collapseTriangleGate k g0.in1 g0.in2 g0.op)) := by
      intro m gs
      induction gs generalizing m with
      | nil => intro _ _; trivial
      | cons g gs ih =>
        intro hkm hwf
        rcases hwf with ⟨hi1, hi2, hrest⟩
        have hc := collapseTriangleGate_wf k g0.in1 g0.in2 m g0.op g (by omega) (by omega) hi1 hi2
        exact ⟨hc.1, hc.2, ih (m + 1) (by omega) hrest⟩
    exact hgen (k + 1) rest (by omega) hwf0.2.2
  have hcrZero : countReads k rest' = 0 := by
    have hgen : ∀ (gs : List B2Gate), countReads k gs = 1 →
        (hasBothReads g0.in1 k gs = true ∨ hasBothReads g0.in2 k gs = true) →
        countReads k (gs.map (collapseTriangleGate k g0.in1 g0.in2 g0.op)) = 0 := by
      intro gs
      induction gs with
      | nil => intro h; simp [countReads] at h
      | cons g gs ih =>
        intro hcr hb
        simp only [List.map_cons, countReads] at hcr ⊢
        by_cases hgk : (g.in1 == k || g.in2 == k) = true
        · simp only [hgk, ↓reduceIte] at hcr
          have hgs0 : countReads k gs = 0 := by omega
          -- Since `countReads k gs = 0`, `hasBothReads _ k gs` MUST be `false`, so `g` MUST have both reads!
          have hnoBothOfZero : ∀ t (ls : List B2Gate), countReads k ls = 0 → hasBothReads t k ls = false := by
            intro t ls
            induction ls with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro hz
              simp only [countReads] at hz
              have hxk : (x.in1 == k || x.in2 == k) = false := by
                cases h : (x.in1 == k || x.in2 == k) with
                | false => rfl
                | true => simp [h] at hz
              simp only [hxk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
              simp [hasBothReads, hxk, ihx hz]
          have hgsNot1 := hnoBothOfZero g0.in1 gs hgs0
          have hgsNot2 := hnoBothOfZero g0.in2 gs hgs0
          have hgBoth : (g.in1 == g0.in1 || g.in2 == g0.in1) = true ∨ (g.in1 == g0.in2 || g.in2 == g0.in2) = true := by
            rcases hb with hb1 | hb2
            · simp only [hasBothReads, hgsNot1, Bool.or_false, Bool.and_eq_true] at hb1
              exact Or.inl hb1.1
            · simp only [hasBothReads, hgsNot2, Bool.or_false, Bool.and_eq_true] at hb2
              exact Or.inr hb2.1
          -- Now `collapseTriangleGate` replaces `g` with `(v1, v2)` where `v1 < k, v2 < k`, so it does NOT read `k`!
          have hne1k : g0.in1 ≠ k := by omega
          have hne2k : g0.in2 ≠ k := by omega
          have hg'NoK : ((collapseTriangleGate k g0.in1 g0.in2 g0.op g).in1 == k ||
                         (collapseTriangleGate k g0.in1 g0.in2 g0.op g).in2 == k) = false := by
            unfold collapseTriangleGate
            have hcases : (g.in1 == k && g.in2 == g0.in1) = true ∨
                          (g.in1 == g0.in1 && g.in2 == k) = true ∨
                          (g.in1 == k && g.in2 == g0.in2) = true ∨
                          (g.in1 == g0.in2 && g.in2 == k) = true := by
              cases a1 : (g.in1 == k) <;> cases a2 : (g.in2 == k) <;>
              cases b1 : (g.in1 == g0.in1) <;> cases b2 : (g.in2 == g0.in1) <;>
              cases c1 : (g.in1 == g0.in2) <;> cases c2 : (g.in2 == g0.in2) <;>
                simp_all [beq_iff_eq] <;> omega
            rcases hcases with c | c | c | c
            · simp [c, beq_false_of_ne hne1k, beq_false_of_ne hne2k]
            · split <;> simp_all [beq_false_of_ne hne1k, beq_false_of_ne hne2k]
            · split
              · dsimp; simp [beq_false_of_ne hne1k, beq_false_of_ne hne2k]
              · split <;> simp_all [beq_false_of_ne hne1k, beq_false_of_ne hne2k]
            · split
              · dsimp; simp [beq_false_of_ne hne1k, beq_false_of_ne hne2k]
              · split
                · dsimp; simp [beq_false_of_ne hne1k, beq_false_of_ne hne2k]
                · split <;> simp_all [beq_false_of_ne hne1k, beq_false_of_ne hne2k]
          -- And all gates in `gs` don't read `k`, so mapping `collapseTriangleGate` leaves `countReads k = 0`!
          have hmap0 : ∀ (ls : List B2Gate), countReads k ls = 0 →
              countReads k (ls.map (collapseTriangleGate k g0.in1 g0.in2 g0.op)) = 0 := by
            intro ls
            induction ls with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro hz
              simp only [countReads] at hz
              have hxk : (x.in1 == k || x.in2 == k) = false := by
                cases h : (x.in1 == k || x.in2 == k) with
                | false => rfl
                | true => simp [h] at hz
              have hx1 : (x.in1 == k) = false := by cases h : (x.in1 == k) <;> simp_all
              have hx2 : (x.in2 == k) = false := by cases h : (x.in2 == k) <;> simp_all
              simp only [hxk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
              have hunch : collapseTriangleGate k g0.in1 g0.in2 g0.op x = x := by
                simp [collapseTriangleGate, hx1, hx2]
              simp [List.map_cons, countReads, hunch, hxk, ihx hz]
          simp [hg'NoK, hmap0 gs hgs0]
        · simp only [hgk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hcr
          have hx1 : (g.in1 == k) = false := by cases h : (g.in1 == k) <;> simp_all
          have hx2 : (g.in2 == k) = false := by cases h : (g.in2 == k) <;> simp_all
          have hunch : collapseTriangleGate k g0.in1 g0.in2 g0.op g = g := by
            simp [collapseTriangleGate, hx1, hx2]
          have hb' : hasBothReads g0.in1 k gs = true ∨ hasBothReads g0.in2 k gs = true := by
            rcases hb with hb1 | hb2
            · simp [hasBothReads, hx1, hx2] at hb1; exact Or.inl hb1
            · simp [hasBothReads, hx1, hx2] at hb2; exact Or.inr hb2
          simp [hunch, hgk, ih hcr hb']
    exact hgen rest hcr1 hboth
  -- Build intermediate circuit `C1` with `g0 :: rest'`, prove `C1.eval = C.eval`, then apply `dropDeadFirstGate`!
  have houtWf1 : ValidOutput (k + (g0 :: rest').length) C.out := by
    have := C.outWf; rw [hg] at this; simpa [rest'] using this
  let C1 : AffB2Circuit n := ⟨C.inputs, g0 :: rest', C.out, ⟨hwf0.1, hwf0.2.1, hwfRest'⟩, houtWf1⟩
  have hC1eval : ∀ x, C1.eval x = C.eval x := by
    intro x
    dsimp [AffB2Circuit.eval, C1]
    rw [hg]
    simp only [evalGatesFrom]
    let vals0 := fun w => if w == k then evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2)
                          else initAffWires C.inputs x w
    have hkVal : vals0 k = evalOp g0.op (vals0 g0.in1) (vals0 g0.in2) := by
      have hne1 : g0.in1 ≠ k := by omega
      have hne2 : g0.in2 ≠ k := by omega
      simp [vals0, hne1, hne2]
    have hmapEval : ∀ m (gs : List B2Gate) (vs : Nat → Bool),
        k < m → vs k = evalOp g0.op (vs g0.in1) (vs g0.in2) →
        evalGatesFrom vs m (gs.map (collapseTriangleGate k g0.in1 g0.in2 g0.op)) =
          evalGatesFrom vs m gs := by
      intro m gs
      induction gs generalizing m with
      | nil => intro vs _ _; rfl
      | cons g gs ih =>
        intro vs hkm hvk
        simp only [List.map_cons, evalGatesFrom]
        rw [collapseTriangleGate_eval k g0.in1 g0.in2 g0.op g vs hvk]
        apply ih (m + 1) _ (by omega)
        have hnek : (k == m) = false := beq_false_of_ne (by omega)
        have hne1 : (g0.in1 == m) = false := beq_false_of_ne (by omega)
        have hne2 : (g0.in2 == m) = false := beq_false_of_ne (by omega)
        simp [hnek, hne1, hne2, hvk]
    rw [hmapEval (k + 1) rest vals0 (by omega) hkVal]
  rcases dropDeadFirstGate C1 g0 rest' rfl hcrZero houtNe with ⟨C', hIn, hSz, hEv⟩
  refine ⟨C', hIn, by simpa [rest'] using hSz, fun x => by rw [hEv x, hC1eval x]⟩

/-! ### Helper: Removing 1 or 2 Inputs on Hyperplane Substitution -/

/-- Drop coordinate `i` from a list of length `k`, shifting indices `> i` down by 1. -/
def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: dropAt i xs

theorem dropAt_length {α : Type} (i : Nat) (xs : List α) (hi : i < xs.length) :
    (dropAt i xs).length + 1 = xs.length := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [dropAt]
    | succ i =>
      simp only [dropAt, List.length_cons] at hi ⊢
      have := ih i (by omega)
      omega

theorem dropAt_getElem?_lt {α : Type} (i w : Nat) (xs : List α) (hw : w < i) :
    (dropAt i xs)[w]? = xs[w]? := by
  induction xs generalizing i w with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases w with
      | zero => rfl
      | succ w => exact ih i w (by omega)

theorem dropAt_getElem?_ge {α : Type} (i w : Nat) (xs : List α) (hw : i ≤ w) :
    (dropAt i xs)[w]? = xs[w + 1]? := by
  induction xs generalizing i w with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases w with
      | zero => omega
      | succ w => exact ih i w (by omega)

/-- Substitute `inputs[v] = targetVal` (via `killStep`), dropping input wire `v` (so `k' = k - 1`)
    and simplifying all gates! Eliminates `g0` PLUS all gates in `rest` reading `v` or `k`! -/
def substDropOne {n : Nat} (C : AffB2Circuit (n + 1)) (g0 : B2Gate) (rest : List B2Gate)
    (hg : C.gates = g0 :: rest)
    (v : Nat) (hv : v < C.inputs.length)
    (p : Fin (n + 1)) (hp : (C.inputs[v]'hv).coeffs p = true)
    (targetVal : Bool) :
    let a := C.inputs[v]'hv
    let s := a.killStep p targetVal
    { C' : AffB2Circuit n //
        C'.inputs.length + 1 = C.inputs.length ∧
        (∀ x, C'.eval x = C.eval (s.embed x)) ∧
        -- If `g0` collapses to a constant `outVal`, BOTH `v` and `k` are `.const`, killing `1 + countReads2 v k rest`!
        (∀ (outVal : Bool),
          (∀ b, evalOp g0.op (if g0.in1 == v then targetVal else b) (if g0.in2 == v then targetVal else b) = outVal) →
          (g0.in1 = v ∨ g0.in2 = v) →
          C'.size + 1 + countReads2 v C.inputs.length rest ≤ C.size) } := by
  intro a s
  let k := C.inputs.length
  let restricted := C.inputs.map (AffFn.restrictBy a p targetVal)
  let newInputs := dropAt v restricted
  have hlenR : restricted.length = k := by simp [restricted, k]
  have hlenNew : newInputs.length + 1 = k := by
    have := dropAt_length v restricted (by rw [hlenR]; exact hv)
    dsimp only [newInputs]; omega
  let env0 : Nat → WireVal := fun w =>
    if w < v then .wire w false
    else if w == v then .const targetVal
    else .wire (w - 1) false
  have henvValid : ∀ w, w < k → ValidWireVal newInputs.length (env0 w) := by
    intro w hw
    dsimp [env0]
    by_cases h1 : w < v
    · simp only [h1, ↓reduceIte, ValidWireVal]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w = v
      · subst h2; simp [ValidWireVal]
      · have hne : (w == v) = false := beq_false_of_ne h2
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ValidWireVal]; omega
  have hmatch : ∀ x w, w < k →
      evalWireVal (initAffWires newInputs x) (env0 w) = initAffWires C.inputs (s.embed x) w := by
    intro x w hw
    dsimp [env0]
    by_cases h1 : w < v
    · simp only [h1, ↓reduceIte, evalWireVal, Bool.false_xor, initAffWires, newInputs]
      rw [dropAt_getElem?_lt v w restricted h1]
      have hlt : w < restricted.length := by rw [hlenR]; omega
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hw]
      simp only [restricted, List.getElem_map]
      exact AffFn.eval_restrictBy a p hp targetVal (C.inputs[w]'hw) x
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w = v
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, evalWireVal, initAffWires]
        rw [List.getElem?_eq_getElem hv]
        exact (AffFn.eval_killStep a p hp targetVal x).symm
      · have hne : (w == v) = false := beq_false_of_ne h2
        simp only [hne, Bool.false_eq_true, ↓reduceIte, evalWireVal, Bool.false_xor, initAffWires, newInputs]
        rw [dropAt_getElem?_ge v (w - 1) restricted (by omega)]
        have hsub : w - 1 + 1 = w := by omega
        rw [hsub]
        have hlt : w < restricted.length := by rw [hlenR]; omega
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hw]
        simp only [restricted, List.getElem_map]
        exact AffFn.eval_restrictBy a p hp targetVal (C.inputs[w]'hw) x
  let rb := rebuildAffCircuit C newInputs env0 henvValid s.embed hmatch
  refine ⟨rb.1, by rw [rb.2.1]; exact hlenNew, rb.2.2.2, ?_⟩
  intro outVal hconstOut hvin
  have hszEq : rb.1.size = (simplifyGatesLoop newInputs.length k [] env0 (g0 :: rest)).1.length := by
    unfold AffB2Circuit.size
    rw [rb.2.2.1, hg]
  have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
  rw [hszEq, hCsz]
  simp only [simplifyGatesLoop]
  have henvV : env0 v = .const targetVal := by
    dsimp [env0]
    have hnot : ¬ (v < v) := by omega
    simp [hnot]
  -- Prove `simplifyGate` on `g0` emits 0 gates AND outputs `.const outVal`!
  have hg0Simp : simplifyGate newInputs.length [] g0.op (env0 g0.in1) (env0 g0.in2) = ([], .const outVal) := by
    rcases hvin with h1 | h2
    · rw [h1, henvV]
      cases hv2 : env0 g0.in2 with
      | const b =>
        dsimp [simplifyGate]
        have h := hconstOut b
        simp only [h1, beq_self_eq_true, ↓reduceIte] at h
        by_cases h12 : g0.in2 = v
        · rw [h12, henvV] at hv2; cases hv2
          simp only [h12, beq_self_eq_true, ↓reduceIte] at h
          rw [h]
        · have hne : (g0.in2 == v) = false := beq_false_of_ne h12
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          rw [h]
      | wire w neg =>
        dsimp [simplifyGate]
        have hne : g0.in2 ≠ v := by intro heq; rw [heq, henvV] at hv2; cases hv2
        have hbeq : (g0.in2 == v) = false := beq_false_of_ne hne
        have r0 := hconstOut neg
        have r1 := hconstOut (!neg)
        simp only [h1, beq_self_eq_true, hbeq, Bool.false_eq_true, ↓reduceIte] at r0 r1
        rw [r0, r1]; simp
    · rw [h2, henvV]
      cases hv1 : env0 g0.in1 with
      | const b =>
        dsimp [simplifyGate]
        have h := hconstOut b
        simp only [h2, beq_self_eq_true, ↓reduceIte] at h
        by_cases h12 : g0.in1 = v
        · rw [h12, henvV] at hv1; cases hv1
          simp only [h12, beq_self_eq_true, ↓reduceIte] at h
          rw [h]
        · have hne : (g0.in1 == v) = false := beq_false_of_ne h12
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
          rw [h]
      | wire w neg =>
        dsimp [simplifyGate]
        have hne : g0.in1 ≠ v := by intro heq; rw [heq, henvV] at hv1; cases hv1
        have hbeq : (g0.in1 == v) = false := beq_false_of_ne hne
        have r0 := hconstOut neg
        have r1 := hconstOut (!neg)
        simp only [h2, beq_self_eq_true, hbeq, Bool.false_eq_true, ↓reduceIte] at r0 r1
        rw [r0, r1]; simp
  rw [hg0Simp]
  dsimp
  have hnevk : (v == k) = false := beq_false_of_ne (by omega)
  have h2elim := simplifyGatesLoop_const2_elim newInputs.length (k + 1) v k targetVal outVal []
    (fun w => if w == k then .const outVal else env0 w) rest (by omega) (by omega)
    (by simp [hnevk, henvV]) (by simp)
  dsimp only [k] at h2elim ⊢
  simp only [List.length_nil, Nat.zero_add] at h2elim
  omega

/-- Bottleneck double-input drop: when BOTH `g0.in1` and `g0.in2` (`g0.in1 ≠ g0.in2`) have fanout 1
    (read ONLY by `g0`, NOT by `rest` and NOT by `C.out`), substituting `inputs[g0.in1] = killConstL`
    drops BOTH input wires (`k' = k - 2`) AND eliminates `g0` + `countReads k rest` gates! -/
def substDropTwo {n : Nat} (C : AffB2Circuit (n + 1)) (g0 : B2Gate) (rest : List B2Gate)
    (hg : C.gates = g0 :: rest)
    (hne12 : g0.in1 ≠ g0.in2)
    (hv1 : g0.in1 < C.inputs.length) (hv2 : g0.in2 < C.inputs.length)
    (hr1 : countReads g0.in1 rest = 0) (hr2 : countReads g0.in2 rest = 0)
    (houtNe1 : ∀ neg, C.out ≠ .wire g0.in1 neg) (houtNe2 : ∀ neg, C.out ≠ .wire g0.in2 neg)
    (p : Fin (n + 1)) (hp : (C.inputs[g0.in1]'hv1).coeffs p = true)
    (hand : g0.op.isAndType = true) :
    let a := C.inputs[g0.in1]'hv1
    let s := a.killStep p g0.op.killConstL
    { C' : AffB2Circuit n //
        C'.inputs.length + 2 = C.inputs.length ∧
        C'.size + 1 + countReads C.inputs.length rest ≤ C.size ∧
        ∀ x, C'.eval x = C.eval (s.embed x) } := by
  intro a s
  let k := C.inputs.length
  let vLo := min g0.in1 g0.in2
  let vHi := max g0.in1 g0.in2
  have hvLoLt : vLo < vHi := by dsimp [vLo, vHi]; omega
  have hvHiLt : vHi < k := by dsimp [vHi]; omega
  let restricted := C.inputs.map (AffFn.restrictBy a p g0.op.killConstL)
  let drop1 := dropAt vHi restricted
  let newInputs := dropAt vLo drop1
  have hlenR : restricted.length = k := by simp [restricted, k]
  have hlenD1 : drop1.length + 1 = k := by
    have := dropAt_length vHi restricted (by rw [hlenR]; exact hvHiLt); dsimp only [drop1]; omega
  have hlenNew : newInputs.length + 2 = k := by
    have := dropAt_length vLo drop1 (by omega); dsimp only [newInputs]; omega
  -- Map `w ∈ {0..k-1} \ {vLo, vHi}` to its shifted wire in `0..k-3`, map `k` to `.const killOutL`!
  let envRest : Nat → WireVal := fun w =>
    if w == k then .const g0.op.killOutL
    else if w < vLo then .wire w false
    else if w < vHi then .wire (w - 1) false
    else .wire (w - 2) false
  let res := simplifyGatesLoop newInputs.length (k + 1) [] envRest rest
  have hwfRest : ValidGatesFrom (k + 1) rest := by have := C.wf; rw [hg] at this; exact this.2.2
  -- Prove `simplifyGatesLoop` only inspects `envRest` on wires `w ≠ vLo, w ≠ vHi`!
  -- Actually even cleaner: map `vLo, vHi` to `.const false` in `envRest` (unused in `rest` and `C.out`!),
  -- then `ValidWireVal newInputs.length (envRest w)` holds for ALL `w < k + 1`!
  let envSafe : Nat → WireVal := fun w =>
    if w == k then .const g0.op.killOutL
    else if w == vLo || w == vHi then .const false
    else if w < vLo then .wire w false
    else if w < vHi then .wire (w - 1) false
    else .wire (w - 2) false
  let resS := simplifyGatesLoop newInputs.length (k + 1) [] envSafe rest
  have henvValid : ∀ w, w < k + 1 → ValidWireVal (newInputs.length + 0) (envSafe w) := by
    intro w hw
    dsimp [envSafe]
    by_cases hwk : w = k
    · subst hwk; simp [ValidWireVal]
    · have b1 : (w == k) = false := beq_false_of_ne hwk
      simp only [b1, Bool.false_eq_true, ↓reduceIte]
      by_cases hbad : (w == vLo || w == vHi) = true
      · simp [hbad, ValidWireVal]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hneLo : w ≠ vLo := fun h => by subst h; simp at hbad
        have hneHi : w ≠ vHi := fun h => by subst h; simp at hbad
        split
        · simp [ValidWireVal]; omega
        · split
          · simp [ValidWireVal]; omega
          · simp [ValidWireVal]; omega
  -- Helper: any gate in `rest` does NOT read `vLo` or `vHi` (`countReads g0.in1 rest = 0`, `countReads g0.in2 rest = 0`).
  -- Thus modifying `oldVals` at `vLo, vHi` doesn't change `evalGatesFrom` on `rest`!
  have hEvalSafe : ∀ (x : Fin n → Bool),
      let oldBase := fun w =>
        if w == k then evalOp g0.op (initAffWires C.inputs (s.embed x) g0.in1) (initAffWires C.inputs (s.embed x) g0.in2)
        else if w == vLo || w == vHi then false
        else initAffWires C.inputs (s.embed x) w
      (∀ w, w < k + 1 → evalWireVal (evalGatesFrom (initAffWires newInputs x) newInputs.length []) (envSafe w) = oldBase w) ∧
      (∀ w, w < (k + 1) + rest.length → w ≠ vLo → w ≠ vHi →
        evalGatesFrom oldBase (k + 1) rest w =
        evalGatesFrom (fun u => if u == k then evalOp g0.op (initAffWires C.inputs (s.embed x) g0.in1) (initAffWires C.inputs (s.embed x) g0.in2)
                                else initAffWires C.inputs (s.embed x) u) (k + 1) rest w) := by
    intro x
    dsimp only
    constructor
    · intro w hw
      dsimp [envSafe, evalGatesFrom]
      by_cases hwk : w = k
      · subst hwk
        simp only [beq_self_eq_true, ↓reduceIte, evalWireVal, initAffWires]
        rw [List.getElem?_eq_getElem hv1]
        dsimp only
        have haKill : (C.inputs[g0.in1]'hv1).eval (s.embed x) = g0.op.killConstL :=
          AffFn.eval_killStep a p hp g0.op.killConstL x
        rw [haKill, andType_killL g0.op hand]
      · have b1 : (w == k) = false := beq_false_of_ne hwk
        simp only [b1, Bool.false_eq_true, ↓reduceIte]
        by_cases hbad : (w == vLo || w == vHi) = true
        · simp [hbad, evalWireVal]
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hneLo : w ≠ vLo := fun h => by subst h; simp at hbad
          have hneHi : w ≠ vHi := fun h => by subst h; simp at hbad
          have hwkLt : w < k := by omega
          by_cases hlt1 : w < vLo
          · simp only [hlt1, ↓reduceIte, evalWireVal, Bool.false_xor, initAffWires, newInputs, drop1]
            rw [dropAt_getElem?_lt vLo w _ hlt1, dropAt_getElem?_lt vHi w restricted (by omega)]
            have hltR : w < restricted.length := by rw [hlenR]; exact hwkLt
            rw [List.getElem?_eq_getElem hltR, List.getElem?_eq_getElem hwkLt]
            simp only [restricted, List.getElem_map]
            exact AffFn.eval_restrictBy a p hp g0.op.killConstL (C.inputs[w]'hwkLt) x
          · simp only [hlt1, ↓reduceIte]
            by_cases hlt2 : w < vHi
            · simp only [hlt2, ↓reduceIte, evalWireVal, Bool.false_xor, initAffWires, newInputs, drop1]
              rw [dropAt_getElem?_ge vLo (w - 1) _ (by omega)]
              have hsub : w - 1 + 1 = w := by omega
              rw [hsub, dropAt_getElem?_lt vHi w restricted hlt2]
              have hltR : w < restricted.length := by rw [hlenR]; exact hwkLt
              rw [List.getElem?_eq_getElem hltR, List.getElem?_eq_getElem hwkLt]
              simp only [restricted, List.getElem_map]
              exact AffFn.eval_restrictBy a p hp g0.op.killConstL (C.inputs[w]'hwkLt) x
            · simp only [hlt2, ↓reduceIte, evalWireVal, Bool.false_xor, initAffWires, newInputs, drop1]
              rw [dropAt_getElem?_ge vLo (w - 2) _ (by omega)]
              rw [dropAt_getElem?_ge vHi (w - 2 + 1) restricted (by omega)]
              have hsub : w - 2 + 1 + 1 = w := by omega
              rw [hsub]
              have hltR : w < restricted.length := by rw [hlenR]; exact hwkLt
              rw [List.getElem?_eq_getElem hltR, List.getElem?_eq_getElem hwkLt]
              simp only [restricted, List.getElem_map]
              exact AffFn.eval_restrictBy a p hp g0.op.killConstL (C.inputs[w]'hwkLt) x
    · -- Congruence when `vLo, vHi` are never read by `rest`
      have hcrLo : countReads vLo rest = 0 := by
        dsimp only [vLo]
        by_cases hle : g0.in1 ≤ g0.in2
        · rw [Nat.min_eq_left hle]; exact hr1
        · rw [Nat.min_eq_right (by omega)]; exact hr2
      have hcrHi : countReads vHi rest = 0 := by
        dsimp only [vHi]
        by_cases hle : g0.in1 ≤ g0.in2
        · rw [Nat.max_eq_right hle]; exact hr2
        · rw [Nat.max_eq_left (by omega)]; exact hr1
      have hgen : ∀ m (gs : List B2Gate) (vA vB : Nat → Bool),
          k < m → ValidGatesFrom m gs → countReads vLo gs = 0 → countReads vHi gs = 0 →
          (∀ u, u < m → u ≠ vLo → u ≠ vHi → vA u = vB u) →
          ∀ w, w < m + gs.length → w ≠ vLo → w ≠ vHi →
            evalGatesFrom vA m gs w = evalGatesFrom vB m gs w := by
        intro m gs
        induction gs generalizing m with
        | nil => intro vA vB _ _ _ _ hag w hw h1 h2; exact hag w (by simpa using hw) h1 h2
        | cons g gs ih =>
          intro vA vB hkm hwf hlo hhi hag w hw h1 h2
          rcases hwf with ⟨hi1, hi2, hrest⟩
          simp only [countReads] at hlo hhi
          have hne1Lo : g.in1 ≠ vLo := fun h => by rw [h] at hlo; simp at hlo
          have hne2Lo : g.in2 ≠ vLo := fun h => by rw [h] at hlo; simp at hlo
          have hne1Hi : g.in1 ≠ vHi := fun h => by rw [h] at hhi; simp at hhi
          have hne2Hi : g.in2 ≠ vHi := fun h => by rw [h] at hhi; simp at hhi
          have hloR : countReads vLo gs = 0 := by
            simp [beq_false_of_ne hne1Lo, beq_false_of_ne hne2Lo] at hlo; exact hlo
          have hhiR : countReads vHi gs = 0 := by
            simp [beq_false_of_ne hne1Hi, beq_false_of_ne hne2Hi] at hhi; exact hhi
          simp only [evalGatesFrom]
          apply ih (m + 1) _ _ (by omega) hrest hloR hhiR
          · intro u hu u1 u2
            by_cases hum : u = m
            · subst hum
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [hag g.in1 hi1 hne1Lo hne1Hi, hag g.in2 hi2 hne2Lo hne2Hi]
            · simp only [beq_false_of_ne hum, Bool.false_eq_true, ↓reduceIte]
              exact hag u (by omega) u1 u2
          · simp only [List.length_cons] at hw; omega
          · exact h1
          · exact h2
      apply hgen (k + 1) rest _ _ (by omega) hwfRest hcrLo hcrHi
      intro u hu u1 u2
      have b1 : (u == vLo) = false := beq_false_of_ne u1
      have b2 : (u == vHi) = false := beq_false_of_ne u2
      simp [b1, b2]
  let x0 : Fin n → Bool := fun _ => false
  have hloop0 := simplifyGatesLoop_spec newInputs.length (k + 1) [] envSafe rest
    trivial hwfRest henvValid _ (initAffWires newInputs x0) (hEvalSafe x0).1
  let out' : B2Output :=
    match C.out with
    | .const b => .const b
    | .wire idx neg =>
      match resS.2 idx with
      | .const b => .const (xor neg b)
      | .wire w n' => .wire w (xor neg n')
  have houtWf : ValidOutput (newInputs.length + resS.1.length) out' := by
    dsimp [out']
    cases hout : C.out with
    | const b => trivial
    | wire idx neg =>
      have hidx : idx < (k + 1) + rest.length := by
        have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput, k] at this ⊢; omega
      have hv := hloop0.2.1 idx hidx
      dsimp
      cases hres : resS.2 idx with
      | const _ => trivial
      | wire w n' =>
        change ValidWireVal (newInputs.length + resS.1.length) (resS.2 idx) at hv
        rw [hres] at hv
        exact hv
  have hszDrop : resS.1.length + 1 + countReads k rest ≤ C.size := by
    have h1 := simplifyGatesLoop_const_elim newInputs.length (k + 1) k g0.op.killOutL [] envSafe rest
      (by omega) (by simp [envSafe])
    have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
    simp only [List.length_nil, Nat.zero_add] at h1
    dsimp only [resS]; omega
  refine ⟨⟨newInputs, resS.1, out', hloop0.1, houtWf⟩, hlenNew, hszDrop, ?_⟩
  intro x
  have hloop := simplifyGatesLoop_spec newInputs.length (k + 1) [] envSafe rest
    trivial hwfRest henvValid _ (initAffWires newInputs x) (hEvalSafe x).1
  dsimp [AffB2Circuit.eval, out']
  rw [hg]
  cases hout : C.out with
  | const b => rfl
  | wire idx neg =>
    have hidx : idx < (k + 1) + rest.length := by
      have := C.outWf; rw [hout, hg] at this; dsimp [ValidOutput, k] at this ⊢; omega
    have hne1 : idx ≠ g0.in1 := fun h => houtNe1 neg (by rw [hout, h])
    have hne2 : idx ≠ g0.in2 := fun h => houtNe2 neg (by rw [hout, h])
    have hneLo : idx ≠ vLo := by
      dsimp only [vLo]
      by_cases hle : g0.in1 ≤ g0.in2
      · rw [Nat.min_eq_left hle]; exact hne1
      · rw [Nat.min_eq_right (by omega)]; exact hne2
    have hneHi : idx ≠ vHi := by
      dsimp only [vHi]
      by_cases hle : g0.in1 ≤ g0.in2
      · rw [Nat.max_eq_right hle]; exact hne2
      · rw [Nat.max_eq_left (by omega)]; exact hne1
    have hev1 := hloop.2.2 idx hidx
    have hev2 := (hEvalSafe x).2 idx hidx hneLo hneHi
    simp only [evalOutput, evalGatesFrom]
    cases hres : resS.2 idx with
    | const b =>
      change evalWireVal (evalGatesFrom (initAffWires newInputs x) newInputs.length resS.1) (resS.2 idx) = _ at hev1
      rw [hres] at hev1
      dsimp only [evalWireVal, k] at hev1 hev2
      dsimp only [evalOutput]
      rw [hev1, hev2]
    | wire w n' =>
      change evalWireVal (evalGatesFrom (initAffWires newInputs x) newInputs.length resS.1) (resS.2 idx) = _ at hev1
      rw [hres] at hev1
      dsimp only [evalWireVal, k] at hev1 hev2
      dsimp only [evalOutput]
      rw [← hev2, ← hev1]
      cases neg <;> cases n' <;>
        cases (evalGatesFrom (initAffWires newInputs x) newInputs.length resS.1 w) <;> rfl

/-! ### Complete Constructive `GateElimStepSystem` Realizing `demenkov_kulikov_4n_cert` -/

theorem initPot_dk_eqv (k : Nat) :
    (initPot demenkov_kulikov_4n_cert.weights #[k]).Eqv (RatQ.ofNat k) := by
  unfold initPot finSumRatQ demenkov_kulikov_4n_cert
  dsimp [Array.getD]
  have hw1 : (RatQ.mk 1 1).Valid := by simp [RatQ.Valid]
  have hmul : ((RatQ.mk 1 1).mulIntRed (k : Int)).Eqv (RatQ.ofNat k) := by
    have e1 := RatQ.mulIntRed_eqv hw1 (k : Int)
    unfold RatQ.Eqv at e1 ⊢
    unfold RatQ.mulInt at e1
    unfold RatQ.ofNat at ⊢
    dsimp at e1 ⊢
    simp only [Int.one_mul] at e1
    omega
  have hv1 : RatQ.zero.Valid := by simp [RatQ.zero, RatQ.Valid]
  have hv2 : ((RatQ.mk 1 1).mulIntRed (k : Int)).Valid := RatQ.mulIntRed_valid hw1 _
  have hv3 : (RatQ.ofNat k).Valid := by simp [RatQ.ofNat, RatQ.Valid]
  have s1 := RatQ.addRed_eqv hv1 hv2
  have s2 := RatQ.add_eqv_add hv1 hv1 hv2 hv3 (RatQ.Eqv_refl _) hmul
  have s3 := RatQ.zero_add_eqv (RatQ.ofNat k)
  exact RatQ.Eqv_trans (RatQ.add_valid hv1 hv2) s1
    (RatQ.Eqv_trans (RatQ.add_valid hv1 hv3) s2 s3)

/-- `totalPot #[⟨1, 1⟩] g #[k] ≤ totalPot #[⟨1, 1⟩] g' #[k']` whenever `g + k ≤ g' + k'`. -/
theorem totalPot_dk_le {g1 k1 g2 k2 : Nat} (h : g1 + k1 ≤ g2 + k2) :
    (totalPot demenkov_kulikov_4n_cert.weights g1 #[k1]).Le
      (totalPot demenkov_kulikov_4n_cert.weights g2 #[k2]) := by
  have hw : ∀ j, j < demenkov_kulikov_4n_cert.weights.size →
      (demenkov_kulikov_4n_cert.weights.getD j RatQ.zero).NonNeg :=
    checkB2Potential_weight_nonNeg demenkov_kulikov_4n_verified
  have hOf : ∀ m, (RatQ.ofNat m).Valid := fun _ => by simp [RatQ.ofNat, RatQ.Valid]
  have hP1 := initPot_valid hw #[k1]
  have hP2 := initPot_valid hw #[k2]
  have e1 : (totalPot demenkov_kulikov_4n_cert.weights g1 #[k1]).Eqv
            ((RatQ.ofNat g1).add (RatQ.ofNat k1)) :=
    RatQ.add_eqv_add (hOf _) (hOf _) hP1 (hOf _) (RatQ.Eqv_refl _) (initPot_dk_eqv k1)
  have e2 : (totalPot demenkov_kulikov_4n_cert.weights g2 #[k2]).Eqv
            ((RatQ.ofNat g2).add (RatQ.ofNat k2)) :=
    RatQ.add_eqv_add (hOf _) (hOf _) hP2 (hOf _) (RatQ.Eqv_refl _) (initPot_dk_eqv k2)
  have hmid : ((RatQ.ofNat g1).add (RatQ.ofNat k1)).Le ((RatQ.ofNat g2).add (RatQ.ofNat k2)) := by
    unfold RatQ.Le RatQ.add RatQ.ofNat
    dsimp; omega
  have hstep1 := RatQ.Le_of_eqv_left (RatQ.add_valid (hOf _) (hOf _)) (RatQ.add_valid (hOf _) hP1)
    (RatQ.add_valid (hOf _) (hOf _)) e1.symm hmid
  exact RatQ.Le_of_eqv_right (RatQ.add_valid (hOf _) hP1) (RatQ.add_valid (hOf _) (hOf _))
    (RatQ.add_valid (hOf _) hP2) e2.symm hstep1

/-- An affine disperser on `n > s0` variables cannot have `C.out = .wire v neg` for any input wire `v < k`. -/
theorem disperser_out_not_input {n s0 : Nat} (hgt : s0 < n) (C : AffB2Circuit n)
    (hf : IsDisperser .affine n s0 C.eval) (v : Nat) (hv : v < C.inputs.length) (neg : Bool) :
    C.out ≠ .wire v neg := by
  intro hout
  let a : AffFn n := if neg then (C.inputs[v]'hv).neg else C.inputs[v]'hv
  apply disperser_not_aff hgt hf a
  funext x
  dsimp [AffB2Circuit.eval]
  rw [hout]
  dsimp [evalOutput]
  rw [evalGatesFrom_lt _ _ _ v hv]
  dsimp [initAffWires]
  rw [List.getElem?_eq_getElem hv]
  dsimp [a]
  cases neg
  · simp
  · simp [AffFn.eval_neg]

/-- An affine disperser on `n > s0` variables cannot have `C.out = .wire k neg` when the first gate `g0`
    is `AndType` with a non-constant left input `inputs[g0.in1]`. -/
theorem disperser_out_not_topAnd {n s0 : Nat} (hgt : s0 < n) (C : AffB2Circuit n)
    (g0 : B2Gate) (rest : List B2Gate) (hg : C.gates = g0 :: rest)
    (hf : IsDisperser .affine n s0 C.eval)
    (hi1 : g0.in1 < C.inputs.length)
    (hnonConst : (C.inputs[g0.in1]'hi1).isConst = false)
    (hand : g0.op.isAndType = true)
    (neg : Bool) :
    C.out ≠ .wire C.inputs.length neg := by
  intro hout
  cases n with
  | zero => omega
  | succ m =>
    let a1 := C.inputs[g0.in1]'hi1
    rcases a1.findPivot_of_not_isConst hnonConst with ⟨p, _, hp⟩
    let s := a1.killStep p g0.op.killConstL
    have hf' := hf.restrict s (a1.killStep_kind_affine p g0.op.killConstL)
    rcases hf'.nonConst (by omega) with ⟨x, y, hxy⟩
    have hevConst : ∀ z : Fin m → Bool, C.eval (s.embed z) = xor neg g0.op.killOutL := by
      intro z
      dsimp [AffB2Circuit.eval]
      rw [hg, hout]
      simp only [evalOutput, evalGatesFrom]
      rw [evalGatesFrom_lt _ (C.inputs.length + 1) rest C.inputs.length (by omega)]
      simp only [beq_self_eq_true, ↓reduceIte, initAffWires]
      rw [List.getElem?_eq_getElem hi1]
      dsimp only [a1, s]
      have hk := AffFn.eval_killStep a1 p hp g0.op.killConstL z
      dsimp only [a1] at hk
      rw [hk, andType_killL g0.op hand]
    dsimp at hxy
    rw [hevConst x, hevConst y] at hxy
    exact hxy rfl

private theorem getD_singleton {α : Type} (x d : α) : #[x].getD 0 d = x := rfl

/-- Constructive `GateElimStepSystem` realizing `demenkov_kulikov_4n_cert` on `AffB2Circuit`! -/
def dkStepSystem (s0 : Nat) : GateElimStepSystem demenkov_kulikov_4n_cert s0 where
  State := AffB2Circuit
  size := fun C => C.size
  feat := fun C => #[C.inputs.length]
  ValidState := fun C => IsDisperser .affine _ s0 C.eval
  step := by
    intro n C hgt hvalid
    cases hg : C.gates with
    | nil =>
      -- Base impossibility: 0-gate `AffB2Circuit` computes a constant or affine function!
      exfalso
      cases hout : C.out with
      | const b =>
        apply disperser_not_aff hgt hvalid (AffFn.const b)
        funext x
        dsimp [AffB2Circuit.eval]
        rw [hg, hout, AffFn.eval_const]
        rfl
      | wire idx neg =>
        have hidx : idx < C.inputs.length := by
          have := C.outWf; rw [hout, hg] at this; simpa [ValidOutput] using this
        exact disperser_out_not_input hgt C hvalid idx hidx neg hout
    | cons g0 rest =>
      let k := C.inputs.length
      have hwf0 : g0.in1 < k ∧ g0.in2 < k ∧ ValidGatesFrom (k + 1) rest := by
        have := C.wf; rw [hg] at this; exact this
      have hi1 : g0.in1 < k := hwf0.1
      have hi2 : g0.in2 < k := hwf0.2.1
      -- Cleanup 1: Diagonal gate `g0.in1 = g0.in2`
      by_cases heq12 : g0.in1 = g0.in2
      · left
        let r0 := evalOp g0.op false false
        let r1 := evalOp g0.op true true
        let wv0 : WireVal := if r0 == r1 then .const r0 else .wire g0.in1 r0
        have hwv0 : ValidWireVal k wv0 := by
          dsimp [wv0]; split <;> first | trivial | exact hi1
        have heq0 : ∀ x, evalWireVal (initAffWires C.inputs x) wv0 =
            evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2) := by
          intro x
          rw [← heq12]
          dsimp [wv0, r0, r1]
          by_cases hrr : (evalOp g0.op false false == evalOp g0.op true true) = true
          · simp only [hrr, ↓reduceIte, evalWireVal]
            have hE : evalOp g0.op false false = evalOp g0.op true true := eq_of_beq hrr
            cases initAffWires C.inputs x g0.in1 <;> simp [hE]
          · simp only [hrr, Bool.false_eq_true, ↓reduceIte, evalWireVal]
            have hN : evalOp g0.op false false ≠ evalOp g0.op true true := fun h => hrr (beq_iff_eq.mpr h)
            cases h0 : evalOp g0.op false false <;> cases h1 : evalOp g0.op true true <;>
              cases initAffWires C.inputs x g0.in1 <;> simp_all
        let r := elimFirstGate C g0 rest hg wv0 hwv0 heq0
        refine ⟨r.1, ?_, ?_, ?_⟩
        · have heq : r.1.eval = C.eval := funext r.2.2.2
          rwa [heq]
        · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
          have := r.2.2.1; omega
        · apply totalPot_dk_le
          have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
          rw [r.2.1]; have := r.2.2.1; omega
      -- Cleanup 2: Constant operator `g0.op.isConst = true`
      · by_cases hconstOp : g0.op.isConst = true
        · left
          let r := elimFirstGate C g0 rest hg (.const g0.op.tt00) trivial
            (fun x => (isConst_eval g0.op hconstOp _ _).symm)
          refine ⟨r.1, ?_, ?_, ?_⟩
          · have heq : r.1.eval = C.eval := funext r.2.2.2; rwa [heq]
          · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
            have := r.2.2.1; omega
          · apply totalPot_dk_le
            have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
            rw [r.2.1]; have := r.2.2.1; omega
        -- Cleanup 3: Unary operator `g0.op.isUnary = true`
        · by_cases hunaryOp : g0.op.isUnary = true
          · left
            rcases isUnary_cases g0.op hunaryOp with ⟨neg, hL⟩ | ⟨neg, hR⟩
            · let r := elimFirstGate C g0 rest hg (.wire g0.in1 neg) hi1
                (fun x => (asLeftOnly_spec g0.op neg hL _ _).symm)
              refine ⟨r.1, ?_, ?_, ?_⟩
              · have heq : r.1.eval = C.eval := funext r.2.2.2; rwa [heq]
              · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                have := r.2.2.1; omega
              · apply totalPot_dk_le
                have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                rw [r.2.1]; have := r.2.2.1; omega
            · let r := elimFirstGate C g0 rest hg (.wire g0.in2 neg) hi2
                (fun x => (asRightOnly_spec g0.op neg hR _ _).symm)
              refine ⟨r.1, ?_, ?_, ?_⟩
              · have heq : r.1.eval = C.eval := funext r.2.2.2; rwa [heq]
              · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                have := r.2.2.1; omega
              · apply totalPot_dk_le
                have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                rw [r.2.1]; have := r.2.2.1; omega
          -- Cleanup 4: Top XOR-type gate -> promote to new affine input wire!
          · by_cases hxorOp : g0.op.isXorType = true
            · left
              let r := promoteTopXor C g0 rest hg hxorOp
              refine ⟨r.1, ?_, ?_, ?_⟩
              · have heq : r.1.eval = C.eval := funext r.2.2.2; rwa [heq]
              · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                rw [r.2.2.1]; omega
              · apply totalPot_dk_le
                have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                rw [r.2.1, r.2.2.1, hCsz]; omega
            -- Now `g0.op.isAndType = true`!
            · have hand : g0.op.isAndType = true := by
                rcases (b2Op_partition g0.op).1 with hc | hu | hx | ha
                · exact absurd hc hconstOp
                · exact absurd hu hunaryOp
                · exact absurd hx hxorOp
                · exact ha
              -- Cleanup 5: Left input `C.inputs[g0.in1]` is constant!
              by_cases hc1 : (C.inputs[g0.in1]'hi1).isConst = true
              · left
                let a := (C.inputs[g0.in1]'hi1).constBit
                let r0 := evalOp g0.op a false
                let r1 := evalOp g0.op a true
                let wv0 : WireVal := if r0 == r1 then .const r0 else .wire g0.in2 r0
                have hwv0 : ValidWireVal k wv0 := by dsimp [wv0]; split <;> first | trivial | exact hi2
                have heq0 : ∀ x, evalWireVal (initAffWires C.inputs x) wv0 =
                    evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2) := by
                  intro x
                  have h1 : initAffWires C.inputs x g0.in1 = a := by
                    dsimp [initAffWires, a]
                    rw [List.getElem?_eq_getElem hi1]
                    exact AffFn.eval_of_isConst _ hc1 x
                  rw [h1]
                  dsimp [wv0, r0, r1]
                  by_cases hrr : (evalOp g0.op a false == evalOp g0.op a true) = true
                  · simp only [hrr, ↓reduceIte, evalWireVal]
                    have hE : evalOp g0.op a false = evalOp g0.op a true := eq_of_beq hrr
                    cases initAffWires C.inputs x g0.in2 <;> simp [hE]
                  · simp only [hrr, Bool.false_eq_true, ↓reduceIte, evalWireVal]
                    have hN : evalOp g0.op a false ≠ evalOp g0.op a true := fun h => hrr (beq_iff_eq.mpr h)
                    cases h0 : evalOp g0.op a false <;> cases h2 : evalOp g0.op a true <;>
                      cases initAffWires C.inputs x g0.in2 <;> simp_all
                let r := elimFirstGate C g0 rest hg wv0 hwv0 heq0
                refine ⟨r.1, ?_, ?_, ?_⟩
                · have heq : r.1.eval = C.eval := funext r.2.2.2; rwa [heq]
                · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                  have := r.2.2.1; omega
                · apply totalPot_dk_le
                  have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                  rw [r.2.1]; have := r.2.2.1; omega
              -- Cleanup 6: Right input `C.inputs[g0.in2]` is constant!
              · by_cases hc2 : (C.inputs[g0.in2]'hi2).isConst = true
                · left
                  let b := (C.inputs[g0.in2]'hi2).constBit
                  let r0 := evalOp g0.op false b
                  let r1 := evalOp g0.op true b
                  let wv0 : WireVal := if r0 == r1 then .const r0 else .wire g0.in1 r0
                  have hwv0 : ValidWireVal k wv0 := by dsimp [wv0]; split <;> first | trivial | exact hi1
                  have heq0 : ∀ x, evalWireVal (initAffWires C.inputs x) wv0 =
                      evalOp g0.op (initAffWires C.inputs x g0.in1) (initAffWires C.inputs x g0.in2) := by
                    intro x
                    have h2 : initAffWires C.inputs x g0.in2 = b := by
                      dsimp [initAffWires, b]
                      rw [List.getElem?_eq_getElem hi2]
                      exact AffFn.eval_of_isConst _ hc2 x
                    rw [h2]
                    dsimp [wv0, r0, r1]
                    by_cases hrr : (evalOp g0.op false b == evalOp g0.op true b) = true
                    · simp only [hrr, ↓reduceIte, evalWireVal]
                      have hE : evalOp g0.op false b = evalOp g0.op true b := eq_of_beq hrr
                      cases initAffWires C.inputs x g0.in1 <;> simp [hE]
                    · simp only [hrr, Bool.false_eq_true, ↓reduceIte, evalWireVal]
                      have hN : evalOp g0.op false b ≠ evalOp g0.op true b := fun h => hrr (beq_iff_eq.mpr h)
                      cases h0 : evalOp g0.op false b <;> cases h1 : evalOp g0.op true b <;>
                        cases initAffWires C.inputs x g0.in1 <;> simp_all
                  let r := elimFirstGate C g0 rest hg wv0 hwv0 heq0
                  refine ⟨r.1, ?_, ?_, ?_⟩
                  · have heq : r.1.eval = C.eval := funext r.2.2.2; rwa [heq]
                  · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                    have := r.2.2.1; omega
                  · apply totalPot_dk_le
                    have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                    rw [r.2.1]; have := r.2.2.1; omega
                -- Both inputs of `g0` are non-constant! Hence `g0` cannot be the circuit output!
                · have hnc1 : (C.inputs[g0.in1]'hi1).isConst = false := by
                    cases h : (C.inputs[g0.in1]'hi1).isConst <;> simp_all
                  have hnc2 : (C.inputs[g0.in2]'hi2).isConst = false := by
                    cases h : (C.inputs[g0.in2]'hi2).isConst <;> simp_all
                  have houtNeK : ∀ neg, C.out ≠ .wire k neg :=
                    disperser_out_not_topAnd hgt C g0 rest hg hvalid hi1 hnc1 hand
                  -- Cleanup 7: Dead gate `countReads k rest = 0`
                  by_cases hcr0 : countReads k rest = 0
                  · left
                    rcases dropDeadFirstGate C g0 rest hg hcr0 houtNeK with ⟨C', hIn, hSz, hEv⟩
                    refine ⟨C', ?_, ?_, ?_⟩
                    · have heq : C'.eval = C.eval := funext hEv; rwa [heq]
                    · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                      rw [hSz, hCsz]; omega
                    · apply totalPot_dk_le
                      have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                      rw [hIn, hSz, hCsz]; omega
                  -- Cleanup 8: Triangle collapse when `countReads k rest = 1` and child reads `g0.in1` or `g0.in2`!
                  · by_cases htri : countReads k rest = 1 ∧
                        (hasBothReads g0.in1 k rest = true ∨ hasBothReads g0.in2 k rest = true)
                    · left
                      rcases collapseTriangleFirstGate C g0 rest hg heq12 htri.1 houtNeK htri.2 with
                        ⟨C', hIn, hSz, hEv⟩
                      refine ⟨C', ?_, ?_, ?_⟩
                      · have heq : C'.eval = C.eval := funext hEv; rwa [heq]
                      · have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                        rw [hSz, hCsz]; omega
                      · apply totalPot_dk_le
                        have hCsz : C.size = rest.length + 1 := by unfold AffB2Circuit.size; rw [hg]; simp
                        rw [hIn, hSz, hCsz]; omega
                    -- Now we take an EXHAUSTIVE GATE-ELIMINATION BRANCH reducing `n = m + 1` to `m`!
                    · right
                      cases n with
                      | zero => omega
                      | succ m =>
                        have hcrPos : 1 ≤ countReads k rest := by omega
                        rcases (C.inputs[g0.in1]'hi1).findPivot_of_not_isConst hnc1 with ⟨p1, _, hp1⟩
                        rcases (C.inputs[g0.in2]'hi2).findPivot_of_not_isConst hnc2 with ⟨p2, _, hp2⟩
                        -- Helper: `g0` killed by left input `g0.in1 := killConstL`
                        have hkillL : ∀ b, evalOp g0.op (if g0.in1 == g0.in1 then g0.op.killConstL else b)
                            (if g0.in2 == g0.in1 then g0.op.killConstL else b) = g0.op.killOutL := by
                          intro b
                          have bne : (g0.in2 == g0.in1) = false := beq_false_of_ne (Ne.symm heq12)
                          simp only [beq_self_eq_true, bne, Bool.false_eq_true, ↓reduceIte]
                          exact andType_killL g0.op hand b
                        -- Helper: `g0` killed by right input `g0.in2 := killConstR`
                        have hkillR : ∀ b, evalOp g0.op (if g0.in1 == g0.in2 then g0.op.killConstR else b)
                            (if g0.in2 == g0.in2 then g0.op.killConstR else b) = g0.op.killOutR := by
                          intro b
                          have bne : (g0.in1 == g0.in2) = false := beq_false_of_ne heq12
                          simp only [beq_self_eq_true, bne, Bool.false_eq_true, ↓reduceIte]
                          exact andType_killR g0.op hand b
                        -- Branch 0: `countReads g0.in1 rest ≥ 2` (`fanout(g0.in1) ≥ 3`)
                        by_cases hr1Ge2 : 2 ≤ countReads g0.in1 rest
                        · let r := substDropOne C g0 rest hg g0.in1 hi1 p1 hp1 g0.op.killConstL
                          refine ⟨0, by decide, ?_⟩
                          change ∃ s' : AffB2Circuit m, IsDisperser .affine m s0 s'.eval ∧
                            s'.size + 3 ≤ C.size ∧
                            ∀ j, j < 1 → (#[s'.inputs.length].getD j 0 : Int) ≤ (#[C.inputs.length].getD j 0 : Int) + (#[(-1 : Int)].getD j 0)
                          refine ⟨r.1, ?_, ?_, ?_⟩
                          · have heq : r.1.eval = fun x => C.eval (((C.inputs[g0.in1]'hi1).killStep p1 g0.op.killConstL).embed x) :=
                              funext r.2.2.1
                            rw [heq]
                            exact hvalid.restrict _ (AffFn.killStep_kind_affine _ _ _)
                          · have hdrop := r.2.2.2 g0.op.killOutL hkillL (Or.inl rfl)
                            have hge := countReads2_ge_left g0.in1 k rest
                            dsimp only [k] at hge
                            omega
                          · intro j hj
                            have hj0 : j = 0 := by omega
                            subst hj0
                            rw [getD_singleton, getD_singleton, getD_singleton]
                            have hlen := r.2.1
                            omega
                        -- Branch 1a: `countReads g0.in1 rest = 1` (`fanout(g0.in1) = 2` + AND double-kill)
                        · by_cases hr1Eq1 : countReads g0.in1 rest = 1
                          · let r := substDropOne C g0 rest hg g0.in1 hi1 p1 hp1 g0.op.killConstL
                            have hcr2 : 2 ≤ countReads2 g0.in1 k rest := by
                              by_cases hcrK2 : 2 ≤ countReads k rest
                              · have := countReads2_ge_right g0.in1 k rest; omega
                              · have hcrK1 : countReads k rest = 1 := by omega
                                have hnb1 : hasBothReads g0.in1 k rest = false := by
                                  cases h : hasBothReads g0.in1 k rest with
                                  | false => rfl
                                  | true => exact absurd ⟨hcrK1, Or.inl h⟩ htri
                                rw [countReads2_eq_add_of_no_both g0.in1 k rest hnb1]
                                omega
                            refine ⟨1, by decide, ?_⟩
                            change ∃ s' : AffB2Circuit m, IsDisperser .affine m s0 s'.eval ∧
                              s'.size + 3 ≤ C.size ∧
                              ∀ j, j < 1 → (#[s'.inputs.length].getD j 0 : Int) ≤ (#[C.inputs.length].getD j 0 : Int) + (#[(-1 : Int)].getD j 0)
                            refine ⟨r.1, ?_, ?_, ?_⟩
                            · have heq : r.1.eval = fun x => C.eval (((C.inputs[g0.in1]'hi1).killStep p1 g0.op.killConstL).embed x) :=
                                funext r.2.2.1
                              rw [heq]
                              exact hvalid.restrict _ (AffFn.killStep_kind_affine _ _ _)
                            · have hdrop := r.2.2.2 g0.op.killOutL hkillL (Or.inl rfl)
                              dsimp only [k] at hcr2
                              omega
                            · intro j hj
                              have hj0 : j = 0 := by omega
                              subst hj0
                              rw [getD_singleton, getD_singleton, getD_singleton]
                              have hlen := r.2.1
                              omega
                          -- Branch 1b: `countReads g0.in1 rest = 0` and `countReads g0.in2 rest ≥ 1`
                          · by_cases hr2Pos : 1 ≤ countReads g0.in2 rest
                            · let r := substDropOne C g0 rest hg g0.in2 hi2 p2 hp2 g0.op.killConstR
                              have hcr2 : 2 ≤ countReads2 g0.in2 k rest := by
                                by_cases hcrK2 : 2 ≤ countReads k rest
                                · have := countReads2_ge_right g0.in2 k rest; omega
                                · have hcrK1 : countReads k rest = 1 := by omega
                                  have hnb2 : hasBothReads g0.in2 k rest = false := by
                                    cases h : hasBothReads g0.in2 k rest with
                                    | false => rfl
                                    | true => exact absurd ⟨hcrK1, Or.inr h⟩ htri
                                  rw [countReads2_eq_add_of_no_both g0.in2 k rest hnb2]
                                  omega
                              refine ⟨1, by decide, ?_⟩
                              change ∃ s' : AffB2Circuit m, IsDisperser .affine m s0 s'.eval ∧
                                s'.size + 3 ≤ C.size ∧
                                ∀ j, j < 1 → (#[s'.inputs.length].getD j 0 : Int) ≤ (#[C.inputs.length].getD j 0 : Int) + (#[(-1 : Int)].getD j 0)
                              refine ⟨r.1, ?_, ?_, ?_⟩
                              · have heq : r.1.eval = fun x => C.eval (((C.inputs[g0.in2]'hi2).killStep p2 g0.op.killConstR).embed x) :=
                                  funext r.2.2.1
                                rw [heq]
                                exact hvalid.restrict _ (AffFn.killStep_kind_affine _ _ _)
                              · have hdrop := r.2.2.2 g0.op.killOutR hkillR (Or.inr rfl)
                                dsimp only [k] at hcr2
                                omega
                              · intro j hj
                                have hj0 : j = 0 := by omega
                                subst hj0
                                rw [getD_singleton, getD_singleton, getD_singleton]
                                have hlen := r.2.1
                                omega
                            -- Branch 2: BOTH `countReads g0.in1 rest = 0` AND `countReads g0.in2 rest = 0`
                            -- (Fanout-1 bottleneck: drops BOTH inputs AND kills `g0` + child `k0` -> ΔG ≥ 2, Δk = -2!)
                            · have hr1Zero : countReads g0.in1 rest = 0 := by omega
                              have hr2Zero : countReads g0.in2 rest = 0 := by omega
                              have houtNe1 := disperser_out_not_input hgt C hvalid g0.in1 hi1
                              have houtNe2 := disperser_out_not_input hgt C hvalid g0.in2 hi2
                              let r := substDropTwo C g0 rest hg heq12 hi1 hi2 hr1Zero hr2Zero
                                houtNe1 houtNe2 p1 hp1 hand
                              refine ⟨2, by decide, ?_⟩
                              change ∃ s' : AffB2Circuit m, IsDisperser .affine m s0 s'.eval ∧
                                s'.size + 2 ≤ C.size ∧
                                ∀ j, j < 1 → (#[s'.inputs.length].getD j 0 : Int) ≤ (#[C.inputs.length].getD j 0 : Int) + (#[(-2 : Int)].getD j 0)
                              refine ⟨r.1, ?_, ?_, ?_⟩
                              · have heq : r.1.eval = fun x => C.eval (((C.inputs[g0.in1]'hi1).killStep p1 g0.op.killConstL).embed x) :=
                                  funext r.2.2.2
                                rw [heq]
                                exact hvalid.restrict _ (AffFn.killStep_kind_affine _ _ _)
                              · have hdrop := r.2.2.1
                                dsimp only [k] at hcrPos
                                omega
                              · intro j hj
                                have hj0 : j = 0 := by omega
                                subst hj0
                                rw [getD_singleton, getD_singleton, getD_singleton]
                                have hlen := r.2.1
                                omega

/-- **Headline Mechanized Theorem (`blum_fghk_3n_lower_bound`):**
    Every full-`B₂` (`XOR`/`XNOR`-inclusive, all 16 binary Boolean operators) straight-line circuit
    computing an `(n, s0)`-affine disperser `f` has at least `3 * n - 4 * s0` gates!
    Proved end-to-end via `AffB2Circuit` + `dkStepSystem` + `checkB2Potential_sound_natBound`
    on the `rfl`-verified certificate `demenkov_kulikov_4n_cert`. -/
theorem blum_fghk_3n_lower_bound {n s0 : Nat} {f : (Fin n → Bool) → Bool}
    (hf : IsDisperser .affine n s0 f) :
    B2LB n f (3 * n - 4 * s0) := by
  intro C hC
  let Caff := ofB2Circuit C
  have hvalid : IsDisperser .affine n s0 Caff.eval := by
    have heq : Caff.eval = f := by
      funext x
      rw [eval_ofB2Circuit]
      exact congrFun hC x
    rwa [heq]
  have hlen : Caff.inputs.length = n := by simp [Caff, ofB2Circuit]
  have hinitLe : (initPot demenkov_kulikov_4n_cert.weights #[Caff.inputs.length]).Le (RatQ.ofNat n) := by
    rw [hlen]
    exact RatQ.Le_of_Eqv (initPot_dk_eqv n)
  have hbound := checkB2Potential_sound_natBound demenkov_kulikov_4n_verified
    (dkStepSystem s0) n Caff hvalid n hinitLe
  have hsz : Caff.size = C.size := rfl
  dsimp [dkStepSystem, demenkov_kulikov_4n_cert] at hbound
  rw [hsz] at hbound
  omega

/-- Direct corollary: standard `B2Circuit` XOR-gate affine substitution `x_v := x_u ⊕ c` eliminates
    every gate on `{v, u}` while preserving exact evaluation on the affine hyperplane. -/
theorem top_xor_affine_subst_eliminates {n : Nat} (C : B2Circuit (n + 1))
    (v : Fin (n + 1)) (j : Fin n) (c : Bool) :
    let uOld : Nat := if j.val < v.val then j.val else j.val + 1
    (∀ x, evalB2 (applySubstCircuit C ⟨v, PolyF2.affine1 j c⟩) x =
          evalB2 C ((SubstStep.mk v (PolyF2.affine1 j c)).embed x)) ∧
    (applySubstCircuit C ⟨v, PolyF2.affine1 j c⟩).size + countPairReads v.val uOld C.gates ≤ C.size :=
  ⟨applySubstCircuit_eval C ⟨v, PolyF2.affine1 j c⟩,
   applySubstCircuit_affine1_elim C v j c⟩

/-- Direct corollary: standard `B2Circuit` constant restriction `x_v := c` eliminates
    every gate directly reading `v` while preserving exact evaluation on the restricted cube. -/
theorem top_const_subst_eliminates {n : Nat} (C : B2Circuit (n + 1))
    (v : Fin (n + 1)) (c : Bool) :
    (∀ x, evalB2 (applySubstCircuit C ⟨v, PolyF2.const c⟩) x =
          evalB2 C ((SubstStep.mk v (PolyF2.const c)).embed x)) ∧
    (applySubstCircuit C ⟨v, PolyF2.const c⟩).size + countReads v.val C.gates ≤ C.size :=
  ⟨applySubstCircuit_eval C ⟨v, PolyF2.const c⟩,
   applySubstCircuit_const_elim C v c⟩

end Baseline3n

