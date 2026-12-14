import FcKernel.CertHelpers

namespace FcKernel
open Classical

/-!
# Soundness of Extended First-Gate Rules A (`km=10`), B (`km=11,12`), C (`km=13,14`)
# and Core Structural Primitives for `B(COVER(Q_3)) = 19`

Pure Lean 4.36.0 trusted kernel (zero `sorry`, zero `native_decide`, zero extra axioms):
- `moveToFront`: isomorphic re-indexing moving any topologically first gate `g` to index `0`.
- `deadUnder_plus_extra_lb`: two-pass inlining extending `deadUnder_lb` with dead-code gates.
- `min_three_gate_collapse_p1` / `_p2`: 3-to-2 gate collapse via `replaceGate` + `inlineGate`.
- `no_h1_uses_gate0_of_fo_y1` / `_of_h2`: rules out `h_1 ∈ out(g^*)` for `fo(x) = 2` gates.
- **Rule A (`km = 10`)**, **Rule B (`km = 11, 12`)**, **Rule C (`km = 13, 14`)**,
  `FirstGateKillExt` (`km1..km14`), and computable CNF term-mode wrappers!
-/

/-! ### Section 1: Moving Any Topologically First Gate to Index `0` (`moveToFront`) -/

def mtfFwd (g i : Nat) : Nat :=
  if i = g then 0 else if i < g then i + 1 else i

def mtfBwd (g k : Nat) : Nat :=
  if k = 0 then g else if k ≤ g then k - 1 else k

theorem mtfBwd_mtfFwd (g i : Nat) : mtfBwd g (mtfFwd g i) = i := by
  unfold mtfFwd mtfBwd
  by_cases h1 : i = g
  · subst h1; simp
  · by_cases h2 : i < g
    · simp only [h1, h2, ite_false, ite_true]
      have ha : i + 1 ≠ 0 := by omega
      have hb : i + 1 ≤ g := by omega
      simp [hb]
    · simp only [h1, h2, ite_false]
      have ha : i ≠ 0 := by omega
      have hb : ¬ (i ≤ g) := by omega
      simp [ha, hb]

theorem mtfFwd_mtfBwd (g k : Nat) : mtfFwd g (mtfBwd g k) = k := by
  unfold mtfFwd mtfBwd
  by_cases h1 : k = 0
  · subst h1; simp
  · by_cases h2 : k ≤ g
    · simp only [h1, h2, ite_false, ite_true]
      have ha : k - 1 ≠ g := by omega
      have hb : k - 1 < g := by omega
      simp [ha, hb]; omega
    · simp only [h1, h2, ite_false]
      have ha : k ≠ g := by omega
      have hb : ¬ (k < g) := by omega
      simp [ha, hb]

theorem mtfFwd_lt {n g i : Nat} (hg : g < n) (hi : i < n) : mtfFwd g i < n := by
  unfold mtfFwd
  by_cases h1 : i = g
  · simp [h1]; omega
  · by_cases h2 : i < g <;> simp [h1, h2] <;> omega

theorem mtfBwd_lt {n g k : Nat} (hg : g < n) (hk : k < n) : mtfBwd g k < n := by
  unfold mtfBwd
  by_cases h1 : k = 0
  · simp [h1, hg]
  · by_cases h2 : k ≤ g <;> simp [h1, h2] <;> omega

theorem mtfFwd_inj (g : Nat) {i j : Nat} (h : mtfFwd g i = mtfFwd g j) : i = j := by
  have h1 := congrArg (mtfBwd g) h
  rwa [mtfBwd_mtfFwd, mtfBwd_mtfFwd] at h1

theorem mtfFwd_mono_gt {g i j : Nat} (hij : j < i) (hi : i ≠ g) :
    mtfFwd g j < mtfFwd g i := by
  unfold mtfFwd
  by_cases hjg : j = g
  · subst hjg
    have hlt : ¬ (i < j) := by omega
    simp [hi, hlt]; omega
  · by_cases hjlt : j < g
    · by_cases hilt : i < g
      · simp [hjg, hjlt, hi, hilt]; omega
      · simp [hjg, hjlt, hi, hilt]; omega
    · have hilt : ¬ (i < g) := by omega
      simp [hjg, hjlt, hi, hilt]; omega

def mtfWire {α : Type} (g : Nat) : Wire α → Wire α
  | .const b => .const b
  | .var x   => .var x
  | .gate j  => .gate (mtfFwd g j)

def mtfLit {α : Type} (g : Nat) (l : Lit α) : Lit α :=
  ⟨mtfWire g l.wire, l.neg⟩

def mtfGate {α : Type} (g : Nat) (gt : Gate α) : Gate α :=
  ⟨gt.op, mtfLit g gt.lhs, mtfLit g gt.rhs⟩

def moveToFront {α : Type} (C : Circuit α) (g : Nat) : Circuit α where
  size := C.size
  gate := fun k => mtfGate g (C.gate (mtfBwd g k))
  out  := mtfLit g C.out

theorem mtfWire_inj {α : Type} (g : Nat) {w1 w2 : Wire α}
    (h : mtfWire g w1 = mtfWire g w2) : w1 = w2 := by
  cases w1 <;> cases w2 <;> simp [mtfWire] at h
  · rw [h]
  · rw [h]
  · rw [mtfFwd_inj g h]

theorem moveToFront_wf {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {g : Nat} (hg : g < C.size)
    (hfirst : (C.gate g).lhs.wire.lt 0 ∧ (C.gate g).rhs.wire.lt 0) :
    (moveToFront C g).WellFormed := by
  constructor
  · intro k hk
    change (mtfGate g (C.gate (mtfBwd g k))).lt k
    have hwl : ∀ w : Wire α, w.lt (mtfBwd g k) → (mtfBwd g k = g → w.lt 0) → (mtfWire g w).lt k := by
      intro w hw h0
      cases w with
      | const _ => trivial
      | var _ => trivial
      | gate j =>
        by_cases hkg : mtfBwd g k = g
        · exact absurd (h0 hkg) (Nat.not_lt_zero j)
        · change mtfFwd g j < k
          have h1 := mtfFwd_mono_gt hw hkg
          rwa [mtfFwd_mtfBwd] at h1
    have ⟨hl, hr⟩ := hwf.1 (mtfBwd g k) (mtfBwd_lt hg hk)
    exact ⟨hwl _ hl (fun heq => by rw [heq] at hl ⊢; exact hfirst.1),
           hwl _ hr (fun heq => by rw [heq] at hr ⊢; exact hfirst.2)⟩
  · change (mtfWire g C.out.wire).lt C.size
    have ho := hwf.2
    cases hcw : C.out.wire with
    | const _ => trivial
    | var _ => trivial
    | gate j =>
      rw [hcw] at ho
      exact mtfFwd_lt hg ho

theorem moveToFront_evalGate {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {g : Nat} (hg : g < C.size)
    (hfirst : (C.gate g).lhs.wire.lt 0 ∧ (C.gate g).rhs.wire.lt 0)
    (env : α → Bool) (i : Nat) (hi : i < C.size) :
    (moveToFront C g).evalGate env (mtfFwd g i) = C.evalGate env i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have hwf' := moveToFront_wf hwf hg hfirst
    have hfi : mtfFwd g i < (moveToFront C g).size := mtfFwd_lt hg hi
    rw [Circuit.evalGate_eq hwf' env hfi, Circuit.evalGate_eq hwf env hi]
    have hgt : (moveToFront C g).gate (mtfFwd g i) = mtfGate g (C.gate i) := by
      simp [moveToFront, mtfBwd_mtfFwd]
    rw [hgt]
    have hL : ∀ (l : Lit α), l.wire.lt i →
        (moveToFront C g).evalLit env (mtfLit g l) = C.evalLit env l := by
      intro l hlt
      cases hw : l.wire with
      | const _ => simp [Circuit.evalLit, mtfLit, mtfWire, Circuit.evalWire, hw]
      | var _ => simp [Circuit.evalLit, mtfLit, mtfWire, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hlt
        simp only [Circuit.evalLit, mtfLit, mtfWire, Circuit.evalWire, hw]
        rw [ih j hlt (Nat.lt_trans hlt hi)]
    have ⟨hl, hr⟩ := hwf.1 i hi
    simp only [mtfGate, hL _ hl, hL _ hr]

theorem moveToFront_eval {α : Type} {C : Circuit α} (hwf : C.WellFormed)
    {g : Nat} (hg : g < C.size)
    (hfirst : (C.gate g).lhs.wire.lt 0 ∧ (C.gate g).rhs.wire.lt 0) :
    (moveToFront C g).eval = C.eval := by
  funext env
  simp only [Circuit.eval, Circuit.evalLit]
  change xor ((moveToFront C g).evalWire env (mtfWire g C.out.wire)) C.out.neg =
         xor (C.evalWire env C.out.wire) C.out.neg
  have ho := hwf.2
  cases hw : C.out.wire with
  | const _ => rfl
  | var _ => rfl
  | gate j =>
    rw [hw] at ho
    simp only [mtfWire, Circuit.evalWire]
    rw [moveToFront_evalGate hwf hg hfirst env j ho]

theorem moveToFront_isMin {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {g : Nat} (hg : g < C.size)
    (hfirst : (C.gate g).lhs.wire.lt 0 ∧ (C.gate g).rhs.wire.lt 0) :
    IsMinCircuit (moveToFront C g) f :=
  ⟨moveToFront_wf hmin.1 hg hfirst,
   (moveToFront_eval hmin.1 hg hfirst).trans hmin.2.1,
   fun D hDwf hDev => hmin.2.2 D hDwf hDev⟩

theorem mtfGate_slotUses {α : Type} [DecidableEq α] (g : Nat) (gt : Gate α) (w : Wire α) :
    slotUses (mtfGate g gt) (mtfWire g w) = slotUses gt w := by
  unfold slotUses mtfGate mtfLit
  have h1 : (mtfWire g gt.lhs.wire = mtfWire g w) ↔ (gt.lhs.wire = w) :=
    ⟨mtfWire_inj g, fun h => by rw [h]⟩
  have h2 : (mtfWire g gt.rhs.wire = mtfWire g w) ↔ (gt.rhs.wire = w) :=
    ⟨mtfWire_inj g, fun h => by rw [h]⟩
  simp [h1, h2]

theorem sumNat_mtf_perm (F : Nat → Nat) (g : Nat) :
    ∀ n, g < n → sumNat (fun k => F (mtfBwd g k)) n = sumNat F n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hgm
    by_cases hge : g = m
    · subst hge
      have hshift : ∀ t, t ≤ g →
          sumNat (fun k => F (mtfBwd g k)) (t + 1) = F g + sumNat F t := by
        intro t
        induction t with
        | zero => intro _; simp [sumNat, mtfBwd]
        | succ r ihr =>
          intro hrg
          change sumNat (fun k => F (mtfBwd g k)) (r + 1) + F (mtfBwd g (r + 1)) = F g + (sumNat F r + F r)
          rw [ihr (by omega)]
          have hb : mtfBwd g (r + 1) = r := by
            unfold mtfBwd
            have h2 : r + 1 ≤ g := by omega
            simp [h2]
          rw [hb]; omega
      rw [hshift g (Nat.le_refl g)]
      simp only [sumNat]; omega
    · simp only [sumNat]
      have hb : mtfBwd g m = m := by
        unfold mtfBwd
        have h1 : m ≠ 0 := by omega
        have h2 : ¬ (m ≤ g) := by omega
        simp [h1, h2]
      rw [hb, ih (by omega)]

theorem moveToFront_fanout {α : Type} [DecidableEq α] (C : Circuit α) {g : Nat} (hg : g < C.size)
    (w : Wire α) :
    fanout (moveToFront C g) (mtfWire g w) = fanout C w := by
  unfold fanout
  change sumNat (fun k => slotUses (mtfGate g (C.gate (mtfBwd g k))) (mtfWire g w)) C.size =
         sumNat (fun i => slotUses (C.gate i) w) C.size
  have hfun : (fun k => slotUses (mtfGate g (C.gate (mtfBwd g k))) (mtfWire g w)) =
              (fun k => slotUses (C.gate (mtfBwd g k)) w) := by
    funext k; exact mtfGate_slotUses g (C.gate (mtfBwd g k)) w
  rw [hfun]
  exact sumNat_mtf_perm (fun i => slotUses (C.gate i) w) g C.size hg

theorem moveToFront_gate_usesWire_iff {α : Type} (C : Circuit α) (g i : Nat) (w : Wire α) :
    ((moveToFront C g).gate (mtfFwd g i)).usesWire (mtfWire g w) ↔ (C.gate i).usesWire w := by
  change (mtfGate g (C.gate (mtfBwd g (mtfFwd g i)))).usesWire (mtfWire g w) ↔ (C.gate i).usesWire w
  rw [mtfBwd_mtfFwd]
  unfold Gate.usesWire mtfGate mtfLit
  constructor
  · rintro (h | h)
    · exact Or.inl (mtfWire_inj g h)
    · exact Or.inr (mtfWire_inj g h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

/-! ### Section 2: Two-Pass Inlining with Dead-Code Gates (`deadUnder_plus_extra_lb`) -/

theorem shiftUp_lt_size {m n i : Nat} (hm : m < n) (hi : i < n - 1) : shiftUp m i < n := by
  unfold shiftUp; split <;> omega

theorem countTrue_shiftUp_eq (P : Nat → Bool) {m n : Nat} (hm : m < n) :
    countTrue (fun i => P (shiftUp m i)) (n - 1) + (if P m then 1 else 0) = countTrue P n := by
  induction n with
  | zero => omega
  | succ t ih =>
    simp only [Nat.add_sub_cancel]
    by_cases hmt : m = t
    · subst hmt
      have heq : countTrue (fun i => P (shiftUp m i)) m = countTrue P m := by
        have haux : ∀ r, r ≤ m → countTrue (fun i => P (shiftUp m i)) r = countTrue P r := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ q ihq =>
            intro hq; simp only [countTrue, ihq (by omega)]
            have hsu : shiftUp m q = q := by unfold shiftUp; simp [show q < m by omega]
            simp only [hsu]
        exact haux m (Nat.le_refl m)
      simp only [countTrue, heq]
    · have hmlt : m < t := by omega
      cases t with
      | zero => omega
      | succ r =>
        have ih' := ih hmlt
        simp only [Nat.add_sub_cancel] at ih'
        simp only [countTrue] at ih' ⊢
        have hsu : shiftUp m r = r + 1 := by
          unfold shiftUp
          have hnot : ¬ (r < m) := by omega
          simp [hnot]
        simp only [hsu]
        omega

/-- Pass 1: Top-down inlining of `Pconst` (constant gates) and `Pextra` (gates whose consumers
    all lie in `Pconst ∪ Pextra`), preserving a disjoint set `Pfront` of reducible gates! -/
theorem compress_const_extra_pass1 {α : Type} :
    ∀ (k : Nat) (D : Circuit α) (Pconst Pfront Pextra : Nat → Bool),
      D.WellFormed →
      countTrue (fun i => Pconst i || Pextra i) D.size = k →
      (∀ i < D.size, Pconst i = true → Pfront i = false ∧ Pextra i = false) →
      (∀ i < D.size, Pfront i = true → Pextra i = false) →
      (∀ i < D.size, Pconst i = true → ∃ b : Bool, ∀ env, D.evalGate env i = b) →
      (∀ i < D.size, Pfront i = true →
        ∃ r : Lit α, r.wire.lt i ∧ (∀ j, r.wire = .gate j → Pextra j = false) ∧
          ∀ env, D.evalGate env i = D.evalLit env r) →
      (∀ i < D.size, Pextra i = true →
        D.out.wire ≠ .gate i ∧
        ∀ j < D.size, (D.gate j).usesWire (.gate i) → Pconst j = true ∨ Pextra j = true) →
      ∃ (D' : Circuit α) (Pfront' : Nat → Bool),
        D'.WellFormed ∧ D'.eval = D.eval ∧ D'.size + k = D.size ∧
        countTrue Pfront' D'.size = countTrue Pfront D.size ∧
        ∀ i < D'.size, Pfront' i = true →
          ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D'.evalGate env i = D'.evalLit env r := by
  intro k
  induction k with
  | zero =>
    intro D _ Pfront _ hwf _ _ _ _ hfront _
    exact ⟨D, Pfront, hwf, rfl, Nat.add_zero D.size, rfl,
      fun i hi hf => let ⟨r, hlt, _, hev⟩ := hfront i hi hf; ⟨r, hlt, hev⟩⟩
  | succ k ih =>
    intro D Pconst Pfront Pextra hwf hcnt hdis1 hdis2 hconst hfront hextra
    let P : Nat → Bool := fun i => Pconst i || Pextra i
    have hpos : 0 < countTrue P D.size := by change 0 < countTrue (fun i => Pconst i || Pextra i) D.size; omega
    have hex_max : ∀ n, 0 < countTrue P n →
        ∃ m < n, P m = true ∧ ∀ j, m < j → j < n → P j = false := by
      intro n
      induction n with
      | zero => intro h; simp [countTrue] at h
      | succ t iht =>
        intro h
        cases hPt : P t
        · simp [countTrue, hPt] at h
          rcases iht h with ⟨m, hm, hPm, hmax⟩
          refine ⟨m, Nat.lt_trans hm (Nat.lt_succ_self t), hPm, fun j hmj hjt => ?_⟩
          by_cases hje : j = t
          · rw [hje]; exact hPt
          · exact hmax j hmj (by omega)
        · exact ⟨t, Nat.lt_succ_self t, hPt, fun j htj hjt => by omega⟩
    rcases hex_max D.size hpos with ⟨m, hm_lt, hPm, hm_max⟩
    have hPm_not_front : Pfront m = false := by
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        cases hf : Pfront m
        · rfl
        · exact absurd he (by rw [hdis2 m hm_lt hf]; decide)
      · exact (hdis1 m hm_lt hc).1
    have hstep : ∃ b : Bool,
        (Pconst m = true → ∀ env, D.evalGate env m = b) ∧
        (Pextra m = true → b = false ∧ D.out.wire ≠ .gate m ∧ ∀ j < D.size, ¬ (D.gate j).usesWire (.gate m)) := by
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        rcases hextra m hm_lt he with ⟨hno_o, hcons⟩
        refine ⟨false, fun h => by simp at h, fun _ => ⟨rfl, hno_o, fun j hj huse => ?_⟩⟩
        have hmj : m < j := by
          have ⟨hl, hr⟩ := hwf.1 j hj
          rcases huse with h | h
          · rw [h] at hl; exact hl
          · rw [h] at hr; exact hr
        have hPj := hm_max j hmj hj
        rcases hcons j hj huse with h1 | h2
        · simp [P, h1] at hPj
        · simp [P, h2] at hPj
      · have he : Pextra m = false := (hdis1 m hm_lt hc).2
        rcases hconst m hm_lt hc with ⟨b, hb⟩
        exact ⟨b, fun _ => hb, fun h => by simp [he] at h⟩
    rcases hstep with ⟨b, hcm_ev, hem_un⟩
    let D1 := inlineGate D m (Lit.const b)
    have hD1wf : D1.WellFormed := inlineGate_wf hwf hm_lt trivial
    have hD1ev : D1.eval = D.eval := by
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        rcases hem_un he with ⟨rfl, hno_o, hno_g⟩
        exact inlineGate_eval_unused hwf hm_lt hno_g hno_o
      · exact inlineGate_eval hwf hm_lt trivial (fun env => by rw [hcm_ev hc env, Circuit.evalLit_const])
    have hD1sz : D1.size = D.size - 1 := rfl
    have hD1_evalGate : ∀ env i (hi : i < D1.size),
        D1.evalGate env i = D.evalGate env (shiftUp m i) := by
      intro env i hi
      cases hc : Pconst m
      · have he : Pextra m = true := by simp [P, hc] at hPm; exact hPm
        rcases hem_un he with ⟨rfl, _, hno_g⟩
        exact inlineGate_evalGate_unused hwf hm_lt hno_g env i hi
      · exact inlineGate_evalGate hwf hm_lt (r := Lit.const b) trivial env
          (by rw [hcm_ev hc env, Circuit.evalLit_const]) i hi
    let Pconst' : Nat → Bool := fun i => Pconst (shiftUp m i)
    let Pfront' : Nat → Bool := fun i => Pfront (shiftUp m i)
    let Pextra' : Nat → Bool := fun i => Pextra (shiftUp m i)
    have hcnt' : countTrue (fun i => Pconst' i || Pextra' i) D1.size = k := by
      have hsum := countTrue_shiftUp_eq P hm_lt
      rw [hPm] at hsum
      have heq : (fun i => Pconst' i || Pextra' i) = fun i => P (shiftUp m i) := rfl
      rw [hD1sz, heq]
      change countTrue P D.size = k + 1 at hcnt
      simp only [ite_true] at hsum
      omega
    have hfcnt' : countTrue Pfront' D1.size = countTrue Pfront D.size := by
      have hsum := countTrue_shiftUp_eq Pfront hm_lt
      rw [hPm_not_front] at hsum
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hsum
      exact hsum
    have hdis1' : ∀ i < D1.size, Pconst' i = true → Pfront' i = false ∧ Pextra' i = false :=
      fun i hi hc => hdis1 (shiftUp m i) (shiftUp_lt_size hm_lt hi) hc
    have hdis2' : ∀ i < D1.size, Pfront' i = true → Pextra' i = false :=
      fun i hi hf => hdis2 (shiftUp m i) (shiftUp_lt_size hm_lt hi) hf
    have hconst' : ∀ i < D1.size, Pconst' i = true → ∃ c : Bool, ∀ env, D1.evalGate env i = c := by
      intro i hi hc
      rcases hconst (shiftUp m i) (shiftUp_lt_size hm_lt hi) hc with ⟨c, hce⟩
      exact ⟨c, fun env => by rw [hD1_evalGate env i hi, hce env]⟩
    have hinline_ne : ∀ (l : Lit α) (i : Nat), (inlineLit m (Lit.const b) l).wire = .gate i →
        l.wire = .gate (shiftUp m i) := by
      intro l i hl
      cases hw : l.wire with
      | const _ => simp [inlineLit, hw] at hl
      | var _ => simp [inlineLit, hw] at hl
      | gate u =>
        by_cases hum : u = m
        · simp [inlineLit, hw, hum, Lit.flip, Lit.const] at hl
        · simp [inlineLit, hw, hum] at hl
          rw [← hl, shiftUp_shiftDown hum]
    have hfront' : ∀ i < D1.size, Pfront' i = true →
        ∃ r : Lit α, r.wire.lt i ∧ (∀ j, r.wire = .gate j → Pextra' j = false) ∧
          ∀ env, D1.evalGate env i = D1.evalLit env r := by
      intro i hi hf
      rcases hfront (shiftUp m i) (shiftUp_lt_size hm_lt hi) hf with ⟨r0, hr0_lt, hr0_ne, hr0_ev⟩
      refine ⟨inlineLit m (Lit.const b) r0, inlineLit_lt (r := Lit.const b) trivial hr0_lt, ?_, fun env => ?_⟩
      · intro j hj
        exact hr0_ne (shiftUp m j) (hinline_ne r0 j hj)
      · rw [hD1_evalGate env i hi, hr0_ev env]
        cases hw : r0.wire with
        | const _ => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
        | var _ => simp [inlineLit, Circuit.evalLit, Circuit.evalWire, hw]
        | gate j =>
          rw [hw] at hr0_lt
          by_cases hjm : j = m
          · rcases hjm with rfl
            simp only [inlineLit, hw, ite_true, Lit.flip, Circuit.evalLit, Circuit.evalWire]
            cases hc : Pconst j
            · have he : Pextra j = true := by simp [P, hc] at hPm; exact hPm
              exact absurd he (by rw [hr0_ne j hw]; decide)
            · rw [hcm_ev hc env]; simp [Lit.const]
          · simp only [inlineLit, hw, hjm, ite_false, Circuit.evalLit, Circuit.evalWire]
            have hlt' : shiftDown m j < i := shiftDown_lt_of_lt_shiftUp hjm hr0_lt
            rw [hD1_evalGate env (shiftDown m j) (Nat.lt_trans hlt' hi), shiftUp_shiftDown hjm]
    have hextra' : ∀ i < D1.size, Pextra' i = true →
        D1.out.wire ≠ .gate i ∧
        ∀ j < D1.size, (D1.gate j).usesWire (.gate i) → Pconst' j = true ∨ Pextra' j = true := by
      intro i hi he
      rcases hextra (shiftUp m i) (shiftUp_lt_size hm_lt hi) he with ⟨hno_o, hcons⟩
      constructor
      · intro ho
        exact hno_o (hinline_ne D.out i ho)
      · intro j hj huse
        rcases huse with hl | hr
        · exact hcons (shiftUp m j) (shiftUp_lt_size hm_lt hj) (Or.inl (hinline_ne _ i hl))
        · exact hcons (shiftUp m j) (shiftUp_lt_size hm_lt hj) (Or.inr (hinline_ne _ i hr))
    rcases ih D1 Pconst' Pfront' Pextra' hD1wf hcnt' hdis1' hdis2' hconst' hfront' hextra'
      with ⟨D', Pf', hD'wf, hD'ev, hD'sz, hD'fcnt, hD'fr⟩
    exact ⟨D', Pf', hD'wf, hD'ev.trans hD1ev, by omega, by omega, hD'fr⟩

/-- **Dead-Under + Extra Dead-Code Lower Bound:**
    Extends `deadUnder_lb` with any set `extra` of non-dead gates that do not feed `C.out`
    and whose every consumer lies in `constUnder C σ ∪ extra`! -/
theorem deadUnder_plus_extra_lb {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hwf : C.WellFormed) (hev : C.eval = f) (σ : α → Option Bool) {k : Nat}
    (hlb : FcLB (restrictPartial f σ) k)
    (extra : Nat → Bool)
    (hdis : ∀ i < C.size, extra i = true → deadUnder C σ i = false)
    (hextra : ∀ i < C.size, extra i = true →
      C.out.wire ≠ .gate i ∧
      ∀ j < C.size, (C.gate j).usesWire (.gate i) → constUnder C σ j = true ∨ extra j = true) :
    k + countTrue (deadUnder C σ) C.size + countTrue extra C.size ≤ C.size := by
  let D := C.substPartial σ
  have hDwf : D.WellFormed := C.substPartial_wf hwf σ
  have hDev : D.eval = restrictPartial f σ := by rw [C.substPartial_eval hwf σ, hev]
  have hdis1 : ∀ i < D.size, constUnder C σ i = true → frontierUnder C σ i = false ∧ extra i = false := by
    intro i hi hc
    refine ⟨by simp [frontierUnder, hc], ?_⟩
    cases he : extra i
    · rfl
    · have hd := hdis i hi he; simp [deadUnder, hc] at hd
  have hdis2 : ∀ i < D.size, frontierUnder C σ i = true → extra i = false := by
    intro i hi hf
    cases he : extra i
    · rfl
    · have hd := hdis i hi he; simp [deadUnder, hf] at hd
  have hconst : ∀ i < D.size, constUnder C σ i = true → ∃ b : Bool, ∀ env, D.evalGate env i = b := by
    intro i hi hc
    rw [constUnder_iff] at hc
    rcases hc with ⟨b, hb⟩
    exact ⟨b, fun env => by rw [C.substPartial_evalGate hwf σ env i hi, hb env]⟩
  have hfront : ∀ i < D.size, frontierUnder C σ i = true →
      ∃ r : Lit α, r.wire.lt i ∧ (∀ j, r.wire = .gate j → extra j = false) ∧
        ∀ env, D.evalGate env i = D.evalLit env r := by
    intro i hi hf
    have ⟨hl_lt, hr_lt⟩ := hDwf.1 i hi
    have hnotc : constUnder C σ i = false := by
      simp only [frontierUnder, Bool.and_eq_true, Bool.not_eq_true'] at hf; exact hf.1
    have hlr : wireConstUnder C σ (C.gate i).lhs.wire = true ∨
               wireConstUnder C σ (C.gate i).rhs.wire = true := by
      simp only [frontierUnder, Bool.and_eq_true, Bool.or_eq_true] at hf; exact hf.2
    have hno_extra_in : ∀ (w : Wire α), (C.gate i).usesWire w → ∀ j, w = .gate j → extra j = false := by
      intro w huse j hw
      cases he : extra j
      · rfl
      · exfalso
        have hj_lt : j < C.size := by
          have ⟨hlC, hrC⟩ := hwf.1 i hi
          rcases huse with h | h
          · rw [hw] at h; rw [h] at hlC; exact Nat.lt_trans hlC hi
          · rw [hw] at h; rw [h] at hrC; exact Nat.lt_trans hrC hi
        have hcons := (hextra j hj_lt he).2 i hi (hw ▸ huse)
        rcases hcons with hc | hei
        · rw [hc] at hnotc; cases hnotc
        · rw [hdis2 i hi hf] at hei; cases hei
    have hDwire_eq : ∀ (w : Wire α) (j : Nat), w.substPartial σ = .gate j → w = .gate j := by
      intro w j hw
      cases w with
      | const _ => simp [Wire.substPartial] at hw
      | var x => simp only [Wire.substPartial] at hw; cases hσ : σ x <;> simp [hσ] at hw
      | gate u => exact hw
    rcases hlr with hwl | hwr
    · rcases wireConstUnder_iff_eval_const σ _ hwl with ⟨bl, hbl⟩
      cases hctrl : (xor bl (C.gate i).lhs.neg == (C.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).rhs, hr_lt, ?_, fun env => ?_⟩
        · intro j hj
          exact hno_extra_in _ (Or.inr rfl) j (hDwire_eq _ j hj)
        · rw [Circuit.evalGate_eq hDwf env hi]
          have hlD : D.evalLit env (D.gate i).lhs = xor bl (C.gate i).lhs.neg := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial]
            rw [← hbl env]
            have ⟨hlC, _⟩ := hwf.1 i hi
            cases hw : (C.gate i).lhs.wire with
            | const _ => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hlC
              simp only [Wire.substPartial, Circuit.evalWire]
              exact congrArg (fun b => xor b (C.gate i).lhs.neg)
                (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hlC hi))
          rw [hlD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]
          cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;>
            simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, (fun _ h => by cases h), fun env => ?_⟩
        rw [C.substPartial_evalGate hwf σ env i hi, Circuit.evalGate_eq hwf _ hi, Circuit.evalLit_const]
        simp only [Circuit.evalLit, hbl env]
        cases hop : (C.gate i).op <;> cases bl <;> cases hln : (C.gate i).lhs.neg <;>
          simp_all [GateOp.ctrlVal, GateOp.eval]
    · rcases wireConstUnder_iff_eval_const σ _ hwr with ⟨br, hbr⟩
      cases hctrl : (xor br (C.gate i).rhs.neg == (C.gate i).op.ctrlVal)
      · refine ⟨(D.gate i).lhs, hl_lt, ?_, fun env => ?_⟩
        · intro j hj
          exact hno_extra_in _ (Or.inl rfl) j (hDwire_eq _ j hj)
        · rw [Circuit.evalGate_eq hDwf env hi]
          have hrD : D.evalLit env (D.gate i).rhs = xor br (C.gate i).rhs.neg := by
            simp only [Circuit.evalLit, D, Circuit.substPartial, Gate.substPartial, Lit.substPartial]
            rw [← hbr env]
            have ⟨_, hrC⟩ := hwf.1 i hi
            cases hw : (C.gate i).rhs.wire with
            | const _ => rfl
            | var x => simp only [Wire.substPartial, Circuit.evalWire, applyPartial]; cases σ x <;> rfl
            | gate j =>
              rw [hw] at hrC
              simp only [Wire.substPartial, Circuit.evalWire]
              exact congrArg (fun b => xor b (C.gate i).rhs.neg)
                (C.substPartial_evalGate hwf σ env j (Nat.lt_trans hrC hi))
          rw [hrD]
          have hDop : (D.gate i).op = (C.gate i).op := rfl
          rw [hDop]
          cases hop : (C.gate i).op <;> cases br <;> cases hrn : (C.gate i).rhs.neg <;>
            simp_all [GateOp.ctrlVal, GateOp.eval]
      · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, (fun _ h => by cases h), fun env => ?_⟩
        rw [C.substPartial_evalGate hwf σ env i hi, Circuit.evalGate_eq hwf _ hi, Circuit.evalLit_const]
        simp only [Circuit.evalLit, hbr env]
        cases hop : (C.gate i).op <;> cases br <;> cases hrn : (C.gate i).rhs.neg <;>
          simp_all [GateOp.ctrlVal, GateOp.eval]
  have hextraD : ∀ i < D.size, extra i = true →
      D.out.wire ≠ .gate i ∧
      ∀ j < D.size, (D.gate j).usesWire (.gate i) → constUnder C σ j = true ∨ extra j = true := by
    intro i hi he
    rcases hextra i hi he with ⟨hno_o, hcons⟩
    have hDw : ∀ (w : Wire α), w.substPartial σ = .gate i → w = .gate i := by
      intro w hw; cases w with
      | const _ => simp [Wire.substPartial] at hw
      | var x => simp only [Wire.substPartial] at hw; cases hσ : σ x <;> simp [hσ] at hw
      | gate u => exact hw
    constructor
    · intro ho; exact hno_o (hDw _ ho)
    · intro j hj huse
      rcases huse with hl | hr
      · exact hcons j hj (Or.inl (hDw _ hl))
      · exact hcons j hj (Or.inr (hDw _ hr))
  rcases compress_const_extra_pass1 (countTrue (fun i => constUnder C σ i || extra i) D.size)
      D (constUnder C σ) (frontierUnder C σ) extra hDwf rfl hdis1 hdis2 hconst hfront hextraD
    with ⟨D1, Pf1, hD1wf, hD1ev, hD1sz, hD1fcnt, hD1fr⟩
  rcases compress_of_reducible (countTrue Pf1 D1.size) D1 Pf1 hD1wf rfl hD1fr
    with ⟨D2, hD2wf, hD2ev, hD2sz⟩
  have hge := hlb D2 hD2wf (by rw [hD2ev, hD1ev, hDev])
  have hpart :
      countTrue (fun i => constUnder C σ i || extra i) C.size + countTrue (frontierUnder C σ) C.size =
      countTrue (deadUnder C σ) C.size + countTrue extra C.size := by
    rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_eq_countTrue,
        ← sumNat_add, ← sumNat_add]
    have haux : ∀ n, n ≤ C.size →
        sumNat (fun i => (if constUnder C σ i || extra i then 1 else 0) +
                         (if frontierUnder C σ i then 1 else 0)) n =
        sumNat (fun i => (if deadUnder C σ i then 1 else 0) +
                         (if extra i then 1 else 0)) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumNat]; rw [ih (by omega)]; congr 1
        have hmD : m < D.size := by change m < C.size; omega
        cases hc : constUnder C σ m
        · cases hf : frontierUnder C σ m
          · simp [deadUnder, hc, hf]
          · have he : extra m = false := hdis2 m hmD hf
            simp [deadUnder, hc, hf, he]
        · have ⟨hf, he⟩ := hdis1 m hmD hc
          simp [deadUnder, hc, hf, he]
    exact haux C.size (Nat.le_refl _)
  have hDsz : D.size = C.size := rfl
  have hle1 : countTrue Pf1 D1.size ≤ D1.size := by
    have haux : ∀ (P : Nat → Bool) n, countTrue P n ≤ n := by
      intro P n; induction n with
      | zero => simp [countTrue]
      | succ m ih => simp only [countTrue]; split <;> omega
    exact haux Pf1 D1.size
  rw [hDsz] at hD1sz hD1fcnt
  have hge' : k ≤ D2.size := hge
  omega

/-! ### Section 3: 3-to-2 Gate Collapse & Ruling Out `h_1 ∈ out(0)` -/

/-- General 3-to-2 collapse helper: if `0 < g2 < g3 < C.size`, `C.out ∉ {0, g2}`, `g2` only feeds `g3`,
    `0` only feeds `g2` or `g3`, and `C.evalGate env g3` equals a 2-gate composition
    `g_outer(x, g_inner(y, w))` (or simpler 1-gate / reducible form) with `w.lt g2`,
    then `C` is NOT minimum! -/
theorem min_three_gate_collapse_gen {α : Type} {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {g2 g3 : Nat} (hg20 : 0 < g2) (hg23 : g2 < g3) (hg3 : g3 < C.size)
    (hno_out0 : C.out.wire ≠ .gate 0) (hno_out2 : C.out.wire ≠ .gate g2)
    (honly0 : ∀ k < C.size, k ≠ g2 → k ≠ g3 → ¬ (C.gate k).usesWire (.gate 0))
    (honly2 : ∀ k < C.size, k ≠ g3 → ¬ (C.gate k).usesWire (.gate g2))
    {x y : α} {w : Wire α} (hw_lt : w.lt g2) (hw_ne0 : w ≠ .gate 0)
    (h_fn : ∃ (h : Bool → Bool → Bool → Bool) (a c : Bool),
      (∀ vy vw, h a vy vw = c) ∧
      ((∃ c' : Bool, ∀ vy vw, h (!a) vy vw = c') ∨
       (∃ ny : Bool, ∀ vy vw, h (!a) vy vw = xor vy ny) ∨
       (∃ nw : Bool, ∀ vy vw, h (!a) vy vw = xor vw nw) ∨
       (∃ (op1 : GateOp) (ny nw : Bool), ∀ vy vw, h (!a) vy vw = op1.eval (xor vy ny) (xor vw nw))) ∧
      ∀ env, C.evalGate env g3 = h (env x) (env y) (C.evalWire env w)) :
    False := by
  have hg2 : g2 < C.size := Nat.lt_trans hg23 hg3
  have hpos : 0 < C.size := Nat.lt_trans hg20 hg2
  rcases h_fn with ⟨h, a, c, hconst_a, h_other, hev3⟩
  have h_one_var : ∀ (u : Wire α), u.lt g2 → u ≠ .gate 0 →
      (∃ (h2 : Bool → Bool → Bool), h2 a false = h2 a true ∧
        ∀ env, C.evalGate env g3 = h2 (env x) (C.evalWire env u)) → False := by
    rintro u hu_lt hu_ne0 ⟨h2, h2c, h2ev⟩
    rcases two_var_dm_synth h2 a h2c with ⟨b, hb⟩ | ⟨neg, hneg⟩ | ⟨op, na, nu, hop⟩
    · exact min_no_reducible_gate hmin hg3 (r := Lit.const b) trivial
        (fun env => by rw [h2ev env, hb, Circuit.evalLit_const])
    · exact min_no_reducible_gate hmin hg3 (r := ⟨.var x, neg⟩) trivial
        (fun env => by rw [h2ev env, hneg]; rfl)
    · let gNew : Gate α := ⟨op, ⟨.var x, na⟩, ⟨u, nu⟩⟩
      have hgNew_lt : gNew.lt g3 := ⟨trivial, Wire.lt_mono hu_lt (Nat.le_of_lt hg23)⟩
      let C1 := replaceGate C g3 gNew
      have hC1wf := replaceGate_wf hmin.1 hgNew_lt
      have hC1ev : C1.eval = f := by
        rw [replaceGate_eval hmin.1 hgNew_lt (fun env => by rw [h2ev env, hop]; rfl), hmin.2.1]
      have hno2 : ∀ k < C1.size, ¬ (C1.gate k).usesWire (.gate g2) := by
        intro k hk huse
        simp only [C1, replaceGate] at hk huse
        by_cases hkg : k = g3
        · subst hkg; simp only [ite_true, gNew, Gate.usesWire] at huse
          rcases huse with h1 | h2
          · cases h1
          · rw [h2] at hu_lt; exact Nat.lt_irrefl g2 hu_lt
        · simp only [hkg, ite_false] at huse; exact honly2 k hk hkg huse
      let C2 := inlineGate C1 g2 (Lit.const false)
      have hC2wf := inlineGate_wf hC1wf hg2 (r := Lit.const false) trivial
      have hC2ev : C2.eval = f := by
        rw [inlineGate_eval_unused hC1wf hg2 hno2 hno_out2, hC1ev]
      have hle := hmin.2.2 C2 hC2wf hC2ev
      simp only [C2, C1, inlineGate, replaceGate] at hle; omega
  rcases h_other with ⟨c', hc'⟩ | ⟨ny, hny⟩ | ⟨nw, hnw⟩ | ⟨op1, ny, nw, hop1⟩
  · -- Depends only on `x`!
    exact h_one_var (.var y) trivial (by simp) ⟨fun ax _ => if ax = a then c else c', by simp, fun env => by
      dsimp only; rw [hev3 env]; by_cases hx : env x = a
      · rw [hx]; simp [hconst_a]
      · have hxn : env x = !a := by cases hx' : env x <;> cases a <;> simp_all
        have hne : (!a) ≠ a := by cases a <;> decide
        rw [hxn]; simp [hne, hc']⟩
  · -- Depends only on `(x, y)`!
    exact h_one_var (.var y) trivial (by simp)
      ⟨fun ax ay => if ax = a then c else xor ay ny, by simp, fun env => by
        dsimp only; rw [hev3 env]; by_cases hx : env x = a
        · rw [hx]; simp [hconst_a]
        · have hxn : env x = !a := by cases hx' : env x <;> cases a <;> simp_all
          have hne : (!a) ≠ a := by cases a <;> decide
          rw [hxn]; simp [hne, hny, Circuit.evalWire]⟩
  · -- Depends only on `(x, w)`!
    exact h_one_var w hw_lt hw_ne0
      ⟨fun ax aw => if ax = a then c else xor aw nw, by simp, fun env => by
        dsimp only; rw [hev3 env]; by_cases hx : env x = a
        · rw [hx]; simp [hconst_a]
        · have hxn : env x = !a := by cases hx' : env x <;> cases a <;> simp_all
          have hne : (!a) ≠ a := by cases a <;> decide
          rw [hxn]; simp [hne, hnw]⟩
  · -- Full 3-to-2 replacement: `g2 := op1(±y, ±w)`, `g3 := op2(±x, ±g2)`, then inline unused `0`!
    let fOut : Bool → Bool → Bool := fun ax v => if ax = a then c else v
    rcases two_var_dm_synth fOut a (by simp [fOut]) with ⟨b, hb⟩ | ⟨neg, hneg⟩ | ⟨op2, na, nv, hop2⟩
    · exact min_no_reducible_gate hmin hg3 (r := Lit.const b) trivial (fun env => by
        rw [hev3 env, Circuit.evalLit_const]
        have hfb := hb (env x) (op1.eval (xor (env y) ny) (xor (C.evalWire env w) nw))
        simp only [fOut] at hfb
        by_cases hx : env x = a
        · rw [hx, hconst_a]; simp [hx] at hfb; exact hfb
        · have hxn : env x = !a := by cases hx' : env x <;> cases a <;> simp_all
          have hne : (!a) ≠ a := by cases a <;> decide
          rw [hxn, hop1]; simp [hxn, hne] at hfb; exact hfb)
    · exact min_no_reducible_gate hmin hg3 (r := ⟨.var x, neg⟩) trivial (fun env => by
        rw [hev3 env]; simp only [Circuit.evalLit, Circuit.evalWire]
        have hfn := hneg (env x) (op1.eval (xor (env y) ny) (xor (C.evalWire env w) nw))
        simp only [fOut] at hfn
        by_cases hx : env x = a
        · rw [hx, hconst_a]; simp [hx] at hfn; exact hfn
        · have hxn : env x = !a := by cases hx' : env x <;> cases a <;> simp_all
          have hne : (!a) ≠ a := by cases a <;> decide
          rw [hxn, hop1]; simp only [hxn, hne, ite_false] at hfn; exact hfn)
    · let gInner : Gate α := ⟨op1, ⟨.var y, ny⟩, ⟨w, nw⟩⟩
      let gOuter : Gate α := ⟨op2, ⟨.var x, na⟩, ⟨.gate g2, nv⟩⟩
      have hgIn_lt : gInner.lt g2 := ⟨trivial, hw_lt⟩
      have hgOut_lt : gOuter.lt g3 := ⟨trivial, hg23⟩
      let C1 := replaceGate C g2 gInner
      let C2 := replaceGate C1 g3 gOuter
      have hC1wf : C1.WellFormed := replaceGate_wf hmin.1 hgIn_lt
      have hC2wf : C2.WellFormed := replaceGate_wf hC1wf hgOut_lt
      have hC2_evGate : ∀ env i (hi : i < C.size), i ≠ g2 → C2.evalGate env i = C.evalGate env i := by
        intro env i
        induction i using Nat.strongRecOn with
        | _ i ih =>
          intro hi hi2
          have hL : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .gate g2 →
              C2.evalLit env l = C.evalLit env l := by
            intro l hlt hne
            cases hw' : l.wire with
            | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw']
            | var _ => simp [Circuit.evalLit, Circuit.evalWire, hw']
            | gate m =>
              rw [hw'] at hlt hne
              have hm2 : m ≠ g2 := fun h => hne (by rw [h])
              simp only [Circuit.evalLit, Circuit.evalWire, hw']
              rw [ih m hlt (Nat.lt_trans hlt hi) hm2]
          by_cases hi3 : i = g3
          · rcases hi3 with rfl
            rw [Circuit.evalGate_eq hC2wf env hi]
            have hgt3 : C2.gate i = gOuter := by simp [C2, replaceGate]
            rw [hgt3]
            have hC2_g2 : C2.evalGate env g2 = op1.eval (xor (env y) ny) (xor (C.evalWire env w) nw) := by
              rw [Circuit.evalGate_eq hC2wf env hg2]
              have hgt2 : C2.gate g2 = gInner := by
                simp [C2, C1, replaceGate, Nat.ne_of_lt hg23]
              rw [hgt2]
              have hw_ne2 : w ≠ .gate g2 := by
                intro heq; rw [heq] at hw_lt; exact Nat.lt_irrefl g2 hw_lt
              have hLw := hL ⟨w, nw⟩ (Wire.lt_mono hw_lt (Nat.le_of_lt hg23)) hw_ne2
              simp only [gInner, Circuit.evalLit, Circuit.evalWire] at hLw ⊢
              rw [hLw]
            simp only [gOuter, Circuit.evalLit, Circuit.evalWire, hC2_g2]
            rw [hev3 env]
            have hhop := hop2 (env x) (op1.eval (xor (env y) ny) (xor (C.evalWire env w) nw))
            simp only [fOut] at hhop
            by_cases hx : env x = a
            · rw [hx, hconst_a]; simp [hx] at hhop; exact hhop.symm
            · have hxn : env x = !a := by cases hx' : env x <;> cases a <;> simp_all
              have hne : (!a) ≠ a := by cases a <;> decide
              rw [hxn, hop1]; simp only [hxn, hne, ite_false] at hhop; exact hhop.symm
          · rw [Circuit.evalGate_eq hC2wf env hi, Circuit.evalGate_eq hmin.1 env hi]
            have hgt : C2.gate i = C.gate i := by simp [C2, C1, replaceGate, hi3, hi2]
            rw [hgt]
            have ⟨hl, hr⟩ := hmin.1.1 i hi
            have hnu2 := honly2 i hi hi3
            rw [hL _ hl (fun h => hnu2 (Or.inl h)), hL _ hr (fun h => hnu2 (Or.inr h))]
      have hC2ev : C2.eval = f := by
        rw [← hmin.2.1]; funext env
        simp only [Circuit.eval, Circuit.evalLit]
        have ho : C2.out = C.out := rfl
        rw [ho]
        have hwf2 := hmin.1.2
        cases hcw : C.out.wire with
        | const _ => rfl
        | var _ => rfl
        | gate m =>
          rw [hcw] at hwf2 hno_out2
          have hm2 : m ≠ g2 := fun h => hno_out2 (by rw [h])
          simp only [Circuit.evalWire]
          rw [hC2_evGate env m hwf2 hm2]
      have hno0 : ∀ k < C2.size, ¬ (C2.gate k).usesWire (.gate 0) := by
        intro k hk huse
        simp only [C2, C1, replaceGate] at hk huse
        by_cases hk3 : k = g3
        · subst hk3; simp only [ite_true, gOuter, Gate.usesWire] at huse
          rcases huse with h1 | h2
          · cases h1
          · exact Nat.ne_of_gt hg20 (Wire.gate.inj h2)
        · simp only [hk3, ite_false] at huse
          by_cases hk2 : k = g2
          · subst hk2; simp only [ite_true, gInner, Gate.usesWire] at huse
            rcases huse with h1 | h2
            · cases h1
            · exact hw_ne0 h2
          · simp only [hk2, ite_false] at huse
            exact honly0 k hk hk2 hk3 huse
      let C3 := inlineGate C2 0 (Lit.const false)
      have hC3wf := inlineGate_wf hC2wf hpos (r := Lit.const false) trivial
      have hC3ev : C3.eval = f := by
        rw [inlineGate_eval_unused hC2wf hpos hno0 hno_out0, hC2ev]
      have hle := hmin.2.2 C3 hC3wf hC3ev
      simp only [C3, C2, C1, inlineGate, replaceGate] at hle; omega

/-- Helper: extract the other input wire of a gate that uses `w1` (with distinct inputs). -/
theorem gate_other_wire {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i : Nat} (hi : i < C.size) {w1 : Wire α}
    (huse : (C.gate i).usesWire w1) :
    ∃ (w2 : Wire α) (n1 n2 : Bool),
      w2.lt i ∧ w2 ≠ w1 ∧
      (∀ env, C.evalGate env i = (C.gate i).op.eval (xor (C.evalWire env w1) n1) (xor (C.evalWire env w2) n2)) ∧
      (C.gate i).ctrlOfWire w1 = xor (C.gate i).op.ctrlVal n1 := by
  have ⟨hl, hr⟩ := hmin.1.1 i hi
  have hdis := min_distinct_inputs hmin hi
  rcases huse with h1 | h2
  · refine ⟨(C.gate i).rhs.wire, (C.gate i).lhs.neg, (C.gate i).rhs.neg, hr, fun h => hdis (by rw [h1, h]), ?_, ?_⟩
    · intro env; rw [Circuit.evalGate_eq hmin.1 env hi]; simp [Circuit.evalLit, h1]
    · simp [Gate.ctrlOfWire, h1, ctrlOfLit]
  · refine ⟨(C.gate i).lhs.wire, (C.gate i).rhs.neg, (C.gate i).lhs.neg, hl, fun h => hdis (by rw [h, h2]), ?_, ?_⟩
    · intro env
      rw [Circuit.evalGate_eq hmin.1 env hi]
      simp only [Circuit.evalLit, h2]
      cases (C.gate i).op <;> cases xor (C.evalWire env (C.gate i).lhs.wire) (C.gate i).lhs.neg <;>
        cases xor (C.evalWire env w1) (C.gate i).rhs.neg <;> rfl
    · have hne : (C.gate i).lhs.wire ≠ w1 := fun h => hdis (by rw [h, h2])
      simp [Gate.ctrlOfWire, hne, ctrlOfLit]

theorem gate_two_wires {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed) {i : Nat} (hi : i < C.size)
    {w1 w2 : Wire α} (hwne : w1 ≠ w2)
    (h1 : (C.gate i).usesWire w1) (h2 : (C.gate i).usesWire w2) :
    ∃ n1 n2 : Bool,
      (∀ env, C.evalGate env i = (C.gate i).op.eval (xor (C.evalWire env w1) n1) (xor (C.evalWire env w2) n2)) ∧
      (C.gate i).ctrlOfWire w1 = xor (C.gate i).op.ctrlVal n1 ∧
      (C.gate i).ctrlOfWire w2 = xor (C.gate i).op.ctrlVal n2 := by
  rcases h1 with hl1 | hr1
  · rcases h2 with hl2 | hr2
    · exact (hwne (hl1.symm.trans hl2)).elim
    · refine ⟨(C.gate i).lhs.neg, (C.gate i).rhs.neg, fun env => ?_, ?_, ?_⟩
      · rw [Circuit.evalGate_eq hwf env hi]; simp [Circuit.evalLit, hl1, hr2]
      · simp [Gate.ctrlOfWire, hl1, ctrlOfLit]
      · simp [Gate.ctrlOfWire, hl1, hwne, ctrlOfLit]
  · rcases h2 with hl2 | hr2
    · refine ⟨(C.gate i).rhs.neg, (C.gate i).lhs.neg, fun env => ?_, ?_, ?_⟩
      · rw [Circuit.evalGate_eq hwf env hi]; simp only [Circuit.evalLit, hr1, hl2]
        cases (C.gate i).op <;> cases xor (C.evalWire env w1) (C.gate i).rhs.neg <;>
          cases xor (C.evalWire env w2) (C.gate i).lhs.neg <;> rfl
      · simp [Gate.ctrlOfWire, hl2, hwne.symm, ctrlOfLit]
      · simp [Gate.ctrlOfWire, hl2, ctrlOfLit]
    · exact (hwne (hr1.symm.trans hr2)).elim

/-- Helper: extract the other input wire of a gate that uses `w1`, exposing `usesWire w2`. -/
theorem gate_other_wire_uses {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {i : Nat} (hi : i < C.size) {w1 : Wire α}
    (huse : (C.gate i).usesWire w1) :
    ∃ (w2 : Wire α) (n1 n2 : Bool),
      w2.lt i ∧ w2 ≠ w1 ∧ (C.gate i).usesWire w2 ∧
      (∀ env, C.evalGate env i = (C.gate i).op.eval (xor (C.evalWire env w1) n1) (xor (C.evalWire env w2) n2)) ∧
      (C.gate i).ctrlOfWire w1 = xor (C.gate i).op.ctrlVal n1 := by
  have ⟨hl, hr⟩ := hmin.1.1 i hi
  have hdis := min_distinct_inputs hmin hi
  rcases huse with h1 | h2
  · refine ⟨(C.gate i).rhs.wire, (C.gate i).lhs.neg, (C.gate i).rhs.neg, hr,
      fun h => hdis (by rw [h1, h]), Or.inr rfl, ?_, ?_⟩
    · intro env; rw [Circuit.evalGate_eq hmin.1 env hi]; simp [Circuit.evalLit, h1]
    · simp [Gate.ctrlOfWire, h1, ctrlOfLit]
  · refine ⟨(C.gate i).lhs.wire, (C.gate i).rhs.neg, (C.gate i).lhs.neg, hl,
      fun h => hdis (by rw [h, h2]), Or.inl rfl, ?_, ?_⟩
    · intro env
      rw [Circuit.evalGate_eq hmin.1 env hi]; simp only [Circuit.evalLit, h2]
      cases (C.gate i).op <;> cases xor (C.evalWire env (C.gate i).lhs.wire) (C.gate i).lhs.neg <;>
        cases xor (C.evalWire env w1) (C.gate i).rhs.neg <;> rfl
    · have hne : (C.gate i).lhs.wire ≠ w1 := fun h => hdis (by rw [h, h2])
      simp [Gate.ctrlOfWire, hne, ctrlOfLit]

/-- **3-to-2 Collapse Pattern 1:** `0 = (x, y)`, `g2 = (x, w)` (both ctrl `x = a`),
    `g3 = (0, g2)`, `fo(0) = fo(g2) = 1`, `C.out ∉ {0, g2}` → contradiction! -/
theorem min_three_gate_collapse_p1 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {g2 g3 : Nat} (hg20 : 0 < g2) (hg23 : g2 < g3) (hg3 : g3 < C.size)
    (hno_out0 : C.out.wire ≠ .gate 0) (hno_out2 : C.out.wire ≠ .gate g2)
    (honly0 : ∀ k < C.size, k ≠ g3 → ¬ (C.gate k).usesWire (.gate 0))
    (honly2 : ∀ k < C.size, k ≠ g3 → ¬ (C.gate k).usesWire (.gate g2))
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0 : (C.gate 0).ctrlOfWire (.var x) = a)
    (h2x : (C.gate g2).usesWire (.var x)) (hc2 : (C.gate g2).ctrlOfWire (.var x) = a)
    (h30 : (C.gate g3).usesWire (.gate 0)) (h32 : (C.gate g3).usesWire (.gate g2)) :
    False := by
  have hg2 : g2 < C.size := Nat.lt_trans hg23 hg3
  have hpos : 0 < C.size := Nat.lt_trans hg20 hg2
  have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
  have h02_w : (Wire.gate 0 : Wire α) ≠ .gate g2 := fun h => Nat.ne_of_lt hg20 (Wire.gate.inj h)
  rcases gate_two_wires hmin.1 hpos hxy_w h0x h0y with ⟨nx0, ny0, hev0, hcx0, _⟩
  rcases gate_other_wire_uses hmin hg2 h2x with ⟨w, nx2, nw2, hw_lt, _, hw_use, hev2, hcx2⟩
  rcases gate_two_wires hmin.1 hg3 h02_w h30 h32 with ⟨n03, n23, hev3, _, _⟩
  have hw_ne0 : w ≠ .gate 0 := fun heq =>
    honly0 g2 hg2 (Nat.ne_of_lt hg23) (heq ▸ hw_use)
  rw [hcx0] at hc0; rw [hcx2] at hc2
  let h : Bool → Bool → Bool → Bool := fun ax ay aw =>
    (C.gate g3).op.eval
      (xor ((C.gate 0).op.eval (xor ax nx0) (xor ay ny0)) n03)
      (xor ((C.gate g2).op.eval (xor ax nx2) (xor aw nw2)) n23)
  have hca : ∀ vy vw, h a vy vw = h a false false := by
    intro vy vw; simp only [h]
    cases op0 : (C.gate 0).op <;> cases op2 : (C.gate g2).op <;>
      cases nx0 <;> cases nx2 <;> cases a <;>
      simp [op0, op2, GateOp.ctrlVal, GateOp.eval] at hc0 hc2 ⊢
  have h_na : ∃ (op1 : GateOp) (ny nw : Bool), ∀ vy vw, h (!a) vy vw = op1.eval (xor vy ny) (xor vw nw) := by
    refine ⟨(C.gate g3).op, xor ny0 n03, xor nw2 n23, fun vy vw => ?_⟩
    simp only [h]
    cases op0 : (C.gate 0).op <;> cases op2 : (C.gate g2).op <;> cases op3 : (C.gate g3).op <;>
      cases nx0 <;> cases nx2 <;> cases a <;>
      simp [op0, op2, GateOp.ctrlVal, GateOp.eval] at hc0 hc2 ⊢ <;>
      cases ny0 <;> cases nw2 <;> cases n03 <;> cases n23 <;> cases vy <;> cases vw <;> rfl
  exact min_three_gate_collapse_gen (x := x) (y := y) hmin hg20 hg23 hg3 hno_out0 hno_out2
    (fun k hk _ hk3 => honly0 k hk hk3) honly2 hw_lt hw_ne0
    ⟨h, a, h a false false, hca, Or.inr (Or.inr (Or.inr h_na)), fun env => by
      rw [hev3 env]; simp only [Circuit.evalWire, hev0 env, hev2 env, h]⟩

/-- **3-to-2 Collapse Pattern 2:** `0 = (x, y)` (ctrl `x = a`), `g2 = (0, w)`, `g3 = (x, g2)`
    (ctrl `x = a` at `g3`), `fo(0) = fo(g2) = 1`, `C.out ∉ {0, g2}` → contradiction! -/
theorem min_three_gate_collapse_p2 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {g2 g3 : Nat} (hg20 : 0 < g2) (hg23 : g2 < g3) (hg3 : g3 < C.size)
    (hno_out0 : C.out.wire ≠ .gate 0) (hno_out2 : C.out.wire ≠ .gate g2)
    (honly0 : ∀ k < C.size, k ≠ g2 → ¬ (C.gate k).usesWire (.gate 0))
    (honly2 : ∀ k < C.size, k ≠ g3 → ¬ (C.gate k).usesWire (.gate g2))
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0 : (C.gate 0).ctrlOfWire (.var x) = a)
    (h20 : (C.gate g2).usesWire (.gate 0))
    (h3x : (C.gate g3).usesWire (.var x)) (h32 : (C.gate g3).usesWire (.gate g2))
    (hc3 : (C.gate g3).ctrlOfWire (.var x) = a) :
    False := by
  have hg2 : g2 < C.size := Nat.lt_trans hg23 hg3
  have hpos : 0 < C.size := Nat.lt_trans hg20 hg2
  have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
  have hx2_w : (Wire.var x : Wire α) ≠ .gate g2 := by simp
  rcases gate_two_wires hmin.1 hpos hxy_w h0x h0y with ⟨nx0, ny0, hev0, hcx0, _⟩
  rcases gate_other_wire_uses hmin hg2 h20 with ⟨w, n02, nw2, hw_lt, hw_ne0, _, hev2, _⟩
  rcases gate_two_wires hmin.1 hg3 hx2_w h3x h32 with ⟨nx3, n23, hev3, hcx3, _⟩
  rw [hcx0] at hc0; rw [hcx3] at hc3
  let h : Bool → Bool → Bool → Bool := fun ax ay aw =>
    (C.gate g3).op.eval
      (xor ax nx3)
      (xor ((C.gate g2).op.eval (xor ((C.gate 0).op.eval (xor ax nx0) (xor ay ny0)) n02) (xor aw nw2)) n23)
  have hca : ∀ vy vw, h a vy vw = (C.gate g3).op.ctrlVal := by
    intro vy vw; simp only [h]
    cases op3 : (C.gate g3).op <;> cases nx3 <;> cases a <;>
      simp [op3, GateOp.ctrlVal, GateOp.eval] at hc3 ⊢
  let op1 : GateOp := if n23 then (match (C.gate g2).op with | .and => .or | .or => .and) else (C.gate g2).op
  have h_na : ∃ (op1 : GateOp) (ny nw : Bool), ∀ vy vw, h (!a) vy vw = op1.eval (xor vy ny) (xor vw nw) := by
    refine ⟨op1, xor (xor ny0 n02) n23, xor nw2 n23, fun vy vw => ?_⟩
    simp only [h, op1]
    cases op0 : (C.gate 0).op <;> cases op2 : (C.gate g2).op <;> cases op3 : (C.gate g3).op <;>
      cases nx0 <;> cases nx3 <;> cases a <;>
      simp [op0, op3, GateOp.ctrlVal, GateOp.eval] at hc0 hc3 ⊢ <;>
      cases ny0 <;> cases n02 <;> cases nw2 <;> cases n23 <;> cases vy <;> cases vw <;> rfl
  exact min_three_gate_collapse_gen (x := x) (y := y) hmin hg20 hg23 hg3 hno_out0 hno_out2
    (fun k hk hk2 _ => honly0 k hk hk2) honly2 hw_lt hw_ne0
    ⟨h, a, (C.gate g3).op.ctrlVal, hca, Or.inr (Or.inr (Or.inr h_na)), fun env => by
      rw [hev3 env]; simp only [Circuit.evalWire, hev2 env, hev0 env, h]⟩

theorem h1_uses_gate0_const_under_y_nc {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {h1 : Nat} (hh10 : 0 < h1) (hh1 : h1 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (h1x : (C.gate h1).usesWire (.var x)) (hc1x : (C.gate h1).ctrlOfWire (.var x) = a)
    (h10 : (C.gate h1).usesWire (.gate 0)) :
    ∀ env, C.evalGate (update env y (!b)) h1 = (C.gate h1).op.ctrlVal := by
  have hpos : 0 < C.size := Nat.lt_trans hh10 hh1
  have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
  have hx0_w : (Wire.var x : Wire α) ≠ .gate 0 := by simp
  rcases gate_two_wires hmin.1 hpos hxy_w h0x h0y with ⟨nx0, ny0, hev0, hcx0, hcy0⟩
  rcases gate_two_wires hmin.1 hh1 hx0_w h1x h10 with ⟨nx1, n01, hev1, hcx1, _⟩
  rw [hcx0] at hc0x; rw [hcy0] at hc0y; rw [hcx1] at hc1x
  by_cases hsign : xor (C.gate 0).op.ctrlVal n01 = (C.gate h1).op.ctrlVal
  · exfalso
    apply min_no_dup_gate hmin hh10 hh1 ((C.gate h1).op.ctrlVal != (C.gate 0).op.ctrlVal)
    intro env
    rw [hev1 env]; simp only [Circuit.evalWire, hev0 env]
    cases op0 : (C.gate 0).op <;> cases op1 : (C.gate h1).op <;>
      cases nx0 <;> cases ny0 <;> cases nx1 <;> cases n01 <;> cases a <;>
      simp [op0, op1, GateOp.ctrlVal, GateOp.eval] at hc0x hc1x hsign ⊢ <;>
      cases env x <;> cases env y <;> rfl
  · intro env
    rw [hev1 (update env y (!b))]
    simp only [Circuit.evalWire, hev0 (update env y (!b)), update_same, update_other env hxy]
    cases op0 : (C.gate 0).op <;> cases op1 : (C.gate h1).op <;>
      cases nx0 <;> cases ny0 <;> cases nx1 <;> cases n01 <;> cases a <;> cases b <;>
      simp [op0, op1, GateOp.ctrlVal, GateOp.eval] at hc0x hc0y hc1x hsign ⊢ <;>
      cases env x <;> rfl

theorem gate_uses_var_reducible_subst1 {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) {i : Nat} (hi : i < C.size) {y : α} (v : Bool)
    (huse : (C.gate i).usesWire (.var y)) :
    let D := C.substPartial (assign1 y v)
    ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
  intro D
  have hDwf := C.substPartial_wf hwf (assign1 y v)
  have ⟨hlD, hrD⟩ := hDwf.1 i hi
  rcases huse with hl | hr
  · by_cases hctrl : xor v (C.gate i).lhs.neg = (C.gate i).op.ctrlVal
    · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
      rw [C.substPartial_evalGate hwf _ env i hi, Circuit.evalGate_eq hwf _ hi, Circuit.evalLit_const]
      simp only [Circuit.evalLit, hl, Circuit.evalWire, applyPartial, assign1, ite_true, hctrl, GateOp.eval_ctrl_left]
    · refine ⟨(D.gate i).rhs, hrD, fun env => ?_⟩
      rw [Circuit.evalGate_eq hDwf env hi]
      have hl_ev : D.evalLit env (D.gate i).lhs = xor v (C.gate i).lhs.neg := by
        simp [D, Circuit.substPartial, Gate.substPartial, Lit.substPartial, Wire.substPartial,
              hl, assign1, Circuit.evalLit, Circuit.evalWire]
      have hop : (D.gate i).op = (C.gate i).op := rfl
      rw [hl_ev, hop]
      cases hop' : (C.gate i).op <;> cases v <;> cases hn : (C.gate i).lhs.neg <;>
        simp [hop', hn, GateOp.ctrlVal, GateOp.eval] at hctrl ⊢ <;> rfl
  · by_cases hctrl : xor v (C.gate i).rhs.neg = (C.gate i).op.ctrlVal
    · refine ⟨Lit.const (C.gate i).op.ctrlVal, trivial, fun env => ?_⟩
      rw [C.substPartial_evalGate hwf _ env i hi, Circuit.evalGate_eq hwf _ hi, Circuit.evalLit_const]
      simp only [Circuit.evalLit, hr, Circuit.evalWire, applyPartial, assign1, ite_true, hctrl, GateOp.eval_ctrl_right]
    · refine ⟨(D.gate i).lhs, hlD, fun env => ?_⟩
      rw [Circuit.evalGate_eq hDwf env hi]
      have hr_ev : D.evalLit env (D.gate i).rhs = xor v (C.gate i).rhs.neg := by
        simp [D, Circuit.substPartial, Gate.substPartial, Lit.substPartial, Wire.substPartial,
              hr, assign1, Circuit.evalLit, Circuit.evalWire]
      have hop : (D.gate i).op = (C.gate i).op := rfl
      rw [hr_ev, hop]
      cases hop' : (C.gate i).op <;> cases v <;> cases hn : (C.gate i).rhs.neg <;>
        simp [hop', hn, GateOp.ctrlVal, GateOp.eval] at hctrl ⊢ <;> rfl

theorem countTrue_three {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    countTrue (fun i => (i == a) || (i == b) || (i == c)) n = 3 := by
  have h1 : ∀ t, countTrue (fun i => (i == a) || (i == b) || (i == c)) t =
      (if a < t then 1 else 0) + (if b < t then 1 else 0) + (if c < t then 1 else 0) := by
    intro t; induction t with
    | zero => simp [countTrue]
    | succ m ih =>
      simp only [countTrue, ih]
      by_cases hma : m = a
      · subst hma
        have hb' : (b < m + 1) ↔ (b < m) := by omega
        have hc' : (c < m + 1) ↔ (c < m) := by omega
        simp [beq_false_of_ne hab, beq_false_of_ne hac, hb', hc']; omega
      · by_cases hmb : m = b
        · subst hmb
          have ha' : (a < m + 1) ↔ (a < m) := by omega
          have hc' : (c < m + 1) ↔ (c < m) := by omega
          simp [beq_false_of_ne (Ne.symm hab), beq_false_of_ne hbc, ha', hc']; omega
        · by_cases hmc : m = c
          · subst hmc
            have ha' : (a < m + 1) ↔ (a < m) := by omega
            have hb' : (b < m + 1) ↔ (b < m) := by omega
            simp [beq_false_of_ne (Ne.symm hac), beq_false_of_ne (Ne.symm hbc), ha', hb']
          · have h1 : (m == a) = false := beq_false_of_ne hma
            have h2 : (m == b) = false := beq_false_of_ne hmb
            have h3 : (m == c) = false := beq_false_of_ne hmc
            have ha' : (a < m + 1) ↔ (a < m) := by omega
            have hb' : (b < m + 1) ↔ (b < m) := by omega
            have hc' : (c < m + 1) ↔ (c < m) := by omega
            simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ite_false, ha', hb', hc']; omega
  rw [h1 n]; simp [ha, hb, hc]

theorem no_h1_uses_gate0_of_h2 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need)
    {h1 h2 : Nat} (hh10 : 0 < h1) (hh1 : h1 < C.size) (hh20 : 0 < h2) (hh2 : h2 < C.size) (hh12 : h1 ≠ h2)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (h1x : (C.gate h1).usesWire (.var x)) (hc1x : (C.gate h1).ctrlOfWire (.var x) = a)
    (h2y : (C.gate h2).usesWire (.var y))
    (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3)) :
    ¬ (C.gate h1).usesWire (.gate 0) := by
  intro h10
  have hpos : 0 < C.size := Nat.lt_trans hh10 hh1
  have hc1 := h1_uses_gate0_const_under_y_nc hmin hh10 hh1 hxy h0x h0y hc0x hc0y h1x hc1x h10
  let D := C.substPartial (assign1 y (!b))
  have hDwf := C.substPartial_wf hmin.1 (assign1 y (!b))
  have hDev : D.eval = restrictFn f y (!b) := by
    rw [C.substPartial_eval hmin.1, hmin.2.1, restrictPartial_assign1]
  let P : Nat → Bool := fun i => (i == 0) || (i == h1) || (i == h2)
  have hcnt : countTrue P D.size = 3 :=
    countTrue_three hpos hh1 hh2 (Nat.ne_of_lt hh10) (Nat.ne_of_lt hh20) hh12
  have hred : ∀ i < D.size, P i = true →
      ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
    intro i hi hPi
    simp only [P, Bool.or_eq_true, beq_iff_eq] at hPi
    rcases hPi with (h_i0 | h_ih1) | h_ih2
    · rw [h_i0]; exact gate_uses_var_reducible_subst1 hmin.1 hpos (!b) h0y
    · rw [h_ih1]; refine ⟨Lit.const (C.gate h1).op.ctrlVal, trivial, fun env => ?_⟩
      rw [C.substPartial_evalGate hmin.1 _ env h1 hh1, Circuit.evalLit_const]
      have hupd : applyPartial (assign1 y (!b)) env = update env y (!b) := by
        funext z; by_cases hz : z = y <;> simp [applyPartial, assign1, update, hz]
      rw [hupd]; exact hc1 env
    · rw [h_ih2]; exact gate_uses_var_reducible_subst1 hmin.1 hh2 (!b) h2y
  rcases compress_of_reducible 3 D P hDwf hcnt hred with ⟨D', hD'wf, hD'ev, hD'sz⟩
  have hge := hlb_ync D' hD'wf (by rw [hD'ev, hDev])
  have hDsz : D.size = C.size := rfl
  rw [hDsz] at hD'sz
  omega

theorem no_h1_uses_gate0_of_fo_y1 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need)
    {h1 : Nat} (hh10 : 0 < h1) (hh1 : h1 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (h1x : (C.gate h1).usesWire (.var x)) (hc1x : (C.gate h1).ctrlOfWire (.var x) = a)
    (hnc_ync : NonConst (restrictFn f y (!b)))
    (hlb_ync : FcLB (restrictFn f y (!b)) (need - 2)) :
    ¬ (C.gate h1).usesWire (.gate 0) := by
  intro h10
  have hpos : 0 < C.size := Nat.lt_trans hh10 hh1
  have hc1 := h1_uses_gate0_const_under_y_nc hmin hh10 hh1 hxy h0x h0y hc0x hc0y h1x hc1x h10
  let D := C.substPartial (assign1 y (!b))
  have hDwf := C.substPartial_wf hmin.1 (assign1 y (!b))
  have hDev : D.eval = restrictFn f y (!b) := by
    rw [C.substPartial_eval hmin.1, hmin.2.1, restrictPartial_assign1]
  have hDh1 : ∀ env, D.evalGate env h1 = (C.gate h1).op.ctrlVal := by
    intro env; rw [C.substPartial_evalGate hmin.1 _ env h1 hh1]
    have hupd : applyPartial (assign1 y (!b)) env = update env y (!b) := by
      funext z; by_cases hz : z = y <;> simp [applyPartial, assign1, update, hz]
    rw [hupd]; exact hc1 env
  have hno_out1 : C.out.wire ≠ .gate h1 := by
    intro ho
    rcases hnc_ync with ⟨e1, e2, hne⟩
    apply hne
    rw [← hDev]
    have hDo : D.out.wire = .gate h1 := by simp [D, Circuit.substPartial, Lit.substPartial, Wire.substPartial, ho]
    simp only [Circuit.eval, Circuit.evalLit, hDo, Circuit.evalWire, hDh1 e1, hDh1 e2]
  rcases min_gate_live hmin hh1 with ho | ⟨k, hk1, hk_lt, hk_use⟩
  · exact hno_out1 ho
  · let P : Nat → Bool := fun i => (i == 0) || (i == h1) || (i == k)
    have hcnt : countTrue P D.size = 3 :=
      countTrue_three hpos hh1 hk_lt (Nat.ne_of_lt hh10) (by omega) (Nat.ne_of_lt hk1)
    have hred : ∀ i < D.size, P i = true →
        ∃ r : Lit α, r.wire.lt i ∧ ∀ env, D.evalGate env i = D.evalLit env r := by
      intro i hi hPi
      simp only [P, Bool.or_eq_true, beq_iff_eq] at hPi
      rcases hPi with (h_i0 | h_ih1) | h_ik
      · rw [h_i0]; exact gate_uses_var_reducible_subst1 hmin.1 hpos (!b) h0y
      · rw [h_ih1]; exact ⟨Lit.const (C.gate h1).op.ctrlVal, trivial, fun env => by rw [hDh1 env, Circuit.evalLit_const]⟩
      · rw [h_ik]
        have ⟨hlD, hrD⟩ := hDwf.1 k hk_lt
        let c1 := (C.gate h1).op.ctrlVal
        rcases hk_use with hl | hr
        · have hl_ev : ∀ env, D.evalLit env (D.gate k).lhs = xor c1 (C.gate k).lhs.neg := by
            intro env
            change xor (D.evalWire env ((C.gate k).lhs.wire.substPartial (assign1 y (!b)))) (C.gate k).lhs.neg =
                   xor c1 (C.gate k).lhs.neg
            rw [hl]; simp only [Wire.substPartial, Circuit.evalWire, hDh1 env, c1]
          by_cases hctrl : xor c1 (C.gate k).lhs.neg = (C.gate k).op.ctrlVal
          · refine ⟨Lit.const (C.gate k).op.ctrlVal, trivial, fun env => ?_⟩
            rw [Circuit.evalGate_eq hDwf env hk_lt, Circuit.evalLit_const]
            have hop : (D.gate k).op = (C.gate k).op := rfl
            rw [hl_ev env, hop, hctrl, GateOp.eval_ctrl_left]
          · refine ⟨(D.gate k).rhs, hrD, fun env => ?_⟩
            rw [Circuit.evalGate_eq hDwf env hk_lt]
            have hop : (D.gate k).op = (C.gate k).op := rfl
            rw [hl_ev env, hop]
            cases hop' : (C.gate k).op <;> cases hc1' : c1 <;> cases hn : (C.gate k).lhs.neg <;>
              simp [hop', hc1', hn, GateOp.ctrlVal, GateOp.eval] at hctrl ⊢ <;> rfl
        · have hr_ev : ∀ env, D.evalLit env (D.gate k).rhs = xor c1 (C.gate k).rhs.neg := by
            intro env
            change xor (D.evalWire env ((C.gate k).rhs.wire.substPartial (assign1 y (!b)))) (C.gate k).rhs.neg =
                   xor c1 (C.gate k).rhs.neg
            rw [hr]; simp only [Wire.substPartial, Circuit.evalWire, hDh1 env, c1]
          by_cases hctrl : xor c1 (C.gate k).rhs.neg = (C.gate k).op.ctrlVal
          · refine ⟨Lit.const (C.gate k).op.ctrlVal, trivial, fun env => ?_⟩
            rw [Circuit.evalGate_eq hDwf env hk_lt, Circuit.evalLit_const]
            have hop : (D.gate k).op = (C.gate k).op := rfl
            rw [hr_ev env, hop, hctrl, GateOp.eval_ctrl_right]
          · refine ⟨(D.gate k).lhs, hlD, fun env => ?_⟩
            rw [Circuit.evalGate_eq hDwf env hk_lt]
            have hop : (D.gate k).op = (C.gate k).op := rfl
            rw [hr_ev env, hop]
            cases hop' : (C.gate k).op <;> cases hc1' : c1 <;> cases hn : (C.gate k).rhs.neg <;>
              simp [hop', hc1', hn, GateOp.ctrlVal, GateOp.eval] at hctrl ⊢ <;> rfl
    rcases compress_of_reducible 3 D P hDwf hcnt hred with ⟨D', hD'wf, hD'ev, hD'sz⟩
    have hge := hlb_ync D' hD'wf (by rw [hD'ev, hDev])
    have hDsz : D.size = C.size := rfl
    rw [hDsz] at hD'sz
    omega

/-! ### Section 4: Rule A (`km = 10`), Rule B (`km = 11, 12`), and Rule C (`km = 13, 14`) -/

theorem sumNat_ge_two {f : Nat → Nat} {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    f a + f b ≤ sumNat f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hma : m = a
    · subst hma
      have := sumNat_ge_of_elem (f := f) (show b < m by omega)
      omega
    · by_cases hmb : m = b
      · subst hmb
        have := sumNat_ge_of_elem (f := f) (show a < m by omega)
        omega
      · have := ih (by omega) (by omega)
        omega

/-- Core zero-slack theorem under `x = a` (`B(f|_{x=a}) ≥ need - 5`):
    Given `fo(x) = 2` (into `0` and `h1`, both ctrl `x = a`, `h1` doesn't use `0`),
    proves BOTH:
    1. `constUnder C (assign1 x a) u = true` ONLY for `u = 0` or `u = h1`!
    2. `fanout C (.gate 0) = 1` AND `fanout C (.gate h1) = 1`! -/
theorem zero_slack_x_ctrl_structure {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a)
    {h1 : Nat} (hh10 : 0 < h1) (hh1 : h1 < C.size)
    (hfox2 : fanout C (.var x) = 2)
    (h1x : (C.gate h1).usesWire (.var x)) (hc1x : (C.gate h1).ctrlOfWire (.var x) = a)
    (honly_x : ∀ j < C.size, (C.gate j).usesWire (.var x) → j = 0 ∨ j = h1)
    (h1_no0 : ¬ (C.gate h1).usesWire (.gate 0))
    (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5)) :
    fanout C (.gate 0) = 1 ∧
    fanout C (.gate h1) = 1 ∧
    (∀ u < C.size, constUnder C (assign1 x a) u = true → u = 0 ∨ u = h1) := by
  let σ := assign1 x a
  have hcg0 : constUnder C σ 0 = true :=
    constUnder_of_ctrl_var hmin.1 σ hpos h0x (by simp [σ, assign1, hc0x])
  have hcgh1 : constUnder C σ h1 = true :=
    constUnder_of_ctrl_var hmin.1 σ hh1 h1x (by simp [σ, assign1, hc1x])
  have hnc' : NonConst (restrictPartial f σ) := by rw [restrictPartial_assign1]; exact hnc_xc
  have hwc := master_wire_count_lb hmin σ hnc' [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [σ, assign1])
    (by rw [restrictPartial_assign1]; exact hlb_xc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hsl0 : 1 ≤ slackUnder C σ 0 :=
    min_constUnder_slack_pos_assign1 hmin x a hpos (fun j hj => by omega)
  let S' : Nat → Bool := fun i => constUnder C σ i && !(i == 0)
  have hS'h1 : S' h1 = true := by simp [S', hcgh1, beq_false_of_ne (Nat.ne_of_gt hh10)]
  rcases exists_min_true (countTrue_pos_of_true hh1 hS'h1) with ⟨m, hm_lt, hS'm, hmin_m⟩
  have hcm : constUnder C σ m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
  have hm0 : 0 < m := by
    have h2 := (Bool.and_eq_true _ _).mp hS'm |>.2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2; omega
  have hslm : 1 ≤ slackUnder C σ m := by
    apply Classical.byContradiction
    intro hlt
    have hsl0_m : slackUnder C σ m = 0 := by omega
    have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m).lhs.wire = true ∧
                        wireConstUnder C σ (C.gate m).rhs.wire = true := by
      unfold slackUnder inConst at hsl0_m
      cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
      cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
    have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) →
        w = .gate 0 ∨ w = .var x := by
      intro w hw hwc' hnc_w
      cases w with
      | const c => exact (hnc_w c rfl).elim
      | var z =>
        by_cases hzx : z = x
        · exact Or.inr (by rw [hzx])
        · simp [wireConstUnder, σ, assign1, hzx] at hwc'
      | gate j =>
        simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
        by_cases hj0 : j = 0
        · exact Or.inl (by rw [hj0])
        · have := hmin_m j hw; simp [S', hwc'.2, hj0] at this
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
    have hdis := min_distinct_inputs hmin hm_lt
    have hL := hmem _ hl_lt hl_c (min_no_const_lhs hmin hm_lt)
    have hR := hmem _ hr_lt hr_c (min_no_const_rhs hmin hm_lt)
    have hmx : (C.gate m).usesWire (.var x) := by
      rcases hL with h1 | h1 <;> rcases hR with h2 | h2
      · exact (hdis (by rw [h1, h2])).elim
      · exact Or.inr h2
      · exact Or.inl h1
      · exact (hdis (by rw [h1, h2])).elim
    have hm_0 : (C.gate m).usesWire (.gate 0) := by
      rcases hL with h1 | h1 <;> rcases hR with h2 | h2
      · exact (hdis (by rw [h1, h2])).elim
      · exact Or.inl h1
      · exact Or.inr h2
      · exact (hdis (by rw [h1, h2])).elim
    rcases honly_x m hm_lt hmx with hm_eq0 | hm_eqh1
    · omega
    · subst hm_eqh1; exact h1_no0 hm_0
  have hsum_sl0m := sumNat_ge_two
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hpos hm_lt (Nat.ne_of_lt hm0)
  simp only [hcg0, hcm, ite_true] at hsum_sl0m
  have hfo_all_one : ∀ u < C.size, constUnder C σ u = true → fanout C (.gate u) = 1 := by
    intro u hu hcu
    have hpos_u := constUnder_fanout_pos hmin σ hnc' hu hcu
    have hge_u := sumNat_ge_of_elem
      (f := fun v => if constUnder C σ v then fanout C (.gate v) - 1 else 0) hu
    simp only [hcu, ite_true] at hge_u
    omega
  have hsl_other_zero : ∀ u < C.size, constUnder C σ u = true → u ≠ 0 → u ≠ m →
      slackUnder C σ u = 0 := by
    intro u hu hcu hu0 hum
    apply Classical.byContradiction
    intro hne
    have hslu : 1 ≤ slackUnder C σ u := by omega
    have h3 : (if constUnder C σ 0 then slackUnder C σ 0 else 0) +
              (if constUnder C σ m then slackUnder C σ m else 0) +
              (if constUnder C σ u then slackUnder C σ u else 0) ≤
              sumNat (fun v => if constUnder C σ v then slackUnder C σ v else 0) C.size := by
      have haux : ∀ n, 0 < n → m < n → u < n →
          (if constUnder C σ 0 then slackUnder C σ 0 else 0) +
          (if constUnder C σ m then slackUnder C σ m else 0) +
          (if constUnder C σ u then slackUnder C σ u else 0) ≤
          sumNat (fun v => if constUnder C σ v then slackUnder C σ v else 0) n := by
        intro n; induction n with
        | zero => omega
        | succ t iht =>
          intro h0t hmt hut; simp only [sumNat]
          by_cases htu : t = u
          · subst htu; have := sumNat_ge_two (f := fun v => if constUnder C σ v then slackUnder C σ v else 0)
              (by omega : 0 < t) (by omega : m < t) (Nat.ne_of_lt hm0); omega
          · by_cases htm : t = m
            · subst htm; have := sumNat_ge_two (f := fun v => if constUnder C σ v then slackUnder C σ v else 0)
                (by omega : 0 < t) (by omega : u < t) (Ne.symm hu0); omega
            · have := iht (by omega) (by omega) (by omega); omega
      exact haux C.size hpos hm_lt hu
    simp only [hcg0, hcm, hcu, ite_true] at h3; omega
  have hno_third : ∀ u < C.size, constUnder C σ u = true → u = 0 ∨ u = m := by
    intro u hu hcu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · by_cases hum : u = m
      · exact Or.inr hum
      · exfalso
        let S'' : Nat → Bool := fun i => S' i && !(i == m)
        have hS''u : S'' u = true := by
          simp [S'', S', hcu, beq_false_of_ne hu0, beq_false_of_ne hum]
        rcases exists_min_true (countTrue_pos_of_true hu hS''u) with ⟨m2, hm2_lt, hS''m2, hmin_m2⟩
        have hcm2 : constUnder C σ m2 = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hS''m2).1).1
        have hm2_ne0 : m2 ≠ 0 := by
          have h := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hS''m2).1).2
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h; exact h
        have hm2_nem : m2 ≠ m := by
          have h := ((Bool.and_eq_true _ _).mp hS''m2).2
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h; exact h
        have hm_lt_m2 : m < m2 := by
          apply Classical.byContradiction
          intro hle
          have := hmin_m m2 (by omega)
          simp [S', hcm2, beq_false_of_ne hm2_ne0] at this
        have hsl_m2 : slackUnder C σ m2 = 0 := hsl_other_zero m2 hm2_lt hcm2 hm2_ne0 hm2_nem
        have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m2).lhs.wire = true ∧
                            wireConstUnder C σ (C.gate m2).rhs.wire = true := by
          unfold slackUnder inConst at hsl_m2
          cases hl : wireConstUnder C σ (C.gate m2).lhs.wire <;>
          cases hr : wireConstUnder C σ (C.gate m2).rhs.wire <;> simp_all
        have hmem2 : ∀ w : Wire α, w.lt m2 → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) →
            w = .var x ∨ w = .gate 0 ∨ w = .gate m := by
          intro w hw hwc' hnc_w
          cases w with
          | const c => exact (hnc_w c rfl).elim
          | var z =>
            by_cases hzx : z = x
            · exact Or.inl (by rw [hzx])
            · simp [wireConstUnder, σ, assign1, hzx] at hwc'
          | gate j =>
            simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
            by_cases hj0 : j = 0
            · exact Or.inr (Or.inl (by rw [hj0]))
            · by_cases hjm : j = m
              · exact Or.inr (Or.inr (by rw [hjm]))
              · have := hmin_m2 j hw
                simp [S'', S', hwc'.2, beq_false_of_ne hj0, beq_false_of_ne hjm] at this
        have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m2 hm2_lt
        have hdis := min_distinct_inputs hmin hm2_lt
        have hL := hmem2 _ hl_lt hl_c (min_no_const_lhs hmin hm2_lt)
        have hR := hmem2 _ hr_lt hr_c (min_no_const_rhs hmin hm2_lt)
        have hfo0 : fanout C (.gate 0) = 1 := hfo_all_one 0 hpos hcg0
        have hfom : fanout C (.gate m) = 1 := hfo_all_one m hm_lt hcm
        have hno_out0 : C.out.wire ≠ .gate 0 := constUnder_not_out hmin.2.1 σ hnc' hcg0
        have hno_outm : C.out.wire ≠ .gate m := constUnder_not_out hmin.2.1 σ hnc' hcm
        have hpair : ((C.gate m2).usesWire (.var x) ∧ (C.gate m2).usesWire (.gate 0)) ∨
                     ((C.gate m2).usesWire (.gate 0) ∧ (C.gate m2).usesWire (.gate m)) ∨
                     ((C.gate m2).usesWire (.var x) ∧ (C.gate m2).usesWire (.gate m)) := by
          rcases hL with h1 | h1 | h1 <;> rcases hR with h2 | h2 | h2
          · exact (hdis (by rw [h1, h2])).elim
          · exact Or.inl ⟨Or.inl h1, Or.inr h2⟩
          · exact Or.inr (Or.inr ⟨Or.inl h1, Or.inr h2⟩)
          · exact Or.inl ⟨Or.inr h2, Or.inl h1⟩
          · exact (hdis (by rw [h1, h2])).elim
          · exact Or.inr (Or.inl ⟨Or.inl h1, Or.inr h2⟩)
          · exact Or.inr (Or.inr ⟨Or.inr h2, Or.inl h1⟩)
          · exact Or.inr (Or.inl ⟨Or.inr h2, Or.inl h1⟩)
          · exact (hdis (by rw [h1, h2])).elim
        rcases hpair with ⟨h2x, h20⟩ | ⟨h20, h2m⟩ | ⟨h2x, h2m⟩
        · rcases honly_x m2 hm2_lt h2x with h0 | hh1'
          · exact hm2_ne0 h0
          · subst hh1'; exact h1_no0 h20
        · have honly0 : ∀ k < C.size, k ≠ m2 → ¬ (C.gate k).usesWire (.gate 0) :=
            fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm2_lt hu h20)
          have honlym : ∀ k < C.size, k ≠ m2 → ¬ (C.gate k).usesWire (.gate m) :=
            fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm2_lt hu h2m)
          have hmx : (C.gate m).usesWire (.var x) := by
            have hm_in : wireConstUnder C σ (C.gate m).lhs.wire = true ∨ wireConstUnder C σ (C.gate m).rhs.wire = true := by
              have hslm_le1 : slackUnder C σ m ≤ 1 := by omega
              unfold slackUnder inConst at hslm_le1
              cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
              cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
            have hchk : ∀ w : Wire α, w.lt m → (C.gate m).usesWire w → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) → w = .var x := by
              intro w hw huse_w hwc' hnc_w
              cases w with
              | const c => exact (hnc_w c rfl).elim
              | var z =>
                by_cases hzx : z = x
                · rw [hzx]
                · simp [wireConstUnder, σ, assign1, hzx] at hwc'
              | gate j =>
                simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
                by_cases hj0 : j = 0
                · subst hj0; exact (honly0 m hm_lt (Nat.ne_of_lt hm_lt_m2) huse_w).elim
                · have := hmin_m j hw; simp [S', hwc'.2, hj0] at this
            have ⟨hml, hmr⟩ := hmin.1.1 m hm_lt
            rcases hm_in with hl | hr
            · exact Or.inl (hchk _ hml (Or.inl rfl) hl (min_no_const_lhs hmin hm_lt))
            · exact Or.inr (hchk _ hmr (Or.inr rfl) hr (min_no_const_rhs hmin hm_lt))
          rcases honly_x m hm_lt hmx with hm_eq0 | hm_eqh1
          · omega
          · subst hm_eqh1
            exact min_three_gate_collapse_p1 hmin hm0 hm_lt_m2 hm2_lt hno_out0 hno_outm
              honly0 honlym hxy h0x h0y hc0x h1x hc1x h20 h2m
        · rcases honly_x m2 hm2_lt h2x with hm2_eq0 | hm2_eqh1
          · exact hm2_ne0 hm2_eq0
          · subst hm2_eqh1
            have honlym : ∀ k < C.size, k ≠ m2 → ¬ (C.gate k).usesWire (.gate m) :=
              fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm2_lt hu h2m)
            have hm_no_x : ¬ (C.gate m).usesWire (.var x) := fun hu => by
              rcases honly_x m hm_lt hu with h0 | hh <;> omega
            have hm0_use : (C.gate m).usesWire (.gate 0) := by
              have hm_in : wireConstUnder C σ (C.gate m).lhs.wire = true ∨ wireConstUnder C σ (C.gate m).rhs.wire = true := by
                have hslm_le1 : slackUnder C σ m ≤ 1 := by omega
                unfold slackUnder inConst at hslm_le1
                cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
                cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
              have hchk : ∀ w : Wire α, w.lt m → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) → w ≠ .var x → w = .gate 0 := by
                intro w hw hwc' hnc_w hnx
                cases w with
                | const c => exact (hnc_w c rfl).elim
                | var z =>
                  by_cases hzx : z = x
                  · exact (hnx (by rw [hzx])).elim
                  · simp [wireConstUnder, σ, assign1, hzx] at hwc'
                | gate j =>
                  simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
                  by_cases hj0 : j = 0
                  · rw [hj0]
                  · have := hmin_m j hw; simp [S', hwc'.2, hj0] at this
              have ⟨hml, hmr⟩ := hmin.1.1 m hm_lt
              rcases hm_in with hl | hr
              · exact Or.inl (hchk _ hml hl (min_no_const_lhs hmin hm_lt) (fun h => hm_no_x (Or.inl h)))
              · exact Or.inr (hchk _ hmr hr (min_no_const_rhs hmin hm_lt) (fun h => hm_no_x (Or.inr h)))
            have honly0 : ∀ k < C.size, k ≠ m → ¬ (C.gate k).usesWire (.gate 0) :=
              fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm_lt hu hm0_use)
            exact min_three_gate_collapse_p2 hmin hm0 hm_lt_m2 hm2_lt hno_out0 hno_outm
              honly0 honlym hxy h0x h0y hc0x hm0_use h2x h2m hc1x
  have hmh1 : m = h1 := by
    rcases hno_third h1 hh1 hcgh1 with h0 | hm_eq
    · omega
    · exact hm_eq.symm
  subst hmh1
  exact ⟨hfo_all_one 0 hpos hcg0, hfo_all_one m hm_lt hcgh1, hno_third⟩

theorem evalGateConst_gate0_ctrl {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) {x : α} {a : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) :
    ∀ env, C.evalGate (applyPartial (assign1 x a) env) 0 = (C.gate 0).op.ctrlVal := by
  intro env
  rcases gate_other_wire_uses hmin hpos h0x with ⟨w2, n1, n2, _, _, _, hev0, hcx0⟩
  rw [hcx0] at hc0x
  rw [hev0]
  simp only [Circuit.evalWire, applyPartial, assign1, ite_true]
  cases op0 : (C.gate 0).op <;> cases n1 <;> cases a <;>
    simp [op0, GateOp.ctrlVal, GateOp.eval] at hc0x ⊢

theorem evalGateConst_gate0_nonctrl {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) (hpos : 0 < C.size) {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b) :
    ∀ env, C.evalGate (applyPartial (assign2 x (!a) y (!b)) env) 0 = !(C.gate 0).op.ctrlVal := by
  intro env
  have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
  rcases gate_two_wires hmin.1 hpos hxy_w h0x h0y with ⟨nx0, ny0, hev0, hcx0, hcy0⟩
  rw [hcx0] at hc0x; rw [hcy0] at hc0y
  rw [hev0]
  simp only [Circuit.evalWire, applyPartial, assign2, ite_true, Ne.symm hxy, ite_false]
  cases op0 : (C.gate 0).op <;> cases nx0 <;> cases ny0 <;> cases a <;> cases b <;>
    simp [op0, GateOp.ctrlVal, GateOp.eval] at hc0x hc0y ⊢

theorem constUnder_flip_gate0 {α : Type} [DecidableEq α] {C : Circuit α} (hwf : C.WellFormed)
    {σ1 σ2 : α → Option Bool} {s : Nat} (hs_lt : s < C.size)
    {v : Bool} (hs : (C.gate s).usesWire (.gate 0))
    (h1 : ∀ env, C.evalGate (applyPartial σ1 env) 0 = v) (hnot : constUnder C σ1 s = false)
    (h2 : ∀ env, C.evalGate (applyPartial σ2 env) 0 = !v) :
    constUnder C σ2 s = true := by
  rw [constUnder_iff]
  refine ⟨(C.gate s).op.ctrlVal, fun env => ?_⟩
  rw [Circuit.evalGate_eq hwf _ hs_lt]
  rcases hs with hl | hr
  · by_cases hctrl : xor v (C.gate s).lhs.neg = (C.gate s).op.ctrlVal
    · exfalso
      have hc1 : constUnder C σ1 s = true := by
        rw [constUnder_iff]
        refine ⟨(C.gate s).op.ctrlVal, fun e => ?_⟩
        rw [Circuit.evalGate_eq hwf _ hs_lt]
        simp only [Circuit.evalLit, hl, Circuit.evalWire, h1 e, hctrl, GateOp.eval_ctrl_left]
      rw [hc1] at hnot; cases hnot
    · have hctrl2 : xor (!v) (C.gate s).lhs.neg = (C.gate s).op.ctrlVal := by
        cases v <;> cases hln : (C.gate s).lhs.neg <;> cases hcv : (C.gate s).op.ctrlVal <;> simp_all
      simp only [Circuit.evalLit, hl, Circuit.evalWire, h2 env, hctrl2, GateOp.eval_ctrl_left]
  · by_cases hctrl : xor v (C.gate s).rhs.neg = (C.gate s).op.ctrlVal
    · exfalso
      have hc1 : constUnder C σ1 s = true := by
        rw [constUnder_iff]
        refine ⟨(C.gate s).op.ctrlVal, fun e => ?_⟩
        rw [Circuit.evalGate_eq hwf _ hs_lt]
        simp only [Circuit.evalLit, hr, Circuit.evalWire, h1 e, hctrl, GateOp.eval_ctrl_right]
      rw [hc1] at hnot; cases hnot
    · have hctrl2 : xor (!v) (C.gate s).rhs.neg = (C.gate s).op.ctrlVal := by
        cases v <;> cases hrn : (C.gate s).rhs.neg <;> cases hcv : (C.gate s).op.ctrlVal <;> simp_all
      simp only [Circuit.evalLit, hr, Circuit.evalWire, h2 env, hctrl2, GateOp.eval_ctrl_right]

theorem firstGate_km10_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdx : DependsOn (restrictFn f y b) x) (hdy : DependsOn (restrictFn f x a) y)
    (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
    (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
    (hnc_nn : NonConst (restrictFn (restrictFn f x (!a)) y (!b)))
    (hlb_nn : FcLB (restrictFn (restrictFn f x (!a)) y (!b)) (need - 5))
    (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5)) :
    False := by
  have hfox2_ge := gate0_fo_ge_two hmin hpos h0x h0y hc0y hdx
  have hfoy2_ge := gate0_fo_ge_two hmin hpos h0y h0x hc0x hdy
  rcases gate0_fo2_second_gate hmin hsz hpos h0x hc0x hfox2_ge hnc_xnc hlb_xnc
    with ⟨h1, hh10, hh1_lt, hfox2, h1x, hc1x, honly_x⟩
  rcases gate0_fo2_second_gate hmin hsz hpos h0y hc0y hfoy2_ge hnc_ync hlb_ync
    with ⟨h2, hh20, hh2_lt, hfoy2, h2y, hc2y, honly_y⟩
  have hhne : h1 ≠ h2 := by
    intro heq; subst heq
    have hxy_w : (Wire.var x : Wire α) ≠ .var y := fun h => hxy (Wire.var.inj h)
    rcases same_vars_same_ctrl_eq_or_neg hmin.1 hpos hh1_lt hxy_w h0x h0y h1x h2y
      (by rw [hc0x, hc1x]) (by rw [hc0y, hc2y]) with ⟨neg, hdup⟩
    exact min_no_dup_gate hmin hh10 hh1_lt neg hdup
  have h1_no0 := no_h1_uses_gate0_of_h2 hmin hsz hh10 hh1_lt hh20 hh2_lt hhne hxy h0x h0y hc0x hc0y h1x hc1x h2y hlb_ync
  have h2_no0 := no_h1_uses_gate0_of_h2 hmin hsz hh20 hh2_lt hh10 hh1_lt (Ne.symm hhne) (Ne.symm hxy) h0y h0x hc0y hc0x h2y hc2y h1x hlb_xnc
  have ⟨_, _, honly_xc⟩ := zero_slack_x_ctrl_structure hmin hsz hpos hxy h0x h0y hc0x
    hh10 hh1_lt hfox2 h1x hc1x honly_x h1_no0 hnc_xc hlb_xc
  let σ_nn := assign2 x (!a) y (!b)
  have hnc_nn' : NonConst (restrictPartial f σ_nn) := by rw [restrictPartial_assign2 f hxy]; exact hnc_nn
  have h0_nn := evalGateConst_gate0_nonctrl hmin hpos hxy h0x h0y hc0x hc0y
  have h0_xc := evalGateConst_gate0_ctrl hmin hpos h0x hc0x
  have hcg0_nn : constUnder C σ_nn 0 = true := (constUnder_iff C σ_nn 0).mpr ⟨!(C.gate 0).op.ctrlVal, h0_nn⟩
  have hno_out0 : C.out.wire ≠ .gate 0 := constUnder_not_out hmin.2.1 σ_nn hnc_nn' hcg0_nn
  rcases min_gate_live hmin hpos with ho | ⟨s, hs0, hs_lt, hs_use0⟩
  · exact hno_out0 ho
  · have hs_ne_h1 : s ≠ h1 := fun h => h1_no0 (h ▸ hs_use0)
    have hnot_cs_xc : constUnder C (assign1 x a) s = false := by
      cases h : constUnder C (assign1 x a) s
      · rfl
      · rcases honly_xc s hs_lt h with h0 | hh <;> omega
    have hcs_nn : constUnder C σ_nn s = true :=
      constUnder_flip_gate0 hmin.1 hs_lt hs_use0 h0_xc hnot_cs_xc h0_nn
    have hwc_nn := master_wire_count_lb hmin σ_nn hnc_nn' [x, y] (by simp [hxy])
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [σ_nn, assign2, Ne.symm hxy])
      (by rw [restrictPartial_assign2 f hxy]; exact hlb_nn)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_nn
    let S' : Nat → Bool := fun i => constUnder C σ_nn i && !(i == 0)
    have hS's : S' s = true := by simp [S', hcs_nn, beq_false_of_ne (Nat.ne_of_gt hs0)]
    rcases exists_min_true (countTrue_pos_of_true hs_lt hS's) with ⟨m, hm_lt, hS'm, hmin_m⟩
    have hcm : constUnder C σ_nn m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
    have hm0 : 0 < m := by
      have h2 := (Bool.and_eq_true _ _).mp hS'm |>.2
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2; omega
    have hsum_slm := sumNat_ge_of_elem
      (f := fun u => if constUnder C σ_nn u then slackUnder C σ_nn u else 0) hm_lt
    simp only [hcm, ite_true] at hsum_slm
    have hslm0 : slackUnder C σ_nn m = 0 := by omega
    have ⟨hl_c, hr_c⟩ : wireConstUnder C σ_nn (C.gate m).lhs.wire = true ∧
                        wireConstUnder C σ_nn (C.gate m).rhs.wire = true := by
      unfold slackUnder inConst at hslm0
      cases hl : wireConstUnder C σ_nn (C.gate m).lhs.wire <;>
      cases hr : wireConstUnder C σ_nn (C.gate m).rhs.wire <;> simp_all
    have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ_nn w = true → (∀ c, w ≠ .const c) →
        w = .var x ∨ w = .var y ∨ w = .gate 0 := by
      intro w hw hwc' hnc_w
      cases w with
      | const c => exact (hnc_w c rfl).elim
      | var z =>
        by_cases hzx : z = x
        · exact Or.inl (by rw [hzx])
        · by_cases hzy : z = y
          · exact Or.inr (Or.inl (by rw [hzy]))
          · simp [wireConstUnder, σ_nn, assign2, hzx, hzy] at hwc'
      | gate j =>
        simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
        by_cases hj0 : j = 0
        · exact Or.inr (Or.inr (by rw [hj0]))
        · have := hmin_m j hw; simp [S', hwc'.2, hj0] at this
    have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
    have hdis := min_distinct_inputs hmin hm_lt
    have hL := hmem _ hl_lt hl_c (min_no_const_lhs hmin hm_lt)
    have hR := hmem _ hr_lt hr_c (min_no_const_rhs hmin hm_lt)
    rcases hL with h1' | h1' | h1' <;> rcases hR with h2' | h2' | h2'
    · exact hdis (by rw [h1', h2'])
    · rcases honly_x m hm_lt (Or.inl h1') with h | h
      · omega
      · rcases honly_y m hm_lt (Or.inr h2') with h' | h'
        · omega
        · exact hhne (h.symm.trans h')
    · rcases honly_x m hm_lt (Or.inl h1') with h | h
      · omega
      · exact h1_no0 (h ▸ Or.inr h2')
    · rcases honly_x m hm_lt (Or.inr h2') with h | h
      · omega
      · rcases honly_y m hm_lt (Or.inl h1') with h' | h'
        · omega
        · exact hhne (h.symm.trans h')
    · exact hdis (by rw [h1', h2'])
    · rcases honly_y m hm_lt (Or.inl h1') with h | h
      · omega
      · exact h2_no0 (h ▸ Or.inr h2')
    · rcases honly_x m hm_lt (Or.inr h2') with h | h
      · omega
      · exact h1_no0 (h ▸ Or.inl h1')
    · rcases honly_y m hm_lt (Or.inr h2') with h | h
      · omega
      · exact h2_no0 (h ▸ Or.inl h1')
    · exact hdis (by rw [h1', h2'])

theorem gate0_fo1_of_asym_zero_slack {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdx : DependsOn (restrictFn f y b) x)
    (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 2))
    (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
    (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5)) :
    ∃ (h1 s : Nat),
      0 < h1 ∧ h1 < C.size ∧ 0 < s ∧ s < C.size ∧ s ≠ h1 ∧
      fanout C (.var y) = 1 ∧ C.out.wire ≠ .var y ∧
      fanout C (.var x) = 2 ∧ (∀ j < C.size, (C.gate j).usesWire (.var x) → j = 0 ∨ j = h1) ∧
      ¬ (C.gate h1).usesWire (.gate 0) ∧
      fanout C (.gate 0) = 1 ∧ C.out.wire ≠ .gate 0 ∧ (C.gate s).usesWire (.gate 0) ∧
      constUnder C (assign2 x (!a) y (!b)) s = true := by
  have hy_ess : DependsOn f y := min_var_in_gate_essential hmin hpos h0y
  rcases fanout1_of_restrict_lb hmin hsz hy_ess hnc_ync hlb_ync
    with ⟨gy, hgy_lt, hfoy1, hno_oy, hgy_y, hgy_c⟩
  have hfox2_ge := gate0_fo_ge_two hmin hpos h0x h0y hc0y hdx
  rcases gate0_fo2_second_gate hmin hsz hpos h0x hc0x hfox2_ge hnc_xnc hlb_xnc
    with ⟨h1, hh10, hh1_lt, hfox2, h1x, hc1x, honly_x⟩
  have h1_no0 := no_h1_uses_gate0_of_fo_y1 hmin hsz hh10 hh1_lt hxy h0x h0y hc0x hc0y h1x hc1x hnc_ync hlb_ync
  have ⟨hfo0_eq1, _, honly_xc⟩ := zero_slack_x_ctrl_structure hmin hsz hpos hxy h0x h0y hc0x
    hh10 hh1_lt hfox2 h1x hc1x honly_x h1_no0 hnc_xc hlb_xc
  have h0_xc := evalGateConst_gate0_ctrl hmin hpos h0x hc0x
  have h0_nn := evalGateConst_gate0_nonctrl hmin hpos hxy h0x h0y hc0x hc0y
  have hcg0_xc : constUnder C (assign1 x a) 0 = true := (constUnder_iff C (assign1 x a) 0).mpr ⟨(C.gate 0).op.ctrlVal, h0_xc⟩
  have hno_out0 : C.out.wire ≠ .gate 0 :=
    constUnder_not_out hmin.2.1 (assign1 x a) (by rw [restrictPartial_assign1]; exact hnc_xc) hcg0_xc
  rcases min_gate_live hmin hpos with ho | ⟨s, hs0, hs_lt, hs_use0⟩
  · exact (hno_out0 ho).elim
  · have hs_ne_h1 : s ≠ h1 := fun h => h1_no0 (h ▸ hs_use0)
    have hnot_cs_xc : constUnder C (assign1 x a) s = false := by
      cases h : constUnder C (assign1 x a) s
      · rfl
      · rcases honly_xc s hs_lt h with h0 | hh <;> omega
    have hcs_nn : constUnder C (assign2 x (!a) y (!b)) s = true :=
      constUnder_flip_gate0 hmin.1 hs_lt hs_use0 h0_xc hnot_cs_xc h0_nn
    exact ⟨h1, s, hh10, hh1_lt, hs0, hs_lt, hs_ne_h1, hfoy1, hno_oy, hfox2, honly_x,
           h1_no0, hfo0_eq1, hno_out0, hs_use0, hcs_nn⟩

theorem firstGate_km11_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdx : DependsOn (restrictFn f y b) x)
    (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 2))
    (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
    (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5))
    (hnc_nn : NonConst (restrictFn (restrictFn f x (!a)) y (!b)))
    (hlb_nn : FcLB (restrictFn (restrictFn f x (!a)) y (!b)) (need - 4)) :
    False := by
  rcases gate0_fo1_of_asym_zero_slack hmin hsz hpos hxy h0x h0y hc0x hc0y hdx
      hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_xc hlb_xc
    with ⟨h1, s, _, _, hs0, hs_lt, _, hfoy1, _, hfox2, honly_x, h1_no0, _, _, _, hcs_nn⟩
  let σ_nn := assign2 x (!a) y (!b)
  have hnc_nn' : NonConst (restrictPartial f σ_nn) := by rw [restrictPartial_assign2 f hxy]; exact hnc_nn
  have hwc_nn := master_wire_count_lb hmin σ_nn hnc_nn' [x, y] (by simp [hxy])
    (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp [σ_nn, assign2, Ne.symm hxy])
    (by rw [restrictPartial_assign2 f hxy]; exact hlb_nn)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc_nn
  let S' : Nat → Bool := fun i => constUnder C σ_nn i && !(i == 0)
  have hS's : S' s = true := by simp [S', σ_nn, hcs_nn, beq_false_of_ne (Nat.ne_of_gt hs0)]
  rcases exists_min_true (countTrue_pos_of_true hs_lt hS's) with ⟨m, hm_lt, hS'm, hmin_m⟩
  have hcm : constUnder C σ_nn m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
  have hm0 : 0 < m := by
    have h2 := (Bool.and_eq_true _ _).mp hS'm |>.2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2; omega
  have hsum_slm := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ_nn u then slackUnder C σ_nn u else 0) hm_lt
  simp only [hcm, ite_true] at hsum_slm
  have hslm0 : slackUnder C σ_nn m = 0 := by omega
  have ⟨hl_c, hr_c⟩ : wireConstUnder C σ_nn (C.gate m).lhs.wire = true ∧
                      wireConstUnder C σ_nn (C.gate m).rhs.wire = true := by
    unfold slackUnder inConst at hslm0
    cases hl : wireConstUnder C σ_nn (C.gate m).lhs.wire <;>
    cases hr : wireConstUnder C σ_nn (C.gate m).rhs.wire <;> simp_all
  have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ_nn w = true → (∀ c, w ≠ .const c) →
      w = .var x ∨ w = .var y ∨ w = .gate 0 := by
    intro w hw hwc' hnc_w
    cases w with
    | const c => exact (hnc_w c rfl).elim
    | var z =>
      by_cases hzx : z = x
      · exact Or.inl (by rw [hzx])
      · by_cases hzy : z = y
        · exact Or.inr (Or.inl (by rw [hzy]))
        · simp [wireConstUnder, σ_nn, assign2, hzx, hzy] at hwc'
    | gate j =>
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
      by_cases hj0 : j = 0
      · exact Or.inr (Or.inr (by rw [hj0]))
      · have := hmin_m j hw; simp [S', hwc'.2, hj0] at this
  have honly_y0 : ∀ j < C.size, (C.gate j).usesWire (.var y) → j = 0 :=
    fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hpos hu h0y
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
  have hdis := min_distinct_inputs hmin hm_lt
  have hL := hmem _ hl_lt hl_c (min_no_const_lhs hmin hm_lt)
  have hR := hmem _ hr_lt hr_c (min_no_const_rhs hmin hm_lt)
  rcases hL with h1' | h1' | h1' <;> rcases hR with h2' | h2' | h2'
  · exact hdis (by rw [h1', h2'])
  · have := honly_y0 m hm_lt (Or.inr h2'); omega
  · rcases honly_x m hm_lt (Or.inl h1') with h | h
    · omega
    · exact h1_no0 (h ▸ Or.inr h2')
  · have := honly_y0 m hm_lt (Or.inl h1'); omega
  · exact hdis (by rw [h1', h2'])
  · have := honly_y0 m hm_lt (Or.inl h1'); omega
  · rcases honly_x m hm_lt (Or.inr h2') with h | h
    · omega
    · exact h1_no0 (h ▸ Or.inl h1')
  · have := honly_y0 m hm_lt (Or.inr h2'); omega
  · exact hdis (by rw [h1', h2'])

def assignList {α : Type} [DecidableEq α] : List (α × Bool) → (α → Option Bool)
  | [] => fun _ => none
  | (v, c) :: rest => fun z => if z = v then some c else assignList rest z

def restrictList {α : Type} [DecidableEq α] (f : BoolFn α) : List (α × Bool) → BoolFn α
  | [] => f
  | (v, c) :: rest => restrictList (restrictFn f v c) rest

theorem restrictList_eq_restrictPartial {α : Type} [DecidableEq α] (f : BoolFn α) :
    ∀ (L : List (α × Bool)), (L.map Prod.fst).Nodup →
      restrictList f L = restrictPartial f (assignList L) := by
  intro L
  induction L generalizing f with
  | nil => intro _; funext env; simp only [restrictList, restrictPartial, assignList]; congr 1
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    intro hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [restrictList]
    rw [ih (restrictFn f v c) hnd.2]
    funext env
    simp only [restrictPartial, restrictFn]
    congr 1; funext z
    by_cases hzv : z = v
    · subst hzv
      have hnot : assignList rest z = none := by
        have haux : ∀ (R : List (α × Bool)), z ∉ R.map Prod.fst → assignList R z = none := by
          intro R; induction R with
          | nil => intro _; rfl
          | cons q qs ihq =>
            intro hmem
            simp only [List.map_cons, List.mem_cons, not_or] at hmem
            simp [assignList, hmem.1, ihq hmem.2]
        exact haux rest hnd.1
      simp only [applyPartial, assignList, ite_true, update, hnot]
    · simp only [applyPartial, assignList, hzv, ite_false, update]

theorem assignList_some_of_mem {α : Type} [DecidableEq α] :
    ∀ {L : List (α × Bool)}, (L.map Prod.fst).Nodup →
      ∀ {v : α} {c : Bool}, (v, c) ∈ L → assignList L v = some c := by
  intro L; induction L with
  | nil => intro _ _ _ h; cases h
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro hnd v c hmem
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp [assignList]
    · have hvw : v ≠ w := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(v, c), htail, rfl⟩)
      simp [assignList, hvw, ih hnd.2 htail]

theorem not_dependsOn_of_not_reachesOutAvoiding {α : Type} [DecidableEq α] {C : Circuit α}
    (hwf : C.WellFormed) (σ : α → Option Bool) (U : Nat → Bool)
    {v : α} {g : Nat} (_hg : g < C.size)
    (honly_v : ∀ j < C.size, (C.gate j).usesWire (.var v) → j = g)
    (hno_ov : C.out.wire ≠ .var v)
    (hU_const : ∀ u < C.size, U u = true → u ≠ g → constUnder C σ u = true)
    (hnot_reach : ¬ ReachesOutAvoiding C U g) :
    ¬ DependsOn (restrictPartial C.eval σ) v := by
  rintro ⟨env, hne⟩
  let e0 := applyPartial σ (update env v false)
  let e1 := applyPartial σ (update env v true)
  have hvar_eq : ∀ z, z ≠ v → e0 z = e1 z := by
    intro z hzv; simp [e0, e1, applyPartial, update_other env hzv]
  have hconst_eq : ∀ u < C.size, constUnder C σ u = true → C.evalGate e0 u = C.evalGate e1 u := by
    intro u _ hcu
    rw [constUnder_iff] at hcu
    rcases hcu with ⟨b, hb⟩
    rw [hb (update env v false), hb (update env v true)]
  have hback : ∀ i < C.size, C.evalGate e0 i ≠ C.evalGate e1 i →
      ReachesOutAvoiding C U i → ReachesOutAvoiding C U g := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi hdiff hreach
      by_cases hig : i = g
      · rwa [hig] at hreach
      · have hUi : U i = false := by
          cases h : U i
          · rfl
          · exact (hdiff (hconst_eq i hi (hU_const i hi h hig))).elim
        have hno_vi : ¬ (C.gate i).usesWire (.var v) := fun hu => hig (honly_v i hi hu)
        have ⟨hl_lt, hr_lt⟩ := hwf.1 i hi
        have hstep_lit : ∀ (l : Lit α), l.wire.lt i → l.wire ≠ .var v →
            C.evalLit e0 l ≠ C.evalLit e1 l →
            ∃ j < i, l.wire = .gate j ∧ C.evalGate e0 j ≠ C.evalGate e1 j := by
          intro l hlt hnv hld
          cases hw : l.wire with
          | const _ => simp [Circuit.evalLit, Circuit.evalWire, hw] at hld
          | var z =>
            have hzv : z ≠ v := fun h => hnv (by rw [hw, h])
            simp [Circuit.evalLit, Circuit.evalWire, hw, hvar_eq z hzv] at hld
          | gate j =>
            rw [hw] at hlt
            refine ⟨j, hlt, rfl, fun heq => hld ?_⟩
            simp [Circuit.evalLit, Circuit.evalWire, hw, heq]
        have hpair_diff : C.evalLit e0 (C.gate i).lhs ≠ C.evalLit e1 (C.gate i).lhs ∨
                          C.evalLit e0 (C.gate i).rhs ≠ C.evalLit e1 (C.gate i).rhs := by
          by_cases hl : C.evalLit e0 (C.gate i).lhs = C.evalLit e1 (C.gate i).lhs
          · right; intro hr
            apply hdiff
            rw [Circuit.evalGate_eq hwf e0 hi, Circuit.evalGate_eq hwf e1 hi, hl, hr]
          · exact Or.inl hl
        rcases hpair_diff with hld | hrd
        · rcases hstep_lit _ hl_lt (fun h => hno_vi (Or.inl h)) hld with ⟨j, hji, hlj, hjd⟩
          exact ih j hji (Nat.lt_trans hji hi) hjd
            (ReachesOutAvoiding.step (Nat.lt_trans hji hi) hi hji (Or.inl hlj) hUi hreach)
        · rcases hstep_lit _ hr_lt (fun h => hno_vi (Or.inr h)) hrd with ⟨j, hji, hrj, hjd⟩
          exact ih j hji (Nat.lt_trans hji hi) hjd
            (ReachesOutAvoiding.step (Nat.lt_trans hji hi) hi hji (Or.inr hrj) hUi hreach)
  apply hnot_reach
  simp only [restrictPartial, Circuit.eval, Circuit.evalLit] at hne
  have hwf2 := hwf.2
  cases ho : C.out.wire with
  | const _ => simp [Circuit.evalWire, ho] at hne
  | var z =>
    have hzv : z ≠ v := fun h => hno_ov (by rw [ho, h])
    simp only [Circuit.evalWire, ho] at hne
    exact (hne (congrArg (fun b => xor b C.out.neg) (hvar_eq z hzv))).elim
  | gate m =>
    rw [ho] at hwf2
    have hmd : C.evalGate e0 m ≠ C.evalGate e1 m := fun heq => by
      simp only [Circuit.evalWire, ho] at hne
      exact hne (congrArg (fun b => xor b C.out.neg) heq)
    exact hback m hwf2 hmd (ReachesOutAvoiding.direct hwf2 ho)

theorem countTrue_mem_list {L : List Nat} {n : Nat}
    (hnd : L.Nodup) (hlt : ∀ g ∈ L, g < n) :
    countTrue (fun u => L.any (fun g => u == g)) n = L.length := by
  induction L with
  | nil =>
    have : (fun u : Nat => ([] : List Nat).any (fun g => u == g)) = fun _ => false := rfl
    rw [this]; clear this
    induction n with
    | zero => rfl
    | succ m ih => simp [countTrue, ih]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha_lt : a < n := hlt a (List.mem_cons_self ..)
    have hrest_lt : ∀ g ∈ rest, g < n := fun g hg => hlt g (List.mem_cons_of_mem a hg)
    have hsplit : countTrue (fun u => (a :: rest).any (fun g => u == g)) n =
                  countTrue (fun u => u == a) n + countTrue (fun u => rest.any (fun g => u == g)) n := by
      rw [← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_eq_countTrue, ← sumNat_add]
      have haux : ∀ t, sumNat (fun u => if (a :: rest).any (fun g => u == g) then 1 else 0) t =
                       sumNat (fun u => (if u == a then 1 else 0) + (if rest.any (fun g => u == g) then 1 else 0)) t := by
        intro t; induction t with
        | zero => rfl
        | succ m ihm =>
          simp only [sumNat, ihm]; congr 1
          by_cases hma : m = a
          · subst hma
            have hnot : rest.any (fun g => m == g) = false := by
              cases h : rest.any (fun g => m == g)
              · rfl
              · rcases List.any_eq_true.mp h with ⟨g, hg, hmg⟩
                rw [beq_iff_eq] at hmg; subst hmg; exact (hnd.1 hg).elim
            simp [hnot]
          · simp [beq_false_of_ne hma]
      exact haux n
    have h1 : countTrue (fun u => u == a) n = 1 := by
      have haux : ∀ t, countTrue (fun u => u == a) t = if a < t then 1 else 0 := by
        intro t; induction t with
        | zero => simp [countTrue]
        | succ m ihm =>
          simp only [countTrue, ihm]
          by_cases hma : m = a
          · subst hma; simp
          · simp [beq_false_of_ne hma]; split <;> split <;> omega
      rw [haux n]; simp [ha_lt]
    rw [hsplit, h1, ih hnd.2 hrest_lt, List.length_cons]; omega

theorem firstGate_km13_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (h0x : (C.gate 0).usesWire (.var x)) (h0y : (C.gate 0).usesWire (.var y))
    (hc0x : (C.gate 0).ctrlOfWire (.var x) = a) (hc0y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hdx : DependsOn (restrictFn f y b) x)
    (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 2))
    (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
    (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5))
    (U_pairs R_pairs : List (α × Bool))
    (hU_nd : (U_pairs.map Prod.fst).Nodup)
    (hy_mem : (y, b) ∈ U_pairs)
    (hU_f1 : ∀ p ∈ U_pairs, DependsOn f p.1 ∧ NonConst (restrictFn f p.1 (!p.2)) ∧
                             FcLB (restrictFn f p.1 (!p.2)) (need - 2))
    (hU_disj : ∀ p1 ∈ U_pairs, ∀ p2 ∈ U_pairs, p1.1 ≠ p2.1 → F1ShareKilled f need p1.1 p1.2 p2.1 p2.2)
    (hU_dep_y : ∀ p ∈ U_pairs, p.1 ≠ y → DependsOn (restrictFn f p.1 p.2) y)
    (hR_nd : (R_pairs.map Prod.fst).Nodup)
    (hR_sub : ∀ p ∈ R_pairs, p ∈ U_pairs ∧ p.1 ≠ y)
    (hR_dep : ∀ p ∈ R_pairs, DependsOn (restrictList f (U_pairs.filter (fun q => decide (q.1 ≠ p.1)))) p.1)
    (hnc_sig : NonConst (restrictList f U_pairs))
    (hlb_sig : FcLB (restrictList f U_pairs) (need - (U_pairs.length + R_pairs.length) - 1)) :
    False := by
  rcases gate0_fo1_of_asym_zero_slack hmin hsz hpos hxy h0x h0y hc0x hc0y hdx
      hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_xc hlb_xc
    with ⟨_, s, _, _, hs0, hs_lt, _, hfoy1, hno_oy, _, _, _, hfo0_eq1, hno_out0, hs_use0, _⟩
  have hg_ex : ∀ p : α × Bool, p ∈ U_pairs →
      ∃ g < C.size, fanout C (.var p.1) = 1 ∧ C.out.wire ≠ .var p.1 ∧
        (C.gate g).usesWire (.var p.1) ∧ (C.gate g).ctrlOfWire (.var p.1) = p.2 := by
    intro p hp
    rcases hU_f1 p hp with ⟨hd, hnc, hlb⟩
    exact fanout1_of_restrict_lb hmin hsz hd hnc hlb
  let gMap : α × Bool → Nat := fun p =>
    if h : p ∈ U_pairs then Classical.choose (hg_ex p h) else 0
  have hgMap_spec : ∀ p (hp : p ∈ U_pairs),
      gMap p < C.size ∧ fanout C (.var p.1) = 1 ∧ C.out.wire ≠ .var p.1 ∧
      (C.gate (gMap p)).usesWire (.var p.1) ∧ (C.gate (gMap p)).ctrlOfWire (.var p.1) = p.2 := by
    intro p hp; simp only [gMap, hp, dite_true]; exact Classical.choose_spec (hg_ex p hp)
  have hgMap_y : gMap (y, b) = 0 := by
    rcases hgMap_spec (y, b) hy_mem with ⟨hlt, hfo, _, huse, _⟩
    exact unique_consumer_of_fanout_le_one (by omega) hlt hpos huse h0y
  have hgMap_inj : ∀ p1 ∈ U_pairs, ∀ p2 ∈ U_pairs, p1.1 ≠ p2.1 → gMap p1 ≠ gMap p2 := by
    intro p1 h1 p2 h2 hne
    rcases hgMap_spec p1 h1 with ⟨hlt1, hfo1, hno1, huse1, hctrl1⟩
    rcases hgMap_spec p2 h2 with ⟨hlt2, hfo2, hno2, huse2, hctrl2⟩
    exact f1_pair_gates_ne hmin hsz hne hlt1 hlt2 hfo1 hno1 huse1 hctrl1 hfo2 hno2 huse2 hctrl2
      (hU_disj p1 h1 p2 h2 hne)
  let σ := assignList U_pairs
  have hsig_eq : restrictList f U_pairs = restrictPartial f σ :=
    restrictList_eq_restrictPartial f U_pairs hU_nd
  have hnc_sig' : NonConst (restrictPartial f σ) := hsig_eq ▸ hnc_sig
  have hlb_sig' : FcLB (restrictPartial f σ) (need - (U_pairs.length + R_pairs.length) - 1) :=
    hsig_eq ▸ hlb_sig
  let Ugates : List Nat := U_pairs.map gMap
  let Rgates : List Nat := R_pairs.map gMap
  have hUg_nd : Ugates.Nodup := by
    have haux : ∀ (L : List (α × Bool)), (∀ p ∈ L, p ∈ U_pairs) → (L.map Prod.fst).Nodup → (L.map gMap).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons p rest ih =>
        intro hsub hnd
        rw [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih (fun q hq => hsub q (List.mem_cons_of_mem p hq)) hnd.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
        have hqp : q.1 ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact hgMap_inj q (hsub q (List.mem_cons_of_mem p hq)) p (hsub p (List.mem_cons_self ..)) hqp heq
    exact haux U_pairs (fun _ h => h) hU_nd
  have hRg_nd : Rgates.Nodup := by
    have haux : ∀ (L : List (α × Bool)), (∀ p ∈ L, p ∈ U_pairs) → (L.map Prod.fst).Nodup → (L.map gMap).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons p rest ih =>
        intro hsub hnd
        rw [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih (fun q hq => hsub q (List.mem_cons_of_mem p hq)) hnd.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
        have hqp : q.1 ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact hgMap_inj q (hsub q (List.mem_cons_of_mem p hq)) p (hsub p (List.mem_cons_self ..)) hqp heq
    exact haux R_pairs (fun p hp => (hR_sub p hp).1) hR_nd
  let U : Nat → Bool := fun u => Ugates.any (fun g => u == g)
  let H : Nat → Bool := fun u => Rgates.any (fun g => u == g)
  have hU_cnt : countTrue U C.size = U_pairs.length := by
    have h := countTrue_mem_list hUg_nd (fun g hg => by
      rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact (hgMap_spec p hp).1)
    exact h.trans (List.length_map ..)
  have hH_cnt : countTrue H C.size = R_pairs.length := by
    have h := countTrue_mem_list hRg_nd (fun g hg => by
      rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; exact (hgMap_spec p (hR_sub p hp).1).1)
    exact h.trans (List.length_map ..)
  have hU_sub : ∀ u < C.size, U u = true → constUnder C σ u = true := by
    intro u _ hUu
    rcases List.any_eq_true.mp hUu with ⟨g, hg, hug⟩
    rw [beq_iff_eq] at hug; subst hug
    rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
    rcases hgMap_spec p hp with ⟨hlt, _, _, huse, hctrl⟩
    exact constUnder_of_ctrl_var hmin.1 σ hlt huse
      (by rw [show σ p.1 = some p.2 from assignList_some_of_mem hU_nd hp, hctrl])
  have hH_sub : ∀ u < C.size, H u = true → U u = true := by
    intro u _ hHu
    rcases List.any_eq_true.mp hHu with ⟨g, hg, hug⟩
    rw [beq_iff_eq] at hug; subst hug
    rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
    exact List.any_eq_true.mpr ⟨gMap p, List.mem_map.mpr ⟨p, (hR_sub p hp).1, rfl⟩, by simp⟩
  have hH_path : ∀ u < C.size, H u = true → ReachesOutAvoiding C U u := by
    intro u _ hHu
    rcases List.any_eq_true.mp hHu with ⟨g, hg, hug⟩
    rw [beq_iff_eq] at hug; subst hug
    rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
    have hpU : p ∈ U_pairs := (hR_sub p hp).1
    rcases hgMap_spec p hpU with ⟨hlt, hfo, hno_o, huse, _⟩
    apply Classical.byContradiction
    intro hnot
    let U_minus := U_pairs.filter (fun q => decide (q.1 ≠ p.1))
    have hUm_nd : (U_minus.map Prod.fst).Nodup := by
      have haux : ∀ (L : List (α × Bool)) (P : α × Bool → Bool),
          (L.map Prod.fst).Nodup → ((L.filter P).map Prod.fst).Nodup := by
        intro L P; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons q qs ihq =>
          intro hnd; rw [List.map_cons, List.nodup_cons] at hnd
          simp only [List.filter_cons]
          cases hPq : P q
          · simp only [Bool.false_eq_true, ite_false]; exact ihq hnd.2
          · simp only [ite_true, List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hnd.1 ?_, ihq hnd.2⟩
            rcases List.mem_map.mp hm with ⟨r, hr, hr1⟩
            exact List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, hr1⟩
      exact haux U_pairs _ hU_nd
    have hUm_const : ∀ u' < C.size, U u' = true → u' ≠ gMap p → constUnder C (assignList U_minus) u' = true := by
      intro u' _ hUu' hne
      rcases List.any_eq_true.mp hUu' with ⟨g', hg', hug'⟩
      rw [beq_iff_eq] at hug'; subst hug'
      rcases List.mem_map.mp hg' with ⟨q, hq, rfl⟩
      have hqp : q.1 ≠ p.1 := by
        intro heq
        have hqeq : q = p := by
          have haux : ∀ (L : List (α × Bool)), (L.map Prod.fst).Nodup →
              ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a = b := by
            intro L; induction L with
            | nil => intro _ _ h; cases h
            | cons r rs ihr =>
              intro hnd a ha b hb hab
              rw [List.map_cons, List.nodup_cons] at hnd
              rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
              · rfl
              · exact (hnd.1 (hab ▸ List.mem_map.mpr ⟨b, hbr, rfl⟩)).elim
              · exact (hnd.1 (hab.symm ▸ List.mem_map.mpr ⟨a, har, rfl⟩)).elim
              · exact ihr hnd.2 a har b hbr hab
          exact haux U_pairs hU_nd q hq p hpU heq
        exact hne (by rw [hqeq])
      have hqm : q ∈ U_minus := List.mem_filter.mpr ⟨hq, decide_eq_true hqp⟩
      rcases hgMap_spec q hq with ⟨hltq, _, _, huseq, hctrlq⟩
      exact constUnder_of_ctrl_var hmin.1 (assignList U_minus) hltq huseq
        (by rw [assignList_some_of_mem hUm_nd hqm, hctrlq])
    have hndep := not_dependsOn_of_not_reachesOutAvoiding hmin.1 (assignList U_minus) U hlt
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hlt hu huse) hno_o hUm_const hnot
    rw [hmin.2.1, ← restrictList_eq_restrictPartial f U_minus hUm_nd] at hndep
    exact hndep (hR_dep p hp)
  have hU0 : U 0 = true := by
    rw [← hgMap_y]
    exact List.any_eq_true.mpr ⟨gMap (y, b), List.mem_map.mpr ⟨(y, b), hy_mem, rfl⟩, by simp⟩
  have hH0 : H 0 = false := by
    cases h : H 0
    · rfl
    · rcases List.any_eq_true.mp h with ⟨g, hg, h0g⟩
      rw [beq_iff_eq] at h0g
      rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
      have hpy : p.1 ≠ y := (hR_sub p hp).2
      exact (hgMap_inj p (hR_sub p hp).1 (y, b) hy_mem hpy (h0g.symm.trans hgMap_y.symm)).elim
  cases hUs : U s
  · have huw := u_avoiding_wire_count hmin σ hnc_sig' U H hU_sub hH_sub hH_path
    have hdlb := deadUnder_lb hmin.1 hmin.2.1 σ hlb_sig'
    rw [hU_cnt, hH_cnt] at huw
    let S' : Nat → Bool := fun i => constUnder C σ i && !U i
    let Sstar : Nat → Bool := fun i => S' i && decide (ReachesOutAvoiding C U i)
    let Sdead : Nat → Bool := fun i => S' i && !decide (ReachesOutAvoiding C U i)
    let T : Nat → Bool := fun i => Sstar i || frontierUnder C σ i
    have huw' : U_pairs.length + R_pairs.length + countTrue Sdead C.size +
        sumNat (fun g => if U g && !H g then fanoutInto C T g else 0) C.size ≤
        countTrue (deadUnder C σ) C.size := huw
    have hplus1 : 1 ≤ countTrue Sdead C.size +
        sumNat (fun g => if U g && !H g then fanoutInto C T g else 0) C.size := by
      cases hcs : constUnder C σ s
      · have hfs : frontierUnder C σ s = true := by
          simp only [frontierUnder, hcs, Bool.not_false, Bool.true_and, Bool.or_eq_true]
          have h0c : constUnder C σ 0 = true := hU_sub 0 hpos hU0
          rcases hs_use0 with hl | hr
          · left; simp [hl, wireConstUnder, hpos, h0c]
          · right; simp [hr, wireConstUnder, hpos, h0c]
        have hTs : T s = true := by simp [T, hfs]
        have hslot : 1 ≤ (if T s then slotUses (C.gate s) (.gate 0) else 0) := by
          simp only [hTs, ite_true, slotUses]
          rcases hs_use0 with hl | hr
          · simp [hl]
          · simp [hr]
        have hfo0T : 1 ≤ fanoutInto C T 0 :=
          Nat.le_trans hslot (sumNat_ge_of_elem (f := fun v => if T v then slotUses (C.gate v) (.gate 0) else 0) hs_lt)
        have hsum0 := sumNat_ge_of_elem (f := fun g => if U g && !H g then fanoutInto C T g else 0) hpos
        simp only [hU0, hH0, Bool.not_false, Bool.and_true, ite_true] at hsum0
        omega
      · by_cases hrs : ReachesOutAvoiding C U s
        · have hTs : T s = true := by simp [T, Sstar, S', hcs, hUs, hrs]
          have hslot : 1 ≤ (if T s then slotUses (C.gate s) (.gate 0) else 0) := by
            simp only [hTs, ite_true, slotUses]
            rcases hs_use0 with hl | hr
            · simp [hl]
            · simp [hr]
          have hfo0T : 1 ≤ fanoutInto C T 0 :=
            Nat.le_trans hslot (sumNat_ge_of_elem (f := fun v => if T v then slotUses (C.gate v) (.gate 0) else 0) hs_lt)
          have hsum0 := sumNat_ge_of_elem (f := fun g => if U g && !H g then fanoutInto C T g else 0) hpos
          simp only [hU0, hH0, Bool.not_false, Bool.and_true, ite_true] at hsum0
          omega
        · have hSds : Sdead s = true := by simp [Sdead, S', hcs, hUs, hrs]
          have h1 := countTrue_pos_of_true hs_lt hSds
          omega
    omega
  · rcases List.any_eq_true.mp hUs with ⟨g, hg, hsg⟩
    rw [beq_iff_eq] at hsg; subst hsg
    rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
    have hqy : q.1 ≠ y := by
      intro heq
      have hqeq : q = (y, b) := by
        have haux : ∀ (L : List (α × Bool)), (L.map Prod.fst).Nodup →
            ∀ a ∈ L, ∀ c ∈ L, a.1 = c.1 → a = c := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons r rs ihr =>
            intro hnd a ha c hc hac
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hc with rfl | hcr
            · rfl
            · exact (hnd.1 (hac ▸ List.mem_map.mpr ⟨c, hcr, rfl⟩)).elim
            · exact (hnd.1 (hac.symm ▸ List.mem_map.mpr ⟨a, har, rfl⟩)).elim
            · exact ihr hnd.2 a har c hcr hac
        exact haux U_pairs hU_nd q hq (y, b) hy_mem heq
      rw [hqeq, hgMap_y] at hs0; omega
    rcases hgMap_spec q hq with ⟨hltq, _, _, huseq, hctrlq⟩
    have hcq : constUnder C (assign1 q.1 q.2) (gMap q) = true :=
      constUnder_of_ctrl_var hmin.1 (assign1 q.1 q.2) hltq huseq (by simp [assign1, hctrlq])
    have hnd := not_dependsOn_of_chain_const hmin.1 (assign1 q.1 q.2)
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hpos hu h0y) hno_oy
      (fun j hj hu => unique_consumer_of_fanout_le_one (by omega) hj hltq hu hs_use0) hno_out0 hcq
    rw [hmin.2.1, restrictPartial_assign1] at hnd
    exact hnd (hU_dep_y q hq hqy)

/-! ### Section 5: Extended `FirstGateKillExt` (`km1..km14`) and Computable CNF Wrappers -/

inductive FirstGateKillExt {α : Type} [DecidableEq α] (f : BoolFn α) (need : Nat)
    (x y : α) (a b : Bool) : Prop
  | base (h : FirstGateKill f need x y a b)
  | km10 (side : Bool)
         (hdx : DependsOn (restrictFn f y b) x) (hdy : DependsOn (restrictFn f x a) y)
         (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
         (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
         (hnc_nn : NonConst (restrictFn (restrictFn f x (!a)) y (!b)))
         (hlb_nn : FcLB (restrictFn (restrictFn f x (!a)) y (!b)) (need - 5))
         (hside : if side = false
                  then NonConst (restrictFn f x a) ∧ FcLB (restrictFn f x a) (need - 5)
                  else NonConst (restrictFn f y b) ∧ FcLB (restrictFn f y b) (need - 5))
  | km11 (hdx : DependsOn (restrictFn f y b) x)
         (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 2))
         (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
         (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5))
         (hnc_nn : NonConst (restrictFn (restrictFn f x (!a)) y (!b)))
         (hlb_nn : FcLB (restrictFn (restrictFn f x (!a)) y (!b)) (need - 4))
  | km12 (hdy : DependsOn (restrictFn f x a) y)
         (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 2))
         (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
         (hnc_yc : NonConst (restrictFn f y b)) (hlb_yc : FcLB (restrictFn f y b) (need - 5))
         (hnc_nn : NonConst (restrictFn (restrictFn f x (!a)) y (!b)))
         (hlb_nn : FcLB (restrictFn (restrictFn f x (!a)) y (!b)) (need - 4))
  | km13 (hdx : DependsOn (restrictFn f y b) x)
         (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 2))
         (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 3))
         (hnc_xc : NonConst (restrictFn f x a)) (hlb_xc : FcLB (restrictFn f x a) (need - 5))
         (U_pairs R_pairs : List (α × Bool))
         (hU_nd : (U_pairs.map Prod.fst).Nodup)
         (hy_mem : (y, b) ∈ U_pairs)
         (hU_f1 : ∀ p ∈ U_pairs, DependsOn f p.1 ∧ NonConst (restrictFn f p.1 (!p.2)) ∧
                                  FcLB (restrictFn f p.1 (!p.2)) (need - 2))
         (hU_disj : ∀ p1 ∈ U_pairs, ∀ p2 ∈ U_pairs, p1.1 ≠ p2.1 → F1ShareKilled f need p1.1 p1.2 p2.1 p2.2)
         (hU_dep_y : ∀ p ∈ U_pairs, p.1 ≠ y → DependsOn (restrictFn f p.1 p.2) y)
         (hR_nd : (R_pairs.map Prod.fst).Nodup)
         (hR_sub : ∀ p ∈ R_pairs, p ∈ U_pairs ∧ p.1 ≠ y)
         (hR_dep : ∀ p ∈ R_pairs, DependsOn (restrictList f (U_pairs.filter (fun q => decide (q.1 ≠ p.1)))) p.1)
         (hnc_sig : NonConst (restrictList f U_pairs))
         (hlb_sig : FcLB (restrictList f U_pairs) (need - (U_pairs.length + R_pairs.length) - 1))
  | km14 (hdy : DependsOn (restrictFn f x a) y)
         (hnc_xnc : NonConst (restrictFn f x (!a))) (hlb_xnc : FcLB (restrictFn f x (!a)) (need - 2))
         (hnc_ync : NonConst (restrictFn f y (!b))) (hlb_ync : FcLB (restrictFn f y (!b)) (need - 3))
         (hnc_yc : NonConst (restrictFn f y b)) (hlb_yc : FcLB (restrictFn f y b) (need - 5))
         (U_pairs R_pairs : List (α × Bool))
         (hU_nd : (U_pairs.map Prod.fst).Nodup)
         (hx_mem : (x, a) ∈ U_pairs)
         (hU_f1 : ∀ p ∈ U_pairs, DependsOn f p.1 ∧ NonConst (restrictFn f p.1 (!p.2)) ∧
                                  FcLB (restrictFn f p.1 (!p.2)) (need - 2))
         (hU_disj : ∀ p1 ∈ U_pairs, ∀ p2 ∈ U_pairs, p1.1 ≠ p2.1 → F1ShareKilled f need p1.1 p1.2 p2.1 p2.2)
         (hU_dep_x : ∀ p ∈ U_pairs, p.1 ≠ x → DependsOn (restrictFn f p.1 p.2) x)
         (hR_nd : (R_pairs.map Prod.fst).Nodup)
         (hR_sub : ∀ p ∈ R_pairs, p ∈ U_pairs ∧ p.1 ≠ x)
         (hR_dep : ∀ p ∈ R_pairs, DependsOn (restrictList f (U_pairs.filter (fun q => decide (q.1 ≠ p.1)))) p.1)
         (hnc_sig : NonConst (restrictList f U_pairs))
         (hlb_sig : FcLB (restrictList f U_pairs) (need - (U_pairs.length + R_pairs.length) - 1))

theorem firstGateKillExt_sound {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {need : Nat} (hsz : C.size < need) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a b : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a) (hctrl_y : (C.gate 0).ctrlOfWire (.var y) = b)
    (hkill : FirstGateKillExt f need x y a b) : False := by
  cases hkill with
  | base hk =>
    exact firstGateKill_sound hmin hsz hpos hxy huse_x huse_y hctrl_x hctrl_y hk
  | km10 side hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_nn hlb_nn hside =>
    cases side with
    | false =>
      simp only [ite_true] at hside
      exact firstGate_km10_sound hmin hsz hpos hxy huse_x huse_y hctrl_x hctrl_y
        hdx hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_nn hlb_nn hside.1 hside.2
    | true =>
      simp only [Bool.true_eq_false, ite_false] at hside
      rw [restrictFn_comm f hxy] at hnc_nn hlb_nn
      exact firstGate_km10_sound hmin hsz hpos (Ne.symm hxy) huse_y huse_x hctrl_y hctrl_x
        hdy hdx hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_nn hlb_nn hside.1 hside.2
  | km11 hdx hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_xc hlb_xc hnc_nn hlb_nn =>
    exact firstGate_km11_sound hmin hsz hpos hxy huse_x huse_y hctrl_x hctrl_y
      hdx hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_xc hlb_xc hnc_nn hlb_nn
  | km12 hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_yc hlb_yc hnc_nn hlb_nn =>
    rw [restrictFn_comm f hxy] at hnc_nn hlb_nn
    exact firstGate_km11_sound hmin hsz hpos (Ne.symm hxy) huse_y huse_x hctrl_y hctrl_x
      hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_yc hlb_yc hnc_nn hlb_nn
  | km13 hdx hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_xc hlb_xc U R hUnd hy hUf1 hUdisj hUdy hRnd hRsub hRdep hnc_s hlb_s =>
    exact firstGate_km13_sound hmin hsz hpos hxy huse_x huse_y hctrl_x hctrl_y
      hdx hnc_ync hlb_ync hnc_xnc hlb_xnc hnc_xc hlb_xc U R hUnd hy hUf1 hUdisj hUdy hRnd hRsub hRdep hnc_s hlb_s
  | km14 hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_yc hlb_yc U R hUnd hx hUf1 hUdisj hUdx hRnd hRsub hRdep hnc_s hlb_s =>
    exact firstGate_km13_sound hmin hsz hpos (Ne.symm hxy) huse_y huse_x hctrl_y hctrl_x
      hdy hnc_xnc hlb_xnc hnc_ync hlb_ync hnc_yc hlb_yc U R hUnd hx hUf1 hUdisj hUdx hRnd hRsub hRdep hnc_s hlb_s

theorem first_gate_ext_rule {α : Type} [DecidableEq α] {f : BoolFn α} {need : Nat}
    {vars : List α} (hvars : ∀ v, DependsOn f v → v ∈ vars)
    (hlen : 2 ≤ vars.length) (hnd : vars.Nodup) (hall_dep : ∀ v ∈ vars, DependsOn f v)
    (hkill : ∀ x ∈ vars, ∀ y ∈ vars, x ≠ y → ∀ a b : Bool,
               FirstGateKillExt f need x y a b ∨ FirstGateKillExt f need y x b a) :
    FcLB f need := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := by
    cases hC : C.size with
    | zero =>
      exfalso
      cases hv : vars with
      | nil => simp [hv] at hlen
      | cons v0 rest =>
        cases hr : rest with
        | nil => simp [hv, hr] at hlen
        | cons v1 _ =>
          have h01 : v0 ≠ v1 := by
            rw [hv, hr, List.nodup_cons] at hnd; intro h; exact hnd.1 (h ▸ List.mem_cons_self ..)
          have hd0 := hall_dep v0 (by rw [hv]; exact List.mem_cons_self ..)
          have hd1 := hall_dep v1 (by rw [hv, hr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hno_g : ∀ y, ∀ i < C.size, ¬ (C.gate i).usesWire (.var y) := fun _ i hi => by omega
          cases ho : C.out.wire with
          | const _ =>
            exact not_dependsOn_of_not_used hmin.1 (hno_g v0) (by rw [ho]; simp) (by rw [hmin.2.1]; exact hd0)
          | gate j =>
            have hwf2 := hmin.1.2; rw [ho, hC] at hwf2; exact Nat.not_lt_zero j hwf2
          | var z =>
            by_cases hz : z = v0
            · subst hz
              exact not_dependsOn_of_not_used hmin.1 (hno_g v1)
                (by rw [ho]; intro h; exact h01 (Wire.var.inj h)) (by rw [hmin.2.1]; exact hd1)
            · exact not_dependsOn_of_not_used hmin.1 (hno_g v0)
                (by rw [ho]; intro h; exact hz (Wire.var.inj h)) (by rw [hmin.2.1]; exact hd0)
    | succ _ => omega
  rcases min_gate0_vars hmin hpos with ⟨x, y, hxy, hxl, hyr⟩
  have hx_mem : x ∈ vars := hvars x (min_var_in_gate_essential hmin hpos (Or.inl hxl))
  have hy_mem : y ∈ vars := hvars y (min_var_in_gate_essential hmin hpos (Or.inr hyr))
  rcases hkill x hx_mem y hy_mem hxy ((C.gate 0).ctrlOfWire (.var x)) ((C.gate 0).ctrlOfWire (.var y)) with hk | hk
  · exact firstGateKillExt_sound hmin hsz hpos hxy (Or.inl hxl) (Or.inr hyr) rfl rfl hk
  · exact firstGateKillExt_sound hmin hsz hpos (Ne.symm hxy) (Or.inr hyr) (Or.inl hxl) rfl rfl hk

def AllPairsKilledExt (f : CNF) (need : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, ∀ a b : Bool, FirstGateKillExt (evalCNF f) need x y a b) ∧ AllPairsKilledExt f need xs

theorem allPairsKilledExt_sound (f : CNF) (need : Nat) :
    ∀ vs : List Nat, AllPairsKilledExt f need vs →
      ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ∀ a b : Bool,
        FirstGateKillExt (evalCNF f) need x y a b ∨ FirstGateKillExt (evalCNF f) need y x b a := by
  intro vs
  induction vs with
  | nil => intro _ _ hx; cases hx
  | cons v rest ih =>
    rintro ⟨hhead, htail⟩ x hx y hy hxy a b
    rcases List.mem_cons.mp hx with rfl | hxr
    · rcases List.mem_cons.mp hy with rfl | hyr
      · exact (hxy rfl).elim
      · exact Or.inl (hhead y hyr a b)
    · rcases List.mem_cons.mp hy with rfl | hyr
      · exact Or.inr (hhead x hxr b a)
      · exact ih htail x hxr y hyr hxy a b

theorem cnf_first_gate_ext {f : CNF} {need : Nat} {vs : List Nat}
    (hn : isNormCNF f = true) (hvs : essVars f = vs) (hlen : 2 ≤ vs.length)
    (hkill : AllPairsKilledExt f need vs) :
    FcLB (evalCNF f) need := by
  apply first_gate_ext_rule (vars := vs)
  · intro v hv; rw [← hvs]; exact (isNormCNF_dependsOn_iff hn v).mp hv
  · exact hlen
  · rw [← hvs]; exact essVars_nodup f
  · intro v hv; rw [← hvs] at hv; exact (isNormCNF_dependsOn_iff hn v).mpr hv
  · exact allPairsKilledExt_sound f need vs hkill

theorem fg_ext_base {f : CNF} {need x y : Nat} {a b : Bool}
    (h : FirstGateKill (evalCNF f) need x y a b) :
    FirstGateKillExt (evalCNF f) need x y a b :=
  FirstGateKillExt.base h

theorem fg_km10_s0 {f fxc fxnc fyc fync fnn : CNF} {need n1 n2 n3 n4 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnx : isNormCNF fxc = true) (hny : isNormCNF fyc = true)
    (hnxn : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hrnn : restrictCNF fxnc y (!b) = fnn)
    (hdx : cnfDependsOn fyc x = true) (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 3 ≤ n1) (hlb1 : FcLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fnn = true)  (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fnn) n3)
    (hnc4 : cnfNonConst fxc = true)  (hle4 : need - 5 ≤ n4) (hlb4 : FcLB (evalCNF fxc) n4) :
    FirstGateKillExt (evalCNF f) need x y a b := by
  have h1 := restrictFn_eq_evalCNF hn hrxc
  have h2 := restrictFn_eq_evalCNF hn hrxnc
  have h3 := restrictFn_eq_evalCNF hn hryc
  have h4 := restrictFn_eq_evalCNF hn hrync
  have h5 : restrictFn (restrictFn (evalCNF f) x (!a)) y (!b) = evalCNF fnn := by
    rw [h2]; exact restrictFn_eq_evalCNF hnxn hrnn
  have hdx' : DependsOn (restrictFn (evalCNF f) y b) x := by
    rw [h3]; exact (isNormCNF_dependsOn_iff hny x).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hny c hc).2) x).mp hdx)
  have hdy' : DependsOn (restrictFn (evalCNF f) x a) y := by
    rw [h1]; exact (isNormCNF_dependsOn_iff hnx y).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnx c hc).2) y).mp hdy)
  exact FirstGateKillExt.km10 false hdx' hdy'
    (h2 ▸ cnfNonConst_sound hnc1) (h2 ▸ fcLB_mono hlb1 hle1)
    (h4 ▸ cnfNonConst_sound hnc2) (h4 ▸ fcLB_mono hlb2 hle2)
    (h5 ▸ cnfNonConst_sound hnc3) (h5 ▸ fcLB_mono hlb3 hle3)
    ⟨h1 ▸ cnfNonConst_sound hnc4, h1 ▸ fcLB_mono hlb4 hle4⟩

theorem fg_km10_s1 {f fxc fxnc fyc fync fnn : CNF} {need n1 n2 n3 n4 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnx : isNormCNF fxc = true) (hny : isNormCNF fyc = true)
    (hnxn : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hrnn : restrictCNF fxnc y (!b) = fnn)
    (hdx : cnfDependsOn fyc x = true) (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 3 ≤ n1) (hlb1 : FcLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fnn = true)  (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fnn) n3)
    (hnc4 : cnfNonConst fyc = true)  (hle4 : need - 5 ≤ n4) (hlb4 : FcLB (evalCNF fyc) n4) :
    FirstGateKillExt (evalCNF f) need x y a b := by
  have h1 := restrictFn_eq_evalCNF hn hrxc
  have h2 := restrictFn_eq_evalCNF hn hrxnc
  have h3 := restrictFn_eq_evalCNF hn hryc
  have h4 := restrictFn_eq_evalCNF hn hrync
  have h5 : restrictFn (restrictFn (evalCNF f) x (!a)) y (!b) = evalCNF fnn := by
    rw [h2]; exact restrictFn_eq_evalCNF hnxn hrnn
  have hdx' : DependsOn (restrictFn (evalCNF f) y b) x := by
    rw [h3]; exact (isNormCNF_dependsOn_iff hny x).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hny c hc).2) x).mp hdx)
  have hdy' : DependsOn (restrictFn (evalCNF f) x a) y := by
    rw [h1]; exact (isNormCNF_dependsOn_iff hnx y).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnx c hc).2) y).mp hdy)
  exact FirstGateKillExt.km10 true hdx' hdy'
    (h2 ▸ cnfNonConst_sound hnc1) (h2 ▸ fcLB_mono hlb1 hle1)
    (h4 ▸ cnfNonConst_sound hnc2) (h4 ▸ fcLB_mono hlb2 hle2)
    (h5 ▸ cnfNonConst_sound hnc3) (h5 ▸ fcLB_mono hlb3 hle3)
    ⟨h3 ▸ cnfNonConst_sound hnc4, h3 ▸ fcLB_mono hlb4 hle4⟩

theorem fg_km11 {f fxc fxnc fyc fync fnn : CNF} {need n1 n2 n3 n4 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hny : isNormCNF fyc = true) (hnxn : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hrnn : restrictCNF fxnc y (!b) = fnn)
    (hdx : cnfDependsOn fyc x = true)
    (hnc1 : cnfNonConst fync = true) (hle1 : need - 2 ≤ n1) (hlb1 : FcLB (evalCNF fync) n1)
    (hnc2 : cnfNonConst fxnc = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fxnc) n2)
    (hnc3 : cnfNonConst fxc = true)  (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fxc) n3)
    (hnc4 : cnfNonConst fnn = true)  (hle4 : need - 4 ≤ n4) (hlb4 : FcLB (evalCNF fnn) n4) :
    FirstGateKillExt (evalCNF f) need x y a b := by
  have h1 := restrictFn_eq_evalCNF hn hrxc
  have h2 := restrictFn_eq_evalCNF hn hrxnc
  have h3 := restrictFn_eq_evalCNF hn hryc
  have h4 := restrictFn_eq_evalCNF hn hrync
  have h5 : restrictFn (restrictFn (evalCNF f) x (!a)) y (!b) = evalCNF fnn := by
    rw [h2]; exact restrictFn_eq_evalCNF hnxn hrnn
  have hdx' : DependsOn (restrictFn (evalCNF f) y b) x := by
    rw [h3]; exact (isNormCNF_dependsOn_iff hny x).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hny c hc).2) x).mp hdx)
  exact FirstGateKillExt.km11 hdx'
    (h4 ▸ cnfNonConst_sound hnc1) (h4 ▸ fcLB_mono hlb1 hle1)
    (h2 ▸ cnfNonConst_sound hnc2) (h2 ▸ fcLB_mono hlb2 hle2)
    (h1 ▸ cnfNonConst_sound hnc3) (h1 ▸ fcLB_mono hlb3 hle3)
    (h5 ▸ cnfNonConst_sound hnc4) (h5 ▸ fcLB_mono hlb4 hle4)

theorem fg_km12 {f fxc fxnc fyc fync fnn : CNF} {need n1 n2 n3 n4 x y : Nat} {a b : Bool}
    (hn : isNormCNF f = true) (hnx : isNormCNF fxc = true) (hnxn : isNormCNF fxnc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hrnn : restrictCNF fxnc y (!b) = fnn)
    (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 2 ≤ n1) (hlb1 : FcLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fyc = true)  (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fyc) n3)
    (hnc4 : cnfNonConst fnn = true)  (hle4 : need - 4 ≤ n4) (hlb4 : FcLB (evalCNF fnn) n4) :
    FirstGateKillExt (evalCNF f) need x y a b := by
  have h1 := restrictFn_eq_evalCNF hn hrxc
  have h2 := restrictFn_eq_evalCNF hn hrxnc
  have h3 := restrictFn_eq_evalCNF hn hryc
  have h4 := restrictFn_eq_evalCNF hn hrync
  have h5 : restrictFn (restrictFn (evalCNF f) x (!a)) y (!b) = evalCNF fnn := by
    rw [h2]; exact restrictFn_eq_evalCNF hnxn hrnn
  have hdy' : DependsOn (restrictFn (evalCNF f) x a) y := by
    rw [h1]; exact (isNormCNF_dependsOn_iff hnx y).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnx c hc).2) y).mp hdy)
  exact FirstGateKillExt.km12 hdy'
    (h2 ▸ cnfNonConst_sound hnc1) (h2 ▸ fcLB_mono hlb1 hle1)
    (h4 ▸ cnfNonConst_sound hnc2) (h4 ▸ fcLB_mono hlb2 hle2)
    (h3 ▸ cnfNonConst_sound hnc3) (h3 ▸ fcLB_mono hlb3 hle3)
    (h5 ▸ cnfNonConst_sound hnc4) (h5 ▸ fcLB_mono hlb4 hle4)

def restrictCNFList (f : CNF) : List (Nat × Bool) → CNF
  | [] => f
  | (v, c) :: rest => restrictCNFList (restrictCNF f v c) rest

theorem mem_filterSubsumed_subset : ∀ (cs kept : CNF) (k : Clause),
    k ∈ filterSubsumed cs kept → k ∈ cs ∨ k ∈ kept := by
  intro cs
  induction cs with
  | nil =>
    intro kept k hk
    simp only [filterSubsumed, List.mem_reverse] at hk
    exact Or.inr hk
  | cons c rest ih =>
    intro kept k hk
    simp only [filterSubsumed] at hk
    split at hk
    · rcases ih kept k hk with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
    · rcases ih (c :: kept) k hk with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h3

theorem restrictCNF_sorted {f : CNF} (hsorted : ∀ c ∈ f, isStrictlySorted c = true)
    (v : Nat) (val : Bool) :
    ∀ c ∈ restrictCNF f v val, isStrictlySorted c = true := by
  unfold restrictCNF
  cases val
  · simp only [Bool.false_eq_true, ite_false, normalizeCNF]
    split
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; rfl
    · intro c hc
      rcases mem_filterSubsumed_subset _ [] c hc with h1 | h2
      · rw [mem_sortClauses_iff] at h1
        rcases List.mem_map.mp h1 with ⟨c0, hc0, rfl⟩
        exact clauseErase_sorted (hsorted c0 hc0) v
      · cases h2
  · simp only [ite_true]
    intro c hc
    exact hsorted c (List.mem_filter.mp hc).1

theorem restrictCNFList_eval :
    ∀ (L : List (Nat × Bool)) (f : CNF), (∀ c ∈ f, isStrictlySorted c = true) →
      restrictList (evalCNF f) L = evalCNF (restrictCNFList f L) := by
  intro L
  induction L with
  | nil => intro f _; rfl
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    intro f hsorted
    have hsorted' := restrictCNF_sorted hsorted v c
    have heq : restrictFn (evalCNF f) v c = evalCNF (restrictCNF f v c) := by
      funext env; exact (evalCNF_restrictCNF hsorted v c env).symm
    simp only [restrictList, restrictCNFList, heq]
    exact ih (restrictCNF f v c) hsorted'

def checkNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && checkNodupNat xs

theorem nodup_of_checkNodupNat : ∀ L : List Nat, checkNodupNat L = true → L.Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [checkNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    exact ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at h; cases h.1), ih h.2⟩

def checkKm13Pure (f : CNF) (target : Nat) (tb : Bool) (U R : List (Nat × Bool)) : Bool :=
  checkNodupNat (U.map Prod.fst) &&
  U.contains (target, tb) &&
  checkNodupNat (R.map Prod.fst) &&
  R.all (fun p => U.contains p && (p.1 != target) &&
    let fm := restrictCNFList f (U.filter (fun q => q.1 != p.1))
    isNormCNF fm && cnfDependsOn fm p.1) &&
  U.all (fun p =>
    let fp := restrictCNF f p.1 p.2
    isNormCNF fp && ((p.1 == target) || cnfDependsOn fp target)) &&
  U.all (fun p1 => U.all (fun p2 =>
    (p1.1 == p2.1) ||
    let fc1 := restrictCNF f p1.1 p1.2
    let fc2 := restrictCNF f p2.1 p2.2
    cnfDependsOn fc1 p2.1 || cnfDependsOn fc2 p1.1 ||
    !(fc1.all (fun c => fc2.contains c) && fc2.all (fun c => fc1.contains c))))

theorem fg_km13 {f fxc fxnc fyc fync fsig : CNF} {need n1 n2 n3 nsig x y : Nat} {a b : Bool}
    {U R : List (Nat × Bool)}
    (hn : isNormCNF f = true) (hny : isNormCNF fyc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hdx : cnfDependsOn fyc x = true)
    (hnc1 : cnfNonConst fync = true) (hle1 : need - 2 ≤ n1) (hlb1 : FcLB (evalCNF fync) n1)
    (hnc2 : cnfNonConst fxnc = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fxnc) n2)
    (hnc3 : cnfNonConst fxc = true)  (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fxc) n3)
    (hpure : checkKm13Pure f y b U R = true)
    (hUf1 : ∀ p ∈ U, DependsOn (evalCNF f) p.1 ∧ NonConst (restrictFn (evalCNF f) p.1 (!p.2)) ∧
                     FcLB (restrictFn (evalCNF f) p.1 (!p.2)) (need - 2))
    (hrsig : restrictCNFList f U = fsig)
    (hnc_sig : cnfNonConst fsig = true)
    (hle_sig : need - (U.length + R.length) - 1 ≤ nsig)
    (hlb_sig : FcLB (evalCNF fsig) nsig) :
    FirstGateKillExt (evalCNF f) need x y a b := by
  simp only [checkKm13Pure, Bool.and_eq_true] at hpure
  rcases hpure with ⟨⟨⟨⟨⟨hUnd_b, hy_b⟩, hRnd_b⟩, hRall⟩, hUdep_b⟩, hUdisj_b⟩
  have hfsort : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  have hUnorm : ∀ p ∈ U, isNormCNF (restrictCNF f p.1 p.2) = true := by
    intro p hp
    have hdp := List.all_eq_true.mp hUdep_b p hp
    exact (Bool.and_eq_true _ _).mp hdp |>.1
  have h1 := restrictFn_eq_evalCNF hn hrxc
  have h2 := restrictFn_eq_evalCNF hn hrxnc
  have h3 := restrictFn_eq_evalCNF hn hryc
  have h4 := restrictFn_eq_evalCNF hn hrync
  have hdx' : DependsOn (restrictFn (evalCNF f) y b) x := by
    rw [h3]; exact (isNormCNF_dependsOn_iff hny x).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hny c hc).2) x).mp hdx)
  have hsig_eq : restrictList (evalCNF f) U = evalCNF fsig := by
    rw [← hrsig]; exact restrictCNFList_eval U f hfsort
  apply FirstGateKillExt.km13 hdx'
    (h4 ▸ cnfNonConst_sound hnc1) (h4 ▸ fcLB_mono hlb1 hle1)
    (h2 ▸ cnfNonConst_sound hnc2) (h2 ▸ fcLB_mono hlb2 hle2)
    (h1 ▸ cnfNonConst_sound hnc3) (h1 ▸ fcLB_mono hlb3 hle3)
    U R (nodup_of_checkNodupNat _ hUnd_b) (List.contains_iff_mem.mp hy_b) hUf1
  · intro p1 hp1 p2 hp2 hne
    have h12 := List.all_eq_true.mp (List.all_eq_true.mp hUdisj_b p1 hp1) p2 hp2
    simp only [beq_false_of_ne hne, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h12
    rcases h12 with (hd1 | hd2) | hneq
    · exact f1Share_dep1 hn (hUnorm p1 hp1) rfl hd1
    · exact f1Share_dep2 hn (hUnorm p2 hp2) rfl hd2
    · exact f1Share_neq hn (hUnorm p1 hp1) (hUnorm p2 hp2) rfl rfl hneq
  · intro p hp hpy
    have hdp := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hUdep_b p hp) |>.2
    simp only [beq_false_of_ne hpy, Bool.false_or] at hdp
    have hnp := hUnorm p hp
    rw [restrictFn_eq_evalCNF hn (rfl : restrictCNF f p.1 p.2 = restrictCNF f p.1 p.2)]
    exact (isNormCNF_dependsOn_iff hnp y).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnp c hc).2) y).mp hdp)
  · exact nodup_of_checkNodupNat _ hRnd_b
  · intro p hp
    have hRp := List.all_eq_true.mp hRall p hp
    simp only [Bool.and_eq_true] at hRp
    exact ⟨List.contains_iff_mem.mp hRp.1.1, bne_iff_ne.mp hRp.1.2⟩
  · intro p hp
    have hRp := List.all_eq_true.mp hRall p hp
    simp only [Bool.and_eq_true] at hRp
    have hfilt_eq : U.filter (fun q => decide (q.1 ≠ p.1)) = U.filter (fun q => q.1 != p.1) := by
      congr 1
    rw [hfilt_eq, restrictCNFList_eval _ f hfsort]
    have hnf := hRp.2.1
    exact (isNormCNF_dependsOn_iff hnf p.1).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnf c hc).2) p.1).mp hRp.2.2)
  · rw [hsig_eq]; exact cnfNonConst_sound hnc_sig
  · rw [hsig_eq]; exact fcLB_mono hlb_sig hle_sig

theorem fg_km14 {f fxc fxnc fyc fync fsig : CNF} {need n1 n2 n3 nsig x y : Nat} {a b : Bool}
    {U R : List (Nat × Bool)}
    (hn : isNormCNF f = true) (hnx : isNormCNF fxc = true)
    (hrxc : restrictCNF f x a = fxc) (hrxnc : restrictCNF f x (!a) = fxnc)
    (hryc : restrictCNF f y b = fyc) (hrync : restrictCNF f y (!b) = fync)
    (hdy : cnfDependsOn fxc y = true)
    (hnc1 : cnfNonConst fxnc = true) (hle1 : need - 2 ≤ n1) (hlb1 : FcLB (evalCNF fxnc) n1)
    (hnc2 : cnfNonConst fync = true) (hle2 : need - 3 ≤ n2) (hlb2 : FcLB (evalCNF fync) n2)
    (hnc3 : cnfNonConst fyc = true)  (hle3 : need - 5 ≤ n3) (hlb3 : FcLB (evalCNF fyc) n3)
    (hpure : checkKm13Pure f x a U R = true)
    (hUf1 : ∀ p ∈ U, DependsOn (evalCNF f) p.1 ∧ NonConst (restrictFn (evalCNF f) p.1 (!p.2)) ∧
                     FcLB (restrictFn (evalCNF f) p.1 (!p.2)) (need - 2))
    (hrsig : restrictCNFList f U = fsig)
    (hnc_sig : cnfNonConst fsig = true)
    (hle_sig : need - (U.length + R.length) - 1 ≤ nsig)
    (hlb_sig : FcLB (evalCNF fsig) nsig) :
    FirstGateKillExt (evalCNF f) need x y a b := by
  simp only [checkKm13Pure, Bool.and_eq_true] at hpure
  rcases hpure with ⟨⟨⟨⟨⟨hUnd_b, hx_b⟩, hRnd_b⟩, hRall⟩, hUdep_b⟩, hUdisj_b⟩
  have hfsort : ∀ c ∈ f, isStrictlySorted c = true := fun c hc => (isNormCNF_clauses hn c hc).2
  have hUnorm : ∀ p ∈ U, isNormCNF (restrictCNF f p.1 p.2) = true := by
    intro p hp
    have hdp := List.all_eq_true.mp hUdep_b p hp
    exact (Bool.and_eq_true _ _).mp hdp |>.1
  have h1 := restrictFn_eq_evalCNF hn hrxc
  have h2 := restrictFn_eq_evalCNF hn hrxnc
  have h3 := restrictFn_eq_evalCNF hn hryc
  have h4 := restrictFn_eq_evalCNF hn hrync
  have hdy' : DependsOn (restrictFn (evalCNF f) x a) y := by
    rw [h1]; exact (isNormCNF_dependsOn_iff hnx y).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnx c hc).2) y).mp hdy)
  have hsig_eq : restrictList (evalCNF f) U = evalCNF fsig := by
    rw [← hrsig]; exact restrictCNFList_eval U f hfsort
  apply FirstGateKillExt.km14 hdy'
    (h2 ▸ cnfNonConst_sound hnc1) (h2 ▸ fcLB_mono hlb1 hle1)
    (h4 ▸ cnfNonConst_sound hnc2) (h4 ▸ fcLB_mono hlb2 hle2)
    (h3 ▸ cnfNonConst_sound hnc3) (h3 ▸ fcLB_mono hlb3 hle3)
    U R (nodup_of_checkNodupNat _ hUnd_b) (List.contains_iff_mem.mp hx_b) hUf1
  · intro p1 hp1 p2 hp2 hne
    have h12 := List.all_eq_true.mp (List.all_eq_true.mp hUdisj_b p1 hp1) p2 hp2
    simp only [beq_false_of_ne hne, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h12
    rcases h12 with (hd1 | hd2) | hneq
    · exact f1Share_dep1 hn (hUnorm p1 hp1) rfl hd1
    · exact f1Share_dep2 hn (hUnorm p2 hp2) rfl hd2
    · exact f1Share_neq hn (hUnorm p1 hp1) (hUnorm p2 hp2) rfl rfl hneq
  · intro p hp hpx
    have hdp := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hUdep_b p hp) |>.2
    simp only [beq_false_of_ne hpx, Bool.false_or] at hdp
    have hnp := hUnorm p hp
    rw [restrictFn_eq_evalCNF hn (rfl : restrictCNF f p.1 p.2 = restrictCNF f p.1 p.2)]
    exact (isNormCNF_dependsOn_iff hnp x).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnp c hc).2) x).mp hdp)
  · exact nodup_of_checkNodupNat _ hRnd_b
  · intro p hp
    have hRp := List.all_eq_true.mp hRall p hp
    simp only [Bool.and_eq_true] at hRp
    exact ⟨List.contains_iff_mem.mp hRp.1.1, bne_iff_ne.mp hRp.1.2⟩
  · intro p hp
    have hRp := List.all_eq_true.mp hRall p hp
    simp only [Bool.and_eq_true] at hRp
    have hfilt_eq : U.filter (fun q => decide (q.1 ≠ p.1)) = U.filter (fun q => q.1 != p.1) := by
      congr 1
    rw [hfilt_eq, restrictCNFList_eval _ f hfsort]
    have hnf := hRp.2.1
    exact (isNormCNF_dependsOn_iff hnf p.1).mpr
      ((cnfDependsOn_iff_mem_essVars (fun c hc => (isNormCNF_clauses hnf c hc).2) p.1).mp hRp.2.2)
  · rw [hsig_eq]; exact cnfNonConst_sound hnc_sig
  · rw [hsig_eq]; exact fcLB_mono hlb_sig hle_sig

theorem f1Mem_of_cnf {f fn : CNF} {need nu v : Nat} {c : Bool}
    (hn : isNormCNF f = true) (hdep : cnfDependsOn f v = true)
    (hrn : restrictCNF f v (!c) = fn) (hnc : cnfNonConst fn = true)
    (hle : need - 2 ≤ nu) (hlb : FcLB (evalCNF fn) nu) :
    DependsOn (evalCNF f) v ∧ NonConst (restrictFn (evalCNF f) v (!c)) ∧
    FcLB (restrictFn (evalCNF f) v (!c)) (need - 2) := by
  have heq := restrictFn_eq_evalCNF hn hrn
  exact ⟨(isNormCNF_dependsOn_iff hn v).mpr
           ((cnfDependsOn_iff_mem_essVars (fun cl hcl => (isNormCNF_clauses hn cl hcl).2) v).mp hdep),
         heq ▸ cnfNonConst_sound hnc, heq ▸ fcLB_mono hlb hle⟩

end FcKernel


