import MonDuality

/-!
# Benaloh–Leichter (1988) Monotone-Formula Secret Sharing

Standalone Lean 4 formalization (`Init`/`Std` only, zero Mathlib, zero axioms) of recursive
additive secret sharing over `Fin q` driven by any monotone Boolean formula `F : MonFormula n`.

Proves the three flagship cryptographic theorems:
1. `benaloh_leichter_share_count`: total number of shares equals `F.leafCount`.
2. `benaloh_leichter_correct`: every qualified coalition `P` (`evalMonFormula F P = true`)
   reconstructs the exact secret `s` from its own share view alone.
3. `benaloh_leichter_private`: for every unqualified coalition `P` (`evalMonFormula F P = false`)
   and any two secrets `s1 s2 : Fin q`, the explicit computable randomness map
   `shiftRand F P s1 s2` is a bijection with two-sided inverse `shiftRand F P s2 s1`
   preserving the coalition's share view identically (combinatorial perfect Shannon privacy).
-/

/-! ## Modular Group Arithmetic on `Fin q` -/

/-- Addition modulo `q` on `Fin q`. -/
def finAdd {q : Nat} (a b : Fin q) : Fin q :=
  ⟨(a.val + b.val) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Subtraction modulo `q` on `Fin q`. -/
def finSub {q : Nat} (a b : Fin q) : Fin q :=
  ⟨(a.val + (q - b.val)) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

theorem finAdd_comm {q : Nat} (a b : Fin q) : finAdd a b = finAdd b a := by
  apply Fin.ext
  simp [finAdd, Nat.add_comm]

theorem finAdd_assoc {q : Nat} (a b c : Fin q) :
    finAdd (finAdd a b) c = finAdd a (finAdd b c) := by
  apply Fin.ext
  simp only [finAdd]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem finAdd_finSub_cancel {q : Nat} (a s : Fin q) :
    finAdd a (finSub s a) = s := by
  apply Fin.ext
  simp only [finAdd, finSub]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : a.val + (s.val + (q - a.val)) = s.val + q := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

theorem finSub_finAdd_cancel {q : Nat} (a b : Fin q) :
    finSub (finAdd a b) a = b := by
  apply Fin.ext
  simp only [finAdd, finSub]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : a.val + b.val + (q - a.val) = b.val + q := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

theorem finAdd_left_cancel {q : Nat} {a b c : Fin q}
    (h : finAdd a b = finAdd a c) : b = c := by
  have h' := congrArg (fun x => finSub x a) h
  simpa only [finSub_finAdd_cancel] using h'

theorem finSub_finAdd_finSub {q : Nat} (r0 s1 s2 : Fin q) :
    finSub s2 (finAdd r0 (finSub s2 s1)) = finSub s1 r0 := by
  apply finAdd_left_cancel (a := finAdd r0 (finSub s2 s1))
  rw [finAdd_finSub_cancel]
  calc
    s2 = finAdd s1 (finSub s2 s1) := (finAdd_finSub_cancel s1 s2).symm
    _ = finAdd (finSub s2 s1) s1 := finAdd_comm _ _
    _ = finAdd (finSub s2 s1) (finAdd r0 (finSub s1 r0)) := by rw [finAdd_finSub_cancel]
    _ = finAdd (finAdd (finSub s2 s1) r0) (finSub s1 r0) := (finAdd_assoc _ _ _).symm
    _ = finAdd (finAdd r0 (finSub s2 s1)) (finSub s1 r0) := by rw [finAdd_comm (finSub s2 s1) r0]

theorem finAdd_finSub_cancel_shift {q : Nat} (r0 s1 s2 : Fin q) :
    finAdd (finAdd r0 (finSub s2 s1)) (finSub s1 s2) = r0 := by
  apply finAdd_left_cancel (a := s1)
  calc
    finAdd s1 (finAdd (finAdd r0 (finSub s2 s1)) (finSub s1 s2))
      = finAdd (finAdd s1 (finAdd r0 (finSub s2 s1))) (finSub s1 s2) := (finAdd_assoc _ _ _).symm
    _ = finAdd (finAdd (finAdd s1 r0) (finSub s2 s1)) (finSub s1 s2) := by
          rw [finAdd_assoc s1 r0 (finSub s2 s1)]
    _ = finAdd (finAdd (finAdd r0 s1) (finSub s2 s1)) (finSub s1 s2) := by rw [finAdd_comm s1 r0]
    _ = finAdd (finAdd r0 (finAdd s1 (finSub s2 s1))) (finSub s1 s2) := by
          rw [finAdd_assoc r0 s1 (finSub s2 s1)]
    _ = finAdd (finAdd r0 s2) (finSub s1 s2) := by rw [finAdd_finSub_cancel]
    _ = finAdd r0 (finAdd s2 (finSub s1 s2)) := finAdd_assoc _ _ _
    _ = finAdd r0 s1 := by rw [finAdd_finSub_cancel]
    _ = finAdd s1 r0 := finAdd_comm _ _

/-! ## Randomness Vector Slicing Primitives -/

/-- Left slice of a randomness vector of length `a + b`. -/
def splitLeft {a b : Nat} {α : Type} (r : Fin (a + b) → α) : Fin a → α :=
  fun i => r ⟨i.val, by omega⟩

/-- Right slice of a randomness vector of length `a + b`. -/
def splitRight {a b : Nat} {α : Type} (r : Fin (a + b) → α) : Fin b → α :=
  fun j => r ⟨a + j.val, by omega⟩

/-- Concatenate two randomness vectors of lengths `a` and `b`. -/
def joinFin {a b : Nat} {α : Type} (r1 : Fin a → α) (r2 : Fin b → α) : Fin (a + b) → α :=
  fun k =>
    if h : k.val < a then r1 ⟨k.val, h⟩
    else r2 ⟨k.val - a, by omega⟩

@[simp] theorem splitLeft_joinFin {a b : Nat} {α : Type} (r1 : Fin a → α) (r2 : Fin b → α) :
    splitLeft (joinFin r1 r2) = r1 := by
  funext i
  simp [splitLeft, joinFin, i.isLt]

@[simp] theorem splitRight_joinFin {a b : Nat} {α : Type} (r1 : Fin a → α) (r2 : Fin b → α) :
    splitRight (joinFin r1 r2) = r2 := by
  funext j
  have hnot : ¬ (a + j.val < a) := by omega
  simp only [splitRight, joinFin, hnot, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

@[simp] theorem joinFin_split {a b : Nat} {α : Type} (r : Fin (a + b) → α) :
    joinFin (splitLeft r) (splitRight r) = r := by
  funext k
  simp only [joinFin, splitLeft, splitRight]
  split
  · rfl
  · next h =>
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Head coordinate of a randomness vector of length `k + 1`. -/
def headFin {k : Nat} {α : Type} (r : Fin (k + 1) → α) : α :=
  r ⟨0, Nat.zero_lt_succ k⟩

/-- Tail coordinates of a randomness vector of length `k + 1`. -/
def tailFin {k : Nat} {α : Type} (r : Fin (k + 1) → α) : Fin k → α :=
  fun i => r ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Prepend a single coordinate `x` to a randomness vector of length `k`. -/
def consFin {k : Nat} {α : Type} (x : α) (r : Fin k → α) : Fin (k + 1) → α :=
  fun i =>
    if h : i.val = 0 then x
    else r ⟨i.val - 1, by omega⟩

@[simp] theorem headFin_consFin {k : Nat} {α : Type} (x : α) (r : Fin k → α) :
    headFin (consFin x r) = x := rfl

@[simp] theorem tailFin_consFin {k : Nat} {α : Type} (x : α) (r : Fin k → α) :
    tailFin (consFin x r) = r := by
  funext i
  simp [tailFin, consFin]

@[simp] theorem consFin_head_tail {k : Nat} {α : Type} (r : Fin (k + 1) → α) :
    consFin (headFin r) (tailFin r) = r := by
  funext i
  simp only [consFin, headFin, tailFin]
  split
  · next h =>
    congr 1
    exact Fin.ext h.symm
  · next h =>
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-! ## Recursive Benaloh–Leichter Secret Sharing Scheme -/

/-- Exact number of `Fin q` randomness coordinates required by `F` (equals number of `AND` gates). -/
def randLen {n : Nat} : MonFormula n → Nat
  | .var _ => 0
  | .or F1 F2 => randLen F1 + randLen F2
  | .and F1 F2 => (randLen F1 + randLen F2) + 1

/-- Recursive Benaloh–Leichter (1988) share distribution over `Fin q`:
- `var i`: party `i` receives `(i, s)`;
- `or F1 F2`: secret `s` is shared independently in both subtrees using disjoint randomness slices;
- `and F1 F2`: splits `s` additively as `r0` (for `F1`) and `s - r0 (mod q)` (for `F2`). -/
def share {n q : Nat} : (F : MonFormula n) → Fin q → (Fin (randLen F) → Fin q) → List (Fin n × Fin q)
  | .var i, s, _ => [(i, s)]
  | .or F1 F2, s, r =>
    share F1 s (splitLeft r) ++ share F2 s (splitRight r)
  | .and F1 F2, s, r =>
    let r0 := headFin r
    let rest := tailFin r
    share F1 r0 (splitLeft rest) ++ share F2 (finSub s r0) (splitRight rest)

/-- Flagship Theorem 1: total shares emitted by `share F s r` equals `F.leafCount`. -/
theorem benaloh_leichter_share_count {n q : Nat} :
    (F : MonFormula n) → (s : Fin q) → (r : Fin (randLen F) → Fin q) →
    (share F s r).length = F.leafCount
  | .var _, _, _ => rfl
  | .or F1 F2, s, r => by
    simp only [share, List.length_append, MonFormula.leafCount]
    rw [benaloh_leichter_share_count F1 s (splitLeft r),
        benaloh_leichter_share_count F2 s (splitRight r)]
  | .and F1 F2, s, r => by
    simp only [share, List.length_append, MonFormula.leafCount]
    rw [benaloh_leichter_share_count F1 (headFin r) (splitLeft (tailFin r)),
        benaloh_leichter_share_count F2 (finSub s (headFin r)) (splitRight (tailFin r))]

/-- The coalition share view: ONLY the shares belonging to parties in subset `P` (`P i = true`). -/
def view {n q : Nat} (P : Fin n → Bool) (shares : List (Fin n × Fin q)) : List (Fin n × Fin q) :=
  shares.filter (fun p => P p.1)

theorem view_append {n q : Nat} (P : Fin n → Bool) (l1 l2 : List (Fin n × Fin q)) :
    view P (l1 ++ l2) = view P l1 ++ view P l2 :=
  List.filter_append l1 l2

/-- Number of leaves of `F` owned by parties in `P`. -/
def leafCountIn {n : Nat} : MonFormula n → (Fin n → Bool) → Nat
  | .var i, P => if P i then 1 else 0
  | .or F1 F2, P => leafCountIn F1 P + leafCountIn F2 P
  | .and F1 F2, P => leafCountIn F1 P + leafCountIn F2 P

theorem view_share_length {n q : Nat} :
    (F : MonFormula n) → (P : Fin n → Bool) → (s : Fin q) → (r : Fin (randLen F) → Fin q) →
    (view P (share F s r)).length = leafCountIn F P
  | .var i, P, s, _ => by
    cases h : P i <;> simp [view, share, leafCountIn, h]
  | .or F1 F2, P, s, r => by
    simp only [share, view_append, List.length_append, leafCountIn]
    rw [view_share_length F1 P s (splitLeft r), view_share_length F2 P s (splitRight r)]
  | .and F1 F2, P, s, r => by
    simp only [share, view_append, List.length_append, leafCountIn]
    rw [view_share_length F1 P (headFin r) (splitLeft (tailFin r)),
        view_share_length F2 P (finSub s (headFin r)) (splitRight (tailFin r))]

/-- Reconstruct secret directly from a coalition `P`'s filtered share view `v`. -/
def reconstructFromView {n q : Nat} :
    (F : MonFormula n) → (P : Fin n → Bool) → List (Fin n × Fin q) → Option (Fin q)
  | .var i, P, v =>
    if P i then
      match v with
      | (_, s) :: _ => some s
      | [] => none
    else
      none
  | .or F1 F2, P, v =>
    let k1 := leafCountIn F1 P
    match reconstructFromView F1 P (v.take k1) with
    | some s => some s
    | none => reconstructFromView F2 P (v.drop k1)
  | .and F1 F2, P, v =>
    let k1 := leafCountIn F1 P
    match reconstructFromView F1 P (v.take k1), reconstructFromView F2 P (v.drop k1) with
    | some s1, some s2 => some (finAdd s1 s2)
    | _, _ => none

/-- Reconstruct secret from shares using ONLY the shares held by parties in `P` (`view P shares`). -/
def reconstruct {n q : Nat} (F : MonFormula n) (P : Fin n → Bool)
    (shares : List (Fin n × Fin q)) : Option (Fin q) :=
  reconstructFromView F P (view P shares)

/-- Reconstruction depends strictly on coalition `P`'s filtered view (zero access to non-member shares). -/
theorem reconstruct_depends_only_on_view {n q : Nat} (F : MonFormula n) (P : Fin n → Bool)
    {shares1 shares2 : List (Fin n × Fin q)} (hView : view P shares1 = view P shares2) :
    reconstruct F P shares1 = reconstruct F P shares2 := by
  simp only [reconstruct, hView]

theorem reconstructFromView_none_of_false {n q : Nat} :
    (F : MonFormula n) → (P : Fin n → Bool) → (v : List (Fin n × Fin q)) →
    evalMonFormula F P = false → reconstructFromView F P v = none
  | .var i, P, _, hFalse => by
    simp only [evalMonFormula] at hFalse
    simp [reconstructFromView, hFalse]
  | .or F1 F2, P, v, hFalse => by
    simp only [evalMonFormula, Bool.or_eq_false_iff] at hFalse
    simp only [reconstructFromView,
      reconstructFromView_none_of_false F1 P (v.take (leafCountIn F1 P)) hFalse.1,
      reconstructFromView_none_of_false F2 P (v.drop (leafCountIn F1 P)) hFalse.2]
  | .and F1 F2, P, v, hFalse => by
    simp only [evalMonFormula, Bool.and_eq_false_iff] at hFalse
    cases hFalse with
    | inl h1 =>
      simp only [reconstructFromView,
        reconstructFromView_none_of_false F1 P (v.take (leafCountIn F1 P)) h1]
    | inr h2 =>
      simp only [reconstructFromView,
        reconstructFromView_none_of_false F2 P (v.drop (leafCountIn F1 P)) h2]
      cases reconstructFromView F1 P (v.take (leafCountIn F1 P)) <;> rfl

theorem reconstruct_unqualified_none {n q : Nat} (F : MonFormula n) (P : Fin n → Bool)
    (shares : List (Fin n × Fin q)) (hUnqual : evalMonFormula F P = false) :
    reconstruct F P shares = none :=
  reconstructFromView_none_of_false F P (view P shares) hUnqual

private theorem take_append_exact {α : Type} (l1 l2 : List α) {k : Nat} (hk : l1.length = k) :
    (l1 ++ l2).take k = l1 := by
  subst hk
  simp

private theorem drop_append_exact {α : Type} (l1 l2 : List α) {k : Nat} (hk : l1.length = k) :
    (l1 ++ l2).drop k = l2 := by
  subst hk
  simp

/-- Flagship Theorem 2 (Correctness): any qualified coalition `P` (`evalMonFormula F P = true`)
reconstructs the exact secret `s` from its own shares `view P (share F s r)`. -/
theorem benaloh_leichter_correct {n q : Nat} :
    (F : MonFormula n) → (P : Fin n → Bool) → (s : Fin q) → (r : Fin (randLen F) → Fin q) →
    evalMonFormula F P = true → reconstruct F P (share F s r) = some s
  | .var i, P, s, _, hQual => by
    simp only [evalMonFormula] at hQual
    simp [reconstruct, reconstructFromView, view, share, hQual]
  | .or F1 F2, P, s, r, hQual => by
    simp only [evalMonFormula, Bool.or_eq_true] at hQual
    simp only [reconstruct, share, view_append, reconstructFromView]
    have hLen1 : (view P (share F1 s (splitLeft r))).length = leafCountIn F1 P :=
      view_share_length F1 P s (splitLeft r)
    rw [take_append_exact _ _ hLen1, drop_append_exact _ _ hLen1]
    cases h1 : evalMonFormula F1 P
    · have h2 : evalMonFormula F2 P = true := by
        cases hQual with
        | inl h => exact absurd h (by simp [h1])
        | inr h => exact h
      rw [reconstructFromView_none_of_false F1 P _ h1]
      exact benaloh_leichter_correct F2 P s (splitRight r) h2
    · have ih1 : reconstructFromView F1 P (view P (share F1 s (splitLeft r))) = some s :=
        benaloh_leichter_correct F1 P s (splitLeft r) h1
      rw [ih1]
  | .and F1 F2, P, s, r, hQual => by
    simp only [evalMonFormula, Bool.and_eq_true] at hQual
    simp only [reconstruct, share, view_append, reconstructFromView]
    have hLen1 : (view P (share F1 (headFin r) (splitLeft (tailFin r)))).length = leafCountIn F1 P :=
      view_share_length F1 P (headFin r) (splitLeft (tailFin r))
    rw [take_append_exact _ _ hLen1, drop_append_exact _ _ hLen1]
    have ih1 := benaloh_leichter_correct F1 P (headFin r) (splitLeft (tailFin r)) hQual.1
    have ih2 := benaloh_leichter_correct F2 P (finSub s (headFin r)) (splitRight (tailFin r)) hQual.2
    simp only [reconstruct] at ih1 ih2
    rw [ih1, ih2]
    dsimp only
    rw [finAdd_finSub_cancel]

/-! ## Combinatorial Perfect Privacy via Explicit Randomness Bijection -/

/-- Explicit computable bijection `shiftRand F P s1 s2` on the randomness space `Fin (randLen F) → Fin q`.
When `evalMonFormula F P = false`, this maps any randomness `r` under secret `s1` to a randomness `r'`
under secret `s2` producing the EXACT same coalition view for `P`, with exact two-sided inverse
`shiftRand F P s2 s1`. -/
def shiftRand {n q : Nat} : (F : MonFormula n) → (P : Fin n → Bool) → Fin q → Fin q →
    (Fin (randLen F) → Fin q) → (Fin (randLen F) → Fin q)
  | .var _, _, _, _, r => r
  | .or F1 F2, P, s1, s2, r =>
    joinFin (shiftRand F1 P s1 s2 (splitLeft r))
            (shiftRand F2 P s1 s2 (splitRight r))
  | .and F1 F2, P, s1, s2, r =>
    let r0 := headFin r
    let rest := tailFin r
    let r1 := splitLeft rest
    let r2 := splitRight rest
    match evalMonFormula F1 P with
    | false =>
      let r0' := finAdd r0 (finSub s2 s1)
      consFin r0' (joinFin (shiftRand F1 P r0 r0' r1) r2)
    | true =>
      consFin r0 (joinFin r1 (shiftRand F2 P (finSub s1 r0) (finSub s2 r0) r2))

/-- For any unqualified coalition `P`, `shiftRand F P s1 s2` preserves `P`'s share view identically
when changing the secret from `s1` to `s2`. -/
theorem shiftRand_view {n q : Nat} :
    (F : MonFormula n) → (P : Fin n → Bool) →
    evalMonFormula F P = false → (s1 s2 : Fin q) → (r : Fin (randLen F) → Fin q) →
    view P (share F s2 (shiftRand F P s1 s2 r)) = view P (share F s1 r)
  | .var i, P, hUnqual, s1, s2, _ => by
    simp only [evalMonFormula] at hUnqual
    simp [share, view, hUnqual]
  | .or F1 F2, P, hUnqual, s1, s2, r => by
    simp only [evalMonFormula, Bool.or_eq_false_iff] at hUnqual
    simp only [shiftRand, share, view_append, splitLeft_joinFin, splitRight_joinFin]
    rw [shiftRand_view F1 P hUnqual.1 s1 s2 (splitLeft r),
        shiftRand_view F2 P hUnqual.2 s1 s2 (splitRight r)]
  | .and F1 F2, P, hUnqual, s1, s2, r => by
    simp only [evalMonFormula, Bool.and_eq_false_iff] at hUnqual
    cases h1 : evalMonFormula F1 P
    · simp only [shiftRand, h1, share, view_append,
        headFin_consFin, tailFin_consFin, splitLeft_joinFin, splitRight_joinFin]
      rw [shiftRand_view F1 P h1 (headFin r) (finAdd (headFin r) (finSub s2 s1)) (splitLeft (tailFin r))]
      rw [finSub_finAdd_finSub]
    · have h2 : evalMonFormula F2 P = false := by
        cases hUnqual with
        | inl h => exact absurd h (by simp [h1])
        | inr h => exact h
      simp only [shiftRand, h1, share, view_append,
        headFin_consFin, tailFin_consFin, splitLeft_joinFin, splitRight_joinFin]
      rw [shiftRand_view F2 P h2 (finSub s1 (headFin r)) (finSub s2 (headFin r)) (splitRight (tailFin r))]

/-- Left-inverse property of `shiftRand`: `shiftRand F P s2 s1 ∘ shiftRand F P s1 s2 = id`. -/
theorem shiftRand_left_inv {n q : Nat} :
    (F : MonFormula n) → (P : Fin n → Bool) →
    evalMonFormula F P = false → (s1 s2 : Fin q) → (r : Fin (randLen F) → Fin q) →
    shiftRand F P s2 s1 (shiftRand F P s1 s2 r) = r
  | .var _, _, _, _, _, _ => rfl
  | .or F1 F2, P, hUnqual, s1, s2, r => by
    simp only [evalMonFormula, Bool.or_eq_false_iff] at hUnqual
    simp only [shiftRand, splitLeft_joinFin, splitRight_joinFin]
    rw [shiftRand_left_inv F1 P hUnqual.1 s1 s2 (splitLeft r),
        shiftRand_left_inv F2 P hUnqual.2 s1 s2 (splitRight r)]
    exact joinFin_split r
  | .and F1 F2, P, hUnqual, s1, s2, r => by
    simp only [evalMonFormula, Bool.and_eq_false_iff] at hUnqual
    cases h1 : evalMonFormula F1 P
    · simp only [shiftRand, h1,
        headFin_consFin, tailFin_consFin, splitLeft_joinFin, splitRight_joinFin]
      rw [finAdd_finSub_cancel_shift]
      rw [shiftRand_left_inv F1 P h1 (headFin r) (finAdd (headFin r) (finSub s2 s1)) (splitLeft (tailFin r))]
      rw [joinFin_split]
      exact consFin_head_tail r
    · have h2 : evalMonFormula F2 P = false := by
        cases hUnqual with
        | inl h => exact absurd h (by simp [h1])
        | inr h => exact h
      simp only [shiftRand, h1,
        headFin_consFin, tailFin_consFin, splitLeft_joinFin, splitRight_joinFin]
      rw [shiftRand_left_inv F2 P h2 (finSub s1 (headFin r)) (finSub s2 (headFin r)) (splitRight (tailFin r))]
      rw [joinFin_split]
      exact consFin_head_tail r

/-- Right-inverse property of `shiftRand`: `shiftRand F P s1 s2 ∘ shiftRand F P s2 s1 = id`. -/
theorem shiftRand_right_inv {n q : Nat} (F : MonFormula n) (P : Fin n → Bool)
    (hUnqual : evalMonFormula F P = false) (s1 s2 : Fin q) (r : Fin (randLen F) → Fin q) :
    shiftRand F P s1 s2 (shiftRand F P s2 s1 r) = r :=
  shiftRand_left_inv F P hUnqual s2 s1 r

/-- Flagship Theorem 3 (Combinatorial Perfect Privacy): for EVERY unqualified coalition `P`
(`evalMonFormula F P = false`) and ANY two secrets `s1 s2 : Fin q`, the explicit computable map
`shiftRand F P s1 s2` is a bijection on `Fin (randLen F) → Fin q` with two-sided inverse
`shiftRand F P s2 s1` such that `P`'s view under `(s2, shiftRand F P s1 s2 r)` equals `P`'s view
under `(s1, r)` identically. Consequently, every possible coalition view has the exact same
preimage cardinality under `s1` and `s2` (perfect information-theoretic Shannon privacy). -/
theorem benaloh_leichter_private {n q : Nat} (F : MonFormula n) (P : Fin n → Bool)
    (hUnqual : evalMonFormula F P = false) (s1 s2 : Fin q) :
    (∀ r, view P (share F s2 (shiftRand F P s1 s2 r)) = view P (share F s1 r)) ∧
    (∀ r, shiftRand F P s2 s1 (shiftRand F P s1 s2 r) = r) ∧
    (∀ r, shiftRand F P s1 s2 (shiftRand F P s2 s1 r) = r) :=
  ⟨shiftRand_view F P hUnqual s1 s2,
   shiftRand_left_inv F P hUnqual s1 s2,
   shiftRand_right_inv F P hUnqual s1 s2⟩

/-- Bridge from monotone circuit lower bounds to Benaloh–Leichter total share lower bounds:
any `MonLB f k` guarantees every Benaloh–Leichter formula realizing `f` (or `dualFn f`)
distributes at least `k + 1` shares. -/
theorem benaloh_leichter_shares_ge_monLB_plus_one {n q : Nat} {f : (Fin n → Bool) → Bool} {k : Nat}
    (hLB : MonLB f k) (F : MonFormula n) (hComp : ComputesMonFormula F f)
    (s : Fin q) (r : Fin (randLen F) → Fin q) :
    k + 1 ≤ (share F s r).length := by
  rw [benaloh_leichter_share_count]
  exact monFormula_leaves_ge_monCircuit_plus_one hLB F hComp

theorem benaloh_leichter_dual_shares_ge_monLB_plus_one {n q : Nat} {f : (Fin n → Bool) → Bool} {k : Nat}
    (hLB : MonLB f k) (F : MonFormula n) (hComp : ComputesMonFormula F (dualFn f))
    (s : Fin q) (r : Fin (randLen F) → Fin q) :
    k + 1 ≤ (share F s r).length := by
  rw [benaloh_leichter_share_count]
  exact monFormula_dual_leaves_ge_monCircuit_plus_one hLB F hComp
