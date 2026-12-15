import MatmulF2

/-!
# Exact Lower Bound for 2×2 Matrix Multiplication over 𝔽₂ (`R_{𝔽₂}(2,2,2) = 7`)

Proves `matmul_rank_2x2_ge_7 : ∀ r, HasMatmulRankLe 2 r → 7 ≤ r` and combines it with
Strassen's upper bound (`matmul_rank_2x2_le_7`) to establish the exact bilinear rank
`matmul_rank_2x2_exact : HasMatmulRankLe 2 7 ∧ ∀ r, HasMatmulRankLe 2 r → 7 ≤ r`.

Pure Lean 4 (`Init` only, zero Mathlib, zero `sorry`, zero `native_decide`).

## Proof Overview

Given any rank-`r` bilinear scheme `S` computing `2×2` matrix multiplication over `𝔽₂`,
we split on whether some `A`-functional matrix `(S t).U` is invertible (`det2 = true`):

- **Case 2 (`∃ t₀, det2 (S t₀).U = true`)**:
  Let `M = ((S t₀).U⁻¹)ᵀ` and consider the three traceless invertible matrices
  `X₂ = [[1,1],[0,1]]`, `X₃ = [[1,0],[1,1]]`, `X₄ = [[0,1],[1,0]]`, which satisfy
  `X₂ + X₃ + X₄ = 0`. Setting `A_k = M · X_k`:
  1. Each `A_k` is invertible, so `B ↦ A_k · B` is injective on the 16-element space `Mat 2`;
     by finite pigeonhole (`16 ≤ 2^k`), at least 4 terms of `S` are active on `A_k`.
  2. Term `t₀` vanishes on all three `A_k` (since `<U₀, M · X_k> = tr(X_k) = 0`).
  3. Every other term `t ≠ t₀` satisfies `<U_t, A₂> ⊕ <U_t, A₃> ⊕ <U_t, A₄> = 0`,
     hence is active on at most 2 of `{A₂, A₃, A₄}`.
  Double counting gives `12 ≤ 2 · (r - 1)`, hence `7 ≤ r`.

- **Case 1 (`∀ t, det2 (S t).U = false`, every `(S t).U` has matrix rank `≤ 1`)**:
  Restrict `A` to rank-1 matrices `v · yᵀ` for each of the three nonzero vectors
  `v₁ = (0,1)`, `v₂ = (1,0)`, `v₃ = (1,1)` in `𝔽₂²`.
  1. For each `v_i`, `B ↦ (y ↦ (v_i · yᵀ) · B)` is injective on `Mat 2`, so at least 4 terms
     of `S` are active on `{v_i · yᵀ}`.
  2. Every rank-`≤ 1` matrix `U` vanishes on at least one of `{v₁, v₂, v₃}`, so each term
     is active on at most 2 of the three slices.
  Double counting gives `12 ≤ 2 · r`, hence `6 ≤ r`.
  If `r = 6`, equality forces each slice to have *exactly* 4 active terms and every term `t`
  to be active in *exactly* 2 of the 3 slices. For a slice with 4 active terms, the map
  `B ↦ (<V_t, B>)_{t active}` is a bijection `Mat 2 → {0,1}⁴`, allowing us to isolate each
  active term `t` and force `W_t` to lie in the row-space image of `v_i`. Belonging to two
  distinct slices forces `W_t = 0` for every `t : Fin 6`, contradicting `I₂ · I₂ = I₂ ≠ 0`.
-/

namespace StrassenExact

open MatmulF2

/-! ## Finite List Pigeonhole & Surjectivity -/

def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: removeFirst a xs

theorem length_removeFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (removeFirst a l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
    unfold removeFirst
    by_cases hx : x = a
    · simp [hx]
    · simp only [hx, ↓reduceIte, List.length_cons]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ hm => exact hm
      have ih := length_removeFirst_of_mem a xs hmem
      omega

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α) {x : α}, x ∈ l → x ≠ a → x ∈ removeFirst a l
  | [], _, h, _ => by cases h
  | y :: ys, x, h, hne => by
    unfold removeFirst
    by_cases hy : y = a
    · simp only [hy, ↓reduceIte]
      cases h with
      | head => exact absurd hy hne
      | tail _ hm => exact hm
    · simp only [hy, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_removeFirst_of_ne a ys hm hne)

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    have hcons := List.pairwise_cons.mp hnd
    have ha_notin : a ∉ as := fun hm => hcons.1 a hm rfl
    have has_nd : as.Nodup := hcons.2
    have ha_in : a ∈ l₂ := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ as → x ∈ removeFirst a l₂ := fun x hx =>
      mem_removeFirst_of_ne a l₂ (hsub x (List.Mem.tail _ hx))
        (fun heq => ha_notin (heq ▸ hx))
    have ih := nodup_length_le as (removeFirst a l₂) has_nd hsub'
    have hlen := length_removeFirst_of_mem a l₂ ha_in
    simp only [List.length_cons]
    omega

theorem nodup_surj_of_length_eq {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂)
    (hlen : l₁.length = l₂.length) :
    ∀ y, y ∈ l₂ → y ∈ l₁ := by
  intro y hy
  by_cases hmem : y ∈ l₁
  · exact hmem
  · have hsub' : ∀ x, x ∈ l₁ → x ∈ removeFirst y l₂ := fun x hx =>
      mem_removeFirst_of_ne y l₂ (hsub x hx) (fun heq => hmem (heq ▸ hx))
    have hle := nodup_length_le l₁ (removeFirst y l₂) hnd hsub'
    have hlen' := length_removeFirst_of_mem y l₂ hy
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
    have hcons := List.pairwise_cons.mp hnd
    refine List.pairwise_cons.mpr ⟨?_, nodup_map_of_inj hinj hcons.2⟩
    intro b hb heq
    rw [List.mem_map] at hb
    rcases hb with ⟨x, hx, hfx⟩
    have hax : a = x := hinj a x (heq.trans hfx.symm)
    exact hcons.1 x hx hax

theorem eq_of_map_eq {α β : Type} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ x, x ∈ l → f x = g x
  | [], _, _, h => by cases h
  | a :: as, hmap, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    cases hx with
    | head => exact hmap.1
    | tail _ hxs => exact eq_of_map_eq hmap.2 x hxs

/-! ## Enumeration of `Mat 2` and Bit-List Counting Bounds -/

private abbrev i0 : Fin 2 := ⟨0, by decide⟩
private abbrev i1 : Fin 2 := ⟨1, by decide⟩

theorem mat2_ext (A B : Mat 2)
    (h00 : A i0 i0 = B i0 i0) (h01 : A i0 i1 = B i0 i1)
    (h10 : A i1 i0 = B i1 i0) (h11 : A i1 i1 = B i1 i1) : A = B := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11
  | ⟨_ + 2, h⟩, _ => omega
  | _, ⟨_ + 2, h⟩ => omega

def boolNat : Bool → Nat
  | false => 0
  | true => 1

def mat2ToNat (M : Mat 2) : Nat :=
  boolNat (M i0 i0) + 2 * (boolNat (M i0 i1) + 2 * (boolNat (M i1 i0) + 2 * boolNat (M i1 i1)))

def natToMat2 (n : Nat) : Mat 2 :=
  mat2 (n % 2 == 1) ((n / 2) % 2 == 1) ((n / 4) % 2 == 1) ((n / 8) % 2 == 1)

theorem mat2ToNat_lt (M : Mat 2) : mat2ToNat M < 16 := by
  unfold mat2ToNat boolNat
  cases M i0 i0 <;> cases M i0 i1 <;> cases M i1 i0 <;> cases M i1 i1 <;> decide

theorem natToMat2_mat2ToNat (M : Mat 2) : natToMat2 (mat2ToNat M) = M := by
  apply mat2_ext
  · unfold natToMat2 mat2ToNat mat2 boolNat
    cases M i0 i0 <;> cases M i0 i1 <;> cases M i1 i0 <;> cases M i1 i1 <;> rfl
  · unfold natToMat2 mat2ToNat mat2 boolNat
    cases M i0 i0 <;> cases M i0 i1 <;> cases M i1 i0 <;> cases M i1 i1 <;> rfl
  · unfold natToMat2 mat2ToNat mat2 boolNat
    cases M i0 i0 <;> cases M i0 i1 <;> cases M i1 i0 <;> cases M i1 i1 <;> rfl
  · unfold natToMat2 mat2ToNat mat2 boolNat
    cases M i0 i0 <;> cases M i0 i1 <;> cases M i1 i0 <;> cases M i1 i1 <;> rfl

theorem mat2ToNat_natToMat2 (n : Nat) (hn : n < 16) : mat2ToNat (natToMat2 n) = n := by
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natRange n

theorem length_natRange : ∀ n, (natRange n).length = n
  | 0 => rfl
  | n + 1 => by simp [natRange, length_natRange n]

theorem mem_natRange_iff : ∀ {n x : Nat}, x ∈ natRange n ↔ x < n
  | 0, x => by
    simp only [natRange, List.not_mem_nil, false_iff]
    omega
  | n + 1, x => by
    simp only [natRange, List.mem_cons, mem_natRange_iff]
    omega

theorem nodup_natRange : ∀ n, (natRange n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    refine List.pairwise_cons.mpr ⟨?_, nodup_natRange n⟩
    intro y hy heq
    have hlt := mem_natRange_iff.mp hy
    omega

def allMat2 : List (Mat 2) := (natRange 16).map natToMat2

theorem allMat2_length : allMat2.length = 16 := by
  simp [allMat2, length_natRange]

theorem mem_allMat2 (M : Mat 2) : M ∈ allMat2 := by
  unfold allMat2
  rw [List.mem_map]
  exact ⟨mat2ToNat M, mem_natRange_iff.mpr (mat2ToNat_lt M), natToMat2_mat2ToNat M⟩

theorem allMat2_nodup : allMat2.Nodup := by
  -- Use Nodup on natRange 16; natToMat2 is injective on elements < 16
  have hAux : ∀ (l : List Nat), l.Nodup → (∀ n, n ∈ l → n < 16) → (l.map natToMat2).Nodup := by
    intro l hnd hlt
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      have hcons := List.pairwise_cons.mp hnd
      refine List.pairwise_cons.mpr ⟨?_, ih hcons.2 (fun n hn => hlt n (List.Mem.tail _ hn))⟩
      intro M hM heq
      rw [List.mem_map] at hM
      rcases hM with ⟨b, hb, hfb⟩
      have ha16 : a < 16 := hlt a (List.Mem.head _)
      have hb16 : b < 16 := hlt b (List.Mem.tail _ hb)
      have hab : a = b := by
        have h1 := mat2ToNat_natToMat2 a ha16
        have h2 := mat2ToNat_natToMat2 b hb16
        rw [heq, ← hfb] at h1
        exact h1.symm.trans h2
      exact hcons.1 b hb hab
  exact hAux (natRange 16) (nodup_natRange 16) (fun n hn => mem_natRange_iff.mp hn)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => boolNat b + 2 * bitsToNat bs

theorem bitsToNat_lt : ∀ (l : List Bool), bitsToNat l < 2 ^ l.length
  | [] => by decide
  | b :: bs => by
    have ih := bitsToNat_lt bs
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [boolNat] <;> omega

theorem bitsToNat_inj :
    ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | b₁ :: bs₁, b₂ :: bs₂, hlen, hval => by
    simp only [List.length_cons] at hlen
    simp only [bitsToNat] at hval
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp only [boolNat] at hval <;> first | rfl | omega
    subst hb
    have htail : bitsToNat bs₁ = bitsToNat bs₂ := by omega
    rw [bitsToNat_inj (by omega) htail]

/-- Injectivity from `Mat 2` (16 elements) into length-`k` bit-lists forces `4 ≤ k`. -/
theorem mat2_inj_bits_length_ge_4 {k : Nat} (eval : Mat 2 → List Bool)
    (hlen : ∀ B, (eval B).length = k)
    (hinj : ∀ B₁ B₂, eval B₁ = eval B₂ → B₁ = B₂) :
    4 ≤ k := by
  have hcode_inj : ∀ B₁ B₂, bitsToNat (eval B₁) = bitsToNat (eval B₂) → B₁ = B₂ := by
    intro B₁ B₂ heq
    exact hinj B₁ B₂ (bitsToNat_inj ((hlen B₁).trans (hlen B₂).symm) heq)
  let l₁ := allMat2.map (fun B => bitsToNat (eval B))
  let l₂ := natRange (2 ^ k)
  have hnd₁ : l₁.Nodup := nodup_map_of_inj hcode_inj allMat2_nodup
  have hsub : ∀ x, x ∈ l₁ → x ∈ l₂ := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨B, _, rfl⟩
    rw [mem_natRange_iff, ← hlen B]
    exact bitsToNat_lt (eval B)
  have hle := nodup_length_le l₁ l₂ hnd₁ hsub
  simp only [l₁, l₂, List.length_map, allMat2_length, length_natRange] at hle
  match k, hle with
  | 0, h | 1, h | 2, h | 3, h => omega
  | _ + 4, _ => omega

/-- An injective map from `Mat 2` (16 elements) into length-4 bit-lists (16 elements) is surjective. -/
theorem mat2_inj_bits_surj_of_eq_4 (eval : Mat 2 → List Bool)
    (hlen : ∀ B, (eval B).length = 4)
    (hinj : ∀ B₁ B₂, eval B₁ = eval B₂ → B₁ = B₂)
    (target : List Bool) (htlen : target.length = 4) :
    ∃ B : Mat 2, eval B = target := by
  have hcode_inj : ∀ B₁ B₂, bitsToNat (eval B₁) = bitsToNat (eval B₂) → B₁ = B₂ := by
    intro B₁ B₂ heq
    exact hinj B₁ B₂ (bitsToNat_inj ((hlen B₁).trans (hlen B₂).symm) heq)
  let l₁ := allMat2.map (fun B => bitsToNat (eval B))
  let l₂ := natRange 16
  have hnd₁ : l₁.Nodup := nodup_map_of_inj hcode_inj allMat2_nodup
  have hsub : ∀ x, x ∈ l₁ → x ∈ l₂ := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨B, _, rfl⟩
    rw [mem_natRange_iff]
    have hlt := bitsToNat_lt (eval B)
    rw [hlen B] at hlt
    exact hlt
  have heqLen : l₁.length = l₂.length := by
    simp [l₁, l₂, allMat2_length, length_natRange]
  have htarget_lt : bitsToNat target < 16 := by
    have hlt := bitsToNat_lt target
    rw [htlen] at hlt
    exact hlt
  have hmem := nodup_surj_of_length_eq l₁ l₂ hnd₁ hsub heqLen
    (bitsToNat target) (mem_natRange_iff.mpr htarget_lt)
  rw [List.mem_map] at hmem
  rcases hmem with ⟨B, _, hBeq⟩
  exact ⟨B, bitsToNat_inj ((hlen B).trans htlen.symm) hBeq⟩

/-! ## Enumeration of `Fin r` and Counting Sums -/

def allFinList (r : Nat) : List (Fin r) := finToList r id

theorem finToList_eq_map {α : Type} : ∀ (r : Nat) (f : Fin r → α),
    finToList r f = (allFinList r).map f
  | 0, _ => rfl
  | r + 1, f => by
    unfold allFinList finToList
    simp only [List.map_cons, id_eq]
    congr 1
    rw [finToList_eq_map r (fun i => f i.succ)]
    change (allFinList r).map (fun i => f i.succ) = (finToList r Fin.succ).map f
    rw [finToList_eq_map r Fin.succ, List.map_map]
    rfl

theorem length_allFinList : ∀ r, (allFinList r).length = r
  | 0 => rfl
  | r + 1 => by
    unfold allFinList finToList
    simp only [List.length_cons]
    change (finToList r Fin.succ).length + 1 = r + 1
    rw [finToList_eq_map r Fin.succ, List.length_map, length_allFinList r]

theorem mem_allFinList : ∀ {r : Nat} (t : Fin r), t ∈ allFinList r
  | 0, t => Fin.elim0 t
  | r + 1, t => by
    refine Fin.cases ?_ ?_ t
    · exact List.Mem.head _
    · intro t'
      unfold allFinList finToList
      refine List.Mem.tail _ ?_
      change t'.succ ∈ finToList r Fin.succ
      rw [finToList_eq_map r Fin.succ, List.mem_map]
      exact ⟨t', mem_allFinList t', rfl⟩

theorem nodup_allFinList : ∀ r, (allFinList r).Nodup
  | 0 => List.Pairwise.nil
  | r + 1 => by
    unfold allFinList finToList
    change ((⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) :: finToList r Fin.succ).Nodup
    rw [finToList_eq_map r Fin.succ]
    refine List.pairwise_cons.mpr ⟨?_, nodup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) (nodup_allFinList r)⟩
    intro y hy heq
    rw [List.mem_map] at hy
    rcases hy with ⟨t, _, rfl⟩
    have hval := congrArg Fin.val heq
    simp at hval

def listSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem filter_length_eq_listSum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = listSum l (fun x => boolNat (p x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter, listSum]
    cases hp : p x
    · change (xs.filter p).length = 0 + listSum xs (fun x => boolNat (p x))
      rw [ih, Nat.zero_add]
    · change (x :: xs.filter p).length = 1 + listSum xs (fun x => boolNat (p x))
      rw [List.length_cons, ih]
      omega

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    omega

theorem listSum_le_const {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (hle : ∀ x, x ∈ l → f x ≤ c) :
    listSum l f ≤ c * l.length := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.length_cons, Nat.mul_succ]
    have hx := hle x (List.Mem.head _)
    have hxs := ih (fun y hy => hle y (List.Mem.tail _ hy))
    omega

theorem listSum_le_with_zero {α : Type} [DecidableEq α] (l : List α) (x₀ : α) (f : α → Nat) (c : Nat)
    (hnd : l.Nodup) (hmem : x₀ ∈ l) (h0 : f x₀ = 0) (hle : ∀ x, x ∈ l → f x ≤ c) :
    listSum l f ≤ c * (l.length - 1) := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    have hcons := List.pairwise_cons.mp hnd
    simp only [listSum, List.length_cons, Nat.add_sub_cancel]
    by_cases hx : x = x₀
    · subst hx
      rw [h0, Nat.zero_add]
      exact listSum_le_const xs f c (fun y hy => hle y (List.Mem.tail _ hy))
    · have hmem' : x₀ ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hx
        | tail _ hm => exact hm
      have hlen_pos : 1 ≤ xs.length := by
        cases xs with
        | nil => cases hmem'
        | cons _ _ => simp
      have hxs := ih hcons.2 hmem' (fun y hy => hle y (List.Mem.tail _ hy))
      have hfx := hle x (List.Mem.head _)
      have hmul : c + c * (xs.length - 1) = c * xs.length := by
        cases xs with
        | nil => cases hmem'
        | cons _ ys =>
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.mul_succ]
          omega
      omega

theorem listSum_eq_max_forall {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (hle : ∀ x, x ∈ l → f x ≤ c) (heq : listSum l f = c * l.length) :
    ∀ x, x ∈ l → f x = c := by
  induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    simp only [listSum, List.length_cons, Nat.mul_succ] at heq
    have hfx := hle x (List.Mem.head _)
    have hxs_le := listSum_le_const xs f c (fun y hy => hle y (List.Mem.tail _ hy))
    have hfx_eq : f x = c := by omega
    have hxs_eq : listSum xs f = c * xs.length := by omega
    intro y hy
    cases hy with
    | head => exact hfx_eq
    | tail _ hys => exact ih (fun z hz => hle z (List.Mem.tail _ hz)) hxs_eq y hys

/-! ## 2×2 Matrix Algebra over 𝔽₂ -/

def det2 (M : Mat 2) : Bool :=
  xor (M i0 i0 && M i1 i1) (M i0 i1 && M i1 i0)

def inv2 (M : Mat 2) : Mat 2 :=
  mat2 (M i1 i1) (M i0 i1) (M i1 i0) (M i0 i0)

def transpose2 (M : Mat 2) : Mat 2 :=
  fun i j => M j i

def id2 : Mat 2 := mat2 true false false true

abbrev Vec2 := Fin 2 → Bool

def outerProd (u v : Vec2) : Mat 2 :=
  fun i j => u i && v j

theorem matmulF2_assoc {n : Nat} (A B C : Mat n) :
    matmulF2 (matmulF2 A B) C = matmulF2 A (matmulF2 B C) := by
  funext i j
  unfold matmulF2
  have hL : ∀ k : Fin n,
      (xorSum n (fun m => A i m && B m k) && C k j) =
      xorSum n (fun m => A i m && (B m k && C k j)) := by
    intro k
    rw [← xorSum_and_right]
    exact xorSum_congr (fun m => Bool.and_assoc (A i m) (B m k) (C k j))
  rw [xorSum_congr hL, xorSum_comm]
  refine xorSum_congr (fun m => ?_)
  exact xorSum_and_left (A i m) (fun k => B m k && C k j)

theorem matmulF2_add_right {n : Nat} (A B C : Mat n) :
    matmulF2 A (matAdd B C) = matAdd (matmulF2 A B) (matmulF2 A C) := by
  funext i j
  unfold matmulF2 matAdd
  rw [xorSum_congr (fun k => and_xor_distrib_left (A i k) (B k j) (C k j))]
  exact xorSum_xor (fun k => A i k && B k j) (fun k => A i k && C k j)

theorem matmulF2_zero_right {n : Nat} (A : Mat n) :
    matmulF2 A (matZero n) = matZero n := by
  funext i j
  unfold matmulF2 matZero
  rw [xorSum_congr (fun k => Bool.and_false (A i k))]
  exact xorSum_zero n

theorem xorSum2 (f : Fin 2 → Bool) : xorSum 2 f = xor (f i0) (f i1) := by
  simp only [xorSum, Bool.xor_false]
  rfl

theorem matDot2 (U A : Mat 2) :
    matDot U A = xor (xor (U i0 i0 && A i0 i0) (U i0 i1 && A i0 i1))
                     (xor (U i1 i0 && A i1 i0) (U i1 i1 && A i1 i1)) := by
  unfold matDot
  rw [xorSum2, xorSum2, xorSum2]

theorem matmulF2_2 (A B : Mat 2) (i j : Fin 2) :
    matmulF2 A B i j = xor (A i i0 && B i0 j) (A i i1 && B i1 j) := by
  unfold matmulF2
  exact xorSum2 _

theorem matmulF2_inv2_self (A : Mat 2) (hdet : det2 A = true) :
    matmulF2 (inv2 A) A = id2 := by
  apply mat2_ext
  · rw [matmulF2_2]
    unfold inv2 id2 mat2 det2 at *
    cases h00 : A i0 i0 <;> cases h01 : A i0 i1 <;> cases h10 : A i1 i0 <;> cases h11 : A i1 i1 <;>
      simp_all [i0, i1]
  · rw [matmulF2_2]
    unfold inv2 id2 mat2 det2 at *
    cases h00 : A i0 i0 <;> cases h01 : A i0 i1 <;> cases h10 : A i1 i0 <;> cases h11 : A i1 i1 <;>
      simp_all [i0, i1]
  · rw [matmulF2_2]
    unfold inv2 id2 mat2 det2 at *
    cases h00 : A i0 i0 <;> cases h01 : A i0 i1 <;> cases h10 : A i1 i0 <;> cases h11 : A i1 i1 <;>
      simp_all [i0, i1]
  · rw [matmulF2_2]
    unfold inv2 id2 mat2 det2 at *
    cases h00 : A i0 i0 <;> cases h01 : A i0 i1 <;> cases h10 : A i1 i0 <;> cases h11 : A i1 i1 <;>
      simp_all [i0, i1]

theorem matmulF2_id2_left (B : Mat 2) : matmulF2 id2 B = B := by
  apply mat2_ext
  · rw [matmulF2_2]; unfold id2 mat2; cases B i0 i0 <;> cases B i1 i0 <;> rfl
  · rw [matmulF2_2]; unfold id2 mat2; cases B i0 i1 <;> cases B i1 i1 <;> rfl
  · rw [matmulF2_2]; unfold id2 mat2; cases B i0 i0 <;> cases B i1 i0 <;> rfl
  · rw [matmulF2_2]; unfold id2 mat2; cases B i0 i1 <;> cases B i1 i1 <;> rfl

theorem matmulF2_left_inj (A : Mat 2) (hdet : det2 A = true) :
    ∀ B₁ B₂ : Mat 2, matmulF2 A B₁ = matmulF2 A B₂ → B₁ = B₂ := by
  intro B₁ B₂ heq
  have h := congrArg (matmulF2 (inv2 A)) heq
  rw [← matmulF2_assoc, ← matmulF2_assoc, matmulF2_inv2_self A hdet,
      matmulF2_id2_left, matmulF2_id2_left] at h
  exact h

/-! ## Scheme Restriction Lemmas -/

theorem evalScheme_eq_of_active_V_eq {r : Nat} (S : MatmulScheme 2 r) (p : Fin r → Bool)
    (A B₁ B₂ : Mat 2)
    (hkill : ∀ t : Fin r, p t = false → matDot (S t).U A = false)
    (hv : ∀ t : Fin r, p t = true → matDot (S t).V B₁ = matDot (S t).V B₂) :
    evalScheme S A B₁ = evalScheme S A B₂ := by
  funext i j
  unfold evalScheme
  refine xorSum_congr (fun t => ?_)
  cases hp : p t
  · rw [hkill t hp]; rfl
  · rw [hv t hp]

/-- Any invertible matrix `A` requires at least 4 active products in any valid `2×2` scheme. -/
theorem active_ge_4_of_det {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S)
    (A : Mat 2) (hdet : det2 A = true) :
    4 ≤ ((allFinList r).filter (fun t => matDot (S t).U A)).length := by
  let active := (allFinList r).filter (fun t => matDot (S t).U A)
  let eval : Mat 2 → List Bool := fun B => active.map (fun t => matDot (S t).V B)
  refine mat2_inj_bits_length_ge_4 eval (fun B => by simp [eval, active]) ?_
  intro B₁ B₂ heval
  have hv : ∀ t : Fin r, matDot (S t).U A = true → matDot (S t).V B₁ = matDot (S t).V B₂ := by
    intro t ht
    have hmem : t ∈ active := List.mem_filter.mpr ⟨mem_allFinList t, ht⟩
    exact eq_of_map_eq heval t hmem
  have heq := evalScheme_eq_of_active_V_eq S (fun t => matDot (S t).U A) A B₁ B₂
    (fun _ h => h) hv
  rw [hS A B₁, hS A B₂] at heq
  exact matmulF2_left_inj A hdet B₁ B₂ heq

/-! ## Case 2: Some `(S t₀).U` is Invertible (`det2 = true`) -/

private def X2 : Mat 2 := mat2 true true false true
private def X3 : Mat 2 := mat2 true false true true
private def X4 : Mat 2 := mat2 false true true false

private theorem X234_sum_zero : matAdd (matAdd X2 X3) X4 = matZero 2 := by
  apply mat2_ext <;> rfl

private theorem det2_mul_X2 (U₀ : Mat 2) (h : det2 U₀ = true) :
    det2 (matmulF2 (transpose2 (inv2 U₀)) X2) = true := by
  unfold det2 at *
  simp only [matmulF2_2, transpose2, inv2, X2, mat2]
  cases h00 : U₀ i0 i0 <;> cases h01 : U₀ i0 i1 <;> cases h10 : U₀ i1 i0 <;> cases h11 : U₀ i1 i1 <;>
    simp_all [i0, i1]

private theorem det2_mul_X3 (U₀ : Mat 2) (h : det2 U₀ = true) :
    det2 (matmulF2 (transpose2 (inv2 U₀)) X3) = true := by
  unfold det2 at *
  simp only [matmulF2_2, transpose2, inv2, X3, mat2]
  cases h00 : U₀ i0 i0 <;> cases h01 : U₀ i0 i1 <;> cases h10 : U₀ i1 i0 <;> cases h11 : U₀ i1 i1 <;>
    simp_all [i0, i1]

private theorem det2_mul_X4 (U₀ : Mat 2) (h : det2 U₀ = true) :
    det2 (matmulF2 (transpose2 (inv2 U₀)) X4) = true := by
  unfold det2 at *
  simp only [matmulF2_2, transpose2, inv2, X4, mat2]
  cases h00 : U₀ i0 i0 <;> cases h01 : U₀ i0 i1 <;> cases h10 : U₀ i1 i0 <;> cases h11 : U₀ i1 i1 <;>
    simp_all [i0, i1]

private theorem matDot_mul_X2_false (U₀ : Mat 2) :
    matDot U₀ (matmulF2 (transpose2 (inv2 U₀)) X2) = false := by
  rw [matDot2]
  simp only [matmulF2_2, transpose2, inv2, X2, mat2]
  cases h00 : U₀ i0 i0 <;> cases h01 : U₀ i0 i1 <;> cases h10 : U₀ i1 i0 <;> cases h11 : U₀ i1 i1 <;>
    simp_all [i0, i1]

private theorem matDot_mul_X3_false (U₀ : Mat 2) :
    matDot U₀ (matmulF2 (transpose2 (inv2 U₀)) X3) = false := by
  rw [matDot2]
  simp only [matmulF2_2, transpose2, inv2, X3, mat2]
  cases h00 : U₀ i0 i0 <;> cases h01 : U₀ i0 i1 <;> cases h10 : U₀ i1 i0 <;> cases h11 : U₀ i1 i1 <;>
    simp_all [i0, i1]

private theorem matDot_mul_X4_false (U₀ : Mat 2) :
    matDot U₀ (matmulF2 (transpose2 (inv2 U₀)) X4) = false := by
  rw [matDot2]
  simp only [matmulF2_2, transpose2, inv2, X4, mat2]
  cases h00 : U₀ i0 i0 <;> cases h01 : U₀ i0 i1 <;> cases h10 : U₀ i1 i0 <;> cases h11 : U₀ i1 i1 <;>
    simp_all [i0, i1]

private theorem boolNat_sum_le_2_of_xor_false (a b c : Bool)
    (h : xor (xor a b) c = false) :
    boolNat a + boolNat b + boolNat c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> simp_all [boolNat]

theorem lower_bound_case_invertible {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S)
    (t₀ : Fin r) (hdet : det2 (S t₀).U = true) : 7 ≤ r := by
  let U₀ := (S t₀).U
  let M := transpose2 (inv2 U₀)
  let A2 := matmulF2 M X2
  let A3 := matmulF2 M X3
  let A4 := matmulF2 M X4
  have h2 := active_ge_4_of_det S hS A2 (det2_mul_X2 U₀ hdet)
  have h3 := active_ge_4_of_det S hS A3 (det2_mul_X3 U₀ hdet)
  have h4 := active_ge_4_of_det S hS A4 (det2_mul_X4 U₀ hdet)
  rw [filter_length_eq_listSum] at h2 h3 h4
  let f : Fin r → Nat := fun t =>
    boolNat (matDot (S t).U A2) + boolNat (matDot (S t).U A3) + boolNat (matDot (S t).U A4)
  have hsum_ge : 12 ≤ listSum (allFinList r) f := by
    have hsplit : listSum (allFinList r) f =
        listSum (allFinList r) (fun t => boolNat (matDot (S t).U A2)) +
        listSum (allFinList r) (fun t => boolNat (matDot (S t).U A3)) +
        listSum (allFinList r) (fun t => boolNat (matDot (S t).U A4)) := by
      simp only [f]
      rw [listSum_add, listSum_add]
    omega
  have hf_t0 : f t₀ = 0 := by
    simp only [f, A2, A3, A4, M, U₀]
    rw [matDot_mul_X2_false, matDot_mul_X3_false, matDot_mul_X4_false]
    rfl
  have hA_sum : matAdd (matAdd A2 A3) A4 = matZero 2 := by
    simp only [A2, A3, A4]
    rw [← matmulF2_add_right, ← matmulF2_add_right, X234_sum_zero, matmulF2_zero_right]
  have hf_le : ∀ t : Fin r, t ∈ allFinList r → f t ≤ 2 := by
    intro t _
    have hxor : xor (xor (matDot (S t).U A2) (matDot (S t).U A3)) (matDot (S t).U A4) = false := by
      rw [← matDot_add_right, ← matDot_add_right, hA_sum, matDot_zero_right]
    exact boolNat_sum_le_2_of_xor_false _ _ _ hxor
  have hsum_le := listSum_le_with_zero (allFinList r) t₀ f 2
    (nodup_allFinList r) (mem_allFinList t₀) hf_t0 hf_le
  rw [length_allFinList] at hsum_le
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (fun hr0 => by subst hr0; exact Fin.elim0 t₀)
  omega

/-! ## Case 1: Every `(S t).U` is Singular (`det2 = false`) -/

private def e0 : Vec2 := fun i => i == i0
private def e1 : Vec2 := fun i => i == i1

private def v1 : Vec2 := fun i => i == i1   -- (0, 1)
private def v2 : Vec2 := fun i => i == i0   -- (1, 0)
private def v3 : Vec2 := fun _ => true      -- (1, 1)

private def isActiveVecMat (v : Vec2) (U : Mat 2) : Bool :=
  matDot U (outerProd v e0) || matDot U (outerProd v e1)

private theorem isActiveVecMat_sum_le_2 (U : Mat 2) (hsing : det2 U = false) :
    boolNat (isActiveVecMat v1 U) + boolNat (isActiveVecMat v2 U) + boolNat (isActiveVecMat v3 U) ≤ 2 := by
  unfold det2 at hsing
  unfold isActiveVecMat
  simp only [matDot2, outerProd, v1, v2, v3, e0, e1]
  cases h00 : U i0 i0 <;> cases h01 : U i0 i1 <;> cases h10 : U i1 i0 <;> cases h11 : U i1 i1 <;>
    simp_all [boolNat, i0, i1]

private theorem matmulF2_outerProd_inj (v : Vec2) (hv : v i0 = true ∨ v i1 = true)
    (B₁ B₂ : Mat 2)
    (h0 : matmulF2 (outerProd v e0) B₁ = matmulF2 (outerProd v e0) B₂)
    (h1 : matmulF2 (outerProd v e1) B₁ = matmulF2 (outerProd v e1) B₂) :
    B₁ = B₂ := by
  rcases hv with hv0 | hv1
  · have he0 : ∀ j : Fin 2, B₁ i0 j = B₂ i0 j := by
      intro j
      have h := congrFun (congrFun h0 i0) j
      rw [matmulF2_2, matmulF2_2] at h
      simp only [outerProd, e0, hv0] at h
      simpa [i0, i1] using h
    have he1 : ∀ j : Fin 2, B₁ i1 j = B₂ i1 j := by
      intro j
      have h := congrFun (congrFun h1 i0) j
      rw [matmulF2_2, matmulF2_2] at h
      simp only [outerProd, e1, hv0] at h
      simpa [i0, i1] using h
    exact mat2_ext B₁ B₂ (he0 i0) (he0 i1) (he1 i0) (he1 i1)
  · have he0 : ∀ j : Fin 2, B₁ i0 j = B₂ i0 j := by
      intro j
      have h := congrFun (congrFun h0 i1) j
      rw [matmulF2_2, matmulF2_2] at h
      simp only [outerProd, e0, hv1] at h
      simpa [i0, i1] using h
    have he1 : ∀ j : Fin 2, B₁ i1 j = B₂ i1 j := by
      intro j
      have h := congrFun (congrFun h1 i1) j
      rw [matmulF2_2, matmulF2_2] at h
      simp only [outerProd, e1, hv1] at h
      simpa [i0, i1] using h
    exact mat2_ext B₁ B₂ (he0 i0) (he0 i1) (he1 i0) (he1 i1)

private theorem active_vec_eval_inj {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S)
    (v : Vec2) (hv : v i0 = true ∨ v i1 = true) :
    let active := (allFinList r).filter (fun t => isActiveVecMat v (S t).U)
    ∀ B₁ B₂ : Mat 2,
      active.map (fun t => matDot (S t).V B₁) = active.map (fun t => matDot (S t).V B₂) →
      B₁ = B₂ := by
  intro active B₁ B₂ heval
  have hV : ∀ t : Fin r, isActiveVecMat v (S t).U = true →
      matDot (S t).V B₁ = matDot (S t).V B₂ := by
    intro t ht
    exact eq_of_map_eq heval t (List.mem_filter.mpr ⟨mem_allFinList t, ht⟩)
  have hkill0 : ∀ t : Fin r, isActiveVecMat v (S t).U = false →
      matDot (S t).U (outerProd v e0) = false := by
    intro t ht
    unfold isActiveVecMat at ht
    cases h : matDot (S t).U (outerProd v e0) <;> simp_all
  have hkill1 : ∀ t : Fin r, isActiveVecMat v (S t).U = false →
      matDot (S t).U (outerProd v e1) = false := by
    intro t ht
    unfold isActiveVecMat at ht
    cases h : matDot (S t).U (outerProd v e1) <;> simp_all
  have h0 := evalScheme_eq_of_active_V_eq S (fun t => isActiveVecMat v (S t).U)
    (outerProd v e0) B₁ B₂ hkill0 hV
  have h1 := evalScheme_eq_of_active_V_eq S (fun t => isActiveVecMat v (S t).U)
    (outerProd v e1) B₁ B₂ hkill1 hV
  rw [hS _ B₁, hS _ B₂] at h0 h1
  exact matmulF2_outerProd_inj v hv B₁ B₂ h0 h1

private theorem active_vec_ge_4 {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S)
    (v : Vec2) (hv : v i0 = true ∨ v i1 = true) :
    4 ≤ ((allFinList r).filter (fun t => isActiveVecMat v (S t).U)).length := by
  let active := (allFinList r).filter (fun t => isActiveVecMat v (S t).U)
  exact mat2_inj_bits_length_ge_4
    (fun B => active.map (fun t => matDot (S t).V B))
    (fun _ => by simp [active])
    (active_vec_eval_inj S hS v hv)

/--
When a rank-1 slice `{v · yᵀ}` has *exactly* 4 active products, `B ↦ (<V_t, B>)_{t active}`
is bijective, so every active product `t₀` can be isolated to force
`(S t₀).W = (v · y₀ᵀ) · B₀` for some `y₀, B₀`.
-/
private theorem active_vec_eq_4_forces_W {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S)
    (v : Vec2) (hv : v i0 = true ∨ v i1 = true)
    (hlen4 : ((allFinList r).filter (fun t => isActiveVecMat v (S t).U)).length = 4)
    (t₀ : Fin r) (ht₀ : isActiveVecMat v (S t₀).U = true) :
    ∃ (y₀ : Vec2) (B₀ : Mat 2), (S t₀).W = matmulF2 (outerProd v y₀) B₀ := by
  let active := (allFinList r).filter (fun t => isActiveVecMat v (S t).U)
  let eval : Mat 2 → List Bool := fun B => active.map (fun t => matDot (S t).V B)
  let target : List Bool := active.map (fun t => t == t₀)
  have htlen : target.length = 4 := by simp [target, active, hlen4]
  have ⟨B₀, hB₀⟩ := mat2_inj_bits_surj_of_eq_4 eval
    (fun _ => by simp [eval, active, hlen4])
    (active_vec_eval_inj S hS v hv)
    target htlen
  have hVB₀ : ∀ t : Fin r, isActiveVecMat v (S t).U = true →
      matDot (S t).V B₀ = (t == t₀) := by
    intro t ht
    exact eq_of_map_eq hB₀ t (List.mem_filter.mpr ⟨mem_allFinList t, ht⟩)
  -- Pick y₀ ∈ {e0, e1} such that matDot (S t₀).U (outerProd v y₀) = true
  have hy₀ : ∃ y₀ : Vec2, (y₀ = e0 ∨ y₀ = e1) ∧ matDot (S t₀).U (outerProd v y₀) = true := by
    unfold isActiveVecMat at ht₀
    cases h0 : matDot (S t₀).U (outerProd v e0)
    · simp [h0] at ht₀
      exact ⟨e1, Or.inr rfl, ht₀⟩
    · exact ⟨e0, Or.inl rfl, h0⟩
  rcases hy₀ with ⟨y₀, hy₀_cases, hU₀⟩
  refine ⟨y₀, B₀, ?_⟩
  have hEvalEq := hS (outerProd v y₀) B₀
  rw [← hEvalEq]
  funext p q
  unfold evalScheme
  have hterm : ∀ t : Fin r,
      (matDot (S t).U (outerProd v y₀) && matDot (S t).V B₀ && (S t).W p q) =
      ((t == t₀) && (S t).W p q) := by
    intro t
    cases hact : isActiveVecMat v (S t).U
    · have hkill : matDot (S t).U (outerProd v y₀) = false := by
        unfold isActiveVecMat at hact
        rcases hy₀_cases with rfl | rfl
        · cases h : matDot (S t).U (outerProd v e0) <;> simp_all
        · cases h : matDot (S t).U (outerProd v e1) <;> simp_all
      have hne : (t == t₀) = false := by
        cases h : (t == t₀)
        · rfl
        · have heq : t = t₀ := beq_iff_eq.mp h
          subst heq
          rw [ht₀] at hact
          cases hact
      rw [hkill, hne]
      rfl
    · rw [hVB₀ t hact]
      cases h : (t == t₀)
      · simp
      · have heq : t = t₀ := beq_iff_eq.mp h
        subst heq
        rw [hU₀]
        rfl
  rw [xorSum_congr hterm, xorSum_delta t₀ (fun t => (S t).W p q)]

private theorem row0_zero_of_v1 (y : Vec2) (B : Mat 2) (j : Fin 2) :
    matmulF2 (outerProd v1 y) B i0 j = false := by
  rw [matmulF2_2]
  simp [outerProd, v1, i0, i1]

private theorem row1_zero_of_v2 (y : Vec2) (B : Mat 2) (j : Fin 2) :
    matmulF2 (outerProd v2 y) B i1 j = false := by
  rw [matmulF2_2]
  simp [outerProd, v2, i0, i1]

private theorem rows_eq_of_v3 (y : Vec2) (B : Mat 2) (j : Fin 2) :
    matmulF2 (outerProd v3 y) B i0 j = matmulF2 (outerProd v3 y) B i1 j := by
  rw [matmulF2_2, matmulF2_2]
  rfl

theorem lower_bound_case_all_singular {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S)
    (hsing : ∀ t : Fin r, det2 (S t).U = false) : 7 ≤ r := by
  let A1 := (allFinList r).filter (fun t => isActiveVecMat v1 (S t).U)
  let A2 := (allFinList r).filter (fun t => isActiveVecMat v2 (S t).U)
  let A3 := (allFinList r).filter (fun t => isActiveVecMat v3 (S t).U)
  have h1 : 4 ≤ A1.length := active_vec_ge_4 S hS v1 (Or.inr rfl)
  have h2 : 4 ≤ A2.length := active_vec_ge_4 S hS v2 (Or.inl rfl)
  have h3 : 4 ≤ A3.length := active_vec_ge_4 S hS v3 (Or.inl rfl)
  let f : Fin r → Nat := fun t =>
    boolNat (isActiveVecMat v1 (S t).U) +
    boolNat (isActiveVecMat v2 (S t).U) +
    boolNat (isActiveVecMat v3 (S t).U)
  have hsum_eq : listSum (allFinList r) f = A1.length + A2.length + A3.length := by
    simp only [f, A1, A2, A3]
    rw [filter_length_eq_listSum, filter_length_eq_listSum, filter_length_eq_listSum]
    rw [listSum_add, listSum_add]
  have hf_le : ∀ t : Fin r, t ∈ allFinList r → f t ≤ 2 := fun t _ =>
    isActiveVecMat_sum_le_2 (S t).U (hsing t)
  have hsum_le : listSum (allFinList r) f ≤ 2 * r := by
    have h := listSum_le_const (allFinList r) f 2 hf_le
    rw [length_allFinList] at h
    exact h
  -- First, 12 ≤ 2 * r gives 6 ≤ r. Rule out r = 6 by contradiction.
  by_cases hr7 : 7 ≤ r
  · exact hr7
  · have hr6 : r = 6 := by omega
    have hlen1 : A1.length = 4 := by omega
    have hlen2 : A2.length = 4 := by omega
    have hlen3 : A3.length = 4 := by omega
    have hsum12 : listSum (allFinList r) f = 2 * (allFinList r).length := by
      rw [length_allFinList]
      omega
    have hf_eq2 : ∀ t : Fin r, f t = 2 := fun t =>
      listSum_eq_max_forall (allFinList r) f 2 hf_le hsum12 t (mem_allFinList t)
    -- Every term t : Fin r is forced to have W = 0
    have hW_zero : ∀ t : Fin r, (S t).W = matZero 2 := by
      intro t
      have hft := hf_eq2 t
      simp only [f] at hft
      have hrow0_of_1 : isActiveVecMat v1 (S t).U = true → ∀ j, (S t).W i0 j = false := by
        intro ha j
        rcases active_vec_eq_4_forces_W S hS v1 (Or.inr rfl) hlen1 t ha with ⟨y, B, hW⟩
        rw [hW]
        exact row0_zero_of_v1 y B j
      have hrow1_of_2 : isActiveVecMat v2 (S t).U = true → ∀ j, (S t).W i1 j = false := by
        intro ha j
        rcases active_vec_eq_4_forces_W S hS v2 (Or.inl rfl) hlen2 t ha with ⟨y, B, hW⟩
        rw [hW]
        exact row1_zero_of_v2 y B j
      have hrows_of_3 : isActiveVecMat v3 (S t).U = true → ∀ j, (S t).W i0 j = (S t).W i1 j := by
        intro ha j
        rcases active_vec_eq_4_forces_W S hS v3 (Or.inl rfl) hlen3 t ha with ⟨y, B, hW⟩
        rw [hW]
        exact rows_eq_of_v3 y B j
      cases ha1 : isActiveVecMat v1 (S t).U <;>
      cases ha2 : isActiveVecMat v2 (S t).U <;>
      cases ha3 : isActiveVecMat v3 (S t).U
      all_goals
        simp only [ha1, ha2, ha3, boolNat] at hft
        try omega
      · -- ha1 = false, ha2 = true, ha3 = true
        have hr1 := hrow1_of_2 ha2
        have hreq := hrows_of_3 ha3
        exact mat2_ext _ _ (by rw [hreq i0, hr1 i0]; rfl) (by rw [hreq i1, hr1 i1]; rfl) (hr1 i0) (hr1 i1)
      · -- ha1 = true, ha2 = false, ha3 = true
        have hr0 := hrow0_of_1 ha1
        have hreq := hrows_of_3 ha3
        exact mat2_ext _ _ (hr0 i0) (hr0 i1) (by rw [← hreq i0, hr0 i0]; rfl) (by rw [← hreq i1, hr0 i1]; rfl)
      · -- ha1 = true, ha2 = true, ha3 = false
        have hr0 := hrow0_of_1 ha1
        have hr1 := hrow1_of_2 ha2
        exact mat2_ext _ _ (hr0 i0) (hr0 i1) (hr1 i0) (hr1 i1)
    -- Contradiction: evalScheme S id2 id2 = 0 ≠ id2 = matmulF2 id2 id2
    have hEq := congrFun (congrFun (hS id2 id2) i0) i0
    have hL : evalScheme S id2 id2 i0 i0 = false := by
      unfold evalScheme
      have hterm0 : ∀ t : Fin r,
          (matDot (S t).U id2 && matDot (S t).V id2 && (S t).W i0 i0) = false := by
        intro t
        rw [hW_zero t]
        exact Bool.and_false _
      rw [xorSum_congr hterm0]
      exact xorSum_zero r
    have hR : matmulF2 id2 id2 i0 i0 = true := rfl
    rw [hL, hR] at hEq
    cases hEq

/-! ## Headline Theorems: Exact Bilinear Rank `R_{𝔽₂}(2, 2, 2) = 7` -/

/-- Any bilinear scheme computing `2×2` matrix multiplication over `𝔽₂` uses at least 7 multiplications. -/
theorem matmul_scheme_2x2_ge_7 {r : Nat} (S : MatmulScheme 2 r) (hS : ComputesMatmul 2 r S) :
    7 ≤ r := by
  by_cases hex : ∃ t₀ : Fin r, det2 (S t₀).U = true
  · rcases hex with ⟨t₀, hdet⟩
    exact lower_bound_case_invertible S hS t₀ hdet
  · have hsing : ∀ t : Fin r, det2 (S t).U = false := by
      intro t
      cases h : det2 (S t).U
      · rfl
      · exact absurd ⟨t, h⟩ hex
    exact lower_bound_case_all_singular S hS hsing

/-- Exact Winograd / Hopcroft–Kerr lower bound: `∀ r, HasMatmulRankLe 2 r → 7 ≤ r`. -/
theorem matmul_rank_2x2_ge_7 : ∀ r : Nat, HasMatmulRankLe 2 r → 7 ≤ r := by
  rintro r ⟨k, S, hkr, hS⟩
  have hk7 : 7 ≤ k := matmul_scheme_2x2_ge_7 S hS
  omega

/-- Exact bilinear rank of `2×2` matrix multiplication over `𝔽₂` is 7 (`R_{𝔽₂}(2, 2, 2) = 7`). -/
theorem matmul_rank_2x2_exact :
    HasMatmulRankLe 2 7 ∧ ∀ r : Nat, HasMatmulRankLe 2 r → 7 ≤ r :=
  ⟨matmul_rank_2x2_le_7, matmul_rank_2x2_ge_7⟩

end StrassenExact
