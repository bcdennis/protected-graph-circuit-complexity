/-
  DetPerm.lean — Track 1 of Galaxy Shot 2 (VP vs VNP)
  100% pure Init/Std Lean 4.36.0 (ZERO Mathlib, pure kernel proofs).

  Contents:
  1. Commutative rings (`CRing`), ring homomorphisms (`RingHom`), prime field `Fp p`
     with Bézout inverse (`Fp.inv`) and integral domain property for `IsPrime p`.
  2. Finite permutations `Perm n`, inversion sign `permSign`, complete enumeration
     `allPerms n`, matrix determinant `det` and permanent `perm`, row/column
     operations and transpose invariance over arbitrary `CRing R`.
  3. Affine determinantal representations (`AffineRep`, `IsDetRep`, `HasDetRep`,
     `DcLe`, `DcGe`, `DcEq`).
  4. Canonical sparse multivariate polynomials (`MvPoly`), `checkDetRep` and
     `checkDetRep_sound`, wrong-representation rejection self-tests.
  5. Universal Grenet (2011) theorem (`grenet_det_eq_perm`) for all `m ≥ 1`,
     yielding `dc_perm_2_le_2`, `dc_perm_3_le_7`, and `dc_perm_4_le_15`.
-/

namespace GalaxyVpVnp

/-! ## 0. Small `List.Nodup` helpers in pure `Init` -/

theorem nodup_filter {α : Type u} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases hp : p x
    · simp [ih hxs]
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hxs⟩
      intro hmem
      exact hxnot (List.mem_filter.mp hmem).1

theorem nodup_map_inj_on {α : Type u} {β : Type v} {l : List α} (h : l.Nodup)
    (g : α → β) (hinj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) :
    (l.map g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs (fun a ha b hb hab => hinj a (by simp [ha]) b (by simp [hb]) hab)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
    have hxy := hinj y (by simp [hy]) x (by simp) hgy
    exact hxnot (hxy ▸ hy)

theorem nodup_append_of_disjoint {α : Type u} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun y hy => hdisj y (by simp [hy]))⟩
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h => exact hxnot h
    | inr h => exact hdisj x (by simp) h

theorem nodup_flatMap_of_disjoint {α : Type u} {β : Type v} {l : List α} (hnd : l.Nodup)
    (g : α → List β)
    (hEach : ∀ a ∈ l, (g a).Nodup)
    (hDisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y ∈ g a, y ∉ g b) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons]
    apply nodup_append_of_disjoint
    · exact hEach x (by simp)
    · exact ih hxs
        (fun a ha => hEach a (by simp [ha]))
        (fun a ha b hb hab => hDisj a (by simp [ha]) b (by simp [hb]) hab)
    · intro y hy hmem
      rcases List.mem_flatMap.mp hmem with ⟨b, hb, hyb⟩
      have hxb : x ≠ b := fun h => hxnot (h ▸ hb)
      exact hDisj x (by simp) b (by simp [hb]) hxb y hy hyb

/-! ## 1. Commutative Rings and Ring Homomorphisms -/

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type u} [CRing R]

def sub (a b : R) : R := add a (neg b)

def ofNat : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : add a c = add b c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, add_comm c b]
  exact h

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : neg (zero : R) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem mul_zero (a : R) : mul a zero = zero := by
  apply add_left_cancel (a := mul a zero)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_mul (a : R) : mul (neg one) a = neg a := by
  rw [neg_mul, one_mul]

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : sub a a = zero :=
  add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub zero a = neg a := by
  unfold sub
  rw [zero_add]

theorem add_sub_cancel (a b : R) : sub (add a b) b = a := by
  unfold sub
  rw [add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : add (sub a b) b = a := by
  unfold sub
  rw [add_assoc, add_left_neg, add_zero]

theorem eq_of_sub_eq_zero {a b : R} (h : sub a b = zero) : a = b := by
  have h1 := congrArg (fun x => add x b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem add_left_comm (a b c : R) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, ofNat, ih, ofNat, add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, left_distrib, mul_one]

theorem neg_one_pow_mul_self (k : Nat) :
    mul (pow (neg (one : R)) k) (pow (neg (one : R)) k) = one := by
  induction k with
  | zero => simp [pow, one_mul]
  | succ k ih =>
    rw [pow, mul_assoc, ← mul_assoc (neg one) (pow (neg one) k) (neg one),
        mul_comm (neg one) (pow (neg one) k), mul_assoc (pow (neg one) k) (neg one) (neg one),
        neg_mul_neg, one_mul, ← mul_assoc, mul_one, ih]

/-- Finite list sum in a commutative ring. -/
def sumList {α : Type v} (l : List α) (f : α → R) : R :=
  l.foldr (fun x acc => add (f x) acc) zero

/-- Finite list product in a commutative ring. -/
def prodList {α : Type v} (l : List α) (f : α → R) : R :=
  l.foldr (fun x acc => mul (f x) acc) one

@[simp] theorem sumList_nil {α : Type v} (f : α → R) : sumList [] f = zero := rfl
@[simp] theorem sumList_cons {α : Type v} (x : α) (xs : List α) (f : α → R) :
    sumList (x :: xs) f = add (f x) (sumList xs f) := rfl

@[simp] theorem prodList_nil {α : Type v} (f : α → R) : prodList [] f = one := rfl
@[simp] theorem prodList_cons {α : Type v} (x : α) (xs : List α) (f : α → R) :
    prodList (x :: xs) f = mul (f x) (prodList xs f) := rfl

theorem sumList_append {α : Type v} (l1 l2 : List α) (f : α → R) :
    sumList (l1 ++ l2) f = add (sumList l1 f) (sumList l2 f) := by
  induction l1 with
  | nil => simp [zero_add]
  | cons x xs ih => simp [ih, add_assoc]

theorem prodList_append {α : Type v} (l1 l2 : List α) (f : α → R) :
    prodList (l1 ++ l2) f = mul (prodList l1 f) (prodList l2 f) := by
  induction l1 with
  | nil => simp [one_mul]
  | cons x xs ih => simp [ih, mul_assoc]

theorem sumList_map {α : Type v} {β : Type w} (l : List α) (g : α → β) (f : β → R) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem prodList_map {α : Type v} {β : Type w} (l : List α) (g : α → β) (f : β → R) :
    prodList (l.map g) f = prodList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem sumList_congr {α : Type v} {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem prodList_congr {α : Type v} {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : prodList l f = prodList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodList_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumList_zero {α : Type v} (l : List α) : sumList l (fun _ => (zero : R)) = zero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih, zero_add]

theorem prodList_one {α : Type v} (l : List α) : prodList l (fun _ => (one : R)) = one := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih, one_mul]

theorem sumList_const {α : Type v} (l : List α) (c : R) :
    sumList l (fun _ => c) = mul (ofNat l.length) c := by
  induction l with
  | nil => simp [ofNat, zero_mul]
  | cons _ xs ih =>
    simp only [sumList_cons, List.length_cons, ofNat, right_distrib, one_mul, ih]
    rw [add_comm]

theorem sumList_add {α : Type v} (l : List α) (f g : α → R) :
    sumList l (fun x => add (f x) (g x)) = add (sumList l f) (sumList l g) := by
  induction l with
  | nil => simp [zero_add]
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    rw [add_assoc, add_left_comm (g x) (sumList xs f) (sumList xs g), ← add_assoc]

theorem sumList_neg {α : Type v} (l : List α) (f : α → R) :
    sumList l (fun x => neg (f x)) = neg (sumList l f) := by
  induction l with
  | nil => simp [neg_zero]
  | cons x xs ih => simp [ih, neg_add]

theorem sumList_sub {α : Type v} (l : List α) (f g : α → R) :
    sumList l (fun x => sub (f x) (g x)) = sub (sumList l f) (sumList l g) := by
  unfold sub
  rw [sumList_add, sumList_neg]

theorem sumList_mul_left {α : Type v} (l : List α) (c : R) (f : α → R) :
    sumList l (fun x => mul c (f x)) = mul c (sumList l f) := by
  induction l with
  | nil => simp [mul_zero]
  | cons x xs ih => simp [ih, left_distrib]

theorem sumList_mul_right {α : Type v} (l : List α) (f : α → R) (c : R) :
    sumList l (fun x => mul (f x) c) = mul (sumList l f) c := by
  induction l with
  | nil => simp [zero_mul]
  | cons x xs ih => simp [ih, right_distrib]

theorem prodList_mul {α : Type v} (l : List α) (f g : α → R) :
    prodList l (fun x => mul (f x) (g x)) = mul (prodList l f) (prodList l g) := by
  induction l with
  | nil => simp [one_mul]
  | cons x xs ih =>
    simp only [prodList_cons, ih]
    rw [mul_assoc, mul_left_comm (g x) (prodList xs f) (prodList xs g), ← mul_assoc]

theorem prodList_eq_zero_of_mem {α : Type v} {l : List α} {f : α → R} {a : α}
    (ha : a ∈ l) (h0 : f a = zero) : prodList l f = zero := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [prodList_cons]
    cases List.mem_cons.mp ha with
    | inl h => subst h; rw [h0, zero_mul]
    | inr h => rw [ih h, mul_zero]

theorem sumList_perm {α : Type v} {l1 l2 : List α} (h : l1.Perm l2) (f : α → R) :
    sumList l1 f = sumList l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodList_perm {α : Type v} {l1 l2 : List α} (h : l1.Perm l2) (f : α → R) :
    prodList l1 f = prodList l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [mul_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_flatMap {α : Type v} {β : Type w} (l : List α) (g : α → List β) (f : β → R) :
    sumList (l.flatMap g) f = sumList l (fun x => sumList (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sumList_append, ih]

theorem sumList_swap {α : Type v} {β : Type w} (l1 : List α) (l2 : List β) (f : α → β → R) :
    sumList l1 (fun x => sumList l2 (fun y => f x y)) =
    sumList l2 (fun y => sumList l1 (fun x => f x y)) := by
  induction l1 with
  | nil => simp [sumList_zero]
  | cons x xs ih => simp [sumList_add, ih]

theorem sumList_filter_add {α : Type v} (l : List α) (p : α → Bool) (f : α → R) :
    sumList l f = add (sumList (l.filter p) f) (sumList (l.filter (fun x => !p x)) f) := by
  induction l with
  | nil => simp [zero_add]
  | cons x xs ih =>
    simp only [sumList_cons, List.filter_cons]
    cases hp : p x with
    | true => simp [ih, add_assoc]
    | false => simp [ih, add_left_comm]

theorem sumList_filter_zero {α : Type v} (l : List α) (p : α → Bool) (f : α → R)
    (h : ∀ x ∈ l, p x = false → f x = zero) :
    sumList l f = sumList (l.filter p) f := by
  rw [sumList_filter_add l p f]
  have hz : sumList (l.filter (fun x => !p x)) f = zero := by
    rw [sumList_congr (g := fun _ => zero)]
    · exact sumList_zero _
    · intro x hx
      have ⟨hmem, hneg⟩ := List.mem_filter.mp hx
      have hpf : p x = false := by cases hp : p x <;> simp_all
      exact h x hmem hpf
  rw [hz, add_zero]

theorem sumList_eq_single {α : Type v} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → R) (hz : ∀ x ∈ l, x ≠ a → f x = zero) :
    sumList l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    simp only [sumList_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : sumList xs f = zero := by
        rw [sumList_congr (g := fun _ => zero)]
        · exact sumList_zero _
        · intro y hy
          exact hz y (by simp [hy]) (fun hyx => hxnot (hyx ▸ hy))
      rw [hrest, add_zero]
    · have hax : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      rw [hz x (by simp) hxa, zero_add]
      exact ih hxs hax (fun y hy hya => hz y (by simp [hy]) hya)

theorem prodList_extract {α : Type v} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → R) :
    prodList l f = mul (f a) (prodList (l.filter (fun x => decide (x ≠ a))) f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    simp only [prodList_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hfilt : xs.filter (fun y => decide (y ≠ x)) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [decide_eq_true_eq]
        intro hyx
        exact hxnot (hyx ▸ hy)
      rw [hfilt]
      simp
    · have hax : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp only [decide_eq_true hxa, ↓reduceIte, prodList_cons]
      rw [ih hxs hax, mul_left_comm]

theorem sumList_bijection {α : Type v} {β : Type w} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (g : α → β)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, g x = g y → x = y)
    (hmem : ∀ y, y ∈ l2 ↔ ∃ x ∈ l1, g x = y)
    (f : β → R) :
    sumList l1 (fun x => f (g x)) = sumList l2 f := by
  rw [← sumList_map]
  apply sumList_perm
  have hndm : (l1.map g).Nodup := nodup_map_inj_on hnd1 g hinj
  exact (List.perm_ext_iff_of_nodup hndm hnd2).mpr (fun y => by rw [List.mem_map, hmem])

theorem prodList_bijection {α : Type v} {β : Type w} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (g : α → β)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, g x = g y → x = y)
    (hmem : ∀ y, y ∈ l2 ↔ ∃ x ∈ l1, g x = y)
    (f : β → R) :
    prodList l1 (fun x => f (g x)) = prodList l2 f := by
  rw [← prodList_map]
  apply prodList_perm
  have hndm : (l1.map g).Nodup := nodup_map_inj_on hnd1 g hinj
  exact (List.perm_ext_iff_of_nodup hndm hnd2).mpr (fun y => by rw [List.mem_map, hmem])

end CRing

structure RingHom (R : Type u) (S : Type v) [CRing R] [CRing S] where
  toFun : R → S
  map_zero : toFun CRing.zero = CRing.zero
  map_one : toFun CRing.one = CRing.one
  map_add : ∀ a b, toFun (CRing.add a b) = CRing.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (CRing.mul a b) = CRing.mul (toFun a) (toFun b)

namespace RingHom

def id (R : Type u) [CRing R] : RingHom R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

variable {R : Type u} {S : Type v} [CRing R] [CRing S]

theorem map_neg (φ : RingHom R S) (a : R) :
    φ.toFun (CRing.neg a) = CRing.neg (φ.toFun a) := by
  symm
  apply CRing.neg_eq_of_add_eq_zero
  rw [← φ.map_add, CRing.add_right_neg, φ.map_zero]

theorem map_sub (φ : RingHom R S) (a b : R) :
    φ.toFun (CRing.sub a b) = CRing.sub (φ.toFun a) (φ.toFun b) := by
  unfold CRing.sub
  rw [φ.map_add, φ.map_neg]

theorem map_ofNat (φ : RingHom R S) (n : Nat) :
    φ.toFun (CRing.ofNat n) = CRing.ofNat n := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih => simp [CRing.ofNat, φ.map_add, φ.map_one, ih]

theorem map_pow (φ : RingHom R S) (a : R) (k : Nat) :
    φ.toFun (CRing.pow a k) = CRing.pow (φ.toFun a) k := by
  induction k with
  | zero => exact φ.map_one
  | succ k ih => simp [CRing.pow, φ.map_mul, ih]

theorem map_sumList (φ : RingHom R S) {α : Type w} (l : List α) (f : α → R) :
    φ.toFun (CRing.sumList l f) = CRing.sumList l (fun x => φ.toFun (f x)) := by
  induction l with
  | nil => exact φ.map_zero
  | cons x xs ih => simp [φ.map_add, ih]

theorem map_prodList (φ : RingHom R S) {α : Type w} (l : List α) (f : α → R) :
    φ.toFun (CRing.prodList l f) = CRing.prodList l (fun x => φ.toFun (f x)) := by
  induction l with
  | nil => exact φ.map_one
  | cons x xs ih => simp [φ.map_mul, ih]

end RingHom

/-! ## 2. `Int` and Prime Field `Fp p` -/

instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Decidable primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0

instance (p : Nat) : Decidable (IsPrime p) := by
  unfold IsPrime
  infer_instance

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.dvd_iff {p : Nat} (hp : IsPrime p) {d : Nat} (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hp_pos
  have hd_le : d ≤ p := Nat.le_of_dvd hp_pos hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = p
    · exact Or.inr h2
    · exfalso
      have hlt : d < p := by omega
      have hge : 2 ≤ d := by omega
      have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
      exact hp.2 ⟨d, hlt⟩ hge hmod

def Fp.modP (p a : Nat) : Nat :=
  if p ≤ 1 then 0 else a % p

theorem Fp.modP_idem (p a : Nat) : Fp.modP p (Fp.modP p a) = Fp.modP p a := by
  unfold Fp.modP
  split
  · rfl
  · exact Nat.mod_mod a p

/-- Modular integers `ℤ / pℤ` (trivial ring for `p ≤ 1`, field for prime `p`). -/
structure Fp (p : Nat) where
  val : Nat
  isNorm : val = Fp.modP p val
  deriving DecidableEq

namespace Fp

theorem ext {p : Nat} {a b : Fp p} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

def ofNat (p a : Nat) : Fp p :=
  ⟨modP p a, (modP_idem p a).symm⟩

def zero (p : Nat) : Fp p := ofNat p 0
def one (p : Nat) : Fp p := ofNat p 1

def add {p : Nat} (a b : Fp p) : Fp p := ofNat p (a.val + b.val)
def mul {p : Nat} (a b : Fp p) : Fp p := ofNat p (a.val * b.val)
def neg {p : Nat} (a : Fp p) : Fp p := ofNat p (p - a.val)
def sub {p : Nat} (a b : Fp p) : Fp p := add a (neg b)

theorem val_lt {p : Nat} (hp : 1 < p) (a : Fp p) : a.val < p := by
  have h := a.isNorm
  unfold modP at h
  have hnot : ¬ (p ≤ 1) := by omega
  simp [hnot] at h
  rw [h]
  exact Nat.mod_lt a.val (by omega)

theorem val_eq_zero_of_le_one {p : Nat} (hp : p ≤ 1) (a : Fp p) : a.val = 0 := by
  have h := a.isNorm
  unfold modP at h
  simp [hp] at h
  exact h

theorem ofNat_val_mod {p : Nat} (hp : 1 < p) (a : Nat) : (ofNat p a).val = a % p := by
  simp [ofNat, modP, show ¬ (p ≤ 1) by omega]

theorem ofNat_add (p a b : Nat) : add (ofNat p a) (ofNat p b) = ofNat p (a + b) := by
  apply ext
  by_cases hp : p ≤ 1
  · simp [add, ofNat, modP, hp]
  · simp [add, ofNat, modP, hp, Nat.add_mod]

theorem ofNat_mul (p a b : Nat) : mul (ofNat p a) (ofNat p b) = ofNat p (a * b) := by
  apply ext
  by_cases hp : p ≤ 1
  · simp [mul, ofNat, modP, hp]
  · simp [mul, ofNat, modP, hp, Nat.mul_mod]

instance (p : Nat) : CRing (Fp p) where
  zero := Fp.zero p
  one := Fp.one p
  add := Fp.add
  neg := Fp.neg
  mul := Fp.mul
  add_assoc a b c := by
    apply ext
    by_cases hp : p ≤ 1
    · simp [add, ofNat, modP, hp]
    · simp only [add, ofNat, modP, hp, ↓reduceIte]
      have h1 : ((a.val + b.val) % p + c.val) % p = (a.val + b.val + c.val) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (a.val + (b.val + c.val) % p) % p = (a.val + (b.val + c.val)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2, Nat.add_assoc]
  add_comm a b := by
    apply ext
    by_cases hp : p ≤ 1
    · simp [add, ofNat, modP, hp]
    · simp [add, ofNat, modP, hp, Nat.add_comm]
  zero_add a := by
    apply ext
    by_cases hp : p ≤ 1
    · rw [val_eq_zero_of_le_one hp, val_eq_zero_of_le_one hp]
    · have hlt := val_lt (by omega) a
      simp [zero, add, ofNat, modP, hp, Nat.mod_eq_of_lt hlt]
  add_left_neg a := by
    apply ext
    by_cases hp : p ≤ 1
    · simp [zero, add, ofNat, modP, hp]
    · have hlt := val_lt (by omega) a
      have hsum : (p - a.val) + a.val = p := by omega
      simp only [zero, add, neg, ofNat, modP, hp, ↓reduceIte, Nat.zero_mod]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.mod_self]
  mul_assoc a b c := by
    apply ext
    by_cases hp : p ≤ 1
    · simp [mul, ofNat, modP, hp]
    · simp only [mul, ofNat, modP, hp, ↓reduceIte]
      have h1 : ((a.val * b.val) % p * c.val) % p = (a.val * b.val * c.val) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : (a.val * ((b.val * c.val) % p)) % p = (a.val * (b.val * c.val)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, h2, Nat.mul_assoc]
  mul_comm a b := by
    apply ext
    by_cases hp : p ≤ 1
    · simp [mul, ofNat, modP, hp]
    · simp [mul, ofNat, modP, hp, Nat.mul_comm]
  one_mul a := by
    apply ext
    by_cases hp : p ≤ 1
    · rw [val_eq_zero_of_le_one hp, val_eq_zero_of_le_one hp]
    · have hlt := val_lt (by omega) a
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      simp [one, mul, ofNat, modP, hp, h1, Nat.mod_eq_of_lt hlt]
  left_distrib a b c := by
    apply ext
    by_cases hp : p ≤ 1
    · simp [add, mul, ofNat, modP, hp]
    · simp only [add, mul, ofNat, modP, hp, ↓reduceIte]
      have h1 : (a.val * ((b.val + c.val) % p)) % p = (a.val * (b.val + c.val)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : ((a.val * b.val) % p + (a.val * c.val) % p) % p =
          (a.val * b.val + a.val * c.val) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2, Nat.mul_add]

theorem cring_ofNat_eq (p n : Nat) : (CRing.ofNat n : Fp p) = Fp.ofNat p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fp.add (CRing.ofNat n) (Fp.one p) = Fp.ofNat p (n + 1)
    rw [ih, one, ofNat_add]

theorem ofNat_ne_zero {p : Nat} (hp : 1 < p) {k : Nat} (hk0 : 0 < k) (hkp : k < p) :
    Fp.ofNat p k ≠ CRing.zero := by
  intro h
  have hv := congrArg Fp.val h
  change (ofNat p k).val = (ofNat p 0).val at hv
  rw [ofNat_val_mod hp, ofNat_val_mod hp, Nat.mod_eq_of_lt hkp, Nat.zero_mod] at hv
  omega

theorem one_ne_zero {p : Nat} (hp : 1 < p) : (CRing.one : Fp p) ≠ CRing.zero :=
  ofNat_ne_zero hp (by omega) hp

/-- Extended Euclidean algorithm returning `(x, y)` with `a * x + b * y = gcd a b`. -/
def extGcd (a b : Nat) : Int × Int :=
  if _h : b = 0 then (1, 0)
  else
    let res := extGcd b (a % b)
    (res.2, res.1 - (a / b : Nat) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  unfold extGcd
  by_cases hb : b = 0
  · subst hb
    simp [Nat.gcd_zero_right]
  · simp only [hb, ↓reduceDIte]
    have hrec := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
    have hdiv : (a : Int) = (b : Int) * (a / b : Nat) + (a % b : Nat) := by
      have := Nat.div_add_mod a b
      omega
    rw [hgcd, ← hrec, hdiv]
    have h1 : ((b : Int) * ↑(a / b) + ↑(a % b)) * (extGcd b (a % b)).2 +
        (b : Int) * ((extGcd b (a % b)).1 - ↑(a / b) * (extGcd b (a % b)).2) =
        (b : Int) * (extGcd b (a % b)).1 + ↑(a % b) * (extGcd b (a % b)).2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_assoc,
          Int.mul_comm (b : Int) (↑(a / b) * (extGcd b (a % b)).2)]
      omega
    exact h1
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

private theorem ofNat_mod_eq_int_emod (a b : Nat) (hb : 0 < b) :
    ((a % b : Nat) : Int) = (a : Int) % (b : Int) := by
  have hdiv : (a : Int) = (b : Int) * (a / b : Nat) + (a % b : Nat) := by
    have := Nat.div_add_mod a b; omega
  have hlt : ((a % b : Nat) : Int) < (b : Int) := by
    have := Nat.mod_lt a hb; omega
  rw [hdiv, Int.mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) hlt]

def ofInt (p : Nat) (z : Int) : Fp p :=
  if p ≤ 1 then Fp.zero p
  else Fp.ofNat p ((z % (p : Int)).toNat)

/-- Multiplicative inverse in `Fp p` (valid when `IsPrime p` and `a ≠ 0`). -/
def inv {p : Nat} (a : Fp p) : Fp p :=
  Fp.ofInt p (extGcd a.val p).1

theorem mul_inv {p : Nat} (hp : IsPrime p) {a : Fp p} (ha : a ≠ CRing.zero) :
    CRing.mul a (inv a) = CRing.one := by
  have hp1 : 1 < p := by have := hp.1; omega
  have hlt : a.val < p := val_lt hp1 a
  have hpos : 0 < a.val := by
    cases h : a.val with
    | zero =>
      exfalso
      apply ha
      apply ext
      rw [h]
      change 0 = (ofNat p 0).val
      rw [ofNat_val_mod hp1, Nat.zero_mod]
    | succ _ => omega
  have hgcd : Nat.gcd a.val p = 1 := by
    have hdvd : Nat.gcd a.val p ∣ p := Nat.gcd_dvd_right a.val p
    cases hp.dvd_iff hdvd with
    | inl h1 => exact h1
    | inr hp_eq =>
      exfalso
      have hda : p ∣ a.val := by
        have hgl := Nat.gcd_dvd_left a.val p
        rw [hp_eq] at hgl
        exact hgl
      have hle : p ≤ a.val := Nat.le_of_dvd hpos hda
      omega
  have hbez := extGcd_spec a.val p
  rw [hgcd] at hbez
  have hpz : (0 : Int) < (p : Int) := by omega
  have hxm_nonneg : 0 ≤ (extGcd a.val p).1 % (p : Int) := Int.emod_nonneg _ (by omega)
  have hxm_lt : (extGcd a.val p).1 % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ hpz
  have htoNat : (((extGcd a.val p).1 % (p : Int)).toNat : Int) = (extGcd a.val p).1 % (p : Int) :=
    Int.toNat_of_nonneg hxm_nonneg
  have hcongr : ((a.val : Int) * ((extGcd a.val p).1 % (p : Int))) % (p : Int) = 1 % (p : Int) := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have heq : (a.val : Int) * (extGcd a.val p).1 = 1 - (p : Int) * (extGcd a.val p).2 := by omega
    rw [heq]
    have hrew : (1 - (p : Int) * (extGcd a.val p).2) % (p : Int) =
        (1 + (p : Int) * (-(extGcd a.val p).2)) % (p : Int) := by
      congr 1; rw [Int.mul_neg]; omega
    rw [hrew, Int.add_mul_emod_self_left]
  apply ext
  change (ofNat p (a.val * (inv a).val)).val = (ofNat p 1).val
  have hinv_val : (inv a).val = ((extGcd a.val p).1 % (p : Int)).toNat := by
    unfold inv ofInt
    have hnot : ¬ (p ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    rw [ofNat_val_mod hp1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ofNat_val_mod hp1, ofNat_val_mod hp1, hinv_val]
  have hmod_int : (((a.val * ((extGcd a.val p).1 % (p : Int)).toNat) % p : Nat) : Int) =
      ((1 % p : Nat) : Int) := by
    rw [ofNat_mod_eq_int_emod _ _ (by omega), ofNat_mod_eq_int_emod _ _ (by omega),
        Int.natCast_mul, htoNat, hcongr]
    rfl
  exact Int.ofNat.inj hmod_int

theorem inv_mul {p : Nat} (hp : IsPrime p) {a : Fp p} (ha : a ≠ CRing.zero) :
    CRing.mul (inv a) a = CRing.one := by
  rw [CRing.mul_comm, mul_inv hp ha]

theorem mul_eq_zero {p : Nat} (hp : IsPrime p) {a b : Fp p}
    (h : CRing.mul a b = CRing.zero) : a = CRing.zero ∨ b = CRing.zero := by
  by_cases ha : a = CRing.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (CRing.mul (inv a)) h
    rw [← CRing.mul_assoc, inv_mul hp ha, CRing.one_mul, CRing.mul_zero] at h1
    exact h1

theorem prodList_ne_zero {p : Nat} (hp : IsPrime p) {α : Type v} {l : List α} {f : α → Fp p}
    (h : ∀ x ∈ l, f x ≠ CRing.zero) : CRing.prodList l f ≠ CRing.zero := by
  induction l with
  | nil => exact one_ne_zero (by have := hp.1; omega)
  | cons x xs ih =>
    intro hz
    cases mul_eq_zero hp hz with
    | inl hx => exact h x (by simp) hx
    | inr hxs => exact ih (fun y hy => h y (by simp [hy])) hxs

end Fp

/-! ## 3. Finite Permutations, `det`, and `perm` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_self {n : Nat} (a x : Fin n) : swapFin a a x = x := by
  unfold swapFin
  split <;> simp_all

theorem swapFin_left {n : Nat} (a b : Fin n) : swapFin a b a = b := by
  simp [swapFin]

theorem swapFin_right {n : Nat} (a b : Fin n) : swapFin a b b = a := by
  unfold swapFin
  split
  · next h => exact h
  · simp

theorem swapFin_other {n : Nat} {a b x : Fin n} (ha : x ≠ a) (hb : x ≠ b) :
    swapFin a b x = x := by
  simp [swapFin, ha, hb]

theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa; simp only [↓reduceIte]; split <;> simp_all
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

theorem swapFin_comm {n : Nat} (a b x : Fin n) : swapFin a b x = swapFin b a x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa; split <;> simp_all
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

/-- Bijections on `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

theorem ext {n : Nat} {σ τ : Perm n} (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  cases σ with
  | mk f1 g1 hl1 hr1 =>
    cases τ with
    | mk f2 g2 hl2 hr2 =>
      have hf : f1 = f2 := funext h
      subst hf
      have hg : g1 = g2 := by
        funext y
        have h1 : f1 (g1 y) = f1 (g2 y) := by rw [hr1, hr2]
        have h2 := congrArg g1 h1
        rw [hl1, hl1] at h2
        exact h2
      subst hg
      rfl

instance (n : Nat) : DecidableEq (Perm n) := fun σ τ =>
  if h : ∀ x : Fin n, σ.toFun x = τ.toFun x then
    isTrue (Perm.ext h)
  else
    isFalse (fun heq => h (fun x => by rw [heq]))

theorem inj {n : Nat} (σ : Perm n) {x y : Fin n} (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at this
  exact this

def id {n : Nat} : Perm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

def comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun := fun x => σ.toFun (τ.toFun x)
  invFun := fun x => τ.invFun (σ.invFun x)
  left_inv := fun x => by simp [σ.left_inv, τ.left_inv]
  right_inv := fun x => by simp [σ.right_inv, τ.right_inv]

def swap {n : Nat} (a b : Fin n) : Perm n where
  toFun := swapFin a b
  invFun := swapFin a b
  left_inv := swapFin_invol a b
  right_inv := swapFin_invol a b

@[simp] theorem id_apply {n : Nat} (x : Fin n) : (Perm.id : Perm n).toFun x = x := rfl
@[simp] theorem inv_apply {n : Nat} (σ : Perm n) (x : Fin n) : σ.inv.toFun x = σ.invFun x := rfl
@[simp] theorem comp_apply {n : Nat} (σ τ : Perm n) (x : Fin n) :
    (σ.comp τ).toFun x = σ.toFun (τ.toFun x) := rfl
@[simp] theorem swap_apply {n : Nat} (a b x : Fin n) : (swap a b).toFun x = swapFin a b x := rfl

theorem comp_assoc {n : Nat} (σ τ ρ : Perm n) :
    (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) := Perm.ext (fun _ => rfl)

theorem id_comp {n : Nat} (σ : Perm n) : Perm.id.comp σ = σ := Perm.ext (fun _ => rfl)
theorem comp_id {n : Nat} (σ : Perm n) : σ.comp Perm.id = σ := Perm.ext (fun _ => rfl)
theorem inv_comp_self {n : Nat} (σ : Perm n) : σ.inv.comp σ = Perm.id :=
  Perm.ext (fun x => σ.left_inv x)
theorem self_comp_inv {n : Nat} (σ : Perm n) : σ.comp σ.inv = Perm.id :=
  Perm.ext (fun x => σ.right_inv x)
theorem inv_inv {n : Nat} (σ : Perm n) : σ.inv.inv = σ := Perm.ext (fun _ => rfl)
theorem inv_comp {n : Nat} (σ τ : Perm n) : (σ.comp τ).inv = τ.inv.comp σ.inv :=
  Perm.ext (fun _ => rfl)
theorem swap_self {n : Nat} (a : Fin n) : swap a a = Perm.id :=
  Perm.ext (fun x => swapFin_self a x)
theorem swap_comm {n : Nat} (a b : Fin n) : swap a b = swap b a :=
  Perm.ext (fun x => swapFin_comm a b x)
theorem swap_inv {n : Nat} (a b : Fin n) : (swap a b).inv = swap a b :=
  Perm.ext (fun _ => rfl)
theorem swap_comp_swap {n : Nat} (a b : Fin n) : (swap a b).comp (swap a b) = Perm.id :=
  Perm.ext (fun x => swapFin_invol a b x)

/-- Embed `Perm n` into `Perm (n + 1)` by fixing `Fin.last n`. -/
def embed {n : Nat} (σ : Perm n) : Perm (n + 1) where
  toFun := fun x =>
    if h : x.val < n then (σ.toFun ⟨x.val, h⟩).castSucc else Fin.last n
  invFun := fun x =>
    if h : x.val < n then (σ.invFun ⟨x.val, h⟩).castSucc else Fin.last n
  left_inv := fun x => by
    by_cases h : x.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, σ.left_inv]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl]
      exact Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
  right_inv := fun x => by
    by_cases h : x.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.isLt, σ.right_inv]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl]
      exact Fin.ext (by have := x.isLt; simp [Fin.last]; omega)

theorem embed_castSucc {n : Nat} (σ : Perm n) (i : Fin n) :
    σ.embed.toFun i.castSucc = (σ.toFun i).castSucc := by
  simp [embed, i.isLt]

theorem embed_last {n : Nat} (σ : Perm n) :
    σ.embed.toFun (Fin.last n) = Fin.last n := by
  simp [embed]

theorem embed_inj {n : Nat} {σ τ : Perm n} (h : σ.embed = τ.embed) : σ = τ := by
  apply Perm.ext
  intro i
  have hi := congrArg (fun p => p.toFun i.castSucc) h
  rw [embed_castSucc, embed_castSucc] at hi
  exact Fin.ext (by simpa using congrArg Fin.val hi)

/-- Complete duplicate-free enumeration of all permutations of `Fin n`. -/
def allPerms : (n : Nat) → List (Perm n)
  | 0 => [Perm.id]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun k =>
      (allPerms n).map fun σ => (Perm.swap k (Fin.last n)).comp σ.embed

theorem mem_allPerms {n : Nat} (τ : Perm n) : τ ∈ allPerms n := by
  induction n with
  | zero =>
    simp only [allPerms, List.mem_singleton]
    exact Perm.ext (fun x => Fin.elim0 x)
  | succ n ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    let k := τ.toFun (Fin.last n)
    let ρ := (Perm.swap k (Fin.last n)).comp τ
    have hfix : ρ.toFun (Fin.last n) = Fin.last n := by
      simp [ρ, k, swapFin_left]
    have hfix_inv : ρ.invFun (Fin.last n) = Fin.last n := by
      have := congrArg ρ.invFun hfix
      rw [ρ.left_inv] at this
      exact this.symm
    have hlt_to : ∀ i : Fin n, (ρ.toFun i.castSucc).val < n := fun i => by
      have hne : ρ.toFun i.castSucc ≠ Fin.last n := by
        intro heq
        have := ρ.inj (heq.trans hfix.symm)
        have hv := congrArg Fin.val this
        simp at hv
        omega
      have hlt := (ρ.toFun i.castSucc).isLt
      have : (ρ.toFun i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    have hlt_inv : ∀ i : Fin n, (ρ.invFun i.castSucc).val < n := fun i => by
      have hne : ρ.invFun i.castSucc ≠ Fin.last n := by
        intro heq
        have := ρ.inv.inj (heq.trans hfix_inv.symm)
        have hv := congrArg Fin.val this
        simp at hv
        omega
      have hlt := (ρ.invFun i.castSucc).isLt
      have : (ρ.invFun i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let σ : Perm n := {
      toFun := fun i => ⟨(ρ.toFun i.castSucc).val, hlt_to i⟩
      invFun := fun i => ⟨(ρ.invFun i.castSucc).val, hlt_inv i⟩
      left_inv := fun i => by
        apply Fin.ext
        have h1 : (⟨(ρ.toFun i.castSucc).val, hlt_to i⟩ : Fin n).castSucc = ρ.toFun i.castSucc :=
          Fin.ext rfl
        change (ρ.invFun (⟨(ρ.toFun i.castSucc).val, hlt_to i⟩ : Fin n).castSucc).val = i.val
        rw [h1, ρ.left_inv]
        rfl
      right_inv := fun i => by
        apply Fin.ext
        have h1 : (⟨(ρ.invFun i.castSucc).val, hlt_inv i⟩ : Fin n).castSucc = ρ.invFun i.castSucc :=
          Fin.ext rfl
        change (ρ.toFun (⟨(ρ.invFun i.castSucc).val, hlt_inv i⟩ : Fin n).castSucc).val = i.val
        rw [h1, ρ.right_inv]
        rfl
    }
    have hσ_emb : σ.embed = ρ := by
      apply Perm.ext
      intro x
      by_cases hx : x.val < n
      · have hx' : x = (⟨x.val, hx⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hx', embed_castSucc]
        exact Fin.ext rfl
      · have hx' : x = Fin.last n := Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
        rw [hx', embed_last, hfix]
    refine ⟨k, List.mem_finRange k, σ, ih σ, ?_⟩
    rw [hσ_emb]
    show (Perm.swap k (Fin.last n)).comp ((Perm.swap k (Fin.last n)).comp τ) = τ
    rw [← comp_assoc, swap_comp_swap, id_comp]

theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => simp [allPerms]
  | succ n ih =>
    unfold allPerms
    apply nodup_flatMap_of_disjoint (List.nodup_finRange (n + 1))
    · intro k _
      apply nodup_map_inj_on ih
      intro σ _ τ _ h
      have h1 := congrArg (fun p => (Perm.swap k (Fin.last n)).comp p) h
      rw [← comp_assoc, ← comp_assoc, swap_comp_swap, id_comp, id_comp] at h1
      exact embed_inj h1
    · intro k1 _ k2 _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨σ1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨σ2, _, hEq⟩
      have hlast := congrArg (fun q => q.toFun (Fin.last n)) hEq
      simp only [comp_apply, embed_last, swap_apply, swapFin_right] at hlast
      exact hne hlast.symm

theorem allPerms_length (n : Nat) : (allPerms n).length = fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold allPerms fact
    rw [List.length_flatMap]
    have hsum : ∀ (l : List (Fin (n + 1))),
        (l.map (fun k => ((allPerms n).map (fun σ => (Perm.swap k (Fin.last n)).comp σ.embed)).length)).sum =
        l.length * fact n := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ihxs =>
        rw [List.map_cons, List.sum_cons, List.length_map, ih, ihxs, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hsum, List.length_finRange]

/-- Count of inversions `(i, j)` with `i < j` and `σ j < σ i`. -/
def invCount {n : Nat} (σ : Perm n) : Nat :=
  ((List.finRange n).flatMap fun i =>
    (List.finRange n).filter fun j =>
      decide (i.val < j.val ∧ (σ.toFun j).val < (σ.toFun i).val)).length

/-- Parity of a permutation: `false` = even (`+1`), `true` = odd (`-1`). -/
def permParity {n : Nat} (σ : Perm n) : Bool :=
  invCount σ % 2 == 1

def permSign {R : Type u} [CRing R] {n : Nat} (σ : Perm n) : R :=
  if permParity σ then CRing.neg CRing.one else CRing.one

theorem permParity_id {n : Nat} : permParity (Perm.id : Perm n) = false := by
  have h0 : invCount (Perm.id : Perm n) = 0 := by
    unfold invCount
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    intro i _
    rw [List.filter_eq_nil_iff]
    intro j _
    simp only [id_apply]
    intro hdec
    have hlt := of_decide_eq_true hdec
    omega
  unfold permParity
  rw [h0]
  rfl

theorem permSign_id {R : Type u} [CRing R] {n : Nat} :
    permSign (R := R) (Perm.id : Perm n) = CRing.one := by
  simp [permSign, permParity_id]

private def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

private theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  apply nodup_flatMap_of_disjoint (List.nodup_finRange n)
  · intro i _
    apply nodup_map_inj_on (List.nodup_finRange n)
    intro a _ b _ h
    exact (Prod.mk.inj h).2
  · intro i1 _ i2 _ hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨j1, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨j2, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private theorem mem_allPairs {n : Nat} (p : Fin n × Fin n) : p ∈ allPairs n := by
  unfold allPairs
  rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private theorem invCount_eq_filter_allPairs {n : Nat} (σ : Perm n) :
    invCount σ =
      ((allPairs n).filter fun p =>
        decide (p.1.val < p.2.val ∧ (σ.toFun p.2).val < (σ.toFun p.1).val)).length := by
  unfold invCount allPairs
  rw [List.filter_flatMap, List.length_flatMap, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.filter_map, List.length_map]
  rfl

private theorem list_filter_length_eq_of_bij {α β : Type} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (g : α → β)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, g x = g y → x = y)
    (hmem : ∀ y, y ∈ l2 ↔ ∃ x ∈ l1, g x = y) :
    l1.length = l2.length := by
  have hndm : (l1.map g).Nodup := nodup_map_inj_on hnd1 g hinj
  have hperm : (l1.map g).Perm l2 :=
    (List.perm_ext_iff_of_nodup hndm hnd2).mpr (fun y => by rw [List.mem_map, hmem])
  rw [← List.length_map (f := g), hperm.length_eq]

theorem invCount_inv {n : Nat} (σ : Perm n) : invCount σ.inv = invCount σ := by
  rw [invCount_eq_filter_allPairs, invCount_eq_filter_allPairs]
  apply list_filter_length_eq_of_bij (nodup_filter _ (allPairs_nodup n))
    (nodup_filter _ (allPairs_nodup n)) (fun p => (σ.invFun p.2, σ.invFun p.1))
  · intro x _ y _ h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    exact Prod.ext (σ.inv.inj h2) (σ.inv.inj h1)
  · intro q
    rw [List.mem_filter]
    constructor
    · intro ⟨_, hq⟩
      have ⟨h1, h2⟩ := of_decide_eq_true hq
      refine ⟨(σ.toFun q.2, σ.toFun q.1), ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨mem_allPairs _, decide_eq_true ⟨h2, ?_⟩⟩
        simpa [inv_apply, σ.left_inv] using h1
      · simp [σ.left_inv]
    · rintro ⟨p, hp, rfl⟩
      have ⟨h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
      refine ⟨mem_allPairs _, decide_eq_true ⟨h2, ?_⟩⟩
      simpa [inv_apply, σ.right_inv] using h1

theorem permParity_inv {n : Nat} (σ : Perm n) : permParity σ.inv = permParity σ := by
  simp [permParity, invCount_inv]

theorem permSign_inv {R : Type u} [CRing R] {n : Nat} (σ : Perm n) :
    permSign (R := R) σ.inv = permSign σ := by
  simp [permSign, permParity_inv]

theorem invCount_embed {n : Nat} (σ : Perm n) : invCount σ.embed = invCount σ := by
  rw [invCount_eq_filter_allPairs, invCount_eq_filter_allPairs]
  symm
  apply list_filter_length_eq_of_bij (nodup_filter _ (allPairs_nodup n))
    (nodup_filter _ (allPairs_nodup (n + 1)))
    (fun p => (p.1.castSucc, p.2.castSucc))
  · intro x _ y _ h
    have h1 := congrArg Fin.val (Prod.mk.inj h).1
    have h2 := congrArg Fin.val (Prod.mk.inj h).2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro q
    rw [List.mem_filter]
    constructor
    · intro ⟨_, hq⟩
      have ⟨h1, h2⟩ := of_decide_eq_true hq
      have hq2_lt : q.2.val < n := by
        by_cases hlt : q.2.val < n
        · exact hlt
        · exfalso
          have hq2 : q.2 = Fin.last n := Fin.ext (by have := q.2.isLt; simp [Fin.last]; omega)
          rw [hq2, embed_last] at h2
          have hlt' := (σ.embed.toFun q.1).isLt
          simp at h2
          omega
      have hq1_lt : q.1.val < n := by omega
      let i1 : Fin n := ⟨q.1.val, hq1_lt⟩
      let i2 : Fin n := ⟨q.2.val, hq2_lt⟩
      have hq1 : q.1 = i1.castSucc := Fin.ext rfl
      have hq2 : q.2 = i2.castSucc := Fin.ext rfl
      refine ⟨(i1, i2), ?_, Prod.ext hq1.symm hq2.symm⟩
      rw [List.mem_filter]
      refine ⟨mem_allPairs _, decide_eq_true ⟨h1, ?_⟩⟩
      rw [hq1, hq2, embed_castSucc, embed_castSucc] at h2
      simpa using h2
    · rintro ⟨p, hp, rfl⟩
      have ⟨h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp hp).2
      refine ⟨mem_allPairs _, decide_eq_true ?_⟩
      rw [embed_castSucc, embed_castSucc]
      exact ⟨h1, h2⟩

theorem permParity_embed {n : Nat} (σ : Perm n) : permParity σ.embed = permParity σ := by
  simp [permParity, invCount_embed]

theorem permSign_embed {R : Type u} [CRing R] {n : Nat} (σ : Perm n) :
    permSign (R := R) σ.embed = permSign σ := by
  simp [permSign, permParity_embed]

/-- Composing on the right with an adjacent transposition flips parity. -/
theorem permParity_comp_adj {n : Nat} (σ : Perm n) (k : Nat) (hk : k + 1 < n) :
    permParity (σ.comp (Perm.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) = !permParity σ := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  let τ := σ.comp (Perm.swap a b)
  let Pσ (p : Fin n × Fin n) : Bool :=
    decide (p.1.val < p.2.val ∧ (σ.toFun p.2).val < (σ.toFun p.1).val)
  let Pτ (p : Fin n × Fin n) : Bool :=
    decide (p.1.val < p.2.val ∧ (τ.toFun p.2).val < (τ.toFun p.1).val)
  have hrest :
      ((allPairs n).filter (fun p => Pτ p && decide (p ≠ (a, b)))).length =
      ((allPairs n).filter (fun p => Pσ p && decide (p ≠ (a, b)))).length := by
    apply list_filter_length_eq_of_bij (nodup_filter _ (allPairs_nodup n))
      (nodup_filter _ (allPairs_nodup n))
      (fun p => (swapFin a b p.1, swapFin a b p.2))
    · intro x _ y _ h
      have h1 := congrArg (swapFin a b) (Prod.mk.inj h).1
      have h2 := congrArg (swapFin a b) (Prod.mk.inj h).2
      rw [swapFin_invol, swapFin_invol] at h1 h2
      exact Prod.ext h1 h2
    · intro q
      have hswap_ord : ∀ p : Fin n × Fin n, p.1.val < p.2.val → p ≠ (a, b) →
          (swapFin a b p.1).val < (swapFin a b p.2).val := by
        intro ⟨x, y⟩ hxy hne
        have hne_ab : ¬ (x = a ∧ y = b) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        unfold swapFin
        by_cases hxa : x = a <;> by_cases hxb : x = b <;>
          by_cases hya : y = a <;> by_cases hyb : y = b <;>
          simp_all [a, b, Fin.ext_iff] <;> omega
      have hswap_ne : ∀ p : Fin n × Fin n, p.1.val < p.2.val → p ≠ (a, b) →
          (swapFin a b p.1, swapFin a b p.2) ≠ (a, b) := by
        intro ⟨x, y⟩ hxy _ heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have hx : x = b := by
          have := congrArg (swapFin a b) h1
          rw [swapFin_invol, swapFin_left] at this; exact this
        have hy : y = a := by
          have := congrArg (swapFin a b) h2
          rw [swapFin_invol, swapFin_right] at this; exact this
        subst hx; subst hy
        simp [a, b] at hxy
        omega
      rw [List.mem_filter]
      constructor
      · intro ⟨_, hq⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Pσ] at hq
        rcases hq with ⟨⟨h1, h2⟩, hne⟩
        refine ⟨(swapFin a b q.1, swapFin a b q.2), ?_, by simp [swapFin_invol]⟩
        rw [List.mem_filter]
        refine ⟨mem_allPairs _, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Pτ]
        refine ⟨⟨hswap_ord q h1 hne, ?_⟩, hswap_ne q h1 hne⟩
        simpa [τ, comp_apply, swap_apply, swapFin_invol] using h2
      · rintro ⟨p, hp, rfl⟩
        have hpf := (List.mem_filter.mp hp).2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Pτ] at hpf
        rcases hpf with ⟨⟨h1, h2⟩, hne⟩
        refine ⟨mem_allPairs _, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Pσ]
        refine ⟨⟨hswap_ord p h1 hne, ?_⟩, hswap_ne p h1 hne⟩
        simpa [τ, comp_apply, swap_apply] using h2
  have hsplit : ∀ (P : Fin n × Fin n → Bool),
      ((allPairs n).filter P).length =
      ((allPairs n).filter (fun p => P p && decide (p ≠ (a, b)))).length +
      (if P (a, b) then 1 else 0) := by
    intro P
    have hfilter : ∀ (l : List (Fin n × Fin n)), l.Nodup → (a, b) ∈ l →
        (l.filter P).length =
        (l.filter (fun p => P p && decide (p ≠ (a, b)))).length +
        (if P (a, b) then 1 else 0) := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
        have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
        by_cases hx : x = (a, b)
        · subst hx
          have heq_f : xs.filter (fun p => P p && decide (p ≠ (a, b))) = xs.filter P := by
            apply List.filter_congr
            intro y hy
            have hne : y ≠ (a, b) := fun h => hxnot (h ▸ hy)
            simp [hne]
          rw [List.filter_cons, List.filter_cons, heq_f]
          cases hP : P (a, b) <;> simp
        · have hmem' : (a, b) ∈ xs := by
            cases List.mem_cons.mp hmem with
            | inl h => exact absurd h.symm hx
            | inr h => exact h
          have ih' := ih hxs hmem'
          rw [List.filter_cons, List.filter_cons]
          cases hP : P x <;> simp [hx, ih'] <;> omega
    exact hfilter (allPairs n) (allPairs_nodup n) (mem_allPairs (a, b))
  have hσ_len := hsplit Pσ
  have hτ_len := hsplit Pτ
  rw [← invCount_eq_filter_allPairs σ] at hσ_len
  rw [← invCount_eq_filter_allPairs τ] at hτ_len
  have hab_ne : σ.toFun a ≠ σ.toFun b := fun h => by
    have := σ.inj h
    have hv := congrArg Fin.val this
    simp [a, b] at hv
  have hval_ne : (σ.toFun a).val ≠ (σ.toFun b).val := fun h => hab_ne (Fin.ext h)
  have hPσ_ab : Pσ (a, b) = decide ((σ.toFun b).val < (σ.toFun a).val) := by
    simp [Pσ, a, b]
  have hPτ_ab : Pτ (a, b) = decide ((σ.toFun a).val < (σ.toFun b).val) := by
    simp [Pτ, τ, comp_apply, swap_apply, swapFin_left, swapFin_right, a, b]
  unfold permParity
  change (invCount τ % 2 == 1) = !(invCount σ % 2 == 1)
  rw [hτ_len, hσ_len, hrest, hPσ_ab, hPτ_ab]
  by_cases hlt : (σ.toFun b).val < (σ.toFun a).val
  · have hnot : ¬ ((σ.toFun a).val < (σ.toFun b).val) := by omega
    simp only [hlt, hnot, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    have : (((allPairs n).filter fun p => Pσ p && decide (p ≠ (a, b))).length + 1) % 2 =
        1 - (((allPairs n).filter fun p => Pσ p && decide (p ≠ (a, b))).length % 2) := by omega
    rw [this]
    cases hmod : ((allPairs n).filter fun p => Pσ p && decide (p ≠ (a, b))).length % 2 with
    | zero => rfl
    | succ r =>
      have : r = 0 := by omega
      subst this; rfl
  · have hlt2 : (σ.toFun a).val < (σ.toFun b).val := by omega
    simp only [hlt, hlt2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    have : (((allPairs n).filter fun p => Pσ p && decide (p ≠ (a, b))).length + 1) % 2 =
        1 - (((allPairs n).filter fun p => Pσ p && decide (p ≠ (a, b))).length % 2) := by omega
    rw [this]
    cases hmod : ((allPairs n).filter fun p => Pσ p && decide (p ≠ (a, b))).length % 2 with
    | zero => rfl
    | succ r =>
      have : r = 0 := by omega
      subst this; rfl

theorem permParity_comp_swap_lt {n : Nat} (σ : Perm n) (a b : Fin n) (hab : a.val < b.val) :
    permParity (σ.comp (Perm.swap a b)) = !permParity σ := by
  have haux : ∀ d : Nat, ∀ (σ : Perm n) (a b : Fin n), b.val = a.val + d + 1 →
      permParity (σ.comp (Perm.swap a b)) = !permParity σ := by
    intro d
    induction d with
    | zero =>
      intro σ a b hd
      have hk : a.val + 1 < n := by omega
      have hb : b = ⟨a.val + 1, hk⟩ := Fin.ext (by omega)
      have ha : a = ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [hb]
      have h1 := permParity_comp_adj σ a.val hk
      have heq : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
      rw [heq] at h1
      exact h1
    | succ d ih =>
      intro σ a b hd
      have hk : a.val + 1 < n := by omega
      let a1 : Fin n := ⟨a.val + 1, hk⟩
      have ha_ne_a1 : a ≠ a1 := fun h => by have := congrArg Fin.val h; simp [a1] at this
      have ha1_ne_b : a1 ≠ b := fun h => by have := congrArg Fin.val h; simp [a1] at this; omega
      have ha_ne_b : a ≠ b := fun h => by have := congrArg Fin.val h; omega
      have hdecomp : Perm.swap a b = ((Perm.swap a a1).comp (Perm.swap a1 b)).comp (Perm.swap a a1) := by
        apply Perm.ext
        intro x
        simp only [comp_apply, swap_apply]
        by_cases hxa : x = a
        · rw [hxa, swapFin_left, swapFin_left, swapFin_left, swapFin_other ha_ne_b.symm ha1_ne_b.symm]
        · by_cases hxa1 : x = a1
          · rw [hxa1, swapFin_other ha_ne_a1.symm ha1_ne_b, swapFin_right, swapFin_other ha_ne_a1 ha_ne_b, swapFin_left]
          · by_cases hxb : x = b
            · rw [hxb, swapFin_right, swapFin_other ha_ne_b.symm ha1_ne_b.symm, swapFin_right, swapFin_right]
            · rw [swapFin_other hxa hxb, swapFin_other hxa hxa1, swapFin_other hxa1 hxb, swapFin_other hxa hxa1]
      rw [hdecomp, ← comp_assoc, ← comp_assoc]
      have hadj : ∀ ρ : Perm n, permParity (ρ.comp (Perm.swap a a1)) = !permParity ρ := fun ρ => by
        have h1 := permParity_comp_adj ρ a.val hk
        have heq : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
        rw [heq] at h1
        exact h1
      rw [hadj, ih (σ.comp (Perm.swap a a1)) a1 b (by simp [a1]; omega), hadj]
      cases permParity σ <;> rfl
  exact haux (b.val - a.val - 1) σ a b (by omega)

theorem permParity_comp_swap {n : Nat} (σ : Perm n) (a b : Fin n) (hab : a ≠ b) :
    permParity (σ.comp (Perm.swap a b)) = !permParity σ := by
  by_cases hlt : a.val < b.val
  · exact permParity_comp_swap_lt σ a b hlt
  · have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    rw [swap_comm]
    exact permParity_comp_swap_lt σ b a hgt

theorem permParity_swap_comp {n : Nat} (a b : Fin n) (hab : a ≠ b) (σ : Perm n) :
    permParity ((Perm.swap a b).comp σ) = !permParity σ := by
  rw [← permParity_inv ((Perm.swap a b).comp σ), inv_comp, swap_inv,
      permParity_comp_swap σ.inv a b hab, permParity_inv]

theorem permSign_comp_swap {R : Type u} [CRing R] {n : Nat} (σ : Perm n)
    (a b : Fin n) (hab : a ≠ b) :
    permSign (R := R) (σ.comp (Perm.swap a b)) = CRing.neg (permSign σ) := by
  unfold permSign
  rw [permParity_comp_swap σ a b hab]
  cases permParity σ <;> simp [CRing.neg_neg]

theorem permSign_swap_comp {R : Type u} [CRing R] {n : Nat}
    (a b : Fin n) (hab : a ≠ b) (σ : Perm n) :
    permSign (R := R) ((Perm.swap a b).comp σ) = CRing.neg (permSign σ) := by
  unfold permSign
  rw [permParity_swap_comp a b hab σ]
  cases permParity σ <;> simp [CRing.neg_neg]

end Perm

/-! ## 4. Matrix Determinant `det` and Permanent `perm` -/

abbrev Matrix (n : Nat) (R : Type u) := Fin n → Fin n → R

def prodTerm {R : Type u} [CRing R] {n : Nat} (σ : Perm n) (M : Matrix n R) : R :=
  CRing.prodList (List.finRange n) (fun i => M i (σ.toFun i))

def det {R : Type u} [CRing R] {n : Nat} (M : Matrix n R) : R :=
  CRing.sumList (Perm.allPerms n) (fun σ => CRing.mul (Perm.permSign σ) (prodTerm σ M))

def perm {R : Type u} [CRing R] {n : Nat} (M : Matrix n R) : R :=
  CRing.sumList (Perm.allPerms n) (fun σ => prodTerm σ M)

def transpose {R : Type u} {n : Nat} (M : Matrix n R) : Matrix n R :=
  fun i j => M j i

def swapRows {R : Type u} {n : Nat} (a b : Fin n) (M : Matrix n R) : Matrix n R :=
  fun i j => M (swapFin a b i) j

def swapCols {R : Type u} {n : Nat} (a b : Fin n) (M : Matrix n R) : Matrix n R :=
  fun i j => M i (swapFin a b j)

def scaleRow {R : Type u} [CRing R] {n : Nat} (r : Fin n) (c : R) (M : Matrix n R) : Matrix n R :=
  fun i j => if i = r then CRing.mul c (M i j) else M i j

def addRowMul {R : Type u} [CRing R] {n : Nat} (dst src : Fin n) (c : R) (M : Matrix n R) : Matrix n R :=
  fun i j => if i = dst then CRing.add (M dst j) (CRing.mul c (M src j)) else M i j

def addColMul {R : Type u} [CRing R] {n : Nat} (dst src : Fin n) (c : R) (M : Matrix n R) : Matrix n R :=
  fun i j => if j = dst then CRing.add (M i dst) (CRing.mul c (M i src)) else M i j

theorem RingHom.map_prodTerm {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) {n : Nat} (σ : Perm n) (M : Matrix n R) :
    φ.toFun (prodTerm σ M) = prodTerm σ (fun i j => φ.toFun (M i j)) := by
  exact φ.map_prodList (List.finRange n) (fun i => M i (σ.toFun i))

theorem RingHom.map_permSign {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) {n : Nat} (σ : Perm n) :
    φ.toFun (Perm.permSign σ) = Perm.permSign σ := by
  unfold Perm.permSign
  cases Perm.permParity σ
  · simp [φ.map_one]
  · simp [φ.map_neg, φ.map_one]

theorem RingHom.map_det {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) {n : Nat} (M : Matrix n R) :
    φ.toFun (det M) = det (fun i j => φ.toFun (M i j)) := by
  unfold det
  rw [φ.map_sumList]
  apply CRing.sumList_congr
  intro σ _
  rw [φ.map_mul, φ.map_permSign, φ.map_prodTerm]

theorem RingHom.map_perm {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) {n : Nat} (M : Matrix n R) :
    φ.toFun (perm M) = perm (fun i j => φ.toFun (M i j)) := by
  unfold perm
  rw [φ.map_sumList]
  apply CRing.sumList_congr
  intro σ _
  exact φ.map_prodTerm σ M

theorem det_zero_dim {R : Type u} [CRing R] (M : Matrix 0 R) : det M = CRing.one := by
  simp [det, Perm.allPerms, Perm.permSign_id, prodTerm, CRing.one_mul, CRing.add_zero]

theorem perm_zero_dim {R : Type u} [CRing R] (M : Matrix 0 R) : perm M = CRing.one := by
  simp [perm, Perm.allPerms, prodTerm, CRing.add_zero]

private theorem finRange_succ_last (n : Nat) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.getElem_finRange]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp; exact hi)]
      simp
    · have hi' : i = n := by simp at h1; omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simp [Fin.ext_iff]

/-- Last-row swap expansion of `det`, matching `Perm.allPerms (n + 1)`. -/
theorem det_succ_expand {R : Type u} [CRing R] {n : Nat} (M : Matrix (n + 1) R) :
    det M = CRing.sumList (List.finRange (n + 1)) (fun k =>
      let sub : Matrix n R := fun i j => M i.castSucc (swapFin k (Fin.last n) j.castSucc)
      let term := CRing.mul (M (Fin.last n) k) (det sub)
      if k = Fin.last n then term else CRing.neg term) := by
  unfold det
  simp only [Perm.allPerms, CRing.sumList_flatMap]
  apply CRing.sumList_congr
  intro k _
  rw [CRing.sumList_map]
  have hprod : ∀ σ : Perm n,
      prodTerm ((Perm.swap k (Fin.last n)).comp σ.embed) M =
      CRing.mul (M (Fin.last n) k)
        (prodTerm σ (fun i j => M i.castSucc (swapFin k (Fin.last n) j.castSucc))) := by
    intro σ
    unfold prodTerm
    rw [finRange_succ_last, CRing.prodList_append, CRing.prodList_map]
    simp only [CRing.prodList_cons, CRing.prodList_nil, CRing.mul_one,
               Perm.comp_apply, Perm.embed_castSucc, Perm.embed_last,
               Perm.swap_apply, swapFin_right]
    rw [CRing.mul_comm]
  by_cases hk : k = Fin.last n
  · subst hk
    simp only [↓reduceIte, Perm.swap_self, Perm.id_comp]
    rw [← CRing.sumList_mul_left]
    apply CRing.sumList_congr
    intro σ _
    have hp := hprod σ
    simp only [Perm.swap_self, Perm.id_comp] at hp
    rw [hp, Perm.permSign_embed, CRing.mul_left_comm]
  · simp only [hk, ↓reduceIte]
    rw [← CRing.sumList_mul_left, ← CRing.sumList_neg]
    apply CRing.sumList_congr
    intro σ _
    rw [hprod σ, Perm.permSign_swap_comp k (Fin.last n) hk σ.embed, Perm.permSign_embed,
        CRing.neg_mul, CRing.mul_left_comm]

theorem perm_succ_expand {R : Type u} [CRing R] {n : Nat} (M : Matrix (n + 1) R) :
    perm M = CRing.sumList (List.finRange (n + 1)) (fun k =>
      let sub : Matrix n R := fun i j => M i.castSucc (swapFin k (Fin.last n) j.castSucc)
      CRing.mul (M (Fin.last n) k) (perm sub)) := by
  unfold perm
  simp only [Perm.allPerms, CRing.sumList_flatMap]
  apply CRing.sumList_congr
  intro k _
  rw [CRing.sumList_map, ← CRing.sumList_mul_left]
  apply CRing.sumList_congr
  intro σ _
  unfold prodTerm
  rw [finRange_succ_last, CRing.prodList_append, CRing.prodList_map]
  simp only [CRing.prodList_cons, CRing.prodList_nil, CRing.mul_one,
             Perm.comp_apply, Perm.embed_castSucc, Perm.embed_last,
             Perm.swap_apply, swapFin_right]
  rw [CRing.mul_comm]

theorem prodTerm_transpose {R : Type u} [CRing R] {n : Nat} (σ : Perm n) (M : Matrix n R) :
    prodTerm σ (transpose M) = prodTerm σ.inv M := by
  unfold prodTerm transpose
  have h1 : CRing.prodList (List.finRange n) (fun i => M (σ.toFun i) i) =
      CRing.prodList (List.finRange n) (fun i => M (σ.toFun i) (σ.inv.toFun (σ.toFun i))) := by
    apply CRing.prodList_congr
    intro i _
    simp [Perm.inv_apply, σ.left_inv]
  rw [h1]
  exact CRing.prodList_bijection (List.nodup_finRange n) (List.nodup_finRange n) σ.toFun
    (fun _ _ _ _ h => σ.inj h)
    (fun y => ⟨fun _ => ⟨σ.invFun y, List.mem_finRange _, σ.right_inv y⟩, fun _ => List.mem_finRange _⟩)
    (fun j => M j (σ.inv.toFun j))

theorem det_transpose {R : Type u} [CRing R] {n : Nat} (M : Matrix n R) :
    det (transpose M) = det M := by
  unfold det
  have h1 : CRing.sumList (Perm.allPerms n) (fun σ => CRing.mul (Perm.permSign σ) (prodTerm σ (transpose M))) =
      CRing.sumList (Perm.allPerms n) (fun σ => CRing.mul (Perm.permSign σ.inv) (prodTerm σ.inv M)) := by
    apply CRing.sumList_congr
    intro σ _
    rw [prodTerm_transpose, Perm.permSign_inv]
  rw [h1]
  exact CRing.sumList_bijection (Perm.allPerms_nodup n) (Perm.allPerms_nodup n) Perm.inv
    (fun x _ y _ h => by have := congrArg Perm.inv h; simpa [Perm.inv_inv] using this)
    (fun τ => ⟨fun _ => ⟨τ.inv, Perm.mem_allPerms _, Perm.inv_inv τ⟩, fun _ => Perm.mem_allPerms _⟩)
    (fun τ => CRing.mul (Perm.permSign τ) (prodTerm τ M))

theorem prodTerm_swapRows {R : Type u} [CRing R] {n : Nat} (a b : Fin n)
    (σ : Perm n) (M : Matrix n R) :
    prodTerm σ (swapRows a b M) = prodTerm (σ.comp (Perm.swap a b)) M := by
  unfold prodTerm swapRows
  have h1 : CRing.prodList (List.finRange n) (fun i => M (swapFin a b i) (σ.toFun i)) =
      CRing.prodList (List.finRange n)
        (fun i => M (swapFin a b i) ((σ.comp (Perm.swap a b)).toFun (swapFin a b i))) := by
    apply CRing.prodList_congr
    intro i _
    simp [Perm.comp_apply, Perm.swap_apply, swapFin_invol]
  rw [h1]
  exact CRing.prodList_bijection (List.nodup_finRange n) (List.nodup_finRange n) (swapFin a b)
    (fun x _ y _ h => by have := congrArg (swapFin a b) h; simpa [swapFin_invol] using this)
    (fun j => ⟨fun _ => ⟨swapFin a b j, List.mem_finRange _, swapFin_invol a b j⟩, fun _ => List.mem_finRange _⟩)
    (fun j => M j ((σ.comp (Perm.swap a b)).toFun j))

theorem det_swapRows {R : Type u} [CRing R] {n : Nat} (a b : Fin n) (hab : a ≠ b) (M : Matrix n R) :
    det (swapRows a b M) = CRing.neg (det M) := by
  unfold det
  rw [← CRing.sumList_neg]
  have h1 : CRing.sumList (Perm.allPerms n) (fun σ => CRing.mul (Perm.permSign σ) (prodTerm σ (swapRows a b M))) =
      CRing.sumList (Perm.allPerms n)
        (fun σ => CRing.neg (CRing.mul (Perm.permSign (σ.comp (Perm.swap a b)))
          (prodTerm (σ.comp (Perm.swap a b)) M))) := by
    apply CRing.sumList_congr
    intro σ _
    rw [prodTerm_swapRows, Perm.permSign_comp_swap σ a b hab, CRing.neg_mul, CRing.neg_neg]
  rw [h1]
  exact CRing.sumList_bijection (Perm.allPerms_nodup n) (Perm.allPerms_nodup n)
    (fun σ => σ.comp (Perm.swap a b))
    (fun x _ y _ h => by
      have := congrArg (fun p => p.comp (Perm.swap a b)) h
      simpa [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id] using this)
    (fun τ => ⟨fun _ => ⟨τ.comp (Perm.swap a b), Perm.mem_allPerms _, by
        rw [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id]⟩, fun _ => Perm.mem_allPerms _⟩)
    (fun τ => CRing.neg (CRing.mul (Perm.permSign τ) (prodTerm τ M)))

theorem det_swapCols {R : Type u} [CRing R] {n : Nat} (a b : Fin n) (hab : a ≠ b) (M : Matrix n R) :
    det (swapCols a b M) = CRing.neg (det M) := by
  rw [← det_transpose (swapCols a b M)]
  have htr : transpose (swapCols a b M) = swapRows a b (transpose M) := rfl
  rw [htr, det_swapRows a b hab, det_transpose]

theorem det_eq_zero_of_eq_rows {R : Type u} [CRing R] {n : Nat} (a b : Fin n) (hab : a ≠ b)
    (M : Matrix n R) (hrow : ∀ j, M a j = M b j) : det M = CRing.zero := by
  unfold det
  let pred : Perm n → Bool := fun σ => decide ((σ.toFun a).val < (σ.toFun b).val)
  rw [CRing.sumList_filter_add (Perm.allPerms n) pred]
  have hbij : CRing.sumList ((Perm.allPerms n).filter (fun σ => !pred σ))
        (fun σ => CRing.mul (Perm.permSign σ) (prodTerm σ M)) =
      CRing.sumList ((Perm.allPerms n).filter pred)
        (fun σ => CRing.neg (CRing.mul (Perm.permSign σ) (prodTerm σ M))) := by
    symm
    have hprod_eq : ∀ σ : Perm n, prodTerm (σ.comp (Perm.swap a b)) M = prodTerm σ M := by
      intro σ
      rw [← prodTerm_swapRows]
      unfold prodTerm swapRows
      apply CRing.prodList_congr
      intro i _
      unfold swapFin
      by_cases hia : i = a
      · subst hia; simp [hrow]
      · by_cases hib : i = b
        · subst hib; simp [hia, hrow]
        · simp [hia, hib]
    have h1 : CRing.sumList ((Perm.allPerms n).filter pred)
          (fun σ => CRing.neg (CRing.mul (Perm.permSign σ) (prodTerm σ M))) =
        CRing.sumList ((Perm.allPerms n).filter pred)
          (fun σ => CRing.mul (Perm.permSign (σ.comp (Perm.swap a b)))
            (prodTerm (σ.comp (Perm.swap a b)) M)) := by
      apply CRing.sumList_congr
      intro σ _
      rw [Perm.permSign_comp_swap σ a b hab, hprod_eq σ, CRing.neg_mul]
    rw [h1]
    exact CRing.sumList_bijection
      (nodup_filter _ (Perm.allPerms_nodup n))
      (nodup_filter _ (Perm.allPerms_nodup n))
      (fun σ => σ.comp (Perm.swap a b))
      (fun x _ y _ h => by
        have := congrArg (fun p => p.comp (Perm.swap a b)) h
        simpa [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id] using this)
      (fun τ => by
        rw [List.mem_filter]
        have hne : (τ.toFun a).val ≠ (τ.toFun b).val := fun h => hab (τ.inj (Fin.ext h))
        constructor
        · intro ⟨_, hneg⟩
          have hge : ¬ ((τ.toFun a).val < (τ.toFun b).val) := by
            intro hlt
            have : pred τ = true := decide_eq_true hlt
            rw [this] at hneg
            cases hneg
          refine ⟨τ.comp (Perm.swap a b), ?_, ?_⟩
          · rw [List.mem_filter]
            refine ⟨Perm.mem_allPerms _, decide_eq_true ?_⟩
            simp only [Perm.comp_apply, Perm.swap_apply, swapFin_left, swapFin_right]
            omega
          · rw [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id]
        · rintro ⟨σ, hσ, rfl⟩
          have hlt := of_decide_eq_true (List.mem_filter.mp hσ).2
          refine ⟨Perm.mem_allPerms _, ?_⟩
          have hpf : pred (σ.comp (Perm.swap a b)) = false := by
            unfold pred
            apply decide_eq_false
            simp only [Perm.comp_apply, Perm.swap_apply, swapFin_left, swapFin_right]
            omega
          rw [hpf]; rfl)
      (fun τ => CRing.mul (Perm.permSign τ) (prodTerm τ M))
  rw [hbij, CRing.sumList_neg, CRing.add_right_neg]

theorem det_addRowMul {R : Type u} [CRing R] {n : Nat} (dst src : Fin n) (hne : dst ≠ src)
    (c : R) (M : Matrix n R) : det (addRowMul dst src c M) = det M := by
  let M' : Matrix n R := fun i j => if i = dst then M src j else M i j
  have hM' : det M' = CRing.zero :=
    det_eq_zero_of_eq_rows dst src hne M' (fun j => by simp [M'])
  have hprod : ∀ σ : Perm n,
      prodTerm σ (addRowMul dst src c M) =
      CRing.add (prodTerm σ M) (CRing.mul c (prodTerm σ M')) := by
    intro σ
    unfold prodTerm
    rw [CRing.prodList_extract (List.nodup_finRange n) (List.mem_finRange dst),
        CRing.prodList_extract (List.nodup_finRange n) (List.mem_finRange dst) (fun i => M i (σ.toFun i)),
        CRing.prodList_extract (List.nodup_finRange n) (List.mem_finRange dst) (fun i => M' i (σ.toFun i))]
    have hrest1 : CRing.prodList ((List.finRange n).filter (fun x => decide (x ≠ dst)))
          (fun i => addRowMul dst src c M i (σ.toFun i)) =
        CRing.prodList ((List.finRange n).filter (fun x => decide (x ≠ dst)))
          (fun i => M i (σ.toFun i)) := by
      apply CRing.prodList_congr
      intro i hi
      have hne_i : i ≠ dst := by simpa using (List.mem_filter.mp hi).2
      simp [addRowMul, hne_i]
    have hrest2 : CRing.prodList ((List.finRange n).filter (fun x => decide (x ≠ dst)))
          (fun i => M' i (σ.toFun i)) =
        CRing.prodList ((List.finRange n).filter (fun x => decide (x ≠ dst)))
          (fun i => M i (σ.toFun i)) := by
      apply CRing.prodList_congr
      intro i hi
      have hne_i : i ≠ dst := by simpa using (List.mem_filter.mp hi).2
      simp [M', hne_i]
    rw [hrest1, hrest2]
    simp only [addRowMul, M', ↓reduceIte]
    rw [CRing.right_distrib, CRing.mul_assoc]
  unfold det
  have h1 : CRing.sumList (Perm.allPerms n)
        (fun σ => CRing.mul (Perm.permSign σ) (prodTerm σ (addRowMul dst src c M))) =
      CRing.sumList (Perm.allPerms n)
        (fun σ => CRing.add (CRing.mul (Perm.permSign σ) (prodTerm σ M))
          (CRing.mul c (CRing.mul (Perm.permSign σ) (prodTerm σ M')))) := by
    apply CRing.sumList_congr
    intro σ _
    rw [hprod σ, CRing.left_distrib, CRing.mul_left_comm (Perm.permSign σ) c]
  rw [h1, CRing.sumList_add, CRing.sumList_mul_left]
  change CRing.add (det M) (CRing.mul c (det M')) = det M
  rw [hM', CRing.mul_zero, CRing.add_zero]

theorem det_addColMul {R : Type u} [CRing R] {n : Nat} (dst src : Fin n) (hne : dst ≠ src)
    (c : R) (M : Matrix n R) : det (addColMul dst src c M) = det M := by
  rw [← det_transpose (addColMul dst src c M)]
  have htr : transpose (addColMul dst src c M) = addRowMul dst src c (transpose M) := rfl
  rw [htr, det_addRowMul dst src hne c, det_transpose]

theorem det_diag {R : Type u} [CRing R] {n : Nat} (D : Matrix n R)
    (hdiag : ∀ i j : Fin n, i ≠ j → D i j = CRing.zero) :
    det D = CRing.prodList (List.finRange n) (fun i => D i i) := by
  unfold det
  rw [CRing.sumList_eq_single (Perm.allPerms_nodup n) (Perm.mem_allPerms Perm.id)]
  · rw [Perm.permSign_id, CRing.one_mul]
    rfl
  · intro σ _ hne
    have hex : ∃ i : Fin n, σ.toFun i ≠ i := by
      by_cases h : ∀ i : Fin n, σ.toFun i = i
      · exact absurd (Perm.ext h) hne
      · exact Classical.byContradiction (fun hno => h (fun i =>
          Classical.byContradiction (fun hni => hno ⟨i, hni⟩)))
    rcases hex with ⟨i, hi⟩
    have hz : prodTerm σ D = CRing.zero :=
      CRing.prodList_eq_zero_of_mem (List.mem_finRange i) (hdiag i (σ.toFun i) hi.symm)
    rw [hz, CRing.mul_zero]

/-! ## 5. Affine Determinantal Representations & Complexity Predicates -/

structure AffineForm (m : Nat) (R : Type u) where
  const : R
  coeff : Fin m → Fin m → R

abbrev AffineRep (m n : Nat) (R : Type u) := Fin n → Fin n → AffineForm m R

namespace AffineForm

def zero {m : Nat} {R : Type u} [CRing R] : AffineForm m R where
  const := CRing.zero
  coeff := fun _ _ => CRing.zero

def ofConst {m : Nat} {R : Type u} [CRing R] (c : R) : AffineForm m R where
  const := c
  coeff := fun _ _ => CRing.zero

def scaledVar {m : Nat} {R : Type u} [CRing R] (r c : Fin m) (s : R) : AffineForm m R where
  const := CRing.zero
  coeff := fun i j => if i = r ∧ j = c then s else CRing.zero

def var {m : Nat} {R : Type u} [CRing R] (r c : Fin m) : AffineForm m R :=
  scaledVar r c CRing.one

end AffineForm

def evalFormHom {m : Nat} {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) (f : AffineForm m R) (X : Matrix m S) : S :=
  CRing.add (φ.toFun f.const)
    (CRing.sumList (List.finRange m) fun i =>
      CRing.sumList (List.finRange m) fun j =>
        CRing.mul (φ.toFun (f.coeff i j)) (X i j))

def evalRepHom {m n : Nat} {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) (L : AffineRep m n R) (X : Matrix m S) : Matrix n S :=
  fun r c => evalFormHom φ (L r c) X

def evalRep {m n : Nat} {R : Type u} [CRing R]
    (L : AffineRep m n R) (X : Matrix m R) : Matrix n R :=
  evalRepHom (RingHom.id R) L X

def evalLinForm {m : Nat} {R : Type u} [CRing R]
    (f : AffineForm m R) (U : Matrix m R) : R :=
  CRing.sumList (List.finRange m) fun i =>
    CRing.sumList (List.finRange m) fun j =>
      CRing.mul (f.coeff i j) (U i j)

def evalLin {m n : Nat} {R : Type u} [CRing R]
    (L : AffineRep m n R) (U : Matrix m R) : Matrix n R :=
  fun r c => evalLinForm (L r c) U

theorem evalFormHom_zero {m : Nat} {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) (X : Matrix m S) :
    evalFormHom φ (AffineForm.zero : AffineForm m R) X = CRing.zero := by
  unfold evalFormHom AffineForm.zero
  simp only [φ.map_zero, CRing.zero_mul, CRing.sumList_zero, CRing.zero_add]

theorem evalFormHom_ofConst {m : Nat} {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) (c : R) (X : Matrix m S) :
    evalFormHom φ (AffineForm.ofConst c : AffineForm m R) X = φ.toFun c := by
  unfold evalFormHom AffineForm.ofConst
  simp only [φ.map_zero, CRing.zero_mul, CRing.sumList_zero, CRing.add_zero]

theorem evalFormHom_scaledVar {m : Nat} {R : Type u} {S : Type v} [CRing R] [CRing S]
    (φ : RingHom R S) (r c : Fin m) (s : R) (X : Matrix m S) :
    evalFormHom φ (AffineForm.scaledVar r c s : AffineForm m R) X = CRing.mul (φ.toFun s) (X r c) := by
  unfold evalFormHom AffineForm.scaledVar
  rw [φ.map_zero, CRing.zero_add]
  rw [CRing.sumList_eq_single (List.nodup_finRange m) (List.mem_finRange r)]
  · rw [CRing.sumList_eq_single (List.nodup_finRange m) (List.mem_finRange c)]
    · simp
    · intro j _ hne
      simp [hne, φ.map_zero, CRing.zero_mul]
  · intro i _ hne
    rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
    · exact CRing.sumList_zero _
    · intro j _
      simp [hne, φ.map_zero, CRing.zero_mul]

/-- Formal affine determinantal representation: `det(L(X)) = perm(X)` over ALL `R`-algebras `S`. -/
def IsDetRep (m n : Nat) (R : Type) [CRing R] (L : AffineRep m n R) : Prop :=
  ∀ (S : Type) [CRing S] (φ : RingHom R S) (X : Matrix m S),
    det (evalRepHom φ L X) = perm X

def HasDetRep (m n p : Nat) : Prop :=
  ∃ L : AffineRep m n (Fp p), IsDetRep m n (Fp p) L

def DcLe (m n p : Nat) : Prop := HasDetRep m n p
def DcGe (m k p : Nat) : Prop := ∀ n, HasDetRep m n p → k ≤ n
def DcEq (m k p : Nat) : Prop := DcLe m k p ∧ DcGe m k p

/-! ## 6. Canonical Sparse Multivariate Polynomials & `checkDetRep` -/

abbrev Monomial := List Nat

def cmpMonomial : Monomial → Monomial → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpMonomial xs ys
    | o => o

theorem cmpMonomial_eq {m1 m2 : Monomial} (h : cmpMonomial m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [cmpMonomial] at h
  | cons x xs ih =>
    cases m2 with
    | nil => simp [cmpMonomial] at h
    | cons y ys =>
      simp only [cmpMonomial] at h
      cases hc : compare x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq =>
        rw [hc] at h
        have hxy : x = y := by
          have : compare x y = .eq := hc
          simp only [compare, compareOfLessAndEq] at this
          split at this
          · cases this
          · split at this
            · assumption
            · cases this
        rw [hxy, ih h]

def mergeMonomialStep (x : Nat) (xs : Monomial) (recXs : Monomial → Monomial) : Monomial → Monomial
  | [] => x :: xs
  | y :: ys =>
    if x ≤ y then x :: recXs (y :: ys)
    else y :: mergeMonomialStep x xs recXs ys

def mergeMonomial : Monomial → Monomial → Monomial
  | [], ys => ys
  | x :: xs, ys => mergeMonomialStep x xs (mergeMonomial xs) ys

def evalMonomial {S : Type u} [CRing S] (env : Nat → S) (m : Monomial) : S :=
  CRing.prodList m env

theorem evalMonomial_merge {S : Type u} [CRing S] (env : Nat → S) (m1 m2 : Monomial) :
    evalMonomial env (mergeMonomial m1 m2) =
    CRing.mul (evalMonomial env m1) (evalMonomial env m2) := by
  induction m1 generalizing m2 with
  | nil =>
    simp [mergeMonomial, evalMonomial, CRing.one_mul]
  | cons x xs ih =>
    induction m2 with
    | nil =>
      simp [mergeMonomial, mergeMonomialStep, evalMonomial, CRing.mul_one]
    | cons y ys ih2 =>
      simp only [mergeMonomial, mergeMonomialStep]
      split
      · simp only [evalMonomial, CRing.prodList_cons]
        have h := ih (y :: ys)
        simp only [evalMonomial, CRing.prodList_cons] at h
        rw [h, CRing.mul_assoc]
      · simp only [evalMonomial, CRing.prodList_cons]
        simp only [mergeMonomial, evalMonomial, CRing.prodList_cons] at ih2
        rw [ih2, CRing.mul_left_comm]

/-- Canonical sparse multivariate polynomials over `Fp p`. -/
abbrev MvPoly (p : Nat) := List (Monomial × Fp p)

namespace MvPoly

def zero (p : Nat) : MvPoly p := []

def const (p : Nat) (c : Fp p) : MvPoly p :=
  if c == Fp.zero p then [] else [([], c)]

def one (p : Nat) : MvPoly p := const p (Fp.one p)

def term (p : Nat) (m : Monomial) (c : Fp p) : MvPoly p :=
  if c == Fp.zero p then [] else [(m, c)]

def var (p : Nat) (v : Nat) : MvPoly p := term p [v] (Fp.one p)

def isZero {p : Nat} (P : MvPoly p) : Bool := P.isEmpty

def neg (p : Nat) (P : MvPoly p) : MvPoly p :=
  P.filterMap fun (m, c) =>
    let nc := Fp.neg c
    if nc == Fp.zero p then none else some (m, nc)

def addStep (p : Nat) (m1 : Monomial) (c1 : Fp p) (ps : MvPoly p)
    (recPs : MvPoly p → MvPoly p) : MvPoly p → MvPoly p
  | [] => (m1, c1) :: ps
  | (m2, c2) :: qs =>
    match cmpMonomial m1 m2 with
    | .lt => (m1, c1) :: recPs ((m2, c2) :: qs)
    | .gt => (m2, c2) :: addStep p m1 c1 ps recPs qs
    | .eq =>
      let c := Fp.add c1 c2
      if c == Fp.zero p then recPs qs
      else (m1, c) :: recPs qs

def add (p : Nat) : MvPoly p → MvPoly p → MvPoly p
  | [], qs => qs
  | (m1, c1) :: ps, qs => addStep p m1 c1 ps (add p ps) qs

def sub (p : Nat) (P Q : MvPoly p) : MvPoly p :=
  add p P (neg p Q)

def mulTerm (p : Nat) (m : Monomial) (c : Fp p) (Q : MvPoly p) : MvPoly p :=
  Q.foldr (fun (m2, c2) acc =>
    let c' := Fp.mul c c2
    if c' == Fp.zero p then acc
    else add p [(mergeMonomial m m2, c')] acc) []

def mul (p : Nat) (P Q : MvPoly p) : MvPoly p :=
  P.foldr (fun (m, c) acc => add p (mulTerm p m c Q) acc) []

def eval {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (P : MvPoly p) : S :=
  CRing.sumList P (fun mc => CRing.mul (φ.toFun mc.2) (evalMonomial env mc.1))

theorem eval_zero {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S) :
    eval φ env (zero p) = CRing.zero := rfl

theorem eval_isZero {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    {P : MvPoly p} (h : P.isZero = true) : eval φ env P = CRing.zero := by
  cases P with
  | nil => rfl
  | cons _ _ => simp [isZero] at h

theorem eval_const {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (c : Fp p) : eval φ env (const p c) = φ.toFun c := by
  unfold const
  by_cases hc : c = Fp.zero p
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (φ.map_zero).symm
  · have hbeq : (c == Fp.zero p) = false := beq_false_of_ne hc
    simp [hbeq, eval, evalMonomial, CRing.mul_one, CRing.add_zero]

theorem eval_one {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S) :
    eval φ env (one p) = CRing.one := by
  rw [one, eval_const]
  exact φ.map_one

theorem eval_term {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (m : Monomial) (c : Fp p) :
    eval φ env (term p m c) = CRing.mul (φ.toFun c) (evalMonomial env m) := by
  unfold term
  by_cases hc : c = Fp.zero p
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte]
    change CRing.zero = CRing.mul (φ.toFun CRing.zero) (evalMonomial env m)
    rw [φ.map_zero, CRing.zero_mul]
  · have hbeq : (c == Fp.zero p) = false := beq_false_of_ne hc
    simp [hbeq, eval, CRing.add_zero]

theorem eval_neg {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (P : MvPoly p) : eval φ env (neg p P) = CRing.neg (eval φ env P) := by
  induction P with
  | nil => simp [neg, eval, CRing.neg_zero]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    unfold neg
    simp only [List.filterMap_cons]
    by_cases hnc : Fp.neg c = Fp.zero p
    · have hbeq : (Fp.neg c == Fp.zero p) = true := beq_iff_eq.mpr hnc
      simp only [hbeq, ↓reduceIte]
      change eval φ env (neg p rest) = CRing.neg (CRing.add (CRing.mul (φ.toFun c) (evalMonomial env m)) (eval φ env rest))
      rw [ih, CRing.neg_add]
      have h0 : CRing.neg (φ.toFun c) = CRing.zero := by
        rw [← φ.map_neg]
        change φ.toFun (Fp.neg c) = CRing.zero
        rw [hnc]
        exact φ.map_zero
      rw [← CRing.neg_mul, h0, CRing.zero_mul, CRing.zero_add]
    · have hbeq : (Fp.neg c == Fp.zero p) = false := beq_false_of_ne hnc
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      change CRing.add (CRing.mul (φ.toFun (Fp.neg c)) (evalMonomial env m)) (eval φ env (neg p rest)) =
          CRing.neg (CRing.add (CRing.mul (φ.toFun c) (evalMonomial env m)) (eval φ env rest))
      rw [ih, CRing.neg_add]
      have hmn : φ.toFun (Fp.neg c) = CRing.neg (φ.toFun c) := φ.map_neg c
      rw [hmn, CRing.neg_mul]

theorem eval_add {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (P Q : MvPoly p) : eval φ env (add p P Q) = CRing.add (eval φ env P) (eval φ env Q) := by
  induction P generalizing Q with
  | nil =>
    simp [add, eval, CRing.zero_add]
  | cons mc1 ps ihP =>
    rcases mc1 with ⟨m1, c1⟩
    induction Q with
    | nil =>
      simp only [add, addStep, eval, CRing.sumList_nil, CRing.add_zero]
    | cons mc2 qs ihQ =>
      rcases mc2 with ⟨m2, c2⟩
      simp only [add, addStep]
      cases hcmp : cmpMonomial m1 m2 with
      | lt =>
        simp only [eval, CRing.sumList_cons]
        have h := ihP ((m2, c2) :: qs)
        simp only [eval, CRing.sumList_cons] at h
        rw [h, CRing.add_assoc]
      | gt =>
        simp only [eval, CRing.sumList_cons]
        simp only [add, eval, CRing.sumList_cons] at ihQ
        rw [ihQ, CRing.add_left_comm]
      | eq =>
        have hm : m1 = m2 := cmpMonomial_eq hcmp
        subst hm
        by_cases hc : Fp.add c1 c2 = Fp.zero p
        · have hbeq : (Fp.add c1 c2 == Fp.zero p) = true := beq_iff_eq.mpr hc
          simp only [hbeq, ↓reduceIte]
          rw [ihP qs]
          change CRing.add (eval φ env ps) (eval φ env qs) =
            CRing.add (CRing.add (CRing.mul (φ.toFun c1) (evalMonomial env m1)) (eval φ env ps))
              (CRing.add (CRing.mul (φ.toFun c2) (evalMonomial env m1)) (eval φ env qs))
          have hsum : CRing.add (CRing.mul (φ.toFun c1) (evalMonomial env m1))
              (CRing.mul (φ.toFun c2) (evalMonomial env m1)) = CRing.zero := by
            rw [← CRing.right_distrib, ← φ.map_add]
            change CRing.mul (φ.toFun (Fp.add c1 c2)) (evalMonomial env m1) = CRing.zero
            rw [hc, show Fp.zero p = CRing.zero from rfl, φ.map_zero, CRing.zero_mul]
          rw [CRing.add_assoc, CRing.add_left_comm (eval φ env ps), ← CRing.add_assoc, hsum, CRing.zero_add]
        · have hbeq : (Fp.add c1 c2 == Fp.zero p) = false := beq_false_of_ne hc
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          change CRing.add (CRing.mul (φ.toFun (Fp.add c1 c2)) (evalMonomial env m1))
              (eval φ env (add p ps qs)) =
            CRing.add (CRing.add (CRing.mul (φ.toFun c1) (evalMonomial env m1)) (eval φ env ps))
              (CRing.add (CRing.mul (φ.toFun c2) (evalMonomial env m1)) (eval φ env qs))
          rw [ihP qs]
          have hmap : φ.toFun (Fp.add c1 c2) = CRing.add (φ.toFun c1) (φ.toFun c2) := φ.map_add c1 c2
          rw [hmap, CRing.right_distrib, CRing.add_assoc, CRing.add_assoc,
              CRing.add_left_comm (CRing.mul (φ.toFun c2) (evalMonomial env m1))]

theorem eval_sub {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (P Q : MvPoly p) : eval φ env (sub p P Q) = CRing.sub (eval φ env P) (eval φ env Q) := by
  unfold sub CRing.sub
  rw [eval_add, eval_neg]

theorem eval_mulTerm {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (m : Monomial) (c : Fp p) (Q : MvPoly p) :
    eval φ env (mulTerm p m c Q) =
    CRing.mul (CRing.mul (φ.toFun c) (evalMonomial env m)) (eval φ env Q) := by
  induction Q with
  | nil => simp [mulTerm, eval, CRing.mul_zero]
  | cons mc2 qs ih =>
    rcases mc2 with ⟨m2, c2⟩
    unfold mulTerm
    simp only [List.foldr_cons]
    have hterm : CRing.mul (CRing.mul (φ.toFun c) (evalMonomial env m))
        (CRing.mul (φ.toFun c2) (evalMonomial env m2)) =
        CRing.mul (φ.toFun (Fp.mul c c2)) (evalMonomial env (mergeMonomial m m2)) := by
      rw [evalMonomial_merge, show φ.toFun (Fp.mul c c2) = CRing.mul (φ.toFun c) (φ.toFun c2) from φ.map_mul c c2]
      rw [CRing.mul_assoc, CRing.mul_left_comm (evalMonomial env m) (φ.toFun c2), ← CRing.mul_assoc]
    by_cases hcz : Fp.mul c c2 = Fp.zero p
    · have hbeq : (Fp.mul c c2 == Fp.zero p) = true := beq_iff_eq.mpr hcz
      simp only [hbeq, ↓reduceIte]
      change eval φ env (mulTerm p m c qs) =
          CRing.mul (CRing.mul (φ.toFun c) (evalMonomial env m))
            (CRing.add (CRing.mul (φ.toFun c2) (evalMonomial env m2)) (eval φ env qs))
      rw [CRing.left_distrib, hterm, hcz, show Fp.zero p = CRing.zero from rfl, φ.map_zero,
          CRing.zero_mul, CRing.zero_add, ih]
    · have hbeq : (Fp.mul c c2 == Fp.zero p) = false := beq_false_of_ne hcz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      change eval φ env (add p [(mergeMonomial m m2, Fp.mul c c2)] (mulTerm p m c qs)) =
          CRing.mul (CRing.mul (φ.toFun c) (evalMonomial env m))
            (CRing.add (CRing.mul (φ.toFun c2) (evalMonomial env m2)) (eval φ env qs))
      rw [eval_add, ih, CRing.left_distrib, hterm]
      simp [eval, CRing.add_zero]

theorem eval_mul {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S)
    (P Q : MvPoly p) : eval φ env (mul p P Q) = CRing.mul (eval φ env P) (eval φ env Q) := by
  induction P with
  | nil => simp [mul, eval, CRing.zero_mul]
  | cons mc ps ih =>
    rcases mc with ⟨m, c⟩
    unfold mul
    simp only [List.foldr_cons]
    change eval φ env (add p (mulTerm p m c Q) (mul p ps Q)) =
        CRing.mul (CRing.add (CRing.mul (φ.toFun c) (evalMonomial env m)) (eval φ env ps)) (eval φ env Q)
    rw [eval_add, eval_mulTerm, ih, CRing.right_distrib]

end MvPoly

def formToPoly {m p : Nat} (f : AffineForm m (Fp p)) : MvPoly p :=
  (List.finRange m).foldr (fun i acc =>
    (List.finRange m).foldr (fun j acc2 =>
      MvPoly.add p (MvPoly.term p [i.val * m + j.val] (f.coeff i j)) acc2) acc)
    (MvPoly.const p f.const)

theorem eval_formToPoly {m p : Nat} {S : Type u} [CRing S]
    (φ : RingHom (Fp p) S) (X : Matrix m S) (f : AffineForm m (Fp p)) :
    MvPoly.eval φ (fun v => if h : v / m < m ∧ v % m < m then X ⟨v / m, h.1⟩ ⟨v % m, h.2⟩ else CRing.zero)
      (formToPoly f) = evalFormHom φ f X := by
  let env : Nat → S := fun v =>
    if h : v / m < m ∧ v % m < m then X ⟨v / m, h.1⟩ ⟨v % m, h.2⟩ else CRing.zero
  have henv : ∀ (i j : Fin m), env (i.val * m + j.val) = X i j := fun i j => by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hdiv : (i.val * m + j.val) / m = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * m + j.val) % m = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    simp only [env, hdiv, hmod, i.isLt, j.isLt, and_self, ↓reduceDIte]
  have hinner : ∀ (i : Fin m) (l : List (Fin m)) (acc : MvPoly p),
      MvPoly.eval φ env
        (l.foldr (fun j a => MvPoly.add p (MvPoly.term p [i.val * m + j.val] (f.coeff i j)) a) acc) =
      CRing.add (CRing.sumList l (fun j => CRing.mul (φ.toFun (f.coeff i j)) (X i j)))
        (MvPoly.eval φ env acc) := by
    intro i l acc
    induction l with
    | nil => simp [CRing.zero_add]
    | cons j js ih =>
      simp only [List.foldr_cons, CRing.sumList_cons]
      rw [MvPoly.eval_add, MvPoly.eval_term, ih, CRing.add_assoc]
      simp [evalMonomial, henv i j, CRing.mul_one]
  have houter : ∀ (l : List (Fin m)) (acc : MvPoly p),
      MvPoly.eval φ env
        (l.foldr (fun i a =>
          (List.finRange m).foldr (fun j a2 => MvPoly.add p (MvPoly.term p [i.val * m + j.val] (f.coeff i j)) a2) a) acc) =
      CRing.add
        (CRing.sumList l (fun i => CRing.sumList (List.finRange m) (fun j => CRing.mul (φ.toFun (f.coeff i j)) (X i j))))
        (MvPoly.eval φ env acc) := by
    intro l acc
    induction l with
    | nil => simp [CRing.zero_add]
    | cons i is ih =>
      simp only [List.foldr_cons, CRing.sumList_cons]
      rw [hinner, ih, CRing.add_assoc]
  unfold formToPoly evalFormHom
  rw [houter, MvPoly.eval_const, CRing.add_comm]

/-- Sparse zero-skipping polynomial determinant via last-row swap expansion. -/
def detPoly {p : Nat} : {n : Nat} → Matrix n (MvPoly p) → MvPoly p
  | 0, _ => MvPoly.one p
  | n + 1, M =>
    (List.finRange (n + 1)).foldr (fun k acc =>
      let entry := M (Fin.last n) k
      if entry.isZero then acc
      else
        let sub : Matrix n (MvPoly p) := fun i j =>
          M i.castSucc (swapFin k (Fin.last n) j.castSucc)
        let term := MvPoly.mul p entry (detPoly sub)
        if k = Fin.last n then MvPoly.add p term acc
        else MvPoly.add p (MvPoly.neg p term) acc) (MvPoly.zero p)

theorem eval_detPoly {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S) :
    ∀ {n : Nat} (M : Matrix n (MvPoly p)),
      MvPoly.eval φ env (detPoly M) = det (fun i j => MvPoly.eval φ env (M i j))
  | 0, M => by
    rw [detPoly, MvPoly.eval_one, det_zero_dim]
  | n + 1, M => by
    rw [detPoly, det_succ_expand]
    have hfold : ∀ (l : List (Fin (n + 1))),
        MvPoly.eval φ env
          (l.foldr (fun k acc =>
            let entry := M (Fin.last n) k
            if entry.isZero then acc
            else
              let sub : Matrix n (MvPoly p) := fun i j =>
                M i.castSucc (swapFin k (Fin.last n) j.castSucc)
              let term := MvPoly.mul p entry (detPoly sub)
              if k = Fin.last n then MvPoly.add p term acc
              else MvPoly.add p (MvPoly.neg p term) acc) (MvPoly.zero p)) =
        CRing.sumList l (fun k =>
          let sub : Matrix n S := fun i j =>
            MvPoly.eval φ env (M i.castSucc (swapFin k (Fin.last n) j.castSucc))
          let term := CRing.mul (MvPoly.eval φ env (M (Fin.last n) k)) (det sub)
          if k = Fin.last n then term else CRing.neg term) := by
      intro l
      induction l with
      | nil => exact MvPoly.eval_zero φ env
      | cons k ks ih =>
        simp only [List.foldr_cons, CRing.sumList_cons]
        cases hz : (M (Fin.last n) k).isZero with
        | true =>
          simp only [↓reduceIte]
          rw [ih, MvPoly.eval_isZero φ env hz, CRing.zero_mul]
          by_cases hk : k = Fin.last n
          · simp [hk, CRing.zero_add]
          · simp [hk, CRing.neg_zero, CRing.zero_add]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hk : k = Fin.last n
          · simp only [hk, ↓reduceIte]
            rw [MvPoly.eval_add, MvPoly.eval_mul, eval_detPoly φ env, ih]
          · simp only [hk, ↓reduceIte]
            rw [MvPoly.eval_add, MvPoly.eval_neg, MvPoly.eval_mul, eval_detPoly φ env, ih]
    exact hfold (List.finRange (n + 1))

/-- Sparse polynomial permanent via last-row swap expansion. -/
def permPoly {p : Nat} : {n : Nat} → Matrix n (MvPoly p) → MvPoly p
  | 0, _ => MvPoly.one p
  | n + 1, M =>
    (List.finRange (n + 1)).foldr (fun k acc =>
      let entry := M (Fin.last n) k
      if entry.isZero then acc
      else
        let sub : Matrix n (MvPoly p) := fun i j =>
          M i.castSucc (swapFin k (Fin.last n) j.castSucc)
        MvPoly.add p (MvPoly.mul p entry (permPoly sub)) acc) (MvPoly.zero p)

theorem eval_permPoly {p : Nat} {S : Type u} [CRing S] (φ : RingHom (Fp p) S) (env : Nat → S) :
    ∀ {n : Nat} (M : Matrix n (MvPoly p)),
      MvPoly.eval φ env (permPoly M) = perm (fun i j => MvPoly.eval φ env (M i j))
  | 0, M => by
    rw [permPoly, MvPoly.eval_one, perm_zero_dim]
  | n + 1, M => by
    rw [permPoly, perm_succ_expand]
    have hfold : ∀ (l : List (Fin (n + 1))),
        MvPoly.eval φ env
          (l.foldr (fun k acc =>
            let entry := M (Fin.last n) k
            if entry.isZero then acc
            else
              let sub : Matrix n (MvPoly p) := fun i j =>
                M i.castSucc (swapFin k (Fin.last n) j.castSucc)
              MvPoly.add p (MvPoly.mul p entry (permPoly sub)) acc) (MvPoly.zero p)) =
        CRing.sumList l (fun k =>
          let sub : Matrix n S := fun i j =>
            MvPoly.eval φ env (M i.castSucc (swapFin k (Fin.last n) j.castSucc))
          CRing.mul (MvPoly.eval φ env (M (Fin.last n) k)) (perm sub)) := by
      intro l
      induction l with
      | nil => exact MvPoly.eval_zero φ env
      | cons k ks ih =>
        simp only [List.foldr_cons, CRing.sumList_cons]
        cases hz : (M (Fin.last n) k).isZero with
        | true =>
          simp only [↓reduceIte]
          rw [ih, MvPoly.eval_isZero φ env hz, CRing.zero_mul, CRing.zero_add]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [MvPoly.eval_add, MvPoly.eval_mul, eval_permPoly φ env, ih]
    exact hfold (List.finRange (n + 1))

def permVarPoly (m p : Nat) : MvPoly p :=
  permPoly (fun i j : Fin m => MvPoly.var p (i.val * m + j.val))

/-- Exact polynomial identity checker for affine determinantal representations over `Fp p`. -/
def checkDetRep (m n p : Nat) (L : AffineRep m n (Fp p)) : Bool :=
  detPoly (fun r c => formToPoly (L r c)) == permVarPoly m p

theorem checkDetRep_sound (m n p : Nat) (L : AffineRep m n (Fp p))
    (h : checkDetRep m n p L = true) : IsDetRep m n (Fp p) L := by
  have heq : detPoly (fun r c => formToPoly (L r c)) = permVarPoly m p :=
    beq_iff_eq.mp h
  intro S _ φ X
  let env : Nat → S := fun v =>
    if h : v / m < m ∧ v % m < m then X ⟨v / m, h.1⟩ ⟨v % m, h.2⟩ else CRing.zero
  have h1 := congrArg (MvPoly.eval φ env) heq
  rw [eval_detPoly φ env] at h1
  have hL : (fun r c => MvPoly.eval φ env (formToPoly (L r c))) = evalRepHom φ L X := by
    funext r c
    exact eval_formToPoly φ X (L r c)
  rw [hL] at h1
  unfold permVarPoly at h1
  rw [eval_permPoly φ env] at h1
  have hR : (fun i j : Fin m => MvPoly.eval φ env (MvPoly.var p (i.val * m + j.val))) = X := by
    funext i j
    unfold MvPoly.var
    rw [MvPoly.eval_term, show Fp.one p = CRing.one from rfl, φ.map_one, CRing.one_mul]
    simp only [evalMonomial, CRing.prodList_cons, CRing.prodList_nil, CRing.mul_one]
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hdiv : (i.val * m + j.val) / m = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * m + j.val) % m = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    simp only [env, hdiv, hmod, i.isLt, j.isLt, and_self, ↓reduceDIte]
  rw [hR] at h1
  exact h1

/-- Classical 2×2 determinantal representation of `perm_2`: `[[x00, -x01], [x10, x11]]`. -/
def perm2Rep (p : Nat) : AffineRep 2 2 (Fp p)
  | ⟨0, _⟩, ⟨0, _⟩ => AffineForm.var ⟨0, by omega⟩ ⟨0, by omega⟩
  | ⟨0, _⟩, ⟨1, _⟩ => AffineForm.scaledVar ⟨0, by omega⟩ ⟨1, by omega⟩ (CRing.neg CRing.one)
  | ⟨1, _⟩, ⟨0, _⟩ => AffineForm.var ⟨1, by omega⟩ ⟨0, by omega⟩
  | ⟨1, _⟩, ⟨1, _⟩ => AffineForm.var ⟨1, by omega⟩ ⟨1, by omega⟩

theorem perm2Rep_isDetRep (p : Nat) : IsDetRep 2 2 (Fp p) (perm2Rep p) := by
  intro S _ φ X
  rw [det_succ_expand, perm_succ_expand]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
             CRing.sumList_cons, CRing.sumList_nil, CRing.add_zero]
  rw [det_succ_expand, det_succ_expand, perm_succ_expand, perm_succ_expand]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil,
             CRing.sumList_cons, CRing.sumList_nil, CRing.add_zero,
             det_zero_dim, perm_zero_dim, CRing.mul_one]
  have h00 : evalRepHom φ (perm2Rep p) X ⟨0, by omega⟩ ⟨0, by omega⟩ = X ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    simp [evalRepHom, perm2Rep, AffineForm.var, evalFormHom_scaledVar, φ.map_one, CRing.one_mul]
  have h01 : evalRepHom φ (perm2Rep p) X ⟨0, by omega⟩ ⟨1, by omega⟩ =
      CRing.neg (X ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    simp [evalRepHom, perm2Rep, evalFormHom_scaledVar, φ.map_neg, φ.map_one, CRing.neg_one_mul]
  have h10 : evalRepHom φ (perm2Rep p) X ⟨1, by omega⟩ ⟨0, by omega⟩ = X ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    simp [evalRepHom, perm2Rep, AffineForm.var, evalFormHom_scaledVar, φ.map_one, CRing.one_mul]
  have h11 : evalRepHom φ (perm2Rep p) X ⟨1, by omega⟩ ⟨1, by omega⟩ = X ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    simp [evalRepHom, perm2Rep, AffineForm.var, evalFormHom_scaledVar, φ.map_one, CRing.one_mul]
  have hf1 : (Fin.last 1 : Fin 2) = ⟨1, by omega⟩ := rfl
  have hf0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
  have hfls : (Fin.last 0 : Fin 1).succ = ⟨1, by omega⟩ := rfl
  have hfc0 : (Fin.last 0 : Fin 1).castSucc = ⟨0, by omega⟩ := rfl
  have heq00 : (0 : Fin 1) = Fin.last 0 := rfl
  simp only [heq00, ↓reduceIte, hfc0, hf1, hf0, hfls]
  have hne01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by decide
  have hsw0 : swapFin (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by decide
  have hsw1 : swapFin (⟨1, by omega⟩ : Fin 2) ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by decide
  simp only [hne01, ↓reduceIte, hsw0, hsw1]
  rw [h00, h01, h10, h11, CRing.mul_neg, CRing.neg_neg]

theorem dc_perm_2_le_2 (p : Nat) : DcLe 2 2 p :=
  ⟨perm2Rep p, perm2Rep_isDetRep p⟩

theorem perm2_checkDetRep_5 : checkDetRep 2 2 5 (perm2Rep 5) = true := rfl

theorem dc_perm_2_le_2_via_checker : DcLe 2 2 5 :=
  ⟨perm2Rep 5, checkDetRep_sound 2 2 5 (perm2Rep 5) perm2_checkDetRep_5⟩

/-- Wrong 2×2 representation `[[x00, x01], [x10, x11]]` (computes `det_2 ≠ perm_2` over `F_5`). -/
def wrongPerm2Rep : AffineRep 2 2 (Fp 5)
  | ⟨0, _⟩, ⟨0, _⟩ => AffineForm.var ⟨0, by omega⟩ ⟨0, by omega⟩
  | ⟨0, _⟩, ⟨1, _⟩ => AffineForm.var ⟨0, by omega⟩ ⟨1, by omega⟩
  | ⟨1, _⟩, ⟨0, _⟩ => AffineForm.var ⟨1, by omega⟩ ⟨0, by omega⟩
  | ⟨1, _⟩, ⟨1, _⟩ => AffineForm.var ⟨1, by omega⟩ ⟨1, by omega⟩

theorem wrong_det_rep_perm2_rejected : checkDetRep 2 2 5 wrongPerm2Rep = false := rfl

/-! ## 7. Universal Grenet (2011) Theorem (`dc(perm_m) ≤ 2^m - 1` for all `m ≥ 1`) -/

def hasBit (u j : Nat) : Bool := (u / 2 ^ j) % 2 == 1

def popcount (m u : Nat) : Nat :=
  ((List.finRange m).filter (fun j => hasBit u j.val)).length

theorem hasBit_zero (j : Nat) : hasBit 0 j = false := by
  simp [hasBit]

theorem hasBit_true_iff (u j : Nat) : hasBit u j = true ↔ (u / 2 ^ j) % 2 = 1 := by
  simp [hasBit]

theorem hasBit_false_iff (u j : Nat) : hasBit u j = false ↔ (u / 2 ^ j) % 2 = 0 := by
  unfold hasBit
  cases h : (u / 2 ^ j) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by have := Nat.mod_lt (u / 2 ^ j) (by omega : 0 < 2); omega
    subst hr
    simp

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by omega)

theorem hasBit_add_pow2_same {u j : Nat} (h : hasBit u j = false) :
    hasBit (u + 2 ^ j) j = true := by
  rw [hasBit_false_iff] at h
  rw [hasBit_true_iff]
  rw [Nat.add_div_right u (pow2_pos j)]
  omega

theorem div_pow2_add_pow2_of_lt {u j k : Nat} (h : hasBit u j = false) (hjk : j < k) :
    (u + 2 ^ j) / 2 ^ k = u / 2 ^ k := by
  rw [hasBit_false_iff] at h
  have hposk : 0 < 2 ^ k := pow2_pos k
  have hposj : 0 < 2 ^ j := pow2_pos j
  have hposj1 : 0 < 2 ^ (j + 1) := pow2_pos (j + 1)
  have hpow_split : 2 ^ k = 2 ^ (j + 1) * 2 ^ (k - (j + 1)) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hpowj1 : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  have hmod_div : (u % 2 ^ (j + 1)) / 2 ^ j = 0 := by
    have hu : u = 2 ^ (j + 1) * (u / 2 ^ (j + 1)) + u % 2 ^ (j + 1) := (Nat.div_add_mod u _).symm
    have h1 : u / 2 ^ j = 2 * (u / 2 ^ (j + 1)) + (u % 2 ^ (j + 1)) / 2 ^ j := by
      have hterm : 2 ^ (j + 1) * (u / 2 ^ (j + 1)) = 2 ^ j * (2 * (u / 2 ^ (j + 1))) := by
        rw [hpowj1, Nat.mul_assoc]
      conv => lhs; rw [hu, hterm]
      rw [Nat.mul_add_div hposj]
    have hlt2 : (u % 2 ^ (j + 1)) / 2 ^ j < 2 := by
      have hm : u % 2 ^ (j + 1) < 2 ^ j * 2 := by
        have := Nat.mod_lt u hposj1
        omega
      exact Nat.div_lt_of_lt_mul hm
    have hmod2 : (u / 2 ^ j) % 2 = (2 * (u / 2 ^ (j + 1)) + (u % 2 ^ (j + 1)) / 2 ^ j) % 2 :=
      congrArg (· % 2) h1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at hmod2
    omega
  have hr_lt : u % 2 ^ (j + 1) < 2 ^ j := by
    have hdm := Nat.div_add_mod (u % 2 ^ (j + 1)) (2 ^ j)
    have hm := Nat.mod_lt (u % 2 ^ (j + 1)) hposj
    rw [hmod_div, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  have hR_mod : (u % 2 ^ k) % 2 ^ (j + 1) = u % 2 ^ (j + 1) := by
    conv => rhs; rw [← Nat.div_add_mod u (2 ^ k)]
    rw [hpow_split, Nat.mul_assoc, Nat.mul_add_mod]
  have hR_lt : u % 2 ^ k + 2 ^ j < 2 ^ k := by
    have hR := Nat.div_add_mod (u % 2 ^ k) (2 ^ (j + 1))
    have hR_div_lt : (u % 2 ^ k) / 2 ^ (j + 1) < 2 ^ (k - (j + 1)) := by
      have hm : u % 2 ^ k < 2 ^ (j + 1) * 2 ^ (k - (j + 1)) := by
        have := Nat.mod_lt u hposk
        omega
      exact Nat.div_lt_of_lt_mul hm
    have h1 : ((u % 2 ^ k) / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) ≤ 2 ^ (k - (j + 1)) * 2 ^ (j + 1) :=
      Nat.mul_le_mul_right _ hR_div_lt
    have h2 : 2 ^ (k - (j + 1)) * 2 ^ (j + 1) = 2 ^ k := by
      rw [Nat.mul_comm, ← hpow_split]
    have h3 : ((u % 2 ^ k) / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) =
        2 ^ (j + 1) * ((u % 2 ^ k) / 2 ^ (j + 1)) + 2 ^ (j + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    rw [h2, h3] at h1
    rw [hR_mod] at hR
    have h4 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [hpowj1]; omega
    omega
  conv => lhs; rw [← Nat.div_add_mod u (2 ^ k)]
  rw [Nat.add_assoc, Nat.mul_add_div hposk, Nat.div_eq_of_lt hR_lt, Nat.add_zero]

theorem hasBit_add_pow2_diff {u j k : Nat} (h : hasBit u j = false) (hne : k ≠ j) :
    hasBit (u + 2 ^ j) k = hasBit u k := by
  by_cases hkj : k < j
  · unfold hasBit
    have hpow : 2 ^ j = 2 ^ k * (2 * 2 ^ (j - k - 1)) := by
      have : j = k + 1 + (j - k - 1) := by omega
      conv => lhs; rw [this]
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    rw [hpow, Nat.add_comm u, Nat.mul_add_div (pow2_pos k), Nat.add_comm]
    have : (u / 2 ^ k + 2 * 2 ^ (j - k - 1)) % 2 = (u / 2 ^ k) % 2 := by omega
    rw [this]
  · have hjk : j < k := by omega
    unfold hasBit
    rw [div_pow2_add_pow2_of_lt h hjk]

theorem add_pow2_lt {u j m : Nat} (hu : u < 2 ^ m) (hjm : j < m) (h : hasBit u j = false) :
    u + 2 ^ j < 2 ^ m := by
  have hdiv := div_pow2_add_pow2_of_lt h hjm
  rw [Nat.div_eq_of_lt hu] at hdiv
  by_cases hlt : u + 2 ^ j < 2 ^ m
  · exact hlt
  · exfalso
    have hge : 1 ≤ (u + 2 ^ j) / 2 ^ m := Nat.div_pos (by omega) (pow2_pos m)
    omega

theorem hasBit_div2 (u k : Nat) : hasBit (u / 2) k = hasBit u (k + 1) := by
  unfold hasBit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem eq_of_hasBit_eq : ∀ {m u v : Nat}, u < 2 ^ m → v < 2 ^ m →
    (∀ j : Nat, j < m → hasBit u j = hasBit v j) → u = v
  | 0, u, v, hu, hv, _ => by simp at hu hv; omega
  | m + 1, u, v, hu, hv, hbits => by
    have h0 := hbits 0 (by omega)
    have hmod : u % 2 = v % 2 := by
      unfold hasBit at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      have hu2 := Nat.mod_lt u (by omega : 0 < 2)
      have hv2 := Nat.mod_lt v (by omega : 0 < 2)
      cases h1 : u % 2 with
      | zero =>
        cases h2 : v % 2 with
        | zero => rfl
        | succ r =>
          have : r = 0 := by omega
          subst this; rw [h1, h2] at h0; cases h0
      | succ r1 =>
        have : r1 = 0 := by omega
        subst this
        cases h2 : v % 2 with
        | zero => rw [h1, h2] at h0; cases h0
        | succ r2 =>
          have : r2 = 0 := by omega
          subst this; rfl
    have hdiv : u / 2 = v / 2 := by
      apply eq_of_hasBit_eq (m := m)
      · exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hu; exact hu)
      · exact Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hv; exact hv)
      · intro k hk
        rw [hasBit_div2, hasBit_div2]
        exact hbits (k + 1) (by omega)
    have hu' := Nat.div_add_mod u 2
    have hv' := Nat.div_add_mod v 2
    omega

theorem hasBit_pow2_sub_one {m j : Nat} (hjm : j < m) : hasBit (2 ^ m - 1) j = true := by
  have h1 : 2 ^ m - 1 = 2 ^ j * (2 ^ (m - j) - 1) + (2 ^ j - 1) := by
    have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hp1 : 1 ≤ 2 ^ (m - j) := pow2_pos _
    have hp2 : 1 ≤ 2 ^ j := pow2_pos _
    rw [Nat.mul_sub, Nat.mul_one, ← hpow]
    have : 2 ^ j ≤ 2 ^ m := by rw [hpow]; exact Nat.le_mul_of_pos_right _ hp1
    omega
  rw [hasBit_true_iff, h1, Nat.mul_add_div (pow2_pos j),
      Nat.div_eq_of_lt (by have := pow2_pos j; omega), Nat.add_zero]
  have hmj : 1 ≤ m - j := by omega
  have hpow2 : 2 ^ (m - j) = 2 * 2 ^ (m - j - 1) := by
    have : m - j = (m - j - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow2]
  have := pow2_pos (m - j - 1)
  omega

theorem popcount_zero (m : Nat) : popcount m 0 = 0 := by
  unfold popcount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j _
  simp [hasBit_zero]

theorem popcount_le (m u : Nat) : popcount m u ≤ m := by
  unfold popcount
  have := List.length_filter_le (fun j : Fin m => hasBit u j.val) (List.finRange m)
  simpa using this

theorem popcount_eq_m_iff {m u : Nat} (hu : u < 2 ^ m) :
    popcount m u = m ↔ u = 2 ^ m - 1 := by
  constructor
  · intro hpop
    have hall : ∀ j : Fin m, hasBit u j.val = true := by
      intro j
      have hlen : ((List.finRange m).filter (fun k => hasBit u k.val)).length =
          (List.finRange m).length := by
        simpa [popcount] using hpop
      have hfilt : (List.finRange m).filter (fun k => hasBit u k.val) = List.finRange m :=
        List.filter_eq_self.mpr (by
          -- If filter has same length as list, every element satisfies pred
          have hsub : ∀ {α : Type} (p : α → Bool) (l : List α),
              (l.filter p).length = l.length → ∀ x ∈ l, p x = true := by
            intro α p l
            induction l with
            | nil => intro _ _ hx; cases hx
            | cons x xs ih =>
              intro hl y hy
              rw [List.filter_cons] at hl
              cases hpx : p x with
              | true =>
                simp only [hpx, ↓reduceIte, List.length_cons] at hl
                cases List.mem_cons.mp hy with
                | inl h => subst h; exact hpx
                | inr h => exact ih (by omega) y h
              | false =>
                simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hl
                have := List.length_filter_le p xs
                omega
          exact hsub _ _ hlen)
      have hmem : j ∈ (List.finRange m).filter (fun k => hasBit u k.val) := by
        rw [hfilt]; exact List.mem_finRange j
      exact (List.mem_filter.mp hmem).2
    apply eq_of_hasBit_eq hu (by have := pow2_pos m; omega)
    intro j hj
    rw [hall ⟨j, hj⟩, hasBit_pow2_sub_one hj]
  · intro heq
    subst heq
    unfold popcount
    have hfilt : (List.finRange m).filter (fun j => hasBit (2 ^ m - 1) j.val) = List.finRange m := by
      rw [List.filter_eq_self]
      intro j _
      exact hasBit_pow2_sub_one j.isLt
    rw [hfilt, List.length_finRange]

theorem popcount_lt_of_lt {m u : Nat} (hu : u < 2 ^ m - 1) : popcount m u < m := by
  have hle := popcount_le m u
  have hne : popcount m u ≠ m := fun heq => by
    have := (popcount_eq_m_iff (by omega)).mp heq
    omega
  omega

theorem popcount_add_pow2 {m u : Nat} (j : Fin m) (h : hasBit u j.val = false) :
    popcount m (u + 2 ^ j.val) = popcount m u + 1 := by
  unfold popcount
  have haux : ∀ (l : List (Fin m)), l.Nodup → j ∈ l →
      (l.filter (fun k => hasBit (u + 2 ^ j.val) k.val)).length =
      (l.filter (fun k => hasBit u k.val)).length + 1 := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons, List.filter_cons]
      by_cases hxj : x = j
      · subst hxj
        have hrest : xs.filter (fun k => hasBit (u + 2 ^ x.val) k.val) =
            xs.filter (fun k => hasBit u k.val) := by
          apply List.filter_congr
          intro k hk
          have hne : k.val ≠ x.val := fun hv => hxnot (Fin.ext hv ▸ hk)
          exact hasBit_add_pow2_diff h hne
        rw [hasBit_add_pow2_same h, h, hrest]
        simp
      · have hjxs : j ∈ xs := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hxj
          | inr h => exact h
        have hne : x.val ≠ j.val := fun hv => hxj (Fin.ext hv)
        rw [hasBit_add_pow2_diff h hne]
        cases hasBit u x.val <;> simp [ih hxs hjxs, Nat.add_comm]
  exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange j)

theorem filter_compl_length {α : Type u} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases p x <;> simp <;> omega

/-- Unique unset bit when `popcount m u = m - 1` (for `1 ≤ m`). -/
def missingBit (m u : Nat) : Option (Fin m) :=
  (List.finRange m).find? (fun j => !hasBit u j.val)

theorem missingBit_unique {m u : Nat} (hpop : popcount m u = m - 1) (hm : 1 ≤ m) :
    ∃ j : Fin m, missingBit m u = some j ∧ hasBit u j.val = false ∧
      ∀ k : Fin m, hasBit u k.val = false → k = j := by
  have hcompl : ((List.finRange m).filter (fun k => !hasBit u k.val)).length = 1 := by
    have hsum := filter_compl_length (fun k : Fin m => hasBit u k.val) (List.finRange m)
    rw [List.length_finRange] at hsum
    change popcount m u + ((List.finRange m).filter (fun k => !hasBit u k.val)).length = m at hsum
    omega
  cases hf : (List.finRange m).filter (fun k => !hasBit u k.val) with
  | nil => rw [hf] at hcompl; simp at hcompl
  | cons j rest =>
    rw [hf] at hcompl
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hcompl
    subst hrest
    have hj_mem : j ∈ (List.finRange m).filter (fun k => !hasBit u k.val) := by
      rw [hf]; simp
    have hj_false : hasBit u j.val = false := by
      have := (List.mem_filter.mp hj_mem).2
      cases hb : hasBit u j.val <;> simp_all
    have huniq : ∀ k : Fin m, hasBit u k.val = false → k = j := by
      intro k hk
      have hk_mem : k ∈ (List.finRange m).filter (fun x => !hasBit u x.val) := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange k, by simp [hk]⟩
      rw [hf, List.mem_singleton] at hk_mem
      exact hk_mem
    have hfind : missingBit m u = some j := by
      unfold missingBit
      cases hres : (List.finRange m).find? (fun k => !hasBit u k.val) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hres j (List.mem_finRange j)
        simp [hj_false] at hfalse
      | some k =>
        have hk := List.find?_some hres
        have hkf : hasBit u k.val = false := by cases hb : hasBit u k.val <;> simp_all
        rw [huniq k hkf]
    exact ⟨j, hfind, hj_false, huniq⟩

/-- Edge-variable lookup for forward edges `u → v = u + 2^j`. -/
def forwardBit (m u v : Nat) : Option (Fin m) :=
  (List.finRange m).find? (fun j => !hasBit u j.val && decide (v = u + 2 ^ j.val))

theorem forwardBit_eq_some_iff {m u v : Nat} {j : Fin m} :
    forwardBit m u v = some j ↔ hasBit u j.val = false ∧ v = u + 2 ^ j.val := by
  constructor
  · intro h
    have hp := List.find?_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
    exact hp
  · intro ⟨hb, hv⟩
    unfold forwardBit
    cases hres : (List.finRange m).find? (fun k => !hasBit u k.val && decide (v = u + 2 ^ k.val)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hres j (List.mem_finRange j)
      simp [hb, hv] at this
    | some k =>
      have hk := List.find?_some hres
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
      have hpow : 2 ^ k.val = 2 ^ j.val := by omega
      have hkj : k.val = j.val := by
        by_cases hlt : k.val < j.val
        · have : 2 ^ k.val < 2 ^ j.val := Nat.pow_lt_pow_right (by omega) hlt
          omega
        · by_cases hgt : j.val < k.val
          · have : 2 ^ j.val < 2 ^ k.val := Nat.pow_lt_pow_right (by omega) hgt
            omega
          · omega
      exact congrArg some (Fin.ext hkj)

/-- Grenet (2011) affine determinantal representation of `perm_m` of size `(2^m - 1) × (2^m - 1)`. -/
def grenetRep (m p : Nat) : AffineRep m (2 ^ m - 1) (Fp p) :=
  fun u v =>
    if hm : 1 ≤ m then
      if v.val = 0 ∧ popcount m u.val = m - 1 then
        match missingBit m u.val with
        | some j => AffineForm.scaledVar ⟨m - 1, by omega⟩ j (CRing.pow (CRing.neg CRing.one) (m - 1))
        | none => AffineForm.zero
      else if u = v ∧ u.val ≠ 0 then
        AffineForm.ofConst CRing.one
      else if hpc : popcount m u.val < m - 1 then
        match forwardBit m u.val v.val with
        | some j => AffineForm.var ⟨popcount m u.val, by omega⟩ j
        | none => AffineForm.zero
      else
        AffineForm.zero
    else
      AffineForm.zero

/-- Direct evaluation of Grenet's matrix over any commutative ring `S`. -/
def grenetMat {S : Type u} [CRing S] (m : Nat) (X : Matrix m S) : Matrix (2 ^ m - 1) S :=
  fun u v =>
    if hm : 1 ≤ m then
      if v.val = 0 ∧ popcount m u.val = m - 1 then
        match missingBit m u.val with
        | some j => CRing.mul (CRing.pow (CRing.neg CRing.one) (m - 1)) (X ⟨m - 1, by omega⟩ j)
        | none => CRing.zero
      else if u = v ∧ u.val ≠ 0 then
        CRing.one
      else if hpc : popcount m u.val < m - 1 then
        match forwardBit m u.val v.val with
        | some j => X ⟨popcount m u.val, by omega⟩ j
        | none => CRing.zero
      else
        CRing.zero
    else
      CRing.zero

theorem evalRepHom_grenetRep {m p : Nat} {S : Type u} [CRing S]
    (φ : RingHom (Fp p) S) (X : Matrix m S) :
    evalRepHom φ (grenetRep m p) X = grenetMat m X := by
  funext u v
  unfold evalRepHom grenetRep grenetMat
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceDIte]
    by_cases hret : v.val = 0 ∧ popcount m u.val = m - 1
    · rw [ite_eq_left hret, ite_eq_left hret]
      cases missingBit m u.val with
      | none => exact evalFormHom_zero φ X
      | some j =>
        rw [evalFormHom_scaledVar, φ.map_pow, φ.map_neg, φ.map_one]
    · rw [ite_eq_right hret, ite_eq_right hret]
      by_cases hdiag : u = v ∧ u.val ≠ 0
      · rw [ite_eq_left hdiag, ite_eq_left hdiag]
        rw [evalFormHom_ofConst, φ.map_one]
      · rw [ite_eq_right hdiag, ite_eq_right hdiag]
        by_cases hpc : popcount m u.val < m - 1
        · rw [dite_eq_left hpc, dite_eq_left hpc]
          cases forwardBit m u.val v.val with
          | none => exact evalFormHom_zero φ X
          | some j =>
            unfold AffineForm.var
            rw [evalFormHom_scaledVar, φ.map_one, CRing.one_mul]
        · rw [dite_eq_right hpc, dite_eq_right hpc]
          exact evalFormHom_zero φ X
  · simp only [hm, ↓reduceDIte]
    exact evalFormHom_zero φ X

/-- Prefix subset bitmask for permutation `π : Perm m`: `mask π k = ∑_{i < k} 2^(π i)`. -/
def prefixMask {m : Nat} (π : Perm m) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if h : k < m then prefixMask π k + 2 ^ (π.toFun ⟨k, h⟩).val
    else prefixMask π k

theorem hasBit_prefixMask {m : Nat} (π : Perm m) :
    ∀ k ≤ m, ∀ i : Fin m, hasBit (prefixMask π k) (π.toFun i).val = decide (i.val < k) := by
  intro k hk
  induction k with
  | zero =>
    intro i
    simp [prefixMask, hasBit_zero]
  | succ k ih =>
    intro i
    have hkm : k < m := by omega
    unfold prefixMask
    simp only [hkm, ↓reduceDIte]
    have hprev := ih (by omega)
    have hunset : hasBit (prefixMask π k) (π.toFun ⟨k, hkm⟩).val = false := by
      rw [hprev ⟨k, hkm⟩]
      simp
    by_cases hik : i.val = k
    · have hi : i = ⟨k, hkm⟩ := Fin.ext hik
      subst hi
      rw [hasBit_add_pow2_same hunset]
      simp
    · have hne : (π.toFun i).val ≠ (π.toFun ⟨k, hkm⟩).val := fun hv =>
        hik (congrArg Fin.val (π.inj (Fin.ext hv)))
      rw [hasBit_add_pow2_diff hunset hne, hprev i]
      by_cases hlt : i.val < k
      · have hlt2 : i.val < k + 1 := by omega
        simp [hlt, hlt2]
      · have hnot : ¬ (i.val < k + 1) := by omega
        simp [hlt, hnot]

theorem popcount_prefixMask {m : Nat} (π : Perm m) :
    ∀ k ≤ m, popcount m (prefixMask π k) = k := by
  intro k hk
  induction k with
  | zero => exact popcount_zero m
  | succ k ih =>
    have hkm : k < m := by omega
    unfold prefixMask
    simp only [hkm, ↓reduceDIte]
    have hunset : hasBit (prefixMask π k) (π.toFun ⟨k, hkm⟩).val = false := by
      rw [hasBit_prefixMask π k (by omega) ⟨k, hkm⟩]
      simp
    rw [popcount_add_pow2 (π.toFun ⟨k, hkm⟩) hunset, ih (by omega)]

theorem prefixMask_lt {m : Nat} (π : Perm m) :
    ∀ k < m, prefixMask π k < 2 ^ m - 1 := by
  intro k hkm
  have hlt2m : ∀ r ≤ m, prefixMask π r < 2 ^ m := by
    intro r hr
    induction r with
    | zero => exact pow2_pos m
    | succ r ihr =>
      unfold prefixMask
      have hrm : r < m := by omega
      simp only [hrm, ↓reduceDIte]
      have hunset : hasBit (prefixMask π r) (π.toFun ⟨r, hrm⟩).val = false := by
        rw [hasBit_prefixMask π r (by omega) ⟨r, hrm⟩]; simp
      exact add_pow2_lt (ihr (by omega)) (π.toFun ⟨r, hrm⟩).isLt hunset
  have hle : prefixMask π k < 2 ^ m := hlt2m k (by omega)
  have hne : prefixMask π k ≠ 2 ^ m - 1 := fun heq => by
    have hpop := (popcount_eq_m_iff hle).mpr heq
    rw [popcount_prefixMask π k (by omega)] at hpop
    omega
  omega

/-- Construct an `m`-cycle `(v 0, v 1, ..., v (m-1))` fixing all other vertices. -/
def cyclePermAux {m N : Nat} (hm : 1 ≤ m) (v : Fin m → Fin N) : (k : Nat) → k < m → Perm N
  | 0, _ => Perm.id
  | k + 1, hk => (Perm.swap (v ⟨0, hm⟩) (v ⟨k + 1, hk⟩)).comp (cyclePermAux hm v k (by omega))

theorem cyclePermAux_sign {R : Type u} [CRing R] {m N : Nat} (hm : 1 ≤ m)
    (v : Fin m → Fin N) (hv : ∀ i j, v i = v j → i = j) :
    ∀ (k : Nat) (hk : k < m),
      Perm.permSign (R := R) (cyclePermAux hm v k hk) = CRing.pow (CRing.neg CRing.one) k
  | 0, _ => by simp [cyclePermAux, Perm.permSign_id, CRing.pow]
  | k + 1, hk => by
    unfold cyclePermAux
    have hne : v ⟨0, hm⟩ ≠ v ⟨k + 1, hk⟩ := fun h => by
      have := congrArg Fin.val (hv _ _ h); simp at this
    rw [Perm.permSign_swap_comp _ _ hne, cyclePermAux_sign hm v hv k (by omega)]
    rw [CRing.pow, CRing.mul_comm, CRing.neg_one_mul]

theorem cyclePermAux_spec {m N : Nat} (hm : 1 ≤ m)
    (v : Fin m → Fin N) (hv : ∀ i j, v i = v j → i = j) :
    ∀ (k : Nat) (hk : k < m),
      (∀ (i : Fin m) (_hi : i.val < k), (cyclePermAux hm v k hk).toFun (v i) = v ⟨i.val + 1, by omega⟩) ∧
      (cyclePermAux hm v k hk).toFun (v ⟨k, hk⟩) = v ⟨0, hm⟩ ∧
      (∀ x : Fin N, (∀ i : Fin m, i.val ≤ k → x ≠ v i) → (cyclePermAux hm v k hk).toFun x = x)
  | 0, _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i.val), rfl, fun _ _ => rfl⟩
  | k + 1, hk => by
    have ⟨ih_step, ih_wrap, ih_fix⟩ := cyclePermAux_spec hm v hv k (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      unfold cyclePermAux
      simp only [Perm.comp_apply, Perm.swap_apply]
      by_cases hik : i.val < k
      · rw [ih_step i hik]
        have hne0 : v ⟨i.val + 1, by omega⟩ ≠ v ⟨0, hm⟩ := fun h => by
          have := congrArg Fin.val (hv _ _ h); simp at this
        have hnek : v ⟨i.val + 1, by omega⟩ ≠ v ⟨k + 1, hk⟩ := fun h => by
          have := congrArg Fin.val (hv _ _ h); simp at this; omega
        exact swapFin_other hne0 hnek
      · have hik_val : i.val = k := by omega
        have hik_eq : i = ⟨k, by omega⟩ := Fin.ext hik_val
        have hik1_eq : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext (by simp [hik_val])
        rw [hik1_eq, hik_eq, ih_wrap, swapFin_left]
    · unfold cyclePermAux
      simp only [Perm.comp_apply, Perm.swap_apply]
      have hnot : ∀ i : Fin m, i.val ≤ k → v ⟨k + 1, hk⟩ ≠ v i := fun i hi h => by
        have := congrArg Fin.val (hv _ _ h); simp at this; omega
      rw [ih_fix _ hnot, swapFin_right]
    · intro x hx
      unfold cyclePermAux
      simp only [Perm.comp_apply, Perm.swap_apply]
      rw [ih_fix x (fun i hi => hx i (by omega))]
      exact swapFin_other (hx ⟨0, hm⟩ (by simp)) (hx ⟨k + 1, hk⟩ (by simp))

def grenetVertex {m : Nat} (π : Perm m) (k : Fin m) : Fin (2 ^ m - 1) :=
  ⟨prefixMask π k.val, prefixMask_lt π k.val k.isLt⟩

theorem grenetVertex_inj {m : Nat} (π : Perm m) {i j : Fin m}
    (h : grenetVertex π i = grenetVertex π j) : i = j := by
  have hv := congrArg (fun x : Fin (2 ^ m - 1) => popcount m x.val) h
  simp only [grenetVertex, popcount_prefixMask π i.val (by omega),
             popcount_prefixMask π j.val (by omega)] at hv
  exact Fin.ext hv

def grenetPerm {m : Nat} (hm : 1 ≤ m) (π : Perm m) : Perm (2 ^ m - 1) :=
  cyclePermAux hm (grenetVertex π) (m - 1) (by omega)

theorem grenetPerm_sign {R : Type u} [CRing R] {m : Nat} (hm : 1 ≤ m) (π : Perm m) :
    Perm.permSign (R := R) (grenetPerm hm π) = CRing.pow (CRing.neg CRing.one) (m - 1) :=
  cyclePermAux_sign hm (grenetVertex π) (fun _ _ h => grenetVertex_inj π h) (m - 1) (by omega)

theorem grenetPerm_step {m : Nat} (hm : 1 ≤ m) (π : Perm m) (k : Fin m) (hk : k.val < m - 1) :
    (grenetPerm hm π).toFun (grenetVertex π k) = grenetVertex π ⟨k.val + 1, by omega⟩ :=
  (cyclePermAux_spec hm (grenetVertex π) (fun _ _ h => grenetVertex_inj π h) (m - 1) (by omega)).1 k hk

theorem grenetPerm_wrap {m : Nat} (hm : 1 ≤ m) (π : Perm m) :
    (grenetPerm hm π).toFun (grenetVertex π ⟨m - 1, by omega⟩) = grenetVertex π ⟨0, hm⟩ :=
  (cyclePermAux_spec hm (grenetVertex π) (fun _ _ h => grenetVertex_inj π h) (m - 1) (by omega)).2.1

theorem grenetPerm_fix {m : Nat} (hm : 1 ≤ m) (π : Perm m) (u : Fin (2 ^ m - 1))
    (hu : ∀ k : Fin m, u ≠ grenetVertex π k) : (grenetPerm hm π).toFun u = u :=
  (cyclePermAux_spec hm (grenetVertex π) (fun _ _ h => grenetVertex_inj π h) (m - 1) (by omega)).2.2 u
    (fun k _ => hu k)

theorem grenetPerm_inj {m : Nat} (hm : 1 ≤ m) {π1 π2 : Perm m}
    (h : grenetPerm hm π1 = grenetPerm hm π2) : π1 = π2 := by
  have hv_eq : ∀ k : Fin m, grenetVertex π1 k = grenetVertex π2 k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Fin.ext rfl
    | succ k ih =>
      have hk1 : k < m - 1 := by omega
      have hprev := ih (by omega)
      rw [← grenetPerm_step hm π1 ⟨k, by omega⟩ hk1,
          ← grenetPerm_step hm π2 ⟨k, by omega⟩ hk1, h, hprev]
  apply Perm.ext
  intro k
  by_cases hk : k.val < m - 1
  · have h1 := congrArg Fin.val (hv_eq ⟨k.val + 1, by omega⟩)
    have h0 := congrArg Fin.val (hv_eq k)
    simp only [grenetVertex, prefixMask, k.isLt, ↓reduceDIte] at h1 h0
    have hpow : 2 ^ (π1.toFun k).val = 2 ^ (π2.toFun k).val := by
      have h1' : prefixMask π1 k.val + 2 ^ (π1.toFun k).val =
          prefixMask π2 k.val + 2 ^ (π2.toFun k).val := h1
      omega
    apply Fin.ext
    by_cases hlt : (π1.toFun k).val < (π2.toFun k).val
    · have := Nat.pow_lt_pow_right (a := 2) (by omega) hlt; omega
    · by_cases hgt : (π2.toFun k).val < (π1.toFun k).val
      · have := Nat.pow_lt_pow_right (a := 2) (by omega) hgt; omega
      · omega
  · have hlast_lt : m - 1 < m := by omega
    have hk_last : k = ⟨m - 1, hlast_lt⟩ := Fin.ext (by simp; have := k.isLt; omega)
    rw [hk_last]
    have hlast := congrArg Fin.val (hv_eq ⟨m - 1, hlast_lt⟩)
    simp only [grenetVertex] at hlast
    have hpop : popcount m (prefixMask π1 (m - 1)) = m - 1 := popcount_prefixMask π1 (m - 1) (by omega)
    rcases missingBit_unique hpop hm with ⟨j, _, _, huniq⟩
    have hj1 : hasBit (prefixMask π1 (m - 1)) (π1.toFun ⟨m - 1, hlast_lt⟩).val = false := by
      rw [hasBit_prefixMask π1 (m - 1) (by omega)]; simp
    have hj2 : hasBit (prefixMask π1 (m - 1)) (π2.toFun ⟨m - 1, hlast_lt⟩).val = false := by
      rw [hlast, hasBit_prefixMask π2 (m - 1) (by omega)]; simp
    rw [huniq _ hj1, huniq _ hj2]

/-- Signed determinant weight of `grenetPerm hm π` equals the permanent weight of `π`. -/
theorem grenetPerm_weight {S : Type u} [CRing S] {m : Nat} (hm : 1 ≤ m)
    (X : Matrix m S) (π : Perm m) :
    CRing.mul (Perm.permSign (grenetPerm hm π)) (prodTerm (grenetPerm hm π) (grenetMat m X)) =
    prodTerm π X := by
  let N := 2 ^ m - 1
  let isCycle (u : Fin N) : Bool := (List.finRange m).any (fun k => decide (u = grenetVertex π k))
  have hprod_split : prodTerm (grenetPerm hm π) (grenetMat m X) =
      CRing.mul
        (CRing.prodList ((List.finRange N).filter isCycle)
          (fun u => grenetMat m X u ((grenetPerm hm π).toFun u)))
        (CRing.prodList ((List.finRange N).filter (fun u => !isCycle u))
          (fun u => grenetMat m X u ((grenetPerm hm π).toFun u))) := by
    unfold prodTerm
    have hperm : (List.finRange N).Perm
        ((List.finRange N).filter isCycle ++ (List.finRange N).filter (fun u => !isCycle u)) := by
      have haux : ∀ (l : List (Fin N)),
          l.Perm (l.filter isCycle ++ l.filter (fun u => !isCycle u)) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons]
          cases hc : isCycle x with
          | true =>
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
            exact List.Perm.cons x ih
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            exact (List.Perm.cons x ih).trans List.perm_middle.symm
      exact haux (List.finRange N)
    rw [CRing.prodList_perm hperm, CRing.prodList_append]
  have houtside : CRing.prodList ((List.finRange N).filter (fun u => !isCycle u))
        (fun u => grenetMat m X u ((grenetPerm hm π).toFun u)) = CRing.one := by
    rw [CRing.prodList_congr (g := fun _ => CRing.one)]
    · exact CRing.prodList_one _
    · intro u hu
      have hnotc : ∀ k : Fin m, u ≠ grenetVertex π k := by
        intro k heq
        have hf := (List.mem_filter.mp hu).2
        have hany : isCycle u = true := by
          unfold isCycle
          rw [List.any_eq_true]
          exact ⟨k, List.mem_finRange k, decide_eq_true heq⟩
        rw [hany] at hf
        cases hf
      have hfix : (grenetPerm hm π).toFun u = u := grenetPerm_fix hm π u hnotc
      have hu0 : u.val ≠ 0 := fun hv => hnotc ⟨0, hm⟩ (Fin.ext hv)
      rw [hfix]
      unfold grenetMat
      simp only [hm, ↓reduceDIte, hu0, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
  have hinside : CRing.prodList ((List.finRange N).filter isCycle)
        (fun u => grenetMat m X u ((grenetPerm hm π).toFun u)) =
      CRing.mul (CRing.pow (CRing.neg CRing.one) (m - 1)) (prodTerm π X) := by
    have hbij : CRing.prodList (List.finRange m)
          (fun k => grenetMat m X (grenetVertex π k) ((grenetPerm hm π).toFun (grenetVertex π k))) =
        CRing.prodList ((List.finRange N).filter isCycle)
          (fun u => grenetMat m X u ((grenetPerm hm π).toFun u)) :=
      CRing.prodList_bijection (List.nodup_finRange m)
        (nodup_filter isCycle (List.nodup_finRange N)) (grenetVertex π)
        (fun a _ b _ h => grenetVertex_inj π h)
        (fun u => by
          rw [List.mem_filter]
          constructor
          · intro ⟨_, hc⟩
            unfold isCycle at hc
            rw [List.any_eq_true] at hc
            rcases hc with ⟨k, hk, heq⟩
            exact ⟨k, hk, (of_decide_eq_true heq).symm⟩
          · rintro ⟨k, _, rfl⟩
            refine ⟨List.mem_finRange _, ?_⟩
            unfold isCycle
            rw [List.any_eq_true]
            exact ⟨k, List.mem_finRange k, decide_eq_true rfl⟩)
        (fun u => grenetMat m X u ((grenetPerm hm π).toFun u))
    rw [← hbij]
    have hlast_lt : m - 1 < m := by omega
    have hentry : ∀ k : Fin m,
        grenetMat m X (grenetVertex π k) ((grenetPerm hm π).toFun (grenetVertex π k)) =
        if k.val = m - 1 then
          CRing.mul (CRing.pow (CRing.neg CRing.one) (m - 1)) (X k (π.toFun k))
        else X k (π.toFun k) := by
      intro k
      by_cases hlast : k.val = m - 1
      · have hk_eq : k = ⟨m - 1, hlast_lt⟩ := Fin.ext hlast
        rw [hk_eq, grenetPerm_wrap hm π]
        simp only [↓reduceIte]
        unfold grenetMat
        have hpop : popcount m (grenetVertex π ⟨m - 1, hlast_lt⟩).val = m - 1 :=
          popcount_prefixMask π (m - 1) (by omega)
        have hv0 : (grenetVertex π ⟨0, hm⟩).val = 0 := rfl
        simp only [hm, ↓reduceDIte, hv0, hpop, and_self, ↓reduceIte]
        rcases missingBit_unique hpop hm with ⟨j, hfind, _, huniq⟩
        have hfalse : hasBit (grenetVertex π ⟨m - 1, hlast_lt⟩).val (π.toFun ⟨m - 1, hlast_lt⟩).val = false := by
          change hasBit (prefixMask π (m - 1)) (π.toFun ⟨m - 1, hlast_lt⟩).val = false
          rw [hasBit_prefixMask π (m - 1) (by omega)]; simp
        have hj_eq : j = π.toFun ⟨m - 1, hlast_lt⟩ := (huniq _ hfalse).symm
        rw [hfind, hj_eq]
      · have hlt : k.val < m - 1 := by omega
        rw [grenetPerm_step hm π k hlt]
        simp only [hlast, ↓reduceIte]
        unfold grenetMat
        have hpop : popcount m (grenetVertex π k).val = k.val :=
          popcount_prefixMask π k.val (by omega)
        have hv_ne_u : grenetVertex π k ≠ grenetVertex π ⟨k.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (grenetVertex_inj π h); simp at this
        have hret_false : ¬ ((grenetVertex π ⟨k.val + 1, by omega⟩).val = 0 ∧
            popcount m (grenetVertex π k).val = m - 1) := by
          rw [hpop]; omega
        have hpc_lt : popcount m (grenetVertex π k).val < m - 1 := by rw [hpop]; omega
        simp only [hm, ↓reduceDIte, hret_false, ↓reduceIte, hv_ne_u, false_and, hpc_lt]
        have hfb : forwardBit m (grenetVertex π k).val (grenetVertex π ⟨k.val + 1, by omega⟩).val =
            some (π.toFun k) := by
          rw [forwardBit_eq_some_iff]
          refine ⟨?_, ?_⟩
          · change hasBit (prefixMask π k.val) (π.toFun k).val = false
            rw [hasBit_prefixMask π k.val (by omega)]; simp
          · change prefixMask π (k.val + 1) = prefixMask π k.val + 2 ^ (π.toFun k).val
            simp [prefixMask, k.isLt]
        rw [hfb]
        have hidx : (⟨popcount m (grenetVertex π k).val, by omega⟩ : Fin m) = k := Fin.ext hpop
        rw [hidx]
    rw [CRing.prodList_congr (fun k _ => hentry k)]
    unfold prodTerm
    rw [CRing.prodList_extract (List.nodup_finRange m) (List.mem_finRange (⟨m - 1, hlast_lt⟩ : Fin m)),
        CRing.prodList_extract (List.nodup_finRange m) (List.mem_finRange (⟨m - 1, hlast_lt⟩ : Fin m))
          (fun k => X k (π.toFun k))]
    simp only [↓reduceIte, CRing.mul_assoc]
    congr 1; congr 1
    apply CRing.prodList_congr
    intro k hk
    have hne : k ≠ ⟨m - 1, hlast_lt⟩ := by simpa using (List.mem_filter.mp hk).2
    have hne_v : k.val ≠ m - 1 := fun hv => hne (Fin.ext hv)
    simp [hne_v]
  rw [hprod_split, houtside, CRing.mul_one, hinside, grenetPerm_sign,
      ← CRing.mul_assoc, CRing.neg_one_pow_mul_self, CRing.one_mul]

/-- Allowed edges of Grenet's directed graph. -/
def isGrenetEdge (m : Nat) (u v : Fin (2 ^ m - 1)) : Prop :=
  (v.val = 0 ∧ popcount m u.val = m - 1) ∨
  (u = v ∧ u.val ≠ 0) ∨
  (popcount m u.val < m - 1 ∧ ∃ j : Fin m, hasBit u.val j.val = false ∧ v.val = u.val + 2 ^ j.val)

theorem grenetMat_eq_zero_of_not_edge {S : Type u} [CRing S] {m : Nat} (hm : 1 ≤ m)
    (X : Matrix m S) (u v : Fin (2 ^ m - 1)) (hnot : ¬ isGrenetEdge m u v) :
    grenetMat m X u v = CRing.zero := by
  unfold grenetMat
  simp only [hm, ↓reduceDIte]
  have h1 : ¬ (v.val = 0 ∧ popcount m u.val = m - 1) := fun h => hnot (Or.inl h)
  have h2 : ¬ (u = v ∧ u.val ≠ 0) := fun h => hnot (Or.inr (Or.inl h))
  simp only [h1, h2, ↓reduceIte]
  by_cases hpc : popcount m u.val < m - 1
  · simp only [hpc, ↓reduceDIte]
    cases hfb : forwardBit m u.val v.val with
    | none => rfl
    | some j =>
      exfalso
      exact hnot (Or.inr (Or.inr ⟨hpc, j, forwardBit_eq_some_iff.mp hfb⟩))
  · simp only [hpc, ↓reduceDIte]

def iterPerm {n : Nat} (σ : Perm n) : Nat → Fin n → Fin n
  | 0, x => x
  | k + 1, x => σ.toFun (iterPerm σ k x)

/-- Every permutation supported solely on Grenet edges is `grenetPerm hm π` for some `π : Perm m`. -/
theorem grenet_support_characterization {m : Nat} (hm : 1 ≤ m) (σ : Perm (2 ^ m - 1))
    (hvalid : ∀ u : Fin (2 ^ m - 1), isGrenetEdge m u (σ.toFun u)) :
    ∃ π : Perm m, σ = grenetPerm hm π := by
  have hN : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  let v0 : Fin (2 ^ m - 1) := ⟨0, hN⟩
  let u : Nat → Fin (2 ^ m - 1) := fun k => iterPerm σ k v0
  -- Step 1: popcount (u k) = k for k < m, and u (k+1) = u k + 2^(j_k) for k < m - 1
  have hu_pop : ∀ k < m, popcount m (u k).val = k ∧
      (k < m - 1 → ∃ j : Fin m, hasBit (u k).val j.val = false ∧ (u (k + 1)).val = (u k).val + 2 ^ j.val) := by
    intro k hk
    induction k with
    | zero =>
      have hpop0 : popcount m (u 0).val = 0 := popcount_zero m
      refine ⟨hpop0, fun hlt => ?_⟩
      cases hvalid v0 with
      | inl hret =>
        have hpopv0 : popcount m v0.val = 0 := hpop0
        rw [hpopv0] at hret; omega
      | inr hrest =>
        cases hrest with
        | inl hdiag => exact absurd rfl hdiag.2
        | inr hfwd => exact hfwd.2
    | succ k ih =>
      have ⟨hpop_k, hstep_k⟩ := ih (by omega)
      rcases hstep_k (by omega) with ⟨jk, hjk_false, hjk_eq⟩
      have hpop_succ : popcount m (u (k + 1)).val = k + 1 := by
        rw [hjk_eq, popcount_add_pow2 jk hjk_false, hpop_k]
      refine ⟨hpop_succ, fun hlt => ?_⟩
      have hnot_fix : σ.toFun (u (k + 1)) ≠ u (k + 1) := by
        intro hfix
        have heq := σ.inj (hfix : σ.toFun (u (k + 1)) = σ.toFun (u k))
        have hp := congrArg (fun x : Fin (2 ^ m - 1) => popcount m x.val) heq
        rw [hpop_succ, hpop_k] at hp
        omega
      cases hvalid (u (k + 1)) with
      | inl hret => rw [hpop_succ] at hret; omega
      | inr hrest =>
        cases hrest with
        | inl hdiag => exact absurd hdiag.1.symm hnot_fix
        | inr hfwd => exact hfwd.2
  -- Step 2: σ (u (m - 1)) = v0
  have hu_wrap : σ.toFun (u (m - 1)) = v0 := by
    have hpop_last : popcount m (u (m - 1)).val = m - 1 := (hu_pop (m - 1) (by omega)).1
    cases hvalid (u (m - 1)) with
    | inl hret => exact Fin.ext hret.1
    | inr hrest =>
      cases hrest with
      | inl hdiag =>
        exfalso
        by_cases hm1 : m = 1
        · subst hm1
          have : (u 0).val = 0 := rfl
          exact hdiag.2 this
        · have hpop_prev : popcount m (u (m - 2)).val = m - 2 := (hu_pop (m - 2) (by omega)).1
          have hstep : u (m - 1) = σ.toFun (u (m - 2)) := by
            have : m - 1 = (m - 2) + 1 := by omega
            conv => lhs; rw [this]
            rfl
          have heq : u (m - 1) = u (m - 2) := σ.inj (hdiag.1.symm.trans hstep)
          have hp := congrArg (fun x : Fin (2 ^ m - 1) => popcount m x.val) heq
          rw [hpop_last, hpop_prev] at hp
          omega
      | inr hfwd => rw [hpop_last] at hfwd; omega
  -- Step 3: Extract the chosen bit `jFun k : Fin m` at each step `k : Fin m`
  let jFun (k : Fin m) : Fin m :=
    if hk : k.val < m - 1 then
      match forwardBit m (u k.val).val (u (k.val + 1)).val with
      | some j => j
      | none => ⟨0, hm⟩
    else
      match missingBit m (u (m - 1)).val with
      | some j => j
      | none => ⟨0, hm⟩
  have hj_step : ∀ k : Fin m, k.val < m - 1 →
      hasBit (u k.val).val (jFun k).val = false ∧
      (u (k.val + 1)).val = (u k.val).val + 2 ^ (jFun k).val := by
    intro k hk
    rcases (hu_pop k.val k.isLt).2 hk with ⟨j, hjf, hjeq⟩
    have hfb : forwardBit m (u k.val).val (u (k.val + 1)).val = some j :=
      forwardBit_eq_some_iff.mpr ⟨hjf, hjeq⟩
    have hjfun : jFun k = j := by simp [jFun, hk, hfb]
    rw [hjfun]
    exact ⟨hjf, hjeq⟩
  have hj_last : hasBit (u (m - 1)).val (jFun ⟨m - 1, by omega⟩).val = false := by
    have hpop_last : popcount m (u (m - 1)).val = m - 1 := (hu_pop (m - 1) (by omega)).1
    rcases missingBit_unique hpop_last hm with ⟨j, hfind, hjf, _⟩
    have hjfun : jFun ⟨m - 1, by omega⟩ = j := by simp [jFun, hfind]
    rw [hjfun]
    exact hjf
  -- Show hasBit (u k) (jFun i) = decide (i < k) for all k < m, i < m
  have hlast_lt : m - 1 < m := by omega
  have hu_bits : ∀ k < m, ∀ i : Fin m, i.val < k → hasBit (u k).val (jFun i).val = true := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      have hkm : k < m := by omega
      have hkl : k < m - 1 := by omega
      have ⟨hjf, hjeq⟩ := hj_step ⟨k, hkm⟩ hkl
      rw [hjeq]
      by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, hkm⟩ := Fin.ext hik
        rw [hi_eq]
        exact hasBit_add_pow2_same hjf
      · have hprev := ih hkm i (by omega)
        have hne : (jFun i).val ≠ (jFun ⟨k, hkm⟩).val := fun hv => by
          rw [hv, hjf] at hprev; cases hprev
        rw [hasBit_add_pow2_diff hjf hne, hprev]
  -- Deduce jFun is injective on Fin m
  have hj_inj : ∀ a b : Fin m, jFun a = jFun b → a = b := by
    intro a b hab
    by_cases hlt : a.val < b.val
    · exfalso
      have htrue := hu_bits b.val b.isLt a hlt
      have hfalse : hasBit (u b.val).val (jFun b).val = false := by
        by_cases hbl : b.val < m - 1
        · exact (hj_step b hbl).1
        · have hb_eq : b = ⟨m - 1, hlast_lt⟩ := Fin.ext (by simp; have := b.isLt; omega)
          rw [hb_eq]; exact hj_last
      rw [hab, hfalse] at htrue; cases htrue
    · by_cases hgt : b.val < a.val
      · exfalso
        have htrue := hu_bits a.val a.isLt b hgt
        have hfalse : hasBit (u a.val).val (jFun a).val = false := by
          by_cases hal : a.val < m - 1
          · exact (hj_step a hal).1
          · have ha_eq : a = ⟨m - 1, hlast_lt⟩ := Fin.ext (by simp; have := a.isLt; omega)
            rw [ha_eq]; exact hj_last
        rw [← hab, hfalse] at htrue; cases htrue
      · exact Fin.ext (by omega)
  -- Build the inverse of injective jFun on Fin m (pigeonhole: image has nodup length m)
  have hj_surj : ∀ y : Fin m, ∃ x : Fin m, jFun x = y := by
    intro y
    have hnd : ((List.finRange m).map jFun).Nodup :=
      nodup_map_inj_on (List.nodup_finRange m) jFun (fun a _ b _ h => hj_inj a b h)
    have hsub : ∀ z ∈ (List.finRange m).map jFun, z ∈ List.finRange m := fun z _ => List.mem_finRange z
    have hlen : ((List.finRange m).map jFun).length = (List.finRange m).length := by simp
    -- Every nodup sublist of finRange m with length m contains y
    have hmem : y ∈ (List.finRange m).map jFun := by
      by_cases hy : y ∈ (List.finRange m).map jFun
      · exact hy
      · exfalso
        have hsub2 : ∀ z ∈ (List.finRange m).map jFun,
            z ∈ (List.finRange m).filter (fun w => decide (w ≠ y)) := fun z hz => by
          rw [List.mem_filter]
          exact ⟨List.mem_finRange z, decide_eq_true (fun hzy => hy (hzy ▸ hz))⟩
        have hle_len : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
            l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
          intro α _ l1 l2 h1 hinc
          induction l1 generalizing l2 with
          | nil => exact Nat.zero_le _
          | cons a as iha =>
            have ⟨hanot, has⟩ := List.nodup_cons.mp h1
            have ha2 : a ∈ l2 := hinc a (by simp)
            have hle := iha (l2.erase a) has (fun z hz => by
              have hz2 : z ∈ l2 := hinc z (by simp [hz])
              have hza : z ≠ a := fun h => hanot (h ▸ hz)
              exact (List.mem_erase_of_ne hza).mpr hz2)
            have hlen_e : (l2.erase a).length + 1 = l2.length := by
              rw [List.length_erase_of_mem ha2]
              have hpos : 0 < l2.length := List.length_pos_of_mem ha2
              omega
            simp only [List.length_cons]
            omega
        have h1 := hle_len ((List.finRange m).map jFun)
          ((List.finRange m).filter (fun w => decide (w ≠ y))) hnd hsub2
        have h2 : ((List.finRange m).filter (fun w => decide (w ≠ y))).length = m - 1 := by
          have hs := filter_compl_length (fun w : Fin m => decide (w = y)) (List.finRange m)
          have heq1 : ((List.finRange m).filter (fun w => decide (w = y))).length = 1 := by
            have haux : ∀ (l : List (Fin m)), l.Nodup → y ∈ l →
                (l.filter (fun w => decide (w = y))).length = 1 := by
              intro l hndl hyl
              induction l with
              | nil => cases hyl
              | cons a as ihl =>
                have ⟨hanot, has⟩ := List.nodup_cons.mp hndl
                rw [List.filter_cons]
                by_cases hay : a = y
                · subst hay
                  simp only [decide_true, ↓reduceIte, List.length_cons]
                  have hnil : as.filter (fun w => decide (w = a)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro w hw hdec
                    exact hanot (of_decide_eq_true hdec ▸ hw)
                  rw [hnil]; rfl
                · have hyas : y ∈ as := by
                    cases List.mem_cons.mp hyl with
                    | inl h => exact absurd h.symm hay
                    | inr h => exact h
                  simp [hay, ihl has hyas]
            exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange y)
          have hfeq : (List.finRange m).filter (fun w => !decide (w = y)) =
              (List.finRange m).filter (fun w => decide (w ≠ y)) := by
            apply List.filter_congr
            intro w _
            by_cases hwy : w = y <;> simp [hwy]
          rw [hfeq, heq1, List.length_finRange] at hs
          omega
        simp only [List.length_map, List.length_finRange] at h1
        omega
    rcases List.mem_map.mp hmem with ⟨x, _, hxy⟩
    exact ⟨x, hxy⟩
  let invFun (y : Fin m) : Fin m :=
    match (List.finRange m).find? (fun x => decide (jFun x = y)) with
    | some x => x
    | none => ⟨0, hm⟩
  have hinv_right : ∀ y : Fin m, jFun (invFun y) = y := by
    intro y
    unfold invFun
    cases hres : (List.finRange m).find? (fun x => decide (jFun x = y)) with
    | none =>
      exfalso
      rcases hj_surj y with ⟨x, hxy⟩
      have := List.find?_eq_none.mp hres x (List.mem_finRange x)
      simp [hxy] at this
    | some x =>
      have h := List.find?_some hres
      exact of_decide_eq_true h
  let π : Perm m := {
    toFun := jFun
    invFun := invFun
    left_inv := fun x => hj_inj _ _ (hinv_right (jFun x))
    right_inv := hinv_right
  }
  -- Step 4: u k = grenetVertex π k for all k : Fin m
  have hu_eq_v : ∀ k : Fin m, u k.val = grenetVertex π k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Fin.ext rfl
    | succ k ih =>
      apply Fin.ext
      have hkm : k < m := by omega
      have hkl : k < m - 1 := by omega
      have hprev := congrArg Fin.val (ih hkm)
      have hstep := (hj_step ⟨k, hkm⟩ hkl).2
      rw [hstep, hprev]
      change prefixMask π k + 2 ^ (π.toFun ⟨k, hkm⟩).val = prefixMask π (k + 1)
      simp [prefixMask, hkm]
  -- Step 5: Every vertex outside the orbit {u 0, ..., u (m-1)} must be fixed by σ
  have hfix_out : ∀ w : Fin (2 ^ m - 1), (∀ k : Fin m, w ≠ u k.val) → σ.toFun w = w := by
    intro w hw
    by_cases hfix : σ.toFun w = w
    · exact hfix
    · exfalso
      -- By induction on t, iterPerm σ t w is outside the orbit, not fixed, and popcount grows by t!
      have hgrow : ∀ t : Nat,
          (∀ k : Fin m, iterPerm σ t w ≠ u k.val) ∧
          σ.toFun (iterPerm σ t w) ≠ iterPerm σ t w ∧
          popcount m (iterPerm σ t w).val = popcount m w.val + t := by
        intro t
        induction t with
        | zero => exact ⟨hw, hfix, by simp [iterPerm]⟩
        | succ t iht =>
          rcases iht with ⟨hout, hne_fix, hpop_t⟩
          let wt := iterPerm σ t w
          have hwt_fwd : popcount m (σ.toFun wt).val = popcount m wt.val + 1 := by
            cases hvalid wt with
            | inl hret =>
              exfalso
              have h0 : σ.toFun wt = v0 := Fin.ext hret.1
              have heq := σ.inj (h0.trans hu_wrap.symm)
              exact hout ⟨m - 1, by omega⟩ heq
            | inr hrest =>
              cases hrest with
              | inl hdiag => exact absurd hdiag.1.symm hne_fix
              | inr hfwd =>
                rcases hfwd.2 with ⟨j, hjf, hjeq⟩
                rw [hjeq, popcount_add_pow2 j hjf]
          have hout' : ∀ k : Fin m, σ.toFun wt ≠ u k.val := by
            intro k heq
            by_cases hk0 : k.val = 0
            · have hk_eq : k = ⟨0, hm⟩ := Fin.ext hk0
              subst hk_eq
              have := σ.inj (heq.trans hu_wrap.symm)
              exact hout ⟨m - 1, by omega⟩ this
            · have hprev_eq : u k.val = σ.toFun (u (k.val - 1)) := by
                have : k.val = (k.val - 1) + 1 := by omega
                conv => lhs; rw [this]
                rfl
              have := σ.inj (heq.trans hprev_eq)
              exact hout ⟨k.val - 1, by omega⟩ this
          have hne_fix' : σ.toFun (σ.toFun wt) ≠ σ.toFun wt := fun heq => hne_fix (σ.inj heq)
          exact ⟨hout', hne_fix', by change popcount m (σ.toFun wt).val = _; rw [hwt_fwd, hpop_t]; omega⟩
      have hpop_m := (hgrow m).2.2
      have hlt_m := popcount_lt_of_lt (iterPerm σ m w).isLt
      omega
  -- Step 6: Conclude σ = grenetPerm hm π
  refine ⟨π, Perm.ext fun x => ?_⟩
  by_cases hin : ∃ k : Fin m, x = grenetVertex π k
  · rcases hin with ⟨k, rfl⟩
    by_cases hlt : k.val < m - 1
    · rw [grenetPerm_step hm π k hlt, ← hu_eq_v k, ← hu_eq_v ⟨k.val + 1, by omega⟩]
      rfl
    · have hk_eq : k = ⟨m - 1, hlast_lt⟩ := Fin.ext (by simp; have := k.isLt; omega)
      rw [hk_eq, grenetPerm_wrap hm π, ← hu_eq_v ⟨m - 1, hlast_lt⟩, hu_wrap]
      rfl
  · have hout_v : ∀ k : Fin m, x ≠ grenetVertex π k := fun k heq => hin ⟨k, heq⟩
    have hout_u : ∀ k : Fin m, x ≠ u k.val := fun k heq => hout_v k (heq.trans (hu_eq_v k))
    rw [hfix_out x hout_u, grenetPerm_fix hm π x hout_v]

/-- **Universal Grenet (2011) Theorem**: for all `m ≥ 1` and EVERY commutative ring `S`,
    `det(grenetMat m X) = perm(X)`. -/
theorem grenet_det_eq_perm {S : Type u} [CRing S] (m : Nat) (hm : 1 ≤ m) (X : Matrix m S) :
    det (grenetMat m X) = perm X := by
  unfold det perm
  let isGrenet (σ : Perm (2 ^ m - 1)) : Bool :=
    (List.finRange (2 ^ m - 1)).all (fun u =>
      decide (
        ((σ.toFun u).val = 0 ∧ popcount m u.val = m - 1) ∨
        (u = σ.toFun u ∧ u.val ≠ 0) ∨
        (popcount m u.val < m - 1 ∧ (forwardBit m u.val (σ.toFun u).val).isSome)))
  have hisGrenet_iff : ∀ σ : Perm (2 ^ m - 1),
      isGrenet σ = true ↔ ∀ u, isGrenetEdge m u (σ.toFun u) := by
    intro σ
    unfold isGrenet
    rw [List.all_eq_true]
    constructor
    · intro h u
      have hu := of_decide_eq_true (h u (List.mem_finRange u))
      rcases hu with h1 | h2 | ⟨hpc, hsome⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · cases hfb : forwardBit m u.val (σ.toFun u).val with
        | none => rw [hfb] at hsome; cases hsome
        | some j => exact Or.inr (Or.inr ⟨hpc, j, forwardBit_eq_some_iff.mp hfb⟩)
    · intro h u _
      apply decide_eq_true
      rcases h u with h1 | h2 | ⟨hpc, j, hjf, hjeq⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨hpc, ?_⟩)
        rw [forwardBit_eq_some_iff.mpr ⟨hjf, hjeq⟩]
        rfl
  rw [CRing.sumList_filter_zero (Perm.allPerms (2 ^ m - 1)) isGrenet]
  · symm
    have h1 : CRing.sumList (Perm.allPerms m) (fun π => prodTerm π X) =
        CRing.sumList (Perm.allPerms m)
          (fun π => CRing.mul (Perm.permSign (grenetPerm hm π))
            (prodTerm (grenetPerm hm π) (grenetMat m X))) := by
      apply CRing.sumList_congr
      intro π _
      exact (grenetPerm_weight hm X π).symm
    rw [h1]
    exact CRing.sumList_bijection (Perm.allPerms_nodup m)
      (nodup_filter isGrenet (Perm.allPerms_nodup (2 ^ m - 1))) (grenetPerm hm)
      (fun π1 _ π2 _ h => grenetPerm_inj hm h)
      (fun σ => by
        rw [List.mem_filter]
        constructor
        · intro ⟨_, hg⟩
          rcases grenet_support_characterization hm σ ((hisGrenet_iff σ).mp hg) with ⟨π, rfl⟩
          exact ⟨π, Perm.mem_allPerms π, rfl⟩
        · rintro ⟨π, _, rfl⟩
          refine ⟨Perm.mem_allPerms _, (hisGrenet_iff _).mpr fun u => ?_⟩
          by_cases hin : ∃ k : Fin m, u = grenetVertex π k
          · rcases hin with ⟨k, rfl⟩
            by_cases hlt : k.val < m - 1
            · rw [grenetPerm_step hm π k hlt]
              refine Or.inr (Or.inr ⟨?_, π.toFun k, ?_, ?_⟩)
              · rw [grenetVertex, popcount_prefixMask π k.val (by omega)]; exact hlt
              · change hasBit (prefixMask π k.val) (π.toFun k).val = false
                rw [hasBit_prefixMask π k.val (by omega)]; simp
              · change prefixMask π (k.val + 1) = prefixMask π k.val + 2 ^ (π.toFun k).val
                simp [prefixMask, k.isLt]
            · have hlast_lt : m - 1 < m := by omega
              have hk_eq : k = ⟨m - 1, hlast_lt⟩ := Fin.ext (by simp; have := k.isLt; omega)
              rw [hk_eq, grenetPerm_wrap hm π]
              exact Or.inl ⟨rfl, popcount_prefixMask π (m - 1) (by omega)⟩
          · have hout : ∀ k : Fin m, u ≠ grenetVertex π k := fun k heq => hin ⟨k, heq⟩
            rw [grenetPerm_fix hm π u hout]
            exact Or.inr (Or.inl ⟨rfl, fun hv => hout ⟨0, hm⟩ (Fin.ext hv)⟩))
      (fun σ => CRing.mul (Perm.permSign σ) (prodTerm σ (grenetMat m X)))
  · intro σ _ hfalse
    have hnot : ¬ ∀ u, isGrenetEdge m u (σ.toFun u) := fun hall => by
      have := (hisGrenet_iff σ).mpr hall
      rw [this] at hfalse; cases hfalse
    have hex : ∃ u : Fin (2 ^ m - 1), ¬ isGrenetEdge m u (σ.toFun u) :=
      Classical.byContradiction (fun hno => hnot (fun u =>
        Classical.byContradiction (fun hnu => hno ⟨u, hnu⟩)))
    rcases hex with ⟨u, hu⟩
    have hz : prodTerm σ (grenetMat m X) = CRing.zero :=
      CRing.prodList_eq_zero_of_mem (List.mem_finRange u) (grenetMat_eq_zero_of_not_edge hm X u _ hu)
    rw [hz, CRing.mul_zero]

theorem grenetRep_isDetRep (m : Nat) (hm : 1 ≤ m) (p : Nat) :
    IsDetRep m (2 ^ m - 1) (Fp p) (grenetRep m p) := by
  intro S _ φ X
  rw [evalRepHom_grenetRep]
  exact grenet_det_eq_perm m hm X

theorem dc_perm_le_grenet (m : Nat) (hm : 1 ≤ m) (p : Nat) : DcLe m (2 ^ m - 1) p :=
  ⟨grenetRep m p, grenetRep_isDetRep m hm p⟩

/-- Certified upper bound `dc(perm_3) ≤ 7` over every `Fp p` (Grenet 7×7). -/
theorem dc_perm_3_le_7 (p : Nat) : DcLe 3 7 p :=
  dc_perm_le_grenet 3 (by omega) p

/-- Certified upper bound `dc(perm_4) ≤ 15` over every `Fp p` (Grenet 15×15). -/
theorem dc_perm_4_le_15 (p : Nat) : DcLe 4 15 p :=
  dc_perm_le_grenet 4 (by omega) p

/-- Exact sparse polynomial check confirms Grenet 7×7 represents `perm_3` over `F_5`. -/
theorem grenet3_checkDetRep_5 : checkDetRep 3 7 5 (grenetRep 3 5) = true := rfl

/-- Wrong 7×7 representation (Grenet 7×7 with flipped sign on return edge `(6, 0)`). -/
def wrongPerm3Rep : AffineRep 3 7 (Fp 5) :=
  fun u v =>
    if u.val = 6 ∧ v.val = 0 then
      AffineForm.scaledVar ⟨2, by omega⟩ ⟨0, by omega⟩ (CRing.neg CRing.one)
    else grenetRep 3 5 u v

theorem wrong_det_rep_perm3_rejected : checkDetRep 3 7 5 wrongPerm3Rep = false := rfl

end GalaxyVpVnp
