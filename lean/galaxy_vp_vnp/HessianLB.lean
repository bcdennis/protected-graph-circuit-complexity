/-
  HessianLB.lean — Track 1 of Galaxy Shot 2 (VP vs VNP)
  100% pure Init/Std Lean 4.36.0 (ZERO Mathlib, pure kernel proofs).

  Formalizes the Mignon–Ressayre (2004) / Cai–Chen–Li (2010) Hessian-rank lower bound
  for determinantal complexity `dc(perm_m)` over prime fields `Fp p` using second-order
  dual numbers `Dual2 (Fp p)` and finite pigeonhole:
  - `mignon_ressayre_hessian_lb` : `IsPrime p → 2 ≤ m → m ≤ p → HasDetRep m n p → m * m ≤ 2 * n`
  - `dc_perm_2_ge_2`, `dc_perm_2_eq_2` (`dc(perm_2) = 2` for every prime `p`)
  - `dc_perm_3_ge_5`, `dc_perm_3_bounds` (`5 ≤ dc(perm_3) ≤ 7` for prime `p ≥ 3`)
  - `dc_perm_4_ge_8`, `dc_perm_4_bounds` (`8 ≤ dc(perm_4) ≤ 15` for prime `p ≥ 5`)
-/

import DetPerm

namespace GalaxyVpVnp

/-! ## 1. Second-Order Dual Numbers `Dual2 R` & Bilinear Hessians -/

/-- Second-order dual numbers `R[s, t] / (s^2, t^2)`. -/
structure Dual2 (R : Type u) where
  c0 : R
  cs : R
  ct : R
  cst : R

namespace Dual2

theorem ext {R : Type u} {a b : Dual2 R}
    (h0 : a.c0 = b.c0) (hs : a.cs = b.cs) (ht : a.ct = b.ct) (hst : a.cst = b.cst) : a = b := by
  cases a; cases b; simp only at h0 hs ht hst; subst h0; subst hs; subst ht; subst hst; rfl

variable {R : Type u} [CRing R]

def zero : Dual2 R := ⟨CRing.zero, CRing.zero, CRing.zero, CRing.zero⟩
def one : Dual2 R := ⟨CRing.one, CRing.zero, CRing.zero, CRing.zero⟩

def add (a b : Dual2 R) : Dual2 R :=
  ⟨CRing.add a.c0 b.c0, CRing.add a.cs b.cs, CRing.add a.ct b.ct, CRing.add a.cst b.cst⟩

def neg (a : Dual2 R) : Dual2 R :=
  ⟨CRing.neg a.c0, CRing.neg a.cs, CRing.neg a.ct, CRing.neg a.cst⟩

def mul (a b : Dual2 R) : Dual2 R :=
  ⟨CRing.mul a.c0 b.c0,
   CRing.add (CRing.mul a.c0 b.cs) (CRing.mul a.cs b.c0),
   CRing.add (CRing.mul a.c0 b.ct) (CRing.mul a.ct b.c0),
   CRing.add (CRing.add (CRing.mul a.c0 b.cst) (CRing.mul a.cs b.ct))
             (CRing.add (CRing.mul a.ct b.cs) (CRing.mul a.cst b.c0))⟩

private theorem add4_comm_assoc (a b c d : R) :
    CRing.add (CRing.add a b) (CRing.add c d) = CRing.add (CRing.add a c) (CRing.add b d) := by
  rw [CRing.add_assoc, CRing.add_left_comm b c d, ← CRing.add_assoc]

instance : CRing (Dual2 R) where
  zero := Dual2.zero
  one := Dual2.one
  add := Dual2.add
  neg := Dual2.neg
  mul := Dual2.mul
  add_assoc a b c := by
    apply ext <;> exact CRing.add_assoc _ _ _
  add_comm a b := by
    apply ext <;> exact CRing.add_comm _ _
  zero_add a := by
    apply ext <;> exact CRing.zero_add _
  add_left_neg a := by
    apply ext <;> exact CRing.add_left_neg _
  mul_assoc a b c := by
    apply ext
    · exact CRing.mul_assoc a.c0 b.c0 c.c0
    · simp only [mul, CRing.left_distrib, CRing.right_distrib, CRing.mul_assoc, CRing.add_assoc]
    · simp only [mul, CRing.left_distrib, CRing.right_distrib, CRing.mul_assoc, CRing.add_assoc]
    · simp only [mul, CRing.left_distrib, CRing.right_distrib, CRing.mul_assoc]
      -- Both sides are the sum of the same 8 triple products:
      -- t1 = a0 b0 cst, t2 = a0 bs ct, t3 = a0 bt cs, t4 = a0 bst c0,
      -- t5 = as b0 ct,  t6 = as bt c0, t7 = at b0 cs,  t8 = at bs c0, t9 = ast b0 c0 (actually 8 terms!)
      -- LHS: ((a0(b0 cst) + (a0(bs ct) + (a0(bt cs) + a0(bst c0))))...) Wait, normalize all to right-associated:
      simp only [CRing.add_assoc]
      -- LHS: t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8
      -- Wait: LHS order is:
      -- a0 b0 cst + a0 bs ct + as b0 ct + a0 bt cs + at b0 cs + a0 bst c0 + as bt c0 + at bs c0 + ast b0 c0?
      -- No: ((a0 b0) cst + ((a0 bs + as b0) ct)) + (((a0 bt + at b0) cs) + (((a0 bst + as bt) + (at bs + ast b0)) c0))
      -- = a0 b0 cst + (a0 bs ct + (as b0 ct + (a0 bt cs + (at b0 cs + (a0 bst c0 + (as bt c0 + (at bs c0 + ast b0 c0)))))))
      -- RHS: (a0 ((b0 cst + bs ct) + (bt cs + bst c0)) + as (b0 ct + bt c0)) + (at (b0 cs + bs c0) + ast (b0 c0))
      -- = a0 b0 cst + (a0 bs ct + (a0 bt cs + (a0 bst c0 + (as b0 ct + (as bt c0 + (at b0 cs + (at bs c0 + ast b0 c0)))))))
      -- Just bubble `as b0 ct` and `at b0 cs` into place!
      congr 1; congr 1
      rw [CRing.add_left_comm (CRing.mul a.cs (CRing.mul b.c0 c.ct)) (CRing.mul a.c0 (CRing.mul b.ct c.cs))]
      congr 1
      rw [CRing.add_left_comm (CRing.mul a.cs (CRing.mul b.c0 c.ct)) (CRing.mul a.ct (CRing.mul b.c0 c.cs))]
      rw [CRing.add_left_comm (CRing.mul a.cs (CRing.mul b.c0 c.ct)) (CRing.mul a.c0 (CRing.mul b.cst c.c0))]
      rw [CRing.add_left_comm (CRing.mul a.ct (CRing.mul b.c0 c.cs)) (CRing.mul a.c0 (CRing.mul b.cst c.c0))]
      congr 1
      rw [CRing.add_left_comm (CRing.mul a.ct (CRing.mul b.c0 c.cs)) (CRing.mul a.cs (CRing.mul b.c0 c.ct))]
      congr 1
      rw [CRing.add_left_comm (CRing.mul a.ct (CRing.mul b.c0 c.cs)) (CRing.mul a.cs (CRing.mul b.ct c.c0))]
  mul_comm a b := by
    apply ext
    · exact CRing.mul_comm a.c0 b.c0
    · simp only [mul, CRing.mul_comm, CRing.add_comm]
    · simp only [mul, CRing.mul_comm, CRing.add_comm]
    · simp only [mul]
      rw [CRing.mul_comm a.c0 b.cst, CRing.mul_comm a.cs b.ct,
          CRing.mul_comm a.ct b.cs, CRing.mul_comm a.cst b.c0,
          CRing.add_comm (CRing.mul b.cst a.c0) (CRing.mul b.ct a.cs),
          CRing.add_comm (CRing.mul b.cs a.ct) (CRing.mul b.c0 a.cst),
          CRing.add_comm (CRing.add (CRing.mul b.ct a.cs) (CRing.mul b.cst a.c0))]
  one_mul a := by
    apply ext <;>
      simp [one, mul, CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  left_distrib a b c := by
    apply ext
    · exact CRing.left_distrib a.c0 b.c0 c.c0
    · simp only [add, mul, CRing.left_distrib, add4_comm_assoc]
    · simp only [add, mul, CRing.left_distrib, add4_comm_assoc]
    · simp only [add, mul, CRing.left_distrib]
      rw [add4_comm_assoc (CRing.mul a.c0 b.cst) (CRing.mul a.c0 c.cst) (CRing.mul a.cs b.ct) (CRing.mul a.cs c.ct),
          add4_comm_assoc (CRing.mul a.ct b.cs) (CRing.mul a.ct c.cs) (CRing.mul a.cst b.c0) (CRing.mul a.cst c.c0),
          add4_comm_assoc]

def ofBase (R : Type u) [CRing R] : RingHom R (Dual2 R) where
  toFun := fun c => ⟨c, CRing.zero, CRing.zero, CRing.zero⟩
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by
    apply ext <;> simp [CRing.add, Dual2.add, CRing.zero_add]
  map_mul := fun a b => by
    apply ext <;> simp [CRing.mul, Dual2.mul, CRing.mul_zero, CRing.zero_mul, CRing.zero_add]

def projC0 (R : Type u) [CRing R] : RingHom (Dual2 R) R where
  toFun := fun x => x.c0
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

theorem mul_ofBase_left {R : Type u} [CRing R] (c : R) (x : Dual2 R) :
    CRing.mul ((ofBase R).toFun c) x =
      ⟨CRing.mul c x.c0, CRing.mul c x.cs, CRing.mul c x.ct, CRing.mul c x.cst⟩ := by
  apply ext <;> simp [ofBase, CRing.mul, Dual2.mul, CRing.zero_mul, CRing.add_zero]

theorem sumList_c0 {R : Type u} [CRing R] {α : Type v} (l : List α) (f : α → Dual2 R) :
    (CRing.sumList l f).c0 = CRing.sumList l (fun x => (f x).c0) :=
  (projC0 R).map_sumList l f

theorem sumList_cs {R : Type u} [CRing R] {α : Type v} (l : List α) (f : α → Dual2 R) :
    (CRing.sumList l f).cs = CRing.sumList l (fun x => (f x).cs) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change CRing.add (f x).cs (CRing.sumList xs f).cs = _
    rw [ih]; rfl

theorem sumList_ct {R : Type u} [CRing R] {α : Type v} (l : List α) (f : α → Dual2 R) :
    (CRing.sumList l f).ct = CRing.sumList l (fun x => (f x).ct) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change CRing.add (f x).ct (CRing.sumList xs f).ct = _
    rw [ih]; rfl

theorem sumList_cst {R : Type u} [CRing R] {α : Type v} (l : List α) (f : α → Dual2 R) :
    (CRing.sumList l f).cst = CRing.sumList l (fun x => (f x).cst) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change CRing.add (f x).cst (CRing.sumList xs f).cst = _
    rw [ih]; rfl

theorem prodList_c0 {R : Type u} [CRing R] {α : Type v} (l : List α) (f : α → Dual2 R) :
    (CRing.prodList l f).c0 = CRing.prodList l (fun x => (f x).c0) :=
  (projC0 R).map_prodList l f

/-- Derivative of a product in the `s`-direction. -/
theorem prodList_cs {R : Type u} [CRing R] {α : Type v} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (f : α → Dual2 R) :
    (CRing.prodList l f).cs =
    CRing.sumList l (fun x =>
      CRing.mul (f x).cs (CRing.prodList (l.filter (fun y => decide (y ≠ x))) (fun y => (f y).c0))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).cs)
                     (CRing.mul (f x).cs (CRing.prodList xs f).c0) = _
    rw [ih hxs, prodList_c0, ← CRing.sumList_mul_left, CRing.add_comm]
    simp only [CRing.sumList_cons]
    congr 1
    · have hfilt : ((x :: xs).filter (fun y => decide (y ≠ x))) = xs := by
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (fun hyx => hxnot (hyx ▸ hy))
      rw [hfilt]
    · apply CRing.sumList_congr
      intro y hy
      have hxy : x ≠ y := fun h => hxnot (h ▸ hy)
      rw [List.filter_cons, decide_eq_true hxy]
      simp only [↓reduceIte, CRing.prodList_cons]
      rw [CRing.mul_left_comm]

/-- Zero-order vanishing hierarchy in `Dual2 R` by count of factors with `.c0 = 0`. -/
theorem prodList_zeroC0_hierarchy {R : Type u} [CRing R] {α : Type v}
    (l : List α) (f : α → Dual2 R) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = true → (f x).c0 = CRing.zero) :
    (1 ≤ (l.filter p).length → (CRing.prodList l f).c0 = CRing.zero) ∧
    (2 ≤ (l.filter p).length →
      (CRing.prodList l f).c0 = CRing.zero ∧
      (CRing.prodList l f).cs = CRing.zero ∧
      (CRing.prodList l f).ct = CRing.zero) ∧
    (3 ≤ (l.filter p).length → CRing.prodList l f = CRing.zero) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨ih1, ih2, ih3⟩ := ih (fun y hy hpy => hp y (by simp [hy]) hpy)
    rw [List.filter_cons]
    cases hpx : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
      · change CRing.mul (f x).c0 (CRing.prodList xs f).c0 = CRing.zero
        rw [ih1 h1, CRing.mul_zero]
      · have ⟨h0, hs, ht⟩ := ih2 h2
        refine ⟨?_, ?_, ?_⟩
        · change CRing.mul (f x).c0 (CRing.prodList xs f).c0 = CRing.zero
          rw [h0, CRing.mul_zero]
        · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).cs)
                           (CRing.mul (f x).cs (CRing.prodList xs f).c0) = CRing.zero
          rw [hs, h0, CRing.mul_zero, CRing.mul_zero, CRing.zero_add]
        · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).ct)
                           (CRing.mul (f x).ct (CRing.prodList xs f).c0) = CRing.zero
          rw [ht, h0, CRing.mul_zero, CRing.mul_zero, CRing.zero_add]
      · simp only [CRing.prodList_cons, ih3 h3, CRing.mul_zero]
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hx0 : (f x).c0 = CRing.zero := hp x (by simp) hpx
      refine ⟨fun _ => ?_, fun h2 => ?_, fun h3 => ?_⟩
      · change CRing.mul (f x).c0 (CRing.prodList xs f).c0 = CRing.zero
        rw [hx0, CRing.zero_mul]
      · have hxs0 : (CRing.prodList xs f).c0 = CRing.zero := ih1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · change CRing.mul (f x).c0 (CRing.prodList xs f).c0 = CRing.zero
          rw [hx0, CRing.zero_mul]
        · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).cs)
                           (CRing.mul (f x).cs (CRing.prodList xs f).c0) = CRing.zero
          rw [hx0, hxs0, CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
        · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).ct)
                           (CRing.mul (f x).ct (CRing.prodList xs f).c0) = CRing.zero
          rw [hx0, hxs0, CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
      · have ⟨h0, hs, ht⟩ := ih2 (by omega)
        apply ext
        · change CRing.mul (f x).c0 (CRing.prodList xs f).c0 = CRing.zero
          rw [hx0, CRing.zero_mul]
        · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).cs)
                           (CRing.mul (f x).cs (CRing.prodList xs f).c0) = CRing.zero
          rw [hx0, h0, CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
        · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).ct)
                           (CRing.mul (f x).ct (CRing.prodList xs f).c0) = CRing.zero
          rw [hx0, h0, CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
        · change CRing.add (CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).cst)
                                      (CRing.mul (f x).cs (CRing.prodList xs f).ct))
                           (CRing.add (CRing.mul (f x).ct (CRing.prodList xs f).cs)
                                      (CRing.mul (f x).cst (CRing.prodList xs f).c0)) = CRing.zero
          rw [hx0, ht, hs, h0, CRing.zero_mul, CRing.mul_zero, CRing.mul_zero, CRing.mul_zero,
              CRing.zero_add, CRing.zero_add]

/-- If every factor in `l` has `.ct = 0` and `.cst = 0`, so does `prodList l f`. -/
theorem prodList_no_t {R : Type u} [CRing R] {α : Type v} (l : List α) (f : α → Dual2 R)
    (h : ∀ x ∈ l, (f x).ct = CRing.zero ∧ (f x).cst = CRing.zero) :
    (CRing.prodList l f).ct = CRing.zero ∧ (CRing.prodList l f).cst = CRing.zero := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have ⟨hxt, hxst⟩ := h x (by simp)
    have ⟨ih_t, ih_st⟩ := ih (fun y hy => h y (by simp [hy]))
    constructor
    · change CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).ct)
                       (CRing.mul (f x).ct (CRing.prodList xs f).c0) = CRing.zero
      rw [ih_t, hxt, CRing.mul_zero, CRing.zero_mul, CRing.zero_add]
    · change CRing.add (CRing.add (CRing.mul (f x).c0 (CRing.prodList xs f).cst)
                                  (CRing.mul (f x).cs (CRing.prodList xs f).ct))
                       (CRing.add (CRing.mul (f x).ct (CRing.prodList xs f).cs)
                                  (CRing.mul (f x).cst (CRing.prodList xs f).c0)) = CRing.zero
      rw [ih_st, ih_t, hxt, hxst, CRing.mul_zero, CRing.mul_zero, CRing.zero_mul, CRing.zero_mul,
          CRing.zero_add, CRing.zero_add]

end Dual2

def matSub {n : Nat} {R : Type u} [CRing R] (A B : Matrix n R) : Matrix n R :=
  fun i j => CRing.sub (A i j) (B i j)

def dual2Mat {n : Nat} {R : Type u} [CRing R] (A U V : Matrix n R) : Matrix n (Dual2 R) :=
  fun i j => ⟨A i j, U i j, V i j, CRing.zero⟩

/-- Exact bilinear Hessian of `det` at `A` in directions `U, V`. -/
def hessianDet {n : Nat} {R : Type u} [CRing R] (A U V : Matrix n R) : R :=
  (det (dual2Mat A U V)).cst

/-- Exact bilinear Hessian of `perm` at `P` in directions `U, V`. -/
def hessianPerm {n : Nat} {R : Type u} [CRing R] (P U V : Matrix n R) : R :=
  (perm (dual2Mat P U V)).cst

theorem evalFormHom_dual2 {m : Nat} {R : Type u} [CRing R]
    (f : AffineForm m R) (P U V : Matrix m R) :
    evalFormHom (Dual2.ofBase R) f (dual2Mat P U V) =
      ⟨evalFormHom (RingHom.id R) f P, evalLinForm f U, evalLinForm f V, CRing.zero⟩ := by
  apply Dual2.ext
  · unfold evalFormHom
    change CRing.add f.const
        (Dual2.c0 (CRing.sumList (List.finRange m) fun i =>
          CRing.sumList (List.finRange m) fun j =>
            CRing.mul ((Dual2.ofBase R).toFun (f.coeff i j)) (dual2Mat P U V i j))) = _
    rw [Dual2.sumList_c0]
    congr 1
    apply CRing.sumList_congr
    intro i _
    rw [Dual2.sumList_c0]
    apply CRing.sumList_congr
    intro j _
    rw [Dual2.mul_ofBase_left]
    rfl
  · unfold evalFormHom evalLinForm
    change CRing.add CRing.zero
        (Dual2.cs (CRing.sumList (List.finRange m) fun i =>
          CRing.sumList (List.finRange m) fun j =>
            CRing.mul ((Dual2.ofBase R).toFun (f.coeff i j)) (dual2Mat P U V i j))) = _
    rw [CRing.zero_add, Dual2.sumList_cs]
    apply CRing.sumList_congr
    intro i _
    rw [Dual2.sumList_cs]
    apply CRing.sumList_congr
    intro j _
    rw [Dual2.mul_ofBase_left]
    rfl
  · unfold evalFormHom evalLinForm
    change CRing.add CRing.zero
        (Dual2.ct (CRing.sumList (List.finRange m) fun i =>
          CRing.sumList (List.finRange m) fun j =>
            CRing.mul ((Dual2.ofBase R).toFun (f.coeff i j)) (dual2Mat P U V i j))) = _
    rw [CRing.zero_add, Dual2.sumList_ct]
    apply CRing.sumList_congr
    intro i _
    rw [Dual2.sumList_ct]
    apply CRing.sumList_congr
    intro j _
    rw [Dual2.mul_ofBase_left]
    rfl
  · unfold evalFormHom
    change CRing.add CRing.zero
        (Dual2.cst (CRing.sumList (List.finRange m) fun i =>
          CRing.sumList (List.finRange m) fun j =>
            CRing.mul ((Dual2.ofBase R).toFun (f.coeff i j)) (dual2Mat P U V i j))) = CRing.zero
    rw [CRing.zero_add, Dual2.sumList_cst]
    rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
    · exact CRing.sumList_zero _
    · intro i _
      rw [Dual2.sumList_cst]
      rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
      · exact CRing.sumList_zero _
      · intro j _
        rw [Dual2.mul_ofBase_left]
        exact CRing.mul_zero _

theorem evalRepHom_dual2 {m n : Nat} {R : Type u} [CRing R]
    (L : AffineRep m n R) (P U V : Matrix m R) :
    evalRepHom (Dual2.ofBase R) L (dual2Mat P U V) =
      dual2Mat (evalRep L P) (evalLin L U) (evalLin L V) := by
  funext r c
  exact evalFormHom_dual2 (L r c) P U V

theorem evalLin_sub {m n : Nat} {R : Type u} [CRing R]
    (L : AffineRep m n R) (U1 U2 : Matrix m R) :
    evalLin L (matSub U1 U2) = matSub (evalLin L U1) (evalLin L U2) := by
  funext r c
  unfold evalLin evalLinForm matSub
  rw [← CRing.sumList_sub]
  apply CRing.sumList_congr
  intro i _
  rw [← CRing.sumList_sub]
  apply CRing.sumList_congr
  intro j _
  exact CRing.mul_sub _ _ _

/-- Key Hessian pull-back identity from any formal determinantal representation `L`. -/
theorem isDetRep_hessian {m n p : Nat} {L : AffineRep m n (Fp p)}
    (hL : IsDetRep m n (Fp p) L) (P : Matrix m (Fp p)) :
    det (evalRep L P) = perm P ∧
    ∀ U V : Matrix m (Fp p), hessianDet (evalRep L P) (evalLin L U) (evalLin L V) = hessianPerm P U V := by
  refine ⟨hL (Fp p) (RingHom.id (Fp p)) P, fun U V => ?_⟩
  have h := hL (Dual2 (Fp p)) (Dual2.ofBase (Fp p)) (dual2Mat P U V)
  rw [evalRepHom_dual2] at h
  exact congrArg Dual2.cst h

/-! ## 2. Elementary Two-Sided Operations & Gaussian Diagonalization over `Fp p` -/

inductive ElemOp (n : Nat) (R : Type) where
  | swapRows (i j : Fin n) (hij : i ≠ j)
  | addRowMul (dst src : Fin n) (hne : dst ≠ src) (c : R)
  | swapCols (i j : Fin n) (hij : i ≠ j)
  | addColMul (dst src : Fin n) (hne : dst ≠ src) (c : R)

def applyOpHom {n : Nat} {R : Type} {S : Type u} [CRing R] [CRing S]
    (φ : RingHom R S) : ElemOp n R → Matrix n S → Matrix n S
  | .swapRows i j _, M => swapRows i j M
  | .addRowMul dst src _ c, M => addRowMul dst src (φ.toFun c) M
  | .swapCols i j _, M => swapCols i j M
  | .addColMul dst src _ c, M => addColMul dst src (φ.toFun c) M

def applyOpsHom {n : Nat} {R : Type} {S : Type u} [CRing R] [CRing S]
    (φ : RingHom R S) (ops : List (ElemOp n R)) (M : Matrix n S) : Matrix n S :=
  ops.foldl (fun acc op => applyOpHom φ op acc) M

def applyOp {n : Nat} {R : Type} [CRing R] (op : ElemOp n R) (M : Matrix n R) : Matrix n R :=
  applyOpHom (RingHom.id R) op M

def applyOps {n : Nat} {R : Type} [CRing R] (ops : List (ElemOp n R)) (M : Matrix n R) : Matrix n R :=
  applyOpsHom (RingHom.id R) ops M

def opFlipsSign {n : Nat} {R : Type} : ElemOp n R → Bool
  | .swapRows _ _ _ => true
  | .addRowMul _ _ _ _ => false
  | .swapCols _ _ _ => true
  | .addColMul _ _ _ _ => false

def opsParity {n : Nat} {R : Type} (ops : List (ElemOp n R)) : Bool :=
  ops.foldl (fun b op => xor b (opFlipsSign op)) false

theorem applyOpsHom_append {n : Nat} {R : Type} {S : Type u} [CRing R] [CRing S]
    (φ : RingHom R S) (ops1 ops2 : List (ElemOp n R)) (M : Matrix n S) :
    applyOpsHom φ (ops1 ++ ops2) M = applyOpsHom φ ops2 (applyOpsHom φ ops1 M) := by
  simp [applyOpsHom, List.foldl_append]

theorem applyOps_append {n : Nat} {R : Type} [CRing R]
    (ops1 ops2 : List (ElemOp n R)) (M : Matrix n R) :
    applyOps (ops1 ++ ops2) M = applyOps ops2 (applyOps ops1 M) :=
  applyOpsHom_append (RingHom.id R) ops1 ops2 M

theorem det_applyOpHom {n : Nat} {R : Type} {S : Type u} [CRing R] [CRing S]
    (φ : RingHom R S) (op : ElemOp n R) (M : Matrix n S) :
    det (applyOpHom φ op M) = if opFlipsSign op then CRing.neg (det M) else det M := by
  cases op with
  | swapRows i j hij => exact det_swapRows i j hij M
  | addRowMul dst src hne c => exact det_addRowMul dst src hne (φ.toFun c) M
  | swapCols i j hij => exact det_swapCols i j hij M
  | addColMul dst src hne c => exact det_addColMul dst src hne (φ.toFun c) M

theorem opsParity_cons {n : Nat} {R : Type} (op : ElemOp n R) (rest : List (ElemOp n R)) :
    opsParity (op :: rest) = xor (opFlipsSign op) (opsParity rest) := by
  have hfold_xor : ∀ (l : List (ElemOp n R)) (x y : Bool),
      l.foldl (fun acc o => xor acc (opFlipsSign o)) (xor x y) =
      xor x (l.foldl (fun acc o => xor acc (opFlipsSign o)) y) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons o os ihl =>
      intro x y
      simp only [List.foldl_cons]
      have : xor (xor x y) (opFlipsSign o) = xor x (xor y (opFlipsSign o)) := by
        cases x <;> cases y <;> cases opFlipsSign o <;> rfl
      rw [this, ihl]
  unfold opsParity
  simp only [List.foldl_cons]
  have hf : xor false (opFlipsSign op) = xor (opFlipsSign op) false := by
    cases opFlipsSign op <;> rfl
  rw [hf, hfold_xor rest (opFlipsSign op) false]

theorem det_applyOpsHom {n : Nat} {R : Type} {S : Type u} [CRing R] [CRing S]
    (φ : RingHom R S) (ops : List (ElemOp n R)) (M : Matrix n S) :
    det (applyOpsHom φ ops M) = if opsParity ops then CRing.neg (det M) else det M := by
  induction ops generalizing M with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyOpsHom, List.foldl_cons]
    change det (applyOpsHom φ rest (applyOpHom φ op M)) = _
    rw [ih (applyOpHom φ op M), det_applyOpHom, opsParity_cons]
    cases opFlipsSign op <;> cases opsParity rest <;> simp [CRing.neg_neg]

theorem applyOpHom_dual2 {n : Nat} {R : Type} [CRing R]
    (op : ElemOp n R) (A U V : Matrix n R) :
    applyOpHom (Dual2.ofBase R) op (dual2Mat A U V) =
      dual2Mat (applyOp op A) (applyOp op U) (applyOp op V) := by
  cases op with
  | swapRows i j hij => rfl
  | swapCols i j hij => rfl
  | addRowMul dst src hne c =>
    funext r k
    unfold applyOpHom applyOp addRowMul dual2Mat
    by_cases hr : r = dst
    · subst hr
      simp only [applyOpHom, RingHom.id, addRowMul, ↓reduceIte]
      rw [Dual2.mul_ofBase_left]
      apply Dual2.ext <;> simp [CRing.add, Dual2.add, CRing.mul_zero, CRing.zero_add]
    · simp [applyOpHom, addRowMul, hr]
  | addColMul dst src hne c =>
    funext r k
    unfold applyOpHom applyOp addColMul dual2Mat
    by_cases hk : k = dst
    · subst hk
      simp only [applyOpHom, RingHom.id, addColMul, ↓reduceIte]
      rw [Dual2.mul_ofBase_left]
      apply Dual2.ext <;> simp [CRing.add, Dual2.add, CRing.mul_zero, CRing.zero_add]
    · simp [applyOpHom, addColMul, hk]

theorem applyOpsHom_dual2 {n : Nat} {R : Type} [CRing R]
    (ops : List (ElemOp n R)) (A U V : Matrix n R) :
    applyOpsHom (Dual2.ofBase R) ops (dual2Mat A U V) =
      dual2Mat (applyOps ops A) (applyOps ops U) (applyOps ops V) := by
  induction ops generalizing A U V with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyOpsHom, applyOps, List.foldl_cons]
    rw [applyOpHom_dual2]
    exact ih _ _ _

theorem applyOp_sub {n : Nat} {R : Type} [CRing R]
    (op : ElemOp n R) (U1 U2 : Matrix n R) :
    applyOp op (matSub U1 U2) = matSub (applyOp op U1) (applyOp op U2) := by
  cases op with
  | swapRows i j hij => rfl
  | swapCols i j hij => rfl
  | addRowMul dst src hne c =>
    funext r k
    unfold applyOp applyOpHom RingHom.id addRowMul matSub
    by_cases hr : r = dst
    · subst hr
      simp only [↓reduceIte, CRing.mul_sub]
      unfold CRing.sub
      rw [CRing.neg_add, CRing.add_assoc, CRing.add_left_comm (CRing.neg (U2 r k)),
          ← CRing.add_assoc]
    · simp [hr]
  | addColMul dst src hne c =>
    funext r k
    unfold applyOp applyOpHom RingHom.id addColMul matSub
    by_cases hk : k = dst
    · subst hk
      simp only [↓reduceIte, CRing.mul_sub]
      unfold CRing.sub
      rw [CRing.neg_add, CRing.add_assoc, CRing.add_left_comm (CRing.neg (U2 r k)),
          ← CRing.add_assoc]
    · simp [hk]

theorem applyOps_sub {n : Nat} {R : Type} [CRing R]
    (ops : List (ElemOp n R)) (U1 U2 : Matrix n R) :
    applyOps ops (matSub U1 U2) = matSub (applyOps ops U1) (applyOps ops U2) := by
  induction ops generalizing U1 U2 with
  | nil => rfl
  | cons op rest ih =>
    change applyOps rest (applyOp op (matSub U1 U2)) =
      matSub (applyOps rest (applyOp op U1)) (applyOps rest (applyOp op U2))
    rw [applyOp_sub]
    exact ih _ _

theorem det_applyOps {n : Nat} {R : Type} [CRing R]
    (ops : List (ElemOp n R)) (A : Matrix n R) :
    det (applyOps ops A) = if opsParity ops then CRing.neg (det A) else det A :=
  det_applyOpsHom (RingHom.id R) ops A

theorem hessianDet_applyOps {n : Nat} {R : Type} [CRing R]
    (ops : List (ElemOp n R)) (A U V : Matrix n R) :
    hessianDet (applyOps ops A) (applyOps ops U) (applyOps ops V) =
      if opsParity ops then CRing.neg (hessianDet A U V) else hessianDet A U V := by
  unfold hessianDet
  rw [← applyOpsHom_dual2, det_applyOpsHom]
  cases opsParity ops <;> rfl

/-- Helper: eliminate column `k` below row `k` using pivot `B k k ≠ 0`. -/
private theorem gaussian_elim_col {n p : Nat} (hp : IsPrime p) (k : Fin n)
    (B : Matrix n (Fp p)) (hpiv : B k k ≠ CRing.zero)
    (hcol_zero : ∀ j : Fin n, j.val < k.val → B k j = CRing.zero)
    (rows : List (Fin n)) (hrows : ∀ r ∈ rows, k.val < r.val) :
    ∃ ops : List (ElemOp n (Fp p)),
      let B' := applyOps ops B
      (∀ i j : Fin n, i ∉ rows → B' i j = B i j) ∧
      (∀ i j : Fin n, j.val < k.val → B' i j = B i j) ∧
      (∀ r ∈ rows, B' r k = CRing.zero) := by
  induction rows generalizing B with
  | nil =>
    exact ⟨[], fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h => by cases h⟩
  | cons r rs ih =>
    have hrk : k.val < r.val := hrows r (by simp)
    have hne : r ≠ k := fun h => by have := congrArg Fin.val h; omega
    let c : Fp p := CRing.neg (CRing.mul (B r k) (Fp.inv (B k k)))
    let op : ElemOp n (Fp p) := ElemOp.addRowMul r k hne c
    let B1 : Matrix n (Fp p) := applyOp op B
    have hB1_rk : B1 r k = CRing.zero := by
      simp only [B1, op, applyOp, applyOpHom, RingHom.id, addRowMul, ↓reduceIte, c]
      rw [CRing.neg_mul, CRing.mul_assoc, Fp.inv_mul hp hpiv, CRing.mul_one, CRing.add_right_neg]
    have hB1_other : ∀ i j : Fin n, i ≠ r → B1 i j = B i j := by
      intro i j hi
      simp [B1, op, applyOp, applyOpHom, RingHom.id, addRowMul, hi]
    have hB1_lt : ∀ i j : Fin n, j.val < k.val → B1 i j = B i j := by
      intro i j hj
      by_cases hir : i = r
      · subst hir
        simp [B1, op, applyOp, applyOpHom, RingHom.id, addRowMul, hcol_zero j hj,
              CRing.mul_zero, CRing.add_zero]
      · exact hB1_other i j hir
    have hpiv1 : B1 k k ≠ CRing.zero := by rw [hB1_other k k hne.symm]; exact hpiv
    have hcol1 : ∀ j : Fin n, j.val < k.val → B1 k j = CRing.zero := by
      intro j hj; rw [hB1_other k j hne.symm]; exact hcol_zero j hj
    rcases ih B1 hpiv1 hcol1 (fun x hx => hrows x (by simp [hx])) with ⟨ops', h1, h2, h3⟩
    refine ⟨op :: ops', ?_, ?_, ?_⟩
    · intro i j hnot
      have hir : i ≠ r := fun h => hnot (by simp [h])
      have hirs : i ∉ rs := fun h => hnot (by simp [h])
      change applyOps ops' B1 i j = B i j
      rw [h1 i j hirs, hB1_other i j hir]
    · intro i j hj
      change applyOps ops' B1 i j = B i j
      rw [h2 i j hj, hB1_lt i j hj]
    · intro x hx
      change applyOps ops' B1 x k = CRing.zero
      cases List.mem_cons.mp hx with
      | inl hxr =>
        subst hxr
        by_cases hxin : x ∈ rs
        · exact h3 x hxin
        · rw [h1 x k hxin, hB1_rk]
      | inr hxrs => exact h3 x hxrs

/-- Helper: eliminate row `k` to the right of column `k` when column `k` is zero off-diagonal. -/
private theorem gaussian_elim_row {n p : Nat} (hp : IsPrime p) (k : Fin n)
    (B : Matrix n (Fp p)) (hpiv : B k k ≠ CRing.zero)
    (hcol_zero : ∀ i : Fin n, i ≠ k → B i k = CRing.zero)
    (cols : List (Fin n)) (hcols : ∀ c ∈ cols, k.val < c.val) :
    ∃ ops : List (ElemOp n (Fp p)),
      let B' := applyOps ops B
      (∀ i j : Fin n, i ≠ k → B' i j = B i j) ∧
      (∀ j : Fin n, j ∉ cols → B' k j = B k j) ∧
      (∀ c ∈ cols, B' k c = CRing.zero) := by
  induction cols generalizing B with
  | nil =>
    exact ⟨[], fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons col cs ih =>
    have hck : k.val < col.val := hcols col (by simp)
    have hne : col ≠ k := fun h => by have := congrArg Fin.val h; omega
    let sc : Fp p := CRing.neg (CRing.mul (B k col) (Fp.inv (B k k)))
    let op : ElemOp n (Fp p) := ElemOp.addColMul col k hne sc
    let B1 : Matrix n (Fp p) := applyOp op B
    have hB1_kc : B1 k col = CRing.zero := by
      simp only [B1, op, applyOp, applyOpHom, RingHom.id, addColMul, ↓reduceIte, sc]
      rw [CRing.neg_mul, CRing.mul_assoc, Fp.inv_mul hp hpiv, CRing.mul_one, CRing.add_right_neg]
    have hB1_row : ∀ i j : Fin n, i ≠ k → B1 i j = B i j := by
      intro i j hik
      by_cases hjc : j = col
      · subst hjc
        simp [B1, op, applyOp, applyOpHom, RingHom.id, addColMul, hcol_zero i hik,
              CRing.mul_zero, CRing.add_zero]
      · simp [B1, op, applyOp, applyOpHom, RingHom.id, addColMul, hjc]
    have hB1_other_col : ∀ j : Fin n, j ≠ col → B1 k j = B k j := by
      intro j hj
      simp [B1, op, applyOp, applyOpHom, RingHom.id, addColMul, hj]
    have hpiv1 : B1 k k ≠ CRing.zero := by rw [hB1_other_col k hne.symm]; exact hpiv
    have hcol1 : ∀ i : Fin n, i ≠ k → B1 i k = CRing.zero := by
      intro i hi; rw [hB1_row i k hi]; exact hcol_zero i hi
    rcases ih B1 hpiv1 hcol1 (fun x hx => hcols x (by simp [hx])) with ⟨ops', h1, h2, h3⟩
    refine ⟨op :: ops', ?_, ?_, ?_⟩
    · intro i j hik
      change applyOps ops' B1 i j = B i j
      rw [h1 i j hik, hB1_row i j hik]
    · intro j hnot
      have hjc : j ≠ col := fun h => hnot (by simp [h])
      have hjcs : j ∉ cs := fun h => hnot (by simp [h])
      change applyOps ops' B1 k j = B k j
      rw [h2 j hjcs, hB1_other_col j hjc]
    · intro x hx
      change applyOps ops' B1 k x = CRing.zero
      cases List.mem_cons.mp hx with
      | inl hxc =>
        subst hxc
        by_cases hxin : x ∈ cs
        · exact h3 x hxin
        · rw [h2 x hxin, hB1_kc]
      | inr hxcs => exact h3 x hxcs

/-- Elementary Gaussian diagonalization over `Fp p` (`IsPrime p`): every matrix can be
    reduced to a diagonal matrix via two-sided elementary row/column operations. -/
theorem gaussian_diagonalize {n p : Nat} (hp : IsPrime p) (A : Matrix n (Fp p)) :
    ∃ ops : List (ElemOp n (Fp p)),
      ∀ i j : Fin n, i ≠ j → applyOps ops A i j = CRing.zero := by
  have hstep : ∀ k ≤ n, ∃ ops : List (ElemOp n (Fp p)),
      ∀ i j : Fin n, (i.val < k ∨ j.val < k) → i ≠ j → applyOps ops A i j = CRing.zero := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[], fun i j h _ => by cases h <;> omega⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨ops0, hinv0⟩
      let B0 := applyOps ops0 A
      have hkn : k < n := by omega
      let kf : Fin n := ⟨k, hkn⟩
      by_cases hall : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → B0 i j = CRing.zero
      · refine ⟨ops0, fun i j hlt hne => ?_⟩
        by_cases hprev : i.val < k ∨ j.val < k
        · exact hinv0 i j hprev hne
        · exact hall i j (by omega) (by omega)
      · have hex : ∃ i0 j0 : Fin n, k ≤ i0.val ∧ k ≤ j0.val ∧ B0 i0 j0 ≠ CRing.zero :=
          Classical.byContradiction (fun hno => hall (fun i j hi hj =>
            Classical.byContradiction (fun hnz => hno ⟨i, j, hi, hj, hnz⟩)))
        rcases hex with ⟨i0, j0, hi0, hj0, hnz⟩
        -- Step 1: swap row k with row i0 if needed
        let opsR : List (ElemOp n (Fp p)) :=
          if h : kf = i0 then [] else [ElemOp.swapRows kf i0 h]
        let B1 := applyOps opsR B0
        have hB1_inv : ∀ i j : Fin n, (i.val < k ∨ j.val < k) → i ≠ j → B1 i j = CRing.zero := by
          intro i j hlt hne
          unfold B1 opsR
          by_cases h : kf = i0
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_nil]
            exact hinv0 i j hlt hne
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_cons, List.foldl_nil,
                       applyOpHom, swapRows]
            have hsw_lt : (swapFin kf i0 i).val < k ∨ j.val < k := by
              cases hlt with
              | inl hi =>
                have h1 : i ≠ kf := fun he => by rw [he] at hi; simp [kf] at hi
                have h2 : i ≠ i0 := fun he => by rw [he] at hi; omega
                rw [swapFin_other h1 h2]; exact Or.inl hi
              | inr hj => exact Or.inr hj
            have hsw_ne : swapFin kf i0 i ≠ j := by
              intro heq
              cases hlt with
              | inl hi =>
                have h1 : i ≠ kf := fun he => by rw [he] at hi; simp [kf] at hi
                have h2 : i ≠ i0 := fun he => by rw [he] at hi; omega
                rw [swapFin_other h1 h2] at heq; exact hne heq
              | inr hj =>
                by_cases h1 : i = kf
                · rw [h1, swapFin_left] at heq; rw [← heq] at hj; omega
                · by_cases h2 : i = i0
                  · rw [h2, swapFin_right] at heq; rw [← heq] at hj; simp [kf] at hj
                  · rw [swapFin_other h1 h2] at heq; exact hne heq
            exact hinv0 (swapFin kf i0 i) j hsw_lt hsw_ne
        have hB1_nz : B1 kf j0 ≠ CRing.zero := by
          unfold B1 opsR
          by_cases h : kf = i0
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_nil]
            exact hnz
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_cons, List.foldl_nil,
                       applyOpHom, swapRows, swapFin_left]
            exact hnz
        -- Step 2: swap col k with col j0 if needed
        let opsC : List (ElemOp n (Fp p)) :=
          if h : kf = j0 then [] else [ElemOp.swapCols kf j0 h]
        let B2 := applyOps opsC B1
        have hB2_inv : ∀ i j : Fin n, (i.val < k ∨ j.val < k) → i ≠ j → B2 i j = CRing.zero := by
          intro i j hlt hne
          unfold B2 opsC
          by_cases h : kf = j0
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_nil]
            exact hB1_inv i j hlt hne
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_cons, List.foldl_nil,
                       applyOpHom, swapCols]
            have hsw_lt : i.val < k ∨ (swapFin kf j0 j).val < k := by
              cases hlt with
              | inl hi => exact Or.inl hi
              | inr hj =>
                have h1 : j ≠ kf := fun he => by rw [he] at hj; simp [kf] at hj
                have h2 : j ≠ j0 := fun he => by rw [he] at hj; omega
                rw [swapFin_other h1 h2]; exact Or.inr hj
            have hsw_ne : i ≠ swapFin kf j0 j := by
              intro heq
              cases hlt with
              | inr hj =>
                have h1 : j ≠ kf := fun he => by rw [he] at hj; simp [kf] at hj
                have h2 : j ≠ j0 := fun he => by rw [he] at hj; omega
                rw [swapFin_other h1 h2] at heq; exact hne heq
              | inl hi =>
                by_cases h1 : j = kf
                · rw [h1, swapFin_left] at heq; rw [heq] at hi; omega
                · by_cases h2 : j = j0
                  · rw [h2, swapFin_right] at heq; rw [heq] at hi; simp [kf] at hi
                  · rw [swapFin_other h1 h2] at heq; exact hne heq
            exact hB1_inv i (swapFin kf j0 j) hsw_lt hsw_ne
        have hB2_piv : B2 kf kf ≠ CRing.zero := by
          unfold B2 opsC
          by_cases h : kf = j0
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_nil]
            rw [h] at hB1_nz; exact hB1_nz
          · simp only [h, ↓reduceDIte, applyOps, applyOpsHom, List.foldl_cons, List.foldl_nil,
                       applyOpHom, swapCols, swapFin_left]
            exact hB1_nz
        -- Step 3: eliminate column k below row k
        let rowsBelow := (List.finRange n).filter (fun i => decide (kf.val < i.val))
        have hrowsBelow : ∀ r ∈ rowsBelow, kf.val < r.val := fun r hr =>
          of_decide_eq_true (List.mem_filter.mp hr).2
        have hB2_rowk_lt : ∀ j : Fin n, j.val < kf.val → B2 kf j = CRing.zero := fun j hj =>
          hB2_inv kf j (Or.inr hj) (fun he => by rw [he] at hj; omega)
        rcases gaussian_elim_col hp kf B2 hB2_piv hB2_rowk_lt rowsBelow hrowsBelow with
          ⟨opsE1, hE1_other, hE1_lt, hE1_zero⟩
        let B3 := applyOps opsE1 B2
        have hB3_piv : B3 kf kf ≠ CRing.zero := by
          have hnot : kf ∉ rowsBelow := fun hm => by have := hrowsBelow kf hm; omega
          change applyOps opsE1 B2 kf kf ≠ CRing.zero
          rw [hE1_other kf kf hnot]; exact hB2_piv
        have hB3_colk : ∀ i : Fin n, i ≠ kf → B3 i kf = CRing.zero := by
          intro i hik
          change applyOps opsE1 B2 i kf = CRing.zero
          by_cases hilt : i.val < k
          · have hnot : i ∉ rowsBelow := fun hm => by have := hrowsBelow i hm; simp [kf] at this; omega
            rw [hE1_other i kf hnot]
            exact hB2_inv i kf (Or.inl hilt) hik
          · have higt : kf.val < i.val := by
              have : i.val ≠ k := fun hv => hik (Fin.ext hv)
              simp [kf]; omega
            have hmem : i ∈ rowsBelow := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true higt⟩
            exact hE1_zero i hmem
        have hB3_inv : ∀ i j : Fin n, (i.val < k ∨ j.val < k) → i ≠ j → B3 i j = CRing.zero := by
          intro i j hlt hne
          change applyOps opsE1 B2 i j = CRing.zero
          cases hlt with
          | inl hi =>
            have hnot : i ∉ rowsBelow := fun hm => by have := hrowsBelow i hm; simp [kf] at this; omega
            rw [hE1_other i j hnot]
            exact hB2_inv i j (Or.inl hi) hne
          | inr hj =>
            rw [hE1_lt i j hj]
            exact hB2_inv i j (Or.inr hj) hne
        -- Step 4: eliminate row k right of column k
        let colsRight := (List.finRange n).filter (fun j => decide (kf.val < j.val))
        have hcolsRight : ∀ c ∈ colsRight, kf.val < c.val := fun c hc =>
          of_decide_eq_true (List.mem_filter.mp hc).2
        rcases gaussian_elim_row hp kf B3 hB3_piv hB3_colk colsRight hcolsRight with
          ⟨opsE2, hE2_row, hE2_col, hE2_zero⟩
        refine ⟨ops0 ++ opsR ++ opsC ++ opsE1 ++ opsE2, fun i j hlt hne => ?_⟩
        rw [applyOps_append, applyOps_append, applyOps_append, applyOps_append]
        change applyOps opsE2 B3 i j = CRing.zero
        by_cases hik : i = kf
        · subst hik
          by_cases hjlt : j.val < k
          · have hnot : j ∉ colsRight := fun hm => by have := hcolsRight j hm; simp [kf] at this; omega
            rw [hE2_col j hnot]
            exact hB3_inv kf j (Or.inr hjlt) hne
          · have hjgt : kf.val < j.val := by
              have : j.val ≠ k := fun hv => hne (Fin.ext hv.symm)
              simp [kf]; omega
            have hmem : j ∈ colsRight := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjgt⟩
            exact hE2_zero j hmem
        · rw [hE2_row i j hik]
          cases hlt with
          | inl hi =>
            have hilt : i.val < k := by
              have : i.val ≠ k := fun hv => hik (Fin.ext hv)
              omega
            exact hB3_inv i j (Or.inl hilt) hne
          | inr hj =>
            by_cases hjk : j = kf
            · subst hjk; exact hB3_colk i hik
            · have hjlt : j.val < k := by
                have : j.val ≠ k := fun hv => hjk (Fin.ext hv)
                omega
              exact hB3_inv i j (Or.inr hjlt) hne
  rcases hstep n (Nat.le_refl n) with ⟨ops, h⟩
  exact ⟨ops, fun i j hne => h i j (Or.inl i.isLt) hne⟩

/-! ## 3. Upper Bound `hessianDet_factors_through_2n` -/

/-- If `D` is diagonal with `D r r = 0`, and `W1` has zero row `r`, zero col `r`,
    and zero diagonal cofactor trace, then `hessianDet D W1 W2 = 0` for all `W2`. -/
theorem hessianDet_diag_vanish {n p : Nat} (D : Matrix n (Fp p))
    (hdiag : ∀ i j : Fin n, i ≠ j → D i j = CRing.zero)
    (r : Fin n) (hr0 : D r r = CRing.zero)
    (W1 : Matrix n (Fp p))
    (hrow : ∀ j : Fin n, W1 r j = CRing.zero)
    (hcol : ∀ i : Fin n, i ≠ r → W1 i r = CRing.zero)
    (htrace : CRing.sumList ((List.finRange n).filter (fun i => decide (i ≠ r)))
      (fun i => CRing.mul (W1 i i)
        (CRing.prodList (((List.finRange n).filter (fun k => decide (k ≠ r))).filter
          (fun k => decide (k ≠ i))) (fun k => D k k))) = CRing.zero) :
    ∀ W2 : Matrix n (Fp p), hessianDet D W1 W2 = CRing.zero := by
  intro W2
  unfold hessianDet det
  rw [Dual2.sumList_cst]
  rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
  · exact CRing.sumList_zero _
  · intro σ _
    have hsign_cst : ∀ x : Dual2 (Fp p),
        (CRing.mul (Perm.permSign σ) x).cst =
          if Perm.permParity σ then CRing.neg x.cst else x.cst := by
      intro x
      unfold Perm.permSign
      cases Perm.permParity σ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, CRing.one_mul]
      | true =>
        simp only [↓reduceIte, CRing.neg_one_mul]
        rfl
    rw [hsign_cst]
    suffices hterm : (prodTerm σ (dual2Mat D W1 W2)).cst = CRing.zero by
      rw [hterm]
      cases Perm.permParity σ <;> simp [CRing.neg_zero]
    by_cases hid : σ = Perm.id
    · subst hid
      unfold prodTerm
      rw [CRing.prodList_extract (List.nodup_finRange n) (List.mem_finRange r)]
      let Q : Dual2 (Fp p) :=
        CRing.prodList ((List.finRange n).filter (fun i => decide (i ≠ r)))
          (fun i => dual2Mat D W1 W2 i i)
      have hMr : dual2Mat D W1 W2 r r = ⟨CRing.zero, CRing.zero, W2 r r, CRing.zero⟩ := by
        unfold dual2Mat
        rw [hr0, hrow r]
      change (CRing.mul (dual2Mat D W1 W2 r r) Q).cst = CRing.zero
      rw [hMr]
      change CRing.add (CRing.add (CRing.mul CRing.zero Q.cst) (CRing.mul CRing.zero Q.ct))
                       (CRing.add (CRing.mul (W2 r r) Q.cs) (CRing.mul CRing.zero Q.c0)) = CRing.zero
      have hQcs : Q.cs = CRing.zero := by
        unfold Q
        rw [Dual2.prodList_cs (nodup_filter _ (List.nodup_finRange n))]
        exact htrace
      rw [hQcs, CRing.zero_mul, CRing.zero_mul, CRing.mul_zero, CRing.zero_mul,
          CRing.zero_add, CRing.zero_add]
    · by_cases htr : ∃ j : Fin n, j ≠ r ∧ σ = Perm.swap r j
      · rcases htr with ⟨j, hjr, rfl⟩
        unfold prodTerm
        rw [CRing.prodList_extract (List.nodup_finRange n) (List.mem_finRange r)]
        have hj_mem : j ∈ (List.finRange n).filter (fun x => decide (x ≠ r)) :=
          List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjr⟩
        rw [CRing.prodList_extract (nodup_filter _ (List.nodup_finRange n)) hj_mem]
        rw [← CRing.mul_assoc]
        have h1 : dual2Mat D W1 W2 r ((Perm.swap r j).toFun r) =
            ⟨CRing.zero, CRing.zero, W2 r j, CRing.zero⟩ := by
          simp only [Perm.swap_apply, swapFin_left, dual2Mat]
          rw [hdiag r j hjr.symm, hrow j]
        have h2 : dual2Mat D W1 W2 j ((Perm.swap r j).toFun j) =
            ⟨CRing.zero, CRing.zero, W2 j r, CRing.zero⟩ := by
          simp only [Perm.swap_apply, swapFin_right, dual2Mat]
          rw [hdiag j r hjr, hcol j hjr]
        rw [h1, h2]
        have hprod0 : CRing.mul (⟨CRing.zero, CRing.zero, W2 r j, CRing.zero⟩ : Dual2 (Fp p))
            ⟨CRing.zero, CRing.zero, W2 j r, CRing.zero⟩ = CRing.zero := by
          apply Dual2.ext
          · exact CRing.zero_mul _
          · change CRing.add (CRing.mul CRing.zero CRing.zero) (CRing.mul CRing.zero CRing.zero) = CRing.zero
            rw [CRing.zero_mul, CRing.zero_add]
          · change CRing.add (CRing.mul CRing.zero (W2 j r)) (CRing.mul (W2 r j) CRing.zero) = CRing.zero
            rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
          · change CRing.add (CRing.add (CRing.mul CRing.zero CRing.zero) (CRing.mul CRing.zero (W2 j r)))
                             (CRing.add (CRing.mul (W2 r j) CRing.zero) (CRing.mul CRing.zero CRing.zero)) = CRing.zero
            rw [CRing.zero_mul, CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.zero_add]
        rw [hprod0, CRing.zero_mul]
        rfl
      · -- Otherwise, `{r} ∪ {i | σ i ≠ i}` has at least 3 distinct elements, so prodTerm = 0!
        let pred (i : Fin n) : Bool := decide (i = r ∨ σ.toFun i ≠ i)
        have hpred0 : ∀ i ∈ List.finRange n, pred i = true →
            (dual2Mat D W1 W2 i (σ.toFun i)).c0 = CRing.zero := by
          intro i _ hp
          change D i (σ.toFun i) = CRing.zero
          cases of_decide_eq_true hp with
          | inl hir =>
            subst hir
            by_cases hfix : σ.toFun i = i
            · rw [hfix]; exact hr0
            · exact hdiag i (σ.toFun i) (fun h => hfix h.symm)
          | inr hmov => exact hdiag i (σ.toFun i) (fun h => hmov h.symm)
        -- Find 3 distinct elements satisfying pred
        have h3 : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            pred a = true ∧ pred b = true ∧ pred c = true := by
          by_cases hfixr : σ.toFun r = r
          · have hex_a : ∃ a : Fin n, σ.toFun a ≠ a :=
              Classical.byContradiction (fun hno => hid (Perm.ext fun x =>
                Classical.byContradiction (fun hnx => hno ⟨x, hnx⟩)))
            rcases hex_a with ⟨a, ha⟩
            have har : a ≠ r := fun h => ha (h ▸ hfixr)
            let b := σ.toFun a
            have hba : b ≠ a := ha
            have hbr : b ≠ r := fun h => har (σ.inj (h.trans hfixr.symm))
            have hsb : σ.toFun b ≠ b := fun h => ha (σ.inj h)
            exact ⟨r, a, b, har.symm, hbr.symm, hba.symm,
              decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr ha), decide_eq_true (Or.inr hsb)⟩
          · let a := σ.toFun r
            have har : a ≠ r := hfixr
            have hsa : σ.toFun a ≠ a := fun h => har (σ.inj h)
            by_cases hsar : σ.toFun a = r
            · have hex_b : ∃ b : Fin n, σ.toFun b ≠ (Perm.swap r a).toFun b :=
                Classical.byContradiction (fun hno => htr ⟨a, har, Perm.ext fun x =>
                  Classical.byContradiction (fun hnx => hno ⟨x, hnx⟩)⟩)
              rcases hex_b with ⟨b, hb⟩
              have hbr : b ≠ r := fun h => hb (by subst h; simp [swapFin_left, a])
              have hba : b ≠ a := fun h => hb (by subst h; simp [swapFin_right, hsar])
              have hsb : σ.toFun b ≠ b := by
                simpa [Perm.swap_apply, swapFin_other hbr hba] using hb
              exact ⟨r, a, b, har.symm, hbr.symm, hba.symm,
                decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr hsa), decide_eq_true (Or.inr hsb)⟩
            · let b := σ.toFun a
              have hbr : b ≠ r := hsar
              have hba : b ≠ a := hsa
              have hsb : σ.toFun b ≠ b := fun h => hsa (σ.inj h)
              exact ⟨r, a, b, har.symm, hbr.symm, hba.symm,
                decide_eq_true (Or.inl rfl), decide_eq_true (Or.inr hsa), decide_eq_true (Or.inr hsb)⟩
        rcases h3 with ⟨a, b, c, hab, hac, hbc, hpa, hpb, hpc⟩
        have hlen3 : 3 ≤ ((List.finRange n).filter pred).length := by
          have ha_mem : a ∈ (List.finRange n).filter pred := List.mem_filter.mpr ⟨List.mem_finRange a, hpa⟩
          have hb_mem : b ∈ (List.finRange n).filter pred := List.mem_filter.mpr ⟨List.mem_finRange b, hpb⟩
          have hc_mem : c ∈ (List.finRange n).filter pred := List.mem_filter.mpr ⟨List.mem_finRange c, hpc⟩
          have hsub : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
              l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
            intro α _ l1 l2 hnd hinc
            induction l1 generalizing l2 with
            | nil => exact Nat.zero_le _
            | cons x xs ih =>
              have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
              have hx2 : x ∈ l2 := hinc x (by simp)
              have hle := ih (l2.erase x) hxs (fun y hy =>
                (List.mem_erase_of_ne (fun (hyx : y = x) => hxnot (hyx ▸ hy))).mpr (hinc y (by simp [hy])))
              have hlen_e : (l2.erase x).length + 1 = l2.length := by
                rw [List.length_erase_of_mem hx2]
                have := List.length_pos_of_mem hx2; omega
              simp only [List.length_cons]; omega
          have hnd3 : ([a, b, c] : List (Fin n)).Nodup := by
            simp [hab, hac, hbc]
          have hinc3 : ∀ x ∈ ([a, b, c] : List (Fin n)), x ∈ (List.finRange n).filter pred := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact hsub [a, b, c] ((List.finRange n).filter pred) hnd3 hinc3
        have hzero : prodTerm σ (dual2Mat D W1 W2) = CRing.zero :=
          (Dual2.prodList_zeroC0_hierarchy (List.finRange n)
            (fun i => dual2Mat D W1 W2 i (σ.toFun i)) pred hpred0).2.2 hlen3
        rw [hzero]
        rfl

/-- **Hessian Factorization Upper Bound**: If `det A = 0` over prime field `Fp p`,
    then `hessianDet A` factors through an additive map `T : Matrix n (Fp p) → (Fin (2 * n) → Fp p)`. -/
theorem hessianDet_factors_through_2n {n p : Nat} (hp : IsPrime p)
    (A : Matrix n (Fp p)) (hdet : det A = CRing.zero) :
    ∃ T : Matrix n (Fp p) → (Fin (2 * n) → Fp p),
      (∀ U1 U2 k, T (matSub U1 U2) k = CRing.sub (T U1 k) (T U2 k)) ∧
      (∀ W1, (∀ k, T W1 k = CRing.zero) → ∀ W2, hessianDet A W1 W2 = CRing.zero) := by
  rcases gaussian_diagonalize hp A with ⟨ops, hdiag⟩
  let D := applyOps ops A
  have hdetD : det D = CRing.zero := by
    change det (applyOps ops A) = CRing.zero
    rw [det_applyOps, hdet]
    cases opsParity ops <;> simp [CRing.neg_zero]
  rw [det_diag D hdiag] at hdetD
  have hex_r : ∃ r : Fin n, D r r = CRing.zero := by
    by_cases h : ∀ r : Fin n, D r r ≠ CRing.zero
    · exfalso
      exact Fp.prodList_ne_zero hp (fun r _ => h r) hdetD
    · exact Classical.byContradiction (fun hno => h (fun r hr => hno ⟨r, hr⟩))
  rcases hex_r with ⟨r, hr0⟩
  let fDiag (W : Matrix n (Fp p)) : Fp p :=
    CRing.sumList ((List.finRange n).filter (fun i => decide (i ≠ r)))
      (fun i => CRing.mul (W i i)
        (CRing.prodList (((List.finRange n).filter (fun k => decide (k ≠ r))).filter
          (fun k => decide (k ≠ i))) (fun k => D k k)))
  let T (W : Matrix n (Fp p)) (k : Fin (2 * n)) : Fp p :=
    let W' := applyOps ops W
    if h : k.val < n then
      W' r ⟨k.val, h⟩
    else
      let j : Fin n := ⟨k.val - n, by omega⟩
      if j = r then fDiag W' else W' j r
  refine ⟨T, ?_, ?_⟩
  · intro U1 U2 k
    unfold T
    rw [applyOps_sub]
    by_cases h : k.val < n
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      by_cases hj : (⟨k.val - n, by omega⟩ : Fin n) = r
      · simp only [hj, ↓reduceIte]
        unfold fDiag
        rw [← CRing.sumList_sub]
        apply CRing.sumList_congr
        intro i _
        exact CRing.sub_mul _ _ _
      · simp only [hj, ↓reduceIte]; rfl
  · intro W1 hT W2
    let W1' := applyOps ops W1
    let W2' := applyOps ops W2
    have hrow : ∀ j : Fin n, W1' r j = CRing.zero := by
      intro j
      have hk := hT ⟨j.val, by omega⟩
      simp only [T, j.isLt, ↓reduceDIte] at hk
      exact hk
    have hcol : ∀ i : Fin n, i ≠ r → W1' i r = CRing.zero := by
      intro i hir
      have hk := hT ⟨n + i.val, by omega⟩
      have hnot : ¬ (n + i.val < n) := by omega
      have hsub : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      simp only [T, hnot, ↓reduceDIte, hsub, hir, ↓reduceIte] at hk
      exact hk
    have htr : fDiag W1' = CRing.zero := by
      have hk := hT ⟨n + r.val, by omega⟩
      have hnot : ¬ (n + r.val < n) := by omega
      have hsub : (⟨n + r.val - n, by omega⟩ : Fin n) = r := Fin.ext (by simp)
      simp only [T, hnot, ↓reduceDIte, hsub, ↓reduceIte] at hk
      exact hk
    have hvan := hessianDet_diag_vanish D hdiag r hr0 W1' hrow hcol htr W2'
    have hrel := hessianDet_applyOps ops A W1 W2
    change hessianDet D W1' W2' = _ at hrel
    rw [hvan] at hrel
    cases hp_ops : opsParity ops with
    | false => simpa [hp_ops] using hrel.symm
    | true =>
      simp only [hp_ops, ↓reduceIte] at hrel
      have := congrArg CRing.neg hrel.symm
      simpa [CRing.neg_neg, CRing.neg_zero] using this

/-! ## 4. Finite Pigeonhole over `Fp p` -/

/-- Elementary finite pigeonhole principle on `Fin M → Fin N` for `N < M`. -/
theorem pigeonhole_fin : ∀ {M N : Nat}, N < M → ∀ f : Fin M → Fin N,
    ∃ x y : Fin M, x ≠ y ∧ f x = f y
  | M, 0, hlt, f => Fin.elim0 (f ⟨0, hlt⟩)
  | M, N + 1, hlt, f => by
    have hMpos : 0 < M := by omega
    let lastM : Fin M := ⟨M - 1, by omega⟩
    let prevRange := (List.finRange M).filter (fun x => decide (x ≠ lastM))
    by_cases hex : ∃ x : Fin M, x ≠ lastM ∧ f x = f lastM
    · rcases hex with ⟨x, hne, heq⟩
      exact ⟨x, lastM, hne, heq⟩
    · have hne_last : ∀ x : Fin M, x ≠ lastM → f x ≠ f lastM := fun x hne heq =>
        hex ⟨x, hne, heq⟩
      let shrink (y : Fin (N + 1)) (hy : y ≠ f lastM) : Fin N :=
        if h : y.val < (f lastM).val then ⟨y.val, by have := (f lastM).isLt; omega⟩
        else ⟨y.val - 1, by have := y.isLt; have : y.val ≠ (f lastM).val := fun hv => hy (Fin.ext hv); omega⟩
      have hshrink_inj : ∀ (y1 y2 : Fin (N + 1)) (h1 : y1 ≠ f lastM) (h2 : y2 ≠ f lastM),
          shrink y1 h1 = shrink y2 h2 → y1 = y2 := by
        intro y1 y2 h1 h2 heq
        have hv := congrArg Fin.val heq
        unfold shrink at hv
        have h1v : y1.val ≠ (f lastM).val := fun h => h1 (Fin.ext h)
        have h2v : y2.val ≠ (f lastM).val := fun h => h2 (Fin.ext h)
        by_cases c1 : y1.val < (f lastM).val <;> by_cases c2 : y2.val < (f lastM).val
        · simp only [c1, c2, ↓reduceDIte] at hv; exact Fin.ext hv
        · simp only [c1, c2, ↓reduceDIte] at hv; omega
        · simp only [c1, c2, ↓reduceDIte] at hv; omega
        · simp only [c1, c2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      let g : Fin (M - 1) → Fin N := fun i =>
        let xi : Fin M := ⟨i.val, by omega⟩
        have hxi : xi ≠ lastM := fun h => by have := congrArg Fin.val h; simp [xi, lastM] at this; omega
        shrink (f xi) (hne_last xi hxi)
      rcases pigeonhole_fin (M := M - 1) (N := N) (by omega) g with ⟨a, b, hab, hgab⟩
      let xa : Fin M := ⟨a.val, by omega⟩
      let xb : Fin M := ⟨b.val, by omega⟩
      have hxa : xa ≠ lastM := fun h => by have := congrArg Fin.val h; simp [xa, lastM] at this; omega
      have hxb : xb ≠ lastM := fun h => by have := congrArg Fin.val h; simp [xb, lastM] at this; omega
      have hxab : xa ≠ xb := fun h => hab (Fin.ext (by simpa [xa, xb] using congrArg Fin.val h))
      exact ⟨xa, xb, hxab, hshrink_inj (f xa) (f xb) (hne_last xa hxa) (hne_last xb hxb) hgab⟩

/-- Base-`p` positional encoding `(Fin k → Fin p) → Fin (p ^ k)` with exact inverse. -/
def encodeVec (p : Nat) (hp : 0 < p) : (k : Nat) → (Fin k → Fin p) → Fin (p ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, v =>
    let rest := encodeVec p hp k (fun i => v i.castSucc)
    let digit := v (Fin.last k)
    ⟨rest.val * p + digit.val, by
      rw [Nat.pow_succ]
      have h1 : (rest.val + 1) * p ≤ p ^ k * p := Nat.mul_le_mul_right p rest.isLt
      rw [Nat.succ_mul] at h1
      have h2 := digit.isLt
      omega⟩

private theorem div_lt_pow_of_lt_pow_succ {p k c : Nat} (hc : c < p ^ (k + 1)) : c / p < p ^ k := by
  have h1 : c < p * p ^ k := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hc
  exact Nat.div_lt_of_lt_mul h1

def decodeVec (p : Nat) (hp : 0 < p) : (k : Nat) → Fin (p ^ k) → (Fin k → Fin p)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, code => fun i =>
    if h : i.val < k then
      decodeVec p hp k ⟨code.val / p, div_lt_pow_of_lt_pow_succ code.isLt⟩ ⟨i.val, h⟩
    else
      ⟨code.val % p, Nat.mod_lt code.val hp⟩

theorem decodeVec_encodeVec (p : Nat) (hp : 0 < p) :
    ∀ (k : Nat) (v : Fin k → Fin p), decodeVec p hp k (encodeVec p hp k v) = v
  | 0, v => funext fun i => Fin.elim0 i
  | k + 1, v => by
    funext i
    unfold encodeVec decodeVec
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]
      have hdiv : ((encodeVec p hp k (fun j => v j.castSucc)).val * p + (v (Fin.last k)).val) / p =
          (encodeVec p hp k (fun j => v j.castSucc)).val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp,
            Nat.div_eq_of_lt (v (Fin.last k)).isLt, Nat.zero_add]
      have hprev : (⟨((encodeVec p hp k (fun j => v j.castSucc)).val * p + (v (Fin.last k)).val) / p,
          div_lt_pow_of_lt_pow_succ (encodeVec p hp (k + 1) v).isLt⟩ : Fin (p ^ k)) =
          encodeVec p hp k (fun j => v j.castSucc) := Fin.ext hdiv
      rw [hprev, decodeVec_encodeVec p hp k]
      have hi : (⟨i.val, h⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [hi]
    · simp only [h, ↓reduceDIte]
      have hmod : ((encodeVec p hp k (fun j => v j.castSucc)).val * p + (v (Fin.last k)).val) % p =
          (v (Fin.last k)).val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (v (Fin.last k)).isLt]
      have hil : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hil]
      exact Fin.ext hmod

theorem encodeVec_inj (p : Nat) (hp : 0 < p) (k : Nat) {u v : Fin k → Fin p}
    (h : encodeVec p hp k u = encodeVec p hp k v) : u = v := by
  have := congrArg (decodeVec p hp k) h
  rw [decodeVec_encodeVec, decodeVec_encodeVec] at this
  exact this

theorem encodeVec_decodeVec (p : Nat) (hp : 0 < p) :
    ∀ (k : Nat) (code : Fin (p ^ k)), encodeVec p hp k (decodeVec p hp k code) = code
  | 0, code => Fin.ext (by have h := code.isLt; simp only [Nat.pow_zero] at h; simp only [encodeVec]; omega)
  | k + 1, code => by
    apply Fin.ext
    unfold encodeVec
    let prev : Fin (p ^ k) := ⟨code.val / p, div_lt_pow_of_lt_pow_succ code.isLt⟩
    have hfun : (fun i : Fin k => decodeVec p hp (k + 1) code i.castSucc) = decodeVec p hp k prev := by
      funext i
      simp only [decodeVec, Fin.val_castSucc, i.isLt, ↓reduceDIte, prev]
    have hlast : decodeVec p hp (k + 1) code (Fin.last k) = ⟨code.val % p, Nat.mod_lt code.val hp⟩ := by
      simp only [decodeVec, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    simp only [hfun, hlast, encodeVec_decodeVec p hp k prev, prev]
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Finite pigeonhole kernel theorem: any additive map `(Fin A → Fp p) → (Fin B → Fp p)`
    with `B < A` and `1 < p` has a nonzero vector in its kernel. -/
theorem pigeonhole_fp_kernel {A B p : Nat} (hp : 1 < p) (hlt : B < A)
    (f : (Fin A → Fp p) → (Fin B → Fp p))
    (hsub : ∀ u v k, f (fun i => CRing.sub (u i) (v i)) k = CRing.sub (f u k) (f v k)) :
    ∃ u : Fin A → Fp p, (∃ i : Fin A, u i ≠ CRing.zero) ∧ (∀ k : Fin B, f u k = CRing.zero) := by
  have hp0 : 0 < p := by omega
  let toFp (x : Fin p) : Fp p := Fp.ofNat p x.val
  let ofFp (x : Fp p) : Fin p := ⟨x.val, Fp.val_lt hp x⟩
  have hofTo : ∀ x : Fin p, ofFp (toFp x) = x := fun x => by
    apply Fin.ext
    change (Fp.ofNat p x.val).val = x.val
    rw [Fp.ofNat_val_mod hp, Nat.mod_eq_of_lt x.isLt]
  let g : Fin (p ^ A) → Fin (p ^ B) := fun code =>
    let v : Fin A → Fp p := fun i => toFp (decodeVec p hp0 A code i)
    encodeVec p hp0 B (fun k => ofFp (f v k))
  have hpow : p ^ B < p ^ A := Nat.pow_lt_pow_right hp hlt
  rcases pigeonhole_fin hpow g with ⟨c1, c2, hcne, hgeq⟩
  let u1 : Fin A → Fp p := fun i => toFp (decodeVec p hp0 A c1 i)
  let u2 : Fin A → Fp p := fun i => toFp (decodeVec p hp0 A c2 i)
  have hu_ne : u1 ≠ u2 := by
    intro heq
    apply hcne
    have hd : decodeVec p hp0 A c1 = decodeVec p hp0 A c2 := by
      funext i
      have hi := congrFun heq i
      have := congrArg ofFp hi
      simpa [u1, u2, hofTo] using this
    have := congrArg (encodeVec p hp0 A) hd
    rw [encodeVec_decodeVec, encodeVec_decodeVec] at this
    exact this
  have hfeq : ∀ k : Fin B, f u1 k = f u2 k := by
    have hdec := encodeVec_inj p hp0 B hgeq
    intro k
    have hk := congrFun hdec k
    exact Fp.ext (congrArg Fin.val hk)
  refine ⟨fun i => CRing.sub (u1 i) (u2 i), ?_, ?_⟩
  · exact Classical.byContradiction (fun hno => hu_ne (funext fun i =>
      CRing.eq_of_sub_eq_zero (Classical.byContradiction (fun hnz => hno ⟨i, hnz⟩))))
  · intro k
    rw [hsub u1 u2 k, hfeq k, CRing.sub_self]

/-! ## 5. Mignon–Ressayre Basepoint Non-Degeneracy (`m = 2` and `m ≥ 3`) -/

def elemMat {m : Nat} {R : Type u} [CRing R] (a b : Fin m) : Matrix m R :=
  fun i j => if i = a ∧ j = b then CRing.one else CRing.zero

theorem sumList_partition_by {R : Type u} [CRing R] {α β : Type} [DecidableEq β]
    (la : List α) (lb : List β) (hnd_b : lb.Nodup)
    (key : α → β) (hkey : ∀ a ∈ la, key a ∈ lb) (f : α → R) :
    CRing.sumList la f =
      CRing.sumList lb (fun b => CRing.sumList (la.filter (fun a => decide (key a = b))) f) := by
  induction la with
  | nil =>
    simp only [CRing.sumList_nil, List.filter_nil]
    exact (CRing.sumList_zero lb).symm
  | cons x xs ih =>
    simp only [CRing.sumList_cons]
    have hxs : CRing.sumList xs f =
        CRing.sumList lb (fun b => CRing.sumList (xs.filter (fun a => decide (key a = b))) f) :=
      ih (fun a ha => hkey a (by simp [ha]))
    have hfx : f x = CRing.sumList lb (fun b => if key x = b then f x else CRing.zero) := by
      symm
      rw [CRing.sumList_eq_single hnd_b (hkey x (by simp))]
      · simp
      · intro b _ hne
        simp [hne.symm]
    rw [hfx, hxs, ← CRing.sumList_add]
    apply CRing.sumList_congr
    intro b _
    rw [List.filter_cons]
    by_cases hkb : key x = b
    · simp [hkb]
    · simp [hkb, CRing.zero_add]

theorem length_partition_by {α β : Type} [DecidableEq β]
    (la : List α) (lb : List β) (hnd_b : lb.Nodup)
    (key : α → β) (hkey : ∀ a ∈ la, key a ∈ lb) :
    la.length = (lb.map (fun b => (la.filter (fun a => decide (key a = b))).length)).sum := by
  induction la with
  | nil =>
    simp only [List.length_nil, List.filter_nil]
    have h0 : ∀ l : List β, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ ts iht => simp [iht]
    exact (h0 lb).symm
  | cons x xs ih =>
    have hxs := ih (fun a ha => hkey a (by simp [ha]))
    have h1 : ∀ (l : List β), l.Nodup → key x ∈ l →
        (l.map (fun b => ((x :: xs).filter (fun a => decide (key a = b))).length)).sum =
        1 + (l.map (fun b => (xs.filter (fun a => decide (key a = b))).length)).sum := by
      intro l hndl hmem
      induction l with
      | nil => cases hmem
      | cons b bs ihb =>
        have ⟨hbnot, hbs⟩ := List.nodup_cons.mp hndl
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
        by_cases hkb : key x = b
        · subst hkb
          have hrest : bs.map (fun c => ((x :: xs).filter (fun a => decide (key a = c))).length) =
              bs.map (fun c => (xs.filter (fun a => decide (key a = c))).length) := by
            apply List.map_congr_left
            intro c hc
            have hne : key x ≠ c := fun h => hbnot (h ▸ hc)
            rw [List.filter_cons]
            simp [hne]
          rw [hrest]
          simp [Nat.add_assoc, Nat.add_comm]
        · have hmem' : key x ∈ bs := by
            cases List.mem_cons.mp hmem with
            | inl h => exact absurd h hkb
            | inr h => exact h
          simp only [decide_eq_false hkb, Bool.false_eq_true, ↓reduceIte]
          rw [ihb hbs hmem']
          omega
    rw [List.length_cons, h1 lb hnd_b (hkey x (by simp)), hxs]
    omega

theorem list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_finRange_filter_ne {m : Nat} (a : Fin m) :
    ((List.finRange m).filter (fun x => decide (x ≠ a))).length = m - 1 := by
  have hsum := filter_compl_length (fun x : Fin m => decide (x = a)) (List.finRange m)
  have h1 : ((List.finRange m).filter (fun x => decide (x = a))).length = 1 := by
    have haux : ∀ (l : List (Fin m)), l.Nodup → a ∈ l →
        (l.filter (fun x => decide (x = a))).length = 1 := by
      intro l hnd ha
      induction l with
      | nil => cases ha
      | cons x xs ih =>
        have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        by_cases hxa : x = a
        · subst hxa
          simp only [decide_true, ↓reduceIte, List.length_cons]
          have hnil : xs.filter (fun y => decide (y = x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hdec
            exact hxnot (of_decide_eq_true hdec ▸ hy)
          rw [hnil]; rfl
        · have hax : a ∈ xs := by
            cases List.mem_cons.mp ha with
            | inl h => exact absurd h.symm hxa
            | inr h => exact h
          simp [hxa, ih hxs hax]
    exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange a)
  have hfeq : (List.finRange m).filter (fun x => !decide (x = a)) =
      (List.finRange m).filter (fun x => decide (x ≠ a)) := by
    apply List.filter_congr
    intro x _
    by_cases hxa : x = a <;> simp [hxa]
  rw [hfeq, h1, List.length_finRange] at hsum
  omega

theorem length_finRange_filter_ne2 {m : Nat} {a b : Fin m} (hab : a ≠ b) :
    (((List.finRange m).filter (fun x => decide (x ≠ a))).filter (fun x => decide (x ≠ b))).length = m - 2 := by
  let la := (List.finRange m).filter (fun x => decide (x ≠ a))
  have hnd : la.Nodup := nodup_filter _ (List.nodup_finRange m)
  have hb : b ∈ la := List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab.symm⟩
  have hsum := filter_compl_length (fun x : Fin m => decide (x = b)) la
  have h1 : (la.filter (fun x => decide (x = b))).length = 1 := by
    have haux : ∀ (l : List (Fin m)), l.Nodup → b ∈ l →
        (l.filter (fun x => decide (x = b))).length = 1 := by
      intro l hndl hbl
      induction l with
      | nil => cases hbl
      | cons x xs ih =>
        have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hndl
        rw [List.filter_cons]
        by_cases hxb : x = b
        · subst hxb
          simp only [decide_true, ↓reduceIte, List.length_cons]
          have hnil : xs.filter (fun y => decide (y = x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hdec
            exact hxnot (of_decide_eq_true hdec ▸ hy)
          rw [hnil]; rfl
        · have hbx : b ∈ xs := by
            cases List.mem_cons.mp hbl with
            | inl h => exact absurd h.symm hxb
            | inr h => exact h
          simp [hxb, ih hxs hbx]
    exact haux la hnd hb
  have hfeq : la.filter (fun x => !decide (x = b)) = la.filter (fun x => decide (x ≠ b)) := by
    apply List.filter_congr
    intro x _
    by_cases hxb : x = b <;> simp [hxb]
  have hla_len : la.length = m - 1 := length_finRange_filter_ne a
  have hm2 : 2 ≤ m := by
    have ha := a.isLt; have hb := b.isLt
    have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
    omega
  rw [hfeq, h1, hla_len] at hsum
  dsimp only [la] at hsum
  omega

/-- Exact Hessian formula when `V` is the elementary matrix `elemMat a b`. -/
theorem hessianPerm_elemMat {m : Nat} {R : Type u} [CRing R]
    (P U : Matrix m R) (a b : Fin m) :
    hessianPerm P U (elemMat a b) =
      CRing.sumList ((List.finRange m).filter (fun i => decide (i ≠ a))) (fun i =>
        CRing.sumList ((List.finRange m).filter (fun j => decide (j ≠ b))) (fun j =>
          CRing.mul (U i j)
            (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)))
              (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
                (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k)))))) := by
  unfold hessianPerm perm
  rw [Dual2.sumList_cst]
  rw [CRing.sumList_filter_zero (Perm.allPerms m) (fun σ => decide (σ.toFun a = b))]
  · have hterm : ∀ σ ∈ (Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b)),
        (prodTerm σ (dual2Mat P U (elemMat a b))).cst =
          CRing.sumList ((List.finRange m).filter (fun i => decide (i ≠ a))) (fun i =>
            CRing.mul (U i (σ.toFun i))
              (CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
                (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k)))) := by
      intro σ hσ
      have hab : σ.toFun a = b := of_decide_eq_true (List.mem_filter.mp hσ).2
      unfold prodTerm
      rw [CRing.prodList_extract (List.nodup_finRange m) (List.mem_finRange a)]
      let Q : Dual2 R :=
        CRing.prodList ((List.finRange m).filter (fun k => decide (k ≠ a)))
          (fun k => dual2Mat P U (elemMat a b) k (σ.toFun k))
      have hQnoT : Q.ct = CRing.zero ∧ Q.cst = CRing.zero := by
        apply Dual2.prodList_no_t
        intro k hk
        have hka : k ≠ a := of_decide_eq_true (List.mem_filter.mp hk).2
        exact ⟨by simp [dual2Mat, elemMat, hka], rfl⟩
      have hMa : dual2Mat P U (elemMat a b) a (σ.toFun a) = ⟨P a b, U a b, CRing.one, CRing.zero⟩ := by
        rw [hab]
        simp [dual2Mat, elemMat]
      change (CRing.mul (dual2Mat P U (elemMat a b) a (σ.toFun a)) Q).cst = _
      rw [hMa]
      change CRing.add (CRing.add (CRing.mul (P a b) Q.cst) (CRing.mul (U a b) Q.ct))
                       (CRing.add (CRing.mul CRing.one Q.cs) (CRing.mul CRing.zero Q.c0)) = _
      rw [hQnoT.1, hQnoT.2, CRing.mul_zero, CRing.mul_zero, CRing.one_mul, CRing.zero_mul,
          CRing.zero_add, CRing.add_zero, CRing.zero_add]
      unfold Q
      rw [Dual2.prodList_cs (nodup_filter _ (List.nodup_finRange m))]
      rfl
    rw [CRing.sumList_congr hterm, CRing.sumList_swap]
    apply CRing.sumList_congr
    intro i hi
    have hia : i ≠ a := of_decide_eq_true (List.mem_filter.mp hi).2
    rw [sumList_partition_by
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b)))
      ((List.finRange m).filter (fun j => decide (j ≠ b)))
      (nodup_filter _ (List.nodup_finRange m))
      (fun σ => σ.toFun i)
      (fun σ hσ => by
        have hab : σ.toFun a = b := of_decide_eq_true (List.mem_filter.mp hσ).2
        refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true fun heq => hia (σ.inj (heq.trans hab.symm))⟩)]
    apply CRing.sumList_congr
    intro j _
    have hfilt_eq :
        ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b))).filter (fun σ => decide (σ.toFun i = j)) =
        (Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro σ _
      by_cases h1 : σ.toFun a = b <;> by_cases h2 : σ.toFun i = j <;> simp [h1, h2]
    rw [hfilt_eq, ← CRing.sumList_mul_left]
    apply CRing.sumList_congr
    intro σ hσ
    have hij : σ.toFun i = j := (of_decide_eq_true (List.mem_filter.mp hσ).2).2
    rw [hij]
  · intro σ _ hfalse
    have hne : σ.toFun a ≠ b := fun h => by rw [decide_eq_true h] at hfalse; cases hfalse
    exact (Dual2.prodList_no_t (List.finRange m) (fun k => dual2Mat P U (elemMat a b) k (σ.toFun k))
      (fun k _ => ⟨by
        unfold dual2Mat elemMat
        by_cases hka : k = a
        · subst hka; simp [hne]
        · simp [hka], rfl⟩)).2

/-- Basepoint non-degeneracy for `m = 2`: `P_2 = 0` over any `Fp p`. -/
theorem basepoint_nondeg_2 (p : Nat) :
    ∃ P : Matrix 2 (Fp p),
      perm P = CRing.zero ∧
      ∀ U : Matrix 2 (Fp p),
        (∀ V : Matrix 2 (Fp p), hessianPerm P U V = CRing.zero) →
        ∀ i j : Fin 2, U i j = CRing.zero := by
  let P : Matrix 2 (Fp p) := fun _ _ => CRing.zero
  refine ⟨P, ?_, ?_⟩
  · unfold perm
    rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
    · exact CRing.sumList_zero _
    · intro σ _
      exact CRing.prodList_eq_zero_of_mem (List.mem_finRange (⟨0, by omega⟩ : Fin 2)) rfl
  · intro U hU i j
    let a : Fin 2 := ⟨1 - i.val, by omega⟩
    let b : Fin 2 := ⟨1 - j.val, by omega⟩
    have hia : i ≠ a := fun h => by have := congrArg Fin.val h; simp [a] at this; omega
    have hjb : j ≠ b := fun h => by have := congrArg Fin.val h; simp [b] at this; omega
    have hvan := hU (elemMat a b)
    rw [hessianPerm_elemMat] at hvan
    have hfilt_a : (List.finRange 2).filter (fun x => decide (x ≠ a)) = [i] := by
      have hi_mem : i ∈ (List.finRange 2).filter (fun x => decide (x ≠ a)) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hia⟩
      have hlen : ((List.finRange 2).filter (fun x => decide (x ≠ a))).length = 1 :=
        length_finRange_filter_ne a
      cases hf : (List.finRange 2).filter (fun x => decide (x ≠ a)) with
      | nil => rw [hf] at hlen; cases hlen
      | cons x xs =>
        rw [hf] at hlen hi_mem
        have hxs : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hlen
        subst hxs
        simp only [List.mem_singleton] at hi_mem
        rw [hi_mem]
    have hfilt_b : (List.finRange 2).filter (fun x => decide (x ≠ b)) = [j] := by
      have hj_mem : j ∈ (List.finRange 2).filter (fun x => decide (x ≠ b)) :=
        List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjb⟩
      have hlen : ((List.finRange 2).filter (fun x => decide (x ≠ b))).length = 1 :=
        length_finRange_filter_ne b
      cases hf : (List.finRange 2).filter (fun x => decide (x ≠ b)) with
      | nil => rw [hf] at hlen; cases hlen
      | cons x xs =>
        rw [hf] at hlen hj_mem
        have hxs : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hlen
        subst hxs
        simp only [List.mem_singleton] at hj_mem
        rw [hj_mem]
    have hfilt_empty : (((List.finRange 2).filter (fun x => decide (x ≠ a))).filter
        (fun x => decide (x ≠ i))) = [] := by
      rw [hfilt_a]; simp
    have hperm1 : ((Perm.allPerms 2).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j))).length = 1 := by
      -- Explicitly construct the unique permutation mapping a ↦ b, i ↦ j
      let σ0 : Perm 2 := if a = b then Perm.id else Perm.swap a b
      have hσ0_a : σ0.toFun a = b := by
        unfold σ0; by_cases h : a = b
        · simp [h]
        · simp [h, swapFin_left]
      have hσ0_i : σ0.toFun i = j := by
        have hne : σ0.toFun i ≠ b := fun h => hia (σ0.inj (h.trans hσ0_a.symm))
        have h1 := (σ0.toFun i).isLt
        have h2 := j.isLt
        have h3 : (σ0.toFun i).val ≠ b.val := fun h => hne (Fin.ext h)
        exact Fin.ext (by simp [b] at h3; omega)
      have huniq : ∀ σ : Perm 2, σ.toFun a = b ∧ σ.toFun i = j → σ = σ0 := by
        intro σ ⟨h1, h2⟩
        apply Perm.ext
        intro x
        by_cases hxa : x = a
        · rw [hxa, h1, hσ0_a]
        · have hxi : x = i := Fin.ext (by
            have : x.val ≠ a.val := fun hv => hxa (Fin.ext hv)
            have := x.isLt; have := i.isLt; simp at this; omega)
          rw [hxi, h2, hσ0_i]
      have hmem : σ0 ∈ (Perm.allPerms 2).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)) :=
        List.mem_filter.mpr ⟨Perm.mem_allPerms σ0, decide_eq_true ⟨hσ0_a, hσ0_i⟩⟩
      have hnd := nodup_filter (fun σ : Perm 2 => decide (σ.toFun a = b ∧ σ.toFun i = j)) (Perm.allPerms_nodup 2)
      cases hf : (Perm.allPerms 2).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)) with
      | nil => rw [hf] at hmem; cases hmem
      | cons x xs =>
        rw [hf] at hnd hmem
        have ⟨hxnot, _⟩ := List.nodup_cons.mp hnd
        have hx_in : x ∈ (Perm.allPerms 2).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)) := by
          rw [hf]; simp
        have hx0 : x = σ0 := huniq x (of_decide_eq_true (List.mem_filter.mp hx_in).2)
        have hxs : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            exfalso
            have hy_in : y ∈ (Perm.allPerms 2).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)) := by
              rw [hf]; simp
            have hy0 : y = σ0 := huniq y (of_decide_eq_true (List.mem_filter.mp hy_in).2)
            rw [hx0, ← hy0] at hxnot
            exact hxnot (by simp)
        rw [hxs]; rfl
    rw [hfilt_a, hfilt_b] at hvan
    simp only [CRing.sumList_cons, CRing.sumList_nil, CRing.add_zero] at hvan
    have hfilt_i : ([i].filter (fun k => decide (k ≠ i))) = [] := by simp
    rw [hfilt_i] at hvan
    simp only [CRing.prodList_nil] at hvan
    rw [CRing.sumList_const, hperm1] at hvan
    simp only [CRing.ofNat, CRing.zero_add, CRing.mul_one] at hvan
    exact hvan

/-- Permutation bucket counts for symmetric counting arguments. -/
private theorem filter_perm_length_eq {α : Type} {l : List α} (hnd : l.Nodup)
    (p1 p2 : α → Bool) (g : α → α)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y)
    (hmap : ∀ x ∈ l, g x ∈ l)
    (hsurj : ∀ y ∈ l, ∃ x ∈ l, g x = y)
    (hpred : ∀ x ∈ l, p2 (g x) = p1 x) :
    (l.filter p1).length = (l.filter p2).length := by
  have hnd1 := nodup_filter p1 hnd
  have hnd2 := nodup_filter p2 hnd
  have hndm : ((l.filter p1).map g).Nodup :=
    nodup_map_inj_on hnd1 g (fun x hx y hy h => hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 h)
  have hperm : ((l.filter p1).map g).Perm (l.filter p2) := by
    rw [List.perm_ext_iff_of_nodup hndm hnd2]
    intro y
    rw [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have ⟨hxl, hp1⟩ := List.mem_filter.mp hx
      exact ⟨hmap x hxl, by rw [hpred x hxl, hp1]⟩
    · intro ⟨hyl, hp2⟩
      rcases hsurj y hyl with ⟨x, hxl, rfl⟩
      refine ⟨x, List.mem_filter.mpr ⟨hxl, ?_⟩, rfl⟩
      rw [← hpred x hxl, hp2]
  rw [← List.length_map (f := g), hperm.length_eq]

private theorem perms1_length_eq {m : Nat} (a1 a2 b1 b2 : Fin m) :
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a1 = b1))).length =
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a2 = b2))).length := by
  -- First swap output b1 ↔ b2, then swap input a1 ↔ a2
  have h1 : ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a1 = b1))).length =
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a1 = b2))).length := by
    apply filter_perm_length_eq (Perm.allPerms_nodup m) _ _ (fun σ => (Perm.swap b1 b2).comp σ)
    · intro x _ y _ h
      have := congrArg (fun p => (Perm.swap b1 b2).comp p) h
      simpa [← Perm.comp_assoc, Perm.swap_comp_swap, Perm.id_comp] using this
    · intro _ _; exact Perm.mem_allPerms _
    · intro y _; exact ⟨(Perm.swap b1 b2).comp y, Perm.mem_allPerms _, by
        rw [← Perm.comp_assoc, Perm.swap_comp_swap, Perm.id_comp]⟩
    · intro σ _
      by_cases h : σ.toFun a1 = b1
      · simp [h, swapFin_left]
      · have hne : swapFin b1 b2 (σ.toFun a1) ≠ b2 := fun heq => by
          have := congrArg (swapFin b1 b2) heq
          rw [swapFin_invol, swapFin_right] at this
          exact h this
        simp [h, hne]
  have h2 : ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a1 = b2))).length =
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a2 = b2))).length := by
    apply filter_perm_length_eq (Perm.allPerms_nodup m) _ _ (fun σ => σ.comp (Perm.swap a1 a2))
    · intro x _ y _ h
      have := congrArg (fun p => p.comp (Perm.swap a1 a2)) h
      simpa [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id] using this
    · intro _ _; exact Perm.mem_allPerms _
    · intro y _; exact ⟨y.comp (Perm.swap a1 a2), Perm.mem_allPerms _, by
        rw [Perm.comp_assoc, Perm.swap_comp_swap, Perm.comp_id]⟩
    · intro σ _
      simp [swapFin_right]
  exact h1.trans h2

private theorem perms2_length_swap_out {m : Nat} (a i : Fin m) {b1 j1 b2 j2 : Fin m}
    (h1 : b1 ≠ j1) (h2 : b2 ≠ j2) :
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b1 ∧ σ.toFun i = j1))).length =
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b2 ∧ σ.toFun i = j2))).length := by
  let j1' := swapFin b1 b2 j1
  have hj1'_ne : j1' ≠ b2 := fun heq => by
    have := congrArg (swapFin b1 b2) heq
    rw [swapFin_invol, swapFin_right] at this
    exact h1 this.symm
  let τ : Perm m := (Perm.swap j1' j2).comp (Perm.swap b1 b2)
  have hτ_b1 : τ.toFun b1 = b2 := by
    simp only [τ, Perm.comp_apply, Perm.swap_apply, swapFin_left]
    exact swapFin_other hj1'_ne.symm h2
  have hτ_j1 : τ.toFun j1 = j2 := by
    simp only [τ, Perm.comp_apply, Perm.swap_apply]
    exact swapFin_left j1' j2
  apply filter_perm_length_eq (Perm.allPerms_nodup m) _ _ (fun σ => τ.comp σ)
  · intro x _ y _ h
    have := congrArg (fun p => τ.inv.comp p) h
    simpa [← Perm.comp_assoc, Perm.inv_comp_self, Perm.id_comp] using this
  · intro _ _; exact Perm.mem_allPerms _
  · intro y _; exact ⟨τ.inv.comp y, Perm.mem_allPerms _, by
      rw [← Perm.comp_assoc, Perm.self_comp_inv, Perm.id_comp]⟩
  · intro σ _
    have hiff : (τ.toFun (σ.toFun a) = b2 ∧ τ.toFun (σ.toFun i) = j2) ↔
        (σ.toFun a = b1 ∧ σ.toFun i = j1) := by
      constructor
      · intro ⟨ha, hi⟩
        exact ⟨τ.inj (ha.trans hτ_b1.symm), τ.inj (hi.trans hτ_j1.symm)⟩
      · intro ⟨ha, hi⟩
        rw [ha, hi]; exact ⟨hτ_b1, hτ_j1⟩
    by_cases hp : σ.toFun a = b1 ∧ σ.toFun i = j1
    · simp [hp, hτ_b1, hτ_j1]
    · have hnp : ¬ (τ.toFun (σ.toFun a) = b2 ∧ τ.toFun (σ.toFun i) = j2) := fun h => hp (hiff.mp h)
      simp [hp, hnp]

private theorem perms2_length_eq {m : Nat} {a1 i1 a2 i2 b1 j1 b2 j2 : Fin m}
    (ha1 : a1 ≠ i1) (ha2 : a2 ≠ i2) (hb1 : b1 ≠ j1) (hb2 : b2 ≠ j2) :
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a1 = b1 ∧ σ.toFun i1 = j1))).length =
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a2 = b2 ∧ σ.toFun i2 = j2))).length := by
  have h1 := perms2_length_swap_out a1 i1 hb1 hb2
  let i1' := swapFin a1 a2 i1
  have hi1'_ne : i1' ≠ a2 := fun heq => by
    have := congrArg (swapFin a1 a2) heq
    rw [swapFin_invol, swapFin_right] at this
    exact ha1 this.symm
  let τ : Perm m := (Perm.swap i1' i2).comp (Perm.swap a1 a2)
  have hτ_a1 : τ.toFun a1 = a2 := by
    simp only [τ, Perm.comp_apply, Perm.swap_apply, swapFin_left]
    exact swapFin_other hi1'_ne.symm ha2
  have hτ_i1 : τ.toFun i1 = i2 := by
    simp only [τ, Perm.comp_apply, Perm.swap_apply]
    exact swapFin_left i1' i2
  have h2 : ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a1 = b2 ∧ σ.toFun i1 = j2))).length =
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a2 = b2 ∧ σ.toFun i2 = j2))).length := by
    apply filter_perm_length_eq (Perm.allPerms_nodup m) _ _ (fun σ => σ.comp τ.inv)
    · intro x _ y _ h
      have := congrArg (fun p => p.comp τ) h
      simpa [Perm.comp_assoc, Perm.inv_comp_self, Perm.comp_id] using this
    · intro _ _; exact Perm.mem_allPerms _
    · intro y _; exact ⟨y.comp τ, Perm.mem_allPerms _, by
        rw [Perm.comp_assoc, Perm.self_comp_inv, Perm.comp_id]⟩
    · intro σ _
      have hia : τ.invFun a2 = a1 := by rw [← hτ_a1, τ.left_inv]
      have hii : τ.invFun i2 = i1 := by rw [← hτ_i1, τ.left_inv]
      simp only [Perm.comp_apply, Perm.inv_apply, hia, hii]
  exact h1.trans h2

private theorem perms3_length_swap_v {m : Nat} {a i u b j v1 v2 : Fin m}
    (hv1b : v1 ≠ b) (hv1j : v1 ≠ j) (hv2b : v2 ≠ b) (hv2j : v2 ≠ j) :
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = v1))).length =
    ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = v2))).length := by
  let τ := Perm.swap v1 v2
  have hτb : τ.toFun b = b := swapFin_other hv1b.symm hv2b.symm
  have hτj : τ.toFun j = j := swapFin_other hv1j.symm hv2j.symm
  have hτv : τ.toFun v1 = v2 := swapFin_left v1 v2
  apply filter_perm_length_eq (Perm.allPerms_nodup m) _ _ (fun σ => τ.comp σ)
  · intro x _ y _ h
    have := congrArg (fun p => τ.comp p) h
    rw [← Perm.comp_assoc, ← Perm.comp_assoc] at this
    simpa [τ, Perm.swap_comp_swap, Perm.id_comp] using this
  · intro _ _; exact Perm.mem_allPerms _
  · intro y _; exact ⟨τ.comp y, Perm.mem_allPerms _, by
      rw [← Perm.comp_assoc, Perm.swap_comp_swap, Perm.id_comp]⟩
  · intro σ _
    have hiff : (τ.toFun (σ.toFun a) = b ∧ τ.toFun (σ.toFun i) = j ∧ τ.toFun (σ.toFun u) = v2) ↔
        (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = v1) := by
      constructor
      · intro ⟨h1, h2, h3⟩
        exact ⟨τ.inj (h1.trans hτb.symm), τ.inj (h2.trans hτj.symm), τ.inj (h3.trans hτv.symm)⟩
      · intro ⟨h1, h2, h3⟩
        rw [h1, h2, h3]; exact ⟨hτb, hτj, hτv⟩
    by_cases hp : σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = v1
    · simp [hp, hτb, hτj, hτv]
    · have hnp : ¬ (τ.toFun (σ.toFun a) = b ∧ τ.toFun (σ.toFun i) = j ∧ τ.toFun (σ.toFun u) = v2) :=
        fun h => hp (hiff.mp h)
      simp [hp, hnp]

/-- Exact factorial counts for `perms1`, `perms2`, `perms3` when `3 ≤ m`. -/
private theorem perms_counts_ge3 {m : Nat} (hm : 3 ≤ m) :
    (∀ a b : Fin m,
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b))).length = fact (m - 1)) ∧
    (∀ a i b j : Fin m, a ≠ i → b ≠ j →
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j))).length =
      (m - 2) * fact (m - 3)) ∧
    (∀ a i u b j v : Fin m, a ≠ i → a ≠ u → i ≠ u → b ≠ j → b ≠ v → j ≠ v →
      ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = v))).length =
      fact (m - 3)) := by
  let f0 : Fin m := ⟨0, by omega⟩
  let f1 : Fin m := ⟨1, by omega⟩
  let f2 : Fin m := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  have h02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; simp [f0, f2] at this
  have h12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; simp [f1, f2] at this
  let c1 := ((Perm.allPerms m).filter (fun σ => decide (σ.toFun f0 = f0))).length
  let c2 := ((Perm.allPerms m).filter (fun σ => decide (σ.toFun f0 = f0 ∧ σ.toFun f1 = f1))).length
  -- m! = m * c1
  have hm_c1 : fact m = m * c1 := by
    have hpart := length_partition_by (Perm.allPerms m) (List.finRange m) (List.nodup_finRange m)
      (fun σ => σ.toFun f0) (fun _ _ => List.mem_finRange _)
    rw [Perm.allPerms_length] at hpart
    have hmap : (List.finRange m).map (fun b => ((Perm.allPerms m).filter (fun σ => decide (σ.toFun f0 = b))).length) =
        (List.finRange m).map (fun _ => c1) := by
      apply List.map_congr_left
      intro b _
      exact perms1_length_eq f0 f0 b f0
    rw [hmap, list_sum_const, List.length_finRange] at hpart
    exact hpart
  have hfact_m : fact m = m * fact (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rfl
  have hc1_eq : c1 = fact (m - 1) := by
    have : m * c1 = m * fact (m - 1) := hm_c1.symm.trans hfact_m
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  -- c1 = (m - 1) * c2
  have hc1_c2 : c1 = (m - 1) * c2 := by
    let l1 := (Perm.allPerms m).filter (fun σ => decide (σ.toFun f0 = f0))
    let lb := (List.finRange m).filter (fun j => decide (j ≠ f0))
    have hpart := length_partition_by l1 lb (nodup_filter _ (List.nodup_finRange m))
      (fun σ => σ.toFun f1) (fun σ hσ => by
        have h0 : σ.toFun f0 = f0 := of_decide_eq_true (List.mem_filter.mp hσ).2
        exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true fun h => h01 (σ.inj (h0.trans h.symm))⟩)
    have hmap : lb.map (fun j => (l1.filter (fun σ => decide (σ.toFun f1 = j))).length) =
        lb.map (fun _ => c2) := by
      apply List.map_congr_left
      intro j hj
      have hj0 : j ≠ f0 := of_decide_eq_true (List.mem_filter.mp hj).2
      have hfeq : l1.filter (fun σ => decide (σ.toFun f1 = j)) =
          (Perm.allPerms m).filter (fun σ => decide (σ.toFun f0 = f0 ∧ σ.toFun f1 = j)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro σ _; by_cases h1 : σ.toFun f0 = f0 <;> by_cases h2 : σ.toFun f1 = j <;> simp [h1, h2]
      rw [hfeq]
      exact perms2_length_eq h01 h01 hj0.symm h01
    rw [hmap, list_sum_const, length_finRange_filter_ne f0] at hpart
    exact hpart
  have hfact_m1 : fact (m - 1) = (m - 1) * ((m - 2) * fact (m - 3)) := by
    have h : m = (m - 3) + 3 := by omega
    conv => lhs; rw [h]
    conv => rhs; rw [h]
    simp [fact]
  have hc2_eq : c2 = (m - 2) * fact (m - 3) := by
    have : (m - 1) * c2 = (m - 1) * ((m - 2) * fact (m - 3)) := by
      rw [← hc1_c2, hc1_eq, hfact_m1]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  refine ⟨fun a b => (perms1_length_eq a f0 b f0).trans hc1_eq,
          fun a i b j hai hbj => (perms2_length_eq hai h01 hbj h01).trans hc2_eq, ?_⟩
  intro a i u b j v hai hau hiu hbj hbv hjv
  let l2 := (Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j))
  let lv := ((List.finRange m).filter (fun w => decide (w ≠ b))).filter (fun w => decide (w ≠ j))
  have hl2_len : l2.length = (m - 2) * fact (m - 3) :=
    (perms2_length_eq hai h01 hbj h01).trans hc2_eq
  let c3 := ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = v))).length
  have hpart := length_partition_by l2 lv (nodup_filter _ (nodup_filter _ (List.nodup_finRange m)))
    (fun σ => σ.toFun u) (fun σ hσ => by
      have ⟨h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp hσ).2
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,
        decide_eq_true fun h => hau (σ.inj (h1.trans h.symm))⟩,
        decide_eq_true fun h => hiu (σ.inj (h2.trans h.symm))⟩)
  have hmap : lv.map (fun w => (l2.filter (fun σ => decide (σ.toFun u = w))).length) =
      lv.map (fun _ => c3) := by
    apply List.map_congr_left
    intro w hw
    have hw1 := List.mem_filter.mp hw
    have hwj : w ≠ j := of_decide_eq_true hw1.2
    have hwb : w ≠ b := of_decide_eq_true (List.mem_filter.mp hw1.1).2
    have hfeq : l2.filter (fun σ => decide (σ.toFun u = w)) =
        (Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun u = w)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro σ _
      by_cases h1 : σ.toFun a = b <;> by_cases h2 : σ.toFun i = j <;> by_cases h3 : σ.toFun u = w <;>
        simp [h1, h2, h3]
    rw [hfeq]
    exact perms3_length_swap_v hwb hwj hbv.symm hjv.symm
  rw [hmap, list_sum_const, length_finRange_filter_ne2 hbj, hl2_len] at hpart
  exact (Nat.eq_of_mul_eq_mul_left (by omega) hpart).symm

theorem ofNat_fact_ne_zero {p k : Nat} (hp : IsPrime p) (hk : k < p) :
    (CRing.ofNat (fact k) : Fp p) ≠ CRing.zero := by
  induction k with
  | zero =>
    simp only [fact, CRing.ofNat, CRing.zero_add]
    exact Fp.one_ne_zero (by have := hp.1; omega)
  | succ k ih =>
    unfold fact
    rw [CRing.ofNat_mul]
    intro hz
    cases Fp.mul_eq_zero hp hz with
    | inl h1 =>
      rw [Fp.cring_ofNat_eq] at h1
      exact Fp.ofNat_ne_zero (by have := hp.1; omega) (Nat.zero_lt_succ k) hk h1
    | inr h2 => exact ih (by omega) h2

/-- Mignon–Ressayre basepoint `P_m` for `m ≥ 3`: `P_m(0,0) = 1 - m`, all other entries `1`. -/
def mrBasepoint (m p : Nat) : Matrix m (Fp p) :=
  fun i j => if i.val = 0 ∧ j.val = 0 then CRing.sub CRing.one (CRing.ofNat m) else CRing.one

/-- Basepoint non-degeneracy for all `m ≥ 3` and prime `p ≥ m`. -/
theorem basepoint_nondeg_ge3 {m p : Nat} (hp : IsPrime p) (hm : 3 ≤ m) (hmp : m ≤ p) :
    perm (mrBasepoint m p) = CRing.zero ∧
    ∀ U : Matrix m (Fp p),
      (∀ V : Matrix m (Fp p), hessianPerm (mrBasepoint m p) U V = CRing.zero) →
      ∀ i j : Fin m, U i j = CRing.zero := by
  have hp1 : 1 < p := by have := hp.1; omega
  let z0 : Fin m := ⟨0, by omega⟩
  have ⟨hc1, hc2, hc3⟩ := perms_counts_ge3 hm
  let P := mrBasepoint m p
  have hP_entry : ∀ i j : Fin m, P i j = if i = z0 ∧ j = z0 then CRing.sub CRing.one (CRing.ofNat m) else CRing.one := by
    intro i j
    unfold P mrBasepoint
    by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0
    · have hi : i = z0 := Fin.ext h1
      have hj : j = z0 := Fin.ext h2
      rw [hi, hj]; simp [z0]
    · have hj : j ≠ z0 := fun h => h2 (congrArg Fin.val h)
      simp [h1, h2, hj]
    · have hi : i ≠ z0 := fun h => h1 (congrArg Fin.val h)
      simp [h1, h2, hi]
    · have hi : i ≠ z0 := fun h => h1 (congrArg Fin.val h)
      simp [h1, h2, hi]
  -- Part 1: perm P = 0
  have hperm0 : perm P = CRing.zero := by
    unfold perm
    rw [sumList_partition_by (Perm.allPerms m) (List.finRange m) (List.nodup_finRange m)
      (fun σ => σ.toFun z0) (fun _ _ => List.mem_finRange _)]
    have hbucket : ∀ b : Fin m,
        CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun z0 = b))) (fun σ => prodTerm σ P) =
        CRing.mul (CRing.ofNat (fact (m - 1)))
          (if b = z0 then CRing.sub CRing.one (CRing.ofNat m) else CRing.one) := by
      intro b
      rw [CRing.sumList_congr (g := fun _ => if b = z0 then CRing.sub CRing.one (CRing.ofNat m) else CRing.one)]
      · rw [CRing.sumList_const, hc1 z0 b]
      · intro σ hσ
        have hσ0 : σ.toFun z0 = b := of_decide_eq_true (List.mem_filter.mp hσ).2
        unfold prodTerm
        rw [CRing.prodList_extract (List.nodup_finRange m) (List.mem_finRange z0)]
        have hrest : CRing.prodList ((List.finRange m).filter (fun k => decide (k ≠ z0)))
            (fun k => P k (σ.toFun k)) = CRing.one := by
          rw [CRing.prodList_congr (g := fun _ => CRing.one)]
          · exact CRing.prodList_one _
          · intro k hk
            have hkz : k ≠ z0 := of_decide_eq_true (List.mem_filter.mp hk).2
            rw [hP_entry]; simp [hkz]
        rw [hrest, CRing.mul_one, hσ0, hP_entry]
        simp
    rw [CRing.sumList_congr (fun b _ => hbucket b), CRing.sumList_mul_left]
    rw [CRing.sumList_filter_add (List.finRange m) (fun b => decide (b = z0))]
    have hbz : CRing.sumList ((List.finRange m).filter (fun b => decide (b = z0)))
        (fun b => if b = z0 then (CRing.sub CRing.one (CRing.ofNat m) : Fp p) else CRing.one) =
        CRing.sub CRing.one (CRing.ofNat m) := by
      rw [CRing.sumList_congr (g := fun _ => CRing.sub CRing.one (CRing.ofNat m))]
      · rw [CRing.sumList_const]
        have hlen1 : ((List.finRange m).filter (fun b => decide (b = z0))).length = 1 := by
          have hs := filter_compl_length (fun b : Fin m => decide (b = z0)) (List.finRange m)
          have hfeq : (List.finRange m).filter (fun x => !decide (x = z0)) =
              (List.finRange m).filter (fun x => decide (x ≠ z0)) := by
            apply List.filter_congr; intro x _; by_cases h : x = z0 <;> simp [h]
          rw [hfeq, length_finRange_filter_ne z0, List.length_finRange] at hs
          omega
        rw [hlen1]; simp [CRing.ofNat, CRing.zero_add, CRing.one_mul]
      · intro b hb; simp [of_decide_eq_true (List.mem_filter.mp hb).2]
    have hbnz : CRing.sumList ((List.finRange m).filter (fun b => !decide (b = z0)))
        (fun b => if b = z0 then (CRing.sub CRing.one (CRing.ofNat m) : Fp p) else CRing.one) =
        CRing.ofNat (m - 1) := by
      have hfeq : (List.finRange m).filter (fun x => !decide (x = z0)) =
          (List.finRange m).filter (fun x => decide (x ≠ z0)) := by
        apply List.filter_congr; intro x _; by_cases h : x = z0 <;> simp [h]
      rw [hfeq]
      rw [CRing.sumList_congr (g := fun _ => CRing.one)]
      · rw [CRing.sumList_const, length_finRange_filter_ne z0, CRing.mul_one]
      · intro b hb
        have hne : b ≠ z0 := of_decide_eq_true (List.mem_filter.mp hb).2
        simp [hne]
    rw [hbz, hbnz]
    have hcancel : CRing.add (CRing.sub CRing.one (CRing.ofNat m)) (CRing.ofNat (m - 1) : Fp p) = CRing.zero := by
      have hm_eq : (CRing.ofNat m : Fp p) = CRing.add (CRing.ofNat (m - 1)) CRing.one := by
        have h : m = (m - 1) + 1 := by omega
        conv => lhs; rw [h]
        rfl
      unfold CRing.sub
      rw [CRing.add_comm (CRing.add CRing.one (CRing.neg (CRing.ofNat m))),
          ← CRing.add_assoc, CRing.add_comm (CRing.ofNat (m - 1)) CRing.one,
          CRing.add_comm CRing.one (CRing.ofNat (m - 1)), ← hm_eq, CRing.add_right_neg]
    rw [hcancel, CRing.mul_zero]
  refine ⟨hperm0, ?_⟩
  -- Part 2: Non-degeneracy of Hessian at P
  intro U hU
  let c3 : Fp p := CRing.ofNat (fact (m - 3))
  let fm2 : Fp p := CRing.ofNat (m - 2)
  let fm1 : Fp p := CRing.ofNat (m - 1)
  let f2 : Fp p := CRing.ofNat 2
  have hc3_nz : c3 ≠ CRing.zero := ofNat_fact_ne_zero hp (by omega)
  have hfm2_nz : fm2 ≠ CRing.zero := by
    unfold fm2; rw [Fp.cring_ofNat_eq]; exact Fp.ofNat_ne_zero hp1 (by omega) (by omega)
  have hfm1_nz : fm1 ≠ CRing.zero := by
    unfold fm1; rw [Fp.cring_ofNat_eq]; exact Fp.ofNat_ne_zero hp1 (by omega) (by omega)
  have hf2_nz : f2 ≠ CRing.zero := by
    unfold f2; rw [Fp.cring_ofNat_eq]; exact Fp.ofNat_ne_zero hp1 (by omega) (by omega)
  -- Exact formula for the Hessian entry H(a, b; i, j) (for i ≠ a, j ≠ b)
  have hH_case1 : ∀ (a b i j : Fin m), i ≠ a → j ≠ b →
      (a = z0 ∨ i = z0 ∨ b = z0 ∨ j = z0) →
      CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)))
        (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
          (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k))) =
      CRing.mul c3 fm2 := by
    intro a b i j hia hjb hzero
    rw [CRing.sumList_congr (g := fun _ => CRing.one)]
    · rw [CRing.sumList_const, hc2 a i b j hia.symm hjb.symm, CRing.mul_one, CRing.ofNat_mul, CRing.mul_comm]
    · intro σ hσ
      have ⟨hab, hij⟩ := of_decide_eq_true (List.mem_filter.mp hσ).2
      rw [CRing.prodList_congr (g := fun _ => CRing.one)]
      · exact CRing.prodList_one _
      · intro k hk
        have hk1 := List.mem_filter.mp hk
        have hki : k ≠ i := of_decide_eq_true hk1.2
        have hka : k ≠ a := of_decide_eq_true (List.mem_filter.mp hk1.1).2
        rw [hP_entry]
        have hnot00 : ¬ (k = z0 ∧ σ.toFun k = z0) := by
          rintro ⟨hkz, hskz⟩
          rcases hzero with rfl | rfl | rfl | rfl
          · exact hka hkz
          · exact hki hkz
          · exact hka (σ.inj (hskz.trans hab.symm))
          · exact hki (σ.inj (hskz.trans hij.symm))
        simp [hnot00]
  have hH_case2 : ∀ (a b i j : Fin m), i ≠ a → j ≠ b →
      a ≠ z0 → i ≠ z0 → b ≠ z0 → j ≠ z0 →
      CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)))
        (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
          (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k))) =
      CRing.mul c3 (CRing.neg f2) := by
    intro a b i j hia hjb haz hiz hbz hjz
    let l2 := (Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j))
    let lv := ((List.finRange m).filter (fun w => decide (w ≠ b))).filter (fun w => decide (w ≠ j))
    rw [sumList_partition_by l2 lv (nodup_filter _ (nodup_filter _ (List.nodup_finRange m)))
      (fun σ => σ.toFun z0) (fun σ hσ => by
        have ⟨h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp hσ).2
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,
          decide_eq_true fun h => haz (σ.inj (h1.trans h.symm))⟩,
          decide_eq_true fun h => hiz (σ.inj (h2.trans h.symm))⟩)]
    have hbucket : ∀ w ∈ lv,
        CRing.sumList (l2.filter (fun σ => decide (σ.toFun z0 = w)))
          (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
            (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k))) =
        CRing.mul c3 (if w = z0 then CRing.sub CRing.one (CRing.ofNat m) else CRing.one) := by
      intro w hw
      have hw1 := List.mem_filter.mp hw
      have hwj : w ≠ j := of_decide_eq_true hw1.2
      have hwb : w ≠ b := of_decide_eq_true (List.mem_filter.mp hw1.1).2
      have hfeq : l2.filter (fun σ => decide (σ.toFun z0 = w)) =
          (Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j ∧ σ.toFun z0 = w)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro σ _
        by_cases h1 : σ.toFun a = b <;> by_cases h2 : σ.toFun i = j <;> by_cases h3 : σ.toFun z0 = w <;>
          simp [h1, h2, h3]
      rw [hfeq]
      rw [CRing.sumList_congr (g := fun _ => if w = z0 then CRing.sub CRing.one (CRing.ofNat m) else CRing.one)]
      · rw [CRing.sumList_const, hc3 a i z0 b j w hia.symm haz hiz hjb.symm hwb.symm hwj.symm]
      · intro σ hσ
        have ⟨_, _, hσ0⟩ := of_decide_eq_true (List.mem_filter.mp hσ).2
        let rem := ((List.finRange m).filter (fun k => decide (k ≠ a))).filter (fun k => decide (k ≠ i))
        have hz_rem : z0 ∈ rem := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange z0,
          decide_eq_true haz.symm⟩, decide_eq_true hiz.symm⟩
        rw [CRing.prodList_extract (nodup_filter _ (nodup_filter _ (List.nodup_finRange m))) hz_rem]
        have hrest : CRing.prodList (rem.filter (fun k => decide (k ≠ z0))) (fun k => P k (σ.toFun k)) = CRing.one := by
          rw [CRing.prodList_congr (g := fun _ => CRing.one)]
          · exact CRing.prodList_one _
          · intro k hk
            have hkz : k ≠ z0 := of_decide_eq_true (List.mem_filter.mp hk).2
            rw [hP_entry]; simp [hkz]
        rw [hrest, CRing.mul_one, hσ0, hP_entry]
        simp
    rw [CRing.sumList_congr hbucket, CRing.sumList_mul_left]
    congr 1
    have hz_lv : z0 ∈ lv := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange z0,
      decide_eq_true hbz.symm⟩, decide_eq_true hjz.symm⟩
    rw [CRing.sumList_filter_add lv (fun w => decide (w = z0))]
    have hlv_nd : lv.Nodup := nodup_filter _ (nodup_filter _ (List.nodup_finRange m))
    have h1 : (lv.filter (fun w => decide (w = z0))).length = 1 := by
      have haux : ∀ (l : List (Fin m)), l.Nodup → z0 ∈ l → (l.filter (fun w => decide (w = z0))).length = 1 := by
        intro l hnd hz
        induction l with
        | nil => cases hz
        | cons x xs ih =>
          have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
          rw [List.filter_cons]
          by_cases hxz : x = z0
          · subst hxz
            simp only [decide_true, ↓reduceIte, List.length_cons]
            have hnil : xs.filter (fun y => decide (y = z0)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy hdec; exact hxnot (of_decide_eq_true hdec ▸ hy)
            rw [hnil]; rfl
          · have hzx : z0 ∈ xs := by
              cases List.mem_cons.mp hz with
              | inl h => exact absurd h.symm hxz
              | inr h => exact h
            simp [hxz, ih hxs hzx]
      exact haux lv hlv_nd hz_lv
    have h2 : (lv.filter (fun w => !decide (w = z0))).length = m - 3 := by
      have hs := filter_compl_length (fun w : Fin m => decide (w = z0)) lv
      rw [h1, length_finRange_filter_ne2 hjb.symm] at hs
      omega
    have hsum1 : CRing.sumList (lv.filter (fun w => decide (w = z0)))
        (fun w => if w = z0 then (CRing.sub CRing.one (CRing.ofNat m) : Fp p) else CRing.one) =
        CRing.sub CRing.one (CRing.ofNat m) := by
      rw [CRing.sumList_congr (g := fun _ => CRing.sub CRing.one (CRing.ofNat m))]
      · rw [CRing.sumList_const, h1]; simp [CRing.ofNat, CRing.zero_add, CRing.one_mul]
      · intro w hw; simp [of_decide_eq_true (List.mem_filter.mp hw).2]
    have hsum2 : CRing.sumList (lv.filter (fun w => !decide (w = z0)))
        (fun w => if w = z0 then (CRing.sub CRing.one (CRing.ofNat m) : Fp p) else CRing.one) =
        CRing.ofNat (m - 3) := by
      rw [CRing.sumList_congr (g := fun _ => CRing.one)]
      · rw [CRing.sumList_const, h2, CRing.mul_one]
      · intro w hw
        have hne : w ≠ z0 := fun he => by
          have := (List.mem_filter.mp hw).2
          rw [decide_eq_true he] at this; cases this
        simp [hne]
    rw [hsum1, hsum2]
    -- Show (1 - m) + (m - 3) = -2 in Fp p
    have hm_split : (CRing.ofNat m : Fp p) = CRing.add (CRing.add (CRing.ofNat (m - 3)) CRing.one) f2 := by
      have h : m = ((m - 3) + 1) + 2 := by omega
      conv => lhs; rw [h]
      rw [CRing.ofNat_add, CRing.ofNat_add]
      change CRing.add (CRing.add (CRing.ofNat (m - 3)) (CRing.add CRing.zero CRing.one)) f2 = _
      rw [CRing.zero_add]
    apply CRing.add_right_cancel (c := CRing.ofNat m)
    unfold CRing.sub
    rw [CRing.add_assoc CRing.one (CRing.neg (CRing.ofNat m)) (CRing.ofNat (m - 3)),
        CRing.add_comm (CRing.neg (CRing.ofNat m)) (CRing.ofNat (m - 3)),
        CRing.add_assoc, CRing.add_assoc, CRing.add_left_neg, CRing.add_zero]
    rw [hm_split, CRing.add_comm (CRing.neg f2), CRing.add_assoc,
        CRing.add_right_neg, CRing.add_zero, CRing.add_comm]
  -- Helper to extract one element from a nodup sumList
  have hsum_extract : ∀ {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
      {x : α} (hx : x ∈ l) (g : α → Fp p),
      CRing.sumList l g = CRing.add (g x) (CRing.sumList (l.filter (fun y => decide (y ≠ x))) g) := by
    intro α _ l hnd x hx g
    induction l with
    | nil => cases hx
    | cons a as ih =>
      have ⟨hanot, has⟩ := List.nodup_cons.mp hnd
      simp only [CRing.sumList_cons, List.filter_cons]
      by_cases hax : a = x
      · subst hax
        have hfilt : as.filter (fun y => decide (y ≠ a)) = as := by
          rw [List.filter_eq_self]
          intro y hy
          exact decide_eq_true (fun hya => hanot (hya ▸ hy))
        rw [hfilt]; simp
      · have hxas : x ∈ as := by
          cases List.mem_cons.mp hx with
          | inl h => exact absurd h.symm hax
          | inr h => exact h
        simp only [decide_eq_true hax, ↓reduceIte, CRing.sumList_cons]
        rw [ih has hxas, CRing.add_left_comm]
  let nz := (List.finRange m).filter (fun i => decide (i ≠ z0))
  have hnz_nd : nz.Nodup := nodup_filter _ (List.nodup_finRange m)
  have hnz_len : nz.length = m - 1 := length_finRange_filter_ne z0
  have hnz_mem : ∀ x : Fin m, x ≠ z0 → x ∈ nz := fun x hx =>
    List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
  have hfilter_comm : ∀ (a : Fin m),
      ((List.finRange m).filter (fun x => decide (x ≠ a))).filter (fun x => decide (x ≠ z0)) =
      nz.filter (fun x => decide (x ≠ a)) := by
    intro a
    unfold nz
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : x = a <;> by_cases h2 : x = z0 <;> simp [h1, h2]
  have hsum_ne_split : ∀ (a : Fin m) (haz : a ≠ z0) (g : Fin m → Fp p),
      CRing.sumList ((List.finRange m).filter (fun x => decide (x ≠ a))) g =
      CRing.add (g z0) (CRing.sub (CRing.sumList nz g) (g a)) := by
    intro a haz g
    have hz_in : z0 ∈ (List.finRange m).filter (fun x => decide (x ≠ a)) :=
      List.mem_filter.mpr ⟨List.mem_finRange z0, decide_eq_true haz.symm⟩
    rw [hsum_extract (nodup_filter _ (List.nodup_finRange m)) hz_in g, hfilter_comm a]
    congr 1
    have ha_in : a ∈ nz := hnz_mem a haz
    have hex := hsum_extract hnz_nd ha_in g
    rw [hex, CRing.add_comm (g a), CRing.add_sub_cancel]
  have hsum_nz_without : ∀ (a : Fin m) (haz : a ≠ z0) (g : Fin m → Fp p),
      CRing.sumList (nz.filter (fun x => decide (x ≠ a))) g = CRing.sub (CRing.sumList nz g) (g a) := by
    intro a haz g
    have hex := hsum_extract hnz_nd (hnz_mem a haz) g
    rw [hex, CRing.add_comm (g a), CRing.add_sub_cancel]
  -- Cancel a nonzero scalar factor in Fp p
  have hcancel_nz : ∀ {s x : Fp p}, s ≠ CRing.zero → CRing.mul s x = CRing.zero → x = CRing.zero := by
    intro s x hs hmul
    cases Fp.mul_eq_zero hp hmul with
    | inl h => exact absurd h hs
    | inr h => exact h
  -- Define block sums
  let R (i : Fin m) : Fp p := CRing.sumList nz (fun j => U i j)
  let C (j : Fin m) : Fp p := CRing.sumList nz (fun i => U i j)
  let S_tot : Fp p := CRing.sumList nz (fun i => R i)
  let r0 : Fp p := CRing.sumList nz (fun j => U z0 j)
  let c0 : Fp p := CRing.sumList nz (fun i => U i z0)
  have hS_eq_C : S_tot = CRing.sumList nz (fun j => C j) := CRing.sumList_swap nz nz U
  -- Step 1: (a, b) = (0, 0) => S_tot = 0
  have hS_zero : S_tot = CRing.zero := by
    have h00 := hU (elemMat z0 z0)
    rw [hessianPerm_elemMat] at h00
    have hrew : CRing.sumList nz (fun i =>
        CRing.sumList nz (fun j =>
          CRing.mul (U i j)
            (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun z0 = z0 ∧ σ.toFun i = j)))
              (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ z0))).filter
                (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k)))))) =
        CRing.mul (CRing.mul c3 fm2) S_tot := by
      rw [← CRing.sumList_mul_left]
      apply CRing.sumList_congr
      intro i hi
      have hiz : i ≠ z0 := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [← CRing.sumList_mul_left]
      apply CRing.sumList_congr
      intro j hj
      have hjz : j ≠ z0 := of_decide_eq_true (List.mem_filter.mp hj).2
      rw [hH_case1 z0 z0 i j hiz hjz (Or.inl rfl), CRing.mul_comm]
    change CRing.sumList nz _ = CRing.zero at h00
    rw [hrew] at h00
    exact hcancel_nz hfm2_nz (hcancel_nz hc3_nz (by rw [← CRing.mul_assoc]; exact h00))
  -- Step 2: (a, b) = (0, b) for b ≠ 0 => C b = c0, then sum over b => c0 = 0 and C b = 0
  have hCb_eq_c0 : ∀ b : Fin m, b ≠ z0 → C b = c0 := by
    intro b hbz
    have h0b := hU (elemMat z0 b)
    rw [hessianPerm_elemMat] at h0b
    have hrew : CRing.sumList nz (fun i =>
        CRing.sumList ((List.finRange m).filter (fun j => decide (j ≠ b))) (fun j =>
          CRing.mul (U i j)
            (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun z0 = b ∧ σ.toFun i = j)))
              (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ z0))).filter
                (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k)))))) =
        CRing.mul (CRing.mul c3 fm2) (CRing.add c0 (CRing.sub S_tot (C b))) := by
      rw [CRing.sumList_congr (g := fun i =>
          CRing.mul (CRing.mul c3 fm2) (CRing.add (U i z0) (CRing.sub (R i) (U i b))))]
      · rw [CRing.sumList_mul_left, CRing.sumList_add, CRing.sumList_sub]
      · intro i hi
        have hiz : i ≠ z0 := of_decide_eq_true (List.mem_filter.mp hi).2
        rw [CRing.sumList_congr (g := fun j => CRing.mul (CRing.mul c3 fm2) (U i j))]
        · rw [CRing.sumList_mul_left, hsum_ne_split b hbz (fun j => U i j)]
        · intro j hj
          have hjb : j ≠ b := of_decide_eq_true (List.mem_filter.mp hj).2
          rw [hH_case1 z0 b i j hiz hjb (Or.inl rfl), CRing.mul_comm]
    change CRing.sumList nz _ = CRing.zero at h0b
    rw [hrew] at h0b
    have hinner : CRing.add c0 (CRing.sub S_tot (C b)) = CRing.zero :=
      hcancel_nz hfm2_nz (hcancel_nz hc3_nz (by rw [← CRing.mul_assoc]; exact h0b))
    rw [hS_zero, CRing.zero_sub] at hinner
    exact (CRing.eq_of_sub_eq_zero hinner).symm
  have hc0_zero : c0 = CRing.zero := by
    have hsumC : CRing.sumList nz (fun b => C b) = CRing.mul fm1 c0 := by
      rw [CRing.sumList_congr (fun b hb => hCb_eq_c0 b (of_decide_eq_true (List.mem_filter.mp hb).2))]
      rw [CRing.sumList_const, hnz_len]
    rw [← hS_eq_C, hS_zero] at hsumC
    exact hcancel_nz hfm1_nz hsumC.symm
  have hCb_zero : ∀ b : Fin m, b ≠ z0 → C b = CRing.zero := fun b hbz =>
    (hCb_eq_c0 b hbz).trans hc0_zero
  -- Step 3: (a, b) = (a, 0) for a ≠ 0 => R a = r0, then sum over a => r0 = 0 and R a = 0
  have hRa_eq_r0 : ∀ a : Fin m, a ≠ z0 → R a = r0 := by
    intro a haz
    have ha0 := hU (elemMat a z0)
    rw [hessianPerm_elemMat] at ha0
    have hrew : CRing.sumList ((List.finRange m).filter (fun i => decide (i ≠ a))) (fun i =>
        CRing.sumList nz (fun j =>
          CRing.mul (U i j)
            (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = z0 ∧ σ.toFun i = j)))
              (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
                (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k)))))) =
        CRing.mul (CRing.mul c3 fm2) (CRing.add r0 (CRing.sub S_tot (R a))) := by
      rw [CRing.sumList_congr (g := fun i => CRing.mul (CRing.mul c3 fm2) (R i))]
      · rw [CRing.sumList_mul_left, hsum_ne_split a haz R]
      · intro i hi
        have hia : i ≠ a := of_decide_eq_true (List.mem_filter.mp hi).2
        rw [CRing.sumList_congr (g := fun j => CRing.mul (CRing.mul c3 fm2) (U i j))]
        · rw [CRing.sumList_mul_left]
        · intro j hj
          have hjz : j ≠ z0 := of_decide_eq_true (List.mem_filter.mp hj).2
          rw [hH_case1 a z0 i j hia hjz (Or.inr (Or.inr (Or.inl rfl))), CRing.mul_comm]
    change CRing.sumList ((List.finRange m).filter (fun i => decide (i ≠ a))) _ = CRing.zero at ha0
    rw [hrew] at ha0
    have hinner : CRing.add r0 (CRing.sub S_tot (R a)) = CRing.zero :=
      hcancel_nz hfm2_nz (hcancel_nz hc3_nz (by rw [← CRing.mul_assoc]; exact ha0))
    rw [hS_zero, CRing.zero_sub] at hinner
    exact (CRing.eq_of_sub_eq_zero hinner).symm
  have hr0_zero : r0 = CRing.zero := by
    have hsumR : S_tot = CRing.mul fm1 r0 := by
      unfold S_tot
      rw [CRing.sumList_congr (fun a ha => hRa_eq_r0 a (of_decide_eq_true (List.mem_filter.mp ha).2))]
      rw [CRing.sumList_const, hnz_len]
    rw [hS_zero] at hsumR
    exact hcancel_nz hfm1_nz hsumR.symm
  have hRa_zero : ∀ a : Fin m, a ≠ z0 → R a = CRing.zero := fun a haz =>
    (hRa_eq_r0 a haz).trans hr0_zero
  -- Step 4: (a, b) with a ≠ 0, b ≠ 0 => (m - 2) * (U 0 0 - U 0 b - U a 0) - 2 * U a b = 0
  have hstar : ∀ a b : Fin m, a ≠ z0 → b ≠ z0 →
      CRing.sub (CRing.mul fm2 (CRing.sub (CRing.sub (U z0 z0) (U z0 b)) (U a z0)))
                (CRing.mul f2 (U a b)) = CRing.zero := by
    intro a b haz hbz
    have hab := hU (elemMat a b)
    rw [hessianPerm_elemMat] at hab
    -- Split outer sum over i ≠ a into i = z0 and i ∈ nz.filter (· ≠ a)
    have hz_in_a : z0 ∈ (List.finRange m).filter (fun i => decide (i ≠ a)) :=
      List.mem_filter.mpr ⟨List.mem_finRange z0, decide_eq_true haz.symm⟩
    rw [hsum_extract (nodup_filter _ (List.nodup_finRange m)) hz_in_a, hfilter_comm a] at hab
    -- Term i = z0: all j ≠ b are Case 1, giving c3 * fm2 * (U 0 0 + r0 - U 0 b) = c3 * fm2 * (U 0 0 - U 0 b)
    have hterm_i0 : CRing.sumList ((List.finRange m).filter (fun j => decide (j ≠ b))) (fun j =>
        CRing.mul (U z0 j)
          (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun z0 = j)))
            (fun σ => CRing.prodList (nz.filter (fun k => decide (k ≠ a))) (fun k => P k (σ.toFun k))))) =
        CRing.mul c3 (CRing.mul fm2 (CRing.sub (U z0 z0) (U z0 b))) := by
      rw [CRing.sumList_congr (g := fun j => CRing.mul (CRing.mul c3 fm2) (U z0 j))]
      · rw [CRing.sumList_mul_left, hsum_ne_split b hbz (fun j => U z0 j)]
        change CRing.mul (CRing.mul c3 fm2) (CRing.add (U z0 z0) (CRing.sub r0 (U z0 b))) = _
        rw [hr0_zero, CRing.zero_sub, CRing.mul_assoc]
        rfl
      · intro j hj
        have hjb : j ≠ b := of_decide_eq_true (List.mem_filter.mp hj).2
        rw [← hfilter_comm a, hH_case1 a b z0 j haz.symm hjb (Or.inr (Or.inl rfl)), CRing.mul_comm]
    -- Term i ∈ nz.filter (· ≠ a): split inner sum over j ≠ b into j = z0 (Case 1) and j ∈ nz.filter (· ≠ b) (Case 2)
    have hterm_inz : CRing.sumList (nz.filter (fun i => decide (i ≠ a))) (fun i =>
        CRing.sumList ((List.finRange m).filter (fun j => decide (j ≠ b))) (fun j =>
          CRing.mul (U i j)
            (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)))
              (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
                (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k)))))) =
        CRing.mul c3 (CRing.sub (CRing.mul fm2 (CRing.neg (U a z0))) (CRing.mul f2 (U a b))) := by
      have heach : ∀ i ∈ nz.filter (fun x => decide (x ≠ a)),
          CRing.sumList ((List.finRange m).filter (fun j => decide (j ≠ b))) (fun j =>
            CRing.mul (U i j)
              (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)))
                (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
                  (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k))))) =
          CRing.mul c3 (CRing.add (CRing.mul fm2 (U i z0))
            (CRing.mul (CRing.neg f2) (CRing.sub (R i) (U i b)))) := by
        intro i hi
        have hi1 := List.mem_filter.mp hi
        have hia : i ≠ a := of_decide_eq_true hi1.2
        have hiz : i ≠ z0 := of_decide_eq_true (List.mem_filter.mp hi1.1).2
        have hz_in_b : z0 ∈ (List.finRange m).filter (fun j => decide (j ≠ b)) :=
          List.mem_filter.mpr ⟨List.mem_finRange z0, decide_eq_true hbz.symm⟩
        rw [hsum_extract (nodup_filter _ (List.nodup_finRange m)) hz_in_b, hfilter_comm b]
        rw [hH_case1 a b i z0 hia hbz.symm (Or.inr (Or.inr (Or.inr rfl)))]
        have hj2 : CRing.sumList (nz.filter (fun j => decide (j ≠ b))) (fun j =>
            CRing.mul (U i j)
              (CRing.sumList ((Perm.allPerms m).filter (fun σ => decide (σ.toFun a = b ∧ σ.toFun i = j)))
                (fun σ => CRing.prodList (((List.finRange m).filter (fun k => decide (k ≠ a))).filter
                  (fun k => decide (k ≠ i))) (fun k => P k (σ.toFun k))))) =
            CRing.mul c3 (CRing.mul (CRing.neg f2) (CRing.sub (R i) (U i b))) := by
          rw [CRing.sumList_congr (g := fun j => CRing.mul (CRing.mul c3 (CRing.neg f2)) (U i j))]
          · rw [CRing.sumList_mul_left, hsum_nz_without b hbz (fun j => U i j), CRing.mul_assoc]
          · intro j hj
            have hj1 := List.mem_filter.mp hj
            have hjb : j ≠ b := of_decide_eq_true hj1.2
            have hjz : j ≠ z0 := of_decide_eq_true (List.mem_filter.mp hj1.1).2
            rw [hH_case2 a b i j hia hjb haz hiz hbz hjz, CRing.mul_comm]
        rw [hj2, CRing.mul_comm (U i z0) (CRing.mul c3 fm2), CRing.mul_assoc c3 fm2, ← CRing.left_distrib]
      rw [CRing.sumList_congr heach, CRing.sumList_mul_left]
      congr 1
      rw [CRing.sumList_add, CRing.sumList_mul_left, CRing.sumList_mul_left]
      rw [hsum_nz_without a haz (fun i => U i z0), show CRing.sumList nz (fun i => U i z0) = c0 from rfl,
          hc0_zero, CRing.zero_sub]
      rw [CRing.sumList_sub, hsum_nz_without a haz R, show CRing.sumList nz R = S_tot from rfl,
          hS_zero, hRa_zero a haz, CRing.sub_self]
      rw [hsum_nz_without a haz (fun i => U i b), show CRing.sumList nz (fun i => U i b) = C b from rfl,
          hCb_zero b hbz, CRing.zero_sub, CRing.zero_sub, CRing.neg_neg]
      unfold CRing.sub
      rw [CRing.neg_mul]
    rw [hterm_i0, hterm_inz, ← CRing.left_distrib] at hab
    have hinner := hcancel_nz hc3_nz hab
    -- Simplify fm2 * (U 0 0 - U 0 b) + (fm2 * (- U a 0) - f2 * U a b) = 0
    have hreg : CRing.add (CRing.mul fm2 (CRing.sub (U z0 z0) (U z0 b)))
        (CRing.sub (CRing.mul fm2 (CRing.neg (U a z0))) (CRing.mul f2 (U a b))) =
        CRing.sub (CRing.mul fm2 (CRing.sub (CRing.sub (U z0 z0) (U z0 b)) (U a z0)))
          (CRing.mul f2 (U a b)) := by
      unfold CRing.sub
      rw [← CRing.add_assoc, ← CRing.left_distrib]
    rw [← hreg]
    exact hinner
  -- Step 5: Sum hstar over b ∈ nz => U a 0 = U 0 0 for all a ≠ 0
  have hUa0_eq : ∀ a : Fin m, a ≠ z0 → U a z0 = U z0 z0 := by
    intro a haz
    have hsum : CRing.sumList nz (fun b =>
        CRing.sub (CRing.mul fm2 (CRing.sub (CRing.sub (U z0 z0) (U z0 b)) (U a z0)))
          (CRing.mul f2 (U a b))) = CRing.zero := by
      rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
      · exact CRing.sumList_zero _
      · intro b hb; exact hstar a b haz (of_decide_eq_true (List.mem_filter.mp hb).2)
    rw [CRing.sumList_sub, CRing.sumList_mul_left, CRing.sumList_mul_left,
        show CRing.sumList nz (fun b => U a b) = R a from rfl, hRa_zero a haz,
        CRing.mul_zero, CRing.sub_zero] at hsum
    rw [CRing.sumList_sub, CRing.sumList_sub, CRing.sumList_const, CRing.sumList_const,
        hnz_len, show CRing.sumList nz (fun b => U z0 b) = r0 from rfl, hr0_zero,
        CRing.sub_zero, ← CRing.mul_sub] at hsum
    have h1 := hcancel_nz hfm1_nz (hcancel_nz hfm2_nz hsum)
    exact (CRing.eq_of_sub_eq_zero h1).symm
  -- Step 6: Sum Step 5 over a ∈ nz => U 0 0 = 0 and U a 0 = 0 for all a ≠ 0
  have hU00_zero : U z0 z0 = CRing.zero := by
    have hsum : c0 = CRing.mul fm1 (U z0 z0) := by
      unfold c0
      rw [CRing.sumList_congr (fun a ha => hUa0_eq a (of_decide_eq_true (List.mem_filter.mp ha).2))]
      rw [CRing.sumList_const, hnz_len]
    rw [hc0_zero] at hsum
    exact hcancel_nz hfm1_nz hsum.symm
  have hUa0_zero : ∀ a : Fin m, a ≠ z0 → U a z0 = CRing.zero := fun a haz =>
    (hUa0_eq a haz).trans hU00_zero
  -- Step 7: Sum hstar over a ∈ nz => U 0 b = 0 for all b ≠ 0
  have hU0b_zero : ∀ b : Fin m, b ≠ z0 → U z0 b = CRing.zero := by
    intro b hbz
    have hsum : CRing.sumList nz (fun a =>
        CRing.sub (CRing.mul fm2 (CRing.sub (CRing.sub (U z0 z0) (U z0 b)) (U a z0)))
          (CRing.mul f2 (U a b))) = CRing.zero := by
      rw [CRing.sumList_congr (g := fun _ => CRing.zero)]
      · exact CRing.sumList_zero _
      · intro a ha; exact hstar a b (of_decide_eq_true (List.mem_filter.mp ha).2) hbz
    rw [CRing.sumList_sub, CRing.sumList_mul_left, CRing.sumList_mul_left,
        show CRing.sumList nz (fun a => U a b) = C b from rfl, hCb_zero b hbz,
        CRing.mul_zero, CRing.sub_zero] at hsum
    rw [CRing.sumList_sub, CRing.sumList_sub, CRing.sumList_const, CRing.sumList_const,
        hnz_len, hU00_zero, CRing.mul_zero, CRing.zero_sub,
        show CRing.sumList nz (fun a => U a z0) = c0 from rfl, hc0_zero, CRing.sub_zero,
        CRing.mul_neg] at hsum
    have hpos : CRing.mul fm2 (CRing.mul fm1 (U z0 b)) = CRing.zero := by
      have := congrArg CRing.neg hsum
      simpa [CRing.neg_neg, CRing.neg_zero] using this
    exact hcancel_nz hfm1_nz (hcancel_nz hfm2_nz hpos)
  -- Step 8: Plug Steps 6 & 7 into hstar => U a b = 0 for all a ≠ 0, b ≠ 0
  have hUab_zero : ∀ a b : Fin m, a ≠ z0 → b ≠ z0 → U a b = CRing.zero := by
    intro a b haz hbz
    have hs := hstar a b haz hbz
    rw [hU00_zero, hU0b_zero b hbz, hUa0_zero a haz, CRing.sub_zero, CRing.sub_zero,
        CRing.mul_zero, CRing.zero_sub] at hs
    have hpos : CRing.mul f2 (U a b) = CRing.zero := by
      have := congrArg CRing.neg hs
      simpa [CRing.neg_neg, CRing.neg_zero] using this
    exact hcancel_nz hf2_nz hpos
  -- Combine all 4 quadrants!
  intro i j
  by_cases hi : i = z0
  · subst hi
    by_cases hj : j = z0
    · subst hj; exact hU00_zero
    · exact hU0b_zero j hj
  · by_cases hj : j = z0
    · subst hj; exact hUa0_zero i hi
    · exact hUab_zero i j hi hj

/-- Unified Mignon–Ressayre basepoint non-degeneracy for all `m ≥ 2` and prime `p ≥ m`. -/
theorem mignon_ressayre_basepoint_nondeg {m p : Nat} (hp : IsPrime p) (hm : 2 ≤ m) (hmp : m ≤ p) :
    ∃ P : Matrix m (Fp p),
      perm P = CRing.zero ∧
      ∀ U : Matrix m (Fp p),
        (∀ V : Matrix m (Fp p), hessianPerm P U V = CRing.zero) →
        ∀ i j : Fin m, U i j = CRing.zero := by
  by_cases hm2 : m = 2
  · subst hm2; exact basepoint_nondeg_2 p
  · exact ⟨mrBasepoint m p, basepoint_nondeg_ge3 hp (by omega) hmp⟩

/-! ## 6. Headline Theorems: Mignon–Ressayre Lower Bound & `dc(perm_m)` Certs -/

/-- **Mignon–Ressayre (2004) / Cai–Chen–Li (2010) Hessian-Rank Lower Bound**:
    For any prime `p`, `m ≥ 2`, `m ≤ p`, any affine determinantal representation
    of `perm_m` of size `n × n` over `Fp p` satisfies `m^2 ≤ 2n`. -/
theorem mignon_ressayre_hessian_lb {m n p : Nat} (hp : IsPrime p) (hm : 2 ≤ m) (hmp : m ≤ p)
    (hrep : HasDetRep m n p) : m * m ≤ 2 * n := by
  rcases hrep with ⟨L, hL⟩
  rcases mignon_ressayre_basepoint_nondeg hp hm hmp with ⟨P, hpermP, hnondeg⟩
  have ⟨hdetA, hhess⟩ := isDetRep_hessian hL P
  rw [hpermP] at hdetA
  rcases hessianDet_factors_through_2n hp (evalRep L P) hdetA with ⟨T, hTsub, hTvan⟩
  by_cases hle : m * m ≤ 2 * n
  · exact hle
  · exfalso
    have hlt : 2 * n < m * m := by omega
    let unflat (v : Fin (m * m) → Fp p) : Matrix m (Fp p) :=
      fun i j => v ⟨i.val * m + j.val, by
        have hi : i.val + 1 ≤ m := i.isLt
        have h1 : (i.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi
        rw [Nat.succ_mul] at h1
        have hj := j.isLt
        omega⟩
    let f : (Fin (m * m) → Fp p) → (Fin (2 * n) → Fp p) := fun v => T (evalLin L (unflat v))
    have hfsub : ∀ u v k, f (fun idx => CRing.sub (u idx) (v idx)) k = CRing.sub (f u k) (f v k) := by
      intro u v k
      have hunf : unflat (fun idx => CRing.sub (u idx) (v idx)) = matSub (unflat u) (unflat v) := rfl
      unfold f
      rw [hunf, evalLin_sub, hTsub]
    rcases pigeonhole_fp_kernel (by have := hp.1; omega) hlt f hfsub with ⟨v, ⟨idx, hidx_nz⟩, hf0⟩
    have hvan : ∀ V : Matrix m (Fp p), hessianPerm P (unflat v) V = CRing.zero := by
      intro V
      rw [← hhess (unflat v) V]
      exact hTvan (evalLin L (unflat v)) hf0 (evalLin L V)
    have hall0 := hnondeg (unflat v) hvan
    have hm_pos : 0 < m := by omega
    have hdiv_lt : idx.val / m < m := Nat.div_lt_of_lt_mul idx.isLt
    have hmod_lt : idx.val % m < m := Nat.mod_lt idx.val hm_pos
    have hzero_ij := hall0 ⟨idx.val / m, hdiv_lt⟩ ⟨idx.val % m, hmod_lt⟩
    have hidx_eq : (⟨(idx.val / m) * m + idx.val % m, by
        have h1 : (idx.val / m + 1) * m ≤ m * m := Nat.mul_le_mul_right m hdiv_lt
        rw [Nat.succ_mul] at h1
        omega⟩ : Fin (m * m)) = idx := by
      apply Fin.ext
      change (idx.val / m) * m + idx.val % m = idx.val
      rw [Nat.mul_comm, Nat.div_add_mod]
    change v ⟨(idx.val / m) * m + idx.val % m, _⟩ = CRing.zero at hzero_ij
    rw [hidx_eq] at hzero_ij
    exact hidx_nz hzero_ij

theorem mignon_ressayre_hessian_lb_ceil {m n p : Nat} (hp : IsPrime p) (hm : 2 ≤ m) (hmp : m ≤ p)
    (hrep : HasDetRep m n p) : (m * m + 1) / 2 ≤ n := by
  have h := mignon_ressayre_hessian_lb hp hm hmp hrep
  omega

/-- Lower bound `dc(perm_2) ≥ 2` for every prime `p`. -/
theorem dc_perm_2_ge_2 {p : Nat} (hp : IsPrime p) : DcGe 2 2 p := by
  intro n hrep
  have h := mignon_ressayre_hessian_lb hp (by omega) hp.two_le hrep
  omega

/-- Exact determinantal complexity `dc(perm_2) = 2` for every prime `p`. -/
theorem dc_perm_2_eq_2 {p : Nat} (hp : IsPrime p) : DcEq 2 2 p :=
  ⟨dc_perm_2_le_2 p, dc_perm_2_ge_2 hp⟩

theorem dc_perm_2_eq_2_p5 : DcEq 2 2 5 :=
  dc_perm_2_eq_2 (by decide)

/-- Lower bound `dc(perm_3) ≥ 5` for every prime `p ≥ 3` (hence all `p ≥ 5`). -/
theorem dc_perm_3_ge_5 {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) : DcGe 3 5 p := by
  intro n hrep
  have h := mignon_ressayre_hessian_lb hp (by omega) hp3 hrep
  omega

/-- Two-sided certified bounds `5 ≤ dc(perm_3) ≤ 7` for every prime `p ≥ 3`. -/
theorem dc_perm_3_bounds {p : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) :
    DcGe 3 5 p ∧ DcLe 3 7 p :=
  ⟨dc_perm_3_ge_5 hp hp3, dc_perm_3_le_7 p⟩

theorem dc_perm_3_bounds_p5 : DcGe 3 5 5 ∧ DcLe 3 7 5 :=
  dc_perm_3_bounds (by decide) (by omega)

/-- Lower bound `dc(perm_4) ≥ 8` for every prime `p ≥ 5`. -/
theorem dc_perm_4_ge_8 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) : DcGe 4 8 p := by
  intro n hrep
  have h := mignon_ressayre_hessian_lb hp (by omega) (by omega) hrep
  omega

/-- Two-sided certified bounds `8 ≤ dc(perm_4) ≤ 15` for every prime `p ≥ 5`. -/
theorem dc_perm_4_bounds {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    DcGe 4 8 p ∧ DcLe 4 15 p :=
  ⟨dc_perm_4_ge_8 hp hp5, dc_perm_4_le_15 p⟩

theorem dc_perm_4_bounds_p5 : DcGe 4 8 5 ∧ DcLe 4 15 5 :=
  dc_perm_4_bounds (by decide) (by omega)

theorem dc_perm_4_bounds_p7 : DcGe 4 8 7 ∧ DcLe 4 15 7 :=
  dc_perm_4_bounds (by decide) (by omega)

theorem dc_perm_4_bounds_p101 : DcGe 4 8 101 ∧ DcLe 4 15 101 :=
  dc_perm_4_bounds (by decide) (by omega)

end GalaxyVpVnp
