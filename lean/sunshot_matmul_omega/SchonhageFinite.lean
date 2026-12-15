import BorderRank

/-!
# Finite Algebraic Backbone of Schönhage's Asymptotic Sum Inequality

Pure `Init`/`Std` Lean 4.36.0 formalization (ZERO Mathlib) of:
1. Explicit `Fin` index bijections (`FinEquiv`, `finSplit`, `finPair`, `finTransposeEquiv`)
   and 3-tensor isomorphism (`TensorIso`), with border-rank invariance (`borderRank_of_iso`).
2. Tensor Kronecker product (`tensorProd`) and tensor powers (`tensorPow`), with:
   - `borderRank_tensorProd_le`: $\underline{R}(T_1 \otimes T_2) \le \underline{R}(T_1)\,\underline{R}(T_2)$,
   - `borderRank_tensorPow_le`: $\underline{R}(T^{\otimes k}) \le \underline{R}(T)^k$.
3. Direct-sum subadditivity (`borderRank_directSum_le`) via degree lifting (`degLiftTo`),
   plus explicit distributivity isomorphisms (`tensorProd_directSum_left_iso`,
   `tensorProd_directSum_right_iso`).
4. Matrix-multiplication Kronecker isomorphism (`matmul_tensorProd_iso`):
   $\langle m_1, n_1, p_1 \rangle \otimes \langle m_2, n_2, p_2 \rangle \simeq \langle m_1 m_2, n_1 n_2, p_1 p_2 \rangle$,
   yielding Strassen's $2^k \times 2^k$ matrix-multiplication bound (`strassen_matmul_pow_le`).
5. Exact finite Schönhage power corollaries (`schonhage_414_191_pow_le`, $k = 2, 3, 4$,
   explicit $k = 2$ monomial expansion `schonhage_square_expansion_iso`), binomial volume
   dominance (`schonhage_binomial_volume_gt_rank`), and exact pure-`Nat` $\tau$-comparison
   witnesses certifying $\omega_{\text{Schönhage}} < 255 / 100 = 2.55 < \log_2 7 < 3$.
-/

namespace SunshotOmega

/-! ## 1. Finite Index Bijections & Tensor Isomorphisms -/

/-- Explicit bijection between `Fin n` and `Fin m`. -/
structure FinEquiv (n m : Nat) where
  toFun : Fin n → Fin m
  invFun : Fin m → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def FinEquiv.refl (n : Nat) : FinEquiv n n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def FinEquiv.symm {n m : Nat} (e : FinEquiv n m) : FinEquiv m n where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def FinEquiv.trans {n m k : Nat} (e1 : FinEquiv n m) (e2 : FinEquiv m k) : FinEquiv n k where
  toFun x := e2.toFun (e1.toFun x)
  invFun z := e1.invFun (e2.invFun z)
  left_inv x := by simp [e2.left_inv, e1.left_inv]
  right_inv z := by simp [e1.right_inv, e2.right_inv]

/-- Row-major split `Fin (a * b) → Fin a × Fin b`. -/
def finSplit {a b : Nat} (x : Fin (a * b)) : Fin a × Fin b :=
  have hpos : 0 < b := by
    cases b with
    | zero =>
      have : x.val < 0 := by simpa using x.isLt
      exact absurd this (Nat.not_lt_zero _)
    | succ b' => exact Nat.succ_pos b'
  have h1 : x.val / b < a :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm a b))
  have h2 : x.val % b < b := Nat.mod_lt x.val hpos
  (⟨x.val / b, h1⟩, ⟨x.val % b, h2⟩)

/-- Row-major pairing `Fin a × Fin b → Fin (a * b)`. -/
def finPair {a b : Nat} (p : Fin a × Fin b) : Fin (a * b) :=
  have hlt : p.1.val * b + p.2.val < a * b := by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    have h3 : (p.1.val + 1) * b = p.1.val * b + b := by rw [Nat.add_mul, Nat.one_mul]
    have h4 : p.2.val < b := p.2.isLt
    omega
  ⟨p.1.val * b + p.2.val, hlt⟩

theorem finSplit_finPair {a b : Nat} (p : Fin a × Fin b) :
    finSplit (finPair p) = p := by
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  unfold finSplit finPair
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    rw [Nat.mul_comm i b, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
  · apply Fin.ext
    dsimp only
    rw [Nat.mul_comm i b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem finPair_finSplit {a b : Nat} (x : Fin (a * b)) :
    finPair (finSplit x) = x := by
  unfold finSplit finPair
  apply Fin.ext
  dsimp only
  rw [Nat.mul_comm (x.val / b) b, Nat.div_add_mod]

theorem finPair_eq_iff {a b : Nat} (p q : Fin a × Fin b) :
    finPair p = finPair q ↔ p = q := by
  constructor
  · intro h
    have := congrArg finSplit h
    simpa [finSplit_finPair] using this
  · intro h
    rw [h]

private def finSub {a b : Nat} (x : Fin (a + b)) (hx : ¬ x.val < a) : Fin b :=
  ⟨x.val - a, by have := x.isLt; omega⟩

private def finAddLeft {a b : Nat} (y : Fin b) : Fin (a + b) :=
  ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩

private theorem finSub_finAddLeft {a b : Nat} (y : Fin b) (h : ¬ (finAddLeft (a := a) y).val < a) :
    finSub (finAddLeft (a := a) y) h = y := by
  apply Fin.ext
  exact Nat.add_sub_cancel_left a y.val

private theorem finAddLeft_finSub {a b : Nat} (x : Fin (a + b)) (hx : ¬ x.val < a) :
    finAddLeft (finSub x hx) = x := by
  apply Fin.ext
  dsimp [finAddLeft, finSub]
  omega

private theorem prod_eta {α β : Type} (p : α × β) : (p.1, p.2) = p := rfl

/-- Explicit index transposition bijection `Fin ((a * b) * (c * d)) ≃ Fin ((a * c) * (b * d))`. -/
def finTransposeEquiv (a b c d : Nat) : FinEquiv ((a * b) * (c * d)) ((a * c) * (b * d)) where
  toFun x :=
    let (ab, cd) := finSplit x
    let (i1, j1) := finSplit ab
    let (i2, j2) := finSplit cd
    finPair (finPair (i1, i2), finPair (j1, j2))
  invFun y :=
    let (ac, bd) := finSplit y
    let (i1, i2) := finSplit ac
    let (j1, j2) := finSplit bd
    finPair (finPair (i1, j1), finPair (i2, j2))
  left_inv x := by
    simp only [finSplit_finPair, prod_eta, finPair_finSplit]
  right_inv y := by
    simp only [finSplit_finPair, prod_eta, finPair_finSplit]

/-- Explicit left distributivity bijection `Fin ((a1 + a2) * b) ≃ Fin (a1 * b + a2 * b)`. -/
def finDistLeftEquiv (a1 a2 b : Nat) : FinEquiv ((a1 + a2) * b) (a1 * b + a2 * b) where
  toFun x := ⟨x.val, by rw [← Nat.add_mul]; exact x.isLt⟩
  invFun y := ⟨y.val, by rw [Nat.add_mul]; exact y.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit right distributivity bijection `Fin (a * (b1 + b2)) ≃ Fin (a * b1 + a * b2)`. -/
def finDistRightEquiv (a b1 b2 : Nat) : FinEquiv (a * (b1 + b2)) (a * b1 + a * b2) where
  toFun x :=
    let p := finSplit x
    if hj : p.2.val < b1 then
      let q := finPair (p.1, ⟨p.2.val, hj⟩)
      ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
    else
      finAddLeft (finPair (p.1, finSub p.2 hj))
  invFun y :=
    if hy : y.val < a * b1 then
      let p := finSplit (a := a) (b := b1) ⟨y.val, hy⟩
      finPair (p.1, ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.le_add_right _ _)⟩)
    else
      let p := finSplit (a := a) (b := b2) (finSub y hy)
      finPair (p.1, finAddLeft p.2)
  left_inv x := by
    dsimp only
    by_cases hj : (finSplit x).2.val < b1
    · simp only [hj, ↓reduceDIte]
      have hlt : (finPair ((finSplit x).1, ⟨(finSplit x).2.val, hj⟩)).val < a * b1 :=
        (finPair ((finSplit x).1, ⟨(finSplit x).2.val, hj⟩)).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, finSplit_finPair]
      exact finPair_finSplit x
    · simp only [hj, ↓reduceDIte]
      have hge : ¬ (finAddLeft (a := a * b1) (finPair ((finSplit x).1, finSub (finSplit x).2 hj))).val < a * b1 := by
        dsimp [finAddLeft]; omega
      simp only [hge, ↓reduceDIte]
      rw [finSub_finAddLeft, finSplit_finPair, finAddLeft_finSub]
      exact finPair_finSplit x
  right_inv y := by
    dsimp only
    by_cases hy : y.val < a * b1
    · simp only [hy, ↓reduceDIte, finSplit_finPair]
      have hj : (finSplit (a := a) (b := b1) ⟨y.val, hy⟩).2.val < b1 :=
        (finSplit (a := a) (b := b1) ⟨y.val, hy⟩).2.isLt
      simp only [hj, ↓reduceDIte, Fin.eta, prod_eta, finPair_finSplit]
    · simp only [hy, ↓reduceDIte, finSplit_finPair]
      have hj : ¬ (finAddLeft (a := b1) (finSplit (a := a) (b := b2) (finSub y hy)).2).val < b1 := by
        dsimp [finAddLeft]; omega
      simp only [hj, ↓reduceDIte]
      rw [finSub_finAddLeft, prod_eta, finPair_finSplit, finAddLeft_finSub]

/-- Explicit 3-tensor isomorphism via coordinate bijections. -/
structure TensorIso {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : TensorF2 na1 nb1 nc1) (T2 : TensorF2 na2 nb2 nc2) where
  eqA : FinEquiv na1 na2
  eqB : FinEquiv nb1 nb2
  eqC : FinEquiv nc1 nc2
  map_eq : ∀ i j k, T2 (eqA.toFun i) (eqB.toFun j) (eqC.toFun k) = T1 i j k

def TensorIso.refl {na nb nc : Nat} (T : TensorF2 na nb nc) : TensorIso T T where
  eqA := FinEquiv.refl na
  eqB := FinEquiv.refl nb
  eqC := FinEquiv.refl nc
  map_eq _ _ _ := rfl

def TensorIso.symm {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2}
    (iso : TensorIso T1 T2) : TensorIso T2 T1 where
  eqA := iso.eqA.symm
  eqB := iso.eqB.symm
  eqC := iso.eqC.symm
  map_eq i j k := by
    have h := iso.map_eq (iso.eqA.invFun i) (iso.eqB.invFun j) (iso.eqC.invFun k)
    rw [iso.eqA.right_inv, iso.eqB.right_inv, iso.eqC.right_inv] at h
    exact h.symm

def TensorIso.trans {na1 nb1 nc1 na2 nb2 nc2 na3 nb3 nc3 : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2} {T3 : TensorF2 na3 nb3 nc3}
    (iso1 : TensorIso T1 T2) (iso2 : TensorIso T2 T3) : TensorIso T1 T3 where
  eqA := iso1.eqA.trans iso2.eqA
  eqB := iso1.eqB.trans iso2.eqB
  eqC := iso1.eqC.trans iso2.eqC
  map_eq i j k := by
    dsimp [FinEquiv.trans]
    rw [iso2.map_eq, iso1.map_eq]

/-- Border rank is invariant under 3-tensor coordinate isomorphism. -/
theorem borderRank_of_iso {na1 nb1 nc1 na2 nb2 nc2 r : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2}
    (iso : TensorIso T1 T2) (hT1 : HasBorderRankLe T1 r) :
    HasBorderRankLe T2 r := by
  rcases hT1 with ⟨h, D, hD⟩
  refine ⟨h, {
    u := fun t i => D.u t (iso.eqA.invFun i)
    v := fun t j => D.v t (iso.eqB.invFun j)
    w := fun t k => D.w t (iso.eqC.invFun k)
  }, ?_⟩
  intro i j k
  have hval := hD (iso.eqA.invFun i) (iso.eqB.invFun j) (iso.eqC.invFun k)
  have ht : T1 (iso.eqA.invFun i) (iso.eqB.invFun j) (iso.eqC.invFun k) = T2 i j k := by
    have hm := iso.map_eq (iso.eqA.invFun i) (iso.eqB.invFun j) (iso.eqC.invFun k)
    rw [iso.eqA.right_inv, iso.eqB.right_inv, iso.eqC.right_inv] at hm
    exact hm.symm
  rw [ht] at hval
  exact hval

/-- Disjoint sum of two `FinEquiv`s. -/
def finSumEquiv {a1 a2 a1' a2' : Nat} (e1 : FinEquiv a1 a1') (e2 : FinEquiv a2 a2') :
    FinEquiv (a1 + a2) (a1' + a2') where
  toFun x :=
    if hx : x.val < a1 then
      let y := e1.toFun ⟨x.val, hx⟩
      ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.le_add_right _ _)⟩
    else
      finAddLeft (e2.toFun (finSub x hx))
  invFun y :=
    if hy : y.val < a1' then
      let x := e1.invFun ⟨y.val, hy⟩
      ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩
    else
      finAddLeft (e2.invFun (finSub y hy))
  left_inv x := by
    dsimp only
    by_cases hx : x.val < a1
    · simp only [hx, ↓reduceDIte]
      have hy : (e1.toFun ⟨x.val, hx⟩).val < a1' := (e1.toFun ⟨x.val, hx⟩).isLt
      simp only [hy, ↓reduceDIte, Fin.eta, e1.left_inv]
    · simp only [hx, ↓reduceDIte]
      have hy : ¬ (finAddLeft (a := a1') (e2.toFun (finSub x hx))).val < a1' := by
        dsimp [finAddLeft]; omega
      simp only [hy, ↓reduceDIte]
      rw [finSub_finAddLeft, e2.left_inv, finAddLeft_finSub]
  right_inv y := by
    dsimp only
    by_cases hy : y.val < a1'
    · simp only [hy, ↓reduceDIte]
      have hx : (e1.invFun ⟨y.val, hy⟩).val < a1 := (e1.invFun ⟨y.val, hy⟩).isLt
      simp only [hx, ↓reduceDIte, Fin.eta, e1.right_inv]
    · simp only [hy, ↓reduceDIte]
      have hx : ¬ (finAddLeft (a := a1) (e2.invFun (finSub y hy))).val < a1 := by
        dsimp [finAddLeft]; omega
      simp only [hx, ↓reduceDIte]
      rw [finSub_finAddLeft, e2.right_inv, finAddLeft_finSub]

/-- Direct-sum functoriality on `TensorIso`. -/
def TensorIso.directSumMap {na1 nb1 nc1 na2 nb2 nc2 na1' nb1' nc1' na2' nb2' nc2' : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T1' : TensorF2 na1' nb1' nc1'}
    {T2 : TensorF2 na2 nb2 nc2} {T2' : TensorF2 na2' nb2' nc2'}
    (iso1 : TensorIso T1 T1') (iso2 : TensorIso T2 T2') :
    TensorIso (directSum T1 T2) (directSum T1' T2') where
  eqA := finSumEquiv iso1.eqA iso2.eqA
  eqB := finSumEquiv iso1.eqB iso2.eqB
  eqC := finSumEquiv iso1.eqC iso2.eqC
  map_eq i j k := by
    unfold directSum finSumEquiv
    dsimp only
    by_cases hi : i.val < na1 <;> by_cases hj : j.val < nb1 <;> by_cases hk : k.val < nc1
    · simp only [hi, hj, hk, ↓reduceDIte,
          (iso1.eqA.toFun ⟨i.val, hi⟩).isLt,
          (iso1.eqB.toFun ⟨j.val, hj⟩).isLt,
          (iso1.eqC.toFun ⟨k.val, hk⟩).isLt, Fin.eta]
      exact iso1.map_eq ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
    · have hkn : ¬ (finAddLeft (a := nc1') (iso2.eqC.toFun (finSub k hk))).val < nc1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hk, ↓reduceDIte,
          (iso1.eqA.toFun ⟨i.val, hi⟩).isLt,
          (iso1.eqB.toFun ⟨j.val, hj⟩).isLt, hkn]
    · have hjn : ¬ (finAddLeft (a := nb1') (iso2.eqB.toFun (finSub j hj))).val < nb1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, ↓reduceDIte, (iso1.eqA.toFun ⟨i.val, hi⟩).isLt, hjn]
    · have hjn : ¬ (finAddLeft (a := nb1') (iso2.eqB.toFun (finSub j hj))).val < nb1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, ↓reduceDIte, (iso1.eqA.toFun ⟨i.val, hi⟩).isLt, hjn]
    · have hin : ¬ (finAddLeft (a := na1') (iso2.eqA.toFun (finSub i hi))).val < na1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, ↓reduceDIte, hin, (iso1.eqB.toFun ⟨j.val, hj⟩).isLt]
    · have hin : ¬ (finAddLeft (a := na1') (iso2.eqA.toFun (finSub i hi))).val < na1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, ↓reduceDIte, hin, (iso1.eqB.toFun ⟨j.val, hj⟩).isLt]
    · have hin : ¬ (finAddLeft (a := na1') (iso2.eqA.toFun (finSub i hi))).val < na1' := by
        dsimp [finAddLeft]; omega
      have hjn : ¬ (finAddLeft (a := nb1') (iso2.eqB.toFun (finSub j hj))).val < nb1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hk, ↓reduceDIte, hin, hjn, (iso1.eqC.toFun ⟨k.val, hk⟩).isLt]
    · have hin : ¬ (finAddLeft (a := na1') (iso2.eqA.toFun (finSub i hi))).val < na1' := by
        dsimp [finAddLeft]; omega
      have hjn : ¬ (finAddLeft (a := nb1') (iso2.eqB.toFun (finSub j hj))).val < nb1' := by
        dsimp [finAddLeft]; omega
      have hkn : ¬ (finAddLeft (a := nc1') (iso2.eqC.toFun (finSub k hk))).val < nc1' := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hk, ↓reduceDIte, hin, hjn, hkn]
      have hA : (⟨(finAddLeft (a := na1') (iso2.eqA.toFun (finSub i hi))).val - na1', by
          have := (finAddLeft (a := na1') (iso2.eqA.toFun (finSub i hi))).isLt; omega⟩ : Fin na2') =
          iso2.eqA.toFun (finSub i hi) := finSub_finAddLeft _ hin
      have hB : (⟨(finAddLeft (a := nb1') (iso2.eqB.toFun (finSub j hj))).val - nb1', by
          have := (finAddLeft (a := nb1') (iso2.eqB.toFun (finSub j hj))).isLt; omega⟩ : Fin nb2') =
          iso2.eqB.toFun (finSub j hj) := finSub_finAddLeft _ hjn
      have hC : (⟨(finAddLeft (a := nc1') (iso2.eqC.toFun (finSub k hk))).val - nc1', by
          have := (finAddLeft (a := nc1') (iso2.eqC.toFun (finSub k hk))).isLt; omega⟩ : Fin nc2') =
          iso2.eqC.toFun (finSub k hk) := finSub_finAddLeft _ hkn
      rw [hA, hB, hC]
      exact iso2.map_eq (finSub i hi) (finSub j hj) (finSub k hk)

/-! ## 2. Polynomial Sum Splitting & Border-Rank Submultiplicativity -/

theorem polySum_cast {n m : Nat} (h : n = m) (f : Fin n → PolyF2) :
    polySum n f = polySum m (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem polySum_add_split (a b : Nat) (f : Fin (a + b) → PolyF2) :
    polySum (a + b) f =
    polyAdd
      (polySum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
      (polySum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
    simp only [polySum, polyAdd_zero]
    apply polySum_congr
    intro i; rfl
  | succ b ih =>
    change polyAdd (polySum (a + b) (fun i => f i.castSucc)) (f (Fin.last (a + b))) = _
    rw [ih (fun i => f i.castSucc), polyAdd_assoc]
    rfl

theorem polySum_mul_split (a b : Nat) (f : Fin (a * b) → PolyF2) :
    polySum (a * b) f =
    polySum a (fun i => polySum b (fun j => f (finPair (i, j)))) := by
  induction a with
  | zero =>
    rw [polySum_cast (Nat.zero_mul b)]
    rfl
  | succ a ih =>
    rw [polySum_cast (Nat.succ_mul a b), polySum_add_split]
    simp only [polySum]
    rw [ih (fun x => f ⟨x.val, by
      have hx := x.isLt
      have : a * b ≤ (a + 1) * b := by rw [Nat.succ_mul]; exact Nat.le_add_right _ _
      omega⟩)]
    rfl

theorem polySum_mul_prod (r1 r2 : Nat) (f : Fin r1 → PolyF2) (g : Fin r2 → PolyF2) :
    polySum (r1 * r2) (fun t => let p := finSplit t; polyMul (f p.1) (g p.2)) =
    polyMul (polySum r1 f) (polySum r2 g) := by
  rw [polySum_mul_split]
  have h1 :
      polySum r1 (fun t1 => polySum r2 (fun t2 =>
        let p := finSplit (finPair (t1, t2)); polyMul (f p.1) (g p.2))) =
      polySum r1 (fun t1 => polyMul (f t1) (polySum r2 g)) := by
    apply polySum_congr
    intro t1
    have h2 :
        polySum r2 (fun t2 => let p := finSplit (finPair (t1, t2)); polyMul (f p.1) (g p.2)) =
        polySum r2 (fun t2 => polyMul (f t1) (g t2)) := by
      apply polySum_congr
      intro t2
      rw [finSplit_finPair]
    rw [h2, polySum_mul_left]
  rw [h1, polySum_mul_right]

/-- Kronecker product $T_1 \otimes T_2$ of two 3-tensors over $\mathbb{F}_2$. -/
def tensorProd {na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (T1 : TensorF2 na1 nb1 nc1) (T2 : TensorF2 na2 nb2 nc2) :
    TensorF2 (na1 * na2) (nb1 * nb2) (nc1 * nc2) :=
  fun i j k =>
    let (i1, i2) := finSplit i
    let (j1, j2) := finSplit j
    let (k1, k2) := finSplit k
    T1 i1 j1 k1 && T2 i2 j2 k2

/-- The trivial $1 \times 1 \times 1$ unit tensor $\langle 1, 1, 1 \rangle$. -/
def unitTensor : TensorF2 1 1 1 := fun _ _ _ => true

/-- The $k$-th tensor Kronecker power $T^{\otimes k}$. -/
def tensorPow {na nb nc : Nat} (T : TensorF2 na nb nc) :
    (k : Nat) → TensorF2 (na ^ k) (nb ^ k) (nc ^ k)
  | 0 => unitTensor
  | k + 1 => tensorProd (tensorPow T k) T

/-- Kronecker product of two border degenerations over $\mathbb{F}_2[\varepsilon]$. -/
def degTensorProd {na1 nb1 nc1 na2 nb2 nc2 r1 r2 h1 h2 : Nat}
    (D1 : BorderDegeneration na1 nb1 nc1 r1 h1)
    (D2 : BorderDegeneration na2 nb2 nc2 r2 h2) :
    BorderDegeneration (na1 * na2) (nb1 * nb2) (nc1 * nc2) (r1 * r2) (h1 + h2) where
  u t i :=
    let (t1, t2) := finSplit t
    let (i1, i2) := finSplit i
    polyMul (D1.u t1 i1) (D2.u t2 i2)
  v t j :=
    let (t1, t2) := finSplit t
    let (j1, j2) := finSplit j
    polyMul (D1.v t1 j1) (D2.v t2 j2)
  w t k :=
    let (t1, t2) := finSplit t
    let (k1, k2) := finSplit k
    polyMul (D1.w t1 k1) (D2.w t2 k2)

private theorem polyMul_interchange (a1 a2 b1 b2 c1 c2 : PolyF2) :
    polyMul (polyMul (polyMul a1 a2) (polyMul b1 b2)) (polyMul c1 c2) =
    polyMul (polyMul (polyMul a1 b1) c1) (polyMul (polyMul a2 b2) c2) := by
  have h1 : polyMul (polyMul a1 a2) (polyMul b1 b2) = polyMul (polyMul a1 b1) (polyMul a2 b2) := by
    rw [polyMul_assoc, ← polyMul_assoc a2 b1 b2, polyMul_comm a2 b1,
        polyMul_assoc b1 a2 b2, ← polyMul_assoc]
  rw [h1]
  rw [polyMul_assoc, ← polyMul_assoc (polyMul a2 b2) c1 c2, polyMul_comm (polyMul a2 b2) c1,
      polyMul_assoc c1 (polyMul a2 b2) c2, ← polyMul_assoc]

theorem degEntryPoly_tensorProd {na1 nb1 nc1 na2 nb2 nc2 r1 r2 h1 h2 : Nat}
    (D1 : BorderDegeneration na1 nb1 nc1 r1 h1)
    (D2 : BorderDegeneration na2 nb2 nc2 r2 h2)
    (i : Fin (na1 * na2)) (j : Fin (nb1 * nb2)) (k : Fin (nc1 * nc2)) :
    degEntryPoly (degTensorProd D1 D2) i j k =
    polyMul (degEntryPoly D1 (finSplit i).1 (finSplit j).1 (finSplit k).1)
            (degEntryPoly D2 (finSplit i).2 (finSplit j).2 (finSplit k).2) := by
  unfold degEntryPoly degTensorProd
  have hcongr :
      polySum (r1 * r2) (fun t =>
        polyMul (polyMul (polyMul (D1.u (finSplit t).1 (finSplit i).1)
                                  (D2.u (finSplit t).2 (finSplit i).2))
                         (polyMul (D1.v (finSplit t).1 (finSplit j).1)
                                  (D2.v (finSplit t).2 (finSplit j).2)))
                (polyMul (D1.w (finSplit t).1 (finSplit k).1)
                         (D2.w (finSplit t).2 (finSplit k).2))) =
      polySum (r1 * r2) (fun t =>
        let p := finSplit t
        polyMul (polyMul (polyMul (D1.u p.1 (finSplit i).1) (D1.v p.1 (finSplit j).1))
                         (D1.w p.1 (finSplit k).1))
                (polyMul (polyMul (D2.u p.2 (finSplit i).2) (D2.v p.2 (finSplit j).2))
                         (D2.w p.2 (finSplit k).2))) := by
    apply polySum_congr
    intro t
    exact polyMul_interchange _ _ _ _ _ _
  dsimp only
  rw [hcongr]
  exact polySum_mul_prod r1 r2
    (fun t1 => polyMul (polyMul (D1.u t1 (finSplit i).1) (D1.v t1 (finSplit j).1))
                       (D1.w t1 (finSplit k).1))
    (fun t2 => polyMul (polyMul (D2.u t2 (finSplit i).2) (D2.v t2 (finSplit j).2))
                       (D2.w t2 (finSplit k).2))

theorem validDegeneration_tensorProd {na1 nb1 nc1 na2 nb2 nc2 r1 r2 h1 h2 : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2}
    {D1 : BorderDegeneration na1 nb1 nc1 r1 h1}
    {D2 : BorderDegeneration na2 nb2 nc2 r2 h2}
    (hD1 : ValidDegeneration T1 D1) (hD2 : ValidDegeneration T2 D2) :
    ValidDegeneration (tensorProd T1 T2) (degTensorProd D1 D2) := by
  intro i j k
  rw [degEntryPoly_tensorProd]
  have ⟨h1low, h1top⟩ := hD1 (finSplit i).1 (finSplit j).1 (finSplit k).1
  have ⟨h2low, h2top⟩ := hD2 (finSplit i).2 (finSplit j).2 (finSplit k).2
  constructor
  · intro d hd
    rw [polyCoeff_mul]
    apply xorSum_false
    intro s hs
    by_cases hs1 : s < h1
    · rw [h1low s hs1, Bool.false_and]
    · have hs2 : d - s < h2 := by omega
      rw [h2low (d - s) hs2, Bool.and_false]
  · rw [polyCoeff_mul]
    have hsingle := xorSum_eq_single (n := h1 + h2 + 1) (k := h1) (by omega)
      (fun s => polyCoeff (degEntryPoly D1 (finSplit i).1 (finSplit j).1 (finSplit k).1) s &&
                polyCoeff (degEntryPoly D2 (finSplit i).2 (finSplit j).2 (finSplit k).2) (h1 + h2 - s))
      (fun s _ hne => by
        by_cases hs1 : s < h1
        · rw [h1low s hs1, Bool.false_and]
        · have hs2 : h1 + h2 - s < h2 := by omega
          rw [h2low (h1 + h2 - s) hs2, Bool.and_false])
    rw [hsingle, Nat.add_sub_cancel_left, h1top, h2top]
    rfl

/-- Border-rank submultiplicativity under Kronecker product:
    $\underline{R}(T_1 \otimes T_2) \le \underline{R}(T_1) \cdot \underline{R}(T_2)$. -/
theorem borderRank_tensorProd_le {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2}
    (h1 : HasBorderRankLe T1 r1) (h2 : HasBorderRankLe T2 r2) :
    HasBorderRankLe (tensorProd T1 T2) (r1 * r2) := by
  rcases h1 with ⟨d1, D1, hD1⟩
  rcases h2 with ⟨d2, D2, hD2⟩
  exact ⟨d1 + d2, degTensorProd D1 D2, validDegeneration_tensorProd hD1 hD2⟩

/-- The unit tensor $\langle 1, 1, 1 \rangle$ has border rank $\le 1$. -/
theorem borderRank_unitTensor_le_one : HasBorderRankLe unitTensor 1 := by
  refine ⟨0, { u := fun _ _ => 1, v := fun _ _ => 1, w := fun _ _ => 1 }, ?_⟩
  intro i j k
  constructor
  · intro d hd; exact absurd hd (Nat.not_lt_zero d)
  · simp [degEntryPoly, polySum, zero_polyAdd, polyMul_one_left, polyCoeff_one, unitTensor]

/-- Finite tensor-power submultiplicativity:
    $\underline{R}(T) \le r \implies \forall k,\, \underline{R}(T^{\otimes k}) \le r^k$. -/
theorem borderRank_tensorPow_le {na nb nc r : Nat}
    {T : TensorF2 na nb nc} (hT : HasBorderRankLe T r) :
    ∀ k : Nat, HasBorderRankLe (tensorPow T k) (r ^ k)
  | 0 => borderRank_unitTensor_le_one
  | k + 1 => borderRank_tensorProd_le (borderRank_tensorPow_le hT k) hT

/-- Border-rank monotonicity: if $\underline{R}(T) \le r_1$ and $r_1 \le r_2$, then $\underline{R}(T) \le r_2$. -/
theorem borderRank_mono {na nb nc r1 r2 : Nat} {T : TensorF2 na nb nc}
    (hr : r1 ≤ r2) (hT : HasBorderRankLe T r1) : HasBorderRankLe T r2 := by
  rcases hT with ⟨h, D, hD⟩
  let D' : BorderDegeneration na nb nc r2 h := {
    u := fun t i => if ht : t.val < r1 then D.u ⟨t.val, ht⟩ i else 0
    v := fun t j => if ht : t.val < r1 then D.v ⟨t.val, ht⟩ j else 0
    w := fun t k => if ht : t.val < r1 then D.w ⟨t.val, ht⟩ k else 0
  }
  refine ⟨h, D', ?_⟩
  intro i j k
  have hsum : degEntryPoly D' i j k = degEntryPoly D i j k := by
    unfold degEntryPoly D'
    have hsplit : r2 = r1 + (r2 - r1) := by omega
    have hcast : ∀ (m : Nat) (hm : r1 + m = r2),
        polySum r2 (fun t =>
          polyMul (polyMul (if ht : t.val < r1 then D.u ⟨t.val, ht⟩ i else 0)
                           (if ht : t.val < r1 then D.v ⟨t.val, ht⟩ j else 0))
                  (if ht : t.val < r1 then D.w ⟨t.val, ht⟩ k else 0)) =
        polySum r1 (fun t => polyMul (polyMul (D.u t i) (D.v t j)) (D.w t k)) := by
      intro m hm
      subst hm
      rw [polySum_add_split]
      have hleft :
          polySum r1 (fun t =>
            polyMul (polyMul (if ht : t.val < r1 then D.u ⟨t.val, ht⟩ i else 0)
                             (if ht : t.val < r1 then D.v ⟨t.val, ht⟩ j else 0))
                    (if ht : t.val < r1 then D.w ⟨t.val, ht⟩ k else 0)) =
          polySum r1 (fun t => polyMul (polyMul (D.u t i) (D.v t j)) (D.w t k)) := by
        apply polySum_congr
        intro t
        simp [t.isLt]
      have hright :
          polySum m (fun t =>
            polyMul (polyMul (if ht : r1 + t.val < r1 then D.u ⟨r1 + t.val, ht⟩ i else 0)
                             (if ht : r1 + t.val < r1 then D.v ⟨r1 + t.val, ht⟩ j else 0))
                    (if ht : r1 + t.val < r1 then D.w ⟨r1 + t.val, ht⟩ k else 0)) = 0 := by
        conv => rhs; rw [← polySum_zero m]
        apply polySum_congr
        intro t
        have hge : ¬ (r1 + t.val < r1) := by omega
        simp [hge, polyMul_zero_left]
      rw [hleft, hright, polyAdd_zero]
    exact hcast (r2 - r1) hsplit.symm
  rw [hsum]
  exact hD i j k

/-! ## 3. Direct-Sum Subadditivity & Distributivity over Kronecker Product -/

/-- Lift a degree-`h1` degeneration to any higher degree `h ≥ h1` by multiplying `u` by $\varepsilon^{h - h_1}$. -/
def degLiftTo {na nb nc r h1 : Nat}
    (D : BorderDegeneration na nb nc r h1) (h : Nat) :
    BorderDegeneration na nb nc r h where
  u t i := D.u t i <<< (h - h1)
  v := D.v
  w := D.w

theorem degEntryPoly_liftTo {na nb nc r h1 : Nat}
    (D : BorderDegeneration na nb nc r h1) (h : Nat)
    (i : Fin na) (j : Fin nb) (k : Fin nc) :
    degEntryPoly (degLiftTo D h) i j k = (degEntryPoly D i j k) <<< (h - h1) := by
  unfold degEntryPoly degLiftTo
  have hcongr :
      polySum r (fun t => polyMul (polyMul (D.u t i <<< (h - h1)) (D.v t j)) (D.w t k)) =
      polySum r (fun t => (polyMul (polyMul (D.u t i) (D.v t j)) (D.w t k)) <<< (h - h1)) := by
    apply polySum_congr
    intro t
    rw [polyMul_shiftLeft_left, polyMul_shiftLeft_left]
  rw [hcongr, polySum_shiftLeft]

theorem validDegeneration_liftTo {na nb nc r h1 : Nat}
    {T : TensorF2 na nb nc} {D : BorderDegeneration na nb nc r h1}
    (hD : ValidDegeneration T D) (h : Nat) (hle : h1 ≤ h) :
    ValidDegeneration T (degLiftTo D h) := by
  intro i j k
  rw [degEntryPoly_liftTo]
  have ⟨hlow, htop⟩ := hD i j k
  constructor
  · intro d hd
    unfold polyCoeff
    rw [Nat.testBit_shiftLeft]
    by_cases hge : h - h1 ≤ d
    · have hge' : decide (d ≥ h - h1) = true := decide_eq_true hge
      rw [hge', Bool.true_and]
      exact hlow (d - (h - h1)) (by omega)
    · have hge' : decide (d ≥ h - h1) = false := decide_eq_false hge
      rw [hge', Bool.false_and]
  · unfold polyCoeff
    rw [Nat.testBit_shiftLeft]
    have hge : decide (h ≥ h - h1) = true := decide_eq_true (by omega)
    have hsub : h - (h - h1) = h1 := by omega
    rw [hge, Bool.true_and, hsub]
    exact htop

/-- Direct sum of two same-degree degenerations over $\mathbb{F}_2[\varepsilon]$. -/
def degDirectSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 h : Nat}
    (D1 : BorderDegeneration na1 nb1 nc1 r1 h)
    (D2 : BorderDegeneration na2 nb2 nc2 r2 h) :
    BorderDegeneration (na1 + na2) (nb1 + nb2) (nc1 + nc2) (r1 + r2) h where
  u t i :=
    if ht : t.val < r1 then
      if hi : i.val < na1 then D1.u ⟨t.val, ht⟩ ⟨i.val, hi⟩ else 0
    else
      if hi : i.val < na1 then 0 else D2.u (finSub t ht) (finSub i hi)
  v t j :=
    if ht : t.val < r1 then
      if hj : j.val < nb1 then D1.v ⟨t.val, ht⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < nb1 then 0 else D2.v (finSub t ht) (finSub j hj)
  w t k :=
    if ht : t.val < r1 then
      if hk : k.val < nc1 then D1.w ⟨t.val, ht⟩ ⟨k.val, hk⟩ else 0
    else
      if hk : k.val < nc1 then 0 else D2.w (finSub t ht) (finSub k hk)

theorem degEntryPoly_directSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 h : Nat}
    (D1 : BorderDegeneration na1 nb1 nc1 r1 h)
    (D2 : BorderDegeneration na2 nb2 nc2 r2 h)
    (i : Fin (na1 + na2)) (j : Fin (nb1 + nb2)) (k : Fin (nc1 + nc2)) :
    degEntryPoly (degDirectSum D1 D2) i j k =
    polyAdd
      (polySum r1 (fun t =>
        polyMul (polyMul (if hi : i.val < na1 then D1.u t ⟨i.val, hi⟩ else 0)
                         (if hj : j.val < nb1 then D1.v t ⟨j.val, hj⟩ else 0))
                (if hk : k.val < nc1 then D1.w t ⟨k.val, hk⟩ else 0)))
      (polySum r2 (fun t =>
        polyMul (polyMul (if hi : i.val < na1 then 0 else D2.u t (finSub i hi))
                         (if hj : j.val < nb1 then 0 else D2.v t (finSub j hj)))
                (if hk : k.val < nc1 then 0 else D2.w t (finSub k hk)))) := by
  unfold degEntryPoly degDirectSum
  rw [polySum_add_split]
  congr 1
  · apply polySum_congr
    intro t
    simp [t.isLt]
  · apply polySum_congr
    intro t
    have hge : ¬ (r1 + t.val < r1) := by omega
    have hsub : finSub (⟨r1 + t.val, Nat.add_lt_add_left t.isLt r1⟩ : Fin (r1 + r2)) hge = t :=
      finSub_finAddLeft t hge
    simp only [hge, ↓reduceDIte, hsub]

theorem validDegeneration_directSum {na1 nb1 nc1 na2 nb2 nc2 r1 r2 h : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2}
    {D1 : BorderDegeneration na1 nb1 nc1 r1 h}
    {D2 : BorderDegeneration na2 nb2 nc2 r2 h}
    (hD1 : ValidDegeneration T1 D1) (hD2 : ValidDegeneration T2 D2) :
    ValidDegeneration (directSum T1 T2) (degDirectSum D1 D2) := by
  intro i j k
  rw [degEntryPoly_directSum]
  unfold directSum
  by_cases hi : i.val < na1 <;> by_cases hj : j.val < nb1 <;> by_cases hk : k.val < nc1
  · simp only [hi, hj, hk, ↓reduceDIte, polyMul_zero_left, polySum_zero, polyAdd_zero]
    exact hD1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
  · simp [hi, hj, hk, polyMul_zero_left, polyMul_zero_right, polySum_zero, polyAdd_zero, polyCoeff_zero]
  · simp [hi, hj, hk, polyMul_zero_left, polyMul_zero_right, polySum_zero, polyAdd_zero, polyCoeff_zero]
  · simp [hi, hj, hk, polyMul_zero_left, polyMul_zero_right, polySum_zero, polyAdd_zero, polyCoeff_zero]
  · simp [hi, hj, hk, polyMul_zero_left, polyMul_zero_right, polySum_zero, polyAdd_zero, polyCoeff_zero]
  · simp [hi, hj, hk, polyMul_zero_left, polyMul_zero_right, polySum_zero, polyAdd_zero, polyCoeff_zero]
  · simp [hi, hj, hk, polyMul_zero_left, polyMul_zero_right, polySum_zero, polyAdd_zero, polyCoeff_zero]
  · simp only [hi, hj, hk, ↓reduceDIte, polyMul_zero_left, polySum_zero, zero_polyAdd]
    exact hD2 (finSub i hi) (finSub j hj) (finSub k hk)

/-- Border-rank subadditivity under direct sum:
    $\underline{R}(T_1 \oplus T_2) \le \underline{R}(T_1) + \underline{R}(T_2)$. -/
theorem borderRank_directSum_le {na1 nb1 nc1 na2 nb2 nc2 r1 r2 : Nat}
    {T1 : TensorF2 na1 nb1 nc1} {T2 : TensorF2 na2 nb2 nc2}
    (h1 : HasBorderRankLe T1 r1) (h2 : HasBorderRankLe T2 r2) :
    HasBorderRankLe (directSum T1 T2) (r1 + r2) := by
  rcases h1 with ⟨d1, D1, hD1⟩
  rcases h2 with ⟨d2, D2, hD2⟩
  let h := max d1 d2
  have h1' := validDegeneration_liftTo hD1 h (Nat.le_max_left d1 d2)
  have h2' := validDegeneration_liftTo hD2 h (Nat.le_max_right d1 d2)
  exact ⟨h, degDirectSum (degLiftTo D1 h) (degLiftTo D2 h), validDegeneration_directSum h1' h2'⟩

private theorem div_lt_iff_finSplit {a1 a2 b : Nat} (x : Fin ((a1 + a2) * b)) :
    x.val < a1 * b ↔ (finSplit x).1.val < a1 := by
  have hb : 0 < b := by
    cases b with
    | zero =>
      have : x.val < 0 := by simpa using x.isLt
      exact absurd this (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  unfold finSplit; dsimp only
  exact (Nat.div_lt_iff_lt_mul hb).symm

private theorem sub_mul_div_eq {a1 a2 b : Nat} (x : Fin ((a1 + a2) * b)) (hx : ¬ x.val < a1 * b) :
    (x.val - a1 * b) / b = x.val / b - a1 := by
  have hb : 0 < b := by
    cases b with
    | zero =>
      have : x.val < 0 := by simpa using x.isLt
      exact absurd this (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  have hge : a1 * b ≤ x.val := Nat.le_of_not_lt hx
  have h1 : x.val = (x.val - a1 * b) + b * a1 := by
    rw [Nat.mul_comm b a1]; exact (Nat.sub_add_cancel hge).symm
  have h2 : x.val / b = (x.val - a1 * b) / b + a1 := by
    conv => lhs; rw [h1]
    exact Nat.add_mul_div_left (x.val - a1 * b) a1 hb
  rw [h2, Nat.add_sub_cancel]

private theorem sub_mul_mod_eq {a1 a2 b : Nat} (x : Fin ((a1 + a2) * b)) (hx : ¬ x.val < a1 * b) :
    (x.val - a1 * b) % b = x.val % b := by
  have hge : a1 * b ≤ x.val := Nat.le_of_not_lt hx
  have h1 : x.val = (x.val - a1 * b) + b * a1 := by
    rw [Nat.mul_comm b a1]; exact (Nat.sub_add_cancel hge).symm
  conv => rhs; rw [h1]
  exact (Nat.add_mul_mod_self_left (x.val - a1 * b) b a1).symm

/-- Left distributivity of Kronecker product over direct sum:
    $(T_1 \oplus T_2) \otimes S \simeq (T_1 \otimes S) \oplus (T_2 \otimes S)$. -/
def tensorProd_directSum_left_iso
    {na1 nb1 nc1 na2 nb2 nc2 ma mb mc : Nat}
    (T1 : TensorF2 na1 nb1 nc1) (T2 : TensorF2 na2 nb2 nc2) (S : TensorF2 ma mb mc) :
    TensorIso (tensorProd (directSum T1 T2) S)
              (directSum (tensorProd T1 S) (tensorProd T2 S)) where
  eqA := finDistLeftEquiv na1 na2 ma
  eqB := finDistLeftEquiv nb1 nb2 mb
  eqC := finDistLeftEquiv nc1 nc2 mc
  map_eq i j k := by
    unfold tensorProd directSum finDistLeftEquiv
    dsimp only
    by_cases hi : i.val < na1 * ma <;> by_cases hj : j.val < nb1 * mb <;> by_cases hk : k.val < nc1 * mc
    · have hi' := (div_lt_iff_finSplit i).mp hi
      have hj' := (div_lt_iff_finSplit j).mp hj
      have hk' := (div_lt_iff_finSplit k).mp hk
      simp only [hi, hj, hk, hi', hj', hk', ↓reduceDIte]
      rfl
    · have hi' := (div_lt_iff_finSplit i).mp hi
      have hj' := (div_lt_iff_finSplit j).mp hj
      have hk' := mt (div_lt_iff_finSplit k).mpr hk
      simp only [hi, hj, hk, hi', hj', hk', ↓reduceDIte, Bool.false_and]
    · have hi' := (div_lt_iff_finSplit i).mp hi
      have hj' := mt (div_lt_iff_finSplit j).mpr hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, Bool.false_and]
    · have hi' := (div_lt_iff_finSplit i).mp hi
      have hj' := mt (div_lt_iff_finSplit j).mpr hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, Bool.false_and]
    · have hi' := mt (div_lt_iff_finSplit i).mpr hi
      have hj' := (div_lt_iff_finSplit j).mp hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, Bool.false_and]
    · have hi' := mt (div_lt_iff_finSplit i).mpr hi
      have hj' := (div_lt_iff_finSplit j).mp hj
      simp only [hi, hj, hi', hj', ↓reduceDIte, Bool.false_and]
    · have hi' := mt (div_lt_iff_finSplit i).mpr hi
      have hj' := mt (div_lt_iff_finSplit j).mpr hj
      have hk' := (div_lt_iff_finSplit k).mp hk
      simp only [hi, hj, hk, hi', hj', hk', ↓reduceDIte, Bool.false_and]
    · have hi' := mt (div_lt_iff_finSplit i).mpr hi
      have hj' := mt (div_lt_iff_finSplit j).mpr hj
      have hk' := mt (div_lt_iff_finSplit k).mpr hk
      simp only [hi, hj, hk, hi', hj', hk', ↓reduceDIte]
      have hAi : (finSplit (a := na2) (b := ma) ⟨i.val - na1 * ma, by
          have hlt := Nat.lt_of_lt_of_eq i.isLt (Nat.add_mul na1 na2 ma)
          omega⟩) =
          (⟨(finSplit i).1.val - na1, by have := (finSplit i).1.isLt; omega⟩, (finSplit i).2) := by
        apply Prod.ext
        · apply Fin.ext; exact sub_mul_div_eq i hi
        · apply Fin.ext; exact sub_mul_mod_eq i hi
      have hBj : (finSplit (a := nb2) (b := mb) ⟨j.val - nb1 * mb, by
          have hlt := Nat.lt_of_lt_of_eq j.isLt (Nat.add_mul nb1 nb2 mb)
          omega⟩) =
          (⟨(finSplit j).1.val - nb1, by have := (finSplit j).1.isLt; omega⟩, (finSplit j).2) := by
        apply Prod.ext
        · apply Fin.ext; exact sub_mul_div_eq j hj
        · apply Fin.ext; exact sub_mul_mod_eq j hj
      have hCk : (finSplit (a := nc2) (b := mc) ⟨k.val - nc1 * mc, by
          have hlt := Nat.lt_of_lt_of_eq k.isLt (Nat.add_mul nc1 nc2 mc)
          omega⟩) =
          (⟨(finSplit k).1.val - nc1, by have := (finSplit k).1.isLt; omega⟩, (finSplit k).2) := by
        apply Prod.ext
        · apply Fin.ext; exact sub_mul_div_eq k hk
        · apply Fin.ext; exact sub_mul_mod_eq k hk
      rw [hAi, hBj, hCk]

/-- Right distributivity of Kronecker product over direct sum:
    $S \otimes (T_1 \oplus T_2) \simeq (S \otimes T_1) \oplus (S \otimes T_2)$. -/
def tensorProd_directSum_right_iso
    {ma mb mc na1 nb1 nc1 na2 nb2 nc2 : Nat}
    (S : TensorF2 ma mb mc) (T1 : TensorF2 na1 nb1 nc1) (T2 : TensorF2 na2 nb2 nc2) :
    TensorIso (tensorProd S (directSum T1 T2))
              (directSum (tensorProd S T1) (tensorProd S T2)) where
  eqA := finDistRightEquiv ma na1 na2
  eqB := finDistRightEquiv mb nb1 nb2
  eqC := finDistRightEquiv mc nc1 nc2
  map_eq i j k := by
    unfold tensorProd directSum finDistRightEquiv
    dsimp only
    by_cases hi : (finSplit i).2.val < na1 <;>
      by_cases hj : (finSplit j).2.val < nb1 <;>
      by_cases hk : (finSplit k).2.val < nc1
    · have hAi : (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).val < ma * na1 :=
        (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).isLt
      have hBj : (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).val < mb * nb1 :=
        (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).isLt
      have hCk : (finPair ((finSplit k).1, ⟨(finSplit k).2.val, hk⟩)).val < mc * nc1 :=
        (finPair ((finSplit k).1, ⟨(finSplit k).2.val, hk⟩)).isLt
      simp only [hi, hj, hk, hAi, hBj, hCk, ↓reduceDIte, Fin.eta, finSplit_finPair]
    · have hAi : (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).val < ma * na1 :=
        (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).isLt
      have hBj : (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).val < mb * nb1 :=
        (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).isLt
      have hCk : ¬ (finAddLeft (a := mc * nc1) (finPair ((finSplit k).1, finSub (finSplit k).2 hk))).val < mc * nc1 := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hk, hAi, hBj, hCk, ↓reduceDIte, Bool.and_false]
    · have hAi : (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).val < ma * na1 :=
        (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).isLt
      have hBj : ¬ (finAddLeft (a := mb * nb1) (finPair ((finSplit j).1, finSub (finSplit j).2 hj))).val < mb * nb1 := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hAi, hBj, ↓reduceDIte, Bool.and_false]
    · have hAi : (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).val < ma * na1 :=
        (finPair ((finSplit i).1, ⟨(finSplit i).2.val, hi⟩)).isLt
      have hBj : ¬ (finAddLeft (a := mb * nb1) (finPair ((finSplit j).1, finSub (finSplit j).2 hj))).val < mb * nb1 := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hAi, hBj, ↓reduceDIte, Bool.and_false]
    · have hAi : ¬ (finAddLeft (a := ma * na1) (finPair ((finSplit i).1, finSub (finSplit i).2 hi))).val < ma * na1 := by
        dsimp [finAddLeft]; omega
      have hBj : (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).val < mb * nb1 :=
        (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).isLt
      simp only [hi, hj, hAi, hBj, ↓reduceDIte, Bool.and_false]
    · have hAi : ¬ (finAddLeft (a := ma * na1) (finPair ((finSplit i).1, finSub (finSplit i).2 hi))).val < ma * na1 := by
        dsimp [finAddLeft]; omega
      have hBj : (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).val < mb * nb1 :=
        (finPair ((finSplit j).1, ⟨(finSplit j).2.val, hj⟩)).isLt
      simp only [hi, hj, hAi, hBj, ↓reduceDIte, Bool.and_false]
    · have hAi : ¬ (finAddLeft (a := ma * na1) (finPair ((finSplit i).1, finSub (finSplit i).2 hi))).val < ma * na1 := by
        dsimp [finAddLeft]; omega
      have hBj : ¬ (finAddLeft (a := mb * nb1) (finPair ((finSplit j).1, finSub (finSplit j).2 hj))).val < mb * nb1 := by
        dsimp [finAddLeft]; omega
      have hCk : (finPair ((finSplit k).1, ⟨(finSplit k).2.val, hk⟩)).val < mc * nc1 :=
        (finPair ((finSplit k).1, ⟨(finSplit k).2.val, hk⟩)).isLt
      simp only [hi, hj, hk, hAi, hBj, hCk, ↓reduceDIte, Bool.and_false]
    · have hAi : ¬ (finAddLeft (a := ma * na1) (finPair ((finSplit i).1, finSub (finSplit i).2 hi))).val < ma * na1 := by
        dsimp [finAddLeft]; omega
      have hBj : ¬ (finAddLeft (a := mb * nb1) (finPair ((finSplit j).1, finSub (finSplit j).2 hj))).val < mb * nb1 := by
        dsimp [finAddLeft]; omega
      have hCk : ¬ (finAddLeft (a := mc * nc1) (finPair ((finSplit k).1, finSub (finSplit k).2 hk))).val < mc * nc1 := by
        dsimp [finAddLeft]; omega
      simp only [hi, hj, hk, hAi, hBj, hCk, ↓reduceDIte]
      have hfa : (⟨(finAddLeft (a := ma * na1) (finPair ((finSplit i).1, finSub (finSplit i).2 hi))).val - ma * na1, by
          have := (finAddLeft (a := ma * na1) (finPair ((finSplit i).1, finSub (finSplit i).2 hi))).isLt; omega⟩ : Fin (ma * na2)) =
          finPair ((finSplit i).1, finSub (finSplit i).2 hi) := finSub_finAddLeft _ hAi
      have hfb : (⟨(finAddLeft (a := mb * nb1) (finPair ((finSplit j).1, finSub (finSplit j).2 hj))).val - mb * nb1, by
          have := (finAddLeft (a := mb * nb1) (finPair ((finSplit j).1, finSub (finSplit j).2 hj))).isLt; omega⟩ : Fin (mb * nb2)) =
          finPair ((finSplit j).1, finSub (finSplit j).2 hj) := finSub_finAddLeft _ hBj
      have hfc : (⟨(finAddLeft (a := mc * nc1) (finPair ((finSplit k).1, finSub (finSplit k).2 hk))).val - mc * nc1, by
          have := (finAddLeft (a := mc * nc1) (finPair ((finSplit k).1, finSub (finSplit k).2 hk))).isLt; omega⟩ : Fin (mc * nc2)) =
          finPair ((finSplit k).1, finSub (finSplit k).2 hk) := finSub_finAddLeft _ hCk
      rw [hfa, hfb, hfc, finSplit_finPair, finSplit_finPair, finSplit_finPair]
      rfl

/-! ## 4. Matrix Multiplication Tensor-Product Isomorphism & Strassen Powers -/

private theorem matmulTensor_eq_finSplit (m n p : Nat)
    (a : Fin (m * n)) (b : Fin (n * p)) (c : Fin (m * p)) :
    matmulTensor m n p a b c =
    (((finSplit a).1 == (finSplit c).1) &&
     ((finSplit a).2 == (finSplit b).1) &&
     ((finSplit b).2 == (finSplit c).2)) := rfl

private theorem finPair_beq_eq {a b : Nat} (p q : Fin a × Fin b) :
    (finPair p == finPair q) = ((p.1 == q.1) && (p.2 == q.2)) := by
  by_cases h : p = q
  · subst h; simp
  · have hne : finPair p ≠ finPair q := fun heq => h ((finPair_eq_iff p q).mp heq)
    have hL : (finPair p == finPair q) = false := beq_false_of_ne hne
    rw [hL]
    cases hp1 : (p.1 == q.1)
    · rfl
    · have h1 : p.1 = q.1 := eq_of_beq hp1
      have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      simp [beq_false_of_ne h2]

/-- Explicit isomorphism $\langle m_1, n_1, p_1 \rangle \otimes \langle m_2, n_2, p_2 \rangle
    \simeq \langle m_1 m_2, n_1 n_2, p_1 p_2 \rangle$. -/
def matmul_tensorProd_iso (m1 n1 p1 m2 n2 p2 : Nat) :
    TensorIso
      (tensorProd (matmulTensor m1 n1 p1) (matmulTensor m2 n2 p2))
      (matmulTensor (m1 * m2) (n1 * n2) (p1 * p2)) where
  eqA := finTransposeEquiv m1 n1 m2 n2
  eqB := finTransposeEquiv n1 p1 n2 p2
  eqC := finTransposeEquiv m1 p1 m2 p2
  map_eq a b c := by
    rw [matmulTensor_eq_finSplit]
    unfold tensorProd finTransposeEquiv
    dsimp only
    rw [finSplit_finPair, finSplit_finPair, finSplit_finPair,
        matmulTensor_eq_finSplit, matmulTensor_eq_finSplit,
        finPair_beq_eq, finPair_beq_eq, finPair_beq_eq]
    cases ((finSplit (finSplit a).1).1 == (finSplit (finSplit c).1).1) <;>
    cases ((finSplit (finSplit a).2).1 == (finSplit (finSplit c).2).1) <;>
    cases ((finSplit (finSplit a).1).2 == (finSplit (finSplit b).1).1) <;>
    cases ((finSplit (finSplit a).2).2 == (finSplit (finSplit b).2).1) <;>
    cases ((finSplit (finSplit b).1).2 == (finSplit (finSplit c).1).2) <;>
    cases ((finSplit (finSplit b).2).2 == (finSplit (finSplit c).2).2) <;>
    rfl

/-- Matrix-multiplication border-rank multiplicativity across arbitrary dimensions. -/
theorem matmul_borderRank_mul_le {m1 n1 p1 m2 n2 p2 r1 r2 : Nat}
    (h1 : HasBorderRankLe (matmulTensor m1 n1 p1) r1)
    (h2 : HasBorderRankLe (matmulTensor m2 n2 p2) r2) :
    HasBorderRankLe (matmulTensor (m1 * m2) (n1 * n2) (p1 * p2)) (r1 * r2) :=
  borderRank_of_iso (matmul_tensorProd_iso m1 n1 p1 m2 n2 p2) (borderRank_tensorProd_le h1 h2)

/-- $\langle 1, 1, 1 \rangle$ equals `unitTensor` and has border rank $\le 1$. -/
theorem matmul_111_border_rank_1 : HasBorderRankLe (matmulTensor 1 1 1) 1 := by
  have heq : matmulTensor 1 1 1 = unitTensor := by
    funext a b c
    simp [matmulTensor, unitTensor]
  rw [heq]
  exact borderRank_unitTensor_le_one

/-- Strassen's recursive bound for every $2^k \times 2^k$ matrix multiplication tensor:
    $\underline{R}_{\mathbb{F}_2}(\langle 2^k, 2^k, 2^k \rangle) \le 7^k$. -/
theorem strassen_matmul_pow_le :
    ∀ k : Nat, HasBorderRankLe (matmulTensor (2 ^ k) (2 ^ k) (2 ^ k)) (7 ^ k)
  | 0 => matmul_111_border_rank_1
  | k + 1 => matmul_borderRank_mul_le (strassen_matmul_pow_le k) strassen_222_border_rank_7

/-! ## 5. Exact Schönhage Finite Tensor-Power Corollaries & Square Expansion -/

/-- Exact finite Schönhage power theorem:
    for EVERY $k \in \mathbb{N}$,
    $\underline{R}_{\mathbb{F}_2}((\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle)^{\otimes k}) \le 17^k$. -/
theorem schonhage_414_191_pow_le (k : Nat) :
    HasBorderRankLe (tensorPow schonhageTarget k) (17 ^ k) :=
  borderRank_tensorPow_le schonhage_414_191_border_rank_17 k

/-- Concrete $k = 2$ corollary: $\underline{R}(\text{schonhageTarget}^{\otimes 2}) \le 289$. -/
theorem schonhage_414_191_pow_2_le :
    HasBorderRankLe (tensorPow schonhageTarget 2) 289 :=
  schonhage_414_191_pow_le 2

/-- Concrete $k = 3$ corollary: $\underline{R}(\text{schonhageTarget}^{\otimes 3}) \le 4913$. -/
theorem schonhage_414_191_pow_3_le :
    HasBorderRankLe (tensorPow schonhageTarget 3) 4913 :=
  schonhage_414_191_pow_le 3

/-- Concrete $k = 4$ corollary: $\underline{R}(\text{schonhageTarget}^{\otimes 4}) \le 83521$. -/
theorem schonhage_414_191_pow_4_le :
    HasBorderRankLe (tensorPow schonhageTarget 4) 83521 :=
  schonhage_414_191_pow_le 4

/-- Explicit monomial expansion of $(\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle)^{\otimes 2}$
    into four disjoint matrix-multiplication tensors:
    $\langle 16, 1, 16 \rangle \oplus \langle 4, 9, 4 \rangle \oplus \langle 4, 9, 4 \rangle \oplus \langle 1, 81, 1 \rangle$. -/
def schonhage_square_expansion_iso :
    TensorIso
      (tensorProd schonhageTarget schonhageTarget)
      (directSum
        (directSum (matmulTensor 16 1 16) (matmulTensor 4 9 4))
        (directSum (matmulTensor 4 9 4) (matmulTensor 1 81 1))) :=
  let iso1 := tensorProd_directSum_left_iso (matmulTensor 4 1 4) (matmulTensor 1 9 1) schonhageTarget
  let iso2L := tensorProd_directSum_right_iso (matmulTensor 4 1 4) (matmulTensor 4 1 4) (matmulTensor 1 9 1)
  let iso2R := tensorProd_directSum_right_iso (matmulTensor 1 9 1) (matmulTensor 4 1 4) (matmulTensor 1 9 1)
  let iso3LL := matmul_tensorProd_iso 4 1 4 4 1 4
  let iso3LR := matmul_tensorProd_iso 4 1 4 1 9 1
  let iso3RL := matmul_tensorProd_iso 1 9 1 4 1 4
  let iso3RR := matmul_tensorProd_iso 1 9 1 1 9 1
  iso1.trans
    (TensorIso.directSumMap
      (iso2L.trans (TensorIso.directSumMap iso3LL iso3LR))
      (iso2R.trans (TensorIso.directSumMap iso3RL iso3RR)))

/-- The expanded 4-block matrix-multiplication direct sum
    $\langle 16, 1, 16 \rangle \oplus \langle 4, 9, 4 \rangle \oplus \langle 4, 9, 4 \rangle \oplus \langle 1, 81, 1 \rangle$
    (total volume $25^2 = 625$) has border rank $\le 289$. -/
theorem schonhage_square_expanded_border_rank_289 :
    HasBorderRankLe
      (directSum
        (directSum (matmulTensor 16 1 16) (matmulTensor 4 9 4))
        (directSum (matmulTensor 4 9 4) (matmulTensor 1 81 1))) 289 :=
  borderRank_of_iso schonhage_square_expansion_iso
    (borderRank_tensorProd_le schonhage_414_191_border_rank_17 schonhage_414_191_border_rank_17)

/-! ## 6. Exact Pure-`Nat` $\tau$-Comparison & Binomial Volume Dominance -/

/-- Exact integer witness certifying $a^{p/q} + b^{p/q} > R$ without real numbers:
    there exist $u, v, d \in \mathbb{N}$ with $d > 0$ such that
    $(u/d)^q \le a^p$ (i.e. $u/d \le a^{p/q}$),
    $(v/d)^q \le b^p$ (i.e. $v/d \le b^{p/q}$), and
    $R < (u + v) / d$. -/
def TauUpperBoundWitness (a b R p q : Nat) : Prop :=
  ∃ u v d : Nat, 0 < d ∧ u ^ q ≤ a ^ p * d ^ q ∧ v ^ q ≤ b ^ p * d ^ q ∧ R * d < u + v

private theorem pow_le_pow_left_nat {x y : Nat} (h : x ≤ y) (k : Nat) : x ^ k ≤ y ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => exact Nat.mul_le_mul ih h

private theorem pow_lt_pow_left_nat {x y : Nat} (h : x < y) : ∀ k : Nat, 1 ≤ k → x ^ k < y ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simpa using h
  | k + 2, _ => by
    have ih := pow_lt_pow_left_nat h (k + 1) (by omega)
    have hy : 0 < y := by omega
    have h1 : x ^ (k + 1) * x ≤ x ^ (k + 1) * y := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
    have h2 : x ^ (k + 1) * y < y ^ (k + 1) * y := Nat.mul_lt_mul_of_pos_right ih hy
    exact Nat.lt_of_le_of_lt h1 h2

/-- At $\tau = 1$ (naive $\omega = 3$), Schönhage's rank `17` strictly beats total volume `16 + 9 = 25`. -/
theorem schonhage_beats_naive_tau_one : 17 < 4 * 1 * 4 + 1 * 9 * 1 := by decide

/-- For every power $k \ge 1$, Schönhage's border rank $17^k$ strictly beats total volume $25^k$. -/
theorem schonhage_pow_beats_naive_volume (k : Nat) (hk : 1 ≤ k) : 17 ^ k < 25 ^ k :=
  pow_lt_pow_left_nat (by decide) k hk

/-- Exact pure-`Nat` witness certifying Schönhage's $\tau < 17 / 20 = 85 / 100$
    (hence $\omega \le 3\tau < 51 / 20 = 255 / 100 = 2.55$):
    with $u = 1055, v = 647, d = 100$, we have
    $1055^{20} \le 16^{17} \cdot 100^{20}$, $647^{20} \le 9^{17} \cdot 100^{20}$,
    and $17 \cdot 100 = 1700 < 1702 = 1055 + 647$. -/
theorem schonhage_tau_lt_85_100 : TauUpperBoundWitness 16 9 17 17 20 := by
  refine ⟨1055, 647, 100, by decide, ?_, ?_, by decide⟩
  · -- Reduce 20th powers via 5th powers: 211^5 ≤ 2^17 * 20^5
    have hbase : 211 ^ 5 ≤ 2 ^ 17 * 20 ^ 5 := by decide
    have h5 : 1055 ^ 5 ≤ 2 ^ 17 * 100 ^ 5 := by
      have hmul := Nat.mul_le_mul_right (5 ^ 5) hbase
      have hl : 211 ^ 5 * 5 ^ 5 = 1055 ^ 5 := by rw [← Nat.mul_pow]
      have hr : 2 ^ 17 * 20 ^ 5 * 5 ^ 5 = 2 ^ 17 * 100 ^ 5 := by
        rw [Nat.mul_assoc, ← Nat.mul_pow]
      rwa [hl, hr] at hmul
    have h20 := pow_le_pow_left_nat h5 4
    have hl : (1055 ^ 5) ^ 4 = 1055 ^ 20 := by rw [← Nat.pow_mul]
    have hr : (2 ^ 17 * 100 ^ 5) ^ 4 = 16 ^ 17 * 100 ^ 20 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rwa [hl, hr] at h20
  · -- Reduce 20th powers via 10th powers: 647^10 ≤ 3^17 * 100^10
    have h10 : 647 ^ 10 ≤ 3 ^ 17 * 100 ^ 10 := by decide
    have h20 := pow_le_pow_left_nat h10 2
    have hl : (647 ^ 10) ^ 2 = 647 ^ 20 := by rw [← Nat.pow_mul]
    have hr : (3 ^ 17 * 100 ^ 10) ^ 2 = 9 ^ 17 * 100 ^ 20 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rwa [hl, hr] at h20

/-- Pure-`Nat` certificate that Schönhage's bound $51/20 = 2.55$ strictly beats Strassen's $\log_2 7$:
    $2^{51} < 7^{20}$. -/
theorem schonhage_255_beats_strassen : 2 ^ 51 < 7 ^ 20 := by decide

/-- Equivalent denominator-100 form: $2^{255} < 7^{100}$ (i.e. $255/100 < \log_2 7$). -/
theorem schonhage_255_beats_strassen_100 : 2 ^ 255 < 7 ^ 100 := by
  have h := pow_lt_pow_left_nat schonhage_255_beats_strassen 5 (by decide)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h
  exact h

/-- Strassen's exponent strictly beats naive $\omega = 3$: $7 < 2^3$. -/
theorem strassen_beats_naive : 7 < 2 ^ 3 := by decide

/-- Binomial coefficients via Pascal's recurrence. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Finite sum $\sum_{i < n} f(i)$ over `Nat`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih]
    omega

private theorem natSum_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    natSum n (fun i => f i * c) = natSum n f * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih, Nat.add_mul]

private theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero 0)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      simp only [natChoose]
      rw [ih (by omega), ih (by omega)]

private theorem natSum_succ_shift (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum] at ih ⊢
    rw [ih, Nat.add_assoc]

/-- Pure-`Nat` binomial theorem: $\sum_{j=0}^k \binom{k}{j} a^j b^{k-j} = (a + b)^k$. -/
theorem natSum_binomial (k a b : Nat) :
    natSum (k + 1) (fun j => natChoose k j * a ^ j * b ^ (k - j)) = (a + b) ^ k := by
  induction k with
  | zero => simp [natSum, natChoose]
  | succ k ih =>
    rw [Nat.pow_succ, ← ih, Nat.mul_add, ← natSum_mul_right, ← natSum_mul_right]
    rw [natSum_succ_shift (k + 1)]
    have h0 : natChoose (k + 1) 0 * a ^ 0 * b ^ (k + 1 - 0) = b ^ (k + 1) := by
      simp [natChoose]
    rw [h0]
    have htail :
        natSum (k + 1) (fun i => natChoose (k + 1) (i + 1) * a ^ (i + 1) * b ^ (k + 1 - (i + 1))) =
        natSum (k + 1) (fun i =>
          natChoose k i * a ^ (i + 1) * b ^ (k - i) +
          natChoose k (i + 1) * a ^ (i + 1) * b ^ (k - i)) := by
      apply natSum_congr
      intro i _
      simp only [natChoose, Nat.add_mul, Nat.add_sub_add_right]
    rw [htail, natSum_add]
    have hA :
        natSum (k + 1) (fun i => natChoose k i * a ^ (i + 1) * b ^ (k - i)) =
        natSum (k + 1) (fun j => natChoose k j * a ^ j * b ^ (k - j) * a) := by
      apply natSum_congr
      intro i _
      rw [Nat.pow_succ, ← Nat.mul_assoc (natChoose k i),
          Nat.mul_assoc (natChoose k i * a ^ i) a (b ^ (k - i)),
          Nat.mul_comm a (b ^ (k - i)),
          ← Nat.mul_assoc (natChoose k i * a ^ i)]
    have hB :
        b ^ (k + 1) + natSum (k + 1) (fun i => natChoose k (i + 1) * a ^ (i + 1) * b ^ (k - i)) =
        natSum (k + 1) (fun j => natChoose k j * a ^ j * b ^ (k - j) * b) := by
      rw [natSum_succ_shift k (fun j => natChoose k j * a ^ j * b ^ (k - j) * b)]
      have hb0 : natChoose k 0 * a ^ 0 * b ^ (k - 0) * b = b ^ (k + 1) := by
        simp [natChoose, Nat.pow_succ]
      rw [hb0]
      congr 1
      simp only [natSum]
      have hlast : natChoose k (k + 1) * a ^ (k + 1) * b ^ (k - k) = 0 := by
        rw [natChoose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp
      rw [hlast, Nat.add_zero]
      apply natSum_congr
      intro i hi
      have hsub : k - i = (k - (i + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ b, ← Nat.mul_assoc]
    rw [hA]
    omega

/-- Exact finite binomial volume dominance of Schönhage's $k$-th power:
    the sum of volumes of all $2^k$ matrix-multiplication summands in
    $(\langle 4, 1, 4 \rangle \oplus \langle 1, 9, 1 \rangle)^{\otimes k}$
    strictly exceeds the border-rank upper bound $17^k$ for every $k \ge 1$. -/
theorem schonhage_binomial_volume_gt_rank (k : Nat) (hk : 1 ≤ k) :
    17 ^ k < natSum (k + 1) (fun j => natChoose k j * 16 ^ j * 9 ^ (k - j)) := by
  rw [natSum_binomial]
  exact schonhage_pow_beats_naive_volume k hk

end SunshotOmega
