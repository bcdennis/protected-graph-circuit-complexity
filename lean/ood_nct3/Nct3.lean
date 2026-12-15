/-!
# 3-Bit Reversible NCT Circuit Complexity (`Nct3`)

Pure Lean 4 formalization of:
1. Finite permutations `Perm n` and 3-bit reversible permutations `Perm8` (`Fin 8 ≃ Fin 8`).
2. Verified lexicographic Lehmer-code bijection `permToIdx : Perm8 → Fin 40320`
   and `idxToPerm : Fin 40320 → Perm8` with kernel-proved round-trip identities.
3. The 12 elementary 3-bit NCT generators (`3 NOT`, `6 CNOT`, `3 Toffoli`),
   involution proofs, circuit evaluation, and `NctUB` / `NctLB` / `NctExact`.
4. Exact 3-wire relabeling (`S_3`) invariance of minimum NCT gate count.
-/

namespace Nct3

/-! ## 1. Finite Permutations `Perm n` and `Perm8` -/

/-- A bijection on `Fin n`, represented by forward and inverse maps with inverse laws. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x : Fin n, invFun (toFun x) = x
  right_inv : ∀ x : Fin n, toFun (invFun x) = x

/-- 3-bit reversible permutations (elements of `S_8`). -/
abbrev Perm8 := Perm 8

/-- 3-wire relabeling permutations (elements of `S_3`). -/
abbrev WirePerm := Perm 3

namespace Perm

theorem toFun_inj {n : Nat} (p : Perm n) {x y : Fin n} (h : p.toFun x = p.toFun y) : x = y := by
  have h' := congrArg p.invFun h
  rw [p.left_inv, p.left_inv] at h'
  exact h'

theorem invFun_inj {n : Nat} (p : Perm n) {x y : Fin n} (h : p.invFun x = p.invFun y) : x = y := by
  have h' := congrArg p.toFun h
  rw [p.right_inv, p.right_inv] at h'
  exact h'

theorem ext {n : Nat} {p q : Perm n} (h : ∀ x : Fin n, p.toFun x = q.toFun x) : p = q := by
  cases p with
  | mk f1 g1 hl1 hr1 =>
    cases q with
    | mk f2 g2 hl2 hr2 =>
      have hf : f1 = f2 := funext h
      subst hf
      have hg : g1 = g2 := by
        funext y
        have h1 : f1 (g1 y) = f1 (g2 y) := by rw [hr1, hr2]
        have h2 := congrArg g2 h1
        rw [hl2, hl2] at h2
        exact h2
      subst hg
      rfl

def id {n : Nat} : Perm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def comp {n : Nat} (p q : Perm n) : Perm n where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun x => q.invFun (p.invFun x)
  left_inv := fun x => by simp [p.left_inv, q.left_inv]
  right_inv := fun x => by simp [q.right_inv, p.right_inv]

def inv {n : Nat} (p : Perm n) : Perm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

theorem comp_assoc {n : Nat} (p q r : Perm n) : comp (comp p q) r = comp p (comp q r) :=
  ext (fun _ => rfl)

theorem id_comp {n : Nat} (p : Perm n) : comp id p = p :=
  ext (fun _ => rfl)

theorem comp_id {n : Nat} (p : Perm n) : comp p id = p :=
  ext (fun _ => rfl)

theorem comp_inv {n : Nat} (p : Perm n) : comp p (inv p) = id :=
  ext (fun x => p.right_inv x)

theorem inv_comp {n : Nat} (p : Perm n) : comp (inv p) p = id :=
  ext (fun x => p.left_inv x)

theorem inv_inv {n : Nat} (p : Perm n) : inv (inv p) = p :=
  ext (fun _ => rfl)

theorem inv_comp_distrib {n : Nat} (p q : Perm n) : inv (comp p q) = comp (inv q) (inv p) :=
  ext (fun _ => rfl)

end Perm

namespace Perm8

theorem ext {p q : Perm8} (h : ∀ x : Fin 8, p.toFun x = q.toFun x) : p = q :=
  Perm.ext h

def id : Perm8 := Perm.id
def comp (p q : Perm8) : Perm8 := Perm.comp p q
def inv (p : Perm8) : Perm8 := Perm.inv p

theorem comp_assoc (p q r : Perm8) : comp (comp p q) r = comp p (comp q r) :=
  Perm.comp_assoc p q r

theorem id_comp (p : Perm8) : comp id p = p :=
  Perm.id_comp p

theorem comp_id (p : Perm8) : comp p id = p :=
  Perm.comp_id p

theorem comp_inv (p : Perm8) : comp p (inv p) = id :=
  Perm.comp_inv p

theorem inv_comp (p : Perm8) : comp (inv p) p = id :=
  Perm.inv_comp p

theorem inv_inv (p : Perm8) : inv (inv p) = p :=
  Perm.inv_inv p

end Perm8

/-! ## 2. Verified Lehmer-Code Bijection (`Perm8 ≃ Fin 40320`) -/

/-- Factorial function (`fact 8 = 40320`). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_eight : fact 8 = 40320 := rfl

/-- Order-preserving insertion of `Fin n` into `Fin (n + 1)` skipping `d`. -/
def succAbove {n : Nat} (d : Fin (n + 1)) (x : Fin n) : Fin (n + 1) :=
  if h : x.val < d.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val + 1, by omega⟩

theorem succAbove_ne {n : Nat} (d : Fin (n + 1)) (x : Fin n) : succAbove d x ≠ d := by
  unfold succAbove
  split
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega

/-- Inverse of `succAbove d` on `{ y : Fin (n + 1) | y ≠ d }`. -/
def predAbove {n : Nat} (d : Fin (n + 1)) (y : Fin (n + 1)) (hne : y ≠ d) : Fin n :=
  if h : y.val < d.val then
    ⟨y.val, by omega⟩
  else
    ⟨y.val - 1, by
      have hne' : y.val ≠ d.val := fun heq => hne (Fin.ext heq)
      omega⟩

theorem predAbove_succAbove {n : Nat} (d : Fin (n + 1)) (x : Fin n) :
    predAbove d (succAbove d x) (succAbove_ne d x) = x := by
  unfold predAbove succAbove
  split
  · simp
  · rename_i h
    have hnot : ¬ (x.val + 1 < d.val) := by omega
    simp [hnot]

theorem succAbove_predAbove {n : Nat} (d y : Fin (n + 1)) (hne : y ≠ d) :
    succAbove d (predAbove d y hne) = y := by
  have hne' : y.val ≠ d.val := fun heq => hne (Fin.ext heq)
  unfold succAbove predAbove
  split
  · simp
  · rename_i h
    have hnot : ¬ (y.val - 1 < d.val) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    omega

/-- Helper: predecessor of a nonzero `Fin (n + 1)`. -/
def predNZ {n : Nat} (z : Fin (n + 1)) (hz : z.val ≠ 0) : Fin n :=
  ⟨z.val - 1, by omega⟩

/-- Helper: successor embedding `Fin n → Fin (n + 1)`. -/
def succFin {n : Nat} (x : Fin n) : Fin (n + 1) :=
  ⟨x.val + 1, by omega⟩

/-- Inductive Lehmer split: `Perm (n + 1) → Fin (n + 1) × Perm n`. -/
def splitPerm {n : Nat} (p : Perm (n + 1)) : Fin (n + 1) × Perm n :=
  let zero : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let d : Fin (n + 1) := p.toFun zero
  let q : Perm n := {
    toFun := fun x =>
      predAbove d (p.toFun (succFin x)) (by
        intro heq
        have hinj := p.toFun_inj heq
        have hv := congrArg Fin.val hinj
        simp [succFin, zero] at hv)
    invFun := fun y =>
      predNZ (p.invFun (succAbove d y)) (by
        intro hz
        have hz0 : p.invFun (succAbove d y) = zero := Fin.ext hz
        have h1 := congrArg p.toFun hz0
        rw [p.right_inv] at h1
        exact succAbove_ne d y h1)
    left_inv := fun x => by
      apply Fin.ext
      dsimp only [predNZ]
      rw [succAbove_predAbove, p.left_inv]
      dsimp only [succFin]
      omega
    right_inv := fun y => by
      have hz : (p.invFun (succAbove d y)).val ≠ 0 := by
        intro h0
        have hz0 : p.invFun (succAbove d y) = zero := Fin.ext h0
        have h1 := congrArg p.toFun hz0
        rw [p.right_inv] at h1
        exact succAbove_ne d y h1
      have hsucc : succFin (predNZ (p.invFun (succAbove d y)) hz) = p.invFun (succAbove d y) := by
        apply Fin.ext
        simp only [succFin, predNZ]
        omega
      simp only [hsucc, p.right_inv]
      exact predAbove_succAbove d y
  }
  (d, q)

/-- Inverse Lehmer reconstruction: `Fin (n + 1) → Perm n → Perm (n + 1)`. -/
def unsplitPerm {n : Nat} (d : Fin (n + 1)) (q : Perm n) : Perm (n + 1) where
  toFun := fun x =>
    if hx : x.val = 0 then
      d
    else
      succAbove d (q.toFun (predNZ x hx))
  invFun := fun y =>
    if hy : y = d then
      ⟨0, Nat.zero_lt_succ n⟩
    else
      succFin (q.invFun (predAbove d y hy))
  left_inv := fun x => by
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [hx, ↓reduceDIte]
      have hne : succAbove d (q.toFun (predNZ x hx)) ≠ d := succAbove_ne d _
      simp only [hne, ↓reduceDIte, predAbove_succAbove, q.left_inv]
      apply Fin.ext
      simp only [succFin, predNZ]
      omega
  right_inv := fun y => by
    by_cases hy : y = d
    · subst hy
      simp
    · simp only [hy, ↓reduceDIte]
      have hne0 : (succFin (q.invFun (predAbove d y hy))).val ≠ 0 := by
        simp [succFin]
      simp only [hne0, ↓reduceDIte]
      have hpred : predNZ (succFin (q.invFun (predAbove d y hy))) hne0 =
          q.invFun (predAbove d y hy) := by
        apply Fin.ext
        simp [predNZ, succFin]
      rw [hpred, q.right_inv, succAbove_predAbove]

theorem unsplitPerm_splitPerm {n : Nat} (p : Perm (n + 1)) :
    unsplitPerm (splitPerm p).1 (splitPerm p).2 = p := by
  apply Perm.ext
  intro x
  unfold unsplitPerm splitPerm
  dsimp only
  by_cases hx : x.val = 0
  · simp only [hx, ↓reduceDIte]
    have hx0 : x = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hx
    rw [hx0]
  · simp only [hx, ↓reduceDIte]
    have hsucc : succFin (predNZ x hx) = x := by
      apply Fin.ext
      simp only [succFin, predNZ]
      omega
    rw [succAbove_predAbove, hsucc]

theorem splitPerm_unsplitPerm {n : Nat} (d : Fin (n + 1)) (q : Perm n) :
    splitPerm (unsplitPerm d q) = (d, q) := by
  have h1 : (splitPerm (unsplitPerm d q)).1 = d := rfl
  have h2 : (splitPerm (unsplitPerm d q)).2 = q := by
    apply Perm.ext
    intro x
    unfold splitPerm unsplitPerm
    dsimp only
    have hne0 : (succFin x).val ≠ 0 := by simp [succFin]
    simp only [hne0, ↓reduceDIte]
    have hpred : predNZ (succFin x) hne0 = x := by
      apply Fin.ext
      simp [predNZ, succFin]
    simp only [hpred]
    exact predAbove_succAbove d (q.toFun x)
  cases hs : splitPerm (unsplitPerm d q) with
  | mk d' q' =>
    rw [hs] at h1 h2
    simp only at h1 h2
    subst h1; subst h2; rfl

/-- Lehmer-code encoder `Perm n → Fin (fact n)`. -/
def permToIdxN : {n : Nat} → Perm n → Fin (fact n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, p =>
    let dq := splitPerm p
    let r := permToIdxN dq.2
    ⟨dq.1.val * fact n + r.val, by
      have hd : dq.1.val < n + 1 := dq.1.isLt
      have hr : r.val < fact n := r.isLt
      have hmul : (dq.1.val + 1) * fact n ≤ (n + 1) * fact n :=
        Nat.mul_le_mul_right (fact n) hd
      calc
        dq.1.val * fact n + r.val < dq.1.val * fact n + fact n := Nat.add_lt_add_left hr _
        _ = (dq.1.val + 1) * fact n := by rw [Nat.succ_mul]
        _ ≤ (n + 1) * fact n := hmul
        _ = fact (n + 1) := rfl⟩

/-- Lehmer-code decoder `Fin (fact n) → Perm n`. -/
def idxToPermN : {n : Nat} → Fin (fact n) → Perm n
  | 0, _ => Perm.id
  | n + 1, i =>
    let d : Fin (n + 1) := ⟨i.val / fact n, by
      have hpos : 0 < fact n := fact_pos n
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt)⟩
    let r : Fin (fact n) := ⟨i.val % fact n, Nat.mod_lt i.val (fact_pos n)⟩
    unsplitPerm d (idxToPermN r)

theorem idxToPermN_permToIdxN : ∀ {n : Nat} (p : Perm n), idxToPermN (permToIdxN p) = p
  | 0, p => Perm.ext (fun x => Fin.elim0 x)
  | n + 1, p => by
    unfold permToIdxN idxToPermN
    dsimp only
    let d := (splitPerm p).1
    let q := (splitPerm p).2
    let r := permToIdxN q
    have hpos : 0 < fact n := fact_pos n
    have hdiv : (d.val * fact n + r.val) / fact n = d.val := by
      rw [Nat.mul_comm d.val (fact n), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hmod : (d.val * fact n + r.val) % fact n = r.val := by
      rw [Nat.mul_comm d.val (fact n), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hlt : d.val * fact n + r.val < (n + 1) * fact n := (permToIdxN p).isLt
    have hd_eq : (⟨(d.val * fact n + r.val) / fact n,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (fact n) (n + 1)]; exact hlt)⟩ : Fin (n + 1)) = d :=
      Fin.ext hdiv
    have hr_eq : (⟨(d.val * fact n + r.val) % fact n,
      Nat.mod_lt _ hpos⟩ : Fin (fact n)) = r :=
      Fin.ext hmod
    change unsplitPerm ⟨(d.val * fact n + r.val) / fact n, _⟩
      (idxToPermN ⟨(d.val * fact n + r.val) % fact n, _⟩) = p
    rw [hd_eq, hr_eq, idxToPermN_permToIdxN q]
    exact unsplitPerm_splitPerm p

theorem permToIdxN_idxToPermN : ∀ {n : Nat} (i : Fin (fact n)), permToIdxN (idxToPermN i) = i
  | 0, i => by
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    change 0 = i.val
    omega
  | n + 1, i => by
    unfold idxToPermN
    dsimp only
    let d : Fin (n + 1) := ⟨i.val / fact n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt)⟩
    let r : Fin (fact n) := ⟨i.val % fact n, Nat.mod_lt i.val (fact_pos n)⟩
    change permToIdxN (unsplitPerm d (idxToPermN r)) = i
    unfold permToIdxN
    dsimp only
    apply Fin.ext
    dsimp only
    rw [splitPerm_unsplitPerm d (idxToPermN r)]
    dsimp only
    rw [permToIdxN_idxToPermN r]
    dsimp only [d, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i.val (fact n)

theorem splitPerm_id (n : Nat) :
    splitPerm (Perm.id : Perm (n + 1)) = (⟨0, Nat.zero_lt_succ n⟩, Perm.id) := by
  have h1 : (splitPerm (Perm.id : Perm (n + 1))).1 = ⟨0, Nat.zero_lt_succ n⟩ := rfl
  have h2 : (splitPerm (Perm.id : Perm (n + 1))).2 = Perm.id := by
    apply Perm.ext
    intro x
    unfold splitPerm Perm.id predAbove succFin
    dsimp only
    have hnot : ¬ (x.val + 1 < 0) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    omega
  cases hs : splitPerm (Perm.id : Perm (n + 1)) with
  | mk d' q' =>
    rw [hs] at h1 h2
    simp only at h1 h2
    subst h1; subst h2; rfl

theorem permToIdxN_id : ∀ n : Nat, (permToIdxN (Perm.id : Perm n)).val = 0
  | 0 => rfl
  | n + 1 => by
    unfold permToIdxN
    dsimp only
    rw [splitPerm_id n]
    dsimp only
    rw [permToIdxN_id n]
    simp

/-- Specialized Lehmer encoder `Perm8 → Fin 40320`. -/
def permToIdx (p : Perm8) : Fin 40320 :=
  permToIdxN p

/-- Specialized Lehmer decoder `Fin 40320 → Perm8`. -/
def idxToPerm (i : Fin 40320) : Perm8 :=
  @idxToPermN 8 i

theorem idxToPerm_permToIdx (p : Perm8) : idxToPerm (permToIdx p) = p :=
  @idxToPermN_permToIdxN 8 p

theorem permToIdx_idxToPerm (i : Fin 40320) : permToIdx (idxToPerm i) = i :=
  @permToIdxN_idxToPermN 8 i

theorem permToIdx_id : permToIdx Perm8.id = ⟨0, by decide⟩ :=
  Fin.ext (permToIdxN_id 8)

theorem permToIdx_inj {p q : Perm8} (h : permToIdx p = permToIdx q) : p = q := by
  have h' := congrArg idxToPerm h
  rw [idxToPerm_permToIdx, idxToPerm_permToIdx] at h'
  exact h'

/-! ## 3. 3-Bit Representation and the 12 Elementary NCT Generators -/

/-- Extract bit `w ∈ {0, 1, 2}` of a 3-bit state `x : Fin 8`. -/
def getBit (x : Fin 8) (w : Fin 3) : Bool :=
  ((x.val >>> w.val) &&& 1) == 1

/-- Reconstruct a 3-bit state `Fin 8` from its 3 wire bits. -/
def ofBits (b : Fin 3 → Bool) : Fin 8 :=
  let v :=
    (if b ⟨0, by decide⟩ then 1 else 0) +
    (if b ⟨1, by decide⟩ then 2 else 0) +
    (if b ⟨2, by decide⟩ then 4 else 0)
  ⟨v, by
    dsimp only [v]
    cases b ⟨0, by decide⟩ <;> cases b ⟨1, by decide⟩ <;> cases b ⟨2, by decide⟩ <;> decide⟩

theorem getBit_ofBits (b : Fin 3 → Bool) (w : Fin 3) : getBit (ofBits b) w = b w := by
  have h : ∀ b0 b1 b2 : Bool, ∀ w : Fin 3,
      getBit (ofBits (fun i =>
        match i.val with
        | 0 => b0
        | 1 => b1
        | _ => b2)) w =
      (match w.val with
       | 0 => b0
       | 1 => b1
       | _ => b2) := by
    decide
  have hfun : b = fun i : Fin 3 =>
      match i.val with
      | 0 => b ⟨0, by decide⟩
      | 1 => b ⟨1, by decide⟩
      | _ => b ⟨2, by decide⟩ := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  rw [hfun]
  exact h (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (b ⟨2, by decide⟩) w

theorem ofBits_getBit (x : Fin 8) : ofBits (getBit x) = x := by
  revert x
  decide

theorem fin8_eq_of_getBit {x y : Fin 8} (h : ∀ w : Fin 3, getBit x w = getBit y w) : x = y := by
  rw [← ofBits_getBit x, ← ofBits_getBit y]
  congr 1
  exact funext h

/-- Flip wire `t ∈ {0, 1, 2}` of a 3-bit state `x : Fin 8`. -/
def flipBit (x : Fin 8) (t : Fin 3) : Fin 8 :=
  ⟨x.val ^^^ (1 <<< t.val), by
    revert x t
    decide⟩

theorem getBit_flipBit (x : Fin 8) (t w : Fin 3) :
    getBit (flipBit x t) w = if w = t then !(getBit x w) else getBit x w := by
  revert x t w
  decide

theorem flipBit_flipBit (x : Fin 8) (t : Fin 3) : flipBit (flipBit x t) t = x := by
  revert x t
  decide

/-- The 12 elementary 3-bit NCT generators: 3 NOT, 6 CNOT, 3 Toffoli. -/
inductive NctGate : Type where
  | not (t : Fin 3)
  | cnot (c t : Fin 3) (h : c ≠ t)
  | toffoli (t : Fin 3)
  deriving DecidableEq

/-- Explicit enumeration of all 12 elementary 3-bit NCT generators. -/
def allGates : List NctGate :=
  [ .not ⟨0, by decide⟩,
    .not ⟨1, by decide⟩,
    .not ⟨2, by decide⟩,
    .cnot ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
    .cnot ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
    .cnot ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide),
    .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
    .cnot ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide),
    .cnot ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide),
    .toffoli ⟨0, by decide⟩,
    .toffoli ⟨1, by decide⟩,
    .toffoli ⟨2, by decide⟩ ]

theorem allGates_length : allGates.length = 12 := rfl

theorem mem_allGates (g : NctGate) : g ∈ allGates := by
  cases g with
  | not t =>
    match t with
    | ⟨0, _⟩ => simp [allGates]
    | ⟨1, _⟩ => simp [allGates]
    | ⟨2, _⟩ => simp [allGates]
  | cnot c t h =>
    match c, t with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl h
    | ⟨0, _⟩, ⟨1, _⟩ => simp [allGates]
    | ⟨0, _⟩, ⟨2, _⟩ => simp [allGates]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [allGates]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl h
    | ⟨1, _⟩, ⟨2, _⟩ => simp [allGates]
    | ⟨2, _⟩, ⟨0, _⟩ => simp [allGates]
    | ⟨2, _⟩, ⟨1, _⟩ => simp [allGates]
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl h
  | toffoli t =>
    match t with
    | ⟨0, _⟩ => simp [allGates]
    | ⟨1, _⟩ => simp [allGates]
    | ⟨2, _⟩ => simp [allGates]

/-- Control predicate for Toffoli with target `t`: both other wires are `1`. -/
def toffoliCtrl (t : Fin 3) (x : Fin 8) : Bool :=
  match t.val with
  | 0 => getBit x ⟨1, by decide⟩ && getBit x ⟨2, by decide⟩
  | 1 => getBit x ⟨0, by decide⟩ && getBit x ⟨2, by decide⟩
  | _ => getBit x ⟨0, by decide⟩ && getBit x ⟨1, by decide⟩

theorem toffoliCtrl_iff (t : Fin 3) (x : Fin 8) :
    toffoliCtrl t x = true ↔ ∀ w : Fin 3, w ≠ t → getBit x w = true := by
  match t with
  | ⟨0, _⟩ =>
    simp only [toffoliCtrl, Bool.and_eq_true]
    constructor
    · intro ⟨h1, h2⟩ w hw
      match w with
      | ⟨0, _⟩ => exact absurd rfl hw
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    · intro h
      exact ⟨h ⟨1, by decide⟩ (fun heq => by cases heq),
             h ⟨2, by decide⟩ (fun heq => by cases heq)⟩
  | ⟨1, _⟩ =>
    simp only [toffoliCtrl, Bool.and_eq_true]
    constructor
    · intro ⟨h0, h2⟩ w hw
      match w with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact absurd rfl hw
      | ⟨2, _⟩ => exact h2
    · intro h
      exact ⟨h ⟨0, by decide⟩ (fun heq => by cases heq),
             h ⟨2, by decide⟩ (fun heq => by cases heq)⟩
  | ⟨2, _⟩ =>
    simp only [toffoliCtrl, Bool.and_eq_true]
    constructor
    · intro ⟨h0, h1⟩ w hw
      match w with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact absurd rfl hw
    · intro h
      exact ⟨h ⟨0, by decide⟩ (fun heq => by cases heq),
             h ⟨1, by decide⟩ (fun heq => by cases heq)⟩

/-- Action of a single NCT gate on a 3-bit state. -/
def gateFun : NctGate → Fin 8 → Fin 8
  | .not t, x => flipBit x t
  | .cnot c t _, x => if getBit x c then flipBit x t else x
  | .toffoli t, x => if toffoliCtrl t x then flipBit x t else x

theorem toffoliCtrl_flipBit (t : Fin 3) (x : Fin 8) :
    toffoliCtrl t (flipBit x t) = toffoliCtrl t x := by
  revert t x
  decide

theorem gateFun_involutive (g : NctGate) (x : Fin 8) : gateFun g (gateFun g x) = x := by
  cases g with
  | not t => exact flipBit_flipBit x t
  | cnot c t h =>
    simp only [gateFun]
    by_cases hc : getBit x c = true
    · have hfc : getBit (flipBit x t) c = true := by
        rw [getBit_flipBit]
        simp [h, hc]
      simp [hc, hfc, flipBit_flipBit]
    · simp [hc]
  | toffoli t =>
    simp only [gateFun]
    by_cases hc : toffoliCtrl t x = true
    · have hfc : toffoliCtrl t (flipBit x t) = true := by
        rw [toffoliCtrl_flipBit, hc]
      simp [hc, hfc, flipBit_flipBit]
    · simp [hc]

/-- Permutation `Perm8` associated with an elementary NCT gate. -/
def gatePerm (g : NctGate) : Perm8 where
  toFun := gateFun g
  invFun := gateFun g
  left_inv := gateFun_involutive g
  right_inv := gateFun_involutive g

theorem gatePerm_involutive (g : NctGate) :
    Perm8.comp (gatePerm g) (gatePerm g) = Perm8.id :=
  Perm8.ext (gateFun_involutive g)

/-- Semantics of a sequence of NCT gates (leftmost gate applied last, matching `comp (gatePerm g)`). -/
def evalNctCircuit : List NctGate → Perm8
  | [] => Perm8.id
  | g :: gs => Perm8.comp (gatePerm g) (evalNctCircuit gs)

/-- Upper bound: `p` is realizable by an NCT circuit of at most `k` gates. -/
def NctUB (p : Perm8) (k : Nat) : Prop :=
  ∃ L : List NctGate, L.length ≤ k ∧ evalNctCircuit L = p

/-- Lower bound: every NCT circuit realizing `p` has at least `k` gates. -/
def NctLB (p : Perm8) (k : Nat) : Prop :=
  ∀ L : List NctGate, evalNctCircuit L = p → k ≤ L.length

/-- Exact minimum NCT circuit gate count for `p` is `k`. -/
def NctExact (p : Perm8) (k : Nat) : Prop :=
  NctUB p k ∧ NctLB p k

theorem nctExact_unique {p : Perm8} {k1 k2 : Nat}
    (h1 : NctExact p k1) (h2 : NctExact p k2) : k1 = k2 := by
  rcases h1 with ⟨⟨L1, hlen1, hev1⟩, hlb1⟩
  rcases h2 with ⟨⟨L2, hlen2, hev2⟩, hlb2⟩
  have h12 : k1 ≤ k2 := Nat.le_trans (hlb1 L2 hev2) hlen2
  have h21 : k2 ≤ k1 := Nat.le_trans (hlb2 L1 hev1) hlen1
  omega

/-! ## 4. Exact 3-Wire Relabeling (`S_3`) Invariance -/

/-- State permutation on `Fin 8` induced by relabeling wire `w` to wire `σ w`. -/
def wirePermState (σ : WirePerm) : Perm8 where
  toFun := fun x => ofBits (fun w => getBit x (σ.invFun w))
  invFun := fun x => ofBits (fun w => getBit x (σ.toFun w))
  left_inv := fun x => by
    apply fin8_eq_of_getBit
    intro w
    rw [getBit_ofBits, getBit_ofBits, σ.left_inv]
  right_inv := fun x => by
    apply fin8_eq_of_getBit
    intro w
    rw [getBit_ofBits, getBit_ofBits, σ.right_inv]

theorem getBit_wirePermState (σ : WirePerm) (x : Fin 8) (w : Fin 3) :
    getBit ((wirePermState σ).toFun x) w = getBit x (σ.invFun w) :=
  getBit_ofBits _ w

theorem getBit_wirePermState_inv (σ : WirePerm) (x : Fin 8) (w : Fin 3) :
    getBit ((wirePermState σ).invFun x) w = getBit x (σ.toFun w) :=
  getBit_ofBits _ w

theorem wirePermState_inv (σ : WirePerm) :
    wirePermState (Perm.inv σ) = Perm8.inv (wirePermState σ) :=
  Perm8.ext (fun _ => rfl)

/-- Relabel the wires of an NCT gate by `σ ∈ S_3`. -/
def mapGate (σ : WirePerm) : NctGate → NctGate
  | .not t => .not (σ.toFun t)
  | .cnot c t h => .cnot (σ.toFun c) (σ.toFun t) (fun heq => h (σ.toFun_inj heq))
  | .toffoli t => .toffoli (σ.toFun t)

/-- Conjugate a 3-bit permutation `p` by a 3-wire relabeling `σ ∈ S_3`. -/
def wireConj (σ : WirePerm) (p : Perm8) : Perm8 :=
  Perm8.comp (wirePermState σ) (Perm8.comp p (Perm8.inv (wirePermState σ)))

theorem wireConj_id (σ : WirePerm) : wireConj σ Perm8.id = Perm8.id := by
  unfold wireConj
  rw [Perm8.id_comp, Perm8.comp_inv]

theorem wireConj_comp (σ : WirePerm) (p q : Perm8) :
    wireConj σ (Perm8.comp p q) = Perm8.comp (wireConj σ p) (wireConj σ q) := by
  unfold wireConj
  simp only [Perm8.comp_assoc]
  congr 1
  rw [← Perm8.comp_assoc (Perm8.inv (wirePermState σ)), Perm8.inv_comp, Perm8.id_comp]

theorem wireConj_inv_cancel (σ : WirePerm) (p : Perm8) :
    wireConj (Perm.inv σ) (wireConj σ p) = p := by
  unfold wireConj
  rw [wirePermState_inv, Perm8.inv_inv]
  simp only [Perm8.comp_assoc]
  rw [← Perm8.comp_assoc (Perm8.inv (wirePermState σ)) (wirePermState σ),
      Perm8.inv_comp, Perm8.id_comp, Perm8.comp_id]

theorem toffoliCtrl_wirePermState_inv (σ : WirePerm) (t : Fin 3) (y : Fin 8) :
    toffoliCtrl t ((wirePermState σ).invFun y) = toffoliCtrl (σ.toFun t) y := by
  cases hL : toffoliCtrl t ((wirePermState σ).invFun y) <;>
  cases hR : toffoliCtrl (σ.toFun t) y
  · rfl
  · exfalso
    have hR' := (toffoliCtrl_iff (σ.toFun t) y).mp hR
    have hL' : toffoliCtrl t ((wirePermState σ).invFun y) = true := by
      rw [toffoliCtrl_iff]
      intro w hw
      rw [getBit_wirePermState_inv]
      exact hR' (σ.toFun w) (fun heq => hw (σ.toFun_inj heq))
    rw [hL] at hL'
    cases hL'
  · exfalso
    have hL' := (toffoliCtrl_iff t ((wirePermState σ).invFun y)).mp hL
    have hR' : toffoliCtrl (σ.toFun t) y = true := by
      rw [toffoliCtrl_iff]
      intro w hw
      have h1 := hL' (σ.invFun w) (fun heq => by
        apply hw
        have := congrArg σ.toFun heq
        rw [σ.right_inv] at this
        exact this)
      rw [getBit_wirePermState_inv, σ.right_inv] at h1
      exact h1
    rw [hR] at hR'
    cases hR'
  · rfl

theorem wireConj_gatePerm (σ : WirePerm) (g : NctGate) :
    wireConj σ (gatePerm g) = gatePerm (mapGate σ g) := by
  apply Perm8.ext
  intro y
  apply fin8_eq_of_getBit
  intro w
  simp only [wireConj, Perm8.comp, Perm8.inv, Perm.comp, Perm.inv, gatePerm]
  rw [getBit_wirePermState]
  cases g with
  | not t =>
    simp only [mapGate, gateFun, getBit_flipBit, getBit_wirePermState_inv, σ.right_inv]
    by_cases hw : w = σ.toFun t
    · subst hw
      simp [σ.left_inv]
    · have hne : σ.invFun w ≠ t := fun heq => hw (by rw [← heq, σ.right_inv])
      simp [hw, hne]
  | cnot c t h =>
    simp only [mapGate, gateFun]
    rw [getBit_wirePermState_inv]
    by_cases hc : getBit y (σ.toFun c) = true
    · simp only [hc, ↓reduceIte, getBit_flipBit, getBit_wirePermState_inv, σ.right_inv]
      by_cases hw : w = σ.toFun t
      · subst hw
        simp [σ.left_inv]
      · have hne : σ.invFun w ≠ t := fun heq => hw (by rw [← heq, σ.right_inv])
        simp [hw, hne]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, getBit_wirePermState_inv, σ.right_inv]
  | toffoli t =>
    simp only [mapGate, gateFun]
    rw [toffoliCtrl_wirePermState_inv]
    by_cases hc : toffoliCtrl (σ.toFun t) y = true
    · simp only [hc, ↓reduceIte, getBit_flipBit, getBit_wirePermState_inv, σ.right_inv]
      by_cases hw : w = σ.toFun t
      · subst hw
        simp [σ.left_inv]
      · have hne : σ.invFun w ≠ t := fun heq => hw (by rw [← heq, σ.right_inv])
        simp [hw, hne]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, getBit_wirePermState_inv, σ.right_inv]

theorem evalNctCircuit_mapGate (σ : WirePerm) (L : List NctGate) :
    evalNctCircuit (L.map (mapGate σ)) = wireConj σ (evalNctCircuit L) := by
  induction L with
  | nil => exact (wireConj_id σ).symm
  | cons g gs ih =>
    simp only [List.map_cons, evalNctCircuit]
    rw [ih, wireConj_comp, wireConj_gatePerm]

theorem nctUB_wireConj_imp (σ : WirePerm) (p : Perm8) (k : Nat)
    (h : NctUB p k) : NctUB (wireConj σ p) k := by
  rcases h with ⟨L, hlen, hev⟩
  refine ⟨L.map (mapGate σ), ?_, ?_⟩
  · simpa using hlen
  · rw [evalNctCircuit_mapGate, hev]

theorem nctUB_wire_perm_invariant (σ : WirePerm) (p : Perm8) (k : Nat) :
    NctUB (wireConj σ p) k ↔ NctUB p k := by
  constructor
  · intro h
    have h' := nctUB_wireConj_imp (Perm.inv σ) (wireConj σ p) k h
    rwa [wireConj_inv_cancel] at h'
  · exact nctUB_wireConj_imp σ p k

theorem nctLB_wireConj_imp (σ : WirePerm) (p : Perm8) (k : Nat)
    (h : NctLB p k) : NctLB (wireConj σ p) k := by
  intro L hev
  have hev' : evalNctCircuit (L.map (mapGate (Perm.inv σ))) = p := by
    rw [evalNctCircuit_mapGate, hev, wireConj_inv_cancel]
  have hle := h (L.map (mapGate (Perm.inv σ))) hev'
  simpa using hle

theorem nctLB_wire_perm_invariant (σ : WirePerm) (p : Perm8) (k : Nat) :
    NctLB (wireConj σ p) k ↔ NctLB p k := by
  constructor
  · intro h
    have h' := nctLB_wireConj_imp (Perm.inv σ) (wireConj σ p) k h
    rwa [wireConj_inv_cancel] at h'
  · exact nctLB_wireConj_imp σ p k

/-- Exact 3-wire relabeling (`S_3`) invariance of minimum NCT gate count. -/
theorem nct_wire_perm_invariant (σ : WirePerm) (p : Perm8) (k : Nat) :
    NctExact (wireConj σ p) k ↔ NctExact p k := by
  unfold NctExact
  rw [nctUB_wire_perm_invariant, nctLB_wire_perm_invariant]

end Nct3
