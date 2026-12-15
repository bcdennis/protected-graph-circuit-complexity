import RigidityF2

/-!
# ValiantDepthCut: Valiant's (1977) Finite DAG Depth-Halving & GF(2) Matrix-Rigidity Reduction

100% pure `Init`/`Std` Lean 4.36.0 (zero Mathlib, complete machine-checked proofs).

Proves:
1. Fanin-2 GF(2)-linear DAG model (`LinDag`), exact depth `dagDepth`, exact edge list
   `dagEdges` / `numEdges`, and linearity of evaluation (`evalDag_linear`, `evalDag_outputs_linear`).
2. Support / sparsity bound for low-depth DAGs (`nodeSupport_le_two_pow_depth`, `dagMatrix_nnz_le`).
3. Cut-to-rigidity decomposition (`cut_diff_hasRankLe`, `valiant_depth_cut_rigidity`):
   deleting any `r` edges leaving residual depth `≤ d'` decomposes `dagMatrix G = L + S`
   with `HasRankLe L r` and `nnz S ≤ n * 2 ^ d'`.
4. Valiant's MSB-bit edge partition (`msbDiff`, `valiant_bit_partition`) and elementary
   bit-projection depth-halving lemma (`projBits`, `projBits_strict_mono`, `cut_buckets_halve_depth`):
   deleting any `t` of the `k` MSB-difference buckets strictly reduces depth from `< 2 ^ k`
   to `≤ 2 ^ (k - t) - 1`.
5. Pigeonhole `t`-smallest-buckets selection (`exists_small_t_buckets`):
   there exist `t` buckets whose total weight `r` satisfies `k * r ≤ t * numEdges G`.
6. Headline theorems:
   - `valiant_msb_depth_cut`
   - `valiant_dag_depth_halving_rigidity`
   - `valiant_dag_depth_halving_rigidity_pow`
   - `rigidity_implies_dag_size_lb`
-/

namespace SunshotRigidity

/-! ## Section 1: Fanin-2 GF(2)-Linear DAG Model -/

/-- Incoming wire port of a fanin-2 gate. -/
inductive Port where
  | p1
  | p2
  deriving DecidableEq, Repr

/-- Fanin-2 GF(2)-linear DAG on `n` primary inputs (`0 .. n-1`) and `n` designated outputs.
Predecessors strictly precede their target in topological index order, guaranteeing acyclicity. -/
structure LinDag (n : Nat) where
  numNodes : Nat
  hn : n ≤ numNodes
  in1 : Fin numNodes → Option (Fin numNodes)
  in2 : Fin numNodes → Option (Fin numNodes)
  in1_lt : ∀ v : Fin numNodes, ∀ u, in1 v = some u → u.val < v.val
  in2_lt : ∀ v : Fin numNodes, ∀ u, in2 v = some u → u.val < v.val
  input_in1 : ∀ v : Fin numNodes, v.val < n → in1 v = none
  input_in2 : ∀ v : Fin numNodes, v.val < n → in2 v = none
  outputs : Fin n → Fin numNodes

/-- Directed wire (edge) in a fanin-2 `LinDag`, uniquely identified by `(target, port)`. -/
structure DagEdge {n : Nat} (G : LinDag n) where
  target : Fin G.numNodes
  port : Port
  source : Fin G.numNodes
  valid : (match port with | .p1 => G.in1 target | .p2 => G.in2 target) = some source
  deriving DecidableEq

/-- Incoming edges of node `v`. -/
def edgesAtNode {n : Nat} (G : LinDag n) (v : Fin G.numNodes) : List (DagEdge G) :=
  let l1 : List (DagEdge G) := match h1 : G.in1 v with
    | none => []
    | some u => [⟨v, .p1, u, h1⟩]
  let l2 : List (DagEdge G) := match h2 : G.in2 v with
    | none => []
    | some u => [⟨v, .p2, u, h2⟩]
  l1 ++ l2

/-- Edges targeting nodes `< m`. -/
def edgesUpTo {n : Nat} (G : LinDag n) : (m : Nat) → m ≤ G.numNodes → List (DagEdge G)
  | 0, _ => []
  | m + 1, hm => edgesUpTo G m (Nat.le_of_succ_le hm) ++ edgesAtNode G ⟨m, hm⟩

/-- Complete list of directed edges in `G`. -/
def dagEdges {n : Nat} (G : LinDag n) : List (DagEdge G) :=
  edgesUpTo G G.numNodes (Nat.le_refl G.numNodes)

/-- Total number of directed edges in `G`. -/
def numEdges {n : Nat} (G : LinDag n) : Nat :=
  (dagEdges G).length

/-- Residual DAG obtained from `G` by deleting all wires where `cut v port = true`. -/
def cutDag {n : Nat} (G : LinDag n) (cut : Fin G.numNodes → Port → Bool) : LinDag n where
  numNodes := G.numNodes
  hn := G.hn
  in1 := fun v => if cut v .p1 then none else G.in1 v
  in2 := fun v => if cut v .p2 then none else G.in2 v
  in1_lt := fun v u h => by
    split at h
    · cases h
    · exact G.in1_lt v u h
  in2_lt := fun v u h => by
    split at h
    · cases h
    · exact G.in2_lt v u h
  input_in1 := fun v hv => by
    split
    · rfl
    · exact G.input_in1 v hv
  input_in2 := fun v hv => by
    split
    · rfl
    · exact G.input_in2 v hv
  outputs := G.outputs

/-! ### Exact DAG Depth -/

/-- Exact longest directed path length ending at node `v` (0 for primary inputs and source gates). -/
def nodeDepth {n : Nat} (G : LinDag n) (v : Fin G.numNodes) : Nat :=
  let d1 := match h1 : G.in1 v with
    | none => 0
    | some u =>
      have : u.val < v.val := G.in1_lt v u h1
      nodeDepth G u + 1
  let d2 := match h2 : G.in2 v with
    | none => 0
    | some u =>
      have : u.val < v.val := G.in2_lt v u h2
      nodeDepth G u + 1
  max d1 d2
termination_by v.val

/-- Exact depth of `G` (maximum `nodeDepth` over all nodes). -/
def dagDepth {n : Nat} (G : LinDag n) : Nat :=
  maxFin (fun v : Fin G.numNodes => nodeDepth G v)

theorem nodeDepth_unfold {n : Nat} (G : LinDag n) (v : Fin G.numNodes) :
    nodeDepth G v =
      max (match G.in1 v with | none => 0 | some u => nodeDepth G u + 1)
          (match G.in2 v with | none => 0 | some u => nodeDepth G u + 1) := by
  rw [nodeDepth]
  split <;> split <;> simp_all

theorem nodeDepth_input {n : Nat} (G : LinDag n) (v : Fin G.numNodes) (hv : v.val < n) :
    nodeDepth G v = 0 := by
  rw [nodeDepth_unfold G v, G.input_in1 v hv, G.input_in2 v hv]
  rfl

theorem nodeDepth_lt_of_in1 {n : Nat} (G : LinDag n) (v u : Fin G.numNodes) (h : G.in1 v = some u) :
    nodeDepth G u < nodeDepth G v := by
  rw [nodeDepth_unfold G v, h]
  dsimp only
  have hle := Nat.le_max_left (nodeDepth G u + 1)
    (match G.in2 v with | none => 0 | some w => nodeDepth G w + 1)
  omega

theorem nodeDepth_lt_of_in2 {n : Nat} (G : LinDag n) (v u : Fin G.numNodes) (h : G.in2 v = some u) :
    nodeDepth G u < nodeDepth G v := by
  rw [nodeDepth_unfold G v, h]
  dsimp only
  have hle := Nat.le_max_right
    (match G.in1 v with | none => 0 | some w => nodeDepth G w + 1)
    (nodeDepth G u + 1)
  omega

theorem nodeDepth_lt_of_edge {n : Nat} (G : LinDag n) (e : DagEdge G) :
    nodeDepth G e.source < nodeDepth G e.target := by
  cases hp : e.port with
  | p1 =>
    have hv := e.valid
    rw [hp] at hv
    exact nodeDepth_lt_of_in1 G e.target e.source hv
  | p2 =>
    have hv := e.valid
    rw [hp] at hv
    exact nodeDepth_lt_of_in2 G e.target e.source hv

theorem nodeDepth_le_dagDepth {n : Nat} (G : LinDag n) (v : Fin G.numNodes) :
    nodeDepth G v ≤ dagDepth G :=
  le_maxFin (fun w => nodeDepth G w) v

/-! ### Evaluation, Linearity, and Matrix Computed by `LinDag` -/

/-- Standard basis vector `e_j` in `GF(2)^n`. -/
def basisVec {n : Nat} (j : Fin n) : Fin n → Bool :=
  fun k => decide (k = j)

/-- Exact GF(2) evaluation of node `v` on input vector `x : Fin n → Bool`. -/
def evalDag {n : Nat} (G : LinDag n) (x : Fin n → Bool) (v : Fin G.numNodes) : Bool :=
  if hv : v.val < n then
    x ⟨v.val, hv⟩
  else
    let b1 := match h1 : G.in1 v with
      | none => false
      | some u =>
        have : u.val < v.val := G.in1_lt v u h1
        evalDag G x u
    let b2 := match h2 : G.in2 v with
      | none => false
      | some u =>
        have : u.val < v.val := G.in2_lt v u h2
        evalDag G x u
    xor b1 b2
termination_by v.val

/-- The `n × n` GF(2) linear transformation matrix computed by `G`. -/
def dagMatrix {n : Nat} (G : LinDag n) : MatF2 n n :=
  fun i j => evalDag G (basisVec j) (G.outputs i)

theorem evalDag_unfold {n : Nat} (G : LinDag n) (x : Fin n → Bool) (v : Fin G.numNodes) :
    evalDag G x v =
      if hv : v.val < n then
        x ⟨v.val, hv⟩
      else
        xor (match G.in1 v with | none => false | some u => evalDag G x u)
            (match G.in2 v with | none => false | some u => evalDag G x u) := by
  rw [evalDag]
  by_cases hv : v.val < n
  · simp [hv]
  · simp only [hv, ↓reduceDIte]
    split <;> split <;> simp_all

/-- Every node of a `LinDag` computes a GF(2)-linear function of the primary inputs. -/
theorem evalDag_linear {n : Nat} (G : LinDag n) (x : Fin n → Bool) (v : Fin G.numNodes) :
    evalDag G x v = xorFin (fun j : Fin n => evalDag G (basisVec j) v && x j) := by
  -- Strong induction on `v.val`
  have hstrong : ∀ (m : Nat) (v : Fin G.numNodes), v.val < m →
      evalDag G x v = xorFin (fun j : Fin n => evalDag G (basisVec j) v && x j) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv
      rw [evalDag_unfold G x v]
      by_cases hIn : v.val < n
      · simp only [hIn, ↓reduceDIte]
        have hEq : xorFin (fun j : Fin n => evalDag G (basisVec j) v && x j) =
            xorFin (fun j : Fin n => decide (⟨v.val, hIn⟩ = j) && x ⟨v.val, hIn⟩) := by
          apply xorFin_congr
          intro j
          rw [evalDag_unfold G (basisVec j) v]
          simp only [hIn, ↓reduceDIte, basisVec]
          by_cases hj : (⟨v.val, hIn⟩ : Fin n) = j
          · rw [hj]
          · simp [hj]
        rw [hEq, xorFin_single_symm]
      · simp only [hIn, ↓reduceDIte]
        have h1Eq : (match G.in1 v with | none => false | some u => evalDag G x u) =
            xorFin (fun j : Fin n =>
              (match G.in1 v with | none => false | some u => evalDag G (basisVec j) u) && x j) := by
          cases h1 : G.in1 v with
          | none =>
            simp only [Bool.false_and]
            exact (xorFin_false n).symm
          | some u =>
            have hlt : u.val < v.val := G.in1_lt v u h1
            exact ih u (by omega)
        have h2Eq : (match G.in2 v with | none => false | some u => evalDag G x u) =
            xorFin (fun j : Fin n =>
              (match G.in2 v with | none => false | some u => evalDag G (basisVec j) u) && x j) := by
          cases h2 : G.in2 v with
          | none =>
            simp only [Bool.false_and]
            exact (xorFin_false n).symm
          | some u =>
            have hlt : u.val < v.val := G.in2_lt v u h2
            exact ih u (by omega)
        rw [h1Eq, h2Eq, ← xorFin_xor]
        apply xorFin_congr
        intro j
        rw [evalDag_unfold G (basisVec j) v]
        simp only [hIn, ↓reduceDIte]
        exact (Bool.and_xor_distrib_right _ _ _).symm
  exact hstrong (v.val + 1) v (Nat.lt_succ_self v.val)

/-- Output evaluation equals the matrix-vector product `(dagMatrix G) * x` over GF(2). -/
theorem evalDag_outputs_linear {n : Nat} (G : LinDag n) (x : Fin n → Bool) (i : Fin n) :
    evalDag G x (G.outputs i) = xorFin (fun j : Fin n => dagMatrix G i j && x j) :=
  evalDag_linear G x (G.outputs i)

/-! ## Section 2: Support / Sparsity Bound for Low-Depth Fanin-2 DAGs -/

/-- Any node `v` in a fanin-2 `LinDag` depends on at most `2 ^ (nodeDepth G v)` primary inputs. -/
theorem nodeSupport_le_two_pow_depth {n : Nat} (G : LinDag n) (v : Fin G.numNodes) :
    countFin (fun j : Fin n => evalDag G (basisVec j) v) ≤ 2 ^ (nodeDepth G v) := by
  have hstrong : ∀ (m : Nat) (v : Fin G.numNodes), v.val < m →
      countFin (fun j : Fin n => evalDag G (basisVec j) v) ≤ 2 ^ (nodeDepth G v) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv
      by_cases hIn : v.val < n
      · have hEq : countFin (fun j : Fin n => evalDag G (basisVec j) v) =
            countFin (fun j : Fin n => decide (⟨v.val, hIn⟩ = j)) := by
          apply countFin_congr
          intro j
          rw [evalDag_unfold G (basisVec j) v]
          simp [hIn, basisVec]
        rw [hEq, countFin_single_symm, nodeDepth_input G v hIn]
        exact Nat.le_refl 1
      · let f1 : Fin n → Bool := fun j =>
          match G.in1 v with | none => false | some u => evalDag G (basisVec j) u
        let f2 : Fin n → Bool := fun j =>
          match G.in2 v with | none => false | some u => evalDag G (basisVec j) u
        have hEq : countFin (fun j : Fin n => evalDag G (basisVec j) v) =
            countFin (fun j : Fin n => xor (f1 j) (f2 j)) := by
          apply countFin_congr
          intro j
          rw [evalDag_unfold G (basisVec j) v]
          simp only [hIn, ↓reduceDIte, f1, f2]
        rw [hEq]
        have hxor := countFin_xor_le f1 f2
        cases h1 : G.in1 v <;> cases h2 : G.in2 v
        · have hf1 : countFin f1 = 0 := by
            rw [countFin_congr (g := fun _ => false) (fun j => by simp [f1, h1])]
            exact countFin_false n
          have hf2 : countFin f2 = 0 := by
            rw [countFin_congr (g := fun _ => false) (fun j => by simp [f2, h2])]
            exact countFin_false n
          have hpos : 0 < 2 ^ nodeDepth G v := Nat.two_pow_pos _
          omega
        · rename_i u2
          have hf1 : countFin f1 = 0 := by
            rw [countFin_congr (g := fun _ => false) (fun j => by simp [f1, h1])]
            exact countFin_false n
          have hlt2 : u2.val < v.val := G.in2_lt v u2 h2
          have hih2 : countFin f2 ≤ 2 ^ nodeDepth G u2 := by
            have hcf : countFin f2 = countFin (fun j => evalDag G (basisVec j) u2) :=
              countFin_congr (fun j => by simp [f2, h2])
            rw [hcf]
            exact ih u2 (by omega)
          have hd2 : nodeDepth G u2 < nodeDepth G v := nodeDepth_lt_of_in2 G v u2 h2
          have hpow : 2 ^ nodeDepth G u2 ≤ 2 ^ nodeDepth G v :=
            Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hd2)
          omega
        · rename_i u1
          have hf2 : countFin f2 = 0 := by
            rw [countFin_congr (g := fun _ => false) (fun j => by simp [f2, h2])]
            exact countFin_false n
          have hlt1 : u1.val < v.val := G.in1_lt v u1 h1
          have hih1 : countFin f1 ≤ 2 ^ nodeDepth G u1 := by
            have hcf : countFin f1 = countFin (fun j => evalDag G (basisVec j) u1) :=
              countFin_congr (fun j => by simp [f1, h1])
            rw [hcf]
            exact ih u1 (by omega)
          have hd1 : nodeDepth G u1 < nodeDepth G v := nodeDepth_lt_of_in1 G v u1 h1
          have hpow : 2 ^ nodeDepth G u1 ≤ 2 ^ nodeDepth G v :=
            Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hd1)
          omega
        · rename_i u1 u2
          have hlt1 : u1.val < v.val := G.in1_lt v u1 h1
          have hlt2 : u2.val < v.val := G.in2_lt v u2 h2
          have hih1 : countFin f1 ≤ 2 ^ nodeDepth G u1 := by
            have hcf : countFin f1 = countFin (fun j => evalDag G (basisVec j) u1) :=
              countFin_congr (fun j => by simp [f1, h1])
            rw [hcf]
            exact ih u1 (by omega)
          have hih2 : countFin f2 ≤ 2 ^ nodeDepth G u2 := by
            have hcf : countFin f2 = countFin (fun j => evalDag G (basisVec j) u2) :=
              countFin_congr (fun j => by simp [f2, h2])
            rw [hcf]
            exact ih u2 (by omega)
          have hd1 : nodeDepth G u1 < nodeDepth G v := nodeDepth_lt_of_in1 G v u1 h1
          have hd2 : nodeDepth G u2 < nodeDepth G v := nodeDepth_lt_of_in2 G v u2 h2
          have hdpos : 1 ≤ nodeDepth G v := by omega
          have hpow1 : 2 ^ nodeDepth G u1 ≤ 2 ^ (nodeDepth G v - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hpow2 : 2 ^ nodeDepth G u2 ≤ 2 ^ (nodeDepth G v - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hsplit : 2 ^ (nodeDepth G v - 1) + 2 ^ (nodeDepth G v - 1) = 2 ^ nodeDepth G v := by
            cases hd : nodeDepth G v with
            | zero => omega
            | succ d' =>
              simp only [Nat.add_sub_cancel, Nat.pow_succ]
              omega
          omega
  exact hstrong (v.val + 1) v (Nat.lt_succ_self v.val)

/-- A fanin-2 `LinDag` of depth `dagDepth H` computes a matrix with at most `n * 2 ^ (dagDepth H)`
non-zero entries. -/
theorem dagMatrix_nnz_le {n : Nat} (H : LinDag n) :
    nnz (dagMatrix H) ≤ n * 2 ^ (dagDepth H) := by
  unfold nnz rowNnz dagMatrix
  apply sumFin_le_const (2 ^ dagDepth H)
  intro i
  have h1 := nodeSupport_le_two_pow_depth H (H.outputs i)
  have h2 := nodeDepth_le_dagDepth H (H.outputs i)
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) h2)

/-! ## Section 3: Cut-to-Rigidity Factorization Decomposition -/

/-- List XOR fold helper. -/
def xorList {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => xor (f a) (xorList f as)

theorem xorList_congr {α : Type} {L : List α} {f g : α → Bool} (h : ∀ a ∈ L, f a = g a) :
    xorList f L = xorList g L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [xorList]
    rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

theorem xorList_false {α : Type} (L : List α) : xorList (fun _ => false) L = false := by
  induction L with
  | nil => rfl
  | cons _ as ih => simp [xorList, ih]

theorem xorList_append {α : Type} (L1 L2 : List α) (f : α → Bool) :
    xorList f (L1 ++ L2) = xor (xorList f L1) (xorList f L2) := by
  induction L1 with
  | nil => simp [xorList]
  | cons a as ih =>
    simp only [List.cons_append, xorList, ih]
    exact (Bool.xor_assoc _ _ _).symm

theorem xorList_filter {α : Type} (L : List α) (p f : α → Bool) :
    xorList f (L.filter p) = xorList (fun a => p a && f a) L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, xorList]
    cases hp : p a <;> simp [xorList, ih]

theorem xorList_eq_xorFin {α : Type} (L : List α) (f : α → Bool) :
    xorList f L = xorFin (fun i : Fin L.length => f L[i.val]) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [xorList, ih]
    rw [xorFin_split_at (⟨0, Nat.zero_lt_succ as.length⟩ : Fin (as.length + 1))]
    congr 1

/-- Parity of directed paths in residual DAG `H` from node `w` to node `v`.
Equivalently, the output at `v` when a unit GF(2) impulse is injected at node `w`. -/
def impulseEval {n : Nat} (H : LinDag n) (w v : Fin H.numNodes) : Bool :=
  let base := decide (v = w)
  let b1 := match h1 : H.in1 v with
    | none => false
    | some u =>
      have : u.val < v.val := H.in1_lt v u h1
      impulseEval H w u
  let b2 := match h2 : H.in2 v with
    | none => false
    | some u =>
      have : u.val < v.val := H.in2_lt v u h2
      impulseEval H w u
  xor base (xor b1 b2)
termination_by v.val

/-- The list of edges of `G` deleted by `cut`. -/
def cutEdgeList {n : Nat} (G : LinDag n) (cut : Fin G.numNodes → Port → Bool) : List (DagEdge G) :=
  (dagEdges G).filter (fun e => cut e.target e.port)

theorem impulseEval_unfold {n : Nat} (H : LinDag n) (w v : Fin H.numNodes) :
    impulseEval H w v =
      xor (decide (v = w))
          (xor (match H.in1 v with | none => false | some u => impulseEval H w u)
               (match H.in2 v with | none => false | some u => impulseEval H w u)) := by
  rw [impulseEval]
  split <;> split <;> simp_all

theorem edgesAtNode_target {n : Nat} (G : LinDag n) (w : Fin G.numNodes) :
    ∀ e ∈ edgesAtNode G w, e.target = w := by
  intro e he
  unfold edgesAtNode at he
  simp only [List.mem_append] at he
  rcases he with h1 | h2
  · split at h1
    · cases h1
    · simp at h1; rw [h1]
  · split at h2
    · cases h2
    · simp at h2; rw [h2]

theorem edgesUpTo_target_lt {n : Nat} (G : LinDag n) :
    ∀ (m : Nat) (hm : m ≤ G.numNodes),
      ∀ e ∈ edgesUpTo G m hm, e.target.val < m := by
  intro m
  induction m with
  | zero => intro _ e he; cases he
  | succ m ih =>
    intro hm e he
    simp only [edgesUpTo, List.mem_append] at he
    rcases he with hleft | hright
    · have := ih (Nat.le_of_succ_le hm) e hleft
      omega
    · have hEq := edgesAtNode_target G ⟨m, hm⟩ e hright
      have hval : e.target.val = m := by rw [hEq]
      omega

theorem xorList_edgesAtNode_self {n : Nat} (G : LinDag n)
    (cut : Fin G.numNodes → Port → Bool) (x : Fin n → Bool) (v : Fin G.numNodes) :
    xorList (fun e => cut e.target e.port && (decide (v = e.target) && evalDag G x e.source))
      (edgesAtNode G v) =
    xor (match G.in1 v with | none => false | some u => if cut v .p1 then evalDag G x u else false)
        (match G.in2 v with | none => false | some u => if cut v .p2 then evalDag G x u else false) := by
  unfold edgesAtNode
  rw [xorList_append]
  have h1 : xorList (fun e : DagEdge G => cut e.target e.port && (decide (v = e.target) && evalDag G x e.source))
      (match h1 : G.in1 v with | none => ([] : List (DagEdge G)) | some u => [⟨v, .p1, u, h1⟩]) =
      (match G.in1 v with | none => false | some u => if cut v .p1 then evalDag G x u else false) := by
    split <;> rename_i h1
    · simp [h1, xorList]
    · simp only [h1, xorList, decide_true, Bool.true_and, Bool.xor_false]
      cases cut v .p1 <;> rfl
  have h2 : xorList (fun e : DagEdge G => cut e.target e.port && (decide (v = e.target) && evalDag G x e.source))
      (match h2 : G.in2 v with | none => ([] : List (DagEdge G)) | some u => [⟨v, .p2, u, h2⟩]) =
      (match G.in2 v with | none => false | some u => if cut v .p2 then evalDag G x u else false) := by
    split <;> rename_i h2
    · simp [h2, xorList]
    · simp only [h2, xorList, decide_true, Bool.true_and, Bool.xor_false]
      cases cut v .p2 <;> rfl
  rw [h1, h2]

theorem xorList_cutEdges_at_node {n : Nat} (G : LinDag n)
    (cut : Fin G.numNodes → Port → Bool) (x : Fin n → Bool) (v : Fin G.numNodes) :
    xorList (fun e => decide (v = e.target) && evalDag G x e.source) (cutEdgeList G cut) =
    xor (match G.in1 v with | none => false | some u => if cut v .p1 then evalDag G x u else false)
        (match G.in2 v with | none => false | some u => if cut v .p2 then evalDag G x u else false) := by
  unfold cutEdgeList dagEdges
  rw [xorList_filter]
  let f : DagEdge G → Bool := fun e =>
    cut e.target e.port && (decide (v = e.target) && evalDag G x e.source)
  have hbelow : ∀ (m : Nat) (hm : m ≤ G.numNodes), m ≤ v.val →
      xorList f (edgesUpTo G m hm) = false := by
    intro m hm hle
    rw [xorList_congr (g := fun _ => false)]
    · exact xorList_false _
    · intro e he
      have hlt := edgesUpTo_target_lt G m hm e he
      have hne : v ≠ e.target := fun heq => by rw [heq] at hle; omega
      simp [f, hne]
  have habove : ∀ (m : Nat) (hm : m ≤ G.numNodes), v.val < m →
      xorList f (edgesUpTo G m hm) = xorList f (edgesAtNode G v) := by
    intro m
    induction m with
    | zero => intro _ hlt; omega
    | succ m ih =>
      intro hm hlt
      simp only [edgesUpTo, xorList_append]
      by_cases hEq : v.val = m
      · have hfin : (⟨m, hm⟩ : Fin G.numNodes) = v := Fin.ext hEq.symm
        rw [hbelow m (Nat.le_of_succ_le hm) (by omega), hfin]
        simp
      · have hlt' : v.val < m := by omega
        rw [ih (Nat.le_of_succ_le hm) hlt']
        have hzero : xorList f (edgesAtNode G ⟨m, hm⟩) = false := by
          rw [xorList_congr (g := fun _ => false)]
          · exact xorList_false _
          · intro e he
            have ht := edgesAtNode_target G ⟨m, hm⟩ e he
            have hne : v ≠ e.target := by
              intro heq
              have hval : v.val = m := congrArg Fin.val (heq.trans ht)
              omega
            simp [f, hne]
        rw [hzero]
        simp
  rw [habove G.numNodes (Nat.le_refl _) v.isLt]
  exact xorList_edgesAtNode_self G cut x v

/-- Exact telescoping cut identity: the difference between `G` and `cutDag G cut` at any node `v`
equals the XOR over all cut edges `e` of `(impulse response from e.target to v in cutDag) * (source value in G)`. -/
theorem cut_diff_eval {n : Nat} (G : LinDag n) (cut : Fin G.numNodes → Port → Bool)
    (x : Fin n → Bool) (v : Fin G.numNodes) :
    xor (evalDag G x v) (evalDag (cutDag G cut) x v) =
    xorFin (fun c : Fin (cutEdgeList G cut).length =>
      impulseEval (cutDag G cut) (cutEdgeList G cut)[c.val].target v &&
      evalDag G x (cutEdgeList G cut)[c.val].source) := by
  let H := cutDag G cut
  let C := cutEdgeList G cut
  have hstrong : ∀ (m : Nat) (v : Fin G.numNodes), v.val < m →
      xor (evalDag G x v) (evalDag H x v) =
      xorFin (fun c : Fin C.length =>
        impulseEval H C[c.val].target v && evalDag G x C[c.val].source) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv
      by_cases hIn : v.val < n
      · rw [evalDag_unfold G x v, evalDag_unfold H x v]
        simp only [hIn, ↓reduceDIte, Bool.xor_self]
        symm
        rw [xorFin_congr (g := fun _ => false)]
        · exact xorFin_false C.length
        · intro c
          rw [impulseEval_unfold H C[c.val].target v]
          have hin1 : H.in1 v = none := H.input_in1 v hIn
          have hin2 : H.in2 v = none := H.input_in2 v hIn
          simp only [hin1, hin2, Bool.xor_false]
          have hneH : (v : Fin H.numNodes) ≠ C[c.val].target := by
            intro heq
            have hval := C[c.val].valid
            rw [← heq] at hval
            cases hp : C[c.val].port with
            | p1 => rw [hp] at hval; rw [G.input_in1 v hIn] at hval; cases hval
            | p2 => rw [hp] at hval; rw [G.input_in2 v hIn] at hval; cases hval
          exact congrArg (· && evalDag G x C[c.val].source) (decide_eq_false hneH)
      · -- Internal node: expand `impulseEval H C[c].target v` on RHS
        have hRHS : xorFin (fun c : Fin C.length =>
              impulseEval H C[c.val].target v && evalDag G x C[c.val].source) =
            xor (xorFin (fun c : Fin C.length =>
                  decide (v = C[c.val].target) && evalDag G x C[c.val].source))
              (xor (xorFin (fun c : Fin C.length =>
                      (match H.in1 v with | none => false | some u => impulseEval H C[c.val].target u) &&
                      evalDag G x C[c.val].source))
                   (xorFin (fun c : Fin C.length =>
                      (match H.in2 v with | none => false | some u => impulseEval H C[c.val].target u) &&
                      evalDag G x C[c.val].source))) := by
          rw [← xorFin_xor, ← xorFin_xor]
          apply xorFin_congr
          intro c
          rw [impulseEval_unfold H C[c.val].target v]
          rw [Bool.and_xor_distrib_right, Bool.and_xor_distrib_right]
          rfl
        rw [hRHS]
        -- Term 0: direct cut edges targeting `v`
        have hT0 : xorFin (fun c : Fin C.length =>
              decide (v = C[c.val].target) && evalDag G x C[c.val].source) =
            xor (match G.in1 v with | none => false | some u => if cut v .p1 then evalDag G x u else false)
                (match G.in2 v with | none => false | some u => if cut v .p2 then evalDag G x u else false) := by
          rw [← xorList_eq_xorFin C (fun e => decide (v = e.target) && evalDag G x e.source)]
          exact xorList_cutEdges_at_node G cut x v
        -- Term 1: propagation through port 1 of `H`
        have hT1 : xorFin (fun c : Fin C.length =>
              (match H.in1 v with | none => false | some u => impulseEval H C[c.val].target u) &&
              evalDag G x C[c.val].source) =
            (match H.in1 v with | none => false | some u => xor (evalDag G x u) (evalDag H x u)) := by
          cases hh1 : H.in1 v with
          | none =>
            simp only [Bool.false_and]
            exact xorFin_false C.length
          | some u =>
            have hlt : u.val < v.val := H.in1_lt v u hh1
            exact (ih u (by omega)).symm
        -- Term 2: propagation through port 2 of `H`
        have hT2 : xorFin (fun c : Fin C.length =>
              (match H.in2 v with | none => false | some u => impulseEval H C[c.val].target u) &&
              evalDag G x C[c.val].source) =
            (match H.in2 v with | none => false | some u => xor (evalDag G x u) (evalDag H x u)) := by
          cases hh2 : H.in2 v with
          | none =>
            simp only [Bool.false_and]
            exact xorFin_false C.length
          | some u =>
            have hlt : u.val < v.val := H.in2_lt v u hh2
            exact (ih u (by omega)).symm
        rw [hT0, hT1, hT2]
        -- Expand LHS
        rw [evalDag_unfold G x v, evalDag_unfold H x v]
        simp only [hIn, ↓reduceDIte]
        -- Combine port 1 and port 2 cleanly
        have hp1 : xor (match G.in1 v with | none => false | some u => evalDag G x u)
                       (match H.in1 v with | none => false | some u => evalDag H x u) =
                   xor (match G.in1 v with | none => false | some u => if cut v .p1 then evalDag G x u else false)
                       (match H.in1 v with | none => false | some u => xor (evalDag G x u) (evalDag H x u)) := by
          simp only [H, cutDag]
          cases G.in1 v with
          | none => cases cut v .p1 <;> rfl
          | some u => cases cut v .p1 <;> simp
        have hp2 : xor (match G.in2 v with | none => false | some u => evalDag G x u)
                       (match H.in2 v with | none => false | some u => evalDag H x u) =
                   xor (match G.in2 v with | none => false | some u => if cut v .p2 then evalDag G x u else false)
                       (match H.in2 v with | none => false | some u => xor (evalDag G x u) (evalDag H x u)) := by
          simp only [H, cutDag]
          cases G.in2 v with
          | none => cases cut v .p2 <;> rfl
          | some u => cases cut v .p2 <;> simp
        -- Rearrange 4-way XOR: `(g1 ^^ g2) ^^ (h1 ^^ h2) = (g1 ^^ h1) ^^ (g2 ^^ h2)`
        have hrearr : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
          intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
        rw [hrearr, hp1, hp2, hrearr]
  exact hstrong (v.val + 1) v (Nat.lt_succ_self v.val)

/-- Deleting `r = (cutEdgeList G cut).length` edges from `G` changes `dagMatrix G` by a matrix
of exact GF(2) factorization rank at most `r`. -/
theorem cut_diff_hasRankLe {n : Nat} (G : LinDag n) (cut : Fin G.numNodes → Port → Bool) :
    HasRankLe (matAdd (dagMatrix G) (dagMatrix (cutDag G cut))) (cutEdgeList G cut).length := by
  let H := cutDag G cut
  let C := cutEdgeList G cut
  let U : MatF2 n C.length := fun i c => impulseEval H C[c.val].target (G.outputs i)
  let V : MatF2 C.length n := fun c j => evalDag G (basisVec j) C[c.val].source
  refine ⟨U, V, ?_⟩
  funext i j
  exact cut_diff_eval G cut (basisVec j) (G.outputs i)

/-- Cut-to-Rigidity Decomposition Theorem:
any edge cut `cut` of size `r = (cutEdgeList G cut).length` reducing residual depth to `≤ d'`
yields a GF(2) rigidity upper bound `RigidityUB (dagMatrix G) r (n * 2 ^ d')`. -/
theorem valiant_depth_cut_rigidity {n : Nat} (G : LinDag n) (cut : Fin G.numNodes → Port → Bool)
    (d' : Nat) (hd : dagDepth (cutDag G cut) ≤ d') :
    RigidityUB (dagMatrix G) (cutEdgeList G cut).length (n * 2 ^ d') := by
  let H := cutDag G cut
  let L := matAdd (dagMatrix G) (dagMatrix H)
  let S := dagMatrix H
  refine ⟨L, S, cut_diff_hasRankLe G cut, ?_, ?_⟩
  · exact (matAdd_cancel_right (dagMatrix G) (dagMatrix H)).symm
  · have h1 := dagMatrix_nnz_le H
    have h2 : 2 ^ dagDepth H ≤ 2 ^ d' := Nat.pow_le_pow_right (by omega) hd
    exact Nat.le_trans h1 (Nat.mul_le_mul_left n h2)

/-! ## Section 4: Valiant's MSB-Bit Edge Partition & `projBits` Depth-Halving -/

/-- Most significant bit position `< k` where `a` and `b` differ (0 if identical on `< k`). -/
def msbDiff : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    if a.testBit k != b.testBit k then k
    else msbDiff k a b

theorem msbDiff_mod (k a b : Nat) :
    msbDiff k (a % 2 ^ k) (b % 2 ^ k) = msbDiff k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [msbDiff]
    have hta : (a % 2 ^ (k + 1)).testBit k = a.testBit k := by
      rw [Nat.testBit_mod_two_pow]; simp
    have htb : (b % 2 ^ (k + 1)).testBit k = b.testBit k := by
      rw [Nat.testBit_mod_two_pow]; simp
    rw [hta, htb]
    split
    · rfl
    · have hma : (a % 2 ^ (k + 1)) % 2 ^ k = a % 2 ^ k := by
        rw [Nat.mod_mod_of_dvd]
        exact ⟨2, by rw [Nat.pow_succ]⟩
      have hmb : (b % 2 ^ (k + 1)) % 2 ^ k = b % 2 ^ k := by
        rw [Nat.mod_mod_of_dvd]
        exact ⟨2, by rw [Nat.pow_succ]⟩
      calc
        msbDiff k (a % 2 ^ (k + 1)) (b % 2 ^ (k + 1))
            = msbDiff k ((a % 2 ^ (k + 1)) % 2 ^ k) ((b % 2 ^ (k + 1)) % 2 ^ k) := (ih _ _).symm
        _ = msbDiff k (a % 2 ^ k) (b % 2 ^ k) := by rw [hma, hmb]
        _ = msbDiff k a b := ih a b

theorem div_two_pow_eq_of_testBit {k a : Nat} (ha : a < 2 ^ (k + 1)) :
    a / 2 ^ k = if a.testBit k then 1 else 0 := by
  have hlt2 : a / 2 ^ k < 2 := by
    rw [Nat.pow_succ] at ha
    exact Nat.div_lt_of_lt_mul ha
  have htb : a.testBit k = decide ((a / 2 ^ k) % 2 = 1) := by
    have h1 : a.testBit k = (a / 2 ^ k).testBit 0 := by
      rw [Nat.testBit_div_two_pow]; simp
    rw [h1, Nat.testBit_zero]
  rw [htb]
  by_cases h0 : a / 2 ^ k = 0
  · simp [h0]
  · have h1 : a / 2 ^ k = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero h0)
    simp [h1]

theorem mod_lt_of_lt_and_bit_eq {k a b : Nat}
    (hab : a < b) (hb : b < 2 ^ (k + 1)) (hbit : a.testBit k = b.testBit k) :
    a % 2 ^ k < b % 2 ^ k := by
  have ha : a < 2 ^ (k + 1) := Nat.lt_trans hab hb
  have hda : a / 2 ^ k = b / 2 ^ k := by
    rw [div_two_pow_eq_of_testBit ha, div_two_pow_eq_of_testBit hb, hbit]
  have h1 := Nat.div_add_mod a (2 ^ k)
  have h2 := Nat.div_add_mod b (2 ^ k)
  rw [hda] at h1
  omega

theorem msbDiff_lt : ∀ (k a b : Nat), a < b → b < 2 ^ k → msbDiff k a b < k := by
  intro k
  induction k with
  | zero => intro a b hab hb; simp at hb; omega
  | succ k ih =>
    intro a b hab hb
    simp only [msbDiff]
    by_cases hdiff : a.testBit k = b.testBit k
    · simp only [hdiff, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hmodlt := mod_lt_of_lt_and_bit_eq hab hb hdiff
      have hmodb : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
      have hrec := ih (a % 2 ^ k) (b % 2 ^ k) hmodlt hmodb
      rw [msbDiff_mod] at hrec
      omega
    · have hbne : (a.testBit k != b.testBit k) = true := by
        cases ha : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
      simp only [hbne, ↓reduceIte]
      exact Nat.lt_succ_self k

theorem msbDiff_bits : ∀ (k a b : Nat), a < b → b < 2 ^ k →
    a.testBit (msbDiff k a b) = false ∧ b.testBit (msbDiff k a b) = true := by
  intro k
  induction k with
  | zero => intro a b hab hb; simp at hb; omega
  | succ k ih =>
    intro a b hab hb
    simp only [msbDiff]
    by_cases hdiff : a.testBit k = b.testBit k
    · simp only [hdiff, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hmodlt := mod_lt_of_lt_and_bit_eq hab hb hdiff
      have hmodb : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
      have hrec := ih (a % 2 ^ k) (b % 2 ^ k) hmodlt hmodb
      rw [msbDiff_mod] at hrec
      have hlt := msbDiff_lt k (a % 2 ^ k) (b % 2 ^ k) hmodlt hmodb
      rw [msbDiff_mod] at hlt
      rcases hrec with ⟨h1, h2⟩
      rw [Nat.testBit_mod_two_pow] at h1 h2
      simp only [hlt, decide_true, Bool.true_and] at h1 h2
      exact ⟨h1, h2⟩
    · have hbne : (a.testBit k != b.testBit k) = true := by
        cases ha : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
      simp only [hbne, ↓reduceIte]
      have ha : a < 2 ^ (k + 1) := Nat.lt_trans hab hb
      have hda := div_two_pow_eq_of_testBit ha
      have hdb := div_two_pow_eq_of_testBit hb
      have h1 := Nat.div_add_mod a (2 ^ k)
      have h2 := Nat.div_add_mod b (2 ^ k)
      have hma : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
      have hmb : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
      cases hta : a.testBit k <;> cases htb : b.testBit k
      · exact absurd (hta.trans htb.symm) hdiff
      · exact ⟨rfl, rfl⟩
      · simp only [hta, ↓reduceIte] at hda
        simp only [htb, Bool.false_eq_true, ↓reduceIte] at hdb
        rw [hda] at h1; rw [hdb] at h2
        simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] at h1 h2
        omega
      · exact absurd (hta.trans htb.symm) hdiff

theorem msbDiff_above_eq : ∀ (k a b j : Nat),
    msbDiff k a b < j → j < k → a.testBit j = b.testBit j := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hjk; omega
  | succ k ih =>
    intro a b j hlt hjk
    simp only [msbDiff] at hlt
    by_cases hdiff : a.testBit k = b.testBit k
    · simp only [hdiff, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hlt
      by_cases hjeq : j = k
      · rw [hjeq]; exact hdiff
      · exact ih a b j hlt (by omega)
    · have hbne : (a.testBit k != b.testBit k) = true := by
        cases ha : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
      simp only [hbne, ↓reduceIte] at hlt
      omega

/-- Number of kept bit positions `< k`. -/
def countKeep (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countKeep keep k + (if keep k then 1 else 0)

/-- Projection of `x` onto the kept bit positions `< k`, packed tightly into `0 .. 2^(countKeep keep k) - 1`. -/
def projBits (keep : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    if keep k then
      projBits keep k x + (if x.testBit k then 2 ^ (countKeep keep k) else 0)
    else
      projBits keep k x

theorem projBits_mod (keep : Nat → Bool) (k x : Nat) :
    projBits keep k (x % 2 ^ k) = projBits keep k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [projBits]
    have htb : (x % 2 ^ (k + 1)).testBit k = x.testBit k := by
      rw [Nat.testBit_mod_two_pow]; simp
    have hmod : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k := by
      rw [Nat.mod_mod_of_dvd]
      exact ⟨2, by rw [Nat.pow_succ]⟩
    have hrec : projBits keep k (x % 2 ^ (k + 1)) = projBits keep k x := by
      calc
        projBits keep k (x % 2 ^ (k + 1))
            = projBits keep k ((x % 2 ^ (k + 1)) % 2 ^ k) := (ih _).symm
        _ = projBits keep k (x % 2 ^ k) := by rw [hmod]
        _ = projBits keep k x := ih x
    rw [htb, hrec]

theorem projBits_lt (keep : Nat → Bool) (k x : Nat) :
    projBits keep k x < 2 ^ (countKeep keep k) := by
  induction k with
  | zero => simp [projBits, countKeep]
  | succ k ih =>
    simp only [projBits, countKeep]
    cases hk : keep k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
    · simp only [↓reduceIte]
      have hpow : 2 ^ (countKeep keep k + 1) = 2 ^ countKeep keep k + 2 ^ countKeep keep k := by
        rw [Nat.pow_succ]; omega
      cases x.testBit k <;> simp <;> omega

/-- Core Valiant depth-halving monotonicity lemma:
for ANY `a < b < 2 ^ k`, if the bit `msbDiff k a b` is NOT deleted (`keep (msbDiff k a b) = true`),
then `projBits keep k a < projBits keep k b`! -/
theorem projBits_strict_mono (keep : Nat → Bool) :
    ∀ (k a b : Nat), a < b → b < 2 ^ k → keep (msbDiff k a b) = true →
      projBits keep k a < projBits keep k b := by
  intro k
  induction k with
  | zero => intro a b hab hb _; simp at hb; omega
  | succ k ih =>
    intro a b hab hb hkeep
    simp only [projBits]
    by_cases hbit : a.testBit k = b.testBit k
    · have hmsb : msbDiff (k + 1) a b = msbDiff k a b := by
        simp [msbDiff, hbit]
      rw [hmsb] at hkeep
      have hmodlt := mod_lt_of_lt_and_bit_eq hab hb hbit
      have hmodb : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
      have hkeep' : keep (msbDiff k (a % 2 ^ k) (b % 2 ^ k)) = true := by
        rw [msbDiff_mod]; exact hkeep
      have hrec := ih (a % 2 ^ k) (b % 2 ^ k) hmodlt hmodb hkeep'
      rw [projBits_mod, projBits_mod] at hrec
      rw [hbit]
      split <;> omega
    · have hbne : (a.testBit k != b.testBit k) = true := by
        cases ha : a.testBit k <;> cases hb' : b.testBit k <;> simp_all
      have hmsb : msbDiff (k + 1) a b = k := by
        simp [msbDiff, hbne]
      rw [hmsb] at hkeep
      have hbits := msbDiff_bits (k + 1) a b hab hb
      rw [hmsb] at hbits
      rcases hbits with ⟨ha0, hb1⟩
      simp only [hkeep, ha0, hb1, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      have hlt := projBits_lt keep k a
      omega

/-! ## Section 5: MSB Bucket Partition, Depth-Halving, and Pigeonhole Selection -/

/-- Cut predicate deleting all edges whose `msbDiff k (depth u) (depth v)` is selected by `sel`. -/
def msbBucketCut {n : Nat} (G : LinDag n) (k : Nat) (sel : Fin k → Bool) :
    Fin G.numNodes → Port → Bool :=
  fun v p =>
    match (match p with | .p1 => G.in1 v | .p2 => G.in2 v) with
    | none => false
    | some u =>
      let b := msbDiff k (nodeDepth G u) (nodeDepth G v)
      if hb : b < k then sel ⟨b, hb⟩ else false

/-- Bucket `b` of edges in `G`: edges `(u → v)` with `msbDiff k (depth u) (depth v) = b`. -/
def bucketEdges {n : Nat} (G : LinDag n) (k : Nat) (b : Fin k) : List (DagEdge G) :=
  (dagEdges G).filter (fun e => msbDiff k (nodeDepth G e.source) (nodeDepth G e.target) == b.val)

/-- Number of edges in MSB bucket `b`. -/
def bucketSize {n : Nat} (G : LinDag n) (k : Nat) (b : Fin k) : Nat :=
  (bucketEdges G k b).length

/-- Generic list partition identity: summing filter lengths over all values `b : Fin k`
equals the total list length when every element maps into `< k`. -/
theorem sumFin_filter_length {α : Type} (k : Nat) (f : α → Nat) (L : List α)
    (hbound : ∀ x ∈ L, f x < k) :
    sumFin (fun b : Fin k => (L.filter (fun x => f x == b.val)).length) = L.length := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    exact sumFin_zero k
  | cons a as ih =>
    have ha : f a < k := hbound a (List.Mem.head _)
    have has : ∀ x ∈ as, f x < k := fun x hx => hbound x (List.Mem.tail _ hx)
    have hsplit : ∀ b : Fin k,
        ((a :: as).filter (fun x => f x == b.val)).length =
        (if f a == b.val then 1 else 0) + (as.filter (fun x => f x == b.val)).length := by
      intro b
      simp only [List.filter_cons]
      split <;> simp <;> omega
    rw [sumFin_congr hsplit, sumFin_add, ih has]
    have hsingle : sumFin (fun b : Fin k => if f a == b.val then 1 else 0) = 1 := by
      let b0 : Fin k := ⟨f a, ha⟩
      have hEq : sumFin (fun b : Fin k => if f a == b.val then 1 else 0) =
          countFin (fun b : Fin k => decide (b = b0)) := by
        have hgen : ∀ (m : Nat) (g : Fin m → Bool),
            sumFin (fun i : Fin m => if g i then 1 else 0) = countFin g := by
          intro m g
          induction m with
          | zero => rfl
          | succ m ihm => simp only [sumFin, countFin, ihm]
        rw [← hgen k (fun b : Fin k => decide (b = b0))]
        apply sumFin_congr
        intro b
        by_cases h : b = b0
        · subst h; simp [b0]
        · have hne : f a ≠ b.val := fun heq => h (Fin.ext heq.symm)
          simp [h, beq_iff_eq, hne]
      rw [hEq, countFin_single b0]
    rw [hsingle]
    simp [Nat.add_comm]

/-- Generic subset-of-buckets filter identity: the number of elements `x ∈ L` with `sel (f x) = true`
equals the sum of bucket sizes over `sel b = true`. -/
theorem sumFin_selected_filter_length {α : Type} (k : Nat) (f : α → Nat) (sel : Fin k → Bool)
    (L : List α) (hbound : ∀ x ∈ L, f x < k) :
    sumFin (fun b : Fin k => if sel b then (L.filter (fun x => f x == b.val)).length else 0) =
    (L.filter (fun x => if hx : f x < k then sel ⟨f x, hx⟩ else false)).length := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    rw [sumFin_congr (g := fun _ => 0) (fun b => by split <;> rfl)]
    exact sumFin_zero k
  | cons a as ih =>
    have ha : f a < k := hbound a (List.Mem.head _)
    have has : ∀ x ∈ as, f x < k := fun x hx => hbound x (List.Mem.tail _ hx)
    have hsplit : ∀ b : Fin k,
        (if sel b then ((a :: as).filter (fun x => f x == b.val)).length else 0) =
        (if sel b && (f a == b.val) then 1 else 0) +
        (if sel b then (as.filter (fun x => f x == b.val)).length else 0) := by
      intro b
      simp only [List.filter_cons]
      cases hsb : sel b <;> cases hfb : (f a == b.val) <;> simp <;> omega
    rw [sumFin_congr hsplit, sumFin_add, ih has]
    simp only [List.filter_cons, ha, ↓reduceDIte]
    cases hsel : sel ⟨f a, ha⟩
    · have hzero : sumFin (fun b : Fin k => if sel b && (f a == b.val) then 1 else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero k
        · intro b
          by_cases hfb : f a = b.val
          · have hbEq : b = ⟨f a, ha⟩ := Fin.ext hfb.symm
            rw [hbEq, hsel]; rfl
          · have hbf : (f a == b.val) = false := beq_false_of_ne hfb
            simp [hbf]
      rw [hzero]
      simp
    · have hone : sumFin (fun b : Fin k => if sel b && (f a == b.val) then 1 else 0) = 1 := by
        let b0 : Fin k := ⟨f a, ha⟩
        have hgen : ∀ (m : Nat) (g : Fin m → Bool),
            sumFin (fun i : Fin m => if g i then 1 else 0) = countFin g := by
          intro m g
          induction m with
          | zero => rfl
          | succ m ihm => simp only [sumFin, countFin, ihm]
        have hEq : sumFin (fun b : Fin k => if sel b && (f a == b.val) then 1 else 0) =
            countFin (fun b : Fin k => decide (b = b0)) := by
          rw [← hgen k (fun b : Fin k => decide (b = b0))]
          apply sumFin_congr
          intro b
          by_cases h : b = b0
          · subst h; simp [b0, hsel]
          · have hne : f a ≠ b.val := fun heq => h (Fin.ext heq.symm)
            have hbf : (f a == b.val) = false := beq_false_of_ne hne
            simp [h, hbf]
        rw [hEq, countFin_single b0]
      rw [hone]
      simp [Nat.add_comm]

/-- Valiant's Bit-Partition Lemma: when `dagDepth G < 2 ^ k`, the `k` MSB-difference buckets
partition all `numEdges G` edges of `G` with zero overlap and zero missed edges. -/
theorem valiant_bit_partition {n : Nat} (G : LinDag n) (k : Nat) (hdepth : dagDepth G < 2 ^ k) :
    sumFin (bucketSize G k) = numEdges G := by
  unfold bucketSize bucketEdges numEdges
  apply sumFin_filter_length k (fun e : DagEdge G => msbDiff k (nodeDepth G e.source) (nodeDepth G e.target))
  intro e _
  have hlt := nodeDepth_lt_of_edge G e
  have hbd : nodeDepth G e.target < 2 ^ k := Nat.lt_of_le_of_lt (nodeDepth_le_dagDepth G e.target) hdepth
  exact msbDiff_lt k (nodeDepth G e.source) (nodeDepth G e.target) hlt hbd

theorem cutEdgeList_msbBucketCut_length {n : Nat} (G : LinDag n) (k : Nat)
    (hdepth : dagDepth G < 2 ^ k) (sel : Fin k → Bool) :
    (cutEdgeList G (msbBucketCut G k sel)).length =
    sumFin (fun b : Fin k => if sel b then bucketSize G k b else 0) := by
  unfold cutEdgeList bucketSize bucketEdges
  symm
  rw [sumFin_selected_filter_length k
        (fun e : DagEdge G => msbDiff k (nodeDepth G e.source) (nodeDepth G e.target))
        sel (dagEdges G)]
  · congr 1
    apply List.filter_congr
    intro e _
    unfold msbBucketCut
    have hv := e.valid
    rw [hv]
  · intro e _
    have hlt := nodeDepth_lt_of_edge G e
    have hbd : nodeDepth G e.target < 2 ^ k := Nat.lt_of_le_of_lt (nodeDepth_le_dagDepth G e.target) hdepth
    exact msbDiff_lt k (nodeDepth G e.source) (nodeDepth G e.target) hlt hbd

theorem countKeep_eq_sub_countFin (k : Nat) (sel : Fin k → Bool) :
    countKeep (fun b => if hb : b < k then !sel ⟨b, hb⟩ else true) k = k - countFin sel := by
  let keep : Nat → Bool := fun b => if hb : b < k then !sel ⟨b, hb⟩ else true
  have hgen : ∀ (m : Nat) (hm : m ≤ k),
      countKeep keep m + countFin (fun i : Fin m => sel ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [countKeep, countFin, Fin.val_castSucc]
      have h1 := ih (Nat.le_of_succ_le hm)
      have hlt : m < k := hm
      have hk : keep m = !sel ⟨m, hlt⟩ := by simp [keep, hlt]
      rw [hk]
      by_cases hs : sel ⟨m, hlt⟩ = true
      · simp [hs]; omega
      · have hsf : sel ⟨m, hlt⟩ = false := Bool.eq_false_iff.mpr hs
        simp [hsf]; omega
  have hfull := hgen k (Nat.le_refl k)
  have hcf : countFin (fun i : Fin k => sel ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl k)⟩) =
      countFin sel := countFin_congr (fun i => rfl)
  rw [hcf] at hfull
  change countKeep keep k = k - countFin sel
  omega

/-- Valiant's Depth-Halving Theorem:
deleting ANY `t = countFin sel` MSB-difference buckets reduces the residual DAG depth from
`< 2 ^ k` down to `≤ 2 ^ (k - t) - 1` (strictly `< 2 ^ (k - t)`). -/
theorem cut_buckets_halve_depth {n : Nat} (G : LinDag n) (k : Nat)
    (hdepth : dagDepth G < 2 ^ k) (sel : Fin k → Bool) :
    dagDepth (cutDag G (msbBucketCut G k sel)) ≤ 2 ^ (k - countFin sel) - 1 ∧
    dagDepth (cutDag G (msbBucketCut G k sel)) < 2 ^ (k - countFin sel) := by
  let cut := msbBucketCut G k sel
  let H := cutDag G cut
  let keep : Nat → Bool := fun b => if hb : b < k then !sel ⟨b, hb⟩ else true
  -- Prove `nodeDepth H v ≤ projBits keep k (nodeDepth G v)` by strong induction on `v.val`
  have hnode : ∀ (m : Nat) (v : Fin G.numNodes), v.val < m →
      nodeDepth H v ≤ projBits keep k (nodeDepth G v) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv
      rw [nodeDepth_unfold H v]
      apply Nat.max_le.mpr
      constructor
      · cases hh1 : H.in1 v with
        | none => exact Nat.zero_le _
        | some u =>
          have hltv : u.val < v.val := H.in1_lt v u hh1
          have hih := ih u (by omega)
          -- Since `H.in1 v = some u`, `cut v .p1 = false` and `G.in1 v = some u`
          have hcutf : cut v .p1 = false ∧ G.in1 v = some u := by
            simp only [H, cutDag] at hh1
            split at hh1
            · cases hh1
            · rename_i hnc
              exact ⟨Bool.eq_false_iff.mpr hnc, hh1⟩
          rcases hcutf with ⟨hcf, hg1⟩
          have hdlt : nodeDepth G u < nodeDepth G v := nodeDepth_lt_of_in1 G v u hg1
          have hdbd : nodeDepth G v < 2 ^ k := Nat.lt_of_le_of_lt (nodeDepth_le_dagDepth G v) hdepth
          have hmlt : msbDiff k (nodeDepth G u) (nodeDepth G v) < k :=
            msbDiff_lt k (nodeDepth G u) (nodeDepth G v) hdlt hdbd
          have hkeepTrue : keep (msbDiff k (nodeDepth G u) (nodeDepth G v)) = true := by
            simp only [cut, msbBucketCut, hg1, hmlt, ↓reduceDIte] at hcf
            simp only [keep, hmlt, ↓reduceDIte, hcf, Bool.not_false]
          have hproj := projBits_strict_mono keep k (nodeDepth G u) (nodeDepth G v) hdlt hdbd hkeepTrue
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hih hproj)
      · cases hh2 : H.in2 v with
        | none => exact Nat.zero_le _
        | some u =>
          have hltv : u.val < v.val := H.in2_lt v u hh2
          have hih := ih u (by omega)
          have hcutf : cut v .p2 = false ∧ G.in2 v = some u := by
            simp only [H, cutDag] at hh2
            split at hh2
            · cases hh2
            · rename_i hnc
              exact ⟨Bool.eq_false_iff.mpr hnc, hh2⟩
          rcases hcutf with ⟨hcf, hg2⟩
          have hdlt : nodeDepth G u < nodeDepth G v := nodeDepth_lt_of_in2 G v u hg2
          have hdbd : nodeDepth G v < 2 ^ k := Nat.lt_of_le_of_lt (nodeDepth_le_dagDepth G v) hdepth
          have hmlt : msbDiff k (nodeDepth G u) (nodeDepth G v) < k :=
            msbDiff_lt k (nodeDepth G u) (nodeDepth G v) hdlt hdbd
          have hkeepTrue : keep (msbDiff k (nodeDepth G u) (nodeDepth G v)) = true := by
            simp only [cut, msbBucketCut, hg2, hmlt, ↓reduceDIte] at hcf
            simp only [keep, hmlt, ↓reduceDIte, hcf, Bool.not_false]
          have hproj := projBits_strict_mono keep k (nodeDepth G u) (nodeDepth G v) hdlt hdbd hkeepTrue
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hih hproj)
  have hck : countKeep keep k = k - countFin sel := countKeep_eq_sub_countFin k sel
  have hle : dagDepth H ≤ 2 ^ (k - countFin sel) - 1 := by
    unfold dagDepth
    apply maxFin_le
    intro v
    have h1 := hnode (v.val + 1) v (Nat.lt_succ_self v.val)
    have h2 : projBits keep k (nodeDepth G v) < 2 ^ (k - countFin sel) := by
      rw [← hck]
      exact projBits_lt keep k (nodeDepth G v)
    omega
  have hpos : 0 < 2 ^ (k - countFin sel) := Nat.two_pow_pos _
  change dagDepth H ≤ 2 ^ (k - countFin sel) - 1 ∧ dagDepth H < 2 ^ (k - countFin sel)
  exact ⟨hle, by omega⟩

/-! ### Pigeonhole Selection of `t` Smallest Buckets -/

/-- Every non-empty `Fin (k + 1) → Nat` attains a global minimum. -/
theorem exists_min_fin : ∀ (k : Nat) (w : Fin (k + 1) → Nat),
    ∃ b0 : Fin (k + 1), ∀ b : Fin (k + 1), w b0 ≤ w b := by
  intro k
  induction k with
  | zero =>
    intro w
    refine ⟨⟨0, Nat.lt_succ_self 0⟩, fun b => ?_⟩
    have hb : b = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    rw [hb]
    exact Nat.le_refl _
  | succ k ih =>
    intro w
    rcases ih (fun i : Fin (k + 1) => w i.castSucc) with ⟨b0, hb0⟩
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    by_cases hcmp : w b0.castSucc ≤ w last
    · refine ⟨b0.castSucc, fun b => ?_⟩
      by_cases hb : b.val = k + 1
      · have hEq : b = last := Fin.ext hb
        rw [hEq]; exact hcmp
      · have hlt : b.val < k + 1 := by omega
        let b' : Fin (k + 1) := ⟨b.val, hlt⟩
        have hEq : b = b'.castSucc := Fin.ext rfl
        rw [hEq]
        exact hb0 b'
    · refine ⟨last, fun b => ?_⟩
      by_cases hb : b.val = k + 1
      · have hEq : b = last := Fin.ext hb
        rw [hEq]; exact Nat.le_refl _
      · have hlt : b.val < k + 1 := by omega
        let b' : Fin (k + 1) := ⟨b.val, hlt⟩
        have hEq : b = b'.castSucc := Fin.ext rfl
        rw [hEq]
        have h1 := hb0 b'
        omega

/-- Pigeonhole `t`-Smallest-Buckets Selection:
for ANY `k : Nat`, `t ≤ k`, and weights `w : Fin k → Nat`, there exists a selector
`sel : Fin k → Bool` of exact cardinality `countFin sel = t` whose selected weight `r`
satisfies `k * r ≤ t * sumFin w`. -/
theorem exists_small_t_buckets :
    ∀ (t k : Nat) (w : Fin k → Nat), t ≤ k →
      ∃ sel : Fin k → Bool,
        countFin sel = t ∧
        k * sumFin (fun b => if sel b then w b else 0) ≤ t * sumFin w := by
  intro t
  induction t with
  | zero =>
    intro k w _
    refine ⟨fun _ => false, countFin_false k, ?_⟩
    simp [sumFin_zero]
  | succ t ih =>
    intro k w htk
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        have ht0 : t = 0 := by omega
        subst ht0
        refine ⟨fun _ => true, countFin_true 1, ?_⟩
        simp
      | succ k'' =>
        let m := k'' + 1
        have hmDef : m = k'' + 1 := rfl
        have htm : t ≤ m := by omega
        -- `k = m + 1` with `m ≥ 1` and `t ≤ m`
        rcases exists_min_fin m w with ⟨b0, hb0⟩
        let w' : Fin m → Nat := fun i => w (skipIdx b0 i)
        rcases ih m w' htm with ⟨sel', hcount', hbound'⟩
        let sel : Fin (m + 1) → Bool := fun b =>
          if hb : b = b0 then true else sel' (unskipIdx b0 b hb)
        have hsel_b0 : sel b0 = true := by simp [sel]
        have hsel_skip : ∀ i : Fin m, sel (skipIdx b0 i) = sel' i := by
          intro i
          simp only [sel, skipIdx_ne b0 i, ↓reduceDIte, unskipIdx_skipIdx]
        refine ⟨sel, ?_, ?_⟩
        · rw [countFin_split_at b0 sel, hsel_b0]
          rw [countFin_congr (g := sel') (fun i => hsel_skip i), hcount']
          simp [Nat.add_comm]
        · -- Algebra:
          -- `T = w b0 + T'`, `S = w b0 + S'`, `(m + 1) * w b0 ≤ T`, `m * S' ≤ t * T'`
          let T := sumFin w
          let T' := sumFin w'
          let S' := sumFin (fun i : Fin m => if sel' i then w' i else 0)
          have hT : T = w b0 + T' := sumFin_split_at b0 w
          have hS : sumFin (fun b : Fin (m + 1) => if sel b then w b else 0) = w b0 + S' := by
            rw [sumFin_split_at b0 (fun b => if sel b then w b else 0), hsel_b0]
            simp only [↓reduceIte]
            congr 1
            apply sumFin_congr
            intro i
            simp only [hsel_skip i, w']
          have hmin : (m + 1) * w b0 ≤ T := sumFin_ge_const (w b0) w hb0
          change (m + 1) * sumFin (fun b : Fin (m + 1) => if sel b then w b else 0) ≤ (t + 1) * T
          rw [hS]
          -- Show `m * ((m + 1) * (w b0 + S')) ≤ m * ((t + 1) * T)` and cancel `m > 0`
          have hmpos : 0 < m := by omega
          apply Nat.le_of_mul_le_mul_left _ hmpos
          have h1 : m * ((m + 1) * (w b0 + S')) =
              m * ((m + 1) * w b0) + (m + 1) * (m * S') := by
            rw [Nat.mul_add, Nat.mul_add]
            have hcomm : m * ((m + 1) * S') = (m + 1) * (m * S') := by
              rw [← Nat.mul_assoc, Nat.mul_comm m (m + 1), Nat.mul_assoc]
            rw [hcomm]
          have h2 : m * ((m + 1) * w b0) + (m + 1) * (m * S') ≤
              m * ((m + 1) * w b0) + (m + 1) * (t * T') :=
            Nat.add_le_add_left (Nat.mul_le_mul_left (m + 1) hbound') _
          have h3 : m * ((m + 1) * w b0) + (m + 1) * (t * T') =
              (m - t) * ((m + 1) * w b0) + t * ((m + 1) * T) := by
            have hT' : (m + 1) * w b0 + (m + 1) * T' = (m + 1) * T := by
              rw [hT, Nat.mul_add]
            have hstep1 : m * ((m + 1) * w b0) =
                (m - t) * ((m + 1) * w b0) + t * ((m + 1) * w b0) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel htm]
            have hstep2 : (m + 1) * (t * T') = t * ((m + 1) * T') := by
              rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) t, Nat.mul_assoc]
            rw [hstep1, hstep2, Nat.add_assoc, ← Nat.mul_add, hT']
          have h4 : (m - t) * ((m + 1) * w b0) + t * ((m + 1) * T) ≤
              (m - t) * T + t * ((m + 1) * T) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left (m - t) hmin) _
          have h5 : (m - t) * T + t * ((m + 1) * T) = m * ((t + 1) * T) := by
            have hmt : m - t + t * (m + 1) = m * (t + 1) := by
              have h1' : t * (m + 1) = t * m + t := Nat.mul_succ t m
              have h2' : m * (t + 1) = m * t + m := Nat.mul_succ m t
              rw [h1', h2', Nat.mul_comm t m]
              omega
            rw [← Nat.mul_assoc t (m + 1) T, ← Nat.add_mul, hmt, Nat.mul_assoc]
          exact Nat.le_trans (Nat.le_of_eq h1)
            (Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq h3) (Nat.le_trans h4 (Nat.le_of_eq h5))))

/-! ## Section 6: Headline Valiant Depth-Halving & Matrix-Rigidity Reduction Theorems -/

/-- Valiant's MSB Depth-Halving Cut Theorem:
for any fanin-2 `LinDag` `G` with `dagDepth G < 2 ^ k` and any `t ≤ k`, there exists an edge cut
`cut` removing `r = (cutEdgeList G cut).length` edges such that:
- `k * r ≤ t * numEdges G`, AND
- `dagDepth (cutDag G cut) ≤ 2 ^ (k - t) - 1` (strictly `< 2 ^ (k - t)`). -/
theorem valiant_msb_depth_cut {n : Nat} (G : LinDag n) (k t : Nat)
    (htk : t ≤ k) (hdepth : dagDepth G < 2 ^ k) :
    ∃ cut : Fin G.numNodes → Port → Bool,
      k * (cutEdgeList G cut).length ≤ t * numEdges G ∧
      dagDepth (cutDag G cut) ≤ 2 ^ (k - t) - 1 ∧
      dagDepth (cutDag G cut) < 2 ^ (k - t) := by
  rcases exists_small_t_buckets t k (bucketSize G k) htk with ⟨sel, hcount, hbound⟩
  refine ⟨msbBucketCut G k sel, ?_, ?_⟩
  · rw [cutEdgeList_msbBucketCut_length G k hdepth sel]
    rw [← valiant_bit_partition G k hdepth]
    exact hbound
  · have hhalve := cut_buckets_halve_depth G k hdepth sel
    rw [hcount] at hhalve
    exact hhalve

/-- **Main Headline Theorem (Valiant 1977 Finite DAG Depth-Halving to GF(2) Matrix Rigidity):**
For any fanin-2 GF(2)-linear DAG `G` on `n` inputs/outputs with `dagDepth G < 2 ^ k` (`k ≥ 1`)
and any `t ≤ k`, there exists a rank budget `r` with `k * r ≤ t * numEdges G` such that:
`RigidityUB (dagMatrix G) r (n * 2 ^ (2 ^ (k - t) - 1))`. -/
theorem valiant_dag_depth_halving_rigidity {n : Nat} (G : LinDag n) (k t : Nat)
    (_hk : 1 ≤ k) (htk : t ≤ k) (hdepth : dagDepth G < 2 ^ k) :
    ∃ r : Nat,
      k * r ≤ t * numEdges G ∧
      RigidityUB (dagMatrix G) r (n * 2 ^ (2 ^ (k - t) - 1)) := by
  rcases valiant_msb_depth_cut G k t htk hdepth with ⟨cut, hcutBound, hcutDepth, _⟩
  refine ⟨(cutEdgeList G cut).length, hcutBound, ?_⟩
  exact valiant_depth_cut_rigidity G cut (2 ^ (k - t) - 1) hcutDepth

/-- Relaxed `2 ^ (2 ^ (k - t))` sparsity form of Valiant's depth-halving rigidity theorem. -/
theorem valiant_dag_depth_halving_rigidity_pow {n : Nat} (G : LinDag n) (k t : Nat)
    (hk : 1 ≤ k) (htk : t ≤ k) (hdepth : dagDepth G < 2 ^ k) :
    ∃ r : Nat,
      k * r ≤ t * numEdges G ∧
      RigidityUB (dagMatrix G) r (n * 2 ^ (2 ^ (k - t))) := by
  rcases valiant_dag_depth_halving_rigidity G k t hk htk hdepth with ⟨r, hr, hUB⟩
  refine ⟨r, hr, rigidityUB_mono_sparsity hUB ?_⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.sub_le _ 1

/-- **Contrapositive Circuit Size Lower Bound (Valiant's Program):**
If `dagMatrix G` satisfies a GF(2) rigidity lower bound
`RigidityLB (dagMatrix G) r (n * 2 ^ (2 ^ (k - t) - 1) + 1)`
and `dagDepth G < 2 ^ k` (`k ≥ 1`, `t ≤ k`), then `k * r < t * numEdges G`
(in fact `k * (r + 1) ≤ t * numEdges G`), giving a super-linear wire-count lower bound
for log-depth circuits computing rigid matrices! -/
theorem rigidity_implies_dag_size_lb {n : Nat} (G : LinDag n) (k t r : Nat)
    (hk : 1 ≤ k) (htk : t ≤ k) (hdepth : dagDepth G < 2 ^ k)
    (hLB : RigidityLB (dagMatrix G) r (n * 2 ^ (2 ^ (k - t) - 1) + 1)) :
    k * r < t * numEdges G ∧ k * (r + 1) ≤ t * numEdges G := by
  rcases valiant_dag_depth_halving_rigidity G k t hk htk hdepth with ⟨r0, hr0, hUB⟩
  have hrlt : r < r0 := by
    by_cases hle : r0 ≤ r
    · exact absurd (rigidityUB_mono_rank hUB hle) (fun h => rigidity_ub_lb_contradiction h hLB)
    · omega
  have h1 : k * (r + 1) ≤ k * r0 := Nat.mul_le_mul_left k hrlt
  have h2 : k * (r + 1) ≤ t * numEdges G := Nat.le_trans h1 hr0
  have h3 : k * r < k * (r + 1) := by
    rw [Nat.mul_succ]
    omega
  exact ⟨Nat.lt_of_lt_of_le h3 h2, h2⟩

end SunshotRigidity
