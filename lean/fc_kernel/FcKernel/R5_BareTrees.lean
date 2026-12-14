/-
  FcKernel/R5_BareTrees.lean
  Formalization of Round-4 Theorem 4:
    1. Monotone circuit variable-mapping & variable-substitution combinators (`monUB_mapVars`,
       `monUB_substVar`), and bare matching-factorization UB for `δ(G) ≥ 1` (`bareMatchingUB`).
    2. **Bare Spider 2/3-Ratio Separation (`bare_spider_exact`, `bareSpiderGraph_matching_ub`):**
       For all `m ≥ 2`, `ExactComplexity (coverFn (bareSpiderGraph m)) (2 * m - 1)`,
       while `bareMatchingUB (bareSpiderGraph m) = 3 * m - 1` (asymptotic ratio `2 / 3`).
    3. **Bare Radius-2 Interior Tree Formula (`bare_radius2_tree_exact`):**
       For any bare tree `T` whose interior `I = treeInterior T = V(T) \ (L(T) ∪ N(L(T)))`
       induces `T'` on `≥ 1` vertices (in particular any connected tree on `≥ 2` vertices)
       with every `w ∈ I` having `k_w ≥ 1` neighbors in `N(L(T))`:
         `ExactComplexity (coverFn T) (|L(T)| + ∑_{w ∈ I} (k_w - 1) + T'.phi)`.
  Pure Lean 4.36.0 (`Init`/`Std` only): ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`.
-/

import FcKernel.Theorem7

namespace FcKernel

open Classical

/-! ## Section 1: Monotone Circuit Combinators (`monUB_mapVars`, `monUB_substVar`, `bareMatchingUB`) -/

def mapWire {α β : Type} (φ : α → β) : Wire α → Wire β
  | .const b => .const b
  | .var x   => .var (φ x)
  | .gate i  => .gate i

def mapLit {α β : Type} (φ : α → β) (l : Lit α) : Lit β :=
  ⟨mapWire φ l.wire, l.neg⟩

def mapGate {α β : Type} (φ : α → β) (g : Gate α) : Gate β :=
  ⟨g.op, mapLit φ g.lhs, mapLit φ g.rhs⟩

def mapCircuit {α β : Type} (φ : α → β) (C : Circuit α) : Circuit β where
  size := C.size
  gate i := mapGate φ (C.gate i)
  out := mapLit φ C.out

theorem mapWire_lt {α β : Type} (φ : α → β) {w : Wire α} {i : Nat} (h : w.lt i) :
    (mapWire φ w).lt i := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j => exact h

theorem mapCircuit_wf {α β : Type} (φ : α → β) {C : Circuit α} (hwf : C.WellFormed) :
    (mapCircuit φ C).WellFormed := by
  refine ⟨fun i hi => ?_, mapWire_lt φ hwf.2⟩
  have ⟨hl, hr⟩ := hwf.1 i hi
  exact ⟨mapWire_lt φ hl, mapWire_lt φ hr⟩

theorem mapCircuit_mon {α β : Type} (φ : α → β) {C : Circuit α} (hmon : C.IsMonotone) :
    (mapCircuit φ C).IsMonotone :=
  ⟨fun i hi => hmon.1 i hi, hmon.2⟩

theorem mapCircuit_evalGate {α β : Type} (φ : α → β) {C : Circuit α} (hwf : C.WellFormed)
    (env : β → Bool) :
    ∀ i < C.size, (mapCircuit φ C).evalGate env i = C.evalGate (fun a => env (φ a)) i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hwf' := mapCircuit_wf φ hwf
    rw [Circuit.evalGate_eq hwf' env hi, Circuit.evalGate_eq hwf _ hi]
    have hg : (mapCircuit φ C).gate i = mapGate φ (C.gate i) := rfl
    rw [hg]
    simp only [mapGate]
    have hlit : ∀ l : Lit α, l.wire.lt i →
        (mapCircuit φ C).evalLit env (mapLit φ l) = C.evalLit (fun a => env (φ a)) l := by
      intro l hl
      cases hw : l.wire with
      | const b => simp [mapLit, mapWire, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [mapLit, mapWire, Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hl
        have hj : j < i := hl
        simp only [mapLit, mapWire, Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih j hj (Nat.lt_trans hj hi))
    have ⟨hl, hr⟩ := hwf.1 i hi
    rw [hlit _ hl, hlit _ hr]

theorem mapCircuit_eval {α β : Type} (φ : α → β) {C : Circuit α} (hwf : C.WellFormed)
    (env : β → Bool) :
    (mapCircuit φ C).eval env = C.eval (fun a => env (φ a)) := by
  change (mapCircuit φ C).evalLit env (mapLit φ C.out) = C.evalLit (fun a => env (φ a)) C.out
  cases hw : C.out.wire with
  | const b => simp [mapLit, mapWire, Circuit.evalLit, Circuit.evalWire, hw]
  | var x => simp [mapLit, mapWire, Circuit.evalLit, Circuit.evalWire, hw]
  | gate j =>
    have hj : j < C.size := by have h := hwf.2; rw [hw] at h; exact h
    simp only [mapLit, mapWire, Circuit.evalLit, Circuit.evalWire, hw]
    exact congrArg (fun v => xor v C.out.neg) (mapCircuit_evalGate φ hwf env j hj)

theorem monUB_mapVars {α β : Type} (φ : α → β) {f : BoolFn α} {s : Nat} (h : MonUB f s) :
    MonUB (fun env => f (fun a => env (φ a))) s := by
  rcases h with ⟨C, hwf, hmon, hev, hsz⟩
  refine ⟨mapCircuit φ C, mapCircuit_wf φ hwf, mapCircuit_mon φ hmon, ?_, hsz⟩
  funext env
  rw [mapCircuit_eval φ hwf env, hev]

/-- Substitute variable `x` in monotone circuit `C1` by the output of monotone circuit `C2`,
    adding only `C2.size` gates (shared DAG wire, regardless of `x`'s fanout in `C1`). -/
def substVarWire {α : Type} [DecidableEq α] (x : α) (d : Nat) (rep : Wire α) : Wire α → Wire α
  | .const b => .const b
  | .var y   => if y = x then rep else .var y
  | .gate i  => .gate (i + d)

def substVarLit {α : Type} [DecidableEq α] (x : α) (d : Nat) (rep : Wire α) (l : Lit α) : Lit α :=
  ⟨substVarWire x d rep l.wire, l.neg⟩

def substVarGate {α : Type} [DecidableEq α] (x : α) (d : Nat) (rep : Wire α) (g : Gate α) : Gate α :=
  ⟨g.op, substVarLit x d rep g.lhs, substVarLit x d rep g.rhs⟩

def substVarCircuit {α : Type} [DecidableEq α] (C1 : Circuit α) (x : α) (C2 : Circuit α) : Circuit α where
  size := C2.size + C1.size
  gate i :=
    if i < C2.size then C2.gate i
    else substVarGate x C2.size C2.out.wire (C1.gate (i - C2.size))
  out := substVarLit x C2.size C2.out.wire C1.out

theorem substVarWire_lt {α : Type} [DecidableEq α] {x : α} {d k i : Nat} {rep : Wire α}
    (hrep : rep.lt d) {w : Wire α} (hw : w.lt i) (hle : d + i ≤ k) :
    (substVarWire x d rep w).lt k := by
  cases w with
  | const _ => trivial
  | var y =>
    simp only [substVarWire]
    split
    · exact wire_lt_mono hrep (by omega)
    · trivial
  | gate j =>
    have hj : j < i := hw
    show j + d < k
    omega

theorem substVarCircuit_wf {α : Type} [DecidableEq α] {C1 C2 : Circuit α} (x : α)
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) :
    (substVarCircuit C1 x C2).WellFormed := by
  refine ⟨fun i hi => ?_, substVarWire_lt h2.2 h1.2 (Nat.le_refl _)⟩
  simp only [substVarCircuit] at hi ⊢
  by_cases hlt : i < C2.size
  · simp only [hlt, ite_true]
    exact h2.1 i hlt
  · simp only [hlt, ite_false]
    have ⟨hl, hr⟩ := h1.1 (i - C2.size) (by omega)
    exact ⟨substVarWire_lt h2.2 hl (by omega), substVarWire_lt h2.2 hr (by omega)⟩

theorem substVarCircuit_mon {α : Type} [DecidableEq α] {C1 C2 : Circuit α} (x : α)
    (h1 : C1.IsMonotone) (h2 : C2.IsMonotone) :
    (substVarCircuit C1 x C2).IsMonotone := by
  refine ⟨fun i hi => ?_, h1.2⟩
  simp only [substVarCircuit] at hi ⊢
  by_cases hlt : i < C2.size
  · simp only [hlt, ite_true]; exact h2.1 i hlt
  · simp only [hlt, ite_false]; exact h1.1 (i - C2.size) (by omega)

theorem substVarCircuit_evalGate_lo {α : Type} [DecidableEq α] {C1 C2 : Circuit α} (x : α)
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    ∀ i < C2.size, (substVarCircuit C1 x C2).evalGate env i = C2.evalGate env i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hwf := substVarCircuit_wf x h1 h2
    rw [Circuit.evalGate_eq hwf env (show i < C2.size + C1.size by omega),
        Circuit.evalGate_eq h2 env hi]
    have hg : (substVarCircuit C1 x C2).gate i = C2.gate i := by simp [substVarCircuit, hi]
    rw [hg]
    have hlit : ∀ l : Lit α, l.wire.lt i →
        (substVarCircuit C1 x C2).evalLit env l = C2.evalLit env l := by
      intro l hl
      cases hw : l.wire with
      | const b => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var y => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hl
        have hj : j < i := hl
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih j hj (Nat.lt_trans hj hi))
    have ⟨hl, hr⟩ := h2.1 i hi
    rw [hlit _ hl, hlit _ hr]

theorem substVarCircuit_evalWire_rep {α : Type} [DecidableEq α] {C1 C2 : Circuit α} (x : α)
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (h2m : C2.IsMonotone) (env : α → Bool) :
    (substVarCircuit C1 x C2).evalWire env C2.out.wire = C2.eval env := by
  have hneg : C2.out.neg = false := h2m.2
  simp only [Circuit.eval, Circuit.evalLit, hneg, Bool.xor_false]
  cases hw : C2.out.wire with
  | const b => simp [Circuit.evalWire]
  | var y => simp [Circuit.evalWire]
  | gate j =>
    have hj : j < C2.size := by have h := h2.2; rw [hw] at h; exact h
    simp only [Circuit.evalWire]
    exact substVarCircuit_evalGate_lo x h1 h2 env j hj

theorem substVarCircuit_evalGate_hi {α : Type} [DecidableEq α] {C1 C2 : Circuit α} (x : α)
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (h2m : C2.IsMonotone) (env : α → Bool) :
    ∀ j < C1.size,
      (substVarCircuit C1 x C2).evalGate env (j + C2.size) =
      C1.evalGate (update env x (C2.eval env)) j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    have hwf := substVarCircuit_wf x h1 h2
    rw [Circuit.evalGate_eq hwf env (show j + C2.size < C2.size + C1.size by omega),
        Circuit.evalGate_eq h1 _ hj]
    have hg : (substVarCircuit C1 x C2).gate (j + C2.size) =
        substVarGate x C2.size C2.out.wire (C1.gate j) := by
      have hnot : ¬ (j + C2.size < C2.size) := by omega
      have hsub : j + C2.size - C2.size = j := by omega
      simp [substVarCircuit, hnot, hsub]
    rw [hg]
    simp only [substVarGate]
    have hlit : ∀ l : Lit α, l.wire.lt j →
        (substVarCircuit C1 x C2).evalLit env (substVarLit x C2.size C2.out.wire l) =
        C1.evalLit (update env x (C2.eval env)) l := by
      intro l hl
      cases hw : l.wire with
      | const b => simp [substVarLit, substVarWire, Circuit.evalLit, Circuit.evalWire, hw]
      | var y =>
        simp only [substVarLit, substVarWire, Circuit.evalLit, hw]
        by_cases hyx : y = x
        · subst hyx
          simp only [ite_true]
          rw [substVarCircuit_evalWire_rep y h1 h2 h2m env]
          simp [Circuit.evalWire, update]
        · simp [hyx, Circuit.evalWire, update]
      | gate k =>
        rw [hw] at hl
        have hk : k < j := hl
        simp only [substVarLit, substVarWire, Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih k hk (Nat.lt_trans hk hj))
    have ⟨hl, hr⟩ := h1.1 j hj
    rw [hlit _ hl, hlit _ hr]

theorem monUB_substVar {α : Type} [DecidableEq α] (x : α) {f1 f2 : BoolFn α} {s1 s2 : Nat}
    (h1 : MonUB f1 s1) (h2 : MonUB f2 s2) :
    MonUB (fun env => f1 (update env x (f2 env))) (s1 + s2) := by
  rcases h1 with ⟨C1, hwf1, hmon1, hev1, hsz1⟩
  rcases h2 with ⟨C2, hwf2, hmon2, hev2, hsz2⟩
  refine ⟨substVarCircuit C1 x C2, substVarCircuit_wf x hwf1 hwf2,
          substVarCircuit_mon x hmon1 hmon2, ?_, ?_⟩
  · funext env
    rw [← hev1, ← hev2]
    change (substVarCircuit C1 x C2).evalLit env (substVarLit x C2.size C2.out.wire C1.out) =
           C1.evalLit (update env x (C2.eval env)) C1.out
    simp only [substVarLit, Circuit.evalLit]
    cases hw : C1.out.wire with
    | const b => simp [substVarWire, Circuit.evalWire]
    | var y =>
      simp only [substVarWire]
      by_cases hyx : y = x
      · subst hyx
        simp only [ite_true]
        rw [substVarCircuit_evalWire_rep y hwf1 hwf2 hmon2 env]
        simp [Circuit.evalWire, update]
      · simp [hyx, Circuit.evalWire, update]
    | gate k =>
      have hk : k < C1.size := by have h := hwf1.2; rw [hw] at h; exact h
      simp only [substVarWire, Circuit.evalWire]
      rw [substVarCircuit_evalGate_hi x hwf1 hwf2 hmon2 env k hk]
  · show C2.size + C1.size ≤ s1 + s2; omega

theorem monUB_and_varList {α : Type} (vars : List α) {g : BoolFn α} {s : Nat} (hg : MonUB g s) :
    MonUB (fun env => vars.all env && g env) (vars.length + s) := by
  induction vars with
  | nil =>
    simpa using hg
  | cons x rest ih =>
    have hcomb := monUB_and (monUB_var x) ih
    apply monUB_mono (monUB_eq hcomb _) (by simp; omega)
    intro env
    simp [Bool.and_assoc]

/-- Sum of a function over two nodup lists with the same membership is equal. -/
theorem nodup_sum_map_eq {l1 l2 : List Nat} :
    l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      ∀ (f : Nat → Nat), (l1.map f).sum = (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil =>
    intro _ _ hiff f
    cases l2 with
    | nil => rfl
    | cons b _ => exact (List.not_mem_nil ((hiff b).mpr (List.mem_cons_self ..))).elim
  | cons a r ih =>
    intro hnd1 hnd2 hiff f
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    have hnd_er : (l2.erase a).Nodup := by
      have hsub_er : ∀ (xs : List Nat), xs.Nodup → (xs.erase a).Nodup := by
        intro xs; induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons y ys ihy =>
          intro h; rw [List.nodup_cons] at h
          by_cases hya : y = a
          · subst hya; simp [h.2]
          · simp only [List.erase, beq_false_of_ne hya, List.nodup_cons]
            exact ⟨fun hmem => h.1 ((mem_erase_iff_of_nodup ys a y h.2).mp hmem).1, ihy h.2⟩
      exact hsub_er l2 hnd2
    have hiff' : ∀ x, x ∈ r ↔ x ∈ l2.erase a := by
      intro x
      rw [mem_erase_iff_of_nodup l2 a x hnd2, ← hiff x, List.mem_cons]
      constructor
      · intro hx; exact ⟨Or.inr hx, fun e => hnd1.1 (e ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩; exact (hne rfl).elim; exact hx
    have hsum_er : ∀ (xs : List Nat), a ∈ xs → (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
      intro xs; induction xs with
      | nil => intro h; simp at h
      | cons y ys ihy =>
        intro h
        by_cases hya : y = a
        · subst hya; simp
        · have ha_ys : a ∈ ys := by
            rw [List.mem_cons] at h; rcases h with rfl | h; exact (hya rfl).elim; exact h
          simp only [List.erase, beq_false_of_ne hya, List.map_cons, List.sum_cons, ihy ha_ys]
          omega
    rw [List.map_cons, List.sum_cons, hsum_er l2 ha2, ih hnd1.2 hnd_er hiff' f]

theorem list_range_succ_eq_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    calc List.range (m + 1 + 1)
      _ = List.range (m + 1) ++ [m + 1] := List.range_succ
      _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
      _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
      _ = 0 :: (List.range m ++ [m]).map (· + 1) := by simp
      _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]

/-- Matching-factorization bare upper bound `UB_match(G) = 2|E| - 1 - ν(G)`. -/
noncomputable def bareMatchingUB (G : FinGraph) : Nat :=
  2 * G.edges.length - 1 - G.nu

/-- Bare matching-factorization upper bound holds for EVERY graph with `δ(G) ≥ 1`. -/
theorem coverFn_monUB_of_matching_deg1 {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 1 ≤ G.deg v) {M : List Nat} (hM : G.IsMatching M) :
    MonUB (coverFn G) (2 * G.edges.length - 1 - M.length) := by
  let mv := matchingVerts G M
  let unmatched := (List.range G.n).filter (fun v => !mv.contains v)
  let pairFactors : List (BoolFn Nat × Nat) :=
    M.map (fun j =>
      if h : j < G.edges.length then
        (fun env => evalClause (incidentEdgeIdxs G.edges G.edges[j].1) env &&
                    evalClause (incidentEdgeIdxs G.edges G.edges[j].2) env,
         G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2)
      else (fun _ => true, 0))
  let singleFactors : List (BoolFn Nat × Nat) :=
    unmatched.map (fun v => (fun env => evalClause (incidentEdgeIdxs G.edges v) env, G.deg v - 1))
  let allFactors := pairFactors ++ singleFactors
  have hmv_sub : ∀ v ∈ mv, v < G.n := by
    intro v hv; simp only [mv, matchingVerts, List.mem_flatMap] at hv
    rcases hv with ⟨j, hj_mem, hvj⟩
    have hj := hM.2.1 j hj_mem
    simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hvj
    rcases hvj with rfl | rfl
    · exact (G.wf_lt G.edges[j] (List.getElem_mem hj)).1
    · exact (G.wf_lt G.edges[j] (List.getElem_mem hj)).2.1
  have hmv_nd : mv.Nodup := matchingVerts_nodup hM
  have hunm_nd : unmatched.Nodup := nodup_filter _ List.nodup_range
  have hpart_mem : ∀ v, v ∈ mv ++ unmatched ↔ v ∈ List.range G.n := by
    intro v
    simp only [List.mem_append, unmatched, List.mem_filter, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro (h | ⟨h, _⟩); exact hmv_sub v h; exact h
    · intro hv
      by_cases hvm : v ∈ mv
      · exact Or.inl hvm
      · refine Or.inr ⟨hv, ?_⟩
        cases hc : mv.contains v; rfl; exact (hvm (List.contains_iff_mem.mp hc)).elim
  have hpart_nd : (mv ++ unmatched).Nodup := by
    rw [List.nodup_append]
    refine ⟨hmv_nd, hunm_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have hnot := (List.mem_filter.mp hb).2
    rw [List.contains_iff_mem.mpr ha] at hnot; simp at hnot
  have hsum_deg_part : ((mv ++ unmatched).map G.deg).sum = 2 * G.edges.length := by
    rw [← sum_deg_eq_two_edges G]
    exact nodup_sum_map_eq hpart_nd List.nodup_range hpart_mem G.deg
  have hpart_len : mv.length + unmatched.length = G.n := by
    have h := nodup_length_eq hpart_nd List.nodup_range hpart_mem
    simpa [List.length_append, List.length_range] using h
  have hall_len : allFactors.length = G.n - M.length := by
    have hmv_len : mv.length = 2 * M.length := matchingVerts_length hM
    have hle := matching_two_mul_le_n hM
    simp only [allFactors, pairFactors, singleFactors, List.length_append, List.length_map]
    omega
  have hall_ne : allFactors ≠ [] := by
    intro heq
    have h0 : allFactors.length = 0 := by rw [heq]; rfl
    have hle := matching_two_mul_le_n hM
    omega
  have hpair_sum : (pairFactors.map Prod.snd).sum + 2 * M.length = (mv.map G.deg).sum := by
    have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) →
        ((L.map (fun j =>
          if h : j < G.edges.length then
            (fun env => evalClause (incidentEdgeIdxs G.edges G.edges[j].1) env &&
                        evalClause (incidentEdgeIdxs G.edges G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2)
          else (fun _ => true, 0))).map Prod.snd).sum + 2 * L.length =
        ((matchingVerts G L).map G.deg).sum := by
      intro L
      induction L with
      | nil => intro _; simp [matchingVerts]
      | cons j rest ih =>
        intro hlt
        have hj := hlt j (List.mem_cons_self ..)
        have hih := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        have hlt_e := G.wf_lt G.edges[j] (List.getElem_mem hj)
        have hd1 : 1 ≤ G.deg G.edges[j].1 := hdeg _ hlt_e.1
        have hd2 : 1 ≤ G.deg G.edges[j].2 := hdeg _ hlt_e.2.1
        simp only [List.map_cons, List.sum_cons, hj, dite_true, matchingVerts, List.flatMap_cons,
                   List.map_append, List.sum_append, List.map_nil, List.sum_nil, List.length_cons] at hih ⊢
        omega
    exact haux M hM.2.1
  have hsingle_sum : (singleFactors.map Prod.snd).sum + unmatched.length = (unmatched.map G.deg).sum := by
    have haux : ∀ L : List Nat, (∀ v ∈ L, v < G.n) →
        ((L.map (fun v => (fun env => evalClause (incidentEdgeIdxs G.edges v) env, G.deg v - 1))).map Prod.snd).sum +
        L.length = (L.map G.deg).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons v rest ih =>
        intro hlt
        have hv := hlt v (List.mem_cons_self ..)
        have hdv : 1 ≤ G.deg v := hdeg v hv
        have hih := ih (fun w hw => hlt w (List.mem_cons_of_mem _ hw))
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hih ⊢
        omega
    exact haux unmatched (fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1)
  have hall_sum : (allFactors.map Prod.snd).sum + G.n = 2 * G.edges.length := by
    have hmv_len : mv.length = 2 * M.length := matchingVerts_length hM
    have hle := matching_two_mul_le_n hM
    simp only [allFactors, List.map_append, List.sum_append]
    rw [List.map_append, List.sum_append] at hsum_deg_part
    omega
  have hmon_each : ∀ p ∈ allFactors, MonUB p.1 p.2 := by
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
      have hj := hM.2.1 j hj_mem
      simp only [hj, dite_true]
      let u := G.edges[j].1; let v := G.edges[j].2
      have hju : j ∈ incidentEdgeIdxs G.edges u :=
        (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by simp [edgeIncident, u]⟩
      have hjv : j ∈ incidentEdgeIdxs G.edges v :=
        (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, by simp [edgeIncident, v]⟩
      let lu := (incidentEdgeIdxs G.edges u).erase j
      let lv := (incidentEdgeIdxs G.edges v).erase j
      have hlu_len : lu.length + 1 = G.deg u := erase_length_of_mem _ j hju
      have hlv_len : lv.length + 1 = G.deg v := erase_length_of_mem _ j hjv
      have hcl_split : ∀ (w : Nat) (hjw : j ∈ incidentEdgeIdxs G.edges w) (env : Nat → Bool),
          evalClause (incidentEdgeIdxs G.edges w) env =
          (env j || ((incidentEdgeIdxs G.edges w).erase j).any env) := by
        intro w hjw env
        apply Bool.eq_iff_iff.mpr
        simp only [evalClause, Bool.or_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨k, hk, hke⟩
          by_cases hkj : k = j
          · exact Or.inl (hkj ▸ hke)
          · exact Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mpr ⟨hk, hkj⟩, hke⟩
        · rintro (hje | ⟨k, hk, hke⟩)
          · exact ⟨j, hjw, hje⟩
          · exact ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mp hk).1, hke⟩
      cases hlu : lu with
      | nil =>
        apply monUB_mono (monUB_eq (monUB_var j) _) (Nat.zero_le _)
        intro env
        rw [hcl_split u hju env, hcl_split v hjv env]
        change env j = ((env j || lu.any env) && (env j || lv.any env))
        rw [hlu]; cases env j <;> simp
      | cons a rest_u =>
        cases hlv : lv with
        | nil =>
          apply monUB_mono (monUB_eq (monUB_var j) _) (Nat.zero_le _)
          intro env
          rw [hcl_split u hju env, hcl_split v hjv env]
          change env j = ((env j || lu.any env) && (env j || lv.any env))
          rw [hlv]; cases env j <;> simp
        | cons b rest_v =>
          have hmu := monUB_orList lu (by rw [hlu]; simp)
          have hmv' := monUB_orList lv (by rw [hlv]; simp)
          have hcomb := monUB_or (monUB_var j) (monUB_and hmu hmv')
          apply monUB_mono (monUB_eq hcomb _)
          · dsimp only [u, v] at hlu_len hlv_len
            have h1 : 1 ≤ lu.length := by rw [hlu]; simp
            have h2 : 1 ≤ lv.length := by rw [hlv]; simp
            omega
          · intro env
            rw [hcl_split u hju env, hcl_split v hjv env]
            change (env j || (lu.any env && lv.any env)) = ((env j || lu.any env) && (env j || lv.any env))
            cases env j <;> cases lu.any env <;> cases lv.any env <;> rfl
    · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
      have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
      have hdv : 1 ≤ G.deg v := hdeg v hv
      have hne : incidentEdgeIdxs G.edges v ≠ [] := by
        intro h; unfold FinGraph.deg at hdv; rw [h] at hdv; simp at hdv
      exact monUB_orList (incidentEdgeIdxs G.edges v) hne
  have hcomb := monUB_andPairs allFactors hall_ne hmon_each
  apply monUB_mono
  · apply monUB_eq hcomb
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, coverFn_iff]
    constructor
    · intro hall v hv
      have hvin : v ∈ mv ++ unmatched := (hpart_mem v).mpr (List.mem_range.mpr hv)
      rw [List.mem_append] at hvin
      rcases hvin with hvm | hvu
      · simp only [mv, matchingVerts, List.mem_flatMap] at hvm
        rcases hvm with ⟨j, hj_mem, hvj⟩
        have hj := hM.2.1 j hj_mem
        have hp_in : (if h : j < G.edges.length then
            (fun env => evalClause (incidentEdgeIdxs G.edges G.edges[j].1) env &&
                        evalClause (incidentEdgeIdxs G.edges G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2)
          else (fun _ => true, 0)) ∈ allFactors :=
          List.mem_append_left _ (List.mem_map_of_mem hj_mem)
        have hev := hall _ hp_in
        simp only [hj, dite_true, Bool.and_eq_true] at hev hvj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
        have hcl : evalClause (incidentEdgeIdxs G.edges v) env = true := by
          rcases hvj with rfl | rfl; exact hev.1; exact hev.2
        rcases (evalClause_iff _ env).mp hcl with ⟨k, hk_mem, hke⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges v k).mp hk_mem with ⟨hk, hinc⟩
        exact ⟨k, hk, hinc, hke⟩
      · have hp_in : (fun env => evalClause (incidentEdgeIdxs G.edges v) env, G.deg v - 1) ∈ allFactors :=
          List.mem_append_right _ (List.mem_map_of_mem hvu)
        have hcl := hall _ hp_in
        rcases (evalClause_iff _ env).mp hcl with ⟨k, hk_mem, hke⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges v k).mp hk_mem with ⟨hk, hinc⟩
        exact ⟨k, hk, hinc, hke⟩
    · intro hcov p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
        have hj := hM.2.1 j hj_mem
        simp only [hj, dite_true, Bool.and_eq_true]
        have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
        rcases hcov _ hlt.1 with ⟨k1, hk1, hi1, he1⟩
        rcases hcov _ hlt.2.1 with ⟨k2, hk2, hi2, he2⟩
        exact ⟨(evalClause_iff _ env).mpr ⟨k1, (mem_incidentEdgeIdxs_iff G.edges _ k1).mpr ⟨hk1, hi1⟩, he1⟩,
               (evalClause_iff _ env).mpr ⟨k2, (mem_incidentEdgeIdxs_iff G.edges _ k2).mpr ⟨hk2, hi2⟩, he2⟩⟩
      · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
        have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
        rcases hcov v hv with ⟨k, hk, hi, he⟩
        exact (evalClause_iff _ env).mpr ⟨k, (mem_incidentEdgeIdxs_iff G.edges v k).mpr ⟨hk, hi⟩, he⟩
  · rw [hall_len]
    have hle := matching_two_mul_le_n hM
    have he_pos : 1 ≤ G.edges.length := by
      have h0 : 1 ≤ G.deg 0 := hdeg 0 (by omega)
      have := sum_deg_eq_two_edges G
      have h0mem : G.deg 0 ∈ (List.range G.n).map G.deg :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      have hle_sum : G.deg 0 ≤ ((List.range G.n).map G.deg).sum := by
        have haux : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ L.sum := by
          intro L x; induction L with
          | nil => intro h; simp at h
          | cons a r ih =>
            intro h; rw [List.mem_cons] at h; simp only [List.sum_cons]
            rcases h with rfl | hr; omega; have := ih hr; omega
        exact haux _ _ h0mem
      omega
    omega

theorem coverFn_monUB_bareMatchingUB {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 1 ≤ G.deg v) :
    MonUB (coverFn G) (bareMatchingUB G) := by
  rcases exists_max_matching G with ⟨M, hM, hlen⟩
  unfold bareMatchingUB
  rw [← hlen]
  exact coverFn_monUB_of_matching_deg1 hn hdeg hM

/-! ## Section 2: Bare Spider `S_{2^m}` Exact `2m - 1` vs `3m - 1` (Ratio → `2 / 3`) -/

/-- The bare spider `S_{2^m}`: hub `0`, midpoints `1..m`, leaves `m+1..2m`,
    spoke edges `a_i = (0, 1 + i)` (`0 ≤ i < m`), leaf edges `b_i = (1 + i, m + 1 + i)` (`m ≤ j < 2m`). -/
def bareSpiderGraph (m : Nat) : FinGraph where
  n := 2 * m + 1
  edges := (List.range m).map (fun i => (0, 1 + i)) ++
           (List.range m).map (fun i => (1 + i, m + 1 + i))
  wf_lt := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact ⟨by omega, by omega, by omega⟩
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact ⟨by omega, by omega, by omega⟩
  wf_nodup := by
    rw [List.nodup_append]
    have hnd1 : ((List.range m).map (fun i => (0, 1 + i))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (0, 1 + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
          have : b = a := by have := congrArg Prod.snd hp; omega
          exact h.1 (this ▸ hb)
      exact haux _ List.nodup_range
    have hnd2 : ((List.range m).map (fun i => (1 + i, m + 1 + i))).Nodup := by
      have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (1 + i, m + 1 + i))).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
          have : b = a := by have := congrArg Prod.fst hp; omega
          exact h.1 (this ▸ hb)
      exact haux _ List.nodup_range
    refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_map.mp ha with ⟨i, _, hi⟩
    rcases List.mem_map.mp hb with ⟨j, _, hj⟩
    have := congrArg Prod.fst (hi.trans hj.symm)
    omega
  wf_no_rev := by
    intro e he hrev
    rw [List.mem_append] at he hrev
    rcases he with he | he <;> rcases hrev with hr | hr
    · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, _, hp⟩
      have := congrArg Prod.fst hp; omega
    · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, _, hp⟩
      have := congrArg Prod.snd hp; omega
    · rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, _, hp⟩
      have := congrArg Prod.fst hp; omega
    · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
      rw [List.mem_range] at hi hj
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      omega

theorem bareSpiderGraph_edges_length (m : Nat) :
    (bareSpiderGraph m).edges.length = 2 * m := by
  simp [bareSpiderGraph]; omega

theorem bareSpiderGraph_edge_spoke {m i : Nat} (hi : i < m)
    (hj : i < (bareSpiderGraph m).edges.length) :
    (bareSpiderGraph m).edges[i]'hj = (0, 1 + i) := by
  simp only [bareSpiderGraph]
  rw [List.getElem_append_left (by simp [hi])]
  simp

theorem bareSpiderGraph_edge_leaf {m i : Nat} (_hi : i < m)
    (hj : m + i < (bareSpiderGraph m).edges.length) :
    (bareSpiderGraph m).edges[m + i]'hj = (1 + i, m + 1 + i) := by
  simp only [bareSpiderGraph]
  rw [List.getElem_append_right (by simp)]
  simp

theorem bareSpiderGraph_nu (m : Nat) : (bareSpiderGraph m).nu = m := by
  let M := (List.range m).map (fun i => m + i)
  have hM : (bareSpiderGraph m).IsMatching M := by
    refine ⟨?_, ?_, ?_⟩
    · have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => m + i)).Nodup := by
        intro L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons a r ih =>
          intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih h.2⟩
          rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have : b = a := by omega
          exact h.1 (this ▸ hb)
      exact haux _ List.nodup_range
    · intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; rw [bareSpiderGraph_edges_length]; omega
    · intro j1 hj1 j2 hj2 hne h1 h2
      rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩
      rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
      rw [List.mem_range] at hi1 hi2
      rw [bareSpiderGraph_edge_leaf hi1 h1, bareSpiderGraph_edge_leaf hi2 h2]
      have hine : i1 ≠ i2 := fun e => hne (by rw [e])
      exact ⟨by omega, by omega, by omega, by omega⟩
  have h := nu_eq_of_half hM (by simp [M, bareSpiderGraph])
  simpa [M] using h

theorem bareSpiderGraph_matching_ub {m : Nat} (hm : 1 ≤ m) :
    bareMatchingUB (bareSpiderGraph m) = 3 * m - 1 := by
  unfold bareMatchingUB
  rw [bareSpiderGraph_edges_length, bareSpiderGraph_nu]
  omega

theorem bareSpiderGraph_coverFn_iff (m : Nat) (env : Nat → Bool) :
    coverFn (bareSpiderGraph m) env = true ↔
      (∃ i < m, env i = true) ∧ (∀ i < m, env (m + i) = true) := by
  rw [coverFn_iff]
  constructor
  · intro h
    constructor
    · rcases h 0 (by simp [bareSpiderGraph]) with ⟨j, hj, hinc, henv⟩
      have hj2 : j < 2 * m := by rw [bareSpiderGraph_edges_length] at hj; exact hj
      by_cases hjm : j < m
      · exact ⟨j, hjm, henv⟩
      · have hi : j - m < m := by omega
        have heq : j = m + (j - m) := by omega
        have hj' : m + (j - m) < (bareSpiderGraph m).edges.length := by rw [← heq]; exact hj
        have hget : (bareSpiderGraph m).edges[m + (j - m)]'hj' = (bareSpiderGraph m).edges[j]'hj := by
          congr 1; exact heq.symm
        have hinc' : edgeIncident ((bareSpiderGraph m).edges[m + (j - m)]'hj') 0 = true := by
          rw [hget]; exact hinc
        rw [bareSpiderGraph_edge_leaf hi hj', edgeIncident_iff] at hinc'
        omega
    · intro i hi
      rcases h (m + 1 + i) (by simp [bareSpiderGraph]; omega) with ⟨j, hj, hinc, henv⟩
      have hj2 : j < 2 * m := by rw [bareSpiderGraph_edges_length] at hj; exact hj
      by_cases hjm : j < m
      · rw [bareSpiderGraph_edge_spoke hjm hj, edgeIncident_iff] at hinc; omega
      · have hk : j - m < m := by omega
        have heq : j = m + (j - m) := by omega
        have hj' : m + (j - m) < (bareSpiderGraph m).edges.length := by rw [← heq]; exact hj
        have hget : (bareSpiderGraph m).edges[m + (j - m)]'hj' = (bareSpiderGraph m).edges[j]'hj := by
          congr 1; exact heq.symm
        have hinc' : edgeIncident ((bareSpiderGraph m).edges[m + (j - m)]'hj') (m + 1 + i) = true := by
          rw [hget]; exact hinc
        rw [bareSpiderGraph_edge_leaf hk hj', edgeIncident_iff] at hinc'
        have hji : j = m + i := by omega
        rwa [← hji]
  · rintro ⟨⟨i0, hi0, he0⟩, hall⟩ v hv
    simp only [bareSpiderGraph] at hv
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨i0, by rw [bareSpiderGraph_edges_length]; omega, ?_, he0⟩
      rw [bareSpiderGraph_edge_spoke hi0]; simp [edgeIncident]
    · by_cases hvm : v < m + 1
      · let i := v - 1
        have hi : i < m := by omega
        refine ⟨m + i, by rw [bareSpiderGraph_edges_length]; omega, ?_, hall i hi⟩
        rw [bareSpiderGraph_edge_leaf hi]; simp only [edgeIncident_iff]; left; omega
      · let i := v - (m + 1)
        have hi : i < m := by omega
        refine ⟨m + i, by rw [bareSpiderGraph_edges_length]; omega, ?_, hall i hi⟩
        rw [bareSpiderGraph_edge_leaf hi]; simp only [edgeIncident_iff]; right; omega

/-- **Round 4 Theorem 4 (Part 1 — Bare Spider Exact 2/3 Separation):**
    For every `m ≥ 2`, `ExactComplexity (coverFn (bareSpiderGraph m)) (2 * m - 1)`,
    strictly below `bareMatchingUB (bareSpiderGraph m) = 3 * m - 1` (asymptotic ratio `2 / 3`). -/
theorem bare_spider_exact {m : Nat} (hm : 2 ≤ m) :
    ExactComplexity (coverFn (bareSpiderGraph m)) (2 * m - 1) := by
  apply exactComplexity_of_bounds
  · have hess : ∀ x ∈ List.range (2 * m), DependsOn (coverFn (bareSpiderGraph m)) x := by
      intro x hx
      rw [List.mem_range] at hx
      by_cases hxm : x < m
      · refine ⟨fun y => decide (m ≤ y), ?_⟩
        have hf : coverFn (bareSpiderGraph m) (update (fun y => decide (m ≤ y)) x false) = false := by
          cases h : coverFn (bareSpiderGraph m) (update (fun y => decide (m ≤ y)) x false)
          · rfl
          · exfalso
            rcases ((bareSpiderGraph_coverFn_iff m _).mp h).1 with ⟨i, hi, hei⟩
            by_cases hix : i = x
            · subst hix; simp [update] at hei
            · simp [update, hix, show ¬ (m ≤ i) by omega] at hei
        have ht : coverFn (bareSpiderGraph m) (update (fun y => decide (m ≤ y)) x true) = true := by
          apply (bareSpiderGraph_coverFn_iff m _).mpr
          refine ⟨⟨x, hxm, by simp [update]⟩, fun i hi => by simp [update, show m + i ≠ x by omega]⟩
        rw [hf, ht]; simp
      · refine ⟨fun _ => true, ?_⟩
        have hf : coverFn (bareSpiderGraph m) (update (fun _ => true) x false) = false := by
          cases h : coverFn (bareSpiderGraph m) (update (fun _ => true) x false)
          · rfl
          · exfalso
            have hall := ((bareSpiderGraph_coverFn_iff m _).mp h).2 (x - m) (by omega)
            have hx_eq : m + (x - m) = x := by omega
            rw [hx_eq] at hall; simp [update] at hall
        have ht : coverFn (bareSpiderGraph m) (update (fun _ => true) x true) = true := by
          apply (bareSpiderGraph_coverFn_iff m _).mpr
          refine ⟨⟨0, by omega, by simp [update, show 0 ≠ x by omega]⟩, fun i hi => by
            by_cases hix : m + i = x
            · subst hix; simp [update]
            · simp [update, hix]⟩
        rw [hf, ht]; simp
    have hlb := ess_rule List.nodup_range hess
    simpa [List.length_range] using hlb
  · have hor : MonUB (fun env => (List.range m).any env) (m - 1) := by
      have h := monUB_orList (List.range m) (by cases m with | zero => omega | succ k => simp [List.range_succ])
      simpa [List.length_range] using h
    let bPairs : List (BoolFn Nat × Nat) := (List.range m).map (fun i => (fun env => env (m + i), 0))
    have hb_ne : bPairs ≠ [] := by
      cases m with | zero => omega | succ k => simp [bPairs, List.range_succ]
    have hb_each : ∀ p ∈ bPairs, MonUB p.1 p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact monUB_var (m + i)
    have hand_b : MonUB (fun env => bPairs.all (fun p => p.1 env)) (m - 1) := by
      have h := monUB_andPairs bPairs hb_ne hb_each
      have hsum : (bPairs.map Prod.snd).sum = 0 := by
        have haux : ∀ L : List Nat, ((L.map (fun i => (fun env : Nat → Bool => env (m + i), 0))).map Prod.snd).sum = 0 := by
          intro L; induction L with
          | nil => rfl
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
        exact haux (List.range m)
      have hlen : bPairs.length = m := by simp [bPairs]
      rw [hsum, hlen] at h
      exact monUB_mono h (by omega)
    have hcomb := monUB_and hor hand_b
    apply monUB_mono (monUB_eq hcomb _) (by omega)
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [bareSpiderGraph_coverFn_iff, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨⟨i, hi, hei⟩, hall⟩
      refine ⟨⟨i, List.mem_range.mp hi, hei⟩, fun k hk => ?_⟩
      exact hall (fun e => e (m + k), 0) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    · rintro ⟨⟨i, hi, hei⟩, hall⟩
      refine ⟨⟨i, List.mem_range.mpr hi, hei⟩, fun p hp => ?_⟩
      rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
      exact hall k (List.mem_range.mp hk)

/-! ## Section 3: Bare Radius-2 Interior Tree Formula (Round 4 Theorem 4 Part 2) -/

/-- Set of leaves `L(T) = { v < T.n | deg(v) = 1 }`. -/
def treeLeaves (T : FinGraph) : List Nat :=
  (List.range T.n).filter (fun v => T.deg v == 1)

/-- Set of support vertices `N(L(T)) \ L(T)`: non-leaf vertices adjacent to at least one leaf. -/
def treeSupports (T : FinGraph) : List Nat :=
  (List.range T.n).filter (fun v => (T.deg v != 1) && (T.neighbors v).any (fun u => T.deg u == 1))

/-- Interior vertices `V(T') = V(T) \ (L(T) ∪ N(L(T)))`. -/
def treeInterior (T : FinGraph) : List Nat :=
  (List.range T.n).filter (fun v => (T.deg v != 1) && !(T.neighbors v).any (fun u => T.deg u == 1))

/-- Number of neighbors `k_w` of `w` in `treeSupports T`. -/
def interiorSupportDeg (T : FinGraph) (w : Nat) : Nat :=
  ((T.neighbors w).filter (fun s => (treeSupports T).contains s)).length

theorem treeLeaves_nodup (T : FinGraph) : (treeLeaves T).Nodup :=
  nodup_filter _ List.nodup_range

theorem treeSupports_nodup (T : FinGraph) : (treeSupports T).Nodup :=
  nodup_filter _ List.nodup_range

theorem treeInterior_nodup (T : FinGraph) : (treeInterior T).Nodup :=
  nodup_filter _ List.nodup_range

theorem treeInterior_lt (T : FinGraph) : ∀ v ∈ treeInterior T, v < T.n :=
  fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1

theorem mem_treeLeaves_iff (T : FinGraph) (v : Nat) :
    v ∈ treeLeaves T ↔ v < T.n ∧ T.deg v = 1 := by
  simp [treeLeaves]

theorem mem_treeSupports_iff (T : FinGraph) (v : Nat) :
    v ∈ treeSupports T ↔ v < T.n ∧ T.deg v ≠ 1 ∧ ∃ u, T.adj v u ∧ T.deg u = 1 := by
  simp only [treeSupports, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
             List.any_eq_true, beq_iff_eq, mem_neighbors_iff]

theorem mem_treeInterior_iff (T : FinGraph) (v : Nat) :
    v ∈ treeInterior T ↔ v < T.n ∧ T.deg v ≠ 1 ∧ ∀ u, T.adj v u → T.deg u ≠ 1 := by
  simp only [treeInterior, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
             Bool.not_eq_true']
  constructor
  · rintro ⟨hv, hne, hno⟩
    refine ⟨hv, hne, fun u hadj hdu => ?_⟩
    have hany : (T.neighbors v).any (fun u => T.deg u == 1) = true :=
      List.any_eq_true.mpr ⟨u, (mem_neighbors_iff T v u).mpr hadj, beq_iff_eq.mpr hdu⟩
    rw [hany] at hno; cases hno
  · rintro ⟨hv, hne, hall⟩
    refine ⟨hv, hne, ?_⟩
    cases hany : (T.neighbors v).any (fun u => T.deg u == 1)
    · rfl
    · exfalso
      rcases List.any_eq_true.mp hany with ⟨u, hu, hdu⟩
      exact hall u ((mem_neighbors_iff T v u).mp hu) (beq_iff_eq.mp hdu)

/-- General iterated unit-clause peeling lower bound:
    if `vars` are distinct and `g` is non-constant and independent of `vars`, then
    `FcLB g B → FcLB (fun env => vars.all env && g env) (vars.length + B)`. -/
theorem fcLB_and_unit_list {vars : List Nat} {g : BoolFn Nat} {B : Nat}
    (hnd : vars.Nodup) (hnc : NonConst g) (hind : ∀ x ∈ vars, ¬ DependsOn g x)
    (hlb : FcLB g B) :
    FcLB (fun env => vars.all env && g env) (vars.length + B) := by
  induction vars with
  | nil =>
    simpa using hlb
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hrest_lb := ih hnd.2 (fun y hy => hind y (List.mem_cons_of_mem _ hy))
    have hrest_ind_x : ¬ DependsOn (fun env => rest.all env && g env) x := by
      rintro ⟨env, hne⟩
      apply hne
      have hg_eq : g (update env x false) = g (update env x true) := by
        have h1 := not_dependsOn_eq (hind x (List.mem_cons_self ..)) env false
        have h2 := not_dependsOn_eq (hind x (List.mem_cons_self ..)) env true
        exact h1.trans h2.symm
      have hr_eq : rest.all (update env x false) = rest.all (update env x true) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor <;> intro hall y hy
        · have hyx : y ≠ x := fun e => hnd.1 (e ▸ hy)
          have := hall y hy; simpa [update, hyx] using this
        · have hyx : y ≠ x := fun e => hnd.1 (e ▸ hy)
          have := hall y hy; simpa [update, hyx] using this
      dsimp only
      rw [hr_eq, hg_eq]
    have hrest_nc : NonConst (fun env => rest.all env && g env) := by
      rcases hnc with ⟨e1, e2, hne⟩
      let fix : (Nat → Bool) → (Nat → Bool) := fun e y => if y ∈ rest then true else e y
      have hfix_g : ∀ e, g (fix e) = g e := by
        intro e
        have haux : ∀ (L : List Nat), (∀ z ∈ L, ¬ DependsOn g z) →
            ∀ env, g (fun y => if y ∈ L then true else env y) = g env := by
          intro L; induction L with
          | nil => intro _ env; rfl
          | cons a r ihl =>
            intro hno env
            have h1 : (fun y => if y ∈ a :: r then true else env y) =
                      update (fun y => if y ∈ r then true else env y) a true := by
              funext y; by_cases hya : y = a
              · subst hya; simp [update]
              · simp [update, hya]
            rw [h1, not_dependsOn_eq (hno a (List.mem_cons_self ..))]
            exact ihl (fun z hz => hno z (List.mem_cons_of_mem _ hz)) env
        exact haux rest (fun z hz => hind z (List.mem_cons_of_mem _ hz)) e
      refine ⟨fix e1, fix e2, ?_⟩
      dsimp only
      have ha1 : rest.all (fix e1) = true := List.all_eq_true.mpr (fun y hy => by simp [fix, hy])
      have ha2 : rest.all (fix e2) = true := List.all_eq_true.mpr (fun y hy => by simp [fix, hy])
      rw [ha1, ha2, Bool.true_and, Bool.true_and, hfix_g e1, hfix_g e2]
      exact hne
    have hdep_x : DependsOn (fun env => (x :: rest).all env && g env) x := by
      rcases exists_true_of_nonConst hrest_nc with ⟨env, henv⟩
      have h1 : (rest.all (update env x true) && g (update env x true)) = true := by
        have h0 := not_dependsOn_eq hrest_ind_x env true
        exact h0.trans henv
      refine ⟨env, ?_⟩
      dsimp only
      simp only [List.all_cons, update, ite_true, Bool.false_and, Bool.true_and]
      rw [h1]; simp
    have hres_eq : restrictFn (fun env => (x :: rest).all env && g env) x true =
                   (fun env => rest.all env && g env) := by
      funext env
      simp only [restrictFn, List.all_cons, update, ite_true, Bool.true_and]
      exact not_dependsOn_eq hrest_ind_x env true
    have hpin := pin1_add (a := true) hdep_x (by rw [hres_eq]; exact hrest_nc) (by rw [hres_eq]; exact hrest_lb)
    exact fcLB_mono hpin (by simp; omega)

/-- Single-variable duplicate OR-collapse lower bound (`REDUCE_DUP`):
    if `d ≠ rep`, `¬ DependsOn g d`, `DependsOn g rep`, and `f env = g (update env rep (env rep || env d))`,
    then `FcLB g B → FcLB f (B + 1)`. -/
theorem fcLB_or_dup_step {f g : BoolFn Nat} {rep d B : Nat}
    (hne_rd : d ≠ rep) (hnd_d : ¬ DependsOn g d) (hdep_rep : DependsOn g rep)
    (hspec : ∀ env, f env = g (update env rep (env rep || env d)))
    (hlb : FcLB g B) :
    FcLB f (B + 1) := by
  have hres : restrictFn f d false = g := by
    funext env
    rw [restrictFn, hspec]
    have h1 : update (update env d false) rep (update env d false rep || update env d false d) =
              update env d false := by
      funext y
      by_cases hyr : y = rep
      · subst hyr; simp [update, Ne.symm hne_rd]
      · simp [update, hyr]
    rw [h1, not_dependsOn_eq hnd_d env false]
  have hdep_d : DependsOn f d := by
    rcases hdep_rep with ⟨env, hne⟩
    refine ⟨update env rep false, ?_⟩
    rw [hspec, hspec]
    have he0 : update (update (update env rep false) d false) rep
                 (update (update env rep false) d false rep || update (update env rep false) d false d) =
               update (update env rep false) d false := by
      funext y; by_cases hyr : y = rep
      · subst hyr; simp [update, Ne.symm hne_rd]
      · simp [update, hyr]
    have he1 : update (update (update env rep false) d true) rep
                 (update (update env rep false) d true rep || update (update env rep false) d true d) =
               update (update env rep true) d true := by
      funext y; by_cases hyr : y = rep
      · subst hyr; simp [update, Ne.symm hne_rd]
      · by_cases hyd : y = d
        · subst hyd; simp [update, hne_rd]
        · simp [update, hyr, hyd]
    rw [he0, he1, not_dependsOn_eq hnd_d _ false, not_dependsOn_eq hnd_d _ true]
    exact hne
  have hnc_g : NonConst g := by
    rcases hdep_rep with ⟨env, hne⟩
    exact ⟨update env rep false, update env rep true, hne⟩
  exact pin1_add (a := false) hdep_d (by rw [hres]; exact hnc_g) (by rw [hres]; exact hlb)

/-- Iterated duplicate OR-collapse lower bound for a list `dups` of fresh variables OR-ed into `rep`. -/
theorem fcLB_or_dup_list {g : BoolFn Nat} {rep B : Nat} (dups : List Nat)
    (hnd : dups.Nodup) (hrep : rep ∉ dups)
    (hind : ∀ d ∈ dups, ¬ DependsOn g d) (hdep_rep : DependsOn g rep)
    (hlb : FcLB g B) :
    FcLB (fun env => g (update env rep (env rep || dups.any env))) (dups.length + B) := by
  induction dups with
  | nil =>
    simpa [List.any_nil] using fcLB_of_eq hlb (fun env => by
      congr 1; funext y; by_cases hy : y = rep
      · subst hy; simp [update]
      · simp [update, hy])
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    have hne_dr : d ≠ rep := fun e => hrep (e ▸ List.mem_cons_self ..)
    have hrep_rest : rep ∉ rest := fun hm => hrep (List.mem_cons_of_mem _ hm)
    have hind_rest : ∀ x ∈ rest, ¬ DependsOn g x := fun x hx => hind x (List.mem_cons_of_mem _ hx)
    have hlb_rest := ih hnd.2 hrep_rest hind_rest
    let g' : BoolFn Nat := fun env => g (update env rep (env rep || rest.any env))
    have hnd_g'_d : ¬ DependsOn g' d := by
      rintro ⟨env, hne⟩
      apply hne
      have hr : rest.any (update env d false) = rest.any (update env d true) := by
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        constructor <;> rintro ⟨y, hy, hyb⟩
        · have hyd : y ≠ d := fun e => hnd.1 (e ▸ hy)
          exact ⟨y, hy, by simpa [update, hyd] using hyb⟩
        · have hyd : y ≠ d := fun e => hnd.1 (e ▸ hy)
          exact ⟨y, hy, by simpa [update, hyd] using hyb⟩
      simp only [g', update, Ne.symm hne_dr, ite_false, hr]
      have h1 : update (update env d false) rep (env rep || rest.any (update env d true)) =
                update (update env rep (env rep || rest.any (update env d true))) d false := by
        funext y; by_cases hyr : y = rep
        · subst hyr; simp [update, Ne.symm hne_dr]
        · by_cases hyd : y = d
          · subst hyd; simp [update, hne_dr]
          · simp [update, hyr, hyd]
      have h2 : update (update env d true) rep (env rep || rest.any (update env d true)) =
                update (update env rep (env rep || rest.any (update env d true))) d true := by
        funext y; by_cases hyr : y = rep
        · subst hyr; simp [update, Ne.symm hne_dr]
        · by_cases hyd : y = d
          · subst hyd; simp [update, hne_dr]
          · simp [update, hyr, hyd]
      rw [h1, h2, not_dependsOn_eq (hind d (List.mem_cons_self ..)) _ false,
          not_dependsOn_eq (hind d (List.mem_cons_self ..)) _ true]
    have hdep_g'_rep : DependsOn g' rep := by
      rcases hdep_rep with ⟨env, hne⟩
      let env0 : Nat → Bool := fun y => if y ∈ rest then false else env y
      have hrest0 : ∀ b, rest.any (update env0 rep b) = false := by
        intro b
        cases h : rest.any (update env0 rep b)
        · rfl
        · exfalso; rcases List.any_eq_true.mp h with ⟨y, hy, hyb⟩
          have hyr : y ≠ rep := fun e => hrep_rest (e ▸ hy)
          simp [update, hyr, env0, hy] at hyb
      have hfix : ∀ L : List Nat, (∀ z ∈ L, ¬ DependsOn g z) → ∀ e,
          g (fun y => if y ∈ L then false else e y) = g e := by
        intro L; induction L with
        | nil => intro _ e; rfl
        | cons a r ihl =>
          intro hno e
          have heq : (fun y => if y ∈ a :: r then false else e y) =
                     update (fun y => if y ∈ r then false else e y) a false := by
            funext y; by_cases hya : y = a <;> simp [update, hya]
          rw [heq, not_dependsOn_eq (hno a (List.mem_cons_self ..))]
          exact ihl (fun z hz => hno z (List.mem_cons_of_mem _ hz)) e
      refine ⟨env0, ?_⟩
      simp only [g', hrest0, Bool.or_false, update, ite_true]
      have hu : ∀ b, update (update env0 rep b) rep b = fun y => if y ∈ rest then false else update env rep b y := by
        intro b; funext y
        by_cases hyr : y = rep
        · subst hyr; simp [update, hrep_rest]
        · by_cases hyin : y ∈ rest <;> simp [update, hyr, env0, hyin]
      rw [hu false, hu true, hfix rest hind_rest, hfix rest hind_rest]
      exact hne
    have hspec : ∀ env, g (update env rep (env rep || (d :: rest).any env)) =
                        g' (update env rep (env rep || env d)) := by
      intro env
      simp only [g', List.any_cons]
      have hr : rest.any (update env rep (env rep || env d)) = rest.any env := by
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        constructor <;> rintro ⟨y, hy, hyb⟩
        · have hyr : y ≠ rep := fun e => hrep_rest (e ▸ hy)
          exact ⟨y, hy, by simpa [update, hyr] using hyb⟩
        · have hyr : y ≠ rep := fun e => hrep_rest (e ▸ hy)
          exact ⟨y, hy, by simpa [update, hyr] using hyb⟩
      rw [hr]
      congr 1; funext y
      by_cases hyr : y = rep
      · subst hyr; simp [update, Bool.or_assoc]
      · simp [update, hyr]
    have hstep := fcLB_or_dup_step hne_dr hnd_g'_d hdep_g'_rep hspec hlb_rest
    exact fcLB_mono hstep (by simp; omega)

/-- Helper: in a connected graph `T` with `3 ≤ T.n`, no two leaves are adjacent. -/
theorem no_adj_leaves_of_connected {T : FinGraph} (hconn : IsConnected T) (hn3 : 3 ≤ T.n)
    {u v : Nat} (huv : T.adj u v) (hdu : T.deg u = 1) (hdv : T.deg v = 1) : False := by
  have hu := (adj_lt huv).1
  have hz_ex : ∃ z < T.n, z ≠ u ∧ z ≠ v := by
    by_cases h0 : 0 ≠ u ∧ 0 ≠ v
    · exact ⟨0, by omega, h0.1, h0.2⟩
    · by_cases h1 : 1 ≠ u ∧ 1 ≠ v
      · exact ⟨1, by omega, h1.1, h1.2⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  rcases hz_ex with ⟨z, hz, hzu, hzv⟩
  rcases hconn u z hu hz with ⟨ps, ⟨hnd, _, hwalk⟩, hhead, hlast⟩
  cases ps with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hzu hlast.symm
    | cons b tail =>
      have hab : T.adj a b := hwalk.1
      have hbv : b = v := unique_neighbor_of_deg_one hdu huv hab
      subst hbv
      cases tail with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        exact hzv hlast.symm
      | cons c tail2 =>
        have hbc : T.adj b c := hwalk.2.1
        have hca : c = a := unique_neighbor_of_deg_one hdv (adj_symm huv) hbc
        subst hca
        rw [List.nodup_cons] at hnd
        exact hnd.1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Every leaf `u ∈ treeLeaves T` has a unique incident edge index `leafEdgeIdx T u`. -/
def leafEdgeIdx (T : FinGraph) (u : Nat) : Nat :=
  (incidentEdgeIdxs T.edges u).headD 0

theorem leafEdgeIdx_spec {T : FinGraph} {u : Nat} (hdu : T.deg u = 1) :
    let j := leafEdgeIdx T u
    ∃ (hj : j < T.edges.length),
      edgeIncident (T.edges[j]'hj) u = true ∧
      ∀ k (hk : k < T.edges.length), edgeIncident (T.edges[k]'hk) u = true → k = j := by
  rcases deg_eq_one_elim hdu with ⟨j0, hj0, hinc0, hall0⟩
  have hmem : j0 ∈ incidentEdgeIdxs T.edges u := (mem_incidentEdgeIdxs_iff T.edges u j0).mpr ⟨hj0, hinc0⟩
  have hlen : (incidentEdgeIdxs T.edges u).length = 1 := hdu
  cases hl : incidentEdgeIdxs T.edges u with
  | nil => rw [hl] at hlen; simp at hlen
  | cons a r =>
    cases r with
    | cons _ _ => rw [hl] at hlen; simp at hlen
    | nil =>
      rw [hl, List.mem_singleton] at hmem; subst hmem
      have hle : leafEdgeIdx T u = j0 := by simp [leafEdgeIdx, hl]
      rw [hle]
      exact ⟨hj0, hinc0, hall0⟩

/-- Edge indices between vertex `w` and vertices in `treeSupports T`. -/
def supportEdgesOf (T : FinGraph) (w : Nat) : List Nat :=
  (incidentEdgeIdxs T.edges w).filter (fun j =>
    if h : j < T.edges.length then
      let other := if (T.edges[j]'h).1 = w then (T.edges[j]'h).2 else (T.edges[j]'h).1
      (treeSupports T).contains other
    else false)

theorem supportEdgesOf_nodup (T : FinGraph) (w : Nat) : (supportEdgesOf T w).Nodup :=
  nodup_filter _ (incidentEdgeIdxs_nodup T.edges w)

theorem supportEdgesOf_length (T : FinGraph) (w : Nat) :
    (supportEdgesOf T w).length = interiorSupportDeg T w := by
  unfold supportEdgesOf interiorSupportDeg FinGraph.neighbors
  have haux : ∀ L : List Nat, (∀ j ∈ L, j < T.edges.length) →
      (L.filter (fun j =>
        if h : j < T.edges.length then
          (treeSupports T).contains (if (T.edges[j]'h).1 = w then (T.edges[j]'h).2 else (T.edges[j]'h).1)
        else false)).length =
      ((L.map (fun j =>
        if h : j < T.edges.length then
          if (T.edges[j]'h).1 = w then (T.edges[j]'h).2 else (T.edges[j]'h).1
        else 0)).filter (fun s => (treeSupports T).contains s)).length := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j rest ih =>
      intro hlt
      have hj : j < T.edges.length := hlt j (List.mem_cons_self ..)
      have hih := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons, List.filter_cons, hj, dite_true]
      cases (treeSupports T).contains (if (T.edges[j]'hj).1 = w then (T.edges[j]'hj).2 else (T.edges[j]'hj).1)
      · exact hih
      · simp only [ite_true, List.length_cons, hih]
  exact haux (incidentEdgeIdxs T.edges w) (fun j hj => ((mem_incidentEdgeIdxs_iff T.edges w j).mp hj).1)

theorem mem_supportEdgesOf_iff (T : FinGraph) (w j : Nat) :
    j ∈ supportEdgesOf T w ↔
      ∃ (hj : j < T.edges.length), edgeIncident (T.edges[j]'hj) w = true ∧
        (if (T.edges[j]'hj).1 = w then (T.edges[j]'hj).2 else (T.edges[j]'hj).1) ∈ treeSupports T := by
  simp only [supportEdgesOf, List.mem_filter, mem_incidentEdgeIdxs_iff]
  constructor
  · rintro ⟨⟨hj, hinc⟩, hcond⟩
    simp only [hj, dite_true, List.contains_iff_mem] at hcond
    exact ⟨hj, hinc, hcond⟩
  · rintro ⟨hj, hinc, hsup⟩
    exact ⟨⟨hj, hinc⟩, by simp [hj, hsup]⟩

/-- Helper: map each edge index `j'` of an induced subgraph `T' = T.inducedSubgraph I` back to its
    unique edge index `origEdge j'` in `T`. -/
noncomputable def inducedOrigEdge (T : FinGraph) (I : List Nat)
    (hnd : I.Nodup) (hlt : ∀ v ∈ I, v < T.n) (j' : Nat) : Nat :=
  let T' := T.inducedSubgraph I hnd hlt
  if hj' : j' < T'.edges.length then
    let e := T'.edges[j']'hj'
    have he := T'.wf_lt e (List.getElem_mem hj')
    have hadj : T.adj (I[e.1]'he.1) (I[e.2]'he.2.1) :=
      (inducedSubgraph_adj he.1 he.2.1).mp (Or.inl (List.getElem_mem hj'))
    Classical.choose (adj_iff_exists_edge.mp hadj)
  else 0

theorem inducedOrigEdge_spec (T : FinGraph) (I : List Nat)
    (hnd : I.Nodup) (hlt : ∀ v ∈ I, v < T.n) {j' : Nat}
    (hj' : j' < (T.inducedSubgraph I hnd hlt).edges.length) :
    let T' := T.inducedSubgraph I hnd hlt
    let e := T'.edges[j']'hj'
    have he := T'.wf_lt e (List.getElem_mem hj')
    let j := inducedOrigEdge T I hnd hlt j'
    ∃ (hj : j < T.edges.length),
      T.edges[j]'hj = (I[e.1]'he.1, I[e.2]'he.2.1) ∨
      T.edges[j]'hj = (I[e.2]'he.2.1, I[e.1]'he.1) := by
  intro T' e he
  dsimp only [inducedOrigEdge]
  simp only [hj', dite_true]
  exact Classical.choose_spec (adj_iff_exists_edge.mp ((inducedSubgraph_adj he.1 he.2.1).mp (Or.inl (List.getElem_mem hj'))))

/-- **Round 4 Theorem 4 (Part 2 — Bare Radius-2 Interior Tree Formula):**
    For any bare tree `T` whose interior `I = treeInterior T = V(T) \ (L(T) ∪ N(L(T)))`
    induces `T' = T.inducedSubgraph I` with `1 ≤ T'.n` (in particular any connected tree on `≥ 2`
    vertices) and every `w ∈ I` having `1 ≤ interiorSupportDeg T w` neighbors in `N(L(T))`:
      `ExactComplexity (coverFn T) ((treeLeaves T).length + (I.map (fun w => interiorSupportDeg T w - 1)).sum + T'.phi)`. -/
theorem bare_radius2_tree_exact (T : FinGraph) (hT : IsTree T)
    (hI_pos : 1 ≤ (treeInterior T).length)
    (hk_pos : ∀ w ∈ treeInterior T, 1 ≤ interiorSupportDeg T w) :
    let I := treeInterior T
    let T' := T.inducedSubgraph I (treeInterior_nodup T) (treeInterior_lt T)
    ExactComplexity (coverFn T)
      ((treeLeaves T).length + (I.map (fun w => interiorSupportDeg T w - 1)).sum + T'.phi) := by
  intro I T'
  have hI_nd : I.Nodup := treeInterior_nodup T
  have hI_lt : ∀ v ∈ I, v < T.n := treeInterior_lt T
  -- Step 1: `3 ≤ T.n` (there exist `w ∈ I`, `s ∈ S`, `u ∈ L`, pairwise distinct).
  have hTn3 : 3 ≤ T.n := by
    change 1 ≤ I.length at hI_pos
    cases hIc : I with
    | nil => rw [hIc] at hI_pos; simp at hI_pos
    | cons w _ =>
      have hwI : w ∈ I := by rw [hIc]; exact List.mem_cons_self ..
      have hkw : 1 ≤ interiorSupportDeg T w := hk_pos w hwI
      unfold interiorSupportDeg at hkw
      cases hf : (T.neighbors w).filter (fun s => (treeSupports T).contains s) with
      | nil => rw [hf] at hkw; simp at hkw
      | cons s _ =>
        have hs_mem : s ∈ (T.neighbors w).filter (fun s => (treeSupports T).contains s) := by
          rw [hf]; exact List.mem_cons_self ..
        have hsS : s ∈ treeSupports T := List.contains_iff_mem.mp (List.mem_filter.mp hs_mem).2
        rcases (mem_treeSupports_iff T s).mp hsS with ⟨hs_lt, hs_dne, u, hsu, hdu⟩
        have hw_lt : w < T.n := hI_lt w hwI
        have hu_lt : u < T.n := (adj_lt hsu).2
        have hws : w ≠ s := by
          intro e; subst e
          exact ((mem_treeInterior_iff T w).mp hwI).2.2 u hsu hdu
        have hwu : w ≠ u := by
          intro e; subst e
          exact ((mem_treeInterior_iff T w).mp hwI).2.1 hdu
        have hsu_ne : s ≠ u := adj_ne hsu
        have hnd3 : [w, s, u].Nodup := by simp [hws, hwu, hsu_ne]
        have hsub3 : ∀ x ∈ [w, s, u], x ∈ List.range T.n := by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [List.mem_range]; rcases hx with rfl | rfl | rfl <;> assumption
        have hle := nodup_length_le_of_subset hnd3 hsub3
        simpa using hle
  -- Helper: endpoint classification for `leafEdges`, `supportEdgesOf`, and `origEdge`.
  let leafEdges := (treeLeaves T).map (leafEdgeIdx T)
  let origEdge := inducedOrigEdge T I hI_nd hI_lt
  have hleafEdges_nodup : leafEdges.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ u ∈ L, T.deg u = 1) → (L.map (leafEdgeIdx T)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons u rest ih =>
        intro hnd hd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨v, hv, hvu⟩
        have hdu := hd u (List.mem_cons_self ..)
        have hdv := hd v (List.mem_cons_of_mem _ hv)
        rcases leafEdgeIdx_spec hdu with ⟨hju, hiu, _⟩
        rcases leafEdgeIdx_spec hdv with ⟨hjv, hiv, _⟩
        have hne : v ≠ u := fun e => hnd.1 (e ▸ hv)
        have hiu' : edgeIncident (T.edges[leafEdgeIdx T v]'hjv) u = true := by simpa [hvu] using hiu
        rw [edgeIncident_iff] at hiu' hiv
        have hadj_uv : T.adj u v := by
          have he := List.getElem_mem hjv
          rcases hiu' with h1 | h1 <;> rcases hiv with h2 | h2
          · exact (hne (h2.symm.trans h1)).elim
          · have hpair : T.edges[leafEdgeIdx T v]'hjv = (u, v) := Prod.ext h1 h2
            rw [hpair] at he; exact Or.inl he
          · have hpair : T.edges[leafEdgeIdx T v]'hjv = (v, u) := Prod.ext h2 h1
            rw [hpair] at he; exact Or.inr he
          · exact (hne (h2.symm.trans h1)).elim
        exact no_adj_leaves_of_connected hT.2.1 hTn3 hadj_uv hdu hdv
    exact haux (treeLeaves T) (treeLeaves_nodup T) (fun u hu => ((mem_treeLeaves_iff T u).mp hu).2)
  have hleaf_has_leaf : ∀ j ∈ leafEdges, ∃ (hj : j < T.edges.length) (u : Nat),
      edgeIncident (T.edges[j]'hj) u = true ∧ T.deg u = 1 := by
    intro j hj_mem
    rcases List.mem_map.mp hj_mem with ⟨u, hu, rfl⟩
    have hdu := ((mem_treeLeaves_iff T u).mp hu).2
    rcases leafEdgeIdx_spec hdu with ⟨hj, hinc, _⟩
    exact ⟨hj, u, hinc, hdu⟩
  have hsup_endpoints : ∀ w ∈ I, ∀ j ∈ supportEdgesOf T w,
      ∃ (hj : j < T.edges.length) (s : Nat),
        s ∈ treeSupports T ∧
        (T.edges[j]'hj = (w, s) ∨ T.edges[j]'hj = (s, w)) := by
    intro w _ j hj_mem
    rcases (mem_supportEdgesOf_iff T w j).mp hj_mem with ⟨hj, hinc, hsup⟩
    rw [edgeIncident_iff] at hinc
    by_cases h1 : (T.edges[j]'hj).1 = w
    · simp only [h1, ite_true] at hsup
      exact ⟨hj, (T.edges[j]'hj).2, hsup, Or.inl (Prod.ext h1 rfl)⟩
    · simp only [h1, ite_false] at hsup
      have h2 : (T.edges[j]'hj).2 = w := hinc.resolve_left h1
      exact ⟨hj, (T.edges[j]'hj).1, hsup, Or.inr (Prod.ext rfl h2)⟩
  -- Disjointness facts among the three edge classes!
  have hsup_disj_leaf : ∀ w ∈ I, ∀ j ∈ supportEdgesOf T w, j ∉ leafEdges := by
    intro w hwI j hjs hjl
    rcases hsup_endpoints w hwI j hjs with ⟨hj1, s, hsS, he1⟩
    rcases hleaf_has_leaf j hjl with ⟨hj2, u, hiu, hdu⟩
    have hne_w : T.deg w ≠ 1 := ((mem_treeInterior_iff T w).mp hwI).2.1
    have hne_s : T.deg s ≠ 1 := ((mem_treeSupports_iff T s).mp hsS).2.1
    have hiu' : edgeIncident (T.edges[j]'hj1) u = true := hiu
    rcases he1 with h | h <;> rw [h, edgeIncident_iff] at hiu' <;>
      rcases hiu' with rfl | rfl <;> contradiction
  have horig_disj_leaf : ∀ j' < T'.edges.length, origEdge j' ∉ leafEdges := by
    intro j' hj' hjl
    rcases inducedOrigEdge_spec T I hI_nd hI_lt hj' with ⟨hj1, he1⟩
    rcases hleaf_has_leaf (origEdge j') hjl with ⟨hj2, u, hiu, hdu⟩
    have he := T'.wf_lt (T'.edges[j']'hj') (List.getElem_mem hj')
    have h1 : T.deg (I[(T'.edges[j']'hj').1]'he.1) ≠ 1 :=
      ((mem_treeInterior_iff T _).mp (List.getElem_mem he.1)).2.1
    have h2 : T.deg (I[(T'.edges[j']'hj').2]'he.2.1) ≠ 1 :=
      ((mem_treeInterior_iff T _).mp (List.getElem_mem he.2.1)).2.1
    have hiu' : edgeIncident (T.edges[origEdge j']'hj1) u = true := hiu
    rcases he1 with h | h <;> rw [h, edgeIncident_iff] at hiu' <;>
      rcases hiu' with rfl | rfl <;> contradiction
  have hsup_disj_sup : ∀ w1 ∈ I, ∀ w2 ∈ I, w1 ≠ w2 →
      ∀ j ∈ supportEdgesOf T w1, j ∉ supportEdgesOf T w2 := by
    intro w1 hw1 w2 hw2 hne j hj1 hj2
    rcases hsup_endpoints w1 hw1 j hj1 with ⟨h1, s1, hs1, he1⟩
    rcases hsup_endpoints w2 hw2 j hj2 with ⟨h2, s2, hs2, he2⟩
    have hs1_notI : s1 ∉ I := by
      intro hm
      rcases ((mem_treeSupports_iff T s1).mp hs1).2.2 with ⟨u, hsu, hdu⟩
      exact ((mem_treeInterior_iff T s1).mp hm).2.2 u hsu hdu
    have hs2_notI : s2 ∉ I := by
      intro hm
      rcases ((mem_treeSupports_iff T s2).mp hs2).2.2 with ⟨u, hsu, hdu⟩
      exact ((mem_treeInterior_iff T s2).mp hm).2.2 u hsu hdu
    rcases he1 with a | a <;> rcases he2 with b | b
    · have heq := a.symm.trans b; exact hne (congrArg Prod.fst heq)
    · have heq := a.symm.trans b; have h : w1 = s2 := congrArg Prod.fst heq; exact hs2_notI (h ▸ hw1)
    · have heq := a.symm.trans b; have h : s1 = w2 := congrArg Prod.fst heq; exact hs1_notI (h.symm ▸ hw2)
    · have heq := a.symm.trans b; exact hne (congrArg Prod.snd heq)
  have horig_disj_sup : ∀ j' < T'.edges.length, ∀ w ∈ I, origEdge j' ∉ supportEdgesOf T w := by
    intro j' hj' w hwI hjs
    rcases inducedOrigEdge_spec T I hI_nd hI_lt hj' with ⟨h1, he1⟩
    rcases hsup_endpoints w hwI (origEdge j') hjs with ⟨h2, s, hsS, he2⟩
    have hs_notI : s ∉ I := by
      intro hm
      rcases ((mem_treeSupports_iff T s).mp hsS).2.2 with ⟨u, hsu, hdu⟩
      exact ((mem_treeInterior_iff T s).mp hm).2.2 u hsu hdu
    have he := T'.wf_lt (T'.edges[j']'hj') (List.getElem_mem hj')
    have hm1 : I[(T'.edges[j']'hj').1]'he.1 ∈ I := List.getElem_mem he.1
    have hm2 : I[(T'.edges[j']'hj').2]'he.2.1 ∈ I := List.getElem_mem he.2.1
    rcases he1 with a | a <;> rcases he2 with b | b
    · have heq := a.symm.trans b; have h : I[(T'.edges[j']'hj').2]'he.2.1 = s := congrArg Prod.snd heq; exact hs_notI (h ▸ hm2)
    · have heq := a.symm.trans b; have h : I[(T'.edges[j']'hj').1]'he.1 = s := congrArg Prod.fst heq; exact hs_notI (h ▸ hm1)
    · have heq := a.symm.trans b; have h : I[(T'.edges[j']'hj').1]'he.1 = s := congrArg Prod.snd heq; exact hs_notI (h ▸ hm1)
    · have heq := a.symm.trans b; have h : I[(T'.edges[j']'hj').2]'he.2.1 = s := congrArg Prod.fst heq; exact hs_notI (h ▸ hm2)
  have horig_inj : ∀ j1 (h1 : j1 < T'.edges.length) j2 (h2 : j2 < T'.edges.length),
      origEdge j1 = origEdge j2 → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    rcases inducedOrigEdge_spec T I hI_nd hI_lt h1 with ⟨ho1, he1⟩
    rcases inducedOrigEdge_spec T I hI_nd hI_lt h2 with ⟨ho2, he2⟩
    have hw1 := T'.wf_lt (T'.edges[j1]'h1) (List.getElem_mem h1)
    have hw2 := T'.wf_lt (T'.edges[j2]'h2) (List.getElem_mem h2)
    have hteq : T.edges[origEdge j1]'ho1 = T.edges[origEdge j2]'ho2 := by simp [heq]
    have hinjI : ∀ a (ha : a < I.length) b (hb : b < I.length), I[a]'ha = I[b]'hb → a = b := by
      intro a ha b hb h
      have hpa := findPosAux_get hI_nd 0 a ha
      have hpb := findPosAux_get hI_nd 0 b hb
      rw [h] at hpa; omega
    have hpair : T'.edges[j1]'h1 = ((T'.edges[j2]'h2).1, (T'.edges[j2]'h2).2) ∨
                 T'.edges[j1]'h1 = ((T'.edges[j2]'h2).2, (T'.edges[j2]'h2).1) := by
      rcases he1 with a | a <;> rcases he2 with b | b <;> rw [a, b] at hteq
      · left; exact Prod.ext (hinjI _ hw1.1 _ hw2.1 (congrArg Prod.fst hteq))
                             (hinjI _ hw1.2.1 _ hw2.2.1 (congrArg Prod.snd hteq))
      · right; exact Prod.ext (hinjI _ hw1.1 _ hw2.2.1 (congrArg Prod.fst hteq))
                              (hinjI _ hw1.2.1 _ hw2.1 (congrArg Prod.snd hteq))
      · right; exact Prod.ext (hinjI _ hw1.1 _ hw2.2.1 (congrArg Prod.snd hteq))
                              (hinjI _ hw1.2.1 _ hw2.1 (congrArg Prod.fst hteq))
      · left; exact Prod.ext (hinjI _ hw1.1 _ hw2.1 (congrArg Prod.snd hteq))
                             (hinjI _ hw1.2.1 _ hw2.2.1 (congrArg Prod.fst hteq))
    exact unique_edge_of_endpoints h1 h2 hpair (Or.inl rfl)
  -- Step 2: Exact semantic decomposition `coverFn T env = (leafEdges.all env && baseFn env)`.
  let baseFn : BoolFn Nat := fun env =>
    protectedFn T' (fun y =>
      if y < T'.n then (supportEdgesOf T (I.getD y 0)).any env
      else if y < T'.n + T'.edges.length then env (origEdge (y - T'.n))
      else false)
  have hcover_decomp : ∀ env, coverFn T env = (leafEdges.all env && baseFn env) := by
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [coverFn_iff, Bool.and_eq_true, List.all_eq_true]
    simp only [baseFn, protectedFn_iff]
    constructor
    · intro hcov
      refine ⟨?_, ?_⟩
      · intro j hj_mem
        rcases List.mem_map.mp hj_mem with ⟨u, hu, rfl⟩
        rcases (mem_treeLeaves_iff T u).mp hu with ⟨hu_lt, hdu⟩
        rcases leafEdgeIdx_spec hdu with ⟨_, _, hall⟩
        rcases hcov u hu_lt with ⟨k, hk, hinc, hke⟩
        have hkj := hall k hk hinc
        rwa [← hkj]
      · intro i hi
        have hiI : i < I.length := hi
        let w := I[i]'hiI
        have hwI : w ∈ I := List.getElem_mem hiI
        have hw_lt : w < T.n := hI_lt w hwI
        rcases hcov w hw_lt with ⟨j, hj, hinc, hje⟩
        let other := if (T.edges[j]'hj).1 = w then (T.edges[j]'hj).2 else (T.edges[j]'hj).1
        have hadj_wo : T.adj w other := by
          rw [edgeIncident_iff] at hinc
          by_cases h1 : (T.edges[j]'hj).1 = w
          · simp only [other, h1, ite_true]; left; rw [← h1]; exact List.getElem_mem hj
          · simp only [other, h1, ite_false]
            have h2 : (T.edges[j]'hj).2 = w := hinc.resolve_left h1
            right; rw [← h2]; exact List.getElem_mem hj
        have ho_lt : other < T.n := (adj_lt hadj_wo).2
        have ho_dne : T.deg other ≠ 1 := ((mem_treeInterior_iff T w).mp hwI).2.2 other hadj_wo
        by_cases hoS : other ∈ treeSupports T
        · left
          simp only [hi, ite_true, getD_eq_getElem I i 0 hiI, List.any_eq_true]
          exact ⟨j, (mem_supportEdgesOf_iff T w j).mpr ⟨hj, hinc, hoS⟩, hje⟩
        · have hoI : other ∈ I := by
            apply (mem_treeInterior_iff T other).mpr
            refine ⟨ho_lt, ho_dne, fun u hau hdu => hoS ?_⟩
            exact (mem_treeSupports_iff T other).mpr ⟨ho_lt, ho_dne, u, hau, hdu⟩
          rcases List.getElem_of_mem hoI with ⟨k, hkI, hIk⟩
          have hadj' : T'.adj i k := (inducedSubgraph_adj hiI hkI).mpr (by rw [hIk]; exact hadj_wo)
          rcases adj_iff_exists_edge.mp hadj' with ⟨j', hj', he'⟩
          right
          refine ⟨j', hj', ?_, ?_⟩
          · rcases he' with h | h <;> rw [h] <;> simp [edgeIncident]
          · simp only [show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true, Nat.add_sub_cancel_left]
            rcases inducedOrigEdge_spec T I hI_nd hI_lt hj' with ⟨ho_lt', ho_eq⟩
            have he_wf := T'.wf_lt (T'.edges[j']'hj') (List.getElem_mem hj')
            have hj_eq : origEdge j' = j := by
              have hgetI : ∀ a b (ha : a < I.length) (hb : b < I.length), a = b → I[a]'ha = I[b]'hb :=
                fun a b _ _ h => by subst h; rfl
              have h1 : T.edges[origEdge j']'ho_lt' = (w, other) ∨ T.edges[origEdge j']'ho_lt' = (other, w) := by
                rcases he' with h | h <;> rcases ho_eq with ho | ho
                · left
                  have hfst : (T'.edges[j']'hj').1 = i := congrArg Prod.fst h
                  have hsnd : (T'.edges[j']'hj').2 = k := congrArg Prod.snd h
                  exact ho.trans (Prod.ext (hgetI _ _ he_wf.1 hiI hfst) ((hgetI _ _ he_wf.2.1 hkI hsnd).trans hIk))
                · right
                  have hfst : (T'.edges[j']'hj').1 = i := congrArg Prod.fst h
                  have hsnd : (T'.edges[j']'hj').2 = k := congrArg Prod.snd h
                  exact ho.trans (Prod.ext ((hgetI _ _ he_wf.2.1 hkI hsnd).trans hIk) (hgetI _ _ he_wf.1 hiI hfst))
                · right
                  have hfst : (T'.edges[j']'hj').1 = k := congrArg Prod.fst h
                  have hsnd : (T'.edges[j']'hj').2 = i := congrArg Prod.snd h
                  exact ho.trans (Prod.ext ((hgetI _ _ he_wf.1 hkI hfst).trans hIk) (hgetI _ _ he_wf.2.1 hiI hsnd))
                · left
                  have hfst : (T'.edges[j']'hj').1 = k := congrArg Prod.fst h
                  have hsnd : (T'.edges[j']'hj').2 = i := congrArg Prod.snd h
                  exact ho.trans (Prod.ext (hgetI _ _ he_wf.2.1 hiI hsnd) ((hgetI _ _ he_wf.1 hkI hfst).trans hIk))
              have h2 : T.edges[j]'hj = (w, other) ∨ T.edges[j]'hj = (other, w) := by
                rw [edgeIncident_iff] at hinc
                by_cases hf : (T.edges[j]'hj).1 = w
                · left; simp only [other, hf, ite_true]; exact Prod.ext hf rfl
                · right; simp only [other, hf, ite_false]; exact Prod.ext rfl (hinc.resolve_left hf)
              exact unique_edge_of_endpoints ho_lt' hj h1 h2
            rwa [hj_eq]
    · rintro ⟨hleaves, hbase⟩ v hv
      by_cases hdv : T.deg v = 1
      · have hvL : v ∈ treeLeaves T := (mem_treeLeaves_iff T v).mpr ⟨hv, hdv⟩
        rcases leafEdgeIdx_spec hdv with ⟨hj, hinc, _⟩
        exact ⟨leafEdgeIdx T v, hj, hinc, hleaves _ (List.mem_map.mpr ⟨v, hvL, rfl⟩)⟩
      · by_cases hvS : v ∈ treeSupports T
        · rcases ((mem_treeSupports_iff T v).mp hvS).2.2 with ⟨u, hvu, hdu⟩
          have huL : u ∈ treeLeaves T := (mem_treeLeaves_iff T u).mpr ⟨(adj_lt hvu).2, hdu⟩
          rcases leafEdgeIdx_spec hdu with ⟨hj, hiu, hall⟩
          rcases adj_iff_exists_edge.mp hvu with ⟨k, hk, hek⟩
          have hku : k = leafEdgeIdx T u := hall k hk (by rcases hek with h | h <;> rw [h] <;> simp [edgeIncident])
          have hiv : edgeIncident (T.edges[leafEdgeIdx T u]'hj) v = true := by
            subst hku; rcases hek with h | h <;> rw [h] <;> simp [edgeIncident]
          exact ⟨leafEdgeIdx T u, hj, hiv, hleaves _ (List.mem_map.mpr ⟨u, huL, rfl⟩)⟩
        · have hvI : v ∈ I := by
            apply (mem_treeInterior_iff T v).mpr
            refine ⟨hv, hdv, fun u hvu hdu => hvS ?_⟩
            exact (mem_treeSupports_iff T v).mpr ⟨hv, hdv, u, hvu, hdu⟩
          rcases List.getElem_of_mem hvI with ⟨i, hiI, rfl⟩
          rcases hbase i hiI with hsw | ⟨j', hj', hinc', henv⟩
          · simp only [show i < T'.n from hiI, ite_true, getD_eq_getElem I i 0 hiI,
                       List.any_eq_true] at hsw
            rcases hsw with ⟨j, hjs, hje⟩
            rcases (mem_supportEdgesOf_iff T _ j).mp hjs with ⟨hj, hinc, _⟩
            exact ⟨j, hj, hinc, hje⟩
          · simp only [show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true, Nat.add_sub_cancel_left] at henv
            rcases inducedOrigEdge_spec T I hI_nd hI_lt hj' with ⟨hj, hej⟩
            have hinc : edgeIncident (T.edges[origEdge j']'hj) (I[i]'hiI) = true := by
              have hgetI : ∀ a b (ha : a < I.length) (hb : b < I.length), a = b → I[a]'ha = I[b]'hb :=
                fun a b _ _ h => by subst h; rfl
              have he_wf := T'.wf_lt (T'.edges[j']'hj') (List.getElem_mem hj')
              rw [edgeIncident_iff] at hinc' ⊢
              rcases hej with h | h <;> rw [h] <;> rcases hinc' with h' | h'
              · left; exact hgetI _ _ he_wf.1 hiI h'
              · right; exact hgetI _ _ he_wf.2.1 hiI h'
              · right; exact hgetI _ _ he_wf.1 hiI h'
              · left; exact hgetI _ _ he_wf.2.1 hiI h'
            exact ⟨origEdge j', hj, hinc, henv⟩
  -- Step 3: Exact complexity from Lower Bound + Upper Bound!
  apply exactComplexity_of_bounds
  · -- LOWER BOUND
    -- Let `rep i` and `tail i` split each nonempty `supportEdgesOf T I[i] = rep i :: tail i`.
    let rep : Nat → Nat := fun i => (supportEdgesOf T (I.getD i 0)).headD 0
    let tail : Nat → List Nat := fun i => (supportEdgesOf T (I.getD i 0)).tail
    have hsup_cons : ∀ i (hi : i < T'.n),
        supportEdgesOf T (I[i]'hi) = rep i :: tail i := by
      intro i hi
      have hlen : 1 ≤ (supportEdgesOf T (I[i]'hi)).length := by
        rw [supportEdgesOf_length]; exact hk_pos _ (List.getElem_mem hi)
      have hgd : I.getD i 0 = I[i]'hi := getD_eq_getElem I i 0 hi
      dsimp only [rep, tail]
      rw [hgd]
      cases hs : supportEdgesOf T (I[i]'hi) with
      | nil => rw [hs] at hlen; simp at hlen
      | cons a r => rfl
    have htail_len : ∀ i (hi : i < T'.n), (tail i).length = interiorSupportDeg T (I[i]'hi) - 1 := by
      intro i hi
      have h1 := supportEdgesOf_length T (I[i]'hi)
      rw [hsup_cons i hi, List.length_cons] at h1; omega
    -- Progressive function `baseFnK k`: switches `< k` use full `supportEdgesOf`, switches `≥ k` use `rep i`.
    let baseFnK : Nat → BoolFn Nat := fun k env =>
      protectedFn T' (fun y =>
        if y < T'.n then
          if y < k then (supportEdgesOf T (I.getD y 0)).any env
          else env (rep y)
        else if y < T'.n + T'.edges.length then env (origEdge (y - T'.n))
        else false)
    have hbaseK_full : baseFnK T'.n = baseFn := by
      funext env; simp only [baseFnK, baseFn]
      congr 1; funext y; by_cases hy : y < T'.n <;> simp [hy]
    -- Helper: `rep i` is distinct from `rep j` (`i ≠ j`), from `origEdge j'`, and from `tail m`.
    have hrep_mem : ∀ i (hi : i < T'.n), rep i ∈ supportEdgesOf T (I[i]'hi) := by
      intro i hi; rw [hsup_cons i hi]; exact List.mem_cons_self ..
    have htail_mem : ∀ i (hi : i < T'.n), ∀ d ∈ tail i, d ∈ supportEdgesOf T (I[i]'hi) := by
      intro i hi d hd; rw [hsup_cons i hi]; exact List.mem_cons_of_mem _ hd
    have hrep_inj : ∀ i (hi : i < T'.n) j (hj : j < T'.n), rep i = rep j → i = j := by
      intro i hi j hj heq
      by_cases hij : i = j
      · exact hij
      · exfalso
        have hneI : I[i]'hi ≠ I[j]'hj := by
          intro e
          have hpi := findPosAux_get hI_nd 0 i hi
          have hpj := findPosAux_get hI_nd 0 j hj
          rw [e] at hpi; omega
        exact hsup_disj_sup _ (List.getElem_mem hi) _ (List.getElem_mem hj) hneI (rep i)
          (hrep_mem i hi) (heq ▸ hrep_mem j hj)
    have hrep_ne_orig : ∀ i (hi : i < T'.n) j' (hj' : j' < T'.edges.length), rep i ≠ origEdge j' := by
      intro i hi j' hj' heq
      exact horig_disj_sup j' hj' _ (List.getElem_mem hi) (heq ▸ hrep_mem i hi)
    -- Base case `k = 0`: `FcLB (baseFnK 0) T'.phi` via `theorem_7_forest_exact` + `fcLB_of_var_equiv`!
    have hlb0 : FcLB (baseFnK 0) T'.phi := by
      have hfT' : IsForest T' := isForest_inducedSubgraph hT.2.2
      have hT'_lb : FcLB (protectedFn T') T'.phi := (theorem_7_forest_exact hI_pos hfT').1
      -- Inverse variable map `φ : Nat → Nat` sending `rep i ↦ i` and `origEdge j' ↦ T'.n + j'`.
      let φ : Nat → Nat := fun x =>
        if h1 : ∃ i, i < T'.n ∧ rep i = x then Classical.choose h1
        else if h2 : ∃ j', j' < T'.edges.length ∧ origEdge j' = x then T'.n + Classical.choose h2
        else T'.n + T'.edges.length
      have hφ_rep : ∀ i (hi : i < T'.n), φ (rep i) = i := by
        intro i hi
        have hex : ∃ k, k < T'.n ∧ rep k = rep i := ⟨i, hi, rfl⟩
        simp only [φ, hex, dite_true]
        have hspec := Classical.choose_spec hex
        exact hrep_inj _ hspec.1 i hi hspec.2
      have hφ_orig : ∀ j' (hj' : j' < T'.edges.length), φ (origEdge j') = T'.n + j' := by
        intro j' hj'
        have hno1 : ¬ ∃ k, k < T'.n ∧ rep k = origEdge j' := by
          rintro ⟨k, hk, heq⟩; exact hrep_ne_orig k hk j' hj' heq
        have hex2 : ∃ k, k < T'.edges.length ∧ origEdge k = origEdge j' := ⟨j', hj', rfl⟩
        simp only [φ, hno1, hex2, dite_false, dite_true]
        have hspec := Classical.choose_spec hex2
        exact congrArg (T'.n + ·) (horig_inj _ hspec.1 j' hj' hspec.2)
      apply fcLB_of_var_equiv φ hT'_lb
      intro env
      simp only [baseFnK]
      apply Bool.eq_iff_iff.mpr
      rw [protectedFn_iff, protectedFn_iff]
      constructor <;> intro h v hv
      · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
        · simp only [hv, ite_true, show ¬ (v < 0) by omega, ite_false, hφ_rep v hv] at hsw
          exact Or.inl hsw
        · simp only [show ¬ (T'.n + j' < T'.n) by omega,
                     show T'.n + j' < T'.n + T'.edges.length by omega,
                     ite_false, ite_true, Nat.add_sub_cancel_left, hφ_orig j' hj'] at he'
          exact Or.inr ⟨j', hj', hinc', he'⟩
      · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
        · left; simp only [hv, ite_true, show ¬ (v < 0) by omega, ite_false, hφ_rep v hv]; exact hsw
        · right; refine ⟨j', hj', hinc', ?_⟩
          simp only [show ¬ (T'.n + j' < T'.n) by omega,
                     show T'.n + j' < T'.n + T'.edges.length by omega,
                     ite_false, ite_true, Nat.add_sub_cancel_left, hφ_orig j' hj']
          exact he'
    -- Inductive step from `k` to `k + 1`: peel `tail k` via `fcLB_or_dup_list`!
    have hlb_ind : ∀ k, k ≤ T'.n →
        FcLB (baseFnK k) (((List.range k).map (fun i => (tail i).length)).sum + T'.phi) := by
      intro k
      induction k with
      | zero => intro _; simpa using hlb0
      | succ k ih =>
        intro hk_le
        have hk : k < T'.n := by omega
        have hprev := ih (by omega)
        have hsup_nd : (supportEdgesOf T (I[k]'hk)).Nodup := supportEdgesOf_nodup T _
        rw [hsup_cons k hk, List.nodup_cons] at hsup_nd
        have htail_nd : (tail k).Nodup := hsup_nd.2
        have hrep_not_tail : rep k ∉ tail k := hsup_nd.1
        have htail_ind : ∀ d ∈ tail k, ¬ DependsOn (baseFnK k) d := by
          intro d hd ⟨env, hne⟩
          apply hne
          have hd_sup : d ∈ supportEdgesOf T (I[k]'hk) := htail_mem k hk d hd
          apply Bool.eq_iff_iff.mpr
          simp only [baseFnK, protectedFn_iff]
          have hsw_eq : ∀ v < T'.n,
              (if v < k then (supportEdgesOf T (I.getD v 0)).any (update env d false) else update env d false (rep v)) =
              (if v < k then (supportEdgesOf T (I.getD v 0)).any (update env d true) else update env d true (rep v)) := by
            intro v hv
            by_cases hvk : v < k
            · simp only [hvk, ite_true, getD_eq_getElem I v 0 hv]
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
              have hne_vk : I[k]'hk ≠ I[v]'hv := by
                intro e
                have hpk := findPosAux_get hI_nd 0 k hk
                have hpv := findPosAux_get hI_nd 0 v hv
                rw [e] at hpk; omega
              constructor <;> rintro ⟨j, hj, hjb⟩
              · have hjd : j ≠ d := fun e => hsup_disj_sup _ (List.getElem_mem hk) _ (List.getElem_mem hv) hne_vk d hd_sup (e ▸ hj)
                exact ⟨j, hj, by simpa [update, hjd] using hjb⟩
              · have hjd : j ≠ d := fun e => hsup_disj_sup _ (List.getElem_mem hk) _ (List.getElem_mem hv) hne_vk d hd_sup (e ▸ hj)
                exact ⟨j, hj, by simpa [update, hjd] using hjb⟩
            · simp only [hvk, ite_false]
              have hne_rd : rep v ≠ d := by
                by_cases hveq : v = k
                · subst hveq; exact fun e => hrep_not_tail (e ▸ hd)
                · intro e
                  have hne_kv : I[k]'hk ≠ I[v]'hv := by
                    intro e'; have hpk := findPosAux_get hI_nd 0 k hk
                    have hpv := findPosAux_get hI_nd 0 v hv; rw [e'] at hpk; omega
                  exact hsup_disj_sup _ (List.getElem_mem hk) _ (List.getElem_mem hv) hne_kv d hd_sup (e ▸ hrep_mem v hv)
              simp [update, hne_rd]
          have hed_eq : ∀ j' < T'.edges.length, update env d false (origEdge j') = update env d true (origEdge j') := by
            intro j' hj'
            have hne_od : origEdge j' ≠ d := fun e => horig_disj_sup j' hj' _ (List.getElem_mem hk) (e ▸ hd_sup)
            simp [update, hne_od]
          constructor <;> intro h v hv
          · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
            · left; simp only [hv, ite_true] at hsw ⊢; rwa [← hsw_eq v hv]
            · right; refine ⟨j', hj', hinc', ?_⟩
              simp only [show ¬ (T'.n + j' < T'.n) by omega,
                         show T'.n + j' < T'.n + T'.edges.length by omega,
                         ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
              rwa [← hed_eq j' hj']
          · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
            · left; simp only [hv, ite_true] at hsw ⊢; rwa [hsw_eq v hv]
            · right; refine ⟨j', hj', hinc', ?_⟩
              simp only [show ¬ (T'.n + j' < T'.n) by omega,
                         show T'.n + j' < T'.n + T'.edges.length by omega,
                         ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
              rwa [hed_eq j' hj']
        have hdep_repk : DependsOn (baseFnK k) (rep k) := by
          -- Witness: set `rep i = true` iff `i < T'.n ∧ i ≠ k`, all other vars `false`!
          let env0 : Nat → Bool := fun x => decide (∃ i, i < T'.n ∧ i ≠ k ∧ rep i = x)
          refine ⟨env0, ?_⟩
          have hf : baseFnK k (update env0 (rep k) false) = false := by
            cases h : baseFnK k (update env0 (rep k) false)
            · rfl
            · exfalso
              simp only [baseFnK, protectedFn_iff] at h
              rcases h k hk with hsw | ⟨j', hj', _, he'⟩
              · simp only [hk, ite_true, show ¬ (k < k) by omega, ite_false, update] at hsw
                cases hsw
              · simp only [show ¬ (T'.n + j' < T'.n) by omega,
                           show T'.n + j' < T'.n + T'.edges.length by omega,
                           ite_false, ite_true, Nat.add_sub_cancel_left] at he'
                have hne_or : origEdge j' ≠ rep k := Ne.symm (hrep_ne_orig k hk j' hj')
                simp only [update, hne_or, ite_false, env0, decide_eq_true_eq] at he'
                rcases he' with ⟨i, hi, _, hri⟩
                exact hrep_ne_orig i hi j' hj' hri
          have ht : baseFnK k (update env0 (rep k) true) = true := by
            simp only [baseFnK, protectedFn_iff]
            intro v hv
            left
            simp only [hv, ite_true]
            by_cases hvk : v < k
            · simp only [hvk, ite_true, getD_eq_getElem I v 0 hv, List.any_eq_true]
              refine ⟨rep v, hrep_mem v hv, ?_⟩
              have hne_rk : rep v ≠ rep k := fun e => (by omega : v ≠ k) (hrep_inj v hv k hk e)
              simp only [update, hne_rk, ite_false, env0, decide_eq_true_eq]
              exact ⟨v, hv, by omega, rfl⟩
            · simp only [hvk, ite_false]
              by_cases hveq : v = k
              · subst hveq; simp [update]
              · have hne_rk : rep v ≠ rep k := fun e => hveq (hrep_inj v hv k hk e)
                simp only [update, hne_rk, ite_false, env0, decide_eq_true_eq]
                exact ⟨v, hv, hveq, rfl⟩
          rw [hf, ht]; simp
        have hstep := fcLB_or_dup_list (tail k) htail_nd hrep_not_tail htail_ind hdep_repk hprev
        have hstep_eq : ∀ env,
            baseFnK k (update env (rep k) (env (rep k) || (tail k).any env)) = baseFnK (k + 1) env := by
          intro env
          apply Bool.eq_iff_iff.mpr
          simp only [baseFnK, protectedFn_iff]
          have hsw_eq : ∀ v < T'.n,
              (if v < k then (supportEdgesOf T (I.getD v 0)).any (update env (rep k) (env (rep k) || (tail k).any env))
               else update env (rep k) (env (rep k) || (tail k).any env) (rep v)) =
              (if v < k + 1 then (supportEdgesOf T (I.getD v 0)).any env else env (rep v)) := by
            intro v hv
            by_cases hvk : v < k
            · have hvk1 : v < k + 1 := by omega
              simp only [hvk, hvk1, ite_true, getD_eq_getElem I v 0 hv]
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
              have hne_kv : I[k]'hk ≠ I[v]'hv := by
                intro e; have hpk := findPosAux_get hI_nd 0 k hk
                have hpv := findPosAux_get hI_nd 0 v hv; rw [e] at hpk; omega
              constructor <;> rintro ⟨j, hj, hjb⟩
              · have hne_j : j ≠ rep k := fun e => hsup_disj_sup _ (List.getElem_mem hk) _ (List.getElem_mem hv) hne_kv (rep k) (hrep_mem k hk) (e ▸ hj)
                exact ⟨j, hj, by simpa [update, hne_j] using hjb⟩
              · have hne_j : j ≠ rep k := fun e => hsup_disj_sup _ (List.getElem_mem hk) _ (List.getElem_mem hv) hne_kv (rep k) (hrep_mem k hk) (e ▸ hj)
                exact ⟨j, hj, by simpa [update, hne_j] using hjb⟩
            · by_cases hveq : v = k
              · subst hveq
                simp only [show ¬ (v < v) by omega, show v < v + 1 by omega, ite_false, ite_true,
                           update, getD_eq_getElem I v 0 hv]
                rw [hsup_cons v hv]; simp [List.any_cons]
              · have hne_v : ¬ (v < k + 1) := by omega
                have hne_rk : rep v ≠ rep k := fun e => hveq (hrep_inj v hv k hk e)
                simp [hvk, hne_v, update, hne_rk]
          have hed_eq : ∀ j' < T'.edges.length,
              update env (rep k) (env (rep k) || (tail k).any env) (origEdge j') = env (origEdge j') := by
            intro j' hj'
            simp [update, Ne.symm (hrep_ne_orig k hk j' hj')]
          constructor <;> intro h v hv
          · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
            · left; simp only [hv, ite_true] at hsw ⊢; rwa [← hsw_eq v hv]
            · right; refine ⟨j', hj', hinc', ?_⟩
              simp only [show ¬ (T'.n + j' < T'.n) by omega,
                         show T'.n + j' < T'.n + T'.edges.length by omega,
                         ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
              rwa [← hed_eq j' hj']
          · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
            · left; simp only [hv, ite_true] at hsw ⊢; rwa [hsw_eq v hv]
            · right; refine ⟨j', hj', hinc', ?_⟩
              simp only [show ¬ (T'.n + j' < T'.n) by omega,
                         show T'.n + j' < T'.n + T'.edges.length by omega,
                         ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
              rwa [hed_eq j' hj']
        have hlb_k1 := fcLB_of_eq hstep hstep_eq
        refine fcLB_mono hlb_k1 ?_
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        omega
    -- Sum equivalence: `((List.range T'.n).map (fun i => (tail i).length)).sum = (I.map (fun w => interiorSupportDeg T w - 1)).sum`
    have hsum_tails : ((List.range T'.n).map (fun i => (tail i).length)).sum =
                      (I.map (fun w => interiorSupportDeg T w - 1)).sum := by
      have haux : ∀ (L : List Nat) (f : Nat → Nat),
          ((List.range L.length).map (fun i => f (L.getD i 0))).sum = (L.map f).sum := by
        intro L f
        induction L with
        | nil => simp
        | cons a r ih =>
          rw [List.length_cons, list_range_succ_eq_cons, List.map_cons, List.map_map,
              List.sum_cons, List.map_cons, List.sum_cons]
          exact congrArg (f a + ·) ih
      have hcong : (List.range T'.n).map (fun i => (tail i).length) =
                   (List.range I.length).map (fun i => interiorSupportDeg T (I.getD i 0) - 1) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        rw [htail_len i hi, getD_eq_getElem I i 0 hi]
      rw [hcong]
      exact haux I (fun w => interiorSupportDeg T w - 1)
    have hbase_lb : FcLB baseFn ((I.map (fun w => interiorSupportDeg T w - 1)).sum + T'.phi) := by
      rw [← hbaseK_full, ← hsum_tails]
      exact hlb_ind T'.n (Nat.le_refl _)
    have hbase_nc : NonConst baseFn := by
      refine ⟨fun _ => false, fun _ => true, ?_⟩
      have hf : baseFn (fun _ => false) = false := by
        cases h : baseFn (fun _ => false)
        · rfl
        · exfalso; simp only [baseFn, protectedFn_iff] at h
          rcases h 0 hI_pos with hsw | ⟨j', hj', _, he'⟩
          · simp only [show 0 < T'.n from hI_pos, ite_true, List.any_eq_true] at hsw
            rcases hsw with ⟨_, _, hfalse⟩; cases hfalse
          · simp only [show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true] at he'
            cases he'
      have ht : baseFn (fun _ => true) = true := by
        simp only [baseFn, protectedFn_iff]
        intro v hv; left
        simp only [hv, ite_true, getD_eq_getElem I v 0 hv, List.any_eq_true]
        exact ⟨rep v, hrep_mem v hv, trivial⟩
      rw [hf, ht]; simp
    have hbase_ind_leaf : ∀ x ∈ leafEdges, ¬ DependsOn baseFn x := by
      intro x hx ⟨env, hne⟩
      apply hne
      apply Bool.eq_iff_iff.mpr
      simp only [baseFn, protectedFn_iff]
      have hsw_eq : ∀ v < T'.n,
          (supportEdgesOf T (I.getD v 0)).any (update env x false) =
          (supportEdgesOf T (I.getD v 0)).any (update env x true) := by
        intro v hv
        rw [getD_eq_getElem I v 0 hv]
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        constructor <;> rintro ⟨j, hj, hjb⟩
        · have hjx : j ≠ x := fun e => hsup_disj_leaf _ (List.getElem_mem hv) j hj (e ▸ hx)
          exact ⟨j, hj, by simpa [update, hjx] using hjb⟩
        · have hjx : j ≠ x := fun e => hsup_disj_leaf _ (List.getElem_mem hv) j hj (e ▸ hx)
          exact ⟨j, hj, by simpa [update, hjx] using hjb⟩
      have hed_eq : ∀ j' < T'.edges.length,
          update env x false (origEdge j') = update env x true (origEdge j') := by
        intro j' hj'
        have hox : origEdge j' ≠ x := fun e => horig_disj_leaf j' hj' (e ▸ hx)
        simp [update, hox]
      constructor <;> intro h v hv
      · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
        · left; simp only [hv, ite_true] at hsw ⊢; rwa [← hsw_eq v hv]
        · right; refine ⟨j', hj', hinc', ?_⟩
          simp only [show ¬ (T'.n + j' < T'.n) by omega,
                     show T'.n + j' < T'.n + T'.edges.length by omega,
                     ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
          rwa [← hed_eq j' hj']
      · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
        · left; simp only [hv, ite_true] at hsw ⊢; rwa [hsw_eq v hv]
        · right; refine ⟨j', hj', hinc', ?_⟩
          simp only [show ¬ (T'.n + j' < T'.n) by omega,
                     show T'.n + j' < T'.n + T'.edges.length by omega,
                     ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
          rwa [hed_eq j' hj']
    have hfull_lb := fcLB_and_unit_list hleafEdges_nodup hbase_nc hbase_ind_leaf hbase_lb
    have hlen_leaf : leafEdges.length = (treeLeaves T).length := List.length_map _
    rw [hlen_leaf] at hfull_lb
    exact fcLB_mono (fcLB_of_eq hfull_lb (fun env => (hcover_decomp env).symm)) (by omega)
  · -- UPPER BOUND
    -- Step U1: `protectedFn T'` mapped to `Sum Nat Nat` (`inl i` for switch `i`, `inr (origEdge j')` for edge `j'`).
    let ψ : Nat → Sum Nat Nat := fun y =>
      if y < T'.n then Sum.inl y
      else if y < T'.n + T'.edges.length then Sum.inr (origEdge (y - T'.n))
      else Sum.inr 0
    have hT'_ub : MonUB (protectedFn T') T'.phi := protectedFn_monUB hI_pos
    have hsum0 : MonUB (fun env : Sum Nat Nat → Bool => protectedFn T' (fun y => env (ψ y))) T'.phi :=
      monUB_mapVars ψ hT'_ub
    -- Step U2: Iteratively substitute `Sum.inl i` by `(supportEdgesOf T I[i]).any (env ∘ Sum.inr)` for `i < k`.
    let subFn : Nat → BoolFn (Sum Nat Nat) := fun k env =>
      protectedFn T' (fun y =>
        if y < T'.n then
          if y < k then (supportEdgesOf T (I.getD y 0)).any (fun e => env (Sum.inr e))
          else env (Sum.inl y)
        else if y < T'.n + T'.edges.length then env (Sum.inr (origEdge (y - T'.n)))
        else false)
    have hsub_ub : ∀ k, k ≤ T'.n →
        MonUB (subFn k) (T'.phi + ((List.range k).map (fun i => interiorSupportDeg T (I.getD i 0) - 1)).sum) := by
      intro k
      induction k with
      | zero =>
        intro _
        apply monUB_mono (monUB_eq hsum0 _) (by simp)
        intro env
        apply Bool.eq_iff_iff.mpr
        simp only [subFn, protectedFn_iff]
        constructor <;> intro h v hv
        · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
          · left; simp only [ψ, hv, ite_true] at hsw; simpa [hv] using hsw
          · right; refine ⟨j', hj', hinc', ?_⟩
            simp only [ψ, show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
            exact he'
        · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
          · left; simp only [hv, ite_true, show ¬ (v < 0) by omega, ite_false] at hsw
            simpa [ψ, hv] using hsw
          · right; refine ⟨j', hj', hinc', ?_⟩
            simp only [show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true, Nat.add_sub_cancel_left] at he'
            simpa [ψ, show ¬ (T'.n + j' < T'.n) by omega,
                   show T'.n + j' < T'.n + T'.edges.length by omega,
                   Nat.add_sub_cancel_left] using he'
      | succ k ih =>
        intro hk_le
        have hk : k < T'.n := by omega
        have hprev := ih (by omega)
        let supL : List (Sum Nat Nat) := (supportEdgesOf T (I.getD k 0)).map Sum.inr
        have hsup_len : supL.length = interiorSupportDeg T (I.getD k 0) := by
          simp [supL, supportEdgesOf_length]
        have hsup_ne : supL ≠ [] := by
          intro h
          have h0 : supL.length = 0 := by rw [h]; rfl
          rw [hsup_len, getD_eq_getElem I k 0 hk] at h0
          have := hk_pos _ (List.getElem_mem hk); omega
        have hsup_ub : MonUB (fun env : Sum Nat Nat → Bool => supL.any env) (interiorSupportDeg T (I.getD k 0) - 1) := by
          rw [← hsup_len]; exact monUB_orList supL hsup_ne
        have hcomb := monUB_substVar (Sum.inl k) hprev hsup_ub
        apply monUB_mono (monUB_eq hcomb _) (by
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          omega)
        intro env
        apply Bool.eq_iff_iff.mpr
        simp only [subFn, protectedFn_iff]
        have hany_eq : supL.any env = (supportEdgesOf T (I.getD k 0)).any (fun e => env (Sum.inr e)) := by
          simp [supL, List.any_map, Function.comp_def]
        have hupd_inr : ∀ e, update env (Sum.inl k) (supL.any env) (Sum.inr e) = env (Sum.inr e) := by
          intro e; simp [update]
        have hsw_eq : ∀ v < T'.n,
            (if v < k then (supportEdgesOf T (I.getD v 0)).any (fun e => update env (Sum.inl k) (supL.any env) (Sum.inr e))
             else update env (Sum.inl k) (supL.any env) (Sum.inl v)) =
            (if v < k + 1 then (supportEdgesOf T (I.getD v 0)).any (fun e => env (Sum.inr e))
             else env (Sum.inl v)) := by
          intro v hv
          by_cases hvk : v < k
          · simp [hvk, show v < k + 1 by omega, hupd_inr]
          · by_cases hveq : v = k
            · subst hveq; simp [show ¬ (v < v) by omega, show v < v + 1 by omega, update, hany_eq]
            · simp [hvk, show ¬ (v < k + 1) by omega, update, hveq]
        constructor <;> intro h v hv
        · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
          · left; simp only [hv, ite_true] at hsw ⊢; rwa [← hsw_eq v hv]
          · right; refine ⟨j', hj', hinc', ?_⟩
            simp only [show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
            rwa [hupd_inr] at he'
        · rcases h v hv with hsw | ⟨j', hj', hinc', he'⟩
          · left; simp only [hv, ite_true] at hsw ⊢; rwa [hsw_eq v hv]
          · right; refine ⟨j', hj', hinc', ?_⟩
            simp only [show ¬ (T'.n + j' < T'.n) by omega,
                       show T'.n + j' < T'.n + T'.edges.length by omega,
                       ite_false, ite_true, Nat.add_sub_cancel_left] at he' ⊢
            rwa [hupd_inr]
    -- Step U3: Map `Sum Nat Nat → Nat` (`inr e ↦ e`, `inl _ ↦ 0`), obtaining `MonUB baseFn`.
    have hsum_deg : ((List.range T'.n).map (fun i => interiorSupportDeg T (I.getD i 0) - 1)).sum =
                    (I.map (fun w => interiorSupportDeg T w - 1)).sum := by
      have haux : ∀ (L : List Nat) (f : Nat → Nat),
          ((List.range L.length).map (fun i => f (L.getD i 0))).sum = (L.map f).sum := by
        intro L f; induction L with
        | nil => simp
        | cons a r ih =>
          rw [List.length_cons, list_range_succ_eq_cons, List.map_cons, List.map_map,
              List.sum_cons, List.map_cons, List.sum_cons]
          exact congrArg (f a + ·) ih
      exact haux I (fun w => interiorSupportDeg T w - 1)
    have hbase_ub : MonUB baseFn (T'.phi + (I.map (fun w => interiorSupportDeg T w - 1)).sum) := by
      have h1 := monUB_mapVars (fun s : Sum Nat Nat => match s with | Sum.inl _ => 0 | Sum.inr e => e)
        (hsub_ub T'.n (Nat.le_refl _))
      rw [hsum_deg] at h1
      apply monUB_eq h1
      intro env
      simp only [subFn, baseFn]
      congr 1; funext y
      by_cases hy : y < T'.n
      · simp [hy]
      · by_cases hy2 : y < T'.n + T'.edges.length <;> simp [hy, hy2]
    -- Step U4: AND with `leafEdges` using `monUB_and_varList`!
    have hfull_ub := monUB_and_varList leafEdges hbase_ub
    have hlen_leaf : leafEdges.length = (treeLeaves T).length := List.length_map _
    rw [hlen_leaf] at hfull_ub
    exact monUB_mono (monUB_eq hfull_ub (fun env => (hcover_decomp env).symm)) (by omega)

end FcKernel
