import FcKernel.Circuit
import FcKernel.WireCount
import FcKernel.Rules
import FcKernel.CNF

namespace FcKernel

/-!
# Protected Graphs, Universal Matching-Factorization Upper Bound, Lemma P4, Theorem 5 & Theorem 5B

This module formalizes:
1. Monotone circuit combinators (`monUB_const`, `monUB_var`, `monUB_and`, `monUB_or`, `monUB_orList`, `monUB_andPairs`).
2. Finite simple graphs (`FinGraph`), `protectedCNF`, `coverCNF`, `protectedFn`, `coverFn`, degrees, handshaking lemma.
3. Matchings, maximum matching number `ν(G)`, `Φ(G) := 2|E| + |V| - 1 - ν(G)`, and the
   **Universal Matching-Factorization Monotone Upper Bound** `MonUB (protectedFn G) G.phi` (and `coverFn_monUB_of_matching`).
4. Edge deletion (`deleteEdge`), vertex deletion (`deleteVertex`), switch-to-cover pinning, and graph isomorphism (`GraphIso` + computable `checkGraphIso`).
5. **Lemma P2 for protected graphs** (`protectedFn_no_three_equal` whenever `δ(G) ≥ 2`).
6. **Lemma P4** (Minimum-Circuit Fanout-2 Both-Sides First-Gate Elimination).
7. **Master Hybrid Theorem 5 / 5B**, **Theorem 5 (`+1` Amplification Metatheorem)**, and **Theorem 5B (`+2` Amplification Metatheorem)**.

Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

/-! ## Section 1: Monotone Circuit Combinators -/

def shiftWire {α : Type} (d : Nat) : Wire α → Wire α
  | .const b => .const b
  | .var x   => .var x
  | .gate i  => .gate (i + d)

def shiftLit {α : Type} (d : Nat) (l : Lit α) : Lit α :=
  ⟨shiftWire d l.wire, l.neg⟩

def shiftGate {α : Type} (d : Nat) (g : Gate α) : Gate α :=
  ⟨g.op, shiftLit d g.lhs, shiftLit d g.rhs⟩

def combineCircuit {α : Type} (op : GateOp) (C1 C2 : Circuit α) : Circuit α where
  size := C1.size + C2.size + 1
  gate i :=
    if i < C1.size then C1.gate i
    else if i < C1.size + C2.size then shiftGate C1.size (C2.gate (i - C1.size))
    else ⟨op, C1.out, shiftLit C1.size C2.out⟩
  out := ⟨.gate (C1.size + C2.size), false⟩

theorem shiftWire_lt {α : Type} {w : Wire α} {d i : Nat} (h : w.lt i) :
    (shiftWire d w).lt (i + d) := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j => exact Nat.add_lt_add_right h d

theorem shiftWire_lt_of_le {α : Type} {w : Wire α} {d i k : Nat} (h : w.lt i) (hle : i + d ≤ k) :
    (shiftWire d w).lt k := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j =>
    have : j < i := h
    show j + d < k
    omega

theorem wire_lt_mono {α : Type} {w : Wire α} {i k : Nat} (h : w.lt i) (hle : i ≤ k) :
    w.lt k := by
  cases w with
  | const _ => trivial
  | var _ => trivial
  | gate j =>
    have : j < i := h
    show j < k
    omega

theorem combineCircuit_wf {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) :
    (combineCircuit op C1 C2).WellFormed := by
  constructor
  · intro i hi
    simp only [combineCircuit] at hi ⊢
    by_cases hlt1 : i < C1.size
    · simp only [hlt1, ite_true]
      exact h1.1 i hlt1
    · simp only [hlt1, ite_false]
      by_cases hlt2 : i < C1.size + C2.size
      · simp only [hlt2, ite_true]
        have ⟨hl, hr⟩ := h2.1 (i - C1.size) (by omega)
        constructor
        · exact shiftWire_lt_of_le hl (by omega)
        · exact shiftWire_lt_of_le hr (by omega)
      · simp only [hlt2, ite_false]
        have hi_eq : i = C1.size + C2.size := by omega
        subst hi_eq
        exact ⟨wire_lt_mono h1.2 (by omega), shiftWire_lt_of_le h2.2 (by omega)⟩
  · show C1.size + C2.size < C1.size + C2.size + 1
    omega

theorem combineCircuit_mon {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.IsMonotone) (h2 : C2.IsMonotone) :
    (combineCircuit op C1 C2).IsMonotone := by
  constructor
  · intro i hi
    simp only [combineCircuit] at hi ⊢
    by_cases hlt1 : i < C1.size
    · simp only [hlt1, ite_true]; exact h1.1 i hlt1
    · simp only [hlt1, ite_false]
      by_cases hlt2 : i < C1.size + C2.size
      · simp only [hlt2, ite_true]
        have ⟨hl, hr⟩ := h2.1 (i - C1.size) (by omega)
        exact ⟨hl, hr⟩
      · simp only [hlt2, ite_false]
        exact ⟨h1.2, h2.2⟩
  · rfl

theorem combineCircuit_evalGate_left {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    ∀ i < C1.size, (combineCircuit op C1 C2).evalGate env i = C1.evalGate env i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hwf := combineCircuit_wf (op := op) h1 h2
    rw [Circuit.evalGate_eq hwf env (show i < C1.size + C2.size + 1 by omega),
        Circuit.evalGate_eq h1 env hi]
    have hgi : (combineCircuit op C1 C2).gate i = C1.gate i := by
      simp [combineCircuit, hi]
    rw [hgi]
    have hlit : ∀ l : Lit α, l.wire.lt i →
        (combineCircuit op C1 C2).evalLit env l = C1.evalLit env l := by
      intro l hl
      cases hw : l.wire with
      | const b => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [Circuit.evalLit, Circuit.evalWire, hw]
      | gate j =>
        rw [hw] at hl
        have hj : j < i := hl
        simp only [Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih j hj (Nat.lt_trans hj hi))
    have ⟨hl, hr⟩ := h1.1 i hi
    rw [hlit _ hl, hlit _ hr]

theorem combineCircuit_evalGate_right {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    ∀ j < C2.size, (combineCircuit op C1 C2).evalGate env (j + C1.size) = C2.evalGate env j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    have hwf := combineCircuit_wf (op := op) h1 h2
    rw [Circuit.evalGate_eq hwf env (show j + C1.size < C1.size + C2.size + 1 by omega),
        Circuit.evalGate_eq h2 env hj]
    have hgj : (combineCircuit op C1 C2).gate (j + C1.size) = shiftGate C1.size (C2.gate j) := by
      have hnot1 : ¬ (j + C1.size < C1.size) := by omega
      have hlt2 : j + C1.size < C1.size + C2.size := by omega
      have hsub : j + C1.size - C1.size = j := by omega
      simp [combineCircuit, hnot1, hlt2, hsub]
    rw [hgj]
    simp only [shiftGate]
    have hlit : ∀ l : Lit α, l.wire.lt j →
        (combineCircuit op C1 C2).evalLit env (shiftLit C1.size l) = C2.evalLit env l := by
      intro l hl
      cases hw : l.wire with
      | const b => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
      | var x => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
      | gate k =>
        rw [hw] at hl
        have hk : k < j := hl
        simp only [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
        exact congrArg (fun v => xor v l.neg) (ih k hk (Nat.lt_trans hk hj))
    have ⟨hl, hr⟩ := h2.1 j hj
    rw [hlit _ hl, hlit _ hr]

theorem combineCircuit_eval {α : Type} {op : GateOp} {C1 C2 : Circuit α}
    (h1 : C1.WellFormed) (h2 : C2.WellFormed) (env : α → Bool) :
    (combineCircuit op C1 C2).eval env = op.eval (C1.eval env) (C2.eval env) := by
  have hwf := combineCircuit_wf (op := op) h1 h2
  change (combineCircuit op C1 C2).evalLit env ⟨.gate (C1.size + C2.size), false⟩ =
         op.eval (C1.evalLit env C1.out) (C2.evalLit env C2.out)
  simp only [Circuit.evalLit, Circuit.evalWire, Bool.xor_false]
  rw [Circuit.evalGate_eq hwf env (show C1.size + C2.size < C1.size + C2.size + 1 by omega)]
  have hgo : (combineCircuit op C1 C2).gate (C1.size + C2.size) =
      ⟨op, C1.out, shiftLit C1.size C2.out⟩ := by
    have hnot1 : ¬ (C1.size + C2.size < C1.size) := by omega
    have hnot2 : ¬ (C1.size + C2.size < C1.size + C2.size) := by omega
    simp [combineCircuit, hnot1, hnot2]
  rw [hgo]
  have hL : (combineCircuit op C1 C2).evalLit env C1.out = C1.evalLit env C1.out := by
    cases hw : C1.out.wire with
    | const b => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | var x => simp [Circuit.evalLit, Circuit.evalWire, hw]
    | gate i =>
      have hi : i < C1.size := by have h := h1.2; rw [hw] at h; exact h
      simp only [Circuit.evalLit, Circuit.evalWire, hw]
      exact congrArg (fun v => xor v C1.out.neg) (combineCircuit_evalGate_left h1 h2 env i hi)
  have hR : (combineCircuit op C1 C2).evalLit env (shiftLit C1.size C2.out) = C2.evalLit env C2.out := by
    cases hw : C2.out.wire with
    | const b => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
    | var x => simp [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
    | gate j =>
      have hj : j < C2.size := by have h := h2.2; rw [hw] at h; exact h
      simp only [shiftLit, shiftWire, Circuit.evalLit, Circuit.evalWire, hw]
      exact congrArg (fun v => xor v C2.out.neg) (combineCircuit_evalGate_right h1 h2 env j hj)
  rw [hL, hR]
  rfl

theorem monUB_mono {α : Type} {f : BoolFn α} {m n : Nat} (h : MonUB f m) (hle : m ≤ n) :
    MonUB f n := by
  rcases h with ⟨C, hwf, hmon, hev, hsz⟩
  exact ⟨C, hwf, hmon, hev, Nat.le_trans hsz hle⟩

theorem monUB_eq {α : Type} {f g : BoolFn α} {n : Nat} (h : MonUB f n) (heq : ∀ env, f env = g env) :
    MonUB g n := by
  rcases h with ⟨C, hwf, hmon, hev, hsz⟩
  exact ⟨C, hwf, hmon, by funext env; rw [← heq env, hev], hsz⟩

theorem monUB_const {α : Type} (b : Bool) : MonUB (fun _ : α → Bool => b) 0 := by
  refine ⟨⟨0, fun _ => ⟨.and, ⟨.const false, false⟩, ⟨.const false, false⟩⟩, ⟨.const b, false⟩⟩,
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩, ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩, ?_, Nat.le_refl 0⟩
  funext env; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire]

theorem monUB_var {α : Type} (x : α) : MonUB (fun env : α → Bool => env x) 0 := by
  refine ⟨⟨0, fun _ => ⟨.and, ⟨.const false, false⟩, ⟨.const false, false⟩⟩, ⟨.var x, false⟩⟩,
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩, ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩, ?_, Nat.le_refl 0⟩
  funext env; simp [Circuit.eval, Circuit.evalLit, Circuit.evalWire]

theorem monUB_op {α : Type} (op : GateOp) {f g : BoolFn α} {m n : Nat}
    (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => op.eval (f env) (g env)) (m + n + 1) := by
  rcases hf with ⟨C1, hwf1, hmon1, hev1, hsz1⟩
  rcases hg with ⟨C2, hwf2, hmon2, hev2, hsz2⟩
  refine ⟨combineCircuit op C1 C2, combineCircuit_wf hwf1 hwf2, combineCircuit_mon hmon1 hmon2, ?_, ?_⟩
  · funext env
    rw [combineCircuit_eval hwf1 hwf2 env, hev1, hev2]
  · show C1.size + C2.size + 1 ≤ m + n + 1; omega

theorem monUB_and {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => f env && g env) (m + n + 1) :=
  monUB_op .and hf hg

theorem monUB_or {α : Type} {f g : BoolFn α} {m n : Nat}
    (hf : MonUB f m) (hg : MonUB g n) :
    MonUB (fun env => f env || g env) (m + n + 1) :=
  monUB_op .or hf hg

theorem monUB_orList {α : Type} :
    ∀ (xs : List α), xs ≠ [] → MonUB (fun env => xs.any env) (xs.length - 1) := by
  intro xs
  induction xs with
  | nil => intro h; exact (h rfl).elim
  | cons x rest ih =>
    intro _
    cases rest with
    | nil =>
      exact monUB_eq (monUB_var x) (fun env => by simp)
    | cons y tail =>
      have hsub := ih (by simp)
      have hcomb := monUB_or (monUB_var x) hsub
      apply monUB_mono (monUB_eq hcomb (fun env => by simp))
      simp

theorem monUB_andPairs {α : Type} :
    ∀ (ps : List (BoolFn α × Nat)), ps ≠ [] →
      (∀ p ∈ ps, MonUB p.1 p.2) →
      MonUB (fun env => ps.all (fun p => p.1 env)) ((ps.map Prod.snd).sum + ps.length - 1) := by
  intro ps
  induction ps with
  | nil => intro h; exact (h rfl).elim
  | cons p rest ih =>
    intro _ hall
    cases rest with
    | nil =>
      have hp := hall p (List.mem_cons_self ..)
      apply monUB_mono (monUB_eq hp (fun env => by simp))
      simp
    | cons q tail =>
      have hp := hall p (List.mem_cons_self ..)
      have hrest := ih (by simp) (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      have hcomb := monUB_and hp hrest
      apply monUB_mono (monUB_eq hcomb (fun env => by simp))
      simp; omega

/-! ## Section 2: Finite Simple Graphs (`FinGraph`) & Protected/Cover CNFs -/

structure FinGraph where
  n : Nat
  edges : List (Nat × Nat)
  wf_lt : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
  wf_nodup : edges.Nodup
  wf_no_rev : ∀ e ∈ edges, (e.2, e.1) ∉ edges

def edgeIncident (e : Nat × Nat) (v : Nat) : Bool :=
  (e.1 == v) || (e.2 == v)

theorem edgeIncident_iff (e : Nat × Nat) (v : Nat) :
    edgeIncident e v = true ↔ e.1 = v ∨ e.2 = v := by
  simp [edgeIncident]

def incidentEdgeIdxsAux : List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, _ => []
  | e :: rest, idx, v =>
    if edgeIncident e v then idx :: incidentEdgeIdxsAux rest (idx + 1) v
    else incidentEdgeIdxsAux rest (idx + 1) v

def incidentEdgeIdxs (edges : List (Nat × Nat)) (v : Nat) : List Nat :=
  incidentEdgeIdxsAux edges 0 v

def FinGraph.deg (G : FinGraph) (v : Nat) : Nat :=
  (incidentEdgeIdxs G.edges v).length

theorem mem_incidentEdgeIdxsAux_iff :
    ∀ (es : List (Nat × Nat)) (idx v j : Nat),
      j ∈ incidentEdgeIdxsAux es idx v ↔
        idx ≤ j ∧ ∃ (h : j - idx < es.length), edgeIncident es[j - idx] v = true := by
  intro es
  induction es with
  | nil =>
    intro idx v j
    simp [incidentEdgeIdxsAux]
  | cons e rest ih =>
    intro idx v j
    simp only [incidentEdgeIdxsAux]
    cases he : edgeIncident e v
    · simp only [Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨hle, hlt, hinc⟩
        have hs : j - idx = (j - (idx + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        simp only [hs, List.getElem_cons_succ]; exact hinc
      · rintro ⟨hle, hlt, hinc⟩
        by_cases hj : j = idx
        · subst hj
          simp only [Nat.sub_self, List.getElem_cons_zero] at hinc
          rw [he] at hinc; cases hinc
        · have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp at hlt; omega, ?_⟩
          simp only [hs, List.getElem_cons_succ] at hinc; exact hinc
    · simp only [ite_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hle, hlt, hinc⟩)
        · exact ⟨Nat.le_refl _, by simp, by simpa using he⟩
        · have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_⟩
          simp only [hs, List.getElem_cons_succ]; exact hinc
      · rintro ⟨hle, hlt, hinc⟩
        by_cases hj : j = idx
        · exact Or.inl hj
        · right
          have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          refine ⟨by omega, by simp at hlt; omega, ?_⟩
          simp only [hs, List.getElem_cons_succ] at hinc; exact hinc

theorem mem_incidentEdgeIdxs_iff (es : List (Nat × Nat)) (v j : Nat) :
    j ∈ incidentEdgeIdxs es v ↔ ∃ (h : j < es.length), edgeIncident es[j] v = true := by
  simp [incidentEdgeIdxs, mem_incidentEdgeIdxsAux_iff]

theorem incidentEdgeIdxsAux_ge :
    ∀ (es : List (Nat × Nat)) (idx v j : Nat),
      j ∈ incidentEdgeIdxsAux es idx v → idx ≤ j := by
  intro es idx v j h
  exact ((mem_incidentEdgeIdxsAux_iff es idx v j).mp h).1

theorem incidentEdgeIdxsAux_strictlySorted :
    ∀ (es : List (Nat × Nat)) (idx v : Nat),
      isStrictlySorted (incidentEdgeIdxsAux es idx v) = true := by
  intro es
  induction es with
  | nil => intro idx v; rfl
  | cons e rest ih =>
    intro idx v
    simp only [incidentEdgeIdxsAux]
    cases edgeIncident e v
    · exact ih (idx + 1) v
    · simp only [ite_true]
      cases hsub : incidentEdgeIdxsAux rest (idx + 1) v with
      | nil => rfl
      | cons k ks =>
        have hk : idx + 1 ≤ k := incidentEdgeIdxsAux_ge rest (idx + 1) v k (by rw [hsub]; exact List.mem_cons_self ..)
        have hih := ih (idx + 1) v
        rw [hsub] at hih
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hih⟩

theorem incidentEdgeIdxs_strictlySorted (es : List (Nat × Nat)) (v : Nat) :
    isStrictlySorted (incidentEdgeIdxs es v) = true :=
  incidentEdgeIdxsAux_strictlySorted es 0 v

theorem incidentEdgeIdxs_nodup (es : List (Nat × Nat)) (v : Nat) :
    (incidentEdgeIdxs es v).Nodup :=
  isStrictlySorted_nodup (incidentEdgeIdxs_strictlySorted es v)

theorem incidentEdgeIdxsAux_length_indep :
    ∀ (es : List (Nat × Nat)) (idx1 idx2 v : Nat),
      (incidentEdgeIdxsAux es idx1 v).length = (incidentEdgeIdxsAux es idx2 v).length := by
  intro es
  induction es with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
    intro idx1 idx2 v
    simp only [incidentEdgeIdxsAux]
    cases edgeIncident e v
    · exact ih (idx1 + 1) (idx2 + 1) v
    · simp only [ite_true, List.length_cons, ih (idx1 + 1) (idx2 + 1) v]

theorem sum_range_deg_aux (n : Nat) :
    ∀ (es : List (Nat × Nat)),
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      ((List.range n).map (fun v => (incidentEdgeIdxs es v).length)).sum = 2 * es.length := by
  intro es
  induction es with
  | nil =>
    intro _
    have h0 : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    simpa [incidentEdgeIdxs, incidentEdgeIdxsAux] using h0 (List.range n)
  | cons e rest ih =>
    intro hwf
    have he := hwf e (List.mem_cons_self ..)
    have hrest := ih (fun e' he' => hwf e' (List.mem_cons_of_mem _ he'))
    have hstep : ∀ v, (incidentEdgeIdxs (e :: rest) v).length =
        (if edgeIncident e v then 1 else 0) + (incidentEdgeIdxs rest v).length := by
      intro v
      simp only [incidentEdgeIdxs, incidentEdgeIdxsAux]
      cases edgeIncident e v
      · simp [incidentEdgeIdxsAux_length_indep rest 1 0 v]
      · simp [incidentEdgeIdxsAux_length_indep rest 1 0 v]; omega
    have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
        (l.map (fun v => f v + g v)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => rfl | cons a t iht => simp [iht]; omega
    have hsum_ind : ∀ m, (∀ v < m, True) →
        ((List.range m).map (fun v => if edgeIncident e v then 1 else 0)).sum =
        (if e.1 < m then 1 else 0) + (if e.2 < m then 1 else 0) := by
      intro m _
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, ihk (fun _ _ => trivial)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases h1 : e.1 = k
        · have h2 : e.2 ≠ k := fun h => he.2.2 (h1.trans h.symm)
          have hinc : edgeIncident e k = true := by simp [edgeIncident, h1]
          have hlt1 : ¬ (e.1 < k) := by omega
          have hlt1' : e.1 < k + 1 := by omega
          have hiff2 : (e.2 < k + 1) ↔ (e.2 < k) := by omega
          simp [hinc, hlt1, hlt1', hiff2]; omega
        · by_cases h2 : e.2 = k
          · have hinc : edgeIncident e k = true := by simp [edgeIncident, h2]
            have hlt2 : ¬ (e.2 < k) := by omega
            have hlt2' : e.2 < k + 1 := by omega
            have hiff1 : (e.1 < k + 1) ↔ (e.1 < k) := by omega
            simp [hinc, hlt2, hlt2', hiff1]
          · have hinc : edgeIncident e k = false := by
              simp [edgeIncident, beq_false_of_ne h1, beq_false_of_ne h2]
            have hiff1 : (e.1 < k + 1) ↔ (e.1 < k) := by omega
            have hiff2 : (e.2 < k + 1) ↔ (e.2 < k) := by omega
            simp [hinc, hiff1, hiff2]
    calc ((List.range n).map (fun v => (incidentEdgeIdxs (e :: rest) v).length)).sum
      _ = ((List.range n).map (fun v => (if edgeIncident e v then 1 else 0) +
              (incidentEdgeIdxs rest v).length)).sum := by
            congr 1; apply List.map_congr_left; intro v _; exact hstep v
      _ = ((List.range n).map (fun v => if edgeIncident e v then 1 else 0)).sum +
          ((List.range n).map (fun v => (incidentEdgeIdxs rest v).length)).sum :=
            hsum_add (List.range n) _ _
      _ = ((if e.1 < n then 1 else 0) + (if e.2 < n then 1 else 0)) + 2 * rest.length := by
            rw [hsum_ind n (fun _ _ => trivial), hrest]
      _ = 2 * (e :: rest).length := by
            simp [he.1, he.2.1]; omega

/-- **Handshaking Lemma:** `∑_{v < G.n} deg(v) = 2 * |E|`. -/
theorem sum_deg_eq_two_edges (G : FinGraph) :
    ((List.range G.n).map G.deg).sum = 2 * G.edges.length :=
  sum_range_deg_aux G.n G.edges G.wf_lt

/-- In a simple graph, two distinct edges cannot have the exact same pair of endpoints. -/
theorem edges_diff_endpoints {G : FinGraph} {j1 j2 : Nat}
    (h1 : j1 < G.edges.length) (h2 : j2 < G.edges.length) (hne : j1 ≠ j2)
    {u v : Nat}
    (hu1 : edgeIncident G.edges[j1] u = true) (hv1 : edgeIncident G.edges[j1] v = true)
    (hu2 : edgeIncident G.edges[j2] u = true) (hv2 : edgeIncident G.edges[j2] v = true)
    (huv : u ≠ v) : False := by
  have he1_ne := (G.wf_lt G.edges[j1] (List.getElem_mem h1)).2.2
  have he2_ne := (G.wf_lt G.edges[j2] (List.getElem_mem h2)).2.2
  rw [edgeIncident_iff] at hu1 hv1 hu2 hv2
  have hp1 : G.edges[j1] = (u, v) ∨ G.edges[j1] = (v, u) := by
    rcases hu1 with h11 | h12 <;> rcases hv1 with h21 | h22
    · exact (huv (h11.symm.trans h21)).elim
    · exact Or.inl (Prod.ext h11 h22)
    · exact Or.inr (Prod.ext h21 h12)
    · exact (huv (h12.symm.trans h22)).elim
  have hp2 : G.edges[j2] = (u, v) ∨ G.edges[j2] = (v, u) := by
    rcases hu2 with h11 | h12 <;> rcases hv2 with h21 | h22
    · exact (huv (h11.symm.trans h21)).elim
    · exact Or.inl (Prod.ext h11 h22)
    · exact Or.inr (Prod.ext h21 h12)
    · exact (huv (h12.symm.trans h22)).elim
  have hneq_e : G.edges[j1] ≠ G.edges[j2] := by
    intro heq
    have hidx : ∀ (l : List (Nat × Nat)), l.Nodup →
        ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := by
      intro l
      induction l with
      | nil => intro _ a _ ha; simp at ha
      | cons x xs ih =>
        intro hnd a b ha hb heq'
        rw [List.nodup_cons] at hnd
        cases a with
        | zero =>
          cases b with
          | zero => rfl
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq'
            exact (hnd.1 (heq' ▸ List.getElem_mem (by simp at hb; omega))).elim
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq'
            exact (hnd.1 (heq'.symm ▸ List.getElem_mem (by simp at ha; omega))).elim
          | succ b' =>
            simp only [List.getElem_cons_succ] at heq'
            exact congrArg Nat.succ (ih hnd.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq')
    exact hne (hidx G.edges G.wf_nodup j1 j2 h1 h2 heq)
  rcases hp1 with h1e | h1e <;> rcases hp2 with h2e | h2e
  · exact hneq_e (h1e.trans h2e.symm)
  · have hmem1 : (u, v) ∈ G.edges := h1e ▸ List.getElem_mem h1
    have hmem2 : (v, u) ∈ G.edges := h2e ▸ List.getElem_mem h2
    exact G.wf_no_rev (u, v) hmem1 hmem2
  · have hmem1 : (v, u) ∈ G.edges := h1e ▸ List.getElem_mem h1
    have hmem2 : (u, v) ∈ G.edges := h2e ▸ List.getElem_mem h2
    exact G.wf_no_rev (v, u) hmem1 hmem2
  · exact hneq_e (h1e.trans h2e.symm)

/-- If `deg(v) ≥ 2` and `w ≠ v`, then `v` has an incident edge NOT incident to `w`. -/
theorem exists_incident_not_to {G : FinGraph} {v w : Nat} (hvw : w ≠ v) (hdeg : 2 ≤ G.deg v) :
    ∃ (j : Nat) (hj : j < G.edges.length),
      edgeIncident G.edges[j] v = true ∧ edgeIncident G.edges[j] w = false := by
  have hnd := incidentEdgeIdxs_nodup G.edges v
  cases hinc : incidentEdgeIdxs G.edges v with
  | nil => unfold FinGraph.deg at hdeg; rw [hinc] at hdeg; simp at hdeg
  | cons j1 rest =>
    cases rest with
    | nil => unfold FinGraph.deg at hdeg; rw [hinc] at hdeg; simp at hdeg
    | cons j2 tail =>
      rw [hinc, List.nodup_cons] at hnd
      have hjne : j1 ≠ j2 := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
      have hj1_mem : j1 ∈ incidentEdgeIdxs G.edges v := by rw [hinc]; exact List.mem_cons_self ..
      have hj2_mem : j2 ∈ incidentEdgeIdxs G.edges v := by rw [hinc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      rcases (mem_incidentEdgeIdxs_iff G.edges v j1).mp hj1_mem with ⟨h1, hinc1⟩
      rcases (mem_incidentEdgeIdxs_iff G.edges v j2).mp hj2_mem with ⟨h2, hinc2⟩
      cases hw1 : edgeIncident G.edges[j1] w
      · exact ⟨j1, h1, hinc1, hw1⟩
      · cases hw2 : edgeIncident G.edges[j2] w
        · exact ⟨j2, h2, hinc2, hw2⟩
        · exact (edges_diff_endpoints h1 h2 hjne hinc1 hw1 hinc2 hw2 (Ne.symm hvw)).elim

/-- Protected-graph CNF (`f_{G^+}`): switches `0..n-1`, edges `n..n+|E|-1`. -/
def protectedClause (G : FinGraph) (v : Nat) : Clause :=
  v :: (incidentEdgeIdxs G.edges v).map (fun j => G.n + j)

def protectedCNF (G : FinGraph) : CNF :=
  (List.range G.n).map (protectedClause G)

/-- Bare `COVER(G)` CNF: edges `0..|E|-1`. -/
def coverCNF (G : FinGraph) : CNF :=
  normalizeCNF ((List.range G.n).map (fun v => incidentEdgeIdxs G.edges v))

def protectedFn (G : FinGraph) : BoolFn Nat := evalCNF (protectedCNF G)
def coverFn (G : FinGraph) : BoolFn Nat := evalCNF (coverCNF G)

theorem evalClause_protectedClause (G : FinGraph) (v : Nat) (env : Nat → Bool) :
    evalClause (protectedClause G v) env = true ↔
      env v = true ∨ ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident G.edges[j] v = true ∧ env (G.n + j) = true := by
  simp only [protectedClause, evalClause, List.any_cons, Bool.or_eq_true, List.any_map,
             List.any_eq_true, Function.comp_def]
  constructor
  · rintro (hv | ⟨j, hj_mem, hj_env⟩)
    · exact Or.inl hv
    · rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp hj_mem with ⟨hj, hinc⟩
      exact Or.inr ⟨j, hj, hinc, hj_env⟩
  · rintro (hv | ⟨j, hj, hinc, hj_env⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, hinc⟩, hj_env⟩

theorem protectedFn_iff (G : FinGraph) (env : Nat → Bool) :
    protectedFn G env = true ↔
      ∀ v < G.n, env v = true ∨ ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident G.edges[j] v = true ∧ env (G.n + j) = true := by
  simp only [protectedFn, protectedCNF, evalCNF_iff, List.mem_map, List.mem_range]
  constructor
  · intro h v hv
    exact (evalClause_protectedClause G v env).mp (h (protectedClause G v) ⟨v, hv, rfl⟩)
  · intro h c hc
    rcases hc with ⟨v, hv, rfl⟩
    exact (evalClause_protectedClause G v env).mpr (h v hv)

theorem coverFn_iff (G : FinGraph) (env : Nat → Bool) :
    coverFn G env = true ↔
      ∀ v < G.n, ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident G.edges[j] v = true ∧ env j = true := by
  simp only [coverFn, coverCNF, evalCNF_normalizeCNF, evalCNF_iff, List.mem_map, List.mem_range]
  constructor
  · intro h v hv
    have hcl := h (incidentEdgeIdxs G.edges v) ⟨v, hv, rfl⟩
    rcases (evalClause_iff _ env).mp hcl with ⟨j, hj_mem, hj_env⟩
    rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp hj_mem with ⟨hj, hinc⟩
    exact ⟨j, hj, hinc, hj_env⟩
  · intro h c hc
    rcases hc with ⟨v, hv, rfl⟩
    rcases h v hv with ⟨j, hj, hinc, hj_env⟩
    exact (evalClause_iff _ env).mpr ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, hinc⟩, hj_env⟩

theorem protectedFn_nonConst {G : FinGraph} (hn : 1 ≤ G.n) : NonConst (protectedFn G) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have hf : protectedFn G (fun _ => false) = false := by
    cases h : protectedFn G (fun _ => false)
    · rfl
    · exfalso
      rcases (protectedFn_iff G _).mp h 0 (by omega) with h0 | ⟨_, _, _, h0⟩ <;> simp at h0
  have ht : protectedFn G (fun _ => true) = true :=
    (protectedFn_iff G _).mpr (fun _ _ => Or.inl rfl)
  rw [hf, ht]; simp

theorem protectedFn_not_dependsOn_ge (G : FinGraph) {x : Nat} (hx : G.n + G.edges.length ≤ x) :
    ¬ DependsOn (protectedFn G) x := by
  rintro ⟨env, hne⟩
  apply hne
  apply Bool.eq_iff_iff.mpr
  rw [protectedFn_iff, protectedFn_iff]
  have hsw : ∀ v < G.n, update env x false v = update env x true v := by
    intro v hv; simp [update, show v ≠ x by omega]
  have hed : ∀ (j : Nat), j < G.edges.length → update env x false (G.n + j) = update env x true (G.n + j) := by
    intro j hj; simp [update, show G.n + j ≠ x by omega]
  constructor <;> intro h v hv
  · rcases h v hv with h1 | ⟨j, hj, hinc, h2⟩
    · exact Or.inl (hsw v hv ▸ h1)
    · exact Or.inr ⟨j, hj, hinc, hed j hj ▸ h2⟩
  · rcases h v hv with h1 | ⟨j, hj, hinc, h2⟩
    · exact Or.inl ((hsw v hv).symm ▸ h1)
    · exact Or.inr ⟨j, hj, hinc, (hed j hj).symm ▸ h2⟩

theorem protectedFn_dependsOn_switch {G : FinGraph} {v : Nat} (hv : v < G.n) :
    DependsOn (protectedFn G) v := by
  refine ⟨fun y => decide (y < G.n ∧ y ≠ v), ?_⟩
  have hf : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ v)) v false) = false := by
    cases h : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ v)) v false)
    · rfl
    · exfalso
      rcases (protectedFn_iff G _).mp h v hv with h1 | ⟨j, hj, _, h2⟩
      · simp [update] at h1
      · simp [update, show G.n + j ≠ v by omega, show ¬ (G.n + j < G.n) by omega] at h2
  have ht : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ v)) v true) = true := by
    apply (protectedFn_iff G _).mpr
    intro w hw
    left
    by_cases hwv : w = v
    · subst hwv; simp [update]
    · simp [update, hwv, hw]
  rw [hf, ht]; simp

theorem protectedFn_dependsOn_edge {G : FinGraph} {j : Nat} (hj : j < G.edges.length) :
    DependsOn (protectedFn G) (G.n + j) := by
  let u := G.edges[j].1
  have hu : u < G.n := (G.wf_lt G.edges[j] (List.getElem_mem hj)).1
  refine ⟨fun y => decide (y < G.n ∧ y ≠ u), ?_⟩
  have hf : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ u)) (G.n + j) false) = false := by
    cases h : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ u)) (G.n + j) false)
    · rfl
    · exfalso
      rcases (protectedFn_iff G _).mp h u hu with h1 | ⟨k, hk, _, h2⟩
      · simp [update, show u ≠ G.n + j by omega] at h1
      · by_cases hkj : k = j
        · subst hkj; simp [update] at h2
        · simp [update, show ¬ (G.n + k < G.n) by omega] at h2
  have ht : protectedFn G (update (fun y => decide (y < G.n ∧ y ≠ u)) (G.n + j) true) = true := by
    apply (protectedFn_iff G _).mpr
    intro w hw
    by_cases hwu : w = u
    · subst hwu
      right
      exact ⟨j, hj, by simp [edgeIncident, u], by simp [update]⟩
    · left; simp [update, show w ≠ G.n + j by omega, hw, hwu]
  rw [hf, ht]; simp

/-! ## Section 3: Matchings, `ν(G)`, `Φ(G)`, and Universal Matching-Factorization `MonUB` -/

def FinGraph.IsMatching (G : FinGraph) (M : List Nat) : Prop :=
  M.Nodup ∧
  (∀ j ∈ M, j < G.edges.length) ∧
  ∀ j1 ∈ M, ∀ j2 ∈ M, j1 ≠ j2 →
    ∀ (h1 : j1 < G.edges.length) (h2 : j2 < G.edges.length),
      G.edges[j1].1 ≠ G.edges[j2].1 ∧ G.edges[j1].1 ≠ G.edges[j2].2 ∧
      G.edges[j1].2 ≠ G.edges[j2].1 ∧ G.edges[j1].2 ≠ G.edges[j2].2

def matchingVerts (G : FinGraph) (M : List Nat) : List Nat :=
  M.flatMap (fun j => if h : j < G.edges.length then [G.edges[j].1, G.edges[j].2] else [])

theorem matchingVerts_length {G : FinGraph} {M : List Nat} (hM : G.IsMatching M) :
    (matchingVerts G M).length = 2 * M.length := by
  have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) →
      (matchingVerts G L).length = 2 * L.length := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j rest ih =>
      intro hlt
      have hj : j < G.edges.length := hlt j (List.mem_cons_self ..)
      have hih := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
      rw [matchingVerts, List.flatMap_cons]
      simp only [hj, dite_true, List.length_append, List.length_cons, List.length_nil]
      change 0 + 1 + 1 + (matchingVerts G rest).length = 2 * (rest.length + 1)
      omega
  exact haux M hM.2.1

theorem matchingVerts_nodup {G : FinGraph} {M : List Nat} (hM : G.IsMatching M) :
    (matchingVerts G M).Nodup := by
  rcases hM with ⟨hnd, hlt, hdisj⟩
  induction M with
  | nil => simp [matchingVerts]
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    have hj : j < G.edges.length := hlt j (List.mem_cons_self ..)
    have he_ne := (G.wf_lt G.edges[j] (List.getElem_mem hj)).2.2
    have hih := ih hnd.2 (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
      (fun j1 h1 j2 h2 => hdisj j1 (List.mem_cons_of_mem _ h1) j2 (List.mem_cons_of_mem _ h2))
    simp only [matchingVerts, List.flatMap_cons, hj, dite_true] at hih ⊢
    rw [List.nodup_append]
    refine ⟨by simp [he_ne], hih, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨k, hk_rest, ha_k⟩
    have hkj : j ≠ k := fun e => hnd.1 (e ▸ hk_rest)
    have hk : k < G.edges.length := hlt k (List.mem_cons_of_mem _ hk_rest)
    simp only [hk, dite_true, List.mem_cons, List.not_mem_nil, or_false] at ha_k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hd := hdisj j (List.mem_cons_self ..) k (List.mem_cons_of_mem _ hk_rest) hkj hj hk
    rcases ha with rfl | rfl <;> rcases ha_k with h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2.1 h
    · exact hd.2.2.2 h

theorem matching_two_mul_le_n {G : FinGraph} {M : List Nat} (hM : G.IsMatching M) :
    2 * M.length ≤ G.n := by
  have hsub : ∀ v ∈ matchingVerts G M, v ∈ List.range G.n := by
    intro v hv
    rw [matchingVerts, List.mem_flatMap] at hv
    rcases hv with ⟨j, hj_mem, hv_j⟩
    have hj : j < G.edges.length := hM.2.1 j hj_mem
    simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hv_j
    have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
    rw [List.mem_range]
    rcases hv_j with rfl | rfl
    · exact hlt.1
    · exact hlt.2.1
  have hle := nodup_length_le_of_subset (matchingVerts_nodup hM) hsub
  rw [matchingVerts_length hM, List.length_range] at hle
  exact hle

theorem exists_max_matching_size (G : FinGraph) :
    ∃ k, (∃ M, G.IsMatching M ∧ M.length = k) ∧ ∀ M, G.IsMatching M → M.length ≤ k := by
  -- Find the minimum `d` such that `∀ M, G.IsMatching M → M.length ≤ G.n - d`? Wait: simpler,
  -- use `exists_min_nat` on `P d := ∀ M, G.IsMatching M → M.length ≤ d`!
  have hex : ∃ d, ∀ M, G.IsMatching M → M.length ≤ d :=
    ⟨G.n, fun M hM => by have := matching_two_mul_le_n hM; omega⟩
  rcases exists_min_nat hex with ⟨k, hk_ub, hk_min⟩
  refine ⟨k, ?_, hk_ub⟩
  cases k with
  | zero =>
    exact ⟨[], ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl⟩
  | succ k' =>
    apply Classical.byContradiction
    intro hno
    have hle' : ∀ M, G.IsMatching M → M.length ≤ k' := by
      intro M hM
      have hle := hk_ub M hM
      by_cases heq : M.length = k' + 1
      · exact (hno ⟨M, hM, heq⟩).elim
      · omega
    have := hk_min k' hle'
    omega

/-- Maximum matching number `ν(G)`. -/
noncomputable def FinGraph.nu (G : FinGraph) : Nat :=
  Classical.choose (exists_max_matching_size G)

theorem exists_max_matching (G : FinGraph) :
    ∃ M, G.IsMatching M ∧ M.length = G.nu :=
  (Classical.choose_spec (exists_max_matching_size G)).1

theorem matching_le_nu {G : FinGraph} {M : List Nat} (hM : G.IsMatching M) :
    M.length ≤ G.nu :=
  (Classical.choose_spec (exists_max_matching_size G)).2 M hM

theorem two_mul_nu_le_n (G : FinGraph) : 2 * G.nu ≤ G.n := by
  rcases exists_max_matching G with ⟨M, hM, hlen⟩
  rw [← hlen]; exact matching_two_mul_le_n hM

theorem nu_eq_of_matching_and_ub {G : FinGraph} {M : List Nat}
    (hM : G.IsMatching M) (hub : ∀ M', G.IsMatching M' → M'.length ≤ M.length) :
    G.nu = M.length := by
  have h1 := matching_le_nu hM
  rcases exists_max_matching G with ⟨M', hM', hlen'⟩
  have h2 := hub M' hM'
  omega

/-- Instant `ν(G) = M.length` whenever `M` is a perfect or near-perfect matching (`n ≤ 2|M| + 1`). -/
theorem nu_eq_of_half {G : FinGraph} {M : List Nat}
    (hM : G.IsMatching M) (hhalf : G.n ≤ 2 * M.length + 1) :
    G.nu = M.length := by
  have h1 := matching_le_nu hM
  have h2 := two_mul_nu_le_n G
  omega

/-- The matching-factorization potential `Φ(G) := 2|E| + |V| - 1 - ν(G)`. -/
noncomputable def FinGraph.phi (G : FinGraph) : Nat :=
  2 * G.edges.length + G.n - 1 - G.nu

theorem erase_length_of_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length + 1 = l.length := by
  intro l a
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      have ha : a ∈ xs := by
        rw [List.mem_cons] at h; rcases h with rfl | h; exact (hxa rfl).elim; exact h
      have hih := ih ha
      simp [List.erase, hbeq]; omega

theorem mem_erase_iff_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a x : α), l.Nodup → (x ∈ l.erase a ↔ x ∈ l ∧ x ≠ a) := by
  intro l a x
  induction l with
  | nil => intro _; simp
  | cons y ys ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    by_cases hya : y = a
    · subst hya
      simp only [List.erase, beq_self_eq_true, List.mem_cons]
      constructor
      · intro hx; exact ⟨Or.inr hx, fun e => hnd.1 (e ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩; exact (hne rfl).elim; exact hx
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [List.erase, hbeq, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, hya⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

/-- Helper: distributive matching factor for edge `j = (u, v)` in `protectedFn G` costs `deg(u) + deg(v)` monotone gates! -/
theorem monUB_matched_pair (G : FinGraph) {j : Nat} (hj : j < G.edges.length) :
    let u := G.edges[j].1
    let v := G.edges[j].2
    MonUB (fun env => evalClause (protectedClause G u) env && evalClause (protectedClause G v) env)
          (G.deg u + G.deg v) := by
  intro u v
  have hj_u : j ∈ incidentEdgeIdxs G.edges u :=
    (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by simp [edgeIncident, u]⟩
  have hj_v : j ∈ incidentEdgeIdxs G.edges v :=
    (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, by simp [edgeIncident, v]⟩
  let lu := u :: ((incidentEdgeIdxs G.edges u).erase j).map (fun k => G.n + k)
  let lv := v :: ((incidentEdgeIdxs G.edges v).erase j).map (fun k => G.n + k)
  have hlu_len : lu.length = G.deg u := by
    simp only [lu, List.length_cons, List.length_map, FinGraph.deg]
    exact erase_length_of_mem _ j hj_u
  have hlv_len : lv.length = G.deg v := by
    simp only [lv, List.length_cons, List.length_map, FinGraph.deg]
    exact erase_length_of_mem _ j hj_v
  have hdeg_u_pos : 1 ≤ G.deg u := by
    have : 1 ≤ lu.length := by simp [lu]
    omega
  have hdeg_v_pos : 1 ≤ G.deg v := by
    have : 1 ≤ lv.length := by simp [lv]
    omega
  have hmu := monUB_orList lu (by simp [lu])
  have hmv := monUB_orList lv (by simp [lv])
  have hand := monUB_and hmu hmv
  have hor := monUB_or (monUB_var (G.n + j)) hand
  apply monUB_mono
  · apply monUB_eq hor
    intro env
    have hcl_eq : ∀ (w : Nat) (hjw : j ∈ incidentEdgeIdxs G.edges w),
        (env (G.n + j) || (w :: ((incidentEdgeIdxs G.edges w).erase j).map (fun k => G.n + k)).any env) =
        evalClause (protectedClause G w) env := by
      intro w hjw
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def]
      constructor
      · rintro (hej | hw | ⟨k, hk_er, hk_env⟩)
        · exact Or.inr ⟨j, hjw, hej⟩
        · exact Or.inl hw
        · exact Or.inr ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mp hk_er).1, hk_env⟩
      · rintro (hw | ⟨k, hk, hk_env⟩)
        · exact Or.inr (Or.inl hw)
        · by_cases hkj : k = j
          · subst hkj; exact Or.inl hk_env
          · exact Or.inr (Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mpr ⟨hk, hkj⟩, hk_env⟩)
    have hu_eq := hcl_eq u hj_u
    have hv_eq := hcl_eq v hj_v
    show (env (G.n + j) || (lu.any env && lv.any env)) =
         (evalClause (protectedClause G u) env && evalClause (protectedClause G v) env)
    rw [← hu_eq, ← hv_eq]
    cases env (G.n + j) <;> cases lu.any env <;> cases lv.any env <;> rfl
  · rw [hlu_len, hlv_len]; omega

theorem monUB_unmatched_vertex (G : FinGraph) (v : Nat) :
    MonUB (fun env => evalClause (protectedClause G v) env) (G.deg v) := by
  have h := monUB_orList (protectedClause G v) (by simp [protectedClause])
  apply monUB_mono h
  simp [protectedClause, FinGraph.deg]

/-- **Universal Matching-Factorization Monotone Upper Bound:**
    For EVERY `G` with `|V| ≥ 1` and EVERY matching `M` of `G`,
    `B_mon(f_{G^+}) ≤ 2|E| + |V| - 1 - |M|`. -/
theorem protectedFn_monUB_of_matching {G : FinGraph} (hn : 1 ≤ G.n)
    {M : List Nat} (hM : G.IsMatching M) :
    MonUB (protectedFn G) (2 * G.edges.length + G.n - 1 - M.length) := by
  let mv := matchingVerts G M
  let unmatched := (List.range G.n).filter (fun v => !mv.contains v)
  let pairFactors : List (BoolFn Nat × Nat) :=
    M.map (fun j =>
      if h : j < G.edges.length then
        (fun env => evalClause (protectedClause G G.edges[j].1) env &&
                    evalClause (protectedClause G G.edges[j].2) env,
         G.deg G.edges[j].1 + G.deg G.edges[j].2)
      else (fun _ => true, 0))
  let singleFactors : List (BoolFn Nat × Nat) :=
    unmatched.map (fun v => (fun env => evalClause (protectedClause G v) env, G.deg v))
  let allFactors := pairFactors ++ singleFactors
  have hmv_sub : ∀ v ∈ mv, v < G.n := by
    intro v hv
    simp only [mv, matchingVerts, List.mem_flatMap] at hv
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
    · rintro (h | ⟨h, _⟩)
      · exact hmv_sub v h
      · exact h
    · intro hv
      by_cases hvm : v ∈ mv
      · exact Or.inl hvm
      · right
        refine ⟨hv, ?_⟩
        cases hc : mv.contains v
        · rfl
        · exact (hvm (List.contains_iff_mem.mp hc)).elim
  have hpart_nd : (mv ++ unmatched).Nodup := by
    rw [List.nodup_append]
    refine ⟨hmv_nd, hunm_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have hnb := (List.mem_filter.mp hb).2
    simp only [Bool.not_eq_true'] at hnb
    have hc := List.contains_iff_mem.mpr ha
    rw [hc] at hnb; cases hnb
  have hlen_part : mv.length + unmatched.length = G.n := by
    have := nodup_length_eq hpart_nd List.nodup_range hpart_mem
    simpa [List.length_append, List.length_range] using this
  have hmv_len : mv.length = 2 * M.length := matchingVerts_length hM
  have hall_len : allFactors.length = G.n - M.length := by
    simp only [allFactors, List.length_append, pairFactors, singleFactors, List.length_map]
    omega
  have hall_ne : allFactors ≠ [] := by
    intro hemp
    have h0 : allFactors.length = 0 := by rw [hemp]; rfl
    have hle := matching_two_mul_le_n hM
    omega
  have hsum_deg_perm : ∀ (l1 l2 : List Nat) (f : Nat → Nat),
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map f).sum = (l2.map f).sum := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 f _ _ hiff
      cases l2 with
      | nil => rfl
      | cons b _ => exact ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil).elim
    | cons a r ih =>
      intro l2 f hnd1 hnd2 hiff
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
      rw [List.map_cons, List.sum_cons, ih (l2.erase a) f hnd1.2 hnd_er hiff', ← hsum_er l2 ha2]
  have hpair_sum : (pairFactors.map Prod.snd).sum = (mv.map G.deg).sum := by
    have haux : ∀ (L : List Nat), (∀ j ∈ L, j < G.edges.length) →
        ((L.map (fun j =>
          if h : j < G.edges.length then
            (fun env => evalClause (protectedClause G G.edges[j].1) env &&
                        evalClause (protectedClause G G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2)
          else (fun _ => true, 0))).map Prod.snd).sum =
        ((matchingVerts G L).map G.deg).sum := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons j rest ihr =>
        intro hlt
        have hj := hlt j (List.mem_cons_self ..)
        have hih := ihr (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        simp only [matchingVerts, List.flatMap_cons, List.map_cons, List.sum_cons, hj, dite_true,
                   List.map_append, List.sum_append, List.map_nil, List.sum_nil, Nat.add_zero] at hih ⊢
        omega
    exact haux M hM.2.1
  have hsingle_sum : (singleFactors.map Prod.snd).sum = (unmatched.map G.deg).sum := by
    simp [singleFactors, Function.comp_def]
  have hall_sum : (allFactors.map Prod.snd).sum = 2 * G.edges.length := by
    rw [List.map_append, List.sum_append, hpair_sum, hsingle_sum, ← List.sum_append, ← List.map_append]
    rw [hsum_deg_perm (mv ++ unmatched) (List.range G.n) G.deg hpart_nd List.nodup_range hpart_mem]
    exact sum_deg_eq_two_edges G
  have hmon_each : ∀ p ∈ allFactors, MonUB p.1 p.2 := by
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
      have hj := hM.2.1 j hj_mem
      simp only [hj, dite_true]
      exact monUB_matched_pair G hj
    · rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
      exact monUB_unmatched_vertex G v
  have hcomb := monUB_andPairs allFactors hall_ne hmon_each
  apply monUB_mono
  · apply monUB_eq hcomb
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, protectedFn_iff]
    constructor
    · intro hall v hv
      have hvin : v ∈ mv ++ unmatched := (hpart_mem v).mpr (List.mem_range.mpr hv)
      rw [List.mem_append] at hvin
      rcases hvin with hvm | hvu
      · simp only [mv, matchingVerts, List.mem_flatMap] at hvm
        rcases hvm with ⟨j, hj_mem, hvj⟩
        have hj := hM.2.1 j hj_mem
        have hp_in : (if h : j < G.edges.length then
            (fun env => evalClause (protectedClause G G.edges[j].1) env &&
                        evalClause (protectedClause G G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2)
          else (fun _ => true, 0)) ∈ allFactors :=
          List.mem_append_left _ (List.mem_map_of_mem hj_mem)
        have hev := hall _ hp_in
        simp only [hj, dite_true, Bool.and_eq_true] at hev hvj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
        rcases hvj with rfl | rfl
        · exact (evalClause_protectedClause G _ env).mp hev.1
        · exact (evalClause_protectedClause G _ env).mp hev.2
      · have hp_in : (fun env => evalClause (protectedClause G v) env, G.deg v) ∈ allFactors :=
          List.mem_append_right _ (List.mem_map_of_mem hvu)
        exact (evalClause_protectedClause G v env).mp (hall _ hp_in)
    · intro hprot p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
        have hj := hM.2.1 j hj_mem
        simp only [hj, dite_true, Bool.and_eq_true]
        have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
        exact ⟨(evalClause_protectedClause G _ env).mpr (hprot _ hlt.1),
               (evalClause_protectedClause G _ env).mpr (hprot _ hlt.2.1)⟩
      · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
        have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
        exact (evalClause_protectedClause G v env).mpr (hprot v hv)
  · rw [hall_sum, hall_len]
    have hle := matching_two_mul_le_n hM
    omega

/-- **Universal Protected-Graph Monotone Upper Bound:** `B_mon(f_{G^+}) ≤ Φ(G)`. -/
theorem protectedFn_monUB {G : FinGraph} (hn : 1 ≤ G.n) :
    MonUB (protectedFn G) G.phi := by
  rcases exists_max_matching G with ⟨M, hM, hlen⟩
  unfold FinGraph.phi
  rw [← hlen]
  exact protectedFn_monUB_of_matching hn hM

/-- **Universal Bare `COVER(G)` Monotone Upper Bound** (for `δ(G) ≥ 2`): `B_mon(COVER(G)) ≤ 2|E| - 1 - |M|`. -/
theorem coverFn_monUB_of_matching {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    {M : List Nat} (hM : G.IsMatching M) :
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
    have hnb := (List.mem_filter.mp hb).2; simp only [Bool.not_eq_true'] at hnb
    have hc := List.contains_iff_mem.mpr ha; rw [hc] at hnb; cases hnb
  have hlen_part : mv.length + unmatched.length = G.n := by
    have := nodup_length_eq hpart_nd List.nodup_range hpart_mem
    simpa [List.length_append, List.length_range] using this
  have hmv_len : mv.length = 2 * M.length := matchingVerts_length hM
  have hall_len : allFactors.length = G.n - M.length := by
    simp only [allFactors, List.length_append, pairFactors, singleFactors, List.length_map]; omega
  have hall_ne : allFactors ≠ [] := by
    intro hemp; have h0 : allFactors.length = 0 := by rw [hemp]; rfl
    have hle := matching_two_mul_le_n hM; omega
  have hsum_deg_perm : ∀ (l1 l2 : List Nat) (f : Nat → Nat),
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map f).sum = (l2.map f).sum := by
    intro l1; induction l1 with
    | nil => intro l2 f _ _ hiff; cases l2 with | nil => rfl | cons b _ => exact ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil).elim
    | cons a r ih =>
      intro l2 f hnd1 hnd2 hiff; rw [List.nodup_cons] at hnd1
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
        intro x; rw [mem_erase_iff_of_nodup l2 a x hnd2, ← hiff x, List.mem_cons]
        constructor
        · intro hx; exact ⟨Or.inr hx, fun e => hnd1.1 (e ▸ hx)⟩
        · rintro ⟨rfl | hx, hne⟩; exact (hne rfl).elim; exact hx
      have hsum_er : ∀ (xs : List Nat), a ∈ xs → (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
        intro xs; induction xs with
        | nil => intro h; simp at h
        | cons y ys ihy =>
          intro h; by_cases hya : y = a
          · subst hya; simp
          · have ha_ys : a ∈ ys := by rw [List.mem_cons] at h; rcases h with rfl | h; exact (hya rfl).elim; exact h
            simp only [List.erase, beq_false_of_ne hya, List.map_cons, List.sum_cons, ihy ha_ys]; omega
      rw [List.map_cons, List.sum_cons, ih (l2.erase a) f hnd1.2 hnd_er hiff', ← hsum_er l2 ha2]
  have hsum_minus1 : ∀ (l : List Nat), (∀ v ∈ l, 1 ≤ G.deg v) →
      (l.map (fun v => G.deg v - 1)).sum + l.length = (l.map G.deg).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons v vs ihv =>
      intro hpos
      have h1 := hpos v (List.mem_cons_self ..)
      have h2 := ihv (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢; omega
  have hpair_sum : (pairFactors.map Prod.snd).sum + mv.length = (mv.map G.deg).sum := by
    have haux : ∀ (L : List Nat), (∀ j ∈ L, j < G.edges.length) →
        ((L.map (fun j =>
          if h : j < G.edges.length then
            (fun env => evalClause (incidentEdgeIdxs G.edges G.edges[j].1) env &&
                        evalClause (incidentEdgeIdxs G.edges G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2)
          else (fun _ => true, 0))).map Prod.snd).sum + (matchingVerts G L).length =
        ((matchingVerts G L).map G.deg).sum := by
      intro L; induction L with
      | nil => intro _; simp [matchingVerts]
      | cons j rest ihr =>
        intro hlt
        have hj := hlt j (List.mem_cons_self ..)
        have hlt_e := G.wf_lt G.edges[j] (List.getElem_mem hj)
        have hd1 := hdeg G.edges[j].1 hlt_e.1
        have hd2 := hdeg G.edges[j].2 hlt_e.2.1
        have hih := ihr (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        simp only [matchingVerts, List.flatMap_cons, List.map_cons, List.sum_cons, hj, dite_true,
                   List.length_append, List.length_cons, List.length_nil,
                   List.map_append, List.sum_append, List.map_nil, List.sum_nil, Nat.add_zero] at hih ⊢
        omega
    exact haux M hM.2.1
  have hsingle_sum : (singleFactors.map Prod.snd).sum + unmatched.length = (unmatched.map G.deg).sum := by
    have : (singleFactors.map Prod.snd) = unmatched.map (fun v => G.deg v - 1) := by
      simp [singleFactors, Function.comp_def]
    rw [this]
    exact hsum_minus1 unmatched (fun v hv => by
      have := hdeg v (List.mem_range.mp (List.mem_filter.mp hv).1); omega)
  have hall_sum : (allFactors.map Prod.snd).sum + G.n = 2 * G.edges.length := by
    rw [List.map_append, List.sum_append]
    have htot := hsum_deg_perm (mv ++ unmatched) (List.range G.n) G.deg hpart_nd List.nodup_range hpart_mem
    rw [List.map_append, List.sum_append, sum_deg_eq_two_edges G] at htot
    omega
  have hmon_each : ∀ p ∈ allFactors, MonUB p.1 p.2 := by
    intro p hp; rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
      have hj := hM.2.1 j hj_mem
      simp only [hj, dite_true]
      let u := G.edges[j].1
      let v := G.edges[j].2
      have hlt_e := G.wf_lt G.edges[j] (List.getElem_mem hj)
      have hdu := hdeg u hlt_e.1
      have hdv := hdeg v hlt_e.2.1
      have hju : j ∈ incidentEdgeIdxs G.edges u := (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by simp [edgeIncident, u]⟩
      have hjv : j ∈ incidentEdgeIdxs G.edges v := (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, by simp [edgeIncident, v]⟩
      let lu := (incidentEdgeIdxs G.edges u).erase j
      let lv := (incidentEdgeIdxs G.edges v).erase j
      have hlul : lu.length + 1 = G.deg u := erase_length_of_mem _ j hju
      have hlvl : lv.length + 1 = G.deg v := erase_length_of_mem _ j hjv
      have hne_u : lu ≠ [] := by intro e; rw [e] at hlul; simp at hlul; omega
      have hne_v : lv ≠ [] := by intro e; rw [e] at hlvl; simp at hlvl; omega
      have hcomb := monUB_or (monUB_var j) (monUB_and (monUB_orList lu hne_u) (monUB_orList lv hne_v))
      apply monUB_mono
      · apply monUB_eq hcomb
        intro env
        have hcl : ∀ (w : Nat) (hjw : j ∈ incidentEdgeIdxs G.edges w),
            (env j || ((incidentEdgeIdxs G.edges w).erase j).any env) =
            evalClause (incidentEdgeIdxs G.edges w) env := by
          intro w hjw
          apply Bool.eq_iff_iff.mpr
          simp only [evalClause, Bool.or_eq_true, List.any_eq_true]
          constructor
          · rintro (hej | ⟨k, hk_er, hk_env⟩)
            · exact ⟨j, hjw, hej⟩
            · exact ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mp hk_er).1, hk_env⟩
          · rintro ⟨k, hk, hk_env⟩
            by_cases hkj : k = j
            · subst hkj; exact Or.inl hk_env
            · exact Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges w)).mpr ⟨hk, hkj⟩, hk_env⟩
        rw [← hcl u hju, ← hcl v hjv]
        cases env j <;> cases lu.any env <;> cases lv.any env <;> rfl
      · change 0 + ((lu.length - 1) + (lv.length - 1) + 1) + 1 ≤ G.deg u + G.deg v - 2
        omega
    · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
      have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
      have hdv := hdeg v hv
      have hne : incidentEdgeIdxs G.edges v ≠ [] := by
        intro e; unfold FinGraph.deg at hdv; rw [e] at hdv; simp at hdv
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
        have hp_in := List.mem_append_left singleFactors (List.mem_map_of_mem (f := fun j =>
          if h : j < G.edges.length then
            (fun env => evalClause (incidentEdgeIdxs G.edges G.edges[j].1) env &&
                        evalClause (incidentEdgeIdxs G.edges G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2)
          else (fun _ => true, 0)) hj_mem)
        have hev := hall _ hp_in
        simp only [hj, dite_true, Bool.and_eq_true] at hev hvj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
        have hcl : evalClause (incidentEdgeIdxs G.edges v) env = true := by
          rcases hvj with rfl | rfl; exact hev.1; exact hev.2
        rcases (evalClause_iff _ env).mp hcl with ⟨k, hk_mem, hk_env⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges v k).mp hk_mem with ⟨hk, hinc⟩
        exact ⟨k, hk, hinc, hk_env⟩
      · have hp_in := List.mem_append_right pairFactors (List.mem_map_of_mem (f := fun v =>
          (fun env => evalClause (incidentEdgeIdxs G.edges v) env, G.deg v - 1)) hvu)
        rcases (evalClause_iff _ env).mp (hall _ hp_in) with ⟨k, hk_mem, hk_env⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges v k).mp hk_mem with ⟨hk, hinc⟩
        exact ⟨k, hk, hinc, hk_env⟩
    · intro hcov p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
        have hj := hM.2.1 j hj_mem
        simp only [hj, dite_true, Bool.and_eq_true]
        have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
        constructor
        · rcases hcov _ hlt.1 with ⟨k, hk, hinc, hk_env⟩
          exact (evalClause_iff _ env).mpr ⟨k, (mem_incidentEdgeIdxs_iff _ _ _).mpr ⟨hk, hinc⟩, hk_env⟩
        · rcases hcov _ hlt.2.1 with ⟨k, hk, hinc, hk_env⟩
          exact (evalClause_iff _ env).mpr ⟨k, (mem_incidentEdgeIdxs_iff _ _ _).mpr ⟨hk, hinc⟩, hk_env⟩
      · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
        have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
        rcases hcov v hv with ⟨k, hk, hinc, hk_env⟩
        exact (evalClause_iff _ env).mpr ⟨k, (mem_incidentEdgeIdxs_iff _ _ _).mpr ⟨hk, hinc⟩, hk_env⟩
  · have hle := matching_two_mul_le_n hM
    omega

/-! ## Section 4: Edge Deletion, Vertex Deletion, Switch-to-Cover Pinning, and Graph Isomorphism -/

def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: removeAt xs k

theorem removeAt_length {α : Type} :
    ∀ (l : List α) (k : Nat), k < l.length → (removeAt l k).length + 1 = l.length := by
  intro l; induction l with
  | nil => intro k hk; simp at hk
  | cons x xs ih =>
    intro k hk
    cases k with
    | zero => simp [removeAt]
    | succ k' =>
      simp only [removeAt, List.length_cons] at hk ⊢
      have := ih k' (by omega); omega

theorem mem_removeAt_imp {α : Type} :
    ∀ (l : List α) (k : Nat) (a : α), a ∈ removeAt l k → a ∈ l := by
  intro l; induction l with
  | nil => intro _ _ h; simp [removeAt] at h
  | cons x xs ih =>
    intro k a h
    cases k with
    | zero => exact List.mem_cons_of_mem _ h
    | succ k' =>
      rw [removeAt, List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih k' a h')

theorem removeAt_nodup {α : Type} :
    ∀ (l : List α) (k : Nat), l.Nodup → (removeAt l k).Nodup := by
  intro l; induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons x xs ih =>
    intro k hnd; rw [List.nodup_cons] at hnd
    cases k with
    | zero => exact hnd.2
    | succ k' =>
      simp only [removeAt, List.nodup_cons]
      exact ⟨fun h => hnd.1 (mem_removeAt_imp xs k' x h), ih k' hnd.2⟩

theorem removeAt_getElem_lt {α : Type} :
    ∀ (l : List α) (k i : Nat) (hi : i < (removeAt l k).length) (hli : i < l.length),
      i < k → (removeAt l k)[i]'hi = l[i]'hli := by
  intro l; induction l with
  | nil => intro _ _ hi; simp [removeAt] at hi
  | cons x xs ih =>
    intro k i hi hli hik
    cases k with
    | zero => omega
    | succ k' =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [removeAt, List.getElem_cons_succ]
        exact ih k' i' (by simp [removeAt] at hi; omega) (by simp at hli; omega) (by omega)

theorem removeAt_getElem_ge {α : Type} :
    ∀ (l : List α) (k i : Nat) (hi : i < (removeAt l k).length) (hli : i + 1 < l.length),
      k ≤ i → (removeAt l k)[i]'hi = l[i + 1]'hli := by
  intro l; induction l with
  | nil => intro _ _ hi; simp [removeAt] at hi
  | cons x xs ih =>
    intro k i hi hli hki
    cases k with
    | zero => rfl
    | succ k' =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [removeAt, List.getElem_cons_succ]
        exact ih k' i' (by simp [removeAt] at hi; omega) (by simp at hli; omega) (by omega)

def FinGraph.deleteEdge (G : FinGraph) (j : Nat) : FinGraph where
  n := G.n
  edges := removeAt G.edges j
  wf_lt := fun e he => G.wf_lt e (mem_removeAt_imp G.edges j e he)
  wf_nodup := removeAt_nodup G.edges j G.wf_nodup
  wf_no_rev := fun e he hrev =>
    G.wf_no_rev e (mem_removeAt_imp G.edges j e he) (mem_removeAt_imp G.edges j (e.2, e.1) hrev)

/-- Helper: general `fcLB_of_var_equiv` with map `φ : β → α` satisfying `∀ env, g (env ∘ φ) = f env`. -/
theorem fcLB_of_var_equiv {α β : Type} {f : BoolFn α} {g : BoolFn β} {k : Nat}
    (φ : β → α) (hlb : FcLB f k) (heq : ∀ env, g (fun b => env (φ b)) = f env) :
    FcLB g k :=
  fcLB_of_mapVars φ heq hlb

/-- Deleting edge `j` from `G` has the exact same `FcLB` as setting edge variable `G.n + j` to `false`. -/
theorem fcLB_restrict_edge_false_of_deleteEdge {G : FinGraph} {j k : Nat}
    (hj : j < G.edges.length)
    (hlb : FcLB (protectedFn (G.deleteEdge j)) k) :
    FcLB (restrictFn (protectedFn G) (G.n + j) false) k := by
  let φ : Nat → Nat := fun y =>
    if y < G.n + j then y else y - 1
  apply fcLB_of_var_equiv φ hlb
  intro env
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn]
  rw [protectedFn_iff, protectedFn_iff]
  have hlen : (G.deleteEdge j).edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
  constructor
  · intro h v hv
    have hvG : v < G.n := hv
    rcases h v hvG with hsw | ⟨i, hi, hinc, henv⟩
    · left
      simp only [update, show v ≠ G.n + j by omega, ite_false, φ, show v < G.n + j by omega, ite_true] at hsw
      exact hsw
    · by_cases hij : i = j
      · subst hij; simp [update] at henv
      · right
        by_cases hlt : i < j
        · have hi' : i < (G.deleteEdge j).edges.length := by omega
          have heq := removeAt_getElem_lt G.edges j i hi' hi hlt
          refine ⟨i, hi', heq.symm ▸ hinc, ?_⟩
          simp only [update, show G.n + i ≠ G.n + j by omega, ite_false,
                     φ, show G.n + i < G.n + j by omega, ite_true] at henv
          exact henv
        · have hi' : i - 1 < (G.deleteEdge j).edges.length := by omega
          have heq : (removeAt G.edges j)[i - 1]'hi' = G.edges[i]'hi := by
            have := removeAt_getElem_ge G.edges j (i - 1) hi' (by omega) (by omega)
            have hidx : i - 1 + 1 = i := by omega
            simpa [hidx] using this
          refine ⟨i - 1, hi', heq.symm ▸ hinc, ?_⟩
          have hnot : ¬ (G.n + i < G.n + j) := by omega
          have hsub : G.n + i - 1 = G.n + (i - 1) := by omega
          simp only [update, show G.n + i ≠ G.n + j by omega, ite_false,
                     φ, hnot, ite_false, hsub] at henv
          exact henv
  · intro h v hv
    have hv' : v < (G.deleteEdge j).n := hv
    rcases h v hv' with hsw | ⟨i, hi, hinc, henv⟩
    · left
      simp [update, show v ≠ G.n + j by omega, φ, show v < G.n + j by omega, hsw]
    · right
      have henv' : env (G.n + i) = true := henv
      by_cases hij : i < j
      · have hiG : i < G.edges.length := by omega
        have heq := removeAt_getElem_lt G.edges j i hi hiG hij
        refine ⟨i, hiG, heq ▸ hinc, ?_⟩
        simp [update, show i ≠ j by omega, φ, show G.n + i < G.n + j by omega, henv']
      · have hiG : i + 1 < G.edges.length := by omega
        have heq := removeAt_getElem_ge G.edges j i hi hiG (by omega)
        refine ⟨i + 1, hiG, heq ▸ hinc, ?_⟩
        have hnot : ¬ (G.n + (i + 1) < G.n + j) := by omega
        have hsub : G.n + (i + 1) - 1 = G.n + i := by omega
        simp [update, show i + 1 ≠ j by omega, φ, hnot, hsub, henv']

/-- Vertex deletion `G - u` (re-indexing vertices `v > u` down by 1). -/
def shiftDownVert (u v : Nat) : Nat :=
  if v < u then v else v - 1

def shiftUpVert (u v : Nat) : Nat :=
  if v < u then v else v + 1

theorem shiftDownVert_shiftUpVert (u v : Nat) : shiftDownVert u (shiftUpVert u v) = v := by
  unfold shiftDownVert shiftUpVert
  by_cases h : v < u
  · simp [h]
  · simp [h, show ¬ (v + 1 < u) by omega]

theorem shiftUpVert_shiftDownVert {u v : Nat} (hne : v ≠ u) : shiftUpVert u (shiftDownVert u v) = v := by
  unfold shiftDownVert shiftUpVert
  by_cases h : v < u
  · simp [h]
  · simp [h, show ¬ (v - 1 < u) by omega]; omega

theorem shiftDown_inj {u a b : Nat} (ha : a ≠ u) (hb : b ≠ u)
    (heq : shiftDownVert u a = shiftDownVert u b) : a = b := by
  have := congrArg (shiftUpVert u) heq
  rw [shiftUpVert_shiftDownVert ha, shiftUpVert_shiftDownVert hb] at this
  exact this

def deleteVertexEdges (es : List (Nat × Nat)) (u : Nat) : List (Nat × Nat) :=
  (es.filter (fun e => !edgeIncident e u)).map (fun e => (shiftDownVert u e.1, shiftDownVert u e.2))

def FinGraph.deleteVertex (G : FinGraph) (u : Nat) (hu : u < G.n) : FinGraph where
  n := G.n - 1
  edges := deleteVertexEdges G.edges u
  wf_lt := by
    intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    rcases List.mem_filter.mp he0f with ⟨he0, hnot⟩
    simp only [Bool.not_eq_true'] at hnot
    have ⟨hlt1, hlt2, hne12⟩ := G.wf_lt e0 he0
    have h1 : e0.1 ≠ u := fun h => by simp [edgeIncident, h] at hnot
    have h2 : e0.2 ≠ u := fun h => by simp [edgeIncident, h] at hnot
    refine ⟨?_, ?_, ?_⟩
    · by_cases hc : e0.1 < u <;> simp [shiftDownVert, hc] <;> omega
    · by_cases hc : e0.2 < u <;> simp [shiftDownVert, hc] <;> omega
    · intro heq; exact hne12 (shiftDown_inj h1 h2 heq)
  wf_nodup := by
    unfold deleteVertexEdges
    have hnd_f : (G.edges.filter (fun e => !edgeIncident e u)).Nodup := nodup_filter _ G.wf_nodup
    have hmap_nd : ∀ (l : List (Nat × Nat)), l.Nodup →
        (∀ e ∈ l, e.1 ≠ u ∧ e.2 ≠ u) →
        (l.map (fun e => (shiftDownVert u e.1, shiftDownVert u e.2))).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd hne; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun e he => hne e (List.mem_cons_of_mem _ he))⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hpair⟩
        have ha := hne a (List.mem_cons_self ..)
        have hb' := hne b (List.mem_cons_of_mem _ hb)
        have h1 : b.1 = a.1 := shiftDown_inj hb'.1 ha.1 (congrArg Prod.fst hpair)
        have h2 : b.2 = a.2 := shiftDown_inj hb'.2 ha.2 (congrArg Prod.snd hpair)
        have hba : b = a := Prod.ext h1 h2
        exact hnd.1 (hba ▸ hb)
    exact hmap_nd _ hnd_f (fun e he => by
      have hnot := (List.mem_filter.mp he).2
      simp only [Bool.not_eq_true'] at hnot
      exact ⟨fun h => by simp [edgeIncident, h] at hnot, fun h => by simp [edgeIncident, h] at hnot⟩)
  wf_no_rev := by
    intro e he hrev
    rcases List.mem_map.mp he with ⟨e1, he1f, rfl⟩
    rcases List.mem_map.mp hrev with ⟨e2, he2f, hpair⟩
    rcases List.mem_filter.mp he1f with ⟨he1, hn1⟩
    rcases List.mem_filter.mp he2f with ⟨he2, hn2⟩
    simp only [Bool.not_eq_true'] at hn1 hn2
    have h11 : e1.1 ≠ u := fun h => by simp [edgeIncident, h] at hn1
    have h12 : e1.2 ≠ u := fun h => by simp [edgeIncident, h] at hn1
    have h21 : e2.1 ≠ u := fun h => by simp [edgeIncident, h] at hn2
    have h22 : e2.2 ≠ u := fun h => by simp [edgeIncident, h] at hn2
    have ha : e2.1 = e1.2 := shiftDown_inj h21 h12 (congrArg Prod.fst hpair)
    have hb : e2.2 = e1.1 := shiftDown_inj h22 h11 (congrArg Prod.snd hpair)
    have he2_eq : e2 = (e1.2, e1.1) := Prod.ext ha hb
    exact G.wf_no_rev e1 he1 (he2_eq ▸ he2)

/-- Helper: pin a list of variables to `false` sequentially! -/
def restrictFalseList {α : Type} [DecidableEq α] (f : BoolFn α) : List α → BoolFn α
  | [] => f
  | x :: xs => restrictFalseList (restrictFn f x false) xs

theorem restrictFalseList_eval {α : Type} [DecidableEq α] (f : BoolFn α) :
    ∀ (xs : List α) (env : α → Bool),
      restrictFalseList f xs env = f (fun y => if y ∈ xs then false else env y) := by
  intro xs
  induction xs generalizing f with
  | nil => intro env; simp [restrictFalseList]
  | cons x rest ih =>
    intro env
    simp only [restrictFalseList, ih, restrictFn]
    congr 1; funext y
    by_cases hyx : y = x
    · subst hyx; simp [update]
    · by_cases hyr : y ∈ rest
      · simp [update, hyx, hyr]
      · simp [update, hyx, hyr]

theorem nonConst_restrictFalseList_cons {α : Type} [DecidableEq α] {f : BoolFn α} {x : α} {xs : List α}
    (h : NonConst (restrictFalseList (restrictFn f x false) xs)) :
    NonConst (restrictFn f x false) := by
  rcases h with ⟨e1, e2, hne⟩
  rw [restrictFalseList_eval, restrictFalseList_eval] at hne
  exact ⟨fun y => if y ∈ xs then false else e1 y,
         fun y => if y ∈ xs then false else e2 y, hne⟩

theorem pin1_false_list {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (f : BoolFn α) (k : Nat),
      (∀ (pre suf : List α) (x : α), xs = pre ++ x :: suf →
        DependsOn (restrictFalseList f pre) x) →
      (xs ≠ [] → NonConst (restrictFalseList f xs)) →
      FcLB (restrictFalseList f xs) k →
      FcLB f (k + xs.length) := by
  intro xs
  induction xs with
  | nil => intro f k _ _ hlb; simpa [restrictFalseList] using hlb
  | cons x rest ih =>
    intro f k hdep hnc hlb
    have hdep_x : DependsOn f x := hdep [] rest x rfl
    have hnc_full : NonConst (restrictFalseList (restrictFn f x false) rest) := hnc (by simp)
    have hnc_x : NonConst (restrictFn f x false) := nonConst_restrictFalseList_cons hnc_full
    have hrest : FcLB (restrictFn f x false) (k + rest.length) := by
      apply ih (restrictFn f x false) k
      · intro pre suf y hsplit
        exact hdep (x :: pre) suf y (by rw [hsplit]; rfl)
      · intro _; exact hnc_full
      · exact hlb
    have hpin := pin1_add (a := false) hdep_x hnc_x hrest
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpin

/-- Helper: find position of an element in a list of Nats. -/
def findPosAux : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: rest, idx, x => if a == x then idx else findPosAux rest (idx + 1) x

theorem findPosAux_get {l : List Nat} (hnd : l.Nodup) :
    ∀ (idx i : Nat) (hi : i < l.length), findPosAux l idx (l[i]'hi) = idx + i := by
  induction l with
  | nil => intro _ _ hi; simp at hi
  | cons a rest ih =>
    intro idx i hi
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [findPosAux]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hne : a ≠ rest[i']'hi' := fun h => hnd.1 (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, findPosAux, beq_false_of_ne hne, Bool.false_eq_true, ite_false]
      rw [ih hnd.2 (idx + 1) i' hi']; omega

/-- Helper: map edge indices of `G.deleteVertex u hu` back to original edge indices in `G`. -/
def nonIncidentIdxsAux : List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, _ => []
  | e :: rest, idx, u =>
    if !edgeIncident e u then idx :: nonIncidentIdxsAux rest (idx + 1) u
    else nonIncidentIdxsAux rest (idx + 1) u

theorem nonIncidentIdxsAux_ge :
    ∀ (es : List (Nat × Nat)) (idx u j : Nat),
      j ∈ nonIncidentIdxsAux es idx u → idx ≤ j := by
  intro es; induction es with
  | nil => intro _ _ _ h; simp [nonIncidentIdxsAux] at h
  | cons e rest ih =>
    intro idx u j h
    simp only [nonIncidentIdxsAux] at h
    cases he : (!edgeIncident e u)
    · rw [he] at h; simp only [Bool.false_eq_true, ite_false] at h
      have := ih (idx + 1) u j h; omega
    · rw [he] at h; simp only [ite_true, List.mem_cons] at h
      rcases h with rfl | h'; exact Nat.le_refl _; have := ih (idx + 1) u j h'; omega

theorem nonIncidentIdxsAux_nodup :
    ∀ (es : List (Nat × Nat)) (idx u : Nat), (nonIncidentIdxsAux es idx u).Nodup := by
  intro es; induction es with
  | nil => intro _ _; exact List.nodup_nil
  | cons e rest ih =>
    intro idx u
    simp only [nonIncidentIdxsAux]
    cases (!edgeIncident e u)
    · simp only [Bool.false_eq_true, ite_false]; exact ih (idx + 1) u
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun h => by have := nonIncidentIdxsAux_ge rest (idx + 1) u idx h; omega, ih (idx + 1) u⟩

theorem nonIncidentIdxsAux_length :
    ∀ (es : List (Nat × Nat)) (idx u : Nat),
      (nonIncidentIdxsAux es idx u).length = (es.filter (fun e => !edgeIncident e u)).length := by
  intro es; induction es with
  | nil => intro _ _; rfl
  | cons e rest ih =>
    intro idx u
    simp only [nonIncidentIdxsAux, List.filter]
    cases (!edgeIncident e u) <;> simp [ih (idx + 1) u]

theorem nonIncidentIdxsAux_get :
    ∀ (es : List (Nat × Nat)) (idx u i : Nat)
      (hi : i < (nonIncidentIdxsAux es idx u).length)
      (hf : i < (es.filter (fun e => !edgeIncident e u)).length),
      let j := (nonIncidentIdxsAux es idx u)[i]'hi
      idx ≤ j ∧ ∃ (hj : j - idx < es.length),
        es[j - idx]'hj = (es.filter (fun e => !edgeIncident e u))[i]'hf ∧
        edgeIncident (es[j - idx]'hj) u = false := by
  intro es; induction es with
  | nil => intro _ _ _ hi; simp [nonIncidentIdxsAux] at hi
  | cons e rest ih =>
    intro idx u i hi hf
    cases he : edgeIncident e u
    · have hnot : (!edgeIncident e u) = true := by simp [he]
      cases i with
      | zero =>
        simp only [nonIncidentIdxsAux, List.filter, hnot, ite_true, List.getElem_cons_zero]
        exact ⟨Nat.le_refl _, by simp, by simp, by simpa using he⟩
      | succ i' =>
        simp only [nonIncidentIdxsAux, List.filter, hnot, ite_true, List.getElem_cons_succ]
        have hhi' : i' < (nonIncidentIdxsAux rest (idx + 1) u).length := by
          simp [nonIncidentIdxsAux, hnot] at hi; exact hi
        have hhf' : i' < (rest.filter (fun e => !edgeIncident e u)).length := by
          simp [List.filter, hnot] at hf; exact hf
        rcases ih (idx + 1) u i' hhi' hhf' with ⟨hle, hjr, heq, hinc⟩
        refine ⟨by omega, by simp; omega, ?_, ?_⟩
        · have hs : (nonIncidentIdxsAux rest (idx + 1) u)[i']'hhi' - idx =
                    ((nonIncidentIdxsAux rest (idx + 1) u)[i']'hhi' - (idx + 1)) + 1 := by omega
          simp only [hs, List.getElem_cons_succ]; exact heq
        · have hs : (nonIncidentIdxsAux rest (idx + 1) u)[i']'hhi' - idx =
                    ((nonIncidentIdxsAux rest (idx + 1) u)[i']'hhi' - (idx + 1)) + 1 := by omega
          simp only [hs, List.getElem_cons_succ]; exact hinc
    · have hnot : (!edgeIncident e u) = false := by simp [he]
      simp only [nonIncidentIdxsAux, List.filter, hnot, Bool.false_eq_true, ite_false]
      have hhi' : i < (nonIncidentIdxsAux rest (idx + 1) u).length := by
        simp [nonIncidentIdxsAux, hnot] at hi; exact hi
      have hhf' : i < (rest.filter (fun e => !edgeIncident e u)).length := by
        simp [List.filter, hnot] at hf; exact hf
      rcases ih (idx + 1) u i hhi' hhf' with ⟨hle, hjr, heq, hinc⟩
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · have hs : (nonIncidentIdxsAux rest (idx + 1) u)[i]'hhi' - idx =
                  ((nonIncidentIdxsAux rest (idx + 1) u)[i]'hhi' - (idx + 1)) + 1 := by omega
        simp only [hs, List.getElem_cons_succ]; exact heq
      · have hs : (nonIncidentIdxsAux rest (idx + 1) u)[i]'hhi' - idx =
                  ((nonIncidentIdxsAux rest (idx + 1) u)[i]'hhi' - (idx + 1)) + 1 := by omega
        simp only [hs, List.getElem_cons_succ]; exact hinc

theorem nonIncidentIdxsAux_mem_iff :
    ∀ (es : List (Nat × Nat)) (idx u j : Nat),
      j ∈ nonIncidentIdxsAux es idx u ↔
        idx ≤ j ∧ ∃ (hj : j - idx < es.length), edgeIncident (es[j - idx]'hj) u = false := by
  intro es; induction es with
  | nil => intro _ _ _; simp [nonIncidentIdxsAux]
  | cons e rest ih =>
    intro idx u j
    simp only [nonIncidentIdxsAux]
    cases he : edgeIncident e u
    · simp only [Bool.not_false, ite_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hle, hjr, hinc⟩)
        · exact ⟨Nat.le_refl _, by simp, by simpa using he⟩
        · refine ⟨by omega, by simp; omega, ?_⟩
          have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          simp only [hs, List.getElem_cons_succ]; exact hinc
      · rintro ⟨hle, hj, hinc⟩
        by_cases hje : j = idx
        · exact Or.inl hje
        · right
          refine ⟨by omega, by simp at hj; omega, ?_⟩
          have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          simp only [hs, List.getElem_cons_succ] at hinc; exact hinc
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨hle, hjr, hinc⟩
        refine ⟨by omega, by simp; omega, ?_⟩
        have hs : j - idx = (j - (idx + 1)) + 1 := by omega
        simp only [hs, List.getElem_cons_succ]; exact hinc
      · rintro ⟨hle, hj, hinc⟩
        by_cases hje : j = idx
        · subst hje; simp [he] at hinc
        · refine ⟨by omega, by simp at hj; omega, ?_⟩
          have hs : j - idx = (j - (idx + 1)) + 1 := by omega
          simp only [hs, List.getElem_cons_succ] at hinc; exact hinc

/-- **Vertex-Deletion Switch-1 Lower Bound:**
    For EVERY graph `G` and EVERY vertex `u < G.n`,
    `B(f_{G^+}|_{x_u = 1}) ≥ B(f_{(G - u)^+}) + deg_G(u)`. -/
theorem fcLB_restrict_switch_true_of_deleteVertex {G : FinGraph} {u k : Nat} (hu : u < G.n)
    (hlb : FcLB (protectedFn (G.deleteVertex u hu)) k) :
    FcLB (restrictFn (protectedFn G) u true) (k + G.deg u) := by
  let incVars : List Nat := (incidentEdgeIdxs G.edges u).map (fun j => G.n + j)
  have hlen : incVars.length = G.deg u := by simp [incVars, FinGraph.deg]
  rw [← hlen]
  have hdep_inc : ∀ (pre suf : List Nat) (x : Nat), incVars = pre ++ x :: suf →
      DependsOn (restrictFalseList (restrictFn (protectedFn G) u true) pre) x := by
    intro pre suf x hsplit
    have hx_mem : x ∈ incVars := by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    rcases List.mem_map.mp hx_mem with ⟨j, hj_inc, rfl⟩
    rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hj_inc with ⟨hj, hinc_u⟩
    -- Other endpoint `v ≠ u` of edge `j`
    let v := if G.edges[j].1 = u then G.edges[j].2 else G.edges[j].1
    have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
    have hv_lt : v < G.n := by unfold v; split; exact hlt.2.1; exact hlt.1
    have hv_ne : v ≠ u := by
      unfold v; split
      · next h => intro heq; exact hlt.2.2 (h.trans heq.symm)
      · next h => exact h
    have hinc_v : edgeIncident G.edges[j] v = true := by
      unfold v; rw [edgeIncident_iff]; split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hx_not_pre : G.n + j ∉ pre := by
      have hnd : incVars.Nodup := by
        have hnd0 := incidentEdgeIdxs_nodup G.edges u
        have hmap_inj : ∀ (l : List Nat), l.Nodup → (l.map (fun j => G.n + j)).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a r ihr =>
            intro h; rw [List.nodup_cons] at h
            simp only [List.map_cons, List.nodup_cons]
            exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨b, hb, heq⟩; have hab : a = b := (by omega); subst hab; exact h.1 hb, ihr h.2⟩
        exact hmap_inj _ hnd0
      rw [hsplit, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 (G.n + j) hmem (G.n + j) (List.mem_cons_self ..) rfl
    -- Witness `env`: switches `w ≠ v` are `true`, switch `v` is `false`, all edges are `false`
    let env : Nat → Bool := fun y => decide (y < G.n ∧ y ≠ v)
    refine ⟨env, ?_⟩
    rw [restrictFalseList_eval, restrictFalseList_eval]
    simp only [restrictFn]
    have hf : protectedFn G (update (fun y => if y ∈ pre then false else update env (G.n + j) false y) u true) = false := by
      cases h : protectedFn G (update (fun y => if y ∈ pre then false else update env (G.n + j) false y) u true)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp h v hv_lt with h1 | ⟨i, hi, _, h2⟩
        · have hv_not_pre : v ∉ pre := by
            intro hm
            have : v ∈ incVars := by rw [hsplit]; exact List.mem_append_left _ hm
            rcases List.mem_map.mp this with ⟨k, _, hk⟩; omega
          simp [update, hv_ne, hv_not_pre, env, show v ≠ G.n + j by omega] at h1
        · by_cases hip : G.n + i ∈ pre
          · simp [update, show G.n + i ≠ u by omega, hip] at h2
          · by_cases hij : i = j
            · subst hij; simp [update, show G.n + i ≠ u by omega, hip] at h2
            · simp [update, show G.n + i ≠ u by omega, hip, env, show ¬ (G.n + i < G.n) by omega] at h2
    have ht : protectedFn G (update (fun y => if y ∈ pre then false else update env (G.n + j) true y) u true) = true := by
      apply (protectedFn_iff G _).mpr
      intro w hw
      by_cases hwu : w = u
      · subst hwu; left; simp [update]
      · by_cases hwv : w = v
        · subst hwv; right
          exact ⟨j, hj, hinc_v, by simp [update, show G.n + j ≠ u by omega, hx_not_pre]⟩
        · left
          have hw_not_pre : w ∉ pre := by
            intro hm
            have : w ∈ incVars := by rw [hsplit]; exact List.mem_append_left _ hm
            rcases List.mem_map.mp this with ⟨k, _, hk⟩; omega
          simp [update, hwu, hw_not_pre, show w ≠ G.n + j by omega, env, hw, hwv]
    rw [hf, ht]; simp
  -- Establish the exact variable-mapping equivalence between `restrictFalseList ... incVars` and `protectedFn (G.deleteVertex u hu)`!
  let nonInc := nonIncidentIdxsAux G.edges 0 u
  have hnonInc_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
  have hnonInc_len : nonInc.length = (G.deleteVertex u hu).edges.length := by
    simp only [nonInc, FinGraph.deleteVertex, deleteVertexEdges, List.length_map]
    exact nonIncidentIdxsAux_length G.edges 0 u
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert u y
    else (G.n - 1) + findPosAux nonInc 0 (y - G.n)
  have heq_del : ∀ env,
      restrictFalseList (restrictFn (protectedFn G) u true) incVars (fun y => env (φ y)) =
      protectedFn (G.deleteVertex u hu) env := by
    intro env
    rw [restrictFalseList_eval]
    simp only [restrictFn]
    apply Bool.eq_iff_iff.mpr
    rw [protectedFn_iff, protectedFn_iff]
    constructor
    · intro h v hv
      have hv' : v < G.n - 1 := hv
      have hv_up_lt : shiftUpVert u v < G.n := by by_cases hc : v < u <;> simp [shiftUpVert, hc] <;> omega
      have hv_up_ne : shiftUpVert u v ≠ u := by by_cases hc : v < u <;> simp [shiftUpVert, hc] <;> omega
      rcases h (shiftUpVert u v) hv_up_lt with hsw | ⟨j, hj, hinc, henv⟩
      · left
        have hnot_inc : shiftUpVert u v ∉ incVars := by
          intro hm; rcases List.mem_map.mp hm with ⟨k, _, hk⟩; omega
        simp only [update, hv_up_ne, ite_false, hnot_inc, φ, hv_up_lt, ite_true, shiftDownVert_shiftUpVert] at hsw
        exact hsw
      · by_cases hju : edgeIncident G.edges[j] u = true
        · exfalso
          have hj_inc : G.n + j ∈ incVars :=
            List.mem_map_of_mem ((mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, hju⟩)
          simp [update, show G.n + j ≠ u by omega, hj_inc] at henv
        · have hju_f : edgeIncident G.edges[j] u = false := by
            cases hc : edgeIncident G.edges[j] u; rfl; exact (hju hc).elim
          have hj_mem : j ∈ nonInc :=
            (nonIncidentIdxsAux_mem_iff G.edges 0 u j).mpr ⟨Nat.zero_le _, by simpa using hj, by simpa using hju_f⟩
          rcases List.getElem_of_mem hj_mem with ⟨i, hi_ni, hij⟩
          have hi : i < (G.deleteVertex u hu).edges.length := hnonInc_len ▸ hi_ni
          have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi
          rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hjG, heq_e, _⟩
          have heq_j : (G.edges.filter (fun e => !edgeIncident e u))[i]'hi_f = G.edges[j]'hj := by
            have h1 : G.edges[nonInc[i]'hi_ni]'(by simpa [nonInc] using hjG) =
                      (G.edges.filter (fun e => !edgeIncident e u))[i]'hi_f := by
              simpa [nonInc] using heq_e
            rw [← h1]; congr 1
          have hdel_e : (G.deleteVertex u hu).edges[i]'hi =
              (shiftDownVert u (G.edges[j]'hj).1, shiftDownVert u (G.edges[j]'hj).2) := by
            simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map, heq_j]
          have hinc' : edgeIncident ((G.deleteVertex u hu).edges[i]'hi) v = true := by
            rw [hdel_e, edgeIncident_iff]
            rw [edgeIncident_iff] at hinc
            rcases hinc with h1 | h2
            · exact Or.inl (by rw [h1, shiftDownVert_shiftUpVert])
            · exact Or.inr (by rw [h2, shiftDownVert_shiftUpVert])
          have hj_not_inc : G.n + j ∉ incVars := by
            intro hm; rcases List.mem_map.mp hm with ⟨k, hk_mem, hk_eq⟩
            have hkj : k = j := by omega
            subst hkj
            rcases (mem_incidentEdgeIdxs_iff G.edges u k).mp hk_mem with ⟨_, hku⟩
            rw [hju_f] at hku; cases hku
          have hpos_j : findPosAux nonInc 0 j = i := by
            rw [← hij]; simpa using findPosAux_get hnonInc_nd 0 i hi_ni
          have hφ : φ (G.n + j) = (G.deleteVertex u hu).n + i := by
            simp [φ, show ¬ (G.n + j < G.n) by omega, hpos_j, FinGraph.deleteVertex]
          simp only [update, show G.n + j ≠ u by omega, ite_false, hj_not_inc, hφ] at henv
          exact Or.inr ⟨i, hi, hinc', henv⟩
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu; left; simp [update]
      · have hw' : shiftDownVert u w < G.n - 1 := by
          unfold shiftDownVert; split <;> omega
        rcases h (shiftDownVert u w) hw' with hsw | ⟨i, hi, hinc, henv⟩
        · left
          have hw_not_inc : w ∉ incVars := by
            intro hm; rcases List.mem_map.mp hm with ⟨k, _, hk⟩; omega
          simp [update, hwu, hw_not_inc, φ, hw, hsw]
        · right
          have hi_ni : i < nonInc.length := hnonInc_len ▸ hi
          have hi_f : i < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [FinGraph.deleteVertex, deleteVertexEdges] using hi
          rcases nonIncidentIdxsAux_get G.edges 0 u i hi_ni hi_f with ⟨_, hjG, heq_e, hnot_u⟩
          let j := nonInc[i]'hi_ni
          have hj_lt : j < G.edges.length := by simpa [j, nonInc] using hjG
          have hj_not_inc : G.n + j ∉ incVars := by
            intro hm
            rcases List.mem_map.mp hm with ⟨k, hk_mem, hk_eq⟩
            have hkj : k = j := by omega
            subst hkj
            rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hk_mem with ⟨_, hku⟩
            have : edgeIncident (G.edges[j]'hj_lt) u = false := by simpa [j, nonInc] using hnot_u
            rw [this] at hku; cases hku
          have hpos_j : findPosAux nonInc 0 j = i := by
            simpa [j] using findPosAux_get hnonInc_nd 0 i hi_ni
          have hφ : φ (G.n + j) = (G.deleteVertex u hu).n + i := by
            simp [φ, show ¬ (G.n + j < G.n) by omega, hpos_j, FinGraph.deleteVertex]
          have hinc_w : edgeIncident (G.edges[j]'hj_lt) w = true := by
            have hdel_e : (G.deleteVertex u hu).edges[i]'hi =
                (shiftDownVert u (G.edges[j]'hj_lt).1, shiftDownVert u (G.edges[j]'hj_lt).2) := by
              simp only [FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
              have heq' : G.edges[j]'hj_lt = (G.edges.filter (fun e => !edgeIncident e u))[i]'hi_f := by
                simpa [j, nonInc] using heq_e
              rw [heq']
            rw [hdel_e, edgeIncident_iff] at hinc
            rw [edgeIncident_iff]
            have hne1 : (G.edges[j]'hj_lt).1 ≠ u := fun h => by
              have h0 : edgeIncident (G.edges[j]'hj_lt) u = false := by simpa [j, nonInc] using hnot_u
              simp [edgeIncident, h] at h0
            have hne2 : (G.edges[j]'hj_lt).2 ≠ u := fun h => by
              have h0 : edgeIncident (G.edges[j]'hj_lt) u = false := by simpa [j, nonInc] using hnot_u
              simp [edgeIncident, h] at h0
            rcases hinc with h1 | h2
            · exact Or.inl (shiftDown_inj hne1 hwu h1)
            · exact Or.inr (shiftDown_inj hne2 hwu h2)
          exact ⟨j, hj_lt, hinc_w, by simp [update, show G.n + j ≠ u by omega, hj_not_inc, hφ, henv]⟩
  apply pin1_false_list incVars (restrictFn (protectedFn G) u true) k hdep_inc
  · intro hne
    have hgn2 : 2 ≤ G.n := by
      cases hinc : incidentEdgeIdxs G.edges u with
      | nil => simp [incVars, hinc] at hne
      | cons j _ =>
        rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨hj, _⟩
        have ⟨h1, h2, h12⟩ := G.wf_lt G.edges[j] (List.getElem_mem hj)
        omega
    rcases protectedFn_nonConst (G := G.deleteVertex u hu) (by simp [FinGraph.deleteVertex]; omega) with ⟨e1, e2, hdiff⟩
    exact ⟨fun y => e1 (φ y), fun y => e2 (φ y), by rw [heq_del e1, heq_del e2]; exact hdiff⟩
  · exact fcLB_of_var_equiv φ hlb heq_del

/-- **Switch-0 to Bare `COVER(G)` Lower Bound** (for `δ(G) ≥ 2`):
    `B(f_{G^+}|_{x_u = 0}) ≥ B(COVER(G)) + (|V| - 1)`. -/
theorem fcLB_restrict_switch_false_of_cover {G : FinGraph} {u k : Nat}
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) (hu : u < G.n)
    (hlb : FcLB (coverFn G) k) :
    FcLB (restrictFn (protectedFn G) u false) (k + (G.n - 1)) := by
  let otherSwitches : List Nat := (List.range G.n).erase u
  have hlen : otherSwitches.length = G.n - 1 := by
    have h1 := erase_length_of_mem (List.range G.n) u (List.mem_range.mpr hu)
    rw [List.length_range] at h1
    change ((List.range G.n).erase u).length = G.n - 1
    omega
  rw [← hlen]
  apply pin1_false_list otherSwitches (restrictFn (protectedFn G) u false) k
  · intro pre suf w hsplit
    have hw_mem : w ∈ otherSwitches := by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have ⟨hw_r, hwu⟩ := (mem_erase_iff_of_nodup (List.range G.n) u w List.nodup_range).mp hw_mem
    have hw_lt : w < G.n := List.mem_range.mp hw_r
    have hw_not_pre : w ∉ pre := by
      have hnd : otherSwitches.Nodup := by
        have hsub : ∀ (xs : List Nat), xs.Nodup → (xs.erase u).Nodup := by
          intro xs; induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons y ys ihy =>
            intro h; rw [List.nodup_cons] at h
            by_cases hyu : y = u
            · subst hyu; simp [h.2]
            · simp only [List.erase, beq_false_of_ne hyu, List.nodup_cons]
              exact ⟨fun hm => h.1 ((mem_erase_iff_of_nodup ys u y h.2).mp hm).1, ihy h.2⟩
        exact hsub _ List.nodup_range
      rw [hsplit, List.nodup_append] at hnd
      intro hm; exact hnd.2.2 w hm w (List.mem_cons_self ..) rfl
    -- Witness `env`: ALL switches `false`, edge `j` is `true` iff NOT incident to `w`!
    let env : Nat → Bool := fun y =>
      if y < G.n then false
      else
        let j := y - G.n
        if h : j < G.edges.length then !edgeIncident G.edges[j] w else false
    refine ⟨env, ?_⟩
    rw [restrictFalseList_eval, restrictFalseList_eval]
    simp only [restrictFn]
    have hf : protectedFn G (update (fun y => if y ∈ pre then false else update env w false y) u false) = false := by
      cases h : protectedFn G (update (fun y => if y ∈ pre then false else update env w false y) u false)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp h w hw_lt with h1 | ⟨j, hj, hinc, h2⟩
        · simp [update, hwu, hw_not_pre] at h1
        · have hj_not_pre : G.n + j ∉ pre := by
            intro hm
            have : G.n + j ∈ otherSwitches := by rw [hsplit]; exact List.mem_append_left _ hm
            have hlt' := List.mem_range.mp ((mem_erase_iff_of_nodup _ u _ List.nodup_range).mp this).1
            omega
          simp only [update, show G.n + j ≠ u by omega, show G.n + j ≠ w by omega, ite_false, hj_not_pre,
                     env, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left, hj, dite_true] at h2
          rw [hinc] at h2; cases h2
    have ht : protectedFn G (update (fun y => if y ∈ pre then false else update env w true y) u false) = true := by
      apply (protectedFn_iff G _).mpr
      intro z hz
      by_cases hzw : z = w
      · subst hzw; left; simp [update, hwu, hw_not_pre]
      · right
        rcases exists_incident_not_to (Ne.symm hzw) (hdeg z hz) with ⟨j, hj, hinc_z, hnot_w⟩
        have hj_not_pre : G.n + j ∉ pre := by
          intro hm
          have : G.n + j ∈ otherSwitches := by rw [hsplit]; exact List.mem_append_left _ hm
          have hlt' := List.mem_range.mp ((mem_erase_iff_of_nodup _ u _ List.nodup_range).mp this).1
          omega
        refine ⟨j, hj, hinc_z, ?_⟩
        simp [update, show G.n + j ≠ u by omega, show G.n + j ≠ w by omega, hj_not_pre,
              env, show ¬ (G.n + j < G.n) by omega, hj, hnot_w]
    rw [hf, ht]; simp
  · -- `NonConst` of `restrictFalseList (restrictFn (protectedFn G) u false) otherSwitches`:
    intro _
    have heq_cov : ∀ env, restrictFalseList (restrictFn (protectedFn G) u false) otherSwitches (fun y => env (y - G.n)) = coverFn G env := by
      intro env
      rw [restrictFalseList_eval]
      simp only [restrictFn]
      apply Bool.eq_iff_iff.mpr
      rw [protectedFn_iff, coverFn_iff]
      constructor
      · intro h v hv
        rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
        · exfalso
          by_cases hvu : v = u
          · subst hvu; simp [update] at hsw
          · have hv_in : v ∈ otherSwitches :=
              (mem_erase_iff_of_nodup _ u v List.nodup_range).mpr ⟨List.mem_range.mpr hv, hvu⟩
            simp [update, hvu, hv_in] at hsw
        · have hj_not : G.n + j ∉ otherSwitches := by
            intro hm
            have hlt' := List.mem_range.mp ((mem_erase_iff_of_nodup _ u _ List.nodup_range).mp hm).1
            omega
          simp only [update, show G.n + j ≠ u by omega, ite_false, hj_not, Nat.add_sub_cancel_left] at henv
          exact ⟨j, hj, hinc, henv⟩
      · intro h v hv
        rcases h v hv with ⟨j, hj, hinc, henv⟩
        right
        have hj_not : G.n + j ∉ otherSwitches := by
          intro hm
          have hlt' := List.mem_range.mp ((mem_erase_iff_of_nodup _ u _ List.nodup_range).mp hm).1
          omega
        exact ⟨j, hj, hinc, by simp [update, show G.n + j ≠ u by omega, hj_not, henv]⟩
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have hf : restrictFalseList (restrictFn (protectedFn G) u false) otherSwitches (fun _ => false) = false := by
      have h0 := heq_cov (fun _ => false)
      have hcf : coverFn G (fun _ => false) = false := by
        cases hc : coverFn G (fun _ => false)
        · rfl
        · exfalso
          rcases (coverFn_iff G _).mp hc u hu with ⟨_, _, _, h1⟩; simp at h1
      simpa [hcf] using h0
    have ht : restrictFalseList (restrictFn (protectedFn G) u false) otherSwitches (fun _ => true) = true := by
      have h1 := heq_cov (fun _ => true)
      have hct : coverFn G (fun _ => true) = true := by
        apply (coverFn_iff G _).mpr
        intro v hv
        have hd := hdeg v hv
        cases hinc : incidentEdgeIdxs G.edges v with
        | nil => unfold FinGraph.deg at hd; rw [hinc] at hd; simp at hd
        | cons j _ =>
          rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨hj, hincj⟩
          exact ⟨j, hj, hincj, rfl⟩
      simpa [hct] using h1
    rw [hf, ht]; simp
  · -- Remaining function with all switches `false` is `coverFn G` under `φ y := y - G.n`!
    apply fcLB_of_var_equiv (fun y => y - G.n) hlb
    intro env
    rw [restrictFalseList_eval]
    simp only [restrictFn]
    apply Bool.eq_iff_iff.mpr
    rw [protectedFn_iff, coverFn_iff]
    constructor
    · intro h v hv
      rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
      · exfalso
        by_cases hvu : v = u
        · subst hvu; simp [update] at hsw
        · have hv_in : v ∈ otherSwitches :=
            (mem_erase_iff_of_nodup _ u v List.nodup_range).mpr ⟨List.mem_range.mpr hv, hvu⟩
          simp [update, hvu, hv_in] at hsw
      · have hj_not : G.n + j ∉ otherSwitches := by
          intro hm
          have hlt' := List.mem_range.mp ((mem_erase_iff_of_nodup _ u _ List.nodup_range).mp hm).1
          omega
        simp only [update, show G.n + j ≠ u by omega, ite_false, hj_not, Nat.add_sub_cancel_left] at henv
        exact ⟨j, hj, hinc, henv⟩
    · intro h v hv
      rcases h v hv with ⟨j, hj, hinc, henv⟩
      right
      have hj_not : G.n + j ∉ otherSwitches := by
        intro hm
        have hlt' := List.mem_range.mp ((mem_erase_iff_of_nodup _ u _ List.nodup_range).mp hm).1
        omega
      exact ⟨j, hj, hinc, by simp [update, show G.n + j ≠ u by omega, hj_not, henv]⟩

/-- **Graph Isomorphism** (`G1 ≅ G2`): bijections on vertices and edge indices preserving incidence. -/
structure GraphIso (G1 G2 : FinGraph) where
  vn : G1.n = G2.n
  en : G1.edges.length = G2.edges.length
  vfwd : Nat → Nat
  vbwd : Nat → Nat
  efwd : Nat → Nat
  ebwd : Nat → Nat
  vfwd_lt : ∀ v < G1.n, vfwd v < G2.n
  vbwd_lt : ∀ v < G2.n, vbwd v < G1.n
  v_left  : ∀ v < G1.n, vbwd (vfwd v) = v
  v_right : ∀ v < G2.n, vfwd (vbwd v) = v
  efwd_lt : ∀ j < G1.edges.length, efwd j < G2.edges.length
  ebwd_lt : ∀ j < G2.edges.length, ebwd j < G1.edges.length
  e_left  : ∀ j < G1.edges.length, ebwd (efwd j) = j
  e_right : ∀ j < G2.edges.length, efwd (ebwd j) = j
  inc_iff : ∀ (j : Nat) (hj : j < G1.edges.length) (v : Nat), v < G1.n →
    edgeIncident G1.edges[j] v = edgeIncident (G2.edges[efwd j]'(efwd_lt j hj)) (vfwd v)

theorem fcLB_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2) {k : Nat}
    (hlb : FcLB (protectedFn G1) k) :
    FcLB (protectedFn G2) k := by
  let φ : Nat → Nat := fun y =>
    if y < G2.n then iso.vbwd y
    else G1.n + iso.ebwd (y - G2.n)
  apply fcLB_of_var_equiv φ hlb
  intro env
  apply Bool.eq_iff_iff.mpr
  rw [protectedFn_iff, protectedFn_iff]
  constructor
  · intro h v hv
    rcases h (iso.vfwd v) (iso.vfwd_lt v hv) with hsw | ⟨j2, hj2, hinc2, henv⟩
    · left
      simp only [φ, iso.vfwd_lt v hv, ite_true, iso.v_left v hv] at hsw
      exact hsw
    · right
      let j1 := iso.ebwd j2
      have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
      have hinc1 : edgeIncident G1.edges[j1] v = true := by
        have h0 := iso.inc_iff j1 hj1 v hv
        have he_eq : iso.efwd j1 = j2 := iso.e_right j2 hj2
        simp only [he_eq] at h0
        rw [h0]; exact hinc2
      have hφ : φ (G2.n + j2) = G1.n + j1 := by
        simp [φ, show ¬ (G2.n + j2 < G2.n) by omega, j1]
      rw [hφ] at henv
      exact ⟨j1, hj1, hinc1, henv⟩
  · intro h w hw
    let v := iso.vbwd w
    have hv : v < G1.n := iso.vbwd_lt w hw
    rcases h v hv with hsw | ⟨j, hj, hinc, henv⟩
    · left; simp [φ, hw, v, hsw]
    · right
      have he_lt : iso.efwd j < G2.edges.length := iso.efwd_lt j hj
      have hinc2 : edgeIncident G2.edges[iso.efwd j] w = true := by
        have h0 := iso.inc_iff j hj v hv
        simp only [v, iso.v_right w hw] at h0
        rw [← h0]; exact hinc
      have hφ : φ (G2.n + iso.efwd j) = G1.n + j := by
        simp [φ, show ¬ (G2.n + iso.efwd j < G2.n) by omega, iso.e_left j hj]
      exact ⟨iso.efwd j, he_lt, hinc2, by rw [hφ]; exact henv⟩

/-- Computable certificate checker for `GraphIso G1 G2` via explicit `vfwd, vbwd, efwd, ebwd` lists (verified by `rfl`!). -/
def checkGraphIso (G1 G2 : FinGraph) (vfwd vbwd efwd ebwd : List Nat) : Bool :=
  (G1.n == G2.n) &&
  (G1.edges.length == G2.edges.length) &&
  (vfwd.length == G1.n) &&
  (vbwd.length == G2.n) &&
  (efwd.length == G1.edges.length) &&
  (ebwd.length == G2.edges.length) &&
  ((List.range G1.n).all fun v =>
    let w := vfwd.getD v 0
    (w < G2.n) && (vbwd.getD w 0 == v)) &&
  ((List.range G2.n).all fun w =>
    let v := vbwd.getD w 0
    (v < G1.n) && (vfwd.getD v 0 == w)) &&
  ((List.range G1.edges.length).all fun j =>
    let j2 := efwd.getD j 0
    (j2 < G2.edges.length) && (ebwd.getD j2 0 == j) &&
    let e1 := G1.edges.getD j (0, 0)
    let e2 := G2.edges.getD j2 (0, 0)
    let a := vfwd.getD e1.1 0
    let b := vfwd.getD e1.2 0
    ((e2.1 == a && e2.2 == b) || (e2.1 == b && e2.2 == a))) &&
  ((List.range G2.edges.length).all fun j2 =>
    let j := ebwd.getD j2 0
    (j < G1.edges.length) && (efwd.getD j 0 == j2))

theorem getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, h]

def graphIso_of_check {G1 G2 : FinGraph} {vfwd vbwd efwd ebwd : List Nat}
    (h : checkGraphIso G1 G2 vfwd vbwd efwd ebwd = true) :
    GraphIso G1 G2 := by
  simp only [checkGraphIso, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
             decide_eq_true_eq, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvn, hen⟩, hvfl⟩, hvbl⟩, hefl⟩, hebl⟩, hv1⟩, hv2⟩, he1⟩, he2⟩
  refine ⟨hvn, hen, fun v => vfwd.getD v 0, fun w => vbwd.getD w 0,
    fun j => efwd.getD j 0, fun j2 => ebwd.getD j2 0,
    fun v hv => (hv1 v hv).1, fun w hw => (hv2 w hw).1,
    fun v hv => (hv1 v hv).2, fun w hw => (hv2 w hw).2,
    fun j hj => (he1 j hj).1.1, fun j2 hj2 => (he2 j2 hj2).1,
    fun j hj => (he1 j hj).1.2, fun j2 hj2 => (he2 j2 hj2).2, ?_⟩
  intro j hj v hv
  have h1 := (he1 j hj).2
  have hj2 : efwd.getD j 0 < G2.edges.length := (he1 j hj).1.1
  rw [getD_eq_getElem G1.edges j (0, 0) hj, getD_eq_getElem G2.edges (efwd.getD j 0) (0, 0) hj2] at h1
  have hlt1 := G1.wf_lt G1.edges[j] (List.getElem_mem hj)
  have hvinj : ∀ a b, a < G1.n → b < G1.n → vfwd.getD a 0 = vfwd.getD b 0 → a = b := by
    intro a b ha hb heq
    have := congrArg (fun w => vbwd.getD w 0) heq
    rw [(hv1 a ha).2, (hv1 b hb).2] at this
    exact this
  apply Bool.eq_iff_iff.mpr
  rw [edgeIncident_iff, edgeIncident_iff]
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    constructor
    · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (hvinj _ _ hlt1.1 hv h)
      · exact Or.inr (hvinj _ _ hlt1.2.1 hv h)
  · rw [ha, hb]
    constructor
    · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl rfl
    · rintro (h | h)
      · exact Or.inr (hvinj _ _ hlt1.2.1 hv h)
      · exact Or.inl (hvinj _ _ hlt1.1 hv h)

/-! ## Section 5: Lemma P2 for Protected Graphs (`δ(G) ≥ 2`) -/

/-- Helper: every `p < G.n + |E|` appears in at least one clause, and `protectedFn G` is monotone,
    and for `δ(G) ≥ 2` and `p ≠ q`, `protectedFn G|_{q=0}` ALWAYS depends on `p`, and
    the clause-sets of `p` and `q` differ so `protectedFn G|_{q=1}` depends on `p` or vice versa! -/
theorem protectedFn_restrict_false_dependsOn {G : FinGraph}
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    {p q : Nat} (hp : p < G.n + G.edges.length) (hq : q < G.n + G.edges.length) (hpq : p ≠ q) :
    DependsOn (restrictFn (protectedFn G) q false) p := by
  -- Pick a vertex `v < G.n` whose clause contains `p`, and if `p` is an edge we can pick an endpoint `v`!
  -- Even simpler: pick ANY vertex `v < G.n` whose clause contains `p` (if `p < G.n` then `v = p`; if `p = G.n + j` then `v = G.edges[j].1`).
  have hex_v : ∃ v < G.n, p ∈ protectedClause G v := by
    by_cases hpn : p < G.n
    · exact ⟨p, hpn, by simp [protectedClause]⟩
    · let j := p - G.n
      have hj : j < G.edges.length := by omega
      let v := G.edges[j].1
      have hv : v < G.n := (G.wf_lt G.edges[j] (List.getElem_mem hj)).1
      refine ⟨v, hv, ?_⟩
      simp only [protectedClause, List.mem_cons, List.mem_map]
      right
      exact ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, by simp [edgeIncident, v]⟩, by omega⟩
  rcases hex_v with ⟨v, hv, hpv⟩
  -- Witness `env`: variables in `protectedClause G v` are `false`, `q` is `false`, all other variables are `true`!
  let env : Nat → Bool := fun y => !(protectedClause G v).contains y && (y != q)
  refine ⟨env, ?_⟩
  simp only [restrictFn]
  have hf : protectedFn G (update (update env p false) q false) = false := by
    cases h : protectedFn G (update (update env p false) q false)
    · rfl
    · exfalso
      have hcl := (evalClause_protectedClause G v _).mpr ((protectedFn_iff G _).mp h v hv)
      rcases (evalClause_iff _ _).mp hcl with ⟨y, hyv, hy_t⟩
      by_cases hyq : y = q
      · subst hyq; simp [update] at hy_t
      · by_cases hyp : y = p
        · subst hyp; simp [update, hpq] at hy_t
        · simp [update, hyq, hyp, env, hyv] at hy_t
  have ht : protectedFn G (update (update env p true) q false) = true := by
    apply (protectedFn_iff G _).mpr
    intro w hw
    by_cases hwv : w = v
    · subst hwv
      apply (evalClause_protectedClause G w _).mp
      apply (evalClause_iff _ _).mpr
      exact ⟨p, hpv, by simp [update, hpq]⟩
    · by_cases hwq : w = q
      · -- `q = w` (a switch of another vertex `w ≠ v`): use `deg(w) ≥ 2` to pick an edge of `w` NOT incident to `v`!
        rcases exists_incident_not_to (Ne.symm hwv) (hdeg w hw) with ⟨j, hj, hinc_w, hnot_v⟩
        right
        have hj_not_cl : G.n + j ∉ protectedClause G v := by
          simp only [protectedClause, List.mem_cons, List.mem_map]
          rintro (h | ⟨k, hk_mem, hk_eq⟩)
          · omega
          · have hkj : k = j := by omega
            subst hkj
            rcases (mem_incidentEdgeIdxs_iff G.edges v k).mp hk_mem with ⟨_, hkv⟩
            rw [hnot_v] at hkv; cases hkv
        refine ⟨j, hj, hinc_w, ?_⟩
        have hne_q : G.n + j ≠ q := by omega
        by_cases hjp : G.n + j = p
        · simp [update, hjp, hpq]
        · simp [update, hne_q, hjp, env, hj_not_cl]
      · -- `w ≠ v` and `w ≠ q`: switch `w` is NOT in `protectedClause G v`!
        left
        have hw_not_cl : w ∉ protectedClause G v := by
          simp only [protectedClause, List.mem_cons, List.mem_map]
          rintro (h | ⟨k, _, hk⟩)
          · exact hwv h
          · omega
        by_cases hwp : w = p
        · simp [update, hwp, hpq]
        · simp [update, hwq, hwp, env, hw_not_cl]
  rw [hf, ht]; simp

theorem protectedFn_clause_diff_exists {G : FinGraph}
    {p q : Nat} (hp : p < G.n + G.edges.length) (hq : q < G.n + G.edges.length) (hpq : p ≠ q) :
    (∃ v < G.n, p ∈ protectedClause G v ∧ q ∉ protectedClause G v) ∨
    (∃ v < G.n, q ∈ protectedClause G v ∧ p ∉ protectedClause G v) := by
  have hmem_edge_lt : ∀ (v : Nat) (_hv : v < G.n) (j : Nat) (hj : j < G.edges.length),
      G.n + j ∈ protectedClause G v ↔ edgeIncident G.edges[j] v = true := by
    intro v hv j hj
    simp only [protectedClause, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨k, hk_mem, hk_eq⟩)
      · omega
      · have hkj : k = j := by omega
        subst hkj
        exact ((mem_incidentEdgeIdxs_iff G.edges v k).mp hk_mem).2
    · intro hinc
      exact Or.inr ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, hinc⟩, rfl⟩
  have hmem_sw_lt : ∀ (v w : Nat) (_hv : v < G.n) (_hw : w < G.n),
      w ∈ protectedClause G v ↔ w = v := by
    intro v w hv hw
    simp only [protectedClause, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨k, _, hk⟩); exact h; omega
    · intro h; exact Or.inl h
  by_cases hpn : p < G.n
  · by_cases hqn : q < G.n
    · left
      exact ⟨p, hpn, (hmem_sw_lt p p hpn hpn).mpr rfl,
             fun h => hpq ((hmem_sw_lt p q hpn hqn).mp h).symm⟩
    · -- `p < G.n`, `q = G.n + j`: edge `j` has two distinct endpoints, pick one `w ≠ p`!
      let j := q - G.n
      have hj : j < G.edges.length := by omega
      have hqj : q = G.n + j := by omega
      have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
      let w := if G.edges[j].1 = p then G.edges[j].2 else G.edges[j].1
      have hw : w < G.n := by unfold w; split; exact hlt.2.1; exact hlt.1
      have hwp : w ≠ p := by
        unfold w; split
        · next h => intro heq; exact hlt.2.2 (h.trans heq.symm)
        · next h => exact h
      have hinc : edgeIncident G.edges[j] w = true := by
        unfold w; rw [edgeIncident_iff]; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      right
      refine ⟨w, hw, ?_, fun h => hwp ((hmem_sw_lt w p hw hpn).mp h).symm⟩
      rw [hqj]; exact (hmem_edge_lt w hw j hj).mpr hinc
  · by_cases hqn : q < G.n
    · let j := p - G.n
      have hj : j < G.edges.length := by omega
      have hpj : p = G.n + j := by omega
      have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
      let w := if G.edges[j].1 = q then G.edges[j].2 else G.edges[j].1
      have hw : w < G.n := by unfold w; split; exact hlt.2.1; exact hlt.1
      have hwq : w ≠ q := by
        unfold w; split
        · next h => intro heq; exact hlt.2.2 (h.trans heq.symm)
        · next h => exact h
      have hinc : edgeIncident G.edges[j] w = true := by
        unfold w; rw [edgeIncident_iff]; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      left
      refine ⟨w, hw, ?_, fun h => hwq ((hmem_sw_lt w q hw hqn).mp h).symm⟩
      rw [hpj]; exact (hmem_edge_lt w hw j hj).mpr hinc
    · -- Both `p = G.n + j1` and `q = G.n + j2` are distinct edges!
      let j1 := p - G.n
      let j2 := q - G.n
      have hj1 : j1 < G.edges.length := by omega
      have hj2 : j2 < G.edges.length := by omega
      have hpj : p = G.n + j1 := by omega
      have hqj : q = G.n + j2 := by omega
      have hjne : j1 ≠ j2 := by omega
      have hlt1 := G.wf_lt G.edges[j1] (List.getElem_mem hj1)
      let u := G.edges[j1].1
      let v := G.edges[j1].2
      cases hu2 : edgeIncident G.edges[j2] u
      · left
        refine ⟨u, hlt1.1, ?_, ?_⟩
        · rw [hpj]; exact (hmem_edge_lt u hlt1.1 j1 hj1).mpr (by simp [edgeIncident, u])
        · rw [hqj, hmem_edge_lt u hlt1.1 j2 hj2, hu2]; simp
      · cases hv2 : edgeIncident G.edges[j2] v
        · left
          refine ⟨v, hlt1.2.1, ?_, ?_⟩
          · rw [hpj]; exact (hmem_edge_lt v hlt1.2.1 j1 hj1).mpr (by simp [edgeIncident, v])
          · rw [hqj, hmem_edge_lt v hlt1.2.1 j2 hj2, hv2]; simp
        · exact (edges_diff_endpoints hj1 hj2 hjne (by simp [edgeIncident, u]) (by simp [edgeIncident, v]) hu2 hv2 hlt1.2.2).elim

theorem protectedFn_restrict_true_dependsOn_of_clause_diff {G : FinGraph}
    {p q v : Nat} (hv : v < G.n) (hpv : p ∈ protectedClause G v) (hqv : q ∉ protectedClause G v) :
    DependsOn (restrictFn (protectedFn G) q true) p := by
  have hpq : p ≠ q := fun e => hqv (e ▸ hpv)
  let env : Nat → Bool := fun y => !(protectedClause G v).contains y
  refine ⟨env, ?_⟩
  simp only [restrictFn]
  have hf : protectedFn G (update (update env p false) q true) = false := by
    cases h : protectedFn G (update (update env p false) q true)
    · rfl
    · exfalso
      have hcl := (evalClause_protectedClause G v _).mpr ((protectedFn_iff G _).mp h v hv)
      rcases (evalClause_iff _ _).mp hcl with ⟨y, hyv, hy_t⟩
      have hyq : y ≠ q := fun e => hqv (e ▸ hyv)
      by_cases hyp : y = p
      · subst hyp; simp [update, hyq] at hy_t
      · simp [update, hyq, hyp, env, hyv] at hy_t
  have ht : protectedFn G (update (update env p true) q true) = true := by
    apply (protectedFn_iff G _).mpr
    intro w hw
    by_cases hwv : w = v
    · subst hwv
      apply (evalClause_protectedClause G w _).mp
      apply (evalClause_iff _ _).mpr
      exact ⟨p, hpv, by simp [update, hpq]⟩
    · left
      have hw_not_cl : w ∉ protectedClause G v := by
        simp only [protectedClause, List.mem_cons, List.mem_map]
        rintro (h | ⟨k, _, hk⟩); exact hwv h; omega
      by_cases hwq : w = q
      · simp [update, hwq]
      · by_cases hwp : w = p
        · simp [update, hwp]
        · simp [update, hwq, hwp, env, hw_not_cl]
  rw [hf, ht]; simp

/-- **Lemma P2 for Protected Graphs (`δ(G) ≥ 2`):**
    No two distinct variables `p, q` of `protectedFn G` have 3 identical 2-variable cofactors! -/
theorem protectedFn_no_three_equal {G : FinGraph}
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    {p q : Nat} (hp : p < G.n + G.edges.length) (hq : q < G.n + G.edges.length) (hpq : p ≠ q) :
    let f00 := restrictFn (restrictFn (protectedFn G) p false) q false
    let f01 := restrictFn (restrictFn (protectedFn G) p false) q true
    let f10 := restrictFn (restrictFn (protectedFn G) p true) q false
    let f11 := restrictFn (restrictFn (protectedFn G) p true) q true
    ¬ ((f00 = f01 ∧ f00 = f10) ∨ (f00 = f01 ∧ f00 = f11) ∨
       (f00 = f10 ∧ f00 = f11) ∨ (f01 = f10 ∧ f01 = f11)) := by
  intro f00 f01 f10 f11
  have h00_ne_10 : f00 ≠ f10 := by
    intro heq
    rcases protectedFn_restrict_false_dependsOn hdeg hp hq hpq with ⟨env, hne⟩
    apply hne
    have h1 := congrFun heq env
    simp only [f00, f10, restrictFn] at h1
    rw [update_comm env (Ne.symm hpq) false false, update_comm env (Ne.symm hpq) false true] at h1
    exact h1
  have h00_ne_01 : f00 ≠ f01 := by
    intro heq
    rcases protectedFn_restrict_false_dependsOn hdeg hq hp (Ne.symm hpq) with ⟨env, hne⟩
    apply hne
    have h1 := congrFun heq env
    simp only [f00, f01, restrictFn] at h1
    exact h1
  have hor_11 : f01 ≠ f11 ∨ f10 ≠ f11 := by
    rcases protectedFn_clause_diff_exists hp hq hpq with ⟨v, hv, hpv, hqv⟩ | ⟨v, hv, hqv, hpv⟩
    · left
      intro heq
      rcases protectedFn_restrict_true_dependsOn_of_clause_diff hv hpv hqv with ⟨env, hne⟩
      apply hne
      have h1 := congrFun heq env
      simp only [f01, f11, restrictFn] at h1
      rw [update_comm env (Ne.symm hpq) true false, update_comm env (Ne.symm hpq) true true] at h1
      exact h1
    · right
      intro heq
      rcases protectedFn_restrict_true_dependsOn_of_clause_diff hv hqv hpv with ⟨env, hne⟩
      apply hne
      have h1 := congrFun heq env
      simp only [f10, f11, restrictFn] at h1
      exact h1
  rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩)
  · exact h00_ne_01 h1
  · exact h00_ne_01 h1
  · exact h00_ne_10 h1
  · rcases hor_11 with h | h
    · exact h h2
    · exact h (h1.symm.trans h2)

/-- Helper: `protectedFn G` restricted at ANY single variable `v < G.n + |E|` to `false` or `true` is `NonConst` when `δ(G) ≥ 2`! -/
theorem protectedFn_restrict_nonConst {G : FinGraph}
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) (hn : 1 ≤ G.n)
    {x : Nat} (hx : x < G.n + G.edges.length) (a : Bool) :
    NonConst (restrictFn (protectedFn G) x a) := by
  -- Every graph with `1 ≤ G.n` and `δ(G) ≥ 2` has `G.n ≥ 3` (each vertex has `≥ 2` distinct neighbors!).
  have hge3 : 3 ≤ G.n := by
    have hd0 := hdeg 0 (by omega)
    have hnd := incidentEdgeIdxs_nodup G.edges 0
    cases hinc : incidentEdgeIdxs G.edges 0 with
    | nil => unfold FinGraph.deg at hd0; rw [hinc] at hd0; simp at hd0
    | cons j1 rest =>
      cases rest with
      | nil => unfold FinGraph.deg at hd0; rw [hinc] at hd0; simp at hd0
      | cons j2 _ =>
        rw [hinc, List.nodup_cons] at hnd
        have hjne : j1 ≠ j2 := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
        rcases (mem_incidentEdgeIdxs_iff G.edges 0 j1).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨h1, hi1⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges 0 j2).mp (by rw [hinc]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨h2, hi2⟩
        let v1 := if G.edges[j1].1 = 0 then G.edges[j1].2 else G.edges[j1].1
        let v2 := if G.edges[j2].1 = 0 then G.edges[j2].2 else G.edges[j2].1
        have hlt1 := G.wf_lt G.edges[j1] (List.getElem_mem h1)
        have hlt2 := G.wf_lt G.edges[j2] (List.getElem_mem h2)
        have hv1_lt : v1 < G.n := by unfold v1; split; exact hlt1.2.1; exact hlt1.1
        have hv2_lt : v2 < G.n := by unfold v2; split; exact hlt2.2.1; exact hlt2.1
        have hv1_ne0 : v1 ≠ 0 := by unfold v1; split; (intro h; exact hlt1.2.2 (by omega)); (intro h; exact ‹¬ G.edges[j1].1 = 0› h)
        have hv2_ne0 : v2 ≠ 0 := by unfold v2; split; (intro h; exact hlt2.2.2 (by omega)); (intro h; exact ‹¬ G.edges[j2].1 = 0› h)
        have hv1_inc : edgeIncident G.edges[j1] v1 = true := by unfold v1; rw [edgeIncident_iff]; split; exact Or.inr rfl; exact Or.inl rfl
        have hv2_inc : edgeIncident G.edges[j2] v2 = true := by unfold v2; rw [edgeIncident_iff]; split; exact Or.inr rfl; exact Or.inl rfl
        have hv12 : v1 ≠ v2 := fun heq =>
          edges_diff_endpoints h1 h2 hjne hi1 hv1_inc hi2 (heq ▸ hv2_inc) (Ne.symm hv1_ne0)
        omega
  -- Pick another variable `y ≠ x` with `y < G.n` (there are `≥ 3` switches!)
  let y := if x = 0 then 1 else 0
  have hy_lt : y < G.n := by unfold y; split <;> omega
  have hy_ne : y ≠ x := by unfold y; split <;> omega
  cases a with
  | false =>
    rcases protectedFn_restrict_false_dependsOn hdeg (show y < G.n + G.edges.length by omega) hx hy_ne with ⟨env, hne⟩
    exact ⟨update env y false, update env y true, hne⟩
  | true =>
    -- Since `G.n ≥ 3`, pick a vertex `v < G.n` whose clause does NOT contain `x` (switches appear in 1 clause, edges in 2)!
    have hex_v : ∃ v < G.n, x ∉ protectedClause G v := by
      by_cases hxn : x < G.n
      · refine ⟨y, hy_lt, ?_⟩
        simp only [protectedClause, List.mem_cons, List.mem_map]
        rintro (h | ⟨k, _, hk⟩); exact hy_ne h.symm; omega
      · let j := x - G.n
        have hj : j < G.edges.length := by omega
        let a1 := G.edges[j].1
        let a2 := G.edges[j].2
        have hex3 : ∃ v < G.n, v ≠ a1 ∧ v ≠ a2 := by
          by_cases h0 : 0 ≠ a1 ∧ 0 ≠ a2
          · exact ⟨0, by omega, h0.1, h0.2⟩
          · by_cases h1 : 1 ≠ a1 ∧ 1 ≠ a2
            · exact ⟨1, by omega, h1.1, h1.2⟩
            · exact ⟨2, by omega, by omega, by omega⟩
        rcases hex3 with ⟨v, hv, hv1, hv2⟩
        refine ⟨v, hv, ?_⟩
        simp only [protectedClause, List.mem_cons, List.mem_map]
        rintro (h | ⟨k, hk_mem, hk_eq⟩)
        · omega
        · have hkj : k = j := by omega
          subst hkj
          rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp hk_mem with ⟨_, hinc⟩
          rw [edgeIncident_iff] at hinc
          rcases hinc with h | h; exact hv1 h.symm; exact hv2 h.symm
    rcases hex_v with ⟨v, hv, hxv⟩
    rcases protectedFn_restrict_true_dependsOn_of_clause_diff hv (by simp [protectedClause] : v ∈ protectedClause G v) hxv with ⟨env, hne⟩
    exact ⟨update env v false, update env v true, hne⟩

/-! ## Section 6: Lemma P4, Hybrid Theorem 5/5B, Theorem 5 (`+1` Amplification) & Theorem 5B (`+2` Amplification) -/

/-- **Lemma P4 (Minimum-Circuit Fanout-2 First-Gate Elimination — One Polarity):**
    In a minimum circuit `C` with `|C| < N` and gate 0 on `(x, y)` with controlling value `a` for `x`,
    if `fo_C(x) ≥ 2`, `B(f|_{x = !a}) ≥ N - 3`, and `B(f|_{x = a}) ≥ N - 4`, contradiction! -/
theorem lemma_P4 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {N : Nat} (hsz : C.size < N) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y) {a : Bool}
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hctrl_x : (C.gate 0).ctrlOfWire (.var x) = a)
    (hfo2 : 2 ≤ fanout C (.var x))
    (hnc_c : NonConst (restrictFn f x a)) (hlb_c : FcLB (restrictFn f x a) (N - 4))
    (hnc_nc : NonConst (restrictFn f x (!a))) (hlb_nc : FcLB (restrictFn f x (!a)) (N - 3)) :
    False := by
  rcases gate0_fo2_second_gate hmin hsz hpos huse_x hctrl_x hfo2 hnc_nc hlb_nc
    with ⟨h, hh0, hh_lt, hfo_eq2, huse_h, hctrl_h, _⟩
  let σ := assign1 x a
  have hcg0 : constUnder C σ 0 = true :=
    constUnder_of_ctrl_var hmin.1 σ hpos huse_x (by simp [σ, assign1, hctrl_x])
  have hcgh : constUnder C σ h = true :=
    constUnder_of_ctrl_var hmin.1 σ hh_lt huse_h (by simp [σ, assign1, hctrl_h])
  have hsl0 : 1 ≤ slackUnder C σ 0 :=
    min_constUnder_slack_pos_assign1 hmin x a hpos (fun j hj => by omega)
  have hwc := master_wire_count_lb hmin σ
    (by rw [restrictPartial_assign1]; exact hnc_c)
    [x] (nodup_singleton x)
    (fun z hz => by simp at hz; subst hz; simp [σ, assign1])
    (by rw [restrictPartial_assign1]; exact hlb_c)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  have hfo0_pos := constUnder_fanout_pos hmin σ (by rw [restrictPartial_assign1]; exact hnc_c) hpos hcg0
  have hsum_fo0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then fanout C (.gate u) - 1 else 0) hpos
  simp only [hcg0, ite_true] at hsum_fo0
  have hsum_sl0 := sumNat_ge_of_elem
    (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hpos
  simp only [hcg0, ite_true] at hsum_sl0
  have hfo0_eq1 : fanout C (.gate 0) = 1 := by omega
  let S' : Nat → Bool := fun i => constUnder C σ i && !(i == 0)
  have hS'h : S' h = true := by
    have hh_ne0 : (h == 0) = false := beq_false_of_ne (Nat.ne_of_gt hh0)
    simp [S', hcgh, hh_ne0]
  rcases exists_min_true (countTrue_pos_of_true hh_lt hS'h) with ⟨m, hm_lt, hS'm, hmin_m⟩
  have hS'm_c : constUnder C σ m = true := (Bool.and_eq_true _ _).mp hS'm |>.1
  have hS'm_ne0 : m ≠ 0 := by
    have h1 := (Bool.and_eq_true _ _).mp hS'm |>.2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h1
    exact h1
  have hm0 : 0 < m := by omega
  have hslm_zero : slackUnder C σ m = 0 := by
    apply Classical.byContradiction
    intro hne
    have hslm : 1 ≤ slackUnder C σ m := by omega
    have htwo : ∀ n, 0 < n → m < n →
        (if constUnder C σ 0 then slackUnder C σ 0 else 0) +
        (if constUnder C σ m then slackUnder C σ m else 0) ≤
        sumNat (fun u => if constUnder C σ u then slackUnder C σ u else 0) n := by
      intro n; induction n with
      | zero => omega
      | succ t iht =>
        intro h0t hmt; simp only [sumNat]
        by_cases hteq : m = t
        · subst hteq
          have := sumNat_ge_of_elem (f := fun u => if constUnder C σ u then slackUnder C σ u else 0) hm0
          omega
        · have := iht (by omega) (by omega); omega
    have := htwo C.size hpos hm_lt
    simp only [hcg0, hS'm_c, ite_true] at this
    omega
  have ⟨hl_c, hr_c⟩ : wireConstUnder C σ (C.gate m).lhs.wire = true ∧
                      wireConstUnder C σ (C.gate m).rhs.wire = true := by
    unfold slackUnder inConst at hslm_zero
    cases hl : wireConstUnder C σ (C.gate m).lhs.wire <;>
    cases hr : wireConstUnder C σ (C.gate m).rhs.wire <;> simp_all
  have hmem : ∀ w : Wire α, w.lt m → wireConstUnder C σ w = true → (∀ c, w ≠ .const c) →
      w = .gate 0 ∨ w = .var x := by
    intro w hw hwc' hnc'
    cases w with
    | const c => exact (hnc' c rfl).elim
    | var z =>
      by_cases hzx : z = x
      · exact Or.inr (by rw [hzx])
      · simp [wireConstUnder, σ, assign1, hzx] at hwc'
    | gate j =>
      have hjm : j < m := hw
      simp only [wireConstUnder, Bool.and_eq_true, decide_eq_true_eq] at hwc'
      by_cases hj0 : j = 0
      · exact Or.inl (by rw [hj0])
      · have := hmin_m j hjm; simp [S', hwc'.2, hj0] at this
  have ⟨hl_lt, hr_lt⟩ := hmin.1.1 m hm_lt
  have hdis := min_distinct_inputs hmin hm_lt
  have hL := hmem _ hl_lt hl_c (fun c => min_no_const_lhs hmin hm_lt c)
  have hR := hmem _ hr_lt hr_c (fun c => min_no_const_rhs hmin hm_lt c)
  have hm_wires : ((C.gate m).lhs.wire = .gate 0 ∧ (C.gate m).rhs.wire = .var x) ∨
                  ((C.gate m).lhs.wire = .var x ∧ (C.gate m).rhs.wire = .gate 0) := by
    rcases hL with h1 | h1 <;> rcases hR with h2 | h2
    · exact (hdis (by rw [h1, h2])).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (hdis (by rw [h1, h2])).elim
  have h0_wires : ((C.gate 0).lhs.wire = .var x ∧ (C.gate 0).rhs.wire = .var y) ∨
                  ((C.gate 0).lhs.wire = .var y ∧ (C.gate 0).rhs.wire = .var x) := by
    rcases huse_x with hx1 | hx2 <;> rcases huse_y with hy1 | hy2
    · exact (hxy (Wire.var.inj (hx1.symm.trans hy1))).elim
    · exact Or.inl ⟨hx1, hy2⟩
    · exact Or.inr ⟨hy1, hx2⟩
    · exact (hxy (Wire.var.inj (hx2.symm.trans hy2))).elim
  have huse_0m : (C.gate m).usesWire (.gate 0) := by
    rcases hm_wires with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hno_out0 : C.out.wire ≠ .gate 0 :=
    constUnder_not_out hmin.2.1 σ (by rw [restrictPartial_assign1]; exact hnc_c) hcg0
  have honly_0 : ∀ k < C.size, k ≠ m → ¬ (C.gate k).usesWire (.gate 0) :=
    fun k hk hkm hu => hkm (unique_consumer_of_fanout_le_one (by omega) hk hm_lt hu huse_0m)
  exact min_two_var_collapse hmin hm0 hm_lt hno_out0 honly_0 h0_wires hm_wires

/-- **Lemma P4 (Polarity-Agnostic Form):**
    If `fo_C(x) ≥ 2` at gate 0, and BOTH `f|_{x=0}, f|_{x=1}` are non-constant with
    `{B(f|_{x=0}), B(f|_{x=1})} ≥ {N - 3, N - 4}` (in either order), contradiction! -/
theorem lemma_P4_both {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {N : Nat} (hsz : C.size < N) (hpos : 0 < C.size)
    {x y : α} (hxy : x ≠ y)
    (huse_x : (C.gate 0).usesWire (.var x)) (huse_y : (C.gate 0).usesWire (.var y))
    (hfo2 : 2 ≤ fanout C (.var x))
    (hnc0 : NonConst (restrictFn f x false)) (hnc1 : NonConst (restrictFn f x true))
    (hpair : (FcLB (restrictFn f x false) (N - 3) ∧ FcLB (restrictFn f x true) (N - 4)) ∨
             (FcLB (restrictFn f x true) (N - 3) ∧ FcLB (restrictFn f x false) (N - 4))) :
    False := by
  cases ha : (C.gate 0).ctrlOfWire (.var x) with
  | false =>
    rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hle := lemma_P3 hmin hpos huse_x ha hfo2 hnc0 h0
      omega
    · exact lemma_P4 hmin hsz hpos hxy huse_x huse_y ha hfo2 hnc0 h0 hnc1 h1
  | true =>
    rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact lemma_P4 hmin hsz hpos hxy huse_x huse_y ha hfo2 hnc1 h1 hnc0 h0
    · have hle := lemma_P3 hmin hpos huse_x ha hfo2 hnc1 h1
      omega

/-- Helper: a single variable with `B(f|_{v = b}) ≥ N - 2` cannot have `fo_C(v) ≥ 2` when `|C| < N`! -/
theorem no_fo2_of_restrict_N_sub_2 {α : Type} [DecidableEq α] {C : Circuit α} {f : BoolFn α}
    (hmin : IsMinCircuit C f) {N : Nat} (hsz : C.size < N) {v : α} {b : Bool}
    (hnc : NonConst (restrictFn f v b)) (hlb : FcLB (restrictFn f v b) (N - 2)) :
    ¬ (2 ≤ fanout C (.var v)) := by
  intro hfo2
  have hwc := master_wire_count_lb hmin (assign1 v b)
    (by rw [restrictPartial_assign1]; exact hnc)
    [v] (nodup_singleton v)
    (fun z hz => by simp at hz; subst hz; simp [assign1])
    (by rw [restrictPartial_assign1]; exact hlb)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hwc
  omega

/-- **Master Hybrid Theorem 5 / 5B (`+1` & `+2` Amplification Unification):**
    For any `FinGraph G` with `|V| ≥ 1`, `δ(G) ≥ 2`, and target `N`:
    - If every edge `j` has `B(f_{G^+}|_{e_j = 0}) ≥ N - 2` (or `B(f_{(G - e_j)^+}) ≥ N - 2`), AND
    - Every switch `u` satisfies EITHER `B(f_{G^+}|_{x_u = 0}) ≥ N - 2` OR `B(f_{G^+}|_{x_u = 1}) ≥ N - 2`
      OR (`B(f_{G^+}|_{x_u = 0}) ≥ N - 3 ∧ B(f_{G^+}|_{x_u = 1}) ≥ N - 4`),
    then **`FcLB (protectedFn G) N`**! -/
theorem theorem_5_hybrid {G : FinGraph} {N : Nat}
    (hn : 1 ≤ G.n) (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    (hedge : ∀ j < G.edges.length, FcLB (protectedFn (G.deleteEdge j)) (N - 2))
    (hswitch : ∀ u < G.n,
      FcLB (restrictFn (protectedFn G) u false) (N - 2) ∨
      FcLB (restrictFn (protectedFn G) u true) (N - 2) ∨
      (FcLB (restrictFn (protectedFn G) u false) (N - 3) ∧
       FcLB (restrictFn (protectedFn G) u true) (N - 4))) :
    FcLB (protectedFn G) N := by
  apply Classical.byContradiction
  intro hnot
  rcases exists_min_circuit hnot with ⟨C, hmin, hsz⟩
  have hpos : 0 < C.size := by
    cases hC : C.size with
    | zero =>
      exfalso
      -- A 0-gate circuit depends on at most 1 variable, whereas `protectedFn G` has `≥ 2` essential vars!
      have hd0 := protectedFn_dependsOn_switch (G := G) (v := 0) (by omega)
      have hge3 : 2 ≤ G.n := by
        have hd := hdeg 0 (by omega)
        cases hinc : incidentEdgeIdxs G.edges 0 with
        | nil => unfold FinGraph.deg at hd; rw [hinc] at hd; simp at hd
        | cons j _ =>
          rcases (mem_incidentEdgeIdxs_iff G.edges 0 j).mp (by rw [hinc]; exact List.mem_cons_self ..) with ⟨hj, _⟩
          have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
          omega
      have hd1 := protectedFn_dependsOn_switch (G := G) (v := 1) (by omega)
      have hno_g : ∀ y, ∀ i < C.size, ¬ (C.gate i).usesWire (.var y) := fun _ i hi => by omega
      cases ho : C.out.wire with
      | const _ =>
        exact not_dependsOn_of_not_used hmin.1 (hno_g 0) (by rw [ho]; simp) (by rw [hmin.2.1]; exact hd0)
      | gate j =>
        have hwf2 := hmin.1.2; rw [ho, hC] at hwf2; exact Nat.not_lt_zero j hwf2
      | var z =>
        by_cases hz : z = 0
        · subst hz
          exact not_dependsOn_of_not_used hmin.1 (hno_g 1) (by rw [ho]; simp) (by rw [hmin.2.1]; exact hd1)
        · exact not_dependsOn_of_not_used hmin.1 (hno_g 0) (by rw [ho]; intro h; exact hz (Wire.var.inj h))
            (by rw [hmin.2.1]; exact hd0)
    | succ _ => omega
  rcases min_gate0_vars hmin hpos with ⟨p, q, hpq, hlp, hrq⟩
  have hp_ess : DependsOn (protectedFn G) p := min_var_in_gate_essential hmin hpos (Or.inl hlp)
  have hq_ess : DependsOn (protectedFn G) q := min_var_in_gate_essential hmin hpos (Or.inr hrq)
  have hp_lt : p < G.n + G.edges.length := Classical.byContradiction fun hge =>
    protectedFn_not_dependsOn_ge G (by omega) hp_ess
  have hq_lt : q < G.n + G.edges.length := Classical.byContradiction fun hge =>
    protectedFn_not_dependsOn_ge G (by omega) hq_ess
  have hno3 := protectedFn_no_three_equal hdeg hp_lt hq_lt hpq
  have hno3' : ∀ a b : Bool,
      ¬ (restrictFn (restrictFn (protectedFn G) p a) q false =
         restrictFn (restrictFn (protectedFn G) p a) q true ∧
         restrictFn (restrictFn (protectedFn G) p a) q b =
         restrictFn (restrictFn (protectedFn G) p (!a)) q b) := by
    intro a b ⟨h1, h2⟩
    apply hno3
    cases a <;> cases b <;> simp at h1 h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h1.trans h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2.symm, h2.symm.trans h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2.symm.trans h1.symm, h2.symm⟩))
  have hfo := lemma_P2_general hmin hpos hpq (Or.inl hlp) (Or.inr hrq) hno3'
  have hkill_var : ∀ x y : Nat, x ≠ y → x < G.n + G.edges.length →
      (C.gate 0).usesWire (.var x) → (C.gate 0).usesWire (.var y) →
      2 ≤ fanout C (.var x) → False := by
    intro x y hxy hx_lt hux huy hfo2
    by_cases hxn : x < G.n
    · rcases hswitch x hxn with h0 | h1 | ⟨h0, h1⟩
      · exact no_fo2_of_restrict_N_sub_2 hmin hsz (protectedFn_restrict_nonConst hdeg hn hx_lt false) h0 hfo2
      · exact no_fo2_of_restrict_N_sub_2 hmin hsz (protectedFn_restrict_nonConst hdeg hn hx_lt true) h1 hfo2
      · exact lemma_P4_both hmin hsz hpos hxy hux huy hfo2
          (protectedFn_restrict_nonConst hdeg hn hx_lt false)
          (protectedFn_restrict_nonConst hdeg hn hx_lt true) (Or.inl ⟨h0, h1⟩)
    · let j := x - G.n
      have hj : j < G.edges.length := by omega
      have hxj : x = G.n + j := by omega
      rw [hxj] at hfo2 hx_lt
      have hlb_e := fcLB_restrict_edge_false_of_deleteEdge hj (hedge j hj)
      exact no_fo2_of_restrict_N_sub_2 hmin hsz (protectedFn_restrict_nonConst hdeg hn hx_lt false) hlb_e hfo2
  rcases hfo with hfop | hfoq
  · exact hkill_var p q hpq hp_lt (Or.inl hlp) (Or.inr hrq) hfop
  · exact hkill_var q p (Ne.symm hpq) hq_lt (Or.inr hrq) (Or.inl hlp) hfoq

/-- **Theorem 5 (`+1` Amplification Metatheorem, Full `FC`):**
    If `|V| ≥ 1`, `δ(G) ≥ 2`, `B(f_{(G - e)^+}) ≥ N - 2` for every edge `e`, and
    `B(COVER(G)) ≥ k` with `N - 2 ≤ k + (|V| - 1)` (i.e. `k ≥ 2|E| - 2 - ν(G)` when `N = Φ(G)`),
    then `FcLB (protectedFn G) N`! -/
theorem theorem_5_amplification {G : FinGraph} {N k : Nat}
    (hn : 1 ≤ G.n) (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    (hedge : ∀ j < G.edges.length, FcLB (protectedFn (G.deleteEdge j)) (N - 2))
    (hcover : FcLB (coverFn G) k)
    (hk : N - 2 ≤ k + (G.n - 1)) :
    FcLB (protectedFn G) N := by
  apply theorem_5_hybrid hn hdeg hedge
  intro u hu
  left
  exact fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg hu hcover) hk

/-- **Theorem 5B (`+2` Amplification Metatheorem via Lemma P4, Full `FC`):**
    If `|V| ≥ 1`, `δ(G) ≥ 2`, `B(f_{(G - e)^+}) ≥ N - 2` for every edge `e`,
    `B(COVER(G)) ≥ k` with `N - 3 ≤ k + (|V| - 1)`, AND
    for every vertex `u`, `B(f_{(G - u)^+}) ≥ ku` with `N - 4 ≤ ku + deg_G(u)`,
    then `FcLB (protectedFn G) N`! -/
theorem theorem_5B_amplification {G : FinGraph} {N k : Nat}
    (hn : 1 ≤ G.n) (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    (hedge : ∀ j < G.edges.length, FcLB (protectedFn (G.deleteEdge j)) (N - 2))
    (hcover : FcLB (coverFn G) k)
    (hk : N - 3 ≤ k + (G.n - 1))
    (hvert : ∀ (u : Nat) (hu : u < G.n), ∃ ku, FcLB (protectedFn (G.deleteVertex u hu)) ku ∧ N - 4 ≤ ku + G.deg u) :
    FcLB (protectedFn G) N := by
  apply theorem_5_hybrid hn hdeg hedge
  intro u hu
  right; right
  rcases hvert u hu with ⟨ku, hlb_u, hku⟩
  exact ⟨fcLB_mono (fcLB_restrict_switch_false_of_cover hdeg hu hcover) hk,
         fcLB_mono (fcLB_restrict_switch_true_of_deleteVertex hu hlb_u) hku⟩

end FcKernel

