/-
  FcKernel/T78910_PinOps.lean
  Universal Pinned Graph Operations for Theorems 8 and 9:
  1. `pinSwitches_nonConst_of_valid` & `pinSwitches_not_dependsOn_ge`.
  2. `restrict_edge_false_pin_var_equiv`, `fcLB_restrict_edge_false_pin`.
  3. `deleteVertex_adj_iff`, `deleteVertex_deg_eq_of_not_adj`, `deleteVertex_deg_add_one_of_adj`,
     `validPinnedSet_deleteVertex_unpin`.
  4. **Universal Unpinning Switch-True Theorem** (`fcLB_restrict_switch_true_pin_unpin` and
     `fcLB_restrict_switch_true_pin_unpin_of_leaf`): setting `x_u = true` in `pinSwitches (protectedFn G) S`
     unpins all neighbors of `u` in `S` (automatically removing them from `S_del`) and eliminates all
     non-`S` incident edges of `u` via `PIN_1`, yielding `B_del + (G.deg u - k)` with ZERO case splits!
  5. `fcLB_restrict_leaf_switch_true_pin` (`x_w = true` at leaf `w` of `i ∈ S`) and
     `fcLB_restrict_leaf_edge_true_pin` (`b_i = true` at leaf edge `(i, w)` of `i ∈ S`).
  6. **Universal Disjoint Component Split** (`disjoint_split_phi_and_equiv`): splits any
     adjacency-closed `V1 ⊂ [0, G.n)` into `G1 ⊔ G2` with `G1.phi + G2.phi + 1 = G.phi`, valid `S1, S2`,
     and exact `conj (shiftFn (G2, S2) M1) (G1, S1)` variable equivalence!
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.Theorem7

namespace FcKernel

open Classical

/-! ## Section 0: Polymorphic List Indexing Helpers -/

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact (hnd.1 (heq ▸ List.getElem_mem (by simp at hj; omega))).elim
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact (hnd.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega))).elim
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

def findPosPoly {α : Type} [DecidableEq α] : List α → Nat → α → Nat
  | [], idx, _ => idx
  | a :: rest, idx, x => if a = x then idx else findPosPoly rest (idx + 1) x

theorem findPosPoly_get {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) :
    ∀ (idx i : Nat) (hi : i < l.length), findPosPoly l idx (l[i]'hi) = idx + i := by
  induction l with
  | nil => intro _ _ hi; simp at hi
  | cons a r ih =>
    intro idx i hi; rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [findPosPoly]
    | succ i' =>
      have hi' : i' < r.length := by simp at hi; omega
      have hne : a ≠ r[i']'hi' := fun e => hnd.1 (e ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, findPosPoly, hne, ite_false]
      rw [ih hnd.2 (idx + 1) i' hi']; omega

theorem findPosPoly_get_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x : α} (hx : x ∈ l) : ∃ (h : findPosPoly l 0 x < l.length), l[findPosPoly l 0 x]'h = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hp := findPosPoly_get hnd 0 i hi
  exact ⟨by omega, by congr 1; omega⟩

theorem findPosPoly_inj {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hfp : findPosPoly l 0 a = findPosPoly l 0 b) : a = b := by
  rcases List.getElem_of_mem ha with ⟨ia, hia, rfl⟩
  rcases List.getElem_of_mem hb with ⟨ib, hib, rfl⟩
  have h1 := findPosPoly_get hnd 0 ia hia
  have h2 := findPosPoly_get hnd 0 ib hib
  have : ia = ib := by omega
  congr 1

/-! ## Section 1: Basic Pinned Function Properties & Edge Deletion -/

theorem pinSwitches_not_dependsOn_ge (G : FinGraph) {S : List Nat}
    (hS_lt : ∀ v ∈ S, v < G.n) {x : Nat} (hx : G.n + G.edges.length ≤ x) :
    ¬ DependsOn (pinSwitches (protectedFn G) S) x := by
  rintro ⟨env, hne⟩; apply hne
  simp only [pinSwitches_eval]
  apply Bool.eq_iff_iff.mpr; rw [protectedFn_iff, protectedFn_iff]
  have hnotS : x ∉ S := fun hm => by have := hS_lt x hm; omega
  constructor <;> intro hc v hv
  · rcases hc v hv with h1 | ⟨j, hj, hinc, h2⟩
    · left; by_cases hvS : v ∈ S <;> simp [hvS, update, show v ≠ x by omega] at h1 ⊢; exact h1
    · right; refine ⟨j, hj, hinc, ?_⟩
      have hjnotS : G.n + j ∉ S := fun hm => by have := hS_lt _ hm; omega
      simp [hjnotS, update, show G.n + j ≠ x by omega] at h2 ⊢; exact h2
  · rcases hc v hv with h1 | ⟨j, hj, hinc, h2⟩
    · left; by_cases hvS : v ∈ S <;> simp [hvS, update, show v ≠ x by omega] at h1 ⊢; exact h1
    · right; refine ⟨j, hj, hinc, ?_⟩
      have hjnotS : G.n + j ∉ S := fun hm => by have := hS_lt _ hm; omega
      simp [hjnotS, update, show G.n + j ≠ x by omega] at h2 ⊢; exact h2

/-- Any `1 ≤ G.n` with `ValidPinnedSet G S` has non-constant `pinSwitches (protectedFn G) S`. -/
theorem pinSwitches_nonConst_of_valid {G : FinGraph} (hn : 1 ≤ G.n)
    {S : List Nat} (hS : ValidPinnedSet G S) :
    NonConst (pinSwitches (protectedFn G) S) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  simp only [pinSwitches_eval]
  have hf : protectedFn G (fun y => if y ∈ S then false else false) = false := by
    cases hc : protectedFn G (fun y => if y ∈ S then false else false)
    · rfl
    · exfalso
      rcases (protectedFn_iff G _).mp hc 0 (by omega) with h1 | ⟨_, _, _, h2⟩
      · split at h1 <;> cases h1
      · split at h2 <;> cases h2
  have ht : protectedFn G (fun y => if y ∈ S then false else true) = true := by
    apply (protectedFn_iff G _).mpr
    intro v hv
    by_cases hvS : v ∈ S
    · rcases exists_edge_incident_of_deg_pos G v (by have := (hS.2 v hvS).2.1; omega) with ⟨j, hj, hinc⟩
      exact Or.inr ⟨j, hj, hinc, by simp [show G.n + j ∉ S from fun hm => by have := (hS.2 _ hm).1; omega]⟩
    · exact Or.inl (by simp [hvS])
  rw [hf, ht]; simp

/-- Deleting edge `j` from `G` gives exact variable equivalence for `pinSwitches (protectedFn G) S`. -/
theorem restrict_edge_false_pin_var_equiv {G : FinGraph} {j : Nat} (hj : j < G.edges.length)
    {S : List Nat} (hS_lt : ∀ v ∈ S, v < G.n) :
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (pinSwitches (protectedFn G) S) (G.n + j) false (fun y => env (φ y)) =
      pinSwitches (protectedFn (G.deleteEdge j)) S env := by
  let φ : Nat → Nat := fun y => if y < G.n + j then y else y - 1
  refine ⟨φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn, pinSwitches_eval]
  rw [protectedFn_iff, protectedFn_iff]
  have hlen : (G.deleteEdge j).edges.length + 1 = G.edges.length := removeAt_length G.edges j hj
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  constructor
  · intro h v hv
    have hvG : v < G.n := hv
    rcases h v hvG with hsw | ⟨i, hi, hinc, henv⟩
    · left
      by_cases hvS : v ∈ S
      · simp [hvS] at hsw
      · simp only [hvS, ite_false, update, show v ≠ G.n + j by omega, φ, show v < G.n + j by omega, ite_true] at hsw ⊢
        exact hsw
    · by_cases hij : i = j
      · subst hij; simp [hge_notS (G.n + i) (by omega), update] at henv
      · right
        by_cases hlt : i < j
        · have hi' : i < (G.deleteEdge j).edges.length := by omega
          have heq := removeAt_getElem_lt G.edges j i hi' hi hlt
          refine ⟨i, hi', heq.symm ▸ hinc, ?_⟩
          simp only [FinGraph.deleteEdge, hge_notS (G.n + i) (by omega), ite_false, update,
                     show G.n + i ≠ G.n + j by omega, φ, show G.n + i < G.n + j by omega, ite_true] at henv ⊢
          exact henv
        · have hi' : i - 1 < (G.deleteEdge j).edges.length := by omega
          have heq : (removeAt G.edges j)[i - 1]'hi' = G.edges[i]'hi := by
            have := removeAt_getElem_ge G.edges j (i - 1) hi' (by omega) (by omega)
            have hidx : i - 1 + 1 = i := by omega
            simpa [hidx] using this
          refine ⟨i - 1, hi', heq.symm ▸ hinc, ?_⟩
          have hnot : ¬ (G.n + i < G.n + j) := by omega
          have hsub : G.n + i - 1 = G.n + (i - 1) := by omega
          simp only [FinGraph.deleteEdge, hge_notS (G.n + i) (by omega), hge_notS (G.n + (i - 1)) (by omega), ite_false,
                     update, show G.n + i ≠ G.n + j by omega, φ, hnot, hsub] at henv ⊢
          exact henv
  · intro h v hv
    have hv' : v < (G.deleteEdge j).n := hv
    rcases h v hv' with hsw | ⟨i, hi, hinc, henv⟩
    · left
      by_cases hvS : v ∈ S
      · simp [hvS] at hsw
      · simp [hvS, update, show v ≠ G.n + j by omega, φ, show v < G.n + j by omega] at hsw ⊢
        exact hsw
    · right
      have henv' : env (G.n + i) = true := by simpa [FinGraph.deleteEdge, hge_notS (G.n + i) (by omega)] using henv
      by_cases hij : i < j
      · have hiG : i < G.edges.length := by omega
        have heq := removeAt_getElem_lt G.edges j i hi hiG hij
        refine ⟨i, hiG, heq ▸ hinc, ?_⟩
        simp [hge_notS (G.n + i) (by omega), update, show i ≠ j by omega, φ, show G.n + i < G.n + j by omega, henv']
      · have hiG : i + 1 < G.edges.length := by omega
        have heq := removeAt_getElem_ge G.edges j i hi hiG (by omega)
        refine ⟨i + 1, hiG, heq ▸ hinc, ?_⟩
        have hnot : ¬ (G.n + (i + 1) < G.n + j) := by omega
        have hsub : G.n + (i + 1) - 1 = G.n + i := by omega
        simp [hge_notS (G.n + (i + 1)) (by omega), update, show i + 1 ≠ j by omega, φ, hnot, hsub, henv']

theorem fcLB_restrict_edge_false_pin {G : FinGraph} {j B : Nat} (hj : j < G.edges.length)
    {S : List Nat} (hS_lt : ∀ v ∈ S, v < G.n)
    (hlb : FcLB (pinSwitches (protectedFn (G.deleteEdge j)) S) B) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S) (G.n + j) false) B := by
  rcases restrict_edge_false_pin_var_equiv hj hS_lt with ⟨φ, hφ⟩
  exact fcLB_of_var_equiv φ hlb hφ

theorem nonConst_restrict_edge_false_pin {G : FinGraph} {j : Nat} (hj : j < G.edges.length)
    {S : List Nat} (hS_lt : ∀ v ∈ S, v < G.n)
    (hnc : NonConst (pinSwitches (protectedFn (G.deleteEdge j)) S)) :
    NonConst (restrictFn (pinSwitches (protectedFn G) S) (G.n + j) false) := by
  rcases restrict_edge_false_pin_var_equiv hj hS_lt with ⟨φ, hφ⟩
  exact nonConst_of_var_equiv φ hnc hφ

/-- Helper: `deleteEdge` preserves adjacency except removing edge `j`. -/
theorem deleteEdge_adj_iff {G : FinGraph} {j : Nat} (hj : j < G.edges.length) (a b : Nat) :
    (G.deleteEdge j).adj a b ↔
      G.adj a b ∧ (G.edges[j]'hj ≠ (a, b) ∧ G.edges[j]'hj ≠ (b, a)) := by
  have hmem_rem : ∀ e, e ∈ removeAt G.edges j ↔ e ∈ G.edges ∧ e ≠ G.edges[j]'hj := by
    intro e; constructor
    · intro hm
      refine ⟨mem_removeAt_imp G.edges j e hm, ?_⟩
      intro heq; subst heq
      have hnd := G.wf_nodup
      rcases List.getElem_of_mem hm with ⟨i, hi, hget⟩
      have hlen := removeAt_length G.edges j hj
      by_cases hlt : i < j
      · have h1 := removeAt_getElem_lt G.edges j i hi (by omega) hlt
        rw [hget] at h1
        have := nodup_getElem_inj hnd (by omega) hj h1.symm
        omega
      · have h1 := removeAt_getElem_ge G.edges j i hi (by omega) (by omega)
        rw [hget] at h1
        have := nodup_getElem_inj hnd (by omega) hj h1.symm
        omega
    · rintro ⟨hm, hne⟩
      rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
      have hij : i ≠ j := fun e => hne (by congr 1)
      have hlen := removeAt_length G.edges j hj
      by_cases hlt : i < j
      · have hi' : i < (removeAt G.edges j).length := by omega
        rw [← removeAt_getElem_lt G.edges j i hi' hi hlt]
        exact List.getElem_mem hi'
      · have hi' : i - 1 < (removeAt G.edges j).length := by omega
        have h1 := removeAt_getElem_ge G.edges j (i - 1) hi' (by omega) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        have h2 : (removeAt G.edges j)[i - 1]'hi' = G.edges[i]'hi := by simpa [hidx] using h1
        rw [← h2]; exact List.getElem_mem hi'
  simp only [FinGraph.adj, FinGraph.deleteEdge, hmem_rem]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨Or.inl h1, Ne.symm h2, fun heq => G.wf_no_rev (a, b) h1 (heq ▸ List.getElem_mem hj)⟩
    · refine ⟨Or.inr h1, fun heq => G.wf_no_rev (b, a) h1 (heq ▸ List.getElem_mem hj), Ne.symm h2⟩
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact Or.inl ⟨h1, Ne.symm h2⟩
    · exact Or.inr ⟨h1, Ne.symm h3⟩

/-- Helper: deleting edge `j` reduces degrees of its two endpoints by 1 and leaves all other degrees unchanged. -/
theorem deleteEdge_deg_eq {G : FinGraph} {j : Nat} (hj : j < G.edges.length) (v : Nat) :
    (G.deleteEdge j).deg v + (if edgeIncident (G.edges[j]'hj) v then 1 else 0) = G.deg v := by
  have haux : ∀ (es : List (Nat × Nat)) (k : Nat) (hk : k < es.length),
      (es.filter (fun e => edgeIncident e v)).length =
      ((removeAt es k).filter (fun e => edgeIncident e v)).length +
        (if edgeIncident (es[k]'hk) v then 1 else 0) := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons a rest ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [removeAt, List.filter_cons, List.getElem_cons_zero]
        by_cases h : edgeIncident a v = true <;> simp [h]
      | succ k' =>
        simp only [removeAt, List.filter_cons, List.getElem_cons_succ]
        have hrec := ih k' (by simp at hk; omega)
        by_cases h : edgeIncident a v = true <;> simp [h, hrec] <;> omega
  have hdeg_filt : ∀ (es : List (Nat × Nat)), (incidentEdgeIdxs es v).length = (es.filter (fun e => edgeIncident e v)).length := by
    intro es
    have haux2 : ∀ (l : List (Nat × Nat)) (idx : Nat),
        (incidentEdgeIdxsAux l idx v).length = (l.filter (fun e => edgeIncident e v)).length := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a r ih =>
        intro idx; simp only [incidentEdgeIdxsAux, List.filter_cons]
        cases edgeIncident a v <;> simp [ih]
    exact haux2 es 0
  unfold FinGraph.deg; simp only [FinGraph.deleteEdge]
  rw [hdeg_filt, hdeg_filt, haux G.edges j hj]

/-! ## Section 2: `deleteVertex` Adjacency, Degree, and Unpinning Valid Pinned Sets -/

theorem deleteVertex_adj_iff {G : FinGraph} {u : Nat} (hu : u < G.n) (a b : Nat) :
    (G.deleteVertex u hu).adj a b ↔
      a < G.n - 1 ∧ b < G.n - 1 ∧ G.adj (shiftUpVert u a) (shiftUpVert u b) := by
  simp only [FinGraph.adj, FinGraph.deleteVertex, deleteVertexEdges, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨e, ⟨he, hnu⟩, hpair⟩ | ⟨e, ⟨he, hnu⟩, hpair⟩)
    · have ⟨hlt1, hlt2, _⟩ := G.wf_lt e he
      have h1 : e.1 ≠ u := fun h => by simp [edgeIncident, h] at hnu
      have h2 : e.2 ≠ u := fun h => by simp [edgeIncident, h] at hnu
      have ha : shiftDownVert u e.1 = a := congrArg Prod.fst hpair
      have hb : shiftDownVert u e.2 = b := congrArg Prod.snd hpair
      have ha_lt : a < G.n - 1 := by rw [← ha]; unfold shiftDownVert; split <;> omega
      have hb_lt : b < G.n - 1 := by rw [← hb]; unfold shiftDownVert; split <;> omega
      have hsu1 : shiftUpVert u a = e.1 := by rw [← ha]; exact shiftUpVert_shiftDownVert h1
      have hsu2 : shiftUpVert u b = e.2 := by rw [← hb]; exact shiftUpVert_shiftDownVert h2
      rw [hsu1, hsu2]; exact ⟨ha_lt, hb_lt, Or.inl (by exact he)⟩
    · have ⟨hlt1, hlt2, _⟩ := G.wf_lt e he
      have h1 : e.1 ≠ u := fun h => by simp [edgeIncident, h] at hnu
      have h2 : e.2 ≠ u := fun h => by simp [edgeIncident, h] at hnu
      have hb : shiftDownVert u e.1 = b := congrArg Prod.fst hpair
      have ha : shiftDownVert u e.2 = a := congrArg Prod.snd hpair
      have ha_lt : a < G.n - 1 := by rw [← ha]; unfold shiftDownVert; split <;> omega
      have hb_lt : b < G.n - 1 := by rw [← hb]; unfold shiftDownVert; split <;> omega
      have hsu1 : shiftUpVert u b = e.1 := by rw [← hb]; exact shiftUpVert_shiftDownVert h1
      have hsu2 : shiftUpVert u a = e.2 := by rw [← ha]; exact shiftUpVert_shiftDownVert h2
      rw [hsu1, hsu2]; exact ⟨ha_lt, hb_lt, Or.inr (by exact he)⟩
  · rintro ⟨ha, hb, h1 | h2⟩
    · left
      refine ⟨(shiftUpVert u a, shiftUpVert u b), ⟨h1, ?_⟩, ?_⟩
      · simp [edgeIncident, shiftUpVert_ne u a, shiftUpVert_ne u b]
      · simp [shiftDownVert_shiftUpVert]
    · right
      refine ⟨(shiftUpVert u b, shiftUpVert u a), ⟨h2, ?_⟩, ?_⟩
      · simp [edgeIncident, shiftUpVert_ne u a, shiftUpVert_ne u b]
      · simp [shiftDownVert_shiftUpVert]

theorem deleteVertex_deg_eq {G : FinGraph} {u v : Nat} (hu : u < G.n) (hv : v < G.n) (hvu : v ≠ u) :
    (G.deleteVertex u hu).deg (shiftDownVert u v) + (if G.adj u v then 1 else 0) = G.deg v := by
  let H := G.deleteVertex u hu
  rw [deg_eq_neighbors_length H (shiftDownVert u v), deg_eq_neighbors_length G v]
  let f := fun k => shiftUpVert u k
  have hmap_nd : ((H.neighbors (shiftDownVert u v)).map f).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (L.map f).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq : b = a := by
          have := congrArg (shiftDownVert u) hba
          rw [shiftDownVert_shiftUpVert, shiftDownVert_shiftUpVert] at this; exact this
        exact hnd.1 (heq ▸ hb)
    exact haux _ (neighbors_nodup H (shiftDownVert u v))
  have hiff : ∀ w, w ∈ (H.neighbors (shiftDownVert u v)).map f ↔ w ∈ (G.neighbors v).erase u := by
    intro w
    rw [List.mem_map, mem_erase_iff_of_nodup _ u w (neighbors_nodup G v), mem_neighbors_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hadjH := (mem_neighbors_iff H (shiftDownVert u v) k).mp hk
      have hadjG := (deleteVertex_adj_iff hu _ _).mp hadjH
      rw [shiftUpVert_shiftDownVert hvu] at hadjG
      exact ⟨hadjG.2.2, shiftUpVert_ne u k⟩
    · rintro ⟨hvw, hwu⟩
      have hw_lt := (adj_lt hvw).2
      refine ⟨shiftDownVert u w, ?_, shiftUpVert_shiftDownVert hwu⟩
      rw [mem_neighbors_iff]
      apply (deleteVertex_adj_iff hu _ _).mpr
      refine ⟨shiftDownVert_lt hu hv hvu, shiftDownVert_lt hu hw_lt hwu, ?_⟩
      rw [shiftUpVert_shiftDownVert hvu, shiftUpVert_shiftDownVert hwu]; exact hvw
  have hnd_er : ((G.neighbors v).erase u).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (L.erase u).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        by_cases hau : a = u
        · subst hau; simp [hnd.2]
        · simp only [List.erase, beq_false_of_ne hau, List.nodup_cons]
          exact ⟨fun hm => hnd.1 (List.mem_of_mem_erase hm), ih hnd.2⟩
    exact haux _ (neighbors_nodup G v)
  have hlen := nodup_length_eq hmap_nd hnd_er hiff
  rw [List.length_map] at hlen
  by_cases hadj : G.adj u v
  · simp only [hadj, ite_true]
    have hu_in : u ∈ G.neighbors v := (mem_neighbors_iff G v u).mpr (adj_symm hadj)
    have her := erase_length_of_mem (G.neighbors v) u hu_in
    omega
  · simp only [hadj, ite_false, Nat.add_zero]
    have hu_not : u ∉ G.neighbors v := fun hm => hadj (adj_symm ((mem_neighbors_iff G v u).mp hm))
    have her : (G.neighbors v).erase u = G.neighbors v := List.erase_of_not_mem hu_not
    rw [her] at hlen; exact hlen

/-- Deleting `u` and removing all `G`-neighbors of `u` from `S` automatically yields a valid
    pinned set `S_del` in `G.deleteVertex u hu`! -/
theorem validPinnedSet_deleteVertex_unpin {G : FinGraph} {u : Nat} (hu : u < G.n)
    {S : List Nat} (hS_nd : S.Nodup) (hS_lt : ∀ v ∈ S, v < G.n) (hu_not_S : u ∉ S)
    (hS_leaf : ∀ v ∈ S, ¬ G.adj u v → 2 ≤ G.deg v ∧ ∃ w < G.n, G.adj v w ∧ G.deg w = 1) :
    let S_unpin := S.filter (fun v => !decide (G.adj u v))
    let S_del := S_unpin.map (shiftDownVert u)
    ValidPinnedSet (G.deleteVertex u hu) S_del ∧
    S_del.length = S_unpin.length ∧
    S.length - S_unpin.length ≤ G.deg u := by
  intro S_unpin S_del
  have hSunpin_nd : S_unpin.Nodup := nodup_filter _ hS_nd
  have hSdel_nd : S_del.Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ v ∈ L, v ≠ u) → (L.map (shiftDownVert u)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd hne; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun v hv => hne v (List.mem_cons_of_mem _ hv))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq := shiftDown_inj (hne b (List.mem_cons_of_mem _ hb)) (hne a (List.mem_cons_self ..)) hba
        exact hnd.1 (heq ▸ hb)
    exact haux S_unpin hSunpin_nd (fun v hv heq => hu_not_S (heq ▸ (List.mem_filter.mp hv).1))
  have hvalid : ValidPinnedSet (G.deleteVertex u hu) S_del := by
    refine ⟨hSdel_nd, fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨v, hvF, rfl⟩
    have hvS : v ∈ S := (List.mem_filter.mp hvF).1
    have hnot_adj : ¬ G.adj u v := by simpa using (List.mem_filter.mp hvF).2
    have hv_lt : v < G.n := hS_lt v hvS
    have hvu : v ≠ u := fun e => hu_not_S (e ▸ hvS)
    rcases hS_leaf v hvS hnot_adj with ⟨hv_deg, w, hw_lt, hvw, hw_deg⟩
    have hwu : w ≠ u := fun e => hnot_adj (e ▸ adj_symm hvw)
    have hnot_adj_uw : ¬ G.adj u w := fun hadj => hvu (eq_of_adj_leaf hw_deg hvw hadj).symm
    have hdeg_v := deleteVertex_deg_eq hu hv_lt hvu
    have hdeg_w := deleteVertex_deg_eq hu hw_lt hwu
    simp only [hnot_adj, hnot_adj_uw, ite_false, Nat.add_zero] at hdeg_v hdeg_w
    refine ⟨shiftDownVert_lt hu hv_lt hvu, by omega, shiftDownVert u w, shiftDownVert_lt hu hw_lt hwu, ?_, by omega⟩
    apply (deleteVertex_adj_iff hu _ _).mpr
    refine ⟨shiftDownVert_lt hu hv_lt hvu, shiftDownVert_lt hu hw_lt hwu, ?_⟩
    rw [shiftUpVert_shiftDownVert hvu, shiftUpVert_shiftDownVert hwu]; exact hvw
  -- Count `S_adj := S.filter (fun v => decide (G.adj u v))` ⊆ `G.neighbors u`!
  let S_adj := S.filter (fun v => decide (G.adj u v))
  have hsplit_len : S_unpin.length + S_adj.length = S.length := by
    have haux : ∀ (L : List Nat) (p : Nat → Bool),
        (L.filter (fun x => !p x)).length + (L.filter p).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a r ih =>
        simp only [List.filter_cons]
        cases p a <;> simp <;> omega
    exact haux S (fun v => decide (G.adj u v))
  have hSadj_sub : ∀ v ∈ S_adj, v ∈ G.neighbors u := fun v hv =>
    (mem_neighbors_iff G u v).mpr (by simpa using (List.mem_filter.mp hv).2)
  have hSadj_le : S_adj.length ≤ (G.neighbors u).length :=
    nodup_length_le_of_subset (nodup_filter _ hS_nd) hSadj_sub
  rw [← deg_eq_neighbors_length] at hSadj_le
  exact ⟨hvalid, List.length_map _, by omega⟩

/-! ## Section 3: Universal Unpinning Switch-True Theorem (`x_u = true`) -/

/-- **Universal Unpinning Switch-True Theorem (`fcLB_restrict_switch_true_pin_unpin`):**
    For ANY graph `G`, vertex `u < G.n`, nodup `S ⊆ [0, G.n)` with `u ∉ S`:
    let `S_unpin := S.filter (fun v => !decide (G.adj u v))` and `S_del := S_unpin.map (shiftDownVert u)`.
    Setting `x_u = true` in `pinSwitches (protectedFn G) S`:
    - Unpins every neighbor `w ∈ S` of `u` (replacing `x_w = false` by edge `(u, w)` and removing `w` from `S_del`);
    - Eliminates all `G.deg u - (S.length - S_unpin.length)` non-`S` incident edges of `u` via `PIN_1(e = false)`;
    giving **`FcLB (restrictFn (pinSwitches (protectedFn G) S) u true) (B_del + (G.deg u - (S.length - S_unpin.length)))`**! -/
theorem fcLB_restrict_switch_true_pin_unpin {G : FinGraph} {u : Nat} (hu : u < G.n)
    {S : List Nat} (hS_nd : S.Nodup) (hS_lt : ∀ v ∈ S, v < G.n) (hu_not_S : u ∉ S)
    (hS_priv : ∀ v ∈ S, ¬ G.adj u v → ∀ w, G.adj u w → w ∉ S →
      ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident (G.edges[j]'hj) v = true ∧
        edgeIncident (G.edges[j]'hj) u = false ∧
        edgeIncident (G.edges[j]'hj) w = false)
    {B_del : Nat}
    (hnc_del : NonConst (pinSwitches (protectedFn (G.deleteVertex u hu))
      ((S.filter (fun v => !decide (G.adj u v))).map (shiftDownVert u))))
    (hdel : FcLB (pinSwitches (protectedFn (G.deleteVertex u hu))
      ((S.filter (fun v => !decide (G.adj u v))).map (shiftDownVert u))) B_del) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S) u true)
      (B_del + (G.deg u - (S.length - (S.filter (fun v => !decide (G.adj u v))).length))) := by
  let S_unpin := S.filter (fun v => !decide (G.adj u v))
  let S_adj := S.filter (fun v => decide (G.adj u v))
  let S_del := S_unpin.map (shiftDownVert u)
  let H := G.deleteVertex u hu
  have hS_split : S_unpin.length + S_adj.length = S.length := by
    have haux : ∀ (L : List Nat) (p : Nat → Bool),
        (L.filter (fun x => !p x)).length + (L.filter p).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    exact haux S (fun v => decide (G.adj u v))
  -- Partition `incidentEdgeIdxs G.edges u` into edges to `S` (`incS`) and edges to non-`S` (`incNonS`)!
  let isToS (j : Nat) : Bool :=
    if hj : j < G.edges.length then
      let e := G.edges[j]'hj
      let w := if e.1 = u then e.2 else e.1
      S.contains w
    else false
  let incAll := incidentEdgeIdxs G.edges u
  let incS := incAll.filter isToS
  let incNonS := incAll.filter (fun j => !isToS j)
  let nonS_vars := incNonS.map (fun j => G.n + j)
  have hinc_nd : incAll.Nodup := incidentEdgeIdxs_nodup G.edges u
  have hinc_split : incNonS.length + incS.length = G.deg u := by
    have haux : ∀ (L : List Nat) (p : Nat → Bool),
        (L.filter (fun x => !p x)).length + (L.filter p).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    exact haux incAll isToS
  -- Helper: endpoint of incident edge `j` opposite `u`!
  have hother_spec : ∀ j (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) u = true →
      let w := if (G.edges[j]'hj).1 = u then (G.edges[j]'hj).2 else (G.edges[j]'hj).1
      w < G.n ∧ w ≠ u ∧ G.adj u w ∧ edgeIncident (G.edges[j]'hj) w = true ∧
      (∀ z, edgeIncident (G.edges[j]'hj) z = true → z = u ∨ z = w) := by
    intro j hj hinc
    have ⟨h1, h2, h12⟩ := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
    rw [edgeIncident_iff] at hinc
    dsimp only
    by_cases he1 : (G.edges[j]'hj).1 = u
    · simp only [he1, ite_true]
      refine ⟨h2, Ne.symm (he1 ▸ h12), ?_, by simp [edgeIncident], fun z hz => ?_⟩
      · exact adj_iff_exists_edge.mpr ⟨j, hj, Or.inl (Prod.ext he1 rfl)⟩
      · rw [edgeIncident_iff] at hz; rcases hz with a | a; exact Or.inl (a.symm.trans he1); exact Or.inr a.symm
    · have he2 : (G.edges[j]'hj).2 = u := hinc.resolve_left he1
      simp only [he1, ite_false]
      refine ⟨h1, he1, ?_, by simp [edgeIncident], fun z hz => ?_⟩
      · exact adj_iff_exists_edge.mpr ⟨j, hj, Or.inr (Prod.ext rfl he2)⟩
      · rw [edgeIncident_iff] at hz; rcases hz with a | a; exact Or.inr a.symm; exact Or.inl (a.symm.trans he2)
  -- Bijection between `incS` and `S_adj` → `incS.length = S_adj.length`!
  have hincS_len : incS.length = S_adj.length := by
    let getW : Nat → Nat := fun j =>
      if hj : j < G.edges.length then
        if (G.edges[j]'hj).1 = u then (G.edges[j]'hj).2 else (G.edges[j]'hj).1
      else 0
    have hmap_nd : (incS.map getW).Nodup := by
      have haux : ∀ (L : List Nat), L.Nodup → (∀ j ∈ L, j ∈ incAll) → (L.map getW).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons j1 r ih =>
          intro hnd hsub; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
          rcases List.mem_map.mp hm with ⟨j2, hj2, hweq⟩
          rcases (mem_incidentEdgeIdxs_iff G.edges u j1).mp (hsub j1 (List.mem_cons_self ..)) with ⟨hj1_lt, hinc1⟩
          rcases (mem_incidentEdgeIdxs_iff G.edges u j2).mp (hsub j2 (List.mem_cons_of_mem _ hj2)) with ⟨hj2_lt, hinc2⟩
          simp only [getW, hj1_lt, hj2_lt, dite_true] at hweq
          have hs1 := hother_spec j1 hj1_lt hinc1
          have hs2 := hother_spec j2 hj2_lt hinc2
          have hj_eq : j2 = j1 := by
            have hmem1 : G.edges[j1]'hj1_lt = (u, getW j1) ∨ G.edges[j1]'hj1_lt = (getW j1, u) := by
              simp only [getW, hj1_lt, dite_true]
              rw [edgeIncident_iff] at hinc1
              by_cases h : (G.edges[j1]'hj1_lt).1 = u
              · left; simp only [h, ite_true]; exact Prod.ext h rfl
              · right; simp only [h, ite_false]; exact Prod.ext rfl (hinc1.resolve_left h)
            have hmem2 : G.edges[j2]'hj2_lt = (u, getW j2) ∨ G.edges[j2]'hj2_lt = (getW j2, u) := by
              simp only [getW, hj2_lt, dite_true]
              rw [edgeIncident_iff] at hinc2
              by_cases h : (G.edges[j2]'hj2_lt).1 = u
              · left; simp only [h, ite_true]; exact Prod.ext h rfl
              · right; simp only [h, ite_false]; exact Prod.ext rfl (hinc2.resolve_left h)
            have hgw : getW j2 = getW j1 := by simp only [getW, hj1_lt, hj2_lt, dite_true]; exact hweq
            rw [hgw] at hmem2
            have heq_e : G.edges[j2]'hj2_lt = G.edges[j1]'hj1_lt := by
              rcases hmem1 with a | a <;> rcases hmem2 with b | b
              · exact b.trans a.symm
              · exfalso; exact G.wf_no_rev (G.edges[j1]'hj1_lt) (List.getElem_mem hj1_lt)
                  (by rw [a]; dsimp only; rw [← b]; exact List.getElem_mem hj2_lt)
              · exfalso; exact G.wf_no_rev (G.edges[j1]'hj1_lt) (List.getElem_mem hj1_lt)
                  (by rw [a]; dsimp only; rw [← b]; exact List.getElem_mem hj2_lt)
              · exact b.trans a.symm
            exact nodup_getElem_inj G.wf_nodup hj2_lt hj1_lt heq_e
          exact hnd.1 (hj_eq ▸ hj2)
      exact haux incS (nodup_filter _ hinc_nd) (fun j hj => (List.mem_filter.mp hj).1)
    have hiff : ∀ w, w ∈ incS.map getW ↔ w ∈ S_adj := by
      intro w; rw [List.mem_map]; simp only [S_adj, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hjS, rfl⟩
        rcases List.mem_filter.mp hjS with ⟨hjA, htoS⟩
        rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hjA with ⟨hj_lt, hinc⟩
        simp only [isToS, hj_lt, dite_true, List.contains_iff_mem] at htoS
        simp only [getW, hj_lt, dite_true]
        exact ⟨htoS, (hother_spec j hj_lt hinc).2.2.1⟩
      · rintro ⟨hwS, huw⟩
        rcases adj_iff_exists_edge.mp huw with ⟨j, hj, he⟩
        have hinc : edgeIncident (G.edges[j]'hj) u = true := by rcases he with h | h <;> simp [edgeIncident, h]
        have hne_uw : u ≠ w := adj_ne huw
        have hgw : getW j = w := by
          simp only [getW, hj, dite_true]
          rcases he with h | h
          · simp [h]
          · simp [h, Ne.symm hne_uw]
        refine ⟨j, List.mem_filter.mpr ⟨(mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, hinc⟩, ?_⟩, hgw⟩
        simp only [isToS, hj, dite_true, List.contains_iff_mem]
        rcases he with h | h
        · simp [h, hwS]
        · simp [h, Ne.symm hne_uw, hwS]
    have hlen := nodup_length_eq hmap_nd (nodup_filter _ hS_nd) hiff
    simpa [List.length_map] using hlen
  have hnonS_len : nonS_vars.length = G.deg u - (S.length - S_unpin.length) := by
    simp only [nonS_vars, List.length_map]; omega
  -- Helper: `shiftDownVert u w ∈ S_del ↔ w ∈ S_unpin` for `w ≠ u`!
  have hmem_Sdel : ∀ w, w ≠ u → (shiftDownVert u w ∈ S_del ↔ w ∈ S_unpin) := fun w hwu => by
    simp only [S_del, List.mem_map]
    constructor
    · rintro ⟨a, ha, heq⟩
      have hau : a ≠ u := fun e => hu_not_S (e ▸ (List.mem_filter.mp ha).1)
      have := shiftDown_inj hau hwu heq; subst this; exact ha
    · intro hw; exact ⟨w, hw, rfl⟩
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := hS_lt y hm; omega
  have hge_notSdel : ∀ y, H.n ≤ y → y ∉ S_del := fun y hy hm => by
    rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
    have ha_lt := hS_lt a (List.mem_filter.mp ha).1
    have hau : a ≠ u := fun e => hu_not_S (e ▸ (List.mem_filter.mp ha).1)
    have := shiftDownVert_lt hu ha_lt hau
    change G.n - 1 ≤ _ at hy; omega
  -- Construct var-equiv `φ` between `restrictFalseList (F|_{x_u=true}) nonS_vars` and `(H, S_del)`!
  let nonInc := nonIncidentIdxsAux G.edges 0 u
  have hnonInc_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 u
  have hnonInc_len : nonInc.length = H.edges.length := by
    simpa [nonInc, H, FinGraph.deleteVertex, deleteVertexEdges, List.length_map] using nonIncidentIdxsAux_length G.edges 0 u
  -- Map `y`:
  --   - `y < G.n`: `shiftDownVert u y`
  --   - `y = G.n + j` where `j` is NOT incident to `u`: `H.n + findPosAux nonInc 0 j`
  --   - `y = G.n + j` where `j` IS incident to `u` with other endpoint `w ∈ S`: `shiftDownVert u w` (UNPINNING `x_w`!)
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert u y
    else
      let j := y - G.n
      if hj : j < G.edges.length then
        if edgeIncident (G.edges[j]'hj) u then
          let w := if (G.edges[j]'hj).1 = u then (G.edges[j]'hj).2 else (G.edges[j]'hj).1
          shiftDownVert u w
        else
          H.n + findPosAux nonInc 0 j
      else y
  have hwnot_nonS : ∀ w < G.n, w ∉ nonS_vars := fun w hw hm => by
    rcases List.mem_map.mp hm with ⟨j, _, hj⟩; omega
  have heq_del : ∀ env : Nat → Bool,
      restrictFalseList (restrictFn (pinSwitches (protectedFn G) S) u true) nonS_vars (fun y => env (φ y)) =
      pinSwitches (protectedFn H) S_del env := by
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [restrictFalseList_eval, restrictFn, pinSwitches_eval, pinSwitches_eval, protectedFn_iff, protectedFn_iff]
    let E1 : Nat → Bool := fun y =>
      if y ∈ S then false
      else update (fun z => if z ∈ nonS_vars then false else env (φ z)) u true y
    let E2 : Nat → Bool := fun y => if y ∈ S_del then false else env y
    change (∀ w < G.n, E1 w = true ∨ ∃ (j : Nat) (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) w = true ∧ E1 (G.n + j) = true) ↔
           (∀ v < H.n, E2 v = true ∨ ∃ (idx : Nat) (hidx : idx < H.edges.length), edgeIncident (H.edges[idx]'hidx) v = true ∧ E2 (H.n + idx) = true)
    constructor
    · intro h v hv
      let w := shiftUpVert u v
      have hw_lt : w < G.n := shiftUpVert_lt hv
      have hwu : w ≠ u := shiftUpVert_ne u v
      have hsd : shiftDownVert u w = v := shiftDownVert_shiftUpVert u v
      rcases h w hw_lt with hsw | ⟨j, hj, hinc_w, henv⟩
      · left
        by_cases hwS : w ∈ S
        · simp [E1, hwS] at hsw
        · have hvNot : v ∉ S_del := fun hm => hwS (List.mem_filter.mp ((hmem_Sdel w hwu).mp (hsd.symm ▸ hm))).1
          simp [E1, hwS, update, hwu, hwnot_nonS w hw_lt, φ, hw_lt, hsd] at hsw
          simp [E2, hvNot, hsw]
      · by_cases hinc_u : edgeIncident (G.edges[j]'hj) u = true
        · -- Edge `j` is incident to BOTH `u` and `w` (`w ≠ u`), so `w` is the other endpoint of `j`!
          have hs := hother_spec j hj hinc_u
          have hw_other : w = (if (G.edges[j]'hj).1 = u then (G.edges[j]'hj).2 else (G.edges[j]'hj).1) :=
            (hs.2.2.2.2 w hinc_w).resolve_left hwu
          -- `j` MUST be in `incS` (otherwise `G.n + j ∈ nonS_vars`, so `E1 (G.n + j) = false`)!
          by_cases hwS : w ∈ S
          · left
            have hvNot : v ∉ S_del := by
              intro hm
              have hnot_adj : ¬ G.adj u w := by simpa using (List.mem_filter.mp ((hmem_Sdel w hwu).mp (hsd.symm ▸ hm))).2
              exact hnot_adj (hw_other ▸ hs.2.2.1)
            have hj_not_nonS : G.n + j ∉ nonS_vars := by
              intro hm; simp [E1, hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hm] at henv
            simp only [E1, hge_notS (G.n + j) (by omega), ite_false, update, show G.n + j ≠ u by omega,
                       hj_not_nonS, φ, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left,
                       hj, dite_true, hinc_u, ite_true] at henv
            rw [← hw_other, hsd] at henv
            simp [E2, hvNot, henv]
          · exfalso
            have hj_in_nonS : G.n + j ∈ nonS_vars := by
              apply List.mem_map.mpr
              refine ⟨j, List.mem_filter.mpr ⟨(mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, hinc_u⟩, ?_⟩, rfl⟩
              simp [isToS, hj, ← hw_other, hwS]
            simp [E1, hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hj_in_nonS] at henv
        · -- Edge `j` is NOT incident to `u`, so it maps to `idx := findPosAux nonInc 0 j` in `H`!
          have hnot_u : edgeIncident (G.edges[j]'hj) u = false := by cases h' : edgeIncident (G.edges[j]'hj) u; rfl; exact (hinc_u h').elim
          have hj_ni : j ∈ nonInc :=
            (nonIncidentIdxsAux_mem_iff G.edges 0 u j).mpr ⟨Nat.zero_le j, by simpa using hj, by simpa using hnot_u⟩
          rcases List.getElem_of_mem hj_ni with ⟨idx, hidx, hget⟩
          have hpos : findPosAux nonInc 0 j = idx := by rw [← hget]; simpa using findPosAux_get hnonInc_nd 0 idx hidx
          have hidx_del : idx < H.edges.length := hnonInc_len ▸ hidx
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 u idx hidx hidx_f with ⟨_, _, heq_f, _⟩
          have he_del : H.edges[idx]'hidx_del =
              (shiftDownVert u (G.edges[j]'hj).1, shiftDownVert u (G.edges[j]'hj).2) := by
            simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e u))[idx]'hidx_f = G.edges[j]'hj := by
              simpa [nonInc, hget] using heq_f.symm
            rw [hgf]
          have hinc_v : edgeIncident (H.edges[idx]'hidx_del) v = true := by
            rw [he_del, edgeIncident_iff]; rw [edgeIncident_iff] at hinc_w
            rcases hinc_w with h1 | h2
            · left; rw [h1, hsd]
            · right; rw [h2, hsd]
          have hj_not_nonS : G.n + j ∉ nonS_vars := by
            intro hm; simp [E1, hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hm] at henv
          simp only [E1, hge_notS (G.n + j) (by omega), ite_false, update, show G.n + j ≠ u by omega,
                     hj_not_nonS, φ, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left,
                     hj, dite_true, hnot_u, Bool.false_eq_true, ite_false, hpos] at henv
          right; refine ⟨idx, hidx_del, hinc_v, ?_⟩
          simp [E2, hge_notSdel (H.n + idx) (by omega), henv]
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu; left; simp [E1, hu_not_S, update]
      · let v := shiftDownVert u w
        have hv_lt : v < H.n := shiftDownVert_lt hu hw hwu
        rcases h v hv_lt with hsw | ⟨idx, hidx_del, hinc_v, henv⟩
        · by_cases hwS : w ∈ S
          · by_cases hadj : G.adj u w
            · -- `w ∈ S_adj`: edge `(u, w)` is in `incS`, so its value under `E1` equals `env v` (`= true`)!
              have hvNot : v ∉ S_del := by
                intro hm; have := (List.mem_filter.mp ((hmem_Sdel w hwu).mp hm)).2; simp [hadj] at this
              simp only [E2, hvNot, ite_false] at hsw
              rcases adj_iff_exists_edge.mp hadj with ⟨j, hj, he⟩
              have hinc_u : edgeIncident (G.edges[j]'hj) u = true := by rcases he with h' | h' <;> simp [edgeIncident, h']
              have hinc_w : edgeIncident (G.edges[j]'hj) w = true := by rcases he with h' | h' <;> simp [edgeIncident, h']
              have hw_other : (if (G.edges[j]'hj).1 = u then (G.edges[j]'hj).2 else (G.edges[j]'hj).1) = w := by
                rcases he with h' | h' <;> simp [h', hwu]
              have hj_not_nonS : G.n + j ∉ nonS_vars := by
                intro hm; rcases List.mem_map.mp hm with ⟨k, hk, hkeq⟩
                have hkj : k = j := by omega
                subst hkj
                have hnotS := (List.mem_filter.mp hk).2
                simp [isToS, hj, hw_other, hwS] at hnotS
              right; refine ⟨j, hj, hinc_w, ?_⟩
              simp [E1, hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hj_not_nonS,
                    φ, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left, hj, hinc_u, hw_other, v, hsw]
            · have hvIn : v ∈ S_del := (hmem_Sdel w hwu).mpr (List.mem_filter.mpr ⟨hwS, by simp [hadj]⟩)
              simp [E2, hvIn] at hsw
          · have hvNot : v ∉ S_del := fun hm => hwS (List.mem_filter.mp ((hmem_Sdel w hwu).mp hm)).1
            simp only [E2, hvNot, ite_false] at hsw
            left; simp [E1, hwS, update, hwu, hwnot_nonS w hw, φ, hw, v, hsw]
        · have hidx_ni : idx < nonInc.length := hnonInc_len ▸ hidx_del
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e u)).length := by
            simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 u idx hidx_ni hidx_f with ⟨_, hj_lt0, heq_f, hnot_u0⟩
          let j := nonInc[idx]'hidx_ni
          have hj_lt : j < G.edges.length := by simpa [j, nonInc] using hj_lt0
          have hnot_u : edgeIncident (G.edges[j]'hj_lt) u = false := by simpa [j, nonInc] using hnot_u0
          have hj_not_nonS : G.n + j ∉ nonS_vars := by
            intro hm; rcases List.mem_map.mp hm with ⟨k, hk, hkeq⟩
            have hkj : k = j := by omega
            subst hkj
            rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp (List.mem_filter.mp hk).1 with ⟨hk_lt, hinc_ku⟩
            rw [hnot_u] at hinc_ku; cases hinc_ku
          have hpos : findPosAux nonInc 0 j = idx := by simpa [j] using findPosAux_get hnonInc_nd 0 idx hidx_ni
          have he_del : H.edges[idx]'hidx_del =
              (shiftDownVert u (G.edges[j]'hj_lt).1, shiftDownVert u (G.edges[j]'hj_lt).2) := by
            simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e u))[idx]'hidx_f = G.edges[j]'hj_lt := by
              simpa [j, nonInc] using heq_f.symm
            rw [hgf]
          have hinc_w : edgeIncident (G.edges[j]'hj_lt) w = true := by
            rw [he_del, edgeIncident_iff] at hinc_v
            have h1_ne : (G.edges[j]'hj_lt).1 ≠ u := fun e => by simp [edgeIncident, e] at hnot_u
            have h2_ne : (G.edges[j]'hj_lt).2 ≠ u := fun e => by simp [edgeIncident, e] at hnot_u
            rw [edgeIncident_iff]
            rcases hinc_v with h1 | h2
            · left; exact shiftDown_inj h1_ne hwu h1
            · right; exact shiftDown_inj h2_ne hwu h2
          simp only [E2, hge_notSdel (H.n + idx) (by omega), ite_false] at henv
          right; refine ⟨j, hj_lt, hinc_w, ?_⟩
          simp [E1, hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hj_not_nonS,
                φ, show ¬ (G.n + j < G.n) by omega, Nat.add_sub_cancel_left, hj_lt, hnot_u, hpos, henv]
  -- Now prove every `x ∈ nonS_vars` is essential after pinning any prefix of `nonS_vars` to `false`!
  have hnonS_nd : nonS_vars.Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (L.map (fun j => G.n + j)).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have : b = a := by omega
        exact hnd.1 (this ▸ hb)
    exact haux incNonS (nodup_filter _ hinc_nd)
  have hdep_list : ∀ pre suf x, nonS_vars = pre ++ x :: suf →
      DependsOn (restrictFalseList (restrictFn (pinSwitches (protectedFn G) S) u true) pre) x := by
    intro pre suf x hsplit
    have hx_mem : x ∈ nonS_vars := by rw [hsplit]; simp
    rcases List.mem_map.mp hx_mem with ⟨j, hjF, rfl⟩
    rcases List.mem_filter.mp hjF with ⟨hjA, hjNotS⟩
    rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hjA with ⟨hj_lt, hinc_u⟩
    let w := if (G.edges[j]'hj_lt).1 = u then (G.edges[j]'hj_lt).2 else (G.edges[j]'hj_lt).1
    have hs := hother_spec j hj_lt hinc_u
    have hw_lt : w < G.n := hs.1
    have hwu : w ≠ u := hs.2.1
    have huw : G.adj u w := hs.2.2.1
    have hinc_w : edgeIncident (G.edges[j]'hj_lt) w = true := hs.2.2.2.1
    have hw_not_S : w ∉ S := by
      intro hm
      simp only [isToS, hj_lt, dite_true, Bool.not_eq_true'] at hjNotS
      have : S.contains w = true := List.contains_iff_mem.mpr hm
      dsimp only [w] at this; rw [this] at hjNotS; cases hjNotS
    have hx_not_pre : G.n + j ∉ pre := by
      rw [hsplit, List.nodup_append] at hnonS_nd
      intro hm; exact hnonS_nd.2.2 _ hm _ (List.mem_cons_self ..) rfl
    -- Witness env: `w ↦ false`, all edges incident to `w` (except `j`) `↦ false`, all `nonS_vars` `↦ false`,
    -- all `S`-incident edges of `u` `↦ true`, all other switches & edges `↦ true`!
    let env : Nat → Bool := fun y =>
      if y = w then false
      else if y < G.n then true
      else if h1 : y - G.n < G.edges.length then
        !edgeIncident (G.edges[y - G.n]'h1) w && !decide (y ∈ nonS_vars)
      else true
    refine ⟨env, ?_⟩
    rw [restrictFalseList_eval, restrictFalseList_eval, restrictFn, restrictFn, pinSwitches_eval, pinSwitches_eval]
    have hf : protectedFn G (fun y => if y ∈ S then false else
        update (fun z => if z ∈ pre then false else update env (G.n + j) false z) u true y) = false := by
      cases hc : protectedFn G (fun y => if y ∈ S then false else
          update (fun z => if z ∈ pre then false else update env (G.n + j) false z) u true y)
      · rfl
      · exfalso
        rcases (protectedFn_iff G _).mp hc w hw_lt with h1 | ⟨k, hk, hinc_kw, h2⟩
        · have hw_not_pre : w ∉ pre := fun hm => by
            have : w ∈ nonS_vars := by rw [hsplit]; exact List.mem_append_left _ hm
            rcases List.mem_map.mp this with ⟨_, _, heq⟩; omega
          simp [hw_not_S, update, hwu, hw_not_pre, show w ≠ G.n + j by omega, env] at h1
        · by_cases hkj : k = j
          · subst hkj; simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hx_not_pre] at h2
          · by_cases hpre : G.n + k ∈ pre
            · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hpre] at h2
            · simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hpre,
                    env, show G.n + k ≠ w by omega,
                    show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hk, hinc_kw] at h2
    have ht : protectedFn G (fun y => if y ∈ S then false else
        update (fun z => if z ∈ pre then false else update env (G.n + j) true z) u true y) = true := by
      apply (protectedFn_iff G _).mpr
      intro v hv
      by_cases hvu : v = u
      · subst hvu; left; simp [hu_not_S, update]
      · by_cases hvw : v = w
        · subst hvw; right
          refine ⟨j, hj_lt, hinc_w, ?_⟩
          simp [hge_notS (G.n + j) (by omega), update, show G.n + j ≠ u by omega, hx_not_pre]
        · by_cases hvS : v ∈ S
          · by_cases hadj_uv : G.adj u v
            · -- Covered by edge `(u, v)` (`∈ incS`, so NOT in `nonS_vars` and NOT incident to `w`!)
              rcases adj_iff_exists_edge.mp hadj_uv with ⟨k, hk, he_k⟩
              have hinc_ku : edgeIncident (G.edges[k]'hk) u = true := by rcases he_k with h' | h' <;> simp [edgeIncident, h']
              have hinc_kv : edgeIncident (G.edges[k]'hk) v = true := by rcases he_k with h' | h' <;> simp [edgeIncident, h']
              have hnot_kw : edgeIncident (G.edges[k]'hk) w = false := by
                rcases he_k with h' | h' <;> simp [edgeIncident, h', Ne.symm hwu, hvw]
              have hk_not_nonS : G.n + k ∉ nonS_vars := by
                intro hm; rcases List.mem_map.mp hm with ⟨k', hk', hkeq⟩
                have hk_eq : k' = k := by omega
                subst hk_eq
                have hnotS' := (List.mem_filter.mp hk').2
                have hv_other : (if (G.edges[k']'hk).1 = u then (G.edges[k']'hk).2 else (G.edges[k']'hk).1) = v := by
                  rcases he_k with h' | h' <;> simp [h', hvu]
                simp [isToS, hk, hv_other, hvS] at hnotS'
              have hk_not_pre : G.n + k ∉ pre := fun hm => hk_not_nonS (by rw [hsplit]; exact List.mem_append_left _ hm)
              have hkj : k ≠ j := fun e => hk_not_nonS (e ▸ hx_mem)
              right; refine ⟨k, hk, hinc_kv, ?_⟩
              simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hk_not_pre,
                    env, show G.n + k ≠ w by omega,
                    show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hk, hnot_kw, hk_not_nonS]
            · -- Covered by private edge `k` of `v` incident to NEITHER `u` NOR `w`!
              rcases hS_priv v hvS hadj_uv w huw hw_not_S with ⟨k, hk, hinc_kv, hnot_ku, hnot_kw⟩
              have hk_not_nonS : G.n + k ∉ nonS_vars := by
                intro hm; rcases List.mem_map.mp hm with ⟨k', hk', hkeq⟩
                have hk_eq : k' = k := by omega
                subst hk_eq
                rcases (mem_incidentEdgeIdxs_iff G.edges u k').mp (List.mem_filter.mp hk').1 with ⟨hk_lt, hinc_ku⟩
                rw [hnot_ku] at hinc_ku; cases hinc_ku
              have hk_not_pre : G.n + k ∉ pre := fun hm => hk_not_nonS (by rw [hsplit]; exact List.mem_append_left _ hm)
              have hkj : k ≠ j := fun e => hk_not_nonS (e ▸ hx_mem)
              right; refine ⟨k, hk, hinc_kv, ?_⟩
              simp [hge_notS (G.n + k) (by omega), update, show G.n + k ≠ u by omega, hk_not_pre,
                    env, show G.n + k ≠ w by omega,
                    show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hk, hnot_kw, hk_not_nonS]
          · left
            have hv_not_pre : v ∉ pre := fun hm => hwnot_nonS v hv (by rw [hsplit]; exact List.mem_append_left _ hm)
            simp [hvS, update, hvu, hv_not_pre, show v ≠ G.n + j by omega, env, hvw, hv]
    rw [hf, ht]; simp
  have hres := pin1_false_list nonS_vars (restrictFn (pinSwitches (protectedFn G) S) u true) B_del
    hdep_list (fun _ => nonConst_of_var_equiv φ hnc_del heq_del) (fcLB_of_var_equiv φ hdel heq_del)
  rw [hnonS_len] at hres
  exact hres

/-- Clean wrapper for `fcLB_restrict_switch_true_pin_unpin` when every `v ∈ S` non-adjacent to `u`
    has degree `≥ 2` and a leaf neighbor: automatically derives `ValidPinnedSet`, `NonConst`, and `B_del + (G.deg u - k)`! -/
theorem fcLB_restrict_switch_true_pin_unpin_of_leaf {G : FinGraph} {u : Nat} (hu : u < G.n)
    (hdel_n : 1 ≤ (G.deleteVertex u hu).n)
    {S : List Nat} (hS_nd : S.Nodup) (hS_lt : ∀ v ∈ S, v < G.n) (hu_not_S : u ∉ S)
    (hS_leaf : ∀ v ∈ S, ¬ G.adj u v → 2 ≤ G.deg v ∧ ∃ w < G.n, G.adj v w ∧ G.deg w = 1)
    {B_del : Nat}
    (hdel : FcLB (pinSwitches (protectedFn (G.deleteVertex u hu))
      ((S.filter (fun v => !decide (G.adj u v))).map (shiftDownVert u))) B_del) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S) u true)
      (B_del + (G.deg u - (S.length - (S.filter (fun v => !decide (G.adj u v))).length))) := by
  have ⟨hvalid, _, _⟩ := validPinnedSet_deleteVertex_unpin hu hS_nd hS_lt hu_not_S hS_leaf
  have hnc := pinSwitches_nonConst_of_valid hdel_n hvalid
  apply fcLB_restrict_switch_true_pin_unpin hu hS_nd hS_lt hu_not_S _ hnc hdel
  intro v hvS hnot_adj w huw hw_not_S
  rcases hS_leaf v hvS hnot_adj with ⟨_, wv, hwv_lt, hvwv, hwv_deg⟩
  rcases adj_iff_exists_edge.mp hvwv with ⟨j, hj, he⟩
  have hvu : v ≠ u := fun e => hu_not_S (e ▸ hvS)
  have hvw : v ≠ w := fun e => hw_not_S (e ▸ hvS)
  have hwv_ne_u : wv ≠ u := fun e => hnot_adj (e ▸ adj_symm hvwv)
  have hwv_ne_w : wv ≠ w := fun e => hvu (eq_of_adj_leaf hwv_deg hvwv (e ▸ huw)).symm
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · rcases he with h' | h' <;> simp [edgeIncident, h']
  · rcases he with h' | h' <;> simp [edgeIncident, h', hvu, hwv_ne_u]
  · rcases he with h' | h' <;> simp [edgeIncident, h', hvw, hwv_ne_w]

/-- **Leaf-Switch Pinning (`x_w = true`):**
    If `w` is a leaf adjacent to `i ∈ S`, then setting `x_w = true` unpins `i` and leaves
    `G.deleteVertex w hw` with valid pinned set `(S.filter (· != i)).map (shiftDownVert w)`! -/
theorem fcLB_restrict_leaf_switch_true_pin {G : FinGraph} {i w : Nat} (hw : w < G.n)
    (hw_deg : G.deg w = 1) (_hiw : G.adj i w)
    {S : List Nat} (hS : ValidPinnedSet G S) (_hiS : i ∈ S) {B_del : Nat}
    (hdel_n : 1 ≤ (G.deleteVertex w hw).n)
    (hdel : FcLB (pinSwitches (protectedFn (G.deleteVertex w hw))
      ((S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w))) B_del) :
    FcLB (restrictFn (pinSwitches (protectedFn G) S) w true) B_del := by
  have hw_not_S : w ∉ S := fun hm => by have := (hS.2 w hm).2.1; omega
  have h := fcLB_restrict_switch_true_pin_unpin_of_leaf hw hdel_n hS.1 (fun v hv => (hS.2 v hv).1) hw_not_S
    (fun v hv _ => ⟨(hS.2 v hv).2.1, (hS.2 v hv).2.2⟩) hdel
  exact fcLB_mono h (by omega)

/-- **Leaf-Edge True Reduction (`b_i = true`):**
    If `i ∈ S`, `w` is a leaf adjacent to `i` via edge `j_iw`, then setting `b_i = true` kills both
    clauses `w` and `i`, identically to setting `x_i = true` in `(G - w)` with `S \ {i}` pinned!
    Hence `FcLB (restrictFn (pinSwitches (protectedFn G) S) (G.n + j_iw) true)` equals `FcLB` of
    `restrictFn (pinSwitches (protectedFn (G.deleteVertex w hw)) S_w) (shiftDownVert w i) true`,
    which by `fcLB_restrict_switch_true_pin_unpin_of_leaf` gives `B_del2 + (G.deg i - 1 - k_i)`! -/
theorem restrict_leaf_edge_true_pin_equiv {G : FinGraph} {i w j_iw : Nat}
    (hw : w < G.n) (hw_deg : G.deg w = 1) (hj : j_iw < G.edges.length)
    (he_iw : G.edges[j_iw]'hj = (i, w) ∨ G.edges[j_iw]'hj = (w, i))
    {S : List Nat} (hS : ValidPinnedSet G S) (hiS : i ∈ S) :
    let H := G.deleteVertex w hw
    let S_w := (S.filter (fun v => !decide (G.adj w v))).map (shiftDownVert w)
    ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
      restrictFn (pinSwitches (protectedFn G) S) (G.n + j_iw) true (fun y => env (φ y)) =
      restrictFn (pinSwitches (protectedFn H) S_w) (shiftDownVert w i) true env := by
  intro H S_w
  have hiw : G.adj i w := adj_iff_exists_edge.mpr ⟨j_iw, hj, he_iw⟩
  have hiw_ne : i ≠ w := adj_ne hiw
  have hw_not_S : w ∉ S := fun hm => by have := (hS.2 w hm).2.1; omega
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := (hS.2 y hm).1; omega
  have hge_notSw : ∀ y, H.n ≤ y → y ∉ S_w := fun y hy hm => by
    rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
    have ha_lt := (hS.2 a (List.mem_filter.mp ha).1).1
    have haw : a ≠ w := fun e => hw_not_S (e ▸ (List.mem_filter.mp ha).1)
    have := shiftDownVert_lt hw ha_lt haw
    change G.n - 1 ≤ _ at hy; omega
  have hmem_Sw : ∀ v, v ≠ w → (shiftDownVert w v ∈ S_w ↔ v ∈ S ∧ v ≠ i) := fun v hvw => by
    simp only [S_w, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨a, ⟨haS, hna⟩, heq⟩
      have haw : a ≠ w := fun e => hw_not_S (e ▸ haS)
      have := shiftDown_inj haw hvw heq; subst this
      exact ⟨haS, fun e => hna (e ▸ adj_symm hiw)⟩
    · rintro ⟨hvS, hvi⟩
      exact ⟨v, ⟨hvS, fun hadj => hvi (eq_of_adj_leaf hw_deg hiw (adj_symm hadj))⟩, rfl⟩
  let nonInc := nonIncidentIdxsAux G.edges 0 w
  have hnonInc_nd : nonInc.Nodup := nonIncidentIdxsAux_nodup G.edges 0 w
  have hnonInc_len : nonInc.length = H.edges.length := by
    simpa [nonInc, H, FinGraph.deleteVertex, deleteVertexEdges, List.length_map] using nonIncidentIdxsAux_length G.edges 0 w
  have honly_w : ∀ k (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) w = true → k = j_iw := by
    rcases deg_eq_one_elim hw_deg with ⟨k0, _, _, hall0⟩
    have hi0 : edgeIncident (G.edges[j_iw]'hj) w = true := by rcases he_iw with h' | h' <;> simp [edgeIncident, h']
    have hjk := hall0 j_iw hj hi0
    intro k hk hinc; exact (hall0 k hk hinc).trans hjk.symm
  let φ : Nat → Nat := fun y =>
    if y < G.n then shiftDownVert w y
    else H.n + findPosAux nonInc 0 (y - G.n)
  refine ⟨φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn, pinSwitches_eval]
  rw [protectedFn_iff, protectedFn_iff]
  have hinc_i : edgeIncident (G.edges[j_iw]'hj) i = true := by rcases he_iw with h' | h' <;> simp [edgeIncident, h']
  have hinc_w : edgeIncident (G.edges[j_iw]'hj) w = true := by rcases he_iw with h' | h' <;> simp [edgeIncident, h']
  constructor
  · intro h v hv
    let u := shiftUpVert w v
    have hu_lt : u < G.n := shiftUpVert_lt hv
    have huw : u ≠ w := shiftUpVert_ne w v
    have hsd : shiftDownVert w u = v := shiftDownVert_shiftUpVert w v
    by_cases hui : u = i
    · subst hui; left
      have hv_eq : v = shiftDownVert w u := hsd.symm
      have hvNot : shiftDownVert w u ∉ S_w := by rw [hmem_Sw u huw]; simp
      rw [hv_eq]; simp [hvNot, update]
    · rcases h u hu_lt with hsw | ⟨k, hk, hinc_ku, henv⟩
      · left
        by_cases huS : u ∈ S
        · simp [huS] at hsw
        · have hvNot : v ∉ S_w := by rw [← hsd, hmem_Sw u huw]; simp [huS]
          have hvi : v ≠ shiftDownVert w i := fun e => hui (shiftDown_inj huw hiw_ne (hsd.trans e))
          simp [huS, update, show u ≠ G.n + j_iw by omega, φ, hu_lt, hsd] at hsw
          simp [hvNot, update, hvi, hsw]
      · have hkj : k ≠ j_iw := by
          intro e; subst e
          rcases he_iw with h' | h' <;> rw [h', edgeIncident_iff] at hinc_ku <;>
          dsimp only at hinc_ku <;>
          rcases hinc_ku with a | a <;> (first | exact hui a.symm | exact huw a.symm)
        have hnot_w : edgeIncident (G.edges[k]'hk) w = false := by
          cases hc : edgeIncident (G.edges[k]'hk) w; rfl; exact (hkj (honly_w k hk hc)).elim
        have hk_ni : k ∈ nonInc :=
          (nonIncidentIdxsAux_mem_iff G.edges 0 w k).mpr ⟨Nat.zero_le k, by simpa using hk, by simpa using hnot_w⟩
        rcases List.getElem_of_mem hk_ni with ⟨idx, hidx, hget⟩
        have hpos : findPosAux nonInc 0 k = idx := by rw [← hget]; simpa using findPosAux_get hnonInc_nd 0 idx hidx
        have hidx_del : idx < H.edges.length := hnonInc_len ▸ hidx
        have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e w)).length := by
          simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
        rcases nonIncidentIdxsAux_get G.edges 0 w idx hidx hidx_f with ⟨_, _, heq_f, _⟩
        have he_del : H.edges[idx]'hidx_del =
            (shiftDownVert w (G.edges[k]'hk).1, shiftDownVert w (G.edges[k]'hk).2) := by
          simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
          have hgf : (G.edges.filter (fun e => !edgeIncident e w))[idx]'hidx_f = G.edges[k]'hk := by
            simpa [nonInc, hget] using heq_f.symm
          rw [hgf]
        have hinc_v : edgeIncident (H.edges[idx]'hidx_del) v = true := by
          rw [he_del, edgeIncident_iff]; rw [edgeIncident_iff] at hinc_ku
          rcases hinc_ku with h1 | h2
          · left; rw [h1, hsd]
          · right; rw [h2, hsd]
        simp [hge_notS (G.n + k) (by omega), update, hkj,
              φ, show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hpos] at henv
        have hi_lt_Hn : shiftDownVert w i < H.n := shiftDownVert_lt hw (hS.2 i hiS).1 hiw_ne
        right; refine ⟨idx, hidx_del, hinc_v, ?_⟩
        simp [hge_notSw (H.n + idx) (by omega), update, show H.n + idx ≠ shiftDownVert w i by omega, henv]
  · intro h u hu_lt
    by_cases huw : u = w
    · subst huw; right; refine ⟨j_iw, hj, hinc_w, ?_⟩; simp [hge_notS (G.n + j_iw) (by omega), update]
    · by_cases hui : u = i
      · subst hui; right; refine ⟨j_iw, hj, hinc_i, ?_⟩; simp [hge_notS (G.n + j_iw) (by omega), update]
      · let v := shiftDownVert w u
        have hv_lt : v < H.n := shiftDownVert_lt hw hu_lt huw
        have hvi : v ≠ shiftDownVert w i := fun e => hui (shiftDown_inj huw hiw_ne e)
        rcases h v hv_lt with hsw | ⟨idx, hidx_del, hinc_v, henv⟩
        · left
          by_cases huS : u ∈ S
          · have hvIn : v ∈ S_w := (hmem_Sw u huw).mpr ⟨huS, hui⟩
            simp [hvIn] at hsw
          · have hvNot : v ∉ S_w := by rw [hmem_Sw u huw]; simp [huS]
            simp [hvNot, update, hvi] at hsw
            simp [huS, update, show u ≠ G.n + j_iw by omega, φ, hu_lt, v, hsw]
        · have hidx_ni : idx < nonInc.length := hnonInc_len ▸ hidx_del
          have hidx_f : idx < (G.edges.filter (fun e => !edgeIncident e w)).length := by
            simpa [H, FinGraph.deleteVertex, deleteVertexEdges] using hidx_del
          rcases nonIncidentIdxsAux_get G.edges 0 w idx hidx_ni hidx_f with ⟨_, hk_lt0, heq_f, hnot_w0⟩
          let k := nonInc[idx]'hidx_ni
          have hk_lt : k < G.edges.length := by simpa [k, nonInc] using hk_lt0
          have hnot_w : edgeIncident (G.edges[k]'hk_lt) w = false := by simpa [k, nonInc] using hnot_w0
          have hkj : k ≠ j_iw := fun e => by subst e; rw [hinc_w] at hnot_w; cases hnot_w
          have hpos : findPosAux nonInc 0 k = idx := by simpa [k] using findPosAux_get hnonInc_nd 0 idx hidx_ni
          have he_del : H.edges[idx]'hidx_del =
              (shiftDownVert w (G.edges[k]'hk_lt).1, shiftDownVert w (G.edges[k]'hk_lt).2) := by
            simp only [H, FinGraph.deleteVertex, deleteVertexEdges, List.getElem_map]
            have hgf : (G.edges.filter (fun e => !edgeIncident e w))[idx]'hidx_f = G.edges[k]'hk_lt := by
              simpa [k, nonInc] using heq_f.symm
            rw [hgf]
          have hinc_ku : edgeIncident (G.edges[k]'hk_lt) u = true := by
            rw [he_del, edgeIncident_iff] at hinc_v
            have h1_ne : (G.edges[k]'hk_lt).1 ≠ w := fun e => by simp [edgeIncident, e] at hnot_w
            have h2_ne : (G.edges[k]'hk_lt).2 ≠ w := fun e => by simp [edgeIncident, e] at hnot_w
            rw [edgeIncident_iff]
            rcases hinc_v with h1 | h2
            · left; exact shiftDown_inj h1_ne huw h1
            · right; exact shiftDown_inj h2_ne huw h2
          have hi_lt_Hn : shiftDownVert w i < H.n := shiftDownVert_lt hw (hS.2 i hiS).1 hiw_ne
          simp [hge_notSw (H.n + idx) (by omega), update, show H.n + idx ≠ shiftDownVert w i by omega] at henv
          right; refine ⟨k, hk_lt, hinc_ku, ?_⟩
          simp [hge_notS (G.n + k) (by omega), update,
                φ, show ¬ (G.n + k < G.n) by omega, Nat.add_sub_cancel_left, hpos, henv]

/-! ## Section 4: Universal Disjoint Component Split (`G = G1 ⊔ G2`) -/

/-- **Universal Disjoint Component Split (`disjoint_split_phi_and_equiv`):**
    If `V1` is a nonempty proper nodup subset of `[0, G.n)` closed under `G`-adjacency,
    and `V2 := (List.range G.n).filter (fun v => !V1.contains v)`, with `G1 := G.inducedSubgraph V1`,
    `G2 := G.inducedSubgraph V2`:
    1. `G1.n + G2.n = G.n`, `G1.edges.length + G2.edges.length = G.edges.length`,
       `G1.nu + G2.nu = G.nu`, **`G1.phi + G2.phi + 1 = G.phi`**;
    2. Any `ValidPinnedSet G S` splits into `ValidPinnedSet G1 S1` and `ValidPinnedSet G2 S2`
       with `S1.length + S2.length = S.length`;
    3. `pinSwitches (protectedFn G) S` is var-equivalent to
       `conj (shiftFn (pinSwitches (protectedFn G2) S2) (G1.n + G1.edges.length)) (pinSwitches (protectedFn G1) S1)`! -/
theorem disjoint_split_phi_and_equiv {G : FinGraph} {V1 : List Nat}
    (hV1_nd : V1.Nodup) (hV1_lt : ∀ v ∈ V1, v < G.n)
    (hV1_pos : 1 ≤ V1.length) (hV1_lt_n : V1.length < G.n)
    (hV1_closed : ∀ v ∈ V1, ∀ w, G.adj v w → w ∈ V1) :
    let V2 := (List.range G.n).filter (fun v => !V1.contains v)
    let hV2_nd : V2.Nodup := nodup_filter _ List.nodup_range
    let hV2_lt : ∀ v ∈ V2, v < G.n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
    let G1 := G.inducedSubgraph V1 hV1_nd hV1_lt
    let G2 := G.inducedSubgraph V2 hV2_nd hV2_lt
    1 ≤ G1.n ∧ 1 ≤ G2.n ∧
    G1.n + G2.n = G.n ∧
    G1.edges.length + G2.edges.length = G.edges.length ∧
    G1.nu + G2.nu = G.nu ∧
    G1.phi + G2.phi + 1 = G.phi ∧
    ∀ {S : List Nat}, ValidPinnedSet G S →
      let S1 := (S.filter (fun v => V1.contains v)).map (findPosAux V1 0)
      let S2 := (S.filter (fun v => !V1.contains v)).map (findPosAux V2 0)
      ValidPinnedSet G1 S1 ∧ ValidPinnedSet G2 S2 ∧
      S1.length + S2.length = S.length ∧
      ∃ φ : Nat → Nat, ∀ env : Nat → Bool,
        pinSwitches (protectedFn G) S (fun y => env (φ y)) =
        conj (shiftFn (G1.n + G1.edges.length) (pinSwitches (protectedFn G2) S2))
             (pinSwitches (protectedFn G1) S1) env := by
  intro V2 hV2_nd hV2_lt G1 G2
  have hV2_mem : ∀ v, v ∈ V2 ↔ v < G.n ∧ v ∉ V1 := fun v => by simp [V2]
  have hV2_closed : ∀ v ∈ V2, ∀ w, G.adj v w → w ∈ V2 := fun v hv w hvw =>
    (hV2_mem w).mpr ⟨(adj_lt hvw).2, fun hw1 => ((hV2_mem v).mp hv).2 (hV1_closed w hw1 v (adj_symm hvw))⟩
  -- 1. Vertex count: `G1.n + G2.n = G.n`
  have hV1_eq_filt : ((List.range G.n).filter (fun v => V1.contains v)).length = V1.length :=
    nodup_length_eq (nodup_filter _ List.nodup_range) hV1_nd (fun v => by
      simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
      exact ⟨fun h => h.2, fun h => ⟨hV1_lt v h, h⟩⟩)
  have hfilt_split : ((List.range G.n).filter (fun v => V1.contains v)).length + V2.length = G.n := by
    have haux : ∀ (L : List Nat) (p : Nat → Bool),
        (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    simpa [V2, List.length_range] using haux (List.range G.n) (fun v => V1.contains v)
  have hGn : G1.n + G2.n = G.n := by change V1.length + V2.length = G.n; omega
  have hG1_pos : 1 ≤ G1.n := hV1_pos
  have hG2_pos : 1 ≤ G2.n := by change 1 ≤ V2.length; omega
  -- 2. Edge partition: every edge of `G` has EITHER both endpoints in `V1` OR both in `V2`!
  have hedge_side : ∀ e ∈ G.edges, (e.1 ∈ V1 ∧ e.2 ∈ V1) ∨ (e.1 ∈ V2 ∧ e.2 ∈ V2) := by
    intro e he
    have hadj : G.adj e.1 e.2 := Or.inl he
    by_cases h1 : e.1 ∈ V1
    · exact Or.inl ⟨h1, hV1_closed e.1 h1 e.2 hadj⟩
    · have hv1 : e.1 ∈ V2 := (hV2_mem e.1).mpr ⟨(G.wf_lt e he).1, h1⟩
      exact Or.inr ⟨hv1, hV2_closed e.1 hv1 e.2 hadj⟩
  have hE1_eq : G.edges.filter (fun e => V1.contains e.1 && V1.contains e.2) =
      G.edges.filter (fun e => V1.contains e.1) := by
    have haux : ∀ L : List (Nat × Nat), (∀ e ∈ L, e.1 ∈ V1 → e.2 ∈ V1) →
        L.filter (fun e => V1.contains e.1 && V1.contains e.2) = L.filter (fun e => V1.contains e.1) := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons e r ih =>
        intro hc; simp only [List.filter_cons]
        have hih := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
        by_cases h1 : e.1 ∈ V1
        · have h2 := hc e (List.mem_cons_self ..) h1
          have hc1 : V1.contains e.1 = true := List.contains_iff_mem.mpr h1
          have hc2 : V1.contains e.2 = true := List.contains_iff_mem.mpr h2
          simp only [hc1, hc2, Bool.and_true, ite_true]; rw [hih]
        · have hc1 : V1.contains e.1 = false := by cases hc' : V1.contains e.1; rfl; exact (h1 (List.contains_iff_mem.mp hc')).elim
          simp only [hc1, Bool.false_and, Bool.false_eq_true, ite_false]; exact hih
    exact haux G.edges (fun e he h1 => hV1_closed e.1 h1 e.2 (Or.inl he))
  have hE2_eq : G.edges.filter (fun e => V2.contains e.1 && V2.contains e.2) =
      G.edges.filter (fun e => !V1.contains e.1) := by
    have haux : ∀ L : List (Nat × Nat), (∀ e ∈ L, (e.1 ∈ V1 ∧ e.2 ∈ V1) ∨ (e.1 ∈ V2 ∧ e.2 ∈ V2)) →
        L.filter (fun e => V2.contains e.1 && V2.contains e.2) = L.filter (fun e => !V1.contains e.1) := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons e r ih =>
        intro hc; simp only [List.filter_cons]
        have hih := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
        rcases hc e (List.mem_cons_self ..) with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hn1 : e.1 ∉ V2 := fun hm => ((hV2_mem e.1).mp hm).2 h1
          have hc1 : V1.contains e.1 = true := List.contains_iff_mem.mpr h1
          have hc2 : V2.contains e.1 = false := by cases hc' : V2.contains e.1; rfl; exact (hn1 (List.contains_iff_mem.mp hc')).elim
          simp only [hc1, hc2, Bool.false_and, Bool.not_true, Bool.false_eq_true, ite_false]; exact hih
        · have hn1 : e.1 ∉ V1 := ((hV2_mem e.1).mp h1).2
          have hc1 : V1.contains e.1 = false := by cases hc' : V1.contains e.1; rfl; exact (hn1 (List.contains_iff_mem.mp hc')).elim
          have hc2 : V2.contains e.1 = true := List.contains_iff_mem.mpr h1
          have hc3 : V2.contains e.2 = true := List.contains_iff_mem.mpr h2
          simp only [hc1, hc2, hc3, Bool.and_true, Bool.not_false, ite_true]; rw [hih]
    exact haux G.edges hedge_side
  have hGe : G1.edges.length + G2.edges.length = G.edges.length := by
    have h1 : G1.edges.length = (G.edges.filter (fun e => V1.contains e.1 && V1.contains e.2)).length := by
      simp [G1, FinGraph.inducedSubgraph]
    have h2 : G2.edges.length = (G.edges.filter (fun e => V2.contains e.1 && V2.contains e.2)).length := by
      simp [G2, FinGraph.inducedSubgraph]
    rw [h1, h2, hE1_eq, hE2_eq]
    have haux : ∀ (L : List (Nat × Nat)) (p : Nat × Nat → Bool),
        (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    exact haux G.edges (fun e => V1.contains e.1)
  -- Helper: edge lookup bijections between `G1.edges ⊔ G2.edges` and `G.edges`!
  have hfind_inj : ∀ {V : List Nat}, V.Nodup → ∀ a ∈ V, ∀ b ∈ V, findPosAux V 0 a = findPosAux V 0 b → a = b := by
    intro V hnd a ha b hb hfp
    rcases List.getElem_of_mem ha with ⟨ia, hia, rfl⟩
    rcases List.getElem_of_mem hb with ⟨ib, hib, rfl⟩
    have h1 := findPosAux_get hnd 0 ia hia
    have h2 := findPosAux_get hnd 0 ib hib
    have : ia = ib := by omega
    congr 1
  have hfind_get : ∀ {V : List Nat}, V.Nodup → ∀ v ∈ V, ∃ (hv : findPosAux V 0 v < V.length), V[findPosAux V 0 v]'hv = v := by
    intro V hnd v hv
    rcases List.getElem_of_mem hv with ⟨iv, hiv, rfl⟩
    have hp := findPosAux_get hnd 0 iv hiv
    exact ⟨by omega, by congr 1; omega⟩
  -- 3. Matching number: `G1.nu + G2.nu = G.nu`!
  have hnu : G1.nu + G2.nu = G.nu := by
    have hge : G1.nu + G2.nu ≤ G.nu := by
      rcases exists_max_matching G1 with ⟨M1, hM1, hM1_len⟩
      rcases exists_max_matching G2 with ⟨M2, hM2, hM2_len⟩
      let eOrig1 (i : Nat) : Nat :=
        if hi : i < G1.edges.length then
          let e := G1.edges[i]'hi
          let u := V1.getD e.1 0
          let v := V1.getD e.2 0
          findPosPoly G.edges 0 (u, v)
        else 0
      let eOrig2 (i : Nat) : Nat :=
        if hi : i < G2.edges.length then
          let e := G2.edges[i]'hi
          let u := V2.getD e.1 0
          let v := V2.getD e.2 0
          findPosPoly G.edges 0 (u, v)
        else 0
      have he1_spec : ∀ i (hi : i < G1.edges.length),
          ∃ (h : eOrig1 i < G.edges.length),
            (G.edges[eOrig1 i]'h).1 ∈ V1 ∧ (G.edges[eOrig1 i]'h).2 ∈ V1 ∧
            G.edges[eOrig1 i]'h = (V1.getD (G1.edges[i]'hi).1 0, V1.getD (G1.edges[i]'hi).2 0) := by
        intro i hi
        have hif : i < (G.edges.filter (fun e => V1.contains e.1 && V1.contains e.2)).length := by
          simpa [G1, FinGraph.inducedSubgraph, List.length_map] using hi
        let ef := (G.edges.filter (fun e => V1.contains e.1 && V1.contains e.2))[i]'hif
        have hef_mem : ef ∈ G.edges := (List.mem_filter.mp (List.getElem_mem hif)).1
        have hef_V1 : ef.1 ∈ V1 ∧ ef.2 ∈ V1 := by
          have := (List.mem_filter.mp (List.getElem_mem hif)).2; simp at this; exact this
        have hG1i : G1.edges[i]'hi = (findPosAux V1 0 ef.1, findPosAux V1 0 ef.2) := by
          simp [G1, FinGraph.inducedSubgraph, ef]
        rcases hfind_get hV1_nd ef.1 hef_V1.1 with ⟨hp1, hg1⟩
        rcases hfind_get hV1_nd ef.2 hef_V1.2 with ⟨hp2, hg2⟩
        have heq_ef : (V1.getD (G1.edges[i]'hi).1 0, V1.getD (G1.edges[i]'hi).2 0) = ef := by
          rw [hG1i]; dsimp only
          rw [getD_eq_getElem V1 _ 0 hp1, getD_eq_getElem V1 _ 0 hp2, hg1, hg2]
        rcases findPosPoly_get_mem G.wf_nodup hef_mem with ⟨hfp, hgf⟩
        have heo : eOrig1 i = findPosPoly G.edges 0 ef := by simp only [eOrig1, hi, dite_true, heq_ef]
        refine ⟨by rw [heo]; exact hfp, ?_, ?_, ?_⟩
        · have : G.edges[eOrig1 i]'(by rw [heo]; exact hfp) = ef := by simp only [heo]; exact hgf
          rw [this]; exact hef_V1.1
        · have : G.edges[eOrig1 i]'(by rw [heo]; exact hfp) = ef := by simp only [heo]; exact hgf
          rw [this]; exact hef_V1.2
        · rw [heq_ef]; simp only [heo]; exact hgf
      have he2_spec : ∀ i (hi : i < G2.edges.length),
          ∃ (h : eOrig2 i < G.edges.length),
            (G.edges[eOrig2 i]'h).1 ∈ V2 ∧ (G.edges[eOrig2 i]'h).2 ∈ V2 ∧
            G.edges[eOrig2 i]'h = (V2.getD (G2.edges[i]'hi).1 0, V2.getD (G2.edges[i]'hi).2 0) := by
        intro i hi
        have hif : i < (G.edges.filter (fun e => V2.contains e.1 && V2.contains e.2)).length := by
          simpa [G2, FinGraph.inducedSubgraph, List.length_map] using hi
        let ef := (G.edges.filter (fun e => V2.contains e.1 && V2.contains e.2))[i]'hif
        have hef_mem : ef ∈ G.edges := (List.mem_filter.mp (List.getElem_mem hif)).1
        have hef_V2 : ef.1 ∈ V2 ∧ ef.2 ∈ V2 := by
          have := (List.mem_filter.mp (List.getElem_mem hif)).2; simp at this; exact this
        have hG2i : G2.edges[i]'hi = (findPosAux V2 0 ef.1, findPosAux V2 0 ef.2) := by
          simp [G2, FinGraph.inducedSubgraph, ef]
        rcases hfind_get hV2_nd ef.1 hef_V2.1 with ⟨hp1, hg1⟩
        rcases hfind_get hV2_nd ef.2 hef_V2.2 with ⟨hp2, hg2⟩
        have heq_ef : (V2.getD (G2.edges[i]'hi).1 0, V2.getD (G2.edges[i]'hi).2 0) = ef := by
          rw [hG2i]; dsimp only
          rw [getD_eq_getElem V2 _ 0 hp1, getD_eq_getElem V2 _ 0 hp2, hg1, hg2]
        rcases findPosPoly_get_mem G.wf_nodup hef_mem with ⟨hfp, hgf⟩
        have heo : eOrig2 i = findPosPoly G.edges 0 ef := by simp only [eOrig2, hi, dite_true, heq_ef]
        refine ⟨by rw [heo]; exact hfp, ?_, ?_, ?_⟩
        · have : G.edges[eOrig2 i]'(by rw [heo]; exact hfp) = ef := by simp only [heo]; exact hgf
          rw [this]; exact hef_V2.1
        · have : G.edges[eOrig2 i]'(by rw [heo]; exact hfp) = ef := by simp only [heo]; exact hgf
          rw [this]; exact hef_V2.2
        · rw [heq_ef]; simp only [heo]; exact hgf
      have hgetD_inj : ∀ {V : List Nat}, V.Nodup → ∀ a < V.length, ∀ b < V.length, V.getD a 0 = V.getD b 0 → a = b := by
        intro V hnd a ha b hb hEq
        rw [getD_eq_getElem V a 0 ha, getD_eq_getElem V b 0 hb] at hEq
        exact nodup_getElem_inj hnd ha hb hEq
      have he1_inj : ∀ i1 (h1 : i1 < G1.edges.length), ∀ i2 (h2 : i2 < G1.edges.length), eOrig1 i1 = eOrig1 i2 → i1 = i2 := by
        intro i1 h1 i2 h2 heq
        rcases he1_spec i1 h1 with ⟨ho1, _, _, hg1⟩
        rcases he1_spec i2 h2 with ⟨ho2, _, _, hg2⟩
        have hp : (V1.getD (G1.edges[i1]'h1).1 0, V1.getD (G1.edges[i1]'h1).2 0) =
                  (V1.getD (G1.edges[i2]'h2).1 0, V1.getD (G1.edges[i2]'h2).2 0) := by
          rw [← hg1, ← hg2]; congr 1
        have hw1 := G1.wf_lt _ (List.getElem_mem h1); have hw2 := G1.wf_lt _ (List.getElem_mem h2)
        have hfst := hgetD_inj hV1_nd _ hw1.1 _ hw2.1 (congrArg Prod.fst hp)
        have hsnd := hgetD_inj hV1_nd _ hw1.2.1 _ hw2.2.1 (congrArg Prod.snd hp)
        exact nodup_getElem_inj G1.wf_nodup h1 h2 (Prod.ext hfst hsnd)
      have he2_inj : ∀ i1 (h1 : i1 < G2.edges.length), ∀ i2 (h2 : i2 < G2.edges.length), eOrig2 i1 = eOrig2 i2 → i1 = i2 := by
        intro i1 h1 i2 h2 heq
        rcases he2_spec i1 h1 with ⟨ho1, _, _, hg1⟩
        rcases he2_spec i2 h2 with ⟨ho2, _, _, hg2⟩
        have hp : (V2.getD (G2.edges[i1]'h1).1 0, V2.getD (G2.edges[i1]'h1).2 0) =
                  (V2.getD (G2.edges[i2]'h2).1 0, V2.getD (G2.edges[i2]'h2).2 0) := by
          rw [← hg1, ← hg2]; congr 1
        have hw1 := G2.wf_lt _ (List.getElem_mem h1); have hw2 := G2.wf_lt _ (List.getElem_mem h2)
        have hfst := hgetD_inj hV2_nd _ hw1.1 _ hw2.1 (congrArg Prod.fst hp)
        have hsnd := hgetD_inj hV2_nd _ hw1.2.1 _ hw2.2.1 (congrArg Prod.snd hp)
        exact nodup_getElem_inj G2.wf_nodup h1 h2 (Prod.ext hfst hsnd)
      let M := M1.map eOrig1 ++ M2.map eOrig2
      have hM_nd1 : (M1.map eOrig1).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < G1.edges.length) → (L.map eOrig1).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hlt; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            exact hnd.1 ((he1_inj b (hlt b (List.mem_cons_of_mem _ hb)) a (hlt a (List.mem_cons_self ..)) hba) ▸ hb)
        exact haux M1 hM1.1 hM1.2.1
      have hM_nd2 : (M2.map eOrig2).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (∀ i ∈ L, i < G2.edges.length) → (L.map eOrig2).Nodup := by
          intro L; induction L with
          | nil => intro _ _; exact List.nodup_nil
          | cons a r ih =>
            intro hnd hlt; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
            exact hnd.1 ((he2_inj b (hlt b (List.mem_cons_of_mem _ hb)) a (hlt a (List.mem_cons_self ..)) hba) ▸ hb)
        exact haux M2 hM2.1 hM2.2.1
      have hM_valid : G.IsMatching M := by
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_append]; refine ⟨hM_nd1, hM_nd2, fun a ha b hb heq => ?_⟩
          rcases List.mem_map.mp ha with ⟨i1, hi1, rfl⟩
          rcases List.mem_map.mp hb with ⟨i2, hi2, rfl⟩
          rcases he1_spec i1 (hM1.2.1 i1 hi1) with ⟨ho1, hv1, _, _⟩
          rcases he2_spec i2 (hM2.2.1 i2 hi2) with ⟨ho2, hv2, _, _⟩
          have hsame : G.edges[eOrig1 i1]'ho1 = G.edges[eOrig2 i2]'ho2 := by congr 1
          rw [hsame] at hv1; exact ((hV2_mem _).mp hv2).2 hv1
        · intro j hj; rw [List.mem_append] at hj
          rcases hj with hj | hj
          · rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩; exact (he1_spec i (hM1.2.1 i hi)).1
          · rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩; exact (he2_spec i (hM2.2.1 i hi)).1
        · intro j1 hj1 j2 hj2 hne h1 h2
          rw [List.mem_append] at hj1 hj2
          rcases hj1 with hj1 | hj1 <;> rcases hj2 with hj2 | hj2
          · rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
            have hi1_lt := hM1.2.1 i1 hi1; have hi2_lt := hM1.2.1 i2 hi2
            have hi_ne : i1 ≠ i2 := fun e => hne (congrArg eOrig1 e)
            have hd := hM1.2.2 i1 hi1 i2 hi2 hi_ne hi1_lt hi2_lt
            rcases he1_spec i1 hi1_lt with ⟨_, _, _, hg1⟩; rcases he1_spec i2 hi2_lt with ⟨_, _, _, hg2⟩
            have hw1 := G1.wf_lt _ (List.getElem_mem hi1_lt); have hw2 := G1.wf_lt _ (List.getElem_mem hi2_lt)
            rw [hg1, hg2]; dsimp only
            exact ⟨fun e => hd.1 (hgetD_inj hV1_nd _ hw1.1 _ hw2.1 e),
                   fun e => hd.2.1 (hgetD_inj hV1_nd _ hw1.1 _ hw2.2.1 e),
                   fun e => hd.2.2.1 (hgetD_inj hV1_nd _ hw1.2.1 _ hw2.1 e),
                   fun e => hd.2.2.2 (hgetD_inj hV1_nd _ hw1.2.1 _ hw2.2.1 e)⟩
          · rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
            rcases he1_spec i1 (hM1.2.1 i1 hi1) with ⟨_, ha1, ha2, _⟩
            rcases he2_spec i2 (hM2.2.1 i2 hi2) with ⟨_, hb1, hb2, _⟩
            exact ⟨fun e => ((hV2_mem _).mp hb1).2 (e ▸ ha1), fun e => ((hV2_mem _).mp hb2).2 (e ▸ ha1),
                   fun e => ((hV2_mem _).mp hb1).2 (e ▸ ha2), fun e => ((hV2_mem _).mp hb2).2 (e ▸ ha2)⟩
          · rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
            rcases he2_spec i1 (hM2.2.1 i1 hi1) with ⟨_, ha1, ha2, _⟩
            rcases he1_spec i2 (hM1.2.1 i2 hi2) with ⟨_, hb1, hb2, _⟩
            exact ⟨fun e => ((hV2_mem _).mp ha1).2 (e.symm ▸ hb1), fun e => ((hV2_mem _).mp ha1).2 (e.symm ▸ hb2),
                   fun e => ((hV2_mem _).mp ha2).2 (e.symm ▸ hb1), fun e => ((hV2_mem _).mp ha2).2 (e.symm ▸ hb2)⟩
          · rcases List.mem_map.mp hj1 with ⟨i1, hi1, rfl⟩; rcases List.mem_map.mp hj2 with ⟨i2, hi2, rfl⟩
            have hi1_lt := hM2.2.1 i1 hi1; have hi2_lt := hM2.2.1 i2 hi2
            have hi_ne : i1 ≠ i2 := fun e => hne (congrArg eOrig2 e)
            have hd := hM2.2.2 i1 hi1 i2 hi2 hi_ne hi1_lt hi2_lt
            rcases he2_spec i1 hi1_lt with ⟨_, _, _, hg1⟩; rcases he2_spec i2 hi2_lt with ⟨_, _, _, hg2⟩
            have hw1 := G2.wf_lt _ (List.getElem_mem hi1_lt); have hw2 := G2.wf_lt _ (List.getElem_mem hi2_lt)
            rw [hg1, hg2]; dsimp only
            exact ⟨fun e => hd.1 (hgetD_inj hV2_nd _ hw1.1 _ hw2.1 e),
                   fun e => hd.2.1 (hgetD_inj hV2_nd _ hw1.1 _ hw2.2.1 e),
                   fun e => hd.2.2.1 (hgetD_inj hV2_nd _ hw1.2.1 _ hw2.1 e),
                   fun e => hd.2.2.2 (hgetD_inj hV2_nd _ hw1.2.1 _ hw2.2.1 e)⟩
      have hle := matching_le_nu hM_valid
      simp only [M, List.length_append, List.length_map, hM1_len, hM2_len] at hle; exact hle
    -- Project any max matching `M` of `G` into matchings `M1` of `G1` and `M2` of `G2`!
    have hle : G.nu ≤ G1.nu + G2.nu := by
      rcases exists_max_matching G with ⟨M, hM, hM_len⟩
      let isV1Edge (j : Nat) : Bool := if hj : j < G.edges.length then V1.contains (G.edges[j]'hj).1 else false
      let M1G := M.filter isV1Edge
      let M2G := M.filter (fun j => !isV1Edge j)
      have hM_split : M1G.length + M2G.length = M.length := by
        have haux : ∀ (L : List Nat) (p : Nat → Bool),
            (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
          intro L p; induction L with
          | nil => rfl
          | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
        exact haux M isV1Edge
      let map1 (j : Nat) : Nat :=
        if hj : j < G.edges.length then
          findPosPoly G1.edges 0 (findPosAux V1 0 (G.edges[j]'hj).1, findPosAux V1 0 (G.edges[j]'hj).2)
        else 0
      let map2 (j : Nat) : Nat :=
        if hj : j < G.edges.length then
          findPosPoly G2.edges 0 (findPosAux V2 0 (G.edges[j]'hj).1, findPosAux V2 0 (G.edges[j]'hj).2)
        else 0
      have hproj1 : ∀ j ∈ M1G, ∃ (hj : j < G.edges.length) (h1 : map1 j < G1.edges.length),
          (G.edges[j]'hj).1 ∈ V1 ∧ (G.edges[j]'hj).2 ∈ V1 ∧
          G1.edges[map1 j]'h1 = (findPosAux V1 0 (G.edges[j]'hj).1, findPosAux V1 0 (G.edges[j]'hj).2) := by
        intro j hjF
        rcases List.mem_filter.mp hjF with ⟨hjM, hv1b⟩
        have hj := hM.2.1 j hjM
        simp only [isV1Edge, hj, dite_true, List.contains_iff_mem] at hv1b
        have hv2b : (G.edges[j]'hj).2 ∈ V1 := hV1_closed _ hv1b _ (Or.inl (List.getElem_mem hj))
        have hmem1 : (findPosAux V1 0 (G.edges[j]'hj).1, findPosAux V1 0 (G.edges[j]'hj).2) ∈ G1.edges := by
          simp only [G1, FinGraph.inducedSubgraph, List.mem_map, List.mem_filter]
          exact ⟨G.edges[j]'hj, ⟨List.getElem_mem hj, by simp [hv1b, hv2b]⟩, rfl⟩
        rcases findPosPoly_get_mem G1.wf_nodup hmem1 with ⟨hfp, hgf⟩
        have hm1 : map1 j = findPosPoly G1.edges 0 (findPosAux V1 0 (G.edges[j]'hj).1, findPosAux V1 0 (G.edges[j]'hj).2) := by
          simp [map1, hj]
        exact ⟨hj, by rw [hm1]; exact hfp, hv1b, hv2b, by simp only [hm1]; exact hgf⟩
      have hproj2 : ∀ j ∈ M2G, ∃ (hj : j < G.edges.length) (h2 : map2 j < G2.edges.length),
          (G.edges[j]'hj).1 ∈ V2 ∧ (G.edges[j]'hj).2 ∈ V2 ∧
          G2.edges[map2 j]'h2 = (findPosAux V2 0 (G.edges[j]'hj).1, findPosAux V2 0 (G.edges[j]'hj).2) := by
        intro j hjF
        rcases List.mem_filter.mp hjF with ⟨hjM, hv1b⟩
        have hj := hM.2.1 j hjM
        have hnot1 : (G.edges[j]'hj).1 ∉ V1 := by
          intro hm
          simp only [isV1Edge, hj, dite_true, Bool.not_eq_true'] at hv1b
          rw [List.contains_iff_mem.mpr hm] at hv1b; cases hv1b
        have hside := (hedge_side (G.edges[j]'hj) (List.getElem_mem hj)).resolve_left (fun h => hnot1 h.1)
        have hmem2 : (findPosAux V2 0 (G.edges[j]'hj).1, findPosAux V2 0 (G.edges[j]'hj).2) ∈ G2.edges := by
          simp only [G2, FinGraph.inducedSubgraph, List.mem_map, List.mem_filter]
          exact ⟨G.edges[j]'hj, ⟨List.getElem_mem hj, by simp [hside.1, hside.2]⟩, rfl⟩
        rcases findPosPoly_get_mem G2.wf_nodup hmem2 with ⟨hfp, hgf⟩
        have hm2 : map2 j = findPosPoly G2.edges 0 (findPosAux V2 0 (G.edges[j]'hj).1, findPosAux V2 0 (G.edges[j]'hj).2) := by
          simp [map2, hj]
        exact ⟨hj, by rw [hm2]; exact hfp, hside.1, hside.2, by simp only [hm2]; exact hgf⟩
      have hM1_match : G1.IsMatching (M1G.map map1) := by
        have hmap1_inj : ∀ j1 ∈ M1G, ∀ j2 ∈ M1G, map1 j1 = map1 j2 → j1 = j2 := by
          intro j1 h1 j2 h2 heq
          rcases hproj1 j1 h1 with ⟨hj1, hm1, ha1, ha2, hg1⟩
          rcases hproj1 j2 h2 with ⟨hj2, hm2, hb1, hb2, hg2⟩
          have hp : (findPosAux V1 0 (G.edges[j1]'hj1).1, findPosAux V1 0 (G.edges[j1]'hj1).2) =
                    (findPosAux V1 0 (G.edges[j2]'hj2).1, findPosAux V1 0 (G.edges[j2]'hj2).2) := by
            rw [← hg1, ← hg2]; congr 1
          have hf1 := hfind_inj hV1_nd _ ha1 _ hb1 (congrArg Prod.fst hp)
          have hf2 := hfind_inj hV1_nd _ ha2 _ hb2 (congrArg Prod.snd hp)
          exact nodup_getElem_inj G.wf_nodup hj1 hj2 (Prod.ext hf1 hf2)
        refine ⟨?_, fun k hk => by rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩; exact (hproj1 j hj).2.1, ?_⟩
        · have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j ∈ M1G) → (L.map map1).Nodup := by
            intro L; induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons a r ih =>
              intro hnd hsub; rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
              rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
              exact hnd.1 ((hmap1_inj b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hba) ▸ hb)
          exact haux M1G (nodup_filter _ hM.1) (fun _ h => h)
        · intro k1 hk1 k2 hk2 hne h1 h2
          rcases List.mem_map.mp hk1 with ⟨j1, hj1F, rfl⟩; rcases List.mem_map.mp hk2 with ⟨j2, hj2F, rfl⟩
          rcases hproj1 j1 hj1F with ⟨hj1, _, ha1, ha2, hg1⟩
          rcases hproj1 j2 hj2F with ⟨hj2, _, hb1, hb2, hg2⟩
          have hj_ne : j1 ≠ j2 := fun e => hne (congrArg map1 e)
          have hd := hM.2.2 j1 (List.mem_filter.mp hj1F).1 j2 (List.mem_filter.mp hj2F).1 hj_ne hj1 hj2
          rw [hg1, hg2]; dsimp only
          exact ⟨fun e => hd.1 (hfind_inj hV1_nd _ ha1 _ hb1 e),
                 fun e => hd.2.1 (hfind_inj hV1_nd _ ha1 _ hb2 e),
                 fun e => hd.2.2.1 (hfind_inj hV1_nd _ ha2 _ hb1 e),
                 fun e => hd.2.2.2 (hfind_inj hV1_nd _ ha2 _ hb2 e)⟩
      have hM2_match : G2.IsMatching (M2G.map map2) := by
        have hmap2_inj : ∀ j1 ∈ M2G, ∀ j2 ∈ M2G, map2 j1 = map2 j2 → j1 = j2 := by
          intro j1 h1 j2 h2 heq
          rcases hproj2 j1 h1 with ⟨hj1, hm1, ha1, ha2, hg1⟩
          rcases hproj2 j2 h2 with ⟨hj2, hm2, hb1, hb2, hg2⟩
          have hp : (findPosAux V2 0 (G.edges[j1]'hj1).1, findPosAux V2 0 (G.edges[j1]'hj1).2) =
                    (findPosAux V2 0 (G.edges[j2]'hj2).1, findPosAux V2 0 (G.edges[j2]'hj2).2) := by
            rw [← hg1, ← hg2]; congr 1
          have hf1 := hfind_inj hV2_nd _ ha1 _ hb1 (congrArg Prod.fst hp)
          have hf2 := hfind_inj hV2_nd _ ha2 _ hb2 (congrArg Prod.snd hp)
          exact nodup_getElem_inj G.wf_nodup hj1 hj2 (Prod.ext hf1 hf2)
        refine ⟨?_, fun k hk => by rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩; exact (hproj2 j hj).2.1, ?_⟩
        · have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j ∈ M2G) → (L.map map2).Nodup := by
            intro L; induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons a r ih =>
              intro hnd hsub; rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
              rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
              exact hnd.1 ((hmap2_inj b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hba) ▸ hb)
          exact haux M2G (nodup_filter _ hM.1) (fun _ h => h)
        · intro k1 hk1 k2 hk2 hne h1 h2
          rcases List.mem_map.mp hk1 with ⟨j1, hj1F, rfl⟩; rcases List.mem_map.mp hk2 with ⟨j2, hj2F, rfl⟩
          rcases hproj2 j1 hj1F with ⟨hj1, _, ha1, ha2, hg1⟩
          rcases hproj2 j2 hj2F with ⟨hj2, _, hb1, hb2, hg2⟩
          have hj_ne : j1 ≠ j2 := fun e => hne (congrArg map2 e)
          have hd := hM.2.2 j1 (List.mem_filter.mp hj1F).1 j2 (List.mem_filter.mp hj2F).1 hj_ne hj1 hj2
          rw [hg1, hg2]; dsimp only
          exact ⟨fun e => hd.1 (hfind_inj hV2_nd _ ha1 _ hb1 e),
                 fun e => hd.2.1 (hfind_inj hV2_nd _ ha1 _ hb2 e),
                 fun e => hd.2.2.1 (hfind_inj hV2_nd _ ha2 _ hb1 e),
                 fun e => hd.2.2.2 (hfind_inj hV2_nd _ ha2 _ hb2 e)⟩
      have h1 := matching_le_nu hM1_match
      have h2 := matching_le_nu hM2_match
      simp only [List.length_map] at h1 h2; omega
    omega
  -- 4. `G1.phi + G2.phi + 1 = G.phi`
  have hphi : G1.phi + G2.phi + 1 = G.phi := by
    have h1 := two_mul_nu_le_n G1; have h2 := two_mul_nu_le_n G2
    unfold FinGraph.phi; omega
  refine ⟨hG1_pos, hG2_pos, hGn, hGe, hnu, hphi, ?_⟩
  -- 5. ValidPinnedSet splitting + exact `conj (shiftFn M1 (G2, S2)) (G1, S1)` var-equiv!
  intro S hS S1 S2
  have hS1_nd : S1.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ∈ V1) → (L.map (findPosAux V1 0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hnd.1 ((hfind_inj hV1_nd b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hba) ▸ hb)
    exact haux _ (nodup_filter _ hS.1) (fun v hv => List.contains_iff_mem.mp (List.mem_filter.mp hv).2)
  have hS2_nd : S2.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ v ∈ L, v ∈ V2) → (L.map (findPosAux V2 0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact hnd.1 ((hfind_inj hV2_nd b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hba) ▸ hb)
    exact haux _ (nodup_filter _ hS.1) (fun v hv => (hV2_mem v).mpr
      ⟨(hS.2 v (List.mem_filter.mp hv).1).1, by simpa using (List.mem_filter.mp hv).2⟩)
  have hS1_valid : ValidPinnedSet G1 S1 := by
    refine ⟨hS1_nd, fun u hu => ?_⟩
    rcases List.mem_map.mp hu with ⟨v, hvF, rfl⟩
    have hvS := (List.mem_filter.mp hvF).1
    have hv1 : v ∈ V1 := List.contains_iff_mem.mp (List.mem_filter.mp hvF).2
    rcases hfind_get hV1_nd v hv1 with ⟨hpv, hgv⟩
    rcases (hS.2 v hvS).2.2 with ⟨w, _, hvw, hw_deg⟩
    have hw1 : w ∈ V1 := hV1_closed v hv1 w hvw
    rcases hfind_get hV1_nd w hw1 with ⟨hpw, hgw⟩
    refine ⟨hpv, ?_, findPosAux V1 0 w, hpw, (inducedSubgraph_adj hpv hpw).mpr (by rw [hgv, hgw]; exact hvw), ?_⟩
    · rw [inducedSubgraph_deg_eq_of_closed hpv (fun z hz => hV1_closed _ (List.getElem_mem hpv) z hz), hgv]
      exact (hS.2 v hvS).2.1
    · rw [inducedSubgraph_deg_eq_of_closed hpw (fun z hz => hV1_closed _ (List.getElem_mem hpw) z hz), hgw, hw_deg]
  have hS2_valid : ValidPinnedSet G2 S2 := by
    refine ⟨hS2_nd, fun u hu => ?_⟩
    rcases List.mem_map.mp hu with ⟨v, hvF, rfl⟩
    have hvS := (List.mem_filter.mp hvF).1
    have hv2 : v ∈ V2 := (hV2_mem v).mpr ⟨(hS.2 v hvS).1, by simpa using (List.mem_filter.mp hvF).2⟩
    rcases hfind_get hV2_nd v hv2 with ⟨hpv, hgv⟩
    rcases (hS.2 v hvS).2.2 with ⟨w, _, hvw, hw_deg⟩
    have hw2 : w ∈ V2 := hV2_closed v hv2 w hvw
    rcases hfind_get hV2_nd w hw2 with ⟨hpw, hgw⟩
    refine ⟨hpv, ?_, findPosAux V2 0 w, hpw, (inducedSubgraph_adj hpv hpw).mpr (by rw [hgv, hgw]; exact hvw), ?_⟩
    · rw [inducedSubgraph_deg_eq_of_closed hpv (fun z hz => hV2_closed _ (List.getElem_mem hpv) z hz), hgv]
      exact (hS.2 v hvS).2.1
    · rw [inducedSubgraph_deg_eq_of_closed hpw (fun z hz => hV2_closed _ (List.getElem_mem hpw) z hz), hgw, hw_deg]
  have hS_len : S1.length + S2.length = S.length := by
    simp only [S1, S2, List.length_map]
    have haux : ∀ (L : List Nat) (p : Nat → Bool),
        (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons a r ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    exact haux S (fun v => V1.contains v)
  -- Construct `φ` sending `G`-vars to `G1`-vars (`< M1`) and `G2`-vars (`≥ M1`)!
  let M1 := G1.n + G1.edges.length
  let φ : Nat → Nat := fun y =>
    if y < G.n then
      if V1.contains y then findPosAux V1 0 y else findPosAux V2 0 y + M1
    else
      let j := y - G.n
      if hj : j < G.edges.length then
        let e := G.edges[j]'hj
        if V1.contains e.1 then
          G1.n + findPosPoly G1.edges 0 (findPosAux V1 0 e.1, findPosAux V1 0 e.2)
        else
          G2.n + findPosPoly G2.edges 0 (findPosAux V2 0 e.1, findPosAux V2 0 e.2) + M1
      else y
  refine ⟨hS1_valid, hS2_valid, hS_len, φ, fun env => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [conj, shiftFn, Bool.and_eq_true, pinSwitches_eval]
  rw [protectedFn_iff, protectedFn_iff, protectedFn_iff]
  have hS1_iff : ∀ v ∈ V1, findPosAux V1 0 v ∈ S1 ↔ v ∈ S := fun v hv1 => by
    simp only [S1, List.mem_map, List.mem_filter, List.contains_iff_mem]
    constructor
    · rintro ⟨a, ⟨haS, ha1⟩, heq⟩; rw [← hfind_inj hV1_nd a ha1 v hv1 heq]; exact haS
    · intro hvS; exact ⟨v, ⟨hvS, hv1⟩, rfl⟩
  have hS2_iff : ∀ v ∈ V2, findPosAux V2 0 v ∈ S2 ↔ v ∈ S := fun v hv2 => by
    simp only [S2, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨a, ⟨haS, haNot1b⟩, heq⟩
      have haNot1 : a ∉ V1 := fun hm => by rw [List.contains_iff_mem.mpr hm] at haNot1b; cases haNot1b
      have ha2 : a ∈ V2 := (hV2_mem a).mpr ⟨(hS.2 a haS).1, haNot1⟩
      rw [← hfind_inj hV2_nd a ha2 v hv2 heq]; exact haS
    · intro hvS
      exact ⟨v, ⟨hvS, by simp [((hV2_mem v).mp hv2).2]⟩, rfl⟩
  have hge_notS : ∀ y, G.n ≤ y → y ∉ S := fun y hy hm => by have := (hS.2 y hm).1; omega
  have hge_notS1 : ∀ y, G1.n ≤ y → y ∉ S1 := fun y hy hm => by have := (hS1_valid.2 y hm).1; omega
  have hge_notS2 : ∀ y, G2.n ≤ y → y ∉ S2 := fun y hy hm => by have := (hS2_valid.2 y hm).1; omega
  constructor
  · intro hc
    constructor
    · -- `G2` clauses
      intro i hi
      let v := V2[i]'hi
      have hv2 : v ∈ V2 := List.getElem_mem hi
      have hv_lt : v < G.n := hV2_lt v hv2
      have hvNot1 : v ∉ V1 := ((hV2_mem v).mp hv2).2
      have hpi : findPosAux V2 0 v = i := by simpa using findPosAux_get hV2_nd 0 i hi
      rcases hc v hv_lt with hsw | ⟨j, hj, hinc, henv⟩
      · left
        by_cases hvS : v ∈ S
        · simp [hvS] at hsw
        · have hiNot : i ∉ S2 := fun hm => hvS ((hS2_iff v hv2).mp (hpi.symm ▸ hm))
          simp [hvS, φ, hv_lt, hvNot1, hpi] at hsw
          simp [hiNot]; exact hsw
      · have hside := (hedge_side (G.edges[j]'hj) (List.getElem_mem hj)).resolve_left (fun h => by
          rw [edgeIncident_iff] at hinc; rcases hinc with a | a <;> exact hvNot1 (a ▸ (by first | exact h.1 | exact h.2)))
        have he1_not1 : (G.edges[j]'hj).1 ∉ V1 := ((hV2_mem _).mp hside.1).2
        have hmem2 : (findPosAux V2 0 (G.edges[j]'hj).1, findPosAux V2 0 (G.edges[j]'hj).2) ∈ G2.edges := by
          simp only [G2, FinGraph.inducedSubgraph, List.mem_map, List.mem_filter]
          exact ⟨G.edges[j]'hj, ⟨List.getElem_mem hj, by simp [hside.1, hside.2]⟩, rfl⟩
        rcases findPosPoly_get_mem G2.wf_nodup hmem2 with ⟨hfp, hgf⟩
        right; refine ⟨_, hfp, ?_, ?_⟩
        · rw [hgf, edgeIncident_iff]; rw [edgeIncident_iff] at hinc
          rcases hinc with a | a
          · left; rw [← hpi, a]
          · right; rw [← hpi, a]
        · simp [hge_notS (G.n + j) (by omega), φ, show ¬ (G.n + j < G.n) by omega,
                Nat.add_sub_cancel_left, hj, he1_not1] at henv
          simp [hge_notS2 (G2.n + _) (by omega)]; exact henv
    · -- `G1` clauses
      intro i hi
      let v := V1[i]'hi
      have hv1 : v ∈ V1 := List.getElem_mem hi
      have hv_lt : v < G.n := hV1_lt v hv1
      have hpi : findPosAux V1 0 v = i := by simpa using findPosAux_get hV1_nd 0 i hi
      rcases hc v hv_lt with hsw | ⟨j, hj, hinc, henv⟩
      · left
        by_cases hvS : v ∈ S
        · simp [hvS] at hsw
        · have hiNot : i ∉ S1 := fun hm => hvS ((hS1_iff v hv1).mp (hpi.symm ▸ hm))
          simp [hvS, φ, hv_lt, hv1, hpi] at hsw
          simp [hiNot, hsw]
      · have hside := (hedge_side (G.edges[j]'hj) (List.getElem_mem hj)).resolve_right (fun h => by
          rw [edgeIncident_iff] at hinc; rcases hinc with a | a
          · exact ((hV2_mem _).mp h.1).2 (a ▸ hv1)
          · exact ((hV2_mem _).mp h.2).2 (a ▸ hv1))
        have hmem1 : (findPosAux V1 0 (G.edges[j]'hj).1, findPosAux V1 0 (G.edges[j]'hj).2) ∈ G1.edges := by
          simp only [G1, FinGraph.inducedSubgraph, List.mem_map, List.mem_filter]
          exact ⟨G.edges[j]'hj, ⟨List.getElem_mem hj, by simp [hside.1, hside.2]⟩, rfl⟩
        rcases findPosPoly_get_mem G1.wf_nodup hmem1 with ⟨hfp, hgf⟩
        right; refine ⟨_, hfp, ?_, ?_⟩
        · rw [hgf, edgeIncident_iff]; rw [edgeIncident_iff] at hinc
          rcases hinc with a | a
          · left; rw [← hpi, a]
          · right; rw [← hpi, a]
        · simp [hge_notS (G.n + j) (by omega), φ, show ¬ (G.n + j < G.n) by omega,
                Nat.add_sub_cancel_left, hj, hside.1] at henv
          simp [hge_notS1 (G1.n + _) (by omega), henv]
  · rintro ⟨hc2, hc1⟩ v hv
    by_cases hv1 : v ∈ V1
    · rcases hfind_get hV1_nd v hv1 with ⟨hpv, hgv⟩
      rcases hc1 _ hpv with hsw | ⟨k, hk, hinc, henv⟩
      · left
        by_cases hvS : v ∈ S
        · have h1 : findPosAux V1 0 v ∈ S1 := (hS1_iff v hv1).mpr hvS
          simp [h1] at hsw
        · have h1 : findPosAux V1 0 v ∉ S1 := fun hm => hvS ((hS1_iff v hv1).mp hm)
          simp [h1] at hsw
          simp [hvS, φ, hv, hv1, hsw]
      · have hkf : k < (G.edges.filter (fun e => V1.contains e.1 && V1.contains e.2)).length := by
          simpa [G1, FinGraph.inducedSubgraph, List.length_map] using hk
        let ef := (G.edges.filter (fun e => V1.contains e.1 && V1.contains e.2))[k]'hkf
        have hef_mem : ef ∈ G.edges := (List.mem_filter.mp (List.getElem_mem hkf)).1
        have hef_V1 : ef.1 ∈ V1 ∧ ef.2 ∈ V1 := by
          have := (List.mem_filter.mp (List.getElem_mem hkf)).2; simp at this; exact this
        have hG1k : G1.edges[k]'hk = (findPosAux V1 0 ef.1, findPosAux V1 0 ef.2) := by
          simp [G1, FinGraph.inducedSubgraph, ef]
        rcases List.getElem_of_mem hef_mem with ⟨j, hj, hgj⟩
        have hpos_k : findPosPoly G1.edges 0 (findPosAux V1 0 (G.edges[j]'hj).1, findPosAux V1 0 (G.edges[j]'hj).2) = k := by
          rw [hgj, ← hG1k]; simpa using findPosPoly_get G1.wf_nodup 0 k hk
        right; refine ⟨j, hj, ?_, ?_⟩
        · rw [hgj, edgeIncident_iff]; rw [hG1k, edgeIncident_iff] at hinc
          rcases hinc with a | a
          · left; exact hfind_inj hV1_nd ef.1 hef_V1.1 v hv1 a
          · right; exact hfind_inj hV1_nd ef.2 hef_V1.2 v hv1 a
        · simp [hge_notS1 (G1.n + k) (by omega)] at henv
          simp [hge_notS (G.n + j) (by omega), φ, show ¬ (G.n + j < G.n) by omega,
                Nat.add_sub_cancel_left, hj, hgj, hef_V1.1]
          rw [← hgj, hpos_k]; exact henv
    · have hv2 : v ∈ V2 := (hV2_mem v).mpr ⟨hv, hv1⟩
      rcases hfind_get hV2_nd v hv2 with ⟨hpv, hgv⟩
      rcases hc2 _ hpv with hsw | ⟨k, hk, hinc, henv⟩
      · left
        by_cases hvS : v ∈ S
        · have h2 : findPosAux V2 0 v ∈ S2 := (hS2_iff v hv2).mpr hvS
          simp [h2] at hsw
        · have h2 : findPosAux V2 0 v ∉ S2 := fun hm => hvS ((hS2_iff v hv2).mp hm)
          simp [h2] at hsw
          simp [hvS, φ, hv, hv1]; exact hsw
      · have hkf : k < (G.edges.filter (fun e => V2.contains e.1 && V2.contains e.2)).length := by
          simpa [G2, FinGraph.inducedSubgraph, List.length_map] using hk
        let ef := (G.edges.filter (fun e => V2.contains e.1 && V2.contains e.2))[k]'hkf
        have hef_mem : ef ∈ G.edges := (List.mem_filter.mp (List.getElem_mem hkf)).1
        have hef_V2 : ef.1 ∈ V2 ∧ ef.2 ∈ V2 := by
          have := (List.mem_filter.mp (List.getElem_mem hkf)).2; simp at this; exact this
        have hef1_not1 : ef.1 ∉ V1 := ((hV2_mem _).mp hef_V2.1).2
        have hG2k : G2.edges[k]'hk = (findPosAux V2 0 ef.1, findPosAux V2 0 ef.2) := by
          simp [G2, FinGraph.inducedSubgraph, ef]
        rcases List.getElem_of_mem hef_mem with ⟨j, hj, hgj⟩
        have hpos_k : findPosPoly G2.edges 0 (findPosAux V2 0 (G.edges[j]'hj).1, findPosAux V2 0 (G.edges[j]'hj).2) = k := by
          rw [hgj, ← hG2k]; simpa using findPosPoly_get G2.wf_nodup 0 k hk
        right; refine ⟨j, hj, ?_, ?_⟩
        · rw [hgj, edgeIncident_iff]; rw [hG2k, edgeIncident_iff] at hinc
          rcases hinc with a | a
          · left; exact hfind_inj hV2_nd ef.1 hef_V2.1 v hv2 a
          · right; exact hfind_inj hV2_nd ef.2 hef_V2.2 v hv2 a
        · simp [hge_notS2 (G2.n + k) (by omega)] at henv
          simp [hge_notS (G.n + j) (by omega), φ, show ¬ (G.n + j < G.n) by omega,
                Nat.add_sub_cancel_left, hj, hgj, hef1_not1]
          rw [← hgj, hpos_k]; exact henv

end FcKernel
