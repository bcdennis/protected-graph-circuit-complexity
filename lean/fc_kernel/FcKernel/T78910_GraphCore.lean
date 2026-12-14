/-
  FcKernel/T78910_GraphCore.lean
  Shared graph-theory, conjunction/pinning, and universal pinned matching-factorization
  upper bound infrastructure for Theorems 7, 8, and 9.
  Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

import FcKernel.StarAttach
import FcKernel.Theorem3
import FcKernel.Theorem4

namespace FcKernel

open Classical

/-! ## Section 1: Conjunction, Switch-Pinning, and Disjoint-Function Helpers -/

/-- Conjunction of two Boolean functions. -/
def conj {α : Type} (h f : BoolFn α) : BoolFn α :=
  fun env => h env && f env

/-- Pin every switch in `S` to `false`. -/
def pinSwitches (f : BoolFn Nat) (S : List Nat) : BoolFn Nat :=
  restrictFalseList f S

theorem pinSwitches_eval (f : BoolFn Nat) (S : List Nat) (env : Nat → Bool) :
    pinSwitches f S env = f (fun y => if y ∈ S then false else env y) :=
  restrictFalseList_eval f S env

theorem pinSwitches_nil (f : BoolFn Nat) : pinSwitches f [] = f := rfl

theorem pinSwitches_cons (f : BoolFn Nat) (x : Nat) (S : List Nat) :
    pinSwitches f (x :: S) = pinSwitches (restrictFn f x false) S := rfl

theorem pinSwitches_restrict_comm (f : BoolFn Nat) (S : List Nat) (x : Nat) (b : Bool)
    (hx : x ∉ S) :
    restrictFn (pinSwitches f S) x b = pinSwitches (restrictFn f x b) S := by
  funext env
  simp only [restrictFn, pinSwitches_eval]
  congr 1; funext y
  by_cases hyx : y = x
  · subst hyx; simp [update, hx]
  · by_cases hyS : y ∈ S <;> simp [update, hyx, hyS]

theorem pinSwitches_perm {f : BoolFn Nat} {S1 S2 : List Nat} (hiff : ∀ x, x ∈ S1 ↔ x ∈ S2) :
    pinSwitches f S1 = pinSwitches f S2 := by
  funext env
  simp only [pinSwitches_eval]
  congr 1; funext y
  by_cases h1 : y ∈ S1
  · simp [h1, (hiff y).mp h1]
  · have h2 : y ∉ S2 := fun hm => h1 ((hiff y).mpr hm)
    simp [h1, h2]

theorem pinSwitches_restrict_mem (f : BoolFn Nat) {S : List Nat} {x : Nat} (hx : x ∈ S) :
    restrictFn (pinSwitches f (S.erase x)) x false = pinSwitches f S := by
  funext env
  simp only [restrictFn, pinSwitches_eval]
  congr 1; funext y
  by_cases hyx : y = x
  · subst hyx; simp [update, hx]
  · by_cases hyS : y ∈ S
    · have hyEr : y ∈ S.erase x := by
        have haux : ∀ (l : List Nat), y ∈ l → y ≠ x → y ∈ l.erase x := by
          intro l; induction l with
          | nil => intro h; simp at h
          | cons a r ih =>
            intro h hne
            by_cases hax : a = x
            · subst hax
              simp only [List.erase, beq_self_eq_true]
              rw [List.mem_cons] at h
              exact h.resolve_left hne
            · simp only [List.erase, beq_false_of_ne hax, List.mem_cons]
              rw [List.mem_cons] at h
              rcases h with rfl | hr
              · exact Or.inl rfl
              · exact Or.inr (ih hr hne)
        exact haux S hyS hyx
      simp [hyS, hyEr]
    · have hyEr : y ∉ S.erase x := fun hm => hyS (List.mem_of_mem_erase hm)
      simp [update, hyx, hyS, hyEr]

/-- If `h : BoolFn Nat` does not depend on any variable `< M`, then two environments
    agreeing on all `y ≥ M` give the same value of `h`. -/
theorem eq_of_agree_ge {h : BoolFn Nat} :
    ∀ M, (∀ x < M, ¬ DependsOn h x) →
      ∀ e1 e2 : Nat → Bool, (∀ y, M ≤ y → e1 y = e2 y) → h e1 = h e2 := by
  intro M
  induction M with
  | zero =>
    intro _ e1 e2 hag
    have : e1 = e2 := funext fun y => hag y (Nat.zero_le y)
    rw [this]
  | succ k ih =>
    intro hno e1 e2 hag
    let e2' := update e2 k (e1 k)
    have h1 : h e1 = h e2' := by
      apply ih (fun x hx => hno x (by omega))
      intro y hy
      by_cases hyk : y = k
      · subst hyk; simp [e2', update]
      · simp [e2', update, hyk]; exact hag y (by omega)
    have h2 : h e2' = h e2 := not_dependsOn_eq (hno k (Nat.lt_succ_self k)) e2 (e1 k)
    exact h1.trans h2

theorem exists_true_of_nonConst {α : Type} {h : BoolFn α} (hnc : NonConst h) :
    ∃ env, h env = true := by
  rcases hnc with ⟨e1, e2, hne⟩
  cases h1 : h e1
  · cases h2 : h e2
    · exact (hne (by rw [h1, h2])).elim
    · exact ⟨e2, h2⟩
  · exact ⟨e1, h1⟩

theorem conj_monUB {α : Type} {h f : BoolFn α} {mh mf : Nat}
    (hh : MonUB h mh) (hf : MonUB f mf) :
    MonUB (conj h f) (mh + mf + 1) :=
  monUB_and hh hf

/-- Shift a `BoolFn Nat` by `+ d` so its variables are disjoint from `0 .. d - 1`. -/
def shiftFn (d : Nat) (h : BoolFn Nat) : BoolFn Nat :=
  fun env => h (fun y => env (y + d))

theorem shiftFn_not_dependsOn_lt (d : Nat) (h : BoolFn Nat) {x : Nat} (hx : x < d) :
    ¬ DependsOn (shiftFn d h) x := by
  rintro ⟨env, hne⟩
  apply hne
  simp only [shiftFn]
  congr 1; funext y
  simp [update, show y + d ≠ x by omega]

theorem shiftFn_fcLB {d k : Nat} {h : BoolFn Nat} (hlb : FcLB h k) :
    FcLB (shiftFn d h) k := by
  apply fcLB_of_var_equiv (fun y => y - d) hlb
  intro env
  simp only [shiftFn]
  congr 1; funext y
  simp [Nat.add_sub_cancel]

theorem shiftFn_nonConst {d : Nat} {h : BoolFn Nat} (hnc : NonConst h) :
    NonConst (shiftFn d h) := by
  apply nonConst_of_var_equiv (fun y => y - d) hnc
  intro env
  simp only [shiftFn]
  congr 1; funext y
  simp [Nat.add_sub_cancel]

/-! ## Section 2: Adjacency, Neighbors, Vertex-Bijection Isomorphisms, Induced Subgraphs -/

def FinGraph.adj (G : FinGraph) (u v : Nat) : Prop :=
  (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges

theorem adj_symm {G : FinGraph} {u v : Nat} (h : G.adj u v) : G.adj v u :=
  h.symm

theorem adj_lt {G : FinGraph} {u v : Nat} (h : G.adj u v) : u < G.n ∧ v < G.n := by
  rcases h with h | h
  · have := G.wf_lt (u, v) h; exact ⟨this.1, this.2.1⟩
  · have := G.wf_lt (v, u) h; exact ⟨this.2.1, this.1⟩

theorem adj_ne {G : FinGraph} {u v : Nat} (h : G.adj u v) : u ≠ v := by
  rcases h with h | h
  · exact (G.wf_lt (u, v) h).2.2
  · exact Ne.symm (G.wf_lt (v, u) h).2.2

theorem adj_iff_exists_edge {G : FinGraph} {u v : Nat} :
    G.adj u v ↔ ∃ (j : Nat) (hj : j < G.edges.length),
      (G.edges[j]'hj = (u, v) ∨ G.edges[j]'hj = (v, u)) := by
  constructor
  · rintro (h | h)
    · rcases List.getElem_of_mem h with ⟨j, hj, heq⟩; exact ⟨j, hj, Or.inl heq⟩
    · rcases List.getElem_of_mem h with ⟨j, hj, heq⟩; exact ⟨j, hj, Or.inr heq⟩
  · rintro ⟨j, hj, h | h⟩
    · left; rw [← h]; exact List.getElem_mem hj
    · right; rw [← h]; exact List.getElem_mem hj

theorem unique_edge_of_endpoints {G : FinGraph} {j1 j2 : Nat}
    (h1 : j1 < G.edges.length) (h2 : j2 < G.edges.length) {u v : Nat}
    (he1 : G.edges[j1]'h1 = (u, v) ∨ G.edges[j1]'h1 = (v, u))
    (he2 : G.edges[j2]'h2 = (u, v) ∨ G.edges[j2]'h2 = (v, u)) : j1 = j2 := by
  have hmem1 : G.edges[j1]'h1 ∈ G.edges := List.getElem_mem h1
  have hmem2 : G.edges[j2]'h2 ∈ G.edges := List.getElem_mem h2
  have hinj : ∀ a b (ha : a < G.edges.length) (hb : b < G.edges.length),
      G.edges[a]'ha = G.edges[b]'hb → a = b := by
    have haux : ∀ (l : List (Nat × Nat)), l.Nodup →
        ∀ a b (ha : a < l.length) (hb : b < l.length), l[a]'ha = l[b]'hb → a = b := by
      intro l; induction l with
      | nil => intro _ a _ ha; simp at ha
      | cons x xs ih =>
        intro hnd a b ha hb heq
        rw [List.nodup_cons] at hnd
        cases a with
        | zero =>
          cases b with
          | zero => rfl
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact (hnd.1 (heq ▸ List.getElem_mem (by simp at hb; omega))).elim
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact (hnd.1 (heq.symm ▸ List.getElem_mem (by simp at ha; omega))).elim
          | succ b' =>
            simp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ih hnd.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq)
    exact haux G.edges G.wf_nodup
  rcases he1 with h1' | h1' <;> rcases he2 with h2' | h2'
  · exact hinj j1 j2 h1 h2 (h1'.trans h2'.symm)
  · rw [h1'] at hmem1; rw [h2'] at hmem2
    exact (G.wf_no_rev (u, v) hmem1 hmem2).elim
  · rw [h1'] at hmem1; rw [h2'] at hmem2
    exact (G.wf_no_rev (v, u) hmem1 hmem2).elim
  · exact hinj j1 j2 h1 h2 (h1'.trans h2'.symm)

/-- Construct a `GraphIso G1 G2` purely from an adjacency-preserving vertex bijection. -/
noncomputable def graphIso_of_vertBij {G1 G2 : FinGraph}
    (hvn : G1.n = G2.n) (vfwd vbwd : Nat → Nat)
    (vfwd_lt : ∀ v < G1.n, vfwd v < G2.n)
    (vbwd_lt : ∀ v < G2.n, vbwd v < G1.n)
    (v_left : ∀ v < G1.n, vbwd (vfwd v) = v)
    (v_right : ∀ v < G2.n, vfwd (vbwd v) = v)
    (hadj : ∀ u v, u < G1.n → v < G1.n → (G1.adj u v ↔ G2.adj (vfwd u) (vfwd v))) :
    GraphIso G1 G2 := by
  have hef_ex : ∀ (j : Nat) (hj : j < G1.edges.length), ∃ (j2 : Nat) (hj2 : j2 < G2.edges.length),
      (G2.edges[j2]'hj2 = (vfwd (G1.edges[j]'hj).1, vfwd (G1.edges[j]'hj).2) ∨
       G2.edges[j2]'hj2 = (vfwd (G1.edges[j]'hj).2, vfwd (G1.edges[j]'hj).1)) := by
    intro j hj
    have hlt := G1.wf_lt (G1.edges[j]'hj) (List.getElem_mem hj)
    have h1 : G1.adj (G1.edges[j]'hj).1 (G1.edges[j]'hj).2 := Or.inl (List.getElem_mem hj)
    have h2 : G2.adj (vfwd (G1.edges[j]'hj).1) (vfwd (G1.edges[j]'hj).2) := (hadj _ _ hlt.1 hlt.2.1).mp h1
    rcases adj_iff_exists_edge.mp h2 with ⟨j2, hj2, he2⟩
    exact ⟨j2, hj2, he2⟩
  have heb_ex : ∀ (j2 : Nat) (hj2 : j2 < G2.edges.length), ∃ (j1 : Nat) (hj1 : j1 < G1.edges.length),
      (G1.edges[j1]'hj1 = (vbwd (G2.edges[j2]'hj2).1, vbwd (G2.edges[j2]'hj2).2) ∨
       G1.edges[j1]'hj1 = (vbwd (G2.edges[j2]'hj2).2, vbwd (G2.edges[j2]'hj2).1)) := by
    intro j2 hj2
    have hlt := G2.wf_lt (G2.edges[j2]'hj2) (List.getElem_mem hj2)
    have ha := vbwd_lt _ hlt.1; have hb := vbwd_lt _ hlt.2.1
    have h2 : G2.adj (vfwd (vbwd (G2.edges[j2]'hj2).1)) (vfwd (vbwd (G2.edges[j2]'hj2).2)) := by
      rw [v_right _ hlt.1, v_right _ hlt.2.1]; exact Or.inl (List.getElem_mem hj2)
    have h1 : G1.adj (vbwd (G2.edges[j2]'hj2).1) (vbwd (G2.edges[j2]'hj2).2) := (hadj _ _ ha hb).mpr h2
    rcases adj_iff_exists_edge.mp h1 with ⟨j1, hj1, he1⟩
    exact ⟨j1, hj1, he1⟩
  let efwd : Nat → Nat := fun j => if hj : j < G1.edges.length then Classical.choose (hef_ex j hj) else 0
  let ebwd : Nat → Nat := fun j2 => if hj2 : j2 < G2.edges.length then Classical.choose (heb_ex j2 hj2) else 0
  have hef_lt : ∀ j < G1.edges.length, efwd j < G2.edges.length := fun j hj => by
    simp only [efwd, hj, dite_true]
    rcases Classical.choose_spec (hef_ex j hj) with ⟨h, _⟩; exact h
  have heb_lt : ∀ j2 < G2.edges.length, ebwd j2 < G1.edges.length := fun j2 hj2 => by
    simp only [ebwd, hj2, dite_true]
    rcases Classical.choose_spec (heb_ex j2 hj2) with ⟨h, _⟩; exact h
  have hef_eq : ∀ j (hj : j < G1.edges.length),
      G2.edges[efwd j]'(hef_lt j hj) = (vfwd (G1.edges[j]'hj).1, vfwd (G1.edges[j]'hj).2) ∨
      G2.edges[efwd j]'(hef_lt j hj) = (vfwd (G1.edges[j]'hj).2, vfwd (G1.edges[j]'hj).1) := fun j hj => by
    simp only [efwd, hj, dite_true]
    rcases Classical.choose_spec (hef_ex j hj) with ⟨_, h⟩; exact h
  have heb_eq : ∀ j2 (hj2 : j2 < G2.edges.length),
      G1.edges[ebwd j2]'(heb_lt j2 hj2) = (vbwd (G2.edges[j2]'hj2).1, vbwd (G2.edges[j2]'hj2).2) ∨
      G1.edges[ebwd j2]'(heb_lt j2 hj2) = (vbwd (G2.edges[j2]'hj2).2, vbwd (G2.edges[j2]'hj2).1) := fun j2 hj2 => by
    simp only [ebwd, hj2, dite_true]
    rcases Classical.choose_spec (heb_ex j2 hj2) with ⟨_, h⟩; exact h
  have he_left : ∀ j < G1.edges.length, ebwd (efwd j) = j := by
    intro j hj
    have hlt := G1.wf_lt G1.edges[j] (List.getElem_mem hj)
    have h2 := hef_eq j hj
    have h1 := heb_eq (efwd j) (hef_lt j hj)
    have h1' : G1.edges[ebwd (efwd j)]'(heb_lt _ (hef_lt j hj)) = ((G1.edges[j]'hj).1, (G1.edges[j]'hj).2) ∨
               G1.edges[ebwd (efwd j)]'(heb_lt _ (hef_lt j hj)) = ((G1.edges[j]'hj).2, (G1.edges[j]'hj).1) := by
      rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
      · left; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
      · right; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
      · right; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
      · left; rw [h1, h2, v_left _ hlt.1, v_left _ hlt.2.1]
    exact unique_edge_of_endpoints (heb_lt _ (hef_lt j hj)) hj h1' (Or.inl rfl)
  have he_right : ∀ j2 < G2.edges.length, efwd (ebwd j2) = j2 := by
    intro j2 hj2
    have hlt := G2.wf_lt G2.edges[j2] (List.getElem_mem hj2)
    have h1 := heb_eq j2 hj2
    have h2 := hef_eq (ebwd j2) (heb_lt j2 hj2)
    have h2' : G2.edges[efwd (ebwd j2)]'(hef_lt _ (heb_lt j2 hj2)) = ((G2.edges[j2]'hj2).1, (G2.edges[j2]'hj2).2) ∨
               G2.edges[efwd (ebwd j2)]'(hef_lt _ (heb_lt j2 hj2)) = ((G2.edges[j2]'hj2).2, (G2.edges[j2]'hj2).1) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
      · right; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
      · right; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
      · left; rw [h2, h1, v_right _ hlt.1, v_right _ hlt.2.1]
    exact unique_edge_of_endpoints (hef_lt _ (heb_lt j2 hj2)) hj2 h2' (Or.inl rfl)
  have hen : G1.edges.length = G2.edges.length := by
    have hnd : ((List.range G1.edges.length).map efwd).Nodup := by
      have haux : ∀ (l : List Nat), l.Nodup → (∀ j ∈ l, j < G1.edges.length) → (l.map efwd).Nodup := by
        intro l; induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a rest ih =>
          intro hnd hlt; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
          have heq : b = a := by
            have := congrArg ebwd hab
            rw [he_left b (hlt b (List.mem_cons_of_mem _ hb)), he_left a (hlt a (List.mem_cons_self ..))] at this
            exact this
          exact hnd.1 (heq ▸ hb)
      exact haux (List.range G1.edges.length) List.nodup_range (fun _ hx => List.mem_range.mp hx)
    have hiff : ∀ y, y ∈ (List.range G1.edges.length).map efwd ↔ y ∈ List.range G2.edges.length := by
      intro y; simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hef_lt j hj
      · intro hy; exact ⟨ebwd y, heb_lt y hy, he_right y hy⟩
    have := nodup_length_eq hnd List.nodup_range hiff
    simpa [List.length_map, List.length_range] using this
  refine ⟨hvn, hen, vfwd, vbwd, efwd, ebwd, vfwd_lt, vbwd_lt, v_left, v_right,
          hef_lt, heb_lt, he_left, he_right, ?_⟩
  intro j hj v hv
  have hlt := G1.wf_lt G1.edges[j] (List.getElem_mem hj)
  have hinj : ∀ a b, a < G1.n → b < G1.n → vfwd a = vfwd b → a = b := fun a b ha hb h => by
    have := congrArg vbwd h; rw [v_left a ha, v_left b hb] at this; exact this
  apply Bool.eq_iff_iff.mpr
  rw [edgeIncident_iff, edgeIncident_iff]
  rcases hef_eq j hj with he | he <;> rw [he]
  · constructor
    · rintro (h | h); exact Or.inl (by rw [h]); exact Or.inr (by rw [h])
    · rintro (h | h); exact Or.inl (hinj _ _ hlt.1 hv h); exact Or.inr (hinj _ _ hlt.2.1 hv h)
  · constructor
    · rintro (h | h); exact Or.inr (by rw [h]); exact Or.inl (by rw [h])
    · rintro (h | h); exact Or.inr (hinj _ _ hlt.2.1 hv h); exact Or.inl (hinj _ _ hlt.1 hv h)

/-- `GraphIso` preserves `conj h (pinSwitches (protectedFn G) S)` when `h` is disjoint! -/
theorem fcLB_conj_pin_of_graphIso {G1 G2 : FinGraph} (iso : GraphIso G1 G2)
    {h : BoolFn Nat} {S1 S2 : List Nat} {k : Nat}
    (hdisj : ∀ x < G2.n + G2.edges.length, ¬ DependsOn h x)
    (hS1_lt : ∀ v ∈ S1, v < G1.n)
    (hS_iff : ∀ w < G2.n, w ∈ S2 ↔ iso.vbwd w ∈ S1)
    (hS2_lt : ∀ w ∈ S2, w < G2.n)
    (hlb : FcLB (conj h (pinSwitches (protectedFn G1) S1)) k) :
    FcLB (conj h (pinSwitches (protectedFn G2) S2)) k := by
  have hM : G1.n + G1.edges.length = G2.n + G2.edges.length := by rw [iso.vn, iso.en]
  let φ : Nat → Nat := fun y =>
    if y < G2.n then iso.vbwd y
    else if y < G2.n + G2.edges.length then G1.n + iso.ebwd (y - G2.n)
    else y
  apply fcLB_of_var_equiv φ hlb
  intro env
  have hh : h (fun y => env (φ y)) = h env := by
    apply eq_of_agree_ge (G2.n + G2.edges.length) hdisj
    intro y hy
    simp [φ, show ¬ (y < G2.n) by omega, show ¬ (y < G2.n + G2.edges.length) by omega]
  simp only [conj, hh]
  congr 1
  rw [pinSwitches_eval, pinSwitches_eval]
  apply Bool.eq_iff_iff.mpr
  rw [protectedFn_iff, protectedFn_iff]
  constructor
  · intro hG2 v hv
    rcases hG2 (iso.vfwd v) (iso.vfwd_lt v hv) with hsw | ⟨j2, hj2, hinc2, henv⟩
    · left
      by_cases hvS : v ∈ S1
      · have hwf : iso.vfwd v ∈ S2 := (hS_iff _ (iso.vfwd_lt v hv)).mpr (by rw [iso.v_left v hv]; exact hvS)
        simp [hwf] at hsw
      · have hwf : iso.vfwd v ∉ S2 := fun hm => hvS (by have := (hS_iff _ (iso.vfwd_lt v hv)).mp hm; rw [iso.v_left v hv] at this; exact this)
        simp only [hwf, ite_false, φ, iso.vfwd_lt v hv, ite_true, iso.v_left v hv] at hsw
        simp [hvS, hsw]
    · right
      let j1 := iso.ebwd j2
      have hj1 : j1 < G1.edges.length := iso.ebwd_lt j2 hj2
      have hinc1 : edgeIncident G1.edges[j1] v = true := by
        have h0 := iso.inc_iff j1 hj1 v hv
        have heq : iso.efwd j1 = j2 := iso.e_right j2 hj2
        simp only [heq] at h0; rw [h0]; exact hinc2
      have hnotS2 : G2.n + j2 ∉ S2 := fun hm => by have := hS2_lt _ hm; omega
      have hnotS1 : G1.n + j1 ∉ S1 := fun hm => by have := hS1_lt _ hm; omega
      have hφ : φ (G2.n + j2) = G1.n + j1 := by
        simp [φ, show ¬ (G2.n + j2 < G2.n) by omega, show G2.n + j2 < G2.n + G2.edges.length by omega, j1]
      simp only [hnotS2, ite_false, hφ] at henv
      exact ⟨j1, hj1, hinc1, by simp [hnotS1, henv]⟩
  · intro hG1 w hw
    let v := iso.vbwd w
    have hv : v < G1.n := iso.vbwd_lt w hw
    rcases hG1 v hv with hsw | ⟨j1, hj1, hinc1, henv⟩
    · left
      by_cases hwS : w ∈ S2
      · have hvS : v ∈ S1 := (hS_iff w hw).mp hwS
        simp [hvS] at hsw
      · have hvS : v ∉ S1 := fun hm => hwS ((hS_iff w hw).mpr hm)
        simp only [hvS, ite_false] at hsw
        simp [hwS, φ, hw, v, hsw]
    · right
      let j2 := iso.efwd j1
      have hj2 : j2 < G2.edges.length := iso.efwd_lt j1 hj1
      have hinc2 : edgeIncident G2.edges[j2] w = true := by
        have h0 := iso.inc_iff j1 hj1 v hv
        simp only [v, iso.v_right w hw] at h0; rw [← h0]; exact hinc1
      have hnotS2 : G2.n + j2 ∉ S2 := fun hm => by have := hS2_lt _ hm; omega
      have hnotS1 : G1.n + j1 ∉ S1 := fun hm => by have := hS1_lt _ hm; omega
      have hφ : φ (G2.n + j2) = G1.n + j1 := by
        simp [φ, show ¬ (G2.n + j2 < G2.n) by omega, show G2.n + j2 < G2.n + G2.edges.length by omega,
              j2, iso.e_left j1 hj1]
      simp only [hnotS1, ite_false] at henv
      exact ⟨j2, hj2, hinc2, by simp [hnotS2, hφ, henv]⟩

def FinGraph.neighbors (G : FinGraph) (u : Nat) : List Nat :=
  (incidentEdgeIdxs G.edges u).map (fun j =>
    if h : j < G.edges.length then
      if (G.edges[j]'h).1 = u then (G.edges[j]'h).2 else (G.edges[j]'h).1
    else 0)

theorem neighbors_length (G : FinGraph) (u : Nat) : (G.neighbors u).length = G.deg u := by
  simp [FinGraph.neighbors, FinGraph.deg]

theorem mem_neighbors_iff (G : FinGraph) (u w : Nat) : w ∈ G.neighbors u ↔ G.adj u w := by
  simp only [FinGraph.neighbors, List.mem_map]
  constructor
  · rintro ⟨j, hj_mem, rfl⟩
    rcases (mem_incidentEdgeIdxs_iff G.edges u j).mp hj_mem with ⟨hj, hinc⟩
    simp only [hj, dite_true]
    rw [edgeIncident_iff] at hinc
    by_cases h1 : (G.edges[j]'hj).1 = u
    · simp only [h1, ite_true]; left; rw [← h1]; exact List.getElem_mem hj
    · simp only [h1, ite_false]
      have h2 : (G.edges[j]'hj).2 = u := by rcases hinc with h | h; exact (h1 h).elim; exact h
      right; rw [← h2]; exact List.getElem_mem hj
  · intro hadj
    rcases adj_iff_exists_edge.mp hadj with ⟨j, hj, he | he⟩
    · refine ⟨j, (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by rw [he]; simp [edgeIncident]⟩, ?_⟩
      simp [hj, he]
    · have hne : w ≠ u := Ne.symm (adj_ne hadj)
      refine ⟨j, (mem_incidentEdgeIdxs_iff G.edges u j).mpr ⟨hj, by rw [he]; simp [edgeIncident]⟩, ?_⟩
      simp [hj, he, hne]

theorem neighbors_nodup (G : FinGraph) (u : Nat) : (G.neighbors u).Nodup := by
  unfold FinGraph.neighbors
  have haux : ∀ (l : List Nat), l.Nodup →
      (∀ j ∈ l, ∃ (hj : j < G.edges.length), edgeIncident (G.edges[j]'hj) u = true) →
      (l.map (fun j => if h : j < G.edges.length then
        if (G.edges[j]'h).1 = u then (G.edges[j]'h).2 else (G.edges[j]'h).1 else 0)).Nodup := by
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd hinc; rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun j hj => hinc j (List.mem_cons_of_mem _ hj))⟩
      intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
      rcases hinc a (List.mem_cons_self ..) with ⟨ha1, ha2⟩
      rcases hinc b (List.mem_cons_of_mem _ hb) with ⟨hb1, hb2⟩
      simp only [ha1, hb1, dite_true] at hab
      have hinc_a := (edgeIncident_iff _ _).mp ha2
      have hinc_b := (edgeIncident_iff _ _).mp hb2
      have he_a : G.edges[a]'ha1 = (u, if (G.edges[a]'ha1).1 = u then (G.edges[a]'ha1).2 else (G.edges[a]'ha1).1) ∨
                  G.edges[a]'ha1 = (if (G.edges[a]'ha1).1 = u then (G.edges[a]'ha1).2 else (G.edges[a]'ha1).1, u) := by
        by_cases h1 : (G.edges[a]'ha1).1 = u
        · left; simp only [h1, ite_true]; exact Prod.ext h1 rfl
        · right; simp only [h1, ite_false]
          have h2 : (G.edges[a]'ha1).2 = u := by rcases hinc_a with h | h; exact (h1 h).elim; exact h
          exact Prod.ext rfl h2
      have he_b : G.edges[b]'hb1 = (u, if (G.edges[b]'hb1).1 = u then (G.edges[b]'hb1).2 else (G.edges[b]'hb1).1) ∨
                  G.edges[b]'hb1 = (if (G.edges[b]'hb1).1 = u then (G.edges[b]'hb1).2 else (G.edges[b]'hb1).1, u) := by
        by_cases h1 : (G.edges[b]'hb1).1 = u
        · left; simp only [h1, ite_true]; exact Prod.ext h1 rfl
        · right; simp only [h1, ite_false]
          have h2 : (G.edges[b]'hb1).2 = u := by rcases hinc_b with h | h; exact (h1 h).elim; exact h
          exact Prod.ext rfl h2
      rw [hab] at he_b
      have hba : b = a := unique_edge_of_endpoints hb1 ha1 he_b he_a
      exact hnd.1 (hba ▸ hb)
  exact haux (incidentEdgeIdxs G.edges u) (incidentEdgeIdxs_nodup G.edges u)
    (fun j hj => (mem_incidentEdgeIdxs_iff G.edges u j).mp hj)

theorem exists_neighbor_of_deg_pos {G : FinGraph} {u : Nat} (hd : 1 ≤ G.deg u) :
    ∃ w, G.adj u w := by
  have hlen : 1 ≤ (G.neighbors u).length := by rw [neighbors_length]; exact hd
  cases hn : G.neighbors u with
  | nil => rw [hn] at hlen; simp at hlen
  | cons w _ => exact ⟨w, (mem_neighbors_iff G u w).mp (by rw [hn]; exact List.mem_cons_self ..)⟩

theorem exists_other_neighbor_of_deg_ge2 {G : FinGraph} {u w : Nat} (hd : 2 ≤ G.deg u) :
    ∃ z, G.adj u z ∧ z ≠ w := by
  have hlen : 2 ≤ (G.neighbors u).length := by rw [neighbors_length]; exact hd
  have hnd := neighbors_nodup G u
  cases hn : G.neighbors u with
  | nil => rw [hn] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil => rw [hn] at hlen; simp at hlen
    | cons b _ =>
      rw [hn, List.nodup_cons] at hnd
      have hab : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
      by_cases haw : a = w
      · exact ⟨b, (mem_neighbors_iff G u b).mp (by rw [hn]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)),
               by omega⟩
      · exact ⟨a, (mem_neighbors_iff G u a).mp (by rw [hn]; exact List.mem_cons_self ..), haw⟩

theorem unique_neighbor_of_deg_one {G : FinGraph} {u w z : Nat}
    (hd : G.deg u = 1) (hw : G.adj u w) (hz : G.adj u z) : z = w := by
  have hlen : (G.neighbors u).length = 1 := by rw [neighbors_length]; exact hd
  have hwm := (mem_neighbors_iff G u w).mpr hw
  have hzm := (mem_neighbors_iff G u z).mpr hz
  cases hn : G.neighbors u with
  | nil => rw [hn] at hlen; simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hn, List.mem_singleton] at hwm hzm
      exact hzm.trans hwm.symm
    | cons _ _ => rw [hn] at hlen; simp at hlen

theorem findPosAux_lt_of_mem {l : List Nat} (hnd : l.Nodup) {x : Nat} (hx : x ∈ l) :
    findPosAux l 0 x < l.length ∧ l[findPosAux l 0 x]'(by
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      rw [findPosAux_get hnd 0 i hi]; omega) = x := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hpos := findPosAux_get hnd 0 i hi
  simp only [Nat.zero_add] at hpos
  exact ⟨by rw [hpos]; exact hi, by simp [hpos]⟩

theorem findPosAux_inj {l : List Nat} (hnd : l.Nodup) {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (heq : findPosAux l 0 a = findPosAux l 0 b) : a = b := by
  have ha' := (findPosAux_lt_of_mem hnd ha).2
  have hb' := (findPosAux_lt_of_mem hnd hb).2
  rw [← ha', ← hb']; congr 1

/-- Induced subgraph of `G` on a nodup list `V` of vertices `< G.n`. -/
def FinGraph.inducedSubgraph (G : FinGraph) (V : List Nat)
    (hnd : V.Nodup) (_hlt : ∀ v ∈ V, v < G.n) : FinGraph where
  n := V.length
  edges := (G.edges.filter (fun e => V.contains e.1 && V.contains e.2)).map
    (fun e => (findPosAux V 0 e.1, findPosAux V 0 e.2))
  wf_lt := by
    intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    rcases List.mem_filter.mp he0f with ⟨he0, hcond⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
    have h1 := (findPosAux_lt_of_mem hnd hcond.1).1
    have h2 := (findPosAux_lt_of_mem hnd hcond.2).1
    have hne := (G.wf_lt e0 he0).2.2
    exact ⟨h1, h2, fun h => hne (findPosAux_inj hnd hcond.1 hcond.2 h)⟩
  wf_nodup := by
    have hfnd : (G.edges.filter (fun e => V.contains e.1 && V.contains e.2)).Nodup :=
      nodup_filter _ G.wf_nodup
    have haux : ∀ (l : List (Nat × Nat)), l.Nodup → (∀ e ∈ l, e.1 ∈ V ∧ e.2 ∈ V) →
        (l.map (fun e => (findPosAux V 0 e.1, findPosAux V 0 e.2))).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd' hm; rw [List.nodup_cons] at hnd'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2 (fun e he => hm e (List.mem_cons_of_mem _ he))⟩
        intro hmem; rcases List.mem_map.mp hmem with ⟨b, hb, hpair⟩
        have ha := hm a (List.mem_cons_self ..)
        have hb' := hm b (List.mem_cons_of_mem _ hb)
        have h1 := findPosAux_inj hnd hb'.1 ha.1 (congrArg Prod.fst hpair)
        have h2 := findPosAux_inj hnd hb'.2 ha.2 (congrArg Prod.snd hpair)
        exact hnd'.1 ((Prod.ext h1 h2) ▸ hb)
    exact haux _ hfnd (fun e he => by
      have hc := (List.mem_filter.mp he).2
      simpa [Bool.and_eq_true, List.contains_iff_mem] using hc)
  wf_no_rev := by
    intro e he hrev
    rcases List.mem_map.mp he with ⟨e1, he1f, rfl⟩
    rcases List.mem_map.mp hrev with ⟨e2, he2f, hpair⟩
    rcases List.mem_filter.mp he1f with ⟨he1, hc1⟩
    rcases List.mem_filter.mp he2f with ⟨he2, hc2⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc1 hc2
    have h1 := findPosAux_inj hnd hc2.1 hc1.2 (congrArg Prod.fst hpair)
    have h2 := findPosAux_inj hnd hc2.2 hc1.1 (congrArg Prod.snd hpair)
    have he2_eq : e2 = (e1.2, e1.1) := Prod.ext h1 h2
    exact G.wf_no_rev e1 he1 (he2_eq ▸ he2)

theorem inducedSubgraph_adj {G : FinGraph} {V : List Nat} {hnd : V.Nodup} {hlt : ∀ v ∈ V, v < G.n}
    {i j : Nat} (hi : i < V.length) (hj : j < V.length) :
    (G.inducedSubgraph V hnd hlt).adj i j ↔ G.adj (V[i]'hi) (V[j]'hj) := by
  have hpi : findPosAux V 0 (V[i]'hi) = i := by simpa using findPosAux_get hnd 0 i hi
  have hpj : findPosAux V 0 (V[j]'hj) = j := by simpa using findPosAux_get hnd 0 j hj
  constructor
  · rintro (h | h) <;> rcases List.mem_map.mp h with ⟨e, hef, hpair⟩ <;>
      rcases List.mem_filter.mp hef with ⟨heG, hc⟩ <;>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    · have h1 := findPosAux_inj hnd hc.1 (List.getElem_mem hi) ((congrArg Prod.fst hpair).trans hpi.symm)
      have h2 := findPosAux_inj hnd hc.2 (List.getElem_mem hj) ((congrArg Prod.snd hpair).trans hpj.symm)
      exact Or.inl (by rw [← h1, ← h2]; exact heG)
    · have h1 := findPosAux_inj hnd hc.1 (List.getElem_mem hj) ((congrArg Prod.fst hpair).trans hpj.symm)
      have h2 := findPosAux_inj hnd hc.2 (List.getElem_mem hi) ((congrArg Prod.snd hpair).trans hpi.symm)
      exact Or.inr (by rw [← h1, ← h2]; exact heG)
  · rintro (h | h)
    · left; apply List.mem_map.mpr
      refine ⟨(V[i]'hi, V[j]'hj), List.mem_filter.mpr ⟨h, ?_⟩, Prod.ext hpi hpj⟩
      simp [List.getElem_mem hi, List.getElem_mem hj]
    · right; apply List.mem_map.mpr
      refine ⟨(V[j]'hj, V[i]'hi), List.mem_filter.mpr ⟨h, ?_⟩, Prod.ext hpj hpi⟩
      simp [List.getElem_mem hi, List.getElem_mem hj]

theorem inducedSubgraph_deg_le {G : FinGraph} {V : List Nat} {hnd : V.Nodup}
    {hlt : ∀ v ∈ V, v < G.n} {i : Nat} (hi : i < V.length) :
    (G.inducedSubgraph V hnd hlt).deg i ≤ G.deg (V[i]'hi) := by
  rw [← neighbors_length, ← neighbors_length]
  let H := G.inducedSubgraph V hnd hlt
  have hmap_nd : ((H.neighbors i).map (fun k => V.getD k 0)).Nodup := by
    have haux : ∀ (l : List Nat), l.Nodup → (∀ k ∈ l, k < V.length) → (l.map (fun k => V.getD k 0)).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd' hl; rw [List.nodup_cons] at hnd'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2 (fun k hk => hl k (List.mem_cons_of_mem _ hk))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have ha := hl a (List.mem_cons_self ..)
        have hb' := hl b (List.mem_cons_of_mem _ hb)
        rw [getD_eq_getElem V b 0 hb', getD_eq_getElem V a 0 ha] at hab
        have hpa := findPosAux_get hnd 0 a ha
        have hpb := findPosAux_get hnd 0 b hb'
        rw [hab] at hpb
        have hba : b = a := by omega
        exact hnd'.1 (hba ▸ hb)
    exact haux (H.neighbors i) (neighbors_nodup H i) (fun k hk => (adj_lt ((mem_neighbors_iff H i k).mp hk)).2)
  have hsub : ∀ w ∈ (H.neighbors i).map (fun k => V.getD k 0), w ∈ G.neighbors (V[i]'hi) := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
    have hadj := (mem_neighbors_iff H i k).mp hk
    have hk_lt : k < V.length := (adj_lt hadj).2
    rw [getD_eq_getElem V k 0 hk_lt, mem_neighbors_iff]
    exact (inducedSubgraph_adj hi hk_lt).mp hadj
  have hle := nodup_length_le_of_subset hmap_nd hsub
  simpa [List.length_map] using hle

/-! ## Section 3: Walks, Simple Paths, Cycles, Forests, and Longest-Path Star Peeling -/

def IsWalk (G : FinGraph) : List Nat → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v ∧ IsWalk G (v :: rest)

def IsSimplePath (G : FinGraph) (ps : List Nat) : Prop :=
  ps.Nodup ∧ (∀ v ∈ ps, v < G.n) ∧ IsWalk G ps

def HasCycle (G : FinGraph) : Prop :=
  ∃ (u v : Nat) (ps : List Nat),
    3 ≤ ps.length ∧ IsSimplePath G ps ∧ ps.head? = some u ∧ ps.getLast? = some v ∧ G.adj v u

def IsForest (G : FinGraph) : Prop := ¬ HasCycle G

def IsConnected (G : FinGraph) : Prop :=
  ∀ u v, u < G.n → v < G.n → ∃ ps, IsSimplePath G ps ∧ ps.head? = some u ∧ ps.getLast? = some v

def IsTree (G : FinGraph) : Prop :=
  1 ≤ G.n ∧ IsConnected G ∧ IsForest G

theorem isWalk_append_left {G : FinGraph} : ∀ {l1 l2 : List Nat},
    IsWalk G (l1 ++ l2) → IsWalk G l1 := by
  intro l1; induction l1 with
  | nil => intro _ _; trivial
  | cons a rest ih =>
    intro l2 hw
    cases rest with
    | nil => trivial
    | cons b tail =>
      simp only [List.cons_append, IsWalk] at hw ⊢
      exact ⟨hw.1, ih hw.2⟩

theorem isWalk_append_right {G : FinGraph} : ∀ {l1 l2 : List Nat},
    IsWalk G (l1 ++ l2) → IsWalk G l2 := by
  intro l1; induction l1 with
  | nil => intro _ hw; exact hw
  | cons a rest ih =>
    intro l2 hw
    cases rest with
    | nil =>
      cases l2 with
      | nil => trivial
      | cons b tail => exact hw.2
    | cons b tail =>
      exact ih hw.2

theorem isWalk_snoc {G : FinGraph} : ∀ {l : List Nat} {a b : Nat},
    IsWalk G l → l.getLast? = some a → G.adj a b → IsWalk G (l ++ [b]) := by
  intro l; induction l with
  | nil => intro _ _ _ hl; simp at hl
  | cons x rest ih =>
    intro a b hw hlast hadj
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact ⟨hadj, trivial⟩
    | cons y tail =>
      simp only [List.cons_append, IsWalk] at hw ⊢
      refine ⟨hw.1, ih hw.2 ?_ hadj⟩
      simpa [List.getLast?_cons_cons] using hlast

theorem list_getLast?_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.cons_append, List.getLast?_cons_cons] at ih ⊢
      exact ih

theorem list_split_last3 {α : Type} : ∀ (l : List α), 3 ≤ l.length →
    ∃ pre a b c, l = pre ++ [a, b, c] := by
  intro l; induction l with
  | nil => intro h; simp at h
  | cons x rest ih =>
    intro h
    cases rest with
    | nil => simp at h
    | cons y tail =>
      cases tail with
      | nil => simp at h
      | cons z tail2 =>
        cases tail2 with
        | nil => exact ⟨[], x, y, z, rfl⟩
        | cons w tail3 =>
          rcases ih (by simp) with ⟨pre, a, b, c, heq⟩
          exact ⟨x :: pre, a, b, c, by rw [heq]; rfl⟩

theorem isForest_of_inj_embed {G1 G2 : FinGraph} (φ : Nat → Nat)
    (hlt : ∀ v < G1.n, φ v < G2.n)
    (hinj : ∀ u v, u < G1.n → v < G1.n → φ u = φ v → u = v)
    (hadj : ∀ u v, u < G1.n → v < G1.n → G1.adj u v → G2.adj (φ u) (φ v))
    (hf : IsForest G2) : IsForest G1 := by
  intro ⟨u, v, ps, hlen, ⟨hnd, hvlt, hwalk⟩, hhead, hlast, hvu⟩
  apply hf
  refine ⟨φ u, φ v, ps.map φ, by simpa using hlen, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have haux : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < G1.n) → (l.map φ).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd' hl'; rw [List.nodup_cons] at hnd'
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2 (fun x hx => hl' x (List.mem_cons_of_mem _ hx))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        exact hnd'.1 ((hinj b a (hl' b (List.mem_cons_of_mem _ hb)) (hl' a (List.mem_cons_self ..)) hab) ▸ hb)
    exact haux ps hnd hvlt
  · intro w hw; rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; exact hlt x (hvlt x hx)
  · have haux : ∀ (l : List Nat), (∀ x ∈ l, x < G1.n) → IsWalk G1 l → IsWalk G2 (l.map φ) := by
      intro l; induction l with
      | nil => intro _ _; trivial
      | cons a rest ih =>
        intro hl' hw'
        cases rest with
        | nil => trivial
        | cons b tail =>
          simp only [List.map_cons, IsWalk] at hw' ⊢
          exact ⟨hadj a b (hl' a (List.mem_cons_self ..)) (hl' b (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hw'.1,
                 ih (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) hw'.2⟩
    exact haux ps hvlt hwalk
  · cases ps with
    | nil => simp at hhead
    | cons a _ => simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
  · have haux : ∀ (l : List Nat), l.getLast? = some v → (l.map φ).getLast? = some (φ v) := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons a rest ih =>
        cases rest with
        | nil => intro h; simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; rfl
        | cons b tail =>
          intro h; simp only [List.map_cons, List.getLast?_cons_cons] at h ⊢; exact ih h
    exact haux ps hlast
  · exact hadj v u (adj_lt hvu).1 (adj_lt hvu).2 hvu

theorem isForest_inducedSubgraph {G : FinGraph} {V : List Nat} {hnd : V.Nodup}
    {hlt : ∀ v ∈ V, v < G.n} (hf : IsForest G) :
    IsForest (G.inducedSubgraph V hnd hlt) := by
  apply isForest_of_inj_embed (fun i => V.getD i 0) _ _ _ hf
  · intro i hi; rw [getD_eq_getElem V i 0 hi]; exact hlt _ (List.getElem_mem hi)
  · intro i j hi hj heq
    rw [getD_eq_getElem V i 0 hi, getD_eq_getElem V j 0 hj] at heq
    have hpi := findPosAux_get hnd 0 i hi
    have hpj := findPosAux_get hnd 0 j hj
    rw [heq] at hpi; omega
  · intro i j hi hj hadj
    rw [getD_eq_getElem V i 0 hi, getD_eq_getElem V j 0 hj]
    exact (inducedSubgraph_adj hi hj).mp hadj

theorem isSimplePath_length_le {G : FinGraph} {ps : List Nat} (hp : IsSimplePath G ps) :
    ps.length ≤ G.n := by
  have := nodup_length_le_of_subset hp.1 (fun v hv => List.mem_range.mpr (hp.2.1 v hv))
  simpa [List.length_range] using this

theorem exists_max_simplePath {G : FinGraph} (hex3 : ∃ ps, IsSimplePath G ps ∧ 3 ≤ ps.length) :
    ∃ ps, IsSimplePath G ps ∧ 3 ≤ ps.length ∧ ∀ ps', IsSimplePath G ps' → ps'.length ≤ ps.length := by
  have hub : ∃ d, ∀ ps, IsSimplePath G ps → ps.length ≤ d :=
    ⟨G.n, fun ps hp => isSimplePath_length_le hp⟩
  rcases exists_min_nat hub with ⟨L, hL_ub, hL_min⟩
  rcases hex3 with ⟨ps0, hp0, hlen0⟩
  have hL_ge3 : 3 ≤ L := Nat.le_trans hlen0 (hL_ub ps0 hp0)
  have hexL : ∃ ps, IsSimplePath G ps ∧ ps.length = L := by
    apply Classical.byContradiction
    intro hno
    have hle' : ∀ ps, IsSimplePath G ps → ps.length ≤ L - 1 := by
      intro ps hp
      have h := hL_ub ps hp
      by_cases heq : ps.length = L
      · exact (hno ⟨ps, hp, heq⟩).elim
      · omega
    have := hL_min (L - 1) hle'
    omega
  rcases hexL with ⟨ps, hps, hlen⟩
  exact ⟨ps, hps, by omega, fun ps' hp' => by rw [hlen]; exact hL_ub ps' hp'⟩

/-- Unified Longest-Simple-Path Star Peeling Lemma for Forests. -/
theorem forest_star_witness {G : FinGraph} (hf : IsForest G) (hn : 2 ≤ G.n)
    (hdeg1 : ∀ v < G.n, 1 ≤ G.deg v)
    (hno_K2 : ∀ (j : Nat) (hj : j < G.edges.length), ¬ (G.deg (G.edges[j]'hj).1 = 1 ∧ G.deg (G.edges[j]'hj).2 = 1)) :
    ∃ (p u : Nat), p < G.n ∧ u < G.n ∧ p ≠ u ∧ G.adj p u ∧
      1 ≤ ((G.neighbors u).erase p).length ∧
      ∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w := by
  have hex3 : ∃ ps, IsSimplePath G ps ∧ 3 ≤ ps.length := by
    rcases exists_neighbor_of_deg_pos (hdeg1 0 (by omega)) with ⟨a, h0a⟩
    have ha_lt := (adj_lt h0a).2
    have h0a_ne := adj_ne h0a
    rcases adj_iff_exists_edge.mp h0a with ⟨j, hj, he⟩
    have hnot_both1 : ¬ (G.deg 0 = 1 ∧ G.deg a = 1) := by
      have hnk := hno_K2 j hj
      rcases he with he | he <;> rw [he] at hnk
      · exact hnk
      · rintro ⟨h1, h2⟩; exact hnk ⟨h2, h1⟩
    by_cases hd0 : 2 ≤ G.deg 0
    · rcases exists_other_neighbor_of_deg_ge2 (w := a) hd0 with ⟨c, h0c, hca⟩
      have hc_lt := (adj_lt h0c).2; have h0c_ne := adj_ne h0c
      refine ⟨[a, 0, c], ⟨?_, ?_, ⟨adj_symm h0a, h0c, trivial⟩⟩, Nat.le_refl 3⟩
      · simp [h0a_ne.symm, hca.symm, h0c_ne]
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> omega
    · have hda : 2 ≤ G.deg a := by
        have h1 := hdeg1 0 (by omega); have h2 := hdeg1 a ha_lt; omega
      rcases exists_other_neighbor_of_deg_ge2 (w := 0) hda with ⟨c, hac, hc0⟩
      have hc_lt := (adj_lt hac).2; have hac_ne := adj_ne hac
      refine ⟨[0, a, c], ⟨?_, ?_, ⟨h0a, hac, trivial⟩⟩, Nat.le_refl 3⟩
      · simp [h0a_ne, hc0.symm, hac_ne]
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> omega
  rcases exists_max_simplePath hex3 with ⟨ps, hps, hlen3, hmax⟩
  rcases list_split_last3 ps hlen3 with ⟨pre, p, u, w0, hps_eq⟩
  rw [hps_eq] at hps
  rcases hps with ⟨hnd, hvlt, hwalk⟩
  have hp_lt : p < G.n := hvlt p (by simp)
  have hu_lt : u < G.n := hvlt u (by simp)
  have hw0_lt : w0 < G.n := hvlt w0 (by simp)
  have hwalk_tail : IsWalk G [p, u, w0] := isWalk_append_right hwalk
  have hpu : G.adj p u := hwalk_tail.1
  have huw0 : G.adj u w0 := hwalk_tail.2.1
  have hpu_ne : p ≠ u := adj_ne hpu
  have hnd_tail : [p, u, w0].Nodup := (List.nodup_append.mp hnd).2.1
  have hw0_ne_p : w0 ≠ p := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_tail
    exact fun e => hnd_tail.1 (Or.inr e.symm)
  have hpre_p_walk : IsWalk G ((pre ++ [p]) ++ [u]) := by
    have hsplit : pre ++ [p, u, w0] = ((pre ++ [p]) ++ [u]) ++ [w0] := by simp [List.append_assoc]
    rw [hsplit] at hwalk; exact isWalk_append_left hwalk
  have hpre_p_nd : ((pre ++ [p]) ++ [u]).Nodup := by
    have hsplit : pre ++ [p, u, w0] = ((pre ++ [p]) ++ [u]) ++ [w0] := by simp [List.append_assoc]
    rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).1
  have hpre_p_lt : ∀ v ∈ (pre ++ [p]) ++ [u], v < G.n := by
    intro v hv; apply hvlt v
    have hsplit : pre ++ [p, u, w0] = ((pre ++ [p]) ++ [u]) ++ [w0] := by simp [List.append_assoc]
    rw [hsplit]; exact List.mem_append_left _ hv
  have hno_back_to_u : ∀ w, G.adj u w → w ≠ p → w ∉ pre ++ [p] := by
    intro w huw hwp hmem
    have hmem_pre : w ∈ pre := by
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h | h; exact h; exact (hwp h).elim
    rcases List.append_of_mem hmem_pre with ⟨l1, l2, rfl⟩
    let cyc := (w :: l2) ++ [p, u]
    have hsplit : (l1 ++ w :: l2) ++ [p, u, w0] = l1 ++ cyc ++ [w0] := by simp [cyc, List.append_assoc]
    rw [hsplit] at hnd hwalk hvlt
    have hcyc_nd : cyc.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
    have hcyc_lt : ∀ v ∈ cyc, v < G.n := fun v hv => hvlt v (List.mem_append_left _ (List.mem_append_right _ hv))
    have hcyc_walk : IsWalk G cyc := isWalk_append_right (isWalk_append_left hwalk)
    apply hf
    refine ⟨w, u, cyc, by simp [cyc], ⟨hcyc_nd, hcyc_lt, hcyc_walk⟩, rfl, ?_, huw⟩
    have : cyc = ((w :: l2) ++ [p]) ++ [u] := by simp [cyc, List.append_assoc]
    rw [this]; exact list_getLast?_append_singleton _ u
  have hW_leaf : ∀ w ∈ (G.neighbors u).erase p, G.deg w = 1 ∧ G.adj u w := by
    intro w hw_mem
    have ⟨hw_nb, hwp⟩ := (mem_erase_iff_of_nodup _ p w (neighbors_nodup G u)).mp hw_mem
    have huw : G.adj u w := (mem_neighbors_iff G u w).mp hw_nb
    have hw_lt : w < G.n := (adj_lt huw).2
    have hwu_ne : w ≠ u := Ne.symm (adj_ne huw)
    have hw_not_pre : w ∉ pre ++ [p] := hno_back_to_u w huw hwp
    refine ⟨?_, huw⟩
    have hge1 := hdeg1 w hw_lt
    apply Classical.byContradiction
    intro hne1
    have hge2 : 2 ≤ G.deg w := by omega
    rcases exists_other_neighbor_of_deg_ge2 (w := u) hge2 with ⟨z, hwz, hzu⟩
    have hz_lt : z < G.n := (adj_lt hwz).2
    have hzw_ne : z ≠ w := Ne.symm (adj_ne hwz)
    by_cases hz_in : z ∈ pre ++ [p]
    · rcases List.append_of_mem hz_in with ⟨l1, l2, hl12⟩
      let cyc0 := (z :: l2) ++ [u]
      let cyc := cyc0 ++ [w]
      have hsplit : (pre ++ [p]) ++ [u] = l1 ++ cyc0 := by rw [hl12]; simp [cyc0, List.append_assoc]
      have h0_nd : cyc0.Nodup := by rw [hsplit] at hpre_p_nd; exact (List.nodup_append.mp hpre_p_nd).2.1
      have h0_walk : IsWalk G cyc0 := by rw [hsplit] at hpre_p_walk; exact isWalk_append_right hpre_p_walk
      have h0_lt : ∀ v ∈ cyc0, v < G.n := fun v hv => hpre_p_lt v (by rw [hsplit]; exact List.mem_append_right _ hv)
      have hw_not_0 : w ∉ cyc0 := by
        intro hm
        have hmem_all : w ∈ (pre ++ [p]) ++ [u] := by rw [hsplit]; exact List.mem_append_right _ hm
        rw [List.mem_append, List.mem_singleton] at hmem_all
        rcases hmem_all with h | h; exact hw_not_pre h; exact hwu_ne h
      have hcyc_nd : cyc.Nodup := by
        rw [List.nodup_append]; refine ⟨h0_nd, by simp, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hw_not_0 ha
      have hcyc_walk : IsWalk G cyc := isWalk_snoc h0_walk (list_getLast?_append_singleton _ u) huw
      have hcyc_lt : ∀ v ∈ cyc, v < G.n := fun v hv => by
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with h | rfl; exact h0_lt v h; exact hw_lt
      apply hf
      refine ⟨z, w, cyc, by simp [cyc, cyc0], ⟨hcyc_nd, hcyc_lt, hcyc_walk⟩, rfl,
              list_getLast?_append_singleton cyc0 w, hwz⟩
    · let ps1 := ((pre ++ [p]) ++ [u]) ++ [w]
      let ps2 := ps1 ++ [z]
      have hw_not_pu : w ∉ (pre ++ [p]) ++ [u] := by
        rw [List.mem_append, List.mem_singleton]; rintro (h | h); exact hw_not_pre h; exact hwu_ne h
      have hz_not_ps1 : z ∉ ps1 := by
        simp only [ps1, List.mem_append, List.mem_singleton]
        rintro ((h | h) | h)
        · exact hz_in (by simp [h])
        · exact hzu h
        · exact hzw_ne h
      have hps1_nd : ps1.Nodup := by
        rw [List.nodup_append]; refine ⟨hpre_p_nd, by simp, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hw_not_pu ha
      have hps2_nd : ps2.Nodup := by
        rw [List.nodup_append]; refine ⟨hps1_nd, by simp, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hz_not_ps1 ha
      have hps1_walk : IsWalk G ps1 := isWalk_snoc hpre_p_walk (list_getLast?_append_singleton _ u) huw
      have hps2_walk : IsWalk G ps2 := isWalk_snoc hps1_walk (list_getLast?_append_singleton _ w) hwz
      have hps2_lt : ∀ v ∈ ps2, v < G.n := by
        intro v hv; simp only [ps2, ps1, List.mem_append, List.mem_singleton] at hv
        rcases hv with ((h | rfl) | rfl) | rfl
        · exact hpre_p_lt v (List.mem_append_left _ (by simp [h]))
        · exact hu_lt
        · exact hw_lt
        · exact hz_lt
      have hle := hmax ps2 ⟨hps2_nd, hps2_lt, hps2_walk⟩
      rw [hps_eq] at hle
      simp only [ps2, ps1, List.length_append, List.length_cons, List.length_nil] at hle
      omega
  have hw0_in : w0 ∈ (G.neighbors u).erase p :=
    (mem_erase_iff_of_nodup _ p w0 (neighbors_nodup G u)).mpr ⟨(mem_neighbors_iff G u w0).mpr huw0, hw0_ne_p⟩
  have hW_pos : 1 ≤ ((G.neighbors u).erase p).length := by
    cases he : (G.neighbors u).erase p with
    | nil => rw [he] at hw0_in; simp at hw0_in
    | cons _ _ => simp
  exact ⟨p, u, hp_lt, hu_lt, hpu_ne, hpu, hW_pos, hW_leaf⟩

/-! ## Section 4: Valid Pinned Sets & Universal Pinned Matching-Factorization Upper Bound -/

/-- A valid pinned hub set `S ⊆ V(G)`: nodup list of vertices of degree `≥ 2`, each with a leaf neighbor. -/
def ValidPinnedSet (G : FinGraph) (S : List Nat) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, u < G.n ∧ 2 ≤ G.deg u ∧ ∃ w < G.n, G.adj u w ∧ G.deg w = 1

theorem validPinnedSet_nil (G : FinGraph) : ValidPinnedSet G [] :=
  ⟨List.nodup_nil, fun _ h => by simp at h⟩

theorem validPinnedSet_erase {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S) (x : Nat) :
    ValidPinnedSet G (S.erase x) := by
  refine ⟨?_, fun u hu => hS.2 u (List.mem_of_mem_erase hu)⟩
  have haux : ∀ (l : List Nat), l.Nodup → (l.erase x).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a r ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      by_cases hax : a = x
      · subst hax; simp [hnd.2]
      · simp only [List.erase, beq_false_of_ne hax, List.nodup_cons]
        exact ⟨fun hm => hnd.1 (List.mem_of_mem_erase hm), ih hnd.2⟩
  exact haux S hS.1

/-- For ANY graph `G` and `ValidPinnedSet G S`, there exists a MAXIMUM matching `M` of `G`
    that matches EVERY `u ∈ S` to one of its own degree-1 leaf neighbors! -/
theorem exists_leaf_max_matching {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S) :
    ∃ M : List Nat, G.IsMatching M ∧ M.length = G.nu ∧
      ∀ u ∈ S, ∃ j ∈ M, ∃ (hj : j < G.edges.length), ∃ w < G.n,
        G.deg w = 1 ∧ (G.edges[j]'hj = (u, w) ∨ G.edges[j]'hj = (w, u)) := by
  rcases hS with ⟨hnd, hall⟩
  induction S with
  | nil =>
    rcases exists_max_matching G with ⟨M, hM, hlen⟩
    exact ⟨M, hM, hlen, fun _ h => by simp at h⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    rcases ih hnd.2 (fun v hv => hall v (List.mem_cons_of_mem _ hv)) with ⟨M, hM, hlen, hrest⟩
    rcases hall u (List.mem_cons_self ..) with ⟨hu_lt, hu_deg, w, hw_lt, huw, hw_deg⟩
    rcases adj_iff_exists_edge.mp huw with ⟨j_uw, hj_uw, he_uw⟩
    have hj_uw_only_w : ∀ k (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) w = true → k = j_uw := by
      rcases deg_eq_one_elim hw_deg with ⟨j0, hj0, hinc0, hall0⟩
      have hiw : edgeIncident (G.edges[j_uw]'hj_uw) w = true := by
        rcases he_uw with h | h <;> rw [h] <;> simp [edgeIncident]
      have hjeq : j_uw = j0 := hall0 j_uw hj_uw hiw
      subst hjeq; exact hall0
    by_cases hmem : j_uw ∈ M
    · refine ⟨M, hM, hlen, fun v hv => ?_⟩
      rw [List.mem_cons] at hv
      rcases hv with rfl | hvr
      · exact ⟨j_uw, hmem, hj_uw, w, hw_lt, hw_deg, he_uw⟩
      · exact hrest v hvr
    · -- `w` is NOT incident to any edge in `M`!
      have hno_w_M : ∀ k ∈ M, ∀ (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) w = false := by
        intro k hkM hk
        cases hc : edgeIncident (G.edges[k]'hk) w
        · rfl
        · exact (hmem ((hj_uw_only_w k hk hc) ▸ hkM)).elim
      -- `u` MUST be incident to some edge `k ∈ M` (otherwise `j_uw :: M` has size `ν + 1`)!
      have hex_k : ∃ k ∈ M, ∃ (hk : k < G.edges.length), edgeIncident (G.edges[k]'hk) u = true := by
        apply Classical.byContradiction
        intro hno
        have hM' : G.IsMatching (j_uw :: M) := by
          refine ⟨List.nodup_cons.mpr ⟨hmem, hM.1⟩, ?_, ?_⟩
          · intro j hj; rw [List.mem_cons] at hj
            rcases hj with rfl | hjM; exact hj_uw; exact hM.2.1 j hjM
          · intro j1 hj1 j2 hj2 hne h1 h2
            rw [List.mem_cons] at hj1 hj2
            have hdisj_uw : ∀ k ∈ M, ∀ (hk : k < G.edges.length),
                (G.edges[j_uw]'hj_uw).1 ≠ (G.edges[k]'hk).1 ∧
                (G.edges[j_uw]'hj_uw).1 ≠ (G.edges[k]'hk).2 ∧
                (G.edges[j_uw]'hj_uw).2 ≠ (G.edges[k]'hk).1 ∧
                (G.edges[j_uw]'hj_uw).2 ≠ (G.edges[k]'hk).2 := by
              intro k hkM hk
              have hnw := hno_w_M k hkM hk
              have hnu : edgeIncident (G.edges[k]'hk) u = false := by
                cases hc : edgeIncident (G.edges[k]'hk) u; rfl; exact (hno ⟨k, hkM, hk, hc⟩).elim
              have hu1 : (G.edges[k]'hk).1 ≠ u := fun h => by simp [edgeIncident, h] at hnu
              have hu2 : (G.edges[k]'hk).2 ≠ u := fun h => by simp [edgeIncident, h] at hnu
              have hw1 : (G.edges[k]'hk).1 ≠ w := fun h => by simp [edgeIncident, h] at hnw
              have hw2 : (G.edges[k]'hk).2 ≠ w := fun h => by simp [edgeIncident, h] at hnw
              rcases he_uw with h | h <;> rw [h]
              · exact ⟨Ne.symm hu1, Ne.symm hu2, Ne.symm hw1, Ne.symm hw2⟩
              · exact ⟨Ne.symm hw1, Ne.symm hw2, Ne.symm hu1, Ne.symm hu2⟩
            rcases hj1 with rfl | hj1M <;> rcases hj2 with rfl | hj2M
            · exact (hne rfl).elim
            · exact hdisj_uw j2 hj2M h2
            · have hd := hdisj_uw j1 hj1M h1
              exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
            · exact hM.2.2 j1 hj1M j2 hj2M hne h1 h2
        have := matching_le_nu hM'
        simp only [List.length_cons] at this
        omega
      rcases hex_k with ⟨k, hkM, hk_lt, hk_inc⟩
      let M' := j_uw :: M.erase k
      have hM'_len : M'.length = G.nu := by
        have := erase_length_of_mem M k hkM
        simp only [M', List.length_cons]; omega
      have hM'_nd : M'.Nodup := by
        rw [List.nodup_cons]
        refine ⟨fun hm => hmem (List.mem_of_mem_erase hm), ?_⟩
        have haux : ∀ (l : List Nat), l.Nodup → (l.erase k).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a r ihr =>
            intro h; rw [List.nodup_cons] at h
            by_cases hak : a = k
            · subst hak; simp [h.2]
            · simp only [List.erase, beq_false_of_ne hak, List.nodup_cons]
              exact ⟨fun hm => h.1 (List.mem_of_mem_erase hm), ihr h.2⟩
        exact haux M hM.1
      have hM'_match : G.IsMatching M' := by
        refine ⟨hM'_nd, ?_, ?_⟩
        · intro j hj; rw [List.mem_cons] at hj
          rcases hj with rfl | hjEr
          · exact hj_uw
          · exact hM.2.1 j (List.mem_of_mem_erase hjEr)
        · intro j1 hj1 j2 hj2 hne h1 h2
          rw [List.mem_cons] at hj1 hj2
          have hdisj_uw : ∀ j ∈ M.erase k, ∀ (hj : j < G.edges.length),
              (G.edges[j_uw]'hj_uw).1 ≠ (G.edges[j]'hj).1 ∧
              (G.edges[j_uw]'hj_uw).1 ≠ (G.edges[j]'hj).2 ∧
              (G.edges[j_uw]'hj_uw).2 ≠ (G.edges[j]'hj).1 ∧
              (G.edges[j_uw]'hj_uw).2 ≠ (G.edges[j]'hj).2 := by
            intro j hjEr hj
            have ⟨hjM, hjk⟩ := (mem_erase_iff_of_nodup M k j hM.1).mp hjEr
            have hnw := hno_w_M j hjM hj
            have hdk := hM.2.2 k hkM j hjM (Ne.symm hjk) hk_lt hj
            have hnu : edgeIncident (G.edges[j]'hj) u = false := by
              cases hc : edgeIncident (G.edges[j]'hj) u
              · rfl
              · exfalso
                rw [edgeIncident_iff] at hk_inc hc
                rcases hk_inc with a | a <;> rcases hc with b | b
                · exact hdk.1 (a.trans b.symm)
                · exact hdk.2.1 (a.trans b.symm)
                · exact hdk.2.2.1 (a.trans b.symm)
                · exact hdk.2.2.2 (a.trans b.symm)
            have hu1 : (G.edges[j]'hj).1 ≠ u := fun h => by simp [edgeIncident, h] at hnu
            have hu2 : (G.edges[j]'hj).2 ≠ u := fun h => by simp [edgeIncident, h] at hnu
            have hw1 : (G.edges[j]'hj).1 ≠ w := fun h => by simp [edgeIncident, h] at hnw
            have hw2 : (G.edges[j]'hj).2 ≠ w := fun h => by simp [edgeIncident, h] at hnw
            rcases he_uw with h | h <;> rw [h]
            · exact ⟨Ne.symm hu1, Ne.symm hu2, Ne.symm hw1, Ne.symm hw2⟩
            · exact ⟨Ne.symm hw1, Ne.symm hw2, Ne.symm hu1, Ne.symm hu2⟩
          rcases hj1 with rfl | hj1Er <;> rcases hj2 with rfl | hj2Er
          · exact (hne rfl).elim
          · exact hdisj_uw j2 hj2Er h2
          · have hd := hdisj_uw j1 hj1Er h1
            exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
          · exact hM.2.2 j1 (List.mem_of_mem_erase hj1Er) j2 (List.mem_of_mem_erase hj2Er) hne h1 h2
      refine ⟨M', hM'_match, hM'_len, fun v hv => ?_⟩
      rw [List.mem_cons] at hv
      rcases hv with rfl | hvr
      · exact ⟨j_uw, List.mem_cons_self .., hj_uw, w, hw_lt, hw_deg, he_uw⟩
      · rcases hrest v hvr with ⟨jv, hjvM, hjv_lt, wv, hwv_lt, hwv_deg, he_v⟩
        have hvu : v ≠ u := fun e => hnd.1 (e ▸ hvr)
        have hjvk : jv ≠ k := by
          intro heq; subst heq
          rw [edgeIncident_iff] at hk_inc
          rcases he_v with h | h <;> rw [h] at hk_inc
          · rcases hk_inc with h1 | h2
            · exact hvu h1
            · dsimp at h2; rw [h2] at hwv_deg; omega
          · rcases hk_inc with h1 | h2
            · dsimp at h1; rw [h1] at hwv_deg; omega
            · exact hvu h2
        have hjvEr : jv ∈ M.erase k := (mem_erase_iff_of_nodup M k jv hM.1).mpr ⟨hjvM, hjvk⟩
        exact ⟨jv, List.mem_cons_of_mem _ hjvEr, hjv_lt, wv, hwv_lt, hwv_deg, he_v⟩

theorem validPinnedSet_le_nu {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S) :
    S.length ≤ G.nu := by
  rcases exists_leaf_max_matching hS with ⟨M, hM, hlen, hmatch⟩
  -- Each `u ∈ S` has a distinct edge `j_u ∈ M` (because `G.edges[j_u]` has one deg≥2 endpoint `u` and one deg=1 endpoint!)
  have hex_f : ∀ u ∈ S, ∃ j ∈ M, ∃ (hj : j < G.edges.length), ∃ w < G.n,
      G.deg w = 1 ∧ (G.edges[j]'hj = (u, w) ∨ G.edges[j]'hj = (w, u)) := hmatch
  let f (u : Nat) : Nat := if h : u ∈ S then Classical.choose (hex_f u h) else 0
  have hf_mem : ∀ u ∈ S, f u ∈ M := by
    intro u hu; simp only [f, hu, dite_true]; exact (Classical.choose_spec (hex_f u hu)).1
  have hf_inj : ∀ u1 ∈ S, ∀ u2 ∈ S, f u1 = f u2 → u1 = u2 := by
    intro u1 h1 u2 h2 heq
    simp only [f, h1, h2, dite_true] at heq
    rcases Classical.choose_spec (hex_f u1 h1) with ⟨_, hj1, w1, _, hw1, he1⟩
    rcases Classical.choose_spec (hex_f u2 h2) with ⟨_, hj2, w2, _, hw2, he2⟩
    have hdeg1 := (hS.2 u1 h1).2.1
    have hdeg2 := (hS.2 u2 h2).2.1
    have hget : G.edges[Classical.choose (hex_f u1 h1)]'hj1 = G.edges[Classical.choose (hex_f u2 h2)]'hj2 := by
      congr 1
    rcases he1 with e1 | e1 <;> rcases he2 with e2 | e2 <;> rw [e1, e2] at hget
    · exact congrArg Prod.fst hget
    · have hw : u1 = w2 := congrArg Prod.fst hget; rw [hw] at hdeg1; omega
    · have hw : w1 = u2 := congrArg Prod.fst hget; rw [← hw] at hdeg2; omega
    · exact congrArg Prod.snd hget
  have hnd_map : (S.map f).Nodup := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ u ∈ L, u ∈ S) → (L.map f).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons a r ih =>
        intro hnd hsub; rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
        have hba := hf_inj b (hsub b (List.mem_cons_of_mem _ hb)) a (hsub a (List.mem_cons_self ..)) hab
        exact hnd.1 (hba ▸ hb)
    exact haux S hS.1 (fun _ h => h)
  have hle := nodup_length_le_of_subset hnd_map (fun j hj => by
    rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩; exact hf_mem u hu)
  simp only [List.length_map] at hle
  omega

theorem validPinnedSet_le_phi {G : FinGraph} {S : List Nat} (hS : ValidPinnedSet G S) :
    S.length ≤ G.phi := by
  have h1 := validPinnedSet_le_nu hS
  have h2 := two_mul_nu_le_n G
  rcases exists_max_matching G with ⟨M, hM, hlen⟩
  have h3 : G.nu ≤ G.edges.length := by
    rw [← hlen]
    have := nodup_length_le_of_subset hM.1 (fun j hj => List.mem_range.mpr (hM.2.1 j hj))
    simpa [List.length_range] using this
  unfold FinGraph.phi
  omega

/-- Helper: distributive matching factor for a pinned hub `a ∈ S` matched to leaf `b` (`deg b = 1`)
    costs `deg a + deg b - 1` monotone gates (saving 1 gate!). -/
theorem monUB_matched_pair_pinned_left (G : FinGraph) (S : List Nat) (hS_lt : ∀ u ∈ S, u < G.n)
    {j : Nat} (hj : j < G.edges.length)
    (haS : G.edges[j].1 ∈ S) (hdega : 2 ≤ G.deg G.edges[j].1)
    (hbNotS : G.edges[j].2 ∉ S) (hdegb : G.deg G.edges[j].2 = 1) :
    MonUB (fun env =>
      evalClause (protectedClause G G.edges[j].1) (fun y => if y ∈ S then false else env y) &&
      evalClause (protectedClause G G.edges[j].2) (fun y => if y ∈ S then false else env y))
      (G.deg G.edges[j].1 + G.deg G.edges[j].2 - 1) := by
  let a := G.edges[j].1
  let b := G.edges[j].2
  change a ∈ S at haS
  change 2 ≤ G.deg a at hdega
  change b ∉ S at hbNotS
  change G.deg b = 1 at hdegb
  have hja : j ∈ incidentEdgeIdxs G.edges a :=
    (mem_incidentEdgeIdxs_iff G.edges a j).mpr ⟨hj, by simp [edgeIncident, a]⟩
  have hjb : j ∈ incidentEdgeIdxs G.edges b :=
    (mem_incidentEdgeIdxs_iff G.edges b j).mpr ⟨hj, by simp [edgeIncident, b]⟩
  let la := ((incidentEdgeIdxs G.edges a).erase j).map (fun k => G.n + k)
  have hla_len : la.length + 1 = G.deg a := by
    simp only [la, List.length_map, FinGraph.deg]
    exact erase_length_of_mem _ j hja
  have hla_ne : la ≠ [] := by intro e; rw [e] at hla_len; simp at hla_len; omega
  have hcomb := monUB_or (monUB_var (G.n + j)) (monUB_and (monUB_orList la hla_ne) (monUB_var b))
  apply monUB_mono
  · apply monUB_eq hcomb
    intro env
    have hnotS_edge : ∀ k, G.n + k ∉ S := fun k hm => by have := hS_lt _ hm; omega
    have hcl_a : (env (G.n + j) || la.any env) =
        evalClause (protectedClause G a) (fun y => if y ∈ S then false else env y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def, haS, ite_true, Bool.false_eq_true, false_or, la]
      constructor
      · rintro (hej | ⟨k, hk_er, hk_env⟩)
        · exact ⟨j, hja, by simp [hnotS_edge j, hej]⟩
        · exact ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges a)).mp hk_er).1,
                 by simp [hnotS_edge k, hk_env]⟩
      · rintro ⟨k, hk, hk_env⟩
        simp only [hnotS_edge k, ite_false] at hk_env
        by_cases hkj : k = j
        · subst hkj; exact Or.inl hk_env
        · exact Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges a)).mpr ⟨hk, hkj⟩, hk_env⟩
    have hcl_b : (env (G.n + j) || env b) =
        evalClause (protectedClause G b) (fun y => if y ∈ S then false else env y) := by
      rcases deg_eq_one_elim hdegb with ⟨j0, hj0, hinc0, hall0⟩
      have hjeq : j = j0 := hall0 j hj (by simp [edgeIncident, b])
      subst hjeq
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def, hbNotS, ite_false]
      constructor
      · rintro (hej | hb)
        · exact Or.inr ⟨j, hjb, by simp [hnotS_edge j, hej]⟩
        · exact Or.inl hb
      · rintro (hb | ⟨k, hk_mem, hk_env⟩)
        · exact Or.inr hb
        · rcases (mem_incidentEdgeIdxs_iff G.edges b k).mp hk_mem with ⟨hk, hinc⟩
          have hkj : k = j := hall0 k hk hinc
          subst hkj
          simp only [hnotS_edge k, ite_false] at hk_env
          exact Or.inl hk_env
    show (env (G.n + j) || (la.any env && env b)) =
         (evalClause (protectedClause G a) (fun y => if y ∈ S then false else env y) &&
          evalClause (protectedClause G b) (fun y => if y ∈ S then false else env y))
    rw [← hcl_a, ← hcl_b]
    cases env (G.n + j) <;> cases la.any env <;> cases env b <;> rfl
  · change 0 + ((la.length - 1) + 0 + 1) + 1 ≤ G.deg a + G.deg b - 1
    omega

theorem monUB_matched_pair_pinned_right (G : FinGraph) (S : List Nat) (hS_lt : ∀ u ∈ S, u < G.n)
    {j : Nat} (hj : j < G.edges.length)
    (hbS : G.edges[j].2 ∈ S) (hdegb : 2 ≤ G.deg G.edges[j].2)
    (haNotS : G.edges[j].1 ∉ S) (hdega : G.deg G.edges[j].1 = 1) :
    MonUB (fun env =>
      evalClause (protectedClause G G.edges[j].1) (fun y => if y ∈ S then false else env y) &&
      evalClause (protectedClause G G.edges[j].2) (fun y => if y ∈ S then false else env y))
      (G.deg G.edges[j].1 + G.deg G.edges[j].2 - 1) := by
  let a := G.edges[j].1
  let b := G.edges[j].2
  change b ∈ S at hbS
  change 2 ≤ G.deg b at hdegb
  change a ∉ S at haNotS
  change G.deg a = 1 at hdega
  have hja : j ∈ incidentEdgeIdxs G.edges a :=
    (mem_incidentEdgeIdxs_iff G.edges a j).mpr ⟨hj, by simp [edgeIncident, a]⟩
  have hjb : j ∈ incidentEdgeIdxs G.edges b :=
    (mem_incidentEdgeIdxs_iff G.edges b j).mpr ⟨hj, by simp [edgeIncident, b]⟩
  let lb := ((incidentEdgeIdxs G.edges b).erase j).map (fun k => G.n + k)
  have hlb_len : lb.length + 1 = G.deg b := by
    simp only [lb, List.length_map, FinGraph.deg]
    exact erase_length_of_mem _ j hjb
  have hlb_ne : lb ≠ [] := by intro e; rw [e] at hlb_len; simp at hlb_len; omega
  have hcomb := monUB_or (monUB_var (G.n + j)) (monUB_and (monUB_var a) (monUB_orList lb hlb_ne))
  apply monUB_mono
  · apply monUB_eq hcomb
    intro env
    have hnotS_edge : ∀ k, G.n + k ∉ S := fun k hm => by have := hS_lt _ hm; omega
    have hcl_b : (env (G.n + j) || lb.any env) =
        evalClause (protectedClause G b) (fun y => if y ∈ S then false else env y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def, hbS, ite_true, Bool.false_eq_true, false_or, lb]
      constructor
      · rintro (hej | ⟨k, hk_er, hk_env⟩)
        · exact ⟨j, hjb, by simp [hnotS_edge j, hej]⟩
        · exact ⟨k, ((mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges b)).mp hk_er).1,
                 by simp [hnotS_edge k, hk_env]⟩
      · rintro ⟨k, hk, hk_env⟩
        simp only [hnotS_edge k, ite_false] at hk_env
        by_cases hkj : k = j
        · subst hkj; exact Or.inl hk_env
        · exact Or.inr ⟨k, (mem_erase_iff_of_nodup _ j k (incidentEdgeIdxs_nodup G.edges b)).mpr ⟨hk, hkj⟩, hk_env⟩
    have hcl_a : (env (G.n + j) || env a) =
        evalClause (protectedClause G a) (fun y => if y ∈ S then false else env y) := by
      rcases deg_eq_one_elim hdega with ⟨j0, hj0, hinc0, hall0⟩
      have hjeq : j = j0 := hall0 j hj (by simp [edgeIncident, a])
      subst hjeq
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, Bool.or_eq_true, List.any_cons, List.any_map,
                 List.any_eq_true, Function.comp_def, haNotS, ite_false]
      constructor
      · rintro (hej | ha)
        · exact Or.inr ⟨j, hja, by simp [hnotS_edge j, hej]⟩
        · exact Or.inl ha
      · rintro (ha | ⟨k, hk_mem, hk_env⟩)
        · exact Or.inr ha
        · rcases (mem_incidentEdgeIdxs_iff G.edges a k).mp hk_mem with ⟨hk, hinc⟩
          have hkj : k = j := hall0 k hk hinc
          subst hkj
          simp only [hnotS_edge k, ite_false] at hk_env
          exact Or.inl hk_env
    show (env (G.n + j) || (env a && lb.any env)) =
         (evalClause (protectedClause G a) (fun y => if y ∈ S then false else env y) &&
          evalClause (protectedClause G b) (fun y => if y ∈ S then false else env y))
    rw [← hcl_a, ← hcl_b]
    cases env (G.n + j) <;> cases lb.any env <;> cases env a <;> rfl
  · change 0 + (0 + (lb.length - 1) + 1) + 1 ≤ G.deg a + G.deg b - 1
    omega

/-- **Universal Pinned Matching-Factorization Monotone Upper Bound** (for Theorems 7 & 8):
    For EVERY graph `G` with `1 ≤ G.n` and EVERY `ValidPinnedSet G S`:
      `MonUB (pinSwitches (protectedFn G) S) (G.phi - S.length)`. -/
theorem pinSwitches_protectedFn_monUB {G : FinGraph} (hn : 1 ≤ G.n) {S : List Nat}
    (hS : ValidPinnedSet G S) :
    MonUB (pinSwitches (protectedFn G) S) (G.phi - S.length) := by
  rcases exists_leaf_max_matching hS with ⟨M, hM, hMlen, hleafM⟩
  have hS_lt : ∀ u ∈ S, u < G.n := fun u hu => (hS.2 u hu).1
  let mv := matchingVerts G M
  let unmatched := (List.range G.n).filter (fun v => !mv.contains v)
  let edgeHasPin (j : Nat) : Bool :=
    if h : j < G.edges.length then S.contains (G.edges[j]'h).1 || S.contains (G.edges[j]'h).2 else false
  let pairFactors : List (BoolFn Nat × Nat) :=
    M.map (fun j =>
      if h : j < G.edges.length then
        (fun env =>
          evalClause (protectedClause G (G.edges[j]'h).1) (fun y => if y ∈ S then false else env y) &&
          evalClause (protectedClause G (G.edges[j]'h).2) (fun y => if y ∈ S then false else env y),
         G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasPin j then 1 else 0))
      else (fun _ => true, 0))
  let singleFactors : List (BoolFn Nat × Nat) :=
    unmatched.map (fun v =>
      (fun env => evalClause (protectedClause G v) (fun y => if y ∈ S then false else env y), G.deg v))
  let allFactors := pairFactors ++ singleFactors
  -- Every `u ∈ S` lies in `mv` (matched to a leaf!), so NO vertex in `unmatched` lies in `S`.
  have hS_in_mv : ∀ u ∈ S, u ∈ mv := by
    intro u hu
    rcases hleafM u hu with ⟨j, hjM, hj, w, _, _, he⟩
    simp only [mv, matchingVerts, List.mem_flatMap]
    refine ⟨j, hjM, ?_⟩
    simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false]
    rcases he with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hunm_notS : ∀ v ∈ unmatched, v ∉ S := by
    intro v hv hvS
    have hnb := (List.mem_filter.mp hv).2
    simp only [Bool.not_eq_true'] at hnb
    have hc := List.contains_iff_mem.mpr (hS_in_mv v hvS)
    rw [hc] at hnb; cases hnb
  -- Every edge `j ∈ M` touching `S` has ONE endpoint in `S` (deg ≥ 2) and ONE degree-1 leaf endpoint (∉ S)!
  have hedge_pin_spec : ∀ j ∈ M, ∀ (hj : j < G.edges.length),
      ((G.edges[j]'hj).1 ∈ S → G.deg (G.edges[j]'hj).2 = 1 ∧ (G.edges[j]'hj).2 ∉ S) ∧
      ((G.edges[j]'hj).2 ∈ S → G.deg (G.edges[j]'hj).1 = 1 ∧ (G.edges[j]'hj).1 ∉ S) := by
    intro j hjM hj
    have huniq : ∀ u ∈ S, edgeIncident (G.edges[j]'hj) u = true →
        ∃ w < G.n, G.deg w = 1 ∧ (G.edges[j]'hj = (u, w) ∨ G.edges[j]'hj = (w, u)) := by
      intro u hu hinc
      rcases hleafM u hu with ⟨ju, hjuM, hju, w, hw_lt, hw_deg, he⟩
      have hjeq : j = ju := by
        apply Classical.byContradiction
        intro hne
        have hdis := hM.2.2 j hjM ju hjuM hne hj hju
        rw [edgeIncident_iff] at hinc
        rcases hinc with a | a <;> rcases he with b | b <;> rw [b] at hdis
        · exact hdis.1 a
        · exact hdis.2.1 a
        · exact hdis.2.2.1 a
        · exact hdis.2.2.2 a
      subst hjeq; exact ⟨w, hw_lt, hw_deg, he⟩
    have hne := (G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)).2.2
    constructor
    · intro h1S
      rcases huniq _ h1S (by simp [edgeIncident]) with ⟨w, _, hw_deg, he | he⟩
      · have h2w : (G.edges[j]'hj).2 = w := congrArg Prod.snd he
        rw [h2w]; exact ⟨hw_deg, fun hm => by have := (hS.2 w hm).2.1; omega⟩
      · have h1w : (G.edges[j]'hj).1 = w := congrArg Prod.fst he
        have hd := (hS.2 _ h1S).2.1; rw [h1w] at hd; omega
    · intro h2S
      rcases huniq _ h2S (by simp [edgeIncident]) with ⟨w, _, hw_deg, he | he⟩
      · have h2w : (G.edges[j]'hj).2 = w := congrArg Prod.snd he
        have hd := (hS.2 _ h2S).2.1; rw [h2w] at hd; omega
      · have h1w : (G.edges[j]'hj).1 = w := congrArg Prod.fst he
        rw [h1w]; exact ⟨hw_deg, fun hm => by have := (hS.2 w hm).2.1; omega⟩
  -- Standard vertex partition `mv ++ unmatched = List.range G.n`
  have hmv_sub : ∀ v ∈ mv, v < G.n := by
    intro v hv; simp only [mv, matchingVerts, List.mem_flatMap] at hv
    rcases hv with ⟨j, hjM, hvj⟩
    have hj := hM.2.1 j hjM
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
  -- Count how many edges of `M` have `edgeHasPin j = true`: EXACTLY `S.length`!
  have hpin_count : (M.map (fun j => if edgeHasPin j then 1 else 0)).sum = S.length := by
    have hmv_pin : (mv.map (fun v => if S.contains v then 1 else 0)).sum = S.length := by
      have h1 : (mv.map (fun v => if S.contains v then 1 else 0)).sum = (mv.filter (fun v => S.contains v)).length := by
        have haux : ∀ (l : List Nat), (l.map (fun v => if S.contains v then 1 else 0)).sum = (l.filter (fun v => S.contains v)).length := by
          intro l; induction l with
          | nil => rfl
          | cons a r ih =>
            simp only [List.map_cons, List.sum_cons, List.filter]
            rw [ih]
            cases hca : S.contains a
            · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
            · simp only [ite_true, List.length_cons]; omega
        exact haux mv
      rw [h1]
      apply nodup_length_eq (nodup_filter _ hmv_nd) hS.1
      intro v
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h => h.2, fun hvS => ⟨hS_in_mv v hvS, hvS⟩⟩
    rw [← hmv_pin]
    have haux : ∀ (L : List Nat), (∀ j ∈ L, j ∈ M) →
        (L.map (fun j => if edgeHasPin j then 1 else 0)).sum =
        ((matchingVerts G L).map (fun v => if S.contains v then 1 else 0)).sum := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons j r ih =>
        intro hsub
        have hjM := hsub j (List.mem_cons_self ..)
        have hj := hM.2.1 j hjM
        have hih := ih (fun k hk => hsub k (List.mem_cons_of_mem _ hk))
        have hsp := hedge_pin_spec j hjM hj
        simp only [matchingVerts, List.flatMap_cons, hj, dite_true, List.map_cons, List.sum_cons,
                   List.map_append, List.sum_append, List.map_nil, List.sum_nil, Nat.add_zero] at hih ⊢
        rw [← hih]
        congr 1
        dsimp only [edgeHasPin]; simp only [hj, dite_true]
        by_cases h1 : (G.edges[j]'hj).1 ∈ S
        · have h2 : (G.edges[j]'hj).2 ∉ S := (hsp.1 h1).2
          simp [h1, h2]
        · by_cases h2 : (G.edges[j]'hj).2 ∈ S
          · simp [h1, h2]
          · simp [h1, h2]
    exact haux M (fun _ h => h)
  -- Sum of factor costs + `S.length` = `2 * G.edges.length`!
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
              exact ⟨fun hmem => h.1 (List.mem_of_mem_erase hmem), ihy h.2⟩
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
  have hpair_sum : (pairFactors.map Prod.snd).sum + S.length = (mv.map G.deg).sum := by
    rw [← hpin_count]
    have haux : ∀ (L : List Nat), (∀ j ∈ L, j < G.edges.length) →
        ((L.map (fun j =>
          if h : j < G.edges.length then
            ((fun env : Nat → Bool =>
              evalClause (protectedClause G (G.edges[j]'h).1) (fun y => if y ∈ S then false else env y) &&
              evalClause (protectedClause G (G.edges[j]'h).2) (fun y => if y ∈ S then false else env y)),
             G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasPin j then 1 else 0))
          else (fun _ : Nat → Bool => true, 0))).map Prod.snd).sum +
        (L.map (fun j => if edgeHasPin j then 1 else 0)).sum =
        ((matchingVerts G L).map G.deg).sum := by
      intro L; induction L with
      | nil => intro _; simp [matchingVerts]
      | cons j r ih =>
        intro hlt
        have hj := hlt j (List.mem_cons_self ..)
        have hih := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        have hdeg1_pos : 1 ≤ G.deg (G.edges[j]'hj).1 := by
          have hm : j ∈ incidentEdgeIdxs G.edges (G.edges[j]'hj).1 :=
            (mem_incidentEdgeIdxs_iff G.edges _ j).mpr ⟨hj, by simp [edgeIncident]⟩
          unfold FinGraph.deg; cases hi : incidentEdgeIdxs G.edges (G.edges[j]'hj).1 with
          | nil => rw [hi] at hm; simp at hm
          | cons _ _ => simp
        simp only [matchingVerts, List.flatMap_cons, List.map_cons, List.sum_cons, hj, dite_true,
                   List.map_append, List.sum_append, List.map_nil, List.sum_nil, Nat.add_zero] at hih ⊢
        cases edgeHasPin j <;> simp at hih ⊢ <;> omega
    exact haux M hM.2.1
  have hsingle_sum : (singleFactors.map Prod.snd).sum = (unmatched.map G.deg).sum := by
    simp [singleFactors, Function.comp_def]
  have hall_sum : (allFactors.map Prod.snd).sum + S.length = 2 * G.edges.length := by
    rw [List.map_append, List.sum_append]
    have htot := hsum_deg_perm (mv ++ unmatched) (List.range G.n) G.deg hpart_nd List.nodup_range hpart_mem
    rw [List.map_append, List.sum_append, sum_deg_eq_two_edges G] at htot
    omega
  -- MonUB for each factor!
  have hmon_each : ∀ p ∈ allFactors, MonUB p.1 p.2 := by
    intro p hp; rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rcases List.mem_map.mp hp with ⟨j, hjM, rfl⟩
      have hj := hM.2.1 j hjM
      simp only [hj, dite_true]
      have hsp := hedge_pin_spec j hjM hj
      by_cases h1 : (G.edges[j]'hj).1 ∈ S
      · have hp1 : edgeHasPin j = true := by
          dsimp only [edgeHasPin]; simp only [hj, dite_true, List.contains_iff_mem.mpr h1, Bool.true_or]
        simp only [hp1, ite_true]
        exact monUB_matched_pair_pinned_left G S hS_lt hj h1 (hS.2 _ h1).2.1 (hsp.1 h1).2 (hsp.1 h1).1
      · by_cases h2 : (G.edges[j]'hj).2 ∈ S
        · have hp2 : edgeHasPin j = true := by
            dsimp only [edgeHasPin]; simp only [hj, dite_true, List.contains_iff_mem.mpr h2, Bool.or_true]
          simp only [hp2, ite_true]
          exact monUB_matched_pair_pinned_right G S hS_lt hj h2 (hS.2 _ h2).2.1 (hsp.2 h2).2 (hsp.2 h2).1
        · have hpf : edgeHasPin j = false := by
            dsimp only [edgeHasPin]; simp [hj, h1, h2]
          simp only [hpf, Bool.false_eq_true, ite_false, Nat.sub_zero]
          apply monUB_eq (monUB_matched_pair G hj)
          intro env
          have hcl_eq : ∀ w, w ∉ S → evalClause (protectedClause G w) env =
              evalClause (protectedClause G w) (fun y => if y ∈ S then false else env y) := by
            intro w hw
            apply Bool.eq_iff_iff.mpr
            simp only [protectedClause, evalClause, List.any_cons, List.any_map,
                       Bool.or_eq_true, List.any_eq_true, Function.comp_def, hw, ite_false]
            constructor
            · rintro (h | ⟨k, hk, he⟩)
              · exact Or.inl h
              · right; refine ⟨k, hk, ?_⟩
                have hne : G.n + k ∉ S := fun hm => by have := hS_lt _ hm; omega
                simp [hne, he]
            · rintro (h | ⟨k, hk, he⟩)
              · exact Or.inl h
              · right; refine ⟨k, hk, ?_⟩
                have hne : G.n + k ∉ S := fun hm => by have := hS_lt _ hm; omega
                simp only [hne, ite_false] at he; exact he
          rw [hcl_eq _ h1, hcl_eq _ h2]
    · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
      have hvNotS := hunm_notS v hv_unm
      apply monUB_eq (monUB_unmatched_vertex G v)
      intro env
      apply Bool.eq_iff_iff.mpr
      simp only [protectedClause, evalClause, List.any_cons, List.any_map,
                 Bool.or_eq_true, List.any_eq_true, Function.comp_def, hvNotS, ite_false]
      constructor
      · rintro (h | ⟨k, hk, he⟩)
        · exact Or.inl h
        · right; refine ⟨k, hk, ?_⟩
          have hne : G.n + k ∉ S := fun hm => by have := hS_lt _ hm; omega
          simp [hne, he]
      · rintro (h | ⟨k, hk, he⟩)
        · exact Or.inl h
        · right; refine ⟨k, hk, ?_⟩
          have hne : G.n + k ∉ S := fun hm => by have := hS_lt _ hm; omega
          simp only [hne, ite_false] at he; exact he
  have hcomb := monUB_andPairs allFactors hall_ne hmon_each
  apply monUB_mono
  · apply monUB_eq hcomb
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, pinSwitches_eval, protectedFn_iff]
    constructor
    · intro hall v hv
      have hvin : v ∈ mv ++ unmatched := (hpart_mem v).mpr (List.mem_range.mpr hv)
      rw [List.mem_append] at hvin
      rcases hvin with hvm | hvu
      · simp only [mv, matchingVerts, List.mem_flatMap] at hvm
        rcases hvm with ⟨j, hjM, hvj⟩
        have hj := hM.2.1 j hjM
        have hp_in := List.mem_append_left singleFactors (List.mem_map_of_mem (f := fun j =>
          if h : j < G.edges.length then
            (fun env =>
              evalClause (protectedClause G (G.edges[j]'h).1) (fun y => if y ∈ S then false else env y) &&
              evalClause (protectedClause G (G.edges[j]'h).2) (fun y => if y ∈ S then false else env y),
             G.deg (G.edges[j]'h).1 + G.deg (G.edges[j]'h).2 - (if edgeHasPin j then 1 else 0))
          else (fun _ => true, 0)) hjM)
        have hev := hall _ hp_in
        simp only [hj, dite_true, Bool.and_eq_true] at hev hvj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
        rcases hvj with rfl | rfl
        · exact (evalClause_protectedClause G _ _).mp hev.1
        · exact (evalClause_protectedClause G _ _).mp hev.2
      · have hp_in := List.mem_append_right pairFactors (List.mem_map_of_mem (f := fun v =>
          (fun env => evalClause (protectedClause G v) (fun y => if y ∈ S then false else env y), G.deg v)) hvu)
        exact (evalClause_protectedClause G v _).mp (hall _ hp_in)
    · intro hprot p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨j, hjM, rfl⟩
        have hj := hM.2.1 j hjM
        simp only [hj, dite_true, Bool.and_eq_true]
        have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
        exact ⟨(evalClause_protectedClause G _ _).mpr (hprot _ hlt.1),
               (evalClause_protectedClause G _ _).mpr (hprot _ hlt.2.1)⟩
      · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
        have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
        exact (evalClause_protectedClause G v _).mpr (hprot v hv)
  · have hle := matching_two_mul_le_n hM
    unfold FinGraph.phi
    omega

end FcKernel
