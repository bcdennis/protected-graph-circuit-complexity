import FcKernel.Graph

namespace FcKernel

/-!
# Fast Term-Mode Helpers for Pure-Kernel Proof-Term Certificate Replay

All helpers here are 100% pure Lean 4 kernel proofs (zero `sorry`, zero `native_decide`).
They allow generated certificate replay files to use pure term-mode expressions (`rfl` +
theorem applications) with zero tactic overhead.
-/

theorem le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem ne_of_bne {a b : Nat} (h : (a != b) = true) : a ≠ b :=
  bne_iff_ne.mp h

theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

theorem forall_mem_cons {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x :=
  fun _ h => match h with
    | .head _ => ha
    | .tail _ ht => has _ ht

theorem forall_bool2 {P : Bool → Bool → Prop}
    (h00 : P false false) (h01 : P false true)
    (h10 : P true false) (h11 : P true true) : ∀ a b : Bool, P a b :=
  fun a b => match a, b with
    | false, false => h00
    | false, true  => h01
    | true,  false => h10
    | true,  true  => h11

theorem f1Share_dep1 {f fc1 : CNF} {need v1 v2 : Nat} {a1 a2 : Bool}
    (hn : isNormCNF f = true) (hnc1 : isNormCNF fc1 = true)
    (hrc1 : restrictCNF f v1 a1 = fc1)
    (hd : cnfDependsOn fc1 v2 = true) :
    F1ShareKilled (evalCNF f) need v1 a1 v2 a2 := by
  left; left
  rw [restrictFn_eq_evalCNF hn hrc1]
  have hs1 := fun c hc => (isNormCNF_clauses hnc1 c hc).2
  exact (isNormCNF_dependsOn_iff hnc1 v2).mpr ((cnfDependsOn_iff_mem_essVars hs1 v2).mp hd)

theorem f1Share_dep2 {f fc2 : CNF} {need v1 v2 : Nat} {a1 a2 : Bool}
    (hn : isNormCNF f = true) (hnc2 : isNormCNF fc2 = true)
    (hrc2 : restrictCNF f v2 a2 = fc2)
    (hd : cnfDependsOn fc2 v1 = true) :
    F1ShareKilled (evalCNF f) need v1 a1 v2 a2 := by
  left; right; left
  rw [restrictFn_eq_evalCNF hn hrc2]
  have hs2 := fun c hc => (isNormCNF_clauses hnc2 c hc).2
  exact (isNormCNF_dependsOn_iff hnc2 v1).mpr ((cnfDependsOn_iff_mem_essVars hs2 v1).mp hd)

theorem f1Share_neq {f fc1 fc2 : CNF} {need v1 v2 : Nat} {a1 a2 : Bool}
    (hn : isNormCNF f = true) (hnc1 : isNormCNF fc1 = true) (hnc2 : isNormCNF fc2 = true)
    (hrc1 : restrictCNF f v1 a1 = fc1) (hrc2 : restrictCNF f v2 a2 = fc2)
    (hne : (fc1.all (fun c => fc2.contains c) && fc2.all (fun c => fc1.contains c)) = false) :
    F1ShareKilled (evalCNF f) need v1 a1 v2 a2 := by
  left; right; right
  rw [restrictFn_eq_evalCNF hn hrc1, restrictFn_eq_evalCNF hn hrc2]
  intro heq
  have hs1 := fun c hc => (isNormCNF_clauses hnc1 c hc).2
  have hs2 := fun c hc => (isNormCNF_clauses hnc2 c hc).2
  have hnd1 := isNormCNF_nodup hnc1
  have hnd2 := isNormCNF_nodup hnc2
  have hirr1 : ∀ c1 ∈ fc1, ∀ c2 ∈ fc1, (∀ v ∈ c1, v ∈ c2) → c1 = c2 := by
    intro c1 h1 c2 h2 hsub
    by_cases h12 : c1 = c2
    · exact h12
    · exfalso
      simp only [isNormCNF, Bool.and_eq_true] at hnc1
      exact ((isIrredundantAux_sound fc1 [] hnc1.2 hs1 (fun _ h => by simp at h)).2 c2 h2 c1 h1 h12) hsub
  have hirr2 : ∀ c1 ∈ fc2, ∀ c2 ∈ fc2, (∀ v ∈ c1, v ∈ c2) → c1 = c2 := by
    intro c1 h1 c2 h2 hsub
    by_cases h12 : c1 = c2
    · exact h12
    · exfalso
      simp only [isNormCNF, Bool.and_eq_true] at hnc2
      exact ((isIrredundantAux_sound fc2 [] hnc2.2 hs2 (fun _ h => by simp at h)).2 c2 h2 c1 h1 h12) hsub
  have hsame := irredundant_cnf_same_clauses hs1 hs2 hirr1 hirr2 (fun env => congrFun heq env)
  have hall1 : fc1.all (fun c => fc2.contains c) = true :=
    List.all_eq_true.mpr (fun c hc => List.contains_iff_mem.mpr ((hsame c).mp hc))
  have hall2 : fc2.all (fun c => fc1.contains c) = true :=
    List.all_eq_true.mpr (fun c hc => List.contains_iff_mem.mpr ((hsame c).mpr hc))
  rw [hall1, hall2] at hne
  cases hne

theorem f1Share_skm1 {f fc1 : CNF} {need n1 v1 v2 : Nat} {a1 a2 : Bool}
    (hn : isNormCNF f = true) (hrc1 : restrictCNF f v1 a1 = fc1)
    (hnc : cnfNonConst fc1 = true) (hle : need - 2 ≤ n1) (hlb : FcLB (evalCNF fc1) n1) :
    F1ShareKilled (evalCNF f) need v1 a1 v2 a2 := by
  right; left
  rw [restrictFn_eq_evalCNF hn hrc1]
  exact ⟨cnfNonConst_sound hnc, fcLB_mono hlb hle⟩

theorem f1Share_skm2 {f fn1 fnn : CNF} {need n2 v1 v2 : Nat} {a1 a2 : Bool}
    (hn : isNormCNF f = true) (hnn1 : isNormCNF fn1 = true)
    (hrn1 : restrictCNF f v1 (!a1) = fn1) (hrnn : restrictCNF fn1 v2 (!a2) = fnn)
    (hnc : cnfNonConst fnn = true) (hle : need - 1 ≤ n2) (hlb : FcLB (evalCNF fnn) n2) :
    F1ShareKilled (evalCNF f) need v1 a1 v2 a2 := by
  right; right
  have heq : restrictFn (restrictFn (evalCNF f) v1 (!a1)) v2 (!a2) = evalCNF fnn := by
    rw [restrictFn_eq_evalCNF hn hrn1]; exact restrictFn_eq_evalCNF hnn1 hrnn
  rw [heq]
  exact ⟨cnfNonConst_sound hnc, fcLB_mono hlb hle⟩

/-- Bridge a normalized CNF lower bound to any permutation of the exact same clauses! -/
theorem fcLB_of_cnf_perm {f1 f2 : CNF} {k : Nat}
    (h12 : f1.all (fun c => f2.contains c) = true)
    (h21 : f2.all (fun c => f1.contains c) = true)
    (hlb : FcLB (evalCNF f1) k) :
    FcLB (evalCNF f2) k := by
  have heq : evalCNF f1 = evalCNF f2 := by
    funext env
    apply Bool.eq_iff_iff.mpr
    rw [evalCNF_iff, evalCNF_iff]
    rw [List.all_eq_true] at h12 h21
    constructor
    · intro h c hc; exact h c (List.contains_iff_mem.mp (h21 c hc))
    · intro h c hc; exact h c (List.contains_iff_mem.mp (h12 c hc))
  rwa [← heq]

theorem fcLB_protected_of_cnf {G : FinGraph} {f : CNF} {k : Nat}
    (h12 : f.all (fun c => (protectedCNF G).contains c) = true)
    (h21 : (protectedCNF G).all (fun c => f.contains c) = true)
    (hlb : FcLB (evalCNF f) k) :
    FcLB (protectedFn G) k :=
  fcLB_of_cnf_perm h12 h21 hlb

theorem fcLB_cover_of_cnf {G : FinGraph} {f : CNF} {k : Nat}
    (heq : coverCNF G = f)
    (hlb : FcLB (evalCNF f) k) :
    FcLB (coverFn G) k := by
  unfold coverFn; rw [heq]; exact hlb

/-- Computable checker for `FinGraph.IsMatching` (discharged by `rfl`!). -/
def checkMatching (G : FinGraph) (M : List Nat) : Bool :=
  let rec noDup : List Nat → Bool
    | [] => true
    | x :: xs => !xs.contains x && noDup xs
  let rec disj : List Nat → Bool
    | [] => true
    | j :: rest =>
      (j < G.edges.length) &&
      let e1 := G.edges.getD j (0, 0)
      rest.all (fun k =>
        let e2 := G.edges.getD k (0, 0)
        (e1.1 != e2.1) && (e1.1 != e2.2) && (e1.2 != e2.1) && (e1.2 != e2.2)) &&
      disj rest
  noDup M && disj M

theorem isMatching_of_check {G : FinGraph} {M : List Nat}
    (h : checkMatching G M = true) : G.IsMatching M := by
  simp only [checkMatching, Bool.and_eq_true] at h
  have hnd : ∀ L, checkMatching.noDup L = true → L.Nodup := by
    intro L; induction L with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hx
      simp only [checkMatching.noDup, Bool.and_eq_true, Bool.not_eq_true'] at hx
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih hx.2⟩
      have hc := List.contains_iff_mem.mpr hm
      rw [hc] at hx; cases hx.1
  have hdisj_aux : ∀ L, checkMatching.disj G L = true →
      (∀ j ∈ L, j < G.edges.length) ∧
      ∀ j1 ∈ L, ∀ j2 ∈ L, j1 ≠ j2 →
        ∀ (h1 : j1 < G.edges.length) (h2 : j2 < G.edges.length),
          G.edges[j1].1 ≠ G.edges[j2].1 ∧ G.edges[j1].1 ≠ G.edges[j2].2 ∧
          G.edges[j1].2 ≠ G.edges[j2].1 ∧ G.edges[j1].2 ≠ G.edges[j2].2 := by
    intro L; induction L with
    | nil => intro _; exact ⟨fun _ hm => by simp at hm, fun _ hm => by simp at hm⟩
    | cons j rest ih =>
      intro hd
      simp only [checkMatching.disj, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hd
      have ⟨hlt_r, hdisj_r⟩ := ih hd.2.2
      refine ⟨fun k hk => ?_, fun j1 h1 j2 h2 hne hj1 hj2 => ?_⟩
      · rw [List.mem_cons] at hk; rcases hk with rfl | hk'; exact hd.1; exact hlt_r k hk'
      · rw [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
        · exact (hne rfl).elim
        · have hall := hd.2.1 j2 h2'
          rw [getD_eq_getElem G.edges j1 (0, 0) hj1, getD_eq_getElem G.edges j2 (0, 0) hj2] at hall
          exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2⟩
        · have hall := hd.2.1 j1 h1'
          rw [getD_eq_getElem G.edges j2 (0, 0) hj2, getD_eq_getElem G.edges j1 (0, 0) hj1] at hall
          exact ⟨Ne.symm hall.1.1.1, Ne.symm hall.1.2, Ne.symm hall.1.1.2, Ne.symm hall.2⟩
        · exact hdisj_r j1 h1' j2 h2' hne hj1 hj2
  have ⟨hlt, hdisj⟩ := hdisj_aux M h.2
  exact ⟨hnd M h.1, hlt, hdisj⟩

/-- Computable constructor helper for concrete `FinGraph`s (validates all 3 invariants via `rfl`!). -/
def checkFinGraph (n : Nat) (edges : List (Nat × Nat)) : Bool :=
  let rec noDup : List (Nat × Nat) → Bool
    | [] => true
    | e :: es => !es.contains e && noDup es
  edges.all (fun e => (e.1 < n) && (e.2 < n) && (e.1 != e.2)) &&
  noDup edges &&
  edges.all (fun e => !edges.contains (e.2, e.1))

def mkFinGraph (n : Nat) (edges : List (Nat × Nat))
    (h : checkFinGraph n edges = true) : FinGraph where
  n := n
  edges := edges
  wf_lt := by
    simp only [checkFinGraph, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    intro e he
    have := h.1.1 e he
    exact ⟨this.1.1, this.1.2, this.2⟩
  wf_nodup := by
    simp only [checkFinGraph, Bool.and_eq_true] at h
    have hnd : ∀ L, checkFinGraph.noDup L = true → L.Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hx; simp only [checkFinGraph.noDup, Bool.and_eq_true, Bool.not_eq_true'] at hx
        rw [List.nodup_cons]
        refine ⟨fun hm => ?_, ih hx.2⟩
        have hc := List.contains_iff_mem.mpr hm; rw [hc] at hx; cases hx.1
    exact hnd edges h.1.2
  wf_no_rev := by
    simp only [checkFinGraph, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    intro e he hrev
    have h1 := h.2 e he
    have hc := List.contains_iff_mem.mpr hrev
    rw [hc] at h1; cases h1

/-- Improved `fg_km9'` that only requires `isNormCNF fyc` when `dx = 2` and `isNormCNF fxc` when `dy = 2`. -/
theorem fg_km9' {f fxc fyc fc fcd : CNF} {need nc x y dx dy : Nat} {a b cv dv : Bool}
    (hn : isNormCNF f = true) (hnc_n : isNormCNF fc = true)
    (hrxc : restrictCNF f x a = fxc) (hryc : restrictCNF f y b = fyc)
    (hrc : restrictCNF f x cv = fc) (hrcd : restrictCNF fc y dv = fcd)
    (hdx : dx = 1 ∨ (dx = 2 ∧ isNormCNF fyc = true ∧ cnfDependsOn fyc x = true))
    (hdy : dy = 1 ∨ (dy = 2 ∧ isNormCNF fxc = true ∧ cnfDependsOn fxc y = true))
    (hnc : cnfNonConst fcd = true) (hle : need - (dx + dy) ≤ nc) (hlb : FcLB (evalCNF fcd) nc) :
    FirstGateKill (evalCNF f) need x y a b := by
  have heq_cd : restrictFn (restrictFn (evalCNF f) x cv) y dv = evalCNF fcd := by
    rw [restrictFn_eq_evalCNF hn hrc]; exact restrictFn_eq_evalCNF hnc_n hrcd
  apply FirstGateKill.km9 dx dy
    (by
      rcases hdx with rfl | ⟨rfl, hnyc, hd⟩
      · exact Or.inl rfl
      · right; refine ⟨rfl, ?_⟩
        have hs_yc := fun c hc => (isNormCNF_clauses hnyc c hc).2
        rw [restrictFn_eq_evalCNF hn hryc]
        exact (isNormCNF_dependsOn_iff hnyc x).mpr ((cnfDependsOn_iff_mem_essVars hs_yc x).mp hd))
    (by
      rcases hdy with rfl | ⟨rfl, hnxc, hd⟩
      · exact Or.inl rfl
      · right; refine ⟨rfl, ?_⟩
        have hs_xc := fun c hc => (isNormCNF_clauses hnxc c hc).2
        rw [restrictFn_eq_evalCNF hn hrxc]
        exact (isNormCNF_dependsOn_iff hnxc y).mpr ((cnfDependsOn_iff_mem_essVars hs_xc y).mp hd))
    cv dv
  · rw [heq_cd]; exact cnfNonConst_sound hnc
  · rw [heq_cd]; exact fcLB_mono hlb hle

end FcKernel
