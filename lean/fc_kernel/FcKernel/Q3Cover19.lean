import FcKernel.Landmarks
import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19

namespace FcKernel.Q3Cover19

open FcKernel FcKernel.Landmarks FcKernel.Certs

/-!
# Machine-Checked Exact Full-`FC` Complexity of Bare `COVER(Q_3)` and All 256 Partially-Protected 3-Cubes

Using ONLY Lean 4.36.0's trusted kernel (zero `sorry`, zero `native_decide`, zero extra axioms):
1. **`B_COVER_Q3_eq_19`**:
     `B(COVER(Q_3)) = C(COVER(Q_3)) = B_mon(COVER(Q_3)) = 19`
   Combining:
   - The 3,056-step pure-kernel proof certificate `cert_COVER_Q3_19` (Rules A/B/C in
     `FcKernel.Q3Cover19Rules` + topological finite-DAG infinite descent `DAG_DESCENT_FG`
     in `FcKernel.DagDescent`), and
   - The matching-factorization monotone upper bound (`coverFn_monUB_of_matching` on `M = [0, 5, 8, 11]`).
2. **`partialProtectedFn_fcLB_of_cover` & `partialProtectedFn_monUB_of_matching`**:
   Universal partial-protection lower and monotone upper bounds for ANY simple graph `G` with `δ(G) ≥ 2`.
3. **`B_Q3_partial_exact`** (All `2^8 = 256` Partially-Protected 3-Cubes Settled Exactly!):
   For EVERY switch subset `S ⊆ {0, ..., 7}`,
     `B(f_{Q_3, S}) = C(f_{Q_3, S}) = B_mon(f_{Q_3, S}) = 19 + |S|`.
4. **`B_Q3_plus_eq_27_direct`**:
   Direct 8-step `PIN_1` proof of `B(Q_3^+) = 27` straight from `COVER_Q3_19` alone!
-/

/-! ## Section 1: Exact Complexity of Bare `COVER(Q_3)` (`B = C = B_mon = 19`) -/

theorem graph_Q3_deg_ge_2 : ∀ v < graph_Q3.n, 2 ≤ graph_Q3.deg v := by
  intro v hv
  match v with
  | 0 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 0) = true)
  | 1 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 1) = true)
  | 2 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 2) = true)
  | 3 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 3) = true)
  | 4 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 4) = true)
  | 5 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 5) = true)
  | 6 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 6) = true)
  | 7 => exact le_of_ble (rfl : Nat.ble 2 (graph_Q3.deg 7) = true)
  | _ + 8 => exact absurd hv (by simp [graph_Q3, mkFinGraph])

theorem lb_COVER_Q3_19 : FcLB (coverFn graph_Q3) 19 :=
  fcLB_cover_of_cnf rfl cert_COVER_Q3_19

theorem ub_COVER_Q3_19 : MonUB (coverFn graph_Q3) 19 :=
  coverFn_monUB_of_matching (G := graph_Q3) (by decide) graph_Q3_deg_ge_2
    (M := [0, 5, 8, 11]) (isMatching_of_check rfl)

/-- **Crown Jewel Theorem (`B(COVER(Q_3)) = 19`):**
    The exact De Morgan (`FC` / $U_2$), general-circuit, and monotone circuit complexity
    of the bare 3-cube edge-cover function `COVER(Q_3)` is **19**. -/
theorem B_COVER_Q3_eq_19 : ExactComplexity (coverFn graph_Q3) 19 :=
  exactComplexity_of_bounds lb_COVER_Q3_19 ub_COVER_Q3_19

/-! ## Section 2: Partially-Protected Graphs `partialProtectedFn G S` -/

/-- Clause for vertex `v` in `G` when only vertices in `S` have switch variables.
    Variables `0 .. G.n - 1` are switches; variables `G.n .. G.n + |E| - 1` are edges. -/
def partialProtectedClause (G : FinGraph) (S : List Nat) (v : Nat) : Clause :=
  if S.contains v then
    v :: (incidentEdgeIdxs G.edges v).map (fun j => G.n + j)
  else
    (incidentEdgeIdxs G.edges v).map (fun j => G.n + j)

def partialProtectedCNF (G : FinGraph) (S : List Nat) : CNF :=
  (List.range G.n).map (partialProtectedClause G S)

def partialProtectedFn (G : FinGraph) (S : List Nat) : BoolFn Nat :=
  evalCNF (partialProtectedCNF G S)

theorem evalClause_partialProtectedClause (G : FinGraph) (S : List Nat) (v : Nat) (env : Nat → Bool) :
    evalClause (partialProtectedClause G S v) env = true ↔
      (v ∈ S ∧ env v = true) ∨ ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident G.edges[j] v = true ∧ env (G.n + j) = true := by
  unfold partialProtectedClause
  cases hcon : S.contains v
  · have hnot : v ∉ S := fun hm => by rw [List.contains_iff_mem.mpr hm] at hcon; cases hcon
    simp only [Bool.false_eq_true, ite_false, hnot, false_and, false_or]
    simp only [evalClause, List.any_map, List.any_eq_true, Function.comp_def]
    constructor
    · rintro ⟨j, hj_mem, hj_env⟩
      rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp hj_mem with ⟨hj, hinc⟩
      exact ⟨j, hj, hinc, hj_env⟩
    · rintro ⟨j, hj, hinc, hj_env⟩
      exact ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, hinc⟩, hj_env⟩
  · have hmem : v ∈ S := List.contains_iff_mem.mp hcon
    simp only [ite_true, hmem, true_and, evalClause, List.any_cons, Bool.or_eq_true,
               List.any_map, List.any_eq_true, Function.comp_def]
    constructor
    · rintro (hv | ⟨j, hj_mem, hj_env⟩)
      · exact Or.inl hv
      · rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp hj_mem with ⟨hj, hinc⟩
        exact Or.inr ⟨j, hj, hinc, hj_env⟩
    · rintro (hv | ⟨j, hj, hinc, hj_env⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨j, (mem_incidentEdgeIdxs_iff G.edges v j).mpr ⟨hj, hinc⟩, hj_env⟩

theorem partialProtectedFn_iff (G : FinGraph) (S : List Nat) (env : Nat → Bool) :
    partialProtectedFn G S env = true ↔
      ∀ v < G.n, (v ∈ S ∧ env v = true) ∨ ∃ (j : Nat) (hj : j < G.edges.length),
        edgeIncident G.edges[j] v = true ∧ env (G.n + j) = true := by
  simp only [partialProtectedFn, partialProtectedCNF, evalCNF_iff, List.mem_map, List.mem_range]
  constructor
  · intro h v hv
    exact (evalClause_partialProtectedClause G S v env).mp (h (partialProtectedClause G S v) ⟨v, hv, rfl⟩)
  · intro h c hc
    rcases hc with ⟨v, hv, rfl⟩
    exact (evalClause_partialProtectedClause G S v env).mpr (h v hv)

theorem partialProtectedFn_eq_protectedFn (G : FinGraph) :
    partialProtectedFn G (List.range G.n) = protectedFn G := by
  funext env
  apply Bool.eq_iff_iff.mpr
  rw [partialProtectedFn_iff, protectedFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with ⟨_, hve⟩ | he
    · exact Or.inl hve
    · exact Or.inr he
  · intro h v hv
    rcases h v hv with hve | he
    · exact Or.inl ⟨List.mem_range.mpr hv, hve⟩
    · exact Or.inr he

theorem partialProtectedFn_nil (G : FinGraph) (env : Nat → Bool) :
    partialProtectedFn G [] env = coverFn G (fun j => env (G.n + j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [partialProtectedFn_iff, coverFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with ⟨hm, _⟩ | he
    · cases hm
    · exact he
  · intro h v hv
    exact Or.inr (h v hv)

theorem partialProtectedFn_nonConst {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) (S : List Nat) :
    NonConst (partialProtectedFn G S) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  have h0 : partialProtectedFn G S (fun _ => false) = false := by
    cases h : partialProtectedFn G S (fun _ => false)
    · rfl
    · have hall := (partialProtectedFn_iff G S (fun _ => false)).mp h 0 (by omega)
      rcases hall with ⟨_, hf⟩ | ⟨_, _, _, hf⟩ <;> cases hf
  have h1 : partialProtectedFn G S (fun _ => true) = true := by
    apply (partialProtectedFn_iff G S (fun _ => true)).mpr
    intro v hv
    right
    have hd := hdeg v hv
    cases hinc : incidentEdgeIdxs G.edges v with
    | nil => unfold FinGraph.deg at hd; rw [hinc] at hd; simp at hd
    | cons j _ =>
      have hj_mem : j ∈ incidentEdgeIdxs G.edges v := by rw [hinc]; exact List.mem_cons_self ..
      rcases (mem_incidentEdgeIdxs_iff G.edges v j).mp hj_mem with ⟨hj, hi⟩
      exact ⟨j, hj, hi, rfl⟩
  rw [h0, h1]; decide

theorem partialProtectedFn_dependsOn_switch {G : FinGraph}
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) {S : List Nat} {u : Nat} (hu : u < G.n) (huS : u ∈ S) :
    DependsOn (partialProtectedFn G S) u := by
  let env : Nat → Bool := fun k =>
    if k < G.n then false
    else if h : k - G.n < G.edges.length then !edgeIncident G.edges[k - G.n] u
    else false
  refine ⟨env, ?_⟩
  have hfalse : partialProtectedFn G S (update env u false) = false := by
    cases h : partialProtectedFn G S (update env u false)
    · rfl
    · have hall := (partialProtectedFn_iff G S _).mp h u hu
      rcases hall with ⟨_, hfu⟩ | ⟨j, hj, hinc, hfe⟩
      · simp [update] at hfu
      · have hne : G.n + j ≠ u := by omega
        have hsub : G.n + j - G.n = j := by omega
        have hlt : ¬ (G.n + j < G.n) := by omega
        rw [update_other env hne] at hfe
        simp [env, hlt, hsub, hj, hinc] at hfe
  have htrue : partialProtectedFn G S (update env u true) = true := by
    apply (partialProtectedFn_iff G S _).mpr
    intro v hv
    by_cases hvu : v = u
    · subst hvu; left; exact ⟨huS, by simp [update]⟩
    · right
      rcases exists_incident_not_to (G := G) (Ne.symm hvu) (hdeg v hv) with ⟨j, hj, hinc_v, hnot_u⟩
      refine ⟨j, hj, hinc_v, ?_⟩
      have hne : G.n + j ≠ u := by omega
      have hsub : G.n + j - G.n = j := by omega
      have hlt : ¬ (G.n + j < G.n) := by omega
      rw [update_other env hne]
      simp [env, hlt, hsub, hj, hnot_u]
  rw [hfalse, htrue]; decide

theorem partialProtectedFn_restrict_switch_false {G : FinGraph} {u : Nat} {rest : List Nat}
    (hu : u < G.n) (hnot : u ∉ rest) :
    restrictFn (partialProtectedFn G (u :: rest)) u false = partialProtectedFn G rest := by
  funext env
  apply Bool.eq_iff_iff.mpr
  simp only [restrictFn]
  rw [partialProtectedFn_iff, partialProtectedFn_iff]
  constructor
  · intro h v hv
    rcases h v hv with ⟨hm, hve⟩ | ⟨j, hj, hinc, hje⟩
    · rw [List.mem_cons] at hm
      rcases hm with rfl | hmr
      · simp [update] at hve
      · have hne : v ≠ u := fun heq => hnot (heq ▸ hmr)
        exact Or.inl ⟨hmr, by simpa [update_other env hne] using hve⟩
    · have hne : G.n + j ≠ u := by omega
      exact Or.inr ⟨j, hj, hinc, by simpa [update_other env hne] using hje⟩
  · intro h v hv
    rcases h v hv with ⟨hmr, hve⟩ | ⟨j, hj, hinc, hje⟩
    · have hne : v ≠ u := fun heq => hnot (heq ▸ hmr)
      exact Or.inl ⟨List.mem_cons_of_mem _ hmr, by simpa [update_other env hne] using hve⟩
    · have hne : G.n + j ≠ u := by omega
      exact Or.inr ⟨j, hj, hinc, by simpa [update_other env hne] using hje⟩

/-- **Universal Partial-Protection Lower Bound (`PIN_1` induction):**
    For EVERY simple graph `G` with `1 ≤ |V|` and `δ(G) ≥ 2`, and EVERY subset `S ⊆ V(G)`,
    `B(COVER(G)) ≥ k → B(f_{G, S}) ≥ k + |S|`. -/
theorem partialProtectedFn_fcLB_of_cover {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v) {k : Nat} (hcov : FcLB (coverFn G) k) :
    ∀ (S : List Nat), S.Nodup → (∀ v ∈ S, v < G.n) →
      FcLB (partialProtectedFn G S) (k + S.length) := by
  intro S
  induction S with
  | nil =>
    intro _ _
    simp only [List.length_nil, Nat.add_zero]
    exact fcLB_of_var_equiv (fun b => b - G.n) hcov (fun env => by
      rw [partialProtectedFn_nil]
      congr 1; funext j; simp)
  | cons u rest ih =>
    intro hnd hsub
    rw [List.nodup_cons] at hnd
    have hu : u < G.n := hsub u (List.mem_cons_self ..)
    have hrest_sub : ∀ v ∈ rest, v < G.n := fun v hv => hsub v (List.mem_cons_of_mem _ hv)
    have hih := ih hnd.2 hrest_sub
    have hres := partialProtectedFn_restrict_switch_false (G := G) hu hnd.1
    have hdep := partialProtectedFn_dependsOn_switch (S := u :: rest) hdeg hu (List.mem_cons_self ..)
    have hnc : NonConst (restrictFn (partialProtectedFn G (u :: rest)) u false) := by
      rw [hres]; exact partialProtectedFn_nonConst hn hdeg rest
    have hlb : FcLB (restrictFn (partialProtectedFn G (u :: rest)) u false) (k + rest.length) := by
      rw [hres]; exact hih
    simpa [List.length_cons, Nat.add_assoc] using pin1_add hdep hnc hlb

/-- **Universal Partial-Protection Monotone Upper Bound (Matching Factorization):**
    For EVERY simple graph `G` with `1 ≤ |V|` and `δ(G) ≥ 2`, EVERY matching `M` of `G`,
    and EVERY switch subset `S ⊆ V(G)`,
      `B_mon(f_{G, S}) ≤ 2|E| - 1 - |M| + |S|`. -/
theorem partialProtectedFn_monUB_of_matching {G : FinGraph} (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, 2 ≤ G.deg v)
    {M : List Nat} (hM : G.IsMatching M)
    {S : List Nat} (hS_nd : S.Nodup) (hS_sub : ∀ v ∈ S, v < G.n) :
    MonUB (partialProtectedFn G S) (2 * G.edges.length - 1 - M.length + S.length) := by
  let sw : Nat → Nat := fun v => if S.contains v then 1 else 0
  let mv := matchingVerts G M
  let unmatched := (List.range G.n).filter (fun v => !mv.contains v)
  let pairFactors : List (BoolFn Nat × Nat) :=
    M.map (fun j =>
      if h : j < G.edges.length then
        (fun env => evalClause (partialProtectedClause G S G.edges[j].1) env &&
                    evalClause (partialProtectedClause G S G.edges[j].2) env,
         G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2 + sw G.edges[j].1 + sw G.edges[j].2)
      else (fun _ => true, 0))
  let singleFactors : List (BoolFn Nat × Nat) :=
    unmatched.map (fun v => (fun env => evalClause (partialProtectedClause G S v) env,
                             G.deg v - 1 + sw v))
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
  have hsum_perm : ∀ (l1 l2 : List Nat) (g : Nat → Nat),
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → (l1.map g).sum = (l2.map g).sum := by
    intro l1; induction l1 with
    | nil => intro l2 g _ _ hiff; cases l2 with | nil => rfl | cons b _ => exact ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil).elim
    | cons a r ih =>
      intro l2 g hnd1 hnd2 hiff; rw [List.nodup_cons] at hnd1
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
      have hsum_er : ∀ (xs : List Nat), a ∈ xs → (xs.map g).sum = g a + ((xs.erase a).map g).sum := by
        intro xs; induction xs with
        | nil => intro h; simp at h
        | cons y ys ihy =>
          intro h; by_cases hya : y = a
          · subst hya; simp
          · have ha_ys : a ∈ ys := by rw [List.mem_cons] at h; rcases h with rfl | h; exact (hya rfl).elim; exact h
            simp only [List.erase, beq_false_of_ne hya, List.map_cons, List.sum_cons, ihy ha_ys]; omega
      rw [List.map_cons, List.sum_cons, ih (l2.erase a) g hnd1.2 hnd_er hiff', ← hsum_er l2 ha2]
  have hsum_sw_range : ((List.range G.n).map sw).sum = S.length := by
    have haux : ∀ (L : List Nat), L.Nodup → (∀ v ∈ L, v < G.n) →
        ((List.range G.n).map (fun v => if L.contains v then 1 else 0)).sum = L.length := by
      intro L
      induction L with
      | nil =>
        intro _ _
        have h0 : ∀ xs : List Nat, (xs.map (fun _ => 0)).sum = 0 := by
          intro xs; induction xs with | nil => rfl | cons _ _ iht => simp [iht]
        simpa using h0 (List.range G.n)
      | cons a rest ihr =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        have ha : a < G.n := hsub a (List.mem_cons_self ..)
        have hrest := ihr hnd.2 (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
        have hstep : ∀ v, (if (a :: rest).contains v then 1 else 0) =
            (if v = a then 1 else 0) + (if rest.contains v then 1 else 0) := by
          intro v
          by_cases hva : v = a
          · subst hva
            have hc1 : (v :: rest).contains v = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
            have hc2 : rest.contains v = false := by
              cases hc : rest.contains v; rfl; exact (hnd.1 (List.contains_iff_mem.mp hc)).elim
            rw [hc1, hc2]; simp
          · have hce : (a :: rest).contains v = rest.contains v := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.contains_iff_mem, List.mem_cons]
              exact ⟨fun h => h.resolve_left hva, Or.inr⟩
            rw [hce]; simp [hva]
        have hsum_add : ∀ (xs : List Nat) (f1 f2 : Nat → Nat),
            (xs.map (fun v => f1 v + f2 v)).sum = (xs.map f1).sum + (xs.map f2).sum := by
          intro xs f1 f2; induction xs with | nil => rfl | cons _ _ iht => simp [iht]; omega
        have hsum_eq : ∀ m, ((List.range m).map (fun v => if v = a then 1 else 0)).sum =
            if a < m then 1 else 0 := by
          intro m; induction m with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.map_append, List.sum_append, ihk]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            by_cases hak : k = a
            · subst hak; have : ¬ (k < k) := Nat.lt_irrefl k; have : k < k + 1 := Nat.lt_succ_self k; simp [*]
            · have : (a < k + 1) ↔ (a < k) := by omega
              simp [hak, this]
        have hmap_eq : ((List.range G.n).map (fun v => if (a :: rest).contains v then 1 else 0)) =
            (List.range G.n).map (fun v => (if v = a then 1 else 0) + (if rest.contains v then 1 else 0)) :=
          List.map_congr_left (fun v _ => hstep v)
        rw [hmap_eq, hsum_add, hsum_eq G.n, hrest]
        simp [ha]; omega
    exact haux S hS_nd hS_sub
  have hsum_add : ∀ (xs : List Nat) (f1 f2 : Nat → Nat),
      (xs.map (fun v => f1 v + f2 v)).sum = (xs.map f1).sum + (xs.map f2).sum := by
    intro xs f1 f2; induction xs with | nil => rfl | cons _ _ iht => simp [iht]; omega
  have hpair_sum : (pairFactors.map Prod.snd).sum + mv.length =
      (mv.map (fun v => G.deg v + sw v)).sum := by
    have haux : ∀ (L : List Nat), (∀ j ∈ L, j < G.edges.length) →
        ((L.map (fun j =>
          if h : j < G.edges.length then
            (fun env => evalClause (partialProtectedClause G S G.edges[j].1) env &&
                        evalClause (partialProtectedClause G S G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2 + sw G.edges[j].1 + sw G.edges[j].2)
          else (fun _ => true, 0))).map Prod.snd).sum + (matchingVerts G L).length =
        ((matchingVerts G L).map (fun v => G.deg v + sw v)).sum := by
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
  have hsingle_sum : (singleFactors.map Prod.snd).sum + unmatched.length =
      (unmatched.map (fun v => G.deg v + sw v)).sum := by
    have haux : ∀ (l : List Nat), (∀ v ∈ l, 1 ≤ G.deg v) →
        (l.map (fun v => G.deg v - 1 + sw v)).sum + l.length = (l.map (fun v => G.deg v + sw v)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons v vs ihv =>
        intro hpos
        have h1 := hpos v (List.mem_cons_self ..)
        have h2 := ihv (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
        simp only [List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢; omega
    have hsf : singleFactors.map Prod.snd = unmatched.map (fun v => G.deg v - 1 + sw v) := by
      simp [singleFactors, Function.comp_def]
    rw [hsf]
    exact haux unmatched (fun v hv => by
      have := hdeg v (List.mem_range.mp (List.mem_filter.mp hv).1); omega)
  have hall_sum : (allFactors.map Prod.snd).sum + G.n = 2 * G.edges.length + S.length := by
    rw [List.map_append, List.sum_append]
    have htot := hsum_perm (mv ++ unmatched) (List.range G.n) (fun v => G.deg v + sw v)
      hpart_nd List.nodup_range hpart_mem
    rw [List.map_append, List.sum_append] at htot
    rw [hsum_add (List.range G.n) G.deg sw, sum_deg_eq_two_edges G, hsum_sw_range] at htot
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
      let lu_edges := ((incidentEdgeIdxs G.edges u).erase j).map (fun k => G.n + k)
      let lv_edges := ((incidentEdgeIdxs G.edges v).erase j).map (fun k => G.n + k)
      let lu := if S.contains u then u :: lu_edges else lu_edges
      let lv := if S.contains v then v :: lv_edges else lv_edges
      have hlu_len : lu.length = G.deg u - 1 + sw u := by
        have her := erase_length_of_mem (incidentEdgeIdxs G.edges u) j hju
        dsimp only [lu, lu_edges, sw]
        cases S.contains u <;> simp <;> unfold FinGraph.deg <;> omega
      have hlv_len : lv.length = G.deg v - 1 + sw v := by
        have her := erase_length_of_mem (incidentEdgeIdxs G.edges v) j hjv
        dsimp only [lv, lv_edges, sw]
        cases S.contains v <;> simp <;> unfold FinGraph.deg <;> omega
      have hne_u : lu ≠ [] := by intro e; rw [e] at hlu_len; simp at hlu_len; omega
      have hne_v : lv ≠ [] := by intro e; rw [e] at hlv_len; simp at hlv_len; omega
      have hcomb := monUB_or (monUB_var (G.n + j)) (monUB_and (monUB_orList lu hne_u) (monUB_orList lv hne_v))
      apply monUB_mono
      · apply monUB_eq hcomb
        intro env
        have hcl : ∀ (w : Nat) (hjw : j ∈ incidentEdgeIdxs G.edges w),
            (env (G.n + j) ||
              (if S.contains w then w :: ((incidentEdgeIdxs G.edges w).erase j).map (fun k => G.n + k)
               else ((incidentEdgeIdxs G.edges w).erase j).map (fun k => G.n + k)).any env) =
            evalClause (partialProtectedClause G S w) env := by
          intro w hjw
          apply Bool.eq_iff_iff.mpr
          rw [evalClause_partialProtectedClause]
          have hnd_w := incidentEdgeIdxs_nodup G.edges w
          cases hcon : S.contains w
          · have hnot : w ∉ S := fun hm => by rw [List.contains_iff_mem.mpr hm] at hcon; cases hcon
            simp only [Bool.false_eq_true, ite_false, hnot, false_and, false_or,
                       Bool.or_eq_true, List.any_map, List.any_eq_true, Function.comp_def]
            constructor
            · rintro (hej | ⟨k, hk_er, hke⟩)
              · rcases (mem_incidentEdgeIdxs_iff G.edges w j).mp hjw with ⟨hjl, hi⟩
                exact ⟨j, hjl, hi, hej⟩
              · have hk_mem := ((mem_erase_iff_of_nodup _ j k hnd_w).mp hk_er).1
                rcases (mem_incidentEdgeIdxs_iff G.edges w k).mp hk_mem with ⟨hkl, hi⟩
                exact ⟨k, hkl, hi, hke⟩
            · rintro ⟨k, hkl, hi, hke⟩
              by_cases hkj : k = j
              · subst hkj; exact Or.inl hke
              · right
                have hk_mem := (mem_incidentEdgeIdxs_iff G.edges w k).mpr ⟨hkl, hi⟩
                exact ⟨k, (mem_erase_iff_of_nodup _ j k hnd_w).mpr ⟨hk_mem, hkj⟩, hke⟩
          · have hmem : w ∈ S := List.contains_iff_mem.mp hcon
            simp only [ite_true, hmem, true_and, List.any_cons, Bool.or_eq_true,
                       List.any_map, List.any_eq_true, Function.comp_def]
            constructor
            · rintro (hej | hw | ⟨k, hk_er, hke⟩)
              · rcases (mem_incidentEdgeIdxs_iff G.edges w j).mp hjw with ⟨hjl, hi⟩
                exact Or.inr ⟨j, hjl, hi, hej⟩
              · exact Or.inl hw
              · have hk_mem := ((mem_erase_iff_of_nodup _ j k hnd_w).mp hk_er).1
                rcases (mem_incidentEdgeIdxs_iff G.edges w k).mp hk_mem with ⟨hkl, hi⟩
                exact Or.inr ⟨k, hkl, hi, hke⟩
            · rintro (hw | ⟨k, hkl, hi, hke⟩)
              · exact Or.inr (Or.inl hw)
              · by_cases hkj : k = j
                · subst hkj; exact Or.inl hke
                · right; right
                  have hk_mem := (mem_incidentEdgeIdxs_iff G.edges w k).mpr ⟨hkl, hi⟩
                  exact ⟨k, (mem_erase_iff_of_nodup _ j k hnd_w).mpr ⟨hk_mem, hkj⟩, hke⟩
        rw [← hcl u hju, ← hcl v hjv]
        dsimp only [lu, lv, lu_edges, lv_edges]
        cases env (G.n + j) <;> simp
      · dsimp only [u, v] at hdu hdv hlu_len hlv_len
        omega
    · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
      have hv_lt : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
      have hdv := hdeg v hv_lt
      have hcl_len : (partialProtectedClause G S v).length = G.deg v + sw v := by
        unfold partialProtectedClause; dsimp only [sw]
        cases S.contains v <;> simp [FinGraph.deg] <;> omega
      have hne : partialProtectedClause G S v ≠ [] := by
        intro e; rw [e] at hcl_len; simp at hcl_len; omega
      apply monUB_mono (monUB_orList (partialProtectedClause G S v) hne)
      rw [hcl_len]; omega
  have hmain := monUB_andPairs allFactors hall_ne hmon_each
  apply monUB_mono
  · apply monUB_eq hmain
    intro env
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, partialProtectedFn_iff]
    constructor
    · intro hall v hv
      have hvin : v ∈ mv ∨ v ∈ unmatched := List.mem_append.mp ((hpart_mem v).mpr (List.mem_range.mpr hv))
      rcases hvin with hvm | hvu
      · simp only [mv, matchingVerts, List.mem_flatMap] at hvm
        rcases hvm with ⟨j, hj_mem, hvj⟩
        have hj := hM.2.1 j hj_mem
        have hp_in : (if h : j < G.edges.length then
            (fun env => evalClause (partialProtectedClause G S G.edges[j].1) env &&
                        evalClause (partialProtectedClause G S G.edges[j].2) env,
             G.deg G.edges[j].1 + G.deg G.edges[j].2 - 2 + sw G.edges[j].1 + sw G.edges[j].2)
          else (fun _ => true, 0)) ∈ allFactors :=
          List.mem_append_left _ (List.mem_map_of_mem hj_mem)
        have hev := hall _ hp_in
        simp only [hj, dite_true, Bool.and_eq_true] at hev hvj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvj
        rcases hvj with rfl | rfl
        · exact (evalClause_partialProtectedClause G S _ env).mp hev.1
        · exact (evalClause_partialProtectedClause G S _ env).mp hev.2
      · have hp_in : (fun env => evalClause (partialProtectedClause G S v) env,
                      G.deg v - 1 + sw v) ∈ allFactors :=
          List.mem_append_right _ (List.mem_map_of_mem hvu)
        exact (evalClause_partialProtectedClause G S v env).mp (hall _ hp_in)
    · intro hprot p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨j, hj_mem, rfl⟩
        have hj := hM.2.1 j hj_mem
        simp only [hj, dite_true, Bool.and_eq_true]
        have hlt := G.wf_lt G.edges[j] (List.getElem_mem hj)
        exact ⟨(evalClause_partialProtectedClause G S _ env).mpr (hprot _ hlt.1),
               (evalClause_partialProtectedClause G S _ env).mpr (hprot _ hlt.2.1)⟩
      · rcases List.mem_map.mp hp with ⟨v, hv_unm, rfl⟩
        have hv : v < G.n := List.mem_range.mp (List.mem_filter.mp hv_unm).1
        exact (evalClause_partialProtectedClause G S v env).mpr (hprot v hv)
  · rw [hall_len]
    have hle := matching_two_mul_le_n hM
    have h2e : 2 * G.n ≤ 2 * G.edges.length := by
      have hge : ∀ (xs : List Nat), (∀ v ∈ xs, 2 ≤ G.deg v) → 2 * xs.length ≤ (xs.map G.deg).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons a r ihr =>
          intro h
          have h1 := h a (List.mem_cons_self ..)
          have h2 := ihr (fun v hv => h v (List.mem_cons_of_mem _ hv))
          simp only [List.length_cons, List.map_cons, List.sum_cons] at h2 ⊢; omega
      have := hge (List.range G.n) (fun v hv => hdeg v (List.mem_range.mp hv))
      rw [List.length_range, sum_deg_eq_two_edges G] at this
      exact this
    omega

/-! ## Section 3: Exact Complexity of All `2^8 = 256` Partially-Protected 3-Cubes -/

/-- **Corollary (All `2^8 = 256` Partially-Protected 3-Cubes Settled Exactly):**
    For EVERY subset `S ⊆ {0, ..., 7}` of protected vertices of `Q_3`,
      `B(f_{Q_3, S}) = C(f_{Q_3, S}) = B_mon(f_{Q_3, S}) = 19 + |S|`. -/
theorem B_Q3_partial_exact (S : List Nat) (hnd : S.Nodup) (hsub : ∀ v ∈ S, v < graph_Q3.n) :
    ExactComplexity (partialProtectedFn graph_Q3 S) (19 + S.length) := by
  have hlb : FcLB (partialProtectedFn graph_Q3 S) (19 + S.length) :=
    partialProtectedFn_fcLB_of_cover (G := graph_Q3) (by decide) graph_Q3_deg_ge_2
      lb_COVER_Q3_19 S hnd hsub
  have hub : MonUB (partialProtectedFn graph_Q3 S) (19 + S.length) := by
    have h := partialProtectedFn_monUB_of_matching (G := graph_Q3) (by decide)
      graph_Q3_deg_ge_2 (M := [0, 5, 8, 11]) (isMatching_of_check rfl) hnd hsub
    simpa [graph_Q3, mkFinGraph] using h
  exact exactComplexity_of_bounds hlb hub

/-- **Direct 8-Step `PIN_1` Proof of `B(Q_3^+) = 27` from `COVER_Q3_19` Alone:**
    Specializing `B_Q3_partial_exact` to `S = [0, 1, 2, 3, 4, 5, 6, 7]` gives a second,
    completely independent proof of `ExactComplexity (protectedFn graph_Q3) 27` without
    invoking `Q3-e` or Theorem 5! -/
theorem B_Q3_plus_eq_27_direct : ExactComplexity (protectedFn graph_Q3) 27 := by
  have h := B_Q3_partial_exact (List.range graph_Q3.n) List.nodup_range
    (fun v hv => List.mem_range.mp hv)
  rw [partialProtectedFn_eq_protectedFn] at h
  simpa [graph_Q3, mkFinGraph] using h

end FcKernel.Q3Cover19
