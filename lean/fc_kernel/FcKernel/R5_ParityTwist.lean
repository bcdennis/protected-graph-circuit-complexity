/-
  FcKernel/R5_ParityTwist.lean
  Formalization of Round-3 Result 7 — **Topological Parity Twist Dichotomy**:
    For all `k ≥ 3`:
    - **Odd Prisms `Y_{2m+1}` (`prismGraph k`, `k % 2 = 1`) & Even Möbius Ladders `M_{2m}`
      (`mobiusGraph k`, `k % 2 = 0`):** **Bicritical** — deleting ANY distinct pair `(u, v)`
      leaves a perfect matching (`0` obstructed pairs!).
    - **Even Prisms `Y_{2m}` (`prismGraph k`, `k % 2 = 0`) & Odd Möbius Ladders `M_{2m+1}`
      (`mobiusGraph k`, `k % 2 = 1`):** **Balanced bipartite** — `G - {u, v}` has a perfect
      matching **if and only if** `u` and `v` have opposite colors (exact same-color obstructed pairs!).
  Pure Lean 4.36.0 (`Init`/`Std` only): ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`.
-/

import FcKernel.R5_BareTrees

namespace FcKernel

open Classical

/-! ## Section 1: Perfect Matchings of `G - {u, v}`, Bicriticality, and Balanced Bipartiteness -/

/-- `G - {u, v}` has a perfect matching: a matching `M` of `G` covering all `G.n - 2`
    vertices other than `u` and `v`. -/
def HasPMDeletingPair (G : FinGraph) (u v : Nat) : Prop :=
  ∃ M : List Nat, G.IsMatching M ∧ 2 * M.length + 2 = G.n ∧
    u ∉ matchingVerts G M ∧ v ∉ matchingVerts G M

/-- A graph `G` is bicritical (every pair of distinct vertices deleted leaves a perfect matching). -/
def IsBicritical (G : FinGraph) : Prop :=
  ∀ u v, u < G.n → v < G.n → u ≠ v → HasPMDeletingPair G u v

/-- A proper 2-coloring of `G`. -/
def IsProper2Coloring (G : FinGraph) (color : Nat → Bool) : Prop :=
  ∀ u v, G.adj u v → color u ≠ color v

/-- `G` is balanced bipartite with respect to 2-coloring `color`. -/
def IsBalancedBipartite (G : FinGraph) (color : Nat → Bool) : Prop :=
  IsProper2Coloring G color ∧
  ((List.range G.n).filter (fun v => color v)).length =
  ((List.range G.n).filter (fun v => !color v)).length

/-- Even-length sequence of vertices paired consecutively by edges of `G`. -/
inductive EvenPairs (G : FinGraph) : List Nat → Prop
  | nil : EvenPairs G []
  | cons {a b : Nat} {rest : List Nat} : G.adj a b → EvenPairs G rest → EvenPairs G (a :: b :: rest)

theorem EvenPairs.append {G : FinGraph} {L1 L2 : List Nat}
    (h1 : EvenPairs G L1) (h2 : EvenPairs G L2) : EvenPairs G (L1 ++ L2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact EvenPairs.cons hab ih

theorem EvenPairs.of_interval {G : FinGraph} (f : Nat → Nat) :
    ∀ (s len : Nat), len % 2 = 0 →
      (∀ i < len, i % 2 = 0 → G.adj (f (s + i)) (f (s + i + 1))) →
      EvenPairs G ((List.range len).map (fun i => f (s + i))) := by
  intro s len
  induction len using Nat.strongRecOn generalizing s with
  | _ len ih =>
    intro hev hadj
    match len with
    | 0 => exact EvenPairs.nil
    | 1 => omega
    | m + 2 =>
      have hrange : List.range (m + 2) = 0 :: 1 :: (List.range m).map (· + 2) := by
        have h1 := list_range_succ_eq_cons (m + 1)
        have h2 := list_range_succ_eq_cons m
        rw [h1, h2, List.map_cons, List.map_map]
        rfl
      rw [hrange, List.map_cons, List.map_cons, List.map_map]
      have h0 : G.adj (f (s + 0)) (f (s + 1)) := hadj 0 (by omega) rfl
      refine EvenPairs.cons h0 ?_
      have hrest := ih m (by omega) (s + 2) (by omega) (fun i hi hie => by
        have := hadj (i + 2) (by omega) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
      have hmap_eq : (List.range m).map ((fun i => f (s + i)) ∘ (· + 2)) =
                     (List.range m).map (fun i => f (s + 2 + i)) := by
        apply List.map_congr_left
        intro i _; simp [Nat.add_comm, Nat.add_left_comm]
      rwa [hmap_eq]

private theorem mod_add_mod_left (a b n : Nat) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_sub_of_ge {a n : Nat} (h1 : n ≤ a) (h2 : a < 2 * n) : a % n = a - n := by
  calc a % n = (n + (a - n)) % n := congrArg (· % n) (by omega)
    _ = (a - n) % n := Nat.add_mod_left n (a - n)
    _ = a - n := Nat.mod_eq_of_lt (by omega)

/-- Helper: build a matching `M` from `EvenPairs G L` covering all vertices in `L`. -/
theorem EvenPairs.to_matching {G : FinGraph} {L : List Nat}
    (hep : EvenPairs G L) (hnd : L.Nodup) :
    ∃ M : List Nat, G.IsMatching M ∧ 2 * M.length = L.length ∧
      ∀ v, v ∈ matchingVerts G M ↔ v ∈ L := by
  induction hep with
  | nil =>
    exact ⟨[], ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h⟩,
           rfl, fun _ => by simp [matchingVerts]⟩
  | @cons a b rest hab hrest ih =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hab_ne : a ≠ b := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
    have ha_rest : a ∉ rest := fun hm => hnd.1 (List.mem_cons_of_mem _ hm)
    have hb_rest : b ∉ rest := hnd.2.1
    rcases ih hnd.2.2 with ⟨M, hM, hlen, hiff⟩
    rcases adj_iff_exists_edge.mp hab with ⟨j, hj, hej⟩
    have hj_not_M : j ∉ M := by
      intro hjm
      have ha_mv : a ∈ matchingVerts G M := by
        simp only [matchingVerts, List.mem_flatMap]
        refine ⟨j, hjm, ?_⟩
        simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false]
        rcases hej with h | h <;> simp [h]
      exact ha_rest ((hiff a).mp ha_mv)
    refine ⟨j :: M, ?_, by simp; omega, ?_⟩
    · refine ⟨List.nodup_cons.mpr ⟨hj_not_M, hM.1⟩, ?_, ?_⟩
      · intro k hk; rw [List.mem_cons] at hk
        rcases hk with rfl | hk'; exact hj; exact hM.2.1 k hk'
      · intro j1 h1 j2 h2 hne hj1 hj2
        rw [List.mem_cons] at h1 h2
        have hdisj_k : ∀ k ∈ M, ∀ (hk : k < G.edges.length),
            (G.edges[k]'hk).1 ≠ a ∧ (G.edges[k]'hk).1 ≠ b ∧
            (G.edges[k]'hk).2 ≠ a ∧ (G.edges[k]'hk).2 ≠ b := by
          intro k hkM hk
          have h1m : (G.edges[k]'hk).1 ∈ matchingVerts G M :=
            List.mem_flatMap.mpr ⟨k, hkM, by simp [hk]⟩
          have h2m : (G.edges[k]'hk).2 ∈ matchingVerts G M :=
            List.mem_flatMap.mpr ⟨k, hkM, by simp [hk]⟩
          exact ⟨fun e => ha_rest ((hiff a).mp (e ▸ h1m)),
                 fun e => hb_rest ((hiff b).mp (e ▸ h1m)),
                 fun e => ha_rest ((hiff a).mp (e ▸ h2m)),
                 fun e => hb_rest ((hiff b).mp (e ▸ h2m))⟩
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact (hne rfl).elim
        · have ⟨d1, d2, d3, d4⟩ := hdisj_k j2 h2 hj2
          rcases hej with h | h <;> rw [h]
          · exact ⟨d1.symm, d3.symm, d2.symm, d4.symm⟩
          · exact ⟨d2.symm, d4.symm, d1.symm, d3.symm⟩
        · have ⟨d1, d2, d3, d4⟩ := hdisj_k j1 h1 hj1
          rcases hej with h | h <;> rw [h]
          · exact ⟨d1, d2, d3, d4⟩
          · exact ⟨d2, d1, d4, d3⟩
        · exact hM.2.2 j1 h1 j2 h2 hne hj1 hj2
    · intro v
      simp only [matchingVerts, List.flatMap_cons, hj, dite_true, List.mem_append, List.mem_cons,
                 List.not_mem_nil, or_false]
      rw [show (v ∈ M.flatMap (fun k => if h : k < G.edges.length then [G.edges[k].1, G.edges[k].2] else [])) ↔ v ∈ rest from hiff v]
      rcases hej with h | h <;> rw [h]
      · constructor
        · rintro ((rfl | rfl) | hr)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hr)
        · rintro (rfl | rfl | hr)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hr
      · constructor
        · rintro ((rfl | rfl) | hr)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hr)
        · rintro (rfl | rfl | hr)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hr

/-- Universal constructor: an `EvenPairs G L` covering exactly `V(G) \ {u, v}` proves `HasPMDeletingPair G u v`! -/
theorem hasPMDeletingPair_of_evenPairs {G : FinGraph} {u v : Nat}
    (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v)
    {L : List Nat} (hep : EvenPairs G L) (hnd : L.Nodup)
    (hnu : u ∉ L) (hnv : v ∉ L)
    (hlt : ∀ x ∈ L, x < G.n)
    (hcov : ∀ x < G.n, x = u ∨ x = v ∨ x ∈ L) :
    HasPMDeletingPair G u v := by
  rcases hep.to_matching hnd with ⟨M, hM, hlen, hiff⟩
  have hnd_all : (u :: v :: L).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨huv, hnu⟩, hnv, hnd⟩
  have hiff_all : ∀ x, x ∈ u :: v :: L ↔ x ∈ List.range G.n := by
    intro x; simp only [List.mem_cons, List.mem_range]
    constructor
    · rintro (rfl | rfl | hx); exact hu; exact hv; exact hlt x hx
    · exact hcov x
  have hL_len := nodup_length_eq hnd_all List.nodup_range hiff_all
  simp only [List.length_cons, List.length_range] at hL_len
  refine ⟨M, hM, by omega, fun hm => hnu ((hiff u).mp hm), fun hm => hnv ((hiff v).mp hm)⟩

/-- Helper: in any balanced bipartite graph, deleting two same-color vertices NEVER leaves a PM! -/
theorem not_hasPMDeletingPair_of_same_color {G : FinGraph} {color : Nat → Bool}
    (hbip : IsBalancedBipartite G color) {u v : Nat}
    (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v) (hcol : color u = color v) :
    ¬ HasPMDeletingPair G u v := by
  rintro ⟨M, hM, hlen, hnu, hnv⟩
  let mv := matchingVerts G M
  have hmv_nd : mv.Nodup := matchingVerts_nodup hM
  have hmv_lt : ∀ x ∈ mv, x < G.n := by
    intro x hx; simp only [mv, matchingVerts, List.mem_flatMap] at hx
    rcases hx with ⟨j, hjM, hxj⟩
    have hj := hM.2.1 j hjM
    simp only [hj, dite_true, List.mem_cons, List.not_mem_nil, or_false] at hxj
    have hwf := G.wf_lt (G.edges[j]'hj) (List.getElem_mem hj)
    rcases hxj with rfl | rfl; exact hwf.1; exact hwf.2.1
  -- Every edge in `M` has one `true`-colored and one `false`-colored endpoint!
  have hmv_bal : (mv.filter (fun x => color x)).length = M.length ∧
                 (mv.filter (fun x => !color x)).length = M.length := by
    have haux : ∀ L : List Nat, (∀ j ∈ L, j < G.edges.length) →
        ((matchingVerts G L).filter (fun x => color x)).length = L.length ∧
        ((matchingVerts G L).filter (fun x => !color x)).length = L.length := by
      intro L; induction L with
      | nil => intro _; simp [matchingVerts]
      | cons j rest ih =>
        intro hlt
        have hj := hlt j (List.mem_cons_self ..)
        have ⟨ih1, ih2⟩ := ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
        have hadj : G.adj (G.edges[j]'hj).1 (G.edges[j]'hj).2 := Or.inl (List.getElem_mem hj)
        have hne_c : color (G.edges[j]'hj).1 ≠ color (G.edges[j]'hj).2 := hbip.1 _ _ hadj
        have hcons : matchingVerts G (j :: rest) =
            (G.edges[j]'hj).1 :: (G.edges[j]'hj).2 :: matchingVerts G rest := by
          simp [matchingVerts, hj]
        rw [hcons]
        simp only [List.filter_cons, List.length_cons]
        cases hc1 : color (G.edges[j]'hj).1 <;> cases hc2 : color (G.edges[j]'hj).2
        · exact (hne_c (by rw [hc1, hc2])).elim
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
        · exact (hne_c (by rw [hc1, hc2])).elim
    exact haux M hM.2.1
  -- `u :: v :: mv` is a nodup permutation of `List.range G.n`!
  have hnd_all : (u :: v :: mv).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨huv, hnu⟩, hnv, hmv_nd⟩
  have hlen_all : (u :: v :: mv).length = (List.range G.n).length := by
    simp only [List.length_cons, List.length_range, mv, matchingVerts_length hM]; omega
  have hsub_all : ∀ x ∈ u :: v :: mv, x ∈ List.range G.n := by
    intro x hx; simp only [List.mem_cons] at hx; rw [List.mem_range]
    rcases hx with rfl | rfl | hx'; exact hu; exact hv; exact hmv_lt x hx'
  have hiff_all : ∀ x, x ∈ u :: v :: mv ↔ x ∈ List.range G.n := by
    intro x
    refine ⟨hsub_all x, fun hx => ?_⟩
    apply Classical.byContradiction
    intro hnx
    have hnd' : (x :: u :: v :: mv).Nodup := List.nodup_cons.mpr ⟨hnx, hnd_all⟩
    have hsub' : ∀ z ∈ x :: u :: v :: mv, z ∈ List.range G.n := by
      intro z hz; rw [List.mem_cons] at hz
      rcases hz with rfl | hz'; exact hx; exact hsub_all z hz'
    have hle := nodup_length_le_of_subset hnd' hsub'
    rw [List.length_cons, hlen_all] at hle
    omega
  have hfilt_eq : ∀ p : Nat → Bool, ((u :: v :: mv).filter p).length = ((List.range G.n).filter p).length :=
    fun p => nodup_length_eq (nodup_filter p hnd_all) (nodup_filter p List.nodup_range)
      (fun x => by simp only [List.mem_filter, hiff_all])
  have h1 := hfilt_eq (fun x => color x)
  have h2 := hfilt_eq (fun x => !color x)
  have hbal := hbip.2
  rw [← h1, ← h2] at hbal
  simp only [List.filter_cons] at hbal
  cases hc : color u
  · have hcv : color v = false := hcol.symm.trans hc
    simp only [hc, hcv, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.length_cons] at hbal
    omega
  · have hcv : color v = true := hcol.symm.trans hc
    simp only [hc, hcv, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.length_cons] at hbal
    omega

/-- **Universal Hamiltonian-Cycle Opposite-Parity Matching Lemma:**
    If `ham : Nat → Nat` is a bijection on `0 .. 2*k - 1` tracing a Hamiltonian cycle of `G`
    (`G.n = 2 * k`, `G.adj (ham i) (ham ((i + 1) % (2 * k)))`), then deleting ANY two vertices
    `ham iu, ham iv` with `iu % 2 ≠ iv % 2` leaves a perfect matching! -/
theorem hasPMDeletingPair_of_hamCycle {G : FinGraph} {k : Nat} (hk : 2 ≤ k) (hGn : G.n = 2 * k)
    (ham inv : Nat → Nat)
    (hham_lt : ∀ i < 2 * k, ham i < 2 * k)
    (hinv_lt : ∀ v < 2 * k, inv v < 2 * k)
    (hleft : ∀ i < 2 * k, inv (ham i) = i)
    (hright : ∀ v < 2 * k, ham (inv v) = v)
    (hadj : ∀ i < 2 * k, G.adj (ham i) (ham ((i + 1) % (2 * k))))
    {u v : Nat} (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v)
    (hpar : inv u % 2 ≠ inv v % 2) :
    HasPMDeletingPair G u v := by
  let iu := inv u; let iv := inv v
  have hiu_lt : iu < 2 * k := hinv_lt u (hGn ▸ hu)
  have hiv_lt : iv < 2 * k := hinv_lt v (hGn ▸ hv)
  have hiu_ne : iu ≠ iv := fun e => huv (by
    rw [← hright u (hGn ▸ hu), ← hright v (hGn ▸ hv)]
    exact congrArg ham e)
  -- Helper assuming `a < b < 2 * k` and `(b - a) % 2 = 1`:
  have hordered : ∀ a b, a < 2 * k → b < 2 * k → a < b → (b - a) % 2 = 1 →
      HasPMDeletingPair G (ham a) (ham b) := by
    intro a b ha hb hab hodd
    let L1 := (List.range (b - a - 1)).map (fun i => ham ((a + 1 + i) % (2 * k)))
    let L2 := (List.range (2 * k - 1 - (b - a))).map (fun i => ham ((b + 1 + i) % (2 * k)))
    let L := L1 ++ L2
    have hep1 : EvenPairs G L1 := by
      have h := EvenPairs.of_interval (G := G) (fun t => ham (t % (2 * k))) (a + 1) (b - a - 1) (by omega)
        (fun i hi _ => by
          have hlt1 : (a + 1 + i) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
          have hmod : (a + 1 + i + 1) % (2 * k) = ((a + 1 + i) % (2 * k) + 1) % (2 * k) :=
            (mod_add_mod_left (a + 1 + i) 1 (2 * k)).symm
          rw [hmod]; exact hadj _ hlt1)
      exact h
    have hep2 : EvenPairs G L2 := by
      have h := EvenPairs.of_interval (G := G) (fun t => ham (t % (2 * k))) (b + 1) (2 * k - 1 - (b - a)) (by omega)
        (fun i hi _ => by
          have hlt1 : (b + 1 + i) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
          have hmod : (b + 1 + i + 1) % (2 * k) = ((b + 1 + i) % (2 * k) + 1) % (2 * k) :=
            (mod_add_mod_left (b + 1 + i) 1 (2 * k)).symm
          rw [hmod]; exact hadj _ hlt1)
      exact h
    have hham_inj : ∀ i j, i < 2 * k → j < 2 * k → ham i = ham j → i = j := by
      intro i j hi hj h; have := congrArg inv h; rwa [hleft i hi, hleft j hj] at this
    have hmod_inj : ∀ s len, len ≤ 2 * k → ∀ i < len, ∀ j < len,
        (s + i) % (2 * k) = (s + j) % (2 * k) → i = j := by
      intro s len hlen i hi j hj hmod
      let sm := s % (2 * k)
      have hs : sm < 2 * k := Nat.mod_lt _ (by omega)
      have h1 : (s + i) % (2 * k) = (sm + i) % (2 * k) := (mod_add_mod_left s i (2 * k)).symm
      have h2 : (s + j) % (2 * k) = (sm + j) % (2 * k) := (mod_add_mod_left s j (2 * k)).symm
      rw [h1, h2] at hmod
      by_cases hi1 : sm + i < 2 * k <;> by_cases hj1 : sm + j < 2 * k
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
      · rw [Nat.mod_eq_of_lt hi1, mod_sub_of_ge (by omega) (by omega)] at hmod; omega
      · rw [mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt hj1] at hmod; omega
      · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at hmod; omega
    have hnd_arc : ∀ s len, len ≤ 2 * k → ((List.range len).map (fun i => ham ((s + i) % (2 * k)))).Nodup := by
      intro s len hlen
      have haux : ∀ R : List Nat, R.Nodup → (∀ i ∈ R, i < len) →
          (R.map (fun i => ham ((s + i) % (2 * k)))).Nodup := by
        intro R; induction R with
        | nil => intro _ _; exact List.nodup_nil
        | cons x r ihr =>
          intro hndR hltR; rw [List.nodup_cons] at hndR; simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ihr hndR.2 (fun z hz => hltR z (List.mem_cons_of_mem _ hz))⟩
          rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
          have hm_eq := hham_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
          have hyx := hmod_inj s len hlen y (hltR y (List.mem_cons_of_mem _ hy)) x (hltR x (List.mem_cons_self ..)) hm_eq
          exact hndR.1 (hyx ▸ hy)
      exact haux (List.range len) List.nodup_range (fun _ h => List.mem_range.mp h)
    -- Characterize `(b + 1 + i) % (2 * k)` for `i < 2 * k - 1 - (b - a)`!
    have hL1_mem : ∀ idx < 2 * k, ham idx ∈ L1 ↔ a < idx ∧ idx < b := by
      intro idx hidx
      simp only [L1, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, heq⟩
        have hm := hham_inj _ _ (Nat.mod_lt _ (by omega)) hidx heq
        rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rintro ⟨h1, h2⟩
        refine ⟨idx - (a + 1), by omega, ?_⟩
        rw [show a + 1 + (idx - (a + 1)) = idx by omega, Nat.mod_eq_of_lt hidx]
    have hL2_mem : ∀ idx < 2 * k, ham idx ∈ L2 ↔ b < idx ∨ idx < a := by
      intro idx hidx
      simp only [L2, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, heq⟩
        have hm := hham_inj _ _ (Nat.mod_lt _ (by omega)) hidx heq
        by_cases hlt' : b + 1 + i < 2 * k
        · rw [Nat.mod_eq_of_lt hlt'] at hm; left; omega
        · rw [show b + 1 + i = 2 * k + (b + 1 + i - 2 * k) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hm; right; omega
      · rintro (h1 | h2)
        · refine ⟨idx - (b + 1), by omega, ?_⟩
          rw [show b + 1 + (idx - (b + 1)) = idx by omega, Nat.mod_eq_of_lt hidx]
        · refine ⟨2 * k - (b + 1) + idx, by omega, ?_⟩
          rw [show b + 1 + (2 * k - (b + 1) + idx) = 2 * k + idx by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hidx]
    have hndL : L.Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_arc (a + 1) (b - a - 1) (by omega), hnd_arc (b + 1) (2 * k - 1 - (b - a)) (by omega),
              fun x hx1 y hx2 hxy => ?_⟩
      subst hxy
      have hx_lt : x < 2 * k := by
        rcases List.mem_map.mp hx1 with ⟨i, _, rfl⟩; exact hham_lt _ (Nat.mod_lt _ (by omega))
      rw [← hright x hx_lt] at hx1 hx2
      have h1 := (hL1_mem (inv x) (hinv_lt x hx_lt)).mp hx1
      have h2 := (hL2_mem (inv x) (hinv_lt x hx_lt)).mp hx2
      omega
    apply hasPMDeletingPair_of_evenPairs (hGn ▸ hham_lt a ha) (hGn ▸ hham_lt b hb)
      (fun e => by have := hham_inj a b ha hb e; omega) (hep1.append hep2) hndL
    · intro hmem; rw [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · have := (hL1_mem a ha).mp h1; omega
      · have := (hL2_mem a ha).mp h2; omega
    · intro hmem; rw [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · have := (hL1_mem b hb).mp h1; omega
      · have := (hL2_mem b hb).mp h2; omega
    · intro x hx; rw [hGn]; rw [List.mem_append] at hx
      rcases hx with h1 | h2 <;> rcases List.mem_map.mp (by assumption) with ⟨_, _, rfl⟩ <;>
        exact hham_lt _ (Nat.mod_lt _ (by omega))
    · intro x hx
      have hx2 : x < 2 * k := hGn ▸ hx
      have hix := hinv_lt x hx2
      by_cases hxa : inv x = a
      · left; rw [← hright x hx2, hxa]
      · by_cases hxb : inv x = b
        · right; left; rw [← hright x hx2, hxb]
        · right; right; rw [← hright x hx2, List.mem_append]
          by_cases hmid : a < inv x ∧ inv x < b
          · exact Or.inl ((hL1_mem (inv x) hix).mpr hmid)
          · exact Or.inr ((hL2_mem (inv x) hix).mpr (by omega))
  by_cases hlt : iu < iv
  · have h := hordered iu iv hiu_lt hiv_lt hlt (by omega)
    rwa [hright u (hGn ▸ hu), hright v (hGn ▸ hv)] at h
  · have h := hordered iv iu hiv_lt hiu_lt (by omega) (by omega)
    rw [hright v (hGn ▸ hv), hright u (hGn ▸ hu)] at h
    rcases h with ⟨M, hM, hlen, hnv, hnu⟩
    exact ⟨M, hM, hlen, hnu, hnv⟩

/-! ## Section 2: Möbius Ladders `M_k` (`mobiusGraph k`, `k ≥ 3`) -/

/-- Möbius ladder `M_k` on `2 * k` vertices: outer cycle `0 - 1 - ... - (2k - 1) - 0` plus
    antipodal chords `(i, k + i)` for `i < k`. -/
def mobiusGraph (k : Nat) : FinGraph where
  n := 2 * k
  edges := if 3 ≤ k then
      (List.range (2 * k)).map (fun i => (i, (i + 1) % (2 * k))) ++
      (List.range k).map (fun i => (i, k + i))
    else []
  wf_lt := by
    intro e he
    by_cases hk : 3 ≤ k
    · simp only [hk, ite_true, List.mem_append] at he
      rcases he with he | he
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have hmod : (i + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
        have hne : i ≠ (i + 1) % (2 * k) := by
          by_cases hlt : i + 1 < 2 * k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show i + 1 = 2 * k by omega, Nat.mod_self]; omega
        exact ⟨hi, hmod, hne⟩
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi; exact ⟨by omega, by omega, by omega⟩
    · simp [hk] at he
  wf_nodup := by
    by_cases hk : 3 ≤ k
    · simp only [hk, ite_true, List.nodup_append]
      have hnd1 : ((List.range (2 * k)).map (fun i => (i, (i + 1) % (2 * k)))).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, (i + 1) % (2 * k)))).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ih =>
            intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
            have hba : b = a := congrArg Prod.fst hp
            exact h.1 (hba ▸ hb)
        exact haux _ List.nodup_range
      have hnd2 : ((List.range k).map (fun i => (i, k + i))).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, k + i))).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ih =>
            intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
            have hba : b = a := congrArg Prod.fst hp
            exact h.1 (hba ▸ hb)
        exact haux _ List.nodup_range
      refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_map.mp ha with ⟨i, hi, hi_eq⟩
      rcases List.mem_map.mp hb with ⟨j, hj, hj_eq⟩
      rw [List.mem_range] at hi hj
      have hp := hi_eq.trans hj_eq.symm
      have h1 : i = j := congrArg Prod.fst hp
      have h2 : (i + 1) % (2 * k) = k + j := congrArg Prod.snd hp
      rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · simp [hk]
  wf_no_rev := by
    intro e he hrev
    by_cases hk : 3 ≤ k
    · simp only [hk, ite_true, List.mem_append] at he hrev
      rcases he with he | he <;> rcases hrev with hr | hr
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 : j = (i + 1) % (2 * k) := congrArg Prod.fst hp
        have h2 : (j + 1) % (2 * k) = i := congrArg Prod.snd hp
        by_cases hlt1 : i + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt1] at h1
          by_cases hlt2 : j + 1 < 2 * k
          · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
          · rw [show j + 1 = 2 * k by omega, Nat.mod_self] at h2; omega
        · rw [show i + 1 = 2 * k by omega, Nat.mod_self] at h1
          rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 : j = (i + 1) % (2 * k) := congrArg Prod.fst hp
        have h2 : k + j = i := congrArg Prod.snd hp
        by_cases hlt : i + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · rw [show i + 1 = 2 * k by omega, Nat.mod_self] at h1; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 : j = k + i := congrArg Prod.fst hp
        have h2 : (j + 1) % (2 * k) = i := congrArg Prod.snd hp
        by_cases hlt : j + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [show j + 1 = 2 * k by omega, Nat.mod_self] at h2; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 : j = k + i := congrArg Prod.fst hp; omega
    · simp [hk] at he

theorem mobiusGraph_adj_step {k i : Nat} (hk : 3 ≤ k) (hi : i < 2 * k) :
    (mobiusGraph k).adj i ((i + 1) % (2 * k)) := by
  left
  simp only [mobiusGraph, hk, ite_true, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem mobiusGraph_adj_chord {k i : Nat} (hk : 3 ≤ k) (hi : i < 2 * k) :
    (mobiusGraph k).adj i ((i + k) % (2 * k)) := by
  by_cases hik : i < k
  · left
    simp only [mobiusGraph, hk, ite_true, List.mem_append]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hik, Prod.ext rfl (by omega)⟩)
  · right
    simp only [mobiusGraph, hk, ite_true, List.mem_append]
    have hmod : (i + k) % (2 * k) = i - k := by
      rw [show i + k = 2 * k + (i - k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    refine Or.inr (List.mem_map.mpr ⟨i - k, List.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩)

/-- Canonical 2-coloring of odd Möbius ladders `M_{2m+1}`: `v % 2 == 1`. -/
def mobiusColor (v : Nat) : Bool := v % 2 == 1

/-- **Odd Möbius Ladders `M_{2m+1}` (`k ≥ 3`, odd):** Balanced bipartite with exact same-color obstruction! -/
theorem mobius_odd_bipartite_obstructed {k : Nat} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    IsBalancedBipartite (mobiusGraph k) mobiusColor ∧
    ∀ u v, u < (mobiusGraph k).n → v < (mobiusGraph k).n → u ≠ v →
      (HasPMDeletingPair (mobiusGraph k) u v ↔ mobiusColor u ≠ mobiusColor v) := by
  have hbip : IsBalancedBipartite (mobiusGraph k) mobiusColor := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have hEdge : ∀ a b, (a, b) ∈ (mobiusGraph k).edges → mobiusColor a ≠ mobiusColor b := by
        intro a b hab
        simp only [mobiusGraph, hk, ite_true, List.mem_append, List.mem_map, List.mem_range] at hab
        rcases hab with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
        · have ha : i = a := congrArg Prod.fst hp
          have hb : (i + 1) % (2 * k) = b := congrArg Prod.snd hp
          rw [← ha, ← hb]
          unfold mobiusColor
          by_cases hlt : i + 1 < 2 * k
          · rw [Nat.mod_eq_of_lt hlt]
            by_cases he : i % 2 = 1
            · simp [he, show (i + 1) % 2 = 0 by omega]
            · simp [show i % 2 = 0 by omega, show (i + 1) % 2 = 1 by omega]
          · rw [show i + 1 = 2 * k by omega, Nat.mod_self]
            have hio : i % 2 = 1 := by omega
            simp [hio]
        · have ha : i = a := congrArg Prod.fst hp
          have hb : k + i = b := congrArg Prod.snd hp
          rw [← ha, ← hb]
          unfold mobiusColor
          intro h
          by_cases he : i % 2 = 1
          · have h2 : (k + i) % 2 = 0 := by omega
            simp [he, h2] at h
          · have h1 : i % 2 = 0 := by omega
            have h2 : (k + i) % 2 = 1 := by omega
            simp [h1, h2] at h
      rcases huv with h | h
      · exact hEdge u v h
      · exact (hEdge v u h).symm
    · -- Equal numbers of odd and even elements in `List.range (2 * k)`:
      have haux : ∀ m, ((List.range (2 * m)).filter (fun v => mobiusColor v)).length = m ∧
                       ((List.range (2 * m)).filter (fun v => !mobiusColor v)).length = m := by
        intro m; induction m with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
              List.range_succ, List.range_succ, List.filter_append, List.filter_append,
              List.length_append, List.length_append, List.filter_append, List.filter_append,
              List.length_append, List.length_append]
          have he0 : mobiusColor (2 * n) = false := by unfold mobiusColor; simp [show (2 * n) % 2 = 0 by omega]
          have ho1 : mobiusColor (2 * n + 1) = true := by unfold mobiusColor; simp [show (2 * n + 1) % 2 = 1 by omega]
          simp [he0, ho1, ih.1, ih.2]
      have ⟨h1, h2⟩ := haux k
      change ((List.range (2 * k)).filter (fun v => mobiusColor v)).length =
             ((List.range (2 * k)).filter (fun v => !mobiusColor v)).length
      rw [h1, h2]
  refine ⟨hbip, fun u v hu hv huv => ⟨?_, ?_⟩⟩
  · intro hpm hcol
    exact not_hasPMDeletingPair_of_same_color hbip hu hv huv hcol hpm
  · intro hne
    have hpar : u % 2 ≠ v % 2 := by
      intro heq; apply hne; unfold mobiusColor; rw [heq]
    exact hasPMDeletingPair_of_hamCycle (by omega) rfl id id (fun _ h => h) (fun _ h => h)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => mobiusGraph_adj_step hk hi) hu hv huv hpar

/-- **Even Möbius Ladders `M_{2m}` (`k ≥ 3`, even):** **Bicritical** (`0` obstructed pairs)! -/
theorem mobius_even_bicritical {k : Nat} (hk : 3 ≤ k) (heven : k % 2 = 0) :
    IsBicritical (mobiusGraph k) := by
  intro u v hu hv huv
  have hu2 : u < 2 * k := hu
  have hv2 : v < 2 * k := hv
  let rot : Nat → Nat := fun x => (x + u) % (2 * k)
  let unrot : Nat → Nat := fun y => (y + 2 * k - u) % (2 * k)
  have hrot_lt : ∀ x, rot x < 2 * k := fun _ => Nat.mod_lt _ (by omega)
  have hrot_left : ∀ x < 2 * k, unrot (rot x) = x := by
    intro x hx; dsimp only [rot, unrot]
    by_cases hlt : x + u < 2 * k
    · rw [Nat.mod_eq_of_lt hlt, show x + u + 2 * k - u = 2 * k + x by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hx]
    · have h1 := mod_sub_of_ge (a := x + u) (n := 2 * k) (by omega) (by omega)
      rw [h1, show x + u - 2 * k + 2 * k - u = x by omega, Nat.mod_eq_of_lt hx]
  have hrot_right : ∀ y < 2 * k, rot (unrot y) = y := by
    intro y hy; dsimp only [rot, unrot]
    by_cases hlt : u ≤ y
    · have h1 : (y + 2 * k - u) % (2 * k) = y - u := by
        rw [show y + 2 * k - u = 2 * k + (y - u) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show y - u + u = y by omega, Nat.mod_eq_of_lt hy]
    · have h1 : (y + 2 * k - u) % (2 * k) = y + 2 * k - u := Nat.mod_eq_of_lt (by omega)
      rw [h1, show y + 2 * k - u + u = 2 * k + y by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hy]
  have hrot_inj : ∀ a b, a < 2 * k → b < 2 * k → rot a = rot b → a = b := by
    intro a b ha hb h; have := congrArg unrot h; rwa [hrot_left a ha, hrot_left b hb] at this
  have hrot_adj_step : ∀ i < 2 * k, (mobiusGraph k).adj (rot i) (rot ((i + 1) % (2 * k))) := by
    intro i _
    have hmod : rot ((i + 1) % (2 * k)) = (rot i + 1) % (2 * k) := by
      dsimp only [rot]
      rw [mod_add_mod_left, mod_add_mod_left, show i + 1 + u = i + u + 1 by omega]
    rw [hmod]
    exact mobiusGraph_adj_step hk (hrot_lt i)
  have hrot_adj_chord : ∀ i < 2 * k, (mobiusGraph k).adj (rot i) (rot ((i + k) % (2 * k))) := by
    intro i _
    have hmod : rot ((i + k) % (2 * k)) = (rot i + k) % (2 * k) := by
      dsimp only [rot]
      rw [mod_add_mod_left, mod_add_mod_left, show i + k + u = i + u + k by omega]
    rw [hmod]
    exact mobiusGraph_adj_chord hk (hrot_lt i)
  -- Helper for building an even-length arc `rot s, rot (s+1), ..., rot (s + len - 1)` when `s + len ≤ 2 * k`!
  let arc (s len : Nat) : List Nat := (List.range len).map (fun i => rot (s + i))
  have harc_ep : ∀ s len, s + len ≤ 2 * k → len % 2 = 0 → EvenPairs (mobiusGraph k) (arc s len) := by
    intro s len hle hlen_ev
    apply EvenPairs.of_interval rot s len hlen_ev
    intro i hi _
    have := hrot_adj_step (s + i) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have harc_nd : ∀ s len, s + len ≤ 2 * k → (arc s len).Nodup := by
    intro s len hle
    have haux : ∀ R : List Nat, R.Nodup → (∀ i ∈ R, i < len) → (R.map (fun i => rot (s + i))).Nodup := by
      intro R; induction R with
      | nil => intro _ _; exact List.nodup_nil
      | cons x r ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have hy' := hlt y (List.mem_cons_of_mem _ hy)
        have hx' := hlt x (List.mem_cons_self ..)
        have hyx := hrot_inj (s + y) (s + x) (by omega) (by omega) heq
        exact hnd.1 ((by omega : y = x) ▸ hy)
    exact haux (List.range len) List.nodup_range (fun _ h => List.mem_range.mp h)
  have harc_mem : ∀ s len, s + len ≤ 2 * k → ∀ x < 2 * k, rot x ∈ arc s len ↔ s ≤ x ∧ x < s + len := by
    intro s len hle x hx
    simp only [arc, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, heq⟩
      have h := hrot_inj (s + i) x (by omega) hx heq; omega
    · rintro ⟨h1, h2⟩
      exact ⟨x - s, by omega, by rw [show s + (x - s) = x by omega]⟩
  let d := unrot v
  have hd_lt : d < 2 * k := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · exfalso; have := hrot_right v hv2; rw [show unrot v = 0 from h0] at this
      simp only [rot, Nat.zero_add, Nat.mod_eq_of_lt hu2] at this; exact huv this
    · omega
  have hu_eq : rot 0 = u := by simp [rot, Nat.mod_eq_of_lt hu2]
  have hv_eq : rot d = v := hrot_right v hv2
  -- Helper: check `L` via `unrot` membership!
  have finish : ∀ L : List Nat, EvenPairs (mobiusGraph k) L → L.Nodup →
      (∀ x < 2 * k, rot x ∈ L ↔ x ≠ 0 ∧ x ≠ d) →
      (∀ y ∈ L, y < 2 * k) → HasPMDeletingPair (mobiusGraph k) u v := by
    intro L hep hnd hspec hltL
    apply hasPMDeletingPair_of_evenPairs hu hv huv hep hnd
    · rw [← hu_eq]; intro hm; exact ((hspec 0 (by omega)).mp hm).1 rfl
    · rw [← hv_eq]; intro hm; exact ((hspec d hd_lt).mp hm).2 rfl
    · exact hltL
    · intro y hy
      have hy2 : y < 2 * k := hy
      have hiy : unrot y < 2 * k := Nat.mod_lt _ (by omega)
      by_cases h0 : unrot y = 0
      · left; rw [← hrot_right y hy2, h0, hu_eq]
      · by_cases hd' : unrot y = d
        · right; left; rw [← hrot_right y hy2, hd', hv_eq]
        · right; right; rw [← hrot_right y hy2]; exact (hspec (unrot y) hiy).mpr ⟨h0, hd'⟩
  -- Now 3 clean cases for `d`:
  by_cases hd_odd : d % 2 = 1
  · -- Case 1: `d` is odd → outer cycle splits into two even arcs `1..d-1` and `d+1..2k-1`!
    let L := arc 1 (d - 1) ++ arc (d + 1) (2 * k - 1 - d)
    apply finish L ((harc_ep 1 (d - 1) (by omega) (by omega)).append (harc_ep (d + 1) (2 * k - 1 - d) (by omega) (by omega)))
    · rw [List.nodup_append]
      refine ⟨harc_nd 1 (d - 1) (by omega), harc_nd (d + 1) (2 * k - 1 - d) (by omega), fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have h2 := (harc_mem (d + 1) (2 * k - 1 - d) (by omega) (1 + i) (by omega)).mp hb
      omega
    · intro x hx
      rw [List.mem_append, harc_mem 1 (d - 1) (by omega) x hx, harc_mem (d + 1) (2 * k - 1 - d) (by omega) x hx]
      omega
    · intro y hy; rw [List.mem_append] at hy
      rcases hy with h | h <;> rcases List.mem_map.mp h with ⟨_, _, rfl⟩ <;> exact hrot_lt _
  · by_cases hdk : d ≤ k
    · -- Case 2: `d` even, `2 ≤ d ≤ k` → chord `(rot 1, rot (1 + k))` + 3 even arcs!
      have hch : (mobiusGraph k).adj (rot 1) (rot (1 + k)) := by
        have := hrot_adj_chord 1 (by omega)
        rwa [Nat.mod_eq_of_lt (by omega)] at this
      let A1 := arc 2 (d - 2)
      let A2 := arc (d + 1) (k - d)
      let A3 := arc (k + 2) (k - 2)
      let L := [rot 1, rot (1 + k)] ++ A1 ++ A2 ++ A3
      have hepL : EvenPairs (mobiusGraph k) L :=
        (((EvenPairs.cons hch EvenPairs.nil).append (harc_ep 2 (d - 2) (by omega) (by omega))).append
          (harc_ep (d + 1) (k - d) (by omega) (by omega))).append (harc_ep (k + 2) (k - 2) (by omega) (by omega))
      have hmemL : ∀ x < 2 * k, rot x ∈ L ↔ x ≠ 0 ∧ x ≠ d := by
        intro x hx
        simp only [L, A1, A2, A3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                   harc_mem 2 (d - 2) (by omega) x hx,
                   harc_mem (d + 1) (k - d) (by omega) x hx,
                   harc_mem (k + 2) (k - 2) (by omega) x hx]
        constructor
        · rintro ((((h | h) | h1) | h2) | h3)
          · have := hrot_inj x 1 hx (by omega) h; omega
          · have := hrot_inj x (1 + k) hx (by omega) h; omega
          · omega
          · omega
          · omega
        · rintro ⟨h0, hnd⟩
          by_cases hx1 : x = 1; exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [hx1]))))
          by_cases hxk1 : x = 1 + k; exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [hxk1]))))
          by_cases hlt_d : x < d; exact Or.inl (Or.inl (Or.inr (by omega)))
          by_cases hle_k : x ≤ k; exact Or.inl (Or.inr (by omega))
          exact Or.inr (by omega)
      have hndL : L.Nodup := by
        have hdisj : ∀ (B C : List Nat), B.Nodup → C.Nodup →
            (∀ x < 2 * k, rot x ∈ B → rot x ∉ C) → (∀ y ∈ B, y < 2 * k) → (B ++ C).Nodup := by
          intro B C hB hC hd hltB
          rw [List.nodup_append]; refine ⟨hB, hC, fun a ha b hb hab => ?_⟩
          subst hab
          have ha2 := hltB a ha
          rw [← hrot_right a ha2] at ha hb
          exact hd (unrot a) (Nat.mod_lt _ (by omega)) ha hb
        have hlt_arc : ∀ s len, ∀ y ∈ arc s len, y < 2 * k := fun _ _ _ hy => by
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact hrot_lt _
        have hnd0 : [rot 1, rot (1 + k)].Nodup := by
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                     List.nodup_nil, and_true]
          intro h; have := hrot_inj 1 (1 + k) (by omega) (by omega) h; omega
        have hnd01 : ([rot 1, rot (1 + k)] ++ A1).Nodup :=
          hdisj _ _ hnd0 (harc_nd 2 (d - 2) (by omega)) (fun x hx h1 h2 => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            have h2' := (harc_mem 2 (d - 2) (by omega) x hx).mp h2
            rcases h1 with h | h <;> have := hrot_inj x _ hx (by omega) h <;> omega)
            (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact hrot_lt _)
        have hnd012 : ([rot 1, rot (1 + k)] ++ A1 ++ A2).Nodup :=
          hdisj _ _ hnd01 (harc_nd (d + 1) (k - d) (by omega)) (fun x hx h1 h2 => by
            simp only [A1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                       harc_mem 2 (d - 2) (by omega) x hx] at h1
            have h2' := (harc_mem (d + 1) (k - d) (by omega) x hx).mp h2
            rcases h1 with (h | h) | h1'
            · have := hrot_inj x 1 hx (by omega) h; omega
            · have := hrot_inj x (1 + k) hx (by omega) h; omega
            · omega)
            (fun y hy => by
              rw [List.mem_append] at hy; rcases hy with hy | hy
              · simp at hy; rcases hy with rfl | rfl <;> exact hrot_lt _
              · exact hlt_arc _ _ y hy)
        exact hdisj _ _ hnd012 (harc_nd (k + 2) (k - 2) (by omega)) (fun x hx h1 h2 => by
          simp only [A1, A2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                     harc_mem 2 (d - 2) (by omega) x hx, harc_mem (d + 1) (k - d) (by omega) x hx] at h1
          have h2' := (harc_mem (k + 2) (k - 2) (by omega) x hx).mp h2
          rcases h1 with ((h | h) | h1') | h1'
          · have := hrot_inj x 1 hx (by omega) h; omega
          · have := hrot_inj x (1 + k) hx (by omega) h; omega
          · omega
          · omega)
          (fun y hy => by
            simp only [List.mem_append] at hy; rcases hy with (hy | hy) | hy
            · simp at hy; rcases hy with rfl | rfl <;> exact hrot_lt _
            · exact hlt_arc _ _ y hy
            · exact hlt_arc _ _ y hy)
      apply finish L hepL hndL hmemL
      intro y hy; simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (((rfl | rfl) | h) | h) | h
      · exact hrot_lt _
      · exact hrot_lt _
      · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hrot_lt _
      · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hrot_lt _
      · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hrot_lt _
    · -- Case 3: `d` even, `k < d < 2 * k` → chord `(rot (k - 1), rot (2 * k - 1))` + 3 even arcs!
      have hch : (mobiusGraph k).adj (rot (k - 1)) (rot (2 * k - 1)) := by
        have := hrot_adj_chord (k - 1) (by omega)
        rw [show (k - 1 + k) % (2 * k) = 2 * k - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega] at this
        exact this
      let A1 := arc 1 (k - 2)
      let A2 := arc k (d - k)
      let A3 := arc (d + 1) (2 * k - 2 - d)
      let L := [rot (k - 1), rot (2 * k - 1)] ++ A1 ++ A2 ++ A3
      have hepL : EvenPairs (mobiusGraph k) L :=
        (((EvenPairs.cons hch EvenPairs.nil).append (harc_ep 1 (k - 2) (by omega) (by omega))).append
          (harc_ep k (d - k) (by omega) (by omega))).append (harc_ep (d + 1) (2 * k - 2 - d) (by omega) (by omega))
      have hmemL : ∀ x < 2 * k, rot x ∈ L ↔ x ≠ 0 ∧ x ≠ d := by
        intro x hx
        simp only [L, A1, A2, A3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                   harc_mem 1 (k - 2) (by omega) x hx,
                   harc_mem k (d - k) (by omega) x hx,
                   harc_mem (d + 1) (2 * k - 2 - d) (by omega) x hx]
        constructor
        · rintro ((((h | h) | h1) | h2) | h3)
          · have := hrot_inj x (k - 1) hx (by omega) h; omega
          · have := hrot_inj x (2 * k - 1) hx (by omega) h; omega
          · omega
          · omega
          · omega
        · rintro ⟨h0, hnd⟩
          by_cases hxk1 : x = k - 1; exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [hxk1]))))
          by_cases hxk2 : x = 2 * k - 1; exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [hxk2]))))
          by_cases hlt_k : x < k; exact Or.inl (Or.inl (Or.inr (by omega)))
          by_cases hlt_d : x < d; exact Or.inl (Or.inr (by omega))
          exact Or.inr (by omega)
      have hndL : L.Nodup := by
        have hdisj : ∀ (B C : List Nat), B.Nodup → C.Nodup →
            (∀ x < 2 * k, rot x ∈ B → rot x ∉ C) → (∀ y ∈ B, y < 2 * k) → (B ++ C).Nodup := by
          intro B C hB hC hd hltB
          rw [List.nodup_append]; refine ⟨hB, hC, fun a ha b hb hab => ?_⟩
          subst hab
          have ha2 := hltB a ha
          rw [← hrot_right a ha2] at ha hb
          exact hd (unrot a) (Nat.mod_lt _ (by omega)) ha hb
        have hlt_arc : ∀ s len, ∀ y ∈ arc s len, y < 2 * k := fun _ _ _ hy => by
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact hrot_lt _
        have hnd0 : [rot (k - 1), rot (2 * k - 1)].Nodup := by
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                     List.nodup_nil, and_true]
          intro h; have := hrot_inj (k - 1) (2 * k - 1) (by omega) (by omega) h; omega
        have hnd01 : ([rot (k - 1), rot (2 * k - 1)] ++ A1).Nodup :=
          hdisj _ _ hnd0 (harc_nd 1 (k - 2) (by omega)) (fun x hx h1 h2 => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            have h2' := (harc_mem 1 (k - 2) (by omega) x hx).mp h2
            rcases h1 with h | h <;> have := hrot_inj x _ hx (by omega) h <;> omega)
            (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> exact hrot_lt _)
        have hnd012 : ([rot (k - 1), rot (2 * k - 1)] ++ A1 ++ A2).Nodup :=
          hdisj _ _ hnd01 (harc_nd k (d - k) (by omega)) (fun x hx h1 h2 => by
            simp only [A1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                       harc_mem 1 (k - 2) (by omega) x hx] at h1
            have h2' := (harc_mem k (d - k) (by omega) x hx).mp h2
            rcases h1 with (h | h) | h1'
            · have := hrot_inj x (k - 1) hx (by omega) h; omega
            · have := hrot_inj x (2 * k - 1) hx (by omega) h; omega
            · omega)
            (fun y hy => by
              rw [List.mem_append] at hy; rcases hy with hy | hy
              · simp at hy; rcases hy with rfl | rfl <;> exact hrot_lt _
              · exact hlt_arc _ _ y hy)
        exact hdisj _ _ hnd012 (harc_nd (d + 1) (2 * k - 2 - d) (by omega)) (fun x hx h1 h2 => by
          simp only [A1, A2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                     harc_mem 1 (k - 2) (by omega) x hx, harc_mem k (d - k) (by omega) x hx] at h1
          have h2' := (harc_mem (d + 1) (2 * k - 2 - d) (by omega) x hx).mp h2
          rcases h1 with ((h | h) | h1') | h1'
          · have := hrot_inj x (k - 1) hx (by omega) h; omega
          · have := hrot_inj x (2 * k - 1) hx (by omega) h; omega
          · omega
          · omega)
          (fun y hy => by
            simp only [List.mem_append] at hy; rcases hy with (hy | hy) | hy
            · simp at hy; rcases hy with rfl | rfl <;> exact hrot_lt _
            · exact hlt_arc _ _ y hy
            · exact hlt_arc _ _ y hy)
      apply finish L hepL hndL hmemL
      intro y hy; simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (((rfl | rfl) | h) | h) | h
      · exact hrot_lt _
      · exact hrot_lt _
      · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hrot_lt _
      · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hrot_lt _
      · rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hrot_lt _

/-! ## Section 3: Prisms `Y_k = C_k □ K_2` (`prismGraph k`, `k ≥ 3`) -/

/-- Prism graph `Y_k = C_k □ K_2` on `2 * k` vertices: top cycle `0 .. k - 1`,
    bottom cycle `k .. 2 * k - 1`, and rungs `(i, k + i)` for `i < k`. -/
def prismGraph (k : Nat) : FinGraph where
  n := 2 * k
  edges := if 3 ≤ k then
      (List.range k).map (fun i => (i, (i + 1) % k)) ++
      (List.range k).map (fun i => (k + i, k + (i + 1) % k)) ++
      (List.range k).map (fun i => (i, k + i))
    else []
  wf_lt := by
    intro e he
    by_cases hk : 3 ≤ k
    · simp only [hk, ite_true, List.mem_append] at he
      rcases he with (he | he) | he
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have hmod : (i + 1) % k < k := Nat.mod_lt _ (by omega)
        have hne : i ≠ (i + 1) % k := by
          by_cases hlt : i + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show i + 1 = k by omega, Nat.mod_self]; omega
        exact ⟨by omega, by omega, hne⟩
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have hmod : (i + 1) % k < k := Nat.mod_lt _ (by omega)
        have hne : k + i ≠ k + (i + 1) % k := by
          by_cases hlt : i + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show i + 1 = k by omega, Nat.mod_self]; omega
        exact ⟨by omega, by omega, hne⟩
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi; exact ⟨by omega, by omega, by omega⟩
    · simp [hk] at he
  wf_nodup := by
    by_cases hk : 3 ≤ k
    · simp only [hk, ite_true, List.nodup_append]
      have hnd1 : ((List.range k).map (fun i => (i, (i + 1) % k))).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, (i + 1) % k))).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ih =>
            intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
            have hba : b = a := congrArg Prod.fst hp
            exact h.1 (hba ▸ hb)
        exact haux _ List.nodup_range
      have hnd2 : ((List.range k).map (fun i => (k + i, k + (i + 1) % k))).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (k + i, k + (i + 1) % k))).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ih =>
            intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
            have hba : b = a := by have := congrArg Prod.fst hp; omega
            exact h.1 (hba ▸ hb)
        exact haux _ List.nodup_range
      have hnd3 : ((List.range k).map (fun i => (i, k + i))).Nodup := by
        have haux : ∀ L : List Nat, L.Nodup → (L.map (fun i => (i, k + i))).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons a r ih =>
            intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih h.2⟩
            rcases List.mem_map.mp hm with ⟨b, hb, hp⟩
            have hba : b = a := congrArg Prod.fst hp
            exact h.1 (hba ▸ hb)
        exact haux _ List.nodup_range
      refine ⟨⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩, hnd3, fun a ha b hb hab => ?_⟩
      · subst hab
        rcases List.mem_map.mp ha with ⟨i, hi, hi_eq⟩
        rcases List.mem_map.mp hb with ⟨j, hj, hj_eq⟩
        rw [List.mem_range] at hi hj
        have := congrArg Prod.fst (hi_eq.trans hj_eq.symm); omega
      · subst hab
        rw [List.mem_append] at ha
        rcases List.mem_map.mp hb with ⟨j, hj, hj_eq⟩
        rw [List.mem_range] at hj
        rcases ha with ha | ha
        · rcases List.mem_map.mp ha with ⟨i, hi, hi_eq⟩
          rw [List.mem_range] at hi
          have h2 := congrArg Prod.snd (hi_eq.trans hj_eq.symm)
          have hmod : (i + 1) % k < k := Nat.mod_lt _ (by omega)
          omega
        · rcases List.mem_map.mp ha with ⟨i, hi, hi_eq⟩
          rw [List.mem_range] at hi
          have h1 := congrArg Prod.fst (hi_eq.trans hj_eq.symm); omega
    · simp [hk]
  wf_no_rev := by
    intro e he hrev
    by_cases hk : 3 ≤ k
    · simp only [hk, ite_true, List.mem_append] at he hrev
      have hcycle_norev : ∀ i j, i < k → j < k → j = (i + 1) % k → (j + 1) % k = i → False := by
        intro i j hi hj h1 h2
        by_cases hlt1 : i + 1 < k
        · rw [Nat.mod_eq_of_lt hlt1] at h1
          by_cases hlt2 : j + 1 < k
          · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
          · rw [show j + 1 = k by omega, Nat.mod_self] at h2; omega
        · rw [show i + 1 = k by omega, Nat.mod_self] at h1
          rw [h1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      rcases he with (he | he) | he <;> rcases hrev with (hr | hr) | hr
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        exact hcycle_norev i j hi hj (congrArg Prod.fst hp) (congrArg Prod.snd hp)
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 := congrArg Prod.fst hp; have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h2 := congrArg Prod.snd hp; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 := congrArg Prod.fst hp; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        exact hcycle_norev i j hi hj (by have := congrArg Prod.fst hp; omega) (by have := congrArg Prod.snd hp; omega)
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 := congrArg Prod.fst hp; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 := congrArg Prod.fst hp; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h2 := congrArg Prod.snd hp; omega
      · rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hr with ⟨j, hj, hp⟩
        rw [List.mem_range] at hi hj
        have h1 := congrArg Prod.fst hp; omega
    · simp [hk] at he

theorem prismGraph_adj_top {k i : Nat} (hk : 3 ≤ k) (hi : i < k) :
    (prismGraph k).adj i ((i + 1) % k) := by
  left; simp only [prismGraph, hk, ite_true, List.mem_append]
  exact Or.inl (Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem prismGraph_adj_bot {k i : Nat} (hk : 3 ≤ k) (hi : i < k) :
    (prismGraph k).adj (k + i) (k + (i + 1) % k) := by
  left; simp only [prismGraph, hk, ite_true, List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem prismGraph_adj_rung {k i : Nat} (hk : 3 ≤ k) (hi : i < k) :
    (prismGraph k).adj i (k + i) := by
  left; simp only [prismGraph, hk, ite_true, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Canonical 2-coloring of even prisms `Y_{2m}`: `(row + col) % 2 == 1`. -/
def prismColor (k : Nat) (v : Nat) : Bool :=
  ((if v < k then 0 else 1) + v % k) % 2 == 1

/-- **Even Prisms `Y_{2m}` (`k ≥ 3`, even):** Balanced bipartite with exact same-color obstruction! -/
theorem prism_even_bipartite_obstructed {k : Nat} (hk : 3 ≤ k) (heven : k % 2 = 0) :
    IsBalancedBipartite (prismGraph k) (prismColor k) ∧
    ∀ u v, u < (prismGraph k).n → v < (prismGraph k).n → u ≠ v →
      (HasPMDeletingPair (prismGraph k) u v ↔ prismColor k u ≠ prismColor k v) := by
  have hcol_top : ∀ i < k, prismColor k i = (i % 2 == 1) := by
    intro i hi; unfold prismColor; simp [hi, Nat.mod_eq_of_lt hi]
  have hcol_bot : ∀ i < k, prismColor k (k + i) = ((1 + i) % 2 == 1) := by
    intro i hi; unfold prismColor
    simp [show ¬ (k + i < k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hbip : IsBalancedBipartite (prismGraph k) (prismColor k) := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have hEdge : ∀ a b, (a, b) ∈ (prismGraph k).edges → prismColor k a ≠ prismColor k b := by
        intro a b hab
        simp only [prismGraph, hk, ite_true, List.mem_append, List.mem_map, List.mem_range] at hab
        rcases hab with (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩) | ⟨i, hi, hp⟩
        · have ha : i = a := congrArg Prod.fst hp
          have hb : (i + 1) % k = b := congrArg Prod.snd hp
          rw [← ha, ← hb, hcol_top i hi, hcol_top _ (Nat.mod_lt _ (by omega))]
          by_cases hlt : i + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]
            by_cases he : i % 2 = 1
            · simp [he, show (i + 1) % 2 = 0 by omega]
            · simp [show i % 2 = 0 by omega, show (i + 1) % 2 = 1 by omega]
          · rw [show i + 1 = k by omega, Nat.mod_self]
            simp [show i % 2 = 1 by omega]
        · have ha : k + i = a := congrArg Prod.fst hp
          have hb : k + (i + 1) % k = b := congrArg Prod.snd hp
          rw [← ha, ← hb, hcol_bot i hi, hcol_bot _ (Nat.mod_lt _ (by omega))]
          by_cases hlt : i + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]
            by_cases he : i % 2 = 1
            · simp [show (1 + i) % 2 = 0 by omega, show (1 + (i + 1)) % 2 = 1 by omega]
            · simp [show (1 + i) % 2 = 1 by omega, show (1 + (i + 1)) % 2 = 0 by omega]
          · rw [show i + 1 = k by omega, Nat.mod_self]
            simp [show (1 + i) % 2 = 0 by omega]
        · have ha : i = a := congrArg Prod.fst hp
          have hb : k + i = b := congrArg Prod.snd hp
          rw [← ha, ← hb, hcol_top i hi, hcol_bot i hi]
          by_cases he : i % 2 = 1
          · simp [he, show (1 + i) % 2 = 0 by omega]
          · simp [show i % 2 = 0 by omega, show (1 + i) % 2 = 1 by omega]
      rcases huv with h | h
      · exact hEdge u v h
      · exact (hEdge v u h).symm
    · -- Every rung `(i, k + i)` has opposite colors, so `true`-count = `false`-count = `k`!
      have hsplit : List.range (2 * k) = List.range k ++ (List.range k).map (fun i => k + i) := by
        have haux : ∀ m, List.range (k + m) = List.range k ++ (List.range m).map (fun i => k + i) := by
          intro m; induction m with
          | zero => simp
          | succ n ihn =>
            rw [show k + (n + 1) = (k + n) + 1 by omega, List.range_succ, ihn,
                List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
        simpa [show k + k = 2 * k by omega] using haux k
      have hcnt : ∀ m, m ≤ k →
          ((List.range m).filter (fun i => prismColor k i)).length +
          ((List.range m).filter (fun i => prismColor k (k + i))).length = m ∧
          ((List.range m).filter (fun i => !prismColor k i)).length +
          ((List.range m).filter (fun i => !prismColor k (k + i))).length = m := by
        intro m; induction m with
        | zero => intro _; simp
        | succ n ihn =>
          intro hle; have ⟨ih1, ih2⟩ := ihn (by omega)
          rw [List.range_succ, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
              List.length_append, List.length_append, List.length_append, List.length_append]
          simp only [List.filter_cons, List.filter_nil, hcol_top n (by omega), hcol_bot n (by omega)]
          by_cases hn1 : n % 2 = 1
          · simp [hn1, show (1 + n) % 2 = 0 by omega]; omega
          · simp [show n % 2 = 0 by omega, show (1 + n) % 2 = 1 by omega]; omega
      have ⟨h1, h2⟩ := hcnt k (Nat.le_refl k)
      change ((List.range (2 * k)).filter (fun v => prismColor k v)).length =
             ((List.range (2 * k)).filter (fun v => !prismColor k v)).length
      rw [hsplit, List.filter_append, List.filter_append, List.length_append, List.length_append,
          List.filter_map, List.filter_map, List.length_map, List.length_map]
      simp only [Function.comp_def]
      omega
  -- Hamiltonian cycle of `Y_{2m}`: `0, 1, ..., k-1, 2k-1, 2k-2, ..., k`!
  let ham : Nat → Nat := fun i => if i < k then i else 2 * k - 1 - (i - k)
  let inv : Nat → Nat := fun v => if v < k then v else 2 * k - 1 - (v - k)
  have hham_lt : ∀ i < 2 * k, ham i < 2 * k := by
    intro i hi; dsimp only [ham]; split <;> omega
  have hham_inv : ∀ i < 2 * k, inv (ham i) = i := by
    intro i hi; dsimp only [ham, inv]
    by_cases hik : i < k
    · simp [hik]
    · simp [hik, show ¬ (2 * k - 1 - (i - k) < k) by omega]; omega
  have hham_adj : ∀ i < 2 * k, (prismGraph k).adj (ham i) (ham ((i + 1) % (2 * k))) := by
    intro i hi
    by_cases h1 : i + 1 < k
    · simp only [ham, show i < k by omega, Nat.mod_eq_of_lt (by omega : i + 1 < 2 * k), h1, ite_true]
      have := prismGraph_adj_top hk (by omega : i < k)
      rwa [Nat.mod_eq_of_lt h1] at this
    · by_cases h2 : i + 1 = k
      · simp only [ham, show i < k by omega, Nat.mod_eq_of_lt (by omega : i + 1 < 2 * k),
                   show ¬ (i + 1 < k) by omega, ite_true, ite_false]
        have heq : 2 * k - 1 - (i + 1 - k) = k + i := by omega
        rw [heq]; exact prismGraph_adj_rung hk (by omega)
      · by_cases h3 : i + 1 < 2 * k
        · simp only [ham, show ¬ (i < k) by omega, Nat.mod_eq_of_lt h3, show ¬ (i + 1 < k) by omega, ite_false]
          let j := 2 * k - 1 - (i + 1 - k) - k
          have hj : j < k := by omega
          have h1e : 2 * k - 1 - (i + 1 - k) = k + j := by omega
          have h2e : 2 * k - 1 - (i - k) = k + (j + 1) % k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1e, h2e]; exact adj_symm (prismGraph_adj_bot hk hj)
        · have hi_eq : i + 1 = 2 * k := by omega
          rw [hi_eq, Nat.mod_self]
          simp only [ham, show ¬ (i < k) by omega, show 0 < k by omega, ite_false, ite_true]
          have hke : 2 * k - 1 - (i - k) = k + 0 := by omega
          rw [hke]; exact adj_symm (prismGraph_adj_rung hk (by omega))
  have hcol_inv : ∀ v < 2 * k, prismColor k v = (inv v % 2 == 1) := by
    intro v hv
    by_cases hvk : v < k
    · rw [hcol_top v hvk]; simp [inv, hvk]
    · have h1 : v = k + (v - k) := by omega
      rw [h1, hcol_bot (v - k) (by omega)]
      simp only [inv, show ¬ (k + (v - k) < k) by omega, ite_false]
      have hpar_eq : (1 + (v - k)) % 2 = (2 * k - 1 - (k + (v - k) - k)) % 2 := by omega
      rw [hpar_eq]
  refine ⟨hbip, fun u v hu hv huv => ⟨?_, ?_⟩⟩
  · intro hpm hcol
    exact not_hasPMDeletingPair_of_same_color hbip hu hv huv hcol hpm
  · intro hne
    have hpar : inv u % 2 ≠ inv v % 2 := by
      intro heq; apply hne; rw [hcol_inv u hu, hcol_inv v hv, heq]
    exact hasPMDeletingPair_of_hamCycle (by omega) rfl ham inv hham_lt hham_lt hham_inv hham_inv hham_adj hu hv huv hpar

/-- **Odd Prisms `Y_{2m+1}` (`k ≥ 3`, odd):** **Bicritical** (`0` obstructed pairs)! -/
theorem prism_odd_bicritical {k : Nat} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    IsBicritical (prismGraph k) := by
  intro u v hu hv huv
  have hu2 : u < 2 * k := hu
  have hv2 : v < 2 * k := hv
  let flip : Nat := if u < k then 0 else 1
  let shift : Nat := u % k
  have hsh_lt : shift < k := Nat.mod_lt _ (by omega)
  let mp : Nat → Nat → Nat := fun r c => ((r + flip) % 2) * k + (c + shift) % k
  let rowOf : Nat → Nat := fun x => ((if x < k then 0 else 1) + flip) % 2
  let colOf : Nat → Nat := fun x => (x % k + k - shift) % k
  have hmp_lt : ∀ r c, mp r c < 2 * k := by
    intro r c; dsimp only [mp]
    have h1 : (r + flip) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h2 : (c + shift) % k < k := Nat.mod_lt _ (by omega)
    have h1_le : (r + flip) % 2 * k ≤ k := by
      have : (r + flip) % 2 = 0 ∨ (r + flip) % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> omega
    omega
  have hrow_lt : ∀ x, rowOf x < 2 := fun _ => Nat.mod_lt _ (by omega)
  have hcol_lt : ∀ x, colOf x < k := fun _ => Nat.mod_lt _ (by omega)
  have hmp_inv : ∀ r c, r < 2 → c < k → rowOf (mp r c) = r ∧ colOf (mp r c) = c := by
    intro r c hr hc
    dsimp only [mp, rowOf, colOf]
    have h1 : (r + flip) % 2 = 0 ∨ (r + flip) % 2 = 1 := by omega
    have h2 : (c + shift) % k < k := Nat.mod_lt _ (by omega)
    have hcol_eq : ((c + shift) % k + k - shift) % k = c := by
      by_cases hlt : c + shift < k
      · rw [Nat.mod_eq_of_lt hlt, show c + shift + k - shift = k + c by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hc]
      · have h1 := mod_sub_of_ge (a := c + shift) (n := k) (by omega) (by omega)
        rw [h1, show c + shift - k + k - shift = c by omega, Nat.mod_eq_of_lt hc]
    rcases h1 with h | h <;> rw [h]
    · simp only [Nat.zero_mul, Nat.zero_add, h2, ite_true, Nat.mod_eq_of_lt h2]
      exact ⟨by omega, hcol_eq⟩
    · simp only [Nat.one_mul, show ¬ (k + (c + shift) % k < k) by omega, ite_false,
                 Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      exact ⟨by omega, hcol_eq⟩
  have hmp_right : ∀ x < 2 * k, mp (rowOf x) (colOf x) = x := by
    intro x hx
    dsimp only [mp, rowOf, colOf]
    let xm := x % k
    have hx_mod : xm < k := Nat.mod_lt _ (by omega)
    have hcol_back : ((xm + k - shift) % k + shift) % k = xm := by
      by_cases hle : shift ≤ xm
      · have h1 : (xm + k - shift) % k = xm - shift := by
          rw [show xm + k - shift = k + (xm - shift) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show xm - shift + shift = xm by omega, Nat.mod_eq_of_lt hx_mod]
      · have h1 : (xm + k - shift) % k = xm + k - shift := Nat.mod_eq_of_lt (by omega)
        rw [h1, show xm + k - shift + shift = k + xm by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hx_mod]
    change (((if x < k then 0 else 1) + flip) % 2 + flip) % 2 * k + ((xm + k - shift) % k + shift) % k = x
    rw [hcol_back]
    by_cases hxk : x < k
    · have hf0 : (flip % 2 + flip) % 2 = 0 := by dsimp only [flip]; split <;> omega
      simp only [hxk, ite_true, Nat.zero_add, hf0, Nat.zero_mul, xm, Nat.mod_eq_of_lt hxk]
    · have hf1 : ((1 + flip) % 2 + flip) % 2 = 1 := by dsimp only [flip]; split <;> omega
      simp only [hxk, ite_false, hf1, Nat.one_mul, xm]
      rw [show x = k + (x - k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmp_inj : ∀ r1 c1 r2 c2, r1 < 2 → c1 < k → r2 < 2 → c2 < k →
      mp r1 c1 = mp r2 c2 → r1 = r2 ∧ c1 = c2 := by
    intro r1 c1 r2 c2 hr1 hc1 hr2 hc2 heq
    have h1 := hmp_inv r1 c1 hr1 hc1
    have h2 := hmp_inv r2 c2 hr2 hc2
    rw [heq] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  -- Adjacency preservation of `mp`:
  have hmp_adj_rail : ∀ r c, r < 2 → c < k → (prismGraph k).adj (mp r c) (mp r ((c + 1) % k)) := by
    intro r c _ _
    have hmod2 : ((c + 1) % k + shift) % k = ((c + shift) % k + 1) % k := by
      rw [mod_add_mod_left, mod_add_mod_left, show c + 1 + shift = c + shift + 1 by omega]
    dsimp only [mp]
    rw [hmod2]
    have h1 : (r + flip) % 2 = 0 ∨ (r + flip) % 2 = 1 := by omega
    rcases h1 with h | h <;> rw [h]
    · simp only [Nat.zero_mul, Nat.zero_add]; exact prismGraph_adj_top hk (Nat.mod_lt _ (by omega))
    · simp only [Nat.one_mul]; exact prismGraph_adj_bot hk (Nat.mod_lt _ (by omega))
  have hmp_adj_rung : ∀ c, c < k → (prismGraph k).adj (mp 0 c) (mp 1 c) := by
    intro c _
    dsimp only [mp]
    have h0 : (0 + flip) % 2 = 0 ∨ (0 + flip) % 2 = 1 := by omega
    rcases h0 with h | h
    · have h1 : (1 + flip) % 2 = 1 := by omega
      rw [h, h1]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact prismGraph_adj_rung hk (Nat.mod_lt _ (by omega))
    · have h1 : (1 + flip) % 2 = 0 := by omega
      rw [h, h1]; simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact adj_symm (prismGraph_adj_rung hk (Nat.mod_lt _ (by omega)))
  -- Building blocks: rail arcs `railArc r s len` and rung blocks `rungs s len`!
  let railArc (r s len : Nat) : List Nat := (List.range len).map (fun i => mp r ((s + i) % k))
  let rungs (s len : Nat) : List Nat := (List.range len).flatMap (fun i => [mp 0 (s + i), mp 1 (s + i)])
  have hrail_ep : ∀ r s len, r < 2 → len % 2 = 0 → EvenPairs (prismGraph k) (railArc r s len) := by
    intro r s len hr hev
    apply EvenPairs.of_interval (fun t => mp r (t % k)) s len hev
    intro i _ _
    have hmod : (s + i + 1) % k = ((s + i) % k + 1) % k := (mod_add_mod_left (s + i) 1 k).symm
    rw [hmod]; exact hmp_adj_rail r _ hr (Nat.mod_lt _ (by omega))
  have hrungs_ep : ∀ s len, s + len ≤ k → EvenPairs (prismGraph k) (rungs s len) := by
    intro s len
    induction len generalizing s with
    | zero => intro _; exact EvenPairs.nil
    | succ m ih =>
      intro hle
      simp only [rungs, list_range_succ_eq_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      refine EvenPairs.cons (hmp_adj_rung (s + 0) (by omega)) ?_
      have hmap : ((List.range m).map (· + 1)).flatMap (fun i => [mp 0 (s + i), mp 1 (s + i)]) =
                  rungs (s + 1) m := by
        rw [List.flatMap_map]; unfold rungs
        have haux : ∀ R : List Nat, R.flatMap ((fun i => [mp 0 (s + i), mp 1 (s + i)]) ∘ (· + 1)) =
            R.flatMap (fun i => [mp 0 (s + 1 + i), mp 1 (s + 1 + i)]) := by
          intro R; induction R with
          | nil => rfl
          | cons a r ihr =>
            rw [List.flatMap_cons, List.flatMap_cons, ihr]
            simp only [Function.comp_def, show s + (a + 1) = s + 1 + a by omega]
        exact haux (List.range m)
      rw [hmap]; exact ih (s + 1) (by omega)
  have hrail_nd : ∀ r s len, r < 2 → len ≤ k → (railArc r s len).Nodup := by
    intro r s len hr hlen
    have hmod_inj : ∀ i < len, ∀ j < len, (s + i) % k = (s + j) % k → i = j := by
      intro i hi j hj hmod
      let sm := s % k
      have hs : sm < k := Nat.mod_lt _ (by omega)
      have h1 : (s + i) % k = (sm + i) % k := (mod_add_mod_left s i k).symm
      have h2 : (s + j) % k = (sm + j) % k := (mod_add_mod_left s j k).symm
      rw [h1, h2] at hmod
      by_cases hi1 : sm + i < k <;> by_cases hj1 : sm + j < k
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
      · rw [Nat.mod_eq_of_lt hi1, mod_sub_of_ge (by omega) (by omega)] at hmod; omega
      · rw [mod_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt hj1] at hmod; omega
      · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at hmod; omega
    have haux : ∀ R : List Nat, R.Nodup → (∀ i ∈ R, i < len) → (R.map (fun i => mp r ((s + i) % k))).Nodup := by
      intro R; induction R with
      | nil => intro _ _; exact List.nodup_nil
      | cons x rt ihr =>
        intro hndR hltR; rw [List.nodup_cons] at hndR; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ihr hndR.2 (fun z hz => hltR z (List.mem_cons_of_mem _ hz))⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have hm' := (hmp_inj r _ r _ hr (Nat.mod_lt _ (by omega)) hr (Nat.mod_lt _ (by omega)) heq).2
        have hyx := hmod_inj y (hltR y (List.mem_cons_of_mem _ hy)) x (hltR x (List.mem_cons_self ..)) hm'
        exact hndR.1 (hyx ▸ hy)
    exact haux (List.range len) List.nodup_range (fun _ h => List.mem_range.mp h)
  have hrungs_nd : ∀ s len, s + len ≤ k → (rungs s len).Nodup := by
    intro s len hle
    have haux : ∀ R : List Nat, R.Nodup → (∀ i ∈ R, s + i < k) →
        (R.flatMap (fun i => [mp 0 (s + i), mp 1 (s + i)])).Nodup := by
      intro R; induction R with
      | nil => intro _ _; exact List.nodup_nil
      | cons x rt ihr =>
        intro hndR hltR; rw [List.nodup_cons] at hndR
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hx := hltR x (List.mem_cons_self ..)
        refine ⟨?_, ?_, ihr hndR.2 (fun z hz => hltR z (List.mem_cons_of_mem _ hz))⟩
        · intro hm; rw [List.mem_cons] at hm
          rcases hm with h01 | hfl
          · have := (hmp_inj 0 (s + x) 1 (s + x) (by omega) hx (by omega) hx h01).1; omega
          · rcases List.mem_flatMap.mp hfl with ⟨y, hy, hxy⟩
            have hy' := hltR y (List.mem_cons_of_mem _ hy)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
            rcases hxy with h | h
            · have := (hmp_inj 0 (s + x) 0 (s + y) (by omega) hx (by omega) hy' h).2
              exact hndR.1 ((by omega : y = x) ▸ hy)
            · have := (hmp_inj 0 (s + x) 1 (s + y) (by omega) hx (by omega) hy' h).1; omega
        · intro hfl
          rcases List.mem_flatMap.mp hfl with ⟨y, hy, hxy⟩
          have hy' := hltR y (List.mem_cons_of_mem _ hy)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
          rcases hxy with h | h
          · have := (hmp_inj 1 (s + x) 0 (s + y) (by omega) hx (by omega) hy' h).1; omega
          · have := (hmp_inj 1 (s + x) 1 (s + y) (by omega) hx (by omega) hy' h).2
            exact hndR.1 ((by omega : y = x) ▸ hy)
    exact haux (List.range len) List.nodup_range (fun i hi => by rw [List.mem_range] at hi; omega)
  have hrail_mem_no_wrap : ∀ r s len, r < 2 → s + len ≤ k →
      ∀ r' c', r' < 2 → c' < k → (mp r' c' ∈ railArc r s len ↔ r' = r ∧ s ≤ c' ∧ c' < s + len) := by
    intro r s len hr hle r' c' hr' hc'
    simp only [railArc, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, heq⟩
      have ⟨h1, h2⟩ := hmp_inj r ((s + i) % k) r' c' hr (Nat.mod_lt _ (by omega)) hr' hc' heq
      rw [Nat.mod_eq_of_lt (by omega)] at h2; exact ⟨h1.symm, by omega, by omega⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨c' - s, by omega, by rw [show s + (c' - s) = c' by omega, Nat.mod_eq_of_lt hc']⟩
  have hrail_mem_wrap1 : ∀ r s, r < 2 → 1 ≤ s → s ≤ k →
      ∀ r' c', r' < 2 → c' < k → (mp r' c' ∈ railArc r s (k - s + 1) ↔ r' = r ∧ (s ≤ c' ∨ c' = 0)) := by
    intro r s hr hs1 hsk r' c' hr' hc'
    simp only [railArc, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, heq⟩
      have ⟨h1, h2⟩ := hmp_inj r ((s + i) % k) r' c' hr (Nat.mod_lt _ (by omega)) hr' hc' heq
      refine ⟨h1.symm, ?_⟩
      by_cases hlt : s + i < k
      · rw [Nat.mod_eq_of_lt hlt] at h2; left; omega
      · rw [show s + i = k by omega, Nat.mod_self] at h2; right; omega
    · rintro ⟨rfl, hsc | rfl⟩
      · exact ⟨c' - s, by omega, by rw [show s + (c' - s) = c' by omega, Nat.mod_eq_of_lt hc']⟩
      · exact ⟨k - s, by omega, by rw [show s + (k - s) = k by omega, Nat.mod_self]⟩
  have hrungs_mem : ∀ s len, s + len ≤ k →
      ∀ r' c', r' < 2 → c' < k → (mp r' c' ∈ rungs s len ↔ s ≤ c' ∧ c' < s + len) := by
    intro s len hle r' c' hr' hc'
    simp only [rungs, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, hi, h | h⟩
      · have := (hmp_inj r' c' 0 (s + i) hr' hc' (by omega) (by omega) h).2; omega
      · have := (hmp_inj r' c' 1 (s + i) hr' hc' (by omega) (by omega) h).2; omega
    · rintro ⟨h1, h2⟩
      refine ⟨c' - s, by omega, ?_⟩
      have hr01 : r' = 0 ∨ r' = 1 := by omega
      rcases hr01 with rfl | rfl
      · left; rw [show s + (c' - s) = c' by omega]
      · right; rw [show s + (c' - s) = c' by omega]
  -- Normalize `u = mp 0 0` and `v = mp vr vc`:
  have hu_eq : mp 0 0 = u := by
    dsimp only [mp, flip, shift]
    by_cases huk : u < k
    · simp [huk, Nat.mod_eq_of_lt huk]
    · simp only [huk, ite_false, show (0 + 1) % 2 = 1 by omega, Nat.one_mul, Nat.zero_add,
                 Nat.mod_mod]
      rw [show u = k + (u - k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let vr := rowOf v
  let vc := colOf v
  have hvr : vr < 2 := hrow_lt v
  have hvc : vc < k := hcol_lt v
  have hv_eq : mp vr vc = v := hmp_right v hv2
  have hv_ne0 : ¬ (vr = 0 ∧ vc = 0) := by
    rintro ⟨h1, h2⟩; apply huv; rw [← hu_eq, ← hv_eq, h1, h2]
  -- Clean finisher for any `L` characterized via `(r, c)`:
  have finish : ∀ L : List Nat, EvenPairs (prismGraph k) L → L.Nodup →
      (∀ r c, r < 2 → c < k → (mp r c ∈ L ↔ ¬ (r = 0 ∧ c = 0) ∧ ¬ (r = vr ∧ c = vc))) →
      (∀ y ∈ L, y < 2 * k) → HasPMDeletingPair (prismGraph k) u v := by
    intro L hep hnd hspec hltL
    apply hasPMDeletingPair_of_evenPairs hu hv huv hep hnd
    · rw [← hu_eq]; intro hm; exact ((hspec 0 0 (by omega) (by omega)).mp hm).1 ⟨rfl, rfl⟩
    · rw [← hv_eq]; intro hm; exact ((hspec vr vc hvr hvc).mp hm).2 ⟨rfl, rfl⟩
    · exact hltL
    · intro y hy
      have hy2 : y < 2 * k := hy
      by_cases h0 : rowOf y = 0 ∧ colOf y = 0
      · left; rw [← hmp_right y hy2, h0.1, h0.2, hu_eq]
      · by_cases hv' : rowOf y = vr ∧ colOf y = vc
        · right; left; rw [← hmp_right y hy2, hv'.1, hv'.2, hv_eq]
        · right; right; rw [← hmp_right y hy2]
          exact (hspec (rowOf y) (colOf y) (hrow_lt y) (hcol_lt y)).mpr ⟨h0, hv'⟩
  have hdisj_app : ∀ (B C : List Nat), B.Nodup → C.Nodup →
      (∀ r c, r < 2 → c < k → mp r c ∈ B → mp r c ∉ C) → (∀ y ∈ B, y < 2 * k) → (B ++ C).Nodup := by
    intro B C hB hC hd hltB
    rw [List.nodup_append]; refine ⟨hB, hC, fun a ha b hb hab => ?_⟩
    subst hab
    have ha2 := hltB a ha
    rw [← hmp_right a ha2] at ha hb
    exact hd (rowOf a) (colOf a) (hrow_lt a) (hcol_lt a) ha hb
  have hlt_rail : ∀ r s len, ∀ y ∈ railArc r s len, y < 2 * k := fun _ _ _ _ hy => by
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact hmp_lt _ _
  have hlt_rungs : ∀ s len, ∀ y ∈ rungs s len, y < 2 * k := fun _ _ _ hy => by
    rcases List.mem_flatMap.mp hy with ⟨_, _, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hmp_lt _ _
  -- 5 clean constructive cases!
  by_cases hvc0 : vc = 0
  · -- Case 1: `vr = 1, vc = 0` (same rung) → match all remaining `k - 1` rungs `1 .. k - 1`!
    have hvr1 : vr = 1 := by omega
    apply finish (rungs 1 (k - 1)) (hrungs_ep 1 (k - 1) (by omega)) (hrungs_nd 1 (k - 1) (by omega))
    · intro r c hr hc; rw [hrungs_mem 1 (k - 1) (by omega) r c hr hc, hvr1, hvc0]; omega
    · exact hlt_rungs 1 (k - 1)
  · have hvc_pos : 1 ≤ vc := by omega
    by_cases hvr0 : vr = 0
    · -- Both on top: `(0, 0)` and `(0, vc)`.
      by_cases hvc_odd : vc % 2 = 1
      · -- Case 2: `vc` odd → top `1..vc-1`, bot `0..vc`, rungs `vc+1..k-1`!
        let A := railArc 0 1 (vc - 1)
        let B := railArc 1 0 (vc + 1)
        let R := rungs (vc + 1) (k - 1 - vc)
        let L := A ++ B ++ R
        have hepL := ((hrail_ep 0 1 (vc - 1) (by omega) (by omega)).append
                      (hrail_ep 1 0 (vc + 1) (by omega) (by omega))).append
                      (hrungs_ep (vc + 1) (k - 1 - vc) (by omega))
        have hndAB : (A ++ B).Nodup := hdisj_app A B (hrail_nd 0 1 (vc - 1) (by omega) (by omega))
          (hrail_nd 1 0 (vc + 1) (by omega) (by omega))
          (fun r c hr hc h1 h2 => by
            have := (hrail_mem_no_wrap 0 1 (vc - 1) (by omega) (by omega) r c hr hc).mp h1
            have := (hrail_mem_no_wrap 1 0 (vc + 1) (by omega) (by omega) r c hr hc).mp h2; omega)
          (hlt_rail 0 1 (vc - 1))
        have hndL : L.Nodup := hdisj_app (A ++ B) R hndAB (hrungs_nd (vc + 1) (k - 1 - vc) (by omega))
          (fun r c hr hc h1 h2 => by
            rw [List.mem_append, hrail_mem_no_wrap 0 1 (vc - 1) (by omega) (by omega) r c hr hc,
                hrail_mem_no_wrap 1 0 (vc + 1) (by omega) (by omega) r c hr hc] at h1
            have := (hrungs_mem (vc + 1) (k - 1 - vc) (by omega) r c hr hc).mp h2; omega)
          (fun y hy => by rw [List.mem_append] at hy; rcases hy with hy | hy; exact hlt_rail _ _ _ y hy; exact hlt_rail _ _ _ y hy)
        apply finish L hepL hndL
        · intro r c hr hc
          simp only [L, A, B, R, List.mem_append, hrail_mem_no_wrap 0 1 (vc - 1) (by omega) (by omega) r c hr hc,
                     hrail_mem_no_wrap 1 0 (vc + 1) (by omega) (by omega) r c hr hc,
                     hrungs_mem (vc + 1) (k - 1 - vc) (by omega) r c hr hc, hvr0]
          omega
        · intro y hy; simp only [L, List.mem_append] at hy
          rcases hy with (h | h) | h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rungs _ _ y h
      · -- Case 3: `vc` even → top `vc+1..k-1`, bot `vc..k-1,0`, rungs `1..vc-1`!
        let A := railArc 0 (vc + 1) (k - 1 - vc)
        let B := railArc 1 vc (k - vc + 1)
        let R := rungs 1 (vc - 1)
        let L := A ++ B ++ R
        have hepL := ((hrail_ep 0 (vc + 1) (k - 1 - vc) (by omega) (by omega)).append
                      (hrail_ep 1 vc (k - vc + 1) (by omega) (by omega))).append
                      (hrungs_ep 1 (vc - 1) (by omega))
        have hndAB : (A ++ B).Nodup := hdisj_app A B (hrail_nd 0 (vc + 1) (k - 1 - vc) (by omega) (by omega))
          (hrail_nd 1 vc (k - vc + 1) (by omega) (by omega))
          (fun r c hr hc h1 h2 => by
            have := (hrail_mem_no_wrap 0 (vc + 1) (k - 1 - vc) (by omega) (by omega) r c hr hc).mp h1
            have := (hrail_mem_wrap1 1 vc (by omega) hvc_pos (by omega) r c hr hc).mp h2; omega)
          (hlt_rail 0 (vc + 1) (k - 1 - vc))
        have hndL : L.Nodup := hdisj_app (A ++ B) R hndAB (hrungs_nd 1 (vc - 1) (by omega))
          (fun r c hr hc h1 h2 => by
            rw [List.mem_append, hrail_mem_no_wrap 0 (vc + 1) (k - 1 - vc) (by omega) (by omega) r c hr hc,
                hrail_mem_wrap1 1 vc (by omega) hvc_pos (by omega) r c hr hc] at h1
            have := (hrungs_mem 1 (vc - 1) (by omega) r c hr hc).mp h2; omega)
          (fun y hy => by rw [List.mem_append] at hy; rcases hy with hy | hy; exact hlt_rail _ _ _ y hy; exact hlt_rail _ _ _ y hy)
        apply finish L hepL hndL
        · intro r c hr hc
          simp only [L, A, B, R, List.mem_append, hrail_mem_no_wrap 0 (vc + 1) (k - 1 - vc) (by omega) (by omega) r c hr hc,
                     hrail_mem_wrap1 1 vc (by omega) hvc_pos (by omega) r c hr hc,
                     hrungs_mem 1 (vc - 1) (by omega) r c hr hc, hvr0]
          omega
        · intro y hy; simp only [L, List.mem_append] at hy
          rcases hy with (h | h) | h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rungs _ _ y h
    · -- Opposite rails: `(0, 0)` and `(1, vc)` with `1 ≤ vc < k`.
      have hvr1 : vr = 1 := by omega
      by_cases hvc_ev : vc % 2 = 0
      · -- Case 4: `vc` even → top `1..vc`, bot `0..vc-1`, rungs `vc+1..k-1`!
        let A := railArc 0 1 vc
        let B := railArc 1 0 vc
        let R := rungs (vc + 1) (k - 1 - vc)
        let L := A ++ B ++ R
        have hepL := ((hrail_ep 0 1 vc (by omega) hvc_ev).append
                      (hrail_ep 1 0 vc (by omega) hvc_ev)).append
                      (hrungs_ep (vc + 1) (k - 1 - vc) (by omega))
        have hndAB : (A ++ B).Nodup := hdisj_app A B (hrail_nd 0 1 vc (by omega) (by omega))
          (hrail_nd 1 0 vc (by omega) (by omega))
          (fun r c hr hc h1 h2 => by
            have := (hrail_mem_no_wrap 0 1 vc (by omega) (by omega) r c hr hc).mp h1
            have := (hrail_mem_no_wrap 1 0 vc (by omega) (by omega) r c hr hc).mp h2; omega)
          (hlt_rail 0 1 vc)
        have hndL : L.Nodup := hdisj_app (A ++ B) R hndAB (hrungs_nd (vc + 1) (k - 1 - vc) (by omega))
          (fun r c hr hc h1 h2 => by
            rw [List.mem_append, hrail_mem_no_wrap 0 1 vc (by omega) (by omega) r c hr hc,
                hrail_mem_no_wrap 1 0 vc (by omega) (by omega) r c hr hc] at h1
            have := (hrungs_mem (vc + 1) (k - 1 - vc) (by omega) r c hr hc).mp h2; omega)
          (fun y hy => by rw [List.mem_append] at hy; rcases hy with hy | hy; exact hlt_rail _ _ _ y hy; exact hlt_rail _ _ _ y hy)
        apply finish L hepL hndL
        · intro r c hr hc
          simp only [L, A, B, R, List.mem_append, hrail_mem_no_wrap 0 1 vc (by omega) (by omega) r c hr hc,
                     hrail_mem_no_wrap 1 0 vc (by omega) (by omega) r c hr hc,
                     hrungs_mem (vc + 1) (k - 1 - vc) (by omega) r c hr hc, hvr1]
          omega
        · intro y hy; simp only [L, List.mem_append] at hy
          rcases hy with (h | h) | h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rungs _ _ y h
      · -- Case 5: `vc` odd → top `vc..k-1`, bot `vc+1..k-1,0`, rungs `1..vc-1`!
        let A := railArc 0 vc (k - vc)
        let B := railArc 1 (vc + 1) (k - (vc + 1) + 1)
        let R := rungs 1 (vc - 1)
        let L := A ++ B ++ R
        have hepL := ((hrail_ep 0 vc (k - vc) (by omega) (by omega)).append
                      (hrail_ep 1 (vc + 1) (k - (vc + 1) + 1) (by omega) (by omega))).append
                      (hrungs_ep 1 (vc - 1) (by omega))
        have hndAB : (A ++ B).Nodup := hdisj_app A B (hrail_nd 0 vc (k - vc) (by omega) (by omega))
          (hrail_nd 1 (vc + 1) (k - (vc + 1) + 1) (by omega) (by omega))
          (fun r c hr hc h1 h2 => by
            have := (hrail_mem_no_wrap 0 vc (k - vc) (by omega) (by omega) r c hr hc).mp h1
            have := (hrail_mem_wrap1 1 (vc + 1) (by omega) (by omega) (by omega) r c hr hc).mp h2; omega)
          (hlt_rail 0 vc (k - vc))
        have hndL : L.Nodup := hdisj_app (A ++ B) R hndAB (hrungs_nd 1 (vc - 1) (by omega))
          (fun r c hr hc h1 h2 => by
            rw [List.mem_append, hrail_mem_no_wrap 0 vc (k - vc) (by omega) (by omega) r c hr hc,
                hrail_mem_wrap1 1 (vc + 1) (by omega) (by omega) (by omega) r c hr hc] at h1
            have := (hrungs_mem 1 (vc - 1) (by omega) r c hr hc).mp h2; omega)
          (fun y hy => by rw [List.mem_append] at hy; rcases hy with hy | hy; exact hlt_rail _ _ _ y hy; exact hlt_rail _ _ _ y hy)
        apply finish L hepL hndL
        · intro r c hr hc
          simp only [L, A, B, R, List.mem_append, hrail_mem_no_wrap 0 vc (k - vc) (by omega) (by omega) r c hr hc,
                     hrail_mem_wrap1 1 (vc + 1) (by omega) (by omega) (by omega) r c hr hc,
                     hrungs_mem 1 (vc - 1) (by omega) r c hr hc, hvr1]
          omega
        · intro y hy; simp only [L, List.mem_append] at hy
          rcases hy with (h | h) | h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rail _ _ _ y h
          · exact hlt_rungs _ _ y h

/-! ## Section 4: Master Theorem — Topological Parity Twist Dichotomy -/

/-- **Round 3 Result 7 — Topological Parity Twist Dichotomy (`∀ k ≥ 3`):**
    1. When `k` is odd (`k % 2 = 1`): Prism `Y_k` is **bicritical** (`0` obstructed pairs),
       while Möbius ladder `M_k` is **balanced bipartite** with exact same-color obstructed pairs!
    2. When `k` is even (`k % 2 = 0`): Möbius ladder `M_k` is **bicritical** (`0` obstructed pairs),
       while Prism `Y_k` is **balanced bipartite** with exact same-color obstructed pairs! -/
theorem prism_mobius_parity_twist_dichotomy {k : Nat} (hk : 3 ≤ k) :
    (k % 2 = 1 →
      IsBicritical (prismGraph k) ∧
      IsBalancedBipartite (mobiusGraph k) mobiusColor ∧
      ∀ u v, u < (mobiusGraph k).n → v < (mobiusGraph k).n → u ≠ v →
        (HasPMDeletingPair (mobiusGraph k) u v ↔ mobiusColor u ≠ mobiusColor v)) ∧
    (k % 2 = 0 →
      IsBicritical (mobiusGraph k) ∧
      IsBalancedBipartite (prismGraph k) (prismColor k) ∧
      ∀ u v, u < (prismGraph k).n → v < (prismGraph k).n → u ≠ v →
        (HasPMDeletingPair (prismGraph k) u v ↔ prismColor k u ≠ prismColor k v)) := by
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · have ⟨h1, h2⟩ := mobius_odd_bipartite_obstructed hk hodd
    exact ⟨prism_odd_bicritical hk hodd, h1, h2⟩
  · have ⟨h1, h2⟩ := prism_even_bipartite_obstructed hk heven
    exact ⟨mobius_even_bicritical hk heven, h1, h2⟩

end FcKernel
