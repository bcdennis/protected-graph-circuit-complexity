import FcKernel.P4_Helpers

namespace FcKernel.Certs

open FcKernel FcKernel.P4

/-!
# Phase 6B Pure-Kernel Helpers for `(Q_3 + face diag)^+ = 29`

100% pure Lean 4.36.0 kernel proofs (`Init`/`Std` only, ZERO `sorry`, ZERO `native_decide`,
ZERO extra axioms):
1. `cnf_relabel_fast`: linear-time `rfl` CNF variable relabeling for order-reindexed CNFs.
2. `fcLB_of_deleteVertex`: exact vertex-deletion lower bound `B(G^+) ≥ B((G - u)^+) + deg(u) + 1`.
-/

theorem evalCNF_map_fast (m : List Nat) (f : CNF) (env : Nat → Bool) :
    evalCNF (f.map (fun c => c.map (mapVar m))) env = evalCNF f (fun y => env (mapVar m y)) := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, evalCNF, List.all_cons]
    rw [← evalCNF, ← evalCNF, ih, evalClause_map]

/-- Fast linear-time variable relabeling when mapping variables of `f_src` via `m`
    produces `f_tgt` syntactically (holds by a single `rfl` for order-preserving reindexing). -/
theorem cnf_relabel_fast {f_src f_tgt : CNF} {k : Nat} (m : List Nat)
    (heq : f_src.map (fun c => c.map (mapVar m)) = f_tgt)
    (hlb : FcLB (evalCNF f_tgt) k) :
    FcLB (evalCNF f_src) k := by
  apply fcLB_of_var_equiv (mapVar m) hlb
  intro env
  rw [← heq, evalCNF_map_fast]

/-- Vertex-deletion protected lower bound: for any `G` with `|V| ≥ 2` and any vertex `u < G.n`,
    `B(f_{G^+}) ≥ B(f_{(G - u)^+}) + deg_G(u) + 1` (in particular `+ 2` for any degree-1 leaf). -/
theorem fcLB_of_deleteVertex {G : FinGraph} {u k : Nat} (hn : 2 ≤ G.n) (hu : u < G.n)
    (hlb : FcLB (protectedFn (G.deleteVertex u hu)) k) :
    FcLB (protectedFn G) (k + G.deg u + 1) := by
  have hnc : NonConst (restrictFn (protectedFn G) u true) := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have h0 : restrictFn (protectedFn G) u true (fun _ => false) = false := by
      cases h : restrictFn (protectedFn G) u true (fun _ => false) with
      | false => rfl
      | true =>
        exfalso
        let v := if u = 0 then 1 else 0
        have hv : v < G.n := by unfold v; split <;> omega
        have hvu : v ≠ u := by unfold v; split <;> omega
        rcases (protectedFn_iff G _).mp h v hv with hsw | ⟨j, hj, _, hed⟩
        · simp [update, hvu] at hsw
        · have hjne : G.n + j ≠ u := by omega
          simp [update, hjne] at hed
    have h1 : restrictFn (protectedFn G) u true (fun _ => true) = true :=
      (protectedFn_iff G _).mpr (fun v _ => Or.inl (by simp [update]))
    rw [h0, h1]; decide
  exact pin1_add (protectedFn_dependsOn_switch hu) hnc
    (fcLB_restrict_switch_true_of_deleteVertex hu hlb)

end FcKernel.Certs
