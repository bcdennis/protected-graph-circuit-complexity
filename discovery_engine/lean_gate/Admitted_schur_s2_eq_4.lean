/-
  Auto-emitted by discovery_engine/run_loop.py (Stage c)
  Candidate: schur_s2_eq_4 (Exact Schur number S(2) = 4)
  Pure Lean 4.36.0 (`Init`/`Std` only, 0 sorry, 0 native_decide, standard axioms only)
-/
import GateKernel

namespace Admitted_schur_s2_eq_4

open GateKernel

def witness_schur_s2_eq_4 : List Nat := [0, 1, 1, 0]

theorem admitted_schur_s2_eq_4_lb : ¬ SchurHolds 4 2 :=
  schur_lb_of_check (rfl : checkSchurWitness 4 2 witness_schur_s2_eq_4 = true)

theorem admitted_schur_s2_eq_4_ub : SchurHolds 5 2 :=
  schur_2_holds_5

theorem admitted_schur_s2_eq_4_exact : ¬ SchurHolds 4 2 ∧ SchurHolds 5 2 :=
  ⟨admitted_schur_s2_eq_4_lb, admitted_schur_s2_eq_4_ub⟩

end Admitted_schur_s2_eq_4
