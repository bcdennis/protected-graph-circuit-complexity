/-
  Auto-emitted by discovery_engine/run_loop.py (Stage c)
  Candidate: ramsey_r33_eq_6 (Exact Ramsey number R(3,3) = 6)
  Pure Lean 4.36.0 (`Init`/`Std` only, 0 sorry, 0 native_decide, standard axioms only)
-/
import GateKernel

namespace Admitted_ramsey_r33_eq_6

open GateKernel

def witness_ramsey_r33_eq_6 : List (List Bool) :=
  [
    [false, true, false, false, true],
    [true, false, true, false, false],
    [false, true, false, true, false],
    [false, false, true, false, true],
    [true, false, false, true, false]
  ]

theorem admitted_ramsey_r33_eq_6_lb : ¬ RamseyHolds 5 3 3 :=
  ramsey_lb_of_check (rfl : checkRamseyWitness 5 3 3 witness_ramsey_r33_eq_6 = true)

theorem admitted_ramsey_r33_eq_6_ub : RamseyHolds 6 3 3 :=
  ramsey_3_3_le_6

theorem admitted_ramsey_r33_eq_6_exact : ¬ RamseyHolds 5 3 3 ∧ RamseyHolds 6 3 3 :=
  ⟨admitted_ramsey_r33_eq_6_lb, admitted_ramsey_r33_eq_6_ub⟩

end Admitted_ramsey_r33_eq_6
