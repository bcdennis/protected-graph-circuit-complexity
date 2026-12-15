/-
  Auto-emitted by discovery_engine/run_loop.py (Stage c)
  Candidate: schur_s3_ge_13 (Schur lower bound S(3) >= 13)
  Pure Lean 4.36.0 (`Init`/`Std` only, 0 sorry, 0 native_decide, standard axioms only)
-/
import GateKernel

namespace Admitted_schur_s3_ge_13

open GateKernel

def witness_schur_s3_ge_13 : List Nat := [0, 1, 1, 0, 2, 2, 2, 2, 2, 0, 1, 1, 0]

theorem admitted_schur_s3_ge_13_lb : ¬ SchurHolds 13 3 :=
  schur_lb_of_check (rfl : checkSchurWitness 13 3 witness_schur_s3_ge_13 = true)

end Admitted_schur_s3_ge_13
