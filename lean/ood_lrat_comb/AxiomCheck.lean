/-
  AxiomCheck.lean
  Pure-kernel axiom audit for OOD 5 (`ood-native-lrat-combinatorics-lean4`):
  verifies that `FcKernel.P7_LratFast.checkLratFast_sound` and every headline
  theorem in `CombEncodings` depends ONLY on standard Lean 4 axioms
  `{propext, Classical.choice, Quot.sound}` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
  ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

import FcKernel.P7_LratFast
import CombEncodings

-- Fast O(1) Array-backed LRAT checker soundness & kernel self-tests
#print axioms FcKernel.P7_LratFast.checkLratFast_sound
#print axioms FcKernel.P7_LratFast.circuit_encoding_lratFast_implies_fcLB
#print axioms FcKernel.P7_LratFast.circuit_encoding_lratFast_implies_monLB
#print axioms FcKernel.P7_LratFast.php32_lratFast_checked
#print axioms FcKernel.P7_LratFast.php32_lratFast_unsat
#print axioms FcKernel.P7_LratFast.forged_bad_hint_rejected
#print axioms FcKernel.P7_LratFast.forged_deleted_clause_rejected
#print axioms FcKernel.P7_LratFast.forged_incomplete_rejected
#print axioms FcKernel.P7_LratFast.forged_sat_cnf_rejected

-- Ramsey R(3, 4) = 9
#print axioms OodLratComb.ramsey34_unsat_implies_bound
#print axioms OodLratComb.ramsey34_lrat_implies_le_9
#print axioms OodLratComb.ramsey34_gt_8
#print axioms OodLratComb.ramsey34Cnf_9_bounds

-- Classical Schur S(3) = 13
#print axioms OodLratComb.schur3_unsat_implies_bound
#print axioms OodLratComb.schur3_lrat_implies_le_13
#print axioms OodLratComb.schur3_ge_13
#print axioms OodLratComb.schur3Cnf_14_bounds

-- Van der Waerden W(3, 3) = W(3; 3) = 27
#print axioms OodLratComb.vdw33_unsat_implies_bound
#print axioms OodLratComb.vdw33_lrat_implies_le_27
#print axioms OodLratComb.vdw33_gt_26
#print axioms OodLratComb.vdw33Cnf_27_bounds
