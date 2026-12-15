/-
  AxiomCheck.lean
  Pure-kernel axiom audit for Sunshot 1 (`lean/sunshot_frankl/`):
  verifies rational 2-way entropy inequalities (0.381 and 0.3819), finite
  chain-rule reduction, checkFranklBound_sound, universal barrier theorems,
  and kernel rfl positive/negative coupling self-tests.
-/

import UnionEntropy
import CouplingCert

-- 1. Rational Entropy Envelopes, 2-Way Thresholds & Chain-Rule Reduction
#print axioms SunshotFrankl.hLo_le_hHi
#print axioms SunshotFrankl.frankl_1d_rational_381
#print axioms SunshotFrankl.frankl_1d_rational_3819
#print axioms SunshotFrankl.frankl_2d_rational_381
#print axioms SunshotFrankl.frankl_2way_rational_core
#print axioms SunshotFrankl.frankl_chain_rule_reduction
#print axioms SunshotFrankl.frankl_381_of_entropy_axioms
#print axioms SunshotFrankl.frankl_3819_of_entropy_axioms

-- 2. Proven-Sound Coupling Certificate Checker & Universal Barriers
#print axioms SunshotFrankl.checkFranklBound_sound
#print axioms SunshotFrankl.validCouplingBound_theta_lt_half
#print axioms SunshotFrankl.frankl_bound_of_cert
#print axioms SunshotFrankl.no_valid_cert_ge_half
#print axioms SunshotFrankl.no_valid_2way_cert_ge_0382

-- 3. Pure-Kernel Positive & Invalid-Bound Rejection Self-Tests
#print axioms SunshotFrankl.frankl_2way_381_cert_valid
#print axioms SunshotFrankl.frankl_2way_3819_cert_valid
#print axioms SunshotFrankl.frankl_3way_317_cert_valid
#print axioms SunshotFrankl.frankl_4way_275_cert_valid
#print axioms SunshotFrankl.frankl_mix23_cert_valid
#print axioms SunshotFrankl.invalid_frankl_bound_gt_half_rejected
#print axioms SunshotFrankl.invalid_frankl_2way_040_rejected
#print axioms SunshotFrankl.invalid_frankl_2way_0382_rejected
#print axioms SunshotFrankl.invalid_frankl_3way_032_rejected
#print axioms SunshotFrankl.frankl_2way_3819_from_cert
