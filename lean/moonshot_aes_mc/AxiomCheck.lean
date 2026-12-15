import MultiXag
import AesSbox

open MoonshotAesMc

-- MultiXag soundness, EA invariance, and nonlinear output-span lower bound
#print axioms parityPow2_eq_xorRange
#print axioms evalMultiXag_eq_of_checkMultiXagEq
#print axioms mcUB_of_checkMultiXagEq
#print axioms mc_multi_ea_le
#print axioms mc_multi_ea_ub_iff
#print axioms mc_multi_ea_lb_iff
#print axioms mc_multi_ea_invariant
#print axioms mc_multi_ea_eq_iff
#print axioms secondDeriv_eq_false_of_isAffine
#print axioms not_isAffine_of_secondDeriv
#print axioms f2_kernel_nonempty
#print axioms mc_ge_nonlin_dim
#print axioms mc_ge_of_nonlinIndep
#print axioms mcLB_of_checkNonlinIndep

-- NIST FIPS-197 AES S-Box & Boyar-Peralta 32-AND certification
#print axioms gf256_inv_check
#print axioms gf256_inv_spec
#print axioms aesSboxAlg_eq_fips197Table_check
#print axioms aesSbox_eq_fips197_table
#print axioms aesBp32Circuit_andCount
#print axioms aes_bp32_matches_fips197
#print axioms aes_mc_le_32
#print axioms aes_nonlin_indep_check
#print axioms aes_mc_ge_8
#print axioms aes_mc_bounds
#print axioms aes29Circuit_andCount
#print axioms aes_29and_matches_fips197
#print axioms aes_mc_le_29
#print axioms aes_mc_bounds_29
#print axioms aes29_multDepth_le_5
#print axioms aes29_multDepth_not_le_4
#print axioms aes30d4Circuit_andCount
#print axioms aes_30and_depth4_matches_fips197
#print axioms aes_mc_le_30_depth4
#print axioms aes30d4_multDepth_le_4
#print axioms aes30d4_multDepth_not_le_3

-- PRESENT 4-bit S-Box exact MC = 4 certification
#print axioms present4Circuit_andCount
#print axioms present_4and_matches
#print axioms present_mc_le_4
#print axioms present_nonlin_indep_check
#print axioms present_mc_ge_4
#print axioms present_mc_eq_4

-- Wrong-circuit rejection self-tests
#print axioms wrong_aes_circuit_rejected
#print axioms wrong_present_circuit_rejected
