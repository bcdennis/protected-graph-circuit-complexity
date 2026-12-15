import MonDuality
import BenalohLeichter
import Access4Exact

/-!
# Axiom Audit for `ood_secret_sharing`

Verifies that EVERY headline theorem across `MonDuality`, `BenalohLeichter`, and `Access4Exact`
uses strictly standard Lean 4 kernel axioms `⊆ {propext, Classical.choice, Quot.sound}`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

-- Module 1: MonDuality
#print axioms dualFn_involutive
#print axioms evalMonCircuit_dual
#print axioms evalMonFormula_dual
#print axioms monLB_dual_iff
#print axioms monUB_dual_iff
#print axioms monFormulaLB_dual_iff
#print axioms monFormulaUB_dual_iff
#print axioms monFormulaExact_dual_iff
#print axioms monFormula_leaves_ge_monCircuit_plus_one
#print axioms monFormula_dual_leaves_ge_monCircuit_plus_one
#print axioms lifted_dual_ladder_formula_lb
#print axioms lifted_dual_q3cover_formula_lb
#print axioms lifted_dual_petersen_formula_lb

-- Module 2: BenalohLeichter
#print axioms benaloh_leichter_share_count
#print axioms benaloh_leichter_correct
#print axioms benaloh_leichter_private
#print axioms benaloh_leichter_shares_ge_monLB_plus_one
#print axioms benaloh_leichter_dual_shares_ge_monLB_plus_one

-- Module 3: Access4Exact
#print axioms countMon4NonConst_eq_166
#print axioms tree166_size
#print axioms checkMonFormula4Table_sound
#print axioms checkMonFormula4Table_reach_exact
#print axioms table166_valid
#print axioms all_166_monotone4_exact
#print axioms c4_access_exact_4
#print axioms p4_access_exact_5
#print axioms diamond_access_exact_6
#print axioms k4_access_exact_8
#print axioms checkFormula4Witness_sound
#print axioms reject_k4_7_leaves
#print axioms reject_wrong_formula_for_k4
#print axioms reject_k4_not_in_reach_7
#print axioms reject_corrupted_table_k4_depth_7
#print axioms reject_corrupted_closure_c4_depth_5
