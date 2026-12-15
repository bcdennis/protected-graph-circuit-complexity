import Xag
import Ea4Exact
import Ea4Table

/-!
# Axiom Audit for `ood_xag_mc`

Verifies that every headline theorem in `Xag`, `Ea4Exact`, and `Ea4Table` depends ONLY on
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven
placeholders, zero compiler-trust boolean reduction, and zero custom axioms.
-/

-- Core XAG & complexity invariance theorems
#print axioms Xag.mc_ea_invariant
#print axioms Xag.mcExact_ea_invariant
#print axioms Xag.mcExact_unique
#print axioms Xag.mc_ge_anf_deg_sub_one
#print axioms Xag.mc_bent4_ge_2

-- All 8 kernel-certified canonical EA(4) exact MC classes
#print axioms Xag.ea4_class0_exact
#print axioms Xag.ea4_class1_exact
#print axioms Xag.ea4_class2_exact
#print axioms Xag.ea4_class3_exact
#print axioms Xag.ea4_class4_exact
#print axioms Xag.ea4_class5_exact
#print axioms Xag.ea4_class6_exact
#print axioms Xag.ea4_class7_exact
#print axioms Xag.ea4_canon_exact

-- Möbius inversion, 65,536 bijection, and canonical nonlinear decomposition
#print axioms Xag.anfCoeff_involutive
#print axioms Xag.truthTableToFun4_fun4ToTruthTable
#print axioms Xag.fun4ToTruthTable_truthTableToFun4
#print axioms Xag.boolFun4_decomp
#print axioms Xag.mcExact_iff_canonNonlin

-- Table checker soundness and full 65,536 lifting theorems
#print axioms Xag.checkEa4Entry_sound
#print axioms Xag.checkEa4Table_sound
#print axioms Xag.all_65536_mc_of_checked_table
#print axioms Xag.all_65536_tt_mc_of_checked_table

-- Kernel-verified positive sanity and negative perturbed-witness rejections
#print axioms Xag.checkEa4Entry_valid_idx1_true
#print axioms Xag.checkEa4Entry_perturbed_affine_false
#print axioms Xag.checkEa4Entry_perturbed_matrix_false
#print axioms Xag.checkEa4Entry_perturbed_linear_offset_false
#print axioms Xag.checkEa4Entry_bad_class_false
#print axioms Xag.checkEa4Table_empty_false
#print axioms Xag.checkEa4Table_wrong_size_false
