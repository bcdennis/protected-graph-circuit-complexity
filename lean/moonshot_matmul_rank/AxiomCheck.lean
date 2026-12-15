import MatmulF2
import StrassenExact

/-!
# Axiom Audit for `moonshot_matmul_rank`

Verifies that every headline theorem in `MatmulF2` and `StrassenExact` depends
strictly on standard Lean 4 axioms (`{propext, Classical.choice, Quot.sound}`),
with zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

#print axioms MatmulF2.tensorMatchesMatmul_iff_computesMatmul
#print axioms MatmulF2.checkMatmulScheme_iff_computesMatmul
#print axioms MatmulF2.checkMatmulScheme_sound
#print axioms MatmulF2.checkMatmulScheme_complete
#print axioms MatmulF2.strassen2x2_check
#print axioms MatmulF2.strassen2x2_computes
#print axioms MatmulF2.matmul_rank_2x2_le_7
#print axioms MatmulF2.laderman3x3_check
#print axioms MatmulF2.laderman3x3_computes
#print axioms MatmulF2.matmul_rank_3x3_le_23
#print axioms MatmulF2.strassen2x2Corrupted_rejected
#print axioms MatmulF2.strassen2x2Corrupted_not_computes
#print axioms MatmulF2.strassen2x2Truncated6_rejected
#print axioms MatmulF2.strassen2x2Truncated6_not_computes
#print axioms MatmulF2.laderman3x3Truncated22_rejected
#print axioms MatmulF2.laderman3x3Truncated22_not_computes
#print axioms StrassenExact.matmul_scheme_2x2_ge_7
#print axioms StrassenExact.matmul_rank_2x2_ge_7
#print axioms StrassenExact.matmul_rank_2x2_exact
