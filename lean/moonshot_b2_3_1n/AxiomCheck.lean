import B2Potential
import Baseline3n

/-!
# AxiomCheck: Mechanical Axiom Audit for Every Headline Theorem in `B2Potential` and `Baseline3n`

All printed axiom sets MUST be strictly contained in `{propext, Classical.choice, Quot.sound}`
(no extra axioms or compiler-trust hooks).
-/

-- B2Potential headline theorems
#print axioms B2Potential.allB2Ops_complete
#print axioms B2Potential.b2Op_partition
#print axioms B2Potential.andType_killL
#print axioms B2Potential.andType_killR
#print axioms B2Potential.xorType_kill_affine
#print axioms B2Potential.applySubstCircuit_eval
#print axioms B2Potential.applySubstCircuit_const_elim
#print axioms B2Potential.applySubstCircuit_affine1_elim
#print axioms B2Potential.pruneDeadGates_eval
#print axioms B2Potential.RatQ.reduce_eqv
#print axioms B2Potential.checkB2Potential_sound
#print axioms B2Potential.checkB2Potential_sound_cleared
#print axioms B2Potential.checkB2Potential_sound_natBound
#print axioms B2Potential.checkDualObstruction_sound
#print axioms B2Potential.checkDualObstruction_no_better
#print axioms B2Potential.negTest_bad_amortized_drop
#print axioms B2Potential.negTest_negative_weight
#print axioms B2Potential.negTest_zero_deltaN
#print axioms B2Potential.negTest_missing_cover_tag
#print axioms B2Potential.negTest_bad_dual_obstruction

-- Baseline3n headline theorems
#print axioms Baseline3n.baseline_3n_verified
#print axioms Baseline3n.baseline_3n_dual_verified
#print axioms Baseline3n.baseline_3n_no_better
#print axioms Baseline3n.demenkov_kulikov_4n_verified
#print axioms Baseline3n.fghk_259_86_verified
#print axioms Baseline3n.fghk_259_86_dual_verified
#print axioms Baseline3n.fghk_259_86_no_better
#print axioms Baseline3n.disperser_not_aff
#print axioms Baseline3n.blum_fghk_3n_lower_bound
#print axioms Baseline3n.top_xor_affine_subst_eliminates
#print axioms Baseline3n.top_const_subst_eliminates
