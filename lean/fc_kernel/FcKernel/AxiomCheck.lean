import FcKernel

/-!
# End-to-End Axiom Audit (`#print axioms`) for the Entire `FcKernel` Library

Every theorem below MUST depend ONLY on a subset of Lean 4's three standard axioms:
`{propext, Classical.choice, Quot.sound}` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

-- Core FC Kernel Soundness Rules & Amplification Metatheorems
#print axioms FcKernel.master_wire_count_lb
#print axioms FcKernel.pin1_rule
#print axioms FcKernel.split2_rule
#print axioms FcKernel.ess_rule
#print axioms FcKernel.non_ro_rule
#print axioms FcKernel.f1_pair_nn_rule
#print axioms FcKernel.f1_pair_cn_rule
#print axioms FcKernel.f1_pair_nc_rule
#print axioms FcKernel.f1_pair_cc_rule
#print axioms FcKernel.first_gate_rule
#print axioms FcKernel.lemma_P1_clause
#print axioms FcKernel.lemma_P1_K2
#print axioms FcKernel.lemma_P2_general
#print axioms FcKernel.lemma_P3
#print axioms FcKernel.lemma_P4
#print axioms FcKernel.lemma_P4_both
#print axioms FcKernel.protectedFn_monUB
#print axioms FcKernel.coverFn_monUB_of_matching
#print axioms FcKernel.theorem_5_hybrid
#print axioms FcKernel.theorem_5_amplification
#print axioms FcKernel.theorem_5B_amplification
#print axioms FcKernel.firstGate_km10_sound
#print axioms FcKernel.firstGate_km11_sound
#print axioms FcKernel.firstGate_km13_sound
#print axioms FcKernel.first_gate_ext_rule
#print axioms FcKernel.dag_descent_gate0_step
#print axioms FcKernel.dag_descent_fg_rule

-- Milestone 2 Landmark Polyhedra & Regression Tests (21 certs)
#print axioms FcKernel.Landmarks.B_K4_plus_eq_13
#print axioms FcKernel.Landmarks.B_K23_plus_eq_14
#print axioms FcKernel.Landmarks.B_W4_plus_eq_18
#print axioms FcKernel.Landmarks.B_Prism_plus_eq_20
#print axioms FcKernel.Landmarks.B_K33_plus_eq_20
#print axioms FcKernel.Landmarks.B_K5_plus_eq_22
#print axioms FcKernel.Landmarks.B_Q3_minus_e_plus_eq_25
#print axioms FcKernel.Landmarks.B_Q3_plus_eq_27
#print axioms FcKernel.Landmarks.B_COVER_Q3_ge_18
#print axioms FcKernel.Landmarks.B_COVER_Q3_skew_ge_14
#print axioms FcKernel.Landmarks.B_COVER_Q3_anti_ge_14
#print axioms FcKernel.Landmarks.f1_pair_cc_guard_regression_ub4
#print axioms FcKernel.Landmarks.f1_pair_cc_guard_regression_not_lb5
#print axioms FcKernel.Landmarks.f1_pair_cc_guard_regression_guard_fails

-- Phase 3 Compact Landmark Polyhedra (12 certs, up to 21 variables)
#print axioms FcKernel.LandmarksPhase3.B_W5_plus_eq_22
#print axioms FcKernel.LandmarksPhase3.B_M8_plus_eq_27
#print axioms FcKernel.LandmarksPhase3.B_Grid3x3_plus_eq_28

-- Crown Jewel: Bare COVER(Q_3) = 19 & All 256 Partially-Protected 3-Cubes (3,056-step cert)
#print axioms FcKernel.Q3Cover19.B_COVER_Q3_eq_19
#print axioms FcKernel.Q3Cover19.partialProtectedFn_fcLB_of_cover
#print axioms FcKernel.Q3Cover19.partialProtectedFn_monUB_of_matching
#print axioms FcKernel.Q3Cover19.B_Q3_partial_exact
#print axioms FcKernel.Q3Cover19.B_Q3_plus_eq_27_direct

-- Part B Infinite Graph Families: Theorems 1, 3, 4 & Lemmas 4A, 4B, 4C
#print axioms FcKernel.theorem_1_star_attach
#print axioms FcKernel.theorem_1_star_attach_exact
#print axioms FcKernel.pathGraph_exact
#print axioms FcKernel.theorem_3_delta_le_2
#print axioms FcKernel.lemma_4A_even_cycle_pin
#print axioms FcKernel.lemma_4B_even_cycle_pendant
#print axioms FcKernel.lemma_4C_zero_slack_dag_cycle
#print axioms FcKernel.theorem_4_single_hub_unicyclic
#print axioms FcKernel.theorem_4_rooted_tree
