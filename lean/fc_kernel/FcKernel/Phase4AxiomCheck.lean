import FcKernel.DisjointNonRO
import FcKernel.PriorTrackLemmas
import FcKernel.Theorem7
import FcKernel.Theorem8
import FcKernel.Theorem9
import FcKernel.Theorem10
import FcKernel.PriorCerts
import FcKernel.LandmarksBatch3
import FcKernel.P4_W6
import FcKernel.P4_Petersen

/-!
# Phase 4 Unified Pure-Kernel Axiom Audit (49 New Headline Theorems)
Confirms every Phase 4 theorem depends ONLY on subsets of `{propext, Classical.choice, Quot.sound}`:
ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

-- 1. Universal Disjoint-NON_RO, Theorem 6, COVER(Q_3)^2 >= 38, COVER(Q_4) >= 47 (8)
#print axioms FcKernel.disjoint_ess_conj_lb
#print axioms FcKernel.disjoint_non_ro_conj_lb
#print axioms FcKernel.disjoint_non_ro_cnf_conj_lb
#print axioms FcKernel.theorem_6_disjoint_KF1_exact
#print axioms FcKernel.theorem_6_KF1_exact
#print axioms FcKernel.theorem_6_cover_odd_cycle_exact
#print axioms FcKernel.B_COVER_Q3_conj_Q3_ge_38
#print axioms FcKernel.B_COVER_Q4_ge_47

-- 2. Prior-Track Lemmas: S_4 Monotone 5-Gate, 1-NOT Isolation, P(A) Direct-Sum, Double-Pendant Parity (11)
#print axioms FcKernel.monotone_5gate_dichotomy_op
#print axioms FcKernel.monotone_5gate_dichotomy
#print axioms FcKernel.kupitz_one_not_isolation
#print axioms FcKernel.counted_not_assembly
#print axioms FcKernel.counted_not_S4_ge_50_of_bounds
#print axioms FcKernel.counted_not_S4_ge_48
#print axioms FcKernel.direct_sum_potential_P
#print axioms FcKernel.direct_sum_potential_P_single
#print axioms FcKernel.double_pendant_even_same_ub
#print axioms FcKernel.double_pendant_odd_opp_ub
#print axioms FcKernel.double_pendant_balanced_nu

-- 3. Theorems 7, 8, 9, 10 (15)
#print axioms FcKernel.theorem_7_pinned_forest_conj
#print axioms FcKernel.theorem_7_pinned_forest_conj_beta
#print axioms FcKernel.theorem_7_pinned_forest_exact
#print axioms FcKernel.theorem_7_forest_exact
#print axioms FcKernel.theorem_8_pinned_pseudoforest_exact
#print axioms FcKernel.theorem_8_pseudoforest_exact
#print axioms FcKernel.theorem_8_unicyclic_exact
#print axioms FcKernel.theorem_8_unicyclic_connected_exact
#print axioms FcKernel.theorem_9_rose_tree_exact
#print axioms FcKernel.theorem_9_rose_tree_pin0_exact
#print axioms FcKernel.theorem_9_rose_rooted_tree_exact
#print axioms FcKernel.theorem_9_rose_exact
#print axioms FcKernel.theorem_9_barbell_exact
#print axioms FcKernel.theorem_10_multi_leaf_stability
#print axioms FcKernel.theorem_10_hub_multi_leaf_stability

-- 4. Pure-Kernel Replayed Prior & Batch-3 Polyhedra Certs (15)
#print axioms FcKernel.PriorCerts.universal_theorem_u
#print axioms FcKernel.PriorCerts.B_F3_ge_16
#print axioms FcKernel.PriorCerts.B_F3_eq_16
#print axioms FcKernel.PriorCerts.B_COVER_Q3_ge_18_r34
#print axioms FcKernel.PriorCerts.B_mon_COVER_Q3_ge_18_r34
#print axioms FcKernel.PriorCerts.B_COVER_Grid3x4_ge_25
#print axioms FcKernel.PriorCerts.B_COVER_Prism5_ge_23
#print axioms FcKernel.PriorCerts.B_K4_1w0_x0_ge_15
#print axioms FcKernel.PriorCerts.B_K4_2w0_x0_ge_18
#print axioms FcKernel.PriorCerts.B_K4_3w0_x0_ge_21
#print axioms FcKernel.LandmarksBatch3.B_K24_plus_eq_19
#print axioms FcKernel.LandmarksBatch3.B_Octahedron_plus_eq_26
#print axioms FcKernel.LandmarksBatch3.B_K34_plus_eq_27
#print axioms FcKernel.P4_W6.B_W6_plus_eq_27
#print axioms FcKernel.P4_Petersen.B_Petersen_plus_eq_34
