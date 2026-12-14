import FcKernel.Rounds34Theorems
import FcKernel.Round5Theorems

/-!
# Phase 5 Unified Pure-Kernel Axiom Audit (53 New Headline Theorems)
Confirms every Round-3, Round-4, and Round-5 theorem depends ONLY on subsets of
`{propext, Classical.choice, Quot.sound}`: ZERO `sorryAx`, ZERO `Lean.ofReduceBool`.
-/

-- Rounds 3 & 4 (26 theorems)
#print axioms FcKernel.fanout1_cascade_threshold_lb
#print axioms FcKernel.fanout1_cascade_threshold_fcLB
#print axioms FcKernel.fanout1_cascade_threshold_tight
#print axioms FcKernel.semantic_2r_cascade_lb
#print axioms FcKernel.semantic_2r_cascade_fcLB
#print axioms FcKernel.monotone_cnf_jnc_iff
#print axioms FcKernel.f1_xess_pair_lb
#print axioms FcKernel.f1_xess_pair_fcLB
#print axioms FcKernel.bare_cycle_C4_eq_3
#print axioms FcKernel.bare_cycle_even_exact
#print axioms FcKernel.bare_cycle_exact
#print axioms FcKernel.bare_path_3_eq_1
#print axioms FcKernel.bare_path_4_eq_1
#print axioms FcKernel.bare_path_exact
#print axioms FcKernel.bare_path_formula_eq_ubMatch_minus_2
#print axioms FcKernel.bare_path_6_eq_4
#print axioms FcKernel.base_e2_collapse_ge_n_plus_2
#print axioms FcKernel.universal_attach_P2_exact
#print axioms FcKernel.universal_attach_P3_lb
#print axioms FcKernel.universal_attach_P4_exact
#print axioms FcKernel.universal_attach_C4_prot_lb
#print axioms FcKernel.universal_bridge_C4_exact
#print axioms FcKernel.attachBridgeC4Graph_nu
#print axioms FcKernel.attachBridgeC4Graph_ubMatch
#print axioms FcKernel.universal_bridge_C4_graph_exact
#print axioms FcKernel.bridge_C4_star_separation

-- Round 5 (27 theorems)
#print axioms FcKernel.bare_spider_exact
#print axioms FcKernel.bareSpiderGraph_matching_ub
#print axioms FcKernel.bare_radius2_tree_exact
#print axioms FcKernel.bare_delta2_b2_fanout1_bound
#print axioms FcKernel.bare_delta2_b2_lb
#print axioms FcKernel.bare_delta2_b2_ge_edges_of_ne_c4
#print axioms FcKernel.bare_delta2_b2_ratio_gt_half
#print axioms FcKernel.clique_corona_exact
#print axioms FcKernel.c4_unique_connected_delta2_read_once
#print axioms FcKernel.c4_unique_connected_delta2_b2
#print axioms FcKernel.prism_mobius_parity_twist_dichotomy
#print axioms FcKernel.prism_odd_bicritical
#print axioms FcKernel.mobius_even_bicritical
#print axioms FcKernel.prism_even_bipartite_obstructed
#print axioms FcKernel.mobius_odd_bipartite_obstructed
#print axioms FcKernel.mon_or_unit_pivot_sound
#print axioms FcKernel.cnf_mon_or_unit_pivot_sound
#print axioms FcKernel.f1_semantic_cascade_rule
#print axioms FcKernel.f1_xess_pair_rule
#print axioms FcKernel.hasJncCNF_sound
#print axioms FcKernel.even_cycle_petal_lb
#print axioms FcKernel.even_cycle_petal_exact
#print axioms FcKernel.K2m_bare_ge_3m_sub_1
#print axioms FcKernel.K25_prot_ge_24
#print axioms FcKernel.book_B5_prot_ge_26
#print axioms FcKernel.K2m_prot_ge_4m_plus_4
#print axioms FcKernel.book_Bm_prot_ge_4m_plus_6
