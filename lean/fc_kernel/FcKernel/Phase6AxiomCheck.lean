import FcKernel.P6_K4T_Cor10A
import FcKernel.P6_Q3SpaceDiag
import FcKernel.P6_Q3FaceDiag
import FcKernel.P6_CubicsAndSmall
import FcKernel.P6_S4Checker
import FcKernel.P6_LratChecker

-- Deliverable 6A-1: Full Corollary 10A (All K_4 * T in pure Lean 4)
#print axioms FcKernel.P6_K4T_Cor10A.B_K4_4w0_x0_ge_24
#print axioms FcKernel.P6_K4T_Cor10A.B_K4_5w0_x0_ge_27
#print axioms FcKernel.P6_K4T_Cor10A.B_K4_4w0_ge_25
#print axioms FcKernel.P6_K4T_Cor10A.B_K4_5w0_ge_28
#print axioms FcKernel.P6_K4T_Cor10A.K4_attachLeaves_ge5
#print axioms FcKernel.P6_K4T_Cor10A.K4_attachLeaves_pin0_all_r
#print axioms FcKernel.P6_K4T_Cor10A.K4_attachLeaves_fcLB_all_r
#print axioms FcKernel.P6_K4T_Cor10A.K4_attachLeaves_exact_all_r
#print axioms FcKernel.P6_K4T_Cor10A.K4_attachLeaves_exact_formula
#print axioms FcKernel.P6_K4T_Cor10A.attachRootedTreeGraph_exact_of_leaves
#print axioms FcKernel.P6_K4T_Cor10A.corollary_10A_K4_tree_exact
#print axioms FcKernel.P6_K4T_Cor10A.corollary_10A_K4_tree_any_vertex_exact

-- Deliverable 6A-2: 17th Exact Protected Polyhedron (Q_3 + space diag)^+ = 29
#print axioms FcKernel.P6_Q3SpaceDiag.B_COVER_Q3_space_diag_ge_19
#print axioms FcKernel.P6_Q3SpaceDiag.B_Q3_space_diag_plus_ge_29
#print axioms FcKernel.P6_Q3SpaceDiag.B_Q3_space_diag_plus_monUB_29
#print axioms FcKernel.P6_Q3SpaceDiag.B_Q3_space_diag_plus_eq_29

-- Deliverable 6B: 18th/Final Exact Protected Polyhedron (Q_3 + face diag)^+ = 29
#print axioms FcKernel.P6_Q3FaceDiag.B_COVER_Q3_face_diag_ge_20
#print axioms FcKernel.P6_Q3FaceDiag.B_Q3_face_diag_plus_ge_29
#print axioms FcKernel.P6_Q3FaceDiag.B_mon_Q3_face_diag_plus_ge_29
#print axioms FcKernel.P6_Q3FaceDiag.B_Q3_face_diag_plus_monUB_29
#print axioms FcKernel.P6_Q3FaceDiag.B_Q3_face_diag_plus_eq_29

-- Deliverable 6C-1: All 8/8 Connected Cubics n <= 8 (MON) + Bare FC Small Certs
#print axioms FcKernel.P6Cubics.B_mon_K33_eq_14
#print axioms FcKernel.P6Cubics.B_mon_Prism3_eq_14
#print axioms FcKernel.P6Cubics.B_mon_Wagner_M8_eq_19
#print axioms FcKernel.P6Cubics.B_mon_Cubic8_T1_eq_19
#print axioms FcKernel.P6Cubics.B_mon_Cubic8_T2_eq_19
#print axioms FcKernel.P6Cubics.B_mon_Cubic8_TwoDiam_eq_19
#print axioms FcKernel.P6Cubics.B_Two_C4_bridge_eq_11
#print axioms FcKernel.P6Cubics.B_Diamond_eq_7
#print axioms FcKernel.P6Cubics.B_K4_bare_eq_9
#print axioms FcKernel.P6Cubics.all_8_connected_cubics_n_le_8_mon_exact
#print axioms FcKernel.P6Cubics.lb_C6_bare_fc_7
#print axioms FcKernel.P6Cubics.lb_K4_bare_fc_8
#print axioms FcKernel.P6Cubics.lb_K23_bare_fc_8
#print axioms FcKernel.P6Cubics.lb_F3_bare_fc_9

-- Deliverable 6C-2: Proven-Sound Pure Lean 4 Checker for 50 <= C(S_4) <= 56
#print axioms FcKernel.P6S4Checker.checkS4FcStep_sound
#print axioms FcKernel.P6S4Checker.checkS4FcCert_sound
#print axioms FcKernel.P6S4Checker.checkS4MonStep_sound
#print axioms FcKernel.P6S4Checker.checkS4MonCert_sound
#print axioms FcKernel.P6S4Checker.s4_counted_not_ge_50_of_checked_certs
#print axioms FcKernel.P6S4Checker.sampleDiamondFcCert_checked
#print axioms FcKernel.P6S4Checker.sampleK4MonCert_checked
#print axioms FcKernel.P6S4Checker.sampleRoCompFcCert_checked
#print axioms FcKernel.P6S4Checker.sampleForgedFcCert_rejected

-- Deliverable 6C-3: Proven-Sound Pure Lean 4 RUP/LRAT Checker + Circuit-Encoding Bridge
#print axioms FcKernel.P6Lrat.checkLrat_sound
#print axioms FcKernel.P6Lrat.circuit_encoding_unsat_implies_fcLB
#print axioms FcKernel.P6Lrat.circuit_encoding_unsat_implies_monLB
#print axioms FcKernel.P6Lrat.circuit_encoding_unsat_implies_lb
#print axioms FcKernel.P6Lrat.orbit_lrat_unsat_implies_fcLB
#print axioms FcKernel.P6Lrat.orbit_lrat_unsat_implies_monLB
#print axioms FcKernel.P6Lrat.php32_lrat_checked
#print axioms FcKernel.P6Lrat.php32_unsat
