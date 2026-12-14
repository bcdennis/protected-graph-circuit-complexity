import FcKernel.PriorCerts
import FcKernel.LandmarksBatch3
import FcKernel.P4_W6
import FcKernel.P4_Petersen

/-!
# Phase 4 Complete Axiom Audit (`#print axioms`)

Every headline theorem across Milestones 1, 2, 3A, and 3B MUST depend ONLY on a subset of
`{propext, Classical.choice, Quot.sound}` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

-- Milestone 1: Prior-Track (`r34-circuit-bounds`) & Batch 3 Bonus Certificates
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

-- Milestone 2: Compact Theorem 5B Polyhedra (`Octahedron^+ = 26`, `K_{3,4}^+ = 27`, `K_{2,4}^+ = 19`)
#print axioms FcKernel.LandmarksBatch3.B_Octahedron_plus_eq_26
#print axioms FcKernel.LandmarksBatch3.B_K34_plus_eq_27
#print axioms FcKernel.LandmarksBatch3.B_K24_plus_eq_19

-- Milestone 3A: 6-Wheel (`W_6^+ = 27`, 19 vars, Hybrid Thm 5/5B, 83,524 steps)
#print axioms FcKernel.P4_W6.B_W6_plus_eq_27

-- Milestone 3B: Petersen Graph (`Petersen^+ = 34`, 25 vars, 37-node DAG, 88,465 steps)
#print axioms FcKernel.P4_Petersen.B_Petersen_plus_eq_34
