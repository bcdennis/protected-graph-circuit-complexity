/-
  AxiomCheck.lean
  Pure-kernel axiom audit for Galaxy Shot 2 (`lean/galaxy_vp_vnp/`):
  verifies Grenet det(L) = perm_m, checkDetRep_sound, wrong-representation
  rejection, Mignon-Ressayre Hessian-rank lower bound (`mignon_ressayre_hessian_lb`),
  dc(perm_2) = 2, dc(perm_3) <= 7, and 8 <= dc(perm_4) <= 15.
-/

import DetPerm
import HessianLB

-- 1. Polynomial Identity Checker, Universal Grenet Theorem & Wrong-Rep Rejection
#print axioms GalaxyVpVnp.checkDetRep_sound
#print axioms GalaxyVpVnp.grenet_det_eq_perm
#print axioms GalaxyVpVnp.grenetRep_isDetRep
#print axioms GalaxyVpVnp.dc_perm_le_grenet
#print axioms GalaxyVpVnp.dc_perm_2_le_2
#print axioms GalaxyVpVnp.perm2_checkDetRep_5
#print axioms GalaxyVpVnp.dc_perm_2_le_2_via_checker
#print axioms GalaxyVpVnp.dc_perm_3_le_7
#print axioms GalaxyVpVnp.grenet3_checkDetRep_5
#print axioms GalaxyVpVnp.dc_perm_4_le_15
#print axioms GalaxyVpVnp.wrong_det_rep_perm2_rejected
#print axioms GalaxyVpVnp.wrong_det_rep_perm3_rejected

-- 2. Mignon-Ressayre Hessian-Rank Lower Bound & Exact/Window Bounds
#print axioms GalaxyVpVnp.isDetRep_hessian
#print axioms GalaxyVpVnp.gaussian_diagonalize
#print axioms GalaxyVpVnp.hessianDet_factors_through_2n
#print axioms GalaxyVpVnp.pigeonhole_fp_kernel
#print axioms GalaxyVpVnp.mignon_ressayre_basepoint_nondeg
#print axioms GalaxyVpVnp.mignon_ressayre_hessian_lb
#print axioms GalaxyVpVnp.mignon_ressayre_hessian_lb_ceil
#print axioms GalaxyVpVnp.dc_perm_2_ge_2
#print axioms GalaxyVpVnp.dc_perm_2_eq_2
#print axioms GalaxyVpVnp.dc_perm_2_eq_2_p5
#print axioms GalaxyVpVnp.dc_perm_3_ge_5
#print axioms GalaxyVpVnp.dc_perm_3_bounds
#print axioms GalaxyVpVnp.dc_perm_3_bounds_p5
#print axioms GalaxyVpVnp.dc_perm_4_ge_8
#print axioms GalaxyVpVnp.dc_perm_4_bounds
#print axioms GalaxyVpVnp.dc_perm_4_bounds_p5
#print axioms GalaxyVpVnp.dc_perm_4_bounds_p7
#print axioms GalaxyVpVnp.dc_perm_4_bounds_p101
