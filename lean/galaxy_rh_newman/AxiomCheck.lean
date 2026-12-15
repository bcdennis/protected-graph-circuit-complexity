/-
  AxiomCheck.lean
  Pure-kernel axiom audit for Galaxy Shot 1 (`lean/galaxy_rh_newman/`):
  verifies exact dyadic interval arithmetic, discrete 4-half-plane covering-space
  winding soundness (`checkWindingLoop_sound`), non-zero winding detection,
  and pure-kernel positive/negative self-tests.
-/

import WindingCert

-- 1. Exact Dyadic & DyadicInterval Arithmetic Soundness
#print axioms GalaxyRhNewman.Dyadic.le_refl
#print axioms GalaxyRhNewman.Dyadic.le_trans
#print axioms GalaxyRhNewman.Dyadic.add_le_add
#print axioms GalaxyRhNewman.Dyadic.mul_le_mul
#print axioms GalaxyRhNewman.DyadicInterval.contains_add
#print axioms GalaxyRhNewman.DyadicInterval.contains_sub
#print axioms GalaxyRhNewman.DyadicInterval.contains_neg
#print axioms GalaxyRhNewman.DyadicInterval.contains_mul

-- 2. Discrete Covering-Space Winding Checker & Soundness
#print axioms GalaxyRhNewman.sectorOfBox_avoidsZero
#print axioms GalaxyRhNewman.sheetLift_unique
#print axioms GalaxyRhNewman.quarterTurnSum_mod_4_eq_zero
#print axioms GalaxyRhNewman.computeWinding_sound
#print axioms GalaxyRhNewman.checkWindingLoop_sound
#print axioms GalaxyRhNewman.checkWindingLoop_nonzero_detected
#print axioms GalaxyRhNewman.checkWindingLoop_none_rejected

-- 3. Pure-Kernel Positive & Zero-Enclosing / Invalid Loop Self-Tests
#print axioms GalaxyRhNewman.sample_zero_free_loop_verified
#print axioms GalaxyRhNewman.zero_enclosing_loop_winding_one
#print axioms GalaxyRhNewman.zero_enclosing_loop_rejected
#print axioms GalaxyRhNewman.cw_zero_enclosing_loop_winding_neg_one
#print axioms GalaxyRhNewman.opposite_jump_loop_rejected
#print axioms GalaxyRhNewman.origin_box_loop_rejected
#print axioms GalaxyRhNewman.malformed_box_loop_rejected
