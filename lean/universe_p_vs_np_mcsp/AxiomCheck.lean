/-
  AxiomCheck.lean
  Unified pure-kernel axiom audit for Universe Shot 1 (`lean/universe_p_vs_np_mcsp/`):
  imports `BswWidthSize`, `WidthGame`, and `LratChecker`, and runs `#print axioms`
  on every headline theorem and kernel-checked positive/negative self-test.

  Expected output: EVERY theorem depends ONLY on a subset of
  `{propext, Classical.choice, Quot.sound}` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
  ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

import BswWidthSize
import WidthGame
import LratChecker

-- 1. Resolution Soundness & Ben-Sasson–Wigderson (2001) Width-Size Theorem
#print axioms UniverseMcsp.resProof_sound
#print axioms UniverseMcsp.bsw_width_size_nat
#print axioms UniverseMcsp.bsw_exp_size_lower_bound
#print axioms UniverseMcsp.checkResProof_sound
#print axioms UniverseMcsp.checkResProof_unsat

-- 2. Kernel-Checked Resolution Positive & Invalid-Proof Rejection Self-Tests
#print axioms UniverseMcsp.sample_res_proof_valid
#print axioms UniverseMcsp.sample_unsat_via_checker
#print axioms UniverseMcsp.invalid_res_proof_rejected
#print axioms UniverseMcsp.invalid_res_proof_missing_pivot_rejected
#print axioms UniverseMcsp.invalid_res_proof_no_empty_rejected
#print axioms UniverseMcsp.invalid_res_proof_forward_ref_rejected

-- 3. Atserias–Dalmau (2008) Pebble Width Game & Parameterized Tseitin Expander LB
#print axioms UniverseMcsp.atserias_dalmau_width_game
#print axioms UniverseMcsp.tseitin_unsat
#print axioms UniverseMcsp.tseitin_expander_duplicator_wins
#print axioms UniverseMcsp.tseitin_expander_width_lb
#print axioms UniverseMcsp.tseitin_expander_exp_res_lb

-- 4. Concrete Petersen Graph Instantiation (10 vertices, 15 edges, 3-regular, width >= 5)
#print axioms UniverseMcsp.petersen_odd_charge
#print axioms UniverseMcsp.petersen_tseitin_unsat
#print axioms UniverseMcsp.petersen_max_deg_3
#print axioms UniverseMcsp.petersen_connected
#print axioms UniverseMcsp.petersen_expansion_4
#print axioms UniverseMcsp.petersen_tseitin_width_lb
#print axioms UniverseMcsp.petersen_tseitin_res_lb

-- 5. Proven-Sound O(1) Array-Backed LRAT/RUP Checker & Invalid-Proof Rejection Self-Tests
#print axioms UniverseMcsp.Lrat.checkLratFast_sound
#print axioms UniverseMcsp.Lrat.php32_lrat_checked
#print axioms UniverseMcsp.Lrat.php32_unsat
#print axioms UniverseMcsp.Lrat.forged_lrat_bad_hint_rejected
#print axioms UniverseMcsp.Lrat.forged_lrat_incomplete_rejected
