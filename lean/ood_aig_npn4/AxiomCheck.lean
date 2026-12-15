/-
  AxiomCheck.lean
  Standalone pure-Lean 4.36.0 (`Init`/`Std` only) axiom audit & kernel self-check
  for OOD 1 (`ood-aig-npn4-exact-lean4`).

  Verifies:
  1. End-to-end pure-kernel `rfl` certification of live C++-emitted UNSAT LRAT
     certificate `certs/c000f_s0.lrat` (`AigLB (ofMask16 0x000f) 1` and
     `AigExact (ofMask16 0x000f) 1`), simultaneously confirming clause-ID-exact
     agreement between `AigSatBridge.lean` and `solve_aig_npn4.cpp`.
  2. `#print axioms` on EVERY headline theorem and positive/negative self-test across
     `Aig4` and `AigSatBridge` (strictly inside `{propext, Classical.choice, Quot.sound}`).
-/

import Aig4
import AigSatBridge

open OodAigNpn4

/-! ### Live In-Kernel Clause-Count & LRAT Proof Consistency Checks -/

set_option maxRecDepth 8192 in
/-- Exact clause-count match between Lean `aigSatEncoding` and `solve_aig_npn4.cpp` DIMACS CNFs
    (`certs/c000f_s0.cnf`: 91 clauses; `certs/c0003_s1.cnf`: 466 clauses; `certs/c0001_s2.cnf`: 1036 clauses). -/
theorem encoding_clause_counts_match :
    (aigSatEncoding 0x000f 0).length = 91 ∧
    (aigSatEncoding 0x0003 1).length = 466 ∧
    (aigSatEncoding 0x0001 2).length = 1036 :=
  ⟨rfl, rfl, rfl⟩

/-- Live C++-emitted LRAT proof (`certs/c000f_s0.lrat`) verified directly in the Lean kernel! -/
def c000fS0Proof : LratProof := [
  .add 92 [posLit 1] [12, 13, 14, 15, 16, 1],
  .add 93 [] [92, 18, 24, 32, 36, 55, 1]
]

set_option maxRecDepth 8192 in
theorem c000f_aig_lb_1_kernel : AigLB (ofMask16 0x000f) 1 :=
  aig_lrat_certifies_lb (tt := 0x000f) (s := 0) (proof := c000fS0Proof) rfl

theorem c000f_aig_exact_1_kernel : AigExact (ofMask16 0x000f) 1 :=
  ⟨checkAigWitness_sound (c := { gates := [⟨2, 3, true, true⟩], out := .wire 4 false }) rfl,
   c000f_aig_lb_1_kernel⟩

/-! ### Complete `#print axioms` Audit -/

#print axioms OodAigNpn4.aig_npn_invariant
#print axioms OodAigNpn4.canonNpn4_equiv
#print axioms OodAigNpn4.canonNpn4_count_222
#print axioms OodAigNpn4.all_222_aig_ub_certified
#print axioms OodAigNpn4.parity4_aig_ub_9
#print axioms OodAigNpn4.wrong_aig_witness_rejected
#print axioms OodAigNpn4.illformed_aig_witness_rejected
#print axioms OodAigNpn4.checkLratFast_sound
#print axioms OodAigNpn4.php32_lrat_checked
#print axioms OodAigNpn4.forged_lrat_bad_hint_rejected
#print axioms OodAigNpn4.forged_lrat_incomplete_rejected
#print axioms OodAigNpn4.parity4_g0Reps
#print axioms OodAigNpn4.aigSatEncoding_unsat_implies_aigLB
#print axioms OodAigNpn4.aig_lrat_certifies_lb
#print axioms OodAigNpn4.aig_lrat_g0_certifies_lb
#print axioms OodAigNpn4.parity4_aig_lb_9_of_lrat
#print axioms OodAigNpn4.aig_lrat_g0_g1_certifies_lb
#print axioms encoding_clause_counts_match
#print axioms c000f_aig_lb_1_kernel
#print axioms c000f_aig_exact_1_kernel
