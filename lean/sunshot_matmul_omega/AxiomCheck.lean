/-
  AxiomCheck.lean
  Pure-kernel axiom audit for Sunshot 2 (`lean/sunshot_matmul_omega/`):
  verifies F_2[eps] border-rank checker soundness, Schonhage <4,1,4>(+)<1,9,1>
  border-rank-17 certification, Strassen rank-7, corrupted-degeneration rejections,
  and finite tensor-power submultiplicativity & Nat tau-bound witnesses.
-/

import BorderRank
import SchonhageFinite
import DiscoveredCerts

-- 1. Border-Rank Degeneration Soundness & Kernel rfl Certifications
#print axioms SunshotOmega.checkDegeneration_sound
#print axioms SunshotOmega.hasBorderRankLe_of_check
#print axioms SunshotOmega.schonhage_414_191_checked
#print axioms SunshotOmega.schonhage_414_191_border_rank_17
#print axioms SunshotOmega.strassen_222_checked
#print axioms SunshotOmega.strassen_222_border_rank_7
#print axioms SunshotOmega.small_schonhage_212_111_checked
#print axioms SunshotOmega.small_schonhage_212_111_border_rank_5

-- 2. Corrupted-Degeneration Rejection Self-Tests
#print axioms SunshotOmega.corrupted_eps_deg_rejected
#print axioms SunshotOmega.corrupted_drop_term_rejected
#print axioms SunshotOmega.corrupted_target_entry_rejected

-- 3. Finite Tensor Powers, Direct Sums & Exact Nat Tau-Bound Witnesses
#print axioms SunshotOmega.borderRank_of_iso
#print axioms SunshotOmega.borderRank_tensorProd_le
#print axioms SunshotOmega.borderRank_tensorPow_le
#print axioms SunshotOmega.borderRank_directSum_le
#print axioms SunshotOmega.matmul_tensorProd_iso
#print axioms SunshotOmega.strassen_matmul_pow_le
#print axioms SunshotOmega.schonhage_414_191_pow_le
#print axioms SunshotOmega.schonhage_square_expanded_border_rank_289
#print axioms SunshotOmega.schonhage_beats_naive_tau_one
#print axioms SunshotOmega.schonhage_tau_lt_85_100
#print axioms SunshotOmega.schonhage_255_beats_strassen
#print axioms SunshotOmega.schonhage_binomial_volume_gt_rank

-- 4. C++20-Discovered F_2[eps] Degenerations Kernel-Certified via checkDegeneration_sound
#print axioms SunshotOmega.strassenTplus3_border_rank_le
#print axioms SunshotOmega.strassenTplus4_border_rank_le
#print axioms SunshotOmega.cw1_border_rank_le
#print axioms SunshotOmega.bini222Partial_border_rank_le
#print axioms SunshotOmega.bini322_border_rank_le
#print axioms SunshotOmega.strassenTplus3_corrupted_rejected
