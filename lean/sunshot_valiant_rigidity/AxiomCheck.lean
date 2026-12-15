/-
  AxiomCheck.lean
  Pure-kernel axiom audit for Sunshot 3 (`lean/sunshot_valiant_rigidity/`):
  verifies exact F_2 Gaussian-elimination rank, checkRigidityUB_sound,
  full-rank n=16 circulant witnesses, invalid-decomposition rejection,
  and Valiant's finite DAG depth-halving rigidity theorem.
-/

import RigidityF2
import ValiantDepthCut

-- 1. F_2 Gaussian Rank, Sparsity & Rigidity Checker Soundness
#print axioms SunshotRigidity.rowsLinIndep_le_cols
#print axioms SunshotRigidity.gaussRank_sound
#print axioms SunshotRigidity.gaussRank_le_of_factor
#print axioms SunshotRigidity.bitGaussRank_eq_gaussRank
#print axioms SunshotRigidity.checkRigidityUB_sound

-- 2. Pure-Kernel n=16 Full-Rank Circulant Witnesses & Invalid-Decomp Rejection
#print axioms SunshotRigidity.circulant16_wf
#print axioms SunshotRigidity.circulant16_bitGaussRank
#print axioms SunshotRigidity.circulant16_full_rank
#print axioms SunshotRigidity.circulant16_not_rank_15
#print axioms SunshotRigidity.circulant16_nnz
#print axioms SunshotRigidity.circulant16_rigidity_ub
#print axioms SunshotRigidity.circulant16_rigidity_ub_r4
#print axioms SunshotRigidity.invalid_decomp_rejected

-- 3. Valiant (1977) Finite DAG Depth-Halving & Matrix-Rigidity Reduction
#print axioms SunshotRigidity.evalDag_linear
#print axioms SunshotRigidity.dagMatrix_nnz_le
#print axioms SunshotRigidity.cut_diff_hasRankLe
#print axioms SunshotRigidity.valiant_depth_cut_rigidity
#print axioms SunshotRigidity.projBits_strict_mono
#print axioms SunshotRigidity.valiant_bit_partition
#print axioms SunshotRigidity.cut_buckets_halve_depth
#print axioms SunshotRigidity.exists_small_t_buckets
#print axioms SunshotRigidity.valiant_msb_depth_cut
#print axioms SunshotRigidity.valiant_dag_depth_halving_rigidity
#print axioms SunshotRigidity.valiant_dag_depth_halving_rigidity_pow
#print axioms SunshotRigidity.rigidity_implies_dag_size_lb
