/-
  FcKernel/Round5Theorems.lean
  Master aggregation module for the Round-3, Round-4, and Round-5 mathematical breakthroughs
  formalized in pure Lean 4.36.0 (`Init`/`Std` only, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `native_decide` / `Lean.ofReduceBool`, `#print axioms` ONLY subsets of
  `{propext, Classical.choice, Quot.sound}`):

  1. **Bare Spider `2/3`-Ratio Separation & Bare Radius-2 Interior Tree Formula** (`FcKernel.R5_BareTrees`):
     - `bare_spider_exact` & `bareSpiderGraph_matching_ub`
     - `bare_radius2_tree_exact`

  2. **Sharp Bare `δ ≥ 2` Ratio Theorems — Including Full-`B_2` (Arbitrary 2-Input Gates incl. XOR/XNOR) Barrier**
     (`FcKernel.R5_BareDelta2B2`):
     - `B2Gate`, `B2Circuit`, `B2LB`
     - `bare_delta2_b2_fanout1_bound`, `bare_delta2_b2_lb`, `bare_delta2_b2_ge_edges_of_ne_c4`,
       `bare_delta2_b2_ratio_gt_half`
     - `clique_corona_exact` (`δ = 1` collapse to ratio `0`)
     - `c4_unique_connected_delta2_read_once` & `c4_unique_connected_delta2_b2` (`C_4` uniqueness)

  3. **Topological Parity Twist Dichotomy** (`FcKernel.R5_ParityTwist`):
     - `prism_mobius_parity_twist_dichotomy`
     - `prism_odd_bicritical`, `mobius_even_bicritical`,
       `prism_even_bipartite_obstructed`, `mobius_odd_bipartite_obstructed`

  4. **Round-5 Monotone Atomic Rule `MON_OR_UNIT_PIVOT` Soundness** (`FcKernel.R5_MonOrUnitPivot`):
     - `mon_or_unit_pivot_sound` (general semantic monotone-circuit soundness)
     - `cnf_mon_or_unit_pivot_sound` (normalized positive monotone CNF soundness)

  5. **Round-4 `2r` Semantic Cascade, Universal Even-Cycle Petals (`+5q - 1`), and Infinite
     `K_{2,m}^+ ≥ 4m + 4` / Book `B_m^+ ≥ 4m + 6` Lower Bounds**
     (`FcKernel.R5_Cascade`, `FcKernel.R5_BaseK25B5`, `FcKernel.R5_PetalsK2mBook`):
     - `f1_semantic_cascade_rule`, `f1_xess_pair_rule`, `hasJncCNF_sound`
     - `even_cycle_petal_lb`, `even_cycle_petal_exact`
     - `K2m_bare_ge_3m_sub_1`, `K25_prot_ge_24`, `book_B5_prot_ge_26`
     - `K2m_prot_ge_4m_plus_4`, `book_Bm_prot_ge_4m_plus_6`
-/

import FcKernel.R5_BareTrees
import FcKernel.R5_BareDelta2B2
import FcKernel.R5_ParityTwist
import FcKernel.R5_MonOrUnitPivot
import FcKernel.R5_Cascade
import FcKernel.R5_BaseK25B5
import FcKernel.R5_PetalsK2mBook
