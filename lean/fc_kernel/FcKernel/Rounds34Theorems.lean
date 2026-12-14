import FcKernel.R34_CascadeThreshold
import FcKernel.R34_CascadeTight
import FcKernel.R34_SemanticCascade
import FcKernel.R34_CyclesPaths
import FcKernel.R34_E2Collapse
import FcKernel.R34_UniversalZoo

/-!
# Round-3 & Round-4 Breakthrough Theorems (`FcKernel.Rounds34Theorems`)

Umbrella module importing the complete pure-Lean 4.36.0 (`Init`/`Std` only,
zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`) formalization
of the Round-3 and Round-4 mathematical breakthroughs:

1. **Exact Universal Fanout-1 Cascade Threshold `F(r)` (Round 3 Result 1):**
   - `FcKernel.R34_CascadeThreshold`: `fanout1CascadeF`, `fanout1_cascade_threshold_lb`,
     `fanout1_cascade_threshold_fcLB`.
   - `FcKernel.R34_CascadeTight`: `cascadeTightCircuit`, `fanout1_cascade_threshold_tight`.

2. **The `2r` Semantic Fanout-1 Cascade Theorem (Round 4 Theorem 1 + Props 1a & 1b):**
   - `FcKernel.R34_SemanticCascade`: `HasJNC`, `semantic_2r_cascade_lb`,
     `semantic_2r_cascade_fcLB`, `monotone_cnf_jnc_iff`, `f1_xess_pair_lb`,
     `f1_xess_pair_fcLB`.

3. **Complete Exact Classification of All Bare Cycles `C_n` & Bare Paths `P_n^{bare}` (Round 3 Result 2):**
   - `FcKernel.R34_CyclesPaths`: `bare_cycle_C4_eq_3`, `bare_cycle_even_exact`,
     `bare_cycle_exact`, `bare_path_3_eq_1`, `bare_path_4_eq_1`, `bare_path_exact`,
     `bare_path_formula_eq_ubMatch_minus_2`, `bare_path_6_eq_4`.

4. **Global Excess-Fanout `E = 2` Formula-Collapse / Pigeonhole (`BASE_E2_COLLAPSE`, Round 3 Result 6):**
   - `FcKernel.R34_E2Collapse`: `base_e2_collapse_ge_n_plus_2`.

5. **Universal Attachment Zoo & Universal Bridge-`C_4` `Ω(|V|)` Separation (Round 3 Results 3 & 4):**
   - `FcKernel.R34_UniversalZoo`: `universal_attach_P2_exact` (`+5`),
     `universal_attach_P3_lb` (`≥ +7`), `universal_attach_P4_exact` (`+10`),
     `universal_attach_C4_prot_lb` (`≥ +9`), `universal_bridge_C4_exact` (`+7`),
     `attachBridgeC4Graph_nu` (`+2`), `attachBridgeC4Graph_ubMatch` (`+8`),
     `universal_bridge_C4_graph_exact` (`+7`), `bridge_C4_star_separation` (`7m < 8m`).
-/
