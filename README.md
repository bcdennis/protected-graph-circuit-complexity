# Exact Circuit Complexity of Graph Edge-Cover Functions

Exact Boolean circuit lower and upper bounds for protected and bare graph edge-cover functions (`f_G`), addressing Colin N. Kupitz's [ladder-doubling](https://kupitzc.github.io/proofs/ladder-doubling.html) and R34 problems.

- **Bases:** $B$ = free-complement De Morgan (`AND`/`OR`, free `NOT`), $C$ = counted `AND`/`OR`/`NOT`, $B_{\mathrm{mon}}$ = monotone `AND`/`OR`, $B_2$ = all 16 binary gates (incl. `XOR`/`XNOR`).
- **Matching bound:** $\Phi(G) = 2|E| + |V| - 1 - \nu(G)$ for protected graphs $G^+$ ($S = V$); $\mathrm{UB}_{\mathrm{match}}(G) = 2|E| - 1 - \nu(G)$ for bare graphs ($S = \emptyset$).
- **Lean 4 standard:** Pure Lean 4.36.0 (`Init`/`Std` only, zero Mathlib), **616 axiom-clean headline theorems**, `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.

---

## Theorems Solved

### Infinite Graph Families (Exact $B = C = B_{\mathrm{mon}}$ unless noted)

| Theorem / Family | Formula / Result | Basis | Verification | Proof |
|---|---|---|---|---|
| **All-$k$ Kupitz Ladders** ($k \ge 1$) | $B(F_k) = 7k - 5$, $B(P_k) = 7k - 2$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`AllKLadders.lean`](lean/fc_ladder/FcLadder/AllKLadders.lean) |
| **Universal Star-Attachment** ($r \ge 1$) | $B(G_r^+) = B(T_0^+) + 3r + 2$; $B(G_r^+|_{x_u=0}) = B(T_0^+) + 3r + 1$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`StarAttach.lean`](lean/fc_kernel/FcKernel/StarAttach.lean) |
| **All Protected Forests & Trees** | $B(T^+) = \Phi(T) = 2|E| + |V| - 1 - \nu(T)$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Forests.lean`](lean/fc_ladder/FcLadder/Forests.lean) |
| **All Protected $\Delta \le 2$ Graphs** | $B(G^+) = \Phi(G)$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Theorem3.lean`](lean/fc_kernel/FcKernel/Theorem3.lean) |
| **All Single-Hub Unicyclic $C_m \cdot T$** | $B((C_m \cdot T)^+) = \Phi(C_m \cdot T)$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Theorem4.lean`](lean/fc_kernel/FcKernel/Theorem4.lean) |
| **All Protected Unicyclic & Pseudoforests** | $B(G^+) = \Phi(G)$ (every component has $|E_C| \le |V_C|$) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Theorem8.lean`](lean/fc_kernel/FcKernel/Theorem8.lean) |
| **All Protected Roses & Barbells** | $B(G^+) = \Phi(G)$ for $C_{m_1}\cdots C_{m_k} \cdot T$ and $C_m - e^* - C_n$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Theorem9.lean`](lean/fc_kernel/FcKernel/Theorem9.lean) |
| **Pinned Forest Conjunction** | $B(h \land f_{T^+}|_{x_S=0}) = \beta(h) + \Phi(T) - |S|$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Theorem7.lean`](lean/fc_kernel/FcKernel/Theorem7.lean) |
| **$d \ge 3$ Hub Multi-Leaf Stability** | $\forall r \ge 4d - 6$: $B(H_r^+) = \Phi(H_r)$, $B(H_r^+|_{x_u=0}) = \Phi(H_r) - 1$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Theorem10.lean`](lean/fc_kernel/FcKernel/Theorem10.lean) |
| **All $K_4 \cdot T$** (any rooted tree $T$ at any vertex of $K_4$) | $B((K_4 \cdot T)^+) = \Phi(K_4 \cdot T)$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** *(v1.2.0)* | [`P6_K4T_Cor10A.lean`](lean/fc_kernel/FcKernel/P6_K4T_Cor10A.lean) |
| **All Bare Cycles $C_n$** ($n \ge 3$) | $B(C_4) = 3 < 5$; $B(C_n) = \lceil 3n/2 \rceil - 1$ ($n=3, n \ge 5$) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`R34_CyclesPaths.lean`](lean/fc_kernel/FcKernel/R34_CyclesPaths.lean) |
| **All Bare Paths $P_n$** ($n \ge 3$) | $B(P_3)=B(P_4)=1$; $B(P_n) = \lfloor 3(n-3)/2 \rfloor$ ($n \ge 5$) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`R34_CyclesPaths.lean`](lean/fc_kernel/FcKernel/R34_CyclesPaths.lean) |
| **Universal Even-Cycle Petals** ($q \ge 2$) | $B((G + C_{2q})^+) = B(G^+) + 5q - 1$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`R5_PetalsK2mBook.lean`](lean/fc_kernel/FcKernel/R5_PetalsK2mBook.lean) |
| **Infinite $K_{2,m}^+$ & Books $B_m^+$** ($m \ge 5$) | $B(K_{2,m}^+) \ge 4m + 4$; $B(B_m^+) \ge 4m + 6$ ($K_{2,5}^+=24, B_5^+=26$) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`R5_PetalsK2mBook.lean`](lean/fc_kernel/FcKernel/R5_PetalsK2mBook.lean) |
| **Bridge-$C_4$ $\Omega(|V|)$ Separation** | $B(H_m^+) = 7m < 8m = \mathrm{UB}_{\mathrm{match}}$ (ratio $7/8$) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`R34_UniversalZoo.lean`](lean/fc_kernel/FcKernel/R34_UniversalZoo.lean) |
| **Bare Spiders & Radius-2 Trees** | $B(S_{2^m}) = 2m - 1 < 3m - 1$ (ratio $2/3$); exact radius-2 formula | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`R5_BareTrees.lean`](lean/fc_kernel/FcKernel/R5_BareTrees.lean) |
| **Bare $\delta \ge 2$ Universal $> 1/2$ Barrier** | $B_{B_2}(G) \ge 2|E| - 1 - |F_1|$ & $\mathrm{UB}_{\mathrm{match}}(G) < 2 B_{B_2}(G)$ | **Full $B_2$** (`XOR`) | ✅ **Lean 4** | [`R5_BareDelta2B2.lean`](lean/fc_kernel/FcKernel/R5_BareDelta2B2.lean) |
| **$C_4$ Read-Once Uniqueness & $\delta=1 \to 0$** | Connected $\delta \ge 2$: read-once $\iff G \cong C_4$; $B(K_n \circ K_1) = n - 1$ | $B, B_{\mathrm{mon}}, B_2$ | ✅ **Lean 4** | [`R5_BareDelta2B2.lean`](lean/fc_kernel/FcKernel/R5_BareDelta2B2.lean) |
| **Topological Parity Twist Dichotomy** | Bicriticality vs. bipartite obstruction for all Prisms $Y_k$ & Möbius $M_k$ | Graph theory | ✅ **Lean 4** | [`R5_ParityTwist.lean`](lean/fc_kernel/FcKernel/R5_ParityTwist.lean) |
| **Double-Pendant Parity UBs** ($m \ge 1$) | $B_{\mathrm{mon}}(D_{\mathrm{same}}(2m)) \le 14m$, $B_{\mathrm{mon}}(D_{\mathrm{opp}}(2m+1)) \le 14m + 7$ | $B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |

### General Circuit Lower-Bound Metatheorems & Proven-Sound Checkers

| Theorem / Checker | Statement | Basis | Verification | Proof |
|---|---|---|---|---|
| **Universal Disjoint-`NON_RO` Conjunction** | Disjoint non-RO $f$ ($N$ vars): $B(f \land h) \ge B(h) + N + 1$ | $B$ (arbitrary) | ✅ **Lean 4** | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) |
| **Theorem 6 (Disjoint-$K(F_1)$)** | $B(h \land K(F_1)) = B(h) + 8$; $B(K(F_1)) = 7$ | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) |
| **Exact Fanout-1 Cascade Threshold $F(r)$** | Tight minimum $\|D(\rho_{\mathrm{all}})\| \ge F(r) \in \{2, 3m+1, 3m+3\}$ ($\forall r \ge 1$) | $B$ | ✅ **Lean 4** | [`R34_CascadeThreshold.lean`](lean/fc_kernel/FcKernel/R34_CascadeThreshold.lean) |
| **$2r$ Semantic Cascade + JNC IFF** | Cross-Essentiality + JNC $\implies \|D(\rho_{\mathrm{all}})\| \ge 2r$ ($\forall r \ge 1$) | $B$ | ✅ **Lean 4** | [`R34_SemanticCascade.lean`](lean/fc_kernel/FcKernel/R34_SemanticCascade.lean) |
| **Global $E=2$ Formula-Collapse** | $n \ge 5$ vars, all $2n$ cofactors $(n-1)$-ess $\implies B(f) \ge n + 2$ | $B$ | ✅ **Lean 4** | [`R34_E2Collapse.lean`](lean/fc_kernel/FcKernel/R34_E2Collapse.lean) |
| **Amplification Metatheorems 5 / 5B / Hybrid** | $+1$ and $+2$ slack amplification from `COVER(G)` + edge/vertex deletions | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Graph.lean`](lean/fc_kernel/FcKernel/Graph.lean) |
| **Rules A/B/C (`km=10..14`) & `DAG_DESCENT_FG`** | Finite-DAG topological descent & zero-slack first-gate kills | $B$ | ✅ **Lean 4** | [`Q3Cover19Rules.lean`](lean/fc_kernel/FcKernel/Q3Cover19Rules.lean), [`DagDescent.lean`](lean/fc_kernel/FcKernel/DagDescent.lean) |
| **Monotone 5-Gate Dichotomy & `MON_OR_UNIT_PIVOT`** | Soundness of both monotone 5-gate rules | $B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean), [`R5_MonOrUnitPivot.lean`](lean/fc_kernel/FcKernel/R5_MonOrUnitPivot.lean) |
| **Kupitz 1-NOT Isolation & Counted-NOT Assembly** | $C(\neg f) \ge \min(B_{\mathrm{mon}}(f) + 1, B(f) + 2)$ | $C$ | ✅ **Lean 4** | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |
| **Compositional Direct-Sum Potential $P(A)$** | Disjoint core additivity (`mode=10` & `mode=2` `+ SPLIT_POL`) | $B$ | ✅ **Lean 4** | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |
| **Proven-Sound `S_4` Certificate Checker** | `checkS4FcCert_sound`, `checkS4MonCert_sound`, `s4_counted_not_ge_50_of_checked_certs` | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`P6_S4Checker.lean`](lean/fc_kernel/FcKernel/P6_S4Checker.lean), [`P6_CheckS4Main.lean`](lean/fc_kernel/P6_CheckS4Main.lean) |
| **Proven-Sound RUP/LRAT Checker & Circuit Bridge** | `checkLrat_sound`, `circuit_encoding_unsat_implies_lb`, `orbit_lrat_unsat_implies_*` | $B, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`P6_LratChecker.lean`](lean/fc_kernel/FcKernel/P6_LratChecker.lean) |

### Proof Complexity & Meta-Complexity (`MCSP`)

| Theorem / Artifact | Statement / Result | System / Basis | Verification | Proof |
|---|---|---|---|---|
| **Ben-Sasson–Wigderson (2001) Width-Size** | Exact `Nat` bound: $(2N - d)^r \cdot \mathrm{fatCount}(\Pi, d) < (2N)^r \implies \mathrm{minResWidth}(F) \le \max(k, d) + r$ (`bsw_width_size_nat`, `bsw_exp_size_lower_bound`) | Resolution | ✅ **Lean 4** | [`BswWidthSize.lean`](lean/universe_p_vs_np_mcsp/BswWidthSize.lean) |
| **Atserias–Dalmau (2008) Pebble Width Game** | `DuplicatorWins F w → minResWidthGt F w` (`atserias_dalmau_width_game`) | Resolution | ✅ **Lean 4** | [`WidthGame.lean`](lean/universe_p_vs_np_mcsp/WidthGame.lean) |
| **3-Regular Tseitin Expander Exp Resolution LB** | Connected 3-regular $G$ with subcritical expansion $c$: $\mathrm{width} > c$ & $(2|E|)^r \le (2|E|-d)^r |\Pi|$ (`tseitin_expander_exp_res_lb`) | Resolution | ✅ **Lean 4** | [`WidthGame.lean`](lean/universe_p_vs_np_mcsp/WidthGame.lean) |
| **Petersen Graph Tseitin Instantiation** | 10v, 15e, 3-regular, expansion $> 4 \implies \mathrm{minResWidth} \ge 5$, $30 \le 27 \cdot \mathrm{fatCount}(\Pi, 3)$ (`petersen_tseitin_width_lb`, `petersen_tseitin_res_lb`) | Resolution | ✅ **Lean 4** | [`WidthGame.lean`](lean/universe_p_vs_np_mcsp/WidthGame.lean) |
| **Fast $O(1)$ Array-Backed LRAT Verifier** | `checkLratFast_sound` + 6 kernel invalid-proof rejection tests (`4` Res + `2` LRAT) | RUP / LRAT | ✅ **Lean 4** | [`LratChecker.lean`](lean/universe_p_vs_np_mcsp/LratChecker.lean), [`CheckLratMain.lean`](lean/universe_p_vs_np_mcsp/CheckLratMain.lean) |
| **`MCSP(n=4, s)` Proof-Complexity Lab** | 17 canonical NPN-4 classes ($C_{B_2} \in \{2..7\}$, incl. 3 max $C_{B_2}=7$): **61/61 UNSAT** (`264,183` LRAT steps, `9,192,209` hints, max $W=71$ on `Th3_4` at $s=6$), **17/17 SAT** witnesses, **3/3** forged-proof rejections | Full $B_2$ / LRAT | ✅ **Lean 4 Proven-Sound Binary** (`check_lrat_cert`, `1.66s`) | [`mcsp_proof_lab.py`](lean/universe_p_vs_np_mcsp/mcsp_proof_lab.py), [`mcsp_proof_results.json`](lean/universe_p_vs_np_mcsp/mcsp_proof_results.json) |
| **RH / De Bruijn–Newman Winding Verifier** | Exact dyadic interval arithmetic + 4-half-plane covering-space lift (`checkWindingLoop_sound`, `checkWindingLoop_nonzero_detected`, 7 `rfl` tests); 128-bit MPFR Polymath-15 tail audit ($t_0 \in [0.18, 0.22]$) + **12/12** zero-free rectangles (`1,344` boxes, $\mathrm{Re}(z) \in [0, 60]$) verified & **2/2** zero-enclosing loops rejected (`winding = +1`) | Discrete Topology / MPFR | ✅ **Lean 4** + **Proven-Sound Binary** (`check_winding_cert`) | [`WindingCert.lean`](lean/galaxy_rh_newman/WindingCert.lean), [`optimize_newman_tail.cpp`](lean/galaxy_rh_newman/optimize_newman_tail.cpp), [`newman_results.json`](lean/galaxy_rh_newman/newman_results.json) |
| **VP vs VNP: Grenet & Mignon–Ressayre LB** | Universal Grenet `det(L)=perm_m` (`dc(perm_m) <= 2^m - 1`), `checkDetRep_sound` + wrong-rep rejection, `Dual2` Hessian LB `m^2 <= 2n` (`dc(perm_2)=2`, `5 <= dc(perm_3) <= 7`, `8 <= dc(perm_4) <= 15`); `19.3B` `14x14` pencil search & exact $S_1 \dots S_{16}$ GCT Kronecker vs plethysm profiler | Algebraic Complexity ($\mathbb{F}_p$) | ✅ **Lean 4** + **C++20 Search/GCT** | [`DetPerm.lean`](lean/galaxy_vp_vnp/DetPerm.lean), [`HessianLB.lean`](lean/galaxy_vp_vnp/HessianLB.lean), [`search_perm4_gct.cpp`](lean/galaxy_vp_vnp/search_perm4_gct.cpp), [`vp_vnp_results.json`](lean/galaxy_vp_vnp/vp_vnp_results.json) |
| **Valiant DAG Depth-Halving & $\mathbb{F}_2$ Rigidity** | Exact $\mathbb{F}_2$ Gaussian rank, `checkRigidityUB_sound`, full-rank $16\times 16$ circulant witnesses (`r=8 → 16`, `r=4 → 32`), `valiant_dag_depth_halving_rigidity`, `rigidity_implies_dag_size_lb`; exact $n=8$ (`417,199` subspaces) & $n \le 32$ 8-family profiles | $\mathbb{F}_2$-Linear DAGs | ✅ **Lean 4** + **C++20 Exact/Falsifier** | [`RigidityF2.lean`](lean/sunshot_valiant_rigidity/RigidityF2.lean), [`ValiantDepthCut.lean`](lean/sunshot_valiant_rigidity/ValiantDepthCut.lean), [`search_rigidity_f2.cpp`](lean/sunshot_valiant_rigidity/search_rigidity_f2.cpp), [`rigidity_results.json`](lean/sunshot_valiant_rigidity/rigidity_results.json) |
| **Frankl Union-Closed Entropy Framework** | Pure rational binary entropy brackets, Gilmer–AHS–CL–Sawin–Pebody reduction (`frankl_1d_rational_3819`, `checkFranklBound_sound`, `no_valid_cert_ge_half`, `no_valid_2way_cert_ge_0382`, 4 invalid-bound rejections); `5,923,399` UC families ($n \le 12$, `0` CE $< 0.500$) + Witsenhausen vs 3-state Chernoff tail obstruction | Combinatorics / Info Theory | ✅ **Lean 4** + **C++20 Optimizer** | [`UnionEntropy.lean`](lean/sunshot_frankl/UnionEntropy.lean), [`CouplingCert.lean`](lean/sunshot_frankl/CouplingCert.lean), [`search_frankl_couplings.cpp`](lean/sunshot_frankl/search_frankl_couplings.cpp), [`frankl_results.json`](lean/sunshot_frankl/frankl_results.json) |
| **MatMul $\omega$ Border Rank & Schönhage $\tau$** | Exact $\mathbb{F}_2[\varepsilon]$ border-rank degenerations (`checkDegeneration_sound`, Strassen 7 & Schönhage $\langle 4,1,4\rangle \oplus \langle 1,9,1\rangle$ border rank 17 by `rfl`, 4 corrupted rejections, `borderRank_tensorPow_le`, `schonhage_tau_lt_85_100`); C++20 discoveries kernel-certified in Lean 4 (`Strassen_Tplus_3` $r=4, h=1$ beating `CW_2` across $k=1..4$, `Strassen_Tplus_4`, `CW_1`, Bini $\langle 3,2,2\rangle$ $r=10$) + $k \le 4$ laser benchmarks (`CW_5`: `2.372925`) | Bilinear Tensors ($\mathbb{F}_2[\varepsilon]$) | ✅ **Lean 4** + **C++20 Laser Search** | [`BorderRank.lean`](lean/sunshot_matmul_omega/BorderRank.lean), [`SchonhageFinite.lean`](lean/sunshot_matmul_omega/SchonhageFinite.lean), [`DiscoveredCerts.lean`](lean/sunshot_matmul_omega/DiscoveredCerts.lean), [`omega_results.json`](lean/sunshot_matmul_omega/omega_results.json) |
| **Exact $\mathbb{F}_2$ MatMul Rank (`2x2 = 7`, `3x3 <= 23`)** | Exact `checkMatmulScheme_sound`/`complete`, Strassen 7 & Laderman 23 by `rfl`, 3 wrong-scheme rejections, and elementary pure-Lean proof of **`R_{F_2}(2,2,2) = 7`** (`matmul_rank_2x2_exact`); `2.95B` Kauers–Moosbauer flips & `22.35M` plus-transitions mapping `61,966` distinct `GL(3,2)^3 ⋊ S_3` rank-23 schemes | Bilinear Tensors ($\mathbb{F}_2$) | ✅ **Lean 4** + **C++20 Flip Graph** | [`MatmulF2.lean`](lean/moonshot_matmul_rank/MatmulF2.lean), [`StrassenExact.lean`](lean/moonshot_matmul_rank/StrassenExact.lean), [`flip_graph_3x3.cpp`](lean/moonshot_matmul_rank/flip_graph_3x3.cpp), [`matmul_3x3_results.json`](lean/moonshot_matmul_rank/matmul_3x3_results.json) |
| **AES & PRESENT S-Box Multiplicative Complexity** | **Breakthrough: `MC(AES S-Box) <= 29`** (`aes_mc_le_29`, depth `5`, 3 ANDs below Boyar–Peralta 32) & **`MC_depth4(AES) <= 30`** (`aes_mc_le_30_depth4`, depth `4`, 4 ANDs below BP 34) via 5-AND symplectic `GF(2^2)` dual-mult mod Stage-1; plus Boyar–Peralta `<= 32`, `MC(AES) >= 8`, exact **`MC(PRESENT) = 4`**, `mc_multi_ea_invariant`, `mc_ge_nonlin_dim`, and 2 wrong-circuit rejections against verbatim NIST FIPS-197 | Multi-Output XAG (`AND`/`XOR`) | ✅ **Lean 4 (`rfl`)** + **C++20 Symplectic Rewriter** | [`MultiXag.lean`](lean/moonshot_aes_mc/MultiXag.lean), [`AesSbox.lean`](lean/moonshot_aes_mc/AesSbox.lean), [`search_aes_mc.cpp`](lean/moonshot_aes_mc/search_aes_mc.cpp), [`aes_mc_results.json`](lean/moonshot_aes_mc/aes_mc_results.json) |
| **Exact 3-Bit Reversible NCT Synthesis (`40,320` Perms)** | Verified Lehmer bijection $S_8 \leftrightarrow \mathrm{Fin}\ 40320$, 12 NCT generator involutions, $S_3$ wire invariance, `checkNct3Table_sound`; native `check_nct3_table` verifies all `40,320` permutations (`483,840` edges, max `8`, `0` discrepancies vs Shende et al. 2003) in `0.44s` & rejects `7/7` perturbations | Reversible `NCT` (`NOT`/`CNOT`/`Toffoli`) | ✅ **Lean 4** + **Proven-Sound Binary** (`check_nct3_table`) | [`Nct3.lean`](lean/ood_nct3/Nct3.lean), [`Nct3Checker.lean`](lean/ood_nct3/Nct3Checker.lean), [`nct3_calibration.json`](lean/ood_nct3/nct3_calibration.json) |
| **Closed-Loop Janus–Lean Discovery Engine** | 4-stage pipeline (`janus_find_mechanisms` → falsifier → sym-DAG compressor → Lean 4 gate): **7/7** holdout theorems admitted (`House H_5=14`, `Dart=14`, `Kite=14`, `C_5∪_e C_3=16` at **`4,585×` DAG compression**; exact `R(3,3)=6`, `S(2)=4`, `S(3)>=13`), **3/3** historical defect regressions caught in `0.84 ms` (`1,731×` vs ablation), `0` false admissions | $B, C, B_{\mathrm{mon}}$ & Ramsey/Schur | ✅ **Lean 4** + **Automated Holdout Suite** | [`run_loop.py`](discovery_engine/run_loop.py), [`GateKernel.lean`](discovery_engine/lean_gate/GateKernel.lean), [`eval_report.json`](discovery_engine/eval_report.json) |
| **Native LRAT Combinatorics (`R(3,4)=9`, `S(3)=13`, `W(3;3)=27`)** | `FcKernel.P7_LratFast` $O(1)$ `ClauseStore` (`checkLratFast_sound`, `check_lrat_cert` at **`13.08M` hints/s**); exact CNF soundness + kernel `rfl` lower bounds (`K_8`, `{1..13}`, `{1..26}`) + native LRAT UNSAT proofs (`K_9`, `N=14`, `N=27`) & `4/4` negative LRAT rejections | RUP / LRAT | ✅ **Lean 4** + **Proven-Sound Binary** (`check_lrat_cert`) | [`P7_LratFast.lean`](lean/fc_kernel/FcKernel/P7_LratFast.lean), [`CombEncodings.lean`](lean/ood_lrat_comb/CombEncodings.lean), [`lrat_bench.json`](lean/ood_lrat_comb/lrat_bench.json) |
| **Monotone Duality & Benaloh–Leichter Secret Sharing (`166` 4-Party)** | Exact De Morgan duality (`monLB_dual_iff`, `monFormulaLB_dual_iff`), `monFormula_leaves_ge_monCircuit_plus_one` + lifted dual ladder/`Q_3`/`Petersen` bounds; Benaloh–Leichter over $\mathrm{Fin}\ q$ (`correct`, `share_count`, combinatorial perfect `privacy` via explicit bijection); **all 166 4-party monotone formula bounds exact by `rfl`** (`C_4=4`, `P_4=5`, `Diamond=6`, `K_4=8`) + 5 negative rejections | $B_{\mathrm{mon}}$ / Secret Sharing | ✅ **Lean 4 (`rfl`)** | [`MonDuality.lean`](lean/ood_secret_sharing/MonDuality.lean), [`BenalohLeichter.lean`](lean/ood_secret_sharing/BenalohLeichter.lean), [`Access4Exact.lean`](lean/ood_secret_sharing/Access4Exact.lean) |
| **Full-$B_2$ Gate Elimination & Rational LP Potentials (`>= 3n`)** | Constructive `blum_fghk_3n_lower_bound` ($3n - 4s_0$ for affine dispersers), `checkB2Potential_sound`, Farkas `checkDualObstruction_sound`, exact FGHK `259/86` primal+dual optimality, 5 negative `rfl` rejections; native `check_b2_potential` verifies 5 exact primal=dual LP certs (`3/1`, `259/86`, modeled `52/17`, `28/9`, `16/5` across `215` branches) & rejects invalid cert | Full $B_2$ (`XOR`/`AND`) | ✅ **Lean 4** + **Proven-Sound Binary** (`check_b2_potential`) | [`B2Potential.lean`](lean/moonshot_b2_3_1n/B2Potential.lean), [`Baseline3n.lean`](lean/moonshot_b2_3_1n/Baseline3n.lean), [`b2_frontier_results.json`](lean/moonshot_b2_3_1n/b2_frontier_results.json) |
| **Exact 4-Var XAG Multiplicative Complexity (`65,536` Functions)** | `mc_ea_invariant`, general-$n$ Schnorr ANF bound `mc_ge_anf_deg_sub_one`, Pfaffian `mc_bent4_ge_2`, all 8 canonical `EA(4)` classes exact in kernel, `checkEa4Table_sound`; native `check_ea4_table` certifies all `2,048` nonlinear witnesses (`65,536` total: `MC=0:32, 1:1120, 2:31616, 3:32768`, max `3`) in `33.4ms` & rejects `3/3` perturbations | XAG (`AND`/`XOR`) | ✅ **Lean 4** + **Proven-Sound Binary** (`check_ea4_table`) | [`Xag.lean`](lean/ood_xag_mc/Xag.lean), [`Ea4Exact.lean`](lean/ood_xag_mc/Ea4Exact.lean), [`Ea4Table.lean`](lean/ood_xag_mc/Ea4Table.lean), [`ea4_results.json`](lean/ood_xag_mc/ea4_results.json) |
| **Exact 4-Input AIG Complexity (`222` NPN-4 Classes / `65,536` Functions)** | `aig_npn_invariant`, `canonNpn4_count_222`, pure-kernel `rfl` `AigUB` across all `222` classes (`all_222_aig_ub_certified`, `parity4_aig_ub_9`), sound SAT+DAG symmetry-breaking bridge (`aig_lrat_certifies_lb`, `aig_lrat_g0_certifies_lb`, `aig_lrat_g0_g1_certifies_lb`), in-kernel `c000f_aig_exact_1_kernel`; native `check_aig_lrat` verifies **680/680** UNSAT LRAT proofs (`59.38M` steps, `3.92B` hints, `0` failed; hist `0:2..9:37 [Parity-4], 10:4`) & rejects `2/2` forgeries | AIG (`AND`/`NOT` DAG) | ✅ **Lean 4 (`rfl`)** + **Proven-Sound Binary** (`check_aig_lrat`) | [`Aig4.lean`](lean/ood_aig_npn4/Aig4.lean), [`AigSatBridge.lean`](lean/ood_aig_npn4/AigSatBridge.lean), [`npn4_results.json`](lean/ood_aig_npn4/npn4_results.json) |

### Exact Polyhedra, Cubes, Cubics & R34 Benchmarks

| Graph / Function | Vars | Exact / Bound | Basis | Verification | Proof |
|---|---:|---|---|---|---|
| **All 18 / 18 Exact Protected Polyhedra** (`K_4^+`..`Petersen^+ = 34`, incl. `(Q_3+space diag)^+ = 29` & `(Q_3+face diag)^+ = 29`) | 10–25 | Exact $\Phi(G)$ (`13`..`34`) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** *(v1.1.0 & v1.2.0)* | [`Landmarks.lean`](lean/fc_kernel/FcKernel/Landmarks.lean), [`LandmarksPhase3.lean`](lean/fc_kernel/FcKernel/LandmarksPhase3.lean), [`LandmarksBatch3.lean`](lean/fc_kernel/FcKernel/LandmarksBatch3.lean), [`P4_W6.lean`](lean/fc_kernel/FcKernel/P4_W6.lean), [`P4_Petersen.lean`](lean/fc_kernel/FcKernel/P4_Petersen.lean), [`P6_Q3SpaceDiag.lean`](lean/fc_kernel/FcKernel/P6_Q3SpaceDiag.lean), [`P6_Q3FaceDiag.lean`](lean/fc_kernel/FcKernel/P6_Q3FaceDiag.lean) |
| **Bare $\mathrm{COVER}(Q_3)$ & All 256 Partial 3-Cubes** | 12–20 | **$= 19 + \|S\|$** (`19`..`27`) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **All 8 / 8 Connected Cubic Graphs $n \le 8$** ($K_4, K_{3,3}, \mathrm{Prism}_3, Q_3, M_8$, 3 other 8v cubics) | 6–12 | Exact $\mathrm{UB}_{\mathrm{match}}$ (`9, 14, 14, 19, 19, 19, 19, 19`) | $B_{\mathrm{mon}}$ *(+ $B$ for $K_4, Q_3$)* | ✅ **Lean 4** *(v1.2.0)* | [`P6_CubicsAndSmall.lean`](lean/fc_kernel/FcKernel/P6_CubicsAndSmall.lean), [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **Bare $\mathrm{Diamond}, K_4, C_6, \mathrm{Two\_C4\_bridge}$** | 5–10 | **`7`, `9`, `8`, `11` ($< 13$)** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** *(v1.2.0)* | [`P6_CubicsAndSmall.lean`](lean/fc_kernel/FcKernel/P6_CubicsAndSmall.lean), [`R34_CyclesPaths.lean`](lean/fc_kernel/FcKernel/R34_CyclesPaths.lean) |
| **$\mathrm{COVER}(Q_3) \land \mathrm{COVER}(Q_3)$** | 24 | **$\ge 38$** (UB `39`) | $B$ | ✅ **Lean 4** | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) |
| **$\mathrm{COVER}(Q_4)$ & $S_4$** (unconditional kernel) | 32 | **$B \ge 47$, $C(S_4) \ge 48$** | $B, C$ | ✅ **Lean 4** | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean), [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |
| **4-var 3-SAT $C(S_4)$** (tightest window) | 32 | **$50 \le C(S_4) \le 56$** ($B \ge 48, B_{\mathrm{mon}} \ge 49$) | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4 Proven-Sound Binary** (`check_s4_cert`, `18.4s` on both 253 MB certs) | [`P6_S4Checker.lean`](lean/fc_kernel/FcKernel/P6_S4Checker.lean), [`s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/) |
| **$\mathrm{COVER}(\mathrm{Grid}_{3\times 4})$, $\mathrm{COVER}(\text{5-Prism})$** | 15–17 | **$\ge 25$, $\ge 23$** | $B$ | ✅ **Lean 4** *(v1.1.0)* | [`PriorCerts.lean`](lean/fc_kernel/FcKernel/PriorCerts.lean) |
| **Bare $F_{3,\mathrm{bare}}$, $\mathrm{Book}\ B_3$, $K_{2,3}$** | 6–7 | **$F_3=10$ (FC/MON), $B_3=11$ (MON) / $\ge 10$ (FC), $K_{2,3}=9$** | $B, B_{\mathrm{mon}}$ | 🟡 **Lean 4 Checker Soundness** + **External LRAT Replay** (`15.8M` RUP steps) | [`P6_LratChecker.lean`](lean/fc_kernel/FcKernel/P6_LratChecker.lean), [`r5_q3/`](prior_tracks/r34-rounds-3-to-6/round5/r5_q3/) |

### Open Problems

| Target | Current Bounds | Gap / Blocker |
|---|---|---|
| **$K_6^+$** (21 vars) | $31 \le B(K_6^+) \le 32$ | 1 gate |
| **4-var 3-SAT $C(S_4)$** | $50 \le C(S_4) \le 56$ | $B(\mathrm{COVER}(Q_4)|_{e=1}) \le 42$ vs UB `48` |
| **$\mathrm{COVER}(Q_3) \land \mathrm{COVER}(Q_3)$** | $38 \le B \le 39$ | $B(Q_{3,e0}) \in \{16, 17\}$ |
| **Full $B_2$ (`XOR`/`XNOR`) exact bounds** | $> 1/2$ barrier for $\delta \ge 2$ | Exact protected-graph $B_2$ lower bounds open |
| **General multi-cut-vertex cacti & $3 \times k$ grids ($k \ge 4$)** | $3 \times 3$ exact (`28`) | Open |

---

## Table of Contents

- **[`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md)** — Exact theorem-by-theorem Lean 4 kernel vs. compiled Lean checker vs. external replay ledger.
- **[`lean/fc_ladder/`](lean/fc_ladder/)** — Pure Lean 4.36.0 project: all-$k$ Kupitz ladders, Star-Attachment, all Forests/Trees ([`AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean)).
- **[`lean/fc_kernel/`](lean/fc_kernel/)** — Pure Lean 4.36.0 project: reflective `FC` kernel, Theorems 1–10, full Corollary 10A ($K_4 \cdot T$), all 18/18 exact polyhedra, all 8/8 connected cubics $n \le 8$, `COVER(Q_3)=19`, Rounds 3–5 theorems, proven-sound `S_4` & LRAT checkers, and native `check_s4_cert` binary.
- **[`lean/universe_p_vs_np_mcsp/`](lean/universe_p_vs_np_mcsp/)** — Standalone pure Lean 4.36.0 project: Ben-Sasson–Wigderson width-size theorem, Atserias–Dalmau pebble game, 3-regular Tseitin expander exponential Resolution lower bound + Petersen instantiation, fast $O(1)$ proven-sound `check_lrat_cert` binary, and offline `MCSP(n=4, s)` proof-complexity lab ([`AxiomCheck.lean`](lean/universe_p_vs_np_mcsp/AxiomCheck.lean)).
- **[`lean/galaxy_rh_newman/`](lean/galaxy_rh_newman/)** — Standalone pure Lean 4.36.0 project: exact dyadic interval arithmetic & covering-space quadrant-winding checker (`checkWindingLoop_sound`, native `check_winding_cert`) paired with 128-bit MPFR Polymath-15 De Bruijn–Newman tail audit and verified critical-rectangle certificates ([`AxiomCheck.lean`](lean/galaxy_rh_newman/AxiomCheck.lean)).
- **[`lean/galaxy_vp_vnp/`](lean/galaxy_vp_vnp/)** — Standalone pure Lean 4.36.0 project: universal Grenet `det(L)=perm_m`, `checkDetRep_sound`, Mignon–Ressayre `Dual2` Hessian-rank LB (`dc(perm_2)=2`, `8 <= dc(perm_4) <= 15`), `19.3B`-pencil `perm_4` search, and exact $S_1 \dots S_{16}$ GCT Kronecker vs plethysm profiler ([`AxiomCheck.lean`](lean/galaxy_vp_vnp/AxiomCheck.lean)).
- **[`lean/sunshot_valiant_rigidity/`](lean/sunshot_valiant_rigidity/)** — Standalone pure Lean 4.36.0 project: exact $\mathbb{F}_2$ Gaussian rank, `checkRigidityUB_sound`, Valiant (1977) finite DAG MSB depth-halving rigidity reduction, and exact $n=8$ / $n \le 32$ 8-family rigidity profiles ([`AxiomCheck.lean`](lean/sunshot_valiant_rigidity/AxiomCheck.lean)).
- **[`lean/sunshot_frankl/`](lean/sunshot_frankl/)** — Standalone pure Lean 4.36.0 project: rational binary entropy brackets, Gilmer–AHS–CL–Sawin–Pebody union-closed reduction up to `0.3819`, `checkFranklBound_sound`, impossibility barriers (`no_valid_cert_ge_half`, `no_valid_2way_cert_ge_0382`), and 32-core `k`-way coupling / `5.92M`-family hunt ([`AxiomCheck.lean`](lean/sunshot_frankl/AxiomCheck.lean)).
- **[`lean/sunshot_matmul_omega/`](lean/sunshot_matmul_omega/)** — Standalone pure Lean 4.36.0 project: exact $\mathbb{F}_2[\varepsilon]$ border-rank degenerations, Strassen 7 & Schönhage $\langle 4,1,4\rangle \oplus \langle 1,9,1\rangle$ border rank 17 (`rfl`), `schonhage_tau_lt_85_100`, and 32-core non-$CW_q$ / $k \le 4$ laser benchmark suite ([`AxiomCheck.lean`](lean/sunshot_matmul_omega/AxiomCheck.lean)).
- **[`lean/moonshot_matmul_rank/`](lean/moonshot_matmul_rank/)** — Standalone pure Lean 4.36.0 project: exact $\mathbb{F}_2$ bilinear matrix multiplication rank (`R_{F_2}(2,2,2) = 7`, Laderman `R_{F_2}(3,3,3) <= 23` by `rfl`, 3 wrong-scheme rejections) paired with a `2.95B`-flip Kauers–Moosbauer `3x3` flip-graph searcher ([`AxiomCheck.lean`](lean/moonshot_matmul_rank/AxiomCheck.lean)).
- **[`lean/moonshot_aes_mc/`](lean/moonshot_aes_mc/)** — Standalone pure Lean 4.36.0 project: multi-output XAG EA invariance & nonlinear-span LB, NIST FIPS-197 AES S-Box **`MC(AES) <= 29`** (depth 5) & **`MC_depth4(AES) <= 30`** (depth 4) + Boyar–Peralta 32 & `MC(AES) >= 8`, exact `MC(PRESENT) = 4`, and 32-core symplectic flip-graph rewriter ([`AxiomCheck.lean`](lean/moonshot_aes_mc/AxiomCheck.lean)).
- **[`lean/ood_nct3/`](lean/ood_nct3/)** — Standalone pure Lean 4.36.0 project: verified $S_8$ Lehmer bijection, 12 NCT involutions, $S_3$ wire invariance, `checkNct3Table_sound`, and native `check_nct3_table` certifying all `40,320` 3-bit reversible permutations ([`AxiomCheck.lean`](lean/ood_nct3/AxiomCheck.lean)).
- **[`discovery_engine/`](discovery_engine/)** — Closed-loop Janus–Lean conjecture-to-theorem discovery engine, 10-candidate out-of-sample holdout (`4` bicyclic graphs + `3` defects + `3` Ramsey/Schur), append-only audit ledger, and standalone pure Lean 4.36.0 verification gate ([`AxiomAudit.lean`](discovery_engine/lean_gate/AxiomAudit.lean)).
- **[`lean/ood_lrat_comb/`](lean/ood_lrat_comb/)** — Pure Lean 4.36.0 CNF soundness & `rfl` lower-bound witnesses for `R(3,4)=9`, `S(3)=13`, `W(3;3)=27` paired with `FcKernel.P7_LratFast` native `check_lrat_cert` (`13.08M` hints/s) and offline CDCL+LRAT emitter ([`AxiomCheck.lean`](lean/ood_lrat_comb/AxiomCheck.lean)).
- **[`lean/ood_secret_sharing/`](lean/ood_secret_sharing/)** — Standalone pure Lean 4.36.0 project: monotone De Morgan duality, lifted dual hypergraph formula LBs, Benaloh–Leichter additive secret sharing over $\mathrm{Fin}\ q$ (correctness, exact share count, combinatorial perfect privacy), and all 166 exact 4-party monotone formula bounds by `rfl` ([`AxiomCheck.lean`](lean/ood_secret_sharing/AxiomCheck.lean)).
- **[`lean/moonshot_b2_3_1n/`](lean/moonshot_b2_3_1n/)** — Standalone pure Lean 4.36.0 project: full-$B_2$ affine/quadratic substitution gate elimination, constructive `blum_fghk_3n_lower_bound`, `checkB2Potential_sound` & Farkas `checkDualObstruction_sound`, native `check_b2_potential`, and exact rational Simplex LP explorer ([`AxiomCheck.lean`](lean/moonshot_b2_3_1n/AxiomCheck.lean)).
- **[`lean/ood_xag_mc/`](lean/ood_xag_mc/)** — Standalone pure Lean 4.36.0 project: XAG EA invariance, general-$n$ Schnorr ANF bound `mc_ge_anf_deg_sub_one`, all 8 exact `EA(4)` classes, `checkEa4Table_sound`, and native `check_ea4_table` certifying exact `MC` for all `65,536` 4-var Boolean functions ([`AxiomCheck.lean`](lean/ood_xag_mc/AxiomCheck.lean)).
- **[`lean/ood_aig_npn4/`](lean/ood_aig_npn4/)** — Standalone pure Lean 4.36.0 project: 768-element `Npn4` invariance, pure-kernel `rfl` `AigUB` across all `222` NPN-4 classes, sound $s$-gate AIG DAG SAT + 5-rule symmetry-breaking LRAT bridge, and native `check_aig_lrat` certifying all `680/680` UNSAT LRAT proofs across `65,536` 4-input functions ([`AxiomCheck.lean`](lean/ood_aig_npn4/AxiomCheck.lean)).
- **[`docs/`](docs/)** — Self-contained mathematical writeups and adversarial audit report ([`AUDIT_REPORT.md`](docs/AUDIT_REPORT.md)).
- **[`verifiers/`](verifiers/)** — Zero-dependency Python 3 verifiers, C++ proof exporters, and 314.8B-circuit falsification suite ([`fp_hunter.cpp`](verifiers/audit/fp_hunter.cpp)).
- **[`prior_tracks/`](prior_tracks/)** — Consolidated standalone suites:
  - [`r34-circuit-bounds/`](prior_tracks/r34-circuit-bounds/) — `50 <= C(S_4) <= 56`, matching UB & parity, universal rung extension, `verify_all.sh`.
  - [`ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) — `S(10)..S(20)` provers/verifiers and 48 ROBDD witnesses (`k = 10..21`).
  - [`r34-rounds-3-to-6/`](prior_tracks/r34-rounds-3-to-6/) — LCF kernels, v3/v4/v5 JSONL certs, MON/FC LRAT emitters & verifiers, bare $\delta \ge 2$ ratio theorems.

---

## Quick Verification

### Lean 4.36.0 Core & Proven-Sound `S_4` Checker (Offline, Zero Mathlib)
```bash
lake --dir lean/fc_ladder build
lake --dir lean/fc_ladder env lean lean/fc_ladder/AxiomCheck.lean

lake --dir lean/fc_kernel build
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/AxiomCheck.lean
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean

# Build & run the formally proven-sound native Lean 4 S_4 certificate checker (~18s on both 253 MB certs):
lake --dir lean/fc_kernel build check_s4_cert
lake --dir lean/fc_kernel exe check_s4_cert cert_s4_fc48.jsonl cert_s4_mon49.jsonl

# Proof Complexity & MCSP(n=4, s) Lab (BSW, Atserias-Dalmau, Tseitin, Petersen, check_lrat_cert):
lake --dir lean/universe_p_vs_np_mcsp build
lake --dir lean/universe_p_vs_np_mcsp env lean lean/universe_p_vs_np_mcsp/AxiomCheck.lean
python3 lean/universe_p_vs_np_mcsp/mcsp_proof_lab.py

# RH / De Bruijn-Newman Discrete Winding Verifier & MPFR Boundary Certificates:
lake --dir lean/galaxy_rh_newman build check_winding_cert AxiomCheck
lake --dir lean/galaxy_rh_newman env lean lean/galaxy_rh_newman/AxiomCheck.lean
lean/galaxy_rh_newman/.lake/build/bin/check_winding_cert lean/galaxy_rh_newman/certs/zero_free_rects.wloop

# VP vs VNP (Grenet det(L)=perm_m, Mignon-Ressayre Hessian LB):
lake --dir lean/galaxy_vp_vnp build
lake --dir lean/galaxy_vp_vnp env lean lean/galaxy_vp_vnp/AxiomCheck.lean

# Valiant DAG Depth-Halving & F_2 Matrix Rigidity:
lake --dir lean/sunshot_valiant_rigidity build
lake --dir lean/sunshot_valiant_rigidity env lean lean/sunshot_valiant_rigidity/AxiomCheck.lean

# Frankl Union-Closed Entropy Framework & Coupling Certificates:
lake --dir lean/sunshot_frankl build
lake --dir lean/sunshot_frankl env lean lean/sunshot_frankl/AxiomCheck.lean

# Matrix Multiplication Omega Border Rank & Schonhage Tau:
lake --dir lean/sunshot_matmul_omega build
lake --dir lean/sunshot_matmul_omega env lean lean/sunshot_matmul_omega/AxiomCheck.lean

# Exact F_2 MatMul Bilinear Rank (R(2,2,2)=7, Laderman 23):
lake --dir lean/moonshot_matmul_rank build
lake --dir lean/moonshot_matmul_rank env lean lean/moonshot_matmul_rank/AxiomCheck.lean

# AES S-Box Multiplicative Complexity (MC(AES)<=29, depth-4<=30, PRESENT=4):
lake --dir lean/moonshot_aes_mc build
lake --dir lean/moonshot_aes_mc env lean lean/moonshot_aes_mc/AxiomCheck.lean

# Exact 3-Bit Reversible NCT Synthesis (all 40,320 permutations):
lake --dir lean/ood_nct3 build check_nct3_table
lake --dir lean/ood_nct3 env lean lean/ood_nct3/AxiomCheck.lean
lake --dir lean/ood_nct3 exe check_nct3_table lean/ood_nct3/nct3_dist_table.txt

# Closed-Loop Janus-Lean Discovery Engine Holdout Suite:
python3 discovery_engine/run_loop.py --suite discovery_engine/holdout_eval.json --out discovery_engine/eval_report.json

# Native LRAT Combinatorics (R(3,4)=9, S(3)=13, W(3;3)=27):
(cd lean/fc_kernel && lake build check_lrat_cert && lake exe check_lrat_cert --self-test)
(cd lean/ood_lrat_comb && lake build && lake env lean AxiomCheck.lean)

# Monotone Duality, Benaloh-Leichter Secret Sharing & All 166 4-Party Access Structures:
(cd lean/ood_secret_sharing && lake build && lake env lean AxiomCheck.lean)

# Full-B_2 Gate Elimination (>= 3n) & Rational LP Potential Checker:
(cd lean/moonshot_b2_3_1n && lake build check_b2_potential && lake env lean AxiomCheck.lean && lake exe check_b2_potential --self-test)

# Exact 4-Variable XAG Multiplicative Complexity (all 65,536 functions):
(cd lean/ood_xag_mc && lake build check_ea4_table && lake env lean AxiomCheck.lean && lake exe check_ea4_table ea4_witness_table.txt)

# Exact 4-Input AIG Complexity (all 222 NPN-4 classes / 65,536 functions):
(cd lean/ood_aig_npn4 && lake build && lake env lean AxiomCheck.lean && lake exe check_aig_lrat --self-test)
```

### Optional Large Pure-Kernel Lean Certs (`v1.1.0` & `v1.2.0` Releases)
Download `lean-p4-generated-certs.tar.gz` (33 MB, [`v1.1.0`](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.1.0)) and `lean-p6-generated-certs.tar.gz` ([`v1.2.0`](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.2.0)):
```bash
gh release download v1.1.0 -p lean-p4-generated-certs.tar.gz -D /tmp
gh release download v1.2.0 -p lean-p6-generated-certs.tar.gz -D /tmp
tar -xzf /tmp/lean-p4-generated-certs.tar.gz -C lean/fc_kernel/
tar -xzf /tmp/lean-p6-generated-certs.tar.gz -C lean/fc_kernel/
lake --dir lean/fc_kernel build FcKernel.P4_AxiomCheck FcKernel.P6_K4T_Cor10A FcKernel.P6_Q3SpaceDiag FcKernel.P6_Q3FaceDiag FcKernel.P6_CubicsAndSmall
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/Phase6AxiomCheck.lean
```

### Standalone Python Verifiers
```bash
python3 verifiers/milestone2/verify_fc_kernel.py
python3 verifiers/cover_q3_19/verify_q3_19_kernel.py
(cd prior_tracks/r34-circuit-bounds && bash verify_all.sh)
(cd prior_tracks/r34-rounds-3-to-6/round3 && bash verify_round3_all.sh)
(cd prior_tracks/r34-rounds-3-to-6/round4 && bash verify_round4_all.sh)
(cd prior_tracks/r34-rounds-3-to-6/round5 && bash r5_audit/verify_round5_all.sh --skip-lrat)
```
*(Raw Batch 1–3 `.cert` archives for `verify_all_climber_certs.py` / `verify_batch3.py` are on [Release `v1.0.0`](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.0.0).)*

---

## Licenses

[MIT License](LICENSE) for root, `lean/`, `docs/`, `verifiers/`, `prior_tracks/ladder-doubling-s10-s20-certs/`, `r34-s4-50-certs`, and `prior_tracks/r34-rounds-3-to-6/`. [Apache-2.0](prior_tracks/r34-circuit-bounds/LICENSE) for `prior_tracks/r34-circuit-bounds/`.
