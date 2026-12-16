# Exact Circuit Complexity in Pure Lean 4
Authorship 99% Gemini Neon + Janus 1% Human * Not Human Verified

Machine-checked Boolean circuit lower/upper bounds for protected and bare graph edge-cover functions (`f_G`), resolving Colin N. Kupitz's [ladder-doubling](https://kupitzc.github.io/proofs/ladder-doubling.html) problem and extending his R34 bounds, alongside standalone pure-Lean 4 formalizations and exhaustive certifications across complexity theory and finite combinatorics.

- **Bases:** $B$ = free-complement De Morgan (`AND`/`OR`, free `NOT`), $C$ = counted `AND`/`OR`/`NOT`, $B_{\mathrm{mon}}$ = monotone `AND`/`OR`, $B_2$ = all 16 binary gates, `XAG` = counted `AND` + free `XOR`/`NOT`, `AIG` = `{AND, NOT}` DAGs, `NCT` = reversible `{NOT, CNOT, Toffoli}`.
- **Matching bounds:** $\Phi(G) = 2|E| + |V| - 1 - \nu(G)$ for protected $G^+$ ($S = V$); $\mathrm{UB}_{\mathrm{match}}(G) = 2|E| - 1 - \nu(G)$ for bare $G$ ($S = \emptyset$).
- **Trust & Audit Standard:** Pure Lean `4.36.0` (`Init`/`Std` only, zero Mathlib), `0` custom axioms, `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$. Across 20 audit files: **616** `#print axioms` entries (~557 theorems/certifications + ~59 negative checker self-tests; see [`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md)).

---

## 1. New Original Theorems (Open Problems Solved)

### Infinite Graph Edge-Cover Families ($B = C = B_{\mathrm{mon}}$ unless noted; all Lean 4 kernel verified)

| Family | Result | Basis | Lean 4 Proof |
|---|---|---|---|
| **All-$k$ Kupitz Ladders** ($k \ge 1$) | $B(F_k) = 7k - 5$, $B(P_k) = 7k - 2$ | $B, C, B_{\mathrm{mon}}$ | [`AllKLadders.lean`](lean/fc_ladder/FcLadder/AllKLadders.lean) |
| **Universal Star-Attachment** ($r \ge 1$) | $B(G_r^+) = B(T_0^+) + 3r + 2$; $B(G_r^+\vert_{x_u=0}) = B(T_0^+) + 3r + 1$ | $B, C, B_{\mathrm{mon}}$ | [`StarAttach.lean`](lean/fc_kernel/FcKernel/StarAttach.lean) |
| **Protected Forests & Trees** | $B(T^+) = \Phi(T)$ | $B, C, B_{\mathrm{mon}}$ | [`Forests.lean`](lean/fc_ladder/FcLadder/Forests.lean) |
| **Protected $\Delta \le 2$ Graphs** | $B(G^+) = \Phi(G)$ | $B, C, B_{\mathrm{mon}}$ | [`Theorem3.lean`](lean/fc_kernel/FcKernel/Theorem3.lean) |
| **Single-Hub Unicyclic $C_m \cdot T$** | $B((C_m \cdot T)^+) = \Phi(C_m \cdot T)$ | $B, C, B_{\mathrm{mon}}$ | [`Theorem4.lean`](lean/fc_kernel/FcKernel/Theorem4.lean) |
| **Protected Unicyclic & Pseudoforests** | $B(G^+) = \Phi(G)$ (every component has $\lvert E_C\rvert \le \lvert V_C\rvert$) | $B, C, B_{\mathrm{mon}}$ | [`Theorem8.lean`](lean/fc_kernel/FcKernel/Theorem8.lean) |
| **Protected Roses & Barbells** | $B(G^+) = \Phi(G)$ for $C_{m_1}\cdots C_{m_k}\cdot T$ and $C_m - e^* - C_n$ | $B, C, B_{\mathrm{mon}}$ | [`Theorem9.lean`](lean/fc_kernel/FcKernel/Theorem9.lean) |
| **Pinned Forest Conjunction** | $B(h \land f_{T^+}\vert_{x_S=0}) = \beta(h) + \Phi(T) - \lvert S\rvert$ | $B, C, B_{\mathrm{mon}}$ | [`Theorem7.lean`](lean/fc_kernel/FcKernel/Theorem7.lean) |
| **$d \ge 3$ Hub Multi-Leaf Stability** | $\forall r \ge 4d - 6$: $B(H_r^+) = \Phi(H_r)$, $B(H_r^+\vert_{x_u=0}) = \Phi(H_r) - 1$ | $B, C, B_{\mathrm{mon}}$ | [`Theorem10.lean`](lean/fc_kernel/FcKernel/Theorem10.lean) |
| **All $K_4 \cdot T$** *(v1.2.0)* | $B((K_4 \cdot T)^+) = \Phi(K_4 \cdot T)$ for any rooted tree $T$ | $B, C, B_{\mathrm{mon}}$ | [`P6_K4T_Cor10A.lean`](lean/fc_kernel/FcKernel/P6_K4T_Cor10A.lean) |
| **Bare Cycles $C_n$ & Paths $P_n$** | $B(C_4)=3$; $B(C_n)=\lceil 3n/2\rceil-1$; $B(P_n)=\lfloor 3(n-3)/2\rfloor$ ($n\ge 5$) | $B, C, B_{\mathrm{mon}}$ | [`R34_CyclesPaths.lean`](lean/fc_kernel/FcKernel/R34_CyclesPaths.lean) |
| **Even-Cycle Petals** ($q \ge 2$) | $B((G + C_{2q})^+) = B(G^+) + 5q - 1$ | $B, C, B_{\mathrm{mon}}$ | [`R5_PetalsK2mBook.lean`](lean/fc_kernel/FcKernel/R5_PetalsK2mBook.lean) |
| **Infinite $K_{2,m}^+$ & Books $B_m^+$** ($m \ge 5$) | $B(K_{2,m}^+) \ge 4m + 4$; $B(B_m^+) \ge 4m + 6$ ($K_{2,5}^+=24, B_5^+=26$) | $B, C, B_{\mathrm{mon}}$ | [`R5_PetalsK2mBook.lean`](lean/fc_kernel/FcKernel/R5_PetalsK2mBook.lean) |
| **Bridge-$C_4$ $\Omega(\lvert V\rvert)$ Separation** | $B(H_m^+) = 7m < 8m = \mathrm{UB}_{\mathrm{match}}$ (ratio $7/8$) | $B, C, B_{\mathrm{mon}}$ | [`R34_UniversalZoo.lean`](lean/fc_kernel/FcKernel/R34_UniversalZoo.lean) |
| **Bare Spiders & Radius-2 Trees** | $B(S_{2^m}) = 2m - 1 < 3m - 1$ (ratio $2/3$); exact radius-2 formula | $B, C, B_{\mathrm{mon}}$ | [`R5_BareTrees.lean`](lean/fc_kernel/FcKernel/R5_BareTrees.lean) |
| **Bare $\delta \ge 2$ Full-$B_2$ $> 1/2$ Barrier** | $B_{B_2}(G) \ge 2\lvert E\rvert - 1 - \lvert F_1\rvert$ and $\mathrm{UB}_{\mathrm{match}}(G) < 2 B_{B_2}(G)$ | Full $B_2$ | [`R5_BareDelta2B2.lean`](lean/fc_kernel/FcKernel/R5_BareDelta2B2.lean) |
| **$C_4$ Read-Once Uniqueness & $\delta=1 \to 0$** | Connected $\delta \ge 2$: read-once $\iff G \cong C_4$; $B(K_n \circ K_1) = n - 1$ | $B, B_{\mathrm{mon}}, B_2$ | [`R5_BareDelta2B2.lean`](lean/fc_kernel/FcKernel/R5_BareDelta2B2.lean) |
| **Prism / Möbius Parity Twist Dichotomy** | Bicriticality vs. bipartite obstruction for all $Y_k$ and $M_k$ | Graph theory | [`R5_ParityTwist.lean`](lean/fc_kernel/FcKernel/R5_ParityTwist.lean) |
| **Double-Pendant Parity UBs** ($m \ge 1$) | $B_{\mathrm{mon}}(D_{\mathrm{same}}(2m)) \le 14m$; $B_{\mathrm{mon}}(D_{\mathrm{opp}}(2m+1)) \le 14m + 7$ | $B_{\mathrm{mon}}$ | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |

### Exact Polyhedra, Cubes, Cubics, Holdout Bicyclics & `C(S_4)`

| Target | Vars | Result | Verification | Proof |
|---|---:|---|---|---|
| **18 / 18 Protected Polyhedra** (`K_4^+`..`Petersen^+ = 34`, incl. both `Q_3+diag^+ = 29`) | 10–25 | Exact $\Phi(G)$ (`13`..`34`) | Lean 4 kernel *(v1.1.0 / v1.2.0)* | [`Landmarks.lean`](lean/fc_kernel/FcKernel/Landmarks.lean), [`P4_Petersen.lean`](lean/fc_kernel/FcKernel/P4_Petersen.lean), [`P6_Q3SpaceDiag.lean`](lean/fc_kernel/FcKernel/P6_Q3SpaceDiag.lean), [`P6_Q3FaceDiag.lean`](lean/fc_kernel/FcKernel/P6_Q3FaceDiag.lean) |
| **Bare $\mathrm{COVER}(Q_3)$ & All 256 Partial 3-Cubes** | 12–20 | $= 19 + \lvert S\rvert$ (`19`..`27`) | Lean 4 kernel | [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **8 / 8 Connected Cubics $n \le 8$** ($K_4, K_{3,3}, \mathrm{Prism}_3, Q_3, M_8$, + 3) | 6–12 | Exact $\mathrm{UB}_{\mathrm{match}}$ (`9, 14, 14, 19..19`) | Lean 4 kernel *(v1.2.0)* | [`P6_CubicsAndSmall.lean`](lean/fc_kernel/FcKernel/P6_CubicsAndSmall.lean), [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **Bare `Diamond`, `K_4`, `C_6`, `Two_C4_bridge`** | 5–10 | `7`, `9`, `8`, `11` ($< 13$) | Lean 4 kernel *(v1.2.0)* | [`P6_CubicsAndSmall.lean`](lean/fc_kernel/FcKernel/P6_CubicsAndSmall.lean), [`R34_CyclesPaths.lean`](lean/fc_kernel/FcKernel/R34_CyclesPaths.lean) |
| **4 Protected Bicyclic Holdouts** (`House`, `Dart`, `Kite`, `C_5 ∪_e C_3`) | 11–15 | Exact `14`, `14`, `14`, `16` | Lean 4 kernel | [`AxiomAudit.lean`](discovery_engine/lean_gate/AxiomAudit.lean) |
| **$\mathrm{COVER}(Q_3) \land \mathrm{COVER}(Q_3)$**, **$\mathrm{COVER}(Q_4)$** | 24–32 | $\ge 38$ (UB `39`); $B(Q_4) \ge 47$, $C(S_4) \ge 48$ | Lean 4 kernel | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean), [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |
| **4-var 3-SAT `C(S_4)`** (tightest window) | 32 | **$50 \le C(S_4) \le 56$** ($B \ge 48, B_{\mathrm{mon}} \ge 49$) | Compiled Lean 4 binary (`check_s4_cert`, `18.4s`) | [`P6_S4Checker.lean`](lean/fc_kernel/FcKernel/P6_S4Checker.lean), [`P6_CheckS4Main.lean`](lean/fc_kernel/P6_CheckS4Main.lean) |
| **$\mathrm{COVER}(\mathrm{Grid}_{3\times 4})$, $\mathrm{COVER}(\text{5-Prism})$** | 15–17 | $\ge 25$, $\ge 23$ | Lean 4 kernel *(v1.1.0)* | [`PriorCerts.lean`](lean/fc_kernel/FcKernel/PriorCerts.lean) |
| **Bare `F_{3,bare}`, `Book B_3`, `K_{2,3}`** | 6–7 | `10` (FC/MON), `11` (MON) / $\ge 10$ (FC), `9` | Lean 4 checker soundness + external LRAT replay | [`P6_LratChecker.lean`](lean/fc_kernel/FcKernel/P6_LratChecker.lean), [`r5_q3/`](prior_tracks/r34-rounds-3-to-6/round5/r5_q3/) |

### Circuit Lower-Bound Metatheorems & Proven-Sound Checkers (all Lean 4 kernel verified)

| Metatheorem / Checker | Statement | Lean 4 Proof |
|---|---|---|
| **Disjoint-`NON_RO` & Theorem 6 (`K(F_1)`)** | Disjoint non-RO $f$ ($N$ vars): $B(f \land h) \ge B(h) + N + 1$; $B(h \land K(F_1)) = B(h) + 8$ | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) |
| **Fanout-1 Cascade Threshold $F(r)$** | Tight minimum $\lvert D(\rho_{\mathrm{all}})\rvert \ge F(r) \in \{2, 3m+1, 3m+3\}$ ($\forall r \ge 1$) | [`R34_CascadeThreshold.lean`](lean/fc_kernel/FcKernel/R34_CascadeThreshold.lean) |
| **$2r$ Semantic Cascade + JNC IFF** | Cross-Essentiality + JNC $\implies \lvert D(\rho_{\mathrm{all}})\rvert \ge 2r$ | [`R34_SemanticCascade.lean`](lean/fc_kernel/FcKernel/R34_SemanticCascade.lean) |
| **Global $E=2$ Formula-Collapse** | $n \ge 5$, all $2n$ cofactors $(n-1)$-ess $\implies B(f) \ge n + 2$ | [`R34_E2Collapse.lean`](lean/fc_kernel/FcKernel/R34_E2Collapse.lean) |
| **Amplification 5/5B/Hybrid, Rules A/B/C, `DAG_DESCENT_FG`** | $+1/+2$ slack amplification & finite-DAG topological descent | [`Graph.lean`](lean/fc_kernel/FcKernel/Graph.lean), [`Q3Cover19Rules.lean`](lean/fc_kernel/FcKernel/Q3Cover19Rules.lean), [`DagDescent.lean`](lean/fc_kernel/FcKernel/DagDescent.lean) |
| **Monotone 5-Gate Dichotomy, `MON_OR_UNIT_PIVOT`, 1-NOT Isolation, Direct-Sum `P(A)`** | $C(\neg f) \ge \min(B_{\mathrm{mon}}(f)+1, B(f)+2)$; disjoint core additivity | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean), [`R5_MonOrUnitPivot.lean`](lean/fc_kernel/FcKernel/R5_MonOrUnitPivot.lean) |
| **Proven-Sound `S_4` & RUP/LRAT Checkers** | `checkS4{Fc,Mon}Cert_sound`, `checkLrat_sound`, `checkLratFast_sound`, circuit-SAT bridges | [`P6_S4Checker.lean`](lean/fc_kernel/FcKernel/P6_S4Checker.lean), [`P6_LratChecker.lean`](lean/fc_kernel/FcKernel/P6_LratChecker.lean), [`P7_LratFast.lean`](lean/fc_kernel/FcKernel/P7_LratFast.lean) |

---

## 2. Independent Frontier Rediscovery (Near SOTA)

| Target | Result | Context | Verification | Proof |
|---|---|---|---|---|
| **NIST FIPS-197 AES S-Box Multiplicative Complexity** | **`MC(AES) <= 29`** (mult depth `5`), **`MC_depth4(AES) <= 30`** (mult depth `4`), **`MC(AES) >= 8`**; plus `aesSbox_eq_fips197_table` & Boyar–Peralta `<= 32` | Independently synthesized via 5-AND symplectic `GF(2^2)` dual-mult; beats Boyar–Peralta's classic 32 / 34 (depth-4) benchmarks; 1 AND gate above the 2026 published 28-AND record | Lean 4 kernel (`rfl`) | [`MultiXag.lean`](lean/moonshot_aes_mc/MultiXag.lean), [`AesSbox.lean`](lean/moonshot_aes_mc/AesSbox.lean), [`aes_mc_results.json`](lean/moonshot_aes_mc/aes_mc_results.json) |

---

## 3. Pure-Lean 4 Formalizations & Exhaustive Certifications of Known Results

### Classical Complexity, Proof Complexity & Combinatorics

| Topic | Formalized Results | Verification | Proof |
|---|---|---|---|
| **Resolution & `MCSP(n=4, s)`** | Ben-Sasson–Wigderson (2001) exact `Nat` width-size, Atserias–Dalmau (2008) pebble game, 3-regular Tseitin expander exp LB, Petersen width $\ge 5$, `checkLratFast_sound`; `61/61` UNSAT `MCSP(n=4,s)` LRAT proofs (`1.66s`) | Lean 4 kernel + compiled `check_lrat_cert` | [`BswWidthSize.lean`](lean/universe_p_vs_np_mcsp/BswWidthSize.lean), [`WidthGame.lean`](lean/universe_p_vs_np_mcsp/WidthGame.lean), [`LratChecker.lean`](lean/universe_p_vs_np_mcsp/LratChecker.lean) |
| **VP vs VNP (`perm` vs `det`)** | Universal Grenet (2011) `det(L)=perm_m`, `Dual2` Mignon–Ressayre (2004) Hessian LB (`dc(perm_2)=2`, `5<=dc(perm_3)<=7`, `8<=dc(perm_4)<=15`); `19.3B` `14x14` pencil search & $S_1\dots S_{16}$ GCT profiler | Lean 4 kernel + C++20 | [`DetPerm.lean`](lean/galaxy_vp_vnp/DetPerm.lean), [`HessianLB.lean`](lean/galaxy_vp_vnp/HessianLB.lean), [`vp_vnp_results.json`](lean/galaxy_vp_vnp/vp_vnp_results.json) |
| **RH / De Bruijn–Newman Winding** | Dyadic interval arithmetic + 4-half-plane covering-space lift (`checkWindingLoop_sound`); 128-bit MPFR Polymath-15 audit (`12/12` zero-free rectangles verified, `2/2` zero-enclosing loops rejected) | Lean 4 kernel + compiled `check_winding_cert` | [`WindingCert.lean`](lean/galaxy_rh_newman/WindingCert.lean), [`newman_results.json`](lean/galaxy_rh_newman/newman_results.json) |
| **Valiant Rigidity ($\mathbb{F}_2$)** | Exact $\mathbb{F}_2$ Gaussian rank, `checkRigidityUB_sound`, Valiant (1977) DAG MSB depth-halving reduction; exact $n=8$ (`417,199` subspaces) & $n \le 32$ profiles | Lean 4 kernel + C++20 | [`RigidityF2.lean`](lean/sunshot_valiant_rigidity/RigidityF2.lean), [`ValiantDepthCut.lean`](lean/sunshot_valiant_rigidity/ValiantDepthCut.lean) |
| **Frankl Union-Closed Entropy** | Rational binary entropy brackets, Gilmer–AHS–CL–Sawin–Pebody reduction (`0.3819`), `no_valid_cert_ge_half`, `no_valid_2way_cert_ge_0382`; `5,923,399` UC families (`0` CE $< 0.5$) | Lean 4 kernel + C++20 | [`UnionEntropy.lean`](lean/sunshot_frankl/UnionEntropy.lean), [`CouplingCert.lean`](lean/sunshot_frankl/CouplingCert.lean) |
| **MatMul $\omega$ Border Rank** | $\mathbb{F}_2[\varepsilon]$ `checkDegeneration_sound`, Strassen 7 & Schönhage 17 (`rfl`), `schonhage_tau_lt_85_100`, + 5 C++20 degenerations (`rfl`, incl. `Strassen_Tplus_3` beating `CW_2` on $k \le 4$, not beating $\omega \approx 2.3713$) | Lean 4 kernel (`rfl`) + C++20 | [`BorderRank.lean`](lean/sunshot_matmul_omega/BorderRank.lean), [`SchonhageFinite.lean`](lean/sunshot_matmul_omega/SchonhageFinite.lean), [`DiscoveredCerts.lean`](lean/sunshot_matmul_omega/DiscoveredCerts.lean) |
| **Exact $\mathbb{F}_2$ MatMul Rank** | Elementary proof of **`R_{F_2}(2,2,2) = 7`** & Laderman `<= 23` (`rfl`); `2.95B`-flip Kauers–Moosbauer map of `61,966` distinct `GL(3,2)^3 ⋊ S_3` rank-23 schemes | Lean 4 kernel + C++20 | [`MatmulF2.lean`](lean/moonshot_matmul_rank/MatmulF2.lean), [`StrassenExact.lean`](lean/moonshot_matmul_rank/StrassenExact.lean) |
| **Full-$B_2$ Gate Elimination (`>= 3n`)** | Constructive Blum (1984) `3n - 4s_0`, Farkas LP checker + exact FGHK (2016) `259/86` optimality; native `check_b2_potential` verifies `3/1`, `259/86`, and modeled branch-tree LP certs (`52/17`, `28/9`, `16/5`) | Lean 4 kernel + compiled `check_b2_potential` | [`B2Potential.lean`](lean/moonshot_b2_3_1n/B2Potential.lean), [`Baseline3n.lean`](lean/moonshot_b2_3_1n/Baseline3n.lean) |
| **PRESENT S-Box & Finite Combinatorics** | Exact **`MC(PRESENT) = 4`** (`rfl`); exact CNF soundness + kernel `rfl` LBs & native `check_lrat_cert` (`13.08M` hints/s) UNSAT proofs for **`R(3,4) = 9`**, **`S(3) = 13`**, **`W(3;3) = 27`** | Lean 4 kernel + compiled `check_lrat_cert` | [`AesSbox.lean`](lean/moonshot_aes_mc/AesSbox.lean), [`CombEncodings.lean`](lean/ood_lrat_comb/CombEncodings.lean), [`lrat_bench.json`](lean/ood_lrat_comb/lrat_bench.json) |

### Exhaustive Exact Classifications (`0` Discrepancies vs. Published Tables)

| Domain | Scope & Verified Result | Verification | Proof |
|---|---|---|---|
| **4-Input AIG Complexity** | All `222` NPN-4 classes / `65,536` functions (`Parity-4 = 9`, max `10` on `4` classes): all `222` `AigUB` by kernel `rfl` + `680/680` UNSAT LRAT proofs (`59.38M` steps, `3.92B` hints) | Lean 4 kernel (`rfl`) + compiled `check_aig_lrat` | [`Aig4.lean`](lean/ood_aig_npn4/Aig4.lean), [`AigSatBridge.lean`](lean/ood_aig_npn4/AigSatBridge.lean), [`npn4_results.json`](lean/ood_aig_npn4/npn4_results.json) |
| **4-Var XAG Multiplicative Complexity** | All `65,536` functions (`MC=0: 32`, `1: 1120`, `2: 31616`, `3: 32768`, max `3`): EA invariance, general-$n$ Schnorr ANF bound, 8 exact `EA(4)` classes, `2,048` witnesses (`33.4ms`) | Lean 4 kernel + compiled `check_ea4_table` | [`Xag.lean`](lean/ood_xag_mc/Xag.lean), [`Ea4Exact.lean`](lean/ood_xag_mc/Ea4Exact.lean), [`Ea4Table.lean`](lean/ood_xag_mc/Ea4Table.lean) |
| **3-Bit Reversible NCT Synthesis** | All `40,320` permutations (`483,840` edges, max `8`, matches Shende et al. 2003): Lehmer bijection, $S_3$ wire invariance, `checkNct3Table_sound` (`0.44s`) | Lean 4 kernel + compiled `check_nct3_table` | [`Nct3.lean`](lean/ood_nct3/Nct3.lean), [`Nct3Checker.lean`](lean/ood_nct3/Nct3Checker.lean) |
| **4-Party Monotone Secret Sharing** | Exact De Morgan duality, Benaloh–Leichter correctness & bijective perfect privacy over $\mathrm{Fin}\ q$, exact leaf counts for all `166` 4-party monotone access structures (`C_4=4`, `P_4=5`, `Diamond=6`, `K_4=8`) | Lean 4 kernel (`rfl`) | [`MonDuality.lean`](lean/ood_secret_sharing/MonDuality.lean), [`BenalohLeichter.lean`](lean/ood_secret_sharing/BenalohLeichter.lean), [`Access4Exact.lean`](lean/ood_secret_sharing/Access4Exact.lean) |

---

## 4. Open Problems

| Target | Current Bounds | Gap |
|---|---|---|
| **$K_6^+$** (21 vars) | $31 \le B(K_6^+) \le 32$ | 1 gate |
| **4-var 3-SAT `C(S_4)`** | $50 \le C(S_4) \le 56$ | $B(\mathrm{COVER}(Q_4)\vert_{e=1}) \le 42$ vs UB `48` |
| **$\mathrm{COVER}(Q_3) \land \mathrm{COVER}(Q_3)$** | $38 \le B \le 39$ | $B(Q_{3,e0}) \in \{16, 17\}$ |
| **Full-$B_2$ exact protected-graph bounds** | $> 1/2$ barrier for bare $\delta \ge 2$ | Exact protected-graph $B_2$ LBs open |
| **General multi-cut-vertex cacti & $3 \times k$ grids ($k \ge 4$)** | $3 \times 3$ exact (`28`) | Open |

---

## 5. Directory Index

| Path | Contents | Audit File |
|---|---|---|
| [`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md) | Complete 616-entry kernel audit & compiled-binary TCB ledger | — |
| [`lean/fc_ladder/`](lean/fc_ladder/) | All-$k$ Kupitz ladders, Star-Attachment, Forests/Trees | [`AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean) |
| [`lean/fc_kernel/`](lean/fc_kernel/) | `FC` kernel, Theorems 1–10, $K_4 \cdot T$, 18 polyhedra, 8 cubics, `Q_3=19`, `check_s4_cert`, `check_lrat_cert` | [`AxiomCheck.lean`](lean/fc_kernel/FcKernel/AxiomCheck.lean), [`Phase4`](lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean), [`Phase5`](lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean), [`Phase6`](lean/fc_kernel/FcKernel/Phase6AxiomCheck.lean) |
| [`lean/moonshot_aes_mc/`](lean/moonshot_aes_mc/) | AES S-Box (`MC <= 29`, depth-4 `<= 30`, `>= 8`) & `MC(PRESENT) = 4` | [`AxiomCheck.lean`](lean/moonshot_aes_mc/AxiomCheck.lean) |
| [`lean/universe_p_vs_np_mcsp/`](lean/universe_p_vs_np_mcsp/) | BSW, Atserias–Dalmau, Tseitin/Petersen LB, `MCSP(n=4, s)` LRAT lab | [`AxiomCheck.lean`](lean/universe_p_vs_np_mcsp/AxiomCheck.lean) |
| [`lean/galaxy_vp_vnp/`](lean/galaxy_vp_vnp/) | Grenet `det(L)=perm_m`, Mignon–Ressayre Hessian LB, `perm_4`/GCT search | [`AxiomCheck.lean`](lean/galaxy_vp_vnp/AxiomCheck.lean) |
| [`lean/galaxy_rh_newman/`](lean/galaxy_rh_newman/) | Dyadic covering-space winding checker & 128-bit MPFR Polymath-15 audit | [`AxiomCheck.lean`](lean/galaxy_rh_newman/AxiomCheck.lean) |
| [`lean/sunshot_valiant_rigidity/`](lean/sunshot_valiant_rigidity/) | $\mathbb{F}_2$ Gaussian rank, Valiant depth-halving rigidity, $n \le 32$ profiles | [`AxiomCheck.lean`](lean/sunshot_valiant_rigidity/AxiomCheck.lean) |
| [`lean/sunshot_frankl/`](lean/sunshot_frankl/) | Frankl `0.3819` entropy framework, coupling barriers, `5.92M`-family hunt | [`AxiomCheck.lean`](lean/sunshot_frankl/AxiomCheck.lean) |
| [`lean/sunshot_matmul_omega/`](lean/sunshot_matmul_omega/) | $\mathbb{F}_2[\varepsilon]$ border rank, Schönhage 17, 5 C++20 degenerations | [`AxiomCheck.lean`](lean/sunshot_matmul_omega/AxiomCheck.lean) |
| [`lean/moonshot_matmul_rank/`](lean/moonshot_matmul_rank/) | Exact `R_{F_2}(2,2,2) = 7`, Laderman 23, `2.95B`-flip `3x3` graph | [`AxiomCheck.lean`](lean/moonshot_matmul_rank/AxiomCheck.lean) |
| [`lean/moonshot_b2_3_1n/`](lean/moonshot_b2_3_1n/) | Full-$B_2$ `>= 3n`, Farkas LP checker, FGHK `259/86` & modeled frontier LPs | [`AxiomCheck.lean`](lean/moonshot_b2_3_1n/AxiomCheck.lean) |
| [`lean/ood_aig_npn4/`](lean/ood_aig_npn4/) | Exact 4-input AIGs for all `222` NPN-4 classes (`680/680` LRAT verified) | [`AxiomCheck.lean`](lean/ood_aig_npn4/AxiomCheck.lean) |
| [`lean/ood_xag_mc/`](lean/ood_xag_mc/) | Exact 4-var XAG MC for all `65,536` functions (`check_ea4_table`) | [`AxiomCheck.lean`](lean/ood_xag_mc/AxiomCheck.lean) |
| [`lean/ood_nct3/`](lean/ood_nct3/) | Exact 3-bit reversible NCT table for all `40,320` permutations | [`AxiomCheck.lean`](lean/ood_nct3/AxiomCheck.lean) |
| [`lean/ood_secret_sharing/`](lean/ood_secret_sharing/) | Monotone duality, Benaloh–Leichter privacy, all `166` 4-party formulas | [`AxiomCheck.lean`](lean/ood_secret_sharing/AxiomCheck.lean) |
| [`lean/ood_lrat_comb/`](lean/ood_lrat_comb/) | Native LRAT combinatorics (`R(3,4)=9`, `S(3)=13`, `W(3;3)=27`) | [`AxiomCheck.lean`](lean/ood_lrat_comb/AxiomCheck.lean) |
| [`discovery_engine/`](discovery_engine/) | Closed-loop falsifier + DAG compressor + Lean 4 holdout gate (`7/7` admitted, `3/3` defects caught) | [`AxiomAudit.lean`](discovery_engine/lean_gate/AxiomAudit.lean) |
| [`docs/`](docs/), [`verifiers/`](verifiers/), [`prior_tracks/`](prior_tracks/) | Mathematical writeups, [`AUDIT_REPORT.md`](docs/AUDIT_REPORT.md), Python/C++ verifiers, consolidated R34 & `S(10)..S(20)` archives | — |

---

## 6. Verification

Run inside each directory so `elan` selects its pinned `lean-toolchain` (`v4.36.0`):

```bash
# Core graph edge-cover suites:
(cd lean/fc_ladder && lake build && lake env lean AxiomCheck.lean)
(cd lean/fc_kernel && lake build && lake env lean FcKernel/AxiomCheck.lean && lake env lean FcKernel/Phase5AxiomCheck.lean)
(cd lean/fc_kernel && lake build check_s4_cert check_lrat_cert && lake exe check_lrat_cert --self-test)

# AES S-Box (MC <= 29, depth-4 <= 30, PRESENT = 4):
(cd lean/moonshot_aes_mc && lake build && lake env lean AxiomCheck.lean)

# Standalone Lean 4 modules (build + #print axioms):
for d in lean/universe_p_vs_np_mcsp lean/galaxy_vp_vnp lean/galaxy_rh_newman \
         lean/sunshot_valiant_rigidity lean/sunshot_frankl lean/sunshot_matmul_omega \
         lean/moonshot_matmul_rank lean/moonshot_b2_3_1n lean/ood_aig_npn4 \
         lean/ood_xag_mc lean/ood_nct3 lean/ood_secret_sharing lean/ood_lrat_comb; do
  (cd "$d" && lake build && lake env lean AxiomCheck.lean)
done

# Compiled proven-sound checkers & discovery-engine holdout:
(cd lean/galaxy_rh_newman && lake exe check_winding_cert certs/zero_free_rects.wloop)
(cd lean/moonshot_b2_3_1n && lake exe check_b2_potential --self-test)
(cd lean/ood_aig_npn4 && lake exe check_aig_lrat --self-test)
(cd lean/ood_xag_mc && lake exe check_ea4_table ea4_witness_table.txt)
(cd lean/ood_nct3 && lake exe check_nct3_table nct3_dist_table.txt)
python3 discovery_engine/run_loop.py --suite discovery_engine/holdout_eval.json --out discovery_engine/eval_report.json
```

Optional large pure-kernel cert tarballs (`v1.1.0` & `v1.2.0` releases for `Phase4AxiomCheck.lean` & `Phase6AxiomCheck.lean`):
```bash
gh release download v1.1.0 -p lean-p4-generated-certs.tar.gz -D /tmp && tar -xzf /tmp/lean-p4-generated-certs.tar.gz -C lean/fc_kernel/
gh release download v1.2.0 -p lean-p6-generated-certs.tar.gz -D /tmp && tar -xzf /tmp/lean-p6-generated-certs.tar.gz -C lean/fc_kernel/
(cd lean/fc_kernel && lake build FcKernel.P4_AxiomCheck FcKernel.P6_K4T_Cor10A FcKernel.P6_Q3SpaceDiag FcKernel.P6_Q3FaceDiag FcKernel.P6_CubicsAndSmall && lake env lean FcKernel/Phase4AxiomCheck.lean && lake env lean FcKernel/Phase6AxiomCheck.lean)
```

---

## Licenses

[MIT License](LICENSE) for root, `lean/`, `docs/`, `verifiers/`, `discovery_engine/`, `prior_tracks/ladder-doubling-s10-s20-certs/`, `r34-s4-50-certs`, and `prior_tracks/r34-rounds-3-to-6/`. [Apache-2.0](prior_tracks/r34-circuit-bounds/LICENSE) for `prior_tracks/r34-circuit-bounds/`.
