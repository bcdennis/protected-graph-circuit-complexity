# Lean 4 vs. Non-Lean Verification Status Matrix (`v1.1.0`)

This file provides a single, candid ledger of **every theorem, certificate, and computational check** across this consolidated repository — including all three prior tracks (`r34-s4-50-certs`, `r34-circuit-bounds`, and `ladder-doubling-s10-s20-certs`) — explicitly separating what is **machine-checked in pure Lean 4.36.0** from what is **NOT yet verified in Lean 4**.

> **Global Basis Boundary:** Every lower bound across all tiers holds strictly in the **free-complement De Morgan basis** $B$ (`FC` / $U_2$: 2-input `AND`/`OR` with free negations), the **counted De Morgan basis** $C$, and/or the **monotone basis** $B_{\text{mon}}$. **No lower bounds are claimed in the full binary basis $B_2$ (`XOR`/`XNOR`).**

---

## 1. Verified in Pure Lean 4.36.0 (`116` Headline Theorems, `Init`/`Std` Only, `0 sorry`, `0 native_decide`)

Every item below compiles cleanly in pure Lean 4.36.0 (`0 sorry`, `0 admit`, `0 native_decide`, zero Mathlib) and passes `#print axioms` using **only** subsets of `{propext, Classical.choice, Quot.sound}`:
- [`lean/fc_ladder/AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean) (`9` theorems, `33` Lake jobs)
- [`lean/fc_kernel/FcKernel/AxiomCheck.lean`](lean/fc_kernel/FcKernel/AxiomCheck.lean) (`58` theorems, `526` Lake jobs)
- [`lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean) (`49` theorems, `11,743` Lake jobs incl. `316,318` replayed formal `FC` steps)

### 1.1 Infinite Graph Families & Structural Metatheorems (All Pure Lean 4.36.0)

| Result / Theorem | Exact Machine-Checked Statement | Lean 4 Module & Identifier | Prior Track Upgraded / Formalized |
|---|---|---|---|
| **All-$k$ Kupitz Ladders** | $\forall k \ge 1,\; B(F_k)=C(F_k)=B_{\text{mon}}(F_k)=7k-5 \;\land\; B(P_k)=C(P_k)=B_{\text{mon}}(P_k)=7k-2$ | [`lean/fc_ladder/FcLadder/AllKLadders.lean`](lean/fc_ladder/FcLadder/AllKLadders.lean) (`all_k_ladders_exact`) | Subsumes `S(10)=65..S(20)=135` (`ladder-doubling-s10-s20-certs`) & `F_3=16` |
| **Theorem 1: Star-Attachment** | $B(f_{G_r^+}) = B(f_{T_0^+})+3r+2$, $B(f_{G_r^+}|_{x_u=0}) = B(f_{T_0^+})+3r+1$ ($\forall r \ge 1$) | [`StarAttach.lean`](lean/fc_kernel/FcKernel/StarAttach.lean) (`theorem_1_star_attach`) | New |
| **Theorem 2: All Forests & Trees** | $\forall$ forest $T$, $B = C = B_{\text{mon}} = \Phi(T) = 2\|E\|+\|V\|-1-\nu(T)$ | [`Forests.lean`](lean/fc_ladder/FcLadder/Forests.lean) & [`Theorem7.lean`](lean/fc_kernel/FcKernel/Theorem7.lean) | New |
| **Theorem 3: All $\Delta \le 2$ Graphs** | $\forall G$ with $\Delta(G) \le 2$, $B = C = B_{\text{mon}} = \Phi(G)$ | [`Theorem3.lean`](lean/fc_kernel/FcKernel/Theorem3.lean) (`theorem_3_delta_le_2`) | New |
| **Theorem 4: All Single-Hub Unicyclic $C_m \cdot T$** | $\forall m \ge 3$, tree $T$, $B = C = B_{\text{mon}} = \Phi(C_m \cdot T)$ (incl. Lemmas 4A–4C) | [`Theorem4.lean`](lean/fc_kernel/FcKernel/Theorem4.lean) (`theorem_4_single_hub_unicyclic`, `theorem_4_rooted_tree`) | New |
| **Universal Disjoint-`ESS` & Disjoint-`NON_RO`** | Arbitrary disjoint $f, h$: $B(f \land h) \ge B(h) + N$ (and $+N+1$ when $f$ non-read-once) | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) (`disjoint_ess_conj_lb`, `disjoint_non_ro_conj_lb`) | New (Phase 4) |
| **Theorem 6: Disjoint-$K(F_1)$ & Odd Cycles** | $B(h \land K(F_1)) = B(h) + 8$, $B(K(F_1)) = 7$, $B(\text{COVER}(C_{2k+1})) = 3k + 1$ | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) (`theorem_6_disjoint_KF1_exact`, `theorem_6_cover_odd_cycle_exact`) | New (Phase 4) |
| **Theorem 7: Pinned Forest Conjunction** | $B(h \land f_{T^+}|_{x_S = 0}) = \beta(h) + \Phi(T) - \|S\|$ for valid hub sets $S$ | [`Theorem7.lean`](lean/fc_kernel/FcKernel/Theorem7.lean) (`theorem_7_pinned_forest_conj`, `_exact`) | New (Phase 4) |
| **Theorem 8: ALL Unicyclic & ALL Pseudoforests** | $\forall$ pseudoforest $G$, $B = C = B_{\text{mon}} = \Phi(G)$ | [`Theorem8.lean`](lean/fc_kernel/FcKernel/Theorem8.lean) (`theorem_8_pseudoforest_exact`, `theorem_8_unicyclic_exact`) | New (Phase 4) |
| **Theorem 9: ALL Roses & ALL Barbells** | Exact $\Phi(G)$ for all roses $C_{m_1}\cdots C_{m_k}\cdot T$ & barbells $C_m - e^* - C_n$ | [`Theorem9.lean`](lean/fc_kernel/FcKernel/Theorem9.lean) (`theorem_9_rose_tree_exact`, `theorem_9_barbell_exact`) | New (Phase 4) |
| **Theorem 10: $d \ge 3$ Hub Multi-Leaf Stability** | Arbitrary hub degree $d \ge 3$, $r \ge 4d - 6$ leaf stability via wire-counting + DAG cycle | [`Theorem10.lean`](lean/fc_kernel/FcKernel/Theorem10.lean) (`theorem_10_hub_multi_leaf_stability`) | New (Phase 4) |
| **Reflective `FC` Kernel Soundness & Amplification** | `PIN_1`, `SPLIT_2`, `ESS`, `NON_RO`, guarded `F1_PAIR_{NN,CN,NC,CC}` + 4-gate regression, `FIRST_GATE` (`km=1..14`, Rules A/B/C), `DAG_DESCENT_FG`, Lemmas P1–P4 (incl. Split-Polarity `lemma_P3`), Theorems 5 / 5B / Hybrid | [`Rules.lean`](lean/fc_kernel/FcKernel/Rules.lean), [`Graph.lean`](lean/fc_kernel/FcKernel/Graph.lean), [`Q3Cover19Rules.lean`](lean/fc_kernel/FcKernel/Q3Cover19Rules.lean), [`DagDescent.lean`](lean/fc_kernel/FcKernel/DagDescent.lean) | Formalizes Split-Polarity Lemma 1 & guarded $r=2$ `F1_PAIR` |
| **Prior-Track Core Lemmas** | • **Monotone 5-Gate Dichotomy Lemma** (`monotone_5gate_dichotomy`, Lemma 2 of `r34-s4-50-certs`)<br>• **Kupitz 1-NOT Isolation & Counted-NOT Assembly** (`kupitz_one_not_isolation`, `counted_not_S4_ge_50_of_bounds`, unconditional `counted_not_S4_ge_48`)<br>• **Compositional Direct-Sum Potential Theorem `P(A)`** (`direct_sum_potential_P`, `mode=10` & `mode=2`)<br>• **Double-Pendant Parity Dichotomy UBs** (`double_pendant_even_same_ub`, `double_pendant_odd_opp_ub`) & Matching UBs | [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) & [`Graph.lean`](lean/fc_kernel/FcKernel/Graph.lean) | Formalizes ALL mathematical lemmas from `r34-s4-50-certs`, `r34-circuit-bounds`, and `ladder-doubling-s10-s20-certs`! |

### 1.2 Pure-Kernel Replayed Certificates & Exact Polyhedra in Lean 4 (`367,800+` Formal `FC` Steps)

| Category | Pure Lean 4.36.0 Machine-Checked Theorems | Module |
|---|---|---|
| **Bare `COVER(Q_3) = 19` & 256 Partial 3-Cubes** | `B_COVER_Q3_eq_19` (`3,056` steps), `B_Q3_partial_exact` ($\forall S \subseteq \{0..7\}, 19+\|S\|$), `B_Q3_plus_eq_27_direct`, `B_COVER_Q3_conj_Q3_ge_38`, `B_COVER_Q4_ge_47`, `counted_not_S4_ge_48` | [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean), [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean), [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |
| **16 Exact Protected Polyhedra (up to 25 vars!)** | $K_4^+(13)$, $K_{2,3}^+(14)$, $W_4^+(18)$, $K_{2,4}^+(19)$, $\text{Prism}^+(20)$, $K_{3,3}^+(20)$, $K_5^+(22)$, $W_5^+(22)$, $(Q_3-e)^+(25)$, **$\text{Octahedron}^+(26)$**, **$Q_3^+(27)$**, **$M_8^+(27)$**, **$K_{3,4}^+(27)$**, **$W_6^+(27)$**, **$\text{Grid}_{3\times 3}^+(28)$** (21 vars), and **$\text{Petersen}^+(34)$ (25 vars, `88,465` steps!)** | [`Landmarks.lean`](lean/fc_kernel/FcKernel/Landmarks.lean), [`LandmarksPhase3.lean`](lean/fc_kernel/FcKernel/LandmarksPhase3.lean), [`LandmarksBatch3.lean`](lean/fc_kernel/FcKernel/LandmarksBatch3.lean), [`P4_W6.lean`](lean/fc_kernel/FcKernel/P4_W6.lean), [`P4_Petersen.lean`](lean/fc_kernel/FcKernel/P4_Petersen.lean) |
| **Prior `r34-circuit-bounds` JSONL Replays + Bonus Certs** | `universal_theorem_u` (`10` nodes), `B_F3_eq_16` (`211` decls), `B_COVER_Q3_ge_18_r34` & `B_mon_COVER_Q3_ge_18_r34` (`286` decls), `B_COVER_Grid3x4_ge_25` (`5,490` steps), `B_COVER_Prism5_ge_23` (`21,890` steps), `B_K4_{1,2,3}w0_x0_ge_{15,18,21}` (`15,171` steps) | [`PriorCerts.lean`](lean/fc_kernel/FcKernel/PriorCerts.lean) |

---

## 2. What Remains NOT Yet Replayed in Lean 4 (Exhaustive Residual Gap Ledger)

Every mathematical lemma from the prior tracks is now Lean 4 verified; the **only** remaining non-Lean items are large raw certificate replays and empirical diagnostic datasets:

| Item | Status | Current Verification Tier | Location |
|---|---|---|---|
| **`50 ≤ C(S_4) ≤ 56` raw JSONL replays** (`cert_s4_fc48.jsonl` `B(COVER(Q_4)) ≥ 48` & `cert_s4_mon49.jsonl` `B_mon(COVER(Q_4)) ≥ 49`, `211,640` decls / `252.5 MB` each) | ❌ **Raw certs not replayed in Lean 4** *(all underlying lemmas — `lemma_P3`, `monotone_5gate_dichotomy`, `kupitz_one_not_isolation`, `counted_not_S4_ge_50_of_bounds`, plus unconditional `B(COVER(Q_4)) ≥ 47` & `C(S_4) ≥ 48` — ARE Lean 4 verified)* | Standalone zero-dependency Python verifier (`verify_cert.py`) + C++20 generator (`gen_s4_50_cert.cpp`); `.jsonl.gz` certs on [`r34-s4-50-certs` v1.0.0](https://github.com/bcdennis/r34-s4-50-certs/releases/tag/v1.0.0) | [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/) |
| **2 Remaining Protected Polyhedra + 2 `K_4·T` Base Certs:** $(Q_3+\text{space diag})^+(29)$ (`67,173` steps), $(Q_3+\text{face diag})^+(29)$ (`166,844` steps), and `K4_{4,5}w0_x0` (`35,613 + 136,204` steps; `K4_{1,2,3}w0_x0` & general Theorem 10 ARE Lean 4 verified) | ❌ **Not yet replayed in Lean 4** | Standalone Python kernel verifiers (`verify_all_climber_certs.py`, `verify_batch3.py`, `EXIT 0`; raw `.cert`s on `v1.0.0` Release) | [`verifiers/climber/`](verifiers/climber/) |
| **`ladder-doubling-s10-s20-certs` raw `mode=2`/`mode=10` cert replays & 48 ROBDD witnesses (`k=10..21`)** | ❌ **Raw certs & ROBDDs not replayed in Lean 4** *(BOTH the all-$k$ ladder theorem $B(F_k)=7k-5$ AND Direct-Sum Theorem `P(A)` ARE Lean 4 verified)* | Standalone Python (`verify_strong_ds.py`, `witness_k.py`) + C++20 / OpenMP (`S(10)..S(20)`, up to `16.31M` decls); certs on [`ladder-doubling-s10-s20-certs` v1.0.0](https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/tag/v1.0.0) | [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) |
| **Empirical / Diagnostic Datasets:** Depth-4 `Aut(Q_4)` scripts & 54-gate UB healing (`ub_q4_heal.cpp`), $C_4$ gadget DFS (`test_c4_gadgets.cpp`), 71-graph tightness dataset (`graph_features.json`), $r=3$ Fanout-1 Triple Cascade DAG audit (`falsify_f1t.py`), and 314.8B-circuit falsification (`fp_hunter.cpp`) | ❌ **Empirical C++/Python tools (not Lean theorems)** | Standalone Python & C++20 verifiers (`EXIT 0`, `0` violations) | [`prior_tracks/r34-circuit-bounds/`](prior_tracks/r34-circuit-bounds/) & [`verifiers/audit/`](verifiers/audit/) |

---

## 3. Mathematically Open Problems (Unsolved Across All Tiers)

- **Full binary basis $B_2$ (`XOR`/`XNOR`):** All lower bounds here are strictly in $B$ (`FC`/$U_2$), $C$, and $B_{\text{mon}}$.
- **$B(K_6^+)$:** Currently bounded in $\{31, 32\}$ ($\Phi(K_6) = 32$).
- **Closing `C(S_4)` beyond 50:** $50 \le C(S_4) \le 56$ remains open (lifting `B(COVER(Q_4))` to `49` / `C(S_4)` to `51` is blocked by Depth-4 `Aut(Q_4)` orbits and $B(\text{COVER}(Q_4)|_{e=1}) \le 42$).
- **Exact $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3))$:** Bounded in $\{38, 39\}$ (blocked by $B(Q_{3,e0}) \in \{16, 17\}$).
- **Infinite families beyond Theorems 8–10:** General multi-cut-vertex cactus graphs and arbitrary $3 \times k$ grids ($k \ge 4$).
