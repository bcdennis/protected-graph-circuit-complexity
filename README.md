# Exact Circuit Complexity of Graph Edge-Cover Functions

Exact Boolean circuit lower and upper bounds for protected and bare graph edge-cover functions (`f_G`), addressing Colin N. Kupitz's [ladder-doubling](https://kupitzc.github.io/proofs/ladder-doubling.html) and R34 problems.

- **Bases:** $B$ = free-complement De Morgan (`AND`/`OR`, free `NOT`), $C$ = counted `AND`/`OR`/`NOT`, $B_{\mathrm{mon}}$ = monotone `AND`/`OR`, $B_2$ = all 16 binary gates (incl. `XOR`/`XNOR`).
- **Matching bound:** $\Phi(G) = 2|E| + |V| - 1 - \nu(G)$ for protected graphs $G^+$ ($S = V$); $\mathrm{UB}_{\mathrm{match}}(G) = 2|E| - 1 - \nu(G)$ for bare graphs ($S = \emptyset$).
- **Lean 4 standard:** Pure Lean 4.36.0 (`Init`/`Std` only), **169 axiom-clean theorems**, `0 sorry`, `0 native_decide`, axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.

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
| **All $K_4 \cdot T$** (tree $T$ glued to $K_4$) | $B((K_4 \cdot T)^+) = \Phi(K_4 \cdot T)$ | $B, C, B_{\mathrm{mon}}$ | 🟡 **Lean 4** (Thm 10, $r=1..3$) + **Python** ($r=4,5$) | [`Theorem10.lean`](lean/fc_kernel/FcKernel/Theorem10.lean), [`PriorCerts.lean`](lean/fc_kernel/FcKernel/PriorCerts.lean) |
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

### General Circuit Lower-Bound Metatheorems & Rules

| Theorem / Rule | Statement | Basis | Verification | Proof |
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

### Exact Polyhedra, Cubes & R34 Benchmarks

| Graph / Function | Vars | Exact / Bound | Basis | Verification | Proof |
|---|---:|---|---|---|---|
| **Bare $\mathrm{COVER}(Q_3)$** | 12 | **$= 19$** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **All $2^8 = 256$ Partial 3-Cubes** $f_{Q_3, S}$ | 12–20 | **$= 19 + \|S\|$** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **$Q_3^+$** (3-Cube) | 20 | **$= 27$** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Landmarks.lean`](lean/fc_kernel/FcKernel/Landmarks.lean), [`Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) |
| **$\mathrm{Grid}_{3\times 3}^+$** ($P_3 \square P_3$) | 21 | **$= 28$** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`LandmarksPhase3.lean`](lean/fc_kernel/FcKernel/LandmarksPhase3.lean) |
| **$\mathrm{Petersen}^+$** | 25 | **$= 34$** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** *(v1.1.0)* | [`P4_Petersen.lean`](lean/fc_kernel/FcKernel/P4_Petersen.lean) |
| **$K_4^+, K_{2,3}^+, W_4^+, K_{2,4}^+, \mathrm{Prism}^+, K_{3,3}^+, K_5^+, W_5^+, (Q_3-e)^+, \mathrm{Oct}^+, M_8^+, K_{3,4}^+, W_6^+, K_{2,5}^+, B_5^+$** | 10–20 | **$13, 14, 18, 19, 20, 20, 22, 22, 25, 26, 27, 27, 27, 24, 26$** | $B, C, B_{\mathrm{mon}}$ | ✅ **Lean 4** | [`Landmarks.lean`](lean/fc_kernel/FcKernel/Landmarks.lean), [`LandmarksPhase3.lean`](lean/fc_kernel/FcKernel/LandmarksPhase3.lean), [`LandmarksBatch3.lean`](lean/fc_kernel/FcKernel/LandmarksBatch3.lean), [`P4_W6.lean`](lean/fc_kernel/FcKernel/P4_W6.lean), [`R5_PetalsK2mBook.lean`](lean/fc_kernel/FcKernel/R5_PetalsK2mBook.lean) |
| **$\mathrm{COVER}(Q_3) \land \mathrm{COVER}(Q_3)$** | 24 | **$\ge 38$** (UB `39`) | $B$ | ✅ **Lean 4** | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean) |
| **$\mathrm{COVER}(Q_4)$ & $S_4$** (unconditional Lean) | 32 | **$B \ge 47$, $C(S_4) \ge 48$** | $B, C$ | ✅ **Lean 4** | [`DisjointNonRO.lean`](lean/fc_kernel/FcKernel/DisjointNonRO.lean), [`PriorTrackLemmas.lean`](lean/fc_kernel/FcKernel/PriorTrackLemmas.lean) |
| **4-var 3-SAT $C(S_4)$** (tightest window) | 32 | **$50 \le C(S_4) \le 56$** ($B \ge 48, B_{\mathrm{mon}} \ge 49$) | $B, C, B_{\mathrm{mon}}$ | 🟡 **Python** (certs) + **Lean 4** (lemmas) | [`s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/) |
| **$(Q_3+\text{space diag})^+$, $(Q_3+\text{face diag})^+$** | 21 | **$= 29$, $= 29$** | $B, C, B_{\mathrm{mon}}$ | 🟡 **Python** | [`verifiers/climber/`](verifiers/climber/) |
| **Bare $F_{3,\mathrm{bare}}$, $\mathrm{Book}\ B_3$, $K_{2,3}$, $C_6$** | 6–7 | **$F_3=10$ (FC/MON), $B_3=11$ (MON) / $\ge 10$ (FC)** | $B, B_{\mathrm{mon}}$ | 🟡 **Python LRAT** (`15.8M` RUP steps) | [`r5_q3/`](prior_tracks/r34-rounds-3-to-6/round5/r5_q3/) |
| **All 8/8 Cubic Graphs $n \le 8$** (incl. $M_8 = 19$) | 6–12 | Exact $\mathrm{UB}_{\mathrm{match}}$ | $B_{\mathrm{mon}}$ | 🟡 **Python** (certs) + **Lean 4** (rule) | [`r5_q3/`](prior_tracks/r34-rounds-3-to-6/round5/r5_q3/) |
| **$\mathrm{COVER}(\mathrm{Grid}_{3\times 4})$, $\mathrm{COVER}(\text{5-Prism})$** | 15–17 | **$\ge 25$, $\ge 23$** | $B$ | ✅ **Lean 4** *(v1.1.0)* | [`PriorCerts.lean`](lean/fc_kernel/FcKernel/PriorCerts.lean) |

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

- **[`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md)** — Full theorem-by-theorem Lean 4 vs. Python/C++ verification ledger.
- **[`lean/fc_ladder/`](lean/fc_ladder/)** — Pure Lean 4.36.0 project: all-$k$ Kupitz ladders, Star-Attachment, all Forests/Trees ([`AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean)).
- **[`lean/fc_kernel/`](lean/fc_kernel/)** — Pure Lean 4.36.0 project: reflective `FC` kernel, Theorems 1–10, Prior Lemmas, `COVER(Q_3)=19`, 16 polyhedra up to `Petersen^+=34`, Rounds 3–5 theorems ([`AxiomCheck.lean`](lean/fc_kernel/FcKernel/AxiomCheck.lean), [`Phase4AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean), [`Phase5AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean)).
- **[`docs/`](docs/)** — Self-contained mathematical writeups and adversarial audit report ([`AUDIT_REPORT.md`](docs/AUDIT_REPORT.md)).
- **[`verifiers/`](verifiers/)** — Zero-dependency Python 3 verifiers, C++ proof exporters, and 314.8B-circuit falsification suite ([`fp_hunter.cpp`](verifiers/audit/fp_hunter.cpp)).
- **[`prior_tracks/`](prior_tracks/)** — Consolidated standalone suites:
  - [`r34-circuit-bounds/`](prior_tracks/r34-circuit-bounds/) — `50 <= C(S_4) <= 56`, matching UB & parity, universal rung extension, `verify_all.sh`.
  - [`ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) — `S(10)..S(20)` provers/verifiers and 48 ROBDD witnesses (`k = 10..21`).
  - [`r34-rounds-3-to-6/`](prior_tracks/r34-rounds-3-to-6/) — Rounds 3–5 LCF kernels, v3/v4/v5 JSONL certs, MON/FC LRAT emitters & verifiers, bare $\delta \ge 2$ ratio theorems, and Round-6 research specifications.

---

## Quick Verification

### Lean 4.36.0 (Offline, Zero Mathlib)
```bash
lake --dir lean/fc_ladder build
lake --dir lean/fc_ladder env lean lean/fc_ladder/AxiomCheck.lean

lake --dir lean/fc_kernel build
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/AxiomCheck.lean
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean
```

### Optional Large Pure-Kernel Lean Certs (`Petersen^+ = 34`, `W_6^+`, `K_{3,4}^+`, `Oct^+`, `PriorCerts`)
Download `lean-p4-generated-certs.tar.gz` (33 MB) from **[Release `v1.1.0`](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.1.0)**:
```bash
gh release download v1.1.0 -p lean-p4-generated-certs.tar.gz -D /tmp
tar -xzf /tmp/lean-p4-generated-certs.tar.gz -C lean/fc_kernel/
lake --dir lean/fc_kernel build FcKernel.P4_AxiomCheck
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean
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
