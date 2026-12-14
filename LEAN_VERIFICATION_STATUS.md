# Lean 4 Verification Ledger (`221` Pure Lean 4.36.0 Theorems)

**Standard:** Pure Lean 4.36.0 (`Init`/`Std` only, zero Mathlib), `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.

## 1. Pure Lean 4.36.0 Kernel Proofs (`221` Axiom-Checked Headline Theorems)

| Audit File | Theorems | Scope |
|---|---:|---|
| [`lean/fc_ladder/AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean) | 9 | All-$k$ Kupitz ladders ($F_k = 7k-5, P_k = 7k-2$), Theorem 1 Star-Attachment, Theorem 2 All Forests & Trees |
| [`lean/fc_kernel/FcKernel/AxiomCheck.lean`](lean/fc_kernel/FcKernel/AxiomCheck.lean) | 58 | Reflective `FC` kernel soundness, Rules A/B/C, `DAG_DESCENT_FG`, Theorems 1, 3 ($\Delta \le 2$), 4 (single-hub unicyclic), 5/5B/Hybrid, bare `COVER(Q_3)=19`, all 256 partial 3-cubes, 11 protected polyhedra ($K_4^+$..$\mathrm{Grid}_{3\times 3}^+$) |
| [`lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean) | 49 | Universal Disjoint-`NON_RO`, Theorems 6–10 (all pseudoforests/unicyclic, roses, barbells, $d \ge 3$ hubs), Monotone 5-Gate Dichotomy, Kupitz 1-NOT Isolation & `C(S_4) >= 48` / `50`, Direct-Sum `P(A)`, Double-Pendant Parity UBs, `Oct^+`, `K_{3,4}^+`, `W_6^+`, `Petersen^+ = 34`, `PriorCerts` |
| [`lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean) | 53 | Exact Fanout-1 Cascade Threshold $F(r)$ (LB + tight DAG), $2r$ Semantic Cascade + JNC IFF, All Bare Cycles $C_n$ & Bare Paths $P_n$, `BASE_E2_COLLAPSE`, Attachment Zoo & Bridge-$C_4$ $7/8$ separation, Bare Spiders $2/3$ & Radius-2 Trees, **Full-$B_2$ (`XOR`) $\delta \ge 2$ $> 1/2$ barrier**, Clique Corona $\delta=1 \to 0$, $C_4$ read-once uniqueness, Prism/Möbius Parity Twist Dichotomy, `MON_OR_UNIT_PIVOT` soundness, Even-Cycle Petals `+5q-1`, $K_{2,5}^+=24$, $B_5^+=26$, $K_{2,m}^+ \ge 4m+4$, $B_m^+ \ge 4m+6$ |
| [`lean/fc_kernel/FcKernel/Phase6AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase6AxiomCheck.lean) | 52 | **Full Corollary 10A** (ALL $K_4 \cdot T$ for any rooted tree $T$ at any vertex of $K_4$, replaying `K4_{4,5}w0_x0`), **17th & 18th Polyhedra** (`(Q_3+space diag)^+ = 29`, `(Q_3+face diag)^+ = 29` — closing **18/18** polyhedra), **All 8/8 Connected Cubic Graphs $n \le 8$** in $B_{\mathrm{mon}}$ (incl. `Wagner M_8 = 19` and 3 other 8v cubics), bare `Diamond = 7`, `K_4 = 9`, `Two_C4_bridge = 11 < 13`, 4 LRAT base-LB certs, **Proven-Sound `S_4` Certificate Checker** (`checkS4FcCert_sound`, `checkS4MonCert_sound`, `s4_counted_not_ge_50_of_checked_certs`), **Proven-Sound RUP/LRAT Checker & Circuit Bridge** (`checkLrat_sound`, `circuit_encoding_unsat_implies_lb`, `orbit_lrat_unsat_implies_*`) |

## 2. Compiled Proven-Sound Lean 4 Binary Execution (Zero Python in TCB)

| Item | Verification Method & TCB Boundary | Location |
|---|---|---|
| `50 ≤ C(S_4) ≤ 56` (`cert_s4_fc48.jsonl` & `cert_s4_mon49.jsonl`, `211,640` decls each, `506 MB` total) | Step checkers (`checkS4FcStep_sound`, `checkS4MonStep_sound`) and assembly (`s4_counted_not_ge_50_of_checked_certs`) are **100% pure Lean 4 kernel proved**. Both real 253 MB certificates (`SHA-256` verified) pass the compiled native Lean 4 executable `lake exe check_s4_cert` in **`18.4s`** (`1,341,372` FC + `670,686` MON `FIRST_GATE` cases, zero Python in TCB; execution trusts Lean's C compiler + `P6_CheckS4Main` JSONL parser rather than kernel `rfl`). | [`lean/fc_kernel/FcKernel/P6_S4Checker.lean`](lean/fc_kernel/FcKernel/P6_S4Checker.lean), [`lean/fc_kernel/P6_CheckS4Main.lean`](lean/fc_kernel/P6_CheckS4Main.lean) |

## 3. Remaining External Execution Boundary

| Item | Status & Reason | Location |
|---|---|---|
| 3 LRAT-only bare graphs: `F_{3,bare} = 10` (FC/MON), `Book B_3 = 11` (MON) / `>= 10` (FC), `K_{2,3} = 9` (71 trimmed-LRAT proofs, `15.83M` RUP steps, `9.4 GB` uncompressed) | RUP/LRAT checker soundness and circuit-encoding bridge (`P6_LratChecker.lean`) + all 4 base-LB certs (`c6_bare_fc_7`, `k4_bare_fc_8`, `k23_bare_fc_8`, `f3_bare_fc_9`) + bare `K_4 = 9` & `C_6 = 8` are **100% pure Lean 4 kernel proved**. Replaying the `9.4 GB` LRAT proof archive itself remains external (`verify_lrat_{mon,fc}_exact.py`). | [`lean/fc_kernel/FcKernel/P6_LratChecker.lean`](lean/fc_kernel/FcKernel/P6_LratChecker.lean), [`prior_tracks/r34-rounds-3-to-6/round5/r5_q3/`](prior_tracks/r34-rounds-3-to-6/round5/r5_q3/) |
| Legacy `S(10)..S(20)` ROBDD files (`k = 10..21`) & `F_7 = 44` v4 cert | **Mathematically subsumed** by pure Lean 4 all-$k$ proof `FcLadder.all_k_ladders_exact` ($B(F_k) = 7k - 5$ for every $k \ge 1$) and `PriorTrackLemmas.direct_sum_potential_P`; raw historical ROBDD artifacts remain Python/C++. | [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) |
| Empirical diagnostics (`fp_hunter.cpp` 314.8B-circuit falsifier, 183-graph census, $C_4$ gadget DFS, $r=3$ DAG audit, 54-gate UB healing) | Non-theorem empirical searches & falsification diagnostics (C++ / Python). | [`verifiers/audit/`](verifiers/audit/), [`prior_tracks/`](prior_tracks/) |
