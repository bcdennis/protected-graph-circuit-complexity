# Lean 4 vs. Non-Lean Verification Ledger (`169` Pure Lean 4.36.0 Theorems)

**Standard:** Pure Lean 4.36.0 (`Init`/`Std` only, zero Mathlib), `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.

## 1. Pure Lean 4.36.0 Axiom-Check Entry Points (`169` Headline Theorems)

| Audit File | Theorems | Scope |
|---|---:|---|
| [`lean/fc_ladder/AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean) | 9 | All-$k$ Kupitz ladders ($F_k = 7k-5, P_k = 7k-2$), Theorem 1 Star-Attachment, Theorem 2 All Forests & Trees |
| [`lean/fc_kernel/FcKernel/AxiomCheck.lean`](lean/fc_kernel/FcKernel/AxiomCheck.lean) | 58 | Reflective `FC` kernel soundness, Rules A/B/C, `DAG_DESCENT_FG`, Theorems 1, 3 ($\Delta \le 2$), 4 (single-hub unicyclic), 5/5B/Hybrid, bare `COVER(Q_3)=19`, all 256 partial 3-cubes, 11 protected polyhedra ($K_4^+$..$\mathrm{Grid}_{3\times 3}^+$) |
| [`lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean) | 49 | Universal Disjoint-`NON_RO`, Theorems 6–10 (all pseudoforests/unicyclic, roses, barbells, $d \ge 3$ hubs), Monotone 5-Gate Dichotomy, Kupitz 1-NOT Isolation & `C(S_4) >= 48` / `50`, Direct-Sum `P(A)`, Double-Pendant Parity UBs, `Oct^+`, `K_{3,4}^+`, `W_6^+`, `Petersen^+ = 34`, `PriorCerts` |
| [`lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean`](lean/fc_kernel/FcKernel/Phase5AxiomCheck.lean) | 53 | Exact Fanout-1 Cascade Threshold $F(r)$ (LB + tight DAG), $2r$ Semantic Cascade + JNC IFF, All Bare Cycles $C_n$ & Bare Paths $P_n$ (correcting Round-3 even-$n$ prose typo `⌊3n/2⌋-4` $\to$ `⌊3(n-3)/2⌋`), `BASE_E2_COLLAPSE`, Attachment Zoo & Bridge-$C_4$ $7/8$ separation, Bare Spiders $2/3$ & Radius-2 Trees, **Full-$B_2$ (`XOR`) $\delta \ge 2$ $> 1/2$ barrier**, Clique Corona $\delta=1 \to 0$, $C_4$ read-once uniqueness, Prism/Möbius Parity Twist Dichotomy, `MON_OR_UNIT_PIVOT` soundness, Even-Cycle Petals `+5q-1`, $K_{2,5}^+=24$, $B_5^+=26$, $K_{2,m}^+ \ge 4m+4$, $B_m^+ \ge 4m+6$ |

## 2. Items Verified Outside Lean 4 (Python / C++ / LRAT Only)

| Item | Current Verification | Location |
|---|---|---|
| `cert_s4_fc48.jsonl` & `cert_s4_mon49.jsonl` (`211,640` decls, `50 ≤ C(S_4) ≤ 56`) | Python `verify_cert.py` + C++20 *(all lemmas + unconditional `C(S_4) >= 48` are in Lean 4)* | [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/) |
| $(Q_3+\text{space diag})^+ = 29$, $(Q_3+\text{face diag})^+ = 29$, `K4_{4,5}w0_x0` | Python kernel (`verify_all_climber_certs.py`, `verify_batch3.py`) | [`verifiers/climber/`](verifiers/climber/) |
| 71 Trimmed-LRAT proofs (`15.83M` RUP steps): bare $F_3=10$ (FC/MON), $\mathrm{Book}\ B_3=11$ (MON) / $\ge 10$ (FC), $K_{2,3}=9$, $C_6=8$ | Pure Python LRAT RUP verifiers (`verify_lrat_{mon,fc}_exact.py`) | [`prior_tracks/r34-rounds-3-to-6/round5/r5_q3/`](prior_tracks/r34-rounds-3-to-6/round5/r5_q3/) |
| 8/8 connected cubic graphs $n \le 8$ (`M_8 = 19`) v5 MON certs & `F_7 = 44` v4 cert | Python (`verify_cert_v5_mon_pivot.py`, `verify_cert_v4.py`) *(rule `MON_OR_UNIT_PIVOT` is in Lean 4)* | [`prior_tracks/r34-rounds-3-to-6/round5/`](prior_tracks/r34-rounds-3-to-6/round5/) |
| `S(10)..S(20)` raw `mode=2`/`mode=10` certs & 48 ROBDD witnesses (`k=10..21`) | Python / C++20 / ROBDD *(all-$k$ $B(F_k)=7k-5$ and Direct-Sum `P(A)` are in Lean 4)* | [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) |
| Empirical diagnostics (314.8B-circuit `fp_hunter.cpp`, 183-graph census, $C_4$ gadget DFS, $r=3$ DAG audit, Depth-4 `Q_4` / 54-gate UB healing) | Standalone C++ / Python scripts | [`verifiers/audit/`](verifiers/audit/), [`prior_tracks/`](prior_tracks/) |
