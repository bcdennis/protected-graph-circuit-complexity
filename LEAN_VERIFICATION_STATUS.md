# Lean 4 vs. Non-Lean Verification Status Matrix

This file provides a single, candid ledger of **every theorem, certificate, and computational check** across this consolidated repository — including all three prior tracks (`r34-s4-50-certs`, `r34-circuit-bounds`, and `ladder-doubling-s10-s20-certs`) — explicitly separating what is **machine-checked in pure Lean 4.36.0** from what is **NOT yet verified in Lean 4**.

> **Global Basis Boundary:** Every lower bound across all tiers holds strictly in the **free-complement De Morgan basis** $B$ (`FC` / $U_2$: 2-input `AND`/`OR` with free negations), the **counted De Morgan basis** $C$, and/or the **monotone basis** $B_{\text{mon}}$. **No lower bounds are claimed in the full binary basis $B_2$ (`XOR`/`XNOR`).**

---

## 1. Verified in Pure Lean 4.36.0 (`Init`/`Std` Only, `0 sorry`, `0 native_decide`)

Every item below compiles cleanly in Lean 4.36.0 (`lake build` `EXIT 0`, `559` total Lake jobs across `lean/fc_ladder/` and `lean/fc_kernel/`) and passes `#print axioms` using **only** subsets of `{propext, Classical.choice, Quot.sound}`:

| Result / Theorem | Exact Statement | Lean 4 Module & Identifier | Prior Track Subsumed / Upgraded |
|---|---|---|---|
| **All-$k$ Kupitz Ladders** | $\forall k \ge 1,\; B(F_k)=C(F_k)=B_{\text{mon}}(F_k)=7k-5 \;\land\; B(P_k)=C(P_k)=B_{\text{mon}}(P_k)=7k-2$ | [`lean/fc_ladder/FcLadder/AllKLadders.lean`](lean/fc_ladder/FcLadder/AllKLadders.lean) (`all_k_ladders_exact`) | Subsumes `S(10)=65..S(20)=135` (`ladder-doubling-s10-s20-certs`) & `F_3=16` (`r34-circuit-bounds`) |
| **Theorem 1: Star-Attachment** | $B(f_{G_r^+}) = B(f_{T_0^+})+3r+2$ and $B(f_{G_r^+}|_{x_u=0}) = B(f_{T_0^+})+3r+1$ ($\forall r \ge 1$) | [`lean/fc_ladder/FcLadder/StarAttach.lean`](lean/fc_ladder/FcLadder/StarAttach.lean) & [`lean/fc_kernel/FcKernel/StarAttach.lean`](lean/fc_kernel/FcKernel/StarAttach.lean) | New |
| **Theorem 2: All Forests & Trees** | $\forall$ forest $T$ ($|V|\ge 1$), $B = C = B_{\text{mon}} = \Phi(T) = 2|E|+|V|-1-\nu(T)$ | [`lean/fc_ladder/FcLadder/Forests.lean`](lean/fc_ladder/FcLadder/Forests.lean) (`theorem2_forests_exact`) | New |
| **Theorem 3: All $\Delta \le 2$ Graphs** | $\forall G$ with $\Delta(G) \le 2$, $B = C = B_{\text{mon}} = \Phi(G)$ | [`lean/fc_kernel/FcKernel/Theorem3.lean`](lean/fc_kernel/FcKernel/Theorem3.lean) (`theorem_3_delta_le_2`) | New |
| **Theorem 4: All Single-Hub Unicyclic $C_m \cdot T$** | $\forall m \ge 3$, tree $T$, $B = C = B_{\text{mon}} = \Phi(C_m \cdot T)$ (incl. Lemmas 4A, 4B, 4C) | [`lean/fc_kernel/FcKernel/Theorem4.lean`](lean/fc_kernel/FcKernel/Theorem4.lean) (`theorem_4_single_hub_unicyclic`, `theorem_4_rooted_tree`) | New |
| **Matching-Factorization Monotone UBs** | Universal monotone UBs for `protectedFn G` and `coverFn G` | [`lean/fc_kernel/FcKernel/Graph.lean`](lean/fc_kernel/FcKernel/Graph.lean) (`protectedFn_monUB`, `coverFn_monUB_of_matching`) | Formalizes matching UB from `r34-circuit-bounds/matching-ub-parity/` |
| **Reflective `FC` Kernel Soundness & Amplification** | `PIN_1`, `SPLIT_2`, `ESS`, `NON_RO` (`isReadOnceCNF`), guarded `F1_PAIR_{NN,CN,NC,CC}` + 4-gate regression, `FIRST_GATE` (`km=1..14`, Rules A/B/C), `DAG_DESCENT_FG`, Lemmas P1–P4 (incl. Split-Polarity `lemma_P3`), Theorems 5 / 5B / Hybrid | [`lean/fc_kernel/FcKernel/`](lean/fc_kernel/FcKernel/AxiomCheck.lean) (`Rules`, `CNF`, `Graph`, `Q3Cover19Rules`, `DagDescent`) | Formalizes Split-Polarity Lemma 1 & guarded $r=2$ `F1_PAIR` rules from `r34-circuit-bounds` |
| **Bare $\text{COVER}(Q_3) = 19$ & All 256 Partial 3-Cubes** | $B(\text{COVER}(Q_3)) = C = B_{\text{mon}} = 19$ and $\forall S \subseteq \{0..7\}, B(f_{Q_3, S}) = 19 + |S|$ | [`lean/fc_kernel/FcKernel/Q3Cover19.lean`](lean/fc_kernel/FcKernel/Q3Cover19.lean) (`B_COVER_Q3_eq_19`, `B_Q3_partial_exact`, `B_Q3_plus_eq_27_direct`) | Strictly upgrades `COVER(Q_3) >= 18` from `r34-circuit-bounds` |
| **11 Protected Polyhedra (up to 21 vars)** | $K_4^+(13), K_{2,3}^+(14), W_4^+(18), \text{Prism}^+(20), K_{3,3}^+(20), K_5^+(22), W_5^+(22), (Q_3-e)^+(25), Q_3^+(27), M_8^+(27), \text{Grid}_{3\times 3}^+(28)$ | [`lean/fc_kernel/FcKernel/Landmarks.lean`](lean/fc_kernel/FcKernel/Landmarks.lean) & [`LandmarksPhase3.lean`](lean/fc_kernel/FcKernel/LandmarksPhase3.lean) | New |

---

## 2. NOT Yet Verified in Lean 4 (Complete Gap Ledger)

Everything below is **NOT formalized or replayed inside Lean 4**. Each entry lists its actual current verification tier, source path, and trust boundary:

### 2.1 From `r34-s4-50-certs` & `r34-circuit-bounds/s4-lower-bound/`
| Item | Status | Current Verification Tier | Location |
|---|---|---|---|
| **`50 ≤ C(S_4) ≤ 56`** (`B(COVER(Q_4)) ≥ 48`, `B_mon(COVER(Q_4)) ≥ 49`, `211,640`-decl JSONL certs) | ❌ **Not Lean-verified** | Standalone zero-dependency Python verifier (`verify_cert.py`) + C++20 generator (`gen_s4_50_cert.cpp`); `.jsonl.gz` certs on [`r34-s4-50-certs` v1.0.0](https://github.com/bcdennis/r34-s4-50-certs/releases/tag/v1.0.0) | [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/) |
| **Monotone 5-Gate Dichotomy Lemma (Lemma 2)** & Kupitz 1-NOT isolation assembly for `C(S_4) ≥ 50` | ❌ **Not Lean-verified** | Exhaustive small-circuit Python test (`test_lemmas_exhaustive.py`: 256 FC3 + 144 MON4, 0 violations) + human proof | [`prior_tracks/r34-circuit-bounds/s4-lower-bound/test_lemmas_exhaustive.py`](prior_tracks/r34-circuit-bounds/s4-lower-bound/test_lemmas_exhaustive.py) |
| **Depth-4 `Aut(Q_4)` obstruction diagnostics & 54-gate UB healing search** | ❌ **Not Lean-verified** | Empirical C++ diagnostic scripts (`push_s4_51.cpp`, `diag_s4_51.cpp`, `check_mon_q4_50.cpp`, `ub_q4_heal.cpp`) | [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/) |

### 2.2 From `ladder-doubling-s10-s20-certs`
| Item | Status | Current Verification Tier | Location |
|---|---|---|---|
| **Compositional Direct-Sum Potential Theorem `P(A)`** & `mode = 2` / `mode = 10` certificate verifiers | ❌ **Not Lean-verified** *(headline $B(F_k) = 7k-5$ IS independently Lean-verified in `lean/fc_ladder/`)* | Standalone Python (`verify_strong_ds.py` for `S(10)..S(15)` `m10`, `S(10)..S(14)` `m2`) + C++20 / OpenMP (`S(10)..S(20)`, up to `16.31M` decls); `.txt.gz` certs on [`ladder-doubling-s10-s20-certs` v1.0.0](https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/tag/v1.0.0) | [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) |
| **Double-pendant `D_unbal(k-2)` / `D_bal(k-2)` lower bounds, 48 ROBDD irredundancy witnesses (`k=10..21`), & exact parity-flip count `2^k`** | ❌ **Not Lean-verified** | Standalone Python exact ROBDD checker (`witness_k.py`) + C++20 provers | [`prior_tracks/ladder-doubling-s10-s20-certs/witnesses_robdd/`](prior_tracks/ladder-doubling-s10-s20-certs/witnesses_robdd/) |

### 2.3 From `r34-circuit-bounds` (Other Modules)
| Item | Status | Current Verification Tier | Location |
|---|---|---|---|
| **Double-Pendant Parity Dichotomy** ($D_{\text{same}}(2m) \le 14m, D_{\text{opp}}(2m+1) \le 14m+7$), $C_4$ gadget exact DFS, & 71-graph tightness classification | ❌ **Not Lean-verified** *(general matching UB IS Lean-verified)* | Exhaustive $2^n$ Python truth tables (`verify_matching_ub.py`) + C++ (`test_c4_gadgets.cpp`) + `graph_features.json` | [`prior_tracks/r34-circuit-bounds/matching-ub-parity/`](prior_tracks/r34-circuit-bounds/matching-ub-parity/) |
| **10-node Universal Rung-Extension JSONL verifier & Fanout-1 Triple Cascade ($r=3$) DAG audit** | ❌ **Not Lean-verified** *(all-$k$ ladder theorem & guarded $r=2$ `F1_PAIR` ARE Lean-verified)* | Standalone Python verifiers (`verify_universal_u.py`, `falsify_f1t.py`, `test_fanout1_pair.py`) — all pass in `verify_all.sh` (`EXIT 0`) | [`prior_tracks/r34-circuit-bounds/universal-rung-extension/`](prior_tracks/r34-circuit-bounds/universal-rung-extension/) & [`fanout1-cascade-q3/`](prior_tracks/r34-circuit-bounds/fanout1-cascade-q3/) |

### 2.4 From Summit Phase 3 (`verifiers/climber/` & `docs/`)
| Item | Status | Current Verification Tier | Location |
|---|---|---|---|
| **6 Larger Protected Polyhedra:** $\text{Octahedron}^+(26)$, $K_{3,4}^+(27)$, $W_6^+(27)$, $(Q_3+\text{space diag})^+(29)$, $(Q_3+\text{face diag})^+(29)$, **$\text{Petersen}^+(34)$ (25 vars)** | ❌ **Not Lean-verified** | Standalone Python kernel verifiers (`verify_all_climber_certs.py`, `verify_batch3.py`: `1,123,479` steps, `EXIT 0`; raw `.cert`s on `v1.0.0` Release) | [`verifiers/climber/`](verifiers/climber/) |
| **5 Base Certs `K_4 + r*w_0` ($r=1..5$), `COVER(5-Prism) ≥ 23`, `COVER(Grid3x4) ≥ 25`** | ❌ **Not Lean-verified** | Standalone Python kernel verifier (`verify_batch3.py`, `EXIT 0`) | [`verifiers/climber/verify_batch3.py`](verifiers/climber/verify_batch3.py) |
| **Universal Disjoint-`NON_RO` Conjunction Theorem & Theorems 6–10 + Cor 10A** (All Pseudoforests/Unicyclic, Roses, Barbells, $d \ge 3$ Hubs & All $K_4 \cdot T$, $B(\text{COVER}(Q_3)\land \text{COVER}(Q_3))\ge 38$, direct $B(\text{COVER}(Q_4))\ge 47$) | ❌ **Not Lean-verified** | Adversarially audited human proofs ([`docs/AUDIT_REPORT.md`](docs/AUDIT_REPORT.md)) + mechanical Python replays (`verify_climber_human_proofs.py`, `audit_climber_deep.py`) + 314.8B-circuit C++ falsification (`fp_hunter.cpp`, 0 violations) | [`docs/PROOF_COVER_Q3_19.md`](docs/PROOF_COVER_Q3_19.md), [`docs/climber_theorems_proof.md`](docs/climber_theorems_proof.md) |

---

## 3. Mathematically Open Problems (Unsolved Across All Tiers)

- **Full binary basis $B_2$ (`XOR`/`XNOR`):** All lower bounds here are in $B$ (`FC`/$U_2$), $C$, and $B_{\text{mon}}$.
- **$B(K_6^+)$:** Currently bounded in $\{31, 32\}$ ($\Phi(K_6) = 32$).
- **Closing `C(S_4)` beyond 50:** $50 \le C(S_4) \le 56$ remains open (raising `B(COVER(Q_4))` from `48` to `49` / `C(S_4)` to `51` is currently blocked by Depth-4 `Aut(Q_4)` orbits and $B(\text{COVER}(Q_4)|_{e=1}) \le 42$).
- **Exact $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3))$:** Currently bounded in $\{38, 39\}$ (blocked by $B(Q_{3,e0}) \in \{16, 17\}$).
- **Infinite families beyond Theorems 8–10:** General multi-cut-vertex cactus graphs and arbitrary $3 \times k$ grids ($k \ge 4$).
