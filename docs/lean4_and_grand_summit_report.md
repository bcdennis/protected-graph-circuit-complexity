# Exact De Morgan Circuit Complexity of Protected Graphs & Bare `COVER(Q_3)`: Pure Lean 4.36.0 Formalization and Grand Summit Report

> [!IMPORTANT]
> **Upfront Epistemic Candor, Basis Boundary & Residual Limitations:**
> 1. **Circuit Basis Restriction:** Every lower bound and exact complexity theorem here holds strictly in the **free-complement De Morgan binary basis** $B$ (`FC` / $U_2$: 2-input `AND`/`OR` with free negations), the **counted De Morgan basis** $C$, and the **monotone basis** $B_{\text{mon}}$ ($B(f) \le C(f) \le B_{\text{mon}}(f)$). **Nothing in this report proves lower bounds in the full binary basis $B_2$ (`XOR`/`XNOR`).**
> 2. **Explicit Verification-Tier Separation (No Overclaiming):**
>    - **Tier A — Pure Lean 4.36.0 Kernel (`559` Lake jobs, `67` theorems, `0 sorry`, `0 native_decide`, standard axioms only):** All-$k$ Kupitz ladders $F_k, P_k$; Universal Star-Attachment (Thm 1); ALL Forests/Trees (Thm 2); ALL $\Delta \le 2$ graphs (Thm 3); ALL Single-Hub Unicyclic $C_m \cdot T$ (Thm 4); Amplification Metatheorems (Thm 5, 5B, Hybrid); Rules A/B/C & `DAG_DESCENT_FG`; **Bare $B(\text{COVER}(Q_3)) = 19$ & all $2^8 = 256$ partial 3-cubes**; and **11 protected polyhedra up to 21 variables** ($K_4^+, K_{2,3}^+, W_4^+, \text{Prism}^+, K_{3,3}^+, K_5^+, W_5^+, (Q_3-e)^+, Q_3^+, M_8^+, \text{Grid}_{3\times 3}^+$).
>    - **Tier B — Standalone Python Kernel Verifiers (`EXIT 0`, `1,149,222` verified formal `FC` steps; NOT yet replayed in Lean 4):** 6 larger protected polyhedra — $\text{Octahedron}^+ = 26$, $K_{3,4}^+ = 27$, $W_6^+ = 27$, $(Q_3+\text{space diag})^+ = 29$, $(Q_3+\text{face diag})^+ = 29$, and **$\text{Petersen}^+ = 34$ (25 vars)** — plus the 5 `K_4 + r*w_0` base certs (`r = 1..5`) and bonus bounds `COVER(5-Prism) >= 23`, `COVER(Grid3x4) >= 25`.
>    - **Tier C — Adversarially Audited Human Proofs + Mechanical Replay (NOT yet formalized in Lean 4):** Universal Disjoint-`NON_RO` Conjunction Theorem, Theorem 6, Theorem 7 (Pinned Forest Conjunction), Theorem 8 (ALL Pseudoforests/Unicyclic), Theorem 9 (ALL Roses & Barbells), Theorem 10 + Corollary 10A ($d \ge 3$ Hubs & ALL $K_4 \cdot T$), and direct $B(\text{COVER}(Q_4)) \ge 47$.
>    - **Tier D — Explicitly Open / Unsolved:** Full basis $B_2$; $B(K_6^+) \in \{31, 32\}$; lifting $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3))$ from `38` to `39` (blocked by $B(Q_{3,e0}) \in \{16, 17\}$); lifting $B(\text{COVER}(Q_4))$ from `47` to `49` / $C(S_4) \ge 51$ (blocked by $B(\text{COVER}(Q_4)|_{e=1}) \le 42$ vs. UB `48`); multi-cut-vertex cactus graphs; and $3 \times k$ grids ($k \ge 4$).

---

## 1. Executive Summary

Following Colin N. Kupitz's exact circuit-complexity ladder ([ladder-doubling.html](https://kupitzc.github.io/proofs/ladder-doubling.html)), our autonomous swarm completed a three-pillar ascent — **pure Lean 4.36.0 machine-checked formalization**, **new exact theorems & certified polyhedra**, and **adversarial refereeing with 314.8-billion-circuit falsification testing**:

| Pillar | Concrete Deliverable | Verification Tier & Status |
|---|---|---|
| **Pure Lean 4.36.0 Formalization** | **67 headline theorems** (`33,160` handwritten LOC + `34` replayed `.cert` suites totaling `~51.5k` steps across `559` Lake jobs) in `scratch/lean_ladder/` & `scratch/lean_kernel/` | **Tier A:** `lake build` EXIT `0`, `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ |
| **Bare `COVER(Q_3) = 19` Crown Jewel** | **Exact $B = C = B_{\text{mon}} = 19$** on bare 12-var `COVER(Q_3)` and exact **$19 + |S|$ for all $2^8 = 256$ partially-protected 3-cubes** via Rules A/B/C (`km=10..14`) + **`DAG_DESCENT_FG`** | **Tier A + Tier B:** Pure Lean 4 (`FcKernel.Q3Cover19.B_COVER_Q3_eq_19`, `B_Q3_partial_exact`, `B_Q3_plus_eq_27_direct`) + Python verifier (`3,056` steps, `EXIT 0`) |
| **Infinite Protected-Graph Families** | Exact $B = C = B_{\text{mon}} = \Phi(G) = 2|E|+|V|-1-\nu(G)$ for Kupitz ladders $F_k, P_k$, ALL forests, ALL $\Delta \le 2$, ALL single-hub unicyclic $C_m \cdot T$, ALL pseudoforests/unicyclic, ALL roses & barbells, and ALL $K_4 \cdot T$ | **Tier A** (Ladders, Thms 1–4, Thm 5/5B) + **Tier C** (Thms 6–10, replayed across `498` hairy cycles, `167` reduced hairy cycles, `162` barbells, `77` roses, `48` trees) |
| **17 Exact Certified Protected Polyhedra** | Exact $\Phi(G)$ from $K_4^+ = 13$ through $Q_3^+ = 27$, $\text{Grid}_{3\times 3}^+ = 28$ (21 vars), up to **$\text{Petersen}^+ = 34$ (25 vars)** | **Tier A** (11 protected + bare `COVER(Q_3)`) + **Tier B** (`1,149,222` verified formal `FC` steps, all 4 verifiers `EXIT 0`) |
| **Adversarial Audit & Falsification** | `fp_hunter.cpp` enumerated **314,825,475,402** exact `FC` circuits across `182,378` functions (`n \le 6`): **0 violations**; caught & root-cause-patched **3 concrete defects** across the campaign | [AUDIT_REPORT.md](AUDIT_REPORT.md), [fp_hunter_summary.log](../verifiers/audit/fp_hunter_summary.log) |

---

## 2. Root-Cause Defect Analysis & Structural Regression Tests

Every defect discovered during adversarial review was fixed at its **architectural root** (never papered over downstream) and locked down with a permanent regression check:

1. **Defect A (Milestone 2 Kernel Root Cause — Unguarded `F1_PAIR_CC` Cascade Loophole):**
   - *Root Cause:* When two fanout-1 inputs $(v_1, v_2)$ have controlling assignments $(c_1, c_2)$ whose unique consumers $g_1, g_2$ are both controlling at their successors, $s(g_1) = g_2$ can collapse $g_1, g_2$ into a single cascade unless $f|_{v_1=c_1}$ still depends on $v_2$ and $f|_{v_2=c_2}$ still depends on $v_1$.
   - *Root Fix & Permanent Formal Regression Test:* Enforced the mandatory guard `depends_on(f|_{v_1=c_1}, v_2) ∧ depends_on(f|_{v_2=c_2}, v_1)` directly inside the C++ exporter, Python kernel (`verify_fc_kernel.py`), and Lean 4 kernel (`FcKernel.f1_pair_cc_rule`), AND proved a **formal 4-gate counterexample theorem in Lean 4** (`FcKernel.Landmarks.f1_pair_cc_guard_regression_ub4`, `f1_pair_cc_guard_regression_not_lb5`, `f1_pair_cc_guard_regression_guard_fails`) showing the unguarded rule is mathematically unsound (`B = 4 < 5`) while the guard rejects it!
2. **Defect B (Phase 3 Batch 3 Root Cause — `K24_p` Off-by-One & Unchecked Target Invariant):**
   - *Root Cause:* In `export_batch3_k4t_and_compact.cpp`, `K24_p.cert` was exported with `need = 18` instead of $\Phi(K_{2,4}) = 2(8)+6-1-2 = 19$. For 3-side vertices $u \in K_{3,4}$ ($d(u)=4$), $4 + 18 = 22 = \Phi(K_{3,4}) - 5 < \Phi(K_{3,4}) - 4$, invalidating the Batch 3 compact Theorem 5B proof of $K_{3,4}^+ = 27$ (though Batch 1's direct `K34_p >= 27` cert remained unaffected). This slipped past the first draft of `verify_batch3.py` because the verifier did not compute $\Phi(G)$ independently or check full vertex/edge orbit closure for `Oct`, `K_{3,4}`, and `W_6`.
   - *Root Fix & Structural Regression Hardening:* Re-exported `certs_batch3/K24_p.cert` at exact `need = 19` (`5,017` steps, SHA-256 `a967d25e...`), updated `export_batch3_k4t_and_compact.cpp`, and hardened `verify_batch3.py` to independently compute $\Phi(G)$, reject missing `.cert` files, assert exact `need == Phi` / `Phi - 1` / Thm 5B `COVER` targets, and verify full vertex- and edge-orbit isomorphisms + Theorem 5B inequalities (`[ORBITS+THM5B OK]`, `399,163` steps, `EXIT 0`, coordinator re-run `task-512`).
3. **Defect C (Phase 3 Mathematical Claim Root Cause — False Negative Remark on `subdiv(K_{1,3})`):**
   - *Root Cause:* `climber_theorems_proof.md` §8 (line 227) asserted without proof that pinning the center of subdivided $K_{1,3}$ drops complexity by 2 ($\Phi - 2 = 13 < 14$).
   - *Root Fix & Mechanical Counterproof:* `@proof-auditor` constructed a 4-line counterproof (`PIN_1(x_{u_3}=0)` + `SPLIT_2(x_{w_3})` + `PIN_1(e_3=1)` $\to f_{P_5^+}$ of size 10 on both branches, verified in `audit_climber_deep.py`) proving $B(f_{(\text{subdiv } K_{1,3})^+}|_{x_0=0}) = 14 = \Phi - 1$. The false claim was removed and replaced with the exact distinction between Theorem 7's multi-vertex leaf-neighbor requirement and the true unicyclic obstruction $C_4 + w_0|_{x_2=0} = 10 = \Phi - 2$.
4. **Expositional Edge-Case Fixes (Theorems 7–9):** Patched 3 minor gaps caught by `@proof-auditor` (Thm 7 Case 1 witness when $p \notin S_0$; Thm 8 Step 4 Type 3/4 $s$-even clause, `1+1+(N-4)=N-2` arithmetic, and explicit removal of unpinned $v,z,z' \in S$ from $S_{\text{rem}}$ required for the 2-hub triangle $C_3+w_0+w_1$; Thm 9(2) $r \in \{1,2\}$ leaf-star peeling termination), mechanically replayed across `167` reduced hairy cycles ($m \le 9$, `1,882` checks) and `162` barbells ($m,n \in 3..7$) with `0` failures.

---

## 3. Pure Lean 4.36.0 Machine-Checked Formalization (`Tier A`, `Init`/`Std` Only)

Both Lean 4 projects compile offline against Lean 4.36.0 (`Init`/`Std` only, zero Mathlib), pass a full-tree `grep` audit with **0 code occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`, or `unsafe`, and pass `#print axioms` with ONLY subsets of `{propext, Classical.choice, Quot.sound}`.

### 3.1 `FcLadder` ([scratch/lean_ladder/AxiomCheck.lean](../lean/fc_ladder/AxiomCheck.lean)) — `33` Lake Jobs, `9/9` Axiom-Clean Theorems

| Lean Theorem (`FcLadder.*`) | Exact Machine-Checked Statement | Module |
|---|---|---|
| `all_k_ladders_exact` / `_eq` | $\forall k \ge 1,\; B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5 \;\land\; B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$ | [AllKLadders.lean](../lean/fc_ladder/FcLadder/AllKLadders.lean) |
| `theorem1_star_attach_{lb,ub,exact}` | Universal Protected Star-Attachment: $B(f_{G_r^+}) = B(f_{T_0^+}) + 3r + 2$ and $B(f_{G_r^+}|_{x_u=0}) = B(f_{T_0^+}) + 3r + 1$ ($\forall r \ge 1$) | [StarAttach.lean](../lean/fc_ladder/FcLadder/StarAttach.lean) |
| `theorem2_forests_exact` / `_eq` & `theorem2_trees_exact` / `_eq` | For **every** finite forest (and tree) $T$ ($|V| \ge 1$): $B(f_{T^+}) = C(f_{T^+}) = B_{\text{mon}}(f_{T^+}) = 2|E| + |V| - 1 - \nu(T)$ | [Forests.lean](../lean/fc_ladder/FcLadder/Forests.lean) |

### 3.2 `FcKernel` ([scratch/lean_kernel/FcKernel/AxiomCheck.lean](../lean/fc_kernel/FcKernel/AxiomCheck.lean)) — `526` Lake Jobs, `58/58` Axiom-Clean Theorems

1. **Reflective `FC` Proof-Kernel Soundness & Metatheorems** (`Circuit.lean`, `WireCount.lean`, `Rules.lean`, `CNF.lean`, `Graph.lean`, `Q3Cover19Rules.lean`, `DagDescent.lean`):
   - `master_wire_count_lb`, `pin1_rule`, `split2_rule`, `ess_rule`, `non_ro_rule` (with computable `isReadOnceCNF`), guarded `f1_pair_{nn,cn,nc,cc}_rule` + 4-gate counterexample regression `f1_pair_cc_guard_regression_not_lb5`, `first_gate_rule` (`km=1..9`), `firstGate_km{10,11,13}_sound` & `first_gate_ext_rule` (Rules A/B/C), and **`dag_descent_fg_rule`** (Steps 1–7 topological finite-DAG infinite descent).
   - `lemma_P1_clause`, `lemma_P1_K2`, `lemma_P2_general`, `lemma_P3`, `lemma_P4`, `lemma_P4_both`; universal matching-factorization upper bounds `protectedFn_monUB` & `coverFn_monUB_of_matching`; and **`theorem_5_amplification`**, **`theorem_5B_amplification`**, **`theorem_5_hybrid`**.
2. **Crown Jewel `COVER(Q_3) = 19` & All 256 Partial 3-Cubes** ([Q3Cover19.lean](../lean/fc_kernel/FcKernel/Q3Cover19.lean)):
   - **`B_COVER_Q3_eq_19`**: Pure-kernel replay of the 3,056-step `COVER_Q3_19` certificate + 19-gate matching-factorization monotone UB.
   - **`B_Q3_partial_exact`**: Exact $B(f_{Q_3, S}) = C(f_{Q_3, S}) = B_{\text{mon}}(f_{Q_3, S}) = 19 + |S|$ for every switch subset $S \subseteq \{0,\dots,7\}$ (`256` functions), plus **`B_Q3_plus_eq_27_direct`** (direct 8-step `PIN_1` proof of $Q_3^+ = 27$).
3. **11 Additional Protected Landmark Polyhedra Pure-Kernel Replayed in Lean 4** ([Landmarks.lean](../lean/fc_kernel/FcKernel/Landmarks.lean), [LandmarksPhase3.lean](../lean/fc_kernel/FcKernel/LandmarksPhase3.lean)):
   - `B_K4_plus_eq_13`, `B_K23_plus_eq_14`, `B_W4_plus_eq_18`, `B_Prism_plus_eq_20`, `B_K33_plus_eq_20`, `B_K5_plus_eq_22`, `B_Q3_minus_e_plus_eq_25`, **`B_Q3_plus_eq_27`**, **`B_W5_plus_eq_22`**, **`B_M8_plus_eq_27`**, **`B_Grid3x3_plus_eq_28`** (21 vars via Hybrid Theorem 5/5B).
4. **Infinite Protected-Graph Families** ([StarAttach.lean](../lean/fc_kernel/FcKernel/StarAttach.lean), [Theorem3.lean](../lean/fc_kernel/FcKernel/Theorem3.lean), [Theorem4.lean](../lean/fc_kernel/FcKernel/Theorem4.lean)):
   - `theorem_1_star_attach` / `_exact`, `pathGraph_exact`, **`theorem_3_delta_le_2`** (ALL $\Delta \le 2$), **`lemma_4A_even_cycle_pin`**, **`lemma_4B_even_cycle_pendant`**, **`lemma_4C_zero_slack_dag_cycle`**, **`theorem_4_single_hub_unicyclic`** & **`theorem_4_rooted_tree`** (ALL single-hub unicyclic $C_m \cdot T$).

---

## 4. Phase-3 Theoretical Breakthroughs & 17 Exact Certified Polyhedra

### 4.1 Exact Bare $B(\text{COVER}(Q_3)) = 19$ & Universal Disjoint-`NON_RO` ([PROOF_COVER_Q3_19.md](PROOF_COVER_Q3_19.md))
- **Rules A (`km=10`), B (`km=11,12`), C (`km=13,14`)** kill the `Parallel` first-gate orbit via `B(Q3_par00) >= 14` (`221` steps).
- **`DAG_DESCENT_FG` (Steps 1–7)** kills the `Adjacent` first-gate orbit: every surviving first gate $g = x \lor y$ forces $\text{fo}(g)=1 \to s(g) = g \land K(g)$ with $K(g)$ an internal gate of $\text{fo}(K(g)) \ge 2$; choosing $g_1$ minimizing $\text{topo}(K(g_1))$ and taking minimal ancestor $g_2 \in F$ of $K(g_1)$ yields $\text{topo}(K(g_2)) < \text{topo}(s(g_2)) \le \text{topo}(K(g_1))$, contradicting DAG finiteness.
- **Universal Disjoint-`NON_RO` Conjunction Theorem (10 lines, Tier C):** For arbitrary (even non-monotone) disjoint $f(\mathbf{a})$ ($N$ essential vars, non-read-once) and $h(\mathbf{b})$, $B(f \land h) \ge B(h) + N + 1$, lifting $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 38$ (vs. 39-gate UB) and $B(\text{COVER}(Q_4)) \ge 47$.

### 4.2 Infinite Families Beyond Single-Hub Unicyclic ([climber_theorems_proof.md](climber_theorems_proof.md), Tier C)
- **Theorem 6:** 6-line elementary $B(h \land K(F_1)) = B(h) + 8$, exact $B(\text{COVER}(C_{2k+1})) = 3k+1$, and universal disjoint-union composition with $F_k, P_k$.
- **Theorem 7 (Pinned Forest Conjunction):** $B(h \land f_{T^+}|_{x_S = 0}) = \beta(h) + \Phi(T) - |S|$ for valid leaf-adjacent hub sets $S$.
- **Theorem 8 (ALL Protected Unicyclic Graphs & ALL Protected Pseudoforests):** Bypasses $C_4 + w_0|_{x_2=0} = 10 = \Phi - 2$ via Lemma P4.
- **Theorem 9 (ALL Protected Roses & ALL Protected Barbells):** Exact $\Phi(G)$ for all $C_{m_1}\cdots C_{m_k} \cdot T$ and all $C_m - e^* - C_n$.
- **Theorem 10 & Corollary 10A ($d \ge 3$ Hub Stability & ALL $K_4 \cdot T$):** For any degree-$d$ hub ($d \ge 3$) with $r \ge 4d - 6$ leaves, wire-counting ($|G_{\text{out}}| \le 2d-4$) + slot-counting force a finite-DAG cycle; paired with 5 kernel-verified `K4_{1..5}w0_x0` certs (`186,988` steps), this settles exact $\Phi(K_4 \cdot T)$ for **all trees $T$ glued to $K_4$**.

### 4.3 Complete Registry of 17 Exact Protected Polyhedra (+ Bare `COVER(Q_3)`)

| # | Graph Function | Vars | Exact $B = C = B_{\text{mon}}$ | Cert Method | Verified Steps | Verification Tier |
|---|---|---:|---:|---|---:|---|
| 0 | **Bare $\text{COVER}(Q_3)$** | **12** | **19** | Rules A/B/C + `DAG_DESCENT_FG` | 3,056 | **Tier A (Lean 4)** + Tier B |
| 1 | $K_4^+$ | 10 | **13** | Thm 5 + `COVER(K_4) >= 9` | 150 | **Tier A (Lean 4)** + Tier B |
| 2 | $K_{2,3}^+$ | 11 | **14** | Thm 5 + `COVER(K_{2,3}) >= 9` | 37 | **Tier A (Lean 4)** + Tier B |
| 3 | $W_4^+$ | 13 | **18** | Thm 5 + 2 edge orbits | 2,175 | **Tier A (Lean 4)** + Tier B |
| 4 | $\text{Prism}^+$ ($K_3 \square K_2$) | 15 | **20** | Thm 5 + 2 edge orbits | 1,622 | **Tier A (Lean 4)** + Tier B |
| 5 | $K_{3,3}^+$ | 15 | **20** | Thm 5 + 1 edge orbit | 2,004 | **Tier A (Lean 4)** + Tier B |
| 6 | $K_5^+$ | 15 | **22** | Direct single cert (`K5_p`) | 13,651 | **Tier A (Lean 4)** + Tier B |
| 7 | $W_5^+$ (5-Wheel) | 16 | **22** | Thm 5 + 2 edge orbits | 5,779 | **Tier A (Lean 4)** + Tier B |
| 8 | $(Q_3 - e)^+$ | 19 | **25** | Thm 5 + 3 edge orbits | 6,419 | **Tier A (Lean 4)** + Tier B |
| 9 | $\text{Octahedron}^+$ ($K_{2,2,2}$) | 18 | **26** | Compact Thm 5B (`49,930`) & Direct (`119,491`) | 49,930 | **Tier B** (Python kernel) |
| 10 | **$Q_3^+$ (3-Cube)** | **20** | **27** | **Both** Thm 5 (`5,637`) **&** 8-step `PIN_1` from `COVER(Q_3)=19` | 3,056 / 5,637 | **Tier A (Lean 4)** + Tier B |
| 11 | $M_8^+$ (Möbius ladder $V_8$) | 20 | **27** | Thm 5 + 2 edge orbits | 14,501 | **Tier A (Lean 4)** + Tier B |
| 12 | $K_{3,4}^+$ | 19 | **27** | Direct Batch 1 (`166,626`) & Patched Thm 5B (`51,341` w/ `K24_p=19`) | 51,341 / 166,626 | **Tier B** (Python kernel) |
| 13 | $W_6^+$ (6-Wheel) | 19 | **27** | Patched Thm 5B (`83,524`) & Direct (`114,897`) | 83,524 | **Tier B** (Python kernel) |
| 14 | **$\text{Grid}_{3\times 3}^+$ ($P_3 \square P_3$)** | **21** | **28** | Hybrid Thm 5/5B | **5,688** | **Tier A (Lean 4)** + Tier B |
| 15 | $(Q_3 + \text{space diag})^+$ | 21 | **29** | Thm 5B + 4 edge orbits | 67,173 | **Tier B** (Python kernel) |
| 16 | $(Q_3 + \text{face diag})^+$ | 21 | **29** | Thm 5B + 4 edge orbits | 166,844 | **Tier B** (Python kernel) |
| 17 | **$\text{Petersen}^+$** | **25** | **34** | Thm 5B + 14 Thm 1/8 leaves + `COVER(Petersen) >= 24` | 88,465 | **Tier B** (Python kernel) |

---

## 5. Trust Boundary, Unexercised Paths & From-Scratch Reproduction

### 5.1 Trust Boundary & Unexercised Paths
- **Tier A Trust Base:** Only Lean 4.36.0's trusted kernel + standard axioms `{propext, Classical.choice, Quot.sound}`. No `native_decide` (the code generator/compiler is NOT in the trust base), no Mathlib, no external SAT/SMT solver.
- **Tier B Trust Base:** Python 3 interpreter + standalone certificate verifiers (`verify_fc_kernel.py`, `verify_q3_19_kernel.py`, `verify_all_climber_certs.py`, `verify_batch3.py`).
- **Exhaustive Falsification Coverage & Limits (`fp_hunter.cpp`):** Enumerated **314,825,475,402** exact `FC` circuits across `182,378` exact functions (`n=4 K<=8` all/non-monotone, `n=5 K<=8` monotone, `n=6 K<=7` monotone; `8,741,522` per-quad `km=1..14` checks covering Rules A/B/C; `1,144,824` Lemma P4 hits; `55,734`/`18,810` Disjoint-`ESS`/`NON_RO` hits; `57,684` structural premise hits for Rules A, B, and `DAG_DESCENT_FG`) with **0 violations**. **Unexercised by `fp_hunter`:** functions on $n \ge 7$ variables and non-monotone functions on $n \ge 5$ (those are covered mathematically by the proofs in Lean 4 / `AUDIT_REPORT.md`, not exhaustive enumeration).
- **Failure / Rollback Note:** All Lean 4 proofs, reports, and verifiers are self-contained in this repository. Any `.cert` file can be regenerated deterministically from its corresponding `.cpp` exporter.

### 5.2 From-Scratch Reproduction Commands & SHA-256 Digests

```bash
# 1. Pure Lean 4.36.0 rebuild & axiom check (FcKernel: 526 jobs, 58 theorems)
lake --dir lean/fc_kernel build
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/AxiomCheck.lean

# 2. Pure Lean 4.36.0 rebuild & axiom check (FcLadder: 33 jobs, 9 theorems)
lake --dir lean/fc_ladder build
lake --dir lean/fc_ladder env lean lean/fc_ladder/AxiomCheck.lean

# 3. Standalone Python kernel verifiers (1,149,222 formal FC steps total, all EXIT 0)
python3 verifiers/milestone2/verify_fc_kernel.py
python3 verifiers/cover_q3_19/verify_q3_19_kernel.py
python3 verifiers/climber/verify_all_climber_certs.py
python3 verifiers/climber/verify_batch3.py
```

| Artifact / Script | Role | SHA-256 |
|---|---|---|
| [FcKernel/AxiomCheck.lean](../lean/fc_kernel/FcKernel/AxiomCheck.lean) | 58-theorem Lean 4.36.0 axiom verification (`EXIT 0`) | `0f846aace28893b0ebe0fcda6d55dec50a1408ea4d6307ccd53157bb7d9824c5` |
| [FcKernel/Q3Cover19.lean](../lean/fc_kernel/FcKernel/Q3Cover19.lean) | Lean 4 `B(COVER(Q_3))=19` & 256 partial 3-cubes | `ca7b2d32dcec446dbcc1c5095fc7b3903f1030b60147123e55f27ae540c906b0` |
| [FcKernel/Landmarks.lean](../lean/fc_kernel/FcKernel/Landmarks.lean) | Lean 4 21-cert replay ($K_4^+$..$Q_3^+$) + `F1_PAIR_CC` regression | `d1a29a4d2d6325e8c40c196d0efa39e87fa07792dfcbe991854b0daa27401eb1` |
| [FcKernel/LandmarksPhase3.lean](../lean/fc_kernel/FcKernel/LandmarksPhase3.lean) | Lean 4 Phase-3 compact polyhedra ($W_5^+, M_8^+, \text{Grid}_{3\times 3}^+$) | `2295ab31ca14db9d5dcbc23c175c66554ca37bbfcf98c231bcb3db086250605d` |
| [FcLadder/AxiomCheck.lean](../lean/fc_ladder/AxiomCheck.lean) | 9-theorem Lean 4.36.0 ladder & forest axiom check (`EXIT 0`) | `35c871680d3f7dc7de4521137ce1d6cd0d4b42d42c32d2f14a2204faa70c46bf` |
| [verify_q3_19_kernel.py](../verifiers/cover_q3_19/verify_q3_19_kernel.py) | Standalone Python verifier for `COVER(Q_3) = 19` (`EXIT 0`) | `5a8914c8eb6a4dd277f5e1af20188311c87f407ee0efb0be78956aad91e03294` |
| [verify_all_climber_certs.py](../verifiers/climber/verify_all_climber_certs.py) | Standalone Python verifier for Batches 1–2 (`724,316` steps, `EXIT 0`) | `f6cacae1a0153fcef5d06e74c3fb7ae68304f854c1584b1375ebb43861f1e1be` |
| [verify_batch3.py](../verifiers/climber/verify_batch3.py) | Hardened Batch 3 verifier (`399,163` steps, `K24_p=19`, `EXIT 0`) | `6e10a3569a67201a2e68ec33344eb120f303f8a5a9399e99f991ae27dd3cb681` |
| [fp_hunter_summary.log](../verifiers/audit/fp_hunter_summary.log) | 314.8B-circuit C++ false-positive hunter log (`0` violations) | `957530de7935f6b0524d05fa81867a10bb410c826a2418594670b0d0ce485429` |
| [AUDIT_REPORT.md](AUDIT_REPORT.md) | Full adversarial referee report | `5eac6e061aeb2ee546ca732bb4b7ebff13c70e97f6dacc8d1aeebc8c66c50744` |
