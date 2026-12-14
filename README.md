# Exact De Morgan Circuit Complexity of Protected Graphs, `COVER(Q_3)`, and R34 Bounds

Unified, self-contained repository consolidating **116 pure Lean 4.36.0 machine-checked theorems** (`Init`/`Std` only, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, standard axioms `{propext, Classical.choice, Quot.sound}` only), standalone certificate verifiers (`1,149,222` formal `FC` steps), C++ proof exporters, a 314.8B-circuit falsification audit, and all three prior R34 / Kupitz-ladder repositories:

- [`bcdennis/r34-s4-50-certs`](https://github.com/bcdennis/r34-s4-50-certs) → consolidated in [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/)
- [`bcdennis/r34-circuit-bounds`](https://github.com/bcdennis/r34-circuit-bounds) → consolidated in [`prior_tracks/r34-circuit-bounds/`](prior_tracks/r34-circuit-bounds/)
- [`bcdennis/ladder-doubling-s10-s20-certs`](https://github.com/bcdennis/ladder-doubling-s10-s20-certs) → consolidated in [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/)

All work addresses and extends Colin N. Kupitz's exact circuit-complexity ladder ([`ladder-doubling.html`](https://kupitzc.github.io/proofs/ladder-doubling.html) & `e20-p-vs-np.html`).

> **Basis Boundary:** Every lower bound and exact complexity result here holds strictly in the **free-complement De Morgan binary basis** $B$ (`FC` / $U_2$: 2-input `AND`/`OR` with free negations), the **counted De Morgan basis** $C$, and/or the **monotone basis** $B_{\text{mon}}$. **No lower bounds are claimed in the full binary basis $B_2$ (`XOR`/`XNOR`).**

---

## Lean 4 Verification Status (At a Glance — `v1.1.0`)

See **[`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md)** for the complete theorem-by-theorem and file-by-file ledger.

### ✅ Machine-Checked in Pure Lean 4.36.0 (`116` Headline Theorems, `0 sorry`, `0 native_decide`, Standard Axioms Only)
- **All-$k$ Kupitz Ladders (`lean/fc_ladder/`):** $\forall k \ge 1,\; B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5$ and $B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$ (subsumes `S(10)=65..S(20)=135` and `F_3=16`).
- **ALL Infinite Protected-Graph Families (Theorems 1–10):** Universal Star-Attachment (Thm 1), **ALL Forests & Trees** (Thm 2), **ALL $\Delta \le 2$ Graphs** (Thm 3), **ALL Single-Hub Unicyclic $C_m \cdot T$** (Thm 4), Amplification Metatheorems 5 / 5B / Hybrid, Disjoint-$K(F_1)$ & Odd Cycles (Thm 6), Pinned Forest Conjunction (Thm 7), **ALL Unicyclic Graphs & ALL Pseudoforests** (Thm 8), **ALL Roses & ALL Barbells** (Thm 9), and **$d \ge 3$ Hub Multi-Leaf Stability** (Thm 10).
- **Bare `COVER(Q_3) = 19`, All 256 Partial 3-Cubes, & Unconditional `C(S_4) ≥ 48`:** Exact $B(\text{COVER}(Q_3)) = C = B_{\text{mon}} = 19$ (via Rules A/B/C + `DAG_DESCENT_FG`), exact $19 + |S|$ for all $2^8 = 256$ partial 3-cubes, Universal Disjoint-`NON_RO` Conjunction Theorem, $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 38$, $B(\text{COVER}(Q_4)) \ge 47$, and unconditional $C(S_4) \ge 48$.
- **ALL Prior-Track Mathematical Lemmas (`FcKernel/PriorTrackLemmas.lean`):** Monotone 5-Gate Dichotomy Lemma (`r34-s4-50-certs` Lemma 2), Kupitz 1-NOT Isolation & Counted-NOT Assembly (`counted_not_S4_ge_50_of_bounds`), Compositional Direct-Sum Potential Theorem `P(A)` (`mode=10` & `mode=2`), Double-Pendant Parity Dichotomy UBs ($D_{\text{same}}(2m) \le 14m, D_{\text{opp}}(2m+1) \le 14m+7$), and universal matching UBs.
- **16 Exact Protected Polyhedra up to 25 Variables + Prior Replays (`367,800+` Pure-Kernel Steps):** $K_4^+(13)$, $K_{2,3}^+(14)$, $W_4^+(18)$, $K_{2,4}^+(19)$, $\text{Prism}^+(20)$, $K_{3,3}^+(20)$, $K_5^+(22)$, $W_5^+(22)$, $(Q_3-e)^+(25)$, **$\text{Octahedron}^+(26)$**, **$Q_3^+(27)$**, **$M_8^+(27)$**, **$K_{3,4}^+(27)$**, **$W_6^+(27)$**, **$\text{Grid}_{3\times 3}^+(28)$** (21 vars), and **$\text{Petersen}^+(34)$ (25 vars, `88,465` steps!)** — plus `universal_theorem_u`, `f3_fc_16`, `q3_fc_18`, `q3_mon_18`, `COVER(Grid3x4) ≥ 25`, `COVER(5-Prism) ≥ 23`, and `K_4+{1,2,3}w_0`.

### ❌ Remaining Non-Lean Items (Python / C++20 Verified Only)
1. **`50 ≤ C(S_4) ≤ 56` raw JSONL certificates** (`211,640`-decl `cert_s4_fc48.jsonl` & `cert_s4_mon49.jsonl`, ~252.5 MB each) — Python `verify_cert.py` + C++20 only *(all underlying lemmas & unconditional `C(S_4) ≥ 48` ARE Lean 4 verified)*.
2. **2 remaining Batch 1–3 polyhedra + 2 `K_4·T` base certs:** $(Q_3+\text{space diag})^+(29)$, $(Q_3+\text{face diag})^+(29)$, and `K4_{4,5}w0_x0` (`r=4,5`) — Python kernel (`verify_all_climber_certs.py`, `verify_batch3.py`) only.
3. **`ladder-doubling-s10-s20-certs` raw `mode=2`/`mode=10` cert replays & 48 ROBDD witnesses** — Python / C++20 / ROBDD only *(all-$k$ $B(F_k)=7k-5$ and Direct-Sum `P(A)` ARE Lean 4 verified)*.
4. **Empirical diagnostic datasets:** Depth-4 `Aut(Q_4)` / 54-gate UB healing search, $C_4$ gadget DFS, 71-graph dataset, $r=3$ Fanout-1 Triple Cascade DAG audit, and 314.8B-circuit `fp_hunter.cpp`.

### ❓ Mathematically Open (Unsolved Across All Tiers)
Full binary basis $B_2$ (`XOR`/`XNOR`), $B(K_6^+) \in \{31, 32\}$, $C(S_4) \ge 51$ (and $B(\text{COVER}(Q_4)) \ge 49$), $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 39$, general multi-cut-vertex cactus graphs, and $3 \times k$ grids ($k \ge 4$).

---

## Reproducing All Verifications From Scratch

### 1. Pure Lean 4.36.0 Core + Theorems 1–10 + Prior Lemmas + `COVER(Q_3)=19` (Out of the Box, Offline)
```bash
lake --dir lean/fc_ladder build
lake --dir lean/fc_ladder env lean lean/fc_ladder/AxiomCheck.lean

lake --dir lean/fc_kernel build
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/AxiomCheck.lean
```

### 2. Optional Pure Lean 4.36.0 Replay of Phase-4 Large Polyhedra (`Octahedron^+`, `K_{3,4}^+`, `W_6^+`, `Petersen^+ = 34`, `PriorCerts`)
To keep `git clone` fast (~11 MB `.git`), the 5,744 generated Lean proof-term chunks (`FcKernel/Certs/P4_*.lean`, 631 MB uncompressed) are published as `lean-p4-generated-certs.tar.gz` (33 MB) on **[Release `v1.1.0`](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.1.0)** (or regenerate via `python3 lean/fc_kernel/gen_p4_certs.py` after unpacking `v1.0.0` Batch 1–3 certs):
```bash
gh release download v1.1.0 -p lean-p4-generated-certs.tar.gz -D /tmp
tar -xzf /tmp/lean-p4-generated-certs.tar.gz -C lean/fc_kernel/
lake --dir lean/fc_kernel build FcKernel.P4_AxiomCheck
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/Phase4AxiomCheck.lean
```

### 3. Standalone Python Verifiers & Consolidated Prior Tracks
```bash
# Summit verifiers (Milestone 2, COVER(Q_3)=19, Theorems 6-10, Audit)
python3 verifiers/milestone2/verify_fc_all_k_proof.py
python3 verifiers/milestone2/verify_milestone2_human_proofs.py
python3 verifiers/milestone2/verify_fc_kernel.py
python3 verifiers/cover_q3_19/verify_q3_19_kernel.py
python3 verifiers/climber/verify_climber_human_proofs.py
python3 verifiers/audit/audit_climber_deep.py

# Batch 1-3 Python kernel verifiers (1,123,479 steps; tarball on Release v1.0.0)
gh release download v1.0.0 -p climber-certs-batches-1-3.tar.gz -D /tmp
tar -xzf /tmp/climber-certs-batches-1-3.tar.gz -C verifiers/climber/
python3 verifiers/climber/verify_all_climber_certs.py
python3 verifiers/climber/verify_batch3.py

# Consolidated prior tracks
(cd prior_tracks/r34-circuit-bounds && bash verify_all.sh)
```

---

## Licenses

Root repository, `prior_tracks/ladder-doubling-s10-s20-certs/`, and `r34-s4-50-certs` files are released under the [MIT License](LICENSE). `prior_tracks/r34-circuit-bounds/` retains its original [Apache-2.0 License](prior_tracks/r34-circuit-bounds/LICENSE).
