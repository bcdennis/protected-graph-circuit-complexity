# Exact De Morgan Circuit Complexity of Protected Graphs, `COVER(Q_3)`, and R34 Bounds

Unified, self-contained repository consolidating our **pure Lean 4.36.0** formalizations (`Init`/`Std` only, **67 theorems**, **0 `sorry`**, **0 `native_decide`**, standard axioms `{propext, Classical.choice, Quot.sound}` only), standalone certificate verifiers, C++ proof exporters, 314.8B-circuit falsification audit, and all three prior R34 / Kupitz-ladder repositories:

- [`bcdennis/r34-s4-50-certs`](https://github.com/bcdennis/r34-s4-50-certs) → consolidated in [`prior_tracks/r34-circuit-bounds/s4-lower-bound/`](prior_tracks/r34-circuit-bounds/s4-lower-bound/)
- [`bcdennis/r34-circuit-bounds`](https://github.com/bcdennis/r34-circuit-bounds) → consolidated in [`prior_tracks/r34-circuit-bounds/`](prior_tracks/r34-circuit-bounds/)
- [`bcdennis/ladder-doubling-s10-s20-certs`](https://github.com/bcdennis/ladder-doubling-s10-s20-certs) → consolidated in [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/)

All work addresses and extends Colin N. Kupitz's exact circuit-complexity ladder ([`ladder-doubling.html`](https://kupitzc.github.io/proofs/ladder-doubling.html) & `e20-p-vs-np.html`).

> **Basis Boundary:** Every lower bound and exact complexity result here holds strictly in the **free-complement De Morgan binary basis** $B$ (`FC` / $U_2$: 2-input `AND`/`OR` with free negations), the **counted De Morgan basis** $C$, and/or the **monotone basis** $B_{\text{mon}}$. **No lower bounds are claimed in the full binary basis $B_2$ (`XOR`/`XNOR`).**

---

## Lean 4 Verification Status (At a Glance)

See **[`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md)** for the complete theorem-by-theorem and file-by-file ledger.

### ✅ Machine-Checked in Pure Lean 4.36.0 (`67` Theorems, `559` Lake Jobs, `0 sorry`, `0 native_decide`)
- **All-$k$ Kupitz Ladders (`lean/fc_ladder/`):** $\forall k \ge 1,\; B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5$ and $B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$ — **subsumes** the finite `S(10)=65..S(20)=135` headline values (`ladder-doubling-s10-s20-certs`) and `F_3=16` (`r34-circuit-bounds`).
- **Infinite Protected-Graph Families (`lean/fc_ladder/` & `lean/fc_kernel/`):** Exact $\Phi(G) = 2|E|+|V|-1-\nu(G)$ for Universal Star-Attachment (Thm 1), **ALL Forests & Trees** (Thm 2), **ALL $\Delta \le 2$ Graphs** (Thm 3), and **ALL Single-Hub Unicyclic $C_m \cdot T$** (Thm 4).
- **Bare `COVER(Q_3) = 19` & All 256 Partial 3-Cubes (`lean/fc_kernel/FcKernel/Q3Cover19.lean`):** Exact $B(\text{COVER}(Q_3)) = C = B_{\text{mon}} = 19$ (via Rules A/B/C + `DAG_DESCENT_FG`, strictly upgrading `r34-circuit-bounds`'s `≥ 18`) and exact $19 + |S|$ for all $2^8 = 256$ partially-protected 3-cubes.
- **11 Protected Polyhedra up to 21 Vars (`lean/fc_kernel/`):** $K_4^+(13)$, $K_{2,3}^+(14)$, $W_4^+(18)$, $\text{Prism}^+(20)$, $K_{3,3}^+(20)$, $K_5^+(22)$, $W_5^+(22)$, $(Q_3-e)^+(25)$, $Q_3^+(27)$, $M_8^+(27)$, $\text{Grid}_{3\times 3}^+(28)$.
- **Core Soundness & Metatheorems (`lean/fc_kernel/`):** `PIN_1`, `SPLIT_2`, `ESS`, `NON_RO`, guarded `F1_PAIR_{NN,CN,NC,CC}` (+ 4-gate regression), `FIRST_GATE` (`km=1..14`), `DAG_DESCENT_FG`, Lemmas P1–P4 (incl. Split-Polarity `lemma_P3`), Matching-Factorization Monotone UBs, and Amplification Metatheorems 5 / 5B / Hybrid.

### ❌ NOT Yet Verified in Lean 4 (Verified by Python / C++20 / Audited Human Proofs Only)
1. **`50 ≤ C(S_4) ≤ 56` (`r34-s4-50-certs` / `prior_tracks/r34-circuit-bounds/s4-lower-bound/`):** `B(COVER(Q_4)) ≥ 48` & `B_mon(COVER(Q_4)) ≥ 49` (`211,640`-decl JSONL certificates), Monotone 5-Gate Dichotomy Lemma (Lemma 2), Kupitz 1-NOT assembly, and Depth-4 `Aut(Q_4)` / 54-gate UB search — **Python (`verify_cert.py`, `test_lemmas_exhaustive.py`) + C++20 only**.
2. **6 Larger Protected Polyhedra (`verifiers/climber/` + `v1.0.0` Release):** $\text{Octahedron}^+(26)$, $K_{3,4}^+(27)$, $W_6^+(27)$, $(Q_3+\text{space diag})^+(29)$, $(Q_3+\text{face diag})^+(29)$, **$\text{Petersen}^+(34)$ (25 vars)**, 5 `K_4 + r*w_0` certs (`r=1..5`), `COVER(5-Prism) ≥ 23`, `COVER(Grid3x4) ≥ 25` — **Python kernel (`1,123,479` steps) only**.
3. **Theorems 6–10 & Universal Disjoint-`NON_RO` (`docs/`):** All protected pseudoforests/unicyclic graphs, all roses & barbells, $d \ge 3$ hubs & all $K_4 \cdot T$, $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 38$, direct $B(\text{COVER}(Q_4)) \ge 47$ — **adversarially audited human proofs + mechanical Python replay + 314.8B-circuit C++ falsification (`0` violations) only**.
4. **`ladder-doubling-s10-s20-certs` Machinery (`prior_tracks/ladder-doubling-s10-s20-certs/`):** Compositional Direct-Sum Potential Theorem `P(A)`, `mode = 2` / `mode = 10` verifiers (`S(10)..S(20)`, up to `16.31M` decls), `D_unbal(k-2)` / `D_bal(k-2)` lower bounds, and 48 ROBDD irredundancy / parity-flip (`2^k`) witnesses — **Python / C++20 / ROBDD only** *(the headline $B(F_k) = 7k-5$ equality is independently proved in Lean 4)*.
5. **Prior Structural Helpers (`prior_tracks/r34-circuit-bounds/`):** Double-Pendant Parity Dichotomy ($D_{\text{same}}(2m) \le 14m, D_{\text{opp}}(2m+1) \le 14m+7$), $C_4$ gadget DFS, 71-graph tightness dataset (`graph_features.json`), 10-node `universal_theorem_u.jsonl`, and $r=3$ Fanout-1 Triple Cascade DAG audit — **Python / C++ only**.

### ❓ Mathematically Open (Unsolved Across All Tiers)
Full binary basis $B_2$ (`XOR`/`XNOR`), $B(K_6^+) \in \{31, 32\}$, $C(S_4) \ge 51$ (and $B(\text{COVER}(Q_4)) \ge 49$), $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 39$, general multi-cut-vertex cactus graphs, and $3 \times k$ grids ($k \ge 4$).

---

## Repository Layout

- **[`LEAN_VERIFICATION_STATUS.md`](LEAN_VERIFICATION_STATUS.md)** — Complete Lean 4 vs. non-Lean audit matrix across all 4 consolidated repos.
- **[`docs/`](docs/)** — Unified Summit Report, all-$k$ ladder proof, Theorems 1–10, `COVER(Q_3) = 19` proof, and adversarial `AUDIT_REPORT.md`.
- **[`lean/fc_ladder/`](lean/fc_ladder/)** — Pure Lean 4.36.0 all-$k$ Kupitz ladders, Star-Attachment, and all Forests/Trees (`33` Lake jobs, `9` axiom-clean theorems).
- **[`lean/fc_kernel/`](lean/fc_kernel/)** — Pure Lean 4.36.0 reflective `FC` kernel, Theorems 1, 3, 4, 5/5B, `DAG_DESCENT_FG`, bare `COVER(Q_3) = 19`, 256 partial 3-cubes, and 11 polyhedra (`526` Lake jobs, `58` axiom-clean theorems).
- **[`verifiers/`](verifiers/)** — Standalone zero-dependency Python 3 verifiers, C++ proof exporters, Milestone 2 & `COVER(Q_3) = 19` `.cert`s, and the 314.8B-circuit C++ false-positive hunter (`fp_hunter.cpp`).
- **[`prior_tracks/`](prior_tracks/)** — Intact consolidated sources from the 3 prior GitHub repositories:
  - [`prior_tracks/r34-circuit-bounds/`](prior_tracks/r34-circuit-bounds/) — Includes merged `s4-lower-bound/` (`r34-s4-50-certs` + Depth-4 diagnostics), `universal-rung-extension/`, `matching-ub-parity/`, `fanout1-cascade-q3/`, and `verify_all.sh`.
  - [`prior_tracks/ladder-doubling-s10-s20-certs/`](prior_tracks/ladder-doubling-s10-s20-certs/) — `S(10)=65..S(20)=135` provers, Python/C++20/OpenMP verifiers, 48 ROBDD witnesses (`k=10..21`), logs, and `verify_all.sh`.

---

## Reproducing All Verifications From Scratch

### 1. Pure Lean 4.36.0 Build & Axiom Check (Offline, Zero Mathlib)
```bash
lake --dir lean/fc_ladder build
lake --dir lean/fc_ladder env lean lean/fc_ladder/AxiomCheck.lean

lake --dir lean/fc_kernel build
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/AxiomCheck.lean
```

### 2. Summit Python Verifiers (Milestone 2, Bare `COVER(Q_3) = 19`, Audit)
```bash
python3 verifiers/milestone2/verify_fc_all_k_proof.py
python3 verifiers/milestone2/verify_milestone2_human_proofs.py
python3 verifiers/milestone2/verify_fc_kernel.py
python3 verifiers/cover_q3_19/verify_q3_19_kernel.py
python3 verifiers/climber/verify_climber_human_proofs.py
python3 verifiers/audit/audit_climber_deep.py
```

### 3. Batch 1–3 Polyhedra Certificates (`1,123,479` Steps, up to `Petersen^+ = 34`)
Download `climber-certs-batches-1-3.tar.gz` from **[`v1.0.0` Release](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.0.0)**:
```bash
gh release download v1.0.0 -p climber-certs-batches-1-3.tar.gz -D /tmp
tar -xzf /tmp/climber-certs-batches-1-3.tar.gz -C verifiers/climber/
python3 verifiers/climber/verify_all_climber_certs.py
python3 verifiers/climber/verify_batch3.py
```

### 4. Consolidated Prior Tracks (Non-Lean Python & C++20 Suites)
```bash
# All 8 r34-circuit-bounds checks (< 10s, zero dependencies)
(cd prior_tracks/r34-circuit-bounds && bash verify_all.sh)

# Regenerate & verify 50 <= C(S_4) <= 56 (~253 MB JSONL certs, or download from bcdennis/r34-s4-50-certs v1.0.0)
(cd prior_tracks/r34-circuit-bounds/s4-lower-bound && \
  g++ -O3 -std=c++20 -fopenmp gen_s4_50_cert.cpp -o gen_s4_50_cert && ./gen_s4_50_cert && \
  python3 verify_cert.py cert_s4_fc48.jsonl && python3 verify_cert.py cert_s4_mon49.jsonl)

# Replay ladder-doubling S(10)..S(20) certs (fetches .txt.gz from bcdennis/ladder-doubling-s10-s20-certs v1.0.0)
(cd prior_tracks/ladder-doubling-s10-s20-certs && bash verify_all.sh --download)
```

---

## Licenses

Root repository and `prior_tracks/ladder-doubling-s10-s20-certs/` + `r34-s4-50-certs` files are released under the [MIT License](LICENSE). `prior_tracks/r34-circuit-bounds/` retains its original [Apache-2.0 License](prior_tracks/r34-circuit-bounds/LICENSE).
