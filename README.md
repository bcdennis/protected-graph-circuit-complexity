# Exact De Morgan Circuit Complexity of Protected Graphs and Bare `COVER(Q_3)`

Machine-checked **pure Lean 4.36.0** formalizations (`Init`/`Std` only, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, standard axioms `{propext, Classical.choice, Quot.sound}` only), standalone certificate verifiers, C++ proof exporters, and a 314.8-billion-circuit falsification audit addressing and extending Colin N. Kupitz's exact circuit-complexity ladder ([kupitzc.github.io/proofs/ladder-doubling.html](https://kupitzc.github.io/proofs/ladder-doubling.html)).

> **Basis Boundary:** Every lower bound and exact complexity result in this repository holds strictly in the **free-complement De Morgan binary basis** $B$ (`FC` / $U_2$: 2-input `AND`/`OR` gates with free input/output negations), the **counted De Morgan basis** $C$, and the **monotone basis** $B_{\text{mon}}$ (since $B(f) \le C(f) \le B_{\text{mon}}(f)$). No lower bounds are claimed in the full binary basis $B_2$ (`XOR`/`XNOR`).

---

## Headline Results by Verification Tier

| Tier | What Is Proved | Verification Evidence |
|---|---|---|
| **Tier A — Pure Lean 4.36.0 Kernel** (`67` theorems, `559` Lake jobs, `0 sorry`, `0 native_decide`) | • **All-$k$ Kupitz Ladders:** $B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5$ and $B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$ for all $k \ge 1$<br>• **Infinite Families:** Exact $\Phi(G) = 2\|E\|+\|V\|-1-\nu(G)$ for Universal Star-Attachment (Thm 1), **ALL Forests & Trees** (Thm 2), **ALL $\Delta \le 2$ Graphs** (Thm 3), and **ALL Single-Hub Unicyclic $C_m \cdot T$** (Thm 4)<br>• **Bare 3-Cube Crown Jewel:** Exact **$B(\text{COVER}(Q_3)) = C(\text{COVER}(Q_3)) = B_{\text{mon}}(\text{COVER}(Q_3)) = 19$** via Rules A/B/C + `DAG_DESCENT_FG`, settling **all $2^8 = 256$ partially-protected 3-cubes** ($19 + \|S\|$)<br>• **11 Protected Polyhedra up to 21 Vars:** $K_4^+ (13)$, $K_{2,3}^+ (14)$, $W_4^+ (18)$, $\text{Prism}^+ (20)$, $K_{3,3}^+ (20)$, $K_5^+ (22)$, $W_5^+ (22)$, $(Q_3-e)^+ (25)$, $Q_3^+ (27)$, $M_8^+ (27)$, $\text{Grid}_{3\times 3}^+ (28)$ | [`lean/fc_ladder/AxiomCheck.lean`](lean/fc_ladder/AxiomCheck.lean) (`9` theorems)<br>[`lean/fc_kernel/FcKernel/AxiomCheck.lean`](lean/fc_kernel/FcKernel/AxiomCheck.lean) (`58` theorems)<br>All `#print axioms` $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ |
| **Tier B — Standalone Python Kernel Verifiers** (`1,149,222` formal `FC` steps) | • All Tier A certificates plus **6 larger protected polyhedra**: $\text{Octahedron}^+ (26)$, $K_{3,4}^+ (27)$, $W_6^+ (27)$, $(Q_3+\text{space diag})^+ (29)$, $(Q_3+\text{face diag})^+ (29)$, and **$\text{Petersen}^+ (34)$ on 25 variables**<br>• 5 base certs `K_4 + r*w_0` ($r=1..5$), $B(\text{COVER}(\text{5-Prism})) \ge 23$, $B(\text{COVER}(\text{Grid}_{3\times 4})) \ge 25$ | [`verifiers/milestone2/`](verifiers/milestone2/)<br>[`verifiers/cover_q3_19/`](verifiers/cover_q3_19/)<br>[`verifiers/climber/`](verifiers/climber/) + `v1.0.0` Release tarball |
| **Tier C — Adversarially Audited Human Proofs + Mechanical Replay** | • **Universal Disjoint-`NON_RO` Conjunction Theorem** ($B(f \land h) \ge B(h) + N + 1$ for arbitrary non-monotone $f, h$), lifting $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 38$ and $B(\text{COVER}(Q_4)) \ge 47$<br>• **Theorems 6–10 & Cor 10A:** ALL protected pseudoforests & unicyclic graphs, ALL roses & barbells, and ALL $K_4 \cdot T$ ($d \ge 3$ hub stability) | [`docs/PROOF_COVER_Q3_19.md`](docs/PROOF_COVER_Q3_19.md)<br>[`docs/climber_theorems_proof.md`](docs/climber_theorems_proof.md)<br>[`docs/AUDIT_REPORT.md`](docs/AUDIT_REPORT.md) |
| **Exhaustive Falsification** | **314,825,475,402** exact `FC` circuits enumerated across `182,378` functions ($n \le 6$) testing `FIRST_GATE` (`km=1..14`, incl. Rules A/B/C), `DAG_DESCENT_FG`, Lemma P4, and Disjoint-`ESS`/`NON_RO`: **0 violations** | [`verifiers/audit/fp_hunter.cpp`](verifiers/audit/fp_hunter.cpp)<br>[`verifiers/audit/fp_hunter_summary.log`](verifiers/audit/fp_hunter_summary.log) |

**Explicitly Open Frontiers:** Full basis $B_2$ (`XOR`/`XNOR`), $B(K_6^+) \in \{31, 32\}$, lifting $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3))$ to `39` (blocked by $B(Q_{3,e0}) \in \{16, 17\}$), lifting $B(\text{COVER}(Q_4))$ to `49` / $C(S_4) \ge 51$ (blocked by $B(\text{COVER}(Q_4)|_{e=1}) \le 42$), general multi-cut-vertex cactus graphs, and $3 \times k$ grids ($k \ge 4$).

---

## Repository Layout

- **[`docs/`](docs/)** — Complete mathematical writeups and audit records:
  - [`lean4_and_grand_summit_report.md`](docs/lean4_and_grand_summit_report.md) — Unified executive summary, verification-tier matrix, root-cause defect log, and SHA-256 provenance
  - [`all_k_ladder_pendant_proof.md`](docs/all_k_ladder_pendant_proof.md) — Complete human `FC` proof of $B(F_k) = 7k - 5$ and $B(P_k) = 7k - 2$ for all $k \ge 1$
  - [`landmark_protected_graph_theorems.md`](docs/landmark_protected_graph_theorems.md) — Theorems 1–5 (Star-Attachment, Forests, $\Delta \le 2$, Single-Hub Unicyclic, `+1` Amplification) and $K_4^+ \dots Q_3^+$
  - [`PROOF_COVER_Q3_19.md`](docs/PROOF_COVER_Q3_19.md) — Rules A/B/C, `DAG_DESCENT_FG`, exact $B(\text{COVER}(Q_3)) = 19$, and Universal Disjoint-`NON_RO`
  - [`climber_theorems_proof.md`](docs/climber_theorems_proof.md) — Lemma P4, Theorem 5B (`+2` Amplification), Theorems 6–10 (Pseudoforests, Roses, Barbells, $K_4 \cdot T$), and $\text{Petersen}^+ = 34$
  - [`AUDIT_REPORT.md`](docs/AUDIT_REPORT.md) — Independent adversarial referee report & 314.8B-circuit falsification summary
- **[`lean/fc_ladder/`](lean/fc_ladder/)** — Pure Lean 4.36.0 project proving all-$k$ Kupitz ladders (`AllKLadders.lean`), Star-Attachment (`StarAttach.lean`), and all Forests/Trees (`Forests.lean`).
- **[`lean/fc_kernel/`](lean/fc_kernel/)** — Pure Lean 4.36.0 reflective `FC` proof kernel, soundness proofs for all rules & `DAG_DESCENT_FG`, Theorems 1, 3, 4, 5, 5B, Hybrid, 34 pure-kernel replayed `.cert` proof-term suites, bare `COVER(Q_3) = 19` & all 256 partial 3-cubes (`Q3Cover19.lean`), and 11 protected polyhedra up to `Grid3x3^+ = 28`.
- **[`verifiers/`](verifiers/)** — Standalone zero-dependency Python 3 certificate verifiers, C++ proof exporters, and the 32-core C++ false-positive hunter (`fp_hunter.cpp`).

---

## Reproducing All Verifications From Scratch

### 1. Pure Lean 4.36.0 Build & Axiom Check (No Mathlib, Offline)
Requires Lean 4.36.0 (pinned in `lean-toolchain`; install via [elan](https://github.com/leanprover/elan)).

```bash
# Project 1: All-k Ladders + Star-Attachment + All Forests/Trees (33 jobs, 9 theorems)
lake --dir lean/fc_ladder build
lake --dir lean/fc_ladder env lean lean/fc_ladder/AxiomCheck.lean

# Project 2: Reflective FC Kernel + Theorems 1, 3, 4, 5/5B + COVER(Q_3)=19 + 11 Polyhedra (526 jobs, 58 theorems)
lake --dir lean/fc_kernel build
lake --dir lean/fc_kernel env lean lean/fc_kernel/FcKernel/AxiomCheck.lean
```

### 2. Standalone Python Verifiers (Milestone 2, Bare `COVER(Q_3) = 19`, and Human-Proof Checks)

```bash
python3 verifiers/milestone2/verify_fc_all_k_proof.py
python3 verifiers/milestone2/verify_milestone2_human_proofs.py
python3 verifiers/milestone2/verify_fc_kernel.py                 # 21 certs, 22,424 steps
python3 verifiers/cover_q3_19/verify_q3_19_kernel.py            # COVER(Q_3) = 19, 3,319 steps
python3 verifiers/climber/verify_climber_human_proofs.py
python3 verifiers/audit/audit_climber_deep.py
```

### 3. Batch 1–3 Polyhedra Certificates (`1,123,479` Steps, up to `Petersen^+ = 34`)
To keep `git clone` fast, the 271 MB uncompressed Batch 1–3 `.cert` archives are published as `climber-certs-batches-1-3.tar.gz` on the **[`v1.0.0` GitHub Release](https://github.com/bcdennis/protected-graph-circuit-complexity/releases/tag/v1.0.0)** (and can also be regenerated deterministically from `verifiers/climber/export_batch{1,2,3}*.cpp`):

```bash
# Download and extract into verifiers/climber/
gh release download v1.0.0 -p climber-certs-batches-1-3.tar.gz -D /tmp
tar -xzf /tmp/climber-certs-batches-1-3.tar.gz -C verifiers/climber/

# Run standalone kernel verifiers (1,123,479 verified formal FC steps)
python3 verifiers/climber/verify_all_climber_certs.py           # 724,316 steps
python3 verifiers/climber/verify_batch3.py                      # 399,163 steps
```

---

## License

Released under the [MIT License](LICENSE).
