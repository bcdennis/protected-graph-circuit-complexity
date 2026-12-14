# CU4 — Full-$B_2$ (with XOR/XNOR) Basis Frontier, `B_FC(Book B_3)`, & FC-vs-MON Separation Program

> **Continuation ID:** `CU4`  
> **Workstream:** Basis-Separation & Exact SAT/LRAT Frontier ($B_2$ vs. $U_2$ vs. Monotone)  
> **Primary Target Epistemic Tier:** **Tier A** (standalone pure-Python 3 stdlib trimmed-LRAT UNSAT refutations + audited $B_2$/$U_2$-sound base lower bounds + $2^n$ truth-table-verified UB circuits + `100/100` planted SAT calibration; zero C++ in TCB), with **Tier D** honest-barrier reporting for any unresolved frontier or negative separation result.  
> **Workspace Guardrail:** **NEVER** touch `/home/bcdennis/Projects/moustales`. Place all new Round-6 deliverables in a dedicated subdirectory under `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch` (e.g., relative `r6_b2/`).

---

## 1. Header & Traceability Table

### Post-Mortem Coverage Matrix

| Item ID | Sub-Tag | Round-5 Post-Mortem Finding | CU4 Ownership & Deliverable | Target Tier |
|---|---|---|---|---|
| `3.1` | `[3.1]` | **Basis scope gap ($U_2$ vs. full $B_2$ with XOR/XNOR):** Round-5's infinite ladder theorem ($B_{U_2}(F_k) = 7k - 5$) and all v4/v5/LRAT proofs work over $U_2 = B_2 \setminus \{\oplus, \leftrightarrow\}$. In full $B_2$, Lemma U2's non-XOR collapse (`U2_INF_LADDER_PROOF.md`), `CTRL`/`NCTRL`/`SPLIT_POL`, and `BASE_E2_COLLAPSE` fail on linear gates; $B_{B_2}(F_k)$ is completely open. | Derive & prove the canonical **5-op full-$B_2$ normal form** (4 canonical AND + 1 canonical XOR + global `out_inv`) and exact $B_2$-sound symmetry-breaking Lemmas (S1–S4 + `Aut(G)` orbits + $B_2$-sound base floor / `PIN_1` sweep); document exact $B_2$ gate-elimination obstructions on $F_k$. | **Tier A** (exact small $B_2$ bounds) / **Tier B–D** (ladder $B_2$ theory) |
| `6.1` | `[6.1]` | **Exact $B_2$ SAT/LRAT probe on `F_2, K_4, K_{2,3}, F3_bare`:** Never yet tested whether XOR/XNOR beats $U_2$ on any R34 graph cover or protected ladder base case ($B_{B_2} < B_{U_2}$). | Build `emit_lrat_b2.cpp` + pure-Python `verify_lrat_b2_exact.py` extending `emit_lrat_fc.cpp`; run exact $B_2$ SAT/LRAT on smoke `C_6` ($n=6, B_{U_2}=8$), **`K_4`** ($n=6, B_{U_2}=9$), **`K_{2,3}`** ($n=6, B_{U_2}=9$), **`F_2`** ($n=8, B_{U_2}=9$), and **`F3_bare`** ($n=7, B_{U_2}=10$) — either discovering the first $B_{B_2} < B_{U_2}$ separation ($2^n$-verified) or certifying $B_{B_2} = B_{U_2}$ at Tier A. | **Tier A** |
| `2.6` | `[2.6-bookb3]` | **Open `B_FC(Book B_3)` gap (`10 vs 11`):** Round-5 settled $B_{\mathrm{mon}}(\text{Book } B_3) = 11$ at Tier A and proved $B_{\mathrm{FC}}(K_{2,3}) = 9 \implies B_{\mathrm{FC}}(\text{Book } B_3) \ge 10$, leaving `10 vs 11` open in $U_2$. *(Note: Petersen MON `23 vs 24` in item `2.6` is owned by `CU3`.)* | Close `B_FC(Book B_3)` at $G = 10$ over $U_2$ (`10` = first $B_{U_2} < B_{\mathrm{mon}}$ separation, or `11` = Tier-A UNSAT+LRAT across all `9/9` surviving `Aut(Book B_3)` FC orbits). | **Tier A** |
| `4.3` | `[4.3]` | **Cutting-room floor — finish `B_FC(Book B_3)` via `emit_lrat_fc.cpp`:** Exact 7-var / $|\mathrm{Aut}| = 12$ factored FC LRAT infrastructure already exists and solved `F3_bare` ($n=7, G=9$, 15 orbits) in `659.20s`. | Extend `emit_lrat_fc.cpp` & `verify_lrat_fc_exact.py` with `mode_extra = 3` (`Book B_3` spine `fo(e_0) = 1`, `pa = 1`, internal wire $k \ge 7$, flip witnesses `42, 84`) and run all `9` surviving orbits at $G = 10$. | **Tier A** |
| `2.3` | `[2.3]` | **Zero strict $B_{U_2}(f_G) < B_{\mathrm{mon}}(f_G)$ separations on R34 covers:** Tier-A equality holds on `C_6, K_4, K_{2,3}, F3_bare, Two_C4_bridge`; Round-5 SA across 45 connected $\delta \ge 2$ bare graphs ($|V| \le 6, |E| \le 9$) + 7 larger graphs found `0` separations. | Run targeted high-density / parity-rich / non-read-once $U_2$-vs-MON separation search at $|E| = 8..12$ (`Book B_3, K_5 - e, Book B_4, K_5, W_5, K_{2,4}, K_{2,5}, K_{3,3}, Prism_3, F4_bare, Q_3, Wagner M_8`, dense 6–7v graphs) via AVX2/64-bit word-parallel SA/Tabu + CEGAR SAT probing at $G = \mathrm{UB}_{\mathrm{mon}} - 1$. | **Tier A** (if separation found, $2^n$ TT + LB) / **Tier C–D** (negative search) |
| `5.3` | `[5.3-b2]` | **Another Mathematician prioritization:** Skip spending compute on standalone concrete v4 $F_8 = 51$ (already symbolically proved by Theorem U2-A / Corollary U2-B) and redirect effort toward the genuinely open $B_2$ basis frontier. *(Other `5.3` targets — `Q_4`, `Q_3` FC, protected tightness — are owned by `CU2`/`CU3`/`CU5`; `F_8` archival policy is in `CU6`.)* | Enforce strict compute prioritization: Phase 1 (`Book B_3` FC) $\to$ Phase 2 (exact $B_2$ SAT/LRAT on `C_6, K_4, K_{2,3}, F_2, F3_bare`) $\to$ Phase 3 (targeted $B_{U_2} < B_{\mathrm{mon}}$ & $B_{B_2} < B_{U_2}$ separation hunt at $n = 8..12$). | Governance / Execution Policy |

### Why These Six Items Form One Cohesive Unit

All six items share the **exact same mathematical core and engineering stack**: the factored CEGAR + trimmed-LRAT circuit-synthesis engine (`emit_lrat_fc.cpp` / `verify_lrat_fc_exact.py`), canonical gate-operation normal forms modulo $\mathrm{Aut}(G)$, and planted-circuit SAT calibration (`audit_pkg34_check.py`). Moreover, Phase 1 (`Book B_3` at $G=10$ in $U_2$) is simultaneously a direct win-win bridge between `[2.6-bookb3]`/`[4.3]` and `[2.3]` (UNSAT closes `Book B_3 = 11` in $U_2$; SAT yields the very first strict $B_{U_2} < B_{\mathrm{mon}}$ separation on an R34 graph cover), while Phase 2 (`[3.1]`/`[6.1]`/`[5.3-b2]`) generalizes the exact same 4-op $U_2$ factored CNF to the 5-op full-$B_2$ CNF with XOR/XNOR.

---

## 2. Verified Ground-Truth Baseline

Every file path and SHA-256 digest below has been directly verified on disk against `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772`.

| Verified Ground-Truth Artifact | Role in CU4 Baseline | Full Disk SHA-256 |
|---|---|---|
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/r34_round5_infinite_ladder_summit.md` | Master Round-5 report, epistemic tiers, open barriers | `f97b6e5c7f10010908fe569dce4e7f4399982da28f16fd0cfd748a74f59d7513` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_ledger.md` | Independent hostile audit ledger & bug-fix record (`#28` $\to$ `#31`/`#32`) | `eabd493c99a5bf9d76c2c5d2f1a8856aec5eac053e9acfa2c4c2eeec0d48d227` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_FC_EXACT_PROOF.md` | Mathematical TCB for 4-op all-AND $U_2$ factored LRAT (Lemmas 1–3) | `3aceb0eafff4e1c0bc7ebae2f3055645ae67befc66d21ca3b2bffdd236118ff8` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_lrat_fc.cpp` | Existing C++20 CDCL+CEGAR+LRAT emitter (`c6_fc_g7`, `k23_fc_g8`, `f3_fc_g9`) | `8e2cfe670f7c98e817e17b826a7e4e22fa6a13d33694d195699aa2635a1087df` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_lrat_fc_exact.py` | Zero-dependency pure-Python 3 FC LRAT verifier (`check_base_lb()` + `build_factored_fc_cnf`) | `58bc377415ce38eab9ddce9d9baddf459a5446c7915902f00096db75467098b4` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_MON_EXACT_PROOF.md` | Mathematical TCB for MON LRAT incl. Lemma 3 (`Book B_3` spine `fo(e_0)=1` & flip witnesses `42, 84`) | `4bd5ef46dd5ec6d1ccc0c9f7df782ba486ad2b910883054080fc0d92f28587ad` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_lrat_mon_exact.py` | Pure-Python MON LRAT verifier (`Book B_3 = 11` verified) | `9cdada80f9a6bfce9e2d4bb18f4da312c072d32fdad4ee4c05035b03ef37b0be` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_pkg34_check.py` | Planted FC SAT calibration harness (`100/100` random + 3 exact UBs) | `5afaeb3fa615fc3fd9760b23ccefa1f5d7c0bcebadc2fb9b575284fe9e0f88e0` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` | Proves $B_{U_2}(F_k) = 7k - 5$; explicitly shows where Lemma U2 uses non-XOR collapse | `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/base_f2_9.jsonl` | Pure-v4 FC cert establishing $B_{U_2}(F_2) = 9$ (8 vars, 4 clauses) | `ab33a3f9e9d309b8b497230ab9a116032b7f67d111d686d4456f05c113d02f87` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/base_lb/c6_bare_fc_7.jsonl` | Audited pure-v4 FC base-LB cert: $B_{\mathrm{FC}}(C_6) \ge 7$ (proves $\ge 8$) | `77e75719de2d12d76770a84b4921e5c321af432994dae20f2287e8b9f3666590` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/base_lb/k4_bare_fc_8.jsonl` | Audited pure-v4 FC base-LB cert: $B_{\mathrm{FC}}(K_4) \ge 8$ | `25940ab466fab8aaffe0d97f53a001c78dd939b932df5e76c018008c6f75720c` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/base_lb/k23_bare_fc_8.jsonl` | Audited pure-v4 FC base-LB cert: $B_{\mathrm{FC}}(K_{2,3}) \ge 8$ | `249a2d86c3e968ae2ef1f4ff8ffa7fa19ff468f2befbd7e9e8208d8c4cb2208c` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/base_lb/f3_bare_fc_9.jsonl` | Audited pure-v4 FC base-LB cert: $B_{\mathrm{FC}}(\mathrm{F3\_bare}) \ge 9$ | `f82a4caeab00f34763e7b5b9f50705ffab4c9a723600343ece08f0f64eedf12f` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/round5_verify_lrat_mon.log` | Archived MON LRAT pass (`4,548,159` RUP steps; `Book B_3` = `1,919,395`) | `879d510960fe34378ac71306f444a582052fce838497195c41d49fd59a6b1ac4` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/round5_verify_lrat_fc.log` | Archived FC LRAT pass (`11,279,325` RUP steps across `33` proofs) | `6aef337b0c1fe4e354eaf911b993ae19891b78bcff6ae4a9bcad26520dc19472` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/BARE_DELTA2_RATIO_THEOREMS.md` | Proves $B_{B_2}(f_G) \ge |E|$ for every connected simple $\delta \ge 2$ bare graph $G \not\cong C_4$ | `13ae6e4a23d3cec312311d4810fc40e0e18ad0c461498596e1a15f9eda08ff3b` |

### Exact Already-Proved State vs. Exact Open Gap

| Target Graph / Function | Vars $n$ | $B_{\mathrm{mon}}$ | $B_{U_2}$ ($B_{\mathrm{FC}}$) | $B_{B_2}$ (with XOR/XNOR) | Exact Open Gap in CU4 |
|---|---:|---:|---:|---:|---|
| $C_6$ bare | 6 | **8** (Tier A LRAT) | **8** (Tier A LRAT, `9/9` orbs, `2.62s`) | $\in [6, 8]$ (non-RO floor `6`) | Smoke-test exact $B_{B_2}(C_6)$ (`6, 7`) |
| $K_4$ bare | 6 | **9** (Tier A LRAT) | **9** (Tier A v4, 3 decls) | $\in [6, 9]$ (non-RO floor `6`) | Exact $B_{B_2}(K_4)$ (`6, 7, 8`) |
| $K_{2,3}$ bare | 6 | **9** (Tier A LRAT) | **9** (Tier A LRAT, `9/9` orbs, `75.69s`) | $\in [6, 9]$ (non-RO floor `6`) | Exact $B_{B_2}(K_{2,3})$ (`6, 7, 8`) |
| `F_2` ($(P_2 \square P_2)^{+\mathrm{ext}}$) | 8 | **9** (Tier A v4) | **9** (Tier A `base_f2_9.jsonl`) | $\in \{8, 9\}$ (non-RO floor `8`!) | **Single-step $G = 8$** check settles $B_{B_2}(F_2)$! |
| `F3_bare` ($P_3 \square K_2$) | 7 | **10** (Tier A LRAT) | **10** (Tier A LRAT, `15/15` orbs, `659.20s`) | $\in [7, 10]$ (non-RO floor `7`) | Exact $B_{B_2}(\mathrm{F3\_bare})$ (`7, 8, 9`) |
| `Book B_3` ($K_{1,1,3}$) | 7 | **11** (Tier A LRAT, `6/6` orbs) | **$\in \{10, 11\}$** (Tier A `PIN_1` from $K_{2,3}=9$) | $\in [7, 11]$ | **Close $B_{\mathrm{FC}}(\text{Book } B_3)$ `10 vs 11`** (Phase 1); probe $B_{B_2}$ if tractable |
| High-density bare covers ($n = 8..12$) | 8..12 | $\mathrm{UB}_{\mathrm{match}}$ or exact | **0 separations** $B_{U_2} < B_{\mathrm{mon}}$ found | Completely unexplored | Targeted separation hunt in $U_2$ and $B_2$ |

---

## 3. Concrete Architecture & Technical Plan

All new files live under relative `r6_b2/` inside `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch` (`OMP_NUM_THREADS=8` max when sharing CPU cores).

### Phase 1 — Close `B_FC(Book B_3)` (`10 vs 11`) in General $U_2$ (`[2.6-bookb3]`, `[4.3]`)

**Mathematical Spine Reduction (`mode_extra = 3` in $U_2$):**
Let `Book B_3` have vertices $\{0, 1, 2, 3, 4\}$ and edges $e_0 = (0, 1)$ [spine], $e_1 = (0, 2)$, $e_2 = (1, 2)$, $e_3 = (0, 3)$, $e_4 = (1, 3)$, $e_5 = (0, 4)$, $e_6 = (1, 4)$ ($n = 7$, $|\mathrm{Aut}(\text{Book } B_3)| = 12$ fixing $e_0$).
Already certified at Tier A (`verify_lrat_fc_exact.py`): $B_{\mathrm{FC}}(K_{2,3}) = 9$, $f_{\text{Book } B_3}|_{e_0=0} = f_{K_{2,3}}$, and $e_0 \in \mathrm{ess}(f_{\text{Book } B_3})$, giving the required base lower bound **$B_{\mathrm{FC}}(\text{Book } B_3) \ge 10 = G$** (closing the S1/S3/S4 $G^* < G$ loophole with zero extra base cert needed!).

Suppose for contradiction a $G = 10$ canonical 4-op all-AND $U_2$ circuit $C$ computes $f_{\text{Book } B_3}$:
1. **Forced spine fanout-1 & polarity (`pa[i] = 1`, `i < 9`):** Setting $e_0 = 0$ can eliminate at most $10 - 9 = 1$ gate. Since $e_0$ is essential, $\mathrm{fo}_C(e_0) = 1$ solely into a unique gate $g_i$. Because $e_0$ is wire $0$, it is always the left input `L[i][0]`. If `pa[i] = 0`, $e_0 = 0$ forces $g_i = 0$ and kills $\mathrm{out}(g_i) \neq \emptyset$ ($\ge 2$ gates), contradiction; hence **`pa[i] = 1`** ($e_0$ enters negated as $\neg e_0$). Also $i < 9$ because $f_{\text{Book } B_3}|_{e_0=1} = (e_1 \lor e_2)(e_3 \lor e_4)(e_5 \lor e_6)$ is non-constant.
2. **Other input of $g_i$ MUST be an internal wire ($k \ge 7$):** If $R_{i,m} = 1$ for any primary edge $m \in \{1, \dots, 6\}$ with polarity $p_b \in \{0, 1\}$, setting $e_m = 1 - p_b$ forces $g_i = 0$ and kills $e_0$. Direct $2^7$ verification confirms **$e_0 \in \mathrm{ess}(f_{\text{Book } B_3}|_{e_m = b})$ for ALL $m \in \{1, \dots, 6\}$ and BOTH $b \in \{0, 1\}$** (explicit witnesses for $m = 1$: at $e_1 = 0$, set $e_2 = e_4 = e_6 = 1, e_3 = e_5 = 0 \implies f = e_0$; at $e_1 = 1$, set $e_2 = e_4 = e_6 = 0, e_3 = e_5 = 1 \implies f = e_0$; symmetry covers $m = 2..6$). Hence `R[i][k] = 0` for all $1 \le k \le 6$ whenever `L[i][0] = 1`, and **no bottom gate (gate 0) can use $e_0$**!
3. **Forced flip-witness propagation (`ub = 1` on `42` and `84`):** On both flip inputs $x \in \{42, 84\}$ ($e_0 = 0, f(x) = 0, f(x | 1) = 1$), $e_0$ enters $C$ solely at $g_i = \neg e_0 \land ub_i$. If $ub_i(x) = 0$, then $g_i(x) = 0 = g_i(x | 1)$, contradicting $f(x) \neq f(x | 1)$. Hence `(-L[i][0] | ub)` for $x \in \{42, 84\}$ and $0 \le i \le 8$.
4. **Exact `9` surviving `Aut(Book B_3)` FC orbits:** The $\binom{6}{2} \cdot 4 = 60$ bottom gates on $\{e_1, \dots, e_6\}$ partition under $|\mathrm{Aut}| = 12$ into **exactly 9 FC orbits**:
   - Same page: `(1,2,0,0), (1,2,0,1), (1,2,1,1)`
   - Same hub: `(1,3,0,0), (1,3,0,1), (1,3,1,1)`
   - Disjoint/opposite: `(1,4,0,0), (1,4,0,1), (1,4,1,1)`
   *(Optionally pre-check sound v4 `CTRL`/`NCTRL`/`PAIR_XY(dx+dy)` kills against `Book B_3` 1-var cofactors; any surviving subset is refuted by trimmed LRAT.)*
5. **Implementation & Verification:**
   - Copy `emit_lrat_fc.cpp` $\to$ `r6_b2/emit_lrat_bookb3_fc.cpp` adding `mode_extra = 3` (Sinz-AMO on `L[0..8][0]`, `-L[9][0]`, `(-L[i][0], pa[i])`, `(-L[i][0], -R[i][1..6])`, and `(-L[i][0], ub)` on $x \in \{42, 84\}$).
   - **Mandatory Pre-Run Calibration:** Plant the known 11-gate monotone UB of `Book B_3` (from `verify_lrat_mon_exact.py`) converted to canonical 4-op FC normal form at $G = 11$ with `mode_extra = 3` **disabled** AND verify `mode_extra = 3` clauses on any planted 10-gate FC test function satisfying `fo(e_0) = 1` before trusting UNSAT!
   - **Outcome A (all 9 orbits UNSAT+LRAT):** Verify all 9 `.lrat` + `.vecs` files from scratch in pure-Python `r6_b2/verify_lrat_bookb3_fc.py` (which also re-verifies `k23_fc_g8` or references its audited `B_FC(K_{2,3}) = 9` dependency explicitly) $\implies$ **Tier-A theorem $B_{\mathrm{FC}}(\text{Book } B_3) = B_{\mathrm{mon}}(\text{Book } B_3) = 11$!**
   - **Outcome B (any orbit SAT):** Extract the 10-gate FC circuit, verify on all $2^7 = 128$ inputs $\implies$ **Tier-A discovery of the FIRST strict $B_{U_2} < B_{\mathrm{mon}}$ separation on an R34 graph cover** (`10 < 11`)!

---

### Phase 2 — Exact Canonical 5-Op Full-$B_2$ (with XOR/XNOR) SAT/LRAT Engine (`[3.1]`, `[6.1]`, `[5.3-b2]`)

#### 2.1 Mathematical Foundation (Extending `LRAT_FC_EXACT_PROOF.md` to Full $B_2$)

**Lemma B2-1 (Lossless 5-Op Canonical Normal Form for Full $B_2$).**
The 10 non-degenerate binary gates of $B_2$ consist of 8 non-linear gates $\bigl((u \oplus \alpha) \land (v \oplus \beta)\bigr) \oplus \gamma$ and 2 linear gates $(u \oplus v) \oplus \gamma$ ($\oplus$ and $\leftrightarrow$). Propagating every internal gate's output inversion forward into an array `inv[w]` (`inv[0..n-1] = 0`):
- Every non-linear gate maps to 1 of **4** canonical AND gates (`is_xor[i] = 0`, $(p_{a,i}, p_{b,i}) \in \{0, 1\}^2$):
  $$g_i = (w_{j_i} \oplus p_{a,i}) \land (w_{k_i} \oplus p_{b,i}), \qquad \mathrm{inv}[n+i] = \gamma.$$
- Every linear gate ($\oplus$ or $\leftrightarrow$, with any input inversions) satisfies $(w_{j_i} \oplus \mathrm{inv}[j_i]) \oplus (w_{k_i} \oplus \mathrm{inv}[k_i]) \oplus \gamma = (w_{j_i} \oplus w_{k_i}) \oplus (\mathrm{inv}[j_i] \oplus \mathrm{inv}[k_i] \oplus \gamma)$, so it maps to **1** canonical XOR gate (`is_xor[i] = 1`, canonically pinning `pa[i] = 0, pb[i] = 0`):
  $$g_i = w_{j_i} \oplus w_{k_i}, \qquad \mathrm{inv}[n+i] = \mathrm{inv}[j_i] \oplus \mathrm{inv}[k_i] \oplus \gamma.$$
- The circuit output is $g_{G-1} \oplus \mathrm{out\_inv}$ where $\mathrm{out\_inv} = \mathrm{inv}[n + G - 1]$.
This eliminates a $2^G$ negation redundancy with zero loss of expressiveness (exact same gate count $G$, reducing 10 ops/gate to **5 canonical ops/gate**).

**Lemma B2-2 (Exact Symmetry Breaking S1–S4 in Full $B_2$).**
Among all minimum-size $G$-gate canonical 5-op $B_2$ circuits computing $f$ (all $n$ inputs essential), choose one minimizing the wire-index potential $\Phi(C) = \sum_{i=0}^{G-1} (\mathrm{left}(i) + \mathrm{right}(i))$:
- **Gate 0 (`Aut(G)` $B_2$ orbits):** Bottom gate $(j_0, k_0, \mathrm{is\_xor}_0, p_{a,0}, p_{b,0})$ canonicalized under $\mathrm{Aut}(G)$ (when $\pi(j) > \pi(k)$, swap $(p_a, p_b)$ if `is_xor = 0`, keep $(0, 0)$ if `is_xor = 1`).
- **S1:** Every primary wire $0 \dots n-1$ and every internal gate $0 \dots G-2$ has fanout $\ge 1$; gate $G-1$ is the unique sink.
- **S2 (Kahn lex-min on gates $1 \dots G-1$):** Order ready gates by $(\mathrm{right}(i), \mathrm{left}(i), \mathrm{is\_xor}_i, p_{a,i}, p_{b,i})$. Because `is_xor[i] = 1` pins `pa[i] = 0, pb[i] = 0`, the 5 op-tuples are totally ordered: `(0,0,0) < (0,0,1) < (0,1,0) < (0,1,1) < (1,0,0)`.
- **S3 (Triangle/Absorption-free — HOLDS UNCONDITIONALLY IN FULL $B_2$!):** Suppose gate $g_{i'}$ ($i' > i$) takes inputs $(w_j, g_i)$ where $g_i$ took $(w_j, w_k)$ (so $j, k < n+i$). Then $g_{i'}$ computes some 2-variable Boolean function $H(w_j, w_k)$:
  - If $H$ is constant or unary, $g_{i'}$ is redundant (size drops to $\le G - 1$, contradicting minimality).
  - Otherwise $H$ is one of the 10 non-degenerate binary functions of $(w_j, w_k)$, hence computable by a **single** canonical 5-op $B_2$ gate $\tilde{g}_{i'}(w_j, w_k)$ (propagating any output-negation flip forward to consumers of $g_{i'}$). Replacing $g_{i'}$ by $\tilde{g}_{i'}$ preserves exact semantics and gate count $G$ while **strictly decreasing $\Phi(C)$** (since $k < n+i$), contradicting minimality of $\Phi(C)$! (If $g_i$ becomes unused or duplicated, size drops strictly below $G$.)
- **S4 (No duplicate gates):** No two gates $i_1 < i_2$ share the same $(j, k, \mathrm{is\_xor}, p_a, p_b)$.

**Lemma B2-3 (Closing the $G^* < G$ Minimum-Size Gap in Full $B_2$ — NO $U_2$ Base Certs Allowed!).**
Because $U_2$ base-LB certs (`base_lb/*.jsonl`) are **NOT** sound in full $B_2$, every $B_2$ UNSAT claim at size $G$ MUST pair with a **$B_2$-sound floor $B_{B_2}(f) \ge G$**:
1. **Unconditional Non-Read-Once Floor:** For any monotone function $f$ on $n$ essential variables that is NOT monotone read-once (verified directly by `is_read_once_cnf`), **$B_{B_2}(f) \ge n$** unconditionally! *(Proof: any $(n-1)$-gate $B_2$ circuit on $n$ essential inputs is a tree/read-once formula; no XOR/XNOR gate can appear in a read-once formula for a monotone function, and every non-linear gate must have monotone polarities, yielding a monotone read-once formula — contradiction. Also proved in `BARE_DELTA2_RATIO_THEOREMS.md` Theorem 3 for all connected $\delta \ge 2$ bare graphs $G \not\cong C_4$.)*
2. **Exact Iterative Sweep from Floor $G_{\min} = n$:** To prove $B_{B_2}(f) \ge G + 1$, certify `UNSAT(n), UNSAT(n+1), ..., UNSAT(G)` sequentially (each step uses the previous step's UNSAT as its $B_2$-sound base LB $B_{B_2}(f) \ge g$!), OR use a $B_2$-sound `PIN_1` inequality ($B_{B_2}(f) \ge B_{B_2}(f|_{x=c}) + 1$, which **IS** 100% sound in full $B_2$ because substituting $x = c$ into an XOR gate $x \oplus w$ yields $w \oplus c$, still eliminating $\ge \mathrm{fo}_C(x) \ge 1$ gate!).
   - **Immediate payoff for `F_2`:** $F_2$ has $n = 8$ essential variables and is non-read-once $\implies B_{B_2}(F_2) \ge 8$ unconditionally! Since $B_{U_2}(F_2) = 9$, **a single $G = 8$ check completely settles $B_{B_2}(F_2) \in \{8, 9\}$!**
   - **Immediate payoff for `F3_bare`:** Once $B_{B_2}(C_6) = 8$ is certified, `PIN_1` on spine $e_1 = 0$ immediately yields **$B_{B_2}(\mathrm{F3\_bare}) \ge 9$** AND at $G = 9$ forces **$\mathrm{fo}_C(e_1) = 1$** with gate index $i < 8$! *(Caution: unlike $U_2$, in full $B_2$ the unique gate $g_i$ fed by $e_1$ MAY be an XOR gate `is_xor[i] = 1` — because setting $e_1 = 0$ on $e_1 \oplus w$ eliminates only 1 gate! Do NOT constrain `pa[i]` when `is_xor[i] = 1`, and do NOT apply `SPLIT_2` or `CTRL` kills in $B_2$!)*

#### 2.2 Exact CNF Encoding Delta (`emit_lrat_fc.cpp` $\to$ `r6_b2/emit_lrat_b2.cpp`)

Relative to `FactoredFC` (`emit_lrat_fc.cpp:307–435`), add per gate $i \in \{0, \dots, G-1\}$ **one** Boolean variable `xr[i]` (`is_xor[i]`):
1. **Canonical XOR polarity pinning:** `(-xr[i], -pa[i])` and `(-xr[i], -pb[i])` (2 binary clauses/gate).
2. **Gate evaluation on each vector $x \in S_{\mathrm{vecs}}$:** Keep `la, rb, ua, ub, v[i]`. Replace the 3 AND clauses (`emit_lrat_fc.cpp:427`) by 7 conditional clauses:
   - When `xr[i] = 0` (AND branch): `(xr[i], -v[i], ua)`, `(xr[i], -v[i], ub)`, `(xr[i], -ua, -ub, v[i])`.
   - When `xr[i] = 1` (XOR branch, where `ua = la, ub = rb` since `pa = pb = 0`): `(-xr[i], -la, -rb, -v[i])`, `(-xr[i], la, rb, -v[i])`, `(-xr[i], -la, rb, v[i])`, `(-xr[i], la, -rb, v[i])`.
3. **S2 tie-break update (`emit_lrat_fc.cpp:382–394`):** On `eqLR = 1`, enforce `(xr[i], pa[i], pb[i]) < (xr[i+1], pa[i+1], pb[i+1])`:
   - `(-eqLR, -xr[i], xr[i+1])` (if `xr[i]=1` then `xr[i+1]=1` — actually impossible by S4! So `(-eqLR, -xr[i])` directly!).
   - When `xr[i] = 0` and `xr[i+1] = 0`, keep the exact existing `(pa, pb)` strict comparison guarded by `xr[i+1]` (if `xr[i+1] = 1` and `xr[i] = 0`, tuple is already strictly increasing!).
4. **S4 duplicate-gate update (`emit_lrat_fc.cpp:402–408`):** Guard the 4 AND duplicate-exclusion clauses with `(xr[i1], xr[i2])`, and add 1 XOR duplicate-exclusion clause `(-sL, -sR, -xr[i1], -xr[i2])`.
5. **Gate-0 `Aut(G)` orbits:**
   - `C_6` ($n=6, |\mathrm{Aut}|=12$): **12** $B_2$ orbits (9 AND + 3 XOR).
   - `K_4` ($n=6, |\mathrm{Aut}|=24$): **8** $B_2$ orbits (6 AND + 2 XOR).
   - `K_{2,3}` ($n=6, |\mathrm{Aut}|=12$): **12** $B_2$ orbits (9 AND + 3 XOR).
   - `F_2` ($n=8, |\mathrm{Aut}|=8$): exact orbits of $\binom{8}{2} \cdot 5 = 140$ bottom gates computed by `compute_b2_orbits()`.
   - `F3_bare` ($n=7, |\mathrm{Aut}|=4$): exact orbits of $\binom{7}{2} \cdot 5 = 105$ bottom gates (using `fo(e_1) = 1`, `i < 8` once $B_{B_2}(C_6) = 8$ is proved; notice in $B_2$, `e_1` CAN appear in a bottom XOR gate, so do NOT drop `e_1` XOR orbits without proof!).

#### 2.3 Ordered Execution Schedule for Phase 2
1. **Smoke + Warmup:** `C_6` at $G = 6, 7$ (`B_{B_2} = 8` or separation!).
2. **Primary Target 1:** `K_4` at $G = 6, 7, 8$ (`B_{B_2} = 9` or separation! Only 8 orbits!).
3. **Primary Target 2:** `K_{2,3}` at $G = 6, 7, 8$ (`B_{B_2} = 9` or separation! 12 orbits!).
4. **Primary Target 3 (Direct Ladder Base Case!):** `F_2` at $G = 8$ (single $G$ needed because $B_{B_2}(F_2) \ge 8$ unconditionally!). If `F_2` is SAT at $G = 8$, we immediately falsify $B_{B_2}(F_k) = 7k - 5$ at $k = 2$! If UNSAT+LRAT, we establish the first Tier-A $B_2$ ladder base case $B_{B_2}(F_2) = 9$ and immediately probe whether XOR helps on $Q_2$ ($n=9, B_{U_2}=11$) via SA!
5. **Primary Target 4:** `F3_bare` at $G = 7, 8, 9$ (using $B_{B_2}(C_6) = 8 \implies B_{B_2}(\mathrm{F3\_bare}) \ge 9$ and $\mathrm{fo}(e_1) = 1$ at $G = 9$, skipping $G = 7, 8$ cleanly via `PIN_1`!).
6. **Analytical $B_2$ Ladder Assessment (`[3.1]`):** Record exact $B_2$ status of Lemmas U1–U4 in `U2_INF_LADDER_PROOF.md`:
   - **Lemma U1 (Output-Mask Surgery):** Still works for any *non-linear* `(x, Z)` gate, but FAILS if $g^* = x \oplus h(Z)$ because XOR has no controlling value!
   - **Lemma U2 ($\mathrm{fo}(p) \ge 2$ & non-XOR collapse):** Explicitly fails on $g'(p, g^*(p, w)) = p \oplus w$ or linear gates; determine whether the Phase 2 empirical results show $B_{B_2} = B_{U_2}$ (motivating a $B_2$ normal-form / affine-substitution theory in Round 7) or $B_{B_2} < B_{U_2}$ (an immediate basis-separation theorem!).

---

### Phase 3 — Targeted $B_{U_2} < B_{\mathrm{mon}}$ & $B_{B_2} < B_{U_2}$ Separation Hunt at $|E| = 8..12$ (`[2.3]`, `[6.1]`)

Because every R34 graph cover $f_G = \bigwedge_{v \in V} \bigvee_{e \ni v} y_e$ is a **read-twice positive CNF**, non-monotone cancellation ($A \land \neg B$ or XOR parity sharing) is most likely to pay off on **high-density, high-clause-overlap, non-read-once** graphs where $\mathrm{UB}_{\mathrm{match}}(G) - |E|$ is large.

1. **Curated Benchmark Suite ($|E| = 8..15$, prioritized at $n = 8..12$):**
   - `Book B_3` ($n=7, B_{\mathrm{mon}}=11$), `K_{2,4}` ($n=8, \mathrm{UB}_{\mathrm{match}}=13$), `K_5 - e` ($n=9, \mathrm{UB}_{\mathrm{match}}=15$), `Book B_4` ($n=9, \mathrm{UB}_{\mathrm{match}}=15$), `K_{3,3}` ($n=9, B_{\mathrm{mon}}=14$), `Prism_3` ($n=9, B_{\mathrm{mon}}=14$), `K_5` ($n=10, \mathrm{UB}_{\mathrm{match}}=17$), `W_5` ($n=10, \mathrm{UB}_{\mathrm{match}}=16$), `K_{2,5}` ($n=10, \mathrm{UB}_{\mathrm{match}}=17$), `F4_bare` ($n=10, \mathrm{UB}_{\mathrm{match}}=15$), `Book B_5` ($n=11, \mathrm{UB}_{\mathrm{match}}=19$), `Q_3` ($n=12, B_{\mathrm{mon}}=19$), `Wagner M_8` ($n=12, B_{\mathrm{mon}}=19$), `K_{3,4}` ($n=12, \mathrm{UB}_{\mathrm{match}}=20$), plus all dense 6-vertex graphs ($|E| = 10..12$, e.g., $K_6 - M$ with $|E|=12$) and `K_6` ($n=15$) / `Petersen` ($n=15$) if SA throughput allows.
2. **Dual Search Engines (`r6_b2/hunt_separations.cpp`):**
   - **Engine A (64-bit Word-Parallel SA + Tabu + Destroy/Repair in BOTH 4-op $U_2$ and 5-op $B_2$):** For $n \le 12$, the entire $2^n$-bit truth table fits in $\le 64$ `uint64_t` words (1–4 KB in L1 cache!), achieving $> 10^6$ full truth-table evaluations/sec/thread. Run multi-start SA initialized from (i) best known monotone circuits with negated-pivot perturbations and (ii) random 4-op $U_2$ / 5-op $B_2$ DAGs, optimizing Hamming distance to $f_G$ at target $G = \mathrm{UB}_{\mathrm{mon}}(G) - 1$ (and $G - 2$).
   - **Engine B (Bounded CEGAR SAT UB Probing):** For $n \le 10$ graphs where SA gets within Hamming distance $\le 4$ (and on `K_{2,4}`, `K_5 - e`, `Book B_4`, `K_{3,3}`, `Prism_3`, `K_5`), run fast SAT synthesis (with S1–S4, NO unproven extra constraints, `max_conflicts = 500,000` per orbit/seed) specifically hunting a **SAT witness** at $G = \mathrm{UB}_{\mathrm{mon}} - 1$ in $U_2$ and $B_2$.
3. **Mandatory Separation Verification:** Any candidate circuit beating $\mathrm{UB}_{\mathrm{mon}}$ MUST ALSO be checked against a matching **monotone** SA/SAT search at the same $G$! Do NOT declare a $B_{U_2} < B_{\mathrm{mon}}$ separation unless BOTH:
   - The $U_2$ (or $B_2$) circuit passes exact $2^n$ truth-table verification in pure Python, **AND**
   - $B_{\mathrm{mon}}(f_G) > G$ is **certified** (via existing Tier-A v5/LRAT proof — e.g. `Book B_3 = 11`, `K_{3,3} = 14`, `Prism_3 = 14`, `Q_3 = 19`, `M_8 = 19`, `F3_bare = 10`, `K_4 = 9`, `K_{2,3} = 9`, `C_6 = 8` — or a new Tier-A MON LRAT/v5 proof for the same graph!). Otherwise label it honestly as a **sub-$\mathrm{UB}_{\mathrm{match}}$ upper bound**, NOT a basis separation!

---

## 4. Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions

Every gate below is a **hard blocker** — no theorem or UNSAT claim may be promoted past Tier D unless all applicable gates pass with exit code `0`:

1. **Gate 1 — Mandatory Planted-Circuit SAT Calibration (`100/100`, 0 False UNSATs) BEFORE Any UNSAT Claim:**
   - Mirror `audit_pkg34_check.py`: write `r6_b2/calibrate_b2_and_bookb3.py` that converts (a) all exact UB circuits (`C_6` @ 8, `K_4` @ 9, `K_{2,3}` @ 9, `F_2` @ 9, `F3_bare` @ 10, `Book B_3` @ 11) AND (b) **`100/100` random irredundant 4v/5v full-$B_2$ circuits** (explicitly containing **at least 1–3 XOR/XNOR gates**, including triangles rewritten via Lemma B2-2 S3!) into canonical 5-op normal form, constructs the exact variable assignment, and asserts **100% of all clauses** of `build_factored_b2_cnf` are satisfied (`0` failures).
   - Additionally calibrate `mode_extra = 3` (`Book B_3` FC) on `25/25` planted 4-op FC circuits satisfying `fo(e_0) = 1, pa = 1, R >= n` (including `Book B_3`'s exact 11-gate UB if applicable, or random circuits with spine `fo = 1`).
2. **Gate 2 — Zero C++ in TCB & Pure-Python RUP Verification + Base-LB Closure:**
   - Every UNSAT claim MUST emit `.vecs` + `.lrat` files verified from scratch by a standalone zero-dependency Python 3 verifier (`verify_lrat_b2_exact.py` / `verify_lrat_bookb3_fc.py`) that recomputes $f_G$ directly from the graph edge list, checks `0 <= x < 2^n`, checks every LRAT RUP step to `[]`, AND certifies the base lower bound $B_{\mathrm{basis}}(f_G) \ge G$ using **only rules sound in that basis** (NO $U_2$ base certs for $B_2$!).
   - Run **tamper self-tests** (flip 1 hint ID, drop 1 orbit, flip 1 bit in `.vecs` $\implies$ verifier MUST reject with non-zero exit).
3. **Gate 3 — Exact $2^n$ Truth-Table & Basis-Separation Anti-Goodhart Check:**
   - Any claimed $B_{U_2} < B_{\mathrm{mon}}$ or $B_{B_2} < B_{U_2}$ separation MUST pass an independent pure-Python $2^n$ truth-table check of the smaller circuit AND cite a Tier-A lower bound proving the weaker basis strictly exceeds that gate count. Never mistake "$B_{U_2} < \mathrm{UB}_{\mathrm{match}}$" for "$B_{U_2} < B_{\mathrm{mon}}$"!
4. **Gate 4 — Compute Budgets & Honest Negative-Result Stop Conditions:**
   - **Per-orbit CDCL cap:** `max_conflicts = 4,000,000` (and wall-clock cap `20 min` per benchmark on `OMP_NUM_THREADS=8`).
   - **If `Book B_3` FC ($G=10$, 9 orbits) exceeds cap on a subset of orbits:** Do NOT add unaudited symmetry constraints! Either (i) verify sound v4 `CTRL`/`NCTRL`/`PAIR_XY(dx+dy)` pre-kills or a proved 2nd-variable fanout reduction (checked by planted SAT calibration!), or (ii) report the exact partial orbit table (`k/9` UNSAT+LRAT, remaining orbits timed out) honestly at Tier D.
   - **If a $B_2$ target (`F_2` @ 8 or `F3_bare` @ 9) exceeds cap:** Report exact conflict counts, completed orbits (`k/M`), and any best SA upper bounds honestly at Tier D; do NOT claim equality from timeout!
   - **If Phase 3 finds 0 separations across all targeted $n = 8..12$ graphs:** That is a **valid, informative negative empirical result** (document exact graph list, SA evaluation counts, best $B_{\mathrm{mon}}$ vs. $B_{U_2}$ vs. $B_{B_2}$ UBs achieved, and Hamming-distance floors; do NOT fudge or cherry-pick non-R34 functions to simulate a separation).

---

## 5. Self-Contained Copy-Pasteable Continuation Prompt

```text
You are executing Continuation Unit CU4 (Full-B_2 XOR/XNOR Basis Frontier, B_FC(Book B_3), & FC-vs-MON Separation Program) for the R34 Boolean Circuit Complexity project.

HARD RULES:
- NEVER touch /home/bcdennis/Projects/moustales.
- Put ALL new files in a new subdirectory `r6_b2/` under `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch`.
- Use `OMP_NUM_THREADS=8` max for parallel C++.
- Zero C++ in the verification TCB: every Tier-A lower bound must be verified from scratch by a zero-dependency Python 3 stdlib verifier checking trimmed LRAT RUP proofs + a basis-sound base lower bound (`B >= G`).
- NEVER claim any UNSAT result until the CNF encoder passes `100/100` planted-circuit SAT calibration (0 false UNSATs), including circuits with XOR/XNOR gates for B_2!
- NEVER conflate `B < UB_match` with a basis separation `B_{U_2} < B_mon` or `B_{B_2} < B_{U_2}`: every claimed separation requires BOTH a 2^n truth-table-verified circuit in the stronger basis AND a Tier-A lower bound strictly above it in the weaker basis.

READ THESE VERIFIED GROUND-TRUTH FILES FIRST:
1. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_FC_EXACT_PROOF.md
2. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_lrat_fc.cpp
3. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_lrat_fc_exact.py
4. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_MON_EXACT_PROOF.md
5. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_pkg34_check.py
6. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/base_f2_9.jsonl
7. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/BARE_DELTA2_RATIO_THEOREMS.md

EXECUTE THESE 3 ORDERED PHASES:

PHASE 1 — Close `B_FC(Book B_3)` (10 vs 11) in U_2 [Items 2.6-bookb3, 4.3]:
- Book B_3 has 5 vertices {0..4}, 7 edges e_0=(0,1) [spine], (0,2),(1,2),(0,3),(1,3),(0,4),(1,4), |Aut|=12 fixing e_0.
- Already proved at Tier A: B_mon(Book B_3) = 11, B_FC(K_{2,3}) = 9, Book B_3|_{e_0=0} = K_{2,3}, so B_FC(Book B_3) >= 10.
- At G = 10 in canonical 4-op all-AND U_2: fo(e_0) = 1 into unique gate g_i (i < 9) with pa[i] = 1, other input k >= 7 (verify e_0 in ess(Book B_3|_{e_m=b}) for all m=1..6, b in {0,1} inside the Python verifier!), and ub_i(x) = 1 on flip inputs x in {42, 84}. This leaves exactly 9 Aut(Book B_3) FC bottom-gate orbits: (1,2,*), (1,3,*), (1,4,*) x {(0,0),(0,1),(1,1)}.
- Implement `r6_b2/emit_lrat_bookb3_fc.cpp` and `r6_b2/verify_lrat_bookb3_fc.py` (with planted SAT calibration first!), run all 9 orbits, and settle B_FC(Book B_3) = 11 (Tier-A LRAT) OR extract a 2^7-verified 10-gate U_2 separation!

PHASE 2 — Canonical 5-Op Full-B_2 (with XOR/XNOR) Exact SAT/LRAT [Items 3.1, 6.1, 5.3-b2]:
- Extend FactoredFC's 4-op all-AND normal form to the lossless 5-op B_2 normal form: add `xr[i]` per gate (`xr[i]=1` pins `pa[i]=pb[i]=0` and computes `la ^ rb`; `xr[i]=0` computes `(la ^ pa[i]) & (rb ^ pb[i])`). S1, S2 (ordered by `(right, left, xr, pa, pb)`), S3 (unconditionally valid in B_2 via potential minimization since every 2-var function is <=1 B_2 gate!), and S4 all hold for minimum-size B_2 circuits.
- CRITICAL: Do NOT use U_2 `base_lb/*.jsonl` certs to close the G* < G minimum-size gap in B_2! Use ONLY B_2-sound floors: non-read-once floor `B_{B_2}(f) >= n` + exact iterative sweep `G = n, n+1, ...` and/or B_2-sound `PIN_1` (`B_{B_2}(f) >= B_{B_2}(f|_{x=c}) + 1`). Note `F_2` (n=8, non-RO) needs ONLY a single `G = 8` check to settle `B_{B_2}(F_2) in {8, 9}`!
- Write `r6_b2/calibrate_b2.py` verifying 100/100 random irredundant 4v/5v B_2 circuits (explicitly including XOR/XNOR gates!) + all exact UBs satisfy 100% of `build_factored_b2_cnf` clauses.
- Run `r6_b2/emit_lrat_b2.cpp` + pure-Python `r6_b2/verify_lrat_b2_exact.py` in order: `C_6` (G=6,7), `K_4` (G=6,7,8), `K_{2,3}` (G=6,7,8), `F_2` (G=8), `F3_bare` (G=9 using B_{B_2}(C_6)=8 => fo(e_1)=1 & i<8, allowing XOR on e_1!). Report exact results and analyze the B_2 obstruction for Lemma U1/U2 on F_k.

PHASE 3 — Targeted U_2 < MON & B_2 < U_2 Separation Search at n = 8..12 [Item 2.3]:
- Build `r6_b2/hunt_separations.cpp` (64-bit word-parallel SA/Tabu + bounded CEGAR SAT UB probe) targeting dense/high-overlap R34 covers: `K_{2,4}`, `K_5 - e`, `Book B_4`, `K_{3,3}`, `Prism_3`, `K_5`, `W_5`, `K_{2,5}`, `F4_bare`, `Book B_5`, `Q_3`, `Wagner M_8`, `K_{3,4}`, and dense 6-vertex graphs (|E|=10..12).
- Verify any hit on all 2^n truth-table inputs AND check whether B_mon strictly exceeds G. If 0 separations are found, report exact search stats honestly at Tier C/D.

DELIVERABLES (in `r6_b2/`):
- `CU4_RESULTS.md` (with epistemic tiers, exact counts, SHA-256 manifest, honest barriers/timeouts),
- `emit_lrat_bookb3_fc.cpp`, `verify_lrat_bookb3_fc.py`,
- `emit_lrat_b2.cpp`, `verify_lrat_b2_exact.py`, `calibrate_b2.py`,
- `hunt_separations.cpp` + verification log showing exit code 0 on all verifiers and tamper tests.
```
