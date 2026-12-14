# CU1 — Lean 4 Kernel Formalization & Human-Readable Journal Compression of the Infinite $U_2$ Ladder Theorem

**Continuation Unit:** `CU1`  
**Owner Role:** Formalization & General Theory Continuation Architect (`@cont-formal`)  
**Target Epistemic Tier Upgrade:** **Tier B** (Python 3 stdlib verifiers + audited prose Lemmas U1–U4 + `380,000` empirical $U_2$ falsification checks) $\longrightarrow$ **Tier A+ (Zero-`sorry` Lean 4 Kernel-Verified Theorem over Pure Lean 4 Core + 1-Page Referee-Checkable Journal Table)**  
**Target Deliverable Directory:** Create subdirectory `r6_lean4/` inside `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch` (NEVER touch `/home/bcdennis/Projects/moustales`).

---

## 1. Header & Traceability Table

### Post-Mortem Traceability Matrix

| Item ID | Section | Post-Mortem Finding / Gap | How `CU1` Resolves or Disposes of It |
|---|---|---|---|
| **`[3.2]`** | Sec 3 (Gaps) | No Lean 4 / Coq / Isabelle formalization of Lemmas U1–U4, the symbolic induction rules, or the all-$k$ coupled induction (`Theorem U2-A` & `Corollary U2-B`). | Formalizes the complete free-complement $U_2$ circuit semantics, all 8 required concrete v4 rules, all 5 symbolic rules, Lemmas U1–U4, Theorem U2-A, Corollary U2-B, and the matching $7k - 5$ upper bound inside pure Lean 4 (`v4.36.0` already installed on host) with `#print axioms` free of `sorryAx` and `Lean.ofReduceBool`. |
| **`[4.4]`** | Sec 4 (Cutting Room) | Porting `U2_INF_LADDER_PROOF.md` (~600–900 lines of Lean 4) was deferred during Round 5. | Delivers a concrete 7-module pure Lean 4 Core project (`R34Ladder/`, zero Mathlib bloat, ~750–950 LOC) with exact module, datatype, and lemma signatures derived directly from the 55-decl base cert footprint and 71-node symbolic cert. |
| **`[4.5]`** | Sec 4 (Cutting Room) | Compressing the 71-node `u2_inf_sym.jsonl` into a 1-page human-readable derivation table for journal submission. | Compresses all 71 nodes (`#0..#70`) and all 16 goals into 3 reusable helper macros (`M_P`, `M_R`, `M_X`) plus a 16-row single-page LaTeX/Markdown table (complete verified blueprint provided in Phase 4 below) with an automated 1:1 diff-checker against `u2_inf_sym.jsonl`. |
| **`[5.2]`** | Sec 5 (Another Mathematician) | Relying on `380,000` random/adversarial Python circuit tests (`falsify_u2_inf_ladder.py`) is empirical sanity-checking, not mathematical proof; formalize the 4 elementary lemmas in Lean 4 instead. | Replaces empirical TCB reliance on `falsify_u2_inf_ladder.py` with machine-checked constructive/classical kernel proofs of Lemmas U1–U4 for ALL circuits of ALL sizes, demoting `falsify_u2_inf_ladder.py` to a historical pre-formalization sanity check. |
| **`[2.5]`** | Sec 2 (Losses) | Standalone concrete v4 certificate for `F_8 = 51` (`DDQ_opp(6) = 41`) stalled at `1,732 / 1,740` top-level FG cases due to a v4 negative-slack barrier on tight 29-var cofactor `x14 = 0` (`UB = 39`, proved `37`). | **Explicit Archival Disposition (Non-Blocking):** Once `B(F_k) = B_mon(F_k) = 7k - 5` for ALL $k \ge 1$ is kernel-checked in Lean 4, instantiating $k = 8$ immediately yields a 1-line kernel-verified theorem `theorem f8_exact : B (F 8) = 51` with zero concrete v4 explosion. No further engineering budget is spent on concrete v4 `F_8`. |
| **`[5.3-f8]`** *(part of `[5.3]`)* | Sec 5 (Another Mathematician) | Skip chasing finite concrete `F_8 = 51` once the all-$k$ theorem is proved, redirecting effort to higher-leverage targets ($B_2$, `Q_4`, `Q_3` FC, protected tightness). | Formalizes this strategic decision: archives `r5_f7/README_R5_F7.md` as a completed characterization of the concrete v4 FG-vocabulary ceiling at $k = 8$, and derives `F_8 = 51` (plus `F_100 = 695`, etc.) as trivial corollaries of the Lean 4 all-$k$ theorem. |

### Why These Items Form ONE Cohesive Work Unit
All six items concern the **same theorem** — Colin N. Kupitz's Infinite $U_2$ R34 Ladder Theorem $B(F_k) = B_{\mathrm{mon}}(F_k) = 7k - 5\ (\forall k \ge 1)$ — and its **epistemic elevation from Tier B to journal-grade Tier A+**. Formalizing `U2_INF_LADDER_PROOF.md` in Lean 4 (`[3.2]`, `[4.4]`, `[5.2]`) directly exploits the 3-macro / 16-row human compression of `u2_inf_sym.jsonl` (`[4.5]`) — because each compressed row becomes a 3-to-8 line Lean 4 lemma rather than a 71-node JSON parser — and simultaneously renders the concrete v4 `F_8 = 51` wall (`[2.5]`, `[5.3-f8]`) mathematically obsolete.

---

## 2. Verified Ground-Truth Baseline

### 2.1 Workstation Toolchain Discovery (Verified on Disk)
Contrary to the Round-5 report's sandboxed observation (`r34_round5_infinite_ladder_summit.md`, Section 1, Non-Claim #1), **Lean 4 is already installed on this host** under `/home/bcdennis/.elan/bin`:
- `/home/bcdennis/.elan/bin/lean` — `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- `/home/bcdennis/.elan/bin/lake` & `/home/bcdennis/.elan/bin/elan` — installed toolchains: `leanprover/lean4:v4.19.0`, `leanprover/lean4:v4.34.1`, `leanprover/lean4:v4.36.0`
- Note for sandboxed agents: `/home/bcdennis/.elan/bin` is outside the default sandbox PATH, so `lake build` / `lean` invocations require host PATH access (`BypassSandbox: true` when building Lean). Using **pure Lean 4 Core (`Init` / `Std`, ZERO Mathlib)** guarantees offline builds in seconds with zero network fetches.

### 2.2 Verified Source Artifacts (Exact Disk Paths, Sizes, & SHA-256s)

| File (Verified on Disk) | Bytes | Lines | Exact SHA-256 |
|---|---:|---:|---|
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/r34_round5_infinite_ladder_summit.md` | 23,803 | 137 | `f97b6e5c7f10010908fe569dce4e7f4399982da28f16fd0cfd748a74f59d7513` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_ledger.md` | 22,443 | 144 | `eabd493c99a5bf9d76c2c5d2f1a8856aec5eac053e9acfa2c4c2eeec0d48d227` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` | 30,102 | 224 | `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/u2_inf_sym.jsonl` | 10,314 | 72 | `0a46062218053ac7b5938661b947e3ad03ed3aa330a0c9f96bc3b4bc6428dc0c` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/verify_u2_inf_ladder.py` | 34,206 | 737 | `51f8a0203e983688422f1a4f24c96afc17917b0dc14cbd0640f4e57fde5a01fc` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/falsify_u2_inf_ladder.py` | 24,921 | 664 | `5c8455b0b8de98cdff3aca0d2647b37d2b48fc90b304a4f94ec881f5389a0273` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/base_f2_9.jsonl` | 753 | 6 | `ab33a3f9e9d309b8b497230ab9a116032b7f67d111d686d4456f05c113d02f87` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/base_q2_11.jsonl` | 1,343 | 10 | `1c2ca2e4d82722bcea04b00dce9edfd3558b5b20a0fcd082fbd819c4a8db53d4` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/base_ddq2_13.jsonl` | 25,310 | 37 | `0d31736c8a6558fbfd4fea3a4e9fd61a8e68627a74c91a69d05578ed950ee588` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/base_q2_t10_9.jsonl` | 790 | 6 | `571bc48c8eac9e16be85238177763834b67ee5f6f3ee1d3574304b3ab8553833` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/verify_cert_v4.py` | 24,319 | 472 | `83678d6309ccdeacbb8b01fbbe903fdffaedd23bc2d7d86a189512105065369f` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/README_R5_F7.md` | 3,236 | 39 | `51a71df32fbf4671ad9d5e05ad953d57df90701231f9f092379e6cb8f20a0726` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/f7_fc_44.jsonl` | 4,136,549 | 3,005 | `ecaa5c0279611697e452ba163ab5fd29933d0fda1a295a750079e43611191dcd` |

### 2.3 Exact Already-Proved State vs. Exact Open Gap

**Already Proved (Tier B + Tier-A Base/Symbolic Certs):**
1. **Concrete FC $U_2$ base cases at $k = 1, 2$** (`55` total declarations across 4 files, all passing unmodified `verify_cert_v4.py` in `"free_complement"` mode):
   - `F_1 >= 2` (3 essential variables $\implies B \ge 2$).
   - `base_f2_9.jsonl`: `5` decls (`BASE_NON_RO`: 2, `SPLIT_2`: 1, `PIN_1`: 2) $\implies B(F_2) \ge 9$.
   - `base_q2_11.jsonl`: `9` decls (`BASE_NON_RO`: 3, `SPLIT_2`: 2, `BASE_ESS`: 1, `F1_XESS_PAIR`: 1, `PIN_1`: 2) $\implies B(Q_2) \ge 11$.
   - `base_q2_t10_9.jsonl`: `5` decls (`BASE_NON_RO`: 1, `BASE_ESS`: 1, `F1_XESS_PAIR`: 1, `REDUCE_DUP`: 2) $\implies B(Q_2(1, 0)) \ge 9$.
   - `base_ddq2_13.jsonl`: `36` decls (`BASE_NON_RO`: 5, `SPLIT_2`: 4, `PIN_1`: 14, `REDUCE_UNIT`: 5, `BASE_ESS`: 1, `F1_XESS_PAIR`: 3, `REDUCE_DUP`: 3, `FIRST_GATE`: 1 with 180 cases: `CTRL_X`: 102, `CTRL_Y`: 57, `NCTRL_X`: 10, `NCTRL_Y`: 8, `SPLIT_POL_X`: 3) $\implies B(DDQ(2)) \ge 13$.
   - **Critical minimalist footprint discovery:** Zero uses of `BASE_E2_COLLAPSE`, `F1_SEMANTIC_CASCADE`, `REDUCE_RO_COMP`, `PAIR_XY`, `SAME_POL_5`, or `MON_DICHOT_5` appear in any of the 4 base certificates! Only **8 concrete rules** (and **5 FG kinds**) are needed in Lean 4!
2. **Symbolic induction DAG (`u2_inf_sym.jsonl`):** `71` nodes (`#0..#70`), `16` goals (`DDQ_cof:p=1` shares node `#12` with `H1_next:T'(1,0)`), **0 `FIRST_GATE`**, using only `BASE_H0` (3), `BASE_H4` (3), `BASE_H1` (1), `PIN_1` (33), `REDUCE_UNIT` (12), `SPLIT_2` (10), `REDUCE_DUP` (7), and `F1_XESS_PAIR` (2).
3. **Analytic prose proof (`U2_INF_LADDER_PROOF.md`, 224 lines):** Step 0 (7 forced fanout-1 pairwise-distinct gates), Lemma U1 (Global $U_2$ Output-Mask Surgery), Lemma U2 ($\mathrm{fo}(p) \ge 2$ & non-XOR collapse), Lemma U3 (Triple-Kill $g_{e_{w'}}$ on $A_1 = \{x_g=1, e_{w'}=1, t_g=1\}$ via DAG cycle), Lemma U4 (Triple-Kill $g_r$ on $A_2 = \{r=1, e_{w'}=1, u=0\}$), and Corollary U2-B ($Q_k \implies F_{k+1}$).
4. **Finite concrete v4 `F_8 = 51` status (`README_R5_F7.md`):** Reached `1,732 / 1,740` FG cases; all 8 open cases stall on the tight 29-var cofactor `x14 = 0` (`UB = 39`, proved `37`) where every `PAIR_XY` restriction has negative slack. Concrete `F_7 = 44` (`f7_fc_44.jsonl`, `3,004` decls) is already Tier A.

**Exact Open Gap:**
1. The soundness of all 8 concrete rules, all 5 symbolic rules, the 4-tail-state surjectivity lift for all $k \ge 2$, and Lemmas U1–U4 currently lives in human prose (`U2_INF_LADDER_PROOF.md`) and unverified Python code (`verify_u2_inf_ladder.py`), not inside a proof assistant kernel.
2. `u2_inf_sym.jsonl` is stored as 71 bitmask-encoded JSON lines, making human referee verification tedious compared to a 1-page algebraic derivation table.

---

## 3. Concrete Architecture & Technical Plan

Create a self-contained pure Lean 4 Core project in `r6_lean4/R34Ladder/` (inside `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch`) using `leanprover/lean4:v4.36.0` with **zero Mathlib dependencies** (fast, deterministic, offline).

### Phase 1 — Core Circuit Semantics & Gate Elimination Library (`Circuit.lean`, `CNF.lean`, `GateElim.lean`)

1. **`R34Ladder/Circuit.lean` (~140 LOC):**
   - Represent an $n$-input $U_2$ circuit of size $m$ as a topologically ordered array/list of gates (giving **acyclicity by construction** — no graph-cycle lemmas needed for basic evaluation!):
     ```lean
     structure U2Gate (numWires : Nat) where
       a : Fin numWires
       pa : Bool
       b : Fin numWires
       pb : Bool
       pc : Bool
     -- Semantics: ((val a ^^ pa) && (val b ^^ pb)) ^^ pc
     -- Topologically ordered circuit of size m on n inputs:
     -- gate k (0 ≤ k < m) has inputs in Fin (n + k)
     ```
   - Alternatively (to make **Lemma U1 rewiring** and **DAG reachability / cycle proofs in Lemma U3** effortless without dependent-type index juggling), represent a circuit as a `DagCircuit n m` with an explicit topological ordering witness `topo : ∀ i : Fin m, (g i).a < n + i ∧ (g i).b < n + i` (or an arbitrary `Fin m` DAG with `Acyclic : WellFounded Edge` — **recommended**: store `Fin m` gates + `Acyclic` proof, because Lemma U1 deletes gate `g*`, rewires consumers to primary input `x` [in-degree 0], and appends `g'_out` [out-degree 0], preserving `Acyclic` in 15 lines without re-indexing any gate IDs!).
   - Define `eval : U2Circuit n → (Fin n → Bool) → Bool`, `Computes C f`, `U2Complexity f (k : Nat) := ∃ C, C.size ≤ k ∧ Computes C f`, and exact `B_U2 f := Nat.find ...` (or work directly with the relational predicate `LB f k := ∀ C, Computes C f → k ≤ C.size`, which avoids `Nat.find` / Choice friction completely!).
   - Define `Essential f v`, `NonConst f`, `restrict f v val`, `Irredundant C`, `fanout C w`, `deletedOn C assign`, and prove the foundational **Restriction Deletion Lemma**:
     `theorem restrict_size_le : Computes C f → ¬Const (restrict f assign) → ∃ C', Computes C' (restrict f assign) ∧ C'.size + |deletedOn C assign| ≤ C.size`.
   - Define `MonotoneCircuit n` (subset of `U2Circuit` with `pa = pb = pc = false` for AND, `pa = pb = pc = true` for OR) and prove `B_U2 f ≤ B_mon f`.

2. **`R34Ladder/CNF.lean` (~110 LOC):**
   - Positive monotone CNF as `List (List (Fin n))` (or `Finset`/bitmask `List Nat`), `evalCNF`, `restrictCNF`, `subsumption-free normalization`, and semantic equivalence `evalCNF (norm cnf) = evalCNF cnf`.
   - Graph-cover constructors `F_k (k : Nat)`, `Q_k (k : Nat)`, `P_k (k : Nat)`, `DDQ_k (k : Nat)`, `Q_k_t10 (k : Nat)`, `DQ_good_k (k : Nat)` with explicit variable indexing matching `verify_u2_inf_ladder.py:605-668`.
   - Constructive matching upper-bound circuit `build_Fk_ub (k : Nat) : MonotoneCircuit (5*k - 2)` proving `size = 7*k - 5` and `∀ x, eval (build_Fk_ub k) x = evalCNF (F_k k) x` for **all $k \ge 1$**.
   - **Constructive 4-Tail-State Surjectivity Lemma** for all $k \ge 2$ on BOTH `Q_k` and `F_k` (generalizing lines 601–654 of `verify_u2_inf_ladder.py` from `k = 2..15` to **all $k \ge 2$**!).

3. **`R34Ladder/GateElim.lean` (~220 LOC):**
   Prove soundness of the **exact 8 concrete rules** needed for `base_*.jsonl` and `u2_inf_sym.jsonl` directly from `LB f k`:
   1. `rule_BASE_ESS`: `LB f (|ess f| - 1)` (standard fan-in-2 wire-counting induction).
   2. `rule_BASE_NON_RO`: if `f` is non-constant and not read-once (verified via an explicit witness: e.g., either an induced $P_4$-clause pattern or a pair of variables that cannot be separated in any read-once tree — note that for the 11 concrete `BASE_NON_RO` leaves in `base_*.jsonl`, providing an explicit 4-variable/witness-based non-RO certificate makes the Lean proof ~30 lines instead of formalizing Gurvich's full cograph theorem!).
   3. `rule_REDUCE_UNIT`: unit clause `{v}` $\implies$ `LB f (k + 1)` from `LB (f|_{v=1}) k`.
   4. `rule_REDUCE_DUP`: duplicate variables `u, v` appearing in identical clause sets $\implies$ `LB f (k + 1)` from `LB (f|_{v=0}) k` (note: in $U_2$, if `f(x)` depends on `u, v` only through `u ∨ v`, any circuit computing `f` has `|C| ≥ B(f|_{v=0}) + 1`; proved cleanly via first-gate on `u`/`v` or standard 1-gate elimination on symmetric pair `u ∨ v`).
   5. `rule_PIN_1`: essential `v` with `|ess f| > 1` $\implies$ `LB f (k + 1)` from `LB (f|_{v=a}) k`.
   6. `rule_SPLIT_2`: `f|_{v=0}, f|_{v=1}` non-constant $\implies$ `LB f (min k0 k1 + 2)` (if `fo(v) ≥ 2`, deleting `v` kills `≥ 2` gates on both branches; if `fo(v) = 1`, setting `v` to its controlling value kills `g_v` and `out(g_v) ≠ ∅`, `≥ 2` gates).
   7. `rule_F1_XESS_PAIR`: unconditional $r = 2$ Cross-Essentiality Pair Cascade (`|D(v1=a1, v2=a2)| ≥ 4` when `fo(v1) = fo(v2) = 1`, `v2 ∈ ess(f|_{v1=a1})`, `v1 ∈ ess(f|_{v2=a2})`, non-const `f|_{v1=a1, v2=a2}`).
   8. `rule_FIRST_GATE` (ONLY the 5 kinds used in `base_ddq2_13.jsonl`: `CTRL_X`, `CTRL_Y`, `NCTRL_X`, `NCTRL_Y`, `SPLIT_POL_X` — plus the general $U_2$ non-XOR collapse lemma `g'(x, g(x, y))` used both here and in Lemma U2!).

### Phase 2 — Base Cases & Reflective Checker (`BaseCerts.lean`, ~120 LOC + generated data)

- **Zero `native_decide` policy:** Write a pure Lean `Bool`-valued certificate checker `checkBaseCert` for the 4 base files (`55` total declarations: `base_f2_9`, `base_q2_11`, `base_q2_t10_9`, `base_ddq2_13`), and prove the **Soundness Theorem** `checkBaseCert_sound : checkBaseCert cert = true → LB (evalCNF cert.root) cert.target` using Phase 1's 8 rules!
- For the 11 `BASE_NON_RO` leaves across the 4 base files, attach a tiny explicit non-read-once witness (e.g., 4 variables whose restriction is $P_4$ / $C_4$ / $K_3$ non-RO, checked by a 20-line Bool lemma proving `¬ReadOnce`, avoiding Gurvich's full theorem in TCB!).
- Discharge `checkBaseCert base_* = true` via kernel `rfl` / `decide` (NOT `native_decide`!). With only 55 decls and 180 FG cases on `n ≤ 10` variables using `UInt16` bitmasks, kernel reduction takes `< 2 seconds` and introduces **zero** `Lean.ofReduceBool` axioms!
- Result: Four kernel-verified base theorems: `lb_F2 : LB (F_k 2) 9`, `lb_Q2 : LB (Q_k 2) 11`, `lb_DDQ2 : LB (DDQ_k 2) 13`, `lb_Q2_t10 : LB (Q_k_t10 2) 9`.

### Phase 3 — Lemmas U1–U4 & Symbolic Induction (`SymCert.lean`, `PrefixCone.lean`, `InfiniteLadder.lean`)

1. **`R34Ladder/SymCert.lean` (~160 LOC):**
   - Formalize `SymState` (`clauses : List UInt16`, `g_sat w_sat : Bool`, `g_mask w_mask : UInt16`) and its interpretation `evalSym T st : (Fin 9 → Bool) → (Z_rest → Bool) → Bool` parameterized by ANY monotone host `T` satisfying `(S1)` + `(S2)` (4-tail-state surjectivity on `Z_rest`).
   - Prove the **Semantic Faithfulness Lemma:** Under `(S1)+(S2)`, for any non-dead normalized `st`, `evalSym T st` is non-constant and its semantic essential variables on `Fin 9` equal `sym_ess_mask st` exactly.
   - Prove all 16 goals of `u2_inf_sym.jsonl` directly from `(H0)`, `(H4)`, `(H1)` and Phase 1's 5 rules (`REDUCE_UNIT`, `REDUCE_DUP`, `PIN_1`, `SPLIT_2`, `F1_XESS_PAIR`), mirroring the compressed 3-macro / 16-row table in Phase 4! (No JSON parsing needed — direct structured Lean proof terms of ~5 lines per goal.)

2. **`R34Ladder/PrefixCone.lean` (~320 LOC) — Kernel Proof of Lemmas U1–U4:**
   - Define `prefixCone C P` (inductive reachability from `P`), `pureZ C P`, `minimalInCone C P g`, and `topZAndChainLen C P : Nat` (explicit structural recursion bounded by `C.size`, since every step peels a distinct fanout-1 gate).
   - **Existence of Maximizer:** Given `∃ C, Computes C F ∧ C.size ≤ B0 + 8`, pick a circuit `C*` minimizing `C.size` and then maximizing `topZAndChainLen C P` (elementary finite `Nat` extremal principle on `0 ≤ topZAndChainLen ≤ C.size` — zero Mathlib required!).
   - **Finite Semantic Preconditions (`check_u2_semantics` in Lean):** Prove all 1,280 prefix$\times$tail assertions (zero-support essentiality for `{tg, tw, p, u}`, `ℓ_E` dep on `x_g`, `ℓ_R` dep on `{x_g, x_w}`, `0/21` mutual kills, `60/60` `(P, P)` discharges, Lemma U3/U4 non-kill and `Z = 1_Z` witnesses) via kernel `decide` on `Fin 256 × Fin 5` (instant in Lean 4 kernel!).
   - **Step 0 (`step0_seven_fo1`):** Pairwise distinctness of `{g_xg, g_xw, g_r, g_tg, g_tw, g_ewp, g_u}` with controlling polarities `(1,1,1,1,1,1,0)`.
   - **Lemma U1 (`lemma_U1_mask_surgery`):** Construct `C'` by deleting `g*`, rewiring consumers to `x ^^ α ^^ γ`, and appending `g'_out = out(C*) && (h(Z) ^^ b)`. Prove `C'.size = C*.size`, `Acyclic C'`, `Computes C' F`, and `topZAndChainLen C' P ≥ topZAndChainLen C* P + 1` (using that `g*` cannot be the bottom of `A_top,Z(C*)` because `|P| = 6` variables are essential).
   - **Lemma U2 (`lemma_U2_fo_p_ge_2`):** Prove `U2_non_xor_collapse` (`g'(p, g*(p, w))` collapses to `≤ 1` $U_2$ gate) and both cases `a = 0` (`|D(p=0)| ≥ 3`) and `a = 1` (`|D(p=0)| ≥ 3 ∨ |D(p=1)| ≥ 4`), concluding every minimal gate of `G_P(C*)` is `g_ewp` or `g_r`.
   - **Lemma U3 (`lemma_U3_triple_kill_gE`):** Prove all 6 directed edges among `{g_1, g_2, g_3}` impossible (including the `Z = 1_Z` polarity sign-flip contradiction on `g_2 → g_3`), 0 edges from `S` into `{g_1, g_2}`, and finite case split on `|M| + |B| ≤ 2` yielding the directed cycle `m ~> ℓ_E → g_2 → m` at `s* = g_3`, contradicting `Acyclic C*`.
   - **Lemma U4 (`lemma_U4_triple_kill_gR`):** Prove only `g_1 → g_2` (with `fo(g_1) ≥ 2`) is possible among `{g_r, g_ewp, g_u}`, 0 edges from `S` into `g_1`, and all 4 sinks `s* ∈ {g_1, g_2, g_3, m}` contradict semantic essentiality of `u`, `e_w'`, or `r`.
   - Combine Lemmas U1–U4 with `prefixCone_nonempty` to prove `theorem thm_U2_A_part3 : LB F (B0 + 9)`.

3. **`R34Ladder/InfiniteLadder.lean` (~90 LOC):**
   - Assemble **Theorem U2-A** (`H0`, `H4`, `H1` $\implies$ `H0_next`, `H1_next`, `H4_next`).
   - Assemble **Corollary U2-B** by `Nat.rec` from `k = 2` base cases (`BaseCerts.lean`) + `F_k → F_{k+1}` via `H0_next` + matching upper bound `build_Fk_ub`:
     ```lean
     theorem infinite_u2_ladder_exact (k : Nat) (hk : 1 ≤ k) :
         LB (evalCNF (F_k k)) (7 * k - 5) ∧
         (∃ C : MonotoneCircuit (5 * k - 2), C.size = 7 * k - 5 ∧ Computes C (evalCNF (F_k k)))
     ```
   - Add explicit 1-line archival instantiation for `[2.5]` / `[5.3-f8]`:
     ```lean
     theorem f8_exact_from_all_k : LB (evalCNF (F_k 8)) 51 := (infinite_u2_ladder_exact 8 (by decide)).1
     ```

### Phase 4 — 1-Page Human-Readable Journal Compression of `u2_inf_sym.jsonl` (`[4.5]`)

Inspection of all 71 nodes (`#0..#70`) of `u2_inf_sym.jsonl` reveals that **every single one of the 16 goals** reduces to **3 reusable helper macros** (`M_P`, `M_R`, `M_X`) plus **one 16-row table** (fitting cleanly on 1 journal page!):

- **Macro `M_P(H, v_r, v_t)` (Pendant-Clause $+3$ / $+4$ Gadget, nodes `#14-#16`, `#20-#22`, `#36-#38`, `#47-#49`, `#52-#54`):**
  For any host $H$ not mentioning $\{p, u\}$ with $\mathrm{lb}(H) = \beta$:
  1. $H \land (v_t \lor p) \land (p \lor u) \ge \beta + 3$ via `SPLIT_2(u)`: $u=0 \to \mathrm{UNIT}(p) \to H$ ($+1$); $u=1 \to \mathrm{PIN}(p=1) \to H$ ($+1$).
  2. Adding fresh $v_r$ into the second clause gives $H \land (v_r \lor v_t \lor p) \land (p \lor u) \ge \beta + 4$ via `PIN(v_r = 0)` ($+1$) + Step (1).
- **Macro `M_R(H_0)` (Rung-Split $+3$ Gadget, nodes `#1-#3`):**
  On $H_0$ (`BASE_H0`, $\beta = 0$) with $g=\{t_g\}, w=\{t_w\}$: $(r \lor t_w) \land (r \lor t_g \lor e_{w'}) \ge +3$ via `SPLIT_2(e_{w'})`: both $e_{w'}=0$ and $e_{w'}=1$ reduce to $H_0$ via `PIN(r = 1)` ($+1$).
- **Macro `M_X(H, a)` (Cross-Essentiality $+6$ Gadget, nodes `#23-#29` & `#39-#45`):**
  On any host $H$ with $w=\{t_w\}$ ($\mathrm{lb}(H) = \beta$), adding $(r \lor a) \land (p \lor u) \land (r \lor t_w \lor p)$ adds $+6$ via `F1_XESS_PAIR(a=0, u=0)`:
  - Non-ctrl $a=1$: $M_P(H, r, t_w)$ gives $\beta + 4$;
  - Non-ctrl $u=1$: `PIN(p=0)` ($+1$) + `SPLIT_2(a)` ($+2$, `UNIT(r)` / `PIN(r=1)` $+1$) gives $\beta + 4$;
  - Both-ctrl $a=0, u=0$: `UNIT(r)` + `UNIT(p)` gives $\beta + 2 = (\beta + 6) - 4$.

#### Complete Verified 16-Goal Compression Blueprint (100% Mapped to `u2_inf_sym.jsonl` `#0..#70`)

| # | Goal | Target | JSONL Node (Cone) | Base Hyp | 1-Line Human-Readable Derivation |
|---:|---|---:|---:|---|---|
| 1 | `H0_next:T+rung` | `+7` | `#8` (9) | H0, H4 | `PIN(x_g=0, x_w=0)` (+2) $\to$ `SPLIT(e_{g'})` (+2): `0` $\to$ `M_R(H0)` (+3); `1` $\to$ `DUP(r, e_{w'})` (+1) + `H4` (+2). |
| 2 | `H1_next:T'(1,0)` | `+5` | `#12` (4) | H4 | `DUP(x_w, t_w)` (+1) $\to$ `DUP(r, e_{w'})` (+1) $\to$ `PIN(x_g=0)` (+1) $\to$ `H4` (+2). |
| 3 | `DDQ_cof:p=1` | `+5` | `#12` (4) | H4 | **Identical state to Goal #2 (`#12`).** |
| 4 | `DDQ_cof:u=0` | `+6` | `#62` (5) | H4 | `UNIT(p)` (+1) $\to$ Goal #2 (`#12`, +5). |
| 5 | `DDQ_cof:u=1` | `+7` | `#65` (9) | H0, H4 | **Isomorphic to Goal #1 (`#8`) under $p \leftrightarrow e_{g'}$** (`#63-#65` reuse `#3, #5`). |
| 6 | `DDQ_cof:xg=0` | `+7` | `#18` (6) | H4 | `PIN(x_w=0)` (+1) $\to$ `M_P(H4_{tg,ewp}, r, t_w)` (+4 over `H4` `#13` [+2]). |
| 7 | `DDQ_cof:xw=0` | `+7` | `#32` (6) | H4 | `PIN(x_g=0)` (+1) $\to$ `#17` = `M_P(H4_{tg,ewp}, r, t_w)` (+4 over `H4` `#13` [+2]). |
| 8 | `DDQ_cof:r=0` | `+7` | `#34` (6) | H4 | `PIN(x_g=0, x_w=0)` (+2) $\to$ `M_P(H4_{tg,ewp}, -, t_w)` (`#16`, +3 over `H4` `#13` [+2]). |
| 9 | `DDQ_cof:tw=0` | `+7` | `#51` (6) | H4 | `PIN(x_g=0, e_{w'}=0)` (+2) $\to$ `M_P(H4_{r,tg}, -, r)` (`#49`, +3 over `H4` `#9` [+2]). |
| 10 | `DDQ_cof:ewp=0` | `+7` | `#56` (6) | H4 | `PIN(x_g=0, x_w=0)` (+2) $\to$ `M_P(H4_{r,tg}, -, r\lor t_w)` (`#54`, +3 over `H4` `#4` [+2]). |
| 11 | `DDQ_cof:p=0` | `+6` | `#61` (7) | H0 | `UNIT(u)` (+1) $\to$ `PIN(x_g=0, x_w=0)` (+2) $\to$ `M_R(H0)` (`#3`, +3). |
| 12 | `DDQ_cof:ewp=1` | `+6` | `#58` (7) | H0 | `DUP(x_g, t_g)` (+1) $\to$ `PIN(x_w=0)` (+1) $\to$ `M_P(H0, r, t_w)` (`#39`, +4 over `H0` `#35`). |
| 13 | `DDQ_cof:tg=0` | `+7` | `#46` (12) | H0 | `PIN(x_w=0)` (+1) $\to$ `M_X(H0, e_{w'})` (`#45`, +6 over `H0` `#35`). |
| 14 | `DDQ_cof:xg=1` | `+6` | `#31` (13) | H1 | `DUP(t_g, e_{w'})` (+1) $\to$ `PIN(x_w=0)` (+1) $\to$ `M_X(H1, t_g)` (`#29`, +6 over `H1` `#19` [-2]). |
| 15 | `DDQ_A1:xg1_ewp1_tg1` | `+3` | `#66` (6) | H1 | `PIN(x_w=0)` (+1) $\to$ `M_P(H1, r, t_w)` (`#23`, +4 over `H1` `#19` [-2]). |
| 16 | `DDQ_A2:r1_ewp1_u0` | `+3` | `#70` (4) | H0 | `UNIT(p)` (+1) $\to$ `DUP(x_g, t_g)` (+1) $\to$ `DUP(x_w, t_w)` (+1) $\to$ `H0` (`#67`, +0). |

Deliver both `JOURNAL_TABLE_U2_INF.md` and `JOURNAL_TABLE_U2_INF.tex` plus a Python cross-checker `verify_journal_table_equiv.py` that replays the 3 macros + 16 rows symbolically and asserts bit-for-bit goal-state equality with `u2_inf_sym.jsonl`.

---

## 4. Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions

### Mandatory Verification Gates (ALL Must Exit 0)
1. **Clean Kernel Build:**
   ```bash
   PATH="/home/bcdennis/.elan/bin:$PATH" lake build
   ```
2. **Zero `sorry` / Zero Custom Axioms / Zero `native_decide` Gate:**
   ```bash
   ! grep -rnE '\b(sorry|admit|axiom |native_decide|implemented_by|extern)\b' R34Ladder/
   ```
   And run a dedicated check file `R34Ladder/CheckAxioms.lean`:
   ```lean
   import R34Ladder.InfiniteLadder
   #print axioms R34Ladder.infinite_u2_ladder_exact
   #print axioms R34Ladder.f8_exact_from_all_k
   ```
   **Acceptance Criterion:** `#print axioms` output MUST be a subset of `{propext, Classical.choice, Quot.sound}` — strictly ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`!
3. **Anti-Goodhart Specification Audit (Preventing Vacuous Definitions):**
   - Explicitly test `eval (build_Fk_ub k) x = evalCNF (F_k k) x` on concrete small $k = 1, 2, 3$ and verify `F_k 1` has 3 vars & 2 clauses, `F_k 2` has 8 vars & 4 clauses, `F_k 3` has 13 vars & 6 clauses (preventing an accidentally vacuous `F_k` or broken `Computes`).
   - **Hostile Tamper / Negative-Test Gate (`R34Ladder/TamperTests.lean`):** Confirm via `#guard_msgs` / expected-failure checks that:
     - Corrupting `base_f2_9`'s target from `9` to `10` causes `checkBaseCert` to return `false`;
     - Dropping the `Z = 1_Z` essentiality hypothesis in Lemma U3 or the `Acyclic` hypothesis causes the Lean proof to fail;
     - `F_k 1` is proved to have a 2-gate circuit (`size = 2`), falsifying any buggy `LB` definition that could prove `LB (F_k 1) 3`.
4. **Journal Compression Equivalence Gate:**
   - `python3 verify_journal_table_equiv.py` must verify all 16 goals of the 1-page table match `u2_inf_sym.jsonl` (`0a460622...`) identically and pass `verify_u2_inf_ladder.py` (`51f8a020...`).

### Explicit Stop Conditions & Honest Failure Modes
- **Kernel Reduction Timeout on `base_ddq2_13`:** If kernel `decide` on the 180 FG cases of `base_ddq2_13.jsonl` exceeds 30s, DO NOT reach for `native_decide`! Instead, split `base_ddq2_13` into 36 individual `def` lemmas (1 per decl) and check the 180 FG cases in 6 batches of 30 via `decide` on `UInt16` bitmasks (each batch takes `< 0.5s` in the Lean 4 kernel).
- **Discovery of Any Hidden Gap in `U2_INF_LADDER_PROOF.md`:** If Lean's typechecker refuses a step in Lemmas U1–U4 (e.g., an implicit assumption on `fo(out(C*)) = 0`, constant-wire handling, or `g*` polarity normalization), **STOP and report the exact gap honestly** rather than adding an axiom or `sorry`! Patching a subtle proof step in both Lean 4 and `U2_INF_LADDER_PROOF.md` is a genuine scientific win.
- **Archival Stop Rule for Concrete `F_8 = 51` (`[2.5]`, `[5.3-f8]`):** Under NO circumstances spend cycles writing new C++ emitters or v4 rules for concrete `DDQ_opp(6) = 41` / `F_8 = 51`. Its sole artifact in CU1 is the 1-line kernel instantiation `f8_exact_from_all_k` and an explicit archival note referencing `r5_f7/README_R5_F7.md`.

---

## 5. Self-Contained Copy-Pasteable Continuation Prompt

```markdown
You are executing Continuation Unit CU1: **Lean 4 Kernel Formalization & 1-Page Journal Compression of the Infinite $U_2$ R34 Ladder Theorem** ($B(F_k) = B_{\mathrm{mon}}(F_k) = 7k - 5$ for ALL $k \ge 1$).

### Hard Rules & Workspace Boundaries
- NEVER touch `/home/bcdennis/Projects/moustales`.
- Write ALL new files inside a new directory `r6_lean4/` under `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch`.
- Lean 4.36.0 is ALREADY installed at `/home/bcdennis/.elan/bin/lean` and `/home/bcdennis/.elan/bin/lake` (prepend `/home/bcdennis/.elan/bin` to `PATH`). Use **pure Lean 4 Core (`Init` / `Std`) with ZERO Mathlib dependencies** so builds work offline in seconds.
- ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, and ZERO `native_decide` (`#print axioms` must contain NO `sorryAx` and NO `Lean.ofReduceBool`).
- Do NOT work on finite concrete v4 `F_8 = 51` (`[2.5]` / `[5.3-f8]`): archive it as a 1-line corollary `f8_exact_from_all_k` of the all-$k$ Lean 4 theorem.

### Ground-Truth Source Files to Read First
1. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` (SHA-256 `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3`)
2. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/u2_inf_sym.jsonl` (SHA-256 `0a46062218053ac7b5938661b947e3ad03ed3aa330a0c9f96bc3b4bc6428dc0c`, 71 nodes, 16 goals)
3. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/verify_u2_inf_ladder.py` (SHA-256 `51f8a0203e983688422f1a4f24c96afc17917b0dc14cbd0640f4e57fde5a01fc`)
4. Concrete base certs (`55` total decls, only 8 concrete rules + 5 FG kinds needed):
   - `base_f2_9.jsonl` (`ab33a3f9...`, 5 decls)
   - `base_q2_11.jsonl` (`1c2ca2e4...`, 9 decls)
   - `base_q2_t10_9.jsonl` (`571bc48c...`, 5 decls)
   - `base_ddq2_13.jsonl` (`0d31736c...`, 36 decls, 1 `FIRST_GATE` w/ 180 cases using only `CTRL_X/Y, NCTRL_X/Y, SPLIT_POL_X`)

### Ordered Execution Plan
1. **Scaffold `r6_lean4/R34Ladder/`** (`lakefile.toml`, `lean-toolchain` pinned to `leanprover/lean4:v4.36.0`) with 7 modules:
   - `Circuit.lean`: `U2Circuit` (DAG + `Acyclic` witness so Lemma U1 rewiring preserves indices cleanly), `MonotoneCircuit`, `eval`, `Computes`, `LB`, `Essential`, `Irredundant`, `deletedOn`, and the Restriction Deletion Lemma.
   - `CNF.lean`: positive CNF, `F_k`, `Q_k`, `DDQ_k`, `Q_k_t10`, constructive matching UB circuit `build_Fk_ub` (`size = 7k - 5` for all $k \ge 1$), and constructive 4-tail-state surjectivity for ALL $k \ge 2$ on `Q_k` and `F_k`.
   - `GateElim.lean`: soundness proofs for ONLY the 8 needed concrete rules (`BASE_ESS`, witness-checked `BASE_NON_RO`, `REDUCE_UNIT`, `REDUCE_DUP`, `PIN_1`, `SPLIT_2`, `F1_XESS_PAIR`, and `FIRST_GATE` with `CTRL_X/Y, NCTRL_X/Y, SPLIT_POL_X`) + `U2_non_xor_collapse`.
   - `BaseCerts.lean`: reflective `Bool` checker `checkBaseCert` + soundness theorem + kernel-verified `lb_F2`, `lb_Q2`, `lb_DDQ2`, `lb_Q2_t10` (batch `decide` if needed; NEVER use `native_decide`).
   - `SymCert.lean`: `SymState`, Semantic Faithfulness under `(S1)+(S2)`, and direct structured proofs of all 16 goals of `u2_inf_sym.jsonl` via the 3 helper macros (`M_P`, `M_R`, `M_X`).
   - `PrefixCone.lean`: `topZAndChainLen`, extremal circuit `C*`, kernel-checked `1,280` finite semantic checks, Step 0, and Lemmas U1, U2, U3 (directed cycle contradiction against `Acyclic`), and U4 $\implies$ `LB F (B0 + 9)`.
   - `InfiniteLadder.lean`: `theorem_U2_A`, `infinite_u2_ladder_exact (k ≥ 1)`, `f8_exact_from_all_k`, and `CheckAxioms.lean`.
2. **Produce 1-Page Journal Compression (`[4.5]`):** Write `JOURNAL_TABLE_U2_INF.md`, `JOURNAL_TABLE_U2_INF.tex`, and `verify_journal_table_equiv.py` asserting 1:1 goal equivalence with `u2_inf_sym.jsonl`.
3. **Pass All Verification & Anti-Goodhart Gates:**
   - `lake build` exits `0`;
   - `grep` confirms zero `sorry`/`admit`/`axiom`/`native_decide`;
   - `#print axioms R34Ladder.infinite_u2_ladder_exact` prints only standard Lean axioms (no `sorryAx`, no `Lean.ofReduceBool`);
   - `TamperTests.lean` confirms corrupted targets/premises fail;
   - `verify_journal_table_equiv.py` exits `0`.
4. Deliver a concise completion report with exact file paths, SHA-256s, `#print axioms` output, and build timings.
```
