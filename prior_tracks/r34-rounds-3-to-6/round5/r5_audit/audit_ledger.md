# R34 Round-5 Hostile Independent Audit Ledger

Maintained by `@auditor`. Every endorsed claim MUST have:
- Independent zero-dependency Python 3 stdlib verification (exit code 0),
- Exact graph-to-CNF isomorphism & Edmonds Blossom `nu(G)` / `UB_match` check (for graph-cover claims),
- Hostile adversarial falsification (>= 50,000 circuits, 0 violations, non-vacuous hits) for any new atomic rule,
- Explicit Epistemic Tier (Tier A / B / C / D) and full SHA-256 digests.

---

## Verified Wins

### 1. Standalone Pure-v4 Ladder Chain up to `F_7 = 44` (`r5_f7/certs/`) — **Tier A (ENDORSED)**
Verified independently via `verify_cert_v4.py` + `hostile_audit_tools.py` exact graph-to-CNF isomorphism + Edmonds Blossom `nu(G)` / `UB_match(G)` check (0 new rules added to TCB!):

| Certificate | Graph Match | Vars / Clauses | `nu` | `UB_match` | Proved LB | Decls | FG Cases | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `dq_opp_4_fc_28.jsonl` | `DQ_opp(4)` | 21 / 10 | 4 | 28 | **28** (tight) | 420 | 3,172 | `a78f781b257a50ee90d61a03f04889bc7bfb394af486d218f9661edc38cbeccf` |
| `f6_fc_37.jsonl` | `F_6` ($2 \times 6$) | 28 / 12 | 6 | 37 | **37** (tight) | 486 | 3,172 | `7ad54d47ffb0fc18bb2806af8bdf4230e7f707192b8f4fc5cf18e29254c81fae` |
| `ddq_same_5_fc_34.jsonl` | `DDQ_same(5)` | 25 / 12 | 5 | 34 | **34** (tight) | 2,921 | 20,016 | `655332cde781bf0347ea24977351f56daefc79eab39650cd06eab02d4d013d75` |
| `dq_same_5_fc_35.jsonl` | `DQ_same(5)` | 26 / 12 | 5 | 35 | **35** (tight) | 2,922 | 20,016 | `6d1be41e86ee98352b984b93dba1a4256c5f81a9103a4fb75b6d8a2e6954ad01` |
| `q6_fc_39.jsonl` | `Q_6` | 29 / 13 | 6 | 39 | **39** (tight) | 2,930 | 20,016 | `a0cfe1ce08f12d50294fd61dd6efa457d9aa41450053497792d4b02562c9eb19` |
| `p6_fc_40.jsonl` | `P_6` | 30 / 13 | 6 | 40 | **40** (tight) | 2,962 | 20,016 | `66aa858b1bf16dec35767b7e34b30be599c02b2cb75cb3db9df984a5326cbba4` |
| `f7_fc_44.jsonl` | `F_7` ($2 \times 7$) | 33 / 14 | 7 | 44 | **44** (tight) | 3,004 | 20,016 | `ecaa5c0279611697e452ba163ab5fd29933d0fda1a295a750079e43611191dcd` |

---

## Rejected / Falsified / Flagged Attempts (Caught by Hostile Audit!)
1. **`r5_q3/verify_lrat_fc_exact.py:374` (initial `#27` submission, REJECTED in `#28` -> FIXED & PASSED in `#31`):**
   - Initial `F3_bare` pre-filter used an **unsound `PAIR_XY` count** `c0 = dx + dy + 1 = 5` for `(cx == a, cy == b)` (`dx = dy = 2`), which has an explicit S1+S3+S4 counterexample ($g_0 = (x \oplus a) \land (y \oplus b) \to h$, $g_x = (x \oplus (1-a)) \land z_1$, $g_y = (y \oplus (1-b)) \land z_2$: only **4** gates killed, not 5!) and falsely eliminated 6 bottom gates = **2 missing `Aut(F3_bare)` orbits** `(3,4,1,1)` and `(3,5,0,1)`.
   - Also flagged the **$G^* < G$ minimum-size TCB gap** under S1/S3/S4 (`UNSAT(G, S1..S4)` proves $B \ne G$, requiring $B \ge G$ first) and the **`K_3` ($\nu=1$) boundary case** in Pkg 4 Theorem 2(2).
   - **Resolution (`#31`):** `@q3-sat-killer` fixed `PAIR_XY` to sound `dx + dy` (`41/84` sound-v4-killed), added & refuted both missing orbits (`15/15` surviving FC orbits UNSAT), added 4 audited pure-v4 `base_lb/*.jsonl` certs to BOTH `verify_lrat_fc_exact.py` and `verify_lrat_mon_exact.py`, and corrected Pkg 4 prose. Full re-audit PASSED (`#32`).
2. **Honest Unproved Barriers (NOT claimed as proved):**
   - **Standalone concrete v4 cert for `DDQ_opp(6) = 41 => F_8 = 51`** (`r5_f7/README_R5_F7.md`, `#29`): reached `1,732/1,740` FG cases before hitting a structural v4 FG vocabulary barrier on tight `UB = LB` sub-cofactors (symbolically proved by `@inf-ladder`'s Tier-B general $U_2$ theorem `#22`!).
   - **`COVER(Q_4) >= 50`** (`#27`): v5 emitter with `MON_OR_UNIT_PIVOT` exhausted its 3M-node budget on both blocking e11 targets (`>= 40`); `Q_4` stays at `49`.
   - **Strict FC < MON separation on R34 bare graph covers:** NONE found across all tested graphs (`C_6, K_4, K_{2,3}, F3_bare, Two_C4_bridge` all proved $B_{\mathrm{FC}} = B_{\mathrm{mon}}$ at Tier A; SA across all 45 connected $\delta \ge 2$ $|V| \le 6, |E| \le 9$ graphs + larger graphs found 0 separations).
   - **2-connected bare graphs beating `UB_match` other than $C_4$:** Open (`C_4` is the unique such graph for $|V| \le 6$; $C_4$-windmills $D_4^{(m)}$ corrected — do NOT hit ratio `2/3`).

### 2. New Atomic Monotone Rule `MON_OR_UNIT_PIVOT` + `COVER(Q_3) = 19` + All Cubic Graphs $n = 6, 8$ + `Two_C4_bridge = 11` — **Tier A (ENDORSED)**
- **Analytical Proof Audit (`r5_q3/MON_OR_UNIT_PIVOT_PROOF.md`):** Line-by-line hostile check of Steps 1–4 (`h_0, h_1` OR; `fo(g)=1` into AND `c_1`; `fo(c_1)=1` into OR `q`; Case A `z->q`; Case B `z->a_2->q` incl. `q->h_0` check; minimal-ancestor `U` 6-gate kill under `u=v=0`; antichain prime-implicate witness $\alpha$). **100% mathematically airtight.**
- **Verifier Code Audit (`r5_q3/verify_cert_v5_mon_pivot.py`):** Zero weakened v4 checks; enforces all 5 distinct essential vars, both 3-clauses, all 8 essentialities, non-constancy of all 12 cofactors, `{z}` unit clause in `f00`, and all 11 monotone child bounds. **APPROVED for v5.**
- **Independent Hostile Falsification (`r5_audit/hostile_falsify_mon_pivot.cpp`):**
  - Attack 1 (120,000 targeted + random circuits): `3,920` irredundant syntactic hits, `19` tight 11/12 boundary hits, **`0` violations**.
  - Attack 2 (202,000 adversarial SA hill-climbing evals targeting hardest branches): `14,745` valid syntactic hits, `1,167` tight irredundant 11/12 hits, **`0` violations**.
  - Combined with `@q3-sat-killer`'s 282k harness: **>604,000 circuits tested, 0 violations**.
- **Exhaustive Cubic Graph Enumeration (`r5_audit/audit_q3_r5.py`):** Independently enumerated all connected simple cubic graphs on $n = 4, 6, 8$ (`1, 2, 5` graphs); verified exact `nu = n/2` and exact matching UB circuits on all $2^{ne}$ inputs (`64/64`, `512/512`, `4096/4096`), plus exact `11`-gate MON UB for `Two_C4_bridge` (`512/512` inputs, `< UB_match = 13`).
- **8 Standalone v5 JSONL Certificates (`r5_audit/certs_q3_r5/`):** All 8 pass `verify_cert_v5_mon_pivot.py` + exact graph-to-CNF isomorphism (`two_c4_bridge_fc_11.jsonl` also passes unmodified Round-4 `verify_cert_v4.py` in FC mode!):

| Certificate | Graph Match | Mode | `nu` / `UB_match` | Proved LB | Decls | FG Cases (`PIVOT`) | SHA-256 |
|---|---|---|---:|---:|---:|---:|---|
| `cover_q3_mon_19.jsonl` | `COVER(Q_3)` (`cubic_8v_#3`) | MON | 4 / 19 | **19** (exact) | 133 | 2,256 (24) | `6f16749640d52ccda7a979e180e021c8f7094e725de0288328dcc3459eb4eae8` |
| `wagner_m8_mon_19.jsonl` | `Wagner M_8` (`cubic_8v_#4`) | MON | 4 / 19 | **19** (exact) | 389 | 7,568 (24) | `0e1d611d9eefe0f6961d0b2021dc7e308ce18c3ca9f41226ce38def541e22bd0` |
| `cubic8_two_diam_mon_19.jsonl` | `Cubic8 (4 tri)` (`cubic_8v_#0`) | MON | 4 / 19 | **19** (exact) | 242 | 3,818 (24) | `514bb5d44a76a21382b35c11e6d43340a67169fbf728f15872a2dd70487d9dc1` |
| `cubic8_t2_mon_19.jsonl` | `Cubic8 (2 tri)` (`cubic_8v_#1`) | MON | 4 / 19 | **19** (exact) | 526 | 5,554 (24) | `bbade1de6e99c2ac35a3fd2485d4ea53bda8fb633972f14005b84326c4ab1847` |
| `cubic8_t1_mon_19.jsonl` | `Cubic8 (1 tri)` (`cubic_8v_#2`) | MON | 4 / 19 | **19** (exact) | 458 | 5,874 (24) | `a35f319fb29cf5f657eebbadadc4fa4dcbc887eb42d98da489981d4d53fac6aa` |
| `k33_bare_mon_14.jsonl` | `K_{3,3}` (`cubic_6v_#1`) | MON | 3 / 14 | **14** (exact) | 31 | 240 (18) | `8b242f5bff7304df7c45f1899dec15bf8c84a6a6efc6cd7c49d8ab9ac0929ded` |
| `prism3_bare_mon_14.jsonl` | `Prism_3` (`cubic_6v_#0`) | MON | 3 / 14 | **14** (exact) | 49 | 220 (18) | `f0630dd3c239ad0687af065cecafa0d1ffc651739881961f006c4acf73d7a00a` |
| `two_c4_bridge_fc_11.jsonl` | `Two_C4_bridge` | FC | 4 / 13 | **11** (exact $<13$) | 7 | 0 (0) | `ea206c95382b01541ea601aa89891505a69bd188ad3c0be536a2098a6f1d0ef6` |

### 3. Monotone Infinite R34 Ladder Theorem: $B_{\mathrm{mon}}(F_k) = 7k - 5$ for ALL $k \ge 1$ (`r5_inf/`) — **Tier B (with Tier A base + symbolic certs; ENDORSED)**
Also proves $B_{\mathrm{mon}}(Q_k) = 7k - 3$, $B_{\mathrm{mon}}(P_k) = 7k - 2$, $B_{\mathrm{mon}}(DDQ(k)) = 7k - 1$, $B_{\mathrm{mon}}(DQ_{\mathrm{good}}(k)) = 7k$ for all $k \ge 2$, AND its 9-node symbolic certificate `H0_next:T+rung` strictly strengthens Round-4's Universal Theorem U in **general FC $U_2$** (requiring ONLY `BASE_H0` and `BASE_H4`).
- **Hostile Analytical Audit (`r5_inf/MONOTONE_INF_LADDER_PROOF.md`):**
  - Checked 4-tail-state surjectivity on $Z_{\mathrm{rest}} = Z \setminus \{x_g, x_w\}$ for ALL $Q_k, F_k$ ($k \ge 2$) — holds explicitly via rung/rail edges `(v_g, v_w), (v_g, u_g), (v_w, u_w)`.
  - Checked good/weak corner parity swap (`v'_g` adjacent to `v_w` stays in same color class as `(0,0)`) and exact bipartite matching $\nu(DDQ(k)) = k$ for all $k \ge 2$.
  - Checked Lemma 1 (Prefix-OR Impossibility), Lemma 2 (Push-Up Surgery acyclicity + semantic equivalence + minimum-size preservation), Lemma 3 (`fo(p) >= 2` deletion bound), all 30 `(P, P)` pairs by hand, and Subcase 2B (`x=p` surgery cleanly removes `p` from minimal gates of $\mathcal{G}_P(C')$, zero loop!). **100% mathematically airtight.**
  - Minor prose polish noted: state 4-tail-state surjectivity explicitly on $Z_{\mathrm{rest}} = Z \setminus \{x_g, x_w\}$ so Theorem A's statement matches `monotone_inf_sym.jsonl` verbatim (already true for all $Q_k, F_k$, $k \ge 2$).
- **Independent Verification (`r5_audit/audit_inf_r5.py`, exit code 0):**
  - Unmodified Round-4 `verify_cert_v4.py` + exact graph-to-CNF iso + Edmonds Blossom `nu`/`UB_match` on all 3 base certs (`base_f2_9.jsonl`: 5 decls, `ab33a3f9...`; `base_q2_11.jsonl`: 9 decls, `1c2ca2e4...`; `base_ddq2_13.jsonl`: 36 decls, 180 FG, `0d31736c...`).
  - `verify_monotone_inf_ladder.py`: 5/5 stages PASS (`48` symbolic nodes in `monotone_inf_sym.jsonl`, `25bc09b8...`; 320 TT checks; 30/30 `(P,P)` + 12/12 `(P,Z)` closed; exact $2^n$ UBs `k=1..3` + gate counts `k=1..50`).
  - `falsify_monotone_prefix_cone.py` (`b74055c5...`): `105,000` monotone circuits (`20k` Claim A, `25k` Claim B with `1,269` valid hits / `394` `w in G_P`, `60k` Claims C/D with `5,260`/`7,519` minimal hits), **`0` violations**.

### 4. Tier-A Trimmed LRAT Exact Monotone Proofs (`r5_q3/` + `r5_audit/lrat_mon_r5/`) — **Tier A (ENDORSED)**
Zero C++ in TCB! Independently audited Lemmas 1–3 (`r5_q3/LRAT_MON_EXACT_PROOF.md`), exact CNF encoding (`start_s2 = 1` avoiding Gate-0-vs-S2 conflict, exact Sinz-AMO `amo_r[i][p] <=> pair_index(i) <= p`, S1–S4, Book $B_3$ spine Lemma 3), and pure-Python LRAT RUP verifier (`r5_q3/verify_lrat_mon_exact.py`).
- **Hostile Planted-Circuit Satisfiability Calibration (`r5_audit/audit_lrat_r5.py`):**
  - All 5 exact minimum-size UB circuits (`C_6` @ `G=8`, `K_4` @ `G=9`, `K_{2,3}` @ `G=9`, `F3_bare` @ `G=10`, `Book B_3` @ `G=11`) after `Aut(G)` + Kahn lex-min canonicalization satisfy **100% of all clauses** of `build_mon_cnf` (`16,965` to `48,656` clauses).
  - **`100/100`** random irredundant 4v/5v monotone circuits satisfy **100% of all clauses** (`0` false UNSATs!).
- **Independent Pure-Python LRAT Verification (`verify_lrat_mon_exact.py` on `r5_audit/lrat_mon_r5/`, exit code 0, `38` `.lrat` files, `3,388,227,252` bytes, bundle SHA-256 `e270b6f5f5522ebfc3bbabd328a65bc7f1db5bfdd72ffe22fe4ba920a7e58a9a`):**
  - **`C_6` bare:** `B_mon = 8` EXACT (`6/6` orbits UNSAT, `31,250` RUP steps, `64/64` UB)
  - **`K_4` bare:** `B_mon = 9` EXACT (`4/4` orbits UNSAT, `111,721` RUP steps, `64/64` UB — completes **8/8 connected cubic graphs $n \le 8$** at Tier A!)
  - **`K_{2,3}` bare:** `B_mon = 9` EXACT (`6/6` orbits UNSAT, `172,146` RUP steps, `64/64` UB)
  - **`F3_bare` ($2 \times 3$ ladder):** **`B_mon = 10` EXACT [UPGRADED Tier C $\to$ Tier A!]** (`16/16` orbits UNSAT, `2,313,647` RUP steps, `128/128` UB)
  - **`Book B_3` bare ($K_{1,1,3}$):** **`B_mon = 11 = UB_match` EXACT [OPEN 10 vs 11 SETTLED AT TIER A!]** (via `K_{2,3}=9 => fo(e_0)=1` Lemma 3, `6/6` surviving orbits UNSAT, `1,919,395` RUP steps, `128/128` UB)
- **Script SHA-256s:** `LRAT_MON_EXACT_PROOF.md` (`76fe3d1f...`), `verify_lrat_mon_exact.py` (`b36899a7...`), `emit_lrat_mon_all.cpp` (`9726510a...`).

### 5. General Free-Complement $U_2$ Infinite R34 Ladder Theorem: $B(F_k) = B_{\mathrm{mon}}(F_k) = 7k - 5$ for ALL $k \ge 1$ (`r5_inf/`) — **Tier B (with Tier A FC base + 71-node symbolic certs; ENDORSED)**
Also proves in general FC $U_2$: $B(Q_k) = 7k - 3$, $B(P_k) = 7k - 2$, $B(DDQ(k)) = 7k - 1$, $B(DQ_{\mathrm{good}}(k)) = 7k$, $B(Q_k(1, 0)) = 7k - 5$ for ALL $k \ge 2$!
- **Hostile Analytical Audit (`r5_inf/U2_INF_LADDER_PROOF.md`, `241a3901...`):**
  - Audited `u2_inf_sym.jsonl` (`71` nodes, 16 goals, `0a460622...`): `H0_next` (9 nodes), `H1_next` (4 nodes), all 12 1-var cofactors, and `DDQ_A1`/`DDQ_A2` (+3 each) using ONLY `BASE_H0/H4/H1` + 5 FC-sound rules (0 `FIRST_GATE`).
  - Audited **Lemma U1** (Global $U_2$ Output-Mask Surgery maximizing finite-bounded $|A_{\mathrm{top},Z}(C^*)|$): verified `g*` cannot be `g_{t+1}` or a side input, `fo(out(C*))=0` in minimal `C*`, exact $U_2$ negation absorption, and consequences for `{tg,tw,p,u}`, `\ell_E(Z)` dep on `x_g`, `\ell_R(Z)` dep on `{x_g, x_w}`.
  - Audited **Lemma U2** (General $U_2$ `fo(p)>=2` & `g'(p, g*(p,w))` non-XOR collapse) & `(P,P)` classification.
  - Audited **Lemma U3** (Triple-Kill `g_E` on `A_1={xg=1,ewp=1,tg=1}`): checked all 6 direct edges incl. sign-flip `g_2 -> g_3` polarity proof at `Z = 1_Z`, 0 edges into `g_1`/`g_2` from `S`, and Case II `s*=g_3` directed cycle `m ~> g_2 -> m`.
  - Audited **Lemma U4** (Triple-Kill `g_R` on `A_2={r=1,ewp=1,u=0}`): checked all 6 direct edges incl. `g_1 -> g_3` at `Z = 1_Z` and all 4 Case II sinks killing surviving vars.
  - **100% mathematically airtight across general non-monotone free-complement $U_2$!**
- **Independent Verification (`r5_audit/audit_u2_inf_r5.py`, exit code 0):**
  - Unmodified Round-4 `verify_cert_v4.py` + independent graph-to-CNF iso + Blossom check on ALL 4 FC base certs (`base_f2_9.jsonl`: 5d, `ab33a3f9...`; `base_q2_11.jsonl`: 9d, `1c2ca2e4...`; `base_ddq2_13.jsonl`: 36d, `0d31736c...`; `base_q2_t10_9.jsonl`: 5d, `571bc48c...`).
  - `verify_u2_inf_ladder.py` (`51f8a020...`): 6/6 stages PASS (71 sym nodes, 16 goals, 1,280 TT checks, 0/21 mutual kills, 60/60 `(P,P)` cases, 4-tail surjectivity `k=2..15`, $2^n$ UBs).
  - `falsify_u2_inf_ladder.py` (`5c8455b0...` on disk): **380,000** general FC $U_2$ circuits (`8,243` U1 hits, `9,435` U2 hits, `1,204` U3 hits incl. `183` tight `d_a1=6`, `3,020` U4 hits incl. `2,721` tight `d_a2=6`), **`0` VIOLATIONS**.

### 6. Round-5 Infinite Protected Graph Families & Gallai-Edmonds Package (`r5_families/`) — **Tier A (concrete instances) + Tier B (infinite theorems; ENDORSED)**
Uses **ZERO new unaudited atomic rules** — strictly audited Round-4 v4 general free-complement $U_2$ rules enforced by sealed LCF-style `ConcreteKernel` + `SymbolicKernel`.
- **Hostile Kernel & Proof Audit (`r5_families/verify_families_r5.py` `e832730a...`, `README_R5_FAMILIES.md` `7ad66386...`):**
  - Audited `ConcreteKernel` (lines 166-383) & `SymbolicKernel` (lines 389-541): 100% faithful to Round-4 v4 FC $U_2$ rules; `8/8` tamper/forgery self-tests cleanly rejected.
  - Audited Theorems 1–7: Forests, Hairy Trees $T_0$ (ZERO FG), Cycles $C_k$, Unicyclic graphs $U$ (closing Paw/direct-leaf gap via Gallai-Edmonds + irreducible $H_0$), Generalized Windmills & Mixed Flowers (incl. `k_i=3` triangle-petal JNC check in `Fl_1bit`), Universal Even-Cycle Petal $+5q-1$ (ZERO FG, cacti), exact $K_{2,2..5}$ / Book $B_{2..5}$ (**NEW $B_5 = 26$**) / Fans $F_{1,2..5}$, infinite `4m+4` / `4m+6` cascade bounds, and sharp $m=6$ v4 barrier.
  - Minor prose boundary note (zero flaw in any theorem): in Preliminaries #2(b) (`ANY_HUB`), explicitly note that hub clause $C_h$ is non-subsumed in normalized $G$ (holds automatically for all $T_0$ and all protected $G^{+ext}$).
- **Independent Verification (`r5_audit/audit_families_r5.py`, exit code 0):**
  - Independent Edmonds Blossom `UB_match` formula check on Books $B_{2..7}$, $K_{2,2..7}$, Fans $F_{1,2..7}$, Windmills $\mathrm{Wd}(3/4/5, 1..4)$: PASS.
  - `verify_families_r5.py`: ALL 9/9 stages PASS (`51,678` symbolic + `817,565` concrete sealed `Thm`s, `7,247,604` FG cases, `212/212` schematic FG cases, **383/383 connected unicyclic $n = 3..9$ (OEIS A001429)** + 3 large $n \le 19$, 36 Windmills/Flowers + 3 cacti, `11/11` $2^N$ UB truth-table checks).
  - `check_k23_bare.cpp` (`bd59a96c...`): independently compiled & run -> `B_mon(K_{2,3,bare}) = 9` EXACT (Tier C, corroborated at Tier A LRAT in #4 above).


### 7. Tier-A Trimmed-LRAT Exact Non-Monotone FC ($U_2$) Proofs (`r5_q3/` + `r5_audit/lrat_fc_r5/`) — **Tier A (ENDORSED after `#28` fixes!)**
Zero C++ in TCB! Re-audited after `#28` rejection of the unsound `PAIR_XY` `dx+dy+1=5` count and missing $G^* < G$ base-LB checks:
- **Audited Base-LB Closure (`r5_q3/base_lb/*.jsonl`):** All 4 pure-v4 FC certs pass **unmodified Round-4 `verify_cert_v4.py`** + exact graph-CNF isomorphism:
  - `c6_bare_fc_7.jsonl` (1 decl, `BASE_E2_COLLAPSE`, LB $\ge 8 \ge 7$, `77e75719de2d12d76770a84b4921e5c321af432994dae20f2287e8b9f3666590`)
  - `k4_bare_fc_8.jsonl` (1 decl, `BASE_E2_COLLAPSE`, LB $\ge 8$, `25940ab466fab8aaffe0d97f53a001c78dd939b932df5e76c018008c6f75720c`)
  - `k23_bare_fc_8.jsonl` (1 decl, `BASE_E2_COLLAPSE`, LB $\ge 8$, `249a2d86c3e968ae2ef1f4ff8ffa7fa19ff468f2befbd7e9e8208d8c4cb2208c`)
  - `f3_bare_fc_9.jsonl` (2 decls, `BASE_E2_COLLAPSE` + `PIN_1`, LB $\ge 9$, `f82a4caeab00f34763e7b5b9f50705ffab4c9a723600343ece08f0f64eedf12f`)
- **Hostile Planted-Circuit SAT Calibration (`r5_audit/audit_pkg34_check.py`):**
  - Exact UBs in canonical 4-op all-AND $U_2$ normal form: `C_6` G=8 (`19,155/19,155`), `K_{2,3}` G=9 (`22,923/22,923`), `F3_bare` G=10 (`54,369/54,369`) — 100% SAT.
  - **`100/100`** random irredundant 4v/5v FC $U_2$ circuits satisfy **100%** of `build_factored_fc_cnf` clauses (`0` false UNSATs!).
- **Independent Emission + Pure-Python `verify_lrat_fc_exact.py` (`r5_audit/audit_fc_lrat_r5.py`, exit code 0, `33` `.lrat` + `33` `.vecs` = `5,998,733,960` bytes, bundle SHA-256 `9362fdcdb0600d1337dd63161c550ea60ad00caddc8129e8bc9064100f8c3f18`, **`11,279,325` RUP steps**):**
  - **`C_6` bare:** `B_FC = 8 = B_mon` EXACT (`9/9` FC orbits UNSAT, `253,549` RUP steps)
  - **`K_{2,3}` bare:** **`B_FC = 9 = B_mon` EXACT** (`9/9` FC orbits UNSAT, `2,068,660` RUP steps) $\implies$ immediate Tier-A `PIN_1` corollary **`B_FC(Book B_3) >= 10`**!
  - **`F3_bare` ($2 \times 3$ ladder):** **`B_FC = 10 = B_mon` EXACT [CLOSED IN GENERAL FC $U_2$ AT TIER A!]** (`41/84` sound-v4-killed + **`15/15`** surviving FC orbits UNSAT incl. new `orb13 (3,4,1,1)` and `orb14 (3,5,0,1)`, **`8,957,116` RUP steps**)
- **Updated Script SHA-256s:** `LRAT_FC_EXACT_PROOF.md` (`3aceb0ea...`), `LRAT_MON_EXACT_PROOF.md` (`4bd5ef46...`), `emit_lrat_fc.cpp` (`8e2cfe67...`), `verify_lrat_fc_exact.py` (`58bc3774...`), `verify_lrat_mon_exact.py` (`9cdada80...`).

### 8. Sharp Bare-vs-`UB_match` Ratios for $\delta(G) \ge 2$ & 2-Connected Bare Graphs (`r5_q3/`) — **Tier A (concrete) + Tier B (infinite Theorems 1–4; ENDORSED)**
- **Hostile Analytical Audit (`r5_q3/BARE_DELTA2_RATIO_THEOREMS.md`, `13ae6e4a...`):**
  - Theorem 1 ($\delta=1$ corona $K_n \circ K_1 \implies \rho = 1/(n+1) \to 0$): **AIRTIGHT.**
  - Theorem 2 (Universal strict $> 1/2$ barrier for ALL simple $\delta \ge 2$ over $B_2$ — $K_3$ handled via non-RO $3/4 > 1/2$, $|V| \ge 4 \implies \nu \ge 2 \implies (|E|-1)/(2|E|-1-\nu) > 1/2$ — plus Universal Fanout-1 Bound $B_{B_2}(f_G) \ge 2|E| - 1 - |F_1(C)|$): **AIRTIGHT.**
  - Theorem 3 ($C_4$ is the UNIQUE connected simple $\delta \ge 2$ read-once bare graph, via Gurvich + edge-degree 2 forcing $|\mathcal{C}_A|, |\mathcal{C}_B| \le 2$ and $|\mathcal{C}_A||\mathcal{C}_B| = |V| \ge 3 \implies |V| = 4$): **AIRTIGHT.**
  - Theorem 4 (Sharp $\delta \ge 2$ landscape: $C_4 = 3/5$, disjoint $k \cdot C_4 \to 2/3$, connected `Two_C4_bridge` $= 11/13$, `C4_bridge_crown(m)` & `C4_bridge_star(m)` ($m \ge 2$) $\to 7/8$, `C4_bridge_K3` $\le 11/12$, plus correction that connected $C_4$-windmills $D_4^{(m)}$ do NOT reach $2/3$): **AIRTIGHT.**
- **Independent Verification (`r5_q3/verify_bare_delta2_theorems.py`, `6f109b9d...`, exit code 0):** Exhaustive enumeration & edge-essentiality check of ALL **76/76** connected simple $\delta \ge 2$ graphs on $|V| \le 6$ (unique RO = $C_4$), plus exact $2^{|E|}$ truth-table verification of `K_3 o K_1`, `K_4 o K_1`, `C_4`, `2*C_4`, `Two_C4_bridge`, `C4_bridge_K3`, `C4_bridge_star(2)`, and `C4_bridge_crown(2)`.


---

## Master Verification Suite & Archived Logs (`r5_audit/`)
- **`r5_audit/verify_round5_all.sh`** (`a3c6ca5cab5de107007cb46b9b28bdefdb230ba5dd527c905f79b259981f08b1`): single-command 7-stage zero-dependency master suite (`--skip-lrat` ~2.5 min non-multi-GB suite, `--with-lrat` full replay if LRAT dirs present, `--regen-lrat` full from-scratch C++ emission + pure-Python replay).
- **Verified Exit-Code-0 Logs:**
  - `r5_audit/round5_verify_fast.log` (`48c94ef42f0f87387c7181e81e0c7009003b72088e179686b36d446c56e6013f`): full 7/7 stage `verify_round5_all.sh --skip-lrat` pass (all 4 `base_lb` v4 checks + MON/FC planted SAT calibrations + U2/MON infinite ladder + 485k falsifiers + 7 pure-v4 `F_7=44` certs + `MON_OR_UNIT_PIVOT` cubic $n \le 8$ & `Two_C4_bridge` + 76/76 $\delta \ge 2$ bare ratio checks + 9/9 `verify_families_r5.py` LCF kernel stages).
  - `r5_audit/round5_verify_lrat_mon.log` (`879d510960fe34378ac71306f444a582052fce838497195c41d49fd59a6b1ac4`): updated `verify_lrat_mon_exact.py` (with `check_base_lb()`) on all 38 MON `.lrat` proofs (`4,548,159` RUP steps, 3.39 GB, bundle `e270b6f5...`).
  - `r5_audit/round5_verify_lrat_fc.log` (`6aef337b0c1fe4e354eaf911b993ae19891b78bcff6ae4a9bcad26520dc19472`): full `audit_fc_lrat_r5.py` + updated `verify_lrat_fc_exact.py` (with sound `PAIR_XY(dx+dy)`, `15/15` `F3_bare` orbits, and `check_base_lb()`) on all 33 FC `.lrat` + `.vecs` proofs (`11,279,325` RUP steps, 6.00 GB, bundle `9362fdcd...`).
- **Tarball Packaging Note:** Exclude the two reproducible multi-GB LRAT scratch caches (`r5_audit/lrat_mon_r5/` [3.39 GB], `r5_audit/lrat_fc_r5/` [6.00 GB]) and compiled C++ binaries (`r5_audit/_*`, `r5_audit/*_bin`) when bundling a lean archive — `verify_round5_all.sh --skip-lrat` passes exit 0 in ~2.5 min on the compact bundle, and `--regen-lrat` regenerates and verifies all 71 LRAT proofs from scratch.
