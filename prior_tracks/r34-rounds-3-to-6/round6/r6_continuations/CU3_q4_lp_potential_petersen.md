# CU3: 4-Regular `COVER(Q_4)` ($C(S_4) \ge 51$), LP-Automated Potential-Function Discovery, & Petersen MON

---

## 1. Header & Traceability Table

- **Continuation Unit:** `CU3` (`CU3_q4_lp_potential_petersen.md`)
- **Theme:** Breaking the 4-Regular / Girth-5 Local Gate-Elimination Ceiling via 4-Clause Pivot Rules and LP-Automated Potential Discovery
- **Target Epistemic Tier Upgrade:**
  - `COVER(Q_4)` monotone: **Tier D (`49`, open vs `50`) $\to$ Tier A (`B_mon >= 50`)** via standalone pure-Python `verify_cert_v6.py` JSONL certificate (and paired FC Track B `B_FC >= 49` $\to$ **Tier A $C(S_4) \ge 51$** via Kupitz's 1-NOT isolation lemma $C(S_4) \ge \min(B_{\mathrm{mon}} + 1, B_{\mathrm{FC}} + 2)$).
  - `Petersen` bare monotone: **Tier D (`23` vs `24`) $\to$ Tier A (`B_mon = 24` exact)** (or honest **Tier A/C refutation** if `f00z1` admits a 16-gate monotone circuit).
  - LP-automated potential engine: **Tier C discovery tool $\to$ Tier A sound atomic rules** (every synthesized inequality formally proved and hostile-falsified on $\ge 50{,}000$ circuits before entering `verify_cert_v6.py`).

### Post-Mortem Traceability Matrix

| Post-Mortem Item ID | Parent ID | Exact Round-5 Gap / Action Covered | Role Inside CU3 |
|---|---|---|---|
| `[2.1]` | `2.1` | `COVER(Q_4) >= 50` / $C(S_4) \ge 51$ stalled at `B_mon >= 49` ($50 \le C(S_4) \le 56$); both blocking `e11` targets retain size-4 clauses and exhaust `CertEmitterV5`'s 3M-node budget | Primary benchmark target (Phase 2 & Phase 4) |
| `[2.6-petersen]` | `2.6` | Petersen graph MON stalled at `23` vs `24` ($\mathrm{UB}_{\mathrm{match}} = 24$, $\nu = 5$), 1 gate shy on tight 12-var cofactor `f00z1` (`UB_match = 17`, proved `16`) | Fast 12-variable canary testbed for v6 rules & LP potentials (Phase 1 & Phase 3) |
| `[4.2]` | `4.2` | Generalizing `MON_OR_UNIT_PIVOT` from 3-clauses (`{x,y,z}`, `{z,u,v}`) to 4-clauses (`{x,y,z_1,z_2}`) for 4-regular graphs like `Q_4` | Analytical core rule `MON_OR_2CLAUSE_PIVOT` (Phase 2) |
| `[5.3-q4]` | `5.3` | Prioritizing high-value open benchmarks (`COVER(Q_4)` / $C(S_4)$) over finite ladder grinding (`F_8`) | Strategic scope prioritization + dual MON+FC $C(S_4) \ge 51$ plan (Phase 4) |
| `[6.3]` | `6.3` | LP-automated potential-function discovery over local gate neighborhoods (à la Find–Golovnev–Hirsch–Kulikov) instead of ad-hoc hand-crafted branching rules | Systematic rule-discovery engine feeding `verify_cert_v6.py` (Phase 3) |

### Why These Items Form ONE Cohesive Continuation Unit
All five items hit the **exact same algorithmic ceiling**: standard 1-gate/2-gate cofactor elimination (`v4`) plus 3-clause `MON_OR_UNIT_PIVOT` (`v5`) runs out of local elimination slack whenever (a) clauses have size $\ge 4$ (`Q_4` and both blocking `e11` orbits), or (b) girth-5 tight sub-cofactors leave zero slack against $\mathrm{UB}_{\mathrm{match}}$ (`Petersen` `f00z1` at `16` vs `17`). Rather than inventing fragile one-off rules blindly, CU3 couples:
1. Immediate fast canary calibration on `Petersen` `f00z1` (12 variables, $2^{12} = 4{,}096$ truth-table rows),
2. Direct analytical 4-clause generalization of `MON_OR_UNIT_PIVOT` (`MON_OR_2CLAUSE_PIVOT`) aimed at `Q_4`'s blocking `e11` orbits, and
3. Systematic LP-automated potential-function discovery over bounded local gate neighborhoods to discover the next wave of sound monotone and FC branching inequalities for both `Q_4` ($C(S_4) \ge 51$) and `Petersen`.

---

## 2. Verified Ground-Truth Baseline

### 2.1 On-Disk Files & Verified SHA-256 Manifest

Every path and 64-hex SHA-256 below was verified directly on disk against the Round-5 workspace:

| Ground-Truth Artifact (Absolute Path) | Verified SHA-256 | Role in CU3 |
|---|---|---|
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/r34_round5_infinite_ladder_summit.md` | `f97b6e5c7f10010908fe569dce4e7f4399982da28f16fd0cfd748a74f59d7513` | Master Round-5 report & Tier-D barrier log |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_ledger.md` | `eabd493c99a5bf9d76c2c5d2f1a8856aec5eac053e9acfa2c4c2eeec0d48d227` | Independent audit standards & hostile falsification protocol |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/MON_OR_UNIT_PIVOT_PROOF.md` | `59819aefaf04f1100db503828a9ff98884850343870a82535b56741e0f368c56` | Exact 4-step proof template to generalize to 4-clauses |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_cert_v5_mon_pivot.py` | `bc1684d091be818fe1d3e376b91be7bfd9a6873a42a78852d153da385b757dd7` | Current v5 zero-dependency Python 3 verifier (`v6` extends this) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_q3_cubic_certs.cpp` | `b1e54858a3cbd09e3ff82cdf1bed3a75b6dbdb1beac39294429559d64c31b8d9` | `CertEmitterV5` reference implementation (`MON_OR_UNIT_PIVOT` lines 441–491) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/falsify_mon_or_pivot.cpp` | `1cd44343741b493e9eece67a4e200a5e731dc71627fbd6caba9c2f64045e56f2` | Author hostile falsifier harness (structured + random + SA) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/hostile_falsify_mon_pivot.cpp` | `336d0f2947d8a0bbe22c252bec4ff9ac15c3831eb079cd6c94ce3f4848520901` | Independent `@auditor` hostile falsifier (322k evals, 0 violations) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/hostile_audit_tools.py` | `19816756cb8448eae5aae917a1fe44d1a83009d3a3f220933f371da84aefc001` | Independent Edmonds Blossom `max_matching_blossom` & graph-CNF iso checker |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/gen_s4_50_e2.cpp` | `5a53bd07aa4106e7ee9ead6a00d75cebfa54d9012a80f9b04d3db494542930d0` | `Aut(Q_4)` (order 384) orbit hierarchy & `C(S_4) >= 50` certificate emitter |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/cert_s4_fc48.jsonl` | `2266b28080bed8977ea0384944c2c0cf20af31b6050ddc67f33a8effba958260` | Proved Tier-A certificate: $B_{\mathrm{FC}}(\mathrm{COVER}(Q_4)) \ge 48$ |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/cert_s4_mon49.jsonl` | `d72d450bf840e6420589a960ad836d4cc5e6ce6d1d7fd591a70d766cb4b6367d` | Proved Tier-A certificate: $B_{\mathrm{mon}}(\mathrm{COVER}(Q_4)) \ge 49$ |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/check_mon_q4_50.cpp` | `bba8e43173fd08c12edc27f357d7757cec1fc6ff6abe71a51434913a1b6df1ad` | Exact `Q_4` MON `>= 50` orbit feasibility analyzer (`e11` table `[40,39,39,40,40,40]`) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/test_q4_mon50_cascade.cpp` | `8e513e7dad408bfdec3f4555a7d9e8ffe493233209d22d87e993e99e211695f5` | Exact blocking `e11` targets: `e11[1] = (0-1, 2-3)` and `e11[2] = (0-1, 2-6)` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/diag_s4_51.cpp` | `5b70aa32b22ab16b4c3ebd79451811f883c0a23d7b5c9a9b3e7b81dd979b1a82` | Depth-4 `Q_4` orbit diagnostics (`140` `D4(ones=0)`, `24` `e000`, `6` `e11`) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/test_2r_weapons.cpp` | `c3b2ecfebbe1791a1bb85e34f827f2c4cb277a5c0c2ae2ffc47fd04836f164bc` | Benchmark harness including `Petersen_bare` (target `24`, proved `23`) |

### 2.2 Already-Proved State vs Exact Technical Bottlenecks

1. **`COVER(Q_4)` & Kupitz's $C(S_4)$ (`n = 16` vertices, `m = 32` edges, 4-regular, $\nu(Q_4) = 8$, $\mathrm{UB}_{\mathrm{match}} = 55$, $|\mathrm{Aut}(Q_4)| = 384$):**
   - **Proved (`gen_s4_50_e2.cpp`):**
     - `24` `Q4_e000` orbits $\ge 41$, `54` `Q4_e001` orbits $\ge 40$, `6` `Q4_e01` orbits $\ge 42$, `1` `Q4_e1` orbit $\ge 44$ $\implies$ `6` `Q4_e00` orbits $\ge 44$ $\implies$ `Q4_e0` $\ge 46$ $\implies$ **$B_{\mathrm{FC}}(\mathrm{COVER}(Q_4)) \ge 48$** and **$B_{\mathrm{mon}}(\mathrm{COVER}(Q_4)) \ge 49$** $\implies$ $50 \le C(S_4) \le 56$.
     - Importantly, Kupitz's 1-NOT isolation lemma (`gen_s4_50_e2.cpp` line 9) states:
       $$C(S_4) \;\ge\; \min\bigl(B_{\mathrm{mon}}(\mathrm{COVER}(Q_4)) + 1,\;\; B_{\mathrm{FC}}(\mathrm{COVER}(Q_4)) + 2\bigr).$$
       Therefore, proving **$B_{\mathrm{mon}}(\mathrm{COVER}(Q_4)) \ge 50$** is a standalone 4-regular monotone breakthrough, AND lifting **$C(S_4)$ from `50` to `51`** additionally requires **$B_{\mathrm{FC}}(\mathrm{COVER}(Q_4)) \ge 49$** (lifting `Q4_e00` from `44` to `45` and `Q4_e1` from `44` to `45`, as noted in `test_q4_mon50_cascade.cpp` lines 6–8).
   - **Exact Monotone Bottleneck (`check_mon_q4_50.cpp` & `test_q4_mon50_cascade.cpp`):**
     - Among the 6 `Aut(Q_4)` orbits of `Q4|_{e_a=1, e_b=1}`, 4 orbits already reach `MON >= 40`, while **exactly 2 orbits stall at `39` (need `40`)**:
       - **`e11[1] = (0-1, 2-3)`** (parallel edges on a shared 4-cycle): `|V_rem| = 12`, `|E_int| = 20`, `|E_ext| = 8`, `ess_vars = 28`, `sum_d = 48`, $\nu = 6$, $\mathrm{UB}_{\mathrm{match}} = 41$. After `reduce_all`: `saved = 0`, `ess_vars = 28`, `nclauses = 12`, **clause-size histogram `{4: 12}`** (ZERO 3-clauses!).
       - **`e11[2] = (0-1, 2-6)`** (vertex-disjoint edges at Hamming distance 1): `|V_rem| = 12`, `|E_int| = 19`, `|E_ext| = 10`, `ess_vars = 29`, `sum_d = 48`, $\nu = 6$, $\mathrm{UB}_{\mathrm{match}} = 41$. After `reduce_all`: `saved = 2` (two `REDUCE_DUP` pairs on common neighbors `3` and `4`), `ess_vars = 27`, `nclauses = 12`, **clause-size histogram `{3: 2, 4: 10}`**, where the two 3-clauses sit on vertices `3` and `4` (Hamming distance 3, sharing **zero** variables!).
     - Consequently, `MON_OR_UNIT_PIVOT` (which requires two 3-clauses `{x, y, z}` and `{z, u, v}` sharing $z$) has **ZERO top-level applicability** on either blocking target! In Round 5, `CertEmitterV5` exhausted its 3M-node budget without closing either target.
     - Note also from `check_mon_q4_50.cpp`: lifting `e11[1]` and `e11[2]` to `40` immediately lifts `MON Q4_e1` from `44` to `45` (via `MON_DICHOT_5` using `e01 >= 42` and `e001 >= 40`). At the root of `Q_4`, `B_mon(Q_4) >= 50` then requires `Q4_e0 >= 47` and `Q4_e00 >= 45` (or a root `MON_OR_2CLAUSE_PIVOT` rule directly on `Q_4`'s 4-clauses so `Q4_e0 >= 47` and `Q4_e1 >= 45` suffice!).

2. **`Petersen` Bare Monotone (`n = 10` vertices, `m = 15` edges, 3-regular, girth 5, $\nu = 5$, $\mathrm{UB}_{\mathrm{match}} = 24$):**
   - **Proved:** `B_mon(Petersen) >= 23` (`test_2r_weapons.cpp` & v5 `MON_OR_UNIT_PIVOT`).
   - **Exact Bottleneck:** On any adjacent pair of edges $x = (0,1)$, $y = (0,4)$ sharing vertex $0$ with third edge $z = (0,5)$, `MON_OR_UNIT_PIVOT` at target `T = 24` requires `B_mon(f00z1) >= T - 7 = 17`. Inspecting `f00z1 = Petersen|_{x=0, y=0, z=1}` directly via `hostile_audit_tools.py`:
     - `|V_rem| = 8` (`{1,2,3,4,6,7,8,9}`), `|E_int| = 10`, `|E_ext| = 2` (from deleted vertex `5` into `7, 8`), `ess_vars = 12`, `clause_sizes = {2: 2, 3: 6}`, `sum_d = 22`, $\nu = 4$, **$\mathrm{UB}_{\mathrm{match}}(\text{f00z1}) = 22 - 1 - 4 = 17$**!
     - Thus `f00z1` requires a **zero-slack tight bound (`17 = UB_match`)**, whereas `CertEmitterV5` stalls at `16` (1 gate shy).

---

## 3. Concrete Architecture & Technical Plan

All new Round-6 working files should live in a dedicated sibling scratch directory (e.g. `r6_q4_lp/` inside the Round-5 scratch root — never inside the `moustales` repo).

### Phase 1: Petersen `f00z1` Fast Calibration & Tightness Check (1–2 hours, 12-variable canary)
Before attempting to prove `B_mon(f00z1) >= 17`:
1. **Truth-table SA / Exact MON SAT Calibration on `f00z1` (`12` vars, `4,096` rows):**
   - Run a 32-thread simulated-annealing search (reusing `diag_q3.cpp`'s 64-word bit-parallel engine) for a **16-gate** monotone circuit on `f00z1`.
   - Also inspect `f00z1`'s exact failing `FIRST_GATE` cases at target `17` in `CertEmitterV5` (log every `(x, y)` pair and its cofactor LBs vs `UB_match`).
   - **Decision fork:**
     - If a 16-gate monotone circuit for `f00z1` IS found (verified on all `4,096/4,096` rows), then `B_mon(f00z1) = 16 < 17` is a **ground-truth counterexample** to closing Petersen `24` via `MON_OR_UNIT_PIVOT` alone — we immediately pivot Petersen to a deeper `d = 8` / LP-potential rule or check whether Petersen itself admits a `23`-gate monotone circuit!
     - If NO 16-gate circuit is found, inspect the surviving `FIRST_GATE` cases of `f00z1` at `17` to extract the exact missing local configuration (which will directly seed Phase 3's LP neighborhood library).

### Phase 2: Analytical 4-Clause Generalization of `MON_OR_UNIT_PIVOT` (`MON_OR_2CLAUSE_PIVOT`)
Design and prove the 4-regular monotone successor to `MON_OR_UNIT_PIVOT_PROOF.md`:

- **Target Configuration:** Let $f$ be a normalized positive monotone CNF with target $T$, and consider a bottom monotone OR gate $g = x \lor y$ (`a = b = 1`) where $x, y$ lie in a **4-clause** $\{x, y, z_1, z_2\} \in \mathcal{C}(f)$ (as in `Q_4`, `e11[1]`, and `e11[2]`).
- **Why Steps 1–2 of `MON_OR_UNIT_PIVOT_PROOF.md` Transfer Verbatim:**
  - Under the exact same bounds $|D(x=0)|, |D(y=0)| \le 2$, $|D(x=1)|, |D(y=1)| \le 4$, $|D(x=0,y=0)|, |D(x=1,y=0)|, |D(x=0,y=1)| \le 5$, Steps 1–2 of `MON_OR_UNIT_PIVOT_PROOF.md` depend **only** on $x, y$ (never on clause size 3!) and force the **exact same 5-gate local structure**:
    $$S_5 = \{g = x \lor y,\;\; h_0 = x \lor W_0,\;\; h_1 = y \lor W_1,\;\; c_1 = g \land Z,\;\; q = c_1 \lor Y\},$$
    with $\mathrm{fo}(x) = 2$, $\mathrm{fo}(y) = 2$, $\mathrm{fo}(g) = 1$ into AND $c_1$, $\mathrm{fo}(c_1) = 1$ into OR $q$, and $h_0, h_1 \not\to c_1, q$.
- **New Step 3 (2-Clause Reduction under $(x=0, y=0)$):**
  - Under $(x=0, y=0)$, all 5 gates in $S_5$ delete, yielding reduced circuit $C' = C \setminus S_5$ (`|C'| <= T - 6`) computing $f' = f|_{x=0,y=0}$, which now has a **2-clause $\{z_1, z_2\} \in \mathcal{C}(f')$** (instead of a unit clause $\{z\}$).
  - Thus $f'|_{z_1=0}$ has **unit clause $\{z_2\}$** and $f'|_{z_2=0}$ has **unit clause $\{z_1\}$**:
    $$f'|_{z_1=0} = z_2 \land f|_{x=0,y=0,z_1=0,z_2=1}, \qquad f'|_{z_2=0} = z_1 \land f|_{x=0,y=0,z_2=0,z_1=1}.$$
  - Require monotone cofactor bounds $B_{\mathrm{mon}}(f|_{x=0,y=0,z_1=0,z_2=1}) \ge T - 8$ (or $T - 9$) and symmetrically for $(z_2=0, z_1=1)$, plus $B_{\mathrm{mon}}(f|_{x=0,y=0,z_1=1,z_2=1}) \ge T - 8$.
  - **Key Structural Dichotomy in $C'$:** Either:
    1. **$z_1 \lor z_2$ exists as a bottom OR gate in $C'$** (which then acts as a single super-variable $z^* = z_1 \lor z_2$ with unit clause $\{z^*\}$ in $f'$, triggering a direct Step 3–4 pivot onto a neighbor 4-clause $\{z_1, u_1, u_2, u_3\}$ or 3-clause $\{z_1, u, v\}$!), OR
    2. **No gate combines $(z_1, z_2)$ directly in $C'$:** then setting $z_1 = 0$ in $C'$ deletes $\ge 1$ gate and exposes unit clause $\{z_2\}$; setting $z_2 = 1$ next forces $\mathrm{fo}_{C'|_{z_1=0}}(z_2) = 1$ into an AND gate — pinning either $\mathrm{fo}_{C'}(z_1) = 1$ or $\mathrm{fo}_{C'}(z_2) = 1$ into $q$ (or into an AND gate $a_2 \to q$) and triggering the exact Step 4 semantic pinning $Z|_{N(z_i)=0} \equiv 0$!
  - **CRITICAL CHECK:** Because $Q_4$ has 4-clauses $\{z_1, u_1, u_2, u_3\}$, setting $u_1 = u_2 = u_3 = 0$ kills 3 variables at once (requiring $B_{\mathrm{mon}}(f|_{u_1=u_2=u_3=0}) \ge T - k$ for the exact deleted-gate count $k$ proved by the minimal-ancestor analysis of $Z$ under $(u_1=u_2=u_3=0)$!). On `e11[2]`, check FIRST whether a **hybrid 4-clause + 3-clause** variant (`{x,y,z_1,z_2}` + `{z_1,u,v}` or `{x,y,z}` + `{z,u_1,u_2,u_3}`) already gives enough leverage with only 2-variable `u=v=0` pinning!
- **Drafting & Auditing:** Write a complete step-by-step analytical proof document (`MON_OR_2CLAUSE_PIVOT_PROOF.md`) matching the rigor of `MON_OR_UNIT_PIVOT_PROOF.md` before writing a single line of emitter code.

### Phase 3: LP-Automated Potential-Function Discovery Engine (Item `[6.3]`)
Implement a zero-external-bloat (or `scipy.optimize.linprog` / pure-Python simplex + exact rational `fractions.Fraction` post-verification!) LP potential synthesizer inspired by Find–Golovnev–Hirsch–Kulikov (FOCS 2016) and Kulikov–Mikhailin–Mokhov–Podolskii:

1. **Exact Local Neighborhood State Abstraction:**
   - Represent any normalized monotone CNF $f$ (or small local subgraph around a candidate bottom gate $g = (x, a, y, b)$) by a **structural measure vector** $\mathbf{m}(f) \in \mathbb{Z}_{\ge 0}^K$:
     - $n_{\mathrm{ess}}(f)$: number of essential variables,
     - $c_2(f), c_3(f), c_4(f)$: counts of clauses of exact size 2, 3, 4 (after `reduce_all`),
     - $d_1(f)$: count of degree-1 (external/protected) variables,
     - $\text{non-RO}(f) \in \{0, 1\}$, and `e2_collapse(f) \in {0, 1}`,
     - `f1_count(f)`: count of forced fanout-1 variables (where one cofactor is within 2 of current bound).
   - Define linear potential $\mu(f) = \sum_{j=1}^K w_j m_j(f)$ with non-negative weights $\mathbf{w} \ge 0$ (normalized so $w_{\mathrm{ess}} = 1$ or $\max w_j = 1$).
2. **Exhaustive Local Gate-Topology Case Enumeration (Depth 2–3 Neighborhoods):**
   - For a minimal gate $g = x \star y$ in an irredundant circuit $C$ (both MON and FC $U_2$ modes), exhaustively enumerate all non-isomorphic local DAG topologies within distance $r = 2$ (and $r = 3$ for fanout-1 chains) of $\{x, y, g\}$:
     - Gate types of $g, h_0, h_1, \mathrm{out}(g), \mathrm{out}(c_1)$,
     - Fanout buckets ($\mathrm{fo} = 1$, $\mathrm{fo} = 2$, $\mathrm{fo} \ge 3$),
     - Allowed edge patterns (pruning cycles, duplicates, and $U_2$/MON absorptions).
   - For each surviving local topology $\tau$ and each admissible restriction $\rho \in \{x=0, x=1, y=0, y=1, (0,0), (1,0), (0,1), (1,1), \text{pivot-3-var}\}$, compute the **exact guaranteed deleted-gate lower bound** $\Delta G(\tau, \rho) \in \mathbb{Z}_{\ge 1}$ and the **structural feature drop** $\Delta \mathbf{m}(\tau, \rho)$ on target benchmarks (`Q_4` `e11[1]`, `e11[2]`, `Q_4`, `Petersen` `f00z1`).
3. **LP Formulation (Finding Optimal Branching Potentials & New Atomic Rules):**
   - **Mode A (Amortized Potential LP):** Maximize $\alpha$ subject to: for every local topology $\tau$, there exists a restriction $\rho$ (or branching tuple $\{\rho_1, \dots, \rho_s\}$) such that
     $$\Delta G(\tau, \rho) \;\ge\; \alpha \cdot \bigl(\mathbf{w} \cdot \Delta \mathbf{m}(\tau, \rho)\bigr),$$
     plus base calibration $\mu(f) \le B(f)$ on all read-once and base-case CNFs.
   - **Mode B (Dual Bottleneck Rule Discovery — Highest Immediate Yield for R34!):** Fix a concrete stalled target CNF $f^*$ (`Petersen f00z1` at `17`, `Q_4 e11[1]` at `40`, `Q_4 e11[2]` at `40`) and its known proved lower bounds on all 1-, 2-, and 3-variable cofactors. For a failing bottom gate $(x, a, y, b)$, solve an **exact feasibility / hitting-set LP/ILP** over all enumerated local topologies $\tau$ of size $\le 7$ gates:
     - Eliminate every topology $\tau$ already killed by existing cofactor bounds $|D(\tau, \rho)| + \mathrm{LB}(f^*|_{\rho}) \ge T$.
     - Inspect the **exact small residual set** of unkilled topologies $\mathcal{T}_{\mathrm{surv}}$!
     - Any universal invariant blocking $\mathcal{T}_{\mathrm{surv}}$ (e.g., a forced semantic implication on an ancestor wire $Z$ or a forced cycle/fanout contradiction) is **directly exposed** as a candidate atomic rule for `verify_cert_v6.py`!
4. **Exact Rational Certificate of LP Solution:** Any discovered potential weight vector $\mathbf{w}$ is rounded to small exact rationals (`fractions.Fraction`) and checked by a zero-dependency pure-Python verifier — no floating-point trust in the TCB.

### Phase 4: Dual-Track `COVER(Q_4)` Attack (`B_mon >= 50` AND `B_FC >= 49` $\implies C(S_4) \ge 51$)
1. **Track A (Monotone `B_mon(COVER(Q_4)) >= 50`):**
   - Integrate audited Phase 2 (`MON_OR_2CLAUSE_PIVOT`) and Phase 3 (LP-discovered) atomic rules into `CertEmitterV6` and `verify_cert_v6.py`.
   - First close both blocking `e11` targets: `e11[1] = (0-1, 2-3) >= 40` and `e11[2] = (0-1, 2-6) >= 40` (note: both have $\mathrm{UB}_{\mathrm{match}} = 41$, so `40` still has `+1` slack!).
   - Run the `check_mon_q4_50.cpp` orbit rollup to verify `MON Q4_e1 >= 45`.
   - Next test whether `MON_OR_2CLAUSE_PIVOT` + v6 rules lift `Q4_e00` (`6` orbits, `44 -> 45`) and `Q4_e0` (`46 -> 47`), or close `COVER(Q_4)` directly at target `50` using `Aut(Q_4)` symmetry (`384` automorphisms, reusing `gen_s4_50_e2.cpp`'s orbit DAG merger!).
2. **Track B (Free-Complement `B_FC(COVER(Q_4)) >= 49` for $C(S_4) \ge 51$):**
   - Recall from `gen_s4_50_e2.cpp` that `B_FC(Q_4) >= 48` comes from `Q4_e0 >= 46` and `Q4_e1 >= 44`.
   - Lifting `B_FC(Q_4)` to `49` requires lifting `Q4_e0 >= 47` (`6` `Q4_e00` orbits `44 -> 45` + `6` `Q4_e01` orbits `42 -> 43`) AND `Q4_e1 >= 45` (or closing the FC `(1,1)` cases at the root via CU5's FC `(1,1)` rule!).
   - Combine Phase 3's FC-mode LP neighborhood rules with CU5's FC `(1,1)` output-mask/polarity rule (`U2_OR_DICHOT_5`) to test `Q4_e00 >= 45` and `Q4_e1 >= 45` in FC mode.
3. **Standalone Tier-A Packaging:**
   - Emit standalone JSONL certificates (`cover_q4_mon_50.jsonl`, `cover_q4_fc_49.jsonl`, `petersen_mon_24.jsonl`) verified from scratch by `verify_cert_v6.py` + exact graph-to-CNF isomorphism + Edmonds Blossom `UB_match` check.

---

## 4. Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions

### Mandatory Falsification Gates (Hard Zero-Bypass Policy)
1. **Gate 1 — Pre-Proof SA Refutation Check on `Petersen f00z1`:**
   - Before adding ANY rule to prove `Petersen f00z1 >= 17`, run $\ge 5 \times 10^7$ bit-parallel SA evaluations searching for a 16-gate monotone circuit on `f00z1` (and 23-gate circuit on `Petersen`). Any hit verified on all $2^{12}$ / $2^{15}$ rows immediately settles the true complexity and halts lower-bound attempts above it.
2. **Gate 2 — Mandatory $\ge 50{,}000$-Circuit Hostile Falsification (Matching Round-5 `@auditor` Standard):**
   - **NO new atomic rule** (`MON_OR_2CLAUSE_PIVOT`, LP-discovered local rules, or FC extensions) may enter `verify_cert_v6.py` until:
     1. A line-by-line analytical proof document exists, AND
     2. An independent C++20/Python hostile falsifier (modeled on `r5_audit/hostile_falsify_mon_pivot.cpp`) tests **$\ge 100{,}000$** irredundant random + structured + SA hill-climbing circuits specifically targeting the tightest boundary of every single hypothesis branch, achieving **non-vacuous tight hits ($\ge 500$ irredundant syntactic hits and $\ge 50$ boundary hits)** and **EXACTLY `0` violations**!
3. **Gate 3 — Zero Regression on Existing Verified Certificates:**
   - `verify_cert_v6.py` MUST strictly extend `verify_cert_v5_mon_pivot.py` with zero weakened preconditions, and MUST still pass all 8 Round-5 v5 certificates in `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/certs_q3_r5/` plus negative tamper tests (mutating each new rule's precondition one by one and asserting `ValueError` rejection).
4. **Gate 4 — Exact Rational / Zero-C++-TCB Verification:**
   - Any LP-discovered potential rule must be checked using exact integer or `fractions.Fraction` arithmetic in pure Python 3 stdlib; C++ emitters and LP solvers remain strictly outside the TCB.

### Anti-Goodhart Checks
- **Never conflate `B_mon(COVER(Q_4)) >= 50` with `$C(S_4) \ge 51$`:** Always report both $B_{\mathrm{mon}}(\mathrm{COVER}(Q_4))$ and $B_{\mathrm{FC}}(\mathrm{COVER}(Q_4))$ explicitly, and only claim $C(S_4) \ge 51$ if **both** $B_{\mathrm{mon}} \ge 50$ AND $B_{\mathrm{FC}} \ge 49$ hold!
- **Never trust a vacuously passing falsifier:** Every falsifier run MUST print `(tested, irredundant, syntactic_hits, tight_boundary_hits, violations)` and abort with non-zero exit if `tight_boundary_hits == 0`.
- **No heuristic pruning in `CertEmitterV6`:** Only emit rules whose verifier-side preconditions are 100% sound and audited.

### Stop Conditions & Honest Negative-Result Criteria
- **Success Exit A (Full Victory):** Pure-Python `verify_cert_v6.py` (with hostile-falsified rules, 0 violations) verifies `petersen_mon_24.jsonl` AND `cover_q4_mon_50.jsonl` (and `cover_q4_fc_49.jsonl` $\implies C(S_4) \ge 51$) with exit code `0`.
- **Success Exit B (Partial Victory):** `petersen_mon_24.jsonl` (or exact `f00z1 = 16` refutation) + `e11[1], e11[2] >= 40` + `B_mon(COVER(Q_4)) >= 50` verified at Tier A, while `B_FC(COVER(Q_4)) >= 49` is cleanly isolated to its exact surviving FC orbits.
- **Honest Negative Result (Still Valuable, Tier B/C):** If the Phase 3 Mode-B LP/ILP topology enumerator proves that **every** distance-$r \le 3$ local gate-elimination rule leaves a nonempty residual set of valid irredundant topologies $\mathcal{T}_{\mathrm{surv}}$ on `e11[1]` (at `40`) or `Petersen f00z1` (at `17`), publish those explicit surviving circuit-neighborhood counterexamples (proving a **formal local-rule barrier** at radius $r \le 3$!) and stop rather than burning compute on deeper unstructured search.
- **Compute Budget Cap:** Cap individual C++ emission runs at `10 min` / `5M` nodes per orbit; if an orbit hits the cap, immediately run Mode-B residual-topology diagnostics instead of raising the node limit.

---

## 5. Self-Contained Copy-Pasteable Continuation Prompt

```text
You are continuing the R34 Boolean Circuit Lower-Bounds project on Continuation Unit CU3:
4-Regular COVER(Q_4) (B_mon >= 50 & C(S_4) >= 51), LP-Automated Potential-Function Discovery,
and Petersen MON (23 vs 24).

WORKSPACE RULES:
- Create all new files in a new scratch subdirectory `r6_q4_lp/` inside:
  /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/
- NEVER touch /home/bcdennis/Projects/moustales.
- All final verification scripts must be zero-dependency pure Python 3 stdlib (zero C++ in TCB).

GROUND-TRUTH BASELINE TO INSPECT FIRST (all verified on disk):
1. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/MON_OR_UNIT_PIVOT_PROOF.md
   (3-clause monotone pivot rule that proved COVER(Q_3) = 19 & 8/8 cubic n<=8).
2. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_cert_v5_mon_pivot.py
   and emit_q3_cubic_certs.cpp (current v5 verifier and emitter).
3. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/hostile_falsify_mon_pivot.cpp
   (mandatory hostile falsification standard: >= 100k structured+random+SA circuits, non-vacuous tight hits, 0 violations).
4. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/test_q4_mon50_cascade.cpp,
   check_mon_q4_50.cpp, and gen_s4_50_e2.cpp:
   - Currently proved: B_FC(COVER(Q_4)) >= 48, B_mon(COVER(Q_4)) >= 49 => C(S_4) >= min(49+1, 48+2) = 50.
   - To lift B_mon(COVER(Q_4)) to 50, the two blocking e11 orbits are:
       e11[1] = (0-1, 2-3): after reduce_all -> 28 vars, 12 clauses ALL size 4 ({4: 12}), UB_match = 41, proved 39, need 40.
       e11[2] = (0-1, 2-6): after reduce_all -> 27 vars, 12 clauses ({3: 2, 4: 10}, 3-clauses non-adjacent), UB_match = 41, proved 39, need 40.
   - To lift C(S_4) to 51, you need BOTH B_mon(COVER(Q_4)) >= 50 AND B_FC(COVER(Q_4)) >= 49!
   - On Petersen bare (10v, 15e, nu=5, UB_match=24), MON_OR_UNIT_PIVOT reaches 23 and stalls 1 gate shy on
     the 12-var cofactor f00z1 (|V_rem|=8, 12 ess vars, clause sizes {2: 2, 3: 6}, UB_match = 17, proved 16).

EXECUTE IN ORDER:
Phase 1 (Fast Canary — Petersen f00z1):
- Run bit-parallel SA (>= 5e7 evals) on Petersen f00z1 (12 vars) searching for a 16-gate monotone circuit (and 23-gate for Petersen) so we don't chase an impossible bound.
- Log the exact failing FIRST_GATE cases of f00z1 at target 17 in CertEmitterV5.

Phase 2 (4-Clause Pivot Rule `MON_OR_2CLAUSE_PIVOT`):
- Extend Steps 1–2 of MON_OR_UNIT_PIVOT_PROOF.md (which hold unchanged for any 4-clause {x, y, z_1, z_2}) with a 2-clause Step 3–4 analysis on f|_{x=0,y=0} (having 2-clause {z_1, z_2}) and hybrid 4-clause/3-clause neighbors.
- Write a complete analytical proof `MON_OR_2CLAUSE_PIVOT_PROOF.md`.
- Build an independent hostile falsifier testing >= 100,000 irredundant random + structured + SA circuits; verify non-vacuous tight hits and EXACTLY 0 violations before touching any verifier!

Phase 3 (LP-Automated Potential & Residual-Topology Discovery):
- Build a local gate-neighborhood enumerator (radius r <= 3 around bottom gate g = (x,a,y,b)) + LP/ILP analyzer:
  (a) Mode B (immediate yield): given a stalled target (Petersen f00z1 @ 17, Q_4 e11[1] @ 40, Q_4 e11[2] @ 40) and its proved 1/2/3-var cofactor LBs, prune all local topologies already killed and print the exact surviving residual topologies T_surv.
  (b) Mode A (amortized potential): solve an LP over structural features (n_ess, c_2, c_3, c_4, d_1, f1_count) with exact rational (`fractions.Fraction`) verification.
- Any candidate new atomic rule extracted from T_surv MUST pass the same >= 100k-circuit hostile falsification gate (0 violations) before entering `verify_cert_v6.py`.

Phase 4 (Certification & Honest Reporting):
- Extend `verify_cert_v5_mon_pivot.py` -> `verify_cert_v6.py` (with zero weakened v5 checks + negative tamper tests).
- Attempt standalone Tier-A JSONL certificates for:
  1. `petersen_mon_24.jsonl` (or exact 16-gate f00z1 / 23-gate Petersen UB if falsified),
  2. `e11[1] >= 40`, `e11[2] >= 40`, and `cover_q4_mon_50.jsonl` (B_mon >= 50),
  3. Track B FC `Q4_e00 >= 45` / `Q4_e1 >= 45` -> `cover_q4_fc_49.jsonl` (together giving C(S_4) >= 51!).
- Verify every certificate with `verify_cert_v6.py` + exact graph-CNF iso + Blossom UB_match, and report exact SHA-256s, epistemic tiers, and any explicit residual local-rule barriers honestly.
```
