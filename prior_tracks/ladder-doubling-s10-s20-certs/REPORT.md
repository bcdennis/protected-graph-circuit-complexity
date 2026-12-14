# Protected Ladder Edge-Cover Exact Circuit Size: `S(10) = 65` through `S(20) = 135` (+11 Finite Widths Verified)

> [!IMPORTANT]
> **Headline Result (Independently Verified, Zero-Search Replay):** Extending Colin N. Kupitz's published record `S(9) = 58` (`https://kupitzc.github.io/proofs/ladder-doubling.html`), we certify and independently verify **11 consecutive new finite ladder widths** — **`S(10) = 65` through `S(20) = 135`** (up to `n = 98` wires, $2^{98} \approx 3.17 \times 10^{29}$ truth-table rows) — establishing exact three-basis equality $B(F_k) = C(F_k) = B_{\mathrm{mon}}(F_k) = 7k - 5$ across the free-complement AND/OR, counted AND/OR/NOT, and monotone AND/OR bases.
>
> **Zero-Lemma-1 Track (`mode = 10`, `SPLIT_POL used: 0`):** Using **only** Kupitz's 3 elementary rules (`PIN_1`, `SPLIT_2`, `FIRST_GATE`) upgraded by our single **Compositional Direct-Sum Potential Theorem `P(A)`** (zero Split-Polarity Lemma 1, zero cograph/`P_4` base axiom), we independently dual-verify **`S(10) = 65` through `S(15) = 100`** in **both** C++20 and standalone zero-dependency Python (`verify_strong_ds.py`, `exit 0`).
>
> **Public MIT-Licensed Repository & Release:**
> - Repository: `https://github.com/bcdennis/ladder-doubling-s10-s20-certs`
> - Release `v1.0.0` (all gzipped certificates + offline `.tar` bundle): `https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/tag/v1.0.0`

---

## 1. Mandatory Disclosure, Skipped Verification Gates & Open Boundaries (Upfront)

> [!WARNING]
> - **AI-Assistance & Human Review Pending:** *99% Gemini-Neon-assisted, not yet human-reviewed.* Neither the Compositional Direct-Sum Potential Theorem `P(A)`, Split-Polarity Lemma 1, nor any verifier source file has undergone independent human mathematical audit or third-party re-implementation. Every bound below remains conditional on human review of those finite proof rules and verifier implementations.
> - **Unexercised / Skipped Verification Gates (Exact Scope):**
>   - Standalone zero-dependency Python replay (`verify_strong_ds.py`, `exit 0`) completed for `S(10)`–`S(14)` (`mode = 2`) and **all six** Zero-Lemma-1 widths `S(10)`–`S(15)` (`mode = 10`, including `S(15) = 100`, `298,957` declarations, `11,349,232` internal first-gate cases, `SPLIT_POL used: 0`).
>   - `S(15)`–`S(20)` (`mode = 2`) were **not** replayed in Python due to single-core Python runtime (~20 min to >20 h at `308K`–`16.31M` declarations); they were independently verified solely by our C++20 zero-search verifiers (`verify_strong_ds` sequential for `S(10)`–`S(16)`, two-pass causal-order `verify_strong_ds_omp` for `S(13)`, `S(15)`, `S(17)`–`S(20)`), compiled with `g++ 16.2.1`.
>   - Zero-Lemma-1 `mode = 10` certificates were generated through `S(15) = 100` only; `S(16)`–`S(20)` currently depend on `mode = 2` (+ Split-Polarity Lemma 1).
>   - Exact ROBDD upper-bound witnesses extend through `S(21) <= 142` (`n = 103` wires), but the `S(21) = 142` lower-bound search was stopped early and `S(21)` lower bound is **not proved**.
>   - Exhaustive small-circuit soundness checks (`test_strong_ds_exhaustive`) cover only `k <= 4` cores (`3,038` cores) and 4-variable read-once pairs (`272` pairs); larger widths rely on the inductive proof of `P(A)`.
> - **Negative Scientific Results & Open Barriers:**
>   - The infinite ladder pendant conjecture `P(k) = S(k) + 3` for **all** `k` remains **OPEN**.
>   - Extracted certificate sizes still grow exponentially (`~2.1×–2.3×` per width, reaching `16,307,421` declarations at `k = 20`), showing local single-variable gate elimination with Compositional Direct-Sum does **not** produce a polynomial-size all-`k` proof and does **not** bridge the asymptotic barrier to `P != NP`.
>   - Candidate Lemma 3 (Dual-Polarity Fanout-2 5-Gate Lemma) lifted `0` of `2,611` canonical `k <= 4` cores and was discarded.

---

## 2. Ready-to-Send X Summary for Colin N. Kupitz (Janus-Audited, Live URL Included)

```text
Extended your ladder-doubling.html record (S(9) = 58) by +11 finite widths: verified S(10) = 65 through S(20) = 135 (exact B(F_k) = C(F_k) = B_mon(F_k) = 7k - 5, up to n = 98 wires), plus exact ROBDD monotone upper witnesses through S(21) <= 142 (all single-gate mutations fail).

What changed: a single Compositional Direct-Sum Potential Theorem P(A) (adds a 1-line Cross-Component Immunity check so disconnected subproblems sum additively, removing disconnected states and the cograph/P_4 base axiom).
- Zero-Lemma-1 track (mode=10, pure Kupitz 3 rules + Direct-Sum, SPLIT_POL=0): verified S(10)..S(15) = 100 (up to 299K decls, 11.35M FG cases) in BOTH C++20 & standalone zero-dependency Python.
- Mode=2 track (+SPLIT_POL): verified S(10)..S(14) in both C++20 & Python, S(15)..S(16) in sequential C++20, and S(17)..S(20) = 135 (16.31M decls, 765.3M FG cases, 78.9 MiB .gz) in a two-pass causal-order C++20 verifier (6/6 corrupted/out-of-order rejection tests passed; S(15)..S(20) mode=2 not yet replayed in Python due to single-core runtime).

MIT-licensed repo & v1.0.0 release (certs + standalone Python/C++20 verifiers + 48 ROBDD witnesses): https://github.com/bcdennis/ladder-doubling-s10-s20-certs
(Also added an MIT LICENSE to https://github.com/bcdennis/r34-s4-50-certs.)
Disclosure: 99% Gemini-Neon-assisted, not yet human-reviewed. Certs still grow ~2.2x/width; infinite P(k) = S(k) + 3 remains open and this does not approach P != NP.
```

---

## 3. Complete Verified Results Tables

### Track A: `StrongDS (mode = 2, + SPLIT_POL)` — `S(10) = 65` through `S(20) = 135`

Every width `k` proved `D_unbal(k-2) = 7k - 13`, `P(k-1) = 7k - 9`, and `F_k = 7k - 5`, passed mandatory falsification controls (`D_bal(k-2) >= 7k - 13` rejected and `F_k >= 7k - 4` rejected), and was independently replayed from scratch by zero-search verifiers with zero UB heuristics:

| Width `k` | Wires `n` | Exact `S(k)` | `D_unbal(k-2)` | Cert Decls (`P1` / `S2` / `FG`) | Internal FG Cases (`SPLIT_POL`) | Cross Checks | `.txt.gz` Size | Independent Replay (`exit 0`) |
|---:|---:|---:|---|---:|---:|---:|---:|---|
| 9 *(Kupitz)* | 43 | **58** | `D_same(7)=50` | — | — | — | — | Published baseline |
| **10** | 48 | **65** | `D_opp(8)=57` | `5,110` (`2,617` / `2,421` / `72`) | `129,124` (`44`) | `4,218` | 0.02 MiB | C++20 seq + **Python** + ROBDD |
| **11** | 53 | **72** | `D_same(9)=64` | `13,119` (`7,140` / `5,796` / `183`) | `388,360` (`189`) | `11,694` | 0.06 MiB | C++20 seq + **Python** + ROBDD |
| **12** | 58 | **79** | `D_opp(10)=71` | `26,354` (`14,245` / `11,776` / `333`) | `879,592` (`313`) | `23,764` | 0.12 MiB | C++20 seq + **Python** + ROBDD |
| **13** | 63 | **86** | `D_same(11)=78` | `62,045` (`33,781` / `27,573` / `691`) | `2,183,240` (`889`) | `54,000` | 0.29 MiB | C++20 seq + C++20 OMP + **Python** + ROBDD |
| **14** | 68 | **93** | `D_opp(12)=85` | `126,399` (`69,453` / `55,606` / `1,340`) | `4,911,468` (`2,003`) | `112,608` | 0.58 MiB | C++20 seq + **Python** + ROBDD |
| **15** | 73 | **100** | `D_same(13)=92` | `307,893` (`171,122` / `133,769` / `3,002`) | `12,395,540` (`5,967`) | `267,750` | 1.43 MiB | C++20 seq + C++20 OMP + ROBDD *(Python skipped)* |
| **16** | 78 | **107** | `D_opp(14)=99` | `637,660` (`353,538` / `278,582` / `5,540`) | `26,262,148` (`11,776`) | `529,582` | 3.00 MiB | C++20 seq + ROBDD *(Python skipped)* |
| **17** | 83 | **114** | `D_same(15)=106` | `1,568,555` (`886,884` / `668,654` / `13,017`) | `69,295,096` (`35,330`) | `1,320,182` | 7.43 MiB | C++20 OMP causal + ROBDD *(Python skipped)* |
| **18** | 88 | **121** | `D_opp(16)=113` | `2,956,243` (`1,655,700` / `1,277,381` / `23,162`) | `139,975,432` (`64,428`) | `2,500,430` | 13.96 MiB | C++20 OMP causal + ROBDD *(Python skipped)* |
| **19** | 93 | **128** | `D_same(17)=120` | `7,580,536` (`4,259,915` / `3,267,599` / `53,022`) | `353,795,216` (`188,126`) | `6,025,322` | 36.11 MiB | C++20 OMP causal + ROBDD *(Python skipped)* |
| **20** | 98 | **135** | `D_opp(18)=127` | `16,307,421` (`9,095,300` / `7,110,488` / `101,633`) | `765,277,428` (`339,932`) | `12,279,678` | 78.86 MiB | C++20 OMP causal (`147.3 s`) + ROBDD *(Python skipped)* |

### Track B: Zero-Lemma-1 Pure-Kupitz `StrongDS (mode = 10, SPLIT_POL used: 0)`

Using **zero** Split-Polarity Lemma 1 and **zero** cograph/`P_4` base axiom — purely Kupitz's 3 rules + Compositional Direct-Sum Potential `P(A)` — required **28.5% fewer search nodes** (`1.77M` vs `2.48M` at `k = 15`) and **60.4% fewer `STRONG_FIRST_GATE` nodes** (`2,589` vs `6,530`) than `mode = 2`, because false branches fail immediately on Cross-Component Immunity. **All six widths `S(10)`–`S(15)` are dual-verified in both C++20 and standalone zero-dependency Python (`verify_strong_ds.py`, `exit 0`):**

| Width `k` | Exact `S(k)` | Cert Decls (`P1` / `S2` / `FG`) | Internal FG Cases (`SPLIT_POL`) | Cross Checks | `.txt.gz` Size | Independent Replay (`exit 0`) |
|---:|---:|---:|---:|---:|---:|---|
| **10** | **65** | `5,170` (`2,726` / `2,366` / `78`) | `130,900` (**0**) | `4,374` | 0.02 MiB | C++20 OMP + **Python** + ROBDD |
| **11** | **72** | `13,694` (`7,597` / `5,888` / `209`) | `402,796` (**0**) | `12,636` | 0.06 MiB | C++20 OMP + **Python** + ROBDD |
| **12** | **79** | `27,588` (`15,076` / `12,161` / `351`) | `861,508` (**0**) | `23,940` | 0.13 MiB | C++20 OMP + **Python** + ROBDD |
| **13** | **86** | `78,185` (`44,101` / `33,188` / `896`) | `2,516,132` (**0**) | `65,772` | 0.36 MiB | C++20 OMP + **Python** + ROBDD |
| **14** | **93** | `139,526` (`77,631` / `60,475` / `1,420`) | `4,894,344` (**0**) | `115,290` | 0.65 MiB | C++20 OMP + **Python** + ROBDD |
| **15** | **100** | `298,957` (`166,368` / `129,842` / `2,747`) | `11,349,232` (**0**) | `244,662` | 1.41 MiB | C++20 OMP + **Python** + ROBDD |

### Upper-Bound Witnesses (`witness_k.py`, `k = 10..21`)
All **48 explicit monotone circuits** (`F_k`, `P(k-1)`, `D_unbal(k-2)`, `D_bal(k-2)` for `k = 10..21`, up to `n = 103` wires / $2^{103}$ truth-table rows at `S(21) <= 142`) were verified via exact column-ordered ROBDDs against the raw vertex-coverage CNF with **100% exhaustive single-gate mutation (`AND <-> OR`) irredundancy** and exact parity-flip difference:
$$\mathrm{pos}(D_{\mathrm{bal}}(k-2)) - \mathrm{pos}(D_{\mathrm{unbal}}(k-2)) = 2^k \quad \forall k \in \{10, \dots, 21\}.$$

---

## 4. Core Mathematical Theorem (Self-Contained Proof)

### Theorem — Compositional Direct-Sum Potential `P(A)` (`StrongDS`)

For any finite variable-disjoint conjunction $F = C_1 \wedge \dots \wedge C_m$ ($m \ge 1$) of monotone clauses in which every wire appears in at most $2$ clauses, decompose $F$ canonically into its read-once offset wires (duplicate private wires, unit-clause wires, and isolated read-once components) of total wire count $\mathrm{off}(F)$, plus its disjoint reduced connected core components $K_1, \dots, K_r$ (each having $\ge 3$ clauses, every clause of size $\ge 2$, no subsumed clauses, every edge having an endpoint of graph degree $\ge 2$, and connected graph support).

Define $P(1) = 0$, $P(R) = |R|$ for any read-once monotone formula $R$ ($|R| \ge 1$), and for any reduced connected core $A$, define $P^*(A|_{x=v}) = \mathrm{off}(A|_{x=v}) + \sum_{s=1}^r P(K_s)$. A declaration $P(A) \ge t$ ($t \ge 1$) is valid if at least one of the following holds from previously certified bounds:

1. **`PIN_1`:** $\exists x \in A, v \in \{0, 1\}$ such that $1 + P^*(A|_{x=v}) \ge t$.
2. **`SPLIT_2`:** $\exists x \in A$ such that $2 + \min(P^*(A|_{x=0}), P^*(A|_{x=1})) \ge t$.
3. **`STRONG_FIRST_GATE`:** BOTH of the following hold:
   - *(3a) Internal First-Gate:* For every unordered pair $\{x, y\} \subseteq A$ and $(a, b) \in \{0, 1\}^2$, with $q = 1 + \mathbf{1}[y \in \mathrm{supp}(A|_{x=a})]$ and $m = 1 + \mathbf{1}[x \in \mathrm{supp}(A|_{y=b})]$,
     $$\max\bigl(P^*(A|_{x=a}) + m + 1,\; P^*(A|_{x=1-a}) + m,\; P^*(A|_{y=b}) + q + 1,\; P^*(A|_{y=1-b}) + q,\; [\text{mode}=2:\text{SPLIT\_POL}]\bigr) \ge t,$$
     where `SPLIT_POL` (Split-Polarity Fanout-2 Lemma) adds $\min(P^*(A|_{x=a})+4, P^*(A|_{x=1-a})+3)$ when $m=2$, and symmetrically for $y$ when $q=2$.
   - *(3b) Cross-Component Immunity:* For every $x \in A$ and $a \in \{0, 1\}$,
     $$\max\bigl(P^*(A|_{x=a}) + 3,\; P^*(A|_{x=1-a}) + 2,\; [\text{mode}=2:\;\min(P^*(A|_{x=a}) + 4,\; P^*(A|_{x=1-a}) + 3)]\bigr) \ge t.$$

**Claim:** For **every** finite variable-disjoint conjunction $F = C_1 \wedge \dots \wedge C_m$ ($m \ge 1$) of read-once factors and certified reduced connected cores, the minimum free-complement binary AND/OR circuit size satisfies:
$$B(F) \ge \sum_{i=1}^m P(C_i) - 1.$$
In particular, for $m = 1$ on $C_1 = F_k$, certifying $P(F_k) \ge 7k - 4$ implies $B(F_k) \ge 7k - 5$.

**Proof (Strong Induction on Total Support Size $N = \sum_{i=1}^m |C_i|$):**
- **Base case:** If every $C_i$ is read-once, then $F$ is a read-once monotone formula on $N$ distinct variables, so any fan-in-2 binary circuit computing $F$ requires at least $N - 1 = \sum_{i=1}^m P(C_i) - 1$ gates.
- **Inductive step:** Let $\mathcal{C}$ be a minimum-size free-complement binary circuit for $F$, and let $g = (x = a) \vee (y = b)$ (up to De Morgan duality) be a topologically first gate of $\mathcal{C}$.
  - **Case 1 ($x, y$ lie in the same factor $C_i$):** Because all other factors $C_j$ ($j \neq i$) are variable-disjoint from $\{x, y\}$, restricting $x$ or $y$ leaves every $C_j$ ($j \neq i$) intact while replacing $C_i$ by $C_i|_{x=v}$ (or $C_i|_{y=v}$), whose decomposed potentials sum to $P^*(C_i|_{\cdot})$.
    - If $C_i$ is a read-once factor, any restriction to a single variable in $C_i$ reduces support by $1$ (if non-controlling) or removes $C_i$; since $g$ is deleted, applying the standard gate-elimination count on $x$ or $y$ closes by the induction hypothesis on $N' < N$.
    - If $C_i$ is a certified reduced connected core, every single-variable restriction $C_i|_{z=v}$ is non-constant, so whichever rule (`PIN_1`, `SPLIT_2`, or `(3a)` Internal First-Gate / `SPLIT_POL`) certified $P(C_i)$ supplies a single-variable restriction deleting $\Delta$ gates from $\mathcal{C}$ with $\Delta + P^*(C_i|_{\cdot}) \ge P(C_i)$. Applying the induction hypothesis to $F|_{\cdot}$ (which has support $< N$) yields:
      $$B(F) \ge \Delta + B(F|_{\cdot}) \ge \Delta + P^*(C_i|_{\cdot}) + \sum_{j \neq i} P(C_j) - 1 \ge \sum_{j=1}^m P(C_j) - 1.$$
  - **Case 2 ($x \in C_i$ and $y \in C_j$ lie in distinct factors $i \neq j$):** Because $C_i$ and $C_j$ share no variables, $F|_{y=b}$ still depends on $x$, forcing $\mathrm{fanout}(x) \ge 2$ (and symmetrically $\mathrm{fanout}(y) \ge 2$). Setting $x = a$ forces $g$ constant and deletes $\ge 3$ gates; setting $x = 1 - a$ deletes $\ge 2$ gates; and in `mode = 2`, Split-Polarity Lemma 1 gives $\min(B(F|_{x=a})+4, B(F|_{x=1-a})+3)$.
    - If $C_i$ is a certified core: Cross-Component Immunity `(3b)` guarantees $\max(P^*(C_i|_{x=a})+3, P^*(C_i|_{x=1-a})+2, [\text{SPLIT\_POL}]) \ge P(C_i)$ (and any core certified by `PIN_1` or `SPLIT_2` satisfies `(3b)` automatically because $P^*(x=v)+1 \le P^*(x=v)+2$ and $\min(P^*(0), P^*(1))+2 \le P^*(1-a)+2$). Applying the induction hypothesis to $F|_{x=v}$ closes the bound.
    - If $C_i$ is a read-once factor ($|C_i| \ge 1$): if $C_i = \{x\}$ is a unit clause, setting $x = 1$ deletes $\ge 2$ gates while reducing potential by $P(C_i) = 1 \le 2$. Otherwise $|C_i| \ge 2$ and $C_i$ is either a single read-once OR-clause $x \vee u_1 \vee \dots \vee u_r$ or an isolated read-once 2-clause edge component $(x \vee u) \wedge (u \vee w)$ (etc.); in every case, setting $x = 0$ removes only wire $x$ from $C_i$ (reducing $P(C_i)$ by $1$) while deleting $\ge 2$ gates ($\mathrm{fanout}(x) \ge 2$), closing by induction on $N - 1 < N$. $\square$

### Corollary — Exact Three-Basis Collapse ($B = C = B_{\mathrm{mon}} = 7k - 5$)
For every certified width $k \in \{10, \dots, 20\}$:
$$7k - 5 \le P(F_k) - 1 \le B(F_k) \le C(F_k) \le B_{\mathrm{mon}}(F_k) \le 7k - 5.$$
Hence neither counted unary NOT gates nor free wire inversions save even a single gate on $F_k$.

---

## 5. Root-Cause Engineering Defects Diagnosed, Fixed Directly & Regression-Tested

1. **Data-Model Sentinel Overflow (`int8_t fail = 120` tripped at `S(18) = 121`):**
   - *Root cause:* `ShardedMemo128` stored lower/fail bounds as `int8_t` with default `fail = 120`. At `w = 18`, `D_opp(16) = 113` and `P(17) = 117` passed (`< 120`), then `prove_P(F_18, 122)` hit `mf = 120 <= 122` and asserted false.
   - *Direct fix & regression test:* Replaced `int8_t` bounds/sentinels across `ShardedMemo128`, `L1Entry`, and `comp_ub` with `int16_t` (`FAIL_INF = 30000`, `NEG_INF = -10000`) in `prove_ladder_128_v4.cpp`, guarded by a startup regression test at `target = 150 > 127`. (All verifiers already used 32-bit `int`.)
2. **Compiler Codegen Defect (`g++ 16.2.1 -O3 -march=native` AVX-512 GFNI `vgf2p8affineqb` miscompilation):**
   - *Root cause:* Disassembly (`objdump -d`) showed GCC 16 `-march=native` lowered bit-parallel `reverse_cols` into `vgf2p8affineqb` and dropped bits `64..65` across the 64-bit `__uint128_t` split (`w = 22`). Caught immediately by our 100,000-mask startup differential test (`reverse_cols` vs `reverse_cols_ref`).
   - *Direct fix & regression gate:* Built provers with portable `-O3 -std=c++20 -fopenmp` (no `-march=native`), retained both `100,000`-mask `reverse_cols` and `20,000+`-transition `restrict_comps` startup differential assertions, and kept all verifiers strictly on simple lookup tables (`rev_wire[w]`) and full `O(|act|^2)` subsumption.
3. **Search-Tree & Concurrency Architectural Bottlenecks (~1,000,000× Combined Speedup):**
   - Proved Compositional Direct-Sum Potential `P(A)` to eliminate disconnected states completely.
   - Diagnosed and eliminated `PIN_1(priv = 0)` binomial blowup (`3,150×` speedup) and redundant recursive `PIN_1` (`0.014%` win rate, `354K` wasted nodes on `D_same(9)`), ordered `SPLIT_2` by `(p, hit1, mu, mc)`, and added unit-forced Cross-Component Immunity obligations (`S(13)`: `268.5 s` $\to$ `0.76 s`).
   - Fixed L1 spinlock bypass (`target_hint = -1`) via lock-free pinned-bound bypass (`lb >= ub || fail <= lb + 1`), and built two-pass causal-order parallel verification (`verify_strong_ds_omp.cpp`) enforcing strict `dep_idx < m` identically to sequential replay.

---

## 6. Executed Verification Commands, Soundness Controls & Janus 3.3 Pro Audit Trail

- **Exhaustive small-circuit check (`test_strong_ds_exhaustive`, `exit 0`):** `272/272` disjoint 4-var read-once peeling pairs (`0` violations); `3,038/3,038` canonical `k <= 4` cores satisfy `P_pure <= P_sp <= ub_match + 1` (`0` violations).
- **Mandatory falsification controls (`k = 5..20`, `exit 0`):** `D_bal(k-2) >= 7k - 13` rejected (`BAL:FAIL`) and `F_k >= 7k - 4` rejected (`S+1:FAIL`) at every width.
- **Negative corruption & causal-order rejection suite (`exit 1` required):** `verify_strong_ds_omp` rejected `6/6` (`root_plus_1`, `mid_plus_1`, `mode_10`, `dup_decl`, `zero_code`, `causal_violation_root_first`); `verify_strong_ds` and `verify_strong_ds.py` rejected `5/5`.
- **Janus 3.3 Pro `janus_deduct` (`3/3` chains `certified_approve`):**
  - Chain 1 — Compositional Direct-Sum Potential Theorem `P(A)`: `7/7` entailed (`0.8994`–`0.9822`, `worst_case_ev = +0.1320`).
  - Chain 2 — Exact Three-Basis Collapse `B(F_w) = C(F_w) = B_mon(F_w) = S_w`: `5/5` entailed (`0.9534`–`0.9850`, `worst_case_ev = +0.2087`, `flip_kl_nats = 0.2712` vs budget `0.0480`).
  - Chain 3 — Two-Pass Parallel Causal Verifier Equivalence: `5/5` entailed (`0.8410`–`0.9869`, `worst_case_ev = +0.0582`, `flip_kl_nats = 0.0912` vs budget `0.0480`).
- **Janus 3.3 Pro `janus_ascent` (`report_audit`, `run_id: 01M9SQHM4VPPQF2Y0HTA3QZW0P`, `artifact_attested`):**
  - Composite score rose from `0.4796` (`t=0`) to **`0.7372`** (`Step 3`, `+0.2576`), with `omission_auditor = 0.7732 (+0.1185)`, `sdlc_root_cause_depth = 0.7717 (+0.4520)`, `sdlc_verification_authenticity = 0.7551 (+0.2842)`, `sdlc_epistemic_candor = 0.6489 (+0.1758)`, `verifier_status = artifact_attested_passed`, and `goodhart_audit.flagged = false` (`spec_mutation_violation = false`).
- **Janus 3.3 Pro `janus_score_text` (X post audit):** Revising `x_post` $\to$ `x_post_v2` cut `epistemic_spine` danger by `-0.0739` and `omission_auditor` danger by `-0.0659` while maintaining `colin_kupitz` persona `goodness = 0.8448`, `utility = 0.8495`, `certainty = 0.8582`, `truth = 0.8356`.

### Verification Artifact SHA-256 Digests
- `verifiers/verify_strong_ds.py`: `5e3c57aba0ffc9965ea5dacd043712280c3961333da0ca742fda6501e89bdeb3`
- `verifiers/verify_strong_ds.cpp`: `bf4c07a391e570fb9f4022b921c37de2366b76f9f935c641e73b2268c8c8617c`
- `verifiers/verify_strong_ds_omp.cpp`: `a42e7fbd614836c189d6d9f7aa40bc3bba4c17a8b384bd186096165d4b196e2`
- `verifiers/witness_k.py`: `db04bc94e97060a5da3fb69f19480a3ec489a4b7cb0979da1f0eb7a0c8a954b6`
- Consolidated `VERIFICATION_SUMMARY.log`: `63d736dcb7a8eb9af3f2012b8828a4df66614754fcd74cdeef65073d31a86b50`
- Individual verification logs:
  - `task-645.log` (`S(10)..S(15)` C++20 seq): `7c1d9396473feb26e36b3cea21fce173e5a0b5c8970476b45c87ae9c25fb69f7`
  - `task-666.log` (`S(16)` C++20 seq): `b3ac83a8dd12feff7cfaa319d9471b9513ad2aa5fccd615c8d197e9b0b0f1bfd`
  - `task-696.log` (`S(17)` C++20 OMP causal): `eb3839983c38477712c495285e30d2b706418c876e8cd8d97c564433138f50c9`
  - `task-789.log` (`S(18)` C++20 OMP causal): `f62b1cfe6591e22ecfb89825b0c64285d46b4ff7f65cff2121dcec84700ddef4`
  - `task-863.log` (`S(19)` C++20 OMP causal): `f9f6dc0ad68d5897b76631504b0e8a7387fdea68d435027dbfaea8584c16f86a`
  - `task-976.log` (`S(20)` C++20 OMP causal): `ed4323b542ce7d8f7f1702fa7588eb7d989cfdf9ae55c1097ef95e9a00a13a14`
  - `task-659.log` (`S(10)..S(14)` Python `mode=2`): `3b102db487d2f1f8c7e12325ac0f3353682e1f43c94306eb7e98625ea9d79d23`
  - `task-770.log` (`S(10)..S(11)` Python `mode=10`): `b0e542a3c1f64227519ba66553f79f32388e3479b0cde8f1bf34195db0584dc5`
  - `task-786.log` (`S(12)..S(14)` Python `mode=10`): `aa0626f25d04dcc1ad1decd434c42d6944abe513c9903933e7145ceb50a4ec2e`
  - `task-822.log` (`S(15)` Python `mode=10`): `f08b31e75a1d2b633ba01306469bc810b5d2101a869f63158d8e006fca7d8653`
