# Tier-A Exact Non-Monotone ($U_2$) Circuit Lower Bounds via Factored LRAT Proofs

This document establishes the complete mathematical TCB for the pure-Python 3 verifier `verify_lrat_fc_exact.py` and trimmed LRAT proofs emitted by `emit_lrat_fc.cpp` over the full free-complement binary basis $U_2 = \{\land, \lor, \neg\}$ (arbitrary fan-in-2 AND/OR gates with free input/output negations, excluding XOR/XNOR).

## Main Theorems (All Tier A, Zero C++ in TCB)

| Graph $G$ (bare) | $|V|$ | $|E|$ | $\nu(G)$ | $\mathrm{UB}_{\mathrm{match}}$ | Exact $B_{\mathrm{FC}}(f_G) = B_{\mathrm{mon}}(f_G)$ | Proof Method (Pure-Python Verified) |
|---|---:|---:|---:|---:|---:|---|
| $C_6$ | 6 | 6 | 3 | 8 | **8 = 8** | Tier-A LRAT (9/9 FC orbits, 253,549 RUP steps) + v4 |
| $K_4$ | 4 | 6 | 2 | 9 | **9 = 9** | Tier-A v4_FC (3 decls) + Tier-A MON LRAT |
| $K_{2,3}$ | 5 | 6 | 2 | 9 | **9 = 9** | **Tier-A LRAT (all 9/9 FC orbits, 2,068,660 RUP steps!)** |
| `Book B_3` ($K_{1,1,3}$) | 5 | 7 | 2 | 11 | **$10 \le B_{\mathrm{FC}} \le B_{\mathrm{mon}} = 11$** | **Tier-A `PIN_1` Corollary of $B_{\mathrm{FC}}(K_{2,3}) = 9$!** |
| `F3_bare` ($P_3 \square K_2$) | 6 | 7 | 3 | 10 | **10 = 10** | **Tier-A v4 + LRAT (41/84 sound-v4-killed + 15/15 surviving FC orbits UNSAT!)** |

In particular, **no strict FC-vs-MON separation $B_{\mathrm{FC}}(f_G) < B_{\mathrm{mon}}(f_G)$ exists** on $C_6, K_4, K_{2,3}, \text{F3\_bare}$, or `Two_C4_bridge` (all proved $B_{\mathrm{FC}} = B_{\mathrm{mon}}$ at Tier A). Combined with our systematic 4-op all-AND SA/tabu search across all 45 connected $\delta \ge 2$ bare graphs ($|V| \le 6, |E| \le 9$) plus `Book B_3`, `Wheel W_4`, `K_{2,4}`, `K_{3,3}`, `Prism_3`, `F4_bare`, `C4_windmill_2`, no R34 graph-cover separation was found on small graphs.

---

## Lemma 1 (Canonical 4-Op All-AND Normal Form for $U_2$)

Every $G$-gate circuit $C$ over $U_2 = \{\land, \lor, \neg\}$ computing a Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is equivalent to a $G$-gate circuit $C'$ in which every internal gate $i \in \{0, \dots, G-1\}$ has the form
$$g_i = (w_{j_i} \oplus p_{a,i}) \land (w_{k_i} \oplus p_{b,i}), \qquad 0 \le j_i < k_i < n + i,\quad p_{a,i}, p_{b,i} \in \{0, 1\},$$
and the output is $g_{G-1} \oplus \mathrm{out\_inv}$ ($\mathrm{out\_inv} \in \{0, 1\}$).

**Proof.** By De Morgan's law, any $U_2$ gate $u \lor v = \neg(\neg u \land \neg v)$ is an AND gate with negated inputs and an output inversion. Propagating every internal gate's output inversion forward into the input polarity bits $(p_a, p_b)$ of every consumer gate (and into $\mathrm{out\_inv}$ at the circuit output) preserves the exact gate count $G$ and yields the 4-op all-AND normal form with zero redundancy. $\square$

---

## Lemma 2 (Finite-Subset UNSAT Soundness & Factored Encoding S1–S4)

1. **Finite-Subset Soundness:** Let $S_{\mathrm{vecs}} \subseteq \{0, 1\}^n$ be **any** finite subset of truth-table inputs. If no $G$-gate canonical $U_2$ circuit agrees with $f_G$ on $S_{\mathrm{vecs}}$, then a fortiori no $G$-gate $U_2$ circuit computes $f_G$ on all $\{0, 1\}^n$. (Thus CEGAR is used solely to find a small refutation witness $S_{\mathrm{vecs}}$; the verifier only checks $x \in [0, 2^n-1]$, evaluates the true $f_G(x)$ from $G$, and checks the LRAT proof on $S_{\mathrm{vecs}}$.)
2. **Factored Selector & Sinz-AMO Exactness:** For each gate $i$ ($W = n + i$ available wires), one-hot selectors $L_{i,j}$ ($0 \le j \le W-2$) and $R_{i,k}$ ($1 \le k \le W-1$) with Sinz sequential counters $l\_amo_{i,p} \iff \mathrm{left}(i) \le p$ and $r\_amo_{i,p} \iff \mathrm{right}(i) \le p+1$ enforce $\mathrm{left}(i) < \mathrm{right}(i)$ via $(\neg R_{i,k} \lor l\_amo_{i, k-1})$ ($1 \le k \le W-2$). Auxiliary wire-value variables $la, rb, ua, ub, v$ encode $v_{i,t} = (la_{i,t} \oplus p_{a,i}) \land (rb_{i,t} \oplus p_{b,i})$ identically.
3. **Symmetry Breaking S1–S4 + `Aut(G)` FC Orbits:**
   - **Gate 0 (`Aut(G)` FC orbits):** Every acyclic circuit with $G \ge 1$ has a bottom gate $(j, k, p_a, p_b)$ ($j < k < n$). Moving it to index $0$ and applying $\pi \in \mathrm{Aut}(G)$ (swapping $(p_a, p_b)$ whenever $\pi(j) > \pi(k)$) maps gate $0$ to the canonical minimum representative of its $\mathrm{Aut}(G)$-orbit.
   - **S1:** Every essential primary input and every non-output gate $0 \le i \le G-2$ is used at least once; hence gate $G-1$ is the unique sink.
   - **S2 (Kahn lex-min by $(\mathrm{right}, \mathrm{left}, p_a, p_b)$ on gates $1 \dots G-1$):** Holding gate $0$ fixed, schedule gates $1 \dots G-1$ by Kahn's algorithm minimizing $(\mathrm{right}(i), \mathrm{left}(i), p_{a,i}, p_{b,i})$. Gate $i+1$ depends on gate $i$ iff $R_{i+1, n+i} = 1$. Whenever $R_{i+1, n+i} = 0$, gate $i+1$ was already ready at step $i$, forcing $(\mathrm{right}(i), \mathrm{left}(i), p_{a,i}, p_{b,i}) < (\mathrm{right}(i+1), \mathrm{left}(i+1), p_{a,i+1}, p_{b,i+1})$ (strict by S4). Auxiliary implications `eqR`, `eqLR` only constrain when equal, so every valid canonical circuit has a satisfying assignment.
   - **S3 (Absorption-free in $U_2$):** If $g_i = (w_j \oplus p_a) \land (w_k \oplus p_b)$, then for any later $U_2$ gate $g_{i'}$ taking inputs $(w_j, g_i)$, its output is one of $\{0, w_j \oplus q, g_i, w_j \oplus p_a \land \neg(w_k \oplus p_b)\}$: specifically, if it simplifies to $0$, $w_j \oplus q$, or $g_i$, $g_{i'}$ is redundant; if it equals $(w_j \oplus p_a) \land (w_k \oplus \neg p_b)$ [e.g. $(w_j \oplus p_a) \land \neg g_i$], we can replace $g_{i'}$ directly by $(w_j \oplus p_a) \land (w_k \oplus \neg p_b)$ using primary/earlier wires $(w_j, w_k)$ instead of $(w_j, g_i)$, strictly lowering wire index without increasing gate count! Thus every minimum-size $U_2$ circuit has an equivalent minimum-size $U_2$ circuit satisfying S3 (and if $g_i$ becomes unused, the size strictly drops!).
   - **S4 (No duplicate gates):** No two gates compute the same $(j, k, p_a, p_b)$.
4. **Base lower bound (closing the minimum-size gap):** S1, S3, S4 are only valid for *minimum-size* circuits, so `UNSAT(G)` alone proves $B_{\mathrm{FC}}(f) \ne G$ (e.g. $f = x_0 \land x_1$ is UNSAT at $G = 2$ with S1+S3). We therefore also certify $B_{\mathrm{FC}}(f) \ge G$ with audited v4 JSONL certificates in `base_lb/` (`c6_bare_fc_7`, `k23_bare_fc_8`, `f3_bare_fc_9`: `BASE_E2_COLLAPSE` / `PIN_1`), each checked by `verify_cert_v5_mon_pivot.py` plus an explicit edge-permutation isomorphism between the certificate root CNF and the graph CNF. Together: $B_{\mathrm{FC}}(f) \ge G$ and $B_{\mathrm{FC}}(f) \ne G$ give $B_{\mathrm{FC}}(f) \ge G + 1$. $\square$

---

## Lemma 3 (Spine Fanout-1 & Double Fanout-1 Reduction for `F3_bare` at $G = 9$ FC)

Let `F3_bare` have vertices $\{0,\dots,5\}$ and edges $e_0=(0,1)$, $e_1=(2,3)$ [spine], $e_2=(4,5)$, $e_3=(0,2)$, $e_4=(2,4)$, $e_5=(1,3)$, $e_6=(3,5)$. Suppose a 9-gate canonical $U_2$ circuit $C$ computes $f_{\mathrm{F3\_bare}}$.

1. **41/84 Bottom-Gate Kills via Sound Elementary Gate Elimination (v4 `CTRL`/`NCTRL`/`PAIR_XY`):**
   - From $B_{\mathrm{FC}}(f_{\mathrm{F3\_bare}}|_{e_1 = 0}) = B_{\mathrm{FC}}(C_6) \ge 8$ (verified by `c6_fc_g7`), `CTRL`/`NCTRL` immediately eliminates 22/24 bottom gates using $e_1$, leaving only $(0,1,0,1)$ and $(1,2,1,0)$ (same $\mathrm{Aut}$-orbit).
   - From $B_{\mathrm{FC}}(f_{\mathrm{F3\_bare}}|_{e_0 = 1}) \ge 7$ (`SPLIT_2` on $e_3$ yields two 5-variable non-read-once CNFs, each $\ge 5$, so $5 + 2 = 7$), `CTRL` eliminates all bottom gates using $e_0$ with $p_a = 1$ (and symmetrically $e_2$ with $p_a = 1$).
   - The sound v4 `PAIR_XY` rule (requires $d_x + d_y \ge 3$; eliminates exactly $d_x + d_y$ gates) kills no further cases here. (An earlier draft used an unsound `dx+dy+1` count; corrected after `@auditor` `#28`.)
   - Together these kill **41/84** bottom gates, leaving **15 $\mathrm{Aut}(\mathrm{F3\_bare})$ FC orbits** (the previous 13 plus $(3,4,1,1)$ and $(3,5,0,1)$, both handled by `mode=1`).
2. **Proved Spine Reduction (`mode=1`, Orbits 1–14):**
   Since $f_{\mathrm{F3\_bare}}|_{e_1=0} = C_6$ has $B_{\mathrm{FC}}(C_6) = 8$, setting $e_1 = 0$ eliminates at most $9 - 8 = 1$ gate:
   - $\mathrm{fo}_C(e_1) = 1$ (unique gate $i$, with $i < 8$ since $f|_{e_1=1}$ is non-constant).
   - $e_1$ enters $g_i$ with controlling value $1$ ($p_{a,i} = 1$ if $L_{i,1}$, $p_{b,i} = 1$ if $R_{i,1}$), else $e_1 = 0$ forces $g_i = 0$ and eliminates $\ge 2$ gates.
   - If the other input of $g_i$ is primary $e_m$ ($m \ne 1$) with polarity $b$, setting $e_m = b$ kills $e_1$; direct truth-table verification shows $e_1 \in \mathrm{ess}(f|_{e_m=b})$ for ALL $(m, b)$ except $(0, 0)$ and $(2, 0)$.
   - On all 7 flip inputs $x \in \{5, 13, 21, 29, 37, 69, 101\}$ ($e_1=0, f(x)=0, f(x|2)=1$), the effective other input of $g_i$ (`ub` if $L_{i,1}$, `ua` if $R_{i,1}$) MUST equal $1$.
3. **Proved Double Fanout-1 Reduction for Orbit 0 (`g_0 = e_0 & ~e_1`, `mode=2`):**
   - By (2), $e_1$ never appears in gates $1 \dots 8$.
   - Since $e_0$ is essential in $f|_{e_1=1}$ (where $g_0 = 0$), $e_0$ must feed at least one gate $h \in \{1, \dots, 8\}$.
   - Setting $e_0 = 1$ eliminates $g_0$ ($g_0 = \neg e_1$) plus every gate in $\{1, \dots, 8\}$ fed by $e_0$. Since $B_{\mathrm{FC}}(f|_{e_0=1}) \ge 7$, at most $9 - 7 = 2$ gates are eliminated! Hence:
     - $e_0$ feeds **exactly one** gate $h \in \{1, \dots, 8\}$, with $h < 8$ ($f|_{e_0=0}$ non-constant) and $p_{a,h} = 0$ (else $e_0=1$ forces $g_h=0$, eliminating $g_0, g_h, \mathrm{out}(g_h) \ge 3$ gates!).
     - For every $m \in \{2,3,4,5,6\}$ and $b \in \{0, 1\}$, $e_0 \in \mathrm{ess}(f|_{e_1=1, e_m=b})$, so the other input $k$ of $g_h$ cannot be primary ($k \ge 7$), and $k \ne 7$ by S3 ($g_0$ uses $e_0$), forcing $k \ge 8$ and $h \in \{2, \dots, 7\}$.
     - On all 15 flip inputs $x \in \{6,14,22,30,38,54,70,78,82,86,90,94,102,114,118\}$ ($e_1=1, e_0=0, f(x)=0, f(x|1)=1$), $g_0 = 0$, so $e_0$ enters $C$ solely at $g_h = e_0 \land ub_h$, forcing $ub_h(x) = 1$.

Refuting all 15 surviving orbits via trimmed LRAT (with the base LB $B_{\mathrm{FC}}(\mathrm{F3\_bare}) \ge 9$ from `base_lb/f3_bare_fc_9.jsonl`) proves $B_{\mathrm{FC}}(\mathrm{F3\_bare}) = 10$ EXACT at Tier A! $\square$
