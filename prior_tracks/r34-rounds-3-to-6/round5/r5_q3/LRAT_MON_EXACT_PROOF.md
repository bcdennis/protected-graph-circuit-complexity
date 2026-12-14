# Tier-A Exact Monotone Circuit Lower Bounds via Trimmed LRAT Proofs

This document states and proves the complete mathematical TCB for the pure-Python 3 verifier `verify_lrat_mon_exact.py` and trimmed LRAT proofs emitted by `emit_lrat_mon_all.cpp`.

## Main Theorems (All Tier A, Zero C++ in TCB)

| Graph $G$ (bare) | $|V|$ | $|E|$ | $\nu(G)$ | $\mathrm{UB}_{\mathrm{match}}$ | Exact $B_{\mathrm{mon}}(f_G)$ | Trimmed LRAT RUP Steps | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| $C_6$ | 6 | 6 | 3 | 8 | **8** | 31,250 (6/6 orbits) | Tier A (EXACT) |
| $K_4$ | 4 | 6 | 2 | 9 | **9** | 111,721 (4/4 orbits) | Tier A (EXACT; completes 8/8 cubic $n \le 8$) |
| $K_{2,3}$ | 5 | 6 | 2 | 9 | **9** | 172,146 (6/6 orbits) | Tier A (EXACT) |
| `F3_bare` ($P_3 \square K_2$) | 6 | 7 | 3 | 10 | **10** | 2,313,647 (16/16 orbits) | **Tier A (EXACT — upgraded from Tier C!)** |
| `Book B_3` ($K_{1,1,3}$) | 5 | 7 | 2 | 11 | **11** | 2,237,811 (6/6 orbits via $K_{2,3}=9$) | **Tier A (EXACT — settles open 10 vs 11!)** |

Every upper bound is independently verified on all $2^{|E|}$ truth-table inputs inside `verify_lrat_mon_exact.py`. Every lower bound is verified directly from graph $G = (V, E)$ by independently rebuilding the CNF and verifying every trimmed LRAT RUP step down to the empty clause `[]`.

---

## Lemma 1 (Extremal-Input Sufficiency for Monotone Circuits)

Let $f : \{0, 1\}^n \to \{0, 1\}$ be any monotone Boolean function, and let
$$\mathrm{Min}_1(f) = \{x \in f^{-1}(1) : \forall i \text{ with } x_i = 1,\ f(x \oplus e_i) = 0\},$$
$$\mathrm{Max}_0(f) = \{x \in f^{-1}(0) : \forall i \text{ with } x_i = 0,\ f(x \oplus e_i) = 1\}.$$
If a monotone circuit $C$ computes a function $g$ agreeing with $f$ on $\mathrm{Min}_1(f) \cup \mathrm{Max}_0(f)$, then $g \equiv f$ on all $\{0, 1\}^n$.

**Proof.** Since $C$ uses only binary $\{\land, \lor\}$ gates, $g$ is monotone. For any $x \in \{0, 1\}^n$:
- If $f(x) = 1$, there exists a minimal $y \le x$ with $y \in \mathrm{Min}_1(f)$; by monotonicity $g(x) \ge g(y) = f(y) = 1$.
- If $f(x) = 0$, there exists a maximal $z \ge x$ with $z \in \mathrm{Max}_0(f)$; by monotonicity $g(x) \le g(z) = f(z) = 0$.
Hence $g(x) = f(x)$ for all $x \in \{0, 1\}^n$. $\square$

---

## Lemma 2 (Soundness of Symmetry Breaking S1–S4, `Aut(G)` Gate-0 Orbits, and Linear Sinz-AMO S2)

Suppose $f_G$ is a non-constant monotone function on $n$ essential variables computed by a minimum-size monotone circuit $C$ of $G \ge 1$ binary $\{\land, \lor\}$ gates. Then there exists an edge automorphism $\pi \in \mathrm{Aut}(G)$ and a topological gate ordering $g_0, g_1, \dots, g_{G-1}$ of $\pi(C)$ satisfying ALL of the following:

1. **Bottom-gate placement + `Aut(G)` orbit representative (Gate 0):**
   Every non-empty acyclic circuit has at least one gate whose two inputs are both primary variables $j < k < n$. Move one such bottom gate to index $0$. Applying an automorphism $\pi \in \mathrm{Aut}(G)$ maps $f_G$ to itself and maps gate $0$ to the canonical minimum representative $(j_0, k_0, \mathrm{op}_0)$ of its $\mathrm{Aut}(G)$-orbit (normalizing wire order $j_0 < k_0$ by commutativity of $\land, \lor$). Thus it suffices to refute one representative per $\mathrm{Aut}(G)$-orbit of $\binom{n}{2} \cdot 2$ bottom gates.
2. **S1 (Every non-output wire used):**
   Every primary input $w \in \{0, \dots, n-1\}$ is essential in $f_G$, so it feeds at least one gate. Every internal gate $g_i$ ($0 \le i \le G-2$) must feed at least one later gate; otherwise deleting $g_i$ yields a $(G-1)$-gate circuit for $f_G$, contradicting minimality. Consequently, the output gate $g_{G-1}$ is the unique sink of the circuit DAG.
3. **S2 (Linear Kahn lex-min topological order on gates $1 \dots G-1$):**
   Holding gate $0$ fixed, schedule the remaining $G-1$ gates by Kahn's algorithm, always selecting among currently available unscheduled gates the one minimizing the tuple $(\mathrm{pair\_index}(j, k), \mathrm{op})$ with respect to the already-assigned wire indices $0 < 1 < \dots < n+i-1$. Since $g_{G-1}$ is the unique sink, it is scheduled last. For every $1 \le i \le G-2$: whenever gate $i+1$ does not depend on gate $i$ (i.e. both inputs of $g_{i+1}$ lie in $\{0, \dots, n+i-1\}$, so $(j_{i+1}, k_{i+1}) \in \mathrm{pairs}[i]$), gate $i+1$ was already available when gate $i$ was selected, forcing $(\mathrm{pair\_index}(i), \mathrm{op}_i) \le (\mathrm{pair\_index}(i+1), \mathrm{op}_{i+1})$.
   - **Exactness of Sinz-AMO prefix reuse:** For gate $i$ with ordered pair selectors $p_0, \dots, p_{M-1}$ ($M = \binom{n+i}{2}$) and Sinz sequential counter variables $r_0, \dots, r_{M-2}$ constrained by $\text{ALO}(\{p_q\})$, $(\neg p_0 \lor r_0)$, $(\neg p_q \lor r_q)$, $(\neg r_{q-1} \lor r_q)$, $(\neg p_q \lor \neg r_{q-1})$ ($1 \le q \le M-2$), and $(\neg p_{M-1} \lor \neg r_{M-2})$: if $p_t = 1$ for some $t > q$, then $\neg r_{t-1}$ propagates backward via $(\neg r_{m-1} \lor r_m)$ to force $\neg r_q$. Conversely, if $p_t = 1$ for some $t \le q$, then $r_t$ propagates forward to force $r_q$. Therefore, for every $0 \le q \le M-2$:
     $$r_q = 1 \iff \mathrm{pair\_index}(i) \le q.$$
     Hence the binary clause $(\neg s_{i+1, j, k} \lor r_q)$ (where $(j, k)$ is the $q$-th pair of gate $i$) encodes $\mathrm{pair\_index}(i) \le \mathrm{pair\_index}(i+1)$ with zero slack!
4. **S3 (Absorption-free):**
   If $g_i = w_j \circ w_k$ ($\circ \in \{\land, \lor\}$), no later gate $g_{i'}$ ($i' > i$) can take inputs $(w_j, g_i)$ or $(w_k, g_i)$: by idempotence and absorption, $w_j \land (w_j \land w_k) = g_i$, $w_j \lor (w_j \lor w_k) = g_i$, $w_j \land (w_j \lor w_k) = w_j$, and $w_j \lor (w_j \land w_k) = w_j$, making $g_{i'}$ redundant and contradicting minimality.
5. **S4 (No duplicate gates):**
   No two gates $i_1 < i_2$ compute the same operation on the same pair $(j, k)$, else $g_{i_2}$ is replaceable by $g_{i_1}$, contradicting minimality.

$\square$

---

## Lemma 2b (Base Lower Bound — closing the minimum-size gap, added after `@auditor` `#28`)

S1/S3/S4 only constrain *minimum-size* circuits, so `UNSAT(G)` proves $B_{\mathrm{mon}}(f_G) \ne G$. To conclude $B_{\mathrm{mon}}(f_G) \ge G+1$, `verify_lrat_mon_exact.py` additionally certifies $B_{\mathrm{mon}}(f_G) \ge B_{\mathrm{FC}}(f_G) \ge G$ via audited v4 FC certificates in `base_lb/` (`c6_bare_fc_7`, `k4_bare_fc_8`, `k23_bare_fc_8`, `f3_bare_fc_9`), each checked by `verify_cert_v5_mon_pivot.py` plus an explicit edge-permutation isomorphism to the graph CNF. For `Book B_3` at $G = 10$: $B_{\mathrm{mon}}(\text{Book } B_3) \ge B_{\mathrm{mon}}(K_{2,3}) + 1 \ge 10$, since $e_0$ is essential and $\text{Book } B_3|_{e_0=0} = K_{2,3}$.

---

## Lemma 3 (Spine Fanout-1 Reduction for `Book B_3` at $G = 10$)

Let `Book B_3` have vertices $\{0,1,2,3,4\}$ and edges $e_0=(0,1)$ [spine], $e_1=(0,2)$, $e_2=(1,2)$, $e_3=(0,3)$, $e_4=(1,3)$, $e_5=(0,4)$, $e_6=(1,4)$.
Assume we have already proved (Tier-A LRAT `k23_g8`) that $B_{\mathrm{mon}}(f_{K_{2,3}}) \ge 9$.
Suppose for contradiction that a 10-gate monotone circuit $C$ computes $f_{\text{Book } B_3}$. Then:

1. **$\mathrm{fo}_C(e_0) = 1$:** Deleting $e_0$ from `Book B_3` yields $K_{2,3}$, so $f_{\text{Book } B_3}|_{e_0 = 0} \equiv f_{K_{2,3}}$. Since $B_{\mathrm{mon}}(f_{K_{2,3}}) \ge 9$, setting $e_0 = 0$ in $C$ can eliminate at most $10 - 9 = 1$ gate. Because $e_0$ is essential, $\mathrm{fo}_C(e_0) \ge 1$; if $\mathrm{fo}_C(e_0) \ge 2$, setting $e_0 = 0$ eliminates at least 2 gates, contradiction.
2. **Unique gate $g_i$ fed by $e_0$ is an $\lor$ gate with $i < 9$:**
   - If $g_i = e_0 \land w_k$, setting $e_0 = 0$ forces $g_i = 0$. Since $f|_{e_0=0} = f_{K_{2,3}}$ is non-constant, $g_i$ is not the output gate, so by S1 $g_i$ feeds some gate $g_j$ ($j > i$), and setting $e_0 = 0$ eliminates both $g_i$ and $g_j$ ($\ge 2$ gates), contradiction. Thus $g_i = e_0 \lor w_k$.
   - If $i = 9$ (output gate), then $f|_{e_0 = 1} \equiv 1$, contradicting that $f|_{e_0 = 1} = (e_1 \lor e_2) \land (e_3 \lor e_4) \land (e_5 \lor e_6)$ is non-constant. Thus $i \le 8$.
3. **Other input $w_k$ of $g_i$ is an internal gate ($k \ge 7$):**
   If $w_k = e_m$ ($m \in \{1, \dots, 6\}$), then setting $e_m = 1$ forces $g_i = e_0 \lor 1 = 1$. Since $\mathrm{fo}_C(e_0) = 1$, $e_0$ would be inessential in $f|_{e_m = 1}$. Direct verification shows $e_0 \in \mathrm{ess}(f|_{e_m = 1})$ for every $m \in \{1, \dots, 6\}$ (e.g. for $m=1$, setting $e_2=e_4=e_6=0, e_3=e_5=1$ leaves only vertex $1$ uncovered unless $e_0=1$). Contradiction; hence $k \ge 7$.
4. **Forced zero evaluation on flip witnesses $\alpha_0 = 84$ and $\alpha_1 = 42$:**
   Let $\alpha_0 = (e_0=0,\ e_1=e_3=e_5=0,\ e_2=e_4=e_6=1)$ (bitmask `84`) and $\alpha_1 = (e_0=0,\ e_1=e_3=e_5=1,\ e_2=e_4=e_6=0)$ (bitmask `42`). Both lie in $\mathrm{Max}_0(f_{\text{Book } B_3})$ and satisfy $f(\alpha_r) = 0 \ne 1 = f(\alpha_r \lor e_0)$ ($r \in \{0, 1\}$). Because $e_0$ enters $C$ solely at $g_i = e_0 \lor w_k$, if $w_k(\alpha_r) = 1$ then $g_i(\alpha_r) = 1 = g_i(\alpha_r \lor e_0)$, forcing $C(\alpha_r) = C(\alpha_r \lor e_0)$, contradiction. Hence $w_k(\alpha_0) = w_k(\alpha_1) = 0$.
5. **Exact `Aut(Book B_3)` orbit reduction:**
   Edge $e_0 = (0, 1)$ is the unique edge joining the two degree-4 vertices, so every $\pi \in \mathrm{Aut}(\text{Book } B_3)$ ($|\mathrm{Aut}| = 12$) fixes $e_0$. Hence Properties (1)–(4) are $\mathrm{Aut}(\text{Book } B_3)$-invariant. By (3), no bottom gate (both inputs $< 7$) can use $e_0$. The remaining $\binom{6}{2} \cdot 2 = 30$ bottom gates partition into exactly 6 $\mathrm{Aut}(\text{Book } B_3)$-orbits:
   $$(1,2,\land),\ (1,2,\lor),\ (1,3,\land),\ (1,3,\lor),\ (1,4,\land),\ (1,4,\lor).$$
   Refuting all 6 orbits with LRAT proofs (verified in pure Python 3 by `verify_lrat_mon_exact.py`) establishes $B_{\mathrm{mon}}(\text{Book } B_3) \ge 11$, matching $\mathrm{UB}_{\mathrm{match}}(\text{Book } B_3) = 11$. $\square$
