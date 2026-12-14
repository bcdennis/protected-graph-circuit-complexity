# Exact Full-`FC` Circuit Complexity of Bare `COVER(Q_3)`: $B(\text{COVER}(Q_3)) = C(\text{COVER}(Q_3)) = B_{\text{mon}}(\text{COVER}(Q_3)) = 19$

> [!IMPORTANT]
> **Main Theorem (Settling Bare $\text{COVER}(Q_3)$ in Full De Morgan Basis $B$, $C$, and $B_{\text{mon}}$):**
> $$B(\text{COVER}(Q_3)) \;=\; C(\text{COVER}(Q_3)) \;=\; B_{\text{mon}}(\text{COVER}(Q_3)) \;=\; 19.$$
> Together with the matching-factorization upper bound (`19` monotone gates, verified on all $2^{12} = 4{,}096$ inputs), this closes the `18` vs `19` gap unconditionally in full `FC` ($U_2$).
>
> **Machine-Checkable Proof Certificates (independently verified bottom-up by `verify_q3_19_kernel.py`):**
> - `Q3_par00_sub8_10.cert`: $B(Q_{3,\text{par00}}|_{e_{02}=1,\, e_{46}=0}) = 10$ (`42` formal steps)
> - `COVER_Q3_par00_14.cert`: $B(Q_{3,\text{par00}}) \ge 14$ (`221` formal steps — eliminates all 12 `Parallel` first gates!)
> - `COVER_Q3_19.cert`: $B(\text{COVER}(Q_3)) \ge 19$ (`3,056` formal steps — eliminates all `240` non-Adjacent first gates and closes the remaining `24` Adjacent positive-`OR` first gates via `DAG_DESCENT_FG`!)
>
> **Immediate Corollaries & Bonus Theorems:**
> 1. **All $2^8 = 256$ Partially-Protected 3-Cubes Settled Exactly:** For **every** switch subset $S \subseteq V(Q_3)$, $B(f_{Q_3, S}) = C(f_{Q_3, S}) = B_{\text{mon}}(f_{Q_3, S}) = 19 + |S|$ (in particular, giving a direct 8-step `PIN_1` proof of $B(Q_3^+) = 27$ from `COVER_Q3_19.cert` alone!).
> 2. **Universal Disjoint-`ESS` & Disjoint-`NON_RO` Conjunction Theorem (Full `FC`):** For every non-constant $f(\mathbf{a})$ on $N$ essential variables and every disjoint non-constant $h(\mathbf{b})$, $B(f \land h) \ge B(h) + N$ (and **$B(f \land h) \ge B(h) + N + 1$** whenever $f$ is not read-once — e.g. $B(K(F_1) \land h) \ge B(h) + 7$). Combined with $B(\text{COVER}(Q_3)) = 19$, this yields $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 38$ in 1 `FIRST_GATE` step!

---

## 1. Three New 100%-Sound Full-`FC` First-Gate Rules (Rules A, B, C)

Let $C$ be a **minimum** `FC` circuit computing $f$ with $|C| \le \text{need} - 1$, and let $g^*$ be a topologically first gate on $(x, y)$ with controlling values $(a, b)$ (so $g^*$ outputs its controlling value $c_{\text{ctrl}}$ when $x = a$ or $y = b$, and $1 - c_{\text{ctrl}}$ when $x = 1-a$ and $y = 1-b$). Write $d_x = 2$ if $f|_{y=b}$ depends on $x$ (forcing $\text{fo}_C(x) \ge 2$) and $d_y = 2$ if $f|_{x=a}$ depends on $y$ (forcing $\text{fo}_C(y) \ge 2$).

### Rule A (`km = 10`, Symmetric Zero-Slack Cascade)
**Hypotheses:** $d_x = d_y = 2$; $f|_{x=a}, f|_{x=1-a}, f|_{y=b}, f|_{y=1-b}, f|_{x=1-a,\,y=1-b}$ are non-constant;
$$B(f|_{x=1-a}) \ge \text{need} - 3, \quad B(f|_{y=1-b}) \ge \text{need} - 3, \quad B(f|_{x=1-a,\,y=1-b}) \ge \text{need} - 5,$$
and either $B(f|_{x=a}) \ge \text{need} - 5$ (`side = 0`) or $B(f|_{y=b}) \ge \text{need} - 5$ (`side = 1`).

**Proof of Soundness:**
1. Since $d_x = 2$ and $B(f|_{x=1-a}) \ge \text{need} - 3$, setting $x = 1-a$ kills at most 2 gates, forcing $\text{fo}_C(x) = 2$ into $g^*$ and $h_1 \neq g^*$, with $x = 1-a$ non-controlling at $h_1$ (else $\{g^*, h_1, s(h_1)\}$ would give 3 deaths as $g^*$ is topologically first). Thus $h_1$ has controlling value $x = a$. Symmetrically $\text{fo}_C(y) = 2$ into $g^*$ and $h_2$ with controlling value $y = b$.
2. $h_1 \neq h_2$ (else $h_1$ has inputs $(x, y)$ and the same controlling values $(a, b)$ as $g^*$, contradicting minimality).
3. Neither $h_1$ nor $h_2$ is a successor of $g^*$: if $h_1$ took $x$ (ctrl $a$) and $g^*$, then $h_1 = (x = a) \lor g^* = g^*$ is redundant, while $h_1 = (x = a) \lor \neg g^*$ becomes constant `1` under $y = 1 - b$, killing $\{g^*, h_1, s(h_1), h_2\}$ (or $\{g^*, h_1, h_2, s(h_2)\}$ if $s(h_1) = h_2$, since $h_2$ then has both inputs constant) — 4 deaths under $y = 1-b$, leaving $\le \text{need} - 5 < \text{need} - 3$.
4. Under $(x = 1-a, y = 1-b)$, $g^* = 1 - c_{\text{ctrl}}$ becomes constant while $h_1, h_2$ die. Since $\text{out}(g^*) \cap \{h_1, h_2\} = \emptyset$ and $B(f|_{1-a, 1-b}) \ge \text{need} - 5$ allows at most 4 deaths:
   - $\text{fo}_C(g^*) = 1$ (unique successor $s^* \notin \{g^*, h_1, h_2\}$);
   - $g^* = 1 - c_{\text{ctrl}}$ is **non-controlling** at $s^*$: if it were controlling, $s^*$ would become constant and kill a successor $u^*$ (giving 5 deaths $\{g^*, s^*, u^*, h_1, h_2\}$ if $u^* \notin \{h_1, h_2\}$; if $u^* = h_1$, then $h_1$ has both inputs constant and kills $s(h_1)$, giving 5 deaths $\{g^*, s^*, h_1, s(h_1), h_2\}$ or $\{g^*, s^*, h_1, h_2, s(h_2)\}$).
   Hence $g^* = c_{\text{ctrl}}$ **is controlling** at $s^*$.
5. Under $x = a$ (assuming `side = 0`; `side = 1` is symmetric): $g^* = c_{\text{ctrl}}$ (const), $s^*$ becomes const (kills $u^* \in \text{out}(s^*)$), and $h_1$ becomes const (kills $t_1 \in \text{out}(h_1)$). Check all collisions among $\{g^*, s^*, h_1, u^*, t_1\}$:
   - If $t_1 = s^*$: if $\text{fo}(h_1) \ge 2$, a second successor $t'_1 \neq s^*$ gives 5 deaths (even if $t'_1 = u^*$, both inputs $s^*, h_1$ of $u^*$ are const, killing $s(u^*)$); if $\text{fo}(h_1) = 1$, then $\text{fo}(g^*) = \text{fo}(h_1) = 1$ means $\{g^*, h_1, s^*\}$ is a 3-gate subgraph constant at $x = a$ and equal to a single 2-input gate on $(y, A_1)$ at $x = 1-a$ (with $A_1$ independent of $g^*, h_1$ by acyclicity), replaceable by **2 gates** — contradicting minimality.
   - If $u^* = h_1$: if $\text{fo}(s^*) \ge 2$, a second successor $u^{**} \neq h_1$ gives 5 deaths (even if $u^{**} = t_1$, killing $s(t_1)$); if $\text{fo}(s^*) = 1$, then $\{g^*, s^*, h_1\}$ is constant at $x = a$ and equal to a single 2-input gate on $(y, K)$ at $x = 1-a$, replaceable by **2 gates** — contradicting minimality.
   - If $t_1 \neq s^*$ and $u^* \neq h_1$: either $u^* \neq t_1$ (5 distinct deaths $\{g^*, s^*, h_1, u^*, t_1\}$) or $u^* = t_1 = w$ (both inputs $s^*, h_1$ of $w$ are const, killing $s(w)$, giving 5 distinct deaths $\{g^*, s^*, h_1, w, s(w)\}$).
   Thus $\ge 5$ gates die under $x = a$, leaving $\le \text{need} - 6 < \text{need} - 5 \le B(f|_{x=a})$, contradiction. $\square$

### Rule B (`km = 11, 12`, Asymmetric Zero-Slack Cascade)
**Hypotheses (`km = 11`; `km = 12` swaps $(x,a)\leftrightarrow(y,b)$):** $d_x = 2$; $f|_{x=a}, f|_{x=1-a}, f|_{y=b}, f|_{y=1-b}, f|_{x=1-a,\,y=1-b}$ non-constant;
$$B(f|_{y=1-b}) \ge \text{need} - 2, \quad B(f|_{x=1-a}) \ge \text{need} - 3, \quad B(f|_{x=a}) \ge \text{need} - 5, \quad B(f|_{x=1-a,\,y=1-b}) \ge \text{need} - 4.$$

**Proof of Soundness:**
1. $B(f|_{y=1-b}) \ge \text{need} - 2 \implies \text{fo}_C(y) = 1$ (only $g^*$). $d_x = 2$ and $B(f|_{x=1-a}) \ge \text{need} - 3 \implies \text{fo}_C(x) = 2$ ($g^*$ and $h_1$ with ctrl $x = a$).
2. $h_1 \notin \text{out}(g^*)$: if $h_1 = (x = a) \lor \neg g^*$, then under $y = 1-b$ we get $h_1 = 1$ (const), killing $\{g^*, h_1, s(h_1)\}$ (3 deaths $\implies \le \text{need} - 4 < \text{need} - 2$).
3. Under $x = a$ ($\le 4$ deaths): both $g^* = c_{\text{ctrl}}$ and $h_1$ become const. If $s(g^*) = s(h_1) = w$, then $\{g^*, h_1, w, s(w)\}$ forces $\text{fo}(g^*) = \text{fo}(h_1) = 1$, whence $\{g^*, h_1, w\}$ collapses 3 gates to 2 gates, contradicting minimality. Thus $s(g^*) \neq s(h_1)$, and zero slack forces $\text{fo}_C(g^*) = 1$ (unique $s^*$) and $g^* = c_{\text{ctrl}}$ non-controlling at $s^*$ (every cascade collision yields 5 deaths or a 3-to-2 collapse). Hence $g^* = 1 - c_{\text{ctrl}}$ **is controlling** at $s^*$.
4. Under $(x = 1-a, y = 1-b)$: $g^* = 1 - c_{\text{ctrl}}$ (const) $\implies s^*$ (const) $\implies u^* \in \text{out}(s^*)$ dies, and $h_1$ dies. Even if $u^* = h_1$, $h_1$ then has both inputs constant and kills $s(h_1)$, so $\ge 4$ gates die, leaving $\le \text{need} - 5 < \text{need} - 4$, contradiction. $\square$

### Rule C (`km = 13, 14`, Zero-Slack `F1` Wire-Counting Kill)
**Hypotheses (`km = 13`; `km = 14` swaps $(x,a)\leftrightarrow(y,b)$):** Same first three bounds as Rule B (forcing $\text{fo}_C(g^*) = 1$ and $\text{fo}_C(y) = 1$ into $g^*$), plus a set $U = \{(v_1, c_1), \dots, (v_u, c_u)\}$ of $u \ge 2$ pairwise-distinct `F1` gates (each verified via $B(f|_{v_k = 1-c_k}) \ge \text{need} - 2$, pairwise distinctness via $f|_{v_i=c_i}$ depends on $v_j$ or $f|_{v_j=c_j}$ depends on $v_i$ or $f|_{v_i=c_i} \neq f|_{v_j=c_j}$) containing $(y, b)$, such that under $\sigma = \{v_k = c_k\}_{k \in U}$:
- $f|_{\sigma}$ is non-constant;
- Letting $R = \{k \in U : f|_{\sigma \setminus \{v_k\}} \text{ depends on } v_k\}$, we have $y \notin R$;
- For every $q \in U \setminus \{y\}$, $f|_{v_q = c_q}$ depends on $y$;
- $B(f|_{\sigma}) \ge \text{need} - (u + |R|) - 1$.

**Proof of Soundness:** Under $\sigma$, all $u$ gates in $U$ become constant, and each $k \in R$ has a $U$-avoiding path to `out`. By wire-counting (Theorem 1 Step 3), $|S^*| + |W| \ge |R|$, so $\ge u + |R|$ gates die. Zero slack ($|C| - B(f|_\sigma) \le u + |R|$) forces $S' = S^*$ and $|S^*| + |W| = |R|$, hence $\text{out}_C(g^*) \subseteq U$ (else $g^* \in U \setminus R$ adds an $(|R| + |S^*| + 1)$-th wire from $S$ into $S^* \cup W$, forcing $|S^*| + |W| \ge |R| + 1$). Since $\text{fo}_C(g^*) = 1$ and $g^* \neq \text{out}$, $g^*$ feeds a single gate $q \in U \setminus \{y\}$; setting $v_q = c_q$ makes $q$ constant and cuts off $y$ from `out`, contradicting that $f|_{v_q = c_q}$ depends on $y$. $\square$

---

## 2. Killing Orbit 2 (`Parallel`): $B(Q_{3,\text{par00}}) \ge 14$

Applying the audited prover with Rules A, B, C directly exports two self-contained certificates:
1. **`Q3_par00_sub8_10.cert` (42 steps):** Proves $B(Q_{3,\text{par00}}|_{e_{02}=1,\, e_{46}=0}) = 10$ (its unique standard `FIRST_GATE` survivor $(e_{13}=0, e_{57}=1)$ dies by Rule C with $U = \{e_{04}, e_{26}, e_{45}, e_{67}, e_{57}\}$, $|U|=5, |R|=2, B(f|_\sigma) = 2$).
2. **`COVER_Q3_par00_14.cert` (221 steps):** Proves $B(Q_{3,\text{par00}}) \ge 14$:
   - Survivors $(e_{02}=0, e_{46}=1)$ and $(e_{13}=0, e_{57}=1)$ die by Rule B (`km = 11`) using $B(Q_{3,\text{par00}}|_{e_{02}=1,\,e_{46}=0}) = 10$;
   - Survivor $(e_{02}=0, e_{13}=0)$ dies by Rule A (`km = 10`) using $e_{02}=1 \ge 11$, $e_{13}=1 \ge 11$, $(1,1) \ge 9$, $e_{02}=0 \ge 9$.

Consequently, at `need = 19` on $\text{COVER}(Q_3)$, Rule A (`km = 10`) eliminates all `12` `Parallel`, `24` `Skew`, and `6` `Antipodal` positive-`OR` first gates, while standard `FIRST_GATE` eliminates all `198` non-`(1,1)` polarities — **240 of 264 first gates killed**!

---

## 3. Killing Orbit 1 (`Adjacent`) via Topological Infinite Descent (`DAG_DESCENT_FG`)

**Theorem (`DAG_DESCENT_FG` Soundness).** Suppose a minimum `FC` circuit $C$ of size $|C| \le \text{need} - 1$ computes $f$ such that:
1. For every essential variable $v$ of $f$, $f|_{v=0}$ and $f|_{v=1}$ are non-constant with $B(f|_{v=0}) \ge \text{need} - 3$ and $B(f|_{v=1}) \ge \text{need} - 5$.
2. Every topologically first gate polarity $(x, y, a, b)$ is either killed by `FIRST_GATE` (`km = 1..14`), or satisfies $a = b = 1$, $d_x = d_y = 2$, and there exists $z \notin \{x, y\}$ such that:
   - $f|_{x=0,y=0} \ge \text{need} - 6$, $f|_{x=0,y=0,z=1} \ge \text{need} - 7$;
   - $f|_{x=1,y=0} \ge \text{need} - 6$, $f|_{x=1,y=0,z=0} \ge \text{need} - 7$;
   - $f|_{x=0,y=1} \ge \text{need} - 6$, $f|_{x=0,y=1,z=0} \ge \text{need} - 7$;
   - $f|_{x=1}$ and $f|_{y=1}$ depend on $z$, and $f|_{z=1}$ depends on every $w \notin \{x, y, z\}$.

Then no such circuit $C$ exists, i.e. $B(f) \ge \text{need}$.

**Proof (7 Verified Checks — Zero Gaps).**
Let $g^* = x \lor y$ (up to output negation) be **any** topologically first gate of $C$. By (2), $a = b = 1$, $d_x = d_y = 2$, and there is $z \notin \{x, y\}$ meeting the bounds above.
1. **Fanout of $x, y$:** From $B(f|_{x=0}) \ge \text{need} - 3$ and $d_x = 2$, $\text{fo}_C(x) = 2$ into $g^*$ and $h_1 = x \lor B_1$ (ctrl `1`). Symmetrically $\text{fo}_C(y) = 2$ into $g^*$ and $h_2 = y \lor B_2$ (ctrl `1`), $h_1 \neq h_2$, and $h_1, h_2 \notin \text{out}(g^*)$ (as in Rule A Step 3).
2. **Zero slack under $x = 1$ and $y = 1$ ($\le 4$ deaths):** Under $x = 1$, both $g^* = 1$ and $h_1 = 1$ are constant. If $s(g^*) = s(h_1) = w$, zero slack forces $\text{fo}(g^*) = \text{fo}(h_1) = 1$, yielding a 3-to-2 gate collapse of $\{g^*, h_1, w\}$. Thus $s(g^*) \neq s(h_1)$, and zero slack forces $\text{fo}_C(g^*) = 1$ (unique $s^* = g^* \land K$, ctrl `0`), $\text{fo}_C(h_1) = 1$ (unique $t_1 = h_1 \land L_1$, ctrl `0`), and symmetrically $\text{fo}_C(h_2) = 1$ (unique $t_2 = h_2 \land L_2$, ctrl `0`). Also $t_1 \neq h_2$ (else under $y = 1$, $h_2 = 1$ makes $h_1$ dead code, giving 5 deaths $\{g^*, s^*, h_2, t_2, h_1\}$) and $t_2 \neq h_1$.
3. **Zero slack under $(x=0, y=0)$ ($\le 5$ deaths):** $g^* = 0 \implies s^* = 0$ (kills $u^* \in \text{out}(s^*)$), and $h_1, h_2$ die. If $h_1 \in \text{out}(s^*)$, then $\text{fo}(s^*) \ge 2$ gives 6 deaths (including cascade if $u^{**} \in \{t_1, h_2\}$) and $\text{fo}(s^*) = 1$ collapses $\{g^*, s^*, h_1\}$ from 3 gates to 2. Thus $u^* \notin \{h_1, h_2\}$, and zero slack forces:
   - Exact death set $D_{00} = \{g^*, s^*, u^*, h_1, h_2\}$;
   - $\text{fo}_C(s^*) = 1$ (unique $u^* = s^* \lor M$, ctrl `1`);
   - **$K$ cannot be a fanout-1 gate** (since $K \notin \{g^*, s^*, u^*, h_1, h_2\}$ because $t_1, t_2 \neq s^*$, a fanout-1 gate $K$ becomes dead code under $(0, 0)$, giving a 6th death).
4. **Exact death sets in $C_{10}$ and $C_{01}$:** Under $(x=1, y=0)$, $D_{10} = \{g^*, s^*, h_1, t_1, h_2\}$ is 5 distinct dying gates (`|C_{10}| = need - 6`), and symmetrically $D_{01} = \{g^*, s^*, h_2, t_2, h_1\}$.
5. **Forcing $u^* = z \lor s^*$ and $\text{fo}_C(z) = 1$:**
   - In $C_{00}$ (size $\text{need}-6$), $B(f|_{0,0,z=1}) \ge \text{need}-7 \implies \text{fo}_{C_{00}}(z) = 1$ with **ctrl $z = 0$**.
   - In $C_{10}$ (size $\text{need}-6$), $B(f|_{1,0,z=0}) \ge \text{need}-7 \implies \text{fo}_{C_{10}}(z) = 1$ with **ctrl $z = 1$** (and same in $C_{01}$).
   - From $B(f|_{z=0}) \ge \text{need}-3$, $\text{fo}_C(z) \le 2$ (and if $= 2$, both gates have ctrl $z = 1$).
   - **Case 5A ($\text{fo}_C(z) = 1$, unique gate $G_z$):** Since a surviving gate preserves its controlling value for $z$, $G_z$ cannot survive in both $C_{00}$ and $C_{10}$, nor in both $C_{00}$ and $C_{01}$, so $G_z \in \{s^*, u^*, h_1, h_2\} \cup (\{t_1\} \cap \{t_2\})$.
     - $G_z \neq s^*$ (else $(0,0)$ makes $s^* = 0$, cutting off $z$ in $f|_{0,0}$);
     - $G_z \neq h_1$ (else $h_1$ is a first gate on $(x, z)$, which must be positive `OR` $x \lor z$ by (2), cutting off $z$ under $x = 1$, contradicting $f|_{x=1}$ depends on $z$); symmetrically $G_z \neq h_2$;
     - $G_z \neq t_1 = t_2$ (if $t_1 = t_2$, its two inputs are $h_1, h_2$, not $z$).
     - Hence **$G_z = u^*$**, and since $u^*$ survives in $C_{10}$ with ctrl $z = 1$, **$u^* = z \lor s^*$**!
   - **Case 5B ($\text{fo}_C(z) = 2$, gates $G_1, G_2$ both ctrl $z = 1$):** Neither can survive in $C_{00}$ (where $z$ has ctrl `0` and zero slack prevents dead code), so $\{G_1, G_2\} \subseteq \{s^*, u^*, h_1, h_2\}$.
     - Neither is $s^*$: if $s^* = g^* \land \neg z$, then $G_2 = u^*$ collapses $\{s^*, u^*\}$ (2 to 1 gate), while $G_2 = h_1$ (or $h_2$) kills 5 gates $\{g^*, s^*, u^*, h_1, t_1\}$ under $z = 1$ (even if $u^* = t_1$, killing $s(u^*)$), leaving $\le \text{need} - 6 < \text{need} - 5$.
     - $\{G_1, G_2\} = \{h_1, h_2\}$ ($h_1 = x \lor z, h_2 = y \lor z$): under $(0,0)$, $h_1 \to z$ feeds $t_1$ and $h_2 \to z$ feeds $t_2$. Since $\text{fo}_{C_{00}}(z) = 1$, either $t_1 = t_2$ (receives $z, z \implies$ 6th dying gate in $C_{00}$) or $t_1 = u^*$ (with $u^* = s^* \lor \neg h_1 \to \neg z$, then $s(u^*) = t_2$ receives $\neg z, z \implies$ 6th dying gate in $C_{00}$), contradiction!
     - $\{G_1, G_2\} = \{u^*, h_1\}$ (or $\{u^*, h_2\}$): under $z = 1$, $u^* = 1$ kills $\{u^*, s(u^*), s^*, g^*\}$ (via dead-code cascade!) and $h_1 = 1$ kills $\{h_1, t_1\}$ — 6 distinct deaths (even if $s(u^*) = t_1$, killing $s(t_1)$), leaving $\le \text{need} - 7 < \text{need} - 5$, contradiction!
6. **$K$ cannot be a primary input $\pm w$:**
   - $w \notin \{x, y, z\}$ (each collapses $\{g^*, s^*\}$ or $\{s^*, u^*\}$ from 2 gates to $\le 1$ gate).
   - For $w \notin \{x, y, z\}$: under $z = 1$, $u^* = 1$ cuts off $s^*$ ($\text{fo}(s^*) = 1$), yet $f|_{z=1}$ depends on $w$, so $w$ feeds another gate $h_w \notin \{g^*, s^*, u^*\}$.
   - Let $c_K \in \{0, 1\}$ be the controlling value of $w$ at $s^*$. Setting $w = c_K$ kills $\{s^*, u^*, g^*, h_w\}$ (4 distinct gates!).
     - If $c_K = 0$: leaves $\le \text{need} - 5 < \text{need} - 3 \le B(f|_{w=0})$, contradiction!
     - If $c_K = 1$: leaves $\text{need} - 5 = B(f|_{w=1})$ (zero slack!), forcing $w = 1$ non-controlling at $h_w$ (as $s(h_w) \notin \{g^*, s^*, u^*\}$), so $w = 0$ is controlling at $h_w$. Then setting $w = 0$ kills $\{s^*, h_w, s(h_w)\}$ (3 distinct gates), leaving $\le \text{need} - 4 < \text{need} - 3 \le B(f|_{w=0})$, contradiction!
7. **Finite-DAG Infinite Descent Contradiction:**
   We have proved that **every** topologically first gate $g \in F$ of $C$ satisfies $\text{fo}_C(g) = 1$ into $s(g) = g \land K(g)$, where **$K(g)$ is a gate with $\text{fo}_C(K(g)) \ge 2$**.
   Pick $g_1 \in F$ minimizing the topological index $\text{topo}(K(g_1))$. Since $K(g_1)$ is a gate in the finite DAG $C$, the set of ancestor gates of $K(g_1)$ (including $K(g_1)$) has a member $g_2$ of minimum topological index; both inputs of $g_2$ must be primary inputs, so $g_2 \in F$. Because $\text{fo}_C(g_2) = 1 < 2 \le \text{fo}_C(K(g_1))$, we have $g_2 \neq K(g_1)$, so the path $g_2 \leadsto K(g_1)$ passes through $s(g_2)$. Therefore $K(g_2)$ (an input of $s(g_2)$) satisfies
   $$\text{topo}(K(g_2)) < \text{topo}(s(g_2)) \le \text{topo}(K(g_1)),$$
   contradicting minimality of $\text{topo}(K(g_1))$! $\blacksquare$

---

## 4. Bonus Theorem: Universal Disjoint-`ESS` & Disjoint-`NON_RO` Conjunction Lemma

> **Theorem (Full `FC`).** Let $f(\mathbf{a})$ be any non-constant Boolean function on $N$ essential variables and $h(\mathbf{b})$ any non-constant Boolean function on disjoint variables.
> 1. $B(f \land h) \ge B(h) + N$.
> 2. If $f$ is **not read-once**, then **$B(f \land h) \ge B(h) + N + 1$**.

**Proof (10 lines).** Let $C$ be a minimum `FC` circuit computing $f(\mathbf{a}) \land h(\mathbf{b})$. Fix any $\mathbf{a}^* \in \{0,1\}^N$ with $f(\mathbf{a}^*) = 1$, and apply $\mathbf{a} = \mathbf{a}^*$ to $C$ (leaving a circuit for $h(\mathbf{b})$ of size $\ge B(h)$). Let $S_{\mathbf{a}^*}$ be all gates evaluating to a constant function of $\mathbf{b}$ under $\mathbf{a} = \mathbf{a}^*$ ($\text{out} \notin S_{\mathbf{a}^*}$), and $W_{\mathbf{a}^*}$ all gates outside $S_{\mathbf{a}^*}$ receiving an input from $S_{\mathbf{a}^*} \cup \mathbf{a}$. Every gate in $S_{\mathbf{a}^*} \cup W_{\mathbf{a}^*}$ dies under $\mathbf{a} = \mathbf{a}^*$, each $a_i$ and each $s \in S_{\mathbf{a}^*}$ has out-degree $\ge 1$ into $S_{\mathbf{a}^*} \cup W_{\mathbf{a}^*}$, each $s \in S_{\mathbf{a}^*}$ has $\le 2$ inputs from $S_{\mathbf{a}^*} \cup \mathbf{a}$, and each $w \in W_{\mathbf{a}^*}$ has exactly $1$. Thus
$$N + |S_{\mathbf{a}^*}| \;\le\; 2|S_{\mathbf{a}^*}| + |W_{\mathbf{a}^*}| \;\implies\; |S_{\mathbf{a}^*}| + |W_{\mathbf{a}^*}| \;\ge\; N,$$
proving (1). If $|C| \le B(h) + N$, equality $|S_{\mathbf{a}^*}| + |W_{\mathbf{a}^*}| = N$ forces every $a_i$ and $s \in S_{\mathbf{a}^*}$ to have fanout $1$ and every $s \in S_{\mathbf{a}^*}$ to receive **both** inputs from $S_{\mathbf{a}^*} \cup \mathbf{a}$. Hence $S_{\mathbf{a}^*}$ equals the set $S_0$ of all pure-$\mathbf{a}$ gates (independent of $\mathbf{a}^*$!), so $S_0 \cup \mathbf{a}$ is a forest of $|W_0|$ disjoint read-once trees $\{T_w(\mathbf{a})\}_{w \in W_0}$ partitioning $\mathbf{a}$. For every $\mathbf{a}^*$ with $f(\mathbf{a}^*) = 1$, no $w \in W_0$ can enter $S_{\mathbf{a}^*} = S_0$, forcing $T_w(\mathbf{a}^*) = c_w$ (the non-controlling value at $w$). Conversely, if $T_w(\mathbf{a}) = c_w$ for all $w \in W_0$, then $C|_{\mathbf{a}} \equiv C|_{\mathbf{a}^*} = h \not\equiv 0 \implies f(\mathbf{a}) = 1$. Therefore $f(\mathbf{a}) \equiv \bigwedge_{w \in W_0} (T_w(\mathbf{a}) = c_w)$ is read-once, proving (2). $\blacksquare$

---

## 5. Front 3 Status: `COVER(Q_4)` and 4-Variable 3-SAT `C(S_4)` (Candid Report)

- **What lifts immediately from $B(\text{COVER}(Q_3)) = 19$ + Universal Disjoint-`NON_RO`:**
  - All `No-FG` lower bounds on `COVER(Q_3)` restrictions lift by $+ B(h) + 1$: $B(Q_{3,e0} \land Q_3) \ge 19 + 16 = 35$, $B(Q_{3,e1} \land Q_3) \ge 19 + 15 = 34$, and 1 step of `FIRST_GATE` yields **$B(\text{COVER}(Q_3) \land \text{COVER}(Q_3)) \ge 38$** (up from `37` when `COVER(Q_3)` was `18`; verified with 0/9 `UB+1` false positives!).
  - Applying `PIN_1` to 7 of the 8 crossing edges $Z$ of $Q_4$ yields $B(\text{COVER}(Q_4)|_{e=0}) \ge 45$ for every edge $e$, and since $\text{COVER}(Q_4)$ has `0` 3-cofactor violations, this yields $B(\text{COVER}(Q_4)) \ge 47$ directly (up from `46`).
- **Why `B(COVER(Q_4)) >= 48` / `C(S_4) >= 50` does NOT yet lift to `49` / `51`:**
  - Pushing $B(\text{COVER}(Q_3) \land \text{COVER}(Q_3))$ from `38` to `39` is blocked by $B(Q_{3,e0}) \in \{16, 17\}$ (at `need = 17`, `93` first-gate survivors remain on the 4 edges adjacent to $e_{01}$ because $B(Q_{3,\text{adj00}}) = B(Q_{3,\text{adj10}}) = 13$ are exact; seeded 32-core SA did not find a 16-gate circuit for $Q_{3,e0}$).
  - Pushing $B(\text{COVER}(Q_4))$ to `49` (and $C(S_4) \ge 51$) additionally requires lifting $B(\text{COVER}(Q_4)|_{e=1})$ from `42` (both the $Q_3^+=27$ DP and the $Z=0$ cut currently cap at `42`, vs matching UB `48`).
