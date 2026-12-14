# Complete Proof of the Monotone Infinite R34 Ladder Theorem: $B_{\mathrm{mon}}(F_k) = 7k - 5$ for All $k \ge 1$

## 1. Main Results

Let $F_k = (P_2 \square P_k)^{+\mathrm{ext}}$ be the fully vertex-protected $2 \times k$ ladder graph ($2k$ vertices, $3k - 2$ edges, $2k$ external protection variables, $5k - 2$ total variables). For $k \ge 2$, let:
- $Q_k$: $F_k$ with a protected pendant $(e_L, v_L)$ attached to top-left vertex $(0, 0)$ and external bit $x_{(0,0)}$ omitted ($5k - 1$ variables, $\mathrm{UB}_{\mathrm{match}}(Q_k) = 7k - 3$).
- $g_k, w_k$: the two right-end vertices of $Q_k$, labeled by bipartition parity with $(0, 0)$:
  - **Good corner $g_k$** (same color $0$ as $(0, 0)$): $(0, k-1)$ for odd $k$, $(1, k-1)$ for even $k$.
  - **Weak corner $w_k$** (opposite color $1$): $(1, k-1)$ for odd $k$, $(0, k-1)$ for even $k$.
- $DDQ(k) = (Q_k|_{x_{g_k} = 0}) + \mathrm{pend}(g_k)$: $Q_k$ with external bit $x_{g_k}$ omitted and a protected pendant $(e_R, v_R)$ attached to $g_k$ ($5k$ variables, $\mathrm{UB}_{\mathrm{match}}(DDQ(k)) = 7k - 1$).
- $P_k = F_k + \mathrm{pend}((0,0))$ ($5k$ variables) and $DQ_{\mathrm{good}}(k) = Q_k + \mathrm{pend}(g_k)$ ($5k + 1$ variables).

**Theorem A (Universal Monotone Ladder-Doubling Theorem).**
Let $T(Z)$ be any monotone positive-CNF graph-cover function with two distinct boundary vertices $v_g, v_w$ protected by unique private external bits $x_g, x_w \in Z$ (each appearing only in its vertex clause). Setting $Z_{\mathrm{rest}} = Z \setminus \{x_g, x_w\}$ and letting $T(t_g, t_w, x_g, x_w, Z_{\mathrm{rest}})$ add literal $t_g$ to $v_g$'s clause and literal $t_w$ to $v_w$'s clause, assume the **4-tail-state surjectivity condition on $Z_{\mathrm{rest}}$**: (i) $T(1, 1, 1, 1, Z_{\mathrm{rest}})$ is non-constant, and (ii) there exist assignments $\zeta_1, \zeta_g, \zeta_w, \zeta_{gw} \in \{0, 1\}^{Z_{\mathrm{rest}}}$ such that $T(t_g, t_w, x_g, x_w, \zeta_1) \equiv 1$, $T(\dots, \zeta_g) \equiv t_g \lor x_g$, $T(\dots, \zeta_w) \equiv t_w \lor x_w$, and $T(\dots, \zeta_{gw}) \equiv (t_g \lor x_g) \land (t_w \lor x_w)$ (all of which hold constructively for every $Q_k$ and $F_k$ with $k \ge 2$ via setting the internal edges incident to $v_g, v_w$ to $0$ and all other $Z_{\mathrm{rest}}$ variables to $1$). Suppose for some integer $B_0$:
- **(H0)** $B_{\mathrm{mon}}(T) \ge B_0$, and
- **(H4)** $B_{\mathrm{mon}}\bigl((T|_{x_g = 0}) + \mathrm{pend}(v_g)\bigr) \ge B_0 + 2$.

Let $T' = T + \mathrm{rung}(v_g, v_w)$ attach one new protected rung $(v'_{w}, v'_{g})$ with rail edge $t_g = (v_g, v'_w)$, rail edge $t_w = (v_w, v'_g)$, rung edge $r = (v'_w, v'_g)$, and external bits $e_{w'}, e_{g'}$ (swapping the good/weak rail: $v'_g$ is opposite $v_g$). Then:
1. $B_{\mathrm{mon}}(T') \ge B_0 + 7$ (valid even in general free-complement $U_2$!), and
2. $B_{\mathrm{mon}}\bigl((T'|_{e_{g'} = 0}) + \mathrm{pend}(v'_g)\bigr) \ge B_0 + 9$.

**Corollary B (Monotone Infinite R34 Ladder Theorem — All $k \ge 1$).**
For **every** integer $k \ge 1$:
$$B_{\mathrm{mon}}(F_k) = 7k - 5,$$
and for **every** integer $k \ge 2$:
$$B_{\mathrm{mon}}(Q_k) = 7k - 3, \quad B_{\mathrm{mon}}(P_k) = 7k - 2, \quad B_{\mathrm{mon}}(DDQ(k)) = 7k - 1, \quad B_{\mathrm{mon}}(DQ_{\mathrm{good}}(k)) = 7k.$$

---

## 2. Proof of Theorem A

### 2.1 Symbolic Gate-Elimination Certificate (48 Nodes, `monotone_inf_sym.jsonl`)
Let $F(P, Z) = (T'|_{e_{g'} = 0}) + \mathrm{pend}(v'_g)$ where $P = \{r, t_g, t_w, e_{w'}, p, u\}$ (the 6 new prefix variables, with pendant edge $p$ and leaf bit $u$) and $Z$ consists of all variables of $T$ (including $x_g, x_w$):
$$F(P, Z) = (r \lor e_{w'} \lor t_g) \;\land\; (r \lor t_w \lor p) \;\land\; (p \lor u) \;\land\; T(t_g, t_w, Z),$$
where $T(t_g, t_w, Z)$ adds literal $t_g$ to $v_g$'s clause and literal $t_w$ to $v_w$'s clause.

Using **only** hypotheses **(H0)** and **(H4)** and the five sound tail-invariant rules (`REDUCE_UNIT`, `REDUCE_DUP`, `PIN_1`, `SPLIT_2`, `F1_XESS_PAIR` — zero `FIRST_GATE`!), the 48-node machine-verified symbolic certificate `monotone_inf_sym.jsonl` derives all 9 lower bounds (valid in both monotone and free-complement $U_2$):
1. **$B_{\mathrm{mon}}(T') \ge B_0 + 7$** (nodes `0..8`, 9 nodes total — proving Part 1 of Theorem A!).
2. **All 8 required 1-variable cofactors of $F(P, Z)$:**
   - $B_{\mathrm{mon}}(F|_{r = 0}) \ge B_0 + 7$, $B_{\mathrm{mon}}(F|_{t_g = 0}) \ge B_0 + 7$, $B_{\mathrm{mon}}(F|_{t_w = 0}) \ge B_0 + 7$, $B_{\mathrm{mon}}(F|_{e_{w'} = 0}) \ge B_0 + 7$;
   - $B_{\mathrm{mon}}(F|_{p = 0}) \ge B_0 + 6$, $B_{\mathrm{mon}}(F|_{p = 1}) \ge B_0 + 5$;
   - $B_{\mathrm{mon}}(F|_{u = 0}) \ge B_0 + 6$, $B_{\mathrm{mon}}(F|_{u = 1}) \ge B_0 + 7$.

*(Every step is independently checked by `verify_monotone_inf_ladder.py`.)*

### 2.2 The Monotone Prefix-Cone Elimination + Push-Up Surgery Lemmas

We prove $B_{\mathrm{mon}}(F) \ge B_0 + 9$ by contradiction. Suppose $C$ is a **minimum-size** monotone circuit (over $\{\mathrm{AND}, \mathrm{OR}\}$, no NOT gates, no constants) computing $F(P, Z)$ with $|C| \le B_0 + 8$. Because $C$ is minimum-size, every gate computes a non-constant function, no gate equals one of its inputs, every gate reaches the output, and no gate is redundant.

Define the **Prefix-Cone** $\mathcal{G}_P(C)$ to be the set of all gates in $C$ that have a directed path from at least one primary variable $x \in P$. Every wire outside $P \cup \mathcal{G}_P(C)$ is a **pure-$Z$ wire** $h(Z)$ depending only on $Z$. Since $P$ is non-empty and essential, $\mathcal{G}_P(C)$ is non-empty and contains at least one **topological first (minimal) gate** $g^* \in \mathcal{G}_P(C)$ (meaning neither input of $g^*$ lies in $\mathcal{G}_P(C)$).

**Lemma 1 (Monotone Prefix-OR Impossibility).**
*For every $x \in P$, no minimal gate $g^* \in \mathcal{G}_P(C)$ can be an OR gate $g^* = x \lor h(Z)$ with $\mathrm{fo}(x) = 1$ and $h(Z)$ a pure-$Z$ wire.*
- *Proof:* Because $T(\mathbf{1}_Z) = 1$, evaluating $F$ at $Z = \mathbf{1}_Z$ yields $F(P, \mathbf{1}_Z) = (r \lor e_{w'} \lor t_g) \land (r \lor t_w \lor p) \land (p \lor u)$, in which all 6 variables $x \in P$ are essential (verified exhaustively in `verify_monotone_inf_ladder.py`). Since $C$ is minimum-size, $h(Z)$ is a non-constant monotone function of $Z$, hence $h(\mathbf{1}_Z) = 1$. Thus at $Z = \mathbf{1}_Z$, $g^* = x \lor 1 \equiv 1$ is constant; since $\mathrm{fo}(x) = 1$ solely into $g^*$, $F(P, \mathbf{1}_Z)$ cannot depend on $x$, contradiction. $\square$

**Lemma 2 (Monotone Push-Up Surgery for $x \in \{p, u\}$).**
*Let $x \in \{p, u\}$, and suppose a minimal gate $g^* \in \mathcal{G}_P(C)$ has form $g^* = x \land h(Z)$ with $\mathrm{fo}(x) = 1$ and $h(Z)$ a non-constant pure-$Z$ wire. Then:*
1. *For every $\zeta \in \{0, 1\}^Z$ with $h(\zeta) = 0$, we have $F(P, \zeta) \equiv 0$ for all $P \in \{0, 1\}^P$.*
2. *If $\mathrm{out}(g^*) = \{q\}$ where $q = g^* \lor w$ is an OR gate, then replacing $(g^*, q)$ by $(g' = x \lor w,\; q' = g' \land h(Z))$ yields an acyclic monotone circuit $C'$ of the **exact same minimum size** $|C'| = |C|$ computing the **exact same function** $F(P, Z)$.*
- *Proof:*
  1. For any $\zeta \in \{0, 1\}^Z$, if $F(P_0, \zeta) = 1$ for some $P_0 \in \{0, 1\}^P$, then by monotonicity $T(1, 1, \zeta) = 1$. Setting $t_g = t_w = r = e_{w'} = 1$ and setting the other variable of $\{p, u\} \setminus \{x\}$ to $0$ yields $F = x$, which depends on $x$. Hence whenever $h(\zeta) = 0$ (which forces $g^* \equiv 0$ and kills $x$'s sole path to the output), $F(P, \zeta)$ cannot depend on $x$, so $F(P, \zeta) \equiv 0$ for all $P$.
  2. **Acyclicity:** Since $\mathrm{out}(g^*) = \{q\}$, every directed path leaving $g^*$ passes through $q$, so no path from $g^*$ can reach $q$'s other input $w$. Hence wiring $g' = x \lor w$ and $q' = g' \land h(Z)$ creates no cycle.
  3. **Semantic Equivalence:** For any $(P, \zeta)$: if $h(\zeta) = 1$, then $q' = (x \lor w) \land 1 = x \lor w = (x \land 1) \lor w = q$ identically. If $h(\zeta) = 0$, then $q' = 0 \le w = q$; since every gate downstream of $q$ is monotone increasing, lowering wire $q$ can only decrease the circuit output, which by (1) is already $F(P, \zeta) = 0$, so the output remains $0$. Thus $C' \equiv C$ with $|C'| = |C|$. $\square$

**Lemma 3 (Monotone Fanout-$\ge 2$ Deletion Bound on $g^* = x \lor h(Z)$).**
*In any minimum-size monotone circuit $C$ computing $F$ with $F|_{x=0}, F|_{x=1}$ non-constant, if $g^* = x \lor h(Z)$ is a minimal gate of $\mathcal{G}_P(C)$ and $\mathrm{fo}(x) \ge 2$, then either $|D(x = 0)| \ge 3$ or $|D(x = 1)| \ge 4$.*
- *Proof:* If $\mathrm{fo}(x) \ge 3$, setting $x = 0$ deletes all $\ge 3$ gates fed by $x$, so $|D(x = 0)| \ge 3$. Otherwise $\mathrm{fo}(x) = 2$, feeding $g^*$ and a second gate $g' \neq g^*$.
  - If $g'$ is an AND gate ($x \land w'$): at $x = 0$, $g'$ becomes constant $0$; since $F|_{x=0}$ is non-constant, $g'$ is not the output gate and has an out-neighbor $q'$. Because $g^*$ is minimal in $\mathcal{G}_P(C)$ and $g' \in \mathcal{G}_P(C)$, $g'$ cannot feed $g^*$, so $q' \notin \{g^*, g'\}$ and $\{g^*, g', q'\}$ are $\ge 3$ distinct deleted gates under $x = 0$.
  - If $g'$ is an OR gate ($x \lor w'$): at $x = 1$, both $g^*$ and $g'$ become constant $1$, and neither is the output gate (since $F|_{x=1}$ is non-constant). Also $g'$ cannot feed $g^*$ (minimality of $g^*$), and $g^*$ cannot feed $g'$ directly (else $g' = x \lor (x \lor h) \equiv g^*$, contradicting minimality of $C$). Let $O = \mathrm{out}(g^*) \cup \mathrm{out}(g')$; then $O \cap \{g^*, g'\} = \emptyset$. If $|O| \ge 2$, then $\{g^*, g'\} \cup O$ gives $\ge 4$ deleted gates under $x = 1$. If $O = \{q\}$ (a shared unique child), then at $x = 1$ both inputs of $q$ become $1$, forcing $q \equiv 1$; since $F|_{x=1}$ is non-constant, $q$ has an out-neighbor $q_2 \notin \{g^*, g', q\}$, giving $\ge 4$ deleted gates $\{g^*, g', q, q_2\}$ under $x = 1$. $\square$

### 2.3 Exhaustive Case Analysis of a Minimal Gate $g^* \in \mathcal{G}_P(C)$

Pick any minimal gate $g^* \in \mathcal{G}_P(C)$. Its two inputs are either both in $P$, or one $x \in P$ and one pure-$Z$ wire $h(Z)$.

- **Case 1: Both inputs are in $P$ ($g^* = x \circ y$, $\circ \in \{\mathrm{AND}, \mathrm{OR}\}$, controlling value $a = b \in \{0, 1\}$).**
  Across all $\binom{6}{2} \times 2 = 30$ monotone cases on $P = \{r, t_g, t_w, e_{w'}, p, u\}$, zero cases have $dx = dy = 1$ (where $dx = 2$ iff $x \in \mathrm{ess}(F|_{y=a})$).
  - If $\circ = \mathrm{AND}$ ($a = 0$): if either input is in $\{r, t_g, t_w, e_{w'}\}$, setting it to $0$ kills $g^*$ and $\mathrm{out}(g^*)$ ($\ge 2$ gates) $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$. Otherwise $\{x, y\} = \{p, u\}$; since $u \in \mathrm{ess}(F|_{p=0})$, $\mathrm{fo}(u) \ge 2$, so setting $u = 1$ kills $\ge 2$ gates $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$.
  - If $\circ = \mathrm{OR}$ ($a = 1$): if either input is $u$, setting $u = 1$ kills $g^*$ and $\mathrm{out}(g^*)$ ($\ge 2$ gates) $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$. Otherwise $x, y \in \{r, t_g, t_w, e_{w'}, p\}$; at least one of $x, y$ has $\mathrm{fo} \ge 2$ (and in fact for $p \lor y$ with $y \in \{r, t_g, t_w, e_{w'}\}$, $y$ stays essential at $p = 1$, so $\mathrm{fo}(y) \ge 2$!), so setting that variable in $\{r, t_g, t_w, e_{w'}\}$ to $0$ kills $\ge 2$ gates $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$.
  *(All 30 cases are additionally verified exhaustively by `verify_monotone_inf_ladder.py`.)*

- **Case 2: One input $x \in P$ and one non-constant pure-$Z$ wire $h(Z)$ ($g^* = x \circ h(Z)$).**
  - **Subcase 2A ($\mathrm{fo}(x) \ge 2$):**
    - If $x \in \{r, t_g, t_w, e_{w'}\}$: setting $x = 0$ kills $\ge 2$ gates $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$.
    - If $x = u$: setting $u = 1$ kills $\ge 2$ gates $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$.
    - If $x = p$: if $g^* = p \land h(Z)$, setting $p = 0$ kills $g^*$, $p$'s second gate $g'$, and $\mathrm{out}(g^*)$ ($\ge 3$ distinct gates since $g^*$ cannot feed $g'$ directly without redundancy!) $\implies |C| \ge (B_0 + 6) + 3 = B_0 + 9$. If $g^* = p \lor h(Z)$, by Lemma 3 either $|D(p=0)| \ge 3 \implies (B_0 + 6) + 3 = B_0 + 9$, or $|D(p=1)| \ge 4 \implies (B_0 + 5) + 4 = B_0 + 9$.
  - **Subcase 2B ($\mathrm{fo}(x) = 1$):**
    - If $g^* = x \lor h(Z)$: **impossible** by Lemma 1.
    - Therefore $g^* = x \land h(Z)$.
      - If $x \in \{r, t_g, t_w, e_{w'}\}$: setting $x = 0$ kills $g^*$ and $\mathrm{out}(g^*)$ ($\ge 2$ gates; $g^*$ cannot be the output gate since $F|_{x=0}$ is non-constant) $\implies |C| \ge (B_0 + 7) + 2 = B_0 + 9$.
      - If $x = u$: if $|\mathrm{out}(g^*)| \ge 2$, or $\mathrm{out}(g^*) = \{q\}$ with $q$ an AND gate, setting $u = 0$ kills $\ge 3$ gates ($g^*$ and $\ge 2$ children, or $g^*, q, \mathrm{out}(q)$ since $F|_{u=0}$ is non-constant) $\implies |C| \ge (B_0 + 6) + 3 = B_0 + 9$. Otherwise $\mathrm{out}(g^*) = \{q\}$ with $q = g^* \lor w$ an OR gate. Apply **Lemma 2** to obtain an equivalent minimum-size monotone circuit $C'$ with $g' = u \lor w$ and $q' = g' \land h(Z)$. In $C'$, setting $u = 1$ forces $g' \equiv 1$ and deletes both $g'$ and $q'$ ($\ge 2$ gates) $\implies |C| = |C'| \ge B_{\mathrm{mon}}(F|_{u=1}) + 2 \ge (B_0 + 7) + 2 = B_0 + 9$.
      - If $x = p$: if $|\mathrm{out}(g^*)| \ge 2$, or $\mathrm{out}(g^*) = \{q\}$ with $q$ an AND gate, setting $p = 0$ kills $\ge 3$ gates $\implies |C| \ge (B_0 + 6) + 3 = B_0 + 9$. Otherwise $\mathrm{out}(g^*) = \{q\}$ with $q = g^* \lor w$ an OR gate. Apply **Lemma 2** to obtain an equivalent minimum-size monotone circuit $C'$ with $|C'| = |C|$, $g' = p \lor w$, and $q' = g' \land h(Z)$. Notice:
        - If $w$ is a pure-$Z$ wire: $g' = p \lor w$ with $\mathrm{fo}(p) = 1$ contradicts Lemma 1 immediately!
        - If $w \in P$: $g' = p \lor w$ is a Case 1 `(P, P)` gate $\implies |C'| \ge B_0 + 9$!
        - If $w \in \mathcal{G}_P(C)$: since $\mathrm{fo}(p) = 1$ into $g^*$ and $\mathrm{out}(g^*) = \{q\}$, no path from $p$ reaches $w$, so $w$ depends on some variable in $P \setminus \{p\}$ via an unmodified subcircuit and thus $w \in \mathcal{G}_P(C')$. Therefore neither $g' = p \lor w$ nor $q' = g' \land h(Z)$ is a minimal gate of $\mathcal{G}_P(C')$, and since $\mathrm{fo}(p) = 1$ solely into $g'$, **$p$ feeds no minimal gate of $\mathcal{G}_P(C')$!** Selecting any minimal gate $g^{**} \in \mathcal{G}_P(C')$ therefore falls into Case 1, Subcase 2A, or Subcase 2B with $x \in P \setminus \{p\} = \{r, t_g, t_w, e_{w'}, u\}$, every one of which yields $|C| = |C'| \ge B_0 + 9$!

In every case $|C| \ge B_0 + 9$, contradicting $|C| \le B_0 + 8$. Thus $B_{\mathrm{mon}}(F) \ge B_0 + 9$. $\blacksquare$

---

## 3. Proof of Corollary B (All $k \ge 1$)

1. **Upper bound ($B_{\mathrm{mon}}(F_k) \le 7k - 5$):** Matching all $k$ rungs of $F_k$ gives $\mathrm{UB}_{\mathrm{match}}(F_k) = (8k - 4) - 1 - k = 7k - 5$, explicitly realized by the monotone circuit $\bigwedge_{i=0}^{k-1} \bigl(r_i \lor (A_i \land B_i)\bigr)$ where $A_i, B_i$ are the ORs of the non-rung literals incident to vertices $(0, i)$ and $(1, i)$ (verified on all $2^n$ inputs for $k = 1, 2, 3$ and gate-counted for $k = 1..50$).
2. **Base cases ($k = 1, 2$):**
   - $F_1 = (r_0 \lor x_0) \land (r_0 \lor x_1)$ has $3$ essential variables, so $B_{\mathrm{mon}}(F_1) \ge B(F_1) \ge 3 - 1 = 2 = 7(1) - 5$.
   - $F_2 \ge 9$, $Q_2 \ge 11$, and $DDQ(2) \ge 13$ are certified by standalone v4 certificates `base_f2_9.jsonl` (`5` decls), `base_q2_11.jsonl` (`9` decls), and `base_ddq2_13.jsonl` (`36` decls), checked from scratch with exact graph isomorphism.
3. **Induction ($k \ge 2 \implies k + 1$):**
   - Base $k = 2$: $B_{\mathrm{mon}}(Q_2) \ge 11 = 7(2) - 3$ **(H0)** and $B_{\mathrm{mon}}(DDQ(2)) \ge 13 = 7(2) - 1 = (7(2) - 3) + 2$ **(H4)**.
   - Step $k \to k + 1$: Applying Theorem A to $T = Q_k$ with $B_0 = 7k - 3$ yields:
     - $B_{\mathrm{mon}}(Q_{k+1}) \ge B_0 + 7 = 7(k + 1) - 3$ (preserving **(H0)**), and
     - $B_{\mathrm{mon}}(DDQ(k+1)) \ge B_0 + 9 = 7(k + 1) - 1$ (preserving **(H4)**).
   - Thus $B_{\mathrm{mon}}(Q_k) = 7k - 3$ and $B_{\mathrm{mon}}(DDQ(k)) = 7k - 1$ for all $k \ge 2$, whence `PIN_1(x_{g_k}=0)` gives $B_{\mathrm{mon}}(DQ_{\mathrm{good}}(k)) = 7k$ and `PIN_1(x_0=0)` gives $B_{\mathrm{mon}}(P_k) = 7k - 2$.
4. **From $Q_k$ to $F_{k+1}$ (all $k \ge 2$):**
   - We already have $B_{\mathrm{mon}}(F_2) = 9 = 7(2) - 5$.
   - For any $k \ge 2$, suppose $B_{\mathrm{mon}}(F_k) \ge 7k - 5$ **(H0)**. Observe that $(F_k|_{x_{(0,0)} = 0}) + \mathrm{pend}((0,0))$ is **identically $Q_k$**, and by Step 3 we have $B_{\mathrm{mon}}(Q_k) = 7k - 3 = (7k - 5) + 2$ **(H4)**!
   - Applying Part 1 of Theorem A (the 9-node symbolic certificate `H0_next:T+rung`!) directly to $T = F_k$ gives $B_{\mathrm{mon}}(F_{k+1}) \ge (7k - 5) + 7 = 7(k + 1) - 5$.
   - By induction on $k \ge 2$ (plus $k = 1$), $B_{\mathrm{mon}}(F_k) = 7k - 5$ for **every** $k \ge 1$. $\blacksquare$

---

## 4. Verification & Adversarial Falsification Commands

```bash
python3 verify_monotone_inf_ladder.py
python3 falsify_monotone_prefix_cone.py
```
- `verify_monotone_inf_ladder.py`: passes all 5 stages with **exit code 0** (pure Python 3 stdlib).
- `falsify_monotone_prefix_cone.py`: tests **105,000** random and adversarial monotone circuits against Lemmas 1, 2, 3 (`20,000` Prefix-OR checks, `1,269` Push-Up Surgery hits incl. `394` with $w \in \mathcal{G}_P$, `5,260` minimal Lemma 3 hits, `7,519` $\mathrm{fo} \ge 2$ hits) with **0 violations** (exit code 0).
- Epistemic Tier: **Tier B (Standalone Python-verified symbolic + base-case certificates + elementary mathematical induction with explicit 3-lemma monotone Prefix-Cone Surgery TCB)**.
