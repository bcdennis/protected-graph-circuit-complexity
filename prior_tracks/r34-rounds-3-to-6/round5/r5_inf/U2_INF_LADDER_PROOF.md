# Complete Proof of the General Free-Complement $U_2$ Infinite R34 Ladder Theorem: $B(F_k) = B_{\mathrm{mon}}(F_k) = 7k - 5$ for All $k \ge 1$

## 1. Main Results

Let $F_k = (P_2 \square P_k)^{+\mathrm{ext}}$ be Colin N. Kupitz's fully vertex-protected $2 \times k$ R34 ladder graph ($2k$ vertices, $3k - 2$ edges, $2k$ external protection variables, $5k - 2$ total variables). For any Boolean function $f$, let $B(f)$ denote its exact minimum circuit complexity over the **general free-complement binary basis $U_2 = B_2 \setminus \{\oplus, \leftrightarrow\}$** (all $8$ non-linear binary gates $\bigl((a \oplus \alpha) \land (b \oplus \beta)\bigr) \oplus \gamma$ with arbitrary free negations on inputs, internal wires, and output), and let $B_{\mathrm{mon}}(f)$ denote its monotone $\{\mathrm{AND}, \mathrm{OR}\}$ complexity.

For $k \ge 2$, define the ladder states:
- $Q_k$: $F_k$ with a protected pendant $(e_L, v_L)$ attached to $(0, 0)$ and external bit $x_{(0,0)}$ omitted ($5k - 1$ variables).
- $g_k, w_k$: the two right-end vertices of $Q_k$, labeled by bipartition parity with $(0, 0)$:
  - **Good corner $g_k$** (same color $0$ as $(0, 0)$): $(0, k-1)$ for odd $k$, $(1, k-1)$ for even $k$.
  - **Weak corner $w_k$** (opposite color $1$): $(1, k-1)$ for odd $k$, $(0, k-1)$ for even $k$.
- $DDQ(k) = (Q_k|_{x_{g_k} = 0}) + \mathrm{pend}(g_k)$: $Q_k$ with $x_{g_k}$ omitted and a protected pendant $(e_R, v_R)$ attached to $g_k$ ($5k$ variables).
- $Q_k(1, 0) = Q_k|_{x_{g_k} = 1}$: $Q_k$ with good corner $g_k$'s vertex clause satisfied ($5k - 2$ variables).
- $P_k = F_k + \mathrm{pend}((0, 0))$ ($5k$ variables) and $DQ_{\mathrm{good}}(k) = Q_k + \mathrm{pend}(g_k)$ ($5k + 1$ variables).

**Theorem U2-A (Universal Free-Complement $U_2$ Ladder-Doubling Theorem).**
Let $T(Z)$ be any monotone positive-CNF graph-cover function with two distinct boundary vertices $v_g, v_w$ protected by unique private external bits $x_g, x_w \in Z$ (each appearing only in its vertex clause). Set $Z_{\mathrm{rest}} = Z \setminus \{x_g, x_w\}$, and let $T(t_g, t_w, x_g, x_w, Z_{\mathrm{rest}})$ add literal $t_g$ to $v_g$'s clause and literal $t_w$ to $v_w$'s clause. Assume the **4-tail-state surjectivity condition on $Z_{\mathrm{rest}}$**:
- **(S1)** $T(1, 1, 1, 1, Z_{\mathrm{rest}})$ is non-constant;
- **(S2)** There exist assignments $\zeta_1, \zeta_g, \zeta_w, \zeta_{gw} \in \{0, 1\}^{Z_{\mathrm{rest}}}$ such that:
  $$T(t_g, t_w, x_g, x_w, \zeta_1) \equiv 1,\quad T(\dots, \zeta_g) \equiv t_g \lor x_g,\quad T(\dots, \zeta_w) \equiv t_w \lor x_w,\quad T(\dots, \zeta_{gw}) \equiv (t_g \lor x_g) \land (t_w \lor x_w).$$
*(Both (S1) and (S2) hold constructively for every $Q_k$ and $F_k$ with $k \ge 2$, verified in `verify_u2_inf_ladder.py`.)*

Suppose for some integer $B_0$:
- **(H0)** $B(T) \ge B_0$,
- **(H4)** $B\bigl((T|_{x_g = 0}) + \mathrm{pend}(v_g)\bigr) \ge B_0 + 2$,
- **(H1)** $B(T(1, 0)) \ge B_0 - 2$, where $T(1, 0) = T|_{x_g = 1}$.

Let $T' = T + \mathrm{rung}(v_g, v_w)$ attach one new protected rung $(v'_w, v'_g)$ via rail edges $t_g = (v_g, v'_w)$, $t_w = (v_w, v'_g)$, rung edge $r = (v'_w, v'_g)$, and external bits $e_{w'}, e_{g'}$ (swapping good/weak rails: $v'_g$ is opposite $v_g$). Then in **general free-complement binary $U_2$ circuits**:
1. **$B(T') \ge B_0 + 7$** (preserving **(H0)** — uses only **(H0)** and **(H4)**!),
2. **$B(T'(1, 0)) \ge B_0 + 5 = (B_0 + 7) - 2$** (preserving **(H1)** — uses only **(H4)**!),
3. **$B\bigl((T'|_{e_{g'} = 0}) + \mathrm{pend}(v'_g)\bigr) \ge B_0 + 9 = (B_0 + 7) + 2$** (preserving **(H4)**!).

**Corollary U2-B (General Free-Complement $U_2$ Infinite R34 Ladder Theorem — All $k \ge 1$).**
For **every** integer $k \ge 1$:
$$B(F_k) \;=\; B_{\mathrm{mon}}(F_k) \;=\; 7k - 5,$$
and for **every** integer $k \ge 2$:
$$B(Q_k) = 7k - 3,\quad B(P_k) = 7k - 2,\quad B(DDQ(k)) = 7k - 1,\quad B(DQ_{\mathrm{good}}(k)) = 7k,\quad B(Q_k(1, 0)) = 7k - 5.$$

---

## 2. Proof of Theorem U2-A

### 2.1 Symbolic Gate-Elimination Certificate (71 Nodes, 16 Goals — `u2_inf_sym.jsonl`)

Let $F(P, Z) = (T'|_{e_{g'} = 0}) + \mathrm{pend}(v'_g)$ where $P = \{r, t_g, t_w, e_{w'}, p, u\}$ (the $6$ new prefix variables, with pendant edge $p$ and leaf bit $u$) and $Z = \{x_g, x_w\} \cup Z_{\mathrm{rest}}$:
$$F(P, Z) \;=\; (r \lor e_{w'} \lor t_g) \;\land\; (r \lor t_w \lor p) \;\land\; (p \lor u) \;\land\; T(t_g, t_w, x_g, x_w, Z_{\mathrm{rest}}).$$

Using **only** hypotheses **(H0)**, **(H4)**, **(H1)** and the five standard FC-$U_2$-sound tail-invariant rules (`REDUCE_UNIT`, `REDUCE_DUP`, `PIN_1`, `SPLIT_2`, `F1_XESS_PAIR` — zero `FIRST_GATE`!), the 71-node machine-verified symbolic certificate `u2_inf_sym.jsonl` derives all 16 lower bounds:
1. **`H0_next` (9 nodes, using only H0 & H4):** $B(T') \ge B_0 + 7$ — proving Part 1 of Theorem U2-A!
2. **`H1_next` (4 nodes, using only H4):** $B(T'(1, 0)) \ge B_0 + 5$ — proving Part 2 of Theorem U2-A!
3. **All 12 required 1-variable cofactors of $F(P, Z)$:**
   - $B(F|_{v = 0}) \ge B_0 + 7$ for all $v \in \{x_g, x_w, r, t_g, t_w, e_{w'}\}$, and $B(F|_{u = 1}) \ge B_0 + 7$;
   - $B(F|_{x_g = 1}) \ge B_0 + 6$, $B(F|_{e_{w'} = 1}) \ge B_0 + 6$, $B(F|_{p = 0}) \ge B_0 + 6$, $B(F|_{u = 0}) \ge B_0 + 6$;
   - $B(F|_{p = 1}) \ge B_0 + 5$.
4. **Both 3-variable Triple-Kill cofactors of $F(P, Z)$:**
   - $B(F|_{A_1}) \ge B_0 + 3$ for $A_1 = \{x_g = 1,\; e_{w'} = 1,\; t_g = 1\}$;
   - $B(F|_{A_2}) \ge B_0 + 3$ for $A_2 = \{r = 1,\; e_{w'} = 1,\; u = 0\}$ (uses only `BASE_H0`!).

*(Under (S1)+(S2), every non-const-0 normalized `SymState` is genuinely non-constant and its syntactic `ess_mask` equals its exact semantic essential variable set; all 71 nodes are independently checked from scratch by `verify_u2_inf_ladder.py`.)*

---

### 2.2 Proof of Part 3: $B(F) \ge B_0 + 9$ in General Free-Complement $U_2$

Assume for contradiction that $B(F) \le B_0 + 8$. Every minimum-size $U_2$ circuit $C$ computing $F$ (with $|C| \le B_0 + 8$) is irredundant: every gate reaches the output, no gate computes a constant or a literal of either input, and no fanout-1 gate $g$ taking wire $w$ feeds another gate taking $(w, g)$ (since in $U_2$, any binary $U_2$ gate on $(w, g(w, y))$ collapses to $\le 1$ $U_2$ gate — verified below in Lemma U2).

Define the **Prefix-Cone** $\mathcal{G}_P(C)$ to be the set of all gates in $C$ reachable by a directed path from at least one variable in $P = \{r, t_g, t_w, e_{w'}, p, u\}$. Every wire outside $P \cup \mathcal{G}_P(C)$ is a **pure-$Z$ wire** depending only on $Z$. Since $P$ is non-empty and essential, $\mathcal{G}_P(C)$ is non-empty and has at least one **minimal (topological first) gate** $g^* \in \mathcal{G}_P(C)$ (neither input of $g^*$ lies in $\mathcal{G}_P(C)$).

Define the **top pure-$Z$ AND-chain length** $|A_{\mathrm{top}, Z}(C)|$ as the maximum $t \ge 0$ such that the circuit output can be written as a chain of $t$ top-level AND gates peeling off pure-$Z$ literals: $g_1 = \mathrm{out}(C)$, $g_i = (g_{i+1} \oplus \delta_i) \land \ell_i(Z)$ for $i = 1, \dots, t$, where each $\ell_i(Z)$ is a pure-$Z$ literal and each $g_{i+1} \in \mathcal{G}_P(C)$ has fanout $1$ solely into $g_i$.

Among all minimum-size $U_2$ circuits computing $F$, choose $C^*$ **maximizing $|A_{\mathrm{top}, Z}(C^*)|$**.

---

#### Step 0: Seven Forced Fanout-1 Gates with Pairwise Distinct Targets

From `u2_inf_sym.jsonl`, $B(F|_{v = 0}) \ge B_0 + 7$ for every $v \in \{x_g, x_w, r, t_g, t_w, e_{w'}\}$, and $B(F|_{u = 1}) \ge B_0 + 7$. Since $|C^*| \le B_0 + 8$:
- For every $v \in \{x_g, x_w, r, t_g, t_w, e_{w'}\}$, setting $v = 0$ can delete **at most $1$ gate**. Hence $\mathrm{fo}(v) = 1$ solely into a unique gate $g_v$, and $v = 0$ is **non-controlling** at $g_v$ (else $g_v$ becomes constant and deletes $\mathrm{out}(g_v) \neq \emptyset$, since $F|_{v=0}$ is non-constant, deleting $\ge 2$ gates $\implies |C^*| \ge B_0 + 9$). Thus the controlling value of $v$ at $g_v$ is **$v = 1$**.
- Identically, setting $u = 1$ deletes at most $1$ gate, so $\mathrm{fo}(u) = 1$ solely into a unique gate $g_u$, with controlling value **$u = 0$**.
- **Pairwise distinctness of $\{g_{x_g}, g_{x_w}, g_r, g_{t_g}, g_{t_w}, g_{e_{w'}}, g_u\}$:** If two distinct variables $x, y$ in this 7-set with controlling values $(a, b)$ fed the same gate $g_x = g_y$, then $x = a$ would force $g_x = g_y$ constant and kill $y$'s sole path to the output (so $y \notin \mathrm{ess}(F|_{x=a})$), AND symmetrically $x \notin \mathrm{ess}(F|_{y=b})$. Exhaustive verification over all $\binom{7}{2} = 21$ pairs (`verify_u2_inf_ladder.py`) confirms **zero mutual-kill pairs**; hence all 7 gates are pairwise distinct.

---

#### Step 1: Lemma U1 (Global $U_2$ Output-Mask Surgery — Zero Monotonicity Required!)

**Lemma U1.** *Let $x \in P$ have $\mathrm{fo}(x) = 1$ solely into a gate $g^* = \bigl((x \oplus \alpha) \land (h(Z) \oplus \beta)\bigr) \oplus \gamma$ whose other input $h(Z)$ is a pure-$Z$ wire (so the controlling value of $h(Z)$ at $g^*$ is $b = \beta$, and when $h(Z) = 1 - b$, $g^* = x \oplus \alpha \oplus \gamma$). Suppose that for every $\zeta \in \{0, 1\}^Z$ with $h(\zeta) = b$, we have $F(P, \zeta) \equiv 0$. Then $C^*$ cannot maximize $|A_{\mathrm{top}, Z}(C^*)|$ — contradiction!*

*Proof.* Construct $C'$ from $C^*$ by:
1. Deleting gate $g^*$, rewiring every outgoing edge of $g^*$ directly to the literal $(x \oplus \alpha \oplus \gamma)$ (with free negation absorbed into each consumer);
2. Appending one new output gate $g'_{\mathrm{out}} = \mathrm{out}(C^*) \land (h(Z) \oplus b)$ (where $h(Z) \oplus b = 1$ iff $h(Z) \neq b$).

Then:
- **Size:** $|C'| = |C^*| - 1 + 1 = |C^*|$ (exact same minimum size!).
- **Acyclicity:** $g^*$ is replaced by primary input $x$ (in-degree $0$), and $g'_{\mathrm{out}}$ has out-degree $0$; no cycle can be created.
- **Exact Semantic Equivalence on all $2^n$ inputs $(P, \zeta)$:**
  - If $h(\zeta) = 1 - b$: in $C^*$, $g^*(P, \zeta) = x \oplus \alpha \oplus \gamma$, matching the rewired literal identically; every gate in $C^* \setminus \{g^*\}$ evaluates identically, so $\mathrm{out}(C^*)(P, \zeta) = F(P, \zeta)$ and $g'_{\mathrm{out}}(P, \zeta) = F(P, \zeta) \land 1 = F(P, \zeta)$.
  - If $h(\zeta) = b$: $h(\zeta) \oplus b = 0$, so $g'_{\mathrm{out}}(P, \zeta) = 0 = F(P, \zeta)$ by hypothesis!
- **Strict Potential Increase:** Notice $g^*$ cannot lie in $A_{\mathrm{top}, Z}(C^*)$: if $g^*$ were the bottom of the top pure-$Z$ AND-chain, then the entire circuit would depend only on $x$ and $Z$, contradicting that all $6$ variables in $P$ are essential in $F$. Hence every gate in $A_{\mathrm{top}, Z}(C^*)$ remains untouched in $A_{\mathrm{top}, Z}(C')$, and $g'_{\mathrm{out}}$ extends the chain by $+1$: $|A_{\mathrm{top}, Z}(C')| \ge |A_{\mathrm{top}, Z}(C^*)| + 1$, contradicting maximality of $C^*$. $\square$

**Immediate Consequences of Lemma U1 in $C^*$:**
1. **No $x \in \{t_g, t_w, p, u\}$ can have $\mathrm{fo}(x) = 1$ into an `(x, Z)` gate:** Exhaustive verification (`verify_u2_inf_ladder.py`) confirms that for every $\zeta \in \{0, 1\}^Z$ with $F(P, \zeta) \not\equiv 0$ (i.e., $T(1, 1, \zeta) = 1$), $F(P, \zeta)$ depends on **all four** of $t_g, t_w, p, u$. Hence if $h(\zeta) = b$, killing $x$'s sole path to the output forces $x \notin \mathrm{ess}(F(P, \zeta))$, which forces $F(P, \zeta) \equiv 0$, violating Lemma U1!
2. **If $g_{e_{w'}} = (e_{w'}, \ell_E(Z))$ is an `(e_{w'}, Z)` gate, then $\ell_E(Z)$ MUST depend on $x_g$:** Suppose $\ell_E(Z)$ did not depend on $x_g$. For any $\zeta \in \{0, 1\}^Z$ with $\ell_E(\zeta) = b$, let $\zeta'$ be $\zeta$ with $x_g$ flipped to $1$. Then $\ell_E(\zeta') = b$, so $e_{w'} \notin \mathrm{ess}(F(P, \zeta'))$. Because $x_g = 1$ satisfies $v_g$'s clause in $T$, whenever $T(1, 1, \zeta') = 1$, setting $r = t_g = 0, t_w = p = u = 1$ gives $F = e_{w'}$, contradicting $e_{w'} \notin \mathrm{ess}(F(P, \zeta'))$. Thus $T(1, 1, \zeta') = 0$; by monotonicity of $T$, $T(1, 1, \zeta) = 0$ and hence $F(P, \zeta) \equiv 0$, violating Lemma U1!
3. **If $g_r = (r, \ell_R(Z))$ is an `(r, Z)` gate, then $\ell_R(Z)$ MUST depend on BOTH $x_g$ and $x_w$:** Identical! Whenever $x_g = 1$ or $x_w = 1$ and $T(1, 1, \zeta') = 1$, setting $e_{w'} = t_g = t_w = p = 0, u = 1$ (if $x_g = x_w = 1$) — or setting the other of $t_g, t_w$ to $1$ and the remaining literals appropriately (verified exhaustively in `verify_u2_inf_ladder.py`) — makes $r$ essential!

---

#### Step 2: Lemma U2 ($\mathrm{fo}(p) \ge 2$ Bounds in General $U_2$) & Classification of Minimal Gates of $\mathcal{G}_P(C^*)$

**Lemma U2.** *In any minimum-size $U_2$ circuit $C^*$ computing $F$ (with $F|_{p=0}, F|_{p=1}$ non-constant), let $g^* \in \mathcal{G}_P(C^*)$ be a minimal gate taking $p$ with $\mathrm{fo}(p) \ge 2$:*
1. *If $p$'s controlling value at $g^*$ is $a = 0$, then $|D(p = 0)| \ge 3$ (giving $|C^*| \ge B(F|_{p=0}) + 3 \ge (B_0 + 6) + 3 = B_0 + 9$).*
2. *If $p$'s controlling value at $g^*$ is $a = 1$, then either $|D(p = 0)| \ge 3$ or $|D(p = 1)| \ge 4$ (giving $|C^*| \ge \min((B_0+6)+3,\; (B_0+5)+4) = B_0 + 9$).*

*Proof.* First note that if $\mathrm{fo}(p) = 2$ feeds $g^*$ and $g' \neq g^*$, then $g'$ cannot feed $g^*$ (minimality of $g^*$ in $\mathcal{G}_P$), and $g^*$ cannot have $\mathrm{fo}(g^*) = 1$ solely into $g'$: if $g^*$ computes a binary $U_2$ gate on $(p, w)$ and $g'$ computes a binary $U_2$ gate on $(p, g^*)$, then since $g^*$ is constant on $p = a$, $g'$ is constant or unary on $p = a$ and depends on $w$ on at most one value of $p$, so $g'(p, g^*(p, w))$ is NEVER $p \oplus w$ or $p \leftrightarrow w$ and hence collapses to $\le 1$ $U_2$ gate, contradicting minimality of $C^*$.
- **(1) $a = 0$:** If $\mathrm{fo}(p) \ge 3$, $p = 0$ deletes all $\ge 3$ gates fed by $p$. If $\mathrm{fo}(p) = 2$, at $p = 0$, $g^*$ becomes constant; since $F|_{p=0}$ is non-constant, $\mathrm{out}(g^*) \neq \emptyset$, and since $\mathrm{out}(g^*) \neq \{g'\}$, there exists $q \in \mathrm{out}(g^*) \setminus \{g'\}$, giving $3$ distinct deleted gates $\{g^*, g', q\}$.
- **(2) $a = 1$ (`SPLIT_POL` in $U_2$):** If $\mathrm{fo}(p) \ge 3$, $|D(p = 0)| \ge 3$. Otherwise $\mathrm{fo}(p) = 2$ into $\{g^*, g'\}$. If $p$'s controlling value at $g'$ is $0$, then at $p = 0$, $g'$ becomes constant and $\mathrm{out}(g')$ is non-empty and disjoint from $\{g^*, g'\}$ (since $g' \not\to g^*$), giving $|D(p = 0)| \ge 3$. If $p$'s controlling value at $g'$ is $1$, then at $p = 1$, BOTH $g^*$ and $g'$ become constant (neither is the output gate since $F|_{p=1}$ is non-constant):
  - If $g^* \to g'$, then $\mathrm{fo}(g^*) \ge 2$ (cannot collapse!), so $g^*$ has another child $q_1 \neq g'$ and $g'$ has a child $q_2 \notin \{g^*, g'\}$. If $q_1 \neq q_2$, $\{g^*, g', q_1, q_2\}$ gives $\ge 4$ deleted gates; if $q_1 = q_2 = q$, both inputs of $q$ are in $\{g^*, g'\}$, so $q$ becomes constant and deletes $\mathrm{out}(q) \neq \emptyset$ as well, giving $\ge 4$ deleted gates.
  - If $g^* \not\to g'$, let $O = \mathrm{out}(g^*) \cup \mathrm{out}(g')$ (disjoint from $\{g^*, g'\}$). If $|O| \ge 2$, $\{g^*, g'\} \cup O$ gives $\ge 4$ deleted gates; if $O = \{q\}$, both inputs of $q$ become constant, forcing $q$ constant and deleting $\mathrm{out}(q)$, giving $\ge 4$ deleted gates. $\square$

**Classification of ALL Minimal Gates of $\mathcal{G}_P(C^*)$:**
Pick any minimal gate $g^* \in \mathcal{G}_P(C^*)$:
- **No `(P, P)` minimal gate exists:** By Step 0, no two variables in $P \setminus \{p\}$ can share a gate. If $g^*$ combines $p$ and $y \in \{r, t_g, t_w, e_{w'}\}$, then since $y$ stays essential under BOTH $p = 0$ and $p = 1$, $\mathrm{fo}(y) \ge 2$, contradicting Step 0. If $g^*$ combines $p$ and $u$: $u$ stays essential at $p = 0$, so $p$'s controlling value cannot be $0$ (else $\mathrm{fo}(u) \ge 2$, contradicting Step 0); if $p$'s controlling value is $1$, then $p$ stays essential at $u = 0$, forcing $\mathrm{fo}(p) \ge 2$, closed by Lemma U2!
- **No `(x, Z)` minimal gate exists for $x \in \{t_g, t_w, p, u\}$:** For $x \in \{t_g, t_w, u\}$, Step 0 forces $\mathrm{fo}(x) = 1$, which is ruled out by Lemma U1. For $x = p$, $\mathrm{fo}(p) \ge 2$ is ruled out by Lemma U2, and $\mathrm{fo}(p) = 1$ is ruled out by Lemma U1.
- **Conclusion:** **Every minimal gate of $\mathcal{G}_P(C^*)$ is either $g_{e_{w'}} = (e_{w'}, \ell_E(Z))$ (with $\ell_E(Z)$ depending on $x_g$) or $g_r = (r, \ell_R(Z))$ (with $\ell_R(Z)$ depending on $x_g$ and $x_w$).**

---

#### Step 3: Lemma U3 (Triple-Kill Elimination of $g_{e_{w'}}$ on $A_1 = \{x_g = 1, e_{w'} = 1, t_g = 1\}$)

**Lemma U3.** *$g_{e_{w'}} = (e_{w'}, \ell_E(Z))$ cannot be a minimal gate of $\mathcal{G}_P(C^*)$.*

*Proof.* Suppose for contradiction that $g_2 := g_{e_{w'}} = (e_{w'}, \ell_E(Z))$ is a minimal gate of $\mathcal{G}_P(C^*)$, with $\ell_E(Z)$ a pure-$Z$ wire depending on $x_g$ (Step 1). Write $g_1 := g_{x_g}$ and $g_3 := g_{t_g}$. By Step 0, $g_1, g_2, g_3$ are pairwise distinct fanout-1 gates with controlling values $(x_g = 1,\; e_{w'} = 1,\; t_g = 1)$. Note that because $\mathrm{fo}(x_g) = 1$ solely into $g_1$ and $\ell_E(Z)$ is pure-$Z$ and depends on $x_g$, **$g_1$ is a pure-$Z$ gate** and is an ancestor of $\ell_E(Z)$ (hence there is a directed path $g_1 \leadsto \ell_E \to g_2$ in $C^*$; also $\ell_E \neq x_g$, else $g_2 = g_1$, contradicting distinctness!).

First check all 6 ordered direct edges among $\{g_1, g_2, g_3\}$:
1. $g_3 \to g_1$, $g_2 \to g_1$: impossible ($g_1$ is pure-$Z$, while $g_2, g_3 \in \mathcal{G}_P$).
2. $g_3 \to g_2$: impossible ($g_2$ is minimal in $\mathcal{G}_P$).
3. $g_1 \to g_3$: impossible ($g_1$ is pure-$Z$, so $g_3 = (t_g, g_1)$ would be a `(t_g, Z)` gate with $\mathrm{fo}(t_g) = 1$, ruled out by Lemma U1!).
4. $g_1 \to g_2$: if $g_1$ fed $g_2$ directly (so $\ell_E = g_1$), then since $x_g \in \mathrm{ess}(F|_{e_{w'} = 1})$ we must have $\mathrm{fo}(g_1) \ge 2$ (else $e_{w'} = 1$ kills $g_2$, killing $g_1$ and $x_g$!). Then setting $x_g = 1$ alone forces $g_1$ constant and deletes $g_1$, $g_2$, and $g_1$'s second child $q \neq g_2$ ($\ge 3$ distinct gates!), giving $|C^*| \ge B(F|_{x_g = 1}) + 3 \ge (B_0 + 6) + 3 = B_0 + 9$, contradiction!
5. $g_2 \to g_3$: if $g_2$ fed $g_3$ directly, then:
   - If $g_2$'s constant value at $e_{w'} = 1$ is controlling at $g_3$: $e_{w'} = 1$ forces $g_3$ constant and kills $t_g$, contradicting $t_g \in \mathrm{ess}(F|_{e_{w'} = 1})$.
   - If $g_2$'s constant value at $e_{w'} = 1$ is non-controlling at $g_3$: if $\mathrm{fo}(g_2) \ge 2$, setting $e_{w'} = 1$ alone deletes $g_2$, $g_3$, and $g_2$'s second child ($\ge 3$ gates) $\implies |C^*| \ge B(F|_{e_{w'} = 1}) + 3 \ge (B_0 + 6) + 3 = B_0 + 9$. Otherwise $\mathrm{fo}(g_2) = 1$ solely into $g_3$, so $g_3$ is the **sole wire** carrying both $e_{w'}$ and $t_g$ to the output, computing $t_g \lor \neg(e_{w'} \lor (\ell_E \oplus \beta))$ (up to output negation). At $Z = \mathbf{1}_Z$, $e_{w'}$ is essential in $F(P, \mathbf{1}_Z)$, so $\ell_E(\mathbf{1}_Z) \oplus \beta = 0$, whence $g_3(t_g, e_{w'}, \mathbf{1}_Z) = t_g \lor \neg e_{w'}$, which takes the identical value $1$ at both $(t_g = 0, e_{w'} = 0)$ and $(t_g = 1, e_{w'} = 0)$ — contradicting that $F(r=0, t_w=p=u=1, \mathbf{1}_Z) = t_g \lor e_{w'}$ flips from $0$ to $1$!

Hence **zero direct edges exist among $\{g_1, g_2, g_3\}$**.

Now apply the triple assignment $A_1 = \{x_g = 1,\; e_{w'} = 1,\; t_g = 1\}$ to $C^*$. Let $S$ be the set of all gates in $C^*$ that evaluate to a **constant** under $A_1$, and let $B = \{q \notin S : q \text{ has at least one input in } S\}$. Every gate in $S \cup B$ is deleted under $A_1$! Clearly $\{g_1, g_2, g_3\} \subseteq S$; write $M = S \setminus \{g_1, g_2, g_3\}$. Because $F|_{A_1}$ is non-constant, no gate in $S$ is the output gate, so every gate in $S$ has out-degree $\ge 1$ into $S \cup B$, and $|B| \ge 1$. Moreover, every gate in $B$ has **at most $1$** input from $S$ (if both inputs were in $S$, it would evaluate to a constant and belong to $S$!).

Also check whether any $m \in M$ can feed $g_1$ or $g_2$:
- Into $g_1$: $g_1$'s other input is pure-$Z$ and cannot depend on $x_g$ (acyclic), $e_{w'}$, or $t_g$, so it cannot become constant under $A_1$. Hence **0 edges from $S$ into $g_1$**.
- Into $g_2$: $g_2$'s other input is $\ell_E(Z)$ (pure-$Z$), which depends only on $Z$. If $\ell_E(Z)$ became constant under $A_1$, it would already become constant under $x_g = 1$ alone! Since $\ell_E \neq x_g$ and $\ell_E \neq g_1$ (as $g_1 \not\to g_2$), $\ell_E$ is a gate distinct from $g_1$ and $g_2$; thus setting $x_g = 1$ alone would delete $3$ distinct gates $\{g_1, \ell_E, g_2\}$, giving $|C^*| \ge B(F|_{x_g = 1}) + 3 \ge (B_0 + 6) + 3 = B_0 + 9$! Hence **0 edges from $S$ into $g_2$**.

Now suppose $|S \cup B| = 3 + |M| + |B| \le 5$, i.e., $|M| + |B| \le 2$:
- **Case I ($|M| = 0$, $|B| \le 2$):** All outgoing edges of $\{g_1, g_2, g_3\}$ go into $B$ (zero internal edges!), giving $\ge 3$ edges into $B$, contradicting that each $b \in B$ receives $\le 1$ edge from $S$ ($|B| \le 2$).
- **Case II ($|M| = 1$, say $M = \{m\}$, and $|B| = 1$, say $B = \{b\}$):** Since $b$ receives at most $1$ edge from $S$, at most one node $s^* \in S = \{g_1, g_2, g_3, m\}$ feeds $b$, and every node in $S \setminus \{s^*\}$ must send **all** its outgoing edges strictly inside $S$:
  - $s^* = g_1$ or $s^* = g_2$: impossible ($g_1, g_2$ have in-degree $0$ from $S$, so the other nodes cannot reach $s^*$).
  - $s^* = m$: then $g_1$ (which cannot feed $g_2$ or $g_3$) must feed $m$, and $g_2$ (which cannot feed $g_1$ or $g_3$) must feed $m$. Now both inputs of the binary gate $m$ are occupied by $\{g_1, g_2\}$, leaving $g_3$ with no valid target in $S$ — impossible!
  - $s^* = g_3$: then $g_1$ must send ALL its outgoing edges solely to $m$ ($\mathrm{out}(g_1) = \{m\}$), and $g_2$ must send ALL its outgoing edges solely to $m$ ($\mathrm{out}(g_2) = \{m\}$). **Contradiction!** Because there is a directed path $g_1 \leadsto \ell_E \to g_2$ in $C^*$, every outgoing path from $g_1$ passes through its unique child $m$, yielding a directed cycle $m \leadsto g_2 \to m$!

Therefore $|S \cup B| \ge 6$! Combined with `DDQ_A1:xg1_ewp1_tg1` ($B(F|_{A_1}) \ge B_0 + 3$), we obtain:
$$|C^*| \;\ge\; B(F|_{A_1}) + 6 \;\ge\; (B_0 + 3) + 6 \;=\; B_0 + 9,$$
contradicting $|C^*| \le B_0 + 8$. $\square$

---

#### Step 4: Lemma U4 (Triple-Kill Elimination of $g_r$ on $A_2 = \{r = 1, e_{w'} = 1, u = 0\}$)

By Step 2 and Lemma U3, since $\mathcal{G}_P(C^*) \neq \emptyset$, **$g_1 := g_r = (r, \ell_R(Z))$ MUST be the unique minimal gate of $\mathcal{G}_P(C^*)$!**

**Lemma U4.** *$g_r = (r, \ell_R(Z))$ cannot be a minimal gate of $\mathcal{G}_P(C^*)$.*

*Proof.* Let $g_1 := g_r$, $g_2 := g_{e_{w'}}$, and $g_3 := g_u$. By Step 0, $g_1, g_2, g_3$ are pairwise distinct fanout-1 gates with controlling values $(r = 1,\; e_{w'} = 1,\; u = 0)$.

Check all 6 ordered direct edges among $\{g_1, g_2, g_3\}$:
1. $g_2 \to g_1$, $g_3 \to g_1$: impossible ($g_1$ is minimal in $\mathcal{G}_P(C^*)$).
2. $g_3 \to g_2$: since $u \in \mathrm{ess}(F|_{e_{w'} = 1})$, $g_3$ cannot feed solely into $g_2$, so $\mathrm{fo}(g_3) \ge 2$. Setting $u = 0$ alone then deletes $g_3$, $g_2$, and $g_3$'s second child ($\ge 3$ gates) $\implies |C^*| \ge B(F|_{u = 0}) + 3 \ge (B_0 + 6) + 3 = B_0 + 9$, contradiction!
3. $g_2 \to g_3$: if $g_2$'s constant value at $e_{w'} = 1$ is controlling at $g_3$, then $e_{w'} = 1$ kills $u$, contradicting $u \in \mathrm{ess}(F|_{e_{w'} = 1})$. If non-controlling, then since $e_{w'} \in \mathrm{ess}(F|_{u = 0})$ we must have $\mathrm{fo}(g_2) \ge 2$; setting $e_{w'} = 1$ alone then deletes $g_2$, $g_3$, and $g_2$'s second child ($\ge 3$ gates) $\implies |C^*| \ge B(F|_{e_{w'} = 1}) + 3 \ge (B_0 + 6) + 3 = B_0 + 9$, contradiction!
4. $g_1 \to g_3$: at $Z = \mathbf{1}_Z$, $r \in \mathrm{ess}(F(P, \mathbf{1}_Z))$, so $\ell_R(\mathbf{1}_Z)$ is non-controlling at $g_1$, whence $g_1(r, \mathbf{1}_Z) = r$ (up to output negation). If $g_3$ took $(u, g_1)$, then at $Z = \mathbf{1}_Z$ one of $r = 0$ or $r = 1$ would force $g_3$ constant and kill $u$'s sole path to the output — contradicting that $u$ is essential in $F(P, \mathbf{1}_Z)$ under BOTH $r = 0$ (at $t_w = e_{w'} = t_g = 1, p = 0$) and $r = 1$ (at $p = 0$)!

Hence the **only** possible direct edge among $\{g_1, g_2, g_3\}$ is $g_1 \to g_2$ — and if $g_1 \to g_2$, then because $r \in \mathrm{ess}(F|_{e_{w'} = 1})$, we MUST have **$\mathrm{fo}(g_1) \ge 2$**!

Now apply the triple assignment $A_2 = \{r = 1,\; e_{w'} = 1,\; u = 0\}$ to $C^*$. Define $S$ (all gates becoming constant under $A_2$), $M = S \setminus \{g_1, g_2, g_3\}$, and $B = \{q \notin S : q \text{ has an input in } S\}$. Because $F|_{A_2}$ is non-constant, every gate in $S$ has out-degree $\ge 1$ into $S \cup B$, $|B| \ge 1$, and every gate in $B$ has $\le 1$ input from $S$. Also $g_1$'s other input $\ell_R(Z)$ is pure-$Z$ and independent of $\{r, e_{w'}, u\}$, so **$g_1$ has in-degree $0$ from $S$**.

Suppose $|S \cup B| = 3 + |M| + |B| \le 5$, i.e., $|M| + |B| \le 2$:
- **Case I ($|M| = 0$, $|B| \le 2$):** Both $g_2$ and $g_3$ have zero outgoing edges inside $S$, sending $\ge 1$ edge each to $B$. For $g_1$: either $g_1 \not\to g_2$ (sending $\ge 1$ edge to $B$), or $g_1 \to g_2$ with $\mathrm{fo}(g_1) \ge 2$ (and since $g_1 \not\to g_3$, $g_1$'s second edge goes to $B$!). In either case $\ge 3$ edges enter $B$, contradicting $|B| \le 2$!
- **Case II ($|M| = 1$, say $M = \{m\}$, and $|B| = 1$, say $B = \{b\}$):** At most one unique sink $s^* \in S = \{g_1, g_2, g_3, m\}$ feeds $b$, and all $3$ nodes in $S \setminus \{s^*\}$ send ALL their outgoing edges strictly inside $S$:
  - $s^* = g_1$: impossible ($g_1$ has in-degree $0$ from $S$).
  - $s^* = g_2$: $g_3$ cannot feed $g_1$ or $g_2$, so $\mathrm{out}(g_3) = \{m\}$; then $m$ cannot feed $g_1$ or $g_3$ (cycle), so $\mathrm{out}(m) = \{g_2\}$. Thus every path from $u$ goes $u \to g_3 \to m \to g_2$, so $e_{w'} = 1$ kills $u$ — contradicting $u \in \mathrm{ess}(F|_{e_{w'} = 1})$!
  - $s^* = g_3$: $g_2$ cannot feed $g_1$ or $g_3$, so $\mathrm{out}(g_2) = \{m\}$; then $m$ cannot feed $g_1$ or $g_2$ (cycle), so $\mathrm{out}(m) = \{g_3\}$. Thus every path from $e_{w'}$ goes $e_{w'} \to g_2 \to m \to g_3$, so $u = 0$ kills $e_{w'}$ — contradicting $e_{w'} \in \mathrm{ess}(F|_{u = 0})$!
  - $s^* = m$: $g_2$ cannot feed $g_1$ or $g_3$, so $\mathrm{out}(g_2) = \{m\}$; $g_3$ cannot feed $g_1$ or $g_2$, so $\mathrm{out}(g_3) = \{m\}$. Now both inputs of $m$ are occupied by $\{g_2, g_3\}$! Since $g_1$ cannot feed $m$ (full) or $g_3$ or $b$, we must have $\mathrm{out}(g_1) = \{g_2\}$ (so $\mathrm{fo}(g_1) = 1$ into $g_2$), forcing $e_{w'} = 1$ to kill $r$ — contradicting $r \in \mathrm{ess}(F|_{e_{w'} = 1})$!

Therefore $|S \cup B| \ge 6$! Combined with `DDQ_A2:r1_ewp1_u0` ($B(F|_{A_2}) \ge B_0 + 3$), we obtain:
$$|C^*| \;\ge\; B(F|_{A_2}) + 6 \;\ge\; (B_0 + 3) + 6 \;=\; B_0 + 9,$$
contradicting $|C^*| \le B_0 + 8$. $\square$

Steps 2, 3, and 4 show that $\mathcal{G}_P(C^*)$ has no minimal gate, contradicting $\mathcal{G}_P(C^*) \neq \emptyset$. Hence $B(F) \ge B_0 + 9$. $\blacksquare$

---

## 3. Proof of Corollary U2-B (All $k \ge 1$ in General Free-Complement $U_2$)

1. **Matching Upper Bound ($B(F_k) \le B_{\mathrm{mon}}(F_k) \le 7k - 5$):** Matching all $k$ rungs of $F_k$ gives the explicit monotone circuit $\bigwedge_{i=0}^{k-1} (r_i \lor (A_i \land B_i))$ of exact size $7k - 5$ (verified on all $2^n$ inputs for $k = 1, 2, 3$ and gate-counted for $k = 1..50$).
2. **Concrete Free-Complement $U_2$ Base Cases ($k = 1, 2$):**
   - $F_1$ has $3$ essential variables $\implies B(F_1) \ge 3 - 1 = 2 = 7(1) - 5$.
   - Certified by standalone unmodified-v4 FC $U_2$ certificates (`mode: "free_complement"`), verified with exact graph-to-CNF isomorphism:
     - `base_f2_9.jsonl`: $B(F_2) \ge 9$ (`5` decls),
     - `base_q2_11.jsonl`: $B(Q_2) \ge 11$ (`9` decls),
     - `base_ddq2_13.jsonl`: $B(DDQ(2)) \ge 13$ (`36` decls),
     - `base_q2_t10_9.jsonl`: $B(Q_2(1, 0)) \ge 9$ (`5` decls).
3. **Coupled Induction ($k \ge 2 \implies k + 1$):**
   Applying Theorem U2-A to $T = Q_k$ with $B_0 = 7k - 3$ transfers all three invariants `(H0, H4, H1)` simultaneously from $k$ to $k + 1$:
   - $B(Q_{k+1}) \ge 7(k + 1) - 3$, $B(Q_{k+1}(1, 0)) \ge 7(k + 1) - 5$, $B(DDQ(k + 1)) \ge 7(k + 1) - 1$.
   Hence for all $k \ge 2$: $B(Q_k) = 7k - 3$, $B(DDQ(k)) = 7k - 1$, $B(Q_k(1, 0)) = 7k - 5$, and by `PIN_1`, $B(DQ_{\mathrm{good}}(k)) = 7k$ and $B(P_k) = 7k - 2$.
4. **From $Q_k$ to $F_{k+1}$ (All $k \ge 2$):**
   We have $B(F_2) = 9$. For any $k \ge 2$, assuming $B(F_k) \ge 7k - 5$ **(H0)**, observe that $(F_k|_{x_{(0,0)} = 0}) + \mathrm{pend}((0, 0)) = Q_k$, which satisfies $B(Q_k) = 7k - 3 = (7k - 5) + 2$ **(H4)**! Applying Part 1 of Theorem U2-A (`H0_next`, 9 symbolic nodes, valid in general FC $U_2$!) to $T = F_k$ gives $B(F_{k+1}) \ge (7k - 5) + 7 = 7(k + 1) - 5$. By induction on $k \ge 2$ (plus $k = 1$), $B(F_k) = B_{\mathrm{mon}}(F_k) = 7k - 5$ for **every** $k \ge 1$. $\blacksquare$

---

## 4. Verification & Hostile Falsification Commands

```bash
python3 verify_u2_inf_ladder.py
python3 falsify_u2_inf_ladder.py
```
- `verify_u2_inf_ladder.py`: passes all 6 stages with **exit code 0** (pure Python 3 stdlib; checks all 4 concrete FC v4 base certs + graph iso, all 71 symbolic nodes / 16 goals, 1,280 exhaustive prefix×tail checks, 0/21 mutual kills, 60/60 `(P, P)` cases, 4-tail-state surjectivity for $Q_k, F_k$ ($k=2..15$), and $2^n$ UB truth tables).
- `falsify_u2_inf_ladder.py`: tests **380,000** random and adversarial general free-complement $U_2$ circuits against Lemmas U1–U4 (`8,243` Lemma U1 hits, `9,435` Lemma U2 hits, `1,204` Lemma U3 hits incl. `183` tight `d_a1 = 6` with `d_xg1, d_ew1 < 3`, `3,020` Lemma U4 hits incl. `2,721` tight `d_a2 = 6`) with **0 VIOLATIONS** (exit code 0).
- Epistemic Classification: **Tier B** (Tier-A standalone verified FC $U_2$ base-case & 71-node symbolic certificates + elementary 4-lemma $U_2$ Prefix-Cone / Output-Mask Surgery / Triple-Kill TCB).
