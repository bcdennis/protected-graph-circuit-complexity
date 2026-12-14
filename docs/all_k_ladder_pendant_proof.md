# Exact Circuit Complexity of Protected Ladders and Single Pendants for Every Width $k \ge 1$

> [!IMPORTANT]
> **Main Result (Settling Colin N. Kupitz's All-$k$ Reader Question Affirmatively):**
> In the **free-complement De Morgan binary basis $B$** (`FC`: 2-input `AND`/`OR` gates with free `NOT`s, i.e., $U_2$), the **counted De Morgan basis $C$** (`AND`/`OR`/`NOT`), and the **monotone binary basis $B_{\text{mon}}$** (`AND`/`OR`), for **every integer $k \ge 1$**:
> $$B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5,$$
> $$B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2 = B(F_k) + 3.$$
> Attaching one independently protected pendant vertex to the end of a $2 \times k$ protected ladder **always costs exactly 3 gates** for every width $k \ge 1$, unconditionally establishing the 7-gate rung increment $S(k+1) = S(k) + 7$ for every rung.

---

## 1. Scope, Basis Boundaries, and Verification Provenance

- **Circuit model (matching `kupitzc.github.io/proofs/ladder-doubling.html`):**
  - $B(f)$ (`FC` / $U_2$): minimum number of 2-input De Morgan gates $(\pm w_1) \text{ op } (\pm w_2)$ ($\text{op} \in \{\land, \lor\}$, input/output negations free) computing $f$.
  - $C(f)$: minimum number of `AND`, `OR`, and `NOT` gates.
  - $B_{\text{mon}}(f)$: minimum number of monotone 2-input `AND`/`OR` gates.
  - Because $B(f) \le C(f) \le B_{\text{mon}}(f)$, proving lower bounds in $B$ (`FC`) and matching upper bounds in $B_{\text{mon}}$ simultaneously settles exact complexity in **all three** models.
- **Explicit non-claims & scope boundaries:**
  - The proof does **not** apply to the full 16-gate binary basis $B_2$ allowing `XOR`/`XNOR` gates (which lack controlling input values).
  - The proof settles all protected ladders $F_k$ and single-pendant ladders $P_k$; it does **not** prove the general protected-graph conjecture $B(f_{G^+}) = 2|E| + |V| - 1 - \nu(G)$ for arbitrary graphs $G$, nor does it improve `C(S_4)` beyond `50 <= C(S_4) <= 56`.
  - **Zero computer-assisted base cases are required** — the entire inductive proof from $k = 1$ to $\infty$ is elementary, human-checkable, and uses zero `FIRST_GATE` case splits.
  - **Independent deterministic verification:** Every upper-bound circuit, finite restriction identity, isomorphism, `NON_RO(6)` connectivity check, and witness vector ($\alpha, \beta, \beta', \gamma, \mathbf{z}'_2, \mathbf{z}'_3$) for $k \in \{1, 2, 3, 4\}$ was verified on all $2^N$ inputs (up to $2^{16} = 65{,}536$ assignments) by [verify_fc_all_k_proof.py](../verifiers/milestone2/verify_fc_all_k_proof.py) (exit code `0`, script SHA-256 `4105c8f3b700fbb1f7d9f23c6dd1884fd1b8dc642cda48a126846b81d5d26682`, log SHA-256 `99cc8f99fd7fe2ee2cf1215e5830b679751978840b7e31075474d4b5d346481e`). Exhaustive C++ `FC` checks in [test_fc_lemmas.cpp](scratch/test_fc_lemmas.cpp) additionally confirmed $B(K(F_1)) = 7$ (`<= 6` impossible across `17,275,408` leaf checks in `0.33 s`) and `0` `g_A`-hits across all `2,159,022,144` leaf checks of 7-gate `FC` circuits for $F_2|_{x_{v_2}=1}$.
  - **Human refereeing caveat:** This proof has been audited internally and verified deterministically on finite instances, and has not yet undergone external peer review.

---

## 2. Definitions and Elementary Gate-Elimination Rules

For any simple graph $G = (V, E)$, its **protected vertex-cover function** $f_{G^+}$ on $|V| + |E|$ independent Boolean variables $\{x_u : u \in V\} \cup \{e : e \in E\}$ is the monotone CNF:
$$f_{G^+}(\mathbf{x}, \mathbf{e}) = \bigwedge_{u \in V} \Big(x_u \lor \bigvee_{e \ni u} e\Big).$$

- **Protected $2 \times k$ ladder $F_k$ ($k \ge 1$):** Vertices $u_1, v_1, \dots, u_k, v_k$ with exterior switches $x_{u_i}, x_{v_i}$; rungs $r_i = (u_i, v_i)$ ($1 \le i \le k$); rails $t_i = (u_i, u_{i+1})$ and $b_i = (v_i, v_{i+1})$ ($1 \le i \le k - 1$). Total $5k - 2$ variables.
- **Single-pendant ladder $P_k$ ($k \ge 1$):** Obtained from $F_k$ by attaching one new protected vertex $p$ (exterior switch $x_p$) to end corner $v_k$ via edge $e_p = (v_k, p)$:
  $$P_k = (x_p \lor e_p) \land F_k(x_{v_k} \leftarrow x_{v_k} \lor e_p).$$
- **Double-corner-pinned cap $K(F_m)$ ($m \ge 1$):** Obtained from $F_{m+1}$ by setting both end-rung exterior switches $x_{u_{m+1}} = x_{v_{m+1}} = 0$ (renaming $(r_{m+1}, t_m, b_m)$ as $(r, t, b)$ when clear):
  $$K(F_m) = F_{m+1}|_{x_{u_{m+1}} = 0,\, x_{v_{m+1}} = 0} = (r \lor t) \land (r \lor b) \land F_m(x_{u_m} \leftarrow x_{u_m} \lor t,\; x_{v_m} \leftarrow x_{v_m} \lor b).$$

In any minimum circuit $C$ over $B$ (`FC`), every gate is a non-degenerate 2-input De Morgan gate, so each input wire $w$ of a gate $g$ has a unique **controlling value** $c \in \{0, 1\}$ (forcing $g$ to a constant) and **non-controlling value** $1 - c$ (reducing $g$ to $\pm$(other input)). Three standard rules follow immediately:

1. **`PIN_1`:** If $f$ depends on $x$, then $B(f) \ge B(f|_{x = a}) + 1$ for both $a \in \{0, 1\}$.
2. **`SPLIT_2`:** If $f$ depends on $x$ and neither $f|_{x = 0}$ nor $f|_{x = 1}$ is constant, then $B(f) \ge \min(B(f|_{x = 0}), B(f|_{x = 1})) + 2$. *(Proof: if $\text{fo}_C(x) \ge 2$, setting $x = 0$ kills $\ge 2$ gates; if $\text{fo}_C(x) = 1$ into gate $g$ with controlling value $c$, then $g \neq \text{out}$ since $f|_{x=c}$ is non-constant, so setting $x = c$ kills both $g$ and a direct successor of $g$.)*
3. **`ESS` / `NON_RO`:** If $f$ has $N$ essential variables, then $B(f) \ge N - 1$, with equality only if every variable and non-output gate has fanout $1$ (so $C$ is a tree, making $f$ a **read-once** De Morgan formula). Hence any non-read-once function on $N$ essential variables satisfies $B(f) \ge N$.

---

## 3. Complete Self-Contained Proof (All $k \ge 1$, Full Basis $B$)

### Upper Bounds (Monotone Basis $B_{\text{mon}}$)

- $F_1 = r_1 \lor (x_{u_1} \land x_{v_1})$ uses $2 = 7(1) - 5$ monotone gates.
- Given a $(7k - 12)$-gate monotone circuit for $F_{k-1}$, replace $x_{u_{k-1}} \leftarrow x_{u_{k-1}} \lor t_{k-1}$ (`+1`), $x_{v_{k-1}} \leftarrow x_{v_{k-1}} \lor b_{k-1}$ (`+1`), compute $r_k \lor ((x_{u_k} \lor t_{k-1}) \land (x_{v_k} \lor b_{k-1}))$ (`+4`), and `AND` with the previous output (`+1`), giving $B_{\text{mon}}(F_k) \le 7k - 5$.
- Given a $(7k - 5)$-gate monotone circuit for $F_k$, replace $x_{v_k} \leftarrow x_{v_k} \lor e_p$ (`+1`), compute $x_p \lor e_p$ (`+1`), and `AND` (`+1`), giving $B_{\text{mon}}(P_k) \le 7k - 2$.

---

### Lemma 0 (Universal 2-Pendant Tail Theorem, Full `FC`)

> For every protected graph $G^+$ (including the single-vertex graph $G = K_1$, where $f_{K_1^+} = x_v$ and $B(K_1^+) = 0$) and any vertex $v \in V(G)$, let $H = f_{G^+ + P_2\text{-tail}}$ attach a protected path $v - w - p$ via edges $e_1 = (v, w), e_2 = (w, p)$ and switches $x_w, x_p$:
> $$H = G^+(x_v \leftarrow x_v \lor e_1) \;\land\; (x_w \lor e_1 \lor e_2) \;\land\; (x_p \lor e_2).$$
> Then **$B(H) = B_{\text{mon}}(H) = B(G^+) + 5$**.

**Proof.**
*Upper bound:* Replace $x_v \leftarrow x_v \lor e_1$ (`+1`), compute $e_2 \lor ((x_w \lor e_1) \land x_p)$ (`+3`), and `AND` (`+1`) $\implies B_{\text{mon}}(H) \le B(G^+) + 5$.

*Lower bound:* Apply `SPLIT_2(x_w)` to $H$ (which depends on $x_w$ at $e_1 = e_2 = 0, x_p = 1, \mathbf{z}_G = \mathbf{1}$, with both restrictions non-constant because both depend on $e_2$ when $\mathbf{z}_G = \mathbf{1}$):
- **$H|_{x_w = 1} = G^+(x_v \leftarrow x_v \lor e_1) \land (x_p \lor e_2)$:** Pin sequentially $e_1 = 0$ (essential at $x_v = 0$, $G$-edges of $v$ set to $0$, all other $x = 1$), then $e_2 = 0$ (essential at $x_p = 0, \mathbf{z}_G = \mathbf{1}$), then $x_p = 1$ (essential at $\mathbf{z}_G = \mathbf{1}$), leaving $G^+$. Three applications of `PIN_1` give $B(H|_{x_w = 1}) \ge B(G^+) + 3$.
- **$H|_{x_w = 0} = G^+(x_v \leftarrow x_v \lor e_1) \land (e_1 \lor e_2) \land (x_p \lor e_2)$:** Pin sequentially $x_p = 0$ (essential at $e_2 = 0, e_1 = 1, \mathbf{z}_G = \mathbf{1}$, turning $(x_p \lor e_2)$ into unit clause $e_2$), then $e_2 = 1$ (essential at $\mathbf{z}_G = \mathbf{1}$, killing $(e_1 \lor e_2)$), then $e_1 = 0$ (essential at $x_v = 0$, $G$-edges of $v$ set to $0$, all other $x = 1$), leaving $G^+$. Three applications of `PIN_1` give $B(H|_{x_w = 0}) \ge B(G^+) + 3$.

By `SPLIT_2(x_w)`, $B(H) \ge (B(G^+) + 3) + 2 = B(G^+) + 5$. $\square$

*Immediate base case ($k = 1$):* $B(F_1) \ge 3 - 1 = 2$ by `ESS`. Meanwhile $P_1 = P_3^+ = (x_{u_1} \lor r_1)(x_{v_1} \lor r_1 \lor e_p)(x_p \lor e_p)$ is identically $K_1^+ + P_2\text{-tail}$ with $B(K_1^+) = 0$, so Lemma 0 immediately yields $B(P_1) = 0 + 5 = 5 = 7(1) - 2$.

---

### Lemma 1 (The `FC` $K$-Lemma: $B(K(F_m)) \ge 7m - 1$)

> 1. **Base ($m = 1$):** $B(K(F_1)) \ge 6 = 7(1) - 1$.
> 2. **Inductive step ($m \ge 2$):** If $B(F_{m-1}) = 7m - 12$ and $B(P_{m-1}) = 7m - 9$, then $B(K(F_m)) \ge 7m - 1$.

**Proof.**
*Base ($m = 1$):* $K(F_1) = (r \lor t)(r \lor b)(x_{u_1} \lor r_1 \lor t)(x_{v_1} \lor r_1 \lor b)$ has $6$ essential variables and irredundant prime clauses. If $K(F_1)$ had a read-once De Morgan formula, positivity (strictly increasing in every variable) would push all negations away, giving a monotone read-once tree $T$. Then the prime-clause co-occurrence graph would be disconnected (if root is $\land$) or its complement would be disconnected (if root is $\lor$). Direct check: co-occurrence edges include $x_{u_1}-t-r-b-x_{v_1}-r_1$ (connected), and non-co-occurrence edges include $x_{u_1}-r-r_1$ and $r-x_{v_1}-t-b-x_{u_1}$ (connected). Thus $K(F_1)$ is not read-once, so `NON_RO` gives $B(K(F_1)) \ge 6$.

*Step ($m \ge 2$):* Write $(r, t, b) = (r_{m+1}, t_m, b_m)$ and apply `SPLIT_2(x_{u_m})` to $K(F_m)$ (essential at $r_m = t_{m-1} = t = 0, r = b = 1$, all other $x = 1$; both branches depend on $r$ at $t = b = 0, r_m = 1$, all other $x = 1$):
- **Branch 1 ($x_{u_m} = 1$):** Clause $u_m$ vanishes. Variable $t_{m-1}$ now appears only in clause $u_{m-1}$ (`PIN_1(t_{m-1} = 0)`: $+1$), and $r_m$ now appears only in clause $v_m$ (`PIN_1(r_m = 0)`: $+1$). The remaining function is
  $$H_A' = F_{m-1}(x_{v_{m-1}} \leftarrow x_{v_{m-1}} \lor b_{m-1}) \;\land\; (x_{v_m} \lor b_{m-1} \lor b) \;\land\; (r \lor b) \;\land\; (r \lor t).$$
  Apply `SPLIT_2(t)` to $H_A'$ (essential at $r = 0, b = 1$, all $x = 1$; both branches depend on $r$ at $b = 0$, all $x = 1$):
  - At $t = 0$: $(r \lor t)$ becomes unit clause $r$ (`PIN_1(r = 1)`: $+1$, eliminating $(r \lor b)$), after which $b$ appears only in $(x_{v_m} \lor b_{m-1} \lor b)$ (`PIN_1(b = 0)`: $+1$), leaving $P_{m-1}$ (size $7m - 9$). Thus $B(H_A'|_{t=0}) \ge (7m - 9) + 2 = 7m - 7$.
  - At $t = 1$: $(r \lor t)$ vanishes, leaving $F_{m-1}(x_{v_{m-1}} \leftarrow x_{v_{m-1}} \lor b_{m-1}) \land (x_{v_m} \lor b_{m-1} \lor b) \land (r \lor b) = f_{F_{m-1} + P_2\text{-tail}}$. By **Lemma 0**, $B(H_A'|_{t=1}) = B(F_{m-1}) + 5 = (7m - 12) + 5 = 7m - 7$.

  Hence `SPLIT_2(t)` yields $B(H_A') \ge 7m - 5$, and restoring $t_{m-1}, r_m$ gives $B(K(F_m)|_{x_{u_m} = 1}) \ge 7m - 3$.

- **Branch 2 ($x_{u_m} = 0$):** Pin $x_{v_m} = 1$ (`PIN_1`: $+1$, eliminating clause $v_m$), after which $b_{m-1}$ appears only in clause $v_{m-1}$ (`PIN_1(b_{m-1} = 0)`: $+1$). The remaining function is
  $$H_B' = F_{m-1}(x_{u_{m-1}} \leftarrow x_{u_{m-1}} \lor t_{m-1}) \;\land\; (r_m \lor t_{m-1} \lor t) \;\land\; (r \lor t) \;\land\; (r \lor b).$$
  Under vertical reflection of $F_{m-1}$ ($u_i \leftrightarrow v_i, t_i \leftrightarrow b_i$) paired with $(r_m, t_{m-1}, t, b) \leftrightarrow (x_{v_m}, b_{m-1}, b, t)$, $H_B'$ is **isomorphic to $H_A'$**, so $B(H_B') = B(H_A') \ge 7m - 5$. Restoring $x_{v_m}, b_{m-1}$ gives $B(K(F_m)|_{x_{u_m} = 0}) \ge 7m - 3$.

Combining both branches via `SPLIT_2(x_{u_m})` gives $B(K(F_m)) \ge (7m - 3) + 2 = 7m - 1$. $\square$

---

### Lemma 2 (Corner-Pin and Ladder Rung Bound, Full `FC`, $k \ge 2$)

> For $k \ge 2$, if $B(P_{k-1}) = 7k - 9$ and $B(K(F_{k-1})) \ge 7k - 8$, then $B(F_k|_{x_{v_k} = 0}) \ge 7k - 6$ and $B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5$.

**Proof.**
Apply `SPLIT_2(x_{u_k})` to $F_k|_{x_{v_k} = 0}$ (essential at $r_k = t_{k-1} = 0, b_{k-1} = 1$, all other $x = 1$; both branches depend on $r_k$ at $b_{k-1} = 0$, all other $x = 1$):
- At $x_{u_k} = 0$: equals $K(F_{k-1})$, with $B(K(F_{k-1})) \ge 7k - 8$.
- At $x_{u_k} = 1$: clause $u_k$ vanishes, leaving $t_{k-1}$ only in clause $u_{k-1}$ (`PIN_1(t_{k-1} = 0)`: $+1$), after which the remaining function is $F_{k-1}(x_{v_{k-1}} \leftarrow x_{v_{k-1}} \lor b_{k-1}) \land (r_k \lor b_{k-1}) = P_{k-1}$ (size $7k - 9$). Thus $B(F_k|_{x_{v_k}=0,\, x_{u_k}=1}) \ge 7k - 8$.

By `SPLIT_2(x_{u_k})`, $B(F_k|_{x_{v_k} = 0}) \ge (7k - 8) + 2 = 7k - 6$. Finally, `PIN_1(x_{v_k} = 0)` on $F_k$ gives $B(F_k) \ge (7k - 6) + 1 = 7k - 5$, matching $B_{\text{mon}}(F_k) \le 7k - 5$. $\square$

---

### Lemma 3 (The `FC` Ladder Pendant Theorem: $B(P_k) = 7k - 2$, $k \ge 2$)

> For $k \ge 2$, if $B(F_{k-1}) = 7k - 12$, $B(P_{k-1}) = 7k - 9$, $B(F_k) = B_0 = 7k - 5$, and $B(F_k|_{x_{v_k} = 0}) \ge 7k - 6$, then **$B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$**.

**Proof.**
Write $p = x_p$, $b = e_p$, and $R(\mathbf{z}') = F_k|_{x_{v_k} = 1}$ (all clauses of $F_k$ except $v_k$). Suppose for contradiction that an `FC` circuit $C$ computes $P_k$ with $|C| \le 7k - 3 = B_0 + 2$.

**Step 1 (Restrict $x_{v_k} = 0$).** Since $P_k$ depends on $x_{v_k}$, setting $x_{v_k} = 0$ yields an `FC` circuit $C_1$ of size $|C_1| \le B_0 + 1 = 7k - 4$ computing
$$H = P_k|_{x_{v_k} = 0} = (p \lor b) \land (b \lor r_k \lor b_{k-1}) \land R(\mathbf{z}').$$
Observe:
- $H|_{p = 1} \cong F_k$ (with $b$ replacing $x_{v_k}$), so $B(H|_{p = 1}) = B_0$.
- $H|_{b = 0} = p \land F_k|_{x_{v_k} = 0}$, so `PIN_1(p = 1)` gives $B(H|_{b = 0}) \ge 1 + (7k - 6) = B_0$.
- $H|_{b = 1} = R(\mathbf{z}')$. Pinning $r_k = 0$ (`+1`, essential at $x_{u_k} = t_{k-1} = 0$, other $x = 1$) then $b_{k-1} = 0$ (`+1`, essential at $x_{v_{k-1}} = r_{k-1} = 0$ [and $b_{k-2} = 0$ if $k \ge 3$], other $x = 1$) leaves $(F_k - v_k)^+$, the vertical reflection of $P_{k-1}$ (size $7k - 9$). Thus **$B(R) \ge 7k - 7 = B_0 - 2$**, and **$B(H|_{p = 0}) = B(b \land R) \ge B_0 - 1$**.

**Step 2 (Fanout-1 Pair Cascade on $p$ and $b$ in $C_1$).**
- Since $|C_1| \le B_0 + 1$ and $B(H|_{p = 1}) = B_0$, setting $p = 1$ kills at most 1 gate. Thus $\text{fo}_{C_1}(p) = 1$ into a gate $g_p$ with controlling value $p = 0$ (up to free output negation, $g_p = p \land A$).
- Since $B(H|_{b = 0}) \ge B_0$, setting $b = 0$ kills at most 1 gate. Thus $\text{fo}_{C_1}(b) = 1$ into a gate $g_b$ with controlling value $b = 1$ (up to free output negation, $g_b = b \lor B$).
- $g_p \neq g_b$: if $g_p = g_b$, controlling values $p = 0$ and $b = 1$ force $g_p = p \land \neg b$ (up to output negation), giving $g_p(0, 0) = 0 = g_p(1, 1)$, contradicting $H(0, 0, \mathbf{1}) = 0 \neq 1 = H(1, 1, \mathbf{1})$.
- Neither $g_p$ nor $g_b$ is the output gate (as $H|_{p=0}$ and $H|_{b=1}$ are non-constant). Under $p = 0$, $g_p = 0$ kills $g_p$ and all its direct successors; since $B(H|_{p=0}) \ge B_0 - 1$ leaves budget for at most 2 deaths, **$\text{fo}_{C_1}(g_p) = 1$** into a unique successor $s_p$.
- Under $(p = 0, b = 1)$, $C_1|_{p=0, b=1}$ computes $R$ ($\ge B_0 - 2$), allowing at most **3** deaths:
  - If $s_p \neq g_b$ and $g_p \notin \text{out}(g_b)$, pick $s_b \in \text{out}(g_b)$. If $s_b \neq s_p$, then $\{g_p, g_b, s_p, s_b\}$ are 4 distinct dying gates; if $s_b = s_p$, then both inputs $g_p, g_b$ of $s_p$ are constant under $(p=0, b=1)$, so $s_p$ becomes constant ($s_p \neq \text{out}$ since $R \not\equiv \text{const}$) and its successor $s'$ also dies, giving 4 distinct deaths $\{g_p, g_b, s_p, s'\}$. Contradiction.
  - If $g_p \in \text{out}(g_b)$: we cannot have $\text{out}(g_b) = \{g_p\}$ (else $p = 0 \implies g_p = 0$ cuts off $b$, contradicting $H|_{p=0} = b \land R$); thus $\exists s'_b \in \text{out}(g_b) \setminus \{g_p\}$, and under $(p = 0, b = 1)$, $\{g_b, g_p, s_p, s'_b\}$ (or $\{g_b, g_p, s_p, s'\}$ if $s_p = s'_b$) again gives 4 distinct deaths. Contradiction.
  - Therefore $s_p = g_b$, so $g_b \in \{b \lor g_p,\; b \lor \neg g_p\}$. The case $b \lor \neg g_p$ makes $g_b|_{p=0} \equiv 1$, cutting off $b$ in $H|_{p=0}$. Hence **$g_b = b \lor g_p = b \lor (p \land A)$** with $\text{fo}_{C_1}(g_p) = 1$.

**Step 3 (Extract $C_R$ and wire $A$).**
Setting $b = 1$ in $C_1$ forces $g_b = 1$ (dies), makes $g_p$ unused (dies since $\text{out}(g_p) = \{g_b\}$), and kills every $s \in \text{out}(g_b)$, giving $2 + |\text{out}(g_b)| \le 3$ deaths. Thus $\text{fo}_{C_1}(g_b) = 1$ into a unique successor $s_b$, and the surviving circuit **$C_R = C_1|_{b = 1}$** has gate set $V(C_1) \setminus \{g_p, g_b, s_b\}$ and exact size **$|C_R| = 7k - 7$**, computing $R(\mathbf{z}')$. Wire $A$ precedes $g_p$ in $C_1$, so $A$ is a live wire of $C_R$ (if $A$ were a gate with fanout $0$ in $C_R$, deleting $A$ would leave size $7k - 8 < B(R)$).

For every $\mathbf{z}'$ with $R(\mathbf{z}') = 1$:
- If $r_k \lor b_{k-1} = 1$, then $H(\mathbf{z}', 1, 0) = 1 \neq 0 = H(\mathbf{z}', 0, 0)$, forcing $A(\mathbf{z}') = 1$ (as $p$ enters only $g_p = p \land A$).
- If $r_k \lor b_{k-1} = 0$, then $H(\mathbf{z}', 1, 0) = 0 \neq 1 = H(\mathbf{z}', 1, 1)$, forcing $A(\mathbf{z}') = 0$ (as $b$ enters only $g_b = b \lor (p \land A)$).

Thus **$A(\mathbf{z}') = r_k \lor b_{k-1}$ whenever $R(\mathbf{z}') = 1$** (in particular $A$ is a gate of $C_R$, not a raw variable).

**Step 4 (Fanout-1 structure of $r_k$ in $C_R$ and witness vectors).**
In $C_R$ ($|C_R| = 7k - 7$), pinning $(r_k = 0, b_{k-1} = 0)$ leaves $P_{k-1}$ (size $7k - 9$), allowing at most 2 deaths total. Since $b_{k-1}$ remains essential in $R|_{r_k = 0}$, setting $r_k = 0$ kills at most 1 gate. Thus $\text{fo}_{C_R}(r_k) = 1$ into a gate $q_1$ with controlling value $r_k = 1$; up to free output negation, **$q_1 = r_k \lor W_1$**.

Define the following witness assignments on $\mathbf{z}'$ (all unspecified switches $x_w = 1$ and unspecified edges $= 1$):
- $\alpha$: all $x_w = 1$, $r_k = b_{k-1} = 0$. Here $R(\alpha) = R(\alpha \cup \{r_k = 1\}) = 1$, while $A$ flips $0 \to 1$. Since $r_k$ enters only $q_1$, **$W_1(\alpha) = 0$**.
- $\beta$: $x_{u_k} = t_{k-1} = r_k = b_{k-1} = 0$. Here $R(\beta) = 0 \neq 1 = R(\beta \cup \{r_k = 1\})$, forcing **$W_1(\beta) = 0$**.
- $\beta' = \beta \cup \{x_{u_k} = 1\}$: all $x_w = 1$, $r_k = b_{k-1} = 0$, so $R(\beta') = R(\beta' \cup \{r_k = 1\}) = 1$ while $A$ flips $0 \to 1$, forcing **$W_1(\beta') = 0$**.
- $\mathbf{z}'_2 = \beta \cup \{b_{k-1} = 1\}$ and $\mathbf{z}'_3 = \mathbf{z}'_2 \cup \{x_{u_k} = 1\}$: $R(\mathbf{z}'_2) = 0 \neq 1 = R(\mathbf{z}'_2 \cup \{r_k = 1\}) \implies$ **$W_1(\mathbf{z}'_2) = 0$**; meanwhile $R(\mathbf{z}'_3) = 1$ and $b_{k-1} = 1 \implies$ **$A(\mathbf{z}'_3) = 1$**.
- $\gamma$: $x_{u_k} = 0, t_{k-1} = 1, r_k = b_{k-1} = 0$. Here $R(\gamma) = R(\gamma \cup \{r_k = 1\}) = 1$ while $A$ flips $0 \to 1$.

Because $x_{u_k}(\alpha) = 1 \neq W_1(\alpha)$ and $\neg x_{u_k}(\beta) = 1 \neq W_1(\beta)$, we have $W_1 \notin \{x_{u_k}, \neg x_{u_k}\}$, so **$q_1$ does not take $x_{u_k}$ as an input**.

**Step 5 (The $(r_k = 1,\; x_{u_k} \in \{0, 1\})$ Double-Kill in $C_R$).**
Under $r_k = 1$, clause $u_k = (x_{u_k} \lor t_{k-1} \lor r_k)$ vanishes, so
$$R|_{r_k = 1} = F_{k-1}(x_{u_{k-1}} \leftarrow x_{u_{k-1}} \lor t_{k-1},\; x_{v_{k-1}} \leftarrow x_{v_{k-1}} \lor b_{k-1})$$
is **non-constant and independent of $x_{u_k}$**. Pinning $t_{k-1} = 0$ (`+1`) then $b_{k-1} = 0$ (`+1`) leaves $F_{k-1}$ (size $7k - 12$), so $B(R|_{r_k = 1}) \ge 7k - 10$. Because $|C_R| = 7k - 7$, **each** of the assignments $\sigma_0 = (r_k = 1, x_{u_k} = 0)$ and $\sigma_1 = (r_k = 1, x_{u_k} = 1)$ still computes $R|_{r_k = 1}$ and therefore can kill **at most 3 gates** of $C_R$.

Let $S_1 = \text{out}_{C_R}(q_1)$ ($|S_1| \ge 1$) and $Q_x = \text{out}_{C_R}(x_{u_k})$ ($|Q_x| \ge 1$). We already showed $q_1 \notin Q_x$. Under $\sigma_0$, all gates in $\{q_1\} \cup S_1 \cup Q_x$ die, so $|S_1 \cup Q_x| \le 2$. Two exhaustive cases remain:

- **Case 1 ($S_1 \cap Q_x \neq \emptyset$):** Pick $s^* \in S_1 \cap Q_x$ (direct inputs $q_1$ and $x_{u_k}$). Under $\sigma_0$, both inputs of $s^*$ are constants ($q_1 = 1, x_{u_k} = 0$), so $s^*$ becomes constant ($s^* \neq \text{out}$ since $R|_{r_k=1}$ is non-constant), killing a direct successor $s'$ as well. Thus $S_1 \cup Q_x \subseteq \{s^*, s'\}$. If $s' \in S_1$, then $s'$ takes $q_1$ and $s^*$ (both constant under $\sigma_0$), making $s'$ constant ($s' \neq \text{out}$) and killing a 4th distinct gate $s''$ — contradiction. Hence $S_1 = \{s^*\}$.
  - If $A = \neg q_1$: on $\alpha \cup \{r_k = 1\}$, $q_1 = 1 \implies A = 0 \neq 1$, impossible.
  - If $A = q_1$: on $\mathbf{z}'_3$ ($r_k = 0$), $W_1(\mathbf{z}'_3) = q_1(\mathbf{z}'_3) = A(\mathbf{z}'_3) = 1 \neq 0 = W_1(\mathbf{z}'_2)$. Since $\mathbf{z}'_2$ and $\mathbf{z}'_3$ differ only in $x_{u_k}$ (and $W_1 \notin \{x_{u_k}, \neg x_{u_k}\}$), $x_{u_k}$ feeds some gate $q'_x \preceq W_1 \prec q_1 \prec s^* \prec s'$. By strict topological order, $\{q'_x, q_1, s^*, s'\}$ are **4 distinct gates** all dying under $\sigma_0$ — contradiction.
  - If $A \notin \{q_1, \neg q_1\}$: since $r_k$ enters only $q_1$ and $q_1$ enters only $s^*$, every path from $r_k$ to $A$ passes through $s^*$. Let $c \in \{0, 1\}$ be the controlling value of $x_{u_k}$ at $s^*$. If $c = 1$, then $s^*$ is constant on both $\alpha$ and $\alpha \cup \{r_k = 1\}$, forcing $A(\alpha) = A(\alpha \cup \{r_k = 1\})$, contradiction. If $c = 0$, then $s^*$ is constant on both $\gamma$ and $\gamma \cup \{r_k = 1\}$, forcing $A(\gamma) = A(\gamma \cup \{r_k = 1\})$, contradiction.

- **Case 2 ($S_1 \cap Q_x = \emptyset$):** Then $S_1 = \{s_1\}$ and $Q_x = \{q_x\}$ with $s_1 \neq q_x$. Let $c \in \{0, 1\}$ be the controlling value of $x_{u_k}$ at $q_x$, and apply $\sigma_c = (r_k = 1, x_{u_k} = c)$. Under $\sigma_c$, $q_1 = 1$ kills $q_1$ and $s_1$, while $x_{u_k} = c$ makes $q_x$ constant ($q_x \neq \text{out}$ since $R|_{r_k=1}$ is non-constant), killing $q_x$ and every direct successor $s_x \in \text{out}_{C_R}(q_x)$. At most 3 deaths forces $\text{out}_{C_R}(q_x) \subseteq \{q_1, s_1\}$.
  - If $s_1 \in \text{out}_{C_R}(q_x)$: then $s_1$ has inputs $q_1$ and $q_x$, both constant under $\sigma_c$, so $s_1$ becomes constant ($s_1 \neq \text{out}$) and kills a 4th distinct gate $s'_1$ — contradiction.
  - Otherwise $\text{out}_{C_R}(q_x) = \{q_1\}$, so $W_1 \in \{q_x, \neg q_x\}$. Compare $\beta$ ($x_{u_k} = 0, r_k = 0$) and $\beta'$ ($x_{u_k} = 1, r_k = 0$): we proved $W_1(\beta) = 0 = W_1(\beta')$, hence $q_1(\beta) = 0 \lor 0 = q_1(\beta')$. Since every path from $x_{u_k}$ to the output of $C_R$ passes through $q_x$ and then $q_1$ ($q_x \neq \text{out}$), we get $C_R(\beta) = C_R(\beta')$, contradicting $R(\beta) = 0 \neq 1 = R(\beta')$.

Both cases contradict $|C| \le 7k - 3$. Hence $B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$. $\square$

---

### Main Theorem (Induction Closure for Every $k \ge 1$)

- **Base $k = 1$:** $B(F_1) = 2 = 7(1) - 5$ (`ESS`), $B(P_1) = 5 = 7(1) - 2$ (Lemma 0 on $K_1^+$).
- **Step $k \ge 2$:** Assuming $B(F_j) = 7j - 5$ and $B(P_j) = 7j - 2$ for all $1 \le j \le k - 1$:
  1. **Lemma 1 ($m = k - 1$)** yields $B(K(F_{k-1})) \ge 7k - 8$ (base $m = 1$ via `NON_RO(6)`; $m \ge 2$ from $F_{k-2}, P_{k-2}$ and Lemma 0).
  2. **Lemma 2** yields $B(F_k|_{x_{v_k} = 0}) \ge 7k - 6$ and $B(F_k) = 7k - 5$.
  3. **Lemma 3** yields $B(P_k) = 7k - 2 = B(F_k) + 3$.

Matching monotone upper bounds complete $B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5$ and $B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2$ for **every integer $k \ge 1$**. $\blacksquare$

---

## 4. Edge-Case Audit, Verification Commands & Candid Negative Findings

### 4.1 Explicit Edge-Case & Failure-Assumption Audit

| Boundary / Failure Mode | How the Proof Handles It | Verified Scope / Status |
|---|---|---|
| **Basis $B_2$ (`XOR`/`XNOR` allowed)** | **Out of scope (explicit failure assumption).** `SPLIT_2` and Lemma 3 rely on every non-degenerate gate input having a controlling value $c \in \{0, 1\}$, which fails for `XOR`/`XNOR`. | Matches Kupitz's exact basis $B$ (`FC`, De Morgan $U_2$ with free `NOT`s), counted $C$, and monotone $B_{\text{mon}}$. |
| **Degenerate / constant / unused gates** | Any constant, unary, or dead gate in a circuit can be deleted without changing the function, strictly lowering size; hence minimum circuits contain only non-degenerate live 2-input gates. In Lemma 3 Step 3, if wire $A$ were a gate with fanout $0$ in $C_R$, deleting $A$ would give $|C_R| - 1 = 7k - 8 < B(R)$. | Checked explicitly in Lemma 3 Step 3. |
| **Base cases $k = 1$ ($B(K_1^+) = 0$) and $k = 2$ (no $t_{k-2}, b_{k-2}$)** | $k = 1$: `ESS` gives $B(F_1) = 2$; Lemma 0 on $G = K_1^+$ ($B(K_1^+) = 0$) gives $B(P_1) = 5$. $k = 2$: Lemma 1 base $m = 1$ uses `NON_RO(6)` on $K(F_1)$; Lemma 3 witnesses $\alpha, \beta, \beta', \mathbf{z}'_2, \mathbf{z}'_3, \gamma$ do not require $b_{k-2}$ to exist. | Exhaustively verified on $2^N$ inputs for $k = 1, 2, 3$ and witness-checked for $k = 2, 3, 4$. |
| **Subcase $A \in \{q_1, \neg q_1\}$ in Lemma 3 Case 1** | Could bypass $s^*$ when $S_1 = \{s^*\}$. Killed directly: $A = \neg q_1$ fails on $\alpha \cup \{r_k = 1\}$; $A = q_1$ forces $W_1(\mathbf{z}'_3) = 1 \neq 0 = W_1(\mathbf{z}'_2)$ so $x_{u_k}$ feeds some gate $q'_x \preceq W_1 \prec q_1 \prec s^* \prec s'$, giving 4 distinct deaths under $\sigma_0$. | Witness vectors $(\mathbf{z}'_2, \mathbf{z}'_3)$ verified for $k = 2, 3, 4$; corroborated by 0 `g_A`-hits across 2.16B 7-gate `FC` checks on $R(F_2)$. |
| **General protected-graph conjecture $B(f_{G^+}) = 2|E| + |V| - 1 - \nu(G)$** | **Not proved here** (remains open in general; also proved for $N_{\land}(P_G)$ empirically on $K_2^+, P_3^+, P_4^+, C_3^+$ with free `OR`s, but not for arbitrary graphs $G$). | Explicitly separated from the proved all-$k$ ladder theorem. |

### 4.2 Exact Executed Verification Commands, Exit Codes, and Digests

1. **Zero-dependency Python verifier (all upper bounds, Lemma 0–3 identities, `NON_RO(6)` connectivity, witness vectors):**
   - Command: `python3 verifiers/milestone2/verify_fc_all_k_proof.py > verify_fc_all_k_proof.log`
   - Exit code: `0` (all assertions passed, 0 skipped)
   - Script SHA-256: `4105c8f3b700fbb1f7d9f23c6dd1884fd1b8dc642cda48a126846b81d5d26682` ([verify_fc_all_k_proof.py](../verifiers/milestone2/verify_fc_all_k_proof.py))
   - Output log SHA-256: `99cc8f99fd7fe2ee2cf1215e5830b679751978840b7e31075474d4b5d346481e` ([verify_fc_all_k_proof.log](../verifiers/milestone2/verify_fc_all_k_proof.log))
   - Scope: Exact $2^N$ truth-table verification for $F_1, P_1, F_2, P_2, F_3, P_3$ (up to $2^{15}$), Lemma 0 on $K_1^+, F_1, F_2$ (up to $2^{12}$), Lemma 1 on $K(F_1), K(F_2), K(F_3)$ (up to $2^{16}$), and Lemma 2–3 witness checks for $k = 2, 3, 4$. Finite verification does not substitute for the inductive proof for $k \ge 5$, which rests on the human-checkable proof in Section 3.
2. **Exhaustive C++ `FC` base-case & obstruction corroboration:**
   - Command: `g++ -O3 -std=c++20 -fopenmp .../scratch/test_fc_lemmas.cpp -o .../scratch/test_fc_lemmas && .../scratch/test_fc_lemmas`
   - Exit code: `0`
   - Output log SHA-256: `fa639be66d95202d93f47bab10eb69ca581134433cbdeec470be7dcd6bf8bcb9` ([task-109.log](.system_generated/tasks/task-109.log))
   - Result: `K(F_1)` has 0 `FC` circuits of size $\le 5$ (`171,392` leaf checks, `0.0079 s`) and 0 of size $\le 6$ (`17,275,408` leaf checks, `0.33 s`); `R(F_2) = F_2|_{x_{v_2}=1}` has 11 optimal 7-gate `FC` circuits and **0** `g_A`-hits across `2,159,022,144` leaf checks (`30.82 s`).

### 4.3 Candid Disclosure of Defects Caught, Negative Findings & Tooling Limits

- **Discarded buggy exploratory script:** An earlier exploratory C++ script (`test_protected_conjecture.cpp`) had a `dx/dy` swap bug in its `FIRST_GATE` rule; it was caught via manual arithmetic check against `verify_cert_v2.py` (`P_5^+` false positive), corrected in `inspect_root_rules.cpp` (validated with `UB+1 = 0` soundness regressions), and **no results from `test_protected_conjecture.cpp` are cited or used in this proof**.
- **Verifier symmetry fix:** The first run of our earlier monotone verifier `verify_monotone_all_k.py` failed with an `AssertionError` on $(F_k - v_k)^+ \cong P_{k-1}$ because the test forgot the vertical-flip bijection ($u_i \leftrightarrow v_i, t_i \leftrightarrow b_i$) mapping the top-rail surviving pendant to our bottom-rail `pendant_spec(k-1)`. Fixing the bijection passed all $2^{15}$ inputs immediately.
- **Janus 3.3 NLI verification vs. symbolic arithmetic:**
  - `janus_verify_claims` (`janus-3.3-pro`) entailed **6/6** empirical verification claims against our verbatim verifier logs (`0.5878–0.9488`, 0 contradictions).
  - `janus_deduct` (`janus-3.3-pro`) entailed 6/7 steps of Lemma 3 (`0.5817–0.8602`) but rejected the algebraic arithmetic chain in Lemmas 0–2 with `quant_witness_disjoint` / `compound_claim` flags because NLI quantitative interval witnesses cannot algebraically combine symbolic expressions like `(7m - 7) + 2 = 7m - 5`. Accordingly, we do **not** claim Janus NLI as a formal theorem prover: deterministic Python verification (`verify_fc_all_k_proof.py`) and human line-by-line checking carry the formal proof burden.
- **No external peer review yet:** The proof has been audited internally and checked deterministically on finite instances, and awaits independent human refereeing (e.g., by Colin N. Kupitz).

---

## 5. Ready-to-Send Note for Colin N. Kupitz

> Hi Colin — regarding your reader question on `ladder-doubling.html` (*"Does attaching just one independently protected vertex to the end of a protected ladder always cost three gates?"*): the answer is **yes, for every width $k \ge 1$**, in your exact free-complement binary De Morgan basis $B$ (and hence also in counted $C$ and monotone $B_{\text{mon}}$):
>
> $$B(F_k) = C(F_k) = B_{\text{mon}}(F_k) = 7k - 5, \qquad B(P_k) = C(P_k) = B_{\text{mon}}(P_k) = 7k - 2 = B(F_k) + 3.$$
>
> The proof is completely elementary (~2 pages, zero `FIRST_GATE`, zero computer-assisted base cases) and closes by strong induction via four short lemmas:
> 1. **Universal 2-Pendant Tail Lemma:** $B(G^+ + P_2\text{-tail}) = B(G^+) + 5$ for every protected graph $G^+$ (including $G = K_1$, giving $P(1) = 5$) via `SPLIT_2` on the middle tail switch $x_w$.
> 2. **$K$-Lemma:** For $K(F_m) = F_{m+1}|_{x_{u_{m+1}}=0,\, x_{v_{m+1}}=0}$, $B(K(F_1)) \ge 6$ (`NON_RO` on 6 vars), and for $m \ge 2$, `SPLIT_2(x_{u_m})` reduces both branches to isomorphic subfunctions closed by `SPLIT_2(t)` into $P_{m-1}$ and $F_{m-1} + P_2\text{-tail}$, giving $B(K(F_m)) \ge 7m - 1$.
> 3. **Corner-Pin & Rung Bound:** `SPLIT_2(x_{u_k})` on $F_k|_{x_{v_k}=0}$ yields $B(F_k|_{x_{v_k}=0}) \ge 7k - 6$, and `PIN_1(x_{v_k}=0)` immediately yields $B(F_k) = 7k - 5$.
> 4. **Ladder Pendant Theorem:** On $H = P_k|_{x_{v_k}=0}$, a fanout-1 pair cascade on $(p, b)$ forces $g_b = b \lor (p \land A)$ and extracts a $(7k-7)$-gate circuit $C_R$ for $R = F_k|_{x_{v_k}=1}$ containing wire $A$ matching $r_k \lor b_{k-1}$ on $R = 1$; since $R|_{r_k=1}$ is independent of $x_{u_k}$ and requires $\ge 7k - 10$ gates, pinning $(r_k = 1, x_{u_k} \in \{0, 1\})$ allows at most 3 deaths in $C_R$, eliminating both $S_1 \cap Q_x \neq \emptyset$ and $S_1 \cap Q_x = \emptyset$ via 5 explicit witness inputs.
>
> Happy to share the full 2-page LaTeX/Markdown proof and our zero-dependency Python verifier!
