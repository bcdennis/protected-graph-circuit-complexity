# Climbing the Protected-Graph Circuit Complexity Ladder (Phase 2): Exact Full-`FC` Theorems for All Pseudoforests, All Roses, All Barbells, Disjoint-$K(F_1)$ Composition, $d \ge 3$ Hubs, and New Certified Landmark Polyhedra

> [!IMPORTANT]
> **Executive Summary (Seven New Exact Full-`FC` Theorems + New Kernel-Verified Polyhedra):**
> Extending our Milestone 1–2 exact results ([all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md), [landmark_protected_graph_theorems.md](landmark_protected_graph_theorems.md)), we establish the **exact** matching-factorization circuit complexity
> $$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G) := 2|E(G)| + |V(G)| - 1 - \nu(G)$$
> across **all protected pseudoforests**, **all protected roses of arbitrarily many cycles**, **all protected barbells**, **arbitrary disjoint unions with $2 \times k$ ladders**, and **arbitrary-degree $d \ge 3$ multi-leaf hubs**, with purely human, zero-computer proofs in full De Morgan `FC` ($U_2$), plus an upgraded `+2` Amplification Metatheorem (**Theorem 5B**) and new 32-core symmetry-reduced kernel-verified landmark polyhedra:
> 1. **Lemma P4 (Minimum-Circuit Fanout-2 Both-Sides Elimination):** In any minimum `FC` circuit of size $\le N - 1$ computing $F$, no variable $v$ satisfying $\{B(F|_{v=0}), B(F|_{v=1})\} \ge \{N - 3, N - 4\}$ can have $\text{fo}_C(v) \ge 2$ at any topologically first gate.
> 2. **Theorem 5B (`+2` Amplification Metatheorem via Lemma P4):** For any $\delta(G) \ge 2$ graph whose edge deletions and vertex deletions satisfy $\Phi$ and whose vertices satisfy $d_G(u) - (\nu(G) - \nu(G - u)) \le 3$, bare $B(\text{COVER}(G)) \ge 2|E| - 3 - \nu(G) = \text{UB}_{\text{match}} - 2$ suffices to prove $B(f_{G^+}) = \Phi(G)$.
> 3. **Theorem 6 (Exact Disjoint-$K(F_1)$ Conjunction & Odd-Cycle `COVER` Theorem):** For every non-constant $h$ on disjoint variables, **$B(h \land K(F_1)) = B(h) + 8$** (exact, 6-line elementary proof without `NON_RO`; also gives $B(K(F_1)) = 7$ in 4 lines), and **$B(\text{COVER}(C_{2k+1})) = 3k + 1$** for all $k \ge 1$. Consequently, $B(h \land f_{G^+}) = B(h) + \Phi(G) + 1$ for every forest, single-hub unicyclic graph, $2 \times k$ ladder $F_k$, and single-pendant ladder $P_k$.
> 4. **Theorem 7 (Pinned Forest Conjunction Theorem):** For every forest $T$, every valid subset $S \subseteq V(T)$ ($d_T(u) \ge 2$ and $\ge 1$ leaf neighbor for all $u \in S$), and every disjoint non-constant $h$ (or $h \equiv 1$), $B(h \land f_{T^+}|_{x_S = 0}) = \beta(h) + \Phi(T) - |S|$.
> 5. **Theorem 8 (ALL Protected Unicyclic Graphs & ALL Protected Pseudoforests):** $B(f_{G^+}|_{x_S = 0}) = \Phi(G) - |S|$ for **every pseudoforest $G$** (arbitrary cycle lengths, arbitrary hub patterns, arbitrary attached trees, arbitrary component counts) and every valid pinned set $S$ (in particular $B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G)$ for every pseudoforest, and every disjoint union of pseudoforests with arbitrary $F_k$ and $P_k$ ladders).
> 6. **Theorem 9 (ALL Protected Roses $C_{m_1} \cdots C_{m_k} \cdot T$ & ALL Protected Barbells $C_m - e^* - C_n$):** Exact complexity $\Phi(G)$ for every bouquet of $k \ge 1$ arbitrary cycles $C_{m_1}, \dots, C_{m_k}$ ($m_i \ge 3$, any mix of even/odd, including all Friendship graphs $F_k$) glued to an arbitrary tree $T$ at the common hub $0$, and for every barbell $C_m - e^* - C_n$ ($m, n \ge 3$).
> 7. **Theorem 10 (Universal Arbitrary-Degree Multi-Leaf Stability Theorem — $d \ge 3$ Hubs):** For any graph $G_0$ with $B(f_{(G_0 - u)^+}) = \Phi(G_0 - u)$ and any vertex $u \in V(G_0)$ of arbitrary degree $d \ge 2$, attaching $r$ leaves to $u$ satisfies $B(f_{H_r^+}) = \Phi(H_r)$ and $B(f_{H_r^+}|_{x_u = 0}) = \Phi(H_r) - 1$ for **every $r \ge r_0$** once verified at $r_0 = \max(1, 4d - 7)$.

---

## 1. Lemma P4 & Theorem 5B (`+2` Amplification Metatheorem)

### Lemma P4 (Minimum-Circuit Fanout-2 First-Gate Elimination — Both Sides)
Let $C$ be a minimum `FC` circuit of size $|C| \le N - 1$ computing a Boolean function $F$, and let $g^*(x, y)$ be a topologically first gate of $C$ with controlling values $(a, b) \in \{0, 1\}^2$. Suppose $\text{fo}_C(y) \ge 2$ and both $F|_{y = 0}, F|_{y = 1}$ are non-constant. Then it is **impossible** to have both
$$B(F|_{y = 1 - b}) \ge N - 3 \qquad \text{and} \qquad B(F|_{y = b}) \ge N - 4.$$
In particular, any variable $v$ such that $F|_{v=0}, F|_{v=1}$ are non-constant and **either** $\max(B(F|_{v=0}), B(F|_{v=1})) \ge N - 2$ (which already forces $\text{fo}_C(v) = 1$) **or** $\{B(F|_{v=0}), B(F|_{v=1})\} \ge \{N - 3, N - 4\}$ (in either order) can **never** have $\text{fo}_C(v) \ge 2$ at any topologically first gate of $C$.

**Proof.**
Let $H_y := \text{out}_C(y) \setminus \{g^*\}$ ($|H_y| \ge 1$).
1. **Non-controlling value $y = 1 - b$:** Gate $g^*$ reduces to $\pm x$ (eliminated) and every $h \in H_y$ receives constant $y = 1 - b$ (eliminated), killing at least $1 + |H_y| = \text{fo}_C(y)$ gates. Since $|C| \le N - 1$ and $B(F|_{y = 1 - b}) \ge N - 3$, at most $2$ gates can die, forcing $|H_y| = 1$ (write $H_y = \{h\}$ with $h \neq g^*$). Moreover, $y = 1 - b$ cannot be controlling at $h$: otherwise $h$ would become constant ($h \neq \text{out}$ since $F|_{y = 1 - b}$ is non-constant), killing a direct successor $s_h \in \text{out}_C(h)$ ($s_h \neq g^*$ as $g^*$ is a first gate; $s_h \neq h$ by acyclicity), giving 3 distinct deaths $\{g^*, h, s_h\}$ and leaving $\le N - 4 < N - 3$, contradiction. Hence $y = b$ is controlling at **both** $g^*$ and $h$.
2. **Controlling value $y = b$:** Both $g^*$ and $h$ become constant, and neither is `out` (since $F|_{y = b}$ is non-constant). Let $S_g = \text{out}_C(g^*)$ ($|S_g| \ge 1$) and $S_h = \text{out}_C(h)$ ($|S_h| \ge 1$). Note $g^* \notin S_g \cup S_h$ and $h \notin S_h$.
   - **If $h \in S_g$ and $S_g = \{h\}$:** Then $h$ takes inputs $(g^*, y)$, $\text{fo}_C(g^*) = 1$, and $h$ computes a 2-variable function of $(x, y)$ that is constant at $y = b$. Every such 2-variable Boolean function (all 12 functions constant at $y = 0$ or $y = 1$) is computable in $\le 1$ De Morgan gate over `FC`, so replacing $h$ and deleting $g^*$ strictly shrinks $C$, contradicting minimality.
   - **Otherwise** pick $s_g \in S_g \setminus \{h\}$ (exists whether $h \notin S_g$ or $|S_g| \ge 2$) and $s_h \in S_h$.
     - If $s_g \neq s_h$: $\{g^*, h, s_g, s_h\}$ are **4 distinct gates** eliminated under $y = b$.
     - If $s_g = s_h$: then $s_g$ takes inputs $g^*$ and $h$ (both constant under $y = b$), so $s_g$ becomes constant ($s_g \neq \text{out}$) and eliminates a direct successor $s' \in \text{out}_C(s_g)$ ($s' \notin \{g^*, h, s_g\}$ by acyclicity), giving **4 distinct deaths** $\{g^*, h, s_g, s'\}$.

In every case setting $y = b$ leaves an `FC` circuit for $F|_{y = b}$ of size $\le (N - 1) - 4 = N - 5 < N - 4 \le B(F|_{y = b})$, contradiction.
Finally, if $B(F|_{v = 0}) \ge N - 3$ and $B(F|_{v = 1}) \ge N - 4$ and $\text{fo}_C(v) \ge 2$ at $g^*$, then $v = 0$ cannot be controlling at $g^*$ by Lemma P3 (killing $\ge 3$ gates, leaving $\le N - 4 < N - 3$), and $v = 1$ cannot be controlling at $g^*$ by the result just proved. $\square$

### Theorem 5B (`+2` Amplification Metatheorem via Lemma P4, Full `FC`)
Let $G = (V, E)$ be a simple graph with $\delta(G) \ge 2$ such that:
1. $B(f_{(G - e)^+}) = \Phi(G - e)$ for every edge $e \in E(G)$;
2. Every vertex $u \in V(G)$ satisfies $d_G(u) - (\nu(G) - \nu(G - u)) \le 3$ and $B(f_{(G - u)^+}) = \Phi(G - u)$; and
3. $B(\text{COVER}(G)) \ge 2|E| - 3 - \nu(G) = \text{UB}_{\text{match}}(\text{COVER}(G)) - 2$.

Then $B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G)$.

**Proof.**
Suppose $|C| \le \Phi(G) - 1$ computes $f_{G^+}$. By (1), every edge $e$ satisfies $B(f_{G^+}|_{e = 0}) = \Phi(G - e) \ge \Phi(G) - 2$, forcing $\text{fo}_C(e) = 1$. By (3) and $|V| - 1$ applications of `PIN_1(x_w = 0)` (each $x_w$ remains essential since $\delta(G) \ge 2$), every switch $x_u$ satisfies $B(f_{G^+}|_{x_u = 0}) \ge (|V| - 1) + (2|E| - 3 - \nu(G)) = \Phi(G) - 3$. By (2) and $d_G(u)$ applications of `PIN_1(e = 0)` on incident edges (duplicates of neighbors' switches under $x_u = 1$), every switch $x_u$ satisfies $B(f_{G^+}|_{x_u = 1}) \ge d_G(u) + \Phi(G - u) = \Phi(G) - 1 - (d_G(u) - (\nu(G) - \nu(G - u))) \ge \Phi(G) - 4$. By Lemma P4, no switch $x_u$ can have $\text{fo}_C(x_u) \ge 2$ at any first gate, contradicting Lemma P2. $\blacksquare$

*(Note: Hybrid Theorem 5/5B also applies whenever a single high-degree vertex such as the center $x_4$ of $\text{Grid}_{3\times 3}$ satisfies $B(f_{G^+}|_{x_4 = 0}) \ge \Phi(G) - 2$, forcing $\text{fo}_C(x_4) = 1$, while all remaining vertices satisfy (2) and (3).)*

---

## 2. Theorem 6: Exact Disjoint-$K(F_1)$ Conjunction & Odd-Cycle `COVER`

> **Theorem 6 (Disjoint-$K(F_1)$, Odd-Cycle `COVER`, and Disjoint-Union Composition).**
> Write $\beta(h) := B(h) + 1$ for any non-constant Boolean function $h$ on variables disjoint from the second factor, and $\beta(1) := 0$ when $h \equiv 1$.
> 1. **Exact Disjoint-$K(F_1)$ Conjunction:** For every non-constant $h$ on variables disjoint from $K(F_1)$,
>    $$B(h \land K(F_1)) = B(h) + 8 = \beta(h) + 7, \qquad \text{and} \qquad B(K(F_1)) = 7.$$
> 2. **Exact Path-Cover & Odd-Cycle `COVER`:** Let $Q_m := \bigwedge_{i=1}^{m-1} (e_i \lor e_{i+1})$ ($m \ge 2$). For every $k \ge 1$:
>    $$B(h \land Q_{2k}) = \beta(h) + 3k - 2, \qquad B(h \land Q_{2k+1}) = \beta(h) + 3k - 1, \qquad B(\text{COVER}(C_{2k+1})) = 3k + 1.$$
> 3. **Universal Disjoint-Union Composition:** For every non-constant $h$ on disjoint variables and every $k \ge 1$ (and $m \ge 2$):
>    - $B(h \land f_{C_{2m}^+}|_{x_0 = 0}) = B(h) + 5m - 1$, $B(h \land f_{C_{2m}^+}) = B(h) + 5m$, $B(h \land f_{(C_{2m} + w_0)^+}|_{x_0 = 0}) = B(h) + 5m + 2$;
>    - $B(h \land F_k) = B(h) + 7k - 4 = B(h) + \Phi(F_k) + 1$ and $B(h \land P_k) = B(h) + 7k - 1 = B(h) + \Phi(P_k) + 1$.

**Proof.**
*(1)* Recall $K(F_1) = (r \lor t)(r \lor b)(x_1 \lor r_1 \lor t)(x_2 \lor r_1 \lor b)$. The monotone upper bound is $B_{\text{mon}}(K(F_1)) \le 7$ via $(r \lor (t \land b)) \land (r_1 \lor ((x_1 \lor t) \land (x_2 \lor b)))$, giving $B_{\text{mon}}(h \land K(F_1)) \le \beta(h) + 7$. For the lower bound, set $Q := h \land (t \lor r)(r \lor b)(x_2 \lor b)$:
- Apply `SPLIT_2(t)` to $Q$ (essential at $r = 0, b = x_2 = 1, h = 1$):
  - $Q|_{t = 0} = h \land r \land (x_2 \lor b)$: `PIN_1(r = 1)` + Lemma P1(1) (or `ESS` for $h \equiv 1$) gives $B(Q|_{t = 0}) \ge \beta(h) + 2$.
  - $Q|_{t = 1} = h \land (r \lor b)(x_2 \lor b) = h \land f_{K_2^+}$: Lemma P1(2) (or `ESS` for $h \equiv 1$) gives $B(Q|_{t = 1}) = \beta(h) + 2$.
  - Hence `SPLIT_2(t)` yields $B(Q) \ge \beta(h) + 4$.
- Now apply `SPLIT_2(x_1)` to $H := h \land K(F_1)$:
  - $H|_{x_1 = 1}$: `PIN_1(r_1 = 0)` leaves $Q$, giving $B(H|_{x_1 = 1}) \ge 1 + B(Q) \ge \beta(h) + 5$.
  - $H|_{x_1 = 0}$: `PIN_1(x_2 = 1)` leaves $h \land (r \lor t)(r \lor b)(r_1 \lor t) \cong Q$ under $(t, r, b, x_2) \mapsto (b, r, t, r_1)$, giving $B(H|_{x_1 = 0}) \ge 1 + B(Q) \ge \beta(h) + 5$.
- Hence `SPLIT_2(x_1)` gives $B(h \land K(F_1)) \ge (\beta(h) + 5) + 2 = \beta(h) + 7$.

*(2)* For $Q_m$, base $k = 1$: $B(h \land Q_2) = B(h \land (e_1 \lor e_2)) = \beta(h) + 1$ (Lemma P1(1)) and $B(h \land Q_3) = B(h \land f_{K_2^+}) = \beta(h) + 2$ (Lemma P1(2)). For $k \ge 2$, `SPLIT_2(e_1)` on $h \land Q_{2k}$ yields `PIN_1(e_2 = 1)` + $h \land Q_{2k-2}$ ($\ge \beta(h) + 3k - 4$) at $e_1 = 0$ and $h \land Q_{2k-1}$ ($\ge \beta(h) + 3k - 4$) at $e_1 = 1$, giving $B(h \land Q_{2k}) \ge \beta(h) + 3k - 2$; then `PIN_1(e_1 = 1)` on $h \land Q_{2k+1}$ gives $\beta(h) + 3k - 1$. Matching upper bounds factor each consecutive pair.
Now for $\text{COVER}(C_{2k+1})$ ($N = 3k + 1$): monotone upper bound uses $k$ matched pairs ($2k$ gates) + 1 unmatched clause ($1$ gate) + $k$ `AND`s $= 3k + 1$. For the lower bound, suppose $|C| \le 3k$. Every variable $e_i$ satisfies:
- $\text{COVER}(C_{2k+1})|_{e_i = 1} \cong Q_{2k}$, so $B \ge 3k - 2 = N - 3$;
- $\text{COVER}(C_{2k+1})|_{e_i = 0}$ has unit clauses $e_{i-1}, e_{i+1}$ (`+2`) leaving $Q_{2k-2}$ ($k \ge 2$, $B \ge 3k - 5$) or empty ($k = 1$, $e_1 \land e_2$, $B = 1$), so $B \ge \max(1, 3k - 3) \ge N - 4$.
Every variable is first-gate-immune by Lemma P4, and every pair of distinct variables of $\text{COVER}(C_{2k+1})$ has $\le 2$ identical cofactors (distinct clause-occurrence sets; setting $e_i = 0$ leaves unit clauses $e_{i-1}, e_{i+1}$ while all other variables remain essential in their remaining clauses), contradicting Lemma P2.

*(3)* With $B(h \land K(F_1)) = B(h) + 8 \ge B(h) + 7$ as the base case, Lemmas 4A and 4B (for $h \land C_{2m}^+$ and $h \land (C_{2m} + w_0)^+$) and Lemmas 1, 2, 3 of [all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md) (for $h \land F_k$ and $h \land P_k$) shift uniformly by $+B(h) + 1$ verbatim (fixing the disjoint $h$-variables to any assignment with $h = 1$ in all witnesses). $\blacksquare$

---

## 3. Theorem 7: The Pinned Forest Conjunction Theorem

> **Theorem 7 (Pinned Forest Conjunction Theorem).**
> Let $T$ be any forest, let $S \subseteq V(T)$ be any **valid pinned set** — meaning every $u \in S$ has $d_T(u) \ge 2$ and at least one leaf neighbor in $T$ — and let $h$ be any non-constant Boolean function on variables disjoint from $T$ (or $h \equiv 1$). Then:
> $$B\big(h \land f_{T^+}\big|_{x_S = 0}\big) = C\big(h \land f_{T^+}\big|_{x_S = 0}\big) = B_{\text{mon}}\big(h \land f_{T^+}\big|_{x_S = 0}\big) = \beta(h) + \Phi(T) - |S|.$$

**Proof.**
*Upper bound:* Every $u \in S$ has a private leaf neighbor $w_u$ (leaves have degree 1). Any maximum matching $M$ of $T$ can be modified without losing cardinality so that every $u \in S$ is matched to $w_u$. In the matching-factorization circuit for $M$, setting $x_u = 0$ removes one `OR` gate from clause $u$ for every $u \in S$, giving $B_{\text{mon}}(h \land f_{T^+}|_{x_S = 0}) \le \beta(h) + \Phi(T) - |S|$.

*Lower bound:* Induct on $|V(T)|$, peeling one component at a time (so WLOG $T$ is a single tree, absorbing other components into $h$):
1. $|V(T)| = 1$ ($S = \emptyset$): $h \land x_v$ has $B \ge \beta(h) = \beta(h) + \Phi(K_1)$ (`PIN_1`).
2. $T = K_2$ ($S = \emptyset$): Lemma P1(2) gives $\beta(h) + 2 = \beta(h) + \Phi(K_2)$.
3. $T = K_{1, r}$ ($r \ge 2$): Pick one leaf $w_0$, set $T_0 = \{w_0\}$ (with $h \land x_{w_0}$ having $B = \beta(h)$). Then $T = G_{r-1}(T_0)$ with hub $u$ (center), so Theorem 1 gives $B(h \land f_{T^+}|_{x_u = 0}) = \beta(h) + 3(r - 1) + 1 = \beta(h) + \Phi(T) - 1$ (and `+1` via `PIN_1(x_u = 0)` if $u \notin S$).
4. $\text{diam}(T) \ge 3$: Root $T$ at an endpoint of a longest path, let $u$ be a deepest non-leaf vertex with unique parent $p$ and $r \ge 1$ leaf children $w_1, \dots, w_r$, and set $T_0 := T - \{u, w_1, \dots, w_r\}$, $S_0 := S \setminus \{u\}$. Define $H_p := h \land f_{T_0^+}(x_p \leftarrow x_p \lor e_p)|_{x_{S_0} = 0}$.
   - **Case 1 ($p \notin S_0$ or $d_{T_0}(p) \ge 2$):** Every $v \in S_0$ still has $d_{T_0}(v) \ge 2$ and its leaf neighbor in $T_0$ (since $u$ was not a leaf of $T$), so $S_0$ is valid in $T_0$. Variable $e_p$ is essential in $H_p$ (set all $T_0$-edges at $p$ to $0$, set $x_p = 0$ if $p \notin S_0$, set all other edges and switches to $1$, and $h = 1$: every $v \in S_0 \setminus \{p\}$ is covered by its private leaf edge). Hence `PIN_1(e_p = 0)` and the inductive hypothesis give
     $$B(H_p) \ge 1 + (\beta(h) + \Phi(T_0) - |S_0|) = \beta(h) + \Phi(T_0) - |S_0| + 1.$$
   - **Case 2 ($p \in S_0$ and $d_{T_0}(p) = 1$):** Since $p \in S$ has a leaf neighbor $w_p \neq u$ in $T$ and $T_0$ is connected, $T_0 = K_2 = \{p, w_p\}$ and $S_0 = \{p\}$. Replacing $x_p = 0$ by $e_p$ literally unpins $x_p$, so $H_p \equiv h \land f_{K_2^+}$, which has exact complexity
     $$B(H_p) = \beta(h) + 2 = \beta(h) + \Phi(K_2) - 1 + 1 = \beta(h) + \Phi(T_0) - |S_0| + 1.$$
   In both cases $H_p$ is non-constant ($B(H_p) \ge 1$) with $B(H_p) \ge \beta(h) + \Phi(T_0) - |S_0| + 1$. Running Theorem 1 on $F_r := h \land f_{T^+}|_{x_{S_0 \cup \{u\}} = 0}$:
   - **Base $r = 1$:** Apply `SPLIT_2(x_1)` to $F_1 = (x_1 \lor e_1)(e_p \lor e_1) \land H_p$: at $x_1 = 0$, `PIN_1(e_1 = 1)` leaves $H_p$; at $x_1 = 1$, `PIN_1(e_1 = 1)` ALSO leaves $H_p$ (essential at $e_p = 0$ and all $T_0$-edges/switches $= 1$). Thus $B(F_1) \ge (1 + B(H_p)) + 2 = B(H_p) + 3 \ge \beta(h) + \Phi(T_0) - |S_0| + 4$.
   - **Step $r \ge 2$:** Steps 1–3 of Theorem 1 (wire-counting under $\sigma$, where $F_r|_{\sigma} = H_p$) apply verbatim, giving $B(F_r) \ge \beta(h) + \Phi(T_0) - |S_0| + 3r + 1 = \beta(h) + \Phi(T) - |S_0| - 1$.
   Finally, if $u \in S$ then $|S| = |S_0| + 1$ and we are done; if $u \notin S$ then `PIN_1(x_u = 0)` adds `+1`, giving $\beta(h) + \Phi(T) - |S|$. $\blacksquare$

---

## 4. Theorem 8: ALL Protected Unicyclic Graphs & ALL Protected Pseudoforests

> **Theorem 8 (All Protected Unicyclic Graphs & All Protected Pseudoforests).**
> Let $G = (V, E)$ be **any pseudoforest** (every connected component has at most one cycle), and let $S \subseteq V(G)$ be any **valid pinned set** (every $u \in S$ has $d_G(u) \ge 2$ and at least one leaf neighbor in $G$). Then:
> $$B\big(f_{G^+}\big|_{x_S = 0}\big) = C\big(f_{G^+}\big|_{x_S = 0}\big) = B_{\text{mon}}\big(f_{G^+}\big|_{x_S = 0}\big) = \Phi(G) - |S|.$$
> In particular ($S = \emptyset$), $B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G)$ for **every pseudoforest $G$**, and (combining with Theorem 6(3)) for **every disjoint union** of pseudoforests, $2 \times k$ ladders $F_k$, and single-pendant ladders $P_k$.

**Proof.**
*Upper bound:* Same leaf-matching argument as Theorem 7 ($B_{\text{mon}} \le \Phi(G) - |S|$).
*Lower bound:* Induct lexicographically on $(c(G), |V(G)| + |E(G)|, |H(G)| - |S|)$, where $c(G)$ is the number of cycles in $G$ and $H(G)$ is the set of all vertices of $G$ having degree $\ge 2$ and $\ge 1$ leaf neighbor.
- **Base $c(G) = 0$:** $G$ is a forest; proved by Theorem 7.
- **Step 1 (Peel tree components and non-hub tree branches):** If $G$ has any tree component $T_1$, Theorem 7 applied with $h = f_{(G - T_1)^+}|_{x_{S \setminus V(T_1)} = 0}$ peels $T_1$ exactly. If any unicyclic component has a non-cycle vertex $u$ of degree $\ge 2$ whose subtree away from the cycle consists of $r \ge 1$ leaves, the exact Theorem 7 peeling argument (Cases 1 and 2 on $T_0 = G - \{u, w_1, \dots, w_r\}$, preserving $c(T_0) = c(G)$ with strictly smaller $|V| + |E|$) peels $\{u, w_1, \dots, w_r\}$ exactly. Thus every component of $G$ is a **hairy cycle** $U_t = C_{m_t} + \sum_i r_i w_i$.
- **Step 2 (Pin all hubs):** If any hub $i \in H(G) \setminus S$ is unpinned, `PIN_1(x_i = 0)` reduces to $S \cup \{i\}$ (decreasing $|H| - |S|$). Thus WLOG **$S = H(G)$**.
- **Step 3 (Four structural reductions on hairy-cycle components $U_t$):**
  For any hairy cycle $U_t$ with hub set $H_t = \{i \in V(C_{m_t}) : r_i \ge 1\}$ and inter-hub gap lengths $\ell_1, \dots, \ell_{|H_t|} \ge 0$, every hub matches one of its own leaves in a maximum matching, so $\nu(U_t) = |H_t| + \sum_q \lfloor \ell_q / 2 \rfloor$.
  1. **Some hub $u \in H_t$ has $r_u \ge 2$ leaves:** Apply **Lemma 4C** to $G = H_{r_u}(G_0)$ with $x_{S \setminus \{u\}} = 0$ pinned. Here $d_{G_0}(u) = 2$ (neighbors $v_1, v_2$ on $C_{m_t}$), and $G_0 - u$ has $c(G) - 1$ cycles. Under $\sigma = (x_1 = \dots = x_{r_u} = 0, e_1 = \dots = e_{r_u} = 1)$, each of $e_L = (u, v_1), e_R = (u, v_2)$ either duplicates $x_{v_j}$ (`+1` via `PIN_1`) or unpins $x_{v_j}$ if $v_j \in S$ (reducing $|S_{\text{pinned}}|$ by 1, also `+1`), leaving a valid pinned pseudoforest with $c(G) - 1$ cycles and yielding $B(F|_{\sigma}) \ge \Phi(G_0 - u) - (|S| - 1) + 2 = (\Phi(G) - |S| - 1) - 3r_u$ (**zero slack!**). In Step 7, setting all edges of $G_0 - u$ to $1$ covers every remaining hub $v \in S \setminus \{u\}$ via its private leaf edge $b_v$, so the DAG-cycle contradiction holds verbatim. Thus WLOG **$r_i \in \{0, 1\}$ for every hub $i$**.
  2. **Some component $U_t$ has $|H_t| = 1$ and $m_t = 2k$ even ($C_{2k} + w_0$):** If $c(G) = 1$, Theorem 4 (Lemma 4B) finishes; if $c(G) \ge 2$, Theorem 6(3) (Disjoint Lemma 4B with $h = f_{(G - U_t)^+}|_{x_{S \setminus \{0\}} = 0}$) gives $B(F) = B(h) + 5k + 2 = \Phi(G) - |S|$.
  3. **Some component $U_t$ has an even gap $\ell \ge 2$** ($h_L - a_1 - a_2 - \dots - a_\ell - h_R$, or $h_L = h_R$ when $|H_t| = 1$ and $m_t$ is odd): Delete edge $e = (a_1, a_2)$. Then $G - e$ has $c(G) - 1$ cycles, every $h \in S$ still has $d_{G - e}(h) \ge 2$ and its leaf, and splitting the even gap into lengths $1$ and $\ell - 1$ (both odd) drops $\nu$ by $1$: $\nu(G - e) = \nu(G) - 1 \implies \Phi(G - e) = \Phi(G) - 1$. Hence `PIN_1(e = 0)` immediately gives $B(F) \ge 1 + (\Phi(G - e) - |S|) = \Phi(G) - |S|$.
  4. **Some hub $i \in H_t$ is flanked by two $0$-gaps** ($\ell_L = \ell_R = 0$): Under $p_i = 1$, $b_i$ restores $x_i$, leaving $f_{(G - w_i)^+}|_{x_{S \setminus \{i\}} = 0}$. Merging two $0$-gaps with $i$ creates a gap of length $1$ (matching $0$) while losing leaf edge $(i, w_i)$, so $\nu(G - w_i) = \nu(G) - 1 \implies \Phi(G - w_i) = \Phi(G) - 2$. Thus `PIN_1(p_i = 1)` immediately gives $B(F) \ge 1 + (\Phi(G - w_i) - (|S| - 1)) = \Phi(G) - |S|$.

- **Step 4 (First-Gate Kill via Lemma P2 + Lemma P4):**
  Every component $U_t$ of $G$ is now either a bare cycle $C_{m_t}$ ($|H_t| = 0$) or a reduced multi-hub hairy cycle with $|H_t| \ge 2$, $r_i = 1$ ($i \in H_t$), all gaps in $\{0, 1, 3, 5, \dots\}$, and no two adjacent $0$-gaps. Set $N := \Phi(G) - |S|$, and suppose a minimum `FC` circuit $C$ computes $F := f_{G^+}|_{x_S = 0}$ with $|C| \le N - 1$.
  - **Every variable of $F$ is first-gate-immune (Lemma P4):**
    - *Bare cycle $C_m$:* Every edge $e$ has $\nu(G - e) = \nu(G) \implies B(F|_{e = 0}) = N - 2$; every switch $x_u$ has $B(F|_{x_u = 1}) \ge N - 3$ and $B(F|_{x_u = 0}) \ge N - 3$ (Theorem 3 Step 3, reducing $c(G)$ by 1).
    - *Type 1 — Multi-hub cycle edge $e \in E(C_m)$:* Whether $e$ is in a $0$-gap or an odd gap, $\nu(G - e) = \nu(G)$ and $S$ remains valid in $G - e$ ($c(G) - 1$ cycles), so $B(F|_{e = 0}) = \Phi(G - e) - |S| = N - 2 \implies \text{fo}_C(e) = 1$.
    - *Type 2 — Leaf switch $p_i$ ($i \in H_t$):* At least one gap flanking $i$ is odd, so deleting $w_i$ preserves $\nu(G - w_i) = \nu(G)$ and $F|_{p_i = 1} \equiv f_{(G - w_i)^+}|_{x_{S \setminus \{i\}} = 0}$ has complexity $(\Phi(G) - 3) - (|S| - 1) = N - 2 \implies \text{fo}_C(p_i) = 1$.
    - *Type 3 — Non-hub switch $x_u$ ($u = a_s$ in odd gap $\ell = 2q + 1$):*
      - At $x_u = 1$: each of the two edges at $u$ either duplicates a non-hub switch (`+1`) or unpins an adjacent hub (`+1`), leaving $G - u$ ($c(G) - 1$ cycles, valid remaining pinned set, $\nu(G - u) = \nu(G)$ if $s$ odd and $\nu(G) - 1$ if $s$ even). Hence $B(F|_{x_u = 1}) \ge (\Phi(G) - 5 - |S|) + 2 = N - 3$ (and $N - 2$ when $s$ is even).
      - At $x_u = 0$: when $s$ is even, the $x_u = 1$ branch already gives $B(F|_{x_u = 1}) \ge N - 2$, forcing $\text{fo}_C(x_u) = 1$ directly. If $\ell \ge 3$ and $s$ is odd, $u$ has an even-index neighbor $v = a_{s \pm 1}$ strictly inside the odd gap (so both neighbors of $v$ lie in $\{a_1, \dots, a_\ell\}$ and neither is in $S$); `PIN_1(x_v = 1)` (`+1`) restores $x_u$ via $(u, v)$ and `PIN_1(e'_v = 0)` (`+1`) eliminates the other duplicate edge at $v$, leaving valid $G - v$ with $\nu(G - v) = \nu(G) - 1$ ($\Phi - 4$), giving $B(F|_{x_u = 0}) \ge 1 + 1 + (N - 4) = N - 2$. If $\ell = 1$ ($u$ between hubs $h_L, h_R$), `PIN_1(e_1 = 0)` (`+1`) turns clause $u$ into unit clause $e_2 = (u, h_R)$, and `PIN_1(e_2 = 1)` (`+1`) kills clause $h_R$, leaving disjoint $(p_{h_R} \lor b_{h_R})$ (`+2` by Lemma P1(1)), edge $e'_R = (h_R, v)$, and $G' := G - \{u, h_R, w_{h_R}\}$ ($c(G) - 1$ cycles, $\nu$ drops by $1$, $\Phi(G') = \Phi(G) - 10$). If $v \notin S$, `PIN_1(e'_R = 0)` (`+1`) leaves valid $S_{\text{rem}} = S \setminus \{h_R\}$ ($|S_{\text{rem}}| = |S| - 1$), giving $5 + (\Phi(G) - 10 - (|S| - 1)) = N - 4$; if $v \in S$, edge $e'_R$ unpins $x_v$ (`+0` `PIN_1`) and removes $v$ from the pinned set, leaving valid $S_{\text{rem}} = S \setminus \{h_R, v\}$ ($|S_{\text{rem}}| = |S| - 2$; valid even on the two-hub triangle $C_3 + w_0 + w_1$, where $v = h_L$ drops to degree $1$ in $G'$), giving $4 + (\Phi(G) - 10 - (|S| - 2)) = N - 4$.
    - *Type 4 — Leaf edge $b_i$ ($i \in H_t$):*
      - At $b_i = 1$: clauses $w_i$ and $i$ vanish; the two cycle edges at $i$ each either duplicate a non-hub switch (`+1`) or unpin an adjacent hub (removing it from $S_{\text{rem}}$, also net `+1`), leaving valid $G - \{i, w_i\}$ ($c(G) - 1$ cycles, $\nu - 1$, $\Phi - 7$), so $B(F|_{b_i = 1}) \ge (N - 6) + 2 = N - 4$.
      - At $b_i = 0$: `PIN_1(p_i = 1)` (`+1`) leaves $F' := f_{(G - w_i)^+}|_{x_S = 0}$. Let $a_1$ be the neighbor of $i$ in an odd flanking gap $\ell_R \ge 1$, and let $z$ be the other neighbor of $a_1$ on $C_{m_t}$.
        - *Subcase 4a (other flanking gap $\ell_L = 0$, $i$ adjacent to hub $j$):* `PIN_1(x_{a_1} = 1)` (`+1`) restores $x_i$ via $(i, a_1)$, leaving $T^* = G - \{w_i, a_1\}$ ($c(G) - 1$ cycles; $i$ is a second leaf at $j$, so $\nu(T^*) = \nu(G) - 1$, $\Phi(T^*) = \Phi(G) - 7$). If $z \notin S$, `PIN_1(e_{a_1, z} = 0)` (`+1`) with valid $S_{\text{rem}} = S \setminus \{i\}$ gives $1 + 1 + 1 + (\Phi(G) - 7 - (|S| - 1)) = N - 3$; if $z \in S$, edge $(a_1, z)$ unpins $x_z$ (`+0` `PIN_1`) and removes $z$ to valid $S_{\text{rem}} = S \setminus \{i, z\}$ (even when $z = j$ on $C_3 + w_0 + w_1$), giving $1 + 1 + (\Phi(G) - 7 - (|S| - 2)) = N - 3$.
        - *Subcase 4b (both flanking gaps $\ell_L, \ell_R \ge 1$ odd, neighbors $c_1 \neq a_1$; let $z'$ be the other neighbor of $c_1$, noting $z' \neq a_1$ since $|H_t| \ge 2$):* Apply `SPLIT_2(x_{a_1})` to $F'$:
          - At $x_{a_1} = 1$: $(i, a_1)$ restores $x_i$, leaving $T^* = G - \{w_i, a_1\}$ ($\Phi(T^*) \ge \Phi(G) - 8$). If $z \notin S$, `PIN_1(e_{a_1, z} = 0)` (`+1`) with valid $S_{\text{rem}} = S \setminus \{i\}$ gives $\ge 1 + (\Phi(G) - 8 - (|S| - 1)) = N - 6$; if $z \in S$, $(a_1, z)$ unpins $x_z$ (`+0`) and removes $z$ to valid $S_{\text{rem}} = S \setminus \{i, z\}$, also giving $\ge \Phi(G) - 8 - (|S| - 2) = N - 6$.
          - At $x_{a_1} = 0$: `PIN_1(x_{c_1} = 1)` (`+1`) restores $x_i$ via $(c_1, i)$, leaving $T^{**} = G - \{w_i, c_1\}$ ($\nu(T^{**}) = \nu(G)$, $\Phi(T^{**}) = \Phi(G) - 8$), where $a_1$ has leaf $i$ and second neighbor $z$ ($d_{T^{**}}(a_1) = 2$). If $z' \notin S$, `PIN_1(e_{c_1, z'} = 0)` (`+1`) with valid $S_{\text{rem}} = (S \setminus \{i\}) \cup \{a_1\}$ ($|S_{\text{rem}}| = |S|$) gives $1 + 1 + (N - 8) = N - 6$; if $z' \in S$, $(c_1, z')$ unpins $x_{z'}$ (`+0`) and removes $z'$ to valid $S_{\text{rem}} = (S \setminus \{i, z'\}) \cup \{a_1\}$ ($|S_{\text{rem}}| = |S| - 1$), giving $1 + (\Phi(G) - 8 - (|S| - 1)) = N - 6$.
          - Combining via `SPLIT_2(x_{a_1})` gives $B(F') \ge N - 4$, so `PIN_1(p_i = 1)` gives $B(F|_{b_i = 0}) \ge N - 3$.
  - **Lemma P2 (no 3 identical cofactors):** For any pair $(v_1, v_2)$ in different components, monotonicity yields $(1, 1), (0, 1), (1, 0)$ pairwise distinct. Within a component, all variables have pairwise distinct clause-occurrence sets (ruling out $F|_{0,1} = F|_{1,0} = F|_{1,1}$), and setting any variable to $0$ never eliminates another variable (only size-2 clauses are $\{p_i, b_i\}$, where $p_i = 0$ leaves unit $b_i$ and all other edges in clause $i$ remain essential in their other endpoints; $b_i = 0$ leaves unit $p_i$ and size-2 clause $\{e_L, e_R\}$ which subsumes no other clause since $m \ge 3$). Hence every topologically first gate $g^*(p, q)$ has $\text{fo}_C(p) \ge 2$ or $\text{fo}_C(q) \ge 2$, contradicting Lemma P4! $\blacksquare$

---

## 5. Theorem 9: ALL Protected Roses $C_{m_1} \cdots C_{m_k} \cdot T$ & ALL Protected Barbells $C_m - e^* - C_n$

> **Theorem 9 (All Protected Roses + Hub Tree & All Protected Barbells).**
> 1. **All Roses + Hub Tree:** For every $k \ge 1$, every tuple of cycle lengths $m_1, \dots, m_k \ge 3$ (all even, all odd, or any mix, including all Friendship graphs $F_k = K_1 + k K_2$), and every tree $T$ glued at the common hub $0$ to $R = C_{m_1} \cdots C_{m_k}$, the graph $G = R \cdot T$ satisfies:
>    $$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G), \qquad B(f_{G^+}|_{x_0 = 0}) = \Phi(G) - 1.$$
> 2. **All Barbells:** For every $m, n \ge 3$, the barbell $G = C_m - e^* - C_n$ (two vertex-disjoint cycles joined by a single bridge $e^* = (u, v)$) satisfies:
>    $$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G).$$

**Proof.**
*(1) Roses + Hub Tree:* Peel $T$ down to $r \ge 0$ leaves at hub $0$ via Theorem 1 (note: if $T$ has no leaves at $0$ and its last $P_2$-tail attaches directly to $0$, the $P_2$-tail unpins $x_0$ into unpinned $R$ with $B(H_p) = \Phi(R)$, giving $B(f_{(R + P_2\text{-tail})^+}|_{x_0 = 0}) \ge \Phi(R) + 4 = \Phi(G) - 1$ directly!). Thus it suffices to prove $B(f_{(R + r w_0)^+}|_{x_0 = 0}) = \Phi(R + r w_0) - 1$ for every rose $R = C_{m_1} \cdots C_{m_k}$ ($k \ge 1$) and $r \ge 0$, by lexicographic induction on $(k, r)$ (base $k = 1$: Lemma 4A, Theorem 6(2) for $C_{2a+1}$, and Theorem 4/8 for $r \ge 1$).
Notice $\nu(R + r w_0) = \sum_{i=1}^k \lfloor (m_i - 1)/2 \rfloor + \mathbf{1}[\exists i,\, m_i \text{ even, or } r \ge 1]$.
- **Case 1 ($R$ has an odd cycle $C_{2a+1}$ AND either $r \ge 1$ or another cycle is even):** Deleting the 2nd edge $e = (a_1, a_2)$ of $C_{2a+1}$ splits $C_{2a+1} - e$ into a leaf $a_1$ at $0$ and an odd path of length $2a - 1$ at $0$, dropping $\nu$ by $1$ ($\Phi(G - e) = \Phi(G) - 1$) and reducing $k$ by $1$ while keeping $x_0 = 0$. `PIN_1(e = 0)` closes immediately!
- **Case 2 (All cycles even, any $r \ge 0$; OR all cycles odd, $r = 0$):** Let $N := \Phi(G) - 1$ and suppose $|C| \le N - 1$ computes $F = f_{G^+}|_{x_0 = 0}$ ($k \ge 2$).
  - Every cycle edge $e$ preserves $\nu(G - e) = \nu(G)$ and reduces $k$ by $1$ (peeling the two resulting paths via Theorem 1 down to $R_{k-1} + r' w_0$ with $x_0 = 0$, or unpinning $x_0$ at a final $P_2$-tail into unpinned $R_{k-1} + r' w_0$), giving $B(F|_{e = 0}) = \Phi(G - e) - 1 = N - 2 \implies \text{fo}_C(e) = 1$.
  - When $r \ge 1$ (all-even rose): every leaf switch $p_j$ gives $F|_{p_j = 1} \equiv f_{(R + (r-1)w_0)^+}$ of size $\Phi(G) - 3 = N - 2$ (smaller $r$) $\implies \text{fo}_C(p_j) = 1$; every leaf edge $b_j$ gives $F|_{b_j = 0} = p_j \land f_{(R + (r-1)w_0)^+}|_{x_0 = 0}$, so `PIN_1(p_j = 1)` gives $1 + (N - 3) = N - 2 \implies \text{fo}_C(b_j) = 1$.
  - Every non-hub switch $x_u$ ($u \neq 0$): at $x_u = 1$, $G - u$ has $k - 1$ cycles and $\nu(G - u) \ge \nu(G) - 1$, plus 2 edges (`+2` dup/unpin), giving $B(F|_{x_u = 1}) \ge N - 3$; at $x_u = 0$, pick neighbor $v_1 \neq 0$ of $u$ on its cycle and apply `PIN_1(x_{v_1} = 1)` (`+1`), restoring $x_u$ via $(u, v_1)$ and giving $B(F|_{x_u = 0}) \ge N - 3$.
  - All clauses have size $\ge 3$ (except $\{p_j, b_j\}$, where $p_j = 0$ leaves all other edges in clause $0$ essential at their other endpoints and $b_j = 0$ shrinks clause $0$ to size $2k + r - 1 \ge 4$), so Lemma P2 holds, contradicting Lemma P3!

*(2) Barbells $G = C_m - e^* - C_n$ ($e^* = (u, v)$):*
- **Odd-Odd ($m, n$ both odd):** $\nu(G - e^*) = \nu(G) - 1 \implies \Phi(G - e^*) = \Phi(G) - 1$; `PIN_1(e^* = 0)` + Theorem 3 closes in one line.
- **Even-Even ($m = 2a, n = 2b$) or Even-Odd ($m = 2a, n = 2b + 1$):** Set $F := f_{G^+}|_{x_u = 0, x_v = 0}$ and $N := \Phi(G) - 2$. Suppose $|C| \le N - 1$.
  - *Bridge $e^* = 0$:* $F|_{e^* = 0} = f_{C_{2a}^+}|_{x_u = 0} \land f_{C_n^+}|_{x_v = 0}$. If $n = 2b$, Theorem 6(3) with $h = f_{C_{2a}^+}|_{x_u = 0}$ ($5a - 2$) gives $(5a - 2) + (5b - 1) = \Phi(C_{2a} \sqcup C_{2b}) - 2 = N - 2$. If $n = 2b + 1$, Theorem 6(3) with $h = \text{COVER}(C_{2b+1})$ ($3b + 1$, Theorem 6(2)) gives $(3b + 1) + (5a - 1) = 5a + 3b$, and $2b$ applications of `PIN_1` restore the $2b$ unpinned switches of $C_{2b+1}$, yielding $5a + 5b = \Phi(C_{2a} \sqcup C_{2b+1}) - 2 = N - 2$. Thus $\text{fo}_C(e^*) = 1$.
  - *Cycle edges $e \neq e^*$:* Deleting $e$ from (say) $C_L$ leaves a unicyclic graph with $\nu(G - e) = \nu(G)$ whose attached tree at $u$ peels by Theorem 1 either via a final bridge $P_2$-tail (unpinning $x_u$ or $x_v$ and reducing to Theorem 9(1) / Theorem 8) or down to a star of $r \in \{1, 2\}$ leaves directly at $u$ joined by $e^*$ to $C_R$ with $x_u = x_v = 0$ (e.g. deleting the opposite edge of $C_3$ or $C_4$), where $H_v \equiv f_{C_R^+}$ has $B(H_v) = \Phi(C_R)$ (since $e^*$ unpins $x_v$) and Theorem 1 ($r$ leaves, $x_u = 0$ already pinned) gives $\Phi(C_R) + 3r = \Phi(G - e) - 2$. In both cases $B(F|_{e = 0}) = \Phi(G - e) - 2 = N - 2 \implies \text{fo}_C(e) = 1$.
  - *Non-hub switches $x_w$ ($w \notin \{u, v\}$):* $x_w = 1$ gives $+2$ (dup/unpin) + unicyclic $G - w$ ($\nu(G - w) \ge \nu(G) - 1$), yielding $B(F|_{x_w = 1}) \ge N - 3$; $x_w = 0$ picks neighbor $w' \notin \{u, v\}$ on the same cycle and pins $x_{w'} = 1$, yielding $B(F|_{x_w = 0}) \ge N - 3$.
  - Every clause of $F$ has size $3$, so Lemma P2 holds, contradicting Lemma P3! `PIN_1(x_u = 0)` + `PIN_1(x_v = 0)` finish $B(f_{G^+}) = \Phi(G)$. $\blacksquare$

---

## 6. Theorem 10: Universal Arbitrary-Degree Multi-Leaf Stability Theorem ($d \ge 3$ Hubs)

> **Theorem 10 (Universal Arbitrary-Degree Multi-Leaf Stability Theorem).**
> Let $G_0$ be any simple graph and $u \in V(G_0)$ a vertex of arbitrary degree $d := d_{G_0}(u) \ge 2$ such that $B(f_{(G_0 - u)^+}) = \Phi(G_0 - u)$. Let $H_r := G_0 + \{w_1, \dots, w_r\}$ attach $r$ leaves to $u$, and set $r_0 := \max(1, 4d - 7)$. If $B(f_{H_{r_0}^+}) = \Phi(H_{r_0})$ and $B(f_{H_{r_0}^+}|_{x_u = 0}) = \Phi(H_{r_0}) - 1$, then for **every $r \ge r_0$**:
> $$B(f_{H_r^+}) = C(f_{H_r^+}) = B_{\text{mon}}(f_{H_r^+}) = \Phi(H_r), \qquad B(f_{H_r^+}|_{x_u = 0}) = \Phi(H_r) - 1.$$

**Proof.**
Induct on $r \ge r_0$. For $r \ge r_0 + 1 \ge \max(2, 4d - 6)$, note $\nu(H_r) = \nu(G_0 - u) + 1$, so $\Phi(H_r) = \Phi(G_0 - u) + 3r + 2d$. Suppose $|C_1| \le \Phi(H_r) - 2 = \Phi(G_0 - u) + 3r + 2d - 2$ computes $F := f_{H_r^+}|_{x_u = 0}$.
1. Steps 1–2 of Theorem 1 / Lemma 4C yield $2r$ pairwise distinct fanout-1 gates $U = \{g_1, \dots, g_r, h_1, \dots, h_r\}$ and a $U$-avoiding path $P_i$ from each $h_i$ to `out`. Step 5 of Lemma 4C proves no $g_i$ can feed any $g_j$ ($j \neq i$).
2. Under $\sigma = (x_1 = \dots = x_r = 0, e_1 = \dots = e_r = 1)$, clause $u$ vanishes and the $d$ edges of $G_0$ at $u$ become duplicates (`+d`), so $B(F|_{\sigma}) \ge d + \Phi(G_0 - u)$. Hence at most $|C_1| - B(F|_{\sigma}) \le 3r + (d - 2)$ gates of $C_1$ can die under $\sigma$ (slack $s := d - 2$).
3. Partition $\{g_1, \dots, g_r\} = G_{\text{out}} \sqcup G_{\text{in}}$, where $g_i \in G_{\text{out}}$ sends at least one wire outside $U$. Suppose $a$ of those wires enter $S^* \cup W$ and $b$ enter $S' \setminus S^*$ ($a + b = |G_{\text{out}}|$). Wire-counting into $S^* \cup W$ gives $r + |S^*| + a \le 2|S^*| + |W| \implies |S^*| + |W| \ge r + a$, while the $b$ distinct wires into $S' \setminus S^*$ require $|S' \setminus S^*| \ge \lceil b / 2 \rceil$ (each gate has $\le 2$ inputs). Thus total deaths are at least
   $$2r + (r + a) + \lceil b / 2 \rceil \;\ge\; 3r + \lceil |G_{\text{out}}| / 2 \rceil \;\le\; 3r + (d - 2) \;\Longrightarrow\; |G_{\text{out}}| \;\le\; 2d - 4.$$
4. Every $g_i \in G_{\text{in}}$ sends all outgoing wires into $\{h_1, \dots, h_r\}$, which have only $r$ non-$e_k$ input slots total. Hence at most $r - |G_{\text{in}}| = |G_{\text{out}}|$ gates of $G_{\text{in}}$ can have $\text{fo}_{C_1}(g_i) \ge 2$, leaving at least
   $$|G_{\text{in}}| - |G_{\text{out}}| \;=\; r - 2|G_{\text{out}}| \;\ge\; (4d - 6) - (4d - 8) \;=\; 2$$
   distinct indices $i_1, i_2 \in \{1, \dots, r\}$ with $\text{fo}_{C_1}(g_{i_t}) = 1$ into $h_{i_t}$, forcing $h_{i_t} = e_{i_t} \lor (x_{i_t} \land A_{i_t})$ ($t = 1, 2$). Setting all $d$ edges of $G_0$ at $u$ and all $e_k$ ($k \notin \{i_1, i_2\}$) to $0$, and all other switches and edges of $G_0 - u$ to $1$, Step 7 of Lemma 4C yields the directed cycle $h_{i_2} \leadsto g_{i_1} \to h_{i_1} \leadsto g_{i_2} \to h_{i_2}$ in $C_1$, contradiction! $\blacksquare$

### Corollary 10A (ALL Protected $K_4 \cdot T$ Graphs — Every Tree Glued to $K_4$, $d = 3$ Hub)
Combining Theorem 10 ($d = 3$, $r_0 = 5$), Theorem 1 (tree peeling), $K_4^+ = 13$, and our five independently kernel-verified formal `FC` certificates `K4_1w0_x0` (`>= 15`, `1,186` steps), `K4_2w0_x0` (`>= 18`, `3,548` steps), `K4_3w0_x0` (`>= 21`, `10,437` steps), `K4_4w0_x0` (`>= 24`, `35,613` steps), and `K4_5w0_x0` (`>= 27`, `136,204` steps), **every** graph $G = K_4 \cdot T$ obtained by gluing any tree $T$ at any vertex to a vertex of $K_4$ satisfies $B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G)$.

---

## 7. New 32-Core Symmetry-Reduced Kernel-Verified Landmark Polyhedra

Using our 32-core 1-WL + individualization-refinement canonical-hashing `FC` prover (`export_batch1_polyhedra.cpp`, `export_batch2_recursive.cpp`, `export_batch3_k4t_and_compact.cpp`, strictly preserving the `fc1.depends_on(v2) && fc2.depends_on(v1)` soundness guard on `F1_PAIR_CC` and replaying concrete un-canonicalized DAGs 100% compatible with untouched `verify_fc_kernel.py`), our independent zero-dependency Python kernels ([verify_all_climber_certs.py](../verifiers/climber/verify_all_climber_certs.py) and [verify_batch3.py](../verifiers/climber/verify_batch3.py)) verified **`1,123,479` formal `FC` derivation steps** (`EXIT 0`, 0 unguarded steps, negative regression test passed), unconditionally certifying **nine new landmark polyhedra** up to **25 variables**:

| Protected Graph $G^+$ | $(|V|, |E|, \nu)$ | Vars | Proof Strategy & Kernel-Verified Certificates | Total Steps | **Exact $B = C = B_{\text{mon}}$** |
|---|---:|---:|---|---:|---:|
| **$W_5^+$** (5-wheel) | $(6, 10, 3)$ | 16 | Thm 5: `COVER_W5 >= 15` (`1,905`) + 2 edge orbits (`2,612`, `1,262`) | `5,779` | **$22$** |
| **$\text{Octahedron}^+$** ($K_{2,2,2}$) | $(6, 12, 3)$ | 18 | Direct single cert `Oct_p >= 26` (`119,491`); **or** compact Thm 5B: `COVER_Oct_5B >= 18` (`10,329`) + `Oct_minus_e_p >= 24` (`39,601`) + $W_4^+ = 18$ | `49,930` *(compact)* / `119,491` *(direct)* | **$26$** |
| **$K_{3,4}^+$** | $(7, 12, 3)$ | 19 | Direct single cert `K34_p >= 27` (`166,626`); **or** compact Thm 5B: `COVER_K34_5B >= 18` (`3,304`) + `K34_minus_e_p >= 25` (`43,020`) + `K24_p >= 19` (`5,017`) + $K_{3,3}^+ = 20$ | `51,341` *(compact)* / `166,626` *(direct)* | **$27$** |
| **$W_6^+$** (6-wheel) | $(7, 12, 3)$ | 19 | Direct single cert `W6_p >= 27` (`89,749`); **or** Hybrid Thm 5/5B: `COVER_W6_5B >= 18` + `W6_x0_0 >= 25` + 2 edge + 1 vertex orbit | `83,524` *(hybrid)* / `89,749` *(direct)* | **$27$** |
| **$M_8^+$** (Möbius ladder) | $(8, 12, 4)$ | 20 | Thm 5: `COVER_M8 >= 18` (`5,851`) + 2 edge orbits (`5,161`, `3,489`) | `14,501` | **$27$** |
| **$\text{Grid}_{3\times 3}^+$** | $(9, 12, 4)$ | 21 | Hybrid Thm 5/5B: `COVER_Grid3x3 >= 17` (`655`) + `Grid3x3_x4_0 >= 26` (`982`) + 2 edge orbits (`1,860`, `1,655`) + 2 vertex orbits (`256`, `280`) | **`5,688`** | **$28$** |
| **$(Q_3 + \text{space\_diag})^+$** | $(8, 13, 4)$ | 21 | Pure-kernel recursive Thm 5 / 5B closure bundle (`3 Thm5B + 1 Thm5 + 15 Direct`, 0 human peels) | `67,173` | **$29$** |
| **$(Q_3 + \text{face\_diag})^+$** | $(8, 13, 4)$ | 21 | Pure-kernel recursive Thm 5 / 5B closure bundle (`4 Thm5 + 2 Thm5B + 34 Direct`, 0 human peels) | `166,844` | **$29$** |
| **$\text{Petersen}^+$** | $(10, 15, 5)$ | **25** | Recursive Thm 5 closure bundle (`10 Thm5 + 13 Direct` certs + `14` verified Thm 1 / Thm 8 pseudoforest leaves) | `88,465` | **$34$** |
| **$K_4 + r w_0|_{x_0 = 0}$** ($r=1..5$) | $(5..9, 7..11)$ | 12..20 | Direct base certs closing **all $K_4 \cdot T$** via Theorem 10 (`1,186 + 3,548 + 10,437 + 35,613 + 136,204`) | `186,988` | **$12 + 3r$** |

Additionally, bare `COVER(5-Prism) >= 23` (`21,890` steps, `sha256=65a218b2bb63138c...`) and bare `COVER(Grid3x4) >= 25` (`5,490` steps, `sha256=092d93c67e9b1102...`) are kernel-verified.

---

## 8. Scope Boundaries, Candid Negative Findings & Provenance

- **Basis boundary:** All results hold strictly in De Morgan bases $B$ (`FC`/`U_2`), $C$, and $B_{\text{mon}}$; they do **not** apply to $B_2$ (`XOR`/`XNOR`).
- **Candid open boundaries:**
  - **$K_6^+$ ($\Phi = 32$):** Our `FC` rule set exhausts without proving `32` (`25,110` nodes, `11.1 s`) because bare `COVER(K_6)` only reaches `23` (`UB_match - 3`). The solver reaches `31` (`21,885` nodes, `1.56M` concrete steps — not re-verified in Python due to file size; not claimed as kernel-verified). Exact $B(K_6^+) \in \{31, 32\}$ remains open.
  - **General cactus graphs & all-$k$ $3 \times k$ grids:** All pseudoforests (Thm 8), all roses + hub tree (Thm 9(1)), all barbells (Thm 9(2)), all $K_4 \cdot T$ (Cor 10A), and $\text{Grid}_{3\times 3}^+ = 28$ are proved, while arbitrary multi-cut-vertex cycle chains (e.g. $C_4 \cdot C_4 \cdot C_4$) and $3 \times k$ grids for $k \ge 4$ remain open.
  - **Pinning without leaf neighbors (Theorem 7 vs. unicyclic obstructions):** In Theorem 7, the direct-leaf-neighbor condition ensures every $u \in S$ has a private leaf for the multi-vertex leaf-matching upper bound $B_{\text{mon}}(f_{T^+}|_{x_S = 0}) \le \Phi(T) - |S|$ and closes Case 2 unpinning cleanly (on trees, single-vertex pinning still achieves $\Phi(T) - 1$ even without a leaf neighbor, e.g. $B(f_{(\text{subdiv } K_{1,3})^+}|_{x_0 = 0}) = 14 = \Phi - 1$). On unicyclic graphs, by contrast, pinning a non-hub cycle vertex genuinely drops by $2$: $B(f_{(C_4 + w_0)^+}|_{x_2 = 0}) = 10 = \Phi - 2$.
- **Verification commands & archive locations:**
  - Human-proof verifier: `python3 .../scratch/climber/verify_climber_human_proofs.py` (`EXIT 0`: Lemma P4, Thms 5B & 6–10 across 48 trees $n \le 8$, 214 valid $(T,S)$ pairs, 498 hairy cycles $m \le 8$, 77 roses, 10 barbells, $d \le 20$ wire-counting).
  - Shared certificate & exporter archive (all `.cert` files, `manifest.json`s, and `export_batch{1,2,3}*.cpp`): `verifiers/climber/{certs_batch1,certs_batch2,certs_batch3}` (distributed in the `v1.0.0` GitHub Release tarball)
  - Kernel verifiers (run against shared archive):
    - `verify_all_climber_certs.py` → `verify_all_climber_certs.log` (`724,316` steps, `EXIT 0`, `sha256=57520b6a179a1b7157e9f8e039485ce1faafbf7d44d07f71dbc5bdf7f03f0be4`)
    - `verify_batch3.py` → `verify_batch3.log` (`399,163` steps incl. `K24_p >= 19`, `COVER_Grid3x4_25` & `COVER_Prism5`, exact $\Phi$ & full Thm 5B edge/vertex orbit closure, `EXIT 0`, `sha256=af2d6b4e965ad8f2012688d95da309c013709cbe7738f9ce232c4c506ab6d7b8`)
    - Total verified formal `FC` steps: **`1,123,479`** (`EXIT 0`).

