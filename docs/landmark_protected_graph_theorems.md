# Climbing the Protected-Graph Circuit Complexity Ladder: Exact Full-`FC` Theorems for All Forests, All $\Delta \le 2$ Graphs, All Single-Hub Unicyclic Graphs, and Certified Landmark Polyhedra

> [!IMPORTANT]
> **Executive Summary (Five New Exact Results in Full De Morgan Basis $B$, $C$, and $B_{\text{mon}}$):**
> Extending our Milestone 1 resolution of Colin N. Kupitz's all-$k$ ladder/pendant problem ($B(F_k) = 7k - 5$, $B(P_k) = 7k - 2$, see [all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md)), we establish the **exact** matching-factorization circuit complexity
> $$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G) := 2|E(G)| + |V(G)| - 1 - \nu(G)$$
> across **three new infinite graph families** (with purely human, zero-computer proofs) and **eight landmark non-trivial protected graphs** (certified by an independent, zero-dependency LCF-style Python proof kernel across `22,424` formal inference steps):
> 1. **Theorem 1 (Universal Protected Star-Attachment Theorem):** For *every* simple graph $T_0$ and vertex $p \in V(T_0)$, attaching a new vertex $u$ to $p$ with $r \ge 1$ leaves adds **exactly $+3r + 2$** gates in $B, C, B_{\text{mon}}$ (via a new **Fanout-1 Constant-Propagation Wire-Counting Method**).
> 2. **Theorem 2 (All Protected Trees & Forests):** $B(f_{T^+}) = C(f_{T^+}) = B_{\text{mon}}(f_{T^+}) = \Phi(T)$ for **every forest $T$** of arbitrary degree, depth, and component count.
> 3. **Theorem 3 (All Protected $\Delta(G) \le 2$ Graphs):** $B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G)$ for **every path $P_n$, every even or odd cycle $C_n$ ($n \ge 3$), and every disjoint union** of isolated vertices, paths, and cycles.
> 4. **Theorem 4 (All Single-Hub Unicyclic Graphs $C_m \cdot T$):** $B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G)$ for **every cycle $C_m$ ($m \ge 3$) glued at one vertex to an arbitrary tree $T$** (via an Even-Cycle Corner-Pin Lemma, Generalized Degree-2 Pendant Double-Kill, and a **Zero-Slack DAG-Cycle Contradiction**).
> 5. **Theorem 5 (`COVER(G) -> f_{G^+}` `+1` Amplification Metatheorem & Certified Landmark Polyhedra):** For any $\delta(G) \ge 2$ graph whose edge-deleted subgraphs satisfy $\Phi$, proving bare $B(\text{COVER}(G)) \ge 2|E| - 2 - \nu(G) = \text{UB}_{\text{match}} - 1$ immediately implies $B(f_{G^+}) = \Phi(G)$. Combined with kernel-verified formal certificates, this unconditionally proves:
>    - **$B(Q_3^+) = 27$** (3-cube, 20 variables), **$B((Q_3 - e)^+) = 25$**, **$B(K_5^+) = 22$**, **$B(K_{3,3}^+) = 20$**, **$B(\text{Prism}^+) = 20$**, **$B(W_4^+) = 18$**, **$B(K_{2,3}^+) = 14$**, **$B(K_4^+) = 13$**.
>    - Plus on bare $\text{COVER}(Q_3)$ ($18 \le B(\text{COVER}(Q_3)) \le 19$): **234 of 264** first-gate polarities (all 198 non-`(1,1)` polarities plus all 30 `Skew` and `Antipodal` positive `OR` pairs) are eliminated in full `FC`, leaving only the `Adjacent` and `Parallel` positive-`OR` orbits (and we exhibit an explicit 13-gate monotone circuit proving $B(\text{Q3\_adj00}) = 13$ exactly).

---

## 1. Model, Conventions, and Explicit Scope Boundaries

- **Models:**
  - $B(f)$ (`FC` / $U_2$): minimum number of 2-input De Morgan gates $(\pm w_1)\,\text{op}\,(\pm w_2)$ ($\text{op} \in \{\land, \lor\}$, input/output negations free).
  - $C(f)$: minimum number of `AND`/`OR`/`NOT` gates; $B_{\text{mon}}(f)$: minimum number of monotone 2-input `AND`/`OR` gates.
  - Because $B(f) \le C(f) \le B_{\text{mon}}(f)$, proving lower bounds in $B$ and matching upper bounds in $B_{\text{mon}}$ settles exact complexity simultaneously in all three bases.
- **Functions:** For a simple graph $G = (V, E)$ with maximum matching number $\nu(G)$:
  - Protected vertex-cover CNF: $f_{G^+}(\mathbf{x}, \mathbf{e}) = \bigwedge_{u \in V} \big(x_u \lor \bigvee_{e \ni u} e\big)$ on $|V| + |E|$ variables.
  - Bare vertex-cover CNF: $\text{COVER}(G)(\mathbf{e}) = f_{G^+}|_{\mathbf{x} = \mathbf{0}} = \bigwedge_{u \in V} \big(\bigvee_{e \ni u} e\big)$ on $|E|$ variables.
  - **Universal Monotone Upper Bound:** For every simple graph $G$ with $\nu(G)$ matching edges $M = \{e_1, \dots, e_\nu\}$:
    - Each matched pair $e_i = (u_i, v_i)$ computes $(x_{u_i} \lor \bigvee_{e \ni u_i, e \neq e_i} e) \land (x_{v_i} \lor \bigvee_{e \ni v_i, e \neq e_i} e)$ ORed with $e_i$ using $d(u_i) + d(v_i)$ gates (`(d(u_i)-1) + (d(v_i)-1) + 2`).
    - Each unmatched vertex $w$ computes its clause in $d(w)$ gates (`d(w) + 1` literals).
    - Combining all $|V| - \nu(G)$ factors with $|V| - \nu(G) - 1$ `AND` gates uses $\sum_{v \in V} d(v) + |V| - \nu(G) - 1 = 2|E| + |V| - 1 - \nu(G) = \Phi(G)$ monotone gates.
    - Thus **$B(f_{G^+}) \le C(f_{G^+}) \le B_{\text{mon}}(f_{G^+}) \le \Phi(G)$ holds for every simple graph $G$**.
- **Explicit non-claims & scope boundaries:**
  - All lower bounds hold in the De Morgan bases $B, C, B_{\text{mon}}$; they do **not** apply to the full 16-gate binary basis $B_2$ allowing `XOR`/`XNOR`.
  - The general protected-graph conjecture $B(f_{G^+}) = \Phi(G)$ for *all* graphs $G$ remains **open** (e.g., general multi-hub unicyclic graphs, general planar/grid graphs such as $3 \times k$ grids, and $Q_d^+$ for $d \ge 4$ are not settled here).
  - Bare $B(\text{COVER}(Q_3)) \in \{18, 19\}$ and 4-variable 3-SAT $C(S_4) \in [50, 56]$ remain open; our result narrows `COVER(Q_3)` at 18 gates to 2 edge-pair orbits (`Adjacent` and `Parallel`).
  - **No Lean 4 / Coq toolchain is installed in this environment** (`which lean lake coqc` absent); accordingly, no Lean-compiled proof is claimed. Instead, all computer-assisted base lemmas for Theorem 5 are exported as formal derivation DAGs and independently checked by a zero-dependency Python LCF-style proof kernel ([verify_fc_kernel.py](../verifiers/milestone2/verify_fc_kernel.py)), and all human proofs (Theorems 1–4 and the Theorem 5 metatheorem) are verified on finite instances and witnesses by [verify_milestone2_human_proofs.py](../verifiers/milestone2/verify_milestone2_human_proofs.py). External peer review has not yet occurred.

---

## 2. Preliminary Structural Lemmas (Full `FC`)

We use the three standard `FC` rules (`PIN_1`, `SPLIT_2`, `ESS`/`NON_RO`, established in [all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md#L39-L44)) together with three short elementary lemmas:

### Lemma P1 (Disjoint Clause & Disjoint $K_2^+$ Conjunctions)
For any non-constant Boolean function $h$ on variables disjoint from $\{x, y, e\}$:
1. $B(h \land (x \lor e)) = B(h) + 2$.
2. $B(h \land f_{K_2^+}) = B(h \land (x \lor e) \land (y \lor e)) = B(h) + 3$.

**Proof.**
*(1)* Upper bound is immediate (`+2`). Suppose $|C| \le B(h) + 1$ computes $H = h \land (x \lor e)$. Since $H|_{x=0} = h \land e$ has $B(h \land e) \ge B(h) + 1$ (`PIN_1(e=1)`), setting $x = 0$ kills at most $1$ gate, forcing $\text{fo}_C(x) = 1$ into gate $g_x$ with controlling value $x = 1$. Since $H|_{x=1} = h$ is non-constant, $g_x \neq \text{out}$, so setting $x = 1$ kills $g_x$ and a successor $s_x$ ($\ge 2$ gates), leaving $\le B(h) - 1 < B(h)$, contradiction.
*(2)* Upper bound is immediate ($e \lor (x \land y)$ ANDed with $h$: `+3`). For the lower bound, $x$ is essential in $h \land (x \lor e) \land (y \lor e)$, and setting $x = 1$ yields $h \land (y \lor e)$. Thus `PIN_1(x = 1)` and Part (1) give $B(h \land f_{K_2^+}) \ge 1 + (B(h) + 2) = B(h) + 3$. $\square$

### Lemma P2 (The 3-Cofactor Lemma for Protected Graphs)
Let $G$ be any simple graph in which every connected component has at least $3$ vertices (equivalently, no isolated vertices and no isolated $K_2$ components). Then for every pair of distinct variables $(p, q)$ of $f_{G^+}$, **no three of the four cofactors** $f_{G^+}|_{p=a,\, q=b}$ ($a, b \in \{0, 1\}$) are identical. Consequently, in every `FC` circuit $C$ computing $f_{G^+}$, **every topologically first gate $g^*(p, q)$ has at least one input variable $v \in \{p, q\}$ with $\text{fo}_C(v) \ge 2$**.

**Proof.**
If $\text{fo}_C(p) = \text{fo}_C(q) = 1$ at $g^*(p, q)$, then $f_{G^+}$ depends on $(p, q)$ only through the 2-input De Morgan gate $g^*(p, q)$, which is constant on three of the four pairs $(a, b) \in \{0, 1\}^2$, making three cofactors identical. We rule out three identical cofactors for all three variable-pair types:
1. **Two switches $(x_u, x_v)$ ($u \neq v$):** Setting all edges to $0$ and all other switches to $1$ yields $x_u \land x_v$, separating $(1, 1)$ (`1`) from $(1, 0), (0, 1), (0, 0)$ (`0`). Since $u$ and $v$ do not form an isolated vertex or isolated $K_2$, at least one of them — say $u$ — has a neighbor $w \notin \{u, v\}$. Setting $e_{uw} = 1$, all other edges to $0$, and all other switches to $1$ covers $u$ via $e_{uw}$ and yields $x_v$, giving $(0, 1) \mapsto 1 \neq 0 \mapsto (1, 0)$. Hence $(1, 1), (0, 1), (1, 0)$ are pairwise distinct, so at most two cofactors can agree.
2. **Two edges $(e_1, e_2)$ ($e_1 \neq e_2$):** Since $G$ is simple, pick $u \in e_1 \setminus e_2$ and $v \in e_2 \setminus e_1$. Setting $x_u = 0$, all other switches to $1$, and all other edges to $0$ yields $e_1$; setting $x_v = 0$, all other switches to $1$, and all other edges to $0$ yields $e_2$. Together these separate all four pairs $(0,0), (1,0), (0,1), (1,1)$.
3. **Switch and edge $(x_u, e)$:**
   - If $u \in e = (u, v)$: setting $x_v = 0$, other switches to $1$, other edges to $0$ yields $e$ (separating $e=1$ from $e=0$ for both values of $x_u$); setting all other switches to $1$ and other edges to $0$ yields $x_u \lor e$, separating $(1, 0)$ (`1`) from $(0, 0)$ (`0`). Only $(1, 1)$ and $(0, 1)$ agree.
   - If $u \notin e = (v, w)$: since $u$ is not isolated, pick an incident edge $e' \ni u$. At least one endpoint of $e$ — say $w$ — is not an endpoint of $e'$. Setting $x_w = 0$, $e' = 1$, all other switches to $1$, and other edges to $0$ covers $u$ via $e'$ and yields $e$; setting all other switches to $1$ and all edges except $e$ to $0$ yields $x_u$. Hence all four cofactors are pairwise distinct. $\square$

### Lemma P3 (Minimum-Circuit Fanout-2 First-Gate Elimination)
In any minimum `FC` circuit $C$ computing a function $f$ of size $|C| \ge 2$, let $g^*$ be a topologically first gate with inputs $(p, q)$ and let $a \in \{0, 1\}$ be the controlling value of $p$ at $g^*$. If $f|_{p=a}$ is non-constant and $\text{fo}_C(p) \ge 2$, then setting $p = a$ eliminates **at least $3$ gates** of $C$.

**Proof.**
Since $f|_{p=a}$ is non-constant, $g^* \neq \text{out}$, so $g^*$ has a direct successor $s^*$. Since $\text{fo}_C(p) \ge 2$, $p$ feeds another gate $h \neq g^*$. If $h \neq s^*$, then $\{g^*, s^*, h\}$ are 3 distinct dying gates. If $h = s^*$ and $\text{fo}_C(g^*) \ge 2$, pick $s^{**} \in \text{out}_C(g^*) \setminus \{s^*\}$; then $\{g^*, s^*, s^{**}\}$ are 3 distinct dying gates. Finally, if $h = s^*$ and $\text{fo}_C(g^*) = 1$, then $s^*$ computes a function of $(p, q)$ that is constant at $p = a$ (as both $g^*$ and $p$ are constant at $p = a$). Every such 2-variable Boolean function is computable by $\le 1$ De Morgan gate, so replacing $s^*$ and deleting $g^*$ strictly shrinks $C$, contradicting minimality. $\square$

---

## 3. Theorem 1: Universal Protected Star-Attachment Theorem (Full `FC`)

> **Theorem 1 (Universal Protected Star-Attachment Theorem).**
> Let $T_0$ be **any** simple graph (including $T_0 = K_1$, where $B(f_{K_1^+}) = 0$) and let $p \in V(T_0)$. For any integer $r \ge 1$, let $G_r = T_0 + (p - u) + \{w_1, \dots, w_r\}$ attach a new vertex $u$ to $p$ via edge $e_p = (p, u)$ and attach $r$ new leaf vertices $w_1, \dots, w_r$ to $u$ via edges $e_i = (u, w_i)$ ($1 \le i \le r$). Write $B_T := B(f_{T_0^+})$. Then for **every $r \ge 1$**:
> $$B(f_{G_r^+}) = B_T + 3r + 2, \qquad B(f_{G_r^+}|_{x_u = 0}) = B_T + 3r + 1.$$
> In particular, if $B(f_{T_0^+}) = B_{\text{mon}}(f_{T_0^+}) = \Phi(T_0)$, then $B(f_{G_r^+}) = C(f_{G_r^+}) = B_{\text{mon}}(f_{G_r^+}) = \Phi(G_r) = \Phi(T_0) + 3r + 2$.

**Proof.**
*Upper bounds:* Given a $B_T$-gate circuit for $f_{T_0^+}$, replace $x_p \leftarrow x_p \lor e_p$ (`+1`); compute $e_1 \lor (x_1 \land (x_u \lor e_p \lor e_2 \lor \dots \lor e_r))$ using $r + 2$ gates (`r` `OR`s for the sum, `1` `AND`, `1` `OR` with $e_1$; omit $x_u$ when $x_u = 0$, saving 1 gate); compute $(x_i \lor e_i)$ for $2 \le i \le r$ (`r - 1` gates); and `AND` all $r + 1$ top factors (`r` gates). Total: $B_T + 1 + (r + 2) + (r - 1) + r = B_T + 3r + 2$ (and $B_T + 3r + 1$ when $x_u = 0$).

*Lower bounds (induction on $r \ge 1$):* Notice $B(f_{G_r^+}) \ge 1 + B(f_{G_r^+}|_{x_u = 0})$ by `PIN_1(x_u = 0)`, so proving **$B(f_{G_r^+}|_{x_u = 0}) \ge B_T + 3r + 1$** proves both statements simultaneously (using `B(f_{G_r^+}) = B_T + 3r + 2` in the inductive hypothesis).

- **Base case ($r = 1$):** Here $G_1 = T_0 + (p - u - w_1)$ is a $P_2$-tail, and
  $$F_1 := f_{G_1^+}|_{x_u = 0} = (x_1 \lor e_1) \land (e_p \lor e_1) \land T_0^+(x_p \leftarrow x_p \lor e_p).$$
  Variable $x_1$ is essential in $F_1$ (at $e_1 = 0, e_p = 1$, all $T_0$-switches $= 1$), and both $F_1|_{x_1 = 0}, F_1|_{x_1 = 1}$ depend on $e_1$ (hence are non-constant):
  - At $x_1 = 0$: $F_1|_{x_1 = 0} = e_1 \land T_0^+(x_p \leftarrow x_p \lor e_p)$. Pin $e_1 = 1$ (`+1`), then $e_p = 0$ (`+1`, essential at $x_p = 0$, all $T_0$-edges incident to $p$ set to $0$, all other $T_0$-switches $= 1$), leaving $T_0^+$. Thus $B(F_1|_{x_1 = 0}) \ge B_T + 2$.
  - At $x_1 = 1$: $F_1|_{x_1 = 1} = (e_p \lor e_1) \land T_0^+(x_p \leftarrow x_p \lor e_p)$. Pin $e_p = 0$ (`+1`, essential at $e_1 = 0$, all $T_0$-switches $= 1$), leaving $e_1 \land T_0^+$, then pin $e_1 = 1$ (`+1`), leaving $T_0^+$. Thus $B(F_1|_{x_1 = 1}) \ge B_T + 2$.

  By `SPLIT_2(x_1)`, $B(F_1) \ge (B_T + 2) + 2 = B_T + 4 = B_T + 3(1) + 1$, and `PIN_1(x_u = 0)` gives $B(f_{G_1^+}) \ge B_T + 5$.

- **Inductive step ($r - 1 \to r$, $r \ge 2$):** Assume $B(f_{G_{r-1}^+}) = B_0 := B_T + 3r - 1$ and $B(f_{G_{r-1}^+}|_{x_u = 0}) = B_0 - 1 = B_T + 3r - 2$. Suppose for contradiction that an `FC` circuit $C_1$ computes
  $$F_r := f_{G_r^+}|_{x_u = 0} = \Big(\bigwedge_{i=1}^r (x_i \lor e_i)\Big) \land \Big(e_p \lor \bigvee_{i=1}^r e_i\Big) \land T_0^+(x_p \leftarrow x_p \lor e_p)$$
  with $|C_1| \le B_0 + 1 = B_T + 3r$.

  **Step 1 (Extract $2r$ pairwise distinct fanout-1 gates).**
  - For every $i \in \{1, \dots, r\}$, $F_r|_{x_i = 1} \equiv f_{G_{r-1}^+}$ (with $e_i$ playing the role of $x_u$), which is non-constant of size $B_0$. Since $|C_1| \le B_0 + 1$, setting $x_i = 1$ kills at most 1 gate, forcing **$\text{fo}_{C_1}(x_i) = 1$** into a unique non-output gate $g_i$ with **controlling value $x_i = 0$** (up to free output negation, $g_i = x_i \land A_i$).
  - For every $i \in \{1, \dots, r\}$, $F_r|_{e_i = 0} = x_i \land (f_{G_{r-1}^+}|_{x_u = 0})$, so `PIN_1(x_i = 1)` gives $B(F_r|_{e_i = 0}) \ge 1 + (B_0 - 1) = B_0$. Setting $e_i = 0$ kills at most 1 gate, forcing **$\text{fo}_{C_1}(e_i) = 1$** into a unique non-output gate $h_i$ with **controlling value $e_i = 1$** (up to free output negation, $h_i = e_i \lor B_i$).
  - The $2r$ gates $U := \{g_1, \dots, g_r, h_1, \dots, h_r\}$ are **pairwise distinct**:
    - $g_i \neq g_j$ ($i \neq j$): otherwise $g_i = x_i \land x_j$ would equate $(x_i, x_j) = (1, 0)$ and $(0, 1)$, contradicted at $e_i = 0, e_j = 1$, all other variables $= 1$ ($F_r = 1$ vs $0$).
    - $h_i \neq h_j$ ($i \neq j$): otherwise $h_i = e_i \lor e_j$ would equate $(e_i, e_j) = (1, 0)$ and $(0, 1)$, contradicted at $x_i = 0, x_j = 1$, all other variables $= 1$ ($F_r = 1$ vs $0$).
    - $g_i \neq h_i$: otherwise $g_i = x_i \land \neg e_i$ would equate $(x_i, e_i) = (0, 0)$ and $(1, 1)$, contradicted with all other variables $= 1$ ($F_r = 0$ vs $1$).
    - $g_i \neq h_j$ ($i \neq j$): otherwise $g_i = x_i \land \neg e_j$ would equate $(x_i, e_j) = (0, 0)$ and $(1, 1)$, contradicted at $e_i = 0$, all other variables $= 1$ ($F_r = 0$ vs $1$).

  **Step 2 ($U$-avoiding paths from every $h_i$ to `out`).**
  Fix $i \in \{1, \dots, r\}$, and consider the partial assignment $\tau_i$ setting $x_j = 0, e_j = 1$ for all $j \neq i$, and $x_i = 0$. Under $\tau_i$, every gate in $U \setminus \{h_i\}$ receives its controlling value and becomes constant. Since $r \ge 2$, at least one $j \neq i$ has $e_j = 1$ (satisfying clause $u$), so $F_r|_{\tau_i} = e_i \land T_0^+(x_p \leftarrow x_p \lor e_p)$, which still depends on $e_i$ (at all $T_0$-switches $= 1$). Because $e_i$ enters $C_1$ solely through $h_i$ and every gate in $U \setminus \{h_i\}$ is constant under $\tau_i$, **there exists a directed path $P_i$ in $C_1$ from $h_i$ to `out` containing no gate of $U \setminus \{h_i\}$**.

  **Step 3 (Constant-Propagation Wire-Counting under $\sigma$).**
  Apply the assignment $\sigma := (x_1 = \dots = x_r = 0,\; e_1 = \dots = e_r = 1)$ to $C_1$. Then
  $$F_r|_{\sigma} = T_0^+(x_p \leftarrow x_p \lor e_p),$$
  which is non-constant (depends on $e_p$) and satisfies $B(F_r|_{\sigma}) \ge B_T + 1$ (`PIN_1(e_p = 0)`).

  Let $S \subseteq V(C_1)$ be the set of all gates in $C_1$ that evaluate to a constant function under $\sigma$ (so $U \subseteq S$ and $\text{out} \notin S$), let $S' := S \setminus U$, and let $W \subseteq V(C_1) \setminus S$ be the set of all non-constant gates (under $\sigma$) having at least one input wire from $S$. Every gate in $S$ becomes constant under $\sigma$, and every gate $w \in W$ has exactly one constant input wire (from $S$) and one non-constant input wire (otherwise $w \in S$), so every gate in $U \cup S' \cup W$ is eliminated under $\sigma$.

  Let $S^* \subseteq S'$ be the subset of gates $s \in S'$ that have a directed path in $C_1$ to `out` avoiding $U$.
  - For each $i \in \{1, \dots, r\}$, let $v_i$ be the immediate successor of $h_i$ on $P_i$. Since $P_i$ avoids $U \setminus \{h_i\}$ and $C_1$ is acyclic, $v_i \notin U$; since $v_i$ receives $h_i \in S$, either $v_i \in S^*$ (if $v_i \in S$) or $v_i \in W$ (if $v_i \notin S$).
  - For each $s \in S^*$, let $u_s$ be the immediate successor of $s$ on a $U$-avoiding path from $s$ to `out`. Again $u_s \notin U$ and $u_s$ receives $s \in S$, so $u_s \in S^* \cup W$.

  Because $\{h_1, \dots, h_r\}$ and $S^*$ are disjoint subsets of $S$, the $r + |S^*|$ directed wires $\{(h_i \to v_i)\}_{i=1}^r \cup \{(s \to u_s)\}_{s \in S^*}$ have pairwise distinct sources in $S$ and therefore occupy **$r + |S^*|$ distinct input slots** of gates in $S^* \cup W$ receiving wires from $S$. On the other hand, each gate in $S^*$ has at most $2$ input slots total and each gate in $W$ has at most $1$ input slot from $S$. Hence:
  $$r + |S^*| \;\le\; 2|S^*| + |W| \quad \Longrightarrow \quad |S^*| + |W| \;\ge\; r.$$
  Since $U, S^*, W$ are pairwise disjoint and $S^* \subseteq S'$, at least $|U| + |S^*| + |W| \ge 2r + r = 3r$ gates of $C_1$ are eliminated under $\sigma$, yielding an `FC` circuit for $F_r|_{\sigma}$ of size
  $$\le |C_1| - 3r \;\le\; (B_T + 3r) - 3r \;=\; B_T \;<\; B_T + 1 \;\le\; B(F_r|_{\sigma}),$$
  contradiction! $\blacksquare$

---

## 4. Theorem 2: Exact `FC` Complexity of ALL Protected Trees and Forests

> **Theorem 2 (All Protected Trees & Forests).**
> For **every** forest $T = (V, E)$ (every tree and every disjoint union of trees),
> $$B(f_{T^+}) = C(f_{T^+}) = B_{\text{mon}}(f_{T^+}) = \Phi(T) := 2|E(T)| + |V(T)| - 1 - \nu(T).$$

**Proof.**
Upper bound $B_{\text{mon}}(f_{T^+}) \le \Phi(T)$ holds for all graphs. We prove $B(f_{T^+}) \ge \Phi(T)$ by induction on $|V(T)|$:
1. **Isolated vertex $v \in V(T)$:** If $|V(T)| = 1$, $f_{K_1^+} = x_v$ has $B = 0 = \Phi(K_1)$. If $|V(T)| \ge 2$, $f_{T^+} = x_v \land f_{(T - v)^+}$, so `PIN_1(x_v = 1)` gives $B(f_{T^+}) \ge B(f_{(T - v)^+}) + 1 = \Phi(T - v) + 1 = \Phi(T)$.
2. **Connected component $T_1 \cong K_2$:** If $T = K_2$, `ESS` gives $B(f_{K_2^+}) \ge 3 - 1 = 2 = \Phi(K_2)$. If $T = T_0 \sqcup K_2$ ($T_0$ non-empty), Lemma P1(2) gives $B(f_{T^+}) = B(f_{T_0^+}) + 3 = \Phi(T_0) + 3 = \Phi(T)$.
3. **Connected component $T_1 \cong K_{1, r}$ ($r \ge 2$):** Pick one leaf $w_0$ of $T_1$ and set $T_0' := (T - T_1) \sqcup \{w_0\}$. Then $T = G_{r-1}(T_0')$ (attaching the center $u$ to $p = w_0$ with the remaining $r - 1 \ge 1$ leaves). By Theorem 1 and induction on $T_0'$,
   $$B(f_{T^+}) = B(f_{T_0'^+}) + 3(r - 1) + 2 = \Phi(T_0') + 3r - 1 = \Phi(T),$$
   since $|E(T)| = |E(T_0')| + r$, $|V(T)| = |V(T_0')| + r$, and $\nu(T) = \nu(T_0') + 1$.
4. **Connected component $T_1$ of diameter $\ge 3$:** Root $T_1$ at an endpoint of a longest path in $T_1$, and let $u$ be a deepest non-leaf vertex of $T_1$. Since $\text{diam}(T_1) \ge 3$, $u$ has a unique parent $p$ and $r \ge 1$ leaf children $w_1, \dots, w_r$. Setting $T_0 := T - \{u, w_1, \dots, w_r\}$, we have $T = G_r(T_0)$ with $\nu(T) = \nu(T_0) + 1$ (any matching uses at most one edge at $u$, and $(u, w_1)$ extends any maximum matching of $T_0$). By Theorem 1,
   $$B(f_{T^+}) = B(f_{T_0^+}) + 3r + 2 = \Phi(T_0) + 3r + 2 = \Phi(T). \quad \blacksquare$$

---

## 5. Theorem 3: Exact `FC` Complexity of ALL Protected $\Delta(G) \le 2$ Graphs

> **Theorem 3 (All Protected $\Delta(G) \le 2$ Graphs).**
> For **every** simple graph $G = (V, E)$ with maximum degree $\Delta(G) \le 2$ (every path, every even or odd cycle $C_n$ ($n \ge 3$), and every disjoint union of isolated vertices, paths, and cycles),
> $$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G) := 2|E(G)| + |V(G)| - 1 - \nu(G).$$

**Proof.**
Suppose for contradiction that $G$ is a counterexample with minimum $|V(G)| + |E(G)|$, and let $C$ be a minimum `FC` circuit for $f_{G^+}$ with $|C| \le \Phi(G) - 1$.
1. **Every vertex has degree $2$:** Isolated vertices are excluded by `PIN_1` (as in Theorem 2). If $G$ had a leaf $w$ with neighbor $u$, then $d(u) \in \{1, 2\}$: if $d(u) = 1$, $\{u, w\}$ is a $K_2$ component (excluded by Lemma P1(2)); if $d(u) = 2$, $u$ has another neighbor $p \neq w$, so $G = G_1(G - \{u, w\})$ (excluded by Theorem 1, $r = 1$). Thus every component of $G$ is a cycle $C_m$ ($m \ge 3$).
2. **Every edge has fanout $1$:** Deleting any edge $e \in E(G)$ turns its cycle $C_m$ into $P_m$, preserving $\nu(C_m) = \lfloor m/2 \rfloor = \nu(P_m)$ for both even and odd $m \ge 3$. Thus $f_{G^+}|_{e = 0} = f_{(G - e)^+}$ has complexity $\Phi(G - e) = \Phi(G) - 2$ by minimality. Setting $e = 0$ eliminates $\ge \text{fo}_C(e)$ gates, so $(\Phi(G) - 1) - \text{fo}_C(e) \ge \Phi(G) - 2 \implies \mathbf{\text{fo}_C(e) = 1}$.
3. **Every switch satisfies $B(f_{G^+}|_{x_u = a}) \ge \Phi(G) - 3$ for both $a \in \{0, 1\}$:** Fix $u \in V(G)$ on cycle $C_m$ with neighbors $v_1, v_2$ and edges $e_1 = (u, v_1), e_2 = (u, v_2)$; let $e_3 = (v_1, w)$ be the other edge at $v_1$ ($w \neq u$). Note $\Phi(G - u) = \Phi(G) - 4$ if $m$ is even and $\Phi(G) - 5$ if $m$ is odd, so always $\Phi(G - u) \ge \Phi(G) - 5$.
   - At $x_u = 1$: edges $e_1, e_2$ appear only in clauses $v_1, v_2$ (as duplicates of $x_{v_1}, x_{v_2}$); pinning $e_1 = 0$ then $e_2 = 0$ (`+2`) leaves $f_{(G - u)^+}$. Hence $B(f_{G^+}|_{x_u = 1}) \ge 2 + \Phi(G - u) \ge \Phi(G) - 3$.
   - At $x_u = 0$: pin $x_{v_1} = 1$ (`+1`, essential at $e_1 = e_3 = 0, e_2 = 1$, all other switches $= 1$). Then $e_1$ appears only in clause $u$ (restoring $x_u$) and $e_3$ appears only in clause $w$; pinning $e_3 = 0$ (`+1`) leaves $f_{(G - v_1)^+}$. Hence $B(f_{G^+}|_{x_u = 0}) \ge 2 + \Phi(G - v_1) \ge \Phi(G) - 3$.
4. **First-gate contradiction:** Let $g^*(p, q)$ be any topologically first gate of $C$. Since every component of $G$ has $\ge 3$ vertices, Lemma P2 forces at least one input — say $p$ — to have $\text{fo}_C(p) \ge 2$. By Step 2, $p$ cannot be an edge, so $p = x_u$ for some $u \in V(G)$. Let $a \in \{0, 1\}$ be the controlling value of $x_u$ at $g^*$. By Lemma P3, setting $x_u = a$ kills $\ge 3$ gates of $C$, yielding an `FC` circuit for $f_{G^+}|_{x_u = a}$ of size $\le (\Phi(G) - 1) - 3 = \Phi(G) - 4 < \Phi(G) - 3 \le B(f_{G^+}|_{x_u = a})$, contradiction! $\blacksquare$

---

## 6. Theorem 4: Exact `FC` Complexity of ALL Single-Hub Unicyclic Graphs ($C_m \cdot T$)

> **Theorem 4 (All Single-Hub Unicyclic Graphs).**
> Let $G = C_m \cdot T$ be obtained by taking **any** cycle $C_m$ ($m \ge 3$, even or odd) and **any** tree $T$, and identifying one vertex of $T$ with one vertex $v \in V(C_m)$. Then:
> $$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G) := 2|E(G)| + |V(G)| - 1 - \nu(G).$$

The proof reduces $C_m \cdot T$ to $C_m + \{w_1, \dots, w_r\}$ ($r \ge 0$ leaves directly attached to $v \in C_m$) via Theorem 1, then closes all $r \ge 0$ using three lemmas (Lemmas 4A, 4B, 4C):

### Lemma 4A (Even-Cycle Corner-Pin Bound: $B(f_{C_{2k}^+}|_{x_0 = 0}) = 5k - 2$, All $k \ge 2$)
Label $C_{2k}$ cyclically as $0 - 1 - \dots - (2k - 1) - 0$ with edges $e_i = (i, i + 1 \bmod 2k)$. Define $L_k := f_{C_{2k}^+}|_{x_0 = 0, x_1 = 0}$.
- **Claim 1:** $B(L_k) \ge 5k - 4$ for all $k \ge 2$ (and in fact $B(L_k) \ge 5k - 3$ for all $k \ge 3$).
  - *Base ($k = 2$):* $L_2 = (e_3 \lor e_0)(e_0 \lor e_1)(x_2 \lor e_1 \lor e_2)(x_3 \lor e_2 \lor e_3)$ is isomorphic to $K(F_1)$ (6 essential variables, non-read-once by [all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md#L82)), so `NON_RO` gives $B(L_2) \ge 6 = 5(2) - 4$.
  - *Step ($k \ge 3$):* Apply `SPLIT_2(x_2)` to $L_k$ (essential at $e_1 = e_2 = 0, e_0 = e_3 = 1$, all other switches $= 1$; both branches depend on $e_0$):
    - *Branch $x_2 = 1$:* Pin $e_2 = 0$ (`+1`, duplicate of $x_3$); edge $e_1$ restores $x_1$, leaving $f_{P_{2k-1}^+}|_{x_0 = 0}$ on path $1 - 0 - (2k-1) - \dots - 3$, which is $G_1(P_{2k-3})|_{x_0 = 0}$. By Theorem 1 ($r = 1$) and Theorem 2, $B(f_{P_{2k-1}^+}|_{x_0 = 0}) = \Phi(P_{2k-3}) + 4 = (5k - 10) + 4 = 5k - 6$, so restoring $e_2$ gives $B(L_k|_{x_2 = 1}) \ge 5k - 5$.
    - *Branch $x_2 = 0$:* Pin $x_3 = 1$ (`+1`, essential at $e_2 = e_3 = 0, e_0 = e_1 = 1$, all other switches $= 1$), then pin $e_3 = 0$ (`+1`, duplicate of $x_4$). Edge $e_2$ restores $x_2$, leaving $M_k := f_{P_{2k-1}^+}|_{x_0 = 0, x_1 = 0}$ on path $2 - 1 - 0 - (2k-1) - \dots - 4$. Apply `SPLIT_2(x_2)` (i.e. `SPLIT_2(e_2)`) to $M_k$:
      - At $x_2 = 0$: clause $2$ becomes unit clause $e_1$ (`PIN_1(e_1 = 1)`: $+1$), eliminating clause $1$, after which $e_0$ restores $x_0$, leaving $f_{P_{2k-3}^+}$ ($\Phi = 5k - 10$). Total $\ge 5k - 9$.
      - At $x_2 = 1$: $e_1$ restores $x_1$, leaving $f_{P_{2k-2}^+}|_{x_0 = 0} = G_1(P_{2k-4})|_{x_0 = 0}$. By Theorem 1 ($r = 1$) and Theorem 2, $B(f_{P_{2k-2}^+}|_{x_0 = 0}) = \Phi(P_{2k-4}) + 4 = (5k - 13) + 4 = 5k - 9$.
      - Thus `SPLIT_2(x_2)` yields $B(M_k) \ge 5k - 7$, and restoring $x_3, e_3$ yields $B(L_k|_{x_2 = 0}) \ge 5k - 5$.
    - Combining both branches via `SPLIT_2(x_2)` gives $B(L_k) \ge 5k - 3 \ge 5k - 4$.
- **Claim 2 ($B(f_{C_{2k}^+}|_{x_0 = 0}) = 5k - 2$):** Apply `SPLIT_2(x_1)` to $f_{C_{2k}^+}|_{x_0 = 0}$:
  - At $x_1 = 0$: equals $L_k$, so $\ge 5k - 4$ by Claim 1.
  - At $x_1 = 1$: pin $e_1 = 0$ (`+1`); $e_0$ restores $x_0$, leaving $f_{P_{2k-1}^+}$ ($\Phi = 5k - 5$). Total $\ge 5k - 4$.
  Hence $B(f_{C_{2k}^+}|_{x_0 = 0}) \ge (5k - 4) + 2 = 5k - 2 = \Phi(C_{2k}) - 1$. $\square$

### Lemma 4B (Single Pendant on Any Even Cycle: $B(f_{(C_{2k} + w_1)^+}) = 5k + 2$, All $k \ge 2$)
Attach leaf $w_1$ (switch $p = x_{w_1}$, edge $b = (0, w_1)$) to vertex $0$ of $C_{2k}$. Write $B_0 = \Phi(C_{2k}) = 5k - 1$ and $R(\mathbf{z}') = f_{C_{2k}^+}|_{x_0 = 1}$. We show **$B(f_{(C_{2k} + w_1)^+}|_{x_0 = 0}) \ge B_0 + 2 = 5k + 1$** (which via `PIN_1(x_0 = 0)` also gives $B(f_{(C_{2k} + w_1)^+}) = 5k + 2$).

**Proof.**
Suppose $|C_1| \le B_0 + 1 = 5k$ computes $H = f_{(C_{2k} + w_1)^+}|_{x_0 = 0} = (p \lor b) \land (b \lor e_0 \lor e_{2k-1}) \land R(\mathbf{z}')$.
1. $H|_{p = 1} \equiv f_{C_{2k}^+}$ ($B_0 = 5k - 1$ by Theorem 3); $H|_{b = 0} = p \land f_{C_{2k}^+}|_{x_0 = 0}$ ($\ge 1 + (5k - 2) = B_0$ by Lemma 4A); $H|_{b = 1} = R(\mathbf{z}')$ satisfies $B(R) \ge 2 + \Phi(P_{2k - 1}) = 5k - 3 = B_0 - 2$ (pinning $e_0 = e_{2k-1} = 0$).
2. Exactly as in Steps 2–3 of Lemma 3 in [all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md#L128-L146) (verbatim, word-for-word!), we obtain $g_b = b \lor (p \land A)$ with $\text{fo}_{C_1}(g_p) = \text{fo}_{C_1}(g_b) = 1$, and an extracted circuit $C_R = C_1|_{b = 1}$ of exact size $|C_R| = 5k - 3$ computing $R(\mathbf{z}')$, containing a live wire $A$ satisfying $A(\mathbf{z}') = e_0 \lor e_{2k-1}$ whenever $R(\mathbf{z}') = 1$.
3. In $C_R$ ($|C_R| = 5k - 3$), pinning $e_0 = e_{2k-1} = 0$ leaves $P_{2k-1}^+$ ($5k - 5$), forcing $\text{fo}_{C_R}(e_0) = 1$ into $q_1 = e_0 \lor W_1$. Under $e_0 = 1$, clause $1 = (x_1 \lor e_0 \lor e_1)$ vanishes, so $R|_{e_0 = 1}$ is non-constant, independent of $x_1$, and satisfies $B(R|_{e_0 = 1}) \ge 2 + \Phi(P_{2k-2}) = 2 + (5k - 8) = 5k - 6 = |C_R| - 3$ (pinning $e_1 = e_{2k-1} = 0$).
4. With all unspecified switches and edges set to $1$, define the six witnesses on $\mathbf{z}'$:
   - $\alpha$: $e_0 = e_{2k-1} = 0$ ($R = 1$, $A$ flips $0 \to 1$ with $e_0 \implies W_1(\alpha) = 0$);
   - $\beta$: $x_1 = e_1 = e_0 = e_{2k-1} = 0$ ($R$ flips $0 \to 1$ with $e_0 \implies W_1(\beta) = 0$);
   - $\beta' = \beta \cup \{x_1 = 1\}$ ($W_1(\beta') = 0$);
   - $\mathbf{z}'_2 = \beta \cup \{e_{2k-1} = 1\}$ (since $e_{2k-1} = (0, 2k-1)$ is not incident to vertex $1$, $R$ still flips $0 \to 1$ with $e_0 \implies W_1(\mathbf{z}'_2) = 0$) and $\mathbf{z}'_3 = \mathbf{z}'_2 \cup \{x_1 = 1\}$ ($R = 1, e_{2k-1} = 1 \implies A(\mathbf{z}'_3) = 1$);
   - $\gamma$: $x_1 = 0, e_1 = 1, e_0 = e_{2k-1} = 0$ ($R = 1$, $A$ flips $0 \to 1$ with $e_0$).
5. Replacing $(r_k, b_{k-1}, x_{u_k}, t_{k-1})$ by $(e_0, e_{2k-1}, x_1, e_1)$, Steps 4–5 of Lemma 3 in [all_k_ladder_pendant_proof.md](all_k_ladder_pendant_proof.md#L147-L175) apply verbatim (Case 1 and Case 2 both force $\ge 4$ deaths under $(e_0 = 1, x_1 \in \{0, 1\})$, leaving $\le 5k - 7 < 5k - 6$), contradiction! $\square$

### Lemma 4C (Zero-Slack Degree-2 Multi-Leaf DAG-Cycle Theorem)
Let $G_0$ be any simple graph and $u \in V(G_0)$ a vertex of degree $d_{G_0}(u) = 2$ (neighbors $v_1, v_2$, edges $e_L = (u, v_1), e_R = (u, v_2)$). For $r \ge 1$, let $H_r := G_0 + \{w_1, \dots, w_r\}$ attach $r$ leaves to $u$. If $B(f_{(G_0 - u)^+}) = \Phi(G_0 - u)$ and the $r = 1$ base satisfies $B(f_{H_1^+}) = \Phi(H_1)$ and $B(f_{H_1^+}|_{x_u = 0}) = \Phi(H_1) - 1$, then for **every $r \ge 1$**:
$$B(f_{H_r^+}) = \Phi(H_r), \qquad B(f_{H_r^+}|_{x_u = 0}) = \Phi(H_r) - 1.$$

**Proof.**
Induct on $r \ge 1$ ($r = 1$ is given). For $r \ge 2$, note $\nu(H_r) = \nu(H_{r-1}) = \nu(G_0 - u) + 1$, so $\Phi(H_r) = \Phi(H_{r-1}) + 3 = \Phi(G_0 - u) + 3r + 4$. Suppose for contradiction that an `FC` circuit $C_1$ computes $F := f_{H_r^+}|_{x_u = 0}$ with $|C_1| \le \Phi(H_r) - 2 = \Phi(G_0 - u) + 3r + 2$.
1. Exactly as in Theorem 1 Steps 1–2, we obtain $2r$ pairwise distinct fanout-1 gates $U = \{g_1, \dots, g_r, h_1, \dots, h_r\}$ ($g_i = x_i \land A_i$ with ctrl $0$, $h_i = e_i \lor B_i$ with ctrl $1$), and a $U$-avoiding path $P_i$ from each $h_i$ to `out`.
2. Under $\sigma := (x_1 = \dots = x_r = 0,\; e_1 = \dots = e_r = 1)$, clause $u$ vanishes while $e_L, e_R$ remain in clauses $v_1, v_2$, so `PIN_1(e_L = 0)` + `PIN_1(e_R = 0)` gives:
   $$B(F|_{\sigma}) \;\ge\; 2 + B(f_{(G_0 - u)^+}) \;=\; 2 + \Phi(G_0 - u) \;=\; \Phi(H_r) - 3r - 2.$$
3. Let $S, S', S^*, W$ be defined as in Theorem 1 Step 3. Wire-counting gives $|S^*| + |W| \ge r$, so at least $|U| + |S'| + |W| = 2r + |S' \setminus S^*| + |S^*| + |W| \ge 3r$ gates die under $\sigma$. Since $|C_1| - B(F|_{\sigma}) \le 3r$ (**zero slack!**), we must have **$|S' \setminus S^*| = 0$ ($S' = S^*$) and $|S^*| + |W| = r$**.
4. **No $g_i$ can send a wire outside $U$:** If any $g_i$ fed a gate $v \notin U$, then $v$ (receiving $g_i \in S$) would belong to $S' \cup W = S^* \cup W$, adding a $(r + |S^*| + 1)$-th distinct wire from $S$ into $S^* \cup W$ and forcing $|S^*| + |W| \ge r + 1$, contradiction. Thus $\text{out}_{C_1}(g_i) \subseteq U$ for all $i$.
5. **No $g_i$ can feed $g_j$ ($j \neq i$):** Suppose $g_j = x_j \land A_j$ with $A_j \in \{g_i, \neg g_i\}$. Since $g_i \to g_j$ and $x_j$ enters only $g_j$, acyclicity implies neither $g_i$ nor $A_i$ depends on $x_j$.
   - If $A_j = g_i$: setting $x_i = 0$ makes $g_i = 0 \implies g_j = 0$, cutting off $x_j$ from `out`, contradicting that $F|_{x_i = 0}$ depends on $x_j$ (at $e_i = 1, e_j = 0$, all other vars $= 1$).
   - If $A_j = \neg g_i$: at $e_i = e_j = 0, e_L = 1$, all other variables $= 1$, flipping $x_i$ ($0 \to 1$) at $x_j = 1$ flips $F$ ($0 \to 1$), forcing $A_i = 1$ (hence $g_i = 1$ whenever $x_i = 1$, independent of $x_j$); yet at $x_i = 1$, flipping $x_j$ ($0 \to 1$) flips $F$ ($0 \to 1$), forcing $\neg g_i = 1 \implies g_i = 0$, contradiction.
6. **Pigeonhole bijection $g_i \to h_i$:** Every $g_i$ ($i = 1, \dots, r$) is non-output and can feed only gates in $\{h_1, \dots, h_r\}$. Since each $h_k = e_k \lor B_k$ has only $1$ non-$e_k$ input slot, the $r$ gates $\{g_1, \dots, g_r\}$ have at most $r$ slots available in $\{h_1, \dots, h_r\}$, forcing **$\text{fo}_{C_1}(g_i) = 1$** and a bijection $g_i \mapsto h_{\pi(i)}$. If $\pi(i) = j \neq i$, setting $e_j = 1$ forces $h_j = 1$, cutting off $g_i$ (and hence $x_i$) from `out`, contradicting that $F|_{e_j = 1}$ depends on $x_i$. Thus $\pi(i) = i$ for every $i$. Moreover $h_i = e_i \lor \neg g_i$ is impossible (setting $x_i = 0$ makes $g_i = 0 \implies h_i = 1$, cutting off $e_i$, contradicting $F|_{x_i = 0} = e_i \land \dots$). Therefore, for every $i \in \{1, \dots, r\}$:
   $$h_i = e_i \lor g_i = e_i \lor (x_i \land A_i) \quad \text{with } \text{fo}_{C_1}(g_i) = 1.$$
7. **DAG-Cycle Contradiction ($h_2 \leadsto g_1 \to h_1 \leadsto g_2 \to h_2$):** Because $x_1$ enters only $g_1$, $e_1$ enters only $h_1$, and $g_1 \to h_1$, acyclicity guarantees wire $A_1$ (an input to $g_1$) depends on neither $x_1$ nor $e_1$. Consider the base assignment with $e_L = e_R = 0$, $e_3 = \dots = e_r = 0$, and all switches in $V(G_0) \setminus \{u\}$ and $x_2, \dots, x_r$ set to $1$:
   - With $e_2 = 1, e_1 = 0$: flipping $x_1$ ($0 \to 1$) flips $F$ ($0 \to 1$), forcing **$A_1 = 1$**.
   - With $e_2 = 0, x_1 = 1$: flipping $e_1$ ($0 \to 1$) flips $F$ ($0 \to 1$); since $h_1 = e_1 \lor (1 \land A_1) = e_1 \lor A_1$ and $e_1$ enters only $h_1$, this forces **$A_1 = 0$**.

   Because $A_1$ is independent of $(x_1, e_1)$ and the remaining coordinates differ only on $e_2$, $A_1$ depends on $e_2$. Since $e_2$ enters $C_1$ solely through $h_2$, there is a directed path $h_2 \leadsto g_1 \to h_1$ in $C_1$. By symmetry ($1 \leftrightarrow 2$), there is also a directed path $h_1 \leadsto g_2 \to h_2$, forming a directed cycle in the acyclic circuit $C_1$ — contradiction! $\square$

### Proof of Theorem 4 (Closing $C_m \cdot T$)
Repeatedly peel deepest non-leaf vertices of $T$ other than the hub $v \in V(C_m)$ using Theorem 1, reducing $G$ to $H_r = C_m + \{w_1, \dots, w_r\}$ ($r \ge 0$ leaves directly attached to $v$).
- $r = 0$: Theorem 3.
- $r = 1$, $m$ odd: $\nu(C_m + w_1) = \nu(C_m) + 1$, so $\Phi(H_1) = \Phi(C_m) + 2$; `PIN_1(e_1 = 0)` + `PIN_1(x_1 = 1)` gives $B(f_{H_1^+}) \ge \Phi(C_m) + 2 = \Phi(H_1)$, and `PIN_1(x_1 = 1)` on $f_{H_1^+}|_{x_v = 0}$ gives $B(f_{H_1^+}|_{x_v = 0}) \ge 1 + \Phi(C_m) = \Phi(H_1) - 1$.
- $r = 1$, $m$ even: Lemma 4B gives both $B(f_{H_1^+}) = \Phi(H_1)$ and $B(f_{H_1^+}|_{x_v = 0}) = \Phi(H_1) - 1$.
- $r \ge 2$ ($m$ even or odd): Lemma 4C (with $G_0 = C_m$, $G_0 - v = P_{m-1}$ proved by Theorem 2) gives $B(f_{H_r^+}) = \Phi(H_r)$. $\blacksquare$

---

## 7. Theorem 5: The `COVER(G) -> f_{G^+}` `+1` Amplification Metatheorem & Certified Landmark Polyhedra

> **Theorem 5 (`+1` Amplification Metatheorem, Full `FC`).**
> Let $G = (V, E)$ be a simple graph with minimum degree $\delta(G) \ge 2$ such that:
> 1. Every edge-deleted subgraph satisfies $B(f_{(G - e)^+}) = \Phi(G - e)$ ($\forall e \in E$); and
> 2. Bare vertex cover satisfies $B(\text{COVER}(G)) \ge 2|E| - 2 - \nu(G) = \text{UB}_{\text{match}}(\text{COVER}(G)) - 1$.
>
> Then **$B(f_{G^+}) = C(f_{G^+}) = B_{\text{mon}}(f_{G^+}) = \Phi(G) = 2|E| + |V| - 1 - \nu(G)$**.

**Proof (6 lines).**
Suppose an `FC` circuit $C$ computes $f_{G^+}$ with $|C| \le \Phi(G) - 1$.
1. **Every edge has fanout $1$:** For any $e \in E(G)$, $f_{G^+}|_{e = 0} = f_{(G - e)^+}$ has complexity $\Phi(G - e) \in \{\Phi(G) - 1, \Phi(G) - 2\}$. If $\Phi(G - e) = \Phi(G) - 1$, `PIN_1(e = 0)` immediately contradicts $|C| \le \Phi(G) - 1$; if $\Phi(G - e) = \Phi(G) - 2$, setting $e = 0$ leaves $\le (\Phi(G) - 1) - \text{fo}_C(e) \ge \Phi(G) - 2 \implies \mathbf{\text{fo}_C(e) = 1}$.
2. **Every switch has fanout $1$:** Fix any $u \in V(G)$ and set $x_u = 0$. For every subset $S \subsetneq V(G)$ with $w \notin S$, $x_w$ remains essential in $f_{G^+}|_{x_v = 0\,(\forall v \in S)}$: setting all edges incident to $w$ to $0$ and all edges not incident to $w$ to $1$ covers every vertex $v \neq w$ (since $\delta(G) \ge 2 \implies$ every $v \neq w$ has an incident edge not touching $w$) while reducing clause $w$ to $x_w$. Applying `PIN_1` sequentially to the remaining $|V| - 1$ switches $x_w = 0$ ($w \neq u$) yields:
   $$B(f_{G^+}|_{x_u = 0}) \;\ge\; (|V| - 1) + B(\text{COVER}(G)) \;\ge\; (|V| - 1) + (\Phi(G) - |V| - 1) \;=\; \Phi(G) - 2.$$
   Therefore $(\Phi(G) - 1) - \text{fo}_C(x_u) \ge \Phi(G) - 2 \implies \mathbf{\text{fo}_C(x_u) = 1}$.
3. **Instant contradiction:** Every variable of $f_{G^+}$ has $\text{fo}_C = 1$, contradicting Lemma P2 (since $\delta(G) \ge 2 \implies$ every component of $G$ has $\ge 3$ vertices)! $\blacksquare$

### Unconditionally Certified Exact Complexities (Kernel-Verified)

Using our audited formal `FC` certificate exporter ([export_fc_certificates.cpp](scratch/export_fc_certificates.cpp)) and our independent zero-dependency Python proof kernel ([verify_fc_kernel.py](../verifiers/milestone2/verify_fc_kernel.py), checking all `22,424` derivation steps and all `61` edge-deletion graph isomorphisms), Theorem 5 certifies:

| Protected Graph $G^+$ | $(|V|, |E|, \nu)$ | Vars | Bare `COVER` LB (cert steps) | Certified Edge-Deletion Orbits (steps) | **Exact $B = C = B_{\text{mon}}$** |
|---|---:|---:|---|---|---:|
| **$K_4^+$** | $(4, 6, 2)$ | 10 | $\ge 8$ (`82`) | 1 orbit: $(K_4 - e)^+ \ge 11$ (`31`) | **$13$** |
| **$K_{2,3}^+$** | $(5, 6, 2)$ | 11 | $\ge 8$ (`16`) | 1 orbit: $(K_{2,3} - e)^+ \ge 12$ (`21`) | **$14$** |
| **$W_4^+$** (4-wheel) | $(5, 8, 2)$ | 13 | $\ge 12$ (`244`) | 2 orbits: rim $\ge 16$ (`651`), spoke $\ge 16$ (`657`) | **$18$** |
| **$\text{Prism}^+$** | $(6, 9, 3)$ | 15 | $\ge 13$ (`421`) | 2 orbits: tri $\ge 18$ (`233`), rung $\ge 18$ (`172`) | **$20$** |
| **$K_{3,3}^+$** | $(6, 9, 3)$ | 15 | $\ge 13$ (`324`) | 1 orbit: $(K_{3,3} - e)^+ \ge 18$ (`233`) | **$20$** |
| **$K_5^+$** | $(5, 10, 2)$ | 15 | *(direct)* | Direct kernel-verified `FC` certificate (`13,651`) | **$22$** |
| **$(Q_3 - e)^+$** | $(8, 11, 4)$ | 19 | $\ge 16$ (`594`) | 4 orbits: adj (`1,231`), par (`313`), skew (`770`), anti (`299`) all $\ge 23$ | **$25$** |
| **$Q_3^+$** (3-cube) | $(8, 12, 4)$ | 20 | $\ge 18$ (`2,223`) | 1 orbit: $(Q_3 - e)^+ = 25$ (certified above) | **$27$** |

### Structural Narrowing on Bare $\text{COVER}(Q_3)$ ($18 \le B(\text{COVER}(Q_3)) \le 19$)

In any hypothetical 18-gate `FC` circuit $C$ computing $\text{COVER}(Q_3)$:
1. All `198` non-`(1,1)` first-gate polarities are eliminated directly by `FIRST_GATE` (`B(e=0) >= 16`, `B(e=1) >= 14`). Only positive `OR` pairs $g^* = e_1 \lor e_2$ survive, each forced to have $\text{fo}_C(e_1) = \text{fo}_C(e_2) = 2$ with second gates $h_1 = e_1 \lor B_1$ and $h_2 = e_2 \lor B_2$ (controlling value `1`).
2. Under $(e_1 = 0, e_2 = 0)$, at least **5** gates die (leaving $\le 13$ gates): if $g^* = 1$ does not control its successor $s^*$ (or shared gate $w$), then $g^* = 0$ controls $s^*$ (or $w$), killing $\{g^*, s^*, s^{**}, h_1, h_2\}$ (and if $g^* = 1$ controlled $s^*$, then $e_1 = 1$ would kill 5 gates leaving $13 < 14 = B(Q_3|_{e_1 = 1})$).
3. Kernel-verified certificates `COVER_Q3_skew >= 14` (`199` steps) and `COVER_Q3_anti >= 14` (`173` steps) therefore eliminate all `30` `Skew` and `Antipodal` positive `OR` pairs — **234 of 264 first gates killed**!
4. Only `Adjacent` (`24` pairs) and `Parallel` (`12` pairs) remain. Notably, `Q3_adj00` has **exact complexity $13$** (verified via an explicit 13-gate monotone circuit on all $2^{12}$ inputs in `verify_milestone2_human_proofs.py`), explaining why standard first-gate elimination stalls at $18$ on the `Adjacent` orbit.

---

## 8. Edge-Case Audit, Root-Cause Soundness Fixes, Candid Negative Findings & Provenance

### 8.1 Explicit Edge-Case, Soundness, and Failure-Assumption Audit

| Boundary / Obstruction / Failure Mode | Root Cause & Handling | Verified Scope / Candid Status |
|---|---|---|
| **Basis $B_2$ (`XOR`/`XNOR` allowed)** | **Out of scope (explicit failure assumption).** Controlling values fail for `XOR`/`XNOR`, breaking `SPLIT_2`, `F1_PAIR`, Lemma P3, and Wire-Counting. | Exact complexity proved strictly in $B$ (`FC`/`U_2`), $C$, and $B_{\text{mon}}$. |
| **Root-cause fix in `F1_PAIR_CC` kernel rule** | Unchecked `F1_PAIR_CC` (`B(fcc) >= need - 4`) is unsound when $s(g_1) = g_2$ (only 3 deaths `{g_1, g_2, s_2}`, as in Lemma 3 Step 2). Fixed at the root by requiring `fc1.depends_on(v2) && fc2.depends_on(v1)` (eliminating both $s(g_1)=g_2$ and $s(g_2)=g_1$) in **both** `export_fc_certificates.cpp` and `verify_fc_kernel.py`. Negative regression test in `verify_fc_kernel.py` Step 3 constructs a malformed unguarded `F1_PAIR_CC` certificate claiming $B \ge 4$ on the 3-gate function $(b \lor (p \land c)) \land (d \lor e)$ and asserts rejection. | All 21 certificates (`22,424` steps) pass with 0 unguarded steps; negative regression test passes (`[REGRESSION OK]`). |
| **Multi-hub unicyclic graphs (obstruction)** | Empirically probed $C_4 + w_0$ at opposite vertex $x_2 = 0$: `probe_hairy_cycles.cpp` showed $B(f_{(C_4+w_0)^+}|_{x_2 = 0}) \ge 11$ fails (only $\ge 10 = \Phi - 2$), blocking direct application of Generalized Lemma 3 to arbitrary multi-hub hairy cycles. | Theorem 4 is strictly scoped to **single-hub** unicyclic graphs $C_m \cdot T$; multi-hub unicyclic graphs remain open. |
| **Bare $\text{COVER}(Q_3)$ (`18` vs `19`) & `C(S_4)`** | 234 of 264 first gates are eliminated at 18, but `Adjacent` (`24`) and `Parallel` (`12`) survive because `B(Q3_adj00) = 13` is **exact** (explicit 13-gate monotone circuit verified on all $2^{12}$ inputs), matching $18 - 5 = 13$ with zero slack. | Bare $B(\text{COVER}(Q_3)) \in \{18, 19\}$ and $C(S_4) \in [50, 56]$ remain open; no claim of closing them is made. |
| **General protected-graph conjecture ($3 \times k$ grids, $Q_d^+$ $d \ge 4$)** | `Octahedron^+` (`26`) and `Grid3x3^+` (`28`) hit the `400,000`-node search cap in `probe_cycles_and_grids.cpp` (exit 0, `ok=0`). | Explicitly disclosed as open; no extrapolation beyond proved families and kernel-verified graphs. |
| **Disjoint stars & Theorem 1 base $T_0 = K_1$** | Disjoint $T_0 \sqcup K_{1,r}$ ($r \ge 2$) cannot pin $x_u = 0$ directly with slack 1 because $B(F|_{x_1=1}) = B_T + 3r - 3$ leaves slack 2; handled cleanly by rewriting $T_0 \sqcup K_{1,r} = G_{r-1}(T_0 \sqcup \{w_0\})$ in Theorem 2. At $T_0 = K_1$, $F_r|_{\sigma} = x_p \lor e_p$ remains non-constant ($B = 1 = B_T + 1$), so `out` $\notin S$ still holds. | Verified across all 48 non-isomorphic trees on $n \le 8$ (OEIS A000055) and multi-component forests. |
| **No Lean 4 / Coq toolchain locally** | `which lean lake coqc` absent in environment; no Lean proof was compiled or type-checked. | Finite instances & witnesses checked by `verify_milestone2_human_proofs.py`; all 21 computer-assisted certificates checked by independent zero-dependency Python kernel `verify_fc_kernel.py`; infinite inductions rest on human-checkable proofs in Sections 3–6 (not yet externally peer-reviewed). |

### 8.2 Exact Executed Verification Commands, Exit Codes, and SHA-256 Provenance

| Artifact / Log | Exact Executed Command | Exit | Scope | SHA-256 |
|---|---|---:|---|---|
| [verify_milestone2_human_proofs.py](../verifiers/milestone2/verify_milestone2_human_proofs.py) | `python3 .../verify_milestone2_human_proofs.py \| tee .../verify_milestone2_human_proofs.log` | `0` | 0 skipped; Thm 1–5 UBs (incl. $Q_3^+$ on all $2^{20}$ inputs), all 48 trees $n \le 8$, all witnesses, `Q3_adj00 = 13` on $2^{12}$ inputs | `96c1c3b5f99bc6a58a38df1e3831b8813c64ccdadf1946975311072ba332cf95` |
| [verify_milestone2_human_proofs.log](../verifiers/milestone2/verify_milestone2_human_proofs.log) | Output log of above | `0` | Full unfiltered output | `71a1622ca828dcb2ef090da01f5dac451ad61468508d4e456c7829aa84b4ca64` |
| [export_fc_certificates.cpp](scratch/export_fc_certificates.cpp) | `g++ -O3 -std=c++20 .../export_fc_certificates.cpp -o .../export_fc_certificates && .../export_fc_certificates` | `0` | Exports all 21 formal `FC` proof DAGs under `scratch/certs/` | `a195fcd815585625233b96750e503b1659f4a65552a31459b2e04e2db42029d5` |
| [verify_fc_kernel.py](../verifiers/milestone2/verify_fc_kernel.py) | `python3 .../verify_fc_kernel.py \| tee .../verify_fc_kernel.log` | `0` | Independent bottom-up check of all 21 certificates (`22,424` steps), all `61` edge-deletion graph isomorphisms, and negative `F1_PAIR_CC` soundness regression test | `8a0fb14bbd8f15c9927cd95dc3ba254e4bc1dc203132f64c1fb3c4159dfc3297` |
| [verify_fc_kernel.log](../verifiers/milestone2/verify_fc_kernel.log) | Output log of above | `0` | Full unfiltered kernel + regression output | `be8fa33d90e95c5a323eb169f023d4492000cf765fb9ba43eca7791f29e153f3` |
