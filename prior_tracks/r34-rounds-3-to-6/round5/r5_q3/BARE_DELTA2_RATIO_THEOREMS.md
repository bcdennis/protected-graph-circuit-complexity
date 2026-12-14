# Sharp Bare-vs-$\mathrm{UB}_{\mathrm{match}}$ Ratios for $\delta(G) \ge 2$ and 2-Connected Bare Graphs

For any simple bare graph $G = (V, E)$ (no loops, multi-edges, or isolated vertices), define the R34 edge-cover monotone CNF
$$f_G(\mathbf{y}) = \bigwedge_{v \in V} \bigvee_{e \ni v} y_e, \qquad \mathrm{UB}_{\mathrm{match}}(G) = 2|E| - 1 - \nu(G),$$
where $\nu(G)$ is the maximum matching size of $G$. We study the ratio $\rho(G) = B(f_G) / \mathrm{UB}_{\mathrm{match}}(G)$ across $\delta(G) = 1$, $\delta(G) \ge 2$ (disconnected and connected), and 2-connected graphs.

---

## Theorem 1 ($\delta(G) = 1$ Collapses to $0$, Not Just $1/2$)

With leaves ($\delta(G) = 1$), $\rho(G)$ is **not** bounded below by $1/2$:
- **Stars $K_{1, m}$ ($m \ge 2$):** $|E| = m$, $\nu = 1$, $\mathrm{UB}_{\mathrm{match}} = 2m - 2$, $f_{K_{1,m}} = \bigwedge_{i=1}^m y_i$ (read-once), so $B = B_{\mathrm{mon}} = m - 1$ and $\rho(K_{1,m}) = 1/2$.
- **Clique Coronas $G_n = K_n \circ K_1$ ($n \ge 3$):** Attach one pendant leaf edge $\ell_v$ to every vertex $v \in V(K_n)$. Then $|V| = 2n$, $|E| = \binom{n}{2} + n$, and $\nu(G_n) = n$ (the $n$ leaf edges form a perfect matching), so
  $$\mathrm{UB}_{\mathrm{match}}(G_n) = 2\left(\binom{n}{2} + n\right) - 1 - n = n^2 - 1.$$
  However, every leaf vertex gives a unit clause $(\ell_v)$, forcing $\ell_v = 1$ for all $v \in V(K_n)$, which subsumes all $n$ clique-vertex clauses! Hence $f_{G_n} = \bigwedge_{v=1}^n \ell_v$ (all $\binom{n}{2}$ clique edges are inessential!), so $B(G_n) = B_{\mathrm{mon}}(G_n) = n - 1$, and
  $$\rho(K_n \circ K_1) = \frac{n - 1}{n^2 - 1} = \frac{1}{n + 1} \xrightarrow{n \to \infty} 0.$$
Thus $\delta(G) \ge 2$ is strictly necessary for ANY positive lower bound on $\rho(G)$. $\square$

---

## Theorem 2 (Universal Strict $> 1/2$ Barrier for All Simple $\delta(G) \ge 2$ Bare Graphs)

For **every** simple bare graph $G = (V, E)$ with $\delta(G) \ge 2$, even over the full binary basis $B_2$ (with XOR):
1. **Every edge $e = (u, v) \in E$ is essential in $f_G$:** Set all edges incident to $u$ to $0$ and all other edges to $1$. Then $u$ is uncovered ($f_G = 0$). Flipping $e = (u, v)$ to $1$ covers both $u$ and $v$; every other vertex $w \notin \{u, v\}$ has $\deg_G(w) \ge 2$ and (by simplicity) at most one edge to $u$, hence retains at least one incident edge at $1$. Thus $f_G = 1$, proving $e \in \mathrm{ess}(f_G)$.
2. **Essential-variable lower bound:** Every binary circuit computing $f_G$ must connect all $|E|$ essential inputs into a single output, so $B_{B_2}(f_G) \ge |E| - 1$.
   - If $|V| \ge 4$, then $\delta(G) \ge 2$ forces $\nu(G) \ge 2$ (a connected component with $\ge 4$ vertices and $\delta \ge 2$ contains a path on 4 vertices, or there are $\ge 2$ components each with an edge), hence
     $$\frac{B_{B_2}(f_G)}{\mathrm{UB}_{\mathrm{match}}(G)} \ge \frac{|E| - 1}{2|E| - 1 - \nu(G)} \ge \frac{|E| - 1}{2|E| - 3} > \frac{1}{2}.$$
   - The only simple $\delta \ge 2$ graph with $|V| = 3$ is $K_3$ ($\nu = 1$, $\mathrm{UB}_{\mathrm{match}} = 4$), where the bound above gives only $2/4 = 1/2$. But $f_{K_3} = (a \lor b)(b \lor c)(a \lor c)$ is not read-once (majority), so $B_{B_2}(f_{K_3}) \ge |E| = 3$ and $\rho(K_3) = 3/4 > 1/2$.
3. **Universal Fanout-1 Bound:** Let $F_1(C) = \{e \in E : \mathrm{fo}_C(e) = 1\}$ be the fanout-1 inputs in any $B_2$-circuit $C$ of size $s$ computing $f_G$. Counting total input slots of $s$ binary gates ($2s = \sum_{e \in E} \mathrm{fo}_C(e) + \sum_{g \ne \text{out}} \mathrm{fo}_C(g) \ge |F_1| + 2(|E| - |F_1|) + (s - 1)$) yields:
   $$B_{B_2}(f_G) \ge 2|E| - 1 - |F_1(C)|.$$
   Compare directly with $\mathrm{UB}_{\mathrm{match}}(G) = 2|E| - 1 - \nu(G)$: beating $\mathrm{UB}_{\mathrm{match}}(G)$ requires strictly more than $\nu(G)$ fanout-1 edges ($|F_1(C)| > \nu(G)$)! $\square$

---

## Theorem 3 ($C_4$ is the UNIQUE Connected Simple $\delta(G) \ge 2$ Read-Once Bare Graph)

Among all connected simple bare graphs $G$ with $\delta(G) \ge 2$, $B_{B_2}(f_G) = |E| - 1$ holds **if and only if** $G \cong C_4$ (where $B(C_4) = B_{\mathrm{mon}}(C_4) = 3$, $\mathrm{UB}_{\mathrm{match}}(C_4) = 5$, $\rho(C_4) = 3/5 = 0.600$).

**Proof.** Any binary circuit of size $|E| - 1$ on $|E|$ essential variables is a tree (read-once formula); for a monotone function $f_G$, every read-once $B_2$ formula is necessarily a monotone read-once formula over $\{\land, \lor\}$ (since every leaf has fanout 1, its polarity is fixed by monotonicity). Since $G$ is simple with $\delta(G) \ge 2$, the vertex clauses $\mathcal{C} = \{C_v : v \in V\}$ are pairwise incomparable (no subsumption, no unit clauses). Because $G$ is connected, the clause-variable co-occurrence graph is connected, so $f_G$ cannot decompose as $f_A \land f_B$ over disjoint variable sets. By Gurvich's characterization of read-once monotone CNFs, $f_G$ must decompose as $f_G = f_A \lor f_B$ over a nontrivial partition $E = E_A \sqcup E_B$, with minimal CNF clause sets $\mathcal{C}_A, \mathcal{C}_B$ such that
$$\mathcal{C} = \{C_a \cup C_b : C_a \in \mathcal{C}_A,\ C_b \in \mathcal{C}_B\}, \qquad |V| = |\mathcal{C}_A| \cdot |\mathcal{C}_B|.$$
Every variable $e \in E_A$ appears in at least one clause of $\mathcal{C}_A$, hence in at least $|\mathcal{C}_B|$ clauses of $\mathcal{C}$. Since every edge of a simple graph appears in **exactly 2** vertex clauses, $|\mathcal{C}_B| \le 2$; symmetrically $|\mathcal{C}_A| \le 2$. Because $|\mathcal{C}_A| \cdot |\mathcal{C}_B| = |V| \ge 3$, both must equal $2$, so $|V| = 4$. Furthermore, each edge $e \in E_A$ occurs in 1 clause of $\mathcal{C}_A$ and both clauses of $\mathcal{C}_B$, and vice versa, so $G$ is a spanning subgraph of $K_{2,2} = C_4$; $\delta(G) \ge 2$ forces $G \cong C_4$. $\square$

**Corollary:** For EVERY connected simple bare graph $G \not\cong C_4$ with $\delta(G) \ge 2$, $B_{B_2}(f_G) \ge |E|$.

---

## Theorem 4 (Sharp $\delta(G) \ge 2$ Landscape & Correction on $C_4$-Windmills)

| Regime ($\delta(G) \ge 2$) | Graph / Infinite Family | $|V|$ | $|E|$ | $\nu$ | $\mathrm{UB}_{\mathrm{match}}$ | Exact / UB $B$ | Ratio $\rho(G)$ | Status |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **2-connected** | **$C_4$** | 4 | 4 | 2 | 5 | **3** | **3/5 = 0.6000** | Tier A (EXACT; unique RO!) |
| **Disconnected** | **$k \cdot C_4$** ($k \ge 1$) | $4k$ | $4k$ | $2k$ | $6k-1$ | **$4k-1$** | **$(4k-1)/(6k-1) \to 2/3$** | Tier A (EXACT $\forall k \ge 1$!) |
| **Connected (1-conn.)** | **`Two_C4_bridge`** ($C_4 - e - C_4$) | 8 | 9 | 4 | 13 | **11** | **11/13 = 0.8462** | **Tier A (EXACT, audited #13!)** |
| **Connected (1-conn.)** | **`C4_bridge_crown(m)`** ($C_4$ + $m$ bridged $C_4$'s at 1 vtx) | $4m+4$ | $5m+4$ | $2m+2$ | $8m+5$ | $\le 7m+4$ | **$\le (7m+4)/(8m+5) \to 7/8$** | Verified UB ($m=1,2$ TT + $\forall m$) |
| **Connected (1-conn.)** | **`C4_bridge_star(m)`** ($m \ge 2$ bridged $C_4$'s to 1 hub) | $4m+1$ | $5m$ | $2m$ | $8m-1$ | $\le 7m-1$ | **$\le (7m-1)/(8m-1) \to 7/8$** | Verified UB ($m=2$ TT + $\forall m$) |
| **Connected (1-conn.)** | **`C4_bridge_K3`** ($C_4 - e - K_3$) | 7 | 8 | 3 | 12 | $\le 11$ | $\le 11/12 = 0.9167$ | Verified UB ($2^8$ TT) |
| **Connected (1-conn.)** | **`C_4`-windmill $D_4^{(m)}$** ($m$ $C_4$'s sharing 1 hub) | $3m+1$ | $4m$ | $m+1$ | $7m-2$ | $m=2$: $10 \le B \le 12$ | **Does NOT hit 2/3!** | Corrected (see note below) |

### Important Structural Note on $C_4$-Windmills vs Disjoint $k \cdot C_4$
- Each petal $C_4^{(i)}$ of $D_4^{(m)}$ (hub $0$, edges $a_i, b_i, c_i, d_i$) has 3 non-hub clauses $P_i = (a_i \lor b_i) \land (b_i \lor c_i) \land (c_i \lor d_i)$ requiring **4 gates** (unlike full $C_4$ which needs only 3 gates!), while `UB_match` is $7m - 2$. For $m = 2$, `v4_FC` proves $B(D_4^{(2)}) \ge 10$ (so $\rho \ge 10/12 = 5/6 > 2/3$!), and extensive MON/FC SA found no 11-gate circuit.
- The asymptotic **$2/3$** ratio with $\delta(G) = 2$ is achieved cleanly by **disjoint** $k \cdot C_4$ ($B = B_{\mathrm{mon}} = 4k - 1$, $\mathrm{UB}_{\mathrm{match}} = 6k - 1$, ratio $(4k - 1)/(6k - 1) \to 2/3$).
- **Exhaustive small-graph audit ($|V| \le 6$):** Across ALL **76** non-isomorphic connected $\delta(G) \ge 2$ simple graphs on $|V| \le 6$ (including all 45 with $|E| \le 9$, audited in MON and FC), **$C_4$ is the ONLY graph beating $\mathrm{UB}_{\mathrm{match}}$**, and **no 2-connected bare graph other than $C_4$ is known to beat $\mathrm{UB}_{\mathrm{match}}$ at all** (open question: does ANY 2-connected bare graph $G \not\cong C_4$ have $B(f_G) < \mathrm{UB}_{\mathrm{match}}(G)$?).
