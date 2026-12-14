# CU6 — Exact Asymptotic $\liminf$ of Bare $\delta \ge 2$ & 2-Connected Graph-Cover Ratios (Plus Finite Ladder Archival Disposition)

> **Continuation ID:** `CU6`  
> **Workstream:** Bare $\delta \ge 2$ / 2-Connected Asymptotic Ratio Extremals & Round-5 Finite Ladder Regression Disposition  
> **Primary Target Epistemic Tier:** **Tier A** (exact $2^{|E|}$ truth-table verification of every finite UB construction + exhaustive small-graph enumeration at $|V| = 7, 8$ + retained pure-v4 `r5_f7/` regression suite) and **Tier B** (audited analytical lower-bound / asymptotic ratio theorems over $B_2$, $U_2$, and monotone bases), with **Tier D** explicit demarcation of any residual open gap.  
> **Workspace Guardrail:** **NEVER** touch `/home/bcdennis/Projects/moustales`. Place all new Round-6 deliverables in a dedicated subdirectory under `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch` (e.g., relative `r6_delta2/`).

---

## 1. Header & Traceability Table

### Post-Mortem Coverage Matrix

| Item ID | Sub-Tag | Round-5 Post-Mortem Finding | CU6 Ownership & Deliverable | Target Tier |
|---|---|---|---|---|
| `6.5` | `[6.5]` | **True asymptotic $\liminf$ of $\rho(G) = B(f_G)/\mathrm{UB}_{\mathrm{match}}(G)$ over connected $\delta \ge 2$ and 2-connected bare graphs:** Round-5 proved the universal strict $> 1/2$ lower barrier (even over $B_2$), unique read-once $C_4$ ($3/5 = 0.600$), disconnected $k \cdot C_4 \to 2/3$, finite connected `Two_C4_bridge` $= 11/13 \approx 0.8462$, and asymptotic connected `C4_bridge_crown(m)` / `C4_bridge_star(m)` $\to 7/8 = 0.8750$, while finding **0** 2-connected bare graphs $G \not\cong C_4$ beating $\mathrm{UB}_{\mathrm{match}}$ (exhaustive on all 76 connected $\delta \ge 2$ graphs with $|V| \le 6$). A wide open band remains: `(1/2, 7/8]` for connected $\delta \ge 2$ and `(1/2, 1]` for 2-connected $G \not\cong C_4$. | Execute a synchronized two-track program: **(Track A)** exhaustive $|V|=7, 8$ 2-connected/$\delta \ge 2$ search + blocker-hypergraph / DNF-factoring infinite constructions testing whether connected $\delta \ge 2$ beats $7/8$ (or $11/13$) and whether ANY 2-connected $G \not\cong C_4$ beats $\mathrm{UB}_{\mathrm{match}}$; **(Track B)** fanout-1 structural lower-bound theory sharpening $B_{B_2}(f_G) \ge 2|E| - 1 - |F_1(C)|$ on $\delta \ge 3$, $C_4$-free, chordal, and 2-connected bare graphs to push the lower barrier strictly above $1/2$. | **Tier A** (exhaustive & $2^{|E|}$ UB checks) + **Tier B** (asymptotic / structural theorems) |
| `2.5` | `[2.5-archival]` | **Concrete v4 $F_8 = 51$ (`DDQ_opp(6) >= 41`) stalled at `1,732/1,740` FG cases:** Hit a structural v4 FG vocabulary negative-slack barrier on tight 29-var `x14 = 0` (`UB = 39`, proved `37`) and 28-var `x14 = 0, x26 = 0` (`UB = 37`); meanwhile $B(F_k) = 7k - 5\ \forall k \ge 1$ (including $F_8 = 51$) IS already proved symbolically by Theorem U2-A / Corollary U2-B (`U2_INF_LADDER_PROOF.md`). *(Note: `CU1` also tracks `[2.5]` from the Lean-4/journal narrative angle; CU6 owns the formal archival & regression-suite policy for `r5_f7/`.)* | Establish the explicit **Archival & Regression Disposition Policy** for `r5_f7/`: retain all 7 audited Tier-A pure-v4 certs up to $F_7 = 44$ as a permanent fast Tier-A concrete sanity regression in `verify_round5_all.sh` Stage 2, formally freeze standalone concrete v4 $F_8$ compute (zero wasted Round-6 hours), and define the exact reactivation trigger if a new rule from CU2/CU3 closes it for free. | **Tier A** (retained `F_7 = 44` regression) / Governance Policy |

### Why These Two Items Form One Cohesive Unit

CU6 closes out the **graph-theoretic extremal & archival perimeter** of the R34 Round-5 post-mortem so that zero open items are left orphaned: `[6.5]` is a pure structural graph-cover complexity problem (decoupled from Lean 4 formalization in CU1, protected-family mask-hoisting in CU2, `Q_4`/Petersen in CU3, full-$B_2$ SAT/LRAT in CU4, and `Q_3` FC in CU5) whose upper- and lower-bound techniques revolve around bare edge-cover hypergraphs, degree-2 propagation, and Theorem 2(3)'s fanout-1 bound; pairing it with `[2.5-archival]` gives a clean, auditable disposition for `r5_f7/` without contaminating any of the heavy-compute solver continuations.

---

## 2. Verified Ground-Truth Baseline

Every file path and SHA-256 digest below has been directly verified on disk against `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772`.

| Verified Ground-Truth Artifact | Role in CU6 Baseline | Full Disk SHA-256 |
|---|---|---|
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/r34_round5_infinite_ladder_summit.md` | Master Round-5 report (Breakthroughs #2 & #7, Tier-D open barriers) | `f97b6e5c7f10010908fe569dce4e7f4399982da28f16fd0cfd748a74f59d7513` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_ledger.md` | Hostile audit ledger (Section 1 `r5_f7/` SHA manifest, Section 8 bare $\delta \ge 2$ audit) | `eabd493c99a5bf9d76c2c5d2f1a8856aec5eac053e9acfa2c4c2eeec0d48d227` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/BARE_DELTA2_RATIO_THEOREMS.md` | Audited Theorems 1–4 ($\delta=1 \to 0$, $>1/2$ barrier, Fanout-1 bound, unique RO $C_4$, landscape table) | `13ae6e4a23d3cec312311d4810fc40e0e18ad0c461498596e1a15f9eda08ff3b` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_bare_delta2_theorems.py` | Pure-Python verifier (`76/76` connected $\delta \ge 2$ $|V| \le 6$ + all $2^{|E|}$ UB truth tables) | `6f109b9d33dd3f1c962d4a17e08168467e6b049d4b2e0ed003642d45176d3e05` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/certs_q3_r5/two_c4_bridge_fc_11.jsonl` | Pure-v4 FC cert proving $B_{\mathrm{FC}}(\mathrm{Two\_C4\_bridge}) = 11 < 13$ (exact `11/13`) | `ea206c95382b01541ea601aa89891505a69bd188ad3c0be536a2098a6f1d0ef6` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/README_R5_F7.md` | Exact documentation of `F_7 = 44` Tier-A chain & `1,732/1,740` concrete v4 `F_8` barrier | `51a71df32fbf4671ad9d5e05ad953d57df90701231f9f092379e6cb8f20a0726` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/climb_ladder_r5.cpp` | Reproducible pure-v4 emitter (`./climb 5` regenerates all 7 certs in ~50 s) | `281b2383e830ab7ae23b14b08e1771baed3caa5ce04513e12bc1ac03684840c6` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/dq_opp_4_fc_28.jsonl` | Tier-A pure-v4 cert: $DQ_{\mathrm{opp}}(4) = 28$ (`420` decls, `3,172` FG) | `a78f781b257a50ee90d61a03f04889bc7bfb394af486d218f9661edc38cbeccf` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/f6_fc_37.jsonl` | Tier-A pure-v4 cert: $F_6 = 37$ (`486` decls, `3,172` FG) | `7ad54d47ffb0fc18bb2806af8bdf4230e7f707192b8f4fc5cf18e29254c81fae` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/ddq_same_5_fc_34.jsonl` | Tier-A pure-v4 cert: $DDQ_{\mathrm{same}}(5) = 34$ (`2,921` decls, `20,016` FG) | `655332cde781bf0347ea24977351f56daefc79eab39650cd06eab02d4d013d75` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/dq_same_5_fc_35.jsonl` | Tier-A pure-v4 cert: $DQ_{\mathrm{same}}(5) = 35$ (`2,922` decls, `20,016` FG) | `6d1be41e86ee98352b984b93dba1a4256c5f81a9103a4fb75b6d8a2e6954ad01` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/q6_fc_39.jsonl` | Tier-A pure-v4 cert: $Q_6 = 39$ (`2,930` decls, `20,016` FG) | `a0cfe1ce08f12d50294fd61dd6efa457d9aa41450053497792d4b02562c9eb19` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/p6_fc_40.jsonl` | Tier-A pure-v4 cert: $P_6 = 40$ (`2,962` decls, `20,016` FG) | `66aa858b1bf16dec35767b7e34b30be599c02b2cb75cb3db9df984a5326cbba4` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/f7_fc_44.jsonl` | Tier-A pure-v4 cert: $F_7 = 44$ (`3,004` decls, `20,016` FG) | `ecaa5c0279611697e452ba163ab5fd29933d0fda1a295a750079e43611191dcd` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/verify_cert_v4.py` | Unmodified Round-4 pure-v4 FC verifier checking all 7 `r5_f7/certs/` files | `83678d6309ccdeacbb8b01fbbe903fdffaedd23bc2d7d86a189512105065369f` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/verify_round5_all.sh` | Master 7-stage verification suite (Stage 2 runs `r5_f7/certs`; Stage 4 runs `verify_bare_delta2_theorems.py`) | `a3c6ca5cab5de107007cb46b9b28bdefdb230ba5dd527c905f79b259981f08b1` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` | Tier-B all-$k$ general $U_2$ proof ($B(F_k) = 7k - 5\ \forall k \ge 1$, symbolically subsuming $F_8 = 51$) | `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3` |

### Exact Already-Proved Bare Ratio Landscape vs. Open Band (`[6.5]`)

For any simple bare graph $G = (V, E)$, $\mathrm{UB}_{\mathrm{match}}(G) = 2|E| - 1 - \nu(G)$ and $\rho(G) = B(f_G)/\mathrm{UB}_{\mathrm{match}}(G)$:

| Graph Class | Proved Lower Barrier | Best Proved Upper Construction | Residual Open Band for $\liminf_{|V|\to\infty} \rho(G)$ |
|---|---|---|---|
| Simple bare with $\delta(G) = 1$ | $0$ | **$0$** via clique coronas $K_n \circ K_1$ ($\rho = 1/(n+1) \to 0$) | **CLOSED (`= 0`)** |
| Disconnected simple bare, $\delta(G) \ge 2$ | $> 1/2$ (over $B_2$) | **$2/3 \approx 0.6667$** via $k \cdot C_4$ ($\rho = (4k-1)/(6k-1)$) | **`[1/2, 2/3]`** |
| **Connected** simple bare, $\delta(G) \ge 2$ | $> 1/2$ (over $B_2$; $B_{B_2} \ge |E|$ for $G \not\cong C_4$) | **$7/8 = 0.8750$** asymptotically (`C4_bridge_crown(m)`, `C4_bridge_star(m)`); finite **$11/13 \approx 0.8462$** (`Two_C4_bridge`) | **`[1/2, 7/8]`** (wide!) |
| **2-Connected** simple bare ($G \not\cong C_4$) | $> 1/2$ (over $B_2$; $B_{B_2} \ge |E|$) | **$1$** (no 2-connected bare $G \not\cong C_4$ is known to beat $\mathrm{UB}_{\mathrm{match}}$; finite $C_4$ alone achieves $3/5$) | **`[1/2, 1]`** (existence of ANY $G \not\cong C_4$ with $\rho < 1$ is OPEN!) |

---

## 3. Concrete Architecture & Technical Plan

All new code and proof documents live under relative `r6_delta2/` inside `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch` (`OMP_NUM_THREADS=8` max).

### Phase 1 — Exhaustive Small-Graph Frontier ($|V| = 7, 8$) & Candidate 2-Connected / Connected Sub-$\mathrm{UB}_{\mathrm{match}}$ Hunt (`[6.5]` Track A-1)

Round 5 exhausted all `76` connected $\delta \ge 2$ graphs on $|V| \le 6$ (finding $C_4$ unique), whereas the first non-$C_4$ sub-$\mathrm{UB}_{\mathrm{match}}$ connected graphs (`C4_bridge_K3` at $|V|=7$, `Two_C4_bridge` at $|V|=8$) appear at $|V| = 7, 8$! Nobody has systematically screened **2-connected** bare graphs on $|V| = 7, 8$ or structured $|V| = 9..14$ families.

1. **Enumerative Screen (`r6_delta2/scan_2conn_nv78.cpp`):**
   - Generate all non-isomorphic **2-connected** simple graphs with $|V| = 7$ (filter by $|E| \le 11$ first, then $|E| = 12$) and targeted 2-connected families at $|V| = 8, 9, 10$ ($|E| \le 12$):
     - **2-connected $C_4$-chains & necklaces:** `Two_C4_double_bridge` (two $C_4$'s joined by 2 edges between distinct vertex pairs — both opposite-vertex $(0,4),(2,6)$ and adjacent-vertex $(0,4),(1,5)$ attachments; $|V|=8, |E|=10, \nu=4, \mathrm{UB}_{\mathrm{match}}=15$), 2-connected 3-$C_4$ rings, and $C_4$ joined to $K_3/K_4$ by 2 disjoint edges.
     - **Complete bipartite & low-matching-deficit families:** $K_{2,4}$ ($|E|=8, \nu=2, \mathrm{UB}_{\mathrm{match}}=13$), $K_{2,5}$ ($|E|=10, \nu=2, \mathrm{UB}_{\mathrm{match}}=17$), $K_{2,6}$ ($|E|=12, \nu=2, \mathrm{UB}_{\mathrm{match}}=21$), $K_{3,4}$ ($|E|=12, \nu=3, \mathrm{UB}_{\mathrm{match}}=20$), plus $K_{2,m}$ with chords / generalized Books $B_m$ ($m = 4, 5$).
     - **Generalized Theta graphs $\Theta_{a,b,c}$ & Chordal / Outerplanar / Series-Parallel 2-connected graphs** ($|E| \le 12$): e.g. $\Theta_{2,2,2} = K_{2,3}$, $\Theta_{2,2,4}$ ($|V|=6$), $\Theta_{2,3,3}$, $\Theta_{2,4,4}$, 2-connected $C_4$-ears, and 2-trees (chordal graphs with many degree-2 simplicial vertices!).
   - For each graph, compute exact $\nu(G)$ (DP/Blossom) and $\mathrm{UB}_{\mathrm{match}}(G)$, then run fast 64-bit word-parallel SA/Tabu in monotone $\{\land, \lor\}$ and 4-op $U_2$ targeting $G = \mathrm{UB}_{\mathrm{match}} - 1$ (and for $|E| \le 9$, exact SAT UB probe at $\mathrm{UB}_{\mathrm{match}} - 1$).
2. **Connected $\delta \ge 2$ Ratio-Beating Constructions (Testing Beyond `7/8` and `11/13`):**
   - **Blocker-Hypergraph / DNF-Factoring Analysis:** For any graph $G$, $f_G$ is the CNF of the vertex-edge incidence hypergraph; its dual DNF is the minimal edge-cover hypergraph (the **blocker** of the star-cover hypergraph). In `C4_bridge_crown(m)`, every attached $C_4$ pays $5$ gates for its single-bridge gadget $H(a,b_1,c,d; b_{\mathrm{eff}}) = (a \land c) \lor \bigl(b_1 \land (d \lor (c \land b_{\mathrm{eff}}))\bigr)$ plus $1$ bridge-OR gate plus $1$ combining AND gate $= 7$ gates per $+8$ in $\mathrm{UB}_{\mathrm{match}}$ ($\to 7/8$).
   - **Test 3 candidate families to beat `7/8` (treat strictly as unverified hypotheses until $2^{|E|}$ TT-verified!):**
     1. **Tree of $C_4$'s with shared bridge-hubs / multi-$C_4$ cliques of bridges:** e.g. $m$ copies of $C_4$ attached via single bridges to a **central $K_n$ or $K_{1,m}$ or $K_{2,r}$** rather than a single vertex — check exact marginal cost $\Delta B / \Delta \mathrm{UB}_{\mathrm{match}}$ per added $C_4$!
     2. **General $C_4$-with-$t$-bridges gadget ($t = 2, 3$ on distinct vertices):** Compute exact minimum $B_{\mathrm{mon}}$ and $B_{U_2}$ of a single $C_4$ with 2 bridges on adjacent vertices vs. opposite vertices (via SAT at $n = 6$!) to know the exact marginal cost of chaining $C_4$'s in a 2-connected ring!
     3. **Blow-ups & twin-vertex DNF factoring ($K_{2, m}$ & $C_4$-blowups $C_4[t_1, t_2, t_3, t_4]$):** In $C_4$, the 2-term DNF $(a \land c) \lor (b \land d)$ gives all 4 edges fanout 1. Test whether blowing up a degree-2 vertex into $t$ twin vertices (creating $K_{2, t}$ ears!) or factoring $f_{K_{2,m}} = \bigwedge_{i=1}^m (a_i \lor b_i) \land (\bigvee a_i) \land (\bigvee b_i)$ via divide-and-conquer / carry-like trees ever drops below $4m - 3$ as $m$ grows!

---

### Phase 2 — Fanout-1 & Blocker-Hypergraph Lower-Bound Theory (`[6.5]` Track B)

Directly attack the lower side of the open band `(1/2, 7/8]` (connected $\delta \ge 2$) and `(1/2, 1]` (2-connected) by strengthening **Theorem 2(3)** of `BARE_DELTA2_RATIO_THEOREMS.md`:
$$B_{B_2}(f_G) \;\ge\; 2|E| - 1 - |F_1(C)|.$$

1. **Exact Characterization of $(F_1, F_1)$ Gates via Degree-2 Unit-Propagation:**
   - **Verified Structural Lemma (to formalize & check exhaustively in `r6_delta2/verify_fanout1_lemmas.py`):**
     - For **every** simple $\delta(G) \ge 2$ bare graph and **every** pair of distinct edges $e_1 \neq e_2$: $e_2 \in \mathrm{ess}(f_G|_{e_1 = 1})$ ALWAYS holds! *(Proof: since $G$ is simple, $e_2 = (w, z)$ has an endpoint $w \notin e_1$; setting all edges incident to $w$ to $0$ and all other edges — including $e_1$ — to $1$ makes $e_2$ flip $f_G$ from $0$ to $1$.)*
     - Consequently, in ANY $U_2$ circuit $C$, two fanout-1 edges $e_1, e_2 \in F_1(C)$ can share a gate $g(e_1, e_2)$ **ONLY IF** $e_1$'s controlling value at $g$ is $0$ and $e_2 \notin \mathrm{ess}(f_G|_{e_1 = 0})$ (and symmetrically $e_2$'s controlling value is $0$ and $e_1 \notin \mathrm{ess}(f_G|_{e_2 = 0})$!).
     - In particular, **$e_2 \notin \mathrm{ess}(f_G|_{e_1 = 0})$ requires $e_1$ to have degree-2 endpoint(s) whose forced unit-propagation covers BOTH endpoints of $e_2$**!
     - **Immediate $\delta(G) \ge 3$ Corollary:** In EVERY simple graph with **$\delta(G) \ge 3$**, setting $e_1 = 0$ leaves $G - e_1$ with $\delta \ge 2$, so **every $e_2 \neq e_1$ remains essential in BOTH $f_G|_{e_1=0}$ and $f_G|_{e_1=1}$!** Thus **ZERO pairs in $F_1(C)$ can share a $U_2$ gate!**
2. **Upper-Bounding $|F_1(C)|$ via Charging / Gate-Elimination on $F_1(C)$:**
   - Develop a clean structural charging argument on $F_1(C)$ for three nested subclasses:
     - **Subclass 1 ($\delta(G) \ge 3$ bare graphs, e.g., all cubic & denser graphs):** Since no two $e \in F_1(C)$ share a $U_2$ gate, each $e \in F_1(C)$ feeds a distinct gate $g_e = (e \oplus \alpha_e) \land h_e$; investigate whether non-controlling / controlling cofactor propagation (combined with $e_2 \in \mathrm{ess}(f_G|_{e_1 = c})$) forces a nontrivial lower bound on $B_{U_2}(f_G) / |E|$ strictly above $1$, lifting $\rho(G)$ strictly above $1/2$ (targeting $\ge 2/3$ or $\ge 3/4$)!
     - **Subclass 2 ($C_4$-free connected $\delta(G) \ge 2$ bare graphs):** Because $e_1, e_2 \in F_1(C)$ mutually killing each other under $e_1 = 0$ and $e_2 = 0$ requires a $C_4$ of degree-2 vertices (verify exact degree-2 chain characterization!), characterize the maximum size of a mutual-kill matching in $C_4$-free graphs and test whether $\rho(G) \ge c > 1/2$ (e.g., $\ge 2/3$ or $\ge 3/4$) is provable for all $C_4$-free $\delta \ge 2$ graphs!
     - **Subclass 3 (General connected $\delta(G) \ge 2$ and 2-connected bare graphs):** Test whether the known $k \cdot C_4$ limit $2/3$ is a universal lower barrier for ALL $\delta \ge 2$ bare graphs (i.e., can ANY $\delta \ge 2$ bare graph other than finite $C_4$ have $\rho(G) < 2/3$?), and test whether connected $\delta \ge 2$ has a strictly larger lower barrier than disconnected $2/3$ (e.g., can we prove $\liminf_{\text{conn},\, \delta \ge 2} \rho(G) > 2/3$ via cut-vertex / bridge-gadget lower bounds?).
3. **Standalone Verifier (`r6_delta2/verify_delta2_asymptotics_r6.py`):**
   - Independently verify every new finite UB circuit on all $2^{|E|}$ inputs, verify exact $\nu(G)$ via DP/Blossom, verify the $|V| = 7, 8$ exhaustive census, and run hostile random/adversarial circuit checks ($\ge 50,000$ circuits, `0` violations) on every new fanout-1 / charging lemma before promoting any proof to Tier B!

---

### Phase 3 — Finite Ladder Concrete v4 Archival & Regression Disposition (`[2.5-archival]`)

Execute and record the clean archival disposition of `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/` in `r6_delta2/R5_F7_ARCHIVAL_DISPOSITION.md`:

1. **Permanent Tier-A Regression Anchor (KEEP ACTIVE):**
   - All 7 audited pure-v4 certificates (`dq_opp_4_fc_28.jsonl`, `f6_fc_37.jsonl`, `ddq_same_5_fc_34.jsonl`, `dq_same_5_fc_35.jsonl`, `q6_fc_39.jsonl`, `p6_fc_40.jsonl`, `f7_fc_44.jsonl`) remain permanently wired into `verify_round5_all.sh` Stage 2 (checked by unmodified `verify_cert_v4.py` + exact graph-CNF isomorphism + Blossom `UB_match`, zero new rules, runtime a few seconds).
   - **Why keep them:** They provide a **zero-symbolic-TCB, Tier-A concrete witness** for $F_6 = 37$ and $F_7 = 44$ (33 variables, $2^{33}$ truth-table rows) that independently corroborates Corollary U2-B (`7(7) - 5 = 44`) without depending on Lemmas U1–U4.
2. **Formal Freeze on Standalone Concrete v4 `F_8 = 51` (`DDQ_opp(6) >= 41`):**
   - `README_R5_F7.md` proved that `climb_ladder_r5.cpp` closed `1,732/1,740` top-level FG cases and that all 8 remaining cases `(x=14|15 = 1, y)` stall on a **structural v4 FG vocabulary obstruction** (tight 29-var `f|x14=0` at `UB_match = 39` $\to$ tight 28-var `f|x14=0,x26=0` at `UB_match = 37`, where every v4 `PAIR_XY` restriction has negative slack).
   - Because $B_{U_2}(F_8) = B_{\mathrm{mon}}(F_8) = 51$ is **already proved** for all $k \ge 1$ by Theorem U2-A / Corollary U2-B, Round 6 allocates **zero compute** to chasing a standalone concrete v4 certificate for $F_8$.
3. **Explicit Reactivation Trigger:**
   - Only re-run `climb_ladder_r5.cpp` / concrete `DDQ_opp(6)` if (a) CU1's Lean 4 formalization explicitly requests an extra concrete finite witness, OR (b) a new audited FC rule developed for CU2/CU3 (e.g., an automated Pure-Tail Mask-Hoisting rule or audited 3-var cascade) can certify `DDQ_opp(6) >= 41` automatically in $< 5$ minutes as a free regression bonus.

---

## 4. Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions

1. **Gate 1 — Exact $2^{|E|}$ Truth-Table & Edmonds/DP $\nu(G)$ Verification for EVERY Claimed Ratio UB:**
   - Every finite graph $G$ claiming $\rho(G) < 1$ (especially any claimed **2-connected $G \not\cong C_4$** or **connected $\delta \ge 2$ beating `11/13` or `7/8`**) MUST pass an independent pure-Python check verifying: (i) $G$ is simple, connected (and 2-connected if claimed — check no articulation vertex via DFS/Tarjan!), with $\delta(G) \ge 2$; (ii) exact $\nu(G)$ via independent exponential DP or Blossom; (iii) exact circuit evaluation on **100% of all $2^{|E|}$ inputs** matching $f_G$; and (iv) for infinite families, verify $m = 1, 2$ (and $m = 3$ if $|E| \le 18$) on all $2^{|E|}$ inputs PLUS an audited closed-form induction proof of the general-$m$ circuit construction and $\nu(G_m)$!
   - **Anti-Goodhart Rule (Lesson from Round-5 $C_4$-Windmill Correction):** NEVER extrapolate a finite ratio (like `C4` = $3/5$ or `Two_C4_bridge` = $11/13$) into an infinite family without verifying both the exact gadget clause count AND the exact $\nu(G_m)$ for at least 2 consecutive values of $m$ (remember how $C_4$-windmills $D_4^{(m)}$ failed to achieve $2/3$ because each petal's 3-clause factor needed 4 gates instead of 3!).
2. **Gate 2 — Hostile Falsification ($\ge 50,000$ Circuits, `0` Violations) on Any New Fanout-1 / Lower-Bound Lemma:**
   - Before promoting any analytical charging bound on $|F_1(C)|$ or any new lower barrier $c > 1/2$ to Tier B, test every intermediate claim (e.g., mutual-kill graph structure, fanout-1 gate-count inequality) on $\ge 50,000$ random and adversarially optimized $U_2$ and $B_2$ circuits for $\delta \ge 2$ / $\delta \ge 3$ / 2-connected graphs with **0 violations** and non-vacuous tight hits.
   - Explicitly specify the exact basis ($B_2$ vs. $U_2$ vs. monotone) of EVERY lower-bound theorem! Never claim a $U_2$-only charging lemma holds over $B_2$ (remember XOR gates have no controlling value!).
3. **Gate 3 — Honest Negative-Result & Stop Conditions:**
   - **Exhaustive small-graph cap:** Stop brute-force enumeration at $|V| = 7$ (all 2-connected graphs up to $|E| \le 11$, plus targeted families at $|V| = 8..10$ up to $|E| \le 12$); do not burn hours enumerating dense $|V| = 8, |E| \ge 13$ graphs without structural guidance.
   - **If ZERO 2-connected bare graphs $G \not\cong C_4$ beat $\mathrm{UB}_{\mathrm{match}}$ across all tested $|V| \le 8$ and structured families:** Report the exact count of non-isomorphic 2-connected graphs checked, exact `(nv, ne)` coverage, and upgrade the observation to a **sharply framed formal conjecture** paired with whatever Track B lower-bound barrier was proved.
   - **If Track B cannot push the general $\delta \ge 2$ lower barrier above $1/2$ over $B_2$,** narrow cleanly to proved subclass barriers ($\delta \ge 3$ in $U_2$, $C_4$-free in $U_2$, or monotone $\delta \ge 2$) and state the remaining open gap honestly at Tier D.
4. **Gate 4 — Archival Regression Check (`[2.5-archival]`):**
   - Run `python3 /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/verify_cert_v4.py` on all 7 `r5_f7/certs/*.jsonl` files and confirm exit code `0` and matching SHA-256s as part of signing off `R5_F7_ARCHIVAL_DISPOSITION.md`.

---

## 5. Self-Contained Copy-Pasteable Continuation Prompt

```text
You are executing Continuation Unit CU6 (Exact Asymptotic liminf of Bare delta>=2 & 2-Connected Graph-Cover Ratios + Finite Ladder Archival Disposition) for the R34 Boolean Circuit Complexity project.

HARD RULES:
- NEVER touch /home/bcdennis/Projects/moustales.
- Put ALL new files in a new subdirectory `r6_delta2/` under `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch`.
- Use `OMP_NUM_THREADS=8` max for parallel C++.
- NEVER claim a ratio UB without independent pure-Python 2^|E| truth-table verification, exact connectivity/2-connectivity (Tarjan articulation-point check), and exact nu(G) calculation.
- NEVER extrapolate an infinite family's ratio without verifying at least 2 consecutive parameter values (m=1,2 or m=2,3) on all 2^|E| inputs AND proving the general-m gate count & matching size nu(G_m).
- NEVER confuse U_2-only lower bounds with full-B_2 (XOR) lower bounds: tag every theorem explicitly by basis (MON / U_2 / B_2) and epistemic tier (Tier A / B / C / D).
- Do NOT spend compute trying to build a standalone concrete v4 certificate for F_8 = 51 (already proved symbolically for all k>=1 by Theorem U2-A / Corollary U2-B).

READ THESE VERIFIED GROUND-TRUTH FILES FIRST:
1. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/BARE_DELTA2_RATIO_THEOREMS.md
2. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_bare_delta2_theorems.py
3. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/README_R5_F7.md
4. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_ledger.md

EXECUTE THESE 3 PHASES:

PHASE 1 — Exhaustive |V|=7,8 2-Connected Screen & Sub-7/8 Connected Constructions [Item 6.5 Track A]:
- Known baseline: rho(G) = B(f_G)/UB_match(G) where UB_match(G) = 2|E|-1-nu(G). Proved: delta=1 -> 0 (K_n o K_1); universal delta>=2 > 1/2 (over B_2) + Fanout-1 bound B_{B_2} >= 2|E|-1-|F_1(C)|; C_4 unique connected delta>=2 read-once (3/5); disconnected k*C_4 -> 2/3; finite connected Two_C4_bridge = 11/13; asymptotic connected C4_bridge_crown/star -> 7/8; ZERO 2-connected G != C_4 known with rho < 1 (all 76 connected delta>=2 graphs |V|<=6 checked).
- Build `r6_delta2/scan_2conn_nv78.cpp` (64-bit word-parallel MON & U_2 SA + exact SAT UB probe for |E|<=9) to exhaustively screen all non-isomorphic 2-connected bare graphs at |V|=7 (|E|<=11) PLUS targeted 2-connected families at |V|=8..10: `Two_C4_double_bridge` (both opposite and adjacent attachments), 2-connected 3-C_4 rings, K_{2,4}, K_{2,5}, K_{2,6}, generalized Theta graphs Theta_{a,b,c}, chordal 2-trees, and C_4-blowups.
- Separately test blocker-hypergraph / DNF-factoring constructions for connected delta>=2 graphs to see if ANY infinite connected family beats 7/8 (or beats Two_C4_bridge's 11/13 = 0.8462) — e.g., multi-C_4 attachments to hubs/cliques/bipartite cores, and exact minimum complexity of a C_4 with 2 bridges (adjacent vs opposite vertices).

PHASE 2 — Fanout-1 & Blocker-Hypergraph Lower-Bound Barriers [Item 6.5 Track B]:
- Formalize and verify the exact (F_1, F_1) non-sharing lemma: for EVERY simple delta>=2 graph and distinct edges e_1 != e_2, e_2 in ess(f_G|_{e_1=1}) ALWAYS holds; and for EVERY simple delta>=3 graph, e_2 in ess(f_G|_{e_1=0}) ALSO always holds, forbidding ANY two F_1(C) edges from sharing a U_2 gate!
- Investigate charging / gate-elimination upper bounds on |F_1(C)| to push the proved lower bound on liminf rho(G) strictly above 1/2 for: (a) delta>=3 bare graphs (U_2 / MON), (b) C_4-free connected delta>=2 bare graphs, and (c) general connected delta>=2 or 2-connected bare graphs.
- Hostile-test every new intermediate lemma on >= 50,000 random/adversarial circuits (0 violations) before promoting any proof to Tier B!

PHASE 3 — Finite Ladder Archival & Regression Disposition [Item 2.5-archival]:
- Re-verify all 7 Tier-A pure-v4 certs in `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_f7/certs/` using unmodified `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/verify_cert_v4.py` (confirm exit code 0 & exact SHA-256s).
- Write `r6_delta2/R5_F7_ARCHIVAL_DISPOSITION.md` formally recording: (i) permanent retention of all 7 certs up to F_7=44 as a fast Tier-A concrete sanity regression, (ii) formal freeze on standalone concrete v4 F_8=51 compute (subsumed symbolically by Theorem U2-A / Corollary U2-B), and (iii) exact reactivation triggers.

DELIVERABLES (in `r6_delta2/`):
- `DELTA2_ASYMPTOTIC_THEOREMS_R6.md` (with basis tags, epistemic tiers, exact narrowest proved band `[LB, UB]`, SHA-256 manifest, honest open gaps),
- `scan_2conn_nv78.cpp`, `verify_delta2_asymptotics_r6.py` (exit code 0),
- `R5_F7_ARCHIVAL_DISPOSITION.md` + verification log.
```
