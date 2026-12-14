# CU2 — General Pure-Tail Mask-Hoisting Theory, Bounded-Pathwidth Grids, & Protected Tightness Frontier

**Continuation Unit:** `CU2`  
**Owner Role:** Formalization & General Theory Continuation Architect (`@cont-formal`)  
**Target Epistemic Tier Upgrade:**
- General Mask-Hoisting Theory (`[5.1]`): **New Tier B** (general theorem + `≥ 200,000`-circuit adversarial falsifier + Lean-ready proof);
- Infinite Fans $F_{1,m}$, Wheels $W_m$, Prisms $Y_k$, Möbius $M_k$, and Pathwidth-3 Grids $P_3 \square P_k$ (`[4.1-families]`, `[6.4]`): **Tier D / finite Tier A** $\longrightarrow$ **Tier B (all-$k$ / all-$m$ infinite theorems with Tier-A bases)**;
- Universal Protected Tightness & $m = 6$ Phase Transition (`[2.4]`, `[3.4]`, `[6.2]`): **Tier D (unresolved barrier)** $\longrightarrow$ **Either Tier A Refutation** (explicit `2^N`-verified circuit beating $\mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$) **OR Tier A/B Proof Closure** on $K_{2,6}^{+\mathrm{ext}} = 29, B_6^{+\mathrm{ext}} = 31$ and $K_{2,m}^{+\mathrm{ext}} = 5m - 1$.  
**Target Deliverable Directory:** Create subdirectory `r6_mask_hoisting/` inside `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch` (NEVER touch `/home/bcdennis/Projects/moustales`).

---

## 1. Header & Traceability Table

### Post-Mortem Traceability Matrix

| Item ID | Section | Post-Mortem Finding / Gap | How `CU2` Resolves or Advances It |
|---|---|---|---|
| **`[5.1]`** | Sec 5 (Another Mathematician) | Lemma U1 (Global $U_2$ Output-Mask Surgery) was proved inside the specific R34 ladder context rather than abstracted into a reusable general theorem for $U_2$ circuits. | Extracts and proves the **General Pure-Tail Mask-Hoisting Theorem for $U_2$ Circuits** (Phase 1) for ANY partitioned Boolean function $F(P, Z)$ (requiring zero monotonicity of $F$ for the core hoisting step), plus its Positive-CNF Interface Corollaries and a generalized DAG Funnel Triple-Kill Lemma. |
| **`[4.1-families]`** *(families half of `[4.1]`; `Q_3` FC half owned by `CU5`)* | Sec 4 (Cutting Room) | Lemma U1 + Triple-Kill were never cross-pollinated onto infinite protected Fans $F_{1,m}^{+\mathrm{ext}}$, Wheels $W_m^{+\mathrm{ext}}$, Prisms $Y_k^{+\mathrm{ext}}$, Möbius ladders $M_k^{+\mathrm{ext}}$, or $m \ge 6$ Books/$K_{2,m}$. | Applies Phase 1's Mask-Hoisting + Coupled Finite-State Induction directly to infinite Fans $F_{1,m}$ & Wheels $W_m$ (Phase 2A), Prisms $Y_k$ & Möbius ladders $M_k$ (Phase 2B), and tests whether a multi-clause Mask-Hoisting hub pivot breaks $m \ge 6$ Books/$K_{2,m}$ (Phase 3 Track B). |
| **`[6.4]`** | Sec 6 (What We Didn't Consider) | Coupled finite-state induction succeeded on pathwidth-2 $2 \times k$ ladders $P_2 \square P_k$; we never tested whether it generalizes to pathwidth-3 $3 \times k$ protected grids $(P_3 \square P_k)^{+\mathrm{ext}}$ or cyclic Prisms/Möbius ladders. | Designs and executes the exact 3-corner boundary-state induction for $(P_3 \square P_k)^{+\mathrm{ext}}$ (`UB_match = 13k - 7 - ⌊3k/2⌋`, period-2 step `+23`) with $2^3 = 8$-tail-state surjectivity, plus cyclic-cut reductions for $Y_k^{+\mathrm{ext}}$ and $M_k^{+\mathrm{ext}}$ (Phase 2B–2C). |
| **`[2.4]`** | Sec 2 (Losses) | Sharp $m = 6$ phase transition on $K_{2,m}^{+\mathrm{ext}}$ (v4 proves `28 < 29`) and Book $B_m^{+\mathrm{ext}}$ (`30 < 31`), driven by the $\Omega(m)$ single-cofactor drop on $K_{2,m,\mathrm{bare}}$ (`4m - 3` vs `3m - 4`). | Attacks $m = 6$ on **both fronts** (Phase 3): exact SAT/LRAT on $K_{2,4,\mathrm{bare}}$ (`8` vars, `UB = 13`), high-throughput SA/SAT UB hunt on $K_{2,6}^{+\mathrm{ext}}, B_6^{+\mathrm{ext}}$ (Track A), and multi-clause Mask-Hoisting / hub-pivot LB rules if Track A confirms tightness (Track B). |
| **`[3.4]`** | Sec 3 (Gaps) | Universal Protected Tightness — whether $B(G^{+\mathrm{ext}}) = B_{\mathrm{mon}}(G^{+\mathrm{ext}}) = \mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$ holds for ALL simple graphs $G$ — remains open beyond trees, unicyclic graphs, flowers, even-cycle cacti, ladders, and small $n \le 5$ / bounded-$m$ instances. | Establishes a disciplined **prove-vs-refute frontier** across bounded-pathwidth families (Phase 2) and dense / high-degree protected suspects $K_{2,6}^{+\mathrm{ext}}, B_6^{+\mathrm{ext}}, K_6^{+\mathrm{ext}}, W_6^{+\mathrm{ext}}$ (Phase 3), explicitly testing the non-monotone $U_2$ gadget noted in `README_R5_FAMILIES.md` Theorem 7C. |
| **`[6.2]`** | Sec 6 (What We Didn't Consider) | We spent Round 5 trying to *prove* tightness on hard protected graphs without actively hunting for a **counterexample** to Universal Protected Tightness via UB synthesis. | Phase 3 Track A dedicates an explicit adversarial SA + subcircuit-rewriting + SAT UB hunter (in MON, $U_2$, and $B_2$) to $K_{2,6}^{+\mathrm{ext}}, B_6^{+\mathrm{ext}}, K_6^{+\mathrm{ext}}, W_6^{+\mathrm{ext}}$ (and $K_{2,4,\mathrm{bare}}$), with exact $2^N$ truth-table verification of any candidate beating $\mathrm{UB}_{\mathrm{match}}$. |

### Why These Items Form ONE Cohesive Work Unit
Every item in `CU2` revolves around the **single structural question opened by Round 5's Infinite Ladder Theorem**: *How far does the $U_2$ Prefix-Cone / Mask-Hoisting method push Universal Protected Tightness ($B(G^{+\mathrm{ext}}) = \mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$) as treewidth/pathwidth and hub degree grow — and where (if anywhere) does Universal Protected Tightness actually break?* Abstracting Lemma U1 (`[5.1]`) gives the general engine; bounded-pathwidth families (`[4.1-families]`, `[6.4]`) test its positive reach; and the dual-track $m = 6$ / dense-graph counterexample hunt (`[2.4]`, `[3.4]`, `[6.2]`) guards against trying to prove a false universal conjecture.

---

## 2. Verified Ground-Truth Baseline

### 2.1 Verified Source Artifacts (Exact Disk Paths, Sizes, & SHA-256s)

| File (Verified on Disk) | Bytes | Lines | Exact SHA-256 |
|---|---:|---:|---|
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` | 30,102 | 224 | `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/verify_u2_inf_ladder.py` | 34,206 | 737 | `51f8a0203e983688422f1a4f24c96afc17917b0dc14cbd0640f4e57fde5a01fc` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/falsify_u2_inf_ladder.py` | 24,921 | 664 | `5c8455b0b8de98cdff3aca0d2647b37d2b48fc90b304a4f94ec881f5389a0273` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_families/README_R5_FAMILIES.md` | 36,505 | 290 | `e3d027ec6bc2f41980c03a7a4aba2cbb6c34c5d7727898656ea42de4d44574ee` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_families/verify_families_r5.py` | 151,668 | 3,464 | `e832730ae9b3ecc137a9565734b91651566dc12f9ed5462a1b3dea0ccc3f70f9` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_families/check_k23_bare.cpp` | 6,218 | 130 | `bd59a96cf90c1a0184208bf659a89bdd83e976e4cb2370894643db54efe44ead` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_lrat_fc.cpp` | 28,855 | 554 | `8e2cfe670f7c98e817e17b826a7e4e22fa6a13d33694d195699aa2635a1087df` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_lrat_fc_exact.py` | 21,211 | 466 | `58bc377415ce38eab9ddce9d9baddf459a5446c7915902f00096db75467098b4` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r4/wheel_w3_prot_13.jsonl` | 6,063 | — | `cf525e3d271b7da33f9186abf7d05ccd1ea966426e68fd9013905edf3036c642` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r4/wheel_w4_prot_18.jsonl` | 504,388 | — | `76434fa5d183b6bf283b8c5bae32d6a37dc385550a95fea12ba9abaf04e60859` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r4/wheel_w5_prot_22.jsonl` | 776,126 | — | `309cfc79e9cffc982e96b1b55467c81648694b062365667eb2d9464870e79a86` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r4/k25_prot_24.jsonl` | 816,724 | — | `8648ed1bd05efddaaf4d4da9f0195d1d48e3f5da3b5935e0cbafc0f879852b4c` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r3/prism_y3_2p01_25.jsonl` | 1,398,177 | — | `13a0131f4f5ec4614cf5ab4c8a614950178a73e4d1fa6e8f367a7279b8d69ab0` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r3/mobius_m3_opp_25.jsonl` | 840,226 | — | `22bb6726c9bb32e476c355f7f92f2fa1a9ac971424202583e0b3f03e6407e850` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/certs_r3/mobius_m3_same_26.jsonl` | 4,790,321 | — | `ca33d57088840d599de3f5c2d9a25bbece1dbf3f0f41b25228e6b6dfc2803530` |

### 2.2 Verified State vs. Exact Open Targets (Exact $\mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}}) = 2|E| + |V| - 1 - \nu(G)$)

| Protected Family | $|V|,\ |E|,\ \nu(G)$ | Exact $\mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$ | Already Proved (Verified Baseline) | Exact Open Gap (`CU2` Target) |
|---|---|---|---|---|
| **Ladders $F_k = (P_2 \square P_k)^{+\mathrm{ext}}$** | $2k,\ 3k-2,\ k$ | $7k - 5$ | **CLOSED ALL $k \ge 1$** in general FC $U_2$ (`U2_INF_LADDER_PROOF.md`) | Reference template for Mask-Hoisting + Coupled Induction. |
| **Fans $F_{1,m}^{+\mathrm{ext}}$** ($m \ge 2$) | $m+1,\ 2m-1,\ \lfloor\frac{m+1}{2}\rfloor$ | $5m - 2 - \lfloor\frac{m+1}{2}\rfloor$ (`7,11,16,20,25,29`) | Exact Tier A for $m = 2, 3, 4, 5$ (`verify_families_r5.py`) | **Open for $m \ge 6$** (period-2 step $+9$ for $m \to m+2$). |
| **Wheels $W_m^{+\mathrm{ext}}$** ($m \ge 3$ spokes) | $m+1,\ 2m,\ \lfloor\frac{m+1}{2}\rfloor$ | $5m - \lfloor\frac{m+1}{2}\rfloor$ (`13,18,22,27,31,36`) | Exact Tier A for $m = 3, 4, 5$ (`certs_r4/wheel_w3..5`) | **Open for $m \ge 6$** ($W_6 = 27$ is ALSO a Track-A UB suspect!). |
| **Prisms $Y_k^{+\mathrm{ext}} = (C_k \square K_2)^{+\mathrm{ext}}$** ($k \ge 3$) | $2k,\ 3k,\ k$ | $7k - 1$ (`20,27,34,41,48`) | $Y_3 = 20$ tight; $Y_3 + 2\text{ pend} = 25$ (Tier A, `certs_r3`) | **Open for all $k \ge 4$** (cuts to ladder states!). |
| **Möbius Ladders $M_k^{+\mathrm{ext}}$** ($k \ge 3$) | $2k,\ 3k,\ k$ | $7k - 1$ (`20,27,34,41,48`) | $M_3 = K_{3,3} = 20$ tight; $M_3 + 2\text{p} = 25/26$ (Tier A) | **Open for all $k \ge 4$** (twist-parity dichotomy!). |
| **$3 \times k$ Grids $(P_3 \square P_k)^{+\mathrm{ext}}$** ($k \ge 2$) | $3k,\ 5k-3,\ \lfloor\frac{3k}{2}\rfloor$ | $13k - 7 - \lfloor\frac{3k}{2}\rfloor$ (`16,28,39,51,62`) | Unexplored beyond $k = 2$ ($16$) | **Open for all $k \ge 3$** (pathwidth-3, period-2 step $+23$). |
| **$K_{2,m}^{+\mathrm{ext}}$** ($m \ge 2$) | $m+2,\ 2m,\ 2$ | $5m - 1$ (`9,14,19,24,29,34`) | Exact $m = 2..5$; infinite $\ge 4m + 4$ ($m \ge 5$); v4 stalls at $K_{2,6} = 28 < 29$ | **Sharp $m = 6$ wall (`28` vs `29`)** — Track A refute vs Track B prove! |
| **Books $B_m^{+\mathrm{ext}}$** ($m \ge 2$) | $m+2,\ 2m+1,\ 2$ | $5m + 1$ (`11,16,21,26,31,36`) | Exact $m = 2..5$ (NEW $B_5 = 26$); infinite $\ge 4m + 6$; v4 stalls at $B_6 = 30 < 31$ | **Sharp $m = 6$ wall (`30` vs `31`)** — Track A refute vs Track B prove! |
| **Cliques $K_n^{+\mathrm{ext}}$** ($n \ge 3$) | $n,\ \binom{n}{2},\ \lfloor n/2 \rfloor$ | $n^2 - 1 - \lfloor n/2 \rfloor$ (`7,13,22,32,45`) | Exact $n = 3, 4, 5$ (`7, 13, 22`) | **$K_6^{+\mathrm{ext}}$ (`21` vars, $\mathrm{UB} = 32$)** — densest Track-A UB suspect! |

---

## 3. Concrete Architecture & Technical Plan

### Phase 1 (`[5.1]`) — The General Pure-Tail Mask-Hoisting Theorem for $U_2$ Circuits

Abstract Lemma U1 from `U2_INF_LADDER_PROOF.md` (lines 84–104) into a standalone, basis-sharp theorem (`PURE_TAIL_MASK_HOISTING.md` + `falsify_mask_hoisting.py`):

#### Theorem M1 (General Pure-Tail Mask-Hoisting Theorem in $U_2$)
Let $F : \{0, 1\}^P \times \{0, 1\}^Z \to \{0, 1\}$ be **ANY** Boolean function (not required to be monotone!) on disjoint variable sets $P$ and $Z$ such that $|P| \ge 2$ and every $x \in P$ is essential in $F$. For any $U_2$ circuit $C$ computing $F$, let $\mathcal{G}_P(C)$ be the prefix cone reachable from $P$, and define the **top pure-$Z$ mask-chain length** $|M_{\mathrm{top}, Z}(C)| \in \{0, \dots, |C|\}$ as the maximum $t \ge 0$ for which the output gate chain satisfies
$$g_1 = \mathrm{out}(C), \qquad g_i = \bigl((g_{i+1} \oplus \delta_i) \land \ell_i(Z)\bigr) \oplus \epsilon_i \quad (i = 1, \dots, t),$$
where each $\ell_i(Z)$ is a pure-$Z$ literal ($\notin P \cup \mathcal{G}_P(C)$) and each $g_{i+1} \in \mathcal{G}_P(C)$ has $\mathrm{fo}(g_{i+1}) = 1$ solely into $g_i$ (generalizing Lemma U1's AND-only chain to **both** AND-masking [$c_0 = 0$] and OR-masking [$c_0 = 1$] via $\epsilon_i \in \{0, 1\}$!).

Choose a minimum-size $U_2$ circuit $C^*$ computing $F$ **maximizing $|M_{\mathrm{top}, Z}(C^*)|$**. Suppose a primary input $x \in P$ has $\mathrm{fo}(x) = 1$ solely into a gate
$$g^* = \bigl((x \oplus \alpha) \land (h(Z) \oplus \beta)\bigr) \oplus \gamma$$
with $h(Z)$ a pure-$Z$ wire (so $h(Z) = \beta$ is controlling at $g^*$). **Then there CANNOT exist a constant $c_0 \in \{0, 1\}$ such that:**
$$\forall \zeta \in \{0, 1\}^Z,\quad h(\zeta) = \beta \implies F(P, \zeta) \equiv c_0.$$

*Proof Skeleton (10 lines, zero monotonicity):* If such $c_0$ exists, delete $g^*$, rewire all consumers of $g^*$ to $x \oplus \alpha \oplus \gamma$, and append $g'_{\mathrm{out}} = \bigl((\mathrm{out}(C^*) \oplus c_0) \land (h(Z) \oplus \beta)\bigr) \oplus c_0$. Size $|C'| = |C^*|$ is unchanged; acyclicity holds because $x$ has in-degree $0$ and $g'_{\mathrm{out}}$ has out-degree $0$; semantics match on $h(\zeta) \neq \beta$ (where $g^* = x \oplus \alpha \oplus \gamma$ and $h(\zeta)\oplus\beta = 1$) and on $h(\zeta) = \beta$ (where $g'_{\mathrm{out}} = c_0 = F(P, \zeta)$). Because $|P| \ge 2$ and all variables in $P$ are essential, $g^*$ cannot be the bottom $g_{t+1}$ of $M_{\mathrm{top}, Z}(C^*)$ (else $F$ would depend on at most one variable of $P$), nor can $g^*$ be a pure-$Z$ side input $\ell_i(Z)$ (since $g^* \in \mathcal{G}_P$). Thus $|M_{\mathrm{top}, Z}(C')| \ge |M_{\mathrm{top}, Z}(C^*)| + 1$, contradicting maximality. $\square$

#### Immediate Reusable Corollaries to Prove in Phase 1
1. **Corollary M2 (Zero-Support Essentiality Filter for Positive-CNF / Monotone $F$):** If $F(P, Z)$ is monotone (or merely $F(P, \zeta) \not\equiv 0 \implies x \in \mathrm{ess}(F(P, \zeta))$ for all $\zeta \in \{0, 1\}^Z$), then NO $x \in P$ with $\mathrm{fo}(x) = 1$ can enter ANY `(x, Z)` gate in $C^*$!
2. **Corollary M3 (Monotone Dependency Amplification):** Let $F(P, Z)$ be monotone in $Z$, and let $S \subseteq Z$ be a subset of tail variables such that setting $S = \mathbf{1}$ guarantees: $\forall \zeta \in \{0, 1\}^Z$ with $\zeta|_S = \mathbf{1}$, $F(P, \zeta) \not\equiv 0 \implies x \in \mathrm{ess}(F(P, \zeta))$. Then for ANY `(x, h(Z))` gate with $\mathrm{fo}(x) = 1$ in $C^*$, **$h(Z)$ MUST depend on at least one variable in $S$**! (Single-variable case $|S| = 1$ recovers `ℓ_E` depending on `x_g` and `ℓ_R` depending on `{x_g, x_w}` in `U2_INF_LADDER_PROOF.md` in 3 lines!)
3. **Corollary M4 (Abstract Triple-Kill DAG Funnel Lemma):** Abstract the exact graph-theoretic core of Lemmas U3 and U4 into a standalone DAG lemma: given 3 pairwise-distinct fanout-1 gates $\{g_1, g_2, g_3\}$ controlled by assignment $A$, with constant set $S \supseteq \{g_1, g_2, g_3\}$, boundary $B$, and zero edges from $S$ into $g_1$ (and into $g_2$ for Case A), enumerate the **exact** 3 topological obstructions that force $|S \cup B| \ge 6$ (`|M|=0` degree count; `|M|=1, |B|=1` sink-kill / ancestor-cycle obstruction). This makes every future Triple-Kill proof a 10-line precondition table instead of a 60-line ad-hoc argument!

---

### Phase 2 (`[4.1-families]` + `[6.4]`) — Infinite Bounded-Pathwidth Protected Families via Mask-Hoisting

Execute in strict order of increasing boundary width (pathwidth 2 $\to$ cyclic pathwidth 2 $\to$ pathwidth 3):

#### Phase 2A — Infinite Fans $F_{1,m}^{+\mathrm{ext}}$ & Wheels $W_m^{+\mathrm{ext}}$ (Apex + Rim Interface)
- **Target Formulas:** $B(F_{1,m}^{+\mathrm{ext}}) = 5m - 2 - \lfloor(m+1)/2\rfloor$ ($\forall m \ge 2$, period-2 step $+9$ for $m \to m+2$); $B(W_m^{+\mathrm{ext}}) = 5m - \lfloor(m+1)/2\rfloor$ ($\forall m \ge 3$).
- **Architecture:**
  1. First compute the exact small-boundary complexity table on $F_{1,m}$ ($m = 3, 4, 5$) across the 2-vertex boundary `(apex h, rim_end r_m)` (protected/unprotected/pendant/satisfied states, exact analog of `Q_k, DDQ(k), Q_k(1,0)`).
  2. Test a **2-spoke period-2 induction step** ($F_{1,m} \to F_{1,m+2}$, gain $+9$): notice attaching 2 rim vertices $(v_{m+1}, v_{m+2})$ to `(h, r_m)` adds 6 new prefix variables (`e_r1, e_r2, s_1, s_2, x_1, x_2`), keeping the prefix tiny!
  3. Apply **Corollary M2/M3** (Mask-Hoisting) to eliminate `(rim_var, Z)` minimal gates, and emit a symbolic certificate `fan_inf_sym.jsonl` + zero-dependency Python verifier `verify_fan_wheel_inf.py`.
  4. **Wheel Closure ($W_m^{+\mathrm{ext}}$):** Cut one rim edge $e_{\mathrm{close}} = (v_1, v_m)$: notice $W_m^{+\mathrm{ext}}|_{e_{\mathrm{close}} = 0} = F_{1,m}^{+\mathrm{ext}}$ (exact drop $-2$!), and $W_m^{+\mathrm{ext}}|_{e_{\mathrm{close}} = 1}$ deletes $v_1, v_m$ leaving $F_{1, m-2}$ plus hub-protected edges! Test whether `SPLIT_2` / 1-step `FIRST_GATE` + Mask-Hoisting lifts all-$m$ Fans directly to all-$m$ Wheels $W_m^{+\mathrm{ext}}$ (conditional on Track A confirming $W_6^{+\mathrm{ext}} = 27$ has no $26$-gate counterexample!).

#### Phase 2B — Infinite Prisms $Y_k^{+\mathrm{ext}}$ & Möbius Ladders $M_k^{+\mathrm{ext}}$ ($7k - 1$ for All $k \ge 3$)
- **Key Structural Leverage:** Removing the two wrap-around rail edges $\{e_{\mathrm{wrap}, 0}, e_{\mathrm{wrap}, 1}\}$ from $Y_k^{+\mathrm{ext}}$ or $M_k^{+\mathrm{ext}}$ produces **literally $F_k = (P_2 \square P_k)^{+\mathrm{ext}}$**, for which we ALREADY know $B(F_k) = 7k - 5$ for ALL $k \ge 1$!
- The target jump from $F_k$ ($7k - 5$) to $Y_k^{+\mathrm{ext}}$ / $M_k^{+\mathrm{ext}}$ ($7k - 1$) is **ONLY $+4$ gates** across 2 wrap-around edges!
- **Concrete Proof Plan:**
  1. Analyze the 2-edge closure $F_k + \{e_{\mathrm{wrap}, 0}, e_{\mathrm{wrap}, 1}\}$ (both untwisted $Y_k$ and half-twisted $M_k$): setting $e_{\mathrm{wrap}, 0} = 0, e_{\mathrm{wrap}, 1} = 0$ recovers $F_k$ (`7k - 5`), and setting either wrap edge to $1$ deletes two adjacent corners (yielding $F_{k-1}$ + 2 protected corners or $Q_{k-1}$-type states already priced at $7k - 5$ / $7k - 4$).
  2. Test `F1_XESS_PAIR` on `{(e_wrap0, 0), (e_wrap1, 0)}` (Wait: JNC holds automatically for all $k \ge 3$ because the two wrap edges join disjoint vertex pairs!): non-ctrl $e_{\mathrm{wrap}, i} = 1$ needs $\ge 7k - 3$ (check exact complexity of $Y_k|_{e_{\mathrm{wrap},0}=1}$ for $k = 3, 4, 5$ — since $Y_k - \{u_0, u_{k-1}\}$ has $2k - 2$ vertices and $\nu = k - 1$, check its exact $\mathrm{UB}_{\mathrm{match}}$!). If $e_{\mathrm{wrap}, i} = 1$ drops to $7k - 4$, apply a 2-step symbolic prefix-cone / Mask-Hoisting proof on the 4-corner wrap interface `{u_0, v_0, u_{k-1}, v_{k-1}}` using our already-proved all-$k$ ladder invariants (`Q_k, DDQ(k), F_k`).
  3. Extend to the **Topological Parity Twist** for all $k \ge 3$: certify whether `Y_k + 2 pend` vs `M_k + 2 pend` (same-color vs opposite-color) preserves the exact $+1$ half-twist gap established at $k = 3$ (`25` vs `26`) for all $k \ge 3$.

#### Phase 2C — Pathwidth-3 Protected Grids $(P_3 \square P_k)^{+\mathrm{ext}}$ (`[6.4]`)
- **Target Formula:** $B\bigl((P_3 \square P_k)^{+\mathrm{ext}}\bigr) = 13k - 7 - \lfloor 3k/2 \rfloor$ ($\forall k \ge 2$: `16, 28, 39, 51, 62, 74, ...`; period-2 gain **$+23$** per 2 columns: `+12` on even$\to$odd [$k=2 \to 3: 16 \to 28$], `+11` on odd$\to$even [$k=3 \to 4: 28 \to 39$]).
- **Staged Protocol (Strictly Empirical-Before-Symbolic):**
  1. **Base Census ($k = 2, 3$):** Using `emit_round4_certs.cpp` / `climb_ladder_r5.cpp` (in `r6_mask_hoisting/`), certify $(P_3 \square P_2)^{+\mathrm{ext}} = 16$ (`13` vars) and $(P_3 \square P_3)^{+\mathrm{ext}} = 28$ (`21` vars) in FC $U_2$, and compute the **exact 3-corner boundary complexity table** on `(v_0, v_1, v_2)` (all $2^3 = 8$ protection/satisfaction masks plus 1-pendant and 2-pendant states on the 3 right corners).
  2. **8-Tail-State Surjectivity:** Formalize the 3-corner boundary interface $T(t_0, t_1, t_2, x_0, x_1, x_2, Z_{\mathrm{rest}})$ with all $2^3 = 8$ subset tail states on $Z_{\mathrm{rest}}$ (generalizing `u2_inf_sym.jsonl`'s 4-state `g_mask/w_mask` representation to 3 masks `m0/m1/m2`).
  3. **Minimal Coupled Invariant Search:** Upgrade `emit_u2_inf_cert.cpp` to 3-rail symbolic states (`emit_grid3_sym.cpp`) to find the minimal self-transferring invariant set (expect 4–6 coupled invariants tracking odd/even column parity and the center-rail vs outer-rail asymmetry) for the $+11 / +12$ column step, applying **Theorem M1 (Mask-Hoisting)** + **Corollary M4 (Triple-Kill)** to close any remaining 1-gate boundary step.
  4. **Honest Fallback:** If the 3-rail coupled symbolic step hits a genuine multi-gate barrier (e.g., 4-variable kill needed), document the exact minimal symbolic state where it stalls AND prove the sharpest unconditional linear lower bound (e.g., $\ge 11k - c$) while checking `P_3 \square P_3` via SA UB synthesis.

---

### Phase 3 (`[6.2]` + `[2.4]` + `[3.4]`) — Dual-Track Attack on the $m = 6$ Barrier & Universal Protected Tightness

Run **Track A FIRST** (never spend weeks trying to prove a lower bound that might be false!):

#### Track A — Adversarial Counterexample Hunt Against Universal Protected Tightness (`[6.2]`)
Build a dedicated, multi-threaded C++20 bit-parallel UB synthesizer `hunt_protected_ub.cpp` (supporting MON, general $U_2$, and full $B_2$ with XOR) targeting the **5 highest-probability counterexample suspects**:

| Target | Vars ($N$) | $\mathrm{UB}_{\mathrm{match}}$ | Current Best LB | Counterexample Target | Exact $2^N$ TT Cost |
|---|---:|---:|---:|---:|---|
| **`K_{2,4,bare}`** *(diagnostic keystone!)* | **8** | **13** (`4m-3`) | `11` (`3m-1`) | **$\le 12$** (exact SAT/LRAT!) | `256` bits (`4` `uint64`) — **exact!** |
| **`W_6^{+ext}`** (6-spoke Wheel) | **19** | **27** | open | **$\le 26$** | `524,288` bits (`8,192` `uint64`, `< 1 ms`) |
| **`K_{2,6}^{+ext}`** (Phase-transition wall) | **20** | **29** | `28` (v4 FC) | **$\le 28$** | `1,048,576` bits (`16,384` `uint64`, `< 2 ms`) |
| **`B_6^{+ext}`** (6-page Book wall) | **21** | **31** | `30` (v4 FC) | **$\le 30$** | `2,097,152` bits (`32,768` `uint64`, `< 5 ms`) |
| **`K_6^{+ext}`** (6-clique, max density) | **21** | **32** | open | **$\le 31$** | `2,097,152` bits (`32,768` `uint64`, `< 5 ms`) |

**Concrete Track-A Search Methodology:**
1. **Exact `K_{2,4,bare}` Test First (Zero Ambiguity):** Extend `emit_lrat_fc.cpp` (`8e2cfe67...`) / `check_k23_bare.cpp` (`bd59a96c...`) to determine the EXACT complexity $B_{\mathrm{mon}}(K_{2,4,\mathrm{bare}})$ and $B_{U_2}(K_{2,4,\mathrm{bare}})$ at `G = 12` vs `13` (8 variables; symmetry group $S_2 \times S_4$ of order 48 reduces bottom-gate orbits dramatically).
   - **If $B_{U_2}(K_{2,4,\mathrm{bare}}) \le 12$:** IMMEDIATELY check whether plugging that $\le 12$-gate bare circuit into $K_{2,4}^{+\mathrm{ext}}$ or $K_{2,6}^{+\mathrm{ext}}$ breaks `5m - 1`!
   - **If $B_{U_2}(K_{2,4,\mathrm{bare}}) = 13$:** Confirms the $\Omega(m)$ drop on $K_{2,m,\mathrm{bare}}$ is a genuine *proof-system* barrier, NOT a real sub-$\mathrm{UB}_{\mathrm{match}}$ circuit!
2. **Guided Non-Monotone Gadget Injection (`README_R5_FAMILIES.md` Thm 7C):** Directly seed SA on $K_{2,6}^{+\mathrm{ext}}$ (`G = 28`) and $B_6^{+\mathrm{ext}}$ (`G = 30`) with the explicit non-monotone fanout-1 controlling-$1$ gadget identified in Theorem 7C (`g_{b_1} = b_1 ∨ (¬C'_a ∧ C'_b)`, `g_{a_1} = a_1 ∨ (g_{b_1} ∧ C'_a)`), as well as partial-matching perturbations and multi-hub-sharing templates.
3. **Bit-Parallel C++20 SA + Exact Subcircuit Resynthesis:**
   - Initialize from the exact $\mathrm{UB}_{\mathrm{match}}$ circuit, delete 1 gate (reaching $\mathrm{UB}_{\mathrm{match}} - 1$), and optimize exact Hamming distance over **ALL $2^N$ truth-table rows** (for $N \le 21$, exact full-table SIMD/64-bit bitwise evaluation costs `< 5 ms` per candidate, or `< 0.05 ms` on a 16,384-row hard-witness subset with mandatory full-$2^N$ verification whenever subset error hits `0`!).
   - Run `≥ 10^8` SA proposals per target across 8 threads (`OMP_NUM_THREADS=8`), testing BOTH monotone $\{\mathrm{AND}, \mathrm{OR}\}$, general $U_2$, and full $B_2$ (with XOR).
   - **Mandatory Calibration:** Confirm the exact same SA engine reliably discovers known sub-$\mathrm{UB}_{\mathrm{match}}$ circuits on `Two_C4_bridge` (`11 < 13`), `C_4` bare (`3 < 5`), and planted `20`-var `28`-gate circuits before trusting a "0 counterexamples found" result!

#### Track B — Breaking the $m = 6$ Barrier via Multi-Clause Mask-Hoisting / Hub-Pivot (`[2.4]` + `[4.1-families]`)
Execute if Track A finds **0 counterexamples** on $K_{2,6}^{+\mathrm{ext}}, B_6^{+\mathrm{ext}}, W_6^{+\mathrm{ext}}, K_6^{+\mathrm{ext}}$ (especially if $K_{2,4,\mathrm{bare}} = 13$):
1. **Why v4 Stalls at $m = 6$:** On $K_{2,m}^{+\mathrm{ext}}$, pinning $x_1 = 0$ leaves `4m` under v4 (`m - 2` below `5m - 2`) because any 1-var cofactor of $K_{2,m,\mathrm{bare}}$ drops by $m + 1$.
2. **Mask-Hoisting on Page Partition $P_i = \{a_i, b_i, x_i\}$ vs Tail $Z_i$:** Apply **Theorem M1 / Corollary M3** to a single page $(a_1, b_1, x_1)$ of $K_{2,m}^{+\mathrm{ext}}$ (or a 2-page prefix $P = \{a_1, b_1, x_1, a_2, b_2, x_2\}$):
   - Every page bit $x_i$ satisfies $B(K_{2,m}|_{x_i = 1}) = 5(m-1) - 1 + 2 = 5m - 4$ (drop `-3`), and $K_{2,m}|_{x_i = 0}$ loses the external bit of vertex $i$.
   - Test whether **Global $U_2$ Mask-Hoisting** eliminates all `(x_i, Z)` and `(a_i, Z)` gates whose `Z`-wire omits `{x_A, x_B}`, forcing every minimal gate in the $m$-page cone to either couple within a page or feed directly from the hub variables `{x_A, x_B}` (allowing a **Hub-Pair Multi-Clause Pivot** analogous to `MON_OR_UNIT_PIVOT`, but valid in general $U_2$!).
3. **Concrete Milestone Ladder:**
   - Milestone B1: Close $K_{2,6}^{+\mathrm{ext}} = 29$ and $B_6^{+\mathrm{ext}} = 31$ at Tier A (standalone audited cert + Python verifier).
   - Milestone B2: Close $W_6^{+\mathrm{ext}} = 27$ and $K_6^{+\mathrm{ext}} = 32$ at Tier A.
   - Milestone B3: Lift the new rule to an infinite proof $B(K_{2,m}^{+\mathrm{ext}}) = 5m - 1$ and $B(B_m^{+\mathrm{ext}}) = 5m + 1$ for ALL $m \ge 2$!

---

## 4. Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions

### Mandatory Verification & Falsification Gates
1. **Theorem M1 Adversarial Falsifier (`falsify_mask_hoisting.py`, exit code 0):**
   - Must test **$\ge 200,000$ general $U_2$ circuits** — explicitly including **NON-MONOTONE** target functions $F(P, Z)$ and BOTH $c_0 = 0$ (AND-mask) and $c_0 = 1$ (OR-mask) hoisting — with **$\ge 5,000$ non-vacuous hoisting hits** (including hits where $g^*$ feeds a side input of $M_{\mathrm{top}, Z}$) and **0 VIOLATIONS** (`is_acyclic`, exact $2^n$ truth-table match, `M_top_after ≥ M_top_before + 1`).
2. **New Rule Soundness Gate (Before Using Any New Multi-Clause / Hub-Pivot Rule):**
   - Every new atomic rule proposed in Phase 2 or Phase 3 Track B MUST pass:
     1. Complete analytical proof checked step-by-step against general FC $U_2$ (not just MON!);
     2. Standalone hostile falsification over **$\ge 200,000$ random + SA-targeted $U_2$ circuits** with `0` violations and `≥ 1,000` tight boundary hits;
     3. Independent pure-Python 3 stdlib verifier with `8/8` tamper/forgery rejection tests (matching `verify_families_r5.py` standards).
3. **Counterexample Acceptance Gate (Track A — `[6.2]`):**
   - Any claimed counterexample circuit $C$ beating $\mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$ (e.g., `28` gates for $K_{2,6}^{+\mathrm{ext}}$, `30` for $B_6^{+\mathrm{ext}}$, `26` for $W_6^{+\mathrm{ext}}$, or `31` for $K_6^{+\mathrm{ext}}$) is **ONLY accepted** after an independent, zero-dependency Python 3 verifier checks:
     1. Exact graph-to-CNF construction and independent Edmonds Blossom $\nu(G)$ confirming $\mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$;
     2. Acyclicity and basis membership (MON / $U_2$ / $B_2$) with exact gate count $|C| < \mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$;
     3. **Exhaustive 100% truth-table equivalence across ALL $2^N$ inputs** (zero sampling — $2^{21} = 2,097,152$ rows takes `< 2s` in bit-parallel Python `int` operations!).
4. **Track-A Non-Vacuous Calibration Gate:**
   - Before declaring "0 counterexamples found" in Track A, `hunt_protected_ub.cpp` MUST pass a positive calibration test recovering `Two_C4_bridge = 11 < 13` AND recovering $\ge 9/10$ random planted 20-var 28-gate $U_2$ circuits (or perturbed matching circuits) so an inert optimizer cannot produce a false negative.
5. **Exact SAT/LRAT Calibration Gate (for `K_{2,4,bare}`):**
   - Must pass `100/100` random planted FC $U_2$ circuit SAT calibrations (`0` false UNSATs) and pure-Python LRAT RUP replay + pure-v4 base-LB closure (matching `verify_lrat_fc_exact.py`, `58bc3774...`).

### Explicit Stop Conditions & Honest Outcome Matrix
| Outcome | Condition | Scientific Disposition |
|---|---|---|
| **Major Refutation (Tier A)** | Track A finds a $2^N$-verified $U_2$ (or MON) circuit with $|C| < \mathrm{UB}_{\mathrm{match}}(G^{+\mathrm{ext}})$ on $K_{2,6}, B_6, W_6,$ or $K_6$. | **DISPROVES Universal Protected Tightness (`[3.4]`, `[6.2]`)!** Immediately halt Track B LB attempts on that family, publish exact counterexample circuit + pure-Python $2^N$ verifier, and determine the exact threshold $m_0$ where tightness breaks. |
| **Major Positive Proof (Tier B / Tier A)** | Phase 1 proves Theorem M1 + Corollaries M2–M4; Phase 2 closes infinite Fans/Wheels/Prisms/Möbius (and/or $3 \times k$ Grids); Track B closes $K_{2,6} = 29, B_6 = 31$. | Emit standalone JSONL certs + zero-dependency Python verifiers + `≥ 200k` falsifiers, upgrading each closed family to Tier A/B. |
| **Honest Sharp Barrier (Tier D)** | Track A passes calibration and finds `0` sub-$\mathrm{UB}_{\mathrm{match}}$ circuits after `≥ 10^8` proposals/target, AND `K_{2,4,bare} = 13` is confirmed, YET Mask-Hoisting + Hub-Pivot still fails to close $K_{2,6} = 29$ or $P_3 \square P_k$. | **STOP cleanly — never weaken soundness!** Archive the exact minimal unresolved sub-instance (exact CNF, `UB_match`, best proved LB, and explicit realizing circuit gadget for the stalled case) as a verified barrier map for Round 7. |

---

## 5. Self-Contained Copy-Pasteable Continuation Prompt

```markdown
You are executing Continuation Unit CU2: **General Pure-Tail Mask-Hoisting Theory, Bounded-Pathwidth Protected Families, & the Universal Protected Tightness Frontier** (covering post-mortem items `[2.4]`, `[3.4]`, `[4.1-families]`, `[5.1]`, `[6.2]`, `[6.4]`).

### Hard Rules & Workspace Boundaries
- NEVER touch `/home/bcdennis/Projects/moustales`.
- Put ALL new files inside a new directory `r6_mask_hoisting/` under `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch`.
- Use `OMP_NUM_THREADS=8` max for parallel C++20 workloads.
- Every new proof rule requires `≥ 200,000`-circuit adversarial $U_2$ falsification (`0` violations) + pure-Python verifier; every claimed UB counterexample requires **100% exhaustive $2^N$ truth-table verification** in pure Python.

### Ground-Truth Source Files to Inspect First
1. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` (SHA-256 `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3`)
2. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/falsify_u2_inf_ladder.py` (SHA-256 `5c8455b0b8de98cdff3aca0d2647b37d2b48fc90b304a4f94ec881f5389a0273`)
3. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_families/README_R5_FAMILIES.md` (SHA-256 `e3d027ec6bc2f41980c03a7a4aba2cbb6c34c5d7727898656ea42de4d44574ee` — especially Theorem 7C on the $m = 6$ barrier & explicit non-monotone gadget!)
4. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_families/verify_families_r5.py` (SHA-256 `e832730ae9b3ecc137a9565734b91651566dc12f9ed5462a1b3dea0ccc3f70f9`)
5. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_families/check_k23_bare.cpp` (SHA-256 `bd59a96cf90c1a0184208bf659a89bdd83e976e4cb2370894643db54efe44ead`)
6. `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_lrat_fc.cpp` (SHA-256 `8e2cfe670f7c98e817e17b826a7e4e22fa6a13d33694d195699aa2635a1087df`)

### Ordered Execution Plan
1. **Phase 1 — Abstract General Pure-Tail Mask-Hoisting (`[5.1]`):**
   - Write `PURE_TAIL_MASK_HOISTING.md` proving Theorem M1 (general non-monotone $U_2$ top mask-chain $|M_{\mathrm{top}, Z}|$ surgery for both $c_0 \in \{0, 1\}$), Corollary M2 (Zero-Support Essentiality Filter), Corollary M3 (Monotone Dependency Amplification), and Corollary M4 (Abstract Triple-Kill DAG Funnel Lemma).
   - Write & run `falsify_mask_hoisting.py`: `≥ 200,000` general (including non-monotone!) $U_2$ circuits, `≥ 5,000` hoisting hits, `0` violations.
2. **Phase 2 — Bounded-Pathwidth Infinite Protected Families (`[4.1-families]`, `[6.4]`):**
   - **2A (Fans & Wheels):** Compute exact 2-corner boundary table for $F_{1,3..5}$; apply Mask-Hoisting + period-2 coupled induction to prove $B(F_{1,m}^{+\mathrm{ext}}) = 5m - 2 - \lfloor(m+1)/2\rfloor$ ($\forall m \ge 2$) and lift via rim-edge cut to $B(W_m^{+\mathrm{ext}}) = 5m - \lfloor(m+1)/2\rfloor$ ($\forall m \ge 3$), emitting symbolic JSONL + pure-Python verifier.
   - **2B (Prisms & Möbius Ladders):** Reduce $Y_k^{+\mathrm{ext}}$ and $M_k^{+\mathrm{ext}}$ ($7k - 1$, $\forall k \ge 3$) via the 2 wrap-around edges directly to the already-proved all-$k$ $U_2$ ladder states ($F_k = 7k - 5, Q_k = 7k - 3$), plus check the all-$k$ parity-twist `+1` jump on `Y_k + 2p` vs `M_k + 2p`.
   - **2C (Pathwidth-3 $3 \times k$ Grids $(P_3 \square P_k)^{+\mathrm{ext}}$, `UB = 13k - 7 - ⌊3k/2⌋`):** Certify $k = 2$ (`16`) and $k = 3$ (`28`) first, compute the exact 3-corner boundary complexity table, implement 8-tail-state surjectivity in a 3-rail symbolic prover, and either close the period-2 (`+23`) coupled induction or isolate the exact minimal 3-rail obstruction.
3. **Phase 3 — Dual-Track Attack on $m = 6$ & Universal Protected Tightness (`[6.2]`, `[2.4]`, `[3.4]`):**
   - **Track A FIRST (Refutation / Counterexample Hunt):**
     1. Run exact SAT/LRAT (with `100/100` planted calibration) on `K_{2,4,bare}` (`8` vars, `UB = 13` vs `3m-1 = 11`) to test if `B(K_{2,4,bare}) ≤ 12` or `= 13`.
     2. Build & calibrate bit-parallel C++20 `hunt_protected_ub.cpp` (must recover `Two_C4_bridge = 11 < 13` first!), seed with the Theorem 7C non-monotone gadget, and run `≥ 10^8` SA proposals/target across MON, $U_2$, and $B_2$ on `W_6^{+ext}` (`27`), `K_{2,6}^{+ext}` (`29`), `B_6^{+ext}` (`31`), and `K_6^{+ext}` (`32`). Verify any sub-`UB_match` hit on 100% of all $2^N$ inputs in pure Python!
   - **Track B (Only if Track A finds 0 counterexamples):** Lift Theorem M1 + a Hub-Pair Multi-Clause Pivot to close $K_{2,6}^{+\mathrm{ext}} = 29$, $B_6^{+\mathrm{ext}} = 31$, and (if possible) all $m \ge 6$ — subject to the mandatory `≥ 200k`-circuit falsifier gate.
4. Deliver a complete report with exact file paths, SHA-256s, epistemic tiers, and exit-code-0 verification logs.
```
