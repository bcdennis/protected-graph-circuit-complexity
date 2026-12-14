# Adversarial Proof Audit Report (`FC` / $U_2$ Circuit Complexity Proofs)

**Auditor:** `@proof-auditor` (Adversarial Referee)  
**Scope:**
1. [PROOF_COVER_Q3_19.md](PROOF_COVER_Q3_19.md) + [verify_q3_19_kernel.py](../verifiers/cover_q3_19/verify_q3_19_kernel.py)
2. [climber_theorems_proof.md](climber_theorems_proof.md) + [verify_climber_human_proofs.py](../verifiers/climber/verify_climber_human_proofs.py) + [verify_all_climber_certs.py](../verifiers/climber/verify_all_climber_certs.py) + [verify_batch3.py](../verifiers/climber/verify_batch3.py)

**Supporting Audit Artifacts (in `scratch/audit/`):**
- C++ Exhaustive Rule False-Positive Hunter: [fp_hunter.cpp](../verifiers/audit/fp_hunter.cpp)
- Consolidated Exhaustive Run Logs (**314.8 billion** circuits enumerated, **0 violations**): [fp_hunter_summary.log](../verifiers/audit/fp_hunter_summary.log)
- Deep Theorem 8/9 & Line-227 Replay Verifier: [audit_climber_deep.py](../verifiers/audit/audit_climber_deep.py) ([audit_climber_deep.log](../verifiers/audit/audit_climber_deep.log))

---

## Executive Summary & Per-Claim Verdict Table

All core theoretical breakthroughs — **Exact $B(\text{COVER}(Q_3)) = 19$**, **Rules A/B/C**, **`DAG_DESCENT_FG`**, **Universal Disjoint-`NON_RO`**, **Lemma P4**, **Theorem 5B**, and **Theorems 6–10** — **survived full adversarial line-by-line refereeing and 314.8 billion exhaustive C++ `FC` circuit checks with ZERO false positives**.

However, our adversarial audit caught **2 concrete defects** in `climber_theorems_proof.md` Sections 7–8 / `verify_batch3.py` (neither breaks any headline theorem, but both MUST be patched before publication) and **3 minor expositional gaps** in Theorem 8 Step 4, Theorem 9(2), and `DAG_DESCENT_FG` Step 5A:

| Claim / Artifact | Verdict | Summary of Findings |
|---|---|---|
| **Rule A (`km = 10`)** (`PROOF_COVER_Q3_19.md` §1) | **SOUND** | All 5 steps, all collisions ($s(h_1)=h_2$, $u^*\in\{h_1,h_2\}$, $t_1=s^*$, $u^*=h_1$, $u^*=t_1$), and both 3-to-2 collapses verified. Kernel checks all hypotheses. 0 violations across 8.74M per-quad checks ($n \le 6$). |
| **Rule B (`km = 11, 12`)** (`PROOF_COVER_Q3_19.md` §1) | **SOUND** | All 4 steps & collisions verified (incl. $s(g^*)=s(h_1)=w$ collapse and $u^*=h_1$ under $(1-a,1-b)$). Kernel checks all hypotheses. 50,400 premise hits on Steps 1–3, 0 violations. |
| **Rule C (`km = 13, 14`)** (`PROOF_COVER_Q3_19.md` §1) | **SOUND** | Gate distinctness criterion, non-constancy via $f\|_\sigma$, zero-slack wire-counting forcing $\text{out}_C(g^*)\subseteq U\setminus\{g^*\}$, and kernel checks all verified. 31,770 true positives at `need = B`, 0 violations. |
| **`DAG_DESCENT_FG` (Steps 1–7) + `verify_q3_19_kernel.py`** (`PROOF_COVER_Q3_19.md` §3) | **SOUND** | All 7 steps & every collision verified (minor expositional polish in Steps 2 & 5A noted below). Kernel checks every hypothesis (global bounds, non-constancy, $z$-dependences, $f\|_{z=1}$ essentiality for all $w\notin\{x,y,z\}$, full quad coverage). 4,680 premise hits on Steps 1–3, 0 violations. |
| **Universal Disjoint-`ESS` & Disjoint-`NON_RO`** (`PROOF_COVER_Q3_19.md` §4) | **SOUND** | Equality-case wire counting forces $d_{\text{in}}(s)=2$ for all $s\in S_{\mathbf{a}^*}$, $S_{\mathbf{a}^*}=S_0$ independent of $\mathbf{a}^*$, forest partition $\{T_w\}_{w\in W_0}$, and both directions of $f(\mathbf{a})\equiv\bigwedge_{w\in W_0}(T_w(\mathbf{a})=c_w)$. Holds for arbitrary (non-monotone) functions. 72,074 hits ($n=6$), 0 violations. |
| **Corollary 1 ($2^8$ partial $Q_3$s) & §5 ($Q_3\land Q_3\ge 38$, $\text{COVER}(Q_4)\ge 47$)** | **SOUND** | All `PIN_1` essentiality checks, No-FG lifting by $+(B(h)+1)$, and Lemma P4 / P2 kills verified. |
| **Lemma P4** (`climber_theorems_proof.md` §1) | **SOUND** | All collisions ($h\in S_g$ with $|S_g|=1$ vs $|S_g|\ge 2$, $s_g=s_h$) verified. 1.14M premise hits across monotone $n\le 6$ and all 4-var functions, 0 violations. |
| **Theorem 5B & Hybrid Thm 5/5B** (`climber_theorems_proof.md` §1) | **SOUND** | Degree/matching bound $d_G(u)+ \Phi(G-u) = \Phi(G)-1-(d_G(u)-(\nu(G)-\nu(G-u)))\ge\Phi(G)-4$ exact. (Remark: `Grid3x3_v1_p >= 21` vs $\Phi=22$ still suffices because $3+21=24=28-4$ meets Lemma P4.) |
| **Theorem 6 (Disjoint-$K(F_1)$, $Q_m$, $\text{COVER}(C_{2k+1})$, Disjoint Composition)** | **SOUND** | 6-line proof of $B(h\land K(F_1))=B(h)+8$ exact; Lemma P2 on $\text{COVER}(C_{2k+1})$ ($k\ge 1$) verified; uniform $+\beta(h)$ lifting of Lemmas 0–3, 4A, 4B verified. |
| **Theorem 7 (Pinned Forest Conjunction)** (`climber_theorems_proof.md` §3) | **SOUND** | Valid-$S$ matching upper bound, Case 1/2 peeling, and Theorem 1 extension to $H_p$ verified. (1 tiny phrasing slip: Case 1 $e_p$-essentiality witness should specify $x_p=0$ when $p\notin S_0$.) |
| **Theorem 8 (All Pseudoforests)** (`climber_theorems_proof.md` §4) | **GAP-FIXABLE** | Theorem is **TRUE** and Steps 1–3 (incl. Lemma 4C with pinned $S\setminus\{u\}$) & Step 4 Lemma P2 are sound. **3 minor prose gaps in Step 4 Type 3 & 4** (omitted $\ell\ge 3, s$ even case; compressed unpinning of $v\in S$ critical for the 2-hub triangle $C_3+w_0+w_1$; arithmetic typo `"1+(N-3)"`). Exact fix given below and verified across all 167 reduced hairy cycles $m\le 9$ (1,882 checks). |
| **Theorem 9 (All Roses & All Barbells)** (`climber_theorems_proof.md` §5) | **GAP-FIXABLE** | Theorem 9(1) (Roses + hub tree) is **SOUND**. In Theorem 9(2) (Barbells, line 173), cycle-edge deletion on $C_3$ or $C_4$ can peel down to $r=2$ leaves at $u$ with $x_u=x_v=0$ rather than a final $P_2$-tail; still gives exact $\Phi(C_R)+3r=\Phi(G-e)-2$ via Theorem 1 ($r=2$). Verified across all 162 replays ($m,n\in 3..7$). |
| **Theorem 10 ($d\ge 3$ Hubs) & Corollary 10A ($K_4\cdot T$)** (`climber_theorems_proof.md` §6) | **SOUND** | Wire-counting ($|G_{\text{out}}|\le 2d-4$), slot-counting with $g_i$ fanout $\ge 2$ and cross-wires ($g_i\to h_j$ for $j\neq i$ impossible when $\text{fo}(g_i)=1$), and Step 7 DAG cycle are completely rigorous. |
| **Batch 3 Compact Thm 5B proof of $K_{3,4}^+ = 27$** (`climber_theorems_proof.md` line 208 & `verify_batch3.py` line 34) | **BROKEN** *(fixable)* | **Off-by-one bug:** `K24_p.cert` only certifies $B(K_{2,4}^+)\ge 18$, whereas $\Phi(K_{2,4})=2(8)+6-1-2=\mathbf{19}$! For 3-side vertices $u$ ($d=4$), $4+18=22=\Phi(K_{3,4})-5 < \Phi(K_{3,4})-4$, failing Theorem 5B. *(Headline $K_{3,4}^+=27$ remains 100% proved by Batch 1's direct `K34_p >= 27` cert.)* Fix: re-export `K24_p >= 19` and add `need == phi` + vertex-orbit assertions to `verify_batch3.py`. |
| **Negative Remark on Subdivided $K_{1,3}$ at $x_0=0$** (`climber_theorems_proof.md` line 227) | **BROKEN** | **False claim:** Line 227 claims subdivided $K_{1,3}$ at $x_0=0$ drops by 2 ($\Phi-2=13<14$). Counterproof (4 lines, mechanically verified in `audit_climber_deep.py`): `PIN_1(x_{u_3}=0)` + `SPLIT_2(x_{w_3})` + `PIN_1(e_3=1)` yields $f_{P_5^+}$ ($B=10$) on both branches, proving **$B(f_{(\text{subdiv } K_{1,3})^+}|_{x_0=0})=14=\Phi-1$**! *(Does not affect Theorem 7.)* |

---

## 1. Detailed Audit of `PROOF_COVER_Q3_19.md` & `verify_q3_19_kernel.py`

### 1.1 Rules A (`km = 10`), B (`km = 11, 12`), and C (`km = 13, 14`) — **SOUND**
- **Rule A (`km = 10`):**
  - *Step 1:* $d_x=2$ ($f|_{y=b}$ depends on $x$) forces $\text{fo}_C(x)\ge 2$ since $g^*$ becomes constant at $y=b$. $B(f|_{x=1-a})\ge\text{need}-3$ allows $\le 2$ deaths, forcing $\text{fo}_C(x)=2$ ($\text{out}(x)=\{g^*,h_1\}$) and $x=a$ controlling at $h_1$ (else $\{g^*,h_1,s(h_1)\}$ gives 3 distinct deaths because $g^*$ is a first gate). Symmetrically $\text{out}(y)=\{g^*,h_2\}$, $y=b$ controlling at $h_2$.
  - *Step 2:* $h_1\neq h_2$ since in `FC`, two gates with identical inputs $(x,y)$ and identical controlling values $(a,b)$ compute $\pm g^*$, violating minimality.
  - *Step 3:* If $h_1\in\text{out}(g^*)$, either $h_1=(x=a)\lor(g^*=c_{\text{ctrl}})=\pm g^*$ (non-minimal) or $h_1=(x=a)\lor(g^*\neq c_{\text{ctrl}})$, which evaluates to constant `1` under $y=1-b$. Since $f|_{y=1-b}$ is non-constant, $h_1\neq\text{out}$, yielding 4 distinct deaths $\{g^*,h_1,s(h_1),h_2\}$ (or $\{g^*,h_1,h_2,s(h_2)\}$ if $s(h_1)=h_2$, as $h_2$ then has both inputs $y=1-b$ and $h_1=1$ constant), contradicting $B(f|_{y=1-b})\ge\text{need}-3$.
  - *Step 4:* Under $(1-a,1-b)$, $\text{out}(g^*)\cap\{h_1,h_2\}=\emptyset$ gives $3+\text{fo}_C(g^*)\le 4 \implies \text{fo}_C(g^*)=1$ (unique $s^*$). If $g^*=1-c_{\text{ctrl}}$ were controlling at $s^*$, $u^*\in\text{out}(s^*)$ yields 5 distinct deaths in all collision cases ($u^*\notin\{h_1,h_2\}$, $u^*=h_1$ with $s(h_1)\neq h_2$, and $u^*=h_1$ with $s(h_1)=h_2$ cascading to $s(h_2)$).
  - *Step 5:* Under $x=a$, $g^*=c_{\text{ctrl}}$ controls $s^*$ (killing $u^*$) and $x=a$ controls $h_1$ (killing $t_1$). All collision cases ($t_1=s^*$, $u^*=h_1$, $u^*=t_1$) checked:
    - $t_1=s^*,\text{fo}(h_1)=1$: $\{g^*,h_1,s^*\}$ is constant $c_0$ at $x=a$ and a single 2-input gate $q=\ell_y\;\text{op}\;\ell_{A_1}$ at $x=1-a$ ($A_1$ cannot depend on $g^*,h_1,s^*$ since $\text{out}(g^*)=\text{out}(h_1)=\{s^*\}$), replaced by 2 gates (`q` and `(x=a) ? c_0 : q`), contradicting minimality.
    - $u^*=h_1,\text{fo}(s^*)=1$: $\{g^*,s^*,h_1\}$ is constant $c_0$ at $x=a$ and $\pm(\ell_y\;\text{op}\;\ell_K)$ at $x=1-a$ ($K$ cannot depend on $g^*,s^*,h_1$ since $\text{out}(g^*)=\{s^*\},\text{out}(s^*)=\{h_1\}$), replaced by 2 gates.
    - Higher fanouts and $u^*=t_1$ all cascade cleanly to 5 distinct deaths.
- **Rule B (`km = 11, 12`):** Expanded Step 3 completely across $S_g\cap S_h\neq\emptyset$ (forces $\text{fo}(g^*)=\text{fo}(h_1)=1$ via 5-death cascades even when a second successor collides with $s(w)$, then 3-to-2 collapse) and $S_g\cap S_h=\emptyset$ (forces $\text{fo}(g^*)=\text{fo}(h_1)=1$ and $g^*=c_{\text{ctrl}}$ non-controlling at $s^*$, checking $u^*=t_1$ and $u^*=h_1$). Step 4 yields $\ge 4$ deaths under $(1-a,1-b)$ even if $u^*=h_1$.
- **Rule C (`km = 13, 14`):** Distinctness check `depends_on(fc_i, v_j) or depends_on(fc_j, v_i) or fc_i != fc_j` is sound because a shared 2-input De Morgan gate on two fanout-1 inputs $(v_i,v_j)$ outputs the same controlling constant under $v_i=c_i$ and $v_j=c_j$, making $f|_{v_i=c_i}=f|_{v_j=c_j}$ independent of both $v_i,v_j$. Non-constancy of $f|_\sigma$ forces $\text{out}\notin S$ and non-constancy of every $f|_{v_k=c_k}$. Exact zero slack ($|C|-B(f|_\sigma)\le (\text{need}-1)-(\text{need}-u-|R|-1)=u+|R|$) forces $S'=S^*$ and $|S^*|+|W|=|R|$, blocking any wire from $g^*\in U\setminus R$ to $V(C)\setminus U$. Since $\text{fo}_C(g^*)=1$ (from Rule B Steps 1–3) and $g^*\neq\text{out}$, $g^*$ feeds a unique $g_q\in U\setminus\{g^*\}$, so $v_q=c_q$ cuts off $y$, contradicting `depends_on(f|_{v_q=c_q}, y)`.

### 1.2 `DAG_DESCENT_FG` (Steps 1–7) & Kernel Audit — **SOUND**
Every collision case across Steps 1–7 was verified:
- **Step 2 ($h_1=1$ non-controlling at $t_1$):** If $h_1=1$ controlled $t_1$, its successor $v_1\in\text{out}(t_1)$ yields 5 distinct deaths under $x=1$ even in the collision $v_1=s^*$ (then $s^*$ receives two constants $g^*=1$ and $t_1=\text{const}$, cascading to $u^*\in\text{out}(s^*)$ with $h_1\prec t_1\prec s^*\prec u^*$). *(Expositional suggestion: mention the $v_1=s^*$ collision in 1 clause.)*
- **Step 2 ($t_1\neq h_2$):** Since $\text{out}(h_1)=\{t_1\}=\{h_2\}$, setting $y=1$ makes $h_2=1$, turning $h_1$ into dead code; by acyclicity $h_1\prec h_2\prec t_2$, so $\{g^*,s^*,h_2,t_2,h_1\}$ are 5 distinct deaths.
- **Step 3 ($h_1\notin\text{out}(s^*)$, $s^*=0$ non-controlling at $u^*$, $K$ not fanout-1 gate):**
  - If $h_1\in\text{out}(s^*)$ and $\text{fo}(s^*)\ge 2$, even the hidden subcases $u^{**}=t_1,s(t_1)=h_2$ (cascades to $t_2$) and $u^{**}=h_2,t_2=t_1$ (both inputs of $t_1$ constant under $(0,0)$, cascades to $s(t_1)$) produce 6 distinct deaths.
  - If $h_1\in\text{out}(s^*)$ and $\text{fo}(s^*)=1$, $\{g^*,s^*,h_1\}$ is constant `1` at $x=1$ and $\ell(y\land K)$ (1 gate) at $x=0$, collapsing 3 gates to 2 even though $g^*=1$ is non-controlling at $s^*$.
  - If $s^*=0$ controlled $u^*$ and $v^*\in\text{out}(u^*)$ collided with $h_1$, $h_1$ gets two constants under $(0,0)$ and cascades to $t_1\neq h_2$, giving 6 distinct deaths.
  - Since $K\neq g^*$ (distinct inputs of $s^*$), $K\notin\{s^*,u^*\}$ (acyclicity), and $K\notin\{h_1,h_2\}$ (since $t_1,t_2\neq s^*$), $K\notin D_{00}$, so a fanout-1 gate $K$ becomes a 6th death (dead code) under $(0,0)$.
- **Step 5 (Cases 5A & 5B):**
  - When $\text{fo}_C(z)=2$, $z=0$ cannot control $G_1$ even if $s(G_1)=G_2$ (cascades to $s(G_2)$, giving 3 distinct deaths under $z=0$).
  - *Case 5A:* $G_z\in D_{00}\cup(D_{10}\cap D_{01})\setminus\{g^*\}=\{s^*,u^*,h_1,h_2\}\cup(\{t_1\}\cap\{t_2\})$. Eliminations of $s^*,h_1,h_2,t_1=t_2$ are airtight (note: $G_z\neq h_1$ doesn't even need hypothesis (2) on $(x,z)$ because Step 1 already guarantees $x=1$ controls $h_1$, cutting off $z$ under $x=1$). Once $G_z=u^*$, we have $u^*\neq t_1$ because $u^*$'s two inputs are $(s^*,z)$, not gate $h_1$, so $u^*\notin D_{10}$ genuinely survives in $C_{10}$, forcing $u^*=z\lor s^*$. *(Expositional suggestion: note $u^*\neq t_1$ explicitly in Case 5A.)*
  - *Case 5B:* All 4 pair types $\{s^*,u^*\},\{s^*,h_1\},\{h_1,h_2\},\{u^*,h_1\}$ verified, including $\{h_1,h_2\}$ with $t_1=u^*$ (where $u^*\neq\text{out}$ because $f|_{0,0,z=1}$ is non-constant, and $h_2\notin\text{out}(u^*)$ because $h_2=y\lor z$ is a first gate) and $\{u^*,h_1\}$ (where $\{g^*,s^*,u^*,h_1,t_1\}$ are already 5 distinct deaths under $z=1$ before even counting $s(u^*)$).
- **Step 6 ($K\neq\pm w$):** $w\notin\{x,y,z\}$ (all consumers of $x,y,z$ accounted for). Under $z=1$, $u^*=1$ cuts off $s^*$, so `depends_on(f|_{z=1}, w)` forces $h_w\notin\{g^*,s^*,u^*\}$. At $w=c_K$, $\{g^*,s^*,u^*,h_w\}$ all die (4 deaths). If $c_K=1$ (zero slack), $s(h_w)\notin\{g^*,s^*,u^*\}$ automatically because all three gates already have both input slots accounted for (`(x,y)`, `(g*,w)`, `(s*,z)`), forcing $w=0$ controlling at $h_w$ and killing $\{s^*,h_w,s(h_w)\}$ under $w=0$.
- **Step 7 (Topological Descent):** Finite non-empty $F$, minimal-topo ancestor $g_2$ of $K(g_1)$ lies in $F$, $\text{fo}(g_2)=1<2\le\text{fo}(K(g_1))\implies g_2\neq K(g_1)$, so path $g_2\leadsto K(g_1)$ goes through $s(g_2)$, giving $\text{topo}(K(g_2))<\text{topo}(s(g_2))\le\text{topo}(K(g_1))$, contradiction.
- **Kernel verification (`verify_q3_19_kernel.py`):** Audited all 499 lines. `normalize_cnf`, `restrict_cnf`, `is_read_once`, `km=1..14`, `km=99`, `DAG_DESCENT_FG` global bounds + quad exhaustiveness + Check-6 essentiality (`lines 387–423`), $Q_3$ encoding (`lines 436–444`), and 19-gate monotone circuit (`lines 466–475`) all match the mathematical specification with zero omissions.

### 1.3 Universal Disjoint-`ESS` & Disjoint-`NON_RO` Conjunction Theorem — **SOUND**
Verified every line of the 10-line proof:
- Equality in $N+|S_{\mathbf{a}^*}|\le \sum \text{fo}(a_i) + \sum_{s\in S_{\mathbf{a}^*}} \text{fo}(s) \le 2|S_{\mathbf{a}^*}|+|W_{\mathbf{a}^*}| = N+|S_{\mathbf{a}^*}|$ forces $\text{fo}(a_i)=\text{fo}(s)=1$ and $d_{\text{in}}(s)=2$ (both inputs in $S_{\mathbf{a}^*}\cup\mathbf{a}$) for every $s\in S_{\mathbf{a}^*}$.
- Induction on topological order gives $S_{\mathbf{a}^*}=S_0$ (pure-$\mathbf{a}$ gates) and $W_{\mathbf{a}^*}=W_0$ independent of $\mathbf{a}^*$, partitioning $\mathbf{a}$ into pairwise-disjoint read-once trees $\{T_w(\mathbf{a})\}_{w\in W_0}$ with $|W_0|\ge 1$ ($\text{out}\notin S_0$).
- Both directions of $f(\mathbf{a})\equiv\bigwedge_{w\in W_0}(T_w(\mathbf{a})=c_w)$ hold without requiring monotonicity of $f$ or $h$.

---

## 2. Detailed Audit of `climber_theorems_proof.md` & Cert Verifiers

### 2.1 Lemma P4, Theorem 5B, Theorem 6, Theorem 7, Theorem 10 — **SOUND**
- **Lemma P4:** Verified all cases (`y=1-b` forcing $\text{fo}(y)=2$ with common ctrl $b$; `y=b` handling $S_g=\{h\}$ via 2-variable collapse of all 12 functions constant at $y=b$, and otherwise $s_g\neq s_h$ or $s_g=s_h$ cascading to $s'$).
- **Theorem 5B & Hybrid 5/5B:** Verified $\Phi(G-u)+d_G(u) = \Phi(G)-1-(d_G(u)-(\nu(G)-\nu(G-u)))\ge\Phi(G)-4$, and essentiality of all `PIN_1` chains.
- **Theorem 6:** Verified the 6-line `SPLIT_2(x_1)`/`SPLIT_2(t)` proof of $B(h\land K(F_1))=B(h)+8$, the $Q_m$ recurrence, Lemma P2 on $\text{COVER}(C_{2k+1})$ for all $k\ge 1$, and uniform $+\beta(h)$ lifting of Lemmas 0–3, 4A, 4B (including $m=2$ witnesses in Lemma 4B).
- **Theorem 7:** Verified private-leaf matching modification (upper bound), component absorption, Cases 1–4, and Theorem 1 extension to $H_p$ (including Case 2 $T_0=K_2, S_0=\{p\}$ where $H_p|_{e_p=0}$ remains satisfiable). *Minor phrasing note:* In Case 1 (line 99), the essentiality witness for $e_p$ should specify setting $x_p=0$ when $p\notin S_0$.
- **Theorem 10 ($d\ge 3$ Hubs) & Corollary 10A ($K_4\cdot T$):**
  - $\Phi(H_r)=\Phi(G_0-u)+3r+2d$ and slack $s=d-2$ exact.
  - Wire-counting: picking one wire $(g_i\to w_i)$ with $w_i\notin U$ for each $g_i\in G_{\text{out}}$ gives $a$ wires into $S^*\cup W$ (distinct sources from $\{h_1,\dots,h_r\}\sqcup S^* \implies |S^*|+|W|\ge r+a$) and $b$ wires into $S'\setminus S^*$ ($\implies |S'\setminus S^*|\ge\lceil b/2\rceil$). Total deaths $\ge 3r + a + \lceil b/2\rceil \ge 3r + \lceil|G_{\text{out}}|/2\rceil \le 3r + (d-2) \implies |G_{\text{out}}|\le 2d-4$.
  - Slot-counting with cross-wires and fanout $\ge 2$: every $g_i\in G_{\text{in}}$ sends all outgoing wires into $\{h_1,\dots,h_r\}$ (Step 1 rules out $g_i\to g_j$), which have at most $r$ non-$e_k$ input slots total. Even if some $g_k\in G_{\text{in}}$ have $\text{fo}(g_k)\ge 2$ into multiple $h$'s (or if $g_j\in G_{\text{out}}$ also feed $h$'s), $m_1+2m_{\ge 2}\le \sum_{g_i\in G_{\text{in}}}\text{fo}(g_i)\le r \implies m_{\ge 2}\le |G_{\text{out}}| \implies m_1\ge r-2|G_{\text{out}}|\ge (4d-6)-(4d-8)=2$.
  - For each fanout-1 gate $g_i\in G_{\text{in}}$, cross-wire $g_i\to h_j$ ($j\neq i$) is **impossible**: setting $e_j=1$ forces $h_j=1$ and cuts off $x_i$ from `out`, contradicting that $F|_{e_j=1}$ depends on $x_i$. Thus $g_{i_t}\to h_{i_t}$ ($t=1,2$), forcing $h_{i_t}=e_{i_t}\lor(x_{i_t}\land A_{i_t})$, and Step 7 yields the directed cycle $h_{i_2}\leadsto g_{i_1}\to h_{i_1}\leadsto g_{i_2}\to h_{i_2}$.

### 2.2 Theorem 8 (All Pseudoforests) — **GAP-FIXABLE**
- **Steps 1–3 & Step 4 Lemma P2: SOUND.**
  - Lexicographic measure $(c(G),|V|+|E|,|H|-|S|)\in\mathbb{N}^3$ is well-founded; note in Step 1 that Theorem 7 Case 2 never occurs in a unicyclic component because $p\in S_0$ always has both a leaf neighbor and a cycle-ward neighbor ($d_{T_0}(p)\ge 2$).
  - Step 3.1 (Lemma 4C with pinned $S\setminus\{u\}$): verified all three cases ($|\{v_1,v_2\}\cap S|\in\{0,1,2\}$) — unpinning adjacent hubs removes them from $S'$, leaving $S'$ strictly disjoint from $\{u,v_1,v_2\}$ and hence valid in $G_0-u$, with exact zero slack $B(F|_\sigma)\ge (\Phi(G)-|S|-1)-3r_u$.
  - Steps 3.2–3.4 and Step 4 Lemma P2 (both monotone cofactor ways) verified completely.
- **3 Minor Gaps in Step 4 Type 3 & Type 4 (with exact patches):**
  1. **Omitted subcase in Type 3 ($x_u=0$, line 138):** $\ell\ge 3$ with $s$ **even** is not addressed in the $x_u=0$ bullet. **Fix:** Add one clause: *"When $s$ is even, the $x_u=1$ branch already gives $B(F|_{x_u=1})\ge N-2$, forcing $\text{fo}_C(x_u)=1$ directly."*
  2. **Compressed pinned-set unpinning in Type 3 ($\ell=1$, line 138) and Type 4a/4b (lines 142–145):** Line 138 states `"edge e'_R (+1 dup/unpin), and valid pinned pseudoforest G - {u, h_R, w_{h_R}} (..., |S|-1 pinned), yielding (N-9)+5 = N-4"`. When the other endpoint $v$ of $e'_R=(h_R,v)$ is itself a hub ($v\in S$), $e'_R$ **unpins** $x_v$, removing $v$ from the pinned set ($|S_{\text{rem}}|=|S|-2$, with $0$ `PIN_1` instead of $+1$). On the **two-hub triangle** $U_t = C_3 + w_0 + w_1$ (which IS reduced after Steps 1–3!), $v=h_L$ drops to degree $1$ in $G-\{u,h_R,w_{h_R}\}$, so keeping $h_L$ in $S_{\text{rem}}$ would pass an **invalid** pinned set to the IH (where $\Phi(K_2)-1=1$ overestimates $B(b_L)=0$!). **Fix:** Split explicitly: if $v\notin S$, `PIN_1(e'_R=0)` (`+1`) with $S_{\text{rem}}=S\setminus\{h_R\}$ (valid since $d(h_L)=2$) gives $5+(\Phi(G)-10-(|S|-1))=N-4$; if $v\in S$, $e'_R$ unpins $v$ (`+0` `PIN_1`) with $S_{\text{rem}}=S\setminus\{h_R,v\}$ (valid even when $v=h_L$ on $C_3+w_0+w_1$!) giving $4+(\Phi(G)-10-(|S|-2))=N-4$. State the same explicit unpinning removal for $z\in S$ in Type 4a/4b and $z'\in S$ in Type 4b.
  3. **Arithmetic phrasing typo in Type 3 ($\ell\ge 3, s$ odd, line 138):** `"1 + (N - 3) = N - 2"` should read `"1 (x_v=1) + 1 (e'_v=0) + (N - 4) = N - 2"`.
- **Mechanical Verification:** [audit_climber_deep.py](../verifiers/audit/audit_climber_deep.py) replayed every single Type 3 & Type 4 branch with full CNF isomorphism ($m\le 7$), `PIN_1` essentiality, `SPLIT_2` non-constancy, and `is_valid_S` checks across all **167 reduced hairy cycles ($m=3..9$, 1,882 checks)** — **100% PASSED**.

### 2.3 Theorem 9 (All Roses & All Barbells) — **GAP-FIXABLE**
- **Theorem 9(1) (Roses + Hub Tree): SOUND.** Verified tree peeling at $x_0=0$ (both $p\neq 0$ and $p=0$, including $r\ge 2$ leaf stars at $u$), matching formula, Case 1 ($a=1$ triangle included), Case 2 edge/leaf/switch bounds, and Lemma P2.
- **Theorem 9(2) (Barbells): GAP-FIXABLE (minor exposition fix on line 173).**
  - Line 173 says deleting a cycle edge $e\neq e^*$ peels by Theorem 1 `"with H_p unpinning x_u or x_v at the final bridge P_2-tail"`. When $e$ is the opposite edge of $C_3$ in $C_3-e^*-C_4$ (or after peeling on $C_5$, etc.), $C_L-e$ reduces to **$r=2$ leaves attached directly to $u$** (with BOTH $x_u=0,x_v=0$ pinned), NOT a $P_2$-tail.
  - **Fix:** State explicitly that peeling $C_L-e$ either peels a $P_2$-tail at $u$ (unpinning $x_u$ and reducing to Theorem 9(1)/Theorem 8) or terminates in a star of $r\in\{1,2\}$ leaves at $u$ attached to $v$ with $x_u=x_v=0$, where $H_v\equiv f_{C_R^+}$ ($B=\Phi(C_R)$) and Theorem 1 ($r$ leaves, $x_u=0$ already pinned) gives $\Phi(C_R)+3r=\Phi(G-e)-2$. Verified across all **162** cycle-edge and non-hub-switch replays for $m,n\in 3..7$ in `audit_climber_deep.py`.

### 2.4 TWO CONCRETE DEFECTS CAUGHT IN `climber_theorems_proof.md` §§7–8 & `verify_batch3.py` — **BROKEN**

#### Defect 1: Off-by-one bug in Compact Batch 3 Theorem 5B proof of $K_{3,4}^+ = 27$
- **Location:** `climber_theorems_proof.md` line 208 (`K24_p >= 18 (1,094)`) and `verify_batch3.py` line 34 (`("K24_p", 6, k24_e, (1<<6)-1, 18)`).
- **Bug:** $K_{2,4}$ has $|V|=6,|E|=8,\nu(K_{2,4})=2$, so
  $$\Phi(K_{2,4}) = 2(8) + 6 - 1 - 2 = \mathbf{19} \quad (\neq 18).$$
  For a 3-side vertex $u$ of $K_{3,4}$ ($d(u)=4$), `K24_p >= 18` only yields $B(f_{K_{3,4}^+}|_{x_u=1})\ge 4 + 18 = 22 = \Phi(K_{3,4}) - 5 < \Phi(K_{3,4}) - 4$, which **does NOT satisfy Theorem 5B / Lemma P4**!
- **Why it slipped past `verify_batch3.py`:** `verify_batch3.py` never checked `need == phi(n, edges)` and omitted vertex-orbit closure checks for `Oct` and `K_{3,4}`.
- **Impact:** Headline **$B(K_{3,4}^+)=27$ is NOT broken** — it remains unconditionally proved by Batch 1's direct single certificate `K34_p >= 27` (`166,626` steps). Only the compact Batch 3 alternative proof is invalid until `K24_p` is re-exported at `need = 19`.
- *(Related audit check on `Grid3x3_v1_p`: `verify_all_climber_certs.py` line 445 certifies `Grid3x3_v1_p >= 21` whereas $\Phi(\text{Grid}_{3\times 3}-1)=2(9)+8-1-3=22$. Unlike $K_{2,4}$, this **STILL WORKS** for `Grid3x3^+ = 28` because $d(1)=3 \implies 3+21=24=28-4$ meets Lemma P4 directly; the proof of Theorem 5B only requires $B(f_{(G-u)^+})\ge\Phi(G)-4-d_G(u)$.)*
- **Required Fix (`@ladder-climber`):** Re-export `K24_p.cert` at `need = 19`, update `verify_batch3.py` to check `K24_p >= 19` plus full vertex-orbit isomorphism for `Oct` and `K_{3,4}`, and update `climber_theorems_proof.md` line 208.

#### Defect 2: False negative claim on Subdivided $K_{1,3}$ at $x_0 = 0$ (`climber_theorems_proof.md` line 227)
- **Location:** `climber_theorems_proof.md` line 227:
  > *"Subdivided $K_{1,3}$ at $x_0 = 0$: Verified to drop by $2$ ($\Phi - 2 = 13 < 14$), confirming why Theorem 7 strictly requires every pinned vertex $u \in S$ to have a direct leaf neighbor (not merely degree $\ge 3$)."*
- **Counterproof (4 lines, mechanically verified in `audit_climber_deep.py`):**
  Let $T = \text{subdiv}(K_{1,3})$ with center $0$ and three $P_2$-tails $0-u_i-w_i$ ($i=1,2,3$): $|V|=7,|E|=6,\nu=3,\Phi(T)=15$. On $F := f_{T^+}|_{x_0=0}$:
  1. `PIN_1(x_{u_3} = 0)` (`+1`) yields $F_1 = (e_{0,u_3}\lor e_{u_3,w_3})(x_{w_3}\lor e_{u_3,w_3})\land f_{P_5^+}(x_0\leftarrow e_{0,u_3})$.
  2. Apply `SPLIT_2(x_{w_3})` to $F_1$:
     - At $x_{w_3}=0$: `PIN_1(e_{u_3,w_3}=1)` (`+1`) leaves $f_{P_5^+}(x_0\leftarrow e_{0,u_3})\cong f_{P_5^+}$ ($B=\Phi(P_5)=10$ by Theorem 2), giving $\ge 11$.
     - At $x_{w_3}=1$: `PIN_1(e_{u_3,w_3}=1)` (`+1`, essential at $e_{0,u_3}=0$ and all $P_5$-vars $=1$) ALSO leaves $f_{P_5^+}$, giving $\ge 11$.
  3. Hence $B(F) \ge 1 + (11 + 2) = \mathbf{14} = \Phi(T) - 1$ (matching the 14-gate monotone upper bound).
  *(More generally, the same peeling induction proves $B(f_{T^+}|_{x_u=0})=\Phi(T)-1$ for every tree $T$ and every single vertex $u$ with $d_T(u)\ge 2$, even without a leaf neighbor!)*
- **Impact:** Does not invalidate Theorem 7; only refutes the remark in Section 8 line 227.
- **Required Fix (`@ladder-climber`):** Delete/correct line 227 in `climber_theorems_proof.md`.

---

## 3. Exhaustive C++ False-Positive Hunter Results (`fp_hunter.cpp`)

To empirically stress-test every rule and intermediate structural deduction against exact minimum `FC` circuits (2-input De Morgan gates with free negations), we built [fp_hunter.cpp](../verifiers/audit/fp_hunter.cpp) (`g++ -O3 -march=native -std=c++20 -fopenmp`, 32 cores). For every enumerated minimum circuit of size $K = B(f)$ (testing at `need = K + 1`, with **0 unknown-B restriction lookups**), it verified:
1. None of `FIRST_GATE` modes `km = 1..14` (including Rules A, B, C) kills any actual first-gate quad;
2. Lemma P3 & Lemma P4 never trigger on any $\text{fo}_C \ge 2$ first-gate input;
3. Intermediate structural conclusions of Rule A Steps 1–4, Rule B Steps 1–3, and `DAG_DESCENT_FG` Steps 1–3 hold in every minimum circuit meeting their premises;
4. Neither `FIRST_GATE` (`km=1..14`) nor `DAG_DESCENT_FG` ever certifies `need = B(f) + 1`;
5. Non-vacuity: true-positive firing counts at `need = B(f)` are non-zero for Rules A, B, C, `FIRST_GATE`, and `DAG_DESCENT_FG`;
6. Universal Disjoint-`ESS` and Disjoint-`NON_RO` hold on every disjoint conjunction factorization.

| Run Configuration | Exact Functions Covered | Circuits Enumerated (Leaves) | Per-Quad `km=1..14` Checks | Lemma P4 Hits | Structural Premise Hits (A/B/DAG) | Disjoint `ESS`/`NON_RO` Hits | True Positives at `need = B` (A / B / C / DAG) | **Violations** |
|---|---:|---:|---:|---:|---:|---:|---|---:|
| **$n=4, K\le 8$, ALL functions** (incl. non-monotone) | 28,666 / 32,768 | 18,939,553,692 | 3,587,472 | 374,784 | 0 / 384 / 0 | — | 17,092 / 11,328 / 0 / 1,351 | **0** |
| **$n=5, K\le 8$, Monotone** | 7,086 / 7,581 | 256,797,617,340 | 544,100 | 63,720 | 0 / 720 / 60 | 2,120 / 350 | 6,554 / 5,210 / 450 / 552 | **0** |
| **$n=6, K\le 7$, Monotone** | 146,626 | 39,088,304,370 | 4,609,950 | 706,320 | 1,440 / 50,400 / 4,680 | 53,614 / 18,460 | 144,274 / 142,770 / 31,770 / 8,447 | **0** |
| **Total** | **182,378** | **314,825,475,402** | **8,741,522** | **1,144,824** | **1,440 / 51,504 / 4,740** | **55,734 / 18,810** | — | **0** |

Full verbatim logs are archived in [fp_hunter_summary.log](../verifiers/audit/fp_hunter_summary.log).
