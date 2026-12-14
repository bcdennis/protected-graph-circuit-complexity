# Round-5 Hard-Barrier, Exact-Synthesis & Separation Deliverables (`r5_q3`)

All standalone proofs, deterministic emitters, hostile falsifiers, and zero-dependency pure-Python 3 verifiers produced by `@q3-sat-killer`.

## Package 1 — `MON_OR_UNIT_PIVOT`, `B_mon(COVER(Q_3)) = 19`, All Cubic $n \le 8$, & `Two_C4_bridge = 11` (**Tier A, Audited `#13`**)
- `MON_OR_UNIT_PIVOT_PROOF.md`: Complete proof of the new atomic monotone `FIRST_GATE` rule `MON_OR_UNIT_PIVOT`.
- `falsify_mon_or_pivot.cpp`: Hostile falsifier (322,000+ structured/random/SA adversarial evaluations, 0 violations).
- `emit_q3_cubic_certs.cpp`: Emits all 8 v5 JSONL certificates (`COVER(Q_3)=19`, `Wagner M_8=19`, `Cubic8 two_diam/t2/t1=19`, `K_{3,3}=14`, `Prism_3=14`, `Two_C4_bridge FC=11 < UB_match=13`).
- `verify_cert_v5_mon_pivot.py`: Standalone pure-Python 3 v5 certificate verifier.
- `verify_ubs_r5.py`: Standalone pure-Python 3 truth-table verifier for all matching monotone UBs (`4096/4096` for $Q_3, M_8$; `512/512` for $K_{3,3}, \text{Prism}_3, \text{Two\_C4\_bridge}$).

## Package 2 — Exact Monotone Trimmed-LRAT Proofs: `F3_bare = 10` & `Book B_3 = 11` (**Tier A, Audited `#19`**)
- `LRAT_MON_EXACT_PROOF.md`: Lemmas 1–3 (Extremal-Input Sufficiency, S1–S4 + exact Sinz-AMO linear S2 + `Aut(G)` gate-0 orbits, `Book B_3` spine `fo(e_0)=1` reduction from `K_{2,3}=9`).
- `emit_lrat_mon_all.cpp`: Self-contained C++20 CDCL+LRAT emitter for `c6_g7` (`B_mon=8`), `k4_g8` (`B_mon=9`, completing 8/8 cubic $n \le 8$), `k23_g8` (`B_mon=9`), `f3_bare_g9` (**`B_mon(F3_bare)=10` upgraded Tier C -> Tier A**), and `book_b3_g10_fast` (**`B_mon(Book B_3)=11` settling open 10 vs 11**).
- `verify_lrat_mon_exact.py`: Pure-Python 3 stdlib verifier checking all $2^{|E|}$ UB truth tables + independently rebuilding CNFs from graph $G$ and checking every trimmed LRAT RUP step to `[]`.

## Package 3 — Exact Non-Monotone FC ($U_2$) Factored LRAT Proofs: `K_{2,3} = 9`, `Book B_3 >= 10`, & `F3_bare = 10` (**Tier A**)
- `LRAT_FC_EXACT_PROOF.md`: Complete proof of 4-op all-AND $U_2$ normal form, Factored S1–S4 + Kahn `(right, left, pa, pb)` order, Finite-Subset CEGAR-LRAT soundness, audited `base_lb/` $B_{\mathrm{FC}} \ge G$ checks, `K_{2,3}=9 => B_FC(Book B_3)>=10`, and `F3_bare=10` (41/84 sound-v4 gate-elimination kills + 15/15 surviving FC orbits via `B_FC(C_6)=8 => fo(e_1)=1` and `B_FC(F3|_{e_0=1})=7 => fo_{1..8}(e_0)=1`).
- `emit_lrat_fc.cpp`: Factored incremental-CEGAR + trimmed-LRAT emitter for `c6_fc_g7` (`B_FC=8`, 9/9 orbits, ~2.4s), `k23_fc_g8` (`B_FC=9`, 9/9 orbits, ~64s), and `f3_fc_g9` (`B_FC=10`, 15/15 surviving orbits).
- `verify_lrat_fc_exact.py`: Standalone pure-Python 3 stdlib verifier (checks `base_lb/*.jsonl` via `verify_cert_v5_mon_pivot.py` + graph-CNF iso, rebuilds factored CNFs from graph $G$, verifies every LRAT RUP step; zero C++ in TCB).
- `base_lb/`: Audited pure-v4 FC base-LB certificates (`c6_bare_fc_7.jsonl`, `k4_bare_fc_8.jsonl`, `k23_bare_fc_8.jsonl`, `f3_bare_fc_9.jsonl`) closing the S1/S3/S4 minimum-size gap for both `verify_lrat_mon_exact.py` and `verify_lrat_fc_exact.py`.

## Package 4 — Sharp Bare-vs-`UB_match` Ratios for $\delta(G) \ge 2$ & 2-Connected Bare Graphs (**Tier A**)
- `BARE_DELTA2_RATIO_THEOREMS.md`: Theorems 1–4 (`K_n o K_1` $\delta=1$ collapse to $0$; universal $\delta \ge 2$ strict $>1/2$ barrier & Fanout-1 bound $B_{B_2} \ge 2|E|-1-|F_1|$; uniqueness of $C_4$ as connected $\delta \ge 2$ read-once graph [$3/5 = 0.600$]; sharp landscape `k*C_4 -> 2/3` [disconn.], `Two_C4_bridge = 11/13` [conn.], `C4_bridge_crown/star -> 7/8` [conn.], plus correction that connected $C_4$-windmills $D_4^{(m)}$ do NOT hit $2/3$).
- `verify_bare_delta2_theorems.py`: Standalone pure-Python 3 verifier (exhaustive check of all 76 connected $\delta \ge 2$ graphs on $|V| \le 6$ + $2^{|E|}$ truth-table verification of all constructions).
