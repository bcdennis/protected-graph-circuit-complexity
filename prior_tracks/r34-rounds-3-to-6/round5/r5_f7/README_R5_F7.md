# Round-5 Finite Ladder Climber: Results & Exact F_8 Barrier

## Tier A (audited by @auditor, board #11)
All pure-v4 certificates (no new rules), each passes `verify_cert_v4.py` with exit code 0:

| Cert | Decls | FG cases | SHA-256 (prefix) |
|---|---:|---:|---|
| `certs/dq_opp_4_fc_28.jsonl` | 420 | 3,172 | `a78f781b` |
| `certs/f6_fc_37.jsonl` | 486 | 3,172 | `7ad54d47` |
| `certs/ddq_same_5_fc_34.jsonl` | 2,921 | 20,016 | `655332cd` |
| `certs/dq_same_5_fc_35.jsonl` | 2,922 | 20,016 | `6d1be41e` |
| `certs/q6_fc_39.jsonl` | 2,930 | 20,016 | `a0cfe1ce` |
| `certs/p6_fc_40.jsonl` | 2,962 | 20,016 | `66aa858b` |
| `certs/f7_fc_44.jsonl` | 3,004 | 20,016 | `ecaa5c02` |

Regenerate: `g++ -O3 -fopenmp -std=c++20 climb_ladder_r5.cpp -o climb && ./climb 5 <out_dir>/` (~50 s, 12 threads).

The emitter (`climb_ladder_r5.cpp`) produces only atomic v4 nodes. Shortcuts that make it fast:
- **Atomic Universal Theorem U (8 v4 nodes):** `PIN_1(b=0)` replaces `REDUCE_BND_DUP`, so no external bit is needed on the rung corners. When `T00 >= tgt-6` holds but no pendant witness is found, there is an unconditional +6 via two `PIN_1`s on `Pt`.
- **Direct H_m(G) (+3m+1):** neither `x_{v1}` nor `x_{v2}` is needed. For example, `DDQ_same(k)|_{r0=0} = H_1(DQ_opp(k-1))`.
- **Search speedups:** exact-isomorphism ProofStore lookups, and a sound Edmonds-blossom `UB_match` pruner. The pruner only skips targets above a valid upper bound and never emits anything.
- **Parallelism:** a 12-thread parallel FIRST_GATE. 1-var cofactors are grouped into isomorphism orbits first; for `DDQ_same(5)`, 50 cofactors collapse to 28. Unresolved cofactors are deepened recursively, only on demand.

## Not proved: `DDQ_opp(6) >= 41` (would give `DQ_opp(6)=42 => Q_7=46, P_7=47, F_8=51`)

Best run: depth-4 demand-driven deepening, about 400 s. It closed **1,732 / 1,740** top-level FG cases.

All 8 open cases have the same form, `(x=14|15 =1, y)` with `dx=2, dy=1`:
- The controlling cofactor `f|x=1` has `UB_match = 34`, so `CTRL_X` is impossible.
- `CTRL_Y` needs `f|y=b >= 39`, and the best proved is 37.
- `NCTRL_X` needs **`f|x14=0 >= 39`**. That 29-var cofactor has `UB_match = 39`, so the bound is tight, and the best proved is 37.

Inside `f|x14=0` at target 39, everything closes except one case, `(25=0, 26=1)`. That case needs sub-cofactor `f|x14=0,x26=0 >= 37`, which is also tight against its `UB_match = 37`. That 28-var sub-cofactor in turn stalls on 6–8 FG cases in which one side's controlling cofactor is upper-bounded below what CTRL/NCTRL/SPLIT_POL/SAME_POL_5 require. All PAIR_XY 2-var restrictions have negative slack (`UB_match < need`), so no v4 FG kind can close them at any search depth.

**Conclusion:** the remaining gap is not a search-budget problem. The FG case-kind vocabulary of v4 has no rule that can certify the tight `UB = LB` sub-cofactors at this rung. Closing `F_8` directly needs one of:
- a new audited FG kind for these cases, for example a three-variable cascade; or
- a different top-level decomposition.

Note that @inf-ladder's audited Tier-B U_2 infinite-ladder theorem (board #20/#22) already implies `F_8 = 51` symbolically. The obstruction above concerns only a standalone *concrete* v4 certificate.
