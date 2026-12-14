# CU5: `COVER(Q_3) = 19` in FC ($U_2$), Structural Compression of LRAT Proofs, & Portable Proof Packaging

---

## 1. Header & Traceability Table

- **Continuation Unit:** `CU5` (`CU5_q3_fc_and_lrat_structure.md`)
- **Theme:** Closing Non-Monotone FC ($U_2$) `COVER(Q_3) = 19` via $U_2$ Polarity Surgery, Compressing Multi-GB LRAT Proofs into Structural Proofs, & Making LRAT Artifacts Effortlessly Portable
- **Target Epistemic Tier Upgrade:**
  - `COVER(Q_3)` in general FC ($U_2$): **Tier D (`18 <= B <= 19`) $\to$ Tier A (`B_FC(COVER(Q_3)) = 19` exact)** via standalone `verify_cert_v6.py` certificate (or honest **Tier A strict FC < MON separation** if an 18-gate FC $U_2$ circuit for `COVER(Q_3)` is found!).
  - Structural compression of `B_FC(F3_bare) = 10` and `B_mon(Book B_3) = 11`: **Tier A (`15.83M` LRAT RUP steps / `9.39 GB`) $\to$ Tier A compact structural gate-elimination certificates (`< 500` JSONL decls / `< 100 KB` + 1–2 page human proof)** without losing LRAT fallback coverage.
  - Portable LRAT packaging: **Excluded 9.39 GB raw scratch directories $\to$ Checksummed 3-tier distribution** (`--skip-lrat` ~2 MB core / `--with-lrat-zst` compressed streaming pure-Python replay / `--regen-lrat --stream-cleanup` `< 600 MB` peak disk).

### Post-Mortem Traceability Matrix

| Post-Mortem Item ID | Parent ID | Exact Round-5 Gap / Action Covered | Role Inside CU5 |
|---|---|---|---|
| `[2.2]` | `2.2` | `COVER(Q_3) = 19` in FC ($U_2$) stayed open at `18 <= B <= 19` because all `66` `(1,1)` root cases dodge monotone absorption via non-monotone `g | ~h_0` | Primary FC ($U_2$) barrier target (Phase 1 & Phase 2) |
| `[4.1-q3fc]` | `4.1` | Cross-pollinating Lemma U1 (Global $U_2$ Output-Mask Surgery) & $U_2$ polarity surgery onto those `66` `(1,1)` cases of `COVER(Q_3)` | Exact $U_2$ elimination mechanism attacking `g | ~h_0` & `24` adjacent pivot cases (Phase 2) |
| `[5.4]` | `5.4` | Finding compact structural gate-elimination proofs for `B_FC(F3_bare) = 10` (`8.96M` RUP steps) and `B_mon(Book B_3) = 11` (`1.92M` RUP steps) to complement multi-GB LRAT sledgehammers | Structural proof extraction & orbit-by-orbit gate elimination (Phase 3) |
| `[3.3]` | `3.3` | Raw LRAT artifacts (`3.39 GB` MON + `6.00 GB` FC = `9.39 GB`) were excluded from the `2.05 MB` tarball, leaving a friction gap between `--skip-lrat` and full `--regen-lrat` | Compressed streaming `.lrat.zst` / `.blrat.zst` + checksummed manifest + 3-tier CLI (Phase 4) |

### Why These Items Form ONE Cohesive Continuation Unit
All four items address **the two halves of non-monotone $U_2$ proof power vs proof conciseness**:
1. **Structural $U_2$ Power (`[2.2]`, `[4.1-q3fc]`, `[5.4]`):** Both the open `COVER(Q_3)` FC `(1,1)` barrier (`66` cases) and the heavy brute-force LRAT proofs of `F3_bare = 10` FC (`15` orbits) and `Book B_3 = 11` MON (`6` orbits) stem from the same gap — our v4/v5 gate-elimination vocabulary lacks a clean **$U_2$ polarity-aware surgery / redundancy rule** that kills non-monotone absorption-dodgers (`g | ~h_0`) and fanout-1 spine bottlenecks structurally. Any structural rule that closes `COVER(Q_3)` in FC directly compresses `F3_bare` FC, and vice versa!
2. **Auditability & Zero-Friction Portability (`[5.4]`, `[3.3]`):** Where LRAT remains indispensable (as a zero-trust Tier-A cross-check or for irreducible small cores), streaming compressed LRAT (`.lrat.zst` / binary varint `.blrat.zst`) + checksummed manifests + streaming `--regen-lrat` eliminates the 9.39 GB distribution bottleneck so every Tier-A result is verifiable on any laptop with minimal disk.

---

## 2. Verified Ground-Truth Baseline

### 2.1 On-Disk Files & Verified SHA-256 Manifest

Every path and 64-hex SHA-256 below was verified directly on disk against the Round-5 workspace:

| Ground-Truth Artifact (Absolute Path) | Verified SHA-256 | Role in CU5 |
|---|---|---|
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/r34_round5_infinite_ladder_summit.md` | `f97b6e5c7f10010908fe569dce4e7f4399982da28f16fd0cfd748a74f59d7513` | Master Round-5 report & manifest |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/r34-round5-infinite-ladder-bundle.tar.gz` | `790c29e5abf492ea7d4a5c78de7a654e52acb60d9c87262db792a179a8a32ee9` | Current `2,051,259`-byte core tarball (excludes `9.39 GB` raw LRATs) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_ledger.md` | `eabd493c99a5bf9d76c2c5d2f1a8856aec5eac053e9acfa2c4c2eeec0d48d227` | Complete audit ledger (incl. `#28` `PAIR_XY` & `base_lb` fixes) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/verify_round5_all.sh` | `a3c6ca5cab5de107007cb46b9b28bdefdb230ba5dd527c905f79b259981f08b1` | Current 7-stage master verifier (`--skip-lrat`, `--with-lrat`, `--regen-lrat`) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/round5_verify_lrat_mon.log` | `879d510960fe34378ac71306f444a582052fce838497195c41d49fd59a6b1ac4` | Archived MON LRAT pass (`38` files, `4,548,159` RUP steps, `3,388,227,252` B) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/round5_verify_lrat_fc.log` | `6aef337b0c1fe4e354eaf911b993ae19891b78bcff6ae4a9bcad26520dc19472` | Archived FC LRAT pass (`33` files, `11,279,325` RUP steps, `5,998,733,960` B) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/README.md` | `aa22ec597c1161a1041a5687f1e27d70214a0e05d68ada5e1d50c4aeb224d65b` | Overview of Round-5 `r5_q3` packages 1–4 |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/MON_OR_UNIT_PIVOT_PROOF.md` | `59819aefaf04f1100db503828a9ff98884850343870a82535b56741e0f368c56` | Exact monotone proof that closed `COVER(Q_3) = 19` (`24` adj + `42` non-adj) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_cert_v5_mon_pivot.py` | `bc1684d091be818fe1d3e376b91be7bfd9a6873a42a78852d153da385b757dd7` | Pure-Python v5 certificate verifier (`v6` FC rule extends this) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/certs_q3_r5/cover_q3_mon_19.jsonl` | `6f16749640d52ccda7a979e180e021c8f7094e725de0288328dcc3459eb4eae8` | Tier-A monotone `COVER(Q_3) = 19` cert (`133` decls, `66` `CTRL_X`, `42` `MON_DICHOT_5`, `24` `MON_OR_UNIT_PIVOT`) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/q3_fc_18.jsonl` | `fc9cbfe88255086e8e383f9c9a379d5c674f9e28c141df2a3505a7a8d3ff43ab` | Current best FC ($U_2$) certificate: $B_{\mathrm{FC}}(\mathrm{COVER}(Q_3)) \ge 18$ |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/emit_q3_18_cert.cpp` | `0c9705ce470c86adfcf2a0f03654da4bc7a21e8d3272385ca81051c99678f616` | Emitter for `q3_fc_18.jsonl` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/diag_fg_barriers.cpp` | `a17536ccfe63881deeb31969cf75228aeca438d63188966a9e041bd8f3ec53db` | Diagnostic printing failing `FIRST_GATE` cases for `Q_3`, `F3_bare`, `K_{3,3}` |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md` | `241a39019603f7b83a01c187ecf6c2e60146270316e106a4afa860378c0bb5c3` | Source of Lemma U1 (Global $U_2$ Output-Mask Surgery) & Lemmas U2–U4 |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_MON_EXACT_PROOF.md` | `4bd5ef46dd5ec6d1ccc0c9f7df782ba486ad2b910883054080fc0d92f28587ad` | MON LRAT proof specification (`Book B_3` Lemma 3 spine `fo(e_0)=1`) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_FC_EXACT_PROOF.md` | `3aceb0eafff4e1c0bc7ebae2f3055645ae67befc66d21ca3b2bffdd236118ff8` | FC ($U_2$) LRAT proof specification (`F3_bare` `41/84` v4 kills + `15` orbits) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_lrat_mon_all.cpp` | `9726510a2c842563b366bfb1f350896f5e1b01a592c37991615eeca686643994` | C++20 MON CDCL+LRAT emitter (`38` proofs) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/emit_lrat_fc.cpp` | `8e2cfe670f7c98e817e17b826a7e4e22fa6a13d33694d195699aa2635a1087df` | C++20 FC ($U_2$) CEGAR+LRAT emitter (`33` proofs) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_lrat_mon_exact.py` | `9cdada80f9a6bfce9e2d4bb18f4da312c072d32fdad4ee4c05035b03ef37b0be` | Pure-Python MON LRAT verifier (`check_base_lb()` + RUP checker) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/verify_lrat_fc_exact.py` | `58bc377415ce38eab9ddce9d9baddf459a5446c7915902f00096db75467098b4` | Pure-Python FC ($U_2$) LRAT verifier (`check_base_lb()` + RUP checker) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/base_lb/f3_bare_fc_9.jsonl` | `f82a4caeab00f34763e7b5b9f50705ffab4c9a723600343ece08f0f64eedf12f` | Pure-v4 base-LB cert: $B_{\mathrm{FC}}(\mathrm{F3\_bare}) \ge 9$ (`2` decls) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/base_lb/k23_bare_fc_8.jsonl` | `249a2d86c3e968ae2ef1f4ff8ffa7fa19ff468f2befbd7e9e8208d8c4cb2208c` | Pure-v4 base-LB cert: $B_{\mathrm{FC}}(K_{2,3}) \ge 8$ (`1` decl) |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_fc_lrat_r5.py` | `4ecc6d0e003724c6647797a709492fbd6ba3a6b6f453908f64b5d0be1d369ea5` | Independent FC LRAT auditor & aggregate bundle SHA-256 script |
| `/home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/audit_lrat_r5.py` | `426aeacaca442a9bd526ce25e38676a37fc1e3fcfda867c50d8666501d287df0` | Independent MON LRAT auditor & planted-SAT calibration script |

### 2.2 Exact Already-Proved State vs Exact Technical Bottlenecks

1. **`COVER(Q_3) = 19` in FC ($U_2$) — Exact Anatomy of the `66` `(1,1)` Cases (`[2.2]`, `[4.1-q3fc]`):**
   - `Q_3` has `8` vertices, `12` edges, $\nu = 4$, $\mathrm{UB}_{\mathrm{match}} = 19$, and $\binom{12}{2} = 66$ edge pairs (`264` signed FC `FIRST_GATE` cases).
   - In monotone mode (`cover_q3_mon_19.jsonl`, root `lb = 19`, `132` MON cases):
     - Cofactor bounds are $B_{\mathrm{mon}}(f|_{x=0}) \ge 16$, $B_{\mathrm{mon}}(f|_{x=1}) \ge 14$, $B_{\mathrm{mon}}(f|_{x=1,y=0}) \ge 13$, $B_{\mathrm{mon}}(f|_{x=0,y=0}) \ge 14$ (for the `42` non-adjacent pairs), and $B_{\mathrm{mon}}(f|_{x=0,y=0,z=1}) \ge 12$ (for the `24` adjacent pairs, giving $f|_{x=0,y=0} \ge 13$).
     - All `66` `(0,0)` cases close via `CTRL_X` (`16 + 3 = 19`); all `42` non-adjacent `(1,1)` cases close via `MON_DICHOT_5` (`min(16+3, 16+3, 14+5, 14+5) = 19`); all `24` adjacent `(1,1)` cases close via `MON_OR_UNIT_PIVOT` (`12 + 7 = 19`, `13 + 6 = 19`).
   - In **free-complement $U_2$ mode**:
     - Once $B_{\mathrm{FC}}(f|_{x=0}) \ge 16$, `CTRL_X` / `CTRL_Y` immediately closes all `66` `(0,0)`, `66` `(0,1)`, and `66` `(1,0)` cases (`198/264` cases!).
     - **Why ALL `66` `(1,1)` cases (`42` non-adjacent + `24` adjacent) fail in FC ($U_2$):**
       Consider bottom gate $g = x \lor y$ (`a = b = 1`) with second gates $h_0 = x \lor W_0$ (controlling at $x=1$) and $h_1 = y \lor W_1$ (controlling at $y=1$). In monotone mode, a gate $w = g \lor h_0 = (x \lor y) \lor (x \lor W_0) = y \lor h_0$ eliminates $g$ by absorption. In FC ($U_2$), the negated gate **$w = g \lor \neg h_0$** dodges direct monotone absorption (`g | ~h_0 != y | ~h_0`) and yields only:
       $$|D(x=0)| = 2,\;\; |D(x=1)| = 4\ (\{g, h_0, w, \mathrm{out}(w)\}),\;\; |D(x=0,y=0)| = 4\ (\{g, h_0, h_1, w\}),\;\; |D(x=1,y=0)| = 5,$$
       which caps every v4 rule (`SAME_POL_5`, `SPLIT_POL`, `PAIR_XY`) at `min(16+2, 14+4, 14+4, 13+5) = 18 < 19`!

2. **Multi-GB LRAT Proofs Needing Structural Compression (`[5.4]`):**
   - `B_FC(F3_bare) = 10`: currently certified by `41/84` sound v4 kills + **`15/15` surviving `Aut(F3_bare)` FC orbits = `8,957,116` RUP steps** (`~4.9 GB` raw `.lrat` inside `lrat_fc_r5/`).
   - `B_mon(Book B_3) = 11`: currently certified via `B_mon(K_{2,3}) = 9 => fo(e_0) = 1` + **`6/6` surviving `Aut(Book B_3)` MON orbits = `1,919,395` RUP steps** (`~1.52 GB` raw `.lrat` inside `lrat_mon_r5/`).
   - Combined with `C_6`, `K_4`, `K_{2,3}`, total raw LRAT footprint on disk is **`9,386,961,212` bytes (`9.39 GB`)** across `71` trimmed `.lrat` files (`38` MON = `3,388,227,252` B; `33` FC + `33` `.vecs` = `5,998,733,960` B), verified in `15,827,484` pure-Python RUP steps.

3. **Empirical Compression Baseline Measured Directly on Disk (`[3.3]`):**
   - Workstation has `/usr/bin/zstd`, `/usr/bin/xz`, `/usr/bin/gzip`, and Python `3.15.3` with both `compression.zstd` (`True`) and `lzma` (`True`) in stdlib!
   - Measured on `r5_audit/lrat_fc_r5/c6_fc_g7_orb0.lrat` (`9,244,309` bytes raw ASCII):
     - `zstd -3`: `2,749,175` B (**`3.36x`** reduction),
     - `gzip -6`: `2,595,976` B (**`3.56x`** reduction),
     - `zstd -19`: `1,992,340` B (**`4.64x`** reduction),
     - `xz -6`: `1,979,968` B (**`4.67x`** reduction).
   - All `33` FC `.vecs` witness files combined are only **~`1.8 KB`** total (`35–79` bytes each) — tiny enough to embed directly in the 2 MB core tarball!

---

## 3. Concrete Architecture & Technical Plan

All new Round-6 working files should live in a dedicated scratch subdirectory (e.g. `r6_q3_fc_lrat/` inside the Round-5 scratch root — never inside the `moustales` repo).

### Phase 1: Exact FC Cofactor Audit & 18-Gate Separation Check on `COVER(Q_3)`
1. **Verify exact FC ($U_2$) cofactor lower bounds of `COVER(Q_3)`:**
   - Check in unmodified `verify_cert_v4.py` / `CertEmitterV5` (with `monotone = false`) whether $B_{\mathrm{FC}}(Q_3|_{e=0}) \ge 16$, $B_{\mathrm{FC}}(Q_3|_{e=1}) \ge 14$, $B_{\mathrm{FC}}(Q_3|_{x=0,y=0}) \ge 14$ (non-adj), and $B_{\mathrm{FC}}(Q_3|_{x=0,y=0,z=1}) \ge 12$ (adj) already hold in FC mode!
   - If $B_{\mathrm{FC}}(Q_3|_{e=0})$ is currently only `15` (not `16`), diagnose the exact failing FC cases of $Q_3|_{e=0}$ at target `16` FIRST (since `198/264` root cases depend on `Q_3|_{e=0} >= 16`).
2. **Dual-Track Anti-Goodhart Search for an 18-Gate FC ($U_2$) Circuit:**
   - Run an aggressive bit-parallel 4-op all-AND SA/tabu search (`>= 10^8` steps across 32 threads, seeded both randomly and from perturbed 19-gate monotone circuits using the `g | ~h_0` gadget!) checking whether $B_{\mathrm{FC}}(\mathrm{COVER}(Q_3)) = 18 < 19 = B_{\mathrm{mon}}(\mathrm{COVER}(Q_3))$!
   - If an 18-gate FC circuit is discovered and passes all `4,096/4,096` truth-table checks, that is a **historic Tier-A strict $U_2 < \mathrm{MON}$ separation on `COVER(Q_3)`**!

### Phase 2: Cross-Pollinating $U_2$ Polarity Surgery & Lemma U1 onto the `66` `(1,1)` Cases (`[4.1-q3fc]`)
Attack the two halves of the `66` `(1,1)` cases on `COVER(Q_3)` in general FC ($U_2$):

1. **Closing the `g | ~h_0` Redundancy Loophole (`U2_OR_DICHOT_5` Candidate for the `42` Non-Adjacent `(1,1)` Cases):**
   - Analyze every non-monotone binary $U_2$ gate $w$ combining $g = x \lor y$ (`a=b=1`) and $h_0 = x \lor W_0$ (with $x=1$ controlling at both $g$ and $h_0$):
     - **Key Algebraic Redundancy Identity:**
       $$g \lor \neg h_0 \;=\; (x \lor y) \lor (\neg x \land \neg W_0) \;\equiv\; (x \lor y) \lor \neg W_0 \;=\; g \lor \neg W_0,$$
       $$\neg g \land h_0 \;=\; (\neg x \land \neg y) \land (x \lor W_0) \;\equiv\; (\neg x \land \neg y) \land W_0 \;=\; \neg g \land W_0.$$
       Therefore, if $\mathrm{fo}(h_0) = 1$ solely into $w$, then **$h_0$ is 100% redundant** (rewiring $h_0 \mapsto W_0$ at $w$ deletes $h_0$ while preserving exact semantics on all $2^n$ inputs, contradicting minimality of $C$!).
     - Conversely, if $\mathrm{fo}(h_0) \ge 2$ (say $h_0$ also feeds $r \neq w$), then under $x = 1$, $g = 1$, $h_0 = 1$, $w = \text{const}$ delete $\{g, h_0, w, r\} \cup \mathrm{out}(w)$, which has size **$\ge 5$** (even if $\mathrm{out}(w) = \{r\}$, both inputs of $r$ become constant so $\mathrm{out}(r) \neq \emptyset$ adds a 5th deleted gate)!
     - For the other two polarities ($g \land \neg h_0$ and $\neg g \lor h_0$), $g = 0$ is ALREADY controlling at $w$, so $(x=0, y=0)$ deletes $\{g, h_0, h_1, w\} \cup \mathrm{out}(w)$ ($\ge 5$ gates)!
   - **Remaining Subtlety to Resolve & Hostile-Falsify:** Check the indirect case where $h_0$ does NOT feed $w$ directly, OR where $w$ is an OR/AND gate fed by $g$ and some gate $u$ downstream of $h_0$, OR where $g \to w$ and $w$ is non-controlling under $(x=0, y=0)$ while $g$ is controlling under $x=1$: systematically enumerate all minimal 4-to-6-gate $U_2$ DAGs around $\{g, h_0, h_1, \mathrm{out}(g)\}$ and verify which exact hypothesis tuple (`x0, y0, x1, y1, x0y0, x1y0, x0y1`) closes ALL non-absorbing $U_2$ topologies!
   - **Lemma U1 (Global Output-Mask Surgery) Lifting:** Whenever a fanout-1 gate $g^*$ combines $x$ with a wire $h$ whose controlling value forces $f \equiv 0$, hoist $h$ to a top-level output AND-chain maximizing $|A_{\mathrm{top}}|$ (generalizing Lemma U1 from `U2_INF_LADDER_PROOF.md` to eliminate residual `(x, W)` configurations on both `Q_3` FC and `Q_3|_{e=0}` FC).
2. **Closing the `24` Adjacent `(1,1)` Cases (`U2_OR_UNIT_PIVOT` Candidate):**
   - Port Steps 1–4 of `MON_OR_UNIT_PIVOT_PROOF.md` to FC ($U_2$):
     - Step 1–2 uses `U2_OR_DICHOT_5` (above) to establish the exact 5-gate cone $S_5 = \{g, h_0, h_1, c_1, q\}$.
     - Step 3 (`(x=0, y=0)` exposing unit clause $\{z\}$) holds in FC ($U_2$) identically (`|D_{C'}(z=1)| <= 1` forces $\mathrm{fo}_{C'}(z) = 1$ with $z=1$ non-controlling, hence $z=0$ controlling at $a_2$!).
     - Step 4 (semantic pinning $Z|_{u=0,v=0} \equiv 0$): **WATCH OUT FOR NON-MONOTONICITY!** In MON, $Z(\alpha) = 0 \implies Z|_{u=0,v=0} \equiv 0$ by monotonicity of $Z$. In FC ($U_2$), internal wire $Z$ is **NOT monotone**, so $Z(\alpha) = 0$ at a single assignment $\alpha$ does NOT automatically imply $Z|_{u=0,v=0} \equiv 0$! Instead, in FC ($U_2$), use **all** prime-implicate flip witnesses for $\{z, u, v\}$ (every assignment $\beta$ with $u = v = 0$ where $f(\beta, z=0) = 0 \neq 1 = f(\beta, z=1)$ forces $Z(\beta) = 0$!) combined with **Lemma U1 output-mask surgery** or **Triple-Kill DAG cycle elimination** (Lemmas U3–U4 from `U2_INF_LADDER_PROOF.md`) on the triple $\{x=0, y=0, z=0\}$ or $\{z=0, u=0, v=0\}$!
   - Every candidate FC rule MUST pass `>= 100,000` random + structured + SA **general FC $U_2$** circuits (0 violations) before entering `verify_cert_v6.py`.

### Phase 3: Structural Gate-Elimination Compression of `F3_bare` FC & `Book B_3` MON (`[5.4]`)
Goal: Replace (or complement) `8,957,116` FC RUP steps (`F3_bare = 10`) and `1,919,395` MON RUP steps (`Book B_3 = 11`) with compact, human-auditable structural proofs (`< 500` JSONL declarations or `< 2`-page theorem):

1. **Inspecting the Exact Residual Orbits:**
   - **`Book B_3` MON (`G = 10`, target `11`, `6` surviving orbits):** All 6 orbits already satisfy `fo(e_0) = 1` into an internal OR gate $g_i = e_0 \lor w_k$ ($k \ge 7$) with $w_k(\alpha_0) = w_k(\alpha_1) = 0$ (`LRAT_MON_EXACT_PROOF.md` Lemma 3).
     - Test whether `MON_OR_UNIT_PIVOT` (v5) + **Spine-Aware `FIRST_GATE` (`fo(e_0) = 1` constraint)** already kills some or all of the 6 orbits `{(1,2,&), (1,2,|), (1,3,&), (1,3,|), (1,4,&), (1,4,|)}`!
     - Specifically: for each of the 3 pairs of edges `(1,2)` (same triangle), `(1,3)` (shared hub `0`), `(1,4)` (disjoint across two triangles), test direct 2-variable/3-variable gate elimination **conditioned on the known global invariant `fo(e_0) = 1`** (since `e_0 = 0` deletes only $g_i$ and leaves a 9-gate circuit for $K_{2,3}$, whereas `e_0 = 1` sets $g_i = 1$ and deletes $g_i$ PLUS $\mathrm{out}(g_i)$ — and $w_k$ becomes DEAD if $\mathrm{fo}(w_k) = 1$!).
     - Even better: check if `B_mon(K_{2,3}) = 9` itself has a compact `< 50`-node v5/v6 certificate (since `K_{2,3}` has two 3-clauses at vertices `0, 1` and three 2-clauses — test `MON_OR_UNIT_PIVOT` + `BASE_E2_COLLAPSE` + 2-clause spine elimination!).
   - **`F3_bare` FC ($U_2$) (`G = 9`, target `10`, `15` surviving orbits):** All 15 orbits already satisfy `fo(e_1) = 1` with controlling value `e_1 = 1` (from `B_FC(C_6) = 8`), and orbit 0 additionally satisfies `fo_{1..8}(e_0) = 1` (`LRAT_FC_EXACT_PROOF.md` Lemma 3).
     - Apply **Phase 2's FC $U_2$ rule (`U2_OR_DICHOT_5`)** + **Lemma U1 Output-Mask Surgery** + **Triple-Kill (`e_1 = 1` + controlling value of gate 0)** across the `15` surviving orbits!
     - Track exact compression ratio: how many of the `15` FC orbits (`F3_bare`) and `6` MON orbits (`Book B_3`) collapse to pure structural v6 certificates, and how many RUP steps remain if any irreducible core orbits survive!

### Phase 4: Zero-Friction Portable LRAT Packaging & 3-Tier Verification (`[3.3]`)
Eliminate the 9.39 GB portability friction for all remaining LRAT proofs (both Round-5's 71 LRATs and any future Round-6 $B_2$/`Book B_3` FC LRATs):

1. **Streaming Compressed LRAT Support in Pure Python 3 Stdlib:**
   - Update `verify_lrat_mon_exact.py` and `verify_lrat_fc_exact.py` to accept transparent compressed inputs:
     - `.lrat.zst` (via Python 3.14+ stdlib `compression.zstd`, with automatic fallback to `zstd -dc` subprocess if running on Python 3.8–3.13),
     - `.lrat.xz` (universal Python 3 stdlib `lzma.open`, zero external binaries, **`4.67x` reduction** measured on disk!),
     - `.lrat.gz` (universal Python 3 stdlib `gzip.open`, **`3.56x` reduction**).
   - **Optional Binary Compact LRAT Format (`.blrat.zst` / `.blrat.xz`):**
     - Standard ASCII LRAT spends ~80% of bytes on decimal digits and spaces for monotonically increasing 7-digit clause IDs.
     - Encode each LRAT step using **delta-encoded signed LEB128 varints** (storing `new_id - prev_id` and `new_id - hint_id` as small positive varints) piped directly into `zstd -19` / `xz -6`.
     - Verify byte-for-byte round-trip equivalence (`decode_blrat(encode_blrat(lrat)) == lrat`) on all 71 LRAT files and measure exact final archive size (target: `< 1.0 GB` total for all 71 proofs, down from `9.39 GB`!).
2. **Checksummed Manifests & 3-Tier Master Verifier (`verify_round6_all.sh` / updated `verify_round5_all.sh`):**
   - **Tier 0 (`--fast` / `--skip-lrat`, `~2 MB` core bundle):** includes all proof docs, Python 3 verifiers, JSONL certificates, `base_lb/*.jsonl`, all 33 FC `.vecs` files (`~1.8 KB` total!), planted SAT calibrations (`100/100`), and `lrat_manifest.sha256` (recording exact per-orbit uncompressed SHA-256, compressed SHA-256, RUP step count, and byte size).
   - **Tier 1 (`--with-lrat-zst <sidecar_dir>`):** verifies SHA-256 of every `.lrat.zst` / `.blrat.xz` file against `lrat_manifest.sha256` and streams directly into pure-Python RUP verification — **zero 9.4 GB extraction on disk**!
   - **Tier 2 (`--regen-lrat --stream-cleanup`):** compiles C++20 emitters, regenerates orbits in batches, verifies each orbit in pure Python 3 + checks its SHA-256 / RUP count, and immediately deletes the raw `.lrat` temp file once verified (keeping peak temp disk `< 600 MB` instead of `9.39 GB`!).

---

## 4. Explicit Falsification Gates, Anti-Goodhart Checks & Stop Conditions

### Mandatory Falsification Gates (Hard Zero-Bypass Policy)
1. **Gate 1 — General FC $U_2$ Hostile Falsifier (`>= 100,000` Circuits, 0 Violations):**
   - **CRITICAL:** Monotone falsification does NOT validate FC ($U_2$) rules! Every candidate FC rule (`U2_OR_DICHOT_5`, `U2_OR_UNIT_PIVOT`, spine-conditioned `F3_bare` FC rules) MUST be tested on **$\ge 100{,}000$ irredundant general free-complement $U_2$ circuits** (all 4-op all-AND / 8-op gate polarities + free output negation, using structured + random + SA hill-climbing attacks specifically probing `g | ~h_0` and non-monotone `Z` wires!).
   - Require **non-vacuous tight hits ($\ge 500$ irredundant syntactic hits, $\ge 50$ boundary hits)** and **EXACTLY `0` violations** before any rule enters `verify_cert_v6.py`.
2. **Gate 2 — Remembering the `#28` Audit Catch (`PAIR_XY` & `G^* < G`):**
   - Any new orbit-elimination rule used to pre-filter `F3_bare` FC or `Book B_3` MON MUST be proved **and** hostile-tested with an explicit S1+S3+S4 counterexample check (never assume `dx + dy + 1` in FC $U_2$!).
   - Any proof using minimum-size assumptions (`S1/S3/S4`, `fo(e) = 1`) MUST verify its base lower bound $B \ge G$ via audited pure-v4/v5 `base_lb/*.jsonl` certificates (closing the $G^* < G$ padding gap).
3. **Gate 3 — Bit-Exact Compressed LRAT Round-Trip & Tamper Tests:**
   - For `.lrat.zst` / `.lrat.xz` / `.blrat.xz` streaming verifiers:
     - Verify identical RUP step counts (`4,548,159` MON + `11,279,325` FC = `15,827,484` RUP steps) against the archived logs `round5_verify_lrat_mon.log` and `round5_verify_lrat_fc.log`.
     - Run at least **5 negative tamper tests** (flip 1 literal in a compressed proof, delete 1 hint, alter 1 `.vecs` entry, corrupt 1 byte of compressed stream, mismatch manifest SHA-256) and assert non-zero exit code on `5/5`.

### Anti-Goodhart Checks
- **Never skip non-monotone `Z` checks when porting `MON_OR_UNIT_PIVOT` to FC ($U_2$):** Explicitly verify that Step 4 never silently uses monotonicity of internal gate $Z$.
- **Never count a structural proof as "compressed" if it secretly relies on unverified C++ search:** Every compressed proof for `F3_bare = 10` or `Book B_3 = 11` must verify in pure Python 3 stdlib in `< 5 seconds` with zero C++ in the TCB.
- **Keep `.vecs` finite-subset soundness airtight:** Never hardcode pre-evaluated truth values in `.vecs` files; the verifier must always re-evaluate $f_G(x)$ from graph $G = (V, E)$ on every $x \in S_{\mathrm{vecs}}$.

### Stop Conditions & Honest Negative-Result Criteria
- **Success Exit A (Full Victory):**
  1. `COVER(Q_3) = 19` closed in FC ($U_2$) via standalone `verify_cert_v6.py` certificate (OR an exact 18-gate FC $U_2$ circuit verified on `4,096/4,096` rows establishing a Tier-A strict $U_2 < \mathrm{MON}$ separation!),
  2. Structural v6 proofs (or hybrid structural + dramatically shrunk `< 500K`-step LRAT) for `Book B_3 = 11` MON and `F3_bare = 10` FC, AND
  3. Streaming compressed LRAT packaging (`--with-lrat-zst` / `--regen-lrat --stream-cleanup`) passing all `15,827,484` RUP steps + `5/5` tamper tests with `< 1.0–2.0 GB` compressed sidecar and `< 600 MB` regen peak disk.
- **Success Exit B (Partial Victory):** Phase 4 portable compressed LRAT packaging (`[3.3]`) + partial structural orbit reduction (`[5.4]`) + exact `42` non-adjacent `(1,1)` FC rule (`U2_OR_DICHOT_5`) passing hostile falsification, while isolating the `24` adjacent FC `(1,1)` cases on `COVER(Q_3)`.
- **Honest Negative Result (Tier B/C):** If hostile FC $U_2$ falsification finds a genuine non-monotone 18-gate-compatible local gadget defeating `U2_OR_UNIT_PIVOT` on the `24` adjacent `(1,1)` cases (where non-monotone $Z(\alpha) = 0$ fails to pin $Z|_{u=0,v=0} \equiv 0$), document that exact counterexample circuit cleanly and switch `COVER(Q_3)` FC to targeted orbit-reduced SAT/LRAT (or report the exact FC barrier honestly).

---

## 5. Self-Contained Copy-Pasteable Continuation Prompt

```text
You are continuing the R34 Boolean Circuit Lower-Bounds project on Continuation Unit CU5:
COVER(Q_3) = 19 in General Free-Complement FC (U_2), Structural Compression of Multi-GB LRAT Proofs
(F3_bare FC = 10, Book B_3 MON = 11), and Zero-Friction Portable Compressed LRAT Packaging.

WORKSPACE RULES:
- Create all new files in a new scratch subdirectory `r6_q3_fc_lrat/` inside:
  /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/
- NEVER touch /home/bcdennis/Projects/moustales.
- Zero C++ in the TCB: every final verifier must be pure Python 3 stdlib.

GROUND-TRUTH BASELINE TO INSPECT FIRST (all verified on disk):
1. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/MON_OR_UNIT_PIVOT_PROOF.md,
   verify_cert_v5_mon_pivot.py, and /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_audit/certs_q3_r5/cover_q3_mon_19.jsonl:
   - In MON, COVER(Q_3) = 19 is proved (133 decls: 66 CTRL_X, 42 non-adj MON_DICHOT_5, 24 adj MON_OR_UNIT_PIVOT).
   - In FC (U_2), q3_fc_18.jsonl proves 18 <= B_FC(COVER(Q_3)) <= 19; all 66 (1,1) cases dodge monotone absorption via g | ~h_0.
2. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_inf/U2_INF_LADDER_PROOF.md:
   - Contains Lemma U1 (Global U_2 Output-Mask Surgery) and Lemmas U2–U4 (Triple-Kill DAG Cycle Elimination).
3. /home/bcdennis/.gemini/antigravity/brain/2cbec655-a7e3-42bb-9ad4-039f6e29b772/scratch/r5_q3/LRAT_MON_EXACT_PROOF.md,
   LRAT_FC_EXACT_PROOF.md, verify_lrat_mon_exact.py, verify_lrat_fc_exact.py, and r5_q3/base_lb/*.jsonl:
   - B_mon(Book B_3) = 11 uses 6 surviving orbits (1,919,395 RUP steps; 3.39 GB total MON LRAT dir).
   - B_FC(F3_bare) = 10 uses 41/84 sound v4 kills + 15 surviving FC orbits (8,957,116 RUP steps; 6.00 GB total FC LRAT dir).
   - Total raw LRAT footprint on disk is 9.39 GB (71 .lrat files + 33 tiny .vecs files).
   - Measured on c6_fc_g7_orb0.lrat (9.24 MB): zstd -19 gives 4.64x, xz -6 gives 4.67x; Python 3.15 has compression.zstd & lzma in stdlib.

EXECUTE IN ORDER:
Phase 1 (COVER(Q_3) FC Cofactor Audit & 18-Gate Separation Check):
- Verify exact FC (U_2) lower bounds on Q_3|_{e=0} (need >= 16), Q_3|_{e=1} (need >= 14),
  Q_3|_{x=0,y=0} (need >= 14 non-adj), and Q_3|_{x=0,y=0,z=1} (need >= 12 adj).
- Run a 32-thread bit-parallel 4-op all-AND FC SA/tabu search (>= 10^8 steps, seeded with g | ~h_0 perturbations
  of the 19-gate MON UB) checking whether an 18-gate FC circuit exists for COVER(Q_3).

Phase 2 (FC U_2 Polarity Surgery & Lemma U1 on the 66 (1,1) Cases):
- Formalize and prove `U2_OR_DICHOT_5` using the exact U_2 redundancy identities
  (g | ~h_0 == g | ~W_0 and ~g & h_0 == ~g & W_0 when fo(h_0) = 1) + full case analysis of indirect consumer DAGs,
  targeting the 42 non-adjacent (1,1) cases of COVER(Q_3).
- Attack the 24 adjacent (1,1) cases via U_2 polarity surgery + Lemma U1 / Triple-Kill (CAREFUL: internal gate Z is
  NOT monotone in FC U_2 — use all prime-implicate flip witnesses or DAG cycle contradictions, never assume Z monotonicity!).
- MANDATORY GATE: Build a hostile general-FC U_2 falsifier testing >= 100,000 irredundant random + structured + SA
  circuits on every new FC rule (verify non-vacuous tight hits and 0 violations) BEFORE adding it to `verify_cert_v6.py`.

Phase 3 (Structural Compression of F3_bare FC = 10 & Book B_3 MON = 11):
- Using the proved spine invariants (Book B_3: fo(e_0) = 1; F3_bare FC: fo(e_1) = 1 and orb-0 fo_{1..8}(e_0) = 1)
  plus v5/v6 rules (`MON_OR_UNIT_PIVOT`, `U2_OR_DICHOT_5`, Lemma U1 / Triple-Kill), test how many of the 6 MON orbits
  of Book B_3 and 15 FC orbits of F3_bare collapse to compact pure-Python structural certificates (< 500 decls).
- Enforce base-LB closure (audited `base_lb/*.jsonl`) on every rule assuming minimum-size circuits.

Phase 4 (Zero-Friction Portable Compressed LRAT Distribution):
- Upgrade `verify_lrat_mon_exact.py` and `verify_lrat_fc_exact.py` to stream `.lrat.zst` / `.lrat.xz` (and optional
  delta-varint binary `.blrat.xz` / `.blrat.zst` with byte-exact round-trip check) without expanding 9.39 GB to disk.
- Generate a checksummed `lrat_manifest.sha256` covering all 71 LRAT proofs + 33 .vecs files, and upgrade the master
  shell verifier to support 3 clean tiers: `--fast` (~2 MB core), `--with-lrat-zst <dir>` (streaming compressed verify),
  and `--regen-lrat --stream-cleanup` (< 600 MB peak temp disk).
- Verify exact RUP step parity (4,548,159 MON + 11,279,325 FC = 15,827,484 steps) and 5/5 negative tamper rejections.
```
