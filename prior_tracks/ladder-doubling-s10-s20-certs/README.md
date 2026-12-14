# Protected Ladder Edge-Cover Exact Circuit Size Certificates: `S(10) = 65` through `S(20) = 135`

**Mandatory Disclosure:** *99% Gemini-Neon-assisted, not yet human-reviewed.*
**License:** MIT (see [`LICENSE`](LICENSE)).
**Attribution:** Extending Colin N. Kupitz's published `S(9) = 58` record ([`ladder-doubling.html`](https://kupitzc.github.io/proofs/ladder-doubling.html)) by **+11 consecutive finite ladder widths** (`S(10) = 65` through `S(20) = 135`, up to `n = 98` wires / $2^{98}$ truth-table assignments), plus exact ROBDD monotone upper-bound witnesses through `S(21) <= 142` (`n = 103` wires).

## Headline Results (Independently Verified, Zero-Search Replay)

For every width $k \in \{10, 11, \dots, 20\}$:
- **Exact three-basis equality (free-complement = counted-NOT = monotone):**
  $$B(F_k) = C(F_k) = B_{\mathrm{mon}}(F_k) = S(k) = 7k - 5.$$
  Neither counted unary NOT gates nor free input wire inversions save even a single binary gate on $F_k$.
- **Zero-Lemma-1 Pure-Kupitz track (`mode = 10`, `SPLIT_POL used: 0`):**
  Proves `S(10) = 65` through `S(15) = 100` using **only** Kupitz's 3 elementary rules (`PIN_1`, `SPLIT_2`, `FIRST_GATE`) upgraded by our single **Compositional Direct-Sum Potential Theorem `P(A)`** (zero Split-Polarity Lemma 1, zero cograph/`P_4` base axiom). **All 6 widths (`S(10)`–`S(15)`) are dual-verified in BOTH C++20 and standalone zero-dependency Python (`verifiers/verify_strong_ds.py`).**
- **Extended track (`mode = 2`, `StrongDS + SPLIT_POL`):**
  Proves `S(10) = 65` through `S(20) = 135` (`16,307,421` declarations, `765,277,428` internal first-gate cases, `12,279,678` cross-component immunity checks at `k = 20`), with `S(10)`–`S(14)` dual-verified in C++20 & Python, `S(15)`–`S(16)` in sequential C++20, and `S(17)`–`S(20)` in our two-pass causal-order C++20 OpenMP verifier (`verify_strong_ds_omp.cpp`, verified bit-for-bit identical to sequential replay and rejecting 6/6 corrupted/out-of-order test cases).
- **Exact ROBDD Upper-Bound Witnesses (`witnesses_robdd/`):**
  All 48 matching-based monotone circuits (`F_k`, `P(k-1)`, `D_unbal(k-2)`, `D_bal(k-2)` for `k = 10..21`) are independently verified against the raw vertex-coverage CNF via exact column-ordered ROBDDs (`verifiers/witness_k.py`) with 100% exhaustive single-gate mutation (`AND <-> OR`) irredundancy and exact parity-flip count $\mathrm{pos}(D_{\mathrm{bal}}(k-2)) - \mathrm{pos}(D_{\mathrm{unbal}}(k-2)) = 2^k$.

## Summary Table

| Width `k` | Wires `n` | Exact `S(k)` | `D_unbal(k-2)` | `mode = 2` Decls (`.txt.gz`) | `mode = 10` Zero-Lemma-1 Decls (`.txt.gz`) | Independent Replay (`exit 0`) |
|---:|---:|---:|---|---:|---:|---|
| 9 *(Kupitz)* | 43 | **58** | `D_same(7)=50` | — | — | Published baseline |
| **10** | 48 | **65** | `D_opp(8)=57` | `5,110` (0.02 MiB) | `5,170` (0.02 MiB, `SPLIT_POL=0`) | C++20 + **Python** (`m2` & `m10`) + ROBDD |
| **11** | 53 | **72** | `D_same(9)=64` | `13,119` (0.06 MiB) | `13,694` (0.06 MiB, `SPLIT_POL=0`) | C++20 + **Python** (`m2` & `m10`) + ROBDD |
| **12** | 58 | **79** | `D_opp(10)=71` | `26,354` (0.12 MiB) | `27,588` (0.13 MiB, `SPLIT_POL=0`) | C++20 + **Python** (`m2` & `m10`) + ROBDD |
| **13** | 63 | **86** | `D_same(11)=78` | `62,045` (0.29 MiB) | `78,185` (0.36 MiB, `SPLIT_POL=0`) | C++20 + **Python** (`m2` & `m10`) + ROBDD |
| **14** | 68 | **93** | `D_opp(12)=85` | `126,399` (0.58 MiB) | `139,526` (0.65 MiB, `SPLIT_POL=0`) | C++20 + **Python** (`m2` & `m10`) + ROBDD |
| **15** | 73 | **100** | `D_same(13)=92` | `307,893` (1.43 MiB) | `298,957` (1.41 MiB, `SPLIT_POL=0`) | C++20 (`m2` & `m10`) + **Python (`m10`)** + ROBDD |
| **16** | 78 | **107** | `D_opp(14)=99` | `637,660` (3.00 MiB) | — | C++20 seq + ROBDD |
| **17** | 83 | **114** | `D_same(15)=106` | `1,568,555` (7.43 MiB) | — | C++20 OMP causal + ROBDD |
| **18** | 88 | **121** | `D_opp(16)=113` | `2,956,243` (13.96 MiB) | — | C++20 OMP causal + ROBDD |
| **19** | 93 | **128** | `D_same(17)=120` | `7,580,536` (36.11 MiB) | — | C++20 OMP causal + ROBDD |
| **20** | 98 | **135** | `D_opp(18)=127` | `16,307,421` (78.86 MiB) | — | C++20 OMP causal + ROBDD |

## Honest Open-Problem Boundaries & Skipped Checks
- **Not yet human-reviewed:** All proof rules (`P(A)` Compositional Direct-Sum Potential Theorem, Split-Polarity Lemma 1) and verifier implementations are 99% Gemini-Neon-assisted and await independent human mathematical audit.
- **Python replay scope:** `S(15)`–`S(20)` (`mode = 2`) were verified in C++20 (`verify_strong_ds` / `verify_strong_ds_omp`) rather than single-core Python due to runtime; `S(10)`–`S(15)` (`mode = 10`, Zero-Lemma-1) and `S(10)`–`S(14)` (`mode = 2`) were all replayed in standalone Python (`verify_strong_ds.py`).
- **Open conjecture:** The infinite ladder pendant conjecture `P(k) = S(k) + 3` for **all** `k` remains **OPEN**. Certificates still grow `~2.1x–2.3x` per width, and these finite circuit bounds do **not** bridge the asymptotic barrier to `P != NP`.
- **Upper witnesses beyond `k = 20`:** Exact ROBDD upper witness `S(21) <= 142` is included, but the lower bound for `S(21)` is not proved.

## Repository & Release Layout
- **In this Git repository (lightweight, `< 500 KB`):**
  - `verifiers/verify_strong_ds.py`: Standalone zero-dependency arbitrary-width Python verifier (`mode = 10` and `mode = 2`, zero search, zero UB heuristics).
  - `verifiers/verify_strong_ds.cpp`: Standalone sequential zero-search C++20 128-bit verifier mirroring `verify_strong_ds.py`.
  - `verifiers/verify_strong_ds_omp.cpp`: Two-pass OpenMP parallel verifier enforcing strict causal order (`dep_idx < m`), verified bit-for-bit identical to `verify_strong_ds.cpp` and rejecting 6/6 corruption/causal-violation tests.
  - `verifiers/witness_k.py`: Standalone zero-dependency Python exact ROBDD circuit generator & exhaustive single-gate mutation checker.
  - `provers/`: 32-core C++20 128-bit provers (`prove_ladder_128_v3.cpp`, `prove_ladder_128_v4.cpp`) and exhaustive small-circuit checker (`test_strong_ds_exhaustive.cpp`).
  - `witnesses_robdd/`: All 48 ROBDD-verified monotone upper-bound witness JSONs (`k = 10..21`).
  - `REPORT.md`: Complete technical report with self-contained mathematical proof of `P(A)` and Janus 3.3 Pro audit trail.
  - `VERIFICATION_SUMMARY.log`: Complete verbatim replay logs for all verified certificates.
  - `SHA256SUMS.txt` & `SHA256SUMS.certs.txt`: Cryptographic digests for all repository files and release certificates.
  - `verify_all.sh`: One-command independent replay script (supports `--download` to fetch certificates from Release `v1.0.0`).
- **On [GitHub Release `v1.0.0`](https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/tag/v1.0.0):**
  - Individual gzipped certificates: `cert_s10_strongds_mode10_pure.txt.gz` .. `cert_s15_strongds_mode10_pure.txt.gz` and `cert_s10_strongds_mode2.txt.gz` .. `cert_s20_strongds_mode2.txt.gz`.
  - Complete offline MIT bundle archive: `ladder-s10-s20-verified.tar`.

## Quick Independent Replay

### Option 1: Replay any single certificate directly in zero-dependency Python
```bash
curl -fLO https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/download/v1.0.0/cert_s15_strongds_mode10_pure.txt.gz
gzip -dc cert_s15_strongds_mode10_pure.txt.gz > cert_s15_m10.txt
python3 verifiers/verify_strong_ds.py cert_s15_m10.txt
```

### Option 2: Download all certificates from Release `v1.0.0` and replay everything (`S(10)`–`S(20)` + 48 ROBDD witnesses)
```bash
git clone https://github.com/bcdennis/ladder-doubling-s10-s20-certs.git
cd ladder-doubling-s10-s20-certs
chmod +x verify_all.sh
./verify_all.sh --download
```

### Option 3: Replay `S(20) = 135` (`16.31M` declarations) directly in C++20 OpenMP (~2.5 min on 24 threads)
```bash
g++ -O3 -std=c++20 -fopenmp verifiers/verify_strong_ds_omp.cpp -o verify_strong_ds_omp
curl -fLO https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/download/v1.0.0/cert_s20_strongds_mode2.txt.gz
gzip -dc cert_s20_strongds_mode2.txt.gz > cert_s20_m2.txt
./verify_strong_ds_omp cert_s20_m2.txt
```
