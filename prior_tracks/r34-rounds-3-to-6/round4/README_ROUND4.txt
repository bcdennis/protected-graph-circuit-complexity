R34 Round 4 — Formal Verification Kernel, 2r Semantic Cascade, Complete Protected Trees,
Bare Spider 2/3 Separation, Exact B_mon(F3_bare)=10, and Certified F_6=37 Ladder Chain

Quick Verification (Python 3 stdlib only, ~15s):
  bash verify_round4_all.sh

Full Verification including optional C++20 32-core ExactMonV3 re-run (~30s total):
  g++ -O3 -fopenmp -std=c++20 exact_mon_v3_audit.cpp -o exact_mon_v3_audit
  bash verify_round4_all.sh

Contents:
  - verify_round4_all.sh        : Master verification script (set -euo pipefail)
  - verify_round4_kernel.py     : LCF-style sealed formal proof kernel + infinite theorem checks
  - falsify_2r_snf.py           : 130,000+ random & adversarial FC circuit falsification harness
  - verify_cert_v4.py           : Zero-dependency v4 JSONL proof certificate verifier
  - verify_universal_u.py       : Symbolic Universal Rung-Extension (+7 rung) verifier
  - universal_theorem_u.jsonl   : 10-node symbolic certificate for Universal Theorem 1 (+7 rung)
  - certs_r4/*.jsonl            : 24 standalone v4 JSONL certificates (DQ_opp(4)=28 => F_6=37,
                                  14 protected family benchmarks, and atomic r=3,4 star-tail proofs)
  - emit_round4_certs.cpp       : Untrusted C++20 emitter for certs_r4/*.jsonl
  - exact_mon_v3_audit.cpp      : 32-core exact monotone synthesizer (100/100 calibration + F3_bare=10)
  - diag_fg_barriers.cpp        : First-gate orbit diagnostic for COVER(Q_3), F3_bare, Wheel W_4
  - round4_verify.log           : Verbatim verification log (exit code 0)
