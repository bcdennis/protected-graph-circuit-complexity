#!/usr/bin/env bash
set -euo pipefail
SCRATCH="$(cd "$(dirname "$0")" && pwd)"

echo "=== [1/5] Exact Universal Fanout-1 Cascade Threshold Theorem (all r >= 1) ==="
python3 "$SCRATCH/verify_dag_cascade_all_r.py"

echo ""
echo "=== [2/5] Universal Attachment Zoo (U2, U2b, U2c, U5, U6) & Bridge-C4 Omega(|V|) Circuits ==="
python3 "$SCRATCH/verify_universal_zoo_r3.py"

echo ""
echo "=== [3/5] Exact Cycles C_n, Protected Stars K_{1,m}, Topological Parity Twist (Y_k vs M_k), & Adversarial E=2 Boundary ==="
python3 "$SCRATCH/verify_cycles_stars_prism.py"

echo ""
echo "=== [4/5] Hostile 100,000-Circuit E=2 Formula-Collapse Audit ==="
python3 "$SCRATCH/falsify_e2_collapse.py"

echo ""
echo "=== [5/5] Zero-Dependency v3 JSONL Proof Certificates (12 Round-3 Certificates) ==="
python3 "$SCRATCH/verify_cert_v3.py" \
  "$SCRATCH/certs_r3/diamond_fc_7.jsonl" \
  "$SCRATCH/certs_r3/k4_fc_9.jsonl" \
  "$SCRATCH/certs_r3/h2_c4star_13.jsonl" \
  "$SCRATCH/certs_r3/h3_c4star_20.jsonl" \
  "$SCRATCH/certs_r3/prism_y3_2p01_25.jsonl" \
  "$SCRATCH/certs_r3/mobius_m3_opp_25.jsonl" \
  "$SCRATCH/certs_r3/mobius_m3_same_26.jsonl" \
  "$SCRATCH/certs_r3/fork2_f3_22.jsonl" \
  "$SCRATCH/certs_r3/d_same_f3_22.jsonl" \
  "$SCRATCH/certs_r3/fork3_f3_25.jsonl" \
  "$SCRATCH/certs_r3/t3_f3_25.jsonl" \
  "$SCRATCH/certs_r3/fork2_f4_29.jsonl"

echo ""
echo "ALL ROUND-3 STANDALONE PYTHON VERIFIERS PASSED WITH EXIT CODE 0!"
