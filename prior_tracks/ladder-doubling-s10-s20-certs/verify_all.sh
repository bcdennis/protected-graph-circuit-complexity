#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

RELEASE_BASE="https://github.com/bcdennis/ladder-doubling-s10-s20-certs/releases/download/v1.0.0"

if [ "${1:-}" = "--download" ]; then
  mkdir -p certs_mode10_pure certs_mode2
  echo "=== Downloading verified gzipped certificates from Release v1.0.0 ==="
  for k in 10 11 12 13 14 15; do
    f="cert_s${k}_strongds_mode10_pure.txt.gz"
    [ -f "certs_mode10_pure/$f" ] || curl -fL "$RELEASE_BASE/$f" -o "certs_mode10_pure/$f"
  done
  for k in 10 11 12 13 14 15 16 17 18 19 20; do
    f="cert_s${k}_strongds_mode2.txt.gz"
    [ -f "certs_mode2/$f" ] || curl -fL "$RELEASE_BASE/$f" -o "certs_mode2/$f"
  done
fi

if [ ! -d certs_mode10_pure ] || [ ! -d certs_mode2 ]; then
  echo "Certificate directories not found. Run './verify_all.sh --download' or unpack ladder-s10-s20-verified.tar." >&2
  exit 1
fi

echo "=== 0. Checking certificate SHA-256 digests ==="
if [ -f SHA256SUMS.certs.txt ]; then
  (cd certs_mode10_pure && grep 'mode10_pure' ../SHA256SUMS.certs.txt | sha256sum -c -)
  (cd certs_mode2 && grep 'mode2' ../SHA256SUMS.certs.txt | sha256sum -c -)
fi

TMPDIR_WORK="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

echo "=== 1. Compiling independent zero-search C++20 128-bit verifiers ==="
g++ -O3 -std=c++20 verifiers/verify_strong_ds.cpp -o "$TMPDIR_WORK/verify_strong_ds"
g++ -O3 -std=c++20 -fopenmp verifiers/verify_strong_ds_omp.cpp -o "$TMPDIR_WORK/verify_strong_ds_omp"

echo "=== 2. Replaying all 48 exact ROBDD upper witnesses (k=10..21) ==="
python3 verifiers/witness_k.py 10 11 12 13 14 15 16 17 18 19 20 21

echo "=== 3. Replaying Mode 10 (Zero-Lemma-1 Pure-Kupitz StrongDS) S(10)..S(15) ==="
for k in 10 11 12 13 14 15; do
  gzip -dc "certs_mode10_pure/cert_s${k}_strongds_mode10_pure.txt.gz" > "$TMPDIR_WORK/cert_s${k}_m10.txt"
  "$TMPDIR_WORK/verify_strong_ds_omp" "$TMPDIR_WORK/cert_s${k}_m10.txt"
  if [ "$k" -le 14 ]; then
    python3 verifiers/verify_strong_ds.py "$TMPDIR_WORK/cert_s${k}_m10.txt"
  fi
  rm -f "$TMPDIR_WORK/cert_s${k}_m10.txt"
done

echo "=== 4. Replaying Mode 2 (StrongDS + SPLIT_POL) S(10)..S(20) ==="
for k in 10 11 12 13 14 15 16 17 18 19 20; do
  gzip -dc "certs_mode2/cert_s${k}_strongds_mode2.txt.gz" > "$TMPDIR_WORK/cert_s${k}_m2.txt"
  if [ "$k" -le 15 ]; then
    "$TMPDIR_WORK/verify_strong_ds" "$TMPDIR_WORK/cert_s${k}_m2.txt"
  else
    "$TMPDIR_WORK/verify_strong_ds_omp" "$TMPDIR_WORK/cert_s${k}_m2.txt"
  fi
  if [ "$k" -le 12 ]; then
    python3 verifiers/verify_strong_ds.py "$TMPDIR_WORK/cert_s${k}_m2.txt"
  fi
  rm -f "$TMPDIR_WORK/cert_s${k}_m2.txt"
done

echo "=== ALL CERTIFICATES (S(10)..S(20)) AND 48 ROBDD WITNESSES VERIFIED OK ==="
