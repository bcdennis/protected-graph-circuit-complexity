#!/usr/bin/env python3
"""
Generate and benchmark the 2,048-entry EA(4) witness table for all 65,536
4-variable Boolean functions, compatible with the kernel-proved Lean 4 checker
`Ea4Table.checkEa4Table` / `check_ea4_table`.

Each of the 2,048 canonical nonlinear 4-variable Boolean functions (11 ANF
monomials of degree >= 2) is linked to one of the 8 canonical EA(4) class
representatives via an explicit invertible affine witness:
    (classId, matA, matAinv, biasB, linC, constD)
satisfying A * Ainv = I, Ainv * A = I, and
    canonRep(classId)(A x ^ b) ^ (c . x) ^ d == canonNonlin(idx)(x)
for all x in F_2^4.
"""

from __future__ import annotations

import argparse
from collections import deque
import json
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Dict, List, Tuple


NONLIN_MASKS: List[int] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
CANON_MC: List[int] = [0, 1, 2, 2, 2, 3, 3, 3]
CANON_ANF_NAMES: List[str] = [
    "0",
    "x0*x1",
    "x0*x1 ^ x2*x3",
    "x0*x1*x2",
    "x0*x1*x2 ^ x0*x3",
    "x0*x1*x2*x3",
    "x0*x1*x2*x3 ^ x0*x1",
    "x0*x1*x2*x3 ^ x0*x1 ^ x2*x3",
]


def eval_monom_tt(mask: int) -> int:
    tt = 0
    for x in range(16):
        if (x & mask) == mask:
            tt |= 1 << x
    return tt


CANON_REP_TT: List[int] = [
    0,
    eval_monom_tt(0b0011),
    eval_monom_tt(0b0011) ^ eval_monom_tt(0b1100),
    eval_monom_tt(0b0111),
    eval_monom_tt(0b0111) ^ eval_monom_tt(0b1001),
    eval_monom_tt(0b1111),
    eval_monom_tt(0b1111) ^ eval_monom_tt(0b0011),
    eval_monom_tt(0b1111) ^ eval_monom_tt(0b0011) ^ eval_monom_tt(0b1100),
]


def tt_to_anf(tt: int) -> int:
    a = [(tt >> x) & 1 for x in range(16)]
    for i in range(4):
        step = 1 << i
        for m in range(16):
            if m & step:
                a[m] ^= a[m ^ step]
    out = 0
    for m in range(16):
        if a[m]:
            out |= 1 << m
    return out


def anf_to_nonlin_idx_and_affine(anf: int) -> Tuple[int, int, int]:
    idx = 0
    for bit_pos, mask in enumerate(NONLIN_MASKS):
        if (anf >> mask) & 1:
            idx |= 1 << bit_pos
    lin_c = (
        (((anf >> 1) & 1) << 0)
        | (((anf >> 2) & 1) << 1)
        | (((anf >> 4) & 1) << 2)
        | (((anf >> 8) & 1) << 3)
    )
    const_d = anf & 1
    return idx, lin_c, const_d


def canon_nonlin_tt(idx: int) -> int:
    tt = 0
    for bit_pos, mask in enumerate(NONLIN_MASKS):
        if (idx >> bit_pos) & 1:
            tt ^= eval_monom_tt(mask)
    return tt


def mat_from_rows(rows: Tuple[int, int, int, int]) -> int:
    val = 0
    for i, r in enumerate(rows):
        val |= (r & 0xF) << (4 * i)
    return val


def mat_row(m: int, i: int) -> int:
    return (m >> (4 * i)) & 0xF


def parity4(v: int) -> int:
    return (v.bit_count()) & 1


def mat_vec_mul(m: int, x: int) -> int:
    y = 0
    for i in range(4):
        if parity4(mat_row(m, i) & x):
            y |= 1 << i
    return y


def mat_mul(a: int, b: int) -> int:
    out = 0
    for i in range(4):
        ri = mat_row(a, i)
        for j in range(4):
            acc = 0
            for k in range(4):
                if ((ri >> k) & 1) and ((b >> (4 * k + j)) & 1):
                    acc ^= 1
            if acc:
                out |= 1 << (4 * i + j)
    return out


MAT_ID: int = mat_from_rows((1, 2, 4, 8))  # 33825


def apply_ea_tt(rep_tt: int, mat_a: int, bias_b: int, lin_c: int, const_d: int) -> int:
    tt = 0
    for x in range(16):
        ax_b = mat_vec_mul(mat_a, x) ^ bias_b
        val = ((rep_tt >> ax_b) & 1) ^ parity4(lin_c & x) ^ const_d
        if val:
            tt |= 1 << x
    return tt


def build_agl4_generators() -> List[Tuple[int, int, int]]:
    """
    Return generators (G, G_inv, g_bias) of AGL(4, 2) acting on inputs by x -> G x ^ g_bias.
    Composing an existing witness (A, Ainv, b) with x -> G x ^ g gives:
      A' = A * G,  Ainv' = G_inv * Ainv,  b' = A g ^ b.
    """
    # 1. Swap x0 <-> x1 (self-inverse)
    g_swap = mat_from_rows((2, 1, 4, 8))
    # 2. 4-cycle: y0=x3, y1=x0, y2=x1, y3=x2; inverse: y0=x1, y1=x2, y2=x3, y3=x0
    g_cyc = mat_from_rows((8, 1, 2, 4))
    g_cyc_inv = mat_from_rows((2, 4, 8, 1))
    # 3. Transvection: y0 = x0 ^ x1, others unchanged (self-inverse)
    g_trans = mat_from_rows((3, 2, 4, 8))
    # 4. Translation: x -> x ^ e0 (self-inverse)
    gens = [
        (g_swap, g_swap, 0),
        (g_cyc, g_cyc_inv, 0),
        (g_trans, g_trans, 0),
        (MAT_ID, MAT_ID, 1),
    ]
    for g, ginv, _ in gens:
        assert mat_mul(g, ginv) == MAT_ID
        assert mat_mul(ginv, g) == MAT_ID
    return gens


def generate_witness_table() -> Tuple[List[Tuple[int, int, int, int, int, int]], Dict[str, object]]:
    t0 = time.perf_counter()
    gens = build_agl4_generators()

    # Map idx -> (cid, matA, matAinv, biasB, linC, constD)
    table: Dict[int, Tuple[int, int, int, int, int, int]] = {}
    q: deque[Tuple[int, int, int, int]] = deque()

    for cid, rep_tt in enumerate(CANON_REP_TT):
        anf = tt_to_anf(rep_tt)
        idx, lin_c, const_d = anf_to_nonlin_idx_and_affine(anf)
        assert idx not in table, f"canonical reps collided at idx={idx}"
        table[idx] = (cid, MAT_ID, MAT_ID, 0, lin_c, const_d)
        q.append((cid, MAT_ID, MAT_ID, 0))

    while q:
        cid, mat_a, mat_ainv, bias_b = q.popleft()
        rep_tt = CANON_REP_TT[cid]
        for g, ginv, g_bias in gens:
            new_a = mat_mul(mat_a, g)
            new_ainv = mat_mul(ginv, mat_ainv)
            new_b = mat_vec_mul(mat_a, g_bias) ^ bias_b
            raw_tt = apply_ea_tt(rep_tt, new_a, new_b, 0, 0)
            anf = tt_to_anf(raw_tt)
            idx, lin_c, const_d = anf_to_nonlin_idx_and_affine(anf)
            if idx not in table:
                table[idx] = (cid, new_a, new_ainv, new_b, lin_c, const_d)
                q.append((cid, new_a, new_ainv, new_b))

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    assert len(table) == 2048, f"expected 2048 nonlinear functions, got {len(table)}"

    entries: List[Tuple[int, int, int, int, int, int]] = []
    class_nonlin_counts = [0] * 8
    mc_total_counts = [0] * 4

    for idx in range(2048):
        entry = table[idx]
        cid, mat_a, mat_ainv, bias_b, lin_c, const_d = entry
        assert 0 <= cid < 8
        assert mat_mul(mat_a, mat_ainv) == MAT_ID
        assert mat_mul(mat_ainv, mat_a) == MAT_ID
        assert apply_ea_tt(CANON_REP_TT[cid], mat_a, bias_b, lin_c, const_d) == canon_nonlin_tt(idx)
        entries.append(entry)
        class_nonlin_counts[cid] += 1
        mc_total_counts[CANON_MC[cid]] += 32

    meta = {
        "generation_ms": round(elapsed_ms, 3),
        "nonlinear_entries": 2048,
        "affine_shifts_per_entry": 32,
        "total_4var_functions": 65536,
        "max_mc": 3,
        "class_histogram": [
            {
                "class_id": cid,
                "canonical_anf": CANON_ANF_NAMES[cid],
                "exact_mc": CANON_MC[cid],
                "nonlinear_count": class_nonlin_counts[cid],
                "total_functions": class_nonlin_counts[cid] * 32,
            }
            for cid in range(8)
        ],
        "mc_histogram": {str(k): mc_total_counts[k] for k in range(4)},
    }
    assert sum(mc_total_counts) == 65536
    return entries, meta


def write_table(entries: List[Tuple[int, int, int, int, int, int]], out_path: Path) -> None:
    lines = [f"{c} {a} {ai} {b} {lc} {d}\n" for (c, a, ai, b, lc, d) in entries]
    out_path.write_text("".join(lines), encoding="utf-8")


def run_cli_checks(
    checker_cmd: List[str], table_path: Path, entries: List[Tuple[int, int, int, int, int, int]]
) -> Dict[str, object]:
    t0 = time.perf_counter()
    pos = subprocess.run(checker_cmd + [str(table_path)], capture_output=True, text=True, check=False)
    pos_ms = (time.perf_counter() - t0) * 1000.0
    if pos.returncode != 0:
        raise RuntimeError(f"positive CLI check failed (rc={pos.returncode}): {pos.stdout}\n{pos.stderr}")

    neg_tests: Dict[str, Dict[str, object]] = {}
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)

        # Negative test 1: perturbed affine bias b on entry 1
        pert_aff = list(entries)
        c, a, ai, b, lc, d = pert_aff[1]
        pert_aff[1] = (c, a, ai, b ^ 1, lc, d)
        p1 = tmp / "perturbed_affine.txt"
        write_table(pert_aff, p1)
        r1 = subprocess.run(checker_cmd + [str(p1)], capture_output=True, text=True, check=False)
        assert r1.returncode == 1, f"expected exit 1 on perturbed affine table, got {r1.returncode}"
        neg_tests["perturbed_affine_bias"] = {
            "exit_code": r1.returncode,
            "stdout": r1.stdout.strip(),
        }

        # Negative test 2: singular matrix A (bit 0 flipped) on entry 100
        pert_mat = list(entries)
        c, a, ai, b, lc, d = pert_mat[100]
        pert_mat[100] = (c, a ^ 1, ai, b, lc, d)
        p2 = tmp / "perturbed_matrix.txt"
        write_table(pert_mat, p2)
        r2 = subprocess.run(checker_cmd + [str(p2)], capture_output=True, text=True, check=False)
        assert r2.returncode == 1, f"expected exit 1 on perturbed matrix table, got {r2.returncode}"
        neg_tests["perturbed_matrix_inverse"] = {
            "exit_code": r2.returncode,
            "stdout": r2.stdout.strip(),
        }

        # Negative test 3: truncated table (2047 entries)
        p3 = tmp / "truncated.txt"
        write_table(entries[:2047], p3)
        r3 = subprocess.run(checker_cmd + [str(p3)], capture_output=True, text=True, check=False)
        assert r3.returncode == 1, f"expected exit 1 on truncated table, got {r3.returncode}"
        neg_tests["truncated_table"] = {
            "exit_code": r3.returncode,
            "stdout": r3.stdout.strip(),
        }

    return {
        "positive_exit_code": pos.returncode,
        "positive_verify_ms": round(pos_ms, 3),
        "positive_stdout": [line for line in pos.stdout.strip().splitlines() if line],
        "negative_cli_tests": neg_tests,
    }


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description="Generate and verify EA(4) witness table.")
    parser.add_argument("--out", type=Path, default=base_dir / "ea4_witness_table.txt")
    parser.add_argument("--results", type=Path, default=base_dir / "ea4_results.json")
    parser.add_argument(
        "--checker-bin",
        type=Path,
        default=None,
        help="Optional path to compiled check_ea4_table binary to run positive and negative CLI checks.",
    )
    args = parser.parse_args()

    entries, meta = generate_witness_table()
    write_table(entries, args.out)
    meta["witness_table_file"] = args.out.name
    meta["witness_table_bytes"] = args.out.stat().st_size

    if args.checker_bin is not None:
        meta["cli_verification"] = run_cli_checks([str(args.checker_bin)], args.out, entries)

    args.results.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {len(entries)} entries to {args.out.name} ({meta['generation_ms']} ms)")
    for row in meta["class_histogram"]:
        print(
            f"  class {row['class_id']} (MC={row['exact_mc']}): "
            f"nonlin={row['nonlinear_count']:4d}  total={row['total_functions']:5d}  [{row['canonical_anf']}]"
        )
    print("MC histogram:", meta["mc_histogram"])
    if "cli_verification" in meta:
        cv = meta["cli_verification"]
        print(f"CLI verified in {cv['positive_verify_ms']} ms (exit {cv['positive_exit_code']})")
        for name, res in cv["negative_cli_tests"].items():
            print(f"  negative[{name}]: exit={res['exit_code']} -> {res['stdout']}")


if __name__ == "__main__":
    main()
