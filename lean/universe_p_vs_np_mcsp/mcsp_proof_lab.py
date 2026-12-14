#!/usr/bin/env python3
"""
mcsp_proof_lab.py
Offline MCSP(n=4, s) Proof-Complexity Laboratory over the full 2-input Boolean basis B_2.

Encodes exact circuit-existence CNFs MCSP(n=4, s) for a curated suite of 17 strictly
distinct canonical NPN-4 truth tables spanning all nontrivial B_2 complexity tiers
C_{B_2}(f) in {2, 3, 4, 5, 6, 7}, solves every instance with the offline C++20 CDCL+LRAT
solver (`mcsp_cdcl_lrat.cpp`), verifies EVERY SAT circuit witness against all 16 truth-table
rows, formally verifies EVERY UNSAT LRAT proof with the proven-sound pure-Lean 4.36.0
binary (`check_lrat_cert`), runs 3 forged-proof rejection self-tests, computes BSW
width-size scaling metrics, and archives the complete dataset to `mcsp_proof_results.json`.

Usage:
  python3 mcsp_proof_lab.py [--checker PATH] [--solver PATH] [--output PATH] [--timeout-sec T]
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent

# Standard 4-input Boolean truth tables (bit t = (x0, x1, x2, x3) = ((t>>0)&1 .. (t>>3)&1))
X_TT = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]

# Curated suite of 17 strictly distinct canonical NPN-4 classes across C_{B_2}(f) in {2..7}
BENCHMARK_SUITE = [
    ("AND3", 0x8080, "x0 & x1 & x2 (3-input AND)"),
    ("XOR3", 0x9696, "x0 ^ x1 ^ x2 (3-input parity)"),
    ("AND4", 0x8000, "x0 & x1 & x2 & x3 (4-input AND)"),
    ("XOR4", 0x6996, "x0 ^ x1 ^ x2 ^ x3 (4-input parity)"),
    ("Bent4", 0x7888, "(x0 & x1) ^ (x2 & x3) (4-input bent function)"),
    ("Mux21", 0xCACA, "x2 ? x1 : x0 (2-to-1 multiplexer)"),
    ("Maj3", 0xE8E8, "Maj(x0, x1, x2) (3-input majority)"),
    ("XorMux4", 0xCAAC, "Mux(x2 ^ x3, x1, x0) (XOR-controlled mux)"),
    ("NPN_17E8", 0x17E8, "Non-symmetric NPN-4 class 0x17e8 (C_B2 = 5)"),
    ("NPN_1686", 0x1686, "Non-symmetric NPN-4 class 0x1686 (C_B2 = 5)"),
    ("NPN_16E9", 0x16E9, "Non-symmetric NPN-4 class 0x16e9 (C_B2 = 5)"),
    ("Exact2_4", 0x1668, "Symmetric popcount(x) == 2 (C_B2 = 6)"),
    ("NPN_0118", 0x0118, "Near-threshold NPN-4 class 0x0118 (C_B2 = 6)"),
    ("NPN_1669", 0x1669, "Hard NPN-4 class 0x1669 (C_B2 = 6)"),
    ("Th3_4", 0xE880, "Symmetric threshold popcount(x) >= 3 (dual to Th2_4; extremal C_B2 = 7)"),
    ("Exact1_4", 0x0116, "Symmetric popcount(x) == 1 (extremal C_B2 = 7)"),
    ("NPN_168E", 0x168E, "Extremal non-symmetric NPN-4 class 0x168e (C_B2 = 7)"),
]


def npn4_canonical(tt: int) -> int:
    """Exact canonical NPN-4 representative (minimum over all 4! * 2^4 * 2 = 768 NPN maps)."""
    best = 0xFFFF
    for perm in itertools.permutations(range(4)):
        for neg_mask in range(16):
            out = 0
            for t in range(16):
                tp = (
                    (((t >> perm[0]) & 1) ^ ((neg_mask >> 0) & 1))
                    | ((((t >> perm[1]) & 1) ^ ((neg_mask >> 1) & 1)) << 1)
                    | ((((t >> perm[2]) & 1) ^ ((neg_mask >> 2) & 1)) << 2)
                    | ((((t >> perm[3]) & 1) ^ ((neg_mask >> 3) & 1)) << 3)
                )
                if (tt >> tp) & 1:
                    out |= 1 << t
            if out < best:
                best = out
            inv = out ^ 0xFFFF
            if inv < best:
                best = inv
    return best


def encode_mcsp_b2(tt: int, s: int) -> tuple[int, list[list[int]], dict[str, Any]]:
    """
    Encode exact MCSP(n=4, s) circuit-existence CNF over the full 2-input Boolean basis B_2.

    Every B_2 circuit is normalized without loss of generality so that each gate i in {0..s-1}
    computes a normal binary function g_i(0,0) = 0 with truth-table bits (0, f01, f10, f11),
    with final output polarity out_inv = tt & 1 (so f_norm = tt ^ (0xFFFF if out_inv else 0)
    always satisfies f_norm(0000) = 0).

    Exact minimum-circuit symmetry breaking (sound for every minimum-size B_2 circuit):
      - Ordered inputs 0 <= j < k < 4 + i per gate (SSV selector vars sel(i, j, k)).
      - SB1: Non-trivial normal gate type: forbid (0,0,0)=0, (0,1,1)=proj_a, (1,0,1)=proj_b.
      - SB2: Every non-output gate i < s-1 is consumed by at least one later gate m > i.
      - SB3: Non-recomputation: no later gate i > i' takes (j, 4+i') or (k, 4+i') if i' took (j, k).
      - SB4: Co-lexicographic topological ordering (k_i, j_i) <= (k_{i+1}, j_{i+1}), with
             strict normal-function tie-breaker op(i) < op(i+1) when (k_i, j_i) == (k_{i+1}, j_{i+1}).
    """
    assert 0 <= tt <= 0xFFFF
    assert s >= 1

    out_inv = tt & 1
    f_norm = tt ^ (0xFFFF if out_inv else 0)

    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    pairs: list[list[tuple[int, int]]] = []
    sel: dict[tuple[int, int, int], int] = {}
    f01: list[int] = []
    f10: list[int] = []
    f11: list[int] = []
    val: dict[tuple[int, int], int] = {}

    for i in range(s):
        pi = [(j, k) for k in range(1, 4 + i) for j in range(k)]
        pairs.append(pi)
        for j, k in pi:
            sel[(i, j, k)] = new_var()
        f01.append(new_var())
        f10.append(new_var())
        f11.append(new_var())
        for t in range(1, 16):
            val[(4 + i, t)] = new_var()

    clauses: list[list[int]] = []

    # 1. Output constraint: final gate s-1 evaluates to f_norm on inputs t = 1..15
    for t in range(1, 16):
        bit = (f_norm >> t) & 1
        v = val[(4 + s - 1, t)]
        clauses.append([v if bit else -v])

    # 2. Exactly one ordered input pair (j, k) selected per gate i
    for i in range(s):
        pi = pairs[i]
        clauses.append([sel[(i, j, k)] for j, k in pi])
        for a in range(len(pi)):
            sa = sel[(i, pi[a][0], pi[a][1])]
            for b in range(a + 1, len(pi)):
                sb = sel[(i, pi[b][0], pi[b][1])]
                clauses.append([-sa, -sb])

    # 3. Gate evaluation semantics over all truth-table rows t = 1..15
    for i in range(s):
        fi01, fi10, fi11 = f01[i], f10[i], f11[i]
        for j, k in pairs[i]:
            svar = sel[(i, j, k)]
            for t in range(1, 16):
                xv = val[(4 + i, t)]
                jc = ((t >> j) & 1) if j < 4 else None
                kc = ((t >> k) & 1) if k < 4 else None
                jv = None if j < 4 else val[(j, t)]
                kv = None if k < 4 else val[(k, t)]
                for av in (0, 1):
                    if jc is not None and jc != av:
                        continue
                    for bv in (0, 1):
                        if kc is not None and kc != bv:
                            continue
                        prefix = [-svar]
                        if jv is not None:
                            prefix.append(-jv if av == 1 else jv)
                        if kv is not None:
                            prefix.append(-kv if bv == 1 else kv)
                        if av == 0 and bv == 0:
                            clauses.append(prefix + [-xv])
                        else:
                            fv = fi01 if (av == 0 and bv == 1) else (fi10 if (av == 1 and bv == 0) else fi11)
                            clauses.append(prefix + [-fv, xv])
                            clauses.append(prefix + [fv, -xv])

    # SB1: Non-trivial normal binary gate types
    for i in range(s):
        clauses.append([f01[i], f10[i], f11[i]])
        clauses.append([f01[i], -f10[i], -f11[i]])
        clauses.append([-f01[i], f10[i], -f11[i]])

    # SB2: Every non-output gate has fanout >= 1
    for i in range(s - 1):
        node = 4 + i
        uses = [sel[(m, j, k)] for m in range(i + 1, s) for j, k in pairs[m] if j == node or k == node]
        clauses.append(uses)

    # SB3: Non-recomputation
    for ip in range(s - 1):
        node_ip = 4 + ip
        for j, k in pairs[ip]:
            s_ip = sel[(ip, j, k)]
            for i in range(ip + 1, s):
                clauses.append([-s_ip, -sel[(i, j, node_ip)]])
                clauses.append([-s_ip, -sel[(i, k, node_ip)]])

    # SB4: Co-lexicographic gate ordering + identical-input op tie-breaker
    for i in range(s - 1):
        for j1, k1 in pairs[i]:
            s1 = sel[(i, j1, k1)]
            for j2, k2 in pairs[i + 1]:
                if (k2, j2) < (k1, j1):
                    clauses.append([-s1, -sel[(i + 1, j2, k2)]])
        same_v = new_var()
        for j, k in pairs[i]:
            clauses.append([-sel[(i, j, k)], -sel[(i + 1, j, k)], same_v])
        a2, a1, a0 = f01[i], f10[i], f11[i]
        b2, b1, b0 = f01[i + 1], f10[i + 1], f11[i + 1]
        clauses.append([-same_v, -a2, b2])
        clauses.append([-same_v, -a2, -a1, b1])
        clauses.append([-same_v, b2, -a1, b1])
        for c2 in (-a2, b2):
            for c1 in (-a1, b1):
                clauses.append([-same_v, c2, c1, -a0])
                clauses.append([-same_v, c2, c1, b0])

    meta = {
        "s": s,
        "tt": tt,
        "out_inv": out_inv,
        "pairs": pairs,
        "sel": sel,
        "f01": f01,
        "f10": f10,
        "f11": f11,
    }
    return next_var - 1, clauses, meta


NORMAL_OP_NAMES = {
    (0, 0, 1): "AND(a,b)",
    (0, 1, 0): "AND(a,~b)",
    (1, 0, 0): "AND(~a,b)",
    (1, 1, 0): "XOR(a,b)",
    (1, 1, 1): "OR(a,b)",
}


def decode_and_verify_circuit(model_vals: dict[int, bool], meta: dict[str, Any]) -> dict[str, Any]:
    """Decode a SAT model into a concrete B_2 circuit and verify all 16 truth-table entries."""
    s = meta["s"]
    out_inv = meta["out_inv"]
    node_tts = list(X_TT)
    gates = []

    for i in range(s):
        chosen = [p for p in meta["pairs"][i] if model_vals.get(meta["sel"][(i, p[0], p[1])], False)]
        if len(chosen) != 1:
            raise RuntimeError(f"Gate {i} did not select a unique input pair: {chosen}")
        j, k = chosen[0]
        g01 = 1 if model_vals.get(meta["f01"][i], False) else 0
        g10 = 1 if model_vals.get(meta["f10"][i], False) else 0
        g11 = 1 if model_vals.get(meta["f11"][i], False) else 0

        g_tt = 0
        for t in range(16):
            a = (node_tts[j] >> t) & 1
            b = (node_tts[k] >> t) & 1
            out = 0 if (a == 0 and b == 0) else (g01 if (a == 0 and b == 1) else (g10 if (a == 1 and b == 0) else g11))
            if out:
                g_tt |= 1 << t
        node_tts.append(g_tt)
        gates.append(
            {
                "node": 4 + i,
                "inputs": [j, k],
                "normal_bits": [0, g01, g10, g11],
                "op": NORMAL_OP_NAMES.get((g01, g10, g11), "OTHER"),
                "truth_table_hex": f"0x{g_tt:04x}",
            }
        )

    final_tt = node_tts[-1] ^ (0xFFFF if out_inv else 0)
    if final_tt != meta["tt"]:
        raise RuntimeError(
            f"Decoded circuit evaluated to 0x{final_tt:04x}, expected 0x{meta['tt']:04x}"
        )

    return {
        "gate_count": s,
        "output_inverted": bool(out_inv),
        "verified_truth_table_hex": f"0x{final_tt:04x}",
        "exact_match_16_rows": True,
        "gates": gates,
    }


def write_dimacs(path: Path, nvars: int, clauses: list[list[int]]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")


def ensure_solver_binary(solver_path: Path) -> Path:
    cpp_src = SCRIPT_DIR / "mcsp_cdcl_lrat.cpp"
    if solver_path.exists():
        if not cpp_src.exists() or solver_path.stat().st_mtime >= cpp_src.stat().st_mtime:
            return solver_path
    if not cpp_src.exists():
        raise FileNotFoundError(f"Missing C++20 solver source: {cpp_src}")
    print(f"[build] Compiling {cpp_src.name} -> {solver_path.name} ...", flush=True)
    subprocess.run(
        ["g++", "-O3", "-std=c++20", "-Wall", "-Wextra", str(cpp_src), "-o", str(solver_path)],
        check=True,
    )
    return solver_path


def run_negative_forged_tests(
    checker: Path, solver: Path, target_name: str, target_tt: int, target_s: int
) -> dict[str, Any]:
    """
    Generate a genuine verified MCSP(n=4, s) LRAT proof, create 3 tampered copies
    (corrupted hint ID, corrupted learned literal, truncated before empty clause),
    and confirm `check_lrat_cert` accepts the original and rejects ALL 3 forgeries!
    """
    nv, cls, _ = encode_mcsp_b2(target_tt, target_s)
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        cnf_p = tdp / "neg_target.cnf"
        lrat_p = tdp / "neg_target.lrat"
        write_dimacs(cnf_p, nv, cls)

        r = subprocess.run(
            [str(solver), str(cnf_p), "--lrat", str(lrat_p)],
            capture_output=True,
            text=True,
            check=True,
        )
        solver_stats = json.loads(r.stdout.strip())
        if solver_stats["status"] != "UNSAT":
            raise RuntimeError(f"Negative test target {target_name} s={target_s} was not UNSAT!")

        # 0. Verify untampered proof is ACCEPTED
        orig_res = subprocess.run([str(checker), str(cnf_p), str(lrat_p)], capture_output=True, text=True)
        orig_json = json.loads(orig_res.stdout.strip())
        if orig_res.returncode != 0 or orig_json.get("status") != "VERIFIED_UNSAT":
            raise RuntimeError(f"Untampered negative-test target failed Lean verification: {orig_res.stdout}")

        lines = [ln for ln in lrat_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if len(lines) < 3:
            raise RuntimeError("Expected multi-step LRAT proof for forged-proof tests")

        # Tamper 1: Corrupted hint ID in the final empty-clause derivation
        last_toks = lines[-1].split()
        # Format: <cid> 0 <h1> ... <hk> 0
        zero_idx = last_toks.index("0")
        tampered_hint_toks = list(last_toks)
        orig_last_hint = tampered_hint_toks[-2]
        # Replace final conflict hint with clause ID 1 (valid clause ID, wrong conflict hint!)
        tampered_hint_toks[-2] = "2" if orig_last_hint == "1" else "1"
        tamper1_p = tdp / "tamper1_bad_hint.lrat"
        tamper1_p.write_text("\n".join(lines[:-1] + [" ".join(tampered_hint_toks)]) + "\n", encoding="utf-8")

        # Tamper 2: Corrupted learned clause literal in a mid-proof non-empty add step
        mid_idx = len(lines) // 2
        mid_toks = lines[mid_idx].split()
        # Ensure we pick a non-deletion add step with >= 1 literal
        while mid_idx < len(lines) - 1 and (len(mid_toks) < 4 or mid_toks[1] == "d" or mid_toks[1] == "0"):
            mid_idx += 1
            mid_toks = lines[mid_idx].split()
        tampered_lit_toks = list(mid_toks)
        orig_lit = int(tampered_lit_toks[1])
        tampered_lit_toks[1] = str(-orig_lit)
        tamper2_lines = list(lines)
        tamper2_lines[mid_idx] = " ".join(tampered_lit_toks)
        tamper2_p = tdp / "tamper2_bad_lit.lrat"
        tamper2_p.write_text("\n".join(tamper2_lines) + "\n", encoding="utf-8")

        # Tamper 3: Truncated before final empty clause
        tamper3_p = tdp / "tamper3_truncated.lrat"
        tamper3_p.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")

        # Run Lean binary self-test too
        st_res = subprocess.run([str(checker), "--self-test"], capture_output=True, text=True)
        st_json = json.loads(st_res.stdout.strip())
        if st_res.returncode != 0 or st_json.get("status") != "SELF_TEST_PASSED":
            raise RuntimeError(f"Lean --self-test failed: {st_res.stdout}")

        cases = []
        for test_name, desc, path in [
            ("corrupted_hint_id", "Replaced conflict hint ID in final empty-clause step", tamper1_p),
            ("corrupted_learned_literal", f"Flipped sign of literal {orig_lit} -> {-orig_lit} at step line {mid_idx + 1}", tamper2_p),
            ("truncated_before_empty_clause", f"Dropped final empty-clause step (kept {len(lines) - 1}/{len(lines)} valid lines)", tamper3_p),
        ]:
            t0 = time.perf_counter()
            res = subprocess.run([str(checker), str(cnf_p), str(path)], capture_output=True, text=True)
            dt_ms = (time.perf_counter() - t0) * 1000.0
            out_json = json.loads(res.stdout.strip())
            rejected = (res.returncode != 0) and (out_json.get("status") == "REJECTED")
            if not rejected:
                raise RuntimeError(f"SECURITY FAILURE: forged proof {test_name} was NOT rejected! {res.stdout}")
            cases.append(
                {
                    "test_name": test_name,
                    "mutation": desc,
                    "exit_code": res.returncode,
                    "checker_status": out_json.get("status"),
                    "rejected": True,
                    "lean_verify_ms": round(dt_ms, 3),
                }
            )

        return {
            "base_instance": {
                "name": target_name,
                "truth_table_hex": f"0x{target_tt:04x}",
                "gate_threshold_s": target_s,
                "lrat_lines": len(lines),
                "untampered_status": orig_json.get("status"),
                "untampered_exit_code": orig_res.returncode,
            },
            "lean_cli_self_test": st_json,
            "forged_proof_tests": cases,
            "all_forgeries_rejected": all(c["rejected"] for c in cases),
        }


def compute_bsw_metrics(
    cnf_vars: int,
    cnf_max_width: int,
    lrat_steps: int,
    lrat_total_hints: int,
    proof_max_width: int,
    s: int,
) -> dict[str, Any]:
    excess_w = max(0, proof_max_width - cnf_max_width)
    bsw_exp = (excess_w * excess_w) / float(cnf_vars) if cnf_vars > 0 else 0.0
    log2_steps = math.log2(max(1, lrat_steps))
    log2_hints = math.log2(max(1, lrat_total_hints))
    return {
        "excess_width_W_minus_k": excess_w,
        "bsw_exponent_ratio_Wmk2_over_N": round(bsw_exp, 6),
        "log2_lrat_steps": round(log2_steps, 4),
        "log2_lrat_hints": round(log2_hints, 4),
        "width_per_var_W_over_N": round(proof_max_width / float(cnf_vars), 6) if cnf_vars > 0 else 0.0,
        "width_per_gate_W_over_s": round(proof_max_width / float(s), 4),
        "log2_steps_to_bsw_exp_ratio": round(log2_steps / bsw_exp, 4) if bsw_exp > 0.0 else None,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Offline MCSP(n=4, s) B_2 Proof-Complexity Lab")
    parser.add_argument(
        "--checker",
        type=Path,
        default=SCRIPT_DIR / ".lake" / "build" / "bin" / "check_lrat_cert",
        help="Path to compiled Lean 4 check_lrat_cert executable",
    )
    parser.add_argument(
        "--solver",
        type=Path,
        default=SCRIPT_DIR / "mcsp_cdcl_lrat",
        help="Path to compiled C++20 mcsp_cdcl_lrat executable (auto-compiled if absent)",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=SCRIPT_DIR / "mcsp_proof_results.json",
        help="Output JSON results file",
    )
    parser.add_argument(
        "--timeout-sec",
        type=float,
        default=60.0,
        help="Per-instance CDCL solver timeout in seconds",
    )
    args = parser.parse_args()

    checker = args.checker.resolve()
    if not checker.exists():
        print(
            f"ERROR: Lean checker binary not found at {checker}. "
            f"Build it with `lake build check_lrat_cert` or pass --checker <path>.",
            file=sys.stderr,
        )
        return 1

    solver = ensure_solver_binary(args.solver.resolve())

    # Verify all benchmark functions belong to strictly distinct NPN-4 equivalence classes
    seen_canon: dict[int, str] = {}
    canonical_map: dict[str, int] = {}
    for name, tt, _ in BENCHMARK_SUITE:
        c = npn4_canonical(tt)
        if c in seen_canon:
            raise RuntimeError(f"Duplicate NPN-4 class: {name} and {seen_canon[c]} share canon 0x{c:04x}")
        seen_canon[c] = name
        canonical_map[name] = c

    print(
        f"[lab] Verified {len(BENCHMARK_SUITE)} strictly distinct NPN-4 benchmark classes "
        f"(basis=B_2, checker={checker.name}, solver={solver.name})",
        flush=True,
    )

    t_lab_start = time.perf_counter()
    class_results = []
    unsat_records = []
    total_sat_verified = 0
    total_unsat_lean_verified = 0
    total_lrat_steps = 0
    total_lrat_hints = 0
    total_solve_ms = 0.0
    total_lean_verify_ms = 0.0

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        for name, tt, desc in BENCHMARK_SUITE:
            canon = canonical_map[name]
            per_s = []
            exact_complexity = None
            sat_witness = None

            for s in range(1, 9):
                nv, cls, meta = encode_mcsp_b2(tt, s)
                cnf_p = tdp / f"{name}_s{s}.cnf"
                lrat_p = tdp / f"{name}_s{s}.lrat"
                mod_p = tdp / f"{name}_s{s}.model"
                write_dimacs(cnf_p, nv, cls)

                r = subprocess.run(
                    [
                        str(solver),
                        str(cnf_p),
                        "--lrat",
                        str(lrat_p),
                        "--model",
                        str(mod_p),
                        "--timeout-sec",
                        str(args.timeout_sec),
                    ],
                    capture_output=True,
                    text=True,
                )
                if r.returncode not in (0, 124):
                    raise RuntimeError(f"Solver error on {name} s={s}: {r.stderr}")
                st = json.loads(r.stdout.strip())
                total_solve_ms += st["solve_ms"]

                if st["status"] == "UNSAT":
                    t0 = time.perf_counter()
                    chk = subprocess.run([str(checker), str(cnf_p), str(lrat_p)], capture_output=True, text=True)
                    lean_ms = (time.perf_counter() - t0) * 1000.0
                    if chk.returncode != 0:
                        raise RuntimeError(
                            f"Lean checker REJECTED {name} (0x{tt:04x}) s={s}: {chk.stdout} {chk.stderr}"
                        )
                    chk_json = json.loads(chk.stdout.strip())
                    if chk_json.get("status") != "VERIFIED_UNSAT":
                        raise RuntimeError(f"Unexpected Lean checker output: {chk_json}")

                    # Cross-check key proof metrics between C++ solver and Lean parser
                    assert chk_json["cnf_clauses"] == st["num_clauses"]
                    assert chk_json["lrat_add_steps"] == st["lrat_steps"]
                    assert chk_json["max_learned_width"] == st["lrat_max_width"]
                    assert chk_json["max_proof_width"] == st["proof_max_width"]

                    total_unsat_lean_verified += 1
                    total_lrat_steps += st["lrat_steps"]
                    total_lrat_hints += st["lrat_total_hints"]
                    total_lean_verify_ms += lean_ms

                    bsw = compute_bsw_metrics(
                        cnf_vars=st["num_vars"],
                        cnf_max_width=st["cnf_max_width"],
                        lrat_steps=st["lrat_steps"],
                        lrat_total_hints=st["lrat_total_hints"],
                        proof_max_width=st["proof_max_width"],
                        s=s,
                    )

                    rec = {
                        "gate_threshold_s": s,
                        "status": "UNSAT",
                        "cnf_vars": st["num_vars"],
                        "cnf_clauses": st["num_clauses"],
                        "cnf_max_width": st["cnf_max_width"],
                        "decisions": st["decisions"],
                        "conflicts": st["conflicts"],
                        "propagations": st["propagations"],
                        "restarts": st["restarts"],
                        "lrat_steps": st["lrat_steps"],
                        "lrat_del_steps": st["lrat_del_steps"],
                        "lrat_total_hints": st["lrat_total_hints"],
                        "lrat_max_width": st["lrat_max_width"],
                        "proof_max_width": st["proof_max_width"],
                        "lrat_mean_width": round(st["lrat_mean_width"], 4),
                        "lrat_width_histogram": st["width_histogram"],
                        "solve_ms": round(st["solve_ms"], 3),
                        "lean_verify_ms": round(lean_ms, 3),
                        "lean_verified": True,
                        "bsw_metrics": bsw,
                    }
                    per_s.append(rec)
                    unsat_records.append({"class_name": name, "truth_table_hex": f"0x{tt:04x}", **rec})
                    print(
                        f"  {name:10s} (0x{tt:04x}) s={s}: UNSAT  steps={st['lrat_steps']:6d} "
                        f"hints={st['lrat_total_hints']:7d} W={st['proof_max_width']:2d} "
                        f"solve={st['solve_ms']:7.1f}ms lean={lean_ms:6.1f}ms [VERIFIED_UNSAT]",
                        flush=True,
                    )
                elif st["status"] == "SAT":
                    toks = mod_p.read_text(encoding="utf-8").split()[1:]
                    vals = {abs(int(tok)): int(tok) > 0 for tok in toks if int(tok) != 0}
                    sat_witness = decode_and_verify_circuit(vals, meta)
                    exact_complexity = s
                    total_sat_verified += 1
                    per_s.append(
                        {
                            "gate_threshold_s": s,
                            "status": "SAT",
                            "cnf_vars": st["num_vars"],
                            "cnf_clauses": st["num_clauses"],
                            "cnf_max_width": st["cnf_max_width"],
                            "decisions": st["decisions"],
                            "conflicts": st["conflicts"],
                            "propagations": st["propagations"],
                            "solve_ms": round(st["solve_ms"], 3),
                            "witness_verified": True,
                        }
                    )
                    print(
                        f"  {name:10s} (0x{tt:04x}) s={s}: SAT    C_B2={s} "
                        f"conflicts={st['conflicts']:5d} solve={st['solve_ms']:7.1f}ms [CIRCUIT_VERIFIED]",
                        flush=True,
                    )
                    break
                else:
                    raise RuntimeError(f"Timeout on {name} s={s}")

            assert exact_complexity is not None and sat_witness is not None
            class_results.append(
                {
                    "name": name,
                    "description": desc,
                    "truth_table_hex": f"0x{tt:04x}",
                    "npn4_canonical_hex": f"0x{canon:04x}",
                    "exact_b2_complexity": exact_complexity,
                    "unsat_thresholds_verified": [r["gate_threshold_s"] for r in per_s if r["status"] == "UNSAT"],
                    "threshold_runs": per_s,
                    "optimal_circuit_witness": sat_witness,
                }
            )

    # Aggregate scaling trends by gate threshold s
    scaling_by_s = []
    all_s_vals = sorted({r["gate_threshold_s"] for r in unsat_records})
    prev_mean_steps = None
    prev_mean_w = None
    for s in all_s_vals:
        grp = [r for r in unsat_records if r["gate_threshold_s"] == s]
        steps_list = [r["lrat_steps"] for r in grp]
        w_list = [r["proof_max_width"] for r in grp]
        lw_list = [r["lrat_max_width"] for r in grp]
        mean_w_list = [r["lrat_mean_width"] for r in grp]
        bsw_exp_list = [r["bsw_metrics"]["bsw_exponent_ratio_Wmk2_over_N"] for r in grp]
        log2_steps_list = [r["bsw_metrics"]["log2_lrat_steps"] for r in grp]
        mean_steps = statistics.mean(steps_list)
        mean_w = statistics.mean(w_list)
        entry = {
            "gate_threshold_s": s,
            "unsat_instance_count": len(grp),
            "cnf_vars": grp[0]["cnf_vars"],
            "cnf_clauses": grp[0]["cnf_clauses"],
            "cnf_max_width": grp[0]["cnf_max_width"],
            "min_lrat_steps": min(steps_list),
            "mean_lrat_steps": round(mean_steps, 2),
            "max_lrat_steps": max(steps_list),
            "min_proof_max_width": min(w_list),
            "mean_proof_max_width": round(mean_w, 2),
            "max_proof_max_width": max(w_list),
            "max_learned_width": max(lw_list),
            "mean_of_mean_learned_width": round(statistics.mean(mean_w_list), 3),
            "mean_bsw_exponent_ratio": round(statistics.mean(bsw_exp_list), 5),
            "mean_log2_lrat_steps": round(statistics.mean(log2_steps_list), 4),
            "step_growth_factor_from_prev_s": (
                round(mean_steps / prev_mean_steps, 3) if prev_mean_steps and prev_mean_steps > 0 else None
            ),
            "mean_width_delta_from_prev_s": (
                round(mean_w - prev_mean_w, 2) if prev_mean_w is not None else None
            ),
        }
        scaling_by_s.append(entry)
        prev_mean_steps = mean_steps
        prev_mean_w = mean_w

    # Negative forged-proof rejection tests on a genuine nontrivial verified MCSP(n=4, s=4) proof
    print("[lab] Running negative / forged-proof rejection self-tests on Th3_4 (s=4) ...", flush=True)
    neg_tests = run_negative_forged_tests(checker, solver, "Th3_4", 0xE880, 4)
    print(
        f"[lab] Negative tests: all_forgeries_rejected={neg_tests['all_forgeries_rejected']} "
        f"({len(neg_tests['forged_proof_tests'])}/3 rejected + Lean --self-test passed)",
        flush=True,
    )

    total_wall_ms = (time.perf_counter() - t_lab_start) * 1000.0
    complexity_dist: dict[str, int] = {}
    for cr in class_results:
        k = str(cr["exact_b2_complexity"])
        complexity_dist[k] = complexity_dist.get(k, 0) + 1

    payload = {
        "schema_version": "1.0",
        "experiment": "MCSP(n=4, s) Exact B_2 Proof-Complexity Lab with Proven-Sound Lean 4 LRAT Verification",
        "basis": "B_2",
        "n_inputs": 4,
        "encoding": {
            "family": "SSV exact synthesis over normalized B_2 gates (g(0,0)=0 + output polarity out_inv)",
            "symmetry_breaking": [
                "Ordered gate inputs 0 <= j < k < 4 + i",
                "Non-trivial normal gate types (forbid const-0 and projections)",
                "Every non-output gate has fanout >= 1",
                "Non-recomputation (no gate combines an earlier gate with one of its inputs)",
                "Co-lexicographic gate ordering (k_i, j_i) <= (k_{i+1}, j_{i+1}) with identical-input op tie-breaker",
            ],
        },
        "verification_stack": {
            "solver": "mcsp_cdcl_lrat.cpp (C++20 CDCL + 1-UIP + recursive minimization + trail-ordered LRAT)",
            "checker": "check_lrat_cert (pure Lean 4.36.0 executable backed by UniverseMcsp.Lrat.checkLratFast_sound)",
            "lean_axioms_allowed": ["propext", "Quot.sound"],
        },
        "summary": {
            "distinct_npn4_classes": len(class_results),
            "complexity_tier_counts": dict(sorted(complexity_dist.items())),
            "total_unsat_instances_lean_verified": total_unsat_lean_verified,
            "total_sat_witnesses_verified": total_sat_verified,
            "total_lrat_steps_verified": total_lrat_steps,
            "total_lrat_hints_verified": total_lrat_hints,
            "all_unsat_lean_verified": total_unsat_lean_verified == len(unsat_records),
            "all_forgeries_rejected": neg_tests["all_forgeries_rejected"],
            "total_solver_ms": round(total_solve_ms, 2),
            "total_lean_verify_ms": round(total_lean_verify_ms, 2),
            "total_wall_ms": round(total_wall_ms, 2),
        },
        "scaling_by_gate_threshold_s": scaling_by_s,
        "negative_forged_proof_tests": neg_tests,
        "classes": class_results,
    }

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(
        f"[done] Wrote {args.output.name}: {len(class_results)} NPN-4 classes, "
        f"{total_unsat_lean_verified} UNSAT Lean-verified ({total_lrat_steps} LRAT steps, "
        f"{total_lrat_hints} hints), {total_sat_verified} SAT witnesses verified, "
        f"solve={total_solve_ms:.1f}ms, lean_verify={total_lean_verify_ms:.1f}ms, wall={total_wall_ms:.1f}ms",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
