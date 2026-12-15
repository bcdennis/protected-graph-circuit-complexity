#!/usr/bin/env python3
"""Exact BFS distance table generator and verifier for 3-bit NCT circuits on S_8.

Matches the exact Lehmer-code indexing (`permToIdx`) and left-composition
semantics (`Perm8.comp (gatePerm g) p`) formalized in `Nct3.lean` and
`Nct3Checker.lean`.
"""

from __future__ import annotations

import argparse
from collections import deque
import json
from pathlib import Path
import subprocess
import tempfile
import time

FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320]
N_PERMS = 40320

# Shende, Prasad, Markov, Hayes (2003), "Synthesis of Reversible Logic Circuits",
# IEEE Trans. CAD 22(6):710-722, Table I (3-wire NCT gate library: 3 NOT, 6 CNOT, 3 Toffoli).
SPMH_2003_HISTOGRAM = {
    0: 1,
    1: 12,
    2: 102,
    3: 625,
    4: 2780,
    5: 8921,
    6: 17049,
    7: 10253,
    8: 577,
}


def perm_to_idx(p: tuple[int, ...]) -> int:
    """Lexicographic Lehmer-code index matching `Nct3.permToIdx`."""
    idx = 0
    for k in range(8):
        pk = p[k]
        cnt = 0
        for j in range(k + 1, 8):
            if p[j] < pk:
                cnt += 1
        idx += cnt * FACT[7 - k]
    return idx


def idx_to_perm(idx: int) -> tuple[int, ...]:
    """Inverse lexicographic Lehmer-code decoder matching `Nct3.idxToPerm`."""
    rem = list(range(8))
    out = []
    cur = idx
    for k in range(8):
        f = FACT[7 - k]
        d = cur // f
        cur %= f
        out.append(rem.pop(d))
    return tuple(out)


def make_nct_generators() -> list[tuple[str, tuple[int, ...]]]:
    """Construct the 12 elementary 3-bit NCT generators matching `Nct3.allGates`."""
    gens: list[tuple[str, tuple[int, ...]]] = []
    # 3 NOT gates
    for t in range(3):
        mask = 1 << t
        gens.append((f"NOT({t})", tuple(x ^ mask for x in range(8))))
    # 6 CNOT gates
    for c in range(3):
        for t in range(3):
            if c == t:
                continue
            cmask = 1 << c
            tmask = 1 << t
            gens.append(
                (
                    f"CNOT({c},{t})",
                    tuple((x ^ tmask) if (x & cmask) else x for x in range(8)),
                )
            )
    # 3 Toffoli gates
    for t in range(3):
        others = [w for w in range(3) if w != t]
        c0 = 1 << others[0]
        c1 = 1 << others[1]
        tmask = 1 << t
        gens.append(
            (
                f"TOF({t})",
                tuple((x ^ tmask) if ((x & c0) and (x & c1)) else x for x in range(8)),
            )
        )
    assert len(gens) == 12
    for name, g in gens:
        # Every generator must be an involution
        assert tuple(g[g[x]] for x in range(8)) == tuple(range(8)), f"{name} not involutive"
    return gens


def run_exact_bfs() -> tuple[list[int], dict[int, int], float]:
    """Run exact BFS over S_8 (40,320 nodes, 483,840 directed edges)."""
    t0 = time.perf_counter()
    gens = make_nct_generators()
    gen_perms = [g for _, g in gens]

    dist = [-1] * N_PERMS
    id_perm = tuple(range(8))
    id_idx = perm_to_idx(id_perm)
    assert id_idx == 0

    dist[0] = 0
    q: deque[tuple[int, tuple[int, ...]]] = deque([(0, id_perm)])
    visited = 1
    directed_edges = 0

    while q:
        u_idx, u_perm = q.popleft()
        du = dist[u_idx]
        for g in gen_perms:
            directed_edges += 1
            # Left composition matching `Perm8.comp (gatePerm g) p`
            v_perm = tuple(g[x] for x in u_perm)
            v_idx = perm_to_idx(v_perm)
            if dist[v_idx] == -1:
                dist[v_idx] = du + 1
                visited += 1
                q.append((v_idx, v_perm))

    elapsed = time.perf_counter() - t0
    assert visited == N_PERMS, f"Expected {N_PERMS} reachable perms, got {visited}"
    assert directed_edges == N_PERMS * 12, f"Expected {N_PERMS * 12} edges, got {directed_edges}"

    hist: dict[int, int] = {}
    for d in dist:
        hist[d] = hist.get(d, 0) + 1
    hist = dict(sorted(hist.items()))
    return dist, hist, elapsed


def write_table(path: Path, dist: list[int]) -> None:
    path.write_text("\n".join(str(d) for d in dist) + "\n", encoding="utf-8")


def run_checker_exe(exe_path: Path, table_path: Path) -> dict[str, object]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(exe_path), str(table_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed = time.perf_counter() - t0
    return {
        "exit_code": proc.returncode,
        "elapsed_seconds": round(elapsed, 6),
        "stdout": proc.stdout.strip().splitlines(),
        "stderr": proc.stderr.strip().splitlines(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate and verify exact 3-bit NCT distance table.")
    default_dir = Path(__file__).resolve().parent
    parser.add_argument(
        "--table-out",
        type=Path,
        default=default_dir / "nct3_dist_table.txt",
        help="Output path for the 40,320-entry distance table.",
    )
    parser.add_argument(
        "--calibration-out",
        type=Path,
        default=default_dir / "nct3_calibration.json",
        help="Output path for the calibration and perturbation JSON report.",
    )
    parser.add_argument(
        "--checker-exe",
        type=Path,
        default=None,
        help="Optional path to compiled `check_nct3_table` executable to benchmark and run perturbation tests.",
    )
    args = parser.parse_args()

    # Sanity-check Lehmer bijection across all 40,320 indices
    for i in range(N_PERMS):
        p = idx_to_perm(i)
        assert perm_to_idx(p) == i, f"Lehmer round-trip failed at {i}"

    dist, hist, bfs_elapsed = run_exact_bfs()
    max_dist = max(hist.keys())

    # Compare against Shende-Prasad-Markov-Hayes (2003) Table I
    discrepancies = {}
    all_keys = sorted(set(hist.keys()) | set(SPMH_2003_HISTOGRAM.keys()))
    for k in all_keys:
        got = hist.get(k, 0)
        exp = SPMH_2003_HISTOGRAM.get(k, 0)
        if got != exp:
            discrepancies[str(k)] = {"computed": got, "spmh_2003": exp}

    assert not discrepancies, f"Histogram mismatch vs SPMH 2003: {discrepancies}"
    assert sum(hist.values()) == N_PERMS
    assert max_dist == 8

    write_table(args.table_out, dist)

    # Pick representative indices across layers for perturbation tests
    idx_layer0 = 0
    idx_layer1 = next(i for i, d in enumerate(dist) if d == 1)
    idx_layer4 = next(i for i, d in enumerate(dist) if d == 4)
    idx_layer8 = next(i for i, d in enumerate(dist) if d == 8)

    report: dict[str, object] = {
        "problem": "3-bit reversible NCT exact minimum gate count on S_8",
        "group_order": N_PERMS,
        "generator_count": 12,
        "directed_edge_count": N_PERMS * 12,
        "max_distance": max_dist,
        "bfs_elapsed_seconds": round(bfs_elapsed, 6),
        "histogram": {str(k): v for k, v in hist.items()},
        "spmh_2003_reference_histogram": {str(k): v for k, v in SPMH_2003_HISTOGRAM.items()},
        "spmh_2003_discrepancy_count": len(discrepancies),
        "table_file": args.table_out.name,
    }

    if args.checker_exe is not None:
        exe = args.checker_exe.resolve()
        valid_res = run_checker_exe(exe, args.table_out)
        assert valid_res["exit_code"] == 0, f"Valid table rejected: {valid_res}"
        assert any(
            line == "VERIFIED_NCT3_TABLE count=40320 max=8" for line in valid_res["stdout"]
        ), f"Missing verified banner: {valid_res}"

        perturbation_cases = [
            ("minus_1_layer1", idx_layer1, -1),
            ("minus_1_layer4", idx_layer4, -1),
            ("minus_1_layer8", idx_layer8, -1),
            ("plus_1_layer0", idx_layer0, +1),
            ("plus_1_layer4", idx_layer4, +1),
            ("plus_1_layer8", idx_layer8, +1),
        ]

        perturbation_results = []
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            for label, target_idx, delta in perturbation_cases:
                bad = list(dist)
                orig_val = bad[target_idx]
                bad[target_idx] = orig_val + delta
                pfile = tmp_path / f"{label}.txt"
                write_table(pfile, bad)
                res = run_checker_exe(exe, pfile)
                assert res["exit_code"] != 0, f"Perturbation {label} unexpectedly passed!"
                assert any(
                    line.startswith("REJECTED_NCT3_TABLE") for line in res["stdout"]
                ), f"Missing rejected banner for {label}: {res}"
                perturbation_results.append(
                    {
                        "name": label,
                        "index": target_idx,
                        "original_value": orig_val,
                        "perturbed_value": orig_val + delta,
                        "delta": delta,
                        "exit_code": res["exit_code"],
                        "elapsed_seconds": res["elapsed_seconds"],
                        "rejected": res["exit_code"] != 0,
                    }
                )

            # Also verify truncated wrong-size table rejection
            trunc_file = tmp_path / "truncated_40319.txt"
            write_table(trunc_file, dist[:-1])
            trunc_res = run_checker_exe(exe, trunc_file)
            assert trunc_res["exit_code"] != 0, "Truncated table unexpectedly passed!"
            perturbation_results.append(
                {
                    "name": "truncated_size_40319",
                    "table_size": len(dist) - 1,
                    "exit_code": trunc_res["exit_code"],
                    "elapsed_seconds": trunc_res["elapsed_seconds"],
                    "rejected": trunc_res["exit_code"] != 0,
                }
            )

        report["lean_verified_checker"] = {
            "valid_table_exit_code": valid_res["exit_code"],
            "valid_table_elapsed_seconds": valid_res["elapsed_seconds"],
            "valid_table_stdout": valid_res["stdout"],
            "all_perturbations_rejected": all(r["rejected"] for r in perturbation_results),
            "perturbation_tests": perturbation_results,
        }

    args.calibration_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"BFS complete in {bfs_elapsed:.3f}s; max={max_dist}; histogram={hist}")
    if args.checker_exe is not None:
        lean_res = report["lean_verified_checker"]
        print(
            f"Lean check_nct3_table PASSED in {lean_res['valid_table_elapsed_seconds']:.3f}s; "
            f"all {len(lean_res['perturbation_tests'])} perturbations REJECTED."
        )


if __name__ == "__main__":
    main()
