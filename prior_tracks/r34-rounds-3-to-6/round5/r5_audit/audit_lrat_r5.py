#!/usr/bin/env python3
"""
Hostile Independent Auditor for Round-5 Tier-A Monotone LRAT Package (r5_q3/).
1. Planted-Circuit Satisfiability Calibration on verify_lrat_mon_exact.py's EXACT CNF encoder:
   - Tests ALL 5 exact UB circuits (C_6 @ G=8, K_4 @ G=9, K_{2,3} @ G=9, F3_bare @ G=10, Book B_3 @ G=11)
   - Tests 100 random minimal/irredundant 4-var & 5-var monotone circuits (G=4..7)
   - Verifies that after Aut(G) gate-0 canonicalization + Kahn lex-min topological sort (Lemma 2),
     100% of ALL clauses in build_mon_cnf (including S1, S2+Sinz-AMO, S3, S4, extremal outputs)
     are SATISFIED (0 unsatisfied clauses)!
2. Checks if LRAT proofs already exist in r5_q3/ or emits them via emit_lrat_mon_all.cpp into
   r5_audit/lrat_mon_r5/ (~65s on 8 threads), then independently runs verify_lrat_mon_exact.py
   over all 5 benchmarks (4.87M RUP steps) and records SHA-256 digests!
"""
import itertools
import os
import random
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
Q3 = BASE / "r5_q3"
sys.path.insert(0, str(BASE / "r5_audit"))
sys.path.insert(0, str(Q3))

import hostile_audit_tools as hat
import verify_lrat_mon_exact as vlrat


def canonicalize_circuit_lemma2(n, gates, auts=None):
    """
    Given a monotone circuit `gates` = [(op_int, a, b), ...] (op_int: 0=AND, 1=OR, wires 0..n-1 inputs,
    last gate is output, no dead gates, no duplicates/absorptions), apply Lemma 2:
      1) Pick a bottom gate (both inputs < n), move to index 0, and if auts provided, apply pi in auts
         so gate 0 becomes its canonical min Aut-orbit rep.
      2) Schedule remaining gates 1..G-1 by Kahn's lex-min algorithm on (pair_index, op).
    Returns (new_gates, j0, k0, op0).
    """
    G = len(gates)
    # Normalize each gate so a < b
    gs = [(op, min(a, b), max(a, b)) for (op, a, b) in gates]
    # Find a bottom gate
    bot_idx = next(i for i, (_, a, b) in enumerate(gs) if a < n and b < n)
    b_op, b_a, b_b = gs[bot_idx]
    if auts is not None:
        best_pi = min(auts, key=lambda ap: (min(ap[b_a], ap[b_b]), max(ap[b_a], ap[b_b]), b_op))
        # Apply edge permutation best_pi to primary inputs 0..n-1
        gs = [(op,
               min(best_pi[a] if a < n else a, best_pi[b] if b < n else b),
               max(best_pi[a] if a < n else a, best_pi[b] if b < n else b))
              for (op, a, b) in gs]

    # Map old wire id -> new wire id
    wmap = {i: i for i in range(n)}
    new_gs = []
    scheduled = set()
    # Place bot_idx at index 0
    op0, a0, b0 = gs[bot_idx]
    j0, k0 = min(a0, b0), max(a0, b0)
    new_gs.append((op0, j0, k0))
    wmap[n + bot_idx] = n + 0
    scheduled.add(bot_idx)

    # Kahn lex-min for i = 1 .. G-1
    for i in range(1, G):
        W = n + i
        pair_idx = {}
        idx = 0
        for a in range(W):
            for b in range(a + 1, W):
                pair_idx[(a, b)] = idx
                idx += 1
        avail = []
        for old_i in range(G):
            if old_i in scheduled:
                continue
            op, oa, ob = gs[old_i]
            if oa in wmap and ob in wmap:
                na, nb = wmap[oa], wmap[ob]
                if na > nb:
                    na, nb = nb, na
                avail.append((pair_idx[(na, nb)], op, old_i, na, nb))
        assert avail, "Cycle or unschedulable gate!"
        _, op, old_i, na, nb = min(avail)
        new_gs.append((op, na, nb))
        wmap[n + old_i] = n + i
        scheduled.add(old_i)

    assert wmap[n + G - 1] == n + G - 1, "Output gate was not scheduled last (dead gate?)!"
    return new_gs, j0, k0, op0


def check_assignment_satisfies_cnf(n, gates, min1, max0, j0, k0, op0, clauses):
    """Build the EXACT truth assignment for `gates` and assert EVERY clause in `clauses` is satisfied!"""
    G = len(gates)
    vecs = [(x, 1) for x in min1] + [(x, 0) for x in max0]
    T = len(vecs)
    next_v = 1
    s_var, pairs = [], []
    for i in range(G):
        W = n + i
        sv = [[0] * W for _ in range(W)]
        pr = []
        for j in range(W):
            for k in range(j + 1, W):
                sv[j][k] = next_v; next_v += 1; pr.append((j, k))
        s_var.append(sv); pairs.append(pr)
    o_var = list(range(next_v, next_v + G)); next_v += G
    v_var = []
    for i in range(G):
        v_var.append(list(range(next_v, next_v + T))); next_v += T
    amo_r = []
    for i in range(G):
        np = len(pairs[i])
        amo_r.append(list(range(next_v, next_v + np - 1))); next_v += np - 1

    asgn = {}
    for i, (op, a, b) in enumerate(gates):
        asgn[o_var[i]] = (op == 1)
        chosen_p = -1
        for p, (j, k) in enumerate(pairs[i]):
            is_ch = (j == a and k == b)
            asgn[s_var[i][j][k]] = is_ch
            if is_ch:
                chosen_p = p
        assert chosen_p >= 0
        for p in range(len(pairs[i]) - 1):
            asgn[amo_r[i][p]] = (chosen_p <= p)

    for t, (x, tv) in enumerate(vecs):
        wvals = [(x >> i) & 1 for i in range(n)]
        for i, (op, a, b) in enumerate(gates):
            val = (wvals[a] & wvals[b]) if op == 0 else (wvals[a] | wvals[b])
            wvals.append(val)
            asgn[v_var[i][t]] = (val == 1)
        assert wvals[-1] == tv

    for cid, cl in clauses.items():
        sat = any((asgn[lit] if lit > 0 else (not asgn[-lit])) for lit in cl)
        if not sat:
            raise AssertionError(f"UNSATISFIED CLAUSE cid={cid} cl={cl} on valid planted circuit!")


def test_planted_satisfiability():
    print("=== [1/3] HOSTILE PLANTED-CIRCUIT SATISFIABILITY CALIBRATION ON EXACT CNF ENCODER ===")
    # 1A. Test all 5 exact UB circuits at their exact optimal gate count G = UB!
    specs = [
        ("c6_g7",      6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]),
        ("k4_g8",      4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
        ("k23_g8",     5, [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)]),
        ("f3_bare_g9", 6, [(0,1),(2,3),(4,5),(0,2),(2,4),(1,3),(3,5)]),
        ("book_b3_g10_fast", 5, [(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)]),
    ]
    for tag, nv, edges in specs:
        ne = len(edges)
        raw_g = [(0 if op == "&" else 1, a, b) for (op, a, b) in vlrat.UB_CIRCUITS[tag]]
        # Compute Aut(G)
        edge_map = {tuple(sorted(e)): i for i, e in enumerate(edges)}
        auts = []
        for p in itertools.permutations(range(nv)):
            ep, ok = [], True
            for u, v in edges:
                e2 = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
                if e2 not in edge_map: ok = False; break
                ep.append(edge_map[e2])
            if ok: auts.append(ep)
        c_gs, j0, k0, op0 = canonicalize_circuit_lemma2(ne, raw_g, auts=auts)
        min1, max0 = vlrat.extremal_vectors(nv, edges)
        clauses = vlrat.build_mon_cnf(ne, len(c_gs), min1, max0, j0, k0, op0)
        check_assignment_satisfies_cnf(ne, c_gs, min1, max0, j0, k0, op0, clauses)
        print(f"  PLANTED SAT OK: {tag} at G={len(c_gs)} (orbit=({j0},{k0},{op0}), {len(clauses)} clauses 100% SAT!)")

    # 1B. Test 100 random irredundant (S1+S3+S4-clean, all vars essential) 4-var & 5-var monotone circuits!
    rng = random.Random(20261214)
    tested = 0
    while tested < 100:
        n = 4 if tested < 50 else 5
        G = rng.randint(4, 6) if n == 4 else rng.randint(5, 7)
        # Build random circuit without dead gates/duplicates/absorptions
        gs = []
        ok_build = True
        for i in range(G):
            W = n + i
            a, b = sorted(rng.sample(range(W), 2))
            op = rng.randint(0, 1)
            gs.append((op, a, b))
        # Check S1 (all wires used), S3 (no absorption), S4 (no duplicate), all vars essential
        used = set()
        for op, a, b in gs:
            used.add(a); used.add(b)
        if any(w not in used for w in range(n + G - 1)):
            continue
        # S3 & S4
        seen_g = set()
        bad = False
        for i, (op, a, b) in enumerate(gs):
            if (op, a, b) in seen_g:
                bad = True; break
            seen_g.add((op, a, b))
            if b >= n:
                _, pa, pb = gs[b - n]
                if a == pa or a == pb:
                    bad = True; break
            if a >= n:
                _, pa, pb = gs[a - n]
                if b == pa or b == pb:
                    bad = True; break
        if bad:
            continue
        # Eval truth table & check all n vars essential + non-constant
        tt = []
        for x in range(1 << n):
            w = [(x >> i) & 1 for i in range(n)]
            for op, a, b in gs:
                w.append((w[a] & w[b]) if op == 0 else (w[a] | w[b]))
            tt.append(w[-1])
        if all(v == tt[0] for v in tt):
            continue
        if not all(any(tt[x] != tt[x | (1 << v)] for x in range(1 << n) if not ((x >> v) & 1)) for v in range(n)):
            continue
        min1 = [x for x in range(1 << n) if tt[x] and not any(((x >> i) & 1) and tt[x ^ (1 << i)] for i in range(n))]
        max0 = [x for x in range(1 << n) if not tt[x] and not any((not ((x >> i) & 1)) and (not tt[x | (1 << i)]) for i in range(n))]
        c_gs, j0, k0, op0 = canonicalize_circuit_lemma2(n, gs, auts=None)
        clauses = vlrat.build_mon_cnf(n, G, min1, max0, j0, k0, op0)
        check_assignment_satisfies_cnf(n, c_gs, min1, max0, j0, k0, op0, clauses)
        tested += 1
    print(f"  RANDOM PLANTED SAT OK: {tested}/100 random irredundant 4v/5v monotone circuits 100% SAT (0 false UNSATs)!")


def main():
    test_planted_satisfiability()

    print("\n=== [2/3] EMITTING & VERIFYING ALL 5 TIER-A LRAT MONOTONE PROOFS ===")
    # Check if LRAT files already exist in r5_q3/lrat_mon or emit into r5_audit/lrat_mon_r5/
    lrat_dir = None
    for cand in [Q3 / "lrat_mon", Q3 / "lrat", BASE / "r5_audit" / "lrat_mon_r5"]:
        if cand.exists() and len(list(cand.glob("*.lrat"))) >= 38:
            lrat_dir = cand
            break
    if lrat_dir is None:
        lrat_dir = BASE / "r5_audit" / "lrat_mon_r5"
        lrat_dir.mkdir(parents=True, exist_ok=True)
        bin_path = BASE / "r5_audit" / "_emit_lrat_mon_all"
        print(f"  Compiling r5_q3/emit_lrat_mon_all.cpp -> {bin_path}...")
        subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++20",
                        str(Q3 / "emit_lrat_mon_all.cpp"), "-o", str(bin_path)], check=True)
        env = dict(os.environ, OMP_NUM_THREADS="8")
        print(f"  Emitting trimmed LRAT proofs into {lrat_dir} (8 threads)...")
        subprocess.run([str(bin_path), str(lrat_dir)], env=env, check=True)

    print(f"  Running pure-Python 3 verify_lrat_mon_exact.py on {lrat_dir}...")
    subprocess.run([sys.executable, str(Q3 / "verify_lrat_mon_exact.py"), str(lrat_dir)], check=True)

    print("\n=== [3/3] SHA-256 MANIFEST OF LRAT AUDIT ARTIFACTS ===")
    for p in [Q3 / "LRAT_MON_EXACT_PROOF.md", Q3 / "verify_lrat_mon_exact.py", Q3 / "emit_lrat_mon_all.cpp"]:
        if p.exists():
            print(f"  {hat.sha256_file(p)}  {p.name} ({p.stat().st_size} bytes)")
    lrat_files = sorted(lrat_dir.glob("*.lrat"))
    tot_bytes = sum(f.stat().st_size for f in lrat_files)
    # Deterministic combined SHA-256 over sorted filenames + contents
    import hashlib
    h = hashlib.sha256()
    for f in lrat_files:
        h.update(f.name.encode() + b"\n")
        h.update(f.read_bytes())
    print(f"  LRAT files: {len(lrat_files)}, total size: {tot_bytes:,} bytes, bundle SHA-256: {h.hexdigest()}")
    print("\nALL TIER-A LRAT MONOTONE AUDIT CHECKS PASSED WITH EXIT CODE 0!")


if __name__ == "__main__":
    main()
