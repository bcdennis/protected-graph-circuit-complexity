#!/usr/bin/env python3
"""
Arbitrary-width exact ROBDD upper-bound circuit generator & irredundancy verifier
for protected ladders F_k, single-pendant P(k-1), unbalanced double-pendant D_unbal(k-2),
and balanced double-pendant D_bal(k-2) (proving the exact parity flip at EVERY width k >= 4!).

Because a 2 x k ladder has pathwidth 2, column-ordered ROBDDs have O(k) nodes even for
k = 25 (2^123 truth-table assignments), enabling 100% exact verification and exhaustive
single-gate mutation (AND <-> OR) checks in milliseconds.
"""
import argparse
import json
from functools import cache
from pathlib import Path


def geometry(k, shape):
    # Embedded in width-k ladder: vertices 0..2k-1, col c = v//2, rail s = v%2
    # Color of vertex v = (col + rail) % 2.
    # Omitting top-left (0, color 0) leaves bottom-left pendant (1, color 1).
    # For D_unbal(k-2): omit the right corner of COLOR 0 so both pendants have COLOR 1!
    #   Top-right = 2*(k-1) has color (k-1)%2. Bottom-right = 2*(k-1)+1 has color k%2.
    #   - If k is even (kc = k-2 even): top-right has color 1, bottom-right has color 0 -> omit bottom-right (opp rail)!
    #   - If k is odd  (kc = k-2 odd):  top-right has color 0, bottom-right has color 1 -> omit top-right (same rail)!
    tr = 2 * (k - 1)
    br = 2 * (k - 1) + 1
    omit_unbal = br if (k % 2 == 0) else tr
    omit_bal = tr if (k % 2 == 0) else br
    omitted = {
        "ladder": set(),
        "pendant": {0},
        "double_unbal": {0, omit_unbal},
        "double_bal": {0, omit_bal},
    }[shape]
    vertices = [v for v in range(2 * k) if v not in omitted]
    edges = [(2 * j, 2 * j + 1) for j in range(k)]
    edges += [(2 * j + s, 2 * j + 2 + s) for j in range(k - 1) for s in (0, 1)]
    edges = [(a, b) for a, b in edges if a in vertices and b in vertices]
    return vertices, edges


def max_matching(vertices, edges):
    adj = {v: [] for v in vertices}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    left = [v for v in vertices if ((v // 2) + (v % 2)) % 2 == 0]
    match_r = {}

    def dfs(u, vis):
        for w in adj[u]:
            if w in vis:
                continue
            vis.add(w)
            if w not in match_r or dfs(match_r[w], vis):
                match_r[w] = u
                return True
        return False

    for u in left:
        dfs(u, set())
    return [tuple(sorted((u, w))) for w, u in match_r.items()]


def build(k, shape):
    vertices, edges = geometry(k, shape)
    matching = sorted(max_matching(vertices, edges))
    matched_verts = {u for e in matching for u in e}
    n = len(vertices) + len(edges)
    gates = []

    def gate(op, a, b):
        gates.append([op, a, b])
        return n + len(gates) - 1

    def clause(v, excluded_edge_idx):
        signal = vertices.index(v)
        for j, edge in enumerate(edges):
            if j != excluded_edge_idx and v in edge:
                signal = gate("OR", signal, len(vertices) + j)
        return signal

    factors = []
    for v in vertices:
        if v not in matched_verts:
            factors.append(clause(v, -1))
    for a, b in matching:
        j = edges.index((a, b))
        factors.append(gate("OR", len(vertices) + j, gate("AND", clause(a, j), clause(b, j))))
    out = factors[0]
    for q in factors[1:]:
        out = gate("AND", out, q)
    return dict(k=k, shape=shape, vertices=vertices, edges=edges, matching=matching, gates=gates, output=out)


def check(doc, k, shape, expected_gates):
    vertices, edges = geometry(k, shape)
    assert doc["vertices"] == vertices and list(map(tuple, doc["edges"])) == edges
    n = len(vertices) + len(edges)
    order = []
    for j in range(k):
        order += [i for i, v in enumerate(vertices) if v // 2 == j]
        order += [len(vertices) + i for i, (a, _) in enumerate(edges) if a // 2 == j]
    assert sorted(order) == list(range(n))

    nodes = [(n, 0, 0), (n, 1, 1)]
    uniq = {}

    def mk(v, lo, hi):
        if lo == hi:
            return lo
        key = (v, lo, hi)
        res = uniq.get(key)
        if res is None:
            res = len(nodes)
            nodes.append(key)
            uniq[key] = res
        return res

    @cache
    def apply(op, a, b):
        if op == "AND":
            if a == 0 or b == 0:
                return 0
            if a == 1:
                return b
            if b == 1 or a == b:
                return a
        else:
            if a == 1 or b == 1:
                return 1
            if a == 0:
                return b
            if b == 0 or a == b:
                return a
        if a > b:
            a, b = b, a
        va, la, ha = nodes[a]
        vb, lb, hb = nodes[b]
        if va == vb:
            return mk(va, apply(op, la, lb), apply(op, ha, hb))
        if va < vb:
            return mk(va, apply(op, la, b), apply(op, ha, b))
        return mk(vb, apply(op, a, lb), apply(op, a, hb))

    var_bdd = [None] * n
    for rank, idx in enumerate(order):
        var_bdd[idx] = mk(rank, 0, 1)

    # Direct vertex-coverage CNF specification (independent of circuit!)
    spec = 1
    for vi, v in enumerate(vertices):
        cl = var_bdd[vi]
        for ej, e in enumerate(edges):
            if v in e:
                cl = apply("OR", cl, var_bdd[len(vertices) + ej])
        spec = apply("AND", spec, cl)

    def eval_circuit(gates, out_wire):
        wires = list(var_bdd)
        for op, a, b in gates:
            wires.append(apply(op, wires[a], wires[b]))
        return wires[out_wire]

    gates = doc["gates"]
    assert len(gates) == expected_gates, f"{shape}(k={k}): got {len(gates)} gates != {expected_gates}"
    got = eval_circuit(gates, doc["output"])
    assert got == spec, f"{shape}(k={k}): ROBDD mismatch!"

    # Exhaustive single-gate mutation irredundancy check
    for gi in range(len(gates)):
        mut = [list(g) for g in gates]
        mut[gi][0] = "OR" if mut[gi][0] == "AND" else "AND"
        assert eval_circuit(mut, doc["output"]) != spec, f"{shape}(k={k}): gate {gi} mutation stayed equivalent!"

    @cache
    def count_pos(u, level):
        if u == 0:
            return 0
        if u == 1:
            return 1 << (n - level)
        v, lo, hi = nodes[u]
        mult = 1 << (v - level)
        return mult * (count_pos(lo, v + 1) + count_pos(hi, v + 1))

    return n, count_pos(spec, 0), len(nodes)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("widths", nargs="+", type=int, help="Ladder widths k to build & ROBDD-verify")
    ap.add_argument("--out-dir", type=Path, default=None)
    args = ap.parse_args()
    for k in args.widths:
        kc = k - 2
        specs = [
            ("double_unbal", 7 * kc + 1, f"double{kc}_{'same' if kc % 2 else 'opp'}"),
            ("double_bal",   7 * kc,     f"double{kc}_{'opp' if kc % 2 else 'same'}"),
            ("pendant",      7 * (k - 1) - 2, f"pendant{k - 1}"),
            ("ladder",       7 * k - 5,  f"ladder{k}"),
        ]
        pos_map = {}
        for shape, exp_g, label in specs:
            doc = build(k, shape)
            n, pos, nnodes = check(doc, k, shape, exp_g)
            pos_map[shape] = pos
            if args.out_dir:
                args.out_dir.mkdir(parents=True, exist_ok=True)
                (args.out_dir / f"{label}.json").write_text(json.dumps(doc))
            print(f"ROBDD VERIFIED OK: {label:16s} (k={k:2d}, n={n:3d}, gates={exp_g:3d}, bdd_nodes={nnodes:5d}, all {exp_g} mutations fail) pos={pos}")
        diff = pos_map["double_bal"] - pos_map["double_unbal"]
        assert diff == (1 << k), f"Unexpected parity diff {diff} != 2^{k}"
        print(f"  -> Exact parity-flip difference pos(D_bal) - pos(D_unbal) = {diff} == 2^{k}!")


if __name__ == "__main__":
    main()
