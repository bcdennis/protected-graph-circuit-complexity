#!/usr/bin/env python3
"""
Standalone, zero-dependency Python verifier for Compositional Direct-Sum Potential P(A)
certificates on width-k protected ladders F_k (arbitrary width k >= 2, arbitrary-precision
integer masks, ZERO search, ZERO upper-bound heuristics, ZERO cograph/P4 base axiom).

Theorem Verified (Compositional Direct-Sum Potential P(A)):
  - P(1) = 0, and P(R) = |R| for every read-once monotone component R (5-line inductive proof).
  - Every declaration (code, target) certifies P(code) >= target for a single connected
    reduced core component `code` (every clause size >= 2, >= 3 clauses, every edge has an
    endpoint of graph-degree >= 2) using ONLY:
      (1) PIN_1(x = v): 1 + P*(code|_{x=v}) >= target
      (2) SPLIT_2(x):   2 + min(P*(code|_{x=0}), P*(code|_{x=1})) >= target
      (3) STRONG_FIRST_GATE:
          (3a) Internal First Gate (and Lemma 1 SPLIT_POL when mode == 2) on all pairs (x, y)
               and polarities (a, b) in {0, 1}^2 using P* >= target, AND
          (3b) Cross-Component Immunity: for every x in code and every a in {0, 1},
               max(P*(x=a) + 3, P*(x=1-a) + 2,
                   [if mode == 2: min(P*(x=a) + 4, P*(x=1-a) + 3)]) >= target.
  - By strong induction on total wires N, for every finite disjoint conjunction C_1 & ... & C_m
    of certified components, B(C_1 & ... & C_m) >= sum P(C_i) - 1.
  - In particular, P(F_k) >= expected_S + 1 certifies B(F_k) >= expected_S in the
    free-complement binary AND/OR basis (and hence in the counted binary AND/OR + unary NOT basis).
"""
import argparse
import gzip
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


class StrongDSVerifier:
    def __init__(self, k_env, mode):
        need(k_env >= 2, "k_env must be >= 2")
        need(mode in (10, 2), "mode must be 10 (pure Kupitz StrongDS) or 2 (StrongDS + SPLIT_POL)")
        self.k = k_env
        self.mode = mode
        self.use_split_pol = (mode == 2)
        self.v = 2 * k_env
        self.edges = [(2 * c, 2 * c + 1) for c in range(k_env)] + [
            (2 * c + s, 2 * c + s + 2) for c in range(k_env - 1) for s in range(2)
        ]
        self.edge_number = {e: i for i, e in enumerate(self.edges)}
        self.edge_wires = [1 << (self.v + i) for i in range(len(self.edges))]
        self.n = self.v + len(self.edges)
        self.priv_mask = (1 << self.v) - 1
        self.full = (1 << self.n) - 1
        self.endpoints = [(i,) for i in range(self.v)] + list(self.edges)
        self.P = {}
        self.rule_counts = {"PIN_1": 0, "SPLIT_2": 0, "STRONG_FIRST_GATE": 0}
        self.signed_cases = 0
        self.split_pol_cases = 0
        self.cross_checks = 0

    def full_ladder(self, width):
        need(1 <= width <= self.k, f"width {width} out of range 1..{self.k}")
        m = 0
        for c in range(width):
            m |= (1 << (2 * c)) | (1 << (2 * c + 1)) | self.edge_wires[self.edge_number[(2 * c, 2 * c + 1)]]
            if c + 1 < width:
                m |= self.edge_wires[self.edge_number[(2 * c, 2 * c + 2)]]
                m |= self.edge_wires[self.edge_number[(2 * c + 1, 2 * c + 3)]]
        return self.shift_canon(m)

    @lru_cache(maxsize=524288)
    def shift_canon(self, code):
        if not code:
            return 0
        wires = [b.bit_length() - 1 for b in bits(code)]
        cols = [u // 2 for idx in wires for u in self.endpoints[idx]]
        cmin, cmax = min(cols), max(cols)
        w = cmax - cmin + 1
        best = None
        for rev in (0, 1):
            for sw in (0, 1):
                out = 0
                for idx in wires:
                    ep = self.endpoints[idx]
                    if len(ep) == 1:
                        u = ep[0]
                        nc = (w - 1 - (u // 2 - cmin)) if rev else (u // 2 - cmin)
                        ns = (u % 2) ^ sw
                        out |= 1 << (2 * nc + ns)
                    else:
                        a, b2 = ep
                        na = 2 * ((w - 1 - (a // 2 - cmin)) if rev else (a // 2 - cmin)) + ((a % 2) ^ sw)
                        nb = 2 * ((w - 1 - (b2 // 2 - cmin)) if rev else (b2 // 2 - cmin)) + ((b2 % 2) ^ sw)
                        if na > nb:
                            na, nb = nb, na
                        out |= self.edge_wires[self.edge_number[(na, nb)]]
                if best is None or out < best:
                    best = out
        return best

    def rows_and_validate_core(self, code):
        """Verify `code` is a valid single connected reduced core component and return its clause rows."""
        need(0 < code <= self.full, f"invalid code {code}")
        r = [code & (1 << i) for i in range(self.v)]
        deg = [0] * self.v
        adj = [0] * self.v
        edges_in = []
        for idx, (u, w) in enumerate(self.edges):
            wire = self.edge_wires[idx]
            if wire & code:
                r[u] |= wire
                r[w] |= wire
                deg[u] += 1
                deg[w] += 1
                adj[u] |= 1 << w
                adj[w] |= 1 << u
                edges_in.append((u, w))
        pairs = tuple((i, row) for i, row in enumerate(r) if row)
        need(len(pairs) >= 3, f"core component must have >= 3 clauses: {hex(code)}")
        need(all(row.bit_count() >= 2 for _, row in pairs), f"unit clause in core: {hex(code)}")
        need(
            all((row & t) != t for i, row in pairs for j, t in pairs if i != j),
            f"subsumed clause in core: {hex(code)}",
        )
        need(len(edges_in) >= 2, f"core must have >= 2 edges: {hex(code)}")
        need(all(deg[u] > 1 or deg[w] > 1 for u, w in edges_in), f"isolated read-once edge in core: {hex(code)}")
        # Check single connected component over all active vertices!
        av = 0
        for i, _ in pairs:
            av |= 1 << i
        start = av & -av
        vis = start
        q = start
        while q:
            b = q & -q
            q ^= b
            u = b.bit_length() - 1
            nx = adj[u] & ~vis
            vis |= nx
            q |= nx
        need(vis == av, f"declaration is disconnected (must be a single connected core): {hex(code)}")
        return pairs

    def restrict_pstar(self, rows, x, setting):
        fixed = (
            [(v, r) for v, r in rows if not (x & r)]
            if setting
            else [(v, r & ~x) for v, r in rows]
        )
        need(bool(fixed) and all(r != 0 for _, r in fixed), "core restriction unexpectedly constant")
        prime = [
            (v, r)
            for v, r in fixed
            if not any(w != v and (r & t) == t and (r != t or w < v) for w, t in fixed)
        ]
        incidence = {}
        for v, r in prime:
            for wire in bits(r):
                incidence.setdefault(wire, []).append(v)
        support = sum(incidence)
        need(support != 0, "core restriction unexpectedly empty")
        private = 0
        shared = []
        degree = [0] * self.v
        for endpoints in incidence.values():
            if len(endpoints) == 1:
                private |= 1 << endpoints[0]
            else:
                need(
                    len(endpoints) == 2 and tuple(endpoints) in self.edge_number,
                    "unexpected multi-clause edge incidence",
                )
                a, b = endpoints
                shared.append((a, b))
                degree[a] += 1
                degree[b] += 1
        core_edges = []
        core = 0
        cv = 0
        for a, b in shared:
            if degree[a] == degree[b] == 1:
                continue
            w = self.edge_wires[self.edge_number[(a, b)]]
            core |= w
            cv |= (1 << a) | (1 << b)
            core_edges.append((a, b, w))
        nsupp = len(incidence)
        if not core:
            return support, nsupp
        core |= private & cv
        off = nsupp - core.bit_count()
        # Split core into connected components and sum previously proved P[comp] (default 0)!
        adj = [0] * self.v
        for a, b, _ in core_edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        rem = cv
        pstar = off
        while rem:
            st = rem & -rem
            vis = st
            q = st
            while q:
                b = q & -q
                q ^= b
                u = b.bit_length() - 1
                nx = adj[u] & ~vis
                vis |= nx
                q |= nx
            rem ^= vis
            cm = private & vis
            for a, b, w in core_edges:
                if (1 << a) & vis:
                    cm |= w
            ck = self.shift_canon(cm)
            pstar += self.P.get(ck, 0)
        return support, pstar

    def verify_node(self, code, target):
        key = self.shift_canon(code)
        need(target > 0, "target must be > 0")
        need(target > self.P.get(key, 0), f"non-increasing declaration for {hex(key)}: {target} <= {self.P.get(key, 0)}")
        rows = self.rows_and_validate_core(code)
        xs = list(bits(code))

        children = {}
        best_pin = -1
        best_split = -1
        for x in xs:
            z = self.restrict_pstar(rows, x, 0)
            o = self.restrict_pstar(rows, x, 1)
            children[x] = (z, o)
            best_pin = max(best_pin, 1 + max(z[1], o[1]))
            best_split = max(best_split, 2 + min(z[1], o[1]))

        if best_pin >= target:
            self.rule_counts["PIN_1"] += 1
            self.P[key] = target
            return
        if best_split >= target:
            self.rule_counts["SPLIT_2"] += 1
            self.P[key] = target
            return

        # Rule 3: STRONG_FIRST_GATE
        # (3b) Cross-Component Immunity for EVERY x in code and a in {0, 1}:
        for x in xs:
            for a in (0, 1):
                pa = children[x][a][1]
                pna = children[x][1 - a][1]
                xb = max(pa + 3, pna + 2)
                if self.use_split_pol:
                    xb = max(xb, min(pa + 4, pna + 3))
                need(xb >= target, f"Cross-Component Immunity failed on {hex(code)} target={target} x={x} a={a}: got {xb}")
                self.cross_checks += 1

        # (3a) Internal First Gate over all pairs (x, y) and polarities (cx, cy):
        for x, y in combinations(xs, 2):
            for cx, cy in product((0, 1), repeat=2):
                m = 1 + bool(children[y][cy][0] & x)
                q = 1 + bool(children[x][cx][0] & y)
                base_bd = max(
                    m + 1 + children[x][cx][1],
                    m + children[x][1 - cx][1],
                    q + 1 + children[y][cy][1],
                    q + children[y][1 - cy][1],
                )
                bd = base_bd
                if self.use_split_pol:
                    if m == 2:
                        bd = max(bd, min(children[x][cx][1] + 4, children[x][1 - cx][1] + 3))
                    if q == 2:
                        bd = max(bd, min(children[y][cy][1] + 4, children[y][1 - cy][1] + 3))
                    if base_bd < target <= bd:
                        self.split_pol_cases += 1
                need(bd >= target, f"unclosed internal first gate ({x},{cx},{y},{cy}) in {hex(code)} target={target}: got {bd}")
                self.signed_cases += 1

        self.rule_counts["STRONG_FIRST_GATE"] += 1
        self.P[key] = target


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", type=Path)
    args = ap.parse_args()
    raw = gzip.decompress(args.cert.read_bytes()).decode("ascii") if args.cert.suffix == ".gz" else args.cert.read_text("ascii")
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip()]
    # Header: k_env target_k expected_S mode count
    k_env, target_k, expected_S, mode, count = map(int, lines[0].split())
    need(len(lines) == count + 1, f"line count mismatch: {len(lines) - 1} != {count}")
    v = StrongDSVerifier(k_env, mode)
    for idx, ln in enumerate(lines[1:], start=1):
        code_hex, target_str = ln.split()
        code = int(code_hex, 16)
        target = int(target_str)
        v.verify_node(code, target)
        if idx % 20000 == 0:
            print(f"  verified {idx}/{count} declarations...", flush=True)

    root_key = v.full_ladder(target_k)
    got_P = v.P.get(root_key, 0)
    need(got_P >= expected_S + 1, f"root P(F_{target_k}) = {got_P} < {expected_S + 1}")
    print(
        f"VERIFIED OK: StrongDS(mode={mode}, k_env={k_env}), "
        f"P(F_{target_k}) >= {got_P} => B(F_{target_k}) = S({target_k}) >= {got_P - 1} (expected >= {expected_S})"
    )
    print(f"  Declarations: {count} (unique connected cores: {len(v.P)})")
    print(f"  Rules: {v.rule_counts}")
    print(
        f"  Internal first-gate cases: {v.signed_cases} (SPLIT_POL used: {v.split_pol_cases}), "
        f"Cross-component immunity checks: {v.cross_checks}"
    )


if __name__ == "__main__":
    main()
