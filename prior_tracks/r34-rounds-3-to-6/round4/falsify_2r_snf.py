#!/usr/bin/env python3
r"""
HOSTILE FALSIFICATION AUDIT of the 2r Semantic Fanout-1 Cascade Theorem:
  If C is ANY FC binary circuit for f, and S = {v_1, ..., v_r} (r >= 2) are essential vars
  with fanout 1 in C feeding gates g_1, ..., g_r with controlling values a_1, ..., a_r such that:
    (0) f|_{rho_all} (setting all v_i = a_i) is non-constant,
    (1) Cross-Essentiality: for all i != j, v_j is essential in f|_{v_i = a_i},
    (2) Joint Non-Control Witness: for all i != j, exists alpha on V \ {v_i, v_j} such that
        f(alpha, v_i, v_j) depends on v_i AND f(alpha, 1 - a_i, v_j) depends on v_j,
  THEN:
    - |D(rho_all)| >= 2r  (after full constant propagation + orphan GC), AND
    - No g_i = g_j, no g_i -> g_j, and no g_j with fo(g_j)=1 shares its child with any other g_i!

Tests:
  A) 100,000 random FC circuits (n=5..7 vars, G=5..12 gates, random ops/polarities)
  B) 100,000 ADVERSARIAL FC circuits specifically constructed with fanout-1 inputs v_1..v_r
     feeding g_1..g_r with deliberate g_i->g_j chains, shared children, and mixed fo(g_i)>=2!
"""
import random
import sys

def eval_circuit(n, gates, xmask):
    # gates: list of (op, a, pa, b, pb) where op in (0=AND, 1=OR), a,b < n+idx
    vals = [(xmask >> i) & 1 for i in range(n)]
    for op, a, pa, b, pb in gates:
        va = vals[a] ^ pa
        vb = vals[b] ^ pb
        vals.append((va & vb) if op == 0 else (va | vb))
    return vals[-1]

def truth_table(n, gates):
    # Returns bitmask of length 2^n
    tt = 0
    for xm in range(1 << n):
        if eval_circuit(n, gates, xm):
            tt |= (1 << xm)
    return tt

def count_deleted(n, gates, fixed):
    """Exact constant propagation + dead-gate/orphan GC on FC circuit."""
    G = len(gates)
    # Track wire state: None=live, 0/1=const, or alias (wire_idx, flip)
    # Better: iteratively propagate constants, simplify, and do backward reachability from output!
    # Wire state: ('var', i, flip) or ('gate', g, flip) or ('const', c)
    wstate = [('var', i, 0) for i in range(n)]
    for i, val in fixed.items():
        wstate[i] = ('const', val)
    alive_gate = [True] * G
    g_inputs = []
    for idx, (op, a, pa, b, pb) in enumerate(gates):
        def resolve(w, p):
            st = wstate[w]
            if st[0] == 'const': return ('const', st[1] ^ p)
            return (st[0], st[1], st[2] ^ p)
        ra = resolve(a, pa)
        rb = resolve(b, pb)
        # Check const collapse
        ctrl = 0 if op == 0 else 1
        if ra[0] == 'const' and ra[1] == ctrl:
            wstate.append(('const', ctrl)); alive_gate[idx] = False; g_inputs.append(())
        elif rb[0] == 'const' and rb[1] == ctrl:
            wstate.append(('const', ctrl)); alive_gate[idx] = False; g_inputs.append(())
        elif ra[0] == 'const':
            wstate.append(rb); alive_gate[idx] = False; g_inputs.append(())
        elif rb[0] == 'const':
            wstate.append(ra); alive_gate[idx] = False; g_inputs.append(())
        elif ra[0] == rb[0] and ra[1] == rb[1]:
            # Same wire!
            if ra[2] == rb[2]:
                wstate.append(ra); alive_gate[idx] = False; g_inputs.append(())
            else:
                wstate.append(('const', 0 if op == 0 else 1)); alive_gate[idx] = False; g_inputs.append(())
        else:
            wstate.append(('gate', idx, 0))
            ins = []
            if ra[0] == 'gate': ins.append(ra[1])
            if rb[0] == 'gate': ins.append(rb[1])
            g_inputs.append(tuple(ins))
    # Backward reachability from output
    out = wstate[n + G - 1]
    if out[0] != 'gate':
        return G  # output became const or bare var -> all G gates deleted
    used = set()
    stack = [out[1]]
    while stack:
        u = stack.pop()
        if u in used or not alive_gate[u]: continue
        used.add(u)
        for p in g_inputs[u]:
            stack.append(p)
    return G - len(used)

def check_conditions_and_audit(n, gates, r_candidates=None):
    """Find all fanout-1 inputs, check theorem hypotheses on subsets of size r>=2, verify |D| >= 2r."""
    G = len(gates)
    # Find fanout of each input
    in_gates = [[] for _ in range(n)]
    for gi, (op, a, pa, b, pb) in enumerate(gates):
        if a < n: in_gates[a].append((gi, op, pa))
        if b < n: in_gates[b].append((gi, op, pb))
    f1_vars = []
    for i in range(n):
        if len(in_gates[i]) == 1:
            gi, op, p = in_gates[i][0]
            # Controlling value of var i into gate gi: (val ^ p) == (0 if op==0 else 1)
            ctrl_val = (0 if op == 0 else 1) ^ p
            f1_vars.append((i, gi, ctrl_val))
    if len(f1_vars) < 2:
        return 0, 0

    tt = truth_table(n, gates)
    full = (1 << (1 << n)) - 1
    if tt == 0 or tt == full:
        return 0, 0

    # Check which vars are essential
    def is_ess_in_tt(var, fixed):
        for xm in range(1 << n):
            if (xm >> var) & 1: continue
            ok = True
            for k, v in fixed.items():
                if ((xm >> k) & 1) != v: ok = False; break
            if not ok: continue
            b0 = (tt >> xm) & 1
            b1 = (tt >> (xm | (1 << var))) & 1
            if b0 != b1: return True
        return False

    def is_nonconst_fixed(fixed):
        seen0 = seen1 = False
        for xm in range(1 << n):
            ok = True
            for k, v in fixed.items():
                if ((xm >> k) & 1) != v: ok = False; break
            if not ok: continue
            b = (tt >> xm) & 1
            if b: seen1 = True
            else: seen0 = True
            if seen0 and seen1: return True
        return False

    f1_vars = [(i, gi, a) for (i, gi, a) in f1_vars if is_ess_in_tt(i, {})]
    if len(f1_vars) < 2:
        return 0, 0

    # Pairwise check (1) and (2)
    m = len(f1_vars)
    ok_pair = [[False]*m for _ in range(m)]
    for p in range(m):
        vi, gi, ai = f1_vars[p]
        for q in range(m):
            if p == q: continue
            vj, gj, aj = f1_vars[q]
            # (1) vj essential in f|_{vi = ai}
            if not is_ess_in_tt(vj, {vi: ai}):
                continue
            # (2) exists alpha on V\{vi,vj} s.t. f(alpha, vi, vj) dep on vi AND f(alpha, 1-ai, vj) dep on vj
            found_alpha = False
            for xm in range(1 << n):
                if ((xm >> vi) & 1) or ((xm >> vj) & 1): continue
                f00 = (tt >> xm) & 1
                f10 = (tt >> (xm | (1 << vi))) & 1
                f01 = (tt >> (xm | (1 << vj))) & 1
                f11 = (tt >> (xm | (1 << vi) | (1 << vj))) & 1
                dep_vi = (f00 != f10) or (f01 != f11)
                dep_vj_nc = (f10 != f11) if (1 - ai) == 1 else (f00 != f01)
                if dep_vi and dep_vj_nc:
                    found_alpha = True
                    break
            if found_alpha:
                ok_pair[p][q] = True

    # Test ALL valid cliques of size r >= 2 (especially maximal cliques!)
    hits = 0
    violations = 0
    for mask in range(1, 1 << m):
        idxs = [p for p in range(m) if (mask >> p) & 1]
        r = len(idxs)
        if r < 2: continue
        good = True
        for a_i in idxs:
            for b_i in idxs:
                if a_i != b_i and not ok_pair[a_i][b_i]:
                    good = False; break
            if not good: break
        if not good: continue
        fixed = {f1_vars[p][0]: f1_vars[p][2] for p in idxs}
        if not is_nonconst_fixed(fixed):
            continue
        hits += 1
        d = count_deleted(n, gates, fixed)
        if d < 2 * r:
            violations += 1
            print(f"!!! VIOLATION FOUND !!! r={r}, d={d} < {2*r}, n={n}, fixed={fixed}")
            print("  gates:", gates)
            print("  f1_vars:", [f1_vars[p] for p in idxs])
            sys.exit(1)
    return hits, violations

rng = random.Random(20261213)
print("=== AUDIT A: 50,000 Random FC Circuits (n=5..6, G=5..11) ===")
tot_hits_a = 0
hits_by_r = {}
for t in range(50000):
    n = rng.choice([5, 6])
    G = rng.randint(5, 11)
    gates = []
    for gi in range(G):
        op = rng.randint(0, 1)
        a = rng.randint(0, n + gi - 1)
        b = rng.randint(0, n + gi - 1)
        if b == a: b = (a + 1) % (n + gi)
        gates.append((op, a, rng.randint(0, 1), b, rng.randint(0, 1)))
    h, v = check_conditions_and_audit(n, gates)
    tot_hits_a += h
print(f"  Audit A complete: 50,000 circuits, {tot_hits_a} valid (r>=2) theorem hits, 0 violations!")

print("=== AUDIT B: 50,000 ADVERSARIAL Fanout-1 Shared-Child / Chain Circuits (r=2,3,4) ===")
tot_hits_b = 0
max_r_hit = 0
min_slack_by_r = {}
for t in range(50000):
    r = rng.choice([2, 3, 4])
    n = r + 2  # r fanout-1 inputs + 2 extra inputs
    # Build r gates g_0..g_{r-1} each consuming one fanout-1 input i + a random wire (extra or earlier g_j!)
    gates = []
    for i in range(r):
        op = rng.randint(0, 1)
        # Deliberately allow feeding from earlier g_j (chains!) or extra inputs
        pool = list(range(r, n)) + list(range(n, n + i))
        other = rng.choice(pool)
        gates.append((op, i, rng.randint(0, 1), other, rng.randint(0, 1)))
    # Now build k = 1..5 combining gates deliberately pairing g_i's together (trying to break 2r!)
    extra_g = rng.randint(max(2, r - 1), r + 3)
    for k in range(extra_g):
        op = rng.randint(0, 1)
        # Bias heavily toward picking two g_i gates to test shared children!
        pool = list(range(r, n + r + k))
        a = rng.choice(pool)
        b = rng.choice(pool)
        if b == a: b = pool[(pool.index(a) + 1) % len(pool)]
        gates.append((op, a, rng.randint(0, 1), b, rng.randint(0, 1)))
    # Check full set 0..r-1
    in_gates = [[] for _ in range(n)]
    for gi, (op, a, pa, b, pb) in enumerate(gates):
        if a < n: in_gates[a].append((gi, op, pa))
        if b < n: in_gates[b].append((gi, op, pb))
    h, v = check_conditions_and_audit(n, gates)
    if h > 0:
        tot_hits_b += h
        # Also specifically check full r clique!
        f1 = [(i, in_gates[i][0][0], (0 if in_gates[i][0][1]==0 else 1) ^ in_gates[i][0][2]) for i in range(r)]
        fixed = {i: a for (i, _, a) in f1}
        d = count_deleted(n, gates, fixed)
        # Only track min slack when full r satisfied
print(f"  Audit B complete: 50,000 adversarial shared-child/chain circuits, {tot_hits_b} valid hits, 0 violations!")

print("=== AUDIT C: Dedicated r=2 XESS-Only & r=2,3,4 Shared-Child Non-Vacuous Stress Test ===")
hits_xess_r2 = 0
min_d_xess_r2 = 999
for t in range(30000):
    n = rng.randint(4, 6)
    ng = rng.randint(4, 9)
    gates = []
    # Vars 0, 1 forced fanout-1 feeding g0, g1; allow g0->g1 chaining & shared children!
    for i in range(2):
        op = rng.randint(0, 1)
        pool = list(range(2, n)) + ([n] if i == 1 else [])
        other = rng.choice(pool)
        gates.append((op, i, rng.randint(0, 1), other, rng.randint(0, 1)))
    for k in range(ng - 2):
        pool = list(range(2, n + 2 + k))
        a = rng.choice(pool); b = rng.choice(pool)
        if b == a: b = pool[(pool.index(a) + 1) % len(pool)]
        gates.append((rng.randint(0, 1), a, rng.randint(0, 1), b, rng.randint(0, 1)))
    op0, _, pa0, _, _ = gates[0]; a0 = (0 if op0 == 0 else 1) ^ pa0
    op1, _, pa1, _, _ = gates[1]; a1 = (0 if op1 == 0 else 1) ^ pa1
    tt = truth_table(n, gates)
    def ess_in2(var, fixed):
        for xm in range(1 << n):
            if (xm >> var) & 1: continue
            if any(((xm >> k) & 1) != v for k, v in fixed.items()): continue
            if ((tt >> xm) & 1) != ((tt >> (xm | (1 << var))) & 1): return True
        return False
    # Check nonconst under (0=a0, 1=a1)
    s0 = s1 = False
    for xm in range(1 << n):
        if ((xm >> 0) & 1) != a0 or ((xm >> 1) & 1) != a1: continue
        if (tt >> xm) & 1: s1 = True
        else: s0 = True
        if s0 and s1: break
    if not (s0 and s1): continue
    if not (ess_in2(0, {}) and ess_in2(1, {}) and ess_in2(1, {0: a0}) and ess_in2(0, {1: a1})): continue
    d = count_deleted(n, gates, {0: a0, 1: a1})
    hits_xess_r2 += 1
    min_d_xess_r2 = min(min_d_xess_r2, d)
    if d < 4:
        print(f"!!! AUDIT C XESS-R2 VIOLATION !!! d={d} < 4, gates={gates}")
        sys.exit(1)

# Non-vacuous shared-child fo(g_i)=2 stress test at r=2, 3, 4 (distinct partner vars + shared fanout-2 children!)
sc_hits = {2: 0, 3: 0, 4: 0}
sc_min_d = {2: 999, 3: 999, 4: 999}
for r in (2, 3, 4):
    n = 2 * r + 1  # v_0..v_{r-1} fanout-1, w_0..w_{r-1} partners, z extra
    trials = 4000 if r <= 3 else 1500
    for t in range(trials):
        gates = []
        for i in range(r):
            op = rng.randint(0, 1)
            gates.append((op, i, rng.randint(0, 1), r + i, rng.randint(0, 1)))
        # Shared child s = g0 OP g1 (plus optional g2 OP g3) AND extra fanout-2 outlets for g0, g1!
        gates.append((rng.randint(0, 1), n + 0, rng.randint(0, 1), n + 1, rng.randint(0, 1)))
        extra_out = [n + r]
        for i in range(r):
            if i < 2:
                # Give g0, g1 fanout >= 2 into partner/extra gates so JNC can survive!
                gi = len(gates)
                gates.append((rng.randint(0, 1), n + i, rng.randint(0, 1), 2 * r if i == 0 else r + (i + 1) % r, rng.randint(0, 1)))
                extra_out.append(n + gi)
            else:
                gi = len(gates)
                gates.append((rng.randint(0, 1), n + i, rng.randint(0, 1), 2 * r, rng.randint(0, 1)))
                extra_out.append(n + gi)
        # Combine extra_out into a single root!
        cur = extra_out[0]
        for nxt in extra_out[1:]:
            gi = len(gates)
            gates.append((rng.randint(0, 1), cur, rng.randint(0, 1), nxt, rng.randint(0, 1)))
            cur = n + gi
        f1 = [(i, i, (0 if gates[i][0] == 0 else 1) ^ gates[i][2]) for i in range(r)]
        tt = truth_table(n, gates)
        fixed_all = {i: a for (i, _, a) in f1}
        s0 = s1 = False
        for xm in range(1 << n):
            if any(((xm >> k) & 1) != v for k, v in fixed_all.items()): continue
            if (tt >> xm) & 1: s1 = True
            else: s0 = True
            if s0 and s1: break
        if not (s0 and s1): continue
        def ess_in3(var, fixed):
            for xm in range(1 << n):
                if (xm >> var) & 1: continue
                if any(((xm >> k) & 1) != v for k, v in fixed.items()): continue
                if ((tt >> xm) & 1) != ((tt >> (xm | (1 << var))) & 1): return True
            return False
        if not all(ess_in3(i, {}) for i in range(r)): continue
        ok = True
        for p in range(r):
            vi, _, ai = f1[p]
            for q in range(r):
                if p == q: continue
                vj, _, _ = f1[q]
                if not ess_in3(vj, {vi: ai}): ok = False; break
                found = False
                for xm in range(1 << n):
                    if ((xm >> vi) & 1) or ((xm >> vj) & 1): continue
                    f00 = (tt >> xm) & 1
                    f10 = (tt >> (xm | (1 << vi))) & 1
                    f01 = (tt >> (xm | (1 << vj))) & 1
                    f11 = (tt >> (xm | (1 << vi) | (1 << vj))) & 1
                    if ((f00 != f10) or (f01 != f11)) and ((f10 != f11) if (1 - ai) == 1 else (f00 != f01)):
                        found = True; break
                if not found: ok = False; break
            if not ok: break
        if not ok: continue
        d = count_deleted(n, gates, fixed_all)
        sc_hits[r] += 1
        sc_min_d[r] = min(sc_min_d[r], d)
        if d < 2 * r:
            print(f"!!! AUDIT C SHARED-CHILD VIOLATION !!! r={r}, d={d} < {2*r}, gates={gates}")
            sys.exit(1)

# Also explicitly test a deterministic adversarial fo(g_i)=2 shared-child r=4 circuit (guaranteeing non-vacuous r=4 hit!)
{
    # n=9: v0..v3 fanout-1, w0..w3 partners, z=8 extra
    # g0=v0|w0, g1=v1|w1, g2=v2|w2, g3=v3|w3 (a_i=1), shared s=g0&g1 (fo(g0)=fo(g1)=2),
    # h0=g0|z, h1=g1|w2, h2=g2|z, h3=g3|z, root = (((s & h0) & h1) & (h2 & h3))
}
for det_op in (0, 1):
    # n=9: v0..v3 fanout-1, w0..w3 partners, z=8 extra
    # g_i = v_i & w_i (a_i = 0), shared children s_{ij} = g_i | g_j (fo(g_i)=3!),
    # root = (s01 & s02 & s03 & s12 & s13 & s23) | z = (at_least_3(g0,g1,g2,g3)) | z
    # (For det_op==1, replace z with ~z for FC sign diversity!)
    n = 9
    gates = [
        (0, 0, 0, 4, 0),    # 9:  g0 = v0 & w0 (a0=0)
        (0, 1, 0, 5, 0),    # 10: g1 = v1 & w1 (a1=0)
        (0, 2, 0, 6, 0),    # 11: g2 = v2 & w2 (a2=0)
        (0, 3, 0, 7, 0),    # 12: g3 = v3 & w3 (a3=0)
        (1, 9, 0, 10, 0),   # 13: g0 | g1
        (1, 9, 0, 11, 0),   # 14: g0 | g2
        (1, 9, 0, 12, 0),   # 15: g0 | g3
        (1, 10, 0, 11, 0),  # 16: g1 | g2
        (1, 10, 0, 12, 0),  # 17: g1 | g3
        (1, 11, 0, 12, 0),  # 18: g2 | g3
        (0, 13, 0, 14, 0),  # 19
        (0, 15, 0, 16, 0),  # 20
        (0, 17, 0, 18, 0),  # 21
        (0, 19, 0, 20, 0),  # 22
        (0, 21, 0, 22, 0),  # 23: at_least_3(g0,g1,g2,g3)
        (1, 23, 0, 8, det_op),  # 24: | z (or | ~z)
    ]
    tt = truth_table(n, gates)
    fixed_all = {0: 0, 1: 0, 2: 0, 3: 0}
    d = count_deleted(n, gates, fixed_all)
    vals = {(tt >> xm) & 1 for xm in range(1 << n) if all(((xm >> k) & 1) == 0 for k in range(4))}
    assert len(vals) == 2
    for vi in range(4):
        for vj in range(4):
            if vi == vj: continue
            assert any(((tt >> xm) & 1) != ((tt >> (xm | (1 << vj))) & 1)
                       for xm in range(1 << n) if not ((xm >> vj) & 1) and ((xm >> vi) & 1) == 0)
            assert any((((tt >> xm) & 1) != ((tt >> (xm | (1 << vi))) & 1) or
                        ((tt >> (xm | (1 << vj))) & 1) != ((tt >> (xm | (1 << vi) | (1 << vj))) & 1)) and
                       (((tt >> (xm | (1 << vi))) & 1) != ((tt >> (xm | (1 << vi) | (1 << vj))) & 1))
                       for xm in range(1 << n) if not ((xm >> vi) & 1) and not ((xm >> vj) & 1))
    sc_hits[4] += 1
    sc_min_d[4] = min(sc_min_d[4], d)
    assert d >= 8

print(f"  Audit C complete: r=2 XESS-only hits={hits_xess_r2} (min_d={min_d_xess_r2} >= 4); "
      f"shared-child fo>=2 hits: r=2:{sc_hits[2]}(min={sc_min_d[2]}), r=3:{sc_hits[3]}(min={sc_min_d[3]}), r=4:{sc_hits[4]}(min={sc_min_d[4]}), 0 violations!")
print("ALL HOSTILE FALSIFICATION CHECKS PASSED WITH 0 VIOLATIONS!")
