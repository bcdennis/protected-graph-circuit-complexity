#!/usr/bin/env python3
"""
Hostile Adversarial Falsification Suite (380,000 General Free-Complement U_2 Circuits)
for the General U_2 Infinite R34 Ladder Theorem: B(F_k) = 7k - 5 for ALL k >= 1!

Tests ALL 4 atomic U_2 claims on general U_2 circuits (all 8 non-linear binary gates
((a^pa) & (b^pb)) ^ pc with arbitrary free negations on inputs, internal wires, and output):
  (1) Global U_2 Output-Mask Surgery on |A_top,Z2(C)| (and |A_top,Z(C)|)
  (2) General U_2 fo(p) >= 2 Deletion Bounds on minimal gate g* of G_P(C):
      - (2a) controlling value a=0 => |D(p=0)| >= 3
      - (2b) controlling value a=1 => |D(p=0)| >= 3 OR |D(p=1)| >= 4 (SPLIT_POL)
  (3) Triple-Kill Lemma U3 (g_E elimination on A_1 = {xg=1, ewp=1, tg=1}):
      EITHER |D(xg=1)| >= 3, OR |D(ewp=1)| >= 3, OR |D(A_1)| >= 6!
  (4) Triple-Kill Lemma U4 (g_R elimination on A_2 = {r=1, ewp=1, u=0}):
      EITHER |D(ewp=1)| >= 3, OR |D(u=0)| >= 3, OR |D(A_2)| >= 6!

Exit code 0 iff 0 VIOLATIONS across all 380,000 circuits AND high non-vacuous tight hit counts!
"""

import random
import sys


def eval_u2_dag(n, gates, out_wire, out_neg):
    N = 1 << n
    full = (1 << N) - 1
    vals = {}
    for i in range(n):
        v = 0
        period = 1 << (i + 1)
        half = 1 << i
        block = ((1 << half) - 1) << half
        for base in range(0, N, period):
            v |= block << base
        vals[i] = v

    def get(u):
        if u in vals:
            return vals[u]
        a, pa, b, pb, pc = gates[u - n]
        va = get(a)
        vb = get(b)
        if pa:
            va = full ^ va
        if pb:
            vb = full ^ vb
        res = va & vb
        if pc:
            res = full ^ res
        vals[u] = res
        return res

    res = get(out_wire)
    return (full ^ res) if out_neg else res, vals


def is_acyclic(n, gates):
    num = n + len(gates)
    st = [0] * num

    def dfs(u):
        if u < n:
            return True
        if st[u] == 1:
            return False
        if st[u] == 2:
            return True
        st[u] = 1
        a, _, b, _, _ = gates[u - n]
        if not dfs(a) or not dfs(b):
            return False
        st[u] = 2
        return True

    for u in range(n, num):
        if st[u] == 0 and not dfs(u):
            return False
    return True


def is_irredundant_u2(n, gates, out_wire, out_neg, tt, vals):
    N = 1 << n
    full = (1 << N) - 1
    reach = {out_wire}
    stk = [out_wire]
    while stk:
        u = stk.pop()
        if u >= n:
            a, _, b, _, _ = gates[u - n]
            for w in (a, b):
                if w not in reach:
                    reach.add(w)
                    stk.append(w)
    if len(reach - set(range(n))) < len(gates):
        return False
    fo = {}
    for gi, (a, _, b, _, _) in enumerate(gates):
        gid = n + gi
        vg, va, vb = vals[gid], vals[a], vals[b]
        if vg in (0, full, va, full ^ va, vb, full ^ vb):
            return False
        fo[a] = fo.get(a, 0) + 1
        fo[b] = fo.get(b, 0) + 1
    for gi, (a, _, b, _, _) in enumerate(gates):
        if b >= n and fo.get(b, 0) == 1:
            ba, _, bb, _, _ = gates[b - n]
            if ba == a or bb == a:
                return False
        if a >= n and fo.get(a, 0) == 1:
            aa, _, ab, _, _ = gates[a - n]
            if aa == b or ab == b:
                return False
    return True


def count_deleted_u2(n, gates, out_wire, out_neg, assign):
    num = n + len(gates)
    order = []
    vis = set()

    def dfs(u):
        if u < n or u in vis:
            return
        vis.add(u)
        a, _, b, _, _ = gates[u - n]
        dfs(a)
        dfs(b)
        order.append(u)

    for u in range(n, num):
        dfs(u)

    wire = {}
    for i in range(n):
        if i in assign:
            wire[i] = ("C", assign[i])
        else:
            wire[i] = ("W", i, 0)

    deleted = 0
    for gid in order:
        a, pa, b, pb, pc = gates[gid - n]
        wa = wire[a]
        wb = wire[b]
        ea = ("C", wa[1] ^ pa) if wa[0] == "C" else ("W", wa[1], wa[2] ^ pa)
        eb = ("C", wb[1] ^ pb) if wb[0] == "C" else ("W", wb[1], wb[2] ^ pb)
        if ea[0] == "C" or eb[0] == "C":
            deleted += 1
            if ea == ("C", 0) or eb == ("C", 0):
                wire[gid] = ("C", pc)
            elif ea == ("C", 1):
                wire[gid] = ("C", eb[1] ^ pc) if eb[0] == "C" else ("W", eb[1], eb[2] ^ pc)
            else:
                wire[gid] = ("C", ea[1] ^ pc) if ea[0] == "C" else ("W", ea[1], ea[2] ^ pc)
        elif ea[1] == eb[1]:
            deleted += 1
            if ea[2] == eb[2]:
                wire[gid] = ("W", ea[1], ea[2] ^ pc)
            else:
                wire[gid] = ("C", pc)
        else:
            wire[gid] = ("W", gid, 0)
    return deleted, (wire[out_wire][0] == "C")


def restrict_tt(n, tt, assign):
    N = 1 << n
    first = None
    for x in range(N):
        ok = True
        for v, val in assign.items():
            if ((x >> v) & 1) != val:
                ok = False
                break
        if not ok:
            continue
        b = (tt >> x) & 1
        if first is None:
            first = b
        elif b != first:
            return True
    return False


def dep_under(n, tt, v, assign):
    N = 1 << n
    bit = 1 << v
    for x in range(N):
        if x & bit:
            continue
        ok = True
        for u, val in assign.items():
            if ((x >> u) & 1) != val:
                ok = False
                break
        if not ok:
            continue
        if ((tt >> x) & 1) != ((tt >> (x | bit)) & 1):
            return True
    return False


def compute_cone(n, gates, seed_set):
    num = n + len(gates)
    memo = {}

    def in_c(u):
        if u in memo:
            return memo[u]
        if u < n:
            res = (u in seed_set)
        else:
            a, _, b, _, _ = gates[u - n]
            res = in_c(a) or in_c(b)
        memo[u] = res
        return res

    return {u for u in range(n, num) if in_c(u)}


def top_z2_and_chain_len(n, gates, out_wire, out_neg, pz2):
    fo = {}
    for a, _, b, _, _ in gates:
        fo[a] = fo.get(a, 0) + 1
        fo[b] = fo.get(b, 0) + 1
    chain = 0
    cur, neg = out_wire, out_neg
    while cur >= n:
        a, pa, b, pb, pc = gates[cur - n]
        if (pc ^ neg) != 0:
            break
        if a in pz2 and b not in pz2 and fo.get(b, 0) == 1:
            chain += 1
            cur, neg = b, pb
        elif b in pz2 and a not in pz2 and fo.get(a, 0) == 1:
            chain += 1
            cur, neg = a, pa
        else:
            break
    return chain


def test_claim_1_unified_potential(rng, trials=50000):
    hits = 0
    side_hits = 0
    for t in range(trials):
        n = 5
        gates = []
        z_wires = [3, 4]
        for _ in range(rng.randint(1, 2)):
            a, b = rng.sample(z_wires, 2)
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            z_wires.append(n + len(gates) - 1)
        h_wire = rng.choice(z_wires)

        pa, pb, pc = rng.randint(0, 1), rng.randint(0, 1), rng.randint(0, 1)
        g_star_idx = len(gates)
        g_star = n + g_star_idx
        gates.append((2, pa, h_wire, pb, pc))

        pool = [0, 1] + z_wires + [g_star]
        for _ in range(rng.randint(3, 5)):
            a, b = rng.sample(pool, 2)
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            pool.append(n + len(gates) - 1)
        out_wire = n + len(gates) - 1
        out_neg = rng.randint(0, 1)

        if t % 3 == 0:
            gates.append((out_wire, out_neg, g_star, rng.randint(0, 1), 0))
            out_wire = n + len(gates) - 1
            out_neg = 0
        if t % 5 < 3:
            gates.append((out_wire, out_neg, h_wire, pb, 0))
            out_wire = n + len(gates) - 1
            out_neg = 0

        tt, vals = eval_u2_dag(n, gates, out_wire, out_neg)
        precond = True
        for zm in range(4):
            z_bits = zm << 3
            any1 = False
            dep2 = False
            for pm in range(8):
                v = (tt >> (z_bits | pm)) & 1
                if v:
                    any1 = True
                if (pm & 4) == 0 and v != ((tt >> (z_bits | pm | 4)) & 1):
                    dep2 = True
            if any1 and not dep2:
                precond = False
                break
        if not precond:
            continue
        if not (dep_under(n, tt, 0, {}) or dep_under(n, tt, 1, {})):
            continue
        hits += 1

        gp2_before = compute_cone(n, gates, {0, 1})
        pz2_before = set(range(n + len(gates))) - {0, 1} - gp2_before
        atop_before = top_z2_and_chain_len(n, gates, out_wire, out_neg, pz2_before)
        if t % 3 == 0 and atop_before >= 1:
            side_hits += 1

        gamma = pa ^ pc
        gates2 = []
        for gi, (a, gpa, b, gpb, gpc) in enumerate(gates):
            if gi == g_star_idx:
                gates2.append(None)
                continue
            na, npa = (2, gpa ^ gamma) if a == g_star else (a, gpa)
            nb, npb = (2, gpb ^ gamma) if b == g_star else (b, gpb)
            gates2.append((na, npa, nb, npb, gpc))
        gates2[g_star_idx] = (out_wire, out_neg, h_wire, pb, 0)
        out_wire2, out_neg2 = g_star, 0

        assert is_acyclic(n, gates2), f"Cycle at trial {t}"
        tt2, _ = eval_u2_dag(n, gates2, out_wire2, out_neg2)
        assert tt2 == tt, f"TT mismatch at trial {t}"
        gp2_after = compute_cone(n, gates2, {0, 1})
        pz2_after = set(range(n + len(gates2))) - {0, 1} - gp2_after
        atop_after = top_z2_and_chain_len(n, gates2, out_wire2, out_neg2, pz2_after)
        if atop_after < atop_before + 1:
            print(f"VIOLATION Claim 1: atop_before={atop_before}, atop_after={atop_after} at trial {t}")
            sys.exit(1)

    assert hits >= 2000 and side_hits >= 500, f"Low hits: {hits}, {side_hits}"
    print(f"  Claim 1 (Unified |A_top,Z2| U_2 Surgery for pure-Z2 x): {trials} circuits, {hits} hits ({side_hits} with g* on A_top side-input), 0 VIOLATIONS!")


def test_claim_2_u2_fo2(rng, trials=50000):
    hits_a0 = 0
    hits_a1 = 0
    for t in range(trials):
        n = 5
        gates = []
        z_wires = [2, 3, 4]
        h_wire = rng.choice(z_wires)
        if rng.random() < 0.7:
            a, b = rng.sample(z_wires, 2)
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            h_wire = n + len(gates) - 1

        pa = 0 if (t % 2 == 0) else 1
        pb, pc = rng.randint(0, 1), rng.randint(0, 1)
        g_star = n + len(gates)
        gates.append((0, pa, h_wire, pb, pc))

        roots = [g_star]
        mode = t % 4
        w1 = rng.choice([1, 2, 3, 4])
        if mode == 0:
            q1 = n + len(gates)
            gates.append((g_star, rng.randint(0, 1), w1, rng.randint(0, 1), rng.randint(0, 1)))
            gp = n + len(gates)
            gates.append((0, rng.randint(0, 1), q1, rng.randint(0, 1), rng.randint(0, 1)))
            roots = [gp]
            if rng.random() < 0.5:
                roots.append(g_star)
        elif mode == 1:
            gp = n + len(gates)
            gates.append((0, rng.randint(0, 1), w1, rng.randint(0, 1), rng.randint(0, 1)))
            q = n + len(gates)
            gates.append((g_star, rng.randint(0, 1), gp, rng.randint(0, 1), rng.randint(0, 1)))
            roots = [q]
        elif mode == 2:
            gp = n + len(gates)
            gates.append((0, rng.randint(0, 1), g_star, rng.randint(0, 1), rng.randint(0, 1)))
            q2 = n + len(gates)
            gates.append((g_star, rng.randint(0, 1), w1, rng.randint(0, 1), rng.randint(0, 1)))
            roots = [gp, q2]
        else:
            gp = n + len(gates)
            gates.append((0, rng.randint(0, 1), w1, rng.randint(0, 1), rng.randint(0, 1)))
            roots.append(gp)

        roots.extend(rng.sample([1, 2, 3, 4], rng.randint(1, 2)))
        rng.shuffle(roots)
        while len(roots) > 1:
            a = roots.pop()
            b = roots.pop()
            if a == b:
                roots.append(a)
                continue
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            roots.append(n + len(gates) - 1)
        out_wire = roots[0]
        if out_wire < n:
            continue
        out_neg = rng.randint(0, 1)

        tt, vals = eval_u2_dag(n, gates, out_wire, out_neg)
        if not is_irredundant_u2(n, gates, out_wire, out_neg, tt, vals):
            continue
        gp2 = compute_cone(n, gates, {0, 1})
        ga, _, gb, _, _ = gates[g_star - n]
        if ga in gp2 or gb in gp2:
            continue
        fo0 = sum(1 for a, _, b, _, _ in gates if a == 0 or b == 0)
        if fo0 < 2:
            continue

        d0, c0 = count_deleted_u2(n, gates, out_wire, out_neg, {0: 0})
        d1, c1 = count_deleted_u2(n, gates, out_wire, out_neg, {0: 1})
        if c0 or c1:
            continue

        if pa == 0:
            hits_a0 += 1
            if d0 < 3:
                print(f"VIOLATION Claim 2a (a=0, fo>=2 => d0>=3): d0={d0}, d1={d1} at trial {t}")
                print("gates:", gates, "out:", out_wire, out_neg)
                sys.exit(1)
        else:
            hits_a1 += 1
            if not (d0 >= 3 or d1 >= 4):
                print(f"VIOLATION Claim 2b (a=1, fo>=2 => d0>=3 or d1>=4): d0={d0}, d1={d1} at trial {t}")
                print("gates:", gates, "out:", out_wire, out_neg)
                sys.exit(1)

    assert hits_a0 >= 2500 and hits_a1 >= 2500, f"Low hits: a0={hits_a0}, a1={hits_a1}"
    print(f"  Claim 2 (General U_2 fo(p)>=2 on minimal g*): {trials} circuits, hits(a=0)={hits_a0}, hits(a=1)={hits_a1}, 0 VIOLATIONS!")


def test_claim_3_triple_kill_gE(rng, trials=200000):
    hits = 0
    both_lt3 = 0
    tight_6 = 0
    for t in range(trials):
        n = 6
        gates = []
        g1 = n + len(gates)
        gates.append((0, 1, 4, rng.randint(0, 1), rng.randint(0, 1)))
        l_E = g1
        if rng.random() < 0.85:
            g_l = n + len(gates)
            gates.append((g1, rng.randint(0, 1), 5, rng.randint(0, 1), rng.randint(0, 1)))
            l_E = g_l
        _, tmp_vals = eval_u2_dag(n, gates, l_E, 0)
        l_at_1z = (tmp_vals[l_E] >> 0b110001) & 1
        pb2 = (1 - l_at_1z) if (t % 2 == 0) else rng.randint(0, 1)
        g2 = n + len(gates)
        gates.append((1, 1, l_E, pb2, rng.randint(0, 1)))

        mode = t % 5
        if mode == 0:
            g3 = n + len(gates)
            gates.append((2, 1, g2, rng.randint(0, 1), rng.randint(0, 1)))
            gates.append((g1, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
        elif mode == 1:
            m = n + len(gates)
            gates.append((g1, rng.randint(0, 1), g2, rng.randint(0, 1), rng.randint(0, 1)))
            g3 = n + len(gates)
            gates.append((2, 1, m, rng.randint(0, 1), rng.randint(0, 1)))
            if rng.random() < 0.7:
                gates.append((g1, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
        elif mode == 2:
            m = n + len(gates)
            gates.append((g2, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
            g3 = n + len(gates)
            gates.append((2, 1, m, rng.randint(0, 1), rng.randint(0, 1)))
            gates.append((l_E, rng.randint(0, 1), g3, rng.randint(0, 1), rng.randint(0, 1)))
        elif mode == 3:
            m1 = n + len(gates)
            gates.append((g2, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
            g3 = n + len(gates)
            gates.append((2, 1, m1, rng.randint(0, 1), rng.randint(0, 1)))
            gates.append((l_E, rng.randint(0, 1), rng.choice([3, m1, g3]), rng.randint(0, 1), rng.randint(0, 1)))
        else:
            pool = [3, 4, 5, g1, l_E, g2]
            for _ in range(rng.randint(1, 2)):
                a, b = rng.sample(pool, 2)
                gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
                pool.append(n + len(gates) - 1)
            g3_in = rng.choice([w for w in pool if w >= g2])
            g3 = n + len(gates)
            gates.append((2, 1, g3_in, rng.randint(0, 1), rng.randint(0, 1)))
            pool.append(g3)
            if rng.random() < 0.7:
                gates.append((g1, rng.randint(0, 1), rng.choice([3, g3]), rng.randint(0, 1), rng.randint(0, 1)))

        used = set()
        for a, _, b, _, _ in gates:
            used.add(a); used.add(b)
        dangling = [u for u in range(n, n + len(gates)) if u not in used]
        if 3 not in used:
            dangling.append(3)
        if t % 2 == 0 or len(dangling) == 1:
            dangling.append(rng.choice([3, 5]))
        rng.shuffle(dangling)
        while len(dangling) > 1:
            a = dangling.pop()
            b = dangling.pop()
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            dangling.append(n + len(gates) - 1)
        out_wire = dangling[0]
        if out_wire < n:
            continue
        out_neg = rng.randint(0, 1)

        tt, vals = eval_u2_dag(n, gates, out_wire, out_neg)
        if not is_irredundant_u2(n, gates, out_wire, out_neg, tt, vals):
            continue
        if any(sum(1 for a, _, b, _, _ in gates if a == v or b == v) != 1 for v in (0, 1, 2)):
            continue
        gp = compute_cone(n, gates, {1, 2, 3})
        g3_idx = next(gi for gi, (a, _, b, _, _) in enumerate(gates) if a == 2 or b == 2)
        g3_a, _, g3_b, _, _ = gates[g3_idx]
        other_g3 = g3_b if g3_a == 2 else g3_a
        if other_g3 not in gp and other_g3 not in {1, 2, 3}:
            continue
        if not (dep_under(n, tt, 1, {0: 1}) and dep_under(n, tt, 2, {0: 1})):
            continue
        if not (dep_under(n, tt, 0, {1: 1}) and dep_under(n, tt, 2, {1: 1})):
            continue
        if not restrict_tt(n, tt, {0: 1, 1: 1, 2: 1}):
            continue
        if not dep_under(n, tt, 1, {0: 1, 4: 1, 5: 1}):
            continue
        if not dep_under(n, tt, 2, {0: 1, 4: 1, 5: 1, 1: 0, 3: 0}):
            continue
        if not dep_under(n, vals[l_E], 0, {}):
            continue

        hits += 1
        d_xg1, c_xg1 = count_deleted_u2(n, gates, out_wire, out_neg, {0: 1})
        d_ew1, c_ew1 = count_deleted_u2(n, gates, out_wire, out_neg, {1: 1})
        d_a1, c_a1 = count_deleted_u2(n, gates, out_wire, out_neg, {0: 1, 1: 1, 2: 1})
        assert not c_xg1 and not c_ew1 and not c_a1
        if d_xg1 < 3 and d_ew1 < 3:
            both_lt3 += 1
            if d_a1 < 6:
                print(f"VIOLATION Claim 3 (Triple-Kill g_E)! d_xg1={d_xg1}, d_ew1={d_ew1}, d_a1={d_a1} at trial {t}")
                print("gates:", gates, "out:", out_wire, out_neg)
                sys.exit(1)
            if d_a1 == 6:
                tight_6 += 1

    assert hits >= 1000 and tight_6 >= 50, f"Low hits for Claim 3: hits={hits}, both_lt3={both_lt3}, tight_6={tight_6}"
    print(f"  Claim 3 (Triple-Kill g_E on A_1={{xg=1,ewp=1,tg=1}}): {trials} circuits, {hits} valid minimal hits (d_xg1<3 & d_ew1<3: {both_lt3}, tight d_a1=6: {tight_6}), 0 VIOLATIONS!")


def test_claim_4_triple_kill_gR(rng, trials=80000):
    hits = 0
    tight_6 = 0
    for t in range(trials):
        n = 6
        gates = []
        pb_r = 0 if (t % 3 != 0) else 1
        gR = n + len(gates)
        gates.append((0, 1, 4, pb_r, rng.randint(0, 1)))

        mode = t % 5
        if mode == 0:
            gE = n + len(gates)
            gates.append((1, 1, gR, rng.randint(0, 1), rng.randint(0, 1)))
            m = n + len(gates)
            gates.append((gR, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
            gu = n + len(gates)
            gates.append((2, 0, m, rng.randint(0, 1), rng.randint(0, 1)))
            qu = n + len(gates)
            gates.append((gu, rng.randint(0, 1), 5, rng.randint(0, 1), rng.randint(0, 1)))
        elif mode == 1:
            m1 = n + len(gates)
            gates.append((gR, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
            gu = n + len(gates)
            gates.append((2, 0, m1, rng.randint(0, 1), rng.randint(0, 1)))
            gE = n + len(gates)
            gates.append((1, 1, rng.choice([gR, m1, 3]), rng.randint(0, 1), rng.randint(0, 1)))
            gates.append((gu, rng.randint(0, 1), 5, rng.randint(0, 1), rng.randint(0, 1)))
        elif mode == 2:
            gE = n + len(gates)
            gates.append((1, 1, gR, rng.randint(0, 1), rng.randint(0, 1)))
            m_tw = n + len(gates)
            gates.append((gR, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
            gu = n + len(gates)
            gates.append((2, 0, rng.choice([m_tw, 3, 5]), rng.randint(0, 1), rng.randint(0, 1)))
            gates.append((gE, rng.randint(0, 1), gu, rng.randint(0, 1), rng.randint(0, 1)))
        elif mode == 3:
            w_u = rng.choice([3, 5, gR])
            gu = n + len(gates)
            gates.append((2, 0, w_u, rng.randint(0, 1), rng.randint(0, 1)))
            m = n + len(gates)
            gates.append((gR, rng.randint(0, 1), 3, rng.randint(0, 1), rng.randint(0, 1)))
            gE = n + len(gates)
            gates.append((1, 1, rng.choice([gR, m, gu]), rng.randint(0, 1), rng.randint(0, 1)))
            gates.append((gu, rng.randint(0, 1), 5, rng.randint(0, 1), rng.randint(0, 1)))
        else:
            pool = [3, 4, 5, gR]
            m1 = n + len(gates)
            a, b = rng.sample(pool, 2)
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            pool.append(m1)
            gE = n + len(gates)
            gates.append((1, 1, rng.choice(pool), rng.randint(0, 1), rng.randint(0, 1)))
            pool.append(gE)
            gu = n + len(gates)
            gates.append((2, 0, rng.choice(pool), rng.randint(0, 1), rng.randint(0, 1)))
            pool.append(gu)
            for _ in range(rng.randint(1, 2)):
                a, b = rng.sample(pool, 2)
                gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
                pool.append(n + len(gates) - 1)

        used = set()
        for a, _, b, _, _ in gates:
            used.add(a); used.add(b)
        dangling = [u for u in range(n, n + len(gates)) if u not in used]
        for v in (3, 5):
            if v not in used:
                dangling.append(v)
        rng.shuffle(dangling)
        while len(dangling) > 1:
            a = dangling.pop()
            b = dangling.pop()
            gates.append((a, rng.randint(0, 1), b, rng.randint(0, 1), rng.randint(0, 1)))
            dangling.append(n + len(gates) - 1)
        out_wire = dangling[0]
        if out_wire < n:
            continue
        out_neg = rng.randint(0, 1)

        tt, vals = eval_u2_dag(n, gates, out_wire, out_neg)
        if not is_irredundant_u2(n, gates, out_wire, out_neg, tt, vals):
            continue
        if any(sum(1 for a, _, b, _, _ in gates if a == v or b == v) != 1 for v in (0, 1, 2)):
            continue
        if not dep_under(n, tt, 2, {0: 1}):
            continue
        if not (dep_under(n, tt, 0, {1: 1}) and dep_under(n, tt, 2, {1: 1})):
            continue
        if not (dep_under(n, tt, 0, {2: 0}) and dep_under(n, tt, 1, {2: 0})):
            continue
        if not restrict_tt(n, tt, {0: 1, 1: 1, 2: 0}):
            continue
        if not dep_under(n, tt, 0, {4: 1}):
            continue
        if not (dep_under(n, tt, 2, {0: 0, 4: 1}) and dep_under(n, tt, 2, {0: 1, 4: 1})):
            continue

        hits += 1
        d_ew1, c_ew1 = count_deleted_u2(n, gates, out_wire, out_neg, {1: 1})
        d_u0, c_u0 = count_deleted_u2(n, gates, out_wire, out_neg, {2: 0})
        d_a2, c_a2 = count_deleted_u2(n, gates, out_wire, out_neg, {0: 1, 1: 1, 2: 0})
        assert not c_ew1 and not c_u0 and not c_a2
        if d_ew1 < 3 and d_u0 < 3 and d_a2 < 6:
            print(f"VIOLATION Claim 4 (Triple-Kill g_R)! d_ew1={d_ew1}, d_u0={d_u0}, d_a2={d_a2} at trial {t}")
            print("gates:", gates, "out:", out_wire, out_neg)
            sys.exit(1)
        if d_ew1 < 3 and d_u0 < 3 and d_a2 == 6:
            tight_6 += 1

    assert hits >= 2000, f"Low hits for Claim 4: {hits}"
    print(f"  Claim 4 (Triple-Kill g_R on A_2={{r=1,ewp=1,u=0}}): {trials} circuits, {hits} valid minimal hits (tight d_a2=6: {tight_6}), 0 VIOLATIONS!")


if __name__ == "__main__":
    rng = random.Random(20261214)
    print("Running 380,000-Circuit Hostile General Free-Complement U_2 Falsification Suite...")
    test_claim_1_unified_potential(rng, 50000)
    test_claim_2_u2_fo2(rng, 50000)
    test_claim_3_triple_kill_gE(rng, 200000)
    test_claim_4_triple_kill_gR(rng, 80000)
    print("ALL 380,000 GENERAL U_2 HOSTILE FALSIFICATION CHECKS PASSED WITH 0 VIOLATIONS!")
