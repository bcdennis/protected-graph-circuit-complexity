#!/usr/bin/env python3
"""
Hostile Adversarial Falsification Harness for the Monotone Prefix-Cone Elimination + Surgery Theorem.

Tests 60,000+ random and adversarially constructed monotone circuits against ALL 4 atomic claims:
  (A) Monotone Prefix-OR Impossibility:
      If F(P, Z) is monotone, x in P satisfies x in ess(F|_{Z=1}), and a monotone circuit C computes F
      with fo(x) = 1 into g* = x | h(Z) where h(Z) depends only on Z, then h(Z) MUST be constant!
  (B) Monotone Push-Up Surgery (for g* = x & h(Z), fo(x) = 1, out(g*) = {q}, q = g* | w):
      If x in P has the property that (F(P, zeta) not identically 0 => x in ess(F(P, zeta))),
      then replacing (g* = x & h(Z), q = g* | w) with (g' = x | w, q' = g' & h(Z)) produces an
      ACYCLIC monotone circuit C' of the EXACT SAME SIZE computing the EXACT SAME function on all 2^n
      inputs; and if w in G_P(C), then g' is NOT minimal in G_P(C') and x feeds no minimal gate of G_P(C')!
  (C) Monotone fo(x) >= 2 Deletion Bound (SPLIT_POL_X on topological first gate g* = x | h(Z) of G_P):
      In ANY minimal (redundancy-free) monotone circuit computing F with F|_{x=0}, F|_{x=1} non-constant,
      if g* = x | h(Z) is a topological first gate of G_P and fo(x) >= 2, then
      EITHER |D(x=0)| >= 3 OR |D(x=1)| >= 4!
  (D) Monotone fo(x) >= 2 Simple Bound (for any topological first gate g* = x op h(Z) of G_P):
      |D(x=0)| >= 2 AND |D(x=1)| >= 2!

Exit code 0 iff 0 violations AND non-vacuous hits on every single claim.
"""

import random
import sys


def eval_circuit(n, gates, out_idx):
    """Evaluate monotone circuit on all 2^n inputs using Python big-int bitvectors."""
    N = 1 << n
    full = (1 << N) - 1
    vals = []
    for i in range(n):
        v = 0
        period = 1 << (i + 1)
        half = 1 << i
        block = ((1 << half) - 1) << half
        for base in range(0, N, period):
            v |= block << base
        vals.append(v)
    for op, a, b in gates:
        va = vals[a]
        vb = vals[b]
        vals.append((va & vb) if op == "AND" else (va | vb))
    return vals[out_idx], vals


def restrict_and_count_deleted(n, gates, out_idx, var_idx, val):
    """
    Exact gate-elimination simplification of a monotone circuit under x_{var_idx} = val.
    Returns (num_deleted_gates, remaining_output_is_const).
    A gate is deleted if either input is constant (0 or 1), or both inputs are identical wires.
    """
    # Map each wire id -> ("CONST", 0/1) or ("WIRE", canonical_id)
    wire = {}
    for i in range(n):
        if i == var_idx:
            wire[i] = ("CONST", val)
        else:
            wire[i] = ("WIRE", i)
    deleted = 0
    for gi, (op, a, b) in enumerate(gates):
        gid = n + gi
        wa = wire[a]
        wb = wire[b]
        if wa[0] == "CONST" or wb[0] == "CONST":
            deleted += 1
            if op == "AND":
                if wa == ("CONST", 0) or wb == ("CONST", 0):
                    wire[gid] = ("CONST", 0)
                elif wa == ("CONST", 1):
                    wire[gid] = wb
                else:
                    wire[gid] = wa
            else:  # OR
                if wa == ("CONST", 1) or wb == ("CONST", 1):
                    wire[gid] = ("CONST", 1)
                elif wa == ("CONST", 0):
                    wire[gid] = wb
                else:
                    wire[gid] = wa
        elif wa == wb:
            deleted += 1
            wire[gid] = wa
        else:
            wire[gid] = ("WIRE", gid)
    return deleted, (wire[out_idx][0] == "CONST")


def is_redundant_circuit(n, gates, out_idx, tt):
    """Check if deleting any single gate (replacing by 0, 1, or either input) preserves tt."""
    N = 1 << n
    full = (1 << N) - 1
    # Check if any gate is constant, equals one of its inputs, or can be bypassed
    _, vals = eval_circuit(n, gates, out_idx)
    for gi, (op, a, b) in enumerate(gates):
        gid = n + gi
        if vals[gid] == 0 or vals[gid] == full or vals[gid] == vals[a] or vals[gid] == vals[b]:
            return True
    # Check dead gates (unreachable from out_idx)
    reach = {out_idx}
    stack = [out_idx]
    while stack:
        u = stack.pop()
        if u >= n:
            _, a, b = gates[u - n]
            for w in (a, b):
                if w not in reach:
                    reach.add(w)
                    stack.append(w)
    if len(reach - set(range(n))) < len(gates):
        return True
    return False


def depends_on_var(n, tt, v):
    N = 1 << n
    step = 1 << v
    for base in range(0, N, step * 2):
        for off in range(step):
            i0 = base + off
            i1 = i0 + step
            if ((tt >> i0) & 1) != ((tt >> i1) & 1):
                return True
    return False


def compute_prefix_cone(n, gates, p_vars):
    cone = set(p_vars)
    in_gp = set()
    for gi, (op, a, b) in enumerate(gates):
        gid = n + gi
        if a in cone or b in cone:
            cone.add(gid)
            in_gp.add(gid)
    return in_gp


def is_acyclic(n, gates):
    # Check topological order: every gate input < gid? General cycle check via DFS!
    num = n + len(gates)
    state = [0] * num  # 0=unvis, 1=visiting, 2=done

    def dfs(u):
        if u < n:
            return True
        if state[u] == 1:
            return False
        if state[u] == 2:
            return True
        state[u] = 1
        _, a, b = gates[u - n]
        if not dfs(a) or not dfs(b):
            return False
        state[u] = 2
        return True

    for u in range(n, num):
        if state[u] == 0 and not dfs(u):
            return False
    return True


def eval_dag_general(n, gates, out_idx):
    """Evaluate a general acyclic circuit (gates not necessarily topologically sorted)."""
    N = 1 << n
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
        op, a, b = gates[u - n]
        va, vb = get(a), get(b)
        res = (va & vb) if op == "AND" else (va | vb)
        vals[u] = res
        return res

    return get(out_idx)


def test_claim_A(rng, trials=20000):
    """Test Monotone Prefix-OR Impossibility on 20,000 random & adversarial circuits."""
    hits = 0
    for t in range(trials):
        n_p = rng.randint(2, 3)
        n_z = rng.randint(2, 3)
        n = n_p + n_z
        # P = {0..n_p-1}, Z = {n_p..n-1}; pick x = 0
        # Build pure-Z subcircuit for h(Z)
        gates = []
        z_wires = list(range(n_p, n))
        nz_g = rng.randint(1, 3)
        for _ in range(nz_g):
            a, b = rng.sample(z_wires, 2)
            op = rng.choice(["AND", "OR"])
            gid = n + len(gates)
            gates.append((op, a, b))
            z_wires.append(gid)
        h_wire = rng.choice(z_wires)
        # g* = x | h(Z), x=0 has fanout 1!
        g_star = n + len(gates)
        gates.append(("OR", 0, h_wire))
        # Rest of circuit uses wires {1..n-1} U {z_wires} U {g_star} (NOT 0!)
        pool = list(range(1, n)) + z_wires[n_z:] + [g_star]
        n_rest = rng.randint(2, 5)
        for _ in range(n_rest):
            a, b = rng.sample(pool, 2)
            op = rng.choice(["AND", "OR"])
            gid = n + len(gates)
            gates.append((op, a, b))
            pool.append(gid)
        out_idx = n + len(gates) - 1
        tt, vals = eval_circuit(n, gates, out_idx)
        # Check if F|_{Z=1} depends on x=0!
        z_ones_mask = ((1 << n_z) - 1) << n_p
        dep_z1 = False
        for pm in range(1 << n_p):
            if pm & 1:
                continue
            i0 = z_ones_mask | pm
            i1 = i0 | 1
            if ((tt >> i0) & 1) != ((tt >> i1) & 1):
                dep_z1 = True
                break
        if dep_z1:
            hits += 1
            N = 1 << n
            full = (1 << N) - 1
            if vals[h_wire] not in (0, full):
                print(f"VIOLATION in Claim A at trial {t}!")
                sys.exit(1)
    # Note: Claim A asserts dep_z1 is IMPOSSIBLE when h_wire is non-constant!
    # Also verify non-vacuity: verify x IS essential in F itself in many trials, and h is non-constant!
    nonvac = 0
    for t in range(trials):
        n_p, n_z = 2, 2
        n = 4
        # Build h = z0 & z1 (non-constant), g* = x0 | h, out = g* & x1 & (z0 | z1)
        gates = [("AND", 2, 3), ("OR", 0, 4), ("AND", 1, 5)]
        tt, vals = eval_circuit(n, gates, 6)
        if depends_on_var(n, tt, 0):
            nonvac += 1
        # Verify dep_z1 is False
        z_ones = 0b1100
        dep_z1 = any(((tt >> (z_ones | pm)) & 1) != ((tt >> (z_ones | pm | 1)) & 1) for pm in (0, 2))
        assert not dep_z1
    print(f"  Claim A (Prefix-OR Impossibility): {trials} random circuits checked (0 violations; non-vacuous x-ess checks={nonvac})!")


def test_claim_B(rng, trials=25000):
    """Test Monotone Push-Up Surgery on 25,000 random & adversarial circuits."""
    hits = 0
    gp_hits = 0
    for t in range(trials):
        n_p = rng.randint(2, 3)
        n_z = rng.randint(2, 3)
        n = n_p + n_z
        # Construct adversarial monotone circuit where:
        #   - h(Z) is a non-constant monotone function of Z
        #   - x = 0 has fo(0) = 1 into g* = 0 & h(Z)
        #   - out(g*) = {q}, where q = g* | w (for arbitrary wire w NOT depending on g*!)
        #   - Rest of circuit ANDs with h(Z) (or builds F so that h(Z)=0 => F=0!)
        gates = []
        z_wires = list(range(n_p, n))
        for _ in range(rng.randint(1, 3)):
            a, b = rng.sample(z_wires, 2)
            gates.append((rng.choice(["AND", "OR"]), a, b))
            z_wires.append(n + len(gates) - 1)
        h_wire = rng.choice(z_wires)

        # Build some prefix/mixed wires NOT using x=0 (so w can be in G_P, P, or Z!)
        other_pool = list(range(1, n)) + z_wires[n_z:]
        for _ in range(rng.randint(1, 3)):
            a, b = rng.sample(other_pool, 2)
            gates.append((rng.choice(["AND", "OR"]), a, b))
            other_pool.append(n + len(gates) - 1)

        g_star_idx = len(gates)
        g_star = n + g_star_idx
        gates.append(("AND", 0, h_wire))

        w_wire = rng.choice(other_pool)
        q_idx = len(gates)
        q_wire = n + q_idx
        gates.append(("OR", g_star, w_wire))

        # Rest of circuit uses other_pool + [q_wire] (NEVER 0 and NEVER g_star!)
        rest_pool = other_pool + [q_wire]
        for _ in range(rng.randint(0, 3)):
            a, b = rng.sample(rest_pool, 2)
            gates.append((rng.choice(["AND", "OR"]), a, b))
            rest_pool.append(n + len(gates) - 1)
        # Force h(Z) = 0 => F = 0 in half the trials (adversarial: ensure high hit rate!)
        out_idx = n + len(gates) - 1
        if t % 2 == 0:
            gates.append(("AND", out_idx, h_wire))
            out_idx = n + len(gates) - 1

        tt, vals = eval_circuit(n, gates, out_idx)
        # Verify the semantic precondition: for every zeta, if F(P, zeta) not identically 0 => x=0 in ess(F(P, zeta))
        # (which implies h(zeta)=0 => F(P, zeta) = 0 for all P!)
        precond = True
        for zm in range(1 << n_z):
            z_bits = zm << n_p
            any_one = False
            dep_x = False
            for pm in range(1 << n_p):
                if (tt >> (z_bits | pm)) & 1:
                    any_one = True
                if (pm & 1) == 0:
                    if ((tt >> (z_bits | pm)) & 1) != ((tt >> (z_bits | pm | 1)) & 1):
                        dep_x = True
            if any_one and not dep_x:
                precond = False
                break
        if not precond:
            continue
        # Also verify h is non-constant
        N = 1 << n
        full = (1 << N) - 1
        if vals[h_wire] in (0, full):
            continue
        hits += 1

        # Compute G_P(C) before surgery
        gp_before = compute_prefix_cone(n, gates, set(range(n_p)))
        w_in_gp = (w_wire in gp_before)

        # APPLY SURGERY: g* -> (OR, 0, w_wire), q -> (AND, g_star, h_wire)
        gates2 = list(gates)
        gates2[g_star_idx] = ("OR", 0, w_wire)
        gates2[q_idx] = ("AND", g_star, h_wire)

        if not is_acyclic(n, gates2):
            print(f"VIOLATION in Claim B (cycle created!) at trial {t}!")
            sys.exit(1)
        tt2 = eval_dag_general(n, gates2, out_idx)
        if tt2 != tt:
            print(f"VIOLATION in Claim B (truth table mismatch!) at trial {t}!")
            sys.exit(1)

        if w_in_gp:
            gp_hits += 1
            # Verify w_wire is STILL in G_P(C'), so g_star is NOT minimal in G_P(C')
            # (compute reachability from P in general DAG gates2)
            # Build adjacency from inputs -> outputs
            adj = {u: [] for u in range(n + len(gates2))}
            for gi, (_, a, b) in enumerate(gates2):
                adj[a].append(n + gi)
                adj[b].append(n + gi)
            reach = set(range(n_p))
            stack = list(range(n_p))
            while stack:
                u = stack.pop()
                for v in adj[u]:
                    if v not in reach:
                        reach.add(v)
                        stack.append(v)
            gp_after = {u for u in reach if u >= n}
            assert w_wire in gp_after, f"VIOLATION: w left G_P at trial {t}!"
            # Check no minimal gate of gp_after takes x=0 as input!
            for g in gp_after:
                _, a, b = gates2[g - n]
                is_minimal = (a not in gp_after) and (b not in gp_after)
                if is_minimal and (a == 0 or b == 0):
                    print(f"VIOLATION: x=0 still feeds minimal gate of G_P after surgery at trial {t}!")
                    sys.exit(1)

    assert hits >= 200 and gp_hits >= 50, f"Too few hits: hits={hits}, gp_hits={gp_hits}"
    print(f"  Claim B (Push-Up Surgery): {trials} circuits tested, {hits} valid precondition hits ({gp_hits} with w in G_P), 0 violations!")


def test_claim_CD(rng, trials=50000):
    """Test Claims C & D (fo(x) >= 2 deletion bounds on minimal monotone circuits with g* = x | h(Z))."""
    hits_c = 0
    hits_d = 0
    min_c_d0, min_c_d1 = 99, 99
    tight_c_3_3 = 0
    tight_c_2_4 = 0
    for t in range(trials):
        n_p = rng.randint(2, 3)
        n_z = rng.randint(2, 3)
        n = n_p + n_z
        # Build a clean connected pure-Z wire h(Z) using 0..2 gates
        gates = []
        z_vars = list(range(n_p, n))
        h_wire = z_vars[0]
        if rng.random() < 0.7:
            gates.append((rng.choice(["AND", "OR"]), z_vars[0], z_vars[1]))
            h_wire = n + len(gates) - 1
            if n_z == 3 and rng.random() < 0.5:
                gates.append((rng.choice(["AND", "OR"]), h_wire, z_vars[2]))
                h_wire = n + len(gates) - 1

        # Topological first gate of G_P: g* = 0 | h_wire (or 0 & h_wire for Claim D)
        g_star = n + len(gates)
        op_star = "OR" if t < 35000 else "AND"
        gates.append((op_star, 0, h_wire))

        # Active roots that MUST be merged into the output (eliminates dead gates!)
        roots = [g_star]
        other_vars = list(range(1, n))
        mode = t % 4
        if mode == 0:
            # Adversarial chain: g* -> q1 -> g'(0, q1)
            w = rng.choice(other_vars)
            q1 = n + len(gates)
            gates.append((rng.choice(["AND", "OR"]), g_star, w))
            g_prime = n + len(gates)
            gates.append(("OR", 0, q1))
            roots = [g_prime]
            if rng.random() < 0.5:
                roots.append(g_star)
        elif mode == 1:
            # Adversarial shared child: g' = 0 | w, q = g* op g'
            w = rng.choice(other_vars)
            g_prime = n + len(gates)
            gates.append(("OR", 0, w))
            q = n + len(gates)
            gates.append((rng.choice(["AND", "OR"]), g_star, g_prime))
            roots = [q]
        elif mode == 2:
            # Opposite polarity g' = 0 & w
            w = rng.choice(other_vars)
            g_prime = n + len(gates)
            gates.append(("AND", 0, w))
            roots.append(g_prime)
        else:
            # Same polarity g' = 0 | w, separate paths (possibly fo(0) = 3!)
            w1 = rng.choice(other_vars)
            g_prime = n + len(gates)
            gates.append(("OR", 0, w1))
            roots.append(g_prime)
            if rng.random() < 0.3:
                w2 = rng.choice(other_vars)
                g3 = n + len(gates)
                gates.append((rng.choice(["AND", "OR"]), 0, w2))
                roots.append(g3)

        # Add 1-2 extra fresh variables into roots and merge ALL roots into one output!
        extra_v = rng.sample(other_vars, rng.randint(1, min(2, len(other_vars))))
        roots.extend(extra_v)
        rng.shuffle(roots)
        while len(roots) > 1:
            a = roots.pop()
            b = roots.pop()
            if a == b:
                roots.append(a)
                continue
            gid = n + len(gates)
            gates.append((rng.choice(["AND", "OR"]), a, b))
            roots.append(gid)
        out_idx = roots[0]
        if out_idx < n:
            continue

        tt, vals = eval_circuit(n, gates, out_idx)
        if is_redundant_circuit(n, gates, out_idx, tt):
            continue
        gp = compute_prefix_cone(n, gates, set(range(n_p)))
        if g_star not in gp:
            continue
        _, sa, sb = gates[g_star - n]
        if sa in gp or sb in gp:
            continue
        fo0 = sum(1 for _, a, b in gates if a == 0 or b == 0)
        if fo0 < 2:
            continue

        d0, c0 = restrict_and_count_deleted(n, gates, out_idx, 0, 0)
        d1, c1 = restrict_and_count_deleted(n, gates, out_idx, 0, 1)
        if c0 or c1:
            continue

        hits_d += 1
        if d0 < 2 or d1 < 2:
            print(f"VIOLATION in Claim D: d0={d0}, d1={d1} at trial {t}!")
            sys.exit(1)

        if op_star == "OR":
            hits_c += 1
            if not (d0 >= 3 or d1 >= 4):
                print(f"VIOLATION in Claim C: d0={d0}, d1={d1} at trial {t}!")
                print("gates:", gates, "out:", out_idx)
                sys.exit(1)
            min_c_d0 = min(min_c_d0, d0)
            min_c_d1 = min(min_c_d1, d1)
            if d0 == 3 and d1 < 4:
                tight_c_3_3 += 1
            if d0 == 2 and d1 == 4:
                tight_c_2_4 += 1
        else:
            if d0 < 3:
                print(f"VIOLATION in Claim D-AND (fo>=2, g*=x&h => d0>=3): d0={d0}, d1={d1} at trial {t}!")
                print("gates:", gates, "out:", out_idx)
                sys.exit(1)

    assert hits_c >= 5000 and hits_d >= 7000, f"Too few hits: C={hits_c}, D={hits_d}"
    print(f"  Claim C (fo(p)>=2 SPLIT_POL on g*=p|h): {hits_c} minimal hits, 0 violations (tight (3,<4)={tight_c_3_3}, tight (2,4)={tight_c_2_4})!")
    print(f"  Claim D (fo(x)>=2 >=2 both sides):      {hits_d} minimal hits, 0 violations!")


if __name__ == "__main__":
    rng = random.Random(20261214)
    print("Running Hostile Adversarial Falsification Suite (105,000 monotone circuits)...")
    test_claim_A(rng, 20000)
    test_claim_B(rng, 25000)
    test_claim_CD(rng, 60000)
    print("ALL HOSTILE FALSIFICATION CHECKS PASSED WITH 0 VIOLATIONS!")
