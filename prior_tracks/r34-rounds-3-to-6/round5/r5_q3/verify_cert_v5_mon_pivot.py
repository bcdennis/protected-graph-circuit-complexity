#!/usr/bin/env python3
"""
Standalone, zero-dependency verifier (v5) for exact Boolean circuit lower-bound certificates
in either the free-complement binary basis B(f) or the monotone binary basis B_mon(f).

Extends verify_cert_v4.py with the Round-5 monotone FIRST_GATE rule:
  - MON_OR_UNIT_PIVOT (mode == "monotone", bottom gate x | y with a == b == 1):
    Eliminates an adjacent-edge bottom OR gate x | y when f has two 3-clauses {x, y, z}
    and {z, u, v} (5 distinct essential variables), verified essentialities, and exact
    proved monotone lower bounds on the 11 non-constant cofactors.
"""
import json
import sys
from collections import deque


def normalize_cnf(clauses):
    cl = [frozenset(c) for c in clauses]
    for c in cl:
        if len(c) == 0:
            return (frozenset(),)
    if not cl:
        return ()
    cl = sorted(set(cl), key=lambda c: (len(c), sorted(c)))
    keep = []
    for c in cl:
        if not any(k <= c for k in keep):
            keep.append(c)
    keep.sort(key=lambda c: (len(c), sorted(c)))
    return tuple(keep)


def is_const(cnf):
    return len(cnf) == 0 or (len(cnf) == 1 and len(cnf[0]) == 0)


def ess_vars(cnf):
    if is_const(cnf):
        return []
    s = set()
    for c in cnf:
        s.update(c)
    return sorted(s)


def restrict_var(cnf, v, val):
    if val == 1:
        return normalize_cnf([c for c in cnf if v not in c])
    return normalize_cnf([c - {v} for c in cnf])


def apply_perm(cnf, perm):
    ev = ess_vars(cnf)
    if len(perm) != len(ev) or set(perm.keys()) != set(ev) or len(set(perm.values())) != len(ev):
        raise ValueError("Invalid permutation bijection")
    return normalize_cnf([frozenset(perm[v] for v in c) for c in cnf])


def has_jnc_monotone_cnf(cnf, vi, ai, vj):
    if ai == 1:
        return any((vi in c and vj in c) for c in cnf)
    ci_list = [c - {vi} for c in cnf if vi in c and vj not in c]
    cj_list = [c - {vj} for c in cnf if vj in c and vi not in c]
    for ci in ci_list:
        for cj in cj_list:
            u = ci | cj
            if not any(c <= u for c in cnf):
                return True
    return False


def is_read_once(cnf):
    ev = ess_vars(cnf)
    n = len(ev)
    if n <= 1:
        return True
    adj = {v: set() for v in ev}
    for c in cnf:
        for u in c:
            adj[u].update(c - {u})
    vis = {ev[0]}
    q = deque([ev[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w)
                q.append(w)
    if len(vis) < n:
        f1 = normalize_cnf([c for c in cnf if c & vis])
        f2 = normalize_cnf([c for c in cnf if not (c & vis)])
        return is_read_once(f1) and is_read_once(f2)
    ev_set = set(ev)
    cvis = {ev[0]}
    q = deque([ev[0]])
    while q:
        u = q.popleft()
        for w in ev_set - adj[u] - {u}:
            if w not in cvis:
                cvis.add(w)
                q.append(w)
    if len(cvis) == n:
        return False
    maskA, maskB = cvis, ev_set - cvis
    cA, cB = set(), set()
    for c in cnf:
        a, b = c & maskA, c & maskB
        if not a or not b:
            return False
        cA.add(a); cB.add(b)
    if len(cA) * len(cB) != len(cnf):
        return False
    fA, fB = normalize_cnf(cA), normalize_cnf(cB)
    if len(fA) != len(cA) or len(fB) != len(cB):
        return False
    return is_read_once(fA) and is_read_once(fB)


def match_child(sub_cnf, child_ref, verified):
    if isinstance(child_ref, int):
        cid, perm = child_ref, None
    else:
        cid, raw_perm = child_ref
        perm = {int(k): int(v) for k, v in raw_perm.items()}
    if cid not in verified:
        raise ValueError(f"Reference to unverified or forward node {cid}")
    target_cnf, target_lb = verified[cid]
    mapped = sub_cnf if perm is None else apply_perm(sub_cnf, perm)
    if mapped != target_cnf:
        raise ValueError(f"Child CNF mismatch for node {cid}")
    return target_lb


def verify_certificate(path):
    with open(path, "r") as fp:
        header = json.loads(fp.readline())
        mode = header["mode"]
        if mode not in ("free_complement", "monotone"):
            raise ValueError(f"Unknown mode: {mode}")
        target = header["target"]
        root_id = header["root_id"]
        expected_root = normalize_cnf(header["root_clauses"])

        verified = {}
        rule_counts = {}
        fg_kind_counts = {}
        fg_cases_checked = 0

        for line_no, line in enumerate(fp, start=2):
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            nid = rec["id"]
            if nid in verified:
                raise ValueError(f"Duplicate node id {nid}")
            cnf = normalize_cnf(rec["clauses"])
            lb = rec["lb"]
            rule = rec["rule"]
            args = rec.get("args", {})
            rule_counts[rule] = rule_counts.get(rule, 0) + 1
            ev = ess_vars(cnf)
            ev_set = set(ev)

            if rule == "BASE_CONST":
                if lb != 0:
                    raise ValueError(f"Node {nid}: BASE_CONST lb={lb}")
            elif rule == "BASE_ESS":
                if is_const(cnf) or len(ev) < 1 or lb > len(ev) - 1:
                    raise ValueError(f"Node {nid}: invalid BASE_ESS")
            elif rule == "BASE_NON_RO":
                if is_const(cnf) or len(ev) < 2 or is_read_once(cnf) or lb > len(ev):
                    raise ValueError(f"Node {nid}: invalid BASE_NON_RO")
            elif rule == "BASE_E2_COLLAPSE":
                n = len(ev)
                if is_const(cnf) or n < 4 or lb > n + 2:
                    raise ValueError(f"Node {nid}: invalid BASE_E2_COLLAPSE size")
                f0 = {v: restrict_var(cnf, v, 0) for v in ev}
                f1 = {v: restrict_var(cnf, v, 1) for v in ev}
                for v in ev:
                    if len(ess_vars(f0[v])) != n - 1 or len(ess_vars(f1[v])) != n - 1:
                        raise ValueError(f"Node {nid}: BASE_E2_COLLAPSE cofactor not (n-1)-ess for var {v}")
                ro_both = {v: (is_read_once(f0[v]) and is_read_once(f1[v])) for v in ev}
                for i in range(n):
                    vi = ev[i]
                    if not ro_both[vi]:
                        continue
                    for j in range(i + 1, n):
                        vj = ev[j]
                        if not ro_both[vj]:
                            continue
                        c00 = restrict_var(f0[vi], vj, 0)
                        c01 = restrict_var(f0[vi], vj, 1)
                        c10 = restrict_var(f1[vi], vj, 0)
                        c11 = restrict_var(f1[vi], vj, 1)
                        if c01 == c10 or c00 == c11:
                            raise ValueError(f"Node {nid}: BASE_E2_COLLAPSE cofactor collision on ({vi},{vj})")
            elif rule == "REDUCE_UNIT":
                v = args["v"]
                if is_const(cnf) or len(cnf) < 2 or frozenset([v]) not in cnf:
                    raise ValueError(f"Node {nid}: invalid REDUCE_UNIT on v={v}")
                sub = restrict_var(cnf, v, 1)
                clb = match_child(sub, args["child"], verified)
                if lb > clb + 1:
                    raise ValueError(f"Node {nid}: REDUCE_UNIT lb={lb} > {clb}+1")
            elif rule == "REDUCE_DUP":
                u, v = args["u"], args["v"]
                if is_const(cnf) or u == v or u not in ev_set or v not in ev_set:
                    raise ValueError(f"Node {nid}: invalid REDUCE_DUP vars")
                sig_u = tuple(i for i, c in enumerate(cnf) if u in c)
                sig_v = tuple(i for i, c in enumerate(cnf) if v in c)
                if sig_u != sig_v:
                    raise ValueError(f"Node {nid}: REDUCE_DUP signatures differ")
                sub = restrict_var(cnf, v, 0)
                clb = match_child(sub, args["child"], verified)
                if lb > clb + 1:
                    raise ValueError(f"Node {nid}: REDUCE_DUP lb={lb} > {clb}+1")
            elif rule == "REDUCE_RO_COMP":
                comp = set(args["comp_vars"])
                if not comp or not (comp < ev_set):
                    raise ValueError(f"Node {nid}: invalid REDUCE_RO_COMP vars")
                fc_list, fr_list = [], []
                for c in cnf:
                    inter = c & comp
                    if inter and inter != c:
                        raise ValueError(f"Node {nid}: REDUCE_RO_COMP not disjoint")
                    if inter:
                        fc_list.append(c)
                    else:
                        fr_list.append(c)
                fc, fr = normalize_cnf(fc_list), normalize_cnf(fr_list)
                if is_const(fc) or is_const(fr) or not is_read_once(fc) or len(ess_vars(fc)) != len(comp):
                    raise ValueError(f"Node {nid}: REDUCE_RO_COMP invalid factor")
                clb = match_child(fr, args["child"], verified)
                if lb > clb + len(comp):
                    raise ValueError(f"Node {nid}: REDUCE_RO_COMP lb={lb} > {clb}+{len(comp)}")
            elif rule == "PIN_1":
                v, val = args["v"], args["val"]
                if is_const(cnf) or v not in ev_set or len(ev) <= 1 or val not in (0, 1):
                    raise ValueError(f"Node {nid}: invalid PIN_1")
                sub = restrict_var(cnf, v, val)
                clb = match_child(sub, args["child"], verified)
                if lb > clb + 1:
                    raise ValueError(f"Node {nid}: PIN_1 lb={lb} > {clb}+1")
            elif rule == "SPLIT_2":
                v = args["v"]
                if is_const(cnf) or v not in ev_set:
                    raise ValueError(f"Node {nid}: invalid SPLIT_2")
                s0, s1 = restrict_var(cnf, v, 0), restrict_var(cnf, v, 1)
                if is_const(s0) or is_const(s1):
                    raise ValueError(f"Node {nid}: SPLIT_2 constant cofactor")
                l0 = match_child(s0, args["child0"], verified)
                l1 = match_child(s1, args["child1"], verified)
                if lb > min(l0, l1) + 2:
                    raise ValueError(f"Node {nid}: SPLIT_2 lb={lb} > min({l0},{l1})+2")
            elif rule == "F1_XESS_PAIR":
                v1, a1 = args["v1"], args["a1"]
                v2, a2 = args["v2"], args["a2"]
                if is_const(cnf) or v1 == v2 or v1 not in ev_set or v2 not in ev_set or a1 not in (0, 1) or a2 not in (0, 1):
                    raise ValueError(f"Node {nid}: invalid F1_XESS_PAIR vars")
                fa1, fn1 = restrict_var(cnf, v1, a1), restrict_var(cnf, v1, 1 - a1)
                fa2, fn2 = restrict_var(cnf, v2, a2), restrict_var(cnf, v2, 1 - a2)
                if is_const(fa1) or is_const(fn1) or is_const(fa2) or is_const(fn2):
                    raise ValueError(f"Node {nid}: F1_XESS_PAIR constant cofactor")
                if match_child(fn1, args["n1"], verified) < lb - 2:
                    raise ValueError(f"Node {nid}: F1_XESS_PAIR n1 too weak")
                if match_child(fn2, args["n2"], verified) < lb - 2:
                    raise ValueError(f"Node {nid}: F1_XESS_PAIR n2 too weak")
                if v2 not in ess_vars(fa1) or v1 not in ess_vars(fa2):
                    raise ValueError(f"Node {nid}: F1_XESS_PAIR missing cross-essentiality")
                faa = restrict_var(fa1, v2, a2)
                if is_const(faa) or match_child(faa, args["caa"], verified) < lb - 4:
                    raise ValueError(f"Node {nid}: F1_XESS_PAIR caa too weak")
            elif rule == "F1_SEMANTIC_CASCADE":
                pairs = args["vars"]
                n_children = args["n_children"]
                r = len(pairs)
                if is_const(cnf) or r < 2 or len(n_children) != r:
                    raise ValueError(f"Node {nid}: invalid F1_SEMANTIC_CASCADE arity")
                seen_v = set()
                fa_list = []
                for idx, (vi, ai) in enumerate(pairs):
                    if vi in seen_v or vi not in ev_set or ai not in (0, 1):
                        raise ValueError(f"Node {nid}: invalid F1_SEMANTIC_CASCADE var {(vi, ai)}")
                    seen_v.add(vi)
                    fa_i = restrict_var(cnf, vi, ai)
                    fn_i = restrict_var(cnf, vi, 1 - ai)
                    if is_const(fa_i) or is_const(fn_i):
                        raise ValueError(f"Node {nid}: F1_SEMANTIC_CASCADE constant 1-var cofactor")
                    if match_child(fn_i, n_children[idx], verified) < lb - 2:
                        raise ValueError(f"Node {nid}: F1_SEMANTIC_CASCADE n_child[{idx}] too weak")
                    fa_list.append((vi, ai, fa_i, set(ess_vars(fa_i))))
                for i in range(r):
                    vi, ai, _, ess_ai = fa_list[i]
                    for j in range(r):
                        if i == j:
                            continue
                        vj = fa_list[j][0]
                        if vj not in ess_ai:
                            raise ValueError(f"Node {nid}: F1_SEMANTIC_CASCADE missing cross-essentiality ({vi},{vj})")
                        if not has_jnc_monotone_cnf(cnf, vi, ai, vj):
                            raise ValueError(f"Node {nid}: F1_SEMANTIC_CASCADE missing JNC witness ({vi}={ai},{vj})")
                f_all = cnf
                for vi, ai in pairs:
                    f_all = restrict_var(f_all, vi, ai)
                if is_const(f_all) or match_child(f_all, args["c_all"], verified) < lb - 2 * r:
                    raise ValueError(f"Node {nid}: F1_SEMANTIC_CASCADE c_all too weak")
            elif rule == "F1_PAIR_CASCADE":
                v1, a1 = args["v1"], args["a1"]
                v2, a2 = args["v2"], args["a2"]
                if is_const(cnf) or v1 == v2 or v1 not in ev_set or v2 not in ev_set or a1 not in (0, 1) or a2 not in (0, 1):
                    raise ValueError(f"Node {nid}: invalid F1_PAIR_CASCADE vars")
                fa1, fn1 = restrict_var(cnf, v1, a1), restrict_var(cnf, v1, 1 - a1)
                fa2, fn2 = restrict_var(cnf, v2, a2), restrict_var(cnf, v2, 1 - a2)
                if is_const(fa1) or is_const(fn1) or is_const(fa2) or is_const(fn2):
                    raise ValueError(f"Node {nid}: F1_PAIR_CASCADE constant 1-var cofactor")
                if match_child(fn1, args["n1"], verified) < lb - 2:
                    raise ValueError(f"Node {nid}: F1_PAIR_CASCADE n1 too weak")
                if match_child(fn2, args["n2"], verified) < lb - 2:
                    raise ValueError(f"Node {nid}: F1_PAIR_CASCADE n2 too weak")
                can_share = (mode != "monotone" or a1 == a2) and (v2 not in ess_vars(fa1)) and (v1 not in ess_vars(fa2)) and (fa1 == fa2)
                if can_share:
                    eq = args.get("eq_witness")
                    if not eq:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE missing eq_witness")
                    if eq["kind"] == "A1":
                        if match_child(fa1, eq["c"], verified) < lb - 2:
                            raise ValueError(f"Node {nid}: eq_witness A1 too weak")
                    elif eq["kind"] == "NN":
                        fnn = restrict_var(fn1, v2, 1 - a2)
                        if is_const(fnn) or match_child(fnn, eq["c"], verified) < lb - 1:
                            raise ValueError(f"Node {nid}: eq_witness NN too weak")
                    else:
                        raise ValueError(f"Node {nid}: unknown eq_witness")
                kind = args["kind"]
                if kind == "NN":
                    fnn = restrict_var(fn1, v2, 1 - a2)
                    if is_const(fnn) or match_child(fnn, args["c"], verified) < lb - 2:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE NN too weak")
                elif kind == "AN":
                    fan = restrict_var(fa1, v2, 1 - a2)
                    if is_const(fan) or match_child(fan, args["c"], verified) < lb - 3:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE AN too weak")
                elif kind == "NA":
                    fna = restrict_var(fn1, v2, a2)
                    if is_const(fna) or match_child(fna, args["c"], verified) < lb - 3:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE NA too weak")
                elif kind == "AA":
                    faa = restrict_var(fa1, v2, a2)
                    if is_const(faa):
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE AA constant")
                    if match_child(fa1, args["ca1"], verified) < lb - 3:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE ca1 too weak")
                    if match_child(fa2, args["ca2"], verified) < lb - 3:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE ca2 too weak")
                    if match_child(faa, args["caa"], verified) < lb - 4:
                        raise ValueError(f"Node {nid}: F1_PAIR_CASCADE caa too weak")
                else:
                    raise ValueError(f"Node {nid}: unknown F1_PAIR_CASCADE kind {kind}")
            elif rule == "FIRST_GATE":
                if is_const(cnf) or len(ev) < 2:
                    raise ValueError(f"Node {nid}: invalid FIRST_GATE")
                f0 = {v: restrict_var(cnf, v, 0) for v in ev}
                f1 = {v: restrict_var(cnf, v, 1) for v in ev}
                ess0 = {v: set(ess_vars(f0[v])) for v in ev}
                ess1 = {v: set(ess_vars(f1[v])) for v in ev}
                cnf_set = set(cnf)
                expected_cases = set()
                for i in range(len(ev)):
                    for j in range(i + 1, len(ev)):
                        for a in (0, 1):
                            for b in (0, 1):
                                if mode == "monotone" and a != b:
                                    continue
                                expected_cases.add((ev[i], a, ev[j], b))
                seen_cases = set()
                for w in args["cases"]:
                    x, a, y, b = w["x"], w["a"], w["y"], w["b"]
                    key = (x, a, y, b)
                    if key not in expected_cases or key in seen_cases:
                        raise ValueError(f"Node {nid}: unexpected/duplicate FG case {key}")
                    seen_cases.add(key)
                    fg_cases_checked += 1
                    fxc = f0[x] if a == 0 else f1[x]
                    fxnc = f1[x] if a == 0 else f0[x]
                    fyc = f0[y] if b == 0 else f1[y]
                    fync = f1[y] if b == 0 else f0[y]
                    dx = 2 if x in (ess0[y] if b == 0 else ess1[y]) else 1
                    dy = 2 if y in (ess0[x] if a == 0 else ess1[x]) else 1
                    kind = w["kind"]
                    fg_kind_counts[kind] = fg_kind_counts.get(kind, 0) + 1
                    if kind == "CTRL_X":
                        if is_const(fxc) or match_child(fxc, w["c1"], verified) + dx + 1 < lb:
                            raise ValueError(f"Node {nid}: CTRL_X failed")
                    elif kind == "CTRL_Y":
                        if is_const(fyc) or match_child(fyc, w["c1"], verified) + dy + 1 < lb:
                            raise ValueError(f"Node {nid}: CTRL_Y failed")
                    elif kind == "NCTRL_X":
                        if dx < 2 or is_const(fxnc) or match_child(fxnc, w["c1"], verified) + dx < lb:
                            raise ValueError(f"Node {nid}: NCTRL_X failed")
                    elif kind == "NCTRL_Y":
                        if dy < 2 or is_const(fync) or match_child(fync, w["c1"], verified) + dy < lb:
                            raise ValueError(f"Node {nid}: NCTRL_Y failed")
                    elif kind == "SPLIT_POL_X":
                        if dx < 2 or is_const(fxc) or is_const(fxnc):
                            raise ValueError(f"Node {nid}: SPLIT_POL_X invalid")
                        if match_child(fxc, w["c1"], verified) + 4 < lb or match_child(fxnc, w["c2"], verified) + 3 < lb:
                            raise ValueError(f"Node {nid}: SPLIT_POL_X failed")
                    elif kind == "SPLIT_POL_Y":
                        if dy < 2 or is_const(fyc) or is_const(fync):
                            raise ValueError(f"Node {nid}: SPLIT_POL_Y invalid")
                        if match_child(fyc, w["c1"], verified) + 4 < lb or match_child(fync, w["c2"], verified) + 3 < lb:
                            raise ValueError(f"Node {nid}: SPLIT_POL_Y failed")
                    elif kind == "PAIR_XY":
                        cx, cy = w["cx"], w["cy"]
                        if dx + dy < 3:
                            raise ValueError(f"Node {nid}: PAIR_XY dx+dy < 3")
                        sub = restrict_var(f0[x] if cx == 0 else f1[x], y, cy)
                        if is_const(sub) or match_child(sub, w["c1"], verified) + dx + dy < lb:
                            raise ValueError(f"Node {nid}: PAIR_XY failed")
                    elif kind == "SAME_POL_5":
                        if dx < 2 or dy < 2 or is_const(fxnc) or is_const(fync):
                            raise ValueError(f"Node {nid}: SAME_POL_5 invalid")
                        if match_child(fxnc, w["c1"], verified) + 3 < lb or match_child(fync, w["c2"], verified) + 3 < lb:
                            raise ValueError(f"Node {nid}: SAME_POL_5 nctrl failed")
                        side = w["side"]
                        sub = restrict_var(fxc, y, 1 - b) if side == "x" else restrict_var(fxnc, y, b)
                        if is_const(sub) or match_child(sub, w["c3"], verified) + 5 < lb:
                            raise ValueError(f"Node {nid}: SAME_POL_5 mix failed")
                    elif kind == "MON_DICHOT_5":
                        if mode != "monotone" or a != b or dx < 2 or dy < 2 or is_const(fxnc) or is_const(fync):
                            raise ValueError(f"Node {nid}: MON_DICHOT_5 invalid")
                        side = w["ctrl_side"]
                        fc_side = fxc if side == "x" else fyc
                        sub_nc2 = restrict_var(fxnc, y, 1 - b)
                        if is_const(fc_side) or is_const(sub_nc2):
                            raise ValueError(f"Node {nid}: MON_DICHOT_5 const")
                        if (match_child(fxnc, w["c1"], verified) + 3 < lb or
                            match_child(fync, w["c2"], verified) + 3 < lb or
                            match_child(fc_side, w["c3"], verified) + 5 < lb or
                            match_child(sub_nc2, w["c4"], verified) + 5 < lb):
                            raise ValueError(f"Node {nid}: MON_DICHOT_5 failed")
                    elif kind == "MON_OR_UNIT_PIVOT":
                        if mode != "monotone" or a != 1 or b != 1:
                            raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT requires monotone mode and a=b=1")
                        z, u, v = w["z"], w["u"], w["v"]
                        if len({x, y, z, u, v}) != 5 or not ({z, u, v} <= ev_set):
                            raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT invalid 5 distinct vars")
                        if frozenset([x, y, z]) not in cnf_set or frozenset([z, u, v]) not in cnf_set:
                            raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT missing 3-clauses {{x,y,z}} or {{z,u,v}}")
                        f00 = restrict_var(f0[x], y, 0)
                        f10 = restrict_var(f1[x], y, 0)
                        f01 = restrict_var(f0[x], y, 1)
                        fu0v0 = restrict_var(f0[u], v, 0)
                        f00z1 = restrict_var(f00, z, 1)
                        ess00 = set(ess_vars(f00))
                        if not (x in ess1[y] and y in ess1[x] and z in ess1[x] and z in ess1[y] and
                                u in ess1[v] and v in ess1[u] and u in ess00 and v in ess00):
                            raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT essentiality check failed")
                        if any(is_const(s) for s in (f0[x], f0[y], f0[z], f0[u], f0[v], f1[x], f1[y], f00, f10, f01, fu0v0, f00z1)):
                            raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT constant cofactor")
                        if frozenset([z]) not in f00:
                            raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT z not unit clause in f00")
                        checks = [
                            (f0[x], w["cx0"], 3), (f0[y], w["cy0"], 3), (f0[z], w["cz0"], 3),
                            (f0[u], w["cu0"], 3), (f0[v], w["cv0"], 3),
                            (f1[x], w["cx1"], 5), (f1[y], w["cy1"], 5),
                            (f10, w["cx1y0"], 6), (f01, w["cx0y1"], 6), (fu0v0, w["cu0v0"], 6),
                            (f00z1, w["cx0y0z1"], 7),
                        ]
                        for sub_f, cref, delta in checks:
                            if match_child(sub_f, cref, verified) + delta < lb:
                                raise ValueError(f"Node {nid}: MON_OR_UNIT_PIVOT child bound failed (delta={delta})")
                    else:
                        raise ValueError(f"Node {nid}: unknown FG kind {kind}")
                if seen_cases != expected_cases:
                    raise ValueError(f"Node {nid}: missing FG cases")
            else:
                raise ValueError(f"Node {nid}: unknown rule {rule}")

            verified[nid] = (cnf, lb)

        if root_id not in verified:
            raise ValueError(f"Root node {root_id} missing")
        rcnf, rlb = verified[root_id]
        if rcnf != expected_root or rlb < target:
            raise ValueError(f"Root mismatch: got lb={rlb} < target={target}")
        print(f"VERIFIED OK [{mode}]: {header.get('name', path)} -> LB >= {rlb}")
        print(f"  Declarations: {len(verified)}, First-gate cases checked: {fg_cases_checked}")
        print(f"  Rules: {rule_counts}")
        if fg_kind_counts:
            print(f"  FG kinds: {fg_kind_counts}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: verify_cert_v5_mon_pivot.py <cert.jsonl> [...]")
        sys.exit(2)
    for p in sys.argv[1:]:
        verify_certificate(p)
