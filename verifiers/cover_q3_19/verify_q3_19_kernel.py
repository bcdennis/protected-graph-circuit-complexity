#!/usr/bin/env python3
"""
Independent Zero-Dependency LCF-style Proof-Kernel Checker for:
  - Q3_par00_sub8_10.cert  (B(Q3_par00|_{e02=1,e46=0}) >= 10, 42 steps)
  - COVER_Q3_par00_14.cert (B(Q3_par00) >= 14, 221 steps)
  - COVER_Q3_19.cert       (B(COVER(Q_3)) >= 19, 3,056 steps)

Also checks matching 19-gate monotone circuit on all 2^12 = 4096 inputs,
establishing B(COVER(Q_3)) = C(COVER(Q_3)) = B_mon(COVER(Q_3)) = 19 EXACT!
"""

import hashlib
import os
import tempfile
from collections import deque

CERT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs")

def normalize_cnf(clauses):
    for c in clauses:
        if c == 0:
            return (0,)
    if not clauses:
        return ()
    uniq = sorted(set(clauses), key=lambda c: (c.bit_count(), c))
    keep = []
    for c in uniq:
        if not any((k & c) == k for k in keep):
            keep.append(c)
    return tuple(keep)

def restrict_cnf(clauses, v, val):
    bit = 1 << v
    if val == 1:
        return normalize_cnf([c for c in clauses if not (c & bit)])
    else:
        return normalize_cnf([c & ~bit for c in clauses])

def is_const(clauses):
    return clauses == () or clauses == (0,)

def ess_mask(clauses):
    m = 0
    for c in clauses:
        m |= c
    return m

def depends_on(clauses, v):
    return bool((ess_mask(clauses) >> v) & 1)

def is_read_once(clauses):
    m = ess_mask(clauses)
    vars_ = [i for i in range(64) if (m >> i) & 1]
    if len(vars_) <= 1:
        return True
    adj = {v: set() for v in vars_}
    for c in clauses:
        cv = [v for v in vars_ if (c >> v) & 1]
        for u in cv:
            for w in cv:
                if u != w:
                    adj[u].add(w)
    vis = {vars_[0]}
    q = deque([vars_[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis:
                vis.add(w); q.append(w)
    if len(vis) < len(vars_):
        maskA = sum(1 << v for v in vis)
        cA = normalize_cnf([c for c in clauses if c & maskA])
        cB = normalize_cnf([c for c in clauses if not (c & maskA)])
        return is_read_once(cA) and is_read_once(cB)
    cvis = {vars_[0]}
    q = deque([vars_[0]])
    while q:
        u = q.popleft()
        for w in vars_:
            if w != u and w not in adj[u] and w not in cvis:
                cvis.add(w); q.append(w)
    if len(cvis) == len(vars_):
        return False
    maskA = sum(1 << v for v in cvis)
    maskB = sum(1 << v for v in vars_ if v not in cvis)
    cA, cB = set(), set()
    for c in clauses:
        a, b = c & maskA, c & maskB
        if not a or not b:
            return False
        cA.add(a); cB.add(b)
    if len(cA) * len(cB) != len(clauses):
        return False
    return is_read_once(normalize_cnf(list(cA))) and is_read_once(normalize_cnf(list(cB)))

def verify_certificate(cert_path, expected_clauses, expected_need):
    with open(cert_path) as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    hdr = lines[0].split()
    assert hdr[0] == "CERT"
    cert_name = hdr[1]
    nsteps = int(hdr[2])
    assert len(lines) == nsteps + 1

    verified = [None] * nsteps
    rule_counts = {}
    fg_mode_counts = {}

    def check_child(cid, want_cls, want_need, cur_id):
        assert 0 <= cid < cur_id, f"Non-topological ref {cid} >= {cur_id}"
        c_cls, c_need = verified[cid]
        assert c_cls == want_cls, f"Step {cur_id}: child {cid} clauses mismatch"
        assert c_need >= want_need, f"Step {cur_id}: child {cid} need {c_need} < {want_need}"

    def check_fg_quad(cls, need, cur_id, args, p, allow_descent=False):
        x, y, a, b, km = args[p:p + 5]
        fg_mode_counts[km] = fg_mode_counts.get(km, 0) + 1
        assert x < y and a in (0, 1) and b in (0, 1)
        fxc = restrict_cnf(cls, x, a)
        fxnc = restrict_cnf(cls, x, 1 - a)
        fyc = restrict_cnf(cls, y, b)
        fync = restrict_cnf(cls, y, 1 - b)
        dy = 2 if depends_on(fxc, y) else 1
        dx = 2 if depends_on(fyc, x) else 1
        if km == 1:
            assert not is_const(fxc)
            check_child(args[p + 5], fxc, need - (dx + 1), cur_id)
            return (x, y, a, b, km, None), p + 6
        elif km == 2:
            assert not is_const(fyc)
            check_child(args[p + 5], fyc, need - (dy + 1), cur_id)
            return (x, y, a, b, km, None), p + 6
        elif km == 3:
            assert dx == 2 and not is_const(fxnc)
            check_child(args[p + 5], fxnc, need - 2, cur_id)
            return (x, y, a, b, km, None), p + 6
        elif km == 4:
            assert dy == 2 and not is_const(fync)
            check_child(args[p + 5], fync, need - 2, cur_id)
            return (x, y, a, b, km, None), p + 6
        elif km == 5:
            assert dx == 2 and not is_const(fxc) and not is_const(fxnc)
            check_child(args[p + 5], fxc, need - 4, cur_id)
            check_child(args[p + 6], fxnc, need - 3, cur_id)
            return (x, y, a, b, km, None), p + 7
        elif km == 6:
            assert dy == 2 and not is_const(fyc) and not is_const(fync)
            check_child(args[p + 5], fyc, need - 4, cur_id)
            check_child(args[p + 6], fync, need - 3, cur_id)
            return (x, y, a, b, km, None), p + 7
        elif km == 7:
            assert dx == 2 and dy == 2 and not is_const(fxnc) and not is_const(fync)
            fab = restrict_cnf(fxc, y, 1 - b)
            assert not is_const(fab)
            check_child(args[p + 5], fxnc, need - 3, cur_id)
            check_child(args[p + 6], fync, need - 3, cur_id)
            check_child(args[p + 7], fab, need - 5, cur_id)
            return (x, y, a, b, km, None), p + 8
        elif km == 8:
            assert dx == 2 and dy == 2 and not is_const(fxnc) and not is_const(fync)
            fba = restrict_cnf(fxnc, y, b)
            assert not is_const(fba)
            check_child(args[p + 5], fxnc, need - 3, cur_id)
            check_child(args[p + 6], fync, need - 3, cur_id)
            check_child(args[p + 7], fba, need - 5, cur_id)
            return (x, y, a, b, km, None), p + 8
        elif km == 9:
            assert dx + dy >= 3
            cv, dv, cid = args[p + 5], args[p + 6], args[p + 7]
            assert cv in (0, 1) and dv in (0, 1)
            fc = restrict_cnf(cls, x, cv)
            assert not is_const(fc)
            fcd = restrict_cnf(fc, y, dv)
            assert not is_const(fcd)
            check_child(cid, fcd, need - (dx + dy), cur_id)
            return (x, y, a, b, km, None), p + 8
        elif km == 10:
            # Rule A: dx=2, dy=2, zero-slack cascade at (1-a, 1-b) -> 5 deaths at x=a (side=0) or y=b (side=1)
            side, s1, s2, s3, s4 = args[p + 5:p + 10]
            assert dx == 2 and dy == 2 and side in (0, 1)
            fnn = restrict_cnf(fxnc, y, 1 - b)
            assert not is_const(fxnc) and not is_const(fync) and not is_const(fxc) and not is_const(fyc) and not is_const(fnn)
            check_child(s1, fxnc, need - 3, cur_id)
            check_child(s2, fync, need - 3, cur_id)
            check_child(s3, fnn, need - 5, cur_id)
            check_child(s4, fxc if side == 0 else fyc, need - 5, cur_id)
            return (x, y, a, b, km, None), p + 10
        elif km == 11:
            # Rule B: dx=2, fo(y)=1 (fync >= need-2), fo(x)=2 (fxnc >= need-3), zero-slack at x=a (fxc >= need-5) -> 4 deaths at (1-a, 1-b)
            s1, s2, s3, s4 = args[p + 5:p + 9]
            fnn = restrict_cnf(fxnc, y, 1 - b)
            assert dx == 2 and not is_const(fync) and not is_const(fxnc) and not is_const(fxc) and not is_const(fyc) and not is_const(fnn)
            check_child(s1, fync, need - 2, cur_id)
            check_child(s2, fxnc, need - 3, cur_id)
            check_child(s3, fxc, need - 5, cur_id)
            check_child(s4, fnn, need - 4, cur_id)
            return (x, y, a, b, km, None), p + 9
        elif km == 12:
            # Rule B sym: dy=2, fo(x)=1, fo(y)=2, zero-slack at y=b -> 4 deaths at (1-a, 1-b)
            s1, s2, s3, s4 = args[p + 5:p + 9]
            fnn = restrict_cnf(fxnc, y, 1 - b)
            assert dy == 2 and not is_const(fxnc) and not is_const(fync) and not is_const(fyc) and not is_const(fxc) and not is_const(fnn)
            check_child(s1, fxnc, need - 2, cur_id)
            check_child(s2, fync, need - 3, cur_id)
            check_child(s3, fyc, need - 5, cur_id)
            check_child(s4, fnn, need - 4, cur_id)
            return (x, y, a, b, km, None), p + 9
        elif km in (13, 14):
            # Rule C: fo(g*)=1 forced (dx=2 & fync>=need-2 & fxnc>=need-3 & fxc>=need-5 for km=13, sym for km=14),
            # plus Zero-Slack F1 Wire-Counting on pairwise-distinct F1 set U containing y (km=13) or x (km=14)!
            s1, s2, s3, uc = args[p + 5:p + 9]
            assert uc >= 2
            if km == 13:
                target_v = y
                assert dx == 2 and not is_const(fync) and not is_const(fxnc) and not is_const(fxc) and not is_const(fyc)
                check_child(s1, fync, need - 2, cur_id)
                check_child(s2, fxnc, need - 3, cur_id)
                check_child(s3, fxc, need - 5, cur_id)
            else:
                target_v = x
                assert dy == 2 and not is_const(fxnc) and not is_const(fync) and not is_const(fyc) and not is_const(fxc)
                check_child(s1, fxnc, need - 2, cur_id)
                check_child(s2, fync, need - 3, cur_id)
                check_child(s3, fyc, need - 5, cur_id)
            u_list = []
            q = p + 9
            for _ in range(uc):
                uv, uctrl, upr = args[q:q + 3]
                assert uctrl in (0, 1) and depends_on(cls, uv)
                fn_u = restrict_cnf(cls, uv, 1 - uctrl)
                assert not is_const(fn_u)
                check_child(upr, fn_u, need - 2, cur_id)
                u_list.append((uv, uctrl))
                q += 3
            sig_step = args[q]
            q += 1
            # Verify all variables in U are distinct and target_v is in U with its controlling polarity!
            uvars = [uv for uv, _ in u_list]
            assert len(set(uvars)) == uc
            assert (target_v, b if km == 13 else a) in u_list
            # Verify all pairs of F1 gates in U are pairwise distinct!
            fcs = [restrict_cnf(cls, uv, uctrl) for uv, uctrl in u_list]
            for i1 in range(uc):
                for i2 in range(i1 + 1, uc):
                    v1, _ = u_list[i1]
                    v2, _ = u_list[i2]
                    assert depends_on(fcs[i1], v2) or depends_on(fcs[i2], v1) or fcs[i1] != fcs[i2], \
                        f"Step {cur_id}: U gates {v1}, {v2} not guaranteed distinct!"
            # Compute fsig and count R (members with U-avoiding path to out!)
            fsig = cls
            for uv, uctrl in u_list:
                fsig = restrict_cnf(fsig, uv, uctrl)
            assert not is_const(fsig)
            r_cnt = 0
            target_in_R = False
            for idx, (uv, uctrl) in enumerate(u_list):
                f_no_k = cls
                for jdx, (ov, octrl) in enumerate(u_list):
                    if jdx != idx:
                        f_no_k = restrict_cnf(f_no_k, ov, octrl)
                if depends_on(f_no_k, uv):
                    r_cnt += 1
                    if uv == target_v:
                        target_in_R = True
            assert not target_in_R
            # Verify every other q in U \ {target_v} still leaves target_v essential at v_q = ctrl_q!
            for idx, (uv, uctrl) in enumerate(u_list):
                if uv != target_v:
                    assert depends_on(fcs[idx], target_v), f"Step {cur_id}: F1 gate {uv} cuts off {target_v}!"
            # Verify zero-slack lower bound B(fsig) >= need - (uc + r_cnt) - 1!
            check_child(sig_step, fsig, need - (uc + r_cnt) - 1, cur_id)
            return (x, y, a, b, km, None), q
        elif km == 99 and allow_descent:
            # Zero-Slack Cascade-to-Gate-K Descent branch!
            z, p00, p00_z1, p10, p10_z0, p01, p01_z0 = args[p + 5:p + 12]
            assert a == 1 and b == 1 and dx == 2 and dy == 2
            assert z != x and z != y and depends_on(cls, z)
            f00 = restrict_cnf(fxnc, y, 0)
            f00_z1 = restrict_cnf(f00, z, 1)
            f10 = restrict_cnf(fxc, y, 0)
            f10_z0 = restrict_cnf(f10, z, 0)
            f01 = restrict_cnf(fxnc, y, 1)
            f01_z0 = restrict_cnf(f01, z, 0)
            assert not is_const(f00) and not is_const(f00_z1)
            assert not is_const(f10) and not is_const(f10_z0)
            assert not is_const(f01) and not is_const(f01_z0)
            assert depends_on(f00, z) and depends_on(f10, z) and depends_on(f01, z)
            assert depends_on(fxc, z) and depends_on(fyc, z)
            check_child(p00, f00, need - 6, cur_id)
            check_child(p00_z1, f00_z1, need - 7, cur_id)
            check_child(p10, f10, need - 6, cur_id)
            check_child(p10_z0, f10_z0, need - 7, cur_id)
            check_child(p01, f01, need - 6, cur_id)
            check_child(p01_z0, f01_z0, need - 7, cur_id)
            return (x, y, a, b, km, z), p + 12
        else:
            raise AssertionError(f"Unknown/disallowed FIRST_GATE mode {km} at step {cur_id}")

    for cur_id in range(nsteps):
        toks = lines[cur_id + 1].split()
        sid = int(toks[0])
        assert sid == cur_id
        need = int(toks[1])
        m = int(toks[2])
        cls = tuple(int(toks[3 + i]) for i in range(m))
        assert cls == normalize_cnf(cls), f"Step {sid}: clauses not normalized"
        rule = toks[3 + m]
        args = [int(x) for x in toks[4 + m:]]
        rule_counts[rule] = rule_counts.get(rule, 0) + 1

        if rule == "TRIV":
            assert need <= 0
        elif rule == "ESS":
            assert not is_const(cls)
            assert need <= ess_mask(cls).bit_count() - 1
        elif rule == "NON_RO":
            assert not is_const(cls)
            assert need <= ess_mask(cls).bit_count() and not is_read_once(cls)
        elif rule == "PIN_1":
            v, val, cid = args
            assert val in (0, 1) and depends_on(cls, v)
            fv = restrict_cnf(cls, v, val)
            assert not is_const(fv)
            check_child(cid, fv, need - 1, cur_id)
        elif rule == "SPLIT_2":
            v, c0, c1 = args
            assert depends_on(cls, v)
            f0, f1 = restrict_cnf(cls, v, 0), restrict_cnf(cls, v, 1)
            assert not is_const(f0) and not is_const(f1)
            check_child(c0, f0, need - 2, cur_id)
            check_child(c1, f1, need - 2, cur_id)
        elif rule in ("F1_PAIR_NN", "F1_PAIR_CN", "F1_PAIR_NC", "F1_PAIR_CC"):
            v1, a1, pr1, v2, a2, pr2, skm, sks = args[:8]
            assert v1 != v2 and a1 in (0, 1) and a2 in (0, 1)
            assert depends_on(cls, v1) and depends_on(cls, v2)
            fn1 = restrict_cnf(cls, v1, 1 - a1)
            fn2 = restrict_cnf(cls, v2, 1 - a2)
            assert not is_const(fn1) and not is_const(fn2)
            check_child(pr1, fn1, need - 2, cur_id)
            check_child(pr2, fn2, need - 2, cur_id)
            fc1 = restrict_cnf(cls, v1, a1)
            fc2 = restrict_cnf(cls, v2, a2)
            fnn = restrict_cnf(fn1, v2, 1 - a2)
            can_share = (not depends_on(fc1, v2)) and (not depends_on(fc2, v1)) and (fc1 == fc2)
            if can_share:
                if skm == 1:
                    assert not is_const(fc1)
                    check_child(sks, fc1, need - 2, cur_id)
                elif skm == 2:
                    assert not is_const(fnn)
                    check_child(sks, fnn, need - 1, cur_id)
                else:
                    raise AssertionError(f"Step {sid}: can_share not killed")
            if rule == "F1_PAIR_NN":
                assert not is_const(fnn)
                check_child(args[8], fnn, need - 2, cur_id)
            elif rule == "F1_PAIR_CN":
                fcn = restrict_cnf(fc1, v2, 1 - a2)
                assert not is_const(fcn)
                check_child(args[8], fcn, need - 3, cur_id)
            elif rule == "F1_PAIR_NC":
                fnc = restrict_cnf(fn1, v2, a2)
                assert not is_const(fnc)
                check_child(args[8], fnc, need - 3, cur_id)
            elif rule == "F1_PAIR_CC":
                assert depends_on(fc1, v2) and depends_on(fc2, v1)
                fcc = restrict_cnf(fc1, v2, a2)
                assert not is_const(fc1) and not is_const(fc2) and not is_const(fcc)
                check_child(args[8], fc1, need - 3, cur_id)
                check_child(args[9], fc2, need - 3, cur_id)
                check_child(args[10], fcc, need - 4, cur_id)
        elif rule == "FIRST_GATE":
            assert not is_const(cls)
            em = ess_mask(cls)
            vars_ = [i for i in range(64) if (em >> i) & 1]
            assert len(vars_) >= 2
            seen = set()
            p = 0
            while p < len(args):
                (x, y, a, b, km, _), p = check_fg_quad(cls, need, cur_id, args, p, allow_descent=False)
                assert x in vars_ and y in vars_
                seen.add((x, y, a, b))
            expected_quads = {(vars_[i], vars_[j], a, b)
                              for i in range(len(vars_)) for j in range(i + 1, len(vars_))
                              for a in (0, 1) for b in (0, 1)}
            assert seen == expected_quads, f"Step {sid}: FIRST_GATE incomplete!"
        elif rule == "DAG_DESCENT_FG":
            # Full audited Zero-Slack Topological-Descent First-Gate Rule!
            assert not is_const(cls)
            em = ess_mask(cls)
            vars_ = [i for i in range(64) if (em >> i) & 1]
            k = len(vars_)
            assert k >= 3
            # 1. Verify global bounds: for EVERY v in vars_, B(f|_{v=0}) >= need-3 and B(f|_{v=1}) >= need-5!
            p = 0
            for v in vars_:
                s0, s1 = args[p], args[p + 1]
                p += 2
                fv0, fv1 = restrict_cnf(cls, v, 0), restrict_cnf(cls, v, 1)
                assert not is_const(fv0) and not is_const(fv1)
                check_child(s0, fv0, need - 3, cur_id)
                check_child(s1, fv1, need - 5, cur_id)
            # 2. Verify all 4*C(k,2) quads are either killed (km <= 14) or satisfy Descent checks (km == 99)!
            seen = set()
            descent_quads = []
            while p < len(args):
                (x, y, a, b, km, z), p = check_fg_quad(cls, need, cur_id, args, p, allow_descent=True)
                assert x in vars_ and y in vars_
                seen.add((x, y, a, b))
                if km == 99:
                    descent_quads.append((x, y, z))
            expected_quads = {(vars_[i], vars_[j], a, b)
                              for i in range(k) for j in range(i + 1, k)
                              for a in (0, 1) for b in (0, 1)}
            assert seen == expected_quads, f"Step {sid}: DAG_DESCENT_FG incomplete!"
            # 3. For every Descent quad (x, y, z), verify Check 6 essentiality:
            #    for EVERY w in vars_ \ {x, y, z}, f|_{z=1} depends on w!
            for (x, y, z) in descent_quads:
                fz1 = restrict_cnf(cls, z, 1)
                for w in vars_:
                    if w not in (x, y, z):
                        assert depends_on(fz1, w), f"Step {sid}: f|_{{z={z}=1}} does not depend on w={w}!"
        else:
            raise AssertionError(f"Unknown rule {rule}")

        verified[cur_id] = (cls, need)

    root_cls, root_need = verified[-1]
    assert root_cls == expected_clauses, f"{cert_name}: root CNF mismatch!"
    assert root_need == expected_need, f"{cert_name}: root need {root_need} != {expected_need}"
    sha = hashlib.sha256(open(cert_path, "rb").read()).hexdigest()[:16]
    print(f"  [KERNEL OK] {cert_name:20s} >= {root_need:2d} | steps={nsteps:5d} | sha256={sha}... | rules={rule_counts} | fg_modes={fg_mode_counts}")
    return True

def main():
    q3_edges = [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))]
    eid = {e: i for i, e in enumerate(q3_edges)}
    cls_q3 = [0] * 8
    for i, (u, v) in enumerate(q3_edges):
        cls_q3[u] |= 1 << i
        cls_q3[v] |= 1 << i
    q3_cnf = normalize_cnf(cls_q3)
    par00 = restrict_cnf(restrict_cnf(q3_cnf, eid[(0,1)], 0), eid[(2,3)], 0)
    sub8 = restrict_cnf(restrict_cnf(par00, eid[(0,2)], 1), eid[(4,6)], 0)

    print("=== STEP 1: Independent Kernel Verification of B(COVER(Q_3)) = 19 Certificates ===")
    verify_certificate(os.path.join(CERT_DIR, "Q3_par00_sub8_10.cert"), sub8, 10)
    verify_certificate(os.path.join(CERT_DIR, "COVER_Q3_par00_14.cert"), par00, 14)
    verify_certificate(os.path.join(CERT_DIR, "COVER_Q3_19.cert"), q3_cnf, 19)

    print("\n=== STEP 2: Verify Matching 19-Gate Monotone Circuit on All 2^12 = 4096 Inputs ===")
    N = 1 << 12
    v = [0] * 12
    for i in range(12):
        for m in range(N):
            if (m >> i) & 1:
                v[i] |= 1 << m
    target = (1 << N) - 1
    for c in q3_cnf:
        cl = 0
        for i in range(12):
            if (c >> i) & 1:
                cl |= v[i]
        target &= cl
    # 19-gate matching circuit using vertical matching {0-4, 1-5, 2-6, 3-7}
    g = []
    def AND(a, b): g.append(a & b); return g[-1]
    def OR(a, b):  g.append(a | b); return g[-1]
    f04 = OR(v[eid[(0,4)]], AND(OR(v[eid[(0,1)]], v[eid[(0,2)]]), OR(v[eid[(4,5)]], v[eid[(4,6)]])))
    f15 = OR(v[eid[(1,5)]], AND(OR(v[eid[(0,1)]], v[eid[(1,3)]]), OR(v[eid[(4,5)]], v[eid[(5,7)]])))
    f26 = OR(v[eid[(2,6)]], AND(OR(v[eid[(0,2)]], v[eid[(2,3)]]), OR(v[eid[(4,6)]], v[eid[(6,7)]])))
    f37 = OR(v[eid[(3,7)]], AND(OR(v[eid[(1,3)]], v[eid[(2,3)]]), OR(v[eid[(5,7)]], v[eid[(6,7)]])))
    out = AND(AND(f04, f15), AND(f26, f37))
    assert len(g) == 19 and out == target
    print("  [UB OK] Explicit 19-gate monotone circuit verified on all 4096/4096 inputs!")

    print("\n=== STEP 3: Negative Regression Test (Reject Bad DAG_DESCENT_FG Missing Essentiality) ===")
    # Craft a malformed DAG_DESCENT_FG with a missing quad to ensure exhaustiveness check rejects it
    with open(os.path.join(CERT_DIR, "COVER_Q3_19.cert")) as fh:
        bad_lines = fh.readlines()
    # Truncate the last 12 tokens of the root DAG_DESCENT_FG step (drops 1 descent quad)
    root_toks = bad_lines[-1].strip().split()
    bad_lines[-1] = " ".join(root_toks[:-12]) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".cert", delete=False) as tf:
        tf.writelines(bad_lines)
        bad_path = tf.name
    rejected = False
    try:
        verify_certificate(bad_path, q3_cnf, 19)
    except AssertionError:
        rejected = True
    finally:
        os.unlink(bad_path)
    assert rejected
    print("  [REGRESSION OK] Malformed incomplete DAG_DESCENT_FG certificate REJECTED.")
    print("\nTHEOREM VERIFIED: B(COVER(Q_3)) = C(COVER(Q_3)) = B_mon(COVER(Q_3)) = 19 EXACT (EXIT 0).")

if __name__ == "__main__":
    main()
