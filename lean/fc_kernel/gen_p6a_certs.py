#!/usr/bin/env python3
"""
Phase 6A Pure-Kernel Proof-Term Compiler (`gen_p6a_certs.py`).

Compiles `.cert` DAG certificates into 100% pure Lean 4.36.0 kernel proof modules
under `FcKernel/Certs/P6A_*.lean`:
  1. `K4_4w0_x0.cert` (35,613 steps) & `K4_5w0_x0.cert` (136,204 steps)
  2. All 19 `Q3_sdiag` certificates (`manifest.json`, 67,173 steps)

Key optimization (100% pure kernel, ZERO `sorry`, ZERO `native_decide`, ZERO extra axioms):
- Exact CNF variable-relabeling isomorphism deduplication via `FcKernel.P4.cnf_relabel`:
  collapses symmetric sub-problems (e.g., `K4_5w0_x0`: 136,204 -> ~392 steps, 347x reduction;
  `K4_4w0_x0`: 35,613 -> ~319 steps, 111x reduction; `Q3_sdiag`: 67,173 -> ~2,971 steps, 22x reduction)
  while preserving topological acyclicity and verifying every mandatory `F1_PAIR_CC` soundness guard.
- Hoists per-`FIRST_GATE` aliased child lemmas once per distinct child so `cnf_relabel` runs once
  per restricted child rather than per `(x, y, a, b)` quad.
- Byte-balanced level-sharded LPT chunking (with small-level coalescing) for fast `-j 8` builds.

Strictly writes ONLY `FcKernel/Certs/P6A_*.lean`.
"""

import argparse
import json
import os
import sys
import time
from collections import Counter, defaultdict

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_OUT_DIR = os.path.join(SCRIPT_DIR, "FcKernel", "Certs")
DEFAULT_BATCH3_DIR = os.path.normpath(os.path.join(SCRIPT_DIR, "..", "climber", "certs_batch3"))
DEFAULT_Q3SDIAG_DIR = os.path.normpath(os.path.join(SCRIPT_DIR, "..", "climber", "certs_batch2", "Q3_sdiag"))


def mask_to_clause(m: int) -> tuple[int, ...]:
    return tuple(i for i in range(64) if (m >> i) & 1)


def lean_normalize_cnf(clauses: list[tuple[int, ...]]) -> tuple[tuple[int, ...], ...]:
    if any(len(c) == 0 for c in clauses):
        return ((),)
    uniq = sorted(set(tuple(sorted(set(c))) for c in clauses), key=lambda c: (len(c), c))
    keep = []
    for c in uniq:
        sc = set(c)
        if not any(set(k).issubset(sc) for k in keep):
            keep.append(c)
    return tuple(keep)


def lean_restrict_cnf(f: tuple[tuple[int, ...], ...], v: int, val: bool) -> tuple[tuple[int, ...], ...]:
    if val:
        return tuple(c for c in f if v not in c)
    else:
        return lean_normalize_cnf([tuple(x for x in c if x != v) for c in f])


def lean_ess_vars(f: tuple[tuple[int, ...], ...]) -> list[int]:
    s = set()
    for c in f:
        s.update(c)
    return sorted(s)


def lean_depends_on(f: tuple[tuple[int, ...], ...], v: int) -> bool:
    return any(v in c for c in f)


def fmt_clause(c: tuple[int, ...]) -> str:
    return "[" + ", ".join(str(x) for x in c) + "]"


def fmt_cnf(f: tuple[tuple[int, ...], ...]) -> str:
    return "[" + ", ".join(fmt_clause(c) for c in f) + "]"


def fmt_bool(b: bool) -> str:
    return "true" if b else "false"


def fmt_nat_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def parse_cert(cert_path: str):
    with open(cert_path) as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    hdr = lines[0].split()
    assert hdr[0] == "CERT", f"Bad cert header in {cert_path}"
    cert_name = hdr[1]
    nsteps = int(hdr[2])
    assert len(lines) == nsteps + 1, f"Expected {nsteps} steps in {cert_path}, got {len(lines) - 1}"
    steps = []
    for cur_id in range(nsteps):
        toks = lines[cur_id + 1].split()
        sid = int(toks[0])
        assert sid == cur_id
        need = int(toks[1])
        m = int(toks[2])
        cls_masks = [int(toks[3 + i]) for i in range(m)]
        cnf = lean_normalize_cnf([mask_to_clause(c) for c in cls_masks])
        rule = toks[3 + m]
        args = [int(x) for x in toks[4 + m:]]
        steps.append((sid, need, cnf, rule, args))
    return cert_name, steps


def step_children(rule: str, args: list[int]) -> set[int]:
    deps = set()
    if rule in ("TRIV", "ESS", "NON_RO"):
        pass
    elif rule == "PIN_1":
        deps.add(args[2])
    elif rule == "SPLIT_2":
        deps.add(args[1])
        deps.add(args[2])
    elif rule in ("F1_PAIR_NN", "F1_PAIR_CN", "F1_PAIR_NC", "F1_PAIR_CC"):
        deps.add(args[2])
        deps.add(args[5])
        if args[6] in (1, 2):
            deps.add(args[7])
        if rule == "F1_PAIR_CC":
            deps.update(args[8:11])
        else:
            deps.add(args[8])
    elif rule == "FIRST_GATE":
        p = 0
        while p < len(args):
            km = args[p + 4]
            if km in (1, 2, 3, 4):
                deps.add(args[p + 5])
                p += 6
            elif km in (5, 6):
                deps.add(args[p + 5])
                deps.add(args[p + 6])
                p += 7
            elif km in (7, 8):
                deps.add(args[p + 5])
                deps.add(args[p + 6])
                deps.add(args[p + 7])
                p += 8
            elif km == 9:
                deps.add(args[p + 7])
                p += 8
            else:
                raise ValueError(f"Unknown FIRST_GATE km={km}")
    else:
        raise ValueError(f"Unknown rule {rule}")
    return deps


# ==============================================================================
# Exact CNF Variable-Relabeling Isomorphism Deduplication
# ==============================================================================

def cnf_sig(cnf: tuple[tuple[int, ...], ...]):
    vs = lean_ess_vars(cnf)
    clens = tuple(sorted(len(c) for c in cnf))
    v_cls = {v: [] for v in vs}
    for c in cnf:
        lc = len(c)
        for v in c:
            v_cls[v].append(lc)
    v_col = {v: tuple(sorted(v_cls[v])) for v in vs}
    c_col = [tuple(sorted(v_col[v] for v in c)) for c in cnf]
    v_col2 = {
        v: (v_col[v], tuple(sorted(c_col[ci] for ci, c in enumerate(cnf) if v in c)))
        for v in vs
    }
    c_col2 = tuple(sorted((len(c), tuple(sorted(v_col2[v] for v in c))) for c in cnf))
    return (clens, c_col2)


def find_cnf_iso(cnf1: tuple[tuple[int, ...], ...], cnf2: tuple[tuple[int, ...], ...]):
    """Find bijection perm: vars(cnf1) -> vars(cnf2) such that mapClauses(perm, cnf1) == cnf2 (as sets)."""
    if len(cnf1) != len(cnf2):
        return None
    if cnf1 == cnf2:
        return {}
    vs1 = lean_ess_vars(cnf1)
    vs2 = lean_ess_vars(cnf2)
    if len(vs1) != len(vs2):
        return None
    if not vs1:
        return {} if cnf1 == cnf2 else None

    def get_colors(cnf, vs):
        vc = {v: tuple(sorted(len(c) for c in cnf if v in c)) for v in vs}
        for _ in range(2):
            cc = [tuple(sorted(vc[v] for v in c)) for c in cnf]
            vc = {v: (vc[v], tuple(sorted(cc[ci] for ci, c in enumerate(cnf) if v in c))) for v in vs}
        return vc

    vc1 = get_colors(cnf1, vs1)
    vc2 = get_colors(cnf2, vs2)
    b1 = defaultdict(list)
    b2 = defaultdict(list)
    for v in vs1:
        b1[vc1[v]].append(v)
    for v in vs2:
        b2[vc2[v]].append(v)
    if set(b1.keys()) != set(b2.keys()):
        return None
    for k in b1:
        if len(b1[k]) != len(b2[k]):
            return None

    cls1_by_v = {v: [] for v in vs1}
    for c in cnf1:
        for v in c:
            cls1_by_v[v].append(c)
    cls2_set = set(cnf2)

    order = sorted(vs1, key=lambda v: (len(b1[vc1[v]]), -len(cls1_by_v[v]), v))
    pos = {v: i for i, v in enumerate(order)}
    check_at = [[] for _ in range(len(order))]
    for c in cnf1:
        mx = max(pos[v] for v in c)
        check_at[mx].append(c)

    co1 = {v: Counter() for v in vs1}
    for c in cnf1:
        lc = len(c)
        for u in c:
            for w in c:
                if u != w:
                    co1[u][(w, lc)] += 1
    co2 = {v: Counter() for v in vs2}
    for c in cnf2:
        lc = len(c)
        for u in c:
            for w in c:
                if u != w:
                    co2[u][(w, lc)] += 1

    prev_co = []
    for i, u in enumerate(order):
        pcs = []
        for j in range(i):
            w = order[j]
            d = {}
            for (ww, lc), cnt in co1[u].items():
                if ww == w:
                    d[lc] = cnt
            if d:
                pcs.append((w, d))
        prev_co.append(pcs)

    mapping = {}
    used = set()

    def bt(idx: int) -> bool:
        if idx == len(order):
            return True
        u = order[idx]
        cands = b2[vc1[u]]
        pcs = prev_co[idx]
        chk = check_at[idx]
        for v2 in cands:
            if v2 in used:
                continue
            ok = True
            for w1, d in pcs:
                w2 = mapping[w1]
                for lc, cnt in d.items():
                    if co2[v2][(w2, lc)] != cnt:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            mapping[u] = v2
            for c in chk:
                mc = tuple(sorted(mapping[x] for x in c))
                if mc not in cls2_set:
                    ok = False
                    break
            if ok:
                used.add(v2)
                if bt(idx + 1):
                    return True
                used.remove(v2)
            del mapping[u]
        return False

    if bt(0):
        # Sanity check exact mapped clause set equality
        mapped = {tuple(sorted(mapping[x] for x in c)) for c in cnf1}
        assert mapped == cls2_set
        return mapping
    return None


def perm_to_list(perm: dict[int, int]) -> list[int]:
    if not perm:
        return []
    max_k = max(perm.keys())
    return [perm.get(i, i) for i in range(max_k + 1)]


def compress_steps(steps, enable_compress: bool = True):
    """
    Returns (alias, reachable_sids):
      alias[sid] = (rep_sid, perm_dict) with rep_sid <= sid, steps[rep_sid].need >= steps[sid].need,
                   and mapClauses(perm_dict, steps[sid].cnf) == steps[rep_sid].cnf (as sets).
      reachable_sids = sorted list of representative step IDs reachable from the root.
    """
    n = len(steps)
    alias = {}
    if not enable_compress:
        for sid in range(n):
            alias[sid] = (sid, {})
    else:
        buckets = defaultdict(list)  # sig -> list of (rep_sid, rep_cnf, rep_need)
        for sid, need, cnf, rule, args in steps:
            sig = cnf_sig(cnf)
            found = None
            for rsid, rcnf, rneed in buckets[sig]:
                if rneed >= need:
                    m = find_cnf_iso(cnf, rcnf)
                    if m is not None:
                        found = (rsid, m)
                        break
            if found is not None:
                alias[sid] = found
            else:
                alias[sid] = (sid, {})
                buckets[sig].append((sid, cnf, need))

    root_rep, _ = alias[n - 1]
    reach = {root_rep}
    stack = [root_rep]
    while stack:
        u = stack.pop()
        _, _, _, rule, args = steps[u]
        for c in step_children(rule, args):
            rc, _ = alias[c]
            assert rc < u, f"Topological cycle detected: rep {rc} >= {u}"
            if rc not in reach:
                reach.add(rc)
                stack.append(rc)
    return alias, sorted(reach)


# ==============================================================================
# Pure-Kernel Proof-Term Emitter
# ==============================================================================

def emit_step(sid: int, steps, alias) -> str:
    _, need, cnf, rule, args = steps[sid]

    def direct_ref(cid: int) -> str:
        rsid, perm = alias[cid]
        if rsid == cid or (not perm and steps[cid][2] == steps[rsid][2]):
            return f"s_{rsid}"
        m_list = perm_to_list(perm)
        return f"(cnf_relabel {fmt_nat_list(m_list)} rfl rfl s_{rsid})"

    f_str = fmt_cnf(cnf)
    sig = f"theorem s_{sid} : FcLB (evalCNF {f_str}) {need} :="

    if rule == "TRIV":
        assert need == 0
        return f"{sig}\n  cnf_triv {f_str}\n"

    if rule == "ESS":
        return f"{sig}\n  cnf_ess rfl (le_of_ble rfl)\n"

    if rule == "NON_RO":
        return f"{sig}\n  cnf_non_ro rfl (le_of_ble rfl) rfl\n"

    if rule == "PIN_1":
        v, val_i, cid = args
        val = bool(val_i)
        assert steps[cid][2] == lean_restrict_cnf(cnf, v, val)
        return (
            f"{sig}\n"
            f"  cnf_pin1 (v := {v}) (val := {fmt_bool(val)}) rfl rfl rfl rfl (le_of_ble rfl) {direct_ref(cid)}\n"
        )

    if rule == "SPLIT_2":
        v, c0, c1 = args
        assert steps[c0][2] == lean_restrict_cnf(cnf, v, False)
        assert steps[c1][2] == lean_restrict_cnf(cnf, v, True)
        return (
            f"{sig}\n"
            f"  cnf_split2 (v := {v}) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) {direct_ref(c0)} {direct_ref(c1)}\n"
        )

    if rule in ("F1_PAIR_NN", "F1_PAIR_CN", "F1_PAIR_NC", "F1_PAIR_CC"):
        v1, a1_i, pr1, v2, a2_i, pr2, skm, sks = args[:8]
        a1, a2 = bool(a1_i), bool(a2_i)
        fn1 = lean_restrict_cnf(cnf, v1, not a1)
        fn2 = lean_restrict_cnf(cnf, v2, not a2)
        fc1 = lean_restrict_cnf(cnf, v1, a1)
        fc2 = lean_restrict_cnf(cnf, v2, a2)
        assert steps[pr1][2] == fn1
        assert steps[pr2][2] == fn2

        if rule == "F1_PAIR_CC":
            c1, c2, cc = args[8], args[9], args[10]
            # MANDATORY SOUNDNESS GUARD!
            assert lean_depends_on(fc1, v2) and lean_depends_on(fc2, v1), f"Step {sid}: unguarded F1_PAIR_CC"
            assert steps[c1][2] == fc1
            assert steps[c2][2] == fc2
            assert steps[cc][2] == lean_restrict_cnf(fc1, v2, a2)
            return (
                f"{sig}\n"
                f"  cnf_f1_pair_cc (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    rfl rfl rfl rfl rfl\n"
                f"    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                f"    {direct_ref(pr1)} {direct_ref(pr2)} {direct_ref(c1)} {direct_ref(c2)} {direct_ref(cc)}\n"
            )

        if rule == "F1_PAIR_NN":
            cnn = args[8]
            assert steps[cnn][2] == lean_restrict_cnf(fn1, v2, not a2)
            return (
                f"{sig}\n"
                f"  cnf_f1_pair_nn (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                f"    {direct_ref(pr1)} {direct_ref(pr2)} {direct_ref(cnn)}\n"
            )

        if lean_depends_on(fc1, v2):
            hshare = f"(f1Share_dep1 (fc1 := {fmt_cnf(fc1)}) rfl rfl rfl rfl)"
        elif lean_depends_on(fc2, v1):
            hshare = f"(f1Share_dep2 (fc2 := {fmt_cnf(fc2)}) rfl rfl rfl rfl)"
        elif fc1 != fc2:
            hshare = f"(f1Share_neq (fc1 := {fmt_cnf(fc1)}) (fc2 := {fmt_cnf(fc2)}) rfl rfl rfl rfl rfl rfl)"
        elif skm == 1:
            hshare = f"(f1Share_skm1 rfl rfl rfl (le_of_ble rfl) {direct_ref(sks)})"
        elif skm == 2:
            hshare = f"(f1Share_skm2 (fn1 := {fmt_cnf(fn1)}) rfl rfl rfl rfl rfl (le_of_ble rfl) {direct_ref(sks)})"
        else:
            raise AssertionError(f"Step {sid}: cannot construct hshare")

        if rule == "F1_PAIR_CN":
            ccn = args[8]
            assert steps[ccn][2] == lean_restrict_cnf(fc1, v2, not a2)
            return (
                f"{sig}\n"
                f"  cnf_f1_pair_cn (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    {hshare}\n"
                f"    rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                f"    {direct_ref(pr1)} {direct_ref(pr2)} {direct_ref(ccn)}\n"
            )
        else:
            cnc = args[8]
            assert steps[cnc][2] == lean_restrict_cnf(fn1, v2, a2)
            return (
                f"{sig}\n"
                f"  cnf_f1_pair_nc (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    {hshare}\n"
                f"    rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                f"    {direct_ref(pr1)} {direct_ref(pr2)} {direct_ref(cnc)}\n"
            )

    if rule == "FIRST_GATE":
        vs = lean_ess_vars(cnf)
        quads = {}
        p = 0
        while p < len(args):
            x, y, a_i, b_i, km = args[p:p + 5]
            a, b = bool(a_i), bool(b_i)
            if km in (1, 2, 3, 4):
                quads[(x, y, a, b)] = (km, args[p + 5])
                p += 6
            elif km in (5, 6):
                quads[(x, y, a, b)] = (km, args[p + 5], args[p + 6])
                p += 7
            elif km in (7, 8):
                quads[(x, y, a, b)] = (km, args[p + 5], args[p + 6], args[p + 7])
                p += 8
            elif km == 9:
                quads[(x, y, a, b)] = (km, bool(args[p + 5]), bool(args[p + 6]), args[p + 7])
                p += 8
            else:
                raise ValueError(f"Unknown km={km}")

        rcnf = {}
        need_hr = set()
        need_hn = set()
        need_ch = set()
        for v in vs:
            rcnf[(v, False)] = lean_restrict_cnf(cnf, v, False)
            rcnf[(v, True)] = lean_restrict_cnf(cnf, v, True)

        split_rows = len(vs) >= 6
        pfx = f"p{sid}_" if split_rows else ""
        hn_ref = f"{pfx}hn" if split_rows else "hn"

        def fg_ref(cid: int) -> str:
            rsid, perm = alias[cid]
            if rsid == cid or (not perm and steps[cid][2] == steps[rsid][2]):
                return f"s_{rsid}"
            need_ch.add(cid)
            return f"{pfx}c_{cid}"

        def build_quad(x: int, y: int, a: bool, b: bool) -> str:
            info = quads[(x, y, a, b)]
            km = info[0]
            fxc = rcnf[(x, a)]
            fyc = rcnf[(y, b)]
            dx = 2 if lean_depends_on(fyc, x) else 1
            dy = 2 if lean_depends_on(fxc, y) else 1
            hrx = f"{pfx}r{int(a)}_{x}"
            hrxn = f"{pfx}r{int(not a)}_{x}"
            hry = f"{pfx}r{int(b)}_{y}"
            hryn = f"{pfx}r{int(not b)}_{y}"
            hnx = f"{pfx}n{int(a)}_{x}"
            hnxn = f"{pfx}n{int(not a)}_{x}"
            hny = f"{pfx}n{int(b)}_{y}"

            if km == 1:
                cid = info[1]
                need_hr.add((x, a))
                if dx == 1:
                    return f"(fg_km1_d1 {hn_ref} {hrx} rfl (le_of_ble rfl) {fg_ref(cid)})"
                else:
                    need_hr.add((y, b))
                    need_hn.add((y, b))
                    return f"(fg_km1_d2 {hn_ref} {hny} {hrx} {hry} rfl rfl (le_of_ble rfl) {fg_ref(cid)})"
            elif km == 2:
                cid = info[1]
                need_hr.add((y, b))
                if dy == 1:
                    return f"(fg_km2_d1 {hn_ref} {hry} rfl (le_of_ble rfl) {fg_ref(cid)})"
                else:
                    need_hr.add((x, a))
                    need_hn.add((x, a))
                    return f"(fg_km2_d2 {hn_ref} {hnx} {hrx} {hry} rfl rfl (le_of_ble rfl) {fg_ref(cid)})"
            elif km == 3:
                cid = info[1]
                need_hr.add((x, not a))
                need_hr.add((y, b))
                need_hn.add((y, b))
                return f"(fg_km3 {hn_ref} {hny} {hrxn} {hry} rfl rfl (le_of_ble rfl) {fg_ref(cid)})"
            elif km == 4:
                cid = info[1]
                need_hr.add((x, a))
                need_hn.add((x, a))
                need_hr.add((y, not b))
                return f"(fg_km4 {hn_ref} {hnx} {hrx} {hryn} rfl rfl (le_of_ble rfl) {fg_ref(cid)})"
            elif km == 5:
                c1, c2 = info[1], info[2]
                need_hr.add((x, a))
                need_hr.add((x, not a))
                need_hr.add((y, b))
                need_hn.add((y, b))
                return f"(fg_km5 {hn_ref} {hny} {hrx} {hrxn} {hry} rfl rfl (le_of_ble rfl) {fg_ref(c1)} rfl (le_of_ble rfl) {fg_ref(c2)})"
            elif km == 6:
                c1, c2 = info[1], info[2]
                need_hr.add((x, a))
                need_hn.add((x, a))
                need_hr.add((y, b))
                need_hr.add((y, not b))
                return f"(fg_km6 {hn_ref} {hnx} {hrx} {hry} {hryn} rfl rfl (le_of_ble rfl) {fg_ref(c1)} rfl (le_of_ble rfl) {fg_ref(c2)})"
            elif km == 7:
                c1, c2, c3 = info[1], info[2], info[3]
                need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                need_hn.update([(x, a), (y, b)])
                return (
                    f"(fg_km7 {hn_ref} {hnx} {hny} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                    f"rfl (le_of_ble rfl) {fg_ref(c1)} rfl (le_of_ble rfl) {fg_ref(c2)} rfl (le_of_ble rfl) {fg_ref(c3)})"
                )
            elif km == 8:
                c1, c2, c3 = info[1], info[2], info[3]
                need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                need_hn.update([(x, a), (x, not a), (y, b)])
                return (
                    f"(fg_km8 {hn_ref} {hnx} {hny} {hnxn} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                    f"rfl (le_of_ble rfl) {fg_ref(c1)} rfl (le_of_ble rfl) {fg_ref(c2)} rfl (le_of_ble rfl) {fg_ref(c3)})"
                )
            elif km == 9:
                cv, dv, cid = info[1], info[2], info[3]
                need_hr.update([(x, a), (y, b), (x, cv)])
                need_hn.add((x, cv))
                hrc = f"{pfx}r{int(cv)}_{x}"
                hnc_n = f"{pfx}n{int(cv)}_{x}"
                if dx == 1:
                    hdx_s = "(Or.inl rfl)"
                else:
                    need_hn.add((y, b))
                    hdx_s = f"(Or.inr ⟨rfl, {hny}, rfl⟩)"
                if dy == 1:
                    hdy_s = "(Or.inl rfl)"
                else:
                    need_hn.add((x, a))
                    hdy_s = f"(Or.inr ⟨rfl, {hnx}, rfl⟩)"
                return (
                    f"(fg_km9' (dx := {dx}) (dy := {dy}) (cv := {fmt_bool(cv)}) (dv := {fmt_bool(dv)}) "
                    f"{hn_ref} {hnc_n} {hrx} {hry} {hrc} rfl {hdx_s} {hdy_s} rfl (le_of_ble rfl) {fg_ref(cid)})"
                )
            else:
                raise ValueError(f"Unknown km={km}")

        row_terms = []
        for i in range(len(vs)):
            x = vs[i]
            row = "forall_mem_nil"
            for j in range(len(vs) - 1, i, -1):
                y = vs[j]
                q00 = build_quad(x, y, False, False)
                q01 = build_quad(x, y, False, True)
                q10 = build_quad(x, y, True, False)
                q11 = build_quad(x, y, True, True)
                row = f"(forall_mem_cons (forall_bool2 {q00} {q01} {q10} {q11}) {row})"
            row_terms.append(row)

        vs_str = fmt_nat_list(vs)
        hb = 8000000 if len(vs) >= 15 else 4000000
        lines_out = []
        if split_rows:
            lines_out.append(f"private theorem {hn_ref} : isNormCNF {f_str} = true := rfl")
            for v in vs:
                for val in (False, True):
                    if (v, val) in need_hr:
                        fc_s = fmt_cnf(rcnf[(v, val)])
                        lines_out.append(
                            f"private theorem {pfx}r{int(val)}_{v} : restrictCNF {f_str} {v} {fmt_bool(val)} = {fc_s} := rfl"
                        )
                    if (v, val) in need_hn:
                        fc_s = fmt_cnf(rcnf[(v, val)])
                        lines_out.append(
                            f"private theorem {pfx}n{int(val)}_{v} : isNormCNF {fc_s} = true := rfl"
                        )
            for cid in sorted(need_ch):
                rsid, perm = alias[cid]
                rneed = steps[rsid][1]
                ccnf_s = fmt_cnf(steps[cid][2])
                m_list = perm_to_list(perm)
                lines_out.append(
                    f"private theorem {pfx}c_{cid} : FcLB (evalCNF {ccnf_s}) {rneed} := "
                    f"cnf_relabel {fmt_nat_list(m_list)} rfl rfl s_{rsid}"
                )
            row_names = []
            for i, row in enumerate(row_terms):
                x = vs[i]
                tail_s = fmt_nat_list(vs[i + 1:])
                rname = f"{pfx}row_{i}"
                row_names.append(rname)
                lines_out.append(f"set_option maxHeartbeats {hb} in")
                lines_out.append(
                    f"private theorem {rname} : ∀ y ∈ ({tail_s} : List Nat), ∀ a b : Bool, "
                    f"FirstGateKill (evalCNF {f_str}) {need} {x} y a b :=\n  {row}"
                )
            apk = "trivial"
            for rname in reversed(row_names):
                apk = f"⟨{rname}, {apk}⟩"
            lines_out.append(sig)
            lines_out.append(f"  cnf_first_gate (vs := {vs_str}) {hn_ref} rfl (le_of_ble rfl) {apk}\n")
            return "\n".join(lines_out)

        lines_out.append(sig)
        lines_out.append(f"  have hn : isNormCNF {f_str} = true := rfl")
        for v in vs:
            for val in (False, True):
                if (v, val) in need_hr:
                    fc_s = fmt_cnf(rcnf[(v, val)])
                    lines_out.append(
                        f"  have r{int(val)}_{v} : restrictCNF {f_str} {v} {fmt_bool(val)} = {fc_s} := rfl"
                    )
                if (v, val) in need_hn:
                    fc_s = fmt_cnf(rcnf[(v, val)])
                    lines_out.append(
                        f"  have n{int(val)}_{v} : isNormCNF {fc_s} = true := rfl"
                    )
        for cid in sorted(need_ch):
            rsid, perm = alias[cid]
            rneed = steps[rsid][1]
            ccnf_s = fmt_cnf(steps[cid][2])
            m_list = perm_to_list(perm)
            lines_out.append(
                f"  have c_{cid} : FcLB (evalCNF {ccnf_s}) {rneed} := "
                f"cnf_relabel {fmt_nat_list(m_list)} rfl rfl s_{rsid}"
            )
        apk = "trivial"
        for row in reversed(row_terms):
            apk = f"⟨{row}, {apk}⟩"
        lines_out.append(f"  cnf_first_gate (vs := {vs_str}) hn rfl (le_of_ble rfl) {apk}\n")
        return "\n".join(lines_out)

    raise ValueError(f"Unknown rule {rule}")


def compile_cert_p6a(
    cert_path: str,
    mod_name: str,
    out_dir: str = DEFAULT_OUT_DIR,
    max_steps: int = 350,
    max_bytes: int = 120_000,
    enable_compress: bool = True,
):
    assert mod_name.startswith("P6A_"), f"Ownership violation: {mod_name} must start with P6A_"
    t0 = time.time()
    _, steps = parse_cert(cert_path)
    norig = len(steps)
    alias, reach = compress_steps(steps, enable_compress=enable_compress)
    os.makedirs(out_dir, exist_ok=True)

    # Render reachable representative steps
    step_texts = {sid: emit_step(sid, steps, alias) for sid in reach}

    # Compute DAG levels on the compressed reachable graph
    lvl = {}
    by_level = defaultdict(list)
    for sid in reach:
        _, _, _, rule, args = steps[sid]
        ch = [alias[c][0] for c in step_children(rule, args)]
        l = 0 if not ch else 1 + max(lvl[c] for c in ch)
        lvl[sid] = l
        by_level[l].append(sid)

    max_l = max(lvl.values()) if reach else 0

    # Level-sharded LPT chunking, coalescing adjacent small single-bucket levels
    chunks: list[list[int]] = []
    total_all_bytes = sum(len(t) for t in step_texts.values())
    if len(reach) <= max_steps and total_all_bytes <= max_bytes:
        chunks.append(list(reach))
    else:
        pending_sids: list[int] = []
        pending_bytes = 0

        def flush_pending():
            nonlocal pending_sids, pending_bytes
            if pending_sids:
                pending_sids.sort()
                chunks.append(pending_sids)
                pending_sids = []
                pending_bytes = 0

        for l in range(max_l + 1):
            sids = by_level.get(l, [])
            if not sids:
                continue
            weights = [(len(step_texts[sid]), sid) for sid in sids]
            total_b = sum(w for w, _ in weights)
            k = max(1, (len(sids) + max_steps - 1) // max_steps, (total_b + max_bytes - 1) // max_bytes)
            if k == 1:
                if pending_sids and (len(pending_sids) + len(sids) > max_steps or pending_bytes + total_b > max_bytes):
                    flush_pending()
                pending_sids.extend(sids)
                pending_bytes += total_b
            else:
                flush_pending()
                weights.sort(key=lambda x: (-x[0], x[1]))
                buckets: list[list[int]] = [[] for _ in range(k)]
                b_loads = [0] * k
                for w, sid in weights:
                    best = min(range(k), key=lambda i: (b_loads[i], len(buckets[i])))
                    buckets[best].append(sid)
                    b_loads[best] += w
                for b in buckets:
                    if b:
                        b.sort()
                        chunks.append(b)
        flush_pending()

    # Clean up any stale chunks from previous runs of this mod_name
    for fn in os.listdir(out_dir):
        if (fn == f"{mod_name}.lean") or (fn.startswith(f"{mod_name}_c") and fn.endswith(".lean")):
            os.remove(os.path.join(out_dir, fn))

    root_sid, root_need, root_cnf, _, _ = steps[-1]
    root_rep, root_perm = alias[root_sid]
    root_rep_need = steps[root_rep][1]

    def root_expr(qual_prefix: str) -> str:
        base = f"{qual_prefix}s_{root_rep}"
        if root_rep != root_sid and (root_perm or root_cnf != steps[root_rep][2]):
            base = f"(cnf_relabel {fmt_nat_list(perm_to_list(root_perm))} rfl rfl {base})"
        if root_rep_need > root_need:
            base = f"(fcLB_mono {base} (le_of_ble rfl))"
        return base

    if len(chunks) == 1:
        out_path = os.path.join(out_dir, f"{mod_name}.lean")
        with open(out_path, "w") as fh:
            fh.write("import FcKernel.P4_Helpers\n\n")
            fh.write(f"namespace FcKernel.Certs.{mod_name}\n\n")
            fh.write("open FcKernel FcKernel.P4\n\n")
            for sid in chunks[0]:
                fh.write(step_texts[sid])
                fh.write("\n")
            fh.write(f"end FcKernel.Certs.{mod_name}\n\n")
            fh.write("namespace FcKernel.Certs\n\n")
            fh.write("open FcKernel FcKernel.P4\n\n")
            fh.write(
                f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
                f"  {root_expr(mod_name + '.')}\n\n"
            )
            fh.write("end FcKernel.Certs\n")
        dt = time.time() - t0
        print(
            f"[P6A] {mod_name:28s}: {norig:6d} -> {len(reach):4d} steps, 1 module "
            f"({total_all_bytes/1024:.1f} KB), need={root_need} ({dt:.2f}s)"
        )
        return 1, len(reach)

    step_to_chunk = {}
    for cidx, c_sids in enumerate(chunks):
        for sid in c_sids:
            step_to_chunk[sid] = cidx

    for cidx, c_sids in enumerate(chunks):
        ref_chunks = set()
        for sid in c_sids:
            _, _, _, rule, args = steps[sid]
            for c in step_children(rule, args):
                rc = alias[c][0]
                ch = step_to_chunk[rc]
                assert ch <= cidx, f"Chunk ordering violation: {ch} > {cidx}"
                if ch < cidx:
                    ref_chunks.add(ch)
                else:
                    assert rc < sid, f"Intra-chunk ordering violation: {rc} >= {sid}"
        chunk_mod = f"{mod_name}_c{cidx}"
        out_path = os.path.join(out_dir, f"{chunk_mod}.lean")
        with open(out_path, "w") as fh:
            fh.write("import FcKernel.P4_Helpers\n")
            for ch in sorted(ref_chunks):
                fh.write(f"import FcKernel.Certs.{mod_name}_c{ch}\n")
            fh.write(f"\nnamespace FcKernel.Certs.{mod_name}\n\n")
            fh.write("open FcKernel FcKernel.P4\n\n")
            for sid in c_sids:
                fh.write(step_texts[sid])
                fh.write("\n")
            fh.write(f"end FcKernel.Certs.{mod_name}\n")

    root_chunk = step_to_chunk[root_rep]
    wrap_path = os.path.join(out_dir, f"{mod_name}.lean")
    with open(wrap_path, "w") as fh:
        fh.write(f"import FcKernel.Certs.{mod_name}_c{root_chunk}\n\n")
        fh.write("namespace FcKernel.Certs\n\n")
        fh.write("open FcKernel FcKernel.P4\n\n")
        fh.write(
            f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
            f"  {root_expr(mod_name + '.')}\n\n"
        )
        fh.write("end FcKernel.Certs\n")

    dt = time.time() - t0
    print(
        f"[P6A] {mod_name:28s}: {norig:6d} -> {len(reach):4d} steps, {len(chunks):2d} chunks + wrapper "
        f"({total_all_bytes/1024:.1f} KB), need={root_need} ({dt:.2f}s)"
    )
    return len(chunks) + 1, len(reach)


def gen_k4(batch3_dir: str, out_dir: str, max_steps: int, max_bytes: int):
    tot_files, tot_steps = 0, 0
    for fname, mname in [
        ("K4_4w0_x0.cert", "P6A_K4_4w0_x0"),
        ("K4_5w0_x0.cert", "P6A_K4_5w0_x0"),
    ]:
        nf, ns = compile_cert_p6a(
            os.path.join(batch3_dir, fname), mname, out_dir=out_dir, max_steps=max_steps, max_bytes=max_bytes
        )
        tot_files += nf
        tot_steps += ns
    print(f"[P6A] K4 total: {tot_files} files, {tot_steps} compressed steps")


def gen_q3sdiag(q3sdiag_dir: str, out_dir: str, max_steps: int, max_bytes: int):
    with open(os.path.join(q3sdiag_dir, "manifest.json")) as fh:
        man = json.load(fh)
    tot_files, tot_steps = 0, 0
    for node in man["nodes"]:
        cf = node["cert_file"]
        if cf:
            stem = os.path.splitext(cf)[0]
            assert stem.startswith("Q3_sdiag_")
            mname = "P6A_Q3sdiag_" + stem[len("Q3_sdiag_"):]
            nf, ns = compile_cert_p6a(
                os.path.join(q3sdiag_dir, cf), mname, out_dir=out_dir, max_steps=max_steps, max_bytes=max_bytes
            )
            tot_files += nf
            tot_steps += ns
    print(f"[P6A] Q3_sdiag total: {tot_files} files, {tot_steps} compressed steps")


def main():
    ap = argparse.ArgumentParser(description="Phase 6A Pure-Kernel Proof-Term Compiler")
    ap.add_argument("target", choices=["all", "k4", "q3sdiag"], nargs="?", default="all")
    ap.add_argument("--batch3-dir", default=DEFAULT_BATCH3_DIR)
    ap.add_argument("--q3sdiag-dir", default=DEFAULT_Q3SDIAG_DIR)
    ap.add_argument("--out-dir", default=DEFAULT_OUT_DIR)
    ap.add_argument("--max-steps", type=int, default=350)
    ap.add_argument("--max-bytes", type=int, default=120_000)
    args = ap.parse_args()

    if args.target in ("all", "k4"):
        gen_k4(args.batch3_dir, args.out_dir, args.max_steps, args.max_bytes)
    if args.target in ("all", "q3sdiag"):
        gen_q3sdiag(args.q3sdiag_dir, args.out_dir, args.max_steps, args.max_bytes)


if __name__ == "__main__":
    main()
