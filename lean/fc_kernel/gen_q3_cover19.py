#!/usr/bin/env python3
"""
Extended Pure-Kernel Proof-Term Compiler for B(COVER(Q_3)) = 19 Certificates
(supports TRIV, ESS, NON_RO, PIN_1, SPLIT_2, F1_PAIR_*, FIRST_GATE km=1..14, DAG_DESCENT_FG km=99).

Emits 100% pure Lean 4.36.0 proof-term modules (ZERO `sorry`, ZERO `native_decide`,
ZERO extra axioms) importing `FcKernel.DagDescent`.
"""

import os
import sys


def mask_to_clause(m: int) -> tuple[int, ...]:
    return tuple(i for i in range(64) if (m >> i) & 1)


def lean_normalize_cnf(clauses: list[tuple[int, ...]]) -> tuple[tuple[int, ...], ...]:
    if any(len(c) == 0 for c in clauses):
        return ((),)
    uniq = sorted(set(clauses), key=lambda c: (len(c), c))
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


def lean_restrict_list(f: tuple[tuple[int, ...], ...], pairs: list[tuple[int, bool]]) -> tuple[tuple[int, ...], ...]:
    cur = f
    for v, val in pairs:
        cur = lean_restrict_cnf(cur, v, val)
    return cur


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


def fmt_pairs(pairs: list[tuple[int, bool]]) -> str:
    return "[" + ", ".join(f"({v}, {fmt_bool(val)})" for v, val in pairs) + "]"


def parse_cert(cert_path: str):
    with open(cert_path) as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    hdr = lines[0].split()
    assert hdr[0] == "CERT"
    cert_name = hdr[1]
    nsteps = int(hdr[2])
    assert len(lines) == nsteps + 1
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


def parse_fg_quad(args: list[int], p: int):
    x, y, a_i, b_i, km = args[p:p + 5]
    a, b = bool(a_i), bool(b_i)
    deps = set()
    if km in (1, 2, 3, 4):
        deps.add(args[p + 5])
        return (x, y, a, b, (km, args[p + 5])), deps, p + 6
    elif km in (5, 6):
        deps.update(args[p + 5:p + 7])
        return (x, y, a, b, (km, args[p + 5], args[p + 6])), deps, p + 7
    elif km in (7, 8):
        deps.update(args[p + 5:p + 8])
        return (x, y, a, b, (km, args[p + 5], args[p + 6], args[p + 7])), deps, p + 8
    elif km == 9:
        deps.add(args[p + 7])
        return (x, y, a, b, (km, bool(args[p + 5]), bool(args[p + 6]), args[p + 7])), deps, p + 8
    elif km == 10:
        side = bool(args[p + 5])
        s1, s2, s3, s4 = args[p + 6:p + 10]
        deps.update([s1, s2, s3, s4])
        return (x, y, a, b, (km, side, s1, s2, s3, s4)), deps, p + 10
    elif km in (11, 12):
        s1, s2, s3, s4 = args[p + 5:p + 9]
        deps.update([s1, s2, s3, s4])
        return (x, y, a, b, (km, s1, s2, s3, s4)), deps, p + 9
    elif km in (13, 14):
        s1, s2, s3, uc = args[p + 5:p + 9]
        deps.update([s1, s2, s3])
        q = p + 9
        u_entries = []
        for _ in range(uc):
            uv, uctrl, upr = args[q:q + 3]
            deps.add(upr)
            u_entries.append((uv, bool(uctrl), upr))
            q += 3
        sig_step = args[q]
        deps.add(sig_step)
        q += 1
        return (x, y, a, b, (km, s1, s2, s3, u_entries, sig_step)), deps, q
    elif km == 99:
        z, p00, p00z1, p10, p10z0, p01, p01z0 = args[p + 5:p + 12]
        deps.update([p00, p00z1, p10, p10z0, p01, p01z0])
        return (x, y, a, b, (km, z, p00, p00z1, p10, p10z0, p01, p01z0)), deps, p + 12
    else:
        raise ValueError(f"Unknown km={km}")


def step_children(cnf, rule: str, args: list[int]) -> set[int]:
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
            _, qdeps, p = parse_fg_quad(args, p)
            deps.update(qdeps)
    elif rule == "DAG_DESCENT_FG":
        vs = lean_ess_vars(cnf)
        p = 2 * len(vs)
        deps.update(args[:p])
        while p < len(args):
            _, qdeps, p = parse_fg_quad(args, p)
            deps.update(qdeps)
    else:
        raise ValueError(f"Unknown rule {rule}")
    return deps


def emit_step(sid: int, need: int, cnf, rule: str, args: list[int], steps, prefix: str) -> str:
    def ref(cid: int) -> str:
        return f"{prefix}_{cid}"

    f_str = fmt_cnf(cnf)
    sig = f"theorem {prefix}_{sid} : FcLB (evalCNF {f_str}) {need} :="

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
            f"  cnf_pin1 (v := {v}) (val := {fmt_bool(val)}) rfl rfl rfl rfl (le_of_ble rfl) {ref(cid)}\n"
        )

    if rule == "SPLIT_2":
        v, c0, c1 = args
        assert steps[c0][2] == lean_restrict_cnf(cnf, v, False)
        assert steps[c1][2] == lean_restrict_cnf(cnf, v, True)
        return (
            f"{sig}\n"
            f"  cnf_split2 (v := {v}) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) {ref(c0)} {ref(c1)}\n"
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
            assert steps[c1][2] == fc1
            assert steps[c2][2] == fc2
            assert steps[cc][2] == lean_restrict_cnf(fc1, v2, a2)
            return (
                f"{sig}\n"
                f"  cnf_f1_pair_cc (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    rfl rfl rfl rfl rfl\n"
                f"    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                f"    {ref(pr1)} {ref(pr2)} {ref(c1)} {ref(c2)} {ref(cc)}\n"
            )

        if rule == "F1_PAIR_NN":
            cnn = args[8]
            assert steps[cnn][2] == lean_restrict_cnf(fn1, v2, not a2)
            return (
                f"{sig}\n"
                f"  cnf_f1_pair_nn (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                f"    {ref(pr1)} {ref(pr2)} {ref(cnn)}\n"
            )

        if lean_depends_on(fc1, v2):
            hshare = f"(f1Share_dep1 (fc1 := {fmt_cnf(fc1)}) rfl rfl rfl rfl)"
        elif lean_depends_on(fc2, v1):
            hshare = f"(f1Share_dep2 (fc2 := {fmt_cnf(fc2)}) rfl rfl rfl rfl)"
        elif fc1 != fc2:
            hshare = f"(f1Share_neq (fc1 := {fmt_cnf(fc1)}) (fc2 := {fmt_cnf(fc2)}) rfl rfl rfl rfl rfl rfl)"
        elif skm == 1:
            hshare = f"(f1Share_skm1 rfl rfl rfl (le_of_ble rfl) {ref(sks)})"
        elif skm == 2:
            hshare = f"(f1Share_skm2 (fn1 := {fmt_cnf(fn1)}) rfl rfl rfl rfl rfl (le_of_ble rfl) {ref(sks)})"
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
                f"    {ref(pr1)} {ref(pr2)} {ref(ccn)}\n"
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
                f"    {ref(pr1)} {ref(pr2)} {ref(cnc)}\n"
            )

    if rule in ("FIRST_GATE", "DAG_DESCENT_FG"):
        vs = lean_ess_vars(cnf)
        is_desc = (rule == "DAG_DESCENT_FG")
        glob_steps = {}
        p = 0
        if is_desc:
            for v in vs:
                glob_steps[v] = (args[p], args[p + 1])
                p += 2
        quads = {}
        has_ext = False
        while p < len(args):
            (x, y, a, b, info), _, p = parse_fg_quad(args, p)
            quads[(x, y, a, b)] = info
            if info[0] >= 10:
                has_ext = True

        rcnf = {}
        need_hr = set()
        need_hn = set()
        for v in vs:
            rcnf[(v, False)] = lean_restrict_cnf(cnf, v, False)
            rcnf[(v, True)] = lean_restrict_cnf(cnf, v, True)
            if is_desc:
                need_hr.add((v, False))
                need_hr.add((v, True))

        split_rows = len(vs) >= 11 or is_desc
        pfx_fg = f"{prefix}_{sid}_" if split_rows else ""
        hn_ref = f"{pfx_fg}hn" if split_rows else "hn"

        def build_base_quad(x: int, y: int, a: bool, b: bool, info) -> str:
            km = info[0]
            fxc = rcnf[(x, a)]
            fyc = rcnf[(y, b)]
            dx = 2 if lean_depends_on(fyc, x) else 1
            dy = 2 if lean_depends_on(fxc, y) else 1
            hrx = f"{pfx_fg}hr{int(a)}_{x}"
            hrxn = f"{pfx_fg}hr{int(not a)}_{x}"
            hry = f"{pfx_fg}hr{int(b)}_{y}"
            hryn = f"{pfx_fg}hr{int(not b)}_{y}"
            hnx = f"{pfx_fg}hn{int(a)}_{x}"
            hnxn = f"{pfx_fg}hn{int(not a)}_{x}"
            hny = f"{pfx_fg}hn{int(b)}_{y}"

            if km == 1:
                cid = info[1]
                need_hr.add((x, a))
                if dx == 1:
                    return f"(fg_km1_d1 {hn_ref} {hrx} rfl (le_of_ble rfl) {ref(cid)})"
                else:
                    need_hr.add((y, b)); need_hn.add((y, b))
                    return f"(fg_km1_d2 {hn_ref} {hny} {hrx} {hry} rfl rfl (le_of_ble rfl) {ref(cid)})"
            elif km == 2:
                cid = info[1]
                need_hr.add((y, b))
                if dy == 1:
                    return f"(fg_km2_d1 {hn_ref} {hry} rfl (le_of_ble rfl) {ref(cid)})"
                else:
                    need_hr.add((x, a)); need_hn.add((x, a))
                    return f"(fg_km2_d2 {hn_ref} {hnx} {hrx} {hry} rfl rfl (le_of_ble rfl) {ref(cid)})"
            elif km == 3:
                cid = info[1]
                need_hr.add((x, not a)); need_hr.add((y, b)); need_hn.add((y, b))
                return f"(fg_km3 {hn_ref} {hny} {hrxn} {hry} rfl rfl (le_of_ble rfl) {ref(cid)})"
            elif km == 4:
                cid = info[1]
                need_hr.add((x, a)); need_hn.add((x, a)); need_hr.add((y, not b))
                return f"(fg_km4 {hn_ref} {hnx} {hrx} {hryn} rfl rfl (le_of_ble rfl) {ref(cid)})"
            elif km == 5:
                c1, c2 = info[1], info[2]
                need_hr.add((x, a)); need_hr.add((x, not a)); need_hr.add((y, b)); need_hn.add((y, b))
                return f"(fg_km5 {hn_ref} {hny} {hrx} {hrxn} {hry} rfl rfl (le_of_ble rfl) {ref(c1)} rfl (le_of_ble rfl) {ref(c2)})"
            elif km == 6:
                c1, c2 = info[1], info[2]
                need_hr.add((x, a)); need_hn.add((x, a)); need_hr.add((y, b)); need_hr.add((y, not b))
                return f"(fg_km6 {hn_ref} {hnx} {hrx} {hry} {hryn} rfl rfl (le_of_ble rfl) {ref(c1)} rfl (le_of_ble rfl) {ref(c2)})"
            elif km == 7:
                c1, c2, c3 = info[1], info[2], info[3]
                need_hr.add((x, a)); need_hn.add((x, a)); need_hr.add((x, not a))
                need_hr.add((y, b)); need_hn.add((y, b)); need_hr.add((y, not b))
                return (
                    f"(fg_km7 {hn_ref} {hnx} {hny} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                    f"rfl (le_of_ble rfl) {ref(c1)} rfl (le_of_ble rfl) {ref(c2)} rfl (le_of_ble rfl) {ref(c3)})"
                )
            elif km == 8:
                c1, c2, c3 = info[1], info[2], info[3]
                need_hr.add((x, a)); need_hn.add((x, a)); need_hr.add((x, not a)); need_hn.add((x, not a))
                need_hr.add((y, b)); need_hn.add((y, b)); need_hr.add((y, not b))
                return (
                    f"(fg_km8 {hn_ref} {hnx} {hny} {hnxn} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                    f"rfl (le_of_ble rfl) {ref(c1)} rfl (le_of_ble rfl) {ref(c2)} rfl (le_of_ble rfl) {ref(c3)})"
                )
            elif km == 9:
                cv, dv, cid = info[1], info[2], info[3]
                need_hr.add((x, a)); need_hr.add((y, b))
                need_hr.add((x, cv)); need_hn.add((x, cv))
                hrc = f"{pfx_fg}hr{int(cv)}_{x}"
                hnc_n = f"{pfx_fg}hn{int(cv)}_{x}"
                hdx_s = "(Or.inl rfl)" if dx == 1 else f"(Or.inr ⟨rfl, {hny}, rfl⟩)"
                hdy_s = "(Or.inl rfl)" if dy == 1 else f"(Or.inr ⟨rfl, {hnx}, rfl⟩)"
                if dx != 1:
                    need_hn.add((y, b))
                if dy != 1:
                    need_hn.add((x, a))
                return (
                    f"(fg_km9' (dx := {dx}) (dy := {dy}) (cv := {fmt_bool(cv)}) (dv := {fmt_bool(dv)}) "
                    f"{hn_ref} {hnc_n} {hrx} {hry} {hrc} rfl {hdx_s} {hdy_s} rfl (le_of_ble rfl) {ref(cid)})"
                )
            else:
                raise ValueError(f"Not base km={km}")

        def build_ext_quad(x: int, y: int, a: bool, b: bool, info) -> str:
            km = info[0]
            if km <= 9:
                return f"(fg_ext_base {build_base_quad(x, y, a, b, info)})"
            hrx = f"{pfx_fg}hr{int(a)}_{x}"
            hrxn = f"{pfx_fg}hr{int(not a)}_{x}"
            hry = f"{pfx_fg}hr{int(b)}_{y}"
            hryn = f"{pfx_fg}hr{int(not b)}_{y}"
            hnx = f"{pfx_fg}hn{int(a)}_{x}"
            hnxn = f"{pfx_fg}hn{int(not a)}_{x}"
            hny = f"{pfx_fg}hn{int(b)}_{y}"

            if km == 10:
                side, s1, s2, s3, s4 = info[1:]
                need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                need_hn.update([(x, a), (y, b), (x, not a)])
                fn = "fg_km10_s1" if side else "fg_km10_s0"
                return (
                    f"({fn} {hn_ref} {hnx} {hny} {hnxn} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                    f"rfl (le_of_ble rfl) {ref(s1)} rfl (le_of_ble rfl) {ref(s2)} "
                    f"rfl (le_of_ble rfl) {ref(s3)} rfl (le_of_ble rfl) {ref(s4)})"
                )
            elif km == 11:
                s1, s2, s3, s4 = info[1:]
                need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                need_hn.update([(y, b), (x, not a)])
                return (
                    f"(fg_km11 {hn_ref} {hny} {hnxn} {hrx} {hrxn} {hry} {hryn} rfl rfl "
                    f"rfl (le_of_ble rfl) {ref(s1)} rfl (le_of_ble rfl) {ref(s2)} "
                    f"rfl (le_of_ble rfl) {ref(s3)} rfl (le_of_ble rfl) {ref(s4)})"
                )
            elif km == 12:
                s1, s2, s3, s4 = info[1:]
                need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                need_hn.update([(x, a), (x, not a)])
                return (
                    f"(fg_km12 {hn_ref} {hnx} {hnxn} {hrx} {hrxn} {hry} {hryn} rfl rfl "
                    f"rfl (le_of_ble rfl) {ref(s1)} rfl (le_of_ble rfl) {ref(s2)} "
                    f"rfl (le_of_ble rfl) {ref(s3)} rfl (le_of_ble rfl) {ref(s4)})"
                )
            elif km in (13, 14):
                s1, s2, s3, u_entries, sig_step = info[1:]
                need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                if km == 13:
                    need_hn.add((y, b))
                    hn_t = hny
                    fn = "fg_km13"
                else:
                    need_hn.add((x, a))
                    hn_t = hnx
                    fn = "fg_km14"
                U = [(uv, uc) for uv, uc, _ in u_entries]
                R = []
                for idx, (uv, uc) in enumerate(U):
                    f_no = lean_restrict_list(cnf, [p for j, p in enumerate(U) if j != idx])
                    if lean_depends_on(f_no, uv):
                        R.append((uv, uc))
                # Build hUf1 proof over U
                huf1 = "forall_mem_nil"
                for uv, uc, upr in reversed(u_entries):
                    need_hr.add((uv, not uc))
                    hrun = f"{pfx_fg}hr{int(not uc)}_{uv}"
                    mem_t = f"(f1Mem_of_cnf (v := {uv}) (c := {fmt_bool(uc)}) {hn_ref} rfl {hrun} rfl (le_of_ble rfl) {ref(upr)})"
                    huf1 = f"(forall_mem_cons {mem_t} {huf1})"
                return (
                    f"({fn} (U := {fmt_pairs(U)}) (R := {fmt_pairs(R)}) "
                    f"{hn_ref} {hn_t} {hrx} {hrxn} {hry} {hryn} rfl "
                    f"rfl (le_of_ble rfl) {ref(s1)} rfl (le_of_ble rfl) {ref(s2)} rfl (le_of_ble rfl) {ref(s3)} "
                    f"rfl {huf1} rfl rfl (le_of_ble rfl) {ref(sig_step)})"
                )
            else:
                raise ValueError(f"Not ext km={km}")

        def build_quad(x: int, y: int, a: bool, b: bool) -> str:
            info = quads[(x, y, a, b)]
            if is_desc:
                if info[0] == 99:
                    assert a and b
                    z, p00, p00z1, p10, p10z0, p01, p01z0 = info[1:]
                    return (
                        f"(fg_desc_km99 (x := {x}) (y := {y}) (z := {z}) {hn_ref} rfl "
                        f"rfl rfl rfl rfl rfl rfl "
                        f"rfl (le_of_ble rfl) {ref(p00)} rfl (le_of_ble rfl) {ref(p00z1)} "
                        f"rfl (le_of_ble rfl) {ref(p10)} rfl (le_of_ble rfl) {ref(p10z0)} "
                        f"rfl (le_of_ble rfl) {ref(p01)} rfl (le_of_ble rfl) {ref(p01z0)})"
                    )
                else:
                    return f"(fg_desc_kill {build_ext_quad(x, y, a, b, info)})"
            elif has_ext:
                return build_ext_quad(x, y, a, b, info)
            else:
                return build_base_quad(x, y, a, b, info)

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
                pair_t = f"(forall_bool2 {q00} {q01} {q10} {q11})"
                row = f"(forall_mem_cons {pair_t} {row})"
            row_terms.append(row)

        vs_str = "[" + ", ".join(str(v) for v in vs) + "]"
        lines_out = []
        if split_rows:
            lines_out.append(f"private theorem {hn_ref} : isNormCNF {f_str} = true := rfl")
            for v in vs:
                for val in (False, True):
                    if (v, val) in need_hr:
                        fc_s = fmt_cnf(rcnf[(v, val)])
                        lines_out.append(
                            f"private theorem {pfx_fg}hr{int(val)}_{v} : restrictCNF {f_str} {v} {fmt_bool(val)} = {fc_s} := rfl"
                        )
                    if (v, val) in need_hn:
                        fc_s = fmt_cnf(rcnf[(v, val)])
                        lines_out.append(
                            f"private theorem {pfx_fg}hn{int(val)}_{v} : isNormCNF {fc_s} = true := rfl"
                        )
            row_names = []
            for i, row in enumerate(row_terms):
                x = vs[i]
                tail_s = "[" + ", ".join(str(v) for v in vs[i + 1:]) + "]"
                rname = f"{pfx_fg}row_{i}"
                row_names.append(rname)
                lines_out.append("set_option maxHeartbeats 4000000 in")
                if is_desc:
                    prop_t = f"FirstGateKillExt (evalCNF {f_str}) {need} {x} y a b ∨ DescentQuad (evalCNF {f_str}) {need} {x} y a b"
                elif has_ext:
                    prop_t = f"FirstGateKillExt (evalCNF {f_str}) {need} {x} y a b"
                else:
                    prop_t = f"FirstGateKill (evalCNF {f_str}) {need} {x} y a b"
                lines_out.append(
                    f"private theorem {rname} : ∀ y ∈ ({tail_s} : List Nat), ∀ a b : Bool, {prop_t} :=\n  {row}"
                )
            apk = "trivial"
            for rname in reversed(row_names):
                apk = f"⟨{rname}, {apk}⟩"
            if is_desc:
                hglob_t = "forall_mem_nil"
                for v in reversed(vs):
                    s0, s1 = glob_steps[v]
                    g_t = (
                        f"(globMem_of_cnf (v := {v}) {hn_ref} {pfx_fg}hr0_{v} {pfx_fg}hr1_{v} "
                        f"rfl (le_of_ble rfl) {ref(s0)} rfl (le_of_ble rfl) {ref(s1)})"
                    )
                    hglob_t = f"(forall_mem_cons {g_t} {hglob_t})"
                lines_out.append(sig)
                lines_out.append(
                    f"  cnf_dag_descent_fg (vs := {vs_str}) {hn_ref} rfl rfl {hglob_t} {apk}\n"
                )
            elif has_ext:
                lines_out.append(sig)
                lines_out.append(
                    f"  cnf_first_gate_ext (vs := {vs_str}) {hn_ref} rfl (le_of_ble rfl) {apk}\n"
                )
            else:
                lines_out.append(sig)
                lines_out.append(
                    f"  cnf_first_gate (vs := {vs_str}) {hn_ref} rfl (le_of_ble rfl) {apk}\n"
                )
            return "\n".join(lines_out)

        if len(vs) >= 8 or has_ext:
            lines_out.append("set_option maxHeartbeats 4000000 in")
        lines_out.append(sig)
        lines_out.append(f"  have hn : isNormCNF {f_str} = true := rfl")
        for v in vs:
            for val in (False, True):
                if (v, val) in need_hr:
                    fc_s = fmt_cnf(rcnf[(v, val)])
                    lines_out.append(
                        f"  have hr{int(val)}_{v} : restrictCNF {f_str} {v} {fmt_bool(val)} = {fc_s} := rfl"
                    )
                if (v, val) in need_hn:
                    fc_s = fmt_cnf(rcnf[(v, val)])
                    lines_out.append(
                        f"  have hn{int(val)}_{v} : isNormCNF {fc_s} = true := rfl"
                    )
        apk = "trivial"
        for row in reversed(row_terms):
            apk = f"⟨{row}, {apk}⟩"
        if has_ext:
            lines_out.append(
                f"  cnf_first_gate_ext (vs := {vs_str}) hn rfl (le_of_ble rfl) {apk}\n"
            )
        else:
            lines_out.append(
                f"  cnf_first_gate (vs := {vs_str}) hn rfl (le_of_ble rfl) {apk}\n"
            )
        return "\n".join(lines_out)

    raise ValueError(f"Unknown rule {rule}")


def compile_cert(cert_path: str, out_dir: str, mod_name: str, chunk_size: int = 250):
    cert_name, steps = parse_cert(cert_path)
    nsteps = len(steps)
    os.makedirs(out_dir, exist_ok=True)
    prefix = f"s_{mod_name}"

    if nsteps <= chunk_size:
        out_path = os.path.join(out_dir, f"{mod_name}.lean")
        with open(out_path, "w") as fh:
            fh.write("import FcKernel.DagDescent\n\n")
            fh.write("namespace FcKernel.Certs\n\n")
            for sid, need, cnf, rule, args in steps:
                fh.write(emit_step(sid, need, cnf, rule, args, steps, prefix))
                fh.write("\n")
            root_sid, root_need, root_cnf, _, _ = steps[-1]
            fh.write(
                f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
                f"  {prefix}_{root_sid}\n\n"
            )
            fh.write("end FcKernel.Certs\n")
        return [f"FcKernel.Certs.{mod_name}"], steps[-1]

    nchunks = (nsteps + chunk_size - 1) // chunk_size
    mods = []
    for cidx in range(nchunks):
        lo = cidx * chunk_size
        hi = min(nsteps, (cidx + 1) * chunk_size)
        ref_chunks = set()
        for sid in range(lo, hi):
            _, _, cnf, rule, args = steps[sid]
            for cid in step_children(cnf, rule, args):
                ch = cid // chunk_size
                if ch < cidx:
                    ref_chunks.add(ch)
        chunk_mod = f"{mod_name}_c{cidx}"
        out_path = os.path.join(out_dir, f"{chunk_mod}.lean")
        with open(out_path, "w") as fh:
            fh.write("import FcKernel.DagDescent\n")
            for ch in sorted(ref_chunks):
                fh.write(f"import FcKernel.Certs.{mod_name}_c{ch}\n")
            fh.write("\nnamespace FcKernel.Certs\n\n")
            for sid in range(lo, hi):
                s_id, need, cnf, rule, args = steps[sid]
                fh.write(emit_step(s_id, need, cnf, rule, args, steps, prefix))
                fh.write("\n")
            fh.write("end FcKernel.Certs\n")
        mods.append(f"FcKernel.Certs.{chunk_mod}")

    last_chunk = nchunks - 1
    root_sid, root_need, root_cnf, _, _ = steps[-1]
    wrap_path = os.path.join(out_dir, f"{mod_name}.lean")
    with open(wrap_path, "w") as fh:
        fh.write(f"import FcKernel.Certs.{mod_name}_c{last_chunk}\n\n")
        fh.write("namespace FcKernel.Certs\n\n")
        fh.write(
            f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
            f"  {prefix}_{root_sid}\n\n"
        )
        fh.write("end FcKernel.Certs\n")
    mods.append(f"FcKernel.Certs.{mod_name}")
    return mods, steps[-1]


if __name__ == "__main__":
    cert_path = sys.argv[1]
    out_dir = sys.argv[2]
    mod_name = sys.argv[3]
    chunk_size = int(sys.argv[4]) if len(sys.argv) > 4 else 250
    mods, root = compile_cert(cert_path, out_dir, mod_name, chunk_size)
    print(f"Generated {mod_name}: {len(mods)} module(s), root_need={root[1]}, root_clauses={len(root[2])}")
