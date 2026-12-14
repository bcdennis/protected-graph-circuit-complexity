#!/usr/bin/env python3
"""
Phase 6 Pure-Kernel Proof-Term Compiler (`gen_p6c_certs.py`).

Compiles ALL 13 Deliverable 1 JSONL certificates (6 connected cubic v5 MON certs +
3 compact bare FC certs + 4 tiny LRAT base-LB FC certs) into 100% PURE Lean 4.36.0
proof-term modules `FcKernel/Certs/P6C_*.lean` (ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
ZERO `native_decide` / `Lean.ofReduceBool`), importing `FcKernel.Certs.P6C_MonRules`.
"""

import json
import os
import sys

LEAN_KERNEL_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(LEAN_KERNEL_DIR, "..", ".."))
CERTS_OUT_DIR = os.path.join(LEAN_KERNEL_DIR, "FcKernel", "Certs")
R34_BASE = os.environ.get(
    "R34_BASE",
    os.path.join(REPO_ROOT, "prior_tracks", "r34-rounds-3-to-6"),
)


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
    if f == ((),):
        return []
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


def extract_child_id(cref) -> int:
    return int(cref) if isinstance(cref, int) else int(cref[0])


def record_deps(rec) -> set[int]:
    rule = rec["rule"]
    args = rec.get("args", {})
    deps = set()
    if rule in ("BASE_CONST", "BASE_ESS", "BASE_NON_RO", "BASE_E2_COLLAPSE"):
        pass
    elif rule in ("PIN_1", "REDUCE_UNIT", "REDUCE_DUP", "REDUCE_RO_COMP"):
        deps.add(extract_child_id(args["child"]))
    elif rule == "SPLIT_2":
        deps.add(extract_child_id(args["child0"]))
        deps.add(extract_child_id(args["child1"]))
    elif rule == "F1_XESS_PAIR":
        deps.add(extract_child_id(args["n1"]))
        deps.add(extract_child_id(args["n2"]))
        deps.add(extract_child_id(args["caa"]))
    elif rule == "FIRST_GATE":
        cases = args["cases"]
        it = cases.values() if isinstance(cases, dict) else cases
        for w in it:
            kind = w.get("kind", w.get("k"))
            if kind in ("CTRL_X", "CTRL_Y", "NCTRL_X", "NCTRL_Y", "PAIR_XY"):
                deps.add(extract_child_id(w.get("c1", w.get("c"))))
            elif kind in ("SPLIT_POL_X", "SPLIT_POL_Y"):
                deps.add(extract_child_id(w["c1"]))
                deps.add(extract_child_id(w["c2"]))
            elif kind == "MON_DICHOT_5":
                for k in ("c1", "c2", "c3", "c4"):
                    deps.add(extract_child_id(w[k]))
            elif kind == "MON_OR_UNIT_PIVOT":
                for k in ("cx0", "cy0", "cz0", "cu0", "cv0", "cx1", "cy1", "cx1y0", "cx0y1", "cu0v0", "cx0y0z1"):
                    deps.add(extract_child_id(w[k]))
            else:
                raise ValueError(f"Unknown FG kind: {kind}")
    else:
        raise ValueError(f"Unknown rule: {rule}")
    return deps


def record_weight(rec) -> int:
    rule = rec["rule"]
    if rule == "FIRST_GATE":
        cases = rec["args"]["cases"]
        return 10 + len(cases)
    elif rule == "BASE_E2_COLLAPSE":
        return 8
    elif rule == "F1_XESS_PAIR":
        return 5
    return 1


def compile_jsonl_cert(
    jsonl_path: str,
    mod_name: str,
    cert_thm_name: str,
    max_chunk_weight: int = 1200,
    out_dir: str = CERTS_OUT_DIR,
):
    assert mod_name.startswith("P6C_"), f"Ownership violation: {mod_name}"
    with open(jsonl_path) as fh:
        header = json.loads(fh.readline())
        mode = header["mode"]
        assert mode in ("free_complement", "monotone"), f"Bad mode {mode}"
        target = int(header["target"])
        root_id = int(header["root_id"])
        records = [json.loads(ln) for ln in fh if ln.strip()]

    is_mon = (mode == "monotone")
    lb_ty = "MonLB" if is_mon else "FcLB"
    relabel_fn = "p6c_mon_relabel" if is_mon else "p6c_fc_relabel"
    prefix = f"s_{mod_name}"

    nodes = {}  # nid -> (cnf, lb)
    for rec in records:
        nid = int(rec["id"])
        cnf = lean_normalize_cnf([tuple(c) for c in rec["clauses"]])
        nodes[nid] = (cnf, int(rec["lb"]))

    # Partition records into chunks by weight (respecting topological order)
    total_weight = sum(record_weight(r) for r in records)
    if total_weight <= max_chunk_weight:
        chunks = [records]
    else:
        chunks = []
        cur = []
        cur_w = 0
        for rec in records:
            w = record_weight(rec)
            if cur and cur_w + w > max_chunk_weight:
                chunks.append(cur)
                cur = []
                cur_w = 0
            cur.append(rec)
            cur_w += w
        if cur:
            chunks.append(cur)

    node_chunk = {}
    for ci, ch in enumerate(chunks):
        for rec in ch:
            node_chunk[int(rec["id"])] = ci

    def make_relabel_expr(sub_cnf, f_src_expr: str, child_ref) -> str:
        if isinstance(child_ref, int):
            cid, perm = child_ref, None
        else:
            cid, raw_perm = child_ref
            perm = {int(k): int(v) for k, v in raw_perm.items()}
        tgt_cnf, _ = nodes[cid]
        if perm is None:
            assert sub_cnf == tgt_cnf, f"Direct child mismatch for {cid}"
            return f"{prefix}_{cid}"
        mapped = lean_normalize_cnf([tuple(sorted(perm[v] for v in c)) for c in sub_cnf])
        assert mapped == tgt_cnf, f"Permuted child mismatch for {cid}: {mapped} != {tgt_cnf}"
        if all(k == v for k, v in perm.items()) and sub_cnf == tgt_cnf:
            return f"{prefix}_{cid}"
        max_k = max(perm.keys()) if perm else 0
        m_list = [perm.get(i, i) for i in range(max_k + 1)]
        return f"({relabel_fn} (f_src := {f_src_expr}) {fmt_nat_list(m_list)} rfl rfl {prefix}_{cid})"

    def emit_record(rec) -> list[str]:
        nid = int(rec["id"])
        cnf, need = nodes[nid]
        rule = rec["rule"]
        args = rec.get("args", {})
        f_str = fmt_cnf(cnf)
        sig = f"theorem {prefix}_{nid} : {lb_ty} (evalCNF {f_str}) {need} :="
        out = []

        if rule == "BASE_CONST":
            assert need == 0
            fn = "p6c_mon_triv" if is_mon else "cnf_triv"
            out.append(f"{sig}\n  {fn} {f_str}\n")
        elif rule == "BASE_ESS":
            fn = "p6c_mon_ess" if is_mon else "cnf_ess"
            out.append(f"{sig}\n  {fn} rfl (le_of_ble rfl)\n")
        elif rule == "BASE_NON_RO":
            fn = "p6c_mon_non_ro" if is_mon else "cnf_non_ro"
            out.append(f"{sig}\n  {fn} rfl (le_of_ble rfl) rfl\n")
        elif rule == "BASE_E2_COLLAPSE":
            fn = "p6c_mon_e2_collapse" if is_mon else "p6c_fc_e2_collapse"
            out.append(f"{sig}\n  {fn} rfl (le_of_ble rfl)\n")
        elif rule in ("PIN_1", "REDUCE_UNIT", "REDUCE_DUP"):
            v = int(args["v"])
            if rule == "PIN_1":
                val = bool(args["val"])
            elif rule == "REDUCE_UNIT":
                val = True
            else:
                val = False
            sub = lean_restrict_cnf(cnf, v, val)
            ch = make_relabel_expr(sub, fmt_cnf(sub), args["child"])
            fn = "p6c_mon_pin1" if is_mon else "cnf_pin1"
            out.append(
                f"{sig}\n"
                f"  {fn} (v := {v}) (val := {fmt_bool(val)}) rfl rfl rfl rfl (le_of_ble rfl) {ch}\n"
            )
        elif rule == "SPLIT_2":
            v = int(args["v"])
            s0 = lean_restrict_cnf(cnf, v, False)
            s1 = lean_restrict_cnf(cnf, v, True)
            ch0 = make_relabel_expr(s0, fmt_cnf(s0), args["child0"])
            ch1 = make_relabel_expr(s1, fmt_cnf(s1), args["child1"])
            fn = "p6c_mon_split2" if is_mon else "cnf_split2"
            out.append(
                f"{sig}\n"
                f"  {fn} (v := {v}) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) {ch0} {ch1}\n"
            )
        elif rule == "REDUCE_RO_COMP":
            comp_vars = sorted(int(x) for x in args["comp_vars"])
            comp_set = set(comp_vars)
            f_rest = tuple(c for c in cnf if not (set(c) & comp_set))
            ch = make_relabel_expr(f_rest, fmt_cnf(f_rest), args["child"])
            fn = "p6c_mon_ro_comp" if is_mon else "p6c_fc_ro_comp"
            out.append(
                f"{sig}\n"
                f"  {fn} (comp_vars := {fmt_nat_list(comp_vars)}) (f_rest := {fmt_cnf(f_rest)}) rfl (le_of_ble rfl) {ch}\n"
            )
        elif rule == "F1_XESS_PAIR":
            v1, a1 = int(args["v1"]), bool(args["a1"])
            v2, a2 = int(args["v2"]), bool(args["a2"])
            fn1 = lean_restrict_cnf(cnf, v1, not a1)
            fn2 = lean_restrict_cnf(cnf, v2, not a2)
            fc1 = lean_restrict_cnf(cnf, v1, a1)
            faa = lean_restrict_cnf(fc1, v2, a2)
            ch_n1 = make_relabel_expr(fn1, fmt_cnf(fn1), args["n1"])
            ch_n2 = make_relabel_expr(fn2, fmt_cnf(fn2), args["n2"])
            ch_aa = make_relabel_expr(faa, fmt_cnf(faa), args["caa"])
            fn = "p6c_mon_f1_xess_pair" if is_mon else "r5_cnf_f1_xess_pair"
            out.append(
                f"{sig}\n"
                f"  {fn} (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                f"    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                f"    {ch_n1} {ch_n2} {ch_aa}\n"
            )
        elif rule == "FIRST_GATE":
            vs = lean_ess_vars(cnf)
            raw_cases = args["cases"]
            case_map = {}
            for w in raw_cases:
                key = (int(w["x"]), int(w["a"]), int(w["y"]), int(w["b"]))
                case_map[key] = w

            rcnf = {}
            for v in vs:
                rcnf[(v, False)] = lean_restrict_cnf(cnf, v, False)
                rcnf[(v, True)] = lean_restrict_cnf(cnf, v, True)

            out.append(f"private def c_{nid} : CNF := {f_str}")
            out.append(f"private theorem hn_{nid} : isNormCNF c_{nid} = true := rfl")

            need_r = set()
            need_hn = set()
            need_hnc = set()
            ch1_cache = {}  # (v, b, cid, perm_tuple) -> (thm_name, def_line)

            def get_c_name(v: int, b: bool) -> str:
                need_r.add((v, b))
                return f"c_{nid}_{int(b)}_{v}"

            def get_hr_name(v: int, b: bool) -> str:
                need_r.add((v, b))
                return f"hr_{nid}_{int(b)}_{v}"

            def get_hn_name(v: int, b: bool) -> str:
                need_r.add((v, b))
                need_hn.add((v, b))
                return f"hn_{nid}_{int(b)}_{v}"

            def get_hnc_name(v: int, b: bool) -> str:
                need_r.add((v, b))
                need_hnc.add((v, b))
                return f"hnc_{nid}_{int(b)}_{v}"

            def get_ch1(v: int, b: bool, cref) -> str:
                cid = extract_child_id(cref)
                perm_key = None if isinstance(cref, int) else tuple(sorted((int(k), int(val)) for k, val in cref[1].items()))
                key = (v, b, cid, perm_key)
                if key not in ch1_cache:
                    cname = get_c_name(v, b)
                    idx = len(ch1_cache)
                    tname = f"hch_{nid}_{idx}"
                    _, clb = nodes[cid]
                    expr = make_relabel_expr(rcnf[(v, b)], cname, cref)
                    ch1_cache[key] = (tname, f"private theorem {tname} : {lb_ty} (evalCNF {cname}) {clb} := {expr}")
                return ch1_cache[key][0]

            pivot_defs = []

            def build_mon_case(x: int, y: int, a: bool) -> str:
                w = case_map[(x, int(a), y, int(a))]
                kind = w["kind"]
                fxc = rcnf[(x, a)]
                fxnc = rcnf[(x, not a)]
                fyc = rcnf[(y, a)]
                fync = rcnf[(y, not a)]
                dx = 2 if lean_depends_on(fyc, x) else 1
                dy = 2 if lean_depends_on(fxc, y) else 1
                if kind == "CTRL_X":
                    ch = get_ch1(x, a, w["c1"])
                    if dx == 1:
                        return f"(mfg_ctrl_x_d1 hn_{nid} {get_hr_name(x, a)} {get_hnc_name(x, a)} (le_of_ble rfl) {ch})"
                    else:
                        return f"(mfg_ctrl_x_d2 hn_{nid} {get_hn_name(y, a)} {get_hr_name(x, a)} {get_hr_name(y, a)} rfl {get_hnc_name(x, a)} (le_of_ble rfl) {ch})"
                elif kind == "CTRL_Y":
                    ch = get_ch1(y, a, w["c1"])
                    if dy == 1:
                        return f"(mfg_ctrl_y_d1 hn_{nid} {get_hr_name(y, a)} {get_hnc_name(y, a)} (le_of_ble rfl) {ch})"
                    else:
                        return f"(mfg_ctrl_y_d2 hn_{nid} {get_hn_name(x, a)} {get_hr_name(x, a)} {get_hr_name(y, a)} rfl {get_hnc_name(y, a)} (le_of_ble rfl) {ch})"
                elif kind == "NCTRL_X":
                    ch = get_ch1(x, not a, w["c1"])
                    return f"(mfg_nctrl_x hn_{nid} {get_hn_name(y, a)} {get_hr_name(x, not a)} {get_hr_name(y, a)} rfl {get_hnc_name(x, not a)} (le_of_ble rfl) {ch})"
                elif kind == "NCTRL_Y":
                    ch = get_ch1(y, not a, w["c1"])
                    return f"(mfg_nctrl_y hn_{nid} {get_hn_name(x, a)} {get_hr_name(x, a)} {get_hr_name(y, not a)} rfl {get_hnc_name(y, not a)} (le_of_ble rfl) {ch})"
                elif kind == "SPLIT_POL_X":
                    ch1 = get_ch1(x, a, w["c1"])
                    ch2 = get_ch1(x, not a, w["c2"])
                    return f"(mfg_split_pol_x hn_{nid} {get_hn_name(y, a)} {get_hr_name(x, a)} {get_hr_name(x, not a)} {get_hr_name(y, a)} rfl {get_hnc_name(x, a)} (le_of_ble rfl) {ch1} {get_hnc_name(x, not a)} (le_of_ble rfl) {ch2})"
                elif kind == "SPLIT_POL_Y":
                    ch1 = get_ch1(y, a, w["c1"])
                    ch2 = get_ch1(y, not a, w["c2"])
                    return f"(mfg_split_pol_y hn_{nid} {get_hn_name(x, a)} {get_hr_name(x, a)} {get_hr_name(y, a)} {get_hr_name(y, not a)} rfl {get_hnc_name(y, a)} (le_of_ble rfl) {ch1} {get_hnc_name(y, not a)} (le_of_ble rfl) {ch2})"
                elif kind == "PAIR_XY":
                    cx, cy = bool(w["cx"]), bool(w["cy"])
                    fc = rcnf[(x, cx)]
                    fcd = lean_restrict_cnf(fc, y, cy)
                    ch = make_relabel_expr(fcd, fmt_cnf(fcd), w["c1"])
                    hdx_expr = "(Or.inl rfl)" if dx == 1 else f"(Or.inr ⟨rfl, {get_hn_name(y, a)}, rfl⟩)"
                    hdy_expr = "(Or.inl rfl)" if dy == 1 else f"(Or.inr ⟨rfl, {get_hn_name(x, a)}, rfl⟩)"
                    return f"(mfg_pair_xy (dx := {dx}) (dy := {dy}) (cx := {fmt_bool(cx)}) (cy := {fmt_bool(cy)}) hn_{nid} {get_hn_name(x, cx)} {get_hr_name(x, a)} {get_hr_name(y, a)} {get_hr_name(x, cx)} rfl {hdx_expr} {hdy_expr} rfl (le_of_ble rfl) {ch})"
                elif kind == "MON_DICHOT_5":
                    side = w["ctrl_side"]
                    ch1 = get_ch1(x, not a, w["c1"])
                    ch2 = get_ch1(y, not a, w["c2"])
                    ch3 = get_ch1(x, a, w["c3"]) if side == "x" else get_ch1(y, a, w["c3"])
                    fnc2 = lean_restrict_cnf(fxnc, y, not a)
                    ch4 = make_relabel_expr(fnc2, fmt_cnf(fnc2), w["c4"])
                    fn = "mfg_dichot5_x" if side == "x" else "mfg_dichot5_y"
                    hnc3 = get_hnc_name(x, a) if side == "x" else get_hnc_name(y, a)
                    return (
                        f"({fn} (fnc2 := {fmt_cnf(fnc2)}) hn_{nid} {get_hn_name(x, a)} {get_hn_name(y, a)} {get_hn_name(x, not a)} "
                        f"{get_hr_name(x, a)} {get_hr_name(x, not a)} {get_hr_name(y, a)} {get_hr_name(y, not a)} rfl "
                        f"rfl rfl {get_hnc_name(x, not a)} (le_of_ble rfl) {ch1} {get_hnc_name(y, not a)} (le_of_ble rfl) {ch2} "
                        f"{hnc3} (le_of_ble rfl) {ch3} rfl (le_of_ble rfl) {ch4})"
                    )
                elif kind == "MON_OR_UNIT_PIVOT":
                    assert a is True
                    z, u, v = int(w["z"]), int(w["u"]), int(w["v"])
                    f00 = lean_restrict_cnf(rcnf[(x, False)], y, False)
                    f10 = lean_restrict_cnf(rcnf[(x, True)], y, False)
                    f01 = lean_restrict_cnf(rcnf[(x, False)], y, True)
                    fuv0 = lean_restrict_cnf(rcnf[(u, False)], v, False)
                    f00z1 = lean_restrict_cnf(f00, z, True)
                    ch_x0 = get_ch1(x, False, w["cx0"])
                    ch_y0 = get_ch1(y, False, w["cy0"])
                    ch_z0 = get_ch1(z, False, w["cz0"])
                    ch_u0 = get_ch1(u, False, w["cu0"])
                    ch_v0 = get_ch1(v, False, w["cv0"])
                    ch_x1 = get_ch1(x, True, w["cx1"])
                    ch_y1 = get_ch1(y, True, w["cy1"])
                    ch_10 = make_relabel_expr(f10, fmt_cnf(f10), w["cx1y0"])
                    ch_01 = make_relabel_expr(f01, fmt_cnf(f01), w["cx0y1"])
                    ch_uv0 = make_relabel_expr(fuv0, fmt_cnf(fuv0), w["cu0v0"])
                    ch_00z1 = make_relabel_expr(f00z1, fmt_cnf(f00z1), w["cx0y0z1"])
                    pname = f"piv_{nid}_{x}_{y}"
                    pivot_defs.append(
                        f"private theorem {pname} : MonFirstGateKill (evalCNF c_{nid}) {need} {x} {y} true :=\n"
                        f"  mfg_mon_or_unit_pivot (z := {z}) (u := {u}) (v := {v})\n"
                        f"    (f00 := {fmt_cnf(f00)}) (f10 := {fmt_cnf(f10)}) (f01 := {fmt_cnf(f01)})\n"
                        f"    (fuv0 := {fmt_cnf(fuv0)}) (f00z1 := {fmt_cnf(f00z1)})\n"
                        f"    hn_{nid} rfl rfl rfl\n"
                        f"    {get_hr_name(x, False)} {get_hr_name(y, False)} {get_hr_name(z, False)} {get_hr_name(u, False)} {get_hr_name(v, False)}\n"
                        f"    {get_hr_name(x, True)} {get_hr_name(y, True)} {get_hr_name(u, True)} {get_hr_name(v, True)}\n"
                        f"    rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                        f"    {ch_x0} {ch_y0} {ch_z0} {ch_u0} {ch_v0} {ch_x1} {ch_y1}\n"
                        f"    {ch_10} {ch_01} {ch_uv0} {ch_00z1}"
                    )
                    return pname
                else:
                    raise ValueError(f"Unknown MON FG kind: {kind}")

            def build_fc_case(x: int, y: int, a: bool, b: bool) -> str:
                w = case_map[(x, int(a), y, int(b))]
                kind = w["kind"]
                fxc = rcnf[(x, a)]
                fyc = rcnf[(y, b)]
                dx = 2 if lean_depends_on(fyc, x) else 1
                dy = 2 if lean_depends_on(fxc, y) else 1
                if kind == "CTRL_X":
                    ch = get_ch1(x, a, w["c1"])
                    if dx == 1:
                        return f"(fg_km1_d1 hn_{nid} {get_hr_name(x, a)} {get_hnc_name(x, a)} (le_of_ble rfl) {ch})"
                    else:
                        return f"(fg_km1_d2 hn_{nid} {get_hn_name(y, b)} {get_hr_name(x, a)} {get_hr_name(y, b)} rfl {get_hnc_name(x, a)} (le_of_ble rfl) {ch})"
                elif kind == "CTRL_Y":
                    ch = get_ch1(y, b, w["c1"])
                    if dy == 1:
                        return f"(fg_km2_d1 hn_{nid} {get_hr_name(y, b)} {get_hnc_name(y, b)} (le_of_ble rfl) {ch})"
                    else:
                        return f"(fg_km2_d2 hn_{nid} {get_hn_name(x, a)} {get_hr_name(x, a)} {get_hr_name(y, b)} rfl {get_hnc_name(y, b)} (le_of_ble rfl) {ch})"
                elif kind == "NCTRL_X":
                    ch = get_ch1(x, not a, w["c1"])
                    return f"(fg_km3 hn_{nid} {get_hn_name(y, b)} {get_hr_name(x, not a)} {get_hr_name(y, b)} rfl {get_hnc_name(x, not a)} (le_of_ble rfl) {ch})"
                elif kind == "NCTRL_Y":
                    ch = get_ch1(y, not b, w["c1"])
                    return f"(fg_km4 hn_{nid} {get_hn_name(x, a)} {get_hr_name(x, a)} {get_hr_name(y, not b)} rfl {get_hnc_name(y, not b)} (le_of_ble rfl) {ch})"
                elif kind == "SPLIT_POL_X":
                    ch1 = get_ch1(x, a, w["c1"])
                    ch2 = get_ch1(x, not a, w["c2"])
                    return f"(fg_km5 hn_{nid} {get_hn_name(y, b)} {get_hr_name(x, a)} {get_hr_name(x, not a)} {get_hr_name(y, b)} rfl {get_hnc_name(x, a)} (le_of_ble rfl) {ch1} {get_hnc_name(x, not a)} (le_of_ble rfl) {ch2})"
                elif kind == "SPLIT_POL_Y":
                    ch1 = get_ch1(y, b, w["c1"])
                    ch2 = get_ch1(y, not b, w["c2"])
                    return f"(fg_km6 hn_{nid} {get_hn_name(x, a)} {get_hr_name(x, a)} {get_hr_name(y, b)} {get_hr_name(y, not b)} rfl {get_hnc_name(y, b)} (le_of_ble rfl) {ch1} {get_hnc_name(y, not b)} (le_of_ble rfl) {ch2})"
                elif kind == "PAIR_XY":
                    cx, cy = bool(w["cx"]), bool(w["cy"])
                    fc = rcnf[(x, cx)]
                    fcd = lean_restrict_cnf(fc, y, cy)
                    ch = make_relabel_expr(fcd, fmt_cnf(fcd), w["c1"])
                    hdx_expr = "(Or.inl rfl)" if dx == 1 else f"(Or.inr ⟨rfl, {get_hn_name(y, b)}, rfl⟩)"
                    hdy_expr = "(Or.inl rfl)" if dy == 1 else f"(Or.inr ⟨rfl, {get_hn_name(x, a)}, rfl⟩)"
                    return f"(fg_km9' (dx := {dx}) (dy := {dy}) (cv := {fmt_bool(cx)}) (dv := {fmt_bool(cy)}) hn_{nid} {get_hn_name(x, cx)} {get_hr_name(x, a)} {get_hr_name(y, b)} {get_hr_name(x, cx)} rfl {hdx_expr} {hdy_expr} rfl (le_of_ble rfl) {ch})"
                else:
                    raise ValueError(f"Unknown FC FG kind: {kind}")

            row_defs = []
            row_names = []
            for i, x in enumerate(vs):
                rest = vs[i + 1:]
                if not rest:
                    row_names.append("forall_mem_nil")
                    continue
                acc = "forall_mem_nil"
                for y in reversed(rest):
                    if is_mon:
                        p0 = build_mon_case(x, y, False)
                        p1 = build_mon_case(x, y, True)
                        elem = f"(forall_bool1 {p0} {p1})"
                    else:
                        p00 = build_fc_case(x, y, False, False)
                        p01 = build_fc_case(x, y, False, True)
                        p10 = build_fc_case(x, y, True, False)
                        p11 = build_fc_case(x, y, True, True)
                        elem = f"(forall_bool2 {p00} {p01} {p10} {p11})"
                    acc = f"(forall_mem_cons {elem} {acc})"
                rname = f"row_{nid}_{x}"
                if is_mon:
                    row_defs.append(
                        f"private theorem {rname} : ∀ y ∈ ({fmt_nat_list(rest)} : List Nat), ∀ a : Bool, MonFirstGateKill (evalCNF c_{nid}) {need} {x} y a :=\n  {acc}"
                    )
                else:
                    row_defs.append(
                        f"private theorem {rname} : ∀ y ∈ ({fmt_nat_list(rest)} : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF c_{nid}) {need} {x} y a b :=\n  {acc}"
                    )
                row_names.append(rname)

            # Emit 1-var cofactor defs & lemmas first
            for v, b in sorted(need_r):
                out.append(f"private def c_{nid}_{int(b)}_{v} : CNF := {fmt_cnf(rcnf[(v, b)])}")
                out.append(f"private theorem hr_{nid}_{int(b)}_{v} : restrictCNF c_{nid} {v} {fmt_bool(b)} = c_{nid}_{int(b)}_{v} := rfl")
                if (v, b) in need_hn:
                    out.append(f"private theorem hn_{nid}_{int(b)}_{v} : isNormCNF c_{nid}_{int(b)}_{v} = true := rfl")
                if (v, b) in need_hnc:
                    out.append(f"private theorem hnc_{nid}_{int(b)}_{v} : cnfNonConst c_{nid}_{int(b)}_{v} = true := rfl")
            for _, def_ln in ch1_cache.values():
                out.append(def_ln)
            out.extend(pivot_defs)
            out.extend(row_defs)

            hall = "trivial"
            for rname in reversed(row_names):
                hall = f"⟨{rname}, {hall}⟩"
            fg_fn = "p6c_mon_first_gate" if is_mon else "cnf_first_gate"
            out.append(
                f"{sig}\n"
                f"  {fg_fn} (f := c_{nid}) (vs := {fmt_nat_list(vs)}) hn_{nid} rfl (le_of_ble rfl) {hall}\n"
            )
        else:
            raise ValueError(f"Unsupported rule {rule}")
        return out

    os.makedirs(out_dir, exist_ok=True)
    written_files = []

    if len(chunks) == 1:
        lines = [
            "import FcKernel.Certs.P6C_MonRules",
            "",
            "namespace FcKernel.Certs",
            "",
            "open FcKernel FcKernel.P6C",
            "",
        ]
        for rec in chunks[0]:
            lines.extend(emit_record(rec))
        rcnf, rlb = nodes[root_id]
        assert rlb >= target
        lines.append(
            f"theorem {cert_thm_name} : {lb_ty} (evalCNF {fmt_cnf(rcnf)}) {target} :=\n"
            f"  {'monLB_mono' if is_mon else 'fcLB_mono'} {prefix}_{root_id} (le_of_ble rfl)\n"
        )
        lines.append("end FcKernel.Certs\n")
        path = os.path.join(out_dir, f"{mod_name}.lean")
        with open(path, "w") as out_f:
            out_f.write("\n".join(lines))
        written_files.append(f"FcKernel.Certs.{mod_name}")
        return 1, len(records), written_files

    # Multi-chunk emission
    for ci, ch in enumerate(chunks):
        dep_chunks = sorted({node_chunk[d] for rec in ch for d in record_deps(rec) if node_chunk[d] < ci})
        lines = ["import FcKernel.Certs.P6C_MonRules"]
        for dc in dep_chunks:
            lines.append(f"import FcKernel.Certs.{mod_name}_c{dc}")
        lines += [
            "",
            "namespace FcKernel.Certs",
            "",
            "open FcKernel FcKernel.P6C",
            "",
        ]
        for rec in ch:
            lines.extend(emit_record(rec))
        lines.append("end FcKernel.Certs\n")
        cpath = os.path.join(out_dir, f"{mod_name}_c{ci}.lean")
        with open(cpath, "w") as out_f:
            out_f.write("\n".join(lines))
        written_files.append(f"FcKernel.Certs.{mod_name}_c{ci}")

    # Top-level wrapper file
    root_ci = node_chunk[root_id]
    rcnf, rlb = nodes[root_id]
    assert rlb >= target
    wlines = [
        f"import FcKernel.Certs.{mod_name}_c{root_ci}",
        "",
        "namespace FcKernel.Certs",
        "",
        "open FcKernel FcKernel.P6C",
        "",
        f"theorem {cert_thm_name} : {lb_ty} (evalCNF {fmt_cnf(rcnf)}) {target} :=",
        f"  {'monLB_mono' if is_mon else 'fcLB_mono'} {prefix}_{root_id} (le_of_ble rfl)",
        "",
        "end FcKernel.Certs",
        "",
    ]
    wpath = os.path.join(out_dir, f"{mod_name}.lean")
    with open(wpath, "w") as out_f:
        out_f.write("\n".join(wlines))
    written_files.append(f"FcKernel.Certs.{mod_name}")
    return len(chunks), len(records), written_files


TARGETS = [
    # 6 remaining connected cubic v5 MON certs
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/k33_bare_mon_14.jsonl", "P6C_K33_mon14", "cert_P6C_K33_mon14", 1500),
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/prism3_bare_mon_14.jsonl", "P6C_Prism3_mon14", "cert_P6C_Prism3_mon14", 1500),
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/wagner_m8_mon_19.jsonl", "P6C_Wagner_M8_mon19", "cert_P6C_Wagner_M8_mon19", 950),
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/cubic8_t1_mon_19.jsonl", "P6C_Cubic8_T1_mon19", "cert_P6C_Cubic8_T1_mon19", 950),
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/cubic8_t2_mon_19.jsonl", "P6C_Cubic8_T2_mon19", "cert_P6C_Cubic8_T2_mon19", 950),
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/cubic8_two_diam_mon_19.jsonl", "P6C_Cubic8_TwoDiam_mon19", "cert_P6C_Cubic8_TwoDiam_mon19", 950),
    # 3 compact bare FC certs
    (f"{R34_BASE}/round5/r5_audit/certs_q3_r5/two_c4_bridge_fc_11.jsonl", "P6C_TwoC4Bridge_fc11", "cert_P6C_TwoC4Bridge_fc11", 1500),
    (f"{R34_BASE}/round3/certs_r3/diamond_fc_7.jsonl", "P6C_Diamond_fc7", "cert_P6C_Diamond_fc7", 1500),
    (f"{R34_BASE}/round3/certs_r3/k4_fc_9.jsonl", "P6C_K4_fc9", "cert_P6C_K4_fc9", 1500),
    # 4 tiny LRAT base-LB FC certs
    (f"{R34_BASE}/round5/r5_q3/base_lb/c6_bare_fc_7.jsonl", "P6C_C6_bare_fc7", "cert_P6C_C6_bare_fc7", 1500),
    (f"{R34_BASE}/round5/r5_q3/base_lb/k4_bare_fc_8.jsonl", "P6C_K4_bare_fc8", "cert_P6C_K4_bare_fc8", 1500),
    (f"{R34_BASE}/round5/r5_q3/base_lb/k23_bare_fc_8.jsonl", "P6C_K23_bare_fc8", "cert_P6C_K23_bare_fc8", 1500),
    (f"{R34_BASE}/round5/r5_q3/base_lb/f3_bare_fc_9.jsonl", "P6C_F3_bare_fc9", "cert_P6C_F3_bare_fc9", 1500),
]


def main():
    total_chunks = 0
    total_nodes = 0
    for path, mod_name, thm_name, max_w in TARGETS:
        nchunks, nnodes, mods = compile_jsonl_cert(path, mod_name, thm_name, max_w)
        total_chunks += nchunks
        total_nodes += nnodes
        print(f"Generated {mod_name}: {nnodes} nodes -> {nchunks} chunk(s) ({len(mods)} module(s))")
    print(f"TOTAL: 13 certs, {total_nodes} nodes, {total_chunks} chunks")


if __name__ == "__main__":
    main()
