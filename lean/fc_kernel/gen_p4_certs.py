#!/usr/bin/env python3
"""
Phase 4 Pure-Kernel Proof-Term Compiler (`gen_p4_certs.py`).

Compiles BOTH:
1. Prior-track `r34-circuit-bounds` JSONL certificates (`f3_fc_16.jsonl`, `q3_fc_18.jsonl`)
   using ONLY proven-sound `FcKernel` rules (asserting mandatory `F1_PAIR_CC` guards!)
   plus `FcKernel.P4.cnf_relabel`.
2. Batch 2 & Batch 3 `.cert` DAG certificates with weighted chunking across `FcKernel/Certs/P4_*.lean`
   for balanced 32-core parallel `lake build`.

ZERO `sorry`, ZERO `native_decide`, ZERO extra axioms.
Strictly writes ONLY `FcKernel/Certs/P4_*.lean`.
"""

import json
import os
import sys

LEAN_KERNEL_DIR = "."
CERTS_OUT_DIR = os.path.join(LEAN_KERNEL_DIR, "FcKernel", "Certs")
PRIOR_R34_DIR = "../../prior_tracks/r34-circuit-bounds/fanout1-cascade-q3"
BATCH3_DIR = "../../verifiers/climber/certs_batch3"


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


# ==============================================================================
# PART 1: r34-circuit-bounds JSONL Compiler (f3_fc_16.jsonl, q3_fc_18.jsonl)
# ==============================================================================

def compile_jsonl_cert(jsonl_path: str, mod_name: str, out_dir: str = CERTS_OUT_DIR):
    assert mod_name.startswith("P4_"), f"Ownership violation: {mod_name} must start with P4_"
    with open(jsonl_path) as fh:
        header = json.loads(fh.readline())
        assert header["mode"] == "free_complement", f"Expected free_complement mode, got {header['mode']}"
        records = [json.loads(ln) for ln in fh if ln.strip()]

    prefix = f"s_{mod_name}"
    nodes = {}  # nid -> (cnf, lb)
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, f"{mod_name}.lean")

    def emit_child_ref(sub_cnf, child_ref) -> str:
        if isinstance(child_ref, int):
            cid, perm = child_ref, None
        else:
            cid, raw_perm = child_ref
            perm = {int(k): int(v) for k, v in raw_perm.items()}
        tgt_cnf, _ = nodes[cid]
        if perm is None:
            assert sub_cnf == tgt_cnf, f"Direct child CNF mismatch for {cid}"
            return f"{prefix}_{cid}"
        # Verify forward permutation maps sub_cnf -> tgt_cnf
        mapped = lean_normalize_cnf([tuple(sorted(perm[v] for v in c)) for c in sub_cnf])
        assert mapped == tgt_cnf, f"Permuted child CNF mismatch for {cid}: {mapped} != {tgt_cnf}"
        if all(k == v for k, v in perm.items()) and sub_cnf == tgt_cnf:
            return f"{prefix}_{cid}"
        max_k = max(perm.keys()) if perm else 0
        m_list = [perm.get(i, i) for i in range(max_k + 1)]
        return f"(cnf_relabel {fmt_nat_list(m_list)} rfl rfl {prefix}_{cid})"

    lines = [
        "import FcKernel.P4_Helpers",
        "",
        "namespace FcKernel.Certs",
        "",
        "open FcKernel FcKernel.P4",
        "",
    ]

    for rec in records:
        nid = int(rec["id"])
        cnf = lean_normalize_cnf([tuple(c) for c in rec["clauses"]])
        need = int(rec["lb"])
        rule = rec["rule"]
        args = rec.get("args", {})
        f_str = fmt_cnf(cnf)
        sig = f"theorem {prefix}_{nid} : FcLB (evalCNF {f_str}) {need} :="

        if rule == "BASE_CONST":
            assert need == 0
            lines.append(f"{sig}\n  cnf_triv {f_str}\n")
        elif rule == "BASE_ESS":
            lines.append(f"{sig}\n  cnf_ess rfl (le_of_ble rfl)\n")
        elif rule == "BASE_NON_RO":
            lines.append(f"{sig}\n  cnf_non_ro rfl (le_of_ble rfl) rfl\n")
        elif rule == "PIN_1":
            v, val = int(args["v"]), bool(args["val"])
            sub = lean_restrict_cnf(cnf, v, val)
            ch = emit_child_ref(sub, args["child"])
            lines.append(
                f"{sig}\n"
                f"  cnf_pin1 (v := {v}) (val := {fmt_bool(val)}) rfl rfl rfl rfl (le_of_ble rfl) {ch}\n"
            )
        elif rule == "REDUCE_UNIT":
            v = int(args["v"])
            sub = lean_restrict_cnf(cnf, v, True)
            ch = emit_child_ref(sub, args["child"])
            lines.append(
                f"{sig}\n"
                f"  cnf_pin1 (v := {v}) (val := true) rfl rfl rfl rfl (le_of_ble rfl) {ch}\n"
            )
        elif rule == "REDUCE_DUP":
            v = int(args["v"])
            sub = lean_restrict_cnf(cnf, v, False)
            ch = emit_child_ref(sub, args["child"])
            lines.append(
                f"{sig}\n"
                f"  cnf_pin1 (v := {v}) (val := false) rfl rfl rfl rfl (le_of_ble rfl) {ch}\n"
            )
        elif rule == "SPLIT_2":
            v = int(args["v"])
            sub0 = lean_restrict_cnf(cnf, v, False)
            sub1 = lean_restrict_cnf(cnf, v, True)
            ch0 = emit_child_ref(sub0, args["child0"])
            ch1 = emit_child_ref(sub1, args["child1"])
            lines.append(
                f"{sig}\n"
                f"  cnf_split2 (v := {v}) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) {ch0} {ch1}\n"
            )
        elif rule == "F1_PAIR_CASCADE":
            v1, a1 = int(args["v1"]), bool(args["a1"])
            v2, a2 = int(args["v2"]), bool(args["a2"])
            fn1 = lean_restrict_cnf(cnf, v1, not a1)
            fn2 = lean_restrict_cnf(cnf, v2, not a2)
            fc1 = lean_restrict_cnf(cnf, v1, a1)
            fc2 = lean_restrict_cnf(cnf, v2, a2)
            pr1 = emit_child_ref(fn1, args["kill_v1"])
            pr2 = emit_child_ref(fn2, args["kill_v2"])
            nw = args["neq_witness"]
            nk = nw["k"]
            if nk == "AA":
                # MANDATORY SOUNDNESS GUARD CHECK!
                assert lean_depends_on(fc1, v2) and lean_depends_on(fc2, v1), (
                    f"Node {nid}: UNGUARDED F1_PAIR_CC rejected! v1={v1} a1={a1} v2={v2} a2={a2}"
                )
                fcc = lean_restrict_cnf(fc1, v2, a2)
                c1 = emit_child_ref(fc1, nw["c_a1"])
                c2 = emit_child_ref(fc2, nw["c_a2"])
                cc = emit_child_ref(fcc, nw["c_aa"])
                lines.append(
                    f"{sig}\n"
                    f"  cnf_f1_pair_cc (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                    f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                    f"    rfl rfl rfl rfl rfl\n"
                    f"    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                    f"    {pr1} {pr2} {c1} {c2} {cc}\n"
                )
            elif nk == "NN":
                fnn = lean_restrict_cnf(fn1, v2, not a2)
                cnn = emit_child_ref(fnn, nw["c"])
                lines.append(
                    f"{sig}\n"
                    f"  cnf_f1_pair_nn (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                    f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl\n"
                    f"    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                    f"    {pr1} {pr2} {cnn}\n"
                )
            else:
                # Build hshare for AN / NA
                if lean_depends_on(fc1, v2):
                    hshare = f"(f1Share_dep1 (fc1 := {fmt_cnf(fc1)}) rfl rfl rfl rfl)"
                elif lean_depends_on(fc2, v1):
                    hshare = f"(f1Share_dep2 (fc2 := {fmt_cnf(fc2)}) rfl rfl rfl rfl)"
                elif fc1 != fc2:
                    hshare = f"(f1Share_neq (fc1 := {fmt_cnf(fc1)}) (fc2 := {fmt_cnf(fc2)}) rfl rfl rfl rfl rfl rfl)"
                else:
                    ew = args["eq_witness"]
                    if ew["k"] == "A1":
                        hshare = f"(f1Share_skm1 rfl rfl rfl (le_of_ble rfl) {emit_child_ref(fc1, ew['c'])})"
                    elif ew["k"] == "NN":
                        fnn = lean_restrict_cnf(fn1, v2, not a2)
                        hshare = f"(f1Share_skm2 (fn1 := {fmt_cnf(fn1)}) rfl rfl rfl rfl rfl (le_of_ble rfl) {emit_child_ref(fnn, ew['c'])})"
                    else:
                        raise ValueError(f"Unsupported eq_witness: {ew}")
                if nk == "AN":
                    fcn = lean_restrict_cnf(fc1, v2, not a2)
                    ccn = emit_child_ref(fcn, nw["c"])
                    lines.append(
                        f"{sig}\n"
                        f"  cnf_f1_pair_cn (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                        f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl\n"
                        f"    {hshare}\n"
                        f"    rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                        f"    {pr1} {pr2} {ccn}\n"
                    )
                elif nk == "NA":
                    fnc = lean_restrict_cnf(fn1, v2, a2)
                    cnc = emit_child_ref(fnc, nw["c"])
                    lines.append(
                        f"{sig}\n"
                        f"  cnf_f1_pair_nc (v1 := {v1}) (v2 := {v2}) (a1 := {fmt_bool(a1)}) (a2 := {fmt_bool(a2)})\n"
                        f"    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl\n"
                        f"    {hshare}\n"
                        f"    rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)\n"
                        f"    {pr1} {pr2} {cnc}\n"
                    )
                else:
                    raise ValueError(f"Unknown F1_PAIR_CASCADE neq_witness: {nk}")
        elif rule == "FIRST_GATE":
            vs = lean_ess_vars(cnf)
            cases_map = args["cases"]
            rcnf = {}
            need_hr = set()
            need_hn = set()
            for v in vs:
                rcnf[(v, False)] = lean_restrict_cnf(cnf, v, False)
                rcnf[(v, True)] = lean_restrict_cnf(cnf, v, True)
            split_rows = len(vs) >= 11
            pfx_fg = f"{prefix}_{nid}_" if split_rows else ""
            hn_ref = f"{pfx_fg}hn" if split_rows else "hn"

            def build_jsonl_quad(x: int, y: int, a: bool, b: bool) -> str:
                w = cases_map[f"{x},{int(a)},{y},{int(b)}"]
                kind = w["k"]
                fxc = rcnf[(x, a)]
                fxnc = rcnf[(x, not a)]
                fyc = rcnf[(y, b)]
                fync = rcnf[(y, not b)]
                dx = 2 if lean_depends_on(fyc, x) else 1
                dy = 2 if lean_depends_on(fxc, y) else 1
                hrx = f"{pfx_fg}hr{int(a)}_{x}"
                hrxn = f"{pfx_fg}hr{int(not a)}_{x}"
                hry = f"{pfx_fg}hr{int(b)}_{y}"
                hryn = f"{pfx_fg}hr{int(not b)}_{y}"
                hnx = f"{pfx_fg}hn{int(a)}_{x}"
                hnxn = f"{pfx_fg}hn{int(not a)}_{x}"
                hny = f"{pfx_fg}hn{int(b)}_{y}"

                if kind == "CTRL_X":
                    ch = emit_child_ref(fxc, w["c"])
                    need_hr.add((x, a))
                    if dx == 1:
                        return f"(fg_km1_d1 {hn_ref} {hrx} rfl (le_of_ble rfl) {ch})"
                    else:
                        need_hr.add((y, b)); need_hn.add((y, b))
                        return f"(fg_km1_d2 {hn_ref} {hny} {hrx} {hry} rfl rfl (le_of_ble rfl) {ch})"
                elif kind == "CTRL_Y":
                    ch = emit_child_ref(fyc, w["c"])
                    need_hr.add((y, b))
                    if dy == 1:
                        return f"(fg_km2_d1 {hn_ref} {hry} rfl (le_of_ble rfl) {ch})"
                    else:
                        need_hr.add((x, a)); need_hn.add((x, a))
                        return f"(fg_km2_d2 {hn_ref} {hnx} {hrx} {hry} rfl rfl (le_of_ble rfl) {ch})"
                elif kind == "NCTRL_X":
                    ch = emit_child_ref(fxnc, w["c"])
                    need_hr.add((x, not a)); need_hr.add((y, b)); need_hn.add((y, b))
                    return f"(fg_km3 {hn_ref} {hny} {hrxn} {hry} rfl rfl (le_of_ble rfl) {ch})"
                elif kind == "NCTRL_Y":
                    ch = emit_child_ref(fync, w["c"])
                    need_hr.add((x, a)); need_hn.add((x, a)); need_hr.add((y, not b))
                    return f"(fg_km4 {hn_ref} {hnx} {hrx} {hryn} rfl rfl (le_of_ble rfl) {ch})"
                elif kind == "SPLIT_POL_X":
                    c1 = emit_child_ref(fxc, w["c1"])
                    c2 = emit_child_ref(fxnc, w["c2"])
                    need_hr.add((x, a)); need_hr.add((x, not a)); need_hr.add((y, b)); need_hn.add((y, b))
                    return f"(fg_km5 {hn_ref} {hny} {hrx} {hrxn} {hry} rfl rfl (le_of_ble rfl) {c1} rfl (le_of_ble rfl) {c2})"
                elif kind == "SPLIT_POL_Y":
                    c1 = emit_child_ref(fyc, w["c1"])
                    c2 = emit_child_ref(fync, w["c2"])
                    need_hr.add((x, a)); need_hn.add((x, a)); need_hr.add((y, b)); need_hr.add((y, not b))
                    return f"(fg_km6 {hn_ref} {hnx} {hrx} {hry} {hryn} rfl rfl (le_of_ble rfl) {c1} rfl (le_of_ble rfl) {c2})"
                elif kind == "SAME_POL_5":
                    side = w.get("side", "ab")
                    c1 = emit_child_ref(fxnc, w["x_nc"])
                    c2 = emit_child_ref(fync, w["y_nc"])
                    if side == "ab":
                        sub_m = lean_restrict_cnf(fxc, y, not b)
                        c3 = emit_child_ref(sub_m, w["mix"])
                        need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                        need_hn.update([(x, a), (y, b)])
                        return (
                            f"(fg_km7 {hn_ref} {hnx} {hny} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                            f"rfl (le_of_ble rfl) {c1} rfl (le_of_ble rfl) {c2} rfl (le_of_ble rfl) {c3})"
                        )
                    else:
                        sub_m = lean_restrict_cnf(fxnc, y, b)
                        c3 = emit_child_ref(sub_m, w["mix"])
                        need_hr.update([(x, a), (x, not a), (y, b), (y, not b)])
                        need_hn.update([(x, a), (x, not a), (y, b)])
                        return (
                            f"(fg_km8 {hn_ref} {hnx} {hny} {hnxn} {hrx} {hrxn} {hry} {hryn} rfl rfl rfl "
                            f"rfl (le_of_ble rfl) {c1} rfl (le_of_ble rfl) {c2} rfl (le_of_ble rfl) {c3})"
                        )
                elif kind == "PAIR_XY":
                    cv, dv = bool(w["cx"]), bool(w["cy"])
                    sub_xy = lean_restrict_cnf(rcnf[(x, cv)], y, dv)
                    ch = emit_child_ref(sub_xy, w["c"])
                    need_hr.update([(x, a), (y, b), (x, cv)])
                    need_hn.add((x, cv))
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
                        f"{hn_ref} {hnc_n} {hrx} {hry} {hrc} rfl {hdx_s} {hdy_s} rfl (le_of_ble rfl) {ch})"
                    )
                else:
                    raise ValueError(f"Unsupported JSONL FIRST_GATE kind: {kind}")

            row_terms = []
            for i in range(len(vs)):
                x = vs[i]
                row = "forall_mem_nil"
                for j in range(len(vs) - 1, i, -1):
                    y = vs[j]
                    q00 = build_jsonl_quad(x, y, False, False)
                    q01 = build_jsonl_quad(x, y, False, True)
                    q10 = build_jsonl_quad(x, y, True, False)
                    q11 = build_jsonl_quad(x, y, True, True)
                    row = f"(forall_mem_cons (forall_bool2 {q00} {q01} {q10} {q11}) {row})"
                row_terms.append(row)

            vs_str = fmt_nat_list(vs)
            if split_rows:
                lines.append(f"private theorem {hn_ref} : isNormCNF {f_str} = true := rfl")
                for v in vs:
                    for val in (False, True):
                        if (v, val) in need_hr:
                            fc_s = fmt_cnf(rcnf[(v, val)])
                            lines.append(
                                f"private theorem {pfx_fg}hr{int(val)}_{v} : restrictCNF {f_str} {v} {fmt_bool(val)} = {fc_s} := rfl"
                            )
                        if (v, val) in need_hn:
                            fc_s = fmt_cnf(rcnf[(v, val)])
                            lines.append(
                                f"private theorem {pfx_fg}hn{int(val)}_{v} : isNormCNF {fc_s} = true := rfl"
                            )
                row_names = []
                for i, row in enumerate(row_terms):
                    x = vs[i]
                    tail_s = fmt_nat_list(vs[i + 1:])
                    rname = f"{pfx_fg}row_{i}"
                    row_names.append(rname)
                    lines.append("set_option maxHeartbeats 4000000 in")
                    lines.append(
                        f"private theorem {rname} : ∀ y ∈ ({tail_s} : List Nat), ∀ a b : Bool, "
                        f"FirstGateKill (evalCNF {f_str}) {need} {x} y a b :=\n  {row}"
                    )
                apk = "trivial"
                for rname in reversed(row_names):
                    apk = f"⟨{rname}, {apk}⟩"
                lines.append(sig)
                lines.append(f"  cnf_first_gate (vs := {vs_str}) {hn_ref} rfl (le_of_ble rfl) {apk}\n")
            else:
                if len(vs) >= 9:
                    lines.append("set_option maxHeartbeats 4000000 in")
                lines.append(sig)
                lines.append(f"  have hn : isNormCNF {f_str} = true := rfl")
                for v in vs:
                    for val in (False, True):
                        if (v, val) in need_hr:
                            fc_s = fmt_cnf(rcnf[(v, val)])
                            lines.append(
                                f"  have hr{int(val)}_{v} : restrictCNF {f_str} {v} {fmt_bool(val)} = {fc_s} := rfl"
                            )
                        if (v, val) in need_hn:
                            fc_s = fmt_cnf(rcnf[(v, val)])
                            lines.append(
                                f"  have hn{int(val)}_{v} : isNormCNF {fc_s} = true := rfl"
                            )
                apk = "trivial"
                for row in reversed(row_terms):
                    apk = f"⟨{row}, {apk}⟩"
                lines.append(f"  cnf_first_gate (vs := {vs_str}) hn rfl (le_of_ble rfl) {apk}\n")
        else:
            raise ValueError(f"Unsupported JSONL rule: {rule}")

        nodes[nid] = (cnf, need)

    root_id = int(header["root_id"])
    root_cnf, root_need = nodes[root_id]
    expected_root = lean_normalize_cnf([tuple(c) for c in header["root_clauses"]])
    assert root_cnf == expected_root and root_need >= int(header["target"])
    lines.append(
        f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
        f"  {prefix}_{root_id}\n"
    )
    lines.append("end FcKernel.Certs\n")

    with open(out_path, "w") as fh:
        fh.write("\n".join(lines))
    print(f"[JSONL] Generated {mod_name}.lean: {len(records)} decls, root_need={root_need}, root_cls={len(root_cnf)}")
    return root_cnf, root_need


# ==============================================================================
# PART 2: Weighted-Chunked .cert Compiler (Batch 2 & Batch 3)
# ==============================================================================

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
                deps.add(args[p + 5]); p += 6
            elif km in (5, 6):
                deps.add(args[p + 5]); deps.add(args[p + 6]); p += 7
            elif km in (7, 8):
                deps.add(args[p + 5]); deps.add(args[p + 6]); deps.add(args[p + 7]); p += 8
            elif km == 9:
                deps.add(args[p + 7]); p += 8
            else:
                raise ValueError(f"Unknown FIRST_GATE km={km}")
    else:
        raise ValueError(f"Unknown rule {rule}")
    return deps


def step_weight(cnf, rule: str) -> int:
    if rule == "FIRST_GATE":
        k = len(lean_ess_vars(cnf))
        return max(5, (k * k) // 4)
    if rule.startswith("F1_PAIR"):
        return 3
    return 1


def emit_cert_step(sid: int, need: int, cnf, rule: str, args: list[int], steps, prefix: str) -> str:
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

    if rule == "FIRST_GATE":
        vs = lean_ess_vars(cnf)
        quads = {}
        p = 0
        while p < len(args):
            x, y, a_i, b_i, km = args[p:p + 5]
            a, b = bool(a_i), bool(b_i)
            if km in (1, 2, 3, 4):
                quads[(x, y, a, b)] = (km, args[p + 5]); p += 6
            elif km in (5, 6):
                quads[(x, y, a, b)] = (km, args[p + 5], args[p + 6]); p += 7
            elif km in (7, 8):
                quads[(x, y, a, b)] = (km, args[p + 5], args[p + 6], args[p + 7]); p += 8
            elif km == 9:
                quads[(x, y, a, b)] = (km, bool(args[p + 5]), bool(args[p + 6]), args[p + 7]); p += 8
            else:
                raise ValueError(f"Unknown km={km}")

        rcnf = {}
        need_hr = set()
        need_hn = set()
        for v in vs:
            rcnf[(v, False)] = lean_restrict_cnf(cnf, v, False)
            rcnf[(v, True)] = lean_restrict_cnf(cnf, v, True)

        split_rows = len(vs) >= 6
        pfx_fg = f"{prefix}_{sid}_" if split_rows else ""
        hn_ref = f"{pfx_fg}hn" if split_rows else "hn"

        def build_quad(x: int, y: int, a: bool, b: bool) -> str:
            info = quads[(x, y, a, b)]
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
                    f"{hn_ref} {hnc_n} {hrx} {hry} {hrc} rfl {hdx_s} {hdy_s} rfl (le_of_ble rfl) {ref(cid)})"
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
                tail_s = fmt_nat_list(vs[i + 1:])
                rname = f"{pfx_fg}row_{i}"
                row_names.append(rname)
                lines_out.append("set_option maxHeartbeats 4000000 in")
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

        if len(vs) >= 9:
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
        lines_out.append(f"  cnf_first_gate (vs := {vs_str}) hn rfl (le_of_ble rfl) {apk}\n")
        return "\n".join(lines_out)

    raise ValueError(f"Unknown rule {rule}")


def compile_cert_weighted(
    cert_path: str,
    mod_name: str,
    max_steps: int = 350,
    max_bytes: int = 120_000,
    out_dir: str = CERTS_OUT_DIR,
):
    assert mod_name.startswith("P4_"), f"Ownership violation: {mod_name} must start with P4_"
    _, steps = parse_cert(cert_path)
    nsteps = len(steps)
    os.makedirs(out_dir, exist_ok=True)
    prefix = f"s_{mod_name}"

    # Pre-render all step strings so LPT packs by EXACT emitted byte size (keeping peak Lean RSS < 1 GB/chunk!)
    step_texts = [emit_cert_step(s_id, need, cnf, rule, args, steps, prefix) for (s_id, need, cnf, rule, args) in steps]

    # Topological level-sharded LPT chunking:
    # Steps at the same DAG level have ZERO dependencies on each other, enabling
    # parallel `lake build` across every level with bounded memory per chunk!
    lvl = [0] * nsteps
    by_level: dict[int, list[int]] = {}
    for sid, need, cnf, rule, args in steps:
        ch = step_children(rule, args)
        l = 0 if not ch else 1 + max(lvl[c] for c in ch)
        lvl[sid] = l
        by_level.setdefault(l, []).append(sid)

    max_l = max(lvl) if nsteps > 0 else 0
    chunks: list[list[int]] = []
    total_all_bytes = sum(len(t) for t in step_texts)
    if nsteps <= max_steps and total_all_bytes <= max_bytes:
        chunks.append(list(range(nsteps)))
    else:
        for l in range(max_l + 1):
            sids = by_level.get(l, [])
            if not sids:
                continue
            weights = [(len(step_texts[sid]), sid) for sid in sids]
            total_b = sum(w for w, _ in weights)
            k = max(1, (len(sids) + max_steps - 1) // max_steps, (total_b + max_bytes - 1) // max_bytes)
            # LPT bin packing: heaviest steps first into lightest bucket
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

    # Clean up any stale chunks from previous runs of this mod_name
    for fn in os.listdir(out_dir):
        if fn.startswith(f"{mod_name}_c") and fn.endswith(".lean"):
            os.remove(os.path.join(out_dir, fn))

    if len(chunks) == 1:
        out_path = os.path.join(out_dir, f"{mod_name}.lean")
        with open(out_path, "w") as fh:
            fh.write("import FcKernel.CertHelpers\n\n")
            fh.write("namespace FcKernel.Certs\n\n")
            for sid in chunks[0]:
                fh.write(step_texts[sid])
                fh.write("\n")
            root_sid, root_need, root_cnf, _, _ = steps[-1]
            fh.write(
                f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
                f"  {prefix}_{root_sid}\n\n"
            )
            fh.write("end FcKernel.Certs\n")
        print(f"[CERT ] Generated {mod_name}: 1 module, {nsteps} steps, root_need={root_need}")
        return [f"FcKernel.Certs.{mod_name}"], steps[-1]

    step_to_chunk = {}
    for cidx, c_sids in enumerate(chunks):
        for sid in c_sids:
            step_to_chunk[sid] = cidx

    mods = []
    for cidx, c_sids in enumerate(chunks):
        ref_chunks = set()
        for sid in c_sids:
            _, _, _, rule, args = steps[sid]
            for cid in step_children(rule, args):
                ch = step_to_chunk[cid]
                assert ch < cidx, f"Chunk ordering violation: {ch} >= {cidx}"
                ref_chunks.add(ch)
        chunk_mod = f"{mod_name}_c{cidx}"
        out_path = os.path.join(out_dir, f"{chunk_mod}.lean")
        with open(out_path, "w") as fh:
            fh.write("import FcKernel.CertHelpers\n")
            for ch in sorted(ref_chunks):
                fh.write(f"import FcKernel.Certs.{mod_name}_c{ch}\n")
            fh.write("\nnamespace FcKernel.Certs\n\n")
            for sid in c_sids:
                fh.write(step_texts[sid])
                fh.write("\n")
            fh.write("end FcKernel.Certs\n")
        mods.append(f"FcKernel.Certs.{chunk_mod}")

    root_sid, root_need, root_cnf, _, _ = steps[-1]
    root_chunk = step_to_chunk[root_sid]
    wrap_path = os.path.join(out_dir, f"{mod_name}.lean")
    with open(wrap_path, "w") as fh:
        fh.write(f"import FcKernel.Certs.{mod_name}_c{root_chunk}\n\n")
        fh.write("namespace FcKernel.Certs\n\n")
        fh.write(
            f"theorem cert_{mod_name} : FcLB (evalCNF {fmt_cnf(root_cnf)}) {root_need} :=\n"
            f"  {prefix}_{root_sid}\n\n"
        )
        fh.write("end FcKernel.Certs\n")
    mods.append(f"FcKernel.Certs.{mod_name}")
    print(f"[CERT ] Generated {mod_name}: {len(chunks)} byte-balanced level chunks (depth={max_l + 1}) + wrapper, {nsteps} steps, root_need={root_need}")
    return mods, steps[-1]


def gen_m1():
    compile_jsonl_cert(os.path.join(PRIOR_R34_DIR, "f3_fc_16.jsonl"), "P4_f3_fc_16")
    compile_jsonl_cert(os.path.join(PRIOR_R34_DIR, "q3_fc_18.jsonl"), "P4_q3_fc_18")
    for fname, mname in [
        ("COVER_Grid3x4_25.cert", "P4_COVER_Grid3x4_25"),
        ("COVER_Prism5.cert", "P4_COVER_Prism5"),
        ("K4_1w0_x0.cert", "P4_K4_1w0_x0"),
        ("K4_2w0_x0.cert", "P4_K4_2w0_x0"),
        ("K4_3w0_x0.cert", "P4_K4_3w0_x0"),
    ]:
        compile_cert_weighted(os.path.join(BATCH3_DIR, fname), mname, max_steps=350, max_bytes=120_000)


def gen_m2(max_steps: int = 350, max_bytes: int = 120_000):
    for fname, mname in [
        ("COVER_Oct_5B.cert", "P4_COVER_Oct_5B"),
        ("Oct_minus_e_p.cert", "P4_Oct_minus_e_p"),
        ("COVER_K34_5B.cert", "P4_COVER_K34_5B"),
        ("K34_minus_e_p.cert", "P4_K34_minus_e_p"),
        ("K24_p.cert", "P4_K24_p"),
    ]:
        compile_cert_weighted(os.path.join(BATCH3_DIR, fname), mname, max_steps=max_steps, max_bytes=max_bytes)


def gen_m3_w6(max_steps: int = 350, max_bytes: int = 120_000):
    for fname, mname in [
        ("COVER_W6_5B.cert", "P4_COVER_W6_5B"),
        ("W6_x0_0.cert", "P4_W6_x0_0"),
        ("W6_rim_p.cert", "P4_W6_rim_p"),
        ("W6_spk_p.cert", "P4_W6_spk_p"),
        ("W6_v1_p.cert", "P4_W6_v1_p"),
    ]:
        compile_cert_weighted(os.path.join(BATCH3_DIR, fname), mname, max_steps=max_steps, max_bytes=max_bytes)


def gen_m3_petersen(max_steps: int = 350, max_bytes: int = 120_000):
    pdir = "../../verifiers/climber/certs_batch2/Petersen"
    with open(os.path.join(pdir, "manifest.json")) as fh:
        man = json.load(fh)
    for node in man["nodes"]:
        cf = node["cert_file"]
        if cf:
            stem = os.path.splitext(cf)[0]
            compile_cert_weighted(os.path.join(pdir, cf), f"P4_{stem}", max_steps=max_steps, max_bytes=max_bytes)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "m1":
        gen_m1()
    elif cmd == "m2":
        ms = int(sys.argv[2]) if len(sys.argv) > 2 else 350
        mb = int(sys.argv[3]) if len(sys.argv) > 3 else 120_000
        gen_m2(ms, mb)
    elif cmd == "m3_w6":
        ms = int(sys.argv[2]) if len(sys.argv) > 2 else 350
        mb = int(sys.argv[3]) if len(sys.argv) > 3 else 120_000
        gen_m3_w6(ms, mb)
    elif cmd == "m3_petersen":
        ms = int(sys.argv[2]) if len(sys.argv) > 2 else 350
        mb = int(sys.argv[3]) if len(sys.argv) > 3 else 120_000
        gen_m3_petersen(ms, mb)
    elif cmd == "jsonl":
        compile_jsonl_cert(sys.argv[2], sys.argv[3])
    elif cmd == "cert":
        ms = int(sys.argv[4]) if len(sys.argv) > 4 else 350
        mb = int(sys.argv[5]) if len(sys.argv) > 5 else 120_000
        compile_cert_weighted(sys.argv[2], sys.argv[3], ms, mb)
    else:
        raise ValueError(f"Unknown command: {cmd}")
