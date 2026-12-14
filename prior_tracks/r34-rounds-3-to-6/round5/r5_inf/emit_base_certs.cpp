#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Emits the 3 standalone v4 base-case certificates for k=2:
//   base_f2_9.jsonl (F_2 >= 9), base_q2_11.jsonl (Q_2 >= 11), base_ddq2_13.jsonl (DDQ(2) >= 13)
// All verified by both verify_cert_v4.py AND verify_monotone_inf_ladder.py!

struct CNF {
    vector<uint64_t> clauses;
    uint64_t ess_mask = 0;
    int normalize() {
        for (uint64_t c : clauses) if (c == 0) { clauses.assign(1, 0); ess_mask = 0; return 0; }
        if (clauses.empty()) { ess_mask = 0; return 1; }
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep; keep.reserve(clauses.size());
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c;
        return 2;
    }
    CNF restrict_var(int v, int val) const {
        CNF r; uint64_t bit = 1ULL << v; r.clauses.reserve(clauses.size());
        if (val == 1) { for (uint64_t c : clauses) if (!(c & bit)) r.clauses.push_back(c); }
        else { for (uint64_t c : clauses) r.clauses.push_back(c & ~bit); }
        r.normalize(); return r;
    }
    bool is_const() const { return clauses.empty() || (clauses.size() == 1 && clauses[0] == 0); }
    bool depends_on(int v) const { return (ess_mask >> v) & 1ULL; }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};

bool is_read_once(const CNF& f) {
    int k = f.num_ess(); if (k <= 1) return true;
    int vars[64], n = 0; uint64_t m = f.ess_mask;
    while (m) { vars[n++] = __builtin_ctzll(m); m &= m - 1; }
    int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
        t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
    }
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t vis = 1ULL, q = 1ULL;
    while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) {
        uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
        CNF f1, f2; for (uint64_t c : f.clauses) { if (c & gm) f1.clauses.push_back(c); else f2.clauses.push_back(c); }
        f1.normalize(); f2.normalize(); return is_read_once(f1) && is_read_once(f2);
    }
    uint64_t cvis = 1ULL, cq = 1ULL;
    while (cq) { int u = __builtin_ctzll(cq); cq &= cq - 1; uint64_t nxt = (~adj[u] & all) & ~cvis; cvis |= nxt; cq |= nxt; }
    if (cvis == all) return false;
    uint64_t maskA = 0, maskB = 0;
    for (int i = 0; i < n; i++) { if ((cvis >> i) & 1) maskA |= 1ULL << vars[i]; else maskB |= 1ULL << vars[i]; }
    vector<uint64_t> cA, cB;
    for (uint64_t c : f.clauses) {
        uint64_t a = c & maskA, b = c & maskB; if (!a || !b) return false;
        cA.push_back(a); cB.push_back(b);
    }
    sort(cA.begin(), cA.end()); cA.erase(unique(cA.begin(), cA.end()), cA.end());
    sort(cB.begin(), cB.end()); cB.erase(unique(cB.begin(), cB.end()), cB.end());
    if (cA.size() * cB.size() != f.clauses.size()) return false;
    CNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    return fA.clauses.size() == cA.size() && fB.clauses.size() == cB.size() && is_read_once(fA) && is_read_once(fB);
}

struct CNFKey {
    vector<uint64_t> clauses;
    bool operator==(const CNFKey& o) const { return clauses == o.clauses; }
};
struct CNFKeyHash {
    size_t operator()(const CNFKey& k) const {
        size_t h = k.clauses.size();
        for (uint64_t c : k.clauses) h ^= std::hash<uint64_t>{}(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

pair<CNFKey, vector<pair<int,int>>> canon_with_perm(const CNF& f) {
    int vars[64], n = 0; uint64_t em = f.ess_mask;
    while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
    int m = (int)f.clauses.size();
    uint64_t vcolor[64], ccolor[64], inc[64];
    for (int i = 0; i < n; i++) vcolor[i] = 1;
    for (int i = 0; i < m; i++) ccolor[i] = __builtin_popcountll(f.clauses[i]);
    for (int r = 0; r < 2; r++) {
        uint64_t nv[64], nc[64];
        for (int idx = 0; idx < n; idx++) {
            int v = vars[idx], cnt = 0;
            for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) inc[cnt++] = ccolor[i];
            sort(inc, inc + cnt);
            uint64_t h = vcolor[idx] * 0x9e3779b97f4a7c15ULL + cnt;
            for (int j = 0; j < cnt; j++) h = (h ^ (inc[j] + 0x517cc1b727220a95ULL)) * 0x9e3779b97f4a7c15ULL;
            nv[idx] = h;
        }
        memcpy(vcolor, nv, n * sizeof(uint64_t));
        for (int i = 0; i < m; i++) {
            int cnt = 0; uint64_t c = f.clauses[i];
            for (int idx = 0; idx < n; idx++) if ((c >> vars[idx]) & 1ULL) inc[cnt++] = vcolor[idx];
            sort(inc, inc + cnt);
            uint64_t h = ccolor[i] * 0x9e3779b97f4a7c15ULL + cnt;
            for (int j = 0; j < cnt; j++) h = (h ^ (inc[j] + 0x517cc1b727220a95ULL)) * 0x9e3779b97f4a7c15ULL;
            nc[i] = h;
        }
        memcpy(ccolor, nc, m * sizeof(uint64_t));
    }
    int order[64]; for (int i = 0; i < n; i++) order[i] = i;
    sort(order, order + n, [&](int a, int b) { return vcolor[a] != vcolor[b] ? vcolor[a] < vcolor[b] : vars[a] < vars[b]; });
    int mp[64]; vector<pair<int,int>> perm; perm.reserve(n);
    for (int i = 0; i < n; i++) { mp[vars[order[i]]] = i; perm.push_back({vars[order[i]], i}); }
    CNF res; res.clauses.reserve(m);
    for (uint64_t c : f.clauses) {
        uint64_t nc = 0, t = c; while (t) { nc |= 1ULL << mp[__builtin_ctzll(t)]; t &= t - 1; }
        res.clauses.push_back(nc);
    }
    res.normalize();
    return {CNFKey{std::move(res.clauses)}, std::move(perm)};
}

struct ChildRef { int node_id = -1; vector<pair<int,int>> perm; };
struct FGCase { int x, a, y, b; string kind; ChildRef c1, c2; };
struct ProofNode {
    CNFKey key; int lb = 0; string rule;
    int u = -1, v = -1, val = -1, v1 = -1, a1 = -1, v2 = -1, a2 = -1;
    ChildRef ch0, ch1, ch2;
    vector<FGCase> fg_cases;
};

struct BaseEmitter {
    vector<ProofNode> nodes;
    unordered_map<CNFKey, pair<int, int>, CNFKeyHash> memo;

    int add_node(ProofNode pn) {
        int id = (int)nodes.size();
        auto& e = memo[pn.key]; if (e.second == 0) e.second = 1000;
        if (e.first >= 0 && nodes[e.first].lb >= pn.lb) return e.first;
        e.first = id; nodes.push_back(std::move(pn)); return id;
    }

    ChildRef prove(const CNF& raw_f, int target) {
        if (raw_f.is_const()) return {-1, {}};
        auto [key, perm] = canon_with_perm(raw_f);
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= 0 && nodes[it->second.first].lb >= target) return {it->second.first, std::move(perm)};
            if (it->second.second <= target) return {-1, {}};
        } else memo[key] = {-1, 1000};
        CNF f; f.clauses = key.clauses; f.normalize();
        int nv = f.num_ess();
        if (target <= 0) { ProofNode pn; pn.key=key; pn.lb=0; pn.rule="BASE_ESS"; return {add_node(std::move(pn)), std::move(perm)}; }
        if (nv <= 1) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }
        if (nv - 1 >= target) { ProofNode pn; pn.key=key; pn.lb=nv-1; pn.rule="BASE_ESS"; return {add_node(std::move(pn)), std::move(perm)}; }
        if (nv >= target && !is_read_once(f)) { ProofNode pn; pn.key=key; pn.lb=nv; pn.rule="BASE_NON_RO"; return {add_node(std::move(pn)), std::move(perm)}; }

        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                ChildRef ch = prove(f.restrict_var(v, 1), target - 1);
                if (ch.node_id < 0) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }
                ProofNode pn; pn.key=key; pn.lb=nodes[ch.node_id].lb+1; pn.rule="REDUCE_UNIT"; pn.v=v; pn.ch0=ch;
                return {add_node(std::move(pn)), std::move(perm)};
            }
        }
        int m = (int)f.clauses.size();
        uint64_t sigs[64]; int sidx[64], sn = 0;
        for (int v = 0; v < nv; v++) {
            uint64_t sig = 0;
            for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
            for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                ChildRef ch = prove(f.restrict_var(v, 0), target - 1);
                if (ch.node_id < 0) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }
                ProofNode pn; pn.key=key; pn.lb=nodes[ch.node_id].lb+1; pn.rule="REDUCE_DUP"; pn.u=sidx[j]; pn.v=v; pn.ch0=ch;
                return {add_node(std::move(pn)), std::move(perm)};
            }
            sigs[sn] = sig; sidx[sn++] = v;
        }
        vector<CNF> f0(nv), f1(nv);
        for (int i = 0; i < nv; i++) { f0[i] = f.restrict_var(i, 0); f1[i] = f.restrict_var(i, 1); }
        vector<ChildRef> p0(nv), p1(nv); vector<int> l0(nv,-1), l1(nv,-1), d0(nv,1000), d1(nv,1000);
        auto gs = [&](int i, int val, int req) -> ChildRef {
            ChildRef& cr = val==0?p0[i]:p1[i]; int& lb = val==0?l0[i]:l1[i]; int& fl = val==0?d0[i]:d1[i];
            if (cr.node_id >= 0 && lb >= req) return cr;
            if (fl <= req) return {-1, {}};
            ChildRef res = prove(val==0?f0[i]:f1[i], req);
            if (res.node_id >= 0) { cr = res; lb = nodes[res.node_id].lb; } else fl = min(fl, req);
            return res;
        };
        for (int i = 0; i < nv; i++) {
            ChildRef c = gs(i, 0, target - 1);
            if (c.node_id >= 0) { ProofNode pn; pn.key=key; pn.lb=nodes[c.node_id].lb+1; pn.rule="PIN_1"; pn.v=i; pn.val=0; pn.ch0=c; return {add_node(std::move(pn)), std::move(perm)}; }
            c = gs(i, 1, target - 1);
            if (c.node_id >= 0) { ProofNode pn; pn.key=key; pn.lb=nodes[c.node_id].lb+1; pn.rule="PIN_1"; pn.v=i; pn.val=1; pn.ch0=c; return {add_node(std::move(pn)), std::move(perm)}; }
        }
        vector<pair<int,int>> f1v;
        for (int i = 0; i < nv; i++) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            ChildRef c0 = gs(i, 0, target - 2), c1 = gs(i, 1, target - 2);
            if (c0.node_id >= 0 && c1.node_id >= 0) {
                ProofNode pn; pn.key=key; pn.lb=min(nodes[c0.node_id].lb, nodes[c1.node_id].lb)+2; pn.rule="SPLIT_2"; pn.v=i; pn.ch0=c0; pn.ch1=c1;
                return {add_node(std::move(pn)), std::move(perm)};
            }
            if (c0.node_id >= 0) f1v.push_back({i, 1});
            else if (c1.node_id >= 0) f1v.push_back({i, 0});
        }
        for (size_t pi = 0; pi < f1v.size(); pi++) for (size_t pj = pi + 1; pj < f1v.size(); pj++) {
            int i = f1v[pi].first, a1 = f1v[pi].second, j = f1v[pj].first, a2 = f1v[pj].second;
            const CNF& fa1 = a1==0?f0[i]:f1[i], &fa2 = a2==0?f0[j]:f1[j];
            if (fa1.depends_on(j) && fa2.depends_on(i)) {
                CNF faa = fa1.restrict_var(j, a2);
                if (!faa.is_const()) {
                    ChildRef r = prove(faa, target - 4);
                    if (r.node_id >= 0) {
                        ProofNode pn; pn.key=key; pn.lb=target; pn.rule="F1_XESS_PAIR";
                        pn.v1=i; pn.a1=a1; pn.v2=j; pn.a2=a2; pn.ch0=gs(i,1-a1,target-2); pn.ch1=gs(j,1-a2,target-2); pn.ch2=r;
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
        }
        vector<FGCase> wits; bool all_ok = true;
        for (int i = 0; i < nv && all_ok; i++) for (int j = i + 1; j < nv && all_ok; j++) {
            for (int a = 0; a <= 1 && all_ok; a++) {
                const CNF& fxc = a==0?f0[i]:f1[i], &fxnc = a==0?f1[i]:f0[i]; int dy = fxc.depends_on(j)?2:1;
                for (int b = 0; b <= 1 && all_ok; b++) {
                    const CNF& fyc = b==0?f0[j]:f1[j], &fync = b==0?f1[j]:f0[j]; int dx = fyc.depends_on(i)?2:1;
                    FGCase w; w.x=i; w.a=a; w.y=j; w.b=b; bool ok = false;
                    if (!fxc.is_const()) { ChildRef c = gs(i, a, target-(dx+1)); if (c.node_id>=0) { w.kind="CTRL_X"; w.c1=c; ok=true; } }
                    if (!ok && !fyc.is_const()) { ChildRef c = gs(j, b, target-(dy+1)); if (c.node_id>=0) { w.kind="CTRL_Y"; w.c1=c; ok=true; } }
                    if (!ok && dx==2 && !fxnc.is_const()) { ChildRef c = gs(i, 1-a, target-2); if (c.node_id>=0) { w.kind="NCTRL_X"; w.c1=c; ok=true; } }
                    if (!ok && dy==2 && !fync.is_const()) { ChildRef c = gs(j, 1-b, target-2); if (c.node_id>=0) { w.kind="NCTRL_Y"; w.c1=c; ok=true; } }
                    if (!ok && dx==2 && !fxc.is_const() && !fxnc.is_const()) {
                        ChildRef c1 = gs(i, a, target-4), c2 = (c1.node_id>=0)?gs(i, 1-a, target-3):ChildRef{-1,{}};
                        if (c1.node_id>=0 && c2.node_id>=0) { w.kind="SPLIT_POL_X"; w.c1=c1; w.c2=c2; ok=true; }
                    }
                    if (!ok && dy==2 && !fyc.is_const() && !fync.is_const()) {
                        ChildRef c1 = gs(j, b, target-4), c2 = (c1.node_id>=0)?gs(j, 1-b, target-3):ChildRef{-1,{}};
                        if (c1.node_id>=0 && c2.node_id>=0) { w.kind="SPLIT_POL_Y"; w.c1=c1; w.c2=c2; ok=true; }
                    }
                    if (!ok) all_ok = false; else wits.push_back(std::move(w));
                }
            }
        }
        if (!all_ok) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }
        ProofNode pn; pn.key=key; pn.lb=target; pn.rule="FIRST_GATE"; pn.fg_cases=std::move(wits);
        return {add_node(std::move(pn)), std::move(perm)};
    }
};

string cl_json(const vector<uint64_t>& cls) {
    string s = "[";
    for (size_t i = 0; i < cls.size(); i++) {
        if (i) s += ","; s += "[";
        uint64_t c = cls[i]; bool f = true;
        while (c) { if (!f) s += ","; s += to_string(__builtin_ctzll(c)); c &= c - 1; f = false; }
        s += "]";
    }
    return s + "]";
}
string ch_json(int id, const vector<pair<int,int>>& perm) {
    if (perm.empty()) return to_string(id);
    string s = "[" + to_string(id) + ",{";
    for (size_t i = 0; i < perm.size(); i++) { if (i) s += ","; s += "\"" + to_string(perm[i].first) + "\":" + to_string(perm[i].second); }
    return s + "}]";
}

void write_cert(const string& path, const string& name, int target, const BaseEmitter& S, ChildRef root_ref) {
    vector<int> order; unordered_map<int, int> remap;
    function<int(int)> dfs = [&](int id) -> int {
        auto it = remap.find(id); if (it != remap.end()) return it->second;
        const auto& n = S.nodes[id];
        if (n.rule=="REDUCE_UNIT"||n.rule=="REDUCE_DUP"||n.rule=="PIN_1") dfs(n.ch0.node_id);
        else if (n.rule=="SPLIT_2") { dfs(n.ch0.node_id); dfs(n.ch1.node_id); }
        else if (n.rule=="F1_XESS_PAIR") { dfs(n.ch0.node_id); dfs(n.ch1.node_id); dfs(n.ch2.node_id); }
        else if (n.rule=="FIRST_GATE") {
            for (auto& w : n.fg_cases) { dfs(w.c1.node_id); if (w.kind=="SPLIT_POL_X"||w.kind=="SPLIT_POL_Y") dfs(w.c2.node_id); }
        }
        int nid = (int)order.size(); remap[id] = nid; order.push_back(id); return nid;
    };
    int new_root = dfs(root_ref.node_id);
    ofstream out(path);
    out << "{\"name\":\"" << name << "\",\"mode\":\"free_complement\",\"target\":" << target
        << ",\"root_id\":" << new_root << ",\"root_clauses\":" << cl_json(S.nodes[root_ref.node_id].key.clauses) << "}\n";
    for (int nid = 0; nid < (int)order.size(); nid++) {
        const auto& n = S.nodes[order[nid]];
        out << "{\"id\":" << nid << ",\"lb\":" << n.lb << ",\"rule\":\"" << n.rule << "\",\"clauses\":" << cl_json(n.key.clauses);
        if (n.rule=="REDUCE_UNIT") out << ",\"args\":{\"v\":" << n.v << ",\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        else if (n.rule=="REDUCE_DUP") out << ",\"args\":{\"u\":" << n.u << ",\"v\":" << n.v << ",\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        else if (n.rule=="PIN_1") out << ",\"args\":{\"v\":" << n.v << ",\"val\":" << n.val << ",\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        else if (n.rule=="SPLIT_2") out << ",\"args\":{\"v\":" << n.v << ",\"child0\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << ",\"child1\":" << ch_json(remap[n.ch1.node_id], n.ch1.perm) << "}";
        else if (n.rule=="F1_XESS_PAIR") {
            out << ",\"args\":{\"v1\":" << n.v1 << ",\"a1\":" << n.a1 << ",\"v2\":" << n.v2 << ",\"a2\":" << n.a2
                << ",\"n1\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm)
                << ",\"n2\":" << ch_json(remap[n.ch1.node_id], n.ch1.perm)
                << ",\"caa\":" << ch_json(remap[n.ch2.node_id], n.ch2.perm) << "}";
        } else if (n.rule=="FIRST_GATE") {
            out << ",\"args\":{\"cases\":[";
            for (size_t i=0;i<n.fg_cases.size();i++) {
                if (i) out << ",";
                const auto& w = n.fg_cases[i];
                out << "{\"x\":" << w.x << ",\"a\":" << w.a << ",\"y\":" << w.y << ",\"b\":" << w.b
                    << ",\"kind\":\"" << w.kind << "\",\"c1\":" << ch_json(remap[w.c1.node_id], w.c1.perm);
                if (w.kind=="SPLIT_POL_X"||w.kind=="SPLIT_POL_Y") out << ",\"c2\":" << ch_json(remap[w.c2.node_id], w.c2.perm);
                out << "}";
            }
            out << "]}";
        }
        out << "}\n";
    }
    cout << "EMITTED " << path << " (" << order.size() << " decls, target=" << target << ")\n";
}

CNF build_base(int k, bool omit_x0, bool p_tl, bool p_br, bool omit_xbr) {
    CNF f; f.clauses.assign(2 * k, 0); int id = 0;
    for (int i = 0; i < k; i++) { int r = id++; f.clauses[i] |= 1ULL << r; f.clauses[k + i] |= 1ULL << r; }
    for (int i = 0; i < k - 1; i++) { int t = id++; f.clauses[i] |= 1ULL << t; f.clauses[i + 1] |= 1ULL << t; }
    for (int i = 0; i < k - 1; i++) { int b = id++; f.clauses[k + i] |= 1ULL << b; f.clauses[k + i + 1] |= 1ULL << b; }
    for (int i = 0; i < 2 * k; i++) {
        if (omit_x0 && i == 0) continue;
        if (omit_xbr && i == 2 * k - 1) continue;
        int e = id++; f.clauses[i] |= 1ULL << e;
    }
    if (p_tl) { int e = id++, v = id++; f.clauses[0] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    if (p_br) { int e = id++, v = id++; f.clauses[2 * k - 1] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    f.normalize(); return f;
}

CNF build_q2_t10() {
    CNF f = build_base(2, true, true, false, false);
    uint64_t other = 0;
    for (size_t i = 0; i < f.clauses.size(); i++) if (i != 3) other |= f.clauses[i];
    uint64_t priv = f.clauses[3] & ~other;
    assert(__builtin_popcountll(priv) == 1);
    int xg = __builtin_ctzll(priv);
    return f.restrict_var(xg, 1);
}

int main(int argc, char** argv) {
    string dir = (argc > 1) ? string(argv[1]) + "/" : "./";
    for (auto [fn, nm, f, tgt] : vector<tuple<string,string,CNF,int>>{
        {"base_f2_9.jsonl",      "Base F_2 (2x2) FC >= 9",       build_base(2, false, false, false, false), 9},
        {"base_q2_11.jsonl",     "Base Q_2 FC >= 11",            build_base(2, true,  true,  false, false), 11},
        {"base_ddq2_13.jsonl",   "Base DDQ(2) FC >= 13",         build_base(2, true,  true,  true,  true),  13},
        {"base_q2_t10_9.jsonl",  "Base Q_2(1,0) FC >= 9",        build_q2_t10(),                            9},
    }) {
        BaseEmitter be;
        ChildRef r = be.prove(f, tgt);
        assert(r.node_id >= 0);
        write_cert(dir + fn, nm, tgt, be, r);
    }
    return 0;
}
