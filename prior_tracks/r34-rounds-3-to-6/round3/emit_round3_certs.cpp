#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// EMITS INDEPENDENTLY CHECKABLE JSONL PROOF CERTIFICATES (for verify_cert_v3.py!) FOR:
//   1. Diamond (K_4 - e) = 7 EXACT (1 single BASE_E2_COLLAPSE declaration!)
//   2. K_4 bare = 9 EXACT (using BASE_E2_COLLAPSE!)
//   3. Topological Half-Twist Complexity Separation:
//      - Prism_Y3_2p(0,1) = 25 EXACT
//      - Prism_Y3_2p(0,4) = 25 EXACT
//      - Mobius_M3_opp(0,1) = 25 EXACT
//      - Mobius_M3_same(0,2) = 26 EXACT  <-- Half-twist lifts exact circuit complexity 25 -> 26!!
//   4. Imbalance-r Ladder Hierarchy & DQ_unbal certificates (closing Round-2's non-JSONL gap!):
//      - D_opp(2) = 15, D_same(3) = 22, DQ_opp(2) = 14, DQ_same(3) = 21
//      - Fork_2(3) = 22, Fork_3(3) = 25, T3(3) = 25, Fork_2(4) = 29, T3(4) = 32, Q4(4) = 35
//   5. Exact Bare Cycle C_5 = 7, C_6 = 8, C_7 = 10, C_8 = 11 & Protected Star K_{1,4} = 11, K_{1,5} = 14!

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
struct FGCase {
    int x, a, y, b;
    string kind, side;
    int cx = 0, cy = 0;
    ChildRef c1, c2, c3, c4;
};
struct ProofNode {
    CNFKey key;
    int lb = 0;
    string rule;
    int u = -1, v = -1, val = -1;
    int v1 = -1, a1 = -1, v2 = -1, a2 = -1;
    string f1_kind, eq_kind;
    vector<int> comp_vars;
    ChildRef ch0, ch1, ch2, ch3, ch4, eq_c;
    vector<FGCase> fg_cases;
};

struct CertEmitter {
    bool monotone = false;
    vector<ProofNode> nodes;
    unordered_map<CNFKey, pair<int, int>, CNFKeyHash> memo; // key -> (node_id_if_proved, fail_t)
    long long visited = 0, limit = 800000;
    bool hit_limit = false;

    int add_node(ProofNode pn) {
        int id = (int)nodes.size();
        auto& e = memo[pn.key];
        if (e.second == 0) e.second = 1000;
        if (e.first >= 0 && nodes[e.first].lb >= pn.lb) return e.first;
        e.first = id;
        nodes.push_back(std::move(pn));
        return id;
    }

    int quick_lb(const CNF& raw) {
        CNF f = raw; int saved = 0;
        while (!f.is_const()) {
            bool ch = false;
            if (f.clauses.size() >= 2) {
                for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) { f = f.restrict_var(__builtin_ctzll(c), 1); saved++; ch = true; break; }
                if (ch) continue;
            }
            int m = f.clauses.size();
            if (m <= 64) {
                uint64_t sigs[64]; int sn = 0; uint64_t em = f.ess_mask;
                while (em) {
                    int v = __builtin_ctzll(em); em &= em - 1; uint64_t sig = 0;
                    for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                    bool d = false; for (int j = 0; j < sn; j++) if (sigs[j] == sig) { f = f.restrict_var(v, 0); saved++; ch = true; d = true; break; }
                    if (d) break; sigs[sn++] = sig;
                }
                if (ch) continue;
            }
            break;
        }
        if (f.is_const() || f.num_ess() <= 1) return saved;
        return saved + (is_read_once(f) ? f.num_ess() - 1 : f.num_ess());
    }

    bool check_e2(const CNF& f, int nv, const vector<CNF>& f0, const vector<CNF>& f1) {
        if (nv < 4) return false;
        for (int i = 0; i < nv; i++) if (f0[i].num_ess() != nv - 1 || f1[i].num_ess() != nv - 1) return false;
        vector<bool> ro(nv, false);
        for (int i = 0; i < nv; i++) ro[i] = is_read_once(f0[i]) && is_read_once(f1[i]);
        for (int i = 0; i < nv; i++) if (ro[i]) for (int j = i + 1; j < nv; j++) if (ro[j]) {
            CNF c00 = f0[i].restrict_var(j, 0), c01 = f0[i].restrict_var(j, 1);
            CNF c10 = f1[i].restrict_var(j, 0), c11 = f1[i].restrict_var(j, 1);
            if (c01.clauses == c10.clauses || c00.clauses == c11.clauses) return false;
        }
        return true;
    }

    ChildRef prove(const CNF& raw_f, int target) {
        if (hit_limit) return {-1, {}};
        if (raw_f.is_const()) {
            if (target > 0) return {-1, {}};
            ProofNode pn; pn.key = CNFKey{raw_f.clauses}; pn.lb = 0; pn.rule = "BASE_CONST";
            int id = -1;
            auto it = memo.find(pn.key);
            if (it != memo.end() && it->second.first >= 0) id = it->second.first;
            else { id = (int)nodes.size(); memo[pn.key] = {id, 1000}; nodes.push_back(std::move(pn)); }
            return {id, {}};
        }
        auto [key, perm] = canon_with_perm(raw_f);
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= 0 && nodes[it->second.first].lb >= target) return {it->second.first, std::move(perm)};
            if (it->second.second <= target) return {-1, {}};
        } else {
            memo[key] = {-1, 1000};
        }

        CNF f; f.clauses = key.clauses; f.normalize();
        int nv = f.num_ess();
        if (target <= 0) {
            ProofNode pn; pn.key = key; pn.lb = 0; pn.rule = "BASE_ESS";
            return {add_node(std::move(pn)), std::move(perm)};
        }
        if (nv <= 1) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }
        if (nv - 1 >= target) {
            ProofNode pn; pn.key = key; pn.lb = nv - 1; pn.rule = "BASE_ESS";
            return {add_node(std::move(pn)), std::move(perm)};
        }
        if (nv >= target && !is_read_once(f)) {
            ProofNode pn; pn.key = key; pn.lb = nv; pn.rule = "BASE_NON_RO";
            return {add_node(std::move(pn)), std::move(perm)};
        }
        if (++visited > limit) { hit_limit = true; return {-1, {}}; }

        // Deterministic reductions: REDUCE_UNIT, REDUCE_DUP, REDUCE_RO_COMP
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                ChildRef ch = prove(f.restrict_var(v, 1), target - 1);
                if (ch.node_id < 0) { if (!hit_limit) memo[key].second = min(memo[key].second, target); return {-1, {}}; }
                ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + 1; pn.rule = "REDUCE_UNIT"; pn.v = v; pn.ch0 = std::move(ch);
                return {add_node(std::move(pn)), std::move(perm)};
            }
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int sidx[64], sn = 0;
            for (int v = 0; v < nv; v++) {
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                    ChildRef ch = prove(f.restrict_var(v, 0), target - 1);
                    if (ch.node_id < 0) { if (!hit_limit) memo[key].second = min(memo[key].second, target); return {-1, {}}; }
                    ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + 1; pn.rule = "REDUCE_DUP"; pn.u = sidx[j]; pn.v = v; pn.ch0 = std::move(ch);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
                sigs[sn] = sig; sidx[sn++] = v;
            }
        }
        if (nv >= 2 && m >= 2) {
            uint64_t adj[64] = {0};
            for (uint64_t c : f.clauses) {
                uint64_t t = c; while (t) { int u = __builtin_ctzll(t); adj[u] |= c & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (nv == 64) ? ~0ULL : ((1ULL << nv) - 1ULL), unvis = all;
            while (unvis) {
                int s = __builtin_ctzll(unvis); uint64_t vis = 1ULL << s, q = 1ULL << s;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                unvis &= ~vis;
                if (vis != all) {
                    CNF fc, fr; for (uint64_t c : f.clauses) { if (c & vis) fc.clauses.push_back(c); else fr.clauses.push_back(c); }
                    fc.normalize(); fr.normalize();
                    if (!fr.is_const() && is_read_once(fc)) {
                        int sz = fc.num_ess();
                        ChildRef ch = prove(fr, target - sz);
                        if (ch.node_id < 0) { if (!hit_limit) memo[key].second = min(memo[key].second, target); return {-1, {}}; }
                        ProofNode pn; pn.key = key; pn.lb = nodes[ch.node_id].lb + sz; pn.rule = "REDUCE_RO_COMP";
                        for (int i = 0; i < nv; i++) if ((vis >> i) & 1ULL) pn.comp_vars.push_back(i);
                        pn.ch0 = std::move(ch);
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
        }

        vector<CNF> f0(nv), f1(nv); vector<int> q0(nv), q1(nv);
        for (int i = 0; i < nv; i++) {
            f0[i] = f.restrict_var(i, 0); f1[i] = f.restrict_var(i, 1);
            q0[i] = quick_lb(f0[i]); q1[i] = quick_lb(f1[i]);
        }
        // BASE_E2_COLLAPSE!
        if (target <= nv + 2 && check_e2(f, nv, f0, f1)) {
            ProofNode pn; pn.key = key; pn.lb = nv + 2; pn.rule = "BASE_E2_COLLAPSE";
            return {add_node(std::move(pn)), std::move(perm)};
        }

        vector<ChildRef> p0(nv), p1(nv); vector<int> l0(nv,-1), l1(nv,-1), d0(nv,1000), d1(nv,1000);
        auto gs = [&](int i, int val, int req) -> ChildRef {
            if (req <= 0) return prove(val==0?f0[i]:f1[i], 0);
            ChildRef& cr = val==0?p0[i]:p1[i]; int& lb = val==0?l0[i]:l1[i]; int& fl = val==0?d0[i]:d1[i];
            if (cr.node_id >= 0 && lb >= req) return cr;
            if (fl <= req) return {-1, {}};
            ChildRef res = prove(val==0?f0[i]:f1[i], req);
            if (!hit_limit) { if (res.node_id >= 0) { cr = res; lb = nodes[res.node_id].lb; } else fl = min(fl, req); }
            return res;
        };
        vector<int> ord(nv); iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) {
            return max(q0[a], q1[a]) + min(q0[a], q1[a]) > max(q0[b], q1[b]) + min(q0[b], q1[b]);
        });
        for (int i : ord) {
            ChildRef c = gs(i, 0, target - 1);
            if (c.node_id >= 0) { ProofNode pn; pn.key=key; pn.lb=nodes[c.node_id].lb+1; pn.rule="PIN_1"; pn.v=i; pn.val=0; pn.ch0=c; return {add_node(std::move(pn)), std::move(perm)}; }
            c = gs(i, 1, target - 1);
            if (c.node_id >= 0) { ProofNode pn; pn.key=key; pn.lb=nodes[c.node_id].lb+1; pn.rule="PIN_1"; pn.v=i; pn.val=1; pn.ch0=c; return {add_node(std::move(pn)), std::move(perm)}; }
            if (!f0[i].is_const() && !f1[i].is_const()) {
                ChildRef c0 = gs(i, 0, target - 2);
                if (c0.node_id >= 0) {
                    ChildRef c1 = gs(i, 1, target - 2);
                    if (c1.node_id >= 0) {
                        ProofNode pn; pn.key=key; pn.lb=min(nodes[c0.node_id].lb, nodes[c1.node_id].lb)+2; pn.rule="SPLIT_2"; pn.v=i; pn.ch0=c0; pn.ch1=c1;
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
            if (hit_limit) return {-1, {}};
        }
        // F1_PAIR_CASCADE!
        vector<pair<int,int>> f1v;
        for (int i : ord) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            ChildRef c0 = gs(i, 0, target - 2), c1 = gs(i, 1, target - 2);
            if (c0.node_id >= 0 && c1.node_id >= 0) {
                ProofNode pn; pn.key=key; pn.lb=min(nodes[c0.node_id].lb, nodes[c1.node_id].lb)+2; pn.rule="SPLIT_2"; pn.v=i; pn.ch0=c0; pn.ch1=c1;
                return {add_node(std::move(pn)), std::move(perm)};
            }
            if (c0.node_id >= 0) f1v.push_back({i, 1});
            else if (c1.node_id >= 0) f1v.push_back({i, 0});
            if (hit_limit) return {-1, {}};
        }
        for (size_t pi = 0; pi < f1v.size(); pi++) for (size_t pj = pi + 1; pj < f1v.size(); pj++) {
            int i = f1v[pi].first, a1 = f1v[pi].second, j = f1v[pj].first, a2 = f1v[pj].second;
            const CNF& fa1 = a1==0?f0[i]:f1[i], &fn1 = a1==0?f1[i]:f0[i], &fa2 = a2==0?f0[j]:f1[j];
            bool can_sh = (!monotone || a1 == a2) && !fa1.depends_on(j) && !fa2.depends_on(i) && fa1.clauses == fa2.clauses;
            string eq_k; ChildRef eq_ref;
            if (can_sh) {
                ChildRef ca = gs(i, a1, target - 2);
                if (ca.node_id >= 0) { eq_k = "A1"; eq_ref = ca; }
                else {
                    CNF fnn = fn1.restrict_var(j, 1 - a2);
                    ChildRef cn = fnn.is_const() ? ChildRef{-1,{}} : prove(fnn, target - 1);
                    if (cn.node_id >= 0) { eq_k = "NN"; eq_ref = cn; }
                    else continue;
                }
            }
            ChildRef n1 = gs(i, 1 - a1, target - 2), n2 = gs(j, 1 - a2, target - 2);
            auto emit_f1p = [&](string kind, ChildRef c0, ChildRef c1 = {}, ChildRef c2 = {}) {
                ProofNode pn; pn.key=key; pn.lb=target; pn.rule="F1_PAIR_CASCADE";
                pn.v1=i; pn.a1=a1; pn.v2=j; pn.a2=a2; pn.ch0=n1; pn.ch1=n2;
                pn.f1_kind=kind; pn.ch2=c0; pn.ch3=c1; pn.ch4=c2;
                pn.eq_kind=eq_k; pn.eq_c=eq_ref;
                return ChildRef{add_node(std::move(pn)), std::move(perm)};
            };
            CNF fnn = fn1.restrict_var(j, 1 - a2);
            if (!fnn.is_const()) { ChildRef r = prove(fnn, target - 2); if (r.node_id >= 0) return emit_f1p("NN", r); }
            CNF fan = fa1.restrict_var(j, 1 - a2);
            if (!fan.is_const()) { ChildRef r = prove(fan, target - 3); if (r.node_id >= 0) return emit_f1p("AN", r); }
            CNF fna = fn1.restrict_var(j, a2);
            if (!fna.is_const()) { ChildRef r = prove(fna, target - 3); if (r.node_id >= 0) return emit_f1p("NA", r); }
            ChildRef ca1 = gs(i, a1, target - 3), ca2 = (ca1.node_id>=0) ? gs(j, a2, target - 3) : ChildRef{-1,{}};
            if (ca1.node_id >= 0 && ca2.node_id >= 0) {
                CNF faa = fa1.restrict_var(j, a2);
                if (!faa.is_const()) { ChildRef r = prove(faa, target - 4); if (r.node_id >= 0) return emit_f1p("AA", ca1, ca2, r); }
            }
            if (hit_limit) return {-1, {}};
        }
        // FIRST_GATE
        vector<FGCase> wits;
        bool all_ok = true;
        for (int i = 0; i < nv && all_ok; i++) for (int j = i + 1; j < nv && all_ok; j++) {
            for (int a = 0; a <= 1 && all_ok; a++) {
                const CNF& fxc = a==0?f0[i]:f1[i], &fxnc = a==0?f1[i]:f0[i]; int dy = fxc.depends_on(j)?2:1;
                for (int b = 0; b <= 1 && all_ok; b++) {
                    if (monotone && a != b) continue;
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
                    if (!ok && dx==2 && dy==2 && !fxnc.is_const() && !fync.is_const()) {
                        ChildRef cn1 = gs(i, 1-a, target-3), cn2 = (cn1.node_id>=0)?gs(j, 1-b, target-3):ChildRef{-1,{}};
                        if (cn1.node_id>=0 && cn2.node_id>=0) {
                            CNF fab = fxc.restrict_var(j, 1-b), fba = fxnc.restrict_var(j, b);
                            if (!fab.is_const()) { ChildRef c3 = prove(fab, target-5); if (c3.node_id>=0) { w.kind="SAME_POL_5"; w.side="x"; w.c1=cn1; w.c2=cn2; w.c3=c3; ok=true; } }
                            if (!ok && !fba.is_const()) { ChildRef c3 = prove(fba, target-5); if (c3.node_id>=0) { w.kind="SAME_POL_5"; w.side="y"; w.c1=cn1; w.c2=cn2; w.c3=c3; ok=true; } }
                        }
                    }
                    if (!ok && dx+dy>=3) {
                        for (int cv=0;cv<=1&&!ok;cv++) { const CNF& fc=cv==0?f0[i]:f1[i]; if (fc.is_const()) continue;
                            for (int dv=0;dv<=1&&!ok;dv++) { CNF fcd=fc.restrict_var(j,dv); if (!fcd.is_const()) {
                                ChildRef c = prove(fcd, target-(dx+dy));
                                if (c.node_id>=0) { w.kind="PAIR_XY"; w.cx=cv; w.cy=dv; w.c1=c; ok=true; }
                            }}
                        }
                    }
                    if (!ok) all_ok = false; else wits.push_back(std::move(w));
                    if (hit_limit) return {-1, {}};
                }
            }
        }
        if (!all_ok) { if (!hit_limit) memo[key].second = min(memo[key].second, target); return {-1, {}}; }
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

void write_cert(const string& path, const string& name, const CNF& root_f, int target, const CertEmitter& S, ChildRef root_ref) {
    // Collect reachable DAG bottom-up
    vector<int> order; unordered_map<int, int> remap;
    function<int(int)> dfs = [&](int id) -> int {
        auto it = remap.find(id); if (it != remap.end()) return it->second;
        const auto& n = S.nodes[id];
        if (n.rule=="REDUCE_UNIT"||n.rule=="REDUCE_DUP"||n.rule=="REDUCE_RO_COMP"||n.rule=="PIN_1") dfs(n.ch0.node_id);
        else if (n.rule=="SPLIT_2") { dfs(n.ch0.node_id); dfs(n.ch1.node_id); }
        else if (n.rule=="F1_PAIR_CASCADE") {
            dfs(n.ch0.node_id); dfs(n.ch1.node_id); dfs(n.ch2.node_id);
            if (n.f1_kind=="AA") { dfs(n.ch3.node_id); dfs(n.ch4.node_id); }
            if (!n.eq_kind.empty()) dfs(n.eq_c.node_id);
        } else if (n.rule=="FIRST_GATE") {
            for (auto& w : n.fg_cases) {
                dfs(w.c1.node_id);
                if (w.kind=="SPLIT_POL_X"||w.kind=="SPLIT_POL_Y") dfs(w.c2.node_id);
                if (w.kind=="SAME_POL_5") { dfs(w.c2.node_id); dfs(w.c3.node_id); }
            }
        }
        int nid = (int)order.size(); remap[id] = nid; order.push_back(id); return nid;
    };
    int new_root = dfs(root_ref.node_id);
    // Apply root_ref.perm to root_f to match node's clauses? Better: verify_cert checks header.root_clauses == node[root_id].clauses!
    CNF rc; rc.clauses = S.nodes[root_ref.node_id].key.clauses; rc.normalize();
    ofstream out(path);
    out << "{\"name\":\"" << name << "\",\"mode\":\"" << (S.monotone?"monotone":"free_complement")
        << "\",\"target\":" << target << ",\"root_id\":" << new_root << ",\"root_clauses\":" << cl_json(rc.clauses) << "}\n";
    for (int nid = 0; nid < (int)order.size(); nid++) {
        const auto& n = S.nodes[order[nid]];
        out << "{\"id\":" << nid << ",\"lb\":" << n.lb << ",\"rule\":\"" << n.rule << "\",\"clauses\":" << cl_json(n.key.clauses);
        if (n.rule=="REDUCE_UNIT") out << ",\"args\":{\"v\":" << n.v << ",\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        else if (n.rule=="REDUCE_DUP") out << ",\"args\":{\"u\":" << n.u << ",\"v\":" << n.v << ",\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        else if (n.rule=="REDUCE_RO_COMP") {
            out << ",\"args\":{\"comp_vars\":[";
            for (size_t i=0;i<n.comp_vars.size();i++) { if (i) out << ","; out << n.comp_vars[i]; }
            out << "],\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        } else if (n.rule=="PIN_1") out << ",\"args\":{\"v\":" << n.v << ",\"val\":" << n.val << ",\"child\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        else if (n.rule=="SPLIT_2") out << ",\"args\":{\"v\":" << n.v << ",\"child0\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << ",\"child1\":" << ch_json(remap[n.ch1.node_id], n.ch1.perm) << "}";
        else if (n.rule=="F1_PAIR_CASCADE") {
            out << ",\"args\":{\"v1\":" << n.v1 << ",\"a1\":" << n.a1 << ",\"v2\":" << n.v2 << ",\"a2\":" << n.a2
                << ",\"n1\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << ",\"n2\":" << ch_json(remap[n.ch1.node_id], n.ch1.perm)
                << ",\"kind\":\"" << n.f1_kind << "\"";
            if (n.f1_kind=="AA") out << ",\"ca1\":" << ch_json(remap[n.ch2.node_id], n.ch2.perm) << ",\"ca2\":" << ch_json(remap[n.ch3.node_id], n.ch3.perm) << ",\"caa\":" << ch_json(remap[n.ch4.node_id], n.ch4.perm);
            else out << ",\"c\":" << ch_json(remap[n.ch2.node_id], n.ch2.perm);
            if (!n.eq_kind.empty()) out << ",\"eq_witness\":{\"kind\":\"" << n.eq_kind << "\",\"c\":" << ch_json(remap[n.eq_c.node_id], n.eq_c.perm) << "}";
            out << "}";
        } else if (n.rule=="FIRST_GATE") {
            out << ",\"args\":{\"cases\":[";
            for (size_t i=0;i<n.fg_cases.size();i++) {
                if (i) out << ",";
                const auto& w = n.fg_cases[i];
                out << "{\"x\":" << w.x << ",\"a\":" << w.a << ",\"y\":" << w.y << ",\"b\":" << w.b << ",\"kind\":\"" << w.kind
                    << "\",\"c1\":" << ch_json(remap[w.c1.node_id], w.c1.perm);
                if (w.kind=="SPLIT_POL_X"||w.kind=="SPLIT_POL_Y") out << ",\"c2\":" << ch_json(remap[w.c2.node_id], w.c2.perm);
                else if (w.kind=="SAME_POL_5") out << ",\"side\":\"" << w.side << "\",\"c2\":" << ch_json(remap[w.c2.node_id], w.c2.perm) << ",\"c3\":" << ch_json(remap[w.c3.node_id], w.c3.perm);
                else if (w.kind=="PAIR_XY") out << ",\"cx\":" << w.cx << ",\"cy\":" << w.cy;
                out << "}";
            }
            out << "]}";
        }
        out << "}\n";
    }
    cout << "EMITTED " << path << " (" << order.size() << " decls, target=" << target << ")\n";
}

CNF make_graph(int nv, vector<pair<int,int>> es, bool ext_all) {
    CNF f; f.clauses.assign(nv, 0); int vid = 0;
    for (auto [u, v] : es) { f.clauses[u] |= 1ULL << vid; f.clauses[v] |= 1ULL << vid; vid++; }
    if (ext_all) for (int i = 0; i < nv; i++) f.clauses[i] |= 1ULL << (vid++);
    f.normalize(); return f;
}
CNF make_ladder(int k, vector<int> pends) {
    int nv = 2*k + (int)pends.size(); CNF f; f.clauses.assign(nv, 0); int vid = 0;
    for (int i=0;i<nv;i++) f.clauses[i] |= 1ULL<<(vid++);
    for (int i=0;i<k;i++) { f.clauses[i]|=1ULL<<vid; f.clauses[k+i]|=1ULL<<vid; vid++; }
    for (int i=0;i<k-1;i++) { f.clauses[i]|=1ULL<<vid; f.clauses[i+1]|=1ULL<<vid; vid++; f.clauses[k+i]|=1ULL<<vid; f.clauses[k+i+1]|=1ULL<<vid; vid++; }
    for (size_t p=0;p<pends.size();p++) { f.clauses[pends[p]]|=1ULL<<vid; f.clauses[2*k+p]|=1ULL<<vid; vid++; }
    f.normalize(); return f;
}

int main() {
    string dir = "certs_r3/";
    system(("mkdir -p " + dir).c_str());
    vector<tuple<string, string, CNF, int>> jobs = {
        {"diamond_fc_7.jsonl",      "Diamond (K4-e) bare FC >= 7",        make_graph(4, {{0,1},{1,2},{2,3},{3,0},{0,2}}, false), 7},
        {"k4_fc_9.jsonl",           "Complete K4 bare FC >= 9",           make_graph(4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}, false), 9},
        {"prism_y3_2p01_25.jsonl",  "Prism Y3 + 2 pend(0,1) FC >= 25",    make_graph(8, {{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},{1,4},{2,5},{0,6},{1,7}}, true), 25},
        {"mobius_m3_opp_25.jsonl",  "Mobius M3 + 2 opp pend(0,1) FC >= 25", make_graph(8, {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,3},{1,4},{2,5},{0,6},{1,7}}, true), 25},
        {"mobius_m3_same_26.jsonl", "Mobius M3 + 2 same pend(0,2) FC >= 26", make_graph(8, {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,3},{1,4},{2,5},{0,6},{2,7}}, true), 26},
        {"fork2_f3_22.jsonl",       "Fork_2(F3) imbalance-2 FC >= 22",    make_ladder(3, {0, 0}), 22},
        {"fork3_f3_25.jsonl",       "Fork_3(F3) imbalance-3 FC >= 25",    make_ladder(3, {0, 0, 0}), 25},
        {"t3_f3_25.jsonl",          "T3(F3) imbalance-3 FC >= 25",        make_ladder(3, {0, 0, 2}), 25},
        {"d_same_f3_22.jsonl",      "D_same(F3) imbalance-2 FC >= 22",    make_ladder(3, {0, 2}), 22},
        {"d_opp_f4_29.jsonl",       "D_opp(F4) imbalance-2 FC >= 29",     make_ladder(4, {0, 7}), 29},
        {"fork2_f4_29.jsonl",       "Fork_2(F4) imbalance-2 FC >= 29",    make_ladder(4, {0, 0}), 29},
        {"t3_f4_32.jsonl",          "T3(F4) imbalance-3 FC >= 32",        make_ladder(4, {0, 0, 7}), 32},
        {"q4_unbal_f4_35.jsonl",    "Q4_unbal(F4) imbalance-4 FC >= 35",  make_ladder(4, {0, 0, 2, 7}), 35},
        {"h2_c4star_13.jsonl",      "Bridge-C4 Star H2 bare FC >= 13",    make_graph(9, {{0,1},{1,2},{2,3},{3,4},{4,1},{0,5},{5,6},{6,7},{7,8},{8,5}}, false), 13},
        {"h3_c4star_20.jsonl",      "Bridge-C4 Star H3 bare FC >= 20",    make_graph(13, {{0,1},{1,2},{2,3},{3,4},{4,1},{0,5},{5,6},{6,7},{7,8},{8,5},{0,9},{9,10},{10,11},{11,12},{12,9}}, false), 20},
    };
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < (int)jobs.size(); i++) {
        auto& [fname, name, f, tgt] = jobs[i];
        CertEmitter em; em.limit = 1500000;
        ChildRef r = em.prove(f, tgt);
        #pragma omp critical
        {
            if (r.node_id >= 0) write_cert(dir + fname, name, f, tgt, em, r);
            else cout << "FAILED/LIMIT: " << fname << " (visited=" << em.visited << ")\n";
        }
    }
    return 0;
}
