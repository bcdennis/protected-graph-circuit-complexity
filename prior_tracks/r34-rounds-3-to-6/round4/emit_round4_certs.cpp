#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// EMITS INDEPENDENTLY CHECKABLE v4 JSONL PROOF CERTIFICATES (for verify_cert_v4.py!) FOR:
//   1. R34 Ladder Chain up to DQ_opp(4) = 28 (which via Universal Thm 1 certifies Q_5=32, P_5=33, F_6=37!):
//      F_2=9, Q_2=11, DQ_opp(2)=14, Q_3=18, DQ_same(3)=21, Q_4=25, DQ_opp(4)=28
//   2. 14 Exact Protected Infinite-Family Benchmarks:
//      Books B_1..B_4^{+ext} (7, 11, 16, 21)
//      Windmills Wd(3,1..3)^{+ext} (7, 14, 21)
//      Complete Bipartite K_{2,2..5}^{+ext} (9, 14, 19, 24)
//      Wheels W_3..W_5^{+ext} (13, 18, 22)
//   3. Atomic F1_SEMANTIC_CASCADE (r=3,4) Star-Tail & Double-Star Certificates:
//      Double-Star S_{3,3}^{+ext} = 19, C_3 + K_{1,3}^{tail} = 18, C_3 + K_{1,4}^{tail} = 21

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

bool has_jnc(const CNF& f, int vi, int ai, int vj) {
    uint64_t bi = 1ULL << vi, bj = 1ULL << vj;
    if (ai == 1) {
        for (uint64_t c : f.clauses) if ((c & bi) && (c & bj)) return true;
        return false;
    }
    for (uint64_t ci : f.clauses) {
        if (!(ci & bi) || (ci & bj)) continue;
        uint64_t ri = ci & ~bi;
        for (uint64_t cj : f.clauses) {
            if (!(cj & bj) || (cj & bi)) continue;
            uint64_t u = ri | (cj & ~bj);
            bool covered = false;
            for (uint64_t c : f.clauses) if ((c & u) == c) { covered = true; break; }
            if (!covered) return true;
        }
    }
    return false;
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
    vector<pair<int,int>> sem_vars;
    vector<ChildRef> sem_nchildren;
    ChildRef ch0, ch1, ch2, ch3, ch4, eq_c;
    vector<FGCase> fg_cases;
};

struct StarTailInfo {
    int c1 = -1, c2 = -1, xv1 = -1, xv2 = -1, e0 = -1;
    vector<pair<int,int>> leaves; // (x_u, e_i)
    CNF base_g;
};

bool find_star_tail(const CNF& f, StarTailInfo& out) {
    int nc = (int)f.clauses.size();
    if (nc < 3) return false;
    int freq[64] = {0}, owner1[64], owner2[64];
    for (int i = 0; i < 64; i++) owner1[i] = owner2[i] = -1;
    for (int ci = 0; ci < nc; ci++) {
        uint64_t m = f.clauses[ci];
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            if (freq[v] == 0) owner1[v] = ci; else if (freq[v] == 1) owner2[v] = ci;
            freq[v]++;
        }
    }
    for (int c1 = 0; c1 < nc; c1++) {
        uint64_t cm = f.clauses[c1];
        if (__builtin_popcountll(cm) < 3) continue;
        int xv1 = -1, e0 = -1, c2 = -1;
        vector<int> leaf_clauses;
        vector<pair<int,int>> leaves;
        uint64_t t = cm; bool bad = false;
        while (t) {
            int v = __builtin_ctzll(t); t &= t - 1;
            if (freq[v] == 1) { if (xv1 == -1) xv1 = v; else { bad = true; break; } }
            else if (freq[v] == 2) {
                int other = (owner1[v] == c1) ? owner2[v] : owner1[v];
                uint64_t om = f.clauses[other];
                bool is_leaf = false;
                if (__builtin_popcountll(om) == 2) {
                    int u = __builtin_ctzll(om & ~(1ULL << v));
                    if (freq[u] == 1) { is_leaf = true; leaf_clauses.push_back(other); leaves.push_back({u, v}); }
                }
                if (!is_leaf) { if (e0 == -1) { e0 = v; c2 = other; } else { bad = true; break; } }
            } else { bad = true; break; }
        }
        if (bad || xv1 == -1 || e0 == -1 || leaves.empty()) continue;
        int xv2 = -1;
        uint64_t t2 = f.clauses[c2] & ~(1ULL << e0);
        while (t2) { int v = __builtin_ctzll(t2); t2 &= t2 - 1; if (freq[v] == 1) { xv2 = v; break; } }
        if (xv2 == -1) continue;
        vector<bool> drop(nc, false); drop[c1] = true; for (int lc : leaf_clauses) drop[lc] = true;
        CNF ng;
        for (int ci = 0; ci < nc; ci++) {
            if (drop[ci]) continue;
            ng.clauses.push_back(ci == c2 ? (f.clauses[ci] & ~(1ULL << e0)) : f.clauses[ci]);
        }
        ng.normalize();
        if (ng.is_const()) continue;
        out.c1 = c1; out.c2 = c2; out.xv1 = xv1; out.xv2 = xv2; out.e0 = e0;
        out.leaves = std::move(leaves); out.base_g = std::move(ng);
        return true;
    }
    return false;
}

struct CertEmitter {
    bool monotone = false;
    vector<ProofNode> nodes;
    unordered_map<CNFKey, pair<int, int>, CNFKeyHash> memo;
    long long visited = 0, limit = 1500000;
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
            int m = (int)f.clauses.size();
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

    // 100% SOUND exact E=2 Formula-Collapse check for ALL n >= 4 (ZERO shortcuts!)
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

    // Construct atomic v4 proof of H_k(G) >= base_lb + 3k + 1 given an already-proved node for G!
    // Works strictly on canonical CNFs so every child permutation matches verify_cert_v4.py identically.
    ChildRef emit_Hm_atomic(const CNF& hm_raw, const vector<pair<int,int>>& raw_leaves, int base_lb) {
        int m = (int)raw_leaves.size();
        int tgt = base_lb + 3 * m + 1;
        auto [key, perm] = canon_with_perm(hm_raw);
        auto it = memo.find(key);
        if (it != memo.end() && it->second.first >= 0 && nodes[it->second.first].lb >= tgt) {
            return {it->second.first, std::move(perm)};
        }
        int raw2c[64]; fill(raw2c, raw2c + 64, -1);
        for (auto [rv, cv] : perm) raw2c[rv] = cv;
        CNF f; f.clauses = key.clauses; f.normalize();
        vector<pair<int,int>> leaves;
        for (auto [xu, ei] : raw_leaves) leaves.push_back({raw2c[xu], raw2c[ei]});

        if (m == 1) {
            int xu_c = leaves[0].first, ei_c = leaves[0].second;
            ChildRef ch0 = prove(f.restrict_var(xu_c, 0), base_lb + 2);
            if (ch0.node_id < 0) return {-1, {}};
            CNF sub1 = f.restrict_var(xu_c, 1);
            auto [k1, p1] = canon_with_perm(sub1);
            int r2c1[64]; fill(r2c1, r2c1 + 64, -1);
            for (auto [rv, cv] : p1) r2c1[rv] = cv;
            CNF f1; f1.clauses = k1.clauses; f1.normalize();
            int ei1 = r2c1[ei_c];
            ChildRef c1_in = prove(f1.restrict_var(ei1, 1), base_lb + 1);
            if (c1_in.node_id < 0) return {-1, {}};
            ProofNode pn1; pn1.key = k1; pn1.lb = nodes[c1_in.node_id].lb + 1;
            pn1.rule = "PIN_1"; pn1.v = ei1; pn1.val = 1; pn1.ch0 = std::move(c1_in);
            int id1 = add_node(std::move(pn1));
            ChildRef ch1 = {id1, std::move(p1)};
            ProofNode pn; pn.key = key; pn.lb = min(nodes[ch0.node_id].lb, nodes[ch1.node_id].lb) + 2;
            pn.rule = "SPLIT_2"; pn.v = xu_c; pn.ch0 = std::move(ch0); pn.ch1 = std::move(ch1);
            return {add_node(std::move(pn)), std::move(perm)};
        }

        // m >= 2: F1_SEMANTIC_CASCADE on all m leaves (x_{u_i}, 0)!
        vector<pair<int,int>> svars;
        vector<ChildRef> nch;
        for (int idx = 0; idx < m; idx++) {
            int xu_c = leaves[idx].first, ei_c = leaves[idx].second;
            svars.push_back({xu_c, 0});
            CNF sub_nc = f.restrict_var(xu_c, 1);
            auto [knc, pnc] = canon_with_perm(sub_nc);
            int r2c_nc[64]; fill(r2c_nc, r2c_nc + 64, -1);
            for (auto [rv, cv] : pnc) r2c_nc[rv] = cv;
            CNF fnc; fnc.clauses = knc.clauses; fnc.normalize();
            int ei_nc = r2c_nc[ei_c];
            vector<pair<int,int>> rem_leaves;
            for (int j = 0; j < m; j++) if (j != idx) rem_leaves.push_back({r2c_nc[leaves[j].first], r2c_nc[leaves[j].second]});
            ChildRef pin_ch = emit_Hm_atomic(fnc.restrict_var(ei_nc, 0), rem_leaves, base_lb);
            if (pin_ch.node_id < 0) return {-1, {}};
            ProofNode pn_nc; pn_nc.key = knc; pn_nc.lb = nodes[pin_ch.node_id].lb + 1;
            pn_nc.rule = "PIN_1"; pn_nc.v = ei_nc; pn_nc.val = 0; pn_nc.ch0 = std::move(pin_ch);
            int nc_id = add_node(std::move(pn_nc));
            nch.push_back({nc_id, std::move(pnc)});
        }
        CNF fall = f;
        for (auto [vc, ac] : svars) fall = fall.restrict_var(vc, ac);
        ChildRef call_ref = prove(fall, base_lb + m + 1);
        if (call_ref.node_id < 0) return {-1, {}};
        ProofNode pn; pn.key = key; pn.lb = tgt; pn.rule = "F1_SEMANTIC_CASCADE";
        pn.sem_vars = std::move(svars); pn.sem_nchildren = std::move(nch); pn.ch0 = std::move(call_ref);
        return {add_node(std::move(pn)), std::move(perm)};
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

        // 1. Deterministic reductions: REDUCE_UNIT, REDUCE_DUP, REDUCE_RO_COMP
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

        // 1b. Atomic Universal Star-Tail Expansion (emits pure PIN_1 + SPLIT_2 / F1_SEMANTIC_CASCADE!)
        StarTailInfo st;
        if (find_star_tail(f, st)) {
            int k_leaves = (int)st.leaves.size();
            int base_need = target - (3 * k_leaves + 2);
            ChildRef bg = prove(st.base_g, base_need);
            if (bg.node_id >= 0) {
                int base_lb = nodes[bg.node_id].lb;
                CNF hm = f.restrict_var(st.xv1, 0);
                ChildRef hm_ref = emit_Hm_atomic(hm, st.leaves, base_lb);
                if (hm_ref.node_id >= 0) {
                    ProofNode pn; pn.key = key; pn.lb = nodes[hm_ref.node_id].lb + 1;
                    pn.rule = "PIN_1"; pn.v = st.xv1; pn.val = 0; pn.ch0 = std::move(hm_ref);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
            }
            if (hit_limit) return {-1, {}};
        }

        vector<CNF> f0(nv), f1(nv); vector<int> q0(nv), q1(nv);
        for (int i = 0; i < nv; i++) {
            f0[i] = f.restrict_var(i, 0); f1[i] = f.restrict_var(i, 1);
            q0[i] = quick_lb(f0[i]); q1[i] = quick_lb(f1[i]);
        }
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

        // F1_XESS_PAIR & F1_PAIR_CASCADE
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
            ChildRef n1 = gs(i, 1 - a1, target - 2), n2 = gs(j, 1 - a2, target - 2);
            // Round-4 F1_XESS_PAIR (cross-essentiality pair!)
            if (fa1.depends_on(j) && fa2.depends_on(i)) {
                CNF faa = fa1.restrict_var(j, a2);
                if (!faa.is_const()) {
                    ChildRef r = prove(faa, target - 4);
                    if (r.node_id >= 0) {
                        ProofNode pn; pn.key=key; pn.lb=target; pn.rule="F1_XESS_PAIR";
                        pn.v1=i; pn.a1=a1; pn.v2=j; pn.a2=a2; pn.ch0=n1; pn.ch1=n2; pn.ch2=r;
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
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
            if (!(fa1.depends_on(j) && fa2.depends_on(i))) {
                ChildRef ca1 = gs(i, a1, target - 3), ca2 = (ca1.node_id>=0) ? gs(j, a2, target - 3) : ChildRef{-1,{}};
                if (ca1.node_id >= 0 && ca2.node_id >= 0) {
                    CNF faa = fa1.restrict_var(j, a2);
                    if (!faa.is_const()) { ChildRef r = prove(faa, target - 4); if (r.node_id >= 0) return emit_f1p("AA", ca1, ca2, r); }
                }
            }
            if (hit_limit) return {-1, {}};
        }

        // FIRST_GATE
        if (nv < 2) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }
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

void write_cert(const string& path, const string& name, int target, const CertEmitter& S, ChildRef root_ref) {
    vector<int> order; unordered_map<int, int> remap;
    function<int(int)> dfs = [&](int id) -> int {
        auto it = remap.find(id); if (it != remap.end()) return it->second;
        const auto& n = S.nodes[id];
        if (n.rule=="REDUCE_UNIT"||n.rule=="REDUCE_DUP"||n.rule=="REDUCE_RO_COMP"||n.rule=="PIN_1") dfs(n.ch0.node_id);
        else if (n.rule=="SPLIT_2") { dfs(n.ch0.node_id); dfs(n.ch1.node_id); }
        else if (n.rule=="F1_XESS_PAIR") { dfs(n.ch0.node_id); dfs(n.ch1.node_id); dfs(n.ch2.node_id); }
        else if (n.rule=="F1_SEMANTIC_CASCADE") {
            for (auto& nc : n.sem_nchildren) dfs(nc.node_id);
            dfs(n.ch0.node_id);
        } else if (n.rule=="F1_PAIR_CASCADE") {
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
        else if (n.rule=="F1_XESS_PAIR") {
            out << ",\"args\":{\"v1\":" << n.v1 << ",\"a1\":" << n.a1 << ",\"v2\":" << n.v2 << ",\"a2\":" << n.a2
                << ",\"n1\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm)
                << ",\"n2\":" << ch_json(remap[n.ch1.node_id], n.ch1.perm)
                << ",\"caa\":" << ch_json(remap[n.ch2.node_id], n.ch2.perm) << "}";
        } else if (n.rule=="F1_SEMANTIC_CASCADE") {
            out << ",\"args\":{\"vars\":[";
            for (size_t i=0;i<n.sem_vars.size();i++) { if (i) out << ","; out << "[" << n.sem_vars[i].first << "," << n.sem_vars[i].second << "]"; }
            out << "],\"n_children\":[";
            for (size_t i=0;i<n.sem_nchildren.size();i++) { if (i) out << ","; out << ch_json(remap[n.sem_nchildren[i].node_id], n.sem_nchildren[i].perm); }
            out << "],\"c_all\":" << ch_json(remap[n.ch0.node_id], n.ch0.perm) << "}";
        } else if (n.rule=="F1_PAIR_CASCADE") {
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

CNF make_graph(int nv, vector<pair<int,int>> es, bool ext_all = true) {
    CNF f; f.clauses.assign(nv, 0); int vid = 0;
    for (auto [u, v] : es) { f.clauses[u] |= 1ULL << vid; f.clauses[v] |= 1ULL << vid; vid++; }
    if (ext_all) for (int i = 0; i < nv; i++) f.clauses[i] |= 1ULL << (vid++);
    f.normalize(); return f;
}
CNF build_ladder_q(int k, bool omit_x0, bool p_tl, bool p_tr, bool p_br) {
    CNF f; f.clauses.assign(2 * k, 0); int id = 0;
    for (int i = 0; i < k; i++) { int r = id++; f.clauses[i] |= 1ULL << r; f.clauses[k + i] |= 1ULL << r; }
    for (int i = 0; i < k - 1; i++) { int t = id++; f.clauses[i] |= 1ULL << t; f.clauses[i + 1] |= 1ULL << t; }
    for (int i = 0; i < k - 1; i++) { int b = id++; f.clauses[k + i] |= 1ULL << b; f.clauses[k + i + 1] |= 1ULL << b; }
    for (int i = (omit_x0 ? 1 : 0); i < 2 * k; i++) { int e = id++; f.clauses[i] |= 1ULL << e; }
    if (p_tl) { int e = id++, v = id++; f.clauses[0] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    if (p_tr) { int e = id++, v = id++; f.clauses[k - 1] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    if (p_br) { int e = id++, v = id++; f.clauses[2 * k - 1] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    f.normalize(); return f;
}

int main() {
    string dir = "certs_r4/";
    system(("mkdir -p " + dir).c_str());

    vector<tuple<string, string, CNF, int>> jobs;
    // 1. R34 Ladder Chain up to DQ_opp(4) = 28 (certifies F_6 = 37 with Universal Theorem 1!)
    jobs.push_back({"f2_fc_9.jsonl",         "Ladder F_2 (2x2) FC >= 9",       build_ladder_q(2, false, false, false, false), 9});
    jobs.push_back({"q2_fc_11.jsonl",        "Ladder Q_2 FC >= 11",            build_ladder_q(2, true,  true,  false, false), 11});
    jobs.push_back({"dq_opp_2_fc_14.jsonl",  "Ladder DQ_opp(2) FC >= 14",      build_ladder_q(2, true,  true,  false, true),  14});
    jobs.push_back({"q3_fc_18.jsonl",        "Ladder Q_3 FC >= 18",            build_ladder_q(3, true,  true,  false, false), 18});
    jobs.push_back({"dq_same_3_fc_21.jsonl", "Ladder DQ_same(3) FC >= 21",     build_ladder_q(3, true,  true,  true,  false), 21});
    jobs.push_back({"q4_fc_25.jsonl",        "Ladder Q_4 FC >= 25",            build_ladder_q(4, true,  true,  false, false), 25});
    jobs.push_back({"dq_opp_4_fc_28.jsonl",  "Ladder DQ_opp(4) FC >= 28 (=> Q_5=32, P_5=33, F_6=37)", build_ladder_q(4, true, true, false, true), 28});

    // 2. Protected Books B_1..B_4^{+ext}
    for (int m = 1; m <= 4; m++) {
        vector<pair<int,int>> e = {{0,1}};
        for (int i = 0; i < m; i++) { e.push_back({0, 2+i}); e.push_back({1, 2+i}); }
        int ub = (m == 1 ? 7 : 5*m + 1);
        jobs.push_back({"book_b" + to_string(m) + "_prot_" + to_string(ub) + ".jsonl",
                        "Protected Book B_" + to_string(m) + "^{+ext} FC >= " + to_string(ub), make_graph(m+2, e), ub});
    }
    // 3. Protected Windmills Wd(3,1..3)^{+ext}
    for (int m = 1; m <= 3; m++) {
        vector<pair<int,int>> e;
        for (int i = 0; i < m; i++) { e.push_back({0, 1+2*i}); e.push_back({0, 2+2*i}); e.push_back({1+2*i, 2+2*i}); }
        int ub = 7 * m;
        jobs.push_back({"windmill_" + to_string(m) + "_prot_" + to_string(ub) + ".jsonl",
                        "Protected Windmill Wd(3," + to_string(m) + ")^{+ext} FC >= " + to_string(ub), make_graph(2*m+1, e), ub});
    }
    // 4. Protected Complete Bipartite K_{2,2..5}^{+ext}
    for (int m = 2; m <= 5; m++) {
        vector<pair<int,int>> e;
        for (int i = 0; i < m; i++) { e.push_back({0, 2+i}); e.push_back({1, 2+i}); }
        int ub = 5 * m - 1;
        jobs.push_back({"k2" + to_string(m) + "_prot_" + to_string(ub) + ".jsonl",
                        "Protected K_{2," + to_string(m) + "}^{+ext} FC >= " + to_string(ub), make_graph(m+2, e), ub});
    }
    // 5. Protected Wheels W_3..W_5^{+ext}
    for (int m = 3; m <= 5; m++) {
        vector<pair<int,int>> e;
        for (int i = 0; i < m; i++) { e.push_back({0, 1+i}); e.push_back({1+i, 1+(i+1)%m}); }
        int ub = 5 * m - (m + 1) / 2;
        jobs.push_back({"wheel_w" + to_string(m) + "_prot_" + to_string(ub) + ".jsonl",
                        "Protected Wheel W_" + to_string(m) + "^{+ext} FC >= " + to_string(ub), make_graph(m+1, e), ub});
    }
    // 6. Atomic F1_SEMANTIC_CASCADE (r=3,4) Star-Tail & Double-Star Certificates!
    jobs.push_back({"double_star_s33_prot_19.jsonl", "Protected Double-Star S_{3,3}^{+ext} FC >= 19",
                    make_graph(8, {{0,1},{0,2},{0,3},{0,4},{1,5},{1,6},{1,7}}), 19});
    jobs.push_back({"c3_tail3_prot_18.jsonl", "Protected C_3 + K_{1,3}^{tail} FC >= 18",
                    make_graph(7, {{0,1},{1,2},{2,0},{0,3},{3,4},{3,5},{3,6}}), 18});
    jobs.push_back({"c3_tail4_prot_21.jsonl", "Protected C_3 + K_{1,4}^{tail} FC >= 21",
                    make_graph(8, {{0,1},{1,2},{2,0},{0,3},{3,4},{3,5},{3,6},{3,7}}), 21});

    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < (int)jobs.size(); i++) {
        auto& [fname, name, f, tgt] = jobs[i];
        double t0 = omp_get_wtime();
        CertEmitter em; em.limit = 2000000;
        ChildRef r = em.prove(f, tgt);
        double dt = omp_get_wtime() - t0;
        #pragma omp critical
        {
            if (r.node_id >= 0) {
                write_cert(dir + fname, name, tgt, em, r);
                printf("  [%5.2fs] OK %s\n", dt, fname.c_str());
            } else {
                printf("  [%5.2fs] FAILED/LIMIT %s (visited=%lld)\n", dt, fname.c_str(), em.visited);
            }
            fflush(stdout);
        }
    }
    return 0;
}
