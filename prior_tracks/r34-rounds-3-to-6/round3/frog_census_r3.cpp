#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// FROG-MODE ROUND-3 GRAPH CENSUS:
// Computes UB_match, LB_fc (with F1_PAIR_CASCADE + SAME_POL_5), LB_mon (with F1_PAIR_CASCADE + MON_DICHOT_5)
// across:
//   1. All 21 connected graphs on n=5 vertices (bare & protected) + all 6 on n=4 + n=2,3
//   2. All non-isomorphic trees on n=2..8 vertices (protected & bare) -> testing Janus's tree trap!
//   3. Protected & bare paths P_n (n=2..10), cycles C_n (n=3..11), stars K_{1,m} (m=1..8)
//   4. Prisms Y_k (k=3..6) & Mobius ladders M_k (k=3..6) [bare & protected!]
//   5. Complete bipartite K_{2,m} (m=2..6), K_{3,3}, K_{3,4}, K_4, K_5, Petersen, C_4-stars H_m, F_k^{noext}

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
    if (fA.clauses.size() != cA.size() || fB.clauses.size() != cB.size()) return false;
    return is_read_once(fA) && is_read_once(fB);
}

pair<int, CNF> reduce_all(CNF f) {
    int saved = 0;
    while (true) {
        if (f.is_const()) break;
        bool changed = false;
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                f = f.restrict_var(__builtin_ctzll(c), 1); saved += 1; changed = true; break;
            }
            if (changed) continue;
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int sn = 0; uint64_t em = f.ess_mask;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1;
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                bool dup = false;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) { f = f.restrict_var(v, 0); saved += 1; changed = true; dup = true; break; }
                if (dup) break;
                sigs[sn++] = sig;
            }
            if (changed) continue;
        }
        int nv = f.num_ess();
        if (nv >= 2 && f.clauses.size() >= 2) {
            int vars[64], n = 0; uint64_t em = f.ess_mask;
            while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
            int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
            uint64_t adj[64] = {0};
            for (uint64_t c : f.clauses) {
                uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
            uint64_t unvis = all;
            vector<uint64_t> comps;
            while (unvis) {
                int s = __builtin_ctzll(unvis);
                uint64_t vis = 1ULL << s, q = 1ULL << s;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                unvis &= ~vis;
                uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
                comps.push_back(gm);
            }
            if (comps.size() >= 2) {
                for (uint64_t gm : comps) {
                    CNF fc, fr;
                    for (uint64_t c : f.clauses) { if (c & gm) fc.clauses.push_back(c); else fr.clauses.push_back(c); }
                    fc.normalize(); fr.normalize();
                    if (!fr.is_const() && is_read_once(fc)) {
                        saved += fc.num_ess(); f = fr; changed = true; break;
                    }
                }
                if (changed) continue;
            }
        }
        break;
    }
    return {saved, f};
}

struct Hasher {
    size_t operator()(const vector<uint64_t>& v) const {
        uint64_t h = 1469598103934665603ULL ^ v.size();
        for (uint64_t x : v) { h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); }
        return h;
    }
};

struct Solver {
    bool monotone = false;
    unordered_map<vector<uint64_t>, pair<int, int>, Hasher> memo;
    long long nodes = 0, node_limit = 300000;
    bool aborted = false;

    int quick_lb(const CNF& f) {
        if (f.is_const()) return 0;
        int k = f.num_ess(); if (k <= 1) return 0;
        return is_read_once(f) ? (k - 1) : k;
    }

    bool prove(const CNF& raw_f, int target) {
        if (target <= 0) return true;
        if (aborted) return false;
        auto [saved, f] = reduce_all(raw_f);
        int need = target - saved;
        if (need <= 0) return true;
        if (f.is_const()) return false;
        int nv = f.num_ess();
        if (nv <= 1) return false;
        int qlb = quick_lb(f);
        if (qlb >= need) return true;

        // Compact canonical key (relabel vars 0..nv-1 sorted by freq/clause)
        vector<uint64_t> key = f.clauses;
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= need) return true;
            if (it->second.second <= need) return false;
        }
        if (++nodes > node_limit) { aborted = true; return false; }

        int vars[64], n = 0; uint64_t em = f.ess_mask;
        while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
        vector<CNF> f0(n), f1(n);
        vector<int> q0(n), q1(n);
        for (int i = 0; i < n; i++) {
            f0[i] = f.restrict_var(vars[i], 0); f1[i] = f.restrict_var(vars[i], 1);
            auto [s0, r0] = reduce_all(f0[i]); auto [s1, r1] = reduce_all(f1[i]);
            q0[i] = s0 + quick_lb(r0); q1[i] = s1 + quick_lb(r1);
        }
        auto rec_ok = [&](bool ok) {
            auto& e = memo[key]; if (e.second == 0) e.second = 1000;
            if (ok) e.first = max(e.first, need); else if (!aborted) e.second = min(e.second, need);
            return ok;
        };
        // Quick PIN_1 & SPLIT_2
        for (int i = 0; i < n; i++) {
            if (q0[i] >= need - 1 || q1[i] >= need - 1) return rec_ok(true);
            if (!f0[i].is_const() && !f1[i].is_const() && q0[i] >= need - 2 && q1[i] >= need - 2) return rec_ok(true);
        }
        vector<int> p0(n, 0), p1(n, 0), d0(n, 1000), d1(n, 1000);
        auto cs = [&](int i, int val, int req) -> bool {
            if (req <= 0) return true;
            int& p = (val == 0 ? p0[i] : p1[i]);
            int& d = (val == 0 ? d0[i] : d1[i]);
            if (p >= req) return true;
            if (d <= req) return false;
            const CNF& sub = (val == 0 ? f0[i] : f1[i]);
            if (prove(sub, req)) { p = max(p, req); return true; }
            if (!aborted) d = min(d, req);
            return false;
        };
        // Try PIN_1 / SPLIT_2 sorted by strongest quick_lb
        vector<int> ord(n); iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) {
            return max(q0[a], q1[a]) + min(q0[a], q1[a]) > max(q0[b], q1[b]) + min(q0[b], q1[b]);
        });
        for (int i : ord) {
            if (cs(i, 0, need - 1) || cs(i, 1, need - 1)) return rec_ok(true);
            if (!f0[i].is_const() && !f1[i].is_const() && cs(i, 0, need - 2) && cs(i, 1, need - 2)) return rec_ok(true);
            if (aborted) return false;
        }
        // F1_PAIR_CASCADE (r=2)
        int f1_only[64], fa[64], nf1 = 0;
        for (int i : ord) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            bool ok0 = cs(i, 0, need - 2), ok1 = cs(i, 1, need - 2);
            if (ok0 && ok1) return rec_ok(true);
            if (ok0) { f1_only[nf1] = i; fa[i] = 1; nf1++; }
            else if (ok1) { f1_only[nf1] = i; fa[i] = 0; nf1++; }
            if (aborted) return false;
        }
        auto pair_can_share = [&](int i, int a1, int j, int a2) -> bool {
            if (monotone && a1 != a2) return false;
            const CNF& fa1 = (a1 == 0 ? f0[i] : f1[i]);
            const CNF& fa2 = (a2 == 0 ? f0[j] : f1[j]);
            return !fa1.depends_on(vars[j]) && !fa2.depends_on(vars[i]) && fa1.clauses == fa2.clauses;
        };
        for (int pi = 0; pi < nf1; pi++) for (int pj = pi + 1; pj < nf1; pj++) {
            int i = f1_only[pi], j = f1_only[pj], a1 = fa[i], a2 = fa[j];
            int v1 = vars[i], v2 = vars[j];
            if (pair_can_share(i, a1, j, a2)) {
                CNF fnn = (a1 == 0 ? f1[i] : f0[i]).restrict_var(v2, 1 - a2);
                if (!(cs(i, a1, need - 2) || (!fnn.is_const() && prove(fnn, need - 1)))) continue;
            }
            const CNF& fa1 = (a1 == 0 ? f0[i] : f1[i]);
            const CNF& fn1 = (a1 == 0 ? f1[i] : f0[i]);
            bool killed = false;
            CNF fnn = fn1.restrict_var(v2, 1 - a2);
            if (!fnn.is_const() && prove(fnn, need - 2)) killed = true;
            if (!killed) { CNF fan = fa1.restrict_var(v2, 1 - a2); if (!fan.is_const() && prove(fan, need - 3)) killed = true; }
            if (!killed) { CNF fna = fn1.restrict_var(v2, a2); if (!fna.is_const() && prove(fna, need - 3)) killed = true; }
            if (!killed && cs(i, a1, need - 3) && cs(j, a2, need - 3)) {
                CNF faa = fa1.restrict_var(v2, a2);
                if (!faa.is_const() && prove(faa, need - 4)) killed = true;
            }
            if (killed) return rec_ok(true);
            if (aborted) return false;
        }
        // FIRST_GATE (with SAME_POL_5 + MON_DICHOT_5 + PAIR_XY)
        bool fg = true;
        for (int i = 0; i < n && fg; i++) for (int j = i + 1; j < n && fg; j++) {
            int x = vars[i], y = vars[j];
            for (int a = 0; a <= 1 && fg; a++) {
                const CNF& fxc = a == 0 ? f0[i] : f1[i]; int dy = fxc.depends_on(y) ? 2 : 1;
                for (int b = 0; b <= 1 && fg; b++) {
                    if (monotone && a != b) continue;
                    const CNF& fyc = b == 0 ? f0[j] : f1[j]; int dx = fyc.depends_on(x) ? 2 : 1;
                    const CNF& fxnc = a == 0 ? f1[i] : f0[i], &fync = b == 0 ? f1[j] : f0[j];
                    bool cok = false;
                    if (!fxc.is_const() && cs(i, a, need - (dx + 1))) cok = true;
                    if (!cok && !fyc.is_const() && cs(j, b, need - (dy + 1))) cok = true;
                    if (!cok && dx == 2 && !fxnc.is_const() && cs(i, 1 - a, need - 2)) cok = true;
                    if (!cok && dy == 2 && !fync.is_const() && cs(j, 1 - b, need - 2)) cok = true;
                    if (!cok && dx == 2 && !fxc.is_const() && !fxnc.is_const() && cs(i, a, need - 4) && cs(i, 1 - a, need - 3)) cok = true;
                    if (!cok && dy == 2 && !fyc.is_const() && !fync.is_const() && cs(j, b, need - 4) && cs(j, 1 - b, need - 3)) cok = true;
                    if (!cok && monotone && a == b && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const()) {
                        if (cs(i, 1 - a, need - 3) && cs(j, 1 - b, need - 3) &&
                            ((!fxc.is_const() && cs(i, a, need - 5)) || (!fyc.is_const() && cs(j, b, need - 5)))) {
                            CNF fnc2 = fxnc.restrict_var(y, 1 - b);
                            if (!fnc2.is_const() && prove(fnc2, need - 5)) cok = true;
                        }
                    }
                    if (!cok && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const()) {
                        if (cs(i, 1 - a, need - 3) && cs(j, 1 - b, need - 3)) {
                            CNF fab = fxc.restrict_var(y, 1 - b), fba = fxnc.restrict_var(y, b);
                            if ((!fab.is_const() && prove(fab, need - 5)) || (!fba.is_const() && prove(fba, need - 5))) cok = true;
                        }
                    }
                    if (!cok && dx + dy >= 3) {
                        for (int cv = 0; cv <= 1 && !cok; cv++) {
                            const CNF& fc = cv == 0 ? f0[i] : f1[i]; if (fc.is_const()) continue;
                            for (int dv = 0; dv <= 1 && !cok; dv++) {
                                CNF fcd = fc.restrict_var(y, dv);
                                if (!fcd.is_const() && prove(fcd, need - (dx + dy))) cok = true;
                            }
                        }
                    }
                    if (!cok) fg = false;
                    if (aborted) return false;
                }
            }
        }
        return rec_ok(fg);
    }
};

// Exact max matching on general graphs via Edmonds / bitmask DP (n <= 20)
int max_matching(int n, const vector<pair<int,int>>& edges) {
    if (n <= 20) {
        vector<int> adj(n, 0);
        for (auto [u, v] : edges) { adj[u] |= 1 << v; adj[v] |= 1 << u; }
        vector<int> dp(1 << n, 0);
        for (int m = 1; m < (1 << n); m++) {
            int u = __builtin_ctz(m);
            int rem = m ^ (1 << u);
            int best = dp[rem];
            int nb = adj[u] & rem;
            while (nb) {
                int v = __builtin_ctz(nb); nb &= nb - 1;
                best = max(best, 1 + dp[rem ^ (1 << v)]);
            }
            dp[m] = best;
        }
        return dp[(1 << n) - 1];
    }
    return 0;
}

struct GraphSpec {
    string family, name;
    int n_v;
    vector<pair<int,int>> edges;
    bool ext_all;
    vector<int> ext_verts; // if !ext_all
};

struct Result {
    string family, name;
    int nv, ne, nvars, sum_d, nu, ub_match, lb_fc, lb_mon, ext_cnt, num_c4, girth, is_bip, bip_imb;
    bool aborted_fc, aborted_mon;
};

int count_c4(int n, const vector<pair<int,int>>& edges) {
    vector<uint32_t> adj(n, 0);
    for (auto [u, v] : edges) { adj[u] |= 1U << v; adj[v] |= 1U << u; }
    int tot = 0;
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        int c = __builtin_popcount(adj[u] & adj[v]);
        tot += c * (c - 1) / 2;
    }
    return tot / 2;
}

int compute_girth(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    int g = 99;
    for (int s = 0; s < n; s++) {
        vector<int> dist(n, -1), par(n, -1);
        queue<int> q; q.push(s); dist[s] = 0;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) {
                if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q.push(v); }
                else if (par[u] != v) g = min(g, dist[u] + dist[v] + 1);
            }
        }
    }
    return g == 99 ? 0 : g;
}

pair<int,int> bip_info(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    vector<int> col(n, -1);
    int c0 = 0, c1 = 0;
    for (int s = 0; s < n; s++) if (col[s] == -1) {
        queue<int> q; q.push(s); col[s] = 0;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (col[u] == 0) c0++; else c1++;
            for (int v : adj[u]) {
                if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                else if (col[v] == col[u]) return {0, -1};
            }
        }
    }
    return {1, abs(c0 - c1)};
}

Result eval_graph(const GraphSpec& gs) {
    int nv = gs.n_v, ne = (int)gs.edges.size();
    vector<int> ext;
    if (gs.ext_all) { ext.resize(nv); iota(ext.begin(), ext.end(), 0); }
    else ext = gs.ext_verts;
    int nvars = ne + (int)ext.size();
    assert(nvars <= 63);
    CNF f; f.clauses.assign(nv, 0);
    for (int i = 0; i < ne; i++) {
        auto [u, v] = gs.edges[i];
        f.clauses[u] |= 1ULL << i;
        f.clauses[v] |= 1ULL << i;
    }
    for (size_t i = 0; i < ext.size(); i++) {
        f.clauses[ext[i]] |= 1ULL << (ne + i);
    }
    int sum_d = 0;
    for (uint64_t c : f.clauses) sum_d += __builtin_popcountll(c);
    f.normalize();
    int nu = max_matching(nv, gs.edges);
    int ub = sum_d - 1 - nu;
    // Check if subsumption lowered actual clauses!
    int lb_fc = 0, lb_mon = 0;
    bool ab_fc = false, ab_mon = false;
    {
        Solver s; s.monotone = false; s.node_limit = 250000;
        // Start from ub downwards or qlb upwards
        int start = max(1, ub - 4);
        if (s.prove(f, ub)) lb_fc = ub;
        else {
            ab_fc = s.aborted;
            for (int t = ub - 1; t >= 1; t--) {
                s.aborted = false;
                if (s.prove(f, t)) { lb_fc = t; break; }
            }
        }
    }
    {
        Solver s; s.monotone = true; s.node_limit = 250000;
        if (s.prove(f, ub)) lb_mon = ub;
        else {
            ab_mon = s.aborted;
            for (int t = ub - 1; t >= 1; t--) {
                s.aborted = false;
                if (s.prove(f, t)) { lb_mon = t; break; }
            }
        }
    }
    auto [isb, imb] = bip_info(nv, gs.edges);
    return {gs.family, gs.name, nv, ne, nvars, sum_d, nu, ub, lb_fc, lb_mon,
            (int)ext.size(), count_c4(nv, gs.edges), compute_girth(nv, gs.edges), isb, imb, ab_fc, ab_mon};
}

// Generate all non-isomorphic connected graphs on n <= 5 vertices
vector<vector<pair<int,int>>> all_connected_graphs(int n) {
    vector<pair<int,int>> all_e;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) all_e.push_back({i, j});
    int m = (int)all_e.size();
    set<uint32_t> seen;
    vector<vector<pair<int,int>>> res;
    vector<int> p(n);
    for (uint32_t mask = 0; mask < (1U << m); mask++) {
        // Check connected
        vector<int> adj(n, 0);
        for (int i = 0; i < m; i++) if ((mask >> i) & 1) {
            auto [u, v] = all_e[i]; adj[u] |= 1 << v; adj[v] |= 1 << u;
        }
        int vis = 1, q = 1;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; int nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != (1 << n) - 1) continue;
        // Canonicalize
        iota(p.begin(), p.end(), 0);
        uint32_t best = mask;
        do {
            uint32_t cm = 0;
            for (int i = 0; i < m; i++) if ((mask >> i) & 1) {
                int a = p[all_e[i].first], b = p[all_e[i].second];
                if (a > b) swap(a, b);
                // find edge index
                int idx = a * n - a * (a + 1) / 2 + (b - a - 1);
                cm |= 1U << idx;
            }
            best = min(best, cm);
        } while (next_permutation(p.begin(), p.end()));
        if (seen.insert(best).second) {
            vector<pair<int,int>> es;
            for (int i = 0; i < m; i++) if ((best >> i) & 1) es.push_back(all_e[i]);
            res.push_back(es);
        }
    }
    return res;
}

// All non-isomorphic trees on n vertices via Prufer / canonical rooted encoding
string tree_canon(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    function<string(int, int)> dfs = [&](int u, int par) -> string {
        vector<string> ch;
        for (int v : adj[u]) if (v != par) ch.push_back(dfs(v, u));
        sort(ch.begin(), ch.end());
        string s = "("; for (auto& c : ch) s += c; s += ")";
        return s;
    };
    string best;
    for (int r = 0; r < n; r++) {
        string cur = dfs(r, -1);
        if (best.empty() || cur < best) best = cur;
    }
    return best;
}

vector<vector<pair<int,int>>> all_trees(int n) {
    if (n == 2) return {{{0, 1}}};
    auto prev = all_trees(n - 1);
    set<string> seen;
    vector<vector<pair<int,int>>> out;
    for (auto& es : prev) {
        for (int u = 0; u < n - 1; u++) {
            auto nes = es; nes.push_back({u, n - 1});
            string k = tree_canon(n, nes);
            if (seen.insert(k).second) out.push_back(nes);
        }
    }
    return out;
}

int main() {
    vector<GraphSpec> specs;

    // 1. All connected graphs on n=3,4,5 (both bare and protected)
    for (int n : {3, 4, 5}) {
        auto gs = all_connected_graphs(n);
        for (size_t i = 0; i < gs.size(); i++) {
            // Skip bare graphs with deg-1 vertices whose clauses subsume? Keep all, we want to see!
            specs.push_back({"all_n" + to_string(n) + "_bare", "G" + to_string(n) + "_" + to_string(i) + "_bare", n, gs[i], false, {}});
            specs.push_back({"all_n" + to_string(n) + "_prot", "G" + to_string(n) + "_" + to_string(i) + "_prot", n, gs[i], true, {}});
        }
    }

    // 2. All non-isomorphic trees on n=2..8 (PROTECTED — testing Janus's tree trap!)
    for (int n = 2; n <= 8; n++) {
        auto ts = all_trees(n);
        for (size_t i = 0; i < ts.size(); i++) {
            specs.push_back({"tree_prot_n" + to_string(n), "T" + to_string(n) + "_" + to_string(i) + "_prot", n, ts[i], true, {}});
        }
    }

    // 3. Paths P_n (protected n=2..10, bare n=3..10)
    for (int n = 2; n <= 10; n++) {
        vector<pair<int,int>> es; for (int i = 0; i < n - 1; i++) es.push_back({i, i + 1});
        specs.push_back({"path_prot", "P" + to_string(n) + "_prot", n, es, true, {}});
        if (n >= 3) specs.push_back({"path_bare", "P" + to_string(n) + "_bare", n, es, false, {}});
    }

    // 4. Cycles C_n (bare n=3..11, protected n=3..9)
    for (int n = 3; n <= 11; n++) {
        vector<pair<int,int>> es; for (int i = 0; i < n; i++) es.push_back({i, (i + 1) % n});
        specs.push_back({"cycle_bare", "C" + to_string(n) + "_bare", n, es, false, {}});
        if (n <= 9) specs.push_back({"cycle_prot", "C" + to_string(n) + "_prot", n, es, true, {}});
    }

    // 5. Stars K_{1,m} (protected m=1..8)
    for (int m = 1; m <= 8; m++) {
        vector<pair<int,int>> es; for (int i = 1; i <= m; i++) es.push_back({0, i});
        specs.push_back({"star_prot", "K1_" + to_string(m) + "_prot", m + 1, es, true, {}});
    }

    // 6. Complete bipartite K_{2,m} (bare & protected, m=2..6), K_{3,3}, K_{3,4}
    for (int m = 2; m <= 6; m++) {
        vector<pair<int,int>> es;
        for (int i = 0; i < m; i++) { es.push_back({0, 2 + i}); es.push_back({1, 2 + i}); }
        specs.push_back({"K2m_bare", "K2_" + to_string(m) + "_bare", m + 2, es, false, {}});
        if (m <= 5) specs.push_back({"K2m_prot", "K2_" + to_string(m) + "_prot", m + 2, es, true, {}});
    }
    {
        vector<pair<int,int>> es;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) es.push_back({i, 3 + j});
        specs.push_back({"special", "K3_3_bare", 6, es, false, {}});
        specs.push_back({"special", "K3_3_prot", 6, es, true, {}});
    }
    {
        vector<pair<int,int>> es;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 4; j++) es.push_back({i, 3 + j});
        specs.push_back({"special", "K3_4_bare", 7, es, false, {}});
    }

    // 7. Prisms Y_k = C_k x K_2 & Mobius ladders M_k (k=3..6, bare & protected)
    for (int k = 3; k <= 6; k++) {
        vector<pair<int,int>> yp, mp;
        for (int i = 0; i < k; i++) {
            yp.push_back({i, i + k});
            yp.push_back({i, (i + 1) % k});
            yp.push_back({i + k, (i + 1) % k + k});
            // Mobius: 2k cycle + k main diagonals
            mp.push_back({i, (i + 1) % (2 * k)});
            mp.push_back({i + k, (i + k + 1) % (2 * k)});
            mp.push_back({i, i + k});
        }
        specs.push_back({"prism_bare", "Prism_Y" + to_string(k) + "_bare", 2 * k, yp, false, {}});
        specs.push_back({"mobius_bare", "Mobius_M" + to_string(k) + "_bare", 2 * k, mp, false, {}});
        if (k <= 4) {
            specs.push_back({"prism_prot", "Prism_Y" + to_string(k) + "_prot", 2 * k, yp, true, {}});
            specs.push_back({"mobius_prot", "Mobius_M" + to_string(k) + "_prot", 2 * k, mp, true, {}});
        }
    }

    // 8. Petersen graph (10v, 15e, bare) & K_4, K_5 (bare & prot)
    {
        vector<pair<int,int>> pet;
        for (int i = 0; i < 5; i++) {
            pet.push_back({i, (i + 1) % 5});
            pet.push_back({i, i + 5});
            pet.push_back({i + 5, 5 + (i + 2) % 5});
        }
        specs.push_back({"special", "Petersen_bare", 10, pet, false, {}});
    }
    for (int n : {4, 5}) {
        vector<pair<int,int>> kn;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) kn.push_back({i, j});
        specs.push_back({"complete", "K" + to_string(n) + "_bare", n, kn, false, {}});
        specs.push_back({"complete", "K" + to_string(n) + "_prot", n, kn, true, {}});
    }

    // 9. Bare ladders F_k^{noext} (k=2..6) and Bridge-C4 Stars H_m (m=1..3)
    for (int k = 2; k <= 6; k++) {
        vector<pair<int,int>> es;
        for (int i = 0; i < k; i++) es.push_back({i, i + k});
        for (int i = 0; i < k - 1; i++) { es.push_back({i, i + 1}); es.push_back({i + k, i + k + 1}); }
        specs.push_back({"ladder_bare", "F" + to_string(k) + "_bare", 2 * k, es, false, {}});
    }
    for (int m = 1; m <= 3; m++) {
        // Hub 0 connected to vertex 1+4i of m disjoint C4s
        vector<pair<int,int>> es;
        for (int i = 0; i < m; i++) {
            int b = 1 + 4 * i;
            es.push_back({0, b});
            es.push_back({b, b + 1}); es.push_back({b + 1, b + 2});
            es.push_back({b + 2, b + 3}); es.push_back({b + 3, b});
        }
        specs.push_back({"c4_star", "H" + to_string(m) + "_bare", 1 + 4 * m, es, false, {}});
    }

    int N = (int)specs.size();
    vector<Result> results(N);
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < N; i++) {
        results[i] = eval_graph(specs[i]);
    }
    double dt = omp_get_wtime() - t0;
    cout << "Evaluated " << N << " graphs in " << fixed << setprecision(2) << dt << "s\n";

    // Print summary by family and highlight ALL non-tight or FC<MON cases!
    int tree_total = 0, tree_tight = 0;
    for (auto& r : results) {
        if (r.family.rfind("tree_prot", 0) == 0) {
            tree_total++;
            if (r.lb_fc == r.ub_match && r.lb_mon == r.ub_match) tree_tight++;
            else cout << "  [TREE GAP!] " << r.name << " nv=" << r.nv << " ub=" << r.ub_match
                      << " fc=" << r.lb_fc << " mon=" << r.lb_mon << " ab=" << r.aborted_fc << "/" << r.aborted_mon << "\n";
        }
    }
    cout << "ALL PROTECTED TREES n=2..8: " << tree_tight << "/" << tree_total << " TIGHT (LB_fc = LB_mon = UB_match)!\n\n";

    cout << "=== KEY FAMILIES ===\n";
    for (auto& r : results) {
        if (r.family.rfind("tree_prot", 0) == 0) continue;
        if (r.family.rfind("all_n", 0) == 0 && r.lb_fc == r.ub_match && r.lb_mon == r.ub_match) continue;
        cout << setw(14) << r.family << " | " << setw(16) << r.name
             << " | v=" << setw(2) << r.nv << " e=" << setw(2) << r.ne << " vars=" << setw(2) << r.nvars
             << " | nu=" << setw(2) << r.nu << " UB=" << setw(2) << r.ub_match
             << " | FC=" << setw(2) << r.lb_fc << (r.aborted_fc ? "*" : " ")
             << " MON=" << setw(2) << r.lb_mon << (r.aborted_mon ? "*" : " ")
             << " | gap=" << setw(2) << (r.ub_match - r.lb_fc)
             << " | c4=" << setw(2) << r.num_c4 << " g=" << r.girth << " bip=" << r.is_bip << "\n";
    }

    // Write full JSON for Janus Bridge Embed!
    ofstream jf("frog_census_r3.json");
    jf << "[\n";
    for (int i = 0; i < N; i++) {
        auto& r = results[i];
        jf << "  {\"family\":\"" << r.family << "\",\"name\":\"" << r.name << "\","
           << "\"nv\":" << r.nv << ",\"ne\":" << r.ne << ",\"nvars\":" << r.nvars
           << ",\"sum_d\":" << r.sum_d << ",\"nu\":" << r.nu << ",\"ub_match\":" << r.ub_match
           << ",\"lb_fc\":" << r.lb_fc << ",\"lb_mon\":" << r.lb_mon
           << ",\"gap_fc\":" << (r.ub_match - r.lb_fc) << ",\"gap_mon\":" << (r.ub_match - r.lb_mon)
           << ",\"ext_cnt\":" << r.ext_cnt << ",\"num_c4\":" << r.num_c4
           << ",\"girth\":" << r.girth << ",\"is_bip\":" << r.is_bip << ",\"bip_imb\":" << r.bip_imb
           << ",\"aborted_fc\":" << (r.aborted_fc ? 1 : 0) << ",\"aborted_mon\":" << (r.aborted_mon ? 1 : 0)
           << "}" << (i + 1 < N ? "," : "") << "\n";
    }
    jf << "]\n";
    return 0;
}
