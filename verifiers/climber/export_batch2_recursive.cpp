#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Batch 2 Automatic Recursive Closure Exporter (32-Core Symmetry-Reduced)
// Exports 100% concrete verify_fc_kernel.py-compatible .cert files + JSON closure manifests
// for: (Q_3 + space_diag)^+ = 29, (Q_3 + face_diag)^+ = 29, and Petersen^+ = 34!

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
        CNF r; r.clauses.reserve(clauses.size()); uint64_t bit = 1ULL << v;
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
    if (n > 64) return false;
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t mask = 0;
        for (int i = 0; i < n; i++) if ((c >> vars[i]) & 1ULL) mask |= 1ULL << i;
        uint64_t t = mask;
        while (t) { int i = __builtin_ctzll(t); t &= t - 1; adj[i] |= mask & ~(1ULL << i); }
    }
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    uint64_t vis = 1ULL, q = 1ULL;
    while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) {
        uint64_t maskA = 0;
        for (int i = 0; i < n; i++) if ((vis >> i) & 1) maskA |= 1ULL << vars[i];
        CNF fA, fB;
        for (uint64_t c : f.clauses) { if (c & maskA) fA.clauses.push_back(c); else fB.clauses.push_back(c); }
        fA.normalize(); fB.normalize();
        return is_read_once(fA) && is_read_once(fB);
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

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct CanonResult { CNF cf; int n = 0; int inv_perm[64]; int fwd_perm[64]; };

CanonResult canonicalize_cnf(const CNF& f) {
    CanonResult res;
    if (f.is_const()) { res.cf = f; return res; }
    int vars[64], n = 0; uint64_t em = f.ess_mask;
    while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
    res.n = n; int m = (int)f.clauses.size();
    if (m > 64) {
        for (int i = 0; i < n; i++) { res.inv_perm[i] = vars[i]; res.fwd_perm[vars[i]] = i; }
        res.cf.clauses.resize(m);
        for (int j = 0; j < m; j++) {
            uint64_t nc = 0;
            for (int i = 0; i < n; i++) if ((f.clauses[j] >> vars[i]) & 1ULL) nc |= 1ULL << i;
            res.cf.clauses[j] = nc;
        }
        res.cf.normalize(); return res;
    }
    uint64_t c_mask[64]; int c_deg[64], v_deg[64]; memset(v_deg, 0, sizeof(int) * n);
    for (int j = 0; j < m; j++) {
        uint64_t cm = 0;
        for (int i = 0; i < n; i++) if ((f.clauses[j] >> vars[i]) & 1ULL) { cm |= 1ULL << i; v_deg[i]++; }
        c_mask[j] = cm; c_deg[j] = __builtin_popcountll(cm);
    }
    auto refine = [&](array<uint64_t, 64>& vc, array<uint64_t, 64>& cc) {
        int prev_classes = -1;
        for (int iter = 0; iter < 12; iter++) {
            for (int j = 0; j < m; j++) {
                uint64_t h1 = 0, h2 = 0, h3 = 0x517cc1b727220a95ULL; uint64_t cm = c_mask[j];
                while (cm) { int i = __builtin_ctzll(cm); cm &= cm - 1; uint64_t v = splitmix64(vc[i]); h1 += v; h2 ^= v; h3 += v * v; }
                cc[j] = splitmix64(cc[j] ^ splitmix64(h1) ^ (h2 * 0x9e3779b97f4a7c15ULL) ^ h3);
            }
            for (int i = 0; i < n; i++) {
                uint64_t h1 = 0, h2 = 0, h3 = 0x2545f4914f6cdd1dULL;
                for (int j = 0; j < m; j++) if ((c_mask[j] >> i) & 1ULL) { uint64_t cv = splitmix64(cc[j]); h1 += cv; h2 ^= cv; h3 += cv * cv; }
                vc[i] = splitmix64(vc[i] ^ splitmix64(h1) ^ (h2 * 0x9e3779b97f4a7c15ULL) ^ h3);
            }
            uint64_t vals[64]; for (int i = 0; i < n; i++) vals[i] = vc[i];
            sort(vals, vals + n); int k = (int)(unique(vals, vals + n) - vals);
            for (int i = 0; i < n; i++) vc[i] = (uint64_t)(lower_bound(vals, vals + k, vc[i]) - vals);
            if (k == prev_classes || k == n) break;
            prev_classes = k;
        }
    };
    array<uint64_t, 64> vc0{}, cc0{};
    for (int i = 0; i < n; i++) vc0[i] = (uint64_t)v_deg[i];
    for (int j = 0; j < m; j++) cc0[j] = (uint64_t)c_deg[j];
    refine(vc0, cc0);
    vector<uint64_t> best_cls; int best_order[64]; bool has_best = false; int leaves = 0;
    function<void(array<uint64_t, 64>, array<uint64_t, 64>)> search = [&](array<uint64_t, 64> vc, array<uint64_t, 64> cc) {
        if (leaves >= 32) return;
        int cnt[64] = {0}; for (int i = 0; i < n; i++) cnt[vc[i]]++;
        int best_col = -1, best_sz = 1000;
        for (int c = 0; c < n; c++) if (cnt[c] > 1 && cnt[c] < best_sz) { best_sz = cnt[c]; best_col = c; }
        if (best_col == -1) {
            leaves++;
            int order[64]; for (int i = 0; i < n; i++) order[vc[i]] = i;
            vector<uint64_t> cls(m);
            for (int j = 0; j < m; j++) {
                uint64_t nc = 0, cm = c_mask[j];
                while (cm) { int i = __builtin_ctzll(cm); cm &= cm - 1; nc |= 1ULL << vc[i]; }
                cls[j] = nc;
            }
            sort(cls.begin(), cls.end(), [](uint64_t a, uint64_t b) {
                int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
                return pa != pb ? pa < pb : a < b;
            });
            if (!has_best || cls < best_cls) { has_best = true; best_cls.swap(cls); memcpy(best_order, order, sizeof(int) * n); }
            return;
        }
        int members[64], mn = 0;
        for (int i = 0; i < n; i++) if ((int)vc[i] == best_col) members[mn++] = i;
        for (int idx = 0; idx < mn && leaves < 32; idx++) {
            array<uint64_t, 64> vc2 = vc, cc2 = cc;
            for (int i = 0; i < n; i++) {
                if ((int)vc2[i] > best_col) vc2[i]++;
                else if ((int)vc2[i] == best_col && i != members[idx]) vc2[i]++;
            }
            refine(vc2, cc2); search(vc2, cc2);
        }
    };
    search(vc0, cc0);
    res.cf.clauses = move(best_cls); res.cf.ess_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    for (int cv = 0; cv < n; cv++) { int ov = vars[best_order[cv]]; res.inv_perm[cv] = ov; res.fwd_perm[ov] = cv; }
    return res;
}

struct CanonStep { int need; vector<uint64_t> clauses; string rule; vector<int> args; vector<vector<int>> child_maps; };
struct Key { vector<uint64_t> c; bool operator==(const Key& o) const { return c == o.c; } };
struct KeyHash {
    size_t operator()(const Key& k) const {
        size_t h = k.c.size() * 0x9e3779b97f4a7c15ULL;
        for (uint64_t x : k.c) h ^= splitmix64(x + h);
        return h;
    }
};

struct SymCertSolver {
    atomic<long long> nodes{0};
    long long max_nodes = 400000;
    struct Entry { int best_ok = 0, best_ok_step = -1, min_fail = 1000000; };
    static constexpr int NSHARDS = 256;
    unordered_map<Key, Entry, KeyHash> shards[NSHARDS];
    omp_lock_t shard_locks[NSHARDS], steps_lock;
    vector<CanonStep> csteps;

    SymCertSolver(long long cap = 400000) : max_nodes(cap) {
        for (int i = 0; i < NSHARDS; i++) omp_init_lock(&shard_locks[i]);
        omp_init_lock(&steps_lock);
    }
    ~SymCertSolver() {
        for (int i = 0; i < NSHARDS; i++) omp_destroy_lock(&shard_locks[i]);
        omp_destroy_lock(&steps_lock);
    }

    int emit_canon(const CNF& cf, int need, const string& rule, vector<int> args, vector<vector<int>> cmaps) {
        omp_set_lock(&steps_lock);
        int id = (int)csteps.size();
        csteps.push_back({need, cf.clauses, rule, move(args), move(cmaps)});
        omp_unset_lock(&steps_lock);
        Key k{cf.clauses}; size_t sh = KeyHash{}(k) & (NSHARDS - 1);
        omp_set_lock(&shard_locks[sh]);
        auto& e = shards[sh][k];
        if (need > e.best_ok) { e.best_ok = need; e.best_ok_step = id; }
        omp_unset_lock(&shard_locks[sh]);
        return id;
    }
    void mark_fail(const CNF& cf, int need) {
        Key k{cf.clauses}; size_t sh = KeyHash{}(k) & (NSHARDS - 1);
        omp_set_lock(&shard_locks[sh]);
        auto& e = shards[sh][k]; if (need < e.min_fail) e.min_fail = need;
        omp_unset_lock(&shard_locks[sh]);
    }
    int lookup_memo(const CNF& cf, int need) {
        Key k{cf.clauses}; size_t sh = KeyHash{}(k) & (NSHARDS - 1);
        omp_set_lock(&shard_locks[sh]);
        auto it = shards[sh].find(k); int ret = 0;
        if (it != shards[sh].end()) {
            if (it->second.best_ok >= need) ret = it->second.best_ok_step + 1;
            else if (it->second.min_fail <= need) ret = -1;
        }
        omp_unset_lock(&shard_locks[sh]);
        return ret;
    }
    struct SubProof { int step_id = -1; vector<int> cmap; };
    SubProof prove_sub(const CNF& f, int need, int depth) {
        if (need <= 0) {
            CanonResult cr = canonicalize_cnf(f);
            return {emit_canon(cr.cf, 0, "TRIV", {}, {}), vector<int>(cr.inv_perm, cr.inv_perm + cr.n)};
        }
        if (f.is_const()) return {-1, {}};
        CanonResult cr = canonicalize_cnf(f);
        int sid = prove_canon(cr.cf, need, depth);
        if (sid < 0) return {-1, {}};
        return {sid, vector<int>(cr.inv_perm, cr.inv_perm + cr.n)};
    }
    int prove_canon(const CNF& cf, int need, int depth) {
        if (need <= 0) return emit_canon(cf, 0, "TRIV", {}, {});
        if (cf.is_const()) return -1;
        int lk = lookup_memo(cf, need);
        if (lk > 0) return lk - 1;
        if (lk < 0) return -1;
        int n = cf.num_ess();
        if (cf.clauses.size() >= 2) {
            for (uint64_t c : cf.clauses) if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                auto sp = prove_sub(cf.restrict_var(v, 1), need - 1, depth + 1);
                if (sp.step_id >= 0) return emit_canon(cf, need, "PIN_1", {v, 1, sp.step_id}, {move(sp.cmap)});
                mark_fail(cf, need); return -1;
            }
        }
        int m = (int)cf.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64];
            for (int v = 0; v < n; v++) {
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((cf.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                for (int j = 0; j < v; j++) if (sigs[j] == sig) {
                    auto sp = prove_sub(cf.restrict_var(v, 0), need - 1, depth + 1);
                    if (sp.step_id >= 0) return emit_canon(cf, need, "PIN_1", {v, 0, sp.step_id}, {move(sp.cmap)});
                    mark_fail(cf, need); return -1;
                }
                sigs[v] = sig;
            }
        }
        if (n <= 1) { mark_fail(cf, need); return -1; }
        if (need <= n - 1) return emit_canon(cf, need, "ESS", {}, {});
        if (need == n) {
            if (!is_read_once(cf)) return emit_canon(cf, need, "NON_RO", {}, {});
            mark_fail(cf, need); return -1;
        }
        if (n == 2) { mark_fail(cf, need); return -1; }
        if (nodes.fetch_add(1, memory_order_relaxed) > max_nodes) return -1;

        vector<CNF> f0(n), f1(n);
        vector<int> vdeg(n, 0), min_csz(n, 100);
        for (uint64_t c : cf.clauses) {
            int sz = __builtin_popcountll(c); uint64_t t = c;
            while (t) { int v = __builtin_ctzll(t); t &= t - 1; vdeg[v]++; min_csz[v] = min(min_csz[v], sz); }
        }
        for (int i = 0; i < n; i++) { f0[i] = cf.restrict_var(i, 0); f1[i] = cf.restrict_var(i, 1); }
        vector<int> vord(n); iota(vord.begin(), vord.end(), 0);
        sort(vord.begin(), vord.end(), [&](int a, int b) {
            return min_csz[a] != min_csz[b] ? min_csz[a] < min_csz[b] : vdeg[a] < vdeg[b];
        });
        for (int i : vord) {
            if (!f0[i].is_const()) { auto sp = prove_sub(f0[i], need - 1, depth + 1); if (sp.step_id >= 0) return emit_canon(cf, need, "PIN_1", {i, 0, sp.step_id}, {move(sp.cmap)}); }
            if (!f1[i].is_const()) { auto sp = prove_sub(f1[i], need - 1, depth + 1); if (sp.step_id >= 0) return emit_canon(cf, need, "PIN_1", {i, 1, sp.step_id}, {move(sp.cmap)}); }
        }
        for (int i : vord) {
            if (!f0[i].is_const() && !f1[i].is_const()) {
                auto s0 = prove_sub(f0[i], need - 2, depth + 1);
                if (s0.step_id >= 0) {
                    auto s1 = prove_sub(f1[i], need - 2, depth + 1);
                    if (s1.step_id >= 0) return emit_canon(cf, need, "SPLIT_2", {i, s0.step_id, s1.step_id}, {move(s0.cmap), move(s1.cmap)});
                }
            }
        }
        vector<int> f1_idx, f1_ctrl; vector<SubProof> f1_pr;
        for (int i : vord) {
            auto p0 = !f0[i].is_const() ? prove_sub(f0[i], need - 2, depth + 1) : SubProof{};
            auto p1 = !f1[i].is_const() ? prove_sub(f1[i], need - 2, depth + 1) : SubProof{};
            if (p0.step_id >= 0 && p1.step_id < 0) { f1_idx.push_back(i); f1_ctrl.push_back(1); f1_pr.push_back(move(p0)); }
            else if (p1.step_id >= 0 && p0.step_id < 0) { f1_idx.push_back(i); f1_ctrl.push_back(0); f1_pr.push_back(move(p1)); }
        }
        int nf1 = (int)f1_idx.size();
        for (int p = 0; p < nf1; p++) for (int q = p + 1; q < nf1; q++) {
            int v1 = f1_idx[p], a1 = f1_ctrl[p], v2 = f1_idx[q], a2 = f1_ctrl[q];
            const CNF& fc1 = (a1 == 0 ? f0[v1] : f1[v1]);
            const CNF& fc2 = (a2 == 0 ? f0[v2] : f1[v2]);
            bool can_share = (!fc1.depends_on(v2) && !fc2.depends_on(v1) && fc1.clauses == fc2.clauses);
            int skm = 0; SubProof skp;
            if (can_share) {
                CNF fnn = (a1 == 0 ? f1[v1] : f0[v1]).restrict_var(v2, 1 - a2);
                skp = !fc1.is_const() ? prove_sub(fc1, need - 2, depth + 1) : SubProof{};
                if (skp.step_id >= 0) skm = 1;
                else {
                    skp = !fnn.is_const() ? prove_sub(fnn, need - 1, depth + 1) : SubProof{};
                    if (skp.step_id >= 0) skm = 2; else continue;
                }
            }
            CNF fnn = (a1 == 0 ? f1[v1] : f0[v1]).restrict_var(v2, 1 - a2);
            if (!fnn.is_const()) { auto ch = prove_sub(fnn, need - 2, depth + 1); if (ch.step_id >= 0) return emit_canon(cf, need, "F1_PAIR_NN", {v1, a1, f1_pr[p].step_id, v2, a2, f1_pr[q].step_id, skm, skp.step_id, ch.step_id}, {f1_pr[p].cmap, f1_pr[q].cmap, skp.cmap, move(ch.cmap)}); }
            CNF fcn = fc1.restrict_var(v2, 1 - a2);
            if (!fcn.is_const()) { auto ch = prove_sub(fcn, need - 3, depth + 1); if (ch.step_id >= 0) return emit_canon(cf, need, "F1_PAIR_CN", {v1, a1, f1_pr[p].step_id, v2, a2, f1_pr[q].step_id, skm, skp.step_id, ch.step_id}, {f1_pr[p].cmap, f1_pr[q].cmap, skp.cmap, move(ch.cmap)}); }
            CNF fnc = (a1 == 0 ? f1[v1] : f0[v1]).restrict_var(v2, a2);
            if (!fnc.is_const()) { auto ch = prove_sub(fnc, need - 3, depth + 1); if (ch.step_id >= 0) return emit_canon(cf, need, "F1_PAIR_NC", {v1, a1, f1_pr[p].step_id, v2, a2, f1_pr[q].step_id, skm, skp.step_id, ch.step_id}, {f1_pr[p].cmap, f1_pr[q].cmap, skp.cmap, move(ch.cmap)}); }
            if (fc1.depends_on(v2) && fc2.depends_on(v1)) {
                CNF fcc = fc1.restrict_var(v2, a2);
                if (!fc1.is_const() && !fc2.is_const() && !fcc.is_const()) {
                    auto c1 = prove_sub(fc1, need - 3, depth + 1);
                    if (c1.step_id >= 0) {
                        auto c2 = prove_sub(fc2, need - 3, depth + 1);
                        if (c2.step_id >= 0) {
                            auto cc = prove_sub(fcc, need - 4, depth + 1);
                            if (cc.step_id >= 0) return emit_canon(cf, need, "F1_PAIR_CC", {v1, a1, f1_pr[p].step_id, v2, a2, f1_pr[q].step_id, skm, skp.step_id, c1.step_id, c2.step_id, cc.step_id}, {f1_pr[p].cmap, f1_pr[q].cmap, skp.cmap, move(c1.cmap), move(c2.cmap), move(cc.cmap)});
                        }
                    }
                }
            }
        }
        struct Quad { int x, y, a, b; };
        vector<Quad> quads; quads.reserve(2 * n * (n - 1));
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
            for (int a = 0; a <= 1; a++) for (int b = 0; b <= 1; b++) quads.push_back({i, j, a, b});
        sort(quads.begin(), quads.end(), [&](const Quad& q1, const Quad& q2) {
            return (q1.a + q1.b) * 100 + vdeg[q1.x] + vdeg[q1.y] > (q2.a + q2.b) * 100 + vdeg[q2.x] + vdeg[q2.y];
        });
        struct QRes { int kmode = 0, cv_k = -1, dv_k = -1; SubProof s1, s2, s3; };
        vector<QRes> qres(quads.size());
        atomic<bool> fg_ok{true};
        auto solve_quad = [&](size_t qi) {
            if (!fg_ok.load(memory_order_relaxed)) return;
            auto [x, y, a, b] = quads[qi];
            const CNF& fxc = (a == 0 ? f0[x] : f1[x]);
            const CNF& fxnc = (a == 0 ? f1[x] : f0[x]);
            const CNF& fyc = (b == 0 ? f0[y] : f1[y]);
            const CNF& fync = (b == 0 ? f1[y] : f0[y]);
            int dy = fxc.depends_on(y) ? 2 : 1, dx = fyc.depends_on(x) ? 2 : 1;
            QRes r;
            if (!fxc.is_const()) { r.s1 = prove_sub(fxc, need - (dx + 1), depth + 1); if (r.s1.step_id >= 0) r.kmode = 1; }
            if (!r.kmode && !fyc.is_const()) { r.s1 = prove_sub(fyc, need - (dy + 1), depth + 1); if (r.s1.step_id >= 0) r.kmode = 2; }
            if (!r.kmode && dx == 2 && !fxnc.is_const()) { r.s1 = prove_sub(fxnc, need - 2, depth + 1); if (r.s1.step_id >= 0) r.kmode = 3; }
            if (!r.kmode && dy == 2 && !fync.is_const()) { r.s1 = prove_sub(fync, need - 2, depth + 1); if (r.s1.step_id >= 0) r.kmode = 4; }
            if (!r.kmode && dx == 2 && !fxc.is_const() && !fxnc.is_const()) {
                r.s1 = prove_sub(fxc, need - 4, depth + 1);
                if (r.s1.step_id >= 0) { r.s2 = prove_sub(fxnc, need - 3, depth + 1); if (r.s2.step_id >= 0) r.kmode = 5; }
            }
            if (!r.kmode && dy == 2 && !fyc.is_const() && !fync.is_const()) {
                r.s1 = prove_sub(fyc, need - 4, depth + 1);
                if (r.s1.step_id >= 0) { r.s2 = prove_sub(fync, need - 3, depth + 1); if (r.s2.step_id >= 0) r.kmode = 6; }
            }
            if (!r.kmode && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const()) {
                r.s1 = prove_sub(fxnc, need - 3, depth + 1);
                if (r.s1.step_id >= 0) {
                    r.s2 = prove_sub(fync, need - 3, depth + 1);
                    if (r.s2.step_id >= 0) {
                        CNF fab = fxc.restrict_var(y, 1 - b), fba = fxnc.restrict_var(y, b);
                        if (!fab.is_const()) { r.s3 = prove_sub(fab, need - 5, depth + 1); if (r.s3.step_id >= 0) r.kmode = 7; }
                        if (!r.kmode && !fba.is_const()) { r.s3 = prove_sub(fba, need - 5, depth + 1); if (r.s3.step_id >= 0) r.kmode = 8; }
                    }
                }
            }
            if (!r.kmode && dx + dy >= 3) {
                for (int cv = 0; cv <= 1 && !r.kmode; cv++) {
                    const CNF& fc = cv == 0 ? f0[x] : f1[x]; if (fc.is_const()) continue;
                    for (int dv = 0; dv <= 1 && !r.kmode; dv++) {
                        CNF fcd = fc.restrict_var(y, dv);
                        if (!fcd.is_const()) {
                            r.s1 = prove_sub(fcd, need - (dx + dy), depth + 1);
                            if (r.s1.step_id >= 0) { r.kmode = 9; r.cv_k = cv; r.dv_k = dv; }
                        }
                    }
                }
            }
            if (!r.kmode) fg_ok.store(false, memory_order_relaxed);
            else qres[qi] = move(r);
        };
        if (depth <= 1 && !omp_in_parallel()) {
            #pragma omp parallel for schedule(dynamic, 1)
            for (size_t qi = 0; qi < quads.size(); qi++) solve_quad(qi);
        } else {
            for (size_t qi = 0; qi < quads.size(); qi++) {
                solve_quad(qi); if (!fg_ok.load(memory_order_relaxed)) break;
            }
        }
        if (fg_ok.load()) {
            vector<int> fg_args; vector<vector<int>> fg_cmaps;
            for (size_t qi = 0; qi < quads.size(); qi++) {
                auto [x, y, a, b] = quads[qi]; auto& r = qres[qi];
                fg_args.insert(fg_args.end(), {x, y, a, b, r.kmode});
                if (r.kmode <= 4) { fg_args.push_back(r.s1.step_id); fg_cmaps.push_back(move(r.s1.cmap)); }
                else if (r.kmode <= 6) { fg_args.insert(fg_args.end(), {r.s1.step_id, r.s2.step_id}); fg_cmaps.push_back(move(r.s1.cmap)); fg_cmaps.push_back(move(r.s2.cmap)); }
                else if (r.kmode <= 8) { fg_args.insert(fg_args.end(), {r.s1.step_id, r.s2.step_id, r.s3.step_id}); fg_cmaps.push_back(move(r.s1.cmap)); fg_cmaps.push_back(move(r.s2.cmap)); fg_cmaps.push_back(move(r.s3.cmap)); }
                else { fg_args.insert(fg_args.end(), {r.cv_k, r.dv_k, r.s1.step_id}); fg_cmaps.push_back(move(r.s1.cmap)); }
            }
            return emit_canon(cf, need, "FIRST_GATE", move(fg_args), move(fg_cmaps));
        }
        mark_fail(cf, need); return -1;
    }

    int export_concrete_cert(const string& path, const string& name, const CNF& root_f, int root_need, const SubProof& root_sp) {
        struct OutStep { int need; vector<uint64_t> clauses; string rule; vector<int> args; };
        vector<OutStep> out_steps;
        struct InstKey { int cstep_id; vector<int> vmap; bool operator==(const InstKey& o) const { return cstep_id == o.cstep_id && vmap == o.vmap; } };
        struct InstHash { size_t operator()(const InstKey& k) const { size_t h = splitmix64(k.cstep_id); for (int x : k.vmap) h ^= splitmix64(x + h); return h; } };
        unordered_map<InstKey, int, InstHash> inst_memo;
        auto compose = [&](const vector<int>& pm, const vector<int>& cm) { vector<int> r(cm.size()); for (size_t i = 0; i < cm.size(); i++) r[i] = pm[cm[i]]; return r; };
        auto map_cls = [&](const vector<uint64_t>& ccls, const vector<int>& vm) {
            CNF t; t.clauses.reserve(ccls.size());
            for (uint64_t c : ccls) { uint64_t nc = 0, x = c; while (x) { int v = __builtin_ctzll(x); x &= x - 1; nc |= 1ULL << vm[v]; } t.clauses.push_back(nc); }
            t.normalize(); return t.clauses;
        };
        function<int(int, const vector<int>&)> inst = [&](int cid, const vector<int>& vmap) -> int {
            InstKey ik{cid, vmap}; auto it = inst_memo.find(ik); if (it != inst_memo.end()) return it->second;
            const CanonStep& cs = csteps[cid];
            vector<uint64_t> ccls = map_cls(cs.clauses, vmap); vector<int> cargs;
            if (cs.rule == "TRIV" || cs.rule == "ESS" || cs.rule == "NON_RO") {}
            else if (cs.rule == "PIN_1") cargs = {vmap[cs.args[0]], cs.args[1], inst(cs.args[2], compose(vmap, cs.child_maps[0]))};
            else if (cs.rule == "SPLIT_2") cargs = {vmap[cs.args[0]], inst(cs.args[1], compose(vmap, cs.child_maps[0])), inst(cs.args[2], compose(vmap, cs.child_maps[1]))};
            else if (cs.rule == "F1_PAIR_NN" || cs.rule == "F1_PAIR_CN" || cs.rule == "F1_PAIR_NC") {
                int skm = cs.args[6], sks = skm > 0 ? inst(cs.args[7], compose(vmap, cs.child_maps[2])) : -1;
                cargs = {vmap[cs.args[0]], cs.args[1], inst(cs.args[2], compose(vmap, cs.child_maps[0])),
                         vmap[cs.args[3]], cs.args[4], inst(cs.args[5], compose(vmap, cs.child_maps[1])),
                         skm, sks, inst(cs.args[8], compose(vmap, cs.child_maps[3]))};
            } else if (cs.rule == "F1_PAIR_CC") {
                int skm = cs.args[6], sks = skm > 0 ? inst(cs.args[7], compose(vmap, cs.child_maps[2])) : -1;
                cargs = {vmap[cs.args[0]], cs.args[1], inst(cs.args[2], compose(vmap, cs.child_maps[0])),
                         vmap[cs.args[3]], cs.args[4], inst(cs.args[5], compose(vmap, cs.child_maps[1])),
                         skm, sks, inst(cs.args[8], compose(vmap, cs.child_maps[3])),
                         inst(cs.args[9], compose(vmap, cs.child_maps[4])), inst(cs.args[10], compose(vmap, cs.child_maps[5]))};
            } else if (cs.rule == "FIRST_GATE") {
                size_t p = 0, mp = 0;
                while (p < cs.args.size()) {
                    int x = vmap[cs.args[p]], y = vmap[cs.args[p+1]], a = cs.args[p+2], b = cs.args[p+3], km = cs.args[p+4];
                    bool swp = (x > y); if (swp) { swap(x, y); swap(a, b); }
                    if (km <= 4) {
                        int s1 = inst(cs.args[p+5], compose(vmap, cs.child_maps[mp++]));
                        int nkm = swp ? (km == 1 ? 2 : km == 2 ? 1 : km == 3 ? 4 : 3) : km;
                        cargs.insert(cargs.end(), {x, y, a, b, nkm, s1}); p += 6;
                    } else if (km <= 6) {
                        int s1 = inst(cs.args[p+5], compose(vmap, cs.child_maps[mp++]));
                        int s2 = inst(cs.args[p+6], compose(vmap, cs.child_maps[mp++]));
                        cargs.insert(cargs.end(), {x, y, a, b, swp ? (km == 5 ? 6 : 5) : km, s1, s2}); p += 7;
                    } else if (km <= 8) {
                        int s1 = inst(cs.args[p+5], compose(vmap, cs.child_maps[mp++]));
                        int s2 = inst(cs.args[p+6], compose(vmap, cs.child_maps[mp++]));
                        int s3 = inst(cs.args[p+7], compose(vmap, cs.child_maps[mp++]));
                        if (swp) swap(s1, s2);
                        cargs.insert(cargs.end(), {x, y, a, b, swp ? (km == 7 ? 8 : 7) : km, s1, s2, s3}); p += 8;
                    } else {
                        int cv = cs.args[p+5], dv = cs.args[p+6], s1 = inst(cs.args[p+7], compose(vmap, cs.child_maps[mp++]));
                        if (swp) swap(cv, dv);
                        cargs.insert(cargs.end(), {x, y, a, b, 9, cv, dv, s1}); p += 8;
                    }
                }
            }
            int oid = (int)out_steps.size();
            out_steps.push_back({cs.need, move(ccls), cs.rule, move(cargs)});
            inst_memo[ik] = oid; return oid;
        };
        int rid = inst(root_sp.step_id, root_sp.cmap);
        if (out_steps[rid].need > root_need) out_steps[rid].need = root_need;
        assert(out_steps[rid].clauses == root_f.clauses);
        ofstream out(path);
        out << "CERT " << name << " " << out_steps.size() << "\n";
        for (size_t i = 0; i < out_steps.size(); i++) {
            const auto& st = out_steps[i];
            out << i << " " << st.need << " " << st.clauses.size();
            for (uint64_t c : st.clauses) out << " " << c;
            out << " " << st.rule;
            for (int a : st.args) out << " " << a;
            out << "\n";
        }
        return (int)out_steps.size();
    }
};

CNF make_graph(int n, const vector<pair<int,int>>& edges, uint64_t sw) {
    CNF f; vector<uint64_t> cls(n, 0); int vid = 0;
    for (int u = 0; u < n; u++) if ((sw >> u) & 1ULL) cls[u] |= 1ULL << vid++;
    for (auto [u, v] : edges) { cls[u] |= 1ULL << vid; cls[v] |= 1ULL << vid; vid++; }
    f.clauses = cls; f.normalize(); return f;
}

int max_matching(int n, const vector<pair<int,int>>& edges) {
    vector<int> dp(1 << n, 0);
    for (int mask = 0; mask < (1 << n); mask++) {
        for (auto [u, v] : edges) {
            if (!((mask >> u) & 1) && !((mask >> v) & 1)) {
                int nm = mask | (1 << u) | (1 << v);
                dp[nm] = max(dp[nm], dp[mask] + 1);
            }
        }
    }
    return *max_element(dp.begin(), dp.end());
}

bool is_pseudoforest(int n, const vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    vector<int> vis(n, 0);
    for (int s = 0; s < n; s++) if (!vis[s]) {
        int vc = 0, ec = 0; queue<int> q; q.push(s); vis[s] = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop(); vc++; ec += (int)adj[u].size();
            for (int w : adj[u]) if (!vis[w]) { vis[w] = 1; q.push(w); }
        }
        if (ec / 2 > vc) return false;
    }
    return true;
}

bool peel_step(int& n, vector<pair<int,int>>& edges) {
    vector<vector<int>> adj(n);
    for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    for (int u = 0; u < n; u++) if (adj[u].empty()) {
        vector<pair<int,int>> ne;
        for (auto [a, b] : edges) ne.push_back({a > u ? a - 1 : a, b > u ? b - 1 : b});
        n--; edges = move(ne); return true;
    }
    for (int u = 0; u < n; u++) {
        int leaf_cnt = 0, non_leaf = 0;
        for (int w : adj[u]) { if (adj[w].size() == 1) leaf_cnt++; else non_leaf++; }
        if (leaf_cnt >= 1 && non_leaf <= 1) {
            vector<int> drop(n, 0); drop[u] = 1;
            for (int w : adj[u]) if (adj[w].size() == 1) drop[w] = 1;
            vector<int> remap(n, -1); int nn = 0;
            for (int i = 0; i < n; i++) if (!drop[i]) remap[i] = nn++;
            vector<pair<int,int>> ne;
            for (auto [a, b] : edges) if (!drop[a] && !drop[b]) ne.push_back({remap[a], remap[b]});
            n = nn; edges = move(ne); return true;
        }
    }
    return false;
}

Key graph_key(int n, const vector<pair<int,int>>& edges) {
    return Key{canonicalize_cnf(make_graph(n, edges, (1ULL << n) - 1)).cf.clauses};
}

void export_closure_bundle(const string& prefix, const string& outdir, int rn, vector<pair<int,int>> redges, bool allow_peel) {
    system(("mkdir -p " + outdir).c_str());
    struct Node {
        int id, n;
        vector<pair<int,int>> edges;
        int phi, nu;
        string method; // DIRECT, THM5, THM5B, PEEL_THM1, PSEUDOFOREST
        string cert_file;
        int cert_need = 0, cert_steps = 0;
        vector<int> edge_children;
        vector<int> vert_children;
        int peel_child = -1;
    };
    vector<Node> nodes_list;
    unordered_map<Key, int, KeyHash> k2id;
    auto get_or_add = [&](int n, const vector<pair<int,int>>& e) -> int {
        Key k = graph_key(n, e);
        auto it = k2id.find(k);
        if (it != k2id.end()) return it->second;
        int id = (int)nodes_list.size();
        k2id[k] = id;
        int nu = max_matching(n, e);
        int phi = 2 * (int)e.size() + n - 1 - nu;
        nodes_list.push_back({id, n, e, phi, nu, "", "", 0, 0, {}, {}, -1});
        return id;
    };

    get_or_add(rn, redges);
    cout << "\n=== EXPORTING CLOSURE BUNDLE: " << prefix << " (V=" << rn << ", E=" << redges.size()
         << ", Phi=" << nodes_list[0].phi << ") ===\n" << flush;

    for (size_t idx = 0; idx < nodes_list.size(); idx++) {
        int n = nodes_list[idx].n;
        auto edges = nodes_list[idx].edges;
        int E = (int)edges.size(), nu = nodes_list[idx].nu, phi = nodes_list[idx].phi;

        if (allow_peel) {
            if (is_pseudoforest(n, edges)) {
                nodes_list[idx].method = "PSEUDOFOREST";
                continue;
            }
            int pn = n; auto pe = edges;
            if (peel_step(pn, pe)) {
                while (peel_step(pn, pe)) {}
                nodes_list[idx].method = "PEEL_THM1";
                if (pn == 0 || is_pseudoforest(pn, pe)) {
                    nodes_list[idx].method = "PSEUDOFOREST"; // completely peels to pseudoforest/empty!
                } else {
                    int cid = get_or_add(pn, pe);
                    nodes_list[idx].peel_child = cid;
                }
                continue;
            }
        }

        vector<int> deg(n, 0);
        for (auto [u, v] : edges) { deg[u]++; deg[v]++; }
        int mindeg = *min_element(deg.begin(), deg.end());

        bool done = false;
        // Try DIRECT if small (<= 19 vars) or mindeg < 2
        if (mindeg < 2 || n + E <= 19) {
            SymCertSolver s(300000);
            CNF f = make_graph(n, edges, (1ULL << n) - 1);
            auto sp = s.prove_sub(f, phi, 0);
            if (sp.step_id >= 0) {
                string cname = prefix + "_n" + to_string(idx) + "_direct";
                int ns = s.export_concrete_cert(outdir + "/" + cname + ".cert", cname, f, phi, sp);
                nodes_list[idx].method = "DIRECT";
                nodes_list[idx].cert_file = cname + ".cert";
                nodes_list[idx].cert_need = phi;
                nodes_list[idx].cert_steps = ns;
                cout << "  [DIRECT n" << idx << "] V=" << n << " E=" << E << " Phi=" << phi << " steps=" << ns << "\n" << flush;
                done = true;
            }
        }
        // Try THM5
        if (!done && mindeg >= 2) {
            int need_cov = 2 * E - 2 - nu;
            SymCertSolver s(300000);
            CNF f = make_graph(n, edges, 0);
            auto sp = s.prove_sub(f, need_cov, 0);
            if (sp.step_id >= 0) {
                string cname = prefix + "_n" + to_string(idx) + "_cov";
                int ns = s.export_concrete_cert(outdir + "/" + cname + ".cert", cname, f, need_cov, sp);
                nodes_list[idx].method = "THM5";
                nodes_list[idx].cert_file = cname + ".cert";
                nodes_list[idx].cert_need = need_cov;
                nodes_list[idx].cert_steps = ns;
                set<int> ech;
                for (size_t i = 0; i < edges.size(); i++) {
                    vector<pair<int,int>> ne;
                    for (size_t j = 0; j < edges.size(); j++) if (j != i) ne.push_back(edges[j]);
                    ech.insert(get_or_add(n, ne));
                }
                nodes_list[idx].edge_children.assign(ech.begin(), ech.end());
                cout << "  [THM5   n" << idx << "] V=" << n << " E=" << E << " COVER>=" << need_cov
                     << " steps=" << ns << " | e_orbits=" << ech.size() << "\n" << flush;
                done = true;
            }
        }
        // Try THM5B
        if (!done && mindeg >= 2) {
            bool vc_ok = true;
            vector<pair<int, vector<pair<int,int>>>> vd;
            for (int u = 0; u < n; u++) {
                vector<pair<int,int>> ve;
                for (auto [a, b] : edges) if (a != u && b != u) ve.push_back({a > u ? a - 1 : a, b > u ? b - 1 : b});
                if (deg[u] - (nu - max_matching(n - 1, ve)) > 3) { vc_ok = false; break; }
                vd.push_back({n - 1, move(ve)});
            }
            if (vc_ok) {
                int need_cov = 2 * E - 3 - nu;
                SymCertSolver s(300000);
                CNF f = make_graph(n, edges, 0);
                auto sp = s.prove_sub(f, need_cov, 0);
                if (sp.step_id >= 0) {
                    string cname = prefix + "_n" + to_string(idx) + "_cov5b";
                    int ns = s.export_concrete_cert(outdir + "/" + cname + ".cert", cname, f, need_cov, sp);
                    nodes_list[idx].method = "THM5B";
                    nodes_list[idx].cert_file = cname + ".cert";
                    nodes_list[idx].cert_need = need_cov;
                    nodes_list[idx].cert_steps = ns;
                    set<int> ech, vch;
                    for (size_t i = 0; i < edges.size(); i++) {
                        vector<pair<int,int>> ne;
                        for (size_t j = 0; j < edges.size(); j++) if (j != i) ne.push_back(edges[j]);
                        ech.insert(get_or_add(n, ne));
                    }
                    for (auto& [vn, ve] : vd) vch.insert(get_or_add(vn, ve));
                    nodes_list[idx].edge_children.assign(ech.begin(), ech.end());
                    nodes_list[idx].vert_children.assign(vch.begin(), vch.end());
                    cout << "  [THM5B  n" << idx << "] V=" << n << " E=" << E << " COVER>=" << need_cov
                         << " steps=" << ns << " | e_orb=" << ech.size() << " v_orb=" << vch.size() << "\n" << flush;
                    done = true;
                }
            }
        }
        // Fallback DIRECT
        if (!done) {
            SymCertSolver s(400000);
            CNF f = make_graph(n, edges, (1ULL << n) - 1);
            auto sp = s.prove_sub(f, phi, 0);
            if (sp.step_id >= 0) {
                string cname = prefix + "_n" + to_string(idx) + "_direct";
                int ns = s.export_concrete_cert(outdir + "/" + cname + ".cert", cname, f, phi, sp);
                nodes_list[idx].method = "DIRECT";
                nodes_list[idx].cert_file = cname + ".cert";
                nodes_list[idx].cert_need = phi;
                nodes_list[idx].cert_steps = ns;
                cout << "  [DIRECT n" << idx << "] V=" << n << " E=" << E << " Phi=" << phi << " steps=" << ns << "\n" << flush;
                done = true;
            }
        }
        if (!done) {
            cerr << "FATAL: Failed to close node " << idx << " (V=" << n << ", E=" << E << ")\n";
            exit(1);
        }
    }

    // Write JSON manifest
    ofstream jf(outdir + "/manifest.json");
    jf << "{\n  \"name\": \"" << prefix << "\",\n  \"nodes\": [\n";
    for (size_t i = 0; i < nodes_list.size(); i++) {
        const auto& nd = nodes_list[i];
        jf << "    {\"id\": " << nd.id << ", \"n\": " << nd.n << ", \"phi\": " << nd.phi << ", \"nu\": " << nd.nu
           << ", \"method\": \"" << nd.method << "\", \"cert_file\": \"" << nd.cert_file << "\", \"cert_need\": " << nd.cert_need
           << ", \"cert_steps\": " << nd.cert_steps << ", \"peel_child\": " << nd.peel_child << ", \"edges\": [";
        for (size_t j = 0; j < nd.edges.size(); j++) {
            if (j) jf << ",";
            jf << "[" << nd.edges[j].first << "," << nd.edges[j].second << "]";
        }
        jf << "], \"edge_children\": [";
        for (size_t j = 0; j < nd.edge_children.size(); j++) { if (j) jf << ","; jf << nd.edge_children[j]; }
        jf << "], \"vert_children\": [";
        for (size_t j = 0; j < nd.vert_children.size(); j++) { if (j) jf << ","; jf << nd.vert_children[j]; }
        jf << "]}" << (i + 1 < nodes_list.size() ? "," : "") << "\n";
    }
    jf << "  ]\n}\n";
    cout << "BUNDLE " << prefix << " EXPORTED: " << nodes_list.size() << " total closure nodes.\n" << flush;
}

int main() {
    string base = "certs_batch2";
    vector<pair<int,int>> q3;
    for (int u = 0; u < 8; u++) for (int b = 0; b < 3; b++) { int v = u ^ (1 << b); if (u < v) q3.push_back({u, v}); }
    auto q3_sd = q3; q3_sd.push_back({0, 7});
    auto q3_fd = q3; q3_fd.push_back({0, 3});
    vector<pair<int,int>> pet;
    for (int i = 0; i < 5; i++) {
        pet.push_back({i, (i + 1) % 5}); pet.push_back({i, 5 + i}); pet.push_back({5 + i, 5 + (i + 2) % 5});
    }

    export_closure_bundle("Q3_sdiag", base + "/Q3_sdiag", 8, q3_sd, false);
    export_closure_bundle("Q3_fdiag", base + "/Q3_fdiag", 8, q3_fd, false);
    export_closure_bundle("Petersen", base + "/Petersen", 10, pet, true);
    return 0;
}
