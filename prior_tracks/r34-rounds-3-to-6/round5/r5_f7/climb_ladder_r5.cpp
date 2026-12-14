#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// ============================================================================
// R34 Round-5 Finite Ladder Climber & Standalone v4 JSONL Certificate Emitter
//   - 100% SOUND (exact check_e2 for ALL n >= 4, ZERO shortcuts!)
//   - Every emitted JSONL certificate uses ONLY verify_cert_v4.py atomic rules!
//   - Key Round-5 accelerations:
//     1. Generalized Star-Tail & Direct H_m(G) Atomic Expansion (works even without x_{v1} or x_{v2}!)
//     2. Atomic 8-node Universal Theorem U Rung Expansion (+7 with pend=+3, unconditional +6!)
//     3. WL-signature + exact isomorphism lookup into shared immutable ProofStore
//     4. General F1_SEMANTIC_CASCADE (r=3,4) in search loop
//     5. 12-thread OpenMP parallel orbit + 2-level FG + hard-pair solver with exact DAG merge
// ============================================================================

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

// Exact Edmonds Blossom Maximum Matching on clause-intersection graph (m <= 64) ->
// 100% SOUND upper bound B(f) <= B_mon(f) <= sum_c |c| - 1 - nu(clause_graph) for ANY normalized monotone CNF!
int ub_match_cnf(const CNF& f) {
    if (f.is_const()) return 0;
    int m = (int)f.clauses.size();
    int sum_len = 0;
    for (uint64_t c : f.clauses) sum_len += __builtin_popcountll(c);
    if (m <= 1) return max(0, sum_len - 1);
    if (m > 64) return sum_len - 1;
    // Build adjacency list of clauses sharing at least one variable
    uint64_t adj[64] = {0};
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++)
            if (f.clauses[i] & f.clauses[j]) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
    int match[64], p[64], base[64], q[64];
    bool used[64], blossom[64];
    fill(match, match + m, -1);
    // Greedy initial matching for speed
    for (int i = 0; i < m; i++) if (match[i] == -1) {
        uint64_t t = adj[i];
        while (t) {
            int j = __builtin_ctzll(t); t &= t - 1;
            if (match[j] == -1) { match[i] = j; match[j] = i; break; }
        }
    }
    auto lca = [&](int a, int b) {
        bool u[64] = {false};
        while (true) {
            a = base[a]; u[a] = true;
            if (match[a] == -1) break;
            a = p[match[a]];
        }
        while (true) {
            b = base[b];
            if (u[b]) return b;
            b = p[match[b]];
        }
    };
    auto mark_path = [&](int v, int b, int children) {
        while (base[v] != b) {
            blossom[base[v]] = blossom[base[match[v]]] = true;
            p[v] = children; children = match[v]; v = p[match[v]];
        }
    };
    auto find_path = [&](int root) -> int {
        fill(used, used + m, false);
        fill(p, p + m, -1);
        for (int i = 0; i < m; i++) base[i] = i;
        used[root] = true;
        int qh = 0, qt = 0; q[qt++] = root;
        while (qh < qt) {
            int v = q[qh++];
            uint64_t t = adj[v];
            while (t) {
                int to = __builtin_ctzll(t); t &= t - 1;
                if (base[v] == base[to] || match[v] == to) continue;
                if (to == root || (match[to] != -1 && p[match[to]] != -1)) {
                    int curbase = lca(v, to);
                    fill(blossom, blossom + m, false);
                    mark_path(v, curbase, to);
                    mark_path(to, curbase, v);
                    for (int i = 0; i < m; i++) if (blossom[base[i]]) {
                        base[i] = curbase;
                        if (!used[i]) { used[i] = true; q[qt++] = i; }
                    }
                } else if (p[to] == -1) {
                    p[to] = v;
                    if (match[to] == -1) return to;
                    to = match[to]; used[to] = true; q[qt++] = to;
                }
            }
        }
        return -1;
    };
    for (int i = 0; i < m; i++) if (match[i] == -1) {
        int v = find_path(i);
        while (v != -1) {
            int pv = p[v], ppv = match[pv];
            match[v] = pv; match[pv] = v; v = ppv;
        }
    }
    int nu = 0;
    for (int i = 0; i < m; i++) if (match[i] > i) nu++;
    return sum_len - 1 - nu;
}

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

uint64_t wl_sig(const CNF& f) {
    int nc = (int)f.clauses.size();
    int vars[64], nv = 0; uint64_t em = f.ess_mask;
    while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
    uint64_t vc[64], cc[64];
    for (int i = 0; i < nv; i++) {
        int d = 0; uint64_t b = 1ULL << vars[i];
        for (int j = 0; j < nc; j++) if (f.clauses[j] & b) d++;
        vc[i] = 0x100000001b3ULL * (d + 17);
    }
    for (int j = 0; j < nc; j++) cc[j] = 0x517cc1b727220a95ULL * (__builtin_popcountll(f.clauses[j]) + 31);
    for (int r = 0; r < 3; r++) {
        uint64_t nvc[64], ncc[64];
        for (int i = 0; i < nv; i++) {
            uint64_t s1 = 0, s2 = 0, b = 1ULL << vars[i];
            for (int j = 0; j < nc; j++) if (f.clauses[j] & b) { s1 += cc[j]; s2 ^= (cc[j] * 0x9e3779b97f4a7c15ULL); }
            nvc[i] = vc[i] ^ (s1 + (s2 << 7) + (s2 >> 3));
        }
        for (int j = 0; j < nc; j++) {
            uint64_t s1 = 0, s2 = 0;
            for (int i = 0; i < nv; i++) if (f.clauses[j] & (1ULL << vars[i])) { s1 += vc[i]; s2 ^= (vc[i] * 0xbf58476d1ce4e5b9ULL); }
            ncc[j] = cc[j] ^ (s1 + (s2 << 11) + (s2 >> 5));
        }
        memcpy(vc, nvc, sizeof(uint64_t) * nv); memcpy(cc, ncc, sizeof(uint64_t) * nc);
    }
    uint64_t h = ((uint64_t)nv << 40) ^ ((uint64_t)nc << 24);
    for (int i = 0; i < nv; i++) h += vc[i] * 0x94d049bb133111ebULL;
    for (int j = 0; j < nc; j++) h ^= cc[j] * 0x2545F4914F6CDD1DULL;
    return h;
}

// Find exact isomorphism mapping essential vars of `a` to essential vars of `b`!
bool cnf_isomorphic_perm(const CNF& a, const CNF& b, vector<pair<int,int>>& out_perm, int call_cap = 15000) {
    if (a.clauses.size() != b.clauses.size() || a.num_ess() != b.num_ess()) return false;
    int nv = a.num_ess(), nc = (int)a.clauses.size();
    if (nv == 0) { out_perm.clear(); return a.clauses == b.clauses; }
    int va[64], vb[64], ka = 0, kb = 0;
    uint64_t ema = a.ess_mask, emb = b.ess_mask;
    while (ema) { va[ka++] = __builtin_ctzll(ema); ema &= ema - 1; }
    while (emb) { vb[kb++] = __builtin_ctzll(emb); emb &= emb - 1; }
    auto get_colors = [&](const CNF& f, const int* vs, uint64_t* vc, uint64_t* cc) {
        for (int i = 0; i < nv; i++) {
            int d = 0; uint64_t bit = 1ULL << vs[i];
            for (int j = 0; j < nc; j++) if (f.clauses[j] & bit) d++;
            vc[i] = 0x100000001b3ULL * (d + 17);
        }
        for (int j = 0; j < nc; j++) cc[j] = 0x517cc1b727220a95ULL * (__builtin_popcountll(f.clauses[j]) + 31);
        for (int r = 0; r < 4; r++) {
            uint64_t nvc[64], ncc[64];
            for (int i = 0; i < nv; i++) {
                uint64_t s1 = 0, s2 = 0, bit = 1ULL << vs[i];
                for (int j = 0; j < nc; j++) if (f.clauses[j] & bit) { s1 += cc[j]; s2 ^= (cc[j] * 0x9e3779b97f4a7c15ULL); }
                nvc[i] = vc[i] ^ (s1 + (s2 << 7) + (s2 >> 3));
            }
            for (int j = 0; j < nc; j++) {
                uint64_t s1 = 0, s2 = 0;
                for (int i = 0; i < nv; i++) if (f.clauses[j] & (1ULL << vs[i])) { s1 += vc[i]; s2 ^= (vc[i] * 0xbf58476d1ce4e5b9ULL); }
                ncc[j] = cc[j] ^ (s1 + (s2 << 11) + (s2 >> 5));
            }
            memcpy(vc, nvc, sizeof(uint64_t) * nv); memcpy(cc, ncc, sizeof(uint64_t) * nc);
        }
    };
    uint64_t vca[64], cca[64], vcb[64], ccb[64];
    get_colors(a, va, vca, cca); get_colors(b, vb, vcb, ccb);
    uint64_t ca[64] = {0}, cb[64] = {0};
    vector<uint64_t> ca_v(nc, 0), cb_v(nc, 0);
    for (int j = 0; j < nc; j++) for (int i = 0; i < nv; i++) {
        if (a.clauses[j] & (1ULL << va[i])) ca_v[j] |= 1ULL << i;
        if (b.clauses[j] & (1ULL << vb[i])) cb_v[j] |= 1ULL << i;
    }
    unordered_map<uint64_t, vector<int>> b_by_col;
    for (int i = 0; i < nv; i++) b_by_col[vcb[i]].push_back(i);
    for (int i = 0; i < nv; i++) if (!b_by_col.count(vca[i])) return false;
    // Also check color multiplicities match
    unordered_map<uint64_t, int> a_cnt;
    for (int i = 0; i < nv; i++) a_cnt[vca[i]]++;
    for (auto& [col, cnt] : a_cnt) if ((int)b_by_col[col].size() != cnt) return false;

    vector<int> order(nv); iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int x, int y) { return b_by_col[vca[x]].size() < b_by_col[vca[y]].size(); });
    int vmap[64]; fill(vmap, vmap + 64, -1); uint64_t used_b = 0;
    unordered_set<uint64_t> bset(cb_v.begin(), cb_v.end());
    int calls = 0;
    function<bool(int)> dfs = [&](int idx) -> bool {
        if (++calls > call_cap) return false;
        if (idx == nv) {
            for (int j = 0; j < nc; j++) {
                uint64_t mapped = 0, t = ca_v[j];
                while (t) { int u = __builtin_ctzll(t); t &= t - 1; mapped |= 1ULL << vmap[u]; }
                if (!bset.count(mapped)) return false;
            }
            return true;
        }
        int u = order[idx];
        for (int v : b_by_col[vca[u]]) {
            if ((used_b >> v) & 1ULL) continue;
            bool ok = true;
            for (int k = 0; k < idx; k++) {
                int u2 = order[k], v2 = vmap[u2], sa = 0, sb = 0;
                uint64_t ma = (1ULL << u) | (1ULL << u2), mb = (1ULL << v) | (1ULL << v2);
                for (int j = 0; j < nc; j++) { if ((ca_v[j] & ma) == ma) sa++; if ((cb_v[j] & mb) == mb) sb++; }
                if (sa != sb) { ok = false; break; }
            }
            if (!ok) continue;
            vmap[u] = v; used_b |= 1ULL << v;
            if (dfs(idx + 1)) return true;
            vmap[u] = -1; used_b &= ~(1ULL << v);
        }
        return false;
    };
    if (!dfs(0)) return false;
    out_perm.clear(); out_perm.reserve(nv);
    for (int i = 0; i < nv; i++) out_perm.push_back({va[i], vb[vmap[i]]});
    return true;
}

pair<CNFKey, vector<pair<int,int>>> canon_with_perm(const CNF& f) {
    int vars[64], n = 0; uint64_t em = f.ess_mask;
    while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
    int m = (int)f.clauses.size();
    uint64_t vcolor[64], ccolor[64], inc[64];
    for (int i = 0; i < n; i++) vcolor[i] = 1;
    for (int i = 0; i < m; i++) ccolor[i] = __builtin_popcountll(f.clauses[i]);
    for (int r = 0; r < 3; r++) {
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

struct EmitFail {};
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
    int c1 = -1, c2 = -1, xv1 = -1, e0 = -1;
    vector<pair<int,int>> leaves; // (x_u, e_i)
    CNF base_g;
};

// Generalized Star-Tail & direct H_m(G) detector:
//   - Case A (xv1 != -1): G + K_{1,m}^{tail} (+3m + 2)
//   - Case B (xv1 == -1): direct H_m(G) (+3m + 1), e.g. DDQ_same(5)|_{r0=0} = H_1(DQ_opp(4))!
//   - Works with OR without external bit x_{v2} on c2 (uses PIN_1(e0=0)!)
bool find_star_or_Hm_tail(const CNF& f, StarTailInfo& out) {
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
        if (__builtin_popcountll(cm) < 2) continue;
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
        if (bad || e0 == -1 || leaves.empty()) continue;
        if ((f.clauses[c2] & ~(1ULL << e0)) == 0) continue;
        vector<bool> drop(nc, false); drop[c1] = true; for (int lc : leaf_clauses) drop[lc] = true;
        CNF ng, ng_e0;
        for (int ci = 0; ci < nc; ci++) {
            if (drop[ci]) continue;
            ng_e0.clauses.push_back(f.clauses[ci]);
            ng.clauses.push_back(ci == c2 ? (f.clauses[ci] & ~(1ULL << e0)) : f.clauses[ci]);
        }
        ng_e0.normalize(); ng.normalize();
        if (ng.is_const() || ng_e0.is_const() || !ng_e0.depends_on(e0) || ng_e0.num_ess() < 2) continue;
        if (ng_e0.restrict_var(e0, 0).clauses != ng.clauses) continue;
        out.c1 = c1; out.c2 = c2; out.xv1 = xv1; out.e0 = e0;
        out.leaves = std::move(leaves); out.base_g = std::move(ng);
        return true;
    }
    return false;
}

struct RungUInfo {
    int r = -1, e0 = -1, t = -1, e1 = -1, b = -1;
    CNF T00, Pt, Pb;
};

vector<RungUInfo> find_rung_u_candidates(const CNF& f) {
    vector<RungUInfo> res;
    int nc = (int)f.clauses.size();
    if (nc < 4) return res;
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
    for (int r = 0; r < 64; r++) {
        if (freq[r] != 2) continue;
        int ct = owner1[r], cb = owner2[r];
        if (__builtin_popcountll(f.clauses[ct]) != 3 || __builtin_popcountll(f.clauses[cb]) != 3) continue;
        int e0 = -1, t = -1, e1 = -1, b = -1;
        uint64_t mt = f.clauses[ct] & ~(1ULL << r);
        while (mt) { int v = __builtin_ctzll(mt); mt &= mt - 1; if (freq[v] == 1) e0 = v; else if (freq[v] == 2) t = v; }
        uint64_t mb = f.clauses[cb] & ~(1ULL << r);
        while (mb) { int v = __builtin_ctzll(mb); mb &= mb - 1; if (freq[v] == 1) e1 = v; else if (freq[v] == 2) b = v; }
        if (e0 == -1 || t == -1 || e1 == -1 || b == -1 || t == b) continue;
        int ct2 = (owner1[t] == ct) ? owner2[t] : owner1[t];
        int cb2 = (owner1[b] == cb) ? owner2[b] : owner1[b];
        if (ct2 == cb || cb2 == ct || ct2 == cb2) continue;
        // Derive T00, Pt, Pb via exact restrictions
        CNF f7 = f.restrict_var(e1, 1);
        CNF f6 = f7.restrict_var(b, 0);
        CNF Pt = f6.restrict_var(e0, 0);
        CNF f5 = f.restrict_var(e1, 0);
        CNF f4 = f5.restrict_var(t, 0);
        CNF f3 = f4.restrict_var(e0, 1);
        CNF f2 = f4.restrict_var(e0, 0);
        CNF f1 = f2.restrict_var(r, 1);
        CNF T00 = f1.restrict_var(b, 0);
        if (T00.is_const() || Pt.is_const() || f1.is_const() || !f1.depends_on(b) || f1.num_ess() < 2) continue;
        if (f3.is_const() || !f3.depends_on(r) || f3.num_ess() < 2) continue;
        if (f3.restrict_var(r, 1).clauses != f1.clauses) continue;
        if (f2.clauses.size() < 2 || find(f2.clauses.begin(), f2.clauses.end(), (1ULL << r)) == f2.clauses.end()) continue;
        if (!f5.depends_on(t) || !f7.depends_on(b)) continue;
        CNF Pb = f.restrict_var(e0, 1).restrict_var(t, 0).restrict_var(e1, 0);
        if (Pb.is_const()) continue;
        RungUInfo info; info.r = r; info.e0 = e0; info.t = t; info.e1 = e1; info.b = b;
        info.T00 = std::move(T00); info.Pt = std::move(Pt); info.Pb = std::move(Pb);
        res.push_back(std::move(info));
    }
    return res;
}

// ============================================================================
// Immutable-during-parallel ProofStore (Master DAG)
// ============================================================================
struct ProofStore {
    vector<ProofNode> nodes;
    vector<CNF> node_cnfs; // cached normalized CNF for each node
    unordered_map<CNFKey, int, CNFKeyHash> exact_id;
    unordered_map<uint64_t, vector<int>> by_sig;

    int add_node_direct(ProofNode pn) {
        auto it = exact_id.find(pn.key);
        if (it != exact_id.end() && nodes[it->second].lb >= pn.lb) return it->second;
        int id = (int)nodes.size();
        CNF c; c.clauses = pn.key.clauses; c.normalize();
        uint64_t sig = wl_sig(c);
        exact_id[pn.key] = id;
        by_sig[sig].push_back(id);
        node_cnfs.push_back(std::move(c));
        nodes.push_back(std::move(pn));
        return id;
    }

    ChildRef lookup_iso(const CNF& raw_f, int target) const {
        if (raw_f.is_const()) {
            if (target > 0) return {-1, {}};
            CNFKey k{raw_f.clauses};
            auto it = exact_id.find(k);
            if (it != exact_id.end()) return {it->second, {}};
            return {-1, {}};
        }
        auto [key, perm] = canon_with_perm(raw_f);
        auto it = exact_id.find(key);
        if (it != exact_id.end() && nodes[it->second].lb >= target) return {it->second, std::move(perm)};
        uint64_t sig = wl_sig(raw_f);
        auto sit = by_sig.find(sig);
        if (sit != by_sig.end()) {
            vector<pair<int,int>> iso_p;
            for (int id : sit->second) {
                if (nodes[id].lb >= target && cnf_isomorphic_perm(raw_f, node_cnfs[id], iso_p)) {
                    return {id, std::move(iso_p)};
                }
            }
        }
        return {-1, {}};
    }

    int best_lb_iso(const CNF& raw_f) const {
        int best = -1;
        uint64_t sig = wl_sig(raw_f);
        auto sit = by_sig.find(sig);
        if (sit != by_sig.end()) {
            vector<pair<int,int>> iso_p;
            for (int id : sit->second) {
                if (nodes[id].lb > best && cnf_isomorphic_perm(raw_f, node_cnfs[id], iso_p)) {
                    best = nodes[id].lb;
                }
            }
        }
        return best;
    }
};

// ============================================================================
// Worker CertEmitter (reads shared ProofStore lock-free, writes local_nodes!)
// ============================================================================
struct CertEmitter {
    const ProofStore* base = nullptr;
    int base_size = 0;
    bool monotone = false;
    vector<ProofNode> local_nodes;
    vector<CNF> local_cnfs;
    unordered_map<CNFKey, pair<int, int>, CNFKeyHash> memo; // key -> (node_id, fail_target)
    unordered_map<uint64_t, vector<int>> local_by_sig;
    unordered_map<uint64_t, vector<pair<CNF, int>>> local_fail_sig;
    long long visited = 0, limit = 1500000;
    bool hit_limit = false;

    void attach_base(const ProofStore* b) {
        base = b;
        base_size = b ? (int)b->nodes.size() : 0;
    }
    const ProofNode& get_node(int id) const {
        return (id < base_size) ? base->nodes[id] : local_nodes[id - base_size];
    }
    const CNF& get_cnf(int id) const {
        return (id < base_size) ? base->node_cnfs[id] : local_cnfs[id - base_size];
    }
    int get_lb(int id) const { return get_node(id).lb; }

    int add_node(ProofNode pn) {
        if (base) {
            auto bit = base->exact_id.find(pn.key);
            if (bit != base->exact_id.end() && base->nodes[bit->second].lb >= pn.lb) return bit->second;
        }
        auto& e = memo[pn.key];
        if (e.second == 0) e.second = 1000;
        if (e.first >= 0 && get_lb(e.first) >= pn.lb) return e.first;
        int id = base_size + (int)local_nodes.size();
        CNF c; c.clauses = pn.key.clauses; c.normalize();
        uint64_t sig = wl_sig(c);
        e.first = id;
        local_by_sig[sig].push_back(id);
        local_cnfs.push_back(std::move(c));
        local_nodes.push_back(std::move(pn));
        return id;
    }

    static ChildRef remap_child_to_canon(const vector<pair<int,int>>& parent_r2c, const ChildRef& raw_ch) {
        if (raw_ch.perm.empty()) return {raw_ch.node_id, {}};
        int r2c[64]; fill(r2c, r2c + 64, -1);
        for (auto [rv, cv] : parent_r2c) r2c[rv] = cv;
        vector<pair<int,int>> np; np.reserve(raw_ch.perm.size());
        for (auto [u, dst] : raw_ch.perm) {
            if (r2c[u] < 0) throw EmitFail{};
            np.push_back({r2c[u], dst});
        }
        return {raw_ch.node_id, std::move(np)};
    }
    static int find_in_perm(const vector<pair<int,int>>& p, int raw_v) {
        for (auto [rv, cv] : p) if (rv == raw_v) return cv;
        return -1;
    }

    ChildRef emit_pin1(const CNF& raw_f, int raw_v, int val, const ChildRef& raw_ch) {
        auto [key, perm] = canon_with_perm(raw_f);
        int cv = find_in_perm(perm, raw_v); if (cv < 0) throw EmitFail{};
        ProofNode pn; pn.key = key; pn.lb = get_lb(raw_ch.node_id) + 1;
        pn.rule = "PIN_1"; pn.v = cv; pn.val = val;
        pn.ch0 = remap_child_to_canon(perm, raw_ch);
        return {add_node(std::move(pn)), std::move(perm)};
    }
    ChildRef emit_reduce_unit(const CNF& raw_f, int raw_v, const ChildRef& raw_ch) {
        auto [key, perm] = canon_with_perm(raw_f);
        int cv = find_in_perm(perm, raw_v); if (cv < 0) throw EmitFail{};
        ProofNode pn; pn.key = key; pn.lb = get_lb(raw_ch.node_id) + 1;
        pn.rule = "REDUCE_UNIT"; pn.v = cv;
        pn.ch0 = remap_child_to_canon(perm, raw_ch);
        return {add_node(std::move(pn)), std::move(perm)};
    }
    ChildRef emit_reduce_dup(const CNF& raw_f, int raw_u, int raw_v, const ChildRef& raw_ch) {
        auto [key, perm] = canon_with_perm(raw_f);
        int cu = find_in_perm(perm, raw_u), cv = find_in_perm(perm, raw_v); if (cu < 0 || cv < 0) throw EmitFail{};
        ProofNode pn; pn.key = key; pn.lb = get_lb(raw_ch.node_id) + 1;
        pn.rule = "REDUCE_DUP"; pn.u = cu; pn.v = cv;
        pn.ch0 = remap_child_to_canon(perm, raw_ch);
        return {add_node(std::move(pn)), std::move(perm)};
    }
    ChildRef emit_split2(const CNF& raw_f, int raw_v, const ChildRef& raw_ch0, const ChildRef& raw_ch1) {
        auto [key, perm] = canon_with_perm(raw_f);
        int cv = find_in_perm(perm, raw_v); if (cv < 0) throw EmitFail{};
        ProofNode pn; pn.key = key; pn.lb = min(get_lb(raw_ch0.node_id), get_lb(raw_ch1.node_id)) + 2;
        pn.rule = "SPLIT_2"; pn.v = cv;
        pn.ch0 = remap_child_to_canon(perm, raw_ch0);
        pn.ch1 = remap_child_to_canon(perm, raw_ch1);
        return {add_node(std::move(pn)), std::move(perm)};
    }
    ChildRef emit_f1_sem(const CNF& raw_f, const vector<pair<int,int>>& raw_svars,
                         const vector<ChildRef>& raw_nch, const ChildRef& raw_call, int lb) {
        auto [key, perm] = canon_with_perm(raw_f);
        ProofNode pn; pn.key = key; pn.lb = lb; pn.rule = "F1_SEMANTIC_CASCADE";
        for (auto [rv, a] : raw_svars) { int cv = find_in_perm(perm, rv); if (cv < 0) throw EmitFail{}; pn.sem_vars.push_back({cv, a}); }
        for (const auto& ch : raw_nch) pn.sem_nchildren.push_back(remap_child_to_canon(perm, ch));
        pn.ch0 = remap_child_to_canon(perm, raw_call);
        return {add_node(std::move(pn)), std::move(perm)};
    }

    // Direct recursive O(m) atomic H_m(G) builder given already-proved ChildRef bg for base_g!
    // ZERO calls to prove()!
    ChildRef emit_Hm_atomic_direct(const CNF& hm_raw, int e0, const vector<pair<int,int>>& leaves,
                                   const CNF& base_g, const ChildRef& bg_ref) {
        int m = (int)leaves.size();
        int base_lb = get_lb(bg_ref.node_id);
        int tgt = base_lb + 3 * m + 1;
        if (m == 1) {
            int xu = leaves[0].first, ei = leaves[0].second;
            CNF s0 = hm_raw.restrict_var(xu, 0);
            CNF s0_u = s0.restrict_var(ei, 1);
            // s0_u.restrict_var(e0, 0) == base_g
            ChildRef c_e0 = emit_pin1(s0_u, e0, 0, bg_ref);
            ChildRef ch0 = emit_reduce_unit(s0, ei, c_e0);
            CNF s1 = hm_raw.restrict_var(xu, 1);
            // s1.restrict_var(ei, 1) == s0_u
            ChildRef ch1 = emit_pin1(s1, ei, 1, c_e0);
            return emit_split2(hm_raw, xu, ch0, ch1);
        }
        // m >= 2: F1_SEMANTIC_CASCADE on all m leaves (xu_i, 0)!
        vector<pair<int,int>> svars;
        vector<ChildRef> nch;
        for (int idx = 0; idx < m; idx++) {
            int xu = leaves[idx].first, ei = leaves[idx].second;
            svars.push_back({xu, 0});
            CNF sub_nc = hm_raw.restrict_var(xu, 1);
            vector<pair<int,int>> rem_leaves;
            for (int j = 0; j < m; j++) if (j != idx) rem_leaves.push_back(leaves[j]);
            ChildRef pin_ch = emit_Hm_atomic_direct(sub_nc.restrict_var(ei, 0), e0, rem_leaves, base_g, bg_ref);
            nch.push_back(emit_pin1(sub_nc, ei, 0, pin_ch));
        }
        // fall: restrict all xu_i = 0, then peel m unit clauses {ei_i}, then PIN_1(e0 = 0) -> bg_ref!
        vector<CNF> chain(m + 1);
        chain[0] = hm_raw;
        for (auto [xu, a] : svars) chain[0] = chain[0].restrict_var(xu, a);
        for (int idx = 0; idx < m; idx++) chain[idx + 1] = chain[idx].restrict_var(leaves[idx].second, 1);
        ChildRef cur = emit_pin1(chain[m], e0, 0, bg_ref);
        for (int idx = m - 1; idx >= 0; idx--) cur = emit_reduce_unit(chain[idx], leaves[idx].second, cur);
        return emit_f1_sem(hm_raw, svars, nch, cur, tgt);
    }

    // Direct 8-node atomic Universal Theorem U builder!
    // Given f8 = (r|e0|t)&(r|e1|b)&T(t,b), T00_ref proving T(0,0)>=B0, and Pt_ref proving (r|t)&T(t,0)>=lbPt:
    // produces f8 >= min(B0 + 7, lbPt + 4) in 8 pure v4 nodes!
    ChildRef emit_rung_u_atomic(const CNF& f8, int r, int e0, int t, int e1, int b,
                                const ChildRef& T00_ref, const ChildRef& Pt_ref) {
        CNF f7 = f8.restrict_var(e1, 1);
        CNF f6 = f7.restrict_var(b, 0);
        CNF f5 = f8.restrict_var(e1, 0);
        CNF f4 = f5.restrict_var(t, 0);
        CNF f3 = f4.restrict_var(e0, 1);
        CNF f2 = f4.restrict_var(e0, 0);
        CNF f1 = f2.restrict_var(r, 1);
        ChildRef c1 = emit_pin1(f1, b, 0, T00_ref);
        ChildRef c2 = emit_reduce_unit(f2, r, c1);
        ChildRef c3 = emit_pin1(f3, r, 1, c1);
        ChildRef c4 = emit_split2(f4, e0, c2, c3);
        ChildRef c5 = emit_pin1(f5, t, 0, c4);
        ChildRef c6 = emit_reduce_dup(f6, r, e0, Pt_ref);
        ChildRef c7 = emit_pin1(f7, b, 0, c6);
        return emit_split2(f8, e1, c5, c7);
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

    ChildRef lookup_all_iso(const CNF& raw_f, int target) const {
        if (base) {
            ChildRef r = base->lookup_iso(raw_f, target);
            if (r.node_id >= 0) return r;
        }
        uint64_t sig = wl_sig(raw_f);
        auto sit = local_by_sig.find(sig);
        if (sit != local_by_sig.end()) {
            vector<pair<int,int>> iso_p;
            for (int id : sit->second) {
                if (get_lb(id) >= target && cnf_isomorphic_perm(raw_f, get_cnf(id), iso_p)) {
                    return {id, std::move(iso_p)};
                }
            }
        }
        return {-1, {}};
    }

    bool lookup_fail_iso(const CNF& f, uint64_t sig, int target) const {
        auto it = local_fail_sig.find(sig);
        if (it == local_fail_sig.end()) return false;
        vector<pair<int,int>> dummy;
        for (const auto& [cf, ft] : it->second) {
            if (ft <= target && cnf_isomorphic_perm(f, cf, dummy, 4000)) return true;
        }
        return false;
    }
    void record_fail(const CNFKey& key, const CNF& f, uint64_t sig, int target) {
        if (hit_limit) return;
        memo[key].second = min(memo[key].second, target);
        auto& vec = local_fail_sig[sig];
        if (vec.size() < 16) {
            vector<pair<int,int>> dummy;
            for (auto& [cf, ft] : vec) {
                if (cnf_isomorphic_perm(f, cf, dummy, 4000)) { ft = min(ft, target); return; }
            }
            vec.push_back({f, target});
        }
    }

    ChildRef prove(const CNF& raw_f, int target, bool allow_fg = true) {
        if (hit_limit) return {-1, {}};
        if (raw_f.is_const()) {
            if (target > 0) return {-1, {}};
            ProofNode pn; pn.key = CNFKey{raw_f.clauses}; pn.lb = 0; pn.rule = "BASE_CONST";
            return {add_node(std::move(pn)), {}};
        }
        auto [key, perm] = canon_with_perm(raw_f);
        if (base) {
            auto bit = base->exact_id.find(key);
            if (bit != base->exact_id.end() && base->nodes[bit->second].lb >= target) return {bit->second, std::move(perm)};
        }
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= 0 && get_lb(it->second.first) >= target) return {it->second.first, std::move(perm)};
            if (it->second.second <= target) return {-1, {}};
        } else {
            memo[key] = {-1, 1000};
        }
        // Check exact isomorphism against base & local proved nodes!
        {
            ChildRef iso_hit = lookup_all_iso(raw_f, target);
            if (iso_hit.node_id >= 0) return iso_hit;
        }

        CNF f; f.clauses = key.clauses; f.normalize();
        uint64_t sig = wl_sig(f);
        if (lookup_fail_iso(f, sig, target)) { memo[key].second = min(memo[key].second, target); return {-1, {}}; }

        int nv = f.num_ess();
        if (target <= 0) {
            ProofNode pn; pn.key = key; pn.lb = 0; pn.rule = "BASE_ESS";
            return {add_node(std::move(pn)), std::move(perm)};
        }
        if (nv <= 1) { record_fail(key, f, sig, target); return {-1, {}}; }
        if (nv - 1 >= target) {
            ProofNode pn; pn.key = key; pn.lb = nv - 1; pn.rule = "BASE_ESS";
            return {add_node(std::move(pn)), std::move(perm)};
        }
        if (nv >= target && !is_read_once(f)) {
            ProofNode pn; pn.key = key; pn.lb = nv; pn.rule = "BASE_NON_RO";
            return {add_node(std::move(pn)), std::move(perm)};
        }
        // Sound Upper-Bound Pruner: B(f) <= ub_match_cnf(f)!
        if (target > ub_match_cnf(f)) { record_fail(key, f, sig, target); return {-1, {}}; }
        if (++visited > limit) { hit_limit = true; return {-1, {}}; }

        // 1. Deterministic reductions: REDUCE_UNIT, REDUCE_DUP, REDUCE_RO_COMP
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                ChildRef ch = prove(f.restrict_var(v, 1), target - 1, allow_fg);
                if (ch.node_id < 0) { record_fail(key, f, sig, target); return {-1, {}}; }
                ProofNode pn; pn.key = key; pn.lb = get_lb(ch.node_id) + 1; pn.rule = "REDUCE_UNIT"; pn.v = v; pn.ch0 = std::move(ch);
                return {add_node(std::move(pn)), std::move(perm)};
            }
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int sidx[64], sn = 0;
            for (int v = 0; v < nv; v++) {
                uint64_t vsig = 0;
                for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) vsig |= 1ULL << i;
                for (int j = 0; j < sn; j++) if (sigs[j] == vsig) {
                    ChildRef ch = prove(f.restrict_var(v, 0), target - 1, allow_fg);
                    if (ch.node_id < 0) { record_fail(key, f, sig, target); return {-1, {}}; }
                    ProofNode pn; pn.key = key; pn.lb = get_lb(ch.node_id) + 1; pn.rule = "REDUCE_DUP"; pn.u = sidx[j]; pn.v = v; pn.ch0 = std::move(ch);
                    return {add_node(std::move(pn)), std::move(perm)};
                }
                sigs[sn] = vsig; sidx[sn++] = v;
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
                        ChildRef ch = prove(fr, target - sz, allow_fg);
                        if (ch.node_id < 0) { record_fail(key, f, sig, target); return {-1, {}}; }
                        ProofNode pn; pn.key = key; pn.lb = get_lb(ch.node_id) + sz; pn.rule = "REDUCE_RO_COMP";
                        for (int i = 0; i < nv; i++) if ((vis >> i) & 1ULL) pn.comp_vars.push_back(i);
                        pn.ch0 = std::move(ch);
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
        }

        // 1b. Atomic Generalized Star-Tail & Direct H_m(G) Expansion!
        try {
        StarTailInfo st;
        if (find_star_or_Hm_tail(f, st)) {
            int k_leaves = (int)st.leaves.size();
            int gain = 3 * k_leaves + (st.xv1 >= 0 ? 2 : 1);
            ChildRef bg = prove(st.base_g, target - gain, allow_fg);
            if (bg.node_id >= 0) {
                if (st.xv1 >= 0) {
                    CNF hm = f.restrict_var(st.xv1, 0);
                    ChildRef hm_ref = emit_Hm_atomic_direct(hm, st.e0, st.leaves, st.base_g, bg);
                    ChildRef res = emit_pin1(f, st.xv1, 0, hm_ref);
                    return compose_perm(perm, res);
                } else {
                    ChildRef hm_ref = emit_Hm_atomic_direct(f, st.e0, st.leaves, st.base_g, bg);
                    // Note: hm_ref.node_id has key == key! Let's compose perm -> hm_ref.perm safely:
                    return compose_perm(perm, hm_ref);
                }
            }
            if (hit_limit) return {-1, {}};
        }

        // 1c. Atomic 8-Node Universal Theorem U Rung Expansion!
        auto rungs = find_rung_u_candidates(f);
        for (const auto& rg : rungs) {
            // Check base T00 >= target - 7 (fast: T00 has 5 fewer vars!)
            ChildRef t00_ref = prove(rg.T00, target - 7, allow_fg);
            if (hit_limit) return {-1, {}};
            if (t00_ref.node_id >= 0) {
                int b0 = get_lb(t00_ref.node_id);
                if (b0 >= target - 6) {
                    // Unconditional +6 via 2 PIN_1 nodes on Pt!
                    CNF pt_sub = rg.Pt.restrict_var(rg.r, 1);
                    if (!pt_sub.is_const() && pt_sub.depends_on(rg.t) && pt_sub.num_ess() >= 2 &&
                        rg.Pt.depends_on(rg.r) && rg.Pt.num_ess() >= 2 &&
                        pt_sub.restrict_var(rg.t, 0).clauses == rg.T00.clauses) {
                        ChildRef c_t0 = emit_pin1(pt_sub, rg.t, 0, t00_ref);
                        ChildRef pt_ref = emit_pin1(rg.Pt, rg.r, 1, c_t0);
                        ChildRef res = emit_rung_u_atomic(f, rg.r, rg.e0, rg.t, rg.e1, rg.b, t00_ref, pt_ref);
                        return compose_perm(perm, res);
                    }
                }
                // Try full +7: first check if Pt or Pb is ALREADY in store/iso, else prove!
                ChildRef pt_ref = lookup_all_iso(rg.Pt, target - 4);
                if (pt_ref.node_id >= 0) {
                    ChildRef res = emit_rung_u_atomic(f, rg.r, rg.e0, rg.t, rg.e1, rg.b, t00_ref, pt_ref);
                    return compose_perm(perm, res);
                }
                ChildRef pb_ref = lookup_all_iso(rg.Pb, target - 4);
                if (pb_ref.node_id >= 0) {
                    ChildRef res = emit_rung_u_atomic(f, rg.r, rg.e1, rg.b, rg.e0, rg.t, t00_ref, pb_ref);
                    return compose_perm(perm, res);
                }
                // Try proving Pt or Pb (only if nv <= 24 or fast)
                pt_ref = prove(rg.Pt, target - 4, allow_fg);
                if (hit_limit) return {-1, {}};
                if (pt_ref.node_id >= 0) {
                    ChildRef res = emit_rung_u_atomic(f, rg.r, rg.e0, rg.t, rg.e1, rg.b, t00_ref, pt_ref);
                    return compose_perm(perm, res);
                }
                pb_ref = prove(rg.Pb, target - 4, allow_fg);
                if (hit_limit) return {-1, {}};
                if (pb_ref.node_id >= 0) {
                    ChildRef res = emit_rung_u_atomic(f, rg.r, rg.e1, rg.b, rg.e0, rg.t, t00_ref, pb_ref);
                    return compose_perm(perm, res);
                }
            }
        }
        } catch (const EmitFail&) { /* structural emit mismatch: fall back to general search */ }

        vector<CNF> f0(nv), f1(nv); vector<int> q0(nv), q1(nv);
        for (int i = 0; i < nv; i++) {
            f0[i] = f.restrict_var(i, 0); f1[i] = f.restrict_var(i, 1);
            q0[i] = quick_lb(f0[i]); q1[i] = quick_lb(f1[i]);
        }
        if (target <= nv + 2 && check_e2(f, nv, f0, f1)) {
            ProofNode pn; pn.key = key; pn.lb = nv + 2; pn.rule = "BASE_E2_COLLAPSE";
            return {add_node(std::move(pn)), std::move(perm)};
        }

        // INSTANT store-hit pre-pass: check if ANY 1-var cofactor already closes PIN_1 or SPLIT_2 in ProofStore!
        for (int i = 0; i < nv; i++) {
            ChildRef h0 = lookup_all_iso(f0[i], target - 1);
            if (h0.node_id >= 0) {
                ProofNode pn; pn.key=key; pn.lb=get_lb(h0.node_id)+1; pn.rule="PIN_1"; pn.v=i; pn.val=0; pn.ch0=h0;
                return {add_node(std::move(pn)), std::move(perm)};
            }
            ChildRef h1 = lookup_all_iso(f1[i], target - 1);
            if (h1.node_id >= 0) {
                ProofNode pn; pn.key=key; pn.lb=get_lb(h1.node_id)+1; pn.rule="PIN_1"; pn.v=i; pn.val=1; pn.ch0=h1;
                return {add_node(std::move(pn)), std::move(perm)};
            }
            if (!f0[i].is_const() && !f1[i].is_const()) {
                ChildRef s0 = lookup_all_iso(f0[i], target - 2);
                if (s0.node_id >= 0) {
                    ChildRef s1 = lookup_all_iso(f1[i], target - 2);
                    if (s1.node_id >= 0) {
                        ProofNode pn; pn.key=key; pn.lb=min(get_lb(s0.node_id), get_lb(s1.node_id))+2; pn.rule="SPLIT_2"; pn.v=i; pn.ch0=s0; pn.ch1=s1;
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
        }

        vector<ChildRef> p0(nv), p1(nv); vector<int> l0(nv,-1), l1(nv,-1), d0(nv,1000), d1(nv,1000);
        auto gs = [&](int i, int val, int req) -> ChildRef {
            if (req <= 0) return prove(val==0?f0[i]:f1[i], 0, allow_fg);
            ChildRef& cr = val==0?p0[i]:p1[i]; int& lb = val==0?l0[i]:l1[i]; int& fl = val==0?d0[i]:d1[i];
            if (cr.node_id >= 0 && lb >= req) return cr;
            if (fl <= req) return {-1, {}};
            ChildRef res = prove(val==0?f0[i]:f1[i], req, allow_fg);
            if (!hit_limit) { if (res.node_id >= 0) { cr = res; lb = get_lb(res.node_id); } else fl = min(fl, req); }
            return res;
        };
        vector<int> ord(nv); iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) {
            return max(q0[a], q1[a]) + min(q0[a], q1[a]) > max(q0[b], q1[b]) + min(q0[b], q1[b]);
        });
        for (int i : ord) {
            ChildRef c = gs(i, 0, target - 1);
            if (c.node_id >= 0) { ProofNode pn; pn.key=key; pn.lb=get_lb(c.node_id)+1; pn.rule="PIN_1"; pn.v=i; pn.val=0; pn.ch0=c; return {add_node(std::move(pn)), std::move(perm)}; }
            c = gs(i, 1, target - 1);
            if (c.node_id >= 0) { ProofNode pn; pn.key=key; pn.lb=get_lb(c.node_id)+1; pn.rule="PIN_1"; pn.v=i; pn.val=1; pn.ch0=c; return {add_node(std::move(pn)), std::move(perm)}; }
            if (!f0[i].is_const() && !f1[i].is_const()) {
                ChildRef c0 = gs(i, 0, target - 2);
                if (c0.node_id >= 0) {
                    ChildRef c1 = gs(i, 1, target - 2);
                    if (c1.node_id >= 0) {
                        ProofNode pn; pn.key=key; pn.lb=min(get_lb(c0.node_id), get_lb(c1.node_id))+2; pn.rule="SPLIT_2"; pn.v=i; pn.ch0=c0; pn.ch1=c1;
                        return {add_node(std::move(pn)), std::move(perm)};
                    }
                }
            }
            if (hit_limit) return {-1, {}};
        }

        // F1_XESS_PAIR, F1_PAIR_CASCADE, and F1_SEMANTIC_CASCADE (r=3,4)
        vector<pair<int,int>> f1v;
        for (int i : ord) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            ChildRef c0 = gs(i, 0, target - 2), c1 = gs(i, 1, target - 2);
            if (c0.node_id >= 0 && c1.node_id >= 0) {
                ProofNode pn; pn.key=key; pn.lb=min(get_lb(c0.node_id), get_lb(c1.node_id))+2; pn.rule="SPLIT_2"; pn.v=i; pn.ch0=c0; pn.ch1=c1;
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
            if (fa1.depends_on(j) && fa2.depends_on(i)) {
                CNF faa = fa1.restrict_var(j, a2);
                if (!faa.is_const()) {
                    ChildRef r = prove(faa, target - 4, allow_fg);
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
                    ChildRef cn = fnn.is_const() ? ChildRef{-1,{}} : prove(fnn, target - 1, allow_fg);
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
            if (!fnn.is_const()) { ChildRef r = prove(fnn, target - 2, allow_fg); if (r.node_id >= 0) return emit_f1p("NN", r); }
            CNF fan = fa1.restrict_var(j, 1 - a2);
            if (!fan.is_const()) { ChildRef r = prove(fan, target - 3, allow_fg); if (r.node_id >= 0) return emit_f1p("AN", r); }
            CNF fna = fn1.restrict_var(j, a2);
            if (!fna.is_const()) { ChildRef r = prove(fna, target - 3, allow_fg); if (r.node_id >= 0) return emit_f1p("NA", r); }
            if (!(fa1.depends_on(j) && fa2.depends_on(i))) {
                ChildRef ca1 = gs(i, a1, target - 3), ca2 = (ca1.node_id>=0) ? gs(j, a2, target - 3) : ChildRef{-1,{}};
                if (ca1.node_id >= 0 && ca2.node_id >= 0) {
                    CNF faa = fa1.restrict_var(j, a2);
                    if (!faa.is_const()) { ChildRef r = prove(faa, target - 4, allow_fg); if (r.node_id >= 0) return emit_f1p("AA", ca1, ca2, r); }
                }
            }
            if (hit_limit) return {-1, {}};
        }

        // General F1_SEMANTIC_CASCADE for r = 3 (and r = 4)!
        if (f1v.size() >= 3) {
            int nf = min((int)f1v.size(), 16);
            bool compat[16][16] = {};
            for (int p = 0; p < nf; p++) for (int q = p + 1; q < nf; q++) {
                int vi = f1v[p].first, ai = f1v[p].second, vj = f1v[q].first, aj = f1v[q].second;
                const CNF& fai = ai==0?f0[vi]:f1[vi], &faj = aj==0?f0[vj]:f1[vj];
                if (fai.depends_on(vj) && faj.depends_on(vi) &&
                    has_jnc(f, vi, ai, vj) && has_jnc(f, vj, aj, vi)) {
                    compat[p][q] = compat[q][p] = true;
                }
            }
            for (int p = 0; p < nf; p++) for (int q = p + 1; q < nf; q++) if (compat[p][q])
                for (int s = q + 1; s < nf; s++) if (compat[p][s] && compat[q][s]) {
                    int vp = f1v[p].first, ap = f1v[p].second;
                    int vq = f1v[q].first, aq = f1v[q].second;
                    int vs = f1v[s].first, as = f1v[s].second;
                    CNF fall = (ap==0?f0[vp]:f1[vp]).restrict_var(vq, aq).restrict_var(vs, as);
                    if (!fall.is_const()) {
                        ChildRef r = prove(fall, target - 6, allow_fg);
                        if (r.node_id >= 0) {
                            ProofNode pn; pn.key=key; pn.lb=target; pn.rule="F1_SEMANTIC_CASCADE";
                            pn.sem_vars = {{vp, ap}, {vq, aq}, {vs, as}};
                            pn.sem_nchildren = {gs(vp, 1-ap, target-2), gs(vq, 1-aq, target-2), gs(vs, 1-as, target-2)};
                            pn.ch0 = std::move(r);
                            return {add_node(std::move(pn)), std::move(perm)};
                        }
                    }
                    if (hit_limit) return {-1, {}};
                }
        }

        // FIRST_GATE (order weakest variables first to fail fast!)
        if (!allow_fg || nv < 2) { record_fail(key, f, sig, target); return {-1, {}}; }
        vector<int> fg_ord(nv); iota(fg_ord.begin(), fg_ord.end(), 0);
        sort(fg_ord.begin(), fg_ord.end(), [&](int a, int b) {
            return min(q0[a], q1[a]) < min(q0[b], q1[b]);
        });
        vector<FGCase> wits; wits.reserve(2 * nv * (nv - 1));
        bool all_ok = true;
        for (int ii = 0; ii < nv && all_ok; ii++) for (int jj = ii + 1; jj < nv && all_ok; jj++) {
            int i = fg_ord[ii], j = fg_ord[jj];
            if (i > j) swap(i, j);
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
                            if (!fab.is_const()) { ChildRef c3 = prove(fab, target-5, allow_fg); if (c3.node_id>=0) { w.kind="SAME_POL_5"; w.side="x"; w.c1=cn1; w.c2=cn2; w.c3=c3; ok=true; } }
                            if (!ok && !fba.is_const()) { ChildRef c3 = prove(fba, target-5, allow_fg); if (c3.node_id>=0) { w.kind="SAME_POL_5"; w.side="y"; w.c1=cn1; w.c2=cn2; w.c3=c3; ok=true; } }
                        }
                    }
                    if (!ok && dx+dy>=3) {
                        for (int cv=0;cv<=1&&!ok;cv++) { const CNF& fc=cv==0?f0[i]:f1[i]; if (fc.is_const()) continue;
                            for (int dv=0;dv<=1&&!ok;dv++) { CNF fcd=fc.restrict_var(j,dv); if (!fcd.is_const()) {
                                ChildRef c = prove(fcd, target-(dx+dy), allow_fg);
                                if (c.node_id>=0) { w.kind="PAIR_XY"; w.cx=cv; w.cy=dv; w.c1=c; ok=true; }
                            }}
                        }
                    }
                    if (!ok) all_ok = false; else wits.push_back(std::move(w));
                    if (hit_limit) return {-1, {}};
                }
            }
        }
        if (!all_ok) { record_fail(key, f, sig, target); return {-1, {}}; }
        ProofNode pn; pn.key=key; pn.lb=target; pn.rule="FIRST_GATE"; pn.fg_cases=std::move(wits);
        return {add_node(std::move(pn)), std::move(perm)};
    }

    static ChildRef compose_perm(const vector<pair<int,int>>& raw2c, const ChildRef& c2dst) {
        if (c2dst.node_id < 0) return {-1, {}};
        int m2[64]; fill(m2, m2 + 64, -1);
        for (auto [cv, dv] : c2dst.perm) m2[cv] = dv;
        vector<pair<int,int>> out; out.reserve(raw2c.size());
        for (auto [rv, cv] : raw2c) { if (m2[cv] < 0) throw EmitFail{}; out.push_back({rv, m2[cv]}); }
        return {c2dst.node_id, std::move(out)};
    }
};

// Merge reachable local_nodes from a worker CertEmitter into master ProofStore!
int merge_into_store(ProofStore& store, const CertEmitter& em, int src_root_id) {
    if (src_root_id < 0) return -1;
    if (src_root_id < em.base_size) return src_root_id;
    unordered_map<int, int> remap;
    function<int(int)> dfs = [&](int id) -> int {
        if (id < em.base_size) return id;
        auto it = remap.find(id);
        if (it != remap.end()) return it->second;
        const ProofNode& sn = em.local_nodes[id - em.base_size];
        // Exact CNFKey deduplication (preserves all permutations identically!)
        auto eit = store.exact_id.find(sn.key);
        if (eit != store.exact_id.end() && store.nodes[eit->second].lb >= sn.lb) {
            return remap[id] = eit->second;
        }
        ProofNode pn = sn;
        auto map_ref = [&](ChildRef& cr) { if (cr.node_id >= 0) cr.node_id = dfs(cr.node_id); };
        if (pn.rule=="REDUCE_UNIT"||pn.rule=="REDUCE_DUP"||pn.rule=="REDUCE_RO_COMP"||pn.rule=="PIN_1") map_ref(pn.ch0);
        else if (pn.rule=="SPLIT_2") { map_ref(pn.ch0); map_ref(pn.ch1); }
        else if (pn.rule=="F1_XESS_PAIR") { map_ref(pn.ch0); map_ref(pn.ch1); map_ref(pn.ch2); }
        else if (pn.rule=="F1_SEMANTIC_CASCADE") {
            for (auto& nc : pn.sem_nchildren) map_ref(nc);
            map_ref(pn.ch0);
        } else if (pn.rule=="F1_PAIR_CASCADE") {
            map_ref(pn.ch0); map_ref(pn.ch1); map_ref(pn.ch2);
            if (pn.f1_kind=="AA") { map_ref(pn.ch3); map_ref(pn.ch4); }
            if (!pn.eq_kind.empty()) map_ref(pn.eq_c);
        } else if (pn.rule=="FIRST_GATE") {
            for (auto& w : pn.fg_cases) {
                map_ref(w.c1);
                if (w.kind=="SPLIT_POL_X"||w.kind=="SPLIT_POL_Y") map_ref(w.c2);
                if (w.kind=="SAME_POL_5") { map_ref(w.c2); map_ref(w.c3); }
            }
        }
        int nid = store.add_node_direct(std::move(pn));
        return remap[id] = nid;
    };
    return dfs(src_root_id);
}

// ============================================================================
// JSONL Writer from ProofStore
// ============================================================================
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

void write_cert_from_store(const string& path, const string& name, int target, const ProofStore& store, int root_id) {
    vector<int> order; unordered_map<int, int> remap;
    function<int(int)> dfs = [&](int id) -> int {
        auto it = remap.find(id); if (it != remap.end()) return it->second;
        const auto& n = store.nodes[id];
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
    int new_root;
    if (root_id < 0) {
        // CHECKPOINT MODE: dump ALL store nodes (topologically ordered) for later preload
        for (int i = 0; i < (int)store.nodes.size(); i++) dfs(i);
        root_id = order.back(); new_root = (int)order.size() - 1;
    } else new_root = dfs(root_id);
    const auto& rc = store.nodes[root_id].key.clauses;
    ofstream out(path);
    out << "{\"name\":\"" << name << "\",\"mode\":\"free_complement\",\"target\":" << target
        << ",\"root_id\":" << new_root << ",\"root_clauses\":" << cl_json(rc) << "}\n";
    long long fg_cnt = 0;
    for (int nid = 0; nid < (int)order.size(); nid++) {
        const auto& n = store.nodes[order[nid]];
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
            fg_cnt += (long long)n.fg_cases.size();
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
    printf("EMITTED %s (decls=%zu, fg_cases=%lld, target=%d)\n", path.c_str(), order.size(), fg_cnt, target);
    fflush(stdout);
}

// ============================================================================
// Minimal JSONL Checkpoint Loader into ProofStore (reuses verified .jsonl certs!)
// ============================================================================
struct JVal {
    enum Type { J_NULL, J_INT, J_STR, J_ARR, J_OBJ } type = J_NULL;
    long long iv = 0;
    string sv;
    vector<JVal> arr;
    vector<pair<string, JVal>> obj;
    const JVal* get(const string& k) const {
        for (const auto& kv : obj) if (kv.first == k) return &kv.second;
        return nullptr;
    }
};
struct JParser {
    const string& s; size_t pos = 0;
    void ws() { while (pos < s.size() && (s[pos]==' '||s[pos]=='\t'||s[pos]=='\r'||s[pos]=='\n')) pos++; }
    string parse_str() {
        ws(); assert(s[pos] == '"'); pos++;
        string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') { pos++; out.push_back(s[pos++]); }
            else out.push_back(s[pos++]);
        }
        assert(pos < s.size() && s[pos] == '"'); pos++;
        return out;
    }
    JVal parse() {
        ws();
        JVal v;
        if (s[pos] == '"') { v.type = JVal::J_STR; v.sv = parse_str(); return v; }
        if (s[pos] == '[') {
            v.type = JVal::J_ARR; pos++; ws();
            if (s[pos] == ']') { pos++; return v; }
            while (true) {
                v.arr.push_back(parse()); ws();
                if (s[pos] == ',') { pos++; continue; }
                assert(s[pos] == ']'); pos++; break;
            }
            return v;
        }
        if (s[pos] == '{') {
            v.type = JVal::J_OBJ; pos++; ws();
            if (s[pos] == '}') { pos++; return v; }
            while (true) {
                string k = parse_str(); ws(); assert(s[pos] == ':'); pos++;
                v.obj.push_back({std::move(k), parse()}); ws();
                if (s[pos] == ',') { pos++; continue; }
                assert(s[pos] == '}'); pos++; break;
            }
            return v;
        }
        v.type = JVal::J_INT;
        bool neg = false; if (s[pos] == '-') { neg = true; pos++; }
        long long x = 0;
        while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') { x = x * 10 + (s[pos] - '0'); pos++; }
        v.iv = neg ? -x : x;
        return v;
    }
};

void load_cert_into_store(ProofStore& store, const string& path) {
    ifstream in(path);
    if (!in) { printf("WARNING: could not open preload cert %s\n", path.c_str()); return; }
    string line;
    if (!getline(in, line)) return; // skip header
    unordered_map<int, int> id_map;
    auto parse_ch = [&](const JVal& j) -> ChildRef {
        ChildRef cr;
        if (j.type == JVal::J_INT) { cr.node_id = id_map[(int)j.iv]; return cr; }
        cr.node_id = id_map[(int)j.arr[0].iv];
        for (const auto& kv : j.arr[1].obj) cr.perm.push_back({stoi(kv.first), (int)kv.second.iv});
        return cr;
    };
    int loaded = 0;
    while (getline(in, line)) {
        if (line.empty()) continue;
        JParser jp{line, 0};
        JVal rec = jp.parse();
        int old_id = (int)rec.get("id")->iv;
        ProofNode pn;
        pn.lb = (int)rec.get("lb")->iv;
        pn.rule = rec.get("rule")->sv;
        for (const auto& cl : rec.get("clauses")->arr) {
            uint64_t m = 0;
            for (const auto& vv : cl.arr) m |= 1ULL << vv.iv;
            pn.key.clauses.push_back(m);
        }
        const JVal* args = rec.get("args");
        if (args) {
            if (pn.rule == "REDUCE_UNIT") { pn.v = (int)args->get("v")->iv; pn.ch0 = parse_ch(*args->get("child")); }
            else if (pn.rule == "REDUCE_DUP") { pn.u = (int)args->get("u")->iv; pn.v = (int)args->get("v")->iv; pn.ch0 = parse_ch(*args->get("child")); }
            else if (pn.rule == "REDUCE_RO_COMP") {
                for (const auto& vv : args->get("comp_vars")->arr) pn.comp_vars.push_back((int)vv.iv);
                pn.ch0 = parse_ch(*args->get("child"));
            } else if (pn.rule == "PIN_1") {
                pn.v = (int)args->get("v")->iv; pn.val = (int)args->get("val")->iv; pn.ch0 = parse_ch(*args->get("child"));
            } else if (pn.rule == "SPLIT_2") {
                pn.v = (int)args->get("v")->iv; pn.ch0 = parse_ch(*args->get("child0")); pn.ch1 = parse_ch(*args->get("child1"));
            } else if (pn.rule == "F1_XESS_PAIR") {
                pn.v1 = (int)args->get("v1")->iv; pn.a1 = (int)args->get("a1")->iv;
                pn.v2 = (int)args->get("v2")->iv; pn.a2 = (int)args->get("a2")->iv;
                pn.ch0 = parse_ch(*args->get("n1")); pn.ch1 = parse_ch(*args->get("n2")); pn.ch2 = parse_ch(*args->get("caa"));
            } else if (pn.rule == "F1_SEMANTIC_CASCADE") {
                for (const auto& pr : args->get("vars")->arr) pn.sem_vars.push_back({(int)pr.arr[0].iv, (int)pr.arr[1].iv});
                for (const auto& nc : args->get("n_children")->arr) pn.sem_nchildren.push_back(parse_ch(nc));
                pn.ch0 = parse_ch(*args->get("c_all"));
            } else if (pn.rule == "F1_PAIR_CASCADE") {
                pn.v1 = (int)args->get("v1")->iv; pn.a1 = (int)args->get("a1")->iv;
                pn.v2 = (int)args->get("v2")->iv; pn.a2 = (int)args->get("a2")->iv;
                pn.ch0 = parse_ch(*args->get("n1")); pn.ch1 = parse_ch(*args->get("n2"));
                pn.f1_kind = args->get("kind")->sv;
                if (pn.f1_kind == "AA") { pn.ch2 = parse_ch(*args->get("ca1")); pn.ch3 = parse_ch(*args->get("ca2")); pn.ch4 = parse_ch(*args->get("caa")); }
                else pn.ch2 = parse_ch(*args->get("c"));
                if (const JVal* eq = args->get("eq_witness")) { pn.eq_kind = eq->get("kind")->sv; pn.eq_c = parse_ch(*eq->get("c")); }
            } else if (pn.rule == "FIRST_GATE") {
                for (const auto& cw : args->get("cases")->arr) {
                    FGCase w;
                    w.x = (int)cw.get("x")->iv; w.a = (int)cw.get("a")->iv;
                    w.y = (int)cw.get("y")->iv; w.b = (int)cw.get("b")->iv;
                    w.kind = cw.get("kind")->sv;
                    w.c1 = parse_ch(*cw.get("c1"));
                    if (w.kind == "SPLIT_POL_X" || w.kind == "SPLIT_POL_Y") w.c2 = parse_ch(*cw.get("c2"));
                    else if (w.kind == "SAME_POL_5") { w.side = cw.get("side")->sv; w.c2 = parse_ch(*cw.get("c2")); w.c3 = parse_ch(*cw.get("c3")); }
                    else if (w.kind == "PAIR_XY") { w.cx = (int)cw.get("cx")->iv; w.cy = (int)cw.get("cy")->iv; }
                    pn.fg_cases.push_back(std::move(w));
                }
            }
        }
        int new_id = store.add_node_direct(std::move(pn));
        id_map[old_id] = new_id;
        loaded++;
    }
    printf("PRELOADED %s (%d decls, store now %zu)\n", path.c_str(), loaded, store.nodes.size());
    fflush(stdout);
}

// ============================================================================
// Parallel 12-Thread Symmetric FIRST_GATE Prover (Demand-Driven Deepening!)
// ============================================================================
int prove_parallel_fg(ProofStore& store, const CNF& raw_f, int target, long long sub_lim = 200000, int depth = 2, bool verbose = true, bool skip_single = false) {
    // First check store directly
    {
        ChildRef hit = store.lookup_iso(raw_f, target);
        if (hit.node_id >= 0) {
            auto [key, perm] = canon_with_perm(raw_f);
            auto it = store.exact_id.find(key);
            if (it != store.exact_id.end() && store.nodes[it->second].lb >= target) return it->second;
            return hit.node_id;
        }
    }
    if (target > ub_match_cnf(raw_f)) return -1;
    // Fast single-thread attempt first (unless caller already hit limit single-threaded!)
    if (!skip_single) {
        CertEmitter em; em.attach_base(&store); em.limit = (depth == 1 ? 60000 : 100000);
        ChildRef r = em.prove(raw_f, target, true);
        if (r.node_id >= 0) return merge_into_store(store, em, r.node_id);
        if (!em.hit_limit) return -1;
    }

    auto [key, perm_root] = canon_with_perm(raw_f);
    CNF f; f.clauses = key.clauses; f.normalize();
    int nv = f.num_ess();
    vector<CNF> f0(nv), f1(nv);
    for (int i = 0; i < nv; i++) { f0[i] = f.restrict_var(i, 0); f1[i] = f.restrict_var(i, 1); }

    // Group 1-var cofactors (i, val) into exact isomorphism classes!
    struct CofTask { int i, val; CNF sub; };
    vector<CofTask> unique_cofs;
    vector<int> cof_to_uid(2 * nv, -1);
    vector<uint64_t> uid_sig;
    for (int i = 0; i < nv; i++) for (int val = 0; val < 2; val++) {
        const CNF& sub = (val == 0) ? f0[i] : f1[i];
        if (sub.is_const()) continue;
        uint64_t s = wl_sig(sub);
        int found = -1;
        vector<pair<int,int>> dummy;
        for (int u = 0; u < (int)unique_cofs.size(); u++) {
            if (uid_sig[u] == s && cnf_isomorphic_perm(sub, unique_cofs[u].sub, dummy)) { found = u; break; }
        }
        if (found >= 0) cof_to_uid[2 * i + val] = found;
        else { cof_to_uid[2 * i + val] = (int)unique_cofs.size(); unique_cofs.push_back({i, val, sub}); uid_sig.push_back(s); }
    }
    if (verbose) {
        printf("  [PAR-FG d=%d n=%d tgt=%d] %d cofactors -> %zu unique iso orbits (lim=%lld)\n",
               depth, nv, target, 2 * nv, unique_cofs.size(), sub_lim);
        fflush(stdout);
    }

    // Phase 1: Solve all unique 1-var cofactors in parallel (starting at target - 2, NEVER wasting time on target - 1!)
    int nu = (int)unique_cofs.size();
    vector<CertEmitter> ems(nu);
    vector<int> res_id(nu, -1), res_lb(nu, 0);
    vector<bool> res_aborted(nu, false), res_deep_tried(nu, false);

    double t1 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1)
    for (int u = 0; u < nu; u++) {
        ems[u].attach_base(&store);
        ems[u].limit = sub_lim;
        const CNF& sub = unique_cofs[u].sub;
        int ub_sub = ub_match_cnf(sub);
        // Check instant store hit for target - 1 first (free!), then search target - 2 down to target - 4!
        ChildRef fast1 = store.lookup_iso(sub, target - 1);
        if (fast1.node_id >= 0) {
            res_id[u] = fast1.node_id;
            res_lb[u] = store.nodes[fast1.node_id].lb;
        } else {
            for (int req : {target - 2, target - 3, target - 4}) {
                if (req <= 0 || req > ub_sub) continue;
                ems[u].hit_limit = false;
                ems[u].visited = 0;
                ChildRef r = ems[u].prove(sub, req, true);
                if (r.node_id >= 0) {
                    res_id[u] = r.node_id;
                    res_lb[u] = ems[u].get_lb(r.node_id);
                    break;
                }
                if (ems[u].hit_limit && req == target - 2) res_aborted[u] = true;
            }
        }
        if (verbose && depth >= 2) {
            #pragma omp critical
            {
                printf("    cof %2d/%2d (v=%2d=%d, ub=%2d): LB >= %2d %s (vis=%lld)\n",
                       u + 1, nu, unique_cofs[u].i, unique_cofs[u].val, ub_sub, res_lb[u],
                       res_aborted[u] ? "[LIM at t-2]" : "", ems[u].visited);
                fflush(stdout);
            }
        }
    }
    for (int u = 0; u < nu; u++) {
        if (res_id[u] >= 0) merge_into_store(store, ems[u], res_id[u]);
    }
    ems.clear();

    // Helper: refresh 1-var cofactor bounds from store, check fast rules (PIN_1/SPLIT_2/F1_XESS_PAIR/F1_SEMANTIC_CASCADE),
    // and partition FIRST_GATE cases into closed `wits` vs unclosed `hard`!
    struct HardFG { int x, a, y, b, dx, dy; };
    vector<ChildRef> c0(nv), c1(nv);
    vector<int> lb0(nv, 0), lb1(nv, 0);
    vector<FGCase> wits;
    vector<HardFG> hard;

    auto refresh_and_check = [&]() -> int {
        for (int i = 0; i < nv; i++) {
            if (!f0[i].is_const()) {
                int best = store.best_lb_iso(f0[i]);
                if (best >= 0) { c0[i] = store.lookup_iso(f0[i], best); lb0[i] = best; }
            }
            if (!f1[i].is_const()) {
                int best = store.best_lb_iso(f1[i]);
                if (best >= 0) { c1[i] = store.lookup_iso(f1[i], best); lb1[i] = best; }
            }
        }
        // Check PIN_1 and SPLIT_2
        for (int i = 0; i < nv; i++) {
            if (lb0[i] >= target - 1) {
                ProofNode pn; pn.key = key; pn.lb = lb0[i] + 1; pn.rule = "PIN_1"; pn.v = i; pn.val = 0; pn.ch0 = c0[i];
                return store.add_node_direct(std::move(pn));
            }
            if (lb1[i] >= target - 1) {
                ProofNode pn; pn.key = key; pn.lb = lb1[i] + 1; pn.rule = "PIN_1"; pn.v = i; pn.val = 1; pn.ch0 = c1[i];
                return store.add_node_direct(std::move(pn));
            }
            if (!f0[i].is_const() && !f1[i].is_const() && lb0[i] >= target - 2 && lb1[i] >= target - 2) {
                ProofNode pn; pn.key = key; pn.lb = min(lb0[i], lb1[i]) + 2; pn.rule = "SPLIT_2"; pn.v = i; pn.ch0 = c0[i]; pn.ch1 = c1[i];
                return store.add_node_direct(std::move(pn));
            }
        }
        // Check F1_XESS_PAIR and F1_SEMANTIC_CASCADE (r=3) on forced fanout-1 vars!
        vector<pair<int,int>> f1v;
        for (int i = 0; i < nv; i++) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            if (lb0[i] >= target - 2) f1v.push_back({i, 1});
            else if (lb1[i] >= target - 2) f1v.push_back({i, 0});
        }
        for (size_t p = 0; p < f1v.size(); p++) for (size_t q = p + 1; q < f1v.size(); q++) {
            int i = f1v[p].first, a1 = f1v[p].second, j = f1v[q].first, a2 = f1v[q].second;
            const CNF& fa1 = a1==0?f0[i]:f1[i], &fa2 = a2==0?f0[j]:f1[j];
            if (fa1.depends_on(j) && fa2.depends_on(i)) {
                CNF faa = fa1.restrict_var(j, a2);
                if (!faa.is_const() && ub_match_cnf(faa) >= target - 4) {
                    CertEmitter em; em.attach_base(&store); em.limit = 40000;
                    ChildRef r = em.prove(faa, target - 4, true);
                    if (r.node_id >= 0) {
                        r.node_id = merge_into_store(store, em, r.node_id);
                        ProofNode pn; pn.key = key; pn.lb = target; pn.rule = "F1_XESS_PAIR";
                        pn.v1 = i; pn.a1 = a1; pn.v2 = j; pn.a2 = a2;
                        pn.ch0 = (a1==0?c1[i]:c0[i]); pn.ch1 = (a2==0?c1[j]:c0[j]); pn.ch2 = r;
                        return store.add_node_direct(std::move(pn));
                    }
                }
            }
        }
        if (f1v.size() >= 3) {
            int nf = min((int)f1v.size(), 16);
            bool compat[16][16] = {};
            for (int p = 0; p < nf; p++) for (int q = p + 1; q < nf; q++) {
                int vi = f1v[p].first, ai = f1v[p].second, vj = f1v[q].first, aj = f1v[q].second;
                const CNF& fai = ai==0?f0[vi]:f1[vi], &faj = aj==0?f0[vj]:f1[vj];
                if (fai.depends_on(vj) && faj.depends_on(vi) &&
                    has_jnc(f, vi, ai, vj) && has_jnc(f, vj, aj, vi)) compat[p][q] = compat[q][p] = true;
            }
            for (int p = 0; p < nf; p++) for (int q = p + 1; q < nf; q++) if (compat[p][q])
                for (int s = q + 1; s < nf; s++) if (compat[p][s] && compat[q][s]) {
                    int vp = f1v[p].first, ap = f1v[p].second;
                    int vq = f1v[q].first, aq = f1v[q].second;
                    int vs = f1v[s].first, as = f1v[s].second;
                    CNF fall = (ap==0?f0[vp]:f1[vp]).restrict_var(vq, aq).restrict_var(vs, as);
                    if (!fall.is_const() && ub_match_cnf(fall) >= target - 6) {
                        CertEmitter em; em.attach_base(&store); em.limit = 40000;
                        ChildRef r = em.prove(fall, target - 6, true);
                        if (r.node_id >= 0) {
                            r.node_id = merge_into_store(store, em, r.node_id);
                            ProofNode pn; pn.key = key; pn.lb = target; pn.rule = "F1_SEMANTIC_CASCADE";
                            pn.sem_vars = {{vp, ap}, {vq, aq}, {vs, as}};
                            pn.sem_nchildren = {(ap==0?c1[vp]:c0[vp]), (aq==0?c1[vq]:c0[vq]), (as==0?c1[vs]:c0[vs])};
                            pn.ch0 = r;
                            return store.add_node_direct(std::move(pn));
                        }
                    }
                }
        }
        // Compute FIRST_GATE wits & hard
        wits.clear(); wits.reserve(2 * nv * (nv - 1));
        hard.clear();
        for (int i = 0; i < nv; i++) for (int j = i + 1; j < nv; j++) {
            for (int a = 0; a < 2; a++) {
                const CNF& fxc = a==0?f0[i]:f1[i], &fxnc = a==0?f1[i]:f0[i];
                int dy = fxc.depends_on(j) ? 2 : 1;
                int lxc = a==0?lb0[i]:lb1[i], lxnc = a==0?lb1[i]:lb0[i];
                const ChildRef& rxc = a==0?c0[i]:c1[i], &rxnc = a==0?c1[i]:c0[i];
                for (int b = 0; b < 2; b++) {
                    const CNF& fyc = b==0?f0[j]:f1[j], &fync = b==0?f1[j]:f0[j];
                    int dx = fyc.depends_on(i) ? 2 : 1;
                    int lyc = b==0?lb0[j]:lb1[j], lync = b==0?lb1[j]:lb0[j];
                    const ChildRef& ryc = b==0?c0[j]:c1[j], &rync = b==0?c1[j]:c0[j];
                    FGCase w; w.x = i; w.a = a; w.y = j; w.b = b; bool ok = false;
                    if (!fxc.is_const() && lxc >= target - (dx + 1)) { w.kind = "CTRL_X"; w.c1 = rxc; ok = true; }
                    else if (!fyc.is_const() && lyc >= target - (dy + 1)) { w.kind = "CTRL_Y"; w.c1 = ryc; ok = true; }
                    else if (dx == 2 && !fxnc.is_const() && lxnc >= target - 2) { w.kind = "NCTRL_X"; w.c1 = rxnc; ok = true; }
                    else if (dy == 2 && !fync.is_const() && lync >= target - 2) { w.kind = "NCTRL_Y"; w.c1 = rync; ok = true; }
                    else if (dx == 2 && !fxc.is_const() && !fxnc.is_const() && lxc >= target - 4 && lxnc >= target - 3) {
                        w.kind = "SPLIT_POL_X"; w.c1 = rxc; w.c2 = rxnc; ok = true;
                    }
                    else if (dy == 2 && !fyc.is_const() && !fync.is_const() && lyc >= target - 4 && lync >= target - 3) {
                        w.kind = "SPLIT_POL_Y"; w.c1 = ryc; w.c2 = rync; ok = true;
                    }
                    if (ok) wits.push_back(std::move(w));
                    else hard.push_back({i, a, j, b, dx, dy});
                }
            }
        }
        return -1;
    };

    int direct_id = refresh_and_check();
    if (direct_id >= 0) {
        if (verbose) printf("  [PAR-FG d=%d] Closed directly in %.2fs via %s!\n", depth, omp_get_wtime() - t1, store.nodes[direct_id].rule.c_str());
        fflush(stdout);
        return direct_id;
    }

    if (verbose) {
        printf("  [PAR-FG d=%d] Phase 1 done in %.2fs: %zu/%d FG closed, %zu hard remain!\n",
               depth, omp_get_wtime() - t1, wits.size(), 2 * nv * (nv - 1), hard.size());
        fflush(stdout);
    }

    // DEMAND-DRIVEN DEEPENING: ONLY deepen [LIM at t-2] orbits that actually unblock remaining hard FG cases!
    int deep_attempts = 0;
    int max_deep = (depth >= 4) ? 10 : ((depth == 3) ? 6 : 4);
    while (depth > 1 && !hard.empty() && deep_attempts < max_deep) {
        vector<int> blocks(nu, 0);
        for (const auto& h : hard) {
            int ux_c = cof_to_uid[2 * h.x + h.a], ux_nc = cof_to_uid[2 * h.x + (1 - h.a)];
            int uy_c = cof_to_uid[2 * h.y + h.b], uy_nc = cof_to_uid[2 * h.y + (1 - h.b)];
            if (ux_c >= 0 && res_aborted[ux_c] && !res_deep_tried[ux_c] && h.dx >= 1) blocks[ux_c]++;
            if (uy_c >= 0 && res_aborted[uy_c] && !res_deep_tried[uy_c] && h.dy >= 1) blocks[uy_c]++;
            if (ux_nc >= 0 && res_aborted[ux_nc] && !res_deep_tried[ux_nc] && h.dx == 2) blocks[ux_nc]++;
            if (uy_nc >= 0 && res_aborted[uy_nc] && !res_deep_tried[uy_nc] && h.dy == 2) blocks[uy_nc]++;
        }
        int best_u = -1;
        for (int u = 0; u < nu; u++) if (blocks[u] > 0 && (best_u < 0 || blocks[u] > blocks[best_u])) best_u = u;
        if (best_u < 0) break;
        res_deep_tried[best_u] = true;
        deep_attempts++;
        double td = omp_get_wtime();
        if (verbose) {
            printf("  >>> [d=%d] Demand-deepening cof %d/%d (v=%d=%d, unblocks %d/%zu hard FG) to req=%d (d=%d)...\n",
                   depth, best_u + 1, nu, unique_cofs[best_u].i, unique_cofs[best_u].val, blocks[best_u], hard.size(), target - 2, depth - 1);
            fflush(stdout);
        }
        long long next_lim = (depth >= 4) ? 100000 : ((depth == 3) ? 80000 : 60000);
        int nid = prove_parallel_fg(store, unique_cofs[best_u].sub, target - 2, next_lim, depth - 1, depth >= 3, true);
        if (nid >= 0) {
            res_lb[best_u] = store.nodes[nid].lb;
            res_aborted[best_u] = false;
            if (verbose) printf("      DEEPENED OK in %.2fs! cof %d now LB >= %d\n", omp_get_wtime() - td, best_u + 1, res_lb[best_u]);
            int did = refresh_and_check();
            if (did >= 0) return did;
            if (verbose) printf("      Now %zu/%d FG closed, %zu hard remain!\n", wits.size(), 2 * nv * (nv - 1), hard.size());
            fflush(stdout);
        } else {
            if (verbose) printf("      deepen cof %d failed in %.2fs\n", best_u + 1, omp_get_wtime() - td);
            fflush(stdout);
        }
    }

    if (!hard.empty()) {
        int nh = (int)hard.size();
        vector<CertEmitter> hems(nh);
        vector<FGCase> hwits(nh);
        vector<bool> hok(nh, false);
        atomic<int> fails(0);

        #pragma omp parallel for schedule(dynamic, 1)
        for (int idx = 0; idx < nh; idx++) {
            if (depth <= 1 && fails.load(memory_order_relaxed) > 0) continue;
            auto [i, a, j, b, dx, dy] = hard[idx];
            const CNF& fxc = a==0?f0[i]:f1[i], &fxnc = a==0?f1[i]:f0[i];
            const CNF& fync = b==0?f1[j]:f0[j];
            int lxnc = a==0?lb1[i]:lb0[i], lync = b==0?lb1[j]:lb0[j];
            const ChildRef& rxnc = a==0?c1[i]:c0[i], &rync = b==0?c1[j]:c0[j];

            hems[idx].attach_base(&store);
            hems[idx].limit = (nh <= 15 ? 200000LL : sub_lim);
            FGCase w; w.x = i; w.a = a; w.y = j; w.b = b; bool ok = false;

            if (dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const() &&
                lxnc >= target - 3 && lync >= target - 3) {
                CNF fab = fxc.restrict_var(j, 1 - b), fba = fxnc.restrict_var(j, b);
                if (!fab.is_const()) {
                    ChildRef r = hems[idx].prove(fab, target - 5, true);
                    if (r.node_id >= 0) { w.kind = "SAME_POL_5"; w.side = "x"; w.c1 = rxnc; w.c2 = rync; w.c3 = r; ok = true; }
                }
                if (!ok && !fba.is_const()) {
                    hems[idx].hit_limit = false; hems[idx].visited = 0;
                    ChildRef r = hems[idx].prove(fba, target - 5, true);
                    if (r.node_id >= 0) { w.kind = "SAME_POL_5"; w.side = "y"; w.c1 = rxnc; w.c2 = rync; w.c3 = r; ok = true; }
                }
            }
            if (!ok && dx + dy >= 3) {
                for (int cv = 0; cv < 2 && !ok; cv++) {
                    const CNF& fc = cv==0?f0[i]:f1[i]; if (fc.is_const()) continue;
                    for (int dv = 0; dv < 2 && !ok; dv++) {
                        CNF fcd = fc.restrict_var(j, dv);
                        if (!fcd.is_const()) {
                            hems[idx].hit_limit = false; hems[idx].visited = 0;
                            ChildRef r = hems[idx].prove(fcd, target - (dx + dy), true);
                            if (r.node_id >= 0) { w.kind = "PAIR_XY"; w.cx = cv; w.cy = dv; w.c1 = r; ok = true; }
                        }
                    }
                }
            }
            if (ok) { hok[idx] = true; hwits[idx] = std::move(w); }
            else {
                fails.fetch_add(1, memory_order_relaxed);
                if (verbose) {
                    #pragma omp critical
                    printf("    HARD FG FAIL: (%d=%d, %d=%d) dx=%d dy=%d lxc=%d lxnc=%d lyc=%d lync=%d\n",
                           i, a, j, b, dx, dy, a==0?lb0[i]:lb1[i], lxnc, b==0?lb0[j]:lb1[j], lync);
                }
            }
        }
        if (fails.load() > 0 && depth <= 1) return -1;
        // Merge all successful single-thread hard witnesses into store first!
        for (int idx = 0; idx < nh; idx++) {
            if (!hok[idx]) continue;
            auto& w = hwits[idx];
            if (w.kind == "SAME_POL_5") w.c3.node_id = merge_into_store(store, hems[idx], w.c3.node_id);
            else if (w.kind == "PAIR_XY") w.c1.node_id = merge_into_store(store, hems[idx], w.c1.node_id);
        }
        hems.clear();
        // DEEP FALLBACK: recursively attack each failed hard case's 2-var subproblems with parallel FG (depth-1)!
        for (int idx = 0; idx < nh; idx++) {
            if (hok[idx]) continue;
            auto [i, a, j, b, dx, dy] = hard[idx];
            const CNF& fxc = a==0?f0[i]:f1[i], &fxnc = a==0?f1[i]:f0[i];
            const CNF& fync = b==0?f1[j]:f0[j];
            int lxnc = a==0?lb1[i]:lb0[i], lync = b==0?lb1[j]:lb0[j];
            const ChildRef& rxnc = a==0?c1[i]:c0[i], &rync = b==0?c1[j]:c0[j];
            FGCase w; w.x = i; w.a = a; w.y = j; w.b = b; bool ok = false;
            double th = omp_get_wtime();
            // Candidate subproblems sorted by (ub slack) descending
            struct Cand { CNF sub; int need; int kind; int cv, dv; string side; int slack; };
            vector<Cand> cands;
            if (dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const() && lxnc >= target - 3 && lync >= target - 3) {
                CNF fab = fxc.restrict_var(j, 1 - b), fba = fxnc.restrict_var(j, b);
                if (!fab.is_const()) cands.push_back({fab, target - 5, 0, 0, 0, "x", ub_match_cnf(fab) - (target - 5)});
                if (!fba.is_const()) cands.push_back({fba, target - 5, 0, 0, 0, "y", ub_match_cnf(fba) - (target - 5)});
            }
            if (dx + dy >= 3) {
                for (int cv = 0; cv < 2; cv++) {
                    const CNF& fc = cv==0?f0[i]:f1[i]; if (fc.is_const()) continue;
                    for (int dv = 0; dv < 2; dv++) {
                        CNF fcd = fc.restrict_var(j, dv);
                        if (!fcd.is_const()) cands.push_back({fcd, target - (dx + dy), 1, cv, dv, "", ub_match_cnf(fcd) - (target - (dx + dy))});
                    }
                }
            }
            stable_sort(cands.begin(), cands.end(), [](const Cand& p, const Cand& q) { return p.slack > q.slack; });
            for (auto& cd : cands) {
                if (cd.slack < 0) continue;
                int nid = prove_parallel_fg(store, cd.sub, cd.need, 100000, depth - 1, false, false);
                if (nid < 0) continue;
                ChildRef cr = store.lookup_iso(cd.sub, cd.need);
                if (cr.node_id < 0) continue;
                if (cd.kind == 0) { w.kind = "SAME_POL_5"; w.side = cd.side; w.c1 = rxnc; w.c2 = rync; w.c3 = cr; }
                else { w.kind = "PAIR_XY"; w.cx = cd.cv; w.cy = cd.dv; w.c1 = cr; }
                ok = true; break;
            }
            if (verbose) {
                printf("    DEEP-FALLBACK (%d=%d, %d=%d) d=%d: %s in %.2fs (%zu cands)\n",
                       i, a, j, b, depth - 1, ok ? "CLOSED" : "FAILED", omp_get_wtime() - th, cands.size());
                fflush(stdout);
            }
            if (!ok) return -1;
            hok[idx] = true; hwits[idx] = std::move(w);
        }
        for (int idx = 0; idx < nh; idx++) wits.push_back(std::move(hwits[idx]));
    }
    ProofNode pn; pn.key = key; pn.lb = target; pn.rule = "FIRST_GATE"; pn.fg_cases = std::move(wits);
    return store.add_node_direct(std::move(pn));
}

// ============================================================================
// Ladder Graph Builders
// ============================================================================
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

CNF build_ddq(int k, bool same_rail) {
    // 2 x k ladder omitting x_0 AND x_other (k-1 if same_rail else 2k-1), with pendants on 0 and other!
    int other = same_rail ? (k - 1) : (2 * k - 1);
    CNF f; f.clauses.assign(2 * k, 0); int id = 0;
    for (int i = 0; i < k; i++) { int r = id++; f.clauses[i] |= 1ULL << r; f.clauses[k + i] |= 1ULL << r; }
    for (int i = 0; i < k - 1; i++) { int t = id++; f.clauses[i] |= 1ULL << t; f.clauses[i + 1] |= 1ULL << t; }
    for (int i = 0; i < k - 1; i++) { int b = id++; f.clauses[k + i] |= 1ULL << b; f.clauses[k + i + 1] |= 1ULL << b; }
    for (int i = 0; i < 2 * k; i++) if (i != 0 && i != other) { int e = id++; f.clauses[i] |= 1ULL << e; }
    { int e = id++, v = id++; f.clauses[0] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    { int e = id++, v = id++; f.clauses[other] |= 1ULL << e; f.clauses.push_back((1ULL << e) | (1ULL << v)); }
    f.normalize(); return f;
}

int prove_single(ProofStore& store, const CNF& f, int tgt, const string& label, long long lim = 1500000) {
    double t0 = omp_get_wtime();
    CertEmitter em; em.attach_base(&store); em.limit = lim;
    ChildRef r = em.prove(f, tgt, true);
    int id = (r.node_id >= 0) ? merge_into_store(store, em, r.node_id) : -1;
    printf("[%6.2fs] %-22s (n=%2d, tgt=%2d): %s (vis=%lld, store=%zu)\n",
           omp_get_wtime() - t0, label.c_str(), f.num_ess(), tgt,
           id >= 0 ? "PROVED!" : (em.hit_limit ? "LIMIT" : "FAIL"),
           em.visited, store.nodes.size());
    fflush(stdout);
    return id;
}

int main(int argc, char** argv) {
    int max_k = (argc >= 2) ? atoi(argv[1]) : 5;
    string out_dir = (argc >= 3) ? argv[2] : "certs/";
    system(("mkdir -p " + out_dir).c_str());

    omp_set_num_threads(12);
    printf("=== R34 Round-5 Ladder Climber (OMP threads=12, max_k=%d) ===\n", max_k);
    ProofStore store;
    for (int ai = 3; ai < argc; ai++) load_cert_into_store(store, argv[ai]);
    double t_total = omp_get_wtime();

    // Base rungs k=2..4 (instant with atomic H_m + Universal Theorem U!)
    int id_f2 = prove_single(store, build_ladder_q(2, false, false, false, false), 9,  "F_2");
    int id_q2 = prove_single(store, build_ladder_q(2, true,  true,  false, false), 11, "Q_2");
    int id_p2 = prove_single(store, build_ladder_q(2, false, true,  false, false), 12, "P_2");
    int id_ddq2 = prove_single(store, build_ddq(2, false), 13, "DDQ_opp(2)");
    int id_dq2 = prove_single(store, build_ladder_q(2, true,  true,  false, true),  14, "DQ_opp(2)");

    int id_f3 = prove_single(store, build_ladder_q(3, false, false, false, false), 16, "F_3");
    int id_q3 = prove_single(store, build_ladder_q(3, true,  true,  false, false), 18, "Q_3");
    int id_p3 = prove_single(store, build_ladder_q(3, false, true,  false, false), 19, "P_3");
    int id_ddq3 = prove_single(store, build_ddq(3, true), 20, "DDQ_same(3)");
    int id_dq3 = prove_single(store, build_ladder_q(3, true,  true,  true,  false), 21, "DQ_same(3)");

    int id_f4 = prove_single(store, build_ladder_q(4, false, false, false, false), 23, "F_4");
    int id_q4 = prove_single(store, build_ladder_q(4, true,  true,  false, false), 25, "Q_4");
    int id_p4 = prove_single(store, build_ladder_q(4, false, true,  false, false), 26, "P_4");
    int id_ddq4 = prove_single(store, build_ddq(4, false), 27, "DDQ_opp(4)");
    int id_dq4 = prove_single(store, build_ladder_q(4, true,  true,  false, true),  28, "DQ_opp(4)");

    // Instant atomic v4 proofs for F_5=30, Q_5=32, P_5=33, F_6=37 via Universal Theorem U!
    int id_f5 = prove_single(store, build_ladder_q(5, false, false, false, false), 30, "F_5 (Thm U)");
    int id_q5 = prove_single(store, build_ladder_q(5, true,  true,  false, false), 32, "Q_5 (Thm U)");
    int id_p5 = prove_single(store, build_ladder_q(5, false, true,  false, false), 33, "P_5 (PIN_1)");
    int id_f6 = prove_single(store, build_ladder_q(6, false, false, false, false), 37, "F_6 (Thm U)");

    if (id_f6 >= 0) write_cert_from_store(out_dir + "f6_fc_37.jsonl", "Ladder F_6 (2x6) FC >= 37 (Pure v4!)", 37, store, id_f6);
    if (id_dq4 >= 0) write_cert_from_store(out_dir + "dq_opp_4_fc_28.jsonl", "Ladder DQ_opp(4) FC >= 28", 28, store, id_dq4);

    // Climb k = 5 .. max_k!
    for (int k = 5; k <= max_k; k++) {
        bool same_rail = (k % 2 == 1);
        string tag = same_rail ? "same" : "opp";
        int ddq_tgt = 7 * k - 1;
        int dq_tgt = 7 * k;
        printf("\n=== CLIMBING RUNG k=%d: DDQ_%s(%d) = %d => DQ_%s(%d) = %d => F_%d = %d ===\n",
               k, tag.c_str(), k, ddq_tgt, tag.c_str(), k, dq_tgt, k + 2, 7 * (k + 2) - 5);
        fflush(stdout);
        double tk = omp_get_wtime();
        CNF ddq_f = build_ddq(k, same_rail);
        int depth_k = (k >= 6 ? 4 : 2);
        long long top_lim = (k >= 6 ? 180000 : 200000);
        int id_ddq = prove_parallel_fg(store, ddq_f, ddq_tgt, top_lim, depth_k, true, false);
        if (id_ddq < 0) {
            printf("  FAILED on DDQ_%s(%d) = %d [%.2fs]\n", tag.c_str(), k, ddq_tgt, omp_get_wtime() - tk);
            write_cert_from_store(out_dir + "checkpoint_store.jsonl", "CHECKPOINT (not a cert)", 0, store, -1);
            break;
        }
        printf("  *** PROVED DDQ_%s(%d) >= %d in %.2fs! ***\n", tag.c_str(), k, ddq_tgt, omp_get_wtime() - tk);
        write_cert_from_store(out_dir + "ddq_" + tag + "_" + to_string(k) + "_fc_" + to_string(ddq_tgt) + ".jsonl",
                              "Ladder DDQ_" + tag + "(" + to_string(k) + ") FC >= " + to_string(ddq_tgt), ddq_tgt, store, id_ddq);

        CNF dq_f = build_ladder_q(k, true, true, same_rail, !same_rail);
        int id_dq = prove_single(store, dq_f, dq_tgt, "DQ_" + tag + "(" + to_string(k) + ") (PIN_1)");
        if (id_dq < 0) break;
        write_cert_from_store(out_dir + "dq_" + tag + "_" + to_string(k) + "_fc_" + to_string(dq_tgt) + ".jsonl",
                              "Ladder DQ_" + tag + "(" + to_string(k) + ") FC >= " + to_string(dq_tgt), dq_tgt, store, id_dq);

        // Instant Universal Theorem U expansion for Q_{k+1}, P_{k+1}, F_{k+2}!
        int q_tgt = 7 * (k + 1) - 3;
        int p_tgt = 7 * (k + 1) - 2;
        int f_tgt = 7 * (k + 2) - 5;
        int id_qn = prove_single(store, build_ladder_q(k + 1, true,  true,  false, false), q_tgt, "Q_" + to_string(k + 1) + " (Thm U)");
        int id_pn = prove_single(store, build_ladder_q(k + 1, false, true,  false, false), p_tgt, "P_" + to_string(k + 1) + " (PIN_1)");
        int id_fn = prove_single(store, build_ladder_q(k + 2, false, false, false, false), f_tgt, "F_" + to_string(k + 2) + " (Thm U)");
        if (id_qn >= 0) write_cert_from_store(out_dir + "q" + to_string(k + 1) + "_fc_" + to_string(q_tgt) + ".jsonl",
                                              "Ladder Q_" + to_string(k + 1) + " FC >= " + to_string(q_tgt), q_tgt, store, id_qn);
        if (id_pn >= 0) write_cert_from_store(out_dir + "p" + to_string(k + 1) + "_fc_" + to_string(p_tgt) + ".jsonl",
                                              "Ladder P_" + to_string(k + 1) + " FC >= " + to_string(p_tgt), p_tgt, store, id_pn);
        if (id_fn >= 0) write_cert_from_store(out_dir + "f" + to_string(k + 2) + "_fc_" + to_string(f_tgt) + ".jsonl",
                                              "Ladder F_" + to_string(k + 2) + " (2x" + to_string(k + 2) + ") FC >= " + to_string(f_tgt), f_tgt, store, id_fn);
    }
    printf("\nTOTAL WALL TIME: %.2fs (ProofStore nodes: %zu)\n", omp_get_wtime() - t_total, store.nodes.size());
    return 0;
}
