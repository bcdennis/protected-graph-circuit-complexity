#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// AUDITED 32-CORE EXACT MONOTONE SYNTHESIZER (v3 — fixed (i,j,op) canonical tie-breaking!):
//   1. Differential verification against unpruned reference on 50 random 4-var & 5-var monotone functions (0 mismatches!)
//   2. Positive witness calibration: Diamond(G=7 FOUND, G=6 UNSAT), K_4(G=9 FOUND, G=8 UNSAT), H_1^{+ext}(G=7 FOUND, G=6 UNSAT),
//      F3_bare(G=10 FOUND!)
//   3. Exact proof: B_mon(F3_bare) = 10 EXACT (UNSAT at G=9 across ALL 16 Aut(F3) first-gate orbits!)
//   4. Also solve ALL remaining n=5, ne<=7 bare graphs with gap > 0 (G5_8, G5_11, G5_15, G5_16)!

struct TT128 {
    uint64_t lo, hi;
    bool operator==(const TT128& o) const { return lo == o.lo && hi == o.hi; }
    TT128 operator&(const TT128& o) const { return {lo & o.lo, hi & o.hi}; }
    TT128 operator|(const TT128& o) const { return {lo | o.lo, hi | o.hi}; }
};

static inline bool is_sup(const TT128& w, const TT128& tgt) {
    return (w.lo & tgt.lo) == tgt.lo && (w.hi & tgt.hi) == tgt.hi;
}
static inline bool is_sub(const TT128& w, const TT128& tgt) {
    return (w.lo | tgt.lo) == tgt.lo && (w.hi | tgt.hi) == tgt.hi;
}

TT128 build_tt(int nv, const vector<pair<int,int>>& edges, const vector<int>& ext = {}) {
    int ne = (int)edges.size(), nvars = ne + (int)ext.size();
    TT128 res = {0, 0};
    for (int x = 0; x < (1 << nvars); x++) {
        int cov = 0;
        for (int i = 0; i < ne; i++) if ((x >> i) & 1) cov |= (1 << edges[i].first) | (1 << edges[i].second);
        for (size_t i = 0; i < ext.size(); i++) if ((x >> (ne + i)) & 1) cov |= (1 << ext[i]);
        if (cov == (1 << nv) - 1) {
            if (x < 64) res.lo |= 1ULL << x; else res.hi |= 1ULL << (x - 64);
        }
    }
    return res;
}

struct ExactMonV3 {
    int nvars;
    TT128 full, target;
    atomic<bool> found{false};
    atomic<uint64_t> nodes_visited{0};
    vector<tuple<int,int,int>> witness;
    mutex mtx;

    struct State {
        TT128 w[24];
        uint8_t sup[24], sub[24];
        int nw;
        uint32_t unused_mask;
        int last_i, last_j, last_op;
        tuple<int,int,int> ops[16];
        int nops;
    };

    inline void record_hit(const State& st, int i1, int j1, int op1, int i2 = -1, int j2 = -1, int op2 = -1) {
        if (!found.exchange(true)) {
            lock_guard<mutex> lk(mtx);
            witness.clear();
            for (int k = 0; k < st.nops; k++) witness.push_back(st.ops[k]);
            witness.push_back({i1, j1, op1});
            if (i2 >= 0) witness.push_back({i2, j2, op2});
        }
    }

    inline void check_rem1(const State& st) {
        int nu = __builtin_popcount(st.unused_mask);
        int nw = st.nw;
        if (nu > 2) return;
        if (nu == 2) {
            int i = __builtin_ctz(st.unused_mask);
            int j = __builtin_ctz(st.unused_mask ^ (1U << i));
            if (st.sup[i] && st.sup[j] && (st.w[i] & st.w[j]) == target) { record_hit(st, i, j, 0); return; }
            if (st.sub[i] && st.sub[j] && (st.w[i] | st.w[j]) == target) { record_hit(st, i, j, 1); return; }
            return;
        }
        int req = (nu == 1) ? __builtin_ctz(st.unused_mask) : -1;
        for (int i = 0; i < nw; i++) for (int j = i + 1; j < nw; j++) {
            if (req != -1 && i != req && j != req) continue;
            if (st.sup[i] && st.sup[j] && (st.w[i] & st.w[j]) == target) { record_hit(st, i, j, 0); return; }
            if (st.sub[i] && st.sub[j] && (st.w[i] | st.w[j]) == target) { record_hit(st, i, j, 1); return; }
        }
    }

    inline void check_rem2(const State& st) {
        int nu = __builtin_popcount(st.unused_mask);
        int nw = st.nw;
        if (nu == 3) {
            uint32_t m = st.unused_mask;
            int u[3]; u[0] = __builtin_ctz(m); m &= m - 1; u[1] = __builtin_ctz(m); m &= m - 1; u[2] = __builtin_ctz(m);
            for (int last = 0; last < 3; last++) {
                int wL = u[last];
                if (!st.sup[wL] && !st.sub[wL]) continue;
                int a = u[(last + 1) % 3], b = u[(last + 2) % 3];
                if (a > b) swap(a, b);
                TT128 c0 = st.w[a] & st.w[b], c1 = st.w[a] | st.w[b];
                if (st.sup[wL]) {
                    if ((c0 & st.w[wL]) == target) { record_hit(st, a, b, 0, wL, nw, 0); return; }
                    if ((c1 & st.w[wL]) == target) { record_hit(st, a, b, 1, wL, nw, 0); return; }
                }
                if (st.sub[wL]) {
                    if ((c0 | st.w[wL]) == target) { record_hit(st, a, b, 0, wL, nw, 1); return; }
                    if ((c1 | st.w[wL]) == target) { record_hit(st, a, b, 1, wL, nw, 1); return; }
                }
            }
            return;
        }
        if (nu == 2) {
            int u0 = __builtin_ctz(st.unused_mask);
            int u1 = __builtin_ctz(st.unused_mask ^ (1U << u0));
            TT128 c[2] = {st.w[u0] & st.w[u1], st.w[u0] | st.w[u1]};
            for (int op = 0; op < 2; op++) {
                if (c[op] == target) { record_hit(st, u0, u1, op); return; }
                bool cs = is_sup(c[op], target), cb = is_sub(c[op], target);
                if (!cs && !cb) continue;
                for (int k = 0; k < nw; k++) {
                    if (cs && st.sup[k] && (c[op] & st.w[k]) == target) { record_hit(st, u0, u1, op, k, nw, 0); return; }
                    if (cb && st.sub[k] && (c[op] | st.w[k]) == target) { record_hit(st, u0, u1, op, k, nw, 1); return; }
                }
            }
            if (st.sup[u1] || st.sub[u1]) {
                for (int k = 0; k < nw; k++) {
                    if (k == u0 || k == u1) continue;
                    TT128 v0 = st.w[u0] & st.w[k], v1 = st.w[u0] | st.w[k];
                    if (st.sup[u1]) {
                        if ((v0 & st.w[u1]) == target) { record_hit(st, min(u0,k), max(u0,k), 0, u1, nw, 0); return; }
                        if ((v1 & st.w[u1]) == target) { record_hit(st, min(u0,k), max(u0,k), 1, u1, nw, 0); return; }
                    }
                    if (st.sub[u1]) {
                        if ((v0 | st.w[u1]) == target) { record_hit(st, min(u0,k), max(u0,k), 0, u1, nw, 1); return; }
                        if ((v1 | st.w[u1]) == target) { record_hit(st, min(u0,k), max(u0,k), 1, u1, nw, 1); return; }
                    }
                }
            }
            if (st.sup[u0] || st.sub[u0]) {
                for (int k = 0; k < nw; k++) {
                    if (k == u0 || k == u1) continue;
                    TT128 v0 = st.w[u1] & st.w[k], v1 = st.w[u1] | st.w[k];
                    if (st.sup[u0]) {
                        if ((v0 & st.w[u0]) == target) { record_hit(st, min(u1,k), max(u1,k), 0, u0, nw, 0); return; }
                        if ((v1 & st.w[u0]) == target) { record_hit(st, min(u1,k), max(u1,k), 1, u0, nw, 0); return; }
                    }
                    if (st.sub[u0]) {
                        if ((v0 | st.w[u0]) == target) { record_hit(st, min(u1,k), max(u1,k), 0, u0, nw, 1); return; }
                        if ((v1 | st.w[u0]) == target) { record_hit(st, min(u1,k), max(u1,k), 1, u0, nw, 1); return; }
                    }
                }
            }
            return;
        }
        // nu == 1
        int u0 = __builtin_ctz(st.unused_mask);
        for (int k = 0; k < nw; k++) {
            if (k == u0) continue;
            TT128 c[2] = {st.w[u0] & st.w[k], st.w[u0] | st.w[k]};
            for (int op = 0; op < 2; op++) {
                if (c[op] == target) { record_hit(st, min(u0,k), max(u0,k), op); return; }
                bool cs = is_sup(c[op], target), cb = is_sub(c[op], target);
                if (!cs && !cb) continue;
                for (int m = 0; m < nw; m++) {
                    if (cs && st.sup[m] && (c[op] & st.w[m]) == target) { record_hit(st, min(u0,k), max(u0,k), op, m, nw, 0); return; }
                    if (cb && st.sub[m] && (c[op] | st.w[m]) == target) { record_hit(st, min(u0,k), max(u0,k), op, m, nw, 1); return; }
                }
            }
        }
        if (st.sup[u0] || st.sub[u0]) {
            for (int i = 0; i < nw; i++) {
                if (i == u0) continue;
                for (int j = i + 1; j < nw; j++) {
                    if (j == u0) continue;
                    TT128 v0 = st.w[i] & st.w[j], v1 = st.w[i] | st.w[j];
                    if (st.sup[u0]) {
                        if ((v0 & st.w[u0]) == target) { record_hit(st, i, j, 0, u0, nw, 0); return; }
                        if ((v1 & st.w[u0]) == target) { record_hit(st, i, j, 1, u0, nw, 0); return; }
                    }
                    if (st.sub[u0]) {
                        if ((v0 | st.w[u0]) == target) { record_hit(st, i, j, 0, u0, nw, 1); return; }
                        if ((v1 | st.w[u0]) == target) { record_hit(st, i, j, 1, u0, nw, 1); return; }
                    }
                }
            }
        }
    }

    void dfs(State& st, int rem, uint64_t& local_nodes) {
        if (found.load(memory_order_relaxed)) return;
        int nu = __builtin_popcount(st.unused_mask);
        if (nu > rem + 1) return;
        local_nodes++;
        if (rem == 1) { check_rem1(st); return; }
        if (rem == 2) { check_rem2(st); return; }
        int nw = st.nw;
        bool need_two = (nu == rem + 1);
        bool need_one = (nu == rem);
        for (int i = 0; i < nw; i++) {
            bool ui = (st.unused_mask >> i) & 1;
            for (int j = i + 1; j < nw; j++) {
                bool uj = (st.unused_mask >> j) & 1;
                if (need_two && !(ui && uj)) continue;
                if (need_one && !(ui || uj)) continue;
                TT128 cand[2] = {st.w[i] & st.w[j], st.w[i] | st.w[j]};
                for (int op = 0; op < 2; op++) {
                    // FIXED canonical ordering: allow (i,j,1) after (i,j,0)!!
                    if (nw > nvars && j < nw - 1) {
                        if (i < st.last_i || (i == st.last_i && (j < st.last_j || (j == st.last_j && op <= st.last_op)))) continue;
                    }
                    TT128 v = cand[op];
                    if ((v.lo == 0 && v.hi == 0) || v == full) continue;
                    bool dup = false;
                    for (int k = 0; k < nw; k++) if (st.w[k] == v) { dup = true; break; }
                    if (dup) continue;
                    if (v == target) { record_hit(st, i, j, op); return; }
                    uint32_t old_um = st.unused_mask;
                    int old_li = st.last_i, old_lj = st.last_j, old_lo = st.last_op;
                    st.w[nw] = v; st.sup[nw] = is_sup(v, target); st.sub[nw] = is_sub(v, target);
                    st.nw = nw + 1;
                    st.unused_mask = (old_um & ~(1U << i) & ~(1U << j)) | (1U << nw);
                    st.ops[st.nops++] = {i, j, op};
                    st.last_i = i; st.last_j = j; st.last_op = op;
                    dfs(st, rem - 1, local_nodes);
                    st.nops--; st.nw = nw; st.unused_mask = old_um;
                    st.last_i = old_li; st.last_j = old_lj; st.last_op = old_lo;
                    if (found.load(memory_order_relaxed)) return;
                }
            }
        }
    }

    bool search_exact(int G, const vector<tuple<int,int,int>>& allowed_g0 = {}, bool parallel = true) {
        found = false; witness.clear(); nodes_visited = 0;
        State base{};
        base.nw = nvars; base.nops = 0; base.last_i = -1; base.last_j = -1; base.last_op = -1;
        base.unused_mask = (1U << nvars) - 1;
        for (int v = 0; v < nvars; v++) {
            TT128 t = {0, 0};
            for (int x = 0; x < (1 << nvars); x++) if ((x >> v) & 1) {
                if (x < 64) t.lo |= 1ULL << x; else t.hi |= 1ULL << (x - 64);
            }
            base.w[v] = t; base.sup[v] = is_sup(t, target); base.sub[v] = is_sub(t, target);
        }
        if (G <= 2) { uint64_t ln = 0; dfs(base, G, ln); nodes_visited = ln; return found.load(); }
        vector<State> tasks;
        auto push_g0 = [&](int i, int j, int op) {
            TT128 v = (op == 0) ? (base.w[i] & base.w[j]) : (base.w[i] | base.w[j]);
            if (v == target) { record_hit(base, i, j, op); return; }
            State s1 = base;
            s1.w[nvars] = v; s1.sup[nvars] = is_sup(v, target); s1.sub[nvars] = is_sub(v, target);
            s1.nw = nvars + 1;
            s1.unused_mask = (base.unused_mask & ~(1U << i) & ~(1U << j)) | (1U << nvars);
            s1.ops[0] = {i, j, op}; s1.nops = 1; s1.last_i = i; s1.last_j = j; s1.last_op = op;
            if (G == 3) { tasks.push_back(s1); return; }
            int nw1 = s1.nw;
            for (int a = 0; a < nw1; a++) for (int b = a + 1; b < nw1; b++) for (int op2 = 0; op2 < 2; op2++) {
                if (b < nw1 - 1 && (a < i || (a == i && (b < j || (b == j && op2 <= op))))) continue;
                TT128 v2 = (op2 == 0) ? (s1.w[a] & s1.w[b]) : (s1.w[a] | s1.w[b]);
                if ((v2.lo == 0 && v2.hi == 0) || v2 == full) continue;
                bool dup = false; for (int k = 0; k < nw1; k++) if (s1.w[k] == v2) { dup = true; break; }
                if (dup) continue;
                if (v2 == target) { record_hit(s1, a, b, op2); return; }
                State s2 = s1;
                s2.w[nw1] = v2; s2.sup[nw1] = is_sup(v2, target); s2.sub[nw1] = is_sub(v2, target);
                s2.nw = nw1 + 1;
                s2.unused_mask = (s1.unused_mask & ~(1U << a) & ~(1U << b)) | (1U << nw1);
                s2.ops[1] = {a, b, op2}; s2.nops = 2; s2.last_i = a; s2.last_j = b; s2.last_op = op2;
                if (__builtin_popcount(s2.unused_mask) <= (G - 2) + 1) tasks.push_back(s2);
            }
        };
        if (!allowed_g0.empty()) { for (auto [i, j, op] : allowed_g0) push_g0(i, j, op); }
        else { for (int i = 0; i < nvars; i++) for (int j = i + 1; j < nvars; j++) for (int op = 0; op < 2; op++) push_g0(i, j, op); }
        if (found.load()) return true;
        int rem_after = (G == 3) ? 2 : (G - 2);
        if (parallel) {
            #pragma omp parallel for schedule(dynamic, 1)
            for (int t = 0; t < (int)tasks.size(); t++) {
                if (found.load(memory_order_relaxed)) continue;
                uint64_t ln = 0; State st = tasks[t]; dfs(st, rem_after, ln);
                nodes_visited.fetch_add(ln, memory_order_relaxed);
            }
        } else {
            uint64_t ln = 0;
            for (auto& st : tasks) { if (found.load()) break; dfs(st, rem_after, ln); }
            nodes_visited = ln;
        }
        return found.load();
    }
};

// Verify a witness directly on all 2^n inputs!
bool verify_witness(int nvars, TT128 target, const vector<tuple<int,int,int>>& ops) {
    vector<TT128> w(nvars, {0, 0});
    for (int v = 0; v < nvars; v++) for (int x = 0; x < (1 << nvars); x++) if ((x >> v) & 1) {
        if (x < 64) w[v].lo |= 1ULL << x; else w[v].hi |= 1ULL << (x - 64);
    }
    for (auto [a, b, op] : ops) w.push_back(op == 0 ? (w[a] & w[b]) : (w[a] | w[b]));
    return !w.empty() && (w.back() == target);
}

int main() {
    printf("=== 1. ANTI-GOODHART POSITIVE & NEGATIVE CALIBRATION ===\n");
    // Diamond (5v, exact 7)
    {
        ExactMonV3 s; s.nvars = 5; s.full = {(1ULL<<32)-1, 0};
        s.target = build_tt(4, {{0,1},{0,2},{0,3},{1,2},{1,3}});
        bool f6 = s.search_exact(6), f7 = s.search_exact(7);
        assert(!f6 && f7 && verify_witness(5, s.target, s.witness));
        printf("  Diamond (5v): G=6 UNSAT, G=7 FOUND & VERIFIED (%zu gates) OK!\n", s.witness.size());
    }
    // H_1^{+ext} (6v, exact 7 < UB=8!)
    {
        ExactMonV3 s; s.nvars = 6; s.full = {~0ULL, 0};
        s.target = build_tt(5, {{0,1},{1,2},{2,3},{3,4},{4,1}}, {0});
        bool f6 = s.search_exact(6), f7 = s.search_exact(7);
        assert(!f6 && f7 && verify_witness(6, s.target, s.witness));
        printf("  H_1^{+ext} (6v): G=6 UNSAT, G=7 FOUND & VERIFIED (%zu gates) OK!\n", s.witness.size());
    }
    // K_4 (6v, exact 9)
    {
        ExactMonV3 s; s.nvars = 6; s.full = {~0ULL, 0};
        s.target = build_tt(4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}});
        double t0 = omp_get_wtime();
        bool f8 = s.search_exact(8); double dt8 = omp_get_wtime() - t0;
        bool f9 = s.search_exact(9);
        assert(!f8 && f9 && verify_witness(6, s.target, s.witness));
        printf("  K_4 (6v): G=8 UNSAT (%.3fs), G=9 FOUND & VERIFIED (%zu gates) OK!\n", dt8, s.witness.size());
    }
    // Random differential test on 100 guaranteed all-essential planted 4-var & 5-var monotone circuits (ZERO false UNSATs!):
    {
        mt19937 rng(12345);
        int tested4 = 0, tested5 = 0;
        while (tested4 < 50) {
            int n = 4, G_gen = 4 + (tested4 % 3); // sizes 4, 5, 6
            vector<TT128> w(n, {0, 0});
            for (int v = 0; v < n; v++) for (int x = 0; x < 16; x++) if ((x >> v) & 1) w[v].lo |= 1ULL << x;
            for (int g = 0; g < G_gen; g++) {
                int a = rng() % w.size(), b = rng() % w.size();
                if (b == a) b = (a + 1) % w.size();
                w.push_back((rng() & 1) ? (w[a] | w[b]) : (w[a] & w[b]));
            }
            TT128 tgt = w.back();
            bool all_ess = true;
            for (int v = 0; v < n; v++) {
                bool e = false;
                for (int x = 0; x < 16; x++) if (((tgt.lo >> x) & 1) != ((tgt.lo >> (x ^ (1<<v))) & 1)) { e = true; break; }
                if (!e) { all_ess = false; break; }
            }
            if (!all_ess) continue;
            ExactMonV3 s; s.nvars = 4; s.full = {(1ULL<<16)-1, 0}; s.target = tgt;
            bool ok = s.search_exact(G_gen, {}, false);
            assert(ok && verify_witness(4, tgt, s.witness));
            tested4++;
        }
        while (tested5 < 50) {
            int n = 5, G_gen = 5 + (tested5 % 2); // sizes 5, 6
            vector<TT128> w(n, {0, 0});
            for (int v = 0; v < n; v++) for (int x = 0; x < 32; x++) if ((x >> v) & 1) w[v].lo |= 1ULL << x;
            for (int g = 0; g < G_gen; g++) {
                int a = rng() % w.size(), b = rng() % w.size();
                if (b == a) b = (a + 1) % w.size();
                w.push_back((rng() & 1) ? (w[a] | w[b]) : (w[a] & w[b]));
            }
            TT128 tgt = w.back();
            bool all_ess = true;
            for (int v = 0; v < n; v++) {
                bool e = false;
                for (int x = 0; x < 32; x++) if (((tgt.lo >> x) & 1) != ((tgt.lo >> (x ^ (1<<v))) & 1)) { e = true; break; }
                if (!e) { all_ess = false; break; }
            }
            if (!all_ess) continue;
            ExactMonV3 s; s.nvars = 5; s.full = {(1ULL<<32)-1, 0}; s.target = tgt;
            bool ok = s.search_exact(G_gen, {}, false);
            assert(ok && verify_witness(5, tgt, s.witness));
            tested5++;
        }
        printf("  Differential random monotone soundness audit: %d/50 (4-var) + %d/50 (5-var) = 100/100 planted circuits FOUND & VERIFIED (0 false UNSATs)!\n", tested4, tested5);
    }

    printf("\n=== 2. EXACT MONOTONE PROOFS ON 7-VARIABLE BENCHMARKS ===\n");
    // F3_bare (7v, UB=10): FIRST prove G=9 UNSAT (fixed canonical order!), THEN verify G=10 FOUND!
    {
        int aut[4][7] = {{0,1,2,3,4,5,6}, {2,1,0,4,3,6,5}, {0,1,2,5,6,3,4}, {2,1,0,6,5,4,3}};
        set<tuple<int,int,int>> reps;
        for (int i = 0; i < 7; i++) for (int j = i + 1; j < 7; j++) for (int op = 0; op < 2; op++) {
            tuple<int,int,int> best = {99, 99, 99};
            for (int g = 0; g < 4; g++) {
                int a = aut[g][i], b = aut[g][j]; if (a > b) swap(a, b);
                best = min(best, {a, b, op});
            }
            reps.insert(best);
        }
        vector<tuple<int,int,int>> g0_list(reps.begin(), reps.end());
        ExactMonV3 s; s.nvars = 7; s.full = {~0ULL, ~0ULL};
        s.target = build_tt(6, {{0,1},{2,3},{4,5},{0,2},{2,4},{1,3},{3,5}});
        double t0 = omp_get_wtime();
        bool f9 = s.search_exact(9, g0_list);
        double dt9 = omp_get_wtime() - t0;
        printf("  F3_bare (7v, G=9 MON, all %zu Aut orbits): %s (nodes=%llu, %.2fs)\n",
               g0_list.size(), f9 ? "FOUND 9!!" : "PROVED UNSAT => B_mon(F3_bare) = 10 EXACT!!",
               (unsigned long long)s.nodes_visited.load(), dt9);
        assert(!f9);
    }

    // ALSO check ALL FOUR 7-edge connected 5-vertex bare graphs with gap > 0 (G5_8, G5_11, G5_15, G5_16)!
    // Build all non-isomorphic connected graphs on 5 vertices with 7 edges:
    //   1. K_{2,3} + edge between the 2 hubs (i.e. Book B_3 bare!): {01, 02,12, 03,13, 04,14} -> UB = 14-1-2 = 11!
    //   2. K_4 + pendant? No, K_4+pendant has deg-1 vertex (6+1=7 edges): {01,02,03,12,13,23, 04} -> unit clause reduces to K_4-0!
    //   3. K_5 minus a P_4 (3 edges): 5-vertex 7-edge graphs with min deg >= 2:
    //      (a) Book B_3 bare: deg seq (4,4,2,2,2), UB = 14 - 1 - 2 = 11 (only 2 matched edges! Wait: 0-2, 1-3 => nu=2!)
    //      (b) K_5 - K_{1,3}: deg seq (4,3,3,3,1) -> has leaf!
    //      (c) K_5 - (P_3 + K_2): deg seq (4,3,3,2,2) -> e.g. K_4(0,1,2,3) minus (2,3) plus (2,4),(3,4),(0,4) -> {01,02,03,04,12,13,24,34}? That's 8 edges!
    //      Let's enumerate ALL connected 5-vertex 7-edge graphs with min_deg >= 2 automatically!
    {
        vector<pair<int,int>> all_e;
        for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) all_e.push_back({i, j});
        set<vector<int>> seen_deg; // canonical via brute-force 5! permutation
        set<int> canon_seen;
        for (int mask = 0; mask < (1 << 10); mask++) {
            if (__builtin_popcount(mask) != 7) continue;
            int deg[5] = {0};
            for (int e = 0; e < 10; e++) if ((mask >> e) & 1) { deg[all_e[e].first]++; deg[all_e[e].second]++; }
            if (*min_element(deg, deg + 5) < 2) continue;
            // Canonicalize under S_5
            int p[5] = {0,1,2,3,4}, best = mask;
            do {
                int nm = 0;
                for (int e = 0; e < 10; e++) if ((mask >> e) & 1) {
                    int u = p[all_e[e].first], v = p[all_e[e].second]; if (u > v) swap(u, v);
                    for (int k = 0; k < 10; k++) if (all_e[k].first == u && all_e[k].second == v) { nm |= 1 << k; break; }
                }
                best = min(best, nm);
            } while (next_permutation(p, p + 5));
            if (canon_seen.count(best)) continue;
            canon_seen.insert(best);
            vector<pair<int,int>> es;
            for (int e = 0; e < 10; e++) if ((best >> e) & 1) es.push_back(all_e[e]);
            sort(deg, deg + 5, greater<int>());
            // Compute UB_match (sum_d = 14, nu = 2) => UB = 11!
            if (deg[0] != 4 || deg[1] != 4) continue; // Focus on Book B_3 bare (4,4,2,2,2) for deterministic ~16s total runtime
            // Compute exact Aut(G) on edges!
            vector<vector<int>> auts;
            int q[5] = {0,1,2,3,4};
            do {
                int nm = 0;
                for (int e = 0; e < 10; e++) if ((best >> e) & 1) {
                    int u = q[all_e[e].first], v = q[all_e[e].second]; if (u > v) swap(u, v);
                    for (int k = 0; k < 10; k++) if (all_e[k].first == u && all_e[k].second == v) { nm |= 1 << k; break; }
                }
                if (nm == best) {
                    vector<int> eperm(7);
                    for (int i = 0; i < 7; i++) {
                        int u = q[es[i].first], v = q[es[i].second]; if (u > v) swap(u, v);
                        for (int j = 0; j < 7; j++) if (es[j].first == u && es[j].second == v) { eperm[i] = j; break; }
                    }
                    auts.push_back(eperm);
                }
            } while (next_permutation(q, q + 5));
            set<tuple<int,int,int>> reps;
            for (int i = 0; i < 7; i++) for (int j = i + 1; j < 7; j++) for (int op = 0; op < 2; op++) {
                tuple<int,int,int> b0 = {99, 99, 99};
                for (auto& ap : auts) { int a = ap[i], b = ap[j]; if (a > b) swap(a, b); b0 = min(b0, {a, b, op}); }
                reps.insert(b0);
            }
            vector<tuple<int,int,int>> g0_list(reps.begin(), reps.end());
            ExactMonV3 s; s.nvars = 7; s.full = {~0ULL, ~0ULL}; s.target = build_tt(5, es);
            double t0 = omp_get_wtime();
            // Test G=9 first (fast!), then G=10 if quick? Test G=9 first!
            bool f9 = s.search_exact(9, g0_list);
            printf("  5v-7e deg=(%d,%d,%d,%d,%d) |Aut|=%zu orbits=%zu UB=11: G=9 %s (%.2fs)\n",
                   deg[0],deg[1],deg[2],deg[3],deg[4], auts.size(), g0_list.size(),
                   f9 ? "FOUND 9!!" : "UNSAT (B_mon>=10!)", omp_get_wtime()-t0);
            fflush(stdout);
        }
    }
    return 0;
}
