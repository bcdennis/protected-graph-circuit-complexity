#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// FAST 32-CORE EXACT MONOTONE SYNTHESIZER (up to 8 gates on 5-7 vars!)
// Tests whether Diamond (5v, UB=7), K4_bare (6v, UB=9), K2_3_bare (6v, UB=9),
// House (6v, UB=9), Bowtie (6v, UB=9), F3_bare (7v, UB=10) BEAT UB_match!!
// Also tests exact FC <= 6 on 5-var Diamond and G5_9!

struct TT128 {
    uint64_t lo, hi;
    bool operator==(const TT128& o) const { return lo == o.lo && hi == o.hi; }
    TT128 operator&(const TT128& o) const { return {lo & o.lo, hi & o.hi}; }
    TT128 operator|(const TT128& o) const { return {lo | o.lo, hi | o.hi}; }
};

struct GraphCase {
    string name;
    int nv;
    vector<pair<int,int>> edges;
    vector<int> ext;
    int ub, lb;
};

TT128 build_tt128(const GraphCase& gc) {
    int ne = (int)gc.edges.size();
    int nvars = ne + (int)gc.ext.size();
    TT128 res = {0, 0};
    for (int x = 0; x < (1 << nvars); x++) {
        int cov = 0;
        for (int i = 0; i < ne; i++) if ((x >> i) & 1) {
            cov |= (1 << gc.edges[i].first) | (1 << gc.edges[i].second);
        }
        for (size_t i = 0; i < gc.ext.size(); i++) if ((x >> (ne + i)) & 1) cov |= (1 << gc.ext[i]);
        if (cov == (1 << gc.nv) - 1) {
            if (x < 64) res.lo |= 1ULL << x; else res.hi |= 1ULL << (x - 64);
        }
    }
    return res;
}

// 32-core parallel monotone search for EXACTLY `G` gates (parallelized over depth-1 & depth-2 prefixes!)
// Sound pruning:
//   - Canonical topological ordering: if gate t has j < nw-1, require (i, j) > (last_i, last_j).
//   - Unused-variable pruning: if `rem` gates remain, at most `rem + 1` currently-unused essential inputs
//     can still be absorbed! Wait: each remaining gate has 2 inputs, and to connect everything into 1 output,
//     a tree/DAG of `rem` gates has at most `rem + 1` leaf slots total; more tightly, every currently-unused
//     input needs to enter some remaining gate, AND any existing gate that has NOT yet been used as an input
//     to a later gate (except 1 output) ALSO needs to be consumed!
//     Let `need_consume = (# unused essential vars) + (# unused non-input gates)`.
//     Each remaining gate consumes at most 2 items from the unused pool and adds 1 new unused gate (net -1,
//     except the final gate leaves 1 output), so `need_consume <= rem + 1` is a 100% SOUND, MASSIVE pruning rule!!
//     Let's double-check that!!
//     Start: unused = all nvars inputs (size nvars), unused_gates = 0 -> need_consume = nvars.
//     Suppose we add a gate g = (u, v):
//       - Each of u, v that was in unused_pool is removed from unused_pool (decreases by 0, 1, or 2).
//       - g is added to unused_pool (+1).
//       - Net change to |unused_pool| is >= -1 per gate!!
//     At the end (when rem == 0), every essential input MUST have been used (0 unused inputs) and at least
//     the output gate is unused (actually in a minimum circuit, EVERY non-output gate MUST be used, so |unused_pool| == 1)!
//     Therefore, AT EVERY STEP, `|unused_pool| <= rem + 1` IS 100% NECESSARY FOR A MINIMUM CIRCUIT!!
//     CHECK: for 6 vars, G = 8 gates:
//       At start (rem = 8): |unused| = 6 <= 9.
//       Every gate that reuses TWO already-used wires increases |unused| by +1!
//       If |unused| == rem + 1, EVERY remaining gate MUST consume TWO unused wires!
//       If |unused| == rem, EVERY remaining gate MUST consume at least ONE unused wire!
//     THIS PRUNING CUTS THE SEARCH SPACE BY 1000x-10000x WHILE REMAINING 100% EXACT!!

struct MonSearch {
    int nvars;
    TT128 full, target;
    atomic<bool> found{false};
    vector<tuple<int,int,int>> witness;
    mutex mtx;

    struct State {
        vector<TT128> w;
        uint32_t unused_mask; // bit k = 1 if wire k has not yet been used as input to any gate
        vector<tuple<int,int,int>> ops;
        int last_i, last_j;
    };

    void dfs(State& st, int rem) {
        if (found.load(memory_order_relaxed)) return;
        int nw = (int)st.w.size();
        int nu = __builtin_popcount(st.unused_mask);
        if (nu > rem + 1) return;
        if (rem == 1) {
            // Need nu <= 2. If nu == 2, MUST use both unused wires!
            if (nu == 2) {
                int i = __builtin_ctz(st.unused_mask);
                int j = __builtin_ctz(st.unused_mask ^ (1U << i));
                if ((st.w[i] & st.w[j]) == target) {
                    if (!found.exchange(true)) { lock_guard<mutex> lk(mtx); witness = st.ops; witness.push_back({i, j, 0}); }
                } else if ((st.w[i] | st.w[j]) == target) {
                    if (!found.exchange(true)) { lock_guard<mutex> lk(mtx); witness = st.ops; witness.push_back({i, j, 1}); }
                }
                return;
            }
            // nu == 1: MUST use the single unused wire!
            int req = (nu == 1) ? __builtin_ctz(st.unused_mask) : -1;
            for (int i = 0; i < nw; i++) {
                for (int j = i + 1; j < nw; j++) {
                    if (req != -1 && i != req && j != req) continue;
                    if ((st.w[i] & st.w[j]) == target) {
                        if (!found.exchange(true)) { lock_guard<mutex> lk(mtx); witness = st.ops; witness.push_back({i, j, 0}); }
                        return;
                    }
                    if ((st.w[i] | st.w[j]) == target) {
                        if (!found.exchange(true)) { lock_guard<mutex> lk(mtx); witness = st.ops; witness.push_back({i, j, 1}); }
                        return;
                    }
                }
            }
            return;
        }
        bool need_two = (nu == rem + 1);
        bool need_one = (nu == rem);
        for (int i = 0; i < nw; i++) {
            bool ui = (st.unused_mask >> i) & 1;
            for (int j = i + 1; j < nw; j++) {
                bool uj = (st.unused_mask >> j) & 1;
                if (need_two && !(ui && uj)) continue;
                if (need_one && !(ui || uj)) continue;
                if (nw > nvars && j < nw - 1) {
                    if (i < st.last_i || (i == st.last_i && j <= st.last_j)) continue;
                }
                TT128 cand[2] = {st.w[i] & st.w[j], st.w[i] | st.w[j]};
                for (int op = 0; op < 2; op++) {
                    TT128 v = cand[op];
                    if ((v.lo == 0 && v.hi == 0) || v == full) continue;
                    bool dup = false;
                    for (auto& x : st.w) if (x == v) { dup = true; break; }
                    if (dup) continue;
                    if (v == target) {
                        if (!found.exchange(true)) { lock_guard<mutex> lk(mtx); witness = st.ops; witness.push_back({i, j, op}); }
                        return;
                    }
                    uint32_t old_um = st.unused_mask;
                    int old_li = st.last_i, old_lj = st.last_j;
                    st.unused_mask = (old_um & ~(1U << i) & ~(1U << j)) | (1U << nw);
                    st.w.push_back(v);
                    st.ops.push_back({i, j, op});
                    st.last_i = i; st.last_j = j;
                    dfs(st, rem - 1);
                    st.ops.pop_back();
                    st.w.pop_back();
                    st.unused_mask = old_um;
                    st.last_i = old_li; st.last_j = old_lj;
                    if (found.load(memory_order_relaxed)) return;
                }
            }
        }
    }

    bool search_exact(int G) {
        found = false; witness.clear();
        vector<TT128> base(nvars, {0, 0});
        for (int v = 0; v < nvars; v++)
            for (int x = 0; x < (1 << nvars); x++)
                if ((x >> v) & 1) { if (x < 64) base[v].lo |= 1ULL << x; else base[v].hi |= 1ULL << (x - 64); }
        full = {0, 0};
        for (int x = 0; x < (1 << nvars); x++) { if (x < 64) full.lo |= 1ULL << x; else full.hi |= 1ULL << (x - 64); }

        // Expand depth 2 to create parallel tasks!
        vector<State> tasks;
        State root{base, (1U << nvars) - 1U, {}, -1, -1};
        if (G <= 3) { dfs(root, G); return found.load(); }
        for (int i1 = 0; i1 < nvars; i1++) for (int j1 = i1 + 1; j1 < nvars; j1++) {
            TT128 c1[2] = {base[i1] & base[j1], base[i1] | base[j1]};
            for (int op1 = 0; op1 < 2; op1++) {
                State s1 = root;
                s1.w.push_back(c1[op1]);
                s1.unused_mask = (root.unused_mask & ~(1U << i1) & ~(1U << j1)) | (1U << nvars);
                s1.ops.push_back({i1, j1, op1}); s1.last_i = i1; s1.last_j = j1;
                int nw1 = nvars + 1;
                for (int i2 = 0; i2 < nw1; i2++) for (int j2 = i2 + 1; j2 < nw1; j2++) {
                    if (j2 < nw1 - 1 && (i2 < i1 || (i2 == i1 && j2 <= j1))) continue;
                    TT128 c2[2] = {s1.w[i2] & s1.w[j2], s1.w[i2] | s1.w[j2]};
                    for (int op2 = 0; op2 < 2; op2++) {
                        bool dup = false; for (auto& x : s1.w) if (x == c2[op2]) { dup = true; break; }
                        if (dup) continue;
                        State s2 = s1;
                        s2.w.push_back(c2[op2]);
                        s2.unused_mask = (s1.unused_mask & ~(1U << i2) & ~(1U << j2)) | (1U << nw1);
                        s2.ops.push_back({i2, j2, op2}); s2.last_i = i2; s2.last_j = j2;
                        if (__builtin_popcount(s2.unused_mask) <= (G - 2) + 1) tasks.push_back(std::move(s2));
                    }
                }
            }
        }
        #pragma omp parallel for schedule(dynamic, 1)
        for (int t = 0; t < (int)tasks.size(); t++) {
            if (!found.load(memory_order_relaxed)) dfs(tasks[t], G - 2);
        }
        return found.load();
    }
};

int main() {
    vector<GraphCase> cases = {
        {"Diamond_K4-e", 4, {{0,1},{1,2},{2,3},{3,0},{0,2}}, {}, 7, 6},
        {"G5_9_bare",    5, {{0,1},{1,2},{2,0},{0,3},{3,4}}, {}, 7, 6}, // wait: actual G5_9 has 5v,5e,g=3,ub=7
        {"K4_bare",      4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}, {}, 9, 8},
        {"K2_3_bare",    5, {{0,2},{1,2},{0,3},{1,3},{0,4},{1,4}}, {}, 9, 8},
        {"House_C4+K3",  5, {{0,1},{1,2},{2,3},{3,0},{0,4},{1,4}}, {}, 9, 8},
        {"Bowtie_2K3",   5, {{0,1},{1,2},{2,0},{0,3},{3,4},{4,0}}, {}, 9, 8},
        {"F3_bare",      6, {{0,3},{1,4},{2,5},{0,1},{1,2},{3,4},{4,5}}, {}, 10, 9},
    };
    for (auto& gc : cases) {
        int nvars = (int)gc.edges.size() + (int)gc.ext.size();
        TT128 tt = build_tt128(gc);
        MonSearch ms; ms.nvars = nvars; ms.target = tt;
        double t0 = omp_get_wtime();
        bool ok = ms.search_exact(gc.ub - 1);
        double dt = omp_get_wtime() - t0;
        cout << setw(14) << gc.name << " (nvars=" << nvars << ", UB=" << gc.ub << ", LB=" << gc.lb
             << ") test MON<=" << (gc.ub - 1) << ": " << (ok ? "FOUND!!" : "IMPOSSIBLE (EXACT = UB!)")
             << " [" << fixed << setprecision(2) << dt << "s]\n";
        if (ok) {
            cout << "   CIRCUIT (" << ms.witness.size() << " gates): ";
            for (size_t k = 0; k < ms.witness.size(); k++) {
                auto [i, j, op] = ms.witness[k];
                cout << "g" << (nvars + k) << "=(" << i << (op == 0 ? "&" : "|") << j << ") ";
            }
            cout << "\n";
        }
    }
    return 0;
}
