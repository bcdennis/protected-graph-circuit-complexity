#include <bits/stdc++.h>
using namespace std;

// Inspect the EXACT failing FIRST_GATE cases (x, a, y, b) of:
//   1. F3_bare (n=7, target=10, E=3)
//   2. Wheel_W4_bare (n=8, target=13, E=5)
//   3. K3_3_bare (n=9, target=14, E=5)
//   4. COVER(Q_3) (n=12, target=19, E=7) [BOTH FC & MON!]
//   5. F4_bare (n=10, target=14 FC & 15 MON)

struct CNF {
    vector<uint64_t> clauses; uint64_t ess_mask = 0;
    int normalize() {
        for (uint64_t c : clauses) if (c == 0) { clauses.assign(1, 0); ess_mask = 0; return 0; }
        if (clauses.empty()) { ess_mask = 0; return 1; }
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep;
        for (uint64_t c : clauses) {
            bool sub = false; for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep); ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c; return 2;
    }
    CNF restrict_var(int v, int val) const {
        CNF r; uint64_t bit = 1ULL << v;
        if (val == 1) { for (uint64_t c : clauses) if (!(c & bit)) r.clauses.push_back(c); }
        else { for (uint64_t c : clauses) r.clauses.push_back(c & ~bit); }
        r.normalize(); return r;
    }
    bool is_const() const { return clauses.empty() || (clauses.size() == 1 && clauses[0] == 0); }
    bool depends_on(int v) const { return (ess_mask >> v) & 1ULL; }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};
struct Hasher { size_t operator()(const vector<uint64_t>& v) const { uint64_t h = 1469598103934665603ULL ^ v.size(); for (uint64_t x : v) h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); return h; } };
bool is_ro(const CNF& f) {
    int k = f.num_ess(); if (k <= 1) return true;
    int vars[64], n = 0; uint64_t m = f.ess_mask; while (m) { vars[n++] = __builtin_ctzll(m); m &= m - 1; }
    int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
        t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
    }
    uint64_t all = (n==64)?~0ULL:((1ULL << n) - 1), vis = 1, q = 1;
    while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) {
        uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
        CNF f1, f2; for (uint64_t c : f.clauses) { if (c & gm) f1.clauses.push_back(c); else f2.clauses.push_back(c); }
        f1.normalize(); f2.normalize(); return is_ro(f1) && is_ro(f2);
    }
    uint64_t cvis = 1, cq = 1;
    while (cq) { int u = __builtin_ctzll(cq); cq &= cq - 1; uint64_t nxt = (~adj[u] & all) & ~cvis; cvis |= nxt; cq |= nxt; }
    if (cvis == all) return false;
    uint64_t mA = 0, mB = 0; for (int i = 0; i < n; i++) { if ((cvis >> i) & 1) mA |= 1ULL << vars[i]; else mB |= 1ULL << vars[i]; }
    vector<uint64_t> cA, cB;
    for (uint64_t c : f.clauses) { uint64_t a = c & mA, b = c & mB; if (!a || !b) return false; cA.push_back(a); cB.push_back(b); }
    sort(cA.begin(), cA.end()); cA.erase(unique(cA.begin(), cA.end()), cA.end());
    sort(cB.begin(), cB.end()); cB.erase(unique(cB.begin(), cB.end()), cB.end());
    if (cA.size() * cB.size() != f.clauses.size()) return false;
    CNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    return fA.clauses.size() == cA.size() && fB.clauses.size() == cB.size() && is_ro(fA) && is_ro(fB);
}
pair<int, CNF> red(CNF f) {
    int s = 0;
    while (!f.is_const()) {
        bool ch = false;
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) { f = f.restrict_var(__builtin_ctzll(c), 1); s++; ch = true; break; }
            if (ch) continue;
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int sn = 0; uint64_t em = f.ess_mask;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1; uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                bool d = false; for (int j = 0; j < sn; j++) if (sigs[j] == sig) { f = f.restrict_var(v, 0); s++; ch = true; d = true; break; }
                if (d) break; sigs[sn++] = sig;
            }
            if (ch) continue;
        }
        int n = f.num_ess();
        if (n >= 2 && m >= 2) {
            int vars[64], k = 0; uint64_t em2 = f.ess_mask; while (em2) { vars[k++] = __builtin_ctzll(em2); em2 &= em2 - 1; }
            int loc[64]; for (int i = 0; i < k; i++) loc[vars[i]] = i;
            uint64_t adj[64] = {0};
            for (uint64_t c : f.clauses) {
                uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (k==64)?~0ULL:((1ULL << k) - 1), unv = all;
            while (unv) {
                int st = __builtin_ctzll(unv); uint64_t vis = 1ULL << st, q = 1ULL << st;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                unv &= ~vis;
                if (vis != all) {
                    uint64_t gm = 0; for (int i = 0; i < k; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
                    CNF fc, fr; for (uint64_t c : f.clauses) { if (c & gm) fc.clauses.push_back(c); else fr.clauses.push_back(c); }
                    fc.normalize(); fr.normalize();
                    if (!fr.is_const() && is_ro(fc)) { s += fc.num_ess(); f = fr; ch = true; break; }
                }
            }
            if (ch) continue;
        }
        break;
    }
    return {s, f};
}

struct Solver {
    bool monotone = false;
    unordered_map<vector<uint64_t>, pair<int,int>, Hasher> memo;
    bool check_e2(const CNF& f, const int* vars, int n, const vector<CNF>& f0, const vector<CNF>& f1) {
        if (n < 4) return false;
        for (int i = 0; i < n; i++) if (f0[i].num_ess() != n - 1 || f1[i].num_ess() != n - 1) return false;
        if (n >= 5) return true;
        vector<bool> ro_both(n, false);
        for (int i = 0; i < n; i++) ro_both[i] = is_ro(f0[i]) && is_ro(f1[i]);
        for (int i = 0; i < n; i++) if (ro_both[i])
            for (int j = i + 1; j < n; j++) if (ro_both[j]) {
                CNF c00 = f0[i].restrict_var(vars[j], 0), c01 = f0[i].restrict_var(vars[j], 1);
                CNF c10 = f1[i].restrict_var(vars[j], 0), c11 = f1[i].restrict_var(vars[j], 1);
                if (c01.clauses == c10.clauses || c00.clauses == c11.clauses) return false;
            }
        return true;
    }
    int exact_lb(const CNF& f) {
        for (int t = 1; t <= 40; t++) if (!prove(f, t)) return t - 1;
        return 40;
    }
    bool prove(const CNF& f_in, int target) {
        if (target <= 0) return true;
        if (f_in.is_const()) return false;
        auto [sv, f] = red(f_in); int need = target - sv;
        if (need <= 0) return true; if (f.is_const()) return false;
        int n = f.num_ess();
        if (n - 1 >= need) return true;
        if (n == need && !is_ro(f)) return true;
        auto it = memo.find(f.clauses);
        if (it != memo.end()) { if (it->second.first >= need) return true; if (it->second.second <= need) return false; }
        auto rec = [&](bool ok) {
            auto& e = memo[f.clauses]; if (e.second == 0) e = {-1, 1000};
            if (ok) e.first = max(e.first, need); else e.second = min(e.second, need);
            return ok;
        };
        int vars[64], k = 0; uint64_t em = f.ess_mask; while (em) { vars[k++] = __builtin_ctzll(em); em &= em - 1; }
        vector<CNF> f0(n), f1(n);
        for (int i = 0; i < n; i++) { f0[i] = f.restrict_var(vars[i], 0); f1[i] = f.restrict_var(vars[i], 1); }
        if (need <= n + 2 && check_e2(f, vars, n, f0, f1)) return rec(true);
        for (int i = 0; i < n; i++) {
            if (!f0[i].is_const() && prove(f0[i], need - 1)) return rec(true);
            if (!f1[i].is_const() && prove(f1[i], need - 1)) return rec(true);
        }
        vector<pair<int,int>> f1c;
        for (int i = 0; i < n; i++) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            bool ok0 = prove(f0[i], need - 2), ok1 = prove(f1[i], need - 2);
            if (ok0 && ok1) return rec(true);
            if (ok0) f1c.push_back({i, 1}); else if (ok1) f1c.push_back({i, 0});
        }
        for (size_t p = 0; p < f1c.size(); p++) {
            int i = f1c[p].first, a1 = f1c[p].second, v1 = vars[i];
            const CNF& fa1 = a1==0?f0[i]:f1[i], &fn1 = a1==0?f1[i]:f0[i];
            for (size_t q = p + 1; q < f1c.size(); q++) {
                int j = f1c[q].first, a2 = f1c[q].second, v2 = vars[j];
                const CNF& fa2 = a2==0?f0[j]:f1[j];
                if (fa1.depends_on(v2) && fa2.depends_on(v1)) {
                    CNF faa = fa1.restrict_var(v2, a2);
                    if (!faa.is_const() && prove(faa, need - 4)) return rec(true);
                }
                bool can_share = (!monotone || a1 == a2) && !fa1.depends_on(v2) && !fa2.depends_on(v1) && fa1.clauses == fa2.clauses;
                if (can_share && !prove(fa1, need - 2)) {
                    CNF fnn = fn1.restrict_var(v2, 1 - a2);
                    if (fnn.is_const() || !prove(fnn, need - 1)) continue;
                }
                CNF fnn = fn1.restrict_var(v2, 1 - a2); if (!fnn.is_const() && prove(fnn, need - 2)) return rec(true);
                CNF fan = fa1.restrict_var(v2, 1 - a2); if (!fan.is_const() && prove(fan, need - 3)) return rec(true);
                CNF fna = fn1.restrict_var(v2, a2); if (!fna.is_const() && prove(fna, need - 3)) return rec(true);
            }
        }
        if (n < 2) return rec(false);
        bool fg = true;
        for (int i = 0; i < n && fg; i++) for (int j = i + 1; j < n && fg; j++) {
            int x = vars[i], y = vars[j];
            for (int a = 0; a < 2 && fg; a++) {
                const CNF& fxc = a==0?f0[i]:f1[i]; int dy = fxc.depends_on(y)?2:1;
                for (int b = 0; b < 2 && fg; b++) {
                    if (monotone && a != b) continue;
                    const CNF& fyc = b==0?f0[j]:f1[j]; int dx = fyc.depends_on(x)?2:1;
                    const CNF& fxnc = a==0?f1[i]:f0[i], &fync = b==0?f1[j]:f0[j];
                    bool ok = (!fxc.is_const() && prove(fxc, need-(dx+1))) || (!fyc.is_const() && prove(fyc, need-(dy+1))) ||
                              (dx==2 && !fxnc.is_const() && prove(fxnc, need-2)) || (dy==2 && !fync.is_const() && prove(fync, need-2)) ||
                              (dx==2 && !fxc.is_const() && !fxnc.is_const() && prove(fxc, need-4) && prove(fxnc, need-3)) ||
                              (dy==2 && !fyc.is_const() && !fync.is_const() && prove(fyc, need-4) && prove(fync, need-3));
                    if (!ok && dx==2 && dy==2 && !fxnc.is_const() && !fync.is_const() && prove(fxnc, need-3) && prove(fync, need-3)) {
                        CNF fab = fxc.restrict_var(y, 1-b), fba = fxnc.restrict_var(y, b);
                        if ((!fab.is_const() && prove(fab, need-5)) || (!fba.is_const() && prove(fba, need-5))) ok = true;
                        if (!ok && monotone && a == b) {
                            CNF snc2 = fxnc.restrict_var(y, 1-b);
                            if (!snc2.is_const() && prove(snc2, need-5) &&
                                ((!fxc.is_const() && prove(fxc, need-5)) || (!fyc.is_const() && prove(fyc, need-5)))) ok = true;
                        }
                    }
                    if (!ok && dx+dy>=3) for (int cv=0;cv<2&&!ok;cv++) for (int dv=0;dv<2&&!ok;dv++) {
                        CNF fcd = (cv==0?f0[i]:f1[i]).restrict_var(y, dv);
                        if (!fcd.is_const() && prove(fcd, need-(dx+dy))) ok = true;
                    }
                    if (!ok) fg = false;
                }
            }
        }
        return rec(fg);
    }

    void diagnose(string name, const CNF& f, int need, const vector<pair<int,int>>& edges) {
        printf("\n=== DIAGNOSE %s (%s, n=%d, target=%d) ===\n", name.c_str(), monotone?"MON":"FC", f.num_ess(), need);
        int n = f.num_ess();
        vector<int> lb0(n), lb1(n);
        for (int i = 0; i < n; i++) {
            lb0[i] = exact_lb(f.restrict_var(i, 0));
            lb1[i] = exact_lb(f.restrict_var(i, 1));
            printf("  e%2d (%d-%d): f0=%2d, f1=%2d\n", i, edges[i].first, edges[i].second, lb0[i], lb1[i]);
        }
        int tot_fail = 0;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
                if (monotone && a != b) continue;
                CNF fxc = f.restrict_var(i, a), fxnc = f.restrict_var(i, 1-a);
                CNF fyc = f.restrict_var(j, b), fync = f.restrict_var(j, 1-b);
                int dy = fxc.depends_on(j) ? 2 : 1;
                int dx = fyc.depends_on(i) ? 2 : 1;
                int lxc = a==0?lb0[i]:lb1[i], lxnc = a==0?lb1[i]:lb0[i];
                int lyc = b==0?lb0[j]:lb1[j], lync = b==0?lb1[j]:lb0[j];
                bool ok = (lxc >= need-(dx+1)) || (lyc >= need-(dy+1)) ||
                          (dx==2 && lxnc >= need-2) || (dy==2 && lync >= need-2) ||
                          (dx==2 && lxc >= need-4 && lxnc >= need-3) ||
                          (dy==2 && lyc >= need-4 && lync >= need-3);
                int l00 = exact_lb(f.restrict_var(i,0).restrict_var(j,0));
                int l01 = exact_lb(f.restrict_var(i,0).restrict_var(j,1));
                int l10 = exact_lb(f.restrict_var(i,1).restrict_var(j,0));
                int l11 = exact_lb(f.restrict_var(i,1).restrict_var(j,1));
                if (!ok && dx==2 && dy==2 && lxnc >= need-3 && lync >= need-3) {
                    int lab = (a==0?(1-b==0?l00:l01):(1-b==0?l10:l11));
                    int lba = (1-a==0?(b==0?l00:l01):(b==0?l10:l11));
                    if (lab >= need-5 || lba >= need-5) ok = true;
                    if (!ok && monotone && a==b) {
                        int lnc2 = (1-a==0?(1-b==0?l00:l01):(1-b==0?l10:l11));
                        if (lnc2 >= need-5 && (lxc >= need-5 || lyc >= need-5)) ok = true;
                    }
                }
                if (!ok && dx+dy >= 3) {
                    if (max({l00,l01,l10,l11}) >= need - (dx+dy)) ok = true;
                }
                if (!ok) {
                    tot_fail++;
                    if (tot_fail <= 12) {
                        printf("  FAIL FG (e%d[%d-%d]=%d, e%d[%d-%d]=%d): dx=%d dy=%d | lxc=%d lxnc=%d lyc=%d lync=%d | 2var=[00:%d,01:%d,10:%d,11:%d]\n",
                               i, edges[i].first, edges[i].second, a, j, edges[j].first, edges[j].second, b,
                               dx, dy, lxc, lxnc, lyc, lync, l00, l01, l10, l11);
                    }
                }
            }
        }
        printf("  TOTAL FAILING SIGNED FIRST-GATE CASES: %d\n", tot_fail);
    }
};

CNF make_g(int nv, const vector<pair<int,int>>& e) {
    CNF f; f.clauses.assign(nv, 0);
    for (int i = 0; i < (int)e.size(); i++) { f.clauses[e[i].first] |= 1ULL<<i; f.clauses[e[i].second] |= 1ULL<<i; }
    f.normalize(); return f;
}

int main() {
    {
        vector<pair<int,int>> e = {{0,1},{2,3},{4,5},{0,2},{2,4},{1,3},{3,5}};
        Solver s; s.monotone = false; s.diagnose("F3_bare", make_g(6, e), 10, e);
        Solver sm; sm.monotone = true; sm.diagnose("F3_bare", make_g(6, e), 10, e);
    }
    {
        vector<pair<int,int>> e = {{0,1},{0,2},{0,3},{0,4},{1,2},{2,3},{3,4},{4,1}};
        Solver s; s.monotone = false; s.diagnose("Wheel_W4_bare", make_g(5, e), 13, e);
        Solver sm; sm.monotone = true; sm.diagnose("Wheel_W4_bare", make_g(5, e), 13, e);
    }
    {
        vector<pair<int,int>> e;
        for (int u = 0; u < 8; u++) for (int b = 0; b < 3; b++) { int v = u ^ (1 << b); if (u < v) e.push_back({u, v}); }
        Solver sm; sm.monotone = true; sm.diagnose("COVER(Q_3)", make_g(8, e), 19, e);
        Solver sf; sf.monotone = false; sf.diagnose("COVER(Q_3)", make_g(8, e), 19, e);
    }
    return 0;
}
