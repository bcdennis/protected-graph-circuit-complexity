// Adversarial false-positive hunter for FC (U_2) gate-elimination rules.
// Exhaustively enumerates ALL minimum FC circuits (2-input AND/OR with free negations)
// on n inputs up to Kmax gates (canonical topological order, valid min-circuit pruning only),
// computes exact B(f) for every monotone f on n vars with B(f) <= Kmax, and for EVERY minimum
// circuit tests every rule/lemma claim at need = B(f)+1 (|C| = need-1):
//   * FIRST_GATE km=1..14 (Rules A km=10, B km=11/12, C km=13/14) must NOT kill any quad that occurs
//     as a first gate of an actual minimum circuit;
//   * Lemma P3, Lemma P4 premises must never hold at a fanout>=2 first-gate input;
//   * partial-hypothesis structural conclusions of Rule A steps 1-4, Rule B steps 1-3,
//     DAG_DESCENT_FG steps 1-3, 5, 6 must hold in every min circuit whose premises hold;
//   * global DAG_DESCENT_FG / aggregated FIRST_GATE must never certify need = B(f)+1;
//   * Universal Disjoint ESS / NON_RO conjunction theorem on every disjoint factorization.
// Build: g++ -O3 -march=native -std=c++20 -fopenmp fp_hunter.cpp -o fp_hunter
// Run:   ./fp_hunter n Kmax [all]     ('all' => target all functions, n<=4; default monotone only)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint64_t u64;

static int N;            // inputs
static u64 MASK;
static u64 VAR[8];       // truth table of x_i
static u64 POS[8];       // positions where x_i = 1
static bool ALLF = false;

// ---------- function table ----------
static vector<u64> FUNCS;          // sorted list of target functions (monotone or all, normalized)
static vector<int8_t> BTAB;        // exact B, -1 unknown
static vector<int8_t> PREV;        // known before current level
static inline int fidx(u64 f) {
    auto it = lower_bound(FUNCS.begin(), FUNCS.end(), f);
    if (it == FUNCS.end() || *it != f) return -1;
    return (int)(it - FUNCS.begin());
}
static inline bool isconst(u64 f) { return f == 0 || f == MASK; }
static inline u64 restr(u64 f, int v, int c) {
    int sh = 1 << v;
    if (c) { u64 t = f & POS[v]; return t | (t >> sh); }
    u64 t = f & ~POS[v] & MASK; return (t | (t << sh)) & MASK;
}
static inline bool dep(u64 f, int v) { return restr(f, v, 0) != restr(f, v, 1); }
static inline bool ismono(u64 f) {
    for (int v = 0; v < N; v++) {
        u64 lo = f & ~POS[v] & MASK;            // f at x_v=0 (in low positions)
        u64 hi = (f & POS[v]) >> (1 << v);      // f at x_v=1 shifted to low positions
        if (lo & ~hi) return false;
    }
    return true;
}
// normalization for table lookup: monotone mode -> f itself (must be monotone); all mode -> f with f(0)=0
static inline u64 normf(u64 f) { if (ALLF) return (f & 1) ? (~f & MASK) : f; return f; }
static inline int Bof(u64 f) {   // exact B of restriction (constant => 0)
    if (isconst(f)) return 0;
    int id = fidx(normf(f));
    if (id < 0) return 127;      // should not happen
    int b = BTAB[id];
    return b < 0 ? 100 : b;      // unknown => > Kmax (valid lower bound only); flagged separately
}
static atomic<long> UNKNOWN_LOOKUPS{0};
static inline int Bq(u64 f) { int b = Bof(f); if (b >= 100) UNKNOWN_LOOKUPS++; return b; }
static inline int ess(u64 f) { int m = 0; for (int v = 0; v < N; v++) if (dep(f, v)) m |= 1 << v; return m; }

// ---------- rules (mirror verify_q3_19_kernel.py check_fg_quad) ----------
static bool ruleC(u64 f, int need, int x, int y, int a, int b, int km);
// returns true if FIRST_GATE mode km kills quad (x,y,a,b) at need
static bool kills(u64 f, int need, int x, int y, int a, int b, int km) {
    u64 fxc = restr(f, x, a), fxnc = restr(f, x, 1 - a), fyc = restr(f, y, b), fync = restr(f, y, 1 - b);
    int dy = dep(fxc, y) ? 2 : 1, dx = dep(fyc, x) ? 2 : 1;
    u64 fnn = restr(fxnc, y, 1 - b);
    switch (km) {
    case 1: return !isconst(fxc) && Bq(fxc) >= need - (dx + 1);
    case 2: return !isconst(fyc) && Bq(fyc) >= need - (dy + 1);
    case 3: return dx == 2 && !isconst(fxnc) && Bq(fxnc) >= need - 2;
    case 4: return dy == 2 && !isconst(fync) && Bq(fync) >= need - 2;
    case 5: return dx == 2 && !isconst(fxc) && !isconst(fxnc) && Bq(fxc) >= need - 4 && Bq(fxnc) >= need - 3;
    case 6: return dy == 2 && !isconst(fyc) && !isconst(fync) && Bq(fyc) >= need - 4 && Bq(fync) >= need - 3;
    case 7: { u64 fab = restr(fxc, y, 1 - b);
        return dx == 2 && dy == 2 && !isconst(fxnc) && !isconst(fync) && !isconst(fab) &&
               Bq(fxnc) >= need - 3 && Bq(fync) >= need - 3 && Bq(fab) >= need - 5; }
    case 8: { u64 fba = restr(fxnc, y, b);
        return dx == 2 && dy == 2 && !isconst(fxnc) && !isconst(fync) && !isconst(fba) &&
               Bq(fxnc) >= need - 3 && Bq(fync) >= need - 3 && Bq(fba) >= need - 5; }
    case 9: { if (dx + dy < 3) return false;
        for (int cv = 0; cv < 2; cv++) for (int dv = 0; dv < 2; dv++) {
            u64 fc = restr(f, x, cv); if (isconst(fc)) continue;
            u64 fcd = restr(fc, y, dv); if (isconst(fcd)) continue;
            if (Bq(fcd) >= need - (dx + dy)) return true; }
        return false; }
    case 10: {
        if (!(dx == 2 && dy == 2)) return false;
        if (isconst(fxnc) || isconst(fync) || isconst(fxc) || isconst(fyc) || isconst(fnn)) return false;
        return Bq(fxnc) >= need - 3 && Bq(fync) >= need - 3 && Bq(fnn) >= need - 5 &&
               (Bq(fxc) >= need - 5 || Bq(fyc) >= need - 5); }
    case 11: {
        if (dx != 2 || isconst(fync) || isconst(fxnc) || isconst(fxc) || isconst(fyc) || isconst(fnn)) return false;
        return Bq(fync) >= need - 2 && Bq(fxnc) >= need - 3 && Bq(fxc) >= need - 5 && Bq(fnn) >= need - 4; }
    case 12: {
        if (dy != 2 || isconst(fxnc) || isconst(fync) || isconst(fyc) || isconst(fxc) || isconst(fnn)) return false;
        return Bq(fxnc) >= need - 2 && Bq(fync) >= need - 3 && Bq(fyc) >= need - 5 && Bq(fnn) >= need - 4; }
    case 13: case 14: return ruleC(f, need, x, y, a, b, km);
    }
    return false;
}
static bool ruleC(u64 f, int need, int x, int y, int a, int b, int km) {
    u64 fxc = restr(f, x, a), fxnc = restr(f, x, 1 - a), fyc = restr(f, y, b), fync = restr(f, y, 1 - b);
    int dy = dep(fxc, y) ? 2 : 1, dx = dep(fyc, x) ? 2 : 1;
    int tv, tc;
    if (km == 13) {
        if (!(dx == 2 && !isconst(fync) && !isconst(fxnc) && !isconst(fxc) && !isconst(fyc))) return false;
        if (!(Bq(fync) >= need - 2 && Bq(fxnc) >= need - 3 && Bq(fxc) >= need - 5)) return false;
        tv = y; tc = b;
    } else {
        if (!(dy == 2 && !isconst(fxnc) && !isconst(fync) && !isconst(fyc) && !isconst(fxc))) return false;
        if (!(Bq(fxnc) >= need - 2 && Bq(fync) >= need - 3 && Bq(fyc) >= need - 5)) return false;
        tv = x; tc = a;
    }
    // candidates
    vector<pair<int,int>> cand;
    for (int v = 0; v < N; v++) { if (!dep(f, v)) continue;
        for (int c = 0; c < 2; c++) { u64 fn = restr(f, v, 1 - c); if (isconst(fn)) continue;
            if (Bq(fn) >= need - 2) cand.push_back({v, c}); } }
    bool tin = false; for (auto &p : cand) if (p.first == tv && p.second == tc) tin = true;
    if (!tin) return false;
    int M = cand.size();
    for (int mask = 1; mask < (1 << M); mask++) {
        vector<pair<int,int>> U; int used = 0; bool ok = true, hasT = false;
        for (int i = 0; i < M; i++) if (mask >> i & 1) {
            if (used >> cand[i].first & 1) { ok = false; break; }
            used |= 1 << cand[i].first; U.push_back(cand[i]);
            if (cand[i].first == tv && cand[i].second == tc) hasT = true; }
        if (!ok || !hasT || U.size() < 2) continue;
        int uc = U.size();
        vector<u64> fcs(uc); for (int i = 0; i < uc; i++) fcs[i] = restr(f, U[i].first, U[i].second);
        for (int i = 0; i < uc && ok; i++) for (int j = i + 1; j < uc && ok; j++)
            if (!(dep(fcs[i], U[j].first) || dep(fcs[j], U[i].first) || fcs[i] != fcs[j])) ok = false;
        if (!ok) continue;
        u64 fs = f; for (auto &p : U) fs = restr(fs, p.first, p.second);
        if (isconst(fs)) continue;
        int r = 0; bool tR = false;
        for (int i = 0; i < uc; i++) { u64 g = f; for (int j = 0; j < uc; j++) if (j != i) g = restr(g, U[j].first, U[j].second);
            if (dep(g, U[i].first)) { r++; if (U[i].first == tv) tR = true; } }
        if (tR) continue;
        for (int i = 0; i < uc && ok; i++) if (U[i].first != tv && !dep(fcs[i], tv)) ok = false;
        if (!ok) continue;
        if (Bq(fs) >= need - (uc + r) - 1) return true;
    }
    return false;
}
// DAG_DESCENT quad qualification (km==99 branch) incl. Check-6 essentiality
static bool descentQual(u64 f, int need, int x, int y, int a, int b, int *zout) {
    if (a != 1 || b != 1) return false;
    u64 fxc = restr(f, x, 1), fxnc = restr(f, x, 0), fyc = restr(f, y, 1);
    int dy = dep(fxc, y) ? 2 : 1, dx = dep(fyc, x) ? 2 : 1;
    if (dx != 2 || dy != 2) return false;
    int E = ess(f);
    for (int z = 0; z < N; z++) {
        if (z == x || z == y || !(E >> z & 1)) continue;
        u64 f00 = restr(fxnc, y, 0), f00z1 = restr(f00, z, 1), f10 = restr(fxc, y, 0), f10z0 = restr(f10, z, 0),
            f01 = restr(fxnc, y, 1), f01z0 = restr(f01, z, 0);
        if (isconst(f00) || isconst(f00z1) || isconst(f10) || isconst(f10z0) || isconst(f01) || isconst(f01z0)) continue;
        if (!(dep(f00, z) && dep(f10, z) && dep(f01, z) && dep(fxc, z) && dep(fyc, z))) continue;
        if (!(Bq(f00) >= need - 6 && Bq(f00z1) >= need - 7 && Bq(f10) >= need - 6 && Bq(f10z0) >= need - 7 &&
              Bq(f01) >= need - 6 && Bq(f01z0) >= need - 7)) continue;
        u64 fz1 = restr(f, z, 1); bool ok = true;
        for (int w = 0; w < N; w++) if ((E >> w & 1) && w != x && w != y && w != z && !dep(fz1, w)) ok = false;
        if (!ok) continue;
        if (zout) *zout = z;
        return true;
    }
    return false;
}
static bool hyp1(u64 f, int need) {
    int E = ess(f);
    for (int v = 0; v < N; v++) if (E >> v & 1) {
        u64 f0 = restr(f, v, 0), f1 = restr(f, v, 1);
        if (isconst(f0) || isconst(f1) || Bq(f0) < need - 3 || Bq(f1) < need - 5) return false; }
    return true;
}
static bool anyKill(u64 f, int need, int x, int y, int a, int b, int *kmout = nullptr) {
    for (int km = 1; km <= 14; km++) if (kills(f, need, x, y, a, b, km)) { if (kmout) *kmout = km; return true; }
    return false;
}
static bool dagDescent(u64 f, int need) {
    int E = ess(f); if (__builtin_popcount(E) < 3) return false;
    if (!hyp1(f, need)) return false;
    for (int x = 0; x < N; x++) if (E >> x & 1) for (int y = x + 1; y < N; y++) if (E >> y & 1)
        for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++)
            if (!anyKill(f, need, x, y, a, b) && !descentQual(f, need, x, y, a, b, nullptr)) return false;
    return true;
}
static bool firstGateAll(u64 f, int need) {
    int E = ess(f); if (__builtin_popcount(E) < 2) return false;
    for (int x = 0; x < N; x++) if (E >> x & 1) for (int y = x + 1; y < N; y++) if (E >> y & 1)
        for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) if (!anyKill(f, need, x, y, a, b)) return false;
    return true;
}

// ---------- statistics ----------
struct Stat { atomic<long> premise{0}, viol{0}; };
static map<string, Stat*> STATS;
static mutex LOGMU; static FILE *LOGF;
static long MAXLOG = 40;
static map<string,long> LOGCNT;
static Stat *S(const string &k) { return STATS.at(k); }
static void initStats() {
    const char *names[] = {"KILL_km1","KILL_km2","KILL_km3","KILL_km4","KILL_km5","KILL_km6","KILL_km7","KILL_km8",
        "KILL_km9","KILL_km10_RuleA","KILL_km11_RuleB","KILL_km12_RuleB","KILL_km13_RuleC","KILL_km14_RuleC",
        "LemmaP3","LemmaP4","RuleA_steps1-4","RuleB_steps1-3","DAG_steps1-3","DAG_step5","DAG_step6",
        "FIRSTGATE_true_positive_at_B","GLOBAL_FIRSTGATE_at_B+1","GLOBAL_DAG_DESCENT_at_B+1","GLOBAL_DAG_DESCENT_at_B",
        "DisjointESS","DisjointNONRO", "TRUEPOS_km10_at_B", "TRUEPOS_km11_12_at_B", "TRUEPOS_km13_14_at_B"};
    for (auto n : names) STATS[n] = new Stat();
}
static void logv(const string &k, const string &msg) {
    lock_guard<mutex> g(LOGMU);
    if (LOGCNT[k]++ < MAXLOG) { fprintf(LOGF, "[VIOLATION %s] %s\n", k.c_str(), msg.c_str()); fflush(LOGF); }
}
static string hexs(u64 f) { char b[40]; snprintf(b, 40, "0x%016llx", (unsigned long long)f); return b; }

// ---------- enumeration ----------
struct Gate { uint8_t i, j, a, b; };
static int K;  // current level
struct Ctx {
    Gate g[16]; u64 tt[24]; u64 cn[24]; int cons[24]; int U;
};
static inline u64 canon(u64 v) { return (v & 1) ? (~v & MASK) : v; }

static string circStr(const Ctx &c) {
    string s;
    for (int t = 0; t < K; t++) { char b[64]; snprintf(b, 64, "g%d=[n%d==%d]|[n%d==%d] ", N + t, c.g[t].i, c.g[t].a, c.g[t].j, c.g[t].b); s += b; }
    return s;
}

// per-min-circuit tests
static void testCircuit(const Ctx &c, u64 f) {
    int need = K + 1;
    int nn = N + K;
    vector<vector<int>> out(nn);
    for (int t = 0; t < K; t++) { out[c.g[t].i].push_back(N + t); out[c.g[t].j].push_back(N + t); }
    auto ctrlAt = [&](int src, int gate) -> int { const Gate &G = c.g[gate - N]; return G.i == src ? G.a : G.b; };
    auto other = [&](int gate, int src) -> int { const Gate &G = c.g[gate - N]; return G.i == src ? G.j : G.i; };
    auto consumes = [&](int gate, int src) -> bool { const Gate &G = c.g[gate - N]; return G.i == src || G.j == src; };
    auto fo = [&](int node) { return (int)out[node].size(); };
    // collect first gates
    vector<int> firsts;
    for (int t = 0; t < K; t++) if (c.g[t].i < N && c.g[t].j < N) firsts.push_back(N + t);
    bool allFirstOK = true;  // every first-gate quad present is killed-or-descent (for DAG step 5)
    for (int g : firsts) { const Gate &G = c.g[g - N];
        if (!anyKill(f, need, G.i, G.j, G.a, G.b) && !descentQual(f, need, G.i, G.j, G.a, G.b, nullptr)) allFirstOK = false; }
    for (int g : firsts) {
        const Gate &G = c.g[g - N];
        int x = G.i, y = G.j, a = G.a, b = G.b;
        // 1) per-quad kill test
        for (int km = 1; km <= 14; km++) {
            static const char *kn[] = {"","KILL_km1","KILL_km2","KILL_km3","KILL_km4","KILL_km5","KILL_km6","KILL_km7","KILL_km8",
                "KILL_km9","KILL_km10_RuleA","KILL_km11_RuleB","KILL_km12_RuleB","KILL_km13_RuleC","KILL_km14_RuleC"};
            S(kn[km])->premise++;
            if (kills(f, need, x, y, a, b, km)) { S(kn[km])->viol++;
                logv(kn[km], "f=" + hexs(f) + " B=" + to_string(K) + " quad=(" + to_string(x) + "," + to_string(y) + "," + to_string(a) + "," + to_string(b) + ") circuit: " + circStr(c)); }
        }
        // 2) Lemma P3 / P4 on each input
        for (int side = 0; side < 2; side++) {
            int v = side ? y : x, cv = side ? b : a;
            if (fo(v) < 2) continue;
            u64 fc = restr(f, v, cv), fnc = restr(f, v, 1 - cv);
            if (!isconst(fc)) { S("LemmaP3")->premise++;
                if (Bq(fc) > K - 3) { S("LemmaP3")->viol++; logv("LemmaP3", "f=" + hexs(f) + " v=" + to_string(v) + " " + circStr(c)); } }
            if (!isconst(fc) && !isconst(fnc)) {
                if (Bq(fnc) >= need - 3) S("LemmaP4")->premise++;
                if (Bq(fnc) >= need - 3 && Bq(fc) >= need - 4) { S("LemmaP4")->viol++; logv("LemmaP4", "f=" + hexs(f) + " v=" + to_string(v) + " " + circStr(c)); } }
        }
        u64 fxc = restr(f, x, a), fxnc = restr(f, x, 1 - a), fyc = restr(f, y, b), fync = restr(f, y, 1 - b);
        int dy = dep(fxc, y) ? 2 : 1, dx = dep(fyc, x) ? 2 : 1;
        u64 fnn = restr(fxnc, y, 1 - b);
        // 3) Rule A steps 1-4 (premises: all Rule A bounds except the final x=a / y=b bound)
        if (dx == 2 && dy == 2 && !isconst(fxnc) && !isconst(fync) && !isconst(fnn) && !isconst(fxc) && !isconst(fyc) &&
            Bq(fxnc) >= need - 3 && Bq(fync) >= need - 3 && Bq(fnn) >= need - 5) {
            S("RuleA_steps1-4")->premise++;
            string why;
            if (fo(x) != 2 || fo(y) != 2) why = "fo(x),fo(y)!=2";
            else {
                int h1 = out[x][0] == g ? out[x][1] : out[x][0], h2 = out[y][0] == g ? out[y][1] : out[y][0];
                if (ctrlAt(x, h1) != a || ctrlAt(y, h2) != b) why = "h ctrl";
                else if (h1 == h2) why = "h1==h2";
                else if (consumes(h1, g) || consumes(h2, g)) why = "h in out(g*)";
                else if (fo(g) != 1) why = "fo(g*)!=1";
                else if (ctrlAt(g, out[g][0]) != 1) why = "g* ctrl at s* != c_ctrl";
            }
            if (!why.empty()) { S("RuleA_steps1-4")->viol++; logv("RuleA_steps1-4", why + " f=" + hexs(f) + " " + circStr(c)); }
        }
        // 4) Rule B steps 1-3 (km=11 orientation; and km=12 by symmetry)
        for (int sw = 0; sw < 2; sw++) {
            int X = sw ? y : x, Y = sw ? x : y, A = sw ? b : a, Bc = sw ? a : b;
            u64 fXc = restr(f, X, A), fXnc = restr(f, X, 1 - A), fYc = restr(f, Y, Bc), fYnc = restr(f, Y, 1 - Bc);
            int dX = dep(fYc, X) ? 2 : 1;
            if (dX == 2 && !isconst(fYnc) && !isconst(fXnc) && !isconst(fXc) && !isconst(fYc) &&
                Bq(fYnc) >= need - 2 && Bq(fXnc) >= need - 3 && Bq(fXc) >= need - 5) {
                S("RuleB_steps1-3")->premise++;
                string why;
                if (fo(Y) != 1) why = "fo(y)!=1";
                else if (fo(X) != 2) why = "fo(x)!=2";
                else {
                    int h1 = out[X][0] == g ? out[X][1] : out[X][0];
                    if (ctrlAt(X, h1) != A) why = "h1 ctrl";
                    else if (consumes(h1, g)) why = "h1 in out(g*)";
                    else if (fo(g) != 1) why = "fo(g*)!=1";
                    else { int s = out[g][0];
                        for (int t1 : out[h1]) if (t1 == s) why = "common successor";
                        if (why.empty() && ctrlAt(g, s) != 0) why = "g* ctrl at s* != 1-c_ctrl"; }
                }
                if (!why.empty()) { S("RuleB_steps1-3")->viol++; logv("RuleB_steps1-3", why + " f=" + hexs(f) + " " + circStr(c)); }
            }
        }
        // 5) DAG_DESCENT steps 1-3
        if (a == 1 && b == 1 && dx == 2 && dy == 2) {
            u64 f00 = restr(fxnc, y, 0);
            if (!isconst(fxnc) && !isconst(fync) && !isconst(fxc) && !isconst(fyc) && !isconst(f00) &&
                Bq(fxnc) >= need - 3 && Bq(fync) >= need - 3 && Bq(fxc) >= need - 5 && Bq(fyc) >= need - 5 && Bq(f00) >= need - 6) {
                S("DAG_steps1-3")->premise++;
                string why; int s = -1, u = -1, h1 = -1, h2 = -1, K_ = -1;
                if (fo(x) != 2 || fo(y) != 2) why = "fo(x),fo(y)!=2";
                else {
                    h1 = out[x][0] == g ? out[x][1] : out[x][0]; h2 = out[y][0] == g ? out[y][1] : out[y][0];
                    if (ctrlAt(x, h1) != 1 || ctrlAt(y, h2) != 1) why = "h ctrl";
                    else if (h1 == h2) why = "h1==h2";
                    else if (consumes(h1, g) || consumes(h2, g)) why = "h in out(g*)";
                    else if (fo(g) != 1) why = "fo(g*)!=1";
                    else { s = out[g][0];
                        if (ctrlAt(g, s) != 0) why = "g* ctrl at s* != 0";
                        else if (fo(h1) != 1 || fo(h2) != 1) why = "fo(h1),fo(h2)!=1";
                        else if (ctrlAt(h1, out[h1][0]) != 0 || ctrlAt(h2, out[h2][0]) != 0) why = "h ctrl at t != 0";
                        else if (out[h1][0] == h2 || out[h2][0] == h1) why = "t1==h2 or t2==h1";
                        else if (out[h1][0] == s || out[h2][0] == s) why = "t==s*";
                        else if (fo(s) != 1) why = "fo(s*)!=1";
                        else { u = out[s][0];
                            if (u == h1 || u == h2) why = "u* in {h1,h2}";
                            else if (ctrlAt(s, u) != 0) why = "s* (controlled value) not non-controlling at u*";
                            else { K_ = other(s, g); if (K_ >= N && fo(K_) < 2) why = "K is fanout-1 gate"; }
                        }
                    }
                }
                if (!why.empty()) { S("DAG_steps1-3")->viol++; logv("DAG_steps1-3", why + " f=" + hexs(f) + " " + circStr(c)); }
                // step 5 / 6
                int z = -1;
                if (why.empty() && allFirstOK && descentQual(f, need, x, y, 1, 1, &z)) {
                    // descentQual returns first qualifying z; test all qualifying z
                    for (z = 0; z < N; z++) {
                        if (z == x || z == y) continue;
                        // re-check qualification for this z specifically
                        int E = ess(f); if (!(E >> z & 1)) continue;
                        u64 f00z1 = restr(f00, z, 1), f10 = restr(fxc, y, 0), f10z0 = restr(f10, z, 0), f01 = restr(fxnc, y, 1), f01z0 = restr(f01, z, 0);
                        if (isconst(f00z1) || isconst(f10) || isconst(f10z0) || isconst(f01) || isconst(f01z0)) continue;
                        if (!(dep(f00, z) && dep(f10, z) && dep(f01, z) && dep(fxc, z) && dep(fyc, z))) continue;
                        if (!(Bq(f00z1) >= need - 7 && Bq(f10) >= need - 6 && Bq(f10z0) >= need - 7 && Bq(f01) >= need - 6 && Bq(f01z0) >= need - 7)) continue;
                        u64 fz0 = restr(f, z, 0), fz1 = restr(f, z, 1);
                        if (isconst(fz0) || isconst(fz1) || Bq(fz0) < need - 3 || Bq(fz1) < need - 5) continue;
                        S("DAG_step5")->premise++;
                        string w5;
                        if (fo(z) != 1) w5 = "fo(z)!=1";
                        else if (out[z][0] != u) w5 = "z gate != u*";
                        else if (ctrlAt(z, u) != 1) w5 = "z ctrl at u* != 1";
                        if (!w5.empty()) { S("DAG_step5")->viol++; logv("DAG_step5", w5 + " f=" + hexs(f) + " z=" + to_string(z) + " " + circStr(c)); }
                        // step 6
                        bool p6 = hyp1(f, need);
                        for (int w = 0; w < N && p6; w++) if ((E >> w & 1) && w != x && w != y && w != z && !dep(fz1, w)) p6 = false;
                        if (p6 && w5.empty()) { S("DAG_step6")->premise++;
                            if (K_ < N) { S("DAG_step6")->viol++; logv("DAG_step6", "K is input f=" + hexs(f) + " " + circStr(c)); } }
                    }
                }
            }
        }
    }
}

static long LEAVES = 0;
static void rec(Ctx &c, int t, long &leaves) {
    if (t == K) {
        leaves++;
        u64 v = c.tt[N + K - 1];
        u64 f;
        if (ALLF) f = canon(v);
        else { if (ismono(v)) f = v; else if (ismono(~v & MASK)) f = ~v & MASK; else return; }
        int id = fidx(f); if (id < 0) return;
        if (PREV[id] >= 0) return;          // not minimum
        BTAB[id] = K;                        // benign race: all writers write K
        testCircuit(c, f);
        return;
    }
    int nodes = N + t;
    int prevKey = -1;
    if (t > 0) { const Gate &P = c.g[t - 1]; prevKey = ((P.j * 32 + P.i) * 2 + P.a) * 2 + P.b; }
    int rem = K - t - 1;  // gates after this one
    for (int j = 1; j < nodes; j++) for (int i = 0; i < j; i++) for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
        int key = ((j * 32 + i) * 2 + a) * 2 + b;
        if (t > 0 && j != nodes - 1 && key <= prevKey) continue;   // canonical order for independent consecutive gates
        u64 v = ((a ? c.tt[i] : ~c.tt[i]) | (b ? c.tt[j] : ~c.tt[j])) & MASK;
        u64 cv = canon(v);
        if (cv == 0) continue;
        bool dup = false; for (int q = 0; q < nodes; q++) if (c.cn[q] == cv) { dup = true; break; }
        if (dup) continue;
        int U2 = c.U + 1 - ((i >= N && c.cons[i] == 0) ? 1 : 0) - ((j >= N && c.cons[j] == 0) ? 1 : 0);
        if (U2 > rem + 1) continue;
        if (rem == 0 && U2 != 1) continue;
        c.g[t] = {(uint8_t)i, (uint8_t)j, (uint8_t)a, (uint8_t)b};
        c.tt[nodes] = v; c.cn[nodes] = cv; c.cons[nodes] = 0;
        int oldU = c.U; c.U = U2; c.cons[i]++; c.cons[j]++;
        rec(c, t + 1, leaves);
        c.cons[i]--; c.cons[j]--; c.U = oldU;
    }
}

static void genMono(int n, vector<u64> &res) {   // monotone functions on n vars as 2^n-bit tt
    if (n == 0) { res = {0, 1}; return; }
    vector<u64> sub; genMono(n - 1, sub);
    int half = 1 << (n - 1);
    for (u64 f0 : sub) for (u64 f1 : sub) if ((f0 & ~f1) == 0) {
        // position bit p: x_{n-1} is the highest var => positions p with bit (n-1) set are upper half
        res.push_back(f0 | (f1 << half)); }
}

int main(int argc, char **argv) {
    N = atoi(argv[1]); int KMAX = atoi(argv[2]);
    if (argc > 3 && string(argv[3]) == "all") ALLF = true;
    int R = 1 << N; MASK = (R == 64) ? ~0ULL : ((1ULL << R) - 1);
    for (int v = 0; v < N; v++) { VAR[v] = 0; for (int p = 0; p < R; p++) if (p >> v & 1) VAR[v] |= 1ULL << p; POS[v] = VAR[v]; }
    if (ALLF) { for (u64 f = 0; f <= MASK && f < (1ULL << R); f++) if (!(f & 1)) FUNCS.push_back(f); }
    else { genMono(N, FUNCS); }
    sort(FUNCS.begin(), FUNCS.end()); FUNCS.erase(unique(FUNCS.begin(), FUNCS.end()), FUNCS.end());
    BTAB.assign(FUNCS.size(), -1);
    for (int v = 0; v < N; v++) { int id = fidx(normf(VAR[v])); if (id >= 0) BTAB[id] = 0; }
    string logname = "fp_hunter_n" + to_string(N) + "_k" + to_string(KMAX) + (ALLF ? "_all" : "_mono") + ".violations.log";
    LOGF = fopen(logname.c_str(), "w");
    initStats();
    printf("n=%d targets=%zu Kmax=%d mode=%s threads=%d\n", N, FUNCS.size(), KMAX, ALLF ? "all" : "monotone", omp_get_max_threads());
    for (K = 1; K <= KMAX; K++) {
        PREV = BTAB;
        auto t0 = chrono::steady_clock::now();
        // tasks: first two gates
        vector<pair<Gate,Gate>> tasks;
        {
            Ctx c{}; for (int v = 0; v < N; v++) { c.tt[v] = VAR[v]; c.cn[v] = canon(VAR[v]); c.cons[v] = 0; } c.U = 0;
            for (int j = 1; j < N; j++) for (int i = 0; i < j; i++) for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++)
                tasks.push_back({{(uint8_t)i,(uint8_t)j,(uint8_t)a,(uint8_t)b},{255,0,0,0}});
        }
        long total = 0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:total)
        for (size_t ti = 0; ti < tasks.size(); ti++) {
            Ctx c{}; for (int v = 0; v < N; v++) { c.tt[v] = VAR[v]; c.cn[v] = canon(VAR[v]); c.cons[v] = 0; } c.U = 0;
            Gate G = tasks[ti].first;
            // place gate 0 manually through rec-like checks
            u64 v = ((G.a ? c.tt[G.i] : ~c.tt[G.i]) | (G.b ? c.tt[G.j] : ~c.tt[G.j])) & MASK;
            u64 cv = canon(v); bool dup = (cv == 0);
            for (int q = 0; q < N; q++) if (c.cn[q] == cv) dup = true;
            if (dup) continue;
            if (K == 1) {
                c.g[0] = G; c.tt[N] = v; c.cn[N] = cv; long lv = 0;
                rec(c, 1, lv); total += lv; continue;
            }
            c.g[0] = G; c.tt[N] = v; c.cn[N] = cv; c.cons[N] = 0; c.U = 1; c.cons[G.i]++; c.cons[G.j]++;
            if (c.U > K) continue;
            long lv = 0; rec(c, 1, lv); total += lv;
        }
        int found = 0, cum = 0; for (size_t i = 0; i < FUNCS.size(); i++) { if (BTAB[i] == K) found++; if (BTAB[i] >= 0) cum++; }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("level %d: leaves=%ld newly-exact=%d cumulative=%d/%zu (%.1fs)\n", K, total, found, cum, FUNCS.size(), sec);
        fflush(stdout);
    }
    // ---------- global per-function tests ----------
    int maxB = -1; map<int,int> hist;
    for (size_t id = 0; id < FUNCS.size(); id++) {
        u64 f = FUNCS[id]; int B = BTAB[id];
        if (B < 0) { hist[-1]++; continue; }
        hist[B]++; maxB = max(maxB, B);
        if (isconst(f)) continue;
        int need = B + 1;
        S("GLOBAL_FIRSTGATE_at_B+1")->premise++;
        if (firstGateAll(f, need)) { S("GLOBAL_FIRSTGATE_at_B+1")->viol++; logv("GLOBAL_FIRSTGATE_at_B+1", "f=" + hexs(f) + " B=" + to_string(B)); }
        S("GLOBAL_DAG_DESCENT_at_B+1")->premise++;
        if (dagDescent(f, need)) { S("GLOBAL_DAG_DESCENT_at_B+1")->viol++; logv("GLOBAL_DAG_DESCENT_at_B+1", "f=" + hexs(f) + " B=" + to_string(B)); }
        if (firstGateAll(f, B)) S("FIRSTGATE_true_positive_at_B")->premise++;
        if (dagDescent(f, B)) S("GLOBAL_DAG_DESCENT_at_B")->premise++;
        // true-positive firing counts of the new rules at need=B (non-vacuity)
        int E = ess(f);
        bool f10 = false, f11 = false, f13 = false;
        for (int x = 0; x < N; x++) if (E >> x & 1) for (int y = x + 1; y < N; y++) if (E >> y & 1)
            for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
                if (kills(f, B, x, y, a, b, 10)) f10 = true;
                if (kills(f, B, x, y, a, b, 11) || kills(f, B, x, y, a, b, 12)) f11 = true;
                if (kills(f, B, x, y, a, b, 13) || kills(f, B, x, y, a, b, 14)) f13 = true; }
        if (f10) S("TRUEPOS_km10_at_B")->premise++;
        if (f11) S("TRUEPOS_km11_12_at_B")->premise++;
        if (f13) S("TRUEPOS_km13_14_at_B")->premise++;
        // Disjoint ESS / NON_RO: every split of ess vars into A|C with f = fA & fC
        int ne = __builtin_popcount(E);
        if (!ALLF && ne >= 2) {
            for (int A = (E - 1) & E; A > 0; A = (A - 1) & E) {
                int C = E & ~A;
                u64 fA = f, fC = f;
                for (int v = 0; v < N; v++) { if (C >> v & 1) fA = restr(fA, v, 1); if (A >> v & 1) fC = restr(fC, v, 1); }
                if ((fA & fC) != f || isconst(fA) || isconst(fC)) continue;
                int BC = Bq(fC), BA = Bq(fA); int nA = __builtin_popcount(A);
                S("DisjointESS")->premise++;
                if (B < BC + nA) { S("DisjointESS")->viol++; logv("DisjointESS", "f=" + hexs(f)); }
                if (BA >= nA) { S("DisjointNONRO")->premise++;
                    if (B < BC + nA + 1) { S("DisjointNONRO")->viol++; logv("DisjointNONRO", "f=" + hexs(f)); } }
            }
        }
    }
    printf("B histogram (monotone/targets):"); for (auto &p : hist) printf(" B=%d:%d", p.first, p.second); printf("\n");
    printf("unknown-B lookups during tests (should be 0): %ld\n", UNKNOWN_LOOKUPS.load());
    printf("%-30s %14s %10s\n", "TEST", "PREMISE_HITS", "VIOLATIONS");
    long totv = 0;
    for (auto &p : STATS) { printf("%-30s %14ld %10ld\n", p.first.c_str(), p.second->premise.load(), p.second->viol.load());
        if (p.first.rfind("FIRSTGATE_true",0)!=0 && p.first != "GLOBAL_DAG_DESCENT_at_B" && p.first.rfind("TRUEPOS",0)!=0) totv += p.second->viol.load(); }
    printf("TOTAL VIOLATIONS: %ld\n", totv);
    fclose(LOGF);
    return 0;
}
