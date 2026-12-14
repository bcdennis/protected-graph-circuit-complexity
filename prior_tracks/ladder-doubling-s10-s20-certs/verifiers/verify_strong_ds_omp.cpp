// Parallel Causal-Order Zero-Search 128-bit C++20 Verifier for StrongDS Certificates.
// Mirrors verify_strong_ds.py / verify_strong_ds.cpp line-for-line (full core validation,
// full O(|act|^2) subsumption, zero UB heuristics, zero search) while verifying all
// declarations in parallel across OpenMP threads with STRICT causal order enforcement
// (declaration m may ONLY read bounds declared at indices < m).
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = unsigned __int128;
using std::max;
using std::min;

static inline int popc128(Mask x) {
    return std::popcount((uint64_t)x) + std::popcount((uint64_t)(x >> 64));
}
static inline int ctz128(Mask x) {
    uint64_t lo = (uint64_t)x;
    return lo ? std::countr_zero(lo) : (64 + std::countr_zero((uint64_t)(x >> 64)));
}
static inline int msb128(Mask x) {
    uint64_t hi = (uint64_t)(x >> 64);
    return hi ? (127 - std::countl_zero(hi)) : (63 - std::countl_zero((uint64_t)x));
}
static inline Mask bit128(int i) { return Mask(1) << i; }
static inline Mask low128(Mask x) { return x & (~x + 1); }

struct MaskHash {
    size_t operator()(Mask x) const noexcept {
        uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
        lo ^= hi * 0x9e3779b97f4a7c15ULL;
        lo = (lo ^ (lo >> 30)) * 0xbf58476d1ce4e5b9ULL;
        lo = (lo ^ (lo >> 27)) * 0x94d049bb133111ebULL;
        return (size_t)(lo ^ (lo >> 31));
    }
};

static Mask parse_hex128(const std::string& s) {
    Mask x = 0;
    size_t i = 0;
    if (s.size() >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) i = 2;
    for (; i < s.size(); i++) {
        char c = s[i];
        int d = -1;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (c >= 'a' && c <= 'f') d = 10 + (c - 'a');
        else if (c >= 'A' && c <= 'F') d = 10 + (c - 'A');
        else { std::cerr << "VERIFY FAILED: Invalid hex char in " << s << "\n"; std::exit(1); }
        x = (x << 4) | (Mask)d;
    }
    return x;
}

static void need(bool cond, const std::string& msg) {
    if (!cond) { std::cerr << "VERIFY FAILED: " << msg << "\n"; std::exit(1); }
}

static constexpr int MAX_K = 25;
static constexpr int MAX_V = 2 * MAX_K;
static constexpr int MAX_N = 5 * MAX_K - 2;

struct ParallelVerifier128 {
    int k, v, n, mode;
    bool use_sp;
    Mask full, priv_mask, rung_mask, rail_mask;
    Mask even_priv = 0, odd_priv = 0, even_rail = 0, odd_rail = 0;
    std::array<Mask, MAX_N> endpoints{};
    std::array<std::array<uint8_t, MAX_N>, MAX_K + 1> rev_wire{};

    struct Hist {
        uint64_t first_idx = 0;
        int first_t = 0;
        int last_t = 0;
        int extra_off = -1;
    };
    std::unordered_map<Mask, Hist, MaskHash> history;
    std::vector<std::vector<std::pair<uint64_t, int>>> extra_hist;

    ParallelVerifier128(int k_env, int m) : k(k_env), v(2 * k_env), n(5 * k_env - 2), mode(m), use_sp(m == 2) {
        need(k >= 2 && k <= MAX_K, "k_env out of range 2..25");
        need(mode == 10 || mode == 2, "mode must be 10 (pure Kupitz StrongDS) or 2 (StrongDS + SPLIT_POL)");
        full = bit128(n) - 1;
        priv_mask = bit128(v) - 1;
        rung_mask = (bit128(k) - 1) << v;
        rail_mask = (bit128(v - 2) - 1) << (v + k);
        for (int i = 0; i < v; i++) {
            endpoints[i] = bit128(i);
            if ((i & 1) == 0) even_priv |= bit128(i); else odd_priv |= bit128(i);
        }
        for (int j = 0; j < k; j++) endpoints[v + j] = bit128(2 * j) | bit128(2 * j + 1);
        for (int j = 0; j < v - 2; j++) {
            endpoints[v + k + j] = bit128(j) | bit128(j + 2);
            if ((j & 1) == 0) even_rail |= bit128(v + k + j); else odd_rail |= bit128(v + k + j);
        }
        for (int w = 1; w <= k; w++) {
            for (int i = 0; i < n; i++) rev_wire[w][i] = 255;
            for (int c = 0; c < w; c++) {
                for (int s = 0; s < 2; s++) rev_wire[w][2 * c + s] = (uint8_t)(2 * (w - 1 - c) + s);
                rev_wire[w][v + c] = (uint8_t)(v + (w - 1 - c));
                if (c < w - 1)
                    for (int s = 0; s < 2; s++)
                        rev_wire[w][v + k + 2 * c + s] = (uint8_t)(v + k + 2 * (w - 2 - c) + s);
            }
        }
    }

    inline Mask swap_rails(Mask c) const {
        return (((c & even_priv) << 1) | ((c & odd_priv) >> 1))
             | (c & rung_mask)
             | (((c & even_rail) << 1) | ((c & odd_rail) >> 1));
    }
    inline Mask reverse_cols(Mask c, int w) const {
        Mask o = 0; const auto& rw = rev_wire[w];
        for (Mask m = c; m; m ^= low128(m)) o |= bit128(rw[ctz128(m)]);
        return o;
    }
    inline Mask active_verts(Mask c) const {
        Mask av = c & priv_mask;
        for (Mask m = c & ~priv_mask; m; m ^= low128(m)) av |= endpoints[ctz128(m)];
        return av;
    }
    inline Mask shift_canon(Mask c, Mask av = 0) const {
        if (!c) return 0;
        if (!av) av = active_verts(c);
        int cmin = ctz128(av) >> 1, cmax = msb128(av) >> 1, w = cmax - cmin + 1;
        Mask s0 = c;
        if (cmin > 0) {
            s0 = ((c & priv_mask) >> (2 * cmin))
               | (((c & rung_mask) >> (v + cmin)) << v)
               | (((c & rail_mask) >> (v + k + 2 * cmin)) << (v + k));
        }
        Mask s1 = swap_rails(s0), s2 = reverse_cols(s0, w), s3 = swap_rails(s2);
        return min(min(s0, s1), min(s2, s3));
    }
    Mask full_ladder(int width) const {
        need(1 <= width && width <= k, "target_k out of range");
        Mask m = 0;
        for (int c = 0; c < width; c++) {
            m |= bit128(2 * c) | bit128(2 * c + 1) | bit128(v + c);
            if (c + 1 < width) m |= bit128(v + k + 2 * c) | bit128(v + k + 2 * c + 1);
        }
        return shift_canon(m);
    }

    inline int lookup_before(Mask ck, uint64_t decl_idx) const {
        auto it = history.find(ck);
        if (it == history.end()) return 0;
        const Hist& h = it->second;
        if (h.first_idx >= decl_idx) return 0;
        if (h.extra_off < 0) return h.first_t;
        int best = h.first_t;
        for (const auto& [idx, val] : extra_hist[h.extra_off]) {
            if (idx < decl_idx) best = val; else break;
        }
        return best;
    }

    using Rows = std::array<Mask, MAX_V>;
    bool make_and_validate_core(Mask code, Rows& r, std::string& err) const {
        if (code == 0 || code > full) { err = "code out of range"; return false; }
        r.fill(0);
        std::array<uint8_t, MAX_V> deg{};
        std::array<uint64_t, MAX_V> adj{};
        int ne = 0;
        for (Mask m = code & priv_mask; m; m ^= low128(m)) { int i = ctz128(m); r[i] = bit128(i); }
        for (Mask m = code & ~priv_mask; m; m ^= low128(m)) {
            int i = ctz128(m); Mask ep = endpoints[i];
            int a = ctz128(ep), b = ctz128(ep ^ low128(ep));
            r[a] |= bit128(i); r[b] |= bit128(i);
            deg[a]++; deg[b]++; adj[a] |= (1ULL << b); adj[b] |= (1ULL << a);
            ne++;
        }
        int ncl = 0; uint64_t av = 0;
        for (int i = 0; i < v; i++) if (r[i]) {
            if (popc128(r[i]) < 2) { err = "unit clause in declared core"; return false; }
            ncl++; av |= (1ULL << i);
        }
        if (ncl < 3 || ne < 2) { err = "core must have >= 3 clauses and >= 2 edges"; return false; }
        for (int i = 0; i < v; i++) if (r[i]) {
            for (int j = 0; j < v; j++) if (i != j && r[j]) {
                if ((r[i] & r[j]) == r[j]) { err = "subsumed clause in declared core"; return false; }
            }
        }
        for (Mask m = code & ~priv_mask; m; m ^= low128(m)) {
            Mask ep = endpoints[ctz128(m)];
            int a = ctz128(ep), b = ctz128(ep ^ low128(ep));
            if (deg[a] <= 1 && deg[b] <= 1) { err = "isolated read-once edge in declared core"; return false; }
        }
        uint64_t st = av & (~av + 1), vis = st, q = st;
        while (q) { int u = std::countr_zero(q); q &= (q - 1); uint64_t nx = adj[u] & ~vis; vis |= nx; q |= nx; }
        if (vis != av) { err = "declared core is disconnected"; return false; }
        return true;
    }

    bool restrict_pstar(Rows r, int x, bool one, uint64_t decl_idx, Mask& out_supp, int& out_ps, std::string& err) const {
        Mask w = bit128(x);
        for (int i = 0; i < v; i++) if (r[i] & w) {
            if (one) r[i] = 0;
            else { r[i] ^= w; if (r[i] == 0) { err = "unexpected empty clause"; return false; } }
        }
        uint64_t act = 0;
        for (int i = 0; i < v; i++) if (r[i]) act |= (1ULL << i);
        if (act == 0) { err = "unexpected all-satisfied core restriction"; return false; }
        const Rows un = r;
        for (uint64_t m1 = act; m1; m1 &= (m1 - 1)) {
            int i = std::countr_zero(m1); Mask ri = r[i];
            for (uint64_t m2 = act; m2; m2 &= (m2 - 1)) {
                int j = std::countr_zero(m2); if (i == j) continue;
                if ((un[j] & ri) == un[j] && (un[j] != ri || j < i)) { r[i] = 0; break; }
            }
        }
        std::array<uint64_t, MAX_N> inc{}; Mask supp = 0;
        for (uint64_t m = act; m; m &= (m - 1)) {
            int i = std::countr_zero(m); Mask ri = r[i]; if (!ri) continue;
            supp |= ri;
            for (Mask a = ri; a; a ^= low128(a)) inc[ctz128(a)] |= (1ULL << i);
        }
        if (supp == 0) { err = "empty support"; return false; }
        uint64_t singles = 0; Mask shared = 0; std::array<uint8_t, MAX_V> deg{};
        for (Mask a = supp; a; a ^= low128(a)) {
            int j = ctz128(a); uint64_t e = inc[j];
            int pe = std::popcount(e);
            if (pe == 1) singles |= e;
            else {
                if (pe != 2) { err = "unexpected >2 clause incidence"; return false; }
                shared |= low128(a);
                int u1 = std::countr_zero(e), u2 = std::countr_zero(e & (e - 1));
                deg[u1]++; deg[u2]++;
            }
        }
        Mask core = 0; uint64_t cv = 0;
        for (Mask a = shared; a; a ^= low128(a)) {
            uint64_t e = inc[ctz128(a)];
            int u1 = std::countr_zero(e), u2 = std::countr_zero(e & (e - 1));
            if (deg[u1] > 1 || deg[u2] > 1) { core |= low128(a); cv |= e; }
        }
        int nsupp = popc128(supp);
        out_supp = supp;
        if (!core) { out_ps = nsupp; return true; }
        core |= (Mask)(singles & cv);
        int pstar = nsupp - popc128(core);
        Mask edges = core & ~priv_mask, privs = core & priv_mask;
        std::array<uint64_t, MAX_V> adj{};
        for (Mask m = edges; m; m ^= low128(m)) {
            Mask ep = endpoints[ctz128(m)];
            int a = ctz128(ep), b = ctz128(ep ^ low128(ep));
            adj[a] |= (1ULL << b); adj[b] |= (1ULL << a);
        }
        uint64_t rem = cv;
        while (rem) {
            uint64_t st = rem & (~rem + 1), vis = st, q = st;
            while (q) { int u = std::countr_zero(q); q &= (q - 1); uint64_t nx = adj[u] & ~vis; vis |= nx; q |= nx; }
            rem ^= vis;
            Mask cm = privs & (Mask)vis;
            for (Mask m = edges; m; m ^= low128(m)) if ((uint64_t)endpoints[ctz128(m)] & vis) cm |= low128(m);
            Mask ck = shift_canon(cm, (Mask)vis);
            pstar += lookup_before(ck, decl_idx);
        }
        out_ps = pstar;
        return true;
    }

    struct LocalStats { uint64_t p1 = 0, s2 = 0, fg = 0, sc = 0, sp = 0, xc = 0; };

    bool verify_one(Mask code, int target, uint64_t decl_idx, LocalStats& st, std::string& err) const {
        Rows rows;
        if (!make_and_validate_core(code, rows, err)) return false;
        int xs[MAX_N], nx = 0;
        for (Mask m = code; m; m ^= low128(m)) xs[nx++] = ctz128(m);
        Mask supp[MAX_N][2]; int ps[MAX_N][2];
        int bp = -1, bs = -1;
        for (int i = 0; i < nx; i++) {
            if (!restrict_pstar(rows, xs[i], false, decl_idx, supp[i][0], ps[i][0], err)) return false;
            if (!restrict_pstar(rows, xs[i], true,  decl_idx, supp[i][1], ps[i][1], err)) return false;
            bp = max(bp, 1 + max(ps[i][0], ps[i][1]));
            bs = max(bs, 2 + min(ps[i][0], ps[i][1]));
        }
        if (bp >= target) { st.p1++; return true; }
        if (bs >= target) { st.s2++; return true; }
        for (int i = 0; i < nx; i++) {
            for (int a = 0; a < 2; a++) {
                int xb = max(ps[i][a] + 3, ps[i][1 - a] + 2);
                if (use_sp) xb = max(xb, min(ps[i][a] + 4, ps[i][1 - a] + 3));
                if (xb < target) { err = "Cross-Component Immunity check failed"; return false; }
                st.xc++;
            }
        }
        for (int i = 0; i < nx; i++) {
            Mask bx = bit128(xs[i]);
            for (int j = i + 1; j < nx; j++) {
                Mask by = bit128(xs[j]);
                for (int a = 0; a < 2; a++) {
                    int q = 1 + ((supp[i][a] & by) != 0);
                    for (int b = 0; b < 2; b++) {
                        int m = 1 + ((supp[j][b] & bx) != 0);
                        int base_bd = max(max(ps[i][a] + m + 1, ps[i][1 - a] + m),
                                          max(ps[j][b] + q + 1, ps[j][1 - b] + q));
                        int bd = base_bd;
                        if (use_sp) {
                            if (m == 2) bd = max(bd, min(ps[i][a] + 4, ps[i][1 - a] + 3));
                            if (q == 2) bd = max(bd, min(ps[j][b] + 4, ps[j][1 - b] + 3));
                            if (base_bd < target && bd >= target) st.sp++;
                        }
                        if (bd < target) { err = "unclosed internal first-gate case"; return false; }
                        st.sc++;
                    }
                }
            }
        }
        st.fg++;
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc < 2) { std::cerr << "Usage: verify_strong_ds_omp <cert.txt>\n"; return 1; }
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream in(argv[1]);
    need(in.good(), std::string("cannot open ") + argv[1]);
    int k_env, target_k, expected_S, mode; uint64_t count;
    need(bool(in >> k_env >> target_k >> expected_S >> mode >> count), "invalid header");

    ParallelVerifier128 v(k_env, mode);
    std::vector<std::pair<Mask, int>> decls;
    decls.reserve(count);
    v.history.reserve(count * 2);

    for (uint64_t m = 0; m < count; m++) {
        std::string hx; int tgt;
        need(bool(in >> hx >> tgt), "truncated declaration list");
        need(tgt > 0, "target <= 0");
        Mask code = parse_hex128(hx);
        need(code > 0 && code <= v.full, "code out of range");
        Mask key = v.shift_canon(code);
        auto it = v.history.find(key);
        if (it == v.history.end()) {
            v.history.emplace(key, ParallelVerifier128::Hist{m, tgt, tgt, -1});
        } else {
            need(tgt > it->second.last_t, "non-increasing declaration");
            if (it->second.extra_off < 0) {
                it->second.extra_off = (int)v.extra_hist.size();
                v.extra_hist.emplace_back();
            }
            v.extra_hist[it->second.extra_off].push_back({m, tgt});
            it->second.last_t = tgt;
        }
        decls.push_back({code, tgt});
    }

    std::atomic<bool> failed{false};
    std::string fail_msg;
    uint64_t fail_m = 0;
    uint64_t tot_p1 = 0, tot_s2 = 0, tot_fg = 0, tot_sc = 0, tot_sp = 0, tot_xc = 0;

    #pragma omp parallel reduction(+:tot_p1,tot_s2,tot_fg,tot_sc,tot_sp,tot_xc)
    {
        ParallelVerifier128::LocalStats lst;
        std::string lerr;
        #pragma omp for schedule(dynamic, 256)
        for (uint64_t m = 0; m < count; m++) {
            if (failed.load(std::memory_order_relaxed)) continue;
            if (!v.verify_one(decls[m].first, decls[m].second, m, lst, lerr)) {
                #pragma omp critical
                {
                    if (!failed.load()) { fail_msg = lerr; fail_m = m; failed.store(true); }
                }
            }
        }
        tot_p1 += lst.p1; tot_s2 += lst.s2; tot_fg += lst.fg;
        tot_sc += lst.sc; tot_sp += lst.sp; tot_xc += lst.xc;
    }

    if (failed.load()) {
        std::cerr << "VERIFY FAILED at decl " << fail_m << ": " << fail_msg << "\n";
        return 1;
    }

    Mask root = v.full_ladder(target_k);
    int got_P = v.lookup_before(root, count);
    need(got_P >= expected_S + 1, "root bound not achieved");

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "VERIFIED OK (C++20 128-bit OMP causal): StrongDS(mode=" << mode << ", k_env=" << k_env
              << "), P(F_" << target_k << ") >= " << got_P << " => S(" << target_k << ") >= " << (got_P - 1)
              << " (expected >= " << expected_S << ") in " << sec << " s (" << omp_get_max_threads() << " threads)\n"
              << "  Declarations: " << count << " (unique connected cores: " << v.history.size() << ")\n"
              << "  Rules: PIN_1=" << tot_p1 << " SPLIT_2=" << tot_s2 << " STRONG_FIRST_GATE=" << tot_fg << "\n"
              << "  Internal first-gate cases: " << tot_sc << " (SPLIT_POL used: " << tot_sp
              << "), Cross-component checks: " << tot_xc << "\n";
    return 0;
}
