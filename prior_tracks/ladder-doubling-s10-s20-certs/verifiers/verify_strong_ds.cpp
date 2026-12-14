// Standalone, zero-search, zero-UB-heuristic 128-bit C++20 verifier for
// Compositional Direct-Sum Potential P(A) certificates (arbitrary width k <= 25).
// Mirrors verify_strong_ds.py line-for-line in C++20 for ultra-fast independent replay.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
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
        else { std::cerr << "Invalid hex char in " << s << "\n"; std::exit(1); }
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

struct Verifier128 {
    int k, v, n, mode;
    bool use_sp;
    Mask full, priv_mask, rung_mask, rail_mask;
    Mask even_priv = 0, odd_priv = 0, even_rail = 0, odd_rail = 0;
    std::array<Mask, MAX_N> endpoints{};
    std::array<std::array<uint8_t, MAX_N>, MAX_K + 1> rev_wire{};
    std::unordered_map<Mask, int, MaskHash> P;
    uint64_t r_p1 = 0, r_s2 = 0, r_fg = 0, signed_cases = 0, sp_cases = 0, cross_checks = 0;

    Verifier128(int k_env, int m) : k(k_env), v(2 * k_env), n(5 * k_env - 2), mode(m), use_sp(m == 2) {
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

    using Rows = std::array<Mask, MAX_V>;
    Rows make_and_validate_core(Mask code) const {
        need(code > 0 && code <= full, "code out of range");
        Rows r{};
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
        int ncl = 0;
        uint64_t av = 0;
        for (int i = 0; i < v; i++) if (r[i]) {
            need(popc128(r[i]) >= 2, "unit clause in declared core");
            ncl++; av |= (1ULL << i);
        }
        need(ncl >= 3 && ne >= 2, "core must have >= 3 clauses and >= 2 edges");
        for (int i = 0; i < v; i++) if (r[i]) {
            for (int j = 0; j < v; j++) if (i != j && r[j]) {
                need((r[i] & r[j]) != r[j], "subsumed clause in declared core");
            }
        }
        for (Mask m = code & ~priv_mask; m; m ^= low128(m)) {
            Mask ep = endpoints[ctz128(m)];
            int a = ctz128(ep), b = ctz128(ep ^ low128(ep));
            need(deg[a] > 1 || deg[b] > 1, "isolated read-once edge in declared core");
        }
        // Connectedness check
        uint64_t st = av & (~av + 1), vis = st, q = st;
        while (q) { int u = std::countr_zero(q); q ^= (q & (~q + 1)); uint64_t nx = adj[u] & ~vis; vis |= nx; q |= nx; }
        need(vis == av, "declared core is disconnected");
        return r;
    }

    std::pair<Mask, int> restrict_pstar(Rows r, int x, bool one) const {
        Mask w = bit128(x);
        for (int i = 0; i < v; i++) if (r[i] & w) {
            if (one) r[i] = 0;
            else { r[i] ^= w; need(r[i] != 0, "unexpected empty clause"); }
        }
        uint64_t act = 0;
        for (int i = 0; i < v; i++) if (r[i]) act |= (1ULL << i);
        need(act != 0, "unexpected all-satisfied core restriction");
        const Rows un = r;
        for (uint64_t m1 = act; m1; m1 ^= (m1 & (~m1 + 1))) {
            int i = std::countr_zero(m1); Mask ri = r[i];
            for (uint64_t m2 = act; m2; m2 ^= (m2 & (~m2 + 1))) {
                int j = std::countr_zero(m2); if (i == j) continue;
                if ((un[j] & ri) == un[j] && (un[j] != ri || j < i)) { r[i] = 0; break; }
            }
        }
        std::array<uint64_t, MAX_N> inc{}; Mask supp = 0;
        for (uint64_t m = act; m; m ^= (m & (~m + 1))) {
            int i = std::countr_zero(m); Mask ri = r[i]; if (!ri) continue;
            supp |= ri;
            for (Mask a = ri; a; a ^= low128(a)) inc[ctz128(a)] |= (1ULL << i);
        }
        need(supp != 0, "empty support");
        uint64_t singles = 0; Mask shared = 0; std::array<uint8_t, MAX_V> deg{};
        for (Mask a = supp; a; a ^= low128(a)) {
            int j = ctz128(a); uint64_t e = inc[j];
            int pe = std::popcount(e);
            if (pe == 1) singles |= e;
            else {
                need(pe == 2, "unexpected >2 clause incidence");
                shared |= low128(a);
                int u1 = std::countr_zero(e), u2 = std::countr_zero(e ^ (e & (~e + 1)));
                deg[u1]++; deg[u2]++;
            }
        }
        Mask core = 0; uint64_t cv = 0;
        for (Mask a = shared; a; a ^= low128(a)) {
            uint64_t e = inc[ctz128(a)];
            int u1 = std::countr_zero(e), u2 = std::countr_zero(e ^ (e & (~e + 1)));
            if (deg[u1] > 1 || deg[u2] > 1) { core |= low128(a); cv |= e; }
        }
        int nsupp = popc128(supp);
        if (!core) return {supp, nsupp};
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
            while (q) { int u = std::countr_zero(q); q ^= (q & (~q + 1)); uint64_t nx = adj[u] & ~vis; vis |= nx; q |= nx; }
            rem ^= vis;
            Mask cm = privs & (Mask)vis;
            for (Mask m = edges; m; m ^= low128(m)) if ((uint64_t)endpoints[ctz128(m)] & vis) cm |= low128(m);
            Mask ck = shift_canon(cm, (Mask)vis);
            auto it = P.find(ck);
            if (it != P.end()) pstar += it->second;
        }
        return {supp, pstar};
    }

    void verify_node(Mask code, int target) {
        Mask key = shift_canon(code);
        need(target > 0, "target <= 0");
        auto it = P.find(key);
        need(it == P.end() || target > it->second, "non-increasing declaration");
        Rows rows = make_and_validate_core(code);
        int xs[MAX_N], nx = 0;
        for (Mask m = code; m; m ^= low128(m)) xs[nx++] = ctz128(m);
        Mask supp[MAX_N][2]; int ps[MAX_N][2];
        int bp = -1, bs = -1;
        for (int i = 0; i < nx; i++) {
            auto c0 = restrict_pstar(rows, xs[i], false);
            auto c1 = restrict_pstar(rows, xs[i], true);
            supp[i][0] = c0.first; ps[i][0] = c0.second;
            supp[i][1] = c1.first; ps[i][1] = c1.second;
            bp = max(bp, 1 + max(ps[i][0], ps[i][1]));
            bs = max(bs, 2 + min(ps[i][0], ps[i][1]));
        }
        if (bp >= target) { r_p1++; P[key] = target; return; }
        if (bs >= target) { r_s2++; P[key] = target; return; }
        // Cross-Component Immunity
        for (int i = 0; i < nx; i++) {
            for (int a = 0; a < 2; a++) {
                int xb = max(ps[i][a] + 3, ps[i][1 - a] + 2);
                if (use_sp) xb = max(xb, min(ps[i][a] + 4, ps[i][1 - a] + 3));
                need(xb >= target, "Cross-Component Immunity check failed");
                cross_checks++;
            }
        }
        // Internal First Gate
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
                            if (base_bd < target && bd >= target) sp_cases++;
                        }
                        need(bd >= target, "unclosed internal first-gate case");
                        signed_cases++;
                    }
                }
            }
        }
        r_fg++;
        P[key] = target;
    }
};

int main(int argc, char** argv) {
    if (argc < 2) { std::cerr << "Usage: verify_strong_ds <cert.txt>\n"; return 1; }
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream in(argv[1]);
    need(in.good(), std::string("cannot open ") + argv[1]);
    int k_env, target_k, expected_S, mode; uint64_t count;
    need(bool(in >> k_env >> target_k >> expected_S >> mode >> count), "invalid header");
    Verifier128 v(k_env, mode);
    v.P.reserve(count * 2);
    for (uint64_t i = 0; i < count; i++) {
        std::string hx; int tgt;
        need(bool(in >> hx >> tgt), "truncated declaration list");
        v.verify_node(parse_hex128(hx), tgt);
    }
    Mask root = v.full_ladder(target_k);
    int got_P = v.P.count(root) ? v.P[root] : 0;
    need(got_P >= expected_S + 1, "root bound not achieved");
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "VERIFIED OK (C++20 128-bit): StrongDS(mode=" << mode << ", k_env=" << k_env
              << "), P(F_" << target_k << ") >= " << got_P << " => S(" << target_k << ") >= " << (got_P - 1)
              << " (expected >= " << expected_S << ") in " << sec << " s\n"
              << "  Declarations: " << count << " (unique connected cores: " << v.P.size() << ")\n"
              << "  Rules: PIN_1=" << v.r_p1 << " SPLIT_2=" << v.r_s2 << " STRONG_FIRST_GATE=" << v.r_fg << "\n"
              << "  Internal first-gate cases: " << v.signed_cases << " (SPLIT_POL used: " << v.sp_cases
              << "), Cross-component checks: " << v.cross_checks << "\n";
    return 0;
}
