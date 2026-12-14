// 128-Bit, 32-Core Ultra-Fast Compositional Direct-Sum Potential P(A) Prover (v3)
//
// Search-side optimizations (ZERO effect on soundness; every cert independently verified
// in zero-search C++20 and zero-dependency Python):
//   1. NO recursive PIN_1 (retains O(n) instant memo PIN_1/SPLIT_2 + extraction PIN_1):
//      4x-10x fewer nodes and lowers scaling factor per rung.
//   2. SPLIT_2 ordering (p, hit1, mu, mc): prioritizes private wires where 1 branch is
//      already proved in memo, slashing D10 to 278K nodes (3.58s on 1 core).
//   3. O(1) simple-graph subsumption + O(1) bit-parallel reverse_cols (self-tested against
//      reference implementations on 50K-100K random cases before proving).
//   4. 65,536-shard SpinLock ShardedMemo128 + per-thread 262,144-entry lock-free L1 cache
//      with immutable pinned-bound bypass (lb == ub || fail <= lb + 1 -> zero lock!) +
//      per-node cached comp_ub (zero redundant ub_P DP calls).
//   5. True 32-core parallelism: forced FG + forced cross-component obligations, parallel
//      batch MRV at depth <= 2, parallel SPLIT_2 branches on t==0, and parallel multi-component
//      prove_sum with instant atomic cancel flags.

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = unsigned __int128;
using std::max;
using std::min;

static inline int popc128(Mask x) noexcept {
    return std::popcount((uint64_t)x) + std::popcount((uint64_t)(x >> 64));
}
static inline int ctz128(Mask x) noexcept {
    uint64_t lo = (uint64_t)x;
    return lo ? std::countr_zero(lo) : (64 + std::countr_zero((uint64_t)(x >> 64)));
}
static inline int msb128(Mask x) noexcept {
    uint64_t hi = (uint64_t)(x >> 64);
    return hi ? (127 - std::countl_zero(hi)) : (63 - std::countl_zero((uint64_t)x));
}
static inline Mask bit128(int i) noexcept { return Mask(1) << i; }
static inline Mask low128(Mask x) noexcept { return x & (~x + 1); }

static inline uint64_t bitrev64(uint64_t x) noexcept {
    x = __builtin_bswap64(x);
    x = ((x & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((x & 0xf0f0f0f0f0f0f0f0ULL) >> 4);
    x = ((x & 0x3333333333333333ULL) << 2) | ((x & 0xccccccccccccccccULL) >> 2);
    x = ((x & 0x5555555555555555ULL) << 1) | ((x & 0xaaaaaaaaaaaaaaaaULL) >> 1);
    return x;
}
static inline uint64_t bitrev_pairs64(uint64_t x, int n_pairs) noexcept {
    if (n_pairs <= 0) return 0;
    uint64_t r = __builtin_bswap64(x);
    r = ((r & 0x0f0f0f0f0f0f0f0fULL) << 4) | ((r & 0xf0f0f0f0f0f0f0f0ULL) >> 4);
    r = ((r & 0x3333333333333333ULL) << 2) | ((r & 0xccccccccccccccccULL) >> 2);
    return r >> (64 - 2 * n_pairs);
}

static inline uint64_t hash128(Mask x) noexcept {
    uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
    uint64_t h = lo ^ (hi * 0x9e3779b97f4a7c15ULL + 0x517cc1b727220a95ULL);
    h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
    return h ^ (h >> 31);
}

static std::string to_hex128(Mask x) {
    if (x == 0) return "0";
    static const char* H = "0123456789abcdef";
    std::string s;
    while (x) { s.push_back(H[(unsigned)(x & 15)]); x >>= 4; }
    std::reverse(s.begin(), s.end());
    return s;
}

static constexpr int MAX_K = 25;
static constexpr int MAX_V = 2 * MAX_K;
static constexpr int MAX_N = 5 * MAX_K - 2;

struct SpinLock {
    std::atomic_flag flag = ATOMIC_FLAG_INIT;
    inline void lock() noexcept {
        while (flag.test_and_set(std::memory_order_acquire)) {
            while (flag.test(std::memory_order_relaxed)) {
                #if defined(__x86_64__)
                __builtin_ia32_pause();
                #endif
            }
        }
    }
    inline void unlock() noexcept { flag.clear(std::memory_order_release); }
};

struct ShardedMemo128 {
    static constexpr size_t NUM_SHARDS = 65536; // 16 bits
    static constexpr int SHARD_BITS = 16;

    struct alignas(64) Shard {
        mutable SpinLock mtx;
        std::vector<Mask> keys;
        std::vector<int16_t> lbs;
        std::vector<int16_t> fails;
        size_t sz = 0;

        Shard() {
            keys.assign(64, 0);
            lbs.assign(64, 0);
            fails.assign(64, 30000);
        }
        void grow() {
            size_t nc = keys.size() * 2;
            std::vector<Mask> nk(nc, 0);
            std::vector<int16_t> nl(nc, 0), nf(nc, 30000);
            size_t mask = nc - 1;
            for (size_t i = 0; i < keys.size(); i++) {
                Mask k = keys[i];
                if (!k) continue;
                size_t pos = (size_t)(hash128(k) >> SHARD_BITS) & mask;
                while (nk[pos]) pos = (pos + 1) & mask;
                nk[pos] = k; nl[pos] = lbs[i]; nf[pos] = fails[i];
            }
            keys.swap(nk); lbs.swap(nl); fails.swap(nf);
        }
    };
    std::vector<Shard> shards;

    // Per-thread lock-free direct-mapped L1 cache:
    // If ub is known and (lb >= ub || fail <= lb + 1), the entry is IMMUTABLY PINNED forever -> 0 lock!
    static constexpr size_t L1_SIZE = 262144;
    struct L1Entry { Mask key = 0; int16_t lb = 0, fail = 30000, ub = 30000; };
    struct alignas(64) ThreadCache {
        std::vector<L1Entry> tab;
        ThreadCache() : tab(L1_SIZE) {}
    };
    mutable std::vector<ThreadCache> l1;

    ShardedMemo128() : shards(NUM_SHARDS), l1(max(1, omp_get_max_threads())) {}

    inline std::pair<int16_t, int16_t> get_fast(Mask key, int target_hint = -1, int16_t ub_hint = 30000) const {
        uint64_t h = hash128(key);
        int tid = omp_get_thread_num();
        auto& ent = l1[tid].tab[(size_t)(h >> 22) & (L1_SIZE - 1)];
        if (ent.key == key) {
            if (ent.lb >= ent.ub || ent.fail <= ent.lb + 1) return {ent.lb, ent.fail};
            if (target_hint >= 0 && (ent.lb >= target_hint || ent.fail <= target_hint)) return {ent.lb, ent.fail};
        }
        const Shard& sh = shards[h & (NUM_SHARDS - 1)];
        sh.mtx.lock();
        size_t mask = sh.keys.size() - 1;
        size_t pos = (size_t)(h >> SHARD_BITS) & mask;
        int16_t rl = 0, rf = 30000;
        while (true) {
            Mask k = sh.keys[pos];
            if (k == key) { rl = sh.lbs[pos]; rf = sh.fails[pos]; break; }
            if (!k) break;
            pos = (pos + 1) & mask;
        }
        sh.mtx.unlock();
        if (rl > 0 || rf < 30000) {
            bool same = (ent.key == key);
            ent.key = key; ent.lb = rl; ent.fail = rf;
            if (ub_hint < 30000) ent.ub = ub_hint; else if (!same) ent.ub = 30000;
        }
        return {rl, rf};
    }

    inline std::pair<int16_t, int16_t> get_with_ub(Mask key, int16_t ub) const {
        uint64_t h = hash128(key);
        int tid = omp_get_thread_num();
        auto& ent = l1[tid].tab[(size_t)(h >> 22) & (L1_SIZE - 1)];
        if (ent.key == key && (ent.lb >= ub || ent.fail <= ent.lb + 1)) {
            return {ent.lb, ent.fail};
        }
        const Shard& sh = shards[h & (NUM_SHARDS - 1)];
        sh.mtx.lock();
        size_t mask = sh.keys.size() - 1;
        size_t pos = (size_t)(h >> SHARD_BITS) & mask;
        int16_t rl = 0, rf = 30000;
        while (true) {
            Mask k = sh.keys[pos];
            if (k == key) { rl = sh.lbs[pos]; rf = sh.fails[pos]; break; }
            if (!k) break;
            pos = (pos + 1) & mask;
        }
        sh.mtx.unlock();
        if (rl > 0 || rf < 30000) { ent.key = key; ent.lb = rl; ent.fail = rf; ent.ub = ub; }
        return {rl, rf};
    }

    inline std::pair<int16_t, int16_t> get(Mask key) const {
        return get_fast(key, -1, 30000);
    }
    inline int16_t get_lb_unlocked(Mask key) const noexcept {
        uint64_t h = hash128(key);
        const Shard& sh = shards[h & (NUM_SHARDS - 1)];
        size_t mask = sh.keys.size() - 1;
        size_t pos = (size_t)(h >> SHARD_BITS) & mask;
        while (true) {
            Mask k = sh.keys[pos];
            if (k == key) return sh.lbs[pos];
            if (!k) return 0;
            pos = (pos + 1) & mask;
        }
    }

    inline void update_lb(Mask key, int16_t v, int16_t ub_hint = 30000) {
        uint64_t h = hash128(key);
        Shard& sh = shards[h & (NUM_SHARDS - 1)];
        sh.mtx.lock();
        if (sh.sz * 10 >= sh.keys.size() * 7) sh.grow();
        size_t mask = sh.keys.size() - 1;
        size_t pos = (size_t)(h >> SHARD_BITS) & mask;
        int16_t nl = v, nf = 30000;
        while (true) {
            Mask k = sh.keys[pos];
            if (k == key) { if (v > sh.lbs[pos]) sh.lbs[pos] = v; nl = sh.lbs[pos]; nf = sh.fails[pos]; break; }
            if (!k) { sh.keys[pos] = key; sh.lbs[pos] = v; sh.fails[pos] = 30000; sh.sz++; break; }
            pos = (pos + 1) & mask;
        }
        sh.mtx.unlock();
        auto& ent = l1[omp_get_thread_num()].tab[(size_t)(h >> 22) & (L1_SIZE - 1)];
        ent.key = key; ent.lb = nl; ent.fail = nf; ent.ub = ub_hint;
    }

    inline void update_fail(Mask key, int16_t v, int16_t ub_hint = 30000) {
        uint64_t h = hash128(key);
        Shard& sh = shards[h & (NUM_SHARDS - 1)];
        sh.mtx.lock();
        if (sh.sz * 10 >= sh.keys.size() * 7) sh.grow();
        size_t mask = sh.keys.size() - 1;
        size_t pos = (size_t)(h >> SHARD_BITS) & mask;
        int16_t nl = 0, nf = v;
        while (true) {
            Mask k = sh.keys[pos];
            if (k == key) { if (v < sh.fails[pos]) sh.fails[pos] = v; nl = sh.lbs[pos]; nf = sh.fails[pos]; break; }
            if (!k) { sh.keys[pos] = key; sh.lbs[pos] = 0; sh.fails[pos] = v; sh.sz++; break; }
            pos = (pos + 1) & mask;
        }
        sh.mtx.unlock();
        auto& ent = l1[omp_get_thread_num()].tab[(size_t)(h >> 22) & (L1_SIZE - 1)];
        ent.key = key; ent.lb = nl; ent.fail = nf; ent.ub = ub_hint;
    }

    size_t total_size() const {
        size_t tot = 0; for (const auto& sh : shards) tot += sh.sz; return tot;
    }
    size_t total_bytes() const {
        size_t tot = 0; for (const auto& sh : shards) tot += sh.keys.size() * (sizeof(Mask) + 4); return tot;
    }
};

struct LadderEnv128 {
    int k, v, n;
    Mask full, priv_mask, rung_mask, rail_mask;
    Mask even_priv = 0, odd_priv = 0, even_rail = 0, odd_rail = 0;
    std::array<uint64_t, MAX_N> endpoints{};
    std::array<std::array<uint16_t, MAX_N>, MAX_K + 1> rev_wire{};

    explicit LadderEnv128(int width) : k(width), v(2 * width), n(5 * width - 2) {
        assert(width >= 2 && width <= MAX_K);
        full = bit128(n) - 1;
        priv_mask = bit128(v) - 1;
        rung_mask = (bit128(k) - 1) << v;
        rail_mask = (bit128(v - 2) - 1) << (v + k);
        for (int i = 0; i < v; i++) {
            endpoints[i] = 1ULL << i;
            if ((i & 1) == 0) even_priv |= bit128(i); else odd_priv |= bit128(i);
        }
        for (int j = 0; j < k; j++) endpoints[v + j] = (1ULL << (2 * j)) | (1ULL << (2 * j + 1));
        for (int j = 0; j < v - 2; j++) {
            endpoints[v + k + j] = (1ULL << j) | (1ULL << (j + 2));
            if ((j & 1) == 0) even_rail |= bit128(v + k + j); else odd_rail |= bit128(v + k + j);
        }
        for (int w = 1; w <= k; w++) {
            for (int i = 0; i < n; i++) rev_wire[w][i] = 255;
            for (int c = 0; c < w; c++) {
                for (int s = 0; s < 2; s++) rev_wire[w][2 * c + s] = (uint16_t)(2 * (w - 1 - c) + s);
                rev_wire[w][v + c] = (uint16_t)(v + (w - 1 - c));
                if (c < w - 1)
                    for (int s = 0; s < 2; s++)
                        rev_wire[w][v + k + 2 * c + s] = (uint16_t)(v + k + 2 * (w - 2 - c) + s);
            }
        }
    }

    inline Mask swap_rails(Mask c) const noexcept {
        return (((c & even_priv) << 1) | ((c & odd_priv) >> 1))
             | (c & rung_mask)
             | (((c & even_rail) << 1) | ((c & odd_rail) >> 1));
    }
    inline Mask reverse_cols_ref(Mask c, int w) const noexcept {
        Mask o = 0; const auto& rw = rev_wire[w];
        for (Mask m = c; m; m ^= low128(m)) o |= bit128(rw[ctz128(m)]);
        return o;
    }
    // O(1) bit-parallel column reversal (~15 cycles instead of ~60 loop iterations!)
    inline Mask reverse_cols(Mask c, int w) const noexcept {
        uint64_t p = (uint64_t)(c & priv_mask);
        uint64_t r = (uint64_t)((c & rung_mask) >> v);
        uint64_t l = (uint64_t)((c & rail_mask) >> (v + k));
        uint64_t pr = bitrev_pairs64(p, w);
        uint64_t rr = (w > 0) ? (bitrev64(r) >> (64 - w)) : 0ULL;
        uint64_t lr = bitrev_pairs64(l, w - 1);
        return (Mask)pr | ((Mask)rr << v) | ((Mask)lr << (v + k));
    }
    inline uint64_t active_verts(Mask c) const noexcept {
        uint64_t av = (uint64_t)(c & priv_mask);
        for (Mask m = c & ~priv_mask; m; m ^= low128(m)) av |= endpoints[ctz128(m)];
        return av;
    }
    inline Mask shift_canon(Mask c, uint64_t av = 0) const noexcept {
        if (!c) return 0;
        if (!av) av = active_verts(c);
        int cmin = std::countr_zero(av) >> 1;
        int cmax = (63 - std::countl_zero(av)) >> 1;
        int w = cmax - cmin + 1;
        Mask s0 = c;
        if (cmin > 0) {
            s0 = ((c & priv_mask) >> (2 * cmin))
               | (((c & rung_mask) >> (v + cmin)) << v)
               | (((c & rail_mask) >> (v + k + 2 * cmin)) << (v + k));
        }
        Mask s1 = swap_rails(s0), s2 = reverse_cols(s0, w), s3 = swap_rails(s2);
        return min(min(s0, s1), min(s2, s3));
    }
    inline int ub_match(Mask c) const noexcept {
        if (!c) return 0;
        int nw = popc128(c), ne = popc128(c & ~priv_mask);
        if (ne == 0) return nw - 1;
        uint64_t rb = (uint64_t)((c & rung_mask) >> v);
        uint64_t lb = (uint64_t)((c & rail_mask) >> (v + k));
        int dp0 = 0, dp1 = -10000, dp2 = -10000, dp3 = -10000, max_c = 0;
        if (rb) max_c = max(max_c, 63 - std::countl_zero(rb));
        if (lb) max_c = max(max_c, ((63 - std::countl_zero(lb)) >> 1) + 1);
        for (int col = 0; col <= max_c; col++) {
            int r = (int)((rb >> col) & 1ULL);
            int t = (col < max_c) ? (int)((lb >> (2 * col)) & 1ULL) : 0;
            int b = (col < max_c) ? (int)((lb >> (2 * col + 1)) & 1ULL) : 0;
            int ba = max(max(dp0, dp1), max(dp2, dp3));
            int nd0 = r ? max(ba, dp0 + 1) : ba;
            int nd1 = t ? (max(dp0, dp2) + 1) : -10000;
            int nd2 = b ? (max(dp0, dp1) + 1) : -10000;
            int nd3 = (t && b) ? (dp0 + 2) : -10000;
            dp0 = nd0; dp1 = nd1; dp2 = nd2; dp3 = nd3;
        }
        return nw + ne - 1 - max(max(dp0, dp1), max(dp2, dp3));
    }
    inline int ub_P(Mask c) const noexcept { return c ? ub_match(c) + 1 : 0; }
    inline int missing_privs(Mask c) const noexcept {
        return std::popcount(active_verts(c) & ~(uint64_t)(c & priv_mask));
    }

    struct RowsAct {
        std::array<Mask, MAX_V> r{};
        uint64_t act = 0;
    };
    inline RowsAct make_rows(Mask c) const noexcept {
        RowsAct ra;
        for (Mask m = c & priv_mask; m; m ^= low128(m)) {
            int i = ctz128(m); ra.r[i] = bit128(i); ra.act |= (1ULL << i);
        }
        for (Mask m = c & ~priv_mask; m; m ^= low128(m)) {
            int i = ctz128(m); uint64_t ep = endpoints[i];
            int a = std::countr_zero(ep), b = std::countr_zero(ep & (ep - 1));
            ra.r[a] |= bit128(i); ra.r[b] |= bit128(i);
            ra.act |= ep;
        }
        return ra;
    }

    struct ChildComps {
        Mask support = 0;
        int off = 0, nc = 0;
        std::array<Mask, 16> comps{};
        std::array<int16_t, 16> comp_ub{};
    };

    inline ChildComps restrict_comps(const RowsAct& ra, int x, bool one, bool compute_ubs = true) const noexcept {
        ChildComps out;
        std::array<Mask, MAX_V> r;
        uint64_t act = ra.act;
        Mask w = bit128(x);
        uint64_t touched = act & endpoints[x];
        for (uint64_t m = act; m; m &= (m - 1)) { int i = std::countr_zero(m); r[i] = ra.r[i]; }
        for (uint64_t m = touched; m; m &= (m - 1)) {
            int i = std::countr_zero(m);
            if (one) { r[i] = 0; act ^= (1ULL << i); }
            else { r[i] ^= w; if (!r[i]) return out; }
        }
        if (!act) return out;
        // O(1) exact simple-graph subsumption (only shrunk clause j in touched with |r[j]|==1 can subsume!)
        uint64_t kept = act;
        if (!one) {
            for (uint64_t m = touched; m; m &= (m - 1)) {
                int j = std::countr_zero(m);
                if (!(kept & (1ULL << j))) continue;
                Mask rj = r[j];
                if ((rj & (rj - 1)) == 0) { // popcount == 1
                    int eidx = ctz128(rj);
                    if (eidx >= v) {
                        int other = std::countr_zero(endpoints[eidx] ^ (1ULL << j));
                        if (kept & (1ULL << other)) {
                            if (r[other] != rj || j < other) kept ^= (1ULL << other);
                            else kept ^= (1ULL << j);
                        }
                    }
                }
            }
        }
        std::array<uint64_t, MAX_N> inc{};
        Mask supp = 0;
        for (uint64_t m = kept; m; m &= (m - 1)) {
            int i = std::countr_zero(m); Mask ri = r[i];
            supp |= ri;
            for (Mask a = ri; a; a ^= low128(a)) inc[ctz128(a)] |= (1ULL << i);
        }
        out.support = supp;
        if (!supp) return out;
        uint64_t singles = 0; Mask shared = 0; std::array<uint16_t, MAX_V> deg{};
        for (Mask a = supp; a; a ^= low128(a)) {
            int j = ctz128(a); uint64_t e = inc[j];
            if ((e & (e - 1)) == 0) singles |= e;
            else {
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
        if (!core) { out.off = nsupp; return out; }
        core |= (Mask)(singles & cv);
        out.off = nsupp - popc128(core);
        Mask edges = core & ~priv_mask, privs = core & priv_mask;
        std::array<uint64_t, MAX_V> adj{};
        for (Mask m = edges; m; m ^= low128(m)) {
            uint64_t ep = endpoints[ctz128(m)];
            int a = std::countr_zero(ep), b = std::countr_zero(ep & (ep - 1));
            adj[a] |= (1ULL << b); adj[b] |= (1ULL << a);
        }
        uint64_t rem = cv;
        while (rem) {
            uint64_t st = rem & (~rem + 1), vis = st, q = st;
            while (q) { int u = std::countr_zero(q); q &= (q - 1); uint64_t nx = adj[u] & ~vis; vis |= nx; q |= nx; }
            rem ^= vis;
            Mask cm = privs & (Mask)vis;
            for (Mask m = edges; m; m ^= low128(m)) if (endpoints[ctz128(m)] & vis) cm |= low128(m);
            out.comps[out.nc++] = shift_canon(cm, vis);
        }
        if (out.nc > 1)
            std::sort(out.comps.begin(), out.comps.begin() + out.nc, [](Mask a, Mask b) { return popc128(a) < popc128(b); });
        if (compute_ubs) {
            for (int s = 0; s < out.nc; s++) out.comp_ub[s] = (int16_t)ub_P(out.comps[s]);
        }
        return out;
    }

    // Reference O(|act|^2) version used ONLY in startup self-test!
    ChildComps restrict_comps_ref(const RowsAct& ra, int x, bool one) const {
        ChildComps out;
        std::array<Mask, MAX_V> r;
        uint64_t act = ra.act;
        Mask w = bit128(x);
        for (uint64_t m = act; m; m &= (m - 1)) { int i = std::countr_zero(m); r[i] = ra.r[i]; }
        for (uint64_t m = act & endpoints[x]; m; m &= (m - 1)) {
            int i = std::countr_zero(m);
            if (one) { r[i] = 0; act ^= (1ULL << i); } else { r[i] ^= w; if (!r[i]) return out; }
        }
        if (!act) return out;
        uint64_t kept = act;
        for (uint64_t m1 = act; m1; m1 &= (m1 - 1)) {
            int i = std::countr_zero(m1); Mask ri = r[i];
            for (uint64_t m2 = act; m2; m2 &= (m2 - 1)) {
                int j = std::countr_zero(m2); if (i == j) continue;
                Mask rj = r[j];
                if ((rj & ri) == rj && (rj != ri || j < i)) { kept ^= (1ULL << i); break; }
            }
        }
        std::array<uint64_t, MAX_N> inc{}; Mask supp = 0;
        for (uint64_t m = kept; m; m &= (m - 1)) { int i = std::countr_zero(m); supp |= r[i]; for (Mask a = r[i]; a; a ^= low128(a)) inc[ctz128(a)] |= (1ULL << i); }
        out.support = supp; if (!supp) return out;
        uint64_t singles = 0; Mask shared = 0; std::array<uint16_t, MAX_V> deg{};
        for (Mask a = supp; a; a ^= low128(a)) { uint64_t e = inc[ctz128(a)]; if (std::popcount(e)==1) singles|=e; else { shared|=low128(a); deg[std::countr_zero(e)]++; deg[std::countr_zero(e&(e-1))]++; } }
        Mask core = 0; uint64_t cv = 0;
        for (Mask a = shared; a; a ^= low128(a)) { uint64_t e = inc[ctz128(a)]; if (deg[std::countr_zero(e)]>1 || deg[std::countr_zero(e&(e-1))]>1) { core|=low128(a); cv|=e; } }
        int nsupp = popc128(supp); if (!core) { out.off = nsupp; return out; }
        core |= (Mask)(singles & cv); out.off = nsupp - popc128(core);
        Mask edges = core & ~priv_mask, privs = core & priv_mask;
        std::array<uint64_t, MAX_V> adj{};
        for (Mask m = edges; m; m ^= low128(m)) { uint64_t ep = endpoints[ctz128(m)]; int a = std::countr_zero(ep), b = std::countr_zero(ep&(ep-1)); adj[a]|=(1ULL<<b); adj[b]|=(1ULL<<a); }
        uint64_t rem = cv;
        while (rem) {
            uint64_t st = rem & (~rem + 1), vis = st, q = st;
            while (q) { int u = std::countr_zero(q); q &= (q - 1); uint64_t nx = adj[u] & ~vis; vis |= nx; q |= nx; }
            rem ^= vis; Mask cm = privs & (Mask)vis;
            for (Mask m = edges; m; m ^= low128(m)) if (endpoints[ctz128(m)] & vis) cm |= low128(m);
            out.comps[out.nc++] = shift_canon(cm, vis);
        }
        if (out.nc > 1) std::sort(out.comps.begin(), out.comps.begin() + out.nc, [](Mask a, Mask b) { return popc128(a) < popc128(b); });
        return out;
    }

    Mask mask_full_ladder(int width) const {
        Mask m = 0;
        for (int c = 0; c < width; c++) {
            m |= bit128(2 * c) | bit128(2 * c + 1) | bit128(v + c);
            if (c + 1 < width) m |= bit128(v + k + 2 * c) | bit128(v + k + 2 * c + 1);
        }
        return shift_canon(m);
    }
    Mask remove_vertex(Mask m, int vert) const {
        for (int i = 0; i < n; i++) if ((m & bit128(i)) && (endpoints[i] & (1ULL << vert))) m ^= bit128(i);
        return m;
    }
    Mask mask_pendant(int kc) const { return shift_canon(remove_vertex(mask_full_ladder(kc + 1), 0)); }
    Mask mask_double_same(int kc) const {
        Mask m = mask_full_ladder(kc + 2);
        return shift_canon(remove_vertex(remove_vertex(m, 0), 2 * (kc + 1)));
    }
    Mask mask_double_opp(int kc) const {
        Mask m = mask_full_ladder(kc + 2);
        return shift_canon(remove_vertex(remove_vertex(m, 0), 2 * (kc + 1) + 1));
    }
    Mask mask_double_unbal(int kc) const { return (kc & 1) ? mask_double_same(kc) : mask_double_opp(kc); }
    Mask mask_double_bal(int kc) const { return (kc & 1) ? mask_double_opp(kc) : mask_double_same(kc); }
};

struct ParallelDSProver128 {
    const LadderEnv128& env;
    bool use_sp;
    ShardedMemo128 memo;
    std::atomic<uint64_t> nodes{0}, fg_nodes{0};

    ParallelDSProver128(const LadderEnv128& e, bool sp) : env(e), use_sp(sp) {}

    inline std::pair<int, int> cb_ub(Mask c, int16_t ub) const {
        auto [ml, mf] = memo.get_with_ub(c, ub);
        return {(int)ml, min((int)ub, (int)mf - 1)};
    }

    bool prove_sum(const LadderEnv128::ChildComps& cc, int req, int depth, const std::atomic<bool>* cancel) {
        if (cancel && cancel->load(std::memory_order_relaxed)) return false;
        int rr = req - cc.off;
        if (rr <= 0) return true;
        if (cc.nc == 0) return false;
        if (cc.nc == 1) return prove_P(cc.comps[0], rr, depth + 1, cancel, cc.comp_ub[0]);
        int lbs[16], ubs[16], sl = 0, su = 0;
        for (int s = 0; s < cc.nc; s++) { auto [l, u] = cb_ub(cc.comps[s], cc.comp_ub[s]); lbs[s] = l; ubs[s] = u; sl += l; su += u; }
        if (sl >= rr) return true;
        if (su < rr) return false;

        int mns[16], n_mand = 0;
        for (int s = 0; s < cc.nc; s++) { mns[s] = rr - (su - ubs[s]); if (mns[s] > lbs[s]) n_mand++; }
        if (depth <= 6 && n_mand >= 2) {
            std::atomic<bool> local_fail{false};
            #pragma omp taskgroup
            {
                for (int s = 0; s < cc.nc; s++) if (mns[s] > lbs[s]) {
                    Mask comp = cc.comps[s]; int mn = mns[s]; int16_t cub_s = cc.comp_ub[s];
                    #pragma omp task firstprivate(comp, mn, cub_s) shared(local_fail)
                    {
                        if (!local_fail.load(std::memory_order_relaxed) && !(cancel && cancel->load(std::memory_order_relaxed))) {
                            if (!prove_P(comp, mn, depth + 1, &local_fail, cub_s)) local_fail.store(true, std::memory_order_relaxed);
                        }
                    }
                }
            }
            if (local_fail.load() || (cancel && cancel->load(std::memory_order_relaxed))) return false;
            sl = su = 0;
            for (int s = 0; s < cc.nc; s++) { auto [l, u] = cb_ub(cc.comps[s], cc.comp_ub[s]); lbs[s] = l; ubs[s] = u; sl += l; su += u; }
            if (sl >= rr) return true;
            if (su < rr) return false;
        } else {
            for (int s = 0; s < cc.nc; s++) {
                int mn = rr - (su - ubs[s]);
                if (mn > lbs[s]) {
                    if (!prove_P(cc.comps[s], mn, depth + 1, cancel, cc.comp_ub[s])) return false;
                    auto [nl, nu] = cb_ub(cc.comps[s], cc.comp_ub[s]); sl += nl - lbs[s]; su += nu - ubs[s]; lbs[s] = nl; ubs[s] = nu;
                    if (sl >= rr) return true;
                    if (su < rr) return false;
                }
            }
        }
        for (int s = 0; s < cc.nc; s++) {
            while (sl < rr && lbs[s] < ubs[s]) {
                if (cancel && cancel->load(std::memory_order_relaxed)) return false;
                int want = min(ubs[s], lbs[s] + (rr - sl));
                prove_P(cc.comps[s], want, depth + 1, cancel, cc.comp_ub[s]);
                auto [nl, nu] = cb_ub(cc.comps[s], cc.comp_ub[s]); sl += nl - lbs[s]; su += nu - ubs[s]; lbs[s] = nl; ubs[s] = nu;
                if (su < rr) return false;
            }
            if (sl >= rr) return true;
        }
        return sl >= rr;
    }

    bool prove_P(Mask code, int target, int depth = 0, const std::atomic<bool>* cancel = nullptr, int16_t known_ub = -1) {
        if (target <= 0) return true;
        if (!code) return false;
        if (cancel && cancel->load(std::memory_order_relaxed)) return false;
        int16_t my_ub = (known_ub >= 0) ? known_ub : (int16_t)env.ub_P(code);
        if (target > my_ub) { memo.update_fail(code, (int16_t)target, my_ub); return false; }
        auto [ml, mf] = memo.get_fast(code, target, my_ub);
        if (ml >= target) return true;
        if (mf <= target) return false;

        nodes.fetch_add(1, std::memory_order_relaxed);
        auto ra = env.make_rows(code);
        int xs[MAX_N], nx = 0;
        for (Mask m = code; m; m ^= low128(m)) xs[nx++] = ctz128(m);

        LadderEnv128::ChildComps ch[MAX_N][2];
        int lb[MAX_N][2], cub[MAX_N][2];
        auto ref = [&](int i, int val) {
            if (!ch[i][val].support) { lb[i][val] = cub[i][val] = -10000; return; }
            int sl = ch[i][val].off, su = ch[i][val].off;
            for (int s = 0; s < ch[i][val].nc; s++) {
                auto [cl, cu] = cb_ub(ch[i][val].comps[s], ch[i][val].comp_ub[s]);
                sl += cl; su += cu;
            }
            lb[i][val] = sl; cub[i][val] = su;
        };
        for (int i = 0; i < nx; i++) {
            for (int val = 0; val < 2; val++) { ch[i][val] = env.restrict_comps(ra, xs[i], val == 1, true); ref(i, val); }
            if (1 + max(lb[i][0], lb[i][1]) >= target) { memo.update_lb(code, (int16_t)target, my_ub); return true; }
            if (2 + min(lb[i][0], lb[i][1]) >= target) { memo.update_lb(code, (int16_t)target, my_ub); return true; }
        }
        auto is_cancelled = [&]() { return cancel && cancel->load(std::memory_order_relaxed); };
        auto record_fail = [&]() { if (!is_cancelled()) memo.update_fail(code, (int16_t)target, my_ub); return false; };
        auto eval_c = [&](int i, int val, int req) -> bool {
            if (is_cancelled()) return false;
            ref(i, val);
            if (req <= lb[i][val]) return true;
            if (req > cub[i][val]) return false;
            bool ok = prove_sum(ch[i][val], req, depth + 1, cancel);
            ref(i, val);
            if (ok) lb[i][val] = max(lb[i][val], req);
            else if (!is_cancelled()) cub[i][val] = min(cub[i][val], req - 1);
            return ok;
        };

        // 1. SPLIT_2 (ordered by p, hit1, mu, mc; NO recursive PIN_1!)
        struct SC { int i, mu, p, mc, hit1; };
        SC sc[MAX_N]; int nsc = 0;
        for (int i = 0; i < nx; i++) if (min(cub[i][0], cub[i][1]) >= target - 2) {
            int msz = 0;
            for (int v = 0; v < 2; v++) for (int s = 0; s < ch[i][v].nc; s++) msz = max(msz, popc128(ch[i][v].comps[s]));
            int hit1 = (lb[i][0] >= target - 2 ? 1 : 0) + (lb[i][1] >= target - 2 ? 1 : 0);
            sc[nsc++] = {i, min(cub[i][0], cub[i][1]), xs[i] < env.v ? 1 : 0, msz, hit1};
        }
        std::sort(sc, sc + nsc, [](const SC& a, const SC& b) {
            if (a.p != b.p) return a.p > b.p;
            if (a.hit1 != b.hit1) return a.hit1 > b.hit1;
            if (a.mu != b.mu) return a.mu > b.mu;
            return a.mc < b.mc;
        });
        for (int t = 0; t < nsc; t++) {
            if (is_cancelled()) return false;
            int i = sc[t].i; ref(i, 0); ref(i, 1);
            if (min(cub[i][0], cub[i][1]) < target - 2) continue;
            // Parallelize BOTH mandatory branches of the top SPLIT_2 candidate when unproved!
            if (t == 0 && depth <= 5 && nx >= 16 && lb[i][0] < target - 2 && lb[i][1] < target - 2) {
                std::atomic<bool> local_fail{false};
                #pragma omp taskgroup
                {
                    #pragma omp task shared(local_fail)
                    {
                        if (!local_fail.load(std::memory_order_relaxed) && !is_cancelled()) {
                            if (!prove_sum(ch[i][1], target - 2, depth + 1, &local_fail)) local_fail.store(true, std::memory_order_relaxed);
                        }
                    }
                    #pragma omp task shared(local_fail)
                    {
                        if (!local_fail.load(std::memory_order_relaxed) && !is_cancelled()) {
                            if (!prove_sum(ch[i][0], target - 2, depth + 1, &local_fail)) local_fail.store(true, std::memory_order_relaxed);
                        }
                    }
                }
                ref(i, 0); ref(i, 1);
                if (!local_fail.load() && !is_cancelled()) { memo.update_lb(code, (int16_t)target, my_ub); return true; }
                if (is_cancelled()) return false;
                continue;
            }
            int f = cub[i][0] <= cub[i][1] ? 0 : 1;
            if (eval_c(i, f, target - 2) && eval_c(i, 1 - f, target - 2)) {
                memo.update_lb(code, (int16_t)target, my_ub); return true;
            }
        }
        if (is_cancelled()) return false;

        // 2. STRONG_FIRST_GATE (+ Cross-Component Immunity, + SPLIT_POL if use_sp)
        for (int i = 0; i < nx; i++) {
            ref(i, 0); ref(i, 1);
            for (int a = 0; a < 2; a++) {
                int xb = max(cub[i][a] + 3, cub[i][1 - a] + 2);
                if (use_sp) xb = max(xb, min(cub[i][a] + 4, cub[i][1 - a] + 3));
                if (xb < target) return record_fail();
            }
        }
        struct FG { uint16_t i, j, a, b, m, q; };
        std::vector<FG> open; open.reserve(nx * (nx - 1) * 2);
        auto clb = [&](const FG& c) {
            int b = max(max(lb[c.i][c.a] + c.m + 1, lb[c.i][1 - c.a] + c.m),
                        max(lb[c.j][c.b] + c.q + 1, lb[c.j][1 - c.b] + c.q));
            if (use_sp) {
                if (c.m == 2) b = max(b, min(lb[c.i][c.a] + 4, lb[c.i][1 - c.a] + 3));
                if (c.q == 2) b = max(b, min(lb[c.j][c.b] + 4, lb[c.j][1 - c.b] + 3));
            }
            return b;
        };
        auto cub_fg = [&](const FG& c) {
            int b = max(max(cub[c.i][c.a] + c.m + 1, cub[c.i][1 - c.a] + c.m),
                        max(cub[c.j][c.b] + c.q + 1, cub[c.j][1 - c.b] + c.q));
            if (use_sp) {
                if (c.m == 2) b = max(b, min(cub[c.i][c.a] + 4, cub[c.i][1 - c.a] + 3));
                if (c.q == 2) b = max(b, min(cub[c.j][c.b] + 4, cub[c.j][1 - c.b] + 3));
            }
            return b;
        };
        for (int i = 0; i < nx; i++) {
            Mask bx = bit128(xs[i]);
            for (int j = i + 1; j < nx; j++) {
                Mask by = bit128(xs[j]);
                for (int a = 0; a < 2; a++) {
                    uint16_t q = 1 + (uint16_t)((ch[i][a].support & by) != 0);
                    for (int b = 0; b < 2; b++) {
                        uint16_t m = 1 + (uint16_t)((ch[j][b].support & bx) != 0);
                        FG c{(uint16_t)i, (uint16_t)j, (uint16_t)a, (uint16_t)b, m, q};
                        if (clb(c) >= target) continue;
                        if (cub_fg(c) < target) return record_fail();
                        open.push_back(c);
                    }
                }
            }
        }

        while (!open.empty()) {
            if (is_cancelled()) return false;
            size_t wp = 0;
            int bsc[MAX_N][2] = {}, brq[MAX_N][2], forced[MAX_N][2] = {};
            for (int i = 0; i < nx; i++) { ref(i, 0); ref(i, 1); brq[i][0] = brq[i][1] = 1000; }

            // Also include unit-forced Cross-Component Immunity obligations!
            for (int i = 0; i < nx; i++) for (int a = 0; a < 2; a++) {
                int cur = max(lb[i][a] + 3, lb[i][1 - a] + 2);
                if (use_sp) cur = max(cur, min(lb[i][a] + 4, lb[i][1 - a] + 3));
                if (cur >= target) continue;
                int o1 = (cub[i][1 - a] >= target - 2) ? 1 : 0;
                int o2 = (cub[i][a] >= target - 3) ? 1 : 0;
                int o3 = (use_sp && cub[i][1 - a] >= target - 3 && cub[i][a] >= target - 4) ? 1 : 0;
                if (o1 + o2 + o3 == 0) return record_fail();
                if (o1 + o2 + o3 == 1) {
                    if (o1) forced[i][1 - a] = max(forced[i][1 - a], target - 2);
                    else if (o2) forced[i][a] = max(forced[i][a], target - 3);
                    else { forced[i][1 - a] = max(forced[i][1 - a], target - 3); forced[i][a] = max(forced[i][a], target - 4); }
                }
            }

            for (const auto& c : open) {
                if (clb(c) >= target) continue;
                if (cub_fg(c) < target) return record_fail();
                open[wp++] = c;
                int nopt = 0, oi = -1, ov = -1, orq = -1;
                auto ao = [&](int ii, int vv, int rr) {
                    if (cub[ii][vv] >= rr) {
                        nopt++; oi = ii; ov = vv; orq = rr;
                        bsc[ii][vv]++;
                        if (rr < brq[ii][vv]) brq[ii][vv] = rr;
                    }
                };
                ao(c.i, c.a, target - c.m - 1); ao(c.i, 1 - c.a, target - c.m);
                ao(c.j, c.b, target - c.q - 1); ao(c.j, 1 - c.b, target - c.q);
                int spo = 0, spi = -1, spa = -1;
                if (use_sp) {
                    if (c.m == 2 && cub[c.i][c.a] >= target - 4 && cub[c.i][1 - c.a] >= target - 3) { spo++; spi = c.i; spa = c.a; }
                    if (c.q == 2 && cub[c.j][c.b] >= target - 4 && cub[c.j][1 - c.b] >= target - 3) { spo++; spi = c.j; spa = c.b; }
                }
                if (nopt + spo == 0) return record_fail();
                if (nopt == 1 && spo == 0) forced[oi][ov] = max(forced[oi][ov], orq);
                else if (nopt == 0 && spo == 1) {
                    forced[spi][1 - spa] = max(forced[spi][1 - spa], target - 3);
                    forced[spi][spa] = max(forced[spi][spa], target - 4);
                }
            }
            open.resize(wp);
            if (open.empty()) break;

            struct Obl { int i, v, req; };
            std::vector<Obl> obls;
            for (int i = 0; i < nx; i++) for (int v = 0; v < 2; v++)
                if (forced[i][v] > lb[i][v]) obls.push_back({i, v, forced[i][v]});

            if (!obls.empty()) {
                if (depth <= 6 && obls.size() >= 2 && nx >= 14) {
                    std::atomic<bool> local_fail{false};
                    #pragma omp taskgroup
                    {
                        for (const auto& o : obls) {
                            #pragma omp task firstprivate(o) shared(local_fail)
                            {
                                if (!local_fail.load(std::memory_order_relaxed) && !is_cancelled()) {
                                    bool ok = prove_sum(ch[o.i][o.v], o.req, depth + 1, &local_fail);
                                    if (!ok) local_fail.store(true, std::memory_order_relaxed);
                                }
                            }
                        }
                    }
                    for (const auto& o : obls) ref(o.i, o.v);
                    if (local_fail.load() || is_cancelled()) return record_fail();
                } else {
                    for (const auto& o : obls) {
                        if (!eval_c(o.i, o.v, o.req)) return record_fail();
                    }
                }
            } else {
                struct Cand { int i, v, req; double score; };
                std::vector<Cand> cands; cands.reserve(2 * nx);
                for (int i = 0; i < nx; i++) for (int val = 0; val < 2; val++) if (bsc[i][val] && brq[i][val] <= cub[i][val]) {
                    int mp = 0; for (int s = 0; s < ch[i][val].nc; s++) mp += env.missing_privs(ch[i][val].comps[s]);
                    double v = bsc[i][val] * (1.0 + 0.5 * (cub[i][val] - brq[i][val])) - 2.0 * mp + (ch[i][val].nc >= 2 ? 15.0 : 0.0);
                    cands.push_back({i, val, brq[i][val], v});
                }
                if (cands.empty()) {
                    const FG& c = open[0];
                    if (use_sp && c.m == 2 && cub[c.i][c.a] >= target - 4 && cub[c.i][1 - c.a] >= target - 3) {
                        eval_c(c.i, 1 - c.a, target - 3);
                        if (lb[c.i][1 - c.a] >= target - 3) eval_c(c.i, c.a, target - 4);
                    } else if (use_sp && c.q == 2 && cub[c.j][c.b] >= target - 4 && cub[c.j][1 - c.b] >= target - 3) {
                        eval_c(c.j, 1 - c.b, target - 3);
                        if (lb[c.j][1 - c.b] >= target - 3) eval_c(c.j, c.b, target - 4);
                    } else return record_fail();
                } else {
                    int batch = (depth == 0) ? 10 : ((depth == 1) ? 4 : ((depth == 2) ? 2 : 1));
                    if (nx < 18 || target != my_ub) batch = 1;
                    batch = min(batch, (int)cands.size());
                    if (batch == 1) {
                        auto best = std::max_element(cands.begin(), cands.end(), [](const Cand& a, const Cand& b) { return a.score < b.score; });
                        eval_c(best->i, best->v, best->req);
                    } else {
                        std::partial_sort(cands.begin(), cands.begin() + batch, cands.end(),
                                          [](const Cand& a, const Cand& b) { return a.score > b.score; });
                        #pragma omp taskgroup
                        {
                            for (int bi = 0; bi < batch; bi++) {
                                Cand cd = cands[bi];
                                #pragma omp task firstprivate(cd)
                                {
                                    if (!is_cancelled()) prove_sum(ch[cd.i][cd.v], cd.req, depth + 1, cancel);
                                }
                            }
                        }
                        for (int bi = 0; bi < batch; bi++) ref(cands[bi].i, cands[bi].v);
                    }
                }
            }
        }

        for (int i = 0; i < nx; i++) {
            for (int a = 0; a < 2; a++) {
                if (is_cancelled()) return false;
                ref(i, 0); ref(i, 1);
                int cur = max(lb[i][a] + 3, lb[i][1 - a] + 2);
                if (use_sp) cur = max(cur, min(lb[i][a] + 4, lb[i][1 - a] + 3));
                if (cur >= target) continue;
                bool ok = (cub[i][1 - a] >= target - 2 && eval_c(i, 1 - a, target - 2))
                       || (cub[i][a] >= target - 3 && eval_c(i, a, target - 3))
                       || (use_sp && cub[i][1 - a] >= target - 3 && cub[i][a] >= target - 4 &&
                           eval_c(i, 1 - a, target - 3) && eval_c(i, a, target - 4));
                if (!ok) return record_fail();
            }
        }

        fg_nodes.fetch_add(1, std::memory_order_relaxed);
        memo.update_lb(code, (int16_t)target, my_ub);
        return true;
    }

    bool prove_root(Mask code, int p_target) {
        bool ok = false;
        #pragma omp parallel
        {
            #pragma omp single
            { ok = prove_P(code, p_target, 0, nullptr); }
        }
        return ok;
    }

    struct MaskHash { size_t operator()(Mask x) const noexcept { return (size_t)hash128(x); } };
    struct ExtractStats { uint64_t decls = 0, p1 = 0, s2 = 0, fg = 0; };

    ExtractStats extract_cert(Mask root_code, int target_k, int expected_S, const std::string& path) {
        std::unordered_map<Mask, int, MaskHash> emitted;
        emitted.reserve(500000);
        std::vector<std::pair<Mask, int>> out;
        ExtractStats st;

        auto extract_sum = [&](auto&& self_ex, const LadderEnv128::ChildComps& cc, int req) -> void {
            int rr = req - cc.off;
            if (rr <= 0 || cc.nc == 0) return;
            int avail[16], tot = 0;
            for (int s = 0; s < cc.nc; s++) { avail[s] = memo.get_lb_unlocked(cc.comps[s]); tot += avail[s]; }
            assert(tot >= rr);
            int slack = tot - rr;
            for (int s = 0; s < cc.nc; s++) {
                int take = max(0, avail[s] - slack);
                slack -= (avail[s] - take);
                if (take > 0) self_ex(self_ex, cc.comps[s], take);
            }
        };

        auto rec = [&](auto&& self, Mask code, int target) -> void {
            if (target <= 0 || !code) return;
            auto eit = emitted.find(code);
            if (eit != emitted.end() && eit->second >= target) return;
            auto ra = env.make_rows(code);
            int xs[MAX_N], nx = 0;
            for (Mask m = code; m; m ^= low128(m)) xs[nx++] = ctz128(m);
            LadderEnv128::ChildComps ch[MAX_N][2]; int lb[MAX_N][2];
            for (int i = 0; i < nx; i++) for (int v = 0; v < 2; v++) {
                ch[i][v] = env.restrict_comps(ra, xs[i], v == 1, false);
                int s = ch[i][v].off, em_s = ch[i][v].off;
                for (int j = 0; j < ch[i][v].nc; j++) {
                    Mask comp = ch[i][v].comps[j];
                    s += memo.get_lb_unlocked(comp);
                    auto it2 = emitted.find(comp);
                    if (it2 != emitted.end()) em_s += it2->second;
                }
                lb[i][v] = s;
                // Zero-new-declaration PIN_1 fast-path: strictly smaller/equal cert AND 3x-4x faster!
                if (1 + em_s >= target) {
                    if (emitted[code] < target) { emitted[code] = target; out.push_back({code, target}); st.decls++; st.p1++; }
                    return;
                }
            }
            int best_p1_i = -1, best_p1_v = -1, best_p1_sz = 1000;
            for (int i = 0; i < nx; i++) for (int v = 0; v < 2; v++) if (1 + lb[i][v] >= target) {
                int sz = 0; for (int j = 0; j < ch[i][v].nc; j++) sz += popc128(ch[i][v].comps[j]);
                if (sz < best_p1_sz) { best_p1_sz = sz; best_p1_i = i; best_p1_v = v; }
            }
            if (best_p1_i != -1) {
                extract_sum(self, ch[best_p1_i][best_p1_v], target - 1);
                if (emitted[code] < target) { emitted[code] = target; out.push_back({code, target}); st.decls++; st.p1++; }
                return;
            }
            int best_s2_i = -1, best_s2_sz = 1000;
            for (int i = 0; i < nx; i++) if (2 + min(lb[i][0], lb[i][1]) >= target) {
                int sz = 0; for (int v = 0; v < 2; v++) for (int j = 0; j < ch[i][v].nc; j++) sz += popc128(ch[i][v].comps[j]);
                if (sz < best_s2_sz) { best_s2_sz = sz; best_s2_i = i; }
            }
            if (best_s2_i != -1) {
                extract_sum(self, ch[best_s2_i][0], target - 2);
                extract_sum(self, ch[best_s2_i][1], target - 2);
                if (emitted[code] < target) { emitted[code] = target; out.push_back({code, target}); st.decls++; st.s2++; }
                return;
            }
            int req[MAX_N][2] = {};
            for (int i = 0; i < nx; i++) for (int a = 0; a < 2; a++) {
                if (lb[i][1 - a] + 2 >= target) req[i][1 - a] = max(req[i][1 - a], target - 2);
                else if (lb[i][a] + 3 >= target) req[i][a] = max(req[i][a], target - 3);
                else {
                    assert(use_sp && lb[i][a] + 4 >= target && lb[i][1 - a] + 3 >= target);
                    req[i][a] = max(req[i][a], target - 4);
                    req[i][1 - a] = max(req[i][1 - a], target - 3);
                }
            }
            for (int i = 0; i < nx; i++) for (int j = i + 1; j < nx; j++) for (int a = 0; a < 2; a++) {
                int q = 1 + ((ch[i][a].support & bit128(xs[j])) != 0);
                for (int b = 0; b < 2; b++) {
                    int m = 1 + ((ch[j][b].support & bit128(xs[i])) != 0);
                    if (lb[i][a] + m + 1 >= target) req[i][a] = max(req[i][a], target - m - 1);
                    else if (lb[i][1 - a] + m >= target) req[i][1 - a] = max(req[i][1 - a], target - m);
                    else if (lb[j][b] + q + 1 >= target) req[j][b] = max(req[j][b], target - q - 1);
                    else if (lb[j][1 - b] + q >= target) req[j][1 - b] = max(req[j][1 - b], target - q);
                    else if (use_sp && m == 2 && lb[i][a] + 4 >= target && lb[i][1 - a] + 3 >= target) {
                        req[i][a] = max(req[i][a], target - 4); req[i][1 - a] = max(req[i][1 - a], target - 3);
                    } else {
                        assert(use_sp && q == 2 && lb[j][b] + 4 >= target && lb[j][1 - b] + 3 >= target);
                        req[j][b] = max(req[j][b], target - 4); req[j][1 - b] = max(req[j][1 - b], target - 3);
                    }
                }
            }
            for (int i = 0; i < nx; i++) for (int v = 0; v < 2; v++) if (req[i][v] > 0) extract_sum(self, ch[i][v], req[i][v]);
            if (emitted[code] < target) { emitted[code] = target; out.push_back({code, target}); st.decls++; st.fg++; }
        };

        rec(rec, root_code, expected_S + 1);
        std::ofstream f(path);
        int mode = use_sp ? 2 : 10;
        f << env.k << " " << target_k << " " << expected_S << " " << mode << " " << out.size() << "\n";
        for (const auto& [c, t] : out) f << to_hex128(c) << " " << t << "\n";
        return st;
    }
};

static void run_self_tests() {
    for (int b = 0; b < 126; b++) {
        Mask m = bit128(b);
        assert(popc128(m) == 1 && ctz128(m) == b && msb128(m) == b);
    }
    LadderEnv128 env(22);
    std::mt19937_64 rng(987654321);
    // Test bit-parallel reverse_cols vs reference on 100,000 random width-w masks!
    for (int it = 0; it < 100000; it++) {
        int w = 1 + (int)(rng() % 22);
        Mask p = (Mask)(rng() & ((1ULL << (2 * w)) - 1));
        Mask r = (Mask)(rng() & ((1ULL << w) - 1));
        Mask l = (w > 1) ? (Mask)(rng() & ((1ULL << (2 * (w - 1))) - 1)) : 0;
        Mask c = p | (r << env.v) | (l << (env.v + env.k));
        if (env.reverse_cols(c, w) != env.reverse_cols_ref(c, w)) { std::cerr << "FAIL w=" << w << " c=" << to_hex128(c) << " fast=" << to_hex128(env.reverse_cols(c,w)) << " ref=" << to_hex128(env.reverse_cols_ref(c,w)) << "\n"; std::exit(1); }
    }
    // Test O(1) simple-graph restrict_comps vs reference O(|act|^2) on 20,000 transitions!
    Mask cur = env.mask_full_ladder(14);
    for (int step = 0; step < 500; step++) {
        auto ra = env.make_rows(cur);
        for (Mask m = cur; m; m ^= low128(m)) {
            int x = ctz128(m);
            for (int one = 0; one < 2; one++) {
                auto a = env.restrict_comps(ra, x, one == 1, false);
                auto b = env.restrict_comps_ref(ra, x, one == 1);
                assert(a.support == b.support && a.off == b.off && a.nc == b.nc);
                for (int s = 0; s < a.nc; s++) assert(a.comps[s] == b.comps[s]);
            }
        }
        int xs[MAX_N], nx = 0; for (Mask m = cur; m; m ^= low128(m)) xs[nx++] = ctz128(m);
        auto nxt = env.restrict_comps(ra, xs[rng() % nx], (rng() & 1) == 1, false);
        cur = (nxt.nc > 0) ? nxt.comps[rng() % nxt.nc] : env.mask_full_ladder(5 + (int)(rng() % 10));
    }
    assert(env.ub_match(env.mask_full_ladder(10)) == 65);
    assert(env.ub_match(env.mask_full_ladder(14)) == 93);
    assert(env.ub_match(env.mask_full_ladder(21)) == 142);
    { ShardedMemo128 sm; sm.update_lb(Mask(1), 150, 155); assert(sm.get_fast(Mask(1), 150, 155).first == 150 && sm.get_fast(Mask(1), 150, 155).second == 30000); }
    std::cout << "[SELF-TEST OK] O(1) reverse_cols (100K), O(1) restrict_comps (20K+), LadderEnv128(22).\n" << std::flush;
}

int main(int argc, char** argv) {
    run_self_tests();
    int k_env = (argc >= 2) ? std::stoi(argv[1]) : 22;
    int k_max = (argc >= 3) ? std::stoi(argv[2]) : 21;
    int mode  = (argc >= 4) ? std::stoi(argv[3]) : 2;
    std::string out_dir = (argc >= 5) ? argv[4] : "/home/bcdennis/.gemini/antigravity/brain/e43ba8b6-6401-47e1-99f6-adbe32bc9173/scratch";
    int min_cert_w = (argc >= 6) ? std::stoi(argv[5]) : 10;

    std::cout << "Running ParallelDSProver128 v4 (int16_t): k_env=" << k_env << " k_max=" << k_max
              << " mode=" << mode << " threads=" << omp_get_max_threads() << "\n" << std::flush;

    LadderEnv128 env(k_env);
    ParallelDSProver128 prover(env, mode == 2);

    for (int w = 5; w <= k_max; w++) {
        int kc = w - 2;
        int d_tgt = 7 * kc + 1;
        int p_tgt = 7 * (w - 1) - 2;
        int s_tgt = 7 * w - 5;

        auto t0 = std::chrono::steady_clock::now();
        uint64_t n0 = prover.nodes.load(), f0 = prover.fg_nodes.load();

        bool ok_d = prover.prove_root(env.mask_double_unbal(kc), d_tgt + 1);
        if (!ok_d) { std::cerr << "FAILED D_unbal(" << kc << ") >= " << d_tgt << "\n"; return 1; }

        bool bad_bal = prover.prove_root(env.mask_double_bal(kc), d_tgt + 1);
        assert(!bad_bal);

        bool ok_p = prover.prove_root(env.mask_pendant(w - 1), p_tgt + 1);
        assert(ok_p);
        bool ok_s = prover.prove_root(env.mask_full_ladder(w), s_tgt + 1);
        assert(ok_s);
        bool bad_s = prover.prove_root(env.mask_full_ladder(w), s_tgt + 2);
        assert(!bad_s);

        double tot_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        uint64_t dn = prover.nodes.load() - n0, df = prover.fg_nodes.load() - f0;

        std::cout << "S(" << std::setw(2) << w << ") = " << std::setw(3) << s_tgt
                  << " [D_" << ((kc & 1) ? "same" : "opp ") << "(" << std::setw(2) << kc << ")=" << std::setw(3) << d_tgt
                  << ", P(" << std::setw(2) << (w - 1) << ")=" << std::setw(3) << p_tgt << "] PROVED! "
                  << "ctrl=[BAL:FAIL, S+1:FAIL] "
                  << "nodes=" << std::setw(10) << dn << " fg=" << std::setw(6) << df
                  << " memo=" << std::setw(10) << prover.memo.total_size()
                  << " (" << std::fixed << std::setprecision(1) << (prover.memo.total_bytes() / (1024.0 * 1024.0)) << " MB)"
                  << " time=" << std::setprecision(2) << tot_s << " s";

        if (w >= min_cert_w) {
            std::string cpath = out_dir + "/cert_s" + std::to_string(w) + "_ds" + (mode == 2 ? "_v4" : "_pure_v4") + ".txt";
            auto te = std::chrono::steady_clock::now();
            auto st = prover.extract_cert(env.mask_full_ladder(w), w, s_tgt, cpath);
            double te_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - te).count();
            std::cout << " | cert=" << st.decls << " decls (P1=" << st.p1 << " S2=" << st.s2 << " FG=" << st.fg << ", " << te_s << "s)";
        }
        std::cout << "\n" << std::flush;
    }
    return 0;
}
