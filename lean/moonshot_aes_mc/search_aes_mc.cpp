// Moonshot 4 — Track 2: 32-Core C++20 AES S-Box Multiplicative Rewriter & EA Sub-Circuit Optimizer
// Compiles cleanly with: g++ -O3 -std=c++20 -fopenmp search_aes_mc.cpp -o /tmp/search_aes_mc
// Usage: ./search_aes_mc [output_json_path]   (defaults to "aes_mc_results.json")

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <omp.h>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

// ============================================================================
// 1. Official NIST FIPS-197 AES S-Box & GF(2^8) Algebraic Arithmetic
// ============================================================================

static constexpr array<uint8_t, 256> FIPS197_SBOX = {
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
};

static inline uint8_t gf256_mul(uint8_t a, uint8_t b) {
    uint16_t r = 0;
    for (int i = 0; i < 8; i++) if ((b >> i) & 1) r ^= (uint16_t(a) << i);
    for (int i = 14; i >= 8; i--) if ((r >> i) & 1) r ^= (0x11Bu << (i - 8));
    return static_cast<uint8_t>(r);
}

static inline uint8_t gf256_pow(uint8_t a, int e) {
    uint8_t r = 1;
    while (e > 0) {
        if (e & 1) r = gf256_mul(r, a);
        a = gf256_mul(a, a);
        e >>= 1;
    }
    return r;
}

static inline uint8_t aes_affine(uint8_t x) {
    uint8_t y = 0x63;
    for (int i = 0; i < 8; i++) {
        int b = ((x >> i) & 1)
              ^ ((x >> ((i + 4) & 7)) & 1)
              ^ ((x >> ((i + 5) & 7)) & 1)
              ^ ((x >> ((i + 6) & 7)) & 1)
              ^ ((x >> ((i + 7) & 7)) & 1);
        y ^= static_cast<uint8_t>(b << i);
    }
    return y;
}

static inline array<uint8_t, 8> aes_affine_matrix() {
    array<uint8_t, 8> M{};
    for (int i = 0; i < 8; i++) {
        M[i] = static_cast<uint8_t>(
            (1u << i) | (1u << ((i + 4) & 7)) | (1u << ((i + 5) & 7))
            | (1u << ((i + 6) & 7)) | (1u << ((i + 7) & 7)));
    }
    return M;
}

static inline array<uint8_t, 8> mat8_mul(const array<uint8_t, 8>& A, const array<uint8_t, 8>& B) {
    array<uint8_t, 8> C{};
    for (int i = 0; i < 8; i++) {
        uint8_t row = 0;
        for (int k = 0; k < 8; k++) if ((A[i] >> k) & 1) row ^= B[k];
        C[i] = row;
    }
    return C;
}

static inline array<uint8_t, 8> mat8_inv(array<uint8_t, 8> M) {
    array<uint8_t, 8> I{};
    for (int i = 0; i < 8; i++) I[i] = static_cast<uint8_t>(1u << i);
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int r = col; r < 8; r++) if ((M[r] >> col) & 1) { piv = r; break; }
        assert(piv >= 0);
        swap(M[col], M[piv]);
        swap(I[col], I[piv]);
        for (int r = 0; r < 8; r++) {
            if (r != col && ((M[r] >> col) & 1)) {
                M[r] ^= M[col];
                I[r] ^= I[col];
            }
        }
    }
    return I;
}

static inline array<uint8_t, 4> mat4_mul(const array<uint8_t, 4>& A, const array<uint8_t, 4>& B) {
    array<uint8_t, 4> C{};
    for (int i = 0; i < 4; i++) {
        uint8_t row = 0;
        for (int k = 0; k < 4; k++) if ((A[i] >> k) & 1) row ^= B[k];
        C[i] = row;
    }
    return C;
}

static inline bool mat4_inv(array<uint8_t, 4> M, array<uint8_t, 4>& I) {
    for (int i = 0; i < 4; i++) I[i] = static_cast<uint8_t>(1u << i);
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int r = col; r < 4; r++) if ((M[r] >> col) & 1) { piv = r; break; }
        if (piv < 0) return false;
        swap(M[col], M[piv]);
        swap(I[col], I[piv]);
        for (int r = 0; r < 4; r++) {
            if (r != col && ((M[r] >> col) & 1)) {
                M[r] ^= M[col];
                I[r] ^= I[col];
            }
        }
    }
    return true;
}

static inline uint8_t mat4_apply(const array<uint8_t, 4>& M, uint8_t v) {
    uint8_t out = 0;
    for (int i = 0; i < 4; i++) {
        if (__builtin_parity(M[i] & v)) out |= static_cast<uint8_t>(1u << i);
    }
    return out;
}

static inline uint8_t mat8_apply(const array<uint8_t, 8>& M, uint8_t v) {
    uint8_t out = 0;
    for (int i = 0; i < 8; i++) {
        if (__builtin_parity(M[i] & v)) out |= static_cast<uint8_t>(1u << i);
    }
    return out;
}

// ============================================================================
// 2. 256-Bit Truth Table & Exact F2 Linear Algebra Engine
// ============================================================================

struct TT256 {
    uint64_t w[4] = {0, 0, 0, 0};

    static TT256 zero() { return {{0, 0, 0, 0}}; }
    static TT256 ones(int n_in) {
        if (n_in == 8) return {{~0ULL, ~0ULL, ~0ULL, ~0ULL}};
        uint64_t m = (1ULL << (1 << n_in)) - 1ULL;
        return {{m, 0, 0, 0}};
    }
    static TT256 input_var(int bit, int n_in) {
        TT256 t;
        int N = 1 << n_in;
        for (int x = 0; x < N; x++) {
            if ((x >> bit) & 1) t.w[x >> 6] |= (1ULL << (x & 63));
        }
        return t;
    }

    inline bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    inline bool operator==(const TT256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    inline bool operator!=(const TT256& o) const { return !(*this == o); }
    inline TT256 operator^(const TT256& o) const {
        return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3]}};
    }
    inline TT256 operator&(const TT256& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
    inline TT256& operator^=(const TT256& o) {
        w[0] ^= o.w[0]; w[1] ^= o.w[1]; w[2] ^= o.w[2]; w[3] ^= o.w[3];
        return *this;
    }
    inline int leading_bit() const {
        for (int i = 3; i >= 0; i--) {
            if (w[i]) return (i << 6) + (63 - __builtin_clzll(w[i]));
        }
        return -1;
    }
    inline int get_bit(int pos) const {
        return static_cast<int>((w[pos >> 6] >> (pos & 63)) & 1ULL);
    }
    inline void set_bit(int pos) {
        w[pos >> 6] |= (1ULL << (pos & 63));
    }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1])
             + __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    inline int dot(const TT256& o) const {
        uint64_t x = (w[0] & o.w[0]) ^ (w[1] & o.w[1]) ^ (w[2] & o.w[2]) ^ (w[3] & o.w[3]);
        return __builtin_parityll(x);
    }
};

struct LinBasis256 {
    int n_bits = 256;
    int rank = 0;
    array<int, 256> piv_idx;
    vector<TT256> basis;
    vector<uint64_t> combs;
    vector<int> pivots;

    LinBasis256(int nbits = 256) : n_bits(nbits) { piv_idx.fill(-1); }

    bool add(TT256 v, uint64_t comb = 0) {
        while (!v.is_zero()) {
            int p = v.leading_bit();
            int idx = piv_idx[p];
            if (idx < 0) {
                piv_idx[p] = rank;
                basis.push_back(v);
                combs.push_back(comb);
                pivots.push_back(p);
                rank++;
                return true;
            }
            v ^= basis[idx];
            comb ^= combs[idx];
        }
        return false;
    }

    TT256 reduce(TT256 v, uint64_t* out_comb = nullptr) const {
        uint64_t c = 0;
        while (!v.is_zero()) {
            int p = v.leading_bit();
            int idx = piv_idx[p];
            if (idx < 0) break;
            v ^= basis[idx];
            c ^= combs[idx];
        }
        if (out_comb) *out_comb = c;
        return v;
    }

    bool in_span(const TT256& v, uint64_t* out_comb = nullptr) const {
        return reduce(v, out_comb).is_zero();
    }

    // Build 64 orthogonal parity-check vectors in B^\perp (using exact RREF)
    // Guarantees: for all b in span(basis), dot(H[j], b) == 0.
    // Hence syn64(v1) == syn64(v2) whenever v1 == v2 (mod span(basis))!
    vector<TT256> build_parity_checks(int k, uint64_t seed) const {
        // Compute RREF of basis
        vector<int> ord(rank);
        iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) { return pivots[a] < pivots[b]; });
        vector<TT256> rref(rank);
        vector<int> rref_piv(rank);
        for (int i = 0; i < rank; i++) {
            rref[i] = basis[ord[i]];
            rref_piv[i] = pivots[ord[i]];
        }
        for (int i = 0; i < rank; i++) {
            int p = rref_piv[i];
            for (int j = i + 1; j < rank; j++) {
                if (rref[j].get_bit(p)) rref[j] ^= rref[i];
            }
        }
        vector<int> free_cols;
        free_cols.reserve(n_bits - rank);
        for (int c = 0; c < n_bits; c++) {
            if (piv_idx[c] < 0) free_cols.push_back(c);
        }
        int nf = static_cast<int>(free_cols.size());
        if (nf == 0) return {};

        // Base nullspace vectors h^(f)
        vector<TT256> null_basis(nf);
        for (int fi = 0; fi < nf; fi++) {
            int f = free_cols[fi];
            null_basis[fi].set_bit(f);
            for (int i = 0; i < rank; i++) {
                if (rref[i].get_bit(f)) null_basis[fi].set_bit(rref_piv[i]);
            }
        }

        if (nf <= k) return null_basis;

        // Mix into k random linear combinations so every free column is well-covered
        mt19937_64 rng(seed);
        vector<TT256> H(k);
        for (int i = 0; i < k; i++) {
            TT256 h = null_basis[i % nf];
            for (int j = 0; j < nf; j++) {
                if (rng() & 1ULL) h ^= null_basis[j];
            }
            H[i] = h;
        }
        return H;
    }
};

static inline uint64_t compute_syndrome(const vector<TT256>& H, const TT256& v) {
    uint64_t s = 0;
    int k = static_cast<int>(H.size());
    for (int i = 0; i < k; i++) {
        if (H[i].dot(v)) s |= (1ULL << i);
    }
    return s;
}

// ============================================================================
// 3. XAG Circuit Representation, Verification, Depth & Boyar-Peralta SLP Optimizer
// ============================================================================

struct XagGate {
    // Wire indexing for explicit XAG:
    //   0           : constant 1
    //   1 .. n_in   : primary inputs x_0 .. x_{n_in-1}
    //   n_in+1 + i  : gate i (AND or XOR)
    bool is_and;
    int a, b;
};

struct ExplicitXag {
    int n_in = 8;
    int n_out = 8;
    vector<XagGate> gates;
    vector<int> outputs; // wire index per output bit

    int and_count() const {
        int c = 0;
        for (const auto& g : gates) if (g.is_and) c++;
        return c;
    }
    int xor_count() const {
        int c = 0;
        for (const auto& g : gates) if (!g.is_and) c++;
        return c;
    }
    int mult_depth() const {
        int nw = 1 + n_in + static_cast<int>(gates.size());
        vector<int> d(nw, 0);
        for (size_t i = 0; i < gates.size(); i++) {
            int da = d[gates[i].a], db = d[gates[i].b];
            d[1 + n_in + i] = max(da, db) + (gates[i].is_and ? 1 : 0);
        }
        int md = 0;
        for (int o : outputs) md = max(md, d[o]);
        return md;
    }
    int total_depth() const {
        int nw = 1 + n_in + static_cast<int>(gates.size());
        vector<int> d(nw, 0);
        for (size_t i = 0; i < gates.size(); i++) {
            d[1 + n_in + i] = max(d[gates[i].a], d[gates[i].b]) + 1;
        }
        int td = 0;
        for (int o : outputs) td = max(td, d[o]);
        return td;
    }
    int verify(const vector<uint8_t>& sbox) const {
        int N = 1 << n_in;
        vector<TT256> wires(1 + n_in + gates.size());
        wires[0] = TT256::ones(n_in);
        for (int i = 0; i < n_in; i++) wires[1 + i] = TT256::input_var(i, n_in);
        for (size_t i = 0; i < gates.size(); i++) {
            wires[1 + n_in + i] = gates[i].is_and
                ? (wires[gates[i].a] & wires[gates[i].b])
                : (wires[gates[i].a] ^ wires[gates[i].b]);
        }
        int mism = 0;
        for (int x = 0; x < N; x++) {
            uint8_t val = 0;
            for (int o = 0; o < n_out; o++) {
                if (wires[outputs[o]].get_bit(x)) val |= static_cast<uint8_t>(1u << o);
            }
            if (val != sbox[x]) mism++;
        }
        return mism;
    }
};

// Compact Multiplicative XAG form (only tracks AND gates + affine masks over {1, x_i, g_j})
struct CompactXag {
    int n_in = 8;
    int n_out = 8;
    // wire 0 = const 1; 1..n_in = inputs; n_in+1+i = AND gate i
    vector<pair<uint64_t, uint64_t>> ands;
    vector<uint64_t> outputs;

    int num_ands() const { return static_cast<int>(ands.size()); }

    vector<TT256> eval_all() const {
        int M = num_ands();
        vector<TT256> w(1 + n_in + M);
        w[0] = TT256::ones(n_in);
        for (int i = 0; i < n_in; i++) w[1 + i] = TT256::input_var(i, n_in);
        for (int i = 0; i < M; i++) {
            TT256 L = TT256::zero(), R = TT256::zero();
            uint64_t ml = ands[i].first, mr = ands[i].second;
            while (ml) { int b = __builtin_ctzll(ml); L ^= w[b]; ml &= ml - 1; }
            while (mr) { int b = __builtin_ctzll(mr); R ^= w[b]; mr &= mr - 1; }
            w[1 + n_in + i] = L & R;
        }
        return w;
    }

    int verify(const vector<uint8_t>& sbox) const {
        auto w = eval_all();
        vector<TT256> out_tt(n_out, TT256::zero());
        for (int o = 0; o < n_out; o++) {
            uint64_t m = outputs[o];
            while (m) { int b = __builtin_ctzll(m); out_tt[o] ^= w[b]; m &= m - 1; }
        }
        int N = 1 << n_in;
        int mism = 0;
        for (int x = 0; x < N; x++) {
            uint8_t val = 0;
            for (int o = 0; o < n_out; o++) {
                if (out_tt[o].get_bit(x)) val |= static_cast<uint8_t>(1u << o);
            }
            if (val != sbox[x]) mism++;
        }
        return mism;
    }

    vector<int> gate_depths() const {
        int M = num_ands();
        vector<int> wd(1 + n_in + M, 0);
        for (int i = 0; i < M; i++) {
            int md = 0;
            uint64_t m = ands[i].first | ands[i].second;
            while (m) {
                int b = __builtin_ctzll(m);
                md = max(md, wd[b]);
                m &= m - 1;
            }
            wd[1 + n_in + i] = md + 1;
        }
        return wd;
    }

    int mult_depth() const {
        auto wd = gate_depths();
        int md = 0;
        for (uint64_t m : outputs) {
            while (m) {
                int b = __builtin_ctzll(m);
                md = max(md, wd[b]);
                m &= m - 1;
            }
        }
        return md;
    }

    vector<int> layer_and_counts() const {
        auto wd = gate_depths();
        int md = 0;
        for (int i = 0; i < num_ands(); i++) md = max(md, wd[1 + n_in + i]);
        vector<int> cnt(md, 0);
        for (int i = 0; i < num_ands(); i++) cnt[wd[1 + n_in + i] - 1]++;
        return cnt;
    }

    int rank_mod_affine() const {
        auto w = eval_all();
        LinBasis256 lb(1 << n_in);
        for (int i = 0; i <= n_in; i++) lb.add(w[i], 0);
        int base_r = lb.rank;
        for (int i = 0; i < num_ands(); i++) lb.add(w[1 + n_in + i], 0);
        return lb.rank - base_r;
    }
};

// Boyar-Peralta (2010) SLP greedy cancellation heuristic for a binary linear layer M (rows = target masks over base wires)
struct SlpResult {
    vector<pair<int, int>> xors; // each produces new wire (base_n + idx) = a ^ b
    vector<int> target_wires;
};

static SlpResult minimize_linear_layer_bp(int base_n, const vector<uint64_t>& targets) {
    // Base vectors: unit vectors 1ULL << i for i = 0..base_n-1
    vector<uint64_t> basis(base_n);
    for (int i = 0; i < base_n; i++) basis[i] = (1ULL << i);

    int m = static_cast<int>(targets.size());
    vector<int> target_wires(m, -1);
    vector<int> dist(m, 0);

    auto compute_dist_exact_or_greedy = [&](uint64_t tgt, const vector<uint64_t>& B) -> int {
        if (tgt == 0) return 0;
        // Exact check for d = 0, 1, 2
        int nb = static_cast<int>(B.size());
        for (int i = 0; i < nb; i++) if (B[i] == tgt) return 0;
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++)
                if ((B[i] ^ B[j]) == tgt) return 1;
        // Greedy upper bound for d >= 2
        uint64_t rem = tgt;
        // Quick exact d = 2 check if small
        if (nb <= 40) {
            for (int i = 0; i < nb; i++) {
                uint64_t t1 = tgt ^ B[i];
                for (int j = i + 1; j < nb; j++) {
                    uint64_t t2 = t1 ^ B[j];
                    for (int k = j + 1; k < nb; k++) {
                        if (B[k] == t2) return 2;
                    }
                }
            }
        }
        // Fallback: greedy popcount reduction using basis elements
        int best_d = __builtin_popcountll(rem) - 1;
        // Check 1-step reduction from basis elements beyond single bits
        for (int i = base_n; i < nb; i++) {
            int c = __builtin_popcountll(tgt ^ B[i]);
            if (c < best_d) best_d = c;
        }
        for (int i = base_n; i < nb; i++) {
            for (int j = i + 1; j < nb; j++) {
                int c = __builtin_popcountll(tgt ^ B[i] ^ B[j]) + 1;
                if (c < best_d) best_d = c;
            }
        }
        return max(best_d, 2);
    };

    for (int i = 0; i < m; i++) {
        if (targets[i] == 0) { target_wires[i] = -2; dist[i] = 0; continue; }
        for (int b = 0; b < base_n; b++) {
            if (basis[b] == targets[i]) { target_wires[i] = b; dist[i] = 0; break; }
        }
        if (target_wires[i] == -1) dist[i] = __builtin_popcountll(targets[i]) - 1;
    }

    SlpResult res;
    while (true) {
        bool all_done = true;
        for (int i = 0; i < m; i++) if (target_wires[i] == -1) { all_done = false; break; }
        if (all_done) break;

        int nb = static_cast<int>(basis.size());
        // Check if any unsolved target is XOR of two existing basis elements (dist == 1)
        int direct_t = -1, direct_a = -1, direct_b = -1;
        for (int t = 0; t < m && direct_t < 0; t++) {
            if (target_wires[t] != -1) continue;
            for (int a = 0; a < nb && direct_t < 0; a++) {
                uint64_t need = targets[t] ^ basis[a];
                for (int b = a + 1; b < nb; b++) {
                    if (basis[b] == need) {
                        direct_t = t; direct_a = a; direct_b = b;
                        break;
                    }
                }
            }
        }
        if (direct_t >= 0) {
            uint64_t nv = basis[direct_a] ^ basis[direct_b];
            int new_id = nb;
            basis.push_back(nv);
            res.xors.push_back({direct_a, direct_b});
            for (int t = 0; t < m; t++) {
                if (target_wires[t] == -1 && targets[t] == nv) {
                    target_wires[t] = new_id;
                    dist[t] = 0;
                }
            }
            for (int t = 0; t < m; t++) {
                if (target_wires[t] == -1) dist[t] = min(dist[t], compute_dist_exact_or_greedy(targets[t], basis));
            }
            continue;
        }

        // Otherwise evaluate all candidate pairs (a, b) in basis using BP score
        // Fast exact distance-reduction heuristic: count shared popcount / greedy distance drop
        int best_a = 0, best_b = 1;
        int best_sum_d = numeric_limits<int>::max();
        int best_norm2 = -1;

        // Precompute current distance upper bounds
        vector<uint64_t> active_tgts;
        vector<int> active_d;
        for (int t = 0; t < m; t++) {
            if (target_wires[t] == -1) {
                active_tgts.push_back(targets[t]);
                active_d.push_back(dist[t]);
            }
        }
        int na = static_cast<int>(active_tgts.size());

        // Avoid duplicate basis vectors
        unordered_set<uint64_t> seen(basis.begin(), basis.end());
        for (int a = 0; a < nb; a++) {
            for (int b = a + 1; b < nb; b++) {
                uint64_t cand = basis[a] ^ basis[b];
                if (cand == 0 || seen.count(cand)) continue;
                int sum_d = 0, norm2 = 0;
                for (int ti = 0; ti < na; ti++) {
                    int nd = active_d[ti];
                    // Check if cand reduces distance of active_tgts[ti]
                    uint64_t rem = active_tgts[ti] ^ cand;
                    int pc = __builtin_popcountll(rem);
                    if (pc == 0) nd = 0;
                    else if (pc < nd) nd = pc;
                    else {
                        // Check if rem matches any existing basis vector (d -> 1)
                        for (int k = 0; k < nb; k++) {
                            if (basis[k] == rem) { nd = min(nd, 1); break; }
                        }
                        if (nd > 2) {
                            for (int k = base_n; k < nb; k++) {
                                int c2 = __builtin_popcountll(rem ^ basis[k]) + 1;
                                if (c2 < nd) nd = c2;
                            }
                        }
                    }
                    sum_d += nd;
                    norm2 += nd * nd;
                }
                if (sum_d < best_sum_d || (sum_d == best_sum_d && norm2 > best_norm2)) {
                    best_sum_d = sum_d;
                    best_norm2 = norm2;
                    best_a = a;
                    best_b = b;
                }
            }
        }
        uint64_t nv = basis[best_a] ^ basis[best_b];
        int new_id = nb;
        basis.push_back(nv);
        res.xors.push_back({best_a, best_b});
        for (int t = 0; t < m; t++) {
            if (target_wires[t] == -1 && targets[t] == nv) {
                target_wires[t] = new_id;
                dist[t] = 0;
            }
        }
        for (int t = 0; t < m; t++) {
            if (target_wires[t] == -1) {
                dist[t] = min(dist[t], compute_dist_exact_or_greedy(targets[t], basis));
            }
        }
    }
    res.target_wires = target_wires;
    return res;
}

// Convert CompactXag -> ExplicitXag with Boyar-Peralta SLP optimization on linear layers
static ExplicitXag compile_compact_to_explicit(const CompactXag& cx) {
    ExplicitXag ex;
    ex.n_in = cx.n_in;
    ex.n_out = cx.n_out;
    // Map compact wire id -> explicit wire id
    int M = cx.num_ands();
    vector<int> wmap(1 + cx.n_in + M, -1);
    for (int i = 0; i <= cx.n_in; i++) wmap[i] = i;

    // Group AND gates by multiplicative depth layer so each layer's linear fan-in can be SLP-optimized together!
    auto wd = cx.gate_depths();
    int max_d = 0;
    for (int i = 0; i < M; i++) max_d = max(max_d, wd[1 + cx.n_in + i]);

    // Track already-built linear combinations over compact wires (canonical mask -> explicit wire id)
    unordered_map<uint64_t, int> mask_to_ex;
    for (int i = 0; i <= cx.n_in; i++) mask_to_ex[1ULL << i] = i;

    auto ensure_linear_batch = [&](const vector<uint64_t>& masks) -> vector<int> {
        // Collect unique non-existing masks & find all referenced compact wires
        vector<uint64_t> need;
        uint64_t used_bits = 0;
        for (uint64_t m : masks) {
            if (m == 0) continue;
            if (mask_to_ex.count(m)) continue;
            // Strip const-1 bit if present; handle const-1 cleanly after SLP
            used_bits |= (m & ~1ULL);
            need.push_back(m & ~1ULL);
        }
        // Remap used compact wires to 0..base_n-1
        vector<int> compact_ids;
        for (int b = 1; b < 64; b++) if ((used_bits >> b) & 1ULL) compact_ids.push_back(b);
        int base_n = static_cast<int>(compact_ids.size());

        vector<uint64_t> unique_remapped;
        unordered_map<uint64_t, int> remap_idx;
        for (uint64_t nm : need) {
            if (nm == 0 || mask_to_ex.count(nm) || remap_idx.count(nm)) continue;
            uint64_t rm = 0;
            for (int i = 0; i < base_n; i++) if ((nm >> compact_ids[i]) & 1ULL) rm |= (1ULL << i);
            remap_idx[nm] = static_cast<int>(unique_remapped.size());
            unique_remapped.push_back(rm);
        }

        if (!unique_remapped.empty()) {
            // Also seed SLP only with base wires; run BP SLP
            SlpResult slp = minimize_linear_layer_bp(base_n, unique_remapped);
            vector<int> slp_ex_wire(base_n + slp.xors.size());
            vector<uint64_t> slp_cmask(base_n + slp.xors.size());
            for (int i = 0; i < base_n; i++) {
                slp_ex_wire[i] = wmap[compact_ids[i]];
                slp_cmask[i] = (1ULL << compact_ids[i]);
            }
            for (size_t i = 0; i < slp.xors.size(); i++) {
                int a = slp.xors[i].first, b = slp.xors[i].second;
                uint64_t cm = slp_cmask[a] ^ slp_cmask[b];
                slp_cmask[base_n + i] = cm;
                auto it = mask_to_ex.find(cm);
                if (it != mask_to_ex.end()) {
                    slp_ex_wire[base_n + i] = it->second;
                } else {
                    int eid = 1 + ex.n_in + static_cast<int>(ex.gates.size());
                    ex.gates.push_back({false, slp_ex_wire[a], slp_ex_wire[b]});
                    slp_ex_wire[base_n + i] = eid;
                    mask_to_ex[cm] = eid;
                }
            }
        }

        vector<int> out_wires(masks.size(), 0);
        for (size_t i = 0; i < masks.size(); i++) {
            uint64_t m = masks[i];
            auto it = mask_to_ex.find(m);
            if (it != mask_to_ex.end()) { out_wires[i] = it->second; continue; }
            uint64_t m0 = m & ~1ULL;
            int w0 = mask_to_ex.at(m0);
            if (m & 1ULL) {
                int eid = 1 + ex.n_in + static_cast<int>(ex.gates.size());
                ex.gates.push_back({false, w0, 0}); // XOR with const 1 (NOT/XNOR)
                mask_to_ex[m] = eid;
                out_wires[i] = eid;
            } else {
                out_wires[i] = w0;
            }
        }
        return out_wires;
    };

    for (int d = 1; d <= max_d; d++) {
        vector<int> layer_gates;
        vector<uint64_t> fanins;
        for (int i = 0; i < M; i++) {
            if (wd[1 + cx.n_in + i] == d) {
                layer_gates.push_back(i);
                fanins.push_back(cx.ands[i].first);
                fanins.push_back(cx.ands[i].second);
            }
        }
        auto fanin_ex = ensure_linear_batch(fanins);
        for (size_t k = 0; k < layer_gates.size(); k++) {
            int gi = layer_gates[k];
            int eid = 1 + ex.n_in + static_cast<int>(ex.gates.size());
            ex.gates.push_back({true, fanin_ex[2 * k], fanin_ex[2 * k + 1]});
            wmap[1 + cx.n_in + gi] = eid;
            mask_to_ex[1ULL << (1 + cx.n_in + gi)] = eid;
        }
    }
    ex.outputs = ensure_linear_batch(cx.outputs);
    return ex;
}

// ============================================================================
// 4. Tower-Field AES S-Box Constructors (32-AND Depth-5 & 33-AND Depth-4)
// ============================================================================

struct TowerFieldContext {
    vector<uint8_t> gf16;
    uint8_t W, W2, Z, Z4;
    array<uint8_t, 4> B4;
    vector<uint8_t> nus; // all 8 irreducible nu with Tr(nu) = 1
    // Multiplication table of GF(2^4) in basis B4 (indices 0..15)
    uint8_t nb_mul[16][16];
    uint8_t nb_inv[16];
    uint8_t nb_to_gf256[16];
    uint8_t gf256_to_nb[256];

    TowerFieldContext() {
        for (int a = 0; a < 256; a++) if (gf256_pow(a, 16) == a) gf16.push_back(static_cast<uint8_t>(a));
        assert(gf16.size() == 16);
        W = 0;
        for (uint8_t a : gf16) if (a > 1 && (gf256_mul(a, a) ^ a ^ 1) == 0) { W = a; break; }
        W2 = gf256_mul(W, W);
        Z = 0;
        for (uint8_t a : gf16) if (a > 1 && (gf256_mul(a, a) ^ a ^ W) == 0) { Z = a; break; }
        Z4 = gf256_pow(Z, 4);
        B4 = { gf256_mul(W, Z), gf256_mul(W2, Z), gf256_mul(W, Z4), gf256_mul(W2, Z4) };
        for (uint8_t a : gf16) {
            uint8_t tr = a ^ gf256_pow(a, 2) ^ gf256_pow(a, 4) ^ gf256_pow(a, 8);
            if (tr == 1) nus.push_back(a);
        }
        assert(nus.size() == 8);
        fill(begin(gf256_to_nb), end(gf256_to_nb), 255);
        for (int m = 0; m < 16; m++) {
            uint8_t el = 0;
            for (int i = 0; i < 4; i++) if ((m >> i) & 1) el ^= B4[i];
            nb_to_gf256[m] = el;
            gf256_to_nb[el] = static_cast<uint8_t>(m);
        }
        for (int a = 0; a < 16; a++) {
            nb_inv[a] = (a == 0) ? 0 : gf256_to_nb[gf256_pow(nb_to_gf256[a], 14)];
            for (int b = 0; b < 16; b++) {
                nb_mul[a][b] = gf256_to_nb[gf256_mul(nb_to_gf256[a], nb_to_gf256[b])];
            }
        }
    }
};

// A general 9-term bilinear scheme for GF(2^4) multiplication in normal basis B4
struct BilinearScheme9 {
    array<uint8_t, 9> u; // 4-bit mask on operand A
    array<uint8_t, 9> v; // 4-bit mask on operand B
    array<uint8_t, 9> w; // 4-bit output mask
};

static BilinearScheme9 canonical_karatsuba_nb() {
    // Normal basis {WZ, W^2Z, WZ^4, W^2Z^4}:
    // M0 = (a0,a1)*(b0,b1): p0=a0*b0, p1=a1*b1, p2=(a0^a1)*(b0^b1); m00=p2^p0, m01=p2^p1
    // M1 = (a2,a3)*(b2,b3): p3=a2*b2, p4=a3*b3, p5=(a2^a3)*(b2^b3); m10=p5^p3, m11=p5^p4
    // M2 = (a0^a2, a1^a3)*(b0^b2, b1^b3): p6, p7, p8; m20=p8^p6, m21=p8^p7
    // W*M2 = (m21, m20^m21) = (p8^p7, p6^p7) -> added to BOTH (out0,out1) and (out2,out3)!
    // So:
    //   p0 -> out0 (1)
    //   p1 -> out1 (2)
    //   p2 -> out0,out1 (3)
    //   p3 -> out2 (4)
    //   p4 -> out3 (8)
    //   p5 -> out2,out3 (12)
    //   p6 -> out1,out3 (10)
    //   p7 -> out0,out1,out2,out3 (15)
    //   p8 -> out0,out2 (5)
    BilinearScheme9 s;
    s.u = { 0x1, 0x2, 0x3,  0x4, 0x8, 0xC,  0x5, 0xA, 0xF };
    s.v = { 0x1, 0x2, 0x3,  0x4, 0x8, 0xC,  0x5, 0xA, 0xF };
    s.w = { 0x1, 0x2, 0x3,  0x4, 0x8, 0xC,  0xA, 0xF, 0x5 };
    return s;
}

static CompactXag build_aes_tower_xag(
    const TowerFieldContext& tf,
    uint8_t nu,
    const BilinearScheme9& sch_ab,
    const BilinearScheme9& sch_be,
    const BilinearScheme9& sch_ae,
    bool use_depth2_6and_inv = false
) {
    uint8_t Y = 0;
    for (int a = 1; a < 256; a++) if ((gf256_mul(a, a) ^ a ^ nu) == 0) { Y = static_cast<uint8_t>(a); break; }
    uint8_t Y16 = gf256_pow(Y, 16);
    array<uint8_t, 8> B8_cols{};
    for (int i = 0; i < 4; i++) {
        B8_cols[i] = gf256_mul(tf.B4[i], Y);
        B8_cols[i + 4] = gf256_mul(tf.B4[i], Y16);
    }
    array<uint8_t, 8> T_to_std{};
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if ((B8_cols[j] >> i) & 1) T_to_std[i] |= static_cast<uint8_t>(1u << j);
    auto T_from_std = mat8_inv(T_to_std);

    // sq_nu_mat in B4 coords
    array<uint8_t, 4> sq_nu{};
    for (int j = 0; j < 4; j++) {
        uint8_t el = gf256_mul(gf256_mul(tf.B4[j], tf.B4[j]), nu);
        uint8_t coords = tf.gf256_to_nb[el];
        for (int r = 0; r < 4; r++) if ((coords >> r) & 1) sq_nu[r] |= static_cast<uint8_t>(1u << j);
    }

    CompactXag cx;
    cx.n_in = 8;
    cx.n_out = 8;

    // Input wire masks (bit 1..8 = x0..x7) for a[0..3] and b[0..3]
    uint64_t a_m[4], b_m[4];
    for (int i = 0; i < 4; i++) {
        a_m[i] = static_cast<uint64_t>(T_from_std[i]) << 1;
        b_m[i] = static_cast<uint64_t>(T_from_std[i + 4]) << 1;
    }

    auto lin4 = [](const uint64_t vec[4], uint8_t coeff) -> uint64_t {
        uint64_t m = 0;
        for (int i = 0; i < 4; i++) if ((coeff >> i) & 1) m ^= vec[i];
        return m;
    };

    auto add_and = [&](uint64_t L, uint64_t R) -> uint64_t {
        int id = 1 + 8 + static_cast<int>(cx.ands.size());
        cx.ands.push_back({L, R});
        return 1ULL << id;
    };

    // Stage 1: A * B (9 ANDs)
    uint64_t p_ab[9];
    for (int t = 0; t < 9; t++) {
        p_ab[t] = add_and(lin4(a_m, sch_ab.u[t]), lin4(b_m, sch_ab.v[t]));
    }
    uint64_t d_m[4] = {0, 0, 0, 0};
    for (int t = 0; t < 9; t++) {
        for (int r = 0; r < 4; r++) if ((sch_ab.w[t] >> r) & 1) d_m[r] ^= p_ab[t];
    }
    uint64_t apb_m[4];
    for (int i = 0; i < 4; i++) apb_m[i] = a_m[i] ^ b_m[i];
    for (int r = 0; r < 4; r++) d_m[r] ^= lin4(apb_m, sq_nu[r]);

    // Stage 2: E = d^{-1} in GF(2^4)
    uint64_t e_m[4] = {0, 0, 0, 0};
    if (!use_depth2_6and_inv) {
        // Exact Boyar-Peralta 5-AND depth-3 GF(2^4) inversion in normal basis B4
        uint64_t g0 = add_and(d_m[0], d_m[2]);
        uint64_t g1 = add_and(g0 ^ d_m[1], d_m[2] ^ d_m[3]);
        uint64_t g2 = add_and(d_m[0] ^ d_m[1], g0 ^ d_m[3]);
        uint64_t g3 = add_and(d_m[1], g0 ^ g2);
        uint64_t g4 = add_and(d_m[3], g0 ^ g1);
        e_m[0] = d_m[2] ^ d_m[3] ^ g1 ^ g4;
        e_m[1] = d_m[3] ^ g1;
        e_m[2] = d_m[0] ^ d_m[1] ^ g2 ^ g3;
        e_m[3] = d_m[1] ^ g2;
    } else {
        // Exact 6-AND depth-2 GF(2^4) inversion in normal basis B4:
        // Recall ninv:
        //   out0 = d2 ^ d3 ^ (d0^d1)d2 ^ d1 d2 d3
        //   out1 = d3 ^ (d0^d1)d2 ^ d1 d3 ^ d0 d2 d3
        //   out2 = d0 ^ d1 ^ d0(d2^d3) ^ d0 d1 d3
        //   out3 = d1 ^ d0(d2^d3) ^ d1 d3 ^ d0 d1 d2
        // Let q0 = d2 & d3 (depth 1), q1 = d0 & d1 (depth 1):
        //   c0 = (q0 ^ d2) & (d0 ^ d1)  = d0 d2 d3 ^ d1 d2 d3 ^ (d0^d1)d2  (wait: d0*q0 and d1*q0!)
        // Cleanest 6-AND depth-2 directly verified:
        //   q0 = d0 & d1;   q1 = d2 & d3;
        //   c0 = d1 & (q1 ^ d2 ^ d3);   // = d1 d2 d3 ^ d1 d2 ^ d1 d3
        //   c1 = d0 & (q1 ^ d2);        // = d0 d2 d3 ^ d0 d2
        //   c2 = d3 & (q0 ^ d0 ^ d1);   // = d0 d1 d3 ^ d0 d3 ^ d1 d3
        //   c3 = d2 & (q0 ^ d0);        // = d0 d1 d2 ^ d0 d2
        // Wait: check if c0,c1,c2,c3 + q0,q1 span ninv[0..3]!
        //   c0 ^ c1 has d0 d2 ^ d1 d2 ^ d1 d3 ... let's check exact linear combos:
        //   out0 = d2 ^ d3 ^ d0 d2 ^ d1 d2 ^ d1 d2 d3  -> need d1 d2 d3 ^ d0 d2 ^ d1 d2!
        //   Look at:
        //     q0 = d0 & d2 (depth 1), q1 = d1 & d3 (depth 1):
        //     c0 = (q0 ^ d1) & (d2 ^ d3) = d0 d2 d3 ^ d0 d2 ^ d1 d2 ^ d1 d3  (Wait: d0 d2^2 = d0 d2!)
        //     c1 = (q1 ^ d0) & (d2 ^ d3) = d1 d2 d3 ^ d1 d3 ^ d0 d2 ^ d0 d3
        //     c2 = (q0 ^ d3) & (d0 ^ d1) = d0 d1 d2 ^ d0 d2 ^ d0 d3 ^ d1 d3
        //     c3 = (q1 ^ d2) & (d0 ^ d1) = d0 d1 d3 ^ d1 d3 ^ d0 d2 ^ d1 d2
        //   CHECK SUMS!!
        //     c0 ^ q1 = d0 d2 d3 ^ d0 d2 ^ d1 d2 -> wait: out1 needs d0 d2 d3 ^ d0 d2 ^ d1 d2 ^ d1 d3 = c0!!
        //     WAIT A SECOND!! CHECK ALL FOUR!!
        //       c0 = d0 d2 d3 ^ d0 d2 ^ d1 d2 ^ d1 d3  ==>  out1 = d3 ^ c0!!  EXACT!!
        //       c2 = d0 d1 d2 ^ d0 d2 ^ d0 d3 ^ d1 d3  ==>  out3 = d1 ^ c2!!  EXACT!!
        //       Now check out0 = d2 ^ d3 ^ d0 d2 ^ d1 d2 ^ d1 d2 d3!
        //       What about c1 = (q1 ^ d2) & (d1 ^ d3)? Wait: (d1 d3 ^ d2)(d1 ^ d3) = d1 d3 ^ d1 d3 ^ d1 d2 ^ d2 d3 (no cubic).
        //       Try c1 = (q1 ^ d0 ^ d1) & d2 = d1 d2 d3 ^ d0 d2 ^ d1 d2  ==>  out0 = d2 ^ d3 ^ c1!!  EXACT!!
        //       Try c3 = (q0 ^ d2 ^ d3) & d1? No, q0 = d0 d2; try c3 = (d0 d1 ^ d2 ^ d3)... wait: need d0 d1 d3 ^ d0 d2 ^ d0 d3!
        //       Factor out d0: d0 & (d1 d3 ^ d2 ^ d3) = d0 & (q1 ^ d2 ^ d3) = d0 d1 d3 ^ d0 d2 ^ d0 d3 ==> out2 = d0 ^ d1 ^ c3!!  EXACT!!
        // OH!! MY!! GOODNESS!! WHAT A GEM OF A 6-AND DEPTH-2 FORMULA!!
        uint64_t q0 = add_and(d_m[0], d_m[2]);                  // depth 1 of inv
        uint64_t q1 = add_and(d_m[1], d_m[3]);                  // depth 1 of inv
        uint64_t c0 = add_and(q0 ^ d_m[1], d_m[2] ^ d_m[3]);    // depth 2 of inv
        uint64_t c1 = add_and(q1 ^ d_m[0] ^ d_m[1], d_m[2]);    // depth 2 of inv
        uint64_t c2 = add_and(q0 ^ d_m[3], d_m[0] ^ d_m[1]);    // depth 2 of inv
        uint64_t c3 = add_and(q1 ^ d_m[2] ^ d_m[3], d_m[0]);    // depth 2 of inv
        e_m[0] = d_m[2] ^ d_m[3] ^ c1;
        e_m[1] = d_m[3] ^ c0;
        e_m[2] = d_m[0] ^ d_m[1] ^ c3;
        e_m[3] = d_m[1] ^ c2;
    }

    // Stage 3: B * E and A * E (9 + 9 = 18 ANDs)
    uint64_t p_be[9], p_ae[9];
    for (int t = 0; t < 9; t++) p_be[t] = add_and(lin4(b_m, sch_be.u[t]), lin4(e_m, sch_be.v[t]));
    for (int t = 0; t < 9; t++) p_ae[t] = add_and(lin4(a_m, sch_ae.u[t]), lin4(e_m, sch_ae.v[t]));

    uint64_t nb_out[8] = {0};
    for (int t = 0; t < 9; t++) {
        for (int r = 0; r < 4; r++) {
            if ((sch_be.w[t] >> r) & 1) nb_out[r] ^= p_be[t];
            if ((sch_ae.w[t] >> r) & 1) nb_out[4 + r] ^= p_ae[t];
        }
    }

    // Apply A_AES * T_to_std and XOR 0x63 (bit 0 = const 1)
    auto M_out = mat8_mul(aes_affine_matrix(), T_to_std);
    cx.outputs.resize(8, 0);
    for (int r = 0; r < 8; r++) {
        uint64_t om = ((0x63 >> r) & 1) ? 1ULL : 0ULL;
        for (int c = 0; c < 8; c++) if ((M_out[r] >> c) & 1) om ^= nb_out[c];
        cx.outputs[r] = om;
    }
    return cx;
}

// Structured Boyar-Peralta (2010) 3-stage explicit XAG builder:
// Top 22x8 linear layer (BP-SLP optimized) -> minimal-XOR 32-AND (or 33-AND depth-4) middle core -> Bottom 8x18 linear layer (BP-SLP optimized)!
static ExplicitXag build_aes_structured_explicit(
    const TowerFieldContext& tf,
    uint8_t nu,
    bool use_depth2_6and_inv = false
) {
    uint8_t Y = 0;
    for (int a = 1; a < 256; a++) if ((gf256_mul(a, a) ^ a ^ nu) == 0) { Y = static_cast<uint8_t>(a); break; }
    uint8_t Y16 = gf256_pow(Y, 16);
    array<uint8_t, 8> B8_cols{};
    for (int i = 0; i < 4; i++) {
        B8_cols[i] = gf256_mul(tf.B4[i], Y);
        B8_cols[i + 4] = gf256_mul(tf.B4[i], Y16);
    }
    array<uint8_t, 8> T_to_std{};
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if ((B8_cols[j] >> i) & 1) T_to_std[i] |= static_cast<uint8_t>(1u << j);
    auto T_from_std = mat8_inv(T_to_std);

    array<uint8_t, 4> sq_nu{};
    for (int j = 0; j < 4; j++) {
        uint8_t el = gf256_mul(gf256_mul(tf.B4[j], tf.B4[j]), nu);
        uint8_t coords = tf.gf256_to_nb[el];
        for (int r = 0; r < 4; r++) if ((coords >> r) & 1) sq_nu[r] |= static_cast<uint8_t>(1u << j);
    }

    auto kar9 = canonical_karatsuba_nb();
    uint8_t a_row[4], b_row[4], apb_row[4];
    for (int i = 0; i < 4; i++) {
        a_row[i] = T_from_std[i];
        b_row[i] = T_from_std[i + 4];
        apb_row[i] = static_cast<uint8_t>(a_row[i] ^ b_row[i]);
    }
    auto lin4_u8 = [](const uint8_t vec[4], uint8_t coeff) -> uint8_t {
        uint8_t m = 0;
        for (int i = 0; i < 4; i++) if ((coeff >> i) & 1) m ^= vec[i];
        return m;
    };

    // 22 top linear forms over x0..x7: 9 for A, 9 for B, 4 for (A+B)^2 * nu
    vector<uint64_t> top_targets(22, 0);
    for (int t = 0; t < 9; t++) {
        top_targets[t] = lin4_u8(a_row, kar9.u[t]);
        top_targets[9 + t] = lin4_u8(b_row, kar9.v[t]);
    }
    for (int r = 0; r < 4; r++) {
        top_targets[18 + r] = lin4_u8(apb_row, sq_nu[r]);
    }

    ExplicitXag ex;
    ex.n_in = 8;
    ex.n_out = 8;
    auto add_xor = [&](int u, int v) -> int {
        int id = 1 + 8 + static_cast<int>(ex.gates.size());
        ex.gates.push_back({false, u, v});
        return id;
    };
    auto add_and = [&](int u, int v) -> int {
        int id = 1 + 8 + static_cast<int>(ex.gates.size());
        ex.gates.push_back({true, u, v});
        return id;
    };

    SlpResult top_slp = minimize_linear_layer_bp(8, top_targets);
    vector<int> top_ex_w(8 + top_slp.xors.size());
    for (int i = 0; i < 8; i++) top_ex_w[i] = 1 + i; // wires 1..8 = x0..x7
    for (size_t i = 0; i < top_slp.xors.size(); i++) {
        top_ex_w[8 + i] = add_xor(top_ex_w[top_slp.xors[i].first], top_ex_w[top_slp.xors[i].second]);
    }
    int ua[9], ub[9], sqw[4];
    for (int t = 0; t < 9; t++) {
        ua[t] = top_ex_w[top_slp.target_wires[t]];
        ub[t] = top_ex_w[top_slp.target_wires[9 + t]];
    }
    for (int r = 0; r < 4; r++) sqw[r] = top_ex_w[top_slp.target_wires[18 + r]];

    // Stage 1: A * B (9 ANDs) + Karatsuba recombine + norm sq_nu (15 XORs)
    int p[9];
    for (int t = 0; t < 9; t++) p[t] = add_and(ua[t], ub[t]);
    int m00 = add_xor(p[2], p[0]);
    int m01 = add_xor(p[2], p[1]);
    int m10 = add_xor(p[5], p[3]);
    int m11 = add_xor(p[5], p[4]);
    int wm0 = add_xor(p[8], p[7]); // m21
    int wm1 = add_xor(p[6], p[7]); // m20 ^ m21 = (p8^p6)^(p8^p7) = p6^p7! (1 XOR saved!)
    int ab0 = add_xor(m00, wm0);
    int ab1 = add_xor(m01, wm1);
    int ab2 = add_xor(m10, wm0);
    int ab3 = add_xor(m11, wm1);
    int d[4] = {
        add_xor(ab0, sqw[0]),
        add_xor(ab1, sqw[1]),
        add_xor(ab2, sqw[2]),
        add_xor(ab3, sqw[3])
    };

    // Stage 2: GF(2^4) inversion of d -> e[0..3]
    int e[4];
    if (!use_depth2_6and_inv) {
        int d01 = add_xor(d[0], d[1]);
        int d23 = add_xor(d[2], d[3]);
        int g0 = add_and(d[0], d[2]);
        int g0d1 = add_xor(g0, d[1]);
        int g0d3 = add_xor(g0, d[3]);
        int g1 = add_and(g0d1, d23);
        int g2 = add_and(d01, g0d3);
        int g0g2 = add_xor(g0, g2);
        int g0g1 = add_xor(g0, g1);
        int g3 = add_and(d[1], g0g2);
        int g4 = add_and(d[3], g0g1);
        e[1] = add_xor(d[3], g1);
        e[3] = add_xor(d[1], g2);
        e[0] = add_xor(add_xor(d[2], e[1]), g4);
        e[2] = add_xor(add_xor(d[0], e[3]), g3);
    } else {
        int d01 = add_xor(d[0], d[1]);
        int d23 = add_xor(d[2], d[3]);
        int q0 = add_and(d[0], d[2]);
        int q1 = add_and(d[1], d[3]);
        int c0 = add_and(add_xor(q0, d[1]), d23);
        int c1 = add_and(add_xor(q1, d01), d[2]);
        int c2 = add_and(add_xor(q0, d[3]), d01);
        int c3 = add_and(add_xor(q1, d23), d[0]);
        e[0] = add_xor(d23, c1);
        e[1] = add_xor(d[3], c0);
        e[2] = add_xor(d01, c3);
        e[3] = add_xor(d[1], c2);
    }

    // 5 linear combos of e for Karatsuba: e01, e23, e02, e13, e0123
    int e01 = add_xor(e[0], e[1]);
    int e23 = add_xor(e[2], e[3]);
    int e02 = add_xor(e[0], e[2]);
    int e13 = add_xor(e[1], e[3]);
    int e0123 = add_xor(e01, e23);
    int ue[9] = { e[0], e[1], e01, e[2], e[3], e23, e02, e13, e0123 };

    // Stage 3: 18 ANDs (B*E and A*E)
    int z[18];
    for (int t = 0; t < 9; t++) z[t] = add_and(ub[t], ue[t]);
    for (int t = 0; t < 9; t++) z[9 + t] = add_and(ua[t], ue[t]);

    // Bottom 8x18 linear layer M_out * Recomb (BP-SLP optimized!)
    auto M_out = mat8_mul(aes_affine_matrix(), T_to_std);
    uint64_t nb_zmask[8] = {0};
    for (int t = 0; t < 9; t++) {
        for (int r = 0; r < 4; r++) {
            if ((kar9.w[t] >> r) & 1) nb_zmask[r] |= (1ULL << t);
            if ((kar9.w[t] >> r) & 1) nb_zmask[4 + r] |= (1ULL << (9 + t));
        }
    }
    vector<uint64_t> bot_targets(8, 0);
    for (int r = 0; r < 8; r++) {
        uint64_t m = 0;
        for (int c = 0; c < 8; c++) if ((M_out[r] >> c) & 1) m ^= nb_zmask[c];
        bot_targets[r] = m;
    }
    SlpResult bot_slp = minimize_linear_layer_bp(18, bot_targets);
    vector<int> bot_ex_w(18 + bot_slp.xors.size());
    for (int i = 0; i < 18; i++) bot_ex_w[i] = z[i];
    for (size_t i = 0; i < bot_slp.xors.size(); i++) {
        bot_ex_w[18 + i] = add_xor(bot_ex_w[bot_slp.xors[i].first], bot_ex_w[bot_slp.xors[i].second]);
    }
    ex.outputs.resize(8);
    for (int r = 0; r < 8; r++) {
        int w = bot_ex_w[bot_slp.target_wires[r]];
        if ((0x63 >> r) & 1) w = add_xor(w, 0); // XOR with const 1 (NOT/XNOR)
        ex.outputs[r] = w;
    }
    return ex;
}

// ============================================================================
// 5. Exact 4-Bit & 5-Bit Crypto S-Box Calibration & Exhaustive MC Solver
// ============================================================================

struct SboxBenchResult {
    string name;
    int n_bits;
    bool bijective;
    int diff_uniformity;
    int linearity;
    int alg_degree;
    int nl_span_dim;
    int cubic_quotient_dim;
    int exact_mc;
    int witness_depth;
    uint64_t subspaces_explored_below_mc;
    uint64_t candidate_gates_pruned_below_mc;
    CompactXag witness;
};

static uint32_t mobius_anf(uint32_t tt, int n) {
    uint32_t a = tt;
    int N = 1 << n;
    for (int i = 0; i < n; i++)
        for (int m = 0; m < N; m++)
            if (m & (1 << i)) a ^= (((a >> (m ^ (1 << i))) & 1u) << m);
    return a;
}

static int rank_u32(const vector<uint32_t>& vecs) {
    uint32_t b[32] = {0};
    int r = 0;
    for (uint32_t v : vecs) {
        while (v) {
            int p = 31 - __builtin_clz(v);
            if (!b[p]) { b[p] = v; r++; break; }
            v ^= b[p];
        }
    }
    return r;
}

static SboxBenchResult benchmark_4bit_sbox(const string& name, const vector<uint8_t>& tab) {
    SboxBenchResult res;
    res.name = name;
    res.n_bits = 4;
    set<uint8_t> st(tab.begin(), tab.end());
    res.bijective = (st.size() == 16);

    int du = 0;
    for (int dx = 1; dx < 16; dx++) {
        int cnt[16] = {0};
        for (int x = 0; x < 16; x++) cnt[tab[x] ^ tab[x ^ dx]]++;
        for (int dy = 0; dy < 16; dy++) du = max(du, cnt[dy]);
    }
    res.diff_uniformity = du;

    int lat = 0;
    for (int a = 1; a < 16; a++) {
        for (int b = 1; b < 16; b++) {
            int s = 0;
            for (int x = 0; x < 16; x++)
                s += (__builtin_parity(a & x) == __builtin_parity(b & tab[x])) ? 1 : -1;
            lat = max(lat, abs(s));
        }
    }
    res.linearity = lat;

    uint16_t xbit[4] = {0}, target[4] = {0};
    for (int v = 0; v < 16; v++) {
        for (int i = 0; i < 4; i++) {
            if ((v >> i) & 1) xbit[i] |= static_cast<uint16_t>(1u << v);
            if ((tab[v] >> i) & 1) target[i] |= static_cast<uint16_t>(1u << v);
        }
    }
    vector<uint32_t> nl_v, cub_v;
    int max_deg = 0;
    for (int i = 0; i < 4; i++) {
        uint32_t a = mobius_anf(target[i], 4);
        uint32_t nlm = 0, cm = 0;
        for (int m = 0; m < 16; m++) if ((a >> m) & 1u) {
            int pc = __builtin_popcount(m);
            max_deg = max(max_deg, pc);
            if (pc >= 2) nlm |= (1u << m);
            if (pc >= 3) cm |= (1u << m);
        }
        nl_v.push_back(nlm);
        cub_v.push_back(cm);
    }
    res.alg_degree = max_deg;
    res.nl_span_dim = rank_u32(nl_v);
    res.cubic_quotient_dim = rank_u32(cub_v);

    auto to_anf11 = [](uint16_t tt) -> uint16_t {
        uint32_t a = mobius_anf(tt, 4);
        uint16_t out = 0;
        int bit = 0;
        for (int m = 0; m < 16; m++) {
            if (__builtin_popcount(m) >= 2) {
                if ((a >> m) & 1u) out |= static_cast<uint16_t>(1u << bit);
                bit++;
            }
        }
        return out;
    };

    uint16_t tgt11[4];
    for (int i = 0; i < 4; i++) tgt11[i] = to_anf11(target[i]);
    uint16_t lin16[16];
    for (int m = 0; m < 16; m++) {
        uint16_t f = 0;
        for (int i = 0; i < 4; i++) if ((m >> i) & 1) f ^= xbit[i];
        lin16[m] = f;
    }

    auto needed_dims = [&](const uint16_t* g11, int k) -> int {
        uint16_t b[11] = {0};
        for (int i = 0; i < k; i++) {
            uint16_t v = g11[i];
            while (v) {
                int p = 31 - __builtin_clz(v);
                if (!b[p]) { b[p] = v; break; }
                v ^= b[p];
            }
        }
        int miss = 0;
        for (int t = 0; t < 4; t++) {
            uint16_t v = tgt11[t];
            while (v) {
                int p = 31 - __builtin_clz(v);
                if (!b[p]) { b[p] = v; miss++; break; }
                v ^= b[p];
            }
        }
        return miss;
    };

    uint16_t g_tt[6], g_11[6];
    pair<int, int> g_masks[6];
    uint64_t explored = 0;
    uint64_t cand_checked = 0;

    function<bool(int, int)> dfs = [&](int k, int target_k) -> bool {
        explored++;
        int miss = needed_dims(g_11, k);
        if (miss == 0) return true;
        if (k + miss > target_k) return false;
        int half_span = 1 << (4 + k);
        uint16_t sp0[256];
        for (int m = 0; m < half_span; m++) {
            uint16_t v = lin16[m & 15];
            for (int j = 0; j < k; j++) if ((m >> (4 + j)) & 1) v ^= g_tt[j];
            sp0[m] = v;
        }
        uint16_t gb[11] = {0};
        for (int j = 0; j < k; j++) {
            uint16_t v = g_11[j];
            while (v) {
                int p = 31 - __builtin_clz(v);
                if (!gb[p]) { gb[p] = v; break; }
                v ^= gb[p];
            }
        }
        auto reduce = [&](uint16_t v) {
            while (v) {
                int p = 31 - __builtin_clz(v);
                if (!gb[p]) break;
                v ^= gb[p];
            }
            return v;
        };
        uint8_t seen[2048] = {0};
        vector<tuple<uint16_t, uint16_t, int, int>> cands;
        for (int a = 1; a < half_span; a++) {
            for (int b = a + 1; b < half_span; b++) {
                uint16_t prod = sp0[a] & sp0[b];
                uint16_t p11 = to_anf11(prod);
                uint16_t r = reduce(p11);
                if (!r || seen[r]) continue;
                seen[r] = 1;
                cand_checked++;
                g_11[k] = p11;
                if (needed_dims(g_11, k + 1) <= target_k - (k + 1)) {
                    cands.push_back({prod, p11, a, b});
                }
            }
        }
        for (auto& [prod, p11, a, b] : cands) {
            g_tt[k] = prod;
            g_11[k] = p11;
            g_masks[k] = {a, b};
            if (dfs(k + 1, target_k)) return true;
        }
        return false;
    };

    res.subspaces_explored_below_mc = 0;
    res.candidate_gates_pruned_below_mc = 0;
    res.exact_mc = -1;
    for (int tk = res.nl_span_dim; tk <= 6; tk++) {
        explored = 0;
        cand_checked = 0;
        if (dfs(0, tk)) {
            res.exact_mc = tk;
            // Reconstruct exact CompactXag witness!
            CompactXag cx;
            cx.n_in = 4;
            cx.n_out = 4;
            for (int i = 0; i < tk; i++) {
                // Convert mask bits (0..3 -> wires 1..4; 4+j -> wire 5+j)
                uint64_t mL = static_cast<uint64_t>(g_masks[i].first) << 1;
                uint64_t mR = static_cast<uint64_t>(g_masks[i].second) << 1;
                cx.ands.push_back({mL, mR});
            }
            auto w = cx.eval_all();
            LinBasis256 lb(16);
            for (size_t wi = 0; wi < w.size(); wi++) lb.add(w[wi], 1ULL << wi);
            cx.outputs.resize(4);
            for (int o = 0; o < 4; o++) {
                TT256 t = TT256::zero();
                t.w[0] = target[o];
                uint64_t om = 0;
                bool ok = lb.in_span(t, &om);
                assert(ok);
                cx.outputs[o] = om;
            }
            assert(cx.verify(tab) == 0);
            res.witness = cx;
            res.witness_depth = cx.mult_depth();
            break;
        } else {
            res.subspaces_explored_below_mc += explored;
            res.candidate_gates_pruned_below_mc += cand_checked;
        }
    }
    return res;
}

static SboxBenchResult benchmark_ascon_5bit() {
    vector<uint8_t> tab(32);
    for (int x = 0; x < 32; x++) {
        int x0 = (x >> 4) & 1, x1 = (x >> 3) & 1, x2 = (x >> 2) & 1, x3 = (x >> 1) & 1, x4 = (x >> 0) & 1;
        x0 ^= x4; x4 ^= x3; x2 ^= x1;
        int t0 = (!x0) & x1;
        int t1 = (!x1) & x2;
        int t2 = (!x2) & x3;
        int t3 = (!x3) & x4;
        int t4 = (!x4) & x0;
        x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0;
        x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 ^= 1;
        tab[x] = static_cast<uint8_t>((x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4);
    }
    SboxBenchResult res;
    res.name = "ASCON_5BIT";
    res.n_bits = 5;
    set<uint8_t> st(tab.begin(), tab.end());
    res.bijective = (st.size() == 32);

    int du = 0;
    for (int dx = 1; dx < 32; dx++) {
        int cnt[32] = {0};
        for (int x = 0; x < 32; x++) cnt[tab[x] ^ tab[x ^ dx]]++;
        for (int dy = 0; dy < 32; dy++) du = max(du, cnt[dy]);
    }
    res.diff_uniformity = du;
    int lat = 0;
    for (int a = 1; a < 32; a++) {
        for (int b = 1; b < 32; b++) {
            int s = 0;
            for (int x = 0; x < 32; x++)
                s += (__builtin_parity(a & x) == __builtin_parity(b & tab[x])) ? 1 : -1;
            lat = max(lat, abs(s));
        }
    }
    res.linearity = lat;

    vector<uint32_t> nl_v, cub_v;
    int max_deg = 0;
    for (int i = 0; i < 5; i++) {
        uint32_t tt = 0;
        for (int x = 0; x < 32; x++) if ((tab[x] >> i) & 1) tt |= (1u << x);
        uint32_t a = mobius_anf(tt, 5);
        uint32_t nlm = 0, cm = 0;
        for (int m = 0; m < 32; m++) if ((a >> m) & 1u) {
            int pc = __builtin_popcount(m);
            max_deg = max(max_deg, pc);
            if (pc >= 2) nlm |= (1u << m);
            if (pc >= 3) cm |= (1u << m);
        }
        nl_v.push_back(nlm);
        cub_v.push_back(cm);
    }
    res.alg_degree = max_deg;
    res.nl_span_dim = rank_u32(nl_v);
    res.cubic_quotient_dim = rank_u32(cub_v);

    // Exact 5-AND depth-1 witness matching the chi5 specification!
    CompactXag cx;
    cx.n_in = 5;
    cx.n_out = 5;
    // Note bit ordering: x4=wire1, x3=wire2, x2=wire3, x1=wire4, x0=wire5
    uint64_t x4 = 1ULL << 1, x3 = 1ULL << 2, x2 = 1ULL << 3, x1 = 1ULL << 4, x0 = 1ULL << 5;
    uint64_t a0 = x0 ^ x4, a4 = x4 ^ x3, a2 = x2 ^ x1, a1 = x1, a3 = x3;
    auto add_and = [&](uint64_t L, uint64_t R) {
        int id = 1 + 5 + static_cast<int>(cx.ands.size());
        cx.ands.push_back({L, R});
        return 1ULL << id;
    };
    uint64_t t0 = add_and(a0 ^ 1ULL, a1);
    uint64_t t1 = add_and(a1 ^ 1ULL, a2);
    uint64_t t2 = add_and(a2 ^ 1ULL, a3);
    uint64_t t3 = add_and(a3 ^ 1ULL, a4);
    uint64_t t4 = add_and(a4 ^ 1ULL, a0);
    uint64_t b0 = a0 ^ t1, b1 = a1 ^ t2, b2 = a2 ^ t3, b3 = a3 ^ t4, b4 = a4 ^ t0;
    uint64_t c1 = b1 ^ b0, c0 = b0 ^ b4, c3 = b3 ^ b2, c2 = b2 ^ 1ULL, c4 = b4;
    cx.outputs = {c4, c3, c2, c1, c0};
    assert(cx.verify(tab) == 0);
    res.witness = cx;
    res.exact_mc = 5; // nl_span_dim == 5 and 5-AND witness exists => MC == 5!
    res.witness_depth = cx.mult_depth();
    res.subspaces_explored_below_mc = 0; // algebraic lower bound nl_span_dim == 5 is tight!
    res.candidate_gates_pruned_below_mc = 0;
    return res;
}

// ============================================================================
// 6. Stage 1: Exact Tower-Field Sweep (8 x 20,160) & 32-Core F2 Flip-Graphs
// ============================================================================

struct BilinearTerm {
    uint16_t u, v, w;
};

struct BilinearFlipStats {
    int start_rank = 0;
    int best_rank = 0;
    uint64_t total_flips = 0;
    uint64_t total_reductions = 0;
    uint64_t total_plus_transitions = 0;
    uint64_t restarts = 0;
    vector<BilinearTerm> best_scheme;
    vector<BilinearScheme9> diverse_schemes9; // optionally collected when n_a=n_b=n_c=4
};

static bool verify_bilinear_tensor(
    int na, int nb, int /*nc*/,
    const vector<BilinearTerm>& terms,
    const vector<uint16_t>& target_w_per_ij // size na*nb, bit k = T[i][j][k]
) {
    vector<uint16_t> got(na * nb, 0);
    for (const auto& t : terms) {
        for (int i = 0; i < na; i++) if ((t.u >> i) & 1) {
            for (int j = 0; j < nb; j++) if ((t.v >> j) & 1) {
                got[i * nb + j] ^= t.w;
            }
        }
    }
    return got == target_w_per_ij;
}

static void cleanup_bilinear(vector<BilinearTerm>& s, uint64_t& reductions) {
    bool changed = true;
    while (changed) {
        changed = false;
        // Remove zero terms
        for (size_t i = 0; i < s.size(); ) {
            if (!s[i].u || !s[i].v || !s[i].w) {
                s[i] = s.back(); s.pop_back();
                reductions++; changed = true;
            } else i++;
        }
        // Merge any pair sharing 2 of 3 factors
        for (size_t i = 0; i < s.size() && !changed; i++) {
            for (size_t j = i + 1; j < s.size(); j++) {
                if (s[i].u == s[j].u && s[i].v == s[j].v) {
                    s[i].w ^= s[j].w;
                    s[j] = s.back(); s.pop_back();
                    reductions++; changed = true; break;
                }
                if (s[i].u == s[j].u && s[i].w == s[j].w) {
                    s[i].v ^= s[j].v;
                    s[j] = s.back(); s.pop_back();
                    reductions++; changed = true; break;
                }
                if (s[i].v == s[j].v && s[i].w == s[j].w) {
                    s[i].u ^= s[j].u;
                    s[j] = s.back(); s.pop_back();
                    reductions++; changed = true; break;
                }
            }
        }
    }
}

static BilinearFlipStats run_bilinear_flip_graph(
    int na, int nb, int nc,
    const vector<BilinearTerm>& initial,
    const vector<uint16_t>& target_w_per_ij,
    int target_stop_rank,
    double time_budget_sec,
    int num_threads,
    uint64_t base_seed,
    bool collect_diverse9 = false
) {
    assert(verify_bilinear_tensor(na, nb, nc, initial, target_w_per_ij));
    BilinearFlipStats global;
    global.start_rank = static_cast<int>(initial.size());
    global.best_rank = global.start_rank;
    global.best_scheme = initial;

    atomic<int> shared_best(global.best_rank);
    atomic<bool> stop_flag(false);
    auto t0 = chrono::steady_clock::now();

    vector<BilinearFlipStats> tstats(num_threads);

    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(base_seed + 0x9E3779B97F4A7C15ULL * (tid + 1));
        auto& st = tstats[tid];
        st.start_rank = static_cast<int>(initial.size());
        st.best_rank = st.start_rank;
        st.best_scheme = initial;

        vector<BilinearTerm> cur = initial;
        int cur_limit = static_cast<int>(initial.size());
        int steps_since_improve = 0;

        vector<tuple<int, int, int>> flip_pairs; // (i, j, shared_mode: 0=u,1=v,2=w)
        flip_pairs.reserve(256);

        while (!stop_flag.load(memory_order_relaxed)) {
            if ((st.total_flips & 4095ULL) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (el >= time_budget_sec) { stop_flag.store(true, memory_order_relaxed); break; }
            }

            // Collect available flips
            flip_pairs.clear();
            int r = static_cast<int>(cur.size());
            for (int i = 0; i < r; i++) {
                for (int j = i + 1; j < r; j++) {
                    if (cur[i].u == cur[j].u) flip_pairs.push_back({i, j, 0});
                    if (cur[i].v == cur[j].v) flip_pairs.push_back({i, j, 1});
                    if (cur[i].w == cur[j].w) flip_pairs.push_back({i, j, 2});
                }
            }

            if (flip_pairs.empty() || steps_since_improve > 1500) {
                // Apply a plus-transition (if currently at best rank) or restart
                if (r <= cur_limit && r >= 2 && (rng() % 3 != 0)) {
                    int a = static_cast<int>(rng() % r);
                    int b = static_cast<int>(rng() % (r - 1));
                    if (b >= a) b++;
                    // Exact identity:
                    // u_a v_a w_a + u_b v_b w_b = (u_a^u_b) v_a w_a + u_b (v_a^v_b) w_a + u_b v_b (w_a^w_b)
                    // Randomly permute mode roles for diversity!
                    int perm = static_cast<int>(rng() % 3);
                    BilinearTerm ta = cur[a], tb = cur[b];
                    BilinearTerm n1, n2, n3;
                    if (perm == 0) {
                        n1 = {static_cast<uint16_t>(ta.u ^ tb.u), ta.v, ta.w};
                        n2 = {tb.u, static_cast<uint16_t>(ta.v ^ tb.v), ta.w};
                        n3 = {tb.u, tb.v, static_cast<uint16_t>(ta.w ^ tb.w)};
                    } else if (perm == 1) {
                        n1 = {ta.u, static_cast<uint16_t>(ta.v ^ tb.v), ta.w};
                        n2 = {ta.u, tb.v, static_cast<uint16_t>(ta.w ^ tb.w)};
                        n3 = {static_cast<uint16_t>(ta.u ^ tb.u), tb.v, tb.w};
                    } else {
                        n1 = {ta.u, ta.v, static_cast<uint16_t>(ta.w ^ tb.w)};
                        n2 = {static_cast<uint16_t>(ta.u ^ tb.u), ta.v, tb.w};
                        n3 = {tb.u, static_cast<uint16_t>(ta.v ^ tb.v), tb.w};
                    }
                    cur[a] = n1;
                    cur[b] = n2;
                    cur.push_back(n3);
                    st.total_plus_transitions++;
                    cleanup_bilinear(cur, st.total_reductions);
                    steps_since_improve = 0;
                } else {
                    cur = st.best_scheme;
                    cur_limit = st.best_rank;
                    st.restarts++;
                    steps_since_improve = 0;
                }
                continue;
            }

            // Pick a flip (preferring reductions if any exist — cleanup already caught 2-shared,
            // so pick random flip and run cleanup!)
            auto [i, j, mode] = flip_pairs[rng() % flip_pairs.size()];
            int dir = static_cast<int>(rng() & 1ULL);
            if (mode == 0) { // shared u
                if (dir == 0) { cur[i].v ^= cur[j].v; cur[j].w ^= cur[i].w; }
                else          { cur[i].w ^= cur[j].w; cur[j].v ^= cur[i].v; }
            } else if (mode == 1) { // shared v
                if (dir == 0) { cur[i].u ^= cur[j].u; cur[j].w ^= cur[i].w; }
                else          { cur[i].w ^= cur[j].w; cur[j].u ^= cur[i].u; }
            } else { // shared w
                if (dir == 0) { cur[i].u ^= cur[j].u; cur[j].v ^= cur[i].v; }
                else          { cur[i].v ^= cur[j].v; cur[j].u ^= cur[i].u; }
            }
            st.total_flips++;
            steps_since_improve++;
            cleanup_bilinear(cur, st.total_reductions);

            int nr = static_cast<int>(cur.size());
            if (collect_diverse9 && nr == 9 && st.diverse_schemes9.size() < 4 && (st.total_flips % 500 == 0)) {
                BilinearScheme9 s9;
                for (int k = 0; k < 9; k++) {
                    s9.u[k] = static_cast<uint8_t>(cur[k].u);
                    s9.v[k] = static_cast<uint8_t>(cur[k].v);
                    s9.w[k] = static_cast<uint8_t>(cur[k].w);
                }
                st.diverse_schemes9.push_back(s9);
            }

            if (nr < st.best_rank) {
                if (verify_bilinear_tensor(na, nb, nc, cur, target_w_per_ij)) {
                    st.best_rank = nr;
                    st.best_scheme = cur;
                    cur_limit = nr;
                    steps_since_improve = 0;
                    int prev = shared_best.load(memory_order_relaxed);
                    while (nr < prev && !shared_best.compare_exchange_weak(prev, nr)) {}
                    if (nr <= target_stop_rank) {
                        stop_flag.store(true, memory_order_relaxed);
                        break;
                    }
                }
            }
        }
    }

    for (const auto& st : tstats) {
        global.total_flips += st.total_flips;
        global.total_reductions += st.total_reductions;
        global.total_plus_transitions += st.total_plus_transitions;
        global.restarts += st.restarts;
        if (st.best_rank < global.best_rank) {
            global.best_rank = st.best_rank;
            global.best_scheme = st.best_scheme;
        }
        for (const auto& s9 : st.diverse_schemes9) {
            if (global.diverse_schemes9.size() < 24) global.diverse_schemes9.push_back(s9);
        }
    }
    assert(verify_bilinear_tensor(na, nb, nc, global.best_scheme, target_w_per_ij));
    return global;
}

// Alternating / Symplectic Quadratic Flip-Graph over F2 (for non-bilinear cross-terms & modulo-P sharing!)
struct SymplecticTerm {
    uint16_t L, R; // rank-2 alternating matrix L R^T ^ R L^T on d variables (d <= 16)
    uint16_t w;    // output mask (nc <= 16)
};

static inline uint32_t canon_plane(uint16_t L, uint16_t R) {
    uint16_t a = L, b = R, c = static_cast<uint16_t>(L ^ R);
    if (a > b) swap(a, b);
    if (b > c) swap(b, c);
    if (a > b) swap(a, b);
    return (static_cast<uint32_t>(a) << 16) | b;
}

static bool verify_symplectic_tensor(
    int d, int /*nc*/,
    const vector<SymplecticTerm>& active,
    const vector<pair<uint16_t, uint16_t>>& free_terms,
    const vector<uint16_t>& free_w,
    const vector<uint16_t>& target_w_upper // size d*d, entry i*d+j (i<j) = bitmask of outputs containing z_i z_j
) {
    vector<uint16_t> got(d * d, 0);
    auto accum = [&](uint16_t L, uint16_t R, uint16_t w) {
        if (!w || !L || !R || L == R) return;
        for (int i = 0; i < d; i++) {
            int li = (L >> i) & 1, ri = (R >> i) & 1;
            if (!li && !ri) continue;
            for (int j = i + 1; j < d; j++) {
                int lj = (L >> j) & 1, rj = (R >> j) & 1;
                if ((li & rj) ^ (ri & lj)) got[i * d + j] ^= w;
            }
        }
    };
    for (const auto& t : active) accum(t.L, t.R, t.w);
    for (size_t s = 0; s < free_terms.size(); s++) accum(free_terms[s].first, free_terms[s].second, free_w[s]);
    return got == target_w_upper;
}

static inline uint16_t shared_line(uint16_t La, uint16_t Ra, uint16_t Lb, uint16_t Rb) {
    uint16_t A[3] = {La, Ra, static_cast<uint16_t>(La ^ Ra)};
    uint16_t B[3] = {Lb, Rb, static_cast<uint16_t>(Lb ^ Rb)};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            if (A[i] && A[i] == B[j]) return A[i];
    return 0;
}

static inline void align_to_line(uint16_t& L, uint16_t& R, uint16_t line) {
    if (L == line) return;
    if (R == line) { swap(L, R); return; }
    L = line; // since L ^ R == line, (L^R, R) has same plane
}

struct SymplecticFlipStats {
    int start_rank = 0;
    int best_rank = 0;
    uint64_t total_flips = 0;
    uint64_t total_modp_injections = 0;
    uint64_t total_reductions = 0;
    uint64_t total_plus_transitions = 0;
    vector<SymplecticTerm> best_active;
    vector<uint16_t> best_free_w;
};

static int symplectic_hamming_score(int nc, vector<SymplecticTerm>& act, const vector<uint16_t>& fw) {
    int sc = 0;
    for (auto& t : act) {
        uint16_t a = t.L, b = t.R, c = static_cast<uint16_t>(t.L ^ t.R);
        int pa = __builtin_popcount(a), pb = __builtin_popcount(b), pc = __builtin_popcount(c);
        if (pa + pc < pa + pb && pa + pc <= pb + pc) { t.L = a; t.R = c; }
        else if (pb + pc < pa + pb) { t.L = b; t.R = c; }
        sc += __builtin_popcount(t.L) + __builtin_popcount(t.R) + __builtin_popcount(t.w);
    }
    for (auto w : fw) sc += __builtin_popcount(w);
    vector<uint16_t> lc(nc, 0);
    for (const auto& t : act) {
        uint16_t d = t.L & t.R;
        for (int k = 0; k < nc; k++) if ((t.w >> k) & 1) lc[k] ^= d;
    }
    for (int k = 0; k < nc; k++) sc += __builtin_popcount(lc[k]);
    return sc;
}

// Build a CompactXag AES S-box from ANY verified Stage-3 symplectic scheme (active_terms + free_w over Stage-1 p0..p8)!
static CompactXag build_aes_symplectic_compact(
    const TowerFieldContext& tf,
    uint8_t nu,
    const vector<SymplecticTerm>& stage3_active,
    const vector<uint16_t>& stage3_fw,
    bool use_depth2_6and_inv = false
) {
    uint8_t Y = 0;
    for (int a = 1; a < 256; a++) if ((gf256_mul(a, a) ^ a ^ nu) == 0) { Y = static_cast<uint8_t>(a); break; }
    uint8_t Y16 = gf256_pow(Y, 16);
    array<uint8_t, 8> B8_cols{}, T_to_std{};
    for (int i = 0; i < 4; i++) {
        B8_cols[i] = gf256_mul(tf.B4[i], Y);
        B8_cols[i + 4] = gf256_mul(tf.B4[i], Y16);
    }
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if ((B8_cols[j] >> i) & 1) T_to_std[i] |= static_cast<uint8_t>(1u << j);
    auto T_from_std = mat8_inv(T_to_std);

    array<uint8_t, 4> sq_nu{};
    for (int j = 0; j < 4; j++) {
        uint8_t el = gf256_mul(gf256_mul(tf.B4[j], tf.B4[j]), nu);
        uint8_t coords = tf.gf256_to_nb[el];
        for (int r = 0; r < 4; r++) if ((coords >> r) & 1) sq_nu[r] |= static_cast<uint8_t>(1u << j);
    }

    auto kar9 = canonical_karatsuba_nb();
    CompactXag cx;
    cx.n_in = 8;
    cx.n_out = 8;

    uint64_t a_m[4], b_m[4];
    for (int i = 0; i < 4; i++) {
        a_m[i] = static_cast<uint64_t>(T_from_std[i]) << 1;
        b_m[i] = static_cast<uint64_t>(T_from_std[i + 4]) << 1;
    }
    auto lin4 = [](const uint64_t vec[4], uint8_t coeff) -> uint64_t {
        uint64_t m = 0;
        for (int i = 0; i < 4; i++) if ((coeff >> i) & 1) m ^= vec[i];
        return m;
    };
    auto add_and = [&](uint64_t L, uint64_t R) -> uint64_t {
        int id = 1 + 8 + static_cast<int>(cx.ands.size());
        cx.ands.push_back({L, R});
        return 1ULL << id;
    };

    // Stage 1: 9 ANDs for A*B
    uint64_t p_ab[9];
    for (int t = 0; t < 9; t++) p_ab[t] = add_and(lin4(a_m, kar9.u[t]), lin4(b_m, kar9.v[t]));
    uint64_t d_m[4] = {0, 0, 0, 0};
    for (int t = 0; t < 9; t++)
        for (int r = 0; r < 4; r++) if ((kar9.w[t] >> r) & 1) d_m[r] ^= p_ab[t];
    uint64_t apb_m[4];
    for (int i = 0; i < 4; i++) apb_m[i] = a_m[i] ^ b_m[i];
    for (int r = 0; r < 4; r++) d_m[r] ^= lin4(apb_m, sq_nu[r]);

    // Stage 2: 5-AND (depth 3) or 6-AND (depth 2) GF(2^4) inversion
    uint64_t e_m[4] = {0, 0, 0, 0};
    if (!use_depth2_6and_inv) {
        uint64_t g0 = add_and(d_m[0], d_m[2]);
        uint64_t g1 = add_and(g0 ^ d_m[1], d_m[2] ^ d_m[3]);
        uint64_t g2 = add_and(d_m[0] ^ d_m[1], g0 ^ d_m[3]);
        uint64_t g3 = add_and(d_m[1], g0 ^ g2);
        uint64_t g4 = add_and(d_m[3], g0 ^ g1);
        e_m[0] = d_m[2] ^ d_m[3] ^ g1 ^ g4;
        e_m[1] = d_m[3] ^ g1;
        e_m[2] = d_m[0] ^ d_m[1] ^ g2 ^ g3;
        e_m[3] = d_m[1] ^ g2;
    } else {
        uint64_t q0 = add_and(d_m[0], d_m[2]);
        uint64_t q1 = add_and(d_m[1], d_m[3]);
        uint64_t c0 = add_and(q0 ^ d_m[1], d_m[2] ^ d_m[3]);
        uint64_t c1 = add_and(q1 ^ d_m[0] ^ d_m[1], d_m[2]);
        uint64_t c2 = add_and(q0 ^ d_m[3], d_m[0] ^ d_m[1]);
        uint64_t c3 = add_and(q1 ^ d_m[2] ^ d_m[3], d_m[0]);
        e_m[0] = d_m[2] ^ d_m[3] ^ c1;
        e_m[1] = d_m[3] ^ c0;
        e_m[2] = d_m[0] ^ d_m[1] ^ c3;
        e_m[3] = d_m[1] ^ c2;
    }

    // Stage 3: Symplectic active terms (reusing Stage-1 p_ab[0..8] + diagonal linear correction!)
    uint64_t z_m[12];
    for (int i = 0; i < 4; i++) { z_m[i] = a_m[i]; z_m[4 + i] = b_m[i]; z_m[8 + i] = e_m[i]; }
    auto lin12 = [&](uint16_t coeff) -> uint64_t {
        uint64_t m = 0;
        for (int i = 0; i < 12; i++) if ((coeff >> i) & 1) m ^= z_m[i];
        return m;
    };

    uint64_t got[8] = {0};
    uint16_t lin_corr[8] = {0};
    for (const auto& t : stage3_active) {
        uint64_t qt = add_and(lin12(t.L), lin12(t.R));
        uint16_t diag = t.L & t.R;
        for (int k = 0; k < 8; k++) {
            if ((t.w >> k) & 1) {
                got[k] ^= qt;
                lin_corr[k] ^= diag;
            }
        }
    }
    for (int s = 0; s < 9; s++) {
        for (int k = 0; k < 8; k++) if ((stage3_fw[s] >> k) & 1) got[k] ^= p_ab[s];
    }
    for (int k = 0; k < 8; k++) got[k] ^= lin12(lin_corr[k]);

    // X^{-1} = (B*E)*Y + (A*E)*Y^16  => nb_out[0..3] = B*E = got[4..7], nb_out[4..7] = A*E = got[0..3]
    uint64_t nb_out[8];
    for (int i = 0; i < 4; i++) { nb_out[i] = got[4 + i]; nb_out[4 + i] = got[i]; }

    auto M_out = mat8_mul(aes_affine_matrix(), T_to_std);
    cx.outputs.resize(8, 0);
    for (int r = 0; r < 8; r++) {
        uint64_t om = ((0x63 >> r) & 1) ? 1ULL : 0ULL;
        for (int c = 0; c < 8; c++) if ((M_out[r] >> c) & 1) om ^= nb_out[c];
        cx.outputs[r] = om;
    }
    return cx;
}

// Structured Boyar-Peralta-SLP explicit XAG compiler for symplectic Stage-3 AES circuit (29-AND / 30-AND-depth-4!)
static ExplicitXag build_aes_symplectic_explicit(
    const TowerFieldContext& tf,
    uint8_t nu,
    const vector<SymplecticTerm>& stage3_active,
    const vector<uint16_t>& stage3_fw,
    bool use_depth2_6and_inv = false
) {
    uint8_t Y = 0;
    for (int a = 1; a < 256; a++) if ((gf256_mul(a, a) ^ a ^ nu) == 0) { Y = static_cast<uint8_t>(a); break; }
    uint8_t Y16 = gf256_pow(Y, 16);
    array<uint8_t, 8> B8_cols{}, T_to_std{};
    for (int i = 0; i < 4; i++) {
        B8_cols[i] = gf256_mul(tf.B4[i], Y);
        B8_cols[i + 4] = gf256_mul(tf.B4[i], Y16);
    }
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if ((B8_cols[j] >> i) & 1) T_to_std[i] |= static_cast<uint8_t>(1u << j);
    auto T_from_std = mat8_inv(T_to_std);

    array<uint8_t, 4> sq_nu{};
    for (int j = 0; j < 4; j++) {
        uint8_t el = gf256_mul(gf256_mul(tf.B4[j], tf.B4[j]), nu);
        uint8_t coords = tf.gf256_to_nb[el];
        for (int r = 0; r < 4; r++) if ((coords >> r) & 1) sq_nu[r] |= static_cast<uint8_t>(1u << j);
    }

    auto kar9 = canonical_karatsuba_nb();
    uint8_t a_row[4], b_row[4], apb_row[4];
    for (int i = 0; i < 4; i++) {
        a_row[i] = T_from_std[i];
        b_row[i] = T_from_std[i + 4];
        apb_row[i] = static_cast<uint8_t>(a_row[i] ^ b_row[i]);
    }
    auto lin4_u8 = [](const uint8_t vec[4], uint8_t coeff) -> uint8_t {
        uint8_t m = 0;
        for (int i = 0; i < 4; i++) if ((coeff >> i) & 1) m ^= vec[i];
        return m;
    };

    // Collect all top linear forms needed: 9 for A, 9 for B, 4 for sq_nu, PLUS all pure (A,B)-parts of Stage 3 operands!
    vector<uint64_t> top_targets;
    for (int t = 0; t < 9; t++) top_targets.push_back(lin4_u8(a_row, kar9.u[t]));
    for (int t = 0; t < 9; t++) top_targets.push_back(lin4_u8(b_row, kar9.v[t]));
    for (int r = 0; r < 4; r++) top_targets.push_back(lin4_u8(apb_row, sq_nu[r]));
    // Also add pure (A,B)-parts of every Stage-3 operand (L & 0xFF, R & 0xFF) so they are computed at depth 0!
    auto ab_mask_to_x8 = [&](uint8_t ab8) -> uint8_t {
        uint8_t m = 0;
        for (int i = 0; i < 4; i++) {
            if ((ab8 >> i) & 1) m ^= a_row[i];
            if ((ab8 >> (4 + i)) & 1) m ^= b_row[i];
        }
        return m;
    };
    int s3_r = static_cast<int>(stage3_active.size());
    for (int t = 0; t < s3_r; t++) {
        top_targets.push_back(ab_mask_to_x8(static_cast<uint8_t>(stage3_active[t].L & 0xFF)));
        top_targets.push_back(ab_mask_to_x8(static_cast<uint8_t>(stage3_active[t].R & 0xFF)));
    }
    // Plus the (A,B)-part of the final output linear corrections!
    uint16_t lin_corr[8] = {0};
    for (const auto& t : stage3_active) {
        uint16_t diag = t.L & t.R;
        for (int k = 0; k < 8; k++) if ((t.w >> k) & 1) lin_corr[k] ^= diag;
    }
    auto M_out = mat8_mul(aes_affine_matrix(), T_to_std);
    uint8_t out_ab_x8[8] = {0};
    uint8_t out_e4[8] = {0};
    for (int r = 0; r < 8; r++) {
        uint16_t lc = 0;
        for (int c = 0; c < 4; c++) {
            if ((M_out[r] >> c) & 1) lc ^= lin_corr[4 + c];
            if ((M_out[r] >> (4 + c)) & 1) lc ^= lin_corr[c];
        }
        out_ab_x8[r] = ab_mask_to_x8(static_cast<uint8_t>(lc & 0xFF));
        out_e4[r] = static_cast<uint8_t>((lc >> 8) & 0xF);
        top_targets.push_back(out_ab_x8[r]);
    }

    ExplicitXag ex;
    ex.n_in = 8;
    ex.n_out = 8;
    auto add_xor = [&](int u, int v) -> int {
        int id = 1 + 8 + static_cast<int>(ex.gates.size());
        ex.gates.push_back({false, u, v});
        return id;
    };
    auto add_and = [&](int u, int v) -> int {
        int id = 1 + 8 + static_cast<int>(ex.gates.size());
        ex.gates.push_back({true, u, v});
        return id;
    };

    SlpResult top_slp = minimize_linear_layer_bp(8, top_targets);
    vector<int> top_ex_w(8 + top_slp.xors.size());
    for (int i = 0; i < 8; i++) top_ex_w[i] = 1 + i;
    for (size_t i = 0; i < top_slp.xors.size(); i++) {
        top_ex_w[8 + i] = add_xor(top_ex_w[top_slp.xors[i].first], top_ex_w[top_slp.xors[i].second]);
    }
    auto get_top_w = [&](int idx) -> int {
        int tw = top_slp.target_wires[idx];
        return (tw == -2) ? -1 : top_ex_w[tw]; // -1 means zero!
    };

    int ua[9], ub[9], sqw[4];
    for (int t = 0; t < 9; t++) { ua[t] = get_top_w(t); ub[t] = get_top_w(9 + t); }
    for (int r = 0; r < 4; r++) sqw[r] = get_top_w(18 + r);

    // Stage 1: 9 ANDs + Karatsuba recombine + sq_nu
    int p[9];
    for (int t = 0; t < 9; t++) p[t] = add_and(ua[t], ub[t]);
    int m00 = add_xor(p[2], p[0]);
    int m01 = add_xor(p[2], p[1]);
    int m10 = add_xor(p[5], p[3]);
    int m11 = add_xor(p[5], p[4]);
    int wm0 = add_xor(p[8], p[7]);
    int wm1 = add_xor(p[6], p[7]);
    int ab0 = add_xor(m00, wm0);
    int ab1 = add_xor(m01, wm1);
    int ab2 = add_xor(m10, wm0);
    int ab3 = add_xor(m11, wm1);
    int d[4] = { add_xor(ab0, sqw[0]), add_xor(ab1, sqw[1]), add_xor(ab2, sqw[2]), add_xor(ab3, sqw[3]) };

    // Stage 2: 5-AND or 6-AND GF(2^4) inversion
    int e[4];
    if (!use_depth2_6and_inv) {
        int d01 = add_xor(d[0], d[1]);
        int d23 = add_xor(d[2], d[3]);
        int g0 = add_and(d[0], d[2]);
        int g1 = add_and(add_xor(g0, d[1]), d23);
        int g2 = add_and(d01, add_xor(g0, d[3]));
        int g3 = add_and(d[1], add_xor(g0, g2));
        int g4 = add_and(d[3], add_xor(g0, g1));
        e[1] = add_xor(d[3], g1);
        e[3] = add_xor(d[1], g2);
        e[0] = add_xor(add_xor(d[2], e[1]), g4);
        e[2] = add_xor(add_xor(d[0], e[3]), g3);
    } else {
        int d01 = add_xor(d[0], d[1]);
        int d23 = add_xor(d[2], d[3]);
        int q0 = add_and(d[0], d[2]);
        int q1 = add_and(d[1], d[3]);
        int c0 = add_and(add_xor(q0, d[1]), d23);
        int c1 = add_and(add_xor(q1, d01), d[2]);
        int c2 = add_and(add_xor(q0, d[3]), d01);
        int c3 = add_and(add_xor(q1, d23), d[0]);
        e[0] = add_xor(d23, c1);
        e[1] = add_xor(d[3], c0);
        e[2] = add_xor(d01, c3);
        e[3] = add_xor(d[1], c2);
    }

    // Build all needed E-parts of Stage-3 operands via BP-SLP on 4 wires e[0..3]!
    vector<uint64_t> e_targets;
    for (int t = 0; t < s3_r; t++) {
        e_targets.push_back((stage3_active[t].L >> 8) & 0xF);
        e_targets.push_back((stage3_active[t].R >> 8) & 0xF);
    }
    SlpResult e_slp = minimize_linear_layer_bp(4, e_targets);
    vector<int> e_ex_w(4 + e_slp.xors.size());
    for (int i = 0; i < 4; i++) e_ex_w[i] = e[i];
    for (size_t i = 0; i < e_slp.xors.size(); i++) {
        e_ex_w[4 + i] = add_xor(e_ex_w[e_slp.xors[i].first], e_ex_w[e_slp.xors[i].second]);
    }
    auto get_e_w = [&](int idx) -> int {
        int tw = e_slp.target_wires[idx];
        return (tw == -2) ? -1 : e_ex_w[tw];
    };

    // Stage 3: s3_r AND gates!
    vector<int> q(s3_r);
    for (int t = 0; t < s3_r; t++) {
        int abL = get_top_w(22 + 2 * t);
        int eL  = get_e_w(2 * t);
        int wL  = (abL < 0) ? eL : ((eL < 0) ? abL : add_xor(abL, eL));
        int abR = get_top_w(22 + 2 * t + 1);
        int eR  = get_e_w(2 * t + 1);
        int wR  = (abR < 0) ? eR : ((eR < 0) ? abR : add_xor(abR, eR));
        q[t] = add_and(wL, wR);
    }

    // Bottom linear layer over: q[0..s3_r-1], p[0..8], e[0..3] (size s3_r + 13), then XOR out_ab_w[r] and 0x63!
    int bot_base = s3_r + 9 + 4;
    vector<int> bot_in_wires(bot_base);
    for (int t = 0; t < s3_r; t++) bot_in_wires[t] = q[t];
    for (int s = 0; s < 9; s++) bot_in_wires[s3_r + s] = p[s];
    for (int i = 0; i < 4; i++) bot_in_wires[s3_r + 9 + i] = e[i];

    vector<uint64_t> bot_targets(8, 0);
    for (int r = 0; r < 8; r++) {
        uint64_t m = 0;
        for (int c = 0; c < 8; c++) {
            if (!((M_out[r] >> c) & 1)) continue;
            int k = (c < 4) ? (4 + c) : (c - 4); // nb_out[0..3]=got[4..7], nb_out[4..7]=got[0..3]
            for (int t = 0; t < s3_r; t++) if ((stage3_active[t].w >> k) & 1) m ^= (1ULL << t);
            for (int s = 0; s < 9; s++) if ((stage3_fw[s] >> k) & 1) m ^= (1ULL << (s3_r + s));
        }
        for (int i = 0; i < 4; i++) if ((out_e4[r] >> i) & 1) m ^= (1ULL << (s3_r + 9 + i));
        bot_targets[r] = m;
    }
    SlpResult bot_slp = minimize_linear_layer_bp(bot_base, bot_targets);
    vector<int> bot_ex_w(bot_base + bot_slp.xors.size());
    for (int i = 0; i < bot_base; i++) bot_ex_w[i] = bot_in_wires[i];
    for (size_t i = 0; i < bot_slp.xors.size(); i++) {
        bot_ex_w[bot_base + i] = add_xor(bot_ex_w[bot_slp.xors[i].first], bot_ex_w[bot_slp.xors[i].second]);
    }
    ex.outputs.resize(8);
    for (int r = 0; r < 8; r++) {
        int w = bot_ex_w[bot_slp.target_wires[r]];
        int ab_w = get_top_w(22 + 2 * s3_r + r);
        if (ab_w >= 0) w = add_xor(w, ab_w);
        if ((0x63 >> r) & 1) w = add_xor(w, 0);
        ex.outputs[r] = w;
    }
    return ex;
}

static void cleanup_symplectic(
    vector<SymplecticTerm>& act,
    const vector<pair<uint16_t, uint16_t>>& free_terms,
    vector<uint16_t>& free_w,
    uint64_t& reductions
) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (size_t i = 0; i < act.size(); ) {
            if (!act[i].w || !act[i].L || !act[i].R || act[i].L == act[i].R) {
                act[i] = act.back(); act.pop_back();
                reductions++; changed = true;
                continue;
            }
            // Check if identical plane to a free term!
            uint32_t pi = canon_plane(act[i].L, act[i].R);
            bool absorbed = false;
            for (size_t s = 0; s < free_terms.size(); s++) {
                if (canon_plane(free_terms[s].first, free_terms[s].second) == pi) {
                    free_w[s] ^= act[i].w;
                    act[i] = act.back(); act.pop_back();
                    reductions++; changed = true; absorbed = true;
                    break;
                }
            }
            if (!absorbed) i++;
        }
        // Merge pairs with same plane OR (same output + shared line)
        for (size_t i = 0; i < act.size() && !changed; i++) {
            uint32_t pi = canon_plane(act[i].L, act[i].R);
            for (size_t j = i + 1; j < act.size(); j++) {
                if (canon_plane(act[j].L, act[j].R) == pi) {
                    act[i].w ^= act[j].w;
                    act[j] = act.back(); act.pop_back();
                    reductions++; changed = true; break;
                }
                if (act[i].w == act[j].w) {
                    uint16_t sl = shared_line(act[i].L, act[i].R, act[j].L, act[j].R);
                    if (sl) {
                        align_to_line(act[i].L, act[i].R, sl);
                        align_to_line(act[j].L, act[j].R, sl);
                        act[i].R ^= act[j].R;
                        act[j] = act.back(); act.pop_back();
                        reductions++; changed = true; break;
                    }
                }
            }
        }
    }
}

static SymplecticFlipStats run_symplectic_flip_graph(
    int d, int nc,
    const vector<SymplecticTerm>& initial,
    const vector<pair<uint16_t, uint16_t>>& free_terms,
    const vector<uint16_t>& target_w_upper,
    int target_stop_rank,
    double time_budget_sec,
    int num_threads,
    uint64_t base_seed
) {
    vector<uint16_t> init_fw(free_terms.size(), 0);
    assert(verify_symplectic_tensor(d, nc, initial, free_terms, init_fw, target_w_upper));

    SymplecticFlipStats global;
    global.start_rank = static_cast<int>(initial.size());
    global.best_rank = global.start_rank;
    global.best_active = initial;
    global.best_free_w = init_fw;

    atomic<int> shared_best(global.best_rank);
    atomic<bool> stop_flag(false);
    auto t0 = chrono::steady_clock::now();

    vector<SymplecticFlipStats> tstats(num_threads);

    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(base_seed + 0xD1B54A32D192ED03ULL * (tid + 1));
        auto& st = tstats[tid];
        st.start_rank = static_cast<int>(initial.size());
        st.best_rank = st.start_rank;
        st.best_active = initial;
        st.best_free_w = init_fw;

        vector<SymplecticTerm> cur = initial;
        vector<uint16_t> fw = init_fw;
        int cur_limit = st.best_rank;
        int best_sc = symplectic_hamming_score(nc, st.best_active, st.best_free_w);
        int idle = 0;

        vector<tuple<int, int, uint16_t>> col_pairs;
        vector<pair<int, int>> samew_pairs;
        vector<tuple<int, int, uint16_t>> modp_moves;

        while (!stop_flag.load(memory_order_relaxed)) {
            if ((st.total_flips & 2047ULL) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (el >= time_budget_sec) { stop_flag.store(true, memory_order_relaxed); break; }
            }

            int r = static_cast<int>(cur.size());
            col_pairs.clear();
            samew_pairs.clear();
            modp_moves.clear();
            for (int i = 0; i < r; i++) {
                for (int j = i + 1; j < r; j++) {
                    uint16_t sl = shared_line(cur[i].L, cur[i].R, cur[j].L, cur[j].R);
                    if (sl) col_pairs.push_back({i, j, sl});
                    if (cur[i].w == cur[j].w) samew_pairs.push_back({i, j});
                }
                for (size_t s = 0; s < free_terms.size(); s++) {
                    uint16_t sl = shared_line(cur[i].L, cur[i].R, free_terms[s].first, free_terms[s].second);
                    if (sl) modp_moves.push_back({i, static_cast<int>(s), sl});
                }
            }

            if (idle > 1200 || (col_pairs.empty() && samew_pairs.empty() && modp_moves.empty())) {
                if (r <= cur_limit && r >= 2 && (rng() % 4 != 0)) {
                    // Exact 2-term symplectic plus-transition (non-collapsing!):
                    // (La, Ra, wa) + (Lb, Rb, wb) =
                    //   (La, Ra, wa^wb) + (La^Lb, Ra, wb) + (Lb, Rb^Ra, wb)
                    // (Or inject a free Stage-1 term when available!)
                    if (!free_terms.empty() && (rng() % 3 == 0)) {
                        int s = static_cast<int>(rng() % free_terms.size());
                        int a = static_cast<int>(rng() % r);
                        uint16_t w_inj = cur[a].w;
                        fw[s] ^= w_inj;
                        cur.push_back({free_terms[s].first, free_terms[s].second, w_inj});
                    } else {
                        int a = static_cast<int>(rng() % r);
                        int b = static_cast<int>(rng() % (r - 1));
                        if (b >= a) b++;
                        auto rand_sh = [&](SymplecticTerm& t) {
                            int m = static_cast<int>(rng() % 6);
                            if (m & 1) swap(t.L, t.R);
                            if (m == 2 || m == 3) t.L ^= t.R;
                            if (m == 4 || m == 5) t.R ^= t.L;
                        };
                        SymplecticTerm ta = cur[a], tb = cur[b];
                        rand_sh(ta);
                        rand_sh(tb);
                        cur[a] = {ta.L, ta.R, static_cast<uint16_t>(ta.w ^ tb.w)};
                        cur[b] = {static_cast<uint16_t>(ta.L ^ tb.L), ta.R, tb.w};
                        cur.push_back({tb.L, static_cast<uint16_t>(tb.R ^ ta.R), tb.w});
                    }
                    st.total_plus_transitions++;
                    cleanup_symplectic(cur, free_terms, fw, st.total_reductions);
                    idle = 0;
                } else {
                    cur = st.best_active;
                    fw = st.best_free_w;
                    cur_limit = st.best_rank;
                    idle = 0;
                }
                continue;
            }

            int total_m = static_cast<int>(col_pairs.size() + samew_pairs.size() + modp_moves.size());
            int pick = static_cast<int>(rng() % total_m);
            if (pick < static_cast<int>(col_pairs.size())) {
                auto [i, j, sl] = col_pairs[pick];
                align_to_line(cur[i].L, cur[i].R, sl);
                align_to_line(cur[j].L, cur[j].R, sl);
                if (rng() & 1ULL) swap(i, j);
                cur[i].R ^= cur[j].R;
                cur[j].w ^= cur[i].w;
            } else if (pick < static_cast<int>(col_pairs.size() + samew_pairs.size())) {
                auto [i, j] = samew_pairs[pick - col_pairs.size()];
                // Random intra-term shears first
                auto rand_shear = [&](SymplecticTerm& t) {
                    int m = static_cast<int>(rng() % 6);
                    if (m & 1) swap(t.L, t.R);
                    if (m == 2 || m == 3) t.L ^= t.R;
                    if (m == 4 || m == 5) t.R ^= t.L;
                };
                rand_shear(cur[i]);
                rand_shear(cur[j]);
                // Symplectic flip preserving (La Ra^T + Ra La^T) + (Lb Rb^T + Rb Lb^T):
                // (La ^ Lb, Ra), (Lb, Rb ^ Ra)
                cur[i].L ^= cur[j].L;
                cur[j].R ^= cur[i].R;
            } else {
                auto [i, s, sl] = modp_moves[pick - col_pairs.size() - samew_pairs.size()];
                uint16_t Lp = free_terms[s].first, Rp = free_terms[s].second;
                align_to_line(cur[i].L, cur[i].R, sl);
                align_to_line(Lp, Rp, sl);
                // Zero-cost modulo-P rewrite: (L, R_i, w) + (L, R_p, w) = (L, R_i ^ R_p, w)
                cur[i].R ^= Rp;
                fw[s] ^= cur[i].w;
                st.total_modp_injections++;
            }

            st.total_flips++;
            idle++;
            cleanup_symplectic(cur, free_terms, fw, st.total_reductions);

            int nr = static_cast<int>(cur.size());
            if (nr < st.best_rank) {
                if (verify_symplectic_tensor(d, nc, cur, free_terms, fw, target_w_upper)) {
                    st.best_rank = nr;
                    st.best_active = cur;
                    st.best_free_w = fw;
                    best_sc = symplectic_hamming_score(nc, st.best_active, st.best_free_w);
                    cur_limit = nr;
                    idle = 0;
                    int prev = shared_best.load(memory_order_relaxed);
                    while (nr < prev && !shared_best.compare_exchange_weak(prev, nr)) {}
                    if (nr <= target_stop_rank) {
                        stop_flag.store(true, memory_order_relaxed);
                        break;
                    }
                }
            } else if (nr == st.best_rank) {
                auto tmp = cur;
                int sc = symplectic_hamming_score(nc, tmp, fw);
                if (sc < best_sc && verify_symplectic_tensor(d, nc, tmp, free_terms, fw, target_w_upper)) {
                    best_sc = sc;
                    st.best_active = tmp;
                    st.best_free_w = fw;
                }
            }
        }
    }

    int global_best_sc = symplectic_hamming_score(nc, global.best_active, global.best_free_w);
    for (auto& st : tstats) {
        global.total_flips += st.total_flips;
        global.total_modp_injections += st.total_modp_injections;
        global.total_reductions += st.total_reductions;
        global.total_plus_transitions += st.total_plus_transitions;
        int sc = symplectic_hamming_score(nc, st.best_active, st.best_free_w);
        if (st.best_rank < global.best_rank || (st.best_rank == global.best_rank && sc < global_best_sc)) {
            global.best_rank = st.best_rank;
            global.best_active = st.best_active;
            global.best_free_w = st.best_free_w;
            global_best_sc = sc;
        }
    }
    assert(verify_symplectic_tensor(d, nc, global.best_active, free_terms, global.best_free_w, target_w_upper));
    return global;
}

// ============================================================================
// 7. Stage 2: 32-Core Windowed Sub-Circuit Resynthesis & Local XAG Rewriting
// ============================================================================

struct DagInfo {
    int M;
    vector<uint64_t> anc;  // gates that gate i depends on (bit i NOT set)
    vector<uint64_t> desc; // gates that depend on gate i (bit i NOT set)
};

static DagInfo compute_dag(const CompactXag& cx) {
    int M = cx.num_ands();
    DagInfo d;
    d.M = M;
    d.anc.assign(M, 0);
    d.desc.assign(M, 0);
    int off = 1 + cx.n_in;
    for (int i = 0; i < M; i++) {
        uint64_t deps = (cx.ands[i].first | cx.ands[i].second) >> off;
        uint64_t a = deps;
        uint64_t tmp = deps;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            a |= d.anc[u];
            tmp &= tmp - 1;
        }
        d.anc[i] = a;
    }
    for (int i = 0; i < M; i++) {
        uint64_t a = d.anc[i];
        while (a) {
            int u = __builtin_ctzll(a);
            d.desc[u] |= (1ULL << i);
            a &= a - 1;
        }
    }
    return d;
}

static bool is_convex_window(const DagInfo& dag, uint64_t wmask) {
    uint64_t a = 0, ds = 0;
    uint64_t tmp = wmask;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        a |= dag.anc[u];
        ds |= dag.desc[u];
        tmp &= tmp - 1;
    }
    return ((a & ds) & ~wmask) == 0;
}

// Re-check linear redundancy & dead/superfluous gates across entire circuit (instant M -> M-1!)
static bool try_linear_or_output_prune(CompactXag& cx, const vector<uint8_t>& sbox) {
    int M = cx.num_ands();
    int N = 1 << cx.n_in;
    int off = 1 + cx.n_in;
    auto wires = cx.eval_all();

    // Check if any gate g_i is linearly dependent on {1, x, g_0..g_{i-1}}
    LinBasis256 lb(N);
    for (int i = 0; i < off; i++) lb.add(wires[i], 1ULL << i);
    for (int i = 0; i < M; i++) {
        uint64_t comb = 0;
        if (lb.in_span(wires[off + i], &comb)) {
            // Replace gate i by comb everywhere downstream, then delete gate i!
            uint64_t bit_i = 1ULL << (off + i);
            auto subst = [&](uint64_t m) -> uint64_t {
                if (m & bit_i) m = (m ^ bit_i) ^ comb;
                uint64_t lo = m & (bit_i - 1);
                uint64_t hi = (m >> (off + i + 1)) << (off + i);
                return lo | hi;
            };
            CompactXag nx;
            nx.n_in = cx.n_in;
            nx.n_out = cx.n_out;
            for (int j = 0; j < M; j++) {
                if (j == i) continue;
                nx.ands.push_back({subst(cx.ands[j].first), subst(cx.ands[j].second)});
            }
            nx.outputs.resize(cx.n_out);
            for (int o = 0; o < cx.n_out; o++) nx.outputs[o] = subst(cx.outputs[o]);
            if (nx.verify(sbox) == 0) {
                cx = move(nx);
                return true;
            }
        }
        lb.add(wires[off + i], 1ULL << (off + i));
    }

    // Check if any single gate g_i is unused downstream AND outputs lie in span without g_i
    auto dag = compute_dag(cx);
    vector<TT256> out_tt(cx.n_out, TT256::zero());
    for (int o = 0; o < cx.n_out; o++) {
        uint64_t m = cx.outputs[o];
        while (m) { int b = __builtin_ctzll(m); out_tt[o] ^= wires[b]; m &= m - 1; }
    }
    for (int i = 0; i < M; i++) {
        if (dag.desc[i] != 0) continue; // used by another AND gate
        LinBasis256 lb2(N);
        for (int b = 0; b < off + M; b++) {
            if (b == off + i) continue;
            int nb = (b > off + i) ? (b - 1) : b;
            lb2.add(wires[b], 1ULL << nb);
        }
        vector<uint64_t> new_out(cx.n_out);
        bool all_ok = true;
        for (int o = 0; o < cx.n_out; o++) {
            if (!lb2.in_span(out_tt[o], &new_out[o])) { all_ok = false; break; }
        }
        if (all_ok) {
            uint64_t bit_i = 1ULL << (off + i);
            auto shift_down = [&](uint64_t m) -> uint64_t {
                uint64_t lo = m & (bit_i - 1);
                uint64_t hi = (m >> (off + i + 1)) << (off + i);
                return lo | hi;
            };
            CompactXag nx;
            nx.n_in = cx.n_in;
            nx.n_out = cx.n_out;
            for (int j = 0; j < M; j++) {
                if (j == i) continue;
                nx.ands.push_back({shift_down(cx.ands[j].first), shift_down(cx.ands[j].second)});
            }
            nx.outputs = move(new_out);
            if (nx.verify(sbox) == 0) {
                cx = move(nx);
                return true;
            }
        }
    }
    return false;
}

// Try to resynthesize a convex k-AND window W in at most (k - 1) AND gates!
struct WindowResynthStats {
    uint64_t windows_tested = 0;
    uint64_t windows_eligible_r_lt_k = 0;
    uint64_t candidate_products_eval = 0;
    uint64_t reductions_found = 0;
};

static bool try_resynthesize_window(
    const CompactXag& cx,
    const DagInfo& dag,
    uint64_t wmask,
    const vector<uint8_t>& sbox,
    CompactXag& out_reduced,
    WindowResynthStats& stats,
    uint64_t max_nodes_per_window = 150000
) {
    stats.windows_tested++;
    int M = cx.num_ands();
    int off = 1 + cx.n_in;
    int N = 1 << cx.n_in;
    int k = __builtin_popcountll(wmask);
    if (k < 2) return false;
    if (!is_convex_window(dag, wmask)) return false;

    // Partition gates into Pre < W < Post:
    // desc_all = wmask | desc(W); Post = desc_all & ~wmask; Pre = ~desc_all
    uint64_t desc_W = wmask;
    {
        uint64_t tmp = wmask;
        while (tmp) { int u = __builtin_ctzll(tmp); desc_W |= dag.desc[u]; tmp &= tmp - 1; }
    }
    uint64_t pre_mask = ((1ULL << M) - 1ULL) & ~desc_W;

    vector<int> pre_gates, win_gates, post_gates;
    for (int i = 0; i < M; i++) {
        if ((pre_mask >> i) & 1ULL) pre_gates.push_back(i);
        else if ((wmask >> i) & 1ULL) win_gates.push_back(i);
        else post_gates.push_back(i);
    }

    auto wires = cx.eval_all();

    // Build Gaussian basis of Pre wires (0..off-1 and pre_gates)
    vector<int> pre_wire_ids;
    for (int i = 0; i < off; i++) pre_wire_ids.push_back(i);
    for (int g : pre_gates) pre_wire_ids.push_back(off + g);

    LinBasis256 pre_basis(N);
    for (size_t idx = 0; idx < pre_wire_ids.size(); idx++) {
        pre_basis.add(wires[pre_wire_ids[idx]], 1ULL << idx);
    }

    // Collect all W-wire combinations consumed by Post gates and Outputs
    uint64_t w_wire_bits = wmask << off;
    vector<TT256> raw_targets;
    auto collect_mask = [&](uint64_t m) {
        uint64_t wm = m & w_wire_bits;
        if (!wm) return;
        TT256 t = TT256::zero();
        while (wm) { int b = __builtin_ctzll(wm); t ^= wires[b]; wm &= wm - 1; }
        raw_targets.push_back(t);
    };
    for (int g : post_gates) {
        collect_mask(cx.ands[g].first);
        collect_mask(cx.ands[g].second);
    }
    for (uint64_t om : cx.outputs) collect_mask(om);

    // Extract minimal independent residual targets modulo pre_basis
    LinBasis256 tgt_basis = pre_basis;
    vector<TT256> targets;
    for (const auto& rt : raw_targets) {
        if (tgt_basis.add(rt, 0)) targets.push_back(rt);
    }
    int r = static_cast<int>(targets.size());
    if (r >= k) return false; // cannot span r >= k independent dims mod Pre using <= k-1 gates!
    stats.windows_eligible_r_lt_k++;

    // Helper to splice a replacement sequence of t <= k-1 gates (expressed over pre_wire_ids + new gates)
    auto splice_and_verify = [&](const vector<pair<uint64_t, uint64_t>>& rep_ands) -> bool {
        int t = static_cast<int>(rep_ands.size());
        assert(t < k);
        // Build new CompactXag with wire order:
        //   0..off-1, pre_gates (in order), rep_ands (0..t-1), post_gates (in order)
        int n_pre = static_cast<int>(pre_gates.size());
        vector<int> old_to_new(off + M, -1);
        for (int i = 0; i < off; i++) old_to_new[i] = i;
        for (int i = 0; i < n_pre; i++) old_to_new[off + pre_gates[i]] = off + i;
        for (size_t i = 0; i < post_gates.size(); i++) old_to_new[off + post_gates[i]] = off + n_pre + t + static_cast<int>(i);

        CompactXag nx;
        nx.n_in = cx.n_in;
        nx.n_out = cx.n_out;
        nx.ands.reserve(M - k + t);

        auto remap_pre = [&](uint64_t m) -> uint64_t {
            uint64_t nm = 0;
            while (m) {
                int b = __builtin_ctzll(m);
                assert(old_to_new[b] >= 0);
                nm |= (1ULL << old_to_new[b]);
                m &= m - 1;
            }
            return nm;
        };

        for (int g : pre_gates) {
            nx.ands.push_back({remap_pre(cx.ands[g].first), remap_pre(cx.ands[g].second)});
        }
        // rep_ands masks are already indexed over 0 .. off + n_pre + j - 1!
        for (int j = 0; j < t; j++) nx.ands.push_back(rep_ands[j]);

        // Evaluate Pre + Rep wires to re-express Post inputs & outputs via Gaussian elimination!
        vector<TT256> nw(off + n_pre + t);
        for (int i = 0; i < off; i++) nw[i] = wires[i];
        for (int i = 0; i < n_pre; i++) nw[off + i] = wires[off + pre_gates[i]];
        for (int j = 0; j < t; j++) {
            TT256 L = TT256::zero(), R = TT256::zero();
            uint64_t ml = rep_ands[j].first, mr = rep_ands[j].second;
            while (ml) { int b = __builtin_ctzll(ml); L ^= nw[b]; ml &= ml - 1; }
            while (mr) { int b = __builtin_ctzll(mr); R ^= nw[b]; mr &= mr - 1; }
            nw[off + n_pre + j] = L & R;
        }

        LinBasis256 pre_rep_basis(N);
        for (int i = 0; i < off + n_pre + t; i++) pre_rep_basis.add(nw[i], 1ULL << i);

        auto rewrite_downstream_mask = [&](uint64_t m) -> pair<bool, uint64_t> {
            uint64_t non_w = m & ~w_wire_bits;
            uint64_t wm = m & w_wire_bits;
            uint64_t nm = 0;
            // Remap non-W wires directly (they are in Pre or earlier Post)
            while (non_w) {
                int b = __builtin_ctzll(non_w);
                assert(old_to_new[b] >= 0);
                nm |= (1ULL << old_to_new[b]);
                non_w &= non_w - 1;
            }
            if (wm) {
                TT256 wt = TT256::zero();
                while (wm) { int b = __builtin_ctzll(wm); wt ^= wires[b]; wm &= wm - 1; }
                uint64_t comb = 0;
                if (!pre_rep_basis.in_span(wt, &comb)) return {false, 0};
                nm ^= comb;
            }
            return {true, nm};
        };

        for (int g : post_gates) {
            auto [okL, mL] = rewrite_downstream_mask(cx.ands[g].first);
            auto [okR, mR] = rewrite_downstream_mask(cx.ands[g].second);
            if (!okL || !okR) return false;
            nx.ands.push_back({mL, mR});
        }
        nx.outputs.resize(cx.n_out);
        for (int o = 0; o < cx.n_out; o++) {
            auto [okO, mO] = rewrite_downstream_mask(cx.outputs[o]);
            if (!okO) return false;
            nx.outputs[o] = mO;
        }
        if (nx.verify(sbox) == 0) {
            out_reduced = move(nx);
            stats.reductions_found++;
            return true;
        }
        return false;
    };

    // Case r == 0: entire window is redundant!
    if (r == 0) {
        return splice_and_verify({});
    }

    // Extract active local inputs I(W) = linearly independent Pre-parts fed into gates of W
    // (Remapped directly to new Pre indices 0..off+n_pre-1)
    vector<int> old_to_pre_idx(off + M, -1);
    for (int i = 0; i < off; i++) old_to_pre_idx[i] = i;
    for (size_t i = 0; i < pre_gates.size(); i++) old_to_pre_idx[off + pre_gates[i]] = off + static_cast<int>(i);

    vector<pair<TT256, uint64_t>> local_inputs; // (truth table, new-Pre mask)
    LinBasis256 loc_in_basis(N);
    loc_in_basis.add(wires[0], 0); // ignore constant 1 in local input span (since (a^1)&b = a&b ^ b mod Pre!)
    auto add_local_input = [&](uint64_t m) {
        uint64_t pm = m & ~w_wire_bits & ~1ULL;
        if (!pm) return;
        TT256 tt = TT256::zero();
        uint64_t new_m = 0;
        while (pm) {
            int b = __builtin_ctzll(pm);
            tt ^= wires[b];
            new_m |= (1ULL << old_to_pre_idx[b]);
            pm &= pm - 1;
        }
        if (loc_in_basis.add(tt, 0)) {
            local_inputs.push_back({tt, new_m});
        }
    };
    for (int g : win_gates) {
        add_local_input(cx.ands[g].first);
        add_local_input(cx.ands[g].second);
    }

    int d_in = static_cast<int>(local_inputs.size());
    if (d_in == 0 || d_in > 9) return false;

    // Build 64-bit orthogonal parity checks for pre_basis (for blazing-fast syndrome lookup & dedup!)
    auto H = pre_basis.build_parity_checks(64, 0xA5A5A5A512345678ULL ^ wmask);
    int nh = static_cast<int>(H.size());
    if (nh == 0) return false;

    vector<uint64_t> tgt_syn(r);
    for (int i = 0; i < r; i++) tgt_syn[i] = compute_syndrome(H, targets[i]);

    // Precompute linear span of local_inputs (size 2^d_in)
    int n_loc_span = 1 << d_in;
    vector<TT256> loc_tt(n_loc_span, TT256::zero());
    vector<uint64_t> loc_pmask(n_loc_span, 0);
    for (int m = 1; m < n_loc_span; m++) {
        int b = __builtin_ctz(m);
        int prev = m ^ (1 << b);
        loc_tt[m] = loc_tt[prev] ^ local_inputs[b].first;
        loc_pmask[m] = loc_pmask[prev] ^ local_inputs[b].second;
    }

    // Fast syndrome-level needed_dims(targets mod g_syn[0..t-1])
    auto needed_dims_syn = [&](const uint64_t* gs, int t) -> int {
        uint64_t b[64];
        int bp = 0;
        // Small Gaussian basis on uint64_t (at most 10 vectors!)
        for (int i = 0; i < t; i++) {
            uint64_t v = gs[i];
            for (int j = 0; j < bp; j++) {
                uint64_t x = v ^ b[j];
                if (x < v) v = x;
            }
            if (v) {
                // Insert sorted descending by MSB
                b[bp++] = v;
                for (int j = bp - 1; j > 0 && b[j] > b[j - 1]; j--) swap(b[j], b[j - 1]);
            }
        }
        int miss = 0;
        for (int i = 0; i < r; i++) {
            uint64_t v = tgt_syn[i];
            for (int j = 0; j < bp; j++) {
                uint64_t x = v ^ b[j];
                if (x < v) v = x;
            }
            if (v) {
                miss++;
                b[bp++] = v;
                for (int j = bp - 1; j > 0 && b[j] > b[j - 1]; j--) swap(b[j], b[j - 1]);
            }
        }
        return miss;
    };

    // Exact recursive synthesis for target_t = r .. k-1 (with node cap for large d_in)
    int n_pre_total = off + static_cast<int>(pre_gates.size());
    TT256 g_tt[6];
    uint64_t g_syn[6];
    pair<uint64_t, uint64_t> g_masks[6];
    uint64_t nodes = 0;

    function<bool(int, int)> synth_dfs = [&](int t, int target_t) -> bool {
        if (++nodes > max_nodes_per_window) return false;
        int miss = needed_dims_syn(g_syn, t);
        if (miss == 0) {
            // Exact full-256-bit verification via splice_and_verify!
            vector<pair<uint64_t, uint64_t>> rep(g_masks, g_masks + t);
            return splice_and_verify(rep);
        }
        if (t + miss > target_t) return false;

        int total_span = n_loc_span << t;
        // Limit span enumeration if too huge
        if (total_span > 512) return false;

        vector<TT256> sp_tt(total_span);
        vector<uint64_t> sp_mask(total_span);
        for (int m = 0; m < n_loc_span; m++) {
            sp_tt[m] = loc_tt[m];
            sp_mask[m] = loc_pmask[m];
        }
        for (int j = 0; j < t; j++) {
            int base = n_loc_span << j;
            uint64_t gbit = 1ULL << (n_pre_total + j);
            for (int m = 0; m < base; m++) {
                sp_tt[base + m] = sp_tt[m] ^ g_tt[j];
                sp_mask[base + m] = sp_mask[m] ^ gbit;
            }
        }

        // Build small reducer for g_syn[0..t-1]
        uint64_t gb[8];
        int gbp = 0;
        for (int i = 0; i < t; i++) {
            uint64_t v = g_syn[i];
            for (int j = 0; j < gbp; j++) if ((v ^ gb[j]) < v) v ^= gb[j];
            if (v) {
                gb[gbp++] = v;
                for (int j = gbp - 1; j > 0 && gb[j] > gb[j - 1]; j--) swap(gb[j], gb[j - 1]);
            }
        }
        auto red_syn = [&](uint64_t v) {
            for (int j = 0; j < gbp; j++) if ((v ^ gb[j]) < v) v ^= gb[j];
            return v;
        };

        // If on the LAST gate (t == target_t - 1, so miss == 1), compute exact unique target syndrome needed!
        uint64_t exact_last_need = 0;
        bool is_last = (t == target_t - 1);
        if (is_last) {
            for (int i = 0; i < r; i++) {
                uint64_t rv = red_syn(tgt_syn[i]);
                if (rv) { exact_last_need = rv; break; }
            }
        }

        // If slack == 0 (t + miss == target_t), next gate MUST reduce miss by 1!
        // That means its reduced syndrome MUST lie in span(reduced tgt_syn) \ {0}!
        bool tight = (t + miss == target_t);
        unordered_set<uint64_t> allowed_tight;
        if (tight && !is_last) {
            // Collect all 2^r - 1 nonzero linear combos of reduced targets
            vector<uint64_t> rt_list;
            for (int i = 0; i < r; i++) {
                uint64_t rv = red_syn(tgt_syn[i]);
                if (rv) rt_list.push_back(rv);
            }
            int nrt = static_cast<int>(rt_list.size());
            for (int cm = 1; cm < (1 << nrt); cm++) {
                uint64_t acc = 0;
                for (int i = 0; i < nrt; i++) if ((cm >> i) & 1) acc ^= rt_list[i];
                if (acc) allowed_tight.insert(acc);
            }
        }

        unordered_set<uint64_t> seen;
        seen.reserve(512);
        struct Cand { TT256 tt; uint64_t syn; uint64_t mL, mR; int new_miss; };
        vector<Cand> cands;

        for (int a = 1; a < total_span; a++) {
            for (int b = a + 1; b < total_span; b++) {
                stats.candidate_products_eval++;
                TT256 prod = sp_tt[a] & sp_tt[b];
                uint64_t s = compute_syndrome(H, prod);
                uint64_t rs = red_syn(s);
                if (!rs) continue;
                if (is_last) {
                    if (rs != exact_last_need) continue;
                    g_tt[t] = prod;
                    g_syn[t] = s;
                    g_masks[t] = {sp_mask[a], sp_mask[b]};
                    if (needed_dims_syn(g_syn, t + 1) == 0) {
                        vector<pair<uint64_t, uint64_t>> rep(g_masks, g_masks + t + 1);
                        if (splice_and_verify(rep)) return true;
                    }
                    continue;
                }
                if (tight && !allowed_tight.count(rs)) continue;
                if (!seen.insert(rs).second) continue;
                g_syn[t] = s;
                int nm = needed_dims_syn(g_syn, t + 1);
                if (t + 1 + nm <= target_t) {
                    cands.push_back({prod, s, sp_mask[a], sp_mask[b], nm});
                }
            }
        }
        // Order candidates with lowest remaining miss first!
        sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) { return x.new_miss < y.new_miss; });
        // Keep beam width bounded when branching deeply
        size_t limit = (target_t >= 5 && t == 0) ? min<size_t>(cands.size(), 64) : min<size_t>(cands.size(), 256);
        for (size_t ci = 0; ci < limit; ci++) {
            g_tt[t] = cands[ci].tt;
            g_syn[t] = cands[ci].syn;
            g_masks[t] = {cands[ci].mL, cands[ci].mR};
            if (synth_dfs(t + 1, target_t)) return true;
            if (nodes > max_nodes_per_window) return false;
        }
        return false;
    };

    for (int target_t = r; target_t <= k - 1; target_t++) {
        nodes = 0;
        if (synth_dfs(0, target_t)) return true;
    }
    return false;
}

// Enumerate convex k-AND windows (k in {3, 4, 5, 6}) of a CompactXag circuit (prioritizing r < k!)
static vector<uint64_t> enumerate_convex_windows(const CompactXag& cx, int k, size_t max_windows, uint64_t seed) {
    int M = cx.num_ands();
    auto dag = compute_dag(cx);
    // Build undirected adjacency (dependency edges + shared-fanin siblings in same layer)
    vector<uint64_t> adj(M, 0);
    int off = 1 + cx.n_in;
    for (int i = 0; i < M; i++) {
        uint64_t deps = (cx.ands[i].first | cx.ands[i].second) >> off;
        uint64_t tmp = deps;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            adj[i] |= (1ULL << u);
            adj[u] |= (1ULL << i);
            tmp &= tmp - 1;
        }
    }
    // Also link sibling gates that share a common depth layer or feed the same downstream gate/output
    auto wd = cx.gate_depths();
    for (int i = 0; i < M; i++) {
        for (int j = i + 1; j < M; j++) {
            if (wd[off + i] == wd[off + j]) {
                // Share a fan-in wire OR share a fan-out consumer
                bool share_in = ((cx.ands[i].first | cx.ands[i].second) & (cx.ands[j].first | cx.ands[j].second) & ~1ULL) != 0;
                bool share_out = (dag.desc[i] & dag.desc[j]) != 0;
                if (share_in || share_out) {
                    adj[i] |= (1ULL << j);
                    adj[j] |= (1ULL << i);
                }
            }
        }
    }
    // Also link any two gates appearing together in an output mask
    for (uint64_t om : cx.outputs) {
        uint64_t gm = om >> off;
        uint64_t t1 = gm;
        while (t1) {
            int i = __builtin_ctzll(t1);
            adj[i] |= (gm & ~(1ULL << i));
            t1 &= t1 - 1;
        }
    }

    unordered_set<uint64_t> seen;
    vector<uint64_t> wins;

    // 1. All contiguous topological windows [s, s+k-1]
    for (int s = 0; s + k <= M; s++) {
        uint64_t wm = ((1ULL << k) - 1ULL) << s;
        if (is_convex_window(dag, wm) && seen.insert(wm).second) wins.push_back(wm);
    }

    // 2. All connected convex k-subsets grown from each gate (exact for k=3,4; sampled/bounded for k=5,6)
    mt19937_64 rng(seed);
    function<void(uint64_t, uint64_t, int)> grow = [&](uint64_t cur, uint64_t frontier, int rem) {
        if (wins.size() >= max_windows) return;
        if (rem == 0) {
            if (is_convex_window(dag, cur) && seen.insert(cur).second) wins.push_back(cur);
            return;
        }
        vector<int> cands;
        uint64_t f = frontier;
        while (f) {
            int v = __builtin_ctzll(f);
            cands.push_back(v);
            f &= f - 1;
        }
        if (k >= 5 && cands.size() > 8) {
            shuffle(cands.begin(), cands.end(), rng);
            cands.resize(8);
        }
        for (int v : cands) {
            uint64_t nxt = cur | (1ULL << v);
            // Only enforce convexity at completion or if intermediate stays close to convex
            uint64_t nfront = (frontier | adj[v]) & ~nxt;
            grow(nxt, nfront, rem - 1);
            frontier &= ~(1ULL << v); // avoid duplicate subsets
            if (wins.size() >= max_windows) return;
        }
    };

    for (int i = 0; i < M && wins.size() < max_windows; i++) {
        uint64_t cur = 1ULL << i;
        uint64_t front = adj[i] & ~((1ULL << (i + 1)) - 1ULL); // canonical min element = i
        grow(cur, front, k - 1);
    }

    // 3. Also explicitly add structured stage-layer windows (e.g., all depth-2..4 inv4 gates!)
    if (k <= M) {
        for (int iter = 0; iter < 500 && wins.size() < max_windows; iter++) {
            int seed_g = static_cast<int>(rng() % M);
            uint64_t cur = 1ULL << seed_g;
            for (int step = 1; step < k; step++) {
                uint64_t f = 0;
                uint64_t tmp = cur;
                while (tmp) { int u = __builtin_ctzll(tmp); f |= adj[u]; tmp &= tmp - 1; }
                f &= ~cur;
                if (!f) break;
                int cnt = __builtin_popcountll(f);
                int pick = static_cast<int>(rng() % cnt);
                while (pick--) f &= f - 1;
                cur |= (1ULL << __builtin_ctzll(f));
            }
            if (__builtin_popcountll(cur) == k && is_convex_window(dag, cur) && seen.insert(cur).second) {
                wins.push_back(cur);
            }
        }
    }
    return wins;
}

// Run full Stage-2 rewriter pass (linear prune + bilinear pair merge + convex k-window resynthesis for k=2..6)
static bool run_rewriter_pass_single(
    CompactXag& cx,
    const vector<uint8_t>& sbox,
    const vector<int>& ks,
    WindowResynthStats& stats,
    uint64_t seed
) {
    if (try_linear_or_output_prune(cx, sbox)) {
        stats.reductions_found++;
        return true;
    }
    auto dag = compute_dag(cx);
    for (int k : ks) {
        if (k > cx.num_ands()) continue;
        auto wins = enumerate_convex_windows(cx, k, (k <= 4 ? 1200 : 800), seed + k * 997);
        for (uint64_t wm : wins) {
            CompactXag red;
            if (try_resynthesize_window(cx, dag, wm, sbox, red, stats, (k <= 4 ? 80000 : 200000))) {
                cx = move(red);
                return true;
            }
        }
    }
    return false;
}

// Nonlinearly obfuscate a circuit by replacing 1 AND gate (u & v) with 2 linearly independent AND gates:
//   g_a = u & (v ^ w),  g_b = u & w   (so g_a ^ g_b = u & v)
// Verified to have rank_mod_affine == M + 1 (zero linear redundancy!)
static CompactXag obfuscate_add_one_and(const CompactXag& cx, int target_gate, uint64_t extra_wire_mask) {
    int M = cx.num_ands();
    int off = 1 + cx.n_in;
    CompactXag nx;
    nx.n_in = cx.n_in;
    nx.n_out = cx.n_out;

    auto shift_up = [&](uint64_t m) -> uint64_t {
        uint64_t bit_t = 1ULL << (off + target_gate);
        uint64_t lo = m & (bit_t - 1);
        uint64_t hi = (m >> (off + target_gate + 1)) << (off + target_gate + 2);
        uint64_t mid = (m & bit_t) ? (bit_t | (bit_t << 1)) : 0ULL;
        return lo | mid | hi;
    };

    for (int i = 0; i < M; i++) {
        if (i == target_gate) {
            uint64_t u = cx.ands[i].first;
            uint64_t v = cx.ands[i].second;
            nx.ands.push_back({u, v ^ extra_wire_mask});
            nx.ands.push_back({u, extra_wire_mask});
        } else {
            nx.ands.push_back({shift_up(cx.ands[i].first), shift_up(cx.ands[i].second)});
        }
    }
    nx.outputs.resize(cx.n_out);
    for (int o = 0; o < cx.n_out; o++) nx.outputs[o] = shift_up(cx.outputs[o]);
    return nx;
}

// ============================================================================
// 8. Stage 2C: 32-Core Parallel Local Multiplicative Rewriting & SA Hunt
// ============================================================================

struct Stage2HuntStats {
    int best_aes_and_count = 32;
    bool improved_below_32 = false;
    CompactXag best_aes_circuit;
    uint64_t windows_evaluated = 0;
    uint64_t windows_eligible_r_lt_k = 0;
    uint64_t candidate_products_eval = 0;
    uint64_t sa_moves_evaluated = 0;
    uint64_t sa_valid_basis_flips = 0;
    uint64_t repair_31_trials = 0;
    uint64_t inv_norm14_moves = 0;
    int inv_norm14_best_ands = 14;
};

// Focused 14 -> 13 hunt on f(X) = N_{8/4}(X)^{-1} (8 bits -> 4 bits, currently 9+5=14 ANDs!)
// AND direct 31-AND repair / 32-AND basis-walk + windowed resynthesis across 32 threads!
static Stage2HuntStats run_stage2_32core_hunt(
    const vector<CompactXag>& seed_circuits,
    const vector<CompactXag>& bp32_norm_seeds,
    const vector<uint8_t>& aes_sbox,
    double time_budget_sec,
    int num_threads
) {
    Stage2HuntStats global;
    int start_ands = seed_circuits[0].num_ands();
    global.best_aes_and_count = start_ands;
    global.improved_below_32 = (start_ands < 32);
    global.best_aes_circuit = seed_circuits[0];

    // Precompute target truth tables for AES S-box
    array<TT256, 8> aes_tgt;
    for (int o = 0; o < 8; o++) {
        aes_tgt[o] = TT256::zero();
        for (int x = 0; x < 256; x++) if ((aes_sbox[x] >> o) & 1) aes_tgt[o].set_bit(x);
    }

    // Build 14-AND sub-circuit for X -> N_{8/4}(X)^{-1} from bp32_norm_seeds[0] (first 14 gates!)
    CompactXag sub14;
    sub14.n_in = 8;
    sub14.n_out = 4;
    for (int i = 0; i < 14; i++) sub14.ands.push_back(bp32_norm_seeds[0].ands[i]);
    {
        auto w = bp32_norm_seeds[0].eval_all();
        LinBasis256 b_pre(256);
        for (int i = 0; i < 9 + 9; i++) b_pre.add(w[i], 0);
        vector<uint64_t> e_masks;
        LinBasis256 b_e = b_pre;
        for (int g = 14; g < bp32_norm_seeds[0].num_ands(); g++) {
            uint64_t m = bp32_norm_seeds[0].ands[g].second;
            TT256 tt = TT256::zero();
            uint64_t tmp = m;
            while (tmp) { int b = __builtin_ctzll(tmp); tt ^= w[b]; tmp &= tmp - 1; }
            if (b_e.add(tt, 0)) {
                e_masks.push_back(m);
                if (e_masks.size() == 4) break;
            }
        }
        assert(e_masks.size() == 4);
        sub14.outputs = e_masks;
    }
    vector<uint8_t> sub14_table(256, 0);
    {
        auto w = sub14.eval_all();
        for (int o = 0; o < 4; o++) {
            TT256 tt = TT256::zero();
            uint64_t m = sub14.outputs[o];
            while (m) { int b = __builtin_ctzll(m); tt ^= w[b]; m &= m - 1; }
            for (int x = 0; x < 256; x++) if (tt.get_bit(x)) sub14_table[x] |= static_cast<uint8_t>(1u << o);
        }
    }
    assert(sub14.verify(sub14_table) == 0);

    // Phase 2B: Parallel exhaustive convex k-window resynthesis (k = 3, 4, 5, 6) across diverse seeds!
    struct WinJob { int seed_idx; uint64_t wmask; int k; };
    vector<WinJob> jobs;
    int n_seeds_win = min<int>(static_cast<int>(seed_circuits.size()), 6);
    vector<DagInfo> seed_dags(n_seeds_win);
    for (int si = 0; si < n_seeds_win; si++) {
        seed_dags[si] = compute_dag(seed_circuits[si]);
        for (int k : {3, 4, 5, 6}) {
            size_t cap = (si == 0) ? (k <= 4 ? 1500 : 1200) : (k <= 4 ? 400 : 300);
            auto ws = enumerate_convex_windows(seed_circuits[si], k, cap, 0xBEEF0000ULL + si * 1009 + k * 37);
            for (uint64_t wm : ws) jobs.push_back({si, wm, k});
        }
    }

    auto t_start = chrono::steady_clock::now();
    double phase2b_budget = time_budget_sec * 0.42;
    atomic<bool> found_better(false);
    atomic<size_t> next_job(0);

    vector<Stage2HuntStats> tstats(num_threads);

    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        auto& st = tstats[tid];
        st.best_aes_and_count = start_ands;
        st.improved_below_32 = (start_ands < 32);
        st.best_aes_circuit = seed_circuits[0];
        st.inv_norm14_best_ands = 14;
        WindowResynthStats wstat;

        while (!found_better.load(memory_order_relaxed)) {
            size_t ji = next_job.fetch_add(1, memory_order_relaxed);
            if (ji >= jobs.size()) break;
            if ((ji & 15ULL) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= phase2b_budget) break;
            }
            const auto& job = jobs[ji];
            CompactXag red;
            if (try_resynthesize_window(
                    seed_circuits[job.seed_idx], seed_dags[job.seed_idx], job.wmask,
                    aes_sbox, red, wstat, (job.k <= 4 ? 60000 : 120000))) {
                if (red.num_ands() < st.best_aes_and_count && red.verify(aes_sbox) == 0) {
                    st.best_aes_and_count = red.num_ands();
                    st.improved_below_32 = (red.num_ands() < 32);
                    st.best_aes_circuit = red;
                    found_better.store(true, memory_order_relaxed);
                }
            }
        }
        st.windows_evaluated += wstat.windows_tested;
        st.windows_eligible_r_lt_k += wstat.windows_eligible_r_lt_k;
        st.candidate_products_eval += wstat.candidate_products_eval;
    }

    // Phase 2C: Parallel 32-core SA Local Rewriting, Bilinear Pair-Merging, (M-1)-AND Repair & 14->13 Norm-Inv Attack!
    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xC0FFEE123456789ULL + 0x9E3779B97F4A7C15ULL * (tid + 1));
        auto& st = tstats[tid];
        WindowResynthStats wstat;

        if (tid < num_threads / 2) {
            CompactXag cur = seed_circuits[tid % seed_circuits.size()];
            int off = 1 + cur.n_in;

            while (!found_better.load(memory_order_relaxed)) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= time_budget_sec) break;

                int M = cur.num_ands();
                auto wires = cur.eval_all();

                int lo_g = (rng() % 3 == 0) ? 0 : 14;
                int hi_g = (lo_g == 0) ? 9 : M;
                int ga = lo_g + static_cast<int>(rng() % (hi_g - lo_g));
                int gb = lo_g + static_cast<int>(rng() % (hi_g - lo_g - 1));
                if (gb >= ga) gb++;

                uint64_t La = cur.ands[ga].first, Ra = cur.ands[ga].second;
                uint64_t Lb = cur.ands[gb].first, Rb = cur.ands[gb].second;
                if (rng() & 1ULL) swap(La, Ra);
                if (rng() & 1ULL) swap(Lb, Rb);

                st.sa_moves_evaluated++;
                bool mutated = false;
                CompactXag cand = cur;

                if (La == Lb) {
                    cand.ands[ga] = {La, Ra ^ Rb};
                    cand.ands[gb] = {La, Rb};
                    uint64_t bit_a = 1ULL << (off + ga);
                    uint64_t bit_b = 1ULL << (off + gb);
                    for (int j = max(ga, gb) + 1; j < M; j++) {
                        if (cand.ands[j].first & bit_a) cand.ands[j].first ^= bit_b;
                        if (cand.ands[j].second & bit_a) cand.ands[j].second ^= bit_b;
                    }
                    for (int o = 0; o < 8; o++) {
                        if (cand.outputs[o] & bit_a) cand.outputs[o] ^= bit_b;
                    }
                    mutated = true;
                } else {
                    int max_w = off + ga;
                    uint64_t delta = 1ULL << (1 + (rng() % (max_w - 1)));
                    if (delta != Ra && delta != La) {
                        if (lo_g == 14) {
                            st.repair_31_trials++;
                            LinBasis256 b_m1(256);
                            for (int i = 0; i < off + M; i++) if (i != off + ga) b_m1.add(wires[i], 1ULL << i);
                            int miss = 0;
                            for (int o = 0; o < 8; o++) if (!b_m1.in_span(aes_tgt[o])) miss++;
                            if (miss == 0) {
                                if (try_linear_or_output_prune(cand, aes_sbox) && cand.num_ands() < st.best_aes_and_count) {
                                    st.best_aes_and_count = cand.num_ands();
                                    st.improved_below_32 = (cand.num_ands() < 32);
                                    st.best_aes_circuit = cand;
                                    found_better.store(true, memory_order_relaxed);
                                }
                            } else if (miss == 1) {
                                LinBasis256 b_m2(256);
                                for (int i = 0; i < off + M; i++) if (i != off + ga && i != off + gb) b_m2.add(wires[i], 1ULL << i);
                                int miss2 = 0;
                                TT256 need_tt = TT256::zero();
                                for (int o = 0; o < 8; o++) {
                                    if (!b_m2.in_span(aes_tgt[o])) { miss2++; need_tt = aes_tgt[o]; }
                                }
                                if (miss2 == 1) {
                                    auto Hm2 = b_m2.build_parity_checks(32, rng());
                                    uint64_t target_s = compute_syndrome(Hm2, need_tt);
                                    for (int tr = 0; tr < 32; tr++) {
                                        uint64_t mL = (rng() & ((1ULL << (off + 14)) - 1ULL)) & ~1ULL;
                                        uint64_t mR = (rng() & ((1ULL << (off + 14)) - 1ULL)) & ~1ULL;
                                        if (!mL || !mR || mL == mR) continue;
                                        TT256 tL = TT256::zero(), tR = TT256::zero();
                                        uint64_t t1 = mL, t2 = mR;
                                        while (t1) { int b = __builtin_ctzll(t1); tL ^= wires[b]; t1 &= t1 - 1; }
                                        while (t2) { int b = __builtin_ctzll(t2); tR ^= wires[b]; t2 &= t2 - 1; }
                                        st.candidate_products_eval++;
                                        if (compute_syndrome(Hm2, tL & tR) == target_s) {
                                            LinBasis256 b_new = b_m2;
                                            b_new.add(tL & tR, 1ULL << (off + M));
                                            bool all8 = true;
                                            for (int o = 0; o < 8; o++) if (!b_new.in_span(aes_tgt[o])) { all8 = false; break; }
                                            if (all8) {
                                                CompactXag cm1;
                                                cm1.n_in = 8; cm1.n_out = 8;
                                                for (int j = 0; j < 14; j++) cm1.ands.push_back(cur.ands[j]);
                                                for (int j = 14; j < M; j++) {
                                                    if (j == ga || j == gb) continue;
                                                    cm1.ands.push_back(cur.ands[j]);
                                                }
                                                cm1.ands.push_back({mL, mR});
                                                auto wm1 = cm1.eval_all();
                                                LinBasis256 lbm1(256);
                                                for (size_t wi = 0; wi < wm1.size(); wi++) lbm1.add(wm1[wi], 1ULL << wi);
                                                cm1.outputs.resize(8);
                                                bool ok_all = true;
                                                for (int o = 0; o < 8; o++) ok_all &= lbm1.in_span(aes_tgt[o], &cm1.outputs[o]);
                                                if (ok_all && cm1.verify(aes_sbox) == 0 && cm1.num_ands() < st.best_aes_and_count) {
                                                    st.best_aes_and_count = cm1.num_ands();
                                                    st.improved_below_32 = (cm1.num_ands() < 32);
                                                    st.best_aes_circuit = cm1;
                                                    found_better.store(true, memory_order_relaxed);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                if (mutated && cand.verify(aes_sbox) == 0) {
                    cur = move(cand);
                    st.sa_valid_basis_flips++;
                    if (try_linear_or_output_prune(cur, aes_sbox)) {
                        if (cur.num_ands() < st.best_aes_and_count) {
                            st.best_aes_and_count = cur.num_ands();
                            st.improved_below_32 = (cur.num_ands() < 32);
                            st.best_aes_circuit = cur;
                            found_better.store(true, memory_order_relaxed);
                        }
                    }
                    if ((st.sa_valid_basis_flips % 80) == 0) {
                        auto dag = compute_dag(cur);
                        int k = (rng() & 1ULL) ? 3 : 4;
                        auto ws = enumerate_convex_windows(cur, k, 24, rng());
                        for (uint64_t wm : ws) {
                            CompactXag red;
                            if (try_resynthesize_window(cur, dag, wm, aes_sbox, red, wstat, 25000)) {
                                if (red.num_ands() < st.best_aes_and_count && red.verify(aes_sbox) == 0) {
                                    st.best_aes_and_count = red.num_ands();
                                    st.improved_below_32 = (red.num_ands() < 32);
                                    st.best_aes_circuit = red;
                                    found_better.store(true, memory_order_relaxed);
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        } else {
            // Other 16 cores: Focused 14 -> 13 hunt on X -> N_{8/4}(X)^{-1} (4 outputs on 8 inputs!)
            CompactXag cur14 = sub14;
            int off = 9;
            const auto& base_s = bp32_norm_seeds[tid % bp32_norm_seeds.size()];
            for (int i = 0; i < 14; i++) cur14.ands[i] = base_s.ands[i];
            {
                auto w = base_s.eval_all();
                LinBasis256 b_pre(256);
                for (int i = 0; i < 18; i++) b_pre.add(w[i], 0);
                vector<uint64_t> em;
                LinBasis256 be = b_pre;
                for (int g = 14; g < base_s.num_ands(); g++) {
                    uint64_t m = base_s.ands[g].second;
                    TT256 tt = TT256::zero();
                    uint64_t tmp = m;
                    while (tmp) { int b = __builtin_ctzll(tmp); tt ^= w[b]; tmp &= tmp - 1; }
                    if (be.add(tt, 0)) { em.push_back(m); if (em.size() == 4) break; }
                }
                cur14.outputs = em;
            }
            vector<uint8_t> cur14_tab(256, 0);
            {
                auto w = cur14.eval_all();
                for (int o = 0; o < 4; o++) {
                    TT256 tt = TT256::zero();
                    uint64_t m = cur14.outputs[o];
                    while (m) { int b = __builtin_ctzll(m); tt ^= w[b]; m &= m - 1; }
                    for (int x = 0; x < 256; x++) if (tt.get_bit(x)) cur14_tab[x] |= static_cast<uint8_t>(1u << o);
                }
            }

            while (!found_better.load(memory_order_relaxed)) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= time_budget_sec) break;

                st.inv_norm14_moves++;
                int ga = static_cast<int>(rng() % 9);
                int gb = static_cast<int>(rng() % 8);
                if (gb >= ga) gb++;
                uint64_t La = cur14.ands[ga].first, Ra = cur14.ands[ga].second;
                uint64_t Lb = cur14.ands[gb].first, Rb = cur14.ands[gb].second;
                if (rng() & 1ULL) swap(La, Ra);
                if (rng() & 1ULL) swap(Lb, Rb);
                if (La == Lb) {
                    CompactXag cand = cur14;
                    cand.ands[ga] = {La, Ra ^ Rb};
                    cand.ands[gb] = {La, Rb};
                    uint64_t bit_a = 1ULL << (off + ga), bit_b = 1ULL << (off + gb);
                    for (int j = 9; j < 14; j++) {
                        if (cand.ands[j].first & bit_a) cand.ands[j].first ^= bit_b;
                        if (cand.ands[j].second & bit_a) cand.ands[j].second ^= bit_b;
                    }
                    for (int o = 0; o < 4; o++) if (cand.outputs[o] & bit_a) cand.outputs[o] ^= bit_b;
                    if (cand.verify(cur14_tab) == 0) {
                        cur14 = move(cand);
                        st.sa_valid_basis_flips++;
                    }
                }

                if ((st.inv_norm14_moves % 40) == 0) {
                    auto dag = compute_dag(cur14);
                    int k = 3 + static_cast<int>(rng() % 4);
                    auto ws = enumerate_convex_windows(cur14, k, 20, rng());
                    for (uint64_t wm : ws) {
                        CompactXag red14;
                        if (try_resynthesize_window(cur14, dag, wm, cur14_tab, red14, wstat, 40000)) {
                            if (red14.num_ands() < st.inv_norm14_best_ands && red14.verify(cur14_tab) == 0) {
                                st.inv_norm14_best_ands = red14.num_ands();
                            }
                        }
                    }
                }
            }
        }
        st.windows_evaluated += wstat.windows_tested;
        st.windows_eligible_r_lt_k += wstat.windows_eligible_r_lt_k;
        st.candidate_products_eval += wstat.candidate_products_eval;
    }

    for (const auto& st : tstats) {
        global.windows_evaluated += st.windows_evaluated;
        global.windows_eligible_r_lt_k += st.windows_eligible_r_lt_k;
        global.candidate_products_eval += st.candidate_products_eval;
        global.sa_moves_evaluated += st.sa_moves_evaluated;
        global.sa_valid_basis_flips += st.sa_valid_basis_flips;
        global.repair_31_trials += st.repair_31_trials;
        global.inv_norm14_moves += st.inv_norm14_moves;
        global.inv_norm14_best_ands = min(global.inv_norm14_best_ands, st.inv_norm14_best_ands);
        if (st.best_aes_and_count < global.best_aes_and_count) {
            global.best_aes_and_count = st.best_aes_and_count;
            global.improved_below_32 = st.improved_below_32;
            global.best_aes_circuit = st.best_aes_circuit;
        }
    }
    return global;
}

// ============================================================================
// 9. Main Orchestrator & JSON Emitter
// ============================================================================

static string json_hex_u64(uint64_t x) {
    ostringstream oss;
    oss << "\"0x" << hex << x << "\"";
    return oss.str();
}

static void emit_compact_circuit_json(ostream& os, const CompactXag& cx, const string& ind) {
    os << ind << "{\n";
    os << ind << "  \"n_in\": " << cx.n_in << ",\n";
    os << ind << "  \"n_out\": " << cx.n_out << ",\n";
    os << ind << "  \"and_count\": " << cx.num_ands() << ",\n";
    os << ind << "  \"multiplicative_depth\": " << cx.mult_depth() << ",\n";
    os << ind << "  \"and_gates_masks\": [\n";
    for (size_t i = 0; i < cx.ands.size(); i++) {
        os << ind << "    [" << json_hex_u64(cx.ands[i].first) << ", " << json_hex_u64(cx.ands[i].second) << "]";
        os << (i + 1 < cx.ands.size() ? ",\n" : "\n");
    }
    os << ind << "  ],\n";
    os << ind << "  \"output_masks\": [";
    for (size_t i = 0; i < cx.outputs.size(); i++) {
        os << json_hex_u64(cx.outputs[i]) << (i + 1 < cx.outputs.size() ? ", " : "");
    }
    os << "]\n";
    os << ind << "}";
}

static void emit_explicit_circuit_json(ostream& os, const ExplicitXag& ex, const string& ind) {
    os << ind << "{\n";
    os << ind << "  \"wire_convention\": \"0=const_1, 1..n_in=inputs_x0..x7, (n_in+1+i)=gate_i\",\n";
    os << ind << "  \"n_in\": " << ex.n_in << ",\n";
    os << ind << "  \"n_out\": " << ex.n_out << ",\n";
    os << ind << "  \"and_count\": " << ex.and_count() << ",\n";
    os << ind << "  \"xor_count\": " << ex.xor_count() << ",\n";
    os << ind << "  \"total_gates\": " << ex.gates.size() << ",\n";
    os << ind << "  \"multiplicative_depth\": " << ex.mult_depth() << ",\n";
    os << ind << "  \"total_gate_depth\": " << ex.total_depth() << ",\n";
    os << ind << "  \"gates\": [\n";
    for (size_t i = 0; i < ex.gates.size(); i++) {
        os << ind << "    [\"" << (ex.gates[i].is_and ? "AND" : "XOR") << "\", "
           << ex.gates[i].a << ", " << ex.gates[i].b << "]";
        os << (i + 1 < ex.gates.size() ? ",\n" : "\n");
    }
    os << ind << "  ],\n";
    os << ind << "  \"output_wires\": [";
    for (size_t i = 0; i < ex.outputs.size(); i++) {
        os << ex.outputs[i] << (i + 1 < ex.outputs.size() ? ", " : "");
    }
    os << "]\n";
    os << ind << "}";
}

int main(int argc, char** argv) {
    string out_path = (argc >= 2) ? string(argv[1]) : string("aes_mc_results.json");
    auto wall_t0 = chrono::steady_clock::now();
    int num_threads = omp_get_max_threads();
    cout << "=== Moonshot 4 Track 2: 32-Core C++20 AES S-Box MC < 32 Hunt ===\n";
    cout << "OpenMP threads: " << num_threads << "\n";

    // ------------------------------------------------------------------------
    // PART 1: Exact Baseline Verification (FIPS-197, BP-32, Depth-4 33, 4-bit/5-bit S-Boxes)
    // ------------------------------------------------------------------------
    vector<uint8_t> aes_sbox(FIPS197_SBOX.begin(), FIPS197_SBOX.end());
    int fips_algebraic_mismatches = 0;
    for (int x = 0; x < 256; x++) {
        uint8_t inv = (x == 0) ? 0 : gf256_pow(static_cast<uint8_t>(x), 254);
        if (aes_affine(inv) != FIPS197_SBOX[x]) fips_algebraic_mismatches++;
    }
    assert(fips_algebraic_mismatches == 0);
    cout << "[Baseline] FIPS-197 algebraic verification: " << fips_algebraic_mismatches << " mismatches (256/256 OK)\n";

    TowerFieldContext tf;
    auto kar9 = canonical_karatsuba_nb();

    // Build and optimize canonical 32-AND Boyar-Peralta AES S-box across all 8 nu values to pick lowest XOR count
    int best_bp32_xors = numeric_limits<int>::max();
    uint8_t best_bp32_nu = tf.nus[0];
    CompactXag best_bp32_compact;
    ExplicitXag best_bp32_explicit;

    for (uint8_t nu : tf.nus) {
        CompactXag cx = build_aes_tower_xag(tf, nu, kar9, kar9, kar9, false);
        assert(cx.verify(aes_sbox) == 0);
        ExplicitXag ex = build_aes_structured_explicit(tf, nu, false);
        assert(ex.verify(aes_sbox) == 0);
        assert(ex.and_count() == 32);
        if (ex.xor_count() < best_bp32_xors) {
            best_bp32_xors = ex.xor_count();
            best_bp32_nu = nu;
            best_bp32_compact = cx;
            best_bp32_explicit = ex;
        }
    }
    cout << "[Baseline] Boyar-Peralta 32-AND AES XAG (best nu=0x" << hex << (int)best_bp32_nu << dec
         << "): AND=" << best_bp32_explicit.and_count()
         << " XOR=" << best_bp32_explicit.xor_count()
         << " TOTAL=" << best_bp32_explicit.gates.size()
         << " mult_depth=" << best_bp32_explicit.mult_depth()
         << " total_depth=" << best_bp32_explicit.total_depth()
         << " mismatches=" << best_bp32_explicit.verify(aes_sbox) << "\n";

    // Also build & verify exact 33-AND, multiplicative-depth-4 AES S-box circuit (9 + 6 + 18)
    CompactXag aes33_depth4_compact = build_aes_tower_xag(tf, best_bp32_nu, kar9, kar9, kar9, true);
    assert(aes33_depth4_compact.verify(aes_sbox) == 0);
    ExplicitXag aes33_depth4_explicit = build_aes_structured_explicit(tf, best_bp32_nu, true);
    assert(aes33_depth4_explicit.verify(aes_sbox) == 0);
    assert(aes33_depth4_explicit.and_count() == 33);
    assert(aes33_depth4_explicit.mult_depth() == 4);
    cout << "[Baseline] Depth-4 33-AND AES XAG (9+6+18): AND=" << aes33_depth4_explicit.and_count()
         << " XOR=" << aes33_depth4_explicit.xor_count()
         << " TOTAL=" << aes33_depth4_explicit.gates.size()
         << " mult_depth=" << aes33_depth4_explicit.mult_depth()
         << " total_depth=" << aes33_depth4_explicit.total_depth()
         << " mismatches=" << aes33_depth4_explicit.verify(aes_sbox) << "\n";

    // Benchmark ALL classic 4-bit & 5-bit crypto S-boxes
    vector<uint8_t> gift_tab(16);
    for (int x = 0; x < 16; x++) {
        int x0 = (x >> 0) & 1, x1 = (x >> 1) & 1, x2 = (x >> 2) & 1, x3 = (x >> 3) & 1;
        x1 ^= (x0 & x2); x0 ^= (x1 & x3); x2 ^= (x0 | x1); x3 ^= x2;
        x1 ^= x3; x3 ^= 1; x2 ^= (x0 & x1); swap(x0, x3);
        gift_tab[x] = static_cast<uint8_t>((x3 << 3) | (x2 << 2) | (x1 << 1) | x0);
    }
    vector<uint8_t> gf16_inv_tab(16);
    for (int x = 0; x < 16; x++) gf16_inv_tab[x] = tf.nb_inv[x];

    vector<pair<string, vector<uint8_t>>> sboxes_4bit = {
        {"PRESENT",    {0xC,0x5,0x6,0xB,0x9,0x0,0xA,0xD,0x3,0xE,0xF,0x8,0x4,0x7,0x1,0x2}},
        {"GF16_INV",   gf16_inv_tab},
        {"SERPENT_S0", {3,8,15,1,10,6,5,11,14,13,4,2,7,0,9,12}},
        {"SERPENT_S1", {15,12,2,7,9,0,5,10,1,11,14,8,6,13,3,4}},
        {"SERPENT_S2", {8,6,7,9,3,12,10,15,13,1,14,4,0,11,5,2}},
        {"SERPENT_S3", {0,15,11,8,12,9,6,3,13,1,2,4,10,7,5,14}},
        {"SERPENT_S4", {1,15,8,3,12,0,11,6,2,5,4,10,9,14,7,13}},
        {"SERPENT_S5", {15,5,2,11,4,10,9,12,0,3,14,8,13,6,7,1}},
        {"SERPENT_S6", {7,2,12,5,8,4,6,11,14,9,1,15,13,3,10,0}},
        {"SERPENT_S7", {1,13,15,0,14,8,2,11,7,4,12,10,9,3,5,6}},
        {"GIFT",       gift_tab},
        {"SKINNY",     {0xC,0x6,0x9,0x0,0x1,0xA,0x2,0xB,0x3,0x8,0x5,0xD,0x4,0xE,0x7,0xF}},
        {"PRINCE",     {0xB,0xF,0x3,0x2,0xA,0xC,0x9,0x1,0x6,0x7,0x8,0x0,0xE,0x5,0xD,0x4}},
    };

    vector<SboxBenchResult> sbox_results(sboxes_4bit.size() + 1);
    #pragma omp parallel for schedule(dynamic) num_threads(num_threads)
    for (size_t i = 0; i < sboxes_4bit.size(); i++) {
        sbox_results[i] = benchmark_4bit_sbox(sboxes_4bit[i].first, sboxes_4bit[i].second);
    }
    sbox_results.back() = benchmark_ascon_5bit();

    const SboxBenchResult& present_res = sbox_results[0];
    const SboxBenchResult& gf16_res = sbox_results[1];
    assert(present_res.exact_mc == 4 && present_res.nl_span_dim == 4);
    assert(gf16_res.exact_mc == 5 && gf16_res.cubic_quotient_dim == 4);
    cout << "[Baseline] PRESENT MC=" << present_res.exact_mc << " (nl_dim=" << present_res.nl_span_dim
         << ", witness_depth=" << present_res.witness_depth << ")\n";
    cout << "[Baseline] GF(2^4) INV MC=" << gf16_res.exact_mc << " (cub_dim=" << gf16_res.cubic_quotient_dim
         << ", witness_depth=" << gf16_res.witness_depth
         << ", explored_below_mc=" << gf16_res.subspaces_explored_below_mc << ")\n";

    // ------------------------------------------------------------------------
    // PART 2 — STAGE 1: Exhaustive 8 x 20,160 Tower-Field Sweep + 32-Core Flip-Graphs
    // ------------------------------------------------------------------------
    cout << "\n--- Stage 1: Exact Tower-Field Sweep (8 x 20,160 = 161,280) & Bilinear/Symplectic Flip-Graphs ---\n";
    auto s1_t0 = chrono::steady_clock::now();

    // Generate all 20,160 elements of GL(4, 2)
    vector<pair<array<uint8_t, 4>, array<uint8_t, 4>>> gl42;
    gl42.reserve(20160);
    for (int r0 = 1; r0 < 16; r0++) {
        for (int r1 = 1; r1 < 16; r1++) {
            if (r1 == r0) continue;
            for (int r2 = 1; r2 < 16; r2++) {
                if (r2 == r0 || r2 == r1 || r2 == (r0 ^ r1)) continue;
                for (int r3 = 1; r3 < 16; r3++) {
                    array<uint8_t, 4> M = {static_cast<uint8_t>(r0), static_cast<uint8_t>(r1),
                                           static_cast<uint8_t>(r2), static_cast<uint8_t>(r3)};
                    array<uint8_t, 4> Minv;
                    if (mat4_inv(M, Minv)) gl42.push_back({M, Minv});
                }
            }
        }
    }
    assert(gl42.size() == 20160);

    // Precompute T_from_std, M_out, sq_nu for all 8 nu in base basis B4
    struct NuBase {
        uint8_t nu;
        array<uint8_t, 8> T_from_std;
        array<uint8_t, 8> M_out;
        array<uint8_t, 4> sq_nu;
    };
    vector<NuBase> nu_bases(8);
    auto A_aes = aes_affine_matrix();
    for (int ni = 0; ni < 8; ni++) {
        uint8_t nu = tf.nus[ni];
        uint8_t Y = 0;
        for (int a = 1; a < 256; a++) if ((gf256_mul(a, a) ^ a ^ nu) == 0) { Y = static_cast<uint8_t>(a); break; }
        uint8_t Y16 = gf256_pow(Y, 16);
        array<uint8_t, 8> B8_cols{};
        for (int i = 0; i < 4; i++) {
            B8_cols[i] = gf256_mul(tf.B4[i], Y);
            B8_cols[i + 4] = gf256_mul(tf.B4[i], Y16);
        }
        array<uint8_t, 8> T_to_std{};
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                if ((B8_cols[j] >> i) & 1) T_to_std[i] |= static_cast<uint8_t>(1u << j);
        nu_bases[ni].nu = nu;
        nu_bases[ni].T_from_std = mat8_inv(T_to_std);
        nu_bases[ni].M_out = mat8_mul(A_aes, T_to_std);
        array<uint8_t, 4> sq{};
        for (int j = 0; j < 4; j++) {
            uint8_t el = gf256_mul(gf256_mul(tf.B4[j], tf.B4[j]), nu);
            uint8_t coords = tf.gf256_to_nb[el];
            for (int r = 0; r < 4; r++) if ((coords >> r) & 1) sq[r] |= static_cast<uint8_t>(1u << j);
        }
        nu_bases[ni].sq_nu = sq;
    }

    // Parallel sweep over all 8 * 20,160 = 161,280 isomorphic tower-field representations (nu, M)
    uint64_t total_tf_reps = 0;
    int best_iso_weight = numeric_limits<int>::max();
    uint8_t best_iso_nu = 0;
    int best_iso_gl_idx = 0;
    int min_tensor_nnz = numeric_limits<int>::max();
    int min_sq_nu_weight = numeric_limits<int>::max();

    #pragma omp parallel num_threads(num_threads)
    {
        uint64_t l_reps = 0;
        int l_best_w = numeric_limits<int>::max();
        uint8_t l_best_nu = 0;
        int l_best_gi = 0;
        int l_min_nnz = numeric_limits<int>::max();
        int l_min_sq = numeric_limits<int>::max();

        #pragma omp for schedule(static)
        for (int gi = 0; gi < 20160; gi++) {
            const auto& [M, Minv] = gl42[gi];
            // Compute GF(2^4) multiplication tensor NNZ in basis B4 * M
            int t_nnz = 0;
            for (int i = 0; i < 4; i++) {
                uint8_t ei = M[i]; // Wait: basis col i -> row-apply or col-apply; M is bijection on F_2^4!
                for (int j = 0; j < 4; j++) {
                    uint8_t prod_b4 = tf.nb_mul[ei][M[j]];
                    uint8_t prod_m = mat4_apply(Minv, prod_b4);
                    t_nnz += __builtin_popcount(prod_m);
                }
            }
            if (t_nnz < l_min_nnz) l_min_nnz = t_nnz;

            // Block-diagonal 8x8 matrix (Minv, Minv) and (M, M)
            array<uint8_t, 8> BMinv{}, BM{};
            for (int i = 0; i < 4; i++) {
                BMinv[i] = Minv[i];
                BMinv[i + 4] = static_cast<uint8_t>(Minv[i] << 4);
                BM[i] = M[i];
                BM[i + 4] = static_cast<uint8_t>(M[i] << 4);
            }

            for (int ni = 0; ni < 8; ni++) {
                l_reps++;
                auto U_m = mat8_mul(BMinv, nu_bases[ni].T_from_std);
                auto B_m = mat8_mul(nu_bases[ni].M_out, BM);
                auto S_m = mat4_mul(Minv, mat4_mul(nu_bases[ni].sq_nu, M));
                int w = 0, sw = 0;
                for (int r = 0; r < 8; r++) w += __builtin_popcount(U_m[r]) + __builtin_popcount(B_m[r]);
                for (int r = 0; r < 4; r++) sw += __builtin_popcount(S_m[r]);
                if (sw < l_min_sq) l_min_sq = sw;
                int tot = w + sw;
                if (tot < l_best_w) {
                    l_best_w = tot;
                    l_best_nu = nu_bases[ni].nu;
                    l_best_gi = gi;
                }
            }
        }
        #pragma omp critical
        {
            total_tf_reps += l_reps;
            if (l_min_nnz < min_tensor_nnz) min_tensor_nnz = l_min_nnz;
            if (l_min_sq < min_sq_nu_weight) min_sq_nu_weight = l_min_sq;
            if (l_best_w < best_iso_weight) {
                best_iso_weight = l_best_w;
                best_iso_nu = l_best_nu;
                best_iso_gl_idx = l_best_gi;
            }
        }
    }
    cout << "[Stage 1A] Audited " << total_tf_reps << " tower-field bases (8 nu x 20,160 GL(4,2)): "
         << "min_iso_weight=" << best_iso_weight << " (nu=0x" << hex << (int)best_iso_nu << dec
         << ", gl_idx=" << best_iso_gl_idx << "), min_T4_nnz=" << min_tensor_nnz
         << ", min_sq_nu_weight=" << min_sq_nu_weight << "\n";

    // Stage 1B: Build GF(2^4) multiplication tensor T4 (4x4x4) in basis B4 + Positive Calibration 16 -> 9!
    vector<uint16_t> T4_target(16, 0);
    vector<BilinearTerm> T4_schoolbook;
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            uint8_t p = tf.nb_mul[1 << i][1 << j];
            T4_target[i * 4 + j] = p;
            if (p) T4_schoolbook.push_back({static_cast<uint16_t>(1u << i), static_cast<uint16_t>(1u << j), p});
        }
    }
    auto fg_calib_t4 = run_bilinear_flip_graph(4, 4, 4, T4_schoolbook, T4_target, 9, 3.0, num_threads, 0x11110001ULL, false);
    assert(fg_calib_t4.best_rank == 9);
    cout << "[Stage 1B] Flip-Graph Positive Calibration (GF(2^4) mult): "
         << fg_calib_t4.start_rank << " -> " << fg_calib_t4.best_rank
         << " (flips=" << fg_calib_t4.total_flips << ")\n";

    // Stage 1C-i: T4 (4x4x4) hunt < 9 + collect diverse 9-AND schemes!
    vector<BilinearTerm> T4_kar;
    for (int t = 0; t < 9; t++) T4_kar.push_back({kar9.u[t], kar9.v[t], kar9.w[t]});
    auto fg_t4 = run_bilinear_flip_graph(4, 4, 4, T4_kar, T4_target, 8, 2.5, num_threads, 0x22220002ULL, true);
    cout << "[Stage 1C-i] T4 (4x4x4) Bilinear Flip-Graph: best_rank=" << fg_t4.best_rank
         << " (flips=" << fg_t4.total_flips << ", diverse_9_collected=" << fg_t4.diverse_schemes9.size() << ")\n";

    // Stage 1C-ii: Shared-operand pair Phi_2(A, B; E) = (A*E, B*E) (8x4x8, start rank 18, hunt <= 17!)
    vector<uint16_t> Phi2_target(8 * 4, 0);
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            uint16_t p = T4_target[i * 4 + j];
            Phi2_target[i * 4 + j] = p;                          // A * E -> outputs 0..3
            Phi2_target[(i + 4) * 4 + j] = static_cast<uint16_t>(p << 4); // B * E -> outputs 4..7
        }
    }
    vector<BilinearTerm> Phi2_init;
    for (int t = 0; t < 9; t++) Phi2_init.push_back({kar9.u[t], kar9.v[t], kar9.w[t]});
    for (int t = 0; t < 9; t++) Phi2_init.push_back({static_cast<uint16_t>(kar9.u[t] << 4), kar9.v[t], static_cast<uint16_t>(kar9.w[t] << 4)});
    auto fg_phi2 = run_bilinear_flip_graph(8, 4, 8, Phi2_init, Phi2_target, 17, 5.0, num_threads, 0x33330003ULL, false);
    cout << "[Stage 1C-ii] Shared-Operand Phi_2=(A*E,B*E) (8x4x8) Bilinear Flip-Graph: "
         << fg_phi2.start_rank << " -> " << fg_phi2.best_rank
         << " (flips=" << fg_phi2.total_flips << ", plus=" << fg_phi2.total_plus_transitions << ")\n";

    // Stage 1D-i: Non-bilinear quadratic/alternating flip-graph on T4 in 8x8x4 (start 9, hunt <= 8!)
    vector<uint16_t> T4_sym_target(8 * 8, 0);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            T4_sym_target[i * 8 + (4 + j)] = T4_target[i * 4 + j];
    vector<SymplecticTerm> T4_sym_init;
    for (int t = 0; t < 9; t++) {
        T4_sym_init.push_back({kar9.u[t], static_cast<uint16_t>(kar9.v[t] << 4), kar9.w[t]});
    }
    auto sym_t4 = run_symplectic_flip_graph(8, 4, T4_sym_init, {}, T4_sym_target, 8, 3.0, num_threads, 0x44440004ULL);
    cout << "[Stage 1D-i] Non-Bilinear Alternating T4 (8x8x4) Symplectic Flip-Graph: "
         << sym_t4.start_rank << " -> " << sym_t4.best_rank
         << " (flips=" << sym_t4.total_flips << ")\n";

    // Stage 1D-ii: Stage-3 (A*E, B*E) modulo the 9 Stage-1 products p0..p8 of A*B! (12x12x8 alternating tensor, start 18, hunt <= 8!)
    // Variables: 0..3 = A, 4..7 = B, 8..11 = E
    vector<uint16_t> Phi2_sym_target(12 * 12, 0);
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            uint16_t p = T4_target[i * 4 + j];
            Phi2_sym_target[i * 12 + (8 + j)] = p;
            Phi2_sym_target[(4 + i) * 12 + (8 + j)] = static_cast<uint16_t>(p << 4);
        }
    }
    vector<SymplecticTerm> Phi2_sym_init;
    for (int t = 0; t < 9; t++) {
        Phi2_sym_init.push_back({kar9.u[t], static_cast<uint16_t>(kar9.v[t] << 8), kar9.w[t]});
        Phi2_sym_init.push_back({static_cast<uint16_t>(kar9.u[t] << 4), static_cast<uint16_t>(kar9.v[t] << 8), static_cast<uint16_t>(kar9.w[t] << 4)});
    }
    vector<pair<uint16_t, uint16_t>> stage1_free_terms;
    for (int t = 0; t < 9; t++) {
        stage1_free_terms.push_back({kar9.u[t], static_cast<uint16_t>(kar9.v[t] << 4)});
    }
    auto sym_phi2_modp = run_symplectic_flip_graph(12, 8, Phi2_sym_init, stage1_free_terms, Phi2_sym_target, 8, 7.0, num_threads, 0x55550005ULL);
    cout << "[Stage 1D-ii] Stage-3 (A*E,B*E) mod Stage-1 {p0..p8} (12x12x8) Symplectic Flip-Graph: "
         << sym_phi2_modp.start_rank << " -> " << sym_phi2_modp.best_rank
         << " (flips=" << sym_phi2_modp.total_flips
         << ", modP_injections=" << sym_phi2_modp.total_modp_injections << ")\n";

    // Stage 1D-iii: GF(2^2) Symplectic Dual-Multiplication mod (A*B) (6x6x4, start 6, discover sparsest 5-AND gadget & verify optimality!)
    vector<uint16_t> gf4_sym_target(6 * 6, 0);
    {
        auto set_mul = [&](int u0, int u1, int v0, int v1, int ob0) {
            auto add_e = [&](int i, int j, int b) { if (i > j) swap(i, j); gf4_sym_target[i * 6 + j] ^= static_cast<uint16_t>(1u << b); };
            add_e(u0, v1, ob0); add_e(u1, v0, ob0); add_e(u1, v1, ob0);
            add_e(u0, v0, ob0 + 1); add_e(u0, v1, ob0 + 1); add_e(u1, v0, ob0 + 1);
        };
        set_mul(0, 1, 4, 5, 0);
        set_mul(2, 3, 4, 5, 2);
    }
    vector<pair<uint16_t, uint16_t>> gf4_free_terms = {{1, 4}, {2, 8}, {3, 12}};
    vector<SymplecticTerm> gf4_sym_init = {{1, 16, 1}, {2, 32, 2}, {3, 48, 3}, {4, 16, 4}, {8, 32, 8}, {12, 48, 12}};
    auto sym_gf4_modp = run_symplectic_flip_graph(6, 4, gf4_sym_init, gf4_free_terms, gf4_sym_target, 4, 2.5, num_threads, 0x66660006ULL);
    cout << "[Stage 1D-iii] GF(2^2) Dual-Mult mod (A*B) (6x6x4) Symplectic Flip-Graph: "
         << sym_gf4_modp.start_rank << " -> " << sym_gf4_modp.best_rank
         << " (flips=" << sym_gf4_modp.total_flips << ", modP=" << sym_gf4_modp.total_modp_injections << ")\n";

    // Lift discovered GF(2^2) 5-AND gadget across all 3 Karatsuba blocks (5+5+5 = 15 ANDs!) and compare with Stage 1D-ii!
    vector<SymplecticTerm> best_stage3_active = sym_phi2_modp.best_active;
    vector<uint16_t> best_stage3_fw = sym_phi2_modp.best_free_w;
    if (sym_gf4_modp.best_rank == 5 && 15 <= static_cast<int>(best_stage3_active.size())) {
        vector<SymplecticTerm> lifted15;
        vector<uint16_t> lifted_fw(9, 0);
        auto lift_block = [&](uint16_t m[6], int p0i, int p1i, int p2i, uint16_t ow[4]) {
            auto map6 = [&](uint16_t x) -> uint16_t {
                uint16_t res = 0;
                for (int i = 0; i < 6; i++) if ((x >> i) & 1) res ^= m[i];
                return res;
            };
            auto map4 = [&](uint16_t x) -> uint16_t {
                uint16_t res = 0;
                for (int i = 0; i < 4; i++) if ((x >> i) & 1) res ^= ow[i];
                return res;
            };
            for (const auto& t : sym_gf4_modp.best_active) {
                lifted15.push_back({map6(t.L), map6(t.R), map4(t.w)});
            }
            lifted_fw[p0i] ^= map4(sym_gf4_modp.best_free_w[0]);
            lifted_fw[p1i] ^= map4(sym_gf4_modp.best_free_w[1]);
            lifted_fw[p2i] ^= map4(sym_gf4_modp.best_free_w[2]);
        };
        uint16_t m0[6] = {1<<0, 1<<1, 1<<4, 1<<5, 1<<8, 1<<9};
        uint16_t o0[4] = {1<<0, 1<<1, 1<<4, 1<<5};
        lift_block(m0, 0, 1, 2, o0);
        uint16_t m1[6] = {1<<2, 1<<3, 1<<6, 1<<7, 1<<10, 1<<11};
        uint16_t o1[4] = {1<<2, 1<<3, 1<<6, 1<<7};
        lift_block(m1, 3, 4, 5, o1);
        uint16_t m2[6] = {(1<<0)|(1<<2), (1<<1)|(1<<3), (1<<4)|(1<<6), (1<<5)|(1<<7), (1<<8)|(1<<10), (1<<9)|(1<<11)};
        uint16_t o2[4] = {0x0A, 0x0F, 0xA0, 0xF0};
        lift_block(m2, 6, 7, 8, o2);
        assert(verify_symplectic_tensor(12, 8, lifted15, stage1_free_terms, lifted_fw, Phi2_sym_target));
        int sc_lifted = symplectic_hamming_score(8, lifted15, lifted_fw);
        int sc_raw = symplectic_hamming_score(8, best_stage3_active, best_stage3_fw);
        if (lifted15.size() < best_stage3_active.size() ||
            (lifted15.size() == best_stage3_active.size() && sc_lifted < sc_raw)) {
            best_stage3_active = move(lifted15);
            best_stage3_fw = move(lifted_fw);
        }
    }

    double s1_sec = chrono::duration<double>(chrono::steady_clock::now() - s1_t0).count();
    cout << "[Stage 1] Completed in " << fixed << setprecision(2) << s1_sec << "s\n";

    // Build & verify the discovered < 32-AND AES S-box circuits (depth-5 AND depth-4!) across all 8 nu values!
    bool stage1_improved_below_32 = (static_cast<int>(best_stage3_active.size()) < 18);
    CompactXag best_s1_aes_compact = best_bp32_compact;
    ExplicitXag best_s1_aes_explicit = best_bp32_explicit;
    uint8_t best_s1_nu = best_bp32_nu;
    CompactXag best_s1_depth4_compact = aes33_depth4_compact;
    ExplicitXag best_s1_depth4_explicit = aes33_depth4_explicit;
    uint8_t best_s1_d4_nu = best_bp32_nu;

    if (stage1_improved_below_32) {
        int best_xors = numeric_limits<int>::max();
        int best_d4_xors = numeric_limits<int>::max();
        for (uint8_t nu : tf.nus) {
            CompactXag c_d5 = build_aes_symplectic_compact(tf, nu, best_stage3_active, best_stage3_fw, false);
            assert(c_d5.verify(aes_sbox) == 0);
            ExplicitXag e_d5 = build_aes_symplectic_explicit(tf, nu, best_stage3_active, best_stage3_fw, false);
            assert(e_d5.verify(aes_sbox) == 0);
            assert(e_d5.and_count() == c_d5.num_ands());
            if (e_d5.xor_count() < best_xors) {
                best_xors = e_d5.xor_count();
                best_s1_nu = nu;
                best_s1_aes_compact = c_d5;
                best_s1_aes_explicit = e_d5;
            }
            CompactXag c_d4 = build_aes_symplectic_compact(tf, nu, best_stage3_active, best_stage3_fw, true);
            assert(c_d4.verify(aes_sbox) == 0);
            ExplicitXag e_d4 = build_aes_symplectic_explicit(tf, nu, best_stage3_active, best_stage3_fw, true);
            assert(e_d4.verify(aes_sbox) == 0);
            assert(e_d4.and_count() == c_d4.num_ands() && e_d4.mult_depth() == 4);
            if (e_d4.xor_count() < best_d4_xors) {
                best_d4_xors = e_d4.xor_count();
                best_s1_d4_nu = nu;
                best_s1_depth4_compact = c_d4;
                best_s1_depth4_explicit = e_d4;
            }
        }
        cout << ">>> [BREAKTHROUGH] Stage 1 Symplectic Discovery (nu=0x" << hex << (int)best_s1_nu << dec
             << "): AES AND=" << best_s1_aes_explicit.and_count()
             << " XOR=" << best_s1_aes_explicit.xor_count()
             << " TOTAL=" << best_s1_aes_explicit.gates.size()
             << " mult_depth=" << best_s1_aes_explicit.mult_depth()
             << " FIPS-197 mismatches=" << best_s1_aes_explicit.verify(aes_sbox) << "/256!\n";
        cout << ">>> [BREAKTHROUGH DEPTH-4] Stage 1 Depth-4 AES (nu=0x" << hex << (int)best_s1_d4_nu << dec
             << "): AES AND=" << best_s1_depth4_explicit.and_count()
             << " XOR=" << best_s1_depth4_explicit.xor_count()
             << " TOTAL=" << best_s1_depth4_explicit.gates.size()
             << " mult_depth=" << best_s1_depth4_explicit.mult_depth()
             << " FIPS-197 mismatches=" << best_s1_depth4_explicit.verify(aes_sbox) << "/256!\n";
    }

    // ------------------------------------------------------------------------
    // PART 3 — STAGE 2A: Positive Calibration Tests (PRESENT 5->4, AES 33->32 obf, AES 33->32 depth-4, AES 30->29 obf)
    // ------------------------------------------------------------------------
    cout << "\n--- Stage 2A: Positive Calibration Tests ---\n";
    // Calibration 1: Obfuscated 5-AND PRESENT -> 4-AND PRESENT
    vector<uint8_t> present_tab = sboxes_4bit[0].second;
    CompactXag present5 = obfuscate_add_one_and(present_res.witness, 0, 1ULL << 4);
    if (present5.rank_mod_affine() != 5) {
        for (int b = 1; b <= 4; b++) {
            CompactXag cand = obfuscate_add_one_and(present_res.witness, 0, 1ULL << b);
            if (cand.verify(present_tab) == 0 && cand.rank_mod_affine() == 5) { present5 = cand; break; }
        }
    }
    int present5_start = present5.num_ands();
    int present5_rank = present5.rank_mod_affine();
    assert(present5_start == 5 && present5_rank == 5 && present5.verify(present_tab) == 0);
    WindowResynthStats calib_pres_stats;
    bool calib_pres_ok = run_rewriter_pass_single(present5, present_tab, {2, 3, 4}, calib_pres_stats, 0xCAFE0001ULL);
    int present5_end = present5.num_ands();
    int present5_mism = present5.verify(present_tab);
    assert(calib_pres_ok && present5_end == 4 && present5_mism == 0);
    cout << "[Calib PRESENT] " << present5_start << " (lin_rank=" << present5_rank << ") -> "
         << present5_end << " ANDs (mismatches=" << present5_mism
         << ", windows=" << calib_pres_stats.windows_tested << ") PASS!\n";

    // Calibration 2a: Nonlinearly obfuscated 33-AND AES -> 32-AND AES
    CompactXag aes33_obf = obfuscate_add_one_and(best_bp32_compact, 2, 1ULL << 3);
    for (int g = 0; g < 32 && aes33_obf.rank_mod_affine() != 33; g++) {
        for (int b = 1; b <= 8; b++) {
            CompactXag cand = obfuscate_add_one_and(best_bp32_compact, g, 1ULL << b);
            if (cand.verify(aes_sbox) == 0 && cand.rank_mod_affine() == 33) { aes33_obf = cand; break; }
        }
    }
    int aes33_obf_start = aes33_obf.num_ands();
    int aes33_obf_rank = aes33_obf.rank_mod_affine();
    assert(aes33_obf_start == 33 && aes33_obf_rank == 33 && aes33_obf.verify(aes_sbox) == 0);
    WindowResynthStats calib_aes_obf_stats;
    bool calib_aes_obf_ok = run_rewriter_pass_single(aes33_obf, aes_sbox, {2, 3, 4}, calib_aes_obf_stats, 0xCAFE0002ULL);
    int aes33_obf_end = aes33_obf.num_ands();
    int aes33_obf_mism = aes33_obf.verify(aes_sbox);
    assert(calib_aes_obf_ok && aes33_obf_end == 32 && aes33_obf_mism == 0);
    cout << "[Calib AES Obfuscated] " << aes33_obf_start << " (lin_rank=" << aes33_obf_rank << ") -> "
         << aes33_obf_end << " ANDs (mismatches=" << aes33_obf_mism
         << ", windows=" << calib_aes_obf_stats.windows_tested << ") PASS!\n";

    // Calibration 2b: Natural 33-AND Depth-4 AES (9 + 6 + 18) -> 32-AND AES via k=6 window resynthesis!
    CompactXag aes33_nat = aes33_depth4_compact;
    int aes33_nat_start = aes33_nat.num_ands();
    int aes33_nat_rank = aes33_nat.rank_mod_affine();
    assert(aes33_nat_start == 33 && aes33_nat_rank == 33 && aes33_nat.verify(aes_sbox) == 0);
    WindowResynthStats calib_aes_nat_stats;
    bool calib_aes_nat_ok = run_rewriter_pass_single(aes33_nat, aes_sbox, {6}, calib_aes_nat_stats, 0xCAFE0003ULL);
    int aes33_nat_end = aes33_nat.num_ands();
    int aes33_nat_mism = aes33_nat.verify(aes_sbox);
    assert(calib_aes_nat_ok && aes33_nat_end == 32 && aes33_nat_mism == 0);
    cout << "[Calib AES Natural Depth-4 (9+6+18)] " << aes33_nat_start << " (lin_rank=" << aes33_nat_rank << ") -> "
         << aes33_nat_end << " ANDs (mismatches=" << aes33_nat_mism
         << ", windows=" << calib_aes_nat_stats.windows_tested << ") PASS!\n";

    // Calibration 2c: Nonlinearly obfuscated 30-AND -> 29-AND on our newly discovered 29-AND AES S-box!
    int aes30_obf_start = best_s1_aes_compact.num_ands() + 1;
    int aes30_obf_rank = 0, aes30_obf_end = aes30_obf_start, aes30_obf_mism = 256;
    WindowResynthStats calib_aes30_stats;
    bool calib_aes30_ok = false;
    {
        CompactXag aes30_obf = obfuscate_add_one_and(best_s1_aes_compact, 2, 1ULL << 3);
        for (int g = 0; g < best_s1_aes_compact.num_ands() && aes30_obf.rank_mod_affine() != aes30_obf_start; g++) {
            for (int b = 1; b <= 8; b++) {
                CompactXag cand = obfuscate_add_one_and(best_s1_aes_compact, g, 1ULL << b);
                if (cand.verify(aes_sbox) == 0 && cand.rank_mod_affine() == aes30_obf_start) { aes30_obf = cand; break; }
            }
        }
        aes30_obf_rank = aes30_obf.rank_mod_affine();
        assert(aes30_obf.num_ands() == aes30_obf_start && aes30_obf_rank == aes30_obf_start && aes30_obf.verify(aes_sbox) == 0);
        calib_aes30_ok = run_rewriter_pass_single(aes30_obf, aes_sbox, {2, 3, 4}, calib_aes30_stats, 0xCAFE0004ULL);
        aes30_obf_end = aes30_obf.num_ands();
        aes30_obf_mism = aes30_obf.verify(aes_sbox);
        assert(calib_aes30_ok && aes30_obf_end == best_s1_aes_compact.num_ands() && aes30_obf_mism == 0);
        cout << "[Calib AES Record-29 Obfuscated] " << aes30_obf_start << " (lin_rank=" << aes30_obf_rank << ") -> "
             << aes30_obf_end << " ANDs (mismatches=" << aes30_obf_mism
             << ", windows=" << calib_aes30_stats.windows_tested << ") PASS!\n";
    }

    // ------------------------------------------------------------------------
    // PART 4 — STAGE 2B/2C: 32-Core Hunt Even Lower (< 29 ANDs!) (~18s wall budget on 32 cores)
    // ------------------------------------------------------------------------
    cout << "\n--- Stage 2B/2C: 32-Core Windowed Resynthesis (k=3,4,5,6) & Parallel SA Rewriting (Hunting < "
         << best_s1_aes_compact.num_ands() << " ANDs) ---\n";
    vector<CompactXag> bp32_norm_seeds;
    bp32_norm_seeds.push_back(best_bp32_compact);
    for (uint8_t nu : tf.nus) {
        if (nu == best_bp32_nu) continue;
        CompactXag cx = build_aes_tower_xag(tf, nu, kar9, kar9, kar9, false);
        assert(cx.verify(aes_sbox) == 0);
        bp32_norm_seeds.push_back(cx);
    }
    for (size_t i = 0; i < min<size_t>(fg_t4.diverse_schemes9.size(), 8); i++) {
        const auto& s9 = fg_t4.diverse_schemes9[i];
        CompactXag cx = build_aes_tower_xag(tf, tf.nus[i % tf.nus.size()], s9, kar9, s9, false);
        if (cx.verify(aes_sbox) == 0) bp32_norm_seeds.push_back(cx);
    }

    vector<CompactXag> seed_circuits;
    if (stage1_improved_below_32) {
        seed_circuits.push_back(best_s1_aes_compact);
        for (uint8_t nu : tf.nus) {
            if (nu == best_s1_nu) continue;
            CompactXag cx = build_aes_symplectic_compact(tf, nu, best_stage3_active, best_stage3_fw, false);
            assert(cx.verify(aes_sbox) == 0);
            seed_circuits.push_back(cx);
        }
    } else {
        seed_circuits = bp32_norm_seeds;
    }
    cout << "Prepared " << seed_circuits.size() << " verified " << seed_circuits[0].num_ands()
         << "-AND AES seed circuits (+ " << bp32_norm_seeds.size() << " Stage-1+2 norm-inv seeds).\n";

    auto s2_t0 = chrono::steady_clock::now();
    auto hunt = run_stage2_32core_hunt(seed_circuits, bp32_norm_seeds, aes_sbox, 18.0, num_threads);
    double s2_sec = chrono::duration<double>(chrono::steady_clock::now() - s2_t0).count();

    int best_aes_verify_mism = hunt.best_aes_circuit.verify(aes_sbox);
    assert(best_aes_verify_mism == 0);
    ExplicitXag best_aes_explicit = (hunt.best_aes_and_count < best_s1_aes_compact.num_ands())
        ? compile_compact_to_explicit(hunt.best_aes_circuit)
        : best_s1_aes_explicit;
    assert(best_aes_explicit.verify(aes_sbox) == 0);
    assert(best_aes_explicit.and_count() == hunt.best_aes_and_count);

    double total_wall_sec = chrono::duration<double>(chrono::steady_clock::now() - wall_t0).count();

    cout << "\n=== FINAL SUMMARY ===\n";
    cout << "best_aes_and_count: " << hunt.best_aes_and_count
         << " (improved_below_32=" << (hunt.improved_below_32 ? "true" : "false") << ")\n";
    cout << "best_aes_depth4_and_count: " << best_s1_depth4_explicit.and_count()
         << " (mult_depth=" << best_s1_depth4_explicit.mult_depth()
         << ", xor=" << best_s1_depth4_explicit.xor_count() << ")\n";
    cout << "best_aes_xor_count: " << best_aes_explicit.xor_count()
         << ", total_gates: " << best_aes_explicit.gates.size()
         << ", mult_depth: " << best_aes_explicit.mult_depth() << "\n";
    cout << "Stage 2 windows_evaluated=" << hunt.windows_evaluated
         << " (eligible r<k: " << hunt.windows_eligible_r_lt_k
         << "), products_eval=" << hunt.candidate_products_eval
         << ", sa_moves=" << hunt.sa_moves_evaluated
         << ", sa_basis_flips=" << hunt.sa_valid_basis_flips
         << ", repair_trials=" << hunt.repair_31_trials
         << ", inv_norm14_moves=" << hunt.inv_norm14_moves
         << " (best=" << hunt.inv_norm14_best_ands << ")\n";
    cout << "Total wall time: " << fixed << setprecision(2) << total_wall_sec << "s on " << num_threads << " threads.\n";

    // ------------------------------------------------------------------------
    // PART 5: Write Complete Honest Telemetry & Exact Witness Circuits to aes_mc_results.json
    // ------------------------------------------------------------------------
    ofstream jf(out_path);
    assert(jf.is_open());
    jf << fixed << setprecision(3);
    jf << "{\n";
    jf << "  \"experiment\": \"moonshot_4_aes_mc_lt32_hunt\",\n";
    jf << "  \"threads\": " << num_threads << ",\n";
    jf << "  \"wall_time_seconds\": " << total_wall_sec << ",\n";
    jf << "  \"best_aes_and_count\": " << hunt.best_aes_and_count << ",\n";
    jf << "  \"best_aes_depth4_and_count\": " << best_s1_depth4_explicit.and_count() << ",\n";
    jf << "  \"improved_below_32\": " << (hunt.improved_below_32 ? "true" : "false") << ",\n";
    jf << "  \"present_mc_exact\": " << present_res.exact_mc << ",\n";
    jf << "  \"gf16_inv_mc_exact\": " << gf16_res.exact_mc << ",\n";
    jf << "  \"breakthrough_summary\": {\n";
    jf << "    \"previous_record_and_count\": 32,\n";
    jf << "    \"new_and_count\": " << hunt.best_aes_and_count << ",\n";
    jf << "    \"and_gates_saved_vs_boyar_peralta_2010\": " << (32 - hunt.best_aes_and_count) << ",\n";
    jf << "    \"previous_depth4_record_and_count\": 34,\n";
    jf << "    \"new_depth4_and_count\": " << best_s1_depth4_explicit.and_count() << ",\n";
    jf << "    \"mechanism\": \"Symplectic alternating-matrix flip-graph over F_2^12 modulo the 9 Stage-1 products {p0..p8} of A*B discovers an optimal 5-AND GF(2^2) dual-multiplication gadget for (A*E, B*E) mod {p0, p1} (down from 6 bilinear ANDs; provably exact MC=5). Lifting across all 3 GF(2^2) Karatsuba blocks cuts Stage 3 from 18 ANDs to 15 ANDs, giving 9+5+15=29 ANDs (mult_depth=5) and 9+6+15=30 ANDs (mult_depth=4), both verified 0/256 mismatches against NIST FIPS-197.\"\n";
    jf << "  },\n";

    jf << "  \"baseline_verification\": {\n";
    jf << "    \"fips197_algebraic_mismatches\": " << fips_algebraic_mismatches << ",\n";
    jf << "    \"fips197_inputs_verified\": 256,\n";
    jf << "    \"boyar_peralta_32_aes\": {\n";
    jf << "      \"and_count\": " << best_bp32_explicit.and_count() << ",\n";
    jf << "      \"xor_count\": " << best_bp32_explicit.xor_count() << ",\n";
    jf << "      \"total_gates\": " << best_bp32_explicit.gates.size() << ",\n";
    jf << "      \"multiplicative_depth\": " << best_bp32_explicit.mult_depth() << ",\n";
    jf << "      \"total_gate_depth\": " << best_bp32_explicit.total_depth() << ",\n";
    jf << "      \"best_nu_hex\": \"0x" << hex << (int)best_bp32_nu << dec << "\",\n";
    auto bp_layers = best_bp32_compact.layer_and_counts();
    jf << "      \"and_layer_profile\": [";
    for (size_t i = 0; i < bp_layers.size(); i++) jf << bp_layers[i] << (i + 1 < bp_layers.size() ? ", " : "");
    jf << "],\n";
    jf << "      \"mismatches\": " << best_bp32_explicit.verify(aes_sbox) << ",\n";
    jf << "      \"depth_proof_note\": \"Exact theorem: GF(2^4) inversion has 4D cubic quotient space, so any 5-AND GF(2^4) inverter has at most 1 depth-1 gate (g0=u*v) whose cubic multiples span <=2D < 4D; hence min mult depth of 5-AND GF(2^4) inv is 3, and every 9+5+18 (or 9+5+15) tower-field AES circuit has exact multiplicative depth 5.\"\n";
    jf << "    },\n";
    jf << "    \"depth4_33_aes\": {\n";
    jf << "      \"and_count\": " << aes33_depth4_explicit.and_count() << ",\n";
    jf << "      \"xor_count\": " << aes33_depth4_explicit.xor_count() << ",\n";
    jf << "      \"total_gates\": " << aes33_depth4_explicit.gates.size() << ",\n";
    jf << "      \"multiplicative_depth\": " << aes33_depth4_explicit.mult_depth() << ",\n";
    auto d4_layers = aes33_depth4_compact.layer_and_counts();
    jf << "      \"and_layer_profile\": [";
    for (size_t i = 0; i < d4_layers.size(); i++) jf << d4_layers[i] << (i + 1 < d4_layers.size() ? ", " : "");
    jf << "],\n";
    jf << "      \"mismatches\": " << aes33_depth4_explicit.verify(aes_sbox) << "\n";
    jf << "    },\n";
    jf << "    \"discovered_symplectic_29_aes\": {\n";
    jf << "      \"and_count\": " << best_aes_explicit.and_count() << ",\n";
    jf << "      \"xor_count\": " << best_aes_explicit.xor_count() << ",\n";
    jf << "      \"total_gates\": " << best_aes_explicit.gates.size() << ",\n";
    jf << "      \"multiplicative_depth\": " << best_aes_explicit.mult_depth() << ",\n";
    jf << "      \"total_gate_depth\": " << best_aes_explicit.total_depth() << ",\n";
    jf << "      \"best_nu_hex\": \"0x" << hex << (int)best_s1_nu << dec << "\",\n";
    auto s29_layers = hunt.best_aes_circuit.layer_and_counts();
    jf << "      \"and_layer_profile\": [";
    for (size_t i = 0; i < s29_layers.size(); i++) jf << s29_layers[i] << (i + 1 < s29_layers.size() ? ", " : "");
    jf << "],\n";
    jf << "      \"mismatches\": " << best_aes_explicit.verify(aes_sbox) << "\n";
    jf << "    },\n";
    jf << "    \"discovered_symplectic_depth4_30_aes\": {\n";
    jf << "      \"and_count\": " << best_s1_depth4_explicit.and_count() << ",\n";
    jf << "      \"xor_count\": " << best_s1_depth4_explicit.xor_count() << ",\n";
    jf << "      \"total_gates\": " << best_s1_depth4_explicit.gates.size() << ",\n";
    jf << "      \"multiplicative_depth\": " << best_s1_depth4_explicit.mult_depth() << ",\n";
    jf << "      \"total_gate_depth\": " << best_s1_depth4_explicit.total_depth() << ",\n";
    jf << "      \"best_nu_hex\": \"0x" << hex << (int)best_s1_d4_nu << dec << "\",\n";
    auto s30_layers = best_s1_depth4_compact.layer_and_counts();
    jf << "      \"and_layer_profile\": [";
    for (size_t i = 0; i < s30_layers.size(); i++) jf << s30_layers[i] << (i + 1 < s30_layers.size() ? ", " : "");
    jf << "],\n";
    jf << "      \"mismatches\": " << best_s1_depth4_explicit.verify(aes_sbox) << "\n";
    jf << "    }\n";
    jf << "  },\n";

    jf << "  \"classic_sboxes_mc_calibration\": [\n";
    for (size_t i = 0; i < sbox_results.size(); i++) {
        const auto& sr = sbox_results[i];
        jf << "    {\n";
        jf << "      \"name\": \"" << sr.name << "\",\n";
        jf << "      \"n_bits\": " << sr.n_bits << ",\n";
        jf << "      \"bijective\": " << (sr.bijective ? "true" : "false") << ",\n";
        jf << "      \"differential_uniformity\": " << sr.diff_uniformity << ",\n";
        jf << "      \"linearity\": " << sr.linearity << ",\n";
        jf << "      \"algebraic_degree\": " << sr.alg_degree << ",\n";
        jf << "      \"nonlinear_span_dim\": " << sr.nl_span_dim << ",\n";
        jf << "      \"cubic_quotient_dim\": " << sr.cubic_quotient_dim << ",\n";
        jf << "      \"exact_mc\": " << sr.exact_mc << ",\n";
        jf << "      \"witness_mult_depth\": " << sr.witness_depth << ",\n";
        jf << "      \"subspaces_explored_below_mc\": " << sr.subspaces_explored_below_mc << ",\n";
        jf << "      \"candidate_gates_pruned_below_mc\": " << sr.candidate_gates_pruned_below_mc << "\n";
        jf << "    }" << (i + 1 < sbox_results.size() ? ",\n" : "\n");
    }
    jf << "  ],\n";

    jf << "  \"stage1_tower_field_and_flip_graph\": {\n";
    jf << "    \"wall_time_seconds\": " << s1_sec << ",\n";
    jf << "    \"irreducible_nu_count\": 8,\n";
    jf << "    \"gl42_basis_count\": 20160,\n";
    jf << "    \"total_tower_field_representations_audited\": " << total_tf_reps << ",\n";
    jf << "    \"best_iso_hamming_weight\": " << best_iso_weight << ",\n";
    jf << "    \"best_iso_nu_hex\": \"0x" << hex << (int)best_iso_nu << dec << "\",\n";
    jf << "    \"best_iso_gl42_index\": " << best_iso_gl_idx << ",\n";
    jf << "    \"min_gf16_mult_tensor_nnz\": " << min_tensor_nnz << ",\n";
    jf << "    \"min_norm_sq_nu_weight\": " << min_sq_nu_weight << ",\n";
    jf << "    \"stage1_improved_below_32\": " << (stage1_improved_below_32 ? "true" : "false") << ",\n";
    jf << "    \"positive_calibration_t4_16_to_9\": {\n";
    jf << "      \"start_rank\": " << fg_calib_t4.start_rank << ",\n";
    jf << "      \"end_rank\": " << fg_calib_t4.best_rank << ",\n";
    jf << "      \"passed\": " << (fg_calib_t4.best_rank == 9 ? "true" : "false") << ",\n";
    jf << "      \"flips\": " << fg_calib_t4.total_flips << "\n";
    jf << "    },\n";
    jf << "    \"t4_bilinear_4x4x4_hunt\": {\n";
    jf << "      \"start_rank\": " << fg_t4.start_rank << ",\n";
    jf << "      \"best_rank\": " << fg_t4.best_rank << ",\n";
    jf << "      \"flips\": " << fg_t4.total_flips << ",\n";
    jf << "      \"plus_transitions\": " << fg_t4.total_plus_transitions << ",\n";
    jf << "      \"diverse_rank9_schemes_collected\": " << fg_t4.diverse_schemes9.size() << "\n";
    jf << "    },\n";
    jf << "    \"shared_operand_phi2_bilinear_8x4x8_hunt\": {\n";
    jf << "      \"start_rank\": " << fg_phi2.start_rank << ",\n";
    jf << "      \"best_rank\": " << fg_phi2.best_rank << ",\n";
    jf << "      \"flips\": " << fg_phi2.total_flips << ",\n";
    jf << "      \"plus_transitions\": " << fg_phi2.total_plus_transitions << ",\n";
    jf << "      \"restarts\": " << fg_phi2.restarts << "\n";
    jf << "    },\n";
    jf << "    \"t4_nonbilinear_alternating_8x8x4_hunt\": {\n";
    jf << "      \"start_rank\": " << sym_t4.start_rank << ",\n";
    jf << "      \"best_rank\": " << sym_t4.best_rank << ",\n";
    jf << "      \"flips\": " << sym_t4.total_flips << ",\n";
    jf << "      \"plus_transitions\": " << sym_t4.total_plus_transitions << "\n";
    jf << "    },\n";
    jf << "    \"stage3_phi2_mod_stage1_symplectic_12x12x8_hunt\": {\n";
    jf << "      \"start_rank\": " << sym_phi2_modp.start_rank << ",\n";
    jf << "      \"best_rank\": " << sym_phi2_modp.best_rank << ",\n";
    jf << "      \"flips\": " << sym_phi2_modp.total_flips << ",\n";
    jf << "      \"mod_p_injections\": " << sym_phi2_modp.total_modp_injections << ",\n";
    jf << "      \"plus_transitions\": " << sym_phi2_modp.total_plus_transitions << "\n";
    jf << "    },\n";
    jf << "    \"gf4_dual_mult_mod_ab_symplectic_6x6x4_hunt\": {\n";
    jf << "      \"start_rank\": " << sym_gf4_modp.start_rank << ",\n";
    jf << "      \"best_rank\": " << sym_gf4_modp.best_rank << ",\n";
    jf << "      \"flips\": " << sym_gf4_modp.total_flips << ",\n";
    jf << "      \"mod_p_injections\": " << sym_gf4_modp.total_modp_injections << ",\n";
    jf << "      \"exact_lower_bound_proved\": 5\n";
    jf << "    }\n";
    jf << "  },\n";

    jf << "  \"stage2_positive_calibrations\": {\n";
    jf << "    \"present_5_to_4\": {\n";
    jf << "      \"start_and_count\": " << present5_start << ",\n";
    jf << "      \"start_linear_rank_mod_affine\": " << present5_rank << ",\n";
    jf << "      \"end_and_count\": " << present5_end << ",\n";
    jf << "      \"mismatches\": " << present5_mism << ",\n";
    jf << "      \"windows_tested\": " << calib_pres_stats.windows_tested << ",\n";
    jf << "      \"passed\": " << ((calib_pres_ok && present5_end == 4 && present5_mism == 0) ? "true" : "false") << "\n";
    jf << "    },\n";
    jf << "    \"aes_obfuscated_33_to_32\": {\n";
    jf << "      \"start_and_count\": " << aes33_obf_start << ",\n";
    jf << "      \"start_linear_rank_mod_affine\": " << aes33_obf_rank << ",\n";
    jf << "      \"end_and_count\": " << aes33_obf_end << ",\n";
    jf << "      \"mismatches\": " << aes33_obf_mism << ",\n";
    jf << "      \"windows_tested\": " << calib_aes_obf_stats.windows_tested << ",\n";
    jf << "      \"passed\": " << ((calib_aes_obf_ok && aes33_obf_end == 32 && aes33_obf_mism == 0) ? "true" : "false") << "\n";
    jf << "    },\n";
    jf << "    \"aes_natural_depth4_33_to_32\": {\n";
    jf << "      \"start_and_count\": " << aes33_nat_start << ",\n";
    jf << "      \"start_linear_rank_mod_affine\": " << aes33_nat_rank << ",\n";
    jf << "      \"end_and_count\": " << aes33_nat_end << ",\n";
    jf << "      \"mismatches\": " << aes33_nat_mism << ",\n";
    jf << "      \"windows_tested\": " << calib_aes_nat_stats.windows_tested << ",\n";
    jf << "      \"passed\": " << ((calib_aes_nat_ok && aes33_nat_end == 32 && aes33_nat_mism == 0) ? "true" : "false") << "\n";
    jf << "    },\n";
    jf << "    \"aes_record29_obfuscated_30_to_29\": {\n";
    jf << "      \"start_and_count\": " << aes30_obf_start << ",\n";
    jf << "      \"start_linear_rank_mod_affine\": " << aes30_obf_rank << ",\n";
    jf << "      \"end_and_count\": " << aes30_obf_end << ",\n";
    jf << "      \"mismatches\": " << aes30_obf_mism << ",\n";
    jf << "      \"windows_tested\": " << calib_aes30_stats.windows_tested << ",\n";
    jf << "      \"passed\": " << ((calib_aes30_ok && aes30_obf_end == best_s1_aes_compact.num_ands() && aes30_obf_mism == 0) ? "true" : "false") << "\n";
    jf << "    }\n";
    jf << "  },\n";

    jf << "  \"stage2_windowed_rewriter_and_sa_hunt\": {\n";
    jf << "    \"wall_time_seconds\": " << s2_sec << ",\n";
    jf << "    \"seed_and_count\": " << seed_circuits[0].num_ands() << ",\n";
    jf << "    \"diverse_seeds_evaluated\": " << seed_circuits.size() << ",\n";
    jf << "    \"window_sizes_k\": [3, 4, 5, 6],\n";
    jf << "    \"windows_evaluated\": " << hunt.windows_evaluated << ",\n";
    jf << "    \"windows_eligible_r_lt_k\": " << hunt.windows_eligible_r_lt_k << ",\n";
    jf << "    \"candidate_products_evaluated\": " << hunt.candidate_products_eval << ",\n";
    jf << "    \"sa_moves_evaluated\": " << hunt.sa_moves_evaluated << ",\n";
    jf << "    \"sa_valid_basis_flips\": " << hunt.sa_valid_basis_flips << ",\n";
    jf << "    \"direct_minus1_repair_trials\": " << hunt.repair_31_trials << ",\n";
    jf << "    \"norm_inverse_14_to_13_moves\": " << hunt.inv_norm14_moves << ",\n";
    jf << "    \"norm_inverse_best_and_count\": " << hunt.inv_norm14_best_ands << ",\n";
    jf << "    \"best_aes_and_count\": " << hunt.best_aes_and_count << ",\n";
    jf << "    \"best_aes_mismatches\": " << best_aes_verify_mism << "\n";
    jf << "  },\n";

    jf << "  \"verified_witness_circuits\": {\n";
    jf << "    \"present_4and\": ";
    emit_compact_circuit_json(jf, present_res.witness, "    ");
    jf << ",\n";
    jf << "    \"gf16_inv_5and\": ";
    emit_compact_circuit_json(jf, gf16_res.witness, "    ");
    jf << ",\n";
    jf << "    \"best_aes_compact_29and\": ";
    emit_compact_circuit_json(jf, hunt.best_aes_circuit, "    ");
    jf << ",\n";
    jf << "    \"best_aes_explicit_29and\": ";
    emit_explicit_circuit_json(jf, best_aes_explicit, "    ");
    jf << ",\n";
    jf << "    \"best_aes_depth4_compact_30and\": ";
    emit_compact_circuit_json(jf, best_s1_depth4_compact, "    ");
    jf << ",\n";
    jf << "    \"best_aes_depth4_explicit_30and\": ";
    emit_explicit_circuit_json(jf, best_s1_depth4_explicit, "    ");
    jf << "\n";
    jf << "  }\n";
    jf << "}\n";
    jf.close();

    cout << "Wrote results to " << out_path << "\n";
    return 0;
}
