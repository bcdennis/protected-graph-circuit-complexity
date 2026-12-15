// Standalone C++20 Kauers-Moosbauer F_2 Flip-Graph Search Engine for 2x2 and 3x3 Matrix Multiplication
// Compile: g++ -O3 -std=c++20 -fopenmp flip_graph_3x3.cpp -o /tmp/flip_graph_3x3
// Run:     OMP_NUM_THREADS=10 /tmp/flip_graph_3x3 --seconds 105 --out matmul_3x3_results.json

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace km {

// ---------------------------------------------------------------------------
// Fast deterministic-seedable xoshiro256** PRNG
// ---------------------------------------------------------------------------
struct Rng {
    uint64_t s[4];

    explicit Rng(uint64_t seed) {
        auto splitmix64 = [](uint64_t& x) {
            uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            return z ^ (z >> 31);
        };
        for (int i = 0; i < 4; ++i) s[i] = splitmix64(seed);
    }

    static inline uint64_t rotl(uint64_t x, int k) {
        return (x << k) | (x >> (64 - k));
    }

    inline uint64_t next() {
        const uint64_t result = rotl(s[1] * 5, 7) * 9;
        const uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return result;
    }

    inline uint32_t bound(uint32_t n) {
        return static_cast<uint32_t>(((__uint128_t)next() * n) >> 64);
    }

    inline int range(int lo, int hi) {
        return lo + static_cast<int>(bound(static_cast<uint32_t>(hi - lo + 1)));
    }
};

// ---------------------------------------------------------------------------
// 3x3 F_2 matrix algebra (9-bit row-major bitmask: bit 3*r + c)
// ---------------------------------------------------------------------------
constexpr uint16_t ID3 = (1u << 0) | (1u << 4) | (1u << 8);

inline uint16_t mat3_transpose(uint16_t a) {
    uint16_t t = 0;
    for (int r = 0; r < 3; ++r) {
        for (int c = 0; c < 3; ++c) {
            if ((a >> (3 * r + c)) & 1u) {
                t |= static_cast<uint16_t>(1u << (3 * c + r));
            }
        }
    }
    return t;
}

inline uint16_t mat3_mul(uint16_t a, uint16_t b) {
    const uint16_t b0 = b & 7u;
    const uint16_t b1 = (b >> 3) & 7u;
    const uint16_t b2 = (b >> 6) & 7u;
    uint16_t res = 0;
    for (int r = 0; r < 3; ++r) {
        uint16_t ar = (a >> (3 * r)) & 7u;
        uint16_t rr = 0;
        if (ar & 1u) rr ^= b0;
        if (ar & 2u) rr ^= b1;
        if (ar & 4u) rr ^= b2;
        res |= static_cast<uint16_t>(rr << (3 * r));
    }
    return res;
}

inline uint8_t mat3_rank_compute(uint16_t a) {
    uint8_t rows[3] = {
        static_cast<uint8_t>(a & 7u),
        static_cast<uint8_t>((a >> 3) & 7u),
        static_cast<uint8_t>((a >> 6) & 7u),
    };
    uint8_t rk = 0;
    for (int col = 0; col < 3; ++col) {
        int piv = -1;
        for (int r = rk; r < 3; ++r) {
            if ((rows[r] >> col) & 1u) {
                piv = r;
                break;
            }
        }
        if (piv == -1) continue;
        std::swap(rows[rk], rows[piv]);
        for (int r = rk + 1; r < 3; ++r) {
            if ((rows[r] >> col) & 1u) rows[r] ^= rows[rk];
        }
        ++rk;
    }
    return rk;
}

struct Mat3Tables {
    uint8_t rank[512]{};
    uint16_t trans[512]{};
    uint16_t gl[168]{};
    uint16_t gl_inv[168]{};
    uint16_t gl_inv_t[168]{};
    uint16_t gl_t[168]{};

    Mat3Tables() {
        int rk_counts[4] = {0, 0, 0, 0};
        int gl_idx = 0;

        for (uint16_t m = 0; m < 512; ++m) {
            rank[m] = mat3_rank_compute(m);
            trans[m] = mat3_transpose(m);
            rk_counts[rank[m]]++;
            if (rank[m] == 3) {
                gl[gl_idx] = m;
                gl_t[gl_idx] = trans[m];
                gl_idx++;
            }
        }
        assert(rk_counts[0] == 1);
        assert(rk_counts[1] == 49);
        assert(rk_counts[2] == 294);
        assert(rk_counts[3] == 168);
        assert(gl_idx == 168);

        for (int i = 0; i < 168; ++i) {
            uint16_t inv = 0;
            for (int j = 0; j < 168; ++j) {
                if (mat3_mul(gl[i], gl[j]) == ID3) {
                    inv = gl[j];
                    break;
                }
            }
            assert(inv != 0);
            assert(mat3_mul(inv, gl[i]) == ID3);
            gl_inv[i] = inv;
            gl_inv_t[i] = trans[inv];
        }
    }
};

static const Mat3Tables T3;

// ---------------------------------------------------------------------------
// Bilinear scheme representation over F_2 (n = 2 or n = 3, r <= 31)
// ---------------------------------------------------------------------------
constexpr int MAX_TERMS = 31;

struct Scheme {
    int dim = 3; // 2 or 3
    int r = 0;
    uint16_t f[3][MAX_TERMS]{}; // f[0]=U, f[1]=V, f[2]=W
    uint32_t occ[3][512]{};

    void clear(int d) {
        dim = d;
        r = 0;
        std::memset(f, 0, sizeof(f));
        std::memset(occ, 0, sizeof(occ));
    }

    void rebuild_occ() {
        const int max_val = 1 << (dim * dim);
        for (int m = 0; m < 3; ++m) {
            std::memset(occ[m], 0, static_cast<size_t>(max_val) * sizeof(uint32_t));
        }
        for (int t = 0; t < r; ++t) {
            uint32_t bit = 1u << t;
            occ[0][f[0][t]] |= bit;
            occ[1][f[1][t]] |= bit;
            occ[2][f[2][t]] |= bit;
        }
    }

    inline void add_term(uint16_t u, uint16_t v, uint16_t w) {
        assert(r < MAX_TERMS);
        uint32_t bit = 1u << r;
        f[0][r] = u;
        f[1][r] = v;
        f[2][r] = w;
        occ[0][u] |= bit;
        occ[1][v] |= bit;
        occ[2][w] |= bit;
        ++r;
    }

    inline void set_factor(int m, int idx, uint16_t new_val) {
        uint16_t old_val = f[m][idx];
        if (old_val == new_val) return;
        uint32_t bit = 1u << idx;
        occ[m][old_val] &= ~bit;
        f[m][idx] = new_val;
        occ[m][new_val] |= bit;
    }

    inline void remove_term(int idx) {
        int last = r - 1;
        uint32_t bit_idx = 1u << idx;
        uint32_t bit_last = 1u << last;
        for (int m = 0; m < 3; ++m) {
            occ[m][f[m][idx]] &= ~bit_idx;
        }
        if (idx != last) {
            for (int m = 0; m < 3; ++m) {
                uint16_t val = f[m][last];
                occ[m][val] &= ~bit_last;
                f[m][idx] = val;
                occ[m][val] |= bit_idx;
            }
        }
        --r;
    }

    // Apply directed Flip(i, j, mode): assumes f[mode][i] == f[mode][j] and i != j.
    // Over F_2:
    //   m1 = (mode+1)%3, m2 = (mode+2)%3
    //   f[m1][i] ^= f[m1][j];
    //   f[m2][j] ^= f[m2][i];
    inline void apply_flip(int i, int j, int mode) {
        int m1 = (mode == 2) ? 0 : (mode + 1);
        int m2 = (m1 == 2) ? 0 : (m1 + 1);
        uint16_t new_a = f[m1][i] ^ f[m1][j];
        uint16_t new_b = f[m2][j] ^ f[m2][i];
        set_factor(m1, i, new_a);
        set_factor(m2, j, new_b);
    }

    bool check_occ_consistent() const {
        const int max_val = 1 << (dim * dim);
        for (int m = 0; m < 3; ++m) {
            uint32_t expected[512]{};
            for (int t = 0; t < r; ++t) {
                expected[f[m][t]] |= (1u << t);
            }
            for (int v = 0; v < max_val; ++v) {
                if (occ[m][v] != expected[v]) return false;
            }
        }
        return true;
    }
};

// ---------------------------------------------------------------------------
// Independent Exact Tensor Verifiers (O(1)-bitmask AND explicit 6-loop)
// ---------------------------------------------------------------------------
// Checks ALL N^3 coordinates (64 for 2x2, 729 for 3x3):
//   sum_{t < r} U_t[i,j] V_t[k,l] W_t[p,q] == (i == p && j == k && l == q) (mod 2)
inline bool verify_tensor_fast(const Scheme& s) {
    const int n = s.dim;
    const int N = n * n;
    uint32_t Ub[9]{}, Vb[9]{}, Wb[9]{};
    for (int t = 0; t < s.r; ++t) {
        uint32_t bit = 1u << t;
        uint16_t u = s.f[0][t], v = s.f[1][t], w = s.f[2][t];
        for (int a = 0; a < N; ++a) {
            if ((u >> a) & 1u) Ub[a] |= bit;
            if ((v >> a) & 1u) Vb[a] |= bit;
            if ((w >> a) & 1u) Wb[a] |= bit;
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            const uint32_t ua = Ub[n * i + j];
            for (int k = 0; k < n; ++k) {
                for (int l = 0; l < n; ++l) {
                    const uint32_t uv = ua & Vb[n * k + l];
                    for (int p = 0; p < n; ++p) {
                        for (int q = 0; q < n; ++q) {
                            const int got = std::popcount(uv & Wb[n * p + q]) & 1;
                            const int exp = (i == p && j == k && l == q) ? 1 : 0;
                            if (got != exp) return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

// Completely independent scalar brute-force checker over all n^6 coordinates
bool verify_tensor_bruteforce(const Scheme& s) {
    const int n = s.dim;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int a = n * i + j;
            for (int k = 0; k < n; ++k) {
                for (int l = 0; l < n; ++l) {
                    int b = n * k + l;
                    for (int p = 0; p < n; ++p) {
                        for (int q = 0; q < n; ++q) {
                            int c = n * p + q;
                            int acc = 0;
                            for (int t = 0; t < s.r; ++t) {
                                int u = (s.f[0][t] >> a) & 1;
                                int v = (s.f[1][t] >> b) & 1;
                                int w = (s.f[2][t] >> c) & 1;
                                acc ^= (u & v & w);
                            }
                            int exp = (i == p && j == k && l == q) ? 1 : 0;
                            if (acc != exp) return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

// ---------------------------------------------------------------------------
// Standard Schemes: Naive 2x2 (r=8), Naive 3x3 (r=27), Laderman 3x3 (r=23)
// ---------------------------------------------------------------------------
Scheme make_naive(int n) {
    Scheme s;
    s.clear(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            for (int k = 0; k < n; ++k) {
                uint16_t u = static_cast<uint16_t>(1u << (n * i + j));
                uint16_t v = static_cast<uint16_t>(1u << (n * j + k));
                uint16_t w = static_cast<uint16_t>(1u << (n * i + k));
                s.add_term(u, v, w);
            }
        }
    }
    return s;
}

inline uint16_t b3(int r1, int c1) {
    return static_cast<uint16_t>(1u << (3 * (r1 - 1) + (c1 - 1)));
}

// Exact Laderman (1976) 23-multiplication 3x3 scheme reduced mod 2
Scheme make_laderman_23() {
    Scheme s;
    s.clear(3);

    uint16_t U[23]{}, V[23]{}, W[23]{};

    U[0]  = b3(1,1) | b3(1,2) | b3(1,3) | b3(2,1) | b3(2,2) | b3(3,2) | b3(3,3);
    U[1]  = b3(1,1) | b3(2,1);
    U[2]  = b3(2,2);
    U[3]  = b3(1,1) | b3(2,1) | b3(2,2);
    U[4]  = b3(2,1) | b3(2,2);
    U[5]  = b3(1,1);
    U[6]  = b3(1,1) | b3(3,1) | b3(3,2);
    U[7]  = b3(1,1) | b3(3,1);
    U[8]  = b3(3,1) | b3(3,2);
    U[9]  = b3(1,1) | b3(1,2) | b3(1,3) | b3(2,2) | b3(2,3) | b3(3,1) | b3(3,2);
    U[10] = b3(3,2);
    U[11] = b3(1,3) | b3(3,2) | b3(3,3);
    U[12] = b3(1,3) | b3(3,3);
    U[13] = b3(1,3);
    U[14] = b3(3,2) | b3(3,3);
    U[15] = b3(1,3) | b3(2,2) | b3(2,3);
    U[16] = b3(1,3) | b3(2,3);
    U[17] = b3(2,2) | b3(2,3);
    U[18] = b3(1,2);
    U[19] = b3(2,3);
    U[20] = b3(2,1);
    U[21] = b3(3,1);
    U[22] = b3(3,3);

    V[0]  = b3(2,2);
    V[1]  = b3(1,2) | b3(2,2);
    V[2]  = b3(1,1) | b3(1,2) | b3(2,1) | b3(2,2) | b3(2,3) | b3(3,1) | b3(3,3);
    V[3]  = b3(1,1) | b3(1,2) | b3(2,2);
    V[4]  = b3(1,1) | b3(1,2);
    V[5]  = b3(1,1);
    V[6]  = b3(1,1) | b3(1,3) | b3(2,3);
    V[7]  = b3(1,3) | b3(2,3);
    V[8]  = b3(1,1) | b3(1,3);
    V[9]  = b3(2,3);
    V[10] = b3(1,1) | b3(1,3) | b3(2,1) | b3(2,2) | b3(2,3) | b3(3,1) | b3(3,2);
    V[11] = b3(2,2) | b3(3,1) | b3(3,2);
    V[12] = b3(2,2) | b3(3,2);
    V[13] = b3(3,1);
    V[14] = b3(3,1) | b3(3,2);
    V[15] = b3(2,3) | b3(3,1) | b3(3,3);
    V[16] = b3(2,3) | b3(3,3);
    V[17] = b3(3,1) | b3(3,3);
    V[18] = b3(2,1);
    V[19] = b3(3,2);
    V[20] = b3(1,3);
    V[21] = b3(1,2);
    V[22] = b3(3,3);

    auto add_c = [&](int r1, int c1, std::initializer_list<int> prods) {
        uint16_t mask = b3(r1, c1);
        for (int p : prods) W[p - 1] |= mask;
    };
    add_c(1, 1, {6, 14, 19});
    add_c(1, 2, {1, 4, 5, 6, 12, 14, 15});
    add_c(1, 3, {6, 7, 9, 10, 14, 16, 18});
    add_c(2, 1, {2, 3, 4, 6, 14, 16, 17});
    add_c(2, 2, {2, 4, 5, 6, 20});
    add_c(2, 3, {14, 16, 17, 18, 21});
    add_c(3, 1, {6, 7, 8, 11, 12, 13, 14});
    add_c(3, 2, {12, 13, 14, 15, 22});
    add_c(3, 3, {6, 7, 8, 9, 23});

    for (int t = 0; t < 23; ++t) {
        s.add_term(U[t], V[t], W[t]);
    }
    return s;
}

// ---------------------------------------------------------------------------
// Exact GL(3,2)^3 rtimes S_3 Symmetry Group Action on 3x3 Schemes
//   (P, Q, R) in GL(3,2)^3:
//     U' = P^T * U * Q^{-T},  V' = Q^T * V * R^{-T},  W' = P^{-1} * W * R
//   s in S_3 (order 6, including transpose-reversal):
//     0: (U,   V,   W  )   [e]
//     1: (V,   W^T, U^T)   [sigma]
//     2: (W^T, U,   V^T)   [sigma^2]
//     3: (V^T, U^T, W^T)   [tau]
//     4: (W,   V^T, U  )   [tau*sigma]
//     5: (U^T, W,   V  )   [tau*sigma^2]
// ---------------------------------------------------------------------------
Scheme apply_symmetry(const Scheme& in, int p_idx, int q_idx, int r_idx, int s_idx) {
    assert(in.dim == 3);
    Scheme out;
    out.clear(3);

    const uint16_t Pt    = T3.gl_t[p_idx];
    const uint16_t QinvT = T3.gl_inv_t[q_idx];
    const uint16_t Qt    = T3.gl_t[q_idx];
    const uint16_t RinvT = T3.gl_inv_t[r_idx];
    const uint16_t Pinv  = T3.gl_inv[p_idx];
    const uint16_t R     = T3.gl[r_idx];

    for (int t = 0; t < in.r; ++t) {
        uint16_t u = mat3_mul(mat3_mul(Pt, in.f[0][t]), QinvT);
        uint16_t v = mat3_mul(mat3_mul(Qt, in.f[1][t]), RinvT);
        uint16_t w = mat3_mul(mat3_mul(Pinv, in.f[2][t]), R);

        uint16_t nu, nv, nw;
        switch (s_idx) {
            case 0: nu = u;            nv = v;            nw = w;            break;
            case 1: nu = v;            nv = T3.trans[w];  nw = T3.trans[u];  break;
            case 2: nu = T3.trans[w];  nv = u;            nw = T3.trans[v];  break;
            case 3: nu = T3.trans[v];  nv = T3.trans[u];  nw = T3.trans[w];  break;
            case 4: nu = w;            nv = T3.trans[v];  nw = u;            break;
            case 5: nu = T3.trans[u];  nv = w;            nw = v;            break;
            default: nu = u; nv = v; nw = w; break;
        }
        out.add_term(nu, nv, nw);
    }
    return out;
}

Scheme random_orbit_jump(const Scheme& in, Rng& rng) {
    int p = rng.range(0, 167);
    int q = rng.range(0, 167);
    int r = rng.range(0, 167);
    int s = rng.range(0, 5);
    Scheme out = apply_symmetry(in, p, q, r, s);
    for (int i = out.r - 1; i > 0; --i) {
        int j = rng.range(0, i);
        if (i != j) {
            for (int m = 0; m < 3; ++m) std::swap(out.f[m][i], out.f[m][j]);
        }
    }
    out.rebuild_occ();
    return out;
}

// ---------------------------------------------------------------------------
// Exact GL(3,2)^3 rtimes S_3-Invariant Fingerprint (zero false distinctions!)
// ---------------------------------------------------------------------------
struct ModeInvariant {
    uint16_t distinct_cnt = 0;
    uint16_t eq_pairs = 0;
    uint16_t xor3_triples = 0;
    uint16_t sum_rk1 = 0;
    uint16_t sum_rk2 = 0;
    uint16_t sum_rk3 = 0;

    auto operator<=>(const ModeInvariant&) const = default;
};

struct InvariantSig {
    uint8_t rank = 0;
    std::array<ModeInvariant, 3> modes{};
    // Canonical sorted per-term tuples for r <= 24: (rk_m0, rk_m1, rk_m2, deg_m0, deg_m1, deg_m2)
    std::array<uint32_t, 24> terms{};

    auto operator<=>(const InvariantSig&) const = default;
};

InvariantSig compute_invariant(const Scheme& s) {
    assert(s.dim == 3 && s.r <= 24);
    ModeInvariant raw_modes[3]{};
    uint8_t rk[3][24]{};
    uint8_t deg[3][24]{};

    for (int m = 0; m < 3; ++m) {
        ModeInvariant mi{};
        uint32_t seen_terms = 0;
        for (int i = 0; i < s.r; ++i) {
            uint16_t val = s.f[m][i];
            rk[m][i] = T3.rank[val];
            uint32_t mask = s.occ[m][val];
            int cnt = std::popcount(mask);
            deg[m][i] = static_cast<uint8_t>(cnt - 1);
            if (!(seen_terms & (1u << i))) {
                seen_terms |= mask;
                mi.distinct_cnt++;
                mi.eq_pairs += static_cast<uint16_t>(cnt * (cnt - 1) / 2);
            }
        }
        for (int i = 0; i < s.r; ++i) {
            uint16_t fi = s.f[m][i];
            for (int j = i + 1; j < s.r; ++j) {
                uint16_t x = fi ^ s.f[m][j];
                uint8_t xrk = T3.rank[x];
                if (xrk == 1) mi.sum_rk1++;
                else if (xrk == 2) mi.sum_rk2++;
                else if (xrk == 3) mi.sum_rk3++;
                if (j + 1 < s.r) {
                    uint32_t above = s.occ[m][x] & (~0u << (j + 1));
                    mi.xor3_triples += static_cast<uint16_t>(std::popcount(above));
                }
            }
        }
        raw_modes[m] = mi;
    }

    constexpr int S3_PERMS[6][3] = {
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    };

    InvariantSig best{};
    bool has_best = false;
    for (int p = 0; p < 6; ++p) {
        int m0 = S3_PERMS[p][0];
        int m1 = S3_PERMS[p][1];
        int m2 = S3_PERMS[p][2];

        InvariantSig cand{};
        cand.rank = static_cast<uint8_t>(s.r);
        cand.modes[0] = raw_modes[m0];
        cand.modes[1] = raw_modes[m1];
        cand.modes[2] = raw_modes[m2];
        for (int t = 0; t < s.r; ++t) {
            uint32_t code = (static_cast<uint32_t>(rk[m0][t]) << 20)
                          | (static_cast<uint32_t>(rk[m1][t]) << 18)
                          | (static_cast<uint32_t>(rk[m2][t]) << 16)
                          | (static_cast<uint32_t>(deg[m0][t]) << 10)
                          | (static_cast<uint32_t>(deg[m1][t]) << 5)
                          | (static_cast<uint32_t>(deg[m2][t]));
            cand.terms[t] = code;
        }
        std::sort(cand.terms.begin(), cand.terms.begin() + s.r);
        if (!has_best || cand < best) {
            best = cand;
            has_best = true;
        }
    }
    return best;
}

// Coarser rank-triple-only multiset signature (exact count of distinct rank profiles)
std::array<uint8_t, 10> extract_rank_triple_profile(const InvariantSig& sig) {
    // 10 unordered triples from {1,2,3}:
    // 0:111, 1:112, 2:113, 3:122, 4:123, 5:133, 6:222, 7:223, 8:233, 9:333
    std::array<uint8_t, 10> prof{};
    for (int t = 0; t < sig.rank; ++t) {
        uint32_t code = sig.terms[t];
        int a = (code >> 20) & 3;
        int b = (code >> 18) & 3;
        int c = (code >> 16) & 3;
        if (a > b) std::swap(a, b);
        if (b > c) std::swap(b, c);
        if (a > b) std::swap(a, b);
        int idx = 0;
        if (a == 1 && b == 1 && c == 1) idx = 0;
        else if (a == 1 && b == 1 && c == 2) idx = 1;
        else if (a == 1 && b == 1 && c == 3) idx = 2;
        else if (a == 1 && b == 2 && c == 2) idx = 3;
        else if (a == 1 && b == 2 && c == 3) idx = 4;
        else if (a == 1 && b == 3 && c == 3) idx = 5;
        else if (a == 2 && b == 2 && c == 2) idx = 6;
        else if (a == 2 && b == 2 && c == 3) idx = 7;
        else if (a == 2 && b == 3 && c == 3) idx = 8;
        else idx = 9;
        prof[idx]++;
    }
    return prof;
}

uint64_t hash_invariant(const InvariantSig& sig) {
    uint64_t h = 0xcbf29ce484222325ULL;
    auto mix = [&](uint64_t v) {
        h ^= v;
        h *= 0x100000001b3ULL;
    };
    mix(sig.rank);
    for (int m = 0; m < 3; ++m) {
        mix(sig.modes[m].distinct_cnt);
        mix(sig.modes[m].eq_pairs);
        mix(sig.modes[m].xor3_triples);
        mix(sig.modes[m].sum_rk1);
        mix(sig.modes[m].sum_rk2);
        mix(sig.modes[m].sum_rk3);
    }
    for (int t = 0; t < sig.rank; ++t) {
        mix(sig.terms[t]);
    }
    return h;
}

struct InvariantHash {
    size_t operator()(const InvariantSig& sig) const noexcept {
        return static_cast<size_t>(hash_invariant(sig));
    }
};

// ---------------------------------------------------------------------------
// Reductions:
//   1. Zero-factor deletion
//   2. 2-factor collision merge (U,V / U,W / V,W)
//   3. General k-term shared-factor slice-rank reduction (exact F_2 rank-1
//      peeling — catches all 3-term linear dependencies AND general k-term drops!)
// ---------------------------------------------------------------------------
inline bool check_bucket_reducible(const Scheme& s, int m, uint16_t shared_val) {
    uint32_t bucket = s.occ[m][shared_val];
    int bsz = std::popcount(bucket);
    if (bsz < 3) return false;
    const int N = s.dim * s.dim;
    int m1 = (m == 2) ? 0 : (m + 1);
    int m2 = (m1 == 2) ? 0 : (m1 + 1);

    uint16_t row[9]{};
    uint32_t tmp = bucket;
    while (tmp) {
        int t = std::countr_zero(tmp);
        tmp &= tmp - 1;
        uint16_t a = s.f[m1][t];
        uint16_t b = s.f[m2][t];
        while (a) {
            int rbit = std::countr_zero(a);
            a &= a - 1;
            row[rbit] ^= b;
        }
    }
    int rk = 0;
    for (int p = 0; p < N; ++p) {
        if (row[p] == 0) continue;
        if (rk >= bsz) return false;
        uint16_t w = row[p];
        int q = std::countr_zero(w);
        for (int x = p + 1; x < N; ++x) {
            if ((row[x] >> q) & 1u) row[x] ^= w;
        }
        ++rk;
    }
    return rk < bsz;
}

int reduce_direct(Scheme& s) {
    int total_dropped = 0;
    const int N = s.dim * s.dim;

    bool changed = true;
    while (changed) {
        changed = false;

        // 1. Drop zero factors
        for (int i = 0; i < s.r; ) {
            if (s.f[0][i] == 0 || s.f[1][i] == 0 || s.f[2][i] == 0) {
                s.remove_term(i);
                ++total_dropped;
                changed = true;
            } else {
                ++i;
            }
        }
        if (changed) continue;

        // 2. 2-factor collision merge (O(1) per term via occ bitmask)
        for (int i = 0; i < s.r && !changed; ++i) {
            uint32_t self = 1u << i;
            uint32_t m01 = (s.occ[0][s.f[0][i]] & s.occ[1][s.f[1][i]]) & ~self;
            if (m01) {
                int j = std::countr_zero(m01);
                s.set_factor(2, i, s.f[2][i] ^ s.f[2][j]);
                s.remove_term(j);
                ++total_dropped;
                changed = true;
                break;
            }
            uint32_t m02 = (s.occ[0][s.f[0][i]] & s.occ[2][s.f[2][i]]) & ~self;
            if (m02) {
                int j = std::countr_zero(m02);
                s.set_factor(1, i, s.f[1][i] ^ s.f[1][j]);
                s.remove_term(j);
                ++total_dropped;
                changed = true;
                break;
            }
            uint32_t m12 = (s.occ[1][s.f[1][i]] & s.occ[2][s.f[2][i]]) & ~self;
            if (m12) {
                int j = std::countr_zero(m12);
                s.set_factor(0, i, s.f[0][i] ^ s.f[0][j]);
                s.remove_term(j);
                ++total_dropped;
                changed = true;
                break;
            }
        }
        if (changed) continue;

        // 3. Shared-factor bucket of size >= 3: exact F_2 rank-1 slice peeling
        for (int m = 0; m < 3 && !changed; ++m) {
            int m1 = (m == 2) ? 0 : (m + 1);
            int m2 = (m1 == 2) ? 0 : (m1 + 1);
            uint32_t visited = 0;
            for (int i = 0; i < s.r && !changed; ++i) {
                if (visited & (1u << i)) continue;
                uint16_t shared_val = s.f[m][i];
                uint32_t bucket = s.occ[m][shared_val];
                visited |= bucket;
                int bsz = std::popcount(bucket);
                if (bsz < 3) continue;

                uint16_t row[9]{};
                uint32_t tmp = bucket;
                while (tmp) {
                    int t = std::countr_zero(tmp);
                    tmp &= tmp - 1;
                    uint16_t a = s.f[m1][t];
                    uint16_t b = s.f[m2][t];
                    while (a) {
                        int rbit = std::countr_zero(a);
                        a &= a - 1;
                        row[rbit] ^= b;
                    }
                }

                uint16_t out_a[9]{}, out_b[9]{};
                int peeled = 0;
                for (int p = 0; p < N; ++p) {
                    if (row[p] == 0) continue;
                    if (peeled >= bsz) {
                        peeled = bsz;
                        break;
                    }
                    uint16_t w = row[p];
                    int q = std::countr_zero(w);
                    uint16_t v = 0;
                    for (int x = p; x < N; ++x) {
                        if ((row[x] >> q) & 1u) {
                            v |= static_cast<uint16_t>(1u << x);
                            row[x] ^= w;
                        }
                    }
                    out_a[peeled] = v;
                    out_b[peeled] = w;
                    ++peeled;
                }

                if (peeled < bsz) {
                    int idxs[MAX_TERMS];
                    int k = 0;
                    uint32_t btmp = bucket;
                    while (btmp) {
                        idxs[k++] = std::countr_zero(btmp);
                        btmp &= btmp - 1;
                    }
                    for (int c = 0; c < peeled; ++c) {
                        s.set_factor(m1, idxs[c], out_a[c]);
                        s.set_factor(m2, idxs[c], out_b[c]);
                    }
                    for (int c = bsz - 1; c >= peeled; --c) {
                        s.remove_term(idxs[c]);
                        ++total_dropped;
                    }
                    changed = true;
                    break;
                }
            }
        }
    }
    return total_dropped;
}

// ---------------------------------------------------------------------------
// Flip Enumeration & O(1)-Bitmask 1-Flip Reduction Detection
// ---------------------------------------------------------------------------
struct FlipMove {
    uint8_t i;
    uint8_t j;
    uint8_t mode;
};

inline bool is_reducing_flip(const Scheme& s, int i, int j, int mode) {
    int m1 = (mode == 2) ? 0 : (mode + 1);
    int m2 = (m1 == 2) ? 0 : (m1 + 1);
    uint16_t new_a = s.f[m1][i] ^ s.f[m1][j];
    uint16_t new_b = s.f[m2][j] ^ s.f[m2][i];
    if (new_a == 0 || new_b == 0) return true;

    uint32_t hit_i = ((s.occ[mode][s.f[mode][i]] | s.occ[m2][s.f[m2][i]]) & s.occ[m1][new_a]) & ~(1u << i);
    if (hit_i) return true;

    uint32_t hit_j = ((s.occ[mode][s.f[mode][j]] | s.occ[m1][s.f[m1][j]]) & s.occ[m2][new_b]) & ~(1u << j);
    if (hit_j) return true;

    return false;
}

inline int list_flips(const Scheme& s, FlipMove* all_flips, FlipMove* red_flips, int& red_count) {
    int total = 0;
    red_count = 0;
    for (int m = 0; m < 3; ++m) {
        for (int i = 0; i < s.r; ++i) {
            uint32_t peers = s.occ[m][s.f[m][i]] & ~(1u << i);
            while (peers) {
                int j = std::countr_zero(peers);
                peers &= peers - 1;
                FlipMove mv{static_cast<uint8_t>(i), static_cast<uint8_t>(j), static_cast<uint8_t>(m)};
                all_flips[total++] = mv;
                if (is_reducing_flip(s, i, j, m)) {
                    red_flips[red_count++] = mv;
                }
            }
        }
    }
    return total;
}

inline int count_directed_flips(const Scheme& s) {
    int total = 0;
    for (int m = 0; m < 3; ++m) {
        for (int i = 0; i < s.r; ++i) {
            total += std::popcount(s.occ[m][s.f[m][i]]) - 1;
        }
    }
    return total;
}

inline bool find_any_reducing_flip(const Scheme& s, FlipMove& out, Rng& rng) {
    FlipMove reds[256];
    int nred = 0;
    for (int m = 0; m < 3; ++m) {
        for (int i = 0; i < s.r; ++i) {
            uint32_t peers = s.occ[m][s.f[m][i]] & ~(1u << i);
            while (peers) {
                int j = std::countr_zero(peers);
                peers &= peers - 1;
                if (is_reducing_flip(s, i, j, m)) {
                    if (nred < 256) reds[nred++] = {static_cast<uint8_t>(i), static_cast<uint8_t>(j), static_cast<uint8_t>(m)};
                }
            }
        }
    }
    if (nred == 0) return false;
    out = reds[rng.bound(static_cast<uint32_t>(nred))];
    return true;
}

int reduce_greedy(Scheme& s, Rng& rng, uint64_t& flips_counter, uint64_t& reductions_counter) {
    int start_r = s.r;
    int dropped = reduce_direct(s);
    if (dropped > 0) reductions_counter += static_cast<uint64_t>(dropped);

    FlipMove mv;
    while (find_any_reducing_flip(s, mv, rng)) {
        s.apply_flip(mv.i, mv.j, mv.mode);
        ++flips_counter;
        int d = reduce_direct(s);
        if (d > 0) reductions_counter += static_cast<uint64_t>(d);
        else break;
    }
    return start_r - s.r;
}

// Depth-2 reduction probe: checks every flip f1 for immediate 3+-term slice reduction OR 2nd-flip reduction
bool try_depth2_reduction(Scheme& s, Rng& rng, uint64_t& flips_counter, uint64_t& reductions_counter) {
    FlipMove all_flips[1024], red_flips[256];
    int nred = 0;
    int nall = list_flips(s, all_flips, red_flips, nred);
    if (nred > 0) {
        FlipMove mv = red_flips[rng.bound(static_cast<uint32_t>(nred))];
        s.apply_flip(mv.i, mv.j, mv.mode);
        ++flips_counter;
        int d = reduce_direct(s);
        if (d > 0) reductions_counter += static_cast<uint64_t>(d);
        return d > 0;
    }

    for (int idx = 0; idx < nall; ++idx) {
        const FlipMove f1 = all_flips[idx];
        int m1 = (f1.mode == 2) ? 0 : (f1.mode + 1);
        int m2 = (m1 == 2) ? 0 : (m1 + 1);
        uint16_t old_a = s.f[m1][f1.i];
        uint16_t old_b = s.f[m2][f1.j];

        s.apply_flip(f1.i, f1.j, f1.mode);

        // Check if f1 created a reducible >=3-term shared-factor slice
        if (check_bucket_reducible(s, m1, s.f[m1][f1.i]) || check_bucket_reducible(s, m2, s.f[m2][f1.j])) {
            ++flips_counter;
            int d = reduce_direct(s);
            if (d > 0) reductions_counter += static_cast<uint64_t>(d);
            return d > 0;
        }

        // Check if any 2nd flip f2 immediately reduces rank
        FlipMove f2;
        if (find_any_reducing_flip(s, f2, rng)) {
            ++flips_counter;
            s.apply_flip(f2.i, f2.j, f2.mode);
            ++flips_counter;
            int d = reduce_direct(s);
            if (d > 0) reductions_counter += static_cast<uint64_t>(d);
            return d > 0;
        }

        // Undo f1 cleanly
        s.set_factor(m1, f1.i, old_a);
        s.set_factor(m2, f1.j, old_b);
    }
    return false;
}

// ---------------------------------------------------------------------------
// Kauers-Moosbauer Plus-Transition (r -> r + 1)
// ---------------------------------------------------------------------------
bool apply_plus_transition(Scheme& s, Rng& rng) {
    if (s.r >= MAX_TERMS || s.r < 2) return false;
    for (int attempt = 0; attempt < 40; ++attempt) {
        int m = rng.range(0, 2);
        int m1 = (m == 2) ? 0 : (m + 1);
        int m2 = (m1 == 2) ? 0 : (m1 + 1);
        int i = rng.range(0, s.r - 1);
        int k = rng.range(0, s.r - 2);
        if (k >= i) ++k;

        uint16_t ui = s.f[m][i],  uk = s.f[m][k];
        uint16_t vi = s.f[m1][i], vk = s.f[m1][k];
        uint16_t wi = s.f[m2][i], wk = s.f[m2][k];
        if (ui == uk || vi == vk || wi == wk) continue;

        int dir = rng.range(0, 1);
        uint16_t nf[3];
        nf[m] = ui ^ uk;
        nf[m1] = vi;
        nf[m2] = wi;

        if (dir == 0) {
            s.set_factor(m, i, uk);
            s.set_factor(m1, i, vi ^ vk);
            s.set_factor(m2, k, wk ^ wi);
        } else {
            s.set_factor(m, i, uk);
            s.set_factor(m2, i, wi ^ wk);
            s.set_factor(m1, k, vi ^ vk);
        }
        s.add_term(nf[0], nf[1], nf[2]);
        return true;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Calibration Tests (2x2 naive->7, 3x3 naive->23, Laderman 23, GL(3,2)^3xS_3)
// ---------------------------------------------------------------------------
struct CalibrationReport {
    bool naive_2x2_verified = false;
    bool naive_2x2_8_to_7 = false;
    int naive_2x2_reduced_rank = 8;
    uint64_t naive_2x2_flips = 0;
    bool strassen_2x2_verified = false;
    Scheme strassen_2x2_scheme;

    bool naive_3x3_verified = false;
    int naive_3x3_27_reduced_rank = 27;
    bool naive_3x3_reduced_verified = false;
    bool naive_3x3_pure_flip_reached_23 = false;
    uint64_t naive_3x3_flips = 0;
    Scheme naive_3x3_reduced_scheme;

    bool laderman_23_verified = false;
    int laderman_23_directed_flips = 0;
    uint64_t laderman_23_invariant_hash = 0;

    bool symmetry_all_6_s3_valid = false;
    int symmetry_random_gl3_s3_tested = 0;
    bool symmetry_all_valid = false;
    bool symmetry_all_invariants_preserved = false;
    bool plus_transition_exactness_verified = false;
};

CalibrationReport run_calibrations() {
    CalibrationReport rep;
    Rng rng(0x2026CAFEBABE0001ULL);

    // 1. 2x2 Naive (rank 8) -> Strassen (rank 7) via pure flips + reductions
    {
        Scheme s = make_naive(2);
        rep.naive_2x2_verified = verify_tensor_bruteforce(s) && verify_tensor_fast(s) && s.check_occ_consistent();
        uint64_t flips = 0;
        FlipMove all_f[256], red_f[64];
        for (int step = 0; step < 10000 && s.r > 7; ++step) {
            int nred = 0;
            int nall = list_flips(s, all_f, red_f, nred);
            if (nred > 0) {
                FlipMove mv = red_f[rng.bound(static_cast<uint32_t>(nred))];
                s.apply_flip(mv.i, mv.j, mv.mode);
                ++flips;
                reduce_direct(s);
            } else if (nall > 0) {
                FlipMove mv = all_f[rng.bound(static_cast<uint32_t>(nall))];
                s.apply_flip(mv.i, mv.j, mv.mode);
                ++flips;
                reduce_direct(s);
            } else {
                break;
            }
        }
        rep.naive_2x2_reduced_rank = s.r;
        rep.naive_2x2_8_to_7 = (s.r == 7);
        rep.naive_2x2_flips = flips;
        rep.strassen_2x2_verified = (s.r == 7) && verify_tensor_bruteforce(s) && verify_tensor_fast(s) && s.check_occ_consistent();
        rep.strassen_2x2_scheme = s;
    }

    // 2. 3x3 Naive (rank 27) -> <= 23 via pure flips + reductions
    {
        Scheme naive3 = make_naive(3);
        rep.naive_3x3_verified = verify_tensor_bruteforce(naive3) && verify_tensor_fast(naive3) && naive3.check_occ_consistent();
        uint64_t total_flips = 0;
        Scheme best = naive3;

        for (int trial = 0; trial < 30 && best.r > 23; ++trial) {
            Scheme s = naive3;
            FlipMove all_f[1024], red_f[256];
            for (int step = 0; step < 30000 && s.r > 23; ++step) {
                int nred = 0;
                int nall = list_flips(s, all_f, red_f, nred);
                if (nred > 0) {
                    FlipMove mv = red_f[rng.bound(static_cast<uint32_t>(nred))];
                    s.apply_flip(mv.i, mv.j, mv.mode);
                    ++total_flips;
                    reduce_direct(s);
                } else if (nall > 0) {
                    FlipMove mv = all_f[rng.bound(static_cast<uint32_t>(nall))];
                    s.apply_flip(mv.i, mv.j, mv.mode);
                    ++total_flips;
                    reduce_direct(s);
                } else {
                    break;
                }
            }
            if (s.r < best.r) best = s;
        }
        rep.naive_3x3_27_reduced_rank = best.r;
        rep.naive_3x3_pure_flip_reached_23 = (best.r <= 23);
        rep.naive_3x3_reduced_verified = verify_tensor_bruteforce(best) && verify_tensor_fast(best) && best.check_occ_consistent();
        rep.naive_3x3_flips = total_flips;
        rep.naive_3x3_reduced_scheme = best;
    }

    // 3. Laderman 23 verification
    Scheme lad = make_laderman_23();
    rep.laderman_23_verified = (lad.r == 23) && verify_tensor_bruteforce(lad) && verify_tensor_fast(lad) && lad.check_occ_consistent();
    rep.laderman_23_directed_flips = count_directed_flips(lad);
    InvariantSig lad_sig = compute_invariant(lad);
    rep.laderman_23_invariant_hash = hash_invariant(lad_sig);

    // 4. Exact GL(3,2)^3 rtimes S_3 symmetry & invariant preservation self-test
    {
        bool s3_ok = true;
        int id_idx = -1;
        for (int i = 0; i < 168; ++i) {
            if (T3.gl[i] == ID3) { id_idx = i; break; }
        }
        assert(id_idx >= 0);
        for (int s_idx = 0; s_idx < 6; ++s_idx) {
            Scheme tr = apply_symmetry(lad, id_idx, id_idx, id_idx, s_idx);
            if (!verify_tensor_bruteforce(tr) || !(compute_invariant(tr) == lad_sig)) {
                s3_ok = false;
            }
        }
        rep.symmetry_all_6_s3_valid = s3_ok;

        bool rand_valid = true;
        bool inv_ok = true;
        constexpr int NTESTS = 500;
        for (int t = 0; t < NTESTS; ++t) {
            Scheme tr = random_orbit_jump(lad, rng);
            if (!verify_tensor_fast(tr)) rand_valid = false;
            if (!(compute_invariant(tr) == lad_sig)) inv_ok = false;
        }
        rep.symmetry_random_gl3_s3_tested = NTESTS;
        rep.symmetry_all_valid = s3_ok && rand_valid;
        rep.symmetry_all_invariants_preserved = s3_ok && inv_ok;
    }

    // 5. Plus-transition + slice-reduction exactness test
    {
        bool ok = true;
        Scheme s = lad;
        uint64_t fcnt = 0, rcnt = 0;
        for (int t = 0; t < 50; ++t) {
            if (s.r <= 25) apply_plus_transition(s, rng);
            if (!verify_tensor_fast(s) || !s.check_occ_consistent()) { ok = false; break; }
            FlipMove all_f[1024], red_f[256];
            for (int step = 0; step < 15; ++step) {
                int nred = 0;
                int nall = list_flips(s, all_f, red_f, nred);
                if (nall == 0) break;
                FlipMove mv = all_f[rng.bound(static_cast<uint32_t>(nall))];
                s.apply_flip(mv.i, mv.j, mv.mode);
                ++fcnt;
            }
            reduce_greedy(s, rng, fcnt, rcnt);
            if (!verify_tensor_fast(s) || !s.check_occ_consistent()) { ok = false; break; }
        }
        rep.plus_transition_exactness_verified = ok;
    }

    return rep;
}

// ---------------------------------------------------------------------------
// 64-Way Lock-Striped Orbit Registry & Dual Elite Pool (Diverse + Frontier)
// ---------------------------------------------------------------------------
static constexpr const char* SOURCE_NAMES[] = {
    "laderman_1976",
    "naive_27_reduced",
    "fast_plus_cycle_23_24_23",
    "deep_walk_plus_double_plus",
    "degree_and_rank1_guided_annealing"
};

struct OrbitMeta {
    uint64_t hash = 0;
    uint64_t hits = 0;
    uint16_t directed_flips = 0;
    uint16_t total_factor_rank_sum = 0;
    uint8_t source_id = 0;
};

struct OrbitFull {
    InvariantSig sig;
    OrbitMeta meta;
};

struct GlobalState {
    static constexpr size_t NUM_SHARDS = 64;
    struct Shard {
        std::mutex mtx;
        std::unordered_map<InvariantSig, OrbitMeta, InvariantHash> map;
    };
    Shard shards[NUM_SHARDS];

    std::mutex pool_mtx;
    std::vector<Scheme> diverse_pool;
    std::vector<std::pair<int, Scheme>> frontier_pool; // (score = 4*deg - rank_sum, scheme)
    static constexpr size_t MAX_DIVERSE_POOL = 512;
    static constexpr size_t MAX_FRONTIER_POOL = 256;

    std::atomic<bool> found_below_23{false};
    std::mutex best_mtx;
    int best_rank = 23;
    Scheme best_scheme;

    void register_rank23(const Scheme& s, uint8_t source_id, Rng& rng) {
        if (s.r != 23) return;
        InvariantSig sig = compute_invariant(s);
        uint64_t h = hash_invariant(sig);
        int deg = count_directed_flips(s);
        int rk_sum = 0;
        for (int m = 0; m < 3; ++m) {
            for (int t = 0; t < s.r; ++t) rk_sum += T3.rank[s.f[m][t]];
        }

        bool is_new = false;
        {
            Shard& sh = shards[h & (NUM_SHARDS - 1)];
            std::lock_guard<std::mutex> lk(sh.mtx);
            auto [it, inserted] = sh.map.try_emplace(sig, OrbitMeta{
                h, 1ULL, static_cast<uint16_t>(deg), static_cast<uint16_t>(rk_sum), source_id
            });
            if (!inserted) {
                it->second.hits++;
            } else {
                is_new = true;
            }
        }

        if (is_new) {
            int fscore = 4 * deg - rk_sum;
            std::lock_guard<std::mutex> lk(pool_mtx);
            if (diverse_pool.size() < MAX_DIVERSE_POOL) {
                diverse_pool.push_back(s);
            } else if (rng.bound(16) == 0) {
                diverse_pool[rng.bound(static_cast<uint32_t>(MAX_DIVERSE_POOL))] = s;
            }
            if (frontier_pool.size() < MAX_FRONTIER_POOL) {
                frontier_pool.emplace_back(fscore, s);
            } else {
                size_t slot = rng.bound(static_cast<uint32_t>(MAX_FRONTIER_POOL));
                if (fscore >= frontier_pool[slot].first) {
                    frontier_pool[slot] = {fscore, s};
                }
            }
        }
    }

    Scheme sample_elite(const Scheme& fallback, Rng& rng, bool prefer_frontier) {
        std::lock_guard<std::mutex> lk(pool_mtx);
        if (prefer_frontier && !frontier_pool.empty() && rng.bound(2) == 0) {
            return frontier_pool[rng.bound(static_cast<uint32_t>(frontier_pool.size()))].second;
        }
        if (!diverse_pool.empty()) {
            return diverse_pool[rng.bound(static_cast<uint32_t>(diverse_pool.size()))];
        }
        return fallback;
    }

    void report_below_23(const Scheme& cand) {
        if (!verify_tensor_bruteforce(cand)) return;
        std::lock_guard<std::mutex> lk(best_mtx);
        if (cand.r < best_rank) {
            best_rank = cand.r;
            best_scheme = cand;
            found_below_23.store(true, std::memory_order_release);
        }
    }
};

struct ThreadStats {
    int tid = 0;
    uint8_t source_id = 2;
    std::string regime;
    uint64_t flips = 0;
    uint64_t plus_transitions = 0;
    uint64_t reductions = 0;
    uint64_t depth2_probes = 0;
    uint64_t orbit_jumps = 0;
    uint64_t returns_to_23 = 0;
    uint64_t max_directed_flips_seen_at_23 = 0;
    int best_rank_seen = 27;
};

// ---------------------------------------------------------------------------
// JSON Formatting Helpers
// ---------------------------------------------------------------------------
std::string hex64(uint64_t v) {
    std::ostringstream oss;
    oss << "0x" << std::hex << std::setw(16) << std::setfill('0') << v;
    return oss.str();
}

std::string mat3_bits_str(uint16_t m) {
    std::string s(9, '0');
    for (int i = 0; i < 9; ++i) {
        if ((m >> i) & 1u) s[i] = '1';
    }
    return s;
}

std::string mat2_bits_str(uint16_t m) {
    std::string s(4, '0');
    for (int i = 0; i < 4; ++i) {
        if ((m >> i) & 1u) s[i] = '1';
    }
    return s;
}

void write_scheme_json(std::ostream& os, const Scheme& s, int indent) {
    std::string pad(indent, ' ');
    os << "[\n";
    for (int t = 0; t < s.r; ++t) {
        os << pad << "  {\"t\": " << t
           << ", \"U\": " << s.f[0][t]
           << ", \"V\": " << s.f[1][t]
           << ", \"W\": " << s.f[2][t];
        if (s.dim == 3) {
            os << ", \"U_bits\": \"" << mat3_bits_str(s.f[0][t]) << "\""
               << ", \"V_bits\": \"" << mat3_bits_str(s.f[1][t]) << "\""
               << ", \"W_bits\": \"" << mat3_bits_str(s.f[2][t]) << "\""
               << ", \"ranks\": [" << static_cast<int>(T3.rank[s.f[0][t]])
               << ", " << static_cast<int>(T3.rank[s.f[1][t]])
               << ", " << static_cast<int>(T3.rank[s.f[2][t]]) << "]";
        } else {
            os << ", \"U_bits\": \"" << mat2_bits_str(s.f[0][t]) << "\""
               << ", \"V_bits\": \"" << mat2_bits_str(s.f[1][t]) << "\""
               << ", \"W_bits\": \"" << mat2_bits_str(s.f[2][t]) << "\"";
        }
        os << "}" << (t + 1 < s.r ? "," : "") << "\n";
    }
    os << pad << "]";
}

void write_orbit_json(std::ostream& os, const OrbitFull& rec, int indent) {
    std::string pad(indent, ' ');
    int rk_hist[4] = {0, 0, 0, 0};
    std::map<std::array<int, 3>, int> triple_counts;
    for (int t = 0; t < rec.sig.rank; ++t) {
        uint32_t code = rec.sig.terms[t];
        int r0 = (code >> 20) & 3;
        int r1 = (code >> 18) & 3;
        int r2 = (code >> 16) & 3;
        rk_hist[r0]++; rk_hist[r1]++; rk_hist[r2]++;
        std::array<int, 3> tri = {r0, r1, r2};
        std::sort(tri.begin(), tri.end());
        triple_counts[tri]++;
    }

    os << pad << "{\n";
    os << pad << "  \"invariant_hash\": \"" << hex64(rec.meta.hash) << "\",\n";
    os << pad << "  \"source\": \"" << SOURCE_NAMES[rec.meta.source_id] << "\",\n";
    os << pad << "  \"hits\": " << rec.meta.hits << ",\n";
    os << pad << "  \"directed_flips\": " << rec.meta.directed_flips << ",\n";
    os << pad << "  \"total_factor_rank_sum\": " << rec.meta.total_factor_rank_sum << ",\n";
    os << pad << "  \"factor_rank_histogram\": {\"rank1\": " << rk_hist[1]
       << ", \"rank2\": " << rk_hist[2] << ", \"rank3\": " << rk_hist[3] << "},\n";
    os << pad << "  \"canonical_modes\": [\n";
    for (int m = 0; m < 3; ++m) {
        const auto& md = rec.sig.modes[m];
        os << pad << "    {\"distinct\": " << md.distinct_cnt
           << ", \"eq_pairs\": " << md.eq_pairs
           << ", \"xor3_triples\": " << md.xor3_triples
           << ", \"pair_sum_ranks\": [" << md.sum_rk1 << ", " << md.sum_rk2 << ", " << md.sum_rk3 << "]}"
           << (m < 2 ? "," : "") << "\n";
    }
    os << pad << "  ],\n";
    os << pad << "  \"unordered_rank_triples\": {";
    bool first = true;
    for (const auto& [tri, cnt] : triple_counts) {
        if (!first) os << ", ";
        first = false;
        os << "\"" << tri[0] << "-" << tri[1] << "-" << tri[2] << "\": " << cnt;
    }
    os << "}\n";
    os << pad << "}";
}

} // namespace km

int main(int argc, char** argv) {
    using namespace km;

    double budget_seconds = 105.0;
    std::string out_path = "matmul_3x3_results.json";
    int requested_threads = 0;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--seconds" && i + 1 < argc) {
            budget_seconds = std::stod(argv[++i]);
        } else if (arg == "--out" && i + 1 < argc) {
            out_path = argv[++i];
        } else if (arg == "--threads" && i + 1 < argc) {
            requested_threads = std::stoi(argv[++i]);
        }
    }

    if (requested_threads > 0) {
        omp_set_num_threads(requested_threads);
    }
    const int num_threads = omp_get_max_threads();

    std::cout << "[calibration] Running exact 2x2, 3x3, Laderman-23, and GL(3,2)^3 rtimes S_3 calibrations...\n";
    auto cal_start = std::chrono::steady_clock::now();
    CalibrationReport cal = run_calibrations();
    auto cal_end = std::chrono::steady_clock::now();
    double cal_sec = std::chrono::duration<double>(cal_end - cal_start).count();

    std::cout << "[calibration] Done in " << std::fixed << std::setprecision(3) << cal_sec << "s:\n"
              << "  naive_2x2_8_to_7=" << (cal.naive_2x2_8_to_7 ? "true" : "false")
              << " (flips=" << cal.naive_2x2_flips << ", verified=" << (cal.strassen_2x2_verified ? "true" : "false") << ")\n"
              << "  naive_3x3_27_reduced_rank=" << cal.naive_3x3_27_reduced_rank
              << " (flips=" << cal.naive_3x3_flips << ", verified=" << (cal.naive_3x3_reduced_verified ? "true" : "false") << ")\n"
              << "  laderman_23_verified=" << (cal.laderman_23_verified ? "true" : "false")
              << " (directed_flips=" << cal.laderman_23_directed_flips
              << ", inv_hash=" << hex64(cal.laderman_23_invariant_hash) << ")\n"
              << "  symmetry_self_test=" << (cal.symmetry_all_valid && cal.symmetry_all_invariants_preserved ? "PASS" : "FAIL")
              << " (all_6_s3=" << cal.symmetry_all_6_s3_valid
              << ", rand_tests=" << cal.symmetry_random_gl3_s3_tested << ")\n"
              << "  plus_transition_exactness=" << (cal.plus_transition_exactness_verified ? "PASS" : "FAIL") << "\n";

    if (!cal.naive_2x2_8_to_7 || !cal.strassen_2x2_verified || !cal.laderman_23_verified ||
        !cal.naive_3x3_reduced_verified || !cal.symmetry_all_valid ||
        !cal.symmetry_all_invariants_preserved || !cal.plus_transition_exactness_verified) {
        std::cerr << "[ERROR] Calibration check failed! Aborting.\n";
        return 1;
    }

    GlobalState global;
    Scheme laderman = make_laderman_23();
    global.best_rank = 23;
    global.best_scheme = laderman;
    {
        Rng init_rng(0x55AA1234ULL);
        global.register_rank23(laderman, 0, init_rng);
        if (cal.naive_3x3_reduced_scheme.r == 23) {
            global.register_rank23(cal.naive_3x3_reduced_scheme, 1, init_rng);
        }
    }

    std::vector<ThreadStats> tstats(num_threads);
    const auto search_start = std::chrono::steady_clock::now();
    const auto deadline = search_start + std::chrono::duration<double>(budget_seconds);

    std::cout << "[search] Launching " << num_threads << " OpenMP threads for "
              << std::fixed << std::setprecision(1) << budget_seconds << "s Kauers-Moosbauer hunt...\n";

    #pragma omp parallel num_threads(num_threads)
    {
        const int tid = omp_get_thread_num();
        ThreadStats& st = tstats[tid];
        st.tid = tid;
        Rng rng(0x9E3779B97F4A7C15ULL ^ (static_cast<uint64_t>(tid + 1) * 0xBF58476D1CE4E5B9ULL) ^ 0x20260303ULL);

        const int mode_kind = tid % 5;
        if (mode_kind == 0 || mode_kind == 1) {
            st.source_id = 2;
            st.regime = SOURCE_NAMES[2];
        } else if (mode_kind == 2 || mode_kind == 3) {
            st.source_id = 3;
            st.regime = SOURCE_NAMES[3];
        } else {
            st.source_id = 4;
            st.regime = SOURCE_NAMES[4];
        }
        const bool prefer_frontier = (mode_kind == 4 || mode_kind == 1);

        // Diverse initial seeds: even threads from Laderman orbit, odd threads from independent naive-27 reductions
        Scheme cur;
        if (tid % 2 == 0) {
            cur = random_orbit_jump(laderman, rng);
            st.orbit_jumps++;
        } else {
            cur = make_naive(3);
            FlipMove all_f[1024], red_f[256];
            for (int tries = 0; tries < 20 && cur.r > 23; ++tries) {
                cur = make_naive(3);
                for (int step = 0; step < 25000 && cur.r > 23; ++step) {
                    int nred = 0;
                    int nall = list_flips(cur, all_f, red_f, nred);
                    if (nred > 0) {
                        FlipMove mv = red_f[rng.bound(static_cast<uint32_t>(nred))];
                        cur.apply_flip(mv.i, mv.j, mv.mode);
                        st.flips++;
                        int d = reduce_direct(cur);
                        if (d > 0) st.reductions += static_cast<uint64_t>(d);
                    } else if (nall > 0) {
                        FlipMove mv = all_f[rng.bound(static_cast<uint32_t>(nall))];
                        cur.apply_flip(mv.i, mv.j, mv.mode);
                        st.flips++;
                        int d = reduce_direct(cur);
                        if (d > 0) st.reductions += static_cast<uint64_t>(d);
                    } else {
                        break;
                    }
                }
            }
            if (cur.r > 23) {
                cur = random_orbit_jump(laderman, rng);
                st.orbit_jumps++;
            } else {
                global.register_rank23(cur, 1, rng);
            }
        }
        st.best_rank_seen = std::min(st.best_rank_seen, cur.r);

        Scheme last_valid_23 = cur;
        FlipMove all_flips[1024], red_flips[256];
        FlipMove prev_flip{255, 255, 255};

        uint64_t iter = 0;
        uint64_t steps_in_23 = 0;
        uint64_t steps_above_23 = 0;
        int burn_in_remaining = 0;
        int target_walk_23 = (mode_kind <= 1) ? rng.range(12, 45) : rng.range(150, 600);
        int max_steps_above_23 = (mode_kind <= 1) ? 350 : 700;

        auto pick_guided_flip = [&](const Scheme& sc, const FlipMove* moves, int nall) -> FlipMove {
            constexpr int K = 6;
            FlipMove best_mv = moves[rng.bound(static_cast<uint32_t>(nall))];
            int best_score = -1000000;
            for (int c = 0; c < K; ++c) {
                FlipMove mv = moves[rng.bound(static_cast<uint32_t>(nall))];
                if (mv.i == prev_flip.i && mv.j == prev_flip.j && mv.mode == prev_flip.mode && nall > 1) continue;
                int m1 = (mv.mode == 2) ? 0 : (mv.mode + 1);
                int m2 = (m1 == 2) ? 0 : (m1 + 1);
                uint16_t old_a = sc.f[m1][mv.i];
                uint16_t old_b = sc.f[m2][mv.j];
                uint16_t new_a = old_a ^ sc.f[m1][mv.j];
                uint16_t new_b = old_b ^ sc.f[m2][mv.i];

                int delta_coll = (std::popcount(sc.occ[m1][new_a]) - (std::popcount(sc.occ[m1][old_a]) - 1))
                               + (std::popcount(sc.occ[m2][new_b]) - (std::popcount(sc.occ[m2][old_b]) - 1));
                int delta_rk = (T3.rank[old_a] - T3.rank[new_a]) + (T3.rank[old_b] - T3.rank[new_b]);
                int score = 3 * delta_coll + 2 * delta_rk;
                if (score > best_score) {
                    best_score = score;
                    best_mv = mv;
                }
            }
            return best_mv;
        };

        while (!global.found_below_23.load(std::memory_order_relaxed)) {
            if ((iter & 1023ULL) == 0ULL) {
                if (std::chrono::steady_clock::now() >= deadline) break;
            }
            ++iter;

            if (cur.r <= 22) {
                if (verify_tensor_bruteforce(cur)) {
                    st.best_rank_seen = std::min(st.best_rank_seen, cur.r);
                    global.report_below_23(cur);
                    break;
                } else {
                    cur = global.sample_elite(last_valid_23, rng, prefer_frontier);
                    continue;
                }
            }

            int nred = 0;
            int nall = list_flips(cur, all_flips, red_flips, nred);

            if (nred > 0 && (cur.r == 23 || burn_in_remaining <= 0)) {
                FlipMove mv = red_flips[rng.bound(static_cast<uint32_t>(nred))];
                cur.apply_flip(mv.i, mv.j, mv.mode);
                st.flips++;
                int d = reduce_direct(cur);
                if (d > 0) st.reductions += static_cast<uint64_t>(d);

                reduce_greedy(cur, rng, st.flips, st.reductions);

                if (cur.r <= 22) {
                    if (verify_tensor_bruteforce(cur)) {
                        st.best_rank_seen = std::min(st.best_rank_seen, cur.r);
                        global.report_below_23(cur);
                        break;
                    }
                }
                if (cur.r == 23) {
                    last_valid_23 = cur;
                    st.returns_to_23++;
                    steps_above_23 = 0;
                    steps_in_23 = 0;
                    int deg23 = count_directed_flips(cur);
                    if (static_cast<uint64_t>(deg23) > st.max_directed_flips_seen_at_23) {
                        st.max_directed_flips_seen_at_23 = static_cast<uint64_t>(deg23);
                    }
                    st.depth2_probes++;
                    if (try_depth2_reduction(cur, rng, st.flips, st.reductions) && cur.r <= 22) {
                        if (verify_tensor_bruteforce(cur)) {
                            st.best_rank_seen = std::min(st.best_rank_seen, cur.r);
                            global.report_below_23(cur);
                            break;
                        }
                    }
                    global.register_rank23(cur, st.source_id, rng);
                    prev_flip = {255, 255, 255};
                }
                continue;
            }

            if (cur.r == 23 && (nall == 0 || static_cast<int>(steps_in_23) >= target_walk_23)) {
                st.depth2_probes++;
                if (try_depth2_reduction(cur, rng, st.flips, st.reductions) && cur.r <= 22) {
                    if (verify_tensor_bruteforce(cur)) {
                        st.best_rank_seen = std::min(st.best_rank_seen, cur.r);
                        global.report_below_23(cur);
                        break;
                    }
                }

                if (rng.bound(8) == 0) {
                    cur = global.sample_elite(last_valid_23, rng, prefer_frontier);
                    cur = random_orbit_jump(cur, rng);
                    st.orbit_jumps++;
                    last_valid_23 = cur;
                }

                if (apply_plus_transition(cur, rng)) {
                    st.plus_transitions++;
                    burn_in_remaining = (mode_kind <= 1) ? rng.range(3, 14) : rng.range(8, 28);
                    if ((mode_kind == 2 || mode_kind == 3) && rng.bound(12) == 0) {
                        if (apply_plus_transition(cur, rng)) {
                            st.plus_transitions++;
                            burn_in_remaining += rng.range(4, 14);
                        }
                    }
                    steps_above_23 = 0;
                    steps_in_23 = 0;
                    target_walk_23 = (mode_kind <= 1) ? rng.range(10, 45) : rng.range(120, 500);
                    prev_flip = {255, 255, 255};
                    continue;
                }
            }

            if (cur.r > 23 && (nall == 0 || static_cast<int>(steps_above_23) >= max_steps_above_23)) {
                cur = global.sample_elite(last_valid_23, rng, prefer_frontier);
                if (rng.bound(4) == 0) {
                    cur = random_orbit_jump(cur, rng);
                    st.orbit_jumps++;
                }
                last_valid_23 = cur;
                steps_above_23 = 0;
                steps_in_23 = 0;
                prev_flip = {255, 255, 255};
                continue;
            }

            if (nall == 0) {
                cur = random_orbit_jump(global.sample_elite(laderman, rng, prefer_frontier), rng);
                st.orbit_jumps++;
                continue;
            }

            FlipMove mv;
            if (mode_kind == 4 && rng.bound(10) < 7) {
                mv = pick_guided_flip(cur, all_flips, nall);
            } else {
                mv = all_flips[rng.bound(static_cast<uint32_t>(nall))];
                if (nall > 1 && mv.i == prev_flip.i && mv.j == prev_flip.j && mv.mode == prev_flip.mode) {
                    mv = all_flips[rng.bound(static_cast<uint32_t>(nall))];
                }
            }

            cur.apply_flip(mv.i, mv.j, mv.mode);
            st.flips++;
            prev_flip = mv;

            if (cur.r == 23 || burn_in_remaining <= 0) {
                int d = reduce_direct(cur);
                if (d > 0) {
                    st.reductions += static_cast<uint64_t>(d);
                    if (cur.r <= 22) {
                        if (verify_tensor_bruteforce(cur)) {
                            st.best_rank_seen = std::min(st.best_rank_seen, cur.r);
                            global.report_below_23(cur);
                            break;
                        }
                    } else if (cur.r == 23) {
                        last_valid_23 = cur;
                        st.returns_to_23++;
                        steps_above_23 = 0;
                        steps_in_23 = 0;
                        global.register_rank23(cur, st.source_id, rng);
                    }
                }
            }

            if (cur.r == 23) {
                steps_in_23++;
                if ((steps_in_23 & 63ULL) == 0ULL) {
                    global.register_rank23(cur, st.source_id, rng);
                }
            } else {
                steps_above_23++;
                if (burn_in_remaining > 0) --burn_in_remaining;
            }

            if ((st.flips & 131071ULL) == 0ULL) {
                if (!verify_tensor_fast(cur)) {
                    std::cerr << "[FATAL] Tensor verification failed on thread " << tid << "!\n";
                    std::abort();
                }
            }
        }
    }

    const auto search_end = std::chrono::steady_clock::now();
    const double wall_seconds = std::chrono::duration<double>(search_end - search_start).count();

    uint64_t total_flips = 0;
    uint64_t total_plus = 0;
    uint64_t total_reds = 0;
    uint64_t total_d2 = 0;
    uint64_t total_jumps = 0;
    uint64_t total_returns_23 = 0;
    uint64_t max_deg_23 = static_cast<uint64_t>(cal.laderman_23_directed_flips);
    for (const auto& st : tstats) {
        total_flips += st.flips;
        total_plus += st.plus_transitions;
        total_reds += st.reductions;
        total_d2 += st.depth2_probes;
        total_jumps += st.orbit_jumps;
        total_returns_23 += st.returns_to_23;
        max_deg_23 = std::max(max_deg_23, st.max_directed_flips_seen_at_23);
    }

    // Aggregate statistics across all 64 shards without copying millions of entries unnecessarily
    size_t distinct_orbits = 0;
    size_t isolated_orbits = 0;
    uint16_t min_rank_sum = 999;
    uint16_t max_rank_sum = 0;
    uint16_t global_max_deg = 0;
    std::set<std::array<uint8_t, 10>> distinct_rank_profiles;

    std::vector<OrbitFull> top_deg;
    std::vector<OrbitFull> top_low_rk;
    std::vector<OrbitFull> top_hits;
    std::vector<OrbitFull> special_seeds;
    std::vector<OrbitFull> isolated_samples;

    auto keep_top = [](std::vector<OrbitFull>& vec, const OrbitFull& item, size_t cap, auto cmp) {
        if (vec.size() < cap) {
            vec.push_back(item);
            std::sort(vec.begin(), vec.end(), cmp);
        } else if (cmp(item, vec.back())) {
            vec.back() = item;
            std::sort(vec.begin(), vec.end(), cmp);
        }
    };

    auto cmp_deg = [](const OrbitFull& a, const OrbitFull& b) {
        if (a.meta.directed_flips != b.meta.directed_flips) return a.meta.directed_flips > b.meta.directed_flips;
        return a.meta.hash < b.meta.hash;
    };
    auto cmp_low_rk = [](const OrbitFull& a, const OrbitFull& b) {
        if (a.meta.total_factor_rank_sum != b.meta.total_factor_rank_sum) return a.meta.total_factor_rank_sum < b.meta.total_factor_rank_sum;
        if (a.meta.directed_flips != b.meta.directed_flips) return a.meta.directed_flips > b.meta.directed_flips;
        return a.meta.hash < b.meta.hash;
    };
    auto cmp_hits = [](const OrbitFull& a, const OrbitFull& b) {
        if (a.meta.hits != b.meta.hits) return a.meta.hits > b.meta.hits;
        return a.meta.hash < b.meta.hash;
    };

    for (size_t s = 0; s < GlobalState::NUM_SHARDS; ++s) {
        for (const auto& [sig, meta] : global.shards[s].map) {
            ++distinct_orbits;
            if (meta.directed_flips == 0) ++isolated_orbits;
            if (meta.total_factor_rank_sum < min_rank_sum) min_rank_sum = meta.total_factor_rank_sum;
            if (meta.total_factor_rank_sum > max_rank_sum) max_rank_sum = meta.total_factor_rank_sum;
            if (meta.directed_flips > global_max_deg) global_max_deg = meta.directed_flips;
            distinct_rank_profiles.insert(extract_rank_triple_profile(sig));

            if (meta.source_id == 0 || (meta.source_id == 1 && special_seeds.size() < 4)) {
                special_seeds.push_back(OrbitFull{sig, meta});
            }
            if (meta.directed_flips == 0 && isolated_samples.size() < 4) {
                isolated_samples.push_back(OrbitFull{sig, meta});
            }
            if (top_deg.size() < 8 || meta.directed_flips >= top_deg.back().meta.directed_flips) {
                keep_top(top_deg, OrbitFull{sig, meta}, 8, cmp_deg);
            }
            if (top_low_rk.size() < 8 || meta.total_factor_rank_sum <= top_low_rk.back().meta.total_factor_rank_sum) {
                keep_top(top_low_rk, OrbitFull{sig, meta}, 8, cmp_low_rk);
            }
            if (top_hits.size() < 8 || meta.hits >= top_hits.back().meta.hits) {
                keep_top(top_hits, OrbitFull{sig, meta}, 8, cmp_hits);
            }
        }
    }
    max_deg_23 = std::max<uint64_t>(max_deg_23, global_max_deg);

    std::vector<OrbitFull> sample_orbits;
    std::vector<uint64_t> picked_hashes;
    auto push_unique = [&](const OrbitFull& rec) {
        if (std::find(picked_hashes.begin(), picked_hashes.end(), rec.meta.hash) == picked_hashes.end()) {
            picked_hashes.push_back(rec.meta.hash);
            sample_orbits.push_back(rec);
        }
    };
    std::sort(special_seeds.begin(), special_seeds.end(), [](const OrbitFull& a, const OrbitFull& b) {
        if (a.meta.source_id != b.meta.source_id) return a.meta.source_id < b.meta.source_id;
        return a.meta.hash < b.meta.hash;
    });
    for (const auto& r : special_seeds) push_unique(r);
    for (const auto& r : top_deg) push_unique(r);
    for (const auto& r : top_low_rk) push_unique(r);
    for (const auto& r : top_hits) push_unique(r);
    for (const auto& r : isolated_samples) push_unique(r);
    if (sample_orbits.size() > 25) sample_orbits.resize(25);

    const bool witness_below_23 = global.found_below_23.load();
    const bool best_verified = verify_tensor_bruteforce(global.best_scheme);

    std::ofstream ofs(out_path);
    if (!ofs) {
        std::cerr << "[ERROR] Cannot open output JSON path: " << out_path << "\n";
        return 1;
    }

    ofs << "{\n";
    ofs << "  \"experiment\": \"moonshot_matmul_3x3_f2_flip_graph\",\n";
    ofs << "  \"field\": \"F_2\",\n";
    ofs << "  \"tensor\": \"<3,3,3>\",\n";
    ofs << "  \"tensor_coordinates\": 729,\n";
    ofs << "  \"symmetry_group\": \"GL(3,2)^3 rtimes S_3\",\n";
    ofs << "  \"symmetry_group_order\": 28449792,\n";
    ofs << "  \"calibration\": {\n";
    ofs << "    \"calibration_seconds\": " << std::fixed << std::setprecision(4) << cal_sec << ",\n";
    ofs << "    \"naive_2x2_initial_rank\": 8,\n";
    ofs << "    \"naive_2x2_verified\": " << (cal.naive_2x2_verified ? "true" : "false") << ",\n";
    ofs << "    \"naive_2x2_8_to_7\": " << (cal.naive_2x2_8_to_7 ? "true" : "false") << ",\n";
    ofs << "    \"naive_2x2_reduced_rank\": " << cal.naive_2x2_reduced_rank << ",\n";
    ofs << "    \"naive_2x2_flips_to_strassen\": " << cal.naive_2x2_flips << ",\n";
    ofs << "    \"strassen_2x2_verified_64_coords\": " << (cal.strassen_2x2_verified ? "true" : "false") << ",\n";
    ofs << "    \"naive_3x3_initial_rank\": 27,\n";
    ofs << "    \"naive_3x3_verified\": " << (cal.naive_3x3_verified ? "true" : "false") << ",\n";
    ofs << "    \"naive_3x3_27_reduced_rank\": " << cal.naive_3x3_27_reduced_rank << ",\n";
    ofs << "    \"naive_3x3_pure_flip_reached_23\": " << (cal.naive_3x3_pure_flip_reached_23 ? "true" : "false") << ",\n";
    ofs << "    \"naive_3x3_flips_to_23\": " << cal.naive_3x3_flips << ",\n";
    ofs << "    \"naive_3x3_reduced_verified_729_coords\": " << (cal.naive_3x3_reduced_verified ? "true" : "false") << ",\n";
    ofs << "    \"laderman_23_verified\": " << (cal.laderman_23_verified ? "true" : "false") << ",\n";
    ofs << "    \"laderman_23_directed_flips\": " << cal.laderman_23_directed_flips << ",\n";
    ofs << "    \"laderman_23_invariant_hash\": \"" << hex64(cal.laderman_23_invariant_hash) << "\",\n";
    ofs << "    \"gl3_order\": 168,\n";
    ofs << "    \"symmetry_all_6_s3_verified\": " << (cal.symmetry_all_6_s3_valid ? "true" : "false") << ",\n";
    ofs << "    \"symmetry_random_gl3_s3_tests\": " << cal.symmetry_random_gl3_s3_tested << ",\n";
    ofs << "    \"symmetry_all_transforms_valid\": " << (cal.symmetry_all_valid ? "true" : "false") << ",\n";
    ofs << "    \"symmetry_all_invariants_preserved\": " << (cal.symmetry_all_invariants_preserved ? "true" : "false") << ",\n";
    ofs << "    \"plus_transition_exactness_verified\": " << (cal.plus_transition_exactness_verified ? "true" : "false") << ",\n";
    ofs << "    \"discovered_strassen_2x2_scheme\": ";
    write_scheme_json(ofs, cal.strassen_2x2_scheme, 4);
    ofs << "\n  },\n";

    ofs << "  \"search_telemetry\": {\n";
    ofs << "    \"threads\": " << num_threads << ",\n";
    ofs << "    \"wall_seconds\": " << std::fixed << std::setprecision(3) << wall_seconds << ",\n";
    ofs << "    \"total_flips_executed\": " << total_flips << ",\n";
    ofs << "    \"flips_per_second\": " << static_cast<uint64_t>(total_flips / std::max(1e-6, wall_seconds)) << ",\n";
    ofs << "    \"total_plus_transitions\": " << total_plus << ",\n";
    ofs << "    \"total_reductions\": " << total_reds << ",\n";
    ofs << "    \"total_depth2_probes\": " << total_d2 << ",\n";
    ofs << "    \"total_orbit_jumps\": " << total_jumps << ",\n";
    ofs << "    \"total_returns_to_rank23\": " << total_returns_23 << ",\n";
    ofs << "    \"max_directed_flips_seen_at_rank23\": " << max_deg_23 << ",\n";
    ofs << "    \"min_factor_rank_sum_at_rank23\": " << min_rank_sum << ",\n";
    ofs << "    \"max_factor_rank_sum_at_rank23\": " << max_rank_sum << ",\n";
    ofs << "    \"distinct_rank23_invariants_discovered\": " << distinct_orbits << ",\n";
    ofs << "    \"distinct_rank23_rank_triple_multisets\": " << distinct_rank_profiles.size() << ",\n";
    ofs << "    \"isolated_rank23_orbits_discovered\": " << isolated_orbits << ",\n";
    ofs << "    \"best_verified_rank\": " << global.best_rank << ",\n";
    ofs << "    \"best_scheme_729_coords_verified\": " << (best_verified ? "true" : "false") << ",\n";
    ofs << "    \"witness_below_23_found\": " << (witness_below_23 ? "true" : "false") << ",\n";
    ofs << "    \"per_thread\": [\n";
    for (int t = 0; t < num_threads; ++t) {
        const auto& st = tstats[t];
        ofs << "      {\"tid\": " << st.tid
            << ", \"regime\": \"" << st.regime << "\""
            << ", \"flips\": " << st.flips
            << ", \"plus_transitions\": " << st.plus_transitions
            << ", \"reductions\": " << st.reductions
            << ", \"depth2_probes\": " << st.depth2_probes
            << ", \"orbit_jumps\": " << st.orbit_jumps
            << ", \"returns_to_23\": " << st.returns_to_23
            << ", \"best_rank_seen\": " << st.best_rank_seen << "}"
            << (t + 1 < num_threads ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  },\n";

    if (witness_below_23) {
        ofs << "  \"witness_below_23_scheme\": ";
        write_scheme_json(ofs, global.best_scheme, 2);
        ofs << ",\n";
    }

    ofs << "  \"laderman_23_scheme\": ";
    write_scheme_json(ofs, laderman, 2);
    ofs << ",\n";

    ofs << "  \"sample_distinct_rank23_invariants\": [\n";
    for (size_t i = 0; i < sample_orbits.size(); ++i) {
        write_orbit_json(ofs, sample_orbits[i], 4);
        ofs << (i + 1 < sample_orbits.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n";
    ofs << "}\n";
    ofs.close();

    std::cout << "[done] wall=" << std::fixed << std::setprecision(2) << wall_seconds << "s"
              << " flips=" << total_flips
              << " (" << static_cast<uint64_t>(total_flips / std::max(1e-6, wall_seconds)) << "/s)"
              << " plus=" << total_plus
              << " reds=" << total_reds
              << " d2_probes=" << total_d2
              << " distinct_rank23_orbits=" << distinct_orbits
              << " (rank_profiles=" << distinct_rank_profiles.size()
              << ", isolated=" << isolated_orbits
              << ", min_rk_sum=" << min_rank_sum
              << ", max_deg=" << max_deg_23 << ")"
              << " best_verified_rank=" << global.best_rank
              << " witness_below_23=" << (witness_below_23 ? "TRUE!!!" : "false") << "\n";

    return 0;
}
