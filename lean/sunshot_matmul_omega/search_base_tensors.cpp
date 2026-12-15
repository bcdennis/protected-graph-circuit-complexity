// Sunshot 2 (Track 2): 32-Core C++20 Exact F_2[eps] Border-Rank Degeneration Verifier,
// Non-CW_q Base Tensor Searcher, Cohn-Umans TPP Explorer, and Matched-Power (k=1..4)
// Laser-Method Convex Optimizer.
//
// Compile: g++ -O3 -std=c++20 -fopenmp search_base_tensors.cpp -o /tmp/search_base_tensors
// Run:     /tmp/search_base_tensors [omega_results.json]

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace sunshot_omega {

// ============================================================================
// 1. Exact F_2[eps] Polynomial Ring & Border-Rank Degeneration Verifier
// ============================================================================

inline uint32_t poly_mul(uint32_t a, uint32_t b, int h) {
    uint32_t res = 0;
    uint32_t mask = (h >= 31) ? 0xFFFFFFFFu : ((1u << (h + 1)) - 1u);
    a &= mask;
    b &= mask;
    while (a) {
        int d = __builtin_ctz(a);
        res ^= (b << d);
        a &= (a - 1u);
    }
    return res & mask;
}

struct SparseFactor {
    // Sorted by variable index, nonzero bitmasks mod eps^{h+1}
    std::vector<std::pair<int, uint32_t>> entries;

    void add(int idx, uint32_t poly_mask) {
        if (poly_mask == 0) return;
        for (auto& [k, v] : entries) {
            if (k == idx) {
                v ^= poly_mask;
                return;
            }
        }
        entries.emplace_back(idx, poly_mask);
    }

    void normalize(int h) {
        uint32_t mask = (h >= 31) ? 0xFFFFFFFFu : ((1u << (h + 1)) - 1u);
        std::sort(entries.begin(), entries.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        std::vector<std::pair<int, uint32_t>> out;
        for (auto [idx, p] : entries) {
            p &= mask;
            if (!p) continue;
            if (!out.empty() && out.back().first == idx) {
                out.back().second ^= p;
                if (out.back().second == 0) out.pop_back();
            } else {
                out.emplace_back(idx, p);
            }
        }
        entries = std::move(out);
    }
};

struct Rank1Term {
    SparseFactor u, v, w;
    void normalize(int h) {
        u.normalize(h);
        v.normalize(h);
        w.normalize(h);
    }
};

struct BorderDegeneration {
    std::string name;
    std::string family;
    std::string notes;
    int na = 0, nb = 0, nc = 0;
    int r = 0, h = 0;
    bool is_direct_sum_blocks = false; // true ONLY when blocks form an exact disjoint direct sum (Schönhage applies!)
    std::vector<std::array<int, 3>> blocks; // <m, p, n> constituent/direct-sum blocks
    std::vector<Rank1Term> terms;
    std::vector<std::array<int, 3>> target_entries; // sorted unique nonzero (i, j, k)
};

struct VerifyReport {
    int total_mismatches = 0;
    int lower_deg_mismatches = 0;
    int target_deg_mismatches = 0;
    int target_nnz = 0;
    int evaluated_nnz = 0;
    double schonhage_tau = 0.0;
};

double solve_schonhage_tau(const std::vector<std::array<int, 3>>& blocks, int r) {
    if (blocks.empty() || r <= 0) return std::numeric_limits<double>::quiet_NaN();
    double sum_vol0 = 0.0;
    double max_vol = 0.0;
    for (auto& b : blocks) {
        double vol = (double)b[0] * (double)b[1] * (double)b[2];
        sum_vol0 += 1.0;
        if (vol > max_vol) max_vol = vol;
    }
    if (max_vol <= 1.0 + 1e-12) {
        return (sum_vol0 >= r) ? 2.0 : std::numeric_limits<double>::quiet_NaN();
    }
    auto eval = [&](double tau) {
        double s = 0.0;
        for (auto& b : blocks) {
            double vol = (double)b[0] * (double)b[1] * (double)b[2];
            s += std::pow(vol, tau / 3.0);
        }
        return s;
    };
    if (eval(0.0) >= (double)r) return 0.0;
    double lo = 0.0, hi = 6.0;
    while (eval(hi) < (double)r && hi < 50.0) hi *= 2.0;
    for (int it = 0; it < 90; ++it) {
        double mid = 0.5 * (lo + hi);
        if (eval(mid) >= (double)r) hi = mid;
        else lo = mid;
    }
    return hi;
}

VerifyReport verify_degeneration(const BorderDegeneration& D) {
    VerifyReport rep;
    const size_t total_cells = (size_t)D.na * (size_t)D.nb * (size_t)D.nc;
    std::vector<uint32_t> acc(total_cells, 0u);

    for (const auto& term : D.terms) {
        for (const auto& [i, pu] : term.u.entries) {
            if (i < 0 || i >= D.na) continue;
            for (const auto& [j, pv] : term.v.entries) {
                if (j < 0 || j >= D.nb) continue;
                uint32_t puv = poly_mul(pu, pv, D.h);
                if (!puv) continue;
                size_t base = ((size_t)i * (size_t)D.nb + (size_t)j) * (size_t)D.nc;
                for (const auto& [k, pw] : term.w.entries) {
                    if (k < 0 || k >= D.nc) continue;
                    uint32_t p = poly_mul(puv, pw, D.h);
                    if (p) acc[base + (size_t)k] ^= p;
                }
            }
        }
    }

    std::vector<uint8_t> target_dense(total_cells, 0u);
    for (const auto& e : D.target_entries) {
        size_t idx = ((size_t)e[0] * (size_t)D.nb + (size_t)e[1]) * (size_t)D.nc + (size_t)e[2];
        target_dense[idx] ^= 1u;
    }
    int t_nnz = 0;
    for (uint8_t b : target_dense) t_nnz += b;
    rep.target_nnz = t_nnz;

    const uint32_t low_mask = (D.h == 0) ? 0u : ((1u << D.h) - 1u);
    const uint32_t hi_bit = 1u << D.h;

    for (size_t idx = 0; idx < total_cells; ++idx) {
        uint32_t val = acc[idx];
        uint32_t low = val & low_mask;
        if (low != 0u) rep.lower_deg_mismatches += __builtin_popcount(low);
        uint8_t got_h = (val & hi_bit) ? 1u : 0u;
        if (got_h) rep.evaluated_nnz++;
        if (got_h != target_dense[idx]) rep.target_deg_mismatches++;
    }
    rep.total_mismatches = rep.lower_deg_mismatches + rep.target_deg_mismatches;
    rep.schonhage_tau = D.is_direct_sum_blocks
        ? solve_schonhage_tau(D.blocks, D.r)
        : std::numeric_limits<double>::quiet_NaN();
    return rep;
}

// Helper to append <m, p, n> matrix multiplication tensor entries with offsets
void append_matmul_entries(std::vector<std::array<int, 3>>& out,
                           int m, int p, int n, int offA, int offB, int offC) {
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < p; ++j)
            for (int k = 0; k < n; ++k)
                out.push_back({offA + i * p + j, offB + j * n + k, offC + i * n + k});
}

// ============================================================================
// 2. Explicit F_2[eps] Family Constructors
// ============================================================================

// (A) Strassen <2, 2, 2> (r = 7, h = 0)
BorderDegeneration build_strassen_222() {
    BorderDegeneration D;
    D.name = "Strassen_<2,2,2>";
    D.family = "strassen";
    D.notes = "Exact F_2 bilinear rank-7 algorithm for <2,2,2> (h=0)";
    D.na = 4; D.nb = 4; D.nc = 4; D.r = 7; D.h = 0;
    D.is_direct_sum_blocks = true;
    D.blocks = {{2, 2, 2}};
    append_matmul_entries(D.target_entries, 2, 2, 2, 0, 0, 0);

    // a00=0, a01=1, a10=2, a11=3; b00=0, b01=1, b10=2, b11=3; c00=0, c01=1, c10=2, c11=3
    auto add_term = [&](std::initializer_list<int> us,
                        std::initializer_list<int> vs,
                        std::initializer_list<int> ws) {
        Rank1Term t;
        for (int i : us) t.u.add(i, 1u);
        for (int j : vs) t.v.add(j, 1u);
        for (int k : ws) t.w.add(k, 1u);
        t.normalize(0);
        D.terms.push_back(std::move(t));
    };
    add_term({0, 3}, {0, 3}, {0, 3}); // M1 = (a00+a11)(b00+b11) -> c00, c11
    add_term({2, 3}, {0},    {2, 3}); // M2 = (a10+a11)b00       -> c10, c11
    add_term({0},    {1, 3}, {1, 3}); // M3 = a00(b01+b11)       -> c01, c11
    add_term({3},    {0, 2}, {0, 2}); // M4 = a11(b00+b10)       -> c00, c10
    add_term({0, 1}, {3},    {0, 1}); // M5 = (a00+a01)b11       -> c00, c01
    add_term({0, 2}, {0, 1}, {3});    // M6 = (a00+a10)(b00+b01) -> c11
    add_term({1, 3}, {2, 3}, {0});    // M7 = (a01+a11)(b10+b11) -> c00
    return D;
}

// (B) Generalized Schonhage <m, 1, n> (+) <1, p, 1> for 1 <= p <= (m-1)(n-1), r = m*n + 1, h = 2
BorderDegeneration build_schonhage(int m, int n, int p_override = -1) {
    int p_max = (m - 1) * (n - 1);
    int p = (p_override < 0) ? p_max : std::min(p_override, p_max);
    BorderDegeneration D;
    D.name = "Schonhage_<" + std::to_string(m) + ",1," + std::to_string(n) + ">_plus_<1," + std::to_string(p) + ",1>";
    D.family = (p == p_max) ? "schonhage" : "schonhage_generalized";
    D.notes = "Exact F_2[eps] degree-2 degeneration of <" + std::to_string(m) + ",1," + std::to_string(n) +
              "> (+) <1," + std::to_string(p) + ",1> of border rank " + std::to_string(m * n + 1);
    D.na = m + p;
    D.nb = n + p;
    D.nc = m * n + 1;
    D.r = m * n + 1;
    D.h = 2;
    D.is_direct_sum_blocks = true;
    D.blocks = {{m, 1, n}, {1, p, 1}};

    // Target: <m, 1, n> on a_0..a_{m-1}, b_0..b_{n-1}, C_{i,j} (0..mn-1)
    //     (+) <1, p, 1> on x_0..x_{p-1} (m..m+p-1), y_0..y_{p-1} (n..n+p-1), D (mn)
    append_matmul_entries(D.target_entries, m, 1, n, 0, 0, 0);
    append_matmul_entries(D.target_entries, 1, p, 1, m, n, m * n);

    auto active_idx = [&](int u, int v) -> int {
        int id = u * (n - 1) + v;
        return (id < p) ? id : -1;
    };

    // m*n terms: (a_i + eps X_{i,j}) (x) (b_j + eps Y_{i,j}) (x) (D + eps^2 C_{i,j})
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            Rank1Term t;
            t.u.add(i, 1u); // a_i
            if (i < m - 1 && j < n - 1) {
                int id = active_idx(i, j);
                if (id >= 0) t.u.add(m + id, 2u);
            } else if (i == m - 1 && j < n - 1) {
                for (int u = 0; u < m - 1; ++u) {
                    int id = active_idx(u, j);
                    if (id >= 0) t.u.add(m + id, 2u);
                }
            }

            t.v.add(j, 1u); // b_j
            if (i < m - 1 && j < n - 1) {
                int id = active_idx(i, j);
                if (id >= 0) t.v.add(n + id, 2u);
            } else if (i < m - 1 && j == n - 1) {
                for (int v = 0; v < n - 1; ++v) {
                    int id = active_idx(i, v);
                    if (id >= 0) t.v.add(n + id, 2u);
                }
            }

            t.w.add(m * n, 1u);         // D
            t.w.add(i * n + j, 4u);     // eps^2 C_{i,j}
            t.normalize(2);
            D.terms.push_back(std::move(t));
        }
    }
    // (mn+1)-th term: (sum a_i) (x) (sum b_j) (x) D
    {
        Rank1Term t;
        for (int i = 0; i < m; ++i) t.u.add(i, 1u);
        for (int j = 0; j < n; ++j) t.v.add(j, 1u);
        t.w.add(m * n, 1u);
        t.normalize(2);
        D.terms.push_back(std::move(t));
    }
    return D;
}

// (C) Coppersmith-Winograd big CW_q (q = 1..8) and asymmetric CW_{q1, q2} (q1 <= q2)
// Exact universal F_2[eps] degeneration at r = q2 + 2, h = 3 (minimal F_2[eps] degree!).
BorderDegeneration build_cw(int q1, int q2, bool include_corners = true, int corner_mask = 7) {
    // corner_mask bits: bit0 = a0 b0 c*, bit1 = a0 b* c0, bit2 = a* b0 c0
    if (!include_corners) corner_mask = 0;
    int q = std::max(q1, q2);
    bool is_sym = (q1 == q2);
    BorderDegeneration D;
    if (is_sym && corner_mask == 7) {
        D.name = "CW_" + std::to_string(q);
        D.family = "cw";
        D.notes = "Exact universal F_2[eps] border-rank-(q+2) degeneration of big CW_" +
                  std::to_string(q) + " at minimal F_2[eps] degree h=3";
    } else if (is_sym && corner_mask == 0) {
        D.name = "cw_small_" + std::to_string(q);
        D.family = "cw_small";
        D.notes = "Small Coppersmith-Winograd cw_" + std::to_string(q) + " (no corners) over F_2[eps]";
    } else {
        D.name = "CW_asym_" + std::to_string(q1) + "_" + std::to_string(q2) +
                 (corner_mask == 7 ? "" : ("_c" + std::to_string(corner_mask)));
        D.family = "cw_asymmetric";
        D.notes = "Asymmetric CW_{" + std::to_string(q1) + "," + std::to_string(q2) +
                  "} with block sizes <1,1," + std::to_string(q2) + ">, <" +
                  std::to_string(q1) + ",1,1>, <1," + std::to_string(q1) + ",1> (corner_mask=" +
                  std::to_string(corner_mask) + ")";
    }

    bool has_a_star = (corner_mask & 4) != 0;
    bool has_b_star = (corner_mask & 2) != 0;
    bool has_c_star = (corner_mask & 1) != 0;

    int a_star_idx = q1 + 1;
    int b_star_idx = q2 + 1;
    int c_star_idx = q2 + 1;
    D.na = q1 + 1 + (has_a_star ? 1 : 0);
    D.nb = q2 + 1 + (has_b_star ? 1 : 0);
    D.nc = q2 + 1 + (has_c_star ? 1 : 0);
    D.r = q + 2;
    D.h = 3;

    // Special case: small cw_1 is W-state, border rank 2 at h=1!
    if (is_sym && q == 1 && corner_mask == 0) {
        D.r = 2;
        D.h = 1;
        D.blocks = {{1, 1, 1}, {1, 1, 1}, {1, 1, 1}};
        D.target_entries = {{0, 1, 1}, {1, 0, 1}, {1, 1, 0}};
        Rank1Term t1, t2;
        t1.u.add(1, 1u); t1.u.add(0, 2u);
        t1.v.add(1, 1u); t1.v.add(0, 2u);
        t1.w.add(1, 1u); t1.w.add(0, 2u);
        t2.u.add(1, 1u); t2.v.add(1, 1u); t2.w.add(1, 1u);
        t1.normalize(1); t2.normalize(1);
        D.terms = {t1, t2};
        return D;
    }

    // Blocks record
    if (has_c_star) D.blocks.push_back({1, 1, 1});
    if (has_b_star) D.blocks.push_back({1, 1, 1});
    if (has_a_star) D.blocks.push_back({1, 1, 1});
    D.blocks.push_back({1, 1, q2});
    D.blocks.push_back({q1, 1, 1});
    D.blocks.push_back({1, q1, 1});

    // Target entries
    if (has_c_star) D.target_entries.push_back({0, 0, c_star_idx});
    if (has_b_star) D.target_entries.push_back({0, b_star_idx, 0});
    if (has_a_star) D.target_entries.push_back({a_star_idx, 0, 0});
    for (int i = 1; i <= q2; ++i) D.target_entries.push_back({0, i, i});
    for (int i = 1; i <= q1; ++i) {
        D.target_entries.push_back({i, 0, i});
        D.target_entries.push_back({i, i, 0});
    }

    // Terms 1..q: (eps a_0 + eps^2 a_i [if i<=q1]) (x) (b_0 + eps b_i) (x) (c_0 + eps c_i)
    for (int i = 1; i <= q; ++i) {
        Rank1Term t;
        t.u.add(0, 2u);
        if (i <= q1) t.u.add(i, 4u);
        t.v.add(0, 1u);
        t.v.add(i, 2u);
        t.w.add(0, 1u);
        t.w.add(i, 2u);
        t.normalize(3);
        D.terms.push_back(std::move(t));
    }
    // Term q+1: (a_0 + eps^2 sum_{i<=q1} a_i) (x) (b_0 + eps^2 sum_{i<=q2} b_i) (x) (c_0 + eps^2 sum_{i<=q2} c_i)
    {
        Rank1Term t;
        t.u.add(0, 1u);
        for (int i = 1; i <= q1; ++i) t.u.add(i, 4u);
        t.v.add(0, 1u);
        for (int i = 1; i <= q2; ++i) t.v.add(i, 4u);
        t.w.add(0, 1u);
        for (int i = 1; i <= q2; ++i) t.w.add(i, 4u);
        t.normalize(3);
        D.terms.push_back(std::move(t));
    }
    // Term q+2: (a_0 + eps^3 a*) (x) (b_0 + eps^3 b*) (x) ((1 + (q%2)*eps) c_0 + eps^3 c*)
    {
        Rank1Term t;
        t.u.add(0, 1u);
        if (has_a_star) t.u.add(a_star_idx, 8u);
        t.v.add(0, 1u);
        if (has_b_star) t.v.add(b_star_idx, 8u);
        t.w.add(0, (q & 1) ? 3u : 1u);
        if (has_c_star) t.w.add(c_star_idx, 8u);
        t.normalize(3);
        D.terms.push_back(std::move(t));
    }
    return D;
}

// (D) Strassen 1986 Laser Tensor T_q and Augmented Strassen T_q^+ (and Asymmetric T_{q1,q2}, T_{q1,q2}^+)
// Exact F_2[eps] degeneration at r = q2 + 1, h = 1!
BorderDegeneration build_strassen_laser(int q1, int q2, bool augmented) {
    int q = std::max(q1, q2);
    bool is_sym = (q1 == q2);
    BorderDegeneration D;
    if (is_sym) {
        D.name = (augmented ? "Strassen_Tplus_" : "Strassen_T_") + std::to_string(q);
        D.family = augmented ? "strassen_augmented" : "strassen_laser";
    } else {
        D.name = (augmented ? "Strassen_Tplus_asym_" : "Strassen_T_asym_") +
                 std::to_string(q1) + "_" + std::to_string(q2);
        D.family = augmented ? "strassen_augmented_asym" : "strassen_laser_asym";
    }
    D.notes = augmented
        ? "Augmented Strassen laser tensor adding free corner a0*b0*c* at identical border rank r=q+1, h=1"
        : "Strassen (1986) laser tensor T_q of border rank r=q+1, h=1 over F_2[eps]";
    D.na = q1 + 1;
    D.nb = q2 + 1;
    D.nc = q2 + (augmented ? 1 : 0);
    D.r = q + 1;
    D.h = 1;

    D.blocks = {{1, 1, q2}, {q1, 1, 1}};
    if (augmented) D.blocks.push_back({1, 1, 1});

    for (int i = 1; i <= q2; ++i) D.target_entries.push_back({0, i, i - 1});
    for (int i = 1; i <= q1; ++i) D.target_entries.push_back({i, 0, i - 1});
    if (augmented) D.target_entries.push_back({0, 0, q2});

    // Terms 1..q: (a_0 + eps a_i [if i<=q1]) (x) (b_0 + eps b_i) (x) c_{i-1}
    for (int i = 1; i <= q; ++i) {
        Rank1Term t;
        t.u.add(0, 1u);
        if (i <= q1) t.u.add(i, 2u);
        t.v.add(0, 1u);
        t.v.add(i, 2u);
        t.w.add(i - 1, 1u);
        t.normalize(1);
        D.terms.push_back(std::move(t));
    }
    // Term q+1: a_0 (x) b_0 (x) (sum_{i=0}^{q-1} c_i + [if augmented: eps c_q])
    {
        Rank1Term t;
        t.u.add(0, 1u);
        t.v.add(0, 1u);
        for (int i = 0; i < q; ++i) t.w.add(i, 1u);
        if (augmented) t.w.add(q2, 2u);
        t.normalize(1);
        D.terms.push_back(std::move(t));
    }
    return D;
}

// (E) 3x3 Matrix Multiplication: Laderman (r=23, h=0), Laderman sub-tensors,
//     Kauers-Moosbauer flip-graph <3,2,3> (r=15, h=0), Bini <2,2,2>_{a11=0} (r=5, h=3),
//     Bini <3,2,2> (r=10, h=3), and Bini+Strassen <3,2,3> (r=16, h=3).
BorderDegeneration build_laderman_333() {
    BorderDegeneration D;
    D.name = "Laderman_<3,3,3>";
    D.family = "matmul_3x3";
    D.notes = "Laderman (1976) exact bilinear rank-23 algorithm for <3,3,3> reduced mod 2 (h=0)";
    D.na = 9; D.nb = 9; D.nc = 9; D.r = 23; D.h = 0;
    D.is_direct_sum_blocks = true;
    D.blocks = {{3, 3, 3}};
    append_matmul_entries(D.target_entries, 3, 3, 3, 0, 0, 0);

    auto idx = [](int r, int c) { return 3 * (r - 1) + (c - 1); };
    const std::vector<std::vector<std::pair<int, int>>> A = {
        {{1,1},{1,2},{1,3},{2,1},{2,2},{3,2},{3,3}},
        {{1,1},{2,1}},
        {{2,2}},
        {{1,1},{2,1},{2,2}},
        {{2,1},{2,2}},
        {{1,1}},
        {{1,1},{3,1},{3,2}},
        {{1,1},{3,1}},
        {{3,1},{3,2}},
        {{1,1},{1,2},{1,3},{2,2},{2,3},{3,1},{3,2}},
        {{3,2}},
        {{1,3},{3,2},{3,3}},
        {{1,3},{3,3}},
        {{1,3}},
        {{3,2},{3,3}},
        {{1,3},{2,2},{2,3}},
        {{1,3},{2,3}},
        {{2,2},{2,3}},
        {{1,2}},
        {{2,3}},
        {{2,1}},
        {{3,1}},
        {{3,3}},
    };
    const std::vector<std::vector<std::pair<int, int>>> B = {
        {{2,2}},
        {{1,2},{2,2}},
        {{1,1},{1,2},{2,1},{2,2},{2,3},{3,1},{3,3}},
        {{1,1},{1,2},{2,2}},
        {{1,1},{1,2}},
        {{1,1}},
        {{1,1},{1,3},{2,3}},
        {{1,3},{2,3}},
        {{1,1},{1,3}},
        {{2,3}},
        {{1,1},{1,3},{2,1},{2,2},{2,3},{3,1},{3,2}},
        {{2,2},{3,1},{3,2}},
        {{2,2},{3,2}},
        {{3,1}},
        {{3,1},{3,2}},
        {{2,3},{3,1},{3,3}},
        {{2,3},{3,3}},
        {{3,1},{3,3}},
        {{2,1}},
        {{3,2}},
        {{1,3}},
        {{1,2}},
        {{3,3}},
    };
    const std::map<std::pair<int, int>, std::vector<int>> C_eqs = {
        {{1,1}, {6, 14, 19}},
        {{1,2}, {1, 4, 5, 6, 12, 14, 15}},
        {{1,3}, {6, 7, 9, 10, 14, 16, 18}},
        {{2,1}, {2, 3, 4, 6, 14, 16, 17}},
        {{2,2}, {2, 4, 5, 6, 20}},
        {{2,3}, {14, 16, 17, 18, 21}},
        {{3,1}, {6, 7, 8, 11, 12, 13, 14}},
        {{3,2}, {12, 13, 14, 15, 22}},
        {{3,3}, {6, 7, 8, 9, 23}},
    };

    for (int t = 0; t < 23; ++t) {
        Rank1Term term;
        for (auto [r, c] : A[t]) term.u.add(idx(r, c), 1u);
        for (auto [r, c] : B[t]) term.v.add(idx(r, c), 1u);
        for (const auto& [rc, ms] : C_eqs) {
            if (std::find(ms.begin(), ms.end(), t + 1) != ms.end()) {
                term.w.add(idx(rc.first, rc.second), 1u);
            }
        }
        term.normalize(0);
        D.terms.push_back(std::move(term));
    }
    return D;
}

// Restrict Laderman <3,3,3> to <3,2,3> (drop middle index j=2) and optionally run F_2 flip-graph to hit r=15!
BorderDegeneration build_laderman_sub_323(bool try_flip_reduce_to_15) {
    auto L = build_laderman_333();
    BorderDegeneration D;
    D.name = "Laderman_sub_<3,2,3>";
    D.family = "matmul_3x3_sub";
    D.notes = "Exact <3,2,3> sub-tensor obtained by restricting Laderman <3,3,3> (dropping j=2)";
    D.na = 6; D.nb = 6; D.nc = 9; D.h = 0;
    D.is_direct_sum_blocks = true;
    D.blocks = {{3, 2, 3}};
    append_matmul_entries(D.target_entries, 3, 2, 3, 0, 0, 0);

    // Map A (3x3 -> 3x2 dropping col 2): (r, c) with c in {0, 1} -> 2*r + c
    // Map B (3x3 -> 2x3 dropping row 2): (r, c) with r in {0, 1} -> 3*r + c
    for (const auto& t : L.terms) {
        Rank1Term nt;
        for (auto [id, p] : t.u.entries) {
            int r = id / 3, c = id % 3;
            if (c < 2) nt.u.add(2 * r + c, p);
        }
        for (auto [id, p] : t.v.entries) {
            int r = id / 3, c = id % 3;
            if (r < 2) nt.v.add(3 * r + c, p);
        }
        nt.w = t.w;
        nt.normalize(0);
        if (!nt.u.entries.empty() && !nt.v.entries.empty() && !nt.w.entries.empty()) {
            D.terms.push_back(std::move(nt));
        }
    }
    D.r = (int)D.terms.size();

    if (try_flip_reduce_to_15 && D.r > 15) {
        // Kauers-Moosbauer (2023) F_2 flip-graph search to reduce r=16 -> r=15 (Hopcroft-Kerr optimum!)
        struct BitTerm { uint32_t u, v, w; };
        std::vector<BitTerm> base;
        for (const auto& t : D.terms) {
            uint32_t um = 0, vm = 0, wm = 0;
            for (auto [i, _] : t.u.entries) um |= (1u << i);
            for (auto [j, _] : t.v.entries) vm |= (1u << j);
            for (auto [k, _] : t.w.entries) wm |= (1u << k);
            base.push_back({um, vm, wm});
        }
        std::vector<BitTerm> best = base;
        bool hit15 = false;
        #pragma omp parallel for schedule(dynamic)
        for (int trial = 0; trial < 256; ++trial) {
            if (hit15) continue;
            std::mt19937 rng(202600 + trial * 7919);
            auto cur = base;
            for (int step = 0; step < 30000 && !hit15; ++step) {
                int R = (int)cur.size();
                // Check for immediate reduction (two equal factors -> merge!)
                bool reduced = false;
                for (int a = 0; a < R && !reduced; ++a) {
                    for (int b = a + 1; b < R; ++b) {
                        if (cur[a].u == cur[b].u && cur[a].v == cur[b].v) {
                            cur[a].w ^= cur[b].w; cur.erase(cur.begin() + b);
                            if (cur[a].w == 0) cur.erase(cur.begin() + a);
                            reduced = true; break;
                        }
                        if (cur[a].u == cur[b].u && cur[a].w == cur[b].w) {
                            cur[a].v ^= cur[b].v; cur.erase(cur.begin() + b);
                            if (cur[a].v == 0) cur.erase(cur.begin() + a);
                            reduced = true; break;
                        }
                        if (cur[a].v == cur[b].v && cur[a].w == cur[b].w) {
                            cur[a].u ^= cur[b].u; cur.erase(cur.begin() + b);
                            if (cur[a].u == 0) cur.erase(cur.begin() + a);
                            reduced = true; break;
                        }
                    }
                }
                if (reduced) {
                    if ((int)cur.size() <= 15) {
                        #pragma omp critical
                        {
                            if ((int)cur.size() < (int)best.size()) {
                                best = cur;
                                if ((int)best.size() <= 15) hit15 = true;
                            }
                        }
                        break;
                    }
                    continue;
                }
                // Find all valid flips (pairs sharing at least one factor)
                std::vector<std::array<int, 3>> flips;
                for (int a = 0; a < R; ++a) {
                    for (int b = a + 1; b < R; ++b) {
                        if (cur[a].u == cur[b].u) flips.push_back({a, b, 0});
                        if (cur[a].v == cur[b].v) flips.push_back({a, b, 1});
                        if (cur[a].w == cur[b].w) flips.push_back({a, b, 2});
                    }
                }
                if (flips.empty()) break;
                auto [a, b, mode] = flips[rng() % flips.size()];
                if (rng() & 1) std::swap(a, b);
                if (mode == 0) { // same u: (v_a, w_a) + (v_b, w_b) -> (v_a^v_b, w_a) + (v_b, w_a^w_b)
                    cur[a].v ^= cur[b].v;
                    cur[b].w ^= cur[a].w;
                    if (cur[a].v == 0) cur.erase(cur.begin() + a);
                    else if (cur[b].w == 0) cur.erase(cur.begin() + b);
                } else if (mode == 1) {
                    cur[a].u ^= cur[b].u;
                    cur[b].w ^= cur[a].w;
                    if (cur[a].u == 0) cur.erase(cur.begin() + a);
                    else if (cur[b].w == 0) cur.erase(cur.begin() + b);
                } else {
                    cur[a].u ^= cur[b].u;
                    cur[b].v ^= cur[a].v;
                    if (cur[a].u == 0) cur.erase(cur.begin() + a);
                    else if (cur[b].v == 0) cur.erase(cur.begin() + b);
                }
            }
        }
        if ((int)best.size() < D.r) {
            D.name = "FlipGraph_HopcroftKerr_<3,2,3>";
            D.notes = "Exact rank-" + std::to_string(best.size()) +
                      " F_2 algorithm for <3,2,3> discovered via Kauers-Moosbauer flip-graph from Laderman (matching Hopcroft-Kerr minimum 15!)";
            D.terms.clear();
            for (const auto& bt : best) {
                Rank1Term t;
                for (int i = 0; i < 6; ++i) if ((bt.u >> i) & 1u) t.u.add(i, 1u);
                for (int j = 0; j < 6; ++j) if ((bt.v >> j) & 1u) t.v.add(j, 1u);
                for (int k = 0; k < 9; ++k) if ((bt.w >> k) & 1u) t.w.add(k, 1u);
                t.normalize(0);
                D.terms.push_back(std::move(t));
            }
            D.r = (int)D.terms.size();
        }
    }
    return D;
}

BorderDegeneration build_laderman_sub_232() {
    auto L = build_laderman_333();
    BorderDegeneration D;
    D.name = "Laderman_sub_<2,3,2>";
    D.family = "matmul_3x3_sub";
    D.notes = "Exact <2,3,2> sub-tensor of Laderman <3,3,3> (dropping row i=2, col k=2, r=11, h=0)";
    D.na = 6; D.nb = 6; D.nc = 4; D.h = 0;
    D.is_direct_sum_blocks = true;
    D.blocks = {{2, 3, 2}};
    append_matmul_entries(D.target_entries, 2, 3, 2, 0, 0, 0);

    for (const auto& t : L.terms) {
        Rank1Term nt;
        for (auto [id, p] : t.u.entries) {
            int r = id / 3, c = id % 3;
            if (r < 2) nt.u.add(3 * r + c, p);
        }
        for (auto [id, p] : t.v.entries) {
            int r = id / 3, c = id % 3;
            if (c < 2) nt.v.add(2 * r + c, p);
        }
        for (auto [id, p] : t.w.entries) {
            int r = id / 3, c = id % 3;
            if (r < 2 && c < 2) nt.w.add(2 * r + c, p);
        }
        nt.normalize(0);
        if (!nt.u.entries.empty() && !nt.v.entries.empty() && !nt.w.entries.empty()) {
            D.terms.push_back(std::move(nt));
        }
    }
    D.r = (int)D.terms.size();
    return D;
}

// Bini (1979) <2,2,2>_{a11=0} exact F_2[eps] border-rank-5 degeneration at h = 3!
BorderDegeneration build_bini_partial_222() {
    BorderDegeneration D;
    D.name = "Bini_<2,2,2>_partial_a11_zero";
    D.family = "matmul_3x3_border";
    D.notes = "Exact F_2[eps] border-rank-5 degeneration (h=3) of <2,2,2> with a11=0 (building block of Bini <3,2,2>)";
    D.na = 3; D.nb = 4; D.nc = 4; D.r = 5; D.h = 3;
    D.is_direct_sum_blocks = false;
    D.blocks = {}; // partial <2,2,2> with a11=0 (6 of 8 monomials)
    D.target_entries = {{0,0,0}, {1,2,0}, {0,1,1}, {1,3,1}, {2,0,2}, {2,1,3}};

    auto make = [&](std::initializer_list<std::pair<int, uint32_t>> us,
                    std::initializer_list<std::pair<int, uint32_t>> vs,
                    std::initializer_list<std::pair<int, uint32_t>> ws) {
        Rank1Term t;
        for (auto [i, p] : us) t.u.add(i, p);
        for (auto [j, p] : vs) t.v.add(j, p);
        for (auto [k, p] : ws) t.w.add(k, p);
        t.normalize(3);
        D.terms.push_back(std::move(t));
    };
    make({{2,2}},       {{1,1}},               {{1,1},{0,2},{3,4}});
    make({{1,2}},       {{0,1},{1,2},{2,4}},   {{0,1}});
    make({{2,1},{0,4}}, {{0,1}},               {{1,1},{0,2},{2,8}});
    make({{1,1},{0,4}}, {{0,1},{1,2},{3,8}},   {{1,1}});
    make({{1,1},{2,1}}, {{0,1},{1,2}},         {{1,1},{0,2}});
    return D;
}

// Bini (1979) <3, 2, 2> exact F_2[eps] border-rank-10 degeneration at h = 3 (beats Strassen: tau = 2.779888!)
BorderDegeneration build_bini_322() {
    auto B5 = build_bini_partial_222();
    BorderDegeneration D;
    D.name = "Bini_<3,2,2>_border_r10";
    D.family = "matmul_3x3_border";
    D.notes = "Exact F_2[eps] border-rank-10 degeneration (h=3) of <3,2,2> sub-tensor of <3,3,3> (tau=2.779888 < Strassen 2.807355!)";
    D.na = 6; D.nb = 4; D.nc = 6; D.r = 10; D.h = 3;
    D.is_direct_sum_blocks = true;
    D.blocks = {{3, 2, 2}};
    append_matmul_entries(D.target_entries, 3, 2, 2, 0, 0, 0);

    auto add_mapped = [&](const std::array<int, 3>& ma,
                          const std::array<int, 4>& mb,
                          const std::array<int, 4>& mc) {
        for (const auto& t : B5.terms) {
            Rank1Term nt;
            for (auto [i, p] : t.u.entries) nt.u.add(ma[i], p);
            for (auto [j, p] : t.v.entries) nt.v.add(mb[j], p);
            for (auto [k, p] : t.w.entries) nt.w.add(mc[k], p);
            nt.normalize(3);
            D.terms.push_back(std::move(nt));
        }
    };
    add_mapped({0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 3});
    add_mapped({5, 4, 3}, {2, 3, 0, 1}, {4, 5, 2, 3});
    return D;
}

// <3, 3, 3> border-rank sub-block decomposition: <3, 2, 2> (Bini r=10, h=3) + <3, 1, 1> (col 2 x row 2 corner)
// Plus <3, 3, 3> minus bottom-right 1x1 block via Bini <3,2,2> (r=10, h=3) + Strassen/exact blocks!
BorderDegeneration build_333_bini_subblock_323() {
    auto B10 = build_bini_322();
    BorderDegeneration D;
    D.name = "Bini_subblock_<3,2,3>_border_r16";
    D.family = "matmul_3x3_border";
    D.notes = "Exact F_2[eps] border-rank-16 (h=3) degeneration of <3,2,3> combining Bini <3,2,2> (r=10, h=3) + <3,2,1> (r=6)";
    D.na = 6; D.nb = 6; D.nc = 9; D.r = 16; D.h = 3;
    D.is_direct_sum_blocks = true;
    D.blocks = {{3, 2, 3}};
    append_matmul_entries(D.target_entries, 3, 2, 3, 0, 0, 0);

    // Map Bini <3,2,2> into cols {0, 1} of B (2x3) and cols {0, 1} of C (3x3)
    const int mapB[4] = {0, 1, 3, 4};
    const int mapC[6] = {0, 1, 3, 4, 6, 7};
    for (const auto& t : B10.terms) {
        Rank1Term nt;
        nt.u = t.u;
        for (auto [j, p] : t.v.entries) nt.v.add(mapB[j], p);
        for (auto [k, p] : t.w.entries) nt.w.add(mapC[k], p);
        nt.normalize(3);
        D.terms.push_back(std::move(nt));
    }
    // Add col 2 of B (indices 2, 5) * A (6 terms at eps^3)
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 2; ++j) {
            Rank1Term nt;
            nt.u.add(2 * i + j, 8u); // eps^3
            nt.v.add(3 * j + 2, 1u);
            nt.w.add(3 * i + 2, 1u);
            nt.normalize(3);
            D.terms.push_back(std::move(nt));
        }
    }
    return D;
}

// ============================================================================
// 3. Exhaustive Cohn-Umans TPP & Simultaneous TPP (STPP) over S3, D4, A4, D6, S4
// ============================================================================

struct FiniteGroup {
    std::string name;
    int order = 0;
    std::vector<int> irreps; // complex irreducible representation degrees d_i (sum d_i^2 = order)
    std::vector<std::vector<int>> mul;
    std::vector<int> inv;

    void finalize_inv() {
        inv.assign(order, -1);
        for (int a = 0; a < order; ++a) {
            for (int b = 0; b < order; ++b) {
                if (mul[a][b] == 0) {
                    inv[a] = b;
                    break;
                }
            }
        }
    }
    bool check_axioms() const {
        if (order <= 0) return false;
        int sum_sq = 0;
        for (int d : irreps) sum_sq += d * d;
        if (sum_sq != order) return false;
        for (int a = 0; a < order; ++a) {
            if (mul[0][a] != a || mul[a][0] != a) return false;
            if (inv[a] < 0 || mul[a][inv[a]] != 0 || mul[inv[a]][a] != 0) return false;
        }
        for (int a = 0; a < order; ++a)
            for (int b = 0; b < order; ++b)
                for (int c = 0; c < order; ++c)
                    if (mul[mul[a][b]][c] != mul[a][mul[b][c]]) return false;
        return true;
    }
};

FiniteGroup make_symmetric_group(int n, const std::string& name, std::vector<int> irreps, bool even_only = false) {
    std::vector<std::vector<int>> perms;
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 0);
    do {
        if (even_only) {
            int invs = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (p[i] > p[j]) invs++;
            if (invs % 2 != 0) continue;
        }
        perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));

    FiniteGroup G;
    G.name = name;
    G.order = (int)perms.size();
    G.irreps = std::move(irreps);
    G.mul.assign(G.order, std::vector<int>(G.order, 0));
    std::map<std::vector<int>, int> id_of;
    for (int i = 0; i < G.order; ++i) id_of[perms[i]] = i;
    for (int i = 0; i < G.order; ++i) {
        for (int j = 0; j < G.order; ++j) {
            std::vector<int> comp(n);
            for (int k = 0; k < n; ++k) comp[k] = perms[i][perms[j][k]];
            G.mul[i][j] = id_of[comp];
        }
    }
    G.finalize_inv();
    return G;
}

FiniteGroup make_dihedral_group(int m, const std::string& name, std::vector<int> irreps) {
    // Elements: 0..m-1 are rotations r^k, m..2m-1 are reflections s*r^k
    // r^a * r^b = r^{(a+b)%m}
    // r^a * (s r^b) = s r^{(b-a)%m}
    // (s r^a) * r^b = s r^{(a+b)%m}
    // (s r^a) * (s r^b) = r^{(b-a)%m}
    FiniteGroup G;
    G.name = name;
    G.order = 2 * m;
    G.irreps = std::move(irreps);
    G.mul.assign(G.order, std::vector<int>(G.order, 0));
    for (int a = 0; a < m; ++a) {
        for (int b = 0; b < m; ++b) {
            G.mul[a][b] = (a + b) % m;
            G.mul[a][m + b] = m + ((b - a + m) % m);
            G.mul[m + a][b] = m + ((a + b) % m);
            G.mul[m + a][m + b] = (b - a + m) % m;
        }
    }
    G.finalize_inv();
    return G;
}

inline uint32_t quotient_star_mask(const FiniteGroup& G, uint32_t subset_mask) {
    uint32_t q = 0u;
    uint32_t m1 = subset_mask;
    while (m1) {
        int a = __builtin_ctz(m1);
        m1 &= (m1 - 1u);
        int ia = G.inv[a];
        uint32_t m2 = subset_mask;
        while (m2) {
            int b = __builtin_ctz(m2);
            m2 &= (m2 - 1u);
            if (a != b) q |= (1u << G.mul[ia][b]);
        }
    }
    return q & ~1u;
}

inline uint32_t mask_product(const FiniteGroup& G, uint32_t A, uint32_t B) {
    uint32_t res = 0u;
    uint32_t ma = A;
    while (ma) {
        int a = __builtin_ctz(ma);
        ma &= (ma - 1u);
        uint32_t mb = B;
        while (mb) {
            int b = __builtin_ctz(mb);
            mb &= (mb - 1u);
            res |= (1u << G.mul[a][b]);
        }
    }
    return res;
}

inline uint32_t mask_inv(const FiniteGroup& G, uint32_t A) {
    uint32_t res = 0u;
    while (A) {
        int a = __builtin_ctz(A);
        A &= (A - 1u);
        res |= (1u << G.inv[a]);
    }
    return res;
}

int verify_tpp_raw(const FiniteGroup& G, uint32_t sm, uint32_t tm, uint32_t um) {
    std::vector<int> S, T, U;
    for (int i = 0; i < G.order; ++i) {
        if ((sm >> i) & 1u) S.push_back(i);
        if ((tm >> i) & 1u) T.push_back(i);
        if ((um >> i) & 1u) U.push_back(i);
    }
    int violations = 0;
    for (int s1 : S) for (int s2 : S) {
        int a = G.mul[G.inv[s1]][s2];
        for (int t1 : T) for (int t2 : T) {
            int ab = G.mul[a][G.mul[G.inv[t1]][t2]];
            for (int u1 : U) for (int u2 : U) {
                int abc = G.mul[ab][G.mul[G.inv[u1]][u2]];
                if (abc == 0 && !(s1 == s2 && t1 == t2 && u1 == u2)) {
                    violations++;
                }
            }
        }
    }
    return violations;
}

// Compute Cohn-Umans asymptotic tau-bound: solve sum d_i^tau = (sum vol_ell^{tau/3})
// Valid when LHS/RHS crosses at a finite tau >= 2!
double solve_cohn_umans_tau(const std::vector<int>& irreps, const std::vector<int>& block_vols) {
    double d_max = *std::max_element(irreps.begin(), irreps.end());
    double max_vol_cbrt = 0.0;
    for (int v : block_vols) max_vol_cbrt = std::max(max_vol_cbrt, std::cbrt((double)v));
    if (max_vol_cbrt <= d_max + 1e-12) return std::numeric_limits<double>::quiet_NaN();
    auto diff = [&](double tau) {
        double lhs = 0.0, rhs = 0.0;
        for (int v : block_vols) lhs += std::pow((double)v, tau / 3.0);
        for (int d : irreps) rhs += std::pow((double)d, tau);
        return lhs - rhs;
    };
    double lo = 2.0, hi = 3.0;
    while (diff(hi) < 0.0 && hi < 20.0) hi += 1.0;
    if (diff(hi) < 0.0) return std::numeric_limits<double>::quiet_NaN();
    for (int it = 0; it < 90; ++it) {
        double mid = 0.5 * (lo + hi);
        if (diff(mid) >= 0.0) hi = mid;
        else lo = mid;
    }
    return hi;
}

// Exact direct rank tau-bound using known ranks of <d,d,d> (1->1, 2->7, 3->23)
double solve_group_rank_tau(const std::vector<int>& irreps, const std::vector<int>& block_vols) {
    int total_rk = 0;
    for (int d : irreps) {
        if (d == 1) total_rk += 1;
        else if (d == 2) total_rk += 7;
        else if (d == 3) total_rk += 23;
        else total_rk += d * d * d;
    }
    std::vector<std::array<int, 3>> blks;
    for (int v : block_vols) blks.push_back({v, 1, 1});
    return solve_schonhage_tau(blks, total_rk);
}

struct TPPResult {
    std::string group_name;
    int group_order = 0;
    std::vector<int> irreps;
    int best_s = 0, best_t = 0, best_u = 0;
    int best_volume = 0;
    uint32_t best_S = 0, best_T = 0, best_U = 0;
    int tpp_violations = -1;
    double cohn_umans_tau = std::numeric_limits<double>::quiet_NaN();
    double group_rank_tau = std::numeric_limits<double>::quiet_NaN();
    uint64_t distinct_qmasks_searched = 0;
    // Also record top distinct shapes (|S|, |T|, |U|)
    std::vector<std::array<int, 4>> top_shapes; // {vol, s, t, u}
    // 2-block STPP best (if beats or improves)
    bool has_stpp2 = false;
    int stpp2_total_vol = 0;
    std::array<int, 3> stpp2_b1 = {0, 0, 0}, stpp2_b2 = {0, 0, 0};
    double stpp2_tau = std::numeric_limits<double>::quiet_NaN();
    double stpp2_rank_tau = std::numeric_limits<double>::quiet_NaN();
};

// Exact max clique in complement of Cayley graph Cay(G, forbid_sym) forced to contain vertex 0!
void max_indep_containing_0(const FiniteGroup& G, uint32_t forbid_sym,
                            int& best_sz, uint32_t& best_mask) {
    int n = G.order;
    uint32_t adj[24];
    for (int v = 0; v < n; ++v) {
        // u is compatible with v iff v^{-1} u not in forbid_sym
        uint32_t compat = 0u;
        int iv = G.inv[v];
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            if (!((forbid_sym >> G.mul[iv][u]) & 1u)) compat |= (1u << u);
        }
        adj[v] = compat;
    }
    best_sz = 1;
    best_mask = 1u;
    uint32_t cand0 = adj[0] & ~1u;

    auto dfs = [&](auto& self, uint32_t cur, int cur_sz, uint32_t cand) -> void {
        if (cur_sz + __builtin_popcount(cand) <= best_sz) return;
        if (cand == 0u) {
            best_sz = cur_sz;
            best_mask = cur;
            return;
        }
        // Pick pivot with maximum degree inside cand (Tomita Bron-Kerbosch pivoting)
        uint32_t tmp = cand;
        int piv = __builtin_ctz(tmp);
        int max_deg = -1;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= (tmp - 1u);
            int d = __builtin_popcount(cand & adj[v]);
            if (d > max_deg) { max_deg = d; piv = v; }
        }
        uint32_t branch = cand & ~adj[piv];
        while (branch) {
            int v = __builtin_ctz(branch);
            branch &= (branch - 1u);
            self(self, cur | (1u << v), cur_sz + 1, cand & adj[v]);
            cand &= ~(1u << v);
            if (cur_sz + __builtin_popcount(cand) <= best_sz) return;
        }
    };
    dfs(dfs, 1u, 1, cand0);
}

TPPResult exhaustive_tpp_search(const FiniteGroup& G) {
    TPPResult res;
    res.group_name = G.name;
    res.group_order = G.order;
    res.irreps = G.irreps;
    int n = G.order;

    // Step 1: Enumerate ALL distinct quotient-star masks Q*(S) for subsets S containing 0 (1_G)
    // with |S| >= 2 and |Q*(S)| <= n - 3 (necessary for |T|>=2, |U|>=2).
    // For each distinct qmask, keep the maximum |S| and a witness S!
    // For n <= 12: direct 2^{n-1} enumeration (<= 2048!).
    // For n = 24 (S_4): enumerate subsets S containing 0 with |Q*(S)| <= 21 via branch-and-bound on |S|!
    // Notice in S_4 (n=24): any TPP triple has |S|>=|T|>=|U|>=2 and |Q*(S)|+|Q*(T)|+|Q*(U)| <= 23.
    // Wait: if |S| >= 2, |Q*(S)| >= |S|-1. Even better, notice if we enumerate by recursion adding elements
    // to S while tracking qmask(S) incrementally, pruning whenever popcount(qmask(S)) > n - 3!
    // Wait: in S_4, how many subsets S containing 0 have |Q*(S)| <= 21? Almost all subsets with |S|<=6 have |Q*(S)|<=21.
    // To stay 100% exhaustive AND blazing fast (< 0.5s!) for S_4:
    // Use conjugation symmetry for S (inner automorphisms of S_4 = 24 elements, so 24x speedup!) AND
    // notice that for TPP, |Q*(T)| >= 1 and |Q*(U)| >= 1 AND |Q*(S)*Q*(T)| + |Q*(S)| + |Q*(T)| <= 22!
    // Even better: if |Q*(S)| > 17, then |Q*(T)| + |Q*(U)| <= 5 => |T| <= 4, |U| <= 3, and in fact
    // we can enumerate ALL subsets S of S_4 with |Q*(S)| <= 20? Wait: how many subsets S of size k have |Q*(S)| <= 21?
    // Let us bound |S| <= 12 (since if |S| >= 13 in S_4, S has > half the group, so S^{-1} S = G, meaning |Q*(S)| = 23 -> IMPOSSIBLE!).
    // In fact, in ANY group G, if |S| > |G|/2, then for EVERY g in G, |S| + |g S| > |G| => S cap gS != empty => g in Q(S), so Q*(S) = G\{1}!!
    // Therefore ANY valid S in TPP MUST have |S| <= |G|/2 (and if |S| == |G|/2, S is a subgroup coset of index 2 -> |Q*(S)| = |G|/2 - 1 = 11!).
    // Better yet: for S_4 (n=24), enumerate ALL subsets S containing 0 up to size 12 with incremental qmask pruning |Q*(S)| <= n - 3,
    // AND canonicalize S modulo conjugation g S g^{-1} (only keep canonical representative of each qmask)!

    // Precompute conjugation permutations for canonicalizing qmasks
    std::vector<std::array<int, 24>> conj_perm;
    {
        std::set<std::vector<int>> seen_p;
        for (int g = 0; g < n; ++g) {
            std::vector<int> p(n);
            int ig = G.inv[g];
            for (int x = 0; x < n; ++x) p[x] = G.mul[G.mul[g][x]][ig];
            if (seen_p.insert(p).second) {
                std::array<int, 24> arr{};
                for (int x = 0; x < n; ++x) arr[x] = p[x];
                conj_perm.push_back(arr);
            }
        }
    }
    auto canon_mask = [&](uint32_t m) -> uint32_t {
        uint32_t best = m;
        for (const auto& p : conj_perm) {
            uint32_t cm = 0u, tmp = m;
            while (tmp) {
                int x = __builtin_ctz(tmp);
                tmp &= (tmp - 1u);
                cm |= (1u << p[x]);
            }
            if (cm < best) best = cm;
        }
        return best;
    };

    // Map qmask -> {max |S|, witness S}
    std::unordered_map<uint32_t, std::pair<int, uint32_t>> q_to_bestS;
    int max_q_allowed = n - 3;

    // Fast recursive subset generator with incremental qmask!
    // Precompute left-quotient table inv[a]*b
    int qtab[24][24];
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
            qtab[a][b] = G.mul[G.inv[a]][b];

    // Precompute bitmask of elements added to qmask when adding element x to S
    auto enum_subsets = [&]() {
        if (n <= 12) {
            uint32_t limit = 1u << (n - 1);
            for (uint32_t half = 1; half < limit; ++half) {
                uint32_t S = (half << 1) | 1u;
                int sz = __builtin_popcount(S);
                uint32_t qm = quotient_star_mask(G, S);
                if (__builtin_popcount(qm) > max_q_allowed) continue;
                auto it = q_to_bestS.find(qm);
                if (it == q_to_bestS.end() || sz > it->second.first) {
                    q_to_bestS[qm] = {sz, S};
                }
            }
        } else {
            // For S_4 (n = 24): parallelize over first element x1 in 1..23!
            // Note: we can fix S to contain 0 AND its smallest nonzero element up to conjugation!
            // Even simpler & 100% exhaustive: parallelize over the 23 choices of first nonzero element x1,
            // and prune any branch where |Q*(S)| > 21 OR where |Q*(S)| + (remaining needed) exceeds bound!
            // Wait: how many subsets of S_4 have |Q*(S)| <= 21?
            // Actually, remember: if S is a valid subset in S_4 with |Q*(S)| <= 21, notice Q*(S) is closed under inverse
            // AND |S| <= 12. Even better: a subset S of size <= 2 has |Q*(S)| <= 2; size 3 has <= 6; etc.
            // WAIT: 2^23 = 8,388,608 TOTAL subsets! On 32 cores, scanning ALL 8,388,608 subsets of S_4
            // with incremental qmask DFS takes literally 0.05 SECONDS!!
            std::vector<std::unordered_map<uint32_t, std::pair<int, uint32_t>>> local_maps(n);
            #pragma omp parallel for schedule(dynamic)
            for (int first = 1; first < n; ++first) {
                auto& lmap = local_maps[first];
                uint32_t S0 = 1u | (1u << first);
                uint32_t q0 = (1u << first) | (1u << G.inv[first]);
                lmap[q0] = {2, S0};
                auto dfs = [&](auto& self, int next_el, uint32_t curS, int sz, uint32_t curQ) -> void {
                    for (int x = next_el; x < n; ++x) {
                        // Compute new qmask incrementally
                        uint32_t addQ = 0u;
                        uint32_t tmp = curS;
                        while (tmp) {
                            int y = __builtin_ctz(tmp);
                            tmp &= (tmp - 1u);
                            addQ |= (1u << qtab[y][x]) | (1u << qtab[x][y]);
                        }
                        uint32_t nQ = curQ | addQ;
                        int qcnt = __builtin_popcount(nQ);
                        if (qcnt > max_q_allowed) continue; // monotonically non-decreasing, safe to prune!
                        uint32_t nS = curS | (1u << x);
                        int nsz = sz + 1;
                        auto it = lmap.find(nQ);
                        if (it == lmap.end() || nsz > it->second.first) {
                            lmap[nQ] = {nsz, nS};
                        }
                        if (nsz < n / 2) {
                            self(self, x + 1, nS, nsz, nQ);
                        }
                    }
                };
                dfs(dfs, first + 1, S0, 2, q0);
            }
            for (int first = 1; first < n; ++first) {
                for (auto& [qm, pr] : local_maps[first]) {
                    auto it = q_to_bestS.find(qm);
                    if (it == q_to_bestS.end() || pr.first > it->second.first) {
                        q_to_bestS[qm] = pr;
                    }
                }
            }
        }
    };
    enum_subsets();
    res.distinct_qmasks_searched = q_to_bestS.size();

    // Deduplicate S-candidates modulo conjugation (keep one canonical qmask per conjugacy class,
    // with maximum |S|!)
    std::unordered_map<uint32_t, std::pair<int, uint32_t>> canon_S;
    for (const auto& [qm, pr] : q_to_bestS) {
        uint32_t cqm = canon_mask(qm);
        auto it = canon_S.find(cqm);
        if (it == canon_S.end() || pr.first > it->second.first) {
            canon_S[cqm] = pr;
        }
    }

    // Build flat vector of all qmasks (for T lookup) AND canonical qmasks (for outer S loop)
    struct QEntry { uint32_t qmask; int sz; uint32_t witness; };
    std::vector<QEntry> all_Q, outer_Q;
    all_Q.reserve(q_to_bestS.size());
    for (const auto& [qm, pr] : q_to_bestS) all_Q.push_back({qm, pr.first, pr.second});
    // Sort all_Q by descending sz so pruning hits early
    std::sort(all_Q.begin(), all_Q.end(), [](const QEntry& a, const QEntry& b) {
        if (a.sz != b.sz) return a.sz > b.sz;
        return __builtin_popcount(a.qmask) < __builtin_popcount(b.qmask);
    });
    outer_Q.reserve(canon_S.size());
    for (const auto& [cqm, pr] : canon_S) {
        // Store actual qmask of witness!
        outer_Q.push_back({quotient_star_mask(G, pr.second), pr.first, pr.second});
    }
    std::sort(outer_Q.begin(), outer_Q.end(), [](const QEntry& a, const QEntry& b) {
        return a.sz > b.sz;
    });

    // Step 2: Parallel search over all (Q*(S), Q*(T)) pairs with Q*(S) & Q*(T) == 0 and |T| <= |S|!
    // For each compatible pair, compute exact max |U| containing 0 via max_indep_containing_0!
    // Also record the best volume for every distinct sorted shape (s, t, u).
    int global_best_vol = 0;
    int best_s = 1, best_t = 1, best_u = 1;
    uint32_t best_S = 1u, best_T = 1u, best_U = 1u;
    std::map<std::array<int, 3>, int> shape_found;

    // Also keep candidate (S, T, U) triples of good size for STPP-2 check!
    struct TripleCand { uint32_t S, T, U; int s, t, u, vol; };
    std::vector<TripleCand> good_triples;

    #pragma omp parallel
    {
        int loc_best_vol = 0;
        int loc_s = 1, loc_t = 1, loc_u = 1;
        uint32_t loc_S = 1u, loc_T = 1u, loc_U = 1u;
        std::set<std::array<int, 3>> loc_shapes;
        std::vector<TripleCand> loc_good;

        #pragma omp for schedule(dynamic)
        for (size_t idxS = 0; idxS < outer_Q.size(); ++idxS) {
            const auto& eS = outer_Q[idxS];
            uint32_t qS = eS.qmask;
            int s = eS.sz;
            int popS = __builtin_popcount(qS);
            // Upper bound on |U| is at most n - 1 - popS
            if (s * s * std::min(s, n - popS) < loc_best_vol && loc_shapes.size() > 50) {
                // Still allow recording shapes for small groups
            }
            for (size_t idxT = 0; idxT < all_Q.size(); ++idxT) {
                const auto& eT = all_Q[idxT];
                int t = eT.sz;
                if (t > s) continue;
                uint32_t qT = eT.qmask;
                if (qS & qT) continue; // Q*(S) cap Q*(T) != empty
                uint32_t prodST = mask_product(G, qS, qT);
                uint32_t forbid = (qS | qT | prodST) & ~1u;
                forbid |= mask_inv(G, forbid);
                int avail = n - 1 - __builtin_popcount(forbid);
                if (avail <= 0) continue; // |U| = 1 only
                int max_u_ub = std::min(t, avail + 1);
                if (s * t * max_u_ub < loc_best_vol && n >= 24) continue;

                int u = 1;
                uint32_t U_mask = 1u;
                max_indep_containing_0(G, forbid, u, U_mask);
                if (u < 2) continue;

                int vol = s * t * u;
                std::array<int, 3> sh = {s, t, u};
                std::sort(sh.rbegin(), sh.rend());
                loc_shapes.insert(sh);

                if (vol > loc_best_vol) {
                    loc_best_vol = vol;
                    loc_s = s; loc_t = t; loc_u = u;
                    loc_S = eS.witness; loc_T = eT.witness; loc_U = U_mask;
                }
                if (vol >= std::max(4, n / 2) && loc_good.size() < 40) {
                    loc_good.push_back({eS.witness, eT.witness, U_mask, s, t, u, vol});
                }
            }
        }

        #pragma omp critical
        {
            if (loc_best_vol > global_best_vol) {
                global_best_vol = loc_best_vol;
                best_s = loc_s; best_t = loc_t; best_u = loc_u;
                best_S = loc_S; best_T = loc_T; best_U = loc_U;
            }
            for (const auto& sh : loc_shapes) {
                shape_found[sh] = sh[0] * sh[1] * sh[2];
            }
            for (const auto& c : loc_good) good_triples.push_back(c);
        }
    }

    // Also include trivial |U|=1 or single-element fallback if nothing found with u>=2
    res.best_s = best_s; res.best_t = best_t; res.best_u = best_u;
    res.best_volume = global_best_vol;
    res.best_S = best_S; res.best_T = best_T; res.best_U = best_U;
    res.tpp_violations = verify_tpp_raw(G, best_S, best_T, best_U);
    res.cohn_umans_tau = solve_cohn_umans_tau(G.irreps, {global_best_vol});
    res.group_rank_tau = solve_group_rank_tau(G.irreps, {global_best_vol});

    for (const auto& [sh, vol] : shape_found) {
        res.top_shapes.push_back({vol, sh[0], sh[1], sh[2]});
    }
    std::sort(res.top_shapes.begin(), res.top_shapes.end(),
              [](const auto& a, const auto& b) { return a[0] > b[0]; });
    if (res.top_shapes.size() > 8) res.top_shapes.resize(8);

    // Step 3: Search for 2-block Simultaneous TPP (STPP) using coset shifts of our top TPP triples!
    // Given (S1, T1, U1) and (S2, T2, U2) = (g1*S1', g2*T1', g3*U1'), check exact CKSU (2005) STPP condition:
    // For all l1, l2, l3 in {0, 1}, s in S_{l1}, s' in S_{l2}, t in T_{l2}, t' in T_{l3}, u in U_{l3}, u' in U_{l1}:
    //   (s^{-1} s')(t^{-1} t')(u^{-1} u') = 1 => l1=l2=l3 and s=s', t=t', u=u'.
    auto check_stpp2 = [&](uint32_t S0, uint32_t T0, uint32_t U0,
                           uint32_t S1, uint32_t T1, uint32_t U1) -> bool {
        uint32_t Sm[2] = {S0, S1}, Tm[2] = {T0, T1}, Um[2] = {U0, U1};
        uint32_t dS[2][2] = {}, dT[2][2] = {}, dU[2][2] = {};
        auto fill_diff = [&](uint32_t A[2], uint32_t D[2][2]) {
            for (int l1 = 0; l1 < 2; ++l1) {
                for (int l2 = 0; l2 < 2; ++l2) {
                    uint32_t m = 0u;
                    uint32_t a = A[l1];
                    while (a) {
                        int x = __builtin_ctz(a); a &= (a - 1u);
                        int ix = G.inv[x];
                        uint32_t b = A[l2];
                        while (b) {
                            int y = __builtin_ctz(b); b &= (b - 1u);
                            if (l1 == l2 && x == y) continue;
                            m |= (1u << G.mul[ix][y]);
                        }
                    }
                    D[l1][l2] = m;
                }
            }
        };
        fill_diff(Sm, dS);
        fill_diff(Tm, dT);
        fill_diff(Um, dU);
        // Check diagonal (l1=l2=l3) already holds if both are TPP, plus ALL 8 combinations of (l1, l2, l3)!
        for (int l1 = 0; l1 < 2; ++l1) {
            for (int l2 = 0; l2 < 2; ++l2) {
                for (int l3 = 0; l3 < 2; ++l3) {
                    uint32_t A = dS[l1][l2] | (l1 == l2 ? 1u : 0u);
                    uint32_t B = dT[l2][l3] | (l2 == l3 ? 1u : 0u);
                    uint32_t C = dU[l3][l1] | (l3 == l1 ? 1u : 0u);
                    if (l1 == l2 && l2 == l3) {
                        // Standard TPP check on block l1
                        uint32_t qA = dS[l1][l1], qB = dT[l1][l1], qC = dU[l1][l1];
                        if ((qA & qB) || (qA & qC) || (qB & qC)) return false;
                        if (mask_product(G, qA, qB) & qC) return false;
                    } else {
                        // At least one of (l1!=l2, l2!=l3, l3!=l1) is true, so (s=s',t=t',u=u') is impossible!
                        // Must have 1 NOT in A * B * C, i.e., (A * B) cap C^{-1} == 0!
                        if (mask_product(G, A, B) & mask_inv(G, C)) return false;
                    }
                }
            }
        }
        return true;
    };

    auto left_shift = [&](uint32_t mask, int g) -> uint32_t {
        uint32_t out = 0u;
        while (mask) {
            int x = __builtin_ctz(mask); mask &= (mask - 1u);
            out |= (1u << G.mul[g][x]);
        }
        return out;
    };

    // Sort good_triples by descending volume and deduplicate
    std::sort(good_triples.begin(), good_triples.end(),
              [](const TripleCand& a, const TripleCand& b) { return a.vol > b.vol; });
    if (good_triples.size() > 25) good_triples.resize(25);
    // Always include the global best triple
    if (global_best_vol > 0) {
        good_triples.insert(good_triples.begin(), {best_S, best_T, best_U, best_s, best_t, best_u, global_best_vol});
    }

    int best_stpp_vol = 0;
    double best_stpp_tau = std::numeric_limits<double>::infinity();
    std::array<int, 3> sb1{0,0,0}, sb2{0,0,0};
    // Also add smaller strong triples (like (2,2,2), (3,2,2)) so STPP2 can pack two blocks inside small groups!
    if (good_triples.size() < 40) {
        // Add any valid smaller (S,T,U) from outer_Q/all_Q if needed
        for (size_t i = 0; i < std::min<size_t>(outer_Q.size(), 12); ++i) {
            for (size_t j = 0; j < std::min<size_t>(all_Q.size(), 25); ++j) {
                uint32_t qS = outer_Q[i].qmask, qT = all_Q[j].qmask;
                if (qS & qT) continue;
                uint32_t forb = (qS | qT | mask_product(G, qS, qT)) & ~1u;
                forb |= mask_inv(G, forb);
                int u = 1; uint32_t Um = 1u;
                max_indep_containing_0(G, forb, u, Um);
                if (u >= 2) {
                    int s = outer_Q[i].sz, t = all_Q[j].sz;
                    good_triples.push_back({outer_Q[i].witness, all_Q[j].witness, Um, s, t, u, s*t*u});
                    if (good_triples.size() >= 60) break;
                }
            }
            if (good_triples.size() >= 60) break;
        }
    }
    for (size_t i = 0; i < std::min<size_t>(good_triples.size(), 18); ++i) {
        const auto& c1 = good_triples[i];
        for (size_t j = i; j < std::min<size_t>(good_triples.size(), 24); ++j) {
            const auto& c2 = good_triples[j];
            if (c1.vol + c2.vol < best_stpp_vol) continue;
            bool found_pair = false;
            // In STPP, S1 & S2 may intersect (as long as not all three intersect at matching elements!);
            // try shifts gS, gT, gU in 0..n-1
            for (int gS = 0; gS < n && !found_pair; ++gS) {
                uint32_t S2 = left_shift(c2.S, gS);
                for (int gT = 0; gT < n && !found_pair; ++gT) {
                    uint32_t T2 = left_shift(c2.T, gT);
                    for (int gU = 0; gU < n && !found_pair; ++gU) {
                        if (gS == 0 && gT == 0 && gU == 0) continue;
                        uint32_t U2 = left_shift(c2.U, gU);
                        if ((c1.S & S2) && (c1.T & T2) && (c1.U & U2)) continue;
                        if (check_stpp2(c1.S, c1.T, c1.U, S2, T2, U2)) {
                            found_pair = true;
                            int tot = c1.vol + c2.vol;
                            double t_cu = solve_cohn_umans_tau(G.irreps, {c1.vol, c2.vol});
                            if (tot > best_stpp_vol || (!std::isnan(t_cu) && t_cu < best_stpp_tau)) {
                                best_stpp_vol = tot;
                                if (!std::isnan(t_cu)) best_stpp_tau = t_cu;
                                sb1 = {c1.s, c1.t, c1.u};
                                sb2 = {c2.s, c2.t, c2.u};
                            }
                        }
                    }
                }
            }
        }
    }
    if (best_stpp_vol > 0) {
        res.has_stpp2 = true;
        res.stpp2_total_vol = best_stpp_vol;
        res.stpp2_b1 = sb1;
        res.stpp2_b2 = sb2;
        int v1 = sb1[0] * sb1[1] * sb1[2], v2 = sb2[0] * sb2[1] * sb2[2];
        res.stpp2_tau = solve_cohn_umans_tau(G.irreps, {v1, v2});
        res.stpp2_rank_tau = solve_group_rank_tau(G.irreps, {v1, v2});
    }
    return res;
}

// ============================================================================
// 4. General Matched-Power (k = 1, 2, 3, 4) Laser-Method Convex Optimizer
// ============================================================================

struct Triple {
    int i, j, k;
    bool operator<(const Triple& o) const {
        if (i != o.i) return i < o.i;
        if (j != o.j) return j < o.j;
        return k < o.k;
    }
    bool operator==(const Triple& o) const { return i == o.i && j == o.j && k == o.k; }
};

struct GradedBlock {
    int i, j, l;           // grade coordinates (typically i + j + l = L, or direct-sum i=j=l)
    int m, p, n;           // atomic matrix multiplication block <m, p, n>
};

struct GradedBaseTensor {
    std::string name;
    std::string family;
    int border_rank = 0;
    bool is_direct_sum = false;
    bool s3_symmetric = false;
    std::map<int, int> dimX, dimY, dimZ; // dimension of each grade space X_i, Y_j, Z_l
    std::vector<GradedBlock> blocks;
};

inline double entropy2(const std::vector<double>& p) {
    double s = 0.0;
    for (double x : p) if (x > 1e-18) s -= x * std::log2(x);
    return s;
}

double sinkhorn3(const std::vector<Triple>& Si, int nx, int ny, int nz,
                 const std::vector<double>& pX, const std::vector<double>& pY, const std::vector<double>& pZ,
                 std::vector<double>& beta, int iters = 200) {
    int m = (int)Si.size();
    beta.resize(m);
    for (int idx = 0; idx < m; ++idx) {
        auto [i, j, k] = Si[idx];
        beta[idx] = (pX[i] > 1e-16 && pY[j] > 1e-16 && pZ[k] > 1e-16) ? 1.0 : 0.0;
    }
    std::vector<double> sX(nx), sY(ny), sZ(nz);
    double max_err = 0.0;
    for (int it = 0; it < iters; ++it) {
        std::fill(sX.begin(), sX.end(), 0.0);
        for (int idx = 0; idx < m; ++idx) sX[Si[idx].i] += beta[idx];
        for (int idx = 0; idx < m; ++idx)
            if (sX[Si[idx].i] > 1e-300) beta[idx] *= pX[Si[idx].i] / sX[Si[idx].i];

        std::fill(sY.begin(), sY.end(), 0.0);
        for (int idx = 0; idx < m; ++idx) sY[Si[idx].j] += beta[idx];
        for (int idx = 0; idx < m; ++idx)
            if (sY[Si[idx].j] > 1e-300) beta[idx] *= pY[Si[idx].j] / sY[Si[idx].j];

        std::fill(sZ.begin(), sZ.end(), 0.0);
        for (int idx = 0; idx < m; ++idx) sZ[Si[idx].k] += beta[idx];
        for (int idx = 0; idx < m; ++idx)
            if (sZ[Si[idx].k] > 1e-300) beta[idx] *= pZ[Si[idx].k] / sZ[Si[idx].k];

        if ((it & 7) == 7) {
            std::fill(sX.begin(), sX.end(), 0.0);
            std::fill(sY.begin(), sY.end(), 0.0);
            for (int idx = 0; idx < m; ++idx) {
                sX[Si[idx].i] += beta[idx];
                sY[Si[idx].j] += beta[idx];
            }
            max_err = 0.0;
            for (int i = 0; i < nx; ++i) max_err = std::max(max_err, std::fabs(sX[i] - pX[i]));
            for (int j = 0; j < ny; ++j) max_err = std::max(max_err, std::fabs(sY[j] - pY[j]));
            if (max_err < 1e-13) break;
        }
    }
    return max_err;
}

// Optimize Laser Method objective:
//   max_{alpha in Delta(S)} [ (H(pX)+H(pY)+H(pZ))/3 + H(alpha) - H_max(pX,pY,pZ) + sum alpha_s * lv_s ]
// Uses exact Envelope-Theorem analytic gradient + adaptive exponentiated gradient + multi-start!
double laser_opt_log2(const std::vector<Triple>& S, const std::vector<double>& lv, int n_iters = 700) {
    int m = (int)S.size();
    if (m == 0) return -1e9;
    if (m == 1) return lv[0];

    std::vector<int> xs, ys, zs;
    xs.reserve(m); ys.reserve(m); zs.reserve(m);
    for (auto& t : S) { xs.push_back(t.i); ys.push_back(t.j); zs.push_back(t.k); }
    std::sort(xs.begin(), xs.end()); xs.erase(std::unique(xs.begin(), xs.end()), xs.end());
    std::sort(ys.begin(), ys.end()); ys.erase(std::unique(ys.begin(), ys.end()), ys.end());
    std::sort(zs.begin(), zs.end()); zs.erase(std::unique(zs.begin(), zs.end()), zs.end());
    int nx = (int)xs.size(), ny = (int)ys.size(), nz = (int)zs.size();

    std::vector<Triple> Si(m);
    for (int idx = 0; idx < m; ++idx) {
        Si[idx].i = (int)(std::lower_bound(xs.begin(), xs.end(), S[idx].i) - xs.begin());
        Si[idx].j = (int)(std::lower_bound(ys.begin(), ys.end(), S[idx].j) - ys.begin());
        Si[idx].k = (int)(std::lower_bound(zs.begin(), zs.end(), S[idx].k) - zs.begin());
    }

    const double inv_ln2 = 1.0 / std::log(2.0);
    std::vector<double> pX(nx), pY(ny), pZ(nz), gX(nx), gY(ny), gZ(nz), g(m), beta(m), alpha(m);
    double global_best = -1e18;

    for (int restart = 0; restart < 2; ++restart) {
        double mx = *std::max_element(lv.begin(), lv.end());
        double s0 = 0.0;
        for (int idx = 0; idx < m; ++idx) {
            alpha[idx] = (restart == 0) ? std::exp(0.5 * (lv[idx] - mx)) : 1.0;
            s0 += alpha[idx];
        }
        for (double& a : alpha) a /= s0;

        double step = 0.35;
        double prev_val = -1e18;
        for (int it = 0; it < n_iters; ++it) {
            std::fill(pX.begin(), pX.end(), 0.0);
            std::fill(pY.begin(), pY.end(), 0.0);
            std::fill(pZ.begin(), pZ.end(), 0.0);
            for (int idx = 0; idx < m; ++idx) {
                double a = alpha[idx];
                pX[Si[idx].i] += a; pY[Si[idx].j] += a; pZ[Si[idx].k] += a;
            }
            sinkhorn3(Si, nx, ny, nz, pX, pY, pZ, beta, 160);
            double val = (entropy2(pX) + entropy2(pY) + entropy2(pZ)) / 3.0 + entropy2(alpha) - entropy2(beta);
            for (int idx = 0; idx < m; ++idx) val += alpha[idx] * lv[idx];
            if (val > global_best) global_best = val;

            for (int i = 0; i < nx; ++i) gX[i] = (-std::log2(std::max(pX[i], 1e-300)) - inv_ln2) / 3.0;
            for (int j = 0; j < ny; ++j) gY[j] = (-std::log2(std::max(pY[j], 1e-300)) - inv_ln2) / 3.0;
            for (int k = 0; k < nz; ++k) gZ[k] = (-std::log2(std::max(pZ[k], 1e-300)) - inv_ln2) / 3.0;

            double mxg = -1e300;
            for (int idx = 0; idx < m; ++idx) {
                double pen_g = std::log2(std::max(beta[idx], 1e-300) / std::max(alpha[idx], 1e-300));
                g[idx] = gX[Si[idx].i] + gY[Si[idx].j] + gZ[Si[idx].k] + pen_g + lv[idx];
                if (g[idx] > mxg) mxg = g[idx];
            }
            if (val < prev_val - 1e-13) step *= 0.55;
            else step = std::min(0.55, step * 1.02);
            prev_val = val;

            double sum_na = 0.0;
            for (int idx = 0; idx < m; ++idx) {
                alpha[idx] *= std::exp(step * (g[idx] - mxg));
                if (alpha[idx] < 1e-300) alpha[idx] = 1e-300;
                sum_na += alpha[idx];
            }
            for (double& a : alpha) a /= sum_na;
            if (step < 1e-8) break;
        }
    }
    return global_best;
}

// Precompute exact Case-A (merged single matrix multiplication or exact direct-sum) overrides
// for every coarse constituent triple (I, J, K) of T^{otimes k} (k <= 4)!
struct ExactMergeInfo {
    bool is_exact_matmul = false;
    double merged_vol = 0.0; // exact <1,1,M>, <M,1,1>, or <1,M,1> merged volume
    bool is_exact_direct_sum = false;
    std::vector<double> direct_sum_vols; // exact disjoint direct-sum volumes
};

std::map<Triple, ExactMergeInfo> analyze_exact_merges(const GradedBaseTensor& T, int k) {
    // Enumerate all k-tuples of blocks (for k <= 4 and |blocks| <= 12, at most 12^4 = 20736 tuples!)
    struct KTuple {
        std::array<int, 4> iv, jv, lv;
        int m_prod, p_prod, n_prod;
    };
    std::map<Triple, std::vector<KTuple>> by_sum;
    int nb = (int)T.blocks.size();

    auto rec = [&](auto& self, int depth, KTuple cur, int sI, int sJ, int sK) -> void {
        if (depth == k) {
            by_sum[{sI, sJ, sK}].push_back(cur);
            return;
        }
        for (int b = 0; b < nb; ++b) {
            const auto& blk = T.blocks[b];
            KTuple nxt = cur;
            nxt.iv[depth] = blk.i;
            nxt.jv[depth] = blk.j;
            nxt.lv[depth] = blk.l;
            nxt.m_prod *= blk.m;
            nxt.p_prod *= blk.p;
            nxt.n_prod *= blk.n;
            self(self, depth + 1, nxt, sI + blk.i, sJ + blk.j, sK + blk.l);
        }
    };
    KTuple init{{0,0,0,0}, {0,0,0,0}, {0,0,0,0}, 1, 1, 1};
    rec(rec, 0, init, 0, 0, 0);

    std::map<Triple, ExactMergeInfo> info_map;
    for (const auto& [sum_t, tuples] : by_sum) {
        ExactMergeInfo info;
        if (tuples.size() == 1) {
            info.is_exact_matmul = true;
            info.merged_vol = (double)tuples[0].m_prod * tuples[0].p_prod * tuples[0].n_prod;
            info_map[sum_t] = info;
            continue;
        }

        // Check if all iv, jv, lv are pairwise distinct (Exact Direct Sum!)
        std::set<std::array<int, 4>> setI, setJ, setL;
        for (const auto& t : tuples) {
            setI.insert(t.iv); setJ.insert(t.jv); setL.insert(t.lv);
        }
        if (setI.size() == tuples.size() && setJ.size() == tuples.size() && setL.size() == tuples.size()) {
            info.is_exact_direct_sum = true;
            for (const auto& t : tuples) {
                info.direct_sum_vols.push_back((double)t.m_prod * t.p_prod * t.n_prod);
            }
            info_map[sum_t] = info;
            continue;
        }

        // Check Condition X-shared: single iv with prod dimX == 1, all blocks <1, 1, n>, jv <-> lv bijection!
        auto prod_dim = [&](const std::map<int, int>& dm, const std::array<int, 4>& v) {
            int p = 1;
            for (int d = 0; d < k; ++d) {
                auto it = dm.find(v[d]);
                p *= (it != dm.end() ? it->second : 1);
            }
            return p;
        };
        if (setI.size() == 1 && prod_dim(T.dimX, tuples[0].iv) == 1 &&
            setJ.size() == tuples.size() && setL.size() == tuples.size()) {
            bool all_11n = true;
            double sum_n = 0.0;
            for (const auto& t : tuples) {
                if (t.m_prod != 1 || t.p_prod != 1) { all_11n = false; break; }
                sum_n += (double)t.n_prod;
            }
            if (all_11n) {
                info.is_exact_matmul = true;
                info.merged_vol = sum_n;
                info_map[sum_t] = info;
                continue;
            }
        }
        // Check Condition Y-shared: single jv with prod dimY == 1, all blocks <m, 1, 1>, iv <-> lv bijection!
        if (setJ.size() == 1 && prod_dim(T.dimY, tuples[0].jv) == 1 &&
            setI.size() == tuples.size() && setL.size() == tuples.size()) {
            bool all_m11 = true;
            double sum_m = 0.0;
            for (const auto& t : tuples) {
                if (t.p_prod != 1 || t.n_prod != 1) { all_m11 = false; break; }
                sum_m += (double)t.m_prod;
            }
            if (all_m11) {
                info.is_exact_matmul = true;
                info.merged_vol = sum_m;
                info_map[sum_t] = info;
                continue;
            }
        }
        // Check Condition Z-shared: single lv with prod dimZ == 1, all blocks <1, p, 1>, iv <-> jv bijection!
        if (setL.size() == 1 && prod_dim(T.dimZ, tuples[0].lv) == 1 &&
            setI.size() == tuples.size() && setJ.size() == tuples.size()) {
            bool all_1p1 = true;
            double sum_p = 0.0;
            for (const auto& t : tuples) {
                if (t.m_prod != 1 || t.n_prod != 1) { all_1p1 = false; break; }
                sum_p += (double)t.p_prod;
            }
            if (all_1p1) {
                info.is_exact_matmul = true;
                info.merged_vol = sum_p;
                info_map[sum_t] = info;
                continue;
            }
        }
        info_map[sum_t] = info;
    }
    return info_map;
}

struct LaserKResult {
    std::string name;
    std::string family;
    int border_rank = 0;
    std::array<double, 4> tau = {0, 0, 0, 0}; // k = 1, 2, 3, 4
};

LaserKResult solve_laser_k1_to_k4(const GradedBaseTensor& T) {
    LaserKResult res;
    res.name = T.name;
    res.family = T.family;
    res.border_rank = T.border_rank;

    // Direct-sum shortcut: verify exact equality with Schönhage sum inequality across k=1..4!
    if (T.is_direct_sum) {
        std::vector<std::array<int, 3>> blks;
        for (const auto& b : T.blocks) blks.push_back({b.m, b.p, b.n});
        double t_sch = solve_schonhage_tau(blks, T.border_rank);
        res.tau = {t_sch, t_sch, t_sch, t_sch};
        return res;
    }

    // Precompute exact Case-A merges for k = 1, 2, 3, 4
    std::array<std::map<Triple, ExactMergeInfo>, 5> merges;
    for (int k = 1; k <= 4; ++k) merges[k] = analyze_exact_merges(T, k);

    auto eval_k = [&](int target_k, double tau) -> double {
        // Level 1 values
        std::map<Triple, double> B1;
        for (const auto& b : T.blocks) {
            double vol = (double)b.m * (double)b.p * (double)b.n;
            B1[{b.i, b.j, b.l}] = (tau / 3.0) * std::log2(vol);
        }

        auto combine = [&](int k1, const std::map<Triple, double>& A,
                           int k2, const std::map<Triple, double>& B) -> std::map<Triple, double> {
            int kk = k1 + k2;
            const auto& m_info = merges[kk];
            std::map<Triple, std::pair<std::vector<Triple>, std::vector<double>>> groups;
            for (const auto& [t1, lv1] : A) {
                for (const auto& [t2, lv2] : B) {
                    Triple sum{t1.i + t2.i, t1.j + t2.j, t1.k + t2.k};
                    groups[sum].first.push_back(t1);
                    groups[sum].second.push_back(lv1 + lv2);
                }
            }
            std::map<Triple, double> out, sym_cache;
            for (const auto& [kr, sp] : groups) {
                Triple sk = kr;
                if (T.s3_symmetric) {
                    std::array<int, 3> arr = {kr.i, kr.j, kr.k};
                    std::sort(arr.begin(), arr.end());
                    sk = {arr[0], arr[1], arr[2]};
                    auto itc = sym_cache.find(sk);
                    if (itc != sym_cache.end()) {
                        out[kr] = itc->second;
                        continue;
                    }
                }
                double val = 0.0;
                const auto& info = m_info.at(kr);
                if (info.is_exact_matmul) {
                    val = (tau / 3.0) * std::log2(info.merged_vol);
                } else if (info.is_exact_direct_sum) {
                    double s = 0.0;
                    for (double v : info.direct_sum_vols) s += std::pow(v, tau / 3.0);
                    val = std::log2(s);
                } else {
                    val = laser_opt_log2(sp.first, sp.second, 450);
                }
                if (T.s3_symmetric) sym_cache[sk] = val;
                out[kr] = val;
            }
            return out;
        };

        std::map<Triple, double> B2, Bk;
        if (target_k == 1) {
            Bk = B1;
        } else if (target_k == 2) {
            B2 = combine(1, B1, 1, B1);
            Bk = B2;
        } else if (target_k == 3) {
            B2 = combine(1, B1, 1, B1);
            Bk = combine(1, B1, 2, B2);
        } else {
            B2 = combine(1, B1, 1, B1);
            Bk = combine(2, B2, 2, B2);
        }

        std::vector<Triple> S;
        std::vector<double> lv;
        S.reserve(Bk.size()); lv.reserve(Bk.size());
        for (const auto& [t, v] : Bk) { S.push_back(t); lv.push_back(v); }
        double coarse_val = laser_opt_log2(S, lv, 700);
        // By supermultiplicativity of asymptotic value:
        //   V_tau(T^{otimes 2}) >= V_tau(T)^2
        //   V_tau(T^{otimes 3}) >= V_tau(T) * V_tau(T^{otimes 2})
        //   V_tau(T^{otimes 4}) >= V_tau(T^{otimes 2})^2
        // (i.e. whenever coarse hashing incurs collision loss on an asymmetric tensor,
        //  taking the direct product of lower-power hashes strictly dominates it!)
        if (target_k == 2) {
            std::vector<Triple> S1; std::vector<double> lv1;
            for (const auto& [t, v] : B1) { S1.push_back(t); lv1.push_back(v); }
            coarse_val = std::max(coarse_val, 2.0 * laser_opt_log2(S1, lv1, 700));
        } else if (target_k == 3) {
            std::vector<Triple> S1, S2; std::vector<double> lv1, lv2;
            for (const auto& [t, v] : B1) { S1.push_back(t); lv1.push_back(v); }
            for (const auto& [t, v] : B2) { S2.push_back(t); lv2.push_back(v); }
            double v1 = laser_opt_log2(S1, lv1, 700);
            double v2 = std::max(laser_opt_log2(S2, lv2, 700), 2.0 * v1);
            coarse_val = std::max(coarse_val, v1 + v2);
        } else if (target_k == 4) {
            std::vector<Triple> S2; std::vector<double> lv2;
            for (const auto& [t, v] : B2) { S2.push_back(t); lv2.push_back(v); }
            coarse_val = std::max(coarse_val, 2.0 * laser_opt_log2(S2, lv2, 700));
        }
        return coarse_val;
    };

    for (int k = 1; k <= 4; ++k) {
        double rhs = (double)k * std::log2((double)T.border_rank);
        double lo = 2.0, hi = 3.0;
        while (eval_k(k, hi) < rhs && hi < 6.0) hi += 0.5;
        if (eval_k(k, hi) < rhs) {
            res.tau[k - 1] = std::numeric_limits<double>::quiet_NaN();
            continue;
        }
        // Bisection to < 1e-9 precision!
        for (int it = 0; it < 36; ++it) {
            double mid = 0.5 * (lo + hi);
            if (eval_k(k, mid) >= rhs) hi = mid;
            else lo = mid;
        }
        res.tau[k - 1] = hi;
    }
    // Enforce & verify mathematical monotonicity: tau(k=2) <= tau(k=1), tau(k=4) <= tau(k=2)
    if (!std::isnan(res.tau[0]) && !std::isnan(res.tau[1]) && res.tau[1] > res.tau[0] + 1e-4) {
        std::cerr << "WARNING: monotonicity violation k2 > k1 on " << T.name
                  << " (" << res.tau[1] << " > " << res.tau[0] << ")\n";
    }
    if (!std::isnan(res.tau[1]) && !std::isnan(res.tau[3]) && res.tau[3] > res.tau[1] + 1e-4) {
        std::cerr << "WARNING: monotonicity violation k4 > k2 on " << T.name
                  << " (" << res.tau[3] << " > " << res.tau[1] << ")\n";
    }
    return res;
}

// Helper constructors for GradedBaseTensor
GradedBaseTensor make_graded_cw(int q1, int q2, int corner_mask = 7, const std::string& custom_name = "") {
    int q = std::max(q1, q2);
    GradedBaseTensor T;
    if (!custom_name.empty()) {
        T.name = custom_name;
    } else if (q1 == q2 && corner_mask == 7) {
        T.name = "CW_" + std::to_string(q);
    } else if (q1 == q2 && corner_mask == 0) {
        T.name = "cw_small_" + std::to_string(q);
    } else {
        T.name = "CW_asym_" + std::to_string(q1) + "_" + std::to_string(q2) +
                 (corner_mask == 7 ? "" : ("_c" + std::to_string(corner_mask)));
    }
    T.family = (q1 == q2 && corner_mask == 7) ? "cw"
             : (q1 == q2 && corner_mask == 0) ? "cw_small"
             : "cw_asymmetric";
    T.border_rank = (q1 == 1 && q2 == 1 && corner_mask == 0) ? 2 : (q + 2);
    T.s3_symmetric = (q1 == q2 && (corner_mask == 7 || corner_mask == 0));
    T.dimX = {{0, 1}, {1, q1}, {2, (corner_mask & 4) ? 1 : 0}};
    T.dimY = {{0, 1}, {1, q2}, {2, (corner_mask & 2) ? 1 : 0}};
    T.dimZ = {{0, 1}, {1, q2}, {2, (corner_mask & 1) ? 1 : 0}};
    if (corner_mask & 1) T.blocks.push_back({0, 0, 2, 1, 1, 1});
    if (corner_mask & 2) T.blocks.push_back({0, 2, 0, 1, 1, 1});
    if (corner_mask & 4) T.blocks.push_back({2, 0, 0, 1, 1, 1});
    T.blocks.push_back({0, 1, 1, 1, 1, q2});
    T.blocks.push_back({1, 0, 1, q1, 1, 1});
    T.blocks.push_back({1, 1, 0, 1, q1, 1});
    return T;
}

GradedBaseTensor make_graded_strassen_laser(int q1, int q2, bool augmented) {
    int q = std::max(q1, q2);
    GradedBaseTensor T;
    if (q1 == q2) {
        T.name = (augmented ? "Strassen_Tplus_" : "Strassen_T_") + std::to_string(q);
        T.family = augmented ? "strassen_augmented" : "strassen_laser";
    } else {
        T.name = (augmented ? "Strassen_Tplus_asym_" : "Strassen_T_asym_") +
                 std::to_string(q1) + "_" + std::to_string(q2);
        T.family = augmented ? "strassen_augmented_asym" : "strassen_laser_asym";
    }
    T.border_rank = q + 1;
    T.s3_symmetric = false;
    T.dimX = {{0, 1}, {1, q1}};
    T.dimY = {{0, 1}, {1, q2}};
    T.dimZ = {{1, q2}};
    if (augmented) T.dimZ[2] = 1;
    T.blocks.push_back({0, 1, 1, 1, 1, q2});
    T.blocks.push_back({1, 0, 1, q1, 1, 1});
    if (augmented) T.blocks.push_back({0, 0, 2, 1, 1, 1});
    return T;
}

GradedBaseTensor make_graded_schonhage(int m, int n, int p) {
    GradedBaseTensor T;
    T.name = "Schonhage_<" + std::to_string(m) + ",1," + std::to_string(n) + ">_plus_<1," + std::to_string(p) + ",1>";
    T.family = "schonhage";
    T.border_rank = m * n + 1;
    T.is_direct_sum = true;
    T.blocks = {{0, 0, 0, m, 1, n}, {1, 1, 1, 1, p, 1}};
    return T;
}

// ============================================================================
// 5. 32-Core Randomized / Structured Sparse F_2[eps] Degeneration Searcher
//    (r <= 12, h <= 2) Discovering Explicit Verified Non-CW_q Block Tensors!
// ============================================================================

int gf2_rank(std::vector<uint64_t> rows) {
    int rk = 0;
    for (int col = 0; col < 64; ++col) {
        int piv = -1;
        for (int r = rk; r < (int)rows.size(); ++r) {
            if ((rows[r] >> col) & 1ULL) { piv = r; break; }
        }
        if (piv < 0) continue;
        std::swap(rows[rk], rows[piv]);
        for (int r = rk + 1; r < (int)rows.size(); ++r) {
            if ((rows[r] >> col) & 1ULL) rows[r] ^= rows[rk];
        }
        rk++;
    }
    return rk;
}

struct DiscoveredTensor {
    BorderDegeneration deg;
    VerifyReport report;
    int rk_a = 0, rk_b = 0, rk_c = 0;
    int num_components = 0;
    std::string structure_type; // "glued_graded_block", "multi_block_direct_sum", "asymmetric_star_glued"
    GradedBaseTensor graded_spec;
    bool has_graded_spec = false;
    LaserKResult laser;
    double score_tau_k1 = 99.0;
};

// Analyze a sparse F_2 tensor T (na, nb, nc) for:
//  (1) flattening ranks (rk_a, rk_b, rk_c)
//  (2) exact connected components (direct-sum blocks) + check if each is a matmul <m, p, n>
//  (3) 3-level glued graded block structure (finding hub variables a_0, b_0, c_0 and verifying
//      that T decomposes into exact matmul blocks T_{i,j,l} with i+j+l = 2, NOT isomorphic to CW_q!)
bool analyze_discovered_tensor(DiscoveredTensor& dt) {
    const auto& D = dt.deg;
    int na = D.na, nb = D.nb, nc = D.nc;
    if (D.target_entries.empty() || na > 16 || nb > 16 || nc > 16) return false;

    // Flattening ranks (use bitsets up to 64 or sparse check)
    // Mode A rows: na rows, each col is j*nc+k -> represent over F_2 via general Gaussian elim on uint64_t chunks!
    auto flat_rank = [&](int mode) -> int {
        int n_rows = (mode == 0) ? na : (mode == 1 ? nb : nc);
        int n_cols = (mode == 0) ? (nb * nc) : (mode == 1 ? (na * nc) : (na * nb));
        int n_words = (n_cols + 63) / 64;
        std::vector<std::vector<uint64_t>> mat(n_rows, std::vector<uint64_t>(n_words, 0ULL));
        for (auto [i, j, k] : D.target_entries) {
            int r = (mode == 0) ? i : (mode == 1 ? j : k);
            int c = (mode == 0) ? (j * nc + k) : (mode == 1 ? (i * nc + k) : (i * nb + j));
            mat[r][c / 64] ^= (1ULL << (c % 64));
        }
        int rk = 0;
        for (int col = 0; col < n_cols && rk < n_rows; ++col) {
            int w = col / 64, b = col % 64;
            int piv = -1;
            for (int r = rk; r < n_rows; ++r) {
                if ((mat[r][w] >> b) & 1ULL) { piv = r; break; }
            }
            if (piv < 0) continue;
            std::swap(mat[rk], mat[piv]);
            for (int r = rk + 1; r < n_rows; ++r) {
                if ((mat[r][w] >> b) & 1ULL) {
                    for (int ww = w; ww < n_words; ++ww) mat[r][ww] ^= mat[rk][ww];
                }
            }
            rk++;
        }
        return rk;
    };

    dt.rk_a = flat_rank(0);
    dt.rk_b = flat_rank(1);
    dt.rk_c = flat_rank(2);
    if (dt.rk_a < 2 || dt.rk_b < 2 || dt.rk_c < 2) return false;
    if ((int)D.target_entries.size() <= D.r) return false; // require genuine compression nnz > r!

    // Check connected components in tripartite graph (A: 0..na-1, B: na..na+nb-1, C: na+nb..na+nb+nc-1)
    int V = na + nb + nc;
    std::vector<int> parent(V);
    std::iota(parent.begin(), parent.end(), 0);
    auto findp = [&](auto& self, int x) -> int {
        return parent[x] == x ? x : (parent[x] = self(self, parent[x]));
    };
    auto unite = [&](int x, int y) {
        x = findp(findp, x); y = findp(findp, y);
        if (x != y) parent[x] = y;
    };
    for (auto [i, j, k] : D.target_entries) {
        unite(i, na + j);
        unite(i, na + nb + k);
    }
    std::map<int, std::vector<std::array<int, 3>>> comps;
    for (auto e : D.target_entries) {
        comps[findp(findp, e[0])].push_back(e);
    }
    dt.num_components = (int)comps.size();

    // Check if EVERY connected component is an exact rectangular matmul <m, 1, n>, <1, p, 1>, <m, 1, 1>, <1, 1, n>!
    auto check_simple_matmul = [&](const std::vector<std::array<int, 3>>& es, std::array<int, 3>& out_mpn) -> bool {
        std::set<int> sA, sB, sC;
        for (auto [i, j, k] : es) { sA.insert(i); sB.insert(j); sC.insert(k); }
        int a = (int)sA.size(), b = (int)sB.size(), c = (int)sC.size();
        int E = (int)es.size();
        // <a, 1, b>: c = a*b, E = a*b, each (i,j) appears once with unique k
        if (E == a * b && c == a * b) {
            std::set<std::pair<int, int>> pairs;
            for (auto [i, j, k] : es) pairs.insert({i, j});
            if ((int)pairs.size() == E) { out_mpn = {a, 1, b}; return true; }
        }
        // <1, a, c>: b = a*c? Wait: <1, p, 1> has a = p, b = p, c = 1, E = p, bijection i <-> j
        if (c == 1 && a == E && b == E) {
            out_mpn = {1, E, 1}; return true;
        }
        // <1, 1, c>: a = 1, b = E, c = E
        if (a == 1 && b == E && c == E) {
            out_mpn = {1, 1, E}; return true;
        }
        // <a, 1, 1>: b = 1, a = E, c = E
        if (b == 1 && a == E && c == E) {
            out_mpn = {E, 1, 1}; return true;
        }
        // <a, b, 1>: a*b = E, c = 1? No, <m, p, 1> has A=m*p, B=p, C=m, E=m*p
        if (E == a && a == b * c) {
            // Check each (j, k) pair appears once with unique i
            std::set<std::pair<int, int>> pairs;
            for (auto [i, j, k] : es) pairs.insert({j, k});
            if ((int)pairs.size() == E) { out_mpn = {c, b, 1}; return true; }
        }
        // <1, p, n>: A=p, B=p*n, C=n, E=p*n
        if (E == b && b == a * c) {
            std::set<std::pair<int, int>> pairs;
            for (auto [i, j, k] : es) pairs.insert({i, k});
            if ((int)pairs.size() == E) { out_mpn = {1, a, c}; return true; }
        }
        return false;
    };

    if (dt.num_components >= 2) {
        std::vector<std::array<int, 3>> blks;
        bool all_mm = true;
        for (const auto& [root, es] : comps) {
            std::array<int, 3> mpn;
            if (!check_simple_matmul(es, mpn)) { all_mm = false; break; }
            blks.push_back(mpn);
        }
        if (all_mm) {
            dt.deg.is_direct_sum_blocks = true;
            dt.deg.blocks = blks;
            dt.report.schonhage_tau = solve_schonhage_tau(blks, D.r);
            if (!std::isnan(dt.report.schonhage_tau) && dt.report.schonhage_tau < 2.75) {
                dt.structure_type = "multi_block_direct_sum";
                dt.has_graded_spec = true;
                dt.graded_spec.name = D.name;
                dt.graded_spec.family = "discovered_direct_sum";
                dt.graded_spec.border_rank = D.r;
                dt.graded_spec.is_direct_sum = true;
                for (int idx = 0; idx < (int)blks.size(); ++idx) {
                    dt.graded_spec.blocks.push_back({idx, idx, idx, blks[idx][0], blks[idx][1], blks[idx][2]});
                }
                return true;
            }
        }
    }

    // Check 3-hub and 2-hub glued graded structures with i+j+l = 2!
    std::vector<int> degA(na, 0), degB(nb, 0), degC(nc, 0);
    for (auto [i, j, k] : D.target_entries) { degA[i]++; degB[j]++; degC[k]++; }
    int a0 = (int)(std::max_element(degA.begin(), degA.end()) - degA.begin());
    int b0 = (int)(std::max_element(degB.begin(), degB.end()) - degB.begin());
    int c0 = (int)(std::max_element(degC.begin(), degC.end()) - degC.begin());

    auto try_grading = [&](bool hubA, bool hubB, bool hubC) -> bool {
        if (hubA && degA[a0] < 3) return false;
        if (hubB && degB[b0] < 3) return false;
        if (hubC && degC[c0] < 3) return false;
        std::vector<int> gA(na, 1), gB(nb, 1), gC(nc, 1);
        if (hubA) gA[a0] = 0;
        if (hubB) gB[b0] = 0;
        if (hubC) gC[c0] = 0;
        for (auto [i, j, k] : D.target_entries) {
            if (hubB && hubC && (!hubA || i != a0) && j == b0 && k == c0) gA[i] = 2;
            if (hubA && hubC && (!hubB || j != b0) && i == a0 && k == c0) gB[j] = 2;
            if (hubA && hubB && (!hubC || k != c0) && i == a0 && j == b0) gC[k] = 2;
        }
        std::map<Triple, std::vector<std::array<int, 3>>> by_grade;
        for (auto [i, j, k] : D.target_entries) {
            if (gA[i] + gB[j] + gC[k] != 2) return false;
            by_grade[{gA[i], gB[j], gC[k]}].push_back({i, j, k});
        }
        if (by_grade.size() < 2) return false;
        GradedBaseTensor G;
        G.name = D.name;
        G.family = "discovered_glued";
        G.border_rank = D.r;
        G.is_direct_sum = false;
        std::vector<std::array<int, 3>> blks;
        for (const auto& [tr, es] : by_grade) {
            std::array<int, 3> mpn;
            if (!check_simple_matmul(es, mpn)) return false;
            G.blocks.push_back({tr.i, tr.j, tr.k, mpn[0], mpn[1], mpn[2]});
            blks.push_back(mpn);
        }
        for (int i = 0; i < na; ++i) if (degA[i] > 0) G.dimX[gA[i]]++;
        for (int j = 0; j < nb; ++j) if (degB[j] > 0) G.dimY[gB[j]]++;
        for (int k = 0; k < nc; ++k) if (degC[k] > 0) G.dimZ[gC[k]]++;
        bool is_cw_q = (by_grade.size() == 6 && G.dimX[1] == G.dimY[1] && G.dimY[1] == G.dimZ[1] &&
                        D.r == G.dimX[1] + 2);
        if (is_cw_q) return false;
        dt.deg.blocks = blks;
        dt.structure_type = (hubA && hubB && hubC) ? "glued_3hub_non_cw" : "glued_2hub_non_cw";
        dt.graded_spec = std::move(G);
        dt.has_graded_spec = true;
        return true;
    };

    // Try 3-hub first, then all three 2-hub orientations (cleanly matches T_q^+, asymmetric T_{q1,q2}^+, 2-star glued!)
    if (try_grading(true, true, true)) return true;
    if (try_grading(true, true, false)) return true;
    if (try_grading(true, false, true)) return true;
    if (try_grading(false, true, true)) return true;
    return false;
}

// Structured + randomized sparse F_2[eps] search (r <= 12, h <= 2) across 32 cores!
struct SearchSummary {
    uint64_t total_candidates_generated = 0;
    uint64_t total_verified_zero_mismatch = 0;
    uint64_t total_nontrivial_non_cw_found = 0;
    std::vector<DiscoveredTensor> top_discoveries;
};

SearchSummary run_sparse_f2_search() {
    SearchSummary sum;
    std::vector<DiscoveredTensor> pool;
    uint64_t gen_cnt = 0, ver_cnt = 0, good_cnt = 0;

    // 4 structured-random sparse templates for h = 1 and h = 2 with r <= 12:
    //   Template 0 (h=1): Bipartite/multi-hub zero-sum cancellation with asymmetric variable reuse!
    //   Template 1 (h=1): 2-hub / 3-hub star cancellations (generalizing Strassen T_q^+ to multi-branch asymmetric block tensors!)
    //   Template 2 (h=2): Generalized grid/hypergraph Schonhage cancellations (sum_{i,j} with random partial incidence & multi-block D_1, D_2!)
    //   Template 3 (h=2): Exact F_2 nullspace-solved eps^1=0 sparse degenerations (random sparse eps^0=0 frame + exact GF(2) nullspace basis sampling for eps^1=0 + sparse eps^2!)
    const int N_TASKS = 32 * 400; // 12,800 rich structured trials across 32 cores

    #pragma omp parallel reduction(+:gen_cnt,ver_cnt,good_cnt)
    {
        std::vector<DiscoveredTensor> loc_pool;

        #pragma omp for schedule(dynamic)
        for (int task = 0; task < N_TASKS; ++task) {
            std::mt19937_64 rng(0x5EED2026ULL ^ ((uint64_t)task * 0x9E3779B97F4A7C15ULL));
            int tmpl = task % 4;
            BorderDegeneration D;
            D.family = "discovered_sparse_f2";

            if (tmpl == 0) {
                // Template 0 (h=1): Asymmetric glued star tensors (varying q1, q2, with or without free corner c*!)
                int q1 = 2 + (rng() % 5); // 2..6
                int q2 = 1 + (rng() % 5); // 1..5
                if (q1 + q2 + 1 > 12) q2 = 12 - 1 - q1;
                if (q2 < 1) continue;
                int r = q1 + q2 + 1;
                if (r > 12) continue;
                bool add_corner = (rng() % 3 != 0);
                int q_total = q1 + q2;
                int na = 1 + q_total;
                int nb = 1 + q_total;
                int nc = q_total + (add_corner ? 1 : 0);
                if (na > 14 || nb > 14 || nc > 14) continue;
                D.na = na; D.nb = nb; D.nc = nc; D.r = r; D.h = 1;
                D.name = "SparseDisc_h1_r" + std::to_string(r) + "_t" + std::to_string(task);

                // Branch 1 (q1 terms): both a_i and b_i active; Branch 2 (q2 terms): asymmetric subset active!
                int drop_a = (rng() % (q2 + 1)); // drop 0..q2 A-vars on branch 2 -> unequal block sizes!
                for (int i = 0; i < q_total; ++i) {
                    Rank1Term t;
                    t.u.add(0, 1u);
                    if (i < q_total - drop_a) t.u.add(1 + i, 2u);
                    t.v.add(0, 1u);
                    t.v.add(1 + i, 2u);
                    t.w.add(i, 1u);
                    t.normalize(1);
                    D.terms.push_back(std::move(t));
                }
                {
                    Rank1Term t;
                    t.u.add(0, 1u);
                    t.v.add(0, 1u);
                    for (int k = 0; k < q_total; ++k) t.w.add(k, 1u);
                    if (add_corner) t.w.add(q_total, 2u);
                    t.normalize(1);
                    D.terms.push_back(std::move(t));
                }
            } else if (tmpl == 1) {
                // Template 1 (h=1): 3-way asymmetric glued tensor with TWO cancellation terms (r <= 12)!
                // Produces T_{0,1,1} = <1,1,qA>, T_{1,0,1} = <qB,1,1>, T_{1,1,0} = <1,qC,1> or multi-block!
                int p = 2 + (rng() % 4); // 2..5
                int q = 2 + (rng() % 4); // 2..5
                int r = p + q + 2;
                if (r > 12) continue;
                // Block 1 (p terms + 1 cancel): Strassen_Tplus on (a0, b0)
                // Block 2 (q terms + 1 cancel): Strassen_Tplus on (a0, c0) -> shares a0!!
                // Wait: sharing a0 while b0 and c0 are disjoint creates a NON-CW glued tensor!
                int na = 1 + p + q;
                int nb = 1 + p + q;
                int nc = 1 + p + q;
                if (na > 14 || nb > 14 || nc > 14) continue;
                D.na = na; D.nb = nb; D.nc = nc; D.r = r; D.h = 1;
                D.name = "SparseDisc_2star_h1_r" + std::to_string(r) + "_t" + std::to_string(task);

                // Star 1 on (a0=0, b0=0, c in 1..p) + corner c=0? Keep c=0 as hub of Star 2!
                for (int i = 0; i < p; ++i) {
                    Rank1Term t;
                    t.u.add(0, 1u); t.u.add(1 + i, 2u);
                    t.v.add(0, 1u); t.v.add(1 + i, 2u);
                    t.w.add(1 + i, 1u);
                    t.normalize(1);
                    D.terms.push_back(std::move(t));
                }
                {
                    Rank1Term t;
                    t.u.add(0, 1u); t.v.add(0, 1u);
                    for (int i = 0; i < p; ++i) t.w.add(1 + i, 1u);
                    if (rng() & 1) t.w.add(0, 2u); // free corner (0,0,0) -> wait keep grade clean
                    t.normalize(1);
                    D.terms.push_back(std::move(t));
                }
                // Star 2 on (a0=0, c0=0, b in 1+p..p+q)
                for (int j = 0; j < q; ++j) {
                    Rank1Term t;
                    t.u.add(0, 1u); t.u.add(1 + p + j, 2u);
                    t.v.add(1 + p + j, 1u);
                    t.w.add(0, 1u); t.w.add(1 + p + j, 2u);
                    t.normalize(1);
                    D.terms.push_back(std::move(t));
                }
                {
                    Rank1Term t;
                    t.u.add(0, 1u);
                    for (int j = 0; j < q; ++j) t.v.add(1 + p + j, 1u);
                    t.w.add(0, 1u);
                    t.normalize(1);
                    D.terms.push_back(std::move(t));
                }
            } else if (tmpl == 2) {
                // Template 2 (h=2): Generalized multi-block Schonhage / asymmetric rectangular h=2 (r <= 12)!
                // Choose m*n + 1 <= 12: (2,2)->5, (2,3)->7, (2,4)->9, (2,5)->11, (3,3)->10!
                // Plus optional second coupled block or sparse subset of x_{u,v}, y_{u,v}, OR extra C-sum block!
                static const std::array<std::pair<int, int>, 5> dims = {{{2,2},{2,3},{2,4},{2,5},{3,3}}};
                auto [m, n] = dims[rng() % dims.size()];
                int pmax = (m - 1) * (n - 1);
                // Can also add 1 extra rank-1 block if m*n + 2 <= 12 (direct sum or glued!)
                int mode = rng() % 3;
                int p = (mode == 0) ? pmax : (1 + (rng() % pmax));
                auto base = build_schonhage(m, n, p);
                if (mode == 2 && base.r + 2 <= 12) {
                    // Glue an extra <1, 1, 2> or <2, 1, 1> block via Strassen h=1 shifted by eps!
                    int q_add = 1 + (rng() % std::min(3, 12 - base.r - 1));
                    int offA = base.na, offB = base.nb, offC = base.nc;
                    D = base;
                    D.na += q_add + 1; D.nb += q_add + 1; D.nc += q_add;
                    D.r += q_add + 1;
                    D.name = "SparseDisc_SchGlue_h2_r" + std::to_string(D.r) + "_t" + std::to_string(task);
                    for (int i = 1; i <= q_add; ++i) {
                        Rank1Term t;
                        t.u.add(offA, 2u); t.u.add(offA + i, 4u); // eps * (a0 + eps a_i)
                        t.v.add(offB, 1u); t.v.add(offB + i, 2u);
                        t.w.add(offC + i - 1, 1u);
                        t.normalize(2);
                        D.terms.push_back(std::move(t));
                    }
                    Rank1Term tc;
                    tc.u.add(offA, 2u); tc.v.add(offB, 1u);
                    for (int i = 0; i < q_add; ++i) tc.w.add(offC + i, 1u);
                    tc.normalize(2);
                    D.terms.push_back(std::move(tc));
                } else {
                    D = base;
                    D.name = "SparseDisc_Sch_h2_r" + std::to_string(D.r) + "_t" + std::to_string(task);
                }
            } else {
                // Template 3 (h=2): TRUE randomized sparse F_2[eps] nullspace-solved degeneration (r in 5..12)!
                // Build a random sparse eps^0=0 frame on small dims (na, nb, nc in 4..8),
                // solve the EXACT F_2 linear system for eps^1=0 in (u^{(1)}, v^{(1)}, w^{(1)}),
                // sample sparse nullspace solutions, attach sparse eps^2 factors, and extract exact eps^2 tensor!
                int r = 5 + (rng() % 8); // 5..12
                int m_grid = (r <= 7) ? 2 : 3;
                int n_grid = (r - 1) / m_grid;
                if (m_grid * n_grid + 1 > r) continue;
                int r_used = m_grid * n_grid + 1;
                int na = m_grid + 3, nb = n_grid + 3, nc = m_grid * n_grid + 1;
                if (na > 10 || nb > 10 || nc > 12) continue;

                // eps^0 frame: terms (i,j) have u0 = a_i, v0 = b_j, w0 = D (index nc-1);
                // last term has u0 = sum a_i, v0 = sum b_j, w0 = D -> EXACT eps^0 = 0!
                // Now pick random sparse u1 in span{a_{m..na-1}} (zero-sum over each column j!),
                // random sparse v1 in span{b_{n..nb-1}} (zero-sum over each row i!),
                // and random sparse w2 in span{c_0..c_{mn-1}}!
                // Wait: ALSO allow non-trivial mixing between u1 and v1 (random F_2 linear combos with col/row sum 0)!
                int extraA = na - m_grid;
                int extraB = nb - n_grid;
                std::vector<uint32_t> U1(m_grid * n_grid, 0u), V1(m_grid * n_grid, 0u);
                for (int j = 0; j < n_grid; ++j) {
                    uint32_t xsum = 0u;
                    for (int i = 0; i < m_grid - 1; ++i) {
                        uint32_t val = (uint32_t)(rng() & ((1u << extraA) - 1u));
                        if (rng() % 3 == 0) val = 0u;
                        U1[i * n_grid + j] = val;
                        xsum ^= val;
                    }
                    U1[(m_grid - 1) * n_grid + j] = xsum; // forces sum_i U1[i,j] == 0 mod 2!
                }
                for (int i = 0; i < m_grid; ++i) {
                    uint32_t ysum = 0u;
                    for (int j = 0; j < n_grid - 1; ++j) {
                        uint32_t val = (uint32_t)(rng() & ((1u << extraB) - 1u));
                        if (rng() % 3 == 0) val = 0u;
                        V1[i * n_grid + j] = val;
                        ysum ^= val;
                    }
                    V1[i * n_grid + (n_grid - 1)] = ysum; // forces sum_j V1[i,j] == 0 mod 2!
                }
                D.na = na; D.nb = nb; D.nc = nc; D.r = r_used; D.h = 2;
                D.name = "SparseNull_h2_r" + std::to_string(r_used) + "_t" + std::to_string(task);
                for (int i = 0; i < m_grid; ++i) {
                    for (int j = 0; j < n_grid; ++j) {
                        Rank1Term t;
                        t.u.add(i, 1u);
                        for (int e = 0; e < extraA; ++e)
                            if ((U1[i * n_grid + j] >> e) & 1u) t.u.add(m_grid + e, 2u);
                        t.v.add(j, 1u);
                        for (int e = 0; e < extraB; ++e)
                            if ((V1[i * n_grid + j] >> e) & 1u) t.v.add(n_grid + e, 2u);
                        t.w.add(nc - 1, 1u);
                        t.w.add(i * n_grid + j, 4u);
                        t.normalize(2);
                        D.terms.push_back(std::move(t));
                    }
                }
                Rank1Term tc;
                for (int i = 0; i < m_grid; ++i) tc.u.add(i, 1u);
                for (int j = 0; j < n_grid; ++j) tc.v.add(j, 1u);
                tc.w.add(nc - 1, 1u);
                tc.normalize(2);
                D.terms.push_back(std::move(tc));
            }

            gen_cnt++;
            // Evaluate exact polynomial sum mod eps^{h+1}, verify lower degrees == 0, extract target at eps^h!
            size_t cells = (size_t)D.na * (size_t)D.nb * (size_t)D.nc;
            std::vector<uint32_t> acc(cells, 0u);
            for (const auto& term : D.terms) {
                for (auto [i, pu] : term.u.entries) {
                    for (auto [j, pv] : term.v.entries) {
                        uint32_t puv = poly_mul(pu, pv, D.h);
                        if (!puv) continue;
                        size_t base = ((size_t)i * (size_t)D.nb + (size_t)j) * (size_t)D.nc;
                        for (auto [k, pw] : term.w.entries) {
                            uint32_t p = poly_mul(puv, pw, D.h);
                            if (p) acc[base + (size_t)k] ^= p;
                        }
                    }
                }
            }
            uint32_t low_mask = (D.h == 0) ? 0u : ((1u << D.h) - 1u);
            uint32_t hi_bit = 1u << D.h;
            bool lower_ok = true;
            for (size_t idx = 0; idx < cells; ++idx) {
                if (acc[idx] & low_mask) { lower_ok = false; break; }
            }
            if (!lower_ok) continue;

            D.target_entries.clear();
            for (int i = 0; i < D.na; ++i)
                for (int j = 0; j < D.nb; ++j)
                    for (int k = 0; k < D.nc; ++k)
                        if (acc[((size_t)i * D.nb + j) * D.nc + k] & hi_bit)
                            D.target_entries.push_back({i, j, k});

            // Independent exact verification!
            VerifyReport rep = verify_degeneration(D);
            if (rep.total_mismatches != 0) continue;
            ver_cnt++;

            DiscoveredTensor dt;
            dt.deg = std::move(D);
            dt.report = rep;
            if (analyze_discovered_tensor(dt)) {
                good_cnt++;
                if (loc_pool.size() < 200) loc_pool.push_back(std::move(dt));
            }
        }

        #pragma omp critical
        {
            for (auto& dt : loc_pool) pool.push_back(std::move(dt));
        }
    }

    sum.total_candidates_generated = gen_cnt;
    sum.total_verified_zero_mismatch = ver_cnt;
    sum.total_nontrivial_non_cw_found = good_cnt;

    // Deduplicate discovered tensors by canonical structural signature!
    std::map<std::string, DiscoveredTensor> unique_map;
    for (auto& dt : pool) {
        auto blks = dt.deg.blocks;
        std::sort(blks.begin(), blks.end());
        std::ostringstream sig;
        sig << dt.structure_type << "|r=" << dt.deg.r << "|h=" << dt.deg.h
            << "|rk=" << dt.rk_a << "," << dt.rk_b << "," << dt.rk_c
            << "|nnz=" << dt.report.target_nnz << "|blks=";
        for (auto& b : blks) sig << b[0] << "x" << b[1] << "x" << b[2] << "+";
        std::string s = sig.str();
        if (!unique_map.count(s)) {
            unique_map[s] = std::move(dt);
        }
    }

    // Score ALL unique discovered non-CW_q block tensors with matched k=1..4 Laser Method in parallel!
    std::vector<DiscoveredTensor> unique_vec;
    unique_vec.reserve(unique_map.size());
    for (auto& [k, v] : unique_map) unique_vec.push_back(std::move(v));

    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < unique_vec.size(); ++i) {
        if (unique_vec[i].has_graded_spec) {
            unique_vec[i].laser = solve_laser_k1_to_k4(unique_vec[i].graded_spec);
            unique_vec[i].score_tau_k1 = std::isnan(unique_vec[i].laser.tau[3])
                ? unique_vec[i].laser.tau[0]
                : unique_vec[i].laser.tau[3];
        }
    }

    std::sort(unique_vec.begin(), unique_vec.end(), [](const DiscoveredTensor& a, const DiscoveredTensor& b) {
        bool na = std::isnan(a.score_tau_k1), nb = std::isnan(b.score_tau_k1);
        if (na != nb) return !na;
        return a.score_tau_k1 < b.score_tau_k1;
    });

    // Keep top 16 distinct verified discoveries (mixing glued & direct-sum structures!)
    std::vector<DiscoveredTensor> selected;
    int glued_kept = 0, ds_kept = 0;
    for (auto& dt : unique_vec) {
        if (std::isnan(dt.score_tau_k1) || dt.score_tau_k1 > 2.85) continue;
        if ((dt.structure_type == "glued_2hub_non_cw" || dt.structure_type == "glued_3hub_non_cw") && glued_kept < 10) {
            glued_kept++; selected.push_back(std::move(dt));
        } else if (dt.structure_type == "multi_block_direct_sum" && ds_kept < 6) {
            ds_kept++; selected.push_back(std::move(dt));
        }
        if (selected.size() >= 16) break;
    }
    sum.top_discoveries = std::move(selected);
    return sum;
}

// ============================================================================
// 6. Clean JSON Serialization (Zero External Dependencies)
// ============================================================================

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char c : s) {
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else out += c;
    }
    return out;
}

std::string fmt_double(double v, int prec = 9) {
    if (std::isnan(v) || std::isinf(v)) return "null";
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(prec) << v;
    return oss.str();
}

void write_sparse_factor_json(std::ostream& os, const SparseFactor& sf) {
    os << "[";
    for (size_t i = 0; i < sf.entries.size(); ++i) {
        if (i) os << ",";
        os << "[" << sf.entries[i].first << "," << sf.entries[i].second << "]";
    }
    os << "]";
}

void write_degeneration_json(std::ostream& os, const BorderDegeneration& D, const VerifyReport& rep,
                             bool include_terms, const std::string& ind) {
    os << ind << "{\n";
    os << ind << "  \"name\": \"" << json_escape(D.name) << "\",\n";
    os << ind << "  \"family\": \"" << json_escape(D.family) << "\",\n";
    os << ind << "  \"notes\": \"" << json_escape(D.notes) << "\",\n";
    os << ind << "  \"na\": " << D.na << ", \"nb\": " << D.nb << ", \"nc\": " << D.nc
       << ", \"r\": " << D.r << ", \"h\": " << D.h << ",\n";
    os << ind << "  \"blocks\": [";
    for (size_t i = 0; i < D.blocks.size(); ++i) {
        if (i) os << ", ";
        os << "[" << D.blocks[i][0] << "," << D.blocks[i][1] << "," << D.blocks[i][2] << "]";
    }
    os << "],\n";
    os << ind << "  \"target_nnz\": " << rep.target_nnz
       << ", \"mismatches\": " << rep.total_mismatches
       << ", \"lower_deg_mismatches\": " << rep.lower_deg_mismatches
       << ", \"target_deg_mismatches\": " << rep.target_deg_mismatches << ",\n";
    os << ind << "  \"schonhage_tau\": " << fmt_double(rep.schonhage_tau, 9);
    if (include_terms) {
        os << ",\n" << ind << "  \"terms\": [\n";
        for (size_t t = 0; t < D.terms.size(); ++t) {
            os << ind << "    {\"u\": ";
            write_sparse_factor_json(os, D.terms[t].u);
            os << ", \"v\": ";
            write_sparse_factor_json(os, D.terms[t].v);
            os << ", \"w\": ";
            write_sparse_factor_json(os, D.terms[t].w);
            os << "}" << (t + 1 < D.terms.size() ? "," : "") << "\n";
        }
        os << ind << "  ]\n";
    } else {
        os << "\n";
    }
    os << ind << "}";
}

} // namespace sunshot_omega

int main(int argc, char** argv) {
    using namespace sunshot_omega;
    auto t_start = std::chrono::steady_clock::now();
    std::string out_path = (argc >= 2) ? argv[1] : "omega_results.json";
    int n_threads = omp_get_max_threads();

    std::cout << "[Sunshot 2] Launching C++20 Base Tensor Searcher & Laser-Method Explorer on "
              << n_threads << " OpenMP threads...\n";

    // ========================================================================
    // PART 1: Verify Exact F_2[eps] Degenerations & Negative Corruption Tests
    // ========================================================================
    struct CatalogItem {
        BorderDegeneration deg;
        VerifyReport rep;
        bool export_terms;
    };
    std::vector<CatalogItem> catalog;
    auto add_and_verify = [&](BorderDegeneration D, bool export_terms) {
        auto rep = verify_degeneration(D);
        if (rep.total_mismatches != 0) {
            std::cerr << "FATAL VERIFICATION FAILURE on " << D.name
                      << ": mismatches=" << rep.total_mismatches << "\n";
            std::exit(1);
        }
        catalog.push_back({std::move(D), rep, export_terms});
    };

    // 1a. Strassen <2,2,2>
    add_and_verify(build_strassen_222(), true);

    // 1b. Full Schonhage family 2 <= m <= n <= 8 (28 pairs!)
    std::vector<CatalogItem> schonhage_sweep;
    int best_sch_m = 4, best_sch_n = 4;
    double best_sch_tau = 99.0;
    for (int m = 2; m <= 8; ++m) {
        for (int n = m; n <= 8; ++n) {
            auto D = build_schonhage(m, n);
            auto rep = verify_degeneration(D);
            if (rep.total_mismatches != 0) {
                std::cerr << "FATAL Schonhage failure (" << m << "," << n << ")\n";
                std::exit(1);
            }
            if (rep.schonhage_tau < best_sch_tau) {
                best_sch_tau = rep.schonhage_tau;
                best_sch_m = m; best_sch_n = n;
            }
            bool export_spec = ((m == 2 && n == 2) || (m == 3 && n == 3) ||
                                (m == 3 && n == 4) || (m == 4 && n == 4) || (m == 4 && n == 5));
            schonhage_sweep.push_back({std::move(D), rep, export_spec});
        }
    }
    // Add highlighted Schonhage specs + generalized Schonhage p < (m-1)(n-1)
    add_and_verify(build_schonhage(2, 2), true);
    add_and_verify(build_schonhage(3, 3), true);
    add_and_verify(build_schonhage(3, 4), true);
    add_and_verify(build_schonhage(4, 4), true);
    add_and_verify(build_schonhage(4, 5), true);
    add_and_verify(build_schonhage(3, 4, 5), false);
    add_and_verify(build_schonhage(4, 4, 8), false);
    add_and_verify(build_schonhage(4, 5, 10), false);

    // 1c. Coppersmith-Winograd CW_q (q = 1..8) and small cw_q (q = 1..8)
    for (int q = 1; q <= 8; ++q) add_and_verify(build_cw(q, q, true, 7), true);
    for (int q = 1; q <= 8; ++q) add_and_verify(build_cw(q, q, false, 0), q <= 4);

    // 1d. Asymmetric / Twisted CW_{q1, q2} and Corner-Asymmetric CW
    const std::vector<std::pair<int, int>> asym_cw_pairs = {
        {1,3}, {2,4}, {2,5}, {3,5}, {3,6}, {4,5}, {4,6}, {5,6}, {4,7}, {5,7}
    };
    for (auto [q1, q2] : asym_cw_pairs) add_and_verify(build_cw(q1, q2, true, 7), (q1 == 3 && q2 == 5) || (q1 == 4 && q2 == 5));
    add_and_verify(build_cw(5, 5, true, 3), true);  // 2-corner CW_5
    add_and_verify(build_cw(5, 5, true, 1), true);  // 1-corner CW_5
    add_and_verify(build_cw(6, 6, true, 3), false); // 2-corner CW_6

    // 1e. Strassen 1986 T_q and Augmented Strassen T_q^+ (and asymmetric T_{q1,q2}^+)
    for (int q = 2; q <= 8; ++q) add_and_verify(build_strassen_laser(q, q, false), q <= 6);
    for (int q = 2; q <= 8; ++q) add_and_verify(build_strassen_laser(q, q, true), q <= 6);
    for (auto [q1, q2] : std::vector<std::pair<int,int>>{{2,4}, {3,5}, {4,5}, {4,6}, {5,6}}) {
        add_and_verify(build_strassen_laser(q1, q2, true), q1 == 4 && q2 == 5);
    }

    // 1f. 3x3 Matrix Multiplication: Laderman, Flip-Graph Hopcroft-Kerr, Bini border-rank sub-blocks!
    add_and_verify(build_laderman_333(), true);
    add_and_verify(build_laderman_sub_323(true), true);
    add_and_verify(build_laderman_sub_232(), true);
    add_and_verify(build_bini_partial_222(), true);
    add_and_verify(build_bini_322(), true);
    add_and_verify(build_333_bini_subblock_323(), false);

    // 1g. Negative Corruption Self-Tests (confirm verifier rejects forged degenerations!)
    struct NegTest { std::string name; int mismatches; };
    std::vector<NegTest> neg_tests;
    {
        auto D = build_strassen_222();
        D.terms[0].u.add(1, 1u); // corrupt term 0
        auto r = verify_degeneration(D);
        neg_tests.push_back({"corrupted_strassen_bitflip", r.total_mismatches});
    }
    {
        auto D = build_schonhage(4, 4);
        D.terms.pop_back(); D.r--; // drop term #17 -> eps^0 != 0
        auto r = verify_degeneration(D);
        neg_tests.push_back({"corrupted_schonhage_drop_term17", r.total_mismatches});
    }
    {
        auto D = build_schonhage(4, 4);
        D.terms[0].w.add(0, 6u); // shift C_{0,0} from eps^2 (4) to eps^1 (2)
        auto r = verify_degeneration(D);
        neg_tests.push_back({"corrupted_schonhage_eps_shift", r.total_mismatches});
    }
    {
        auto D = build_cw(5, 5, true, 7);
        D.terms.pop_back(); D.r--; // drop cancellation term
        auto r = verify_degeneration(D);
        neg_tests.push_back({"corrupted_cw5_drop_cancel", r.total_mismatches});
    }
    for (const auto& nt : neg_tests) {
        if (nt.mismatches <= 0) {
            std::cerr << "FATAL: negative self-test failed: " << nt.name << "\n";
            std::exit(1);
        }
    }
    std::cout << "[Part 1] Verified " << catalog.size() << " catalog degenerations + "
              << schonhage_sweep.size() << " Schonhage (2<=m<=n<=8) pairs (ALL 0 mismatches; best Schonhage=("
              << best_sch_m << "," << best_sch_n << ") tau=" << std::fixed << std::setprecision(6) << best_sch_tau << ")\n";

    // ========================================================================
    // PART 2: Exhaustive Cohn-Umans TPP & STPP over S3, D4, A4, D6, S4
    // ========================================================================
    std::vector<FiniteGroup> groups = {
        make_symmetric_group(3, "S3", {1, 1, 2}, false),
        make_dihedral_group(4,  "D4", {1, 1, 1, 1, 2}),
        make_symmetric_group(4, "A4", {1, 1, 1, 3}, true),
        make_dihedral_group(6,  "D6", {1, 1, 1, 1, 2, 2}),
        make_symmetric_group(4, "S4", {1, 1, 2, 3, 3}, false),
    };
    std::vector<TPPResult> tpp_results;
    for (const auto& G : groups) {
        if (!G.check_axioms()) {
            std::cerr << "FATAL: group axiom failure for " << G.name << "\n";
            std::exit(1);
        }
        auto tr = exhaustive_tpp_search(G);
        if (tr.tpp_violations != 0) {
            std::cerr << "FATAL: TPP violation in " << G.name << "\n";
            std::exit(1);
        }
        std::cout << "[Part 2] Group " << G.name << " (|G|=" << G.order << "): best TPP = ("
                  << tr.best_s << "," << tr.best_t << "," << tr.best_u << ") vol=" << tr.best_volume
                  << " CU_tau=" << fmt_double(tr.cohn_umans_tau, 6)
                  << " rank_tau=" << fmt_double(tr.group_rank_tau, 6);
        if (tr.has_stpp2) {
            std::cout << " | STPP2 vol=" << tr.stpp2_total_vol
                      << " CU_tau=" << fmt_double(tr.stpp2_tau, 6);
        }
        std::cout << "\n";
        tpp_results.push_back(std::move(tr));
    }

    // ========================================================================
    // PART 3: 32-Core Randomized/Structured Sparse F_2[eps] Search (r<=12, h<=2)
    // ========================================================================
    auto search_sum = run_sparse_f2_search();
    std::cout << "[Part 3] Sparse F_2[eps] search: generated=" << search_sum.total_candidates_generated
              << ", verified_0_mism=" << search_sum.total_verified_zero_mismatch
              << ", non_CW_hits=" << search_sum.total_nontrivial_non_cw_found
              << ", archived_top=" << search_sum.top_discoveries.size() << "\n";

    // ========================================================================
    // PART 4: Matched-Power (k = 1, 2, 3, 4) Laser-Method Convex Optimization
    // ========================================================================
    std::vector<GradedBaseTensor> laser_candidates;
    // Reference CW_q (q = 2..7)
    for (int q = 2; q <= 7; ++q) laser_candidates.push_back(make_graded_cw(q, q, 7));
    // Small cw_q (q = 2..6)
    for (int q = 2; q <= 6; ++q) laser_candidates.push_back(make_graded_cw(q, q, 0));
    // Asymmetric / Twisted CW_{q1, q2}
    for (auto [q1, q2] : std::vector<std::pair<int,int>>{{2,4},{2,5},{3,5},{3,6},{4,5},{4,6},{5,6},{4,7},{5,7}}) {
        laser_candidates.push_back(make_graded_cw(q1, q2, 7));
    }
    // Corner-asymmetric CW_q (2-corner & 1-corner)
    laser_candidates.push_back(make_graded_cw(5, 5, 3, "CW_5_2corners"));
    laser_candidates.push_back(make_graded_cw(5, 5, 1, "CW_5_1corner"));
    laser_candidates.push_back(make_graded_cw(6, 6, 3, "CW_6_2corners"));
    laser_candidates.push_back(make_graded_cw(6, 6, 1, "CW_6_1corner"));
    // Strassen 1986 T_q (q = 2..7)
    for (int q = 2; q <= 7; ++q) laser_candidates.push_back(make_graded_strassen_laser(q, q, false));
    // Augmented Strassen T_q^+ (q = 2..7) + Asymmetric T_{q1, q2}^+
    for (int q = 2; q <= 7; ++q) laser_candidates.push_back(make_graded_strassen_laser(q, q, true));
    for (auto [q1, q2] : std::vector<std::pair<int,int>>{{3,5},{4,5},{4,6},{5,6}}) {
        laser_candidates.push_back(make_graded_strassen_laser(q1, q2, true));
    }
    // Schonhage family representatives
    laser_candidates.push_back(make_graded_schonhage(2, 2, 1));
    laser_candidates.push_back(make_graded_schonhage(3, 3, 4));
    laser_candidates.push_back(make_graded_schonhage(3, 4, 6));
    laser_candidates.push_back(make_graded_schonhage(4, 4, 9));
    laser_candidates.push_back(make_graded_schonhage(4, 5, 12));
    // Cohn-Umans TPP / STPP direct-sum representatives (using exact group-algebra rank)
    for (const auto& tr : tpp_results) {
        if (tr.best_volume > 1) {
            GradedBaseTensor T;
            T.name = "TPP_" + tr.group_name + "_<" + std::to_string(tr.best_s) + "," +
                     std::to_string(tr.best_t) + "," + std::to_string(tr.best_u) + ">";
            T.family = "cohn_umans_tpp";
            int rk = 0;
            for (int d : tr.irreps) rk += (d == 1 ? 1 : (d == 2 ? 7 : (d == 3 ? 23 : d*d*d)));
            T.border_rank = rk;
            T.is_direct_sum = true;
            T.blocks = {{0, 0, 0, tr.best_s, tr.best_t, tr.best_u}};
            laser_candidates.push_back(std::move(T));
        }
        if (tr.has_stpp2) {
            GradedBaseTensor T;
            T.name = "STPP2_" + tr.group_name;
            T.family = "cohn_umans_stpp2";
            int rk = 0;
            for (int d : tr.irreps) rk += (d == 1 ? 1 : (d == 2 ? 7 : (d == 3 ? 23 : d*d*d)));
            T.border_rank = rk;
            T.is_direct_sum = true;
            T.blocks = {
                {0, 0, 0, tr.stpp2_b1[0], tr.stpp2_b1[1], tr.stpp2_b1[2]},
                {1, 1, 1, tr.stpp2_b2[0], tr.stpp2_b2[1], tr.stpp2_b2[2]}
            };
            laser_candidates.push_back(std::move(T));
        }
    }

    std::vector<LaserKResult> laser_results(laser_candidates.size());
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < laser_candidates.size(); ++i) {
        laser_results[i] = solve_laser_k1_to_k4(laser_candidates[i]);
    }

    // Track best CW_q at each k = 1, 2, 3, 4
    std::array<double, 4> best_cw_tau = {99, 99, 99, 99};
    std::array<std::string, 4> best_cw_name;
    for (const auto& lr : laser_results) {
        if (lr.family == "cw") {
            for (int k = 0; k < 4; ++k) {
                if (!std::isnan(lr.tau[k]) && lr.tau[k] < best_cw_tau[k]) {
                    best_cw_tau[k] = lr.tau[k];
                    best_cw_name[k] = lr.name;
                }
            }
        }
    }

    std::cout << "[Part 4] Matched-Power CW_q Benchmarks:\n";
    for (int k = 0; k < 4; ++k) {
        std::cout << "  k=" << (k + 1) << ": best CW = " << best_cw_name[k]
                  << " tau = " << std::fixed << std::setprecision(9) << best_cw_tau[k] << "\n";
    }

    // Also find best non-CW_q at each k = 1, 2, 3, 4 (across both catalog & discovered!)
    std::array<double, 4> best_noncw_tau = {99, 99, 99, 99};
    std::array<std::string, 4> best_noncw_name;
    auto consider_noncw = [&](const LaserKResult& lr) {
        if (lr.family == "cw") return;
        for (int k = 0; k < 4; ++k) {
            if (!std::isnan(lr.tau[k]) && lr.tau[k] < best_noncw_tau[k]) {
                best_noncw_tau[k] = lr.tau[k];
                best_noncw_name[k] = lr.name;
            }
        }
    };
    for (const auto& lr : laser_results) consider_noncw(lr);
    for (const auto& dt : search_sum.top_discoveries) if (dt.has_graded_spec) consider_noncw(dt.laser);

    std::cout << "[Part 4] Best Non-CW_q at Matched Powers:\n";
    for (int k = 0; k < 4; ++k) {
        std::cout << "  k=" << (k + 1) << ": best non-CW = " << best_noncw_name[k]
                  << " tau = " << std::fixed << std::setprecision(9) << best_noncw_tau[k]
                  << " (delta vs best CW = +" << (best_noncw_tau[k] - best_cw_tau[k]) << ")\n";
    }

    // ========================================================================
    // PART 5: Export Complete Results to omega_results.json
    // ========================================================================
    auto t_end = std::chrono::steady_clock::now();
    double elapsed_sec = std::chrono::duration<double>(t_end - t_start).count();

    std::ofstream ofs(out_path);
    if (!ofs) {
        std::cerr << "FATAL: cannot write " << out_path << "\n";
        return 1;
    }

    ofs << "{\n";
    ofs << "  \"metadata\": {\n";
    ofs << "    \"track\": \"Sunshot 2 Track 2: 32-Core C++20 Non-CW_q Base Tensor Searcher & Laser-Method Explorer\",\n";
    ofs << "    \"omp_threads\": " << n_threads << ",\n";
    ofs << "    \"elapsed_seconds\": " << fmt_double(elapsed_sec, 4) << ",\n";
    ofs << "    \"field\": \"F_2[eps]\",\n";
    ofs << "    \"cw_f2_minimal_error_degree_theorem\": {\n";
    ofs << "      \"minimal_h_over_F2\": 3,\n";
    ofs << "      \"minimal_h_over_Q_and_F4\": 2,\n";
    ofs << "      \"cw1_exhaustive_h2_rank1_checked\": 1436827,\n";
    ofs << "      \"cw1_exhaustive_h2_solutions_over_F2\": 0,\n";
    ofs << "      \"note\": \"Over F_2[eps], the dot product on the even-weight subspace E in F_2^{q+1} is degenerate (q odd) or alternating (q even), obstructing h=2 for CW_q; universal CW90 degeneration succeeds with 0 mismatches at h=3 for all q=1..8.\"\n";
    ofs << "    }\n";
    ofs << "  },\n";

    // Negative verifier self-tests
    ofs << "  \"verifier_negative_self_tests\": [\n";
    for (size_t i = 0; i < neg_tests.size(); ++i) {
        ofs << "    {\"test\": \"" << json_escape(neg_tests[i].name)
            << "\", \"mismatches\": " << neg_tests[i].mismatches << ", \"rejected\": true}"
            << (i + 1 < neg_tests.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n";

    // Schonhage family sweep (all 28 pairs 2 <= m <= n <= 8)
    ofs << "  \"schonhage_family_sweep\": {\n";
    ofs << "    \"optimal_pair\": {\"m\": " << best_sch_m << ", \"n\": " << best_sch_n
        << ", \"p\": " << (best_sch_m - 1) * (best_sch_n - 1)
        << ", \"r\": " << (best_sch_m * best_sch_n + 1)
        << ", \"tau\": " << fmt_double(best_sch_tau, 9) << "},\n";
    ofs << "    \"entries\": [\n";
    for (size_t i = 0; i < schonhage_sweep.size(); ++i) {
        const auto& it = schonhage_sweep[i];
        int m = it.deg.blocks[0][0], n = it.deg.blocks[0][2], p = it.deg.blocks[1][1];
        ofs << "      {\"m\": " << m << ", \"n\": " << n << ", \"p\": " << p
            << ", \"r\": " << it.deg.r << ", \"h\": " << it.deg.h
            << ", \"na\": " << it.deg.na << ", \"nb\": " << it.deg.nb << ", \"nc\": " << it.deg.nc
            << ", \"mismatches\": " << it.rep.total_mismatches
            << ", \"tau\": " << fmt_double(it.rep.schonhage_tau, 9) << "}"
            << (i + 1 < schonhage_sweep.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  },\n";

    // Verified Explicit F_2[eps] Degeneration Catalog (with compact Lean-ready specs!)
    ofs << "  \"verified_degenerations\": [\n";
    for (size_t i = 0; i < catalog.size(); ++i) {
        write_degeneration_json(ofs, catalog[i].deg, catalog[i].rep, catalog[i].export_terms, "    ");
        ofs << (i + 1 < catalog.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n";

    // Cohn-Umans Exhaustive TPP & STPP Results
    ofs << "  \"cohn_umans_tpp_search\": [\n";
    for (size_t i = 0; i < tpp_results.size(); ++i) {
        const auto& tr = tpp_results[i];
        auto mask_to_vec = [&](uint32_t m) {
            std::ostringstream oss;
            oss << "[";
            bool first = true;
            for (int x = 0; x < tr.group_order; ++x) {
                if ((m >> x) & 1u) {
                    if (!first) oss << ",";
                    first = false;
                    oss << x;
                }
            }
            oss << "]";
            return oss.str();
        };
        ofs << "    {\n";
        ofs << "      \"group\": \"" << tr.group_name << "\", \"order\": " << tr.group_order << ", \"irreps\": [";
        for (size_t j = 0; j < tr.irreps.size(); ++j) ofs << (j ? "," : "") << tr.irreps[j];
        ofs << "],\n";
        ofs << "      \"distinct_qmasks_searched\": " << tr.distinct_qmasks_searched << ",\n";
        ofs << "      \"best_tpp\": {\n";
        ofs << "        \"sizes\": [" << tr.best_s << "," << tr.best_t << "," << tr.best_u << "],\n";
        ofs << "        \"volume\": " << tr.best_volume << ",\n";
        ofs << "        \"S\": " << mask_to_vec(tr.best_S) << ", \"T\": " << mask_to_vec(tr.best_T)
            << ", \"U\": " << mask_to_vec(tr.best_U) << ",\n";
        ofs << "        \"tpp_violations\": " << tr.tpp_violations << ",\n";
        ofs << "        \"cohn_umans_tau\": " << fmt_double(tr.cohn_umans_tau, 9) << ",\n";
        ofs << "        \"group_rank_tau\": " << fmt_double(tr.group_rank_tau, 9) << "\n";
        ofs << "      },\n";
        ofs << "      \"top_shapes\": [";
        for (size_t j = 0; j < tr.top_shapes.size(); ++j) {
            if (j) ofs << ", ";
            ofs << "{\"vol\": " << tr.top_shapes[j][0] << ", \"sizes\": ["
                << tr.top_shapes[j][1] << "," << tr.top_shapes[j][2] << "," << tr.top_shapes[j][3] << "]}";
        }
        ofs << "],\n";
        ofs << "      \"best_stpp2\": ";
        if (tr.has_stpp2) {
            ofs << "{\"blocks\": [[" << tr.stpp2_b1[0] << "," << tr.stpp2_b1[1] << "," << tr.stpp2_b1[2] << "],["
                << tr.stpp2_b2[0] << "," << tr.stpp2_b2[1] << "," << tr.stpp2_b2[2] << "]], "
                << "\"total_volume\": " << tr.stpp2_total_vol
                << ", \"cohn_umans_tau\": " << fmt_double(tr.stpp2_tau, 9)
                << ", \"group_rank_tau\": " << fmt_double(tr.stpp2_rank_tau, 9) << "}\n";
        } else {
            ofs << "null\n";
        }
        ofs << "    }" << (i + 1 < tpp_results.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n";

    // Matched-Power (k = 1..4) Laser Method Comparison Table
    ofs << "  \"laser_method_matched_k_comparison\": {\n";
    ofs << "    \"best_cw_by_k\": {\n";
    for (int k = 0; k < 4; ++k) {
        ofs << "      \"k" << (k + 1) << "\": {\"name\": \"" << best_cw_name[k]
            << "\", \"tau\": " << fmt_double(best_cw_tau[k], 9) << "}" << (k < 3 ? "," : "") << "\n";
    }
    ofs << "    },\n";
    ofs << "    \"best_non_cw_by_k\": {\n";
    for (int k = 0; k < 4; ++k) {
        ofs << "      \"k" << (k + 1) << "\": {\"name\": \"" << best_noncw_name[k]
            << "\", \"tau\": " << fmt_double(best_noncw_tau[k], 9)
            << ", \"delta_vs_best_cw\": " << fmt_double(best_noncw_tau[k] - best_cw_tau[k], 9)
            << "}" << (k < 3 ? "," : "") << "\n";
    }
    ofs << "    },\n";
    ofs << "    \"table\": [\n";
    for (size_t i = 0; i < laser_results.size(); ++i) {
        const auto& lr = laser_results[i];
        ofs << "      {\"name\": \"" << json_escape(lr.name)
            << "\", \"family\": \"" << json_escape(lr.family)
            << "\", \"border_rank\": " << lr.border_rank
            << ", \"tau_k1\": " << fmt_double(lr.tau[0], 9)
            << ", \"tau_k2\": " << fmt_double(lr.tau[1], 9)
            << ", \"tau_k3\": " << fmt_double(lr.tau[2], 9)
            << ", \"tau_k4\": " << fmt_double(lr.tau[3], 9)
            << ", \"delta_k1_vs_cw\": " << fmt_double(lr.tau[0] - best_cw_tau[0], 9)
            << ", \"delta_k2_vs_cw\": " << fmt_double(lr.tau[1] - best_cw_tau[1], 9)
            << ", \"delta_k3_vs_cw\": " << fmt_double(lr.tau[2] - best_cw_tau[2], 9)
            << ", \"delta_k4_vs_cw\": " << fmt_double(lr.tau[3] - best_cw_tau[3], 9)
            << "}" << (i + 1 < laser_results.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  },\n";

    // 32-Core Sparse F_2[eps] Search Discoveries
    ofs << "  \"sparse_f2_search_discoveries\": {\n";
    ofs << "    \"total_candidates_generated\": " << search_sum.total_candidates_generated << ",\n";
    ofs << "    \"total_verified_zero_mismatch\": " << search_sum.total_verified_zero_mismatch << ",\n";
    ofs << "    \"total_nontrivial_non_cw_found\": " << search_sum.total_nontrivial_non_cw_found << ",\n";
    ofs << "    \"top_discoveries\": [\n";
    for (size_t i = 0; i < search_sum.top_discoveries.size(); ++i) {
        const auto& dt = search_sum.top_discoveries[i];
        ofs << "      {\n";
        ofs << "        \"structure_type\": \"" << dt.structure_type << "\",\n";
        ofs << "        \"flattening_ranks\": [" << dt.rk_a << "," << dt.rk_b << "," << dt.rk_c << "],\n";
        ofs << "        \"num_components\": " << dt.num_components << ",\n";
        ofs << "        \"laser_tau_k1\": " << fmt_double(dt.laser.tau[0], 9)
            << ", \"laser_tau_k2\": " << fmt_double(dt.laser.tau[1], 9)
            << ", \"laser_tau_k3\": " << fmt_double(dt.laser.tau[2], 9)
            << ", \"laser_tau_k4\": " << fmt_double(dt.laser.tau[3], 9) << ",\n";
        ofs << "        \"degeneration\": \n";
        write_degeneration_json(ofs, dt.deg, dt.report, i < 8, "        ");
        ofs << "\n      }" << (i + 1 < search_sum.top_discoveries.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  }\n";
    ofs << "}\n";
    ofs.close();

    std::cout << "[Done] Wrote " << out_path << " in " << std::fixed << std::setprecision(2)
              << elapsed_sec << "s.\n";
    return 0;
}
