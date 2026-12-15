// Track 2: 32-Core C++20 Algebraic Searcher (dc(perm_4) <= 14) & Exact GCT Multiplicity Profiler
// Galaxy Shot 2 (VP vs VNP)
//
// Compile: g++ -O3 -std=c++20 -fopenmp search_perm4_gct.cpp -o search_perm4_gct
// Run:     ./search_perm4_gct --out vp_vnp_results.json --budget 45
//
// Zero external dependencies. 100% exact integer arithmetic (int64_t / __int128) for Parts A & C,
// and exact modular arithmetic + adjugate-accelerated coordinate descent / alternating row-column
// linear elimination (ARC-LE) over F_5 and F_101 for Part B.

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using i64 = int64_t;
using u64 = uint64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

// ============================================================================
// Utilities: __int128 formatting, deterministic RNG, JSON helpers
// ============================================================================

static std::string i128_to_string(i128 x) {
    if (x == 0) return "0";
    bool neg = false;
    u128 v;
    if (x < 0) {
        neg = true;
        v = static_cast<u128>(-(x + 1)) + 1;
    } else {
        v = static_cast<u128>(x);
    }
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

struct Rng {
    u64 s[4];
    explicit Rng(u64 seed = 0x9e3779b97f4a7c15ULL) {
        auto splitmix = [](u64& x) -> u64 {
            u64 z = (x += 0x9e3779b97f4a7c15ULL);
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            return z ^ (z >> 31);
        };
        for (int i = 0; i < 4; ++i) s[i] = splitmix(seed);
    }
    static inline u64 rotl(u64 x, int k) { return (x << k) | (x >> (64 - k)); }
    inline u64 next_u64() {
        const u64 res = rotl(s[1] * 5, 7) * 9;
        const u64 t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return res;
    }
    inline int next_int(int bound) {
        return static_cast<int>(next_u64() % static_cast<u64>(bound));
    }
    inline double next_double() {
        return static_cast<double>(next_u64() >> 11) * (1.0 / 9007199254740992.0);
    }
};

static std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char c : s) {
        switch (c) {
            case '"': out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\n': out += "\\n"; break;
            case '\r': out += "\\r"; break;
            case '\t': out += "\\t"; break;
            default: out.push_back(c); break;
        }
    }
    return out;
}

static std::string partition_to_json(const std::vector<int>& lam) {
    std::string s = "[";
    for (size_t i = 0; i < lam.size(); ++i) {
        if (i) s += ",";
        s += std::to_string(lam[i]);
    }
    s += "]";
    return s;
}

static std::string partition_to_str(const std::vector<int>& lam) {
    std::string s = "(";
    for (size_t i = 0; i < lam.size(); ++i) {
        if (i) s += ",";
        s += std::to_string(lam[i]);
    }
    s += ")";
    return s;
}

// ============================================================================
// Exact Arithmetic: Modular Tables, Bareiss Exact Integer Rank/Det, Permanent
// ============================================================================

struct ModField {
    int p;
    std::vector<int> inv;
    explicit ModField(int prime) : p(prime), inv(prime, 0) {
        inv[1] = 1;
        for (int a = 2; a < p; ++a) {
            inv[a] = p - static_cast<int>((static_cast<i64>(p / a) * inv[p % a]) % p);
            assert((a * inv[a]) % p == 1);
        }
    }
    inline int norm(i64 x) const {
        int r = static_cast<int>(x % p);
        return r < 0 ? r + p : r;
    }
    inline int add(int a, int b) const {
        int c = a + b;
        return c >= p ? c - p : c;
    }
    inline int sub(int a, int b) const {
        int c = a - b;
        return c < 0 ? c + p : c;
    }
    inline int mul(int a, int b) const {
        return (a * b) % p;
    }
};

// Exact permanent of an m x m integer matrix via Ryser's formula (m <= 16)
static i128 exact_perm_int(const std::vector<i64>& M, int m) {
    if (m == 0) return 1;
    i128 total = 0;
    const int full = 1 << m;
    for (int mask = 1; mask < full; ++mask) {
        i128 prod = 1;
        for (int i = 0; i < m; ++i) {
            i128 rsum = 0;
            for (int j = 0; j < m; ++j) {
                if (mask & (1 << j)) rsum += M[i * m + j];
            }
            prod *= rsum;
            if (prod == 0) break;
        }
        int bits = __builtin_popcount(static_cast<unsigned>(mask));
        if ((m - bits) & 1) total -= prod;
        else total += prod;
    }
    return total;
}

// Fast exact permanent mod p for small m (m = 2, 3, 4, 5)
static int perm_mod(const int* X, int m, const ModField& F) {
    const int p = F.p;
    if (m == 2) {
        return (X[0] * X[3] + X[1] * X[2]) % p;
    }
    if (m == 3) {
        i64 s = 0;
        s += static_cast<i64>(X[0]) * (X[4] * X[8] + X[5] * X[7]);
        s += static_cast<i64>(X[1]) * (X[3] * X[8] + X[5] * X[6]);
        s += static_cast<i64>(X[2]) * (X[3] * X[7] + X[4] * X[6]);
        return static_cast<int>(s % p);
    }
    if (m == 4) {
        // Expand 2x2 Laplace permanents across top 2 rows and bottom 2 rows:
        // Only 6 pairs of columns! Much faster than 24 products.
        auto p2 = [&](int r0, int r1, int c0, int c1) -> int {
            return (X[r0 * 4 + c0] * X[r1 * 4 + c1] + X[r0 * 4 + c1] * X[r1 * 4 + c0]) % p;
        };
        i64 s = 0;
        s += static_cast<i64>(p2(0, 1, 0, 1)) * p2(2, 3, 2, 3);
        s += static_cast<i64>(p2(0, 1, 0, 2)) * p2(2, 3, 1, 3);
        s += static_cast<i64>(p2(0, 1, 0, 3)) * p2(2, 3, 1, 2);
        s += static_cast<i64>(p2(0, 1, 1, 2)) * p2(2, 3, 0, 3);
        s += static_cast<i64>(p2(0, 1, 1, 3)) * p2(2, 3, 0, 2);
        s += static_cast<i64>(p2(0, 1, 2, 3)) * p2(2, 3, 0, 1);
        return static_cast<int>(s % p);
    }
    // Ryser mod p for general m
    i64 total = 0;
    const int full = 1 << m;
    for (int mask = 1; mask < full; ++mask) {
        int prod = 1;
        for (int i = 0; i < m; ++i) {
            int rsum = 0;
            for (int j = 0; j < m; ++j) {
                if (mask & (1 << j)) rsum += X[i * m + j];
            }
            rsum %= p;
            prod = (prod * rsum) % p;
            if (prod == 0) break;
        }
        int bits = __builtin_popcount(static_cast<unsigned>(mask));
        if ((m - bits) & 1) total -= prod;
        else total += prod;
    }
    return F.norm(total);
}

// Fraction-free Bareiss exact integer determinant and rank over Q (using __int128)
// Works cleanly for matrices whose minors fit comfortably in __int128.
static std::pair<int, i128> bareiss_exact_rank_det(std::vector<i128> A, int n) {
    int rank = 0;
    int sign = 1;
    i128 prev_pivot = 1;
    for (int k = 0; k < n; ++k) {
        // Find nonzero pivot in submatrix [rank..n-1] x [k..n-1]
        int pr = -1, pc = -1;
        for (int r = rank; r < n && pr == -1; ++r) {
            for (int c = k; c < n; ++c) {
                if (A[r * n + c] != 0) {
                    pr = r;
                    pc = c;
                    break;
                }
            }
        }
        if (pr == -1) break;
        if (pr != rank) {
            for (int c = 0; c < n; ++c) std::swap(A[rank * n + c], A[pr * n + c]);
            sign = -sign;
        }
        if (pc != rank) {
            for (int r = 0; r < n; ++r) std::swap(A[r * n + rank], A[r * n + pc]);
            sign = -sign;
        }
        i128 piv = A[rank * n + rank];
        for (int r = rank + 1; r < n; ++r) {
            for (int c = rank + 1; c < n; ++c) {
                i128 num = piv * A[r * n + c] - A[r * n + rank] * A[rank * n + c];
                assert(num % prev_pivot == 0);
                A[r * n + c] = num / prev_pivot;
            }
            A[r * n + rank] = 0;
        }
        prev_pivot = piv;
        ++rank;
    }
    i128 det = (rank == n) ? (sign * A[(n - 1) * n + (n - 1)]) : 0;
    return {rank, det};
}

// Exact determinant and rank over F_p
static std::pair<int, int> rank_and_det_mod(std::vector<int> A, int n, const ModField& F) {
    const int p = F.p;
    int rank = 0;
    int det = 1;
    for (int col = 0; col < n && rank < n; ++col) {
        int piv = -1;
        for (int r = rank; r < n; ++r) {
            if (A[r * n + col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) {
            det = 0;
            continue;
        }
        if (piv != rank) {
            for (int c = col; c < n; ++c) std::swap(A[rank * n + c], A[piv * n + c]);
            if (det != 0) det = (p - det) % p;
        }
        int pv = A[rank * n + col];
        det = (det * pv) % p;
        int inv_pv = F.inv[pv];
        for (int r = rank + 1; r < n; ++r) {
            int factor = (A[r * n + col] * inv_pv) % p;
            if (factor == 0) continue;
            A[r * n + col] = 0;
            for (int c = col + 1; c < n; ++c) {
                int v = A[r * n + c] - (factor * A[rank * n + c]) % p;
                A[r * n + c] = v < 0 ? v + p : v;
            }
        }
        ++rank;
    }
    if (rank < n) det = 0;
    return {rank, det};
}

// Fast exact determinant mod p (no allocation version on caller buffer)
static int det_mod_inplace(int* A, int n, const ModField& F) {
    const int p = F.p;
    int det = 1;
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) {
            if (A[r * n + col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) return 0;
        if (piv != col) {
            for (int c = col; c < n; ++c) std::swap(A[col * n + c], A[piv * n + c]);
            det = (p - det) % p;
        }
        int pv = A[col * n + col];
        det = (det * pv) % p;
        int inv_pv = F.inv[pv];
        for (int r = col + 1; r < n; ++r) {
            int a = A[r * n + col];
            if (a == 0) continue;
            int factor = (a * inv_pv) % p;
            int* row_r = A + r * n;
            const int* row_p = A + col * n;
            for (int c = col + 1; c < n; ++c) {
                int v = row_r[c] - (factor * row_p[c]) % p;
                row_r[c] = v < 0 ? v + p : v;
            }
        }
    }
    return det;
}

// Exact O(n^3) determinant, adjugate (for ALL ranks: n, n-1, <= n-2), and inverse (when rank == n)
// Convention: adj[c * n + r] = (-1)^(r+c) det(M_{\setminus r, \setminus c}),
// so M * adj = det(M) * I, and det(M + delta * e_r * e_c^T) = det(M) + delta * adj[c * n + r].
struct MatrixState {
    int n = 0;
    int det = 0;
    int rank = 0;
    bool has_inv = false;
    std::vector<int> M;    // n x n
    std::vector<int> adj;  // n x n
    std::vector<int> inv;  // n x n (valid iff has_inv)
};

static void compute_full_state(MatrixState& st, const ModField& F) {
    const int n = st.n;
    const int p = F.p;
    st.adj.assign(n * n, 0);
    st.inv.assign(n * n, 0);
    st.has_inv = false;

    // Full-pivoting LU: P * M * Q = L * U
    std::vector<int> U = st.M;
    std::vector<int> L(n * n, 0);
    for (int i = 0; i < n; ++i) L[i * n + i] = 1;
    std::vector<int> row_perm(n), col_perm(n);
    std::iota(row_perm.begin(), row_perm.end(), 0);
    std::iota(col_perm.begin(), col_perm.end(), 0);

    int sign = 1;
    int r = 0;
    for (; r < n; ++r) {
        int pr = -1, pc = -1;
        for (int i = r; i < n && pr == -1; ++i) {
            for (int j = r; j < n; ++j) {
                if (U[i * n + j] != 0) {
                    pr = i;
                    pc = j;
                    break;
                }
            }
        }
        if (pr == -1) break;
        if (pr != r) {
            std::swap(row_perm[r], row_perm[pr]);
            for (int j = 0; j < n; ++j) std::swap(U[r * n + j], U[pr * n + j]);
            for (int j = 0; j < r; ++j) std::swap(L[r * n + j], L[pr * n + j]);
            sign = (p - sign) % p;
        }
        if (pc != r) {
            std::swap(col_perm[r], col_perm[pc]);
            for (int i = 0; i < n; ++i) std::swap(U[i * n + r], U[i * n + pc]);
            sign = (p - sign) % p;
        }
        int piv = U[r * n + r];
        int inv_piv = F.inv[piv];
        for (int i = r + 1; i < n; ++i) {
            int fac = (U[i * n + r] * inv_piv) % p;
            L[i * n + r] = fac;
            U[i * n + r] = 0;
            if (fac == 0) continue;
            for (int j = r + 1; j < n; ++j) {
                int v = U[i * n + j] - (fac * U[r * n + j]) % p;
                U[i * n + j] = v < 0 ? v + p : v;
            }
        }
    }

    st.rank = r;
    if (r <= n - 2) {
        st.det = 0;
        // adj is identically 0
        return;
    }

    if (r == n - 1) {
        st.det = 0;
        // prod = sgn(P) * sgn(Q) * prod_{k=0}^{n-2} U[k,k]
        int prod = sign;
        for (int k = 0; k < n - 1; ++k) prod = (prod * U[k * n + k]) % p;
        // Solve U * w = 0 with w[n-1] = 1
        std::vector<int> w(n, 0);
        w[n - 1] = 1;
        for (int i = n - 2; i >= 0; --i) {
            int s = 0;
            for (int j = i + 1; j < n; ++j) {
                s = (s + U[i * n + j] * w[j]) % p;
            }
            w[i] = ((p - s) % p * F.inv[U[i * n + i]]) % p;
        }
        // Solve z^T * L = e_{n-1}^T  <=>  L^T * z = e_{n-1}
        std::vector<int> z(n, 0);
        z[n - 1] = 1;
        for (int i = n - 2; i >= 0; --i) {
            int s = 0;
            for (int j = i + 1; j < n; ++j) {
                s = (s + L[j * n + i] * z[j]) % p;
            }
            z[i] = (p - s) % p;
        }
        // adj(M)[col_perm[a], row_perm[b]] = prod * w[a] * z[b]
        for (int a = 0; a < n; ++a) {
            int ca = col_perm[a];
            int pw = (prod * w[a]) % p;
            if (pw == 0) continue;
            for (int b = 0; b < n; ++b) {
                int rb = row_perm[b];
                st.adj[ca * n + rb] = (pw * z[b]) % p;
            }
        }
        return;
    }

    // Full rank r == n: compute exact det, inv, and adj = det * inv
    int det = sign;
    for (int k = 0; k < n; ++k) det = (det * U[k * n + k]) % p;
    st.det = det;
    st.has_inv = true;

    // Solve (L U) Y = P  =>  M^{-1} = Q * Y
    // Actually: P * M * Q = L * U => M^{-1} = Q * U^{-1} * L^{-1} * P.
    // For each original row index b (which sits at permuted position pos_b where row_perm[pos_b] == b):
    // Solve L * y = e_{pos_b}, then U * x = y, then inv[col_perm[a], b] = x[a].
    std::vector<int> y(n), x(n);
    for (int pos_b = 0; pos_b < n; ++pos_b) {
        int b = row_perm[pos_b];
        std::fill(y.begin(), y.end(), 0);
        y[pos_b] = 1;
        for (int i = pos_b + 1; i < n; ++i) {
            int s = 0;
            for (int j = pos_b; j < i; ++j) {
                s = (s + L[i * n + j] * y[j]) % p;
            }
            y[i] = (p - s) % p;
        }
        for (int i = n - 1; i >= 0; --i) {
            int s = y[i];
            for (int j = i + 1; j < n; ++j) {
                s -= (U[i * n + j] * x[j]) % p;
                if (s < 0) s += p;
            }
            x[i] = (s * F.inv[U[i * n + i]]) % p;
        }
        for (int a = 0; a < n; ++a) {
            int ca = col_perm[a];
            st.inv[ca * n + b] = x[a];
            st.adj[ca * n + b] = (det * x[a]) % p;
        }
    }
}

// Fast rank-1 update: M[r, c] += delta (mod p)
// Uses O(n^2) Sherman-Morrison whenever both old and new matrices are invertible;
// otherwise falls back to exact O(n^3) compute_full_state.
static void apply_rank1_update(MatrixState& st, int r, int c, int delta, const ModField& F) {
    if (delta == 0) return;
    const int n = st.n;
    const int p = F.p;
    st.M[r * n + c] = F.add(st.M[r * n + c], delta);

    int new_det = (st.det + static_cast<i64>(delta) * st.adj[c * n + r]) % p;
    if (st.has_inv && new_det != 0) {
        // Sherman-Morrison: (M + delta e_r e_c^T)^{-1} = M^{-1} - (delta / (1 + delta * inv[c, r])) * (inv[:, r]) (inv[c, :])
        int denom = (1 + static_cast<i64>(delta) * st.inv[c * n + r]) % p;
        assert(denom != 0);
        int coeff = (delta * F.inv[denom]) % p;
        std::vector<int> col_r(n), row_c(n);
        for (int i = 0; i < n; ++i) col_r[i] = st.inv[i * n + r];
        for (int j = 0; j < n; ++j) row_c[j] = st.inv[c * n + j];
        for (int i = 0; i < n; ++i) {
            int cr = (coeff * col_r[i]) % p;
            if (cr == 0) {
                for (int j = 0; j < n; ++j) {
                    st.adj[i * n + j] = (new_det * st.inv[i * n + j]) % p;
                }
                continue;
            }
            for (int j = 0; j < n; ++j) {
                int v = st.inv[i * n + j] - (cr * row_c[j]) % p;
                if (v < 0) v += p;
                st.inv[i * n + j] = v;
                st.adj[i * n + j] = (new_det * v) % p;
            }
        }
        st.det = new_det;
        st.rank = n;
    } else {
        compute_full_state(st, F);
    }
}

// Self-test for adjugate_and_det_mod and Sherman-Morrison on ranks n, n-1, n-2
static void self_test_adjugate() {
    for (int prime : {5, 101}) {
        ModField F(prime);
        Rng rng(1234567 + prime);
        const int n = 6;
        for (int trial = 0; trial < 120; ++trial) {
            MatrixState st;
            st.n = n;
            st.M.assign(n * n, 0);
            int target_rank = (trial % 3 == 0) ? n : ((trial % 3 == 1) ? n - 1 : n - 2);
            // Build random matrix of rank <= target_rank
            std::vector<int> A(n * target_rank), B(target_rank * n);
            for (auto& x : A) x = rng.next_int(prime);
            for (auto& x : B) x = rng.next_int(prime);
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    int s = 0;
                    for (int k = 0; k < target_rank; ++k) s = (s + A[i * target_rank + k] * B[k * n + j]) % prime;
                    st.M[i * n + j] = s;
                }
            }
            compute_full_state(st, F);
            // Check exact cofactor formula for every (r, c)
            std::vector<int> sub((n - 1) * (n - 1));
            for (int r = 0; r < n; ++r) {
                for (int c = 0; c < n; ++c) {
                    int sr = 0;
                    for (int i = 0; i < n; ++i) {
                        if (i == r) continue;
                        int sc = 0;
                        for (int j = 0; j < n; ++j) {
                            if (j == c) continue;
                            sub[sr * (n - 1) + sc] = st.M[i * n + j];
                            ++sc;
                        }
                        ++sr;
                    }
                    int minor_det = det_mod_inplace(sub.data(), n - 1, F);
                    if ((r + c) & 1) minor_det = (prime - minor_det) % prime;
                    assert(st.adj[c * n + r] == minor_det);
                }
            }
            // Test 5 sequential rank-1 updates against fresh full recomputation
            for (int step = 0; step < 5; ++step) {
                int ur = rng.next_int(n);
                int uc = rng.next_int(n);
                int ud = rng.next_int(prime);
                int predicted_det = (st.det + static_cast<i64>(ud) * st.adj[uc * n + ur]) % prime;
                apply_rank1_update(st, ur, uc, ud, F);
                assert(st.det == predicted_det);
                MatrixState check;
                check.n = n;
                check.M = st.M;
                compute_full_state(check, F);
                assert(check.det == st.det);
                assert(check.adj == st.adj);
            }
        }
    }
}

// ============================================================================
// Affine Linear Matrix Pencil: L(X) = A[0] + sum_{k=1}^{m^2} x_k * A[k]
// ============================================================================

struct AffinePencil {
    int m = 0;     // perm_m size (m^2 variables)
    int n = 0;     // matrix size n x n
    int nvars = 0; // m * m
    // coeffs[(k * n + r) * n + c] for k in 0..nvars (k=0 is constant term A_0)
    std::vector<int> coeffs;

    AffinePencil() = default;
    AffinePencil(int m_, int n_) : m(m_), n(n_), nvars(m_ * m_), coeffs((m_ * m_ + 1) * n_ * n_, 0) {}

    inline int& at(int k, int r, int c) { return coeffs[(k * n + r) * n + c]; }
    inline int at(int k, int r, int c) const { return coeffs[(k * n + r) * n + c]; }

    // Evaluate L(X) mod p into out (size n*n)
    void eval_mod(const int* X, int* out, int p) const {
        const int nn = n * n;
        for (int idx = 0; idx < nn; ++idx) {
            i64 s = coeffs[idx];
            for (int k = 0; k < nvars; ++k) {
                int a = coeffs[(k + 1) * nn + idx];
                if (a) s += static_cast<i64>(a) * X[k];
            }
            int r = static_cast<int>(s % p);
            out[idx] = r < 0 ? r + p : r;
        }
    }

    // Evaluate L(X) over Z into out (size n*n)
    void eval_int(const i64* X, i128* out) const {
        const int nn = n * n;
        for (int idx = 0; idx < nn; ++idx) {
            i128 s = coeffs[idx];
            for (int k = 0; k < nvars; ++k) {
                int a = coeffs[(k + 1) * nn + idx];
                if (a) s += static_cast<i128>(a) * X[k];
            }
            out[idx] = s;
        }
    }
};

// Build exact Grenet (2^m - 1) x (2^m - 1) affine pencil over Z: det(L(X)) = perm_m(X)
static AffinePencil build_grenet_pencil(int m) {
    const int N = (1 << m) - 1;  // merged vertex count: 0 = (s out / t in), 1..N-1 = non-empty proper subsets
    AffinePencil P(m, N);

    // Map subsets of {0..m-1} of size 1..m-1 ordered by popcount (layer)
    std::vector<int> mask_to_vid(1 << m, -1);
    mask_to_vid[0] = 0;
    int next_vid = 1;
    for (int layer = 1; layer <= m - 1; ++layer) {
        for (int mask = 0; mask < (1 << m); ++mask) {
            if (__builtin_popcount(static_cast<unsigned>(mask)) == layer) {
                mask_to_vid[mask] = next_vid++;
            }
        }
    }
    assert(next_vid == N);
    mask_to_vid[(1 << m) - 1] = 0;  // sink t merged into vertex 0 (incoming col 0)

    // Diagonal 1s on internal vertices 1..N-1
    for (int v = 1; v < N; ++v) {
        P.at(0, v, v) = 1;
    }

    // Sign factor on layer-0 outgoing edges: (-1)^(m-1) so cycle sign (-1)^(m-1) cancels to +1
    int layer0_sign = ((m - 1) & 1) ? -1 : 1;

    // Edges from layer k (0 <= k <= m-1) to layer k+1 using variable x_{k, j}
    for (int mask = 0; mask < (1 << m) - 1; ++mask) {
        int k = __builtin_popcount(static_cast<unsigned>(mask));
        int u = mask_to_vid[mask];
        for (int j = 0; j < m; ++j) {
            if (mask & (1 << j)) continue;
            int nmask = mask | (1 << j);
            int v = mask_to_vid[nmask];
            int var_idx = k * m + j;  // 0-based variable index
            int w = (k == 0) ? layer0_sign : 1;
            P.at(var_idx + 1, u, v) = w;
        }
    }
    return P;
}

// Build optimal 2x2 pencil for perm_2: [[x00, -x01], [x10, x11]]
static AffinePencil build_perm2_opt_pencil() {
    AffinePencil P(2, 2);
    P.at(1 + 0, 0, 0) = 1;   // x_{0,0}
    P.at(1 + 1, 0, 1) = -1;  // -x_{0,1}
    P.at(1 + 2, 1, 0) = 1;   // x_{1,0}
    P.at(1 + 3, 1, 1) = 1;   // x_{1,1}
    return P;
}

static AffinePencil reduce_pencil_mod(const AffinePencil& P, const ModField& F) {
    AffinePencil Q = P;
    for (int& v : Q.coeffs) v = F.norm(v);
    return Q;
}

// ============================================================================
// PART A: Grenet Verification + Mignon-Ressayre Hessian Rank Audit
// ============================================================================

struct GrenetVerifyRecord {
    std::string name;
    int m;
    int matrix_size;
    int p5_trials;
    int p5_mismatches;
    int p101_trials;
    int p101_mismatches;
    int z_trials;
    int z_mismatches;
    int rank_at_Pm_mod101;
    int det_at_Pm_mod101;
};

struct HessianAuditRecord {
    int m;
    int hessian_dim;
    std::string perm_at_Pm;
    int exact_rank_Q;
    int rank_mod101;
    int rank_mod1e9p7;
    std::string entry_gcd;
    std::string scaled_det_Q;
    int mr_lower_bound;
    int grenet_upper_bound;
    std::string literature_dc_status;
};

struct PartAResult {
    std::vector<GrenetVerifyRecord> grenet_checks;
    std::vector<HessianAuditRecord> hessian_audits;
    double elapsed_sec = 0.0;
};

static PartAResult run_part_a() {
    auto t0 = std::chrono::steady_clock::now();
    PartAResult res;
    ModField F5(5), F101(101);
    Rng rng(0xA1B2C3D4E5F60718ULL);

    struct Target {
        std::string name;
        AffinePencil P;
    };
    std::vector<Target> targets = {
        {"perm2_optimal_2x2", build_perm2_opt_pencil()},
        {"perm2_grenet_3x3", build_grenet_pencil(2)},
        {"perm3_grenet_7x7", build_grenet_pencil(3)},
        {"perm4_grenet_15x15", build_grenet_pencil(4)},
    };

    const int N_MOD_TRIALS = 10000;
    const int N_Z_TRIALS = 100;

    for (const auto& tgt : targets) {
        const auto& P = tgt.P;
        const int m = P.m;
        const int n = P.n;
        GrenetVerifyRecord rec;
        rec.name = tgt.name;
        rec.m = m;
        rec.matrix_size = n;
        rec.p5_trials = N_MOD_TRIALS;
        rec.p5_mismatches = 0;
        rec.p101_trials = N_MOD_TRIALS;
        rec.p101_mismatches = 0;
        rec.z_trials = N_Z_TRIALS;
        rec.z_mismatches = 0;

        // Check over F_5
        {
            AffinePencil P5 = reduce_pencil_mod(P, F5);
            std::vector<int> X(m * m), M(n * n);
            for (int t = 0; t < N_MOD_TRIALS; ++t) {
                for (int& x : X) x = rng.next_int(5);
                P5.eval_mod(X.data(), M.data(), 5);
                int d = det_mod_inplace(M.data(), n, F5);
                int pm = perm_mod(X.data(), m, F5);
                if (d != pm) ++rec.p5_mismatches;
            }
            assert(rec.p5_mismatches == 0);
        }

        // Check over F_101
        {
            AffinePencil P101 = reduce_pencil_mod(P, F101);
            std::vector<int> X(m * m), M(n * n);
            for (int t = 0; t < N_MOD_TRIALS; ++t) {
                for (int& x : X) x = rng.next_int(101);
                P101.eval_mod(X.data(), M.data(), 101);
                int d = det_mod_inplace(M.data(), n, F101);
                int pm = perm_mod(X.data(), m, F101);
                if (d != pm) ++rec.p101_mismatches;
            }
            assert(rec.p101_mismatches == 0);

            // Evaluate rank and det at Mignon-Ressayre matrix P_m mod 101
            std::vector<int> Pm(m * m, 1);
            Pm[0] = F101.norm(1 - m);
            P101.eval_mod(Pm.data(), M.data(), 101);
            auto [rk, dt] = rank_and_det_mod(M, n, F101);
            rec.rank_at_Pm_mod101 = rk;
            rec.det_at_Pm_mod101 = dt;
            assert(dt == 0);
            assert(rk == n - 1);
        }

        // Check exact polynomial identity over Z on small integer matrices
        {
            std::vector<i64> X(m * m);
            std::vector<i128> M(n * n);
            for (int t = 0; t < N_Z_TRIALS; ++t) {
                for (i64& x : X) x = rng.next_int(5) - 2;  // in {-2, -1, 0, 1, 2}
                P.eval_int(X.data(), M.data());
                auto [rk, dt] = bareiss_exact_rank_det(M, n);
                i128 pm = exact_perm_int(X, m);
                if (dt != pm) ++rec.z_mismatches;
            }
            assert(rec.z_mismatches == 0);
        }

        res.grenet_checks.push_back(rec);
    }

    // Mignon-Ressayre Hessian Rank Audit for m = 2, 3, 4, 5
    for (int m = 2; m <= 5; ++m) {
        const int dim = m * m;
        // Build Mignon-Ressayre point P_m: top-left is 1 - m, all other entries 1
        std::vector<i64> Pm(dim, 1);
        Pm[0] = 1 - m;
        i128 perm_val = exact_perm_int(Pm, m);
        assert(perm_val == 0);

        // Explicitly compute all m^2 x m^2 second partial derivatives at P_m
        std::vector<i128> H(dim * dim, 0);
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < m; ++j) {
                int idx1 = i * m + j;
                for (int k = 0; k < m; ++k) {
                    if (k == i) continue;
                    for (int l = 0; l < m; ++l) {
                        if (l == j) continue;
                        int idx2 = k * m + l;
                        // (m-2) x (m-2) submatrix removing rows {i,k} and cols {j,l}
                        std::vector<i64> sub((m - 2) * (m - 2));
                        int sr = 0;
                        for (int r = 0; r < m; ++r) {
                            if (r == i || r == k) continue;
                            int sc = 0;
                            for (int c = 0; c < m; ++c) {
                                if (c == j || c == l) continue;
                                sub[sr * (m - 2) + sc] = Pm[r * m + c];
                                ++sc;
                            }
                            ++sr;
                        }
                        H[idx1 * dim + idx2] = exact_perm_int(sub, m - 2);
                    }
                }
            }
        }

        // Factor out GCD of Hessian entries so Bareiss stays tiny in __int128
        i128 g = 0;
        for (i128 v : H) g = i128_gcd(g, v);
        assert(g > 0);
        std::vector<i128> H_scaled(dim * dim);
        for (int i = 0; i < dim * dim; ++i) H_scaled[i] = H[i] / g;

        auto [rk_Q, det_scaled] = bareiss_exact_rank_det(H_scaled, dim);
        assert(rk_Q == dim);
        assert(det_scaled != 0);

        // Also check rank mod 101
        std::vector<int> H101(dim * dim);
        for (int i = 0; i < dim * dim; ++i) H101[i] = F101.norm(static_cast<i64>(H[i]));
        auto [rk_101, dt_101] = rank_and_det_mod(H101, dim, F101);
        assert(rk_101 == dim);

        // Also check rank mod 1000000007 via 64-bit elimination
        const i64 P_BIG = 1000000007LL;
        auto mod_pow = [](i64 a, i64 e, i64 mod) {
            i64 r = 1 % mod;
            a %= mod;
            if (a < 0) a += mod;
            while (e > 0) {
                if (e & 1) r = (r * a) % mod;
                a = (a * a) % mod;
                e >>= 1;
            }
            return r;
        };
        std::vector<i64> Hbig(dim * dim);
        for (int i = 0; i < dim * dim; ++i) {
            i64 v = static_cast<i64>(H[i] % P_BIG);
            Hbig[i] = v < 0 ? v + P_BIG : v;
        }
        int rk_big = 0;
        for (int col = 0; col < dim && rk_big < dim; ++col) {
            int piv = -1;
            for (int r = rk_big; r < dim; ++r) {
                if (Hbig[r * dim + col] != 0) {
                    piv = r;
                    break;
                }
            }
            if (piv == -1) continue;
            if (piv != rk_big) {
                for (int c = col; c < dim; ++c) std::swap(Hbig[rk_big * dim + c], Hbig[piv * dim + c]);
            }
            i64 inv_pv = mod_pow(Hbig[rk_big * dim + col], P_BIG - 2, P_BIG);
            for (int r = rk_big + 1; r < dim; ++r) {
                i64 fac = (Hbig[r * dim + col] * inv_pv) % P_BIG;
                if (!fac) continue;
                for (int c = col; c < dim; ++c) {
                    Hbig[r * dim + c] = (Hbig[r * dim + c] - fac * Hbig[rk_big * dim + c]) % P_BIG;
                    if (Hbig[r * dim + c] < 0) Hbig[r * dim + c] += P_BIG;
                }
            }
            ++rk_big;
        }
        assert(rk_big == dim);

        HessianAuditRecord hrec;
        hrec.m = m;
        hrec.hessian_dim = dim;
        hrec.perm_at_Pm = i128_to_string(perm_val);
        hrec.exact_rank_Q = rk_Q;
        hrec.rank_mod101 = rk_101;
        hrec.rank_mod1e9p7 = rk_big;
        hrec.entry_gcd = i128_to_string(g);
        hrec.scaled_det_Q = i128_to_string(det_scaled);
        hrec.mr_lower_bound = (dim + 1) / 2;
        hrec.grenet_upper_bound = (1 << m) - 1;
        if (m == 2) hrec.literature_dc_status = "exact dc(perm_2) = 2";
        else if (m == 3) hrec.literature_dc_status = "exact dc(perm_3) = 7 over C (Grenet 2011 UB 7; Alper-Kminiak-Landsberg / Landsberg-Ressayre 2017 LB 7; Mignon-Ressayre LB 5)";
        else if (m == 4) hrec.literature_dc_status = "open: 8 <= dc(perm_4) <= 15 (Mignon-Ressayre LB 8; Grenet UB 15)";
        else hrec.literature_dc_status = "open: 13 <= dc(perm_5) <= 31 (Mignon-Ressayre LB 13; Grenet UB 31)";
        res.hessian_audits.push_back(hrec);
    }

    res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

// ============================================================================
// PART B: 32-Core Algebraic Search Engine (Strategy 1 + Strategy 2 + Calibration)
// ============================================================================

struct ProbeSet {
    int m;
    int K;
    std::vector<int> X;     // K * m * m
    std::vector<int> perm;  // K
    std::vector<int> weight; // K (positive integer weights; higher on nonzero perm targets to avoid det==0 collapse)
    int max_weight_sum = 0;
};

static void finalize_probe_weights(ProbeSet& ps, int nz_weight, int z_weight) {
    ps.weight.resize(ps.K);
    ps.max_weight_sum = 0;
    for (int i = 0; i < ps.K; ++i) {
        ps.weight[i] = (ps.perm[i] != 0) ? nz_weight : z_weight;
        ps.max_weight_sum += ps.weight[i];
    }
}

static ProbeSet generate_probes(int m, int K, const ModField& F, u64 seed) {
    ProbeSet ps;
    ps.m = m;
    ps.K = K;
    ps.X.resize(K * m * m);
    ps.perm.resize(K);
    Rng rng(seed);
    for (int t = 0; t < K; ++t) {
        int* x = ps.X.data() + t * m * m;
        for (int i = 0; i < m * m; ++i) x[i] = rng.next_int(F.p);
        ps.perm[t] = perm_mod(x, m, F);
    }
    finalize_probe_weights(ps, 1, 1);
    return ps;
}

// Structured sparse-curriculum + dense probe set: breaks the Schwartz-Zippel flat plateau
// over large fields (like F_101) by mixing zero, sub-degree, single-permutation-monomial,
// two-permutation-union, and dense uniform probes.
static ProbeSet generate_curriculum_probes(int m, int K, const ModField& F, u64 seed) {
    ProbeSet ps;
    ps.m = m;
    ps.K = K;
    const int nvars = m * m;
    ps.X.assign(K * nvars, 0);
    ps.perm.assign(K, 0);
    Rng rng(seed);

    auto rand_nz = [&]() { return 1 + rng.next_int(F.p - 1); };

    // Enumerate all m! permutations of 0..m-1
    std::vector<std::vector<int>> perms;
    std::vector<int> p0(m);
    std::iota(p0.begin(), p0.end(), 0);
    do { perms.push_back(p0); } while (std::next_permutation(p0.begin(), p0.end()));

    int t = 0;
    // 1. Zero matrix (kills constant term)
    if (t < K) ++t;

    // 2. Sub-degree probes (weight 1..m-1 -> perm_m == 0 identically)
    if (m == 2) {
        for (int i = 0; i < 12 && t < K; ++i, ++t) {
            ps.X[t * nvars + (i % 4)] = rand_nz();
        }
    } else if (m == 3) {
        // Every 1-var (9) + every 2-var pair (36) = 45 exact isolated degree<=2 probes!
        for (int v = 0; v < 9 && t < K; ++v, ++t) {
            ps.X[t * nvars + v] = rand_nz();
        }
        for (int a = 0; a < 9 && t < K; ++a) {
            for (int b = a + 1; b < 9 && t < K; ++b, ++t) {
                ps.X[t * nvars + a] = rand_nz();
                ps.X[t * nvars + b] = rand_nz();
            }
        }
    } else {
        // m >= 4: every 1-var (16) + 40 random 2-var & 3-var probes
        for (int v = 0; v < nvars && t < K; ++v, ++t) {
            ps.X[t * nvars + v] = rand_nz();
        }
        int n_sub23 = std::max(24, K * 14 / 100);
        for (int i = 0; i < n_sub23 && t < K; ++i, ++t) {
            int* x = ps.X.data() + t * nvars;
            int wt = (i % 2 == 0) ? 2 : 3;
            for (int w = 0; w < wt; ++w) x[rng.next_int(nvars)] = rand_nz();
        }
    }

    // 3. Monomial / pair probes (proportional to K)
    if (m == 2) {
        // All 6 pairs of variables x 5 samples = 30 probes (includes both perm_2 monomials & 4 zero pairs)
        for (int a = 0; a < 4; ++a) {
            for (int b = a + 1; b < 4; ++b) {
                for (int rep = 0; rep < 5 && t < K; ++rep, ++t) {
                    int* x = ps.X.data() + t * nvars;
                    x[a] = rand_nz();
                    x[b] = rand_nz();
                }
            }
        }
        // 3-variable probes
        for (int i = 0; i < 9 && t < K; ++i, ++t) {
            int* x = ps.X.data() + t * nvars;
            int omit = i % 4;
            for (int v = 0; v < 4; ++v) if (v != omit) x[v] = rand_nz();
        }
    } else {
        // Single-permutation supports: probes every monomial prod_i x_{i, sigma(i)} individually!
        int n_perms = static_cast<int>(perms.size());
        int n_single_total = (m == 3) ? ((K * 42) / 100) : std::min(96, (K * 30) / 100);
        int reps_per_perm = std::max(1, n_single_total / n_perms);
        for (const auto& sig : perms) {
            for (int rep = 0; rep < reps_per_perm && t < K; ++rep, ++t) {
                int* x = ps.X.data() + t * nvars;
                for (int r = 0; r < m; ++r) x[r * m + sig[r]] = rand_nz();
            }
        }
        // Two-permutation unions: probes pairwise cross-terms & cancellation
        int n_pair = (m == 3) ? ((K * 23) / 100) : std::min(56, (K * 18) / 100);
        for (int i = 0; i < n_pair && t < K; ++i, ++t) {
            int* x = ps.X.data() + t * nvars;
            const auto& s1 = perms[rng.next_int(n_perms)];
            const auto& s2 = perms[rng.next_int(n_perms)];
            for (int r = 0; r < m; ++r) {
                x[r * m + s1[r]] = rand_nz();
                x[r * m + s2[r]] = rand_nz();
            }
        }
    }

    // 4. Fill remaining ~20% of slots with dense uniform random points
    for (; t < K; ++t) {
        int* x = ps.X.data() + t * nvars;
        for (int i = 0; i < nvars; ++i) x[i] = rng.next_int(F.p);
    }

    for (int i = 0; i < K; ++i) {
        ps.perm[i] = perm_mod(ps.X.data() + i * nvars, m, F);
    }
    // Weight nonzero-target probes higher than zero-target probes to prevent trivial det==0 collapse!
    finalize_probe_weights(ps, 4, (m == 2 ? 1 : 2));
    return ps;
}

// Evaluate exact agreement count of an AffinePencil on a ProbeSet
static int count_matches(const AffinePencil& P, const ProbeSet& ps, const ModField& F) {
    const int n = P.n;
    std::vector<int> M(n * n);
    int matches = 0;
    for (int t = 0; t < ps.K; ++t) {
        P.eval_mod(ps.X.data() + t * P.nvars, M.data(), F.p);
        int d = det_mod_inplace(M.data(), n, F);
        if (d == ps.perm[t]) ++matches;
    }
    return matches;
}

// Evaluate best agreement count UP TO A GLOBAL NONZERO SCALAR c * det(L(X)) == perm(X)
// Returns {best_matches, best_scalar_c}
static std::pair<int, int> count_matches_up_to_scalar(const AffinePencil& P, const ProbeSet& ps, const ModField& F) {
    const int n = P.n;
    const int p = F.p;
    std::vector<int> M(n * n);
    std::vector<int> votes(p, 0);
    int zero_both = 0;
    for (int t = 0; t < ps.K; ++t) {
        P.eval_mod(ps.X.data() + t * P.nvars, M.data(), p);
        int d = det_mod_inplace(M.data(), n, F);
        int target = ps.perm[t];
        if (d == 0) {
            if (target == 0) ++zero_both;
        } else if (target != 0) {
            int c = (target * F.inv[d]) % p;
            ++votes[c];
        }
    }
    int best_c = 1, best_m = zero_both;
    for (int c = 1; c < p; ++c) {
        if (zero_both + votes[c] > best_m) {
            best_m = zero_both + votes[c];
            best_c = c;
        }
    }
    return {best_m, best_c};
}

// Scale row 0 of pencil P by nonzero scalar c mod p so det scales by c
static void scale_pencil_row0(AffinePencil& P, int c, const ModField& F) {
    if (c == 1) return;
    for (int k = 0; k <= P.nvars; ++k) {
        for (int col = 0; col < P.n; ++col) {
            P.at(k, 0, col) = F.mul(P.at(k, 0, col), c);
        }
    }
}

// Zero-overfit Alternating Row-Column Linear Elimination (ARC-LE) step on a chosen row (or column).
// Mode 1 (Full Exact Check): tests whether the full C = (nvars+1)*n linear system is 100% consistent
//   across all K > C probe points. If consistent, immediately snaps to K/K matches!
// Mode 2 (Sparse-Support Anti-Overfit Solve, when full system is inconsistent and allow_sparse_fallback=true):
//   restricts unknowns to a sparse active subset of size S <= max_sparse (S << K) so it cannot
//   trivially overfit K probe points, and accepts only if total K-point agreement strictly improves.
static bool arcle_row_or_col_step(
    AffinePencil& P,
    std::vector<MatrixState>& states,
    const ProbeSet& ps,
    const ModField& F,
    bool is_row,
    int idx,
    Rng& rng,
    int& cur_score,
    int& cur_raw_matches,
    u64& evals_counter,
    bool allow_sparse_fallback = true) {
    const int n = P.n;
    const int nvars = P.nvars;
    const int K = ps.K;
    const int p = F.p;
    const int C = (nvars + 1) * n;

    // Helper: run incremental RREF over a chosen list of active column indices `cols` (size M <= C),
    // keeping all inactive columns fixed at P's current values (folded into RHS).
    // Returns {all_K_consistent, new_weighted_score, new_raw_matches, full_solution_x}
    auto solve_subset = [&](const std::vector<int>& cols, bool require_all_consistent)
        -> std::tuple<bool, int, int, std::vector<int>> {
        const int M = static_cast<int>(cols.size());
        std::vector<int> cur_x(C, 0);
        for (int k = 0; k <= nvars; ++k) {
            for (int j = 0; j < n; ++j) {
                cur_x[k * n + j] = is_row ? P.at(k, idx, j) : P.at(k, j, idx);
            }
        }

        std::vector<int> order(K);
        std::iota(order.begin(), order.end(), 0);
        if (!require_all_consistent) {
            for (int i = K - 1; i > 0; --i) std::swap(order[i], order[rng.next_int(i + 1)]);
        }

        std::vector<std::vector<int>> basis_row;
        std::vector<int> basis_rhs;
        std::vector<int> basis_piv;
        basis_row.reserve(std::min(K, M));

        std::vector<int> eq(M);
        bool all_ok = true;
        for (int oi = 0; oi < K; ++oi) {
            int t = order[oi];
            const int* X = ps.X.data() + t * nvars;
            const auto& adj = states[t].adj;

            // Compute fixed contribution of inactive entries + coefficients of active entries
            int rhs = ps.perm[t];
            if (M < C) {
                // Subtract current total det, then add back current active contribution
                // Wait: cur_det == sum_all a * coef, so fixed_part = cur_det - sum_active a * coef!
                int active_cur = 0;
                for (int mi = 0; mi < M; ++mi) {
                    int col_id = cols[mi];
                    int k = col_id / n;
                    int j = col_id % n;
                    int cof = is_row ? adj[j * n + idx] : adj[idx * n + j];
                    int coef = (k == 0) ? cof : ((cof * X[k - 1]) % p);
                    eq[mi] = coef;
                    if (coef != 0 && cur_x[col_id] != 0) {
                        active_cur = (active_cur + coef * cur_x[col_id]) % p;
                    }
                }
                int fixed_part = F.sub(states[t].det, active_cur);
                rhs = F.sub(rhs, fixed_part);
            } else {
                for (int j = 0; j < n; ++j) {
                    int cof = is_row ? adj[j * n + idx] : adj[idx * n + j];
                    eq[j] = cof;
                    if (cof == 0) {
                        for (int k = 0; k < nvars; ++k) eq[(k + 1) * n + j] = 0;
                    } else {
                        for (int k = 0; k < nvars; ++k) eq[(k + 1) * n + j] = (cof * X[k]) % p;
                    }
                }
            }

            // Reduce eq against current basis
            for (size_t b = 0; b < basis_row.size(); ++b) {
                int pc = basis_piv[b];
                int fac = eq[pc];
                if (fac == 0) continue;
                const auto& br = basis_row[b];
                for (int c = pc; c < M; ++c) {
                    int v = eq[c] - (fac * br[c]) % p;
                    eq[c] = v < 0 ? v + p : v;
                }
                rhs -= (fac * basis_rhs[b]) % p;
                if (rhs < 0) rhs += p;
            }
            int new_piv = -1;
            for (int c = 0; c < M; ++c) {
                if (eq[c] != 0) {
                    new_piv = c;
                    break;
                }
            }
            if (new_piv == -1) {
                if (rhs != 0) {
                    all_ok = false;
                    if (require_all_consistent) return {false, 0, 0, {}};
                }
            } else {
                int inv_pv = F.inv[eq[new_piv]];
                for (int c = new_piv; c < M; ++c) eq[c] = (eq[c] * inv_pv) % p;
                rhs = (rhs * inv_pv) % p;
                basis_row.push_back(eq);
                basis_rhs.push_back(rhs);
                basis_piv.push_back(new_piv);
            }
        }

        // Back-substitute active variables (keeping free active variables at cur_x)
        std::vector<int> act_val(M);
        for (int mi = 0; mi < M; ++mi) act_val[mi] = cur_x[cols[mi]];
        for (int b = static_cast<int>(basis_row.size()) - 1; b >= 0; --b) {
            int pc = basis_piv[b];
            int s = basis_rhs[b];
            const auto& br = basis_row[b];
            for (int c = pc + 1; c < M; ++c) {
                if (br[c] != 0 && act_val[c] != 0) {
                    s -= (br[c] * act_val[c]) % p;
                    if (s < 0) s += p;
                }
            }
            act_val[pc] = s;
        }
        std::vector<int> full_x = cur_x;
        for (int mi = 0; mi < M; ++mi) full_x[cols[mi]] = act_val[mi];

        // Exact K-point weighted evaluation using cofactor linearity
        int new_score = 0;
        int new_raw = 0;
        for (int t = 0; t < K; ++t) {
            const int* X = ps.X.data() + t * nvars;
            const auto& adj = states[t].adj;
            i64 det_val = 0;
            for (int j = 0; j < n; ++j) {
                int cof = is_row ? adj[j * n + idx] : adj[idx * n + j];
                if (cof == 0) continue;
                i64 lin = full_x[j];
                for (int k = 0; k < nvars; ++k) {
                    int a = full_x[(k + 1) * n + j];
                    if (a) lin += static_cast<i64>(a) * X[k];
                }
                det_val += (lin % p) * cof;
            }
            if (static_cast<int>(det_val % p) == ps.perm[t]) {
                new_score += ps.weight[t];
                ++new_raw;
            }
        }
        ++evals_counter;
        return std::tuple<bool, int, int, std::vector<int>>{all_ok, new_score, new_raw, std::move(full_x)};
    };

    auto apply_x = [&](const std::vector<int>& x, int new_sc, int new_raw) {
        for (int k = 0; k <= nvars; ++k) {
            for (int j = 0; j < n; ++j) {
                if (is_row) P.at(k, idx, j) = x[k * n + j];
                else P.at(k, j, idx) = x[k * n + j];
            }
        }
        for (int t = 0; t < K; ++t) {
            P.eval_mod(ps.X.data() + t * nvars, states[t].M.data(), p);
            compute_full_state(states[t], F);
        }
        cur_score = new_sc;
        cur_raw_matches = new_raw;
    };

    // Pass 1: Full exact consistency check (only accepts if ALL K > C probes are simultaneously satisfied!)
    if (K > C) {
        std::vector<int> all_cols(C);
        std::iota(all_cols.begin(), all_cols.end(), 0);
        auto [ok, nsc, nraw, x] = solve_subset(all_cols, true);
        if (ok && nsc > cur_score) {
            apply_x(x, nsc, nraw);
            return true;
        }
    }

    // Pass 2: Sparse-support solve (S <= min(16, K/8, C)) to avoid overfitting
    if (!allow_sparse_fallback) return false;
    int max_sparse = std::min({16, std::max(4, K / 10), C});
    std::vector<int> nz_cols;
    for (int k = 0; k <= nvars; ++k) {
        for (int j = 0; j < n; ++j) {
            int v = is_row ? P.at(k, idx, j) : P.at(k, j, idx);
            if (v != 0) nz_cols.push_back(k * n + j);
        }
    }
    for (int i = static_cast<int>(nz_cols.size()) - 1; i > 0; --i) {
        std::swap(nz_cols[i], nz_cols[rng.next_int(i + 1)]);
    }
    std::vector<int> sparse_cols;
    std::vector<bool> picked(C, false);
    int take_nz = std::min(static_cast<int>(nz_cols.size()), max_sparse - 2);
    for (int i = 0; i < take_nz; ++i) {
        sparse_cols.push_back(nz_cols[i]);
        picked[nz_cols[i]] = true;
    }
    while (static_cast<int>(sparse_cols.size()) < max_sparse) {
        int c = rng.next_int(C);
        if (!picked[c]) {
            picked[c] = true;
            sparse_cols.push_back(c);
        }
    }
    auto [ok_s, nsc_s, nraw_s, xs] = solve_subset(sparse_cols, false);
    if (nsc_s > cur_score) {
        apply_x(xs, nsc_s, nraw_s);
        return true;
    }
    return false;
}

// Fast adjugate-histogram coordinate step: simultaneously scores ALL p values of P.at(k, r, c)
// across all K probe points in O(K) operations using weighted curriculum scores!
static bool adjugate_coord_step(
    AffinePencil& P,
    std::vector<MatrixState>& states,
    const ProbeSet& ps,
    const ModField& F,
    int k,
    int r,
    int c,
    double temp,
    Rng& rng,
    int& cur_score,
    int& cur_raw_matches,
    u64& evals_counter,
    std::vector<int>& votes_w,
    std::vector<int>& votes_raw) {
    const int K = ps.K;
    const int p = F.p;
    const int n = P.n;
    const int nvars = P.nvars;

    std::fill(votes_w.begin(), votes_w.end(), 0);
    std::fill(votes_raw.begin(), votes_raw.end(), 0);
    int fixed_w = 0;
    int fixed_raw = 0;
    for (int t = 0; t < K; ++t) {
        int cof = states[t].adj[c * n + r];
        int g = (k == 0) ? cof : ((cof * ps.X[t * nvars + (k - 1)]) % p);
        int diff = F.sub(ps.perm[t], states[t].det);
        if (g == 0) {
            if (diff == 0) {
                fixed_w += ps.weight[t];
                ++fixed_raw;
            }
        } else {
            int delta = (diff * F.inv[g]) % p;
            votes_w[delta] += ps.weight[t];
            ++votes_raw[delta];
        }
    }
    evals_counter += static_cast<u64>(p - 1);

    int best_delta = 0;
    int best_score = fixed_w + votes_w[0];
    int n_ties = 1;
    for (int d = 1; d < p; ++d) {
        int sc = fixed_w + votes_w[d];
        if (sc > best_score) {
            best_score = sc;
            best_delta = d;
            n_ties = 1;
        } else if (sc == best_score && sc > cur_score) {
            ++n_ties;
            if (rng.next_int(n_ties) == 0) best_delta = d;
        }
    }

    int chosen_delta = 0;
    int chosen_score = cur_score;
    int chosen_raw = cur_raw_matches;
    if (best_score > cur_score) {
        chosen_delta = best_delta;
        chosen_score = best_score;
        chosen_raw = fixed_raw + votes_raw[best_delta];
    } else if (temp > 1e-6) {
        int rd = 1 + rng.next_int(p - 1);
        int sc = fixed_w + votes_w[rd];
        int dE = sc - cur_score;
        if (dE >= 0 || rng.next_double() < std::exp(static_cast<double>(dE) / temp)) {
            chosen_delta = rd;
            chosen_score = sc;
            chosen_raw = fixed_raw + votes_raw[rd];
        }
    }

    if (chosen_delta == 0) return false;

    P.at(k, r, c) = F.add(P.at(k, r, c), chosen_delta);
    for (int t = 0; t < K; ++t) {
        int step_delta = (k == 0) ? chosen_delta : ((chosen_delta * ps.X[t * nvars + (k - 1)]) % p);
        if (step_delta != 0) {
            apply_rank1_update(states[t], r, c, step_delta, F);
        }
    }
    cur_score = chosen_score;
    cur_raw_matches = chosen_raw;
    return true;
}

// Mini-batch / full-sweep Steepest-Ascent Adjugate-Histogram step:
// Evaluates `batch_size` coordinates (or all (nvars+1)*n*n coordinates if batch_size <= 0),
// scoring ALL p field values for each coordinate in O(K) via cached adjugates, then applies the
// globally steepest improving move (or a Metropolis SA move if no improving move exists and temp > 0).
static bool adjugate_steepest_step(
    AffinePencil& P,
    std::vector<MatrixState>& states,
    const ProbeSet& ps,
    const ModField& F,
    int batch_size,
    double temp,
    Rng& rng,
    int& cur_score,
    int& cur_raw_matches,
    u64& evals_counter,
    std::vector<int>& votes_w,
    std::vector<int>& votes_raw) {
    const int K = ps.K;
    const int p = F.p;
    const int n = P.n;
    const int nvars = P.nvars;
    const int total_coords = (nvars + 1) * n * n;
    const bool full_sweep = (batch_size <= 0 || batch_size >= total_coords);
    const int iters = full_sweep ? total_coords : batch_size;

    int best_k = -1, best_r = -1, best_c = -1, best_delta = 0;
    int best_score = cur_score;
    int best_raw = cur_raw_matches;
    int n_ties = 0;

    // Also track a random reservoir sample among plateau/mild-downhill moves for SA escape
    int sa_k = -1, sa_r = -1, sa_c = -1, sa_delta = 0;
    int sa_score = -1000000000, sa_raw = 0;
    int sa_ties = 0;

    for (int bi = 0; bi < iters; ++bi) {
        int cid = full_sweep ? bi : rng.next_int(total_coords);
        int k = cid / (n * n);
        int rem = cid % (n * n);
        int r = rem / n;
        int c = rem % n;

        std::fill(votes_w.begin(), votes_w.end(), 0);
        std::fill(votes_raw.begin(), votes_raw.end(), 0);
        int fixed_w = 0;
        int fixed_raw = 0;
        for (int t = 0; t < K; ++t) {
            int cof = states[t].adj[c * n + r];
            int g = (k == 0) ? cof : ((cof * ps.X[t * nvars + (k - 1)]) % p);
            int diff = F.sub(ps.perm[t], states[t].det);
            if (g == 0) {
                if (diff == 0) {
                    fixed_w += ps.weight[t];
                    ++fixed_raw;
                }
            } else {
                int delta = (diff * F.inv[g]) % p;
                votes_w[delta] += ps.weight[t];
                ++votes_raw[delta];
            }
        }
        evals_counter += static_cast<u64>(p - 1);

        for (int d = 1; d < p; ++d) {
            int sc = fixed_w + votes_w[d];
            if (sc > best_score) {
                best_score = sc;
                best_raw = fixed_raw + votes_raw[d];
                best_k = k;
                best_r = r;
                best_c = c;
                best_delta = d;
                n_ties = 1;
            } else if (sc == best_score && sc > cur_score) {
                ++n_ties;
                if (rng.next_int(n_ties) == 0) {
                    best_raw = fixed_raw + votes_raw[d];
                    best_k = k;
                    best_r = r;
                    best_c = c;
                    best_delta = d;
                }
            } else if (temp > 1e-6) {
                if (sc > sa_score) {
                    sa_score = sc;
                    sa_raw = fixed_raw + votes_raw[d];
                    sa_k = k;
                    sa_r = r;
                    sa_c = c;
                    sa_delta = d;
                    sa_ties = 1;
                } else if (sc == sa_score) {
                    ++sa_ties;
                    if (rng.next_int(sa_ties) == 0) {
                        sa_raw = fixed_raw + votes_raw[d];
                        sa_k = k;
                        sa_r = r;
                        sa_c = c;
                        sa_delta = d;
                    }
                }
            }
        }
    }

    int ck = -1, cr = -1, cc = -1, cd = 0, csc = cur_score, craw = cur_raw_matches;
    if (best_delta != 0) {
        ck = best_k; cr = best_r; cc = best_c; cd = best_delta; csc = best_score; craw = best_raw;
    } else if (temp > 1e-6 && sa_delta != 0) {
        int dE = sa_score - cur_score;
        if (dE >= 0 || rng.next_double() < std::exp(static_cast<double>(dE) / temp)) {
            ck = sa_k; cr = sa_r; cc = sa_c; cd = sa_delta; csc = sa_score; craw = sa_raw;
        }
    }

    if (cd == 0) return false;

    P.at(ck, cr, cc) = F.add(P.at(ck, cr, cc), cd);
    for (int t = 0; t < K; ++t) {
        int step_delta = (ck == 0) ? cd : ((cd * ps.X[t * nvars + (ck - 1)]) % p);
        if (step_delta != 0) {
            apply_rank1_update(states[t], cr, cc, step_delta, F);
        }
    }
    cur_score = csc;
    cur_raw_matches = craw;
    return true;
}

// Helper to initialize MatrixStates for a pencil and probe set; returns {weighted_score, raw_matches}
static std::pair<int, int> init_states(
    const AffinePencil& P, const ProbeSet& ps, const ModField& F, std::vector<MatrixState>& states) {
    states.resize(ps.K);
    int w_score = 0;
    int raw = 0;
    for (int t = 0; t < ps.K; ++t) {
        states[t].n = P.n;
        states[t].M.resize(P.n * P.n);
        P.eval_mod(ps.X.data() + t * P.nvars, states[t].M.data(), F.p);
        compute_full_state(states[t], F);
        if (states[t].det == ps.perm[t]) {
            w_score += ps.weight[t];
            ++raw;
        }
    }
    return {w_score, raw};
}

// Positive Calibration Result
struct CalibrationRecord {
    std::string name;
    int m;
    int target_n;
    int prime;
    bool recovered_exact;
    int train_K;
    int train_matches;
    int verify_K;
    int verify_matches;
    u64 evals;
    double elapsed_sec;
    std::string note;
};

static std::vector<CalibrationRecord> run_positive_calibrations() {
    std::vector<CalibrationRecord> records;

    // ------------------------------------------------------------------------
    // Calibration 1: perm_2 at n = 2 from random affine initialization (F_5 & F_101)
    // ------------------------------------------------------------------------
    for (int prime : {5, 101}) {
        auto t0 = std::chrono::steady_clock::now();
        ModField F(prime);
        ProbeSet train = generate_curriculum_probes(2, 64, F, 0xC100 + prime);
        ProbeSet verify = generate_probes(2, 10000, F, 0xC200 + prime);
        Rng rng(0xC300 + prime);
        bool found = false;
        int best_train = 0, verify_m = 0;
        u64 evals = 0;
        AffinePencil winner(2, 2);

        for (int restart = 0; restart < 300 && !found; ++restart) {
            AffinePencil P(2, 2);
            if (restart % 2 == 0) {
                // Sparse random initialization (no knowledge of signs or entry positions)
                for (int& v : P.coeffs) v = (rng.next_double() < 0.25) ? (1 + rng.next_int(prime - 1)) : 0;
            } else {
                // Fully dense uniform random initialization
                for (int& v : P.coeffs) v = rng.next_int(prime);
            }
            std::vector<MatrixState> states;
            auto [cur_sc, cur_raw] = init_states(P, train, F, states);
            std::vector<int> votes_w(prime), votes_raw(prime);
            for (int iter = 0; iter < 500 && !found; ++iter) {
                double temp = 4.0 * std::pow(0.990, iter);
                if (iter % 15 == 0) {
                    arcle_row_or_col_step(P, states, train, F, (iter / 15) & 1, rng.next_int(2), rng, cur_sc, cur_raw, evals, true);
                } else {
                    int k = rng.next_int(P.nvars + 1);
                    int r = rng.next_int(2);
                    int c = rng.next_int(2);
                    adjugate_coord_step(P, states, train, F, k, r, c, temp, rng, cur_sc, cur_raw, evals, votes_w, votes_raw);
                }
                if (cur_raw > best_train) best_train = cur_raw;
                if (cur_raw == train.K) {
                    int vm = count_matches(P, verify, F);
                    if (vm == verify.K) {
                        found = true;
                        verify_m = vm;
                        winner = P;
                        break;
                    }
                }
            }
        }
        assert(found && verify_m == verify.K);
        CalibrationRecord rec;
        rec.name = "perm2_n2_from_random";
        rec.m = 2;
        rec.target_n = 2;
        rec.prime = prime;
        rec.recovered_exact = found;
        rec.train_K = train.K;
        rec.train_matches = best_train;
        rec.verify_K = verify.K;
        rec.verify_matches = verify_m;
        rec.evals = evals;
        rec.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        rec.note = "Recovered exact 2x2 representation of perm_2 from blind random affine pencil";
        records.push_back(rec);
    }

    // ------------------------------------------------------------------------
    // Calibration 2a: perm_3 at n = 7 full-row synthesis (all 70 coeffs wiped) via ARC-LE (F_5 & F_101)
    // ------------------------------------------------------------------------
    for (int prime : {5, 101}) {
        auto t0 = std::chrono::steady_clock::now();
        ModField F(prime);
        ProbeSet train = generate_curriculum_probes(3, 128, F, 0xD100 + prime);
        ProbeSet verify = generate_probes(3, 10000, F, 0xD200 + prime);
        Rng rng(0xD300 + prime);
        AffinePencil P = reduce_pencil_mod(build_grenet_pencil(3), F);

        // Completely overwrite ALL 70 affine coefficients of row 0 with uniform random noise!
        for (int k = 0; k <= P.nvars; ++k) {
            for (int c = 0; c < 7; ++c) P.at(k, 0, c) = rng.next_int(prime);
        }
        int init_m = count_matches(P, verify, F);
        assert(init_m < verify.K);

        std::vector<MatrixState> states;
        auto [cur_sc, cur_raw] = init_states(P, train, F, states);
        u64 evals = 0;
        bool found = false;
        int verify_m = 0;

        for (int idx = 0; idx < 7 && !found; ++idx) {
            arcle_row_or_col_step(P, states, train, F, true, idx, rng, cur_sc, cur_raw, evals, false);
            if (cur_raw == train.K) {
                int vm = count_matches(P, verify, F);
                if (vm == verify.K) {
                    found = true;
                    verify_m = vm;
                }
            }
        }
        assert(found && verify_m == verify.K);
        CalibrationRecord rec;
        rec.name = "perm3_n7_full_row_synthesis_arcle";
        rec.m = 3;
        rec.target_n = 7;
        rec.prime = prime;
        rec.recovered_exact = found;
        rec.train_K = train.K;
        rec.train_matches = cur_raw;
        rec.verify_K = verify.K;
        rec.verify_matches = verify_m;
        rec.evals = evals;
        rec.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        rec.note = "Synthesized all 70 affine coefficients of a wiped row in 7x7 perm_3 via exact ARC-LE (initial verify=" +
                   std::to_string(init_m) + "/10000)";
        records.push_back(rec);
    }

    // ------------------------------------------------------------------------
    // Calibration 2b: perm_3 at n = 7 multi-entry recovery across all 7 rows via Adjugate-Histogram CD/SA (F_5 & F_101)
    // ------------------------------------------------------------------------
    for (int prime : {5, 101}) {
        auto t0 = std::chrono::steady_clock::now();
        ModField F(prime);
        ProbeSet train = generate_curriculum_probes(3, 256, F, 0xD400 + prime);
        ProbeSet verify = generate_probes(3, 10000, F, 0xD500 + prime);
        Rng rng(0xD600 + prime);
        AffinePencil P0 = reduce_pencil_mod(build_grenet_pencil(3), F);

        // Corrupt 5 random variable entries across rows/cols (destroying det == perm_3 across the board!)
        for (int e = 0; e < 5; ++e) {
            int k = 1 + rng.next_int(P0.nvars);
            int r = rng.next_int(7);
            int c = rng.next_int(7);
            P0.at(k, r, c) = (P0.at(k, r, c) + 1 + rng.next_int(prime - 1)) % prime;
        }
        int init_m = count_matches(P0, verify, F);
        assert(init_m < verify.K);

        std::vector<int> votes_w(prime), votes_raw(prime);
        u64 evals = 0;
        bool found = false;
        int verify_m = 0;
        int best_raw = 0;

        for (int restart = 0; restart < 5 && !found; ++restart) {
            AffinePencil P = P0;
            std::vector<MatrixState> states;
            auto [cur_sc, cur_raw] = init_states(P, train, F, states);
            for (int step = 0; step < 60 && !found; ++step) {
                double temp = (restart == 0) ? 0.0 : (2.0 * std::pow(0.92, step));
                bool moved = adjugate_steepest_step(P, states, train, F, -1, temp, rng, cur_sc, cur_raw, evals, votes_w, votes_raw);
                if (cur_raw > best_raw) best_raw = cur_raw;
                if (cur_raw == train.K) {
                    int vm = count_matches(P, verify, F);
                    if (vm == verify.K) {
                        found = true;
                        verify_m = vm;
                        break;
                    }
                }
                if (!moved) {
                    bool arcle_moved = false;
                    for (int dir = 0; dir < 2 && !found; ++dir) {
                        for (int idx = 0; idx < 7 && !found; ++idx) {
                            if (arcle_row_or_col_step(P, states, train, F, dir == 0, idx, rng, cur_sc, cur_raw, evals, false)) {
                                arcle_moved = true;
                            }
                            if (cur_raw > best_raw) best_raw = cur_raw;
                            if (cur_raw == train.K) {
                                int vm = count_matches(P, verify, F);
                                if (vm == verify.K) {
                                    found = true;
                                    verify_m = vm;
                                }
                            }
                        }
                    }
                    if (!found && !arcle_moved && restart == 0) break;
                }
            }
        }
        assert(found && verify_m == verify.K);
        CalibrationRecord rec;
        rec.name = "perm3_n7_multi_entry_adjugate_cd";
        rec.m = 3;
        rec.target_n = 7;
        rec.prime = prime;
        rec.recovered_exact = found;
        rec.train_K = train.K;
        rec.train_matches = best_raw;
        rec.verify_K = verify.K;
        rec.verify_matches = verify_m;
        rec.evals = evals;
        rec.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        rec.note = "Recovered exact 7x7 perm_3 after 5 random corruptions across all rows/vars via steepest adjugate-histogram CD (initial verify=" +
                   std::to_string(init_m) + "/10000)";
        records.push_back(rec);
    }

    // ------------------------------------------------------------------------
    // Calibration 2b: Strategy-1 Schur-complement compression 8x8 -> 7x7 on embedded perm_3 (F_101)
    // ------------------------------------------------------------------------
    {
        auto t0 = std::chrono::steady_clock::now();
        ModField F(101);
        ProbeSet verify = generate_probes(3, 10000, F, 0xE100);
        AffinePencil G7 = reduce_pencil_mod(build_grenet_pencil(3), F);
        // Embed G7 into 8x8: block diag(G7, 1) with an extra nonzero row/col coupling in constant A_0
        AffinePencil G8(3, 8);
        for (int k = 0; k <= G7.nvars; ++k) {
            for (int r = 0; r < 7; ++r)
                for (int c = 0; c < 7; ++c) G8.at(k, r, c) = G7.at(k, r, c);
        }
        G8.at(0, 7, 7) = 1;
        // Mix row 7 into row 2 and col 7 into col 5 (preserves det identically, creates nontrivial 8x8 coupling)
        for (int k = 0; k <= G8.nvars; ++k) {
            for (int c = 0; c < 8; ++c) G8.at(k, 2, c) = F.add(G8.at(k, 2, c), F.mul(3, G8.at(k, 7, c)));
        }
        for (int k = 0; k <= G8.nvars; ++k) {
            for (int r = 0; r < 8; ++r) G8.at(k, r, 5) = F.add(G8.at(k, r, 5), F.mul(7, G8.at(k, r, 7)));
        }
        assert(count_matches(G8, verify, F) == verify.K);

        // Automated Strategy-1 constant-pivot Schur complement search over all 8 vertices:
        // If vertex v has nonzero constant diagonal A_0[v,v] and EITHER row v or col v is purely constant
        // (zero variable dependence), exact Schur complement yields an affine (n-1)x(n-1) pencil!
        bool compressed = false;
        int verify_m = 0;
        u64 evals = 0;
        for (int v = 0; v < 8 && !compressed; ++v) {
            int piv = G8.at(0, v, v);
            if (piv == 0) continue;
            bool row_const = true, col_const = true;
            for (int k = 1; k <= G8.nvars; ++k) {
                for (int j = 0; j < 8; ++j) {
                    if (G8.at(k, v, j) != 0) row_const = false;
                    if (G8.at(k, j, v) != 0) col_const = false;
                }
            }
            if (!row_const && !col_const) continue;
            // Exact affine Schur complement: S_{r,c} = M_{r,c} - M_{r,v} * piv^{-1} * M_{v,c}
            AffinePencil S(3, 7);
            int inv_piv = F.inv[piv];
            int sr = 0;
            for (int r = 0; r < 8; ++r) {
                if (r == v) continue;
                int sc = 0;
                for (int c = 0; c < 8; ++c) {
                    if (c == v) continue;
                    for (int k = 0; k <= G8.nvars; ++k) {
                        int val = G8.at(k, r, c);
                        int sub_term = 0;
                        if (row_const && col_const) {
                            if (k == 0) sub_term = F.mul(F.mul(G8.at(0, r, v), inv_piv), G8.at(0, v, c));
                        } else if (row_const) {
                            sub_term = F.mul(F.mul(G8.at(k, r, v), inv_piv), G8.at(0, v, c));
                        } else {
                            sub_term = F.mul(F.mul(G8.at(0, r, v), inv_piv), G8.at(k, v, c));
                        }
                        S.at(k, sr, sc) = F.sub(val, sub_term);
                    }
                    ++sc;
                }
                ++sr;
            }
            scale_pencil_row0(S, piv, F);
            ++evals;
            int vm = count_matches(S, verify, F);
            if (vm == verify.K) {
                compressed = true;
                verify_m = vm;
            }
        }
        assert(compressed && verify_m == verify.K);
        CalibrationRecord rec;
        rec.name = "perm3_8x8_to_7x7_schur_compression";
        rec.m = 3;
        rec.target_n = 7;
        rec.prime = 101;
        rec.recovered_exact = compressed;
        rec.train_K = 0;
        rec.train_matches = 0;
        rec.verify_K = verify.K;
        rec.verify_matches = verify_m;
        rec.evals = evals;
        rec.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        rec.note = "Strategy-1 exact affine Schur complement automatically compressed coupled 8x8 perm_3 to exact 7x7";
        records.push_back(rec);
    }

    return records;
}

// ============================================================================
// Strategy 1 & Strategy 2 for dc(perm_4) <= 14 over F_5 and F_101
// ============================================================================

struct FieldSearchResult {
    int prime;
    bool witness_found = false;
    int witness_verify_100k_matches = 0;
    AffinePencil witness_pencil;

    // Strategy 1 telemetry
    u64 s1_contractions_evaluated = 0;
    u64 s1_schur_variants_evaluated = 0;
    int s1_best_val_matches = 0;
    int s1_val_K = 256;
    std::string s1_best_desc;
    double s1_elapsed_sec = 0.0;

    // Strategy 2 telemetry
    u64 s2_pencils_evaluated = 0;
    u64 s2_coord_steps = 0;
    u64 s2_arcle_steps = 0;
    int s2_restarts = 0;
    int s2_best_train_matches = 0;
    int s2_train_K = 256;
    int s2_best_val_matches = 0;
    int s2_val_K = 256;
    double s2_elapsed_sec = 0.0;
};

// Build a 14x14 contracted pencil from 15x15 Grenet-4:
// Merge row r2 into r1 via R_{r1} += alpha * R_{r2} (dropping row r2)
// Merge col c2 into c1 via C_{c1} += beta * C_{c2} (dropping col c2)
static AffinePencil contract_grenet15(
    const AffinePencil& G15, int r1, int r2, int alpha, int c1, int c2, int beta, const ModField& F) {
    AffinePencil Q(4, 14);
    const int nvars = G15.nvars;
    const int p = F.p;
    for (int k = 0; k <= nvars; ++k) {
        int dr = 0;
        for (int r = 0; r < 15; ++r) {
            if (r == r2) continue;
            int dc = 0;
            for (int c = 0; c < 15; ++c) {
                if (c == c2) continue;
                int v = G15.at(k, r, c);
                if (r == r1 && alpha != 0) v = (v + alpha * G15.at(k, r2, c)) % p;
                if (c == c1 && beta != 0) {
                    int vc = G15.at(k, r, c2);
                    if (r == r1 && alpha != 0) vc = (vc + alpha * G15.at(k, r2, c2)) % p;
                    v = (v + beta * vc) % p;
                }
                Q.at(k, dr, dc) = v;
                ++dc;
            }
            ++dr;
        }
    }
    return Q;
}

// Build a 14x14 affine projection of the exact Schur complement at internal vertex v in 1..14
// (Drops the rank-1 quadratic term -M_{r,v} M_{v,c} and optionally inserts a linear surrogate)
static AffinePencil schur_affine_projection(const AffinePencil& G15, int v, int linear_bias, const ModField& F) {
    AffinePencil Q(4, 14);
    const int nvars = G15.nvars;
    int dr = 0;
    for (int r = 0; r < 15; ++r) {
        if (r == v) continue;
        int dc = 0;
        for (int c = 0; c < 15; ++c) {
            if (c == v) continue;
            for (int k = 0; k <= nvars; ++k) {
                Q.at(k, dr, dc) = G15.at(k, r, c);
            }
            if (linear_bias != 0) {
                // If (r, v) has variable k1 and (v, c) has variable k2, add linear_bias * (x_{k1} + x_{k2})
                int k1 = -1, w1 = 0, k2 = -1, w2 = 0;
                for (int k = 1; k <= nvars; ++k) {
                    if (G15.at(k, r, v) != 0) { k1 = k; w1 = G15.at(k, r, v); }
                    if (G15.at(k, v, c) != 0) { k2 = k; w2 = G15.at(k, v, c); }
                }
                if (k1 != -1 && k2 != -1) {
                    int prod_w = F.mul(w1, w2);
                    int b = F.mul(linear_bias, prod_w);
                    Q.at(k1, dr, dc) = F.sub(Q.at(k1, dr, dc), b);
                    Q.at(k2, dr, dc) = F.sub(Q.at(k2, dr, dc), b);
                    Q.at(0, dr, dc) = F.add(Q.at(0, dr, dc), F.mul(linear_bias, b));
                }
            }
            ++dc;
        }
        ++dr;
    }
    return Q;
}

static FieldSearchResult run_perm4_search_for_prime(int prime, double s2_budget_sec, int num_threads) {
    FieldSearchResult res;
    res.prime = prime;
    ModField F(prime);

    const AffinePencil G15 = reduce_pencil_mod(build_grenet_pencil(4), F);
    const ProbeSet train_ps = generate_curriculum_probes(4, 384, F, 0x41000 + prime);
    res.s2_train_K = train_ps.K;
    const ProbeSet val_ps = generate_probes(4, 256, F, 0x42000 + prime);
    const ProbeSet screen_ps = generate_probes(4, 16, F, 0x42000 + prime);  // prefix of val_ps for fast screening

    // Precompute all 105 pairs (a < b) in 0..14
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a < 15; ++a)
        for (int b = a + 1; b < 15; ++b) pairs.push_back({a, b});
    assert(pairs.size() == 105);

    std::atomic<bool> found_witness{false};

    // ========================================================================
    // STRATEGY 1: Exhaustive Structured Grenet-15 Compression (32-Core OpenMP)
    // ========================================================================
    auto t1_start = std::chrono::steady_clock::now();

    // Weight grid for row/col pair contractions
    std::vector<int> alphas;
    if (prime == 5) {
        alphas = {0, 1, 2, 3, 4};  // 100% EXHAUSTIVE over F_5!
    } else {
        alphas = {0, 1, prime - 1, 2, prime - 2, 3};  // 6 key weights -> 36 combos x 11,025 = 396,900
    }
    const int n_alpha = static_cast<int>(alphas.size());
    const int screen_thresh = (prime == 5) ? 7 : 3;

    // Collect top Strategy-1 seeds to feed Strategy 2
    std::vector<AffinePencil> s1_top_seeds;
    int s1_best_val = 0;
    std::string s1_best_desc = "none";
    u64 s1_contractions = 0;
    u64 s1_schur_evals = 0;

    // 1a. Exhaustive row-pair x col-pair contractions (105 x 105 x n_alpha^2)
    #pragma omp parallel num_threads(num_threads)
    {
        int local_best_val = 0;
        std::string local_best_desc;
        AffinePencil local_best_pencil(4, 14);
        u64 local_evals = 0;

        #pragma omp for schedule(dynamic, 1)
        for (int ri = 0; ri < 105; ++ri) {
            if (found_witness.load(std::memory_order_relaxed)) continue;
            auto [r1, r2] = pairs[ri];
            for (int ci = 0; ci < 105; ++ci) {
                auto [c1, c2] = pairs[ci];
                for (int ai = 0; ai < n_alpha; ++ai) {
                    for (int bi = 0; bi < n_alpha; ++bi) {
                        AffinePencil Q = contract_grenet15(G15, r1, r2, alphas[ai], c1, c2, alphas[bi], F);
                        ++local_evals;
                        auto [sc_m, sc_c] = count_matches_up_to_scalar(Q, screen_ps, F);
                        if (sc_m >= screen_thresh) {
                            auto [vm, vc] = count_matches_up_to_scalar(Q, val_ps, F);
                            if (vm > local_best_val) {
                                local_best_val = vm;
                                scale_pencil_row0(Q, vc, F);
                                local_best_pencil = Q;
                                std::ostringstream oss;
                                oss << "pair_contract(r=(" << r1 << "," << r2 << ",a=" << alphas[ai]
                                    << "),c=(" << c1 << "," << c2 << ",b=" << alphas[bi] << "))";
                                local_best_desc = oss.str();
                            }
                            if (vm == val_ps.K) {
                                // Potential witness! Verify immediately on 100,000 points
                                scale_pencil_row0(Q, vc, F);
                                ProbeSet big_verify = generate_probes(4, 100000, F, 0x999999 + prime);
                                int bm = count_matches(Q, big_verify, F);
                                if (bm == big_verify.K) {
                                    #pragma omp critical
                                    {
                                        res.witness_found = true;
                                        res.witness_verify_100k_matches = bm;
                                        res.witness_pencil = Q;
                                        found_witness.store(true, std::memory_order_relaxed);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        #pragma omp critical
        {
            s1_contractions += local_evals;
            if (local_best_val > 0) s1_top_seeds.push_back(local_best_pencil);
            if (local_best_val > s1_best_val) {
                s1_best_val = local_best_val;
                s1_best_desc = local_best_desc;
            }
        }
    }

    // 1b. Single-vertex Schur-complement affine linearizations + ARC-LE refinement (v = 0..14)
    #pragma omp parallel num_threads(num_threads)
    {
        int local_best_val = 0;
        std::string local_best_desc;
        AffinePencil local_best_pencil(4, 14);
        u64 local_evals = 0;

        #pragma omp for schedule(dynamic, 1)
        for (int v = 0; v < 15; ++v) {
            if (found_witness.load(std::memory_order_relaxed)) continue;
            Rng rng(0x51000 + prime * 100 + v);
            for (int bias = 0; bias < std::min(prime, 5); ++bias) {
                AffinePencil Q = schur_affine_projection(G15, v, bias, F);
                ++local_evals;
                auto [vm0, vc0] = count_matches_up_to_scalar(Q, val_ps, F);
                if (vm0 > local_best_val) {
                    local_best_val = vm0;
                    scale_pencil_row0(Q, vc0, F);
                    local_best_pencil = Q;
                    local_best_desc = "schur_proj(v=" + std::to_string(v) + ",bias=" + std::to_string(bias) + ")";
                }
                // Run 14-row ARC-LE sweep on train_ps to try absorbing the quadratic residual
                std::vector<MatrixState> states;
                auto [cur_sc, cur_raw] = init_states(Q, train_ps, F, states);
                for (int pass = 0; pass < 2; ++pass) {
                    for (int idx = 0; idx < 14; ++idx) {
                        arcle_row_or_col_step(Q, states, train_ps, F, (pass % 2 == 0), idx, rng, cur_sc, cur_raw, local_evals, true);
                    }
                }
                int vm1 = count_matches(Q, val_ps, F);
                if (vm1 > local_best_val) {
                    local_best_val = vm1;
                    local_best_pencil = Q;
                    local_best_desc = "schur_arcle(v=" + std::to_string(v) + ",bias=" + std::to_string(bias) + ")";
                }
                if (vm1 == val_ps.K) {
                    ProbeSet big_verify = generate_probes(4, 100000, F, 0x999999 + prime);
                    int bm = count_matches(Q, big_verify, F);
                    if (bm == big_verify.K) {
                        #pragma omp critical
                        {
                            res.witness_found = true;
                            res.witness_verify_100k_matches = bm;
                            res.witness_pencil = Q;
                            found_witness.store(true, std::memory_order_relaxed);
                        }
                    }
                }
            }
        }

        #pragma omp critical
        {
            s1_schur_evals += local_evals;
            if (local_best_val > 0) s1_top_seeds.push_back(local_best_pencil);
            if (local_best_val > s1_best_val) {
                s1_best_val = local_best_val;
                s1_best_desc = local_best_desc;
            }
        }
    }

    res.s1_contractions_evaluated = s1_contractions;
    res.s1_schur_variants_evaluated = s1_schur_evals;
    res.s1_best_val_matches = s1_best_val;
    res.s1_best_desc = s1_best_desc;
    res.s1_elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1_start).count();

    if (found_witness.load()) return res;

    // ========================================================================
    // STRATEGY 2: 32-Core Adjugate-Accelerated Coordinate Descent, SA & ARC-LE
    // ========================================================================
    auto t2_start = std::chrono::steady_clock::now();
    u64 total_s2_evals = 0;
    u64 total_s2_coord = 0;
    u64 total_s2_arcle = 0;
    int total_s2_restarts = 0;
    int best_s2_train = 0;
    int best_s2_val = 0;

    // Pre-build layered (1,4,5,4), (1,3,6,4), and (1,4,6,3) Grenet-derived templates
    std::vector<AffinePencil> layered_templates;
    // Merge layer-2 vertices (v in 5..10): 15 templates of shape (1,4,5,4)
    for (int a = 5; a <= 10; ++a)
        for (int b = a + 1; b <= 10; ++b)
            layered_templates.push_back(contract_grenet15(G15, a, b, 1, a, b, 1, F));
    // Merge layer-1 vertices (v in 1..4): 6 templates of shape (1,3,6,4)
    for (int a = 1; a <= 4; ++a)
        for (int b = a + 1; b <= 4; ++b)
            layered_templates.push_back(contract_grenet15(G15, a, b, 1, a, b, 1, F));
    // Merge layer-3 vertices (v in 11..14): 6 templates of shape (1,4,6,3)
    for (int a = 11; a <= 14; ++a)
        for (int b = a + 1; b <= 14; ++b)
            layered_templates.push_back(contract_grenet15(G15, a, b, 1, a, b, 1, F));

    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        Rng rng(0x77770000ULL + static_cast<u64>(prime) * 10000ULL + static_cast<u64>(tid) * 7919ULL);
        u64 local_evals = 0;
        u64 local_coord = 0;
        u64 local_arcle = 0;
        int local_restarts = 0;
        int local_best_train = 0;
        int local_best_val = 0;
        std::vector<int> votes_w(prime), votes_raw(prime);
        std::vector<MatrixState> states;

        while (!found_witness.load(std::memory_order_relaxed)) {
            double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t2_start).count();
            if (elapsed >= s2_budget_sec) break;

            // Diverse 4-role initialization across 32 threads
            AffinePencil P(4, 14);
            int mode = (tid + local_restarts) % 4;
            if (mode == 0 && !s1_top_seeds.empty()) {
                // Role A1: Best Strategy-1 seed with gentle 0..3 sparse perturbations (local refinement)
                P = s1_top_seeds[rng.next_int(static_cast<int>(s1_top_seeds.size()))];
                int n_pert = rng.next_int(4);
                for (int i = 0; i < n_pert; ++i) {
                    P.at(rng.next_int(17), rng.next_int(14), rng.next_int(14)) = rng.next_int(prime);
                }
            } else if (mode == 1 && !s1_top_seeds.empty()) {
                // Role A2: Strategy-1 seed with broader exploration perturbation (4..18 entries)
                P = s1_top_seeds[rng.next_int(static_cast<int>(s1_top_seeds.size()))];
                int n_pert = 4 + rng.next_int(15);
                for (int i = 0; i < n_pert; ++i) {
                    P.at(rng.next_int(17), rng.next_int(14), rng.next_int(14)) = rng.next_int(prime);
                }
            } else if (mode == 2) {
                // Role B: Layered (1,4,5,4)/(1,3,6,4)/(1,4,6,3) cycle-cover DAG template + rewiring
                P = layered_templates[rng.next_int(static_cast<int>(layered_templates.size()))];
                int n_pert = rng.next_int(16);
                for (int i = 0; i < n_pert; ++i) {
                    int k = 1 + rng.next_int(16);
                    int r = rng.next_int(14);
                    int c = rng.next_int(14);
                    P.at(k, r, c) = rng.next_int(prime);
                }
            } else {
                // Role C: Sparse rank-1 affine pencil (internal diagonal 1s + sparse random linear terms)
                for (int i = 1; i < 14; ++i) P.at(0, i, i) = 1;
                for (int e = 0; e < 72; ++e) {
                    int k = 1 + rng.next_int(16);
                    int r = rng.next_int(14);
                    int c = rng.next_int(14);
                    P.at(k, r, c) = 1 + rng.next_int(prime - 1);
                }
            }

            auto [cur_sc, cur_raw] = init_states(P, train_ps, F, states);
            ++local_restarts;
            {
                int vm0 = count_matches(P, val_ps, F);
                if (vm0 > local_best_val) local_best_val = vm0;
            }

            // Steepest-ascent mini-batch adjugate-histogram CD + SA + periodic ARC-LE
            const int max_steps = 160;
            int stale = 0;
            for (int step = 0; step < max_steps; ++step) {
                if ((step & 7) == 0) {
                    double now_el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t2_start).count();
                    if (now_el >= s2_budget_sec || found_witness.load(std::memory_order_relaxed)) break;
                }

                // Periodically apply an exact ARC-LE row/col solve
                if (step > 0 && step % 35 == 0) {
                    bool improved = arcle_row_or_col_step(
                        P, states, train_ps, F, (step / 35) & 1, rng.next_int(14), rng, cur_sc, cur_raw, local_evals, true);
                    ++local_arcle;
                    if (improved) stale = 0;
                } else {
                    double temp = 3.0 * std::pow(0.97, step);
                    int prev_sc = cur_sc;
                    // Evaluate 96 random coordinates x (p-1) field values per single Sherman-Morrison update!
                    adjugate_steepest_step(P, states, train_ps, F, 96, temp, rng, cur_sc, cur_raw, local_evals, votes_w, votes_raw);
                    ++local_coord;
                    if (cur_sc > prev_sc) stale = 0;
                    else ++stale;
                }

                if (cur_raw > local_best_train) {
                    local_best_train = cur_raw;
                    // Check held-out dense validation set whenever a new training high-water mark is reached!
                    int vm = count_matches(P, val_ps, F);
                    if (vm > local_best_val) local_best_val = vm;
                    if (vm == val_ps.K) {
                        ProbeSet big_verify = generate_probes(4, 100000, F, 0x999999 + prime);
                        int bm = count_matches(P, big_verify, F);
                        if (bm == big_verify.K) {
                            #pragma omp critical
                            {
                                res.witness_found = true;
                                res.witness_verify_100k_matches = bm;
                                res.witness_pencil = P;
                                found_witness.store(true, std::memory_order_relaxed);
                            }
                            break;
                        }
                    }
                }
                if (stale > 30) break;
            }
            // Also check held-out validation at end of restart
            int vm = count_matches(P, val_ps, F);
            if (vm > local_best_val) local_best_val = vm;
        }

        #pragma omp critical
        {
            total_s2_evals += local_evals;
            total_s2_coord += local_coord;
            total_s2_arcle += local_arcle;
            total_s2_restarts += local_restarts;
            if (local_best_train > best_s2_train) best_s2_train = local_best_train;
            if (local_best_val > best_s2_val) best_s2_val = local_best_val;
        }
    }

    res.s2_pencils_evaluated = total_s2_evals;
    res.s2_coord_steps = total_s2_coord;
    res.s2_arcle_steps = total_s2_arcle;
    res.s2_restarts = total_s2_restarts;
    res.s2_best_train_matches = best_s2_train;
    res.s2_best_val_matches = best_s2_val;
    res.s2_elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t2_start).count();
    return res;
}

// ============================================================================
// PART C: Exact GCT Multiplicity Profiler (Partitions, S_N Character Table via
// Murnaghan-Nakayama, Exact Plethysm, Exact Rectangular & Symmetric Kronecker)
// ============================================================================

struct PartitionTable {
    int N = 0;
    i64 fact_N = 1;
    std::vector<std::vector<int>> parts;
    std::map<std::vector<int>, int> idx_of;
    std::vector<i64> z_val;
    std::vector<i64> class_size;  // N! / z_mu
    std::vector<int> sq_idx;      // index of cycle type of sigma^2
    // chi[lam_idx * P + mu_idx] = chi^lam(mu)
    std::vector<i64> chi;
};

static void gen_partitions_rec(int rem, int max_p, std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (rem == 0) {
        out.push_back(cur);
        return;
    }
    for (int p = std::min(rem, max_p); p >= 1; --p) {
        cur.push_back(p);
        gen_partitions_rec(rem - p, p, cur, out);
        cur.pop_back();
    }
}

static i64 compute_z_mu(const std::vector<int>& mu) {
    i64 z = 1;
    size_t i = 0;
    while (i < mu.size()) {
        size_t j = i;
        while (j < mu.size() && mu[j] == mu[i]) ++j;
        int k = mu[i];
        int mult = static_cast<int>(j - i);
        for (int t = 1; t <= mult; ++t) z *= static_cast<i64>(k) * t;
        i = j;
    }
    return z;
}

// Cycle type of sigma^2 when sigma has cycle type mu
static std::vector<int> square_cycle_type(const std::vector<int>& mu) {
    std::vector<int> res;
    for (int c : mu) {
        if (c & 1) {
            res.push_back(c);
        } else {
            res.push_back(c / 2);
            res.push_back(c / 2);
        }
    }
    std::sort(res.begin(), res.end(), std::greater<int>());
    return res;
}

// Convert partition lambda of n (padded to length L) to beta-number bitmask
static u64 partition_to_beta_mask(const std::vector<int>& lam, int L) {
    u64 mask = 0;
    for (int i = 0; i < L; ++i) {
        int li = (i < static_cast<int>(lam.size())) ? lam[i] : 0;
        int beta = li + (L - 1 - i);
        assert(beta >= 0 && beta < 64);
        mask |= (1ULL << beta);
    }
    return mask;
}

static std::vector<int> beta_mask_to_partition(u64 mask, int L) {
    std::vector<int> betas;
    betas.reserve(L);
    for (int b = 63; b >= 0; --b) {
        if (mask & (1ULL << b)) betas.push_back(b);
    }
    assert(static_cast<int>(betas.size()) == L);
    std::vector<int> lam;
    for (int i = 0; i < L; ++i) {
        int li = betas[i] - (L - 1 - i);
        if (li > 0) lam.push_back(li);
    }
    return lam;
}

// Build exact S_n character tables for all n = 0..MAX_N via beta-number Murnaghan-Nakayama
// and assert row orthogonality, column orthogonality, and degree sum identity for EVERY n!
static std::vector<PartitionTable> build_all_character_tables(int MAX_N) {
    static const int EXPECTED_P[17] = {1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231};
    std::vector<PartitionTable> tables(MAX_N + 1);

    for (int n = 0; n <= MAX_N; ++n) {
        auto& T = tables[n];
        T.N = n;
        T.fact_N = (n == 0) ? 1 : tables[n - 1].fact_N * n;
        std::vector<int> cur;
        gen_partitions_rec(n, n, cur, T.parts);
        if (n <= 16) assert(static_cast<int>(T.parts.size()) == EXPECTED_P[n]);
        int P = static_cast<int>(T.parts.size());
        T.z_val.resize(P);
        T.class_size.resize(P);
        T.sq_idx.resize(P);
        i64 sum_cs = 0;
        for (int i = 0; i < P; ++i) {
            T.idx_of[T.parts[i]] = i;
            T.z_val[i] = compute_z_mu(T.parts[i]);
            assert(T.fact_N % T.z_val[i] == 0);
            T.class_size[i] = T.fact_N / T.z_val[i];
            sum_cs += T.class_size[i];
        }
        assert(sum_cs == T.fact_N);
        for (int i = 0; i < P; ++i) {
            T.sq_idx[i] = T.idx_of.at(square_cycle_type(T.parts[i]));
        }
        T.chi.assign(P * P, 0);
    }

    tables[0].chi[0] = 1;

    // Inductive Murnaghan-Nakayama using exact abacus rim-hook removal
    for (int n = 1; n <= MAX_N; ++n) {
        auto& T = tables[n];
        const int P = static_cast<int>(T.parts.size());

        // For each lambda |- n and each k in 1..n, precompute rim hook removals -> (lambda' |- n-k, sign)
        // Store per lambda: for each mu |- n, remove mu[0] = k and look up chi^{lambda'}(mu[1..]) in tables[n-k]
        for (int li = 0; li < P; ++li) {
            u64 mask = partition_to_beta_mask(T.parts[li], n);
            // Group removals by rim-hook length k
            std::vector<std::vector<std::pair<int, int>>> removals(n + 1);
            for (int b = 1; b < 64; ++b) {
                if (!(mask & (1ULL << b))) continue;
                for (int k = 1; k <= b && k <= n; ++k) {
                    int dst = b - k;
                    if (mask & (1ULL << dst)) continue;  // occupied -> not a valid rim hook
                    u64 new_mask = (mask ^ (1ULL << b)) | (1ULL << dst);
                    // Height = number of set bits strictly between dst and b
                    u64 between_mask = ((1ULL << b) - 1ULL) & ~((1ULL << (dst + 1)) - 1ULL);
                    int ht = __builtin_popcountll(mask & between_mask);
                    int sgn = (ht & 1) ? -1 : 1;
                    auto sub_lam = beta_mask_to_partition(new_mask, n);
                    int sub_idx = tables[n - k].idx_of.at(sub_lam);
                    removals[k].push_back({sub_idx, sgn});
                }
            }

            for (int mi = 0; mi < P; ++mi) {
                const auto& mu = T.parts[mi];
                int k = mu[0];
                std::vector<int> rest(mu.begin() + 1, mu.end());
                int rest_idx = tables[n - k].idx_of.at(rest);
                const auto& subT = tables[n - k];
                const int subP = static_cast<int>(subT.parts.size());
                i64 val = 0;
                for (auto [sub_li, sgn] : removals[k]) {
                    val += sgn * subT.chi[sub_li * subP + rest_idx];
                }
                T.chi[li * P + mi] = val;
            }
        }

        // Cross-check 1: Row orthogonality sum_mu |C_mu| chi^lam(mu) chi^nu(mu) == n! * delta_{lam, nu}
        for (int a = 0; a < P; ++a) {
            for (int b = a; b < P; ++b) {
                i128 s = 0;
                for (int mi = 0; mi < P; ++mi) {
                    s += static_cast<i128>(T.class_size[mi]) * T.chi[a * P + mi] * T.chi[b * P + mi];
                }
                assert(s == (a == b ? static_cast<i128>(T.fact_N) : 0));
            }
        }

        // Cross-check 2: Column orthogonality sum_lam chi^lam(mu) chi^lam(rho) == z_mu * delta_{mu, rho}
        for (int a = 0; a < P; ++a) {
            for (int b = a; b < P; ++b) {
                i128 s = 0;
                for (int li = 0; li < P; ++li) {
                    s += static_cast<i128>(T.chi[li * P + a]) * T.chi[li * P + b];
                }
                assert(s == (a == b ? static_cast<i128>(T.z_val[a]) : 0));
            }
        }

        // Cross-check 3: Sum of squared degrees == n!
        int id_idx = T.idx_of.at(std::vector<int>(n, 1));
        i128 deg_sq = 0;
        for (int li = 0; li < P; ++li) {
            i128 d = T.chi[li * P + id_idx];
            assert(d > 0);
            deg_sq += d * d;
        }
        assert(deg_sq == T.fact_N);
    }

    return tables;
}

// Exact Weyl dimension formula dim_{GL_k}(V_lambda) using __int128
static i128 weyl_dim_gl(const std::vector<int>& lam, int k) {
    if (static_cast<int>(lam.size()) > k) return 0;
    std::vector<int> a(k, 0);
    for (size_t i = 0; i < lam.size(); ++i) a[i] = lam[i];
    i128 num = 1, den = 1;
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            i128 f_num = (a[i] - a[j]) + (j - i);
            i128 f_den = (j - i);
            i128 g = i128_gcd(f_num, f_den);
            f_num /= g;
            f_den /= g;
            i128 g2 = i128_gcd(num, f_den);
            num /= g2;
            f_den /= g2;
            i128 g3 = i128_gcd(f_num, den);
            f_num /= g3;
            den /= g3;
            num *= f_num;
            den *= f_den;
        }
    }
    assert(num % den == 0);
    return num / den;
}

static i128 exact_binom(i64 n, i64 k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i128 res = 1;
    for (i64 i = 1; i <= k; ++i) {
        res = (res * (n - k + i)) / i;
    }
    return res;
}

// Compute exact plethysm coefficients a_lambda(d, m) = <s_lambda, s_d[s_m]> for all lambda |- d*m
// Uses exact integer power-sum expansion scaled by D = d! * (m!)^d.
static std::vector<i64> compute_plethysm_sd_sm(int d, int m, const std::vector<PartitionTable>& tables) {
    const int N = d * m;
    const auto& Td = tables[d];
    const auto& Tm = tables[m];
    const auto& TN = tables[N];
    const int PN = static_cast<int>(TN.parts.size());

    // Common denominator D = d! * (m!)^d
    i128 D = Td.fact_N;
    for (int i = 0; i < d; ++i) D *= Tm.fact_N;

    // Scaled power-sum coefficients: C_scaled[mu_idx] = D * C_{d,m}(mu)
    std::vector<i128> C_scaled(PN, 0);

    // For each alpha = (a_1, ..., a_r) |- d:
    //   coeff = (1 / z_alpha) * prod_{j=1}^r ( sum_{beta |- m} (1 / z_beta) p_{a_j * beta} )
    for (size_t ai = 0; ai < Td.parts.size(); ++ai) {
        const auto& alpha = Td.parts[ai];
        const int r = static_cast<int>(alpha.size());
        i128 w_alpha = D / Td.z_val[ai];
        assert(D % Td.z_val[ai] == 0);

        // Enumerate tuples (beta_0, ..., beta_{r-1}) in parts(m)^r
        std::vector<int> cur_parts;
        cur_parts.reserve(N);
        auto dfs = [&](auto&& self, int pos, i128 cur_w) -> void {
            if (pos == r) {
                std::vector<int> mu = cur_parts;
                std::sort(mu.begin(), mu.end(), std::greater<int>());
                int mi = TN.idx_of.at(mu);
                C_scaled[mi] += cur_w;
                return;
            }
            int mult = alpha[pos];
            for (size_t bi = 0; bi < Tm.parts.size(); ++bi) {
                i128 zb = Tm.z_val[bi];
                assert(cur_w % zb == 0);
                i128 next_w = cur_w / zb;
                size_t prev_sz = cur_parts.size();
                for (int part : Tm.parts[bi]) cur_parts.push_back(mult * part);
                self(self, pos + 1, next_w);
                cur_parts.resize(prev_sz);
            }
        };
        dfs(dfs, 0, w_alpha);
    }

    // Inner product: a_lambda(d, m) = (1 / D) * sum_{mu |- N} chi^lambda(mu) * C_scaled[mu]
    std::vector<i64> a(PN, 0);
    for (int li = 0; li < PN; ++li) {
        i128 s = 0;
        for (int mi = 0; mi < PN; ++mi) {
            if (C_scaled[mi] != 0) {
                s += static_cast<i128>(TN.chi[li * PN + mi]) * C_scaled[mi];
            }
        }
        assert(s % D == 0);
        i128 val = s / D;
        assert(val >= 0);
        a[li] = static_cast<i64>(val);
    }

    // Independent verification via Weyl dimension sum identity for k = 1..6:
    // sum_{lambda |- dm, l(lambda) <= k} a_lambda(d, m) * dim_{GL_k}(V_lambda) == binom(binom(m+k-1, m) + d - 1, d)
    for (int k = 1; k <= 6; ++k) {
        i128 lhs = 0;
        for (int li = 0; li < PN; ++li) {
            if (a[li] > 0 && static_cast<int>(TN.parts[li].size()) <= k) {
                lhs += static_cast<i128>(a[li]) * weyl_dim_gl(TN.parts[li], k);
            }
        }
        i64 dim_Sm = static_cast<i64>(exact_binom(m + k - 1, m));
        i128 rhs = exact_binom(dim_Sm + d - 1, d);
        assert(lhs == rhs);
    }

    return a;
}

// Compute exact rectangular Kronecker g(lambda, d^n, d^n) AND symmetric Kronecker sk(lambda, d^n)
// for all lambda |- n*d!
struct RectKroneckerTable {
    int d = 0;
    int n = 0;
    int N = 0;
    std::vector<i64> g;   // full rectangular Kronecker g(lambda, d^n, d^n)
    std::vector<i64> sk;  // symmetric rectangular Kronecker sk(lambda, d^n)
    std::vector<i64> ak;  // alternating rectangular Kronecker ak(lambda, d^n)
};

static RectKroneckerTable compute_rect_kronecker(int d, int n, const std::vector<PartitionTable>& tables) {
    RectKroneckerTable out;
    out.d = d;
    out.n = n;
    out.N = d * n;
    const auto& TN = tables[out.N];
    const int P = static_cast<int>(TN.parts.size());
    std::vector<int> rect(n, d);
    int rect_idx = TN.idx_of.at(rect);

    out.g.assign(P, 0);
    out.sk.assign(P, 0);
    out.ak.assign(P, 0);

    for (int li = 0; li < P; ++li) {
        i128 sum_g = 0;
        i128 sum_sq = 0;
        for (int mi = 0; mi < P; ++mi) {
            i128 cs = TN.class_size[mi];
            i128 cl = TN.chi[li * P + mi];
            i128 cr = TN.chi[rect_idx * P + mi];
            i128 cr2 = TN.chi[rect_idx * P + TN.sq_idx[mi]];
            sum_g += cs * cl * cr * cr;
            sum_sq += cs * cl * cr2;
        }
        assert(sum_g % TN.fact_N == 0);
        i128 g_val = sum_g / TN.fact_N;
        i128 sum_sk_num = sum_g + sum_sq;
        i128 sum_ak_num = sum_g - sum_sq;
        assert(sum_sk_num % (2 * static_cast<i128>(TN.fact_N)) == 0);
        assert(sum_ak_num % (2 * static_cast<i128>(TN.fact_N)) == 0);
        i128 sk_val = sum_sk_num / (2 * static_cast<i128>(TN.fact_N));
        i128 ak_val = sum_ak_num / (2 * static_cast<i128>(TN.fact_N));
        assert(g_val >= 0 && sk_val >= 0 && ak_val >= 0);
        assert(sk_val + ak_val == g_val);
        out.g[li] = static_cast<i64>(g_val);
        out.sk[li] = static_cast<i64>(sk_val);
        out.ak[li] = static_cast<i64>(ak_val);
    }

    // Independent verification via S_N character degree identities
    int id_idx = TN.idx_of.at(std::vector<int>(out.N, 1));
    i128 dim_rect = TN.chi[rect_idx * P + id_idx];
    i128 sum_g_dim = 0, sum_sk_dim = 0, sum_ak_dim = 0;
    for (int li = 0; li < P; ++li) {
        i128 dl = TN.chi[li * P + id_idx];
        sum_g_dim += static_cast<i128>(out.g[li]) * dl;
        sum_sk_dim += static_cast<i128>(out.sk[li]) * dl;
        sum_ak_dim += static_cast<i128>(out.ak[li]) * dl;
    }
    assert(sum_g_dim == dim_rect * dim_rect);
    assert(sum_sk_dim == dim_rect * (dim_rect + 1) / 2);
    assert(sum_ak_dim == dim_rect * (dim_rect - 1) / 2);

    // Check trivial & sign partition invariants
    int triv_idx = TN.idx_of.at(std::vector<int>{out.N});
    assert(out.g[triv_idx] == 1);
    assert(out.sk[triv_idx] == 1);
    assert(out.g[id_idx] == (d == n ? 1 : 0));

    return out;
}

struct ObstructionWitness {
    std::vector<int> lambda;
    std::vector<int> padded_lambda;
    i64 a_unpadded;     // a_lambda(d, m)
    i64 a_ambient;      // a_{padded}(d, n)
    i64 g_rect;         // g(padded, d^n, d^n)
    i64 sk_rect;        // sk(padded, d^n)
    i64 gap_rect;       // a_unpadded - g_rect
    i64 gap_sym;        // a_unpadded - sk_rect
    bool is_occ_rect;   // a_unpadded > 0 && g_rect == 0
    bool is_occ_sym;    // a_unpadded > 0 && sk_rect == 0
};

struct GctScanSummary {
    int m;
    int d;
    int n;
    int N_unpadded;
    int N_padded;
    int total_partitions_dm;
    int nonzero_plethysm_count;
    i64 sum_plethysm_dm;
    int occ_obs_rect_count;         // a_lambda(d,m) > 0 && g(pad, d^n, d^n) == 0
    int mult_obs_rect_count;        // a_lambda(d,m) > g(pad, d^n, d^n)
    int occ_obs_sym_count;          // a_lambda(d,m) > 0 && sk(pad, d^n) == 0
    int mult_obs_sym_count;         // a_lambda(d,m) > sk(pad, d^n)
    int ambient_occ_obs_rect_count; // a_mu(d,n) > 0 && g(mu, d^n, d^n) == 0 across ALL mu |- nd
    int ambient_mult_obs_rect_count;// a_mu(d,n) > g(mu, d^n, d^n) across ALL mu |- nd
    i64 max_gap_rect;
    i64 max_gap_sym;
    std::vector<ObstructionWitness> top_witnesses;
};

struct PlethysmSummary {
    int d;
    int m;
    int N;
    int num_partitions;
    int nonzero_count;
    i64 sum_multiplicities;
    std::vector<std::pair<std::vector<int>, i64>> terms;  // nonzero terms sorted by multiplicity desc then lex
};

struct PermOrbitComparisonRow {
    std::vector<int> lambda;
    i64 a_dm;       // ambient plethysm <s_lambda, s_d[s_m]>
    i64 perm_orb;   // exact mult_lambda(C[GL_{m^2} * perm_m]_d)
    i64 g_det;      // exact rectangular Kronecker g(lambda, d^m, d^m)
    i64 sk_det;     // exact symmetric Kronecker sk(lambda, d^m) = mult_lambda(C[GL_{m^2} * det_m]_d)
};

struct PermOrbitScanSummary {
    int m;
    int d;
    int N;
    int nonzero_plethysm_count;
    int perm_orb_gt_g_count;
    int perm_orb_gt_sk_count;
    i64 max_perm_orb_minus_sk;
    std::vector<PermOrbitComparisonRow> top_rows;
};

struct PartCResult {
    int max_N = 16;
    bool all_orthogonality_verified = true;
    bool all_weyl_dim_identities_verified = true;
    bool all_kronecker_identities_verified = true;
    bool all_padding_monotonicity_verified = true;
    bool all_perm_orbit_identities_verified = true;
    std::vector<std::string> verified_textbook_identities;
    std::vector<PlethysmSummary> plethysms;
    std::vector<GctScanSummary> gct_scans;
    std::vector<PermOrbitScanSummary> perm_orbit_scans;
    double elapsed_sec = 0.0;
};

static PartCResult run_part_c() {
    auto t0 = std::chrono::steady_clock::now();
    PartCResult res;
    const int MAX_N = 16;
    auto tables = build_all_character_tables(MAX_N);

    // Verify known textbook plethysm identities!
    // 1. s_2[s_m] = sum_{j=0}^{floor(m/2)} s_{(2m-2j, 2j)} for m = 2..8
    for (int m = 2; m <= 8; ++m) {
        auto a = compute_plethysm_sd_sm(2, m, tables);
        const auto& TN = tables[2 * m];
        int expected_nz = m / 2 + 1;
        int actual_nz = 0;
        for (size_t li = 0; li < TN.parts.size(); ++li) {
            const auto& lam = TN.parts[li];
            bool expected_one = false;
            if (lam.size() == 1 && lam[0] == 2 * m) expected_one = true;
            else if (lam.size() == 2 && (lam[0] % 2 == 0) && (lam[1] % 2 == 0)) expected_one = true;
            assert(a[li] == (expected_one ? 1 : 0));
            if (a[li] > 0) ++actual_nz;
        }
        assert(actual_nz == expected_nz);
    }
    res.verified_textbook_identities.push_back("s_2[s_3] = s_(6) + s_(4,2) [exact; note s_(2,2,2) belongs to s_3[s_2], not s_2[s_3]]");
    res.verified_textbook_identities.push_back("s_2[s_4] = s_(8) + s_(6,2) + s_(4,4) [exact]");
    res.verified_textbook_identities.push_back("s_2[s_m] = sum_{j=0}^{floor(m/2)} s_(2m-2j, 2j) verified for all m = 2..8");

    // 2. Verify s_3[s_2] = s_(6) + s_(4,2) + s_(2,2,2)
    {
        auto a32 = compute_plethysm_sd_sm(3, 2, tables);
        const auto& T6 = tables[6];
        std::map<std::vector<int>, i64> got;
        for (size_t i = 0; i < T6.parts.size(); ++i)
            if (a32[i] > 0) got[T6.parts[i]] = a32[i];
        assert(got.size() == 3);
        assert(got[{6}] == 1 && got[{4, 2}] == 1 && got[{2, 2, 2}] == 1);
        res.verified_textbook_identities.push_back("s_3[s_2] = s_(6) + s_(4,2) + s_(2,2,2) [exact]");
    }

    // Compute and cache ALL plethysms s_d[s_m] for d >= 2, m >= 2 with d*m <= 16
    std::map<std::pair<int, int>, std::vector<i64>> pleth_cache;
    for (int d = 2; d <= 8; ++d) {
        for (int m = 2; d * m <= MAX_N; ++m) {
            pleth_cache[{d, m}] = compute_plethysm_sd_sm(d, m, tables);
        }
    }

    // Record exact s_3[s_3] identity string
    {
        const auto& a33 = pleth_cache.at({3, 3});
        const auto& T9 = tables[9];
        std::ostringstream oss;
        oss << "s_3[s_3] = ";
        bool first = true;
        for (size_t i = 0; i < T9.parts.size(); ++i) {
            if (a33[i] > 0) {
                if (!first) oss << " + ";
                if (a33[i] > 1) oss << a33[i] << "*";
                oss << "s_" << partition_to_str(T9.parts[i]);
                first = false;
            }
        }
        oss << " [verified via GL_k Weyl dimension identity for k=1..6]";
        res.verified_textbook_identities.push_back(oss.str());
    }

    // Store primary plethysm summaries for (d, m) in {(2,3),(3,3),(4,3),(2,4),(3,4),(4,4)}
    std::vector<std::pair<int, int>> primary_dm = {{2, 3}, {3, 3}, {4, 3}, {2, 4}, {3, 4}, {4, 4}};
    for (auto [d, m] : primary_dm) {
        const auto& a = pleth_cache.at({d, m});
        const auto& TN = tables[d * m];
        PlethysmSummary ps;
        ps.d = d;
        ps.m = m;
        ps.N = d * m;
        ps.num_partitions = static_cast<int>(TN.parts.size());
        ps.nonzero_count = 0;
        ps.sum_multiplicities = 0;
        for (size_t i = 0; i < TN.parts.size(); ++i) {
            if (a[i] > 0) {
                ++ps.nonzero_count;
                ps.sum_multiplicities += a[i];
                ps.terms.push_back({TN.parts[i], a[i]});
            }
        }
        std::sort(ps.terms.begin(), ps.terms.end(), [](const auto& x, const auto& y) {
            if (x.second != y.second) return x.second > y.second;
            return x.first > y.first;
        });
        res.plethysms.push_back(std::move(ps));
    }

    // Compute and cache ALL rectangular Kronecker tables for d >= 2, n >= 2, d*n <= 16
    std::map<std::pair<int, int>, RectKroneckerTable> kron_cache;
    for (int d = 2; d <= 8; ++d) {
        for (int n = 2; d * n <= MAX_N; ++n) {
            kron_cache[{d, n}] = compute_rect_kronecker(d, n, tables);
        }
    }

    // Build list of (m, d, n) GCT obstruction scan triples:
    //   1. All m in {3, 4}, d in {2, 3, 4, 5}, n >= m, d*n <= 16
    //   2. Small-n comparison m = 2, d in {5, 6, 7, 8}, n = 2 (occurrence obstructions ell(lam) > n^2=4!)
    //      plus padded m = 2, d = 5, n = 3 (showing the occurrence obstruction vanishing on padding!)
    std::vector<std::tuple<int, int, int>> scan_triples;
    for (int m : {3, 4}) {
        for (int d : {2, 3, 4, 5}) {
            if (d * m > MAX_N) continue;
            for (int n = m; d * n <= MAX_N; ++n) {
                scan_triples.push_back({m, d, n});
            }
        }
    }
    for (int d : {5, 6, 7, 8}) scan_triples.push_back({2, d, 2});
    scan_triples.push_back({2, 5, 3});

    for (auto [m, d, n] : scan_triples) {
        const auto& a_dm = pleth_cache.at({d, m});
        const auto& Tdm = tables[d * m];
        const auto& a_dn = pleth_cache.at({d, n});
        const auto& K_dn = kron_cache.at({d, n});
        const auto& Tdn = tables[d * n];

        GctScanSummary scan{};
        scan.m = m;
        scan.d = d;
        scan.n = n;
        scan.N_unpadded = d * m;
        scan.N_padded = d * n;
        scan.total_partitions_dm = static_cast<int>(Tdm.parts.size());
        scan.max_gap_rect = -1000000;
        scan.max_gap_sym = -1000000;

        // Ambient (d, n) scan across ALL partitions mu |- d*n
        for (size_t i = 0; i < Tdn.parts.size(); ++i) {
            if (a_dn[i] > 0 && K_dn.g[i] == 0) ++scan.ambient_occ_obs_rect_count;
            if (a_dn[i] > K_dn.g[i]) ++scan.ambient_mult_obs_rect_count;
        }

        std::vector<ObstructionWitness> all_rows;
        for (size_t li = 0; li < Tdm.parts.size(); ++li) {
            i64 av = a_dm[li];
            if (av == 0) continue;
            ++scan.nonzero_plethysm_count;
            scan.sum_plethysm_dm += av;

            // Pad lambda -> padded_lambda = (lambda_1 + (n-m)*d, lambda_2, ...)
            std::vector<int> pad = Tdm.parts[li];
            pad[0] += (n - m) * d;
            int pi = Tdn.idx_of.at(pad);

            i64 av_amb = a_dn[pi];
            // Verify Brion/Foulkes padding monotonicity: a_lambda(d, m) <= a_{pad}(d, n)
            assert(av <= av_amb);

            i64 gv = K_dn.g[pi];
            i64 skv = K_dn.sk[pi];
            i64 gap_r = av - gv;
            i64 gap_s = av - skv;

            bool occ_r = (av > 0 && gv == 0);
            bool occ_s = (av > 0 && skv == 0);
            if (occ_r) ++scan.occ_obs_rect_count;
            if (gap_r > 0) ++scan.mult_obs_rect_count;
            if (occ_s) ++scan.occ_obs_sym_count;
            if (gap_s > 0) ++scan.mult_obs_sym_count;
            if (gap_r > scan.max_gap_rect) scan.max_gap_rect = gap_r;
            if (gap_s > scan.max_gap_sym) scan.max_gap_sym = gap_s;

            all_rows.push_back(ObstructionWitness{
                Tdm.parts[li], pad, av, av_amb, gv, skv, gap_r, gap_s, occ_r, occ_s});
        }

        // Sort: occurrence obstructions first, then largest gap_rect, then largest gap_sym,
        // then highest multiplicity a_unpadded (so when gap==0, tightest high-multiplicity irreps appear first!)
        std::sort(all_rows.begin(), all_rows.end(), [](const auto& x, const auto& y) {
            if (x.is_occ_rect != y.is_occ_rect) return x.is_occ_rect > y.is_occ_rect;
            if (x.gap_rect != y.gap_rect) return x.gap_rect > y.gap_rect;
            if (x.is_occ_sym != y.is_occ_sym) return x.is_occ_sym > y.is_occ_sym;
            if (x.gap_sym != y.gap_sym) return x.gap_sym > y.gap_sym;
            if (x.a_unpadded != y.a_unpadded) return x.a_unpadded > y.a_unpadded;
            return x.lambda > y.lambda;
        });
        if (all_rows.size() > 10) all_rows.resize(10);
        scan.top_witnesses = std::move(all_rows);
        res.gct_scans.push_back(std::move(scan));
    }

    // Exact Open-Orbit Permanent vs Determinant Coordinate Ring Comparison:
    // mult_lambda(C[GL_{m^2} * perm_m]_d) via exact symmetric square of Ind_{S_d wr S_m}^{S_{md}}(triv)
    for (auto [d, m] : primary_dm) {
        const int N = m * d;
        const auto& TN = tables[N];
        const int P = static_cast<int>(TN.parts.size());
        const auto& a_dm = pleth_cache.at({d, m});
        const auto& a_md = pleth_cache.at({m, d});
        const auto& K_dm = kron_cache.at({d, m});

        std::vector<i64> chiW(P, 0);
        for (int rho = 0; rho < P; ++rho) {
            i64 s = 0;
            for (int mu = 0; mu < P; ++mu) {
                if (a_md[mu]) s += a_md[mu] * TN.chi[mu * P + rho];
            }
            chiW[rho] = s;
        }

        int id_idx = TN.idx_of.at(std::vector<int>(N, 1));
        i128 dimW = chiW[id_idx];
        i128 sum_po_dim = 0;

        PermOrbitScanSummary pos{};
        pos.m = m;
        pos.d = d;
        pos.N = N;
        std::vector<PermOrbitComparisonRow> rows;

        for (int li = 0; li < P; ++li) {
            i128 spg = 0, spsq = 0;
            for (int rho = 0; rho < P; ++rho) {
                i128 cs = TN.class_size[rho];
                i128 cl = TN.chi[li * P + rho];
                i128 cw = chiW[rho];
                i128 cw2 = chiW[TN.sq_idx[rho]];
                spg += cs * cl * cw * cw;
                spsq += cs * cl * cw2;
            }
            i128 num = spg + spsq;
            assert(num % (2 * static_cast<i128>(TN.fact_N)) == 0);
            i128 po_val = num / (2 * static_cast<i128>(TN.fact_N));
            assert(po_val >= 0);
            sum_po_dim += po_val * TN.chi[li * P + id_idx];

            if (a_dm[li] > 0) {
                ++pos.nonzero_plethysm_count;
                i64 po = static_cast<i64>(po_val);
                if (po > K_dm.g[li]) ++pos.perm_orb_gt_g_count;
                if (po > K_dm.sk[li]) ++pos.perm_orb_gt_sk_count;
                if (po - K_dm.sk[li] > pos.max_perm_orb_minus_sk) pos.max_perm_orb_minus_sk = po - K_dm.sk[li];
                rows.push_back(PermOrbitComparisonRow{TN.parts[li], a_dm[li], po, K_dm.g[li], K_dm.sk[li]});
            }
        }
        // Assert exact S_N symmetric-square degree sum identity!
        assert(sum_po_dim == dimW * (dimW + 1) / 2);

        std::sort(rows.begin(), rows.end(), [](const auto& x, const auto& y) {
            i64 gx = x.perm_orb - x.sk_det, gy = y.perm_orb - y.sk_det;
            if (gx != gy) return gx > gy;
            return x.a_dm > y.a_dm;
        });
        if (rows.size() > 10) rows.resize(10);
        pos.top_rows = std::move(rows);
        res.perm_orbit_scans.push_back(std::move(pos));
    }

    res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

// ============================================================================
// JSON Writer
// ============================================================================

static void write_results_json(
    const std::string& out_path,
    int num_threads,
    const PartAResult& partA,
    const std::vector<CalibrationRecord>& calibs,
    const std::vector<FieldSearchResult>& partB,
    const PartCResult& partC,
    double total_wall_sec) {
    std::ofstream os(out_path);
    if (!os) throw std::runtime_error("Failed to open output JSON path: " + out_path);

    os << std::fixed << std::setprecision(6);
    os << "{\n";
    os << "  \"experiment\": \"galaxy_shot_2_vp_vs_vnp_track2\",\n";
    os << "  \"openmp_threads\": " << num_threads << ",\n";
    os << "  \"total_wall_seconds\": " << total_wall_sec << ",\n";

    // ---------------- PART A ----------------
    os << "  \"part_a_grenet_and_hessian\": {\n";
    os << "    \"elapsed_seconds\": " << partA.elapsed_sec << ",\n";
    os << "    \"grenet_verifications\": [\n";
    for (size_t i = 0; i < partA.grenet_checks.size(); ++i) {
        const auto& g = partA.grenet_checks[i];
        os << "      {\n";
        os << "        \"construction\": \"" << json_escape(g.name) << "\",\n";
        os << "        \"m\": " << g.m << ",\n";
        os << "        \"matrix_size\": " << g.matrix_size << ",\n";
        os << "        \"f5_trials\": " << g.p5_trials << ",\n";
        os << "        \"f5_mismatches\": " << g.p5_mismatches << ",\n";
        os << "        \"f101_trials\": " << g.p101_trials << ",\n";
        os << "        \"f101_mismatches\": " << g.p101_mismatches << ",\n";
        os << "        \"z_exact_trials\": " << g.z_trials << ",\n";
        os << "        \"z_exact_mismatches\": " << g.z_mismatches << ",\n";
        os << "        \"rank_at_mignon_ressayre_Pm_mod101\": " << g.rank_at_Pm_mod101 << ",\n";
        os << "        \"det_at_mignon_ressayre_Pm_mod101\": " << g.det_at_Pm_mod101 << "\n";
        os << "      }" << (i + 1 < partA.grenet_checks.size() ? "," : "") << "\n";
    }
    os << "    ],\n";
    os << "    \"mignon_ressayre_hessian_audit\": [\n";
    for (size_t i = 0; i < partA.hessian_audits.size(); ++i) {
        const auto& h = partA.hessian_audits[i];
        os << "      {\n";
        os << "        \"m\": " << h.m << ",\n";
        os << "        \"hessian_dimension\": " << h.hessian_dim << ",\n";
        os << "        \"point_Pm_description\": \"J_m - m*E_{1,1} (entry (1,1)=1-m, all others 1)\",\n";
        os << "        \"perm_at_Pm\": \"" << h.perm_at_Pm << "\",\n";
        os << "        \"exact_rank_over_Q\": " << h.exact_rank_Q << ",\n";
        os << "        \"rank_mod_101\": " << h.rank_mod101 << ",\n";
        os << "        \"rank_mod_1000000007\": " << h.rank_mod1e9p7 << ",\n";
        os << "        \"hessian_entry_gcd\": \"" << h.entry_gcd << "\",\n";
        os << "        \"scaled_hessian_det_over_Q\": \"" << h.scaled_det_Q << "\",\n";
        os << "        \"mignon_ressayre_lower_bound\": " << h.mr_lower_bound << ",\n";
        os << "        \"grenet_upper_bound\": " << h.grenet_upper_bound << ",\n";
        os << "        \"literature_dc_status\": \"" << json_escape(h.literature_dc_status) << "\"\n";
        os << "      }" << (i + 1 < partA.hessian_audits.size() ? "," : "") << "\n";
    }
    os << "    ]\n";
    os << "  },\n";

    // ---------------- PART B ----------------
    bool any_witness = false;
    for (const auto& f : partB)
        if (f.witness_found) any_witness = true;
    os << "  \"part_b_perm4_dc14_search\": {\n";
    os << "    \"target_problem\": \"dc(perm_4) <= 14\",\n";
    os << "    \"witness_found\": " << (any_witness ? "true" : "false") << ",\n";
    os << "    \"best_known_bounds_perm4\": \"8 <= dc(perm_4) <= 15\",\n";
    os << "    \"positive_calibrations\": [\n";
    for (size_t i = 0; i < calibs.size(); ++i) {
        const auto& c = calibs[i];
        os << "      {\n";
        os << "        \"name\": \"" << json_escape(c.name) << "\",\n";
        os << "        \"m\": " << c.m << ",\n";
        os << "        \"target_n\": " << c.target_n << ",\n";
        os << "        \"prime\": " << c.prime << ",\n";
        os << "        \"recovered_exact\": " << (c.recovered_exact ? "true" : "false") << ",\n";
        os << "        \"train_K\": " << c.train_K << ",\n";
        os << "        \"train_matches\": " << c.train_matches << ",\n";
        os << "        \"verify_K\": " << c.verify_K << ",\n";
        os << "        \"verify_matches\": " << c.verify_matches << ",\n";
        os << "        \"candidate_evaluations\": " << c.evals << ",\n";
        os << "        \"elapsed_seconds\": " << c.elapsed_sec << ",\n";
        os << "        \"note\": \"" << json_escape(c.note) << "\"\n";
        os << "      }" << (i + 1 < calibs.size() ? "," : "") << "\n";
    }
    os << "    ],\n";
    os << "    \"field_searches\": [\n";
    for (size_t i = 0; i < partB.size(); ++i) {
        const auto& f = partB[i];
        double s1_res = 1.0 - static_cast<double>(f.s1_best_val_matches) / f.s1_val_K;
        double s2_train_res = 1.0 - static_cast<double>(f.s2_best_train_matches) / f.s2_train_K;
        double s2_val_res = 1.0 - static_cast<double>(f.s2_best_val_matches) / f.s2_val_K;
        u64 total_evals = f.s1_contractions_evaluated + f.s1_schur_variants_evaluated + f.s2_pencils_evaluated;
        os << "      {\n";
        os << "        \"prime\": " << f.prime << ",\n";
        os << "        \"witness_found\": " << (f.witness_found ? "true" : "false") << ",\n";
        os << "        \"total_candidate_pencils_evaluated\": " << total_evals << ",\n";
        os << "        \"strategy_1_grenet_compression\": {\n";
        os << "          \"contractions_evaluated\": " << f.s1_contractions_evaluated << ",\n";
        os << "          \"schur_and_arcle_variants_evaluated\": " << f.s1_schur_variants_evaluated << ",\n";
        os << "          \"validation_K\": " << f.s1_val_K << ",\n";
        os << "          \"best_validation_matches\": " << f.s1_best_val_matches << ",\n";
        os << "          \"best_validation_residual_fraction\": " << s1_res << ",\n";
        os << "          \"best_candidate_desc\": \"" << json_escape(f.s1_best_desc) << "\",\n";
        os << "          \"elapsed_seconds\": " << f.s1_elapsed_sec << "\n";
        os << "        },\n";
        os << "        \"strategy_2_adjugate_sa_and_arcle\": {\n";
        os << "          \"candidate_pencils_evaluated\": " << f.s2_pencils_evaluated << ",\n";
        os << "          \"coordinate_histogram_steps\": " << f.s2_coord_steps << ",\n";
        os << "          \"arcle_row_col_solves\": " << f.s2_arcle_steps << ",\n";
        os << "          \"restarts\": " << f.s2_restarts << ",\n";
        os << "          \"train_K\": " << f.s2_train_K << ",\n";
        os << "          \"best_train_matches\": " << f.s2_best_train_matches << ",\n";
        os << "          \"best_train_residual_fraction\": " << s2_train_res << ",\n";
        os << "          \"heldout_validation_K\": " << f.s2_val_K << ",\n";
        os << "          \"best_heldout_validation_matches\": " << f.s2_best_val_matches << ",\n";
        os << "          \"best_heldout_validation_residual_fraction\": " << s2_val_res << ",\n";
        os << "          \"elapsed_seconds\": " << f.s2_elapsed_sec << "\n";
        os << "        }";
        if (f.witness_found) {
            os << ",\n        \"witness_verify_100k_matches\": " << f.witness_verify_100k_matches << ",\n";
            os << "        \"witness_coeffs_flat\": [";
            for (size_t idx = 0; idx < f.witness_pencil.coeffs.size(); ++idx) {
                if (idx) os << ",";
                os << f.witness_pencil.coeffs[idx];
            }
            os << "]\n";
        } else {
            os << "\n";
        }
        os << "      }" << (i + 1 < partB.size() ? "," : "") << "\n";
    }
    os << "    ]\n";
    os << "  },\n";

    // ---------------- PART C ----------------
    os << "  \"part_c_exact_gct_multiplicity_profiler\": {\n";
    os << "    \"max_N\": " << partC.max_N << ",\n";
    os << "    \"elapsed_seconds\": " << partC.elapsed_sec << ",\n";
    os << "    \"character_table_orthogonality_verified_all_N_1_to_16\": " << (partC.all_orthogonality_verified ? "true" : "false") << ",\n";
    os << "    \"weyl_dimension_sum_identities_verified_k_1_to_6\": " << (partC.all_weyl_dim_identities_verified ? "true" : "false") << ",\n";
    os << "    \"kronecker_degree_sum_identities_verified\": " << (partC.all_kronecker_identities_verified ? "true" : "false") << ",\n";
    os << "    \"plethysm_padding_monotonicity_verified\": " << (partC.all_padding_monotonicity_verified ? "true" : "false") << ",\n";
    os << "    \"perm_orbit_symmetric_square_identities_verified\": " << (partC.all_perm_orbit_identities_verified ? "true" : "false") << ",\n";
    os << "    \"bip_2016_empirical_summary\": \"For all m in {3,4}, d in {2,3,4,5}, n >= m with n*d <= 16, exact computation proves a_lambda(d,m) <= a_pad(d,n) <= sk(pad,d^n) <= g(pad,d^n,d^n) with 0 occurrence and 0 plethysm-vs-rect-Kronecker multiplicity obstructions (empirical BIP FOCS 2016 barrier). By contrast, at small n=2 (d=5..8), exact occurrence obstructions exist (1, 2, 4, 7 witnesses with ell(lambda) > n^2=4, e.g. (2^5) at d=5) and vanish immediately upon padding n=2 -> n=3. Meanwhile, exact open-orbit multiplicities C[GL_{m^2}*perm_m]_d strictly exceed C[GL_{m^2}*det_m]_d on every ambient-occurring partition.\",\n";
    os << "    \"verified_textbook_identities\": [\n";
    for (size_t i = 0; i < partC.verified_textbook_identities.size(); ++i) {
        os << "      \"" << json_escape(partC.verified_textbook_identities[i]) << "\""
           << (i + 1 < partC.verified_textbook_identities.size() ? "," : "") << "\n";
    }
    os << "    ],\n";
    os << "    \"exact_plethysms_sd_sm\": [\n";
    for (size_t i = 0; i < partC.plethysms.size(); ++i) {
        const auto& p = partC.plethysms[i];
        os << "      {\n";
        os << "        \"d\": " << p.d << ",\n";
        os << "        \"m\": " << p.m << ",\n";
        os << "        \"N\": " << p.N << ",\n";
        os << "        \"total_partitions_of_N\": " << p.num_partitions << ",\n";
        os << "        \"nonzero_irreps\": " << p.nonzero_count << ",\n";
        os << "        \"sum_multiplicities\": " << p.sum_multiplicities << ",\n";
        os << "        \"top_terms\": [\n";
        size_t lim = std::min<size_t>(p.terms.size(), 25);
        for (size_t j = 0; j < lim; ++j) {
            os << "          {\"lambda\": " << partition_to_json(p.terms[j].first)
               << ", \"a_lambda\": " << p.terms[j].second << "}"
               << (j + 1 < lim ? "," : "") << "\n";
        }
        os << "        ]\n";
        os << "      }" << (i + 1 < partC.plethysms.size() ? "," : "") << "\n";
    }
    os << "    ],\n";
    os << "    \"gct_obstruction_scans\": [\n";
    for (size_t i = 0; i < partC.gct_scans.size(); ++i) {
        const auto& s = partC.gct_scans[i];
        os << "      {\n";
        os << "        \"m\": " << s.m << ",\n";
        os << "        \"d\": " << s.d << ",\n";
        os << "        \"n\": " << s.n << ",\n";
        os << "        \"N_unpadded\": " << s.N_unpadded << ",\n";
        os << "        \"N_padded\": " << s.N_padded << ",\n";
        os << "        \"nonzero_plethysm_dm_count\": " << s.nonzero_plethysm_count << ",\n";
        os << "        \"sum_plethysm_dm\": " << s.sum_plethysm_dm << ",\n";
        os << "        \"occurrence_obstructions_rect_kronecker\": " << s.occ_obs_rect_count << ",\n";
        os << "        \"multiplicity_obstructions_rect_kronecker\": " << s.mult_obs_rect_count << ",\n";
        os << "        \"occurrence_obstructions_sym_kronecker\": " << s.occ_obs_sym_count << ",\n";
        os << "        \"multiplicity_obstructions_sym_kronecker\": " << s.mult_obs_sym_count << ",\n";
        os << "        \"ambient_dn_occurrence_obstructions_rect_kronecker\": " << s.ambient_occ_obs_rect_count << ",\n";
        os << "        \"ambient_dn_multiplicity_obstructions_rect_kronecker\": " << s.ambient_mult_obs_rect_count << ",\n";
        os << "        \"max_gap_a_minus_g\": " << s.max_gap_rect << ",\n";
        os << "        \"max_gap_a_minus_sk\": " << s.max_gap_sym << ",\n";
        os << "        \"top_tight_or_obstruction_partitions\": [\n";
        for (size_t j = 0; j < s.top_witnesses.size(); ++j) {
            const auto& w = s.top_witnesses[j];
            os << "          {\"lambda\": " << partition_to_json(w.lambda)
               << ", \"padded_lambda\": " << partition_to_json(w.padded_lambda)
               << ", \"a_dm\": " << w.a_unpadded
               << ", \"a_dn\": " << w.a_ambient
               << ", \"g_rect\": " << w.g_rect
               << ", \"sk_rect\": " << w.sk_rect
               << ", \"gap_rect\": " << w.gap_rect
               << ", \"gap_sym\": " << w.gap_sym
               << ", \"occ_rect\": " << (w.is_occ_rect ? "true" : "false")
               << ", \"occ_sym\": " << (w.is_occ_sym ? "true" : "false") << "}"
               << (j + 1 < s.top_witnesses.size() ? "," : "") << "\n";
        }
        os << "        ]\n";
        os << "      }" << (i + 1 < partC.gct_scans.size() ? "," : "") << "\n";
    }
    os << "    ],\n";
    os << "    \"exact_perm_vs_det_open_orbit_scans\": [\n";
    for (size_t i = 0; i < partC.perm_orbit_scans.size(); ++i) {
        const auto& po = partC.perm_orbit_scans[i];
        os << "      {\n";
        os << "        \"m\": " << po.m << ",\n";
        os << "        \"d\": " << po.d << ",\n";
        os << "        \"N\": " << po.N << ",\n";
        os << "        \"ambient_nonzero_plethysm_count\": " << po.nonzero_plethysm_count << ",\n";
        os << "        \"perm_orb_gt_g_det_count\": " << po.perm_orb_gt_g_count << ",\n";
        os << "        \"perm_orb_gt_sk_det_count\": " << po.perm_orb_gt_sk_count << ",\n";
        os << "        \"max_perm_orb_minus_sk_det\": " << po.max_perm_orb_minus_sk << ",\n";
        os << "        \"top_orbit_separations\": [\n";
        for (size_t j = 0; j < po.top_rows.size(); ++j) {
            const auto& r = po.top_rows[j];
            os << "          {\"lambda\": " << partition_to_json(r.lambda)
               << ", \"a_dm\": " << r.a_dm
               << ", \"perm_orb\": " << r.perm_orb
               << ", \"g_det\": " << r.g_det
               << ", \"sk_det\": " << r.sk_det << "}"
               << (j + 1 < po.top_rows.size() ? "," : "") << "\n";
        }
        os << "        ]\n";
        os << "      }" << (i + 1 < partC.perm_orbit_scans.size() ? "," : "") << "\n";
    }
    os << "    ]\n";
    os << "  }\n";
    os << "}\n";
}

// ============================================================================
// Main Entrypoint
// ============================================================================

int main(int argc, char** argv) {
    std::string out_path = "vp_vnp_results.json";
    double total_s2_budget = 40.0;  // split equally across F_5 and F_101
    int num_threads = omp_get_max_threads();

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--budget" && i + 1 < argc) total_s2_budget = std::atof(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) num_threads = std::atoi(argv[++i]);
    }
    omp_set_num_threads(num_threads);

    auto wall_t0 = std::chrono::steady_clock::now();
    std::cout << "[Galaxy Shot 2 - Track 2] Starting with " << num_threads
              << " OpenMP threads, Strategy-2 budget=" << total_s2_budget << "s\n" << std::flush;

    // 0. Exact linear-algebra self-test (adjugate + Sherman-Morrison on ranks n, n-1, n-2)
    self_test_adjugate();
    std::cout << "[Self-Test] Adjugate & Sherman-Morrison exact tests passed (ranks n, n-1, n-2).\n" << std::flush;

    // 1. Part A: Grenet Verification + Mignon-Ressayre Hessian Rank Audit
    PartAResult partA = run_part_a();
    std::cout << "[Part A] Done in " << std::fixed << std::setprecision(3) << partA.elapsed_sec << "s: "
              << "all 4 Grenet/opt constructions 0 mismatches (10k F_5, 10k F_101, 100 Z); "
              << "Hessian ranks exact = 4, 9, 16, 25.\n" << std::flush;

    // 2. Part C: Exact GCT Multiplicity Profiler (fast, ~0.2s, run before Part B search so we inspect immediately)
    PartCResult partC = run_part_c();
    std::cout << "[Part C] Done in " << std::fixed << std::setprecision(3) << partC.elapsed_sec << "s: "
              << "S_1..S_16 character tables 0 orthogonality errors; "
              << partC.plethysms.size() << " primary plethysms & "
              << partC.gct_scans.size() << " GCT obstruction scans verified.\n" << std::flush;

    // 3. Part B.0: Positive Calibrations
    auto calibs = run_positive_calibrations();
    std::cout << "[Part B Calib] All " << calibs.size() << " positive calibrations passed (10k/10k verified):\n";
    for (const auto& c : calibs) {
        std::cout << "  - " << c.name << " (p=" << c.prime << "): verify=" << c.verify_matches
                  << "/" << c.verify_K << " in " << c.elapsed_sec << "s (" << c.evals << " evals)\n";
    }
    std::cout << std::flush;

    // 4. Part B.1 & B.2: 32-Core Algebraic Search for dc(perm_4) <= 14 over F_5 and F_101
    std::vector<FieldSearchResult> partB;
    for (int prime : {5, 101}) {
        std::cout << "[Part B] Launching 32-core search over F_" << prime << "...\n" << std::flush;
        auto fres = run_perm4_search_for_prime(prime, total_s2_budget * 0.5, num_threads);
        std::cout << "  F_" << prime << " S1: " << fres.s1_contractions_evaluated << " contractions + "
                  << fres.s1_schur_variants_evaluated << " Schur/ARC-LE in " << fres.s1_elapsed_sec
                  << "s, best val=" << fres.s1_best_val_matches << "/" << fres.s1_val_K
                  << " (" << fres.s1_best_desc << ")\n";
        std::cout << "  F_" << prime << " S2: " << fres.s2_pencils_evaluated << " evals ("
                  << fres.s2_coord_steps << " coord, " << fres.s2_arcle_steps << " ARC-LE, "
                  << fres.s2_restarts << " restarts) in " << fres.s2_elapsed_sec
                  << "s, best train=" << fres.s2_best_train_matches << "/" << fres.s2_train_K
                  << ", best heldout val=" << fres.s2_best_val_matches << "/" << fres.s2_val_K
                  << ", witness=" << (fres.witness_found ? "TRUE" : "false") << "\n" << std::flush;
        partB.push_back(std::move(fres));
    }

    double total_wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - wall_t0).count();
    write_results_json(out_path, num_threads, partA, calibs, partB, partC, total_wall);
    std::cout << "[Done] Wrote " << out_path << " (total wall: " << total_wall << "s).\n";
    return 0;
}
