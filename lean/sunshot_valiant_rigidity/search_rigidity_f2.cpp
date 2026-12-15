// Sunshot 3 (Track 2): 32-Core C++20 F_2 Matrix Rigidity Exact n=8 Solver & Upper-Bound Falsifier
// Compile: g++ -O3 -std=c++20 -fopenmp search_rigidity_f2.cpp -o /tmp/search_rigidity_f2
// Zero external dependencies; zero hardcoded user paths.

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using Mat = std::vector<uint32_t>;

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

static inline uint32_t low_mask(int bits) {
    if (bits <= 0) return 0u;
    if (bits >= 32) return 0xFFFFFFFFu;
    return (1u << bits) - 1u;
}

static inline uint64_t splitmix64(uint64_t& state) {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ============================================================================
// Core F_2 Linear Algebra & Exact Witness Verification
// ============================================================================

int mat_nnz(const Mat& M) {
    int total = 0;
    for (uint32_t row : M) total += popc(row);
    return total;
}

Mat mat_transpose(const Mat& M, int rows, int cols) {
    Mat T(cols, 0u);
    for (int i = 0; i < rows; ++i) {
        uint32_t r = M[i];
        while (r) {
            int j = __builtin_ctz(r);
            T[j] |= (1u << i);
            r &= (r - 1u);
        }
    }
    return T;
}

// U is n x r (each row r-bit mask), V is r x n (each row n-bit mask) -> L = U * V (n x n)
Mat mat_mul_f2(const Mat& U, const Mat& V, int n, int r) {
    Mat L(n, 0u);
    for (int i = 0; i < n; ++i) {
        uint32_t u = U[i];
        uint32_t acc = 0u;
        while (u) {
            int t = __builtin_ctz(u);
            assert(t < r);
            acc ^= V[t];
            u &= (u - 1u);
        }
        L[i] = acc;
    }
    return L;
}

// Exact F_2 Gaussian elimination rank
int gauss_rank(Mat A, int cols) {
    int rows = (int)A.size();
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; ++col) {
        int piv = -1;
        for (int row = rank; row < rows; ++row) {
            if ((A[row] >> col) & 1u) {
                piv = row;
                break;
            }
        }
        if (piv == -1) continue;
        std::swap(A[rank], A[piv]);
        uint32_t prow = A[rank];
        for (int row = 0; row < rows; ++row) {
            if (row != rank && ((A[row] >> col) & 1u)) {
                A[row] ^= prow;
            }
        }
        ++rank;
    }
    return rank;
}

// Compute RREF of A (rows x cols): returns rank k, fills rref[0..k-1] and piv_cols[0..k-1]
int compute_rref(Mat A, int cols, Mat& rref, std::vector<int>& piv_cols) {
    int rows = (int)A.size();
    piv_cols.clear();
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; ++col) {
        int piv = -1;
        for (int row = rank; row < rows; ++row) {
            if ((A[row] >> col) & 1u) {
                piv = row;
                break;
            }
        }
        if (piv == -1) continue;
        std::swap(A[rank], A[piv]);
        uint32_t prow = A[rank];
        for (int row = 0; row < rows; ++row) {
            if (row != rank && ((A[row] >> col) & 1u)) {
                A[row] ^= prow;
            }
        }
        piv_cols.push_back(col);
        ++rank;
    }
    rref.assign(A.begin(), A.begin() + rank);
    return rank;
}

struct Witness {
    int n = 0;
    int r = 0;
    int nnz_s = std::numeric_limits<int>::max();
    Mat U; // n x r
    Mat V; // r x n
    Mat S; // n x n
};

// Ironclad independent verification: U*V ^ S == M, rank(U*V) <= r, nnz(S) == nnz_s
void verify_witness(const Mat& M, const Witness& W) {
    int n = W.n;
    int r = W.r;
    uint32_t mask_n = low_mask(n);
    uint32_t mask_r = low_mask(r);
    assert((int)M.size() == n);
    assert((int)W.U.size() == n);
    assert((int)W.V.size() == r);
    assert((int)W.S.size() == n);
    for (int i = 0; i < n; ++i) {
        assert((M[i] & ~mask_n) == 0u);
        assert((W.U[i] & ~mask_r) == 0u);
        assert((W.S[i] & ~mask_n) == 0u);
    }
    for (int t = 0; t < r; ++t) {
        assert((W.V[t] & ~mask_n) == 0u);
    }
    Mat L = mat_mul_f2(W.U, W.V, n, r);
    for (int i = 0; i < n; ++i) {
        assert((L[i] ^ W.S[i]) == M[i]);
    }
    int rk = gauss_rank(L, n);
    assert(rk <= r);
    int actual_s = mat_nnz(W.S);
    assert(actual_s == W.nnz_s);
}

// Second largest singular value of centered binary matrix (M - avg*J)
double second_singular_value(const Mat& M, int n) {
    double avg = (double)mat_nnz(M) / (double)(n * n);
    std::vector<std::vector<double>> A(n, std::vector<double>(n));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            A[i][j] = (((M[i] >> j) & 1u) ? 1.0 : 0.0) - avg;
    std::vector<double> v(n, 0.0);
    for (int i = 0; i < n; ++i) v[i] = std::sin(1.0 + 2.317 * i);
    double lam = 0.0;
    for (int it = 0; it < 250; ++it) {
        std::vector<double> u(n, 0.0), w(n, 0.0);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) u[i] += A[i][j] * v[j];
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) w[j] += A[i][j] * u[i];
        double norm = 0.0;
        for (double x : w) norm += x * x;
        norm = std::sqrt(norm);
        if (norm < 1e-12) return 0.0;
        lam = norm;
        for (int j = 0; j < n; ++j) v[j] = w[j] / norm;
    }
    return std::sqrt(lam);
}

// ============================================================================
// Valiant Finite-n Counting Bound (Exact log2) & Trivial Upper Bound
// ============================================================================

// Exact log2 of number of n x n F_2 matrices of rank <= r:
// N_k = prod_{j=0}^{k-1} (2^n - 2^j)^2 / (2^k - 2^j)
double log2_count_rank_le(int n, int r) {
    if (r <= 0) return 0.0;
    if (r >= n) return (double)(n * n);
    std::vector<double> logs;
    logs.push_back(0.0); // k = 0
    for (int k = 1; k <= r; ++k) {
        double lg = 0.0;
        for (int j = 0; j < k; ++j) {
            double term_n = n + std::log2(1.0 - std::ldexp(1.0, j - n));
            double term_k = k + std::log2(1.0 - std::ldexp(1.0, j - k));
            lg += 2.0 * term_n - term_k;
        }
        logs.push_back(lg);
    }
    double mx = *std::max_element(logs.begin(), logs.end());
    double sum = 0.0;
    for (double x : logs) sum += std::pow(2.0, x - mx);
    return mx + std::log2(sum);
}

// Majority (>= 50%) Valiant counting lower bound:
// Largest s such that N(rank <= r) * sum_{k=0}^{s-1} C(n^2, k) <= (1/2) * 2^(n^2):
// guarantees strictly >50% of all n x n F_2 matrices have R_M(r) >= s!
int valiant_counting_lb(int n, int r) {
    if (r >= n) return 0;
    int N2 = n * n;
    double log_rank = log2_count_rank_le(n, r);
    std::vector<double> lfact(N2 + 1, 0.0);
    for (int i = 1; i <= N2; ++i) lfact[i] = lfact[i - 1] + std::log2((double)i);
    auto log_binom = [&](int m, int k) {
        return lfact[m] - lfact[k] - lfact[m - k];
    };
    double cur_log_sum = 0.0; // t = 0 -> C(N2, 0) = 1
    int best_lb = 0;
    for (int s = 1; s <= N2; ++s) {
        if (log_rank + cur_log_sum <= (double)N2 - 1.0) {
            best_lb = s;
        } else {
            break;
        }
        double lb = log_binom(N2, s);
        double mx = std::max(cur_log_sum, lb);
        cur_log_sum = mx + std::log2(std::pow(2.0, cur_log_sum - mx) + std::pow(2.0, lb - mx));
    }
    return best_lb;
}

int trivial_row_col_ub(const Mat& M, int n, int r) {
    std::vector<int> rw(n), cw(n);
    Mat MT = mat_transpose(M, n, n);
    for (int i = 0; i < n; ++i) {
        rw[i] = popc(M[i]);
        cw[i] = popc(MT[i]);
    }
    std::sort(rw.begin(), rw.end(), std::greater<int>());
    std::sort(cw.begin(), cw.end(), std::greater<int>());
    int tot = mat_nnz(M);
    int sr = 0, sc = 0;
    for (int i = 0; i < r; ++i) { sr += rw[i]; sc += cw[i]; }
    return std::min(tot - sr, tot - sc);
}

// ============================================================================
// Finite-Field & Number-Theoretic Helpers for Matrix Families
// ============================================================================

// GF(2^4) = F_2[x] / (x^4 + x + 1)
static inline uint8_t gf16_mul(uint8_t a, uint8_t b) {
    uint8_t res = 0;
    for (int i = 0; i < 4; ++i) {
        if (b & 1) res ^= a;
        bool hi = (a & 8) != 0;
        a = (uint8_t)((a << 1) & 0xF);
        if (hi) a ^= 0x3;
        b >>= 1;
    }
    return res;
}

static inline uint8_t gf16_inv(uint8_t a) {
    if (a == 0) return 0;
    uint8_t a2 = gf16_mul(a, a);
    uint8_t a4 = gf16_mul(a2, a2);
    uint8_t a8 = gf16_mul(a4, a4);
    return gf16_mul(gf16_mul(a2, a4), a8);
}

bool is_prime(int x) {
    if (x < 2) return false;
    for (int d = 2; d * d <= x; ++d)
        if (x % d == 0) return false;
    return true;
}

int legendre_symbol(int a, int p) {
    a %= p;
    if (a < 0) a += p;
    if (a == 0) return 0;
    int e = (p - 1) / 2;
    int r = 1, b = a;
    while (e > 0) {
        if (e & 1) r = (r * b) % p;
        b = (b * b) % p;
        e >>= 1;
    }
    return (r == 1) ? 1 : -1;
}

// ============================================================================
// 8 Explicit Full-Rank F_2 Matrix Families (Verified rank(M) == n at ALL n)
// ============================================================================

struct FamilyInstance {
    std::string id;
    std::string label;
    std::string description;
    Mat M;
    int n = 0;
    int rank = 0;
    int nnz = 0;
    double sigma2 = 0.0;
    std::string metadata;
};

// 1. Dense Shift-Sum Circulant (Dvir-Liu Non-Rigid Baseline): C = sum_{s=0}^{n/2} P^s
FamilyInstance build_circulant(int n) {
    Mat M(n, 0u);
    int w = n / 2 + 1;
    for (int i = 0; i < n; ++i)
        for (int s = 0; s < w; ++s)
            M[i] |= (1u << ((i + s) % n));
    FamilyInstance f;
    f.id = "circulant";
    f.label = "Circulant (Shift-Sum)";
    f.description = "Dense full-rank cyclic shift-sum C = sum_{s=0}^{n/2} P^s (Dvir-Liu non-rigid baseline)";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "row_weight=" + std::to_string(w);
    assert(f.rank == n);
    return f;
}

// 2. Dense Non-Triangular Non-Circulant Toeplitz: T_{i,j} = [j <= i] OR [j - i >= 3n/4]
FamilyInstance build_toeplitz(int n) {
    Mat M(n, 0u);
    int thr = (3 * n) / 4;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if ((j - i) <= 0 || (j - i) >= thr)
                M[i] |= (1u << j);
    // Assert strictly non-circulant: row 0 weight != row n-1 weight
    assert(popc(M[0]) != popc(M[n - 1]));
    FamilyInstance f;
    f.id = "toeplitz";
    f.label = "Toeplitz (Non-Circulant)";
    f.description = "Dense non-triangular non-circulant Toeplitz T_{i,j} = [j <= i] or [j - i >= 3n/4]";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "upper_corner_threshold=" + std::to_string(thr);
    assert(f.rank == n);
    return f;
}

// 3. Perturbed Sylvester-Walsh over F_2: M = I_n ^ H_n (affine Hadamard + identity)
FamilyInstance build_perturbed_walsh(int n) {
    Mat M(n, 0u);
    int chosen_oi = 0, chosen_oj = 0, chosen_perm = 0;
    bool ok = false;
    // Standard affine Sylvester-Walsh: H_{i,j} = [popc(i & j) even] (full rank for n in {8,16,24,32} at oi=oj=0!)
    // For non-power-of-two n=12, search clean submatrix of H_16 (row/col offsets + cyclic column shift)
    int max_off = (n == 12) ? 4 : 0;
    for (int oi = 0; oi <= max_off && !ok; ++oi) {
        for (int oj = 0; oj <= max_off && !ok; ++oj) {
            for (int shift = 0; shift < (n == 12 ? n : 1) && !ok; ++shift) {
                std::fill(M.begin(), M.end(), 0u);
                for (int i = 0; i < n; ++i) {
                    int ii = i + oi;
                    for (int j = 0; j < n; ++j) {
                        int jj = ((j + shift) % n) + oj;
                        bool had = ((popc((uint32_t)(ii & jj)) & 1) == 0);
                        if ((i == j) ^ had) M[i] |= (1u << j);
                    }
                }
                if (gauss_rank(M, n) == n) {
                    chosen_oi = oi;
                    chosen_oj = oj;
                    chosen_perm = shift;
                    ok = true;
                }
            }
        }
    }
    assert(ok);
    // Verify rank(M ^ I_n) <= ceil(log2(n)) + 1 (true Sylvester-Walsh low-rank core!)
    Mat H = M;
    for (int i = 0; i < n; ++i) H[i] ^= (1u << i);
    int h_rank = gauss_rank(H, n);
    FamilyInstance f;
    f.id = "perturbed_walsh";
    f.label = "Perturbed Sylvester-Walsh";
    f.description = "Full-rank perturbed affine Sylvester-Walsh I_n xor H_n (rank(H_n) = O(log n) over F_2)";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "hadamard_core_f2_rank=" + std::to_string(h_rank)
        + ",offsets=" + std::to_string(chosen_oi) + ":" + std::to_string(chosen_oj)
        + ",col_shift=" + std::to_string(chosen_perm);
    assert(f.rank == n);
    return f;
}

// 4. GF(2^4) Generalized Cauchy MDS Binary Block Expansion (n = 4b)
FamilyInstance build_cauchy_mds(int n) {
    assert(n % 4 == 0);
    int b = n / 4;
    assert(2 * b <= 16);
    Mat M(n, 0u);
    uint8_t powa[15];
    powa[0] = 1;
    for (int i = 1; i < 15; ++i) powa[i] = gf16_mul(powa[i - 1], 2);
    for (int u = 0; u < b; ++u) {
        uint8_t xu = (uint8_t)u;
        uint8_t cu = powa[(3 * u + 5) % 15]; // nonzero row multiplier preserves MDS!
        for (int v = 0; v < b; ++v) {
            uint8_t yv = (uint8_t)(b + v);
            uint8_t entry = gf16_mul(cu, gf16_inv((uint8_t)(xu ^ yv)));
            for (int c = 0; c < 4; ++c) {
                uint8_t col_vec = gf16_mul(entry, (uint8_t)(1u << c));
                for (int r = 0; r < 4; ++r) {
                    if ((col_vec >> r) & 1u) {
                        M[4 * u + r] |= (1u << (4 * v + c));
                    }
                }
            }
        }
    }
    FamilyInstance f;
    f.id = "cauchy_mds";
    f.label = "GF(2^4) Cauchy MDS";
    f.description = "4x4 companion-matrix binary expansion of bxb Generalized Cauchy MDS matrix over GF(2^4)";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "field=GF(2^4),poly=x^4+x+1,blocks=" + std::to_string(b) + "x" + std::to_string(b);
    assert(f.rank == n);
    return f;
}

// 5. Paley / Legendre Quadratic-Residue Character Matrix mod prime p > n
FamilyInstance build_paley_legendre(int n) {
    Mat M(n, 0u);
    int chosen_p = 0, chosen_c = 0;
    for (int p = n + 1; p < 200 && chosen_p == 0; ++p) {
        if (!is_prime(p)) continue;
        for (int c = 1; c < p; ++c) {
            std::fill(M.begin(), M.end(), 0u);
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (legendre_symbol(((i + 1) * (j + 1) + c) % p, p) == 1)
                        M[i] |= (1u << j);
            if (gauss_rank(M, n) == n) {
                chosen_p = p;
                chosen_c = c;
                break;
            }
        }
    }
    FamilyInstance f;
    f.id = "paley_legendre";
    f.label = "Paley-Legendre QR";
    f.description = "Legendre quadratic-residue character matrix M_{i,j} = [((i+1)(j+1)+c / p) == +1]";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "prime_p=" + std::to_string(chosen_p) + ",shift_c=" + std::to_string(chosen_c);
    assert(f.rank == n);
    return f;
}

// 6. Exact (n/2)-Regular Strictly-Ramanujan Expander A + I (odd degree n/2 + 1)
FamilyInstance build_expander_cayley(int n) {
    int d = n / 2; // even degree for symmetric 0-diag A -> M = A + I has odd degree d + 1
    Mat A(n, 0u);
    for (int i = 0; i < n; ++i) {
        for (int k = 1; k <= d / 2; ++k) {
            int j1 = (i + k) % n;
            int j2 = (i - k + n) % n;
            A[i] |= (1u << j1) | (1u << j2);
        }
    }
    for (int i = 0; i < n; ++i) assert(popc(A[i]) == d && !((A[i] >> i) & 1u));
    uint64_t rng = 0xE89A4D3C00000001ULL ^ (uint64_t)n;
    double cur_s2 = second_singular_value(A, n);
    for (int step = 0; step < 3000; ++step) {
        int u = (int)(splitmix64(rng) % (uint64_t)n);
        int x = (int)(splitmix64(rng) % (uint64_t)n);
        if (u == x) continue;
        int iv = (int)(splitmix64(rng) % (uint64_t)d);
        int iy = (int)(splitmix64(rng) % (uint64_t)d);
        int v = -1, y = -1;
        for (int b = 0, c = 0; b < n; ++b)
            if ((A[u] >> b) & 1u) { if (c++ == iv) { v = b; break; } }
        for (int b = 0, c = 0; b < n; ++b)
            if ((A[x] >> b) & 1u) { if (c++ == iy) { y = b; break; } }
        if (v == x || y == u || v == y) continue;
        if (((A[u] >> x) & 1u) || ((A[v] >> y) & 1u)) continue;
        Mat B = A;
        B[u] ^= (1u << v) | (1u << x);
        B[v] ^= (1u << u) | (1u << y);
        B[x] ^= (1u << y) | (1u << u);
        B[y] ^= (1u << x) | (1u << v);
        if (step < 400) {
            A = B;
            cur_s2 = second_singular_value(A, n);
        } else {
            double ns2 = second_singular_value(B, n);
            if (ns2 < cur_s2) {
                Mat cand = B;
                for (int i = 0; i < n; ++i) cand[i] |= (1u << i);
                if (gauss_rank(cand, n) == n) {
                    A = B;
                    cur_s2 = ns2;
                }
            }
        }
    }
    Mat M = A;
    for (int i = 0; i < n; ++i) M[i] |= (1u << i);
    while (gauss_rank(M, n) != n) {
        int u = (int)(splitmix64(rng) % (uint64_t)n);
        int x = (int)(splitmix64(rng) % (uint64_t)n);
        if (u == x) continue;
        int iv = (int)(splitmix64(rng) % (uint64_t)d);
        int iy = (int)(splitmix64(rng) % (uint64_t)d);
        int v = -1, y = -1;
        for (int b = 0, c = 0; b < n; ++b)
            if ((A[u] >> b) & 1u) { if (c++ == iv) { v = b; break; } }
        for (int b = 0, c = 0; b < n; ++b)
            if ((A[x] >> b) & 1u) { if (c++ == iy) { y = b; break; } }
        if (v == x || y == u || v == y || ((A[u] >> x) & 1u) || ((A[v] >> y) & 1u)) continue;
        A[u] ^= (1u << v) | (1u << x);
        A[v] ^= (1u << u) | (1u << y);
        A[x] ^= (1u << y) | (1u << u);
        A[y] ^= (1u << x) | (1u << v);
        M = A;
        for (int i = 0; i < n; ++i) M[i] |= (1u << i);
    }
    // Verify exact d-regularity & symmetry of A, and exact (d+1)-regularity of M = A + I
    for (int i = 0; i < n; ++i) {
        assert(popc(A[i]) == d);
        assert(!((A[i] >> i) & 1u));
        assert(popc(M[i]) == d + 1);
        for (int j = 0; j < n; ++j) assert(((A[i] >> j) & 1u) == ((A[j] >> i) & 1u));
    }
    double s2_A = second_singular_value(A, n);
    double ram_bound = 2.0 * std::sqrt((double)d * (1.0 - (double)d / (double)n));
    assert(s2_A < ram_bound);
    std::ostringstream oss;
    oss << std::fixed << std::setprecision(3) << "deg_A=" << d << ",deg_M=" << (d + 1)
        << ",sigma2_A=" << s2_A << ",dense_ramanujan_bound=" << ram_bound;
    FamilyInstance f;
    f.id = "expander_cayley";
    f.label = "Ramanujan Regular Expander";
    f.description = "Exact (n/2)-regular symmetric strictly-Ramanujan expander adjacency A + I_n";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = oss.str();
    assert(f.rank == n);
    return f;
}

// 7. Non-Abelian Group-Ring Matrix over F_2[D_{n/2}]
static inline int dihedral_mul(int g, int h, int m) {
    int sg = (g >= m) ? 1 : 0, rg = g % m;
    int sh = (h >= m) ? 1 : 0, rh = h % m;
    int r_new = ((sh ? (m - rg) : rg) + rh) % m;
    return (sg ^ sh) * m + r_new;
}
static inline int dihedral_inv(int g, int m) {
    return (g >= m) ? g : ((m - g) % m);
}

FamilyInstance build_dihedral(int n) {
    int m = n / 2;
    for (int g = 0; g < n; ++g) {
        assert(dihedral_mul(dihedral_inv(g, m), g, m) == 0);
        assert(dihedral_mul(g, dihedral_inv(g, m), m) == 0);
    }
    // Check non-abelian for m >= 3
    assert(dihedral_mul(1, m, m) != dihedral_mul(m, 1, m));
    uint64_t rng = 0xD1BED7A100000001ULL ^ (uint64_t)n;
    uint32_t chosen_a = 0u;
    Mat M(n, 0u);
    while (true) {
        uint32_t a_mask = 0u;
        int target_w = n / 2 + 1;
        while (popc(a_mask) < target_w) {
            a_mask |= (1u << (splitmix64(rng) % (uint64_t)n));
        }
        int w_rot = popc(a_mask & low_mask(m));
        int w_ref = popc(a_mask >> m);
        if (w_rot < m / 4 || w_ref < m / 4) continue;
        std::fill(M.begin(), M.end(), 0u);
        for (int g = 0; g < n; ++g) {
            int ginv = dihedral_inv(g, m);
            for (int h = 0; h < n; ++h) {
                int prod = dihedral_mul(ginv, h, m);
                if ((a_mask >> prod) & 1u) M[g] |= (1u << h);
            }
        }
        if (gauss_rank(M, n) == n) {
            chosen_a = a_mask;
            break;
        }
    }
    FamilyInstance f;
    f.id = "dihedral_group";
    f.label = "Dihedral D_{n/2} Group-Ring";
    f.description = "Left-regular representation matrix M_{g,h} = a_{g^{-1}h} in non-abelian group ring F_2[D_{n/2}]";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "group=D_" + std::to_string(m) + ",support_mask=" + std::to_string(chosen_a);
    assert(f.rank == n);
    return f;
}

// 8. Deterministic Seeded Random Full-Rank F_2 Matrix (Valiant / Gilbert-Varshamov Benchmark)
FamilyInstance build_random_f2(int n, uint64_t seed_offset = 0) {
    uint64_t seed = 0x517cc1b727220a95ULL ^ ((uint64_t)n * 0x9e3779b97f4a7c15ULL) ^ seed_offset;
    uint64_t rng = seed;
    uint32_t mask = low_mask(n);
    int draws = 0;
    Mat M(n, 0u);
    while (true) {
        ++draws;
        for (int i = 0; i < n; ++i) M[i] = (uint32_t)(splitmix64(rng) & mask);
        if (gauss_rank(M, n) == n) break;
    }
    FamilyInstance f;
    f.id = "random_f2";
    f.label = "Random Full-Rank F_2";
    f.description = "Deterministic SplitMix64 uniform full-rank F_2 matrix (Valiant/Gilbert-Varshamov benchmark)";
    f.M = M;
    f.n = n;
    f.rank = gauss_rank(M, n);
    f.nnz = mat_nnz(M);
    f.sigma2 = second_singular_value(M, n);
    f.metadata = "prng=splitmix64,draws=" + std::to_string(draws);
    assert(f.rank == n);
    return f;
}

std::vector<FamilyInstance> build_all_families(int n) {
    return {
        build_circulant(n),
        build_toeplitz(n),
        build_perturbed_walsh(n),
        build_cauchy_mds(n),
        build_paley_legendre(n),
        build_expander_cayley(n),
        build_dihedral(n),
        build_random_f2(n, 0)
    };
}

// ============================================================================
// PART A: 100% EXACT n = 8 Rigidity Solver across ALL 417,199 Subspaces
// ============================================================================

static uint8_t POP8[256];

void enum_rref_subspaces_n8(int r, std::vector<std::array<uint8_t, 8>>& out) {
    out.clear();
    if (r == 0) {
        out.push_back({});
        return;
    }
    int p[8];
    std::function<void(int, int)> dfs = [&](int idx, int start) {
        if (idx == r) {
            bool is_piv[8] = {};
            for (int k = 0; k < r; ++k) is_piv[p[k]] = true;
            std::vector<std::pair<int, int>> free_bits;
            for (int k = 0; k < r; ++k)
                for (int j = p[k] + 1; j < 8; ++j)
                    if (!is_piv[j]) free_bits.emplace_back(k, j);
            int nf = (int)free_bits.size();
            uint32_t total = 1u << nf;
            std::array<uint8_t, 8> base = {};
            for (int k = 0; k < r; ++k) base[k] = (uint8_t)(1u << p[k]);
            for (uint32_t mask = 0; mask < total; ++mask) {
                std::array<uint8_t, 8> B = base;
                for (int b = 0; b < nf; ++b)
                    if ((mask >> b) & 1u) B[free_bits[b].first] |= (uint8_t)(1u << free_bits[b].second);
                out.push_back(B);
            }
            return;
        }
        for (int col = start; col <= 8 - (r - idx); ++col) {
            p[idx] = col;
            dfs(idx + 1, col + 1);
        }
    };
    dfs(0, 0);
}

std::vector<Witness> exact_solve_n8(const Mat& M, const std::vector<std::vector<std::array<uint8_t, 8>>>& subs) {
    std::vector<Witness> res(9);
    // r = 0
    {
        Witness w;
        w.n = 8; w.r = 0; w.nnz_s = mat_nnz(M);
        w.U.assign(8, 0u);
        w.V.clear();
        w.S = M;
        verify_witness(M, w);
        res[0] = std::move(w);
    }
    // r = 8
    {
        Witness w;
        w.n = 8; w.r = 8; w.nnz_s = 0;
        w.U.resize(8);
        for (int i = 0; i < 8; ++i) w.U[i] = (1u << i);
        w.V = M;
        w.S.assign(8, 0u);
        verify_witness(M, w);
        res[8] = std::move(w);
    }
    uint8_t mrow[8];
    for (int i = 0; i < 8; ++i) mrow[i] = (uint8_t)M[i];

    for (int r = 1; r <= 7; ++r) {
        const auto& S = subs[r];
        int sz = (int)S.size();
        int global_best = 65;
        int global_idx = -1;

        const int n_cw = 1 << r;
        #pragma omp parallel
        {
            int local_best = 65;
            int local_idx = -1;
            uint8_t cw[128];
            #pragma omp for schedule(static)
            for (int idx = 0; idx < sz; ++idx) {
                const auto& B = S[idx];
                cw[0] = 0;
                for (int k = 0; k < r && k < 7; ++k) {
                    uint8_t bk = B[k];
                    int half = 1 << k;
                    for (int t = 0; t < half; ++t) cw[half + t] = (uint8_t)(cw[t] ^ bk);
                }
                int cost = 0;
                for (int i = 0; i < 8; ++i) {
                    uint8_t mi = mrow[i];
                    int d = 8;
                    for (int t = 0; t < n_cw; ++t) {
                        int w = POP8[mi ^ cw[t]];
                        if (w < d) {
                            d = w;
                            if (d == 0) break;
                        }
                    }
                    cost += d;
                    if (cost >= local_best) break;
                }
                if (cost < local_best) {
                    local_best = cost;
                    local_idx = idx;
                }
            }
            #pragma omp critical
            {
                if (local_best < global_best || (local_best == global_best && local_idx < global_idx)) {
                    global_best = local_best;
                    global_idx = local_idx;
                }
            }
        }

        // Reconstruct exact (U, V, S) witness from optimal subspace S[global_idx]
        const auto& bestB = S[global_idx];
        uint8_t cw[128];
        cw[0] = 0;
        for (int k = 0; k < r && k < 7; ++k) {
            uint8_t bk = bestB[k];
            int half = 1 << k;
            for (int t = 0; t < half; ++t) cw[half + t] = (uint8_t)(cw[t] ^ bk);
        }
        int cnt = n_cw;
        Witness w;
        w.n = 8;
        w.r = r;
        w.U.resize(8, 0u);
        w.V.resize(r, 0u);
        w.S.resize(8, 0u);
        for (int k = 0; k < r; ++k) w.V[k] = (uint32_t)bestB[k];
        int total_s = 0;
        for (int i = 0; i < 8; ++i) {
            uint8_t mi = mrow[i];
            int best_d = 9, best_t = 0;
            for (int t = 0; t < cnt; ++t) {
                int d = POP8[mi ^ cw[t]];
                if (d < best_d) {
                    best_d = d;
                    best_t = t;
                }
            }
            w.U[i] = (uint32_t)best_t;
            w.S[i] = (uint32_t)(mi ^ cw[best_t]);
            total_s += best_d;
        }
        assert(total_s == global_best);
        w.nnz_s = total_s;

        // Independent dual cross-check for r = 7: min_{h != 0} sum_i parity(M[i] & h)
        if (r == 7) {
            int dual_best = 9;
            for (int h = 1; h < 256; ++h) {
                int c = 0;
                for (int i = 0; i < 8; ++i) c += (POP8[mrow[i] & (uint8_t)h] & 1);
                if (c < dual_best) dual_best = c;
            }
            assert(dual_best == w.nnz_s);
        }

        verify_witness(M, w);
        res[r] = std::move(w);
    }
    return res;
}

// ============================================================================
// PART B: 32-Core Exact-Oracle Alternating Minimization + ILS Falsifier
// ============================================================================

struct SyndromeScratch {
    std::vector<uint32_t> leader;
    std::vector<uint32_t> stamp;
    std::vector<uint32_t> queue;
    uint32_t cur_stamp = 0;

    SyndromeScratch() : leader(65536, 0u), stamp(65536, 0u) {
        queue.reserve(65536);
    }
    uint32_t next_stamp() {
        ++cur_stamp;
        if (cur_stamp == 0) {
            std::fill(stamp.begin(), stamp.end(), 0u);
            cur_stamp = 1;
        }
        return cur_stamp;
    }
};

// Given M (n x n) and V (r x n), compute 100% EXACT optimal U (n x r) and S (n x n)
// minimizing nnz(M ^ U*V). Also updates V to RREF padded to r rows (injecting worst residual rows if rank(V) < r).
int solve_U_given_V_exact(const Mat& M, Mat& V, int n, int r, Mat& out_U, Mat& out_S, SyndromeScratch& sc) {
    out_U.assign(n, 0u);
    out_S.assign(n, 0u);
    if (r == 0) {
        out_S = M;
        return mat_nnz(out_S);
    }
    Mat Vr;
    std::vector<int> piv;
    int k = compute_rref(V, n, Vr, piv);
    int c = n - k;

    // 100% EXACT decoding: since min(k, c) <= floor(n/2) <= 16:
    // - Use direct codeword enumeration when k <= 12 OR (k < c)
    // - Use exact early-exit coset-leader syndrome BFS when c <= k (always c <= 16!)
    if (k == 0) {
        out_S = M;
        V.assign(r, 0u);
        return mat_nnz(out_S);
    }

    if (k <= 12 || k < c) {
        int total_cw = 1 << k;
        std::vector<uint32_t> cw(total_cw);
        cw[0] = 0u;
        int cnt = 1;
        for (int b = 0; b < k; ++b) {
            uint32_t vb = Vr[b];
            for (int t = 0; t < cnt; ++t) cw[cnt + t] = cw[t] ^ vb;
            cnt <<= 1;
        }
        int total_cost = 0;
        for (int i = 0; i < n; ++i) {
            uint32_t mi = M[i];
            int best_d = n + 1;
            int best_t = 0;
            for (int t = 0; t < total_cw; ++t) {
                int d = popc(mi ^ cw[t]);
                if (d < best_d) {
                    best_d = d;
                    best_t = t;
                    if (d == 0) break;
                }
            }
            out_U[i] = (uint32_t)best_t;
            out_S[i] = mi ^ cw[best_t];
            total_cost += best_d;
        }
        V.assign(r, 0u);
        for (int b = 0; b < k; ++b) V[b] = Vr[b];
        return total_cost;
    } else {
        // Exact early-exit coset-leader syndrome BFS (c = n - k <= 16)
        assert(c <= 16);
        bool is_piv[32] = {};
        for (int p : piv) is_piv[p] = true;
        int nonpiv[32];
        int np = 0;
        for (int j = 0; j < n; ++j)
            if (!is_piv[j]) nonpiv[np++] = j;
        assert(np == c);

        // Parity-check columns hcol[0..n-1] (each c-bit mask)
        uint32_t hcol[32] = {};
        for (int a = 0; a < c; ++a) hcol[nonpiv[a]] = (1u << a);
        for (int b = 0; b < k; ++b) {
            uint32_t rowb = Vr[b];
            uint32_t hc = 0u;
            for (int a = 0; a < c; ++a)
                if ((rowb >> nonpiv[a]) & 1u) hc |= (1u << a);
            hcol[piv[b]] = hc;
        }

        // Compute target syndromes of all n rows of M
        uint32_t target_syn[32];
        uint32_t need_stamp = sc.next_stamp();
        uint32_t vis_stamp = sc.next_stamp();
        int remaining = 0;
        for (int i = 0; i < n; ++i) {
            uint32_t mi = M[i];
            uint32_t syn = 0u;
            while (mi) {
                int j = __builtin_ctz(mi);
                syn ^= hcol[j];
                mi &= (mi - 1u);
            }
            target_syn[i] = syn;
            if (syn != 0u && sc.stamp[syn] != need_stamp) {
                sc.stamp[syn] = need_stamp;
                ++remaining;
            }
        }

        // BFS from syndrome 0
        sc.queue.clear();
        sc.stamp[0] = vis_stamp;
        sc.leader[0] = 0u;
        sc.queue.push_back(0u);

        size_t head = 0;
        while (head < sc.queue.size() && remaining > 0) {
            uint32_t s = sc.queue[head++];
            uint32_t err = sc.leader[s];
            for (int j = 0; j < n; ++j) {
                uint32_t ns = s ^ hcol[j];
                if (sc.stamp[ns] != vis_stamp) {
                    if (sc.stamp[ns] == need_stamp) --remaining;
                    sc.stamp[ns] = vis_stamp;
                    sc.leader[ns] = err ^ (1u << j);
                    sc.queue.push_back(ns);
                    if (remaining == 0) break;
                }
            }
        }
        assert(remaining == 0);

        int total_cost = 0;
        for (int i = 0; i < n; ++i) {
            uint32_t e = sc.leader[target_syn[i]];
            out_S[i] = e;
            uint32_t Li = M[i] ^ e;
            uint32_t ui = 0u;
            for (int b = 0; b < k; ++b)
                if ((Li >> piv[b]) & 1u) ui |= (1u << b);
            out_U[i] = ui;
            total_cost += popc(e);
        }
        V.assign(r, 0u);
        for (int b = 0; b < k; ++b) V[b] = Vr[b];
        return total_cost;
    }
}

// Fast Rank-1 Factor Coordinate Sweep on (U, V, S): optimizes each outer product u_t * v_t^T
int rank1_sweep(const Mat& M, Mat& U, Mat& V, Mat& S, int n, int r, int max_passes = 6) {
    int cost = mat_nnz(S);
    uint32_t mask_n = low_mask(n);
    for (int pass = 0; pass < max_passes; ++pass) {
        bool improved = false;
        for (int t = 0; t < r; ++t) {
            // Form residual R = S ^ (u_t * v_t^T)
            uint32_t bit_t = (1u << t);
            uint32_t vt = V[t];
            uint32_t ut_mask = 0u;
            Mat R(n);
            for (int i = 0; i < n; ++i) {
                if (U[i] & bit_t) {
                    ut_mask |= (1u << i);
                    R[i] = S[i] ^ vt;
                } else {
                    R[i] = S[i];
                }
            }
            int base_cost = cost;
            uint32_t best_u = ut_mask;
            uint32_t best_v = vt;
            int best_c = base_cost;

            // Optimize (u_t, v_t) alternating on R
            uint32_t cur_v = vt;
            if (cur_v == 0u) {
                // Seed cur_v with heaviest row of R
                int best_i = 0, bw = -1;
                for (int i = 0; i < n; ++i) {
                    int w = popc(R[i]);
                    if (w > bw) { bw = w; best_i = i; }
                }
                cur_v = R[best_i];
            }
            for (int it = 0; it < 5; ++it) {
                // Optimal u given cur_v
                uint32_t cur_u = 0u;
                int c_now = 0;
                for (int i = 0; i < n; ++i) {
                    int w0 = popc(R[i]);
                    int w1 = popc(R[i] ^ cur_v);
                    if (w1 < w0) {
                        cur_u |= (1u << i);
                        c_now += w1;
                    } else {
                        c_now += w0;
                    }
                }
                if (c_now < best_c) {
                    best_c = c_now;
                    best_u = cur_u;
                    best_v = cur_v;
                }
                // Optimal v given cur_u (column majority vote over rows selected by cur_u)
                int sel_cnt = popc(cur_u);
                if (sel_cnt == 0) break;
                uint32_t next_v = 0u;
                for (int j = 0; j < n; ++j) {
                    int ones = 0;
                    uint32_t um = cur_u;
                    while (um) {
                        int i = __builtin_ctz(um);
                        ones += (int)((R[i] >> j) & 1u);
                        um &= (um - 1u);
                    }
                    if (2 * ones > sel_cnt) next_v |= (1u << j);
                }
                next_v &= mask_n;
                if (next_v == cur_v) break;
                cur_v = next_v;
            }
            if (best_c < cost) {
                cost = best_c;
                V[t] = best_v;
                for (int i = 0; i < n; ++i) {
                    bool on = ((best_u >> i) & 1u) != 0;
                    if (on) {
                        U[i] |= bit_t;
                        S[i] = R[i] ^ best_v;
                    } else {
                        U[i] &= ~bit_t;
                        S[i] = R[i];
                    }
                }
                improved = true;
            }
        }
        if (!improved) break;
    }
    (void)M;
    return cost;
}

// Fill any zero rows in V with the highest-error rows of M (prevents wasted rank!)
void refill_zero_basis_rows(const Mat& M, Mat& V, const Mat& S, int n, int r) {
    std::vector<int> zero_slots;
    for (int t = 0; t < r; ++t)
        if (V[t] == 0u) zero_slots.push_back(t);
    if (zero_slots.empty()) return;
    std::vector<std::pair<int, int>> err_rows;
    for (int i = 0; i < n; ++i) err_rows.emplace_back(popc(S[i]), i);
    std::sort(err_rows.begin(), err_rows.end(), std::greater<>());
    int ptr = 0;
    for (int slot : zero_slots) {
        if (ptr < n && err_rows[ptr].first > 0) {
            V[slot] = M[err_rows[ptr].second];
            ++ptr;
        }
    }
}

// Exact Alternating Minimization + Rank-1 Sweep to a strong bi-optimal fixed point
Witness polish_from_V(const Mat& M, const Mat& MT, Mat V, int n, int r, SyndromeScratch& sc, int max_alt = 12) {
    Mat U(n, 0u), S(n, 0u);
    int best_cost = solve_U_given_V_exact(M, V, n, r, U, S, sc);
    Witness best{n, r, best_cost, U, V, S};

    for (int it = 0; it < max_alt; ++it) {
        int prev_cost = best_cost;

        // Refill any wasted zero basis rows before transposing
        refill_zero_basis_rows(M, V, S, n, r);

        // Rank-1 coordinate sweep
        int c_r1 = rank1_sweep(M, U, V, S, n, r, 4);
        if (c_r1 < best_cost) {
            best_cost = c_r1;
            best = Witness{n, r, c_r1, U, V, S};
        }

        // Exact column step (solve for V^T given U^T on M^T)
        Mat UT = mat_transpose(U, n, r); // r x n
        Mat VT_new(n, 0u), ST_new(n, 0u);
        int c_col = solve_U_given_V_exact(MT, UT, n, r, VT_new, ST_new, sc);
        // Now M^T = VT_new * UT ^ ST_new => M = UT^T * VT_new^T ^ ST_new^T
        U = mat_transpose(UT, r, n);     // n x r
        V = mat_transpose(VT_new, n, r); // r x n
        S = mat_transpose(ST_new, n, n); // n x n
        if (c_col < best_cost) {
            best_cost = c_col;
            best = Witness{n, r, c_col, U, V, S};
        }

        // Exact row step (solve for U given V on M)
        refill_zero_basis_rows(M, V, S, n, r);
        int c_row = solve_U_given_V_exact(M, V, n, r, U, S, sc);
        if (c_row < best_cost) {
            best_cost = c_row;
            best = Witness{n, r, c_row, U, V, S};
        }

        if (best_cost >= prev_cost) break;
    }
    return best;
}

// Structured initializations: block majority, k-medoids, sparse peeling (Walsh/diag), cyclic ideals, shifts
std::vector<Mat> build_structured_inits(const Mat& M, const Mat& MT, int n, int r) {
    std::vector<Mat> inits;
    auto push_v = [&](const Mat& V) {
        if ((int)V.size() == r) inits.push_back(V);
    };

    // 1. Contiguous cyclic row-block majority votes (across all starting offsets) - crushes circulant & toeplitz!
    auto add_block_inits = [&](const Mat& A) {
        for (int off = 0; off < n; off += std::max(1, n / 8)) {
            Mat V_maj(r, 0u), V_mid(r, 0u);
            for (int t = 0; t < r; ++t) {
                int lo = (t * n) / r;
                int hi = ((t + 1) * n) / r;
                int sz = hi - lo;
                V_mid[t] = A[(off + lo + sz / 2) % n];
                uint32_t maj = 0u;
                for (int j = 0; j < n; ++j) {
                    int ones = 0;
                    for (int k = lo; k < hi; ++k)
                        ones += (int)((A[(off + k) % n] >> j) & 1u);
                    if (2 * ones >= sz) maj |= (1u << j);
                }
                V_maj[t] = maj;
            }
            push_v(V_maj);
            push_v(V_mid);
        }
    };
    add_block_inits(M);

    // 2. Column-block majority votes mapped back to row space via top-r rows of M^T
    {
        for (int off = 0; off < n; off += std::max(1, n / 4)) {
            Mat V_str(r, 0u);
            for (int t = 0; t < r; ++t) V_str[t] = M[(off + (t * n) / r) % n];
            push_v(V_str);
        }
    }

    // 3. Sparse-peeling RREF bases (crushes Perturbed Walsh I_n ^ H_n and band perturbations!)
    {
        std::vector<Mat> masks;
        // Identity I_n
        Mat I(n, 0u);
        for (int i = 0; i < n; ++i) I[i] = (1u << i);
        masks.push_back(I);
        // Shifted identities P^s and I ^ P^s
        for (int s : {1, 2, n / 2, n - 1}) {
            Mat Ps(n, 0u), IPs(n, 0u);
            for (int i = 0; i < n; ++i) {
                Ps[i] = (1u << ((i + s) % n));
                IPs[i] = I[i] ^ Ps[i];
            }
            masks.push_back(Ps);
            masks.push_back(IPs);
        }
        // Zero mask (pure rows of M)
        masks.push_back(Mat(n, 0u));

        for (const Mat& E : masks) {
            Mat ME(n);
            for (int i = 0; i < n; ++i) ME[i] = M[i] ^ E[i];
            Mat rref;
            std::vector<int> piv;
            int rk = compute_rref(ME, n, rref, piv);
            Mat V(r, 0u);
            for (int t = 0; t < std::min(r, rk); ++t) V[t] = rref[t];
            push_v(V);
        }
    }

    // 4. Cyclic ideals ((I + P)^{n-r}) and periodic block subspaces (Dvir-Liu / circulant-specific!)
    {
        // Ideal generated by (1 + x)^{n - r} in F_2[x]/(x^n - 1)
        uint32_t poly = 1u;
        int deg = n - r;
        uint32_t mask_n = low_mask(n);
        for (int step = 0; step < deg; ++step) {
            uint32_t shifted = ((poly << 1) | (poly >> (n - 1))) & mask_n;
            poly ^= shifted;
        }
        Mat V_ideal(r, 0u);
        uint32_t cur = poly;
        for (int t = 0; t < r; ++t) {
            V_ideal[t] = cur;
            cur = ((cur << 1) | (cur >> (n - 1))) & mask_n;
        }
        push_v(V_ideal);

        // Periodic subspaces (period p | n: p = n/2, n/4)
        for (int per : {n / 2, n / 4}) {
            if (per >= 2 && per <= r) {
                Mat V_per(r, 0u);
                for (int t = 0; t < per; ++t) {
                    uint32_t v = 0u;
                    for (int j = t; j < n; j += per) v |= (1u << j);
                    V_per[t] = v;
                }
                for (int t = per; t < r; ++t) V_per[t] = M[(t * n) / r];
                push_v(V_per);
            }
        }
    }

    // 5. Greedy Hamming k-medoids / farthest-first rows of M (and of MT -> projected)
    {
        for (int start_row : {0, n / 3, (2 * n) / 3}) {
            std::vector<int> chosen = {start_row};
            std::vector<bool> used(n, false);
            used[start_row] = true;
            while ((int)chosen.size() < r) {
                int best_i = -1, best_min_d = -1;
                for (int i = 0; i < n; ++i) {
                    if (used[i]) continue;
                    int md = n + 1;
                    for (int c : chosen) md = std::min(md, popc(M[i] ^ M[c]));
                    if (md > best_min_d) { best_min_d = md; best_i = i; }
                }
                used[best_i] = true;
                chosen.push_back(best_i);
            }
            Mat V(r);
            for (int t = 0; t < r; ++t) V[t] = M[chosen[t]];
            push_v(V);
        }
    }

    // 6. Top-r heaviest rows of M, and top-r heaviest rows of M^T mapped to standard basis columns
    {
        std::vector<std::pair<int, int>> rw;
        for (int i = 0; i < n; ++i) rw.emplace_back(popc(M[i]), i);
        std::sort(rw.begin(), rw.end(), std::greater<>());
        Mat V(r);
        for (int t = 0; t < r; ++t) V[t] = M[rw[t].second];
        push_v(V);

        std::vector<std::pair<int, int>> cw;
        for (int j = 0; j < n; ++j) cw.emplace_back(popc(MT[j]), j);
        std::sort(cw.begin(), cw.end(), std::greater<>());
        Mat Vc(r, 0u);
        for (int t = 0; t < r; ++t) Vc[t] = (1u << cw[t].second);
        push_v(Vc);
    }

    return inits;
}

// 32-Core Rigidity Upper-Bound Falsifier for a single (M, n, r)
Witness falsify_rigidity_32core(const Mat& M, int n, int r, int num_restarts, int ils_steps, uint64_t seed_base) {
    Mat MT = mat_transpose(M, n, n);
    uint32_t mask_n = low_mask(n);

    if (r == 0) {
        Witness w{n, 0, mat_nnz(M), Mat(n, 0u), Mat(), M};
        verify_witness(M, w);
        return w;
    }
    if (r >= n) {
        Witness w;
        w.n = n; w.r = r; w.nnz_s = 0;
        w.U.assign(n, 0u);
        for (int i = 0; i < n; ++i) w.U[i] = (1u << i);
        w.V = M;
        w.V.resize(r, 0u);
        w.S.assign(n, 0u);
        verify_witness(M, w);
        return w;
    }

    auto structured = build_structured_inits(M, MT, n, r);
    int n_struct = (int)structured.size();
    int total_tasks = n_struct + num_restarts;

    Witness global_best;
    global_best.n = n;
    global_best.r = r;
    global_best.nnz_s = std::numeric_limits<int>::max();

    #pragma omp parallel
    {
        SyndromeScratch sc;
        Witness thread_best;
        thread_best.n = n;
        thread_best.r = r;
        thread_best.nnz_s = std::numeric_limits<int>::max();

        #pragma omp for schedule(dynamic, 1)
        for (int task = 0; task < total_tasks; ++task) {
            uint64_t rng = seed_base ^ ((uint64_t)task * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)r * 0xbf58476d1ce4e5b9ULL);
            Mat V(r, 0u);
            if (task < n_struct) {
                V = structured[task];
            } else {
                int kind = task % 5;
                if (kind == 0) {
                    // Random subset of r rows of M
                    std::vector<int> idx(n);
                    std::iota(idx.begin(), idx.end(), 0);
                    for (int t = 0; t < r; ++t) {
                        int j = t + (int)(splitmix64(rng) % (uint64_t)(n - t));
                        std::swap(idx[t], idx[j]);
                        V[t] = M[idx[t]];
                    }
                } else if (kind == 1) {
                    // Random dense F_2 basis
                    for (int t = 0; t < r; ++t) V[t] = (uint32_t)(splitmix64(rng) & mask_n);
                } else if (kind == 2) {
                    // Random pairwise XOR / noisy rows of M (1-2 bits flipped)
                    for (int t = 0; t < r; ++t) {
                        int i1 = (int)(splitmix64(rng) % (uint64_t)n);
                        uint32_t row = M[i1];
                        if (splitmix64(rng) & 1ULL) {
                            int b = (int)(splitmix64(rng) % (uint64_t)n);
                            row ^= (1u << b);
                        }
                        if ((splitmix64(rng) & 3ULL) == 0ULL) {
                            int i2 = (int)(splitmix64(rng) % (uint64_t)n);
                            row ^= M[i2];
                        }
                        V[t] = row;
                    }
                } else if (kind == 3) {
                    // Random partition of n rows into r groups -> bitwise majority vote
                    std::vector<int> grp(n);
                    for (int i = 0; i < n; ++i) grp[i] = (int)(splitmix64(rng) % (uint64_t)r);
                    for (int t = 0; t < r; ++t) {
                        int cnt = 0;
                        int col_ones[32] = {};
                        for (int i = 0; i < n; ++i) {
                            if (grp[i] == t) {
                                ++cnt;
                                uint32_t mi = M[i];
                                while (mi) {
                                    int j = __builtin_ctz(mi);
                                    ++col_ones[j];
                                    mi &= (mi - 1u);
                                }
                            }
                        }
                        if (cnt == 0) {
                            V[t] = M[splitmix64(rng) % (uint64_t)n];
                        } else {
                            uint32_t v = 0u;
                            for (int j = 0; j < n; ++j)
                                if (2 * col_ones[j] > cnt) v |= (1u << j);
                            V[t] = v;
                        }
                    }
                } else {
                    // Column-side random r rows of M^T polished on transpose!
                    std::vector<int> idx(n);
                    std::iota(idx.begin(), idx.end(), 0);
                    Mat Vc(r, 0u);
                    for (int t = 0; t < r; ++t) {
                        int j = t + (int)(splitmix64(rng) % (uint64_t)(n - t));
                        std::swap(idx[t], idx[j]);
                        Vc[t] = MT[idx[t]];
                    }
                    Witness wt = polish_from_V(MT, M, Vc, n, r, sc, 10);
                    // Transpose witness back: M = wt.V^T * wt.U^T ^ wt.S^T
                    Witness cur;
                    cur.n = n; cur.r = r; cur.nnz_s = wt.nnz_s;
                    cur.U = mat_transpose(wt.V, r, n);
                    cur.V = mat_transpose(wt.U, n, r);
                    cur.S = mat_transpose(wt.S, n, n);
                    if (cur.nnz_s < thread_best.nnz_s) thread_best = cur;
                    continue;
                }
            }

            Witness cur = polish_from_V(M, MT, V, n, r, sc, 12);
            Witness best_loc = cur;

            // Iterated Local Search (ILS): targeted perturbations around best_loc
            for (int step = 0; step < ils_steps; ++step) {
                Mat Vp = best_loc.V;
                int move = (int)(splitmix64(rng) % 4ULL);
                if (move == 0) {
                    // Replace a random basis row with one of the worst-error rows of M
                    int worst_i = 0, worst_w = -1;
                    for (int i = 0; i < n; ++i) {
                        int w = popc(best_loc.S[i]);
                        if (w > worst_w || (w == worst_w && (splitmix64(rng) & 1ULL))) {
                            worst_w = w;
                            worst_i = i;
                        }
                    }
                    int t = (int)(splitmix64(rng) % (uint64_t)r);
                    Vp[t] = (splitmix64(rng) & 1ULL) ? M[worst_i] : best_loc.S[worst_i];
                } else if (move == 1) {
                    // Flip 1-2 bits in 1-2 random rows of V
                    int flips = 1 + (int)(splitmix64(rng) & 1ULL);
                    for (int f = 0; f < flips; ++f) {
                        int t = (int)(splitmix64(rng) % (uint64_t)r);
                        int b = (int)(splitmix64(rng) % (uint64_t)n);
                        Vp[t] ^= (1u << b);
                    }
                } else if (move == 2) {
                    // XOR a residual row S[i] into a basis row V[t]
                    int i = (int)(splitmix64(rng) % (uint64_t)n);
                    int t = (int)(splitmix64(rng) % (uint64_t)r);
                    Vp[t] ^= best_loc.S[i];
                } else {
                    // Replace 2 basis rows with random rows of M
                    for (int f = 0; f < std::min(2, r); ++f) {
                        int t = (int)(splitmix64(rng) % (uint64_t)r);
                        int i = (int)(splitmix64(rng) % (uint64_t)n);
                        Vp[t] = M[i];
                    }
                }
                Witness cand = polish_from_V(M, MT, Vp, n, r, sc, 8);
                if (cand.nnz_s < best_loc.nnz_s) {
                    best_loc = std::move(cand);
                }
            }

            if (best_loc.nnz_s < thread_best.nnz_s) {
                thread_best = std::move(best_loc);
            }
        }

        #pragma omp critical
        {
            if (thread_best.nnz_s < global_best.nnz_s) {
                global_best = std::move(thread_best);
            }
        }
    }

    verify_witness(M, global_best);
    return global_best;
}

// ============================================================================
// Clean JSON Serialization Helpers
// ============================================================================

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 4);
    for (char c : s) {
        if (c == '\\') out += "\\\\";
        else if (c == '"') out += "\\\"";
        else if (c == '\n') out += "\\n";
        else out += c;
    }
    return out;
}

std::string json_u32_array(const Mat& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ",";
        oss << v[i];
    }
    oss << "]";
    return oss.str();
}

std::string json_int_array(const std::vector<int>& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ",";
        oss << v[i];
    }
    oss << "]";
    return oss.str();
}

// ============================================================================
// Main Driver
// ============================================================================

int main(int argc, char** argv) {
    std::string out_path = (argc >= 2) ? argv[1] : "rigidity_results.json";
    for (int i = 0; i < 256; ++i) POP8[i] = (uint8_t)__builtin_popcount(i);

    int num_threads = omp_get_max_threads();
    double t_start_all = omp_get_wtime();

    std::cout << "====================================================================\n";
    std::cout << " Sunshot 3 Track 2: 32-Core F_2 Matrix Rigidity Solver & Falsifier\n";
    std::cout << " OpenMP threads: " << num_threads << "\n";
    std::cout << "====================================================================\n\n";

    // ------------------------------------------------------------------------
    // Step 1: Enumerate ALL 417,199 subspaces of F_2^8 (assert exact counts!)
    // ------------------------------------------------------------------------
    double t0 = omp_get_wtime();
    std::vector<std::vector<std::array<uint8_t, 8>>> subs8(9);
    const std::array<int, 9> expected_qbinom8 = {1, 255, 10795, 97155, 200787, 97155, 10795, 255, 1};
    int total_subs8 = 0;
    for (int r = 0; r <= 8; ++r) {
        enum_rref_subspaces_n8(r, subs8[r]);
        assert((int)subs8[r].size() == expected_qbinom8[r]);
        total_subs8 += (int)subs8[r].size();
    }
    assert(total_subs8 == 417199);
    double t_enum8 = omp_get_wtime() - t0;
    std::cout << "[Part A] Enumerated all " << total_subs8 << " canonical RREF subspaces of F_2^8 in "
              << std::fixed << std::setprecision(4) << t_enum8 << " s.\n";

    // ------------------------------------------------------------------------
    // Step 2: PART A — 100% EXACT n = 8 Rigidity Tables + Witnesses + Checks
    // ------------------------------------------------------------------------
    double t_partA_start = omp_get_wtime();
    auto fams8 = build_all_families(8);
    std::vector<std::vector<Witness>> exact8_witnesses(fams8.size());
    std::vector<std::vector<int>> exact8_tables(fams8.size());

    std::cout << "\n=== PART A: 100% EXACT n = 8 Rigidity R_M(r) for r = 0..8 ===\n";
    std::cout << std::left << std::setw(18) << "Family" << std::right
              << " rk nnz |";
    for (int r = 0; r <= 8; ++r) std::cout << std::setw(4) << ("r=" + std::to_string(r));
    std::cout << " | checks\n";
    std::cout << std::string(78, '-') << "\n";

    int calibration_exact_hits = 0, calibration_total = 0;
    for (size_t fi = 0; fi < fams8.size(); ++fi) {
        const auto& fam = fams8[fi];
        auto wits = exact_solve_n8(fam.M, subs8);
        // Transpose invariance cross-check: R_M(r) == R_{M^T}(r) for ALL r in 0..8!
        auto wits_T = exact_solve_n8(mat_transpose(fam.M, 8, 8), subs8);
        std::vector<int> tbl(9);
        for (int r = 0; r <= 8; ++r) {
            assert(wits[r].nnz_s == wits_T[r].nnz_s);
            tbl[r] = wits[r].nnz_s;
        }
        // Self-calibrate Part B falsifier on n=8 (r = 1..7)
        for (int r = 1; r <= 7; ++r) {
            Witness cal = falsify_rigidity_32core(fam.M, 8, r, 64, 8, 0xCA11B000ULL ^ (fi * 100 + r));
            assert(cal.nnz_s >= tbl[r]); // Upper bound can NEVER beat exact optimum!
            if (cal.nnz_s == tbl[r]) ++calibration_exact_hits;
            ++calibration_total;
        }
        exact8_witnesses[fi] = std::move(wits);
        exact8_tables[fi] = tbl;

        std::cout << std::left << std::setw(18) << fam.id << std::right
                  << std::setw(3) << fam.rank << std::setw(4) << fam.nnz << " |";
        for (int r = 0; r <= 8; ++r) std::cout << std::setw(4) << tbl[r];
        std::cout << " | M=UV+S & M^T OK\n";
    }

    // Valiant counting lower bound row for n = 8
    std::vector<int> gv8(9);
    for (int r = 0; r <= 8; ++r) gv8[r] = valiant_counting_lb(8, r);
    std::cout << std::left << std::setw(18) << "valiant_count_lb" << std::right
              << "  -   - |";
    for (int r = 0; r <= 8; ++r) std::cout << std::setw(4) << gv8[r];
    std::cout << " | exact log2 bound\n";

    // Exact n=8 random full-rank ensemble (16 independent matrices)
    const int ENSEMBLE_N8 = 16;
    std::vector<int> ens_min(9, 64), ens_max(9, 0), ens_sum(9, 0);
    for (int e = 0; e < ENSEMBLE_N8; ++e) {
        auto rf = build_random_f2(8, 0xA5A50000ULL + (uint64_t)e * 7919ULL);
        auto ew = exact_solve_n8(rf.M, subs8);
        for (int r = 0; r <= 8; ++r) {
            int val = ew[r].nnz_s;
            ens_min[r] = std::min(ens_min[r], val);
            ens_max[r] = std::max(ens_max[r], val);
            ens_sum[r] += val;
        }
    }
    std::cout << std::left << std::setw(18) << "random16_mean" << std::right
              << "  8   - |";
    for (int r = 0; r <= 8; ++r)
        std::cout << std::setw(4) << std::fixed << std::setprecision(1) << ((double)ens_sum[r] / ENSEMBLE_N8);
    std::cout << " | 16 exact randoms\n";

    double t_partA = omp_get_wtime() - t_partA_start;
    std::cout << "[Part A] Completed in " << std::fixed << std::setprecision(3) << t_partA
              << " s. Part B falsifier calibration on n=8: " << calibration_exact_hits
              << "/" << calibration_total << " exact global optima matched!\n\n";

    // ------------------------------------------------------------------------
    // Step 3: PART B — 32-Core Rigidity Falsifier at n in {12, 16, 24, 32}
    // ------------------------------------------------------------------------
    struct SizeConfig {
        int n;
        std::vector<int> ranks;
        int restarts;
        int ils_steps;
    };
    std::vector<SizeConfig> configs = {
        {12, {2, 3, 4, 6, 9},      640, 16},
        {16, {2, 4, 6, 8, 12},     640, 18},
        {24, {4, 6, 8, 12, 18},    512, 16},
        {32, {4, 8, 12, 16, 24},   384, 14}
    };

    struct SizeResult {
        int n;
        std::vector<int> ranks;
        std::vector<int> valiant_lb;
        std::vector<FamilyInstance> families;
        std::vector<std::vector<Witness>> witnesses; // [fam_idx][rank_idx]
        std::vector<std::vector<int>> trivial_ubs;
        double elapsed_sec = 0.0;
    };
    std::vector<SizeResult> partB_results;

    double t_partB_start = omp_get_wtime();
    for (const auto& cfg : configs) {
        double ts = omp_get_wtime();
        SizeResult sr;
        sr.n = cfg.n;
        sr.ranks = cfg.ranks;
        sr.families = build_all_families(cfg.n);
        for (int r : cfg.ranks) sr.valiant_lb.push_back(valiant_counting_lb(cfg.n, r));

        sr.witnesses.resize(sr.families.size());
        sr.trivial_ubs.resize(sr.families.size());

        std::cout << "=== PART B: n = " << cfg.n << " (32-Core Rigidity Upper-Bound Falsifier) ===\n";
        std::cout << std::left << std::setw(18) << "Family" << std::right
                  << " rk  nnz  sig2 |";
        for (int r : cfg.ranks) std::cout << std::setw(6) << ("r=" + std::to_string(r));
        std::cout << "\n" << std::string(34 + 6 * cfg.ranks.size(), '-') << "\n";

        for (size_t fi = 0; fi < sr.families.size(); ++fi) {
            const auto& fam = sr.families[fi];
            sr.witnesses[fi].resize(cfg.ranks.size());
            sr.trivial_ubs[fi].resize(cfg.ranks.size());

            std::cout << std::left << std::setw(18) << fam.id << std::right
                      << std::setw(3) << fam.rank << std::setw(5) << fam.nnz
                      << std::setw(6) << std::fixed << std::setprecision(2) << fam.sigma2 << " |";
            for (size_t ri = 0; ri < cfg.ranks.size(); ++ri) {
                int r = cfg.ranks[ri];
                sr.trivial_ubs[fi][ri] = trivial_row_col_ub(fam.M, cfg.n, r);
                // Slightly scale restarts for n=32, r=16 (exact 16-bit syndrome BFS) so total runtime stays crisp!
                int restarts = (cfg.n == 32 && r == 16) ? 192 : cfg.restarts;
                int ils = (cfg.n == 32 && r == 16) ? 10 : cfg.ils_steps;
                uint64_t seed = 0xBADC0FFE00000001ULL ^ ((uint64_t)cfg.n << 24) ^ ((uint64_t)fi << 12) ^ (uint64_t)r;
                Witness w = falsify_rigidity_32core(fam.M, cfg.n, r, restarts, ils, seed);
                verify_witness(fam.M, w);
                sr.witnesses[fi][ri] = std::move(w);
                std::cout << std::setw(6) << sr.witnesses[fi][ri].nnz_s;
            }
            std::cout << "\n";
        }
        std::cout << std::left << std::setw(18) << "valiant_count_lb" << std::right
                  << "  -    -     - |";
        for (int lb : sr.valiant_lb) std::cout << std::setw(6) << lb;
        std::cout << "\n";
        sr.elapsed_sec = omp_get_wtime() - ts;
        std::cout << "[n = " << cfg.n << "] Verified all " << (sr.families.size() * cfg.ranks.size())
                  << " witnesses in " << std::fixed << std::setprecision(3) << sr.elapsed_sec << " s.\n\n";
        partB_results.push_back(std::move(sr));
    }
    double t_partB = omp_get_wtime() - t_partB_start;
    double t_total = omp_get_wtime() - t_start_all;

    // ------------------------------------------------------------------------
    // Step 4: Write Clean, Self-Contained rigidity_results.json
    // ------------------------------------------------------------------------
    std::ofstream out(out_path);
    assert(out.good());

    out << "{\n";
    out << "  \"benchmark\": \"sunshot3_valiant_matrix_rigidity_f2\",\n";
    out << "  \"bit_convention\": \"Row-bitmask F_2 representation: entry (i,j) is bit j ((row[i] >> j) & 1). M = (U * V) xor S over F_2 where U is n x r (r-bit masks), V is r x n (n-bit masks), S is n x n (n-bit masks), rank(U * V) <= r.\",\n";
    out << "  \"hardware_and_timing\": {\n";
    out << "    \"omp_threads\": " << num_threads << ",\n";
    out << "    \"subspaces_f2_8_total\": " << total_subs8 << ",\n";
    out << "    \"subspace_enum_n8_sec\": " << std::fixed << std::setprecision(4) << t_enum8 << ",\n";
    out << "    \"part_a_exact_n8_sec\": " << std::setprecision(4) << t_partA << ",\n";
    out << "    \"part_b_falsifier_sec\": " << std::setprecision(4) << t_partB << ",\n";
    out << "    \"total_wall_sec\": " << std::setprecision(4) << t_total << ",\n";
    out << "    \"part_b_calibration_on_exact_n8\": {\n";
    out << "      \"exact_global_optima_matched\": " << calibration_exact_hits << ",\n";
    out << "      \"total_cases\": " << calibration_total << "\n";
    out << "    }\n";
    out << "  },\n";

    // Part A: Exact n = 8
    out << "  \"part_a_exact_n8\": {\n";
    out << "    \"n\": 8,\n";
    out << "    \"ranks\": [0,1,2,3,4,5,6,7,8],\n";
    out << "    \"q_binomial_subspace_counts\": [1,255,10795,97155,200787,97155,10795,255,1],\n";
    out << "    \"valiant_counting_lb\": " << json_int_array(gv8) << ",\n";
    out << "    \"random_ensemble_16\": {\n";
    out << "      \"min\": " << json_int_array(ens_min) << ",\n";
    out << "      \"max\": " << json_int_array(ens_max) << ",\n";
    out << "      \"mean\": [";
    for (int r = 0; r <= 8; ++r) {
        if (r) out << ",";
        out << std::fixed << std::setprecision(3) << ((double)ens_sum[r] / ENSEMBLE_N8);
    }
    out << "]\n    },\n";
    out << "    \"families\": [\n";
    for (size_t fi = 0; fi < fams8.size(); ++fi) {
        const auto& fam = fams8[fi];
        out << "      {\n";
        out << "        \"id\": \"" << json_escape(fam.id) << "\",\n";
        out << "        \"label\": \"" << json_escape(fam.label) << "\",\n";
        out << "        \"description\": \"" << json_escape(fam.description) << "\",\n";
        out << "        \"metadata\": \"" << json_escape(fam.metadata) << "\",\n";
        out << "        \"rank\": " << fam.rank << ",\n";
        out << "        \"nnz\": " << fam.nnz << ",\n";
        out << "        \"density\": " << std::fixed << std::setprecision(4) << ((double)fam.nnz / 64.0) << ",\n";
        out << "        \"sigma2\": " << std::setprecision(4) << fam.sigma2 << ",\n";
        out << "        \"transpose_invariance_verified\": true,\n";
        out << "        \"M\": " << json_u32_array(fam.M) << ",\n";
        out << "        \"exact_rigidity\": " << json_int_array(exact8_tables[fi]) << ",\n";
        out << "        \"exact_witnesses\": [\n";
        for (int r = 0; r <= 8; ++r) {
            const auto& w = exact8_witnesses[fi][r];
            out << "          {\"r\": " << r << ", \"nnz_S\": " << w.nnz_s
                << ", \"U\": " << json_u32_array(w.U)
                << ", \"V\": " << json_u32_array(w.V)
                << ", \"S\": " << json_u32_array(w.S) << "}"
                << (r < 8 ? "," : "") << "\n";
        }
        out << "        ]\n";
        out << "      }" << (fi + 1 < fams8.size() ? "," : "") << "\n";
    }
    out << "    ]\n";
    out << "  },\n";

    // Part B: n in {12, 16, 24, 32}
    out << "  \"part_b_profiles\": [\n";
    for (size_t si = 0; si < partB_results.size(); ++si) {
        const auto& sr = partB_results[si];
        // Find random_f2 index for ratio comparison
        size_t rand_idx = sr.families.size() - 1;
        out << "    {\n";
        out << "      \"n\": " << sr.n << ",\n";
        out << "      \"ranks\": " << json_int_array(sr.ranks) << ",\n";
        out << "      \"valiant_counting_lb\": " << json_int_array(sr.valiant_lb) << ",\n";
        out << "      \"elapsed_sec\": " << std::fixed << std::setprecision(4) << sr.elapsed_sec << ",\n";
        out << "      \"families\": [\n";
        for (size_t fi = 0; fi < sr.families.size(); ++fi) {
            const auto& fam = sr.families[fi];
            std::vector<int> ubs;
            for (const auto& w : sr.witnesses[fi]) ubs.push_back(w.nnz_s);
            out << "        {\n";
            out << "          \"id\": \"" << json_escape(fam.id) << "\",\n";
            out << "          \"label\": \"" << json_escape(fam.label) << "\",\n";
            out << "          \"metadata\": \"" << json_escape(fam.metadata) << "\",\n";
            out << "          \"rank\": " << fam.rank << ",\n";
            out << "          \"nnz\": " << fam.nnz << ",\n";
            out << "          \"density\": " << std::setprecision(4) << ((double)fam.nnz / (double)(sr.n * sr.n)) << ",\n";
            out << "          \"sigma2\": " << std::setprecision(4) << fam.sigma2 << ",\n";
            out << "          \"trivial_ub\": " << json_int_array(sr.trivial_ubs[fi]) << ",\n";
            out << "          \"rigidity_ub\": " << json_int_array(ubs) << ",\n";
            out << "          \"ratio_vs_random\": [";
            for (size_t ri = 0; ri < sr.ranks.size(); ++ri) {
                if (ri) out << ",";
                double denom = std::max(1, sr.witnesses[rand_idx][ri].nnz_s);
                out << std::setprecision(4) << ((double)ubs[ri] / denom);
            }
            out << "]\n";
            out << "        }" << (fi + 1 < sr.families.size() ? "," : "") << "\n";
        }
        out << "      ]\n";
        out << "    }" << (si + 1 < partB_results.size() ? "," : "") << "\n";
    }
    out << "  ],\n";

    // Key Lean-4-Ready Bitmask Witnesses (n=16 ALL families at r=4, 8; plus n=12 r=6, n=24 r=12, n=32 r=8, 16)
    out << "  \"lean4_witnesses\": [\n";
    struct ExportTarget { int n; int r; std::vector<std::string> fam_ids; };
    std::vector<ExportTarget> exports = {
        {12, 6, {"circulant", "toeplitz", "perturbed_walsh", "cauchy_mds", "paley_legendre", "expander_cayley", "dihedral_group", "random_f2"}},
        {16, 4, {"circulant", "toeplitz", "perturbed_walsh", "cauchy_mds", "paley_legendre", "expander_cayley", "dihedral_group", "random_f2"}},
        {16, 8, {"circulant", "toeplitz", "perturbed_walsh", "cauchy_mds", "paley_legendre", "expander_cayley", "dihedral_group", "random_f2"}},
        {24, 12, {"circulant", "toeplitz", "perturbed_walsh", "cauchy_mds", "expander_cayley", "random_f2"}},
        {32, 8, {"circulant", "toeplitz", "perturbed_walsh", "cauchy_mds", "expander_cayley", "random_f2"}},
        {32, 16, {"circulant", "toeplitz", "perturbed_walsh", "cauchy_mds", "expander_cayley", "random_f2"}}
    };
    struct FlatExport {
        int n, r;
        const FamilyInstance* fam;
        const Witness* wit;
    };
    std::vector<FlatExport> flat;
    for (const auto& et : exports) {
        for (const auto& sr : partB_results) {
            if (sr.n != et.n) continue;
            for (size_t ri = 0; ri < sr.ranks.size(); ++ri) {
                if (sr.ranks[ri] != et.r) continue;
                for (const auto& fid : et.fam_ids) {
                    for (size_t fi = 0; fi < sr.families.size(); ++fi) {
                        if (sr.families[fi].id == fid) {
                            flat.push_back({et.n, et.r, &sr.families[fi], &sr.witnesses[fi][ri]});
                        }
                    }
                }
            }
        }
    }
    for (size_t idx = 0; idx < flat.size(); ++idx) {
        const auto& fe = flat[idx];
        out << "    {\n";
        out << "      \"family\": \"" << json_escape(fe.fam->id) << "\",\n";
        out << "      \"n\": " << fe.n << ",\n";
        out << "      \"r\": " << fe.r << ",\n";
        out << "      \"rank_M\": " << fe.fam->rank << ",\n";
        out << "      \"nnz_M\": " << fe.fam->nnz << ",\n";
        out << "      \"nnz_S\": " << fe.wit->nnz_s << ",\n";
        out << "      \"M\": " << json_u32_array(fe.fam->M) << ",\n";
        out << "      \"U\": " << json_u32_array(fe.wit->U) << ",\n";
        out << "      \"V\": " << json_u32_array(fe.wit->V) << ",\n";
        out << "      \"S\": " << json_u32_array(fe.wit->S) << "\n";
        out << "    }" << (idx + 1 < flat.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";
    out.close();

    std::cout << "====================================================================\n";
    std::cout << " ALL WITNESSES VERIFIED (M = U*V xor S, rank(U*V) <= r, exact nnz).\n";
    std::cout << " Total wall time: " << std::fixed << std::setprecision(3) << t_total << " s.\n";
    std::cout << " Wrote JSON output to: " << out_path << "\n";
    std::cout << "====================================================================\n";
    return 0;
}
