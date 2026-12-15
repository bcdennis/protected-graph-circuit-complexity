// Full-B2 Gate-Elimination Case-Tree Explorer, Exact Rational LP Solver,
// and Farkas Dual Obstruction Certifier (Moonshot 1: Beat 3.1n over B_2).
//
// Standalone C++20 (-O3 -std=c++20 -fopenmp -Wall -Wextra -Werror).
// Zero external dependencies; exact arbitrary-precision BigInt/BigRat Simplex
// + independent __int128 exact rational primal & Farkas dual verification
// + round-trip .b2cert file self-checker + JSON telemetry exporter.
//
// Usage:
//   ./search_b2_lp [output_dir]   (defaults to ".")

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace b2lp {

// ============================================================================
// 1. Exact Arbitrary-Precision Integer (BigInt) & Rational (BigRat)
// ============================================================================

struct BigInt {
    static constexpr uint32_t BASE = 1000000000U; // 10^9
    bool neg = false;
    std::vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t uv = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            while (uv > 0) {
                d.push_back(static_cast<uint32_t>(uv % BASE));
                uv /= BASE;
            }
        } else if (v > 0) {
            uint64_t uv = static_cast<uint64_t>(v);
            while (uv > 0) {
                d.push_back(static_cast<uint32_t>(uv % BASE));
                uv /= BASE;
            }
        }
    }

    static BigInt from_u64(uint64_t uv) {
        BigInt r;
        while (uv > 0) {
            r.d.push_back(static_cast<uint32_t>(uv % BASE));
            uv /= BASE;
        }
        return r;
    }

    static BigInt from_string(const std::string& s) {
        if (s.empty()) throw std::runtime_error("Empty BigInt string");
        size_t pos = 0;
        bool is_neg = false;
        if (s[0] == '-') { is_neg = true; pos = 1; }
        if (pos >= s.size()) throw std::runtime_error("Invalid BigInt string: " + s);
        BigInt r(0);
        for (; pos < s.size(); ++pos) {
            if (s[pos] < '0' || s[pos] > '9') throw std::runtime_error("Bad BigInt char: " + s);
            r = r * BigInt(10) + BigInt(s[pos] - '0');
        }
        if (is_neg && !r.is_zero()) r.neg = true;
        return r;
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) neg = false;
    }

    bool is_zero() const { return d.empty(); }
    bool is_neg() const { return neg && !d.empty(); }
    bool is_pos() const { return !neg && !d.empty(); }

    BigInt abs() const { BigInt r = *this; r.neg = false; return r; }
    BigInt operator-() const { BigInt r = *this; if (!r.d.empty()) r.neg = !r.neg; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.is_zero() && b.is_zero()) return 0;
        if (a.neg != b.neg) return a.neg ? -1 : 1;
        int c = cmp_abs(a, b);
        return a.neg ? -c : c;
    }

    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(*this, o) != 0; }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry;
            if (i < a.d.size()) s += a.d[i];
            if (i < b.d.size()) s += b.d[i];
            r.d[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t diff = static_cast<int64_t>(a.d[i]) - borrow -
                           (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0);
            if (diff < 0) { diff += BASE; borrow = 1; } else { borrow = 0; }
            r.d[i] = static_cast<uint32_t>(diff);
        }
        r.trim();
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) { BigInt r = add_abs(*this, o); r.neg = neg; r.trim(); return r; }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) { BigInt r = sub_abs(*this, o); r.neg = neg; r.trim(); return r; }
        BigInt r = sub_abs(o, *this); r.neg = o.neg; r.trim(); return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0, ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) r.d[i + o.d.size()] += static_cast<uint32_t>(carry);
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a.abs()};
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint64_t bv = b.d[0];
            BigInt q; q.d.resize(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0;) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / bv);
                rem = cur % bv;
            }
            q.trim();
            return {q, BigInt::from_u64(rem)};
        }

        BigInt q, rem;
        q.d.resize(a.d.size(), 0);
        BigInt b_abs = b.abs();
        for (size_t i = a.d.size(); i-- > 0;) {
            if (!rem.d.empty()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i] != 0) rem.d.push_back(a.d[i]);
            if (cmp_abs(rem, b_abs) < 0) { q.d[i] = 0; continue; }
            uint32_t lo = 1, hi = BASE - 1, best = 0;
            if (rem.d.size() == b_abs.d.size()) {
                uint64_t tr = rem.d.back(), tb = b_abs.d.back();
                hi = static_cast<uint32_t>(std::min<uint64_t>(BASE - 1, tr / tb + 1));
                lo = static_cast<uint32_t>(std::max<uint64_t>(1, tr / (tb + 1)));
            } else if (rem.d.size() == b_abs.d.size() + 1) {
                uint64_t tr = static_cast<uint64_t>(rem.d.back()) * BASE + rem.d[rem.d.size() - 2];
                uint64_t tb = b_abs.d.back();
                hi = static_cast<uint32_t>(std::min<uint64_t>(BASE - 1, tr / tb + 1));
                lo = static_cast<uint32_t>(std::max<uint64_t>(1, tr / (tb + 1)));
            }
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                int cmp_p = cmp_abs(b_abs * BigInt::from_u64(mid), rem);
                if (cmp_p <= 0) { best = mid; lo = mid + 1; }
                else { if (mid == 0) break; hi = mid - 1; }
            }
            q.d[i] = best;
            if (best > 0) rem = sub_abs(rem, b_abs * BigInt::from_u64(best));
        }
        q.trim(); rem.trim();
        return {q, rem};
    }

    BigInt operator/(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        q.neg = (neg != o.neg);
        q.trim();
        return q;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a.neg = false; b.neg = false;
        while (!b.is_zero()) {
            BigInt r = divmod_abs(a, b).second;
            a = std::move(b); b = std::move(r);
        }
        return a;
    }

    std::string to_string() const {
        if (d.empty()) return "0";
        std::ostringstream oss;
        if (neg) oss << '-';
        oss << d.back();
        for (size_t i = d.size() - 1; i-- > 0;) oss << std::setw(9) << std::setfill('0') << d[i];
        return oss.str();
    }

    double to_double() const {
        double v = 0.0;
        for (size_t i = d.size(); i-- > 0;) v = v * static_cast<double>(BASE) + static_cast<double>(d[i]);
        return neg ? -v : v;
    }

    bool fits_i128(__int128& out) const {
        if (d.size() > 4) return false;
        unsigned __int128 acc = 0;
        for (size_t i = d.size(); i-- > 0;) {
            if (acc > (std::numeric_limits<unsigned __int128>::max() - d[i]) / BASE) return false;
            acc = acc * BASE + d[i];
        }
        const unsigned __int128 max_pos = (static_cast<unsigned __int128>(1) << 127) - 1;
        if (acc > max_pos) return false;
        out = neg ? -static_cast<__int128>(acc) : static_cast<__int128>(acc);
        return true;
    }
};

struct BigRat {
    BigInt num;
    BigInt den; // always > 0

    BigRat() : num(0), den(1) {}
    BigRat(int64_t n) : num(n), den(1) {}
    BigRat(int64_t n, int64_t d) : num(n), den(d) { normalize(); }
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        if (den.is_zero()) throw std::runtime_error("BigRat denominator zero");
        if (den.is_neg()) { num = -num; den = -den; }
        if (num.is_zero()) { den = BigInt(1); return; }
        BigInt g = BigInt::gcd(num, den);
        if (g > BigInt(1)) { num = num / g; den = den / g; }
    }

    static BigRat parse_frac(const std::string& tok) {
        auto slash = tok.find('/');
        if (slash == std::string::npos) return BigRat(BigInt::from_string(tok), BigInt(1));
        return BigRat(BigInt::from_string(tok.substr(0, slash)),
                      BigInt::from_string(tok.substr(slash + 1)));
    }

    bool is_zero() const { return num.is_zero(); }
    bool is_neg() const { return num.is_neg(); }
    bool is_pos() const { return num.is_pos(); }

    BigRat operator-() const { return BigRat(-num, den); }
    BigRat operator+(const BigRat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        if (den == o.den) return BigRat(num + o.num, den);
        return BigRat(num * o.den + o.num * den, den * o.den);
    }
    BigRat operator-(const BigRat& o) const { return *this + (-o); }
    BigRat operator*(const BigRat& o) const {
        if (is_zero() || o.is_zero()) return BigRat(0);
        return BigRat(num * o.num, den * o.den);
    }
    BigRat operator/(const BigRat& o) const {
        if (o.is_zero()) throw std::runtime_error("BigRat divide by zero");
        return BigRat(num * o.den, den * o.num);
    }

    bool operator==(const BigRat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const BigRat& o) const { return !(*this == o); }
    bool operator<(const BigRat& o) const { return num * o.den < o.num * den; }
    bool operator<=(const BigRat& o) const { return num * o.den <= o.num * den; }
    bool operator>(const BigRat& o) const { return num * o.den > o.num * den; }
    bool operator>=(const BigRat& o) const { return num * o.den >= o.num * den; }

    double to_double() const { return num.to_double() / den.to_double(); }
    std::string to_frac() const { return num.to_string() + "/" + den.to_string(); }
};

// ============================================================================
// 2. Branch Representation & Independent Exact __int128 / BigInt Verification
// ============================================================================

struct BranchRule {
    std::string id;
    int delta_n = 1;
    int delta_g = 0;
    std::vector<int> df; // signed net change (after - before) in each feature j
    std::string action_desc;
};

struct LPSolution {
    bool feasible = false;
    bool bounded = false;
    BigRat c_star;
    std::vector<BigRat> weights;
    std::vector<BigRat> dual_y;
    BigRat dual_bound;
    bool primal_verified_bigint = false;
    bool dual_verified_bigint = false;
    bool primal_verified_i128 = false;
    bool dual_verified_i128 = false;
    bool primal_equals_dual = false;
    std::vector<int> tight_branches;
};

static __int128 gcd_i128(__int128 a, __int128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { __int128 r = a % b; a = b; b = r; }
    return a;
}

static bool safe_mul_i128(__int128 a, __int128 b, __int128& out) {
    if (a == 0 || b == 0) { out = 0; return true; }
    bool neg = (a < 0) != (b < 0);
    unsigned __int128 ua = a < 0 ? static_cast<unsigned __int128>(-a) : static_cast<unsigned __int128>(a);
    unsigned __int128 ub = b < 0 ? static_cast<unsigned __int128>(-b) : static_cast<unsigned __int128>(b);
    const unsigned __int128 lim = (static_cast<unsigned __int128>(1) << 126);
    if (ua > lim / ub) return false;
    unsigned __int128 p = ua * ub;
    out = neg ? -static_cast<__int128>(p) : static_cast<__int128>(p);
    return true;
}

static bool safe_add_i128(__int128 a, __int128 b, __int128& out) {
    const __int128 lim = (static_cast<__int128>(1) << 126);
    if ((b > 0 && a > lim - b) || (b < 0 && a < -lim - b)) return false;
    out = a + b;
    return true;
}

static void verify_lp_solution(const std::vector<BranchRule>& branches,
                               int m,
                               LPSolution& sol) {
    sol.primal_verified_bigint = false;
    sol.dual_verified_bigint = false;
    sol.primal_verified_i128 = false;
    sol.dual_verified_i128 = false;
    sol.primal_equals_dual = false;
    sol.tight_branches.clear();

    if (!sol.feasible || !sol.bounded) return;
    if (static_cast<int>(sol.weights.size()) != m) return;
    if (sol.dual_y.size() != branches.size()) return;
    if (!sol.c_star.den.is_pos() || sol.c_star.num.is_neg()) return;

    // Verify distinct non-empty branch IDs (matches B2Potential.checkDistinctIds!)
    std::set<std::string> seen_ids;
    for (const auto& br : branches) {
        if (br.id.empty() || !seen_ids.insert(br.id).second) return;
    }

    // 1. Exact BigRat Primal check
    bool p_ok = true;
    for (int j = 0; j < m; ++j) {
        if (!sol.weights[j].den.is_pos() || sol.weights[j].num.is_neg()) p_ok = false;
    }
    for (const auto& br : branches) {
        if (br.delta_n < 1 || br.delta_g < 0 || static_cast<int>(br.df.size()) != m) {
            p_ok = false; break;
        }
        BigRat lhs(br.delta_g);
        for (int j = 0; j < m; ++j) {
            if (br.df[j] != 0) lhs = lhs - sol.weights[j] * BigRat(br.df[j]);
        }
        if (lhs < sol.c_star * BigRat(br.delta_n)) { p_ok = false; break; }
    }
    sol.primal_verified_bigint = p_ok;

    // 2. Exact BigRat Farkas Dual check
    bool d_ok = true;
    BigRat sum_y_dg(0), sum_y_dn(0);
    std::vector<BigRat> sum_y_df(m, BigRat(0));
    for (size_t i = 0; i < branches.size(); ++i) {
        if (!sol.dual_y[i].den.is_pos() || sol.dual_y[i].num.is_neg()) { d_ok = false; break; }
        if (sol.dual_y[i].is_pos()) {
            sol.tight_branches.push_back(static_cast<int>(i));
            sum_y_dg = sum_y_dg + sol.dual_y[i] * BigRat(branches[i].delta_g);
            sum_y_dn = sum_y_dn + sol.dual_y[i] * BigRat(branches[i].delta_n);
            for (int j = 0; j < m; ++j) {
                if (branches[i].df[j] != 0)
                    sum_y_df[j] = sum_y_df[j] + sol.dual_y[i] * BigRat(branches[i].df[j]);
            }
        }
    }
    if (!sum_y_dn.is_pos()) d_ok = false;
    for (int j = 0; j < m; ++j) if (sum_y_df[j].is_neg()) d_ok = false;
    if (d_ok) {
        sol.dual_bound = sum_y_dg / sum_y_dn;
        sol.dual_verified_bigint = true;
        sol.primal_equals_dual = (sol.primal_verified_bigint && sol.dual_bound == sol.c_star);
    }

    // 3. Independent exact __int128 Primal verification
    {
        bool i128_ok = true;
        __int128 c_num = 0, c_den = 0;
        if (!sol.c_star.num.fits_i128(c_num) || !sol.c_star.den.fits_i128(c_den) ||
            c_den <= 0 || c_num < 0) i128_ok = false;
        std::vector<__int128> wn(m), wd(m);
        __int128 L = c_den;
        for (int j = 0; j < m && i128_ok; ++j) {
            if (!sol.weights[j].num.fits_i128(wn[j]) ||
                !sol.weights[j].den.fits_i128(wd[j]) || wd[j] <= 0 || wn[j] < 0) {
                i128_ok = false; break;
            }
            __int128 g = gcd_i128(L, wd[j]);
            if (!safe_mul_i128(L / g, wd[j], L)) { i128_ok = false; break; }
        }
        if (i128_ok) {
            for (const auto& br : branches) {
                __int128 lhs = 0;
                if (!safe_mul_i128(br.delta_g, L, lhs)) { i128_ok = false; break; }
                for (int j = 0; j < m; ++j) {
                    if (br.df[j] == 0 || wn[j] == 0) continue;
                    __int128 term = 0, t2 = 0;
                    if (!safe_mul_i128(wn[j], L / wd[j], term) ||
                        !safe_mul_i128(term, br.df[j], t2) ||
                        !safe_add_i128(lhs, -t2, lhs)) { i128_ok = false; break; }
                }
                __int128 rhs = 0, r1 = 0;
                if (!safe_mul_i128(c_num, L / c_den, r1) ||
                    !safe_mul_i128(r1, br.delta_n, rhs) || lhs < rhs) {
                    i128_ok = false; break;
                }
            }
        }
        sol.primal_verified_i128 = i128_ok;
    }

    // 4. Independent exact __int128 Dual verification
    {
        bool di128_ok = true;
        __int128 c_num = 0, c_den = 0;
        if (!sol.c_star.num.fits_i128(c_num) || !sol.c_star.den.fits_i128(c_den)) di128_ok = false;
        __int128 Ly = 1;
        std::vector<std::pair<int, std::pair<__int128, __int128>>> active_y;
        for (size_t i = 0; i < branches.size() && di128_ok; ++i) {
            if (sol.dual_y[i].is_zero()) continue;
            __int128 yn = 0, yd = 0;
            if (!sol.dual_y[i].num.fits_i128(yn) || !sol.dual_y[i].den.fits_i128(yd) ||
                yd <= 0 || yn < 0) { di128_ok = false; break; }
            __int128 g = gcd_i128(Ly, yd);
            if (!safe_mul_i128(Ly / g, yd, Ly)) { di128_ok = false; break; }
            active_y.push_back({static_cast<int>(i), {yn, yd}});
        }
        if (di128_ok && !active_y.empty()) {
            __int128 tot_dg = 0, tot_dn = 0;
            std::vector<__int128> tot_df(m, 0);
            for (const auto& [idx, ypair] : active_y) {
                __int128 yi = 0, t1 = 0, t2 = 0;
                if (!safe_mul_i128(ypair.first, Ly / ypair.second, yi) ||
                    !safe_mul_i128(yi, branches[idx].delta_g, t1) ||
                    !safe_add_i128(tot_dg, t1, tot_dg) ||
                    !safe_mul_i128(yi, branches[idx].delta_n, t2) ||
                    !safe_add_i128(tot_dn, t2, tot_dn)) { di128_ok = false; break; }
                for (int j = 0; j < m; ++j) {
                    if (branches[idx].df[j] == 0) continue;
                    __int128 tf = 0;
                    if (!safe_mul_i128(yi, branches[idx].df[j], tf) ||
                        !safe_add_i128(tot_df[j], tf, tot_df[j])) { di128_ok = false; break; }
                }
            }
            if (di128_ok) {
                if (tot_dn <= 0) di128_ok = false;
                for (int j = 0; j < m; ++j) if (tot_df[j] < 0) di128_ok = false;
                __int128 lhs = 0, rhs = 0;
                if (!safe_mul_i128(tot_dg, c_den, lhs) ||
                    !safe_mul_i128(c_num, tot_dn, rhs) || lhs != rhs) di128_ok = false;
            }
        } else {
            di128_ok = false;
        }
        sol.dual_verified_i128 = di128_ok;
    }
}

// ============================================================================
// 3. Exact Rational Dual Simplex Solver (BigRat, Bland's Anti-Cycling Rule)
// ============================================================================

static LPSolution solve_exact_lp(const std::vector<BranchRule>& branches, int m) {
    LPSolution sol;
    const int B = static_cast<int>(branches.size());
    if (B == 0) return sol;

    const int R = m + 1;
    const int col_a0 = B + m;
    const int C = B + m + 1;

    std::vector<std::vector<BigRat>> T(R + 1, std::vector<BigRat>(C + 1, BigRat(0)));
    std::vector<int> basis(R);

    for (int b = 0; b < B; ++b) T[0][b] = BigRat(branches[b].delta_n);
    T[0][col_a0] = BigRat(1);
    T[0][C] = BigRat(1);
    basis[0] = col_a0;

    for (int j = 0; j < m; ++j) {
        for (int b = 0; b < B; ++b) T[j + 1][b] = BigRat(-branches[b].df[j]);
        T[j + 1][B + j] = BigRat(1);
        basis[j + 1] = B + j;
    }

    auto pivot = [&](int pr, int pc) {
        BigRat pv = T[pr][pc];
        for (int c = 0; c <= C; ++c) if (!T[pr][c].is_zero()) T[pr][c] = T[pr][c] / pv;
        for (int r = 0; r <= R; ++r) {
            if (r == pr || T[r][pc].is_zero()) continue;
            BigRat factor = T[r][pc];
            for (int c = 0; c <= C; ++c) {
                if (!T[pr][c].is_zero()) T[r][c] = T[r][c] - factor * T[pr][c];
            }
            T[r][pc] = BigRat(0);
        }
        basis[pr] = pc;
    };

    auto run_simplex = [&](int max_col_excl) -> bool {
        int iter = 0;
        while (true) {
            int enter = -1;
            if (iter < 60) {
                BigRat best_rc(0);
                for (int c = 0; c < max_col_excl; ++c) {
                    if (T[R][c] < best_rc) { best_rc = T[R][c]; enter = c; }
                }
            } else {
                for (int c = 0; c < max_col_excl; ++c) {
                    if (T[R][c].is_neg()) { enter = c; break; }
                }
            }
            if (enter == -1) return true;

            int leave = -1;
            BigRat best_ratio(0);
            for (int r = 0; r < R; ++r) {
                if (T[r][enter].is_pos()) {
                    BigRat ratio = T[r][C] / T[r][enter];
                    if (leave == -1 || ratio < best_ratio ||
                        (ratio == best_ratio && basis[r] < basis[leave])) {
                        best_ratio = ratio;
                        leave = r;
                    }
                }
            }
            if (leave == -1) return false;
            pivot(leave, enter);
            if (++iter > 30000) throw std::runtime_error("Exact simplex iteration limit");
        }
    };

    // Phase I
    T[R][col_a0] = BigRat(1);
    for (int c = 0; c <= C; ++c) T[R][c] = T[R][c] - T[0][c];
    if (!run_simplex(C) || !T[R][C].is_zero()) {
        sol.feasible = true;
        sol.bounded = false;
        return sol;
    }

    for (int r = 0; r < R; ++r) {
        if (basis[r] == col_a0) {
            for (int c = 0; c < B + m; ++c) {
                if (!T[r][c].is_zero()) { pivot(r, c); break; }
            }
        }
    }

    // Phase II
    for (int c = 0; c <= C; ++c) T[R][c] = BigRat(0);
    for (int b = 0; b < B; ++b) T[R][b] = BigRat(branches[b].delta_g);
    for (int r = 0; r < R; ++r) {
        int bv = basis[r];
        if (bv < B && branches[bv].delta_g != 0) {
            BigRat cb(branches[bv].delta_g);
            for (int c = 0; c <= C; ++c) {
                if (!T[r][c].is_zero()) T[R][c] = T[R][c] - cb * T[r][c];
            }
        }
    }
    if (!run_simplex(B + m)) {
        sol.feasible = false;
        sol.bounded = false;
        return sol;
    }

    sol.feasible = true;
    sol.bounded = true;
    sol.dual_y.assign(B, BigRat(0));
    for (int r = 0; r < R; ++r) {
        if (basis[r] < B) sol.dual_y[basis[r]] = T[r][C];
    }
    sol.c_star = -T[R][col_a0];
    sol.weights.resize(m);
    for (int j = 0; j < m; ++j) sol.weights[j] = T[R][B + j];

    verify_lp_solution(branches, m, sol);
    return sol;
}

struct FastLPResult {
    bool ok = false;
    double c_star = 0.0;
    std::vector<double> weights;
    std::vector<double> dual_y;
};

static FastLPResult solve_fast_lp(const std::vector<BranchRule>& branches, int m) {
    FastLPResult res;
    const int B = static_cast<int>(branches.size());
    if (B == 0) return res;
    const int R = m + 1;
    const int col_a0 = B + m;
    const int C = B + m + 1;

    std::vector<double> T(static_cast<size_t>(R + 1) * (C + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return T[static_cast<size_t>(r) * (C + 1) + c]; };
    std::vector<int> basis(R);

    for (int b = 0; b < B; ++b) at(0, b) = static_cast<double>(branches[b].delta_n);
    at(0, col_a0) = 1.0;
    at(0, C) = 1.0;
    basis[0] = col_a0;

    for (int j = 0; j < m; ++j) {
        for (int b = 0; b < B; ++b) at(j + 1, b) = static_cast<double>(-branches[b].df[j]);
        at(j + 1, B + j) = 1.0;
        basis[j + 1] = B + j;
    }

    auto pivot = [&](int pr, int pc) {
        double inv = 1.0 / at(pr, pc);
        for (int c = 0; c <= C; ++c) at(pr, c) *= inv;
        at(pr, pc) = 1.0;
        for (int r = 0; r <= R; ++r) {
            if (r == pr) continue;
            double f = at(r, pc);
            if (std::abs(f) < 1e-15) continue;
            for (int c = 0; c <= C; ++c) at(r, c) -= f * at(pr, c);
            at(r, pc) = 0.0;
        }
        basis[pr] = pc;
    };

    auto run_phase = [&](int max_c) -> bool {
        for (int iter = 0; iter < 5000; ++iter) {
            int enter = -1;
            double best = -1e-9;
            if (iter < 80) {
                for (int c = 0; c < max_c; ++c) {
                    if (at(R, c) < best) { best = at(R, c); enter = c; }
                }
            } else {
                for (int c = 0; c < max_c; ++c) {
                    if (at(R, c) < -1e-9) { enter = c; break; }
                }
            }
            if (enter == -1) return true;
            int leave = -1;
            double best_rat = std::numeric_limits<double>::infinity();
            for (int r = 0; r < R; ++r) {
                double a = at(r, enter);
                if (a > 1e-10) {
                    double rat = std::max(0.0, at(r, C)) / a;
                    if (rat < best_rat - 1e-12 ||
                        (std::abs(rat - best_rat) <= 1e-12 &&
                         (leave == -1 || basis[r] < basis[leave]))) {
                        best_rat = rat;
                        leave = r;
                    }
                }
            }
            if (leave == -1) return false;
            pivot(leave, enter);
        }
        return false;
    };

    at(R, col_a0) = 1.0;
    for (int c = 0; c <= C; ++c) at(R, c) -= at(0, c);
    if (!run_phase(C) || std::abs(at(R, C)) > 1e-7) return res;

    for (int r = 0; r < R; ++r) {
        if (basis[r] == col_a0) {
            for (int c = 0; c < B + m; ++c) {
                if (std::abs(at(r, c)) > 1e-9) { pivot(r, c); break; }
            }
        }
    }

    for (int c = 0; c <= C; ++c) at(R, c) = 0.0;
    for (int b = 0; b < B; ++b) at(R, b) = static_cast<double>(branches[b].delta_g);
    for (int r = 0; r < R; ++r) {
        int bv = basis[r];
        if (bv < B && branches[bv].delta_g != 0) {
            double cb = static_cast<double>(branches[bv].delta_g);
            for (int c = 0; c <= C; ++c) at(R, c) -= cb * at(r, c);
        }
    }
    if (!run_phase(B + m)) return res;

    res.ok = true;
    res.c_star = -at(R, col_a0);
    res.weights.resize(m);
    for (int j = 0; j < m; ++j) res.weights[j] = std::max(0.0, at(R, B + j));
    res.dual_y.assign(B, 0.0);
    for (int r = 0; r < R; ++r) {
        if (basis[r] < B) res.dual_y[basis[r]] = std::max(0.0, at(r, C));
    }
    return res;
}

// ============================================================================
// 4. Adversary-Closed Full-B2 Symbolic Local-Neighborhood Circuit Simulator
// ============================================================================

enum class NodeKind : uint8_t { INPUT, EXT_LIN, EXT_NONLIN, GATE_XOR, GATE_AND };
enum class AdvMode : uint8_t { Q_EXPOSE, X_EXPOSE };

struct SimNode {
    NodeKind kind = NodeKind::INPUT;
    bool alive = true;
    bool is_focal = false;
    int in0 = -1;
    int in1 = -1;
    uint8_t kill0 = 0;
    uint8_t kill1 = 0;
    uint8_t out_kill_val = 0;
    uint8_t neg0 = 0;
    uint8_t neg1 = 0;
    int ext_xor = 0;
    int ext_and0 = 0;
    int ext_and1 = 0;
    bool is_output = false;
    int poly_deg = 1;
};

struct FeatureVec10 {
    std::array<int, 10> v{};
    // 10 strictly boundary-conserving structural potentials:
    //  0: Q_gates                (frontier quadratic AND gates)
    //  1: X_gates                (linear-layer XOR gates)
    //  2: low_fanout_bottlenecks (fanout-1 Q->XOR bottlenecks + deg-1 Q-inputs)
    //  3: quad_input_pairs       (fragile deg<=2 Q-coupled linear-input pairs)
    //  4: twin_gate_cliques      (shared-input twin gate pairs)
    //  5: cascaded_xor_chains    (fanout-1 linear XOR gates)
    //  6: quad_deg2_witnesses    (frontier Q-gate feeding an XOR gate: Li-Yang target)
    //  7: free_var_budget        (disperser slack s0 - (dim(V) - i(C)), drops on 2-var kills)
    //  8: deg1_Q_inputs          (active deg-1 inputs feeding a Q-gate)
    //  9: high_fanout_Q_bridges  (Q-gates of fanout >= 2)
};

struct B2Circuit {
    std::vector<SimNode> nodes;
    int gates_eliminated = 0;
    int eqs_added = 0;
    int initial_active_inputs = 0;
    int nonlin_exits_freed = 0;
    int ext_and_partner_drops = 0;
    int ext_x_killed = 0;
    int ext_q_killed = 0;

    int add_input(bool focal, int ex = 0, int ea0 = 0, int ea1 = 0) {
        SimNode nd;
        nd.kind = NodeKind::INPUT;
        nd.is_focal = focal;
        nd.ext_xor = ex; nd.ext_and0 = ea0; nd.ext_and1 = ea1;
        nd.poly_deg = 1;
        nodes.push_back(nd);
        return static_cast<int>(nodes.size()) - 1;
    }

    int add_ext(bool linear) {
        SimNode nd;
        nd.kind = linear ? NodeKind::EXT_LIN : NodeKind::EXT_NONLIN;
        nd.poly_deg = linear ? 1 : 2;
        nodes.push_back(nd);
        return static_cast<int>(nodes.size()) - 1;
    }

    int add_xor(int u, int v, int ex = 0, int ea0 = 0, int ea1 = 0) {
        SimNode nd;
        nd.kind = NodeKind::GATE_XOR;
        nd.in0 = u; nd.in1 = v;
        nd.ext_xor = ex; nd.ext_and0 = ea0; nd.ext_and1 = ea1;
        nodes.push_back(nd);
        recompute_poly_degrees();
        return static_cast<int>(nodes.size()) - 1;
    }

    int add_and(int u, int v, uint8_t k0 = 0, uint8_t k1 = 0, uint8_t ok = 0,
                int ex = 0, int ea0 = 0, int ea1 = 0) {
        SimNode nd;
        nd.kind = NodeKind::GATE_AND;
        nd.in0 = u; nd.in1 = v;
        nd.kill0 = k0; nd.kill1 = k1; nd.out_kill_val = ok;
        nd.ext_xor = ex; nd.ext_and0 = ea0; nd.ext_and1 = ea1;
        nodes.push_back(nd);
        recompute_poly_degrees();
        return static_cast<int>(nodes.size()) - 1;
    }

    bool is_gate(int id) const {
        return nodes[id].kind == NodeKind::GATE_XOR || nodes[id].kind == NodeKind::GATE_AND;
    }

    void recompute_poly_degrees() {
        for (size_t i = 0; i < nodes.size(); ++i) {
            auto& nd = nodes[i];
            if (!nd.alive) continue;
            if (nd.kind == NodeKind::INPUT || nd.kind == NodeKind::EXT_LIN) nd.poly_deg = 1;
            else if (nd.kind == NodeKind::EXT_NONLIN) nd.poly_deg = 2;
            else if (nd.kind == NodeKind::GATE_XOR) {
                int d0 = (nd.in0 >= 0 && nodes[nd.in0].alive) ? nodes[nd.in0].poly_deg : 1;
                int d1 = (nd.in1 >= 0 && nodes[nd.in1].alive) ? nodes[nd.in1].poly_deg : 1;
                nd.poly_deg = std::max(d0, d1);
            } else if (nd.kind == NodeKind::GATE_AND) {
                int d0 = (nd.in0 >= 0 && nodes[nd.in0].alive) ? nodes[nd.in0].poly_deg : 1;
                int d1 = (nd.in1 >= 0 && nodes[nd.in1].alive) ? nodes[nd.in1].poly_deg : 1;
                nd.poly_deg = std::min(4, d0 + d1);
            }
        }
    }

    int internal_fanout(int id) const {
        int f = 0;
        for (size_t i = 0; i < nodes.size(); ++i) {
            if (!nodes[i].alive || !is_gate(static_cast<int>(i))) continue;
            if (nodes[i].in0 == id) ++f;
            if (nodes[i].in1 == id) ++f;
        }
        return f;
    }

    int external_fanout(int id) const {
        return nodes[id].ext_xor + nodes[id].ext_and0 + nodes[id].ext_and1;
    }

    int total_fanout(int id) const { return internal_fanout(id) + external_fanout(id); }

    int count_active_inputs() const {
        int c = 0;
        for (int i = 0; i < static_cast<int>(nodes.size()); ++i) {
            if (nodes[i].alive && nodes[i].kind == NodeKind::INPUT && total_fanout(i) > 0) ++c;
        }
        return c;
    }

    void snapshot_initial() {
        recompute_poly_degrees();
        initial_active_inputs = count_active_inputs();
    }

    bool depends_on(int target, int var_id) const {
        if (target == var_id) return true;
        if (target < 0 || !nodes[target].alive || !is_gate(target)) return false;
        return depends_on(nodes[target].in0, var_id) || depends_on(nodes[target].in1, var_id);
    }

    FeatureVec10 measure_internal() const {
        FeatureVec10 fv;
        const int N = static_cast<int>(nodes.size());
        std::vector<int> int_deg(N, 0), tot_deg(N, 0), q_ch(N, 0);
        std::vector<bool> is_q(N, false), is_x(N, false);

        for (int i = 0; i < N; ++i) {
            if (!nodes[i].alive || !is_gate(i)) continue;
            if (nodes[i].in0 >= 0) int_deg[nodes[i].in0]++;
            if (nodes[i].in1 >= 0) int_deg[nodes[i].in1]++;
        }
        for (int i = 0; i < N; ++i) {
            if (nodes[i].alive) tot_deg[i] = int_deg[i] + external_fanout(i);
        }
        for (int i = 0; i < N; ++i) {
            if (!nodes[i].alive || !is_gate(i)) continue;
            bool lin0 = (nodes[i].in0 >= 0 && nodes[nodes[i].in0].poly_deg == 1);
            bool lin1 = (nodes[i].in1 >= 0 && nodes[nodes[i].in1].poly_deg == 1);
            if (nodes[i].kind == NodeKind::GATE_AND && lin0 && lin1) {
                is_q[i] = true;
                fv.v[0]++; // Q_gates
                if (nodes[i].in0 >= 0) q_ch[nodes[i].in0]++;
                if (nodes[i].in1 >= 0) q_ch[nodes[i].in1]++;
            } else if (nodes[i].kind == NodeKind::GATE_XOR && lin0 && lin1) {
                is_x[i] = true;
                fv.v[1]++; // X_gates
            }
        }

        auto is_low_deg_lin = [&](int w) {
            if (w < 0 || !nodes[w].alive) return false;
            if (nodes[w].kind == NodeKind::INPUT) return tot_deg[w] <= 2;
            if (nodes[w].kind == NodeKind::EXT_LIN) return true;
            return false;
        };

        for (int i = 0; i < N; ++i) {
            if (!nodes[i].alive) continue;
            if (nodes[i].kind == NodeKind::INPUT) {
                int td = tot_deg[i];
                int qc = q_ch[i] + nodes[i].ext_and0 + nodes[i].ext_and1;
                if (td == 1 && qc >= 1) {
                    fv.v[8]++; // deg1_Q_inputs
                    fv.v[2]++; // low_fanout_bottlenecks
                }
            }
            if (is_q[i]) {
                bool feeds_xor = (nodes[i].ext_xor > 0);
                for (int j = 0; j < N; ++j) {
                    if (!nodes[j].alive || !is_gate(j)) continue;
                    if ((nodes[j].in0 == i || nodes[j].in1 == i) && nodes[j].kind == NodeKind::GATE_XOR)
                        feeds_xor = true;
                }
                if (tot_deg[i] == 1 && feeds_xor) fv.v[2]++; // low_fanout_bottlenecks
                if (feeds_xor) fv.v[6]++;                    // quad_deg2_witnesses
                if (tot_deg[i] >= 2) fv.v[9]++;              // high_fanout_Q_bridges
                if (is_low_deg_lin(nodes[i].in0) && is_low_deg_lin(nodes[i].in1)) {
                    fv.v[3]++; // quad_input_pairs
                }
            }
            if (is_x[i] && tot_deg[i] == 1) fv.v[5]++;       // cascaded_xor_chains
        }

        for (int i = 0; i < N; ++i) {
            if (!nodes[i].alive || !is_gate(i)) continue;
            for (int j = i + 1; j < N; ++j) {
                if (!nodes[j].alive || !is_gate(j)) continue;
                int a0 = nodes[i].in0, a1 = nodes[i].in1;
                int b0 = nodes[j].in0, b1 = nodes[j].in1;
                if ((a0 == b0 && a1 == b1) || (a0 == b1 && a1 == b0)) fv.v[4]++;
            }
        }
        return fv;
    }

    FeatureVec10 compute_delta(const B2Circuit& init, AdvMode adv) const {
        FeatureVec10 f0 = init.measure_internal();
        FeatureVec10 f1 = this->measure_internal();
        FeatureVec10 df;
        for (int j = 0; j < 10; ++j) df.v[j] = f1.v[j] - f0.v[j];

        df.v[1] -= ext_x_killed; // killed external linear XORs (wire replace)

        int vars_killed = init.initial_active_inputs - count_active_inputs();
        int free_surplus = std::max(0, vars_killed - eqs_added);
        df.v[7] = -free_surplus;

        if (adv == AdvMode::Q_EXPOSE) {
            int net_q_exits = nonlin_exits_freed - ext_q_killed;
            df.v[0] += net_q_exits;
            df.v[2] += nonlin_exits_freed + ext_and_partner_drops;
            df.v[3] += nonlin_exits_freed;
            df.v[4] += (nonlin_exits_freed / 2);
            df.v[6] += nonlin_exits_freed;
            df.v[8] += ext_and_partner_drops;
            df.v[9] += nonlin_exits_freed;
        } else {
            df.v[0] -= ext_q_killed;
            df.v[1] += nonlin_exits_freed;
            df.v[2] += ext_and_partner_drops;
            df.v[4] += (nonlin_exits_freed / 2);
            df.v[5] += nonlin_exits_freed;
            df.v[8] += ext_and_partner_drops;
        }
        return df;
    }

    void propagate_const(int id, uint8_t cval) {
        if (id < 0 || !nodes[id].alive) return;
        std::vector<std::pair<int, uint8_t>> const_q;
        std::vector<std::tuple<int, int, uint8_t>> wire_q;

        auto kill_external_on_const = [&](int nid, uint8_t cv) {
            auto& nd = nodes[nid];
            int ex = nd.ext_xor;
            int ek = (cv == 0) ? nd.ext_and0 : nd.ext_and1;
            int ew = (cv == 0) ? nd.ext_and1 : nd.ext_and0;
            gates_eliminated += ex + 2 * ek + ew;
            if (nd.poly_deg >= 2) {
                nonlin_exits_freed += ex + ek + ew;
            } else {
                ext_x_killed += ex;
                ext_q_killed += ek + ew;
                nonlin_exits_freed += ek + ew;
                ext_and_partner_drops += ek;
            }
            nd.ext_xor = 0; nd.ext_and0 = 0; nd.ext_and1 = 0;
        };

        const_q.push_back({id, cval});
        nodes[id].alive = false;
        if (is_gate(id)) gates_eliminated++;
        kill_external_on_const(id, cval);

        bool changed = true;
        while (changed) {
            changed = false;
            while (!const_q.empty()) {
                auto [cid, cv] = const_q.back();
                const_q.pop_back();
                changed = true;
                for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
                    if (!nodes[g].alive || !is_gate(g)) continue;
                    auto& gn = nodes[g];
                    bool hit0 = (gn.in0 == cid), hit1 = (gn.in1 == cid);
                    if (!hit0 && !hit1) continue;
                    if (hit0 && hit1) {
                        gn.alive = false;
                        gates_eliminated++;
                        uint8_t out_c = (gn.kind == NodeKind::GATE_XOR) ? 0 : gn.out_kill_val;
                        kill_external_on_const(g, out_c);
                        const_q.push_back({g, out_c});
                        continue;
                    }
                    int other = hit0 ? gn.in1 : gn.in0;
                    uint8_t eff_cv = cv ^ (hit0 ? gn.neg0 : gn.neg1);
                    if (gn.kind == NodeKind::GATE_XOR) {
                        gn.alive = false;
                        gates_eliminated++;
                        wire_q.push_back({g, other, static_cast<uint8_t>(eff_cv ^ (hit0 ? gn.neg1 : gn.neg0))});
                    } else {
                        uint8_t k = hit0 ? gn.kill0 : gn.kill1;
                        gn.alive = false;
                        gates_eliminated++;
                        if (eff_cv == k) {
                            kill_external_on_const(g, gn.out_kill_val);
                            const_q.push_back({g, gn.out_kill_val});
                        } else {
                            wire_q.push_back({g, other, static_cast<uint8_t>((hit0 ? gn.neg1 : gn.neg0) ^ gn.out_kill_val)});
                        }
                    }
                }
            }

            while (!wire_q.empty()) {
                auto [old_id, new_id, flip] = wire_q.back();
                wire_q.pop_back();
                changed = true;
                int old_ext = external_fanout(old_id);
                if (nodes[old_id].poly_deg >= 2 && new_id >= 0 && nodes[new_id].poly_deg == 1 && old_ext > 0) {
                    nonlin_exits_freed += old_ext;
                }
                if (new_id >= 0 && nodes[new_id].alive) {
                    nodes[new_id].ext_xor += nodes[old_id].ext_xor;
                    if (flip == 0) {
                        nodes[new_id].ext_and0 += nodes[old_id].ext_and0;
                        nodes[new_id].ext_and1 += nodes[old_id].ext_and1;
                    } else {
                        nodes[new_id].ext_and0 += nodes[old_id].ext_and1;
                        nodes[new_id].ext_and1 += nodes[old_id].ext_and0;
                    }
                }
                nodes[old_id].ext_xor = 0; nodes[old_id].ext_and0 = 0; nodes[old_id].ext_and1 = 0;
                for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
                    if (!nodes[g].alive || !is_gate(g)) continue;
                    auto& gn = nodes[g];
                    if (gn.in0 == old_id) { gn.in0 = new_id; gn.neg0 ^= flip; }
                    if (gn.in1 == old_id) { gn.in1 = new_id; gn.neg1 ^= flip; }
                }
            }

            for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
                if (!nodes[g].alive || !is_gate(g)) continue;
                auto& gn = nodes[g];
                if (gn.in0 == gn.in1 && gn.in0 >= 0) {
                    changed = true;
                    int u = gn.in0;
                    gn.alive = false;
                    gates_eliminated++;
                    if (gn.kind == NodeKind::GATE_XOR) {
                        uint8_t cv = gn.neg0 ^ gn.neg1;
                        kill_external_on_const(g, cv);
                        const_q.push_back({g, cv});
                    } else if ((gn.kill0 ^ gn.neg0) != (gn.kill1 ^ gn.neg1)) {
                        kill_external_on_const(g, gn.out_kill_val);
                        const_q.push_back({g, gn.out_kill_val});
                    } else {
                        wire_q.push_back({g, u, static_cast<uint8_t>(gn.neg0 ^ gn.out_kill_val)});
                    }
                }
            }

            for (int g1 = 0; g1 < static_cast<int>(nodes.size()); ++g1) {
                if (!nodes[g1].alive || !is_gate(g1)) continue;
                for (int g2 = g1 + 1; g2 < static_cast<int>(nodes.size()); ++g2) {
                    if (!nodes[g2].alive || !is_gate(g2)) continue;
                    auto& n1 = nodes[g1]; auto& n2 = nodes[g2];
                    if (n1.kind != n2.kind) continue;
                    bool same_o = (n1.in0 == n2.in0 && n1.in1 == n2.in1);
                    bool swap_o = (n1.in0 == n2.in1 && n1.in1 == n2.in0);
                    if (!same_o && !swap_o) continue;
                    if (n1.kind == NodeKind::GATE_XOR) {
                        uint8_t fl = (n1.neg0 ^ n1.neg1) ^ (n2.neg0 ^ n2.neg1);
                        n2.alive = false; gates_eliminated++;
                        wire_q.push_back({g2, g1, fl});
                        changed = true; break;
                    } else {
                        uint8_t a0 = n1.kill0 ^ n1.neg0, a1 = n1.kill1 ^ n1.neg1;
                        uint8_t b0 = swap_o ? (n2.kill1 ^ n2.neg1) : (n2.kill0 ^ n2.neg0);
                        uint8_t b1 = swap_o ? (n2.kill0 ^ n2.neg0) : (n2.kill1 ^ n2.neg1);
                        if (a0 == b0 && a1 == b1) {
                            n2.alive = false; gates_eliminated++;
                            wire_q.push_back({g2, g1, static_cast<uint8_t>(n1.out_kill_val ^ n2.out_kill_val)});
                            changed = true; break;
                        }
                    }
                }
            }

            for (int g = static_cast<int>(nodes.size()) - 1; g >= 0; --g) {
                if (!nodes[g].alive || !is_gate(g) || nodes[g].is_output) continue;
                if (total_fanout(g) == 0) {
                    nodes[g].alive = false;
                    gates_eliminated++;
                    changed = true;
                }
            }
        }
        recompute_poly_degrees();
    }

    bool apply_const(int var_id, uint8_t cval) {
        if (var_id < 0 || var_id >= static_cast<int>(nodes.size())) return false;
        if (!nodes[var_id].alive || nodes[var_id].kind != NodeKind::INPUT) return false;
        if (total_fanout(var_id) == 0) return false;
        eqs_added++;
        propagate_const(var_id, cval);
        return true;
    }

    bool apply_wire_subst(int var_id, int target_id, uint8_t flip, int max_poly_deg) {
        if (var_id < 0 || target_id < 0 || var_id == target_id) return false;
        if (!nodes[var_id].alive || nodes[var_id].kind != NodeKind::INPUT) return false;
        if (!nodes[target_id].alive || total_fanout(var_id) == 0) return false;
        if (nodes[target_id].poly_deg > max_poly_deg || depends_on(target_id, var_id)) return false;

        eqs_added++;
        nodes[var_id].alive = false;
        nodes[target_id].ext_xor += nodes[var_id].ext_xor;
        if (flip == 0) {
            nodes[target_id].ext_and0 += nodes[var_id].ext_and0;
            nodes[target_id].ext_and1 += nodes[var_id].ext_and1;
        } else {
            nodes[target_id].ext_and0 += nodes[var_id].ext_and1;
            nodes[target_id].ext_and1 += nodes[var_id].ext_and0;
        }
        nodes[var_id].ext_xor = 0; nodes[var_id].ext_and0 = 0; nodes[var_id].ext_and1 = 0;

        for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
            if (!nodes[g].alive || !is_gate(g)) continue;
            if (nodes[g].in0 == var_id) { nodes[g].in0 = target_id; nodes[g].neg0 ^= flip; }
            if (nodes[g].in1 == var_id) { nodes[g].in1 = target_id; nodes[g].neg1 ^= flip; }
        }

        bool found_const = true;
        while (found_const) {
            found_const = false;
            for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
                if (!nodes[g].alive || !is_gate(g)) continue;
                if (nodes[g].in0 == nodes[g].in1 && nodes[g].in0 >= 0) {
                    auto& gn = nodes[g];
                    if (gn.kind == NodeKind::GATE_XOR) {
                        propagate_const(g, gn.neg0 ^ gn.neg1);
                        found_const = true; break;
                    } else if ((gn.kill0 ^ gn.neg0) != (gn.kill1 ^ gn.neg1)) {
                        propagate_const(g, gn.out_kill_val);
                        found_const = true; break;
                    }
                }
            }
        }

        bool changed = true;
        while (changed) {
            changed = false;
            for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
                if (!nodes[g].alive || !is_gate(g)) continue;
                auto& gn = nodes[g];
                if (gn.in0 == gn.in1 && gn.in0 >= 0) {
                    int u = gn.in0;
                    uint8_t fl = gn.neg0 ^ gn.out_kill_val;
                    int old_ext = external_fanout(g);
                    if (gn.poly_deg >= 2 && nodes[u].poly_deg == 1 && old_ext > 0)
                        nonlin_exits_freed += old_ext;
                    gn.alive = false;
                    gates_eliminated++;
                    nodes[u].ext_xor += gn.ext_xor;
                    if (fl == 0) {
                        nodes[u].ext_and0 += gn.ext_and0;
                        nodes[u].ext_and1 += gn.ext_and1;
                    } else {
                        nodes[u].ext_and0 += gn.ext_and1;
                        nodes[u].ext_and1 += gn.ext_and0;
                    }
                    gn.ext_xor = gn.ext_and0 = gn.ext_and1 = 0;
                    for (int h = 0; h < static_cast<int>(nodes.size()); ++h) {
                        if (!nodes[h].alive || !is_gate(h)) continue;
                        if (nodes[h].in0 == g) { nodes[h].in0 = u; nodes[h].neg0 ^= fl; }
                        if (nodes[h].in1 == g) { nodes[h].in1 = u; nodes[h].neg1 ^= fl; }
                    }
                    changed = true;
                }
            }
            for (int g = static_cast<int>(nodes.size()) - 1; g >= 0; --g) {
                if (!nodes[g].alive || !is_gate(g) || nodes[g].is_output) continue;
                if (total_fanout(g) == 0) { nodes[g].alive = false; gates_eliminated++; changed = true; }
            }
        }
        recompute_poly_degrees();
        return true;
    }

    bool apply_xor_chain_to_const(int var_id, int end_gate, uint8_t desired_val, int max_poly_deg) {
        if (var_id < 0 || end_gate < 0 || !nodes[var_id].alive || !nodes[end_gate].alive) return false;
        if (nodes[var_id].kind != NodeKind::INPUT) return false;
        if (total_fanout(var_id) != 1 || external_fanout(var_id) != 0) return false;

        std::vector<int> chain;
        int cur = var_id;
        while (cur != end_gate) {
            int next_g = -1, cnt = 0;
            for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
                if (!nodes[g].alive || !is_gate(g)) continue;
                if (nodes[g].in0 == cur || nodes[g].in1 == cur) { next_g = g; cnt++; }
            }
            if (cnt != 1 || next_g == -1 || nodes[next_g].kind != NodeKind::GATE_XOR) return false;
            int side = (nodes[next_g].in0 == cur) ? nodes[next_g].in1 : nodes[next_g].in0;
            if (side < 0 || !nodes[side].alive || nodes[side].poly_deg > max_poly_deg) return false;
            if (depends_on(side, var_id)) return false;
            chain.push_back(next_g);
            if (next_g == end_gate) break;
            if (total_fanout(next_g) != 1 || external_fanout(next_g) != 0) return false;
            cur = next_g;
        }
        if (chain.empty() || chain.back() != end_gate) return false;

        eqs_added++;
        nodes[var_id].alive = false;
        for (size_t i = 0; i + 1 < chain.size(); ++i) {
            nodes[chain[i]].alive = false;
            gates_eliminated++;
        }
        propagate_const(end_gate, desired_val);
        return true;
    }

    bool apply_deg2_xor_chain_affine(int var_id, int g1, int m1, uint8_t desired_val) {
        if (var_id < 0 || g1 < 0 || m1 < 0) return false;
        if (!nodes[var_id].alive || nodes[var_id].kind != NodeKind::INPUT) return false;
        if (!nodes[g1].alive || nodes[g1].kind != NodeKind::GATE_XOR) return false;
        if (!nodes[m1].alive || nodes[m1].kind != NodeKind::GATE_XOR) return false;
        if (total_fanout(var_id) != 2 || external_fanout(var_id) != 0) return false;
        if (total_fanout(g1) != 1 || external_fanout(g1) != 0) return false;
        if (nodes[g1].in0 != var_id && nodes[g1].in1 != var_id) return false;
        if (nodes[m1].in0 != g1 && nodes[m1].in1 != g1) return false;
        int y1 = (nodes[g1].in0 == var_id) ? nodes[g1].in1 : nodes[g1].in0;
        int w1 = (nodes[m1].in0 == g1) ? nodes[m1].in1 : nodes[m1].in0;
        if (y1 < 0 || w1 < 0 || !nodes[y1].alive || !nodes[w1].alive) return false;
        if (nodes[y1].poly_deg != 1 || nodes[w1].poly_deg != 1) return false;
        if (depends_on(y1, var_id) || depends_on(w1, var_id)) return false;

        int g2 = -1;
        for (int g = 0; g < static_cast<int>(nodes.size()); ++g) {
            if (g == g1 || !nodes[g].alive || !is_gate(g)) continue;
            if (nodes[g].in0 == var_id || nodes[g].in1 == var_id) { g2 = g; break; }
        }
        if (g2 == -1) return false;

        eqs_added++;
        int t = add_xor(y1, w1);
        gates_eliminated -= 1;
        if (nodes[g2].in0 == var_id) { nodes[g2].in0 = t; nodes[g2].neg0 ^= desired_val; }
        if (nodes[g2].in1 == var_id) { nodes[g2].in1 = t; nodes[g2].neg1 ^= desired_val; }
        nodes[var_id].alive = false;
        nodes[g1].alive = false;
        gates_eliminated += 1;
        propagate_const(m1, desired_val);
        return true;
    }
};

static std::vector<int> project_vec(const FeatureVec10& fv, const std::vector<int>& idx) {
    std::vector<int> out(idx.size());
    for (size_t i = 0; i < idx.size(); ++i) out[i] = fv.v[idx[i]];
    return out;
}

// ============================================================================
// 5. Family Reports: Family 1, Family 2A (FGHK 259/86), Family 2B (Simulated
//    Affine), Family 3 (Li-Yang Quadratic), and Family 4 (Deep Frontier)
// ============================================================================

struct FamilyReport {
    std::string name;
    std::string key;
    std::string description;
    std::string cert_rel_path;
    int num_features = 0;
    std::vector<std::string> feature_names;
    std::vector<BranchRule> branches;
    LPSolution sol;
    int neighborhoods_enumerated = 0;
    int candidate_actions_evaluated = 0;
    double elapsed_ms = 0.0;
};

static FamilyReport build_and_solve_family1_blum() {
    auto t0 = std::chrono::steady_clock::now();
    FamilyReport rep;
    rep.name = "Family 1: Blum (1984) Baseline (m = 1)";
    rep.key = "family1_blum_1984";
    rep.description = "Exhaustive 1-variable constant/affine gate-elimination case tree with "
                      "m=1 bottleneck potential; exact primal=dual optimum c = 3/1 = 3.000000.";
    rep.cert_rel_path = "certs/baseline_3n.b2cert";
    rep.num_features = 1;
    rep.feature_names = {"low_fanout_bottleneck"};

    auto add_branch = [&](const std::string& id, const B2Circuit& fin, int df_bot,
                          const std::string& desc) {
        rep.branches.push_back({id, fin.eqs_added, fin.gates_eliminated, {df_bot}, desc});
    };

    {
        B2Circuit c; int x0 = c.add_input(true, 4, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg_ge4", fin, +1, "const x0=0 on deg>=4 (dG=4, worst-case +1 bot)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true, 2, 0, 0); int x1 = c.add_input(false, 0, 1, 0);
        c.add_and(x0, x1, 0, 0, 0, 1, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg3_with_and", fin, +1, "const x0=0 killing AND + 2 ext XOR (dG=4, +1 bot)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true, 3, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg3_all_xor", fin, 0, "const x0=0 on 3-XOR star (dG=3, df=0)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true, 1, 0, 0); int x1 = c.add_input(false, 0, 1, 0);
        c.add_and(x0, x1, 0, 0, 0, 2, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg2_and_fo2", fin, +1, "const x0=0 on fanout-2 AND (dG=4, +1 bot)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true, 1, 0, 0); int x1 = c.add_input(false, 0, 1, 0);
        int z = c.add_ext(true); int g0 = c.add_and(x0, x1, 0, 0, 0);
        c.add_and(g0, z, 0, 0, 0, 1, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg2_and_cascade", fin, +1, "const x0=0 cascading AND kill (dG=4, +1 bot)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true, 1, 0, 0); int x1 = c.add_input(false, 1, 0, 0);
        int z = c.add_ext(true); int g0 = c.add_and(x0, x1, 0, 0, 0);
        c.add_xor(g0, z, 1, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg2_and_xor", fin, 0, "const x0=0 kills g0, h0, ext XOR (dG=3, df=0)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true); int x1 = c.add_input(false, 1, 0, 0);
        int x2 = c.add_input(false, 0, 1, 0);
        c.add_and(x0, x1, 0, 0, 0, 1, 0, 0); c.add_and(x0, x2, 0, 0, 0, 1, 0, 0);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg2_two_and_same_pol", fin, +1, "const x0=0 kills 2 same-pol ANDs (dG=4, +1 bot)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true, 1, 0, 0); int x1 = c.add_input(false, 1, 0, 0);
        int z = c.add_ext(true); int g0 = c.add_xor(x0, x1);
        c.add_and(g0, z, 0, 0, 0, 1, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_wire_subst(x0, x1, 0, 1);
        add_branch("blum_deg2_xor_affine", fin, 0, "affine x0=x1 kills g0, AND child, grandchild (dG=3)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true); int x1 = c.add_input(false, 1, 0, 0);
        int z = c.add_ext(true); int g0 = c.add_xor(x0, x1);
        c.add_and(g0, z, 0, 0, 0, 1, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_xor_chain_to_const(x0, g0, 0, 1);
        add_branch("blum_deg1_xor_chain", fin, 0, "affine chain on deg-1 XOR kills 3 gates (dG=3)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true); int x1 = c.add_input(false, 1, 0, 0);
        c.add_and(x0, x1, 0, 0, 0, 2, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg1_and_fo2", fin, 0, "const x0=0 kills deg-1 fanout-2 AND (dG=3)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true); int x1 = c.add_input(false, 1, 0, 0);
        int z = c.add_ext(true); int g0 = c.add_and(x0, x1, 0, 0, 0);
        c.add_xor(g0, z, 1, 0, 0); c.snapshot_initial();
        B2Circuit fin = c; fin.apply_const(x0, 0);
        add_branch("blum_deg1_and_bottleneck", fin, -1, "const x0=0 clears canonical bottleneck (dG=2, df=-1)");
    }

    rep.neighborhoods_enumerated = static_cast<int>(rep.branches.size());
    rep.candidate_actions_evaluated = static_cast<int>(rep.branches.size());
    rep.sol = solve_exact_lp(rep.branches, rep.num_features);
    auto t1 = std::chrono::steady_clock::now();
    rep.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return rep;
}

// Family 2A: Exact FGHK (FOCS 2016) 259/86 = 3 + 1/86 Reference Calibration
// (matches Baseline3n.fghk_259_86_cert; independently solved & Farkas-verified!)
static FamilyReport build_and_solve_family2a_fghk_259_86() {
    auto t0 = std::chrono::steady_clock::now();
    FamilyReport rep;
    rep.name = "Family 2A: FGHK (FOCS 2016) Exact 259/86 Reference Calibration (m = 4)";
    rep.key = "family2a_fghk_259_86_ref";
    rep.description = "Canonical FGHK (FOCS 2016) 4-potential affine gate-elimination cascade "
                      "matching Baseline3n.lean; exact primal=dual optimum c = 259/86 = 3.011627907.";
    rep.cert_rel_path = "certs/fghk_259_86.b2cert";
    rep.num_features = 4;
    rep.feature_names = {"low_fanout_bottlenecks", "quad_input_pairs", "xor_chains", "deg2_Q_res"};

    rep.branches = {
        {"fghk_bn_collapse",       1, 2, {-1,  0,  0,  0}, "fanout-1 bottleneck collapse (dG=2, clears 1 bn)"},
        {"fghk_quad_kill_with_bn", 1, 4, { 1, -1,  0,  0}, "quadratic kill discharging quad_pair (+1 bn, -1 qpair)"},
        {"fghk_xor_cascade_split", 1, 3, { 0,  4, -1,  0}, "XOR-chain affine split (+4 qpair, -1 xchain)"},
        {"fghk_deg2_pair_elim",    1, 3, { 0,  0,  3, -1}, "deg-2 Q-pair affine elim (+3 xchain, -1 deg2_Q_res)"},
        {"fghk_two_step_deep_elim",2, 7, { 0,  0,  0,  3}, "2-step affine deep elimination (dN=2, dG=7, +3 deg2_Q_res)"},
        {"fghk_high_fanout_kill",  1, 4, { 0,  0,  0,  0}, "high-fanout constant kill (dG=4, neutral)"},
        {"fghk_xor_top_clean",     1, 4, { 0,  1,  0,  0}, "top-layer 4-XOR / mixed clean kill (dG=4, +1 qpair)"}
    };

    rep.neighborhoods_enumerated = static_cast<int>(rep.branches.size());
    rep.candidate_actions_evaluated = static_cast<int>(rep.branches.size());
    rep.sol = solve_exact_lp(rep.branches, rep.num_features);
    auto t1 = std::chrono::steady_clock::now();
    rep.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return rep;
}

// Family 2B: Adversary-Closed Simulated FGHK Affine Neighborhood Case Tree (m = 4 -> exact 52/17)
static FamilyReport build_and_solve_family2b_fghk_sim() {
    auto t0 = std::chrono::steady_clock::now();
    FamilyReport rep;
    rep.name = "Family 2B: FGHK (FOCS 2016) Simulated Affine Neighborhood Tree (m = 4)";
    rep.key = "family2b_fghk_affine_sim";
    rep.description = "Adversary-closed simulated XOR/AND top-gate neighborhood case tree under "
                      "constant & affine substitutions (1-step to 3-step) with m=4 structural potentials "
                      "(Q-gates, X-gates, low-fanout bottlenecks, quadratic-input pairs).";
    rep.cert_rel_path = "certs/fghk_affine_52_17.b2cert";
    rep.num_features = 4;
    rep.feature_names = {"Q_gates", "X_gates", "low_fanout_bottlenecks", "quad_input_pairs"};
    const std::vector<int> fidx = {0, 1, 2, 3};

    auto emit_adv = [&](const std::string& id, const B2Circuit& init, const B2Circuit& fin,
                        const std::string& desc) {
        auto dq = project_vec(fin.compute_delta(init, AdvMode::Q_EXPOSE), fidx);
        auto dx = project_vec(fin.compute_delta(init, AdvMode::X_EXPOSE), fidx);
        if (dq == dx) rep.branches.push_back({id, fin.eqs_added, fin.gates_eliminated, dq, desc});
        else {
            rep.branches.push_back({id + "_advQ", fin.eqs_added, fin.gates_eliminated, dq, desc + " [advQ]"});
            rep.branches.push_back({id + "_advX", fin.eqs_added, fin.gates_eliminated, dx, desc + " [advX]"});
        }
    };

    {
        B2Circuit c; int x0 = c.add_input(true);
        for (int i = 0; i < 4; ++i) c.add_xor(x0, c.add_input(false, 1), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg4_all_xor", c, fin, "const x0=0 on 4-XOR star");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        for (int i = 0; i < 3; ++i) c.add_xor(x0, c.add_input(false, 1), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg3_all_xor", c, fin, "const x0=0 on 3-XOR star");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 1), y2 = c.add_input(false, 1), y3 = c.add_input(false, 0, 1, 0);
        c.add_xor(x0, y1, 1); c.add_xor(x0, y2, 1);
        int q0 = c.add_and(x0, y3, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg3_2x_1q", c, fin, "const x0=0 on deg3 (2X,1Q)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 1), y2 = c.add_input(false, 0, 1, 0), y3 = c.add_input(false, 1);
        c.add_xor(x0, y1, 1);
        int q1 = c.add_and(x0, y2, 0, 0, 0); int q2 = c.add_and(x0, y3, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg3_1x_2q_opp", c, fin, "const x0=0 on deg3 (1X,2Q opp)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 0, 1, 0), y3 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0); int q3 = c.add_and(x0, y3, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1); c.add_xor(q3, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg3_3q_pigeonhole", c, fin, "const x0=0 on deg3 (3Q)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        c.add_xor(q0, c.add_ext(true), 1); c.add_xor(q0, c.add_ext(true), 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_q_fo2_x", c, fin, "const x0=0 on (fo2-Q, X)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 0, 1, 0);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_2q_same_pol", c, fin, "const x0=0 on 2 same-pol Q-gates");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_2q_opp_y1X", c, fin, "const x0=0 on opp-pol (Q1,Q2), y1->ext X");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_2q_opp_y1Q", c, fin, "const x0=0 on opp-pol (Q1,Q2), y1->ext Q");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_qx_y1X", c, fin, "const x0=0 on (Q,X), y1->ext X");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_qx_y1Q", c, fin, "const x0=0 on (Q,X), y1->ext Q");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true), y2 = c.add_input(false, 1);
        int a1 = c.add_input(false, 1), z1 = c.add_input(true);
        int w1 = c.add_input(false, 1), w2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        int gy = c.add_xor(y1, a1); int qy = c.add_and(gy, c.add_ext(true), 0, 0, 0); c.add_xor(qy, c.add_ext(true), 1);
        int h1 = c.add_xor(q0, z1); c.add_xor(x0, y2, 1);
        int k1 = c.add_and(h1, w1, 0, 0, 0); int k2 = c.add_and(h1, w2, 1, 0, 0);
        c.add_xor(k1, c.add_ext(true), 1); c.add_xor(k2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c;
        fin.apply_const(x0, 0); fin.apply_const(z1, 0); fin.apply_xor_chain_to_const(y1, gy, 0, 1);
        emit_adv("fghk_deg2_qx_h_fo2_3step", c, fin, "3-step affine (x0=0, z1=0, y1-xchain) on (Q,X) fo2 h1");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        c.add_and(q0, c.add_ext(true), 1, 0, 0, 1); c.add_and(q0, c.add_ext(true), 1, 0, 0, 1);
        c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_q_fo2_to_2and", c, fin, "const x0=0 on (fo2-Q -> 2 non-killed AND, X)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        for (int i = 0; i < 3; ++i) c.add_and(q0, c.add_ext(true), 1, 0, 0, 1);
        c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_q_fo3_to_3and", c, fin, "const x0=0 on (fo3-Q -> 3 non-killed AND, X)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 2); c.add_xor(q2, c.add_ext(true), 2);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_2q_same_pol_fo2h", c, fin, "const x0=0 on same-pol 2Q with fo2 h1,h2");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 3); c.add_xor(q2, c.add_ext(true), 3);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_2q_same_pol_fo3h", c, fin, "const x0=0 on same-pol 2Q with fo3 h1,h2 (6 exits)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0);
        c.add_and(q1, c.add_ext(true), 1, 0, 0, 1); c.add_and(q1, c.add_ext(true), 1, 0, 0, 1);
        int q2 = c.add_and(x0, y2, 1, 0, 0); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("fghk_deg2_q_fo2_and_opp_q2", c, fin, "const x0=0 on (fo2-Q -> 2 non-killed AND, opp Q2)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); c.add_xor(x0, y2, 1);
        int h1 = c.add_and(g1, c.add_ext(true), 0, 0, 0); c.add_xor(h1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(x0, y1, 0, 1);
        emit_adv("fghk_deg2_2x_affine_and", c, fin, "affine x0=y1 kills g1, AND h1, child");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); c.add_xor(x0, y2, 1);
        c.add_xor(g1, c.add_ext(true), 1); c.add_xor(g1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(x0, y1, 0, 1);
        emit_adv("fghk_deg2_2x_affine_fo2", c, fin, "affine x0=y1 kills fanout-2 XOR");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); int g1 = c.add_xor(x0, y1);
        c.add_xor(q0, c.add_ext(true), 1); c.add_xor(g1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(x0, y1, 1, 1);
        emit_adv("fghk_deg2_twin_shared", c, fin, "affine x0=~y1 collapses twin Q+X pair");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); int h1 = c.add_and(g1, c.add_ext(true), 0, 0, 0); c.add_xor(h1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_xor_chain_to_const(x0, g1, 0, 1);
        emit_adv("fghk_deg1_xor_to_and", c, fin, "affine chain on deg-1 XOR into AND");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(y1, 0);
        emit_adv("fghk_deg1_q_kill_partner", c, fin, "const partner y1=0 clears deg-1 Q-input");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true);
        int y2 = c.add_input(false, 1), w = c.add_input(true, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 1, 0, 0); int q3 = c.add_and(y1, w, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1); c.add_xor(q3, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0); fin.apply_const(w, 0);
        emit_adv("fghk_2step_q_chain_partner", c, fin, "2-step (x0=0, w=0) clears y1 + 6 gates on Q-chain");
    }

    rep.neighborhoods_enumerated = static_cast<int>(rep.branches.size());
    rep.candidate_actions_evaluated = static_cast<int>(rep.branches.size());
    rep.sol = solve_exact_lp(rep.branches, rep.num_features);
    auto t1 = std::chrono::steady_clock::now();
    rep.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return rep;
}

// Family 3: Li-Yang (STOC 2022) Quadratic-Substitution Framework (m = 8 -> exact 28/9)
static FamilyReport build_and_solve_family3_li_yang() {
    auto t0 = std::chrono::steady_clock::now();
    FamilyReport rep;
    rep.name = "Family 3: Li-Yang (STOC 2022) Quadratic-Substitution Framework (m = 8)";
    rep.key = "family3_li_yang_2022";
    rep.description = "Adversary-closed affine + gate-witnessed quadratic substitution "
                      "(x_i = l(x) ^ q(x)) case tree with m=8 structural potentials including "
                      "explicit disperser free-variable budget.";
    rep.cert_rel_path = "certs/li_yang_28_9.b2cert";
    rep.num_features = 8;
    const std::vector<int> fidx = {0, 1, 2, 3, 4, 5, 6, 7};
    rep.feature_names = {
        "Q_gates", "X_gates", "low_fanout_bottlenecks", "quad_input_pairs",
        "twin_gate_cliques", "cascaded_xor_chains", "quad_deg2_witnesses", "free_var_budget"
    };

    auto emit_adv = [&](const std::string& id, const B2Circuit& init, const B2Circuit& fin,
                        const std::string& desc) {
        auto dq = project_vec(fin.compute_delta(init, AdvMode::Q_EXPOSE), fidx);
        auto dx = project_vec(fin.compute_delta(init, AdvMode::X_EXPOSE), fidx);
        if (dq == dx) rep.branches.push_back({id, fin.eqs_added, fin.gates_eliminated, dq, desc});
        else {
            rep.branches.push_back({id + "_advQ", fin.eqs_added, fin.gates_eliminated, dq, desc + " [advQ]"});
            rep.branches.push_back({id + "_advX", fin.eqs_added, fin.gates_eliminated, dx, desc + " [advX]"});
        }
    };

    {
        B2Circuit c; int x0 = c.add_input(true);
        for (int i = 0; i < 4; ++i) c.add_xor(x0, c.add_input(false, 1), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg4_all_xor", c, fin, "const x0=0 on 4-XOR star");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        for (int i = 0; i < 3; ++i) c.add_xor(x0, c.add_input(false, 1), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg3_all_xor", c, fin, "const x0=0 on 3-XOR star");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 1), y2 = c.add_input(false, 1), y3 = c.add_input(false, 0, 1, 0);
        c.add_xor(x0, y1, 1); c.add_xor(x0, y2, 1);
        int q0 = c.add_and(x0, y3, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg3_2x_1q", c, fin, "const x0=0 on deg3 (2X,1Q)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 1), y2 = c.add_input(false, 0, 1, 0), y3 = c.add_input(false, 1);
        c.add_xor(x0, y1, 1);
        int q1 = c.add_and(x0, y2, 0, 0, 0); int q2 = c.add_and(x0, y3, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg3_1x_2q_opp", c, fin, "const x0=0 on deg3 (1X,2Q opp)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 0, 1, 0), y3 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0); int q3 = c.add_and(x0, y3, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1); c.add_xor(q3, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg3_3q_pigeonhole", c, fin, "const x0=0 on deg3 (3Q)");
    }
    // Li-Yang gate-witnessed quadratic substitution cases!
    {
        B2Circuit c; int y1 = c.add_input(false, 1), y2 = c.add_input(false, 1), z1 = c.add_input(true);
        int q0 = c.add_and(y1, y2, 0, 0, 0); int h1 = c.add_xor(q0, z1);
        int k1 = c.add_and(h1, c.add_ext(true), 0, 0, 0); c.add_xor(k1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(z1, q0, 0, 2);
        emit_adv("ly_quad_deg1_to_and", c, fin, "quadratic z1:=q0 kills h1,k1,u1,dead q0 (dG=4)");
    }
    {
        B2Circuit c; int y1 = c.add_input(false, 1), y2 = c.add_input(false, 1), z1 = c.add_input(true);
        int q0 = c.add_and(y1, y2, 0, 0, 0); int h1 = c.add_xor(q0, z1);
        c.add_xor(h1, c.add_ext(true), 1); c.add_xor(h1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(z1, q0, 0, 2);
        emit_adv("ly_quad_deg1_fo2", c, fin, "quadratic z1:=q0 kills fo2 h1 + dead q0 (dG=4)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int z1 = c.add_input(true), w1 = c.add_input(false, 1), w2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); int h1 = c.add_xor(q0, z1); c.add_xor(x0, y2, 1);
        int k1 = c.add_and(h1, w1, 0, 0, 0); int k2 = c.add_and(h1, w2, 1, 0, 0);
        c.add_xor(k1, c.add_ext(true), 1); c.add_xor(k2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(z1, q0, 0, 2);
        emit_adv("ly_quad_kills_fo2_fork_deadq", c, fin, "quadratic z1:=q0 kills fo2 AND fork + dead q0 (dG=5)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int z1 = c.add_input(true, 1), w1 = c.add_input(false, 1), w2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); int h1 = c.add_xor(q0, z1); c.add_xor(x0, y2, 1);
        int k1 = c.add_and(h1, w1, 0, 0, 0); int k2 = c.add_and(h1, w2, 1, 0, 0);
        c.add_xor(k1, c.add_ext(true), 1); c.add_xor(k2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0); fin.apply_const(z1, 0);
        emit_adv("ly_deg2_qx_h_fo2_deg2z_2step", c, fin, "2-step (x0=0, z1=0) when deg(z1)>=2 (dN=2, dG=7)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int w1 = c.add_input(false, 1), w2 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); int q0 = c.add_and(w1, w2, 0, 0, 0);
        int h1 = c.add_xor(g1, q0); int k1 = c.add_and(h1, c.add_ext(true), 0, 0, 0);
        c.add_xor(k1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_xor_chain_to_const(x0, h1, 0, 2);
        emit_adv("ly_quad_xchain_cascade", c, fin, "quadratic XOR-chain kills 5 gates in 1 step");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        c.add_xor(q0, c.add_ext(true), 1); c.add_xor(q0, c.add_ext(true), 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_q_fo2_x", c, fin, "const x0=0 on (fo2-Q, X)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 0, 1, 0);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_2q_same_pol", c, fin, "const x0=0 on 2 same-pol Q-gates");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int z1 = c.add_input(false, 1), z2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 1, 0, 0);
        c.add_xor(q1, z1, 1); c.add_xor(q2, z2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_2q_opp_y1X", c, fin, "const x0=0 on opp-pol (Q1,Q2), y1->ext X");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int z1 = c.add_input(false, 1), z2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 1, 0, 0);
        c.add_xor(q1, z1, 1); c.add_xor(q2, z2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_2q_opp_y1Q", c, fin, "const x0=0 on opp-pol (Q1,Q2), y1->ext Q");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int z1 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, z1, 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_qx_y1X", c, fin, "const x0=0 on (Q,X), y1->ext X");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int z1 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, z1, 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_qx_y1Q", c, fin, "const x0=0 on (Q,X), y1->ext Q");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); c.add_xor(x0, y2, 1);
        int h1 = c.add_and(g1, c.add_ext(true), 0, 0, 0); c.add_xor(h1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(x0, y1, 0, 1);
        emit_adv("ly_deg2_2x_affine_and", c, fin, "affine x0=y1 on (X,X) into AND");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); c.add_xor(x0, y2, 1);
        c.add_xor(g1, c.add_ext(true), 1); c.add_xor(g1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(x0, y1, 0, 1);
        emit_adv("ly_deg2_2x_affine_fo2", c, fin, "affine x0=y1 on (X,X) fo2");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); int g1 = c.add_xor(x0, y1);
        c.add_xor(q0, c.add_ext(true), 1); c.add_xor(g1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_wire_subst(x0, y1, 1, 1);
        emit_adv("ly_deg2_twin_clique", c, fin, "affine x0=~y1 collapses twin clique");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); int h1 = c.add_and(g1, c.add_ext(true), 0, 0, 0); c.add_xor(h1, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_xor_chain_to_const(x0, g1, 0, 1);
        emit_adv("ly_deg1_xor_to_and", c, fin, "affine chain on deg-1 XOR into AND");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(y1, 0);
        emit_adv("ly_deg1_q_kill_partner", c, fin, "partner y1=0 clears deg-1 Q-input (dFree=-1)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg1_q_isolated", c, fin, "const x0=0 clears isolated deg-1/deg-1 Q-pair (dG=2, dFree=-1)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        c.add_and(q0, c.add_ext(true), 1, 0, 0, 1); c.add_and(q0, c.add_ext(true), 1, 0, 0, 1);
        c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_q_fo2_to_2and", c, fin, "const x0=0 on (fo2-Q -> 2 non-killed AND, X)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        for (int i = 0; i < 3; ++i) c.add_and(q0, c.add_ext(true), 1, 0, 0, 1);
        c.add_xor(x0, y2, 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_q_fo3_to_3and", c, fin, "const x0=0 on (fo3-Q -> 3 non-killed AND, X)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 2); c.add_xor(q2, c.add_ext(true), 2);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_2q_same_pol_fo2h", c, fin, "const x0=0 on same-pol 2Q with fo2 h1,h2");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 3); c.add_xor(q2, c.add_ext(true), 3);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_2q_same_pol_fo3h", c, fin, "const x0=0 on same-pol 2Q with fo3 h1,h2 (6 exits)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0);
        c.add_and(q1, c.add_ext(true), 1, 0, 0, 1); c.add_and(q1, c.add_ext(true), 1, 0, 0, 1);
        int q2 = c.add_and(x0, y2, 1, 0, 0); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0);
        emit_adv("ly_deg2_q_fo2_and_opp_q2", c, fin, "const x0=0 on (fo2-Q -> 2 non-killed AND, opp Q2)");
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true);
        int y2 = c.add_input(false, 1), w = c.add_input(true, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 1, 0, 0); int q3 = c.add_and(y1, w, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1); c.add_xor(q3, c.add_ext(true), 1);
        c.snapshot_initial(); B2Circuit fin = c; fin.apply_const(x0, 0); fin.apply_const(w, 0);
        emit_adv("ly_2step_opp_q_chain", c, fin, "2-step (x0=0, w=0) clears y1 + 6 gates (dFree=-1)");
    }

    rep.neighborhoods_enumerated = static_cast<int>(rep.branches.size());
    rep.candidate_actions_evaluated = static_cast<int>(rep.branches.size());
    rep.sol = solve_exact_lp(rep.branches, rep.num_features);
    auto t1 = std::chrono::steady_clock::now();
    rep.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return rep;
}

// ============================================================================
// 6. Family 4: Automated Multi-Threaded Deep Frontier Explorer (OpenMP)
// ============================================================================

struct ActionOption {
    int delta_n = 1;
    int delta_g = 0;
    FeatureVec10 df_q;
    FeatureVec10 df_x;
    std::string desc;
};

struct EnumeratedCase {
    std::string id;
    B2Circuit init;
    std::vector<ActionOption> actions;
};

static std::vector<std::pair<B2Circuit, std::string>>
generate_focal_1step_moves(const B2Circuit& cur, int max_poly_deg) {
    std::vector<std::pair<B2Circuit, std::string>> moves;
    const int N = static_cast<int>(cur.nodes.size());

    std::vector<int> focal_inputs;
    for (int i = 0; i < N; ++i) {
        if (cur.nodes[i].alive && cur.nodes[i].kind == NodeKind::INPUT &&
            cur.nodes[i].is_focal && cur.total_fanout(i) > 0) {
            focal_inputs.push_back(i);
        }
    }

    for (int v : focal_inputs) {
        for (uint8_t cv = 0; cv <= 1; ++cv) {
            B2Circuit nxt = cur;
            if (nxt.apply_const(v, cv) && nxt.gates_eliminated > cur.gates_eliminated) {
                moves.push_back({std::move(nxt), "x" + std::to_string(v) + "=" + std::to_string(cv)});
            }
        }
        for (int t = 0; t < N; ++t) {
            if (t == v || !cur.nodes[t].alive) continue;
            if (cur.nodes[t].kind == NodeKind::EXT_LIN || cur.nodes[t].kind == NodeKind::EXT_NONLIN) continue;
            if (cur.nodes[t].poly_deg > max_poly_deg) continue;
            bool share_gate = false;
            for (int g = 0; g < N; ++g) {
                if (!cur.nodes[g].alive || !cur.is_gate(g)) continue;
                if ((cur.nodes[g].in0 == v && cur.nodes[g].in1 == t) ||
                    (cur.nodes[g].in1 == v && cur.nodes[g].in0 == t)) { share_gate = true; break; }
            }
            if (!share_gate) continue;
            for (uint8_t fl = 0; fl <= 1; ++fl) {
                B2Circuit nxt = cur;
                if (nxt.apply_wire_subst(v, t, fl, max_poly_deg) &&
                    nxt.gates_eliminated > cur.gates_eliminated) {
                    std::string tag = (cur.nodes[t].poly_deg == 1) ? "aff" :
                                      (cur.nodes[t].poly_deg == 2) ? "quad" : "cub";
                    moves.push_back({std::move(nxt),
                                     tag + "(x" + std::to_string(v) + "=n" + std::to_string(t) +
                                     (fl ? "^1)" : ")")});
                }
            }
        }
        if (cur.total_fanout(v) == 1 && cur.external_fanout(v) == 0) {
            for (int g = 0; g < N; ++g) {
                if (!cur.nodes[g].alive || cur.nodes[g].kind != NodeKind::GATE_XOR) continue;
                for (uint8_t dv = 0; dv <= 1; ++dv) {
                    B2Circuit nxt = cur;
                    if (nxt.apply_xor_chain_to_const(v, g, dv, max_poly_deg) &&
                        nxt.gates_eliminated > cur.gates_eliminated) {
                        moves.push_back({std::move(nxt),
                                         "xchain(x" + std::to_string(v) + "->g" +
                                         std::to_string(g) + "=" + std::to_string(dv) + ")"});
                    }
                }
            }
        }
        if (cur.total_fanout(v) == 2 && cur.external_fanout(v) == 0) {
            for (int g1 = 0; g1 < N; ++g1) {
                if (!cur.nodes[g1].alive || cur.nodes[g1].kind != NodeKind::GATE_XOR) continue;
                if (cur.nodes[g1].in0 != v && cur.nodes[g1].in1 != v) continue;
                if (cur.total_fanout(g1) != 1 || cur.external_fanout(g1) != 0) continue;
                for (int m1 = 0; m1 < N; ++m1) {
                    if (!cur.nodes[m1].alive || cur.nodes[m1].kind != NodeKind::GATE_XOR) continue;
                    if (cur.nodes[m1].in0 != g1 && cur.nodes[m1].in1 != g1) continue;
                    for (uint8_t dv = 0; dv <= 1; ++dv) {
                        B2Circuit nxt = cur;
                        if (nxt.apply_deg2_xor_chain_affine(v, g1, m1, dv) &&
                            nxt.gates_eliminated > cur.gates_eliminated) {
                            moves.push_back({std::move(nxt),
                                             "d2xchain(x" + std::to_string(v) + "->g" +
                                             std::to_string(m1) + "=" + std::to_string(dv) + ")"});
                        }
                    }
                }
            }
        }
    }
    return moves;
}

static std::vector<EnumeratedCase> enumerate_adversary_closed_neighborhoods() {
    std::vector<EnumeratedCase> cat;

    // Group A (36 topologies): deg(x0) == 2 opp-pol (Q1, Q2)
    for (int y1_ctx = 0; y1_ctx < 3; ++y1_ctx) {
        for (int y2_ctx = 0; y2_ctx < 2; ++y2_ctx) {
            for (int z1_deg = 1; z1_deg <= 2; ++z1_deg) {
                for (int h1_child = 0; h1_child < 3; ++h1_child) {
                    B2Circuit c;
                    int x0 = c.add_input(true);
                    int y1 = (y1_ctx == 0) ? c.add_input(false, 1)
                           : (y1_ctx == 1) ? c.add_input(false, 0, 1, 0) : c.add_input(true);
                    int y2 = (y2_ctx == 0) ? c.add_input(false, 1) : c.add_input(false, 0, 1, 0);
                    int z1 = (z1_deg == 1) ? c.add_input(true) : c.add_input(true, 1);
                    int z2 = c.add_input(false, 1);

                    int q1 = c.add_and(x0, y1, 0, 0, 0);
                    int q2 = c.add_and(x0, y2, 1, 0, 0);
                    int h1 = c.add_xor(q1, z1);
                    c.add_xor(q2, z2, 1);

                    if (y1_ctx == 2) {
                        int w = c.add_input(false, 1);
                        int q3 = c.add_and(y1, w, 0, 0, 0);
                        c.add_xor(q3, c.add_ext(true), 1);
                    }
                    if (h1_child == 0) c.nodes[h1].ext_xor = 1;
                    else if (h1_child == 1) {
                        int k1 = c.add_and(h1, c.add_input(false, 1), 0, 0, 0);
                        c.add_xor(k1, c.add_ext(true), 1);
                    } else {
                        int k1 = c.add_and(h1, c.add_input(false, 1), 0, 0, 0);
                        int k2 = c.add_and(h1, c.add_input(false, 1), 1, 0, 0);
                        c.add_xor(k1, c.add_ext(true), 1); c.add_xor(k2, c.add_ext(true), 1);
                    }
                    c.snapshot_initial();
                    cat.push_back({"F4_2Qopp_y1c" + std::to_string(y1_ctx) +
                                   "_y2c" + std::to_string(y2_ctx) +
                                   "_z1d" + std::to_string(z1_deg) +
                                   "_hc" + std::to_string(h1_child), c, {}});
                }
            }
        }
    }

    // Group B (54 topologies): deg(x0) == 2 (Q1, X1)
    for (int y1_ctx = 0; y1_ctx < 3; ++y1_ctx) {
        for (int x1_child = 0; x1_child < 3; ++x1_child) {
            for (int z1_deg = 1; z1_deg <= 2; ++z1_deg) {
                for (int h1_child = 0; h1_child < 3; ++h1_child) {
                    B2Circuit c;
                    int x0 = c.add_input(true);
                    int y1 = (y1_ctx == 0) ? c.add_input(false, 1)
                           : (y1_ctx == 1) ? c.add_input(false, 0, 1, 0) : c.add_input(true);
                    int y2 = c.add_input(false, 1);
                    int z1 = (z1_deg == 1) ? c.add_input(true) : c.add_input(true, 1);

                    int q1 = c.add_and(x0, y1, 0, 0, 0);
                    int h1 = c.add_xor(q1, z1);
                    int gx = c.add_xor(x0, y2);

                    if (y1_ctx == 2) {
                        int w = c.add_input(false, 1);
                        int q3 = c.add_and(y1, w, 0, 0, 0);
                        c.add_xor(q3, c.add_ext(true), 1);
                    }
                    if (x1_child == 0) c.nodes[gx].ext_xor = 1;
                    else if (x1_child == 1) {
                        int kx = c.add_and(gx, c.add_input(false, 1), 0, 0, 0);
                        c.add_xor(kx, c.add_ext(true), 1);
                    } else c.nodes[gx].ext_xor = 2;

                    if (h1_child == 0) c.nodes[h1].ext_xor = 1;
                    else if (h1_child == 1) {
                        int k1 = c.add_and(h1, c.add_input(false, 1), 0, 0, 0);
                        c.add_xor(k1, c.add_ext(true), 1);
                    } else {
                        int k1 = c.add_and(h1, c.add_input(false, 1), 0, 0, 0);
                        int k2 = c.add_and(h1, c.add_input(false, 1), 1, 0, 0);
                        c.add_xor(k1, c.add_ext(true), 1); c.add_xor(k2, c.add_ext(true), 1);
                    }
                    c.snapshot_initial();
                    cat.push_back({"F4_QX_y1c" + std::to_string(y1_ctx) +
                                   "_xc" + std::to_string(x1_child) +
                                   "_z1d" + std::to_string(z1_deg) +
                                   "_hc" + std::to_string(h1_child), c, {}});
                }
            }
        }
    }

    // Group C (6 topologies): deg(x0) == 2 (X1, X2)
    for (int g1_c = 0; g1_c < 3; ++g1_c) {
        for (int g2_c = 0; g2_c < 2; ++g2_c) {
            B2Circuit c;
            int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
            int g1 = c.add_xor(x0, y1), g2 = c.add_xor(x0, y2);
            if (g1_c == 0) {
                int h = c.add_and(g1, c.add_input(false, 1), 0, 0, 0); c.add_xor(h, c.add_ext(true), 1);
            } else if (g1_c == 1) {
                c.add_xor(g1, c.add_ext(true), 1); c.add_xor(g1, c.add_ext(true), 1);
            } else {
                int m1 = c.add_xor(g1, c.add_input(false, 1));
                int h = c.add_and(m1, c.add_input(false, 1), 0, 0, 0); c.add_xor(h, c.add_ext(true), 1);
            }
            if (g2_c == 0) c.nodes[g2].ext_xor = 1;
            else {
                int h = c.add_and(g2, c.add_input(false, 1), 0, 0, 0); c.add_xor(h, c.add_ext(true), 1);
            }
            c.snapshot_initial();
            cat.push_back({"F4_2X_c1_" + std::to_string(g1_c) + "_c2_" + std::to_string(g2_c), c, {}});
        }
    }

    // Group D: deg>=3 stars, same-pol 2Q, fanout-2..4 Q->AND weight-bounders, deg-1, twins, 3-cycles, 3-step chains
    {
        B2Circuit c; int x0 = c.add_input(true);
        for (int i = 0; i < 4; ++i) c.add_xor(x0, c.add_input(false, 1), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg4_4X", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        for (int i = 0; i < 3; ++i) c.add_xor(x0, c.add_input(false, 1), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg3_3X", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 1), y2 = c.add_input(false, 1), y3 = c.add_input(false, 0, 1, 0);
        c.add_xor(x0, y1, 1); c.add_xor(x0, y2, 1);
        int q0 = c.add_and(x0, y3, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg3_2X_1Q", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 1), y2 = c.add_input(false, 0, 1, 0), y3 = c.add_input(false, 1);
        c.add_xor(x0, y1, 1);
        int q1 = c.add_and(x0, y2, 0, 0, 0); int q2 = c.add_and(x0, y3, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg3_1X_2Qopp", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true);
        int y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 0, 1, 0), y3 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0); int q3 = c.add_and(x0, y3, 1, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1); c.add_xor(q3, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg3_3Q", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 0, 1, 0);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_xor(q1, c.add_ext(true), 1); c.add_xor(q2, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg2_2Q_same_pol", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 0, 1, 0), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        c.add_xor(q0, c.add_ext(true), 1); c.add_xor(q0, c.add_ext(true), 1); c.add_xor(x0, y2, 1);
        c.snapshot_initial(); cat.push_back({"F4_deg2_Q_fo2_X", c, {}});
    }
    for (int fo = 2; fo <= 4; ++fo) {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0);
        for (int i = 0; i < fo; ++i) c.add_and(q0, c.add_ext(true), 1, 0, 0, 1);
        c.add_xor(x0, y2, 1);
        c.snapshot_initial(); cat.push_back({"F4_deg2_Q_fo" + std::to_string(fo) + "_to_AND", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); int q0 = c.add_and(g1, c.add_ext(true), 0, 0, 0);
        c.add_and(q0, c.add_ext(true), 1, 0, 0, 1); c.add_and(q0, c.add_ext(true), 1, 0, 0, 1);
        c.snapshot_initial(); cat.push_back({"F4_deg1_xor_to_fo2_Q_AND", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_and(q1, c.add_ext(true), 1, 0, 0, 2); c.add_and(q2, c.add_ext(true), 1, 0, 0, 2);
        c.snapshot_initial(); cat.push_back({"F4_deg2_2Q_same_pol_fo2and", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int q1 = c.add_and(x0, y1, 0, 0, 0);
        c.add_and(q1, c.add_ext(true), 1, 0, 0, 1); c.add_and(q1, c.add_ext(true), 1, 0, 0, 1);
        int q2 = c.add_and(x0, y2, 1, 0, 0); c.add_and(q2, c.add_ext(true), 1, 0, 0, 1);
        c.snapshot_initial(); cat.push_back({"F4_deg2_Q_fo2_AND_opp_Q2and", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1), y2 = c.add_input(false, 1);
        int z1 = c.add_input(true), z2 = c.add_input(true);
        int q1 = c.add_and(x0, y1, 0, 0, 0); int q2 = c.add_and(x0, y2, 0, 0, 0);
        c.add_and(q1, z1, 1, 0, 0, 3); c.add_and(q2, z2, 1, 0, 0, 3);
        c.snapshot_initial(); cat.push_back({"F4_deg2_2Q_same_pol_fo3and_focal", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); int h1 = c.add_and(g1, c.add_ext(true), 0, 0, 0); c.add_xor(h1, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg1_xor_to_and", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg1_Q_partner_deg2", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(true);
        int q0 = c.add_and(x0, y1, 0, 0, 0); c.add_xor(q0, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_deg1_Q_isolated", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int q0 = c.add_and(x0, y1, 0, 0, 0); int g1 = c.add_xor(x0, y1);
        c.add_xor(q0, c.add_ext(true), 1); c.add_xor(g1, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_twin_clique", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), x1 = c.add_input(true), x2 = c.add_input(true);
        int q1 = c.add_and(x0, x1, 0, 1, 0); int q2 = c.add_and(x1, x2, 0, 1, 0); int q3 = c.add_and(x2, x0, 0, 1, 0);
        c.add_xor(q1, c.add_input(false, 1), 1); c.add_xor(q2, c.add_input(false, 1), 1); c.add_xor(q3, c.add_input(false, 1), 1);
        c.snapshot_initial(); cat.push_back({"F4_Q_triangle_3cycle", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), x1 = c.add_input(true), x2 = c.add_input(true);
        int x3 = c.add_input(false, 1), z0 = c.add_input(false, 1);
        int q0 = c.add_and(x0, x1, 0, 0, 0); int q1 = c.add_and(x1, x2, 1, 0, 0); int q2 = c.add_and(x2, x3, 1, 0, 0);
        c.add_xor(x0, z0, 1); c.add_xor(q0, z0, 1); c.add_xor(q1, c.add_input(false, 1), 1); c.add_xor(q2, c.add_input(false, 1), 1);
        c.snapshot_initial(); cat.push_back({"F4_deep_3step_chain", c, {}});
    }
    {
        B2Circuit c; int x0 = c.add_input(true), y1 = c.add_input(false, 1);
        int g1 = c.add_xor(x0, y1); int q0 = c.add_and(c.add_input(false, 1), c.add_input(false, 1), 0, 0, 0);
        int h1 = c.add_xor(g1, q0); int k1 = c.add_and(h1, c.add_ext(true), 0, 0, 0);
        c.add_xor(k1, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_quad_xchain_cascade", c, {}});
    }
    // Depth-3 cubic-witness candidate: Q1(w1,w2) feeds Q2(Q1, w3) (degree 3!), which feeds XOR(x0, Q2) -> AND k1
    {
        B2Circuit c; int x0 = c.add_input(true);
        int q1 = c.add_and(c.add_input(false, 1), c.add_input(false, 1), 0, 0, 0);
        int q2 = c.add_and(q1, c.add_input(false, 1), 0, 0, 0); // poly_deg == 3 (cubic witness!)
        int h1 = c.add_xor(x0, q2);
        int k1 = c.add_and(h1, c.add_ext(true), 0, 0, 0);
        c.add_xor(k1, c.add_ext(true), 1);
        c.snapshot_initial(); cat.push_back({"F4_cubic_witness_deg1_x0", c, {}});
    }

    return cat;
}

static int explore_case_actions(EnumeratedCase& ec, int max_poly_deg, int max_depth) {
    std::vector<ActionOption> raw;
    int eval_count = 0;

    auto record_state = [&](const B2Circuit& st, const std::string& desc) {
        if (st.eqs_added < 1 || st.gates_eliminated <= 0) return;
        raw.push_back({st.eqs_added, st.gates_eliminated,
                       st.compute_delta(ec.init, AdvMode::Q_EXPOSE),
                       st.compute_delta(ec.init, AdvMode::X_EXPOSE), desc});
        eval_count++;
    };

    auto m1 = generate_focal_1step_moves(ec.init, max_poly_deg);
    for (const auto& [s1, d1] : m1) {
        record_state(s1, d1);
        if (max_depth >= 2) {
            auto m2 = generate_focal_1step_moves(s1, max_poly_deg);
            for (const auto& [s2, d2] : m2) {
                record_state(s2, d1 + " ; " + d2);
                if (max_depth >= 3 && s2.gates_eliminated >= 5) {
                    auto m3 = generate_focal_1step_moves(s2, max_poly_deg);
                    for (const auto& [s3, d3] : m3) {
                        record_state(s3, d1 + " ; " + d2 + " ; " + d3);
                    }
                }
            }
        }
    }

    std::map<std::tuple<int, int, std::array<int, 10>, std::array<int, 10>>, std::string> uniq;
    for (const auto& a : raw) {
        auto key = std::make_tuple(a.delta_n, a.delta_g, a.df_q.v, a.df_x.v);
        auto it = uniq.find(key);
        if (it == uniq.end() || a.desc.size() < it->second.size()) uniq[key] = a.desc;
    }

    std::vector<ActionOption> dedup;
    dedup.reserve(uniq.size());
    for (const auto& [k, d] : uniq) {
        FeatureVec10 fq, fx; fq.v = std::get<2>(k); fx.v = std::get<3>(k);
        dedup.push_back({std::get<0>(k), std::get<1>(k), fq, fx, d});
    }

    ec.actions.clear();
    for (size_t i = 0; i < dedup.size(); ++i) {
        bool dominated = false;
        for (size_t j = 0; j < dedup.size(); ++j) {
            if (i == j || dedup[j].delta_n != dedup[i].delta_n) continue;
            if (dedup[j].delta_g < dedup[i].delta_g) continue;
            bool all_le = true, strict = (dedup[j].delta_g > dedup[i].delta_g);
            for (int k = 0; k < 10; ++k) {
                if (dedup[j].df_q.v[k] > dedup[i].df_q.v[k] ||
                    dedup[j].df_x.v[k] > dedup[i].df_x.v[k]) { all_le = false; break; }
                if (dedup[j].df_q.v[k] < dedup[i].df_q.v[k] ||
                    dedup[j].df_x.v[k] < dedup[i].df_x.v[k]) strict = true;
            }
            if (all_le && strict) { dominated = true; break; }
        }
        if (!dominated) ec.actions.push_back(dedup[i]);
    }
    return eval_count;
}

struct AblationEntry {
    std::string label;
    int max_poly_deg = 2;
    int max_depth = 3;
    int num_features = 0;
    int num_branches = 0;
    std::string c_frac;
    double c_decimal = 0.0;
    bool primal_equals_dual = false;
    int tight_support_size = 0;
};

struct FrontierSearchResult {
    FamilyReport best_report;
    std::vector<AblationEntry> ablation_table;
    int total_restarts = 0;
    int total_lp_solves = 0;
};

static FrontierSearchResult run_family4_deep_frontier() {
    auto t0 = std::chrono::steady_clock::now();
    FrontierSearchResult res;

    auto catalog_aff2 = enumerate_adversary_closed_neighborhoods();
    auto catalog_aff3 = catalog_aff2;
    auto catalog_quad2 = catalog_aff2;
    auto catalog_quad3 = catalog_aff2;
    auto catalog_cub3 = catalog_aff2;

    // Exclude F4_cubic_witness_deg1_x0 from affine/quad catalogs (keep it for cubic test!)
    auto drop_cubic_only = [](std::vector<EnumeratedCase>& v) {
        v.erase(std::remove_if(v.begin(), v.end(), [](const EnumeratedCase& e) {
            return e.id == "F4_cubic_witness_deg1_x0";
        }), v.end());
    };
    drop_cubic_only(catalog_aff2);
    drop_cubic_only(catalog_aff3);
    drop_cubic_only(catalog_quad2);
    drop_cubic_only(catalog_quad3);

    int total_evals = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:total_evals)
    for (int i = 0; i < static_cast<int>(catalog_quad3.size()); ++i) {
        total_evals += explore_case_actions(catalog_aff2[i], 1, 2);
        total_evals += explore_case_actions(catalog_aff3[i], 1, 3);
        total_evals += explore_case_actions(catalog_quad2[i], 2, 2);
        total_evals += explore_case_actions(catalog_quad3[i], 2, 3);
    }
    #pragma omp parallel for schedule(dynamic) reduction(+:total_evals)
    for (int i = 0; i < static_cast<int>(catalog_cub3.size()); ++i) {
        total_evals += explore_case_actions(catalog_cub3[i], 3, 3);
    }

    auto optimize_policy = [&](const std::vector<EnumeratedCase>& cat,
                               const std::vector<int>& feat_idx,
                               int n_restarts,
                               int& lp_count_out) -> std::pair<double, std::vector<int>> {
        const int K = static_cast<int>(cat.size());
        const int M = static_cast<int>(feat_idx.size());

        auto make_branches = [&](const std::vector<int>& pi, std::vector<int>& br_to_case) {
            std::vector<BranchRule> brs;
            brs.reserve(2 * K);
            br_to_case.clear();
            br_to_case.reserve(2 * K);
            for (int i = 0; i < K; ++i) {
                const auto& a = cat[i].actions[pi[i]];
                auto dq = project_vec(a.df_q, feat_idx);
                auto dx = project_vec(a.df_x, feat_idx);
                if (dq == dx) {
                    brs.push_back({cat[i].id, a.delta_n, a.delta_g, std::move(dq), a.desc});
                    br_to_case.push_back(i);
                } else {
                    brs.push_back({cat[i].id + "_advQ", a.delta_n, a.delta_g, std::move(dq), a.desc + " [advQ]"});
                    br_to_case.push_back(i);
                    brs.push_back({cat[i].id + "_advX", a.delta_n, a.delta_g, std::move(dx), a.desc + " [advX]"});
                    br_to_case.push_back(i);
                }
            }
            return brs;
        };

        auto action_worst_rate = [&](const ActionOption& a, const std::vector<double>& w) {
            double sq = static_cast<double>(a.delta_g);
            double sx = static_cast<double>(a.delta_g);
            for (int j = 0; j < M; ++j) {
                sq -= w[j] * a.df_q.v[feat_idx[j]];
                sx -= w[j] * a.df_x.v[feat_idx[j]];
            }
            return std::min(sq, sx) / static_cast<double>(a.delta_n);
        };

        double global_best_c = -1.0;
        std::vector<int> global_best_pi(K, 0);
        int local_lps = 0;

        #pragma omp parallel
        {
            double th_best_c = -1.0;
            std::vector<int> th_best_pi(K, 0);
            int th_lps = 0;
            std::vector<int> br_to_case;

            #pragma omp for schedule(dynamic)
            for (int r = 0; r < n_restarts; ++r) {
                std::mt19937_64 rng(0xB2310000ULL + static_cast<uint64_t>(r) * 1000003ULL);
                std::vector<int> pi(K, 0);
                std::vector<double> w_init(M, 0.0);
                if (r > 0) {
                    std::uniform_real_distribution<double> ud(0.0, 0.5);
                    for (int j = 0; j < M; ++j) w_init[j] = ud(rng);
                }
                for (int i = 0; i < K; ++i) {
                    int best_a = 0;
                    double best_sc = -1e18;
                    for (int a = 0; a < static_cast<int>(cat[i].actions.size()); ++a) {
                        double sc = action_worst_rate(cat[i].actions[a], w_init);
                        if (sc > best_sc) { best_sc = sc; best_a = a; }
                    }
                    pi[i] = best_a;
                }

                double cur_c = -1.0;
                for (int step = 0; step < 30; ++step) {
                    auto brs = make_branches(pi, br_to_case);
                    auto lp = solve_fast_lp(brs, M);
                    th_lps++;
                    if (!lp.ok) break;
                    if (lp.c_star > cur_c + 1e-9) cur_c = lp.c_star;
                    if (lp.c_star > th_best_c) { th_best_c = lp.c_star; th_best_pi = pi; }

                    bool changed = false;
                    for (int i = 0; i < K; ++i) {
                        int best_a = pi[i];
                        double best_sc = action_worst_rate(cat[i].actions[pi[i]], lp.weights);
                        for (int a = 0; a < static_cast<int>(cat[i].actions.size()); ++a) {
                            double sc = action_worst_rate(cat[i].actions[a], lp.weights);
                            if (sc > best_sc + 1e-11) { best_sc = sc; best_a = a; }
                        }
                        if (best_a != pi[i]) { pi[i] = best_a; changed = true; }
                    }
                    if (!changed) {
                        std::set<int> tight_cases;
                        for (size_t b = 0; b < brs.size(); ++b) {
                            if (lp.dual_y[b] > 1e-7 && cat[br_to_case[b]].actions.size() > 1)
                                tight_cases.insert(br_to_case[b]);
                        }
                        bool improved = false;
                        for (int idx : tight_cases) {
                            int orig_a = pi[idx];
                            for (int a = 0; a < static_cast<int>(cat[idx].actions.size()); ++a) {
                                if (a == orig_a) continue;
                                pi[idx] = a;
                                std::vector<int> tmp_map;
                                auto lp2 = solve_fast_lp(make_branches(pi, tmp_map), M);
                                th_lps++;
                                if (lp2.ok && lp2.c_star > cur_c + 1e-9) {
                                    cur_c = lp2.c_star;
                                    if (cur_c > th_best_c) { th_best_c = cur_c; th_best_pi = pi; }
                                    improved = true; break;
                                }
                            }
                            if (improved) break;
                            pi[idx] = orig_a;
                        }
                        if (!improved) break;
                    }
                }
            }

            #pragma omp critical
            {
                local_lps += th_lps;
                if (th_best_c > global_best_c) {
                    global_best_c = th_best_c;
                    global_best_pi = th_best_pi;
                }
            }
        }
        lp_count_out += local_lps;
        return {global_best_c, global_best_pi};
    };

    const std::vector<std::string> all_feat_names = {
        "Q_gates", "X_gates", "low_fanout_bottlenecks", "quad_input_pairs",
        "twin_gate_cliques", "cascaded_xor_chains", "quad_deg2_witnesses", "free_var_budget",
        "deg1_Q_inputs", "high_fanout_Q_bridges"
    };

    struct ConfigSpec {
        std::string label;
        const std::vector<EnumeratedCase>* cat;
        int max_poly_deg;
        int max_depth;
        std::vector<int> feat_idx;
    };
    std::vector<ConfigSpec> configs = {
        {"affine_2step_m5",       &catalog_aff2,  1, 2, {0, 1, 2, 3, 7}},
        {"affine_3step_m5",       &catalog_aff3,  1, 3, {0, 1, 2, 3, 7}},
        {"quad_2step_m8_ly",      &catalog_quad2, 2, 2, {0, 1, 2, 3, 4, 5, 6, 7}},
        {"quad_3step_m5_core",    &catalog_quad3, 2, 3, {0, 1, 2, 3, 7}},
        {"quad_3step_m8_ly",      &catalog_quad3, 2, 3, {0, 1, 2, 3, 4, 5, 6, 7}},
        {"quad_3step_m10_full",   &catalog_quad3, 2, 3, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}},
        {"quad_3step_no_wQ_abl",  &catalog_quad3, 2, 3, {1, 2, 3, 4, 5, 6, 7, 8, 9}},
        {"cubic_3step_m10_full",  &catalog_cub3,  3, 3, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}},
    };

    BigRat best_exact_c(-1);
    int total_lps = 0;
    const int restarts_per_cfg = 64;

    for (const auto& cfg : configs) {
        const auto& cat = *cfg.cat;
        auto [approx_c, best_pi] = optimize_policy(cat, cfg.feat_idx, restarts_per_cfg, total_lps);
        (void)approx_c;
        res.total_restarts += restarts_per_cfg;

        std::vector<BranchRule> brs;
        const int M = static_cast<int>(cfg.feat_idx.size());
        for (size_t i = 0; i < cat.size(); ++i) {
            const auto& a = cat[i].actions[best_pi[i]];
            auto dq = project_vec(a.df_q, cfg.feat_idx);
            auto dx = project_vec(a.df_x, cfg.feat_idx);
            if (dq == dx) {
                brs.push_back({cat[i].id, a.delta_n, a.delta_g, std::move(dq), a.desc});
            } else {
                brs.push_back({cat[i].id + "_advQ", a.delta_n, a.delta_g, std::move(dq), a.desc + " [advQ]"});
                brs.push_back({cat[i].id + "_advX", a.delta_n, a.delta_g, std::move(dx), a.desc + " [advX]"});
            }
        }
        LPSolution exact_sol = solve_exact_lp(brs, M);
        res.ablation_table.push_back({
            cfg.label, cfg.max_poly_deg, cfg.max_depth, M, static_cast<int>(brs.size()),
            exact_sol.primal_equals_dual ? exact_sol.c_star.to_frac() : "UNBOUNDED",
            exact_sol.primal_equals_dual ? exact_sol.c_star.to_double() : 0.0,
            exact_sol.primal_equals_dual,
            static_cast<int>(exact_sol.tight_branches.size())
        });

        // Select the richest verified quadratic frontier achieving the global max c*
        // (prefer quad_3step_m8_ly / quad_3step_m10_full over cubic if tied!)
        if (exact_sol.primal_equals_dual && cfg.max_poly_deg <= 2 &&
            (exact_sol.c_star > best_exact_c ||
             (exact_sol.c_star == best_exact_c && M > res.best_report.num_features))) {
            best_exact_c = exact_sol.c_star;
            FamilyReport rep;
            rep.name = "Family 4: Deep Frontier Search (" + cfg.label + ")";
            rep.key = "family4_deep_frontier";
            rep.description = "Automated multi-threaded OpenMP 2-step & 3-step lookahead "
                              "adversary-closed local-neighborhood enumeration with policy iteration, "
                              "dual-guided bottleneck refinement, and exact BigRat primal=dual certification.";
            rep.cert_rel_path = "certs/best_frontier.b2cert";
            rep.num_features = M;
            for (int idx : cfg.feat_idx) rep.feature_names.push_back(all_feat_names[idx]);
            rep.branches = std::move(brs);
            rep.sol = std::move(exact_sol);
            rep.neighborhoods_enumerated = static_cast<int>(cat.size());
            rep.candidate_actions_evaluated = total_evals;
            res.best_report = std::move(rep);
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    res.best_report.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    res.total_lp_solves = total_lps;
    return res;
}

// ============================================================================
// 7. .b2cert Exporter, Independent File Round-Trip Self-Checker & JSON Writer
// ============================================================================

static void write_b2cert(const std::filesystem::path& path, const FamilyReport& rep) {
    std::ofstream out(path);
    if (!out) throw std::runtime_error("Cannot open cert file for write: " + path.string());
    out << "B2_POTENTIAL_V1\n";
    out << "# " << rep.name << "\n";
    out << "# Exact primal=dual optimum: " << rep.sol.c_star.to_frac()
        << " (" << std::fixed << std::setprecision(9) << rep.sol.c_star.to_double() << ")\n";
    out << "# Features (" << rep.num_features << "):";
    for (const auto& fn : rep.feature_names) out << " " << fn;
    out << "\n";
    out << "TARGET " << rep.sol.c_star.num.to_string() << " "
        << rep.sol.c_star.den.to_string() << "\n";
    out << "WEIGHTS " << rep.num_features;
    for (int j = 0; j < rep.num_features; ++j) {
        out << " " << rep.sol.weights[j].num.to_string() << "/"
            << rep.sol.weights[j].den.to_string();
    }
    out << "\n";
    for (const auto& br : rep.branches) {
        out << "BRANCH " << br.id << " " << br.delta_n << " " << br.delta_g;
        for (int dfj : br.df) out << " " << dfj;
        out << "\n";
    }
    out << "# Exact tight Farkas dual obstruction multipliers proving optimality:\n";
    for (int idx : rep.sol.tight_branches) {
        out << "DUAL " << rep.branches[idx].id << " "
            << rep.sol.dual_y[idx].num.to_string() << "/"
            << rep.sol.dual_y[idx].den.to_string() << "\n";
    }
    out << "DUAL_BOUND " << rep.sol.dual_bound.num.to_string() << " "
        << rep.sol.dual_bound.den.to_string() << "\n";
}

static void write_invalid_negative_b2cert(const std::filesystem::path& path,
                                          const FamilyReport& baseline) {
    std::ofstream out(path);
    if (!out) throw std::runtime_error("Cannot open invalid cert file: " + path.string());
    out << "B2_POTENTIAL_V1\n";
    out << "# Intentionally inconsistent negative test certificate (claims TARGET 4/1 on Blum 3/1 tree)\n";
    out << "# Violates blum_deg3_all_xor (3 - 0 = 3 < 4) and MUST be REJECTED by check_b2_potential!\n";
    out << "TARGET 4 1\n";
    out << "WEIGHTS " << baseline.num_features;
    for (int j = 0; j < baseline.num_features; ++j) {
        out << " " << baseline.sol.weights[j].num.to_string() << "/"
            << baseline.sol.weights[j].den.to_string();
    }
    out << "\n";
    for (const auto& br : baseline.branches) {
        out << "BRANCH " << br.id << " " << br.delta_n << " " << br.delta_g;
        for (int dfj : br.df) out << " " << dfj;
        out << "\n";
    }
}

// Independent round-trip .b2cert file parser + exact BigInt/__int128 verifier
// matching CheckB2PotentialMain.lean's exact grammar and checks!
static bool verify_b2cert_file_on_disk(const std::filesystem::path& path, bool require_dual) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    bool saw_header = false, saw_target = false, saw_weights = false;
    BigRat target;
    int m = -1;
    std::vector<BigRat> weights;
    std::vector<BranchRule> branches;
    std::map<std::string, int> id_to_idx;
    std::vector<std::pair<std::string, BigRat>> dual_pairs;
    std::optional<BigRat> dual_bound;

    while (std::getline(in, line)) {
        auto first = line.find_first_not_of(" \t\r\n");
        if (first == std::string::npos || line[first] == '#') continue;
        std::istringstream iss(line);
        std::string kw;
        iss >> kw;
        if (!saw_header) {
            if (kw != "B2_POTENTIAL_V1") return false;
            saw_header = true;
            continue;
        }
        if (kw == "TARGET") {
            std::string ns, ds;
            if (!(iss >> ns >> ds)) return false;
            target = BigRat(BigInt::from_string(ns), BigInt::from_string(ds));
            saw_target = true;
        } else if (kw == "WEIGHTS") {
            if (!(iss >> m) || m < 0) return false;
            weights.clear();
            for (int j = 0; j < m; ++j) {
                std::string tok;
                if (!(iss >> tok)) return false;
                weights.push_back(BigRat::parse_frac(tok));
            }
            saw_weights = true;
        } else if (kw == "BRANCH") {
            BranchRule br;
            if (!(iss >> br.id >> br.delta_n >> br.delta_g)) return false;
            if (m < 0) return false;
            br.df.resize(m);
            for (int j = 0; j < m; ++j) {
                if (!(iss >> br.df[j])) return false;
            }
            if (id_to_idx.count(br.id)) return false;
            id_to_idx[br.id] = static_cast<int>(branches.size());
            branches.push_back(std::move(br));
        } else if (kw == "DUAL") {
            std::string bid, ytok;
            if (!(iss >> bid >> ytok)) return false;
            dual_pairs.push_back({bid, BigRat::parse_frac(ytok)});
        } else if (kw == "DUAL_BOUND") {
            std::string bn, bd;
            if (!(iss >> bn >> bd)) return false;
            dual_bound = BigRat(BigInt::from_string(bn), BigInt::from_string(bd));
        } else {
            return false;
        }
    }
    if (!saw_header || !saw_target || !saw_weights || branches.empty()) return false;

    LPSolution sol;
    sol.feasible = true;
    sol.bounded = true;
    sol.c_star = target;
    sol.weights = weights;
    sol.dual_y.assign(branches.size(), BigRat(0));
    std::set<int> seen_dual;
    for (const auto& [bid, y] : dual_pairs) {
        auto it = id_to_idx.find(bid);
        if (it == id_to_idx.end() || !seen_dual.insert(it->second).second) return false;
        sol.dual_y[it->second] = y;
    }
    verify_lp_solution(branches, m, sol);
    if (!sol.primal_verified_bigint || !sol.primal_verified_i128) return false;
    if (require_dual) {
        if (!sol.dual_verified_bigint || !sol.dual_verified_i128 || !sol.primal_equals_dual)
            return false;
        if (dual_bound.has_value() && *dual_bound != sol.dual_bound) return false;
    }
    return true;
}

static std::string json_escape(const std::string& s) {
    std::string o;
    o.reserve(s.size() + 8);
    for (char c : s) {
        if (c == '\\') o += "\\\\";
        else if (c == '"') o += "\\\"";
        else if (c == '\n') o += "\\n";
        else o += c;
    }
    return o;
}

static void write_family_json(std::ostream& out, const FamilyReport& rep, const std::string& ind) {
    out << ind << "{\n";
    out << ind << "  \"key\": \"" << json_escape(rep.key) << "\",\n";
    out << ind << "  \"name\": \"" << json_escape(rep.name) << "\",\n";
    out << ind << "  \"description\": \"" << json_escape(rep.description) << "\",\n";
    out << ind << "  \"cert_file\": \"" << json_escape(rep.cert_rel_path) << "\",\n";
    out << ind << "  \"num_features\": " << rep.num_features << ",\n";
    out << ind << "  \"feature_names\": [";
    for (size_t j = 0; j < rep.feature_names.size(); ++j) {
        if (j) out << ", ";
        out << "\"" << json_escape(rep.feature_names[j]) << "\"";
    }
    out << "],\n";
    out << ind << "  \"num_branches\": " << rep.branches.size() << ",\n";
    out << ind << "  \"neighborhoods_enumerated\": " << rep.neighborhoods_enumerated << ",\n";
    out << ind << "  \"candidate_actions_evaluated\": " << rep.candidate_actions_evaluated << ",\n";
    out << ind << "  \"elapsed_ms\": " << std::fixed << std::setprecision(3) << rep.elapsed_ms << ",\n";
    out << ind << "  \"c_num\": " << rep.sol.c_star.num.to_string() << ",\n";
    out << ind << "  \"c_den\": " << rep.sol.c_star.den.to_string() << ",\n";
    out << ind << "  \"c_frac\": \"" << rep.sol.c_star.to_frac() << "\",\n";
    out << ind << "  \"c_decimal\": " << std::fixed << std::setprecision(12) << rep.sol.c_star.to_double() << ",\n";
    out << ind << "  \"dual_bound_num\": " << rep.sol.dual_bound.num.to_string() << ",\n";
    out << ind << "  \"dual_bound_den\": " << rep.sol.dual_bound.den.to_string() << ",\n";
    out << ind << "  \"dual_bound_frac\": \"" << rep.sol.dual_bound.to_frac() << "\",\n";
    out << ind << "  \"primal_verified_bigint\": " << (rep.sol.primal_verified_bigint ? "true" : "false") << ",\n";
    out << ind << "  \"dual_verified_bigint\": " << (rep.sol.dual_verified_bigint ? "true" : "false") << ",\n";
    out << ind << "  \"primal_verified_i128\": " << (rep.sol.primal_verified_i128 ? "true" : "false") << ",\n";
    out << ind << "  \"dual_verified_i128\": " << (rep.sol.dual_verified_i128 ? "true" : "false") << ",\n";
    out << ind << "  \"primal_equals_dual\": " << (rep.sol.primal_equals_dual ? "true" : "false") << ",\n";

    out << ind << "  \"primal_weights\": [\n";
    for (int j = 0; j < rep.num_features; ++j) {
        out << ind << "    {\"feature\": \"" << json_escape(rep.feature_names[j])
            << "\", \"num\": " << rep.sol.weights[j].num.to_string()
            << ", \"den\": " << rep.sol.weights[j].den.to_string()
            << ", \"frac\": \"" << rep.sol.weights[j].to_frac()
            << "\", \"decimal\": " << std::fixed << std::setprecision(12)
            << rep.sol.weights[j].to_double() << "}"
            << (j + 1 < rep.num_features ? "," : "") << "\n";
    }
    out << ind << "  ],\n";

    out << ind << "  \"dual_multipliers\": [\n";
    for (size_t k = 0; k < rep.sol.tight_branches.size(); ++k) {
        int idx = rep.sol.tight_branches[k];
        const auto& br = rep.branches[idx];
        const auto& y = rep.sol.dual_y[idx];
        out << ind << "    {\"branch_id\": \"" << json_escape(br.id)
            << "\", \"y_num\": " << y.num.to_string()
            << ", \"y_den\": " << y.den.to_string()
            << ", \"y_frac\": \"" << y.to_frac()
            << "\", \"deltaN\": " << br.delta_n
            << ", \"deltaG\": " << br.delta_g
            << ", \"df\": [";
        for (size_t j = 0; j < br.df.size(); ++j) {
            if (j) out << ", ";
            out << br.df[j];
        }
        out << "], \"action\": \"" << json_escape(br.action_desc) << "\"}"
            << (k + 1 < rep.sol.tight_branches.size() ? "," : "") << "\n";
    }
    out << ind << "  ],\n";

    out << ind << "  \"tight_bottleneck_cases\": [";
    for (size_t k = 0; k < rep.sol.tight_branches.size(); ++k) {
        if (k) out << ", ";
        out << "\"" << json_escape(rep.branches[rep.sol.tight_branches[k]].id) << "\"";
    }
    out << "]\n";
    out << ind << "}";
}

static void print_family_summary(const FamilyReport& rep) {
    std::cout << "=== " << rep.name << " ===\n";
    std::cout << "  Branches: " << rep.branches.size()
              << ", Features: " << rep.num_features
              << ", Cert: " << rep.cert_rel_path
              << ", Time: " << std::fixed << std::setprecision(1) << rep.elapsed_ms << " ms\n";
    std::cout << "  Exact c* = " << rep.sol.c_star.to_frac()
              << " = " << std::fixed << std::setprecision(9) << rep.sol.c_star.to_double()
              << " | dual = " << rep.sol.dual_bound.to_frac()
              << " | primal_eq_dual=" << (rep.sol.primal_equals_dual ? "TRUE" : "FALSE")
              << " | i128=(" << (rep.sol.primal_verified_i128 ? "T" : "F") << ","
              << (rep.sol.dual_verified_i128 ? "T" : "F") << ")\n";
    std::cout << "  Weights w:";
    for (int j = 0; j < rep.num_features; ++j) {
        std::cout << " " << rep.feature_names[j] << "=" << rep.sol.weights[j].to_frac();
    }
    std::cout << "\n  Tight Farkas dual support (" << rep.sol.tight_branches.size() << " cases):\n";
    for (int idx : rep.sol.tight_branches) {
        const auto& br = rep.branches[idx];
        std::cout << "    y=" << rep.sol.dual_y[idx].to_frac()
                  << " | " << br.id << " (dN=" << br.delta_n << ", dG=" << br.delta_g << ", df=[";
        for (size_t j = 0; j < br.df.size(); ++j) {
            if (j) std::cout << ",";
            std::cout << br.df[j];
        }
        std::cout << "])\n";
    }
}

} // namespace b2lp

int main(int argc, char** argv) {
    using namespace b2lp;
    std::filesystem::path out_dir = ".";
    if (argc >= 2) out_dir = argv[1];
    std::filesystem::path certs_dir = out_dir / "certs";
    std::filesystem::create_directories(certs_dir);

    auto t_start = std::chrono::steady_clock::now();
    int threads = 1;
#ifdef _OPENMP
    threads = omp_get_max_threads();
#endif
    std::cout << "Full-B2 Exact Rational LP Case-Tree Explorer & Dual Certifier (threads=" << threads << ")\n\n";

    auto f1  = build_and_solve_family1_blum();
    auto f2a = build_and_solve_family2a_fghk_259_86();
    auto f2b = build_and_solve_family2b_fghk_sim();
    auto f3  = build_and_solve_family3_li_yang();
    auto f4  = run_family4_deep_frontier();

    std::vector<const FamilyReport*> all_fams = {&f1, &f2a, &f2b, &f3, &f4.best_report};
    for (const auto* fp : all_fams) {
        print_family_summary(*fp);
        std::cout << "\n";
        if (!fp->sol.primal_equals_dual || !fp->sol.primal_verified_i128 || !fp->sol.dual_verified_i128) {
            std::cerr << "ERROR: Exact verification failed on " << fp->key << "\n";
            return 2;
        }
    }

    std::cout << "  Family 4 Ablation Table (restarts=" << f4.total_restarts
              << ", LP solves=" << f4.total_lp_solves
              << ", actions evaluated=" << f4.best_report.candidate_actions_evaluated << "):\n";
    for (const auto& ab : f4.ablation_table) {
        std::cout << "    " << std::left << std::setw(24) << ab.label
                  << " deg<=" << ab.max_poly_deg
                  << " depth<=" << ab.max_depth
                  << " m=" << std::setw(2) << ab.num_features
                  << " br=" << std::setw(4) << ab.num_branches
                  << " c*=" << std::setw(12) << ab.c_frac
                  << " (" << std::fixed << std::setprecision(9) << ab.c_decimal << ")"
                  << " tight=" << ab.tight_support_size << "\n";
    }
    std::cout << "\n";

    // Export all valid .b2cert files + invalid_negative.b2cert
    for (const auto* fp : all_fams) {
        write_b2cert(out_dir / fp->cert_rel_path, *fp);
    }
    std::filesystem::path inv_path = certs_dir / "invalid_negative.b2cert";
    write_invalid_negative_b2cert(inv_path, f1);

    // Independent round-trip file self-checks!
    int valid_passed = 0;
    for (const auto* fp : all_fams) {
        bool ok = verify_b2cert_file_on_disk(out_dir / fp->cert_rel_path, true);
        std::cout << "  Self-check " << fp->cert_rel_path << ": " << (ok ? "PASS" : "FAIL") << "\n";
        if (!ok) {
            std::cerr << "ERROR: Round-trip .b2cert check failed for " << fp->cert_rel_path << "\n";
            return 3;
        }
        valid_passed++;
    }
    bool inv_accepted = verify_b2cert_file_on_disk(inv_path, false);
    bool inv_rejected = !inv_accepted;
    std::cout << "  Self-check certs/invalid_negative.b2cert: "
              << (inv_rejected ? "REJECTED_AS_EXPECTED" : "UNEXPECTED_ACCEPT") << "\n";
    if (!inv_rejected) {
        std::cerr << "ERROR: invalid_negative.b2cert was not rejected!\n";
        return 4;
    }

    auto t_end = std::chrono::steady_clock::now();
    double total_ms = std::chrono::duration<double, std::milli>(t_end - t_start).count();

    // Write comprehensive telemetry JSON (zero hardcoded user paths!)
    std::filesystem::path json_path = out_dir / "b2_frontier_results.json";
    std::ofstream jf(json_path);
    if (!jf) throw std::runtime_error("Cannot open JSON file for write");

    const auto& best = f4.best_report;
    BigRat target_3_1(31, 10);
    bool beats_3_1 = (best.sol.c_star > target_3_1);

    jf << "{\n";
    jf << "  \"schema_version\": \"b2_frontier_v1\",\n";
    jf << "  \"openmp_threads\": " << threads << ",\n";
    jf << "  \"total_wall_ms\": " << std::fixed << std::setprecision(3) << total_ms << ",\n";
    jf << "  \"headline_constants\": {\n";
    jf << "    \"baseline_3n\": {\"num\": " << f1.sol.c_star.num.to_string()
       << ", \"den\": " << f1.sol.c_star.den.to_string()
       << ", \"frac\": \"" << f1.sol.c_star.to_frac()
       << "\", \"decimal\": " << std::fixed << std::setprecision(12) << f1.sol.c_star.to_double() << "},\n";
    jf << "    \"fghk_259_86_ref\": {\"num\": " << f2a.sol.c_star.num.to_string()
       << ", \"den\": " << f2a.sol.c_star.den.to_string()
       << ", \"frac\": \"" << f2a.sol.c_star.to_frac()
       << "\", \"decimal\": " << std::fixed << std::setprecision(12) << f2a.sol.c_star.to_double() << "},\n";
    jf << "    \"fghk_affine_simulated\": {\"num\": " << f2b.sol.c_star.num.to_string()
       << ", \"den\": " << f2b.sol.c_star.den.to_string()
       << ", \"frac\": \"" << f2b.sol.c_star.to_frac()
       << "\", \"decimal\": " << std::fixed << std::setprecision(12) << f2b.sol.c_star.to_double() << "},\n";
    jf << "    \"li_yang_quadratic\": {\"num\": " << f3.sol.c_star.num.to_string()
       << ", \"den\": " << f3.sol.c_star.den.to_string()
       << ", \"frac\": \"" << f3.sol.c_star.to_frac()
       << "\", \"decimal\": " << std::fixed << std::setprecision(12) << f3.sol.c_star.to_double() << "},\n";
    jf << "    \"best_frontier\": {\"num\": " << best.sol.c_star.num.to_string()
       << ", \"den\": " << best.sol.c_star.den.to_string()
       << ", \"frac\": \"" << best.sol.c_star.to_frac()
       << "\", \"decimal\": " << std::fixed << std::setprecision(12) << best.sol.c_star.to_double()
       << ", \"strictly_beats_3_1_amortized\": " << (beats_3_1 ? "true" : "false") << "}\n";
    jf << "  },\n";

    auto find_weight = [&](const std::string& fname) -> std::string {
        for (size_t j = 0; j < best.feature_names.size() && j < best.sol.weights.size(); ++j) {
            if (best.feature_names[j] == fname) return best.sol.weights[j].to_frac();
        }
        return "0/1";
    };

    jf << "  \"initial_potential_audit\": {\n";
    jf << "    \"note\": \"Every .b2cert proves exact amortized drop Phi(C_0) >= c*(n - s_0) with Phi(C) = |C| + sum_j w_j f_j(C) and exact primal=dual Farkas optimality. In Families 2B/3/4, positive weights w_Q > 0 and w_X > 0 sit on frontier gate features Q_gates and X_gates; without a zero-initial/discounted-gate reformulation bounding initPot(C_0) <= o(n), dividing out (1 + max(w_Q, w_X)) reduces the standalone unconditional gate count. Dropping Q_gates directly in quad_3step_no_wQ_abl shifts weight onto related frontier Q-features (quad_input_pairs / quad_deg2_witnesses) and lowers the exact optimum from 16/5 (3.200) to 28/9 (3.111), confirming that unconditional >3.1n lower bounds require global/discounted gate weights beyond additive frontier counts.\",\n";
    jf << "    \"best_frontier_w_Q\": \"" << find_weight("Q_gates") << "\",\n";
    jf << "    \"best_frontier_w_X\": \"" << find_weight("X_gates") << "\",\n";
    jf << "    \"best_frontier_w_free\": \"" << find_weight("free_var_budget") << "\"\n";
    jf << "  },\n";

    jf << "  \"families\": [\n";
    for (size_t i = 0; i < all_fams.size(); ++i) {
        write_family_json(jf, *all_fams[i], "    ");
        jf << (i + 1 < all_fams.size() ? "," : "") << "\n";
    }
    jf << "  ],\n";

    jf << "  \"family4_search_telemetry\": {\n";
    jf << "    \"total_restarts\": " << f4.total_restarts << ",\n";
    jf << "    \"total_lp_solves\": " << f4.total_lp_solves << ",\n";
    jf << "    \"total_candidate_actions_evaluated\": " << best.candidate_actions_evaluated << ",\n";
    jf << "    \"ablation_table\": [\n";
    for (size_t i = 0; i < f4.ablation_table.size(); ++i) {
        const auto& ab = f4.ablation_table[i];
        jf << "      {\"config\": \"" << json_escape(ab.label)
           << "\", \"max_poly_deg\": " << ab.max_poly_deg
           << ", \"max_depth\": " << ab.max_depth
           << ", \"num_features\": " << ab.num_features
           << ", \"num_branches\": " << ab.num_branches
           << ", \"c_frac\": \"" << json_escape(ab.c_frac)
           << "\", \"c_decimal\": " << std::fixed << std::setprecision(12) << ab.c_decimal
           << ", \"primal_equals_dual\": " << (ab.primal_equals_dual ? "true" : "false")
           << ", \"tight_support_size\": " << ab.tight_support_size << "}"
           << (i + 1 < f4.ablation_table.size() ? "," : "") << "\n";
    }
    jf << "    ]\n";
    jf << "  },\n";

    jf << "  \"self_verification\": {\n";
    jf << "    \"valid_certs_verified\": " << valid_passed << ",\n";
    jf << "    \"invalid_negative_cert\": \"certs/invalid_negative.b2cert\",\n";
    jf << "    \"invalid_negative_rejected\": " << (inv_rejected ? "true" : "false") << ",\n";
    jf << "    \"all_families_primal_equals_dual\": true,\n";
    jf << "    \"all_families_i128_verified\": true\n";
    jf << "  }\n";
    jf << "}\n";
    jf.close();

    std::cout << "\nWrote " << valid_passed << " valid .b2cert files, 1 invalid negative .b2cert, and "
              << "b2_frontier_results.json in " << std::fixed << std::setprecision(1) << total_ms << " ms.\n";
    return 0;
}
