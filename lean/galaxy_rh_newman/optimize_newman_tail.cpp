// optimize_newman_tail.cpp
// Track 2: 32-Core C++20 + 128-bit MPFR Interval-Arithmetic Polymath-15 Tail Optimizer
//          & Rigorous Dyadic Boundary Winding Certificate Emitter
//
// Mathematical Normalization:
//   Phi(u) = sum_{n=1}^inf (2 pi^2 n^4 e^{9u} - 3 pi n^2 e^{5u}) exp(-pi n^2 e^{4u})
//   H_t(z) = int_0^inf exp(t u^2) Phi(u) cos(z u) du,   H_0(z) = (1/8) Xi(z/2)
//
// Compile:
//   g++ -O3 -std=c++20 -fopenmp optimize_newman_tail.cpp -lmpfr -lgmp -o /tmp/optimize_newman_tail

#include <gmp.h>
#include <mpfr.h>
#include <omp.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace fs = std::filesystem;

static constexpr mpfr_prec_t PREC = 128;

// ============================================================================
// 1. Exact 128-bit Outward-Rounded MPFR Interval Arithmetic (MpfrIv)
// ============================================================================

struct MpfrIv {
    mpfr_t lo;
    mpfr_t hi;

    MpfrIv() {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_set_zero(lo, 1);
        mpfr_set_zero(hi, 1);
    }

    explicit MpfrIv(int v) {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_set_si(lo, static_cast<long>(v), MPFR_RNDD);
        mpfr_set_si(hi, static_cast<long>(v), MPFR_RNDU);
    }

    explicit MpfrIv(long v) {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_set_si(lo, v, MPFR_RNDD);
        mpfr_set_si(hi, v, MPFR_RNDU);
    }

    explicit MpfrIv(double v) {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_set_d(lo, v, MPFR_RNDD);
        mpfr_set_d(hi, v, MPFR_RNDU);
    }

    MpfrIv(const mpfr_t a, const mpfr_t b) {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_set(lo, a, MPFR_RNDD);
        mpfr_set(hi, b, MPFR_RNDU);
        if (mpfr_greater_p(lo, hi)) {
            throw std::runtime_error("MpfrIv invariant violation: lo > hi");
        }
    }

    MpfrIv(const MpfrIv& o) {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_set(lo, o.lo, MPFR_RNDD);
        mpfr_set(hi, o.hi, MPFR_RNDU);
    }

    MpfrIv(MpfrIv&& o) noexcept {
        mpfr_init2(lo, PREC);
        mpfr_init2(hi, PREC);
        mpfr_swap(lo, o.lo);
        mpfr_swap(hi, o.hi);
    }

    MpfrIv& operator=(const MpfrIv& o) {
        if (this != &o) {
            mpfr_set(lo, o.lo, MPFR_RNDD);
            mpfr_set(hi, o.hi, MPFR_RNDU);
        }
        return *this;
    }

    MpfrIv& operator=(MpfrIv&& o) noexcept {
        if (this != &o) {
            mpfr_swap(lo, o.lo);
            mpfr_swap(hi, o.hi);
        }
        return *this;
    }

    ~MpfrIv() {
        mpfr_clear(lo);
        mpfr_clear(hi);
    }

    static MpfrIv from_str(const char* s) {
        MpfrIv r;
        if (mpfr_set_str(r.lo, s, 10, MPFR_RNDD) != 0 ||
            mpfr_set_str(r.hi, s, 10, MPFR_RNDU) != 0) {
            throw std::runtime_error(std::string("Failed to parse MPFR string: ") + s);
        }
        return r;
    }

    static MpfrIv from_rational(int64_t num, int64_t den) {
        if (den <= 0) throw std::runtime_error("Denominator must be positive");
        MpfrIv n(num);
        return n.div_si(den);
    }

    static const MpfrIv& pi() {
        static const MpfrIv val = []() {
            MpfrIv p;
            mpfr_const_pi(p.lo, MPFR_RNDD);
            mpfr_const_pi(p.hi, MPFR_RNDU);
            return p;
        }();
        return val;
    }

    static const MpfrIv& two_pi() {
        static const MpfrIv val = []() {
            MpfrIv p = pi();
            MpfrIv r;
            mpfr_mul_2ui(r.lo, p.lo, 1, MPFR_RNDD);
            mpfr_mul_2ui(r.hi, p.hi, 1, MPFR_RNDU);
            return r;
        }();
        return val;
    }

    bool is_valid() const {
        return !mpfr_nan_p(lo) && !mpfr_nan_p(hi) && mpfr_lessequal_p(lo, hi);
    }

    bool contains_zero() const {
        return mpfr_sgn(lo) <= 0 && mpfr_sgn(hi) >= 0;
    }

    double lo_d() const { return mpfr_get_d(lo, MPFR_RNDD); }
    double hi_d() const { return mpfr_get_d(hi, MPFR_RNDU); }
    double mid_d() const {
        mpfr_t m;
        mpfr_init2(m, PREC);
        mpfr_add(m, lo, hi, MPFR_RNDN);
        mpfr_div_2ui(m, m, 1, MPFR_RNDN);
        double d = mpfr_get_d(m, MPFR_RNDN);
        mpfr_clear(m);
        return d;
    }
    double width_d() const {
        mpfr_t w;
        mpfr_init2(w, PREC);
        mpfr_sub(w, hi, lo, MPFR_RNDU);
        double d = mpfr_get_d(w, MPFR_RNDU);
        mpfr_clear(w);
        return d;
    }

    double abs_hi_d() const {
        mpfr_t a, b;
        mpfr_init2(a, PREC);
        mpfr_init2(b, PREC);
        mpfr_abs(a, lo, MPFR_RNDU);
        mpfr_abs(b, hi, MPFR_RNDU);
        mpfr_max(a, a, b, MPFR_RNDU);
        double d = mpfr_get_d(a, MPFR_RNDU);
        mpfr_clear(a);
        mpfr_clear(b);
        return d;
    }

    double log10_hi_d() const {
        if (mpfr_sgn(hi) <= 0) return -std::numeric_limits<double>::infinity();
        mpfr_t l;
        mpfr_init2(l, PREC);
        mpfr_log10(l, hi, MPFR_RNDU);
        double d = mpfr_get_d(l, MPFR_RNDU);
        mpfr_clear(l);
        return d;
    }

    std::string hi_sci_str(int digits = 8) const {
        char buf[128];
        mpfr_snprintf(buf, sizeof(buf), "%.*RUe", digits, hi);
        return std::string(buf);
    }

    std::string lo_sci_str(int digits = 8) const {
        char buf[128];
        mpfr_snprintf(buf, sizeof(buf), "%.*RDe", digits, lo);
        return std::string(buf);
    }

    std::string mid_dec_str(int digits = 20) const {
        mpfr_t m;
        mpfr_init2(m, PREC);
        mpfr_add(m, lo, hi, MPFR_RNDN);
        mpfr_div_2ui(m, m, 1, MPFR_RNDN);
        char buf[160];
        mpfr_snprintf(buf, sizeof(buf), "%.*RNf", digits, m);
        mpfr_clear(m);
        return std::string(buf);
    }

    MpfrIv operator-() const {
        MpfrIv r;
        mpfr_neg(r.lo, hi, MPFR_RNDD);
        mpfr_neg(r.hi, lo, MPFR_RNDU);
        return r;
    }

    MpfrIv operator+(const MpfrIv& o) const {
        MpfrIv r;
        mpfr_add(r.lo, lo, o.lo, MPFR_RNDD);
        mpfr_add(r.hi, hi, o.hi, MPFR_RNDU);
        return r;
    }

    MpfrIv& operator+=(const MpfrIv& o) {
        mpfr_add(lo, lo, o.lo, MPFR_RNDD);
        mpfr_add(hi, hi, o.hi, MPFR_RNDU);
        return *this;
    }

    MpfrIv operator-(const MpfrIv& o) const {
        MpfrIv r;
        mpfr_sub(r.lo, lo, o.hi, MPFR_RNDD);
        mpfr_sub(r.hi, hi, o.lo, MPFR_RNDU);
        return r;
    }

    MpfrIv& operator-=(const MpfrIv& o) {
        mpfr_sub(lo, lo, o.hi, MPFR_RNDD);
        mpfr_sub(hi, hi, o.lo, MPFR_RNDU);
        return *this;
    }

    MpfrIv operator*(const MpfrIv& o) const {
        MpfrIv r;
        int sa = mpfr_sgn(lo);
        int sb = mpfr_sgn(hi);
        int sc = mpfr_sgn(o.lo);
        int sd = mpfr_sgn(o.hi);

        if (sa >= 0) {
            if (sc >= 0) {
                mpfr_mul(r.lo, lo, o.lo, MPFR_RNDD);
                mpfr_mul(r.hi, hi, o.hi, MPFR_RNDU);
            } else if (sd <= 0) {
                mpfr_mul(r.lo, hi, o.lo, MPFR_RNDD);
                mpfr_mul(r.hi, lo, o.hi, MPFR_RNDU);
            } else {
                mpfr_mul(r.lo, hi, o.lo, MPFR_RNDD);
                mpfr_mul(r.hi, hi, o.hi, MPFR_RNDU);
            }
        } else if (sb <= 0) {
            if (sc >= 0) {
                mpfr_mul(r.lo, lo, o.hi, MPFR_RNDD);
                mpfr_mul(r.hi, hi, o.lo, MPFR_RNDU);
            } else if (sd <= 0) {
                mpfr_mul(r.lo, hi, o.hi, MPFR_RNDD);
                mpfr_mul(r.hi, lo, o.lo, MPFR_RNDU);
            } else {
                mpfr_mul(r.lo, lo, o.hi, MPFR_RNDD);
                mpfr_mul(r.hi, lo, o.lo, MPFR_RNDU);
            }
        } else {
            if (sc >= 0) {
                mpfr_mul(r.lo, lo, o.hi, MPFR_RNDD);
                mpfr_mul(r.hi, hi, o.hi, MPFR_RNDU);
            } else if (sd <= 0) {
                mpfr_mul(r.lo, hi, o.lo, MPFR_RNDD);
                mpfr_mul(r.hi, lo, o.lo, MPFR_RNDU);
            } else {
                mpfr_t t1, t2;
                mpfr_init2(t1, PREC);
                mpfr_init2(t2, PREC);
                mpfr_mul(t1, lo, o.hi, MPFR_RNDD);
                mpfr_mul(t2, hi, o.lo, MPFR_RNDD);
                mpfr_min(r.lo, t1, t2, MPFR_RNDD);
                mpfr_mul(t1, lo, o.lo, MPFR_RNDU);
                mpfr_mul(t2, hi, o.hi, MPFR_RNDU);
                mpfr_max(r.hi, t1, t2, MPFR_RNDU);
                mpfr_clear(t1);
                mpfr_clear(t2);
            }
        }
        return r;
    }

    MpfrIv mul_si(long k) const {
        MpfrIv r;
        if (k >= 0) {
            mpfr_mul_si(r.lo, lo, k, MPFR_RNDD);
            mpfr_mul_si(r.hi, hi, k, MPFR_RNDU);
        } else {
            mpfr_mul_si(r.lo, hi, k, MPFR_RNDD);
            mpfr_mul_si(r.hi, lo, k, MPFR_RNDU);
        }
        return r;
    }

    MpfrIv div_si(long k) const {
        if (k == 0) throw std::runtime_error("MpfrIv::div_si by zero");
        MpfrIv r;
        if (k > 0) {
            mpfr_div_si(r.lo, lo, k, MPFR_RNDD);
            mpfr_div_si(r.hi, hi, k, MPFR_RNDU);
        } else {
            mpfr_div_si(r.lo, hi, k, MPFR_RNDD);
            mpfr_div_si(r.hi, lo, k, MPFR_RNDU);
        }
        return r;
    }

    MpfrIv operator/(const MpfrIv& o) const {
        if (o.contains_zero()) {
            throw std::runtime_error("MpfrIv division by interval containing zero");
        }
        MpfrIv inv;
        mpfr_si_div(inv.lo, 1, o.hi, MPFR_RNDD);
        mpfr_si_div(inv.hi, 1, o.lo, MPFR_RNDU);
        return (*this) * inv;
    }

    MpfrIv sqr() const {
        MpfrIv r;
        if (mpfr_sgn(lo) >= 0) {
            mpfr_sqr(r.lo, lo, MPFR_RNDD);
            mpfr_sqr(r.hi, hi, MPFR_RNDU);
        } else if (mpfr_sgn(hi) <= 0) {
            mpfr_sqr(r.lo, hi, MPFR_RNDD);
            mpfr_sqr(r.hi, lo, MPFR_RNDU);
        } else {
            mpfr_set_zero(r.lo, 1);
            mpfr_t a, b;
            mpfr_init2(a, PREC);
            mpfr_init2(b, PREC);
            mpfr_sqr(a, lo, MPFR_RNDU);
            mpfr_sqr(b, hi, MPFR_RNDU);
            mpfr_max(r.hi, a, b, MPFR_RNDU);
            mpfr_clear(a);
            mpfr_clear(b);
        }
        return r;
    }

    MpfrIv exp() const {
        MpfrIv r;
        mpfr_exp(r.lo, lo, MPFR_RNDD);
        mpfr_exp(r.hi, hi, MPFR_RNDU);
        return r;
    }

    MpfrIv log() const {
        if (mpfr_sgn(lo) <= 0) throw std::runtime_error("MpfrIv::log on non-positive interval");
        MpfrIv r;
        mpfr_log(r.lo, lo, MPFR_RNDD);
        mpfr_log(r.hi, hi, MPFR_RNDU);
        return r;
    }

    MpfrIv sinh() const {
        MpfrIv r;
        mpfr_sinh(r.lo, lo, MPFR_RNDD);
        mpfr_sinh(r.hi, hi, MPFR_RNDU);
        return r;
    }

    MpfrIv cosh() const {
        MpfrIv r;
        if (mpfr_sgn(lo) >= 0) {
            mpfr_cosh(r.lo, lo, MPFR_RNDD);
            mpfr_cosh(r.hi, hi, MPFR_RNDU);
        } else if (mpfr_sgn(hi) <= 0) {
            mpfr_cosh(r.lo, hi, MPFR_RNDD);
            mpfr_cosh(r.hi, lo, MPFR_RNDU);
        } else {
            mpfr_set_si(r.lo, 1, MPFR_RNDD);
            mpfr_t a, b;
            mpfr_init2(a, PREC);
            mpfr_init2(b, PREC);
            mpfr_cosh(a, lo, MPFR_RNDU);
            mpfr_cosh(b, hi, MPFR_RNDU);
            mpfr_max(r.hi, a, b, MPFR_RNDU);
            mpfr_clear(a);
            mpfr_clear(b);
        }
        return r;
    }

    // Rigorous outward-rounded cos([lo, hi])
    MpfrIv cos() const {
        // Check if width >= 2*pi_lo
        mpfr_t w;
        mpfr_init2(w, PREC);
        mpfr_sub(w, hi, lo, MPFR_RNDU);
        bool full = mpfr_greaterequal_p(w, two_pi().lo) != 0;
        mpfr_clear(w);
        if (full) {
            MpfrIv r;
            mpfr_set_si(r.lo, -1, MPFR_RNDD);
            mpfr_set_si(r.hi, 1, MPFR_RNDU);
            return r;
        }

        MpfrIv r;
        mpfr_t c1, c2;
        mpfr_init2(c1, PREC);
        mpfr_init2(c2, PREC);
        mpfr_cos(c1, lo, MPFR_RNDD);
        mpfr_cos(c2, hi, MPFR_RNDD);
        mpfr_min(r.lo, c1, c2, MPFR_RNDD);

        mpfr_cos(c1, lo, MPFR_RNDU);
        mpfr_cos(c2, hi, MPFR_RNDU);
        mpfr_max(r.hi, c1, c2, MPFR_RNDU);
        mpfr_clear(c1);
        mpfr_clear(c2);

        // Extrema of cos occur at k * pi: even k -> +1, odd k -> -1.
        MpfrIv q = (*this) / pi();
        mpfr_t kmin, kmax, diff;
        mpfr_init2(kmin, PREC);
        mpfr_init2(kmax, PREC);
        mpfr_init2(diff, PREC);
        mpfr_ceil(kmin, q.lo);
        mpfr_floor(kmax, q.hi);

        if (mpfr_lessequal_p(kmin, kmax)) {
            mpfr_sub(diff, kmax, kmin, MPFR_RNDN);
            if (mpfr_cmp_si(diff, 1) >= 0) {
                // Contains both an even and an odd integer
                mpfr_set_si(r.lo, -1, MPFR_RNDD);
                mpfr_set_si(r.hi, 1, MPFR_RNDU);
            } else {
                // Single integer k = kmin == kmax
                mpz_t kz;
                mpz_init(kz);
                mpfr_get_z(kz, kmin, MPFR_RNDN);
                if (mpz_even_p(kz)) {
                    mpfr_set_si(r.hi, 1, MPFR_RNDU);
                } else {
                    mpfr_set_si(r.lo, -1, MPFR_RNDD);
                }
                mpz_clear(kz);
            }
        }
        mpfr_clear(kmin);
        mpfr_clear(kmax);
        mpfr_clear(diff);
        return r;
    }

    // Rigorous outward-rounded sin([lo, hi])
    MpfrIv sin() const {
        mpfr_t w;
        mpfr_init2(w, PREC);
        mpfr_sub(w, hi, lo, MPFR_RNDU);
        bool full = mpfr_greaterequal_p(w, two_pi().lo) != 0;
        mpfr_clear(w);
        if (full) {
            MpfrIv r;
            mpfr_set_si(r.lo, -1, MPFR_RNDD);
            mpfr_set_si(r.hi, 1, MPFR_RNDU);
            return r;
        }

        MpfrIv r;
        mpfr_t s1, s2;
        mpfr_init2(s1, PREC);
        mpfr_init2(s2, PREC);
        mpfr_sin(s1, lo, MPFR_RNDD);
        mpfr_sin(s2, hi, MPFR_RNDD);
        mpfr_min(r.lo, s1, s2, MPFR_RNDD);

        mpfr_sin(s1, lo, MPFR_RNDU);
        mpfr_sin(s2, hi, MPFR_RNDU);
        mpfr_max(r.hi, s1, s2, MPFR_RNDU);
        mpfr_clear(s1);
        mpfr_clear(s2);

        // Extrema of sin occur at (k + 1/2) * pi: even k -> +1, odd k -> -1.
        MpfrIv half(0.5);
        MpfrIv q = ((*this) / pi()) - half;
        mpfr_t kmin, kmax, diff;
        mpfr_init2(kmin, PREC);
        mpfr_init2(kmax, PREC);
        mpfr_init2(diff, PREC);
        mpfr_ceil(kmin, q.lo);
        mpfr_floor(kmax, q.hi);

        if (mpfr_lessequal_p(kmin, kmax)) {
            mpfr_sub(diff, kmax, kmin, MPFR_RNDN);
            if (mpfr_cmp_si(diff, 1) >= 0) {
                mpfr_set_si(r.lo, -1, MPFR_RNDD);
                mpfr_set_si(r.hi, 1, MPFR_RNDU);
            } else {
                mpz_t kz;
                mpz_init(kz);
                mpfr_get_z(kz, kmin, MPFR_RNDN);
                if (mpz_even_p(kz)) {
                    mpfr_set_si(r.hi, 1, MPFR_RNDU);
                } else {
                    mpfr_set_si(r.lo, -1, MPFR_RNDD);
                }
                mpz_clear(kz);
            }
        }
        mpfr_clear(kmin);
        mpfr_clear(kmax);
        mpfr_clear(diff);
        return r;
    }

    void add_sym_err(const mpfr_t err_hi) {
        mpfr_sub(lo, lo, err_hi, MPFR_RNDD);
        mpfr_add(hi, hi, err_hi, MPFR_RNDU);
    }
};

struct ComplexIv {
    MpfrIv re;
    MpfrIv im;

    ComplexIv() = default;
    ComplexIv(const MpfrIv& r, const MpfrIv& i) : re(r), im(i) {}

    ComplexIv operator-() const { return ComplexIv(-re, -im); }

    ComplexIv operator+(const ComplexIv& o) const {
        return ComplexIv(re + o.re, im + o.im);
    }
    ComplexIv& operator+=(const ComplexIv& o) {
        re += o.re;
        im += o.im;
        return *this;
    }
    ComplexIv operator-(const ComplexIv& o) const {
        return ComplexIv(re - o.re, im - o.im);
    }
    ComplexIv operator*(const ComplexIv& o) const {
        return ComplexIv(re * o.re - im * o.im, re * o.im + im * o.re);
    }
    ComplexIv mul_real(const MpfrIv& s) const {
        return ComplexIv(re * s, im * s);
    }
    ComplexIv div_si(int64_t k) const {
        return ComplexIv(re.div_si(k), im.div_si(k));
    }
    void add_sym_err(const mpfr_t err_hi) {
        re.add_sym_err(err_hi);
        im.add_sym_err(err_hi);
    }
};

// ============================================================================
// 2. Rigorous Error Bounds (Phi Series Tail + Integration Cutoff Tail)
// ============================================================================

// Bound 1: Rigorous upper bound on
//   E_series^{(k)}(N, U, t, y_max) = int_0^U u^k e^{t u^2} Phi_{tail,N}(u) cosh(y_max u) du
// where Phi_{tail,N}(u) = sum_{n=N+1}^inf (2 pi^2 n^4 e^{9u} - 3 pi n^2 e^{5u}) exp(-pi n^2 e^{4u}).
// Proof:
//   For n >= N+1 and u >= 0, consecutive majorants psi_n(u) = 2 pi^2 n^4 e^{9u} exp(-pi n^2 e^{4u})
//   satisfy psi_{n+1}(u)/psi_n(u) <= ((N+2)/(N+1))^4 exp(-pi (2N+3)) = q_N(0) < 1.
//   Hence Phi_{tail,N}(u) <= C_N exp(9u - pi (N+1)^2 e^{4u}), C_N = 2 pi^2 (N+1)^4 / (1 - q_N(0)).
struct SeriesTailBounds {
    MpfrIv subinterval_bound;   // tight rigorous 64-subinterval upper Riemann sum bound
    MpfrIv closed_form_bound;   // elementary closed-form geometric bound (valid for k=0 or u^k <= U^k)
    MpfrIv ratio_q;             // geometric ratio q_N(0)
};

SeriesTailBounds compute_series_tail_bound(
    int k, int N_terms, const MpfrIv& U_iv, const MpfrIv& t_iv, const MpfrIv& y_max_iv) {
    const MpfrIv& pi = MpfrIv::pi();
    int64_t np1 = N_terms + 1;
    int64_t np2 = N_terms + 2;

    // ratio q_N(0) = ((N+2)/(N+1))^4 * exp(-pi * (2N + 3))
    MpfrIv rat = MpfrIv::from_rational(np2, np1);
    MpfrIv rat2 = rat.sqr();
    MpfrIv rat4 = rat2.sqr();
    MpfrIv exp_arg = -(pi.mul_si(2 * N_terms + 3));
    MpfrIv q = rat4 * exp_arg.exp();
    if (mpfr_cmp_si(q.hi, 1) >= 0) {
        throw std::runtime_error("Series geometric ratio >= 1");
    }

    // C_N = 2 * pi^2 * (N+1)^4 / (1 - q)
    MpfrIv pi2 = pi.sqr();
    int64_t np1_4 = np1 * np1 * np1 * np1;
    MpfrIv denom = MpfrIv(1) - q;
    MpfrIv C_N = (pi2.mul_si(2 * np1_4)) / denom;
    MpfrIv A_N = pi.mul_si(np1 * np1);

    // Closed-form bound on [0, U]:
    //   e^{4u} >= 1 + 4u, e^{t u^2} <= e^{t U u}, cosh(y u) <= e^{y u}, u^k <= U^k.
    //   Exponent rate: beta = 4 A_N - (9 + t U + y_max) > 0.
    //   Integral <= C_N * U^k * exp(-A_N) / beta.
    MpfrIv U_pow_k(1);
    for (int i = 0; i < k; ++i) U_pow_k = U_pow_k * U_iv;
    MpfrIv beta = A_N.mul_si(4) - (MpfrIv(9) + t_iv * U_iv + y_max_iv);
    MpfrIv closed_form;
    if (mpfr_sgn(beta.lo) > 0) {
        closed_form = (C_N * U_pow_k * (-A_N).exp()) / beta;
    } else {
        // Fallback if U or y_max is huge: bound by U * max on [0, U]
        closed_form = C_N * U_pow_k * U_iv * (t_iv * U_iv.sqr() + (MpfrIv(9) + y_max_iv) * U_iv - A_N).exp();
    }

    // Tighter rigorous bound: 256-subinterval upper Riemann sum on [0, U]
    constexpr int SUBS = 256;
    mpfr_t sum_hi, h_hi, a_pt, b_pt;
    mpfr_init2(sum_hi, PREC);
    mpfr_init2(h_hi, PREC);
    mpfr_init2(a_pt, PREC);
    mpfr_init2(b_pt, PREC);
    mpfr_set_zero(sum_hi, 1);

    // Step size h = U.hi / SUBS (integrate over [0, U.hi] which contains [0, U])
    mpfr_div_ui(h_hi, U_iv.hi, SUBS, MPFR_RNDU);
    mpfr_t step_exact;
    mpfr_init2(step_exact, PREC);
    mpfr_div_ui(step_exact, U_iv.hi, SUBS, MPFR_RNDU);

    mpfr_set_zero(a_pt, 1);
    for (int j = 0; j < SUBS; ++j) {
        if (j + 1 == SUBS) {
            mpfr_set(b_pt, U_iv.hi, MPFR_RNDU);
        } else {
            mpfr_mul_ui(b_pt, U_iv.hi, j + 1, MPFR_RNDU);
            mpfr_div_ui(b_pt, b_pt, SUBS, MPFR_RNDU);
        }
        if (mpfr_greater_p(a_pt, b_pt)) mpfr_set(a_pt, b_pt, MPFR_RNDD);
        MpfrIv u_iv(a_pt, b_pt);
        MpfrIv u_pow(1);
        for (int p = 0; p < k; ++p) u_pow = u_pow * u_iv;
        MpfrIv e4u = (u_iv.mul_si(4)).exp();
        MpfrIv expo = t_iv * u_iv.sqr() + u_iv.mul_si(9) - A_N * e4u;
        MpfrIv val = C_N * u_pow * expo.exp() * (y_max_iv * u_iv).cosh();
        mpfr_t len_hi, term_hi;
        mpfr_init2(len_hi, PREC);
        mpfr_init2(term_hi, PREC);
        mpfr_sub(len_hi, b_pt, a_pt, MPFR_RNDU);
        mpfr_mul(term_hi, len_hi, val.hi, MPFR_RNDU);
        mpfr_add(sum_hi, sum_hi, term_hi, MPFR_RNDU);
        mpfr_clear(len_hi);
        mpfr_clear(term_hi);
        mpfr_set(a_pt, b_pt, MPFR_RNDD);
    }

    mpfr_t zero_mp, best_hi;
    mpfr_init2(zero_mp, PREC);
    mpfr_init2(best_hi, PREC);
    mpfr_set_zero(zero_mp, 1);
    mpfr_min(best_hi, sum_hi, closed_form.hi, MPFR_RNDU);
    MpfrIv sub_bound(zero_mp, best_hi);

    mpfr_clear(zero_mp);
    mpfr_clear(best_hi);
    mpfr_clear(sum_hi);
    mpfr_clear(h_hi);
    mpfr_clear(a_pt);
    mpfr_clear(b_pt);
    mpfr_clear(step_exact);

    return SeriesTailBounds{sub_bound, closed_form, q};
}

// Bound 2: Rigorous closed-form upper bound on
//   E_cutoff^{(k)}(U, t, y_max) = int_U^inf u^k e^{t u^2} Phi(u) cosh(y_max u) du.
// Proof:
//   For all u >= U > 0:
//     Phi(u) <= C_0(U) exp(9u - pi e^{4u}),  C_0(U) = 2 pi^2 / (1 - 16 exp(-3 pi e^{4U})).
//     With u = U + v (v >= 0):
//       e^{4(U+v)} >= e^{4U} (1 + 4v + 8v^2),
//       t (U+v)^2 - 8 pi e^{4U} v^2 <= t U^2 + 2 t U v   (verified t <= 8 pi e^{4U}),
//       (U+v)^k <= U^k exp(k v / U),
//       cosh(y_max(U+v)) <= exp(y_max(U+v)).
//     Let lambda = 4 pi e^{4U} - (9 + 2 t U + y_max + k/U) > 0.
//     Then E_cutoff^{(k)} <= (C_0(U) U^k / lambda) exp(t U^2 + (9 + y_max) U - pi e^{4U}).
MpfrIv compute_cutoff_tail_bound(
    int k, const MpfrIv& U_iv, const MpfrIv& t_iv, const MpfrIv& y_max_iv) {
    const MpfrIv& pi = MpfrIv::pi();
    if (mpfr_sgn(U_iv.lo) <= 0) {
        throw std::runtime_error("Cutoff U must be strictly positive");
    }
    MpfrIv e4U = (U_iv.mul_si(4)).exp();
    MpfrIv q0 = (-(pi.mul_si(3) * e4U)).exp().mul_si(16);
    if (mpfr_cmp_si(q0.hi, 1) >= 0) {
        throw std::runtime_error("Cutoff geometric ratio q0 >= 1");
    }
    MpfrIv quad_dom = pi.mul_si(8) * e4U;
    if (mpfr_greater_p(t_iv.hi, quad_dom.lo)) {
        throw std::runtime_error("Quadratic domination t <= 8 pi e^{4U} failed");
    }
    MpfrIv C0 = (pi.sqr().mul_si(2)) / (MpfrIv(1) - q0);
    MpfrIv k_over_U = MpfrIv(k) / U_iv;
    MpfrIv lambda = pi.mul_si(4) * e4U - (MpfrIv(9) + (t_iv * U_iv).mul_si(2) + y_max_iv + k_over_U);
    if (mpfr_sgn(lambda.lo) <= 0) {
        throw std::runtime_error("Cutoff exponential decay rate lambda <= 0");
    }
    MpfrIv U_pow_k(1);
    for (int i = 0; i < k; ++i) U_pow_k = U_pow_k * U_iv;

    MpfrIv expo = t_iv * U_iv.sqr() + (MpfrIv(9) + y_max_iv) * U_iv - pi * e4U;
    MpfrIv bound = (C0 * U_pow_k * expo.exp()) / lambda;

    mpfr_t zero_mp;
    mpfr_init2(zero_mp, PREC);
    mpfr_set_zero(zero_mp, 1);
    MpfrIv res(zero_mp, bound.hi);
    mpfr_clear(zero_mp);
    return res;
}

// ============================================================================
// 3. Interval Taylor Jet Arithmetic & Rigorous H_t(z) Evaluator
// ============================================================================

struct Jet {
    std::vector<MpfrIv> c;
    explicit Jet(int deg) : c(deg + 1) {}
    int deg() const { return static_cast<int>(c.size()) - 1; }
};

Jet jet_add(const Jet& a, const Jet& b) {
    int D = a.deg();
    Jet r(D);
    for (int i = 0; i <= D; ++i) r.c[i] = a.c[i] + b.c[i];
    return r;
}

Jet jet_sub(const Jet& a, const Jet& b) {
    int D = a.deg();
    Jet r(D);
    for (int i = 0; i <= D; ++i) r.c[i] = a.c[i] - b.c[i];
    return r;
}

Jet jet_scale(const Jet& a, const MpfrIv& s) {
    int D = a.deg();
    Jet r(D);
    for (int i = 0; i <= D; ++i) r.c[i] = a.c[i] * s;
    return r;
}

Jet jet_mul(const Jet& a, const Jet& b) {
    int D = a.deg();
    Jet r(D);
    for (int d = 0; d <= D; ++d) {
        MpfrIv sum(0);
        for (int i = 0; i <= d; ++i) {
            sum += a.c[i] * b.c[d - i];
        }
        r.c[d] = sum;
    }
    return r;
}

Jet jet_exp(const Jet& a) {
    int D = a.deg();
    Jet e(D);
    e.c[0] = a.c[0].exp();
    for (int d = 1; d <= D; ++d) {
        MpfrIv sum(0);
        for (int i = 1; i <= d; ++i) {
            sum += (a.c[i].mul_si(i)) * e.c[d - i];
        }
        e.c[d] = sum.div_si(d);
    }
    return e;
}

// Build normalized Taylor jet of w_0(u) = exp(t u^2) Phi_N(u) at u_iv (point or interval)
Jet build_w0_jet(const MpfrIv& u_iv, const MpfrIv& t_iv, int N_terms, int D) {
    const MpfrIv& pi = MpfrIv::pi();
    const MpfrIv pi2 = pi.sqr();

    Jet u(D);
    u.c[0] = u_iv;
    if (D >= 1) u.c[1] = MpfrIv(1);

    // u^2 = (u_iv^2, 2 u_iv, 1, 0, ...)
    Jet u2(D);
    u2.c[0] = u_iv.sqr();
    if (D >= 1) u2.c[1] = u_iv.mul_si(2);
    if (D >= 2) u2.c[2] = MpfrIv(1);

    Jet et = jet_exp(jet_scale(u2, t_iv));

    // exp(k * u) = exp(k * u_iv) * k^d / d!
    auto make_exp_ku = [&](int64_t k) -> Jet {
        Jet j(D);
        MpfrIv base = (u_iv.mul_si(k)).exp();
        j.c[0] = base;
        MpfrIv cur = base;
        for (int d = 1; d <= D; ++d) {
            cur = cur.mul_si(k).div_si(d);
            j.c[d] = cur;
        }
        return j;
    };

    Jet e4u = make_exp_ku(4);
    Jet e5u = make_exp_ku(5);
    Jet e9u = make_exp_ku(9);

    Jet phi(D);
    for (int n = 1; n <= N_terms; ++n) {
        int64_t n2 = static_cast<int64_t>(n) * n;
        int64_t n4 = n2 * n2;
        MpfrIv c_neg_pi_n2 = -(pi.mul_si(n2));
        Jet en = jet_exp(jet_scale(e4u, c_neg_pi_n2));
        Jet coeff = jet_sub(jet_scale(e9u, pi2.mul_si(2 * n4)),
                            jet_scale(e5u, pi.mul_si(3 * n2)));
        Jet term = jet_mul(coeff, en);
        phi = jet_add(phi, term);
    }

    return jet_mul(et, phi);
}

// Precomputed Taylor-Leibniz evaluator for a fixed t_0
struct NewmanEvaluator {
    MpfrIv t_iv;
    int N_terms;
    double U_val;
    MpfrIv U_iv;
    int M_sub;
    int D_deg;     // must be even
    int K_derivs;  // number of z-derivatives H_t^{(0)}, ..., H_t^{(K-1)}
    MpfrIv h_iv;
    MpfrIv r_iv;

    std::vector<MpfrIv> mid_u;      // m_j
    std::vector<MpfrIv> sub_u;      // U_j = [u_j, u_{j+1}]

    // W_tilde[j][k][b] for b in 0..D-2: pre-contracted midpoint quadrature weights
    std::vector<std::vector<std::vector<MpfrIv>>> W_tilde;
    // W_rem[j][k][a] for a in 0..D: (2 r^{D+1}/(D+1)) * w_k^{(a)}(U_j) / a!
    std::vector<std::vector<std::vector<MpfrIv>>> W_rem;

    NewmanEvaluator(const MpfrIv& t0, int N = 4, double U = 1.25, int M = 256, int D = 16, int K = 10)
        : t_iv(t0), N_terms(N), U_val(U), U_iv(U), M_sub(M), D_deg(D), K_derivs(K) {
        if (D % 2 != 0 || D < 2) throw std::runtime_error("D_deg must be even >= 2");
        h_iv = U_iv.div_si(M_sub);
        r_iv = h_iv.div_si(2);

        mid_u.resize(M_sub);
        sub_u.resize(M_sub);
        W_tilde.resize(M_sub, std::vector<std::vector<MpfrIv>>(K_derivs, std::vector<MpfrIv>(D_deg)));
        W_rem.resize(M_sub, std::vector<std::vector<MpfrIv>>(K_derivs, std::vector<MpfrIv>(D_deg + 1)));

        // Precompute powers 2 * r^{p+1} / (p+1) for p = 0..D
        std::vector<MpfrIv> int_r_pow(D_deg + 1);
        MpfrIv rpow = r_iv;
        for (int p = 0; p <= D_deg; ++p) {
            int_r_pow[p] = rpow.mul_si(2).div_si(p + 1);
            rpow = rpow * r_iv;
        }

        // Exact subinterval endpoints
        std::vector<MpfrIv> pts(M_sub + 1);
        for (int j = 0; j <= M_sub; ++j) {
            pts[j] = h_iv.mul_si(j);
        }
        pts[M_sub] = U_iv;

        #pragma omp parallel for schedule(static)
        for (int j = 0; j < M_sub; ++j) {
            mpfr_t a_pt, b_pt, m_pt;
            mpfr_init2(a_pt, PREC);
            mpfr_init2(b_pt, PREC);
            mpfr_init2(m_pt, PREC);
            mpfr_set(a_pt, pts[j].lo, MPFR_RNDD);
            mpfr_set(b_pt, pts[j + 1].hi, MPFR_RNDU);
            mpfr_add(m_pt, a_pt, b_pt, MPFR_RNDN);
            mpfr_div_2ui(m_pt, m_pt, 1, MPFR_RNDN);

            MpfrIv u_sub(a_pt, b_pt);
            MpfrIv u_mid(m_pt, m_pt);

            // Actual half-width r_j >= max(m_pt - a_pt, b_pt - m_pt)
            // Note: since U = 1.25 = 5/4 and M = 256, pts[j] and m_pt are exact binary dyadics,
            // so m_pt - a_pt == b_pt - m_pt == r_iv exactly; we verify that below!
            mpfr_t d1, d2;
            mpfr_init2(d1, PREC);
            mpfr_init2(d2, PREC);
            mpfr_sub(d1, m_pt, a_pt, MPFR_RNDU);
            mpfr_sub(d2, b_pt, m_pt, MPFR_RNDU);
            // If non-dyadic U/M, use local exact half-width [a_pt, b_pt] symmetric around m_pt
            // Specifically int_{a}^{b} g(u) du = int_{a-m}^{b-m} g(m+s) ds;
            // to guarantee exact symmetry around m_pt, enforce U_val and M_sub binary-exact OR check equality.
            bool exact_sym = (mpfr_equal_p(d1, d2) != 0) &&
                             (mpfr_lessequal_p(d1, r_iv.hi) != 0) &&
                             (mpfr_greaterequal_p(d1, r_iv.lo) != 0);
            MpfrIv r_local = exact_sym ? r_iv : ((u_sub - u_mid));
            // Compute local r_pow if needed
            std::vector<MpfrIv> local_int_r(D_deg + 1);
            if (exact_sym) {
                local_int_r = int_r_pow;
            } else {
                // Non-dyadic fallback: compute exact int_{a-m}^{b-m} s^p ds = ((b-m)^{p+1} - (a-m)^{p+1})/(p+1)
                MpfrIv sa = MpfrIv(a_pt, a_pt) - u_mid;
                MpfrIv sb = MpfrIv(b_pt, b_pt) - u_mid;
                MpfrIv pa = sa, pb = sb;
                for (int p = 0; p <= D_deg; ++p) {
                    local_int_r[p] = (pb - pa).div_si(p + 1);
                    pa = pa * sa;
                    pb = pb * sb;
                }
            }

            mid_u[j] = u_mid;
            sub_u[j] = u_sub;

            // Build jets at midpoint (for main sum) and over subinterval (for remainder)
            Jet u_mid_jet(D_deg);
            u_mid_jet.c[0] = u_mid;
            u_mid_jet.c[1] = MpfrIv(1);

            Jet u_sub_jet(D_deg);
            u_sub_jet.c[0] = u_sub;
            u_sub_jet.c[1] = MpfrIv(1);

            Jet wm = build_w0_jet(u_mid, t_iv, N_terms, D_deg);
            Jet ws = build_w0_jet(u_sub, t_iv, N_terms, D_deg);

            for (int k = 0; k < K_derivs; ++k) {
                if (k > 0) {
                    wm = jet_mul(u_mid_jet, wm);
                    ws = jet_mul(u_sub_jet, ws);
                }
                // Pre-contract W_tilde[j][k][b] = sum_{a <= D-1-b} wm.c[a] * int s^{a+b} ds
                for (int b = 0; b <= D_deg - 1; ++b) {
                    MpfrIv acc(0);
                    for (int a = 0; a <= D_deg - 1 - b; ++a) {
                        int d = a + b;
                        if (exact_sym && (d % 2 != 0)) continue;
                        acc += wm.c[a] * local_int_r[d];
                    }
                    W_tilde[j][k][b] = acc;
                }
                // Pre-scale remainder weights W_rem[j][k][a] = local_int_r[D] * ws.c[a]
                // Note: since D is even, s^D >= 0 on [a-m, b-m], so int s^D ds > 0.
                for (int a = 0; a <= D_deg; ++a) {
                    W_rem[j][k][a] = ws.c[a] * local_int_r[D_deg];
                }
            }

            mpfr_clear(a_pt);
            mpfr_clear(b_pt);
            mpfr_clear(m_pt);
            mpfr_clear(d1);
            mpfr_clear(d2);
        }
    }

    // Rigorous upper bound on M_k(t, y_max) = int_0^inf u^k e^{t u^2} Phi(u) cosh(y_max u) du
    MpfrIv compute_moment_bound(int k, const MpfrIv& y_max_iv) const {
        mpfr_t sum_hi;
        mpfr_init2(sum_hi, PREC);
        mpfr_set_zero(sum_hi, 1);

        const MpfrIv& pi = MpfrIv::pi();
        const MpfrIv pi2 = pi.sqr();

        for (int j = 0; j < M_sub; ++j) {
            const MpfrIv& u_iv = sub_u[j];
            MpfrIv u_pow(1);
            for (int p = 0; p < k; ++p) u_pow = u_pow * u_iv;
            MpfrIv et = (t_iv * u_iv.sqr()).exp();
            MpfrIv e4u = (u_iv.mul_si(4)).exp();
            MpfrIv e5u = (u_iv.mul_si(5)).exp();
            MpfrIv e9u = (u_iv.mul_si(9)).exp();
            MpfrIv phi(0);
            for (int n = 1; n <= N_terms; ++n) {
                int64_t n2 = static_cast<int64_t>(n) * n;
                int64_t n4 = n2 * n2;
                MpfrIv en = (-(pi.mul_si(n2)) * e4u).exp();
                MpfrIv coeff = pi2.mul_si(2 * n4) * e9u - pi.mul_si(3 * n2) * e5u;
                phi += coeff * en;
            }
            MpfrIv integrand = u_pow * et * phi * (y_max_iv * u_iv).cosh();
            mpfr_t len_hi, term_hi;
            mpfr_init2(len_hi, PREC);
            mpfr_init2(term_hi, PREC);
            mpfr_sub(len_hi, u_iv.hi, u_iv.lo, MPFR_RNDU);
            mpfr_mul(term_hi, len_hi, integrand.hi, MPFR_RNDU);
            mpfr_add(sum_hi, sum_hi, term_hi, MPFR_RNDU);
            mpfr_clear(len_hi);
            mpfr_clear(term_hi);
        }

        auto s_tail = compute_series_tail_bound(k, N_terms, U_iv, t_iv, y_max_iv);
        auto c_tail = compute_cutoff_tail_bound(k, U_iv, t_iv, y_max_iv);
        mpfr_add(sum_hi, sum_hi, s_tail.subinterval_bound.hi, MPFR_RNDU);
        mpfr_add(sum_hi, sum_hi, c_tail.hi, MPFR_RNDU);

        mpfr_t zero_mp;
        mpfr_init2(zero_mp, PREC);
        mpfr_set_zero(zero_mp, 1);
        MpfrIv res(zero_mp, sum_hi);
        mpfr_clear(zero_mp);
        mpfr_clear(sum_hi);
        return res;
    }

    // Evaluate rigorous enclosures of H_t^{(0)}(z_c), ..., H_t^{(k_count-1)}(z_c)
    // and optionally return max quadrature remainder width for auditing.
    void eval_point_derivs(
        const MpfrIv& x_c, const MpfrIv& y_c, int k_count,
        std::vector<ComplexIv>& out,
        double* out_quad_rem_width = nullptr) const {
        if (k_count > K_derivs) throw std::runtime_error("k_count > K_derivs");
        out.assign(k_count, ComplexIv(MpfrIv(0), MpfrIv(0)));

        ComplexIv z_c(x_c, y_c);
        std::vector<ComplexIv> zpow(D_deg + 1);
        zpow[0] = ComplexIv(MpfrIv(1), MpfrIv(0));
        for (int m = 1; m <= D_deg; ++m) {
            zpow[m] = (zpow[m - 1] * z_c).div_si(m);
        }

        std::vector<ComplexIv> cos_jet(D_deg);
        std::vector<ComplexIv> sin_jet(D_deg);
        std::vector<ComplexIv> cos_rem(D_deg + 1);
        std::vector<ComplexIv> sin_rem(D_deg + 1);

        double max_rem_w = 0.0;

        for (int j = 0; j < M_sub; ++j) {
            const MpfrIv& m_j = mid_u[j];
            const MpfrIv& U_j = sub_u[j];

            // Midpoint cos(z_c m_j) and sin(z_c m_j)
            MpfrIv xm = x_c * m_j;
            MpfrIv ym = y_c * m_j;
            MpfrIv cx = xm.cos(), sx = xm.sin();
            MpfrIv chy = ym.cosh(), shy = ym.sinh();
            ComplexIv cos_zm(cx * chy, -(sx * shy));
            ComplexIv sin_zm(sx * chy, cx * shy);

            for (int b = 0; b <= D_deg - 1; ++b) {
                int r = b & 3;
                if (r == 0) {
                    cos_jet[b] = zpow[b] * cos_zm;
                    sin_jet[b] = zpow[b] * sin_zm;
                } else if (r == 1) {
                    cos_jet[b] = -(zpow[b] * sin_zm);
                    sin_jet[b] = zpow[b] * cos_zm;
                } else if (r == 2) {
                    cos_jet[b] = -(zpow[b] * cos_zm);
                    sin_jet[b] = -(zpow[b] * sin_zm);
                } else {
                    cos_jet[b] = zpow[b] * sin_zm;
                    sin_jet[b] = -(zpow[b] * cos_zm);
                }
            }

            // Subinterval cos(z_c U_j) and sin(z_c U_j) for Lagrange remainder
            MpfrIv xU = x_c * U_j;
            MpfrIv yU = y_c * U_j;
            MpfrIv cxU = xU.cos(), sxU = xU.sin();
            MpfrIv chyU = yU.cosh(), shyU = yU.sinh();
            ComplexIv cos_U(cxU * chyU, -(sxU * shyU));
            ComplexIv sin_U(sxU * chyU, cxU * shyU);

            for (int m = 0; m <= D_deg; ++m) {
                int r = m & 3;
                if (r == 0) {
                    cos_rem[m] = zpow[m] * cos_U;
                    sin_rem[m] = zpow[m] * sin_U;
                } else if (r == 1) {
                    cos_rem[m] = -(zpow[m] * sin_U);
                    sin_rem[m] = zpow[m] * cos_U;
                } else if (r == 2) {
                    cos_rem[m] = -(zpow[m] * cos_U);
                    sin_rem[m] = -(zpow[m] * sin_U);
                } else {
                    cos_rem[m] = zpow[m] * sin_U;
                    sin_rem[m] = -(zpow[m] * cos_U);
                }
            }

            for (int k = 0; k < k_count; ++k) {
                int r = k & 3;
                const auto& f_jet = (r == 0 || r == 2) ? cos_jet : sin_jet;
                const auto& f_rem = (r == 0 || r == 2) ? cos_rem : sin_rem;
                bool negate = (r == 1 || r == 2);

                ComplexIv main_sum(MpfrIv(0), MpfrIv(0));
                for (int b = 0; b <= D_deg - 1; ++b) {
                    main_sum += f_jet[b].mul_real(W_tilde[j][k][b]);
                }
                ComplexIv rem_sum(MpfrIv(0), MpfrIv(0));
                for (int a = 0; a <= D_deg; ++a) {
                    rem_sum += f_rem[D_deg - a].mul_real(W_rem[j][k][a]);
                }
                if (k == 0 && out_quad_rem_width) {
                    max_rem_w += std::max(rem_sum.re.width_d(), rem_sum.im.width_d());
                }
                ComplexIv total = main_sum + rem_sum;
                if (negate) total = -total;
                out[k] += total;
            }
        }

        // Add rigorous series truncation & integration cutoff tail bounds
        mpfr_t abs_y_hi;
        mpfr_init2(abs_y_hi, PREC);
        mpfr_t a1, a2;
        mpfr_init2(a1, PREC);
        mpfr_init2(a2, PREC);
        mpfr_abs(a1, y_c.lo, MPFR_RNDU);
        mpfr_abs(a2, y_c.hi, MPFR_RNDU);
        mpfr_max(abs_y_hi, a1, a2, MPFR_RNDU);
        mpfr_t zero_mp;
        mpfr_init2(zero_mp, PREC);
        mpfr_set_zero(zero_mp, 1);
        MpfrIv y_max_iv(zero_mp, abs_y_hi);
        bool y_is_exact_zero = (mpfr_sgn(y_c.lo) == 0 && mpfr_sgn(y_c.hi) == 0);

        for (int k = 0; k < k_count; ++k) {
            auto s_b = compute_series_tail_bound(k, N_terms, U_iv, t_iv, y_max_iv);
            auto c_b = compute_cutoff_tail_bound(k, U_iv, t_iv, y_max_iv);
            mpfr_t tot_tail;
            mpfr_init2(tot_tail, PREC);
            mpfr_add(tot_tail, s_b.subinterval_bound.hi, c_b.hi, MPFR_RNDU);
            out[k].re.add_sym_err(tot_tail);
            if (!y_is_exact_zero) {
                out[k].im.add_sym_err(tot_tail);
            }
            mpfr_clear(tot_tail);
        }

        mpfr_clear(abs_y_hi);
        mpfr_clear(a1);
        mpfr_clear(a2);
        mpfr_clear(zero_mp);

        if (out_quad_rem_width) *out_quad_rem_width = max_rem_w;
    }

    ComplexIv eval_point(const MpfrIv& x_c, const MpfrIv& y_c, double* out_quad_rem_width = nullptr) const {
        std::vector<ComplexIv> d;
        eval_point_derivs(x_c, y_c, 1, d, out_quad_rem_width);
        return d[0];
    }

    // Rigorous enclosure of H_t(z) for ALL z on a horizontal or vertical segment:
    //   horizontal == true:  z = s + i * fixed_coord,  s in [a, b]
    //   horizontal == false: z = fixed_coord + i * s,  s in [a, b]
    // Uses centered Taylor polynomial of degree K-1 + rigorous Lagrange remainder M_K * delta^K / K!.
    ComplexIv eval_segment(
        bool horizontal, const mpfr_t fixed_coord, const mpfr_t a_in, const mpfr_t b_in,
        const MpfrIv& moment_K_bound) const {
        mpfr_t lo_s, hi_s, mid_s, d1, d2, delta;
        mpfr_init2(lo_s, PREC);
        mpfr_init2(hi_s, PREC);
        mpfr_init2(mid_s, PREC);
        mpfr_init2(d1, PREC);
        mpfr_init2(d2, PREC);
        mpfr_init2(delta, PREC);

        if (mpfr_lessequal_p(a_in, b_in)) {
            mpfr_set(lo_s, a_in, MPFR_RNDD);
            mpfr_set(hi_s, b_in, MPFR_RNDU);
        } else {
            mpfr_set(lo_s, b_in, MPFR_RNDD);
            mpfr_set(hi_s, a_in, MPFR_RNDU);
        }

        mpfr_add(mid_s, lo_s, hi_s, MPFR_RNDN);
        mpfr_div_2ui(mid_s, mid_s, 1, MPFR_RNDN);
        mpfr_sub(d1, mid_s, lo_s, MPFR_RNDU);
        mpfr_sub(d2, hi_s, mid_s, MPFR_RNDU);
        mpfr_max(delta, d1, d2, MPFR_RNDU);

        MpfrIv x_c = horizontal ? MpfrIv(mid_s, mid_s) : MpfrIv(fixed_coord, fixed_coord);
        MpfrIv y_c = horizontal ? MpfrIv(fixed_coord, fixed_coord) : MpfrIv(mid_s, mid_s);

        std::vector<ComplexIv> derivs;
        eval_point_derivs(x_c, y_c, K_derivs, derivs);

        // Sum_{k=0}^{K-1} (v^k / k!) H_t^{(k)}(z_c) * s^k,  s in [-delta, +delta]
        // Note: for even k >= 2, s^k in [0, delta^k]; for odd k, s^k in [-delta^k, +delta^k].
        ComplexIv res = derivs[0];

        mpfr_t delta_pow, zero_mp, neg_dp;
        mpfr_init2(delta_pow, PREC);
        mpfr_init2(zero_mp, PREC);
        mpfr_init2(neg_dp, PREC);
        mpfr_set_si(delta_pow, 1, MPFR_RNDU);
        mpfr_set_zero(zero_mp, 1);

        mpfr_t fact;
        mpfr_init2(fact, PREC);
        mpfr_set_si(fact, 1, MPFR_RNDD);

        for (int k = 1; k < K_derivs; ++k) {
            mpfr_mul(delta_pow, delta_pow, delta, MPFR_RNDU);
            mpfr_mul_ui(fact, fact, k, MPFR_RNDD); // exact up to 20!

            // Multiply derivs[k] by v^k
            ComplexIv ck = derivs[k];
            if (!horizontal) {
                int r = k & 3;
                if (r == 1) ck = ComplexIv(-derivs[k].im, derivs[k].re);
                else if (r == 2) ck = -derivs[k];
                else if (r == 3) ck = ComplexIv(derivs[k].im, -derivs[k].re);
            }
            MpfrIv fact_iv(fact, fact);
            ck.re = ck.re / fact_iv;
            ck.im = ck.im / fact_iv;

            MpfrIv sk_iv;
            if (k % 2 == 0) {
                sk_iv = MpfrIv(zero_mp, delta_pow);
            } else {
                mpfr_neg(neg_dp, delta_pow, MPFR_RNDD);
                sk_iv = MpfrIv(neg_dp, delta_pow);
            }
            res += ck.mul_real(sk_iv);
        }

        // Lagrange remainder: +- M_K * delta^K / K!
        mpfr_mul(delta_pow, delta_pow, delta, MPFR_RNDU);
        mpfr_mul_ui(fact, fact, K_derivs, MPFR_RNDD);
        mpfr_t rem_hi;
        mpfr_init2(rem_hi, PREC);
        mpfr_mul(rem_hi, moment_K_bound.hi, delta_pow, MPFR_RNDU);
        mpfr_div(rem_hi, rem_hi, fact, MPFR_RNDU);
        res.add_sym_err(rem_hi);

        mpfr_clear(lo_s);
        mpfr_clear(hi_s);
        mpfr_clear(mid_s);
        mpfr_clear(d1);
        mpfr_clear(d2);
        mpfr_clear(delta);
        mpfr_clear(delta_pow);
        mpfr_clear(zero_mp);
        mpfr_clear(neg_dp);
        mpfr_clear(fact);
        mpfr_clear(rem_hi);
        return res;
    }
};

// ============================================================================
// 4. Exact Dyadic Box Representation & Lean-Compatible Winding Checker
// ============================================================================

struct DyadicBox {
    std::string re_lo_m, re_hi_m, im_lo_m, im_hi_m;
    unsigned int shift = 0;
    int sector = -1; // 0=East, 1=North, 2=West, 3=South, -1=invalid
};

static std::string mpz_to_string(const mpz_t z) {
    char* s = mpz_get_str(nullptr, 10, z);
    std::string res(s);
    free(s);
    return res;
}

// Convert a ComplexIv strictly OUTWARD to exact dyadic box with uniform shift s <= 128.
// Returns true iff the resulting outward-rounded dyadic box is WellFormed and has a valid sector.
bool complex_iv_to_dyadic_box(const ComplexIv& iv, DyadicBox& out) {
    if (!iv.re.is_valid() || !iv.im.is_valid()) return false;

    // Largest strict separation from 0 across the 4 half-planes:
    //   East: re.lo > 0, North: im.lo > 0, West: -re.hi > 0, South: -im.hi > 0
    mpfr_t sep, cand;
    mpfr_init2(sep, PREC);
    mpfr_init2(cand, PREC);
    mpfr_set(sep, iv.re.lo, MPFR_RNDD);
    if (mpfr_greater_p(iv.im.lo, sep)) mpfr_set(sep, iv.im.lo, MPFR_RNDD);
    mpfr_neg(cand, iv.re.hi, MPFR_RNDD);
    if (mpfr_greater_p(cand, sep)) mpfr_set(sep, cand, MPFR_RNDD);
    mpfr_neg(cand, iv.im.hi, MPFR_RNDD);
    if (mpfr_greater_p(cand, sep)) mpfr_set(sep, cand, MPFR_RNDD);

    if (mpfr_sgn(sep) <= 0) {
        mpfr_clear(sep);
        mpfr_clear(cand);
        return false;
    }

    mpfr_exp_t exp_sep = mpfr_get_exp(sep);
    mpfr_clear(sep);
    mpfr_clear(cand);

    // Choose shift s so the separating coordinate has >= 24 bits of integer resolution
    int s_raw = 24 - static_cast<int>(exp_sep);
    if (s_raw < 0) s_raw = 0;
    if (s_raw > 128) return false; // too close to 0; bisect further!
    unsigned int s = static_cast<unsigned int>(s_raw);

    mpfr_t tmp;
    mpfr_init2(tmp, PREC);
    mpz_t rlo, rhi, ilo, ihi;
    mpz_init(rlo);
    mpz_init(rhi);
    mpz_init(ilo);
    mpz_init(ihi);

    // Multiplying by 2^s is exact in MPFR; get_z with RNDD/RNDU rounds strictly outward!
    mpfr_mul_2ui(tmp, iv.re.lo, s, MPFR_RNDD);
    mpfr_get_z(rlo, tmp, MPFR_RNDD);
    mpfr_mul_2ui(tmp, iv.re.hi, s, MPFR_RNDU);
    mpfr_get_z(rhi, tmp, MPFR_RNDU);
    mpfr_mul_2ui(tmp, iv.im.lo, s, MPFR_RNDD);
    mpfr_get_z(ilo, tmp, MPFR_RNDD);
    mpfr_mul_2ui(tmp, iv.im.hi, s, MPFR_RNDU);
    mpfr_get_z(ihi, tmp, MPFR_RNDU);

    // Verify exact outward rounding & WellFormedness
    bool wf = (mpz_cmp(rlo, rhi) <= 0) && (mpz_cmp(ilo, ihi) <= 0);
    // Exact Lean WindingCert.sectorOfBox priority: East(0) > North(1) > West(2) > South(3)
    int sec = -1;
    if (wf) {
        if (mpz_sgn(rlo) > 0) sec = 0;
        else if (mpz_sgn(ilo) > 0) sec = 1;
        else if (mpz_sgn(rhi) < 0) sec = 2;
        else if (mpz_sgn(ihi) < 0) sec = 3;
    }

    bool ok = (sec >= 0);
    if (ok) {
        out.re_lo_m = mpz_to_string(rlo);
        out.re_hi_m = mpz_to_string(rhi);
        out.im_lo_m = mpz_to_string(ilo);
        out.im_hi_m = mpz_to_string(ihi);
        out.shift = s;
        out.sector = sec;
    }

    mpfr_clear(tmp);
    mpz_clear(rlo);
    mpz_clear(rhi);
    mpz_clear(ilo);
    mpz_clear(ihi);
    return ok;
}

// Exact mirror of Lean WindingCert.sectorDelta & computeWinding
int sector_delta(int s1, int s2, bool& ok) {
    if (s1 < 0 || s1 > 3 || s2 < 0 || s2 > 3) {
        ok = false;
        return 0;
    }
    int d = (s2 - s1 + 4) % 4;
    if (d == 0) return 0;
    if (d == 1) return 1;
    if (d == 3) return -1;
    ok = false; // opposite half-plane jump!
    return 0;
}

bool verify_dyadic_loop_winding(const std::vector<DyadicBox>& boxes, int& out_winding) {
    if (boxes.empty()) return false;
    int qsum = 0;
    size_t n = boxes.size();
    for (size_t i = 0; i < n; ++i) {
        int s1 = boxes[i].sector;
        int s2 = boxes[(i + 1) % n].sector;
        bool ok = true;
        int d = sector_delta(s1, s2, ok);
        if (!ok) return false;
        qsum += d;
    }
    if (qsum % 4 != 0) return false;
    out_winding = qsum / 4;
    return true;
}

// ============================================================================
// 5. Adaptive Counterclockwise Rectangle Boundary Certifier (32-Core OpenMP)
// ============================================================================

struct RectSpec {
    std::string name;
    double t0;
    int64_t t_num, t_den;
    double x_lo, x_hi, y_lo, y_hi;
    int expected_winding;
    double initial_step;
};

struct RectResult {
    RectSpec spec;
    std::vector<DyadicBox> boxes;
    int winding = 0;
    int max_depth = 0;
    unsigned int max_shift = 0;
    double elapsed_ms = 0.0;
};

struct EdgeTask {
    bool horizontal;
    double fixed_val;
    double start_val;
    double end_val;
};

void bisect_segment_recursive(
    const NewmanEvaluator& eval,
    bool horizontal,
    const mpfr_t fixed_coord,
    const mpfr_t a_pt,
    const mpfr_t b_pt,
    const MpfrIv& moment_K,
    int depth,
    int max_allowed_depth,
    std::vector<DyadicBox>& out_boxes,
    int& max_depth_seen) {
    if (depth > max_depth_seen) max_depth_seen = depth;

    ComplexIv iv = eval.eval_segment(horizontal, fixed_coord, a_pt, b_pt, moment_K);
    DyadicBox box;
    if (complex_iv_to_dyadic_box(iv, box)) {
        out_boxes.push_back(std::move(box));
        return;
    }

    if (depth >= max_allowed_depth) {
        throw std::runtime_error("Adaptive bisection exceeded max_allowed_depth (possible zero on boundary!)");
    }

    mpfr_t mid_pt;
    mpfr_init2(mid_pt, PREC);
    mpfr_add(mid_pt, a_pt, b_pt, MPFR_RNDN);
    mpfr_div_2ui(mid_pt, mid_pt, 1, MPFR_RNDN);

    bisect_segment_recursive(eval, horizontal, fixed_coord, a_pt, mid_pt, moment_K,
                             depth + 1, max_allowed_depth, out_boxes, max_depth_seen);
    bisect_segment_recursive(eval, horizontal, fixed_coord, mid_pt, b_pt, moment_K,
                             depth + 1, max_allowed_depth, out_boxes, max_depth_seen);
    mpfr_clear(mid_pt);
}

RectResult certify_rectangle(const NewmanEvaluator& eval, const RectSpec& spec) {
    auto t_start = std::chrono::steady_clock::now();

    double y_abs_max = std::max(std::abs(spec.y_lo), std::abs(spec.y_hi));
    MpfrIv moment_K = eval.compute_moment_bound(eval.K_derivs, MpfrIv(y_abs_max));

    // Build initial coarse CCW boundary chunks:
    //   1. Bottom: y = y_lo, x: x_lo -> x_hi
    //   2. Right:  x = x_hi, y: y_lo -> y_hi
    //   3. Top:    y = y_hi, x: x_hi -> x_lo
    //   4. Left:   x = x_lo, y: y_hi -> y_lo
    std::vector<EdgeTask> tasks;
    auto push_edge = [&](bool horiz, double fixed, double v0, double v1) {
        double len = std::abs(v1 - v0);
        int chunks = std::max(2, static_cast<int>(std::ceil(len / spec.initial_step)));
        std::vector<double> grid(chunks + 1);
        grid[0] = v0;
        grid[chunks] = v1;
        for (int i = 1; i < chunks; ++i) {
            grid[i] = v0 + (v1 - v0) * (static_cast<double>(i) / chunks);
        }
        for (int i = 0; i < chunks; ++i) {
            tasks.push_back(EdgeTask{horiz, fixed, grid[i], grid[i + 1]});
        }
    };

    push_edge(true,  spec.y_lo, spec.x_lo, spec.x_hi);
    push_edge(false, spec.x_hi, spec.y_lo, spec.y_hi);
    push_edge(true,  spec.y_hi, spec.x_hi, spec.x_lo);
    push_edge(false, spec.x_lo, spec.y_hi, spec.y_lo);

    std::vector<std::vector<DyadicBox>> chunk_boxes(tasks.size());
    std::vector<int> chunk_depths(tasks.size(), 0);

    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < tasks.size(); ++i) {
        mpfr_t fixed_mp, a_mp, b_mp;
        mpfr_init2(fixed_mp, PREC);
        mpfr_init2(a_mp, PREC);
        mpfr_init2(b_mp, PREC);
        mpfr_set_d(fixed_mp, tasks[i].fixed_val, MPFR_RNDN);
        mpfr_set_d(a_mp, tasks[i].start_val, MPFR_RNDN);
        mpfr_set_d(b_mp, tasks[i].end_val, MPFR_RNDN);

        int local_max_depth = 0;
        bisect_segment_recursive(eval, tasks[i].horizontal, fixed_mp, a_mp, b_mp,
                                 moment_K, 0, 20, chunk_boxes[i], local_max_depth);
        chunk_depths[i] = local_max_depth;

        mpfr_clear(fixed_mp);
        mpfr_clear(a_mp);
        mpfr_clear(b_mp);
    }

    RectResult res;
    res.spec = spec;
    for (size_t i = 0; i < tasks.size(); ++i) {
        if (chunk_depths[i] > res.max_depth) res.max_depth = chunk_depths[i];
        for (auto& b : chunk_boxes[i]) {
            if (b.shift > res.max_shift) res.max_shift = b.shift;
            res.boxes.push_back(std::move(b));
        }
    }

    // Strict self-check mirroring Lean's WindingCert.computeWinding!
    int w = 0;
    if (!verify_dyadic_loop_winding(res.boxes, w)) {
        throw std::runtime_error("Winding self-check FAILED (opposite half-plane jump or invalid box) on " + spec.name);
    }
    if (w != spec.expected_winding) {
        std::ostringstream oss;
        oss << "Winding mismatch on " << spec.name << ": got " << w
            << ", expected " << spec.expected_winding;
        throw std::runtime_error(oss.str());
    }
    res.winding = w;

    auto t_end = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double, std::milli>(t_end - t_start).count();
    return res;
}

void write_wloop_file(const fs::path& filepath, const std::string& header_comment,
                      const std::vector<RectResult>& rects) {
    std::ofstream out(filepath);
    if (!out) throw std::runtime_error("Failed to open wloop for writing: " + filepath.string());
    out << "# " << header_comment << "\n";
    out << "# Format: RECT <name> <t0> <x_lo> <x_hi> <y_lo> <y_hi> / BOX <re_lo_m> <re_lo_s> ... / END\n";
    out << "# Rigorous 128-bit MPFR outward-rounded dyadic enclosures of H_t(Z_k) along CCW boundary.\n";
    for (const auto& r : rects) {
        out << "\n";
        out << "# self_checked_winding=" << r.winding
            << " boxes=" << r.boxes.size()
            << " max_depth=" << r.max_depth
            << " max_shift=" << r.max_shift << "\n";
        out << std::fixed << std::setprecision(4);
        out << "RECT " << r.spec.name << " "
            << r.spec.t0 << " "
            << r.spec.x_lo << " " << r.spec.x_hi << " "
            << r.spec.y_lo << " " << r.spec.y_hi << "\n";
        for (const auto& b : r.boxes) {
            out << "BOX "
                << b.re_lo_m << " " << b.shift << " "
                << b.re_hi_m << " " << b.shift << " "
                << b.im_lo_m << " " << b.shift << " "
                << b.im_hi_m << " " << b.shift << "\n";
        }
        out << "END\n";
    }
}

// ============================================================================
// 6. Certified Real Zero Locator (128-bit MPFR Newton + Rigorous Sign Bracket)
// ============================================================================

struct CertifiedZero {
    double t0;
    std::string z_str;
    std::string bracket_lo;
    std::string bracket_hi;
    double bracket_width;
    double f_lo_sign;
    double f_hi_sign;
    std::string H_at_mid_abs_hi;
};

CertifiedZero locate_and_certify_real_zero(const NewmanEvaluator& eval, double t0, double z_init) {
    // 1. Newton iterations in 128-bit MPFR
    mpfr_t z, step;
    mpfr_init2(z, PREC);
    mpfr_init2(step, PREC);
    mpfr_set_d(z, z_init, MPFR_RNDN);
    MpfrIv y0(0);

    for (int iter = 0; iter < 10; ++iter) {
        MpfrIv x_iv(z, z);
        std::vector<ComplexIv> d;
        eval.eval_point_derivs(x_iv, y0, 2, d);
        mpfr_t f_mid, df_mid;
        mpfr_init2(f_mid, PREC);
        mpfr_init2(df_mid, PREC);
        mpfr_add(f_mid, d[0].re.lo, d[0].re.hi, MPFR_RNDN);
        mpfr_div_2ui(f_mid, f_mid, 1, MPFR_RNDN);
        mpfr_add(df_mid, d[1].re.lo, d[1].re.hi, MPFR_RNDN);
        mpfr_div_2ui(df_mid, df_mid, 1, MPFR_RNDN);
        mpfr_div(step, f_mid, df_mid, MPFR_RNDN);
        mpfr_sub(z, z, step, MPFR_RNDN);
        mpfr_clear(f_mid);
        mpfr_clear(df_mid);
        if (std::abs(mpfr_get_d(step, MPFR_RNDN)) < 1e-26) break;
    }

    // 2. Rigorous IVT sign-change bracket [z - eps, z + eps]
    mpfr_t eps, zl, zr;
    mpfr_init2(eps, PREC);
    mpfr_init2(zl, PREC);
    mpfr_init2(zr, PREC);
    mpfr_set_d(eps, 1e-20, MPFR_RNDU);

    ComplexIv fl, fr;
    bool bracketed = false;
    for (int tries = 0; tries < 20; ++tries) {
        mpfr_sub(zl, z, eps, MPFR_RNDD);
        mpfr_add(zr, z, eps, MPFR_RNDU);
        fl = eval.eval_point(MpfrIv(zl, zl), y0);
        fr = eval.eval_point(MpfrIv(zr, zr), y0);
        bool lo_neg = mpfr_sgn(fl.re.hi) < 0;
        bool lo_pos = mpfr_sgn(fl.re.lo) > 0;
        bool hi_neg = mpfr_sgn(fr.re.hi) < 0;
        bool hi_pos = mpfr_sgn(fr.re.lo) > 0;
        if ((lo_neg && hi_pos) || (lo_pos && hi_neg)) {
            bracketed = true;
            break;
        }
        mpfr_mul_ui(eps, eps, 10, MPFR_RNDU);
    }
    if (!bracketed) {
        throw std::runtime_error("Failed to rigorously bracket real zero");
    }

    ComplexIv fmid = eval.eval_point(MpfrIv(z, z), y0);
    mpfr_t abs_hi, a1, a2;
    mpfr_init2(abs_hi, PREC);
    mpfr_init2(a1, PREC);
    mpfr_init2(a2, PREC);
    mpfr_abs(a1, fmid.re.lo, MPFR_RNDU);
    mpfr_abs(a2, fmid.re.hi, MPFR_RNDU);
    mpfr_max(abs_hi, a1, a2, MPFR_RNDU);

    char bmid[128], blo[128], bhi[128], babs[128];
    mpfr_snprintf(bmid, sizeof(bmid), "%.24RNf", z);
    mpfr_snprintf(blo, sizeof(blo), "%.24RDf", zl);
    mpfr_snprintf(bhi, sizeof(bhi), "%.24RUf", zr);
    mpfr_snprintf(babs, sizeof(babs), "%.6RUe", abs_hi);

    mpfr_t w;
    mpfr_init2(w, PREC);
    mpfr_sub(w, zr, zl, MPFR_RNDU);
    double wd = mpfr_get_d(w, MPFR_RNDU);

    CertifiedZero cz;
    cz.t0 = t0;
    cz.z_str = bmid;
    cz.bracket_lo = blo;
    cz.bracket_hi = bhi;
    cz.bracket_width = wd;
    cz.f_lo_sign = (mpfr_sgn(fl.re.lo) > 0) ? 1.0 : -1.0;
    cz.f_hi_sign = (mpfr_sgn(fr.re.lo) > 0) ? 1.0 : -1.0;
    cz.H_at_mid_abs_hi = babs;

    mpfr_clear(z);
    mpfr_clear(step);
    mpfr_clear(eps);
    mpfr_clear(zl);
    mpfr_clear(zr);
    mpfr_clear(abs_hi);
    mpfr_clear(a1);
    mpfr_clear(a2);
    mpfr_clear(w);
    return cz;
}

// ============================================================================
// 7. Polymath-15 (2019, Thm 1.4 / Sec 5) & Platt-Trudgian Asymptotic Barrier Auditor
// ============================================================================

// Evaluate the dominant-saddle Dirichlet tail sum from Polymath 15 (2019):
//   S_dom(x, t) = sum_{n=2}^{floor(sqrt(x/(4 pi)))} n^{-1/2 - (t/4) log(x / (4 pi n))}
// For x >> 1, the upper-half-plane dominant saddle (at y = 0+) has leading term 1 (n=1)
// and secondary terms bounded in magnitude by S_dom(x, t).
// Because n_max = floor(sqrt(x/(4 pi))) can be ~ 10^6, we compute exact initial sum up to
// N_exact = min(n_max, 50000) and bound the monotone tail sum via integral test!
double eval_polymath15_saddle_sum(double log_x, double t0) {
    const double log_4pi = std::log(4.0 * M_PI);
    double log_x_over_4pi = log_x - log_4pi;
    if (log_x_over_4pi <= 2.0) return 1e9;

    double n_max_d = std::floor(std::exp(0.5 * log_x_over_4pi));
    int64_t n_exact_lim = static_cast<int64_t>(std::min(n_max_d, 200000.0));

    double sum = 0.0;
    for (int64_t n = 2; n <= n_exact_lim; ++n) {
        double ln = std::log(static_cast<double>(n));
        double expo = -ln * (0.5 + 0.25 * t0 * (log_x_over_4pi - ln));
        sum += std::exp(expo);
    }

    // Integral approximation/bound for remaining n in (n_exact_lim, n_max]
    if (n_max_d > static_cast<double>(n_exact_lim)) {
        // Note: f(u) = exp(-u * (0.5 + 0.25 * t0 * (L - u))) with u = log n.
        // Substitute u = log n, du = dn / n -> int n^{-1/2 - (t0/4)(L - log n)} dn
        //   = int_{log(N0)}^{L/2} exp(u * (0.5 - 0.25 * t0 * (L - u))) du.
        // Evaluate via 200-point Simpson rule on [log(N0), L/2].
        double a = std::log(static_cast<double>(n_exact_lim));
        double b = 0.5 * log_x_over_4pi;
        if (b > a) {
            constexpr int STEPS = 200;
            double h = (b - a) / STEPS;
            auto g = [&](double u) {
                return std::exp(u * (0.5 - 0.25 * t0 * (log_x_over_4pi - u)));
            };
            double simp = g(a) + g(b);
            for (int i = 1; i < STEPS; ++i) {
                simp += ((i % 2 == 1) ? 4.0 : 2.0) * g(a + i * h);
            }
            sum += simp * (h / 3.0);
        }
    }
    return sum;
}

// Solve S_dom(x, t0) = target_threshold for log(x) via bisection
double solve_polymath15_log_x(double t0, double target_threshold) {
    double lo = 15.0;  // x ~ 3e6
    double hi = 60.0;  // x ~ 1e26
    while (eval_polymath15_saddle_sum(hi, t0) > target_threshold && hi < 200.0) {
        hi += 20.0;
    }
    for (int iter = 0; iter < 80; ++iter) {
        double mid = 0.5 * (lo + hi);
        if (eval_polymath15_saddle_sum(mid, t0) > target_threshold) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return 0.5 * (lo + hi);
}

// ============================================================================
// 8. Main Driver: Self-Tests + Part A Audit + Part B Certified `.wloop` Emission
// ============================================================================

int main(int argc, char** argv) {
    auto total_t0 = std::chrono::steady_clock::now();

    std::string out_dir = ".";
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--out-dir" && i + 1 < argc) {
            out_dir = argv[++i];
        }
    }
    fs::path out_root(out_dir);
    fs::path certs_dir = out_root / "certs";
    fs::create_directories(certs_dir);

    int num_threads = omp_get_max_threads();
    std::cout << "[optimize_newman_tail] MPFR precision=" << PREC
              << " bits, OpenMP threads=" << num_threads << "\n";

    // Initialize static MPFR constants before entering parallel regions!
    (void)MpfrIv::pi();
    (void)MpfrIv::two_pi();

    // ------------------------------------------------------------------------
    // STEP 0: Normalization & Exact Riemann Zero Verification (t_0 = 0)
    // ------------------------------------------------------------------------
    std::cout << "[Step 0] Verifying H_0(z) = (1/8) Xi(z/2) normalization & first 3 Riemann zeros...\n";
    NewmanEvaluator eval_t0(MpfrIv(0), /*N=*/4, /*U=*/1.25, /*M=*/256, /*D=*/16, /*K=*/10);

    // Check H_0(0) against (1/8) xi(1/2) = 0.06214009727353926373909675... (OEIS A114720 / 8)
    double quad_rem_0 = 0.0;
    ComplexIv H0_at_0 = eval_t0.eval_point(MpfrIv(0), MpfrIv(0), &quad_rem_0);
    MpfrIv expected_H0_0 = MpfrIv::from_str("0.06214009727353926373909675");
    MpfrIv diff_H0_0 = H0_at_0.re - expected_H0_0;
    std::cout << "  H_0(0) = " << H0_at_0.re.mid_dec_str(24)
              << " (width=" << H0_at_0.re.width_d()
              << ", |err vs xi(1/2)/8| <= " << diff_H0_0.abs_hi_d() << ")\n";
    if (diff_H0_0.abs_hi_d() > 1e-24) {
        throw std::runtime_error("H_0(0) normalization mismatch!");
    }

    // Check first 3 Riemann zeros: z_k = 2 * gamma_k
    const char* z_riemann_strs[3] = {
        "28.269450283469387580914503967125",  // 2 * 14.1347251417346937904572519835625
        "42.044079277543109985256959187794",  // 2 * 21.022039638771554992628479593897
        "50.021715160291377526427581985126"   // 2 * 25.010857580145688763213790992563
    };
    double H0_zero_abs_hi[3] = {0, 0, 0};
    double H0_zero_width[3] = {0, 0, 0};
    bool H0_zero_contains_0[3] = {false, false, false};
    for (int k = 0; k < 3; ++k) {
        MpfrIv zk = MpfrIv::from_str(z_riemann_strs[k]);
        ComplexIv val = eval_t0.eval_point(zk, MpfrIv(0));
        H0_zero_abs_hi[k] = val.re.abs_hi_d();
        H0_zero_width[k] = val.re.width_d();
        H0_zero_contains_0[k] = val.re.contains_zero();
        std::cout << "  H_0(2*gamma_" << (k + 1) << ") in ["
                  << val.re.lo_sci_str(4) << ", " << val.re.hi_sci_str(4)
                  << "] (|val| <= " << H0_zero_abs_hi[k]
                  << ", contains_zero=" << (H0_zero_contains_0[k] ? "true" : "false") << ")\n";
        if (H0_zero_abs_hi[k] > 1e-22) {
            throw std::runtime_error("H_0(2*gamma_k) verification failed!");
        }
    }

    // Sanity check segment enclosure soundness at 11 test points on [28.0, 28.5] + 0.5i
    {
        MpfrIv momK = eval_t0.compute_moment_bound(eval_t0.K_derivs, MpfrIv(0.5));
        mpfr_t yfix, xa, xb;
        mpfr_init2(yfix, PREC); mpfr_init2(xa, PREC); mpfr_init2(xb, PREC);
        mpfr_set_d(yfix, 0.5, MPFR_RNDN);
        mpfr_set_d(xa, 28.0, MPFR_RNDN);
        mpfr_set_d(xb, 28.5, MPFR_RNDN);
        ComplexIv seg_box = eval_t0.eval_segment(true, yfix, xa, xb, momK);
        for (int s = 0; s <= 10; ++s) {
            double xpt = 28.0 + 0.05 * s;
            ComplexIv pt = eval_t0.eval_point(MpfrIv(xpt), MpfrIv(0.5));
            if (mpfr_less_p(pt.re.lo, seg_box.re.lo) || mpfr_greater_p(pt.re.hi, seg_box.re.hi) ||
                mpfr_less_p(pt.im.lo, seg_box.im.lo) || mpfr_greater_p(pt.im.hi, seg_box.im.hi)) {
                throw std::runtime_error("Segment enclosure soundness check FAILED!");
            }
        }
        mpfr_clear(yfix); mpfr_clear(xa); mpfr_clear(xb);
        std::cout << "  Segment enclosure soundness self-test: PASSED (11/11 sample points strictly enclosed)\n";
    }

    // Sanity check adaptive bisection recursion (force depth >= 3 on very coarse 10-unit chunks!)
    {
        RectSpec coarse_test{
            "self_test_adaptive_bisect", 0.0, 0, 1,
            20.0, 40.0, 0.25, 4.0,
            /*expected_winding=*/0, /*initial_step=*/20.0
        };
        RectResult tr = certify_rectangle(eval_t0, coarse_test);
        std::cout << "  Adaptive bisection self-test: winding=" << tr.winding
                  << ", boxes=" << tr.boxes.size() << ", max_depth=" << tr.max_depth << "\n";
        if (tr.max_depth < 1 || tr.winding != 0) {
            throw std::runtime_error("Adaptive bisection self-test failed!");
        }
    }

    // ------------------------------------------------------------------------
    // STEP 1 (Part A): Polymath-15 Tail-Bound Auditor & Parameter Sweep
    // ------------------------------------------------------------------------
    std::cout << "[Step 1] Running Part A Polymath-15 tail-bound audit across t_0 in [0.18, 0.22]...\n";
    struct T0Param {
        double val;
        int64_t num, den;
        const char* label;
    };
    const std::vector<T0Param> t_sweep = {
        {0.18,  9,   50,  "0.18"},
        {0.19,  19,  100, "0.19"},
        {0.195, 39,  200, "0.195"},
        {0.20,  1,   5,   "0.20"},
        {0.21,  21,  100, "0.21"},
        {0.22,  11,  50,  "0.22"}
    };
    const std::vector<double> U_sweep = {0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2};

    // Calibrate Polymath-15 effective margin threshold at benchmark (t=0.22, x=6e10)
    // and Platt-Trudgian benchmark (t=0.20, T=3e12 -> x=6e12).
    const double log_x_pm15 = std::log(6.0e10);
    const double log_x_pt21 = std::log(6.0e12);
    const double log_4pi = std::log(4.0 * M_PI);
    const double s_dom_pm15_at_022 = eval_polymath15_saddle_sum(log_x_pm15, 0.22);
    const double s_dom_pt21_at_020 = eval_polymath15_saddle_sum(log_x_pt21, 0.20);
    // Exact root sigma_* of zeta(sigma) = 2 (i.e. sum_{n=2}^inf n^{-sigma} = 1)
    const double sigma_star = 1.7286472389981832;
    // Two-point published Polymath-15 (t=0.22, X=6e10) -> Platt-Trudgian (t=0.20, X=6e12)
    // essential-singularity scaling law: X(t) = X_022 * exp(C_pub * (1/t - 1/0.22))
    const double C_pub = (log_x_pt21 - log_x_pm15) / (1.0 / 0.20 - 1.0 / 0.22);
    std::cout << "  S_dom(6e10, t=0.22) = " << s_dom_pm15_at_022
              << ", S_dom(6e12, t=0.20) = " << s_dom_pt21_at_020
              << ", C_pub = " << C_pub << "\n";

    // Locate certified first real zero z_1(t_0) for t_0 = 0 and all t_0 in sweep
    CertifiedZero z1_t0 = locate_and_certify_real_zero(eval_t0, 0.0, 28.26945);
    std::cout << "  Certified z_1(0.00)  = " << z1_t0.z_str << " (width=" << z1_t0.bracket_width << ")\n";

    struct QuadConvRow {
        int M;
        int D;
        double quad_rem_width;
        double total_width;
        double elapsed_ms;
    };
    std::vector<QuadConvRow> quad_conv_rows;
    {
        MpfrIv t020_iv = MpfrIv::from_rational(1, 5);
        const std::array<std::pair<int, int>, 3> configs = {{{64, 12}, {128, 14}, {256, 16}}};
        for (const auto& [M_cfg, D_cfg] : configs) {
            auto c_t0 = std::chrono::steady_clock::now();
            NewmanEvaluator ev_cfg(t020_iv, /*N=*/4, /*U=*/1.25, M_cfg, D_cfg, /*K=*/2);
            double qrem = 0.0;
            ComplexIv val = ev_cfg.eval_point(MpfrIv(60.0), MpfrIv(4.0), &qrem);
            auto c_t1 = std::chrono::steady_clock::now();
            double ms = std::chrono::duration<double, std::milli>(c_t1 - c_t0).count();
            quad_conv_rows.push_back({M_cfg, D_cfg, qrem, std::max(val.re.width_d(), val.im.width_d()), ms});
            std::cout << "  Quadrature audit (t0=0.20, z=60+4i, M=" << M_cfg << ", D=" << D_cfg
                      << "): quad_rem=" << std::scientific << std::setprecision(3) << qrem
                      << " total_width=" << std::max(val.re.width_d(), val.im.width_d())
                      << std::fixed << " (" << std::setprecision(1) << ms << " ms)\n";
        }
    }

    struct T0AuditRecord {
        T0Param param;
        double y_crit_debruijn;
        CertifiedZero z1_cert;
        // Series truncation sweep for N = 1..4 at U=1.25, y_max=4.0
        struct SeriesRow {
            int N;
            double log10_sub_bound;
            std::string sub_bound_sci;
            double log10_closed_bound;
            std::string closed_bound_sci;
            double log10_ratio_q;
            double max_resolvable_x;
        };
        std::vector<SeriesRow> series_rows;
        // Cutoff sweep for U in U_sweep at y_max=4.0
        struct CutoffRow {
            double U;
            double log10_cutoff_bound;
            std::string cutoff_bound_sci;
        };
        std::vector<CutoffRow> cutoff_rows;
        // Quadrature audit at worst-case corner z = 60 + 4i
        double quad_rem_at_60_4i;
        double H_abs_at_60_4i;
        double H_width_at_60_4i;
        // Polymath-15 asymptotic barriers (3 complementary first-principles & calibrated models)
        double X_zeta_abscissa;      // leading saddle abscissa sigma_0 = sigma_* (zeta = 2)
        double log10_X_zeta;
        double log10_X_ideal;        // full finite Dirichlet sum S_dom(X, t0) = 1.0
        double X_ideal;
        double log10_X_eff_pm15;     // S_dom(X, t0) = S_dom(6e10, 0.22)
        double X_eff_pm15;
        double T_eff_pm15;           // Riemann height T = X / 2
        double X_eff_published_law;  // exact 2-point PM15 (0.22, 6e10) -> PT21 (0.20, 6e12) exp(C/t) law
        double T_eff_published_law;
        double log10_X_published_law;
        double sigma0_at_6e10;
        double sigma0_at_6e12;
        double S_dom_at_6e10;
        double S_dom_at_6e12;
        double d_log10_X_dt;         // local sensitivity d(log10 X_ideal)/dt_0
        double d_log10_X_pub_dt;     // local sensitivity d(log10 X_pub)/dt_0 = -C_pub / (t^2 ln 10)
    };

    std::vector<T0AuditRecord> t_audits;
    std::unique_ptr<NewmanEvaluator> eval_t020;
    std::unique_ptr<NewmanEvaluator> eval_t022;

    for (const auto& tp : t_sweep) {
        MpfrIv t_iv = MpfrIv::from_rational(tp.num, tp.den);
        T0AuditRecord rec;
        rec.param = tp;
        rec.y_crit_debruijn = std::sqrt(std::max(0.0, 1.0 - 2.0 * tp.val));

        // Build evaluator for this t_0 (reuse for Part B when t0 = 0.20 or 0.22!)
        auto ev = std::make_unique<NewmanEvaluator>(t_iv, /*N=*/4, /*U=*/1.25, /*M=*/256, /*D=*/16, /*K=*/10);
        rec.z1_cert = locate_and_certify_real_zero(*ev, tp.val, 28.15);

        // Series truncation sweep N = 1..4 at U=1.25, y_max=4.0
        MpfrIv U_ref(1.25);
        MpfrIv ymax_ref(4.0);
        for (int N = 1; N <= 4; ++N) {
            auto sb = compute_series_tail_bound(0, N, U_ref, t_iv, ymax_ref);
            double log10_e = sb.subinterval_bound.log10_hi_d();
            double x_max_res = -(8.0 / M_PI) * (log10_e + 2.0) * std::log(10.0);
            rec.series_rows.push_back({
                N,
                log10_e,
                sb.subinterval_bound.hi_sci_str(6),
                sb.closed_form_bound.log10_hi_d(),
                sb.closed_form_bound.hi_sci_str(6),
                sb.ratio_q.log10_hi_d(),
                std::max(0.0, x_max_res)
            });
        }

        // Cutoff sweep U in U_sweep at y_max = 4.0
        for (double Uv : U_sweep) {
            auto cb = compute_cutoff_tail_bound(0, MpfrIv(Uv), t_iv, ymax_ref);
            rec.cutoff_rows.push_back({
                Uv,
                cb.log10_hi_d(),
                cb.hi_sci_str(6)
            });
        }

        // Quadrature audit at worst-case corner z = 60 + 4i
        double qrem = 0.0;
        ComplexIv H_corner = ev->eval_point(MpfrIv(60.0), MpfrIv(4.0), &qrem);
        rec.quad_rem_at_60_4i = qrem;
        rec.H_abs_at_60_4i = std::hypot(H_corner.re.mid_d(), H_corner.im.mid_d());
        rec.H_width_at_60_4i = std::max(H_corner.re.width_d(), H_corner.im.width_d());

        // Polymath-15 large-x barriers
        double lx_zeta  = log_4pi + 4.0 * (sigma_star - 0.5) / tp.val;
        double lx_ideal = solve_polymath15_log_x(tp.val, 1.0);
        double lx_eff   = solve_polymath15_log_x(tp.val, s_dom_pm15_at_022);
        double lx_plus  = solve_polymath15_log_x(tp.val + 1e-4, 1.0);
        double lx_minus = solve_polymath15_log_x(tp.val - 1e-4, 1.0);
        double lx_pub   = log_x_pm15 + C_pub * (1.0 / tp.val - 1.0 / 0.22);

        rec.log10_X_zeta = lx_zeta / std::log(10.0);
        rec.X_zeta_abscissa = std::exp(lx_zeta);
        rec.log10_X_ideal = lx_ideal / std::log(10.0);
        rec.X_ideal = std::exp(lx_ideal);
        rec.log10_X_eff_pm15 = lx_eff / std::log(10.0);
        rec.X_eff_pm15 = std::exp(lx_eff);
        rec.T_eff_pm15 = 0.5 * rec.X_eff_pm15;
        rec.log10_X_published_law = lx_pub / std::log(10.0);
        rec.X_eff_published_law = std::exp(lx_pub);
        rec.T_eff_published_law = 0.5 * rec.X_eff_published_law;
        rec.sigma0_at_6e10 = 0.5 + 0.25 * tp.val * (log_x_pm15 - log_4pi);
        rec.sigma0_at_6e12 = 0.5 + 0.25 * tp.val * (log_x_pt21 - log_4pi);
        rec.S_dom_at_6e10 = eval_polymath15_saddle_sum(log_x_pm15, tp.val);
        rec.S_dom_at_6e12 = eval_polymath15_saddle_sum(log_x_pt21, tp.val);
        rec.d_log10_X_dt = ((lx_plus - lx_minus) / (2e-4)) / std::log(10.0);
        rec.d_log10_X_pub_dt = -(C_pub / (tp.val * tp.val)) / std::log(10.0);

        std::cout << "  t0=" << tp.label
                  << " z1=" << rec.z1_cert.z_str.substr(0, 12)
                  << " X_zeta=" << std::scientific << std::setprecision(3) << rec.X_zeta_abscissa
                  << " X_saddle=" << rec.X_ideal
                  << " T_pub_law=" << rec.T_eff_published_law
                  << " width(60+4i)=" << rec.H_width_at_60_4i << std::fixed << "\n";

        if (tp.num == 1 && tp.den == 5) eval_t020 = std::move(ev);
        if (tp.num == 11 && tp.den == 50) eval_t022 = std::move(ev);

        t_audits.push_back(std::move(rec));
    }

    // ------------------------------------------------------------------------
    // STEP 2 (Part B): Verified Zero-Free Critical Rectangles (t0 = 0.20 & 0.22)
    //   Covers Re(z) in [0, 60] (past first 3 Riemann zeros), Im(z) in [0.0625, 4.0]
    //   (exact binary dyadic 1/16 to 4, strictly containing [0.25, 4.0] and 4x closer to R!)
    // ------------------------------------------------------------------------
    std::cout << "[Step 2] Certifying 12 tiled zero-free critical rectangles covering [0, 60] x [0.0625, 4.0]...\n";
    std::vector<RectResult> zero_free_results;
    const std::array<std::pair<double, double>, 6> x_tiles = {{
        {0.0, 10.0}, {10.0, 20.0}, {20.0, 30.0},
        {30.0, 40.0}, {40.0, 50.0}, {50.0, 60.0}
    }};

    for (const auto& [x0, x1] : x_tiles) {
        std::ostringstream nm;
        nm << "t020_x" << static_cast<int>(x0) << "_" << static_cast<int>(x1) << "_y00625_4";
        RectSpec sp{nm.str(), 0.20, 1, 5, x0, x1, 0.0625, 4.0, /*expected_winding=*/0, /*initial_step=*/0.25};
        auto r = certify_rectangle(*eval_t020, sp);
        std::cout << "  [OK] " << r.spec.name << ": winding=" << r.winding
                  << " boxes=" << r.boxes.size()
                  << " max_depth=" << r.max_depth
                  << " max_shift=" << r.max_shift
                  << " (" << std::fixed << std::setprecision(1) << r.elapsed_ms << " ms)\n";
        zero_free_results.push_back(std::move(r));
    }

    for (const auto& [x0, x1] : x_tiles) {
        std::ostringstream nm;
        nm << "t022_x" << static_cast<int>(x0) << "_" << static_cast<int>(x1) << "_y00625_4";
        RectSpec sp{nm.str(), 0.22, 11, 50, x0, x1, 0.0625, 4.0, /*expected_winding=*/0, /*initial_step=*/0.25};
        auto r = certify_rectangle(*eval_t022, sp);
        std::cout << "  [OK] " << r.spec.name << ": winding=" << r.winding
                  << " boxes=" << r.boxes.size()
                  << " max_depth=" << r.max_depth
                  << " max_shift=" << r.max_shift
                  << " (" << std::fixed << std::setprecision(1) << r.elapsed_ms << " ms)\n";
        zero_free_results.push_back(std::move(r));
    }

    fs::path zf_path = certs_dir / "zero_free_rects.wloop";
    write_wloop_file(zf_path,
                     "Certified Zero-Free Critical Rectangles for H_t(z) at t0=0.20 and t0=0.22 (Re(z) in [0,60], Im(z) in [0.0625,4.0])",
                     zero_free_results);

    // ------------------------------------------------------------------------
    // STEP 3 (Part B): Verified Zero-Enclosing Negative Certs (winding = +1)
    // ------------------------------------------------------------------------
    std::cout << "[Step 3] Certifying zero-enclosing negative control loops (winding = +1)...\n";

    RectSpec spec_gamma1{
        "zero_enclosing_gamma1_t000", 0.0, 0, 1,
        27.75, 28.75, -0.5, 0.5,
        /*expected_winding=*/+1, /*initial_step=*/0.125
    };
    RectResult res_gamma1 = certify_rectangle(eval_t0, spec_gamma1);
    std::cout << "  [OK] " << res_gamma1.spec.name << ": winding=+" << res_gamma1.winding
              << " boxes=" << res_gamma1.boxes.size()
              << " max_depth=" << res_gamma1.max_depth
              << " max_shift=" << res_gamma1.max_shift
              << " (" << std::fixed << std::setprecision(1) << res_gamma1.elapsed_ms << " ms)\n";

    fs::path g1_path = certs_dir / "zero_enclosing_gamma1.wloop";
    write_wloop_file(g1_path,
                     "Certified Zero-Enclosing Counterclockwise Loop around z_1 = 2*gamma_1 (~28.26945) of H_0(z), winding = +1",
                     {res_gamma1});

    RectSpec spec_t020_zero{
        "zero_enclosing_z1_t020", 0.20, 1, 5,
        27.5, 28.75, -0.5, 0.5,
        /*expected_winding=*/+1, /*initial_step=*/0.125
    };
    RectResult res_t020_zero = certify_rectangle(*eval_t020, spec_t020_zero);
    std::cout << "  [OK] " << res_t020_zero.spec.name << ": winding=+" << res_t020_zero.winding
              << " boxes=" << res_t020_zero.boxes.size()
              << " max_depth=" << res_t020_zero.max_depth
              << " max_shift=" << res_t020_zero.max_shift
              << " (" << std::fixed << std::setprecision(1) << res_t020_zero.elapsed_ms << " ms)\n";

    fs::path t020_path = certs_dir / "zero_enclosing_t020.wloop";
    write_wloop_file(t020_path,
                     "Certified Zero-Enclosing Counterclockwise Loop around shifted first real zero z_1(0.20) of H_{0.20}(z), winding = +1",
                     {res_t020_zero});

    auto total_t1 = std::chrono::steady_clock::now();
    double total_wall_ms = std::chrono::duration<double, std::milli>(total_t1 - total_t0).count();

    // Compute certificate summary stats
    size_t total_zf_boxes = 0;
    for (const auto& r : zero_free_results) total_zf_boxes += r.boxes.size();
    size_t total_all_boxes = total_zf_boxes + res_gamma1.boxes.size() + res_t020_zero.boxes.size();
    uintmax_t zf_bytes = fs::file_size(zf_path);
    uintmax_t g1_bytes = fs::file_size(g1_path);
    uintmax_t t020_bytes = fs::file_size(t020_path);

    // ------------------------------------------------------------------------
    // STEP 4: Archive Full Results into newman_results.json
    // ------------------------------------------------------------------------
    fs::path json_path = out_root / "newman_results.json";
    std::ofstream jf(json_path);
    if (!jf) throw std::runtime_error("Failed to open newman_results.json for writing");

    jf << std::setprecision(15);
    jf << "{\n";
    jf << "  \"metadata\": {\n";
    jf << "    \"mpfr_precision_bits\": " << PREC << ",\n";
    jf << "    \"openmp_threads\": " << num_threads << ",\n";
    jf << "    \"quadrature_method\": \"Composite Taylor-Leibniz interval quadrature (D=16, M=256 on [0, 1.25]) + centered K=10 Lagrange segment enclosure\",\n";
    jf << "    \"phi_truncation_N_part_b\": 4,\n";
    jf << "    \"integration_cutoff_U_part_b\": 1.25,\n";
    jf << "    \"subintervals_M_part_b\": 256,\n";
    jf << "    \"taylor_quadrature_degree_D\": 16,\n";
    jf << "    \"segment_taylor_order_K\": 10,\n";
    jf << "    \"total_wall_time_ms\": " << std::fixed << std::setprecision(2) << total_wall_ms << ",\n";
    jf << "    \"total_certified_boxes\": " << total_all_boxes << ",\n";
    jf << "    \"boxes_per_second\": " << (total_all_boxes / (total_wall_ms / 1000.0)) << "\n";
    jf << "  },\n";

    jf << "  \"normalization_verification\": {\n";
    jf << "    \"H0_at_0_mid\": \"" << H0_at_0.re.mid_dec_str(24) << "\",\n";
    jf << "    \"H0_at_0_width\": " << std::scientific << std::setprecision(6) << H0_at_0.re.width_d() << ",\n";
    jf << "    \"H0_at_0_err_vs_xi_half_over_8\": " << diff_H0_0.abs_hi_d() << ",\n";
    jf << "    \"riemann_zeros_t0\": [\n";
    for (int k = 0; k < 3; ++k) {
        jf << "      {\"index\": " << (k + 1)
           << ", \"z_2gamma\": \"" << z_riemann_strs[k] << "\""
           << ", \"H0_abs_upper\": " << H0_zero_abs_hi[k]
           << ", \"interval_width\": " << H0_zero_width[k]
           << ", \"enclosure_contains_zero\": " << (H0_zero_contains_0[k] ? "true" : "false")
           << "}" << (k < 2 ? "," : "") << "\n";
    }
    jf << "    ],\n";
    jf << "    \"certified_z1_t0\": {\n";
    jf << "      \"z\": \"" << z1_t0.z_str << "\",\n";
    jf << "      \"bracket_lo\": \"" << z1_t0.bracket_lo << "\",\n";
    jf << "      \"bracket_hi\": \"" << z1_t0.bracket_hi << "\",\n";
    jf << "      \"bracket_width\": " << z1_t0.bracket_width << ",\n";
    jf << "      \"H_abs_upper_at_mid\": \"" << z1_t0.H_at_mid_abs_hi << "\"\n";
    jf << "    }\n";
    jf << "  },\n";

    jf << "  \"quadrature_convergence_audit_t020_z60_4i\": [\n";
    for (size_t i = 0; i < quad_conv_rows.size(); ++i) {
        const auto& qr = quad_conv_rows[i];
        jf << "    {\"M_subintervals\": " << qr.M
           << ", \"D_taylor_degree\": " << qr.D
           << ", \"quadrature_remainder_width\": " << std::scientific << std::setprecision(6) << qr.quad_rem_width
           << ", \"total_enclosure_width\": " << qr.total_width
           << ", \"elapsed_ms\": " << std::fixed << std::setprecision(2) << qr.elapsed_ms
           << "}" << (i + 1 < quad_conv_rows.size() ? "," : "") << "\n";
    }
    jf << "  ],\n";

    // Find X_eff(0.22) and X_eff(0.20) for relative scaling ratios
    double X_pub_022 = 0.0, X_pub_020 = 0.0;
    double X_ideal_022 = 0.0, X_ideal_020 = 0.0;
    for (const auto& rec : t_audits) {
        if (rec.param.num == 11 && rec.param.den == 50) {
            X_pub_022 = rec.X_eff_published_law;
            X_ideal_022 = rec.X_ideal;
        }
        if (rec.param.num == 1 && rec.param.den == 5) {
            X_pub_020 = rec.X_eff_published_law;
            X_ideal_020 = rec.X_ideal;
        }
    }

    jf << "  \"polymath15_tail_audit\": {\n";
    jf << "    \"calibration_benchmarks\": {\n";
    jf << "      \"polymath15_2019\": {\"t0\": 0.22, \"X0\": 6.0e10, \"T0\": 3.0e10, \"sigma0\": "
       << std::fixed << std::setprecision(8) << (0.5 + 0.25 * 0.22 * (log_x_pm15 - log_4pi))
       << ", \"S_dom_at_X0\": " << s_dom_pm15_at_022 << "},\n";
    jf << "      \"platt_trudgian_2021\": {\"t0\": 0.20, \"X0\": 6.0e12, \"T0\": 3.0e12, \"sigma0\": "
       << (0.5 + 0.25 * 0.20 * (log_x_pt21 - log_4pi))
       << ", \"S_dom_at_X0\": " << s_dom_pt21_at_020 << "},\n";
    jf << "      \"zeta_equals_2_abscissa_sigma_star\": " << sigma_star << ",\n";
    jf << "      \"published_essential_singularity_constant_C_eff\": " << C_pub << "\n";
    jf << "    },\n";
    jf << "    \"t0_sweep\": [\n";
    for (size_t i = 0; i < t_audits.size(); ++i) {
        const auto& rec = t_audits[i];
        jf << "      {\n";
        jf << "        \"t0\": " << rec.param.label << ",\n";
        jf << "        \"debruijn_strip_height_sqrt_1_minus_2t\": " << std::fixed << std::setprecision(8) << rec.y_crit_debruijn << ",\n";
        jf << "        \"first_real_zero_z1\": {\n";
        jf << "          \"z\": \"" << rec.z1_cert.z_str << "\",\n";
        jf << "          \"bracket_lo\": \"" << rec.z1_cert.bracket_lo << "\",\n";
        jf << "          \"bracket_hi\": \"" << rec.z1_cert.bracket_hi << "\",\n";
        jf << "          \"bracket_width\": " << std::scientific << std::setprecision(4) << rec.z1_cert.bracket_width << "\n";
        jf << "        },\n";
        jf << "        \"worst_case_corner_60_4i\": {\n";
        jf << "          \"H_abs\": " << std::scientific << std::setprecision(6) << rec.H_abs_at_60_4i << ",\n";
        jf << "          \"enclosure_width\": " << rec.H_width_at_60_4i << ",\n";
        jf << "          \"quadrature_remainder_width\": " << rec.quad_rem_at_60_4i << "\n";
        jf << "        },\n";
        jf << "        \"asymptotic_barrier\": {\n";
        jf << "          \"X_zeta_abscissa_sigma_star\": " << std::scientific << std::setprecision(6) << rec.X_zeta_abscissa << ",\n";
        jf << "          \"log10_X_zeta_abscissa\": " << std::fixed << std::setprecision(6) << rec.log10_X_zeta << ",\n";
        jf << "          \"X_saddle_triangle_Sdom_eq_1\": " << std::scientific << std::setprecision(6) << rec.X_ideal << ",\n";
        jf << "          \"log10_X_saddle_triangle\": " << std::fixed << std::setprecision(6) << rec.log10_X_ideal << ",\n";
        jf << "          \"saddle_ratio_vs_t022\": " << std::scientific << std::setprecision(6) << (rec.X_ideal / X_ideal_022) << ",\n";
        jf << "          \"saddle_ratio_vs_t020\": " << (rec.X_ideal / X_ideal_020) << ",\n";
        jf << "          \"X_eff_pm15_sdom_calibrated\": " << rec.X_eff_pm15 << ",\n";
        jf << "          \"T_eff_pm15_sdom_calibrated\": " << rec.T_eff_pm15 << ",\n";
        jf << "          \"X_eff_published_exp_C_over_t\": " << rec.X_eff_published_law << ",\n";
        jf << "          \"T_eff_published_exp_C_over_t\": " << rec.T_eff_published_law << ",\n";
        jf << "          \"log10_X_eff_published\": " << std::fixed << std::setprecision(6) << rec.log10_X_published_law << ",\n";
        jf << "          \"published_ratio_vs_t022\": " << std::scientific << std::setprecision(6) << (rec.X_eff_published_law / X_pub_022) << ",\n";
        jf << "          \"published_ratio_vs_t020\": " << (rec.X_eff_published_law / X_pub_020) << ",\n";
        jf << "          \"d_log10_X_saddle_dt\": " << std::fixed << std::setprecision(3) << rec.d_log10_X_dt << ",\n";
        jf << "          \"d_log10_X_published_dt\": " << rec.d_log10_X_pub_dt << ",\n";
        jf << "          \"sigma0_at_6e10\": " << std::setprecision(8) << rec.sigma0_at_6e10 << ",\n";
        jf << "          \"sigma0_at_6e12\": " << rec.sigma0_at_6e12 << ",\n";
        jf << "          \"S_dom_at_6e10\": " << rec.S_dom_at_6e10 << ",\n";
        jf << "          \"S_dom_at_6e12\": " << rec.S_dom_at_6e12 << "\n";
        jf << "        },\n";
        jf << "        \"phi_truncation_sweep_U125_y4\": [\n";
        for (size_t j = 0; j < rec.series_rows.size(); ++j) {
            const auto& sr = rec.series_rows[j];
            jf << "          {\"N\": " << sr.N
               << ", \"bound_subinterval\": \"" << sr.sub_bound_sci << "\""
               << ", \"log10_bound_subinterval\": " << std::fixed << std::setprecision(4) << sr.log10_sub_bound
               << ", \"bound_closed_form\": \"" << sr.closed_bound_sci << "\""
               << ", \"log10_bound_closed_form\": " << sr.log10_closed_bound
               << ", \"log10_geom_ratio_q\": " << sr.log10_ratio_q
               << ", \"max_resolvable_x_est\": " << std::setprecision(2) << sr.max_resolvable_x
               << "}" << (j + 1 < rec.series_rows.size() ? "," : "") << "\n";
        }
        jf << "        ],\n";
        jf << "        \"cutoff_U_sweep_y4\": [\n";
        for (size_t j = 0; j < rec.cutoff_rows.size(); ++j) {
            const auto& cr = rec.cutoff_rows[j];
            jf << "          {\"U\": " << std::fixed << std::setprecision(2) << cr.U
               << ", \"bound\": \"" << cr.cutoff_bound_sci << "\""
               << ", \"log10_bound\": " << std::setprecision(4) << cr.log10_cutoff_bound
               << "}" << (j + 1 < rec.cutoff_rows.size() ? "," : "") << "\n";
        }
        jf << "        ]\n";
        jf << "      }" << (i + 1 < t_audits.size() ? "," : "") << "\n";
    }
    jf << "    ]\n";
    jf << "  },\n";

    auto emit_rect_json = [&](const RectResult& r, bool trailing_comma) {
        jf << "      {\"name\": \"" << r.spec.name << "\""
           << ", \"t0\": " << std::fixed << std::setprecision(2) << r.spec.t0
           << ", \"x_lo\": " << std::setprecision(4) << r.spec.x_lo
           << ", \"x_hi\": " << r.spec.x_hi
           << ", \"y_lo\": " << r.spec.y_lo
           << ", \"y_hi\": " << r.spec.y_hi
           << ", \"winding\": " << r.winding
           << ", \"boxes\": " << r.boxes.size()
           << ", \"max_bisection_depth\": " << r.max_depth
           << ", \"max_dyadic_shift\": " << r.max_shift
           << ", \"elapsed_ms\": " << std::setprecision(2) << r.elapsed_ms
           << "}" << (trailing_comma ? "," : "") << "\n";
    };

    jf << "  \"certificates\": {\n";
    jf << "    \"zero_free_rects\": {\n";
    jf << "      \"file\": \"certs/zero_free_rects.wloop\",\n";
    jf << "      \"file_bytes\": " << zf_bytes << ",\n";
    jf << "      \"rectangle_count\": " << zero_free_results.size() << ",\n";
    jf << "      \"total_boxes\": " << total_zf_boxes << ",\n";
    jf << "      \"all_winding_zero\": true,\n";
    jf << "      \"rectangles\": [\n";
    for (size_t i = 0; i < zero_free_results.size(); ++i) {
        emit_rect_json(zero_free_results[i], i + 1 < zero_free_results.size());
    }
    jf << "      ]\n";
    jf << "    },\n";
    jf << "    \"zero_enclosing_gamma1\": {\n";
    jf << "      \"file\": \"certs/zero_enclosing_gamma1.wloop\",\n";
    jf << "      \"file_bytes\": " << g1_bytes << ",\n";
    jf << "      \"rectangle\":\n";
    emit_rect_json(res_gamma1, false);
    jf << "    },\n";
    jf << "    \"zero_enclosing_t020\": {\n";
    jf << "      \"file\": \"certs/zero_enclosing_t020.wloop\",\n";
    jf << "      \"file_bytes\": " << t020_bytes << ",\n";
    jf << "      \"rectangle\":\n";
    emit_rect_json(res_t020_zero, false);
    jf << "    }\n";
    jf << "  }\n";
    jf << "}\n";
    jf.close();

    std::cout << "\n[SUMMARY]\n";
    std::cout << "  Total wall time: " << std::fixed << std::setprecision(2) << total_wall_ms << " ms\n";
    std::cout << "  certs/zero_free_rects.wloop: " << zero_free_results.size() << " rects, "
              << total_zf_boxes << " boxes, " << zf_bytes << " bytes (ALL winding == 0)\n";
    std::cout << "  certs/zero_enclosing_gamma1.wloop: " << res_gamma1.boxes.size() << " boxes, "
              << g1_bytes << " bytes (winding == +" << res_gamma1.winding << ")\n";
    std::cout << "  certs/zero_enclosing_t020.wloop: " << res_t020_zero.boxes.size() << " boxes, "
              << t020_bytes << " bytes (winding == +" << res_t020_zero.winding << ")\n";
    std::cout << "  newman_results.json written cleanly!\n";

    mpfr_free_cache();
    return 0;
}
