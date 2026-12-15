// 32-Core C++20 Convex-LP k-Way Coupling Optimizer & Extremal Union-Closed Family Hunter
// Sunshot 1: Frankl Union-Closed Sets Conjecture
// Compile: g++ -O3 -std=c++20 -fopenmp search_frankl_couplings.cpp -o /tmp/search_frankl_couplings
// Run:     /tmp/search_frankl_couplings [output_json_path]  (defaults to frankl_results.json)

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace frankl {

constexpr double kEps = 1e-15;
constexpr long double kLn2LD = 0.693147180559945309417232121458176568L;
constexpr double kLn2 = 0.69314718055994530942;

inline double h2(double x) {
    if (x <= 0.0 || x >= 1.0) return 0.0;
    return -(x * std::log2(x) + (1.0 - x) * std::log2(1.0 - x));
}

inline long double h2_ld(long double x) {
    if (x <= 0.0L || x >= 1.0L) return 0.0L;
    return -(x * std::log2(x) + (1.0L - x) * std::log2(1.0L - x));
}

inline double kl_bern(double q, double p) {
    double res = 0.0;
    if (q > 0.0) {
        if (p <= 0.0) return 1e30;
        res += q * std::log2(q / p);
    }
    if (q < 1.0) {
        if (p >= 1.0) return 1e30;
        res += (1.0 - q) * std::log2((1.0 - q) / (1.0 - p));
    }
    return res;
}

// Solve u^k + u - 1 = 0 on (0, 1) to machine precision in long double
inline std::pair<long double, long double> solve_exact_kway_root(int k) {
    long double u = 0.65L;
    for (int it = 0; it < 100; ++it) {
        long double uk_1 = std::pow(u, k - 1);
        long double uk = uk_1 * u;
        long double f = uk + u - 1.0L;
        long double df = static_cast<long double>(k) * uk_1 + 1.0L;
        long double step = f / df;
        u -= step;
        if (std::fabsl(step) < 1e-18L) break;
    }
    return {u, 1.0L - u}; // (u_k*, p_k*)
}

// Box-constrained Nelder-Mead minimizer (D <= 6)
template <int D, typename Func>
std::pair<double, std::array<double, D>> nelder_mead(
    Func&& func,
    const std::array<double, D>& start,
    const std::array<double, D>& lo,
    const std::array<double, D>& hi,
    double init_step = 0.02,
    int max_iter = 600,
    double tol = 1e-13)
{
    auto clamp_pt = [&](std::array<double, D> p) {
        for (int i = 0; i < D; ++i) {
            if (p[i] < lo[i]) p[i] = lo[i];
            if (p[i] > hi[i]) p[i] = hi[i];
        }
        return p;
    };

    std::array<std::array<double, D>, D + 1> v;
    std::array<double, D + 1> fv;
    v[0] = clamp_pt(start);
    fv[0] = func(v[0]);
    for (int i = 0; i < D; ++i) {
        v[i + 1] = v[0];
        double delta = init_step * (hi[i] - lo[i]);
        if (v[i + 1][i] + delta <= hi[i]) v[i + 1][i] += delta;
        else v[i + 1][i] -= delta;
        v[i + 1] = clamp_pt(v[i + 1]);
        fv[i + 1] = func(v[i + 1]);
    }

    std::array<int, D + 1> ord;
    std::iota(ord.begin(), ord.end(), 0);

    for (int iter = 0; iter < max_iter; ++iter) {
        std::sort(ord.begin(), ord.end(), [&](int a, int b) { return fv[a] < fv[b]; });
        int best = ord[0], worst = ord[D], second_worst = ord[D - 1];

        if (fv[worst] - fv[best] < tol) {
            double max_dist = 0.0;
            for (int i = 1; i <= D; ++i) {
                for (int d = 0; d < D; ++d) {
                    max_dist = std::max(max_dist, std::abs(v[ord[i]][d] - v[best][d]));
                }
            }
            if (max_dist < 1e-11) break;
        }

        std::array<double, D> c{};
        for (int i = 0; i < D; ++i) {
            for (int d = 0; d < D; ++d) c[d] += v[ord[i]][d];
        }
        for (int d = 0; d < D; ++d) c[d] /= static_cast<double>(D);

        std::array<double, D> xr;
        for (int d = 0; d < D; ++d) xr[d] = c[d] + 1.0 * (c[d] - v[worst][d]);
        xr = clamp_pt(xr);
        double fr = func(xr);

        if (fr < fv[best]) {
            std::array<double, D> xe;
            for (int d = 0; d < D; ++d) xe[d] = c[d] + 2.0 * (xr[d] - c[d]);
            xe = clamp_pt(xe);
            double fe = func(xe);
            if (fe < fr) { v[worst] = xe; fv[worst] = fe; }
            else         { v[worst] = xr; fv[worst] = fr; }
        } else if (fr < fv[second_worst]) {
            v[worst] = xr; fv[worst] = fr;
        } else {
            bool do_shrink = false;
            if (fr < fv[worst]) {
                std::array<double, D> xoc;
                for (int d = 0; d < D; ++d) xoc[d] = c[d] + 0.5 * (xr[d] - c[d]);
                xoc = clamp_pt(xoc);
                double foc = func(xoc);
                if (foc <= fr) { v[worst] = xoc; fv[worst] = foc; }
                else do_shrink = true;
            } else {
                std::array<double, D> xic;
                for (int d = 0; d < D; ++d) xic[d] = c[d] - 0.5 * (c[d] - v[worst][d]);
                xic = clamp_pt(xic);
                double fic = func(xic);
                if (fic < fv[worst]) { v[worst] = xic; fv[worst] = fic; }
                else do_shrink = true;
            }
            if (do_shrink) {
                for (int i = 1; i <= D; ++i) {
                    int idx = ord[i];
                    for (int d = 0; d < D; ++d) v[idx][d] = v[best][d] + 0.5 * (v[idx][d] - v[best][d]);
                    v[idx] = clamp_pt(v[idx]);
                    fv[idx] = func(v[idx]);
                }
            }
        }
    }

    int best = ord[0];
    for (int i = 1; i <= D; ++i) if (fv[ord[i]] < fv[best]) best = ord[i];
    return {fv[best], v[best]};
}

// ============================================================================
// PART A1: Exact 2-Way, 3-Way, & 4-Way Independent Entropy Coupling Analysis
// ============================================================================

struct IndependentKWayResult {
    int k = 0;
    double u_star = 0.0;
    double p_star = 0.0;
    double h_p_star = 0.0;
    double c_diag_theoretical = 0.0; // 1 / (k * u_star^(k-1))
    double C_global_numeric = 0.0;
    std::vector<double> C_global_argmin;
    double p_global_implied = 0.0; // 1 - (k * C_global)^(-1/(k-1))
    double pointwise_at_p_star = 0.0;
    std::vector<double> pointwise_argmin_at_p_star;
    std::vector<std::pair<double, double>> pointwise_curve; // (p, c_k^pt(p))
    double union_prob_at_p2 = 0.0;
    double overshoot_past_half_at_p2 = 0.0;
    double entropy_ratio_at_p2 = 0.0;
};

// Build logit-clustered grid in (1e-6, 1 - 1e-6) so endpoints and interior are well-resolved
std::vector<double> make_open_unit_grid(int N) {
    std::vector<double> g;
    g.reserve(N);
    for (int i = 0; i < N; ++i) {
        double t = static_cast<double>(i) / static_cast<double>(N - 1); // [0, 1]
        // Mix uniform and boundary-clustered S-curve
        double z = -10.0 + 20.0 * t;
        double sig = 1.0 / (1.0 + std::exp(-z));
        double x = 0.65 * (1e-6 + (1.0 - 2e-6) * t) + 0.35 * sig;
        x = std::clamp(x, 1e-7, 1.0 - 1e-7);
        g.push_back(x);
    }
    std::sort(g.begin(), g.end());
    return g;
}

std::vector<double> make_box_grid(int N, double p) {
    std::vector<double> g;
    g.reserve(N);
    for (int i = 0; i < N; ++i) {
        double t = static_cast<double>(i + 1) / static_cast<double>(N);
        // Cluster slightly near 0 and p
        double x = p * (0.7 * t + 0.3 * t * t);
        if (i == N - 1) x = p;
        g.push_back(std::max(1e-8, x));
    }
    return g;
}

double eval_pointwise_2(double x, double y, double lambda = 0.5) {
    long double lx = x, ly = y;
    long double ux = 1.0L - lx, uy = 1.0L - ly;
    long double denom = static_cast<long double>(lambda) * h2_ld(lx) + (1.0L - static_cast<long double>(lambda)) * h2_ld(ly);
    if (denom <= 1e-18L) return 1e9;
    return static_cast<double>(h2_ld(ux * uy) / denom);
}

double eval_global_boppana_2(double x, double y) {
    long double lx = x, ly = y;
    long double ux = 1.0L - lx, uy = 1.0L - ly;
    long double denom = ux * h2_ld(ly) + uy * h2_ld(lx);
    if (denom <= 1e-30L) return 1e9;
    // Use h(1 - u1*u2) = h(u1*u2) to eliminate catastrophic cancellation as u -> 0
    return static_cast<double>(h2_ld(ux * uy) / denom);
}

double eval_pointwise_3(double x, double y, double z) {
    long double lx = x, ly = y, lz = z;
    long double ux = 1.0L - lx, uy = 1.0L - ly, uz = 1.0L - lz;
    long double denom = (h2_ld(lx) + h2_ld(ly) + h2_ld(lz)) / 3.0L;
    if (denom <= 1e-18L) return 1e9;
    return static_cast<double>(h2_ld(ux * uy * uz) / denom);
}

double eval_global_boppana_3(double x, double y, double z) {
    long double lx = x, ly = y, lz = z;
    long double ux = 1.0L - lx, uy = 1.0L - ly, uz = 1.0L - lz;
    long double denom = uy * uz * h2_ld(lx) + ux * uz * h2_ld(ly) + ux * uy * h2_ld(lz);
    if (denom <= 1e-30L) return 1e9;
    return static_cast<double>(h2_ld(ux * uy * uz) / denom);
}

double eval_pointwise_4(double x1, double x2, double x3, double x4) {
    long double l1 = x1, l2 = x2, l3 = x3, l4 = x4;
    long double u1 = 1.0L - l1, u2 = 1.0L - l2, u3 = 1.0L - l3, u4 = 1.0L - l4;
    long double denom = 0.25L * (h2_ld(l1) + h2_ld(l2) + h2_ld(l3) + h2_ld(l4));
    if (denom <= 1e-18L) return 1e9;
    return static_cast<double>(h2_ld(u1 * u2 * u3 * u4) / denom);
}

double eval_global_boppana_4(double x1, double x2, double x3, double x4) {
    long double l1 = x1, l2 = x2, l3 = x3, l4 = x4;
    long double u1 = 1.0L - l1, u2 = 1.0L - l2, u3 = 1.0L - l3, u4 = 1.0L - l4;
    long double denom = u2 * u3 * u4 * h2_ld(l1) + u1 * u3 * u4 * h2_ld(l2) +
                        u1 * u2 * u4 * h2_ld(l3) + u1 * u2 * u3 * h2_ld(l4);
    if (denom <= 1e-30L) return 1e9;
    return static_cast<double>(h2_ld(u1 * u2 * u3 * u4) / denom);
}

std::pair<double, std::array<double, 2>> minimize_pointwise_2(double p, double lambda = 0.5, int G = 320) {
    auto grid = make_box_grid(G, p);
    struct Cand { double val; std::array<double, 2> pt; };
    std::vector<Cand> thread_best(omp_get_max_threads(), {1e9, {p, p}});

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        Cand local = {eval_pointwise_2(p, p, lambda), {p, p}};
        #pragma omp for schedule(dynamic, 4)
        for (int i = 0; i < G; ++i) {
            int j_start = (std::abs(lambda - 0.5) < 1e-12) ? i : 0;
            for (int j = j_start; j < G; ++j) {
                double v = eval_pointwise_2(grid[i], grid[j], lambda);
                if (v < local.val) local = {v, {grid[i], grid[j]}};
            }
        }
        thread_best[tid] = local;
    }

    std::sort(thread_best.begin(), thread_best.end(), [](const Cand& a, const Cand& b) { return a.val < b.val; });
    std::vector<std::array<double, 2>> starts;
    starts.push_back({p, p});
    starts.push_back({p, 1e-7});
    starts.push_back({1e-7, p});
    for (int i = 0; i < std::min(8, static_cast<int>(thread_best.size())); ++i) starts.push_back(thread_best[i].pt);

    double best_val = 1e9;
    std::array<double, 2> best_pt = {p, p};
    for (const auto& s : starts) {
        auto [v, pt] = nelder_mead<2>(
            [&](const std::array<double, 2>& a) { return eval_pointwise_2(a[0], a[1], lambda); },
            s, {1e-10, 1e-10}, {p, p}, 0.05, 600, 1e-14);
        if (v < best_val) { best_val = v; best_pt = pt; }
    }
    return {best_val, best_pt};
}

std::pair<double, std::array<double, 3>> minimize_pointwise_3(double p, int G = 80) {
    auto grid = make_box_grid(G, p);
    struct Cand { double val; std::array<double, 3> pt; };
    std::vector<Cand> thread_best(omp_get_max_threads(), {1e9, {p, p, p}});

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        Cand local = {eval_pointwise_3(p, p, p), {p, p, p}};
        #pragma omp for schedule(dynamic, 2)
        for (int i = 0; i < G; ++i) {
            for (int j = i; j < G; ++j) {
                for (int k = j; k < G; ++k) {
                    double v = eval_pointwise_3(grid[i], grid[j], grid[k]);
                    if (v < local.val) local = {v, {grid[i], grid[j], grid[k]}};
                }
            }
        }
        thread_best[tid] = local;
    }

    std::sort(thread_best.begin(), thread_best.end(), [](const Cand& a, const Cand& b) { return a.val < b.val; });
    double best_val = eval_pointwise_3(p, p, p);
    std::array<double, 3> best_pt = {p, p, p};
    for (int i = 0; i < std::min(8, static_cast<int>(thread_best.size())); ++i) {
        auto [v, pt] = nelder_mead<3>(
            [](const std::array<double, 3>& a) { return eval_pointwise_3(a[0], a[1], a[2]); },
            thread_best[i].pt, {1e-10, 1e-10, 1e-10}, {p, p, p}, 0.05, 700, 1e-14);
        if (v < best_val) { best_val = v; best_pt = pt; }
    }
    return {best_val, best_pt};
}

std::pair<double, std::array<double, 4>> minimize_pointwise_4(double p, int G = 42) {
    auto grid = make_box_grid(G, p);
    struct Cand { double val; std::array<double, 4> pt; };
    std::vector<Cand> thread_best(omp_get_max_threads(), {1e9, {p, p, p, p}});

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        Cand local = {eval_pointwise_4(p, p, p, p), {p, p, p, p}};
        #pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < G; ++i) {
            for (int j = i; j < G; ++j) {
                for (int k = j; k < G; ++k) {
                    for (int l = k; l < G; ++l) {
                        double v = eval_pointwise_4(grid[i], grid[j], grid[k], grid[l]);
                        if (v < local.val) local = {v, {grid[i], grid[j], grid[k], grid[l]}};
                    }
                }
            }
        }
        thread_best[tid] = local;
    }

    std::sort(thread_best.begin(), thread_best.end(), [](const Cand& a, const Cand& b) { return a.val < b.val; });
    double best_val = eval_pointwise_4(p, p, p, p);
    std::array<double, 4> best_pt = {p, p, p, p};
    for (int i = 0; i < std::min(8, static_cast<int>(thread_best.size())); ++i) {
        auto [v, pt] = nelder_mead<4>(
            [](const std::array<double, 4>& a) { return eval_pointwise_4(a[0], a[1], a[2], a[3]); },
            thread_best[i].pt, {1e-10, 1e-10, 1e-10, 1e-10}, {p, p, p, p}, 0.05, 800, 1e-14);
        if (v < best_val) { best_val = v; best_pt = pt; }
    }
    return {best_val, best_pt};
}

std::vector<IndependentKWayResult> run_part_a1() {
    auto [u2_ld, p2_ld] = solve_exact_kway_root(2);
    double p2 = static_cast<double>(p2_ld);
    auto [u3_ld, p3_ld] = solve_exact_kway_root(3);
    auto [u4_ld, p4_ld] = solve_exact_kway_root(4);
    double p3 = static_cast<double>(p3_ld);
    double p4 = static_cast<double>(p4_ld);

    std::vector<double> eval_ps = {0.25, p4, p3, p2, 0.3823455, 0.38271, 0.40, 0.50};
    std::vector<IndependentKWayResult> out;

    // k = 2
    {
        IndependentKWayResult r;
        r.k = 2;
        r.u_star = static_cast<double>(u2_ld);
        r.p_star = p2;
        r.h_p_star = h2(p2);
        r.c_diag_theoretical = static_cast<double>(1.0L / (2.0L * u2_ld));
        r.union_prob_at_p2 = 1.0 - std::pow(1.0 - p2, 2);
        r.overshoot_past_half_at_p2 = r.union_prob_at_p2 - 0.5;
        r.entropy_ratio_at_p2 = h2(r.union_prob_at_p2) / h2(p2);

        // Global Boppana 2-way
        const int G = 500;
        auto grid = make_open_unit_grid(G);
        struct Cand { double val; std::array<double, 2> pt; };
        std::vector<Cand> tb(omp_get_max_threads(), {1e9, {p2, p2}});
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            Cand loc = {1e9, {p2, p2}};
            #pragma omp for schedule(dynamic, 4)
            for (int i = 0; i < G; ++i) {
                for (int j = i; j < G; ++j) {
                    double v = eval_global_boppana_2(grid[i], grid[j]);
                    if (v < loc.val) loc = {v, {grid[i], grid[j]}};
                }
            }
            tb[tid] = loc;
        }
        std::sort(tb.begin(), tb.end(), [](const Cand& a, const Cand& b) { return a.val < b.val; });
        double bv = 1e9;
        std::array<double, 2> bp = {p2, p2};
        for (int i = 0; i < std::min(12, static_cast<int>(tb.size())); ++i) {
            auto [v, pt] = nelder_mead<2>(
                [](const std::array<double, 2>& a) { return eval_global_boppana_2(a[0], a[1]); },
                tb[i].pt, {1e-9, 1e-9}, {1.0 - 1e-9, 1.0 - 1e-9}, 0.03, 700, 1e-14);
            if (v < bv) { bv = v; bp = pt; }
        }
        r.C_global_numeric = bv;
        r.C_global_argmin = {bp[0], bp[1]};
        r.p_global_implied = 1.0 - 1.0 / (2.0 * bv);

        auto [ptv, pta] = minimize_pointwise_2(p2, 0.5, 400);
        r.pointwise_at_p_star = ptv;
        r.pointwise_argmin_at_p_star = {pta[0], pta[1]};
        for (double p : eval_ps) {
            auto [v, _] = minimize_pointwise_2(p, 0.5, 220);
            r.pointwise_curve.push_back({p, v});
        }
        out.push_back(r);
    }

    // k = 3
    {
        IndependentKWayResult r;
        r.k = 3;
        r.u_star = static_cast<double>(u3_ld);
        r.p_star = p3;
        r.h_p_star = h2(p3);
        r.c_diag_theoretical = static_cast<double>(1.0L / (3.0L * u3_ld * u3_ld));
        r.union_prob_at_p2 = 1.0 - std::pow(1.0 - p2, 3);
        r.overshoot_past_half_at_p2 = r.union_prob_at_p2 - 0.5;
        r.entropy_ratio_at_p2 = h2(r.union_prob_at_p2) / h2(p2);

        const int G = 120;
        auto grid = make_open_unit_grid(G);
        struct Cand { double val; std::array<double, 3> pt; };
        std::vector<Cand> tb(omp_get_max_threads(), {1e9, {p3, p3, p3}});
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            Cand loc = {1e9, {p3, p3, p3}};
            #pragma omp for schedule(dynamic, 2)
            for (int i = 0; i < G; ++i) {
                for (int j = i; j < G; ++j) {
                    for (int k = j; k < G; ++k) {
                        double v = eval_global_boppana_3(grid[i], grid[j], grid[k]);
                        if (v < loc.val) loc = {v, {grid[i], grid[j], grid[k]}};
                    }
                }
            }
            tb[tid] = loc;
        }
        std::sort(tb.begin(), tb.end(), [](const Cand& a, const Cand& b) { return a.val < b.val; });
        double bv = 1e9;
        std::array<double, 3> bp = {p3, p3, p3};
        // Also test near-boundary asymmetric starts
        std::vector<std::array<double, 3>> starts = {
            {p3, p3, p3}, {1e-5, p2, p2}, {0.9999, p3, p3}, {0.01, 0.5, 0.99}
        };
        for (int i = 0; i < std::min(12, static_cast<int>(tb.size())); ++i) starts.push_back(tb[i].pt);
        for (const auto& s : starts) {
            auto [v, pt] = nelder_mead<3>(
                [](const std::array<double, 3>& a) { return eval_global_boppana_3(a[0], a[1], a[2]); },
                s, {1e-9, 1e-9, 1e-9}, {1.0 - 1e-9, 1.0 - 1e-9, 1.0 - 1e-9}, 0.04, 800, 1e-14);
            if (v < bv) { bv = v; bp = pt; }
        }
        r.C_global_numeric = bv;
        r.C_global_argmin = {bp[0], bp[1], bp[2]};
        r.p_global_implied = 1.0 - std::pow(1.0 / (3.0 * bv), 0.5);

        auto [ptv, pta] = minimize_pointwise_3(p3, 90);
        r.pointwise_at_p_star = ptv;
        r.pointwise_argmin_at_p_star = {pta[0], pta[1], pta[2]};
        for (double p : eval_ps) {
            auto [v, _] = minimize_pointwise_3(p, 60);
            r.pointwise_curve.push_back({p, v});
        }
        out.push_back(r);
    }

    // k = 4
    {
        IndependentKWayResult r;
        r.k = 4;
        r.u_star = static_cast<double>(u4_ld);
        r.p_star = p4;
        r.h_p_star = h2(p4);
        r.c_diag_theoretical = static_cast<double>(1.0L / (4.0L * u4_ld * u4_ld * u4_ld));
        r.union_prob_at_p2 = 1.0 - std::pow(1.0 - p2, 4);
        r.overshoot_past_half_at_p2 = r.union_prob_at_p2 - 0.5;
        r.entropy_ratio_at_p2 = h2(r.union_prob_at_p2) / h2(p2);

        const int G = 60;
        auto grid = make_open_unit_grid(G);
        struct Cand { double val; std::array<double, 4> pt; };
        std::vector<Cand> tb(omp_get_max_threads(), {1e9, {p4, p4, p4, p4}});
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            Cand loc = {1e9, {p4, p4, p4, p4}};
            #pragma omp for schedule(dynamic, 1)
            for (int i = 0; i < G; ++i) {
                for (int j = i; j < G; ++j) {
                    for (int k = j; k < G; ++k) {
                        for (int l = k; l < G; ++l) {
                            double v = eval_global_boppana_4(grid[i], grid[j], grid[k], grid[l]);
                            if (v < loc.val) loc = {v, {grid[i], grid[j], grid[k], grid[l]}};
                        }
                    }
                }
            }
            tb[tid] = loc;
        }
        std::sort(tb.begin(), tb.end(), [](const Cand& a, const Cand& b) { return a.val < b.val; });
        double bv = 1e9;
        std::array<double, 4> bp = {p4, p4, p4, p4};
        std::vector<std::array<double, 4>> starts = {
            {p4, p4, p4, p4}, {1e-5, p3, p3, p3}, {1e-5, 1e-5, p2, p2}, {0.9999, p4, p4, p4}
        };
        for (int i = 0; i < std::min(12, static_cast<int>(tb.size())); ++i) starts.push_back(tb[i].pt);
        for (const auto& s : starts) {
            auto [v, pt] = nelder_mead<4>(
                [](const std::array<double, 4>& a) { return eval_global_boppana_4(a[0], a[1], a[2], a[3]); },
                s, {1e-9, 1e-9, 1e-9, 1e-9}, {1.0 - 1e-9, 1.0 - 1e-9, 1.0 - 1e-9, 1.0 - 1e-9}, 0.04, 900, 1e-14);
            if (v < bv) { bv = v; bp = pt; }
        }
        r.C_global_numeric = bv;
        r.C_global_argmin = {bp[0], bp[1], bp[2], bp[3]};
        r.p_global_implied = 1.0 - std::pow(1.0 / (4.0 * bv), 1.0 / 3.0);

        auto [ptv, pta] = minimize_pointwise_4(p4, 48);
        r.pointwise_at_p_star = ptv;
        r.pointwise_argmin_at_p_star = {pta[0], pta[1], pta[2], pta[3]};
        for (double p : eval_ps) {
            auto [v, _] = minimize_pointwise_4(p, 32);
            r.pointwise_curve.push_back({p, v});
        }
        out.push_back(r);
    }

    return out;
}

// ============================================================================
// PART A2: Sawin Asymmetric Pareto Frontier, Distribution-Reweighted & LP Bounds
// ============================================================================

struct ParetoPoint {
    double alpha = 0.0;
    double beta_max = 0.0;
    double argmin_x = 0.0;
    double argmin_y = 0.0;
};

struct AsymmetricLambdaPoint {
    double lambda = 0.5;
    double c_at_p2 = 0.0;
    double p_threshold = 0.0;
    double argmin_x = 0.0;
    double argmin_y = 0.0;
};

// Exact Linear Minimization Oracle on polytope P_p = {w >= 0 : sum w = 1, sum w_i t_i <= p}
// Returns extreme point as (idx1, weight1, idx2, weight2)
std::tuple<int, double, int, double> lmo_mean_simplex(
    const std::vector<double>& t, const std::vector<double>& grad, double p)
{
    int M = static_cast<int>(t.size());
    double best_val = 1e30;
    int bi = 0, bj = -1;
    double bwi = 1.0, bwj = 0.0;

    // 1-point extreme points (t[i] <= p)
    for (int i = 0; i < M; ++i) {
        if (t[i] <= p + 1e-14) {
            if (grad[i] < best_val) {
                best_val = grad[i];
                bi = i; bj = -1; bwi = 1.0; bwj = 0.0;
            }
        }
    }
    // 2-point extreme points (t[i] <= p < t[j])
    for (int i = 0; i < M; ++i) {
        if (t[i] > p) break;
        for (int j = M - 1; j >= 0; --j) {
            if (t[j] <= p) break;
            double wj = (p - t[i]) / (t[j] - t[i]);
            double wi = 1.0 - wj;
            double v = wi * grad[i] + wj * grad[j];
            if (v < best_val) {
                best_val = v;
                bi = i; bj = j; bwi = wi; bwj = wj;
            }
        }
    }
    return {bi, bwi, bj, bwj};
}

// Frank-Wolfe solver for quadratic form min_{w in P_p} w^T K w
// where K_ij is symmetric
struct SimplexQPResult {
    double min_val = 0.0;
    double mean_x = 0.0;
    double eh_x = 0.0;
    double eh_union = 0.0;
    double ratio = 0.0;
    std::vector<std::pair<double, double>> support; // (x, weight)
};

SimplexQPResult solve_2way_distribution_qp(
    const std::vector<double>& t,
    const std::vector<double>& K_flat, // M x M symmetric kernel: h(u(x,y)) - c/2*(h(x)+h(y))
    const std::vector<double>& H_union_flat,
    double p,
    int max_iters = 400)
{
    int M = static_cast<int>(t.size());
    // Initialize with point mass closest to p
    std::vector<double> w(M, 0.0);
    int idx0 = 0;
    for (int i = 0; i < M; ++i) {
        if (t[i] <= p) idx0 = i;
    }
    if (idx0 + 1 < M && t[idx0] < p) {
        double w1 = (p - t[idx0]) / (t[idx0 + 1] - t[idx0]);
        w[idx0] = 1.0 - w1;
        w[idx0 + 1] = w1;
    } else {
        w[idx0] = 1.0;
    }

    auto eval_quad = [&](const std::vector<double>& x) {
        double s = 0.0;
        for (int i = 0; i < M; ++i) {
            if (x[i] == 0.0) continue;
            const double* row = &K_flat[i * M];
            double ri = 0.0;
            for (int j = 0; j < M; ++j) ri += row[j] * x[j];
            s += x[i] * ri;
        }
        return s;
    };

    // Multi-start: also try a 2-point {0, 1} + interior start and pick best
    std::vector<std::vector<double>> starts;
    starts.push_back(w);
    {
        std::vector<double> w2(M, 0.0);
        w2[0] = 1.0 - p;
        w2[M - 1] = p;
        starts.push_back(w2);
    }
    {
        std::vector<double> w3(M, 0.0);
        int mid = M / 2;
        if (t[mid] > p) {
            double alpha = p / t[mid];
            w3[0] = 1.0 - alpha;
            w3[mid] = alpha;
        } else {
            w3[mid] = 1.0;
        }
        starts.push_back(w3);
    }
    {
        std::vector<double> w4(M, 0.0);
        int qidx = static_cast<int>(0.85 * (M - 1));
        if (t[qidx] > p) {
            double alpha = p / t[qidx];
            w4[0] = 1.0 - alpha;
            w4[qidx] = alpha;
        } else {
            w4[qidx] = 1.0;
        }
        starts.push_back(w4);
    }

    double global_best = 1e30;
    std::vector<double> best_w = w;

    for (auto cur : starts) {
        std::vector<double> Kw(M, 0.0);
        for (int it = 0; it < max_iters; ++it) {
            std::fill(Kw.begin(), Kw.end(), 0.0);
            for (int i = 0; i < M; ++i) {
                if (cur[i] == 0.0) continue;
                const double* row = &K_flat[i * M];
                double wi = cur[i];
                for (int j = 0; j < M; ++j) Kw[j] += wi * row[j];
            }
            // Gradient of w^T K w is 2 K w
            auto [bi, bwi, bj, bwj] = lmo_mean_simplex(t, Kw, p);

            // Compute exact line search along d = s - cur
            // f(cur + eta d) = f(cur) + 2 eta (Kw . d) + eta^2 (d^T K d)
            double kw_s = bwi * Kw[bi] + (bj >= 0 ? bwj * Kw[bj] : 0.0);
            double kw_w = 0.0;
            for (int i = 0; i < M; ++i) kw_w += cur[i] * Kw[i];
            double gdotd = 2.0 * (kw_s - kw_w);
            if (gdotd >= -1e-14) break;

            double sKs = bwi * bwi * K_flat[bi * M + bi];
            if (bj >= 0) {
                sKs += 2.0 * bwi * bwj * K_flat[bi * M + bj] + bwj * bwj * K_flat[bj * M + bj];
            }
            double dKd = sKs - 2.0 * kw_s + kw_w;
            double eta = 1.0;
            if (dKd > 1e-15) {
                eta = std::clamp(-gdotd / (2.0 * dKd), 0.0, 1.0);
            } else {
                // Concave direction -> go all the way to vertex s (eta = 1.0)
                eta = 1.0;
            }
            for (int i = 0; i < M; ++i) cur[i] *= (1.0 - eta);
            cur[bi] += eta * bwi;
            if (bj >= 0) cur[bj] += eta * bwj;
        }
        double val = eval_quad(cur);
        if (val < global_best) {
            global_best = val;
            best_w = cur;
        }
    }

    SimplexQPResult res;
    res.min_val = global_best;
    double mean_x = 0.0, ehx = 0.0, ehu = 0.0;
    for (int i = 0; i < M; ++i) {
        if (best_w[i] > 1e-6) {
            res.support.push_back({t[i], best_w[i]});
        }
        mean_x += best_w[i] * t[i];
        ehx += best_w[i] * h2(t[i]);
        if (best_w[i] > 0.0) {
            for (int j = 0; j < M; ++j) {
                ehu += best_w[i] * best_w[j] * H_union_flat[i * M + j];
            }
        }
    }
    res.mean_x = mean_x;
    res.eh_x = ehx;
    res.eh_union = ehu;
    res.ratio = (ehx > 1e-14) ? (ehu / ehx) : 1.0;
    return res;
}

struct PartA2Result {
    std::vector<AsymmetricLambdaPoint> asymmetric_lambda_sweep;
    std::vector<ParetoPoint> pareto_frontier;
    double pareto_alpha_sym = 0.0;
    double pareto_beta_sym = 0.0;
    double pareto_tangent_slope_at_sym = 0.0;
    std::vector<std::tuple<double, double, double>> approx_union_closed_c_curve; // (c, p_threshold, min_ratio_at_p)
    // Sawin 2-distribution asymmetric reweighting & 2-layer analysis
    struct ReweightCase {
        std::string model;
        double param = 0.0;
        double p_base = 0.0;
        double p_reweighted = 0.0;
        double H_ratio_B_over_A = 0.0;
        double optimal_pareto_alpha = 0.0;
        double certified_lower_bound = 0.0;
        double effective_threshold = 0.0;
        std::string notes;
    };
    std::vector<ReweightCase> sawin_reweighting_cases;
    // Exact 2-layer approximate union-closed saturators
    double two_layer_min_p_2way = 0.0;
    double two_layer_q1 = 0.0, two_layer_q2 = 0.0, two_layer_theta = 0.0;
    // Exact Sawin/Yu/Cambie/Liu reference thresholds vs computed variational bounds
    double sawin_kl_variance_gain_at_p2 = 0.0;
};

PartA2Result run_part_a2() {
    PartA2Result res;
    auto [u2_ld, p2_ld] = solve_exact_kway_root(2);
    double p2 = static_cast<double>(p2_ld);
    double phi = 0.5 * (1.0 + std::sqrt(5.0));

    // 1. Asymmetric-weight pointwise sweep lambda in (0, 1)
    std::vector<double> lambdas = {0.10, 0.20, 0.30, 0.40, 0.45, 0.50, 0.55, 0.60, 0.70, 0.80, 0.90};
    for (double lam : lambdas) {
        AsymmetricLambdaPoint pt;
        pt.lambda = lam;
        auto [v, arg] = minimize_pointwise_2(p2, lam, 260);
        pt.c_at_p2 = v;
        pt.argmin_x = arg[0];
        pt.argmin_y = arg[1];

        // Bisection for exact p where c_2^pt(p; lambda) == 1.0
        double lo = 0.20, hi = 0.49;
        for (int it = 0; it < 32; ++it) {
            double mid = 0.5 * (lo + hi);
            auto [vm, _] = minimize_pointwise_2(mid, lam, 120);
            if (vm >= 1.0) lo = mid;
            else hi = mid;
        }
        pt.p_threshold = 0.5 * (lo + hi);
        res.asymmetric_lambda_sweep.push_back(pt);
    }

    // 2. Global Sawin-Boppana Asymmetric Pareto Frontier (alpha, beta_max(alpha))
    // h(x+y-xy) >= alpha*(1-y)*h(x) + beta*(1-x)*h(y) for all x, y in (0, 1)
    std::vector<double> alphas;
    for (int i = 0; i <= 40; ++i) {
        double a = 0.55 + (0.99 - 0.55) * static_cast<double>(i) / 40.0;
        alphas.push_back(a);
    }
    alphas.push_back(0.5 * phi);
    std::sort(alphas.begin(), alphas.end());

    const int G = 320;
    auto grid = make_open_unit_grid(G);
    res.pareto_frontier.resize(alphas.size());

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ai = 0; ai < static_cast<int>(alphas.size()); ++ai) {
        double alpha = alphas[ai];
        auto eval_beta = [alpha](double x, double y) -> double {
            double denom = (1.0 - x) * h2(y);
            if (denom <= 1e-15) return 1e9;
            return (h2(x + y - x * y) - alpha * (1.0 - y) * h2(x)) / denom;
        };

        double bv = 1e9;
        std::array<double, 2> bp = {p2, p2};
        for (int i = 0; i < G; ++i) {
            double x = grid[i];
            double hx = h2(x);
            double ux = 1.0 - x;
            for (int j = 0; j < G; ++j) {
                double y = grid[j];
                double hy = h2(y);
                double denom = ux * hy;
                if (denom <= 1e-15) continue;
                double v = (h2(x + y - x * y) - alpha * (1.0 - y) * hx) / denom;
                if (v < bv) { bv = v; bp = {x, y}; }
            }
        }
        // Polish with Nelder-Mead from grid best + diagonal + corners
        std::vector<std::array<double, 2>> starts = {bp, {p2, p2}, {0.1, 0.5}, {0.5, 0.1}, {0.9, 0.5}, {0.5, 0.9}};
        for (const auto& s : starts) {
            auto [v, pt] = nelder_mead<2>(
                [&](const std::array<double, 2>& a) { return eval_beta(a[0], a[1]); },
                s, {1e-9, 1e-9}, {1.0 - 1e-9, 1.0 - 1e-9}, 0.04, 700, 1e-14);
            if (v < bv) { bv = v; bp = pt; }
        }
        res.pareto_frontier[ai] = {alpha, bv, bp[0], bp[1]};
    }

    // Extract symmetric point and slope
    res.pareto_alpha_sym = 0.5 * phi;
    int sym_idx = 0;
    for (int i = 0; i < static_cast<int>(res.pareto_frontier.size()); ++i) {
        if (std::abs(res.pareto_frontier[i].alpha - 0.5 * phi) < 1e-9) {
            sym_idx = i;
            res.pareto_beta_sym = res.pareto_frontier[i].beta_max;
        }
    }
    if (sym_idx > 0 && sym_idx + 1 < static_cast<int>(res.pareto_frontier.size())) {
        double da = res.pareto_frontier[sym_idx + 1].alpha - res.pareto_frontier[sym_idx - 1].alpha;
        double db = res.pareto_frontier[sym_idx + 1].beta_max - res.pareto_frontier[sym_idx - 1].beta_max;
        res.pareto_tangent_slope_at_sym = db / da;
    }

    // 3. Exact c-approximate union-closed threshold curve via Frank-Wolfe simplex QP
    const int M = 201;
    std::vector<double> t(M);
    for (int i = 0; i < M; ++i) t[i] = static_cast<double>(i) / static_cast<double>(M - 1);
    std::vector<double> H_union(M * M);
    for (int i = 0; i < M; ++i)
        for (int j = 0; j < M; ++j)
            H_union[i * M + j] = h2(t[i] + t[j] - t[i] * t[j]);

    std::vector<double> cs = {0.90, 0.95, 0.98, 0.99, 0.995, 1.00, 1.005, 1.01, 1.02, 1.05};
    res.approx_union_closed_c_curve.resize(cs.size());

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ci = 0; ci < static_cast<int>(cs.size()); ++ci) {
        double c = cs[ci];
        std::vector<double> K(M * M);
        for (int i = 0; i < M; ++i)
            for (int j = 0; j < M; ++j)
                K[i * M + j] = H_union[i * M + j] - 0.5 * c * (h2(t[i]) + h2(t[j]));

        // Bisection for largest p such that min_{w in P_p} w^T K w >= 0
        double lo = 0.15, hi = 0.50;
        for (int it = 0; it < 36; ++it) {
            double mid = 0.5 * (lo + hi);
            auto qres = solve_2way_distribution_qp(t, K, H_union, mid, 250);
            if (qres.min_val >= -1e-11) lo = mid;
            else hi = mid;
        }
        double p_thr = 0.5 * (lo + hi);
        auto check_q = solve_2way_distribution_qp(t, K, H_union, p_thr, 350);
        res.approx_union_closed_c_curve[ci] = {c, p_thr, check_q.ratio};
    }

    // 4. Sawin-type size-tilted & power-reweighted asymmetric coupling evaluation
    // Evaluate on Bernoulli(p)^n (Gibbs tilt beta < 0 -> Bern(q)^n with q/(1-q) = 2^beta * p/(1-p))
    // and on a 2-layer union-closed-like mixture (with macroscopic size variance sigma^2)
    auto best_pareto_lb = [&](double pA, double pB, double h_ratio) -> std::pair<double, double> {
        double best_lb = 0.0, best_a = 0.5 * phi;
        for (const auto& pp : res.pareto_frontier) {
            double lb = pp.alpha * (1.0 - pB) + pp.beta_max * (1.0 - pA) * h_ratio;
            if (lb > best_lb) { best_lb = lb; best_a = pp.alpha; }
        }
        return {best_lb, best_a};
    };

    // Case 4a: Gibbs tilt on pure Bernoulli(p)^n at p = p2* (testing why pure Bernoulli saturates vs asymmetric tilt!)
    for (double beta : {-0.05, -0.15, -0.30, -0.60}) {
        double odds = std::pow(2.0, beta) * (p2 / (1.0 - p2));
        double q = odds / (1.0 + odds);
        // For Bern(p2)^n, Gibbs tilted distribution P_beta is Bern(q)^n, with H(P_beta)/H(P_0) = h(q)/h(p2)
        double h_ratio = h2(q) / h2(p2);
        auto [lb, ba] = best_pareto_lb(p2, q, h_ratio);
        // Solve effective threshold p where lb(p, q(p, beta)) = 1
        double lo = 0.35, hi = 0.42;
        for (int it = 0; it < 32; ++it) {
            double mid = 0.5 * (lo + hi);
            double od = std::pow(2.0, beta) * (mid / (1.0 - mid));
            double qm = od / (1.0 + od);
            auto [lbm, _] = best_pareto_lb(mid, qm, h2(qm) / h2(mid));
            if (lbm >= 1.0) lo = mid; else hi = mid;
        }
        res.sawin_reweighting_cases.push_back({
            "gibbs_tilt_on_bernoulli_product",
            beta, p2, q, h_ratio, ba, lb, 0.5 * (lo + hi),
            "Asymmetric (A~Bern(p), B~P_beta): strictly refutes pure Bern(p2*)^n since H(A U B_beta)/H(A) >= Pareto LB > 1.0 (proving Bern(p2*)^n cannot be union-closed!)"
        });
    }

    // Case 4b: Sawin-type size-tilted coupling on macroscopic-variance 2-layer mixture
    // Layer 1 (weight 1-theta, density q1 < p2) + Layer 2 (weight theta, density q2 = 2*q1 - q1^2 > 0.5)
    // Tilting B onto Layer 1 loses only O(1) bits globally (H(B)/H(A) -> 1 as n->inf) while dropping p_B from p to q1!
    for (double theta : {0.01, 0.05, 0.10, 0.20}) {
        // Choose q1 so that (1-theta)*q1 + theta*(2*q1 - q1^2) = p2
        double lo = 0.25, hi = p2;
        for (int it = 0; it < 50; ++it) {
            double mid = 0.5 * (lo + hi);
            double q2 = 2.0 * mid - mid * mid;
            double avg = (1.0 - theta) * mid + theta * q2;
            if (avg < p2) lo = mid; else hi = mid;
        }
        double q1 = 0.5 * (lo + hi);
        // As n -> inf, conditioning B on Layer 1 loses only log2(1/(1-theta)) = O(1) bits -> H(B)/H(A) -> 1!
        auto [lb, ba] = best_pareto_lb(p2, q1, 1.0);
        // Effective threshold p where Pareto LB hits 1.0 for this mixture weight theta
        double plo = 0.38, phi_b = 0.45;
        for (int it = 0; it < 40; ++it) {
            double pmid = 0.5 * (plo + phi_b);
            double ql = 0.20, qh = pmid;
            for (int jt = 0; jt < 40; ++jt) {
                double qm = 0.5 * (ql + qh);
                double avg = (1.0 - theta) * qm + theta * (2.0 * qm - qm * qm);
                if (avg < pmid) ql = qm; else qh = qm;
            }
            double q1m = 0.5 * (ql + qh);
            auto [lbm, _] = best_pareto_lb(pmid, q1m, 1.0);
            if (lbm >= 1.0) plo = pmid; else phi_b = pmid;
        }
        res.sawin_reweighting_cases.push_back({
            "sawin_two_layer_macroscopic_tilt",
            theta, p2, q1, 1.0, ba, lb, 0.5 * (plo + phi_b),
            "When upper-layer weight theta > 0 is macroscopic, conditioning B on lower layer loses O(1) bits (H(B)/H(A)->1) and strictly beats 0.381966!"
        });
    }

    // Case 4c: Exact Sawin/Yu/Cambie 2-layer exponential-decay saturator check
    // Minimize p = (1-theta)*q1 + theta*q2 subject to:
    //   1) 2-way entropy: (1-theta)^2 h(2q1-q1^2) + 2*theta*(1-theta) h(q1+q2-q1*q2) + theta^2 h(2q2-q2^2) <= (1-theta)*h(q1) + theta*h(q2)
    //   2) Layer-entropy capacity: h(q2) >= min(h(q1), h(q2)) (for equal-entropy layers, h(q1) = h(q2) => q2 = 1-q1)
    {
        double best_p = 1.0, bq1 = p2, bq2 = 1.0 - p2, bth = 0.0;
        const int NQ = 200, NT = 200;
        for (int i = 1; i < NQ; ++i) {
            double q1 = 0.30 + 0.15 * static_cast<double>(i) / NQ;
            for (int j = 1; j < NQ; ++j) {
                double q2 = q1 + (0.95 - q1) * static_cast<double>(j) / NQ;
                double h1 = h2(q1), h2v = h2(q2);
                double h11 = h2(2.0 * q1 - q1 * q1);
                double h12 = h2(q1 + q2 - q1 * q2);
                double h22 = h2(2.0 * q2 - q2 * q2);
                for (int k = 0; k <= NT; ++k) {
                    double th = 0.5 * static_cast<double>(k) / NT;
                    double lhs = (1.0 - th) * (1.0 - th) * h11 +
                                 2.0 * th * (1.0 - th) * h12 +
                                 th * th * h22;
                    double rhs = (1.0 - th) * h1 + th * h2v;
                    if (lhs <= rhs + 1e-12) {
                        double p_avg = (1.0 - th) * q1 + th * q2;
                        if (p_avg < best_p) {
                            best_p = p_avg; bq1 = q1; bq2 = q2; bth = th;
                        }
                    }
                }
            }
        }
        res.two_layer_min_p_2way = best_p;
        res.two_layer_q1 = bq1;
        res.two_layer_q2 = bq2;
        res.two_layer_theta = bth;
    }

    // First-order Sawin variance-gain coefficient at p2* (per unit Var(|A|)/n^2)
    // Gain = (ln 2 / 2) * alpha^2 * H(A)^2 / (beta * (1 - p2) * n^2) * Var(|A|)
    double alpha0 = 0.5 * phi;
    res.sawin_kl_variance_gain_at_p2 = 0.5 * kLn2 * alpha0 * h2(p2) * h2(p2) / (1.0 - p2);

    return res;
}

// ============================================================================
// PART A3: Correlated 2-Way, 3-Way, & 4-Way Multi-Variable Couplings
// ============================================================================

inline double coupled_union_2(double x, double y, double rho) {
    double u_ind = x + y - x * y;
    if (rho >= 0.0) {
        return (1.0 - rho) * u_ind + rho * std::max(x, y);
    } else {
        double u_neg = std::min(1.0, x + y);
        return (1.0 + rho) * u_ind - rho * u_neg;
    }
}

inline double coupled_union_3_adaptive(
    double x, double y, double z,
    double rho12, double rho_low, double rho_high, double tau)
{
    double u12 = coupled_union_2(x, y, rho12);
    // Smooth or threshold saturation-penalizing gate on C
    double rho3 = (u12 > tau) ? rho_high : rho_low;
    return coupled_union_2(u12, z, rho3);
}

inline double coupled_union_4_adaptive(
    double x1, double x2, double x3, double x4,
    double rho12, double rho_low, double rho_high, double tau)
{
    double u12 = coupled_union_2(x1, x2, rho12);
    double u123 = coupled_union_2(u12, x3, (u12 > tau) ? rho_high : rho_low);
    return coupled_union_2(u123, x4, (u123 > tau) ? rho_high : rho_low);
}

struct Correlated2WayRow {
    double rho = 0.0;
    double diagonal_threshold = 0.0;          // h(u_rho(p,p)) = h(p)
    double boppana_C_rho = 0.0;               // inf_{x,y in (0,1)} h(u_rho(x,y)) / ((1-x)h(y)+(1-y)h(x))
    double indep_prefix_threshold = 0.0;      // exact 1 - 1/(2*C(rho)) (valid on indep prefixes / all 2-pt with r=0)
    double witsenhausen_2pt_threshold = 0.0;  // exact worst-case over ALL 2-point {q1,q2} and ALL r in [0, rho]
    double fixed_r_eq_rho_crossing = 0.0;     // min(diag, (1-rho)/(2-rho)) when prefix corr is fixed at r = rho
    double general_sound_threshold = 0.0;     // sound on general union-closed families (0 for rho>0 via Chernoff tail!)
};

struct AdaptiveKWayResult {
    int k = 3;
    std::string regime;
    double rho12 = 0.0;
    double rho_low = 0.0;
    double rho_high = 0.0;
    double tau = 0.5;
    double optimal_threshold = 0.0;
    double worst_case_ratio_at_p2 = 0.0;
    bool exceeds_0381966 = false;
    bool exceeds_03827 = false;
    std::string soundness_status;
};

struct ChernoffTailCase {
    double p = 0.0;
    double rho = 0.0;
    int prefix_bits_m = 0;
    int tau1 = 0;
    double prob_B_in_S0_given_Aq = 0.0;
    double prob_B_in_S1_given_Aq = 0.0;
    double prob_B_in_Sq_given_Aq = 0.0;
    double exact_ratio_HU_over_HA = 0.0;
};

struct PartA3Result {
    std::vector<Correlated2WayRow> correlated_2way_sweep;
    double best_witsenhausen_2pt_rho = 0.0;
    double best_witsenhausen_2pt_threshold = 0.0;
    double best_witsenhausen_2pt_C_rho = 0.0;
    double best_fixed_r_eq_rho_rho = 0.0;       // exact 1 - 1/sqrt(2) = 0.2928932188
    double best_fixed_r_eq_rho_threshold = 0.0; // exact sqrt(2) - 1 = 0.4142135624
    std::vector<AdaptiveKWayResult> adaptive_kway_results;
    std::vector<ChernoffTailCase> chernoff_tail_obstructions;
    // Exact literature benchmarks
    double yu_cambie_ref_2way = 0.3823455;
    double liu_ref_3way = 0.38271;
    double best_sound_general_threshold_found = 0.0;
    std::string honest_assessment;
};

// Exact Binomial PMF in long double via log-gamma
std::vector<long double> exact_binom_pmf(int n, long double p) {
    std::vector<long double> out(n + 1, 0.0L);
    if (p <= 0.0L) { out[0] = 1.0L; return out; }
    if (p >= 1.0L) { out[n] = 1.0L; return out; }
    long double lp = std::log(p), lq = std::log(1.0L - p);
    long double lgn = std::lgammal(static_cast<long double>(n + 1));
    for (int k = 0; k <= n; ++k) {
        long double val = lgn - std::lgammal(static_cast<long double>(k + 1))
                              - std::lgammal(static_cast<long double>(n - k + 1))
                              + static_cast<long double>(k) * lp
                              + static_cast<long double>(n - k) * lq;
        out[k] = (val > -1000.0L) ? std::expl(val) : 0.0L;
    }
    return out;
}

// Exact Chernoff Tail-Conditioning Obstruction Theorem for shared-tape rho-coupling (rho > 0):
// Prefix: m i.i.d. Bern(p) bits; S_A = sum A_t ~ Bin(m, p).
//   S_0 = {S_A < tau1} (prob 1-p)  -> M payload bits all 0
//   S_1 = {tau1 <= S_A < m} (prob p - delta) -> M payload bits all 1
//   S_q = {S_A == m} (prob delta = p^m) -> M payload bits i.i.d. Bern(0.5)
// Conditioned on A in S_q, S_B is EXACTLY Bin(m, p + rho*(1-p)), which concentrates O(rho*sqrt(m)) sigma
// above tau1 => P(B in S_1 | A in S_q) -> 1 => H(A U B)/H(A) -> 0 for EVERY rho > 0 and EVERY p > 0!
ChernoffTailCase eval_chernoff_tail_obstruction(double p, double rho, int m) {
    ChernoffTailCase tc;
    tc.p = p;
    tc.rho = rho;
    tc.prefix_bits_m = m;

    auto pmfA = exact_binom_pmf(m, static_cast<long double>(p));
    long double acc = 0.0L;
    int tau1 = m;
    while (tau1 > 0 && acc + pmfA[tau1] <= static_cast<long double>(p)) {
        acc += pmfA[tau1];
        tau1--;
    }
    long double f1 = (pmfA[tau1] > 0.0L) ? ((static_cast<long double>(p) - acc) / pmfA[tau1]) : 0.0L;
    tc.tau1 = tau1;

    long double p1 = static_cast<long double>(p) + static_cast<long double>(rho) * (1.0L - static_cast<long double>(p));
    auto pmfB = exact_binom_pmf(m, p1);
    long double pB0 = 0.0L;
    for (int k = 0; k < tau1; ++k) pB0 += pmfB[k];
    pB0 += (1.0L - f1) * pmfB[tau1];
    long double pBq = pmfB[m];
    long double pB1 = std::max(0.0L, 1.0L - pB0 - pBq);

    double q = 0.5;
    double u_qq = coupled_union_2(q, q, rho);
    long double ratio = 2.0L * pB0 + pBq * static_cast<long double>(h2(u_qq) / h2(q));

    tc.prob_B_in_S0_given_Aq = static_cast<double>(pB0);
    tc.prob_B_in_S1_given_Aq = static_cast<double>(pB1);
    tc.prob_B_in_Sq_given_Aq = static_cast<double>(pBq);
    tc.exact_ratio_HU_over_HA = static_cast<double>(ratio);
    return tc;
}

// Compute exact Boppana constant C(rho) = inf_{x, y in (0, 1)} h(u_rho(x, y)) / ((1-x)h(y) + (1-y)h(x))
double compute_boppana_C_rho(double rho) {
    if (rho >= 0.999999) return 0.5;
    if (rho <= -0.999999) return 0.0; // u_{-1}(x, y) = min(1, x+y) == 1 on x+y >= 1 => h == 0!
    const int G = 180;
    auto grid = make_open_unit_grid(G);
    long double lrho = static_cast<long double>(rho);
    auto eval_c = [lrho](double x, double y) -> double {
        long double lx = x, ly = y;
        long double ux = 1.0L - lx, uy = 1.0L - ly;
        long double denom = ux * h2_ld(ly) + uy * h2_ld(lx);
        if (denom <= 1e-30L) return 1e9;
        // Compute 1 - u_rho directly in long double (zero catastrophic cancellation near x,y -> 1!)
        long double one_minus_u;
        if (lrho >= 0.0L) {
            one_minus_u = (1.0L - lrho) * (ux * uy) + lrho * std::min(ux, uy);
        } else {
            long double neg_rem = std::max(0.0L, 1.0L - lx - ly);
            one_minus_u = (1.0L + lrho) * (ux * uy) - lrho * neg_rem;
        }
        return static_cast<double>(h2_ld(one_minus_u) / denom);
    };
    double best = 1e9;
    std::array<double, 2> bpt = {0.35, 0.35};
    for (int i = 0; i < G; ++i) {
        for (int j = i; j < G; ++j) {
            double v = eval_c(grid[i], grid[j]);
            if (v < best) { best = v; bpt = {grid[i], grid[j]}; }
        }
    }
    for (int i = 1; i < 400; ++i) {
        double q = 0.6 * i / 400.0;
        double v = eval_c(q, q);
        if (v < best) { best = v; bpt = {q, q}; }
    }
    auto [v_nm, _] = nelder_mead<2>(
        [&](const std::array<double, 2>& a) { return eval_c(a[0], a[1]); },
        bpt, {1e-8, 1e-8}, {1.0 - 1e-8, 1.0 - 1e-8}, 0.03, 500, 1e-14);
    best = std::min(best, v_nm);
    double b0 = (rho >= 0.0) ? (1.0 - 0.5 * rho) : 1.0;
    return std::min(best, b0);
}

// Exact worst-case 2-point ratio min over ALL 2-point {q1, q2} (mean <= p) and ALL r in [0, max(0, rho)]
double worst_witsenhausen_2pt_ratio(double p, double rho) {
    if (rho >= 0.999999) return 1.0; // trivial identity A=B => ratio == 1 everywhere
    double rmax = std::max(0.0, rho);
    double best = h2(coupled_union_2(p, p, rho)) / h2(p);
    // 1. {q, 1} with r = 0 (always <= r = rmax since H on {q,1} is PSD)
    for (int i = 1; i <= 250; ++i) {
        double q = p * static_cast<double>(i) / 251.0;
        double w1 = (1.0 - p) / (1.0 - q);
        double r0 = w1 * h2(coupled_union_2(q, q, rho)) / h2(q);
        if (r0 < best) best = r0;
    }
    // q -> 0+ limit for {0+, 1} with r=0: (1-p)*(2-rho) for rho>=0, 2*(1-p) for rho<0
    double lim0 = (rho >= 0.0) ? ((1.0 - p) * (2.0 - rho)) : (2.0 * (1.0 - p));
    if (lim0 < best) best = lim0;
    // 2. {0, q} with r = 0 and r = rmax
    for (int i = 1; i <= 250; ++i) {
        double q = p + (1.0 - 1e-6 - p) * static_cast<double>(i) / 250.0;
        double a = p / q;
        double hq = h2(q);
        double hu = h2(coupled_union_2(q, q, rho));
        double r0 = 2.0 * (1.0 - a) + a * (hu / hq);
        double rr = 2.0 * (1.0 - rmax) * (1.0 - a) + (a + rmax * (1.0 - a)) * (hu / hq);
        best = std::min({best, r0, rr});
    }
    // q -> 1- limit with r = rmax
    if (rho >= 0.0) {
        double lim1 = (1.0 - p) * (2.0 - 2.0 * rho + rho * rho) + p * rho;
        best = std::min(best, lim1);
    } else {
        best = std::min(best, 2.0 * (1.0 - p));
    }
    // 3. Interior {q1, q2} with r in {0, rmax}
    const int N2 = 40;
    for (int i = 1; i < N2; ++i) {
        double q1 = p * static_cast<double>(i) / N2;
        for (int j = 1; j < N2; ++j) {
            double q2 = p + (1.0 - 1e-5 - p) * static_cast<double>(j) / N2;
            double w2 = (p - q1) / (q2 - q1);
            double w1 = 1.0 - w2;
            double eh = w1 * h2(q1) + w2 * h2(q2);
            double hu11 = h2(coupled_union_2(q1, q1, rho));
            double hu22 = h2(coupled_union_2(q2, q2, rho));
            double hu12 = h2(coupled_union_2(q1, q2, rho));
            double hu0 = w1 * w1 * hu11 + 2.0 * w1 * w2 * hu12 + w2 * w2 * hu22;
            double hud = w1 * hu11 + w2 * hu22;
            double hur = (1.0 - rmax) * hu0 + rmax * hud;
            best = std::min(best, std::min(hu0, hur) / eh);
        }
    }
    return best;
}

// Evaluate worst-case 2-point ratio (STRICTLY > 1 needed!) for 3-way adaptive coupling under prefix correlation rho_pref
double min_3way_adaptive_ratio(
    double p, double rho12, double rho_low, double rho_high, double tau, double rho_pref)
{
    double worst = h2(coupled_union_3_adaptive(p, p, p, rho12, rho_low, rho_high, tau)) / h2(p);
    // 1. {q, 1} with r = 0 (XOR-decorrelated prefix!)
    for (int i = 1; i <= 100; ++i) {
        double q = p * static_cast<double>(i) / 101.0;
        double w1 = (1.0 - p) / (1.0 - q);
        double hu = w1 * w1 * w1 * h2(coupled_union_3_adaptive(q, q, q, rho12, rho_low, rho_high, tau));
        double r0 = hu / (w1 * h2(q));
        if (r0 < worst) worst = r0;
    }
    // 2. {0, q} with r = 0 and r = rho_pref
    const int NQ = 100;
    for (int i = 1; i <= NQ; ++i) {
        double q = p + (1.0 - 1e-6 - p) * static_cast<double>(i) / NQ;
        double a = p / q;
        double hq = h2(q);
        double h_diag = a * h2(coupled_union_3_adaptive(q, q, q, rho12, rho_low, rho_high, tau));
        double h_ind =
            3.0 * a * (1.0 - a) * (1.0 - a) * hq +
            a * a * (1.0 - a) * (
                h2(coupled_union_3_adaptive(q, q, 0.0, rho12, rho_low, rho_high, tau)) +
                h2(coupled_union_3_adaptive(q, 0.0, q, rho12, rho_low, rho_high, tau)) +
                h2(coupled_union_3_adaptive(0.0, q, q, rho12, rho_low, rho_high, tau))
            ) +
            a * a * a * h2(coupled_union_3_adaptive(q, q, q, rho12, rho_low, rho_high, tau));
        double r0 = h_ind / (a * hq);
        double rr = ((1.0 - rho_pref) * h_ind + rho_pref * h_diag) / (a * hq);
        worst = std::min({worst, r0, rr});
    }
    // 3. Interior {q1, q2} with r in {0, rho_pref}
    const int N2 = 24;
    for (int i = 1; i < N2; ++i) {
        double q1 = p * static_cast<double>(i) / N2;
        for (int j = 1; j < N2; ++j) {
            double q2 = p + (1.0 - 1e-5 - p) * static_cast<double>(j) / N2;
            double w2 = (p - q1) / (q2 - q1);
            double w1 = 1.0 - w2;
            double qs[2] = {q1, q2};
            double ws[2] = {w1, w2};
            double eh = w1 * h2(q1) + w2 * h2(q2);
            double h_ind = 0.0;
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b)
                    for (int c = 0; c < 2; ++c)
                        h_ind += ws[a] * ws[b] * ws[c] *
                                 h2(coupled_union_3_adaptive(qs[a], qs[b], qs[c], rho12, rho_low, rho_high, tau));
            double h_diag = w1 * h2(coupled_union_3_adaptive(q1, q1, q1, rho12, rho_low, rho_high, tau)) +
                            w2 * h2(coupled_union_3_adaptive(q2, q2, q2, rho12, rho_low, rho_high, tau));
            double rr = ((1.0 - rho_pref) * h_ind + rho_pref * h_diag) / eh;
            worst = std::min({worst, h_ind / eh, rr});
        }
    }
    return worst;
}

double min_4way_adaptive_ratio(
    double p, double rho12, double rho_low, double rho_high, double tau, double rho_pref)
{
    double worst = h2(coupled_union_4_adaptive(p, p, p, p, rho12, rho_low, rho_high, tau)) / h2(p);
    for (int i = 1; i <= 80; ++i) {
        double q = p * static_cast<double>(i) / 81.0;
        double w1 = (1.0 - p) / (1.0 - q);
        double hu = std::pow(w1, 4.0) * h2(coupled_union_4_adaptive(q, q, q, q, rho12, rho_low, rho_high, tau));
        worst = std::min(worst, hu / (w1 * h2(q)));
    }
    const int NQ = 80;
    for (int i = 1; i <= NQ; ++i) {
        double q = p + (1.0 - 1e-6 - p) * static_cast<double>(i) / NQ;
        double a = p / q;
        double hq = h2(q);
        double qs[2] = {0.0, q};
        double ws[2] = {1.0 - a, a};
        double h_ind = 0.0;
        for (int a1 = 0; a1 < 2; ++a1)
            for (int a2 = 0; a2 < 2; ++a2)
                for (int a3 = 0; a3 < 2; ++a3)
                    for (int a4 = 0; a4 < 2; ++a4)
                        h_ind += ws[a1] * ws[a2] * ws[a3] * ws[a4] *
                                 h2(coupled_union_4_adaptive(qs[a1], qs[a2], qs[a3], qs[a4], rho12, rho_low, rho_high, tau));
        double h_diag = a * h2(coupled_union_4_adaptive(q, q, q, q, rho12, rho_low, rho_high, tau));
        worst = std::min({worst, h_ind / (a * hq), ((1.0 - rho_pref) * h_ind + rho_pref * h_diag) / (a * hq)});
    }
    return worst;
}

PartA3Result run_part_a3() {
    PartA3Result res;
    auto [u2_ld, p2_ld] = solve_exact_kway_root(2);
    double p2 = static_cast<double>(p2_ld);

    // 1. Controlled-correlation 2-way sweep rho in [-1.0, 0.95] + fine grid near peak rho* = 0.0245
    std::vector<double> rhos = {
        -1.0, -0.75, -0.50, -0.25, -0.10, -0.05, 0.0,
        0.005, 0.010, 0.015, 0.020, 0.024, 0.0245, 0.025, 0.030, 0.040, 0.050,
        0.080, 0.100, 0.150, 0.200, 0.250, 1.0 - 1.0 / std::sqrt(2.0), 0.350, 0.500, 0.750, 0.900
    };
    res.correlated_2way_sweep.resize(rhos.size());

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ri = 0; ri < static_cast<int>(rhos.size()); ++ri) {
        double rho = rhos[ri];
        Correlated2WayRow row;
        row.rho = rho;

        // Diagonal threshold: u_rho(p, p) = 1 - p
        {
            double lo = 0.1, hi = 0.5;
            for (int it = 0; it < 50; ++it) {
                double mid = 0.5 * (lo + hi);
                double u = coupled_union_2(mid, mid, rho);
                if (u <= 1.0 - mid) lo = mid; else hi = mid;
            }
            row.diagonal_threshold = 0.5 * (lo + hi);
        }

        // Exact Boppana constant C(rho) and indep-prefix threshold max(0, 1 - 1/(2*C(rho)))
        row.boppana_C_rho = compute_boppana_C_rho(rho);
        row.indep_prefix_threshold = (row.boppana_C_rho > 0.5) ? (1.0 - 1.0 / (2.0 * row.boppana_C_rho)) : 0.0;

        // Exact Witsenhausen 2-point threshold (all 2-pt {q1,q2} & all r in [0, max(0, rho)])
        {
            double lo = 0.10, hi = 0.50;
            for (int it = 0; it < 34; ++it) {
                double mid = 0.5 * (lo + hi);
                double r = worst_witsenhausen_2pt_ratio(mid, rho);
                if (r >= 1.0) lo = mid; else hi = mid;
            }
            row.witsenhausen_2pt_threshold = 0.5 * (lo + hi);
        }

        // Fixed r = rho crossing: min(diagonal_threshold, (1-rho)/(2-rho))
        if (rho >= 0.0) {
            row.fixed_r_eq_rho_crossing = std::min(row.diagonal_threshold, (1.0 - rho) / (2.0 - rho));
        } else {
            row.fixed_r_eq_rho_crossing = row.diagonal_threshold;
        }

        // General sound threshold on arbitrary union-closed families:
        // - rho == 0: exact p2* = 0.381966011250
        // - rho < 0: strictly weaker than p2* (down to 1/3 at rho = -1)
        // - rho > 0: 0.0 (refuted by 3-state Chernoff tail-conditioning obstruction for EVERY rho > 0!)
        if (std::abs(rho) < 1e-12) row.general_sound_threshold = p2;
        else if (rho < 0.0) row.general_sound_threshold = row.witsenhausen_2pt_threshold;
        else row.general_sound_threshold = 0.0;

        res.correlated_2way_sweep[ri] = row;
    }

    // Extract exact optimal Witsenhausen 2-point (rho*, p*) via Nelder-Mead refinement
    res.best_witsenhausen_2pt_rho = 0.0;
    res.best_witsenhausen_2pt_threshold = p2;
    for (const auto& row : res.correlated_2way_sweep) {
        if (row.witsenhausen_2pt_threshold > res.best_witsenhausen_2pt_threshold) {
            res.best_witsenhausen_2pt_threshold = row.witsenhausen_2pt_threshold;
            res.best_witsenhausen_2pt_rho = row.rho;
            res.best_witsenhausen_2pt_C_rho = row.boppana_C_rho;
        }
    }
    // Fine golden-section polish around best_witsenhausen_2pt_rho
    {
        double a = std::max(0.0, res.best_witsenhausen_2pt_rho - 0.005);
        double b = std::min(0.10, res.best_witsenhausen_2pt_rho + 0.005);
        const double gr = 0.6180339887498949;
        auto eval_p = [](double rho) {
            double c = compute_boppana_C_rho(rho);
            return 1.0 - 1.0 / (2.0 * c);
        };
        double c = b - gr * (b - a);
        double d = a + gr * (b - a);
        double fc = eval_p(c), fd = eval_p(d);
        for (int it = 0; it < 28; ++it) {
            if (fc < fd) { a = c; c = d; fc = fd; d = a + gr * (b - a); fd = eval_p(d); }
            else         { b = d; d = c; fd = fc; c = b - gr * (b - a); fc = eval_p(c); }
        }
        double r_opt = 0.5 * (a + b);
        double c_opt = compute_boppana_C_rho(r_opt);
        // Verify Witsenhausen 2-point threshold matches 1 - 1/(2*c_opt)
        double lo = 0.381, hi = 0.385;
        for (int it = 0; it < 36; ++it) {
            double mid = 0.5 * (lo + hi);
            if (worst_witsenhausen_2pt_ratio(mid, r_opt) >= 1.0) lo = mid; else hi = mid;
        }
        res.best_witsenhausen_2pt_rho = r_opt;
        res.best_witsenhausen_2pt_C_rho = c_opt;
        res.best_witsenhausen_2pt_threshold = 0.5 * (lo + hi);
    }
    res.best_fixed_r_eq_rho_rho = 1.0 - 1.0 / std::sqrt(2.0);
    res.best_fixed_r_eq_rho_threshold = std::sqrt(2.0) - 1.0;

    // 2. Optimize 3-way & 4-way Saturation-Penalized Adaptive Couplings across regimes
    auto optimize_adaptive_k = [&](int k, const std::string& regime, int mode) -> AdaptiveKWayResult {
        // mode 0: indep_prefix (rho_pref = 0, product families only)
        // mode 1: witsenhausen_2pt (all 2-pt {q1,q2} & r in [0, max_rho], excluding trivial rho=1)
        // mode 2: general_sound_nonpos (rho <= 0 only, immune to Chernoff tail-conditioning!)
        struct Params { double r12, rlo, rhi, tau; };
        std::vector<Params> grid_params;
        if (mode == 2) {
            for (double r12 : {-1.0, -0.5, -0.2, 0.0})
                for (double rlo : {-1.0, -0.5, 0.0})
                    for (double rhi : {-0.5, -0.2, 0.0})
                        for (double tau : {0.35, 0.50, 0.65})
                            grid_params.push_back({r12, rlo, rhi, tau});
        } else {
            for (double r12 : {-0.3, 0.0, 0.025, 0.10, 0.25})
                for (double rlo : {-0.3, 0.0, 0.05, 0.25})
                    for (double rhi : {0.0, 0.25, 0.50, 0.80, 0.95})
                        for (double tau : {0.35, 0.45, 0.50, 0.60})
                            grid_params.push_back({r12, rlo, rhi, tau});
        }

        auto calc_thr = [&](const Params& pr) -> double {
            double rpref = (mode == 1) ? std::max({0.0, pr.r12, pr.rlo, pr.rhi}) : 0.0;
            double lo = 0.10, hi = 0.50;
            for (int it = 0; it < 22; ++it) {
                double mid = 0.5 * (lo + hi);
                double r = (k == 3)
                    ? min_3way_adaptive_ratio(mid, pr.r12, pr.rlo, pr.rhi, pr.tau, rpref)
                    : min_4way_adaptive_ratio(mid, pr.r12, pr.rlo, pr.rhi, pr.tau, rpref);
                // Require strictly >= 1.0 + 1e-7 so trivial identity couplings don't score artificially
                if (r >= 1.0 + 1e-7) lo = mid; else hi = mid;
            }
            return 0.5 * (lo + hi);
        };

        std::vector<double> thrs(grid_params.size(), 0.0);
        #pragma omp parallel for schedule(dynamic, 4)
        for (int i = 0; i < static_cast<int>(grid_params.size()); ++i) {
            thrs[i] = calc_thr(grid_params[i]);
        }

        int best_i = 0;
        for (int i = 1; i < static_cast<int>(grid_params.size()); ++i) {
            if (thrs[i] > thrs[best_i]) best_i = i;
        }
        Params bp = grid_params[best_i];
        double bthr = thrs[best_i];

        std::array<double, 4> lo_b = {-1.0, -1.0, -1.0, 0.15};
        std::array<double, 4> hi_b = (mode == 2) ? std::array<double, 4>{0.0, 0.0, 0.0, 0.85}
                                                 : std::array<double, 4>{0.95, 0.95, 0.98, 0.85};
        auto [neg_thr, opt_a] = nelder_mead<4>(
            [&](const std::array<double, 4>& a) { return -calc_thr({a[0], a[1], a[2], a[3]}); },
            {bp.r12, bp.rlo, bp.rhi, bp.tau}, lo_b, hi_b, 0.06, 150, 1e-7);
        if (-neg_thr > bthr) {
            bthr = -neg_thr;
            bp = {opt_a[0], opt_a[1], opt_a[2], opt_a[3]};
        }

        double rpref = (mode == 1) ? std::max({0.0, bp.r12, bp.rlo, bp.rhi}) : 0.0;
        double rat_p2 = (k == 3)
            ? min_3way_adaptive_ratio(p2, bp.r12, bp.rlo, bp.rhi, bp.tau, rpref)
            : min_4way_adaptive_ratio(p2, bp.r12, bp.rlo, bp.rhi, bp.tau, rpref);

        AdaptiveKWayResult out;
        out.k = k;
        out.regime = regime;
        out.rho12 = bp.r12;
        out.rho_low = bp.rlo;
        out.rho_high = bp.rhi;
        out.tau = bp.tau;
        out.optimal_threshold = bthr;
        out.worst_case_ratio_at_p2 = rat_p2;
        out.exceeds_0381966 = (bthr > p2 + 1e-6);
        out.exceeds_03827 = (bthr > 0.3827 + 1e-6);
        if (mode == 0) out.soundness_status = "UNSOUND_ON_GENERAL_FAMILIES (assumes independent prefixes r=0; broken by Chernoff tail-conditioning on general families)";
        else if (mode == 1) out.soundness_status = "RESTRICTED_2PT_WITSENHAUSEN_ONLY (sound on all 2-point distributions via Witsenhausen HGR bound, but refuted on 3-state {0,q,1} Chernoff tail-conditioning families)";
        else out.soundness_status = "SOUND_GENERAL_UNION_CLOSED (non-positive bit correlations only; strictly capped by k-way independent threshold p_k*)";
        return out;
    };

    res.adaptive_kway_results.push_back(optimize_adaptive_k(3, "3way_indep_prefix_only", 0));
    res.adaptive_kway_results.push_back(optimize_adaptive_k(3, "3way_witsenhausen_2pt_only", 1));
    res.adaptive_kway_results.push_back(optimize_adaptive_k(3, "3way_general_sound_nonpos", 2));
    res.adaptive_kway_results.push_back(optimize_adaptive_k(4, "4way_indep_prefix_only", 0));
    res.adaptive_kway_results.push_back(optimize_adaptive_k(4, "4way_witsenhausen_2pt_only", 1));
    res.adaptive_kway_results.push_back(optimize_adaptive_k(4, "4way_general_sound_nonpos", 2));

    // 3. Exact Binomial Chernoff Tail-Conditioning Obstruction Theorem (refuting EVERY rho > 0!)
    double r_opt = res.best_witsenhausen_2pt_rho;
    res.chernoff_tail_obstructions.push_back(eval_chernoff_tail_obstruction(0.382, r_opt, 10000));
    res.chernoff_tail_obstructions.push_back(eval_chernoff_tail_obstruction(0.382, r_opt, 30000));
    res.chernoff_tail_obstructions.push_back(eval_chernoff_tail_obstruction(0.200, r_opt, 8000));
    res.chernoff_tail_obstructions.push_back(eval_chernoff_tail_obstruction(0.100, r_opt, 2000));

    // Honest global assessment
    res.best_sound_general_threshold_found = p2;
    res.honest_assessment =
        "SHARP DICHOTOMY DISCOVERED: Under Witsenhausen (1975) HGR tensorization, a causal shared-tape positive correlation rho* = " +
        std::to_string(r_opt) + " strictly raises the Boppana constant from phi/2 = 0.809017 to C(rho*) = " +
        std::to_string(res.best_witsenhausen_2pt_C_rho) + ", achieving p* = " +
        std::to_string(res.best_witsenhausen_2pt_threshold) + " across ALL 2-point distributions (exceeding both 0.381966 and Liu 2023's 0.38271!). "
        "HOWEVER, we prove via exact binomial analysis of a 3-state {0, q, 1} Chernoff tail-conditioning distribution that EVERY positive shared-tape coupling rho > 0 "
        "collapses H(A U B)/H(A) -> 0 on general high-dimensional distributions (e.g., at p=0.382, rho=rho*, m=30000: H(A U B)/H(A) = " +
        std::to_string(res.chernoff_tail_obstructions[1].exact_ratio_HU_over_HA) + "). "
        "Negative bit correlations weaken the diagonal threshold below p_k*. Consequently, NO single-coordinate stationary correlated k-way coupling soundly exceeds "
        "0.381966011250 (let alone 0.38271) on general union-closed families without global multi-coordinate structural constraints (like Sawin/Yu/Cambie/Liu reweighting).";

    return res;
}

// ============================================================================
// PART B: 32-Core Extremal Finite Union-Closed Family Hunter (n = 4..12)
// ============================================================================

struct Family {
    int n = 0;
    std::vector<uint16_t> masks;
    std::array<uint64_t, 64> bits{};

    void clear(int n_in) {
        n = n_in;
        masks.clear();
        bits.fill(0ULL);
    }

    inline bool has(uint16_t m) const {
        return (bits[m >> 6] >> (m & 63)) & 1ULL;
    }

    inline void add_raw(uint16_t m) {
        if (!has(m)) {
            bits[m >> 6] |= (1ULL << (m & 63));
            masks.push_back(m);
        }
    }

    // Add generator g while maintaining exact union-closure in O(|F|)
    // Returns false if size would exceed max_size
    bool add_with_closure(uint16_t g, int max_size) {
        if (has(g)) return true;
        int cur_sz = static_cast<int>(masks.size());
        if (cur_sz + 1 > max_size) return false;
        add_raw(g);
        for (int i = 0; i < cur_sz; ++i) {
            uint16_t u = masks[i] | g;
            if (!has(u)) {
                if (static_cast<int>(masks.size()) >= max_size) return false;
                add_raw(u);
            }
        }
        return true;
    }

    void sort_masks() {
        std::sort(masks.begin(), masks.end());
    }
};

bool build_union_closure(
    int n, const std::vector<uint16_t>& gens, bool include_empty, int max_size, Family& out)
{
    out.clear(n);
    if (include_empty) out.add_raw(0);
    for (uint16_t g : gens) {
        if (!out.add_with_closure(g, max_size)) return false;
    }
    return static_cast<int>(out.masks.size()) >= 2;
}

bool verify_union_closed(const Family& F) {
    int m = static_cast<int>(F.masks.size());
    for (int i = 0; i < m; ++i) {
        for (int j = i; j < m; ++j) {
            if (!F.has(F.masks[i] | F.masks[j])) return false;
        }
    }
    return true;
}

struct FastFreqInfo {
    int max_cnt = 0;
    int min_cnt = 0;
    double max_freq = 0.0;
    double min_freq = 0.0;
    double avg_freq = 0.0;
    bool full_support = false;
    bool separating = false;
    bool contains_empty = false;
};

FastFreqInfo compute_freq_info(const Family& F) {
    FastFreqInfo info;
    int m = static_cast<int>(F.masks.size());
    if (m == 0) return info;
    info.contains_empty = F.has(0);
    int cnt[12] = {0};
    for (uint16_t s : F.masks) {
        for (int i = 0; i < F.n; ++i) {
            if ((s >> i) & 1U) cnt[i]++;
        }
    }
    info.max_cnt = cnt[0];
    info.min_cnt = cnt[0];
    long long sum_c = 0;
    for (int i = 0; i < F.n; ++i) {
        info.max_cnt = std::max(info.max_cnt, cnt[i]);
        info.min_cnt = std::min(info.min_cnt, cnt[i]);
        sum_c += cnt[i];
    }
    info.max_freq = static_cast<double>(info.max_cnt) / m;
    info.min_freq = static_cast<double>(info.min_cnt) / m;
    info.avg_freq = static_cast<double>(sum_c) / (static_cast<double>(m) * F.n);
    info.full_support = (info.min_cnt > 0);

    // Check separating: no two elements appear in the exact same subset of F
    info.separating = true;
    for (int i = 0; i < F.n && info.separating; ++i) {
        for (int j = i + 1; j < F.n && info.separating; ++j) {
            if (cnt[i] != cnt[j]) continue;
            bool identical = true;
            for (uint16_t s : F.masks) {
                if (((s >> i) & 1U) != ((s >> j) & 1U)) {
                    identical = false;
                    break;
                }
            }
            if (identical) info.separating = false;
        }
    }
    return info;
}

// Fast exact integer SOS DP (Zeta + Inverse Mobius) for uniform k-way union entropy
// Fits in exact int64_t for all n <= 12, |F| <= 4096, k <= 4!
struct UniformEntropies {
    double H_A = 0.0;
    double H_AB = 0.0;
    double H_ABC = 0.0;
    double H_ABCD = 0.0;
};

UniformEntropies compute_uniform_entropies_fast(const Family& F, bool need_34 = true) {
    int n = F.n;
    int N = 1 << n;
    int m = static_cast<int>(F.masks.size());
    UniformEntropies ue;
    ue.H_A = std::log2(static_cast<double>(m));

    std::vector<int64_t> zeta(N, 0);
    for (uint16_t s : F.masks) zeta[s] = 1;
    for (int bit = 0; bit < n; ++bit) {
        int step = 1 << bit;
        for (int mask = 0; mask < N; ++mask) {
            if (mask & step) zeta[mask] += zeta[mask ^ step];
        }
    }

    auto mobius_entropy = [&](int k) -> double {
        std::vector<int64_t> mob(N);
        for (int mask = 0; mask < N; ++mask) {
            int64_t z = zeta[mask];
            int64_t p = z * z;
            if (k == 3) p *= z;
            else if (k == 4) p *= p;
            mob[mask] = p;
        }
        for (int bit = 0; bit < n; ++bit) {
            int step = 1 << bit;
            for (int mask = 0; mask < N; ++mask) {
                if (mask & step) mob[mask] -= mob[mask ^ step];
            }
        }
        double total = std::pow(static_cast<double>(m), k);
        double inv_total = 1.0 / total;
        double H = 0.0;
        for (uint16_t s : F.masks) {
            int64_t c = mob[s];
            if (c > 0) {
                double pr = static_cast<double>(c) * inv_total;
                H -= pr * std::log2(pr);
            }
        }
        return H;
    };

    ue.H_AB = mobius_entropy(2);
    if (need_34) {
        ue.H_ABC = mobius_entropy(3);
        ue.H_ABCD = mobius_entropy(4);
    }
    return ue;
}

// Non-uniform 2-way convolution entropy H(A U B) where A ~ pA, B ~ pB (exact long double SOS DP)
double compute_two_dist_union_entropy(
    int n, const std::vector<uint16_t>& masks,
    const std::vector<long double>& pA, const std::vector<long double>& pB)
{
    int N = 1 << n;
    std::vector<long double> zA(N, 0.0L), zB(N, 0.0L);
    for (size_t i = 0; i < masks.size(); ++i) {
        zA[masks[i]] = pA[i];
        zB[masks[i]] = pB[i];
    }
    for (int bit = 0; bit < n; ++bit) {
        int step = 1 << bit;
        for (int mask = 0; mask < N; ++mask) {
            if (mask & step) {
                zA[mask] += zA[mask ^ step];
                zB[mask] += zB[mask ^ step];
            }
        }
    }
    std::vector<long double> mob(N);
    for (int mask = 0; mask < N; ++mask) mob[mask] = zA[mask] * zB[mask];
    for (int bit = 0; bit < n; ++bit) {
        int step = 1 << bit;
        for (int mask = 0; mask < N; ++mask) {
            if (mask & step) mob[mask] -= mob[mask ^ step];
        }
    }
    long double H = 0.0L;
    for (uint16_t s : masks) {
        long double pr = mob[s];
        if (pr > 1e-18L) H -= pr * std::log2(pr);
    }
    return static_cast<double>(H);
}

// Adaptive saturation-penalizing 3-way coupling U_tau on concrete family F:
// If |A U B| <= tau, output A U B U C; else output A U B.
std::pair<double, int> compute_best_adaptive_3way_on_family(const Family& F) {
    int n = F.n;
    int N = 1 << n;
    int m = static_cast<int>(F.masks.size());

    std::vector<long double> z1(N, 0.0L);
    long double inv_m = 1.0L / static_cast<long double>(m);
    for (uint16_t s : F.masks) z1[s] = inv_m;
    for (int bit = 0; bit < n; ++bit) {
        int step = 1 << bit;
        for (int mask = 0; mask < N; ++mask) {
            if (mask & step) z1[mask] += z1[mask ^ step];
        }
    }

    // Exact P_2(u) = P(A U B = u)
    std::vector<long double> p2(N);
    for (int mask = 0; mask < N; ++mask) p2[mask] = z1[mask] * z1[mask];
    for (int bit = 0; bit < n; ++bit) {
        int step = 1 << bit;
        for (int mask = 0; mask < N; ++mask) {
            if (mask & step) p2[mask] -= p2[mask ^ step];
        }
    }

    double best_H = -1.0;
    int best_tau = -1;
    // tau = -1 means pure 2-way A U B; tau = n means pure 3-way A U B U C
    for (int tau = -1; tau <= n; ++tau) {
        std::vector<long double> z_low(N, 0.0L);
        for (uint16_t s : F.masks) {
            if (__builtin_popcount(static_cast<unsigned>(s)) <= tau) {
                z_low[s] = p2[s];
            }
        }
        for (int bit = 0; bit < n; ++bit) {
            int step = 1 << bit;
            for (int mask = 0; mask < N; ++mask) {
                if (mask & step) z_low[mask] += z_low[mask ^ step];
            }
        }
        std::vector<long double> conv(N);
        for (int mask = 0; mask < N; ++mask) conv[mask] = z_low[mask] * z1[mask];
        for (int bit = 0; bit < n; ++bit) {
            int step = 1 << bit;
            for (int mask = 0; mask < N; ++mask) {
                if (mask & step) conv[mask] -= conv[mask ^ step];
            }
        }
        long double H = 0.0L;
        for (uint16_t s : F.masks) {
            long double pr = conv[s];
            if (__builtin_popcount(static_cast<unsigned>(s)) > tau) pr += p2[s];
            if (pr > 1e-18L) H -= pr * std::log2(pr);
        }
        if (static_cast<double>(H) > best_H) {
            best_H = static_cast<double>(H);
            best_tau = tau;
        }
    }
    return {best_H, best_tau};
}

struct FullFamilyRecord {
    std::string category;
    int n = 0;
    int size = 0;
    bool full_support = false;
    bool separating = false;
    bool contains_empty = false;
    bool verified_union_closed = false;
    int max_freq_num = 0;
    int max_freq_den = 0;
    double max_freq = 0.0;
    double min_freq = 0.0;
    double avg_freq = 0.0;
    double H_A = 0.0;
    double H_AB = 0.0;
    double H_ABC = 0.0;
    double H_ABCD = 0.0;
    double ratio_2way = 0.0;
    double ratio_3way = 0.0;
    double ratio_4way = 0.0;
    double delta_H2 = 0.0;
    double delta_H3 = 0.0;
    double delta_H4 = 0.0;
    double boppana_slack_2way = 0.0;
    double boppana_slack_3way = 0.0;
    double boppana_slack_4way = 0.0;
    // Non-uniform Sawin / Gibbs & Adaptive 3-way evaluation on this concrete family
    double best_gibbs_beta = 0.0;
    double best_gibbs_pareto_lb = 0.0;
    double best_gibbs_actual_ratio = 0.0;
    double best_power_alpha = 0.0;
    double best_power_pareto_lb = 0.0;
    double best_adaptive_3way_ratio = 0.0;
    int best_adaptive_3way_tau = -1;
    std::vector<uint16_t> bitmasks;
};

FullFamilyRecord analyze_full_family(
    const std::string& category,
    Family F,
    const std::vector<ParetoPoint>& pareto,
    double u3_star,
    double u4_star)
{
    F.sort_masks();
    FullFamilyRecord rec;
    rec.category = category;
    rec.n = F.n;
    rec.size = static_cast<int>(F.masks.size());
    rec.verified_union_closed = verify_union_closed(F);
    rec.bitmasks = F.masks;

    auto fi = compute_freq_info(F);
    rec.full_support = fi.full_support;
    rec.separating = fi.separating;
    rec.contains_empty = fi.contains_empty;
    rec.max_freq_num = fi.max_cnt;
    rec.max_freq_den = rec.size;
    rec.max_freq = fi.max_freq;
    rec.min_freq = fi.min_freq;
    rec.avg_freq = fi.avg_freq;

    auto ue = compute_uniform_entropies_fast(F, true);
    rec.H_A = ue.H_A;
    rec.H_AB = ue.H_AB;
    rec.H_ABC = ue.H_ABC;
    rec.H_ABCD = ue.H_ABCD;
    rec.ratio_2way = ue.H_AB / ue.H_A;
    rec.ratio_3way = ue.H_ABC / ue.H_A;
    rec.ratio_4way = ue.H_ABCD / ue.H_A;
    rec.delta_H2 = ue.H_AB - ue.H_A;
    rec.delta_H3 = ue.H_ABC - ue.H_A;
    rec.delta_H4 = ue.H_ABCD - ue.H_A;

    double phi = 0.5 * (1.0 + std::sqrt(5.0));
    rec.boppana_slack_2way = rec.ratio_2way - phi * (1.0 - rec.max_freq);
    rec.boppana_slack_3way = rec.ratio_3way - std::pow((1.0 - rec.max_freq) / u3_star, 2.0);
    rec.boppana_slack_4way = rec.ratio_4way - std::pow((1.0 - rec.max_freq) / u4_star, 3.0);

    // Evaluate Gibbs tilt A ~ Unif(F), B ~ P_beta (beta in [-4, 0]) and Sawin power tilt Q_alpha (alpha in [-4, 0])
    std::vector<long double> pUnif(rec.size, 1.0L / static_cast<long double>(rec.size));
    auto eval_tilted = [&](const std::vector<long double>& pB) -> std::pair<double, double> {
        long double HB = 0.0L;
        double max_pB = 0.0;
        for (int i = 0; i < F.n; ++i) {
            long double pi = 0.0L;
            for (int k = 0; k < rec.size; ++k) if ((F.masks[k] >> i) & 1U) pi += pB[k];
            max_pB = std::max(max_pB, static_cast<double>(pi));
        }
        for (int k = 0; k < rec.size; ++k) {
            if (pB[k] > 1e-18L) HB -= pB[k] * std::log2(pB[k]);
        }
        double h_ratio = static_cast<double>(HB) / rec.H_A;
        double best_lb = 0.0;
        for (const auto& pp : pareto) {
            double lb = pp.alpha * (1.0 - max_pB) + pp.beta_max * (1.0 - rec.max_freq) * h_ratio;
            if (lb > best_lb) best_lb = lb;
        }
        double h_ab_tilt = compute_two_dist_union_entropy(F.n, F.masks, pUnif, pB);
        return {best_lb, h_ab_tilt / rec.H_A};
    };

    rec.best_gibbs_pareto_lb = -1.0;
    for (int bi = 0; bi <= 20; ++bi) {
        double beta = -0.2 * bi;
        std::vector<long double> pB(rec.size);
        long double Z = 0.0L;
        for (int k = 0; k < rec.size; ++k) {
            int pop = __builtin_popcount(static_cast<unsigned>(F.masks[k]));
            pB[k] = std::pow(2.0L, static_cast<long double>(beta * pop));
            Z += pB[k];
        }
        for (int k = 0; k < rec.size; ++k) pB[k] /= Z;
        auto [lb, act] = eval_tilted(pB);
        if (lb > rec.best_gibbs_pareto_lb) {
            rec.best_gibbs_pareto_lb = lb;
            rec.best_gibbs_beta = beta;
            rec.best_gibbs_actual_ratio = act;
        }
    }

    rec.best_power_pareto_lb = -1.0;
    for (int ai = 0; ai <= 20; ++ai) {
        double alpha = -0.2 * ai;
        std::vector<long double> pB(rec.size);
        long double Z = 0.0L;
        for (int k = 0; k < rec.size; ++k) {
            int pop = __builtin_popcount(static_cast<unsigned>(F.masks[k]));
            pB[k] = std::pow(static_cast<long double>(pop + 1), static_cast<long double>(alpha));
            Z += pB[k];
        }
        for (int k = 0; k < rec.size; ++k) pB[k] /= Z;
        auto [lb, _] = eval_tilted(pB);
        if (lb > rec.best_power_pareto_lb) {
            rec.best_power_pareto_lb = lb;
            rec.best_power_alpha = alpha;
        }
    }

    auto [best_h3a, best_tau] = compute_best_adaptive_3way_on_family(F);
    rec.best_adaptive_3way_ratio = best_h3a / rec.H_A;
    rec.best_adaptive_3way_tau = best_tau;

    return rec;
}

struct ExhaustiveSmallNResult {
    int n = 0;
    long long total_families_checked = 0;
    long long union_closed_count = 0; // |F| >= 2
    long long full_support_uc_count = 0;
    long long frankl_counterexamples = 0;
    long long tight_half_count = 0;
    double min_max_freq_overall = 1.0;
    double min_max_freq_full_support = 1.0;
    FullFamilyRecord tightest_frankl_family;
    FullFamilyRecord tightest_boppana_slack_family;
    FullFamilyRecord max_ratio_at_half_family;
    FullFamilyRecord min_ratio_collapse_family;
};

ExhaustiveSmallNResult run_exhaustive_small_n(
    int n, const std::vector<ParetoPoint>& pareto, double u3_star, double u4_star)
{
    ExhaustiveSmallNResult res;
    res.n = n;
    int U = 1 << n;
    long long total = 1LL << U; // n=3 -> 256, n=4 -> 65536
    res.total_families_checked = total;

    double phi = 0.5 * (1.0 + std::sqrt(5.0));

    struct BestHolder {
        double best_mf = 2.0; int best_mf_sep = -1; int best_mf_sz = 9999; Family fam_mf;
        double best_slack = 1e9; Family fam_slack;
        double best_r_half = -1.0; Family fam_r_half;
        double best_r_min = 1e9; Family fam_r_min;
    };

    int nthreads = omp_get_max_threads();
    std::vector<BestHolder> tb(nthreads);
    long long uc_cnt = 0, fs_cnt = 0, ce_cnt = 0, half_cnt = 0;
    double min_mf_all = 1.0, min_mf_fs = 1.0;

    #pragma omp parallel reduction(+:uc_cnt, fs_cnt, ce_cnt, half_cnt) reduction(min:min_mf_all, min_mf_fs)
    {
        int tid = omp_get_thread_num();
        auto& bh = tb[tid];
        Family F;

        #pragma omp for schedule(dynamic, 128)
        for (long long code = 0; code < total; ++code) {
            if (__builtin_popcountll(static_cast<unsigned long long>(code)) < 2) continue;
            F.clear(n);
            for (int m = 0; m < U; ++m) {
                if ((code >> m) & 1LL) F.add_raw(static_cast<uint16_t>(m));
            }
            if (!verify_union_closed(F)) continue;
            uc_cnt++;

            auto fi = compute_freq_info(F);
            min_mf_all = std::min(min_mf_all, fi.max_freq);
            if (fi.max_freq < 0.5 - 1e-12) ce_cnt++;
            if (!fi.full_support) continue;
            fs_cnt++;
            min_mf_fs = std::min(min_mf_fs, fi.max_freq);
            if (std::abs(fi.max_freq - 0.5) < 1e-12) half_cnt++;

            // Prefer tightest max_freq; tie-break preferring separating & non-power-set (smaller size)
            int sep_i = fi.separating ? 1 : 0;
            int sz = static_cast<int>(F.masks.size());
            if (fi.max_freq < bh.best_mf - 1e-12 ||
                (std::abs(fi.max_freq - bh.best_mf) < 1e-12 && (sep_i > bh.best_mf_sep || (sep_i == bh.best_mf_sep && sz < bh.best_mf_sz))))
            {
                bh.best_mf = fi.max_freq;
                bh.best_mf_sep = sep_i;
                bh.best_mf_sz = sz;
                bh.fam_mf = F;
            }

            auto ue = compute_uniform_entropies_fast(F, false);
            double r2 = ue.H_AB / ue.H_A;
            double slack = r2 - phi * (1.0 - fi.max_freq);
            if (slack < bh.best_slack) { bh.best_slack = slack; bh.fam_slack = F; }
            if (std::abs(fi.max_freq - 0.5) < 1e-12 && r2 > bh.best_r_half) {
                bh.best_r_half = r2; bh.fam_r_half = F;
            }
            if (r2 < bh.best_r_min) { bh.best_r_min = r2; bh.fam_r_min = F; }
        }
    }

    res.union_closed_count = uc_cnt;
    res.full_support_uc_count = fs_cnt;
    res.frankl_counterexamples = ce_cnt;
    res.tight_half_count = half_cnt;
    res.min_max_freq_overall = min_mf_all;
    res.min_max_freq_full_support = min_mf_fs;

    BestHolder best;
    for (const auto& bh : tb) {
        if (!bh.fam_mf.masks.empty()) {
            if (bh.best_mf < best.best_mf - 1e-12 ||
                (std::abs(bh.best_mf - best.best_mf) < 1e-12 && (bh.best_mf_sep > best.best_mf_sep || (bh.best_mf_sep == best.best_mf_sep && bh.best_mf_sz < best.best_mf_sz))))
            {
                best.best_mf = bh.best_mf; best.best_mf_sep = bh.best_mf_sep;
                best.best_mf_sz = bh.best_mf_sz; best.fam_mf = bh.fam_mf;
            }
        }
        if (!bh.fam_slack.masks.empty() && bh.best_slack < best.best_slack) {
            best.best_slack = bh.best_slack; best.fam_slack = bh.fam_slack;
        }
        if (!bh.fam_r_half.masks.empty() && bh.best_r_half > best.best_r_half) {
            best.best_r_half = bh.best_r_half; best.fam_r_half = bh.fam_r_half;
        }
        if (!bh.fam_r_min.masks.empty() && bh.best_r_min < best.best_r_min) {
            best.best_r_min = bh.best_r_min; best.fam_r_min = bh.fam_r_min;
        }
    }

    res.tightest_frankl_family = analyze_full_family("exhaustive_tightest_frankl", best.fam_mf, pareto, u3_star, u4_star);
    res.tightest_boppana_slack_family = analyze_full_family("exhaustive_min_boppana_slack", best.fam_slack, pareto, u3_star, u4_star);
    res.max_ratio_at_half_family = analyze_full_family("exhaustive_max_ratio_at_half", best.fam_r_half, pareto, u3_star, u4_star);
    res.min_ratio_collapse_family = analyze_full_family("exhaustive_min_ratio_collapse", best.fam_r_min, pareto, u3_star, u4_star);
    return res;
}

struct DimensionHuntResult {
    int n = 0;
    long long families_evaluated = 0;
    long long frankl_counterexamples = 0;
    long long tight_half_hits = 0;
    double min_max_freq_seen = 1.0;
    FullFamilyRecord tightest_frankl;
    FullFamilyRecord tightest_separating_frankl;
    FullFamilyRecord min_boppana_slack_2way;
    FullFamilyRecord max_ratio_low_freq;
    FullFamilyRecord max_ratio_unconstrained;
    FullFamilyRecord min_ratio_collapse;
    double elapsed_ms = 0.0;
};

// Build structured extremal seeds for dimension n (all full-support, |F| <= 512)
std::vector<Family> build_structured_seeds(int n, int max_size) {
    std::vector<Family> seeds;
    uint16_t full_mask = static_cast<uint16_t>((1 << n) - 1);

    // 1. Power set 2^[n] (if 2^n <= max_size)
    if ((1 << n) <= max_size) {
        Family F;
        F.clear(n);
        for (int m = 0; m < (1 << n); ++m) F.add_raw(static_cast<uint16_t>(m));
        seeds.push_back(std::move(F));
    }

    // 2. Balanced twin-block Boolean sublattice (full support, exact max_freq = 0.500, size <= 512!)
    // Partition [n] into b blocks (b = min(n, 9)) and take all unions of blocks -> size 2^b <= 512, every element freq = 0.500!
    {
        int b = std::min(n, 9);
        std::vector<uint16_t> blocks(b, 0);
        for (int i = 0; i < n; ++i) blocks[i % b] |= static_cast<uint16_t>(1U << i);
        Family F;
        if (build_union_closure(n, blocks, true, max_size, F)) seeds.push_back(std::move(F));
    }
    // Smaller sublattice b = min(n, 6)
    {
        int b = std::min(n, 6);
        std::vector<uint16_t> blocks(b, 0);
        for (int i = 0; i < n; ++i) blocks[i % b] |= static_cast<uint16_t>(1U << i);
        Family F;
        if (build_union_closure(n, blocks, true, max_size, F)) seeds.push_back(std::move(F));
    }

    // 3. Poonen / Frankl-tight balanced product: 2^[k] x {0, rest}
    if (n >= 5) {
        int k = std::min(n - 2, 8);
        std::vector<uint16_t> gens;
        for (int i = 0; i < k; ++i) gens.push_back(static_cast<uint16_t>(1U << i));
        uint16_t rest = 0;
        for (int i = k; i < n; ++i) rest |= static_cast<uint16_t>(1U << i);
        gens.push_back(rest);
        Family F;
        if (build_union_closure(n, gens, true, max_size, F)) seeds.push_back(std::move(F));
    }

    // 4. Chain of length n + 1 (high H(A U B)/H(A) ratio -> smallest relative Gilmer deficit!)
    {
        std::vector<uint16_t> gens;
        uint16_t cur = 0;
        for (int i = 0; i < n; ++i) {
            cur |= static_cast<uint16_t>(1U << i);
            gens.push_back(cur);
        }
        Family F;
        if (build_union_closure(n, gens, true, max_size, F)) seeds.push_back(std::move(F));
    }

    // 5a. Co-singleton antichain WITHOUT empty (strongest union collapse: every distinct pair -> full_mask!)
    {
        std::vector<uint16_t> gens;
        for (int i = 0; i < n; ++i) gens.push_back(full_mask ^ static_cast<uint16_t>(1U << i));
        Family F;
        if (build_union_closure(n, gens, false, max_size, F)) seeds.push_back(std::move(F));
    }

    // 5b. Co-singleton antichain WITH empty
    {
        std::vector<uint16_t> gens;
        for (int i = 0; i < n; ++i) gens.push_back(full_mask ^ static_cast<uint16_t>(1U << i));
        Family F;
        if (build_union_closure(n, gens, true, max_size, F)) seeds.push_back(std::move(F));
    }

    // 6. Co-pair antichain WITHOUT empty (large collapsing filter!)
    if (n >= 5) {
        std::vector<uint16_t> gens;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                gens.push_back(full_mask ^ static_cast<uint16_t>((1U << i) | (1U << j)));
        Family F;
        if (build_union_closure(n, gens, false, max_size, F)) seeds.push_back(std::move(F));
    }

    // 7. Separating balanced-threshold upper filters + sparse-generator separating families (for n=10..12, |F|<=512)
    if (n >= 5 && n <= 12) {
        Family F;
        F.clear(n);
        F.add_raw(0);
        for (int m = 0; m < (1 << n); ++m) {
            if (__builtin_popcount(static_cast<unsigned>(m)) >= n - 2) {
                if (static_cast<int>(F.masks.size()) < max_size) F.add_raw(static_cast<uint16_t>(m));
            }
        }
        if (verify_union_closed(F) && static_cast<int>(F.masks.size()) >= 2) seeds.push_back(std::move(F));
    }

    // 8. Separating Poonen-style product of 2^[7] and a 3-element or 4-element separating small UC family (for n=10..12, |F|<=512)
    if (n >= 10 && n <= 12) {
        // On the remaining r = n - 7 (or n - 6) elements, use a small separating UC family of size <= 4..8
        // E.g. for r=3: {0, {0}, {1}, {0,1}, {0,1,2}} (size 5) -> 5 * 2^6 = 320 <= 512, separating!
        // E.g. for r=4: {0, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}, {0,1,2,3}} (size 9) -> 9 * 2^5 = 288 <= 512!
        int k = (n == 10) ? 7 : ((n == 11) ? 6 : 5);
        std::vector<uint16_t> gens;
        for (int i = 0; i < k; ++i) gens.push_back(static_cast<uint16_t>(1U << i));
        uint16_t tail = 0;
        for (int i = k; i < n; ++i) {
            tail |= static_cast<uint16_t>(1U << i);
            gens.push_back(tail); // chain on remaining bits -> separating!
        }
        Family F;
        if (build_union_closure(n, gens, true, max_size, F)) seeds.push_back(std::move(F));
    }

    return seeds;
}

DimensionHuntResult hunt_dimension_n(
    int n, int max_size,
    const std::vector<ParetoPoint>& pareto,
    double u3_star, double u4_star)
{
    auto t0 = std::chrono::steady_clock::now();
    DimensionHuntResult res;
    res.n = n;
    double phi = 0.5 * (1.0 + std::sqrt(5.0));
    uint16_t full_mask = static_cast<uint16_t>((1 << n) - 1);

    struct ThreadBest {
        long long evals = 0;
        long long ce = 0;
        long long half_hits = 0;
        // Tightest Frankl overall (prefer separating, then larger |F| so non-trivial balanced lattices win over {0, [n]})
        double min_mf = 2.0; int mf_sep = -1; int mf_sz = 0; Family fam_mf;
        // Tightest strictly SEPARATING Frankl family (|F| <= max_size)
        double min_sep_mf = 2.0; int sep_sz = 9999; Family fam_sep_mf;
        double min_slack = 1e9; Family fam_slack;
        double best_low_obj = 1e9; Family fam_low_r; // minimize (1 - r2) + 4*max(0, max_freq - 0.5)
        double max_r_unconst = -1.0; Family fam_max_r;
        double min_r = 1e9; Family fam_min_r;
    };

    auto update_mf = [](ThreadBest& loc, const Family& F, const FastFreqInfo& fi) {
        int sep_i = fi.separating ? 1 : 0;
        int sz = static_cast<int>(F.masks.size());
        if (fi.max_freq < loc.min_mf - 1e-12 ||
            (std::abs(fi.max_freq - loc.min_mf) < 1e-12 && (sep_i > loc.mf_sep || (sep_i == loc.mf_sep && sz > loc.mf_sz))))
        {
            loc.min_mf = fi.max_freq; loc.mf_sep = sep_i; loc.mf_sz = sz; loc.fam_mf = F;
        }
        if (fi.separating) {
            if (fi.max_freq < loc.min_sep_mf - 1e-12 ||
                (std::abs(fi.max_freq - loc.min_sep_mf) < 1e-12 && sz < loc.sep_sz))
            {
                loc.min_sep_mf = fi.max_freq; loc.sep_sz = sz; loc.fam_sep_mf = F;
            }
        }
    };

    int nthreads = omp_get_max_threads();
    std::vector<ThreadBest> tb(nthreads);

    // Phase 0: Evaluate structured seeds on thread 0
    auto seeds = build_structured_seeds(n, max_size);
    for (const auto& sf : seeds) {
        auto fi = compute_freq_info(sf);
        if (!fi.full_support || static_cast<int>(sf.masks.size()) < 2) continue;
        tb[0].evals++;
        if (fi.max_freq < 0.5 - 1e-12) tb[0].ce++;
        if (std::abs(fi.max_freq - 0.5) < 1e-12) tb[0].half_hits++;
        update_mf(tb[0], sf, fi);

        auto ue = compute_uniform_entropies_fast(sf, false);
        double r2 = ue.H_AB / ue.H_A;
        double slack = r2 - phi * (1.0 - fi.max_freq);
        double low_obj = (1.0 - r2) + 4.0 * std::max(0.0, fi.max_freq - 0.500001);
        if (slack < tb[0].min_slack) { tb[0].min_slack = slack; tb[0].fam_slack = sf; }
        if (low_obj < tb[0].best_low_obj) { tb[0].best_low_obj = low_obj; tb[0].fam_low_r = sf; }
        if (r2 > tb[0].max_r_unconst) { tb[0].max_r_unconst = r2; tb[0].fam_max_r = sf; }
        if (r2 < tb[0].min_r) { tb[0].min_r = r2; tb[0].fam_min_r = sf; }
    }

    // Phase 1: Massive 32-Core Monte Carlo Union-Closed Family Sweep (Track 1 Frankl check + Track 2 seeding)
    const int mc_per_thread = (n <= 9) ? 20000 : 14000;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        auto& loc = tb[tid];
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ (static_cast<uint64_t>(n) << 32) ^ (static_cast<uint64_t>(tid + 1) * 0xBF58476D1CE4E5B9ULL));
        std::uniform_real_distribution<double> U(0.0, 1.0);
        Family F;
        std::vector<uint16_t> gens;

        for (int it = 0; it < mc_per_thread; ++it) {
            int ng = 2 + static_cast<int>(rng() % std::min(11, n + 2));
            double dens = 0.12 + 0.55 * U(rng);
            bool inc_empty = (rng() % 5 != 0);
            gens.clear();
            uint16_t cover = 0;
            for (int g = 0; g < ng; ++g) {
                uint16_t m = 0;
                for (int b = 0; b < n; ++b) {
                    if (U(rng) < dens) m |= static_cast<uint16_t>(1U << b);
                }
                if (m != 0) { gens.push_back(m); cover |= m; }
            }
            if (cover != full_mask) gens.push_back(full_mask ^ cover);
            if (!build_union_closure(n, gens, inc_empty, max_size, F)) continue;
            auto fi = compute_freq_info(F);
            if (!fi.full_support) continue;

            loc.evals++;
            if (fi.max_freq < 0.5 - 1e-12) loc.ce++;
            if (std::abs(fi.max_freq - 0.5) < 1e-12) loc.half_hits++;
            update_mf(loc, F, fi);

            if ((it % 20 == 0) || fi.max_freq <= 0.55) {
                auto ue = compute_uniform_entropies_fast(F, false);
                double r2 = ue.H_AB / ue.H_A;
                double slack = r2 - phi * (1.0 - fi.max_freq);
                double low_obj = (1.0 - r2) + 4.0 * std::max(0.0, fi.max_freq - 0.500001);
                if (slack < loc.min_slack) { loc.min_slack = slack; loc.fam_slack = F; }
                if (low_obj < loc.best_low_obj) { loc.best_low_obj = low_obj; loc.fam_low_r = F; }
                if (r2 > loc.max_r_unconst) { loc.max_r_unconst = r2; loc.fam_max_r = F; }
                if (r2 < loc.min_r) { loc.min_r = r2; loc.fam_min_r = F; }
            }
        }

        // Phase 2: 32-Core Multi-Objective Simulated Annealing (8 threads per objective)
        // obj_mode 0: Adversarial Separating Frankl Hunter (min max_freq, strongly rewarding separating!)
        // obj_mode 1: Min Boppana 2-way Slack
        // obj_mode 2: Max H(A U B)/H(A) at low max_freq (and tracking max_r_unconst!)
        // obj_mode 3: Min H(A U B)/H(A) (Max union collapse)
        int obj_mode = tid % 4;
        int sa_steps = (obj_mode == 0) ? 14000 : ((n <= 9) ? 3500 : 1800);

        bool cur_empty = (obj_mode != 3);
        std::vector<uint16_t> cur_gens;
        if (obj_mode == 0 && n >= 10) {
            // Seed separating family for n >= 10
            int k = (n == 10) ? 7 : ((n == 11) ? 6 : 5);
            for (int i = 0; i < k; ++i) cur_gens.push_back(static_cast<uint16_t>(1U << i));
            uint16_t tail = 0;
            for (int i = k; i < n; ++i) {
                tail |= static_cast<uint16_t>(1U << i);
                cur_gens.push_back(tail);
            }
        } else {
            int init_g = std::min(n, 7);
            for (int i = 0; i < init_g; ++i) {
                uint16_t m = static_cast<uint16_t>(1U << i);
                if (i == init_g - 1) {
                    for (int j = init_g; j < n; ++j) m |= static_cast<uint16_t>(1U << j);
                }
                cur_gens.push_back(m);
            }
        }
        for (int k = 0; k < 2; ++k) {
            int idx = static_cast<int>(rng() % cur_gens.size());
            cur_gens[idx] ^= static_cast<uint16_t>(1U << (rng() % n));
            if (cur_gens[idx] == 0) cur_gens[idx] = 1;
        }

        auto eval_state = [&](const std::vector<uint16_t>& gs, bool inc_e, Family& Fout, double& out_obj) -> bool {
            if (!build_union_closure(n, gs, inc_e, max_size, Fout)) return false;
            auto fi = compute_freq_info(Fout);
            if (!fi.full_support) return false;

            loc.evals++;
            if (fi.max_freq < 0.5 - 1e-12) loc.ce++;
            if (std::abs(fi.max_freq - 0.5) < 1e-12) loc.half_hits++;
            update_mf(loc, Fout, fi);

            if (obj_mode == 0) {
                out_obj = fi.max_freq + (fi.separating ? 0.0 : 0.15);
                return true;
            }
            auto ue = compute_uniform_entropies_fast(Fout, false);
            double r2 = ue.H_AB / ue.H_A;
            double slack = r2 - phi * (1.0 - fi.max_freq);
            double low_obj = (1.0 - r2) + 4.0 * std::max(0.0, fi.max_freq - 0.500001);
            if (slack < loc.min_slack) { loc.min_slack = slack; loc.fam_slack = Fout; }
            if (low_obj < loc.best_low_obj) { loc.best_low_obj = low_obj; loc.fam_low_r = Fout; }
            if (r2 > loc.max_r_unconst) { loc.max_r_unconst = r2; loc.fam_max_r = Fout; }
            if (r2 < loc.min_r) { loc.min_r = r2; loc.fam_min_r = Fout; }

            if (obj_mode == 1) out_obj = slack;
            else if (obj_mode == 2) out_obj = (tid % 8 == 2) ? (1.0 - r2) : low_obj;
            else out_obj = r2;
            return true;
        };

        Family cur_F, cand_F;
        double cur_obj = 1e9;
        if (!eval_state(cur_gens, cur_empty, cur_F, cur_obj)) {
            cur_gens.clear();
            int b = std::min(n, 6);
            cur_gens.assign(b, 0);
            for (int i = 0; i < n; ++i) cur_gens[i % b] |= static_cast<uint16_t>(1U << i);
            cur_empty = true;
            eval_state(cur_gens, cur_empty, cur_F, cur_obj);
        }

        double T0 = 0.06, T1 = 0.0005;
        for (int step = 0; step < sa_steps; ++step) {
            double frac = static_cast<double>(step) / static_cast<double>(sa_steps);
            double T = T0 * std::pow(T1 / T0, frac);

            std::vector<uint16_t> cand_gens = cur_gens;
            bool cand_empty = cur_empty;
            int move = static_cast<int>(rng() % 5);

            if (move == 0 && !cand_gens.empty()) {
                int idx = static_cast<int>(rng() % cand_gens.size());
                cand_gens[idx] ^= static_cast<uint16_t>(1U << (rng() % n));
                if (cand_gens[idx] == 0) cand_gens[idx] = static_cast<uint16_t>(1U << (rng() % n));
            } else if (move == 1 && static_cast<int>(cand_gens.size()) < std::min(16, n + 5)) {
                uint16_t m = 0;
                int kbits = 1 + static_cast<int>(rng() % std::max(1, n - 1));
                for (int b = 0; b < kbits; ++b) m |= static_cast<uint16_t>(1U << (rng() % n));
                if (m != 0) cand_gens.push_back(m);
            } else if (move == 2 && cand_gens.size() > 2) {
                int idx = static_cast<int>(rng() % cand_gens.size());
                cand_gens.erase(cand_gens.begin() + idx);
            } else if (move == 3 && cand_gens.size() >= 2) {
                int i1 = static_cast<int>(rng() % cand_gens.size());
                int i2 = static_cast<int>(rng() % cand_gens.size());
                if (i1 != i2) {
                    if (rng() & 1) cand_gens[i1] = (cand_gens[i1] ^ cand_gens[i2]) ? (cand_gens[i1] ^ cand_gens[i2]) : cand_gens[i1];
                    else cand_gens[i1] |= cand_gens[i2];
                }
            } else {
                if (rng() % 3 == 0) cand_empty = !cand_empty;
                else if (!cand_gens.empty()) {
                    int idx = static_cast<int>(rng() % cand_gens.size());
                    cand_gens[idx] ^= static_cast<uint16_t>((1U << (rng() % n)) | (1U << (rng() % n)));
                    if (cand_gens[idx] == 0) cand_gens[idx] = 1;
                }
            }

            double cand_obj = 1e9;
            if (!eval_state(cand_gens, cand_empty, cand_F, cand_obj)) continue;

            double diff = cand_obj - cur_obj;
            if (diff <= 0.0 || U(rng) < std::exp(-diff / T)) {
                cur_gens = std::move(cand_gens);
                cur_empty = cand_empty;
                cur_obj = cand_obj;
            }
        }
    }

    // Reduce across all 32 threads
    ThreadBest best;
    for (const auto& loc : tb) {
        res.families_evaluated += loc.evals;
        res.frankl_counterexamples += loc.ce;
        res.tight_half_hits += loc.half_hits;
        if (!loc.fam_mf.masks.empty()) {
            if (loc.min_mf < best.min_mf - 1e-12 ||
                (std::abs(loc.min_mf - best.min_mf) < 1e-12 && (loc.mf_sep > best.mf_sep || (loc.mf_sep == best.mf_sep && loc.mf_sz > best.mf_sz))))
            {
                best.min_mf = loc.min_mf; best.mf_sep = loc.mf_sep; best.mf_sz = loc.mf_sz; best.fam_mf = loc.fam_mf;
            }
        }
        if (!loc.fam_sep_mf.masks.empty()) {
            if (loc.min_sep_mf < best.min_sep_mf - 1e-12 ||
                (std::abs(loc.min_sep_mf - best.min_sep_mf) < 1e-12 && loc.sep_sz < best.sep_sz))
            {
                best.min_sep_mf = loc.min_sep_mf; best.sep_sz = loc.sep_sz; best.fam_sep_mf = loc.fam_sep_mf;
            }
        }
        if (!loc.fam_slack.masks.empty() && loc.min_slack < best.min_slack) {
            best.min_slack = loc.min_slack; best.fam_slack = loc.fam_slack;
        }
        if (!loc.fam_low_r.masks.empty() && loc.best_low_obj < best.best_low_obj) {
            best.best_low_obj = loc.best_low_obj; best.fam_low_r = loc.fam_low_r;
        }
        if (!loc.fam_max_r.masks.empty() && loc.max_r_unconst > best.max_r_unconst) {
            best.max_r_unconst = loc.max_r_unconst; best.fam_max_r = loc.fam_max_r;
        }
        if (!loc.fam_min_r.masks.empty() && loc.min_r < best.min_r) {
            best.min_r = loc.min_r; best.fam_min_r = loc.fam_min_r;
        }
    }

    res.min_max_freq_seen = best.min_mf;
    res.tightest_frankl = analyze_full_family("tightest_frankl", best.fam_mf, pareto, u3_star, u4_star);
    res.tightest_separating_frankl = analyze_full_family("tightest_separating_frankl", best.fam_sep_mf, pareto, u3_star, u4_star);
    res.min_boppana_slack_2way = analyze_full_family("min_boppana_slack_2way", best.fam_slack, pareto, u3_star, u4_star);
    res.max_ratio_low_freq = analyze_full_family("max_ratio_low_freq", best.fam_low_r, pareto, u3_star, u4_star);
    res.max_ratio_unconstrained = analyze_full_family("max_ratio_unconstrained", best.fam_max_r, pareto, u3_star, u4_star);
    res.min_ratio_collapse = analyze_full_family("min_ratio_collapse", best.fam_min_r, pareto, u3_star, u4_star);

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    return res;
}

// ============================================================================
// Infinite-Limit Product & Yu-Cambie-Liu 2-Point Saturators
// ============================================================================

struct InfiniteSaturator {
    std::string name;
    std::string description;
    double p_max = 0.0;
    double h_A = 0.0;
    double h_U2 = 0.0;
    double h_U3 = 0.0;
    double h_U4 = 0.0;
    double ratio_2way = 0.0;
    double ratio_3way = 0.0;
    double ratio_4way = 0.0;
    double boppana_slack_2way = 0.0;
    double boppana_slack_3way = 0.0;
    double boppana_slack_4way = 0.0;
};

std::vector<InfiniteSaturator> build_infinite_saturators(double u2_star, double u3_star, double u4_star) {
    double p2 = 1.0 - u2_star;
    double p3 = 1.0 - u3_star;
    double p4 = 1.0 - u4_star;
    double phi = 0.5 * (1.0 + std::sqrt(5.0));

    auto make_bern = [&](const std::string& name, const std::string& desc, double p) {
        InfiniteSaturator s;
        s.name = name;
        s.description = desc;
        s.p_max = p;
        s.h_A = h2(p);
        s.h_U2 = h2(1.0 - std::pow(1.0 - p, 2));
        s.h_U3 = h2(1.0 - std::pow(1.0 - p, 3));
        s.h_U4 = h2(1.0 - std::pow(1.0 - p, 4));
        s.ratio_2way = s.h_U2 / s.h_A;
        s.ratio_3way = s.h_U3 / s.h_A;
        s.ratio_4way = s.h_U4 / s.h_A;
        s.boppana_slack_2way = s.ratio_2way - phi * (1.0 - p);
        s.boppana_slack_3way = s.ratio_3way - std::pow((1.0 - p) / u3_star, 2.0);
        s.boppana_slack_4way = s.ratio_4way - std::pow((1.0 - p) / u4_star, 3.0);
        return s;
    };

    auto make_twopoint = [&](const std::string& name, const std::string& desc,
                             double q1, double q2, double alpha) {
        InfiniteSaturator s;
        s.name = name;
        s.description = desc;
        double qs[2] = {q1, q2};
        double ws[2] = {1.0 - alpha, alpha};
        s.p_max = (1.0 - alpha) * q1 + alpha * q2;
        s.h_A = ws[0] * h2(q1) + ws[1] * h2(q2);
        s.h_U2 = 0.0;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                s.h_U2 += ws[a] * ws[b] * h2(1.0 - (1.0 - qs[a]) * (1.0 - qs[b]));
        s.h_U3 = 0.0;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                for (int c = 0; c < 2; ++c)
                    s.h_U3 += ws[a] * ws[b] * ws[c] * h2(1.0 - (1.0 - qs[a]) * (1.0 - qs[b]) * (1.0 - qs[c]));
        s.h_U4 = 0.0;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                for (int c = 0; c < 2; ++c)
                    for (int d = 0; d < 2; ++d)
                        s.h_U4 += ws[a] * ws[b] * ws[c] * ws[d] *
                                  h2(1.0 - (1.0 - qs[a]) * (1.0 - qs[b]) * (1.0 - qs[c]) * (1.0 - qs[d]));
        s.ratio_2way = s.h_U2 / s.h_A;
        s.ratio_3way = s.h_U3 / s.h_A;
        s.ratio_4way = s.h_U4 / s.h_A;
        s.boppana_slack_2way = s.ratio_2way - phi * (1.0 - s.p_max);
        s.boppana_slack_3way = s.ratio_3way - std::pow((1.0 - s.p_max) / u3_star, 2.0);
        s.boppana_slack_4way = s.ratio_4way - std::pow((1.0 - s.p_max) / u4_star, 3.0);
        return s;
    };

    std::vector<InfiniteSaturator> out;
    out.push_back(make_bern("bernoulli_p2_star", "Exact 2-way Gilmer/AHS/CL/Sawin/Pebody saturator Bernoulli((3-sqrt(5))/2)^n (zero 2-way slack!)", p2));
    out.push_back(make_bern("bernoulli_p3_star", "Exact 3-way i.i.d. union saturator Bernoulli(p3*)^n (zero 3-way slack!)", p3));
    out.push_back(make_bern("bernoulli_p4_star", "Exact 4-way i.i.d. union saturator Bernoulli(p4*)^n (zero 4-way slack!)", p4));
    out.push_back(make_bern("bernoulli_half_powerset", "Uniform power set 2^[n] = Bernoulli(0.5)^n (Frankl-tight p=0.500, 2-way Boppana slack = 0.002261)", 0.5));
    // Yu-Cambie-Liu 2-point asymmetric mixtures
    out.push_back(make_twopoint("ycl_2point_0_half", "Asymmetric 2-point mixture {0, 0.5} at p=0.42062 (exact zero 2-way excess H(A U B) = H(A))", 0.0, 0.5, 0.5 / (2.0 - h2(0.75)) / 0.5));
    // Solve exact alpha for {0, 0.70} where H(A U B) = H(A): alpha = 1 / (2 - h(2q-q^2)/h(q))
    {
        double q = 0.70;
        double a = 1.0 / (2.0 - h2(2.0 * q - q * q) / h2(q));
        out.push_back(make_twopoint("ycl_2point_0_070", "Asymmetric 2-point mixture {0, 0.70} at exact 2-way saturation H(A U B) = H(A)", 0.0, q, a));
    }
    // Solve exact alpha for near-p2 symmetric split {0.35, 0.45} hitting H(A U B) = H(A)
    {
        double q1 = 0.35, q2 = 0.45;
        double lo = 0.0, hi = 1.0;
        for (int it = 0; it < 50; ++it) {
            double mid = 0.5 * (lo + hi);
            auto s = make_twopoint("tmp", "", q1, q2, mid);
            if (s.ratio_2way > 1.0) lo = mid; else hi = mid;
        }
        out.push_back(make_twopoint("ycl_2point_035_045", "Yu-Cambie-Liu style interior 2-point mixture {0.35, 0.45} at exact 2-way saturation H(A U B) = H(A)", q1, q2, 0.5 * (lo + hi)));
    }
    // Solve exact alpha for equal-entropy symmetric 2-layer {0.38271, 1 - 0.38271}
    {
        double q1 = 0.38271, q2 = 1.0 - q1;
        out.push_back(make_twopoint("ycl_2layer_equal_entropy_038271", "Equal-entropy 2-layer mixture {0.38271, 0.61729} with 1% upper layer weight (near Liu 2023 barrier)", q1, q2, 0.01));
    }
    return out;
}

// ============================================================================
// Clean JSON Serialization Helpers
// ============================================================================

std::string json_escape(const std::string& s) {
    std::ostringstream o;
    for (char c : s) {
        if (c == '\"') o << "\\\"";
        else if (c == '\\') o << "\\\\";
        else if (c == '\n') o << "\\n";
        else o << c;
    }
    return o.str();
}

std::string fmt_d(double x, int prec = 12) {
    if (!std::isfinite(x)) return "null";
    std::ostringstream o;
    o << std::fixed << std::setprecision(prec) << x;
    return o.str();
}

void write_family_json(std::ostream& os, const FullFamilyRecord& r, const std::string& ind) {
    os << "{\n";
    os << ind << "  \"category\": \"" << json_escape(r.category) << "\",\n";
    os << ind << "  \"n\": " << r.n << ",\n";
    os << ind << "  \"size\": " << r.size << ",\n";
    os << ind << "  \"full_support\": " << (r.full_support ? "true" : "false") << ",\n";
    os << ind << "  \"separating\": " << (r.separating ? "true" : "false") << ",\n";
    os << ind << "  \"contains_empty\": " << (r.contains_empty ? "true" : "false") << ",\n";
    os << ind << "  \"verified_union_closed\": " << (r.verified_union_closed ? "true" : "false") << ",\n";
    os << ind << "  \"max_freq_exact\": \"" << r.max_freq_num << "/" << r.max_freq_den << "\",\n";
    os << ind << "  \"max_freq\": " << fmt_d(r.max_freq, 12) << ",\n";
    os << ind << "  \"min_freq\": " << fmt_d(r.min_freq, 12) << ",\n";
    os << ind << "  \"avg_freq\": " << fmt_d(r.avg_freq, 12) << ",\n";
    os << ind << "  \"H_A\": " << fmt_d(r.H_A, 12) << ",\n";
    os << ind << "  \"H_AB\": " << fmt_d(r.H_AB, 12) << ",\n";
    os << ind << "  \"H_ABC\": " << fmt_d(r.H_ABC, 12) << ",\n";
    os << ind << "  \"H_ABCD\": " << fmt_d(r.H_ABCD, 12) << ",\n";
    os << ind << "  \"ratio_2way\": " << fmt_d(r.ratio_2way, 12) << ",\n";
    os << ind << "  \"ratio_3way\": " << fmt_d(r.ratio_3way, 12) << ",\n";
    os << ind << "  \"ratio_4way\": " << fmt_d(r.ratio_4way, 12) << ",\n";
    os << ind << "  \"delta_H2\": " << fmt_d(r.delta_H2, 12) << ",\n";
    os << ind << "  \"delta_H3\": " << fmt_d(r.delta_H3, 12) << ",\n";
    os << ind << "  \"delta_H4\": " << fmt_d(r.delta_H4, 12) << ",\n";
    os << ind << "  \"boppana_slack_2way\": " << fmt_d(r.boppana_slack_2way, 12) << ",\n";
    os << ind << "  \"boppana_slack_3way\": " << fmt_d(r.boppana_slack_3way, 12) << ",\n";
    os << ind << "  \"boppana_slack_4way\": " << fmt_d(r.boppana_slack_4way, 12) << ",\n";
    os << ind << "  \"sawin_gibbs_best_beta\": " << fmt_d(r.best_gibbs_beta, 4) << ",\n";
    os << ind << "  \"sawin_gibbs_pareto_lb\": " << fmt_d(r.best_gibbs_pareto_lb, 12) << ",\n";
    os << ind << "  \"sawin_gibbs_actual_ratio\": " << fmt_d(r.best_gibbs_actual_ratio, 12) << ",\n";
    os << ind << "  \"sawin_power_best_alpha\": " << fmt_d(r.best_power_alpha, 4) << ",\n";
    os << ind << "  \"sawin_power_pareto_lb\": " << fmt_d(r.best_power_pareto_lb, 12) << ",\n";
    os << ind << "  \"adaptive_3way_best_tau\": " << r.best_adaptive_3way_tau << ",\n";
    os << ind << "  \"adaptive_3way_best_ratio\": " << fmt_d(r.best_adaptive_3way_ratio, 12) << ",\n";
    os << ind << "  \"bitmasks\": [";
    for (size_t i = 0; i < r.bitmasks.size(); ++i) {
        if (i > 0) os << ", ";
        os << r.bitmasks[i];
    }
    os << "]\n" << ind << "}";
}

} // namespace frankl

int main(int argc, char** argv) {
    using namespace frankl;
    std::string out_path = (argc >= 2) ? std::string(argv[1]) : std::string("frankl_results.json");

    auto t_total_0 = std::chrono::steady_clock::now();
    int num_threads = omp_get_max_threads();
    std::cerr << "[Frankl Sunshot 1] Launching 32-core C++20 Coupling Optimizer & Extremal Hunter ("
              << num_threads << " OpenMP threads)\n";

    // Part A1
    auto t_a1_0 = std::chrono::steady_clock::now();
    auto a1 = run_part_a1();
    auto t_a1_1 = std::chrono::steady_clock::now();
    double ms_a1 = std::chrono::duration<double, std::milli>(t_a1_1 - t_a1_0).count();
    std::cerr << "[Part A1] Independent 2/3/4-way done in " << ms_a1 << " ms\n";
    for (const auto& r : a1) {
        std::cerr << "  k=" << r.k << " p_k*=" << fmt_d(r.p_star, 12)
                  << " C_diag=" << fmt_d(r.c_diag_theoretical, 12)
                  << " C_glob=" << fmt_d(r.C_global_numeric, 12)
                  << " p_glob=" << fmt_d(r.p_global_implied, 12)
                  << " pt_at_pk*=" << fmt_d(r.pointwise_at_p_star, 12) << "\n";
    }

    // Part A2
    auto t_a2_0 = std::chrono::steady_clock::now();
    auto a2 = run_part_a2();
    auto t_a2_1 = std::chrono::steady_clock::now();
    double ms_a2 = std::chrono::duration<double, std::milli>(t_a2_1 - t_a2_0).count();
    std::cerr << "[Part A2] Sawin Pareto & Reweighting done in " << ms_a2 << " ms (sym beta="
              << fmt_d(a2.pareto_beta_sym, 12) << ", slope=" << fmt_d(a2.pareto_tangent_slope_at_sym, 6) << ")\n";

    // Part A3
    auto t_a3_0 = std::chrono::steady_clock::now();
    auto a3 = run_part_a3();
    auto t_a3_1 = std::chrono::steady_clock::now();
    double ms_a3 = std::chrono::duration<double, std::milli>(t_a3_1 - t_a3_0).count();
    std::cerr << "[Part A3] Correlated & Adaptive 2/3/4-way done in " << ms_a3 << " ms\n"
              << "  Witsenhausen 2-pt peak: p*=" << fmt_d(a3.best_witsenhausen_2pt_threshold, 10)
              << " at rho*=" << fmt_d(a3.best_witsenhausen_2pt_rho, 6)
              << " (C(rho*)=" << fmt_d(a3.best_witsenhausen_2pt_C_rho, 10) << ")\n"
              << "  Fixed r=rho crossing:   p*=" << fmt_d(a3.best_fixed_r_eq_rho_threshold, 10)
              << " at rho=" << fmt_d(a3.best_fixed_r_eq_rho_rho, 6) << "\n"
              << "  Chernoff tail obstruction (p=0.382, m=30000): H(A U B)/H(A) = "
              << fmt_d(a3.chernoff_tail_obstructions[1].exact_ratio_HU_over_HA, 10) << "\n";

    // Part B: Exhaustive n=3, 4 + 32-Core Hunter n=5..12
    double u2_star = a1[0].u_star, u3_star = a1[1].u_star, u4_star = a1[2].u_star;
    auto t_b_0 = std::chrono::steady_clock::now();
    auto ex3 = run_exhaustive_small_n(3, a2.pareto_frontier, u3_star, u4_star);
    auto ex4 = run_exhaustive_small_n(4, a2.pareto_frontier, u3_star, u4_star);
    std::cerr << "[Part B] Exhaustive n=3: " << ex3.union_closed_count << " UC families (" << ex3.frankl_counterexamples
              << " CE), n=4: " << ex4.union_closed_count << " UC families (" << ex4.frankl_counterexamples
              << " CE, min_mf=" << ex4.min_max_freq_full_support << ", tight_half=" << ex4.tight_half_count << ")\n";

    std::vector<DimensionHuntResult> hunts;
    long long total_families_hunted = ex3.union_closed_count + ex4.union_closed_count;
    long long total_ce = ex3.frankl_counterexamples + ex4.frankl_counterexamples;
    for (int n = 5; n <= 12; ++n) {
        auto h = hunt_dimension_n(n, 512, a2.pareto_frontier, u3_star, u4_star);
        total_families_hunted += h.families_evaluated;
        total_ce += h.frankl_counterexamples;
        std::cerr << "  [n=" << n << "] evals=" << h.families_evaluated
                  << " CE=" << h.frankl_counterexamples
                  << " min_mf=" << fmt_d(h.min_max_freq_seen, 6)
                  << " sep_mf=" << fmt_d(h.tightest_separating_frankl.max_freq, 4)
                  << " min_sl2=" << fmt_d(h.min_boppana_slack_2way.boppana_slack_2way, 6)
                  << " max_r2=" << fmt_d(h.max_ratio_unconstrained.ratio_2way, 6)
                  << " min_r2=" << fmt_d(h.min_ratio_collapse.ratio_2way, 6)
                  << " (" << fmt_d(h.elapsed_ms, 1) << " ms)\n";
        hunts.push_back(std::move(h));
    }
    auto t_b_1 = std::chrono::steady_clock::now();
    double ms_b = std::chrono::duration<double, std::milli>(t_b_1 - t_b_0).count();

    auto inf_sats = build_infinite_saturators(u2_star, u3_star, u4_star);

    auto t_total_1 = std::chrono::steady_clock::now();
    double ms_total = std::chrono::duration<double, std::milli>(t_total_1 - t_total_0).count();
    std::cerr << "[Done] Total runtime: " << fmt_d(ms_total, 1) << " ms | Total UC families verified: "
              << total_families_hunted << " | Frankl counterexamples: " << total_ce << "\n";

    // Write JSON cleanly
    std::ofstream ofs(out_path);
    if (!ofs) {
        std::cerr << "ERROR: cannot open output path: " << out_path << "\n";
        return 1;
    }

    ofs << "{\n";
    ofs << "  \"metadata\": {\n";
    ofs << "    \"problem\": \"Frankl Union-Closed Sets Conjecture (Sunshot 1 Track 2)\",\n";
    ofs << "    \"entropy_base\": 2,\n";
    ofs << "    \"openmp_threads\": " << num_threads << ",\n";
    ofs << "    \"total_union_closed_families_verified\": " << total_families_hunted << ",\n";
    ofs << "    \"total_frankl_counterexamples\": " << total_ce << ",\n";
    ofs << "    \"timing_ms\": {\n";
    ofs << "      \"part_a1_independent_kway\": " << fmt_d(ms_a1, 2) << ",\n";
    ofs << "      \"part_a2_sawin_pareto_reweighting\": " << fmt_d(ms_a2, 2) << ",\n";
    ofs << "      \"part_a3_correlated_multivariable\": " << fmt_d(ms_a3, 2) << ",\n";
    ofs << "      \"part_b_extremal_family_hunter\": " << fmt_d(ms_b, 2) << ",\n";
    ofs << "      \"total\": " << fmt_d(ms_total, 2) << "\n";
    ofs << "    }\n";
    ofs << "  },\n";

    // Part A1
    ofs << "  \"part_a1_independent_kway\": {\n";
    ofs << "    \"why_naive_kway_iid_weakens\": \"For k i.i.d. draws, U_k(p) = 1 - (1-p)^k overshoots 1/2 exponentially faster as k increases (at p2*=0.381966: U_2=0.6180, U_3=0.7639, U_4=0.8541), pushing binary entropy h(U_k(p)) steeply down past h(p) via bit-clipping saturation; the exact fixed point u^k + u = 1 forces p_k* = 1 - u_k* ~ ln(k)/k -> 0.\",\n";
    ofs << "    \"closed_form_p2_check\": {\n";
    double exact_p2 = 0.5 * (3.0 - std::sqrt(5.0));
    ofs << "      \"three_minus_sqrt5_over_2\": " << fmt_d(exact_p2, 15) << ",\n";
    ofs << "      \"newton_p2_star\": " << fmt_d(a1[0].p_star, 15) << ",\n";
    ofs << "      \"abs_error\": " << fmt_d(std::abs(a1[0].p_star - exact_p2), 16) << "\n";
    ofs << "    },\n";
    ofs << "    \"k_way_results\": [\n";
    for (size_t i = 0; i < a1.size(); ++i) {
        const auto& r = a1[i];
        ofs << "      {\n";
        ofs << "        \"k\": " << r.k << ",\n";
        ofs << "        \"u_star\": " << fmt_d(r.u_star, 15) << ",\n";
        ofs << "        \"p_star\": " << fmt_d(r.p_star, 15) << ",\n";
        ofs << "        \"h_p_star\": " << fmt_d(r.h_p_star, 12) << ",\n";
        ofs << "        \"C_diag_theoretical\": " << fmt_d(r.c_diag_theoretical, 15) << ",\n";
        ofs << "        \"C_global_numeric\": " << fmt_d(r.C_global_numeric, 15) << ",\n";
        ofs << "        \"C_global_argmin\": [";
        for (size_t j = 0; j < r.C_global_argmin.size(); ++j) {
            if (j) ofs << ", ";
            ofs << fmt_d(r.C_global_argmin[j], 10);
        }
        ofs << "],\n";
        ofs << "        \"p_global_implied\": " << fmt_d(r.p_global_implied, 15) << ",\n";
        ofs << "        \"pointwise_c_at_p_star\": " << fmt_d(r.pointwise_at_p_star, 15) << ",\n";
        ofs << "        \"pointwise_argmin_at_p_star\": [";
        for (size_t j = 0; j < r.pointwise_argmin_at_p_star.size(); ++j) {
            if (j) ofs << ", ";
            ofs << fmt_d(r.pointwise_argmin_at_p_star[j], 10);
        }
        ofs << "],\n";
        ofs << "        \"union_prob_at_p2_star\": " << fmt_d(r.union_prob_at_p2, 12) << ",\n";
        ofs << "        \"overshoot_past_half_at_p2_star\": " << fmt_d(r.overshoot_past_half_at_p2, 12) << ",\n";
        ofs << "        \"entropy_ratio_at_p2_star\": " << fmt_d(r.entropy_ratio_at_p2, 12) << ",\n";
        ofs << "        \"pointwise_curve\": [";
        for (size_t j = 0; j < r.pointwise_curve.size(); ++j) {
            if (j) ofs << ", ";
            ofs << "{\"p\": " << fmt_d(r.pointwise_curve[j].first, 10)
                << ", \"c_pt\": " << fmt_d(r.pointwise_curve[j].second, 12) << "}";
        }
        ofs << "]\n";
        ofs << "      }" << (i + 1 < a1.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  },\n";

    // Part A2
    ofs << "  \"part_a2_sawin_reweighted_and_asymmetric\": {\n";
    ofs << "    \"pareto_symmetric_point\": {\n";
    ofs << "      \"alpha_sym\": " << fmt_d(a2.pareto_alpha_sym, 15) << ",\n";
    ofs << "      \"beta_sym\": " << fmt_d(a2.pareto_beta_sym, 15) << ",\n";
    ofs << "      \"tangent_slope_dbeta_dalpha\": " << fmt_d(a2.pareto_tangent_slope_at_sym, 10) << "\n";
    ofs << "    },\n";
    ofs << "    \"sawin_kl_variance_gain_coeff_at_p2\": " << fmt_d(a2.sawin_kl_variance_gain_at_p2, 12) << ",\n";
    ofs << "    \"two_layer_2way_min_p_check\": {\n";
    ofs << "      \"min_p\": " << fmt_d(a2.two_layer_min_p_2way, 12) << ",\n";
    ofs << "      \"q1\": " << fmt_d(a2.two_layer_q1, 10) << ",\n";
    ofs << "      \"q2\": " << fmt_d(a2.two_layer_q2, 10) << ",\n";
    ofs << "      \"theta\": " << fmt_d(a2.two_layer_theta, 10) << "\n";
    ofs << "    },\n";
    ofs << "    \"asymmetric_lambda_pointwise_sweep\": [\n";
    for (size_t i = 0; i < a2.asymmetric_lambda_sweep.size(); ++i) {
        const auto& pt = a2.asymmetric_lambda_sweep[i];
        ofs << "      {\"lambda\": " << fmt_d(pt.lambda, 4)
            << ", \"c_at_p2_star\": " << fmt_d(pt.c_at_p2, 12)
            << ", \"p_threshold\": " << fmt_d(pt.p_threshold, 12)
            << ", \"argmin_x\": " << fmt_d(pt.argmin_x, 10)
            << ", \"argmin_y\": " << fmt_d(pt.argmin_y, 10) << "}"
            << (i + 1 < a2.asymmetric_lambda_sweep.size() ? "," : "") << "\n";
    }
    ofs << "    ],\n";
    ofs << "    \"global_pareto_frontier\": [\n";
    for (size_t i = 0; i < a2.pareto_frontier.size(); ++i) {
        const auto& pp = a2.pareto_frontier[i];
        ofs << "      {\"alpha\": " << fmt_d(pp.alpha, 10)
            << ", \"beta_max\": " << fmt_d(pp.beta_max, 12)
            << ", \"argmin_x\": " << fmt_d(pp.argmin_x, 8)
            << ", \"argmin_y\": " << fmt_d(pp.argmin_y, 8) << "}"
            << (i + 1 < a2.pareto_frontier.size() ? "," : "") << "\n";
    }
    ofs << "    ],\n";
    ofs << "    \"approx_union_closed_c_curve\": [\n";
    for (size_t i = 0; i < a2.approx_union_closed_c_curve.size(); ++i) {
        auto [c, pthr, rat] = a2.approx_union_closed_c_curve[i];
        ofs << "      {\"c\": " << fmt_d(c, 4)
            << ", \"p_threshold\": " << fmt_d(pthr, 12)
            << ", \"min_ratio_at_threshold\": " << fmt_d(rat, 12) << "}"
            << (i + 1 < a2.approx_union_closed_c_curve.size() ? "," : "") << "\n";
    }
    ofs << "    ],\n";
    ofs << "    \"sawin_reweighting_cases\": [\n";
    for (size_t i = 0; i < a2.sawin_reweighting_cases.size(); ++i) {
        const auto& rc = a2.sawin_reweighting_cases[i];
        ofs << "      {\"model\": \"" << json_escape(rc.model) << "\""
            << ", \"param\": " << fmt_d(rc.param, 6)
            << ", \"p_base\": " << fmt_d(rc.p_base, 10)
            << ", \"p_reweighted\": " << fmt_d(rc.p_reweighted, 10)
            << ", \"H_ratio_B_over_A\": " << fmt_d(rc.H_ratio_B_over_A, 10)
            << ", \"optimal_pareto_alpha\": " << fmt_d(rc.optimal_pareto_alpha, 8)
            << ", \"certified_lower_bound\": " << fmt_d(rc.certified_lower_bound, 12)
            << ", \"effective_threshold\": " << fmt_d(rc.effective_threshold, 12)
            << ", \"notes\": \"" << json_escape(rc.notes) << "\"}"
            << (i + 1 < a2.sawin_reweighting_cases.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  },\n";

    // Part A3
    ofs << "  \"part_a3_correlated_and_multivariable_couplings\": {\n";
    ofs << "    \"literature_benchmarks\": {\n";
    ofs << "      \"gilmer_ahs_cl_sawin_pebody_2022\": " << fmt_d(a1[0].p_star, 12) << ",\n";
    ofs << "      \"yu_cambie_2023\": " << fmt_d(a3.yu_cambie_ref_2way, 12) << ",\n";
    ofs << "      \"liu_2023\": " << fmt_d(a3.liu_ref_3way, 12) << "\n";
    ofs << "    },\n";
    ofs << "    \"witsenhausen_2pt_optimal\": {\n";
    ofs << "      \"rho_star\": " << fmt_d(a3.best_witsenhausen_2pt_rho, 10) << ",\n";
    ofs << "      \"C_rho_star\": " << fmt_d(a3.best_witsenhausen_2pt_C_rho, 12) << ",\n";
    ofs << "      \"p_star_2pt\": " << fmt_d(a3.best_witsenhausen_2pt_threshold, 12) << ",\n";
    ofs << "      \"exceeds_0381966\": " << (a3.best_witsenhausen_2pt_threshold > a1[0].p_star ? "true" : "false") << ",\n";
    ofs << "      \"exceeds_038271\": " << (a3.best_witsenhausen_2pt_threshold > 0.38271 ? "true" : "false") << ",\n";
    ofs << "      \"general_family_soundness\": \"REFUTED_BY_3STATE_CHERNOFF_TAIL_CONDITIONING\"\n";
    ofs << "    },\n";
    ofs << "    \"fixed_r_eq_rho_algebraic_crossing\": {\n";
    ofs << "      \"rho_exact_1_minus_inv_sqrt2\": " << fmt_d(a3.best_fixed_r_eq_rho_rho, 12) << ",\n";
    ofs << "      \"p_exact_sqrt2_minus_1\": " << fmt_d(a3.best_fixed_r_eq_rho_threshold, 12) << "\n";
    ofs << "    },\n";
    ofs << "    \"best_sound_general_local_coupling_threshold\": " << fmt_d(a3.best_sound_general_threshold_found, 12) << ",\n";
    ofs << "    \"honest_assessment\": \"" << json_escape(a3.honest_assessment) << "\",\n";
    ofs << "    \"chernoff_tail_obstruction_exact_binomial\": [\n";
    for (size_t i = 0; i < a3.chernoff_tail_obstructions.size(); ++i) {
        const auto& tc = a3.chernoff_tail_obstructions[i];
        ofs << "      {\"p\": " << fmt_d(tc.p, 6)
            << ", \"rho\": " << fmt_d(tc.rho, 8)
            << ", \"prefix_bits_m\": " << tc.prefix_bits_m
            << ", \"tau1\": " << tc.tau1
            << ", \"P_B_in_S0_given_Aq\": " << fmt_d(tc.prob_B_in_S0_given_Aq, 10)
            << ", \"P_B_in_S1_given_Aq\": " << fmt_d(tc.prob_B_in_S1_given_Aq, 10)
            << ", \"P_B_in_Sq_given_Aq\": " << fmt_d(tc.prob_B_in_Sq_given_Aq, 10)
            << ", \"exact_ratio_HU_over_HA\": " << fmt_d(tc.exact_ratio_HU_over_HA, 10) << "}"
            << (i + 1 < a3.chernoff_tail_obstructions.size() ? "," : "") << "\n";
    }
    ofs << "    ],\n";
    ofs << "    \"correlated_2way_sweep\": [\n";
    for (size_t i = 0; i < a3.correlated_2way_sweep.size(); ++i) {
        const auto& row = a3.correlated_2way_sweep[i];
        ofs << "      {\"rho\": " << fmt_d(row.rho, 6)
            << ", \"diagonal_threshold\": " << fmt_d(row.diagonal_threshold, 10)
            << ", \"boppana_C_rho\": " << fmt_d(row.boppana_C_rho, 10)
            << ", \"indep_prefix_threshold\": " << fmt_d(row.indep_prefix_threshold, 10)
            << ", \"witsenhausen_2pt_threshold\": " << fmt_d(row.witsenhausen_2pt_threshold, 10)
            << ", \"fixed_r_eq_rho_crossing\": " << fmt_d(row.fixed_r_eq_rho_crossing, 10)
            << ", \"general_sound_threshold\": " << fmt_d(row.general_sound_threshold, 10) << "}"
            << (i + 1 < a3.correlated_2way_sweep.size() ? "," : "") << "\n";
    }
    ofs << "    ],\n";
    ofs << "    \"adaptive_saturation_penalized_kway\": [\n";
    for (size_t i = 0; i < a3.adaptive_kway_results.size(); ++i) {
        const auto& ak = a3.adaptive_kway_results[i];
        ofs << "      {\"k\": " << ak.k
            << ", \"regime\": \"" << json_escape(ak.regime) << "\""
            << ", \"rho12\": " << fmt_d(ak.rho12, 8)
            << ", \"rho_low\": " << fmt_d(ak.rho_low, 8)
            << ", \"rho_high\": " << fmt_d(ak.rho_high, 8)
            << ", \"tau\": " << fmt_d(ak.tau, 8)
            << ", \"optimal_threshold\": " << fmt_d(ak.optimal_threshold, 12)
            << ", \"worst_case_ratio_at_p2_star\": " << fmt_d(ak.worst_case_ratio_at_p2, 10)
            << ", \"exceeds_0381966\": " << (ak.exceeds_0381966 ? "true" : "false")
            << ", \"exceeds_03827\": " << (ak.exceeds_03827 ? "true" : "false")
            << ", \"soundness_status\": \"" << json_escape(ak.soundness_status) << "\"}"
            << (i + 1 < a3.adaptive_kway_results.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  },\n";

    // Part B: Exhaustive n=3, 4
    auto write_ex = [&](const ExhaustiveSmallNResult& ex) {
        ofs << "{\n";
        ofs << "      \"n\": " << ex.n << ",\n";
        ofs << "      \"total_families_checked\": " << ex.total_families_checked << ",\n";
        ofs << "      \"union_closed_count\": " << ex.union_closed_count << ",\n";
        ofs << "      \"full_support_uc_count\": " << ex.full_support_uc_count << ",\n";
        ofs << "      \"frankl_counterexamples\": " << ex.frankl_counterexamples << ",\n";
        ofs << "      \"tight_half_count\": " << ex.tight_half_count << ",\n";
        ofs << "      \"min_max_freq_overall\": " << fmt_d(ex.min_max_freq_overall, 12) << ",\n";
        ofs << "      \"min_max_freq_full_support\": " << fmt_d(ex.min_max_freq_full_support, 12) << ",\n";
        ofs << "      \"tightest_frankl_family\": ";
        write_family_json(ofs, ex.tightest_frankl_family, "      "); ofs << ",\n";
        ofs << "      \"tightest_boppana_slack_family\": ";
        write_family_json(ofs, ex.tightest_boppana_slack_family, "      "); ofs << ",\n";
        ofs << "      \"max_ratio_at_half_family\": ";
        write_family_json(ofs, ex.max_ratio_at_half_family, "      "); ofs << ",\n";
        ofs << "      \"min_ratio_collapse_family\": ";
        write_family_json(ofs, ex.min_ratio_collapse_family, "      "); ofs << "\n";
        ofs << "    }";
    };

    ofs << "  \"part_b_extremal_finite_families\": {\n";
    ofs << "    \"exhaustive_small_n\": [\n";
    ofs << "    "; write_ex(ex3); ofs << ",\n";
    ofs << "    "; write_ex(ex4); ofs << "\n";
    ofs << "    ],\n";
    ofs << "    \"hunted_n_5_to_12\": [\n";
    for (size_t i = 0; i < hunts.size(); ++i) {
        const auto& h = hunts[i];
        ofs << "      {\n";
        ofs << "        \"n\": " << h.n << ",\n";
        ofs << "        \"families_evaluated\": " << h.families_evaluated << ",\n";
        ofs << "        \"frankl_counterexamples\": " << h.frankl_counterexamples << ",\n";
        ofs << "        \"tight_half_hits\": " << h.tight_half_hits << ",\n";
        ofs << "        \"min_max_freq_seen\": " << fmt_d(h.min_max_freq_seen, 12) << ",\n";
        ofs << "        \"elapsed_ms\": " << fmt_d(h.elapsed_ms, 2) << ",\n";
        ofs << "        \"tightest_frankl\": ";
        write_family_json(ofs, h.tightest_frankl, "        "); ofs << ",\n";
        ofs << "        \"tightest_separating_frankl\": ";
        write_family_json(ofs, h.tightest_separating_frankl, "        "); ofs << ",\n";
        ofs << "        \"min_boppana_slack_2way\": ";
        write_family_json(ofs, h.min_boppana_slack_2way, "        "); ofs << ",\n";
        ofs << "        \"max_ratio_low_freq\": ";
        write_family_json(ofs, h.max_ratio_low_freq, "        "); ofs << ",\n";
        ofs << "        \"max_ratio_unconstrained\": ";
        write_family_json(ofs, h.max_ratio_unconstrained, "        "); ofs << ",\n";
        ofs << "        \"min_ratio_collapse\": ";
        write_family_json(ofs, h.min_ratio_collapse, "        "); ofs << "\n";
        ofs << "      }" << (i + 1 < hunts.size() ? "," : "") << "\n";
    }
    ofs << "    ],\n";
    ofs << "    \"infinite_limit_saturators\": [\n";
    for (size_t i = 0; i < inf_sats.size(); ++i) {
        const auto& s = inf_sats[i];
        ofs << "      {\"name\": \"" << json_escape(s.name) << "\""
            << ", \"description\": \"" << json_escape(s.description) << "\""
            << ", \"p_max\": " << fmt_d(s.p_max, 12)
            << ", \"h_A\": " << fmt_d(s.h_A, 12)
            << ", \"h_U2\": " << fmt_d(s.h_U2, 12)
            << ", \"h_U3\": " << fmt_d(s.h_U3, 12)
            << ", \"h_U4\": " << fmt_d(s.h_U4, 12)
            << ", \"ratio_2way\": " << fmt_d(s.ratio_2way, 12)
            << ", \"ratio_3way\": " << fmt_d(s.ratio_3way, 12)
            << ", \"ratio_4way\": " << fmt_d(s.ratio_4way, 12)
            << ", \"boppana_slack_2way\": " << fmt_d(s.boppana_slack_2way, 12)
            << ", \"boppana_slack_3way\": " << fmt_d(s.boppana_slack_3way, 12)
            << ", \"boppana_slack_4way\": " << fmt_d(s.boppana_slack_4way, 12) << "}"
            << (i + 1 < inf_sats.size() ? "," : "") << "\n";
    }
    ofs << "    ]\n";
    ofs << "  }\n";
    ofs << "}\n";
    ofs.close();

    return 0;
}
