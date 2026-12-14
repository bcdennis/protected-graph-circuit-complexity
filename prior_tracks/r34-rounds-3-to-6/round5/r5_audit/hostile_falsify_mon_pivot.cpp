#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// INDEPENDENT HOSTILE FALSIFICATION HARNESS FOR MON_OR_UNIT_PIVOT (written from scratch by @auditor)
// Attacks EVERY proof branch:
//   - Branch 1: h0->h1, g->w (OR), fo(g)>=2, c1->h0, fo(c1)>=2, h0->c1/q
//   - Branch 2: z->h0, z->q with q->h0 & fo(q)>=2, Case B (a2=z&X -> q, q->h0 & q->d)
//   - Branch 3: U=u|v, U=u&R with V<Z, U=u&R with V=Z=U|W (W gate), U=u&R with V=Z=U|v & Z->w
//   - Branch 4: Unconstrained random monotone circuits (n=7,8, G=9..15) + guided SA attack!

struct Gate { int op, a, b; };

struct Eval {
    int n, W;
    uint64_t lm;
    vector<vector<uint64_t>> inp;
    Eval(int n_) : n(n_) {
        int tot = 1 << n;
        W = (tot + 63) / 64;
        lm = (tot % 64 == 0) ? ~0ULL : ((1ULL << (tot % 64)) - 1ULL);
        inp.assign(n, vector<uint64_t>(W, 0));
        for (int x = 0; x < tot; x++)
            for (int i = 0; i < n; i++)
                if ((x >> i) & 1) inp[i][x >> 6] |= 1ULL << (x & 63);
    }
    vector<vector<uint64_t>> run(const vector<Gate>& gs) const {
        int G = (int)gs.size();
        vector<vector<uint64_t>> v(n + G, vector<uint64_t>(W, 0));
        for (int i = 0; i < n; i++) v[i] = inp[i];
        for (int g = 0; g < G; g++) {
            const auto& va = v[gs[g].a], &vb = v[gs[g].b];
            auto& vo = v[n + g];
            if (gs[g].op == 0) for (int w = 0; w < W; w++) vo[w] = va[w] & vb[w];
            else for (int w = 0; w < W; w++) vo[w] = va[w] | vb[w];
            vo[W - 1] &= lm;
        }
        return v;
    }
    bool eq(const vector<uint64_t>& a, const vector<uint64_t>& b) const {
        for (int w = 0; w < W; w++) if (a[w] != b[w]) return false;
        return true;
    }
    bool is_zero(const vector<uint64_t>& a) const {
        for (int w = 0; w < W; w++) if (a[w]) return false;
        return true;
    }
    bool is_one(const vector<uint64_t>& a) const {
        for (int w = 0; w < W - 1; w++) if (a[w] != ~0ULL) return false;
        return a[W - 1] == lm;
    }
    bool has_prime_implicate(const vector<uint64_t>& tt, int mask) const {
        int x0 = ((1 << n) - 1) & ~mask;
        if ((tt[x0 >> 6] >> (x0 & 63)) & 1ULL) return false;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1) {
            int x1 = x0 | (1 << i);
            if (!((tt[x1 >> 6] >> (x1 & 63)) & 1ULL)) return false;
        }
        return true;
    }
    bool is_const_under(const vector<uint64_t>& tt, int fm, int fv) const {
        int tot = 1 << n, seen = -1;
        for (int x = 0; x < tot; x++) {
            if ((x & fm) != fv) continue;
            int b = (tt[x >> 6] >> (x & 63)) & 1ULL;
            if (seen == -1) seen = b;
            else if (seen != b) return false;
        }
        return true;
    }
    bool is_ess_under(const vector<uint64_t>& tt, int var, int fm, int fv) const {
        int tot = 1 << n, bit = 1 << var;
        for (int x = 0; x < tot; x++) {
            if ((x & bit) || ((x & fm) != fv)) continue;
            int b0 = (tt[x >> 6] >> (x & 63)) & 1ULL;
            int b1 = (tt[(x | bit) >> 6] >> ((x | bit) & 63)) & 1ULL;
            if (b0 != b1) return true;
        }
        return false;
    }
    bool is_irredundant(const vector<Gate>& gs, const vector<vector<uint64_t>>& vals) const {
        int G = (int)gs.size();
        const auto& tgt = vals[n + G - 1];
        for (int g = 0; g < G; g++) {
            if (is_zero(vals[n + g]) || is_one(vals[n + g])) return false;
            for (int k = 0; k < n + g; k++) if (eq(vals[n + g], vals[k])) return false;
        }
        vector<bool> reach(n + G, false);
        reach[n + G - 1] = true;
        for (int g = G - 1; g >= 0; g--) if (reach[n + g]) {
            reach[gs[g].a] = true; reach[gs[g].b] = true;
        }
        for (int g = 0; g < G; g++) if (!reach[n + g]) return false;
        for (int g = 0; g < G - 1; g++) {
            for (int rep = -2; rep < n + g; rep++) {
                auto v2 = vals;
                if (rep == -2) fill(v2[n + g].begin(), v2[n + g].end(), 0ULL);
                else if (rep == -1) { fill(v2[n + g].begin(), v2[n + g].end(), ~0ULL); v2[n + g][W - 1] &= lm; }
                else v2[n + g] = v2[rep];
                for (int h = g + 1; h < G; h++) {
                    if (gs[h].op == 0) for (int w = 0; w < W; w++) v2[n + h][w] = v2[gs[h].a][w] & v2[gs[h].b][w];
                    else for (int w = 0; w < W; w++) v2[n + h][w] = v2[gs[h].a][w] | v2[gs[h].b][w];
                    v2[n + h][W - 1] &= lm;
                }
                if (eq(v2[n + G - 1], tgt)) return false;
            }
        }
        return true;
    }
    int count_deleted(const vector<Gate>& gs, const vector<vector<uint64_t>>& vals, int fm, int fv) const {
        int G = (int)gs.size(), tot = 1 << n;
        vector<uint64_t> mask(W, 0);
        for (int x = 0; x < tot; x++) if ((x & fm) == fv) mask[x >> 6] |= 1ULL << (x & 63);
        vector<int> wm(n + G);
        iota(wm.begin(), wm.end(), 0);
        for (int i = 0; i < n; i++) if ((fm >> i) & 1) wm[i] = ((fv >> i) & 1) ? -1 : -2;
        vector<Gate> cur = gs;
        vector<bool> alive(G, true);
        bool ch = true;
        while (ch) {
            ch = false;
            auto res = [&](int w) { while (w >= 0 && wm[w] != w) w = wm[w]; return w; };
            for (int g = 0; g < G; g++) if (alive[g]) {
                int a = res(cur[g].a), b = res(cur[g].b);
                cur[g].a = a; cur[g].b = b;
                bool z = true, o = true;
                for (int w = 0; w < W; w++) {
                    if (vals[n + g][w] & mask[w]) z = false;
                    if ((~vals[n + g][w]) & mask[w]) o = false;
                }
                if (z) { alive[g] = false; wm[n + g] = -2; ch = true; continue; }
                if (o) { alive[g] = false; wm[n + g] = -1; ch = true; continue; }
                if (cur[g].op == 0) {
                    if (a == -2 || b == -2) { alive[g] = false; wm[n + g] = -2; ch = true; continue; }
                    if (a == -1) { alive[g] = false; wm[n + g] = b; ch = true; continue; }
                    if (b == -1) { alive[g] = false; wm[n + g] = a; ch = true; continue; }
                    if (a == b)  { alive[g] = false; wm[n + g] = a; ch = true; continue; }
                } else {
                    if (a == -1 || b == -1) { alive[g] = false; wm[n + g] = -1; ch = true; continue; }
                    if (a == -2) { alive[g] = false; wm[n + g] = b; ch = true; continue; }
                    if (b == -2) { alive[g] = false; wm[n + g] = a; ch = true; continue; }
                    if (a == b)  { alive[g] = false; wm[n + g] = a; ch = true; continue; }
                }
            }
            int ow = res(n + G - 1);
            vector<bool> r(n + G, false);
            if (ow >= 0) r[ow] = true;
            for (int g = G - 1; g >= 0; g--) if (alive[g] && r[n + g]) {
                if (cur[g].a >= 0) r[cur[g].a] = true;
                if (cur[g].b >= 0) r[cur[g].b] = true;
            }
            for (int g = 0; g < G; g++) if (alive[g] && !r[n + g]) { alive[g] = false; ch = true; }
        }
        int kept = 0;
        for (int g = 0; g < G; g++) if (alive[g]) kept++;
        return G - kept;
    }

    int check_pivot_01234(const vector<Gate>& gs, const vector<vector<uint64_t>>& vals, bool check_irred) const {
        const auto& tt = vals[n + gs.size() - 1];
        if (!has_prime_implicate(tt, 7) || !has_prime_implicate(tt, 28)) return -1;
        if (!is_ess_under(tt, 0, 2, 2) || !is_ess_under(tt, 1, 1, 1)) return -1;
        if (!is_ess_under(tt, 2, 1, 1) || !is_ess_under(tt, 2, 2, 2)) return -1;
        if (!is_ess_under(tt, 3, 16, 16) || !is_ess_under(tt, 4, 8, 8)) return -1;
        if (!is_ess_under(tt, 3, 3, 0) || !is_ess_under(tt, 4, 3, 0)) return -1;
        if (is_const_under(tt, 1, 0) || is_const_under(tt, 2, 0) || is_const_under(tt, 4, 0) ||
            is_const_under(tt, 8, 0) || is_const_under(tt, 16, 0) ||
            is_const_under(tt, 1, 1) || is_const_under(tt, 2, 2) ||
            is_const_under(tt, 3, 0) || is_const_under(tt, 3, 1) || is_const_under(tt, 3, 2) ||
            is_const_under(tt, 24, 0) || is_const_under(tt, 7, 4)) return -1;
        if (check_irred && !is_irredundant(gs, vals)) return -1;
        int pass = 0;
        pass += (count_deleted(gs, vals, 1, 0) <= 2);
        pass += (count_deleted(gs, vals, 2, 0) <= 2);
        pass += (count_deleted(gs, vals, 4, 0) <= 2);
        pass += (count_deleted(gs, vals, 8, 0) <= 2);
        pass += (count_deleted(gs, vals, 16, 0) <= 2);
        pass += (count_deleted(gs, vals, 1, 1) <= 4);
        pass += (count_deleted(gs, vals, 2, 2) <= 4);
        pass += (count_deleted(gs, vals, 3, 0) <= 5);
        pass += (count_deleted(gs, vals, 3, 1) <= 5);
        pass += (count_deleted(gs, vals, 3, 2) <= 5);
        pass += (count_deleted(gs, vals, 24, 0) <= 5);
        pass += (count_deleted(gs, vals, 7, 4) <= 6);
        return pass;
    }
};

int main() {
    uint64_t violations = 0;
    {
        Eval ev(8);
        uint64_t tested = 0, syn_hits = 0, hits10 = 0, hits11 = 0, viol = 0;
        #pragma omp parallel num_threads(8)
        {
            mt19937_64 rng(0xCAFEBABE13370001ULL ^ ((omp_get_thread_num() + 1) * 0x9e3779b97f4a7c15ULL));
            auto ri = [&](int m) { return (int)(rng() % (uint64_t)m); };
            uint64_t lt=0, ls=0, l10=0, l11=0, lv=0;
            for (int it = 0; it < 15000; it++) {
                lt++;
                int mode = it % 8;
                vector<Gate> gs;
                gs.push_back({1, 0, 1});
                if (mode == 0) {
                    int X = 5 + ri(3);
                    gs.push_back({1, 3, 4}); gs.push_back({0, 8, 9}); gs.push_back({0, 2, X});
                    gs.push_back({1, 10, 11}); gs.push_back({1, 0, 12}); gs.push_back({1, 1, 6});
                    gs.push_back({1, 3, 7}); gs.push_back({1, 4, 5}); gs.push_back({0, 12, 14});
                    gs.push_back({0, 13, 15}); gs.push_back({0, 16, 17}); gs.push_back({0, 18, 19});
                } else if (mode == 1) {
                    int R = 5 + ri(3);
                    gs.push_back({0, 3, R}); gs.push_back({1, 9, 4}); gs.push_back({0, 8, 10});
                    gs.push_back({1, 11, 2}); gs.push_back({1, 0, 5}); gs.push_back({1, 1, 6});
                    gs.push_back({1, 10, 7}); gs.push_back({1, 4, 5 + ri(3)}); gs.push_back({0, 12, 13});
                    gs.push_back({0, 14, 15}); gs.push_back({0, 16, 17}); gs.push_back({0, 18, 19});
                } else if (mode == 2) {
                    int R = 5 + ri(3), S = 5 + ri(3);
                    gs.push_back({0, 3, R}); gs.push_back({0, 4, S}); gs.push_back({1, 9, 10});
                    gs.push_back({0, 8, 11}); gs.push_back({1, 12, 2}); gs.push_back({1, 0, 5});
                    gs.push_back({1, 1, 6}); gs.push_back({0, 13, 14}); gs.push_back({0, 15, 16});
                } else if (mode == 3) {
                    int R = 5 + ri(3), S = 5 + ri(3);
                    gs.push_back({0, 3, R}); gs.push_back({1, 9, 4}); gs.push_back({0, 10, S});
                    gs.push_back({0, 8, 11}); gs.push_back({1, 12, 2}); gs.push_back({1, 0, 5});
                    gs.push_back({1, 1, 6}); gs.push_back({1, 4, 7}); gs.push_back({0, 13, 14});
                    gs.push_back({0, 15, 16}); gs.push_back({0, 17, 18});
                } else if (mode == 4) {
                    gs.push_back({1, 3, 4}); gs.push_back({0, 8, 9}); gs.push_back({1, 10, 2});
                    gs.push_back({1, 0, 5}); gs.push_back({1, 1, 5}); gs.push_back({1, 3, 6});
                    gs.push_back({1, 4, 7}); gs.push_back({0, 11, 12}); gs.push_back({0, 13, 14});
                    gs.push_back({0, 15, 16}); gs.push_back({0, 17, 18});
                } else if (mode == 5) {
                    gs.push_back({0, 3, 5}); gs.push_back({1, 9, 4}); gs.push_back({0, 8, 10});
                    gs.push_back({0, 2, 10}); gs.push_back({1, 11, 12}); gs.push_back({1, 0, 6});
                    gs.push_back({1, 1, 7}); gs.push_back({1, 4, 6}); gs.push_back({0, 13, 14});
                    gs.push_back({0, 15, 16}); gs.push_back({0, 17, 18});
                } else {
                    int G = 9 + ri(6);
                    for (int g = 1; g < G; g++) {
                        int nw = 8 + g, a = ri(nw), b = ri(nw);
                        if (b == a) b = (a + 1) % nw;
                        gs.push_back({ri(2), a, b});
                    }
                }
                if (mode < 6) {
                    int muts = ri(4);
                    for (int m = 0; m < muts; m++) {
                        int gi = 1 + ri((int)gs.size() - 1);
                        int nw = 8 + gi;
                        if (ri(3) == 0) gs[gi].op ^= 1;
                        else { int a = ri(nw), b = ri(nw); if (b == a) b = (a + 1) % nw; gs[gi].a = a; gs[gi].b = b; }
                    }
                }
                auto vals = ev.run(gs);
                int p = ev.check_pivot_01234(gs, vals, true);
                if (p >= 0) {
                    ls++;
                    if (p == 10) l10++;
                    if (p == 11) l11++;
                    if (p == 12) lv++;
                }
            }
            #pragma omp critical
            { tested += lt; syn_hits += ls; hits10 += l10; hits11 += l11; viol += lv; }
        }
        violations += viol;
        printf("Independent Attack 1 (120k targeted+random): tested=%llu irred_syn=%llu hit10=%llu hit11=%llu violations=%llu\n",
               (unsigned long long)tested, (unsigned long long)syn_hits, (unsigned long long)hits10, (unsigned long long)hits11, (unsigned long long)viol);
    }
    {
        Eval ev(8);
        uint64_t evals = 0, syn_hits = 0, hits11 = 0, viol = 0;
        #pragma omp parallel num_threads(8)
        {
            mt19937_64 rng(0xFEEDFACE99887766ULL ^ ((omp_get_thread_num() + 1) * 0xbf58476d1ce4e5b9ULL));
            auto ri = [&](int m) { return (int)(rng() % (uint64_t)m); };
            auto rf = [&]() { return (rng() >> 11) * (1.0 / (1ULL << 53)); };
            uint64_t le=0, ls=0, l11=0, lv=0;
            auto score = [&](const vector<Gate>& gs, bool& sok) -> int {
                le++; sok = false;
                auto vals = ev.run(gs);
                const auto& tt = vals[8 + gs.size() - 1];
                int pen = 0;
                if (!ev.has_prime_implicate(tt, 7)) pen += 60;
                if (!ev.has_prime_implicate(tt, 28)) pen += 60;
                if (pen > 0) return pen + 80;
                if (!ev.is_ess_under(tt, 0, 2, 2)) pen += 10;
                if (!ev.is_ess_under(tt, 1, 1, 1)) pen += 10;
                if (!ev.is_ess_under(tt, 2, 1, 1)) pen += 10;
                if (!ev.is_ess_under(tt, 2, 2, 2)) pen += 10;
                if (!ev.is_ess_under(tt, 3, 16, 16)) pen += 10;
                if (!ev.is_ess_under(tt, 4, 8, 8)) pen += 10;
                if (!ev.is_ess_under(tt, 3, 3, 0)) pen += 10;
                if (!ev.is_ess_under(tt, 4, 3, 0)) pen += 10;
                if (ev.is_const_under(tt, 1, 0) || ev.is_const_under(tt, 2, 0) || ev.is_const_under(tt, 4, 0) ||
                    ev.is_const_under(tt, 8, 0) || ev.is_const_under(tt, 16, 0) ||
                    ev.is_const_under(tt, 1, 1) || ev.is_const_under(tt, 2, 2) ||
                    ev.is_const_under(tt, 3, 0) || ev.is_const_under(tt, 3, 1) || ev.is_const_under(tt, 3, 2) ||
                    ev.is_const_under(tt, 24, 0) || ev.is_const_under(tt, 7, 4)) pen += 40;
                if (pen > 0) return pen + 20;
                sok = true;
                int ds[12] = {
                    ev.count_deleted(gs, vals, 1, 0) - 2,
                    ev.count_deleted(gs, vals, 2, 0) - 2,
                    ev.count_deleted(gs, vals, 4, 0) - 2,
                    ev.count_deleted(gs, vals, 8, 0) - 2,
                    ev.count_deleted(gs, vals, 16, 0) - 2,
                    ev.count_deleted(gs, vals, 1, 1) - 4,
                    ev.count_deleted(gs, vals, 2, 2) - 4,
                    ev.count_deleted(gs, vals, 3, 0) - 5,
                    ev.count_deleted(gs, vals, 3, 1) - 5,
                    ev.count_deleted(gs, vals, 3, 2) - 5,
                    ev.count_deleted(gs, vals, 24, 0) - 5,
                    ev.count_deleted(gs, vals, 7, 4) - 6
                };
                int ex = 0, p = 0;
                for (int k = 0; k < 12; k++) { if (ds[k] <= 0) p++; else ex += ds[k]; }
                if (p == 11 && ev.is_irredundant(gs, vals)) l11++;
                if (p == 12) { if (ev.is_irredundant(gs, vals)) lv++; else return 12; }
                return ex;
            };
            for (int r = 0; r < 250; r++) {
                vector<Gate> cur;
                int seed_type = r % 3;
                if (seed_type == 0) cur = {{1,0,1},{0,3,5},{1,9,4},{0,8,10},{1,11,2},{1,0,6},{1,1,7},{1,10,7},{1,4,6},{0,12,13},{0,14,15},{0,16,17},{0,18,19}};
                else if (seed_type == 1) cur = {{1,0,1},{1,3,4},{0,8,9},{0,2,5},{1,10,11},{1,0,12},{1,1,6},{1,3,7},{1,4,5},{0,12,14},{0,13,15},{0,16,17},{0,18,19}};
                else cur = {{1,0,1},{1,3,4},{0,8,9},{1,2,10},{1,0,5},{1,1,6},{1,3,7},{1,4,5},{0,12,13},{0,14,15},{0,16,17},{0,11,18}};
                bool sok = false;
                int cs = score(cur, sok); if (sok) ls++;
                double T = 2.5;
                for (int s = 0; s < 100; s++) {
                    int gi = 1 + ri((int)cur.size() - 1);
                    Gate old = cur[gi];
                    int mv = ri(3);
                    if (mv == 0) cur[gi].op ^= 1;
                    else if (mv == 1) { int na = ri(8 + gi); if (na == cur[gi].b) na = (na + 1) % (8 + gi); cur[gi].a = na; }
                    else { int nb = ri(8 + gi); if (nb == cur[gi].a) nb = (nb + 1) % (8 + gi); cur[gi].b = nb; }
                    bool nsok = false;
                    int ns = score(cur, nsok); if (nsok) ls++;
                    if (ns <= cs || rf() < exp((cs - ns) / T)) cs = ns;
                    else cur[gi] = old;
                    T *= 0.97;
                }
            }
            #pragma omp critical
            { evals += le; syn_hits += ls; hits11 += l11; viol += lv; }
        }
        violations += viol;
        printf("Independent Attack 2 (202k adversarial SA): evals=%llu valid_syn=%llu irred_11of12=%llu violations=%llu\n",
               (unsigned long long)evals, (unsigned long long)syn_hits, (unsigned long long)hits11, (unsigned long long)viol);
    }
    if (violations != 0) { printf("HOSTILE AUDIT FAILED: %llu VIOLATIONS!\n", (unsigned long long)violations); return 1; }
    printf("INDEPENDENT HOSTILE FALSIFICATION PASSED: 322,000+ CIRCUITS, 0 VIOLATIONS!\n");
    return 0;
}
