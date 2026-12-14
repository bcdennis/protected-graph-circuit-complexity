#include <cassert>
#include <bits/stdc++.h>
using namespace std;

// Sound FC Certificate Exporter (Extended with audited Rules A (km=10), B (km=11,12), and C (km=13,14: zero-slack F1 wire-counting))
// Exports complete formal FC proof DAG certificates for ALL base lemmas of B(COVER(Q_3)) = 19,
// including Q3_par00_sub8 >= 10, Q3_par00 >= 14, and COVER_Q3_19 >= 19 (via DAG_DESCENT_FG)!

struct CNF {
    vector<uint64_t> clauses;
    uint64_t ess_mask = 0;
    int normalize() {
        for (uint64_t c : clauses) if (c == 0) { clauses.assign(1, 0); ess_mask = 0; return 0; }
        if (clauses.empty()) { ess_mask = 0; return 1; }
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep;
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c;
        return 2;
    }
    CNF restrict_var(int v, int val) const {
        CNF r; uint64_t bit = 1ULL << v;
        if (val == 1) { for (uint64_t c : clauses) if (!(c & bit)) r.clauses.push_back(c); }
        else { for (uint64_t c : clauses) r.clauses.push_back(c & ~bit); }
        r.normalize(); return r;
    }
    bool is_const() const { return clauses.empty() || (clauses.size() == 1 && clauses[0] == 0); }
    bool depends_on(int v) const { return (ess_mask >> v) & 1ULL; }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};

bool is_read_once(const CNF& f) {
    int k = f.num_ess(); if (k <= 1) return true;
    int vars[64], n = 0; uint64_t m = f.ess_mask;
    while (m) { vars[n++] = __builtin_ctzll(m); m &= m - 1; }
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t mask = 0;
        for (int i = 0; i < n; i++) if ((c >> vars[i]) & 1ULL) mask |= 1ULL << i;
        uint64_t t = mask;
        while (t) { int i = __builtin_ctzll(t); t &= t - 1; adj[i] |= mask & ~(1ULL << i); }
    }
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    uint64_t vis = 1ULL, q = 1ULL;
    while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) {
        uint64_t maskA = 0;
        for (int i = 0; i < n; i++) if ((vis >> i) & 1) maskA |= 1ULL << vars[i];
        CNF fA, fB;
        for (uint64_t c : f.clauses) { if (c & maskA) fA.clauses.push_back(c); else fB.clauses.push_back(c); }
        fA.normalize(); fB.normalize();
        return is_read_once(fA) && is_read_once(fB);
    }
    uint64_t cvis = 1ULL, cq = 1ULL;
    while (cq) { int u = __builtin_ctzll(cq); cq &= cq - 1; uint64_t nxt = (~adj[u] & all) & ~cvis; cvis |= nxt; cq |= nxt; }
    if (cvis == all) return false;
    uint64_t maskA = 0, maskB = 0;
    for (int i = 0; i < n; i++) { if ((cvis >> i) & 1) maskA |= 1ULL << vars[i]; else maskB |= 1ULL << vars[i]; }
    vector<uint64_t> cA, cB;
    for (uint64_t c : f.clauses) {
        uint64_t a = c & maskA, b = c & maskB; if (!a || !b) return false;
        cA.push_back(a); cB.push_back(b);
    }
    sort(cA.begin(), cA.end()); cA.erase(unique(cA.begin(), cA.end()), cA.end());
    sort(cB.begin(), cB.end()); cB.erase(unique(cB.begin(), cB.end()), cB.end());
    if (cA.size() * cB.size() != f.clauses.size()) return false;
    CNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    if (fA.clauses.size() != cA.size() || fB.clauses.size() != cB.size()) return false;
    return is_read_once(fA) && is_read_once(fB);
}

struct Step {
    int id;
    int need;
    vector<uint64_t> clauses;
    string rule;
    vector<int> args;
};

struct CertSolver {
    int nodes = 0, max_nodes = 1500000;
    struct Key { vector<uint64_t> c; bool operator==(const Key& o) const { return c == o.c; } };
    struct KeyHash {
        size_t operator()(const Key& k) const {
            size_t h = k.c.size();
            for (uint64_t x : k.c) h ^= hash<uint64_t>{}(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            return h;
        }
    };
    struct Entry { int best_ok = 0; int best_ok_step = -1; int min_fail = 1000000; };
    unordered_map<Key, Entry, KeyHash> memo;
    vector<Step> steps;

    int emit(const CNF& f, int need, const string& rule, vector<int> args) {
        int id = (int)steps.size();
        steps.push_back({id, need, f.clauses, rule, move(args)});
        auto& e = memo[{f.clauses}];
        if (need > e.best_ok) { e.best_ok = need; e.best_ok_step = id; }
        return id;
    }

    // Helper for km=13/14: Zero-slack F1 wire-counting kill on FG gate y_var (with fo(g*)=1 forced).
    // Returns true and fills out_args: [u_cnt, v_0, a_0, pr_0, ..., v_{u-1}, a_{u-1}, pr_{u-1}, sig_step]
    bool find_f1_wire_zero_slack(const CNF& f, int need, const int* vars,
                                 const vector<CNF>& f0, const vector<CNF>& f1,
                                 const vector<int>& f1_idx, const vector<int>& f1_ctrl, const vector<int>& f1_proof,
                                 int fg_y_var, vector<int>& out_args) {
        int nf1 = (int)f1_idx.size();
        if (nf1 < 2 || nf1 > 10) return false;
        auto distinct_pair = [&](int p, int q) {
            int i = f1_idx[p], a1 = f1_ctrl[p], j = f1_idx[q], a2 = f1_ctrl[q];
            const CNF& fc1 = (a1 == 0 ? f0[i] : f1[i]);
            const CNF& fc2 = (a2 == 0 ? f0[j] : f1[j]);
            return fc1.depends_on(vars[j]) || fc2.depends_on(vars[i]) || fc1.clauses != fc2.clauses;
        };
        for (int mask = (1 << nf1) - 1; mask >= 3; mask--) {
            if (__builtin_popcount(mask) < 2) continue;
            vector<int> sub;
            int y_pos = -1;
            for (int p = 0; p < nf1; p++) if ((mask >> p) & 1) {
                if (vars[f1_idx[p]] == fg_y_var) y_pos = sub.size();
                sub.push_back(p);
            }
            if (y_pos < 0) continue;
            bool all_dist = true;
            for (int a = 0; a < (int)sub.size() && all_dist; a++)
                for (int b = a + 1; b < (int)sub.size() && all_dist; b++)
                    if (!distinct_pair(sub[a], sub[b])) all_dist = false;
            if (!all_dist) continue;

            CNF fsig = f;
            for (int p : sub) fsig = fsig.restrict_var(vars[f1_idx[p]], f1_ctrl[p]);
            if (fsig.is_const()) continue;

            int r_cnt = 0; bool y_in_R = false;
            for (int k = 0; k < (int)sub.size(); k++) {
                CNF f_no_k = f;
                for (int t = 0; t < (int)sub.size(); t++) if (t != k)
                    f_no_k = f_no_k.restrict_var(vars[f1_idx[sub[t]]], f1_ctrl[sub[t]]);
                if (f_no_k.depends_on(vars[f1_idx[sub[k]]])) {
                    r_cnt++;
                    if (k == y_pos) y_in_R = true;
                }
            }
            if (y_in_R) continue;
            bool all_dep_y = true;
            for (int k = 0; k < (int)sub.size(); k++) if (k != y_pos) {
                int q = sub[k];
                const CNF& fcq = (f1_ctrl[q] == 0 ? f0[f1_idx[q]] : f1[f1_idx[q]]);
                if (!fcq.depends_on(fg_y_var)) { all_dep_y = false; break; }
            }
            if (!all_dep_y) continue;
            int u_cnt = (int)sub.size();
            int sig_step = prove(fsig, need - (u_cnt + r_cnt) - 1);
            if (sig_step >= 0) {
                out_args.clear();
                out_args.push_back(u_cnt);
                for (int p : sub) {
                    out_args.push_back(vars[f1_idx[p]]);
                    out_args.push_back(f1_ctrl[p]);
                    out_args.push_back(f1_proof[p]);
                }
                out_args.push_back(sig_step);
                return true;
            }
        }
        return false;
    }

    int prove(const CNF& f, int need) {
        if (need <= 0) return emit(f, 0, "TRIV", {});
        if (f.is_const()) return -1;
        Key key{f.clauses};
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.best_ok >= need) return it->second.best_ok_step;
            if (it->second.min_fail <= need) return -1;
        }
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                int ch = prove(f.restrict_var(v, 1), need - 1);
                if (ch >= 0) return emit(f, need, "PIN_1", {v, 1, ch});
                memo[key].min_fail = min(memo[key].min_fail, need);
                return -1;
            }
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int sn = 0; uint64_t em = f.ess_mask;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1;
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                    int ch = prove(f.restrict_var(v, 0), need - 1);
                    if (ch >= 0) return emit(f, need, "PIN_1", {v, 0, ch});
                    memo[key].min_fail = min(memo[key].min_fail, need);
                    return -1;
                }
                sigs[sn++] = sig;
            }
        }
        int nv = f.num_ess();
        if (nv <= 1) return -1;
        if (need <= nv - 1) return emit(f, need, "ESS", {});
        if (need == nv) {
            if (!is_read_once(f)) return emit(f, need, "NON_RO", {});
            memo[key].min_fail = min(memo[key].min_fail, need);
            return -1;
        }
        if (nv == 2) { memo[key].min_fail = min(memo[key].min_fail, need); return -1; }
        if (++nodes > max_nodes) return -1;

        int vars[64], n = 0; uint64_t em = f.ess_mask;
        while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
        vector<CNF> f0(n), f1(n);
        for (int i = 0; i < n; i++) { f0[i] = f.restrict_var(vars[i], 0); f1[i] = f.restrict_var(vars[i], 1); }

        for (int i = 0; i < n; i++) {
            if (!f0[i].is_const()) { int ch = prove(f0[i], need - 1); if (ch >= 0) return emit(f, need, "PIN_1", {vars[i], 0, ch}); }
            if (!f1[i].is_const()) { int ch = prove(f1[i], need - 1); if (ch >= 0) return emit(f, need, "PIN_1", {vars[i], 1, ch}); }
        }
        for (int i = 0; i < n; i++) {
            if (!f0[i].is_const() && !f1[i].is_const()) {
                int c0 = prove(f0[i], need - 2);
                if (c0 >= 0) { int c1 = prove(f1[i], need - 2); if (c1 >= 0) return emit(f, need, "SPLIT_2", {vars[i], c0, c1}); }
            }
        }
        vector<int> f1_idx, f1_ctrl, f1_proof;
        for (int i = 0; i < n; i++) {
            int p0 = !f0[i].is_const() ? prove(f0[i], need - 2) : -1;
            int p1 = !f1[i].is_const() ? prove(f1[i], need - 2) : -1;
            if (p0 >= 0 && p1 < 0) { f1_idx.push_back(i); f1_ctrl.push_back(1); f1_proof.push_back(p0); }
            else if (p1 >= 0 && p0 < 0) { f1_idx.push_back(i); f1_ctrl.push_back(0); f1_proof.push_back(p1); }
        }
        int nf1 = (int)f1_idx.size();
        for (int p = 0; p < nf1; p++) for (int q = p + 1; q < nf1; q++) {
            int i = f1_idx[p], a1 = f1_ctrl[p], pr1 = f1_proof[p];
            int j = f1_idx[q], a2 = f1_ctrl[q], pr2 = f1_proof[q];
            int v1 = vars[i], v2 = vars[j];
            const CNF& fc1 = (a1 == 0 ? f0[i] : f1[i]);
            const CNF& fc2 = (a2 == 0 ? f0[j] : f1[j]);
            bool can_share = (!fc1.depends_on(v2) && !fc2.depends_on(v1) && fc1.clauses == fc2.clauses);
            int share_kill_mode = 0, share_kill_step = -1;
            if (can_share) {
                CNF fnn = (a1 == 0 ? f1[i] : f0[i]).restrict_var(v2, 1 - a2);
                int s1 = !fc1.is_const() ? prove(fc1, need - 2) : -1;
                if (s1 >= 0) { share_kill_mode = 1; share_kill_step = s1; }
                else {
                    int s2 = !fnn.is_const() ? prove(fnn, need - 1) : -1;
                    if (s2 >= 0) { share_kill_mode = 2; share_kill_step = s2; }
                    else continue;
                }
            }
            CNF fnn = (a1 == 0 ? f1[i] : f0[i]).restrict_var(v2, 1 - a2);
            if (!fnn.is_const()) { int ch = prove(fnn, need - 2); if (ch >= 0) return emit(f, need, "F1_PAIR_NN", {v1, a1, pr1, v2, a2, pr2, share_kill_mode, share_kill_step, ch}); }
            CNF fcn = fc1.restrict_var(v2, 1 - a2);
            if (!fcn.is_const()) { int ch = prove(fcn, need - 3); if (ch >= 0) return emit(f, need, "F1_PAIR_CN", {v1, a1, pr1, v2, a2, pr2, share_kill_mode, share_kill_step, ch}); }
            CNF fnc = (a1 == 0 ? f1[i] : f0[i]).restrict_var(v2, a2);
            if (!fnc.is_const()) { int ch = prove(fnc, need - 3); if (ch >= 0) return emit(f, need, "F1_PAIR_NC", {v1, a1, pr1, v2, a2, pr2, share_kill_mode, share_kill_step, ch}); }
            if (fc1.depends_on(v2) && fc2.depends_on(v1)) {
                CNF fcc = fc1.restrict_var(v2, a2);
                if (!fc1.is_const() && !fc2.is_const() && !fcc.is_const()) {
                    int c1 = prove(fc1, need - 3);
                    if (c1 >= 0) {
                        int c2 = prove(fc2, need - 3);
                        if (c2 >= 0) {
                            int cc = prove(fcc, need - 4);
                            if (cc >= 0) return emit(f, need, "F1_PAIR_CC", {v1, a1, pr1, v2, a2, pr2, share_kill_mode, share_kill_step, c1, c2, cc});
                        }
                    }
                }
            }
        }
        // FIRST_GATE (km 1..9 original + km=10 Rule A + km=11,12 Rule B + km=13,14 Rule C zero-slack F1 wire-counting)
        vector<int> fg_args;
        bool fg = true;
        for (int i = 0; i < n && fg; i++) for (int j = i + 1; j < n && fg; j++) {
            int x = vars[i], y = vars[j];
            for (int a = 0; a <= 1 && fg; a++) for (int b = 0; b <= 1 && fg; b++) {
                const CNF& fxc = (a == 0 ? f0[i] : f1[i]);
                const CNF& fxnc = (a == 0 ? f1[i] : f0[i]);
                const CNF& fyc = (b == 0 ? f0[j] : f1[j]);
                const CNF& fync = (b == 0 ? f1[j] : f0[j]);
                int dy = fxc.depends_on(y) ? 2 : 1;
                int dx = fyc.depends_on(x) ? 2 : 1;
                int kmode = 0, s1 = -1, s2 = -1, s3 = -1, s4 = -1, cv_k = -1, dv_k = -1;
                vector<int> wire_args;
                if (!fxc.is_const()) { s1 = prove(fxc, need - (dx + 1)); if (s1 >= 0) kmode = 1; }
                if (!kmode && !fyc.is_const()) { s1 = prove(fyc, need - (dy + 1)); if (s1 >= 0) kmode = 2; }
                if (!kmode && dx == 2 && !fxnc.is_const()) { s1 = prove(fxnc, need - 2); if (s1 >= 0) kmode = 3; }
                if (!kmode && dy == 2 && !fync.is_const()) { s1 = prove(fync, need - 2); if (s1 >= 0) kmode = 4; }
                if (!kmode && dx == 2 && !fxc.is_const() && !fxnc.is_const()) {
                    s1 = prove(fxc, need - 4);
                    if (s1 >= 0) { s2 = prove(fxnc, need - 3); if (s2 >= 0) kmode = 5; }
                }
                if (!kmode && dy == 2 && !fyc.is_const() && !fync.is_const()) {
                    s1 = prove(fyc, need - 4);
                    if (s1 >= 0) { s2 = prove(fync, need - 3); if (s2 >= 0) kmode = 6; }
                }
                if (!kmode && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const()) {
                    s1 = prove(fxnc, need - 3);
                    if (s1 >= 0) {
                        s2 = prove(fync, need - 3);
                        if (s2 >= 0) {
                            CNF fab = fxc.restrict_var(y, 1 - b), fba = fxnc.restrict_var(y, b);
                            if (!fab.is_const()) { s3 = prove(fab, need - 5); if (s3 >= 0) kmode = 7; }
                            if (!kmode && !fba.is_const()) { s3 = prove(fba, need - 5); if (s3 >= 0) kmode = 8; }
                        }
                    }
                }
                if (!kmode && dx + dy >= 3) {
                    for (int cv = 0; cv <= 1 && !kmode; cv++) {
                        const CNF& fc = cv == 0 ? f0[i] : f1[i]; if (fc.is_const()) continue;
                        for (int dv = 0; dv <= 1 && !kmode; dv++) {
                            CNF fcd = fc.restrict_var(y, dv);
                            if (!fcd.is_const()) { s1 = prove(fcd, need - (dx + dy)); if (s1 >= 0) { kmode = 9; cv_k = cv; dv_k = dv; } }
                        }
                    }
                }
                // Rule A (km=10): dx=2, dy=2, B(fxnc)>=need-3, B(fync)>=need-3, B(fnn)>=need-5, and B(fxc)>=need-5 (side=0) or B(fyc)>=need-5 (side=1)
                if (!kmode && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const() && !fxc.is_const() && !fyc.is_const()) {
                    CNF fnn = fxnc.restrict_var(y, 1 - b);
                    if (!fnn.is_const()) {
                        s1 = prove(fxnc, need - 3);
                        if (s1 >= 0) {
                            s2 = prove(fync, need - 3);
                            if (s2 >= 0) {
                                s3 = prove(fnn, need - 5);
                                if (s3 >= 0) {
                                    s4 = prove(fxc, need - 5);
                                    if (s4 >= 0) { kmode = 10; cv_k = 0; }
                                    else {
                                        s4 = prove(fyc, need - 5);
                                        if (s4 >= 0) { kmode = 10; cv_k = 1; }
                                    }
                                }
                            }
                        }
                    }
                }
                // Rule B (km=11) and Rule C (km=13): dx=2, B(fync)>=need-2, B(fxnc)>=need-3, B(fxc)>=need-5
                if (!kmode && dx == 2 && !fync.is_const() && !fxnc.is_const() && !fxc.is_const() && !fyc.is_const()) {
                    s1 = prove(fync, need - 2);
                    if (s1 >= 0) {
                        s2 = prove(fxnc, need - 3);
                        if (s2 >= 0) {
                            s3 = prove(fxc, need - 5);
                            if (s3 >= 0) {
                                CNF fnn = fxnc.restrict_var(y, 1 - b);
                                if (!fnn.is_const()) {
                                    s4 = prove(fnn, need - 4);
                                    if (s4 >= 0) kmode = 11;
                                }
                                if (!kmode && find_f1_wire_zero_slack(f, need, vars, f0, f1, f1_idx, f1_ctrl, f1_proof, y, wire_args)) {
                                    kmode = 13;
                                }
                            }
                        }
                    }
                }
                // Rule B sym (km=12) and Rule C sym (km=14): dy=2, B(fxnc)>=need-2, B(fync)>=need-3, B(fyc)>=need-5
                if (!kmode && dy == 2 && !fxnc.is_const() && !fync.is_const() && !fyc.is_const() && !fxc.is_const()) {
                    s1 = prove(fxnc, need - 2);
                    if (s1 >= 0) {
                        s2 = prove(fync, need - 3);
                        if (s2 >= 0) {
                            s3 = prove(fyc, need - 5);
                            if (s3 >= 0) {
                                CNF fnn = fxnc.restrict_var(y, 1 - b);
                                if (!fnn.is_const()) {
                                    s4 = prove(fnn, need - 4);
                                    if (s4 >= 0) kmode = 12;
                                }
                                if (!kmode && find_f1_wire_zero_slack(f, need, vars, f0, f1, f1_idx, f1_ctrl, f1_proof, x, wire_args)) {
                                    kmode = 14;
                                }
                            }
                        }
                    }
                }
                if (!kmode) { fg = false; break; }
                fg_args.push_back(x); fg_args.push_back(y); fg_args.push_back(a); fg_args.push_back(b); fg_args.push_back(kmode);
                if (kmode <= 4) fg_args.push_back(s1);
                else if (kmode <= 6) { fg_args.push_back(s1); fg_args.push_back(s2); }
                else if (kmode <= 8) { fg_args.push_back(s1); fg_args.push_back(s2); fg_args.push_back(s3); }
                else if (kmode == 9) { fg_args.push_back(cv_k); fg_args.push_back(dv_k); fg_args.push_back(s1); }
                else if (kmode == 10) { fg_args.push_back(cv_k); fg_args.push_back(s1); fg_args.push_back(s2); fg_args.push_back(s3); fg_args.push_back(s4); }
                else if (kmode == 11 || kmode == 12) { fg_args.push_back(s1); fg_args.push_back(s2); fg_args.push_back(s3); fg_args.push_back(s4); }
                else if (kmode == 13 || kmode == 14) {
                    fg_args.push_back(s1); fg_args.push_back(s2); fg_args.push_back(s3);
                    for (int w : wire_args) fg_args.push_back(w);
                }
            }
        }
        if (fg) return emit(f, need, "FIRST_GATE", move(fg_args));
        memo[key].min_fail = min(memo[key].min_fail, need);
        return -1;
    }

    int prove_q3_19(const CNF& q3) {
        int need = 19;
        vector<CNF> f0(12), f1(12);
        vector<int> s_e0(12), s_e1(12);
        for (int i = 0; i < 12; i++) {
            f0[i] = q3.restrict_var(i, 0); f1[i] = q3.restrict_var(i, 1);
            s_e0[i] = prove(f0[i], 16);
            s_e1[i] = prove(f1[i], 14);
            assert(s_e0[i] >= 0 && s_e1[i] >= 0);
        }
        vector<int> args;
        for (int i = 0; i < 12; i++) { args.push_back(s_e0[i]); args.push_back(s_e1[i]); }
        int adj_cnt = 0, killed_cnt = 0;
        for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) {
            for (int a = 0; a <= 1; a++) for (int b = 0; b <= 1; b++) {
                const CNF& fxc = (a == 0 ? f0[i] : f1[i]);
                const CNF& fxnc = (a == 0 ? f1[i] : f0[i]);
                const CNF& fyc = (b == 0 ? f0[j] : f1[j]);
                const CNF& fync = (b == 0 ? f1[j] : f0[j]);
                int dy = fxc.depends_on(j) ? 2 : 1;
                int dx = fyc.depends_on(i) ? 2 : 1;
                int kmode = 0, s1 = -1, s2 = -1, s3 = -1, s4 = -1, cv_k = -1;
                if (!fxc.is_const()) { s1 = prove(fxc, need - (dx + 1)); if (s1 >= 0) kmode = 1; }
                if (!kmode && !fyc.is_const()) { s1 = prove(fyc, need - (dy + 1)); if (s1 >= 0) kmode = 2; }
                if (!kmode && dx == 2 && !fxnc.is_const()) { s1 = prove(fxnc, need - 2); if (s1 >= 0) kmode = 3; }
                if (!kmode && dy == 2 && !fync.is_const()) { s1 = prove(fync, need - 2); if (s1 >= 0) kmode = 4; }
                if (!kmode && dx == 2 && !fxc.is_const() && !fxnc.is_const()) {
                    s1 = prove(fxc, need - 4);
                    if (s1 >= 0) { s2 = prove(fxnc, need - 3); if (s2 >= 0) kmode = 5; }
                }
                if (!kmode && dy == 2 && !fyc.is_const() && !fync.is_const()) {
                    s1 = prove(fyc, need - 4);
                    if (s1 >= 0) { s2 = prove(fync, need - 3); if (s2 >= 0) kmode = 6; }
                }
                if (!kmode && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const() && !fxc.is_const() && !fyc.is_const()) {
                    CNF fnn = fxnc.restrict_var(j, 1 - b);
                    if (!fnn.is_const()) {
                        s1 = prove(fxnc, need - 3);
                        s2 = prove(fync, need - 3);
                        s3 = prove(fnn, need - 5);
                        if (s1 >= 0 && s2 >= 0 && s3 >= 0) {
                            s4 = prove(fxc, need - 5);
                            if (s4 >= 0) { kmode = 10; cv_k = 0; }
                        }
                    }
                }
                if (kmode) {
                    killed_cnt++;
                    args.push_back(i); args.push_back(j); args.push_back(a); args.push_back(b); args.push_back(kmode);
                    if (kmode <= 4) args.push_back(s1);
                    else if (kmode <= 6) { args.push_back(s1); args.push_back(s2); }
                    else if (kmode == 10) { args.push_back(cv_k); args.push_back(s1); args.push_back(s2); args.push_back(s3); args.push_back(s4); }
                } else {
                    assert(a == 1 && b == 1);
                    int z = -1;
                    for (uint64_t c : q3.clauses) {
                        if (((c >> i) & 1ULL) && ((c >> j) & 1ULL)) {
                            uint64_t rem = c & ~(1ULL << i) & ~(1ULL << j);
                            assert(__builtin_popcountll(rem) == 1);
                            z = __builtin_ctzll(rem);
                        }
                    }
                    assert(z >= 0);
                    CNF f00 = f0[i].restrict_var(j, 0);
                    CNF f10 = f1[i].restrict_var(j, 0);
                    CNF f01 = f0[i].restrict_var(j, 1);
                    int p00 = prove(f00, 13);
                    int p00_z1 = prove(f00.restrict_var(z, 1), 12);
                    int p10 = prove(f10, 13);
                    int p10_z0 = prove(f10.restrict_var(z, 0), 12);
                    int p01 = prove(f01, 13);
                    int p01_z0 = prove(f01.restrict_var(z, 0), 12);
                    assert(p00 >= 0 && p00_z1 >= 0 && p10 >= 0 && p10_z0 >= 0 && p01 >= 0 && p01_z0 >= 0);
                    adj_cnt++;
                    args.push_back(i); args.push_back(j); args.push_back(a); args.push_back(b); args.push_back(99);
                    args.push_back(z); args.push_back(p00); args.push_back(p00_z1);
                    args.push_back(p10); args.push_back(p10_z0); args.push_back(p01); args.push_back(p01_z0);
                }
            }
        }
        cout << "  Q3_DESCENT_19: killed=" << killed_cnt << ", descent_adj=" << adj_cnt << " (total=" << (killed_cnt+adj_cnt) << ")\n";
        assert(killed_cnt == 240 && adj_cnt == 24);
        return emit(q3, 19, "DAG_DESCENT_FG", move(args));
    }

    void export_cert(const string& path, const string& name, int root_id) {
        vector<int> order;
        unordered_set<int> vis;
        function<void(int)> dfs = [&](int id) {
            if (id < 0 || vis.count(id)) return;
            vis.insert(id);
            const Step& st = steps[id];
            if (st.rule == "PIN_1") dfs(st.args[2]);
            else if (st.rule == "SPLIT_2") { dfs(st.args[1]); dfs(st.args[2]); }
            else if (st.rule == "F1_PAIR_NN" || st.rule == "F1_PAIR_CN" || st.rule == "F1_PAIR_NC") {
                dfs(st.args[2]); dfs(st.args[5]);
                if (st.args[6] > 0) dfs(st.args[7]);
                dfs(st.args[8]);
            } else if (st.rule == "F1_PAIR_CC") {
                dfs(st.args[2]); dfs(st.args[5]);
                if (st.args[6] > 0) dfs(st.args[7]);
                dfs(st.args[8]); dfs(st.args[9]); dfs(st.args[10]);
            } else if (st.rule == "FIRST_GATE") {
                size_t p = 0;
                while (p < st.args.size()) {
                    int km = st.args[p + 4];
                    if (km <= 4) { dfs(st.args[p + 5]); p += 6; }
                    else if (km <= 6) { dfs(st.args[p + 5]); dfs(st.args[p + 6]); p += 7; }
                    else if (km <= 8) { dfs(st.args[p + 5]); dfs(st.args[p + 6]); dfs(st.args[p + 7]); p += 8; }
                    else if (km == 9) { dfs(st.args[p + 7]); p += 8; }
                    else if (km == 10) { dfs(st.args[p + 6]); dfs(st.args[p + 7]); dfs(st.args[p + 8]); dfs(st.args[p + 9]); p += 10; }
                    else if (km == 11 || km == 12) { dfs(st.args[p + 5]); dfs(st.args[p + 6]); dfs(st.args[p + 7]); dfs(st.args[p + 8]); p += 9; }
                    else if (km == 13 || km == 14) {
                        dfs(st.args[p + 5]); dfs(st.args[p + 6]); dfs(st.args[p + 7]);
                        int uc = st.args[p + 8];
                        for (int k = 0; k < uc; k++) dfs(st.args[p + 9 + 3*k + 2]);
                        dfs(st.args[p + 9 + 3*uc]);
                        p += 10 + 3*uc;
                    }
                }
            } else if (st.rule == "DAG_DESCENT_FG") {
                for (int i = 0; i < 24; i++) dfs(st.args[i]);
                size_t p = 24;
                while (p < st.args.size()) {
                    int km = st.args[p + 4];
                    if (km <= 4) { dfs(st.args[p + 5]); p += 6; }
                    else if (km <= 6) { dfs(st.args[p + 5]); dfs(st.args[p + 6]); p += 7; }
                    else if (km == 10) { dfs(st.args[p + 6]); dfs(st.args[p + 7]); dfs(st.args[p + 8]); dfs(st.args[p + 9]); p += 10; }
                    else if (km == 99) {
                        for (int k = 6; k <= 11; k++) dfs(st.args[p + k]);
                        p += 12;
                    }
                }
            }
            order.push_back(id);
        };
        dfs(root_id);
        unordered_map<int, int> remap;
        for (int i = 0; i < (int)order.size(); i++) remap[order[i]] = i;
        ofstream out(path);
        out << "CERT " << name << " " << order.size() << "\n";
        for (int old_id : order) {
            const Step& st = steps[old_id];
            out << remap[old_id] << " " << st.need << " " << st.clauses.size();
            for (uint64_t c : st.clauses) out << " " << c;
            out << " " << st.rule;
            if (st.rule == "PIN_1") {
                out << " " << st.args[0] << " " << st.args[1] << " " << remap[st.args[2]];
            } else if (st.rule == "SPLIT_2") {
                out << " " << st.args[0] << " " << remap[st.args[1]] << " " << remap[st.args[2]];
            } else if (st.rule == "F1_PAIR_NN" || st.rule == "F1_PAIR_CN" || st.rule == "F1_PAIR_NC") {
                out << " " << st.args[0] << " " << st.args[1] << " " << remap[st.args[2]]
                    << " " << st.args[3] << " " << st.args[4] << " " << remap[st.args[5]]
                    << " " << st.args[6] << " " << (st.args[6] > 0 ? remap[st.args[7]] : -1)
                    << " " << remap[st.args[8]];
            } else if (st.rule == "F1_PAIR_CC") {
                out << " " << st.args[0] << " " << st.args[1] << " " << remap[st.args[2]]
                    << " " << st.args[3] << " " << st.args[4] << " " << remap[st.args[5]]
                    << " " << st.args[6] << " " << (st.args[6] > 0 ? remap[st.args[7]] : -1)
                    << " " << remap[st.args[8]] << " " << remap[st.args[9]] << " " << remap[st.args[10]];
            } else if (st.rule == "FIRST_GATE") {
                size_t p = 0;
                while (p < st.args.size()) {
                    int km = st.args[p + 4];
                    out << " " << st.args[p] << " " << st.args[p+1] << " " << st.args[p+2] << " " << st.args[p+3] << " " << km;
                    if (km <= 4) { out << " " << remap[st.args[p+5]]; p += 6; }
                    else if (km <= 6) { out << " " << remap[st.args[p+5]] << " " << remap[st.args[p+6]]; p += 7; }
                    else if (km <= 8) { out << " " << remap[st.args[p+5]] << " " << remap[st.args[p+6]] << " " << remap[st.args[p+7]]; p += 8; }
                    else if (km == 9) { out << " " << st.args[p+5] << " " << st.args[p+6] << " " << remap[st.args[p+7]]; p += 8; }
                    else if (km == 10) { out << " " << st.args[p+5] << " " << remap[st.args[p+6]] << " " << remap[st.args[p+7]] << " " << remap[st.args[p+8]] << " " << remap[st.args[p+9]]; p += 10; }
                    else if (km == 11 || km == 12) { out << " " << remap[st.args[p+5]] << " " << remap[st.args[p+6]] << " " << remap[st.args[p+7]] << " " << remap[st.args[p+8]]; p += 9; }
                    else if (km == 13 || km == 14) {
                        out << " " << remap[st.args[p+5]] << " " << remap[st.args[p+6]] << " " << remap[st.args[p+7]];
                        int uc = st.args[p+8];
                        out << " " << uc;
                        for (int k = 0; k < uc; k++) out << " " << st.args[p+9+3*k] << " " << st.args[p+9+3*k+1] << " " << remap[st.args[p+9+3*k+2]];
                        out << " " << remap[st.args[p+9+3*uc]];
                        p += 10 + 3*uc;
                    }
                }
            } else if (st.rule == "DAG_DESCENT_FG") {
                for (int i = 0; i < 24; i++) out << " " << remap[st.args[i]];
                size_t p = 24;
                while (p < st.args.size()) {
                    int km = st.args[p + 4];
                    out << " " << st.args[p] << " " << st.args[p+1] << " " << st.args[p+2] << " " << st.args[p+3] << " " << km;
                    if (km <= 4) { out << " " << remap[st.args[p+5]]; p += 6; }
                    else if (km <= 6) { out << " " << remap[st.args[p+5]] << " " << remap[st.args[p+6]]; p += 7; }
                    else if (km == 10) { out << " " << st.args[p+5] << " " << remap[st.args[p+6]] << " " << remap[st.args[p+7]] << " " << remap[st.args[p+8]] << " " << remap[st.args[p+9]]; p += 10; }
                    else if (km == 99) {
                        out << " " << st.args[p+5];
                        for (int k = 6; k <= 11; k++) out << " " << remap[st.args[p+k]];
                        p += 12;
                    }
                }
            }
            out << "\n";
        }
        cout << "  EXPORTED " << setw(20) << name << ": need>=" << steps[root_id].need
             << " | cert_steps=" << order.size() << " (search_nodes=" << nodes << ")\n" << flush;
    }
};

int main(int argc, char** argv) {
    string outdir = (argc > 1 ? string(argv[1]) : string("./certs/"));
    if (!outdir.empty() && outdir.back() != '/') outdir += '/';
    system(("mkdir -p " + outdir).c_str());

    CNF q3; q3.clauses.assign(8, 0);
    map<pair<int,int>, int> eid;
    int ei = 0;
    for (int u = 0; u < 8; u++) for (int b = 0; b < 3; b++) {
        int v = u ^ (1 << b);
        if (u < v) { q3.clauses[u] |= 1ULL << ei; q3.clauses[v] |= 1ULL << ei; eid[{u, v}] = ei++; }
    }
    q3.normalize();

    {
        CertSolver s;
        CNF sub = q3.restrict_var(eid[{0,1}], 0).restrict_var(eid[{2,3}], 0)
                    .restrict_var(eid[{0,2}], 1).restrict_var(eid[{4,6}], 0);
        int rid = s.prove(sub, 10);
        assert(rid >= 0);
        s.export_cert(outdir + "Q3_par00_sub8_10.cert", "Q3_par00_sub8_10", rid);
    }
    {
        CertSolver s;
        CNF par = q3.restrict_var(eid[{0,1}], 0).restrict_var(eid[{2,3}], 0);
        int rid = s.prove(par, 14);
        assert(rid >= 0);
        s.export_cert(outdir + "COVER_Q3_par00_14.cert", "COVER_Q3_par00_14", rid);
    }
    {
        CertSolver s;
        int rid = s.prove_q3_19(q3);
        assert(rid >= 0);
        s.export_cert(outdir + "COVER_Q3_19.cert", "COVER_Q3_19", rid);
    }
    return 0;
}
