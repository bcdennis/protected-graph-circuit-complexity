#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// EMITS COMPLETE MINIMAL STANDALONE SYMBOLIC CERTIFICATE FOR:
//   THEOREM (GENERAL FREE-COMPLEMENT U_2 INFINITE R34 LADDER):
//     B(F_k) = B_mon(F_k) = 7k - 5 for ALL k >= 1!
//
// Uses ONLY THREE self-transferring hypotheses on T:
//   BASE_H0: B(T(0,0))          >= B0
//   BASE_H4: B(Pend(g)_noxg(T)) >= B0 + 2
//   BASE_H1: B(T(1,0))          >= B0 - 2
// and ONLY FIVE tail-invariant FC-U_2-sound rules:
//   REDUCE_UNIT, REDUCE_DUP, PIN_1, SPLIT_2, F1_XESS_PAIR!

struct SymState {
    vector<uint64_t> clauses;
    bool g_sat = false, w_sat = false;
    uint64_t g_mask = 0, w_mask = 0;
    uint64_t ess_mask = 0;
    bool dead_const0 = false;

    int normalize() {
        for (uint64_t c : clauses) if (c == 0) {
            clauses.assign(1, 0); g_sat = w_sat = true; g_mask = w_mask = ess_mask = 0;
            dead_const0 = true; return 0;
        }
        dead_const0 = false;
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep; keep.reserve(clauses.size());
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        if (g_sat) g_mask = 0;
        else { for (uint64_t c : clauses) if ((c & g_mask) == c) { g_sat = true; g_mask = 0; break; } }
        if (w_sat) w_mask = 0;
        else { for (uint64_t c : clauses) if ((c & w_mask) == c) { w_sat = true; w_mask = 0; break; } }
        ess_mask = (g_sat ? 0 : g_mask) | (w_sat ? 0 : w_mask);
        for (uint64_t c : clauses) ess_mask |= c;
        return 2;
    }

    SymState restrict_var(int v, int val) const {
        SymState r = *this;
        if (r.dead_const0) return r;
        uint64_t bit = 1ULL << v;
        vector<uint64_t> nc; nc.reserve(r.clauses.size());
        if (val == 1) {
            for (uint64_t c : r.clauses) if (!(c & bit)) nc.push_back(c);
            if (!r.g_sat && (r.g_mask & bit)) { r.g_sat = true; r.g_mask = 0; }
            if (!r.w_sat && (r.w_mask & bit)) { r.w_sat = true; r.w_mask = 0; }
        } else {
            for (uint64_t c : r.clauses) nc.push_back(c & ~bit);
            if (!r.g_sat) r.g_mask &= ~bit;
            if (!r.w_sat) r.w_mask &= ~bit;
        }
        r.clauses.swap(nc);
        r.normalize();
        return r;
    }
    bool is_const0() const { return dead_const0; }
    bool depends_on(int v) const { return !dead_const0 && ((ess_mask >> v) & 1ULL); }
};

struct SymKey {
    vector<uint64_t> clauses;
    bool g_sat, w_sat;
    uint64_t g_mask, w_mask;
    bool operator==(const SymKey& o) const {
        return g_sat == o.g_sat && w_sat == o.w_sat && g_mask == o.g_mask && w_mask == o.w_mask && clauses == o.clauses;
    }
};
struct SymKeyHash {
    size_t operator()(const SymKey& k) const {
        size_t h = k.clauses.size() ^ (k.g_mask * 0x9e3779b97f4a7c15ULL) ^ (k.w_mask * 0x517cc1b727220a95ULL)
                   ^ ((size_t)k.g_sat << 1) ^ ((size_t)k.w_sat << 2);
        for (uint64_t c : k.clauses) h ^= std::hash<uint64_t>{}(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

struct SymNode {
    int id;
    SymState state;
    int target;
    string rule;
    string extra_json;
    vector<int> children;
};

struct SymCertEmitter {
    vector<SymNode> nodes;
    unordered_map<SymKey, pair<int, int>, SymKeyHash> memo;

    int add_node(const SymState& s, int target, const string& rule, const string& extra, vector<int> ch) {
        SymKey key{s.clauses, s.g_sat, s.w_sat, s.g_mask, s.w_mask};
        auto it = memo.find(key);
        if (it != memo.end() && it->second.first >= 0 && nodes[it->second.first].target >= target) {
            return it->second.first;
        }
        int id = (int)nodes.size();
        nodes.push_back({id, s, target, rule, extra, std::move(ch)});
        if (it == memo.end()) memo[key] = {id, 999};
        else it->second.first = id;
        return id;
    }

    pair<int, string> base_lb(const SymState& s) const {
        uint64_t pre_mask = 0; for (uint64_t c : s.clauses) pre_mask |= c;
        uint64_t gm = s.g_sat ? 0 : s.g_mask;
        uint64_t wm = s.w_sat ? 0 : s.w_mask;
        uint64_t g_priv = gm & ~pre_mask & ~wm;
        uint64_t w_priv = wm & ~pre_mask & ~gm;
        uint64_t g_ext = gm & ~g_priv;
        uint64_t w_ext = wm & ~w_priv;
        int n_gpriv = __builtin_popcountll(g_priv), n_wpriv = __builtin_popcountll(w_priv);

        if (s.clauses.empty() && g_ext == 0 && w_ext == 0) {
            if (!s.g_sat && !s.w_sat && n_gpriv == 1 && n_wpriv == 1) return {0, "BASE_H0"};
            if (s.g_sat && !s.w_sat && n_wpriv == 1) return {-2, "BASE_H1"};
        }
        if (s.clauses.size() == 1 && !s.g_sat && !s.w_sat) {
            uint64_t c = s.clauses[0];
            if (__builtin_popcountll(c) == 2 && __builtin_popcountll(g_ext) == 1 && w_ext == 0 &&
                (c & g_ext) == g_ext && n_gpriv == 0 && n_wpriv == 1) {
                return {2, "BASE_H4"};
            }
        }
        return {-999, ""};
    }

    int prove(const SymState& s, int target) {
        if (s.is_const0()) return -1;
        SymKey key{s.clauses, s.g_sat, s.w_sat, s.g_mask, s.w_mask};
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= 0 && nodes[it->second.first].target >= target) return it->second.first;
            if (it->second.second <= target) return -1;
        } else memo[key] = {-1, 999};

        auto [blb, brule] = base_lb(s);
        if (blb >= target) return add_node(s, blb, brule, "\"lb\":" + to_string(blb), {});

        for (uint64_t c : s.clauses) if (__builtin_popcountll(c) == 1) {
            int v = __builtin_ctzll(c);
            int ch = prove(s.restrict_var(v, 1), target - 1);
            if (ch >= 0) return add_node(s, nodes[ch].target + 1, "REDUCE_UNIT",
                                         "\"v\":" + to_string(v) + ",\"child\":" + to_string(ch), {ch});
            memo[key].second = min(memo[key].second, target);
            return -1;
        }
        int m = (int)s.clauses.size();
        vector<int> vars; uint64_t em = s.ess_mask;
        while (em) { vars.push_back(__builtin_ctzll(em)); em &= em - 1; }
        int nv = (int)vars.size();
        {
            uint64_t sigs[64]; int vs[64]; int sn = 0;
            for (int v : vars) {
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((s.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                if (!s.g_sat && ((s.g_mask >> v) & 1ULL)) sig |= 1ULL << m;
                if (!s.w_sat && ((s.w_mask >> v) & 1ULL)) sig |= 1ULL << (m + 1);
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                    int ch = prove(s.restrict_var(v, 0), target - 1);
                    if (ch >= 0) return add_node(s, nodes[ch].target + 1, "REDUCE_DUP",
                                                 "\"u\":" + to_string(vs[j]) + ",\"v\":" + to_string(v) + ",\"child\":" + to_string(ch), {ch});
                    memo[key].second = min(memo[key].second, target);
                    return -1;
                }
                sigs[sn] = sig; vs[sn] = v; sn++;
            }
        }
        if (nv == 0) { memo[key].second = min(memo[key].second, target); return -1; }

        vector<SymState> f0(nv), f1(nv);
        for (int i = 0; i < nv; i++) { f0[i] = s.restrict_var(vars[i], 0); f1[i] = s.restrict_var(vars[i], 1); }
        vector<int> c0_id(nv, -1), c1_id(nv, -1), d0(nv, 999), d1(nv, 999);
        auto gs = [&](int i, int val, int req) -> int {
            const SymState& sub = (val == 0) ? f0[i] : f1[i];
            if (sub.is_const0()) return -1;
            int& cid = (val == 0) ? c0_id[i] : c1_id[i];
            int& fl  = (val == 0) ? d0[i] : d1[i];
            if (cid >= 0 && nodes[cid].target >= req) return cid;
            if (fl <= req) return -1;
            int r = prove(sub, req);
            if (r >= 0) cid = r; else fl = min(fl, req);
            return r;
        };

        for (int i = 0; i < nv; i++) {
            int r0 = gs(i, 0, target - 1);
            if (r0 >= 0) return add_node(s, nodes[r0].target + 1, "PIN_1",
                                         "\"v\":" + to_string(vars[i]) + ",\"val\":0,\"child\":" + to_string(r0), {r0});
            int r1 = gs(i, 1, target - 1);
            if (r1 >= 0) return add_node(s, nodes[r1].target + 1, "PIN_1",
                                         "\"v\":" + to_string(vars[i]) + ",\"val\":1,\"child\":" + to_string(r1), {r1});
        }
        vector<tuple<int, int, int>> f1v;
        for (int i = 0; i < nv; i++) {
            int r0 = gs(i, 0, target - 2), r1 = gs(i, 1, target - 2);
            if (r0 >= 0 && r1 >= 0) {
                int lb = min(nodes[r0].target, nodes[r1].target) + 2;
                return add_node(s, lb, "SPLIT_2",
                                "\"v\":" + to_string(vars[i]) + ",\"c0\":" + to_string(r0) + ",\"c1\":" + to_string(r1), {r0, r1});
            }
            if (r0 >= 0) f1v.push_back({i, 1, r0});
            else if (r1 >= 0) f1v.push_back({i, 0, r1});
        }
        for (size_t pi = 0; pi < f1v.size(); pi++) for (size_t pj = pi + 1; pj < f1v.size(); pj++) {
            auto [i, a1, w1] = f1v[pi];
            auto [j, a2, w2] = f1v[pj];
            int v1 = vars[i], v2 = vars[j];
            const SymState& fa1 = a1==0?f0[i]:f1[i], &fa2 = a2==0?f0[j]:f1[j];
            if (fa1.depends_on(v2) && fa2.depends_on(v1)) {
                SymState faa = fa1.restrict_var(v2, a2);
                if (!faa.is_const0()) {
                    int r = prove(faa, target - 4);
                    if (r >= 0) {
                        return add_node(s, target, "F1_XESS_PAIR",
                                        "\"v1\":" + to_string(v1) + ",\"a1\":" + to_string(a1) + ",\"w1\":" + to_string(w1) +
                                        ",\"v2\":" + to_string(v2) + ",\"a2\":" + to_string(a2) + ",\"w2\":" + to_string(w2) +
                                        ",\"caa\":" + to_string(r), {w1, w2, r});
                    }
                }
            }
        }
        memo[key].second = min(memo[key].second, target);
        return -1;
    }

    string state_json(const SymState& s) const {
        string out = "{\"clauses\":[";
        for (size_t i = 0; i < s.clauses.size(); i++) { if (i) out += ","; out += to_string(s.clauses[i]); }
        out += "],\"g_sat\":" + string(s.g_sat ? "true" : "false") +
               ",\"w_sat\":" + string(s.w_sat ? "true" : "false") +
               ",\"g_mask\":" + to_string(s.g_mask) +
               ",\"w_mask\":" + to_string(s.w_mask) + "}";
        return out;
    }
};

int main(int argc, char** argv) {
    string out_path = (argc > 1) ? argv[1] : "u2_inf_sym.jsonl";

    SymState F_ddq;
    F_ddq.g_mask = (1ULL<<0)|(1ULL<<3);
    F_ddq.w_mask = (1ULL<<1)|(1ULL<<4);
    F_ddq.clauses = {
        (1ULL<<2)|(1ULL<<5)|(1ULL<<3),
        (1ULL<<2)|(1ULL<<4)|(1ULL<<6),
        (1ULL<<6)|(1ULL<<7)
    };
    F_ddq.normalize();

    SymState Q_next;
    Q_next.g_mask = (1ULL<<0)|(1ULL<<3);
    Q_next.w_mask = (1ULL<<1)|(1ULL<<4);
    Q_next.clauses = {
        (1ULL<<2)|(1ULL<<5)|(1ULL<<3),
        (1ULL<<2)|(1ULL<<8)|(1ULL<<4)
    };
    Q_next.normalize();

    SymState Q_next_t10 = Q_next.restrict_var(8, 1);

    SymCertEmitter em;
    vector<pair<string, int>> goals;
    auto add_goal = [&](string nm, const SymState& s, int tgt) {
        int id = em.prove(s, tgt);
        assert(id >= 0);
        goals.push_back({nm, id});
        cout << "  PROVED " << setw(24) << left << nm << " >= B0 + " << em.nodes[id].target << "\n";
    };

    add_goal("H0_next:T+rung",      Q_next,                                                7);
    add_goal("H1_next:T'(1,0)",     Q_next_t10,                                            5);
    add_goal("DDQ_cof:xg=0",        F_ddq.restrict_var(0,0),                               7);
    add_goal("DDQ_cof:xg=1",        F_ddq.restrict_var(0,1),                               6);
    add_goal("DDQ_cof:xw=0",        F_ddq.restrict_var(1,0),                               7);
    add_goal("DDQ_cof:r=0",         F_ddq.restrict_var(2,0),                               7);
    add_goal("DDQ_cof:tg=0",        F_ddq.restrict_var(3,0),                               7);
    add_goal("DDQ_cof:tw=0",        F_ddq.restrict_var(4,0),                               7);
    add_goal("DDQ_cof:ewp=0",       F_ddq.restrict_var(5,0),                               7);
    add_goal("DDQ_cof:ewp=1",       F_ddq.restrict_var(5,1),                               6);
    add_goal("DDQ_cof:p=0",         F_ddq.restrict_var(6,0),                               6);
    add_goal("DDQ_cof:p=1",         F_ddq.restrict_var(6,1),                               5);
    add_goal("DDQ_cof:u=0",         F_ddq.restrict_var(7,0),                               6);
    add_goal("DDQ_cof:u=1",         F_ddq.restrict_var(7,1),                               7);
    add_goal("DDQ_A1:xg1_ewp1_tg1", F_ddq.restrict_var(0,1).restrict_var(5,1).restrict_var(3,1), 3);
    add_goal("DDQ_A2:r1_ewp1_u0",   F_ddq.restrict_var(2,1).restrict_var(5,1).restrict_var(7,0), 3);

    vector<int> order;
    unordered_map<int, int> remap;
    function<int(int)> dfs = [&](int id) -> int {
        auto it = remap.find(id);
        if (it != remap.end()) return it->second;
        for (int ch : em.nodes[id].children) dfs(ch);
        int nid = (int)order.size();
        remap[id] = nid;
        order.push_back(id);
        return nid;
    };
    for (auto& [nm, id] : goals) dfs(id);

    ofstream out(out_path);
    out << "{\"format\":\"u2_inf_sym_v1\",\"mode\":\"free_complement\",\"hypotheses\":["
        << "\"BASE_H0: B(T(0,0)) >= B0\","
        << "\"BASE_H4: B(Pend(g)_noxg(T)) >= B0 + 2\","
        << "\"BASE_H1: B(T(1,0)) >= B0 - 2\"],\"goals\":{";
    for (size_t i = 0; i < goals.size(); i++) {
        if (i) out << ",";
        out << "\"" << goals[i].first << "\":" << remap[goals[i].second];
    }
    out << "}}\n";
    for (int nid = 0; nid < (int)order.size(); nid++) {
        const auto& nr = em.nodes[order[nid]];
        string ex = nr.extra_json;
        for (string key : {"\"child\":", "\"c0\":", "\"c1\":", "\"w1\":", "\"w2\":", "\"caa\":"}) {
            size_t p = ex.find(key);
            if (p != string::npos) {
                size_t val_pos = p + key.size();
                size_t end_pos = ex.find_first_of(",}", val_pos);
                int oldv = stoi(ex.substr(val_pos, end_pos - val_pos));
                if (oldv >= 0) ex.replace(val_pos, end_pos - val_pos, to_string(remap[oldv]));
            }
        }
        out << "{\"id\":" << nid << ",\"state\":" << em.state_json(nr.state)
            << ",\"target\":" << nr.target << ",\"rule\":\"" << nr.rule << "\"," << ex << "}\n";
    }
    out.close();
    cout << "EMITTED " << out_path << " (" << order.size() << " pruned symbolic proof nodes across " << goals.size() << " goals!)\n";
    return 0;
}
