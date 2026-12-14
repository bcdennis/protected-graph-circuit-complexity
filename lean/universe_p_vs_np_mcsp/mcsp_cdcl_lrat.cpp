// mcsp_cdcl_lrat.cpp
// Self-contained C++20 CDCL SAT solver with exact trail-ordered LRAT proof emission.
// Features:
//   - Two-watched literals with blocker literals
//   - VSIDS (binary max-heap, exponential decay) + phase saving
//   - Luby restarts
//   - 1-UIP conflict analysis + recursive clause minimization
//   - Exact forward-propagation-order LRAT hints (including level-0 reason chains)
//   - Level-0 LBD-based learned-clause database reduction with LRAT deletion steps
//   - Internal SAT model verification against every original CNF clause
//
// Build: g++ -O3 -std=c++20 -Wall -Wextra mcsp_cdcl_lrat.cpp -o mcsp_cdcl_lrat
// Usage: ./mcsp_cdcl_lrat <in.cnf> [--lrat <out.lrat>] [--model <out.model>] [--timeout-sec <T>]

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <vector>

namespace {

using Lit = int32_t; // lit = 2 * var + sign (sign 0 = positive, 1 = negative); var >= 0
using Var = int32_t;
using Cid = uint64_t;
using CRef = int32_t;

constexpr CRef CRefUndef = -1;
constexpr int8_t ValUndef = 0;
constexpr int8_t ValTrue = 1;
constexpr int8_t ValFalse = -1;

inline Lit mkLit(Var v, bool neg) { return (v << 1) | (neg ? 1 : 0); }
inline Lit negLit(Lit p) { return p ^ 1; }
inline Var varOf(Lit p) { return p >> 1; }
inline bool signOf(Lit p) { return (p & 1) != 0; }
inline int32_t litToDimacs(Lit p) {
    int32_t v = varOf(p) + 1;
    return signOf(p) ? -v : v;
}

struct Clause {
    Cid cid = 0;
    uint32_t lbd = 0;
    bool learnt = false;
    bool deleted = false;
    std::vector<Lit> lits;
};

struct Watcher {
    CRef cref;
    Lit blocker;
};

// Binary max-heap keyed by VSIDS activity
struct VarOrderHeap {
    const std::vector<double>& activity;
    std::vector<Var> heap;
    std::vector<int32_t> pos;

    explicit VarOrderHeap(const std::vector<double>& act) : activity(act) {}

    void init(int32_t nvars) {
        heap.clear();
        pos.assign(nvars, -1);
        for (Var v = 0; v < nvars; ++v) insert(v);
    }

    bool empty() const { return heap.empty(); }
    bool inHeap(Var v) const { return v < (Var)pos.size() && pos[v] >= 0; }

    bool higher(Var a, Var b) const {
        if (activity[a] != activity[b]) return activity[a] > activity[b];
        return a < b;
    }

    void siftUp(int32_t i) {
        Var v = heap[i];
        while (i > 0) {
            int32_t p = (i - 1) >> 1;
            if (!higher(v, heap[p])) break;
            heap[i] = heap[p];
            pos[heap[i]] = i;
            i = p;
        }
        heap[i] = v;
        pos[v] = i;
    }

    void siftDown(int32_t i) {
        int32_t n = (int32_t)heap.size();
        Var v = heap[i];
        while (true) {
            int32_t l = (i << 1) + 1;
            if (l >= n) break;
            int32_t r = l + 1;
            int32_t best = (r < n && higher(heap[r], heap[l])) ? r : l;
            if (!higher(heap[best], v)) break;
            heap[i] = heap[best];
            pos[heap[i]] = i;
            i = best;
        }
        heap[i] = v;
        pos[v] = i;
    }

    void insert(Var v) {
        if (inHeap(v)) return;
        int32_t i = (int32_t)heap.size();
        heap.push_back(v);
        pos[v] = i;
        siftUp(i);
    }

    void increase(Var v) {
        if (inHeap(v)) siftUp(pos[v]);
    }

    Var popMax() {
        Var top = heap[0];
        pos[top] = -1;
        Var last = heap.back();
        heap.pop_back();
        if (!heap.empty()) {
            heap[0] = last;
            pos[last] = 0;
            siftDown(0);
        }
        return top;
    }
};

static uint64_t luby(uint64_t i) {
    // 1-indexed Luby sequence: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
    uint64_t size = 1;
    uint64_t seq = 0;
    while (size < i + 1) {
        seq++;
        size = 2 * size + 1;
    }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        if (i >= size) i -= size;
    }
    return 1ULL << seq;
}

class CdclLratSolver {
public:
    int32_t num_vars = 0;
    uint64_t num_orig_clauses = 0;
    uint32_t cnf_max_width = 0;

    // Original clauses preserved for SAT model verification
    std::vector<std::vector<Lit>> orig_clauses;

    // Clause DB
    std::vector<Clause> clauses;
    std::vector<CRef> learnt_refs;
    Cid next_cid = 1;
    Cid last_added_cid = 0;

    // Watches indexed by literal (2 * num_vars)
    std::vector<std::vector<Watcher>> watches;

    // Assignment & Trail
    std::vector<int8_t> assign;      // indexed by var: ValUndef / ValTrue / ValFalse
    std::vector<int8_t> saved_phase; // 0 = false, 1 = true (default false)
    std::vector<int32_t> level;
    std::vector<int32_t> trail_pos;
    std::vector<CRef> reason;
    std::vector<Lit> trail;
    std::vector<int32_t> trail_lim;
    size_t qhead = 0;

    // VSIDS
    std::vector<double> activity;
    double var_inc = 1.0;
    double var_decay = 0.95;
    VarOrderHeap order_heap;

    // Conflict analysis scratch
    std::vector<uint8_t> seen;
    std::vector<uint32_t> lbd_stamp;
    uint32_t lbd_epoch = 0;

    // LRAT output
    bool emit_lrat = false;
    FILE* lrat_fp = nullptr;
    std::string lrat_buf;

    // Statistics
    uint64_t decisions = 0;
    uint64_t conflicts = 0;
    uint64_t propagations = 0;
    uint64_t restarts = 0;
    uint64_t lrat_add_steps = 0;
    uint64_t lrat_del_steps = 0;
    uint64_t lrat_total_hints = 0;
    uint64_t lrat_sum_width = 0;
    uint32_t lrat_max_width = 0;
    std::map<uint32_t, uint64_t> width_hist;

    // Timeout
    double timeout_sec = 0.0;
    std::chrono::steady_clock::time_point start_time;
    bool timed_out = false;

    // Reduction parameters
    uint64_t max_learnts = 20000;
    double learnt_inc = 1.15;

    CdclLratSolver() : order_heap(activity) {}

    ~CdclLratSolver() {
        flushLrat();
        if (lrat_fp) {
            fclose(lrat_fp);
            lrat_fp = nullptr;
        }
    }

    inline int8_t litValue(Lit p) const {
        int8_t v = assign[varOf(p)];
        return signOf(p) ? (int8_t)(-v) : v;
    }

    inline int32_t decisionLevel() const { return (int32_t)trail_lim.size(); }

    void flushLrat() {
        if (lrat_fp && !lrat_buf.empty()) {
            fwrite(lrat_buf.data(), 1, lrat_buf.size(), lrat_fp);
            lrat_buf.clear();
        }
    }

    void writeLratAdd(Cid cid, const std::vector<Lit>& lits, const std::vector<Cid>& hints) {
        lrat_add_steps++;
        uint32_t w = (uint32_t)lits.size();
        if (w > lrat_max_width) lrat_max_width = w;
        lrat_sum_width += w;
        lrat_total_hints += hints.size();
        width_hist[w]++;
        last_added_cid = cid;

        if (!emit_lrat || !lrat_fp) return;
        lrat_buf.append(std::to_string(cid));
        for (Lit l : lits) {
            lrat_buf.push_back(' ');
            lrat_buf.append(std::to_string(litToDimacs(l)));
        }
        lrat_buf.append(" 0");
        for (Cid h : hints) {
            lrat_buf.push_back(' ');
            lrat_buf.append(std::to_string(h));
        }
        lrat_buf.append(" 0\n");
        if (lrat_buf.size() >= (1u << 20)) flushLrat();
    }

    void writeLratDel(const std::vector<Cid>& del_ids) {
        if (del_ids.empty()) return;
        lrat_del_steps++;
        if (!emit_lrat || !lrat_fp) return;
        Cid tag = (last_added_cid > 0) ? last_added_cid : (next_cid - 1);
        lrat_buf.append(std::to_string(tag));
        lrat_buf.append(" d");
        for (Cid d : del_ids) {
            lrat_buf.push_back(' ');
            lrat_buf.append(std::to_string(d));
        }
        lrat_buf.append(" 0\n");
        if (lrat_buf.size() >= (1u << 20)) flushLrat();
    }

    void bumpVarActivity(Var v) {
        activity[v] += var_inc;
        if (activity[v] > 1e100) {
            for (double& a : activity) a *= 1e-100;
            var_inc *= 1e-100;
        }
        order_heap.increase(v);
    }

    void decayVarActivity() {
        var_inc /= var_decay;
    }

    void enqueue(Lit p, CRef from) {
        Var v = varOf(p);
        assign[v] = signOf(p) ? ValFalse : ValTrue;
        level[v] = decisionLevel();
        reason[v] = from;
        trail_pos[v] = (int32_t)trail.size();
        trail.push_back(p);
    }

    void attachClause(CRef cr) {
        const Clause& c = clauses[cr];
        watches[negLit(c.lits[0])].push_back({cr, c.lits[1]});
        watches[negLit(c.lits[1])].push_back({cr, c.lits[0]});
    }

    void backtrack(int32_t target_level) {
        if (decisionLevel() <= target_level) return;
        int32_t lim = trail_lim[target_level];
        for (int32_t i = (int32_t)trail.size() - 1; i >= lim; --i) {
            Lit p = trail[i];
            Var v = varOf(p);
            saved_phase[v] = signOf(p) ? 0 : 1;
            assign[v] = ValUndef;
            reason[v] = CRefUndef;
            trail_pos[v] = -1;
            order_heap.insert(v);
        }
        trail.resize(lim);
        trail_lim.resize(target_level);
        qhead = lim;
    }

    CRef propagate() {
        while (qhead < trail.size()) {
            Lit p = trail[qhead++];
            propagations++;
            auto& ws = watches[p];
            size_t i = 0, j = 0;
            CRef confl = CRefUndef;
            while (i < ws.size()) {
                Watcher w = ws[i];
                if (litValue(w.blocker) == ValTrue) {
                    ws[j++] = w;
                    i++;
                    continue;
                }
                CRef cr = w.cref;
                Clause& c = clauses[cr];
                if (c.deleted) {
                    i++;
                    continue;
                }
                Lit false_lit = negLit(p);
                if (c.lits[0] == false_lit) {
                    c.lits[0] = c.lits[1];
                    c.lits[1] = false_lit;
                }
                i++;

                Lit first = c.lits[0];
                Watcher new_w{cr, first};
                if (first != w.blocker && litValue(first) == ValTrue) {
                    ws[j++] = new_w;
                    continue;
                }

                bool found = false;
                for (size_t k = 2; k < c.lits.size(); ++k) {
                    if (litValue(c.lits[k]) != ValFalse) {
                        c.lits[1] = c.lits[k];
                        c.lits[k] = false_lit;
                        watches[negLit(c.lits[1])].push_back(new_w);
                        found = true;
                        break;
                    }
                }
                if (found) continue;

                ws[j++] = new_w;
                if (litValue(first) == ValFalse) {
                    confl = cr;
                    qhead = trail.size();
                    while (i < ws.size()) ws[j++] = ws[i++];
                    break;
                } else {
                    enqueue(first, cr);
                }
            }
            ws.resize(j);
            if (confl != CRefUndef) return confl;
        }
        return CRefUndef;
    }

    // Check if literal q (whose var is currently seen & in learnt) is redundant via
    // recursive self-subsumption, collecting ALL transitive reason trail positions used.
    bool isLitRedundant(Var v, std::vector<int32_t>& extra_resolved, std::vector<Var>& touched_seen) {
        std::vector<Var> stack;
        stack.push_back(v);
        size_t saved_resolved_sz = extra_resolved.size();
        size_t saved_touched_sz = touched_seen.size();

        while (!stack.empty()) {
            Var cur = stack.back();
            stack.pop_back();
            CRef r = reason[cur];
            if (r == CRefUndef) {
                // Decision literal: cannot minimize away
                for (size_t k = saved_touched_sz; k < touched_seen.size(); ++k) {
                    seen[touched_seen[k]] = 0;
                }
                touched_seen.resize(saved_touched_sz);
                extra_resolved.resize(saved_resolved_sz);
                return false;
            }
            extra_resolved.push_back(trail_pos[cur]);
            const Clause& c = clauses[r];
            for (Lit l : c.lits) {
                Var u = varOf(l);
                if (u == cur) continue;
                if (seen[u]) continue;
                if (level[u] == 0) {
                    // Level-0 literal: always eliminable via level-0 chain
                    seen[u] = 1;
                    touched_seen.push_back(u);
                    continue;
                }
                if (reason[u] == CRefUndef) {
                    // Unseen decision literal: abort
                    for (size_t k = saved_touched_sz; k < touched_seen.size(); ++k) {
                        seen[touched_seen[k]] = 0;
                    }
                    touched_seen.resize(saved_touched_sz);
                    extra_resolved.resize(saved_resolved_sz);
                    return false;
                }
                seen[u] = 1;
                touched_seen.push_back(u);
                stack.push_back(u);
            }
        }
        return true;
    }

    // Emit the final empty clause [] from a level-0 conflict clause `confl`.
    void emitEmptyClauseFromLevel0Conflict(CRef confl) {
        std::vector<Var> to_clear;
        std::vector<int32_t> resolved_pos;
        int32_t max_pos = -1;

        for (Lit l : clauses[confl].lits) {
            Var v = varOf(l);
            if (!seen[v]) {
                seen[v] = 1;
                to_clear.push_back(v);
                if (trail_pos[v] > max_pos) max_pos = trail_pos[v];
            }
        }

        for (int32_t idx = max_pos; idx >= 0; --idx) {
            Var v = varOf(trail[idx]);
            if (!seen[v]) continue;
            CRef r = reason[v];
            if (r != CRefUndef) {
                resolved_pos.push_back(idx);
                for (Lit l : clauses[r].lits) {
                    Var u = varOf(l);
                    if (!seen[u]) {
                        seen[u] = 1;
                        to_clear.push_back(u);
                    }
                }
            }
        }

        // Reverse to strictly ascending trail order (forward propagation order!)
        std::reverse(resolved_pos.begin(), resolved_pos.end());
        std::vector<Cid> hints;
        hints.reserve(resolved_pos.size() + 1);
        for (int32_t p : resolved_pos) {
            hints.push_back(clauses[reason[varOf(trail[p])]].cid);
        }
        hints.push_back(clauses[confl].cid);

        Cid empty_cid = next_cid++;
        std::vector<Lit> empty_lits;
        writeLratAdd(empty_cid, empty_lits, hints);

        for (Var v : to_clear) seen[v] = 0;
    }

    // 1-UIP conflict analysis + recursive minimization + exact trail-ordered LRAT hints.
    void analyze(CRef confl, std::vector<Lit>& out_learnt, int32_t& out_btlevel,
                 uint32_t& out_lbd, std::vector<Cid>& out_hints) {
        out_learnt.clear();
        out_learnt.push_back(0); // slot for 1-UIP literal
        out_hints.clear();

        int32_t dl = decisionLevel();
        int32_t pathC = 0;
        Lit p = -1;
        int32_t index = (int32_t)trail.size() - 1;

        std::vector<Var> to_clear;
        std::vector<int32_t> resolved_pos;
        int32_t max_lvl0_pos = -1;

        CRef cur = confl;
        do {
            const Clause& c = clauses[cur];
            for (Lit q : c.lits) {
                Var v = varOf(q);
                if (p != -1 && v == varOf(p)) continue;
                if (!seen[v]) {
                    seen[v] = 1;
                    to_clear.push_back(v);
                    bumpVarActivity(v);
                    if (level[v] == dl) {
                        pathC++;
                    } else if (level[v] > 0) {
                        out_learnt.push_back(q);
                    } else {
                        if (trail_pos[v] > max_lvl0_pos) max_lvl0_pos = trail_pos[v];
                    }
                }
            }

            while (!seen[varOf(trail[index])]) index--;
            p = trail[index];
            Var vp = varOf(p);
            index--;
            pathC--;
            if (pathC > 0) {
                resolved_pos.push_back(trail_pos[vp]);
                cur = reason[vp];
            }
        } while (pathC > 0);

        out_learnt[0] = negLit(p);

        // Recursive clause minimization on out_learnt[1..]
        // Note: any variable currently in `seen` is either:
        //   - in out_learnt,
        //   - resolved at level `dl` (never referenced by a lower-level clause since level < dl!),
        //   - at level 0 (will be resolved down to level-0 units below!).
        // Therefore, a literal q in out_learnt[1..] can only depend on vars at levels <= level[var(q)] < dl,
        // which are strictly in out_learnt[1..] or level 0 or recursively minimized!
        size_t keep = 1;
        std::vector<int32_t> min_resolved;
        std::vector<Var> min_touched;
        for (size_t i = 1; i < out_learnt.size(); ++i) {
            Lit q = out_learnt[i];
            Var v = varOf(q);
            size_t before_t = min_touched.size();
            if (isLitRedundant(v, min_resolved, min_touched)) {
                // Any newly touched level-0 vars must have max_lvl0_pos updated
                for (size_t k = before_t; k < min_touched.size(); ++k) {
                    Var u = min_touched[k];
                    if (level[u] == 0 && trail_pos[u] > max_lvl0_pos) {
                        max_lvl0_pos = trail_pos[u];
                    }
                }
            } else {
                out_learnt[keep++] = q;
            }
        }
        out_learnt.resize(keep);

        for (Var u : min_touched) to_clear.push_back(u);
        for (int32_t rp : min_resolved) resolved_pos.push_back(rp);

        // Now resolve ALL seen level-0 literals backwards down the level-0 prefix of trail!
        if (max_lvl0_pos >= 0) {
            for (int32_t idx = max_lvl0_pos; idx >= 0; --idx) {
                Var v = varOf(trail[idx]);
                if (!seen[v]) continue;
                CRef r = reason[v];
                if (r != CRefUndef) {
                    resolved_pos.push_back(idx);
                    for (Lit l : clauses[r].lits) {
                        Var u = varOf(l);
                        if (!seen[u]) {
                            seen[u] = 1;
                            to_clear.push_back(u);
                        }
                    }
                }
            }
        }

        // Sort resolved trail positions in STRICTLY ASCENDING order and deduplicate.
        // By the Trail-Order RUP Soundness Theorem, this guarantees valid forward-propagation LRAT hints!
        std::sort(resolved_pos.begin(), resolved_pos.end());
        resolved_pos.erase(std::unique(resolved_pos.begin(), resolved_pos.end()), resolved_pos.end());

        out_hints.reserve(resolved_pos.size() + 1);
        for (int32_t tp : resolved_pos) {
            CRef r = reason[varOf(trail[tp])];
            out_hints.push_back(clauses[r].cid);
        }
        out_hints.push_back(clauses[confl].cid);

        // Compute backtrack level and place second watch literal at out_learnt[1]
        if (out_learnt.size() == 1) {
            out_btlevel = 0;
            out_lbd = 1;
        } else {
            size_t max_i = 1;
            int32_t max_lvl = level[varOf(out_learnt[1])];
            for (size_t i = 2; i < out_learnt.size(); ++i) {
                int32_t lv = level[varOf(out_learnt[i])];
                if (lv > max_lvl) {
                    max_lvl = lv;
                    max_i = i;
                }
            }
            std::swap(out_learnt[1], out_learnt[max_i]);
            out_btlevel = max_lvl;

            // Compute LBD
            lbd_epoch++;
            uint32_t lbd = 0;
            for (Lit l : out_learnt) {
                int32_t lv = level[varOf(l)];
                if (lbd_stamp[lv] != lbd_epoch) {
                    lbd_stamp[lv] = lbd_epoch;
                    lbd++;
                }
            }
            out_lbd = lbd;
        }

        for (Var v : to_clear) seen[v] = 0;
    }

    // Safe clause DB reduction at decision level 0
    void reduceDB() {
        // Mark level-0 locked clauses
        std::vector<uint8_t> locked(clauses.size(), 0);
        for (Lit p : trail) {
            CRef r = reason[varOf(p)];
            if (r != CRefUndef) locked[r] = 1;
        }

        // Partition removable learned clauses (keep size <= 2 and LBD <= 2 and locked)
        std::vector<CRef> candidates;
        std::vector<CRef> kept;
        kept.reserve(learnt_refs.size());
        for (CRef cr : learnt_refs) {
            const Clause& c = clauses[cr];
            if (c.deleted) continue;
            if (locked[cr] || c.lits.size() <= 2 || c.lbd <= 2) {
                kept.push_back(cr);
            } else {
                candidates.push_back(cr);
            }
        }

        if (candidates.size() < 500) {
            learnt_refs.swap(kept);
            for (CRef cr : candidates) learnt_refs.push_back(cr);
            return;
        }

        // Sort worst (highest LBD, then largest width) first to delete half
        std::sort(candidates.begin(), candidates.end(), [&](CRef a, CRef b) {
            if (clauses[a].lbd != clauses[b].lbd) return clauses[a].lbd > clauses[b].lbd;
            return clauses[a].lits.size() > clauses[b].lits.size();
        });

        size_t del_count = candidates.size() / 2;
        std::vector<Cid> del_cids;
        del_cids.reserve(del_count);
        for (size_t i = 0; i < del_count; ++i) {
            CRef cr = candidates[i];
            clauses[cr].deleted = true;
            del_cids.push_back(clauses[cr].cid);
        }
        for (size_t i = del_count; i < candidates.size(); ++i) {
            kept.push_back(candidates[i]);
        }
        learnt_refs.swap(kept);
        writeLratDel(del_cids);
        max_learnts = (uint64_t)(max_learnts * learnt_inc) + 1000;
    }

    bool loadDimacs(const std::string& path, bool& immediate_unsat, Cid& empty_orig_cid) {
        immediate_unsat = false;
        empty_orig_cid = 0;

        std::ifstream fin(path);
        if (!fin) {
            std::cerr << "Error: cannot open CNF file " << path << "\n";
            return false;
        }

        int32_t header_vars = 0;
        std::vector<std::vector<int32_t>> raw_clauses;
        std::vector<int32_t> cur;
        int32_t max_v = 0;

        std::string line;
        while (std::getline(fin, line)) {
            size_t pos = 0;
            while (pos < line.size() && (line[pos] == ' ' || line[pos] == '\t' || line[pos] == '\r')) pos++;
            if (pos >= line.size() || line[pos] == 'c') continue;
            if (line[pos] == '%') break;
            if (line[pos] == 'p') {
                std::istringstream iss(line.substr(pos));
                std::string p_tok, fmt;
                int32_t nv = 0, nc = 0;
                if (iss >> p_tok >> fmt >> nv >> nc) {
                    header_vars = std::max(header_vars, nv);
                }
                continue;
            }
            const char* s = line.c_str() + pos;
            while (*s) {
                while (*s == ' ' || *s == '\t' || *s == '\r') ++s;
                if (!*s) break;
                char* endp = nullptr;
                long val = std::strtol(s, &endp, 10);
                if (endp == s) break;
                s = endp;
                if (val == 0) {
                    raw_clauses.push_back(cur);
                    cur.clear();
                } else {
                    int32_t iv = (int32_t)val;
                    int32_t av = std::abs(iv);
                    if (av > max_v) max_v = av;
                    cur.push_back(iv);
                }
            }
        }
        if (!cur.empty()) raw_clauses.push_back(cur);

        num_vars = std::max(header_vars, max_v);
        num_orig_clauses = raw_clauses.size();
        next_cid = num_orig_clauses + 1;
        last_added_cid = num_orig_clauses;

        assign.assign(num_vars, ValUndef);
        saved_phase.assign(num_vars, 0);
        level.assign(num_vars, 0);
        trail_pos.assign(num_vars, -1);
        reason.assign(num_vars, CRefUndef);
        watches.assign(2 * num_vars, {});
        activity.assign(num_vars, 0.0);
        seen.assign(num_vars, 0);
        lbd_stamp.assign(num_vars + 2, 0);
        order_heap.init(num_vars);

        std::vector<std::pair<Lit, CRef>> init_units;
        CRef init_level0_confl = CRefUndef;

        for (size_t i = 0; i < raw_clauses.size(); ++i) {
            Cid cid = (Cid)(i + 1);
            const auto& rc = raw_clauses[i];
            if (rc.size() > cnf_max_width) cnf_max_width = (uint32_t)rc.size();

            std::vector<Lit> orig_lits;
            orig_lits.reserve(rc.size());
            for (int32_t x : rc) {
                orig_lits.push_back(mkLit(std::abs(x) - 1, x < 0));
            }
            orig_clauses.push_back(orig_lits);

            // Deduplicate and check tautology
            std::vector<Lit> lits = orig_lits;
            std::sort(lits.begin(), lits.end());
            lits.erase(std::unique(lits.begin(), lits.end()), lits.end());
            bool taut = false;
            for (size_t k = 1; k < lits.size(); ++k) {
                if (lits[k] == negLit(lits[k - 1])) {
                    taut = true;
                    break;
                }
            }
            if (taut) continue;

            if (lits.empty()) {
                immediate_unsat = true;
                empty_orig_cid = cid;
                continue;
            }

            CRef cr = (CRef)clauses.size();
            Clause cl;
            cl.cid = cid;
            cl.learnt = false;
            cl.lits = std::move(lits);
            clauses.push_back(std::move(cl));

            if (clauses[cr].lits.size() == 1) {
                init_units.push_back({clauses[cr].lits[0], cr});
            } else {
                attachClause(cr);
            }
        }

        if (immediate_unsat) return true;

        // Enqueue initial unit clauses at level 0
        for (auto [u, cr] : init_units) {
            int8_t v = litValue(u);
            if (v == ValTrue) continue;
            if (v == ValFalse) {
                init_level0_confl = cr;
                break;
            }
            enqueue(u, cr);
        }

        if (init_level0_confl != CRefUndef) {
            emitEmptyClauseFromLevel0Conflict(init_level0_confl);
            immediate_unsat = true;
            empty_orig_cid = 0; // already emitted empty clause
            return true;
        }

        return true;
    }

    bool verifyModel() const {
        for (const auto& cl : orig_clauses) {
            bool sat = false;
            for (Lit l : cl) {
                if (litValue(l) == ValTrue) {
                    sat = true;
                    break;
                }
            }
            if (!sat) return false;
        }
        return true;
    }

    // Returns: 1 = SAT, -1 = UNSAT, 0 = TIMEOUT
    int solve(bool immediate_unsat, Cid empty_orig_cid) {
        start_time = std::chrono::steady_clock::now();

        if (immediate_unsat) {
            if (empty_orig_cid != 0) {
                Cid cid = next_cid++;
                writeLratAdd(cid, {}, {empty_orig_cid});
            }
            flushLrat();
            return -1;
        }

        // Initial level-0 propagation
        CRef confl = propagate();
        if (confl != CRefUndef) {
            emitEmptyClauseFromLevel0Conflict(confl);
            flushLrat();
            return -1;
        }

        uint64_t restart_seq = 1;
        uint64_t restart_base = 100;
        uint64_t conflicts_until_restart = restart_base * luby(restart_seq);

        std::vector<Lit> learnt;
        std::vector<Cid> hints;

        while (true) {
            if (timeout_sec > 0.0 && (conflicts & 1023) == 0) {
                double elapsed = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - start_time).count();
                if (elapsed >= timeout_sec) {
                    timed_out = true;
                    flushLrat();
                    return 0;
                }
            }

            confl = propagate();
            if (confl != CRefUndef) {
                conflicts++;
                if (decisionLevel() == 0) {
                    emitEmptyClauseFromLevel0Conflict(confl);
                    flushLrat();
                    return -1;
                }

                int32_t bt_level = 0;
                uint32_t lbd = 0;
                analyze(confl, learnt, bt_level, lbd, hints);
                decayVarActivity();

                Cid new_cid = next_cid++;
                writeLratAdd(new_cid, learnt, hints);

                backtrack(bt_level);

                CRef new_cr = (CRef)clauses.size();
                Clause cl;
                cl.cid = new_cid;
                cl.lbd = lbd;
                cl.learnt = true;
                cl.lits = learnt;
                clauses.push_back(std::move(cl));

                if (clauses[new_cr].lits.size() == 1) {
                    Lit u = clauses[new_cr].lits[0];
                    int8_t val = litValue(u);
                    if (val == ValFalse) {
                        emitEmptyClauseFromLevel0Conflict(new_cr);
                        flushLrat();
                        return -1;
                    }
                    if (val == ValUndef) {
                        enqueue(u, new_cr);
                    }
                } else {
                    learnt_refs.push_back(new_cr);
                    attachClause(new_cr);
                    enqueue(clauses[new_cr].lits[0], new_cr);
                }

                if (conflicts_until_restart > 0) conflicts_until_restart--;
            } else {
                // No conflict: check restart
                if (conflicts_until_restart == 0) {
                    restarts++;
                    backtrack(0);
                    restart_seq++;
                    conflicts_until_restart = restart_base * luby(restart_seq);
                    if (learnt_refs.size() >= max_learnts) {
                        reduceDB();
                    }
                    continue;
                }

                // Pick next unassigned variable
                Var next_v = -1;
                while (!order_heap.empty()) {
                    Var v = order_heap.popMax();
                    if (assign[v] == ValUndef) {
                        next_v = v;
                        break;
                    }
                }

                if (next_v == -1) {
                    // All variables assigned -> SAT!
                    return 1;
                }

                decisions++;
                trail_lim.push_back((int32_t)trail.size());
                bool neg = (saved_phase[next_v] == 0);
                enqueue(mkLit(next_v, neg), CRefUndef);
            }
        }
    }
};

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0]
                  << " <in.cnf> [--lrat <out.lrat>] [--model <out.model>] [--timeout-sec <T>]\n";
        return 1;
    }

    std::string cnf_path = argv[1];
    std::string lrat_path;
    std::string model_path;
    double timeout_sec = 0.0;

    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--lrat" && i + 1 < argc) {
            lrat_path = argv[++i];
        } else if (arg == "--model" && i + 1 < argc) {
            model_path = argv[++i];
        } else if (arg == "--timeout-sec" && i + 1 < argc) {
            timeout_sec = std::stod(argv[++i]);
        } else {
            std::cerr << "Unknown or incomplete argument: " << arg << "\n";
            return 1;
        }
    }

    auto t0 = std::chrono::steady_clock::now();

    CdclLratSolver solver;
    solver.timeout_sec = timeout_sec;
    if (!lrat_path.empty()) {
        solver.lrat_fp = fopen(lrat_path.c_str(), "wb");
        if (!solver.lrat_fp) {
            std::cerr << "Error: cannot open LRAT output file " << lrat_path << "\n";
            return 1;
        }
        solver.emit_lrat = true;
    }

    bool imm_unsat = false;
    Cid empty_cid = 0;
    if (!solver.loadDimacs(cnf_path, imm_unsat, empty_cid)) {
        return 1;
    }

    int res = solver.solve(imm_unsat, empty_cid);
    auto t1 = std::chrono::steady_clock::now();
    double solve_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    if (res == 1) {
        if (!solver.verifyModel()) {
            std::cerr << "INTERNAL ERROR: SAT model failed clause verification!\n";
            return 2;
        }
        if (!model_path.empty()) {
            std::ofstream mf(model_path);
            if (!mf) {
                std::cerr << "Error: cannot open model file " << model_path << "\n";
                return 1;
            }
            mf << "v";
            for (Var v = 0; v < solver.num_vars; ++v) {
                int32_t d = (solver.assign[v] == ValTrue) ? (v + 1) : -(v + 1);
                mf << " " << d;
            }
            mf << " 0\n";
        }
    }

    uint32_t proof_max_width = std::max(solver.cnf_max_width, solver.lrat_max_width);
    double mean_width = solver.lrat_add_steps > 0
        ? (double)solver.lrat_sum_width / (double)solver.lrat_add_steps
        : 0.0;

    const char* status_str = (res == 1) ? "SAT" : (res == -1 ? "UNSAT" : "TIMEOUT");

    std::cout << std::fixed << std::setprecision(4);
    std::cout << "{"
              << "\"status\":\"" << status_str << "\""
              << ",\"num_vars\":" << solver.num_vars
              << ",\"num_clauses\":" << solver.num_orig_clauses
              << ",\"decisions\":" << solver.decisions
              << ",\"conflicts\":" << solver.conflicts
              << ",\"propagations\":" << solver.propagations
              << ",\"restarts\":" << solver.restarts
              << ",\"lrat_steps\":" << solver.lrat_add_steps
              << ",\"lrat_del_steps\":" << solver.lrat_del_steps
              << ",\"lrat_total_hints\":" << solver.lrat_total_hints
              << ",\"cnf_max_width\":" << solver.cnf_max_width
              << ",\"lrat_max_width\":" << solver.lrat_max_width
              << ",\"proof_max_width\":" << proof_max_width
              << ",\"lrat_mean_width\":" << mean_width
              << ",\"width_histogram\":{";
    bool first_h = true;
    for (const auto& kv : solver.width_hist) {
        if (!first_h) std::cout << ",";
        first_h = false;
        std::cout << "\"" << kv.first << "\":" << kv.second;
    }
    std::cout << "},\"solve_ms\":" << solve_ms << "}\n";

    return (res == 0) ? 124 : 0;
}
