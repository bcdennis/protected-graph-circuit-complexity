// gen_lrat_comb.cpp
// Standalone C++20 generator & CDCL+LRAT proof emitter (zero external dependencies)
// for classical finite combinatorics SAT benchmarks:
//   1. Ramsey R(3,4) = 9:  K_8 SAT witness (28 vars, 126 clauses) & K_9 UNSAT + LRAT (36 vars, 210 clauses)
//   2. Schur  S(3)  = 13:  {1..13} SAT witness (39 vars, 178 clauses) & {1..14} UNSAT + LRAT (42 vars, 203 clauses)
//   3. Van der Waerden W(3,3) = W(3;3) = 27 (3 colors, 3-term AP):
//      {1..26} SAT witness (78 vars, 572 clauses) & {1..27} UNSAT + LRAT (81 vars, 615 clauses)
//   4. Plus 4 negative LRAT test cases (wrong hint ID, deleted required clause, missing empty clause, satisfiable CNF).
//
// Every CNF emitted matches the exact variable numbering and clause ordering formalized
// in `CombEncodings.lean` (`ramsey34Cnf`, `schur3Cnf`, `vdw33Cnf`).
//
// Build (into /tmp, never commit ELF binaries):
//   g++ -O3 -std=c++20 -Wall -Wextra gen_lrat_comb.cpp -o /tmp/gen_lrat_comb
// Usage:
//   /tmp/gen_lrat_comb <out_certs_dir>

#include <algorithm>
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

    std::vector<std::vector<Lit>> orig_clauses;
    std::vector<Clause> clauses;
    std::vector<CRef> learnt_refs;
    Cid next_cid = 1;
    Cid last_added_cid = 0;

    std::vector<std::vector<Watcher>> watches;
    std::vector<int8_t> assign;
    std::vector<int8_t> saved_phase;
    std::vector<int32_t> level;
    std::vector<int32_t> trail_pos;
    std::vector<CRef> reason;
    std::vector<Lit> trail;
    std::vector<int32_t> trail_lim;
    size_t qhead = 0;

    std::vector<double> activity;
    double var_inc = 1.0;
    double var_decay = 0.95;
    VarOrderHeap order_heap;

    std::vector<uint8_t> seen;
    std::vector<uint32_t> lbd_stamp;
    uint32_t lbd_epoch = 0;

    bool emit_lrat = false;
    FILE* lrat_fp = nullptr;
    std::string lrat_buf;

    uint64_t decisions = 0;
    uint64_t conflicts = 0;
    uint64_t propagations = 0;
    uint64_t restarts = 0;
    uint64_t lrat_add_steps = 0;
    uint64_t lrat_del_steps = 0;
    uint64_t lrat_total_hints = 0;
    uint64_t lrat_sum_width = 0;
    uint32_t lrat_max_width = 0;

    uint64_t max_learnts = 2000;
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

    void decayVarActivity() { var_inc /= var_decay; }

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
                    seen[u] = 1;
                    touched_seen.push_back(u);
                    continue;
                }
                if (reason[u] == CRefUndef) {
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

    void analyze(CRef confl, std::vector<Lit>& out_learnt, int32_t& out_btlevel,
                 uint32_t& out_lbd, std::vector<Cid>& out_hints) {
        out_learnt.clear();
        out_learnt.push_back(0);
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

        size_t keep = 1;
        std::vector<int32_t> min_resolved;
        std::vector<Var> min_touched;
        for (size_t i = 1; i < out_learnt.size(); ++i) {
            Lit q = out_learnt[i];
            Var v = varOf(q);
            size_t before_t = min_touched.size();
            if (isLitRedundant(v, min_resolved, min_touched)) {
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

        std::sort(resolved_pos.begin(), resolved_pos.end());
        resolved_pos.erase(std::unique(resolved_pos.begin(), resolved_pos.end()), resolved_pos.end());

        out_hints.reserve(resolved_pos.size() + 1);
        for (int32_t tp : resolved_pos) {
            CRef r = reason[varOf(trail[tp])];
            out_hints.push_back(clauses[r].cid);
        }
        out_hints.push_back(clauses[confl].cid);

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

    void reduceDB() {
        std::vector<uint8_t> locked(clauses.size(), 0);
        for (Lit p : trail) {
            CRef r = reason[varOf(p)];
            if (r != CRefUndef) locked[r] = 1;
        }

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

        if (candidates.size() < 200) {
            learnt_refs.swap(kept);
            for (CRef cr : candidates) learnt_refs.push_back(cr);
            return;
        }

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
        max_learnts = (uint64_t)(max_learnts * learnt_inc) + 500;
    }

    void loadRaw(int32_t nvars, const std::vector<std::vector<int32_t>>& raw_clauses,
                 bool& immediate_unsat, Cid& empty_orig_cid) {
        immediate_unsat = false;
        empty_orig_cid = 0;
        num_vars = nvars;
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

        if (immediate_unsat) return;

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
            empty_orig_cid = 0;
        }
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

    int solve(bool immediate_unsat, Cid empty_orig_cid) {
        if (immediate_unsat) {
            if (empty_orig_cid != 0) {
                Cid cid = next_cid++;
                writeLratAdd(cid, {}, {empty_orig_cid});
            }
            flushLrat();
            return -1;
        }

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

                Var next_v = -1;
                while (!order_heap.empty()) {
                    Var v = order_heap.popMax();
                    if (assign[v] == ValUndef) {
                        next_v = v;
                        break;
                    }
                }

                if (next_v == -1) {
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

// ============================================================================
// Exact Combinatorics CNF Encoders (matching `CombEncodings.lean` verbatim!)
// ============================================================================

struct CnfSpec {
    std::string comment;
    int32_t num_vars = 0;
    std::vector<std::vector<int32_t>> clauses;
};

static int32_t edgeVar(int32_t n, int32_t i, int32_t j) {
    return (i * (2 * n - 1 - i)) / 2 + (j - i);
}

static CnfSpec buildRamsey34(int32_t n) {
    CnfSpec spec;
    spec.comment = "Ramsey R(3,4) CNF on K_" + std::to_string(n) +
                   " (matches CombEncodings.ramsey34Cnf)";
    spec.num_vars = n * (n - 1) / 2;
    // Red K_3 forbidding clauses
    for (int32_t i = 0; i < n; ++i) {
        for (int32_t j = i + 1; j < n; ++j) {
            for (int32_t k = j + 1; k < n; ++k) {
                spec.clauses.push_back({-edgeVar(n, i, j), -edgeVar(n, i, k), -edgeVar(n, j, k)});
            }
        }
    }
    // Blue K_4 forbidding clauses
    for (int32_t a = 0; a < n; ++a) {
        for (int32_t b = a + 1; b < n; ++b) {
            for (int32_t c = b + 1; c < n; ++c) {
                for (int32_t d = c + 1; d < n; ++d) {
                    spec.clauses.push_back({
                        edgeVar(n, a, b), edgeVar(n, a, c), edgeVar(n, a, d),
                        edgeVar(n, b, c), edgeVar(n, b, d), edgeVar(n, c, d)
                    });
                }
            }
        }
    }
    return spec;
}

static int32_t schurVar(int32_t i, int32_t c) {
    return 3 * i + c + 1;
}

static CnfSpec buildSchur3(int32_t n) {
    CnfSpec spec;
    spec.comment = "Schur S(3) CNF on {1.." + std::to_string(n) +
                   "} (matches CombEncodings.schur3Cnf)";
    spec.num_vars = 3 * n;
    // At-least-one color
    for (int32_t i = 0; i < n; ++i) {
        spec.clauses.push_back({schurVar(i, 0), schurVar(i, 1), schurVar(i, 2)});
    }
    // At-most-one color
    for (int32_t i = 0; i < n; ++i) {
        spec.clauses.push_back({-schurVar(i, 0), -schurVar(i, 1)});
        spec.clauses.push_back({-schurVar(i, 0), -schurVar(i, 2)});
        spec.clauses.push_back({-schurVar(i, 1), -schurVar(i, 2)});
    }
    // Sum-free clauses: x + y = z with 1 <= x <= y, z = x + y <= n
    // 0-indexed: i = x - 1, j = y - 1, k = z - 1 = i + j + 1 < n
    for (int32_t i = 0; i < n; ++i) {
        for (int32_t j = i; i + j + 1 < n; ++j) {
            int32_t k = i + j + 1;
            for (int32_t c = 0; c < 3; ++c) {
                if (i == j) {
                    spec.clauses.push_back({-schurVar(i, c), -schurVar(k, c)});
                } else {
                    spec.clauses.push_back({-schurVar(i, c), -schurVar(j, c), -schurVar(k, c)});
                }
            }
        }
    }
    return spec;
}

static int32_t vdwVar(int32_t i, int32_t c) {
    return 3 * i + c + 1;
}

static CnfSpec buildVdw33(int32_t n) {
    CnfSpec spec;
    spec.comment = "Van der Waerden W(3,3) = W(3;3) = 27 (3-color 3-AP) CNF on {1.." +
                   std::to_string(n) + "} (matches CombEncodings.vdw33Cnf)";
    spec.num_vars = 3 * n;
    // At-least-one color
    for (int32_t i = 0; i < n; ++i) {
        spec.clauses.push_back({vdwVar(i, 0), vdwVar(i, 1), vdwVar(i, 2)});
    }
    // At-most-one color
    for (int32_t i = 0; i < n; ++i) {
        spec.clauses.push_back({-vdwVar(i, 0), -vdwVar(i, 1)});
        spec.clauses.push_back({-vdwVar(i, 0), -vdwVar(i, 2)});
        spec.clauses.push_back({-vdwVar(i, 1), -vdwVar(i, 2)});
    }
    // No monochromatic 3-term arithmetic progression (a, a+d, a+2d) in any color c in {0,1,2}
    for (int32_t a = 0; a < n; ++a) {
        for (int32_t d = 1; a + 2 * d < n; ++d) {
            for (int32_t c = 0; c < 3; ++c) {
                spec.clauses.push_back({-vdwVar(a, c), -vdwVar(a + d, c), -vdwVar(a + 2 * d, c)});
            }
        }
    }
    return spec;
}

static bool writeDimacs(const std::string& path, const CnfSpec& spec) {
    std::ofstream fout(path, std::ios::binary);
    if (!fout) return false;
    fout << "c " << spec.comment << "\n";
    fout << "p cnf " << spec.num_vars << " " << spec.clauses.size() << "\n";
    for (const auto& cl : spec.clauses) {
        for (int32_t l : cl) fout << l << " ";
        fout << "0\n";
    }
    return (bool)fout;
}

static std::vector<std::string> readLines(const std::string& path) {
    std::vector<std::string> lines;
    std::ifstream fin(path);
    std::string line;
    while (std::getline(fin, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (!line.empty()) lines.push_back(line);
    }
    return lines;
}

static bool writeLines(const std::string& path, const std::vector<std::string>& lines) {
    std::ofstream fout(path, std::ios::binary);
    if (!fout) return false;
    for (const auto& l : lines) fout << l << "\n";
    return (bool)fout;
}

struct SolveReport {
    std::string name;
    std::string status;
    int32_t num_vars = 0;
    uint64_t num_clauses = 0;
    uint64_t conflicts = 0;
    uint64_t decisions = 0;
    uint64_t propagations = 0;
    uint64_t lrat_add_steps = 0;
    uint64_t lrat_del_steps = 0;
    uint64_t lrat_total_hints = 0;
    uint32_t lrat_max_width = 0;
    double solve_ms = 0.0;
    std::vector<int8_t> model;
};

static SolveReport runCase(const std::string& name, const CnfSpec& spec,
                           const std::string& cnf_path, const std::string& lrat_path) {
    if (!cnf_path.empty()) {
        if (!writeDimacs(cnf_path, spec)) {
            std::cerr << "Error writing CNF: " << cnf_path << "\n";
            std::exit(1);
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    CdclLratSolver solver;
    if (!lrat_path.empty()) {
        solver.lrat_fp = fopen(lrat_path.c_str(), "wb");
        if (!solver.lrat_fp) {
            std::cerr << "Error opening LRAT: " << lrat_path << "\n";
            std::exit(1);
        }
        solver.emit_lrat = true;
    }

    bool imm_unsat = false;
    Cid empty_cid = 0;
    solver.loadRaw(spec.num_vars, spec.clauses, imm_unsat, empty_cid);
    int res = solver.solve(imm_unsat, empty_cid);
    auto t1 = std::chrono::steady_clock::now();

    SolveReport rep;
    rep.name = name;
    rep.status = (res == -1) ? "UNSAT" : (res == 1 ? "SAT" : "UNKNOWN");
    rep.num_vars = spec.num_vars;
    rep.num_clauses = spec.clauses.size();
    rep.conflicts = solver.conflicts;
    rep.decisions = solver.decisions;
    rep.propagations = solver.propagations;
    rep.lrat_add_steps = solver.lrat_add_steps;
    rep.lrat_del_steps = solver.lrat_del_steps;
    rep.lrat_total_hints = solver.lrat_total_hints;
    rep.lrat_max_width = solver.lrat_max_width;
    rep.solve_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    if (res == 1) {
        if (!solver.verifyModel()) {
            std::cerr << "INTERNAL ERROR: SAT model failed verification on " << name << "\n";
            std::exit(2);
        }
        rep.model = solver.assign;
    }
    return rep;
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: " << argv[0] << " <out_certs_dir>\n";
        return 1;
    }

    std::filesystem::path out_dir(argv[1]);
    std::filesystem::create_directories(out_dir);

    // 1. Positive UNSAT benchmarks (exact threshold + LRAT proofs)
    auto r34_k9 = buildRamsey34(9);
    auto s3_n14 = buildSchur3(14);
    auto w33_n27 = buildVdw33(27);

    auto rep_r34 = runCase("r34_k9", r34_k9,
                           (out_dir / "r34_k9.cnf").string(),
                           (out_dir / "r34_k9.lrat").string());
    auto rep_s3 = runCase("s3_n14", s3_n14,
                          (out_dir / "s3_n14.cnf").string(),
                          (out_dir / "s3_n14.lrat").string());
    auto rep_w33 = runCase("w33_n27", w33_n27,
                           (out_dir / "w33_n27.cnf").string(),
                           (out_dir / "w33_n27.lrat").string());

    if (rep_r34.status != "UNSAT" || rep_s3.status != "UNSAT" || rep_w33.status != "UNSAT") {
        std::cerr << "ERROR: Expected UNSAT on all 3 upper-bound benchmarks!\n";
        return 2;
    }

    // 2. Lower-bound SAT sanity checks (K_8, S(3) on {1..13}, W(3,3) on {1..26})
    auto r34_k8 = buildRamsey34(8);
    auto s3_n13 = buildSchur3(13);
    auto w33_n26 = buildVdw33(26);

    auto rep_r34_lb = runCase("r34_k8_sat", r34_k8,
                              (out_dir / "neg4_sat_k8.cnf").string(), "");
    auto rep_s3_lb = runCase("s3_n13_sat", s3_n13, "", "");
    auto rep_w33_lb = runCase("w33_n26_sat", w33_n26, "", "");

    if (rep_r34_lb.status != "SAT" || rep_s3_lb.status != "SAT" || rep_w33_lb.status != "SAT") {
        std::cerr << "ERROR: Expected SAT on all 3 lower-bound benchmarks! Got: "
                  << "r34_k8=" << rep_r34_lb.status
                  << " s3_n13=" << rep_s3_lb.status
                  << " w33_n26=" << rep_w33_lb.status << "\n";
        return 2;
    }

    // 3. Emit 4 explicit negative LRAT test cases:
    //   (a) neg1_wrong_hint.lrat (paired with r34_k9.cnf):
    //       corrupt the last hint ID of the final empty-clause step to an unrelated clause ID.
    {
        auto lines = readLines((out_dir / "r34_k9.lrat").string());
        std::istringstream iss(lines.back());
        std::vector<std::string> toks;
        std::string t;
        while (iss >> t) toks.push_back(t);
        // Format: <cid> 0 <h1> ... <hk> 0 -> corrupt <hk> (second-to-last token)
        if (toks.size() >= 4) {
            uint64_t old_h = std::stoull(toks[toks.size() - 2]);
            toks[toks.size() - 2] = std::to_string(old_h == 1 ? 2 : 1);
            std::ostringstream oss;
            for (size_t i = 0; i < toks.size(); ++i) {
                if (i) oss << " ";
                oss << toks[i];
            }
            lines.back() = oss.str();
        }
        writeLines((out_dir / "neg1_wrong_hint.lrat").string(), lines);
    }

    //   (b) neg2_deleted_required.lrat (paired with s3_n14.cnf):
    //       delete the first hint ID referenced by the first LRAT step BEFORE that step runs.
    {
        auto lines = readLines((out_dir / "s3_n14.lrat").string());
        std::istringstream iss(lines.front());
        std::vector<std::string> toks;
        std::string t;
        while (iss >> t) toks.push_back(t);
        // Find first '0', then next token is first hint ID
        std::string req_hint = "1";
        for (size_t i = 1; i + 1 < toks.size(); ++i) {
            if (toks[i] == "0") {
                req_hint = toks[i + 1];
                break;
            }
        }
        std::vector<std::string> bad;
        bad.push_back(std::to_string(s3_n14.clauses.size()) + " d " + req_hint + " 0");
        for (const auto& l : lines) bad.push_back(l);
        writeLines((out_dir / "neg2_deleted_required.lrat").string(), bad);
    }

    //   (c) neg3_missing_empty.lrat (paired with w33_n27.cnf):
    //       truncate the final empty-clause derivation step.
    {
        auto lines = readLines((out_dir / "w33_n27.lrat").string());
        if (!lines.empty()) lines.pop_back();
        writeLines((out_dir / "neg3_missing_empty.lrat").string(), lines);
    }

    //   (d) neg4_sat_k8.lrat (paired with neg4_sat_k8.cnf):
    //       forged empty-clause claim against the satisfiable K_8 Ramsey CNF.
    {
        std::vector<std::string> forged = {
            std::to_string(r34_k8.clauses.size() + 1) + " 0 1 2 3 0"
        };
        writeLines((out_dir / "neg4_sat_k8.lrat").string(), forged);
    }

    // Print JSON summary to stdout (including verified W(3,3) length-26 SAT witness)
    std::cout << std::fixed << std::setprecision(4);
    auto printRep = [](const SolveReport& r) {
        std::cout << "{"
                  << "\"name\":\"" << r.name << "\""
                  << ",\"status\":\"" << r.status << "\""
                  << ",\"num_vars\":" << r.num_vars
                  << ",\"num_clauses\":" << r.num_clauses
                  << ",\"conflicts\":" << r.conflicts
                  << ",\"decisions\":" << r.decisions
                  << ",\"propagations\":" << r.propagations
                  << ",\"lrat_add_steps\":" << r.lrat_add_steps
                  << ",\"lrat_del_steps\":" << r.lrat_del_steps
                  << ",\"lrat_total_hints\":" << r.lrat_total_hints
                  << ",\"lrat_max_width\":" << r.lrat_max_width
                  << ",\"solve_ms\":" << r.solve_ms
                  << "}";
    };

    std::cout << "{\"unsat_cases\":[";
    printRep(rep_r34);
    std::cout << ",";
    printRep(rep_s3);
    std::cout << ",";
    printRep(rep_w33);
    std::cout << "],\"sat_lower_bounds\":[";
    printRep(rep_r34_lb);
    std::cout << ",";
    printRep(rep_s3_lb);
    std::cout << ",";
    printRep(rep_w33_lb);
    std::cout << "],\"w33_n26_witness\":[";
    for (int32_t i = 0; i < 26; ++i) {
        if (i) std::cout << ",";
        int col = -1;
        for (int c = 0; c < 3; ++c) {
            if (rep_w33_lb.model[3 * i + c] == ValTrue) col = c;
        }
        std::cout << col;
    }
    std::cout << "]}\n";
    return 0;
}
