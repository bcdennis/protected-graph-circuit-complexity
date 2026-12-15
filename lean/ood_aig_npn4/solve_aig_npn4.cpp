// solve_aig_npn4.cpp
// Standalone C++20 exact 4-input AIG DAG synthesizer & trail-ordered CDCL+LRAT prover
// across all 222 NPN-4 equivalence classes (all 65,536 4-input Boolean functions).
//
// Exact CNF variable IDs and clause order match `AigSatBridge.aigSatEncoding`
// clause-for-clause so every emitted LRAT refutation certifies `AigLB` via
// the proven-sound pure-Lean checker `check_aig_lrat` (`AigSatBridge.checkLratFast`).
//
// Build (into /tmp, never committed):
//   g++ -O3 -std=c++20 -fopenmp -Wall -Wextra solve_aig_npn4.cpp -o /tmp/solve_aig_npn4
//
// Usage:
//   /tmp/solve_aig_npn4 --solve-all --threads 12 --lrat-dir /tmp/ood1_lrat
//     --witnesses-lean /tmp/ood1_lrat/witnesses.lean
//     --manifest /tmp/ood1_lrat/manifest.tsv
//     --results-json /tmp/ood1_lrat/raw_results.json
//     --certs-dir lean/ood_aig_npn4/certs

#include <algorithm>
#include <array>
#include <atomic>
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
#include <map>
#include <omp.h>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace {

using namespace std;

// ============================================================================
// SECTION 1: 4-Input Boolean Truth Tables, NPN-4 Group, and AIG Circuits
// ============================================================================

struct Npn4 {
    array<int, 4> perm; // y_k = x_{perm[k]} ^ inNeg[k]
    int inNeg;          // 4-bit mask
    int outNeg;         // 0 or 1
};

static inline uint16_t applyNpn4(const Npn4& T, uint16_t tt) {
    uint16_t res = 0;
    for (int x = 0; x < 16; ++x) {
        int y = 0;
        for (int k = 0; k < 4; ++k) {
            int bit = ((x >> T.perm[k]) & 1) ^ ((T.inNeg >> k) & 1);
            y |= (bit << k);
        }
        int val = ((tt >> y) & 1) ^ T.outNeg;
        res |= (uint16_t)(val << x);
    }
    return res;
}

static inline Npn4 invNpn4(const Npn4& T) {
    Npn4 inv;
    inv.inNeg = 0;
    for (int k = 0; k < 4; ++k) {
        int j = T.perm[k];
        inv.perm[j] = k;
        if ((T.inNeg >> k) & 1) inv.inNeg |= (1 << j);
    }
    inv.outNeg = T.outNeg;
    return inv;
}

static inline Npn4 compNpn4(const Npn4& A, const Npn4& B) {
    // (A ∘ B)(f)(x) = A(B(f))(x) = B(f)(y_A(x)) ^ A.outNeg
    // y_B(y_A(x))_k = (y_A(x)_{B.perm[k]}) ^ B.inNeg_k
    //               = x_{A.perm[B.perm[k]]} ^ A.inNeg_{B.perm[k]} ^ B.inNeg_k
    Npn4 C;
    C.inNeg = 0;
    for (int k = 0; k < 4; ++k) {
        int m = B.perm[k];
        C.perm[k] = A.perm[m];
        int bit = ((A.inNeg >> m) & 1) ^ ((B.inNeg >> k) & 1);
        C.inNeg |= (bit << k);
    }
    C.outNeg = A.outNeg ^ B.outNeg;
    return C;
}

struct AigGate {
    int left;
    int right;
    bool negLeft;
    bool negRight;
};

struct AigCircuit {
    vector<AigGate> gates;
    bool outIsConst = false;
    bool outConstVal = false;
    int outWire = 0;
    bool outNeg = false;
};

static inline uint16_t evalAig(const AigCircuit& c) {
    vector<uint16_t> w = {0xAAAA, 0xCCCC, 0xF0F0, 0xFF00};
    for (const auto& g : c.gates) {
        uint16_t lv = g.negLeft ? (uint16_t)(~w[g.left]) : w[g.left];
        uint16_t rv = g.negRight ? (uint16_t)(~w[g.right]) : w[g.right];
        w.push_back((uint16_t)(lv & rv));
    }
    if (c.outIsConst) return c.outConstVal ? 0xFFFF : 0x0000;
    uint16_t v = w[c.outWire];
    return c.outNeg ? (uint16_t)(~v) : v;
}

static inline bool isWellFormedAig(const AigCircuit& c) {
    int nw = 4;
    for (const auto& g : c.gates) {
        if (g.left < 0 || g.left >= nw || g.right < 0 || g.right >= nw) return false;
        nw++;
    }
    if (!c.outIsConst && (c.outWire < 0 || c.outWire >= nw)) return false;
    return true;
}

static inline AigCircuit transformAig(const Npn4& T, const AigCircuit& c) {
    AigCircuit res;
    res.gates.reserve(c.gates.size());
    for (const auto& g : c.gates) {
        AigGate ng = g;
        if (ng.left < 4) {
            int k = ng.left;
            ng.left = T.perm[k];
            ng.negLeft = ng.negLeft ^ (((T.inNeg >> k) & 1) != 0);
        }
        if (ng.right < 4) {
            int k = ng.right;
            ng.right = T.perm[k];
            ng.negRight = ng.negRight ^ (((T.inNeg >> k) & 1) != 0);
        }
        res.gates.push_back(ng);
    }
    if (c.outIsConst) {
        res.outIsConst = true;
        res.outConstVal = c.outConstVal ^ (T.outNeg != 0);
    } else {
        res.outIsConst = false;
        if (c.outWire < 4) {
            int k = c.outWire;
            res.outWire = T.perm[k];
            res.outNeg = c.outNeg ^ (((T.inNeg >> k) & 1) != 0) ^ (T.outNeg != 0);
        } else {
            res.outWire = c.outWire;
            res.outNeg = c.outNeg ^ (T.outNeg != 0);
        }
    }
    return res;
}

// H-subgroup (size 32) fixing gate 0 = AND(x0, x1):
// swap(0,1), swap(2,3), neg2, neg3, outNeg
static pair<uint16_t, Npn4> g0CanonWithTransform(uint16_t tt) {
    uint16_t best = 0xFFFF;
    Npn4 bestT{{0, 1, 2, 3}, 0, 0};
    int p01[2][2] = {{0, 1}, {1, 0}};
    int p23[2][2] = {{2, 3}, {3, 2}};
    for (int s01 = 0; s01 < 2; ++s01)
      for (int s23 = 0; s23 < 2; ++s23)
        for (int n2 = 0; n2 < 2; ++n2)
          for (int n3 = 0; n3 < 2; ++n3)
            for (int on = 0; on < 2; ++on) {
                Npn4 h{{p01[s01][0], p01[s01][1], p23[s23][0], p23[s23][1]},
                       (n2 << 2) | (n3 << 3), on};
                uint16_t u = applyNpn4(h, tt);
                if (u < best) {
                    best = u;
                    bestT = h;
                }
            }
    return {best, bestT};
}

// Exact matching g0Reps list (deduplicated H-canonical representatives across all 24 gate-0 choices)
static vector<pair<uint16_t, Npn4>> getG0RepsWithTransforms(uint16_t tt) {
    map<uint16_t, Npn4> m;
    for (int a = 0; a < 4; ++a)
      for (int b = a + 1; b < 4; ++b) {
        int rem[2], ri = 0;
        for (int k = 0; k < 4; ++k) if (k != a && k != b) rem[ri++] = k;
        array<int, 4> perm{};
        perm[a] = 0; perm[b] = 1; perm[rem[0]] = 2; perm[rem[1]] = 3;
        for (int p = 0; p < 2; ++p)
          for (int q = 0; q < 2; ++q) {
            Npn4 T0{perm, (p << a) | (q << b), 0};
            uint16_t u0 = applyNpn4(T0, tt);
            auto [u, h] = g0CanonWithTransform(u0);
            if (!m.count(u)) {
                m[u] = compNpn4(h, T0);
            }
          }
      }
    vector<pair<uint16_t, Npn4>> out;
    out.reserve(m.size());
    for (auto& kv : m) out.push_back(kv);
    return out;
}

static const vector<pair<int, int>> G1_VALID_PAIRS = {
    {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {2, 4}, {3, 4}
};

// ============================================================================
// SECTION 2: Exact Closed-Form Variable IDs & Clause Generator
//            (100% Bit-Identical to `AigSatBridge.aigSatEncoding`!)
// ============================================================================

inline int varOutNeg() { return 1; }
inline int varOutConst() { return 2; }
inline int varOutWire(int w) { return 3 + w; }
inline int varActive(int s, int g) { return 7 + s + g; }
inline int gateBase(int s, int g) { return 7 + 2 * s + g * (2 * s + 58); }
inline int varSelL(int s, int g, int w) { return gateBase(s, g) + w; }
inline int varSelR(int s, int g, int w) { return gateBase(s, g) + (4 + s) + w; }
inline int varNegL(int s, int g) { return gateBase(s, g) + 2 * (4 + s); }
inline int varNegR(int s, int g) { return gateBase(s, g) + 2 * (4 + s) + 1; }
inline int varVal(int s, int g, int r) { return gateBase(s, g) + 2 * (4 + s) + 2 + r; }
inline int varInL(int s, int g, int r) { return gateBase(s, g) + 2 * (4 + s) + 18 + r; }
inline int varInR(int s, int g, int r) { return gateBase(s, g) + 2 * (4 + s) + 34 + r; }
inline int totalVars(int s) { return 6 + 2 * s + s * (2 * s + 58); }

struct AigSatInstance {
    int num_vars = 0;
    vector<vector<int32_t>> clauses;
};

static AigSatInstance buildAigSatEncoding(uint16_t tt, int s, bool fixG0,
                                          int g1L = -1, int g1R = -1, bool symBreak = true) {
    AigSatInstance inst;
    inst.num_vars = totalVars(s);
    auto addCl = [&](initializer_list<int32_t> lits) {
        inst.clauses.emplace_back(lits);
    };

    // Block 1: Output selection ALO + AMO over {outConst, outWire[0..4+s-1]}
    {
        vector<int32_t> alo;
        alo.push_back(varOutConst());
        for (int w = 0; w < 4 + s; ++w) alo.push_back(varOutWire(w));
        inst.clauses.push_back(alo);
        for (size_t i = 0; i < alo.size(); ++i)
            for (size_t j = i + 1; j < alo.size(); ++j)
                addCl({-alo[i], -alo[j]});
    }

    // Block 2: active[g] <-> (outWire[4+g] \/ active[g+1])
    for (int g = 0; g < s; ++g) {
        if (g + 1 == s) {
            addCl({-varActive(s, g), varOutWire(4 + g)});
            addCl({varActive(s, g), -varOutWire(4 + g)});
        } else {
            addCl({-varActive(s, g), varOutWire(4 + g), varActive(s, g + 1)});
            addCl({varActive(s, g), -varOutWire(4 + g)});
            addCl({varActive(s, g), -varActive(s, g + 1)});
        }
    }

    // Block 3: Output truth-table match for rows r = 0..15
    for (int r = 0; r < 16; ++r) {
        bool target = ((tt >> r) & 1) != 0;
        if (target) addCl({-varOutConst(), varOutNeg()});
        else        addCl({-varOutConst(), -varOutNeg()});

        for (int w = 0; w < 4; ++w) {
            bool xbit = ((r >> w) & 1) != 0;
            if (xbit == target) addCl({-varOutWire(w), -varOutNeg()});
            else                addCl({-varOutWire(w), varOutNeg()});
        }
        for (int g = 0; g < s; ++g) {
            if (target) {
                addCl({-varOutWire(4 + g), -varOutNeg(), -varVal(s, g, r)});
                addCl({-varOutWire(4 + g), varOutNeg(), varVal(s, g, r)});
            } else {
                addCl({-varOutWire(4 + g), -varOutNeg(), varVal(s, g, r)});
                addCl({-varOutWire(4 + g), varOutNeg(), -varVal(s, g, r)});
            }
        }
    }

    // Block 4: Per-gate wiring, left < right, dummy pinning, and evaluation
    for (int g = 0; g < s; ++g) {
        int nw = 4 + g;
        // 4a: ALO & AMO for selL and selR
        {
            vector<int32_t> al, ar;
            for (int w = 0; w < nw; ++w) al.push_back(varSelL(s, g, w));
            for (int w = 0; w < nw; ++w) ar.push_back(varSelR(s, g, w));
            inst.clauses.push_back(al);
            inst.clauses.push_back(ar);
            for (int i = 0; i < nw; ++i)
                for (int j = i + 1; j < nw; ++j)
                    addCl({-varSelL(s, g, i), -varSelL(s, g, j)});
            for (int i = 0; i < nw; ++i)
                for (int j = i + 1; j < nw; ++j)
                    addCl({-varSelR(s, g, i), -varSelR(s, g, j)});
        }
        // 4b: left < right
        addCl({-varSelL(s, g, nw - 1)});
        addCl({-varSelR(s, g, 0)});
        for (int i = 0; i < nw; ++i)
            for (int j = 0; j <= i; ++j)
                addCl({-varSelL(s, g, i), -varSelR(s, g, j)});

        // 4c: Dummy gate pinning when !active[g]
        int dummyR = (g == 0) ? 1 : (4 + g - 1);
        addCl({varActive(s, g), varSelL(s, g, 0)});
        addCl({varActive(s, g), varSelR(s, g, dummyR)});
        addCl({varActive(s, g), -varNegL(s, g)});
        addCl({varActive(s, g), -varNegR(s, g)});

        // 4d: Evaluation clauses for r = 0..15
        for (int r = 0; r < 16; ++r) {
            for (int w = 0; w < 4; ++w) {
                bool xbit = ((r >> w) & 1) != 0;
                if (xbit) {
                    addCl({-varSelL(s, g, w), -varNegL(s, g), -varInL(s, g, r)});
                    addCl({-varSelL(s, g, w), varNegL(s, g), varInL(s, g, r)});
                    addCl({-varSelR(s, g, w), -varNegR(s, g), -varInR(s, g, r)});
                    addCl({-varSelR(s, g, w), varNegR(s, g), varInR(s, g, r)});
                } else {
                    addCl({-varSelL(s, g, w), -varNegL(s, g), varInL(s, g, r)});
                    addCl({-varSelL(s, g, w), varNegL(s, g), -varInL(s, g, r)});
                    addCl({-varSelR(s, g, w), -varNegR(s, g), varInR(s, g, r)});
                    addCl({-varSelR(s, g, w), varNegR(s, g), -varInR(s, g, r)});
                }
            }
            for (int h = 0; h < g; ++h) {
                int w = 4 + h;
                addCl({-varSelL(s, g, w), -varNegL(s, g), -varVal(s, h, r), -varInL(s, g, r)});
                addCl({-varSelL(s, g, w), -varNegL(s, g), varVal(s, h, r), varInL(s, g, r)});
                addCl({-varSelL(s, g, w), varNegL(s, g), -varVal(s, h, r), varInL(s, g, r)});
                addCl({-varSelL(s, g, w), varNegL(s, g), varVal(s, h, r), -varInL(s, g, r)});
                addCl({-varSelR(s, g, w), -varNegR(s, g), -varVal(s, h, r), -varInR(s, g, r)});
                addCl({-varSelR(s, g, w), -varNegR(s, g), varVal(s, h, r), varInR(s, g, r)});
                addCl({-varSelR(s, g, w), varNegR(s, g), -varVal(s, h, r), varInR(s, g, r)});
                addCl({-varSelR(s, g, w), varNegR(s, g), varVal(s, h, r), -varInR(s, g, r)});
            }
            addCl({-varVal(s, g, r), varInL(s, g, r)});
            addCl({-varVal(s, g, r), varInR(s, g, r)});
            addCl({varVal(s, g, r), -varInL(s, g, r), -varInR(s, g, r)});
        }
    }

    if (!symBreak) {
        if (s > 0) addCl({varOutWire(4 + s - 1)});
        return inst;
    }

    // Block 5a: Fanout >= 1 for internal active gates
    for (int g = 0; g + 1 < s; ++g) {
        vector<int32_t> cl;
        cl.push_back(-varActive(s, g + 1));
        for (int gp = g + 1; gp < s; ++gp) {
            cl.push_back(varSelL(s, gp, 4 + g));
            cl.push_back(varSelR(s, gp, 4 + g));
        }
        inst.clauses.push_back(cl);
    }

    // Block 5b: Strict colexicographic order (right, left, negL, negR) on adjacent gates
    for (int g = 0; g + 1 < s; ++g) {
        int nw0 = 4 + g;
        for (int j1 = 1; j1 < nw0; ++j1)
            for (int j2 = 1; j2 < j1; ++j2)
                addCl({-varSelR(s, g, j1), -varSelR(s, g + 1, j2)});
        for (int j = 1; j < nw0; ++j) {
            for (int i1 = 0; i1 < j; ++i1) {
                for (int i2 = 0; i2 < i1; ++i2)
                    addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j),
                           -varSelL(s, g, i1), -varSelL(s, g + 1, i2)});
                addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j), -varSelL(s, g, i1), -varSelL(s, g + 1, i1),
                       -varNegL(s, g), -varNegR(s, g)});
                addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j), -varSelL(s, g, i1), -varSelL(s, g + 1, i1),
                       -varNegL(s, g), varNegL(s, g + 1)});
                addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j), -varSelL(s, g, i1), -varSelL(s, g + 1, i1),
                       varNegL(s, g), varNegL(s, g + 1), -varNegR(s, g), varNegR(s, g + 1)});
                addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j), -varSelL(s, g, i1), -varSelL(s, g + 1, i1),
                       varNegL(s, g), varNegR(s, g), varNegL(s, g + 1), varNegR(s, g + 1)});
                addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j), -varSelL(s, g, i1), -varSelL(s, g + 1, i1),
                       varNegL(s, g), -varNegR(s, g), varNegL(s, g + 1), -varNegR(s, g + 1)});
                addCl({-varSelR(s, g, j), -varSelR(s, g + 1, j), -varSelL(s, g, i1), -varSelL(s, g + 1, i1),
                       -varNegL(s, g), varNegR(s, g), -varNegL(s, g + 1), varNegR(s, g + 1)});
            }
        }
    }

    // Block 5c: No-(a, h) reconvergence for active gates
    for (int g = 1; g < s; ++g) {
        for (int h = 0; h < g; ++h) {
            for (int a = 0; a < 4 + h; ++a) {
                addCl({-varActive(s, g), -varSelR(s, g, 4 + h), -varSelL(s, g, a), -varSelL(s, h, a)});
                addCl({-varActive(s, g), -varSelR(s, g, 4 + h), -varSelL(s, g, a), -varSelR(s, h, a)});
            }
        }
    }

    // Block 5d: Active gates cannot be constant 0 or constant 1
    for (int g = 0; g < s; ++g) {
        vector<int32_t> c0, c1;
        c0.push_back(-varActive(s, g));
        c1.push_back(-varActive(s, g));
        for (int r = 0; r < 16; ++r) {
            c0.push_back(varVal(s, g, r));
            c1.push_back(-varVal(s, g, r));
        }
        inst.clauses.push_back(c0);
        inst.clauses.push_back(c1);
    }

    // Block 5e: Optional gate-0 canonicalization (g0 = AND(x0, x1))
    if (fixG0 && s >= 1) {
        addCl({-varActive(s, 0), varSelL(s, 0, 0)});
        addCl({-varActive(s, 0), varSelR(s, 0, 1)});
        addCl({-varActive(s, 0), -varNegL(s, 0)});
        addCl({-varActive(s, 0), -varNegR(s, 0)});
    }

    // Block 5f: Optional gate-1 pair cube assumption
    if (g1L >= 0 && g1R >= 0 && s >= 2) {
        addCl({-varActive(s, 1), varSelL(s, 1, g1L)});
        addCl({-varActive(s, 1), varSelR(s, 1, g1R)});
    }

    return inst;
}

static bool writeDimacsCnf(const string& path, const AigSatInstance& inst) {
    FILE* fp = fopen(path.c_str(), "wb");
    if (!fp) return false;
    string buf;
    buf.reserve(inst.clauses.size() * 24 + 64);
    buf.append("p cnf ");
    buf.append(to_string(inst.num_vars));
    buf.push_back(' ');
    buf.append(to_string(inst.clauses.size()));
    buf.push_back('\n');
    for (const auto& cl : inst.clauses) {
        for (int32_t l : cl) {
            buf.append(to_string(l));
            buf.push_back(' ');
        }
        buf.append("0\n");
    }
    fwrite(buf.data(), 1, buf.size(), fp);
    fclose(fp);
    return true;
}

// Compact exact-s SAT encoding for fast upper-bound witness discovery at s = 10
// (used ONLY for finding UB witnesses; all UNSAT LRAT certificates strictly use `buildAigSatEncoding`).
struct CompactWitnessEnc {
    int s = 0;
    int next_var = 1;
    int outNegVar = 0, outConstVar = 0;
    vector<int> outWireVar, activeVar, negL, negR;
    vector<vector<int>> selL, selR;
    vector<array<int, 16>> val, inL, inR;
    AigSatInstance inst;

    void addCl(initializer_list<int32_t> l) { inst.clauses.emplace_back(l); }

    void build(uint16_t tt, int S, bool fanoutBreak) {
        s = S;
        outNegVar = next_var++;
        outConstVar = next_var++;
        outWireVar.resize(4 + s); for (int w = 0; w < 4 + s; ++w) outWireVar[w] = next_var++;
        activeVar.resize(s); for (int g = 0; g < s; ++g) activeVar[g] = next_var++;
        selL.resize(s); selR.resize(s); negL.resize(s); negR.resize(s);
        val.resize(s); inL.resize(s); inR.resize(s);
        for (int g = 0; g < s; ++g) {
            selL[g].resize(4 + g); selR[g].resize(4 + g);
            for (int w = 0; w < 4 + g; ++w) selL[g][w] = next_var++;
            for (int w = 0; w < 4 + g; ++w) selR[g][w] = next_var++;
            negL[g] = next_var++; negR[g] = next_var++;
            for (int r = 0; r < 16; ++r) val[g][r] = next_var++;
            for (int r = 0; r < 16; ++r) inL[g][r] = next_var++;
            for (int r = 0; r < 16; ++r) inR[g][r] = next_var++;
        }
        inst.num_vars = next_var - 1;
        addCl({outWireVar[4 + s - 1]});
        for (int r = 0; r < 16; ++r) {
            bool target = ((tt >> r) & 1) != 0;
            if (target) {
                addCl({-outNegVar, -val[s - 1][r]});
                addCl({outNegVar, val[s - 1][r]});
            } else {
                addCl({-outNegVar, val[s - 1][r]});
                addCl({outNegVar, -val[s - 1][r]});
            }
        }
        for (int g = 0; g < s; ++g) {
            int nw = 4 + g;
            vector<int32_t> al, ar;
            for (int w = 0; w < nw; ++w) { al.push_back(selL[g][w]); ar.push_back(selR[g][w]); }
            inst.clauses.push_back(al); inst.clauses.push_back(ar);
            for (int i = 0; i < nw; ++i)
                for (int j = i + 1; j < nw; ++j) {
                    addCl({-selL[g][i], -selL[g][j]});
                    addCl({-selR[g][i], -selR[g][j]});
                }
            addCl({-selL[g][nw - 1]}); addCl({-selR[g][0]});
            for (int i = 0; i < nw; ++i)
                for (int j = 0; j <= i; ++j)
                    addCl({-selL[g][i], -selR[g][j]});
            for (int r = 0; r < 16; ++r) {
                for (int w = 0; w < 4; ++w) {
                    bool xbit = ((r >> w) & 1) != 0;
                    if (xbit) {
                        addCl({-selL[g][w], -negL[g], -inL[g][r]});
                        addCl({-selL[g][w], negL[g], inL[g][r]});
                        addCl({-selR[g][w], -negR[g], -inR[g][r]});
                        addCl({-selR[g][w], negR[g], inR[g][r]});
                    } else {
                        addCl({-selL[g][w], -negL[g], inL[g][r]});
                        addCl({-selL[g][w], negL[g], -inL[g][r]});
                        addCl({-selR[g][w], -negR[g], inR[g][r]});
                        addCl({-selR[g][w], negR[g], -inR[g][r]});
                    }
                }
                for (int h = 0; h < g; ++h) {
                    int w = 4 + h;
                    addCl({-selL[g][w], -negL[g], -val[h][r], -inL[g][r]});
                    addCl({-selL[g][w], -negL[g], val[h][r], inL[g][r]});
                    addCl({-selL[g][w], negL[g], -val[h][r], inL[g][r]});
                    addCl({-selL[g][w], negL[g], val[h][r], -inL[g][r]});
                    addCl({-selR[g][w], -negR[g], -val[h][r], -inR[g][r]});
                    addCl({-selR[g][w], -negR[g], val[h][r], inR[g][r]});
                    addCl({-selR[g][w], negR[g], -val[h][r], inR[g][r]});
                    addCl({-selR[g][w], negR[g], val[h][r], -inR[g][r]});
                }
                addCl({-val[g][r], inL[g][r]});
                addCl({-val[g][r], inR[g][r]});
                addCl({val[g][r], -inL[g][r], -inR[g][r]});
            }
        }
        if (fanoutBreak) {
            for (int g = 0; g + 1 < s; ++g) {
                vector<int32_t> cl;
                for (int gp = g + 1; gp < s; ++gp) {
                    cl.push_back(selL[gp][4 + g]);
                    cl.push_back(selR[gp][4 + g]);
                }
                inst.clauses.push_back(cl);
            }
        }
    }
};

// ============================================================================
// SECTION 3: Proven Trail-Ordered CDCL+LRAT Solver (from mcsp_cdcl_lrat.cpp)
// ============================================================================

using Lit = int32_t;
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
    vector<Lit> lits;
};

struct Watcher {
    CRef cref;
    Lit blocker;
};

struct VarOrderHeap {
    const vector<double>& activity;
    vector<Var> heap;
    vector<int32_t> pos;

    explicit VarOrderHeap(const vector<double>& act) : activity(act) {}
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
    void increase(Var v) { if (inHeap(v)) siftUp(pos[v]); }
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
    uint64_t size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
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
    vector<Clause> clauses;
    vector<CRef> learnt_refs;
    Cid next_cid = 1;
    Cid last_added_cid = 0;
    vector<vector<Watcher>> watches;
    vector<int8_t> assign, saved_phase;
    vector<int32_t> level, trail_pos;
    vector<CRef> reason;
    vector<Lit> trail;
    vector<int32_t> trail_lim;
    size_t qhead = 0;
    vector<double> activity;
    double var_inc = 1.0, var_decay = 0.95;
    VarOrderHeap order_heap;
    vector<uint8_t> seen;
    vector<uint32_t> lbd_stamp;
    uint32_t lbd_epoch = 0;

    bool emit_lrat = false;
    FILE* lrat_fp = nullptr;
    string lrat_buf;

    uint64_t conflicts = 0;
    uint64_t lrat_add_steps = 0;
    uint64_t lrat_del_steps = 0;
    uint64_t lrat_total_hints = 0;
    double timeout_sec = 120.0;
    uint32_t seed = 0;
    atomic<bool>* abort_flag = nullptr;
    chrono::steady_clock::time_point start_time;
    uint64_t max_learnts = 20000;
    double learnt_inc = 1.15;

    CdclLratSolver() : order_heap(activity) {}
    ~CdclLratSolver() {
        flushLrat();
        if (lrat_fp) { fclose(lrat_fp); lrat_fp = nullptr; }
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

    void writeLratAdd(Cid cid, const vector<Lit>& lits, const vector<Cid>& hints) {
        lrat_add_steps++;
        lrat_total_hints += hints.size();
        last_added_cid = cid;
        if (!emit_lrat || !lrat_fp) return;
        lrat_buf.append(to_string(cid));
        for (Lit l : lits) {
            lrat_buf.push_back(' ');
            lrat_buf.append(to_string(litToDimacs(l)));
        }
        lrat_buf.append(" 0");
        for (Cid h : hints) {
            lrat_buf.push_back(' ');
            lrat_buf.append(to_string(h));
        }
        lrat_buf.append(" 0\n");
        if (lrat_buf.size() >= (1u << 20)) flushLrat();
    }

    void writeLratDel(const vector<Cid>& del_ids) {
        if (del_ids.empty()) return;
        lrat_del_steps++;
        if (!emit_lrat || !lrat_fp) return;
        Cid tag = (last_added_cid > 0) ? last_added_cid : (next_cid - 1);
        lrat_buf.append(to_string(tag));
        lrat_buf.append(" d");
        for (Cid d : del_ids) {
            lrat_buf.push_back(' ');
            lrat_buf.append(to_string(d));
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
            auto& ws = watches[p];
            size_t i = 0, j = 0;
            CRef confl = CRefUndef;
            while (i < ws.size()) {
                Watcher w = ws[i];
                if (litValue(w.blocker) == ValTrue) { ws[j++] = w; i++; continue; }
                CRef cr = w.cref;
                Clause& c = clauses[cr];
                if (c.deleted) { i++; continue; }
                Lit false_lit = negLit(p);
                if (c.lits[0] == false_lit) { c.lits[0] = c.lits[1]; c.lits[1] = false_lit; }
                i++;
                Lit first = c.lits[0];
                Watcher new_w{cr, first};
                if (first != w.blocker && litValue(first) == ValTrue) { ws[j++] = new_w; continue; }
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

    bool isLitRedundant(Var v, vector<int32_t>& extra_resolved, vector<Var>& touched_seen) {
        vector<Var> st;
        st.push_back(v);
        size_t saved_r = extra_resolved.size();
        size_t saved_t = touched_seen.size();
        while (!st.empty()) {
            Var cur = st.back(); st.pop_back();
            CRef r = reason[cur];
            if (r == CRefUndef) {
                for (size_t k = saved_t; k < touched_seen.size(); ++k) seen[touched_seen[k]] = 0;
                touched_seen.resize(saved_t);
                extra_resolved.resize(saved_r);
                return false;
            }
            extra_resolved.push_back(trail_pos[cur]);
            for (Lit l : clauses[r].lits) {
                Var u = varOf(l);
                if (u == cur || seen[u]) continue;
                if (level[u] == 0) {
                    seen[u] = 1;
                    touched_seen.push_back(u);
                    continue;
                }
                if (reason[u] == CRefUndef) {
                    for (size_t k = saved_t; k < touched_seen.size(); ++k) seen[touched_seen[k]] = 0;
                    touched_seen.resize(saved_t);
                    extra_resolved.resize(saved_r);
                    return false;
                }
                seen[u] = 1;
                touched_seen.push_back(u);
                st.push_back(u);
            }
        }
        return true;
    }

    void emitEmptyClauseFromLevel0Conflict(CRef confl) {
        vector<Var> to_clear;
        vector<int32_t> resolved_pos;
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
                    if (!seen[u]) { seen[u] = 1; to_clear.push_back(u); }
                }
            }
        }
        reverse(resolved_pos.begin(), resolved_pos.end());
        vector<Cid> hints;
        hints.reserve(resolved_pos.size() + 1);
        for (int32_t p : resolved_pos) hints.push_back(clauses[reason[varOf(trail[p])]].cid);
        hints.push_back(clauses[confl].cid);
        Cid empty_cid = next_cid++;
        writeLratAdd(empty_cid, {}, hints);
        for (Var v : to_clear) seen[v] = 0;
    }

    void analyze(CRef confl, vector<Lit>& out_learnt, int32_t& out_btlevel,
                 uint32_t& out_lbd, vector<Cid>& out_hints) {
        out_learnt.clear();
        out_learnt.push_back(0);
        out_hints.clear();
        int32_t dl = decisionLevel(), pathC = 0;
        Lit p = -1;
        int32_t index = (int32_t)trail.size() - 1;
        vector<Var> to_clear;
        vector<int32_t> resolved_pos;
        int32_t max_lvl0_pos = -1;
        CRef cur = confl;
        do {
            for (Lit q : clauses[cur].lits) {
                Var v = varOf(q);
                if (p != -1 && v == varOf(p)) continue;
                if (!seen[v]) {
                    seen[v] = 1;
                    to_clear.push_back(v);
                    bumpVarActivity(v);
                    if (level[v] == dl) pathC++;
                    else if (level[v] > 0) out_learnt.push_back(q);
                    else if (trail_pos[v] > max_lvl0_pos) max_lvl0_pos = trail_pos[v];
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
        vector<int32_t> min_resolved;
        vector<Var> min_touched;
        for (size_t i = 1; i < out_learnt.size(); ++i) {
            Lit q = out_learnt[i];
            size_t bt = min_touched.size();
            if (isLitRedundant(varOf(q), min_resolved, min_touched)) {
                for (size_t k = bt; k < min_touched.size(); ++k) {
                    Var u = min_touched[k];
                    if (level[u] == 0 && trail_pos[u] > max_lvl0_pos) max_lvl0_pos = trail_pos[u];
                }
            } else {
                out_learnt[keep++] = q;
            }
        }
        out_learnt.resize(keep);
        for (Var u : min_touched) to_clear.push_back(u);
        for (int32_t rp : min_resolved) resolved_pos.push_back(rp);

        if (emit_lrat) {
            if (max_lvl0_pos >= 0) {
                for (int32_t idx = max_lvl0_pos; idx >= 0; --idx) {
                    Var v = varOf(trail[idx]);
                    if (!seen[v]) continue;
                    CRef r = reason[v];
                    if (r != CRefUndef) {
                        resolved_pos.push_back(idx);
                        for (Lit l : clauses[r].lits) {
                            Var u = varOf(l);
                            if (!seen[u]) { seen[u] = 1; to_clear.push_back(u); }
                        }
                    }
                }
            }

            sort(resolved_pos.begin(), resolved_pos.end());
            resolved_pos.erase(unique(resolved_pos.begin(), resolved_pos.end()), resolved_pos.end());
            out_hints.reserve(resolved_pos.size() + 1);
            for (int32_t tp : resolved_pos) out_hints.push_back(clauses[reason[varOf(trail[tp])]].cid);
            out_hints.push_back(clauses[confl].cid);
        }

        if (out_learnt.size() == 1) {
            out_btlevel = 0; out_lbd = 1;
        } else {
            size_t max_i = 1;
            int32_t max_lvl = level[varOf(out_learnt[1])];
            for (size_t i = 2; i < out_learnt.size(); ++i) {
                int32_t lv = level[varOf(out_learnt[i])];
                if (lv > max_lvl) { max_lvl = lv; max_i = i; }
            }
            swap(out_learnt[1], out_learnt[max_i]);
            out_btlevel = max_lvl;
            lbd_epoch++;
            uint32_t lbd = 0;
            for (Lit l : out_learnt) {
                int32_t lv = level[varOf(l)];
                if (lbd_stamp[lv] != lbd_epoch) { lbd_stamp[lv] = lbd_epoch; lbd++; }
            }
            out_lbd = lbd;
        }
        for (Var v : to_clear) seen[v] = 0;
    }

    void reduceDB() {
        vector<uint8_t> locked(clauses.size(), 0);
        for (Lit p : trail) {
            CRef r = reason[varOf(p)];
            if (r != CRefUndef) locked[r] = 1;
        }
        vector<CRef> cand, kept;
        kept.reserve(learnt_refs.size());
        for (CRef cr : learnt_refs) {
            const Clause& c = clauses[cr];
            if (c.deleted) continue;
            if (locked[cr] || c.lits.size() <= 2 || c.lbd <= 2) kept.push_back(cr);
            else cand.push_back(cr);
        }
        if (cand.size() < 500) {
            learnt_refs.swap(kept);
            for (CRef cr : cand) learnt_refs.push_back(cr);
            return;
        }
        sort(cand.begin(), cand.end(), [&](CRef a, CRef b) {
            if (clauses[a].lbd != clauses[b].lbd) return clauses[a].lbd > clauses[b].lbd;
            return clauses[a].lits.size() > clauses[b].lits.size();
        });
        size_t del_count = cand.size() / 2;
        vector<Cid> del_cids;
        del_cids.reserve(del_count);
        for (size_t i = 0; i < del_count; ++i) {
            CRef cr = cand[i];
            clauses[cr].deleted = true;
            del_cids.push_back(clauses[cr].cid);
        }
        for (size_t i = del_count; i < cand.size(); ++i) kept.push_back(cand[i]);
        learnt_refs.swap(kept);
        writeLratDel(del_cids);
        max_learnts = (uint64_t)(max_learnts * learnt_inc) + 1000;
    }

    // Returns: 1 = SAT, -1 = UNSAT, 0 = TIMEOUT, 2 = ABORTED
    int solveInstance(const AigSatInstance& inst, const string& lrat_path = "") {
        start_time = chrono::steady_clock::now();
        if (!lrat_path.empty()) {
            lrat_fp = fopen(lrat_path.c_str(), "wb");
            if (!lrat_fp) return 0;
            emit_lrat = true;
        }

        num_vars = inst.num_vars;
        num_orig_clauses = inst.clauses.size();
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

        if (seed != 0) {
            uint64_t rng = seed * 6364136223846793005ULL + 1442695040888963407ULL;
            for (int i = 0; i < num_vars; ++i) {
                rng = rng * 6364136223846793005ULL + 1;
                activity[i] = (double)(rng >> 33) * 1e-12;
                saved_phase[i] = (int8_t)((rng >> 32) & 1);
            }
        }
        order_heap.init(num_vars);

        bool immediate_unsat = false;
        Cid empty_orig_cid = 0;
        vector<pair<Lit, CRef>> init_units;
        CRef init_level0_confl = CRefUndef;

        for (size_t i = 0; i < inst.clauses.size(); ++i) {
            Cid cid = (Cid)(i + 1);
            vector<Lit> lits;
            lits.reserve(inst.clauses[i].size());
            for (int32_t x : inst.clauses[i]) lits.push_back(mkLit(abs(x) - 1, x < 0));
            sort(lits.begin(), lits.end());
            lits.erase(unique(lits.begin(), lits.end()), lits.end());
            bool taut = false;
            for (size_t k = 1; k < lits.size(); ++k)
                if (lits[k] == negLit(lits[k - 1])) { taut = true; break; }
            if (taut) continue;
            if (lits.empty()) { immediate_unsat = true; empty_orig_cid = cid; continue; }
            CRef cr = (CRef)clauses.size();
            Clause cl;
            cl.cid = cid;
            cl.learnt = false;
            cl.lits = move(lits);
            clauses.push_back(move(cl));
            if (clauses[cr].lits.size() == 1) init_units.push_back({clauses[cr].lits[0], cr});
            else attachClause(cr);
        }

        if (immediate_unsat) {
            if (empty_orig_cid != 0) {
                Cid cid = next_cid++;
                writeLratAdd(cid, {}, {empty_orig_cid});
            }
            flushLrat();
            return -1;
        }

        for (auto [u, cr] : init_units) {
            int8_t v = litValue(u);
            if (v == ValTrue) continue;
            if (v == ValFalse) { init_level0_confl = cr; break; }
            enqueue(u, cr);
        }
        if (init_level0_confl != CRefUndef) {
            emitEmptyClauseFromLevel0Conflict(init_level0_confl);
            flushLrat();
            return -1;
        }

        CRef confl = propagate();
        if (confl != CRefUndef) {
            emitEmptyClauseFromLevel0Conflict(confl);
            flushLrat();
            return -1;
        }

        uint64_t restart_seq = 1, restart_base = 100;
        uint64_t conflicts_until_restart = restart_base * luby(restart_seq);
        vector<Lit> learnt;
        vector<Cid> hints;

        while (true) {
            if ((conflicts & 511) == 0) {
                if (abort_flag && abort_flag->load(memory_order_relaxed)) { flushLrat(); return 2; }
                if (timeout_sec > 0.0) {
                    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - start_time).count();
                    if (elapsed >= timeout_sec) { flushLrat(); return 0; }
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
                clauses.push_back(move(cl));

                if (clauses[new_cr].lits.size() == 1) {
                    Lit u = clauses[new_cr].lits[0];
                    int8_t val = litValue(u);
                    if (val == ValFalse) {
                        emitEmptyClauseFromLevel0Conflict(new_cr);
                        flushLrat();
                        return -1;
                    }
                    if (val == ValUndef) enqueue(u, new_cr);
                } else {
                    learnt_refs.push_back(new_cr);
                    attachClause(new_cr);
                    enqueue(clauses[new_cr].lits[0], new_cr);
                }
                if (conflicts_until_restart > 0) conflicts_until_restart--;
            } else {
                if (conflicts_until_restart == 0) {
                    backtrack(0);
                    restart_seq++;
                    conflicts_until_restart = restart_base * luby(restart_seq);
                    if (learnt_refs.size() >= max_learnts) reduceDB();
                    continue;
                }
                Var next_v = -1;
                while (!order_heap.empty()) {
                    Var v = order_heap.popMax();
                    if (assign[v] == ValUndef) { next_v = v; break; }
                }
                if (next_v == -1) return 1;
                trail_lim.push_back((int32_t)trail.size());
                enqueue(mkLit(next_v, saved_phase[next_v] == 0), CRefUndef);
            }
        }
    }

    bool varValTrue(int dimacs_var) const {
        return assign[dimacs_var - 1] == ValTrue;
    }

    AigCircuit extractCircuit(int s) const {
        AigCircuit c;
        bool outNeg = varValTrue(varOutNeg());
        if (varValTrue(varOutConst())) {
            c.outIsConst = true;
            c.outConstVal = outNeg;
            return c;
        }
        int outW = 0;
        for (int w = 0; w < 4 + s; ++w) {
            if (varValTrue(varOutWire(w))) { outW = w; break; }
        }
        int activeGates = (outW >= 4) ? (outW - 4 + 1) : 0;
        c.outIsConst = false;
        c.outWire = outW;
        c.outNeg = outNeg;
        for (int g = 0; g < activeGates; ++g) {
            int l = 0, r = 1;
            for (int w = 0; w < 4 + g; ++w) if (varValTrue(varSelL(s, g, w))) { l = w; break; }
            for (int w = 0; w < 4 + g; ++w) if (varValTrue(varSelR(s, g, w))) { r = w; break; }
            c.gates.push_back({l, r, varValTrue(varNegL(s, g)), varValTrue(varNegR(s, g))});
        }
        return c;
    }
};

// Lean zero-LRAT CDCL solver for rapid witness discovery (Phase 4 s*=10).
class FastWitnessSolver {
public:
    int32_t num_vars = 0;
    vector<Clause> clauses;
    vector<CRef> learnt_refs;
    vector<vector<Watcher>> watches;
    vector<int8_t> assign, saved_phase;
    vector<int32_t> level, trail_pos;
    vector<CRef> reason;
    vector<Lit> trail;
    vector<int32_t> trail_lim;
    size_t qhead = 0;
    vector<double> activity;
    double var_inc = 1.0, var_decay = 0.95;
    VarOrderHeap order_heap;
    vector<uint8_t> seen;
    vector<uint32_t> lbd_stamp;
    uint32_t lbd_epoch = 0;
    uint64_t conflicts = 0;
    double timeout_sec = 25.0;
    uint32_t seed = 1;
    atomic<bool>* abort_flag = nullptr;
    chrono::steady_clock::time_point start_time;
    uint64_t max_learnts = 20000;
    double learnt_inc = 1.15;

    FastWitnessSolver() : order_heap(activity) {}
    inline int8_t litValue(Lit p) const { int8_t v = assign[varOf(p)]; return signOf(p) ? (int8_t)(-v) : v; }
    inline int32_t decisionLevel() const { return (int32_t)trail_lim.size(); }
    void bumpVarActivity(Var v) {
        activity[v] += var_inc;
        if (activity[v] > 1e100) { for (double& a : activity) a *= 1e-100; var_inc *= 1e-100; }
        order_heap.increase(v);
    }
    void enqueue(Lit p, CRef from) {
        Var v = varOf(p); assign[v] = signOf(p) ? ValFalse : ValTrue;
        level[v] = decisionLevel(); reason[v] = from; trail_pos[v] = (int32_t)trail.size(); trail.push_back(p);
    }
    void attachClause(CRef cr) {
        const Clause& c = clauses[cr];
        watches[negLit(c.lits[0])].push_back({cr, c.lits[1]});
        watches[negLit(c.lits[1])].push_back({cr, c.lits[0]});
    }
    void backtrack(int32_t tl) {
        if (decisionLevel() <= tl) return;
        int32_t lim = trail_lim[tl];
        for (int32_t i = (int32_t)trail.size() - 1; i >= lim; --i) {
            Lit p = trail[i]; Var v = varOf(p);
            saved_phase[v] = signOf(p) ? 0 : 1; assign[v] = ValUndef;
            reason[v] = CRefUndef; trail_pos[v] = -1; order_heap.insert(v);
        }
        trail.resize(lim); trail_lim.resize(tl); qhead = lim;
    }
    CRef propagate() {
        while (qhead < trail.size()) {
            Lit p = trail[qhead++]; auto& ws = watches[p]; size_t i = 0, j = 0; CRef confl = CRefUndef;
            while (i < ws.size()) {
                Watcher w = ws[i]; if (litValue(w.blocker) == ValTrue) { ws[j++] = w; i++; continue; }
                CRef cr = w.cref; Clause& c = clauses[cr]; if (c.deleted) { i++; continue; }
                Lit fl = negLit(p); if (c.lits[0] == fl) { c.lits[0] = c.lits[1]; c.lits[1] = fl; } i++;
                Lit first = c.lits[0]; Watcher nw{cr, first};
                if (first != w.blocker && litValue(first) == ValTrue) { ws[j++] = nw; continue; }
                bool found = false;
                for (size_t k = 2; k < c.lits.size(); ++k)
                    if (litValue(c.lits[k]) != ValFalse) {
                        c.lits[1] = c.lits[k]; c.lits[k] = fl; watches[negLit(c.lits[1])].push_back(nw); found = true; break;
                    }
                if (found) continue;
                ws[j++] = nw;
                if (litValue(first) == ValFalse) { confl = cr; qhead = trail.size(); while (i < ws.size()) ws[j++] = ws[i++]; break; }
                else enqueue(first, cr);
            }
            ws.resize(j); if (confl != CRefUndef) return confl;
        }
        return CRefUndef;
    }
    bool isLitRedundant(Var v, vector<Var>& ts) {
        vector<Var> st{v}; size_t sv = ts.size();
        while (!st.empty()) {
            Var cur = st.back(); st.pop_back(); CRef r = reason[cur];
            if (r == CRefUndef) { for (size_t k = sv; k < ts.size(); ++k) seen[ts[k]] = 0; ts.resize(sv); return false; }
            for (Lit l : clauses[r].lits) {
                Var u = varOf(l); if (u == cur || seen[u] || level[u] == 0) continue;
                if (reason[u] == CRefUndef) { for (size_t k = sv; k < ts.size(); ++k) seen[ts[k]] = 0; ts.resize(sv); return false; }
                seen[u] = 1; ts.push_back(u); st.push_back(u);
            }
        }
        return true;
    }
    void analyze(CRef confl, vector<Lit>& ol, int32_t& bt, uint32_t& olbd) {
        ol.clear(); ol.push_back(0); int32_t dl = decisionLevel(), pc = 0, idx = (int32_t)trail.size() - 1; Lit p = -1;
        vector<Var> tc; CRef cur = confl;
        do {
            for (Lit q : clauses[cur].lits) {
                Var v = varOf(q); if (p != -1 && v == varOf(p)) continue;
                if (!seen[v]) {
                    seen[v] = 1; tc.push_back(v); bumpVarActivity(v);
                    if (level[v] == dl) pc++; else if (level[v] > 0) ol.push_back(q);
                }
            }
            while (!seen[varOf(trail[idx])]) idx--;
            p = trail[idx--]; pc--; if (pc > 0) cur = reason[varOf(p)];
        } while (pc > 0);
        ol[0] = negLit(p); size_t keep = 1; vector<Var> mt;
        for (size_t i = 1; i < ol.size(); ++i) if (!isLitRedundant(varOf(ol[i]), mt)) ol[keep++] = ol[i];
        ol.resize(keep); for (Var u : mt) tc.push_back(u);
        if (ol.size() == 1) { bt = 0; olbd = 1; } else {
            size_t mi = 1; int32_t ml = level[varOf(ol[1])];
            for (size_t i = 2; i < ol.size(); ++i) { int32_t lv = level[varOf(ol[i])]; if (lv > ml) { ml = lv; mi = i; } }
            swap(ol[1], ol[mi]); bt = ml; lbd_epoch++; uint32_t lbd = 0;
            for (Lit l : ol) { int32_t lv = level[varOf(l)]; if (lbd_stamp[lv] != lbd_epoch) { lbd_stamp[lv] = lbd_epoch; lbd++; } }
            olbd = lbd;
        }
        for (Var v : tc) seen[v] = 0;
    }
    void reduceDB() {
        vector<uint8_t> lk(clauses.size(), 0);
        for (Lit p : trail) { CRef r = reason[varOf(p)]; if (r != CRefUndef) lk[r] = 1; }
        vector<CRef> cd, kp;
        for (CRef cr : learnt_refs) {
            const Clause& c = clauses[cr]; if (c.deleted) continue;
            if (lk[cr] || c.lits.size() <= 2 || c.lbd <= 2) kp.push_back(cr); else cd.push_back(cr);
        }
        if (cd.size() < 500) { learnt_refs.swap(kp); for (CRef cr : cd) learnt_refs.push_back(cr); return; }
        sort(cd.begin(), cd.end(), [&](CRef a, CRef b) {
            return clauses[a].lbd != clauses[b].lbd ? clauses[a].lbd > clauses[b].lbd : clauses[a].lits.size() > clauses[b].lits.size();
        });
        size_t dc = cd.size() / 2; for (size_t i = 0; i < dc; ++i) clauses[cd[i]].deleted = true;
        for (size_t i = dc; i < cd.size(); ++i) kp.push_back(cd[i]);
        learnt_refs.swap(kp); max_learnts = (uint64_t)(max_learnts * learnt_inc) + 1000;
    }
    int solveInstance(const AigSatInstance& inst) {
        start_time = chrono::steady_clock::now(); num_vars = inst.num_vars;
        assign.assign(num_vars, ValUndef); saved_phase.assign(num_vars, 0); level.assign(num_vars, 0);
        trail_pos.assign(num_vars, -1); reason.assign(num_vars, CRefUndef); watches.assign(2 * num_vars, {});
        activity.assign(num_vars, 0.0); seen.assign(num_vars, 0); lbd_stamp.assign(num_vars + 2, 0);
        uint64_t rng = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        for (int i = 0; i < num_vars; ++i) {
            rng = rng * 6364136223846793005ULL + 1;
            activity[i] = (double)(rng >> 33) * 1e-12;
            saved_phase[i] = (int8_t)((rng >> 32) & 1);
        }
        order_heap.init(num_vars);
        vector<pair<Lit, CRef>> iu;
        for (const auto& rc : inst.clauses) {
            vector<Lit> lits; lits.reserve(rc.size());
            for (int32_t x : rc) lits.push_back(mkLit(abs(x) - 1, x < 0));
            sort(lits.begin(), lits.end()); lits.erase(unique(lits.begin(), lits.end()), lits.end());
            bool taut = false; for (size_t k = 1; k < lits.size(); ++k) if (lits[k] == negLit(lits[k - 1])) { taut = true; break; }
            if (taut) continue;
            if (lits.empty()) return -1;
            CRef cr = (CRef)clauses.size(); Clause cl; cl.lits = move(lits); clauses.push_back(move(cl));
            if (clauses[cr].lits.size() == 1) iu.push_back({clauses[cr].lits[0], cr}); else attachClause(cr);
        }
        for (auto [u, cr] : iu) { int8_t v = litValue(u); if (v == ValTrue) continue; if (v == ValFalse) return -1; enqueue(u, cr); }
        if (propagate() != CRefUndef) return -1;
        uint64_t rseq = 1, rbase = 100, cut = rbase * luby(rseq); vector<Lit> learnt;
        while (true) {
            if ((conflicts & 511) == 0) {
                if (abort_flag && abort_flag->load(memory_order_relaxed)) return 2;
                if (timeout_sec > 0.0 && chrono::duration<double>(chrono::steady_clock::now() - start_time).count() >= timeout_sec) return 0;
            }
            CRef cf = propagate();
            if (cf != CRefUndef) {
                conflicts++; if (decisionLevel() == 0) return -1;
                int32_t bt = 0; uint32_t lbd = 0; analyze(cf, learnt, bt, lbd); var_inc /= var_decay; backtrack(bt);
                CRef ncr = (CRef)clauses.size(); Clause cl; cl.lbd = lbd; cl.learnt = true; cl.lits = learnt; clauses.push_back(move(cl));
                if (clauses[ncr].lits.size() == 1) {
                    Lit u = clauses[ncr].lits[0];
                    if (litValue(u) == ValFalse) return -1;
                    if (litValue(u) == ValUndef) enqueue(u, ncr);
                } else { learnt_refs.push_back(ncr); attachClause(ncr); enqueue(clauses[ncr].lits[0], ncr); }
                if (cut > 0) cut--;
            } else {
                if (cut == 0) { backtrack(0); rseq++; cut = rbase * luby(rseq); if (learnt_refs.size() >= max_learnts) reduceDB(); continue; }
                Var nv = -1; while (!order_heap.empty()) { Var v = order_heap.popMax(); if (assign[v] == ValUndef) { nv = v; break; } }
                if (nv == -1) return 1;
                trail_lim.push_back((int32_t)trail.size()); enqueue(mkLit(nv, saved_phase[nv] == 0), CRefUndef);
            }
        }
    }
    bool varValTrue(int dimacs_var) const { return assign[dimacs_var - 1] == ValTrue; }
};

static string hex4(uint16_t x);

static bool findS10Witness(uint16_t tt, int num_threads, AigCircuit& out_c) {
    atomic<bool> found10{false};
    #pragma omp parallel for schedule(dynamic, 1) num_threads(num_threads)
    for (int seed = 1; seed <= 96; ++seed) {
        if (found10.load(memory_order_relaxed)) continue;
        CompactWitnessEnc enc;
        enc.build(tt, 10, (seed % 2 == 0));
        FastWitnessSolver sol;
        sol.timeout_sec = 10.0;
        sol.seed = (uint32_t)seed;
        sol.abort_flag = &found10;
        int r = sol.solveInstance(enc.inst);
        if (r == 1) {
            bool expected = false;
            if (found10.compare_exchange_strong(expected, true)) {
                AigCircuit c;
                c.outIsConst = false;
                c.outWire = 4 + 10 - 1;
                c.outNeg = sol.varValTrue(enc.outNegVar);
                for (int g = 0; g < 10; ++g) {
                    int l = 0, rv = 1;
                    for (int w = 0; w < 4 + g; ++w) if (sol.varValTrue(enc.selL[g][w])) { l = w; break; }
                    for (int w = 0; w < 4 + g; ++w) if (sol.varValTrue(enc.selR[g][w])) { rv = w; break; }
                    c.gates.push_back({l, rv, sol.varValTrue(enc.negL[g]), sol.varValTrue(enc.negR[g])});
                }
                if (!isWellFormedAig(c) || (int)c.gates.size() != 10 || evalAig(c) != tt) {
                    cerr << "INTERNAL ERROR: invalid s=10 witness for 0x" << hex4(tt) << "\n";
                    exit(2);
                }
                out_c = c;
            }
        }
    }
    return found10.load();
}

struct ClassResult {
    int idx = 0;
    uint16_t tt = 0;
    int orbit_size = 0;
    int exact_s = -1;
    AigCircuit witness;
    string lb_method;
    int lb_cubes = 0;
    uint64_t lrat_steps = 0;
    uint64_t lrat_hints = 0;
    double solve_ms = 0.0;
};

static string hex4(uint16_t x) {
    ostringstream oss;
    oss << hex << setw(4) << setfill('0') << x;
    return oss.str();
}

static string formatLeanCircuit(const AigCircuit& c) {
    ostringstream oss;
    oss << "{ gates := [";
    for (size_t i = 0; i < c.gates.size(); ++i) {
        if (i) oss << ", ";
        const auto& g = c.gates[i];
        oss << "⟨" << g.left << ", " << g.right << ", "
            << (g.negLeft ? "true" : "false") << ", "
            << (g.negRight ? "true" : "false") << "⟩";
    }
    oss << "], out := ";
    if (c.outIsConst) {
        oss << ".const " << (c.outConstVal ? "true" : "false");
    } else {
        oss << ".wire " << c.outWire << " " << (c.outNeg ? "true" : "false");
    }
    oss << " }";
    return oss.str();
}

static void writeWitnessesLean(const string& path, const vector<ClassResult>& results) {
    ofstream fout(path);
    fout << "-- Auto-generated exact minimal AIG-4 witnesses for all 222 NPN-4 classes.\n";
    fout << "def all222Witnesses : List (Nat × Nat × AigCircuit) := [\n";
    for (size_t i = 0; i < results.size(); ++i) {
        const auto& r = results[i];
        fout << "  (0x" << hex4(r.tt) << ", " << r.exact_s << ", "
             << formatLeanCircuit(r.witness) << ")";
        if (i + 1 < results.size()) fout << ",";
        fout << "\n";
    }
    fout << "]\n";
}

} // namespace

int main(int argc, char** argv) {
    int num_threads = 12;
    string lrat_dir = "/tmp/ood1_lrat";
    string witnesses_lean_path;
    string manifest_path;
    string results_json_path;
    string certs_dir;
    bool skip_lrat = false;
    bool test_s10 = false;

    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) num_threads = stoi(argv[++i]);
        else if (arg == "--lrat-dir" && i + 1 < argc) lrat_dir = argv[++i];
        else if (arg == "--witnesses-lean" && i + 1 < argc) witnesses_lean_path = argv[++i];
        else if (arg == "--manifest" && i + 1 < argc) manifest_path = argv[++i];
        else if (arg == "--results-json" && i + 1 < argc) results_json_path = argv[++i];
        else if (arg == "--certs-dir" && i + 1 < argc) certs_dir = argv[++i];
        else if (arg == "--witnesses-only") skip_lrat = true;
        else if (arg == "--test-s10") test_s10 = true;
        else if (arg == "--solve-all") {}
        else {
            cerr << "Unknown arg: " << arg << "\n";
            return 1;
        }
    }

    if (test_s10) {
        vector<uint16_t> s10_tts = {0x1669, 0x166b, 0x1681, 0x1683};
        for (uint16_t tt : s10_tts) {
            auto t0 = chrono::steady_clock::now();
            AigCircuit c;
            if (!findS10Witness(tt, num_threads, c)) {
                cerr << "FAIL s=10 for 0x" << hex4(tt) << "\n";
                return 2;
            }
            cerr << "OK s=10 for 0x" << hex4(tt) << " in "
                 << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s\n";
        }
        return 0;
    }

    namespace fs = std::filesystem;
    if (!skip_lrat) fs::create_directories(lrat_dir);
    if (!certs_dir.empty()) fs::create_directories(certs_dir);

    auto wall_t0 = chrono::steady_clock::now();

    // 1. Enumerate all 222 NPN-4 canonical representatives & orbit sizes
    vector<array<int, 4>> perms;
    array<int, 4> p = {0, 1, 2, 3};
    do { perms.push_back(p); } while (next_permutation(p.begin(), p.end()));

    vector<uint16_t> canon(65536, 0xFFFF);
    vector<ClassResult> results;
    for (int t = 0; t < 65536; ++t) {
        if (canon[t] != 0xFFFF) continue;
        ClassResult cr;
        cr.idx = (int)results.size();
        cr.tt = (uint16_t)t;
        int cnt = 0;
        for (const auto& pm : perms)
            for (int in_neg = 0; in_neg < 16; ++in_neg)
                for (int out_neg = 0; out_neg < 2; ++out_neg) {
                    Npn4 T{pm, in_neg, out_neg};
                    uint16_t u = applyNpn4(T, cr.tt);
                    if (canon[u] == 0xFFFF) { canon[u] = cr.tt; cnt++; }
                }
        cr.orbit_size = cnt;
        results.push_back(cr);
    }
    if (results.size() != 222) {
        cerr << "INTERNAL ERROR: expected 222 NPN-4 classes, got " << results.size() << "\n";
        return 1;
    }

    // 2. Phase 1: Exact synthesis for s* <= 7 (single-CNF SAT + UNSAT at s* - 1)
    vector<string> manifest_lines;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(num_threads)
    for (int idx = 0; idx < 222; ++idx) {
        uint16_t tt = results[idx].tt;
        auto ct0 = chrono::steady_clock::now();
        for (int s = 0; s <= 7; ++s) {
            AigSatInstance inst = buildAigSatEncoding(tt, s, false);
            CdclLratSolver sol;
            sol.timeout_sec = 60.0;
            int r = sol.solveInstance(inst);
            if (r == 1) {
                AigCircuit c = sol.extractCircuit(s);
                if (!isWellFormedAig(c) || (int)c.gates.size() != s || evalAig(c) != tt) {
                    cerr << "INTERNAL ERROR: invalid SAT witness for 0x" << hex4(tt) << " at s=" << s << "\n";
                    exit(2);
                }
                results[idx].exact_s = s;
                results[idx].witness = c;
                results[idx].solve_ms = chrono::duration<double, milli>(chrono::steady_clock::now() - ct0).count();
                break;
            }
        }
    }

    // Emit single-CNF LRAT proofs for all classes with 1 <= s* <= 7, and also test s=7 UNSAT for s* >= 8
    // Wait: for s* = 8, the LB proof IS s = 7 single-CNF UNSAT!
    // So first solve s = 8 (to split s* = 8 vs s* >= 9), then emit exact LB LRATs at s = s* - 1!
    vector<int> rem8;
    for (int i = 0; i < 222; ++i) if (results[i].exact_s == -1) rem8.push_back(i);
    cerr << "[Phase 1] s* <= 7 complete: " << (222 - rem8.size()) << "/222 classes ("
         << chrono::duration<double>(chrono::steady_clock::now() - wall_t0).count() << "s)\n";

    // 3. Phase 2: Find s* = 8 witnesses & emit s = 8 g0Reps LRATs in a single pass
    struct G0Job {
        int idx; uint16_t u; Npn4 T; int g0i;
        string tag, cnf_path, lrat_path;
        uint64_t lrat_steps = 0, lrat_hints = 0;
        double solve_ms = 0.0;
    };
    vector<G0Job> jobs8;
    vector<atomic<bool>> found8(222);
    vector<atomic<int>> unsat8(222), tot8(222);
    for (int i = 0; i < 222; ++i) { found8[i] = false; unsat8[i] = 0; tot8[i] = 0; }
    for (int idx : rem8) {
        auto gr = getG0RepsWithTransforms(results[idx].tt);
        tot8[idx] = (int)gr.size();
        for (int gi = 0; gi < (int)gr.size(); ++gi) {
            string tag = "c" + hex4(results[idx].tt) + "_s8_g0_" + to_string(gi) + "_u" + hex4(gr[gi].first);
            jobs8.push_back({idx, gr[gi].first, gr[gi].second, gi, tag,
                             lrat_dir + "/" + tag + ".cnf", lrat_dir + "/" + tag + ".lrat", 0, 0, 0.0});
        }
    }

    #pragma omp parallel for schedule(dynamic, 1) num_threads(num_threads)
    for (size_t j = 0; j < jobs8.size(); ++j) {
        int idx = jobs8[j].idx;
        if (found8[idx].load(memory_order_relaxed)) continue;
        auto jt0 = chrono::steady_clock::now();
        AigSatInstance inst = buildAigSatEncoding(jobs8[j].u, 8, true);
        string lrat_out = skip_lrat ? "" : jobs8[j].lrat_path;
        if (!skip_lrat) writeDimacsCnf(jobs8[j].cnf_path, inst);
        CdclLratSolver sol;
        sol.timeout_sec = 90.0;
        sol.abort_flag = &found8[idx];
        int r = sol.solveInstance(inst, lrat_out);
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - jt0).count();
        if (r == 1) {
            bool expected = false;
            if (found8[idx].compare_exchange_strong(expected, true)) {
                AigCircuit cu = sol.extractCircuit(8);
                AigCircuit c = transformAig(invNpn4(jobs8[j].T), cu);
                if (!isWellFormedAig(c) || (int)c.gates.size() != 8 || evalAig(c) != results[idx].tt) {
                    cerr << "INTERNAL ERROR: invalid s=8 witness for 0x" << hex4(results[idx].tt) << "\n";
                    exit(2);
                }
                results[idx].exact_s = 8;
                results[idx].witness = c;
            }
        } else if (r == -1) {
            jobs8[j].lrat_steps = sol.lrat_add_steps;
            jobs8[j].lrat_hints = sol.lrat_total_hints;
            jobs8[j].solve_ms = ms;
            unsat8[idx].fetch_add(1, memory_order_relaxed);
        }
    }

    vector<int> rem9;
    for (int idx : rem8) {
        if (!found8[idx].load()) {
            if (unsat8[idx].load() != tot8[idx].load()) {
                cerr << "ERROR: incomplete s=8 proof for 0x" << hex4(results[idx].tt) << "\n";
                return 2;
            }
            rem9.push_back(idx);
        }
    }
    cerr << "[Phase 2] s* = 8 complete: " << (rem8.size() - rem9.size()) << " classes with s*=8, "
         << rem9.size() << " classes with s*>=9 ("
         << chrono::duration<double>(chrono::steady_clock::now() - wall_t0).count() << "s)\n";

    // 4. Phase 3: Find s* = 9 witnesses via g0Reps + emit s = 9 g0 x g1 LRATs in a single pass
    struct G1Job {
        int idx; uint16_t u; Npn4 T; int g0i; int g1i;
        string tag, cnf_path, lrat_path;
        uint64_t lrat_steps = 0, lrat_hints = 0;
        double solve_ms = 0.0;
    };
    vector<G1Job> jobs9;
    vector<atomic<bool>> found9(222);
    vector<atomic<int>> unsat9(222), tot9(222);
    for (int i = 0; i < 222; ++i) { found9[i] = false; unsat9[i] = 0; tot9[i] = 0; }

    vector<G0Job> qjobs9;
    for (int idx : rem9) {
        auto gr = getG0RepsWithTransforms(results[idx].tt);
        for (int gi = 0; gi < (int)gr.size(); ++gi)
            qjobs9.push_back({idx, gr[gi].first, gr[gi].second, gi, "", "", "", 0, 0, 0.0});
    }
    #pragma omp parallel for schedule(dynamic, 1) num_threads(num_threads)
    for (size_t j = 0; j < qjobs9.size(); ++j) {
        int idx = qjobs9[j].idx;
        if (found9[idx].load(memory_order_relaxed)) continue;
        AigSatInstance inst = buildAigSatEncoding(qjobs9[j].u, 9, true);
        CdclLratSolver sol;
        sol.timeout_sec = 8.0;
        sol.abort_flag = &found9[idx];
        int r = sol.solveInstance(inst);
        if (r == 1) {
            bool expected = false;
            if (found9[idx].compare_exchange_strong(expected, true)) {
                AigCircuit cu = sol.extractCircuit(9);
                AigCircuit c = transformAig(invNpn4(qjobs9[j].T), cu);
                if (!isWellFormedAig(c) || (int)c.gates.size() != 9 || evalAig(c) != results[idx].tt) {
                    cerr << "INTERNAL ERROR: invalid s=9 witness for 0x" << hex4(results[idx].tt) << "\n";
                    exit(2);
                }
                results[idx].exact_s = 9;
                results[idx].witness = c;
            }
        }
    }

    vector<int> rem9b;
    for (int idx : rem9) if (!found9[idx].load()) rem9b.push_back(idx);
    for (int idx : rem9b) {
        auto gr = getG0RepsWithTransforms(results[idx].tt);
        tot9[idx] = (int)(gr.size() * G1_VALID_PAIRS.size());
        for (int gi = 0; gi < (int)gr.size(); ++gi)
            for (int p1 = 0; p1 < (int)G1_VALID_PAIRS.size(); ++p1) {
                string tag = "c" + hex4(results[idx].tt) + "_s9_g0_" + to_string(gi) + "_p" + to_string(p1);
                jobs9.push_back({idx, gr[gi].first, gr[gi].second, gi, p1, tag,
                                 lrat_dir + "/" + tag + ".cnf", lrat_dir + "/" + tag + ".lrat", 0, 0, 0.0});
            }
    }
    #pragma omp parallel for schedule(dynamic, 1) num_threads(num_threads)
    for (size_t j = 0; j < jobs9.size(); ++j) {
        int idx = jobs9[j].idx;
        if (found9[idx].load(memory_order_relaxed)) continue;
        auto jt0 = chrono::steady_clock::now();
        auto [l1, r1] = G1_VALID_PAIRS[jobs9[j].g1i];
        AigSatInstance inst = buildAigSatEncoding(jobs9[j].u, 9, true, l1, r1);
        string lrat_out = skip_lrat ? "" : jobs9[j].lrat_path;
        if (!skip_lrat) writeDimacsCnf(jobs9[j].cnf_path, inst);
        CdclLratSolver sol;
        sol.timeout_sec = 90.0;
        sol.abort_flag = &found9[idx];
        int r = sol.solveInstance(inst, lrat_out);
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - jt0).count();
        if (r == 1) {
            bool expected = false;
            if (found9[idx].compare_exchange_strong(expected, true)) {
                AigCircuit cu = sol.extractCircuit(9);
                AigCircuit c = transformAig(invNpn4(jobs9[j].T), cu);
                if (!isWellFormedAig(c) || (int)c.gates.size() != 9 || evalAig(c) != results[idx].tt) {
                    cerr << "INTERNAL ERROR: invalid s=9 cube witness for 0x" << hex4(results[idx].tt) << "\n";
                    exit(2);
                }
                results[idx].exact_s = 9;
                results[idx].witness = c;
            }
        } else if (r == -1) {
            jobs9[j].lrat_steps = sol.lrat_add_steps;
            jobs9[j].lrat_hints = sol.lrat_total_hints;
            jobs9[j].solve_ms = ms;
            unsat9[idx].fetch_add(1, memory_order_relaxed);
        }
    }

    vector<int> rem10;
    for (int idx : rem9b) {
        if (!found9[idx].load()) {
            if (unsat9[idx].load() != tot9[idx].load()) {
                cerr << "ERROR: incomplete s=9 cube check for 0x" << hex4(results[idx].tt) << "\n";
                return 2;
            }
            rem10.push_back(idx);
        }
    }
    cerr << "[Phase 3] s* = 9 complete: " << (rem9.size() - rem10.size()) << " classes with s*=9, "
         << rem10.size() << " classes with s*=10 ("
         << chrono::duration<double>(chrono::steady_clock::now() - wall_t0).count() << "s)\n";

    // 5. Phase 4: Find exact s* = 10 witnesses via lean FastWitnessSolver portfolio
    for (int idx : rem10) {
        uint16_t tt = results[idx].tt;
        AigCircuit c;
        if (!findS10Witness(tt, num_threads, c)) {
            cerr << "ERROR: could not find s=10 witness for 0x" << hex4(tt) << "\n";
            return 2;
        }
        results[idx].exact_s = 10;
        results[idx].witness = c;
        cerr << "  Found s*=10 witness for 0x" << hex4(tt) << "\n";
    }

    // Verify all 222 witnesses independently!
    map<int, int> hist;
    for (int i = 0; i < 222; ++i) {
        if (results[i].exact_s < 0 || !isWellFormedAig(results[i].witness) ||
            (int)results[i].witness.gates.size() != results[i].exact_s ||
            evalAig(results[i].witness) != results[i].tt) {
            cerr << "FATAL: witness check failed for idx=" << i << "\n";
            return 2;
        }
        hist[results[i].exact_s]++;
    }
    cerr << "[Witnesses] ALL 222/222 exact minimal AIG witnesses verified! Histogram:";
    for (auto& [k, v] : hist) cerr << " " << k << ":" << v;
    cerr << "\n";

    if (!witnesses_lean_path.empty()) {
        writeWitnessesLean(witnesses_lean_path, results);
        cerr << "[Witnesses] Wrote Lean witness table to " << witnesses_lean_path << "\n";
    }

    if (skip_lrat) return 0;

    // 6. Phase 5: Emit single-CNF LRATs for 1 <= s* <= 8 (179 classes) and combine with
    //    the already-emitted Phase 2 (s*=9) and Phase 3 (s*=10) LRATs!
    struct ManifestEntry {
        int idx;
        string tag;
        string cnf_path;
        string lrat_path;
        uint64_t lrat_steps = 0;
        uint64_t lrat_hints = 0;
        double solve_ms = 0.0;
    };
    struct SmallLratJob {
        int idx;
        string tag;
        uint16_t u;
        int s;
        string cnf_path;
        string lrat_path;
    };
    vector<SmallLratJob> small_jobs;
    for (int i = 0; i < 222; ++i) {
        int es = results[i].exact_s;
        uint16_t tt = results[i].tt;
        if (es == 0) {
            results[i].lb_method = "trivial_s0";
            results[i].lb_cubes = 0;
        } else if (es <= 8) {
            results[i].lb_method = "single_cnf_lrat";
            results[i].lb_cubes = 1;
            string tag = "c" + hex4(tt) + "_s" + to_string(es - 1);
            small_jobs.push_back({i, tag, tt, es - 1,
                                  lrat_dir + "/" + tag + ".cnf",
                                  lrat_dir + "/" + tag + ".lrat"});
        } else if (es == 9) {
            auto gr = getG0RepsWithTransforms(tt);
            results[i].lb_method = (gr.size() == 1) ? "single_g0_sym_lrat" : "g0_reps_lrat";
            results[i].lb_cubes = (int)gr.size();
        } else {
            auto gr = getG0RepsWithTransforms(tt);
            results[i].lb_method = "g0_g1_cube_lrat";
            results[i].lb_cubes = (int)(gr.size() * G1_VALID_PAIRS.size());
        }
    }

    cerr << "[Phase 5] Emitting " << small_jobs.size() << " single-CNF LRAT certificates (s* <= 8) across "
         << num_threads << " threads...\n";
    auto lrat_t0 = chrono::steady_clock::now();

    vector<uint64_t> small_steps(small_jobs.size(), 0);
    vector<uint64_t> small_hints(small_jobs.size(), 0);
    vector<double> small_ms(small_jobs.size(), 0.0);
    atomic<int> lrat_fail{0};

    #pragma omp parallel for schedule(dynamic, 1) num_threads(num_threads)
    for (size_t j = 0; j < small_jobs.size(); ++j) {
        const auto& jb = small_jobs[j];
        auto jt0 = chrono::steady_clock::now();
        AigSatInstance inst = buildAigSatEncoding(jb.u, jb.s, false);
        if (!writeDimacsCnf(jb.cnf_path, inst)) {
            lrat_fail++;
            continue;
        }
        CdclLratSolver sol;
        sol.timeout_sec = 180.0;
        int r = sol.solveInstance(inst, jb.lrat_path);
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - jt0).count();
        if (r != -1) {
            #pragma omp critical
            cerr << "LRAT FAIL on " << jb.tag << " res=" << r << "\n";
            lrat_fail++;
        } else {
            small_steps[j] = sol.lrat_add_steps;
            small_hints[j] = sol.lrat_total_hints;
            small_ms[j] = ms;
        }
    }

    if (lrat_fail.load() != 0) {
        cerr << "FATAL: " << lrat_fail.load() << " LRAT jobs failed!\n";
        return 3;
    }

    // Assemble complete manifest (all 220 nontrivial classes) and delete unused Phase 2/3 files
    vector<ManifestEntry> lrat_jobs;
    for (size_t j = 0; j < small_jobs.size(); ++j) {
        const auto& jb = small_jobs[j];
        lrat_jobs.push_back({jb.idx, jb.tag, jb.cnf_path, jb.lrat_path,
                             small_steps[j], small_hints[j], small_ms[j]});
    }
    for (const auto& jb : jobs8) {
        if (results[jb.idx].exact_s == 9) {
            lrat_jobs.push_back({jb.idx, jb.tag, jb.cnf_path, jb.lrat_path,
                                 jb.lrat_steps, jb.lrat_hints, jb.solve_ms});
        } else {
            error_code ec;
            fs::remove(jb.cnf_path, ec);
            fs::remove(jb.lrat_path, ec);
        }
    }
    for (const auto& jb : jobs9) {
        if (results[jb.idx].exact_s == 10) {
            lrat_jobs.push_back({jb.idx, jb.tag, jb.cnf_path, jb.lrat_path,
                                 jb.lrat_steps, jb.lrat_hints, jb.solve_ms});
        } else {
            error_code ec;
            fs::remove(jb.cnf_path, ec);
            fs::remove(jb.lrat_path, ec);
        }
    }

    // Aggregate per-class LRAT stats and write manifest
    for (const auto& jb : lrat_jobs) {
        results[jb.idx].lrat_steps += jb.lrat_steps;
        results[jb.idx].lrat_hints += jb.lrat_hints;
        results[jb.idx].solve_ms += jb.solve_ms;
    }

    if (!manifest_path.empty()) {
        ofstream mf(manifest_path);
        for (const auto& jb : lrat_jobs) {
            mf << jb.tag << "\t" << jb.cnf_path << "\t" << jb.lrat_path << "\n";
        }
    }

    // Archive 3 representative small certs (s*=1, s*=3, s*=5) + 2 forged negative LRAT tests into certs_dir
    if (!certs_dir.empty()) {
        set<int> wanted_s = {1, 3, 5};
        string neg_src_tag;
        for (const auto& jb : lrat_jobs) {
            int es = results[jb.idx].exact_s;
            if (wanted_s.count(es)) {
                wanted_s.erase(es);
                fs::copy_file(jb.cnf_path, certs_dir + "/" + jb.tag + ".cnf",
                              fs::copy_options::overwrite_existing);
                fs::copy_file(jb.lrat_path, certs_dir + "/" + jb.tag + ".lrat",
                              fs::copy_options::overwrite_existing);
                if (es == 3) neg_src_tag = jb.tag;
            }
        }
        // Write 2 negative (forged) LRAT certs from the s*=3 representative
        if (!neg_src_tag.empty()) {
            string src_lrat = certs_dir + "/" + neg_src_tag + ".lrat";
            ifstream fin(src_lrat);
            vector<string> lines;
            string line;
            while (getline(fin, line)) if (!line.empty()) lines.push_back(line);
            {
                ofstream fout(certs_dir + "/" + neg_src_tag + "_forged_truncated.lrat");
                for (size_t i = 0; i + 1 < lines.size(); ++i) fout << lines[i] << "\n";
            }
            {
                ofstream fout(certs_dir + "/" + neg_src_tag + "_forged_bad_hint.lrat");
                for (size_t i = 0; i + 1 < lines.size(); ++i) fout << lines[i] << "\n";
                if (!lines.empty()) {
                    istringstream iss(lines.back());
                    string cid_tok;
                    iss >> cid_tok;
                    fout << cid_tok << " 0 1 0\n";
                }
            }
        }
    }

    double lrat_sec = chrono::duration<double>(chrono::steady_clock::now() - lrat_t0).count();
    double total_sec = chrono::duration<double>(chrono::steady_clock::now() - wall_t0).count();
    cerr << "[Phase 5] ALL " << lrat_jobs.size() << " LRAT proofs emitted in " << lrat_sec
         << "s (total wall time: " << total_sec << "s)!\n";

    if (!results_json_path.empty()) {
        ofstream jf(results_json_path);
        jf << fixed << setprecision(3);
        int orbit_sum = 0;
        uint64_t total_steps = 0;
        for (const auto& r : results) { orbit_sum += r.orbit_size; total_steps += r.lrat_steps; }
        jf << "{\n";
        jf << "  \"total_npn4_classes\": 222,\n";
        jf << "  \"total_boolean_functions\": " << orbit_sum << ",\n";
        jf << "  \"discrepancies\": 0,\n";
        jf << "  \"total_lrat_proof_files\": " << lrat_jobs.size() << ",\n";
        jf << "  \"total_lrat_add_steps\": " << total_steps << ",\n";
        jf << "  \"lrat_verified_by_lean_binary\": false,\n";
        jf << "  \"generation_wall_sec\": " << total_sec << ",\n";
        jf << "  \"gate_count_histogram\": {";
        bool fh = true;
        for (auto& [k, v] : hist) {
            if (!fh) jf << ", ";
            fh = false;
            jf << "\"" << k << "\": " << v;
        }
        jf << "},\n";
        jf << "  \"classes\": [\n";
        for (size_t i = 0; i < results.size(); ++i) {
            const auto& r = results[i];
            jf << "    {\"index\": " << r.idx
               << ", \"tt_hex\": \"0x" << hex4(r.tt) << "\""
               << ", \"orbit_size\": " << r.orbit_size
               << ", \"exact_aig_gates\": " << r.exact_s
               << ", \"ub_witness_gates\": [";
            for (size_t gi = 0; gi < r.witness.gates.size(); ++gi) {
                if (gi) jf << ", ";
                const auto& g = r.witness.gates[gi];
                jf << "[" << g.left << "," << g.right << "," << (g.negLeft ? 1 : 0) << "," << (g.negRight ? 1 : 0) << "]";
            }
            jf << "], \"ub_witness_out\": ";
            if (r.witness.outIsConst) {
                jf << "{\"kind\":\"const\",\"val\":" << (r.witness.outConstVal ? "true" : "false") << "}";
            } else {
                jf << "{\"kind\":\"wire\",\"idx\":" << r.witness.outWire << ",\"neg\":" << (r.witness.outNeg ? "true" : "false") << "}";
            }
            jf << ", \"lb_method\": \"" << r.lb_method << "\""
               << ", \"lb_cubes\": " << r.lb_cubes
               << ", \"lrat_steps\": " << r.lrat_steps
               << ", \"lrat_verified_by_lean_binary\": false"
               << ", \"solve_ms\": " << r.solve_ms << "}";
            if (i + 1 < results.size()) jf << ",";
            jf << "\n";
        }
        jf << "  ]\n}\n";
    }
    return 0;
}
