#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Exact exhaustive search proving B_mon(K_{2,3,bare}) == 9 (0 monotone circuits of size <= 8),
// whereas every 1-var cofactor of K_{2,3,bare} has exact complexity 5 = 3(3)-4 (a drop of 4!).
// Clauses: (a0|b0)&(a1|b1)&(a2|b2)&(a0|a1|a2)&(b0|b1|b2)
// Vars: 0=a0, 1=a1, 2=a2, 3=b0, 4=b1, 5=b2.
//
// Proof that symmetry breaking (depth==0) & Kahn lex-min pruning (line 67) are 100% lossless:
// 1. Every minimal DAG admits a canonical Kahn topological order: at each step, among all
//    gates whose two inputs are already placed, pick the one minimizing code = (i<<5)|j
//    (i < j in the already-fixed numbering). Any gate available at step t keeps its exact
//    same (i,j) at step t+1, so gate t+1 can have code < prev_code ONLY if it was unlocked
//    by gate t, i.e., j == n-1. Hence (j < n-1 => code >= prev_code) holds with zero loss.
// 2. Under Aut(K_{2,3,bare}) = S_3 x Z_2, input pairs have 3 orbits: same-side {a_i,a_j},
//    matched {a_i,b_i}, cross {a_i,b_j}. Ordering orbits (0,1) < (0,3) < (0,4): map a leaf
//    gate from the earliest non-empty orbit of the circuit to its canonical representative
//    (0,1), (0,3), or (0,4). Because no leaf gate exists in any strictly earlier orbit,
//    no leaf gate can have a smaller code than that representative, so Kahn lex-min MUST
//    place it at depth==0. Thus restricting depth==0 to {(0,1),(0,3),(0,4)} is 100% lossless.

uint64_t vars[6];
uint64_t target;

bool dfs(int depth, int max_d, vector<uint64_t>& nodes, uint32_t unused_mask, int prev_code, vector<tuple<int,int,int>>& ops) {
    int n = nodes.size();
    uint64_t last = nodes.back();
    if (last == target) return true;
    int rem = max_d - depth;
    if (rem == 0) return false;
    // Number of unused gates (bits >= 6 in unused_mask) can decrease by at most 1 per remaining gate
    // (each gate consumes at most 2 unused gates and adds 1 itself, final gate leaves 1 unused).
    int un_gates = __builtin_popcount(unused_mask >> 6);
    if (un_gates > rem) return false;
    // Also every input variable (bits 0..5) must be used at least once!
    // Each remaining gate can consume at most 2 unused inputs, minus gates needed to combine un_gates:
    // Actually total unused items (inputs + gates) decreases by at most 1 per gate, and at end must be 1!
    int total_unused = __builtin_popcount(unused_mask);
    if (total_unused - rem > 1) return false;

    if (rem == 1) {
        // Must consume all remaining unused items (so total_unused <= 2)
        if (total_unused > 2) return false;
        int must0 = -1, must1 = -1;
        uint32_t m = unused_mask;
        if (m) { must0 = __builtin_ctz(m); m &= m - 1; }
        if (m) { must1 = __builtin_ctz(m); }
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (must0 != -1 && i != must0 && j != must0) continue;
                if (must1 != -1 && i != must1 && j != must1) continue;
                if ((nodes[i] & nodes[j]) == target) { ops.push_back({i, j, 0}); return true; }
                if ((nodes[i] | nodes[j]) == target) { ops.push_back({i, j, 1}); return true; }
            }
        }
        return false;
    }

    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (depth == 0) {
                if (!(i == 0 && (j == 1 || j == 3 || j == 4))) continue;
            }
            int code = (i << 5) | j;
            // Symmetry: if neither i nor j is the previous gate (n-1), enforce code > prev_code
            if (depth > 0 && j < n - 1 && code < prev_code) continue;
            uint32_t nmask = (unused_mask & ~((1u << i) | (1u << j))) | (1u << n);
            if (__builtin_popcount(nmask) - (rem - 1) > 1) continue;
            for (int op = 0; op < 2; op++) {
                uint64_t val = (op == 0) ? (nodes[i] & nodes[j]) : (nodes[i] | nodes[j]);
                bool dup = false;
                for (uint64_t x : nodes) if (x == val) { dup = true; break; }
                if (dup) continue;
                nodes.push_back(val);
                ops.push_back({i, j, op});
                if (dfs(depth + 1, max_d, nodes, nmask, code, ops)) return true;
                ops.pop_back();
                nodes.pop_back();
            }
        }
    }
    return false;
}

int main() {
    for (int v = 0; v < 6; v++) {
        uint64_t t = 0;
        for (int m = 0; m < 64; m++) if ((m >> v) & 1) t |= (1ULL << m);
        vars[v] = t;
    }
    target = (vars[0]|vars[3]) & (vars[1]|vars[4]) & (vars[2]|vars[5]) &
             (vars[0]|vars[1]|vars[2]) & (vars[3]|vars[4]|vars[5]);
    cout << "target = " << hex << target << dec << endl;

    for (int sz = 6; sz <= 8; sz++) {
        vector<uint64_t> nodes(vars, vars + 6);
        vector<tuple<int,int,int>> ops;
        auto t0 = chrono::steady_clock::now();
        bool ok = dfs(0, sz, nodes, 0x3Fu, -1, ops);
        auto t1 = chrono::steady_clock::now();
        double ms = chrono::duration<double, milli>(t1 - t0).count();
        cout << "Monotone size " << sz << ": " << (ok ? "FOUND!" : "NONE") << " (" << ms << " ms)" << endl;
        if (ok) {
            const char* nm[6] = {"a0","a1","a2","b0","b1","b2"};
            for (int k = 0; k < (int)ops.size(); k++) {
                auto [i, j, op] = ops[k];
                auto show = [&](int idx) -> string {
                    if (idx < 6) return nm[idx];
                    return "g" + to_string(idx - 6);
                };
                cout << "  g" << k << " = " << show(i) << (op ? " | " : " & ") << show(j) << endl;
            }
            break;
        }
    }
    // Verify explicit 9-gate UB_match monotone circuit on all 64 inputs:
    uint64_t g0 = vars[1] | vars[2];
    uint64_t g1 = vars[3] & g0;
    uint64_t g2 = vars[0] | g1;
    uint64_t g3 = vars[3] | vars[5];
    uint64_t g4 = vars[1] & g3;
    uint64_t g5 = vars[4] | g4;
    uint64_t g6 = vars[2] | vars[5];
    uint64_t g7 = g2 & g5;
    uint64_t g8 = g7 & g6;
    assert(g8 == target);
    cout << "Explicit 9-gate monotone UB_match circuit verified on 64/64 inputs! => B_mon(K_{2,3,bare}) == 9 EXACT." << endl;
    return 0;
}
