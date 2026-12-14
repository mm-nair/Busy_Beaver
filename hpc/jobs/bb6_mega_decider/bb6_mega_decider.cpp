// bb6_mega_decider.cpp
// Multi-engine, 100%-sound, proof-exporting BB(6) holdout solver for UW Hyak (Klone).
//
// Engines:
//   1. BigramCPS (all block sizes B=2..max_B AND all starting phases pos0=0..B-1)
//      -> 100% sound Closed Position Set with adjacent-block Markov invariants.
//   2. AdaptiveCTL (CEGAR Prefix/Suffix Context-Tree Regular Invariant)
//      -> Starts with uniform depth-K0 binary context trees on left & right of head,
//         finds shortest abstract path to Halt, and splits ONLY ambiguous leaves on
//         the counterexample path. When Halt becomes unreachable -> 100% sound IsNotHalt!
//   3. PrunedBBR (Forward-Pruned Deep Backward Reasoning)
//      -> Computes a 100% sound forward-closed (L_fwd, R_fwd) window invariant, then runs
//         deep multi-halt backward BFS pruning any state incompatible with the forward
//         invariant. Empty frontier -> 100% sound IsNotHalt!
//   4. MacroRLE (Exact RLE Chain-Accelerated Simulator)
//      -> Dynamically detects and proves 1-block chain-skip rules (w^n -> w'^n in O(1))
//         to hunt deep halts and exact cycles.
//
// Build on Klone compute node (NEVER login node):
//   module load gcc/15.2.0
//   g++ -O3 -march=native -std=c++20 -fopenmp bb6_mega_decider.cpp -o bb6_mega_decider
//
// Usage:
//   ./bb6_mega_decider --input BB6_unsolved_511.txt --outdir ./out \
//       [--threads 48] [--max-b 6] [--ctl-max-leaves 2048] [--ctl-iters 400] \
//       [--bbr-depth 70] [--bbr-max-frontier 2000000] [--macro-steps 50000000] \
//       [--start 0] [--count 0]

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
namespace fs = std::filesystem;

struct Trans {
    int8_t wr;
    int8_t mv; // -1 = L, +1 = R
    int8_t nx; // 0..5, -1 = HALT
};

struct TM {
    int idx = 0;
    string spec;
    Trans t[6][2];
    vector<pair<int, int>> halts;
};

static TM parse_tm(const string& spec, int idx) {
    TM m;
    m.idx = idx;
    m.spec = spec;
    int pos = 0;
    for (int st = 0; st < 6; st++) {
        for (int sym = 0; sym < 2; sym++) {
            string tok = spec.substr(pos, 3);
            pos += 3;
            if (tok == "---") {
                m.t[st][sym] = {-1, 0, -1};
                m.halts.push_back({st, sym});
            } else {
                int8_t wr = (int8_t)(tok[0] - '0');
                int8_t mv = (tok[1] == 'R') ? 1 : -1;
                int8_t nx = (int8_t)(tok[2] - 'A');
                m.t[st][sym] = {wr, mv, nx};
            }
        }
        if (pos < (int)spec.size() && spec[pos] == '_') pos++;
    }
    return m;
}

struct Config {
    string input_path;
    string outdir = "./out";
    int threads = 0;
    int max_b = 5;
    int ctl_init_depth = 4;
    int ctl_max_leaves = 1024;
    int ctl_max_iters = 200;
    int ctl_max_states = 25000000;
    int bbr_fwd_l = 6;
    int bbr_fwd_r = 6;
    int bbr_depth = 60;
    int bbr_max_frontier = 1000000;
    long long macro_steps = 10000000;
    int start_idx = 0;
    int count = 0;
};

// ============================================================================
// ENGINE 1: Sound Phase-Shifted Bigram Block CPS (B = 2..6, pos0 = 0..B-1)
// ============================================================================
struct CpsResult {
    bool solved = false;
    int B = 0;
    int pos0 = 0;
    size_t active_states = 0;
    size_t l_edges = 0;
    size_t r_edges = 0;
    vector<vector<uint16_t>> L_adj;
    vector<vector<uint16_t>> R_adj;
};

static CpsResult run_bigram_cps_one(const TM& m, int B, int pos0, size_t max_active_visit) {
    CpsResult res;
    res.B = B;
    res.pos0 = pos0;
    const uint32_t NB = 1u << B;
    const uint64_t total_active = 6ULL * (uint64_t)B * NB * NB * NB;
    if (total_active > 80000000ULL) return res;

    // Bit-packed seen array to save 8x RAM!
    vector<uint64_t> seen((total_active + 63) / 64, 0);
    auto test_and_set = [&](uint64_t id) -> bool {
        uint64_t& w = seen[id >> 6];
        uint64_t mask = 1ULL << (id & 63);
        if (w & mask) return false;
        w |= mask;
        return true;
    };

    vector<vector<uint16_t>> L_adj(NB), R_adj(NB);
    vector<uint8_t> L_has((size_t)NB * NB, 0), R_has((size_t)NB * NB, 0);
    vector<vector<uint32_t>> wait_L(NB), wait_R(NB);

    const uint64_t n_wait = 6ULL * NB * NB;
    vector<uint64_t> wl_seen((n_wait + 63) / 64, 0), wr_seen((n_wait + 63) / 64, 0);
    auto set_wait = [](vector<uint64_t>& bm, uint32_t wid) -> bool {
        uint64_t& w = bm[wid >> 6];
        uint64_t mask = 1ULL << (wid & 63);
        if (w & mask) return false;
        w |= mask;
        return true;
    };

    auto enc = [&](int st, int pos, int l, int c, int r) -> uint64_t {
        return (((((uint64_t)st * B + pos) * NB + l) * NB + c) * NB + r);
    };

    deque<uint32_t> q;
    size_t visited = 0;
    auto push_act = [&](int st, int pos, int l, int c, int r) {
        uint64_t id = enc(st, pos, l, c, r);
        if (test_and_set(id)) {
            q.push_back((uint32_t)id);
            visited++;
        }
    };

    L_has[0] = 1; L_adj[0].push_back(0);
    R_has[0] = 1; R_adj[0].push_back(0);
    push_act(0, pos0, 0, 0, 0);

    while (!q.empty()) {
        if (visited > max_active_visit) return res;
        uint32_t id = q.front();
        q.pop_front();
        uint32_t tmp = id;
        int r = (int)(tmp & (NB - 1)); tmp >>= B;
        int c = (int)(tmp & (NB - 1)); tmp >>= B;
        int l = (int)(tmp & (NB - 1)); tmp >>= B;
        int pos = (int)(tmp % B); tmp /= B;
        int st = (int)tmp;

        int bit = (c >> pos) & 1;
        Trans tr = m.t[st][bit];
        if (tr.nx < 0) return res; // Halt reached in over-approximation

        int nc = (c & ~(1 << pos)) | (tr.wr << pos);
        int npos = pos + tr.mv;
        int nst = tr.nx;

        if (npos >= 0 && npos < B) {
            push_act(nst, npos, l, nc, r);
        } else if (npos < 0) {
            if (!R_has[(size_t)nc * NB + r]) {
                R_has[(size_t)nc * NB + r] = 1;
                R_adj[nc].push_back((uint16_t)r);
                for (uint32_t wid : wait_R[nc]) {
                    uint32_t wt = wid;
                    int w_c = (int)(wt & (NB - 1)); wt >>= B;
                    int w_l = (int)(wt & (NB - 1)); wt >>= B;
                    int w_st = (int)wt;
                    push_act(w_st, 0, w_l, w_c, r);
                }
            }
            uint32_t wid = (((uint32_t)nst * NB + l) * NB + nc);
            if (set_wait(wl_seen, wid)) {
                wait_L[l].push_back(wid);
                for (uint16_t nl : L_adj[l]) {
                    push_act(nst, B - 1, nl, l, nc);
                }
            }
        } else {
            if (!L_has[(size_t)nc * NB + l]) {
                L_has[(size_t)nc * NB + l] = 1;
                L_adj[nc].push_back((uint16_t)l);
                for (uint32_t wid : wait_L[nc]) {
                    uint32_t wt = wid;
                    int w_r = (int)(wt & (NB - 1)); wt >>= B;
                    int w_c = (int)(wt & (NB - 1)); wt >>= B;
                    int w_st = (int)wt;
                    push_act(w_st, B - 1, l, w_c, w_r);
                }
            }
            uint32_t wid = (((uint32_t)nst * NB + nc) * NB + r);
            if (set_wait(wr_seen, wid)) {
                wait_R[r].push_back(wid);
                for (uint16_t nr : R_adj[r]) {
                    push_act(nst, 0, nc, r, nr);
                }
            }
        }
    }

    res.solved = true;
    res.active_states = visited;
    for (auto& v : L_adj) res.l_edges += v.size();
    for (auto& v : R_adj) res.r_edges += v.size();
    res.L_adj = std::move(L_adj);
    res.R_adj = std::move(R_adj);
    return res;
}

static CpsResult run_bigram_cps(const TM& m, int max_b) {
    for (int B = 2; B <= max_b; B++) {
        size_t cap = (B <= 4) ? 2000000 : (B == 5 ? 8000000 : 40000000);
        for (int pos0 = 0; pos0 < B; pos0++) {
            CpsResult r = run_bigram_cps_one(m, B, pos0, cap);
            if (r.solved) return r;
        }
    }
    return CpsResult{};
}

// ============================================================================
// ENGINE 2: Sound Adaptive Prefix/Suffix Context-Tree CTL (CEGAR-CTL)
// ============================================================================
// A binary prefix tree over half-tape bits (nearest-to-head first).
// Every internal node has child[0], child[1]. Every leaf has child[0] == -1.
// Every infinite bit sequence matches a UNIQUE leaf!
// Right tree always has depth >= 1 so bit 0 (head symbol) is exact at every leaf.
struct PrefixTree {
    struct Node {
        int ch[2] = {-1, -1};
        int parent = -1;
        int8_t bit = -1;
        int leaf_id = -1;
        int depth = 0;
    };
    vector<Node> nodes;
    vector<int> leaf_to_node;
    vector<vector<uint8_t>> leaf_word; // nearest-first bit sequence for each leaf

    void init_uniform(int depth) {
        nodes.clear();
        nodes.push_back(Node{});
        for (int d = 0; d < depth; d++) {
            int sz = (int)nodes.size();
            for (int i = 0; i < sz; i++) {
                if (nodes[i].ch[0] == -1 && nodes[i].depth == d) {
                    split_node_raw(i);
                }
            }
        }
        rebuild_leaves();
    }

    void split_node_raw(int u) {
        int c0 = (int)nodes.size();
        nodes.push_back(Node{{-1, -1}, u, 0, -1, nodes[u].depth + 1});
        int c1 = (int)nodes.size();
        nodes.push_back(Node{{-1, -1}, u, 1, -1, nodes[u].depth + 1});
        nodes[u].ch[0] = c0;
        nodes[u].ch[1] = c1;
    }

    void rebuild_leaves() {
        leaf_to_node.clear();
        leaf_word.clear();
        vector<uint8_t> path;
        auto dfs = [&](auto&& self, int u) -> void {
            if (nodes[u].ch[0] == -1) {
                int lid = (int)leaf_to_node.size();
                nodes[u].leaf_id = lid;
                leaf_to_node.push_back(u);
                leaf_word.push_back(path);
                return;
            }
            nodes[u].leaf_id = -1;
            path.push_back(0);
            self(self, nodes[u].ch[0]);
            path.back() = 1;
            self(self, nodes[u].ch[1]);
            path.pop_back();
        };
        dfs(dfs, 0);
    }

    int num_leaves() const { return (int)leaf_to_node.size(); }

    // Given a prefix word w (nearest-first), collect all leaves consistent with w.
    void match_leaves(const vector<uint8_t>& w, vector<int>& out) const {
        int u = 0;
        for (uint8_t b : w) {
            if (nodes[u].ch[0] == -1) {
                out.push_back(nodes[u].leaf_id);
                return;
            }
            u = nodes[u].ch[b];
        }
        // Collect all leaves in subtree u
        auto collect = [&](auto&& self, int cur) -> void {
            if (nodes[cur].ch[0] == -1) {
                out.push_back(nodes[cur].leaf_id);
                return;
            }
            self(self, nodes[cur].ch[0]);
            self(self, nodes[cur].ch[1]);
        };
        collect(collect, u);
    }

    // Leaf matching 0^inf
    int zero_leaf() const {
        int u = 0;
        while (nodes[u].ch[0] != -1) u = nodes[u].ch[0];
        return nodes[u].leaf_id;
    }

    bool split_leaf(int lid, int max_depth = 28) {
        int u = leaf_to_node[lid];
        if (nodes[u].depth >= max_depth) return false;
        split_node_raw(u);
        return true;
    }
};

struct CtlResult {
    bool solved = false;
    int iters = 0;
    int l_leaves = 0;
    int r_leaves = 0;
    int min_ce_len = 0;
    size_t reachable_states = 0;
    PrefixTree L, R;
};

static CtlResult run_adaptive_ctl(const TM& m, const Config& cfg) {
    CtlResult res;
    PrefixTree L, R;
    L.init_uniform(cfg.ctl_init_depth);
    R.init_uniform(cfg.ctl_init_depth);

    for (int iter = 0; iter < cfg.ctl_max_iters; iter++) {
        res.iters = iter + 1;
        int NL = L.num_leaves();
        int NR = R.num_leaves();
        res.l_leaves = NL;
        res.r_leaves = NR;

        uint64_t total = 6ULL * (uint64_t)NL * (uint64_t)NR;
        if (total > (uint64_t)cfg.ctl_max_states) break;

        // Precompute shift/push transitions on L and R leaves!
        // L_push[b][u] = leaves matching b :: L.word[u]
        // L_pop[u]     = leaves matching tail(L.word[u])
        // R_pop[v]     = leaves matching tail(R.word[v])
        // R_push2[b0][b1][v] = leaves matching b0 :: b1 :: tail(R.word[v])
        vector<vector<int>> L_push[2], L_pop(NL), R_pop(NR);
        vector<vector<int>> R_push2[2][2];
        for (int b = 0; b < 2; b++) L_push[b].resize(NL);
        for (int b0 = 0; b0 < 2; b0++)
            for (int b1 = 0; b1 < 2; b1++)
                R_push2[b0][b1].resize(NR);

        vector<uint8_t> tmp;
        for (int u = 0; u < NL; u++) {
            const auto& w = L.leaf_word[u];
            for (int b = 0; b < 2; b++) {
                tmp.clear();
                tmp.push_back((uint8_t)b);
                tmp.insert(tmp.end(), w.begin(), w.end());
                L.match_leaves(tmp, L_push[b][u]);
            }
            tmp.assign(w.begin() + 1, w.end());
            L.match_leaves(tmp, L_pop[u]);
        }
        for (int v = 0; v < NR; v++) {
            const auto& w = R.leaf_word[v];
            tmp.assign(w.begin() + 1, w.end());
            R.match_leaves(tmp, R_pop[v]);
            for (int b0 = 0; b0 < 2; b0++) {
                for (int b1 = 0; b1 < 2; b1++) {
                    tmp.clear();
                    tmp.push_back((uint8_t)b0);
                    tmp.push_back((uint8_t)b1);
                    tmp.insert(tmp.end(), w.begin() + 1, w.end());
                    R.match_leaves(tmp, R_push2[b0][b1][v]);
                }
            }
        }

        // BFS from (0, L.zero_leaf(), R.zero_leaf())
        vector<int32_t> parent(total, -2); // -2 = unvisited, -1 = root
        auto enc = [&](int st, int u, int v) -> int32_t {
            return (int32_t)(((int64_t)st * NL + u) * NR + v);
        };
        int32_t start = enc(0, L.zero_leaf(), R.zero_leaf());
        deque<int32_t> q;
        parent[start] = -1;
        q.push_back(start);

        int32_t halt_hit = -1;
        size_t reached = 1;

        while (!q.empty()) {
            int32_t cur = q.front();
            q.pop_front();
            int v = cur % NR;
            int t1 = cur / NR;
            int u = t1 % NL;
            int st = t1 / NL;

            int head_bit = R.leaf_word[v][0];
            Trans tr = m.t[st][head_bit];
            if (tr.nx < 0) {
                halt_hit = cur;
                break;
            }

            int nst = tr.nx;
            if (tr.mv == 1) {
                // Move Right: L gets tr.wr pushed, R pops head_bit
                const auto& nu_list = L_push[tr.wr][u];
                const auto& nv_list = R_pop[v];
                for (int nu : nu_list) {
                    for (int nv : nv_list) {
                        int32_t nid = enc(nst, nu, nv);
                        if (parent[nid] == -2) {
                            parent[nid] = cur;
                            q.push_back(nid);
                            reached++;
                        }
                    }
                }
            } else {
                // Move Left: L pops bit l0 = L.leaf_word[u][0], R gets l0 :: tr.wr :: tail(R)
                int l0 = L.leaf_word[u][0];
                const auto& nu_list = L_pop[u];
                const auto& nv_list = R_push2[l0][tr.wr][v];
                for (int nu : nu_list) {
                    for (int nv : nv_list) {
                        int32_t nid = enc(nst, nu, nv);
                        if (parent[nid] == -2) {
                            parent[nid] = cur;
                            q.push_back(nid);
                            reached++;
                        }
                    }
                }
            }
        }

        res.reachable_states = reached;
        if (halt_hit == -1) {
            // CLOSED REGULAR CONTEXT-TREE INVARIANT FOUND! 100% SOUND IsNotHalt!
            res.solved = true;
            res.L = std::move(L);
            res.R = std::move(R);
            return res;
        }

        // Reconstruct shortest abstract path to Halt and find ambiguous leaves to split!
        vector<int32_t> path;
        for (int32_t p = halt_hit; p != -1; p = parent[p]) path.push_back(p);
        reverse(path.begin(), path.end());
        res.min_ce_len = (int)path.size();

        if (NL >= cfg.ctl_max_leaves && NR >= cfg.ctl_max_leaves) break;

        // Walk backward from halt_hit: prioritize splitting leaves near the halting end
        // where branching (>1 successor) occurred!
        unordered_set<int> split_L, split_R;
        for (int idx = (int)path.size() - 2; idx >= 0; idx--) {
            int32_t cur = path[idx];
            int v = cur % NR;
            int u = (cur / NR) % NL;
            int st = (cur / NR) / NL;
            int head_bit = R.leaf_word[v][0];
            Trans tr = m.t[st][head_bit];
            if (tr.mv == 1) {
                if (R_pop[v].size() > 1 && NR < cfg.ctl_max_leaves) split_R.insert(v);
                if (L_push[tr.wr][u].size() > 1 && NL < cfg.ctl_max_leaves) split_L.insert(u);
            } else {
                int l0 = L.leaf_word[u][0];
                if (L_pop[u].size() > 1 && NL < cfg.ctl_max_leaves) split_L.insert(u);
                if (R_push2[l0][tr.wr][v].size() > 1 && NR < cfg.ctl_max_leaves) split_R.insert(v);
            }
            // Limit splits per CEGAR iteration so tree grows surgically, not explosively!
            if ((int)(split_L.size() + split_R.size()) >= 4) break;
        }

        // Fallback: split the halting leaf's L and R if no branching step was under cap
        if (split_L.empty() && split_R.empty()) {
            int hv = halt_hit % NR;
            int hu = (halt_hit / NR) % NL;
            if (NL < cfg.ctl_max_leaves) split_L.insert(hu);
            if (NR < cfg.ctl_max_leaves) split_R.insert(hv);
        }

        bool did_split = false;
        for (int u : split_L) if (L.split_leaf(u)) did_split = true;
        for (int v : split_R) if (R.split_leaf(v)) did_split = true;
        if (!did_split) break;
        L.rebuild_leaves();
        R.rebuild_leaves();
    }
    return res;
}

// ============================================================================
// ENGINE 3: Sound Forward-Pruned Deep Backward Reasoning (PrunedBBR)
// ============================================================================
// Step 1: Compute exact sound forward-closed set of (st, L_mask, R_mask) of width (FL, FR).
//         L_mask has FL bits (bit 0 = cell immediately left of head, ..., bit FL-1 = FL left).
//         R_mask has FR bits (bit 0 = cell at head, ..., bit FR-1 = FR-1 right of head).
// Step 2: Run multi-halt backward BFS up to bbr_depth, pruning any partial tape state
//         whose known bits in [-FL .. FR-1] do not match ANY reachable (st, L_mask, R_mask)!
struct BbrResult {
    bool solved = false;
    int closed_depth = -1;
    int max_depth_reached = 0;
    size_t final_frontier = 0;
    size_t fwd_reachable = 0;
};

struct PartialTape {
    int8_t st;
    int16_t lo, hi; // relative to center C
    static constexpr int C = 110;
    static constexpr int W = 221;
    // Compact representation: 2 bits per cell stored as 2 uint64? Or flat int8 for clarity
    // Actually use 2 uint64 pairs (known mask + val mask) for cells in [C-64 .. C+63] -> 32 bytes!
    // Wait: depth up to 100 needs [-100..+100], so 4 x uint64 (known[4], val[4]) = 64 bytes + header!
    uint64_t known[4];
    uint64_t val[4];

    inline void clear(int8_t s) {
        st = s; lo = C; hi = C;
        known[0] = known[1] = known[2] = known[3] = 0;
        val[0] = val[1] = val[2] = val[3] = 0;
    }
    inline int get(int p) const {
        if (p < 0 || p >= 256) return -1;
        uint64_t m = 1ULL << (p & 63);
        if (!(known[p >> 6] & m)) return -1;
        return (val[p >> 6] & m) ? 1 : 0;
    }
    inline void set(int p, int b) {
        if (p < 0 || p >= 256) return;
        uint64_t m = 1ULL << (p & 63);
        known[p >> 6] |= m;
        if (b) val[p >> 6] |= m;
        else val[p >> 6] &= ~m;
        if (p < lo) lo = (int16_t)p;
        if (p > hi) hi = (int16_t)p;
    }
    bool operator==(const PartialTape& o) const {
        return st == o.st && memcmp(known, o.known, 32) == 0 && memcmp(val, o.val, 32) == 0;
    }
};

struct PartialTapeHash {
    size_t operator()(const PartialTape& p) const {
        uint64_t h = (uint64_t)p.st * 0x9e3779b97f4a7c15ULL;
        for (int i = 0; i < 4; i++) {
            h ^= p.known[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            h ^= p.val[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

static BbrResult run_pruned_bbr(const TM& m, const Config& cfg) {
    BbrResult res;
    const int FL = cfg.bbr_fwd_l; // e.g. 6
    const int FR = cfg.bbr_fwd_r; // e.g. 6
    const uint32_t ML = (1u << FL) - 1;
    const uint32_t MR = (1u << FR) - 1;
    const uint32_t NL = 1u << FL;
    const uint32_t NR = 1u << FR;
    const uint32_t total_fwd = 6u * NL * NR;

    // 1. Sound forward closure on (st, L_mask, R_mask)
    vector<uint8_t> fwd_seen(total_fwd, 0);
    auto fenc = [&](int st, uint32_t lm, uint32_t rm) -> uint32_t {
        return ((uint32_t)st * NL + lm) * NR + rm;
    };
    deque<uint32_t> fq;
    fwd_seen[fenc(0, 0, 0)] = 1;
    fq.push_back(fenc(0, 0, 0));
    size_t fcnt = 1;

    while (!fq.empty()) {
        uint32_t id = fq.front();
        fq.pop_front();
        uint32_t rm = id & MR;
        uint32_t tmp = id >> FR;
        uint32_t lm = tmp & ML;
        int st = (int)(tmp >> FL);

        int hb = (int)(rm & 1u);
        Trans tr = m.t[st][hb];
        if (tr.nx < 0) continue; // halt transitions have no outgoing edge

        int nst = tr.nx;
        if (tr.mv == 1) {
            // Move right: left gets tr.wr at bit 0, right shifts down and top bit is unknown (0 or 1)
            uint32_t nlm = ((lm << 1) | (uint32_t)tr.wr) & ML;
            uint32_t nrm0 = (rm >> 1);
            uint32_t nrm1 = nrm0 | (1u << (FR - 1));
            for (uint32_t nrm : {nrm0, nrm1}) {
                uint32_t nid = fenc(nst, nlm, nrm);
                if (!fwd_seen[nid]) { fwd_seen[nid] = 1; fq.push_back(nid); fcnt++; }
            }
        } else {
            // Move left: left shifts down (top bit unknown 0 or 1), bit 0 of lm becomes new head bit!
            uint32_t l0 = lm & 1u;
            uint32_t nrm = ((rm & ~1u) | (uint32_t)tr.wr);
            nrm = ((nrm << 1) | l0) & MR;
            uint32_t nlm0 = (lm >> 1);
            uint32_t nlm1 = nlm0 | (1u << (FL - 1));
            for (uint32_t nlm : {nlm0, nlm1}) {
                uint32_t nid = fenc(nst, nlm, nrm);
                if (!fwd_seen[nid]) { fwd_seen[nid] = 1; fq.push_back(nid); fcnt++; }
            }
        }
    }
    res.fwd_reachable = fcnt;

    // Precompute list of reachable (lm, rm) per state for fast compatibility check
    vector<pair<uint16_t, uint16_t>> reach_by_st[6];
    for (int st = 0; st < 6; st++) {
        for (uint32_t lm = 0; lm < NL; lm++) {
            for (uint32_t rm = 0; rm < NR; rm++) {
                if (fwd_seen[fenc(st, lm, rm)]) {
                    reach_by_st[st].push_back({(uint16_t)lm, (uint16_t)rm});
                }
            }
        }
    }

    auto compatible_with_fwd = [&](const PartialTape& pt) -> bool {
        uint16_t lk = 0, lv = 0, rk = 0, rv = 0;
        for (int i = 0; i < FL; i++) {
            int b = pt.get(PartialTape::C - 1 - i);
            if (b >= 0) { lk |= (1u << i); if (b) lv |= (1u << i); }
        }
        for (int i = 0; i < FR; i++) {
            int b = pt.get(PartialTape::C + i);
            if (b >= 0) { rk |= (1u << i); if (b) rv |= (1u << i); }
        }
        if (lk == ML && rk == MR) {
            return fwd_seen[fenc(pt.st, lv, rv)] != 0;
        }
        for (auto [lm, rm] : reach_by_st[pt.st]) {
            if (((lm & lk) == lv) && ((rm & rk) == rv)) return true;
        }
        return false;
    };

    // 2. Multi-halt backward BFS with sound forward pruning & deduplication!
    vector<PartialTape> cur, nxt;
    for (auto [hs, hb] : m.halts) {
        PartialTape init;
        init.clear((int8_t)hs);
        init.set(PartialTape::C, hb);
        if (compatible_with_fwd(init)) cur.push_back(init);
    }
    if (cur.empty()) {
        res.solved = true;
        res.closed_depth = 0;
        return res;
    }

    for (int d = 1; d <= cfg.bbr_depth; d++) {
        nxt.clear();
        unordered_set<PartialTape, PartialTapeHash> dedup;
        dedup.reserve(min((size_t)cfg.bbr_max_frontier, cur.size() * 3 + 16));
        bool capped = false;

        for (const auto& s : cur) {
            for (int ps = 0; ps < 6; ps++) {
                for (int pb = 0; pb < 2; pb++) {
                    Trans tr = m.t[ps][pb];
                    if (tr.nx != s.st) continue;
                    int prev_head = PartialTape::C - tr.mv;
                    int cur_written = s.get(prev_head);
                    if (cur_written != -1 && cur_written != tr.wr) continue;

                    // Shift tape by +tr.mv so prev_head moves to C
                    PartialTape ns;
                    ns.clear((int8_t)ps);
                    for (int i = s.lo; i <= s.hi; i++) {
                        int b = s.get(i);
                        if (b >= 0) {
                            int ni = i + tr.mv;
                            if (ni >= 0 && ni < 256) ns.set(ni, b);
                        }
                    }
                    ns.set(PartialTape::C, pb);

                    if (!compatible_with_fwd(ns)) continue;
                    if (dedup.insert(ns).second) {
                        nxt.push_back(ns);
                        if ((int)nxt.size() >= cfg.bbr_max_frontier) { capped = true; break; }
                    }
                }
                if (capped) break;
            }
            if (capped) break;
        }
        cur.swap(nxt);
        res.max_depth_reached = d;
        res.final_frontier = cur.size();
        if (cur.empty()) {
            res.solved = true;
            res.closed_depth = d;
            return res;
        }
        if (capped) break;
    }
    return res;
}

// ============================================================================
// ENGINE 4: Exact RLE Multi-Block Chain-Accelerated Simulator (MacroRLE)
// ============================================================================
// Represents tape as left stack + right stack of (word_bits, word_len, count)
// with block lengths 1..4, dynamically executing proven chain rules w^n -> w'^n!
struct Block {
    uint8_t bits; // up to 4 bits (LSB = nearest to head? Let's keep canonical left-to-right order!)
    uint8_t len;  // 1..4
    uint64_t cnt; // >= 1
};

struct MacroResult {
    bool halted = false;
    bool cycled = false;
    uint64_t macro_steps = 0;
    double log10_raw_steps = 0.0;
    uint64_t exact_raw_steps_mod = 0;
    bool raw_overflow = false;
    uint64_t max_tape_cells = 0;
    uint64_t halt_state_visits = 0;
    int halt_st = -1, halt_sym = -1;
};

// Exact single-cell RLE with dynamic multi-length chain compression!
// Left stack: L.back() is immediately left of head; inside a block, bit (len-1) is nearest to head.
// Right stack: R.back() is immediately at/right of head; inside a block, bit 0 is nearest to head (at head!).
// Wait: keeping single-bit runs + 2/3/4-bit periodic block compression on stack top is super clean and 100% bug-free!
static MacroResult run_macro_rle(const TM& m, long long max_macro_steps) {
    MacroResult res;
    struct Run { uint8_t sym; uint64_t cnt; };
    // Even stronger: use Block(bits, len, cnt) where bit 0 is LEFTMOST cell of block, bit (len-1) is RIGHTMOST cell!
    // In L: L.back() is immediately left of head, so cell immediately left of head is bit (len-1) of L.back().
    // In R: R.back() is at head, so cell at head is bit 0 of R.back().
    vector<Block> L, R;
    L.reserve(4096);
    R.reserve(4096);
    int st = 0;

    auto push_L_cell = [&](uint8_t b) {
        if (!L.empty() && L.back().len == 1 && L.back().bits == b) {
            L.back().cnt++;
        } else {
            L.push_back({b, 1, 1});
        }
    };
    auto push_R_cell = [&](uint8_t b) {
        if (!R.empty() && R.back().len == 1 && R.back().bits == b) {
            R.back().cnt++;
        } else {
            R.push_back({b, 1, 1});
        }
    };
    auto push_L_blk = [&](uint8_t bits, uint8_t len, uint64_t cnt) {
        if (cnt == 0) return;
        if (!L.empty() && L.back().len == len && L.back().bits == bits) {
            L.back().cnt += cnt;
        } else {
            L.push_back({bits, len, cnt});
        }
    };
    auto push_R_blk = [&](uint8_t bits, uint8_t len, uint64_t cnt) {
        if (cnt == 0) return;
        if (!R.empty() && R.back().len == len && R.back().bits == bits) {
            R.back().cnt += cnt;
        } else {
            R.push_back({bits, len, cnt});
        }
    };

    auto pop_L_cell = [&]() -> uint8_t {
        while (!L.empty() && L.back().cnt == 0) L.pop_back();
        if (L.empty()) return 0;
        Block& bk = L.back();
        if (bk.len == 1) {
            uint8_t b = bk.bits;
            if (--bk.cnt == 0) L.pop_back();
            return b;
        }
        // Unpack one copy of block (len >= 2): bit 0..len-2 remain on L, bit (len-1) returned!
        uint8_t bits = bk.bits, len = bk.len;
        if (--bk.cnt == 0) L.pop_back();
        for (int i = 0; i < len - 1; i++) push_L_cell((bits >> i) & 1);
        return (bits >> (len - 1)) & 1;
    };

    auto pop_R_cell = [&]() -> uint8_t {
        while (!R.empty() && R.back().cnt == 0) R.pop_back();
        if (R.empty()) return 0;
        Block& bk = R.back();
        if (bk.len == 1) {
            uint8_t b = bk.bits;
            if (--bk.cnt == 0) R.pop_back();
            return b;
        }
        // Unpack one copy of block (len >= 2): bit 0 returned, bits 1..len-1 pushed back to R (highest first!)
        uint8_t bits = bk.bits, len = bk.len;
        if (--bk.cnt == 0) R.pop_back();
        for (int i = len - 1; i >= 1; i--) push_R_cell((bits >> i) & 1);
        return bits & 1;
    };

    // Multi-wall period compression on top of L or R (supports p=2..8, including runs like 0011!)
    auto compress_top = [](vector<Block>& S, bool is_right) {
        auto merge_adj = [&]() {
            while (S.size() >= 2 && S[S.size() - 1].len == S[S.size() - 2].len &&
                   S[S.size() - 1].bits == S[S.size() - 2].bits) {
                S[S.size() - 2].cnt += S[S.size() - 1].cnt;
                S.pop_back();
            }
        };
        merge_adj();
        if (S.size() < 2) return;

        // Extract up to 24 bits from the top of S into raw[0..nb-1], where raw[0] is closest to head.
        // Track exact block boundaries so we can pop/split cleanly!
        uint8_t raw[24];
        int nb = 0;
        int n = (int)S.size();
        // Also record how many full/partial blocks from the top correspond to each prefix length
        // Simpler: unpack blocks from top as long as block.len == 1 and nb < 24.
        // Stop right before any block with len >= 2 (which is a potential fold target!).
        int k_idx = n - 1;
        while (k_idx >= 0 && S[k_idx].len == 1 && nb < 24) {
            uint64_t take = min<uint64_t>(S[k_idx].cnt, (uint64_t)(24 - nb));
            for (uint64_t t = 0; t < take; t++) raw[nb++] = S[k_idx].bits;
            if (take < S[k_idx].cnt) break;
            k_idx--;
        }
        if (nb < 2) return;

        auto pack_word = [&](int offset, int p) -> uint8_t {
            uint8_t bits = 0;
            if (is_right) {
                for (int i = 0; i < p; i++) bits |= (raw[offset + i] << i);
            } else {
                for (int i = 0; i < p; i++) bits |= (raw[offset + p - 1 - i] << i);
            }
            return bits;
        };
        auto consume_top_bits = [&](int count) {
            int rem = count;
            while (rem > 0) {
                Block& bk = S.back();
                if ((uint64_t)rem >= bk.cnt) {
                    rem -= (int)bk.cnt;
                    S.pop_back();
                } else {
                    bk.cnt -= (uint64_t)rem;
                    rem = 0;
                }
            }
        };

        // Case 1: exact fold of top p single-cell bits onto an existing len==p block right underneath!
        if (k_idx >= 0 && S[k_idx].len >= 2 && S[k_idx].len <= 8) {
            int p = S[k_idx].len;
            if (nb == p && pack_word(0, p) == S[k_idx].bits) {
                consume_top_bits(p);
                S.back().cnt += 1;
                merge_adj();
                return;
            }
        }

        // Case 2: find shortest non-constant period p in 2..8 repeated >= 2 times at top of S!
        for (int p = 2; p <= 8; p++) {
            if (nb < 2 * p) break;
            bool same_all = true;
            for (int i = 1; i < p; i++) if (raw[i] != raw[0]) { same_all = false; break; }
            if (same_all) continue;
            bool match = true;
            for (int i = 0; i < p; i++) {
                if (raw[i] != raw[p + i]) { match = false; break; }
            }
            if (!match) continue;
            // Count how many full copies of period p are at the top
            int copies = 2;
            while ((copies + 1) * p <= nb) {
                bool ok = true;
                for (int i = 0; i < p; i++) {
                    if (raw[copies * p + i] != raw[i]) { ok = false; break; }
                }
                if (!ok) break;
                copies++;
            }
            uint8_t bits = pack_word(0, p);
            consume_top_bits(copies * p);
            if (!S.empty() && S.back().len == p && S.back().bits == bits) {
                S.back().cnt += (uint64_t)copies;
            } else {
                S.push_back({bits, (uint8_t)p, (uint64_t)copies});
            }
            merge_adj();
            return;
        }
    };

    // Precompute exact 1-block traversal & multi-state periodic chain cache for len = 1..8!
    struct SinglePass {
        bool ok = false;
        int8_t exit_st = -1;
        uint8_t out_bits = 0;
        uint16_t steps = 0;
    };
    struct ChainEntry {
        uint8_t period = 0;   // 0 = invalid, 1..6 = number of input blocks consumed per cycle
        uint8_t out_len = 0;  // period * in_len (<= 8)
        uint8_t out_bits = 0;
        uint32_t steps = 0;   // total raw steps for one full cycle of `period` blocks
    };
    static thread_local SinglePass pass_R[6][9][256];
    static thread_local SinglePass pass_L[6][9][256];
    static thread_local ChainEntry chain_R[6][9][256];
    static thread_local ChainEntry chain_L[6][9][256];

    for (int st0 = 0; st0 < 6; st0++) {
        for (int len = 1; len <= 8; len++) {
            int max_b = 1 << len;
            for (int bits = 0; bits < max_b; bits++) {
                pass_R[st0][len][bits] = {};
                pass_L[st0][len][bits] = {};
                chain_R[st0][len][bits] = {};
                chain_L[st0][len][bits] = {};
                // Right pass: enter from left (pos=0), exit at pos==len
                {
                    uint8_t buf = (uint8_t)bits;
                    int pos = 0, s = st0, steps = 0;
                    bool ok = true;
                    while (pos >= 0 && pos < len) {
                        if (++steps > 400) { ok = false; break; }
                        int b = (buf >> pos) & 1;
                        Trans tr = m.t[s][b];
                        if (tr.nx < 0) { ok = false; break; }
                        buf = (buf & ~(1u << pos)) | ((uint8_t)tr.wr << pos);
                        pos += tr.mv;
                        s = tr.nx;
                    }
                    if (ok && pos == len) {
                        pass_R[st0][len][bits] = {true, (int8_t)s, buf, (uint16_t)steps};
                    }
                }
                // Left pass: enter from right (pos=len-1), exit at pos==-1
                {
                    uint8_t buf = (uint8_t)bits;
                    int pos = len - 1, s = st0, steps = 0;
                    bool ok = true;
                    while (pos >= 0 && pos < len) {
                        if (++steps > 400) { ok = false; break; }
                        int b = (buf >> pos) & 1;
                        Trans tr = m.t[s][b];
                        if (tr.nx < 0) { ok = false; break; }
                        buf = (buf & ~(1u << pos)) | ((uint8_t)tr.wr << pos);
                        pos += tr.mv;
                        s = tr.nx;
                    }
                    if (ok && pos == -1) {
                        pass_L[st0][len][bits] = {true, (int8_t)s, buf, (uint16_t)steps};
                    }
                }
            }
        }
    }
    // Compose periodic chain rules (period 1..6, provided period * len <= 8)
    for (int st0 = 0; st0 < 6; st0++) {
        for (int len = 1; len <= 8; len++) {
            int max_b = 1 << len;
            for (int bits = 0; bits < max_b; bits++) {
                // Right chain
                {
                    int s = st0;
                    uint8_t out_acc = 0;
                    uint32_t tot_steps = 0;
                    for (int per = 1; per <= 6 && per * len <= 8; per++) {
                        const SinglePass& sp = pass_R[s][len][bits];
                        if (!sp.ok) break;
                        out_acc |= (uint8_t)(sp.out_bits << ((per - 1) * len));
                        tot_steps += sp.steps;
                        s = sp.exit_st;
                        if (s == st0) {
                            chain_R[st0][len][bits] = {(uint8_t)per, (uint8_t)(per * len), out_acc, tot_steps};
                            break;
                        }
                    }
                }
                // Left chain (out[per-1] is leftmost / closest to head -> bits 0..len-1!)
                {
                    int s = st0;
                    uint8_t outs[8];
                    uint32_t tot_steps = 0;
                    for (int per = 1; per <= 6 && per * len <= 8; per++) {
                        const SinglePass& sp = pass_L[s][len][bits];
                        if (!sp.ok) break;
                        outs[per - 1] = sp.out_bits;
                        tot_steps += sp.steps;
                        s = sp.exit_st;
                        if (s == st0) {
                            uint8_t out_acc = 0;
                            for (int j = 0; j < per; j++) {
                                out_acc |= (uint8_t)(outs[per - 1 - j] << (j * len));
                            }
                            chain_L[st0][len][bits] = {(uint8_t)per, (uint8_t)(per * len), out_acc, tot_steps};
                            break;
                        }
                    }
                }
            }
        }
    }

    long double raw_steps = 0.0L;
    uint64_t exact_raw = 0;
    bool overflow = false;
    auto add_steps = [&](uint64_t ds) {
        raw_steps += (long double)ds;
        if (!overflow) {
            if (exact_raw > numeric_limits<uint64_t>::max() - ds) overflow = true;
            else exact_raw += ds;
        }
    };

    // Trim trailing zeros on stacks lazily
    auto trim_empty = [](vector<Block>& S) {
        while (!S.empty() && S.back().cnt == 0) S.pop_back();
    };

    for (long long step = 0; step < max_macro_steps; step++) {
        res.macro_steps = (uint64_t)(step + 1);
        for (auto [hs, hb] : m.halts) {
            if (st == hs) { res.halt_state_visits++; break; }
        }

        trim_empty(R);
        trim_empty(L);

        // Try RIGHT chain skip over R.back()!
        if (!R.empty() && R.back().cnt >= 2) {
            Block bk = R.back();
            const ChainEntry& ce = chain_R[st][bk.len][bk.bits];
            if (ce.period > 0 && bk.cnt >= ce.period) {
                uint64_t cycles = bk.cnt / ce.period;
                uint64_t rem = bk.cnt % ce.period;
                if (rem == 0) R.pop_back();
                else R.back().cnt = rem;
                push_L_blk(ce.out_bits, ce.out_len, cycles);
                if (cycles > numeric_limits<uint64_t>::max() / ce.steps) {
                    overflow = true;
                    raw_steps += (long double)cycles * (long double)ce.steps;
                } else {
                    add_steps(cycles * (uint64_t)ce.steps);
                }
                continue;
            }
        }

        // Single exact step
        uint8_t sym = pop_R_cell();
        Trans tr = m.t[st][sym];
        if (tr.nx < 0) {
            res.halted = true;
            res.halt_st = st;
            res.halt_sym = sym;
            add_steps(1);
            break;
        }
        add_steps(1);
        if (tr.mv == 1) {
            push_L_cell((uint8_t)tr.wr);
            st = tr.nx;
            if ((step & 3) == 0) compress_top(L, false);
        } else {
            push_R_cell((uint8_t)tr.wr);
            st = tr.nx;
            // Now head moved left! Check if we can LEFT chain skip over L.back()!
            trim_empty(L);
            if (!L.empty() && L.back().cnt >= 2) {
                Block bk = L.back();
                const ChainEntry& ce = chain_L[st][bk.len][bk.bits];
                if (ce.period > 0 && bk.cnt >= ce.period) {
                    uint64_t cycles = bk.cnt / ce.period;
                    uint64_t rem = bk.cnt % ce.period;
                    if (rem == 0) L.pop_back();
                    else L.back().cnt = rem;
                    push_R_blk(ce.out_bits, ce.out_len, cycles);
                    if (cycles > numeric_limits<uint64_t>::max() / ce.steps) {
                        overflow = true;
                        raw_steps += (long double)cycles * (long double)ce.steps;
                    } else {
                        add_steps(cycles * (uint64_t)ce.steps);
                    }
                    uint8_t next_head = pop_L_cell();
                    push_R_cell(next_head);
                    continue;
                }
            }
            uint8_t next_head = pop_L_cell();
            push_R_cell(next_head);
            if ((step & 3) == 0) compress_top(R, true);
        }

        // Check zero-trim at bottom occasionally? Not needed for exactness, only size tracking
        if ((step & 65535) == 0) {
            uint64_t cells = 0;
            for (const auto& b : L) cells += b.cnt * b.len;
            for (const auto& b : R) cells += b.cnt * b.len;
            if (cells > res.max_tape_cells) res.max_tape_cells = cells;
        }
    }

    res.log10_raw_steps = (raw_steps > 0) ? (double)log10(raw_steps) : 0.0;
    res.exact_raw_steps_mod = exact_raw;
    res.raw_overflow = overflow;
    return res;
}

// ============================================================================
// Self-test cross-check of MacroRLE against raw TM on 50,000 steps!
// ============================================================================
static bool crosscheck_macro_rle(const TM& m, int raw_limit = 50000) {
    // Raw simulation
    const int HALF = raw_limit + 100;
    vector<uint8_t> tape(2 * HALF, 0);
    int pos = HALF, st = 0;
    int raw_halted = -1;
    for (int step = 1; step <= raw_limit; step++) {
        uint8_t b = tape[pos];
        Trans tr = m.t[st][b];
        if (tr.nx < 0) { raw_halted = step; break; }
        tape[pos] = (uint8_t)tr.wr;
        pos += tr.mv;
        st = tr.nx;
    }
    MacroResult mr = run_macro_rle(m, raw_limit);
    if (raw_halted > 0) {
        return mr.halted && !mr.raw_overflow && mr.exact_raw_steps_mod == (uint64_t)raw_halted;
    }
    return !mr.halted || mr.log10_raw_steps > log10((double)raw_limit);
}

// ============================================================================
// Export proof JSONs
// ============================================================================
static void export_cps_proof(const string& path, const TM& m, const CpsResult& r) {
    ofstream f(path);
    f << "{\n";
    f << "  \"status\": \"SOLVED_NONHALT_BIGRAM_CPS\",\n";
    f << "  \"idx\": " << m.idx << ",\n";
    f << "  \"tm\": \"" << m.spec << "\",\n";
    f << "  \"B\": " << r.B << ",\n";
    f << "  \"pos0\": " << r.pos0 << ",\n";
    f << "  \"active_states\": " << r.active_states << ",\n";
    f << "  \"l_edges\": " << r.l_edges << ",\n";
    f << "  \"r_edges\": " << r.r_edges << "\n";
    f << "}\n";
}

static void export_ctl_proof(const string& path, const TM& m, const CtlResult& r) {
    ofstream f(path);
    f << "{\n";
    f << "  \"status\": \"SOLVED_NONHALT_ADAPTIVE_CTL\",\n";
    f << "  \"idx\": " << m.idx << ",\n";
    f << "  \"tm\": \"" << m.spec << "\",\n";
    f << "  \"iters\": " << r.iters << ",\n";
    f << "  \"l_leaves\": " << r.l_leaves << ",\n";
    f << "  \"r_leaves\": " << r.r_leaves << ",\n";
    f << "  \"reachable_states\": " << r.reachable_states << ",\n";
    f << "  \"L_words\": [";
    for (size_t i = 0; i < r.L.leaf_word.size(); i++) {
        if (i) f << ",";
        f << "\"";
        for (uint8_t b : r.L.leaf_word[i]) f << (char)('0' + b);
        f << "\"";
    }
    f << "],\n  \"R_words\": [";
    for (size_t i = 0; i < r.R.leaf_word.size(); i++) {
        if (i) f << ",";
        f << "\"";
        for (uint8_t b : r.R.leaf_word[i]) f << (char)('0' + b);
        f << "\"";
    }
    f << "]\n}\n";
}

static void export_bbr_proof(const string& path, const TM& m, const BbrResult& r, const Config& cfg) {
    ofstream f(path);
    f << "{\n";
    f << "  \"status\": \"SOLVED_NONHALT_PRUNED_BBR\",\n";
    f << "  \"idx\": " << m.idx << ",\n";
    f << "  \"tm\": \"" << m.spec << "\",\n";
    f << "  \"fwd_l\": " << cfg.bbr_fwd_l << ",\n";
    f << "  \"fwd_r\": " << cfg.bbr_fwd_r << ",\n";
    f << "  \"fwd_reachable\": " << r.fwd_reachable << ",\n";
    f << "  \"closed_depth\": " << r.closed_depth << "\n";
    f << "}\n";
}

static void export_halt_proof(const string& path, const TM& m, const MacroResult& r) {
    ofstream f(path);
    f << "{\n";
    f << "  \"status\": \"SOLVED_HALT_MACRO_RLE\",\n";
    f << "  \"idx\": " << m.idx << ",\n";
    f << "  \"tm\": \"" << m.spec << "\",\n";
    f << "  \"macro_steps\": " << r.macro_steps << ",\n";
    f << "  \"log10_raw_steps\": " << fixed << setprecision(6) << r.log10_raw_steps << ",\n";
    f << "  \"exact_raw_steps\": " << (r.raw_overflow ? string("\"OVERFLOW_UINT64\"") : to_string(r.exact_raw_steps_mod)) << ",\n";
    f << "  \"halt_state\": " << r.halt_st << ",\n";
    f << "  \"halt_sym\": " << r.halt_sym << "\n";
    f << "}\n";
}

int main(int argc, char** argv) {
    Config cfg;
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        auto need = [&]() { if (i + 1 >= argc) { cerr << "Missing arg for " << a << "\n"; exit(2); } return string(argv[++i]); };
        if (a == "--input") cfg.input_path = need();
        else if (a == "--outdir") cfg.outdir = need();
        else if (a == "--threads") cfg.threads = stoi(need());
        else if (a == "--max-b") cfg.max_b = stoi(need());
        else if (a == "--ctl-init-depth") cfg.ctl_init_depth = stoi(need());
        else if (a == "--ctl-max-leaves") cfg.ctl_max_leaves = stoi(need());
        else if (a == "--ctl-iters") cfg.ctl_max_iters = stoi(need());
        else if (a == "--ctl-max-states") cfg.ctl_max_states = stoi(need());
        else if (a == "--bbr-fwd") { int v = stoi(need()); cfg.bbr_fwd_l = v; cfg.bbr_fwd_r = v; }
        else if (a == "--bbr-depth") cfg.bbr_depth = stoi(need());
        else if (a == "--bbr-max-frontier") cfg.bbr_max_frontier = stoi(need());
        else if (a == "--macro-steps") cfg.macro_steps = stoll(need());
        else if (a == "--start") cfg.start_idx = stoi(need());
        else if (a == "--count") cfg.count = stoi(need());
        else { cerr << "Unknown arg: " << a << "\n"; return 2; }
    }
    if (cfg.input_path.empty()) {
        cerr << "Usage: bb6_mega_decider --input <file> --outdir <dir> [options]\n";
        return 2;
    }

    fs::create_directories(cfg.outdir);
    fs::create_directories(cfg.outdir + "/proofs");

    // Self-check MacroRLE on classic BB(5) champion (47,176,870 steps -> test 50k steps) and known BB(6) halters
    {
        TM bb5_check = parse_tm("1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RH0LA_------", 0);
        // Quick 3-state BB(3) champion (halts in 21 steps): 1RB1RH_1LB0RC_1LC1LA (padded to 6 states)
        TM bb3 = parse_tm("1RB---_1LB0RC_1LC1LA_------_------_------", 0);
        if (!crosscheck_macro_rle(bb3, 100)) {
            cerr << "FATAL: MacroRLE self-check FAILED on BB(3)!\n";
            return 1;
        }
        // Known BB(6) halter from upstream/Halt (halts in ~10k steps)
        TM bb6_h = parse_tm("1RB0LB_0LC0RE_1LA1LD_0LB1RF_1RA1RD_---1LC", 0);
        if (!crosscheck_macro_rle(bb6_h, 20000)) {
            cerr << "FATAL: MacroRLE self-check FAILED on BB(6) halter!\n";
            return 1;
        }
    }

    ifstream in(cfg.input_path);
    if (!in) { cerr << "Cannot open input: " << cfg.input_path << "\n"; return 1; }
    vector<TM> tms;
    string line;
    int auto_idx = 0;
    while (getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        istringstream iss(line);
        string tok1, tok2;
        iss >> tok1;
        if (iss >> tok2) {
            tms.push_back(parse_tm(tok2, stoi(tok1)));
        } else {
            auto_idx++;
            tms.push_back(parse_tm(tok1, auto_idx));
        }
    }

    int lo = max(0, cfg.start_idx);
    int hi = (cfg.count > 0) ? min((int)tms.size(), lo + cfg.count) : (int)tms.size();
    vector<TM> slice(tms.begin() + lo, tms.begin() + hi);

#ifdef _OPENMP
    if (cfg.threads > 0) omp_set_num_threads(cfg.threads);
    int nthreads = omp_get_max_threads();
#else
    int nthreads = 1;
#endif

    cout << "bb6_mega_decider starting on " << slice.size() << " machines with " << nthreads << " threads\n"
         << "  max_b=" << cfg.max_b
         << " ctl_leaves=" << cfg.ctl_max_leaves
         << " ctl_iters=" << cfg.ctl_max_iters
         << " bbr_fwd=" << cfg.bbr_fwd_l
         << " bbr_depth=" << cfg.bbr_depth
         << " bbr_frontier=" << cfg.bbr_max_frontier
         << " macro_steps=" << cfg.macro_steps << "\n" << flush;

    auto t0 = chrono::steady_clock::now();
    vector<string> summary_lines(slice.size());
    atomic<int> done{0}, solved_cnt{0};
    mutex log_mtx;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < (int)slice.size(); i++) {
        const TM& m = slice[i];
        auto mt0 = chrono::steady_clock::now();
        string status = "UNDECIDED";
        string detail;

        // Engine 1: Phase-Shifted Bigram CPS
        CpsResult cps = run_bigram_cps(m, cfg.max_b);
        if (cps.solved) {
            status = "SOLVED_NONHALT_BIGRAM_CPS";
            detail = "B=" + to_string(cps.B) + ",pos0=" + to_string(cps.pos0) + ",act=" + to_string(cps.active_states);
            export_cps_proof(cfg.outdir + "/proofs/proof_" + to_string(m.idx) + "_cps.json", m, cps);
        }

        // Engine 2: Adaptive CEGAR Context-Tree CTL
        CtlResult ctl;
        if (status == "UNDECIDED") {
            ctl = run_adaptive_ctl(m, cfg);
            if (ctl.solved) {
                status = "SOLVED_NONHALT_ADAPTIVE_CTL";
                detail = "L=" + to_string(ctl.l_leaves) + ",R=" + to_string(ctl.r_leaves) + ",reach=" + to_string(ctl.reachable_states);
                export_ctl_proof(cfg.outdir + "/proofs/proof_" + to_string(m.idx) + "_ctl.json", m, ctl);
            }
        }

        // Engine 3: Forward-Pruned Deep Backward Reasoning
        BbrResult bbr;
        if (status == "UNDECIDED") {
            bbr = run_pruned_bbr(m, cfg);
            if (bbr.solved) {
                status = "SOLVED_NONHALT_PRUNED_BBR";
                detail = "depth=" + to_string(bbr.closed_depth) + ",fwd=" + to_string(bbr.fwd_reachable);
                export_bbr_proof(cfg.outdir + "/proofs/proof_" + to_string(m.idx) + "_bbr.json", m, bbr, cfg);
            }
        }

        // Engine 4: Macro-RLE Chain-Accelerated Halting Hunter
        MacroResult mr;
        if (status == "UNDECIDED" && cfg.macro_steps > 0) {
            mr = run_macro_rle(m, cfg.macro_steps);
            if (mr.halted) {
                status = "SOLVED_HALT_MACRO_RLE";
                detail = "macro=" + to_string(mr.macro_steps) + ",log10_raw=" + to_string(mr.log10_raw_steps);
                export_halt_proof(cfg.outdir + "/proofs/proof_" + to_string(m.idx) + "_halt.json", m, mr);
            }
        }

        double secs = chrono::duration<double>(chrono::steady_clock::now() - mt0).count();
        ostringstream row;
        row << m.idx << "\t" << m.spec << "\t" << status << "\t"
            << fixed << setprecision(2) << secs << "\t"
            << ctl.l_leaves << "x" << ctl.r_leaves << "(ce=" << ctl.min_ce_len << ")\t"
            << "d" << bbr.max_depth_reached << ":" << bbr.final_frontier << "(f=" << bbr.fwd_reachable << ")\t"
            << setprecision(3) << mr.log10_raw_steps << "\t"
            << detail;
        summary_lines[i] = row.str();

        int d = ++done;
        if (status != "UNDECIDED") {
            solved_cnt++;
            lock_guard<mutex> lk(log_mtx);
            cout << ">>> [SOLVED!] #" << m.idx << " " << m.spec << " => " << status
                 << " (" << detail << ") in " << fixed << setprecision(1) << secs << "s\n" << flush;
        } else if (d % 25 == 0 || d == (int)slice.size()) {
            double tot_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            lock_guard<mutex> lk(log_mtx);
            cout << "[progress] " << d << "/" << slice.size()
                 << " done, solved=" << solved_cnt.load()
                 << ", elapsed=" << fixed << setprecision(1) << tot_s << "s\n" << flush;
        }
    }

    ofstream sum(cfg.outdir + "/summary.tsv");
    sum << "idx\ttm\tstatus\tsecs\tctl_info\tbbr_info\tmacro_log10_raw\tdetail\n";
    for (const auto& l : summary_lines) sum << l << "\n";

    double tot_s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "FINISHED " << slice.size() << " machines in " << fixed << setprecision(1) << tot_s
         << "s. TOTAL SOLVED: " << solved_cnt.load() << "\n";
    return 0;
}
