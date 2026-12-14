// enumpds_fast.cpp
// Bit-parallel Bouajjani-Esparza-Maler Pushdown post* (Exact Stack x n-state DFA)
// for UW Hyak (Klone).
//
// Mathematical Guarantee (100% Sound):
//   Fixes an n-state deterministic finite automaton `d : Fin n -> Fin 2 -> Fin n`
//   (with d[0][0] = 0 for the infinite blank tail) abstracting one half-tape, while
//   keeping the OTHER half-tape 100% EXACT as a pushdown stack.
//   Computes the exact regular set post*(initial_config) via P-automaton saturation.
//   If NO halting control state (s, h, r) with nx[s][h] == -1 is ever reached, then
//   the Turing machine UNCONDITIONALLY NEVER HALTS (IsNotHalt), and the saturated
//   P-automaton + DFA `d` gives a finite Two-DFA / Regular CTL proof directly
//   verifiable in Lean 4!
//
// Build on Klone compute node (NEVER login node):
//   module load gcc/15.2.0
//   g++ -O3 -march=native -std=c++20 -fopenmp enumpds_fast.cpp -o enumpds_fast
//
// Usage:
//   ./enumpds_fast --input BB6_unsolved_511.txt --outdir ./out \
//       --min-n 6 --max-n 6 [--threads 48] [--start 0] [--count 0] \
//       [--dfa-shard 0 --dfa-nshards 1]

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
namespace fs = std::filesystem;

struct TM {
    int idx = 0;
    string spec;
    int wr[6][2], mvR[6][2], nx[6][2];
};

static TM parse_tm(const string& s, int idx) {
    TM m;
    m.idx = idx;
    m.spec = s;
    for (int i = 0; i < 6; i++) {
        for (int b = 0; b < 2; b++) {
            string t = s.substr(7 * i + 3 * b, 3);
            if (t[2] == '-') {
                m.nx[i][b] = -1; m.wr[i][b] = 0; m.mvR[i][b] = 0;
            } else {
                m.wr[i][b] = t[0] - '0';
                m.mvR[i][b] = (t[1] == 'R') ? 1 : 0;
                m.nx[i][b] = t[2] - 'A';
            }
        }
    }
    return m;
}

static constexpr int MAXN = 8;
// S = 12*n + 1 + 24*n = 36*n + 1. For n=7: S=253 (nw=4); for n=8: S=289 (nw=5).
static constexpr int MAXS = 320;
static constexpr int WORDS = 5;

struct BitSet {
    uint64_t w[WORDS];
    inline void clear(int nw) {
        for (int i = 0; i < nw; i++) w[i] = 0;
    }
    inline bool test(int bit) const {
        return (w[bit >> 6] >> (bit & 63)) & 1ULL;
    }
    inline bool set(int bit) {
        uint64_t mask = 1ULL << (bit & 63);
        uint64_t& word = w[bit >> 6];
        if (word & mask) return false;
        word |= mask;
        return true;
    }
};

struct FastPdsSolver {
    BitSet tr[MAXS][3];      // tr[p][g] = set of q with p --g--> q
    BitSet eps_in[MAXS];     // eps_in[q] = set of p0 with p0 --eps--> q
    BitSet eps_out[MAXS];    // eps_out[p] = set of q with p --eps--> q
    uint32_t wl[MAXS * 4 * MAXS]; // packed (p << 11) | (g << 9) | q
    int wln = 0;

    // Reverse lookup for DFA: inv[r] = list of (r2, b) with d[r2][b] == r
    int inv_cnt[MAXN];
    uint8_t inv_r2[MAXN][2 * MAXN];
    uint8_t inv_b[MAXN][2 * MAXN];

    // Returns true if HALT IS UNREACHABLE (PROVED NON-HALT!)
    bool check(const TM& m, int n, int mirror, const uint8_t d[MAXN][2]) {
        const int NC = 12 * n;
        const int FIN = NC;
        const int MID0 = NC + 1;
        const int S = MID0 + 2 * NC;
        const int nw = (S + 63) >> 6;

        // Build reverse DFA map (once per check, tiny n <= 7)
        for (int r = 0; r < n; r++) inv_cnt[r] = 0;
        for (int r2 = 0; r2 < n; r2++) {
            for (int b = 0; b < 2; b++) {
                int r = d[r2][b];
                int k = inv_cnt[r]++;
                inv_r2[r][k] = (uint8_t)r2;
                inv_b[r][k] = (uint8_t)b;
            }
        }

        for (int i = 0; i < S; i++) {
            tr[i][0].clear(nw);
            tr[i][1].clear(nw);
            tr[i][2].clear(nw);
            eps_in[i].clear(nw);
            eps_out[i].clear(nw);
        }
        wln = 0;

        auto add_sym = [&](int p, int g, int q) {
            if (tr[p][g].set(q)) {
                wl[wln++] = ((uint32_t)p << 11) | ((uint32_t)g << 9) | (uint32_t)q;
            }
        };
        auto add_eps = [&](int p, int q) {
            if (eps_out[p].set(q)) {
                eps_in[q].set(p);
                wl[wln++] = ((uint32_t)p << 11) | (3u << 9) | (uint32_t)q;
            }
        };
        auto ctrl = [&](int s, int h, int r) { return (s * 2 + h) * n + r; };
        auto mid = [&](int p, int g) { return MID0 + p * 2 + g; };

        add_sym(ctrl(0, 0, 0), 2, FIN);

        while (wln > 0) {
            uint32_t item = wl[--wln];
            int p = (int)(item >> 11);
            int g = (int)((item >> 9) & 3u);
            int q = (int)(item & 511u);

            if (g == 3) {
                // p --eps--> q: propagate all q --g2--> q2 to p --g2--> q2 via bitmasks!
                for (int g2 = 0; g2 < 3; g2++) {
                    for (int wi = 0; wi < nw; wi++) {
                        uint64_t diff = tr[q][g2].w[wi] & ~tr[p][g2].w[wi];
                        while (diff) {
                            int bit = __builtin_ctzll(diff);
                            diff &= diff - 1;
                            int q2 = (wi << 6) + bit;
                            tr[p][g2].w[wi] |= (1ULL << bit);
                            wl[wln++] = ((uint32_t)p << 11) | ((uint32_t)g2 << 9) | (uint32_t)q2;
                        }
                    }
                }
                continue;
            }

            // Propagate across incoming epsilon edges p0 --eps--> p via bitmasks!
            for (int wi = 0; wi < nw; wi++) {
                uint64_t mask = eps_in[p].w[wi];
                while (mask) {
                    int bit = __builtin_ctzll(mask);
                    mask &= mask - 1;
                    int p0 = (wi << 6) + bit;
                    add_sym(p0, g, q);
                }
            }

            if (p >= NC) continue;
            int s = p / (2 * n);
            int rem = p - s * (2 * n);
            int h = rem >= n ? 1 : 0;
            int r = rem - h * n;

            if (m.nx[s][h] < 0) return false; // Halt reached!
            int w = m.wr[s][h];
            int ns = m.nx[s][h];
            int right = mirror ? !m.mvR[s][h] : m.mvR[s][h];

            if (right) {
                int cnt = inv_cnt[r];
                for (int k = 0; k < cnt; k++) {
                    int p2 = ctrl(ns, inv_b[r][k], inv_r2[r][k]);
                    int md = mid(p2, w);
                    add_sym(p2, w, md);
                    add_sym(md, g, q);
                }
            } else {
                int r2 = d[r][w];
                if (g == 2) add_sym(ctrl(ns, 0, r2), 2, q);
                else add_eps(ctrl(ns, g, r2), q);
            }
        }
        return true; // HALT UNREACHABLE -> PROVED NON-HALT!!
    }
};

struct DfaCode {
    uint8_t d[MAXN][2];
};

static void gen_dfas_rec(int n, int pos, int k, uint8_t d[MAXN][2],
                         int shard, int nshards, uint64_t& leaf_idx,
                         vector<DfaCode>& out) {
    if (pos == 2 * n) {
        if (k < n) return;
        uint64_t id = leaf_idx++;
        if (nshards > 1 && (int)(id % (uint64_t)nshards) != shard) return;
        DfaCode c{};
        memcpy(c.d, d, sizeof(c.d));
        out.push_back(c);
        return;
    }
    int i = pos >> 1, a = pos & 1;
    if (i >= k) return;
    if (pos == 0) {
        d[0][0] = 0;
        gen_dfas_rec(n, 1, k, d, shard, nshards, leaf_idx, out);
        return;
    }
    for (int t = 0; t <= k && t < n; t++) {
        d[i][a] = (uint8_t)t;
        gen_dfas_rec(n, pos + 1, (t == k) ? k + 1 : k, d, shard, nshards, leaf_idx, out);
    }
}

static void export_pds_proof(const string& path, const TM& m, int n, int mir, const uint8_t d[MAXN][2]) {
    ofstream f(path);
    f << "{\n";
    f << "  \"status\": \"SOLVED_NONHALT_PUSHDOWN_DFA\",\n";
    f << "  \"idx\": " << m.idx << ",\n";
    f << "  \"tm\": \"" << m.spec << "\",\n";
    f << "  \"n\": " << n << ",\n";
    f << "  \"mirror\": " << mir << ",\n";
    f << "  \"dfa\": [";
    for (int i = 0; i < n; i++) {
        if (i) f << ", ";
        f << "[" << (int)d[i][0] << ", " << (int)d[i][1] << "]";
    }
    f << "]\n}\n";
}

int main(int argc, char** argv) {
    string input_path, outdir = "./out_pds";
    int min_n = 6, max_n = 6, threads = 0, start_idx = 0, count = 0;
    int dfa_shard = 0, dfa_nshards = 1;

    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        auto need = [&]() { if (i + 1 >= argc) { cerr << "Missing arg for " << a << "\n"; exit(2); } return string(argv[++i]); };
        if (a == "--input") input_path = need();
        else if (a == "--outdir") outdir = need();
        else if (a == "--min-n") min_n = stoi(need());
        else if (a == "--max-n") max_n = stoi(need());
        else if (a == "--threads") threads = stoi(need());
        else if (a == "--start") start_idx = stoi(need());
        else if (a == "--count") count = stoi(need());
        else if (a == "--dfa-shard") dfa_shard = stoi(need());
        else if (a == "--dfa-nshards") dfa_nshards = stoi(need());
        else { cerr << "Unknown arg: " << a << "\n"; return 2; }
    }
    if (input_path.empty() || max_n > MAXN || min_n < 1) {
        cerr << "Usage: enumpds_fast --input <file> --outdir <dir> --min-n 1..8 --max-n 1..8\n";
        return 2;
    }

    fs::create_directories(outdir);
    fs::create_directories(outdir + "/proofs");

    ifstream in(input_path);
    if (!in) { cerr << "Cannot open input: " << input_path << "\n"; return 1; }
    vector<TM> all_tms;
    string line;
    int auto_idx = 0;
    while (getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        istringstream iss(line);
        string tok1, tok2;
        iss >> tok1;
        if (iss >> tok2) all_tms.push_back(parse_tm(tok2, stoi(tok1)));
        else all_tms.push_back(parse_tm(tok1, ++auto_idx));
    }

    int lo = max(0, start_idx);
    int hi = (count > 0) ? min((int)all_tms.size(), lo + count) : (int)all_tms.size();
    vector<TM> tms(all_tms.begin() + lo, all_tms.begin() + hi);

#ifdef _OPENMP
    if (threads > 0) omp_set_num_threads(threads);
    int nthreads = omp_get_max_threads();
#else
    int nthreads = 1;
#endif

    vector<vector<DfaCode>> dfas_by_n(max_n + 1);
    for (int n = min_n; n <= max_n; n++) {
        uint8_t d[MAXN][2] = {};
        uint64_t leaf_idx = 0;
        gen_dfas_rec(n, 0, 1, d, dfa_shard, dfa_nshards, leaf_idx, dfas_by_n[n]);
        cout << "n=" << n << " total_canonical=" << leaf_idx
             << " shard(" << dfa_shard << "/" << dfa_nshards << ")=" << dfas_by_n[n].size() << "\n" << flush;
    }

    cout << "enumpds_fast starting on " << tms.size() << " machines with " << nthreads << " threads\n" << flush;
    auto t0 = chrono::steady_clock::now();

    vector<string> summary(tms.size());
    atomic<int> done{0}, solved{0};
    mutex mtx;

    #pragma omp parallel
    {
        FastPdsSolver solver;
        #pragma omp for schedule(dynamic, 1)
        for (int ti = 0; ti < (int)tms.size(); ti++) {
            const TM& m = tms[ti];
            auto mt0 = chrono::steady_clock::now();
            bool ok = false;
            int found_n = 0, found_mir = 0;
            uint8_t found_d[MAXN][2] = {};

            for (int n = min_n; n <= max_n && !ok; n++) {
                const auto& dfas = dfas_by_n[n];
                for (int mir = 0; mir < 2 && !ok; mir++) {
                    for (const auto& dc : dfas) {
                        if (solver.check(m, n, mir, dc.d)) {
                            ok = true;
                            found_n = n;
                            found_mir = mir;
                            memcpy(found_d, dc.d, sizeof(found_d));
                            break;
                        }
                    }
                }
            }

            double secs = chrono::duration<double>(chrono::steady_clock::now() - mt0).count();
            ostringstream row;
            if (ok) {
                solved++;
                export_pds_proof(outdir + "/proofs/proof_" + to_string(m.idx) + "_pds.json",
                                 m, found_n, found_mir, found_d);
                row << m.idx << "\t" << m.spec << "\tSOLVED_NONHALT_PDS\t" << fixed << setprecision(2) << secs
                    << "\tn=" << found_n << ",mir=" << found_mir;
                lock_guard<mutex> lk(mtx);
                cout << ">>> [PROVED NON-HALT!] #" << m.idx << " " << m.spec
                     << " (n=" << found_n << ", mir=" << found_mir << ") in " << fixed << setprecision(1) << secs << "s\n" << flush;
            } else {
                row << m.idx << "\t" << m.spec << "\tUNDECIDED\t" << fixed << setprecision(2) << secs << "\t-";
            }
            summary[ti] = row.str();

            int dd = ++done;
            if (dd % 10 == 0 || dd == (int)tms.size()) {
                double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                lock_guard<mutex> lk(mtx);
                cout << "[pds] " << dd << "/" << tms.size() << " done, solved=" << solved.load()
                     << ", elapsed=" << fixed << setprecision(1) << tot << "s\n" << flush;
            }
        }
    }

    ofstream sum(outdir + "/summary_pds.tsv");
    sum << "idx\ttm\tstatus\tsecs\tdetail\n";
    for (const auto& s : summary) sum << s << "\n";
    double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "FINISHED " << tms.size() << " machines in " << fixed << setprecision(1) << tot
         << "s. TOTAL PROVED NON-HALT: " << solved.load() << "\n";
    return 0;
}
