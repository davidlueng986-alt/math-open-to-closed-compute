#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static inline bool is_pow2(int x) {
    return x >= 4 && (x & (x - 1)) == 0;
}

struct FactorGraph {
    int m;
    int k;
    vector<int> match;
    vector<int> color;
};

bool verify_simple_cycle(const FactorGraph& G, const vector<int>& cyc) {
    int L = (int)cyc.size();
    if (!is_pow2(L)) return false;
    vector<uint8_t> seen(G.m * G.k, 0);
    for (int i = 0; i < L; ++i) {
        int u = cyc[i];
        int v = cyc[(i + 1) % L];
        if (u < 0 || u >= G.m * G.k || seen[u]) return false;
        seen[u] = 1;
        int cu = u / G.k, pu = u % G.k;
        int cv = v / G.k, pv = v % G.k;
        bool adj = (G.match[u] == v) ||
                   (cu == cv && ((pu + 1) % G.k == pv || (pv + 1) % G.k == pu));
        if (!adj) return false;
    }
    return true;
}

bool check_girth(const FactorGraph& G, int min_girth, bool cycle_transitive) {
    int n = G.m * G.k;
    int k = G.k;
    int limit_s = cycle_transitive ? k : n;
    int max_d = (min_girth - 1) / 2;
    vector<int> dist(n), par(n), q(n);
    for (int s = 0; s < limit_s; ++s) {
        fill(dist.begin(), dist.end(), -1);
        int qh = 0, qt = 0;
        dist[s] = 0; par[s] = -1;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            if (dist[u] > max_d) break;
            int cu = u / k, pu = u % k;
            int nbrs[3] = {
                cu * k + (pu + 1) % k,
                cu * k + (pu + k - 1) % k,
                G.match[u]
            };
            for (int v : nbrs) {
                if (v == par[u]) continue;
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[qt++] = v;
                } else {
                    int cyc_len = dist[u] + dist[v] + 1;
                    if (cyc_len < min_girth) return false;
                }
            }
        }
    }
    return true;
}

bool gen_factor_graph(int m, int k, bool bip, int min_girth, uint64_t seed, FactorGraph& G) {
    mt19937_64 rng(seed);
    G.m = m;
    G.k = k;
    int n = m * k;
    G.match.assign(n, -1);
    G.color.assign(n, 0);
    if (bip) {
        for (int c = 0; c < m; ++c)
            for (int p = 0; p < k; ++p)
                G.color[c * k + p] = p & 1;
    }

    if (min_girth >= 10) {
        int half = k / 2;
        for (int attempt = 0; attempt < 400; ++attempt) {
            vector<int> odd_ports(half);
            for (int j = 0; j < half; ++j) odd_ports[j] = 2 * j + 1;
            shuffle(odd_ports.begin(), odd_ports.end(), rng);
            vector<int> shift(half);
            for (int j = 0; j < half; ++j) {
                shift[j] = 1 + (int)(rng() % (m - 1));
            }
            for (int c = 0; c < m; ++c) {
                for (int j = 0; j < half; ++j) {
                    int u = c * k + 2 * j;
                    int c2 = (c + shift[j]) % m;
                    int v = c2 * k + odd_ports[j];
                    G.match[u] = v;
                    G.match[v] = u;
                }
            }
            if (check_girth(G, min_girth, true)) return true;
        }
        return false;
    }

    for (int attempt = 0; attempt < 200; ++attempt) {
        fill(G.match.begin(), G.match.end(), -1);
        bool ok = true;
        if (bip) {
            vector<int> A, B;
            A.reserve(n / 2);
            B.reserve(n / 2);
            for (int u = 0; u < n; ++u) {
                if (G.color[u] == 0) A.push_back(u);
                else B.push_back(u);
            }
            shuffle(B.begin(), B.end(), rng);
            for (size_t i = 0; i < A.size(); ++i) {
                int u = A[i], v = B[i];
                if (u / k == v / k) { ok = false; break; }
                G.match[u] = v;
                G.match[v] = u;
            }
        } else {
            vector<int> verts(n);
            iota(verts.begin(), verts.end(), 0);
            shuffle(verts.begin(), verts.end(), rng);
            for (int i = 0; i < n; i += 2) {
                int u = verts[i], v = verts[i + 1];
                if (u / k == v / k) { ok = false; break; }
                G.match[u] = v;
                G.match[v] = u;
            }
        }
        if (ok && (min_girth <= 4 || check_girth(G, min_girth, false))) return true;
    }
    return false;
}

bool extract_dyadic_lift(const FactorGraph& G,
                         const vector<int>& cyc,
                         const vector<int>& pin,
                         const vector<int>& qout,
                         vector<int>& witness) {
    int r = (int)cyc.size();
    int k = G.k;
    vector<int> d1(r), d2(r);
    for (int t = 0; t < r; ++t) {
        int cw = (qout[t] - pin[t] + k) % k;
        d1[t] = cw;
        d2[t] = k - cw;
    }
    int max_sum = r * k;
    vector<vector<uint8_t>> dp(r + 1, vector<uint8_t>(max_sum + 1, 0));
    dp[0][0] = 1;
    for (int t = 0; t < r; ++t) {
        int a = d1[t] + 1, b = d2[t] + 1;
        for (int s = 0; s <= max_sum; ++s) {
            if (!dp[t][s]) continue;
            if (s + a <= max_sum) dp[t + 1][s + a] = 1;
            if (s + b <= max_sum) dp[t + 1][s + b] = 1;
        }
    }
    int target = -1;
    for (int L = 4; L <= max_sum; L <<= 1) {
        if (dp[r][L]) { target = L; break; }
    }
    if (target == -1) return false;

    vector<int> use_cw(r, 0);
    int cur = target;
    for (int t = r - 1; t >= 0; --t) {
        int a = d1[t] + 1, b = d2[t] + 1;
        if (cur >= a && dp[t][cur - a]) {
            use_cw[t] = 1;
            cur -= a;
        } else {
            use_cw[t] = 0;
            cur -= b;
        }
    }
    witness.clear();
    for (int t = 0; t < r; ++t) {
        int c = cyc[t];
        int p = pin[t];
        int step = use_cw[t] ? 1 : (k - 1);
        int len = use_cw[t] ? d1[t] : d2[t];
        for (int j = 0; j <= len; ++j) {
            witness.push_back(c * k + (p + j * step) % k);
        }
    }
    return verify_simple_cycle(G, witness);
}

bool run_scheduled_first_return(const FactorGraph& G, const vector<int>& sched, int& out_r, int& out_L) {
    int k = G.k;
    int m = G.m;
    int p_len = (int)sched.size();

    vector<int> visited_at(m, -1);
    vector<int> cyc_seq, pin_seq, qout_seq;

    int c0 = 0, q0 = 0;
    visited_at[c0] = 0;
    cyc_seq.push_back(c0);
    pin_seq.push_back(-1);
    qout_seq.push_back(q0);

    int nxt = G.match[c0 * k + q0];
    int cur_c = nxt / k, cur_p = nxt % k;

    for (int step = 1; step <= m + 2; ++step) {
        if (visited_at[cur_c] != -1) {
            int i = visited_at[cur_c];
            int r = step - i;
            vector<int> sub_c(cyc_seq.begin() + i, cyc_seq.end());
            vector<int> sub_p(pin_seq.begin() + i, pin_seq.end());
            vector<int> sub_q(qout_seq.begin() + i, qout_seq.end());
            sub_p[0] = cur_p;
            vector<int> witness;
            if (extract_dyadic_lift(G, sub_c, sub_p, sub_q, witness)) {
                out_r = r;
                out_L = (int)witness.size();
                return true;
            }
            return false;
        }
        visited_at[cur_c] = step;
        cyc_seq.push_back(cur_c);
        pin_seq.push_back(cur_p);

        int o = sched[(step - 1) % p_len];
        int q_plus = (cur_p + o) % k;
        int q_minus = (cur_p - o + k) % k;

        int n_plus = G.match[cur_c * k + q_plus];
        int n_minus = G.match[cur_c * k + q_minus];
        int c_plus = n_plus / k, p_plus = n_plus % k;
        int c_minus = n_minus / k, p_minus = n_minus % k;

        auto test_exit = [&](int q_cand, int n_cand, int& r_hit, int& L_hit) -> int {
            int nc = n_cand / k, np = n_cand % k;
            if (visited_at[nc] == -1) return 0;
            int i = visited_at[nc];
            vector<int> sub_c(cyc_seq.begin() + i, cyc_seq.end());
            vector<int> sub_p(pin_seq.begin() + i, pin_seq.end());
            vector<int> sub_q(qout_seq.begin() + i, qout_seq.end());
            sub_q.push_back(q_cand);
            sub_p[0] = np;
            vector<int> witness;
            if (extract_dyadic_lift(G, sub_c, sub_p, sub_q, witness)) {
                r_hit = (step + 1) - i;
                L_hit = (int)witness.size();
                return 1;
            }
            return -1;
        };

        int rp = 0, Lp = 0, rm = 0, Lm = 0;
        int sp = test_exit(q_plus, n_plus, rp, Lp);
        if (sp == 1) { out_r = rp; out_L = Lp; return true; }
        int sm = test_exit(q_minus, n_minus, rm, Lm);
        if (sm == 1) { out_r = rm; out_L = Lm; return true; }

        int chosen_q = q_plus, chosen_n = n_plus;
        if (sp == 0) {
            chosen_q = q_plus; chosen_n = n_plus;
        } else if (sm == 0) {
            chosen_q = q_minus; chosen_n = n_minus;
        } else {
            if (k == 5 && step >= 4) {
                int i2 = step - 2, i4 = step - 4;
                if ((c_plus == cyc_seq[i2] && c_minus == cyc_seq[i4]) ||
                    (c_plus == cyc_seq[i4] && c_minus == cyc_seq[i2])) {
                    int q_to_i2 = (c_plus == cyc_seq[i2]) ? q_plus : q_minus;
                    int p_at_i2 = (c_plus == cyc_seq[i2]) ? p_plus : p_minus;
                    int q_to_i4 = (c_plus == cyc_seq[i4]) ? q_plus : q_minus;
                    int p_at_i4 = (c_plus == cyc_seq[i4]) ? p_plus : p_minus;
                    vector<int> c4_c = {cyc_seq[i4], cyc_seq[i4 + 1], cyc_seq[i2], cur_c};
                    vector<int> c4_p = {p_at_i4, pin_seq[i4 + 1], pin_seq[i2], q_to_i2};
                    vector<int> c4_q = {qout_seq[i4], qout_seq[i4 + 1], p_at_i2, q_to_i4};
                    vector<int> witness;
                    if (extract_dyadic_lift(G, c4_c, c4_p, c4_q, witness)) {
                        out_r = 4;
                        out_L = (int)witness.size();
                        return true;
                    }
                }
            }
            if (c_plus == c_minus) {
                vector<int> c2_c = {cur_c, c_plus};
                vector<int> c2_p = {q_plus, p_minus};
                vector<int> c2_q = {q_minus, p_plus};
                vector<int> witness;
                if (extract_dyadic_lift(G, c2_c, c2_p, c2_q, witness)) {
                    out_r = 2;
                    out_L = (int)witness.size();
                    return true;
                }
            }
            return false;
        }
        qout_seq.push_back(chosen_q);
        cur_c = chosen_n / k;
        cur_p = chosen_n % k;
    }
    return false;
}

struct CubicGraph {
    int n;
    int adj[64][3];
    uint64_t mask[64];
};

static inline void rebuild_masks(CubicGraph& g) {
    for (int i = 0; i < g.n; ++i) {
        g.mask[i] = (1ULL << g.adj[i][0]) | (1ULL << g.adj[i][1]) | (1ULL << g.adj[i][2]);
    }
}

int count_cycles_len_cap(const CubicGraph& g, int L, int cap) {
    int count = 0;
    if (L <= 16) {
        for (int s = 0; s < g.n && count < cap; ++s) {
            uint64_t allowed = ~((1ULL << s) - 1);
            struct Frame { int u; int depth; uint64_t vis; };
            vector<Frame> st;
            st.reserve(32);
            for (int j = 0; j < 3; ++j) {
                int v = g.adj[s][j];
                if (v > s) st.push_back({v, 1, (1ULL << s) | (1ULL << v)});
            }
            while (!st.empty() && count < cap) {
                auto [u, d, vis] = st.back();
                st.pop_back();
                if (d == L - 1) {
                    if (g.mask[u] & (1ULL << s)) count++;
                    continue;
                }
                uint64_t nexts = g.mask[u] & allowed & ~vis;
                while (nexts) {
                    int v = __builtin_ctzll(nexts);
                    nexts &= nexts - 1;
                    st.push_back({v, d + 1, vis | (1ULL << v)});
                }
            }
        }
        return count / 2;
    }
    for (int s = 0; s < g.n && count < cap; ++s) {
        uint64_t allowed = ~((1ULL << s) - 1);
        struct Frame { int u; int depth; uint64_t vis; };
        vector<Frame> st;
        st.reserve(64);
        for (int j = 0; j < 3; ++j) {
            int v = g.adj[s][j];
            if (v > s) st.push_back({v, 1, (1ULL << s) | (1ULL << v)});
        }
        int steps = 0;
        while (!st.empty() && count < cap && steps < 200000) {
            steps++;
            auto [u, d, vis] = st.back();
            st.pop_back();
            if (d == L - 1) {
                if (g.mask[u] & (1ULL << s)) { count++; break; }
                continue;
            }
            uint64_t nexts = g.mask[u] & allowed & ~vis;
            while (nexts) {
                int v = __builtin_ctzll(nexts);
                nexts &= nexts - 1;
                st.push_back({v, d + 1, vis | (1ULL << v)});
            }
        }
    }
    return count;
}

CubicGraph random_cubic(int n, mt19937_64& rng) {
    CubicGraph g;
    g.n = n;
    vector<int> stubs(3 * n);
    for (int i = 0; i < n; ++i) {
        stubs[3 * i] = i; stubs[3 * i + 1] = i; stubs[3 * i + 2] = i;
    }
    while (true) {
        shuffle(stubs.begin(), stubs.end(), rng);
        int deg[64] = {0};
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v) { ok = false; break; }
            for (int j = 0; j < deg[u]; ++j)
                if (g.adj[u][j] == v) { ok = false; break; }
            if (!ok) break;
            g.adj[u][deg[u]++] = v;
            g.adj[v][deg[v]++] = u;
        }
        if (ok) { rebuild_masks(g); return g; }
    }
}

bool try_2switch(CubicGraph& g, mt19937_64& rng, int& u1, int& v1, int& u2, int& v2, int& i1, int& j1, int& i2, int& j2) {
    u1 = rng() % g.n;
    i1 = rng() % 3;
    v1 = g.adj[u1][i1];
    u2 = rng() % g.n;
    i2 = rng() % 3;
    v2 = g.adj[u2][i2];
    if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) return false;
    if ((g.mask[u1] & (1ULL << u2)) || (g.mask[v1] & (1ULL << v2))) return false;
    j1 = 0; while (g.adj[v1][j1] != u1) j1++;
    j2 = 0; while (g.adj[v2][j2] != u2) j2++;
    g.adj[u1][i1] = u2;
    g.adj[u2][i2] = u1;
    g.adj[v1][j1] = v2;
    g.adj[v2][j2] = v1;
    rebuild_masks(g);
    return true;
}

void undo_2switch(CubicGraph& g, int u1, int v1, int u2, int v2, int i1, int j1, int i2, int j2) {
    g.adj[u1][i1] = v1;
    g.adj[v1][j1] = u1;
    g.adj[u2][i2] = v2;
    g.adj[v2][j2] = u2;
    rebuild_masks(g);
}

int main(int argc, char** argv) {
    bool quick = (argc > 1 && string(argv[1]) == "--quick");
    int num_trials = quick ? 20 : 250;
    int sa_iters = quick ? 400 : 12000;
    int sa_restarts = quick ? 2 : 16;

    cout << "=== ERDOS-64 WAVE 9 AGENT 4: EMPIRICAL VERIFIER & COUNTEREXAMPLE HUNTER ===\n";
    cout << "Mode: " << (quick ? "QUICK" : "FULL_CI") << "\n";

    struct Suite {
        string name;
        int k;
        bool bip;
        int min_girth;
        vector<int> sched;
        vector<int> m_values;
    };
    vector<Suite> suites = {
        {"Thm1_C5_no_girth",      5,  false, 5,  {1,1,1,2}, {8, 12, 20, 40, 80, 120}},
        {"Thm2_Bip_C6_no_girth",  6,  true,  6,  {1,2},     {6, 10, 20, 40, 80, 120}},
        {"Thm3_Bip_C10_girth10", 10,  true,  10, {1,2,3},   {41, 67, 101}},
        {"Thm4_Bip_C12_girth12", 12,  true,  12, {1,3,5},   {101, 151, 211}},
        {"Thm5_Bip_C14_girth14", 14,  true,  14, {1,4,1,6}, {251, 353}}
    };

    long long total_graphs_verified = 0;
    long long total_failures = 0;

    for (const auto& s : suites) {
        int verified = 0;
        int failed = 0;
        int max_r_seen = 0;
        int max_L_seen = 0;
        int trials_per_m = (s.min_girth >= 10) ? (quick ? 10 : 80) : num_trials;
        for (int m : s.m_values) {
            #pragma omp parallel for schedule(dynamic) reduction(+:verified,failed) reduction(max:max_r_seen,max_L_seen)
            for (int t = 0; t < trials_per_m; ++t) {
                FactorGraph G;
                uint64_t seed = 1000003ULL * s.k + 10007ULL * m + t + 1;
                if (!gen_factor_graph(m, s.k, s.bip, s.min_girth, seed, G)) continue;
                int r_hit = 0, L_hit = 0;
                bool ok = run_scheduled_first_return(G, s.sched, r_hit, L_hit);
                if (ok) {
                    verified++;
                    if (r_hit > max_r_seen) max_r_seen = r_hit;
                    if (L_hit > max_L_seen) max_L_seen = L_hit;
                } else {
                    failed++;
                }
            }
        }
        total_graphs_verified += verified;
        total_failures += failed;
        cout << "[PART1] " << setw(22) << left << s.name
             << " verified=" << verified << " failed=" << failed
             << " max_r=" << max_r_seen << " max_2^e=" << max_L_seen << "\n";
    }

    cout << "\n[PART2] Non-bipartite cubic SA hunt for {C4, C8, C16}-free (and C32-free) on n=32..62:\n";
    vector<int> orders = quick ? vector<int>{32, 40, 50, 62}
                               : vector<int>{32, 34, 36, 38, 40, 44, 48, 52, 56, 60, 62};
    int counterexamples_found = 0;
    int c4_c8_c16_free_found = 0;

    for (int n : orders) {
        int best_e = 1e9;
        int best_c4 = 999, best_c8 = 999, best_c16 = 999, best_c32 = 999;
        #pragma omp parallel for schedule(dynamic)
        for (int r = 0; r < sa_restarts; ++r) {
            mt19937_64 rng(999983ULL * n + 101ULL * r + 7);
            CubicGraph g = random_cubic(n, rng);
            int c4 = count_cycles_len_cap(g, 4, 200);
            int c8 = count_cycles_len_cap(g, 8, 200);
            int c16 = (c4 == 0 && c8 == 0) ? count_cycles_len_cap(g, 16, 200) : 200;
            int E = 1000 * c4 + 50 * c8 + 5 * c16;

            for (int it = 0; it < sa_iters; ++it) {
                int u1, v1, u2, v2, i1, j1, i2, j2;
                if (!try_2switch(g, rng, u1, v1, u2, v2, i1, j1, i2, j2)) continue;
                int nc4 = count_cycles_len_cap(g, 4, 200);
                int nc8 = (nc4 <= c4 + 1) ? count_cycles_len_cap(g, 8, 200) : 200;
                int nc16 = (nc4 == 0 && nc8 == 0) ? count_cycles_len_cap(g, 16, 200) : 200;
                int nE = 1000 * nc4 + 50 * nc8 + 5 * nc16;
                double T = 10.0 * (1.0 - (double)it / sa_iters) + 0.1;
                if (nE <= E || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((E - nE) / T)) {
                    c4 = nc4; c8 = nc8; c16 = nc16; E = nE;
                } else {
                    undo_2switch(g, u1, v1, u2, v2, i1, j1, i2, j2);
                }
                if (c4 == 0 && c8 == 0 && c16 == 0) {
                    int nc32 = count_cycles_len_cap(g, 32, 1);
                    #pragma omp critical
                    {
                        c4_c8_c16_free_found++;
                        if (nc32 == 0) counterexamples_found++;
                        if (E < best_e) {
                            best_e = E; best_c4 = 0; best_c8 = 0; best_c16 = 0; best_c32 = nc32;
                        }
                    }
                    break;
                }
            }
            #pragma omp critical
            {
                if (E < best_e) {
                    best_e = E; best_c4 = c4; best_c8 = c8; best_c16 = c16; best_c32 = -1;
                }
            }
        }
        cout << "  n=" << setw(2) << n
             << " best_E=" << setw(5) << best_e
             << " (C4=" << best_c4 << ", C8=" << best_c8 << ", C16=" << best_c16
             << ", C32=" << best_c32 << ")\n";
    }

    cout << "\nSUMMARY: part1_verified=" << total_graphs_verified
         << " part1_failures=" << total_failures
         << " part2_c4_c8_c16_free=" << c4_c8_c16_free_found
         << " part2_counterexamples=" << counterexamples_found << "\n";
    return (total_failures == 0) ? 0 : 1;
}
