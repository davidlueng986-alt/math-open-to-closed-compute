#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

// ============================================================================
// Wave 9 Agent 7 (ERDOS-64) — OpenMP C++20 Dual-Regime Audit & Frontier Siege
// 1. Exact Dual-Regime (2-Factor Necklace + Disjoint-Arc Chorded Cycle) Audit
// 2. Multi-Start OpenMP SA Siege for {C4, C8, C16, (C32)}-free cubic graphs
//    across n in [32, 76] (targeting Erdős #64 counterexamples & f(4) < 78)
// 3. Cyclic Voltage-Lift (Z_m-lift) Census on K4 (n=4m, m=8..19)
// ============================================================================

struct CubicGraph {
    int n;
    vector<array<int, 3>> adj;
    vector<pair<int, int>> edges;

    CubicGraph(int n_ = 0) : n(n_), adj(n_, {-1, -1, -1}) {}

    bool has_edge(int u, int v) const {
        return adj[u][0] == v || adj[u][1] == v || adj[u][2] == v;
    }

    void replace_nb(int u, int old_v, int new_v) {
        for (int i = 0; i < 3; ++i) {
            if (adj[u][i] == old_v) { adj[u][i] = new_v; return; }
        }
    }

    void rebuild_edges() {
        edges.clear();
        edges.reserve(3 * n / 2);
        for (int u = 0; u < n; ++u)
            for (int i = 0; i < 3; ++i)
                if (u < adj[u][i]) edges.push_back({u, adj[u][i]});
    }

    bool is_connected() const {
        vector<uint8_t> vis(n, 0);
        queue<int> q;
        q.push(0); vis[0] = 1; int cnt = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int i = 0; i < 3; ++i) {
                int v = adj[u][i];
                if (!vis[v]) { vis[v] = 1; cnt++; q.push(v); }
            }
        }
        return cnt == n;
    }

    int girth() const {
        int best = n + 1;
        vector<int> dist(n), par(n);
        queue<int> q;
        for (int s = 0; s < n; ++s) {
            fill(dist.begin(), dist.end(), -1);
            fill(par.begin(), par.end(), -1);
            dist[s] = 0; q.push(s);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                if (2 * dist[u] + 1 >= best) continue;
                for (int i = 0; i < 3; ++i) {
                    int v = adj[u][i];
                    if (dist[v] == -1) {
                        dist[v] = dist[u] + 1; par[v] = u; q.push(v);
                    } else if (par[u] != v) {
                        best = min(best, dist[u] + dist[v] + 1);
                    }
                }
            }
        }
        return best;
    }

    int count_c4() const {
        int c4 = 0;
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                int common = 0;
                for (int i = 0; i < 3; ++i) {
                    int w = adj[u][i];
                    if (adj[v][0] == w || adj[v][1] == w || adj[v][2] == w) common++;
                }
                c4 += common * (common - 1) / 2;
            }
        }
        return c4 / 2;
    }

    int count_c8() const {
        long long total = 0;
        struct P4 { int t; __uint128_t mid; };
        P4 plist[32];
        for (int s = 0; s < n; ++s) {
            int pcnt = 0;
            for (int i0 = 0; i0 < 3; ++i0) {
                int v1 = adj[s][i0];
                if (v1 <= s) continue;
                for (int i1 = 0; i1 < 3; ++i1) {
                    int v2 = adj[v1][i1];
                    if (v2 <= s || v2 == v1) continue;
                    for (int i2 = 0; i2 < 3; ++i2) {
                        int v3 = adj[v2][i2];
                        if (v3 <= s || v3 == v1 || v3 == v2) continue;
                        __uint128_t mid = ((__uint128_t)1 << v1) | ((__uint128_t)1 << v2) | ((__uint128_t)1 << v3);
                        for (int i3 = 0; i3 < 3; ++i3) {
                            int v4 = adj[v3][i3];
                            if (v4 <= s || v4 == v1 || v4 == v2 || v4 == v3) continue;
                            plist[pcnt++] = {v4, mid};
                        }
                    }
                }
            }
            for (int i = 0; i < pcnt; ++i)
                for (int j = i + 1; j < pcnt; ++j)
                    if (plist[i].t == plist[j].t && (plist[i].mid & plist[j].mid) == 0)
                        total++;
        }
        return (int)total;
    }

    int count_c16_capped(int cap = 1000) const {
        int total = 0;
        struct P8 { int t; __uint128_t mid; };
        vector<P8> plist;
        plist.reserve(400);
        for (int s = 0; s < n && total < cap; ++s) {
            plist.clear();
            auto dfs = [&](auto& self, int u, int depth, __uint128_t mask) -> void {
                if (depth == 7) {
                    for (int i = 0; i < 3; ++i) {
                        int v = adj[u][i];
                        if (v > s && !((mask >> v) & 1)) {
                            plist.push_back({v, mask});
                        }
                    }
                    return;
                }
                for (int i = 0; i < 3; ++i) {
                    int v = adj[u][i];
                    if (v > s && !((mask >> v) & 1)) {
                        self(self, v, depth + 1, mask | ((__uint128_t)1 << v));
                    }
                }
            };
            for (int i = 0; i < 3; ++i) {
                int v1 = adj[s][i];
                if (v1 > s) dfs(dfs, v1, 1, (__uint128_t)1 << v1);
            }
            sort(plist.begin(), plist.end(), [](const P8& a, const P8& b) { return a.t < b.t; });
            int m = plist.size();
            for (int i = 0; i < m && total < cap; ) {
                int j = i + 1;
                while (j < m && plist[j].t == plist[i].t) j++;
                for (int a = i; a < j && total < cap; ++a) {
                    for (int b = a + 1; b < j; ++b) {
                        if ((plist[a].mid & plist[b].mid) == 0) {
                            total++;
                            if (total >= cap) break;
                        }
                    }
                }
                i = j;
            }
        }
        return total;
    }

    bool has_cycle_dfs(int L, long long node_budget = 20000000LL) const {
        long long nodes = 0;
        bool found = false;
        vector<uint8_t> vis(n, 0);
        for (int s = 0; s < n && !found && nodes < node_budget; ++s) {
            auto dfs = [&](auto& self, int u, int depth, int first_nb) -> void {
                if (found || ++nodes >= node_budget) return;
                if (depth == L - 1) {
                    for (int i = 0; i < 3; ++i) {
                        if (adj[u][i] == s && u > first_nb) { found = true; return; }
                    }
                    return;
                }
                for (int i = 0; i < 3; ++i) {
                    int v = adj[u][i];
                    if (v > s && !vis[v]) {
                        vis[v] = 1;
                        self(self, v, depth + 1, first_nb);
                        vis[v] = 0;
                        if (found) return;
                    }
                }
            };
            vis[s] = 1;
            for (int i = 0; i < 3; ++i) {
                int v = adj[s][i];
                if (v > s) {
                    vis[v] = 1;
                    dfs(dfs, v, 1, v);
                    vis[v] = 0;
                }
            }
            vis[s] = 0;
        }
        return found;
    }
};

static inline bool is_pow2(int x) { return x >= 4 && (x & (x - 1)) == 0; }

CubicGraph random_cubic(int n, mt19937_64& rng, int min_girth = 3) {
    for (int attempt = 0; attempt < 100000; ++attempt) {
        vector<int> stubs;
        stubs.reserve(3 * n);
        for (int i = 0; i < n; ++i) for (int k = 0; k < 3; ++k) stubs.push_back(i);
        shuffle(stubs.begin(), stubs.end(), rng);
        CubicGraph g(n);
        vector<int> deg(n, 0);
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v)) { ok = false; break; }
            g.adj[u][deg[u]++] = v;
            g.adj[v][deg[v]++] = u;
        }
        if (ok && g.is_connected() && (min_girth <= 3 || g.girth() >= min_girth)) {
            g.rebuild_edges();
            return g;
        }
    }
    return CubicGraph(0);
}

bool find_perfect_matching(const CubicGraph& g, vector<int>& match, mt19937_64& rng) {
    int n = g.n;
    match.assign(n, -1);
    vector<int> order(n);
    iota(order.begin(), order.end(), 0);
    shuffle(order.begin(), order.end(), rng);
    int steps = 0;
    function<bool()> bt = [&]() -> bool {
        if (++steps > 200000) return false;
        int best = -1, best_deg = 10;
        for (int u : order) {
            if (match[u] != -1) continue;
            int cnt = 0;
            for (int i = 0; i < 3; ++i) if (match[g.adj[u][i]] == -1) cnt++;
            if (cnt == 0) return false;
            if (cnt < best_deg) { best_deg = cnt; best = u; }
        }
        if (best == -1) return true;
        array<int, 3> nbs = g.adj[best];
        shuffle(nbs.begin(), nbs.end(), rng);
        for (int v : nbs) {
            if (match[v] == -1) {
                match[best] = v; match[v] = best;
                if (bt()) return true;
                match[best] = -1; match[v] = -1;
            }
        }
        return false;
    };
    return bt();
}

struct DualRegimeResult {
    bool hit = false;
    int regime = 0;
    int pow2_len = 0;
};

DualRegimeResult check_dual_regime(const CubicGraph& g, const vector<int>& match) {
    int n = g.n;
    vector<int> cid(n, -1);
    vector<vector<int>> cycles;
    for (int i = 0; i < n; ++i) {
        if (cid[i] != -1) continue;
        vector<int> cyc;
        int cur = i, prev = -1;
        while (cid[cur] == -1) {
            cid[cur] = cycles.size();
            cyc.push_back(cur);
            int nxt = -1;
            for (int k = 0; k < 3; ++k) {
                int v = g.adj[cur][k];
                if (v != match[cur] && v != prev) { nxt = v; break; }
            }
            prev = cur; cur = nxt;
        }
        cycles.push_back(cyc);
    }
    int m = cycles.size();
    vector<int> pos_in_cyc(n, -1);
    for (int c = 0; c < m; ++c) {
        int L = cycles[c].size();
        if (is_pow2(L)) return {true, 1, L};
        for (int j = 0; j < L; ++j) pos_in_cyc[cycles[c][j]] = j;
    }

    for (int c = 0; c < m; ++c) {
        int L = cycles[c].size();
        vector<pair<int, int>> chords;
        for (int j = 0; j < L; ++j) {
            int u = cycles[c][j], v = match[u];
            if (cid[v] == c && pos_in_cyc[v] > j) {
                int p1 = j, p2 = pos_in_cyc[v];
                int span = p2 - p1;
                if (is_pow2(span + 1)) return {true, 2, span + 1};
                if (is_pow2(L - span + 1)) return {true, 2, L - span + 1};
                chords.push_back({p1, p2});
            }
        }
        sort(chords.begin(), chords.end(), [](auto& a, auto& b) { return a.second < b.second; });
        int K = chords.size();
        if (K >= 2) {
            vector<vector<uint8_t>> dp(K, vector<uint8_t>(L + 1, 0));
            for (int i = 0; i < K; ++i) {
                int d = (chords[i].second - chords[i].first) - 1;
                dp[i][0] = 1;
                if (d >= 1 && d < L) dp[i][d] = 1;
                if (i > 0) {
                    for (int s = 0; s <= L; ++s) if (dp[i - 1][s]) dp[i][s] = 1;
                }
                int prev_j = -1;
                for (int j = i - 1; j >= 0; --j) {
                    if (chords[j].second < chords[i].first) { prev_j = j; break; }
                }
                if (prev_j != -1) {
                    for (int s = 0; s + d < L; ++s)
                        if (dp[prev_j][s]) dp[i][s + d] = 1;
                }
                for (int s = 1; s < L; ++s)
                    if (dp[i][s] && is_pow2(L - s)) return {true, 2, L - s};
            }
        }
    }

    struct HEdge { int to, u, v; };
    vector<vector<HEdge>> hadj(m);
    for (int u = 0; u < n; ++u) {
        int v = match[u];
        if (u < v && cid[u] != cid[v]) {
            hadj[cid[u]].push_back({cid[v], u, v});
            hadj[cid[v]].push_back({cid[u], v, u});
        }
    }
    vector<int> vis(m, 0), cyc_nodes, in_v, out_v;
    DualRegimeResult res;

    auto check_necklace = [&]() {
        int t = cyc_nodes.size();
        int L0 = t;
        vector<int> steps;
        for (int r = 0; r < t; ++r) {
            int c = cyc_nodes[r];
            int len = cycles[c].size();
            int a = abs(pos_in_cyc[in_v[r]] - pos_in_cyc[out_v[r]]);
            a = min(a, len - a);
            int b = len - a;
            L0 += a;
            if (b - a > 0) steps.push_back(b - a);
        }
        int maxS = 0;
        for (int d : steps) maxS += d;
        vector<uint8_t> dp(maxS + 1, 0);
        dp[0] = 1;
        for (int d : steps)
            for (int s = maxS; s >= d; --s) if (dp[s - d]) dp[s] = 1;
        for (int s = 0; s <= maxS; ++s) {
            if (dp[s] && is_pow2(L0 + s)) {
                res = {true, 3, L0 + s};
                return;
            }
        }
    };

    for (int start = 0; start < m && !res.hit; ++start) {
        auto dfs = [&](auto& self, int cur, int entry_u, int depth) -> void {
            if (res.hit) return;
            for (auto& e : hadj[cur]) {
                if (e.u == entry_u) continue;
                if (e.to == start && depth >= 2) {
                    if (e.v != out_v[0]) {
                        in_v[0] = e.v;
                        out_v.push_back(e.u);
                        check_necklace();
                        out_v.pop_back();
                        if (res.hit) return;
                    }
                } else if (e.to > start && !vis[e.to] && depth < 8) {
                    vis[e.to] = 1;
                    cyc_nodes.push_back(e.to);
                    in_v.push_back(e.v);
                    out_v.push_back(e.u);
                    self(self, e.to, e.v, depth + 1);
                    out_v.pop_back();
                    in_v.pop_back();
                    cyc_nodes.pop_back();
                    vis[e.to] = 0;
                    if (res.hit) return;
                }
            }
        };
        vis[start] = 1;
        cyc_nodes.push_back(start);
        in_v.push_back(-1);
        for (auto& e : hadj[start]) {
            if (e.to > start) {
                vis[e.to] = 1;
                cyc_nodes.push_back(e.to);
                in_v.push_back(e.v);
                out_v.push_back(e.u);
                dfs(dfs, e.to, e.v, 2);
                out_v.pop_back();
                in_v.pop_back();
                cyc_nodes.pop_back();
                vis[e.to] = 0;
                if (res.hit) break;
            }
        }
        cyc_nodes.pop_back();
        in_v.pop_back();
        vis[start] = 0;
    }
    return res;
}

CubicGraph make_cyclic_lift(const vector<pair<int, int>>& base_edges, int base_n, int m, const vector<int>& volts) {
    CubicGraph g(base_n * m);
    vector<int> deg(base_n * m, 0);
    for (size_t e = 0; e < base_edges.size(); ++e) {
        int u = base_edges[e].first, v = base_edges[e].second, w = volts[e];
        for (int r = 0; r < m; ++r) {
            int U = u * m + r;
            int V = v * m + ((r + w) % m + m) % m;
            if (U == V || g.has_edge(U, V)) return CubicGraph(0);
            g.adj[U][deg[U]++] = V;
            g.adj[V][deg[V]++] = U;
        }
    }
    g.rebuild_edges();
    return g;
}

int main(int argc, char** argv) {
    int mode_scale = (argc > 1) ? atoi(argv[1]) : 1;
    auto t0 = chrono::steady_clock::now();

    cout << "============================================================" << endl;
    cout << "WAVE 9 AGENT 7 (ERDOS-64) — DUAL-REGIME AUDIT & FRONTIER SIEGE" << endl;
    cout << "mode_scale=" << mode_scale << endl;
    cout << "============================================================" << endl;

    cout << "\n[EXP A] Dual-Regime Closure Audit on Random 3-Regular Graphs (g >= 5)" << endl;
    mt19937_64 rng_a(90071);
    int total_exp_a = 0, closed_exp_a = 0;
    for (int n : {24, 30, 36, 44, 52, 60}) {
        int trials = 20 * mode_scale;
        int tested = 0, hit_any = 0, hit_r1 = 0, hit_r2 = 0, hit_r3 = 0;
        for (int tr = 0; tr < trials; ++tr) {
            auto g = random_cubic(n, rng_a, 5);
            if (g.n == 0) continue;
            tested++;
            bool closed = false;
            int reg = 0;
            for (int f = 0; f < 4 && !closed; ++f) {
                vector<int> match;
                if (!find_perfect_matching(g, match, rng_a)) continue;
                auto res = check_dual_regime(g, match);
                if (res.hit) { closed = true; reg = res.regime; }
            }
            if (closed) {
                hit_any++;
                if (reg == 1) hit_r1++;
                else if (reg == 2) hit_r2++;
                else hit_r3++;
            }
        }
        total_exp_a += tested;
        closed_exp_a += hit_any;
        cout << "  n=" << n << " (g>=5): " << hit_any << "/" << tested
             << " closed (direct_2factor=" << hit_r1
             << ", disjoint_chords=" << hit_r2
             << ", 2factor_necklace=" << hit_r3 << ")" << endl;
    }
    cout << "  EXP A TOTAL: " << closed_exp_a << "/" << total_exp_a << " closed by Dual-Regime (<=4 2-factors)" << endl;

    cout << "\n[EXP B] Multi-Start OpenMP SA Siege for {C4, C8, C16}-free Cubic Graphs (n in [32, 76])" << endl;
    vector<int> target_ns = {32, 34, 36, 38, 40, 44, 48, 52, 56, 60, 62, 64, 68, 72, 76};
    int restarts = 4 * mode_scale;
    int sa_steps = 12000 * mode_scale;
    int counterexamples_found = 0;
    int f4_records_found = 0;

    for (int n : target_ns) {
        int global_best_c4 = 1e9, global_best_c8 = 1e9, global_best_c16 = 1e9;
        int global_best_score = 1e9;
        CubicGraph best_graph;

        #pragma omp parallel for schedule(dynamic)
        for (int r = 0; r < restarts; ++r) {
            mt19937_64 rng(9007000ULL + (uint64_t)n * 10007ULL + (uint64_t)r * 7919ULL);
            CubicGraph g = random_cubic(n, rng, 3);
            int c4 = g.count_c4(), c8 = g.count_c8();
            int c16 = (c4 == 0 && c8 == 0) ? g.count_c16_capped(1000) : 1000;
            auto eval = [&](int a4, int a8, int a16) { return a4 * 100000 + a8 * 2000 + a16; };
            int cur = eval(c4, c8, c16);
            int b_score = cur, b4 = c4, b8 = c8, b16 = c16;
            CubicGraph b_g = g;

            double T0 = 60.0, T1 = 0.05;
            int m = g.edges.size();
            for (int st = 0; st < sa_steps; ++st) {
                if (b_score == 0) break;
                int e1 = rng() % m, e2 = rng() % m;
                if (e1 == e2) continue;
                auto [u1, v1] = g.edges[e1];
                auto [u2, v2] = g.edges[e2];
                if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) continue;
                if (rng() & 1) swap(u2, v2);
                if (g.has_edge(u1, u2) || g.has_edge(v1, v2)) continue;

                g.replace_nb(u1, v1, u2); g.replace_nb(v1, u1, v2);
                g.replace_nb(u2, v2, u1); g.replace_nb(v2, u2, v1);

                int n4 = g.count_c4();
                int n8 = (n4 <= c4 + 1) ? g.count_c8() : c8 + 50;
                int n16 = (n4 == 0 && n8 == 0) ? g.count_c16_capped(1000) : 1000;
                int nxt = eval(n4, n8, n16);
                double T = T0 * pow(T1 / T0, (double)st / sa_steps);
                int delta = nxt - cur;
                if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                    g.edges[e1] = {u1, u2};
                    g.edges[e2] = {v1, v2};
                    cur = nxt; c4 = n4; c8 = n8; c16 = n16;
                    if (cur < b_score && g.is_connected()) {
                        b_score = cur; b4 = c4; b8 = c8; b16 = c16; b_g = g;
                    }
                } else {
                    g.replace_nb(u1, u2, v1); g.replace_nb(v1, v2, u1);
                    g.replace_nb(u2, u1, v2); g.replace_nb(v2, v1, u2);
                }
            }
            #pragma omp critical
            {
                if (b_score < global_best_score) {
                    global_best_score = b_score;
                    global_best_c4 = b4; global_best_c8 = b8; global_best_c16 = b16;
                    best_graph = b_g;
                }
            }
        }
        cout << "  n=" << setw(2) << n << " (restarts=" << restarts << ", steps=" << sa_steps
             << "): best (C4=" << global_best_c4 << ", C8=" << global_best_c8
             << ", C16=" << global_best_c16 << ")";
        if (global_best_c4 == 0 && global_best_c8 == 0 && global_best_c16 == 0) {
            f4_records_found++;
            bool has32 = best_graph.has_cycle_dfs(32);
            cout << " *** {4,8,16}-FREE HIT! has_C32=" << has32 << " ***";
            if (!has32 && n <= 62) {
                counterexamples_found++;
                cout << " !!! POTENTIAL ERDOS-64 COUNTEREXAMPLE !!!";
            }
        }
        cout << endl;
    }

    cout << "\n[EXP C] Cyclic Voltage-Lift (Z_m) Census on K4 (n=4m, m=8..19)" << endl;
    vector<pair<int, int>> k4_edges = {{0,1},{1,2},{2,3},{0,2},{0,3},{1,3}};
    long long lifts_checked = 0, lifts_no48 = 0, lifts_no4816 = 0;
    for (int m : {8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19}) {
        int n = 4 * m;
        int m_no48 = 0, m_no4816 = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:lifts_checked,m_no48,m_no4816)
        for (int a = 1; a < m; ++a) {
            for (int b = 1; b <= m / 2; ++b) {
                for (int c = 1; c < m; ++c) {
                    vector<int> volts = {0, 0, 0, a, b, c};
                    auto g = make_cyclic_lift(k4_edges, 4, m, volts);
                    if (g.n == 0 || !g.is_connected()) continue;
                    lifts_checked++;
                    if (g.count_c4() == 0 && g.count_c8() == 0) {
                        m_no48++;
                        if (g.count_c16_capped(1) == 0) m_no4816++;
                    }
                }
            }
        }
        lifts_no48 += m_no48;
        lifts_no4816 += m_no4816;
        cout << "  K4 x Z_" << setw(2) << m << " (n=" << setw(2) << n << "): {4,8}-free=" << m_no48
             << ", {4,8,16}-free=" << m_no4816 << endl;
    }
    cout << "  EXP C TOTAL: lifts_checked=" << lifts_checked
         << ", {4,8}-free=" << lifts_no48
         << ", {4,8,16}-free=" << lifts_no4816 << endl;

    auto t1 = chrono::steady_clock::now();
    cout << "\n============================================================" << endl;
    cout << "SUMMARY: counterexamples_found=" << counterexamples_found
         << " f4_records_found=" << f4_records_found
         << " elapsed=" << fixed << setprecision(2)
         << chrono::duration<double>(t1 - t0).count() << "s" << endl;
    cout << "============================================================" << endl;
    return 0;
}
