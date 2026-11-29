// Wave 14 Agent 6 — Mission 1 (Branch 2A): Exact L=32 / Tr(B^{32}) vs D_{32}/n
// Zero-float __int128 exact integer & reduced rational arithmetic.
// Tests control graphs (Petersen, McGee, Tutte-Coxeter where N_32=0 => D_32=Tr(B^32))
// and sharpest g>=7, C_8=0 clusters |S| in {36, 40, 48, 60, 72, 80, 84}.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <queue>
#include <string>
#include <utility>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;
using u64 = uint64_t;

static std::string to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    u128 v = neg ? (u128)(-x) : (u128)x;
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + (v % 10)));
        v /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static std::string rat_str(i128 num, i128 den) {
    i128 g = gcd128(num, den);
    if (g > 1) { num /= g; den /= g; }
    return to_str(num) + "/" + to_str(den);
}

struct SplitMix64 {
    u64 x;
    explicit SplitMix64(u64 seed) : x(seed) {}
    u64 next() {
        u64 z = (x += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int randint(int bound) { return (int)(next() % (u64)bound); }
};

struct Graph {
    std::string name;
    int n = 0;
    int ports = 0;
    std::vector<std::vector<int>> adj;
    std::vector<std::pair<int, int>> edges;
};

static Graph build_from_edges(const std::string& name, int n, int ports,
                              const std::vector<std::pair<int, int>>& elist) {
    Graph g;
    g.name = name;
    g.n = n;
    g.ports = ports;
    g.adj.assign(n, {});
    for (auto [u, v] : elist) {
        if (u > v) std::swap(u, v);
        g.edges.push_back({u, v});
    }
    std::sort(g.edges.begin(), g.edges.end());
    g.edges.erase(std::unique(g.edges.begin(), g.edges.end()), g.edges.end());
    for (auto [u, v] : g.edges) {
        g.adj[u].push_back(v);
        g.adj[v].push_back(u);
    }
    for (auto& a : g.adj) std::sort(a.begin(), a.end());
    return g;
}

static Graph lcf_graph(const std::string& name, int n,
                       const std::vector<int>& shifts, int reps) {
    std::vector<std::pair<int, int>> elist;
    for (int i = 0; i < n; ++i) elist.push_back({i, (i + 1) % n});
    std::vector<int> full;
    for (int r = 0; r < reps; ++r)
        for (int s : shifts) full.push_back(s);
    for (int i = 0; i < n; ++i) {
        int j = (i + full[i] % n + n) % n;
        elist.push_back({i, j});
    }
    return build_from_edges(name, n, 0, elist);
}

static Graph petersen_graph() {
    std::vector<std::pair<int, int>> e = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    return build_from_edges("Petersen_n10_g5", 10, 0, e);
}

static int exact_girth(const Graph& g) {
    int best = 1e9;
    std::vector<int> dist(g.n), par(g.n);
    for (int s = 0; s < g.n; ++s) {
        std::fill(dist.begin(), dist.end(), -1);
        std::fill(par.begin(), par.end(), -1);
        std::queue<int> q;
        dist[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (dist[u] * 2 + 1 >= best) continue;
            for (int v : g.adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q.push(v);
                } else if (par[u] != v) {
                    best = std::min(best, dist[u] + dist[v] + 1);
                }
            }
        }
    }
    return best;
}

static u64 count_simple_cycles_exact(const Graph& g, int target, u64 cap = 0) {
    u64 total_dir = 0;
    std::vector<uint8_t> vis(g.n, 0);
    for (int s = 0; s < g.n; ++s) {
        std::vector<int> dist(g.n, 1e9);
        std::queue<int> q;
        dist[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (dist[u] >= target) continue;
            for (int v : g.adj[u]) {
                if (v > s && dist[v] == 1e9) {
                    dist[v] = dist[u] + 1;
                    q.push(v);
                }
            }
        }
        vis[s] = 1;
        auto dfs = [&](auto& self, int u, int depth) -> void {
            if (cap > 0 && total_dir >= cap * 2) return;
            int rem = target - depth;
            if (rem == 1) {
                for (int v : g.adj[u]) {
                    if (v == s) { total_dir++; return; }
                }
                return;
            }
            for (int v : g.adj[u]) {
                if (v > s && !vis[v] && dist[v] <= rem - 1) {
                    vis[v] = 1;
                    self(self, v, depth + 1);
                    vis[v] = 0;
                    if (cap > 0 && total_dir >= cap * 2) return;
                }
            }
        };
        dfs(dfs, s, 0);
        vis[s] = 0;
        if (cap > 0 && total_dir >= cap * 2) return cap;
    }
    return total_dir / 2;
}

static int edge_bad_penalty(int n, const std::vector<std::vector<int>>& adj, int u, int v) {
    (void)n;
    int pen = 0;
    uint8_t vis[96] = {0};
    vis[u] = 1;
    vis[v] = 1;
    auto dfs = [&](auto& self, int cur, int d) -> void {
        if (d == 2 || d == 3 || d == 4 || d == 5 || d == 7) {
            for (int nb : adj[cur]) {
                if (nb == u) pen += (d <= 5 ? 10 : 2);
            }
        }
        if (d == 7) return;
        for (int nb : adj[cur]) {
            if (!vis[nb]) {
                vis[nb] = 1;
                self(self, nb, d + 1);
                vis[nb] = 0;
            }
        }
    };
    for (int nb : adj[v]) {
        if (nb != u) {
            vis[nb] = 1;
            dfs(dfs, nb, 2);
            vis[nb] = 0;
        }
    }
    return pen;
}

static Graph generate_g7_c8free_cluster(int n, int ports, u64 seed) {
    SplitMix64 rng(seed);
    std::vector<int> target_deg(n, 3);
    for (int i = 0; i < ports; ++i) target_deg[i] = 2;

    for (int restart = 0; restart < 500; ++restart) {
        std::vector<std::vector<int>> adj(n);
        std::vector<int> stubs;
        for (int i = 0; i < n; ++i)
            for (int k = 0; k < target_deg[i]; ++k) stubs.push_back(i);
        for (int i = (int)stubs.size() - 1; i > 0; --i)
            std::swap(stubs[i], stubs[rng.randint(i + 1)]);
        bool simple = true;
        std::vector<std::pair<int, int>> edges;
        for (size_t i = 0; i < stubs.size(); i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v) { simple = false; break; }
            for (int x : adj[u]) if (x == v) { simple = false; break; }
            if (!simple) break;
            adj[u].push_back(v);
            adj[v].push_back(u);
            edges.push_back({std::min(u, v), std::max(u, v)});
        }
        if (!simple) continue;

        auto has_edge = [&](int a, int b) {
            for (int x : adj[a]) if (x == b) return true;
            return false;
        };
        auto rem_edge = [&](int a, int b) {
            adj[a].erase(std::find(adj[a].begin(), adj[a].end(), b));
            adj[b].erase(std::find(adj[b].begin(), adj[b].end(), a));
        };
        auto add_edge = [&](int a, int b) {
            adj[a].push_back(b);
            adj[b].push_back(a);
        };

        int m = (int)edges.size();
        for (int step = 0; step < 3000; ++step) {
            int bad_idx = -1, bad_p = 0;
            int start = rng.randint(m);
            for (int k = 0; k < m; ++k) {
                int idx = (start + k) % m;
                int p = edge_bad_penalty(n, adj, edges[idx].first, edges[idx].second);
                if (p > 0) { bad_idx = idx; bad_p = p; break; }
            }
            if (bad_idx == -1) {
                Graph g = build_from_edges("Cluster_S" + std::to_string(n) + "_p" + std::to_string(ports),
                                           n, ports, edges);
                std::vector<uint8_t> vis(n, 0);
                std::queue<int> q; vis[0] = 1; q.push(0); int cnt = 0;
                while (!q.empty()) {
                    int u = q.front(); q.pop(); cnt++;
                    for (int w : g.adj[u]) if (!vis[w]) { vis[w] = 1; q.push(w); }
                }
                if (cnt == n && exact_girth(g) >= 7 && count_simple_cycles_exact(g, 8, 1) == 0) {
                    return g;
                }
                break;
            }
            auto [a, b] = edges[bad_idx];
            int best_idx2 = -1, best_c = -1, best_d = -1, best_delta = 1e9;
            for (int tries = 0; tries < 30; ++tries) {
                int idx2 = rng.randint(m);
                if (idx2 == bad_idx) continue;
                auto [c, d] = edges[idx2];
                if (a == c || a == d || b == c || b == d) continue;
                if (rng.randint(2)) std::swap(c, d);
                if (has_edge(a, c) || has_edge(b, d)) continue;
                int old_p = bad_p + edge_bad_penalty(n, adj, c, d);
                rem_edge(a, b); rem_edge(c, d);
                add_edge(a, c); add_edge(b, d);
                int new_p = edge_bad_penalty(n, adj, a, c) + edge_bad_penalty(n, adj, b, d);
                rem_edge(a, c); rem_edge(b, d);
                add_edge(a, b); add_edge(c, d);
                int delta = new_p - old_p;
                if (delta < best_delta) {
                    best_delta = delta;
                    best_idx2 = idx2;
                    best_c = c;
                    best_d = d;
                    if (new_p == 0) break;
                }
            }
            if (best_idx2 != -1 && (best_delta <= 0 || rng.randint(15) == 0)) {
                auto [oc, od] = edges[best_idx2];
                rem_edge(a, b); rem_edge(oc, od);
                add_edge(a, best_c); add_edge(b, best_d);
                edges[bad_idx] = {std::min(a, best_c), std::max(a, best_c)};
                edges[best_idx2] = {std::min(b, best_d), std::max(b, best_d)};
            }
        }
    }
    std::cerr << "Failed to generate g>=7 C_8=0 cluster for n=" << n << " ports=" << ports << "\n";
    std::exit(1);
}

struct TraceResult {
    i128 trB7 = 0, trB8 = 0, trB16 = 0, trB32 = 0;
    i128 D32_revisit_lb = 0;
    i128 D32_power = 0;
    u64 N7 = 0, N8 = 0, N16 = 0;
    u64 N32_lb = 0;
    bool N32_exact = false;
    i128 D32_ub = 0;
    int girth = 0;
};

static TraceResult analyze_graph(const Graph& g, u64 n32_cap) {
    TraceResult res;
    res.girth = exact_girth(g);
    int m = (int)g.edges.size();
    int E = 2 * m;

    std::vector<int> src(E), dst(E);
    std::vector<std::vector<int>> out_edges(g.n);
    for (int i = 0; i < m; ++i) {
        auto [u, v] = g.edges[i];
        src[2 * i] = u; dst[2 * i] = v;
        out_edges[u].push_back(2 * i);
        src[2 * i + 1] = v; dst[2 * i + 1] = u;
        out_edges[v].push_back(2 * i + 1);
    }

    std::vector<std::vector<int>> B_next(E);
    for (int e = 0; e < E; ++e) {
        int u = src[e], v = dst[e];
        for (int e2 : out_edges[v]) {
            if (dst[e2] != u) B_next[e].push_back(e2);
        }
    }

    i128 tr7 = 0, tr8 = 0, tr16 = 0, tr32 = 0, sum_no_revisit32 = 0;

    #pragma omp parallel for reduction(+:tr7,tr8,tr16,tr32,sum_no_revisit32) schedule(dynamic)
    for (int e0 = 0; e0 < E; ++e0) {
        int u0 = src[e0];
        std::vector<i128> cur(E, 0), nxt(E, 0);
        std::vector<i128> cur_nr(E, 0), nxt_nr(E, 0);
        cur[e0] = 1;
        cur_nr[e0] = 1;

        for (int step = 1; step <= 32; ++step) {
            std::fill(nxt.begin(), nxt.end(), 0);
            std::fill(nxt_nr.begin(), nxt_nr.end(), 0);
            for (int e = 0; e < E; ++e) {
                i128 val = cur[e];
                if (val != 0) {
                    for (int e2 : B_next[e]) nxt[e2] += val;
                }
                i128 val_nr = cur_nr[e];
                if (val_nr != 0) {
                    for (int e2 : B_next[e]) {
                        if (step < 31 && dst[e2] == u0) continue;
                        nxt_nr[e2] += val_nr;
                    }
                }
            }
            cur.swap(nxt);
            cur_nr.swap(nxt_nr);
            if (step == 7) tr7 += cur[e0];
            if (step == 8) tr8 += cur[e0];
            if (step == 16) tr16 += cur[e0];
            if (step == 32) {
                tr32 += cur[e0];
                sum_no_revisit32 += cur_nr[e0];
            }
        }
    }

    res.trB7 = tr7;
    res.trB8 = tr8;
    res.trB16 = tr16;
    res.trB32 = tr32;
    res.D32_revisit_lb = tr32 - sum_no_revisit32;

    res.N7 = count_simple_cycles_exact(g, 7);
    res.N8 = count_simple_cycles_exact(g, 8);
    res.N16 = count_simple_cycles_exact(g, 16);
    res.D32_power = (i128)32 * (i128)res.N16;

    if (g.n < 32) {
        res.N32_lb = 0;
        res.N32_exact = true;
    } else {
        u64 cnt = count_simple_cycles_exact(g, 32, n32_cap);
        res.N32_lb = cnt;
        res.N32_exact = (cnt < n32_cap);
    }
    res.D32_ub = res.trB32 - (i128)64 * (i128)res.N32_lb;
    return res;
}

int main(int argc, char** argv) {
    std::string out_json = "mission1_branch2a_results.json";
    u64 n32_cap = 200000;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--out" && i + 1 < argc) out_json = argv[++i];
        else if (a == "--n32-cap" && i + 1 < argc) n32_cap = std::stoull(argv[++i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<Graph> graphs;
    graphs.push_back(petersen_graph());
    graphs.push_back(lcf_graph("McGee_n24_g7", 24, {12, 7, -7}, 8));
    graphs.push_back(lcf_graph("TutteCoxeter_n30_g8", 30, {-13, -9, 7, -7, 9, 13}, 5));

    std::vector<std::pair<int, int>> specs = {
        {36, 2}, {40, 2}, {48, 2}, {60, 2}, {72, 2}, {80, 4}, {84, 4}
    };
    std::vector<Graph> cgraphs(specs.size());
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < (int)specs.size(); ++i) {
        cgraphs[i] = generate_g7_c8free_cluster(specs[i].first, specs[i].second,
                                                2026112901ULL + (u64)i * 977ULL);
    }
    for (auto& g : cgraphs) graphs.push_back(std::move(g));

    std::ofstream jf(out_json);
    jf << "{\n  \"mission\": \"Mission 1 — Branch 2A (L=32 Tr(B^32) vs D_32/n)\",\n";
    jf << "  \"chebyshev_cluster_floor_per_n\": 600000,\n";
    jf << "  \"entries\": [\n";

    for (size_t idx = 0; idx < graphs.size(); ++idx) {
        const auto& g = graphs[idx];
        auto r = analyze_graph(g, n32_cap);
        i128 tr32_div_n_floor = r.trB32 / g.n;
        i128 d32_lb_div_n_floor = r.D32_revisit_lb / g.n;
        i128 d32_ub_div_n_floor = r.D32_ub / g.n;
        bool floor_crushes_d32_lb = (600000 > d32_lb_div_n_floor);
        bool floor_crushes_d32_ub = (600000 > d32_ub_div_n_floor);

        std::cout << "[MISSION1_B2A] " << g.name
                  << " n=" << g.n << " m=" << g.edges.size() << " ports=" << g.ports
                  << " g=" << r.girth << " N7=" << r.N7 << " N8=" << r.N8 << " N16=" << r.N16
                  << " TrB16=" << to_str(r.trB16)
                  << " TrB32=" << to_str(r.trB32)
                  << " TrB32/n=" << rat_str(r.trB32, g.n) << " (~" << to_str(tr32_div_n_floor) << ")"
                  << " N32_lb=" << r.N32_lb << (r.N32_exact ? "(EXACT)" : "(CAP)")
                  << " D32_revisit_lb=" << to_str(r.D32_revisit_lb)
                  << " D32_lb/n=" << rat_str(r.D32_revisit_lb, g.n) << " (~" << to_str(d32_lb_div_n_floor) << ")"
                  << " D32_ub/n=" << rat_str(r.D32_ub, g.n) << " (~" << to_str(d32_ub_div_n_floor) << ")"
                  << " floor6e5_crushes_D32_lb=" << (floor_crushes_d32_lb ? "YES" : "NO")
                  << std::endl;

        jf << "    {\n";
        jf << "      \"name\": \"" << g.name << "\",\n";
        jf << "      \"n\": " << g.n << ",\n";
        jf << "      \"m\": " << g.edges.size() << ",\n";
        jf << "      \"ports\": " << g.ports << ",\n";
        jf << "      \"girth\": " << r.girth << ",\n";
        jf << "      \"N7\": " << r.N7 << ",\n";
        jf << "      \"N8\": " << r.N8 << ",\n";
        jf << "      \"N16\": " << r.N16 << ",\n";
        jf << "      \"TrB16\": \"" << to_str(r.trB16) << "\",\n";
        jf << "      \"TrB32\": \"" << to_str(r.trB32) << "\",\n";
        jf << "      \"TrB32_per_n_exact\": \"" << rat_str(r.trB32, g.n) << "\",\n";
        jf << "      \"TrB32_per_n_floor\": \"" << to_str(tr32_div_n_floor) << "\",\n";
        jf << "      \"N32_lb\": " << r.N32_lb << ",\n";
        jf << "      \"N32_exact\": " << (r.N32_exact ? "true" : "false") << ",\n";
        jf << "      \"D32_power\": \"" << to_str(r.D32_power) << "\",\n";
        jf << "      \"D32_revisit_lb\": \"" << to_str(r.D32_revisit_lb) << "\",\n";
        jf << "      \"D32_revisit_lb_per_n_exact\": \"" << rat_str(r.D32_revisit_lb, g.n) << "\",\n";
        jf << "      \"D32_revisit_lb_per_n_floor\": \"" << to_str(d32_lb_div_n_floor) << "\",\n";
        jf << "      \"D32_ub\": \"" << to_str(r.D32_ub) << "\",\n";
        jf << "      \"D32_ub_per_n_exact\": \"" << rat_str(r.D32_ub, g.n) << "\",\n";
        jf << "      \"D32_ub_per_n_floor\": \"" << to_str(d32_ub_div_n_floor) << "\",\n";
        jf << "      \"floor6e5_crushes_D32_lb\": " << (floor_crushes_d32_lb ? "true" : "false") << ",\n";
        jf << "      \"floor6e5_crushes_D32_ub\": " << (floor_crushes_d32_ub ? "true" : "false") << ",\n";
        jf << "      \"edges\": [";
        for (size_t e = 0; e < g.edges.size(); ++e) {
            if (e) jf << ",";
            jf << "[" << g.edges[e].first << "," << g.edges[e].second << "]";
        }
        jf << "]\n    }" << (idx + 1 < graphs.size() ? "," : "") << "\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    jf << "  ],\n  \"wall_sec\": " << sec << "\n}\n";
    std::cout << "MISSION1_DONE wall_sec=" << sec << std::endl;
    return 0;
}
