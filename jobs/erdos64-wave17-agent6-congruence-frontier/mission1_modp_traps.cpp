#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <queue>
#include <sstream>
#include <string>
#include <vector>

using u64 = uint64_t;

struct SmallGraph {
    int n = 0;
    std::vector<std::vector<int>> adj;
    u64 mask[64]{};
};

static SmallGraph decode_g6(const std::string& line) {
    SmallGraph g;
    size_t idx = 0;
    if (line.empty()) return g;
    if (line[0] == '>') {
        auto pos = line.find("<<");
        if (pos != std::string::npos) idx = pos + 2;
    }
    int c = static_cast<unsigned char>(line[idx++]) - 63;
    if (c < 63) {
        g.n = c;
    } else {
        int b1 = static_cast<unsigned char>(line[idx++]) - 63;
        int b2 = static_cast<unsigned char>(line[idx++]) - 63;
        int b3 = static_cast<unsigned char>(line[idx++]) - 63;
        g.n = (b1 << 12) | (b2 << 6) | b3;
    }
    g.adj.assign(g.n, {});
    int bit_pos = 0;
    int cur_byte = 0;
    for (int j = 1; j < g.n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_pos == 0) {
                cur_byte = static_cast<unsigned char>(line[idx++]) - 63;
                bit_pos = 6;
            }
            bit_pos--;
            if ((cur_byte >> bit_pos) & 1) {
                g.adj[i].push_back(j);
                g.adj[j].push_back(i);
                if (g.n <= 64) {
                    g.mask[i] |= (1ULL << j);
                    g.mask[j] |= (1ULL << i);
                }
            }
        }
    }
    return g;
}

static bool is_d2_independent(const SmallGraph& g, int& def_out) {
    int def = 0;
    std::vector<bool> is_d2(g.n, false);
    for (int i = 0; i < g.n; ++i) {
        int d = static_cast<int>(g.adj[i].size());
        if (d < 2 || d > 3) return false;
        if (d == 2) {
            is_d2[i] = true;
            def++;
        }
    }
    def_out = def;
    for (int i = 0; i < g.n; ++i) {
        if (is_d2[i]) {
            for (int v : g.adj[i]) {
                if (is_d2[v]) return false;
            }
        }
    }
    return true;
}

static bool is_bridgeless(const SmallGraph& g) {
    int n = g.n;
    std::vector<int> tin(n, -1), low(n, -1);
    int timer = 0;
    bool has_bridge = false;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        tin[u] = low[u] = timer++;
        for (int v : g.adj[u]) {
            if (v == p) continue;
            if (tin[v] != -1) {
                low[u] = std::min(low[u], tin[v]);
            } else {
                self(self, v, u);
                low[u] = std::min(low[u], low[v]);
                if (low[v] > tin[u]) has_bridge = true;
            }
        }
    };
    dfs(dfs, 0, -1);
    return !has_bridge;
}

struct CycleResidueResult {
    uint8_t mask3 = 0;  // bits 0..2 for len%6 in {0,2,4}
    uint8_t mask5 = 0;  // bits 0..4 for len%10 in {0,2,4,6,8}
    uint8_t mask7 = 0;  // bits 0..6 for len%14 in {0,2,4,6,8,10,12}
    u64 even_len_mask = 0;
    bool trap3() const { return (mask3 & ~1U) == 0; }
    bool trap5() const { return (mask5 & ~1U) == 0; }
    bool trap7() const { return (mask7 & ~1U) == 0; }
    bool all_traps_killed() const { return !trap3() && !trap5() && !trap7(); }
    bool all_residues_hit() const { return mask3 == 7 && mask5 == 31 && mask7 == 127; }
};

static CycleResidueResult analyze_even_cycles_small(const SmallGraph& g, int mode) {
    CycleResidueResult res;
    int n = g.n;

    for (int s = 0; s < n; ++s) {
        int dist[64];
        int par[64];
        std::fill(dist, dist + n, -1);
        std::fill(par, par + n, -1);
        int q[64], qh = 0, qt = 0;
        dist[s] = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            u64 m = g.mask[u];
            while (m) {
                int v = std::countr_zero(m);
                m &= m - 1;
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[qt++] = v;
                } else if (par[u] != v) {
                    int len = dist[u] + dist[v] + 1;
                    if ((len & 1) == 0) {
                        u64 seen = 0;
                        int x = u;
                        while (x != s) { seen |= (1ULL << x); x = par[x]; }
                        int y = v;
                        bool simple = true;
                        while (y != s) {
                            if ((seen >> y) & 1ULL) { simple = false; break; }
                            y = par[y];
                        }
                        if (simple) {
                            res.mask3 |= (1U << ((len % 6) / 2));
                            res.mask5 |= (1U << ((len % 10) / 2));
                            res.mask7 |= (1U << ((len % 14) / 2));
                            if (len <= 126) res.even_len_mask |= (1ULL << (len / 2));
                            if (mode == 0 && res.all_traps_killed()) return res;
                            if (mode == 1 && res.all_residues_hit()) return res;
                        }
                    }
                }
            }
        }
    }

    bool done = false;
    auto dfs = [&](auto&& self, int s, int u, int len, u64 vis, u64 allowed) -> void {
        if (done) return;
        u64 nbrs = g.mask[u];
        if (len >= 3 && ((nbrs >> s) & 1ULL)) {
            int clen = len + 1;
            if ((clen & 1) == 0) {
                res.mask3 |= (1U << ((clen % 6) / 2));
                res.mask5 |= (1U << ((clen % 10) / 2));
                res.mask7 |= (1U << ((clen % 14) / 2));
                if (clen <= 126) res.even_len_mask |= (1ULL << (clen / 2));
                if (mode == 0 && res.all_traps_killed()) { done = true; return; }
                if (mode == 1 && res.all_residues_hit()) { done = true; return; }
            }
        }
        u64 cand = nbrs & allowed & ~vis;
        while (cand) {
            int v = std::countr_zero(cand);
            cand &= cand - 1;
            self(self, s, v, len + 1, vis | (1ULL << v), allowed);
            if (done) return;
        }
    };

    for (int s = 0; s < n && !done; ++s) {
        u64 allowed = ~((1ULL << (s + 1)) - 1ULL);
        u64 firsts = g.mask[s] & allowed;
        while (firsts && !done) {
            int v = std::countr_zero(firsts);
            firsts &= firsts - 1;
            dfs(dfs, s, v, 1, (1ULL << s) | (1ULL << v), allowed);
        }
    }
    return res;
}

static CycleResidueResult analyze_large_cage(const SmallGraph& g, int max_steps_per_start = 50000) {
    CycleResidueResult res;
    int n = g.n;
    std::vector<uint8_t> vis(n, 0);

    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto next_rng = [&]() -> uint64_t {
        rng ^= rng >> 12;
        rng ^= rng << 25;
        rng ^= rng >> 27;
        return rng * 2685821657736338717ULL;
    };

    for (int trial = 0; trial < 200 && !res.all_residues_hit(); ++trial) {
        int s = trial % n;
        std::fill(vis.begin(), vis.end(), 0);
        int steps = 0;
        auto dfs = [&](auto&& self, int u, int depth) -> void {
            if (res.all_residues_hit() || steps >= max_steps_per_start) return;
            steps++;
            if (depth >= 3) {
                for (int w : g.adj[u]) {
                    if (w == s) {
                        int clen = depth + 1;
                        if ((clen & 1) == 0) {
                            res.mask3 |= (1U << ((clen % 6) / 2));
                            res.mask5 |= (1U << ((clen % 10) / 2));
                            res.mask7 |= (1U << ((clen % 14) / 2));
                            if (clen <= 126) res.even_len_mask |= (1ULL << (clen / 2));
                            if (res.all_residues_hit()) return;
                        }
                    }
                }
            }
            if (depth >= std::min(n - 1, 40)) return;
            std::vector<int> nbrs = g.adj[u];
            for (size_t i = nbrs.size(); i > 1; --i) {
                size_t j = next_rng() % i;
                std::swap(nbrs[i - 1], nbrs[j]);
            }
            for (int v : nbrs) {
                if (!vis[v]) {
                    vis[v] = 1;
                    self(self, v, depth + 1);
                    vis[v] = 0;
                    if (res.all_residues_hit() || steps >= max_steps_per_start) return;
                }
            }
        };
        vis[s] = 1;
        dfs(dfs, s, 0);
    }
    return res;
}

static SmallGraph make_from_edges(int n, const std::vector<std::pair<int,int>>& edges) {
    SmallGraph g;
    g.n = n;
    g.adj.assign(n, {});
    for (auto [u, v] : edges) {
        if (std::find(g.adj[u].begin(), g.adj[u].end(), v) == g.adj[u].end()) {
            g.adj[u].push_back(v);
            g.adj[v].push_back(u);
            if (n <= 64) {
                g.mask[u] |= (1ULL << v);
                g.mask[v] |= (1ULL << u);
            }
        }
    }
    return g;
}

static SmallGraph make_lcf(int n, const std::vector<int>& shifts, int reps) {
    std::vector<std::pair<int,int>> edges;
    int m = static_cast<int>(shifts.size());
    for (int i = 0; i < n; ++i) {
        edges.push_back({i, (i + 1) % n});
        int sh = shifts[i % m];
        int j = ((i + sh) % n + n) % n;
        edges.push_back({i, j});
    }
    (void)reps;
    return make_from_edges(n, edges);
}

static SmallGraph subdivide_p(const SmallGraph& H, int p) {
    std::vector<std::pair<int,int>> orig_edges;
    for (int u = 0; u < H.n; ++u) {
        for (int v : H.adj[u]) {
            if (u < v) orig_edges.push_back({u, v});
        }
    }
    int cur_v = H.n;
    std::vector<std::pair<int,int>> new_edges;
    for (auto [u, v] : orig_edges) {
        int prev = u;
        for (int k = 0; k < p - 1; ++k) {
            int nxt = cur_v++;
            new_edges.push_back({prev, nxt});
            prev = nxt;
        }
        new_edges.push_back({prev, v});
    }
    return make_from_edges(cur_v, new_edges);
}

static int compute_girth(const SmallGraph& g) {
    int best = 1e9;
    for (int s = 0; s < g.n; ++s) {
        std::vector<int> dist(g.n, -1), par(g.n, -1);
        std::queue<int> q;
        dist[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (2 * dist[u] + 1 >= best) continue;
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

static void run_cages_and_controls() {
    std::cout << "=== MISSION 1A: POSITIVE CONTROLS H^(p) (delta=2, p-subdivisions) ===\n";
    SmallGraph K4 = make_from_edges(4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}});
    SmallGraph K33 = make_from_edges(6, {{0,3},{0,4},{0,5},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5}});
    for (int p : {3, 5, 7}) {
        SmallGraph K4p = subdivide_p(K4, p);
        auto res = analyze_even_cycles_small(K4p, 2);
        int c3 = std::popcount(res.mask3), c5 = std::popcount(res.mask5), c7 = std::popcount(res.mask7);
        bool trapped = (p == 3 ? res.trap3() : (p == 5 ? res.trap5() : res.trap7()));
        std::cout << "  CONTROL K4^(" << p << ") [n=" << K4p.n << ", delta=2]: "
                  << "even_res_counts(mod6,10,14)=(" << c3 << "," << c5 << "," << c7 << ")"
                  << " trapped_mod_" << (2*p) << "=" << (trapped ? "TRUE [PASS]" : "FALSE [FAIL]") << "\n";
    }
    {
        SmallGraph K33_3 = subdivide_p(K33, 3);
        auto res = analyze_even_cycles_small(K33_3, 2);
        std::cout << "  CONTROL K3,3^(3) [n=" << K33_3.n << ", delta=2]: "
                  << "even_res_counts(mod6,10,14)=(" << std::popcount(res.mask3) << ","
                  << std::popcount(res.mask5) << "," << std::popcount(res.mask7) << ")"
                  << " trapped_mod_6=" << (res.trap3() ? "TRUE [PASS]" : "FALSE [FAIL]") << "\n";
    }

    std::cout << "\n=== MISSION 1B: ALL 8 CANONICAL CUBIC CAGES ===\n";
    std::vector<std::pair<int,int>> pet_e;
    for (int i = 0; i < 5; ++i) {
        pet_e.push_back({i, (i+1)%5});
        pet_e.push_back({5+i, 5+(i+2)%5});
        pet_e.push_back({i, 5+i});
    }
    std::vector<std::pair<int,int>> cox_e;
    for (int i = 0; i < 7; ++i) {
        cox_e.push_back({i, 7+i});
        cox_e.push_back({i, 14+i});
        cox_e.push_back({i, 21+i});
        cox_e.push_back({7+i, 7+(i+1)%7});
        cox_e.push_back({14+i, 14+(i+2)%7});
        cox_e.push_back({21+i, 21+(i+3)%7});
    }
    std::vector<std::pair<int,int>> bs_e;
    for (int i = 0; i < 17; ++i) {
        int x = i, y = 17+i, a = 34+i, b = 51+i, c = 68+i, d = 85+i;
        bs_e.push_back({x, y});
        bs_e.push_back({x, a}); bs_e.push_back({x, b});
        bs_e.push_back({y, c}); bs_e.push_back({y, d});
        bs_e.push_back({a, 34+(i+1)%17});
        bs_e.push_back({b, 51+(i+4)%17});
        bs_e.push_back({c, 68+(i+2)%17});
        bs_e.push_back({d, 85+(i+8)%17});
    }

    std::vector<std::pair<std::string, SmallGraph>> cages = {
        {"Petersen", make_from_edges(10, pet_e)},
        {"Heawood", make_lcf(14, {5, -5}, 7)},
        {"McGee", make_lcf(24, {12, 7, -7}, 8)},
        {"Coxeter", make_from_edges(28, cox_e)},
        {"Tutte-8-cage", make_lcf(30, {-13, -9, 7, -7, 9, 13}, 5)},
        {"Harries-10-cage", make_lcf(70, {-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29}, 5)},
        {"Tutte-12-cage", make_lcf(126, {17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17}, 7)},
        {"Biggs-Smith", make_from_edges(102, bs_e)},
    };

    for (const auto& [name, g] : cages) {
        int gir = compute_girth(g);
        CycleResidueResult res = (g.n <= 30) ? analyze_even_cycles_small(g, 1) : analyze_large_cage(g);
        std::cout << "  CAGE " << name << " (n=" << g.n << ", g=" << gir << "): "
                  << "even_res_counts(mod6,10,14)=("
                  << std::popcount(res.mask3) << "/3,"
                  << std::popcount(res.mask5) << "/5,"
                  << std::popcount(res.mask7) << "/7)"
                  << " traps(p=3,5,7)=(" << res.trap3() << "," << res.trap5() << "," << res.trap7() << ")\n";
    }
}

int main(int argc, char** argv) {
    bool do_cages = false;
    bool do_stdin = false;
    int mode = 0;
    int max_def = 0;
    std::string label = "BATCH";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--cages") do_cages = true;
        else if (a == "--stdin") do_stdin = true;
        else if (a == "--mode" && i + 1 < argc) mode = std::stoi(argv[++i]);
        else if (a == "--max-def" && i + 1 < argc) max_def = std::stoi(argv[++i]);
        else if (a == "--label" && i + 1 < argc) label = argv[++i];
    }

    if (do_cages) {
        run_cages_and_controls();
    }

    if (do_stdin) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<std::string> lines;
        std::string line;
        while (std::getline(std::cin, line)) {
            if (!line.empty()) lines.push_back(line);
        }

        uint64_t total_read = lines.size();
        uint64_t valid_graphs = 0;
        uint64_t bridgeless_graphs = 0;
        uint64_t trap3_cnt = 0, trap5_cnt = 0, trap7_cnt = 0;
        int min_res3 = 10, min_res5 = 10, min_res7 = 10;
        std::vector<std::string> witnesses;

        #pragma omp parallel
        {
            uint64_t l_valid = 0, l_bl = 0, l_t3 = 0, l_t5 = 0, l_t7 = 0;
            int l_m3 = 10, l_m5 = 10, l_m7 = 10;
            std::vector<std::string> l_wit;

            #pragma omp for schedule(dynamic, 64)
            for (size_t i = 0; i < lines.size(); ++i) {
                SmallGraph g = decode_g6(lines[i]);
                int def = 0;
                if (!is_d2_independent(g, def) || def > max_def) continue;
                l_valid++;
                bool bl = is_bridgeless(g);
                if (bl) l_bl++;

                auto res = analyze_even_cycles_small(g, mode);
                int r3 = std::popcount(res.mask3);
                int r5 = std::popcount(res.mask5);
                int r7 = std::popcount(res.mask7);
                if (r3 < l_m3) l_m3 = r3;
                if (r5 < l_m5) l_m5 = r5;
                if (r7 < l_m7) l_m7 = r7;

                if (res.trap3()) l_t3++;
                if (res.trap5()) l_t5++;
                if (res.trap7()) l_t7++;
                if (res.trap3() || res.trap5() || res.trap7()) {
                    if (l_wit.size() < 5) {
                        std::ostringstream oss;
                        oss << "TRAP_WITNESS label=" << label << " n=" << g.n << " def=" << def
                            << " bridgeless=" << bl
                            << " trap(3,5,7)=(" << res.trap3() << "," << res.trap5() << "," << res.trap7() << ")"
                            << " g6=" << lines[i] << " edges=";
                        for (int u = 0; u < g.n; ++u)
                            for (int v : g.adj[u])
                                if (u < v) oss << "(" << u << "," << v << ")";
                        l_wit.push_back(oss.str());
                    }
                }
            }

            #pragma omp critical
            {
                valid_graphs += l_valid;
                bridgeless_graphs += l_bl;
                trap3_cnt += l_t3;
                trap5_cnt += l_t5;
                trap7_cnt += l_t7;
                min_res3 = std::min(min_res3, l_m3);
                min_res5 = std::min(min_res5, l_m5);
                min_res7 = std::min(min_res7, l_m7);
                for (auto& w : l_wit) witnesses.push_back(std::move(w));
            }
        }

        auto t1 = std::chrono::steady_clock::now();
        double wall = std::chrono::duration<double>(t1 - t0).count();
        std::cout << "MODP_BATCH label=" << label
                  << " mode=" << mode
                  << " read=" << total_read
                  << " valid=" << valid_graphs
                  << " bridgeless=" << bridgeless_graphs
                  << " traps(p=3,5,7)=(" << trap3_cnt << "," << trap5_cnt << "," << trap7_cnt << ")";
        if (mode >= 1) {
            std::cout << " min_even_res(mod6,10,14)=(" << min_res3 << "," << min_res5 << "," << min_res7 << ")";
        }
        std::cout << " wall_sec=" << wall << "\n";
        for (const auto& w : witnesses) {
            std::cout << "  " << w << "\n";
        }
    }
    return 0;
}
