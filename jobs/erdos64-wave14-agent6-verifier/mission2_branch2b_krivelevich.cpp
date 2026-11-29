// Wave 14 Agent 6 — Mission 2 (Branch 2B): Krivelevich DFS-Path Chord Density
// & Exact Cycle-Length Spectrum ({2^k} vs {3^k}) on High-Girth Cubic Expanders.
// Zero-float exact integer/rational arithmetic.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <queue>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using u64 = uint64_t;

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

static std::string rat_str(int num, int den) {
    if (den == 0) return "0/1";
    int g = std::gcd(num, den);
    return std::to_string(num / g) + "/" + std::to_string(den / g);
}

static bool is_pow2_ge4(int x) { return x >= 4 && (x & (x - 1)) == 0; }
static bool is_pow3_ge3(int x) {
    if (x < 3) return false;
    while (x % 3 == 0) x /= 3;
    return x == 1;
}

struct Graph {
    std::string name;
    int n = 0;
    std::vector<std::vector<int>> adj;
    std::vector<std::pair<int, int>> edges;
};

static Graph build_from_edges(const std::string& name, int n,
                              const std::vector<std::pair<int, int>>& elist) {
    Graph g;
    g.name = name;
    g.n = n;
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
    return build_from_edges(name, n, elist);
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

static bool is_bipartite(const Graph& g) {
    std::vector<int> col(g.n, -1);
    for (int s = 0; s < g.n; ++s) {
        if (col[s] != -1) continue;
        col[s] = 0;
        std::queue<int> q;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : g.adj[u]) {
                if (col[v] == -1) { col[v] = 1 - col[u]; q.push(v); }
                else if (col[v] == col[u]) return false;
            }
        }
    }
    return true;
}

static int bfs_dist_capped(const std::vector<std::vector<int>>& adj, int s, int t, int cap) {
    int n = (int)adj.size();
    static thread_local std::vector<int> vis_stamp;
    static thread_local int stamp = 0;
    if ((int)vis_stamp.size() < n) vis_stamp.assign(n, 0);
    stamp++;
    int q_arr[2048], d_arr[2048];
    int head = 0, tail = 0;
    vis_stamp[s] = stamp;
    q_arr[tail] = s; d_arr[tail] = 0; tail++;
    while (head < tail) {
        int u = q_arr[head], du = d_arr[head]; head++;
        if (du >= cap) continue;
        for (int v : adj[u]) {
            if (v == t) return du + 1;
            if (vis_stamp[v] != stamp) {
                vis_stamp[v] = stamp;
                if (tail < 2048) { q_arr[tail] = v; d_arr[tail] = du + 1; tail++; }
            }
        }
    }
    return cap + 1;
}

static Graph generate_random_cubic_high_girth(const std::string& name, int n,
                                              int target_g, u64 seed) {
    SplitMix64 rng(seed);
    for (int restart = 0; restart < 12; ++restart) {
        std::vector<std::vector<int>> adj(n);
        std::vector<int> rem(n, 3);
        bool greedy_ok = true;
        for (int step = 0; step < (3 * n) / 2; ++step) {
            int u = -1;
            for (int i = 0; i < n; ++i)
                if (rem[i] > 0 && (u == -1 || rem[i] > rem[u])) u = i;
            if (u == -1) break;
            std::vector<int> dist(n, -1);
            std::queue<int> q;
            dist[u] = 0; q.push(u);
            while (!q.empty()) {
                int x = q.front(); q.pop();
                if (dist[x] >= target_g - 2) continue;
                for (int y : adj[x]) {
                    if (dist[y] == -1) { dist[y] = dist[x] + 1; q.push(y); }
                }
            }
            std::vector<int> good, fallback;
            for (int v = 0; v < n; ++v) {
                if (v == u || rem[v] == 0) continue;
                bool dup = false;
                for (int y : adj[u]) if (y == v) { dup = true; break; }
                if (dup) continue;
                if (dist[v] == -1) good.push_back(v);
                else fallback.push_back(v);
            }
            if (good.empty() && fallback.empty()) { greedy_ok = false; break; }
            int v = !good.empty() ? good[rng.randint((int)good.size())]
                                  : fallback[rng.randint((int)fallback.size())];
            adj[u].push_back(v);
            adj[v].push_back(u);
            rem[u]--; rem[v]--;
        }
        if (!greedy_ok) continue;

        auto has_edge = [&](int a, int b) {
            for (int x : adj[a]) if (x == b) return true;
            return false;
        };
        auto remove_edge = [&](int a, int b) {
            adj[a].erase(std::find(adj[a].begin(), adj[a].end(), b));
            adj[b].erase(std::find(adj[b].begin(), adj[b].end(), a));
        };
        auto add_edge = [&](int a, int b) {
            adj[a].push_back(b);
            adj[b].push_back(a);
        };

        std::vector<std::pair<int, int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v : adj[u]) if (u < v) edges.push_back({u, v});

        for (int iter = 0; iter < 4000; ++iter) {
            int bad_idx = -1;
            int start_e = rng.randint((int)edges.size());
            for (size_t k = 0; k < edges.size(); ++k) {
                int idx = (int)((start_e + k) % edges.size());
                auto [u, v] = edges[idx];
                remove_edge(u, v);
                int d = bfs_dist_capped(adj, u, v, target_g - 2);
                add_edge(u, v);
                if (d <= target_g - 2) { bad_idx = idx; break; }
            }
            if (bad_idx == -1) {
                Graph g = build_from_edges(name, n, edges);
                std::vector<uint8_t> vis(n, 0);
                std::queue<int> q; vis[0] = 1; q.push(0); int cnt = 0;
                while (!q.empty()) {
                    int x = q.front(); q.pop(); cnt++;
                    for (int y : g.adj[x]) if (!vis[y]) { vis[y] = 1; q.push(y); }
                }
                if (cnt == n && exact_girth(g) >= target_g) return g;
                break;
            }
            auto [bu, bv] = edges[bad_idx];
            bool swapped = false;
            for (int tries = 0; tries < 50; ++tries) {
                int idx2 = rng.randint((int)edges.size());
                if (idx2 == bad_idx) continue;
                auto [cu, cv] = edges[idx2];
                if (cu == bu || cu == bv || cv == bu || cv == bv) continue;
                if (rng.randint(2)) std::swap(cu, cv);
                if (has_edge(bu, cu) || has_edge(bv, cv)) continue;
                remove_edge(bu, bv); remove_edge(cu, cv);
                int d1 = bfs_dist_capped(adj, bu, cu, target_g - 2);
                int d2 = bfs_dist_capped(adj, bv, cv, target_g - 2);
                if (d1 > target_g - 2 && d2 > target_g - 2) {
                    add_edge(bu, cu); add_edge(bv, cv);
                    edges[bad_idx] = {std::min(bu, cu), std::max(bu, cu)};
                    edges[idx2] = {std::min(bv, cv), std::max(bv, cv)};
                    swapped = true;
                    break;
                }
                add_edge(bu, bv); add_edge(cu, cv);
            }
            if (!swapped) {
                int idx2 = rng.randint((int)edges.size());
                if (idx2 != bad_idx) {
                    auto [cu, cv] = edges[idx2];
                    if (cu != bu && cu != bv && cv != bu && cv != bv &&
                        !has_edge(bu, cu) && !has_edge(bv, cv)) {
                        remove_edge(bu, bv); remove_edge(cu, cv);
                        add_edge(bu, cu); add_edge(bv, cv);
                        edges[bad_idx] = {std::min(bu, cu), std::max(bu, cu)};
                        edges[idx2] = {std::min(bv, cv), std::max(bv, cv)};
                    }
                }
            }
        }
    }
    std::cerr << "NOTE: " << name << " did not reach g>=" << target_g << " within budget; skipping.\n";
    return Graph{name, 0, {}, {}};
}

static std::vector<int> krivelevich_dfs_path(const Graph& g, int start_v) {
    std::vector<uint8_t> vis(g.n, 0);
    std::vector<int> stack, best_path;
    std::vector<int> iter_idx(g.n, 0);
    vis[start_v] = 1;
    stack.push_back(start_v);
    best_path = stack;
    while (!stack.empty()) {
        int u = stack.back();
        if (iter_idx[u] < (int)g.adj[u].size()) {
            int v = g.adj[u][iter_idx[u]++];
            if (!vis[v]) {
                vis[v] = 1;
                stack.push_back(v);
                if (stack.size() > best_path.size()) best_path = stack;
            }
        } else {
            stack.pop_back();
        }
    }
    return best_path;
}

struct Branch2BStats {
    int girth = 0;
    bool bip = false;
    int path_verts = 0;
    int internal_verts = 0;
    int internal_chord_verts = 0;
    int external_port_verts = 0;
    int num_chords = 0;
    std::set<int> lens_1chord;
    std::set<int> lens_2chord;
    std::set<int> lens_posa;
    int first_pow2_stage = 0;
    int first_pow3_stage = 0;
    int first_pow2_len = 0;
    int first_pow3_len = 0;
    int posa_states = 0;
};

static Branch2BStats analyze_krivelevich(const Graph& g) {
    Branch2BStats st;
    st.girth = exact_girth(g);
    st.bip = is_bipartite(g);

    std::vector<int> P;
    int step = std::max(1, g.n / 16);
    for (int s = 0; s < g.n; s += step) {
        auto cand = krivelevich_dfs_path(g, s);
        if (cand.size() > P.size()) P = std::move(cand);
    }

    int k = (int)P.size();
    st.path_verts = k;
    st.internal_verts = std::max(0, k - 2);
    std::vector<int> pos(g.n, -1);
    for (int i = 0; i < k; ++i) pos[P[i]] = i;

    std::vector<std::pair<int, int>> chords;
    for (int i = 1; i <= k - 2; ++i) {
        int u = P[i];
        bool has_internal = false;
        for (int v : g.adj[u]) {
            if (v == P[i - 1] || v == P[i + 1]) continue;
            if (pos[v] != -1) {
                has_internal = true;
                if (i < pos[v]) chords.push_back({i, pos[v]});
            }
        }
        if (has_internal) st.internal_chord_verts++;
        else st.external_port_verts++;
    }
    for (int v : g.adj[P[0]]) {
        if (pos[v] > 1) chords.push_back({0, pos[v]});
    }
    std::sort(chords.begin(), chords.end());
    chords.erase(std::unique(chords.begin(), chords.end()), chords.end());
    st.num_chords = (int)chords.size();

    for (auto [a, b] : chords) st.lens_1chord.insert((b - a) + 1);

    st.lens_2chord = st.lens_1chord;
    for (size_t i = 0; i < chords.size(); ++i) {
        auto [a, c] = chords[i];
        for (size_t j = i + 1; j < chords.size(); ++j) {
            auto [b, d] = chords[j];
            if (a < b && b < c && c < d) {
                st.lens_2chord.insert((b - a) + (d - c) + 2);
            }
        }
    }

    st.lens_posa = st.lens_2chord;
    std::queue<std::vector<int>> q;
    std::unordered_set<u64> seen_hash;
    auto hash_path = [](const std::vector<int>& path) -> u64 {
        u64 h = 1469598103934665603ULL;
        for (int x : path) { h ^= (u64)(x + 1); h *= 1099511628211ULL; }
        return h;
    };
    q.push(P);
    seen_hash.insert(hash_path(P));
    const int MAX_POSA = 400;
    while (!q.empty() && (int)seen_hash.size() < MAX_POSA) {
        auto cur = std::move(q.front());
        q.pop();
        st.posa_states++;
        int m_len = (int)cur.size();
        std::vector<int> cpos(g.n, -1);
        for (int i = 0; i < m_len; ++i) cpos[cur[i]] = i;

        int endv = cur[m_len - 1];
        for (int nb : g.adj[endv]) {
            int p = cpos[nb];
            if (p != -1 && p < m_len - 2) {
                st.lens_posa.insert((m_len - 1 - p) + 1);
                if ((int)seen_hash.size() < MAX_POSA) {
                    std::vector<int> rot = cur;
                    std::reverse(rot.begin() + p + 1, rot.end());
                    if (seen_hash.insert(hash_path(rot)).second) q.push(std::move(rot));
                }
            }
        }
        int startv = cur[0];
        for (int nb : g.adj[startv]) {
            int p = cpos[nb];
            if (p != -1 && p > 1) {
                st.lens_posa.insert(p + 1);
                if ((int)seen_hash.size() < MAX_POSA) {
                    std::vector<int> rot = cur;
                    std::reverse(rot.begin(), rot.begin() + p);
                    if (seen_hash.insert(hash_path(rot)).second) q.push(std::move(rot));
                }
            }
        }
    }

    auto find_first = [&](auto pred, int& stage, int& flen) {
        for (int L : st.lens_1chord) if (pred(L)) { stage = 1; flen = L; return; }
        for (int L : st.lens_2chord) if (pred(L)) { stage = 2; flen = L; return; }
        for (int L : st.lens_posa)   if (pred(L)) { stage = 3; flen = L; return; }
        stage = 0; flen = 0;
    };
    find_first(is_pow2_ge4, st.first_pow2_stage, st.first_pow2_len);
    find_first(is_pow3_ge3, st.first_pow3_stage, st.first_pow3_len);
    return st;
}

int main(int argc, char** argv) {
    std::string out_json = "mission2_branch2b_results.json";
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<Graph> graphs;
    graphs.push_back(lcf_graph("McGee_n24_g7", 24, {12, 7, -7}, 8));
    graphs.push_back(lcf_graph("TutteCoxeter_n30_g8", 30, {-13, -9, 7, -7, 9, 13}, 5));
    graphs.push_back(lcf_graph("Tutte12Cage_n126_g12", 126,
                               {17, 27, -13, -59, -35, 35, -11, 13, -53, 53,
                                -27, 21, 57, 11, -21, -57, 59, -17}, 7));

    struct RandSpec { std::string name; int n; int g; u64 seed; };
    std::vector<RandSpec> rspecs = {
        {"RandCubic_g9_n200", 200, 9, 2026112922ULL},
        {"RandCubic_g9_n400", 400, 9, 2026114259ULL},
        {"RandCubic_g9_n600", 600, 9, 2026115596ULL},
        {"RandCubic_g9_n800", 800, 9, 2026116933ULL},
        {"RandCubic_g11_n400", 400, 11, 2026118270ULL},
        {"RandCubic_g11_n600", 600, 11, 2026120941ULL},
        {"RandCubic_g11_n800", 800, 11, 2026123612ULL}
    };
    std::vector<Graph> rgraphs(rspecs.size());
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < (int)rspecs.size(); ++i) {
        rgraphs[i] = generate_random_cubic_high_girth(
            rspecs[i].name, rspecs[i].n, rspecs[i].g, rspecs[i].seed);
    }
    for (auto& g : rgraphs) {
        if (g.n > 0) graphs.push_back(std::move(g));
    }

    std::ofstream jf(out_json);
    jf << "{\n  \"mission\": \"Mission 2 — Branch 2B (Krivelevich DFS Chord Density & Cycle Spectrum)\",\n";
    jf << "  \"entries\": [\n";

    for (size_t idx = 0; idx < graphs.size(); ++idx) {
        const auto& g = graphs[idx];
        auto st = analyze_krivelevich(g);

        std::vector<int> p2_hits, p3_hits;
        for (int L : st.lens_posa) {
            if (is_pow2_ge4(L)) p2_hits.push_back(L);
            if (is_pow3_ge3(L)) p3_hits.push_back(L);
        }

        std::cout << "[MISSION2_B2B] " << g.name
                  << " n=" << g.n << " g=" << st.girth << " bip=" << (st.bip ? 1 : 0)
                  << " |P|=" << st.path_verts << "/" << g.n
                  << " chordFrac=" << rat_str(st.internal_chord_verts, st.internal_verts)
                  << " portFrac=" << rat_str(st.external_port_verts, st.internal_verts)
                  << " chords=" << st.num_chords
                  << " distinct(1c/2c/posa)=" << st.lens_1chord.size()
                  << "/" << st.lens_2chord.size() << "/" << st.lens_posa.size()
                  << " pow2_stage=" << st.first_pow2_stage << "(L=" << st.first_pow2_len << ",cnt=" << p2_hits.size() << ")"
                  << " pow3_stage=" << st.first_pow3_stage << "(L=" << st.first_pow3_len << ",cnt=" << p3_hits.size() << ")"
                  << std::endl;

        jf << "    {\n";
        jf << "      \"name\": \"" << g.name << "\",\n";
        jf << "      \"n\": " << g.n << ",\n";
        jf << "      \"m\": " << g.edges.size() << ",\n";
        jf << "      \"girth\": " << st.girth << ",\n";
        jf << "      \"bipartite\": " << (st.bip ? "true" : "false") << ",\n";
        jf << "      \"path_verts\": " << st.path_verts << ",\n";
        jf << "      \"path_ratio_exact\": \"" << rat_str(st.path_verts, g.n) << "\",\n";
        jf << "      \"internal_verts\": " << st.internal_verts << ",\n";
        jf << "      \"internal_chord_verts\": " << st.internal_chord_verts << ",\n";
        jf << "      \"external_port_verts\": " << st.external_port_verts << ",\n";
        jf << "      \"chord_frac_exact\": \"" << rat_str(st.internal_chord_verts, st.internal_verts) << "\",\n";
        jf << "      \"port_frac_exact\": \"" << rat_str(st.external_port_verts, st.internal_verts) << "\",\n";
        jf << "      \"num_chords\": " << st.num_chords << ",\n";
        jf << "      \"distinct_1chord\": " << st.lens_1chord.size() << ",\n";
        jf << "      \"distinct_2chord\": " << st.lens_2chord.size() << ",\n";
        jf << "      \"distinct_posa\": " << st.lens_posa.size() << ",\n";
        jf << "      \"posa_states\": " << st.posa_states << ",\n";
        jf << "      \"first_pow2_stage\": " << st.first_pow2_stage << ",\n";
        jf << "      \"first_pow2_len\": " << st.first_pow2_len << ",\n";
        jf << "      \"pow2_hits\": [";
        for (size_t i = 0; i < p2_hits.size(); ++i) { if (i) jf << ","; jf << p2_hits[i]; }
        jf << "],\n";
        jf << "      \"first_pow3_stage\": " << st.first_pow3_stage << ",\n";
        jf << "      \"first_pow3_len\": " << st.first_pow3_len << ",\n";
        jf << "      \"pow3_hits\": [";
        for (size_t i = 0; i < p3_hits.size(); ++i) { if (i) jf << ","; jf << p3_hits[i]; }
        jf << "]\n    }" << (idx + 1 < graphs.size() ? "," : "") << "\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    jf << "  ],\n  \"wall_sec\": " << sec << "\n}\n";
    std::cout << "MISSION2_DONE wall_sec=" << sec << std::endl;
    return 0;
}
