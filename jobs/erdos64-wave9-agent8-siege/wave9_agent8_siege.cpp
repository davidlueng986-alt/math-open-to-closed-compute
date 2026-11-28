// Wave 9 Free Agent #8 (ERDOS-64): OpenMP C++20 Frontier Counterexample Hunt,
// Non-Nilpotent Cubic Expander Cayley Census (PSL(2,q)), and Index-2 Abelian Sharpness Verifier.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

struct CubicGraph {
    int n;
    vector<array<int, 3>> adj;
};

static inline bool has_edge(const CubicGraph& g, int u, int v) {
    return g.adj[u][0] == v || g.adj[u][1] == v || g.adj[u][2] == v;
}

static int compute_girth(const CubicGraph& g, bool vertex_transitive = false) {
    int n = g.n;
    int best = 1e9;
    int limit = vertex_transitive ? 1 : n;
    vector<int> dist(n), par(n), q;
    q.reserve(n);
    for (int s = 0; s < limit; ++s) {
        fill(dist.begin(), dist.end(), -1);
        fill(par.begin(), par.end(), -1);
        q.clear();
        dist[s] = 0;
        q.push_back(s);
        size_t head = 0;
        while (head < q.size()) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) continue;
            for (int v : g.adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q.push_back(v);
                } else if (par[u] != v) {
                    best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
    }
    return best;
}

static bool has_simple_cycle_len(const CubicGraph& g, int L, bool vertex_transitive = false, uint64_t node_cap = 5000000ULL) {
    int n = g.n;
    if (L > n || L < 3) return false;
    vector<int> dist(n), q;
    vector<uint8_t> vis(n, 0);
    q.reserve(n);
    int max_s = vertex_transitive ? 0 : (n - L);
    for (int s = 0; s <= max_s; ++s) {
        fill(dist.begin(), dist.end(), -1);
        q.clear();
        dist[s] = 0;
        q.push_back(s);
        size_t head = 0;
        int half = L / 2;
        while (head < q.size()) {
            int u = q[head++];
            if (dist[u] >= half) continue;
            for (int v : g.adj[u]) {
                if (!vertex_transitive && v < s) continue;
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    q.push_back(v);
                }
            }
        }
        struct Frame { int u; int d; int idx; };
        vector<Frame> st;
        st.reserve(L);
        vis[s] = 1;
        st.push_back({s, 0, 0});
        uint64_t nodes = 0;
        bool found = false;
        while (!st.empty()) {
            auto& f = st.back();
            if (f.idx == 3) {
                vis[f.u] = 0;
                st.pop_back();
                continue;
            }
            int v = g.adj[f.u][f.idx++];
            if (v == s) {
                if (f.d + 1 == L) { found = true; break; }
                continue;
            }
            if ((!vertex_transitive && v < s) || vis[v]) continue;
            if (f.d + 1 == L - 1) {
                if (has_edge(g, v, s)) { found = true; break; }
                continue;
            }
            int rem = L - (f.d + 1);
            if (dist[v] == -1 || dist[v] > rem) continue;
            if (++nodes > node_cap) break;
            vis[v] = 1;
            st.push_back({v, f.d + 1, 0});
        }
        for (auto& f : st) vis[f.u] = 0;
        if (found) return true;
    }
    return false;
}

static pair<int, int> count_c4_c8(const CubicGraph& g) {
    int n = g.n;
    int c4 = 0, c8 = 0;
    for (int u = 0; u < n; ++u) {
        for (int v : g.adj[u]) {
            for (int w : g.adj[v]) {
                if (w == u) continue;
                for (int x : g.adj[w]) {
                    if (x == v || x == u) continue;
                    if (has_edge(g, x, u)) c4++;
                }
            }
        }
    }
    c4 /= 8;
    if (c4 == 0) {
        vector<uint8_t> vis(n, 0);
        for (int s = 0; s < n && c8 < 50; ++s) {
            vis[s] = 1;
            auto dfs = [&](auto& self, int u, int d) -> void {
                if (c8 >= 50) return;
                if (d == 7) {
                    if (has_edge(g, u, s)) c8++;
                    return;
                }
                for (int v : g.adj[u]) {
                    if (v > s && !vis[v]) {
                        vis[v] = 1;
                        self(self, v, d + 1);
                        vis[v] = 0;
                    }
                }
            };
            dfs(dfs, s, 0);
            vis[s] = 0;
        }
        c8 /= 2;
    }
    return {c4, c8};
}

static void run_experiment_1() {
    cout << "=== EXPERIMENT 1: Index-2 Abelian Sharpness & Exhaustive B(Z_m; {0,u,v}) Census (m <= 55) ===\n";
    int total_tested = 0, no48_count = 0, all_have_4_8_16 = 0;
    int max_m = 55;
    #pragma omp parallel for schedule(dynamic) reduction(+:total_tested, no48_count, all_have_4_8_16)
    for (int m = 3; m <= max_m; ++m) {
        for (int u = 1; u < m; ++u) {
            for (int v = u + 1; v < m; ++v) {
                CubicGraph g;
                g.n = 2 * m;
                g.adj.resize(2 * m);
                for (int x = 0; x < m; ++x) {
                    int y0 = m + x;
                    int y1 = m + (x + u) % m;
                    int y2 = m + (x + v) % m;
                    g.adj[x] = {y0, y1, y2};
                    g.adj[m + x] = {x, (x - u + m) % m, (x - v + m) % m};
                }
                bool c4 = has_simple_cycle_len(g, 4, true);
                bool c8 = c4 ? false : has_simple_cycle_len(g, 8, true);
                bool c16 = (c4 || c8) ? false : has_simple_cycle_len(g, 16, true);
                total_tested++;
                if (c4 || c8 || c16) all_have_4_8_16++;
                if (!c4 && !c8) {
                    no48_count++;
                    if (m == 23 && u == 1 && v == 5) {
                        #pragma omp critical
                        cout << "  [SHARPNESS WITNESS] Dih(Z_23) shifts (0,1,5) [n=46]: C4=" << c4
                             << " C8=" << c8 << " C16=" << c16 << " girth=" << compute_girth(g, true) << "\n";
                    }
                    if (m == 29 && u == 1 && v == 7) {
                        #pragma omp critical
                        cout << "  [SHARPNESS WITNESS] Dih(Z_29) shifts (0,1,7) [n=58]: C4=" << c4
                             << " C8=" << c8 << " C16=" << c16 << " girth=" << compute_girth(g, true) << "\n";
                    }
                }
            }
        }
    }
    cout << "  Exhaustive B(Z_m; {0,u,v}) for 3 <= m <= " << max_m << ": total=" << total_tested
         << ", {4,8}-free=" << no48_count << ", satisfied {4,8,16}=" << all_have_4_8_16
         << "/" << total_tested << "\n\n";
}

struct Mat2 {
    int a, b, c, d;
    bool operator<(const Mat2& o) const { return tie(a, b, c, d) < tie(o.a, o.b, o.c, o.d); }
    bool operator==(const Mat2& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; }
};

static Mat2 canon_psl(int a, int b, int c, int d, int p) {
    a = (a % p + p) % p; b = (b % p + p) % p;
    c = (c % p + p) % p; d = (d % p + p) % p;
    Mat2 pos{a, b, c, d};
    Mat2 neg{(p - a) % p, (p - b) % p, (p - c) % p, (p - d) % p};
    return (pos < neg) ? pos : neg;
}
static Mat2 psl_mul(const Mat2& x, const Mat2& y, int p) {
    return canon_psl(x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
                     x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d, p);
}
static Mat2 psl_inv(const Mat2& x, int p) { return canon_psl(x.d, -x.b, -x.c, x.a, p); }
static int psl_ord(const Mat2& x, int p) {
    Mat2 I = canon_psl(1, 0, 0, 1, p), cur = x;
    int k = 1;
    while (!(cur == I)) { cur = psl_mul(cur, x, p); if (++k > p * p) return -1; }
    return k;
}

static void run_experiment_2() {
    cout << "=== EXPERIMENT 2: Non-Nilpotent Simple Cubic Cayley Expander Census (PSL(2,p), p in {5..19}) ===\n";
    vector<int> primes = {5, 7, 11, 13, 17, 19};
    for (int p : primes) {
        Mat2 I = canon_psl(1, 0, 0, 1, p);
        Mat2 S = canon_psl(0, p - 1, 1, 0, p);
        Mat2 T = canon_psl(1, 1, 0, 1, p);
        Mat2 Ti = psl_inv(T, p);
        map<Mat2, int> id;
        vector<Mat2> elems;
        id[I] = 0; elems.push_back(I);
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto& gen : {S, T, Ti}) {
                Mat2 nxt = psl_mul(elems[u], gen, p);
                if (!id.count(nxt)) {
                    int idx = (int)elems.size();
                    id[nxt] = idx; elems.push_back(nxt); q.push(idx);
                }
            }
        }
        int n = (int)elems.size();
        vector<Mat2> invols, a_cands;
        for (const auto& g : elems) {
            int o = psl_ord(g, p);
            if (o == 2) invols.push_back(g);
            else if (o == p || o == (p - 1) / 2 || o == (p + 1) / 2) {
                if ((int)a_cands.size() < 6) a_cands.push_back(g);
            }
        }
        int tested = 0, passed = 0, max_g = 0, no48 = 0, max_g_c16 = 0, max_g_c32 = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:tested, passed, no48, max_g_c16, max_g_c32) reduction(max:max_g)
        for (int bi = 0; bi < (int)invols.size(); ++bi) {
            Mat2 b = invols[bi];
            for (const auto& a : a_cands) {
                Mat2 ai = psl_inv(a, p);
                vector<uint8_t> seen(n, 0);
                vector<int> bfs; bfs.reserve(n);
                seen[0] = 1; bfs.push_back(0);
                array<Mat2, 3> gens = {a, ai, b};
                for (size_t h = 0; h < bfs.size(); ++h) {
                    int u = bfs[h];
                    for (const auto& s : gens) {
                        int v = id[psl_mul(elems[u], s, p)];
                        if (!seen[v]) { seen[v] = 1; bfs.push_back(v); }
                    }
                }
                if ((int)bfs.size() != n) continue;
                CubicGraph cg;
                cg.n = n; cg.adj.resize(n);
                for (int u = 0; u < n; ++u)
                    for (int k = 0; k < 3; ++k) cg.adj[u][k] = id[psl_mul(elems[u], gens[k], p)];
                int gr = compute_girth(cg, true);
                if (gr > max_g) max_g = gr;
                tested++;
                bool ok = has_simple_cycle_len(cg, 4, true) || has_simple_cycle_len(cg, 8, true);
                if (!ok) {
                    no48++;
                    if (has_simple_cycle_len(cg, 16, true)) { ok = true; max_g_c16++; }
                    else if (has_simple_cycle_len(cg, 32, true)) { ok = true; max_g_c32++; }
                }
                if (ok) passed++;
            }
        }
        cout << "  PSL(2," << p << ") [order=" << n << "]: tested=" << tested
             << ", max_girth=" << max_g << ", {4,8}-free=" << no48
             << " (C16=" << max_g_c16 << ", C32=" << max_g_c32 << "), passed=" << passed << "/" << tested << "\n";
    }
    cout << "\n";
}

static CubicGraph random_cubic_graph(int n, mt19937_64& rng) {
    vector<int> stubs(3 * n);
    for (int i = 0; i < n; ++i) { stubs[3 * i] = i; stubs[3 * i + 1] = i; stubs[3 * i + 2] = i; }
    CubicGraph g; g.n = n; g.adj.resize(n);
    while (true) {
        shuffle(stubs.begin(), stubs.end(), rng);
        vector<int> deg(n, 0);
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v) { ok = false; break; }
            for (int k = 0; k < deg[u]; ++k) if (g.adj[u][k] == v) { ok = false; break; }
            if (!ok) break;
            g.adj[u][deg[u]++] = v;
            g.adj[v][deg[v]++] = u;
        }
        if (ok) return g;
    }
}

static bool do_2switch(CubicGraph& g, int u, int v, int x, int y) {
    if (u == x || u == y || v == x || v == y) return false;
    if (has_edge(g, u, x) || has_edge(g, v, y)) return false;
    for (int k = 0; k < 3; ++k) if (g.adj[u][k] == v) { g.adj[u][k] = x; break; }
    for (int k = 0; k < 3; ++k) if (g.adj[v][k] == u) { g.adj[v][k] = y; break; }
    for (int k = 0; k < 3; ++k) if (g.adj[x][k] == y) { g.adj[x][k] = u; break; }
    for (int k = 0; k < 3; ++k) if (g.adj[y][k] == x) { g.adj[y][k] = v; break; }
    return true;
}

static void run_experiment_3(int restarts_per_n, int steps_per_restart) {
    cout << "=== EXPERIMENT 3: Frontier Counterexample Hunt (n in {50,52,54,56,58,60,62}, avoiding C4,C8,C16,C32) ===\n";
    vector<int> ns = {50, 52, 54, 56, 58, 60, 62};
    for (int n : ns) {
        int found_no48 = 0, found_no4816 = 0, found_counterexample = 0, best_girth = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:found_no48, found_no4816, found_counterexample) reduction(max:best_girth)
        for (int r = 0; r < restarts_per_n; ++r) {
            mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ ((uint64_t)n << 32) ^ (uint64_t)r);
            CubicGraph g = random_cubic_graph(n, rng);
            auto [c4, c8] = count_c4_c8(g);
            int cur_score = c4 * 100 + c8;
            for (int step = 0; step < steps_per_restart && cur_score > 0; ++step) {
                int u = rng() % n, v = g.adj[u][rng() % 3];
                int x = rng() % n, y = g.adj[x][rng() % 3];
                if (!do_2switch(g, u, v, x, y)) continue;
                auto [nc4, nc8] = count_c4_c8(g);
                int nscore = nc4 * 100 + nc8;
                if (nscore <= cur_score || (rng() % 100 < 2)) cur_score = nscore;
                else do_2switch(g, u, x, v, y);
            }
            if (cur_score == 0) {
                found_no48++;
                int gr = compute_girth(g, false);
                if (gr > best_girth) best_girth = gr;
                if (!has_simple_cycle_len(g, 16, false, 2000000ULL)) {
                    found_no4816++;
                    if (!has_simple_cycle_len(g, 32, false, 2000000ULL)) {
                        found_counterexample++;
                        #pragma omp critical
                        cout << "  !!! POTENTIAL COUNTEREXAMPLE FOUND AT n=" << n << " !!!\n";
                    }
                }
            }
        }
        cout << "  n=" << n << " (" << restarts_per_n << " restarts x " << steps_per_restart
             << " steps): {4,8}-free=" << found_no48 << " (max_girth=" << best_girth
             << "), {4,8,16}-free=" << found_no4816 << ", {4,8,16,32}-free=" << found_counterexample << "\n";
    }
    cout << "\n";
}

int main(int argc, char** argv) {
    int restarts = 200, steps = 2000;
    if (argc >= 3) { restarts = stoi(argv[1]); steps = stoi(argv[2]); }
    auto t0 = chrono::steady_clock::now();
    cout << "Wave 9 Agent 8 — ERDOS-64 OpenMP C++20 Siege (threads=" << omp_get_max_threads() << ")\n\n";
    run_experiment_1();
    run_experiment_2();
    run_experiment_3(restarts, steps);
    auto t1 = chrono::steady_clock::now();
    cout << "Total wall time: " << chrono::duration<double>(t1 - t0).count() << " s\n";
    return 0;
}
