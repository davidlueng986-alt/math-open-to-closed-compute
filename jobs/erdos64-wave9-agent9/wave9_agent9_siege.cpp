#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <vector>

using namespace std;

struct CubicGraph {
    int n;
    vector<array<int, 3>> adj;
};

static int compute_girth(const CubicGraph &g) {
    int n = g.n;
    int best = n + 1;
    vector<int> dist(n), par(n), q(n);
    for (int s = 0; s < n; ++s) {
        fill(dist.begin(), dist.end(), -1);
        fill(par.begin(), par.end(), -1);
        int head = 0, tail = 0;
        dist[s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) break;
            for (int v : g.adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[tail++] = v;
                } else if (par[u] != v) {
                    best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
    }
    return best;
}

static bool has_cycle_from_root(const CubicGraph &g, int s, int L, bool transitive, uint64_t &nodes_budget) {
    int n = g.n;
    if (L > n) return false;
    vector<int> dist(n, -1), q(n);
    int head = 0, tail = 0;
    dist[s] = 0;
    q[tail++] = s;
    while (head < tail) {
        int u = q[head++];
        if (dist[u] >= L - 1) continue;
        for (int v : g.adj[u]) {
            if (!transitive && v <= s) continue;
            if (dist[v] == -1) {
                dist[v] = dist[u] + 1;
                q[tail++] = v;
            }
        }
    }
    vector<uint8_t> vis(n, 0);
    vis[s] = 1;
    auto dfs = [&](auto &&self, int u, int depth) -> bool {
        if (nodes_budget == 0) return false;
        --nodes_budget;
        if (depth == L - 1) {
            for (int v : g.adj[u]) if (v == s) return true;
            return false;
        }
        int rem = L - 1 - depth;
        for (int v : g.adj[u]) {
            if ((!transitive && v <= s) || vis[v]) continue;
            if (dist[v] == -1 || dist[v] > rem) continue;
            vis[v] = 1;
            if (self(self, v, depth + 1)) return true;
            vis[v] = 0;
            if (nodes_budget == 0) return false;
        }
        return false;
    };
    return dfs(dfs, s, 0);
}

static int find_shortest_pow2_cycle(const CubicGraph &g, bool transitive, int max_L = 64) {
    for (int L = 4; L <= min(max_L, g.n); L <<= 1) {
        if (transitive) {
            uint64_t budget = 50000000ULL;
            if (has_cycle_from_root(g, 0, L, true, budget)) return L;
        } else {
            for (int s = 0; s < g.n; ++s) {
                uint64_t budget = 20000000ULL;
                if (has_cycle_from_root(g, s, L, false, budget)) return L;
            }
        }
    }
    return -1;
}

struct Mat2 {
    int a, b, c, d;
    bool operator<(const Mat2 &o) const {
        if (a != o.a) return a < o.a;
        if (b != o.b) return b < o.b;
        if (c != o.c) return c < o.c;
        return d < o.d;
    }
    bool operator==(const Mat2 &o) const {
        return a == o.a && b == o.b && c == o.c && d == o.d;
    }
};

static Mat2 norm_psl(Mat2 m, int p) {
    m.a = (m.a % p + p) % p;
    m.b = (m.b % p + p) % p;
    m.c = (m.c % p + p) % p;
    m.d = (m.d % p + p) % p;
    Mat2 n = {(p - m.a) % p, (p - m.b) % p, (p - m.c) % p, (p - m.d) % p};
    return (n < m) ? n : m;
}

static Mat2 mul_psl(const Mat2 &x, const Mat2 &y, int p) {
    return norm_psl({
        (x.a * y.a + x.b * y.c) % p,
        (x.a * y.b + x.b * y.d) % p,
        (x.c * y.a + x.d * y.c) % p,
        (x.c * y.b + x.d * y.d) % p
    }, p);
}

static Mat2 inv_psl(const Mat2 &x, int p) {
    return norm_psl({x.d, (p - x.b) % p, (p - x.c) % p, x.a}, p);
}

static vector<Mat2> build_psl2(int p) {
    set<Mat2> elems;
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b)
            for (int c = 0; c < p; ++c)
                for (int d = 0; d < p; ++d) {
                    int det = (a * d - b * c) % p;
                    if (det == 1 || det == 1 - p) elems.insert(norm_psl({a, b, c, d}, p));
                }
    return vector<Mat2>(elems.begin(), elems.end());
}

static void run_psl2_siege(int p, int max_type1, int max_type2) {
    auto elems = build_psl2(p);
    int n = (int)elems.size();
    Mat2 id = norm_psl({1, 0, 0, 1}, p);
    map<Mat2, int> idx;
    for (int i = 0; i < n; ++i) idx[elems[i]] = i;

    vector<int> invs, non_invs, inv_idx(n);
    for (int i = 0; i < n; ++i) inv_idx[i] = idx[inv_psl(elems[i], p)];
    for (int i = 0; i < n; ++i) {
        if (elems[i] == id) continue;
        if (inv_idx[i] == i) invs.push_back(i);
        else if (i < inv_idx[i]) non_invs.push_back(i);
    }

    int b0 = invs[0];
    vector<int> mul_b0(n);
    for (int i = 0; i < n; ++i) mul_b0[i] = idx[mul_psl(elems[i], elems[b0], p)];

    atomic<int> tested1(0), tested2(0), counterexamples(0);
    map<int, int> girth_dist, pow2_dist;

    int lim1 = min((int)non_invs.size(), max_type1);
    #pragma omp parallel for schedule(dynamic)
    for (int k = 0; k < lim1; ++k) {
        int a = non_invs[(size_t)k * non_invs.size() / lim1];
        int ainv = inv_idx[a];
        CubicGraph g;
        g.n = n;
        g.adj.resize(n);
        for (int i = 0; i < n; ++i) {
            g.adj[i][0] = idx[mul_psl(elems[i], elems[a], p)];
            g.adj[i][1] = idx[mul_psl(elems[i], elems[ainv], p)];
            g.adj[i][2] = mul_b0[i];
        }
        vector<uint8_t> vis(n, 0);
        vector<int> q(n);
        int h = 0, t = 0; vis[0] = 1; q[t++] = 0;
        while (h < t) {
            int u = q[h++];
            for (int v : g.adj[u]) if (!vis[v]) { vis[v] = 1; q[t++] = v; }
        }
        if (t != n) continue;
        ++tested1;
        int gr = compute_girth(g);
        int pw = find_shortest_pow2_cycle(g, true, 64);
        #pragma omp critical
        {
            if (pw == -1) {
                ++counterexamples;
                cout << "[ALERT] PSL(2," << p << ") Type-I NO pow2<=64! girth=" << gr << "\n";
            } else {
                girth_dist[gr]++;
                pow2_dist[pw]++;
            }
        }
    }

    #pragma omp parallel for schedule(dynamic)
    for (int s_id = 0; s_id < max_type2; ++s_id) {
        mt19937 rng(10007 * p + s_id + 13);
        int b1 = invs[rng() % invs.size()];
        int b2 = invs[rng() % invs.size()];
        if (b1 == b0 || b2 == b0 || b1 == b2) continue;
        CubicGraph g;
        g.n = n;
        g.adj.resize(n);
        for (int i = 0; i < n; ++i) {
            g.adj[i][0] = mul_b0[i];
            g.adj[i][1] = idx[mul_psl(elems[i], elems[b1], p)];
            g.adj[i][2] = idx[mul_psl(elems[i], elems[b2], p)];
        }
        vector<uint8_t> vis(n, 0);
        vector<int> q(n);
        int h = 0, t = 0; vis[0] = 1; q[t++] = 0;
        while (h < t) {
            int u = q[h++];
            for (int v : g.adj[u]) if (!vis[v]) { vis[v] = 1; q[t++] = v; }
        }
        if (t != n) continue;
        ++tested2;
        int gr = compute_girth(g);
        int pw = find_shortest_pow2_cycle(g, true, 64);
        #pragma omp critical
        {
            if (pw == -1) {
                ++counterexamples;
                cout << "[ALERT] PSL(2," << p << ") Type-II NO pow2<=64! girth=" << gr << "\n";
            } else {
                girth_dist[gr]++;
                pow2_dist[pw]++;
            }
        }
    }

    cout << "PSL(2," << p << ") |G|=" << n
         << " | connected_TypeI=" << tested1.load() << " connected_TypeII=" << tested2.load()
         << " | counterexamples=" << counterexamples.load() << "\n";
    cout << "  girth_dist: ";
    for (auto &[k, v] : girth_dist) cout << k << ":" << v << " ";
    cout << "\n  min_pow2_dist: ";
    for (auto &[k, v] : pow2_dist) cout << k << ":" << v << " ";
    cout << "\n";
}

static int count_cycles_capped(const CubicGraph &g, int L, int cap) {
    int n = g.n;
    int total = 0;
    uint8_t vis[64];
    int dist[64], q[64];
    for (int s = 0; s < n && total < cap; ++s) {
        memset(dist, -1, sizeof(int) * n);
        int h = 0, t = 0;
        dist[s] = 0; q[t++] = s;
        while (h < t) {
            int u = q[h++];
            if (dist[u] >= L - 1) continue;
            for (int v : g.adj[u]) {
                if (v > s && dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    q[t++] = v;
                }
            }
        }
        memset(vis, 0, n);
        vis[s] = 1;
        uint64_t budget = 150000ULL;
        auto dfs = [&](auto &&self, int u, int d) -> void {
            if (total >= cap || budget == 0) return;
            --budget;
            if (d == L - 1) {
                for (int v : g.adj[u]) if (v == s) { ++total; return; }
                return;
            }
            int rem = L - 1 - d;
            for (int v : g.adj[u]) {
                if (v > s && !vis[v] && dist[v] != -1 && dist[v] <= rem) {
                    vis[v] = 1;
                    self(self, v, d + 1);
                    vis[v] = 0;
                    if (total >= cap || budget == 0) return;
                }
            }
        };
        dfs(dfs, s, 0);
    }
    return total;
}

static int evaluate_energy(const CubicGraph &g, int &c4, int &c8, int &c16, int &c32) {
    int n = g.n;
    c4 = 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            int cn = 0;
            for (int a : g.adj[u])
                for (int b : g.adj[v])
                    if (a == b) ++cn;
            if (cn >= 2) c4 += cn * (cn - 1) / 2;
        }
    }
    c4 /= 2;
    if (c4 > 0) { c8 = 99; c16 = 99; c32 = 99; return 10000 + 500 * c4; }

    c8 = count_cycles_capped(g, 8, 40) / 2;
    if (c8 > 0) { c16 = 99; c32 = 99; return 1000 + 40 * c8; }

    c16 = count_cycles_capped(g, 16, 60);
    c32 = count_cycles_capped(g, 32, 60);
    return 10 * c16 + 10 * c32;
}

static CubicGraph random_cubic(int n, mt19937 &rng) {
    CubicGraph g;
    g.n = n;
    g.adj.resize(n);
    while (true) {
        vector<int> stubs(3 * n);
        for (int i = 0; i < n; ++i) stubs[3*i] = stubs[3*i+1] = stubs[3*i+2] = i;
        shuffle(stubs.begin(), stubs.end(), rng);
        vector<vector<int>> tmp(n);
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            int u = stubs[i], v = stubs[i+1];
            if (u == v) { ok = false; break; }
            for (int x : tmp[u]) if (x == v) { ok = false; break; }
            if (!ok) break;
            tmp[u].push_back(v); tmp[v].push_back(u);
        }
        if (ok) {
            for (int i = 0; i < n; ++i) g.adj[i] = {tmp[i][0], tmp[i][1], tmp[i][2]};
            return g;
        }
    }
}

static bool try_2switch(CubicGraph &g, mt19937 &rng, int &u1, int &v1, int &u2, int &v2) {
    int n = g.n;
    u1 = rng() % n; v1 = g.adj[u1][rng() % 3];
    u2 = rng() % n; v2 = g.adj[u2][rng() % 3];
    if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) return false;
    auto has_edge = [&](int a, int b) {
        return g.adj[a][0] == b || g.adj[a][1] == b || g.adj[a][2] == b;
    };
    if (has_edge(u1, u2) || has_edge(v1, v2)) return false;
    auto rep = [&](int a, int oldb, int newb) {
        for (int k = 0; k < 3; ++k) if (g.adj[a][k] == oldb) { g.adj[a][k] = newb; return; }
    };
    rep(u1, v1, u2); rep(u2, v2, u1);
    rep(v1, u1, v2); rep(v2, u2, v1);
    return true;
}

static void undo_2switch(CubicGraph &g, int u1, int v1, int u2, int v2) {
    auto rep = [&](int a, int oldb, int newb) {
        for (int k = 0; k < 3; ++k) if (g.adj[a][k] == oldb) { g.adj[a][k] = newb; return; }
    };
    rep(u1, u2, v1); rep(u2, u1, v2);
    rep(v1, v2, u1); rep(v2, v1, u2);
}

static void run_cubic_hunter(int n, int restarts, int steps) {
    atomic<int> best_energy(1000000);
    atomic<int> best_c16(999), best_c32(999);
    atomic<int> c4c8_free_hits(0), counterexamples(0);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        mt19937 rng(20261128 + 1000 * n + r);
        CubicGraph g = random_cubic(n, rng);
        int c4, c8, c16, c32;
        int cur = evaluate_energy(g, c4, c8, c16, c32);
        for (int st = 0; st < steps; ++st) {
            if (cur == 0) {
                int pw = find_shortest_pow2_cycle(g, false, 64);
                if (pw == -1) {
                    ++counterexamples;
                    #pragma omp critical
                    {
                        cout << "[EXACT COUNTEREXAMPLE FOUND!!] n=" << n << " restart=" << r << "\n";
                        for (int i = 0; i < n; ++i)
                            cout << i << ": " << g.adj[i][0] << " " << g.adj[i][1] << " " << g.adj[i][2] << "\n";
                    }
                    break;
                }
            }
            int u1, v1, u2, v2;
            if (!try_2switch(g, rng, u1, v1, u2, v2)) continue;
            int nc4, nc8, nc16, nc32;
            int nxt = evaluate_energy(g, nc4, nc8, nc16, nc32);
            double temp = max(1.0, 100.0 * (1.0 - (double)st / steps));
            if (nxt <= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur - nxt) / temp)) {
                cur = nxt;
                if (nc4 == 0 && nc8 == 0) {
                    ++c4c8_free_hits;
                    int prev = best_energy.load();
                    if (cur < prev) {
                        best_energy.store(cur);
                        best_c16.store(nc16);
                        best_c32.store(nc32);
                    }
                } else {
                    int prev = best_energy.load();
                    while (cur < prev && !best_energy.compare_exchange_weak(prev, cur)) {}
                }
            } else {
                undo_2switch(g, u1, v1, u2, v2);
            }
        }
    }
    cout << "Cubic Hunter n=" << n << " | restarts=" << restarts << " steps=" << steps
         << " | best_energy=" << best_energy.load()
         << " (c16_cap=" << best_c16.load() << ", c32_cap=" << best_c32.load() << ")"
         << " | c4c8_free_hits=" << c4c8_free_hits.load()
         << " | exact_counterexamples=" << counterexamples.load() << "\n";
}

int main(int argc, char **argv) {
    int mode = (argc > 1) ? stoi(argv[1]) : 0;
    cout << "=== Wave 9 Agent 9: Erdos-64 Core-Wall Siege (OpenMP threads=" << omp_get_max_threads() << ") ===\n";
    if (mode == 0 || mode == 1) {
        run_psl2_siege(5, 100, 300);
        run_psl2_siege(7, 200, 300);
        run_psl2_siege(11, 300, 300);
        run_psl2_siege(13, 300, 300);
    }
    if (mode == 0 || mode == 2) {
        int restarts = (argc > 2) ? stoi(argv[2]) : 32;
        int steps = (argc > 3) ? stoi(argv[3]) : 2000;
        for (int n : {50, 52, 54, 56, 58, 60, 62}) {
            run_cubic_hunter(n, restarts, steps);
        }
    }
    return 0;
}
