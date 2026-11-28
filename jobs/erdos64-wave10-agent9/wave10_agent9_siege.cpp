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

static bool is_simple_cubic(const CubicGraph &g) {
    int n = g.n;
    for (int u = 0; u < n; ++u) {
        int a = g.adj[u][0], b = g.adj[u][1], c = g.adj[u][2];
        if (a < 0 || a >= n || b < 0 || b >= n || c < 0 || c >= n) return false;
        if (a == u || b == u || c == u) return false;
        if (a == b || a == c || b == c) return false;
        for (int v : g.adj[u]) {
            bool back = (g.adj[v][0] == u || g.adj[v][1] == u || g.adj[v][2] == u);
            if (!back) return false;
        }
    }
    return true;
}

static bool is_connected(const CubicGraph &g) {
    int n = g.n;
    vector<uint8_t> vis(n, 0);
    vector<int> q(n);
    int h = 0, t = 0;
    vis[0] = 1; q[t++] = 0;
    while (h < t) {
        int u = q[h++];
        for (int v : g.adj[u]) {
            if (!vis[v]) { vis[v] = 1; q[t++] = v; }
        }
    }
    return t == n;
}

static int compute_girth(const CubicGraph &g, bool transitive = false) {
    int n = g.n;
    int best = n + 1;
    vector<int> dist(n), par(n), q(n);
    int lim = transitive ? 1 : n;
    for (int s = 0; s < lim; ++s) {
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

static bool has_cycle_from_root(const CubicGraph &g, int s, int L, bool transitive, uint64_t &budget) {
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
        if (budget == 0) return false;
        --budget;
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
            if (budget == 0) return false;
        }
        return false;
    };
    return dfs(dfs, s, 0);
}

static int find_shortest_pow2_cycle(const CubicGraph &g, bool transitive, int max_L = 64) {
    for (int L = 4; L <= min(max_L, g.n); L <<= 1) {
        if (transitive) {
            uint64_t budget = 60000000ULL;
            if (has_cycle_from_root(g, 0, L, true, budget)) return L;
        } else {
            for (int s = 0; s < g.n; ++s) {
                uint64_t budget = 25000000ULL;
                if (has_cycle_from_root(g, s, L, false, budget)) return L;
            }
        }
    }
    return -1;
}

struct Mat2 {
    int a, b, c, d;
};

static inline Mat2 inv_m(Mat2 x, int p) {
    return {x.d, (p - x.b) % p, (p - x.c) % p, x.a};
}

static inline int vec_idx(int x, int y, int p, const vector<int> &vmap) {
    x = (x % p + p) % p;
    y = (y % p + p) % p;
    return vmap[x * p + y];
}

static void run_psl2_schreier_siege(int p, int samples_t1, int samples_t2) {
    vector<pair<int,int>> verts;
    vector<int> vmap(p * p, -1);
    for (int x = 0; x < p; ++x) {
        for (int y = 0; y < p; ++y) {
            if (x == 0 && y == 0) continue;
            int nx = (p - x) % p, ny = (p - y) % p;
            if (x < nx || (x == nx && y < ny)) {
                int id = (int)verts.size();
                verts.push_back({x, y});
                vmap[x * p + y] = id;
                vmap[nx * p + ny] = id;
            }
        }
    }
    int n = (int)verts.size();

    vector<Mat2> invs, non_invs;
    for (int a = 0; a < p; ++a) {
        for (int b = 0; b < p; ++b) {
            for (int c = 0; c < p; ++c) {
                for (int d = 0; d < p; ++d) {
                    int det = (a * d - b * c) % p;
                    if (det < 0) det += p;
                    if (det != 1) continue;
                    if (a > (p - a) % p) continue;
                    if (a == (p - a) % p && b > (p - b) % p) continue;
                    if (a == (p - a) % p && b == (p - b) % p && c > (p - c) % p) continue;
                    if ((a == 1 && b == 0 && c == 0 && d == 1)) continue;
                    if ((a + d) % p == 0) invs.push_back({a, b, c, d});
                    else non_invs.push_back({a, b, c, d});
                }
            }
        }
    }

    vector<Mat2> fp_free_invs;
    for (auto &m : invs) {
        bool ok = true;
        for (int i = 0; i < n; ++i) {
            int x = verts[i].first, y = verts[i].second;
            int j = vec_idx(m.a * x + m.b * y, m.c * x + m.d * y, p, vmap);
            if (j == i) { ok = false; break; }
        }
        if (ok) fp_free_invs.push_back(m);
    }

    atomic<int> tested1(0), tested2(0), alerts(0);
    map<int, int> girth_dist, pow2_dist;

    if (!fp_free_invs.empty()) {
        #pragma omp parallel for schedule(dynamic)
        for (int s_id = 0; s_id < samples_t1; ++s_id) {
            mt19937 rng(910007 * p + s_id + 1);
            Mat2 b = fp_free_invs[rng() % fp_free_invs.size()];
            Mat2 a = non_invs[rng() % non_invs.size()];
            Mat2 ai = inv_m(a, p);
            CubicGraph g; g.n = n; g.adj.resize(n);
            for (int i = 0; i < n; ++i) {
                int x = verts[i].first, y = verts[i].second;
                g.adj[i][0] = vec_idx(a.a*x + a.b*y, a.c*x + a.d*y, p, vmap);
                g.adj[i][1] = vec_idx(ai.a*x + ai.b*y, ai.c*x + ai.d*y, p, vmap);
                g.adj[i][2] = vec_idx(b.a*x + b.b*y, b.c*x + b.d*y, p, vmap);
            }
            if (!is_simple_cubic(g) || !is_connected(g)) continue;
            ++tested1;
            int gr = compute_girth(g, false);
            int pw = find_shortest_pow2_cycle(g, false, 64);
            #pragma omp critical
            {
                if (pw == -1) {
                    ++alerts;
                    cout << "[ALERT] PSL2(" << p << ") Schreier TypeI NO pow2<=64! n=" << n << " girth=" << gr << "\n";
                } else {
                    girth_dist[gr]++;
                    pow2_dist[pw]++;
                }
            }
        }

        #pragma omp parallel for schedule(dynamic)
        for (int s_id = 0; s_id < samples_t2; ++s_id) {
            mt19937 rng(920007 * p + s_id + 1);
            Mat2 b0 = fp_free_invs[rng() % fp_free_invs.size()];
            Mat2 b1 = fp_free_invs[rng() % fp_free_invs.size()];
            Mat2 b2 = fp_free_invs[rng() % fp_free_invs.size()];
            CubicGraph g; g.n = n; g.adj.resize(n);
            for (int i = 0; i < n; ++i) {
                int x = verts[i].first, y = verts[i].second;
                g.adj[i][0] = vec_idx(b0.a*x + b0.b*y, b0.c*x + b0.d*y, p, vmap);
                g.adj[i][1] = vec_idx(b1.a*x + b1.b*y, b1.c*x + b1.d*y, p, vmap);
                g.adj[i][2] = vec_idx(b2.a*x + b2.b*y, b2.c*x + b2.d*y, p, vmap);
            }
            if (!is_simple_cubic(g) || !is_connected(g)) continue;
            ++tested2;
            int gr = compute_girth(g, false);
            int pw = find_shortest_pow2_cycle(g, false, 64);
            #pragma omp critical
            {
                if (pw == -1) {
                    ++alerts;
                    cout << "[ALERT] PSL2(" << p << ") Schreier TypeII NO pow2<=64! n=" << n << " girth=" << gr << "\n";
                } else {
                    girth_dist[gr]++;
                    pow2_dist[pw]++;
                }
            }
        }
    }

    cout << "PSL2(" << p << ") Non-Cayley Schreier n=" << n
         << " | fp_free_invs=" << fp_free_invs.size()
         << " | tested_T1=" << tested1.load() << " tested_T2=" << tested2.load()
         << " | alerts=" << alerts.load() << "\n";
    if (tested1.load() + tested2.load() > 0) {
        cout << "  girth_dist: ";
        for (auto &[k, v] : girth_dist) cout << k << ":" << v << " ";
        cout << "\n  min_pow2_dist: ";
        for (auto &[k, v] : pow2_dist) cout << k << ":" << v << " ";
        cout << "\n";
    }
}

static void run_perm_group_siege(int deg, bool alternating, int samples_t1, int samples_t2) {
    vector<vector<int>> elems;
    vector<int> p(deg);
    iota(p.begin(), p.end(), 0);
    do {
        if (alternating) {
            int inv = 0;
            for (int i = 0; i < deg; ++i)
                for (int j = i + 1; j < deg; ++j)
                    if (p[i] > p[j]) ++inv;
            if (inv % 2 != 0) continue;
        }
        elems.push_back(p);
    } while (next_permutation(p.begin(), p.end()));

    int n = (int)elems.size();
    map<vector<int>, int> idx;
    for (int i = 0; i < n; ++i) idx[elems[i]] = i;

    auto mul_p = [&](const vector<int> &a, const vector<int> &b) {
        vector<int> r(deg);
        for (int i = 0; i < deg; ++i) r[i] = a[b[i]];
        return r;
    };
    auto inv_p = [&](const vector<int> &a) {
        vector<int> r(deg);
        for (int i = 0; i < deg; ++i) r[a[i]] = i;
        return r;
    };

    vector<int> inv_idx(n), invs, non_invs;
    for (int i = 0; i < n; ++i) inv_idx[i] = idx[inv_p(elems[i])];
    for (int i = 1; i < n; ++i) {
        if (inv_idx[i] == i) invs.push_back(i);
        else if (i < inv_idx[i]) non_invs.push_back(i);
    }

    atomic<int> tested1(0), tested2(0), alerts(0);
    map<int, int> girth_dist, pow2_dist;

    #pragma omp parallel for schedule(dynamic)
    for (int s_id = 0; s_id < samples_t1; ++s_id) {
        mt19937 rng(710000 + deg * 1000 + (alternating ? 500 : 0) + s_id);
        int a = non_invs[rng() % non_invs.size()];
        int ai = inv_idx[a];
        int b = invs[rng() % invs.size()];
        CubicGraph g; g.n = n; g.adj.resize(n);
        for (int i = 0; i < n; ++i) {
            g.adj[i][0] = idx[mul_p(elems[i], elems[a])];
            g.adj[i][1] = idx[mul_p(elems[i], elems[ai])];
            g.adj[i][2] = idx[mul_p(elems[i], elems[b])];
        }
        if (!is_connected(g)) continue;
        ++tested1;
        int gr = compute_girth(g, true);
        int pw = find_shortest_pow2_cycle(g, true, 64);
        #pragma omp critical
        {
            if (pw == -1) {
                ++alerts;
                cout << "[ALERT] " << (alternating ? "A_" : "S_") << deg << " TypeI NO pow2<=64! girth=" << gr << "\n";
            } else {
                girth_dist[gr]++;
                pow2_dist[pw]++;
            }
        }
    }

    #pragma omp parallel for schedule(dynamic)
    for (int s_id = 0; s_id < samples_t2; ++s_id) {
        mt19937 rng(720000 + deg * 1000 + (alternating ? 500 : 0) + s_id);
        int b0 = invs[rng() % invs.size()];
        int b1 = invs[rng() % invs.size()];
        int b2 = invs[rng() % invs.size()];
        if (b0 == b1 || b0 == b2 || b1 == b2) continue;
        CubicGraph g; g.n = n; g.adj.resize(n);
        for (int i = 0; i < n; ++i) {
            g.adj[i][0] = idx[mul_p(elems[i], elems[b0])];
            g.adj[i][1] = idx[mul_p(elems[i], elems[b1])];
            g.adj[i][2] = idx[mul_p(elems[i], elems[b2])];
        }
        if (!is_connected(g)) continue;
        ++tested2;
        int gr = compute_girth(g, true);
        int pw = find_shortest_pow2_cycle(g, true, 64);
        #pragma omp critical
        {
            if (pw == -1) {
                ++alerts;
                cout << "[ALERT] " << (alternating ? "A_" : "S_") << deg << " TypeII NO pow2<=64! girth=" << gr << "\n";
            } else {
                girth_dist[gr]++;
                pow2_dist[pw]++;
            }
        }
    }

    cout << (alternating ? "A_" : "S_") << deg << " (|G|=" << n << ")"
         << " | tested_T1=" << tested1.load() << " tested_T2=" << tested2.load()
         << " | alerts=" << alerts.load() << "\n";
    cout << "  girth_dist: ";
    for (auto &[k, v] : girth_dist) cout << k << ":" << v << " ";
    cout << "\n  min_pow2_dist: ";
    for (auto &[k, v] : pow2_dist) cout << k << ":" << v << " ";
    cout << "\n";
}

static int count_cycles_capped(const CubicGraph &g, int L, int cap) {
    int n = g.n;
    int total = 0;
    uint8_t vis[72];
    int dist[72], q[72];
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
    CubicGraph g; g.n = n; g.adj.resize(n);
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
        mt19937 rng(20261128 + 10009 * n + r);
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
    cout << "Cubic SA Hunter n=" << n << " | restarts=" << restarts << " steps=" << steps
         << " | best_energy=" << best_energy.load()
         << " (c16_cap=" << best_c16.load() << ", c32_cap=" << best_c32.load() << ")"
         << " | c4c8_free_hits=" << c4c8_free_hits.load()
         << " | exact_counterexamples=" << counterexamples.load() << "\n";
}

int main(int argc, char **argv) {
    int mode = (argc > 1) ? stoi(argv[1]) : 0;
    cout << "=== Wave 10 Agent 9: Erdos-64 Non-Cayley Schreier + A_n/S_n + Cubic SA Siege (OpenMP threads="
         << omp_get_max_threads() << ") ===\n";
    if (mode == 0 || mode == 1) {
        int s1 = (argc > 2) ? stoi(argv[2]) : 600;
        int s2 = (argc > 3) ? stoi(argv[3]) : 600;
        for (int p : {11, 13, 17, 19, 23, 29, 31, 37}) {
            run_psl2_schreier_siege(p, s1, s2);
        }
    }
    if (mode == 0 || mode == 2) {
        int s1 = (argc > 2) ? stoi(argv[2]) : 600;
        int s2 = (argc > 3) ? stoi(argv[3]) : 600;
        run_perm_group_siege(5, false, s1, s2);
        run_perm_group_siege(6, true,  s1, s2);
        run_perm_group_siege(6, false, s1, s2);
    }
    if (mode == 0 || mode == 3) {
        int restarts = (argc > 4) ? stoi(argv[4]) : 64;
        int steps = (argc > 5) ? stoi(argv[5]) : 5000;
        for (int n : {50, 52, 54, 56, 58, 60, 62, 64, 66}) {
            run_cubic_hunter(n, restarts, steps);
        }
    }
    return 0;
}
