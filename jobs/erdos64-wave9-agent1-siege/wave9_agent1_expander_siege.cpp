// Wave 9 Free Agent #1 (wave9_agent1) — Non-Solvable Cubic Expander & Non-Abelian Voltage-Lift Siege
// Expands the computational frontier on the exact remaining wall of Erdos Problem #64:
//   Exp 1: PSL(2, p) cubic Cayley expanders (p in {5, 7, 11, 13, 17, 19}; both {t,s,s^-1} and 3-involution)
//   Exp 2: Non-abelian voltage lifts (S_3, A_4, D_5) of K_{3,3}, Petersen, Heawood
//   Exp 3: Multi-start OpenMP cubic counterexample hunt at n in {50, 52, 54, 56, 58, 60}
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

struct Graph {
    int n;
    std::vector<std::vector<int>> adj;
};

int girth_from_v(const Graph& G, int start) {
    std::vector<int> dist(G.n, -1), parent(G.n, -1);
    std::queue<int> q;
    dist[start] = 0;
    q.push(start);
    int best = 1e9;
    while (!q.empty()) {
        int u = q.front(); q.pop();
        if (2 * dist[u] + 1 >= best) continue;
        for (int w : G.adj[u]) {
            if (dist[w] == -1) {
                dist[w] = dist[u] + 1;
                parent[w] = u;
                q.push(w);
            } else if (parent[u] != w) {
                best = std::min(best, dist[u] + dist[w] + 1);
            }
        }
    }
    return best;
}

int graph_girth(const Graph& G, bool vertex_transitive) {
    if (vertex_transitive) return girth_from_v(G, 0);
    int best = 1e9;
    for (int v = 0; v < G.n; ++v) best = std::min(best, girth_from_v(G, v));
    return best;
}

bool is_connected(const Graph& G) {
    if (G.n == 0) return true;
    std::vector<uint8_t> vis(G.n, 0);
    std::queue<int> q;
    vis[0] = 1; q.push(0);
    int cnt = 1;
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (int w : G.adj[u]) {
            if (!vis[w]) { vis[w] = 1; cnt++; q.push(w); }
        }
    }
    return cnt == G.n;
}

bool has_cycle_len_from(const Graph& G, int start, int L, int min_v, int max_nodes = 2000000) {
    if (L < 3 || L > G.n) return false;
    std::vector<int> dist(G.n, -1);
    std::queue<int> q;
    dist[start] = 0;
    q.push(start);
    int max_d = L / 2;
    while (!q.empty()) {
        int u = q.front(); q.pop();
        if (dist[u] >= max_d) continue;
        for (int w : G.adj[u]) {
            if (w >= min_v && dist[w] == -1) {
                dist[w] = dist[u] + 1;
                q.push(w);
            }
        }
    }
    std::vector<uint8_t> vis(G.n, 0);
    vis[start] = 1;
    int nodes = 0;
    auto dfs = [&](auto&& self, int u, int depth) -> bool {
        if (++nodes > max_nodes) return false;
        int rem = L - depth;
        if (rem == 1) {
            for (int w : G.adj[u]) if (w == start) return true;
            return false;
        }
        if (dist[u] == -1 || dist[u] > rem) return false;
        for (int w : G.adj[u]) {
            if (w >= min_v && !vis[w] && dist[w] != -1 && dist[w] <= rem - 1) {
                vis[w] = 1;
                if (self(self, w, depth + 1)) return true;
                vis[w] = 0;
            }
        }
        return false;
    };
    for (int w : G.adj[start]) {
        if (w >= min_v) {
            vis[w] = 1;
            if (dfs(dfs, w, 1)) return true;
            vis[w] = 0;
        }
    }
    return false;
}

int min_pow2_cycle(const Graph& G, bool vertex_transitive, int max_L = 64) {
    for (int L = 4; L <= max_L && L <= G.n; L *= 2) {
        if (vertex_transitive) {
            if (has_cycle_len_from(G, 0, L, 0, 4000000)) return L;
        } else {
            for (int v = 0; v < G.n; ++v) {
                if (has_cycle_len_from(G, v, L, v, 400000)) return L;
            }
        }
    }
    return 0;
}

// ==================== EXP 1: PSL(2, p) Cubic Cayley Expanders ====================
struct Mat2 {
    int a, b, c, d;
    bool operator<(const Mat2& o) const {
        if (a != o.a) return a < o.a;
        if (b != o.b) return b < o.b;
        if (c != o.c) return c < o.c;
        return d < o.d;
    }
    bool operator==(const Mat2& o) const {
        return a == o.a && b == o.b && c == o.c && d == o.d;
    }
};

inline Mat2 norm_psl(Mat2 m, int p) {
    m.a = (m.a % p + p) % p;
    m.b = (m.b % p + p) % p;
    m.c = (m.c % p + p) % p;
    m.d = (m.d % p + p) % p;
    Mat2 neg{(p - m.a) % p, (p - m.b) % p, (p - m.c) % p, (p - m.d) % p};
    return (neg < m) ? neg : m;
}
inline Mat2 mul_psl(const Mat2& x, const Mat2& y, int p) {
    return norm_psl({x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
                     x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d}, p);
}
inline Mat2 inv_psl(const Mat2& x, int p) {
    return norm_psl({x.d, -x.b, -x.c, x.a}, p);
}

void run_psl2_siege(int p, bool include_3inv, int max_3inv_pairs = 2000) {
    std::vector<Mat2> elems;
    std::set<Mat2> seen;
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b)
            for (int c = 0; c < p; ++c)
                for (int d = 0; d < p; ++d)
                    if (((a*d - b*c) % p + p) % p == 1) {
                        Mat2 m = norm_psl({a, b, c, d}, p);
                        if (seen.insert(m).second) elems.push_back(m);
                    }
    int N = (int)elems.size();
    std::map<Mat2, int> id;
    for (int i = 0; i < N; ++i) id[elems[i]] = i;
    Mat2 I = norm_psl({1, 0, 0, 1}, p);
    int idI = id[I];

    std::vector<int> invs;
    for (int i = 0; i < N; ++i) {
        if (i != idI && mul_psl(elems[i], elems[i], p) == I) invs.push_back(i);
    }
    int t_idx = invs[0];
    Mat2 t = elems[t_idx];

    std::atomic<int> checked_A{0}, max_g_A{0}, max_p2_A{0}, count_ge32_A{0}, alerts_A{0};
    #pragma omp parallel for schedule(dynamic, 4)
    for (int si = 0; si < N; ++si) {
        if (si == idI || si == t_idx) continue;
        Mat2 s = elems[si];
        Mat2 sinv = inv_psl(s, p);
        if (s == sinv || sinv < s) continue;
        Mat2 gens[3] = {t, s, sinv};
        std::vector<int> vis(N, -1);
        std::vector<int> order;
        order.reserve(N);
        vis[idI] = 0; order.push_back(idI);
        for (size_t qi = 0; qi < order.size(); ++qi) {
            int u = order[qi];
            for (int g = 0; g < 3; ++g) {
                int v = id[mul_psl(elems[u], gens[g], p)];
                if (vis[v] == -1) { vis[v] = (int)order.size(); order.push_back(v); }
            }
        }
        if ((int)order.size() != N) continue;
        checked_A++;
        Graph G; G.n = N; G.adj.resize(N);
        for (int i = 0; i < N; ++i) {
            int u = order[i];
            for (int g = 0; g < 3; ++g) G.adj[i].push_back(vis[id[mul_psl(elems[u], gens[g], p)]]);
        }
        int g = girth_from_v(G, 0);
        int p2 = min_pow2_cycle(G, true, 64);
        int cur_g = max_g_A.load();
        while (g > cur_g && !max_g_A.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2_A.load();
        while (p2 > cur_p2 && !max_p2_A.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 32) count_ge32_A++;
        if (p2 == 0) {
            alerts_A++;
            #pragma omp critical
            std::cout << "  ALERT [PSL(2," << p << ") {t,s,s^-1}] s=(" << s.a << "," << s.b << "," << s.c << "," << s.d
                      << ") N=" << N << " girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP1 PSL(2," << p << ") |G|=" << N << " {t,s,s^-1}: checked=" << checked_A.load()
              << " max_girth=" << max_g_A.load() << " max_min_pow2=" << max_p2_A.load()
              << " count_ge32=" << count_ge32_A.load() << " alerts=" << alerts_A.load() << "\n";

    if (!include_3inv) return;
    std::vector<std::pair<int,int>> pairs;
    int ni = (int)invs.size();
    for (int bi = 1; bi < ni; ++bi)
        for (int ci = bi + 1; ci < ni; ++ci)
            pairs.push_back({invs[bi], invs[ci]});
    if ((int)pairs.size() > max_3inv_pairs) pairs.resize(max_3inv_pairs);

    std::atomic<int> checked_B{0}, max_g_B{0}, max_p2_B{0}, count_ge32_B{0}, alerts_B{0};
    #pragma omp parallel for schedule(dynamic, 4)
    for (int pi = 0; pi < (int)pairs.size(); ++pi) {
        Mat2 b = elems[pairs[pi].first];
        Mat2 c = elems[pairs[pi].second];
        Mat2 gens[3] = {t, b, c};
        std::vector<int> vis(N, -1);
        std::vector<int> order;
        order.reserve(N);
        vis[idI] = 0; order.push_back(idI);
        for (size_t qi = 0; qi < order.size(); ++qi) {
            int u = order[qi];
            for (int g = 0; g < 3; ++g) {
                int v = id[mul_psl(elems[u], gens[g], p)];
                if (vis[v] == -1) { vis[v] = (int)order.size(); order.push_back(v); }
            }
        }
        if ((int)order.size() != N) continue;
        checked_B++;
        Graph G; G.n = N; G.adj.resize(N);
        for (int i = 0; i < N; ++i) {
            int u = order[i];
            for (int g = 0; g < 3; ++g) G.adj[i].push_back(vis[id[mul_psl(elems[u], gens[g], p)]]);
        }
        int g = girth_from_v(G, 0);
        int p2 = min_pow2_cycle(G, true, 64);
        int cur_g = max_g_B.load();
        while (g > cur_g && !max_g_B.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2_B.load();
        while (p2 > cur_p2 && !max_p2_B.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 32) count_ge32_B++;
        if (p2 == 0) {
            alerts_B++;
            #pragma omp critical
            std::cout << "  ALERT [PSL(2," << p << ") 3-inv] girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP1 PSL(2," << p << ") |G|=" << N << " 3-inv: checked=" << checked_B.load()
              << " max_girth=" << max_g_B.load() << " max_min_pow2=" << max_p2_B.load()
              << " count_ge32=" << count_ge32_B.load() << " alerts=" << alerts_B.load() << "\n";
}

// ==================== EXP 2: Non-Abelian Voltage Lifts (S_3, A_4, D_5) ====================
struct FiniteGroup {
    std::string name;
    int ord;
    std::vector<std::vector<int>> mul;
    std::vector<int> inv;
};

FiniteGroup make_Sn(int n, bool alternating) {
    std::vector<std::vector<int>> perms;
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 0);
    do {
        if (alternating) {
            int invs = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (p[i] > p[j]) invs++;
            if (invs % 2 != 0) continue;
        }
        perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    int ord = (int)perms.size();
    std::map<std::vector<int>, int> idx;
    for (int i = 0; i < ord; ++i) idx[perms[i]] = i;
    FiniteGroup G;
    G.name = (alternating ? "A_" : "S_") + std::to_string(n);
    G.ord = ord;
    G.mul.assign(ord, std::vector<int>(ord));
    G.inv.assign(ord, 0);
    for (int i = 0; i < ord; ++i) {
        for (int j = 0; j < ord; ++j) {
            std::vector<int> c(n);
            for (int k = 0; k < n; ++k) c[k] = perms[i][perms[j][k]];
            G.mul[i][j] = idx[c];
        }
        std::vector<int> iv(n);
        for (int k = 0; k < n; ++k) iv[perms[i][k]] = k;
        G.inv[i] = idx[iv];
    }
    return G;
}

FiniteGroup make_Dn(int m) {
    int ord = 2 * m;
    FiniteGroup G;
    G.name = "D_" + std::to_string(m);
    G.ord = ord;
    G.mul.assign(ord, std::vector<int>(ord));
    G.inv.assign(ord, 0);
    for (int r1 = 0; r1 < m; ++r1) for (int s1 = 0; s1 < 2; ++s1) {
        int i = 2 * r1 + s1;
        for (int r2 = 0; r2 < m; ++r2) for (int s2 = 0; s2 < 2; ++s2) {
            int j = 2 * r2 + s2;
            int r = (s1 == 0) ? (r1 + r2) % m : (r1 - r2 + m) % m;
            int s = s1 ^ s2;
            G.mul[i][j] = 2 * r + s;
        }
        int ri = (s1 == 0) ? (m - r1) % m : r1;
        G.inv[i] = 2 * ri + s1;
    }
    return G;
}

struct BaseGraph {
    std::string name;
    int n;
    std::vector<std::pair<int,int>> edges;
};

BaseGraph make_petersen() {
    std::vector<std::pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i+1)%5});
        e.push_back({i, i+5});
        e.push_back({5+i, 5+(i+2)%5});
    }
    return {"Petersen", 10, e};
}

BaseGraph make_heawood() {
    std::vector<std::pair<int,int>> e;
    for (int i = 0; i < 14; ++i) {
        e.push_back({i, (i+1)%14});
        if (i % 2 == 0) e.push_back({i, (i+5)%14});
    }
    return {"Heawood", 14, e};
}

BaseGraph make_k33() {
    std::vector<std::pair<int,int>> e;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            e.push_back({i, 3+j});
    return {"K33", 6, e};
}

void run_nonabelian_lifts(const BaseGraph& B, const FiniteGroup& F, int trials) {
    std::vector<int> dsu(B.n);
    std::iota(dsu.begin(), dsu.end(), 0);
    auto find = [&](int x) { while (dsu[x] != x) { dsu[x] = dsu[dsu[x]]; x = dsu[x]; } return x; };
    std::vector<int> free_edges;
    for (int i = 0; i < (int)B.edges.size(); ++i) {
        int u = B.edges[i].first, v = B.edges[i].second;
        int ru = find(u), rv = find(v);
        if (ru != rv) dsu[ru] = rv;
        else free_edges.push_back(i);
    }

    std::atomic<int> connected_cnt{0}, max_g{0}, max_p2{0}, alerts{0};
    #pragma omp parallel for schedule(dynamic, 32)
    for (int t = 0; t < trials; ++t) {
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ (uint64_t)t * 1315423911ULL ^ (uint64_t)F.ord * 2654435761ULL);
        std::vector<int> volt(B.edges.size(), 0);
        for (int ei : free_edges) volt[ei] = (int)(rng() % F.ord);

        Graph G;
        G.n = B.n * F.ord;
        G.adj.resize(G.n);
        for (int ei = 0; ei < (int)B.edges.size(); ++ei) {
            int u = B.edges[ei].first, v = B.edges[ei].second;
            int g = volt[ei];
            for (int a = 0; a < F.ord; ++a) {
                int b = F.mul[a][g];
                int U = u * F.ord + a;
                int V = v * F.ord + b;
                G.adj[U].push_back(V);
                G.adj[V].push_back(U);
            }
        }
        if (!is_connected(G)) continue;
        connected_cnt++;
        int g = 1e9;
        for (int u = 0; u < B.n; ++u) g = std::min(g, girth_from_v(G, u * F.ord));
        int p2 = 0;
        for (int L = 4; L <= 64 && L <= G.n; L *= 2) {
            bool hit = false;
            for (int u = 0; u < B.n; ++u) {
                if (has_cycle_len_from(G, u * F.ord, L, 0, 1000000)) { hit = true; break; }
            }
            if (hit) { p2 = L; break; }
        }
        int cur_g = max_g.load();
        while (g > cur_g && !max_g.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2.load();
        while (p2 > cur_p2 && !max_p2.compare_exchange_weak(cur_p2, p2));
        if (p2 == 0) {
            alerts++;
            #pragma omp critical
            std::cout << "  ALERT [Lift " << B.name << " x " << F.name << "] trial=" << t
                      << " N=" << G.n << " girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP2 Lift " << B.name << " x " << F.name << " (N=" << B.n * F.ord
              << "): trials=" << trials << " connected=" << connected_cnt.load()
              << " max_girth=" << max_g.load() << " max_min_pow2=" << max_p2.load()
              << " alerts=" << alerts.load() << "\n";
}

// ==================== EXP 3: High-Girth Cubic Counterexample Hunt (n=50..60) ====================
Graph random_cubic_graph(int n, std::mt19937_64& rng) {
    std::vector<int> stubs(3 * n);
    for (int i = 0; i < n; ++i) { stubs[3*i] = i; stubs[3*i+1] = i; stubs[3*i+2] = i; }
    while (true) {
        std::shuffle(stubs.begin(), stubs.end(), rng);
        bool ok = true;
        Graph G; G.n = n; G.adj.resize(n);
        for (int i = 0; i < 3 * n; i += 2) {
            int u = stubs[i], v = stubs[i+1];
            if (u == v) { ok = false; break; }
            for (int w : G.adj[u]) if (w == v) { ok = false; break; }
            if (!ok) break;
            G.adj[u].push_back(v);
            G.adj[v].push_back(u);
        }
        if (ok && is_connected(G)) return G;
    }
}

void run_cubic_hunt(int n, int num_graphs) {
    std::atomic<int> max_g{0}, max_p2{0}, no_c4c8{0}, alerts{0};
    #pragma omp parallel for schedule(dynamic, 16)
    for (int t = 0; t < num_graphs; ++t) {
        std::mt19937_64 rng(0xCAFEBABE12345678ULL ^ (uint64_t)n * 999983ULL ^ (uint64_t)t * 1000003ULL);
        Graph G = random_cubic_graph(n, rng);
        int g = graph_girth(G, false);
        int p2 = min_pow2_cycle(G, false, 64);
        int cur_g = max_g.load();
        while (g > cur_g && !max_g.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2.load();
        while (p2 > cur_p2 && !max_p2.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 16 || p2 == 0) no_c4c8++;
        if (p2 == 0) {
            alerts++;
            #pragma omp critical
            std::cout << "  ALERT [Random Cubic n=" << n << "] trial=" << t << " girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP3 Cubic n=" << n << ": sampled=" << num_graphs
              << " max_girth=" << max_g.load() << " max_min_pow2=" << max_p2.load()
              << " no_c4c8=" << no_c4c8.load() << " alerts=" << alerts.load() << "\n";
}

int main(int argc, char** argv) {
    bool full_mode = (argc > 1 && std::string(argv[1]) == "--full");
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== Wave 9 Agent 1 Frontier Siege (mode=" << (full_mode ? "FULL" : "SMOKE") << ") ===\n";

    run_psl2_siege(5, true, 5000);
    run_psl2_siege(7, true, 5000);
    run_psl2_siege(11, full_mode, 3000);
    if (full_mode) {
        run_psl2_siege(13, true, 2000);
        run_psl2_siege(17, false, 0);
        run_psl2_siege(19, false, 0);
    }

    FiniteGroup S3 = make_Sn(3, false);
    FiniteGroup A4 = make_Sn(4, true);
    FiniteGroup D5 = make_Dn(5);
    BaseGraph K33 = make_k33();
    BaseGraph Pet = make_petersen();
    BaseGraph Hea = make_heawood();
    int lift_trials = full_mode ? 5000 : 200;
    run_nonabelian_lifts(K33, S3, lift_trials);
    run_nonabelian_lifts(K33, A4, lift_trials);
    run_nonabelian_lifts(K33, D5, lift_trials);
    run_nonabelian_lifts(Pet, S3, lift_trials);
    run_nonabelian_lifts(Pet, A4, full_mode ? 2000 : 100);
    run_nonabelian_lifts(Hea, S3, full_mode ? 2000 : 100);

    int cubic_trials = full_mode ? 2000 : 100;
    for (int n : {50, 52, 54, 56, 58, 60}) {
        run_cubic_hunt(n, cubic_trials);
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "TOTAL_SECONDS=" << std::fixed << std::setprecision(2) << sec << "\n";
    return 0;
}
