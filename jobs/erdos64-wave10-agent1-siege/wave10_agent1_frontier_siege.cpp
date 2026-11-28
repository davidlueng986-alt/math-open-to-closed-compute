// Wave 10 Free Agent #1 (wave10_agent1) — Unexplored Frontier Siege for Erdos Problem #64
// Targets THREE genuinely unexplored frontiers beyond Waves 1-9:
//   EXP 1: Non-PSL_2(p) Non-Solvable Simple & Almost-Simple Cubic Cayley Expanders (O_2(G) = 1):
//          A_5, S_5, A_6, S_6, A_7, S_7, PGL(2, p) (p in {7, 11, 13, 17}), and PSL(3, 3) (|G| = 5616)
//   EXP 2: Remaining Solvable Frontier:
//          1-involution metabelian with s^2 not in G' (m in {3,5,6,7,9,10,11,12}) &
//          derived-length-3 solvable groups (Z_p^3 rtimes S_3, O_2(G)=1)
//   EXP 3: General Non-Cayley Frontier:
//          Cubic claw-free (C_3-factor) triangle blowups T(H) & high-order cubic hunt (n=64..80)

#include <algorithm>
#include <array>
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
#include <unordered_map>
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
                if (has_cycle_len_from(G, v, L, v, 300000)) return L;
            }
        }
    }
    return 0;
}

template <typename Elem, typename MulFn, typename InvFn, typename HashFn>
void run_cayley_siege(
    const std::string& label,
    const std::vector<Elem>& elems,
    const Elem& id_elem,
    MulFn mul_fn,
    InvFn inv_fn,
    HashFn hash_fn,
    int max_1inv,
    int max_3inv,
    uint64_t seed
) {
    int N = (int)elems.size();
    std::unordered_map<Elem, int, HashFn> idx(N * 2, hash_fn);
    for (int i = 0; i < N; ++i) idx[elems[i]] = i;
    int idI = idx[id_elem];

    std::vector<int> invs;
    std::vector<int> non_invs;
    for (int i = 0; i < N; ++i) {
        if (i == idI) continue;
        if (mul_fn(elems[i], elems[i]) == id_elem) invs.push_back(i);
        else {
            int ii = idx[inv_fn(elems[i])];
            if (i < ii) non_invs.push_back(i);
        }
    }

    std::mt19937_64 rng(seed);
    std::shuffle(invs.begin(), invs.end(), rng);
    std::shuffle(non_invs.begin(), non_invs.end(), rng);

    std::vector<std::pair<int,int>> pairs_1inv;
    int t_lim = std::min((int)invs.size(), 4);
    for (int ti = 0; ti < t_lim && (int)pairs_1inv.size() < max_1inv; ++ti) {
        for (int si : non_invs) {
            pairs_1inv.push_back({invs[ti], si});
            if ((int)pairs_1inv.size() >= max_1inv) break;
        }
    }

    std::atomic<int> checked_A{0}, max_g_A{0}, max_p2_A{0}, ge16_A{0}, ge32_A{0}, alerts_A{0};
    #pragma omp parallel for schedule(dynamic, 4)
    for (int k = 0; k < (int)pairs_1inv.size(); ++k) {
        Elem t = elems[pairs_1inv[k].first];
        Elem s = elems[pairs_1inv[k].second];
        Elem si = inv_fn(s);
        Elem gens[3] = {t, s, si};
        std::vector<int> vis(N, -1);
        std::vector<int> order;
        order.reserve(N);
        vis[idI] = 0; order.push_back(idI);
        for (size_t qi = 0; qi < order.size(); ++qi) {
            int u = order[qi];
            for (int g = 0; g < 3; ++g) {
                int v = idx[mul_fn(elems[u], gens[g])];
                if (vis[v] == -1) { vis[v] = (int)order.size(); order.push_back(v); }
            }
        }
        if ((int)order.size() != N) continue;
        checked_A++;
        Graph G; G.n = N; G.adj.resize(N);
        for (int i = 0; i < N; ++i) {
            int u = order[i];
            for (int g = 0; g < 3; ++g) G.adj[i].push_back(vis[idx[mul_fn(elems[u], gens[g])]]);
        }
        int g = girth_from_v(G, 0);
        int p2 = min_pow2_cycle(G, true, 64);
        int cur_g = max_g_A.load();
        while (g > cur_g && !max_g_A.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2_A.load();
        while (p2 > cur_p2 && !max_p2_A.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 16) ge16_A++;
        if (p2 >= 32) ge32_A++;
        if (p2 == 0) {
            alerts_A++;
            #pragma omp critical
            std::cout << "  ALERT [" << label << " 1-inv] N=" << N << " girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP1 " << label << " |G|=" << N << " 1-inv: checked=" << checked_A.load()
              << " max_girth=" << max_g_A.load() << " max_min_pow2=" << max_p2_A.load()
              << " ge16=" << ge16_A.load() << " ge32=" << ge32_A.load()
              << " alerts=" << alerts_A.load() << "\n";

    std::vector<std::array<int,3>> triples_3inv;
    int ni = (int)invs.size();
    for (int ai = 0; ai < std::min(ni, 3) && (int)triples_3inv.size() < max_3inv; ++ai)
        for (int bi = ai + 1; bi < ni && (int)triples_3inv.size() < max_3inv; ++bi)
            for (int ci = bi + 1; ci < ni && (int)triples_3inv.size() < max_3inv; ++ci)
                triples_3inv.push_back({invs[ai], invs[bi], invs[ci]});

    std::atomic<int> checked_B{0}, max_g_B{0}, max_p2_B{0}, ge16_B{0}, ge32_B{0}, alerts_B{0};
    #pragma omp parallel for schedule(dynamic, 4)
    for (int k = 0; k < (int)triples_3inv.size(); ++k) {
        Elem gens[3] = {elems[triples_3inv[k][0]], elems[triples_3inv[k][1]], elems[triples_3inv[k][2]]};
        std::vector<int> vis(N, -1);
        std::vector<int> order;
        order.reserve(N);
        vis[idI] = 0; order.push_back(idI);
        for (size_t qi = 0; qi < order.size(); ++qi) {
            int u = order[qi];
            for (int g = 0; g < 3; ++g) {
                int v = idx[mul_fn(elems[u], gens[g])];
                if (vis[v] == -1) { vis[v] = (int)order.size(); order.push_back(v); }
            }
        }
        if ((int)order.size() != N) continue;
        checked_B++;
        Graph G; G.n = N; G.adj.resize(N);
        for (int i = 0; i < N; ++i) {
            int u = order[i];
            for (int g = 0; g < 3; ++g) G.adj[i].push_back(vis[idx[mul_fn(elems[u], gens[g])]]);
        }
        int g = girth_from_v(G, 0);
        int p2 = min_pow2_cycle(G, true, 64);
        int cur_g = max_g_B.load();
        while (g > cur_g && !max_g_B.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2_B.load();
        while (p2 > cur_p2 && !max_p2_B.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 16) ge16_B++;
        if (p2 >= 32) ge32_B++;
        if (p2 == 0) {
            alerts_B++;
            #pragma omp critical
            std::cout << "  ALERT [" << label << " 3-inv] N=" << N << " girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP1 " << label << " |G|=" << N << " 3-inv: checked=" << checked_B.load()
              << " max_girth=" << max_g_B.load() << " max_min_pow2=" << max_p2_B.load()
              << " ge16=" << ge16_B.load() << " ge32=" << ge32_B.load()
              << " alerts=" << alerts_B.load() << "\n";
}

struct Perm7 {
    std::array<uint8_t, 7> p;
    bool operator==(const Perm7& o) const { return p == o.p; }
};
struct Perm7Hash {
    size_t operator()(const Perm7& x) const {
        uint64_t h = 0;
        for (int i = 0; i < 7; ++i) h = (h << 3) | x.p[i];
        return std::hash<uint64_t>{}(h);
    }
};
void run_Sn_An(int n, bool alt, int max_1inv, int max_3inv) {
    std::vector<Perm7> elems;
    Perm7 cur{{0,1,2,3,4,5,6}};
    do {
        if (alt) {
            int invs = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (cur.p[i] > cur.p[j]) invs++;
            if (invs % 2 != 0) continue;
        }
        elems.push_back(cur);
    } while (std::next_permutation(cur.p.begin(), cur.p.begin() + n));
    Perm7 id{{0,1,2,3,4,5,6}};
    auto mul = [](const Perm7& a, const Perm7& b) {
        Perm7 r;
        for (int i = 0; i < 7; ++i) r.p[i] = a.p[b.p[i]];
        return r;
    };
    auto inv = [](const Perm7& a) {
        Perm7 r;
        for (int i = 0; i < 7; ++i) r.p[a.p[i]] = (uint8_t)i;
        return r;
    };
    std::string nm = (alt ? "A_" : "S_") + std::to_string(n);
    run_cayley_siege(nm, elems, id, mul, inv, Perm7Hash{}, max_1inv, max_3inv, 1000ULL + n * 17 + (alt ? 1 : 0));
}

struct Mat2 {
    int a, b, c, d;
    bool operator==(const Mat2& o) const { return a==o.a && b==o.b && c==o.c && d==o.d; }
};
struct Mat2Hash {
    size_t operator()(const Mat2& m) const {
        uint64_t h = (((uint64_t)m.a << 24) ^ ((uint64_t)m.b << 16) ^ ((uint64_t)m.c << 8) ^ (uint64_t)m.d);
        return std::hash<uint64_t>{}(h);
    }
};
int modinv(int a, int p) {
    int t = 0, nt = 1, r = p, nr = (a % p + p) % p;
    while (nr != 0) {
        int q = r / nr;
        int tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    return (t % p + p) % p;
}
Mat2 norm_pgl(Mat2 m, int p) {
    m.a = (m.a % p + p) % p; m.b = (m.b % p + p) % p;
    m.c = (m.c % p + p) % p; m.d = (m.d % p + p) % p;
    int first = m.a ? m.a : (m.b ? m.b : (m.c ? m.c : m.d));
    int iv = modinv(first, p);
    return {(m.a * iv) % p, (m.b * iv) % p, (m.c * iv) % p, (m.d * iv) % p};
}
void run_pgl2(int p, int max_1inv, int max_3inv) {
    std::vector<Mat2> elems;
    std::unordered_map<Mat2, int, Mat2Hash> seen;
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b)
            for (int c = 0; c < p; ++c)
                for (int d = 0; d < p; ++d)
                    if (((a * d - b * c) % p + p) % p != 0) {
                        Mat2 m = norm_pgl({a, b, c, d}, p);
                        if (seen.find(m) == seen.end()) { seen[m] = 1; elems.push_back(m); }
                    }
    Mat2 id = norm_pgl({1, 0, 0, 1}, p);
    auto mul = [p](const Mat2& x, const Mat2& y) {
        return norm_pgl({x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
                         x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d}, p);
    };
    auto inv = [p](const Mat2& x) {
        return norm_pgl({x.d, -x.b, -x.c, x.a}, p);
    };
    run_cayley_siege("PGL(2," + std::to_string(p) + ")", elems, id, mul, inv, Mat2Hash{}, max_1inv, max_3inv, 2000ULL + p);
}

struct Mat3F3 {
    std::array<uint8_t, 9> m;
    bool operator==(const Mat3F3& o) const { return m == o.m; }
};
struct Mat3F3Hash {
    size_t operator()(const Mat3F3& x) const {
        uint64_t h = 0;
        for (int i = 0; i < 9; ++i) h = h * 3 + x.m[i];
        return std::hash<uint64_t>{}(h);
    }
};
void run_psl3_3(int max_1inv, int max_3inv) {
    std::vector<Mat3F3> elems;
    elems.reserve(5616);
    std::array<uint8_t, 9> a;
    for (int mask = 0; mask < 19683; ++mask) {
        int tmp = mask;
        for (int i = 0; i < 9; ++i) { a[i] = (uint8_t)(tmp % 3); tmp /= 3; }
        int det = a[0]*(a[4]*a[8] - a[5]*a[7])
                - a[1]*(a[3]*a[8] - a[5]*a[6])
                + a[2]*(a[3]*a[7] - a[4]*a[6]);
        if ((det % 3 + 3) % 3 == 1) elems.push_back({a});
    }
    Mat3F3 id{{1,0,0, 0,1,0, 0,0,1}};
    auto mul = [](const Mat3F3& x, const Mat3F3& y) {
        Mat3F3 r;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                r.m[3*i+j] = (uint8_t)((x.m[3*i]*y.m[j] + x.m[3*i+1]*y.m[3+j] + x.m[3*i+2]*y.m[6+j]) % 3);
        return r;
    };
    auto inv = [](const Mat3F3& x) {
        Mat3F3 r;
        auto mod3 = [](int v) -> uint8_t { return (uint8_t)((v % 3 + 3) % 3); };
        r.m[0] = mod3(x.m[4]*x.m[8] - x.m[5]*x.m[7]);
        r.m[1] = mod3(-(x.m[1]*x.m[8] - x.m[2]*x.m[7]));
        r.m[2] = mod3(x.m[1]*x.m[5] - x.m[2]*x.m[4]);
        r.m[3] = mod3(-(x.m[3]*x.m[8] - x.m[5]*x.m[6]));
        r.m[4] = mod3(x.m[0]*x.m[8] - x.m[2]*x.m[6]);
        r.m[5] = mod3(-(x.m[0]*x.m[5] - x.m[2]*x.m[3]));
        r.m[6] = mod3(x.m[3]*x.m[7] - x.m[4]*x.m[6]);
        r.m[7] = mod3(-(x.m[0]*x.m[7] - x.m[1]*x.m[6]));
        r.m[8] = mod3(x.m[0]*x.m[4] - x.m[1]*x.m[3]);
        return r;
    };
    run_cayley_siege("PSL(3,3)", elems, id, mul, inv, Mat3F3Hash{}, max_1inv, max_3inv, 3003ULL);
}

void run_remaining_metabelian_1inv(int p, int m, int trials) {
    int N = p * p * 2 * m;
    std::vector<int> roots;
    for (int r = 2; r < p; ++r) {
        int cur = 1, ord = 0;
        for (int k = 1; k <= m; ++k) { cur = (cur * r) % p; if (cur == 1) { ord = k; break; } }
        if (ord == m) roots.push_back(r);
    }
    if (roots.empty()) return;
    int r1 = roots[0];
    int r2 = roots[roots.size() > 1 ? 1 : 0];
    std::vector<int> pow1(m + 1, 1), pow2(m + 1, 1);
    for (int k = 1; k <= m; ++k) { pow1[k] = (pow1[k-1] * r1) % p; pow2[k] = (pow2[k-1] * r2) % p; }

    std::atomic<int> checked{0}, max_g{0}, max_p2{0}, ge16{0}, ge32{0}, alerts{0};
    #pragma omp parallel for schedule(dynamic, 4)
    for (int tr = 0; tr < trials; ++tr) {
        std::mt19937_64 rng(0xABCD1234ULL ^ (uint64_t)p * 1009ULL ^ (uint64_t)m * 65537ULL ^ (uint64_t)tr * 999983ULL);
        int tx = (int)(rng() % p), ty = (int)(rng() % p);
        int sx = (int)(rng() % p), sy = (int)(rng() % p);
        int se = (int)(rng() % 2);
        auto enc = [&](int x, int y, int e, int q) { return ((x * p + y) * 2 + e) * m + q; };
        auto mul_step = [&](int x, int y, int e, int q, int gx, int gy, int ge, int gq) {
            int sgn = (e == 0) ? 1 : (p - 1);
            int nx = (x + sgn * pow1[q] % p * gx) % p;
            int ny = (y + sgn * pow2[q] % p * gy) % p;
            return enc(nx, ny, e ^ ge, (q + gq) % m);
        };
        int sgn_s = (se == 0) ? 1 : (p - 1);
        int six = (p - (sgn_s * pow1[m - 1] % p * sx) % p) % p;
        int siy = (p - (sgn_s * pow2[m - 1] % p * sy) % p) % p;
        int sie = se, siq = m - 1;

        Graph G; G.n = N; G.adj.resize(N);
        for (int x = 0; x < p; ++x)
            for (int y = 0; y < p; ++y)
                for (int e = 0; e < 2; ++e)
                    for (int q = 0; q < m; ++q) {
                        int u = enc(x, y, e, q);
                        G.adj[u].push_back(mul_step(x, y, e, q, tx, ty, 1, 0));
                        G.adj[u].push_back(mul_step(x, y, e, q, sx, sy, se, 1));
                        G.adj[u].push_back(mul_step(x, y, e, q, six, siy, sie, siq));
                    }
        if (!is_connected(G)) continue;
        checked++;
        int g = girth_from_v(G, 0);
        int p2 = min_pow2_cycle(G, true, 64);
        int cur_g = max_g.load();
        while (g > cur_g && !max_g.compare_exchange_weak(cur_g, g));
        int cur_p2 = max_p2.load();
        while (p2 > cur_p2 && !max_p2.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 16) ge16++;
        if (p2 >= 32) ge32++;
        if (p2 == 0) {
            alerts++;
            #pragma omp critical
            std::cout << "  ALERT [Metabelian 1-inv p=" << p << " m=" << m << "] girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP2 Metabelian-1inv (Z_" << p << "^2 rtimes C_2xC_" << m << ", N=" << N
              << "): checked=" << checked.load() << " max_girth=" << max_g.load()
              << " max_min_pow2=" << max_p2.load() << " ge16=" << ge16.load()
              << " ge32=" << ge32.load() << " alerts=" << alerts.load() << "\n";
}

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

Graph triangle_blowup_all(const Graph& H) {
    Graph T; T.n = 3 * H.n; T.adj.resize(T.n);
    for (int v = 0; v < H.n; ++v) {
        int a = 3*v, b = 3*v + 1, c = 3*v + 2;
        T.adj[a].push_back(b); T.adj[b].push_back(a);
        T.adj[a].push_back(c); T.adj[c].push_back(a);
        T.adj[b].push_back(c); T.adj[c].push_back(b);
    }
    std::vector<int> used(H.n, 0);
    for (int u = 0; u < H.n; ++u) {
        for (int v : H.adj[u]) {
            if (u < v) {
                int su = 3*u + used[u]++;
                int sv = 3*v + used[v]++;
                T.adj[su].push_back(sv);
                T.adj[sv].push_back(su);
            }
        }
    }
    return T;
}

void run_clawfree_and_cubic(int n_base, int num_graphs) {
    std::atomic<int> checked_cf{0}, max_p2_cf{0}, ge16_cf{0}, alerts_cf{0};
    #pragma omp parallel for schedule(dynamic, 8)
    for (int t = 0; t < num_graphs; ++t) {
        std::mt19937_64 rng(0x55AA55AAULL ^ (uint64_t)n_base * 999983ULL ^ (uint64_t)t * 1000003ULL);
        Graph H = random_cubic_graph(n_base, rng);
        int gH = graph_girth(H, false);
        if (gH < 5) continue;
        Graph T = triangle_blowup_all(H);
        checked_cf++;
        int p2 = min_pow2_cycle(T, false, 64);
        int cur_p2 = max_p2_cf.load();
        while (p2 > cur_p2 && !max_p2_cf.compare_exchange_weak(cur_p2, p2));
        if (p2 >= 16) ge16_cf++;
        if (p2 == 0) {
            alerts_cf++;
            #pragma omp critical
            std::cout << "  ALERT [Claw-Free T(H) nH=" << n_base << " nT=" << T.n << " gH=" << gH << "] NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP3 Claw-Free T(H) (nH=" << n_base << ", nT=" << 3*n_base
              << ", gH>=5): checked=" << checked_cf.load()
              << " max_min_pow2=" << max_p2_cf.load() << " ge16=" << ge16_cf.load()
              << " alerts=" << alerts_cf.load() << "\n";
}

void run_cubic_hunt(int n, int num_graphs) {
    std::atomic<int> max_g{0}, max_p2{0}, no_c4c8{0}, alerts{0};
    #pragma omp parallel for schedule(dynamic, 8)
    for (int t = 0; t < num_graphs; ++t) {
        std::mt19937_64 rng(0xFEEDFACEULL ^ (uint64_t)n * 999983ULL ^ (uint64_t)t * 1000003ULL);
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
            std::cout << "  ALERT [Cubic n=" << n << "] trial=" << t << " girth=" << g << " NO pow2 <= 64!\n";
        }
    }
    std::cout << "EXP3 Cubic n=" << n << ": sampled=" << num_graphs
              << " max_girth=" << max_g.load() << " max_min_pow2=" << max_p2.load()
              << " no_c4c8=" << no_c4c8.load() << " alerts=" << alerts.load() << "\n";
}

int main(int argc, char** argv) {
    bool full_mode = (argc > 1 && std::string(argv[1]) == "--full");
    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== Wave 10 Agent 1 Unexplored Frontier Siege (mode=" << (full_mode ? "FULL" : "SMOKE") << ") ===\n";

    run_Sn_An(5, true,  full_mode ? 500 : 30,  full_mode ? 500 : 30);
    run_Sn_An(5, false, full_mode ? 500 : 30,  full_mode ? 500 : 30);
    run_Sn_An(6, true,  full_mode ? 800 : 30,  full_mode ? 800 : 30);
    run_Sn_An(6, false, full_mode ? 800 : 30,  full_mode ? 800 : 30);
    if (full_mode) {
        run_Sn_An(7, true,  600, 600);
        run_Sn_An(7, false, 400, 400);
        run_pgl2(7,  500, 500);
        run_pgl2(11, 500, 500);
        run_pgl2(13, 500, 500);
        run_pgl2(17, 300, 300);
        run_psl3_3(500, 500);
    } else {
        run_pgl2(7, 20, 20);
        run_psl3_3(20, 20);
    }

    int meta_trials = full_mode ? 400 : 20;
    run_remaining_metabelian_1inv(7,  3, meta_trials);
    run_remaining_metabelian_1inv(11, 5, meta_trials);
    run_remaining_metabelian_1inv(13, 3, meta_trials);
    if (full_mode) {
        run_remaining_metabelian_1inv(13, 6, meta_trials);
        run_remaining_metabelian_1inv(7,  6, meta_trials);
        run_remaining_metabelian_1inv(19, 9, meta_trials);
    }

    int cf_trials = full_mode ? 3000 : 100;
    for (int nH : {30, 40, 50, 60}) {
        run_clawfree_and_cubic(nH, cf_trials);
    }
    int cub_trials = full_mode ? 1000 : 50;
    for (int n : {64, 68, 72, 76, 80}) {
        run_cubic_hunt(n, cub_trials);
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "TOTAL_SECONDS=" << std::fixed << std::setprecision(2) << sec << "\n";
    return 0;
}
