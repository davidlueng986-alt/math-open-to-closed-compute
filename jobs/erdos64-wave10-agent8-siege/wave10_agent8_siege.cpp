// Wave 10 Free Agent #8 (ERDOS-64): OpenMP C++20 Multi-Frontier Siege
// Exp 1: Exhaustive 3-Involution Metabelian Sharpness & Verification (Wreath Z_m wr Z_2)
// Exp 2: Non-Solvable 3-Involution Cubic Cayley Expanders (A5, S5, A6, S6, A7, PSL_2(p) p<=23)
// Exp 3: 3-Step Solvable (G''' = 1, non-metabelian!) Cubic Cayley Groups ((Z_p^2) rtimes S3)
// Exp 4: High-Girth Adversarial Simulated Annealing (n in {50, 54, 58, 62, 66, 70}, avoiding C4, C8, C16, C32)
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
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

struct Wr2 {
    int x, y, e;
    bool operator==(const Wr2& o) const { return x == o.x && y == o.y && e == o.e; }
    bool operator<(const Wr2& o) const { return tie(x, y, e) < tie(o.x, o.y, o.e); }
};
static Wr2 wr_mul(const Wr2& a, const Wr2& b, int m) {
    if (a.e == 0) return {(a.x + b.x) % m, (a.y + b.y) % m, b.e};
    return {(a.x + b.y) % m, (a.y + b.x) % m, 1 ^ b.e};
}

static void run_experiment_1() {
    cout << "=== EXPERIMENT 1: 3-Involution Metabelian Wreath Product Census (Z_m wr Z_2, m in {3..17}) ===\n";
    int total = 0, no48 = 0, satisfied_4_8_16 = 0, max_g = 0, no48_girth_lt6 = 0;
    for (int m = 3; m <= 17; ++m) {
        vector<Wr2> invols;
        for (int x = 0; x < m; ++x) {
            for (int y = 0; y < m; ++y) {
                if ((2 * x) % m == 0 && (2 * y) % m == 0 && (x != 0 || y != 0))
                    invols.push_back({x, y, 0});
                if ((x + y) % m == 0)
                    invols.push_back({x, y, 1});
            }
        }
        int K = (int)invols.size();
        int m_tot = 0, m_no48 = 0, m_ok = 0, m_maxg = 0, m_badg = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:m_tot, m_no48, m_ok, m_badg) reduction(max:m_maxg)
        for (int i = 0; i < K; ++i) {
            if (m >= 7 && !(invols[i].x == 0 && invols[i].y == 0 && invols[i].e == 1)) continue;
            for (int j = i + 1; j < K; ++j) {
                for (int k = j + 1; k < K; ++k) {
                    array<Wr2, 3> gens = {invols[i], invols[j], invols[k]};
                    int n_all = 2 * m * m;
                    auto enc = [&](const Wr2& w) { return (w.e * m + w.x) * m + w.y; };
                    vector<int> id(n_all, -1);
                    vector<Wr2> elems;
                    id[enc({0,0,0})] = 0;
                    elems.push_back({0,0,0});
                    for (size_t h = 0; h < elems.size(); ++h) {
                        for (const auto& g : gens) {
                            Wr2 nx = wr_mul(elems[h], g, m);
                            int code = enc(nx);
                            if (id[code] == -1) {
                                id[code] = (int)elems.size();
                                elems.push_back(nx);
                            }
                        }
                    }
                    int n = (int)elems.size();
                    if (n < 6) continue;
                    CubicGraph cg;
                    cg.n = n; cg.adj.resize(n);
                    for (int u = 0; u < n; ++u)
                        for (int t = 0; t < 3; ++t)
                            cg.adj[u][t] = id[enc(wr_mul(elems[u], gens[t], m))];
                    m_tot++;
                    bool c4 = has_simple_cycle_len(cg, 4, true);
                    bool c8 = c4 ? false : has_simple_cycle_len(cg, 8, true);
                    bool c16 = (c4 || c8) ? false : has_simple_cycle_len(cg, 16, true);
                    if (c4 || c8 || c16) m_ok++;
                    if (!c4 && !c8) {
                        m_no48++;
                        int gr = compute_girth(cg, true);
                        if (gr > m_maxg) m_maxg = gr;
                        if (gr < 6) m_badg++;
                    }
                }
            }
        }
        total += m_tot; no48 += m_no48; satisfied_4_8_16 += m_ok;
        max_g = max(max_g, m_maxg); no48_girth_lt6 += m_badg;
    }
    cout << "  Total 3-invol metabelian wreath Cayley graphs: " << total
         << ", {4,8}-free=" << no48 << " (max_girth=" << max_g
         << ", girth<6 violations=" << no48_girth_lt6 << ")"
         << ", satisfied {4,8,16}=" << satisfied_4_8_16 << "/" << total << "\n\n";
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

static void run_experiment_2_perms() {
    cout << "=== EXPERIMENT 2A: Non-Solvable 3-Involution Symmetric/Alternating Groups (A5, S5, A6, S6, A7) ===\n";
    for (int deg : {5, 6, 7}) {
        for (int alt_only : {1, 0}) {
            if (deg == 7 && alt_only == 0) continue;
            vector<int> p(deg);
            iota(p.begin(), p.end(), 0);
            vector<vector<int>> elems;
            map<vector<int>, int> id;
            vector<int> invols;
            do {
                int inv_cnt = 0;
                for (int i = 0; i < deg; ++i)
                    for (int j = i + 1; j < deg; ++j)
                        if (p[i] > p[j]) inv_cnt++;
                if (alt_only && (inv_cnt % 2 != 0)) continue;
                int idx = (int)elems.size();
                id[p] = idx;
                elems.push_back(p);
                bool is_id = true, is_inv = true;
                for (int i = 0; i < deg; ++i) {
                    if (p[i] != i) is_id = false;
                    if (p[p[i]] != i) is_inv = false;
                }
                if (!is_id && is_inv) invols.push_back(idx);
            } while (next_permutation(p.begin(), p.end()));
            int n = (int)elems.size();
            int n_inv = (int)invols.size();
            int tested = 0, passed = 0, no48 = 0, c16_cnt = 0, c32_cnt = 0, max_g = 0, girth_lt6_viol = 0;
            int max_pairs = (deg <= 6) ? 600 : 200;
            mt19937_64 rng(1234567ULL + deg * 100 + alt_only);
            vector<array<int, 3>> triples;
            for (int t = 0; t < max_pairs && (int)triples.size() < max_pairs; ++t) {
                int i = rng() % n_inv, j = rng() % n_inv, k = rng() % n_inv;
                if (i == j || i == k || j == k) continue;
                triples.push_back({invols[i], invols[j], invols[k]});
            }
            #pragma omp parallel for schedule(dynamic) reduction(+:tested, passed, no48, c16_cnt, c32_cnt, girth_lt6_viol) reduction(max:max_g)
            for (int ti = 0; ti < (int)triples.size(); ++ti) {
                auto tri = triples[ti];
                vector<uint8_t> seen(n, 0);
                vector<int> bfs; bfs.reserve(n);
                seen[0] = 1; bfs.push_back(0);
                auto mul_idx = [&](int u, int g) {
                    vector<int> res(deg);
                    for (int x = 0; x < deg; ++x) res[x] = elems[u][elems[g][x]];
                    return id[res];
                };
                for (size_t h = 0; h < bfs.size(); ++h) {
                    for (int g : tri) {
                        int v = mul_idx(bfs[h], g);
                        if (!seen[v]) { seen[v] = 1; bfs.push_back(v); }
                    }
                }
                if ((int)bfs.size() != n) continue;
                CubicGraph cg; cg.n = n; cg.adj.resize(n);
                for (int u = 0; u < n; ++u)
                    for (int k = 0; k < 3; ++k) cg.adj[u][k] = mul_idx(u, tri[k]);
                tested++;
                bool ok = has_simple_cycle_len(cg, 4, true) || has_simple_cycle_len(cg, 8, true);
                if (!ok) {
                    no48++;
                    int gr = compute_girth(cg, true);
                    if (gr > max_g) max_g = gr;
                    if (gr < 6) girth_lt6_viol++;
                    if (has_simple_cycle_len(cg, 16, true)) { ok = true; c16_cnt++; }
                    else if (has_simple_cycle_len(cg, 32, true)) { ok = true; c32_cnt++; }
                }
                if (ok) passed++;
            }
            cout << "  " << (alt_only ? "A_" : "S_") << deg << " (order=" << n << ", invols=" << n_inv
                 << "): tested=" << tested << ", {4,8}-free=" << no48 << " (max_girth=" << max_g
                 << ", girth<6 viol=" << girth_lt6_viol << ", C16=" << c16_cnt << ", C32=" << c32_cnt
                 << "), passed=" << passed << "/" << tested << "\n";
        }
    }
    cout << "\n";
}

static void run_experiment_2_psl_3invol() {
    cout << "=== EXPERIMENT 2B: Non-Solvable 3-Involution PSL_2(p) Expanders (p in {11, 13, 17, 19, 23}) ===\n";
    for (int p : {11, 13, 17, 19, 23}) {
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
        vector<Mat2> invols;
        for (const auto& g : elems) {
            if (!(g == I) && psl_mul(g, g, p) == I) invols.push_back(g);
        }
        int n_inv = (int)invols.size();
        mt19937_64 rng(999999ULL + p);
        int samples = (p <= 19) ? 400 : 120;
        vector<array<int, 3>> triples;
        for (int t = 0; t < samples; ++t) {
            int i = 0;
            int j = 1 + rng() % (n_inv - 1);
            int k = 1 + rng() % (n_inv - 1);
            if (j == k) continue;
            triples.push_back({i, j, k});
        }
        int tested = 0, passed = 0, no48 = 0, c16 = 0, c32 = 0, max_g = 0, g_viol = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:tested, passed, no48, c16, c32, g_viol) reduction(max:max_g)
        for (int ti = 0; ti < (int)triples.size(); ++ti) {
            array<Mat2, 3> gens = {invols[triples[ti][0]], invols[triples[ti][1]], invols[triples[ti][2]]};
            vector<uint8_t> seen(n, 0);
            vector<int> bfs; bfs.reserve(n);
            seen[0] = 1; bfs.push_back(0);
            for (size_t h = 0; h < bfs.size(); ++h) {
                for (const auto& g : gens) {
                    int v = id[psl_mul(elems[bfs[h]], g, p)];
                    if (!seen[v]) { seen[v] = 1; bfs.push_back(v); }
                }
            }
            if ((int)bfs.size() != n) continue;
            CubicGraph cg; cg.n = n; cg.adj.resize(n);
            for (int u = 0; u < n; ++u)
                for (int k = 0; k < 3; ++k) cg.adj[u][k] = id[psl_mul(elems[u], gens[k], p)];
            tested++;
            bool ok = has_simple_cycle_len(cg, 4, true) || has_simple_cycle_len(cg, 8, true);
            if (!ok) {
                no48++;
                int gr = compute_girth(cg, true);
                if (gr > max_g) max_g = gr;
                if (gr < 6) g_viol++;
                if (has_simple_cycle_len(cg, 16, true)) { ok = true; c16++; }
                else if (has_simple_cycle_len(cg, 32, true)) { ok = true; c32++; }
            }
            if (ok) passed++;
        }
        cout << "  PSL(2," << p << ") [order=" << n << ", invols=" << n_inv << "]: tested=" << tested
             << ", {4,8}-free=" << no48 << " (max_girth=" << max_g << ", girth<6 viol=" << g_viol
             << ", C16=" << c16 << ", C32=" << c32 << "), passed=" << passed << "/" << tested << "\n";
    }
    cout << "\n";
}

struct Solv3 {
    int x, y, s;
    bool operator==(const Solv3& o) const { return x == o.x && y == o.y && s == o.s; }
};
static const int S3_MUL[6][6] = {
    {0,1,2,3,4,5},
    {1,2,0,4,5,3},
    {2,0,1,5,3,4},
    {3,5,4,0,2,1},
    {4,3,5,1,0,2},
    {5,4,3,2,1,0}
};
static pair<int,int> s3_act(int s, int x, int y, int p) {
    auto modp = [&](int v) { v %= p; return v < 0 ? v + p : v; };
    switch (s) {
        case 0: return {modp(x), modp(y)};
        case 1: return {modp(-y), modp(x - y)};
        case 2: return {modp(y - x), modp(-x)};
        case 3: return {modp(y), modp(x)};
        case 4: return {modp(-x), modp(y - x)};
        case 5: return {modp(x - y), modp(-y)};
    }
    return {0, 0};
}
static Solv3 solv3_mul(const Solv3& a, const Solv3& b, int p) {
    auto [bx, by] = s3_act(a.s, b.x, b.y, p);
    return {(a.x + bx) % p, (a.y + by) % p, S3_MUL[a.s][b.s]};
}

static void run_experiment_3() {
    cout << "=== EXPERIMENT 3: 3-Step Solvable (Non-Metabelian) Cubic Cayley Census ((Z_p^2) rtimes S_3) ===\n";
    for (int p : {3, 5, 7, 11}) {
        int n_all = 6 * p * p;
        auto enc = [&](const Solv3& w) { return (w.s * p + w.x) * p + w.y; };
        vector<Solv3> invols, noninvols;
        for (int s = 0; s < 6; ++s) {
            for (int x = 0; x < p; ++x) {
                for (int y = 0; y < p; ++y) {
                    if (s == 0 && x == 0 && y == 0) continue;
                    Solv3 g{x, y, s};
                    Solv3 g2 = solv3_mul(g, g, p);
                    if (g2.s == 0 && g2.x == 0 && g2.y == 0) invols.push_back(g);
                    else noninvols.push_back(g);
                }
            }
        }
        int tested = 0, passed = 0, no48 = 0, c16 = 0, c32 = 0, max_g = 0;
        int samples = 300;
        #pragma omp parallel for schedule(dynamic) reduction(+:tested, passed, no48, c16, c32) reduction(max:max_g)
        for (int t = 0; t < samples; ++t) {
            mt19937_64 lrng(777777ULL + p * 10000ULL + t);
            array<Solv3, 3> gens;
            if (t % 2 == 0) {
                int i = lrng() % invols.size();
                int j = lrng() % invols.size();
                int k = lrng() % invols.size();
                if (i == j || i == k || j == k) continue;
                gens = {invols[i], invols[j], invols[k]};
            } else {
                int i = lrng() % noninvols.size();
                int j = lrng() % invols.size();
                Solv3 a = noninvols[i];
                int si = (a.s == 1) ? 2 : (a.s == 2) ? 1 : a.s;
                auto [ix, iy] = s3_act(si, (p - a.x) % p, (p - a.y) % p, p);
                Solv3 ai{ix, iy, si};
                gens = {a, ai, invols[j]};
            }
            vector<int> id(n_all, -1);
            vector<Solv3> elems;
            id[enc({0,0,0})] = 0; elems.push_back({0,0,0});
            for (size_t h = 0; h < elems.size(); ++h) {
                for (const auto& g : gens) {
                    Solv3 nx = solv3_mul(elems[h], g, p);
                    int code = enc(nx);
                    if (id[code] == -1) { id[code] = (int)elems.size(); elems.push_back(nx); }
                }
            }
            int n = (int)elems.size();
            if (n != n_all) continue;
            CubicGraph cg; cg.n = n; cg.adj.resize(n);
            for (int u = 0; u < n; ++u)
                for (int k = 0; k < 3; ++k) cg.adj[u][k] = id[enc(solv3_mul(elems[u], gens[k], p))];
            tested++;
            bool ok = has_simple_cycle_len(cg, 4, true) || has_simple_cycle_len(cg, 8, true);
            if (!ok) {
                no48++;
                int gr = compute_girth(cg, true);
                if (gr > max_g) max_g = gr;
                if (has_simple_cycle_len(cg, 16, true)) { ok = true; c16++; }
                else if (has_simple_cycle_len(cg, 32, true)) { ok = true; c32++; }
            }
            if (ok) passed++;
        }
        cout << "  (Z_" << p << "^2) rtimes S_3 [order=" << n_all << ", derived len 3]: tested=" << tested
             << ", {4,8}-free=" << no48 << " (max_girth=" << max_g << ", C16=" << c16
             << ", C32=" << c32 << "), passed=" << passed << "/" << tested << "\n";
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

static pair<int, int> count_c4_c8_fast(const CubicGraph& g) {
    int n = g.n, c4 = 0, c8 = 0;
    for (int u = 0; u < n; ++u)
        for (int v : g.adj[u])
            for (int w : g.adj[v]) if (w != u)
                for (int x : g.adj[w]) if (x != v && x != u && has_edge(g, x, u)) c4++;
    c4 /= 8;
    if (c4 == 0) {
        vector<uint8_t> vis(n, 0);
        for (int s = 0; s < n && c8 < 40; ++s) {
            vis[s] = 1;
            auto dfs = [&](auto& self, int u, int d) -> void {
                if (c8 >= 40) return;
                if (d == 7) { if (has_edge(g, u, s)) c8++; return; }
                for (int v : g.adj[u]) if (v > s && !vis[v]) {
                    vis[v] = 1; self(self, v, d + 1); vis[v] = 0;
                }
            };
            dfs(dfs, s, 0);
            vis[s] = 0;
        }
        c8 /= 2;
    }
    return {c4, c8};
}

static void run_experiment_4(int restarts, int steps) {
    cout << "=== EXPERIMENT 4: Adversarial Cubic Frontier Hunt (n in {50,54,58,62,66,70}) ===\n";
    for (int n : {50, 54, 58, 62, 66, 70}) {
        int no48 = 0, no4816 = 0, ce = 0, best_g = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:no48, no4816, ce) reduction(max:best_g)
        for (int r = 0; r < restarts; ++r) {
            mt19937_64 rng(0xD1B54A32D192ED03ULL ^ ((uint64_t)n << 32) ^ (uint64_t)r);
            CubicGraph g = random_cubic_graph(n, rng);
            auto [c4, c8] = count_c4_c8_fast(g);
            int score = c4 * 100 + c8;
            for (int st = 0; st < steps && score > 0; ++st) {
                int u = rng() % n, v = g.adj[u][rng() % 3];
                int x = rng() % n, y = g.adj[x][rng() % 3];
                if (!do_2switch(g, u, v, x, y)) continue;
                auto [nc4, nc8] = count_c4_c8_fast(g);
                int nscore = nc4 * 100 + nc8;
                if (nscore <= score || (rng() % 100 < 2)) score = nscore;
                else do_2switch(g, u, x, v, y);
            }
            if (score == 0) {
                no48++;
                int gr = compute_girth(g, false);
                if (gr > best_g) best_g = gr;
                if (!has_simple_cycle_len(g, 16, false, 2000000ULL)) {
                    no4816++;
                    if (!has_simple_cycle_len(g, 32, false, 2000000ULL)) {
                        ce++;
                        #pragma omp critical
                        cout << "  !!! POTENTIAL COUNTEREXAMPLE AT n=" << n << " !!!\n";
                    }
                }
            }
        }
        cout << "  n=" << n << " (" << restarts << "x" << steps << "): {4,8}-free=" << no48
             << " (max_girth=" << best_g << "), {4,8,16}-free=" << no4816
             << ", {4,8,16,32}-free=" << ce << "\n";
    }
    cout << "\n";
}

int main(int argc, char** argv) {
    int restarts = 250, steps = 2500;
    if (argc >= 3) { restarts = stoi(argv[1]); steps = stoi(argv[2]); }
    auto t0 = chrono::steady_clock::now();
    cout << "Wave 10 Agent 8 — ERDOS-64 OpenMP C++20 Multi-Frontier Siege (threads=" << omp_get_max_threads() << ")\n\n";
    run_experiment_1();
    run_experiment_2_perms();
    run_experiment_2_psl_3invol();
    run_experiment_3();
    run_experiment_4(restarts, steps);
    auto t1 = chrono::steady_clock::now();
    cout << "Total wall time: " << chrono::duration<double>(t1 - t0).count() << " s\n";
    return 0;
}
