// Wave 10 Free Agent #4 (ERDOS-64): OpenMP C++20 Siege
// Exp 1: Non-Solvable / Non-Abelian Symmetric & General 2^k-Barbell Census (S4, A5, S5)
// Exp 2: Famous Cubic Base Graphs & Generalized Petersen Barbell Census (Non-Cayley Abelian Covers)
// Exp 3: O2(G)=1 Non-Solvable Frontier Push (PSL(2,23..53) up to n=74412)
// Exp 4: Adversarial Simulated Annealing Hunt (n = 64..78, general & bipartite cubic)

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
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
    int n = 0;
    vector<array<int, 3>> adj;
};

static inline bool has_edge(const CubicGraph& g, int u, int v) {
    return g.adj[u][0] == v || g.adj[u][1] == v || g.adj[u][2] == v;
}

static int compute_girth(const CubicGraph& g, bool vertex_transitive = false) {
    int n = g.n;
    int best = 1000000000;
    int limit = vertex_transitive ? 1 : n;
    vector<int> dist(n), par(n), q;
    q.reserve(n);
    for (int s = 0; s < limit; ++s) {
        fill(dist.begin(), dist.end(), -1);
        fill(par.begin(), par.end(), -1);
        q.clear();
        dist[s] = 0;
        q.push_back(s);
        for (size_t h = 0; h < q.size(); ++h) {
            int u = q[h];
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

static bool has_simple_cycle_len(const CubicGraph& g, int L, bool vertex_transitive = false,
                                 uint64_t node_cap = 3000000ULL) {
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
        int half = L / 2;
        for (size_t h = 0; h < q.size(); ++h) {
            int u = q[h];
            if (dist[u] >= half) continue;
            for (int v : g.adj[u]) {
                if (!vertex_transitive && v < s) continue;
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    q.push_back(v);
                }
            }
        }
        struct Frame { int u, d, idx; };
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

struct BarbellResult {
    bool found = false;
    int L = 0;
    int d = 0;
};

static bool verify_barbell(const CubicGraph& g, const vector<int>& c1,
                           const vector<int>& c2, const vector<int>& p) {
    int L = (int)c1.size();
    int d = (int)p.size() - 1;
    if ((int)c2.size() != L || d < 0) return false;
    if (L < 4 || (L & (L - 1)) != 0) return false;
    int sum = L + d;
    if ((sum & (sum - 1)) != 0) return false;
    if (p.front() != c1[0] || p.back() != c2[0]) return false;
    for (int i = 0; i < L; ++i) {
        if (!has_edge(g, c1[i], c1[(i + 1) % L])) return false;
        if (!has_edge(g, c2[i], c2[(i + 1) % L])) return false;
    }
    for (int i = 0; i < d; ++i) {
        if (!has_edge(g, p[i], p[i + 1])) return false;
    }
    vector<uint8_t> seen(g.n, 0);
    for (int v : c1) { if (seen[v]) return false; seen[v] = 1; }
    for (int v : c2) { if (seen[v]) return false; seen[v] = 1; }
    for (int i = 1; i < d; ++i) { if (seen[p[i]]) return false; seen[p[i]] = 1; }
    return true;
}

static BarbellResult find_symmetric_cayley_barbell(
    const CubicGraph& g, const vector<vector<int>>& mul_table,
    const vector<int>& L_list, int max_cycles_per_L = 120, uint64_t path_node_cap = 200000ULL) {
    int n = g.n;
    for (int L : L_list) {
        if (2 * L > n) continue;
        vector<vector<int>> cycles;
        vector<uint8_t> vis(n, 0);
        vector<int> path;
        path.reserve(L);
        vis[0] = 1;
        path.push_back(0);
        auto dfs_c = [&](auto& self, int u, int dep) -> void {
            if ((int)cycles.size() >= max_cycles_per_L) return;
            if (dep == L - 1) {
                if (has_edge(g, u, 0)) cycles.push_back(path);
                return;
            }
            for (int v : g.adj[u]) {
                if (!vis[v]) {
                    vis[v] = 1;
                    path.push_back(v);
                    self(self, v, dep + 1);
                    path.pop_back();
                    vis[v] = 0;
                    if ((int)cycles.size() >= max_cycles_per_L) return;
                }
            }
        };
        dfs_c(dfs_c, 0, 0);
        if (cycles.empty()) continue;

        vector<int> ds;
        for (int r = 1; ; ++r) {
            int d = ((1 << r) - 1) * L;
            if (2 * L + d - 1 > n) break;
            ds.push_back(d);
        }
        if (ds.empty()) continue;

        vector<uint8_t> in_c1(n, 0);
        for (const auto& c1 : cycles) {
            fill(in_c1.begin(), in_c1.end(), 0);
            for (int v : c1) in_c1[v] = 1;

            vector<uint8_t> valid_x(n, 0);
            int valid_cnt = 0;
            for (int x = 1; x < n; ++x) {
                if (in_c1[x]) continue;
                bool ok = true;
                for (int w : c1) {
                    if (in_c1[mul_table[x][w]]) { ok = false; break; }
                }
                if (ok) { valid_x[x] = 1; valid_cnt++; }
            }
            if (valid_cnt == 0) continue;

            for (int d : ds) {
                vector<uint8_t> pvis = in_c1;
                vector<int> ppath;
                ppath.reserve(d + 1);
                ppath.push_back(0);
                uint64_t nodes = 0;
                BarbellResult res;
                auto dfs_p = [&](auto& self, int u, int dep) -> void {
                    if (res.found || ++nodes > path_node_cap) return;
                    if (dep == d) {
                        if (valid_x[u]) {
                            vector<int> c2(L);
                            bool ok = true;
                            for (int i = 0; i < L; ++i) {
                                int y = mul_table[u][c1[i]];
                                c2[i] = y;
                                if (pvis[y] && y != u) { ok = false; break; }
                            }
                            if (ok && verify_barbell(g, c1, c2, ppath)) {
                                res = {true, L, d};
                            }
                        }
                        return;
                    }
                    for (int v : g.adj[u]) {
                        if (!pvis[v]) {
                            pvis[v] = 1;
                            ppath.push_back(v);
                            self(self, v, dep + 1);
                            ppath.pop_back();
                            pvis[v] = 0;
                            if (res.found) return;
                        }
                    }
                };
                dfs_p(dfs_p, 0, 0);
                if (res.found) return res;
            }
        }
    }
    return {};
}

static BarbellResult find_general_barbell(const CubicGraph& g, const vector<int>& L_list) {
    int n = g.n;
    for (int L : L_list) {
        if (2 * L > n) continue;
        vector<vector<int>> all_cycles;
        vector<uint8_t> vis(n, 0);
        vector<int> path;
        path.reserve(L);
        for (int s = 0; s < n && (int)all_cycles.size() < 400; ++s) {
            vis[s] = 1;
            path.clear();
            path.push_back(s);
            auto dfs_c = [&](auto& self, int u, int dep) -> void {
                if ((int)all_cycles.size() >= 400) return;
                if (dep == L - 1) {
                    if (has_edge(g, u, s)) all_cycles.push_back(path);
                    return;
                }
                for (int v : g.adj[u]) {
                    if (v > s && !vis[v]) {
                        vis[v] = 1; path.push_back(v);
                        self(self, v, dep + 1);
                        path.pop_back(); vis[v] = 0;
                        if ((int)all_cycles.size() >= 400) return;
                    }
                }
            };
            dfs_c(dfs_c, s, 0);
            vis[s] = 0;
        }
        if (all_cycles.size() < 2) continue;

        vector<int> ds;
        for (int r = 1; ; ++r) {
            int d = ((1 << r) - 1) * L;
            if (2 * L + d - 1 > n) break;
            ds.push_back(d);
        }
        if (ds.empty()) continue;

        int M = min((int)all_cycles.size(), 150);
        for (int i = 0; i < M; ++i) {
            vector<uint8_t> in1(n, 0);
            for (int v : all_cycles[i]) in1[v] = 1;
            for (int j = i + 1; j < M; ++j) {
                bool disj = true;
                for (int v : all_cycles[j]) if (in1[v]) { disj = false; break; }
                if (!disj) continue;
                vector<uint8_t> in2(n, 0);
                for (int v : all_cycles[j]) in2[v] = 1;
                for (int d : ds) {
                    for (int a : all_cycles[i]) {
                        vector<uint8_t> blocked(n, 0);
                        for (int v : all_cycles[i]) blocked[v] = 1;
                        for (int v : all_cycles[j]) blocked[v] = 1;
                        vector<int> ppath = {a};
                        uint64_t nodes = 0;
                        BarbellResult res;
                        auto dfs_p = [&](auto& self, int u, int dep) -> void {
                            if (res.found || ++nodes > 50000ULL) return;
                            if (dep == d - 1) {
                                for (int v : g.adj[u]) {
                                    if (in2[v]) {
                                        ppath.push_back(v);
                                        vector<int> c1 = all_cycles[i], c2 = all_cycles[j];
                                        rotate(c1.begin(), find(c1.begin(), c1.end(), a), c1.end());
                                        rotate(c2.begin(), find(c2.begin(), c2.end(), v), c2.end());
                                        if (verify_barbell(g, c1, c2, ppath)) {
                                            res = {true, L, d};
                                        }
                                        ppath.pop_back();
                                        if (res.found) return;
                                    }
                                }
                                return;
                            }
                            for (int v : g.adj[u]) {
                                if (!blocked[v]) {
                                    blocked[v] = 1; ppath.push_back(v);
                                    self(self, v, dep + 1);
                                    ppath.pop_back(); blocked[v] = 0;
                                    if (res.found) return;
                                }
                            }
                        };
                        dfs_p(dfs_p, a, 0);
                        if (res.found) return res;
                    }
                }
            }
        }
    }
    return {};
}

static vector<int> perm_mul(const vector<int>& a, const vector<int>& b) {
    int k = (int)a.size();
    vector<int> c(k);
    for (int i = 0; i < k; ++i) c[i] = a[b[i]];
    return c;
}
static vector<int> perm_inv(const vector<int>& a) {
    int k = (int)a.size();
    vector<int> r(k);
    for (int i = 0; i < k; ++i) r[a[i]] = i;
    return r;
}
static int perm_parity(const vector<int>& a) {
    int k = (int)a.size(), p = 0;
    vector<uint8_t> v(k, 0);
    for (int i = 0; i < k; ++i) if (!v[i]) {
        int c = 0, j = i;
        while (!v[j]) { v[j] = 1; j = a[j]; c++; }
        p ^= (c - 1) & 1;
    }
    return p;
}

static void run_experiment_1() {
    cout << "=== EXPERIMENT 1: Non-Solvable / Non-Abelian 2^k-Barbell Census (Symmetric + General) ===\n";
    auto run_perm_group = [&](const string& name, int deg, bool even_only, int max_classes) {
        vector<int> p(deg);
        iota(p.begin(), p.end(), 0);
        vector<vector<int>> elems;
        do {
            if (!even_only || perm_parity(p) == 0) elems.push_back(p);
        } while (next_permutation(p.begin(), p.end()));
        int n = (int)elems.size();
        map<vector<int>, int> idx;
        for (int i = 0; i < n; ++i) idx[elems[i]] = i;
        vector<vector<int>> mul(n, vector<int>(n));
        vector<int> inv(n), ord(n);
        for (int i = 0; i < n; ++i) {
            inv[i] = idx[perm_inv(elems[i])];
            for (int j = 0; j < n; ++j) mul[i][j] = idx[perm_mul(elems[i], elems[j])];
            int cur = i, k = 1;
            while (cur != 0) { cur = mul[cur][i]; k++; }
            ord[i] = k;
        }
        vector<int> invols, non_invols;
        for (int i = 1; i < n; ++i) {
            if (ord[i] == 2) invols.push_back(i);
            else if (i < inv[i]) non_invols.push_back(i);
        }

        map<vector<int>, array<int, 3>> reps;
        for (int b : invols) {
            for (int a : non_invols) {
                array<int, 3> S = {a, inv[a], b};
                vector<uint8_t> seen(n, 0);
                vector<int> q = {0}; seen[0] = 1;
                for (size_t h = 0; h < q.size(); ++h) {
                    for (int s : S) {
                        int v = mul[q[h]][s];
                        if (!seen[v]) { seen[v] = 1; q.push_back(v); }
                    }
                }
                if ((int)q.size() != n) continue;
                int oab = ord[mul[a][b]];
                int oa2b = ord[mul[mul[a][a]][b]];
                vector<int> sig = {1, ord[a], oab, oa2b};
                if (!reps.count(sig)) reps[sig] = S;
            }
        }
        for (size_t i = 0; i < invols.size() && (int)reps.size() < max_classes; ++i) {
            for (size_t j = i + 1; j < invols.size() && (int)reps.size() < max_classes; ++j) {
                for (size_t k = j + 1; k < invols.size() && (int)reps.size() < max_classes; ++k) {
                    array<int, 3> S = {invols[i], invols[j], invols[k]};
                    vector<uint8_t> seen(n, 0);
                    vector<int> q = {0}; seen[0] = 1;
                    for (size_t h = 0; h < q.size(); ++h) {
                        for (int s : S) {
                            int v = mul[q[h]][s];
                            if (!seen[v]) { seen[v] = 1; q.push_back(v); }
                        }
                    }
                    if ((int)q.size() != n) continue;
                    vector<int> po = {ord[mul[S[0]][S[1]]], ord[mul[S[1]][S[2]]], ord[mul[S[2]][S[0]]]};
                    sort(po.begin(), po.end());
                    int oabc = ord[mul[mul[S[0]][S[1]]][S[2]]];
                    vector<int> sig = {2, po[0], po[1], po[2], oabc};
                    if (!reps.count(sig)) reps[sig] = S;
                }
            }
        }

        vector<pair<vector<int>, array<int, 3>>> vec(reps.begin(), reps.end());
        int total = (int)vec.size(), sym_b = 0, gen_b = 0, eg_ok = 0;
        map<pair<int,int>, int> ld_hist;
        #pragma omp parallel for schedule(dynamic)
        for (int idx_c = 0; idx_c < total; ++idx_c) {
            auto S = vec[idx_c].second;
            CubicGraph cg;
            cg.n = n; cg.adj.resize(n);
            for (int u = 0; u < n; ++u)
                for (int r = 0; r < 3; ++r) cg.adj[u][r] = mul[u][S[r]];
            bool has_eg = has_simple_cycle_len(cg, 4, true) || has_simple_cycle_len(cg, 8, true) ||
                          has_simple_cycle_len(cg, 16, true) || has_simple_cycle_len(cg, 32, true);
            auto br = find_symmetric_cayley_barbell(cg, mul, {4, 8, 16}, 150, 250000ULL);
            auto gbr = br.found ? br : find_general_barbell(cg, {4, 8, 16});
            #pragma omp critical
            {
                if (has_eg) eg_ok++;
                if (br.found) sym_b++;
                if (gbr.found) {
                    gen_b++;
                    ld_hist[{gbr.L, gbr.d}]++;
                }
            }
        }
        cout << "  " << setw(6) << name << " (|G|=" << setw(3) << n << "): classes=" << total
             << ", EG_ok=" << eg_ok << "/" << total
             << ", sym_barbell=" << sym_b << "/" << total
             << ", general_barbell=" << gen_b << "/" << total << "  (L,d)={";
        bool first = true;
        for (auto& [k, v] : ld_hist) {
            if (!first) cout << ", ";
            cout << "(" << k.first << "," << k.second << "):" << v;
            first = false;
        }
        cout << "}\n";
    };

    run_perm_group("S4", 4, false, 60);
    run_perm_group("A5", 5, true, 120);
    run_perm_group("S5", 5, false, 120);
    cout << "\n";
}

static CubicGraph make_gp(int n, int k) {
    CubicGraph g;
    g.n = 2 * n;
    g.adj.resize(2 * n);
    for (int i = 0; i < n; ++i) {
        g.adj[i] = {(i + 1) % n, (i - 1 + n) % n, n + i};
        g.adj[n + i] = {i, n + (i + k) % n, n + (i - k + n) % n};
    }
    return g;
}

static CubicGraph make_lcf(int n, const vector<int>& shifts) {
    CubicGraph g;
    g.n = n;
    g.adj.resize(n);
    int m = (int)shifts.size();
    for (int i = 0; i < n; ++i) {
        int s = shifts[i % m];
        int j = ((i + s) % n + n) % n;
        g.adj[i] = {(i + 1) % n, (i - 1 + n) % n, j};
    }
    return g;
}

static void run_experiment_2() {
    cout << "=== EXPERIMENT 2: Famous Cubic Base Graphs & GP(n,k) Barbell Census (Non-Cayley Abelian Covers) ===\n";
    vector<pair<string, CubicGraph>> famous = {
        {"Heawood (n=14, g=6)",        make_lcf(14, {5, -5})},
        {"Mobius-Kantor (n=16, g=6)",  make_gp(8, 3)},
        {"Pappus (n=18, g=6)",         make_lcf(18, {5, 7, -7, 7, -7, -5})},
        {"Desargues (n=20, g=6)",      make_gp(10, 3)},
        {"Dodecahedron (n=20, g=5)",   make_gp(10, 2)},
        {"Nauru (n=24, g=6)",          make_gp(12, 5)},
        {"McGee (n=24, g=7)",          make_lcf(24, {12, 7, -7})},
        {"Tutte-Coxeter (n=30, g=8)",  make_lcf(30, {-13, -9, 7, -7, 9, 13})},
        {"Dyck (n=32, g=6)",           make_lcf(32, {5, -5, 13, -13})},
    };
    for (auto& [name, g] : famous) {
        int gr = compute_girth(g, false);
        auto br = find_general_barbell(g, {4, 8, 16});
        cout << "  " << setw(28) << left << name << right << " girth=" << gr
             << " -> 2^k-barbell: " << (br.found ? ("YES (L=" + to_string(br.L) + ", d=" + to_string(br.d) + ")") : "NONE")
             << "\n";
    }
    int gp_tot = 0, gp_yes = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:gp_tot, gp_yes)
    for (int n = 7; n <= 30; ++n) {
        for (int k = 1; k < n / 2; ++k) {
            if (gcd(n, k) > 1 && 2 * k == n) continue;
            CubicGraph g = make_gp(n, k);
            auto br = find_general_barbell(g, {4, 8, 16});
            gp_tot++;
            if (br.found) gp_yes++;
        }
    }
    cout << "  Generalized Petersen GP(n,k) (7 <= n <= 30): 2^k-barbell found = "
         << gp_yes << "/" << gp_tot << "\n\n";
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

static void run_experiment_3(const vector<int>& primes, int samples_per_p) {
    cout << "=== EXPERIMENT 3: O2(G)=1 Non-Solvable PSL(2,p) Frontier Push ===\n";
    for (int p : primes) {
        Mat2 I = canon_psl(1, 0, 0, 1, p);
        Mat2 S = canon_psl(0, p - 1, 1, 0, p);
        Mat2 T = canon_psl(1, 1, 0, 1, p);
        Mat2 Ti = psl_inv(T, p);
        map<Mat2, int> id;
        vector<Mat2> elems;
        int expected_n = p * (p * p - 1) / 2;
        elems.reserve(expected_n);
        id[I] = 0; elems.push_back(I);
        for (size_t h = 0; h < elems.size(); ++h) {
            for (const auto& g : {S, T, Ti}) {
                Mat2 nxt = psl_mul(elems[h], g, p);
                if (!id.count(nxt)) {
                    int idx = (int)elems.size();
                    id[nxt] = idx; elems.push_back(nxt);
                }
            }
        }
        int n = (int)elems.size();
        vector<Mat2> invols, non_invols;
        for (int i = 1; i < n; ++i) {
            if ((elems[i].a + elems[i].d) % p == 0) invols.push_back(elems[i]);
            else non_invols.push_back(elems[i]);
        }
        int tested = 0, passed = 0, max_g = 0, c4_8 = 0, c16 = 0, c32 = 0, c64 = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:tested, passed, c4_8, c16, c32, c64) reduction(max:max_g)
        for (int s_idx = 0; s_idx < samples_per_p; ++s_idx) {
            mt19937_64 rng(0x517CC1B727220A95ULL ^ ((uint64_t)p << 32) ^ (uint64_t)s_idx);
            Mat2 b = invols[rng() % invols.size()];
            Mat2 a = non_invols[rng() % non_invols.size()];
            Mat2 ai = psl_inv(a, p);
            array<Mat2, 3> gens = {a, ai, b};
            CubicGraph cg;
            cg.n = n; cg.adj.resize(n);
            for (int u = 0; u < n; ++u) {
                for (int k = 0; k < 3; ++k) cg.adj[u][k] = id[psl_mul(elems[u], gens[k], p)];
            }
            vector<uint8_t> seen(n, 0);
            vector<int> q; q.reserve(n);
            seen[0] = 1; q.push_back(0);
            for (size_t h = 0; h < q.size(); ++h) {
                for (int v : cg.adj[q[h]]) if (!seen[v]) { seen[v] = 1; q.push_back(v); }
            }
            if ((int)q.size() != n) continue;
            tested++;
            int gr = compute_girth(cg, true);
            if (gr > max_g) max_g = gr;
            if (has_simple_cycle_len(cg, 4, true) || has_simple_cycle_len(cg, 8, true)) {
                c4_8++; passed++;
            } else if (has_simple_cycle_len(cg, 16, true)) {
                c16++; passed++;
            } else if (has_simple_cycle_len(cg, 32, true)) {
                c32++; passed++;
            } else if (has_simple_cycle_len(cg, 64, true, 5000000ULL)) {
                c64++; passed++;
            }
        }
        cout << "  PSL(2," << p << ") [n=" << n << "]: tested=" << tested
             << ", max_girth=" << max_g
             << ", C4/8=" << c4_8 << ", C16=" << c16 << ", C32=" << c32 << ", C64=" << c64
             << ", passed=" << passed << "/" << tested << "\n";
    }
    cout << "\n";
}

static CubicGraph random_cubic_graph(int n, mt19937_64& rng, bool bipartite) {
    CubicGraph g; g.n = n; g.adj.resize(n);
    int half = n / 2;
    while (true) {
        vector<int> deg(n, 0);
        bool ok = true;
        if (bipartite) {
            vector<int> L(3 * half), R(3 * half);
            for (int i = 0; i < half; ++i) {
                L[3*i] = L[3*i+1] = L[3*i+2] = i;
                R[3*i] = R[3*i+1] = R[3*i+2] = half + i;
            }
            shuffle(R.begin(), R.end(), rng);
            for (int i = 0; i < 3 * half; ++i) {
                int u = L[i], v = R[i];
                for (int k = 0; k < deg[u]; ++k) if (g.adj[u][k] == v) { ok = false; break; }
                if (!ok) break;
                g.adj[u][deg[u]++] = v;
                g.adj[v][deg[v]++] = u;
            }
        } else {
            vector<int> stubs(3 * n);
            for (int i = 0; i < n; ++i) stubs[3*i] = stubs[3*i+1] = stubs[3*i+2] = i;
            shuffle(stubs.begin(), stubs.end(), rng);
            for (int i = 0; i < 3 * n; i += 2) {
                int u = stubs[i], v = stubs[i + 1];
                if (u == v) { ok = false; break; }
                for (int k = 0; k < deg[u]; ++k) if (g.adj[u][k] == v) { ok = false; break; }
                if (!ok) break;
                g.adj[u][deg[u]++] = v;
                g.adj[v][deg[v]++] = u;
            }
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

static pair<int, int> count_c4_c8_capped(const CubicGraph& g) {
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
    cout << "=== EXPERIMENT 4: Adversarial SA Frontier Hunt (n = 64..78, general & bipartite) ===\n";
    for (bool bip : {false, true}) {
        cout << "  [" << (bip ? "BIPARTITE CUBIC" : "GENERAL CUBIC") << "]\n";
        for (int n : {64, 68, 72, 76, 78}) {
            int no48 = 0, no4816 = 0, alerts = 0, max_g = 0;
            #pragma omp parallel for schedule(dynamic) reduction(+:no48, no4816, alerts) reduction(max:max_g)
            for (int r = 0; r < restarts; ++r) {
                mt19937_64 rng(0xD1B54A32D192ED03ULL ^ ((uint64_t)n << 32) ^ ((uint64_t)bip << 48) ^ (uint64_t)r);
                CubicGraph g = random_cubic_graph(n, rng, bip);
                auto [c4, c8] = count_c4_c8_capped(g);
                int score = c4 * 100 + c8;
                int half = n / 2;
                for (int st = 0; st < steps && score > 0; ++st) {
                    int u = bip ? (int)(rng() % half) : (int)(rng() % n);
                    int v = g.adj[u][rng() % 3];
                    int x = bip ? (int)(rng() % half) : (int)(rng() % n);
                    int y = g.adj[x][rng() % 3];
                    if (bip) {
                        if (!do_2switch(g, u, v, y, x)) continue;
                    } else {
                        if (!do_2switch(g, u, v, x, y)) continue;
                    }
                    auto [nc4, nc8] = count_c4_c8_capped(g);
                    int nscore = nc4 * 100 + nc8;
                    if (nscore <= score || (rng() % 100 < 2)) score = nscore;
                    else {
                        if (bip) do_2switch(g, u, y, v, x);
                        else do_2switch(g, u, x, v, y);
                    }
                }
                if (score == 0) {
                    no48++;
                    int gr = compute_girth(g, false);
                    if (gr > max_g) max_g = gr;
                    if (!has_simple_cycle_len(g, 16, false, 2000000ULL)) {
                        no4816++;
                        if (!has_simple_cycle_len(g, 32, false, 2000000ULL)) {
                            alerts++;
                            #pragma omp critical
                            cout << "    !!! POTENTIAL COUNTEREXAMPLE at n=" << n << " bip=" << bip << " !!!\n";
                        }
                    }
                }
            }
            cout << "    n=" << n << " (" << restarts << "x" << steps << "): {4,8}-free=" << no48
                 << " (max_g=" << max_g << "), {4,8,16}-free=" << no4816
                 << ", {4,8,16,32}-free=" << alerts << "\n";
        }
    }
    cout << "\n";
}

int main(int argc, char** argv) {
    bool smoke = (argc >= 2 && string(argv[1]) == "--smoke");
    auto t0 = chrono::steady_clock::now();
    cout << "Wave 10 Free Agent #4 — ERDOS-64 OpenMP C++20 Siege (threads="
         << omp_get_max_threads() << ", mode=" << (smoke ? "SMOKE" : "FULL") << ")\n\n";
    run_experiment_1();
    run_experiment_2();
    if (smoke) {
        run_experiment_3({11, 13}, 12);
        run_experiment_4(10, 500);
    } else {
        run_experiment_3({23, 29, 31, 47, 53}, 48);
        run_experiment_4(200, 2500);
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Total wall time: " << fixed << setprecision(2)
         << chrono::duration<double>(t1 - t0).count() << " s\n";
    return 0;
}
