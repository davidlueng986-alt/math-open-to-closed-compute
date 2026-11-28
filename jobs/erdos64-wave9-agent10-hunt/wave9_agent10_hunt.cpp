#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Wave 9 Agent 10: High-Speed OpenMP C++20 Counterexample Hunter for Erdos Problem #64
// Targets:
//   (1) Non-solvable cubic Cayley expanders PSL_2(p) (p in {5,7,11,13})
//   (2) Open non-bipartite cubic frontier n in {32, 34, ..., 62} (only C4, C8, C16, C32 possible!)
//   (3) Open bipartite cubic frontier n in {60, 62} (immediately above arXiv:2608.02675 bound n <= 58!)

struct CubicGraph {
    int n;
    array<int, 3> adj[64];

    bool has_edge(int u, int v) const {
        return adj[u][0] == v || adj[u][1] == v || adj[u][2] == v;
    }

    bool valid() const {
        for (int u = 0; u < n; ++u) {
            int a = adj[u][0], b = adj[u][1], c = adj[u][2];
            if (a < 0 || a >= n || b < 0 || b >= n || c < 0 || c >= n) return false;
            if (a == u || b == u || c == u) return false;
            if (a == b || b == c || a == c) return false;
            if (!has_edge(a, u) || !has_edge(b, u) || !has_edge(c, u)) return false;
        }
        return true;
    }

    int count_c4() const {
        int tot = 0;
        for (int s = 0; s < n; ++s) {
            for (int i = 0; i < 3; ++i) {
                int u = adj[s][i];
                if (u <= s) continue;
                for (int j = 0; j < 3; ++j) {
                    int v = adj[u][j];
                    if (v <= s) continue;
                    for (int k = 0; k < 3; ++k) {
                        int w = adj[v][k];
                        if (w > s && w != u && u < w && has_edge(w, s)) tot++;
                    }
                }
            }
        }
        return tot;
    }

    int count_c8() const {
        int tot = 0;
        uint64_t masks[64][32];
        int cnt[64];
        for (int s = 0; s < n - 7; ++s) {
            memset(cnt, 0, sizeof(int) * n);
            auto dfs = [&](auto&& self, int u, int depth, uint64_t vis) -> void {
                if (depth == 4) {
                    uint64_t m = vis ^ (1ULL << u);
                    if (cnt[u] < 32) masks[u][cnt[u]++] = m;
                    return;
                }
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (v > s && !((vis >> v) & 1ULL)) {
                        self(self, v, depth + 1, vis | (1ULL << v));
                    }
                }
            };
            dfs(dfs, s, 0, 0ULL);
            for (int u = s + 1; u < n; ++u) {
                int c = cnt[u];
                for (int i = 0; i < c; ++i) {
                    uint64_t a = masks[u][i];
                    for (int j = i + 1; j < c; ++j) {
                        if ((a & masks[u][j]) == 0ULL) tot++;
                    }
                }
            }
        }
        return tot;
    }

    int count_c16(int cap = 1000000) const {
        int tot = 0;
        vector<uint64_t> masks[64];
        for (int s = 0; s < n - 15 && tot < cap; ++s) {
            for (int u = s + 1; u < n; ++u) masks[u].clear();
            auto dfs = [&](auto&& self, int u, int depth, uint64_t vis) -> void {
                if (depth == 8) {
                    masks[u].push_back(vis ^ (1ULL << u));
                    return;
                }
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (v > s && !((vis >> v) & 1ULL)) {
                        self(self, v, depth + 1, vis | (1ULL << v));
                    }
                }
            };
            dfs(dfs, s, 0, 0ULL);
            for (int u = s + 1; u < n && tot < cap; ++u) {
                const auto& mv = masks[u];
                int c = (int)mv.size();
                for (int i = 0; i < c; ++i) {
                    uint64_t a = mv[i];
                    for (int j = i + 1; j < c; ++j) {
                        if ((a & mv[j]) == 0ULL) {
                            tot++;
                            if (tot >= cap) return tot;
                        }
                    }
                }
            }
        }
        return tot;
    }

    bool has_c32_exact() const {
        if (n < 32) return false;
        vector<uint64_t> masks[64];
        for (int s = 0; s < n - 31; ++s) {
            for (int u = s + 1; u < n; ++u) masks[u].clear();
            auto dfs = [&](auto&& self, int u, int depth, uint64_t vis) -> void {
                if (depth == 16) {
                    masks[u].push_back(vis ^ (1ULL << u));
                    return;
                }
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (v > s && !((vis >> v) & 1ULL)) {
                        self(self, v, depth + 1, vis | (1ULL << v));
                    }
                }
            };
            dfs(dfs, s, 0, 0ULL);
            for (int u = s + 1; u < n; ++u) {
                auto& mv = masks[u];
                if (mv.size() < 2) continue;
                sort(mv.begin(), mv.end());
                mv.erase(unique(mv.begin(), mv.end()), mv.end());
                int c = (int)mv.size();
                for (int i = 0; i < c; ++i) {
                    uint64_t a = mv[i];
                    for (int j = i + 1; j < c; ++j) {
                        if ((a & mv[j]) == 0ULL) return true;
                    }
                }
            }
        }
        return false;
    }

    static CubicGraph random_cubic(int n, mt19937_64& rng, bool bipartite) {
        CubicGraph G;
        G.n = n;
        if (!bipartite) {
            vector<int> stubs(3 * n);
            for (int i = 0; i < n; ++i) stubs[3*i] = stubs[3*i+1] = stubs[3*i+2] = i;
            while (true) {
                shuffle(stubs.begin(), stubs.end(), rng);
                int deg[64] = {0};
                bool ok = true;
                for (int i = 0; i < 3 * n; i += 2) {
                    int u = stubs[i], v = stubs[i+1];
                    if (u == v) { ok = false; break; }
                    for (int k = 0; k < deg[u]; ++k) if (G.adj[u][k] == v) { ok = false; break; }
                    if (!ok) break;
                    G.adj[u][deg[u]++] = v;
                    G.adj[v][deg[v]++] = u;
                }
                if (ok) return G;
            }
        } else {
            int half = n / 2;
            vector<int> L(3 * half), R(3 * half);
            for (int i = 0; i < half; ++i) {
                L[3*i] = L[3*i+1] = L[3*i+2] = i;
                R[3*i] = R[3*i+1] = R[3*i+2] = half + i;
            }
            while (true) {
                shuffle(R.begin(), R.end(), rng);
                int deg[64] = {0};
                bool ok = true;
                for (int i = 0; i < 3 * half; ++i) {
                    int u = L[i], v = R[i];
                    for (int k = 0; k < deg[u]; ++k) if (G.adj[u][k] == v) { ok = false; break; }
                    if (!ok) break;
                    G.adj[u][deg[u]++] = v;
                    G.adj[v][deg[v]++] = u;
                }
                if (ok) return G;
            }
        }
    }

    bool try_switch(mt19937_64& rng, bool bipartite, int& o_u1, int& o_v1, int& o_u2, int& o_v2) {
        int half = n / 2;
        for (int tries = 0; tries < 25; ++tries) {
            int u1 = bipartite ? (int)(rng() % half) : (int)(rng() % n);
            int u2 = bipartite ? (int)(rng() % half) : (int)(rng() % n);
            if (u1 == u2) continue;
            int v1 = adj[u1][rng() % 3];
            int v2 = adj[u2][rng() % 3];
            if (v1 == v2 || u1 == v2 || u2 == v1) continue;
            if (has_edge(u1, v2) || has_edge(u2, v1)) continue;
            for (int k = 0; k < 3; ++k) if (adj[u1][k] == v1) { adj[u1][k] = v2; break; }
            for (int k = 0; k < 3; ++k) if (adj[v1][k] == u1) { adj[v1][k] = u2; break; }
            for (int k = 0; k < 3; ++k) if (adj[u2][k] == v2) { adj[u2][k] = v1; break; }
            for (int k = 0; k < 3; ++k) if (adj[v2][k] == u2) { adj[v2][k] = u1; break; }
            o_u1 = u1; o_v1 = v1; o_u2 = u2; o_v2 = v2;
            return true;
        }
        return false;
    }

    void undo_switch(int u1, int v1, int u2, int v2) {
        for (int k = 0; k < 3; ++k) if (adj[u1][k] == v2) { adj[u1][k] = v1; break; }
        for (int k = 0; k < 3; ++k) if (adj[v1][k] == u2) { adj[v1][k] = u1; break; }
        for (int k = 0; k < 3; ++k) if (adj[u2][k] == v1) { adj[u2][k] = v2; break; }
        for (int k = 0; k < 3; ++k) if (adj[v2][k] == u1) { adj[v2][k] = u2; break; }
    }

    void print_graph() const {
        cout << "GRAPH n=" << n << "\n";
        for (int u = 0; u < n; ++u) {
            cout << u << ": " << adj[u][0] << " " << adj[u][1] << " " << adj[u][2] << "\n";
        }
    }
};

struct Mat2 {
    int a, b, c, d;
    bool operator==(const Mat2& o) const { return a==o.a && b==o.b && c==o.c && d==o.d; }
    bool operator<(const Mat2& o) const { return tie(a,b,c,d) < tie(o.a,o.b,o.c,o.d); }
};

Mat2 canon_psl(Mat2 m, int p) {
    m.a = (m.a % p + p) % p; m.b = (m.b % p + p) % p;
    m.c = (m.c % p + p) % p; m.d = (m.d % p + p) % p;
    Mat2 neg{(p - m.a) % p, (p - m.b) % p, (p - m.c) % p, (p - m.d) % p};
    return (neg < m) ? neg : m;
}

Mat2 mul_psl(Mat2 x, Mat2 y, int p) {
    return canon_psl({x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
                      x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d}, p);
}

Mat2 inv_psl(Mat2 x, int p) {
    return canon_psl({x.d, -x.b, -x.c, x.a}, p);
}

int find_min_pow2_vt(int n, const vector<array<int, 3>>& adj) {
    for (int L : {4, 8, 16, 32, 64}) {
        if (L > n) break;
        if (L <= 16) {
            int half = L / 2;
            vector<vector<vector<int>>> paths(n);
            vector<int> cur;
            vector<char> vis(n, 0);
            vis[0] = 1;
            bool found = false;
            auto dfs = [&](auto&& self, int u, int d) -> void {
                if (found) return;
                if (d == half) {
                    for (const auto& prev : paths[u]) {
                        bool disj = true;
                        for (int x : prev) if (vis[x] && x != u) { disj = false; break; }
                        if (disj) { found = true; return; }
                    }
                    paths[u].push_back(cur);
                    return;
                }
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (!vis[v]) {
                        vis[v] = 1;
                        if (d + 1 < half) cur.push_back(v);
                        self(self, v, d + 1);
                        if (d + 1 < half) cur.pop_back();
                        vis[v] = 0;
                        if (found) return;
                    }
                }
            };
            dfs(dfs, 0, 0);
            if (found) return L;
        } else {
            vector<char> vis(n, 0);
            vis[0] = 1;
            bool found = false;
            long long steps = 0;
            auto dfs = [&](auto&& self, int u, int d) -> void {
                if (found || ++steps > 500000) return;
                if (d == L - 1) {
                    for (int k = 0; k < 3; ++k) if (adj[u][k] == 0) { found = true; return; }
                    return;
                }
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (!vis[v]) {
                        vis[v] = 1;
                        self(self, v, d + 1);
                        vis[v] = 0;
                        if (found) return;
                    }
                }
            };
            dfs(dfs, 0, 0);
            if (found) return L;
        }
    }
    return -1;
}

void sweep_psl2(int p) {
    vector<Mat2> elems;
    map<Mat2, int> id_map;
    for (int a = 0; a < p; ++a)
      for (int b = 0; b < p; ++b)
        for (int c = 0; c < p; ++c)
          for (int d = 0; d < p; ++d) {
              if ((a * d - b * c) % p == 1 || (a * d - b * c) % p == 1 - p) {
                  Mat2 m = canon_psl({a, b, c, d}, p);
                  if (!id_map.count(m)) {
                      id_map[m] = (int)elems.size();
                      elems.push_back(m);
                  }
              }
          }
    int n = (int)elems.size();
    Mat2 ID = canon_psl({1, 0, 0, 1}, p);
    vector<int> invs;
    for (int i = 0; i < n; ++i) {
        if (!(elems[i] == ID) && mul_psl(elems[i], elems[i], p) == ID) invs.push_back(i);
    }
    int b = invs[0];
    int tested_ab = 0, max_min_pow2 = 0, no_pow2_found = 0;
    for (int ai = 0; ai < n; ++ai) {
        if (elems[ai] == ID) continue;
        Mat2 a = elems[ai], A = inv_psl(a, p);
        if (a == A || a == elems[b]) continue;
        int Ai = id_map[A];
        vector<int> comp_id(n, -1);
        vector<int> comp;
        queue<int> q;
        int id0 = id_map[ID];
        comp_id[id0] = 0; comp.push_back(id0); q.push(id0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int g : {ai, Ai, b}) {
                int v = id_map[mul_psl(elems[u], elems[g], p)];
                if (comp_id[v] == -1) {
                    comp_id[v] = (int)comp.size();
                    comp.push_back(v);
                    q.push(v);
                }
            }
        }
        int cn = (int)comp.size();
        if (cn < 32) continue;
        vector<array<int, 3>> adj(cn);
        for (int i = 0; i < cn; ++i) {
            int u = comp[i];
            adj[i][0] = comp_id[id_map[mul_psl(elems[u], elems[ai], p)]];
            adj[i][1] = comp_id[id_map[mul_psl(elems[u], elems[Ai], p)]];
            adj[i][2] = comp_id[id_map[mul_psl(elems[u], elems[b], p)]];
        }
        tested_ab++;
        int mp = find_min_pow2_vt(cn, adj);
        if (mp == -1) {
            no_pow2_found++;
            cout << "ALERT PSL_2(" << p << ") cn=" << cn << " ai=" << ai << " NO POW2<=64 FOUND!\n";
        } else {
            if (mp > max_min_pow2) max_min_pow2 = mp;
        }
    }
    cout << "PSL_2(" << p << ") |G|=" << n << " tested_ab=" << tested_ab
         << " max_min_pow2=" << max_min_pow2 << " alerts=" << no_pow2_found << "\n";
}

int main(int argc, char** argv) {
    bool quick = (argc > 1 && string(argv[1]) == "--quick");
    int restarts = quick ? 2 : 12;
    int steps = quick ? 2500 : 20000;

    cout << "=== Wave 9 Agent 10 OpenMP Counterexample Hunter (threads=" << omp_get_max_threads()
         << ", restarts=" << restarts << ", steps=" << steps << ") ===\n";

    cout << "\n--- Part 1: Non-Solvable PSL_2(p) Cubic Cayley Sweep ---\n";
    vector<int> primes = quick ? vector<int>{5, 7} : vector<int>{5, 7, 11, 13};
    for (int p : primes) sweep_psl2(p);

    cout << "\n--- Part 2: Non-Bipartite Cubic Frontier n in [32, 62] ---\n";
    vector<int> ns = quick ? vector<int>{32, 36, 40}
                           : vector<int>{32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62};
    bool global_ce = false;
    for (int n : ns) {
        int best_c4 = 1e9, best_c8 = 1e9, best_c16 = 1e9;
        int hits_4816 = 0;
        #pragma omp parallel for schedule(dynamic)
        for (int r = 0; r < restarts; ++r) {
            if (global_ce) continue;
            mt19937_64 rng(1000003ULL * n + 97ULL * r + 7ULL);
            CubicGraph G = CubicGraph::random_cubic(n, rng, false);
            int c4 = G.count_c4();
            int c8 = G.count_c8();
            int c16 = (c4 == 0 && c8 <= 4) ? G.count_c16(10000) : 10000;
            long long cur_e = 2000LL * c4 + 100LL * c8 + c16;
            int loc_c4 = c4, loc_c8 = c8, loc_c16 = c16;
            for (int st = 0; st < steps && !global_ce; ++st) {
                int u1, v1, u2, v2;
                if (!G.try_switch(rng, false, u1, v1, u2, v2)) continue;
                int nc4 = G.count_c4();
                int nc8 = (nc4 <= c4 + 1) ? G.count_c8() : 1000;
                int nc16 = (nc4 == 0 && nc8 <= 4) ? G.count_c16(10000) : 10000;
                long long ne = 2000LL * nc4 + 100LL * nc8 + nc16;
                double temp = max(0.3, 15.0 * (1.0 - (double)st / steps));
                if (ne <= cur_e || exp((cur_e - ne) / temp) > (double)(rng() % 100000) / 100000.0) {
                    cur_e = ne; c4 = nc4; c8 = nc8; c16 = nc16;
                    if (tie(c4, c8, c16) < tie(loc_c4, loc_c8, loc_c16)) {
                        loc_c4 = c4; loc_c8 = c8; loc_c16 = c16;
                    }
                    if (c4 == 0 && c8 == 0 && c16 == 0) {
                        #pragma omp atomic
                        hits_4816++;
                        bool h32 = G.has_c32_exact();
                        #pragma omp critical
                        {
                            cout << "HIT {4,8,16}-FREE (non-bip) n=" << n << " restart=" << r
                                 << " step=" << st << " has_C32=" << h32 << "\n";
                            if (!h32 && G.valid()) {
                                cout << "!!! FULL COUNTEREXAMPLE FOUND AT n=" << n << " !!!\n";
                                G.print_graph();
                                global_ce = true;
                            }
                        }
                    }
                } else {
                    G.undo_switch(u1, v1, u2, v2);
                }
            }
            #pragma omp critical
            {
                if (tie(loc_c4, loc_c8, loc_c16) < tie(best_c4, best_c8, best_c16)) {
                    best_c4 = loc_c4; best_c8 = loc_c8; best_c16 = loc_c16;
                }
            }
        }
        cout << "NON-BIP n=" << n << " best(C4,C8,C16)=(" << best_c4 << "," << best_c8 << "," << best_c16
             << ") hits_4816free=" << hits_4816 << "\n" << flush;
    }

    cout << "\n--- Part 3: Open Bipartite Cubic Frontier n in {60, 62} ---\n";
    vector<int> bns = quick ? vector<int>{60} : vector<int>{60, 62};
    for (int n : bns) {
        int best_c4 = 1e9, best_c8 = 1e9, best_c16 = 1e9;
        int hits_4816 = 0;
        #pragma omp parallel for schedule(dynamic)
        for (int r = 0; r < restarts; ++r) {
            if (global_ce) continue;
            mt19937_64 rng(7000003ULL * n + 131ULL * r + 19ULL);
            CubicGraph G = CubicGraph::random_cubic(n, rng, true);
            int c4 = G.count_c4();
            int c8 = G.count_c8();
            int c16 = (c4 == 0 && c8 <= 4) ? G.count_c16(10000) : 10000;
            long long cur_e = 2000LL * c4 + 100LL * c8 + c16;
            int loc_c4 = c4, loc_c8 = c8, loc_c16 = c16;
            for (int st = 0; st < steps && !global_ce; ++st) {
                int u1, v1, u2, v2;
                if (!G.try_switch(rng, true, u1, v1, u2, v2)) continue;
                int nc4 = G.count_c4();
                int nc8 = (nc4 <= c4 + 1) ? G.count_c8() : 1000;
                int nc16 = (nc4 == 0 && nc8 <= 4) ? G.count_c16(10000) : 10000;
                long long ne = 2000LL * nc4 + 100LL * nc8 + nc16;
                double temp = max(0.3, 15.0 * (1.0 - (double)st / steps));
                if (ne <= cur_e || exp((cur_e - ne) / temp) > (double)(rng() % 100000) / 100000.0) {
                    cur_e = ne; c4 = nc4; c8 = nc8; c16 = nc16;
                    if (tie(c4, c8, c16) < tie(loc_c4, loc_c8, loc_c16)) {
                        loc_c4 = c4; loc_c8 = c8; loc_c16 = c16;
                    }
                    if (c4 == 0 && c8 == 0 && c16 == 0) {
                        #pragma omp atomic
                        hits_4816++;
                        bool h32 = G.has_c32_exact();
                        #pragma omp critical
                        {
                            cout << "HIT {4,8,16}-FREE (bip) n=" << n << " restart=" << r
                                 << " step=" << st << " has_C32=" << h32 << "\n";
                            if (!h32 && G.valid()) {
                                cout << "!!! FULL COUNTEREXAMPLE FOUND AT n=" << n << " (BIP) !!!\n";
                                G.print_graph();
                                global_ce = true;
                            }
                        }
                    }
                } else {
                    G.undo_switch(u1, v1, u2, v2);
                }
            }
            #pragma omp critical
            {
                if (tie(loc_c4, loc_c8, loc_c16) < tie(best_c4, best_c8, best_c16)) {
                    best_c4 = loc_c4; best_c8 = loc_c8; best_c16 = loc_c16;
                }
            }
        }
        cout << "BIP n=" << n << " best(C4,C8,C16)=(" << best_c4 << "," << best_c8 << "," << best_c16
             << ") hits_4816free=" << hits_4816 << "\n" << flush;
    }

    cout << "\nDONE. global_counterexample_found=" << (global_ce ? "YES" : "NO") << "\n";
    return 0;
}
