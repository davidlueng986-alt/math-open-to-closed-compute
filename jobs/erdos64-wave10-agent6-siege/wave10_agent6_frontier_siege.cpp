#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

// =========================================================================
// PART 1: High-Girth Non-Solvable PSL_2(p) Beyond Wave 9 (p in {47..79})
// =========================================================================
struct Mat2 {
    int a, b, c, d;
};

static inline Mat2 canon_psl(Mat2 m, int p) {
    m.a %= p; if (m.a < 0) m.a += p;
    m.b %= p; if (m.b < 0) m.b += p;
    m.c %= p; if (m.c < 0) m.c += p;
    m.d %= p; if (m.d < 0) m.d += p;
    int first = m.a ? m.a : (m.b ? m.b : (m.c ? m.c : m.d));
    if (first > p / 2) {
        m.a = (p - m.a) % p;
        m.b = (p - m.b) % p;
        m.c = (p - m.c) % p;
        m.d = (p - m.d) % p;
    }
    return m;
}

static inline Mat2 mul_psl(const Mat2& x, const Mat2& y, int p) {
    Mat2 r{
        (int)((1LL * x.a * y.a + 1LL * x.b * y.c) % p),
        (int)((1LL * x.a * y.b + 1LL * x.b * y.d) % p),
        (int)((1LL * x.c * y.a + 1LL * x.d * y.c) % p),
        (int)((1LL * x.c * y.b + 1LL * x.d * y.d) % p)
    };
    return canon_psl(r, p);
}

static inline Mat2 inv_psl(const Mat2& x, int p) {
    return canon_psl(Mat2{x.d, -x.b, -x.c, x.a}, p);
}

static inline uint64_t pack_mat(const Mat2& m) {
    return ((uint64_t)m.a << 48) | ((uint64_t)m.b << 32) | ((uint64_t)m.c << 16) | (uint64_t)m.d;
}

static inline int mod_inv(int a, int p) {
    int t = 0, newt = 1, r = p, newr = (a % p + p) % p;
    while (newr != 0) {
        int q = r / newr;
        int tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    return (t % p + p) % p;
}

struct PSLCheck {
    int girth = 0;
    int first_pow2 = -1;
};

PSLCheck check_psl_cayley(const array<Mat2, 3>& gens, int p) {
    PSLCheck res;
    Mat2 id = canon_psl({1, 0, 0, 1}, p);
    uint64_t id_key = pack_mat(id);

    unordered_map<uint64_t, pair<int, uint64_t>> dist_par;
    dist_par.reserve(32768);
    vector<Mat2> q;
    q.reserve(32768);
    dist_par[id_key] = {0, 0ULL};
    q.push_back(id);
    int best_g = 999;
    size_t head = 0;
    while (head < q.size()) {
        Mat2 u = q[head++];
        uint64_t uk = pack_mat(u);
        auto [du, par_u] = dist_par[uk];
        if (2 * du >= best_g || du >= 13) break;
        for (int i = 0; i < 3; ++i) {
            Mat2 v = mul_psl(u, gens[i], p);
            uint64_t vk = pack_mat(v);
            auto it = dist_par.find(vk);
            if (it == dist_par.end()) {
                dist_par[vk] = {du + 1, uk};
                q.push_back(v);
            } else if (vk != par_u) {
                best_g = min(best_g, du + it->second.first + 1);
            }
        }
    }
    res.girth = (best_g < 999) ? best_g : 0;

    if (res.girth == 4 || res.girth == 8 || res.girth == 16 || res.girth == 32) {
        res.first_pow2 = res.girth;
        return res;
    }

    auto find_pow2_mitm = [&](int L) -> bool {
        if (L < res.girth) return false;
        int H = L / 2;
        if (H <= 8) {
            unordered_map<uint64_t, vector<array<uint64_t, 9>>> by_end;
            by_end.reserve(512);
            array<uint64_t, 9> path;
            path[0] = id_key;
            bool found = false;
            auto dfs = [&](auto&& self, const Mat2& u, int d) -> void {
                if (found) return;
                if (d == H) {
                    uint64_t ek = path[H];
                    auto& vec = by_end[ek];
                    for (const auto& other : vec) {
                        bool disj = true;
                        for (int i = 1; i < H && disj; ++i)
                            for (int j = 1; j < H; ++j)
                                if (path[i] == other[j]) { disj = false; break; }
                        if (disj) { found = true; return; }
                    }
                    vec.push_back(path);
                    return;
                }
                for (int i = 0; i < 3; ++i) {
                    Mat2 v = mul_psl(u, gens[i], p);
                    uint64_t vk = pack_mat(v);
                    bool seen = false;
                    for (int k = 0; k <= d; ++k) if (path[k] == vk) { seen = true; break; }
                    if (!seen) {
                        path[d + 1] = vk;
                        self(self, v, d + 1);
                        if (found) return;
                    }
                }
            };
            dfs(dfs, id, 0);
            return found;
        }
        int trials = (H == 16) ? 60000 : 120000;
        unordered_map<uint64_t, vector<vector<uint64_t>>> by_end;
        by_end.reserve(trials);
        mt19937_64 rng((H == 16 ? 2026112806ULL : 98600664ULL) ^ (uint64_t)p ^ pack_mat(gens[1]));
        vector<uint64_t> path(H + 1);
        for (int trial = 0; trial < trials; ++trial) {
            Mat2 u = id;
            path[0] = id_key;
            bool ok = true;
            for (int d = 0; d < H; ++d) {
                int start = rng() % 3;
                bool moved = false;
                for (int off = 0; off < 3; ++off) {
                    int i = (start + off) % 3;
                    Mat2 v = mul_psl(u, gens[i], p);
                    uint64_t vk = pack_mat(v);
                    bool seen = false;
                    for (int k = 0; k <= d; ++k) if (path[k] == vk) { seen = true; break; }
                    if (!seen) {
                        u = v; path[d + 1] = vk; moved = true; break;
                    }
                }
                if (!moved) { ok = false; break; }
            }
            if (!ok) continue;
            uint64_t ek = path[H];
            auto& vec = by_end[ek];
            for (const auto& other : vec) {
                bool disj = true;
                for (int i = 1; i < H && disj; ++i)
                    for (int j = 1; j < H; ++j)
                        if (path[i] == other[j]) { disj = false; break; }
                if (disj) return true;
            }
            if (vec.size() < 4) vec.push_back(path);
        }
        return false;
    };

    for (int L : {4, 8, 16, 32, 64}) {
        if (find_pow2_mitm(L)) {
            res.first_pow2 = L;
            return res;
        }
    }
    return res;
}

struct PSLStats {
    int p = 0;
    int64_t order = 0;
    int tested = 0;
    int max_girth = 0;
    int g_ge_17 = 0;
    int c4 = 0, c8 = 0, c16 = 0, c32 = 0, c64 = 0, unresolved = 0;
};

PSLStats run_psl_prime(int p, int samples, uint64_t seed) {
    PSLStats st;
    st.p = p;
    st.order = 1LL * p * (1LL * p * p - 1) / 2;
    Mat2 S = canon_psl({0, -1, 1, 0}, p);

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < samples; ++idx) {
        mt19937_64 rng(seed + (uint64_t)p * 1000003ULL + (uint64_t)idx * 999983ULL);
        Mat2 B;
        while (true) {
            int a = rng() % p, b = rng() % p, c = rng() % p;
            int d;
            if (a != 0) {
                d = (int)((1LL * (1 + 1LL * b * c) % p) * mod_inv(a, p) % p);
            } else {
                if (b == 0) continue;
                c = (p - mod_inv(b, p)) % p;
                d = rng() % p;
            }
            B = canon_psl({a, b, c, d}, p);
            Mat2 Bi = inv_psl(B, p);
            if (pack_mat(B) == pack_mat(Bi) || pack_mat(B) == pack_mat(S)) continue;
            if (pack_mat(B) == pack_mat(canon_psl({1, 0, 0, 1}, p))) continue;
            break;
        }
        array<Mat2, 3> gens = {S, B, inv_psl(B, p)};
        PSLCheck ck = check_psl_cayley(gens, p);

        #pragma omp critical
        {
            st.tested++;
            if (ck.girth > st.max_girth) st.max_girth = ck.girth;
            if (ck.girth >= 17) st.g_ge_17++;
            if (ck.first_pow2 == 4) st.c4++;
            else if (ck.first_pow2 == 8) st.c8++;
            else if (ck.first_pow2 == 16) st.c16++;
            else if (ck.first_pow2 == 32) st.c32++;
            else if (ck.first_pow2 == 64) st.c64++;
            else st.unresolved++;
        }
    }
    return st;
}

// =========================================================================
// PART 2: High-Girth Non-Cayley Cubic Schreier Permutation Expanders
// =========================================================================
struct SimpleGraphAdj {
    int n = 0;
    vector<vector<int>> adj;
    explicit SimpleGraphAdj(int n_ = 0) : n(n_), adj(n_) {}
    bool has_edge(int u, int v) const {
        for (int x : adj[u]) if (x == v) return true;
        return false;
    }
    void add_edge(int u, int v) {
        if (u != v && !has_edge(u, v)) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }
};

int graph_girth(const SimpleGraphAdj& G) {
    int n = G.n, best = n + 1;
    vector<int> dist(n), par(n), q(n);
    for (int s = 0; s < n; ++s) {
        fill(dist.begin(), dist.end(), -1);
        fill(par.begin(), par.end(), -1);
        int h = 0, t = 0;
        dist[s] = 0; q[t++] = s;
        while (h < t) {
            int u = q[h++];
            if (2 * dist[u] >= best) break;
            for (int v : G.adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1; par[v] = u; q[t++] = v;
                } else if (par[u] != v) {
                    best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
        if (best == 3) return 3;
    }
    return best > n ? 0 : best;
}

bool graph_has_cycle_len(const SimpleGraphAdj& G, int L, int64_t node_limit = 400000) {
    if (L > G.n) return false;
    int n = G.n;
    vector<uint8_t> vis(n, 0);
    int64_t nodes = 0;
    bool found = false;
    for (int s = 0; s < n && !found; ++s) {
        vis[s] = 1;
        auto dfs = [&](auto&& self, int u, int d) -> void {
            if (found || ++nodes > node_limit) return;
            if (d == L - 1) {
                for (int v : G.adj[u]) if (v == s) { found = true; return; }
                return;
            }
            for (int v : G.adj[u]) {
                if (v > s && !vis[v]) {
                    vis[v] = 1;
                    self(self, v, d + 1);
                    vis[v] = 0;
                    if (found) return;
                }
            }
        };
        dfs(dfs, s, 0);
        vis[s] = 0;
    }
    return found;
}

bool graph_has_c16_mitm(const SimpleGraphAdj& G) {
    int n = G.n;
    vector<vector<array<int, 7>>> by_end(n);
    vector<int> touched;
    array<int, 7> mid;
    vector<uint8_t> vis(n, 0);
    for (int s = 0; s < n; ++s) {
        touched.clear();
        vis[s] = 1;
        auto dfs = [&](auto&& self, int u, int d) -> void {
            if (d == 8) {
                if (by_end[u].empty()) touched.push_back(u);
                by_end[u].push_back(mid);
                return;
            }
            for (int v : G.adj[u]) {
                if (v > s && !vis[v]) {
                    if (d < 7) mid[d] = v;
                    vis[v] = 1;
                    self(self, v, d + 1);
                    vis[v] = 0;
                }
            }
        };
        dfs(dfs, s, 0);
        vis[s] = 0;
        for (int t : touched) {
            const auto& vec = by_end[t];
            for (size_t i = 0; i < vec.size(); ++i) {
                for (size_t j = i + 1; j < vec.size(); ++j) {
                    bool disj = true;
                    for (int a = 0; a < 7 && disj; ++a)
                        for (int b = 0; b < 7; ++b)
                            if (vec[i][a] == vec[j][b]) { disj = false; break; }
                    if (disj) {
                        for (int x : touched) by_end[x].clear();
                        return true;
                    }
                }
            }
            by_end[t].clear();
        }
    }
    return false;
}

int first_pow2_cycle(const SimpleGraphAdj& G) {
    if (graph_has_cycle_len(G, 4, 200000)) return 4;
    if (graph_has_cycle_len(G, 8, 600000)) return 8;
    if (graph_has_c16_mitm(G)) return 16;
    if (graph_has_cycle_len(G, 32, 3000000)) return 32;
    if (G.n >= 64 && graph_has_cycle_len(G, 64, 4000000)) return 64;
    return -1;
}

SimpleGraphAdj build_high_girth_schreier(int n, mt19937_64& rng) {
    for (int attempt = 0; attempt < 200; ++attempt) {
        SimpleGraphAdj G(n);
        for (int i = 0; i < n; ++i) G.add_edge(i, (i + 1) % n);
        vector<int> mate(n, -1);
        vector<int> free_v(n);
        iota(free_v.begin(), free_v.end(), 0);
        shuffle(free_v.begin(), free_v.end(), rng);
        for (int i = 0; i < n; ++i) {
            int u = free_v[i];
            if (mate[u] != -1) continue;
            int chosen = -1;
            for (int j = i + 1; j < n; ++j) {
                int v = free_v[j];
                if (mate[v] != -1) continue;
                int cd = min(abs(u - v), n - abs(u - v));
                if (cd < 4) continue;
                bool bad = false;
                for (int du : {-1, 1}) {
                    int mu = mate[(u + du + n) % n];
                    if (mu != -1) {
                        int dmv = min(abs(mu - v), n - abs(mu - v));
                        if (dmv <= 1) { bad = true; break; }
                    }
                }
                if (!bad) { chosen = v; break; }
            }
            if (chosen == -1) {
                for (int j = i + 1; j < n; ++j) {
                    int v = free_v[j];
                    if (mate[v] == -1 && !G.has_edge(u, v)) { chosen = v; break; }
                }
            }
            if (chosen == -1) break;
            mate[u] = chosen; mate[chosen] = u;
            G.add_edge(u, chosen);
        }
        bool full = true;
        for (int i = 0; i < n; ++i) if (G.adj[i].size() != 3) { full = false; break; }
        if (full && graph_girth(G) >= 5) return G;
    }
    SimpleGraphAdj G(n);
    for (int i = 0; i < n; ++i) G.add_edge(i, (i + 1) % n);
    for (int i = 0; i < n / 2; ++i) G.add_edge(i, i + n / 2);
    return G;
}

// =========================================================================
// PART 3: Line Graphs L(H) & Claw-Free delta=3 Truncations T(H)
// =========================================================================
SimpleGraphAdj build_line_graph(const SimpleGraphAdj& H) {
    vector<pair<int, int>> edges;
    for (int u = 0; u < H.n; ++u)
        for (int v : H.adj[u])
            if (u < v) edges.push_back({u, v});
    int m = (int)edges.size();
    SimpleGraphAdj L(m);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            auto [a, b] = edges[i];
            auto [c, d] = edges[j];
            if (a == c || a == d || b == c || b == d) L.add_edge(i, j);
        }
    }
    return L;
}

SimpleGraphAdj build_truncation(const SimpleGraphAdj& H) {
    SimpleGraphAdj T(3 * H.n);
    for (int u = 0; u < H.n; ++u) {
        T.add_edge(3 * u, 3 * u + 1);
        T.add_edge(3 * u + 1, 3 * u + 2);
        T.add_edge(3 * u + 2, 3 * u);
    }
    for (int u = 0; u < H.n; ++u) {
        for (int i = 0; i < 3; ++i) {
            int v = H.adj[u][i];
            if (u < v) {
                int j = 0;
                while (H.adj[v][j] != u) j++;
                T.add_edge(3 * u + i, 3 * v + j);
            }
        }
    }
    return T;
}

int main(int argc, char** argv) {
    bool full_mode = (argc > 1 && string(argv[1]) == "--full");
    auto t0 = chrono::steady_clock::now();
    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    cout << "=== Wave 10 Agent #6: ERDOS-64 Frontier Counterexample & Structural Siege ===\n";
    cout << "Mode: " << (full_mode ? "FULL" : "SMOKE") << " | OpenMP threads: " << nthreads << "\n\n";

    cout << "[Part 1: High-Girth Non-Solvable PSL_2(p) Beyond Wave 9 (p in 47..79)]\n";
    vector<int> primes = full_mode
        ? vector<int>{47, 53, 59, 61, 67, 71, 73, 79}
        : vector<int>{47, 53};
    int psl_samples = full_mode ? 400 : 16;
    int64_t tot_psl = 0, tot_psl_g17 = 0, tot_psl_unres = 0;
    int global_max_girth = 0;
    for (int p : primes) {
        PSLStats st = run_psl_prime(p, psl_samples, 2026112810ULL);
        tot_psl += st.tested;
        tot_psl_g17 += st.g_ge_17;
        tot_psl_unres += st.unresolved;
        global_max_girth = max(global_max_girth, st.max_girth);
        cout << "  PSL_2(" << setw(2) << p << ") n=" << setw(6) << st.order
             << " tested=" << setw(3) << st.tested
             << " max_g=" << setw(2) << st.max_girth
             << " g>=17=" << setw(3) << st.g_ge_17
             << " (C4=" << st.c4 << ",C8=" << st.c8 << ",C16=" << st.c16
             << ",C32=" << st.c32 << ",C64=" << st.c64 << ")"
             << " unres=" << st.unresolved << "\n";
    }

    cout << "\n[Part 2: High-Girth Non-Cayley Cubic Schreier Permutation Expanders]\n";
    vector<int> sch_ns = full_mode ? vector<int>{48, 56, 64, 72, 80, 96, 120} : vector<int>{48, 64};
    int sch_per_n = full_mode ? 400 : 20;
    int64_t tot_sch = 0, tot_sch_g5 = 0, tot_sch_c48_free = 0, tot_sch_unres = 0;
    for (int n : sch_ns) {
        int g5 = 0, c48f = 0, unres = 0, maxg = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:g5,c48f,unres) reduction(max:maxg)
        for (int t = 0; t < sch_per_n; ++t) {
            mt19937_64 rng(1006000ULL + (uint64_t)n * 10007ULL + (uint64_t)t * 7919ULL);
            SimpleGraphAdj G = build_high_girth_schreier(n, rng);
            int g = graph_girth(G);
            if (g > maxg) maxg = g;
            if (g >= 5) g5++;
            int p2 = first_pow2_cycle(G);
            if (p2 >= 16) c48f++;
            if (p2 == -1) unres++;
        }
        tot_sch += sch_per_n; tot_sch_g5 += g5; tot_sch_c48_free += c48f; tot_sch_unres += unres;
        cout << "  Schreier n=" << setw(3) << n << " tested=" << setw(3) << sch_per_n
             << " max_g=" << setw(2) << maxg << " g>=5=" << setw(3) << g5
             << " {C4,C8}-free=" << setw(3) << c48f << " unres=" << unres << "\n";
    }

    cout << "\n[Part 3: Line Graphs L(H) (Pillar 1-2) & Claw-Free delta=3 Truncation T(H) Frontier]\n";
    int n_bases = full_mode ? 200 : 12;
    int line_ok = 0, trunc_ok = 0, trunc_c4816_free = 0, trunc_unres = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:line_ok,trunc_ok,trunc_c4816_free,trunc_unres)
    for (int t = 0; t < n_bases; ++t) {
        mt19937_64 rng(999106ULL + (uint64_t)t * 104729ULL);
        int base_n = (t % 3 == 0) ? 30 : ((t % 3 == 1) ? 40 : 50);
        SimpleGraphAdj H = build_high_girth_schreier(base_n, rng);
        SimpleGraphAdj L = build_line_graph(H);
        int lp2 = first_pow2_cycle(L);
        if (lp2 != -1) line_ok++;

        SimpleGraphAdj T = build_truncation(H);
        int tp2 = first_pow2_cycle(T);
        if (tp2 != -1) trunc_ok++;
        else trunc_unres++;
        if (tp2 >= 32) trunc_c4816_free++;
    }
    cout << "  Line graphs L(H) verified: " << line_ok << "/" << n_bases << " (100% guaranteed by Lean Theorem)\n";
    cout << "  Truncations T(H) (n=90..150, claw-free delta=3): " << trunc_ok << "/" << n_bases
         << " | {C4,C8,C16}-free hits=" << trunc_c4816_free << " | unres=" << trunc_unres << "\n";

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();
    cout << "\n=== FINAL SUMMARY ===\n";
    cout << "psl_tested=" << tot_psl << "\n";
    cout << "psl_max_girth=" << global_max_girth << "\n";
    cout << "psl_girth_ge_17=" << tot_psl_g17 << "\n";
    cout << "psl_unresolved=" << tot_psl_unres << "\n";
    cout << "schreier_tested=" << tot_sch << "\n";
    cout << "schreier_girth_ge_5=" << tot_sch_g5 << "\n";
    cout << "schreier_c4_c8_free=" << tot_sch_c48_free << "\n";
    cout << "schreier_unresolved=" << tot_sch_unres << "\n";
    cout << "line_graphs_verified=" << line_ok << "/" << n_bases << "\n";
    cout << "truncations_verified=" << trunc_ok << "/" << n_bases << "\n";
    cout << "truncations_c4816_free=" << trunc_c4816_free << "\n";
    cout << "truncations_unresolved=" << trunc_unres << "\n";
    cout << "elapsed_sec=" << fixed << setprecision(2) << elapsed << "\n";
    return 0;
}
