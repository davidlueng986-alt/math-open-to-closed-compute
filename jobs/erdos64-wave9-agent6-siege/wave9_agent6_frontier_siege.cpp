#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

struct CubicGraph {
    int n = 0;
    vector<array<int, 3>> adj;
    vector<int> deg;

    CubicGraph() = default;
    explicit CubicGraph(int n_) : n(n_), adj(n_, {-1, -1, -1}), deg(n_, 0) {}

    bool has_edge(int u, int v) const {
        for (int i = 0; i < deg[u]; ++i)
            if (adj[u][i] == v) return true;
        return false;
    }

    bool add_edge(int u, int v) {
        if (u == v || deg[u] >= 3 || deg[v] >= 3 || has_edge(u, v)) return false;
        adj[u][deg[u]++] = v;
        adj[v][deg[v]++] = u;
        return true;
    }

    bool is_valid_cubic() const {
        if (n < 4 || (n & 1)) return false;
        for (int u = 0; u < n; ++u) {
            if (deg[u] != 3) return false;
            for (int i = 0; i < 3; ++i) {
                int v = adj[u][i];
                if (v < 0 || v >= n || v == u) return false;
                for (int j = i + 1; j < 3; ++j)
                    if (adj[u][j] == v) return false;
                if (!has_edge(v, u)) return false;
            }
        }
        return true;
    }
};

int compute_girth(const CubicGraph& G) {
    int n = G.n;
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
            for (int i = 0; i < 3; ++i) {
                int v = G.adj[u][i];
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q[tail++] = v;
                } else if (par[u] != v) {
                    best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
        if (best == 3) return 3;
    }
    return best > n ? 0 : best;
}

struct CycleCounter {
    const CubicGraph& G;
    int n, target_L, cap;
    int64_t count = 0;
    vector<uint8_t> vis;

    CycleCounter(const CubicGraph& G_, int L_, int cap_ = 0)
        : G(G_), n(G_.n), target_L(L_), cap(cap_), vis(G_.n, 0) {}

    void dfs(int s, int u, int depth) {
        if (cap > 0 && count >= cap) return;
        if (depth == target_L - 1) {
            for (int i = 0; i < 3; ++i)
                if (G.adj[u][i] == s) { count++; return; }
            return;
        }
        for (int i = 0; i < 3; ++i) {
            int v = G.adj[u][i];
            if (v > s && !vis[v]) {
                vis[v] = 1;
                dfs(s, v, depth + 1);
                vis[v] = 0;
                if (cap > 0 && count >= cap) return;
            }
        }
    }

    int64_t run() {
        count = 0;
        for (int s = 0; s < n; ++s) {
            vis[s] = 1;
            for (int i = 0; i < 3; ++i) {
                int v = G.adj[s][i];
                if (v > s) {
                    vis[v] = 1;
                    dfs(s, v, 1);
                    vis[v] = 0;
                    if (cap > 0 && count >= cap) {
                        vis[s] = 0;
                        return count / 2 + (count & 1);
                    }
                }
            }
            vis[s] = 0;
        }
        return count / 2;
    }
};

int64_t count_C4(const CubicGraph& G) {
    int64_t total = 0;
    for (int u = 0; u < G.n; ++u) {
        for (int v = u + 1; v < G.n; ++v) {
            int common = 0;
            for (int i = 0; i < 3; ++i) {
                int a = G.adj[u][i];
                for (int j = 0; j < 3; ++j)
                    if (a == G.adj[v][j]) common++;
            }
            total += common * (common - 1) / 2;
        }
    }
    return total / 2;
}

int64_t count_C8(const CubicGraph& G, int cap = 0) {
    CycleCounter cc(G, 8, cap);
    return cc.run();
}

struct PathMask { uint64_t lo, hi; };

int64_t count_C16_mitm(const CubicGraph& G, int64_t cap = 0) {
    int n = G.n;
    if (n > 128) {
        CycleCounter cc(G, 16, (int)cap);
        return cc.run();
    }
    int64_t total = 0;
    vector<vector<PathMask>> by_end(n);
    vector<int> touched;
    touched.reserve(256);

    for (int s = 0; s < n; ++s) {
        touched.clear();
        auto dfs8 = [&](auto&& self, int u, int depth, uint64_t lo, uint64_t hi) -> void {
            if (depth == 8) {
                if (by_end[u].empty()) touched.push_back(u);
                uint64_t ilo = lo, ihi = hi;
                if (u < 64) ilo &= ~(1ULL << u); else ihi &= ~(1ULL << (u - 64));
                by_end[u].push_back({ilo, ihi});
                return;
            }
            for (int i = 0; i < 3; ++i) {
                int v = G.adj[u][i];
                if (v <= s) continue;
                bool used = (v < 64) ? ((lo >> v) & 1ULL) : ((hi >> (v - 64)) & 1ULL);
                if (!used) {
                    uint64_t nlo = lo, nhi = hi;
                    if (v < 64) nlo |= (1ULL << v); else nhi |= (1ULL << (v - 64));
                    self(self, v, depth + 1, nlo, nhi);
                }
            }
        };
        dfs8(dfs8, s, 0, 0ULL, 0ULL);

        for (int t : touched) {
            const auto& vec = by_end[t];
            size_t sz = vec.size();
            for (size_t i = 0; i < sz; ++i) {
                uint64_t alo = vec[i].lo, ahi = vec[i].hi;
                for (size_t j = i + 1; j < sz; ++j) {
                    if (((alo & vec[j].lo) | (ahi & vec[j].hi)) == 0ULL) {
                        total++;
                        if (cap > 0 && total >= cap) {
                            for (int x : touched) by_end[x].clear();
                            return total;
                        }
                    }
                }
            }
            by_end[t].clear();
        }
    }
    return total;
}

bool has_cycle_len(const CubicGraph& G, int L, int64_t node_limit = 5000000) {
    if (L > G.n) return false;
    int n = G.n;
    vector<vector<int>> dist(n, vector<int>(n, 1000));
    vector<int> q(n);
    for (int s = 0; s < n; ++s) {
        int h = 0, t = 0;
        dist[s][s] = 0;
        q[t++] = s;
        while (h < t) {
            int u = q[h++];
            for (int i = 0; i < 3; ++i) {
                int v = G.adj[u][i];
                if (dist[s][v] == 1000) {
                    dist[s][v] = dist[s][u] + 1;
                    q[t++] = v;
                }
            }
        }
    }
    vector<uint8_t> vis(n, 0);
    int64_t nodes = 0;
    bool found = false;
    for (int s = 0; s < n && !found; ++s) {
        vis[s] = 1;
        auto dfs = [&](auto&& self, int u, int depth) -> void {
            if (found || ++nodes > node_limit) return;
            int rem = L - depth;
            if (dist[u][s] > rem) return;
            if (depth == L - 1) {
                for (int i = 0; i < 3; ++i)
                    if (G.adj[u][i] == s) { found = true; return; }
                return;
            }
            for (int i = 0; i < 3; ++i) {
                int v = G.adj[u][i];
                if (v > s && !vis[v] && dist[v][s] <= rem - 1) {
                    vis[v] = 1;
                    self(self, v, depth + 1);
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

CubicGraph random_cubic(int n, mt19937_64& rng) {
    vector<int> stubs(3 * n);
    for (int i = 0; i < n; ++i) {
        stubs[3 * i] = i;
        stubs[3 * i + 1] = i;
        stubs[3 * i + 2] = i;
    }
    while (true) {
        shuffle(stubs.begin(), stubs.end(), rng);
        CubicGraph G(n);
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            if (!G.add_edge(stubs[i], stubs[i + 1])) { ok = false; break; }
        }
        if (ok) return G;
    }
}

bool try_2switch(CubicGraph& G, int u1, int i1, int u2, int i2) {
    int v1 = G.adj[u1][i1];
    int v2 = G.adj[u2][i2];
    if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) return false;
    if (G.has_edge(u1, v2) || G.has_edge(u2, v1)) return false;

    auto replace_nb = [&](int a, int old_b, int new_b) {
        for (int k = 0; k < 3; ++k)
            if (G.adj[a][k] == old_b) { G.adj[a][k] = new_b; return; }
    };
    replace_nb(u1, v1, v2);
    replace_nb(v1, u1, u2);
    replace_nb(u2, v2, v1);
    replace_nb(v2, u2, u1);
    return true;
}

void undo_2switch(CubicGraph& G, int u1, int v1, int u2, int v2) {
    auto replace_nb = [&](int a, int old_b, int new_b) {
        for (int k = 0; k < 3; ++k)
            if (G.adj[a][k] == old_b) { G.adj[a][k] = new_b; return; }
    };
    replace_nb(u1, v2, v1);
    replace_nb(v1, u2, u1);
    replace_nb(u2, v1, v2);
    replace_nb(v2, u1, u2);
}

// =========================================================================
// PART 1: Adversarial 2-Switch SA Hunter on Cubic Frontier n in [50..76]
// =========================================================================
struct SAResult {
    int n = 0;
    int64_t best_c4 = 1e9, best_c8 = 1e9, best_c16 = 1e9;
    int64_t best_score = 1e18;
    int best_girth = 0;
    int c4_c8_free_hits = 0;
    int c4_c8_c16_free_hits = 0;
    int full_ce_hits = 0;
    int64_t total_moves = 0;
};

SAResult run_sa_for_n(int n, int restarts, int steps_per_restart, uint64_t seed_base) {
    SAResult res;
    res.n = n;

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        mt19937_64 rng(seed_base + (uint64_t)n * 1000003ULL + (uint64_t)r * 999983ULL);
        CubicGraph G = random_cubic(n, rng);

        auto eval = [&](const CubicGraph& H, int64_t& c4, int64_t& c8, int64_t& c16) -> int64_t {
            c4 = count_C4(H);
            if (c4 > 2) { c8 = -1; c16 = -1; return c4 * 1000000LL + 500000LL; }
            c8 = count_C8(H, 60);
            if (c4 > 0 || c8 > 4) { c16 = -1; return c4 * 1000000LL + c8 * 5000LL + 2000LL; }
            c16 = count_C16_mitm(H, 2000);
            return c4 * 1000000LL + c8 * 5000LL + c16;
        };

        int64_t cur_c4, cur_c8, cur_c16;
        int64_t cur_score = eval(G, cur_c4, cur_c8, cur_c16);

        int64_t local_best_score = cur_score;
        int64_t local_best_c4 = cur_c4, local_best_c8 = cur_c8, local_best_c16 = cur_c16;
        int local_best_girth = 0;
        int local_c48_free = 0, local_c4816_free = 0, local_ce = 0;
        int64_t local_moves = 0;

        uniform_real_distribution<double> u01(0.0, 1.0);
        for (int step = 0; step < steps_per_restart; ++step) {
            int u1 = rng() % n, i1 = rng() % 3;
            int u2 = rng() % n, i2 = rng() % 3;
            int v1 = G.adj[u1][i1], v2 = G.adj[u2][i2];
            if (!try_2switch(G, u1, i1, u2, i2)) continue;
            local_moves++;

            int64_t nc4, nc8, nc16;
            int64_t nscore = eval(G, nc4, nc8, nc16);

            double progress = (double)step / (double)steps_per_restart;
            double temp = (cur_c4 > 0) ? (50000.0 * (1.0 - progress) + 500.0)
                        : (cur_c8 > 0) ? (2000.0 * (1.0 - progress) + 50.0)
                                       : (60.0 * pow(0.015, progress));

            bool accept = (nscore <= cur_score) || (u01(rng) < exp((double)(cur_score - nscore) / temp));
            if (accept) {
                cur_score = nscore; cur_c4 = nc4; cur_c8 = nc8; cur_c16 = nc16;
                if (nc4 == 0 && nc8 == 0) {
                    local_c48_free++;
                    if (nc16 == 0) {
                        int64_t ec4 = count_C4(G);
                        int64_t ec8 = count_C8(G, 0);
                        int64_t ec16 = count_C16_mitm(G, 0);
                        if (ec4 == 0 && ec8 == 0 && ec16 == 0) {
                            local_c4816_free++;
                            bool has32 = has_cycle_len(G, 32);
                            bool has64 = (n >= 64) ? has_cycle_len(G, 64) : false;
                            if (!has32 && !has64) {
                                local_ce++;
                                #pragma omp critical
                                cout << "!!! COUNTEREXAMPLE FOUND n=" << n
                                     << " g=" << compute_girth(G) << " !!!\n";
                            } else {
                                #pragma omp critical
                                cout << "!!! NEW f(4) RECORD CANDIDATE n=" << n
                                     << " g=" << compute_girth(G)
                                     << " C4=0 C8=0 C16=0 hasC32=" << has32 << " !!!\n";
                            }
                        }
                    }
                }
                if (nscore < local_best_score) {
                    local_best_score = nscore;
                    local_best_c4 = nc4; local_best_c8 = nc8; local_best_c16 = nc16;
                    if (nc4 == 0 && nc8 == 0) local_best_girth = compute_girth(G);
                }
            } else {
                undo_2switch(G, u1, v1, u2, v2);
            }
        }

        #pragma omp critical
        {
            res.total_moves += local_moves;
            res.c4_c8_free_hits += local_c48_free;
            res.c4_c8_c16_free_hits += local_c4816_free;
            res.full_ce_hits += local_ce;
            if (local_best_score < res.best_score) {
                res.best_score = local_best_score;
                res.best_c4 = local_best_c4;
                res.best_c8 = local_best_c8;
                res.best_c16 = local_best_c16;
                res.best_girth = local_best_girth;
            }
        }
    }
    return res;
}

// =========================================================================
// PART 2: Non-Abelian Affine Group Aff(F_p, q) + S_5 / A_5 Cubic Cayley Expanders
// =========================================================================
struct CayleyStats {
    string name;
    int n = 0;
    int tested = 0;
    int valid_g5 = 0;
    int max_girth = 0;
    int64_t min_c8_at_g5 = 1e9;
    int64_t min_c16_at_c48free = 1e9;
    int c4_c8_free = 0;
    int c4_c8_c16_free = 0;
};

int mod_pow(int a, int e, int m) {
    int r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = (int)((1LL * r * a) % m);
        a = (int)((1LL * a * a) % m);
        e >>= 1;
    }
    return r;
}

CayleyStats test_affine_cayley(int p, int q) {
    CayleyStats st;
    st.name = "Aff(F_" + to_string(p) + ", q=" + to_string(q) + ")";
    st.n = p * q;
    int r = -1;
    for (int cand = 2; cand < p; ++cand) {
        if (mod_pow(cand, q, p) != 1) continue;
        bool prim = true;
        for (int d = 1; d < q; ++d)
            if (q % d == 0 && mod_pow(cand, d, p) == 1) { prim = false; break; }
        if (prim) { r = cand; break; }
    }
    if (r == -1 || (q % 2 != 0)) return st;
    int half = q / 2;
    vector<int> rpow(q);
    rpow[0] = 1;
    for (int i = 1; i < q; ++i) rpow[i] = (rpow[i - 1] * r) % p;

    auto mul = [&](int id1, int id2) {
        int x1 = id1 / q, k1 = id1 % q;
        int x2 = id2 / q, k2 = id2 % q;
        return ((x1 + rpow[k1] * x2) % p) * q + ((k1 + k2) % q);
    };
    auto inv = [&](int id) {
        int x = id / q, k = id % q;
        int ik = (q - k) % q;
        return ((p - (rpow[ik] * x) % p) % p) * q + ik;
    };

    int s0 = half;
    for (int k = 1; k < q; ++k) {
        if (k == half) continue;
        for (int b = 0; b < p; ++b) {
            int g = b * q + k;
            int gi = inv(g);
            if (g == gi || g == s0 || gi == s0) continue;
            CubicGraph G(p * q);
            bool ok = true;
            for (int u = 0; u < p * q; ++u) {
                int v1 = mul(u, s0), v2 = mul(u, g), v3 = mul(u, gi);
                if (v1 == u || v2 == u || v3 == u || v1 == v2 || v1 == v3 || v2 == v3) {
                    ok = false; break;
                }
                G.adj[u] = {v1, v2, v3};
                G.deg[u] = 3;
            }
            if (!ok) continue;
            st.tested++;
            int gir = compute_girth(G);
            if (gir > st.max_girth) st.max_girth = gir;
            if (gir >= 5) {
                st.valid_g5++;
                int64_t c8 = count_C8(G, 200);
                if (c8 < st.min_c8_at_g5) st.min_c8_at_g5 = c8;
                if (c8 == 0) {
                    st.c4_c8_free++;
                    int64_t c16 = count_C16_mitm(G, 2000);
                    if (c16 < st.min_c16_at_c48free) st.min_c16_at_c48free = c16;
                    if (c16 == 0) st.c4_c8_c16_free++;
                }
            }
        }
    }
    return st;
}

CayleyStats test_perm_group_cayley(bool alternating_only) {
    CayleyStats st;
    st.name = alternating_only ? "Cayley(A_5)" : "Cayley(S_5)";
    vector<array<int, 5>> elems;
    map<array<int, 5>, int> idx;
    array<int, 5> p = {0, 1, 2, 3, 4};
    auto is_even = [](const array<int, 5>& a) {
        int invs = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j)
                if (a[i] > a[j]) invs++;
        return (invs % 2) == 0;
    };
    do {
        if (!alternating_only || is_even(p)) {
            idx[p] = (int)elems.size();
            elems.push_back(p);
        }
    } while (next_permutation(p.begin(), p.end()));

    int n = (int)elems.size();
    st.n = n;
    vector<vector<int>> mul_tab(n, vector<int>(n));
    vector<int> inv_tab(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            array<int, 5> c;
            for (int k = 0; k < 5; ++k) c[k] = elems[i][elems[j][k]];
            mul_tab[i][j] = idx[c];
        }
        array<int, 5> iv;
        for (int k = 0; k < 5; ++k) iv[elems[i][k]] = k;
        inv_tab[i] = idx[iv];
    }

    vector<int> inv_reps;
    inv_reps.push_back(idx[{1, 0, 3, 2, 4}]);
    if (!alternating_only) inv_reps.push_back(idx[{1, 0, 2, 3, 4}]);

    for (int s0 : inv_reps) {
        for (int g = 1; g < n; ++g) {
            int gi = inv_tab[g];
            if (g >= gi || g == s0 || gi == s0) continue;
            vector<uint8_t> vis(n, 0);
            queue<int> q;
            vis[0] = 1; q.push(0);
            int seen = 1;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int gen : {s0, g, gi}) {
                    int v = mul_tab[u][gen];
                    if (!vis[v]) { vis[v] = 1; seen++; q.push(v); }
                }
            }
            if (seen != n) continue;

            CubicGraph G(n);
            for (int u = 0; u < n; ++u) {
                G.adj[u] = {mul_tab[u][s0], mul_tab[u][g], mul_tab[u][gi]};
                G.deg[u] = 3;
            }
            st.tested++;
            int gir = compute_girth(G);
            if (gir > st.max_girth) st.max_girth = gir;
            if (gir >= 5) {
                st.valid_g5++;
                int64_t c8 = count_C8(G, 200);
                if (c8 < st.min_c8_at_g5) st.min_c8_at_g5 = c8;
                if (c8 == 0) {
                    st.c4_c8_free++;
                    int64_t c16 = count_C16_mitm(G, 2000);
                    if (c16 < st.min_c16_at_c48free) st.min_c16_at_c48free = c16;
                    if (c16 == 0) st.c4_c8_c16_free++;
                }
            }
        }
    }
    return st;
}

// =========================================================================
// PART 3: Empirical C_7-Factor Quotient C4 Rigidity Census (Theorem 1.1)
// =========================================================================
struct C7QuotientStats {
    int m = 0;
    int graphs_built = 0;
    int64_t total_q4_cycles = 0;
    int64_t rigid_q4_cycles = 0;
    int64_t good_q4_cycles = 0;
    int graphs_with_zero_good_q4 = 0;
};

C7QuotientStats test_c7_quotients(int m, int target_graphs, uint64_t seed) {
    C7QuotientStats st;
    st.m = m;
    int n = 7 * m;

    #pragma omp parallel for schedule(dynamic)
    for (int t = 0; t < target_graphs; ++t) {
        mt19937_64 rng(seed + (uint64_t)m * 100003ULL + (uint64_t)t * 7919ULL);
        vector<int> stubs(n);
        iota(stubs.begin(), stubs.end(), 0);
        shuffle(stubs.begin(), stubs.end(), rng);
        for (int pass = 0; pass < 10; ++pass) {
            bool clean = true;
            for (int i = 0; i < n; i += 2) {
                if (stubs[i] / 7 == stubs[i + 1] / 7) {
                    clean = false;
                    int j = 2 * (rng() % (n / 2));
                    if (stubs[i] / 7 != stubs[j] / 7 && stubs[i + 1] / 7 != stubs[j + 1] / 7) {
                        swap(stubs[i + 1], stubs[j]);
                    }
                }
            }
            if (clean) break;
        }
        bool ok = true;
        vector<int> mate(n, -1);
        for (int i = 0; i < n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u / 7 == v / 7) { ok = false; break; }
            mate[u] = v; mate[v] = u;
        }
        if (!ok) continue;

        vector<vector<tuple<int, int, int>>> qadj(m);
        for (int c = 0; c < m; ++c) {
            for (int p = 0; p < 7; ++p) {
                int u = 7 * c + p;
                int v = mate[u];
                qadj[c].push_back({v / 7, p, v % 7});
            }
        }

        int64_t local_q4 = 0, local_rigid = 0, local_good = 0;
        for (int c0 = 0; c0 < m; ++c0) {
            for (auto [c1, p0a, p1a] : qadj[c0]) {
                if (c1 <= c0) continue;
                for (auto [c2, p1b, p2a] : qadj[c1]) {
                    if (c2 <= c0 || c2 == c1 || p1b == p1a) continue;
                    for (auto [c3, p2b, p3a] : qadj[c2]) {
                        if (c3 <= c0 || c3 == c1 || c3 == c2 || p2b == p2a) continue;
                        for (auto [c4, p3b, p0b] : qadj[c3]) {
                            if (c4 == c0 && p3b != p3a && p0b != p0a) {
                                auto d7 = [](int a, int b) { int d = abs(a - b); return min(d, 7 - d); };
                                int ds[4] = {d7(p0a, p0b), d7(p1a, p1b), d7(p2a, p2b), d7(p3a, p3b)};
                                int n1 = 0, n2 = 0, n3 = 0;
                                for (int x : ds) { if (x == 1) n1++; else if (x == 2) n2++; else n3++; }
                                local_q4++;
                                bool rigid = (n2 == 4) || (n1 == 3 && n2 == 1) || (n1 == 2 && n3 == 2);
                                if (rigid) local_rigid++;
                                else local_good++;
                            }
                        }
                    }
                }
            }
        }
        #pragma omp critical
        {
            st.graphs_built++;
            st.total_q4_cycles += local_q4;
            st.rigid_q4_cycles += local_rigid;
            st.good_q4_cycles += local_good;
            if (local_good == 0) st.graphs_with_zero_good_q4++;
        }
    }
    return st;
}

int main(int argc, char** argv) {
    bool full_mode = (argc > 1 && string(argv[1]) == "--full");
    auto t0 = chrono::steady_clock::now();

    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    cout << "=== Wave 9 Agent #6: ERDOS-64 Frontier Counterexample & Structural Siege ===\n";
    cout << "Mode: " << (full_mode ? "FULL" : "SMOKE") << " | OpenMP threads: " << nthreads << "\n\n";

    cout << "[Part 1: Adversarial 2-Switch SA Hunter on Cubic Frontier n in {50..76}]\n";
    vector<int> ns = full_mode
        ? vector<int>{50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76}
        : vector<int>{50, 56, 62};
    int restarts = full_mode ? 32 : 4;
    int steps = full_mode ? 25000 : 2000;

    int64_t grand_sa_moves = 0;
    int grand_c48_free = 0, grand_c4816_free = 0, grand_ce = 0;
    int64_t global_min_c16_at_c48free = 1e9;
    for (int n : ns) {
        SAResult r = run_sa_for_n(n, restarts, steps, 20261128ULL);
        grand_sa_moves += r.total_moves;
        grand_c48_free += r.c4_c8_free_hits;
        grand_c4816_free += r.c4_c8_c16_free_hits;
        grand_ce += r.full_ce_hits;
        if (r.best_c4 == 0 && r.best_c8 == 0 && r.best_c16 >= 0 && r.best_c16 < global_min_c16_at_c48free)
            global_min_c16_at_c48free = r.best_c16;
        cout << "  n=" << setw(2) << n
             << " best=(C4=" << r.best_c4 << ",C8=" << r.best_c8 << ",C16=" << r.best_c16 << ")"
             << " g=" << r.best_girth
             << " {C4,C8}-free_hits=" << r.c4_c8_free_hits
             << " {C4,C8,C16}-free=" << r.c4_c8_c16_free_hits
             << " CE=" << r.full_ce_hits
             << " moves=" << r.total_moves << "\n";
    }

    cout << "\n[Part 2: Non-Abelian Cubic Cayley Expanders (Aff(F_p, q), A_5, S_5)]\n";
    vector<CayleyStats> cstats;
    cstats.push_back(test_perm_group_cayley(true));
    cstats.push_back(test_perm_group_cayley(false));
    vector<pair<int, int>> aff_params = {
        {7, 6}, {11, 10}, {13, 4}, {13, 6}, {13, 12},
        {17, 4}, {17, 8}, {19, 6}, {29, 4}, {29, 14}, {31, 6}, {31, 10}, {37, 6}
    };
    for (auto [p, q] : aff_params) cstats.push_back(test_affine_cayley(p, q));

    int64_t total_cayley = 0, total_cayley_g5 = 0, total_cayley_c48_free = 0, total_cayley_c4816_free = 0;
    for (const auto& st : cstats) {
        total_cayley += st.tested;
        total_cayley_g5 += st.valid_g5;
        total_cayley_c48_free += st.c4_c8_free;
        total_cayley_c4816_free += st.c4_c8_c16_free;
        cout << "  " << setw(18) << left << st.name << right
             << " n=" << setw(3) << st.n
             << " tested=" << setw(4) << st.tested
             << " g>=5=" << setw(4) << st.valid_g5
             << " max_g=" << setw(2) << st.max_girth
             << " min_C8=" << setw(3) << (st.valid_g5 ? st.min_c8_at_g5 : -1)
             << " {C4,C8}-free=" << setw(3) << st.c4_c8_free
             << " min_C16=" << setw(4) << (st.c4_c8_free ? st.min_c16_at_c48free : -1)
             << " {C4,C8,C16}-free=" << st.c4_c8_c16_free << "\n";
    }

    cout << "\n[Part 3: Empirical C_7-Factor Quotient C4 Rigidity Census (Theorem 1.1)]\n";
    vector<int> ms = full_mode ? vector<int>{8, 10, 12, 16, 20} : vector<int>{8, 10};
    int target_g = full_mode ? 400 : 40;
    int64_t tot_c7_graphs = 0, tot_q4 = 0, tot_rigid = 0, tot_good = 0;
    int tot_zero_good = 0;
    for (int m : ms) {
        C7QuotientStats st = test_c7_quotients(m, target_g, 986006ULL);
        tot_c7_graphs += st.graphs_built;
        tot_q4 += st.total_q4_cycles;
        tot_rigid += st.rigid_q4_cycles;
        tot_good += st.good_q4_cycles;
        tot_zero_good += st.graphs_with_zero_good_q4;
        double rigid_pct = st.total_q4_cycles > 0 ? 100.0 * st.rigid_q4_cycles / st.total_q4_cycles : 0.0;
        cout << "  m=" << setw(2) << m << " (n=" << setw(3) << 7*m << ")"
             << " built=" << setw(3) << st.graphs_built
             << " qC4=" << setw(9) << st.total_q4_cycles
             << " good=" << setw(9) << st.good_q4_cycles
             << " rigid=" << setw(8) << st.rigid_q4_cycles
             << " (" << fixed << setprecision(2) << rigid_pct << "%)"
             << " zero_good_graphs=" << st.graphs_with_zero_good_q4 << "\n";
    }

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();
    cout << "\n=== FINAL SUMMARY ===\n";
    cout << "sa_total_moves=" << grand_sa_moves << "\n";
    cout << "sa_c4_c8_free_hits=" << grand_c48_free << "\n";
    cout << "sa_min_c16_at_c48free=" << global_min_c16_at_c48free << "\n";
    cout << "sa_c4_c8_c16_free_hits=" << grand_c4816_free << "\n";
    cout << "sa_full_counterexamples=" << grand_ce << "\n";
    cout << "cayley_tested=" << total_cayley << "\n";
    cout << "cayley_girth_ge5=" << total_cayley_g5 << "\n";
    cout << "cayley_c4_c8_free=" << total_cayley_c48_free << "\n";
    cout << "cayley_c4_c8_c16_free=" << total_cayley_c4816_free << "\n";
    cout << "c7_quotient_graphs=" << tot_c7_graphs << "\n";
    cout << "c7_quotient_q4_total=" << tot_q4 << "\n";
    cout << "c7_quotient_q4_good=" << tot_good << "\n";
    cout << "c7_quotient_q4_rigid=" << tot_rigid << "\n";
    cout << "c7_quotient_zero_good_graphs=" << tot_zero_good << "\n";
    cout << "elapsed_sec=" << fixed << setprecision(2) << elapsed << "\n";
    return 0;
}
