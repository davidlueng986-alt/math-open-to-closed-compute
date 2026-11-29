// Wave 12 Agent 6 — Erdős #64 Target III Extremizer & Counterexample Hunter
// C++20 + OpenMP Hybrid Solver for:
//   Attack 1: Breaking the C_16 floor at C_8 = 0 on g>=5 and g>=7 Near2 graphs (n in [24, 96])
//             across 5 families:
//               (1) 2-cover / Z_2-voltage-graph lifts (exact voltage SA + post-lift switch SA)
//               (2) Single n/2 sparse-cut graphs (k=3 for odd n/2, k=4 for even n/2, escaping Agent 4 cluster bound)
//               (3) Uniform Ramanujan / expander cubic graphs minus an edge (lambda_2 <= 2*sqrt(2) monitored/enforced)
//               (4) Exact g >= 7 Near2 graphs (McGee, Coxeter, Tutte-Coxeter, random g>=7 + g>=7 switch SA)
//               (5) Deep two-phase hard-C8=0 general g>=5 Near2 siege
//   Attack 2: Hunting for a C_8-free SingleSideOddOctave violator (odd_margin < 0)
//             under hard g>=5 AND C_8 = 0 (exact!) on Near2 graphs (n in [24, 60]),
//             covering both zero-serial-2-cut and high-diameter / serial-2-cut topologies.
//   Attack 3: Stress-testing Generalized SlotChain on sharpest extremizers:
//             exact cycle-length spectrum {L : exists C_L <= G - e}, smallest surviving 2^k,
//             missing 2^k gaps, longest consecutive run, and max spectral gap ratio.
//
// Compile: g++ -O3 -march=native -std=c++20 -fopenmp -Wall -Wextra wave12_agent6_siege.cpp -o wave12_agent6_siege

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static constexpr int MAXN = 128;
static constexpr double RAMANUJAN_BOUND = 2.8284271247461903; // 2*sqrt(2)

inline u128 bit128(int v) { return u128(1) << v; }
inline bool has_bit(u128 m, int v) { return ((m >> v) & 1) != 0; }

inline int ctz128(u128 x) {
    u64 lo = static_cast<u64>(x);
    if (lo != 0) return __builtin_ctzll(lo);
    u64 hi = static_cast<u64>(x >> 64);
    return 64 + __builtin_ctzll(hi);
}

inline bool is_pow2_ge4(int x) { return x >= 4 && (x & (x - 1)) == 0; }

struct Graph {
    int n = 0;
    std::array<u128, MAXN> adj{};
    std::array<std::array<int, 4>, MAXN> nbr{};
    std::array<int, MAXN> deg{};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < n; ++i) { adj[i] = 0; deg[i] = 0; }
    }

    void add_edge(int u, int v) {
        if (u == v || has_bit(adj[u], v)) return;
        adj[u] |= bit128(v);
        adj[v] |= bit128(u);
        nbr[u][deg[u]++] = v;
        nbr[v][deg[v]++] = u;
    }

    void remove_edge(int u, int v) {
        if (!has_bit(adj[u], v)) return;
        adj[u] &= ~bit128(v);
        adj[v] &= ~bit128(u);
        for (int i = 0; i < deg[u]; ++i) {
            if (nbr[u][i] == v) { nbr[u][i] = nbr[u][--deg[u]]; break; }
        }
        for (int i = 0; i < deg[v]; ++i) {
            if (nbr[v][i] == u) { nbr[v][i] = nbr[v][--deg[v]]; break; }
        }
    }

    std::vector<std::pair<int, int>> edges() const {
        std::vector<std::pair<int, int>> res;
        res.reserve(3 * n / 2);
        for (int u = 0; u < n; ++u) {
            u128 m = adj[u] >> (u + 1);
            int off = u + 1;
            while (m) {
                int b = ctz128(m);
                res.emplace_back(u, off + b);
                m &= m - 1;
            }
        }
        return res;
    }
};

// ---------------- Basic Graph Properties ----------------

int shortest_path_dist(const Graph& G, int s, int t, int max_d = MAXN) {
    if (s == t) return 0;
    std::array<int, MAXN> dist;
    dist.fill(-1);
    std::array<int, MAXN> q;
    int head = 0, tail = 0;
    dist[s] = 0;
    q[tail++] = s;
    while (head < tail) {
        int u = q[head++];
        int du = dist[u];
        if (du >= max_d) continue;
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i];
            if (dist[w] == -1) {
                if (w == t) return du + 1;
                dist[w] = du + 1;
                q[tail++] = w;
            }
        }
    }
    return -1;
}

bool is_connected(const Graph& G) {
    std::array<uint8_t, MAXN> vis{};
    std::array<int, MAXN> q;
    int head = 0, tail = 0;
    vis[0] = 1;
    q[tail++] = 0;
    while (head < tail) {
        int u = q[head++];
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i];
            if (!vis[w]) { vis[w] = 1; q[tail++] = w; }
        }
    }
    return tail == G.n;
}

bool is_bipartite(const Graph& G) {
    std::array<int8_t, MAXN> col;
    col.fill(-1);
    std::array<int, MAXN> q;
    for (int s = 0; s < G.n; ++s) {
        if (col[s] != -1) continue;
        col[s] = 0;
        int head = 0, tail = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            for (int i = 0; i < G.deg[u]; ++i) {
                int w = G.nbr[u][i];
                if (col[w] == -1) { col[w] = 1 - col[u]; q[tail++] = w; }
                else if (col[w] == col[u]) return false;
            }
        }
    }
    return true;
}

int compute_girth(const Graph& G) {
    int best = MAXN + 1;
    std::array<int, MAXN> dist, par, q;
    for (int s = 0; s < G.n; ++s) {
        dist.fill(-1);
        par.fill(-1);
        int head = 0, tail = 0;
        dist[s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) break;
            for (int i = 0; i < G.deg[u]; ++i) {
                int w = G.nbr[u][i];
                if (dist[w] == -1) {
                    dist[w] = dist[u] + 1;
                    par[w] = u;
                    q[tail++] = w;
                } else if (par[u] != w) {
                    best = std::min(best, dist[u] + dist[w] + 1);
                }
            }
        }
    }
    return best;
}

bool has_girth_ge5(const Graph& G) {
    for (int u = 0; u < G.n; ++u) {
        u128 n1 = G.adj[u];
        u128 m = n1;
        while (m) {
            int v = ctz128(m);
            m &= m - 1;
            if (G.adj[v] & n1) return false;
        }
        u128 seen2 = 0;
        m = n1;
        while (m) {
            int v = ctz128(m);
            m &= m - 1;
            u128 n2 = G.adj[v] & ~bit128(u);
            if (seen2 & n2) return false;
            seen2 |= n2;
        }
    }
    return true;
}

bool has_bridge_or_disconnected(const Graph& G, int fu = -1, int fv = -1) {
    std::array<int, MAXN> disc{}, low{};
    int timer = 0;
    bool found_bridge = false;

    auto dfs = [&](auto&& self, int u, int p) -> void {
        disc[u] = low[u] = ++timer;
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i];
            if ((u == fu && w == fv) || (u == fv && w == fu)) continue;
            if (w == p) continue;
            if (disc[w]) {
                low[u] = std::min(low[u], disc[w]);
            } else {
                self(self, w, u);
                low[u] = std::min(low[u], low[w]);
                if (low[w] > disc[u]) { found_bridge = true; return; }
            }
            if (found_bridge) return;
        }
    };

    dfs(dfs, 0, -1);
    return found_bridge || (timer != G.n);
}

bool is_3_edge_connected(const Graph& G) {
    if (has_bridge_or_disconnected(G)) return false;
    auto es = G.edges();
    for (auto [u, v] : es) {
        if (has_bridge_or_disconnected(G, u, v)) return false;
    }
    return true;
}

bool has_internal_serial_2cut(const Graph& A) {
    auto es = A.edges();
    for (size_t i = 0; i < es.size(); ++i) {
        auto [u1, v1] = es[i];
        std::array<int, MAXN> disc{}, low{};
        std::array<uint8_t, MAXN> has1{};
        int timer = 0;
        bool found = false;

        auto dfs = [&](auto&& self, int u, int p) -> void {
            disc[u] = low[u] = ++timer;
            has1[u] = (u == 1) ? 1 : 0;
            for (int k = 0; k < A.deg[u]; ++k) {
                int w = A.nbr[u][k];
                if ((u == u1 && w == v1) || (u == v1 && w == u1)) continue;
                if (w == p) continue;
                if (disc[w]) {
                    low[u] = std::min(low[u], disc[w]);
                } else {
                    self(self, w, u);
                    low[u] = std::min(low[u], low[w]);
                    if (has1[w]) has1[u] = 1;
                    if (low[w] > disc[u] && has1[w]) {
                        bool both_inc_0 = ((u1 == 0 || v1 == 0) && (u == 0 || w == 0));
                        bool both_inc_1 = ((u1 == 1 || v1 == 1) && (u == 1 || w == 1));
                        if (!both_inc_0 && !both_inc_1) {
                            found = true;
                            return;
                        }
                    }
                }
                if (found) return;
            }
        };
        dfs(dfs, 0, -1);
        if (found) return true;
        if (disc[1] == 0) return true;
    }
    return false;
}

std::pair<double, double> compute_spectral_gap(const Graph& H) {
    int n = H.n;
    auto project_orth1 = [&](std::vector<double>& v) {
        double mean = 0.0;
        for (double x : v) mean += x;
        mean /= static_cast<double>(n);
        double norm2 = 0.0;
        for (double& x : v) { x -= mean; norm2 += x * x; }
        double inv = (norm2 > 1e-18) ? (1.0 / std::sqrt(norm2)) : 0.0;
        for (double& x : v) x *= inv;
    };

    auto power_shift = [&](double shift) -> double {
        std::vector<double> v(n), w(n);
        for (int i = 0; i < n; ++i) v[i] = std::sin(1.2345 * (i + 1)) + 0.37 * std::cos(2.718 * (i + 1));
        project_orth1(v);
        double ray = 0.0;
        for (int it = 0; it < 220; ++it) {
            for (int u = 0; u < n; ++u) {
                double s = shift * v[u];
                for (int k = 0; k < H.deg[u]; ++k) s += v[H.nbr[u][k]];
                w[u] = s;
            }
            project_orth1(w);
            v.swap(w);
        }
        for (int u = 0; u < n; ++u) {
            double s = 0.0;
            for (int k = 0; k < H.deg[u]; ++k) s += v[H.nbr[u][k]];
            ray += v[u] * s;
        }
        return ray;
    };

    double lam2 = power_shift(3.5);
    double lam_min = power_shift(-3.5);
    return {lam2, std::max(std::abs(lam2), std::abs(lam_min))};
}

// ---------------- Fast Girth-Preserving Edge Switch Checks ----------------

bool can_switch_g5(const Graph& G, int a, int b, int c, int d, bool near2) {
    if (a == c || a == d || b == c || b == d) return false;
    if (has_bit(G.adj[a], c) || has_bit(G.adj[b], d)) return false;
    if (near2) {
        if ((a == 0 && c == 1) || (a == 1 && c == 0) ||
            (b == 0 && d == 1) || (b == 1 && d == 0)) return false;
    }
    auto adj_eff = [&](int x) -> u128 {
        u128 m = G.adj[x];
        if (near2) {
            if (x == 0) m |= bit128(1);
            if (x == 1) m |= bit128(0);
        }
        if (x == a) m &= ~bit128(b);
        if (x == b) m &= ~bit128(a);
        if (x == c) m &= ~bit128(d);
        if (x == d) m &= ~bit128(c);
        return m;
    };

    u128 aa = adj_eff(a), ab = adj_eff(b), ac = adj_eff(c), ad = adj_eff(d);
    if ((aa & ac) || (ab & ad)) return false;

    u128 tmp = aa;
    while (tmp) {
        int x = ctz128(tmp);
        tmp &= tmp - 1;
        if (adj_eff(x) & ac) return false;
    }
    tmp = ab;
    while (tmp) {
        int x = ctz128(tmp);
        tmp &= tmp - 1;
        if (adj_eff(x) & ad) return false;
    }
    if (has_bit(aa, d) && has_bit(ab, c)) return false;
    return true;
}

bool can_switch_g_exact(const Graph& G, int a, int b, int c, int d, bool near2, int g_req) {
    if (g_req <= 5) return can_switch_g5(G, a, b, c, d, near2);
    if (a == c || a == d || b == c || b == d) return false;
    if (has_bit(G.adj[a], c) || has_bit(G.adj[b], d)) return false;
    if (near2) {
        if ((a == 0 && c == 1) || (a == 1 && c == 0) ||
            (b == 0 && d == 1) || (b == 1 && d == 0)) return false;
    }
    auto bfs_from = [&](int src, std::array<int, MAXN>& dist) {
        dist.fill(99);
        std::array<int, MAXN> q;
        int head = 0, tail = 0;
        dist[src] = 0;
        q[tail++] = src;
        while (head < tail) {
            int u = q[head++];
            if (dist[u] >= g_req - 2) continue;
            u128 m = G.adj[u];
            if (near2) {
                if (u == 0) m |= bit128(1);
                if (u == 1) m |= bit128(0);
            }
            if (u == a) m &= ~bit128(b);
            if (u == b) m &= ~bit128(a);
            if (u == c) m &= ~bit128(d);
            if (u == d) m &= ~bit128(c);
            while (m) {
                int w = ctz128(m);
                m &= m - 1;
                if (dist[w] == 99) {
                    dist[w] = dist[u] + 1;
                    q[tail++] = w;
                }
            }
        }
    };

    std::array<int, MAXN> da, db, dc;
    bfs_from(a, da);
    if (da[c] < g_req - 1) return false;
    bfs_from(b, db);
    if (db[d] < g_req - 1) return false;
    if (da[d] + db[c] + 2 < g_req) return false;
    if (da[b] < g_req - 2) {
        bfs_from(c, dc);
        if (da[b] + dc[d] + 2 < g_req) return false;
    }
    return true;
}

// ---------------- Exact Cycle Counting & Meet-in-the-Middle ----------------

int64_t count_cycles_from_root(const Graph& G, int s, int L, u128 forb_mask) {
    const int half = L / 2;
    std::array<std::vector<u128>, MAXN> by_end;
    int64_t total = 0;

    struct Frame { int u; int d; u128 mask; };
    std::vector<Frame> st;
    st.reserve(512);
    st.push_back({s, 0, bit128(s)});

    while (!st.empty()) {
        auto [u, d, mask] = st.back();
        st.pop_back();
        if (d == half) {
            u128 req = bit128(s) | bit128(u);
            auto& vec = by_end[u];
            for (u128 pm : vec) {
                if ((mask & pm) == req) ++total;
            }
            vec.push_back(mask);
            continue;
        }
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i];
            u128 bw = bit128(w);
            if (!(forb_mask & bw) && !(mask & bw)) {
                st.push_back({w, d + 1, mask | bw});
            }
        }
    }
    return total;
}

int64_t count_cycles_global(const Graph& G, int L) {
    if (L > G.n) return 0;
    int64_t total = 0;
    u128 forb = 0;
    for (int s = 0; s <= G.n - L; ++s) {
        total += count_cycles_from_root(G, s, L, forb);
        forb |= bit128(s);
    }
    return total;
}

int64_t count_cycles_touching4(const Graph& G, int L, int r0, int r1, int r2, int r3) {
    if (L > G.n) return 0;
    int roots[4] = {r0, r1, r2, r3};
    int64_t total = 0;
    u128 forb = 0;
    for (int i = 0; i < 4; ++i) {
        int s = roots[i];
        total += count_cycles_from_root(G, s, L, forb);
        forb |= bit128(s);
    }
    return total;
}

int detect_cycle_len_exact(const Graph& G, int L, int64_t node_budget = 8000000LL) {
    if (L < 3 || L > G.n) return 0;
    const int d1 = L / 2;
    const int d2 = L - d1;
    u128 forb = 0;
    int64_t ops = 0;

    for (int s = 0; s <= G.n - L; ++s) {
        std::array<std::vector<u128>, MAXN> left_masks;
        struct Frame { int u; int d; u128 mask; };
        std::vector<Frame> st;
        st.reserve(1024);
        st.push_back({s, 0, bit128(s)});
        while (!st.empty()) {
            if (++ops > node_budget) return -1;
            auto [u, d, mask] = st.back();
            st.pop_back();
            if (d == d1) {
                if (d1 == d2) {
                    u128 req = bit128(s) | bit128(u);
                    auto& vec = left_masks[u];
                    for (u128 pm : vec) {
                        if ((mask & pm) == req) return 1;
                    }
                    vec.push_back(mask);
                } else {
                    left_masks[u].push_back(mask);
                }
                continue;
            }
            for (int i = 0; i < G.deg[u]; ++i) {
                int w = G.nbr[u][i];
                u128 bw = bit128(w);
                if (!(forb & bw) && !(mask & bw)) {
                    st.push_back({w, d + 1, mask | bw});
                }
            }
        }
        if (d1 != d2) {
            st.push_back({s, 0, bit128(s)});
            while (!st.empty()) {
                if (++ops > node_budget) return -1;
                auto [u, d, mask] = st.back();
                st.pop_back();
                if (d == d2) {
                    u128 req = bit128(s) | bit128(u);
                    const auto& vec = left_masks[u];
                    for (u128 pm : vec) {
                        if ((mask & pm) == req) return 1;
                    }
                    continue;
                }
                for (int i = 0; i < G.deg[u]; ++i) {
                    int w = G.nbr[u][i];
                    u128 bw = bit128(w);
                    if (!(forb & bw) && !(mask & bw)) {
                        st.push_back({w, d + 1, mask | bw});
                    }
                }
            }
        }
        forb |= bit128(s);
    }
    return 0;
}

int sample_cycles_len(const Graph& G, int L, int trials, uint64_t seed) {
    if (L > G.n || L < 3) return 0;
    std::mt19937_64 rng(seed);
    int hits = 0;
    for (int t = 0; t < trials; ++t) {
        int s = static_cast<int>(rng() % G.n);
        if (G.deg[s] < 2) continue;
        int curr = s;
        u128 vis = bit128(s);
        bool ok = true;
        for (int step = 0; step < L - 1; ++step) {
            int cands[4], nc = 0;
            for (int i = 0; i < G.deg[curr]; ++i) {
                int w = G.nbr[curr][i];
                if (!has_bit(vis, w)) cands[nc++] = w;
            }
            if (nc == 0) { ok = false; break; }
            int nxt = cands[rng() % nc];
            vis |= bit128(nxt);
            curr = nxt;
        }
        if (ok && has_bit(G.adj[curr], s)) ++hits;
    }
    return hits;
}

int sample_c32_touching(const Graph& G, int r0, int r1, int r2, int r3, int trials, std::mt19937_64& rng) {
    if (G.n < 32) return 0;
    int roots[4] = {r0, r1, r2, r3};
    int hits = 0;
    for (int t = 0; t < trials; ++t) {
        int s = roots[t & 3];
        int curr = s;
        u128 vis = bit128(s);
        bool ok = true;
        for (int step = 0; step < 31; ++step) {
            int cands[4], nc = 0;
            for (int i = 0; i < G.deg[curr]; ++i) {
                int w = G.nbr[curr][i];
                if (!has_bit(vis, w)) cands[nc++] = w;
            }
            if (nc == 0) { ok = false; break; }
            int nxt = cands[rng() % nc];
            vis |= bit128(nxt);
            curr = nxt;
        }
        if (ok && has_bit(G.adj[curr], s)) ++hits;
    }
    return hits;
}

// ---------------- Graph Builders ----------------

Graph make_near2_from_cubic(const Graph& C, int du, int dv) {
    int n = C.n;
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    std::swap(perm[0], perm[du]);
    int dv_pos = (dv == 0) ? du : dv;
    std::swap(perm[1], perm[dv_pos]);
    std::vector<int> inv(n);
    for (int i = 0; i < n; ++i) inv[perm[i]] = i;
    Graph A;
    A.clear(n);
    for (auto [a, b] : C.edges()) {
        if ((a == du && b == dv) || (a == dv && b == du)) continue;
        A.add_edge(inv[a], inv[b]);
    }
    return A;
}

bool build_random_g5_cubic(int n, Graph& G, std::mt19937_64& rng) {
    for (int attempt = 0; attempt < 400; ++attempt) {
        std::vector<int> stubs;
        stubs.reserve(3 * n);
        for (int v = 0; v < n; ++v) {
            stubs.push_back(v); stubs.push_back(v); stubs.push_back(v);
        }
        std::shuffle(stubs.begin(), stubs.end(), rng);
        G.clear(n);
        bool ok = true;
        while (!stubs.empty()) {
            int u = stubs.back();
            stubs.pop_back();
            u128 m1 = G.adj[u], m2 = 0, m3 = 0;
            u128 tmp = m1;
            while (tmp) { int x = ctz128(tmp); tmp &= tmp - 1; m2 |= G.adj[x]; }
            tmp = m2 & ~m1 & ~bit128(u);
            while (tmp) { int x = ctz128(tmp); tmp &= tmp - 1; m3 |= G.adj[x]; }
            u128 bad = m1 | bit128(u) | m2 | m3;
            int sel = -1;
            for (int idx = static_cast<int>(stubs.size()) - 1; idx >= 0; --idx) {
                if (!has_bit(bad, stubs[idx])) { sel = idx; break; }
            }
            if (sel == -1) { ok = false; break; }
            int v = stubs[sel];
            stubs[sel] = stubs.back();
            stubs.pop_back();
            G.add_edge(u, v);
        }
        if (ok && is_connected(G) && is_3_edge_connected(G)) return true;
    }
    return false;
}

void build_mcgee(Graph& G) {
    const int n = 24;
    G.clear(n);
    const int shifts[3] = {12, 7, -7};
    for (int i = 0; i < n; ++i) {
        G.add_edge(i, (i + 1) % n);
        int s = shifts[i % 3];
        G.add_edge(i, (i + s + n) % n);
    }
}

void build_coxeter(Graph& G) {
    G.clear(28);
    for (int i = 0; i < 7; ++i) {
        G.add_edge(i, (i + 1) % 7);
        G.add_edge(7 + i, 7 + (i + 2) % 7);
        G.add_edge(14 + i, 14 + (i + 3) % 7);
        G.add_edge(21 + i, i);
        G.add_edge(21 + i, 7 + i);
        G.add_edge(21 + i, 14 + i);
    }
}

void build_tutte_coxeter(Graph& G) {
    const int n = 30;
    G.clear(n);
    const int shifts[6] = {-13, -9, 7, -7, 9, 13};
    for (int i = 0; i < n; ++i) {
        G.add_edge(i, (i + 1) % n);
        int s = shifts[i % 6];
        G.add_edge(i, (i + s + n) % n);
    }
}

bool build_random_g7_cubic(int n, Graph& G, std::mt19937_64& rng) {
    if (n == 24) { build_mcgee(G); return true; }
    if (n == 28) { build_coxeter(G); return true; }
    if (n == 30) { build_tutte_coxeter(G); return true; }
    for (int attempt = 0; attempt < 2500; ++attempt) {
        std::vector<int> stubs;
        stubs.reserve(3 * n);
        for (int v = 0; v < n; ++v) {
            stubs.push_back(v); stubs.push_back(v); stubs.push_back(v);
        }
        std::shuffle(stubs.begin(), stubs.end(), rng);
        G.clear(n);
        bool ok = true;
        while (!stubs.empty()) {
            int u = stubs.back();
            stubs.pop_back();
            u128 bad = bit128(u);
            u128 frontier = bit128(u);
            for (int d = 0; d < 5; ++d) {
                u128 nxt = 0;
                u128 tmp = frontier;
                while (tmp) {
                    int x = ctz128(tmp);
                    tmp &= tmp - 1;
                    nxt |= G.adj[x];
                }
                frontier = nxt & ~bad;
                bad |= frontier;
                if (!frontier) break;
            }
            int sel = -1;
            for (int idx = static_cast<int>(stubs.size()) - 1; idx >= 0; --idx) {
                if (!has_bit(bad, stubs[idx])) { sel = idx; break; }
            }
            if (sel == -1) { ok = false; break; }
            int v = stubs[sel];
            stubs[sel] = stubs.back();
            stubs.pop_back();
            G.add_edge(u, v);
        }
        if (ok && is_connected(G) && is_3_edge_connected(G) && compute_girth(G) >= 7) return true;
    }
    return false;
}

Graph build_z2_lift(const Graph& B, const std::vector<std::pair<int, int>>& base_edges,
                    const std::vector<uint8_t>& alpha) {
    int m = B.n;
    Graph L;
    L.clear(2 * m);
    for (size_t i = 0; i < base_edges.size(); ++i) {
        auto [u, v] = base_edges[i];
        if (alpha[i] == 0) {
            L.add_edge(u, v);
            L.add_edge(m + u, m + v);
        } else {
            L.add_edge(u, m + v);
            L.add_edge(m + u, v);
        }
    }
    return L;
}

bool build_optimized_voltage_lift(int n, Graph& outG, std::mt19937_64& rng, int volt_steps = 800) {
    int m = n / 2;
    Graph B;
    if (m == 24 && (rng() % 3 == 0)) build_mcgee(B);
    else if (m == 28 && (rng() % 3 == 0)) build_coxeter(B);
    else if (m == 30 && (rng() % 3 == 0)) build_tutte_coxeter(B);
    else {
        if (!build_random_g5_cubic(m, B, rng)) return false;
    }
    auto bes = B.edges();
    int E = static_cast<int>(bes.size());
    std::vector<uint8_t> alpha(E);
    for (int i = 0; i < E; ++i) alpha[i] = static_cast<uint8_t>(rng() & 1);

    Graph L = build_z2_lift(B, bes, alpha);
    int64_t best_c8 = count_cycles_global(L, 8);
    int64_t best_c16 = count_cycles_global(L, 16);
    int64_t cur_c8 = best_c8, cur_c16 = best_c16;
    Graph bestL = L;
    bool best_valid = is_connected(L) && is_3_edge_connected(L);

    std::uniform_real_distribution<double> u01(0.0, 1.0);
    for (int st = 0; st < volt_steps; ++st) {
        int ei = static_cast<int>(rng() % E);
        auto [u, v] = bes[ei];
        int a1 = u, b1 = alpha[ei] ? (m + v) : v;
        int a2 = m + u, b2 = alpha[ei] ? v : (m + v);
        int64_t o8 = count_cycles_touching4(L, 8, a1, b1, a2, b2);
        int64_t o16 = count_cycles_touching4(L, 16, a1, b1, a2, b2);

        L.remove_edge(a1, b1); L.remove_edge(a2, b2);
        alpha[ei] ^= 1;
        int na1 = u, nb1 = alpha[ei] ? (m + v) : v;
        int na2 = m + u, nb2 = alpha[ei] ? v : (m + v);
        L.add_edge(na1, nb1); L.add_edge(na2, nb2);

        int64_t n8 = count_cycles_touching4(L, 8, na1, nb1, na2, nb2);
        int64_t n16 = count_cycles_touching4(L, 16, na1, nb1, na2, nb2);
        int64_t nc8 = cur_c8 - o8 + n8;
        int64_t nc16 = cur_c16 - o16 + n16;

        double cur_sc = 500.0 * cur_c8 + cur_c16;
        double new_sc = 500.0 * nc8 + nc16;
        double temp = std::max(0.5, 40.0 * (1.0 - static_cast<double>(st) / volt_steps));
        if (new_sc <= cur_sc || u01(rng) < std::exp(-(new_sc - cur_sc) / temp)) {
            cur_c8 = nc8; cur_c16 = nc16;
            if (!best_valid || std::make_pair(cur_c8, cur_c16) < std::make_pair(best_c8, best_c16)) {
                if (is_connected(L) && is_3_edge_connected(L)) {
                    best_c8 = cur_c8; best_c16 = cur_c16; bestL = L; best_valid = true;
                }
            }
        } else {
            L.remove_edge(na1, nb1); L.remove_edge(na2, nb2);
            alpha[ei] ^= 1;
            L.add_edge(a1, b1); L.add_edge(a2, b2);
        }
    }
    if (!best_valid) return false;
    outG = bestL;
    return true;
}

bool build_single_half_cut_near2(int n, int k_cut, Graph& outA, std::vector<int>& side_id, std::mt19937_64& rng) {
    int m = n / 2;
    if (2 * m != n || m < 12) return false;
    for (int attempt = 0; attempt < 250; ++attempt) {
        int eff_k = k_cut;
        if ((eff_k % 2) != (m % 2)) eff_k += 1;

        auto build_half = [&](int half_n, int ext_k, Graph& Hhalf, std::vector<int>& ext_verts) -> bool {
            for (int tries = 0; tries < 200; ++tries) {
                std::vector<int> stubs;
                ext_verts.clear();
                for (int v = 0; v < half_n; ++v) {
                    int deg_in = (v < ext_k) ? 2 : 3;
                    if (v < ext_k) ext_verts.push_back(v);
                    for (int j = 0; j < deg_in; ++j) stubs.push_back(v);
                }
                std::shuffle(stubs.begin(), stubs.end(), rng);
                Hhalf.clear(half_n);
                bool ok = true;
                while (!stubs.empty()) {
                    int u = stubs.back();
                    stubs.pop_back();
                    u128 m1 = Hhalf.adj[u], m2 = 0, m3 = 0;
                    u128 tmp = m1;
                    while (tmp) { int x = ctz128(tmp); tmp &= tmp - 1; m2 |= Hhalf.adj[x]; }
                    tmp = m2 & ~m1 & ~bit128(u);
                    while (tmp) { int x = ctz128(tmp); tmp &= tmp - 1; m3 |= Hhalf.adj[x]; }
                    u128 bad = m1 | bit128(u) | m2 | m3;
                    int sel = -1;
                    for (int idx = static_cast<int>(stubs.size()) - 1; idx >= 0; --idx) {
                        if (!has_bit(bad, stubs[idx])) { sel = idx; break; }
                    }
                    if (sel == -1) { ok = false; break; }
                    int v = stubs[sel];
                    stubs[sel] = stubs.back();
                    stubs.pop_back();
                    Hhalf.add_edge(u, v);
                }
                if (ok && is_connected(Hhalf)) return true;
            }
            return false;
        };

        Graph H1, H2;
        std::vector<int> ext1, ext2;
        if (!build_half(m, eff_k, H1, ext1)) continue;
        if (!build_half(m, eff_k, H2, ext2)) continue;

        Graph H;
        H.clear(n);
        for (auto [u, v] : H1.edges()) H.add_edge(u, v);
        for (auto [u, v] : H2.edges()) H.add_edge(m + u, m + v);
        for (int j = 0; j < eff_k; ++j) H.add_edge(ext1[j], m + ext2[j]);

        if (!has_girth_ge5(H) || !is_3_edge_connected(H)) continue;

        int du = ext1[0], dv = m + ext2[0];
        std::vector<int> raw_side(n, 0);
        for (int i = m; i < n; ++i) raw_side[i] = 1;

        std::vector<int> perm(n);
        std::iota(perm.begin(), perm.end(), 0);
        std::swap(perm[0], perm[du]);
        int dv_pos = (dv == 0) ? du : dv;
        std::swap(perm[1], perm[dv_pos]);
        std::vector<int> inv(n);
        for (int i = 0; i < n; ++i) inv[perm[i]] = i;

        outA.clear(n);
        for (auto [a, b] : H.edges()) {
            if ((a == du && b == dv) || (a == dv && b == du)) continue;
            outA.add_edge(inv[a], inv[b]);
        }
        side_id.assign(n, 0);
        for (int i = 0; i < n; ++i) side_id[inv[i]] = raw_side[i];
        return true;
    }
    return false;
}

bool build_serial2cut_chain_near2(int K, int m0, Graph& G, std::vector<int>& mod_id, std::mt19937_64& rng) {
    int n = K * m0;
    if (n + 2 > MAXN) return false;
    for (int attempt = 0; attempt < 250; ++attempt) {
        G.clear(n);
        mod_id.assign(n, 0);
        std::vector<std::pair<int, int>> lports(K), rports(K);
        bool ok = true;
        for (int k = 0; k < K; ++k) {
            Graph M;
            if (!build_random_g5_cubic(m0, M, rng)) { ok = false; break; }
            int off = k * m0;
            for (int i = 0; i < m0; ++i) mod_id[off + i] = k;
            auto es = M.edges();
            std::shuffle(es.begin(), es.end(), rng);
            int e1u = -1, e1v = -1, e2u = -1, e2v = -1;
            for (auto [u, v] : es) {
                if (e1u == -1) { e1u = u; e1v = v; }
                else if (u != e1u && u != e1v && v != e1u && v != e1v) {
                    if (shortest_path_dist(M, u, e1u) >= 2 && shortest_path_dist(M, v, e1v) >= 2) {
                        e2u = u; e2v = v; break;
                    }
                }
            }
            if (e2u == -1) { ok = false; break; }
            M.remove_edge(e1u, e1v);
            M.remove_edge(e2u, e2v);
            for (auto [u, v] : M.edges()) G.add_edge(off + u, off + v);
            lports[k] = {off + e1u, off + e2u};
            rports[k] = {off + e1v, off + e2v};
        }
        if (!ok) continue;
        for (int k = 0; k + 1 < K; ++k) {
            G.add_edge(rports[k].first, lports[k + 1].first);
            G.add_edge(rports[k].second, lports[k + 1].second);
        }
        G.n = n + 2;
        mod_id.push_back(-1);
        mod_id.push_back(-1);
        int u_port = n, v_port = n + 1;
        G.add_edge(u_port, lports[0].first);
        G.add_edge(u_port, lports[0].second);
        G.add_edge(v_port, rports[K - 1].first);
        G.add_edge(v_port, rports[K - 1].second);

        std::vector<int> perm(G.n);
        std::iota(perm.begin(), perm.end(), 0);
        std::swap(perm[0], perm[u_port]);
        std::swap(perm[1], perm[v_port]);
        std::vector<int> inv(G.n);
        for (int i = 0; i < G.n; ++i) inv[perm[i]] = i;

        Graph G2;
        G2.clear(G.n);
        for (auto [a, b] : G.edges()) G2.add_edge(inv[a], inv[b]);
        std::vector<int> mod2(G.n);
        for (int i = 0; i < G.n; ++i) mod2[inv[i]] = mod_id[i];

        Graph H = G2;
        H.add_edge(0, 1);
        if (has_girth_ge5(H) && is_3_edge_connected(H)) {
            G = G2;
            mod_id = mod2;
            return true;
        }
    }
    return false;
}

// ---------------- Path Spectrum & Odd-Octave Analysis ----------------

int parity_bfs_odd_dist(const Graph& A) {
    std::array<std::array<int, 2>, MAXN> dist;
    for (int i = 0; i < A.n; ++i) dist[i] = {-1, -1};
    std::array<std::pair<int, int>, 2 * MAXN> q;
    int head = 0, tail = 0;
    dist[0][0] = 0;
    q[tail++] = {0, 0};
    while (head < tail) {
        auto [u, p] = q[head++];
        int d = dist[u][p];
        if (u == 1 && p == 1) return d;
        for (int i = 0; i < A.deg[u]; ++i) {
            int w = A.nbr[u][i];
            int np = p ^ 1;
            if (dist[w][np] == -1) {
                dist[w][np] = d + 1;
                q[tail++] = {w, np};
            }
        }
    }
    return -1;
}

struct SpectrumReport {
    bool exact = false;
    int d_min = -1, d_odd = -1, d_even = -1;
    int odd_iv_lo = -1, odd_iv_hi = -1;
    int even_iv_lo = -1, even_iv_hi = -1;
    bool odd_ok = false, even_ok = false;
    int odd_margin = -999999, even_margin = -999999;
    double max_dyadic_ratio = 1.0;
    std::vector<int> lengths;
};

SpectrumReport compute_spectrum(const Graph& A, int64_t node_budget = 25000000LL, int sample_trials = 120000) {
    SpectrumReport rep;
    rep.d_min = shortest_path_dist(A, 0, 1);
    std::array<uint8_t, MAXN> has_len{};
    int64_t visited_nodes = 0;
    bool exhausted = true;

    auto dfs = [&](auto&& self, int u, int len, u128 mask) -> void {
        if (++visited_nodes > node_budget) { exhausted = false; return; }
        for (int i = 0; i < A.deg[u]; ++i) {
            int w = A.nbr[u][i];
            if (w == 1) has_len[len + 1] = 1;
            else if (!has_bit(mask, w)) {
                self(self, w, len + 1, mask | bit128(w));
                if (!exhausted) return;
            }
        }
    };
    dfs(dfs, 0, 0, bit128(0));
    rep.exact = exhausted;

    if (!exhausted) {
        int lb_odd = parity_bfs_odd_dist(A);
        if (lb_odd > 0) {
            int max_id = std::min(A.n - 1, lb_odd + 6);
            for (int target = lb_odd; target <= max_id; target += 2) {
                if (has_len[target]) break;
                int64_t id_ops = 0;
                bool found = false;
                auto id_dfs = [&](auto&& self, int u, int d, u128 mask) -> void {
                    if (found || ++id_ops > 2000000LL) return;
                    if (d == target - 1) {
                        if (has_bit(A.adj[u], 1)) { found = true; has_len[target] = 1; }
                        return;
                    }
                    for (int i = 0; i < A.deg[u]; ++i) {
                        int w = A.nbr[u][i];
                        if (w != 1 && !has_bit(mask, w)) {
                            self(self, w, d + 1, mask | bit128(w));
                            if (found) return;
                        }
                    }
                };
                id_dfs(id_dfs, 0, 0, bit128(0));
                if (found) break;
            }
        }
        std::mt19937_64 rng(987654321ULL + A.n * 17ULL);
        for (int t = 0; t < sample_trials; ++t) {
            int curr = 0, len = 0;
            u128 mask = bit128(0);
            while (true) {
                if (has_bit(A.adj[curr], 1) && len > 0) has_len[len + 1] = 1;
                int cands[4], nc = 0;
                for (int i = 0; i < A.deg[curr]; ++i) {
                    int w = A.nbr[curr][i];
                    if (w != 1 && !has_bit(mask, w)) cands[nc++] = w;
                }
                if (nc == 0) break;
                int nxt = cands[rng() % nc];
                mask |= bit128(nxt);
                curr = nxt;
                ++len;
            }
        }
    }

    std::vector<int> evens, odds;
    for (int L = 1; L < A.n; ++L) {
        if (has_len[L]) {
            rep.lengths.push_back(L);
            if (L % 2 == 0) evens.push_back(L);
            else odds.push_back(L);
        }
    }

    auto analyze_parity = [](const std::vector<int>& vals, int& d_p, int& best_lo, int& best_hi,
                             bool& ok, int& best_margin) {
        if (vals.empty()) return;
        d_p = vals[0];
        int cur_lo = vals[0], cur_hi = vals[0];
        best_lo = cur_lo; best_hi = cur_hi;
        best_margin = cur_hi - (2 * cur_lo + d_p - 2);
        for (size_t i = 1; i < vals.size(); ++i) {
            if (vals[i] == cur_hi + 2) cur_hi = vals[i];
            else cur_lo = cur_hi = vals[i];
            int margin = cur_hi - (2 * cur_lo + d_p - 2);
            if (margin > best_margin) { best_margin = margin; best_lo = cur_lo; best_hi = cur_hi; }
        }
        ok = (best_margin >= 0);
    };

    for (size_t i = 1; i < rep.lengths.size(); ++i)
        rep.max_dyadic_ratio = std::max(rep.max_dyadic_ratio,
                                        static_cast<double>(rep.lengths[i]) / static_cast<double>(rep.lengths[i - 1]));
    analyze_parity(odds, rep.d_odd, rep.odd_iv_lo, rep.odd_iv_hi, rep.odd_ok, rep.odd_margin);
    analyze_parity(evens, rep.d_even, rep.even_iv_lo, rep.even_iv_hi, rep.even_ok, rep.even_margin);
    return rep;
}

// ---------------- Attack 3: Full Cycle-Length Spectrum Audit ----------------

struct CycleSpectrumAudit {
    std::vector<int> present_lengths;
    std::vector<int> missing_lengths_ge_g;
    int girth = 0;
    int c4 = 0, c8 = 0, c16 = 0;
    int has_c32 = 0;
    int has_c64 = 0;
    int smallest_surviving_pow2 = -1;
    std::vector<int> missing_pow2_le_n;
    int longest_consec_run = 0;
    int longest_consec_lo = -1, longest_consec_hi = -1;
    double max_gap_ratio = 1.0;
};

CycleSpectrumAudit audit_cycle_spectrum(const Graph& A, uint64_t seed) {
    CycleSpectrumAudit res;
    res.girth = compute_girth(A);
    std::array<uint8_t, MAXN + 1> present{};
    std::array<uint8_t, MAXN + 1> proven_absent{};

    for (int L = 4; L <= std::min(16, A.n); ++L) {
        if (L < res.girth) { proven_absent[L] = 1; continue; }
        int st = detect_cycle_len_exact(A, L, 4000000LL);
        if (st == 1) present[L] = 1;
        else if (st == 0) proven_absent[L] = 1;
    }

    std::mt19937_64 rng(seed);
    int trials = (A.n <= 48) ? 200000 : 120000;
    for (int t = 0; t < trials; ++t) {
        int s = static_cast<int>(rng() % A.n);
        if (A.deg[s] < 2) continue;
        int curr = s;
        u128 vis = bit128(s);
        for (int step = 1; step < A.n; ++step) {
            int cands[4], nc = 0;
            for (int i = 0; i < A.deg[curr]; ++i) {
                int w = A.nbr[curr][i];
                if (!has_bit(vis, w)) cands[nc++] = w;
            }
            if (nc == 0) break;
            int nxt = cands[rng() % nc];
            vis |= bit128(nxt);
            curr = nxt;
            if (step + 1 >= res.girth && !present[step + 1] && has_bit(A.adj[curr], s)) {
                present[step + 1] = 1;
            }
        }
    }

    for (int L = res.girth; L <= std::min(24, A.n); ++L) {
        if (!present[L] && !proven_absent[L]) {
            int st = detect_cycle_len_exact(A, L, 4000000LL);
            if (st == 1) present[L] = 1;
            else if (st == 0) proven_absent[L] = 1;
        }
    }

    res.c4 = static_cast<int>(count_cycles_global(A, 4));
    res.c8 = static_cast<int>(count_cycles_global(A, 8));
    res.c16 = static_cast<int>(count_cycles_global(A, 16));
    if (res.c4 > 0) present[4] = 1;
    if (res.c8 > 0) present[8] = 1;
    if (res.c16 > 0) present[16] = 1;

    if (A.n >= 32) {
        if (present[32]) res.has_c32 = 1;
        else {
            int st = detect_cycle_len_exact(A, 32, (A.n <= 48) ? 15000000LL : 6000000LL);
            if (st == 1) { present[32] = 1; res.has_c32 = 1; }
            else if (st == 0) { proven_absent[32] = 1; res.has_c32 = 0; }
            else res.has_c32 = -1;
        }
    }
    if (A.n >= 64) {
        if (present[64]) res.has_c64 = 1;
        else {
            int h64 = sample_cycles_len(A, 64, 50000, seed + 646464ULL);
            if (h64 > 0) { present[64] = 1; res.has_c64 = 1; }
            else res.has_c64 = -1;
        }
    }

    for (int L = 3; L <= A.n; ++L) {
        if (present[L]) res.present_lengths.push_back(L);
        else if (L >= res.girth) res.missing_lengths_ge_g.push_back(L);
    }

    for (int p : {4, 8, 16, 32, 64}) {
        if (p > A.n) continue;
        if (present[p]) {
            if (res.smallest_surviving_pow2 == -1) res.smallest_surviving_pow2 = p;
        } else {
            res.missing_pow2_le_n.push_back(p);
        }
    }

    if (!res.present_lengths.empty()) {
        int cur_lo = res.present_lengths[0], cur_hi = res.present_lengths[0];
        res.longest_consec_lo = cur_lo; res.longest_consec_hi = cur_hi; res.longest_consec_run = 1;
        for (size_t i = 1; i < res.present_lengths.size(); ++i) {
            int L = res.present_lengths[i];
            res.max_gap_ratio = std::max(res.max_gap_ratio,
                                         static_cast<double>(L) / static_cast<double>(res.present_lengths[i - 1]));
            if (L == cur_hi + 1) cur_hi = L;
            else cur_lo = cur_hi = L;
            if (cur_hi - cur_lo + 1 > res.longest_consec_run) {
                res.longest_consec_run = cur_hi - cur_lo + 1;
                res.longest_consec_lo = cur_lo;
                res.longest_consec_hi = cur_hi;
            }
        }
    }
    return res;
}

// ---------------- Attack 1: Two-Phase Hard-C8=0 SA Optimizer ----------------

struct Attack1Result {
    std::string family;
    std::string category;
    int n = 0;
    int g_req = 5;
    int actual_girth_H = 0;
    int64_t best_c8 = 0;
    int64_t best_c16 = 0;
    int best_c32_flag = -1;
    int best_c64_flag = -1;
    bool h_3ec = false;
    bool bipartite_A = false;
    double lambda2 = 0.0;
    double max_nontriv_eig = 0.0;
    bool is_ramanujan = false;
    Graph best_graph;
    SpectrumReport spec;
    CycleSpectrumAudit cyc_audit;
};

Attack1Result run_attack1_sa(const Graph& initA, const std::string& family, const std::string& category,
                             int g_req, const std::vector<int>& part_id, bool preserve_part,
                             bool enforce_ramanujan, double w8, double w16, double w32,
                             int steps, uint64_t seed) {
    std::mt19937_64 rng(seed);
    Graph G = initA;
    std::vector<std::pair<int, int>> swappable;
    for (auto [u, v] : G.edges()) {
        if (!preserve_part || (part_id[u] >= 0 && part_id[u] == part_id[v])) {
            swappable.emplace_back(u, v);
        }
    }

    int64_t c8 = count_cycles_global(G, 8);
    int64_t c16 = count_cycles_global(G, 16);
    bool locked_c8_zero = (c8 == 0);

    Graph bestG = G;
    int64_t best_c8 = c8, best_c16 = c16;
    std::uniform_real_distribution<double> u01(0.0, 1.0);

    for (int step = 0; step < steps; ++step) {
        if (c8 == 0 && c16 == 0) {
            Graph H = G; H.add_edge(0, 1);
            if (is_3_edge_connected(H)) { bestG = G; best_c8 = 0; best_c16 = 0; break; }
        }
        if (swappable.size() < 2) break;
        size_t i1 = rng() % swappable.size();
        size_t i2 = rng() % swappable.size();
        if (i1 == i2) continue;
        auto [a, b] = swappable[i1];
        auto [c, d] = swappable[i2];
        if (preserve_part && part_id[a] != part_id[c]) continue;
        if (rng() & 1) std::swap(c, d);
        if (!can_switch_g_exact(G, a, b, c, d, true, g_req)) continue;

        int64_t old8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t old16 = count_cycles_touching4(G, 16, a, b, c, d);
        int old32 = (w32 > 0.0 && G.n >= 32 && (step & 3) == 0)
                        ? sample_c32_touching(G, a, b, c, d, 16, rng) : 0;

        G.remove_edge(a, b); G.remove_edge(c, d);
        G.add_edge(a, c); G.add_edge(b, d);

        int64_t new8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t nc8 = c8 - old8 + new8;

        int cycle_len = std::max(1, steps / 5);
        int in_cycle = step % cycle_len;
        if (locked_c8_zero && nc8 > 0 && in_cycle > cycle_len / 12) {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
            continue;
        }

        int64_t new16 = count_cycles_touching4(G, 16, a, b, c, d);
        int64_t nc16 = c16 - old16 + new16;
        int new32 = (w32 > 0.0 && G.n >= 32 && (step & 3) == 0)
                        ? sample_c32_touching(G, a, b, c, d, 16, rng) : 0;

        double eff_w8 = locked_c8_zero ? (w8 * 20.0) : w8;
        double delta = eff_w8 * static_cast<double>(nc8 - c8)
                     + w16 * static_cast<double>(nc16 - c16)
                     + w32 * static_cast<double>(new32 - old32);

        double frac = static_cast<double>(in_cycle) / static_cast<double>(cycle_len);
        double temp = std::max(0.10, (locked_c8_zero ? 22.0 : 25.0) * (1.0 - frac));

        if (delta <= 0.0 || u01(rng) < std::exp(-delta / temp)) {
            swappable[i1] = {std::min(a, c), std::max(a, c)};
            swappable[i2] = {std::min(b, d), std::max(b, d)};
            c8 = nc8; c16 = nc16;
            if (c8 == 0) locked_c8_zero = true;

            if (std::make_pair(c8, c16) < std::make_pair(best_c8, best_c16)) {
                Graph H = G; H.add_edge(0, 1);
                bool ok = is_connected(G) && is_3_edge_connected(H);
                if (ok && enforce_ramanujan) {
                    auto [l2, lmax] = compute_spectral_gap(H);
                    if (l2 > RAMANUJAN_BOUND) ok = false;
                }
                if (ok) {
                    best_c8 = c8; best_c16 = c16; bestG = G;
                }
            }
        } else {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
        }
    }

    Attack1Result res;
    res.family = family;
    res.category = category;
    res.n = bestG.n;
    res.g_req = g_req;
    res.best_graph = bestG;
    res.best_c8 = count_cycles_global(bestG, 8);
    res.best_c16 = count_cycles_global(bestG, 16);
    res.bipartite_A = is_bipartite(bestG);
    Graph H = bestG; H.add_edge(0, 1);
    res.h_3ec = is_3_edge_connected(H);
    res.actual_girth_H = compute_girth(H);
    auto [l2, lmax] = compute_spectral_gap(H);
    res.lambda2 = l2;
    res.max_nontriv_eig = lmax;
    res.is_ramanujan = (l2 <= RAMANUJAN_BOUND);
    return res;
}

// ---------------- Attack 2: C8-Free SingleSideOddOctave Hunter ----------------

struct Attack2Result {
    std::string family;
    std::string topo;
    int n = 0;
    int64_t c8 = 0;
    int64_t c16 = 0;
    bool h_3ec = false;
    bool bipartite_A = false;
    bool has_s2c = false;
    int d_min = -1;
    int d_odd = -1;
    int odd_iv_lo = -1, odd_iv_hi = -1;
    bool odd_ok = true;
    int odd_margin = 999999;
    bool spec_exact = false;
    Graph best_graph;
    SpectrumReport spec;
};

Attack2Result run_attack2_octave_sa(const Graph& initA, const std::string& family, const std::string& topo,
                                    const std::vector<int>& part_id, bool preserve_part,
                                    bool forbid_s2c, int steps, uint64_t seed) {
    std::mt19937_64 rng(seed);
    Graph G = initA;
    std::vector<std::pair<int, int>> swappable;
    for (auto [u, v] : G.edges()) {
        if (!preserve_part || (part_id[u] >= 0 && part_id[u] == part_id[v])) {
            swappable.emplace_back(u, v);
        }
    }

    int64_t c8 = count_cycles_global(G, 8);
    int dmin = shortest_path_dist(G, 0, 1);
    int dodd_lb = parity_bfs_odd_dist(G);

    auto calc_obj = [&](int64_t x8, int dm, int dodd, bool phase2) -> double {
        double pen_no_odd = (dodd < 0) ? 5000.0 : 0.0;
        if (!phase2 && x8 > 0) return 50.0 * static_cast<double>(x8) + 0.05 * pen_no_odd;
        double odd_val = (dodd < 0) ? 0.0 : static_cast<double>(dodd);
        return 2000.0 * static_cast<double>(x8) + pen_no_odd - 24.0 * odd_val - 6.0 * static_cast<double>(dm);
    };

    double cur_obj = calc_obj(c8, dmin, dodd_lb, c8 == 0);
    bool locked_c8_zero = (c8 == 0);

    Graph bestG = G;
    int64_t best_c8 = c8;
    int best_odd_margin = 999999;
    int best_dodd = (dodd_lb > 0) ? dodd_lb : -1;
    bool found_valid_c8_zero = false;

    auto eval_and_record = [&](const Graph& cand, int64_t cand_c8) {
        if (cand_c8 != 0) return;
        if (parity_bfs_odd_dist(cand) < 0) return;
        Graph H = cand; H.add_edge(0, 1);
        if (!is_connected(cand) || !is_3_edge_connected(H)) return;
        if (forbid_s2c && has_internal_serial_2cut(cand)) return;

        auto sp = compute_spectrum(cand, 400000LL, 15000);
        if (sp.d_odd <= 0) return;
        if (!found_valid_c8_zero || sp.odd_margin < best_odd_margin ||
            (sp.odd_margin == best_odd_margin && sp.d_odd > best_dodd)) {
            found_valid_c8_zero = true;
            best_c8 = 0;
            best_odd_margin = sp.odd_margin;
            best_dodd = sp.d_odd;
            bestG = cand;
        }
    };

    eval_and_record(G, c8);

    std::uniform_real_distribution<double> u01(0.0, 1.0);
    int eval_stride = std::max(100, steps / 120);

    for (int step = 0; step < steps; ++step) {
        if (swappable.size() < 2) break;
        size_t i1 = rng() % swappable.size();
        size_t i2 = rng() % swappable.size();
        if (i1 == i2) continue;
        auto [a, b] = swappable[i1];
        auto [c, d] = swappable[i2];
        if (preserve_part && part_id[a] != part_id[c]) continue;
        if (rng() & 1) std::swap(c, d);
        if (!can_switch_g5(G, a, b, c, d, true)) continue;

        int64_t old8 = count_cycles_touching4(G, 8, a, b, c, d);
        G.remove_edge(a, b); G.remove_edge(c, d);
        G.add_edge(a, c); G.add_edge(b, d);

        int64_t new8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t nc8 = c8 - old8 + new8;

        int cycle_len = std::max(1, steps / 4);
        int in_cycle = step % cycle_len;
        if (locked_c8_zero && nc8 > 0 && in_cycle > cycle_len / 15) {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
            continue;
        }

        int ndm = shortest_path_dist(G, 0, 1);
        if (ndm < 0) {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
            continue;
        }
        int ndodd = parity_bfs_odd_dist(G);
        double nobj = calc_obj(nc8, ndm, ndodd, locked_c8_zero);
        double frac = static_cast<double>(in_cycle) / static_cast<double>(cycle_len);
        double temp = locked_c8_zero ? std::max(0.15, 16.0 * (1.0 - frac)) : std::max(0.10, 6.0 * (1.0 - frac));

        if (nobj <= cur_obj || u01(rng) < std::exp(-(nobj - cur_obj) / temp)) {
            swappable[i1] = {std::min(a, c), std::max(a, c)};
            swappable[i2] = {std::min(b, d), std::max(b, d)};
            c8 = nc8; dmin = ndm; dodd_lb = ndodd; cur_obj = nobj;
            if (!locked_c8_zero && c8 == 0) {
                locked_c8_zero = true;
                cur_obj = calc_obj(c8, dmin, dodd_lb, true);
            }
            if (!found_valid_c8_zero && c8 < best_c8) {
                Graph H = G; H.add_edge(0, 1);
                if (is_connected(G) && is_3_edge_connected(H)) { best_c8 = c8; bestG = G; }
            }

            if (c8 == 0 && (ndodd > best_dodd || (step % eval_stride == 0))) {
                eval_and_record(G, c8);
                if (found_valid_c8_zero && best_odd_margin < 0) {
                    auto sp_hi = compute_spectrum(bestG, 20000000LL, 150000);
                    if (sp_hi.odd_margin < 0 && sp_hi.d_odd > 0) break;
                }
            }
        } else {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
        }
    }

    Attack2Result res;
    res.family = family;
    res.topo = topo;
    res.n = bestG.n;
    res.best_graph = bestG;
    res.c8 = count_cycles_global(bestG, 8);
    res.c16 = count_cycles_global(bestG, 16);
    res.bipartite_A = is_bipartite(bestG);
    Graph H = bestG; H.add_edge(0, 1);
    res.h_3ec = is_3_edge_connected(H);
    res.has_s2c = has_internal_serial_2cut(bestG);
    res.d_min = shortest_path_dist(bestG, 0, 1);
    int64_t final_budget = (bestG.n <= 32) ? 35000000LL : 12000000LL;
    res.spec = compute_spectrum(bestG, final_budget, 200000);
    res.d_odd = res.spec.d_odd;
    res.odd_iv_lo = res.spec.odd_iv_lo;
    res.odd_iv_hi = res.spec.odd_iv_hi;
    res.odd_ok = res.spec.odd_ok;
    res.odd_margin = res.spec.odd_margin;
    res.spec_exact = res.spec.exact;
    return res;
}

// ---------------- Self-Test ----------------

void run_unit_selftest() {
    Graph M; build_mcgee(M);
    int gm = compute_girth(M);
    if (gm != 7 || !is_3_edge_connected(M)) {
        std::cerr << "SELF-TEST FAILED: McGee girth=" << gm << "\n";
        std::exit(1);
    }
    Graph Cx; build_coxeter(Cx);
    int gcx = compute_girth(Cx);
    if (gcx != 7 || !is_3_edge_connected(Cx)) {
        std::cerr << "SELF-TEST FAILED: Coxeter girth=" << gcx << "\n";
        std::exit(1);
    }
    Graph TC; build_tutte_coxeter(TC);
    int gtc = compute_girth(TC);
    if (gtc != 8 || !is_3_edge_connected(TC)) {
        std::cerr << "SELF-TEST FAILED: Tutte-Coxeter girth=" << gtc << "\n";
        std::exit(1);
    }
    std::mt19937_64 rng(12345);
    Graph G = make_near2_from_cubic(TC, 0, 1);
    auto es = G.edges();
    int checked_g7 = 0;
    for (int t = 0; t < 200 && checked_g7 < 15; ++t) {
        auto [a, b] = es[rng() % es.size()];
        auto [c, d] = es[rng() % es.size()];
        if (a == c || a == d || b == c || b == d) continue;
        if (!can_switch_g_exact(G, a, b, c, d, true, 7)) continue;
        Graph G2 = G;
        G2.remove_edge(a, b); G2.remove_edge(c, d);
        G2.add_edge(a, c); G2.add_edge(b, d);
        Graph H2 = G2; H2.add_edge(0, 1);
        if (compute_girth(H2) < 7) {
            std::cerr << "SELF-TEST FAILED: can_switch_g_exact(7) allowed girth < 7!\n";
            std::exit(1);
        }
        ++checked_g7;
    }
    auto [l2_tc, lmax_tc] = compute_spectral_gap(TC);
    if (std::abs(l2_tc - 2.0) > 1e-3) {
        std::cerr << "SELF-TEST FAILED: Tutte-Coxeter lambda_2 expected 2.0, got " << l2_tc << "\n";
        std::exit(1);
    }
    std::cout << "[SELF-TEST PASS] McGee(g=7), Coxeter(g=7), Tutte-Coxeter(g=8, lam2="
              << std::fixed << std::setprecision(4) << l2_tc
              << "), g>=7 switch exactness (" << checked_g7 << " switches) verified.\n" << std::flush;
}

std::string edges_to_json(const Graph& G) {
    std::ostringstream oss;
    oss << "[";
    auto es = G.edges();
    for (size_t i = 0; i < es.size(); ++i) {
        if (i) oss << ",";
        oss << "[" << es[i].first << "," << es[i].second << "]";
    }
    oss << "]";
    return oss.str();
}

std::string vec_to_json(const std::vector<int>& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ",";
        oss << v[i];
    }
    oss << "]";
    return oss.str();
}

// ---------------- Main Driver ----------------

int main(int argc, char** argv) {
    bool quick_mode = false;
    std::string out_file = "wave12_agent6_results.json";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--quick") quick_mode = true;
        else if (arg == "--out" && i + 1 < argc) out_file = argv[++i];
    }

    auto t_start = std::chrono::steady_clock::now();
    std::cout << "=== Wave 12 Agent 6 — Erdős #64 Target III Siege ===\n";
    std::cout << "OpenMP threads: " << omp_get_max_threads()
              << " | Mode: " << (quick_mode ? "QUICK" : "FULL") << "\n" << std::flush;

    run_unit_selftest();

    struct Job1 {
        std::string family;
        std::string category;
        int kind;
        int n;
        int param;
        int g_req;
        int steps;
        uint64_t seed;
    };

    std::vector<Job1> jobs1;
    int r_base = quick_mode ? 2 : 8;
    int s_base = quick_mode ? 4000 : 80000;

    // 1A. 2-cover / Z_2-voltage-graph lifts (n in [24, 96])
    std::vector<int> v_ns = quick_mode
        ? std::vector<int>{24, 32, 48, 64}
        : std::vector<int>{24, 28, 32, 36, 40, 48, 56, 60, 64, 72, 80, 96};
    for (int n : v_ns) {
        int rc = (n <= 48) ? r_base : std::max(2, r_base / 2);
        int st = (n <= 48) ? s_base : (s_base * 2 / 3);
        for (int r = 0; r < rc; ++r) {
            jobs1.push_back({"voltage2_n" + std::to_string(n), "voltage2_lift", 0, n, 0, 5, st,
                             100000ULL + n * 100 + r});
        }
    }

    // 1B. Single n/2 sparse-cut graphs (k=3 for odd n/2, k=4 for even n/2, n in [28, 96])
    std::vector<int> hc_ns = quick_mode
        ? std::vector<int>{30, 42, 48, 64}
        : std::vector<int>{28, 30, 34, 38, 42, 48, 50, 54, 62, 64, 74, 82, 90, 96};
    for (int n : hc_ns) {
        int rc = (n <= 54) ? r_base : std::max(2, r_base / 2);
        int st = (n <= 54) ? s_base : (s_base * 2 / 3);
        for (int r = 0; r < rc; ++r) {
            int kcut = ((n / 2) % 2 == 1) ? 3 : 4;
            jobs1.push_back({"halfcut_k" + std::to_string(kcut) + "_n" + std::to_string(n),
                             "single_half_cut", 1, n, kcut, 5, st, 200000ULL + n * 100 + r});
        }
    }

    // 1C. Uniform Ramanujan / expander cubic graphs minus an edge (n in [24, 96])
    std::vector<int> ram_ns = quick_mode
        ? std::vector<int>{24, 32, 48, 64}
        : std::vector<int>{24, 28, 32, 36, 40, 48, 56, 64, 72, 80, 96};
    for (int n : ram_ns) {
        int rc = (n <= 48) ? r_base : std::max(2, r_base / 2);
        int st = (n <= 48) ? s_base : (s_base * 2 / 3);
        for (int r = 0; r < rc; ++r) {
            jobs1.push_back({"ramanujan_n" + std::to_string(n), "ramanujan_expander", 2, n, 0, 5, st,
                             300000ULL + n * 100 + r});
        }
    }

    // 1D. Exact g >= 7 Near2 graphs (n in [24, 64])
    std::vector<int> g7_ns = quick_mode
        ? std::vector<int>{24, 28, 30, 36}
        : std::vector<int>{24, 28, 30, 32, 36, 40, 48, 56, 64};
    for (int n : g7_ns) {
        int rc = (n <= 40) ? r_base : std::max(2, r_base / 2);
        int st = (n <= 40) ? (s_base * 2 / 3) : (s_base / 2);
        for (int r = 0; r < rc; ++r) {
            jobs1.push_back({"g7_near2_n" + std::to_string(n), "g7_near2", 3, n, 0, 7, st,
                             400000ULL + n * 100 + r});
        }
    }

    // 1E. Deep two-phase hard-C8=0 general g>=5 Near2 siege (n in [24, 96])
    std::vector<int> gen_ns = quick_mode
        ? std::vector<int>{24, 32, 48}
        : std::vector<int>{24, 26, 28, 30, 32, 36, 40, 48, 56, 64, 72, 80, 96};
    for (int n : gen_ns) {
        int rc = (n <= 48) ? (quick_mode ? 2 : 12) : std::max(2, r_base / 2);
        int st = (n <= 48) ? (s_base * 3 / 2) : s_base;
        for (int r = 0; r < rc; ++r) {
            jobs1.push_back({"deep_g5_n" + std::to_string(n), "general_g5_deep", 4, n, 0, 5, st,
                             500000ULL + n * 100 + r});
        }
    }

    std::cout << "\n[Attack 1] Queued " << jobs1.size() << " parallel SA jobs...\n" << std::flush;
    std::vector<Attack1Result> res1(jobs1.size());
    std::atomic<int> done1{0};

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < static_cast<int>(jobs1.size()); ++idx) {
        const auto& jb = jobs1[idx];
        std::mt19937_64 rng(jb.seed);
        Graph initA;
        std::vector<int> part_id;
        bool built = false, preserve_part = false, enforce_ram = false;

        if (jb.kind == 0) {
            Graph L;
            if (build_optimized_voltage_lift(jb.n, L, rng, quick_mode ? 150 : 800)) {
                auto es = L.edges();
                auto [u, v] = es[rng() % es.size()];
                initA = make_near2_from_cubic(L, u, v);
                built = true;
            }
        } else if (jb.kind == 1) {
            built = build_single_half_cut_near2(jb.n, jb.param, initA, part_id, rng);
            preserve_part = true;
        } else if (jb.kind == 2) {
            Graph bestC;
            double best_l2 = 99.0;
            for (int t = 0; t < 12; ++t) {
                Graph C;
                if (build_random_g5_cubic(jb.n, C, rng)) {
                    auto [l2, lmax] = compute_spectral_gap(C);
                    if (l2 < best_l2) { best_l2 = l2; bestC = C; }
                    if (l2 <= RAMANUJAN_BOUND) break;
                }
            }
            if (best_l2 < 50.0) {
                auto es = bestC.edges();
                auto [u, v] = es[rng() % es.size()];
                initA = make_near2_from_cubic(bestC, u, v);
                built = true;
                enforce_ram = (best_l2 <= RAMANUJAN_BOUND);
            }
        } else if (jb.kind == 3) {
            Graph C;
            if (build_random_g7_cubic(jb.n, C, rng)) {
                auto es = C.edges();
                auto [u, v] = es[rng() % es.size()];
                initA = make_near2_from_cubic(C, u, v);
                built = true;
            }
        } else if (jb.kind == 4) {
            Graph C;
            if (build_random_g5_cubic(jb.n, C, rng)) {
                auto es = C.edges();
                auto [u, v] = es[rng() % es.size()];
                initA = make_near2_from_cubic(C, u, v);
                built = true;
            }
        }

        if (built) {
            double w32 = (jb.n >= 32 && (jb.seed % 3 == 0)) ? 12.0 : 0.0;
            res1[idx] = run_attack1_sa(initA, jb.family, jb.category, jb.g_req, part_id,
                                       preserve_part, enforce_ram, 80.0, 1.0, w32,
                                       jb.steps, jb.seed + 77777ULL);
        } else {
            res1[idx].family = jb.family;
            res1[idx].category = jb.category;
            res1[idx].n = -1;
        }

        int dc = ++done1;
        if (dc % std::max(1, static_cast<int>(jobs1.size()) / 10) == 0 || dc == static_cast<int>(jobs1.size())) {
            #pragma omp critical
            { std::cout << "  [Attack 1] Progress: " << dc << "/" << jobs1.size() << "\n" << std::flush; }
        }
    }

    // ==================== ATTACK 2 JOB QUEUE ====================
    struct Job2 {
        std::string family;
        std::string topo;
        int kind;
        int p1, p2;
        int steps;
        uint64_t seed;
    };

    std::vector<Job2> jobs2;
    int r2 = quick_mode ? 2 : 8;
    int s2 = quick_mode ? 3000 : 60000;

    std::vector<int> a2_ns = quick_mode
        ? std::vector<int>{24, 30, 36, 48}
        : std::vector<int>{24, 26, 28, 30, 32, 36, 40, 44, 48, 52, 56, 60};
    for (int n : a2_ns) {
        for (int r = 0; r < r2; ++r) {
            jobs2.push_back({"oct_nos2c_n" + std::to_string(n), "zero_serial_2cut", 0, n, 0, s2,
                             600000ULL + n * 100 + r});
        }
    }
    for (int n : a2_ns) {
        for (int r = 0; r < r2 / 2; ++r) {
            jobs2.push_back({"oct_hdfree_n" + std::to_string(n), "high_diameter", 1, n, 0, s2,
                             700000ULL + n * 100 + r});
        }
    }
    std::vector<std::pair<int, int>> s2c_cfgs = quick_mode
        ? std::vector<std::pair<int, int>>{{2, 12}, {3, 12}}
        : std::vector<std::pair<int, int>>{{2, 12}, {2, 14}, {2, 16}, {2, 18}, {3, 12}, {3, 14}, {3, 16}, {3, 18}};
    for (auto [K, m0] : s2c_cfgs) {
        for (int r = 0; r < r2; ++r) {
            jobs2.push_back({"oct_s2c_K" + std::to_string(K) + "_m" + std::to_string(m0),
                             "serial_2cut_chain", 2, K, m0, s2, 800000ULL + K * 1000 + m0 * 10 + r});
        }
    }

    std::cout << "\n[Attack 2] Queued " << jobs2.size() << " parallel C8=0 Odd-Octave Hunter jobs...\n" << std::flush;
    std::vector<Attack2Result> res2(jobs2.size());
    std::atomic<int> done2{0};

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < static_cast<int>(jobs2.size()); ++idx) {
        const auto& jb = jobs2[idx];
        std::mt19937_64 rng(jb.seed);
        Graph initA;
        std::vector<int> part_id;
        bool built = false, preserve_part = false, forbid_s2c = (jb.kind == 0);

        if (jb.kind == 0 || jb.kind == 1) {
            Graph C;
            if (build_random_g5_cubic(jb.p1, C, rng)) {
                auto es = C.edges();
                auto [u, v] = es[rng() % es.size()];
                initA = make_near2_from_cubic(C, u, v);
                built = true;
            }
        } else if (jb.kind == 2) {
            built = build_serial2cut_chain_near2(jb.p1, jb.p2, initA, part_id, rng);
            preserve_part = ((jb.seed & 1) == 0);
        }

        if (built) {
            res2[idx] = run_attack2_octave_sa(initA, jb.family, jb.topo, part_id,
                                              preserve_part, forbid_s2c, jb.steps, jb.seed + 88888ULL);
        } else {
            res2[idx].family = jb.family;
            res2[idx].topo = jb.topo;
            res2[idx].n = -1;
        }

        int dc = ++done2;
        if (dc % std::max(1, static_cast<int>(jobs2.size()) / 10) == 0 || dc == static_cast<int>(jobs2.size())) {
            #pragma omp critical
            { std::cout << "  [Attack 2] Progress: " << dc << "/" << jobs2.size() << "\n" << std::flush; }
        }
    }

    // ==================== COLLECT BEST & RUN ATTACK 3 AUDIT ====================
    std::map<std::string, int> best1_per_fam;
    std::vector<int> zero_c8_c16_indices;
    for (int i = 0; i < static_cast<int>(res1.size()); ++i) {
        if (res1[i].n <= 0) continue;
        if (res1[i].best_c8 == 0 && res1[i].best_c16 == 0) zero_c8_c16_indices.push_back(i);
        auto it = best1_per_fam.find(res1[i].family);
        auto key = [&](int k) { return std::make_tuple(res1[k].best_c8, res1[k].best_c16); };
        if (it == best1_per_fam.end() || key(i) < key(it->second)) {
            best1_per_fam[res1[i].family] = i;
        }
    }

    std::map<std::string, int> best2_per_fam;
    std::vector<int> c8_zero_odd_violators;
    for (int i = 0; i < static_cast<int>(res2.size()); ++i) {
        if (res2[i].n <= 0) continue;
        if (res2[i].c8 == 0 && res2[i].d_odd > 0 && !res2[i].odd_ok) {
            c8_zero_odd_violators.push_back(i);
        }
        auto it = best2_per_fam.find(res2[i].family);
        auto key = [&](int k) {
            int bad_odd = (res2[k].d_odd <= 0) ? 1 : 0;
            return std::make_tuple(res2[k].c8, bad_odd, res2[k].odd_margin, -res2[k].d_odd);
        };
        if (it == best2_per_fam.end() || key(i) < key(it->second)) {
            best2_per_fam[res2[i].family] = i;
        }
    }

    std::set<int> audit_ids(zero_c8_c16_indices.begin(), zero_c8_c16_indices.end());
    for (auto& [fam, idx] : best1_per_fam) audit_ids.insert(idx);
    std::vector<int> audit_vec(audit_ids.begin(), audit_ids.end());

    std::cout << "\n[Attack 3] Auditing exact cycle-length spectra & SlotChain gaps on "
              << audit_vec.size() << " sharpest extremizers...\n" << std::flush;

    #pragma omp parallel for schedule(dynamic)
    for (int k = 0; k < static_cast<int>(audit_vec.size()); ++k) {
        int idx = audit_vec[k];
        res1[idx].cyc_audit = audit_cycle_spectrum(res1[idx].best_graph, 999000ULL + idx * 137ULL);
        res1[idx].best_c32_flag = res1[idx].cyc_audit.has_c32;
        res1[idx].best_c64_flag = res1[idx].cyc_audit.has_c64;
        int64_t sbud = (res1[idx].n <= 30) ? 20000000LL : 4000000LL;
        res1[idx].spec = compute_spectrum(res1[idx].best_graph, sbud, 80000);
    }

    auto t_end = std::chrono::steady_clock::now();
    double wall_s = std::chrono::duration<double>(t_end - t_start).count();

    int c8_zero_fams = 0;
    int64_t global_min_c16_at_c8_0 = std::numeric_limits<int64_t>::max();
    std::string global_min_c16_fam = "NONE";
    int global_min_c16_n = -1;

    std::cout << "\n=== ATTACK 1 & 3 SUMMARY (Sharpest Extremizers by Family) ===\n";
    for (auto& [fam, idx] : best1_per_fam) {
        const auto& r = res1[idx];
        if (r.best_c8 == 0) {
            ++c8_zero_fams;
            if (r.best_c16 < global_min_c16_at_c8_0) {
                global_min_c16_at_c8_0 = r.best_c16;
                global_min_c16_fam = r.family;
                global_min_c16_n = r.n;
            }
        }
        std::cout << "  " << std::left << std::setw(22) << fam
                  << " n=" << std::setw(2) << r.n
                  << " g=" << r.actual_girth_H
                  << " C8=" << std::setw(3) << r.best_c8
                  << " C16=" << std::setw(5) << r.best_c16
                  << " C32=" << std::setw(2) << r.best_c32_flag
                  << " C64=" << std::setw(2) << r.best_c64_flag
                  << " lam2=" << std::fixed << std::setprecision(3) << r.lambda2
                  << (r.is_ramanujan ? "(R)" : "   ")
                  << " min2k=" << std::setw(2) << r.cyc_audit.smallest_surviving_pow2
                  << " run=[" << r.cyc_audit.longest_consec_lo << ".." << r.cyc_audit.longest_consec_hi << "]"
                  << " gap=" << std::setprecision(3) << r.cyc_audit.max_gap_ratio
                  << "\n";
    }

    int min_c8_zero_odd_margin = 999999;
    std::string min_odd_fam = "NONE";
    int min_c8_zero_nos2c_margin = 999999;
    std::string min_nos2c_fam = "NONE";

    std::cout << "\n=== ATTACK 2 SUMMARY (C8=0 SingleSideOddOctave Hunt) ===\n";
    for (auto& [fam, idx] : best2_per_fam) {
        const auto& r = res2[idx];
        if (r.c8 == 0 && r.d_odd > 0) {
            if (r.odd_margin < min_c8_zero_odd_margin) {
                min_c8_zero_odd_margin = r.odd_margin;
                min_odd_fam = r.family;
            }
            if (!r.has_s2c && r.odd_margin < min_c8_zero_nos2c_margin) {
                min_c8_zero_nos2c_margin = r.odd_margin;
                min_nos2c_fam = r.family;
            }
        }
        std::cout << "  " << std::left << std::setw(20) << fam
                  << " n=" << std::setw(2) << r.n
                  << " C8=" << std::setw(2) << r.c8
                  << " C16=" << std::setw(5) << r.c16
                  << " s2c=" << r.has_s2c
                  << " dmin=" << std::setw(2) << r.d_min
                  << " dodd=" << std::setw(2) << r.d_odd
                  << " odd_iv=[" << r.odd_iv_lo << "," << r.odd_iv_hi << "]"
                  << " odd_m=" << std::setw(4) << r.odd_margin
                  << " ok=" << r.odd_ok
                  << (r.spec_exact ? " [EXACT]" : " [SAMP]") << "\n";
    }

    std::cout << "\n=== HEADLINE METRICS ===\n";
    std::cout << "Attack 1 families reaching C8=0 exact: " << c8_zero_fams << "/" << best1_per_fam.size() << "\n";
    std::cout << "Attack 1 simultaneous (C8=0, C16=0) witnesses: " << zero_c8_c16_indices.size() << "\n";
    std::cout << "Attack 1 sharpest C16 floor at C8=0: " << global_min_c16_at_c8_0
              << " (" << global_min_c16_fam << ", n=" << global_min_c16_n << ")\n";
    std::cout << "Attack 2 C8=0 SingleSideOddOctave violators (odd_margin < 0): " << c8_zero_odd_violators.size() << "\n";
    std::cout << "Attack 2 min odd_margin at C8=0 (overall): " << min_c8_zero_odd_margin << " (" << min_odd_fam << ")\n";
    std::cout << "Attack 2 min odd_margin at C8=0 (zero-serial-2-cut): " << min_c8_zero_nos2c_margin << " (" << min_nos2c_fam << ")\n";
    std::cout << "Wall time: " << std::fixed << std::setprecision(2) << wall_s << "s\n" << std::flush;

    std::ofstream ofs(out_file);
    ofs << "{\n";
    ofs << "  \"agent\": \"wave12_agent6\",\n";
    ofs << "  \"mode\": \"" << (quick_mode ? "quick" : "full") << "\",\n";
    ofs << "  \"wall_seconds\": " << std::fixed << std::setprecision(2) << wall_s << ",\n";
    ofs << "  \"attack1_jobs\": " << jobs1.size() << ",\n";
    ofs << "  \"attack2_jobs\": " << jobs2.size() << ",\n";
    ofs << "  \"attack1_c8_zero_families\": " << c8_zero_fams << ",\n";
    ofs << "  \"attack1_total_families\": " << best1_per_fam.size() << ",\n";
    ofs << "  \"simultaneous_c8_c16_zero_count\": " << zero_c8_c16_indices.size() << ",\n";
    ofs << "  \"sharpest_c16_at_c8_zero\": " << (global_min_c16_at_c8_0 == std::numeric_limits<int64_t>::max() ? -1 : global_min_c16_at_c8_0) << ",\n";
    ofs << "  \"sharpest_c16_family\": \"" << global_min_c16_fam << "\",\n";
    ofs << "  \"sharpest_c16_n\": " << global_min_c16_n << ",\n";
    ofs << "  \"c8_zero_odd_octave_violators_count\": " << c8_zero_odd_violators.size() << ",\n";
    ofs << "  \"min_odd_margin_c8_zero_overall\": " << min_c8_zero_odd_margin << ",\n";
    ofs << "  \"min_odd_margin_c8_zero_overall_family\": \"" << min_odd_fam << "\",\n";
    ofs << "  \"min_odd_margin_c8_zero_nos2c\": " << min_c8_zero_nos2c_margin << ",\n";
    ofs << "  \"min_odd_margin_c8_zero_nos2c_family\": \"" << min_nos2c_fam << "\",\n";

    ofs << "  \"attack1_best_per_family\": [\n";
    size_t cnt1 = 0;
    for (auto& [fam, idx] : best1_per_fam) {
        const auto& r = res1[idx];
        ofs << "    {\n";
        ofs << "      \"family\": \"" << r.family << "\", \"category\": \"" << r.category
            << "\", \"n\": " << r.n << ", \"g_req\": " << r.g_req
            << ", \"girth_H\": " << r.actual_girth_H
            << ", \"h_3ec\": " << (r.h_3ec ? "true" : "false")
            << ", \"bipartite_A\": " << (r.bipartite_A ? "true" : "false")
            << ", \"c8\": " << r.best_c8 << ", \"c16\": " << r.best_c16
            << ", \"c32_flag\": " << r.best_c32_flag << ", \"c64_flag\": " << r.best_c64_flag
            << ", \"lambda2\": " << std::setprecision(5) << r.lambda2
            << ", \"max_nontriv_eig\": " << r.max_nontriv_eig
            << ", \"is_ramanujan\": " << (r.is_ramanujan ? "true" : "false")
            << ", \"smallest_surviving_pow2\": " << r.cyc_audit.smallest_surviving_pow2
            << ", \"missing_pow2_le_n\": " << vec_to_json(r.cyc_audit.missing_pow2_le_n)
            << ", \"longest_consec_run\": [" << r.cyc_audit.longest_consec_lo << "," << r.cyc_audit.longest_consec_hi << "]"
            << ", \"cyc_max_gap_ratio\": " << std::setprecision(4) << r.cyc_audit.max_gap_ratio
            << ", \"odd_ok\": " << (r.spec.odd_ok ? "true" : "false")
            << ", \"odd_margin\": " << r.spec.odd_margin << ",\n";
        ofs << "      \"cycle_lengths_present\": " << vec_to_json(r.cyc_audit.present_lengths) << ",\n";
        ofs << "      \"edges\": " << edges_to_json(r.best_graph) << "\n";
        ofs << "    }" << (++cnt1 < best1_per_fam.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n";

    ofs << "  \"attack2_best_per_family\": [\n";
    size_t cnt2 = 0;
    for (auto& [fam, idx] : best2_per_fam) {
        const auto& r = res2[idx];
        ofs << "    {\n";
        ofs << "      \"family\": \"" << r.family << "\", \"topo\": \"" << r.topo
            << "\", \"n\": " << r.n << ", \"c8\": " << r.c8 << ", \"c16\": " << r.c16
            << ", \"h_3ec\": " << (r.h_3ec ? "true" : "false")
            << ", \"bipartite_A\": " << (r.bipartite_A ? "true" : "false")
            << ", \"has_s2c\": " << (r.has_s2c ? "true" : "false")
            << ", \"d_min\": " << r.d_min << ", \"d_odd\": " << r.d_odd
            << ", \"odd_iv\": [" << r.odd_iv_lo << "," << r.odd_iv_hi << "]"
            << ", \"odd_ok\": " << (r.odd_ok ? "true" : "false")
            << ", \"odd_margin\": " << r.odd_margin
            << ", \"spec_exact\": " << (r.spec_exact ? "true" : "false") << ",\n";
        ofs << "      \"spectrum\": " << vec_to_json(r.spec.lengths) << ",\n";
        ofs << "      \"edges\": " << edges_to_json(r.best_graph) << "\n";
        ofs << "    }" << (++cnt2 < best2_per_fam.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n";
    ofs << "}\n";
    ofs.close();
    std::cout << "Wrote " << out_file << "\n";
    return 0;
}
