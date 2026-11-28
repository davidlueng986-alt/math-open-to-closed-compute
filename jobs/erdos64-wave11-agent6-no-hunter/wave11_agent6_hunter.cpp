// Wave 11 Agent 6 — Erdős #64 Target III (Engineered NO Counterexample Hunter)
// C++20 + OpenMP hybrid solver for:
//   Pathway A: Power-free g>=5 Near2 2-port sides (general, twisted-ladder/serial-2-cut,
//              brick-chain/3-cut, generalized Petersen), exact (u,v)-path spectrum P_A,
//              SingleSideOddOctave/EvenOctave violation & dyadic gap audit, and
//              all-pairs desynchronized 2-cut gluing (P_A + P_B + 2) cap {2^k} = empty.
//   Pathway B: Explicit tau_e(C_{2^k}(G)) = 1 EGRob witness search across 3-edge-connected
//              g>=5 cubic graphs (n in [18, 120]), minimizing e-avoiding 2^k-cycles
//              (C8, C16, C32, C64).
//
// Compile: g++ -O3 -march=native -std=c++20 -fopenmp -Wall -Wextra wave11_agent6_hunter.cpp -o wave11_agent6_hunter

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

int shortest_path_dist(const Graph& G, int s, int t) {
    std::array<int, MAXN> dist;
    dist.fill(-1);
    std::array<int, MAXN> q;
    int head = 0, tail = 0;
    dist[s] = 0;
    q[tail++] = s;
    while (head < tail) {
        int u = q[head++];
        if (u == t) return dist[u];
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i];
            if (dist[w] == -1) { dist[w] = dist[u] + 1; q[tail++] = w; }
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

bool has_cycle_exact(const Graph& G, int L, int avoid_u = -1, int avoid_v = -1) {
    if (L > G.n) return false;
    Graph H = G;
    if (avoid_u >= 0 && avoid_v >= 0) H.remove_edge(avoid_u, avoid_v);
    const int half = L / 2;
    u128 forb = 0;
    for (int s = 0; s <= H.n - L; ++s) {
        std::array<std::vector<u128>, MAXN> by_end;
        struct Frame { int u; int d; u128 mask; };
        std::vector<Frame> st;
        st.reserve(1024);
        st.push_back({s, 0, bit128(s)});
        while (!st.empty()) {
            auto [u, d, mask] = st.back();
            st.pop_back();
            if (d == half) {
                u128 req = bit128(s) | bit128(u);
                auto& vec = by_end[u];
                for (u128 pm : vec) {
                    if ((mask & pm) == req) return true;
                }
                vec.push_back(mask);
                continue;
            }
            for (int i = 0; i < H.deg[u]; ++i) {
                int w = H.nbr[u][i];
                u128 bw = bit128(w);
                if (!(forb & bw) && !(mask & bw)) {
                    st.push_back({w, d + 1, mask | bw});
                }
            }
        }
        forb |= bit128(s);
    }
    return false;
}

int sample_cycles_len(const Graph& G, int L, int trials, uint64_t seed, int avoid_u = -1, int avoid_v = -1) {
    if (L > G.n) return 0;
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
                if ((curr == avoid_u && w == avoid_v) || (curr == avoid_v && w == avoid_u)) continue;
                if (!has_bit(vis, w)) cands[nc++] = w;
            }
            if (nc == 0) { ok = false; break; }
            int nxt = cands[rng() % nc];
            vis |= bit128(nxt);
            curr = nxt;
        }
        if (ok && has_bit(G.adj[curr], s) &&
            !((curr == avoid_u && s == avoid_v) || (curr == avoid_v && s == avoid_u))) {
            ++hits;
        }
    }
    return hits;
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

bool build_gen_petersen_g5(int m, int r, Graph& G) {
    int n = 2 * m;
    G.clear(n);
    for (int i = 0; i < m; ++i) {
        G.add_edge(i, (i + 1) % m);
        G.add_edge(i, m + i);
        G.add_edge(m + i, m + ((i + r) % m));
    }
    return has_girth_ge5(G) && is_3_edge_connected(G);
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

bool build_modular_3cut_ring(int K, int m0, bool near2, Graph& G, std::vector<int>& mod_id,
                             std::vector<std::pair<int, int>>& cut_edges, std::mt19937_64& rng) {
    int n = K * m0;
    if (n > MAXN) return false;
    for (int attempt = 0; attempt < 250; ++attempt) {
        G.clear(n);
        mod_id.assign(n, 0);
        cut_edges.clear();
        std::vector<std::array<int, 3>> lp(K), rp(K);
        bool ok = true;
        for (int k = 0; k < K; ++k) {
            Graph M;
            if (!build_random_g5_cubic(m0, M, rng)) { ok = false; break; }
            int off = k * m0;
            for (int i = 0; i < m0; ++i) mod_id[off + i] = k;
            auto es = M.edges();
            std::shuffle(es.begin(), es.end(), rng);
            std::vector<std::pair<int, int>> chosen;
            u128 used = 0;
            for (auto [u, v] : es) {
                if (has_bit(used, u) || has_bit(used, v)) continue;
                bool dist_ok = true;
                for (auto [pu, pv] : chosen) {
                    if (shortest_path_dist(M, u, pu) < 2 || shortest_path_dist(M, v, pv) < 2) {
                        dist_ok = false; break;
                    }
                }
                if (dist_ok) {
                    chosen.emplace_back(u, v);
                    used |= bit128(u) | bit128(v);
                    if (chosen.size() == 3) break;
                }
            }
            if (chosen.size() < 3) { ok = false; break; }
            for (auto [u, v] : chosen) M.remove_edge(u, v);
            for (auto [u, v] : M.edges()) G.add_edge(off + u, off + v);
            for (int j = 0; j < 3; ++j) {
                lp[k][j] = off + chosen[j].first;
                rp[k][j] = off + chosen[j].second;
            }
        }
        if (!ok) continue;
        for (int k = 0; k < K; ++k) {
            int nxt = (k + 1) % K;
            for (int j = 0; j < 3; ++j) {
                int u = rp[k][j], v = lp[nxt][j];
                G.add_edge(u, v);
                cut_edges.emplace_back(std::min(u, v), std::max(u, v));
            }
        }
        if (!has_girth_ge5(G) || !is_3_edge_connected(G)) continue;

        if (near2) {
            int du = cut_edges[0].first, dv = cut_edges[0].second;
            G.remove_edge(du, dv);
            std::vector<int> perm(n);
            std::iota(perm.begin(), perm.end(), 0);
            std::swap(perm[0], perm[du]);
            int dv_pos = (dv == 0) ? du : dv;
            std::swap(perm[1], perm[dv_pos]);
            std::vector<int> inv(n);
            for (int i = 0; i < n; ++i) inv[perm[i]] = i;

            Graph G2;
            G2.clear(n);
            for (auto [a, b] : G.edges()) G2.add_edge(inv[a], inv[b]);
            std::vector<int> mod2(n);
            for (int i = 0; i < n; ++i) mod2[inv[i]] = mod_id[i];
            for (auto& e : cut_edges) {
                int a = inv[e.first], b = inv[e.second];
                e = {std::min(a, b), std::max(a, b)};
            }
            G = G2;
            mod_id = mod2;
        }
        return true;
    }
    return false;
}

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

struct SpectrumReport {
    bool exact = false;
    int d_min = -1, d_odd = -1, d_even = -1;
    int odd_iv_lo = -1, odd_iv_hi = -1;
    int even_iv_lo = -1, even_iv_hi = -1;
    bool odd_ok = false, even_ok = false;
    int odd_margin = -999999, even_margin = -999999;
    double max_dyadic_ratio = 1.0, max_odd_dyadic_ratio = 1.0;
    std::vector<int> lengths;
};

SpectrumReport compute_spectrum(const Graph& A, int64_t node_budget = 25000000LL) {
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
        std::mt19937_64 rng(987654321ULL + A.n);
        for (int t = 0; t < 150000; ++t) {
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
                             bool& ok, int& best_margin, double& max_ratio) {
        if (vals.empty()) return;
        d_p = vals[0];
        for (size_t i = 1; i < vals.size(); ++i)
            max_ratio = std::max(max_ratio, static_cast<double>(vals[i]) / static_cast<double>(vals[i - 1]));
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
    double dummy_even_ratio = 1.0;
    analyze_parity(odds, rep.d_odd, rep.odd_iv_lo, rep.odd_iv_hi, rep.odd_ok, rep.odd_margin, rep.max_odd_dyadic_ratio);
    analyze_parity(evens, rep.d_even, rep.even_iv_lo, rep.even_iv_hi, rep.even_ok, rep.even_margin, dummy_even_ratio);
    return rep;
}

struct EGRobEdgeScan {
    int64_t min_avoid_c8 = -1;
    int64_t min_avoid_c16 = -1;
    int64_t min_avoid_total_8_16 = -1;
    int c32_missed_edges = 0;
    int c64_missed_edges = 0;
    int best_u = -1, best_v = -1;
};

EGRobEdgeScan scan_egrob_all_edges(const Graph& A, uint64_t seed) {
    Graph H = A;
    H.add_edge(0, 1);
    auto es = H.edges();
    EGRobEdgeScan out;
    out.min_avoid_total_8_16 = std::numeric_limits<int64_t>::max();
    for (size_t idx = 0; idx < es.size(); ++idx) {
        auto [u, v] = es[idx];
        Graph He = H;
        He.remove_edge(u, v);
        int64_t c8 = count_cycles_global(He, 8);
        int64_t c16 = count_cycles_global(He, 16);
        int64_t tot = c8 + c16;
        if (tot < out.min_avoid_total_8_16 ||
            (tot == out.min_avoid_total_8_16 && c8 < out.min_avoid_c8)) {
            out.min_avoid_total_8_16 = tot;
            out.min_avoid_c8 = c8;
            out.min_avoid_c16 = c16;
            out.best_u = u;
            out.best_v = v;
        }
        if (H.n >= 32) {
            if (sample_cycles_len(H, 32, 2000, seed + 10000 + idx, u, v) == 0) ++out.c32_missed_edges;
        }
        if (H.n >= 64) {
            if (sample_cycles_len(H, 64, 2500, seed + 50000 + idx, u, v) == 0) ++out.c64_missed_edges;
        }
    }
    return out;
}

struct SAResult {
    std::string family;
    int n = 0;
    int64_t best_c8 = 0;
    int64_t best_c16 = 0;
    int best_c32_flag = -1;
    int best_c64_hits = -1;
    bool bipartite = false;
    bool h_3ec = false;
    int d_min = -1;
    Graph best_graph;
    SpectrumReport spec;
    EGRobEdgeScan egrob;
};

SAResult run_sa_near2(const Graph& initG, const std::string& family,
                      const std::vector<int>& mod_id, bool preserve_mods,
                      bool push_distance, int steps, uint64_t seed) {
    std::mt19937_64 rng(seed);
    Graph G = initG;
    std::vector<std::pair<int, int>> swappable;
    for (auto [u, v] : G.edges()) {
        if (!preserve_mods || (mod_id[u] >= 0 && mod_id[u] == mod_id[v])) {
            swappable.emplace_back(u, v);
        }
    }

    int64_t c8 = count_cycles_global(G, 8);
    int64_t c16 = count_cycles_global(G, 16);
    int dmin = shortest_path_dist(G, 0, 1);
    auto calc_score = [&](int64_t x8, int64_t x16, int dm) -> double {
        double sc = 50.0 * static_cast<double>(x8) + static_cast<double>(x16);
        if (push_distance) sc -= 8.0 * static_cast<double>(dm);
        return sc;
    };

    double score = calc_score(c8, c16, dmin);
    Graph bestG = G;
    double best_score = score;
    int64_t best_cyc_sum = 50 * c8 + c16;

    std::uniform_real_distribution<double> u01(0.0, 1.0);

    for (int step = 0; step < steps; ++step) {
        if (!push_distance && c8 == 0 && c16 == 0) {
            Graph H = G;
            H.add_edge(0, 1);
            if (is_3_edge_connected(H)) { bestG = G; break; }
        }
        if (swappable.size() < 2) break;
        size_t i1 = rng() % swappable.size();
        size_t i2 = rng() % swappable.size();
        if (i1 == i2) continue;
        auto [a, b] = swappable[i1];
        auto [c, d] = swappable[i2];
        if (preserve_mods && mod_id[a] != mod_id[c]) continue;
        if (rng() & 1) std::swap(c, d);
        if (!can_switch_g5(G, a, b, c, d, true)) continue;

        int64_t old8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t old16 = count_cycles_touching4(G, 16, a, b, c, d);

        G.remove_edge(a, b); G.remove_edge(c, d);
        G.add_edge(a, c); G.add_edge(b, d);

        int64_t new8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t new16 = count_cycles_touching4(G, 16, a, b, c, d);
        int64_t nc8 = c8 - old8 + new8;
        int64_t nc16 = c16 - old16 + new16;
        int ndm = push_distance ? shortest_path_dist(G, 0, 1) : dmin;
        if (push_distance && ndm == -1) {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
            continue;
        }

        double nscore = calc_score(nc8, nc16, ndm);
        int cycle_len = std::max(1, steps / 4);
        double frac = static_cast<double>(step % cycle_len) / static_cast<double>(cycle_len);
        double temp = std::max(0.15, 12.0 * (1.0 - frac));

        if (nscore <= score || u01(rng) < std::exp(-(nscore - score) / temp)) {
            swappable[i1] = {std::min(a, c), std::max(a, c)};
            swappable[i2] = {std::min(b, d), std::max(b, d)};
            c8 = nc8; c16 = nc16; dmin = ndm; score = nscore;

            int64_t cyc_sum = 50 * c8 + c16;
            bool is_better = push_distance ? (nscore < best_score) : (cyc_sum < best_cyc_sum);
            if (is_better) {
                Graph H = G;
                H.add_edge(0, 1);
                if (is_connected(G) && is_3_edge_connected(H)) {
                    best_score = nscore;
                    best_cyc_sum = cyc_sum;
                    bestG = G;
                }
            }
        } else {
            G.remove_edge(a, c); G.remove_edge(b, d);
            G.add_edge(a, b); G.add_edge(c, d);
        }
    }

    SAResult res;
    res.family = family;
    res.n = bestG.n;
    res.best_graph = bestG;
    res.best_c8 = count_cycles_global(bestG, 8);
    res.best_c16 = count_cycles_global(bestG, 16);
    res.bipartite = is_bipartite(bestG);
    Graph H = bestG;
    H.add_edge(0, 1);
    res.h_3ec = is_3_edge_connected(H);
    res.d_min = shortest_path_dist(bestG, 0, 1);

    if (bestG.n >= 32) {
        if (bestG.n <= 48 && res.best_c8 == 0 && res.best_c16 == 0) {
            res.best_c32_flag = has_cycle_exact(bestG, 32) ? 1 : 0;
        } else {
            int h32 = sample_cycles_len(bestG, 32, 15000, seed + 32000);
            if (h32 > 0) res.best_c32_flag = 1;
            else if (bestG.n <= 48) res.best_c32_flag = has_cycle_exact(bestG, 32) ? 1 : 0;
            else res.best_c32_flag = 0;
        }
    }
    if (bestG.n >= 64) {
        res.best_c64_hits = sample_cycles_len(bestG, 64, 15000, seed + 64000);
    }
    return res;
}

void run_unit_selftest() {
    Graph P;
    build_gen_petersen_g5(5, 2, P);
    int64_t p_c8 = count_cycles_global(P, 8);
    if (p_c8 != 15) {
        std::cerr << "SELF-TEST FAILED: Petersen C8 expected 15, got " << p_c8 << "\n";
        std::exit(1);
    }
    std::mt19937_64 rng(42);
    Graph G;
    if (!build_random_g5_cubic(24, G, rng)) std::exit(1);
    int64_t g8 = count_cycles_global(G, 8), g16 = count_cycles_global(G, 16);
    auto es = G.edges();
    for (int t = 0; t < 20; ++t) {
        int i1 = rng() % es.size(), i2 = rng() % es.size();
        if (i1 == i2) continue;
        auto [a, b] = es[i1];
        auto [c, d] = es[i2];
        if (!can_switch_g5(G, a, b, c, d, false)) continue;
        int64_t o8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t o16 = count_cycles_touching4(G, 16, a, b, c, d);
        G.remove_edge(a, b); G.remove_edge(c, d);
        G.add_edge(a, c); G.add_edge(b, d);
        int64_t n8 = count_cycles_touching4(G, 8, a, b, c, d);
        int64_t n16 = count_cycles_touching4(G, 16, a, b, c, d);
        int64_t true8 = count_cycles_global(G, 8), true16 = count_cycles_global(G, 16);
        if (g8 - o8 + n8 != true8 || g16 - o16 + n16 != true16) {
            std::cerr << "SELF-TEST FAILED: Delta mismatch!\n";
            std::exit(1);
        }
        g8 = true8; g16 = true16;
        es[i1] = {std::min(a, c), std::max(a, c)};
        es[i2] = {std::min(b, d), std::max(b, d)};
    }
    std::cout << "[SELF-TEST PASS] Petersen C8=15 exact, n=24 C8/C16 delta exactness verified.\n" << std::flush;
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

int main(int argc, char** argv) {
    bool quick_mode = false;
    std::string out_file = "wave11_agent6_results.json";
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--quick") quick_mode = true;
        else if (arg == "--out" && i + 1 < argc) out_file = argv[++i];
    }

    auto t_start = std::chrono::steady_clock::now();
    std::cout << "=== Wave 11 Agent 6 — Target III Engineered NO Counterexample Hunter ===\n";
    std::cout << "OpenMP threads: " << omp_get_max_threads()
              << " | Mode: " << (quick_mode ? "QUICK" : "FULL") << "\n" << std::flush;

    run_unit_selftest();

    struct Job {
        std::string family;
        int kind;
        int p1, p2, steps;
        uint64_t seed;
    };

    std::vector<Job> jobs;
    int restarts = quick_mode ? 2 : 16;
    int base_steps = quick_mode ? 3000 : 60000;

    // 1. General g>=5 Near2 (Pathway B tau_e=1 & Pathway A sides)
    std::vector<int> general_ns = quick_mode
        ? std::vector<int>{18, 20, 24, 32}
        : std::vector<int>{18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 40, 44, 48};
    for (int n : general_ns) {
        int rcnt = (n <= 30) ? (quick_mode ? 2 : 24) : restarts;
        int st = (n <= 30) ? (base_steps * 3 / 2) : base_steps;
        for (int r = 0; r < rcnt; ++r) {
            jobs.push_back({"general_near2_n" + std::to_string(n), 0, n, 0, st, 10000ULL + n * 100 + r});
        }
    }

    // 2. Serial-2-Cut Chain (Twisted-Ladder-style g>=5 Near2 — targets SingleSideOddOctave!)
    std::vector<std::pair<int, int>> serial_cfgs = quick_mode
        ? std::vector<std::pair<int, int>>{{2, 10}, {3, 10}}
        : std::vector<std::pair<int, int>>{{2, 10}, {3, 10}, {2, 12}, {3, 12}, {2, 14}, {3, 14}, {4, 10}, {4, 12}};
    for (auto [K, m0] : serial_cfgs) {
        int rcnt = quick_mode ? 2 : 12;
        for (int r = 0; r < rcnt; ++r) {
            jobs.push_back({"serial2cut_K" + std::to_string(K) + "_m" + std::to_string(m0),
                            1, K, m0, base_steps, 20000ULL + K * 1000 + m0 * 10 + r});
        }
    }

    // 3. Modular 3-Cut Non-Expander Rings (Near2 with cut-edge deleted, n up to 120!)
    std::vector<std::pair<int, int>> mod3_cfgs = quick_mode
        ? std::vector<std::pair<int, int>>{{3, 14}, {3, 18}}
        : std::vector<std::pair<int, int>>{{3, 14}, {3, 16}, {3, 18}, {3, 20}, {4, 18}, {4, 22}, {5, 20}, {6, 20}};
    for (auto [K, m0] : mod3_cfgs) {
        int rcnt = quick_mode ? 1 : 8;
        int st = (K * m0 <= 60) ? base_steps : (base_steps / 2);
        for (int r = 0; r < rcnt; ++r) {
            jobs.push_back({"mod3cut_K" + std::to_string(K) + "_m" + std::to_string(m0),
                            2, K, m0, st, 30000ULL + K * 1000 + m0 * 10 + r});
        }
    }

    // 4. Generalized Petersen seeded Near2 (g>=5)
    std::vector<std::pair<int, int>> gp_cfgs = quick_mode
        ? std::vector<std::pair<int, int>>{{10, 3}, {12, 5}}
        : std::vector<std::pair<int, int>>{{9, 2}, {10, 3}, {11, 2}, {11, 3}, {12, 5}, {13, 2}, {13, 5},
                                           {14, 3}, {14, 5}, {15, 2}, {15, 4}, {16, 3}, {17, 5}, {18, 5}, {20, 7}};
    for (auto [m, r] : gp_cfgs) {
        int rcnt = quick_mode ? 1 : 6;
        for (int k = 0; k < rcnt; ++k) {
            jobs.push_back({"gp_" + std::to_string(m) + "_" + std::to_string(r),
                            3, m, r, base_steps, 40000ULL + m * 100 + r * 10 + k});
        }
    }

    // 5. High-Distance Push Near2 (maximizing d_min(0,1) while suppressing C8+C16 for Pathway A)
    std::vector<int> dist_ns = quick_mode
        ? std::vector<int>{20, 24}
        : std::vector<int>{18, 20, 22, 24, 26, 28, 30, 32};
    for (int n : dist_ns) {
        int rcnt = quick_mode ? 2 : 12;
        for (int r = 0; r < rcnt; ++r) {
            jobs.push_back({"highdist_near2_n" + std::to_string(n), 4, n, 0, base_steps, 50000ULL + n * 100 + r});
        }
    }

    std::cout << "Total parallel SA jobs queued: " << jobs.size() << "\n" << std::flush;
    std::vector<SAResult> results(jobs.size());
    std::atomic<int> done_cnt{0};

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < static_cast<int>(jobs.size()); ++idx) {
        const auto& jb = jobs[idx];
        std::mt19937_64 rng(jb.seed);
        Graph initG;
        std::vector<int> mod_id;
        std::vector<std::pair<int, int>> cut_edges;
        bool built = false, preserve_mods = false, push_dist = false;

        if (jb.kind == 0 || jb.kind == 4) {
            Graph C;
            if (build_random_g5_cubic(jb.p1, C, rng)) {
                auto es = C.edges();
                auto [u, v] = es[rng() % es.size()];
                initG = make_near2_from_cubic(C, u, v);
                built = true;
                push_dist = (jb.kind == 4);
            }
        } else if (jb.kind == 1) {
            built = build_serial2cut_chain_near2(jb.p1, jb.p2, initG, mod_id, rng);
            preserve_mods = ((jb.seed & 1) == 0);
        } else if (jb.kind == 2) {
            built = build_modular_3cut_ring(jb.p1, jb.p2, true, initG, mod_id, cut_edges, rng);
            preserve_mods = true;
        } else if (jb.kind == 3) {
            Graph C;
            if (build_gen_petersen_g5(jb.p1, jb.p2, C)) {
                auto es = C.edges();
                auto [u, v] = es[rng() % es.size()];
                initG = make_near2_from_cubic(C, u, v);
                built = true;
            }
        }

        if (built) {
            results[idx] = run_sa_near2(initG, jb.family, mod_id, preserve_mods, push_dist, jb.steps, jb.seed + 777777ULL);
        } else {
            results[idx].family = jb.family;
            results[idx].n = -1;
        }

        int dc = ++done_cnt;
        if (dc % std::max(1, static_cast<int>(jobs.size()) / 20) == 0 || dc == static_cast<int>(jobs.size())) {
            #pragma omp critical
            { std::cout << "  Progress: " << dc << "/" << jobs.size() << " jobs finished\n" << std::flush; }
        }
    }

    std::map<std::string, int> best_per_family;
    std::vector<int> power_free_indices;

    for (int i = 0; i < static_cast<int>(results.size()); ++i) {
        if (results[i].n <= 0) continue;
        bool pf = (results[i].best_c8 == 0 && results[i].best_c16 == 0 &&
                   (results[i].n < 32 || results[i].best_c32_flag == 0) &&
                   (results[i].n < 64 || results[i].best_c64_hits == 0));
        if (pf) power_free_indices.push_back(i);

        auto it = best_per_family.find(results[i].family);
        auto rank_key = [&](int k) {
            return std::make_tuple(results[k].best_c8, results[k].best_c16,
                                   results[k].best_c32_flag, -results[k].d_min);
        };
        if (it == best_per_family.end() || rank_key(i) < rank_key(it->second)) {
            best_per_family[results[i].family] = i;
        }
    }

    std::cout << "\n=== Computing (u,v)-Path Spectra & Full EGRob Edge Scans ===\n" << std::flush;
    std::set<int> spec_targets(power_free_indices.begin(), power_free_indices.end());
    for (auto& [fam, idx] : best_per_family) spec_targets.insert(idx);
    std::vector<int> spec_vec(spec_targets.begin(), spec_targets.end());

    #pragma omp parallel for schedule(dynamic)
    for (int k = 0; k < static_cast<int>(spec_vec.size()); ++k) {
        int idx = spec_vec[k];
        int64_t budget = (results[idx].n <= 30) ? 40000000LL : 8000000LL;
        results[idx].spec = compute_spectrum(results[idx].best_graph, budget);
        results[idx].egrob = scan_egrob_all_edges(results[idx].best_graph, 900000ULL + idx * 131);
    }

    std::vector<std::tuple<int, int, std::string>> desync_pairs;
    int pf_odd_violations = 0, pf_even_violations = 0;
    double pf_max_dyadic_gap = 1.0;

    for (int idx : power_free_indices) {
        const auto& sp = results[idx].spec;
        if (!sp.odd_ok) ++pf_odd_violations;
        if (!sp.even_ok) ++pf_even_violations;
        pf_max_dyadic_gap = std::max(pf_max_dyadic_gap, sp.max_dyadic_ratio);
    }

    for (size_t i = 0; i < power_free_indices.size(); ++i) {
        for (size_t j = i; j < power_free_indices.size(); ++j) {
            const auto& A = results[power_free_indices[i]];
            const auto& B = results[power_free_indices[j]];
            bool hit_pow2 = false;
            for (int pa : A.spec.lengths) {
                for (int pb : B.spec.lengths) {
                    if (is_pow2_ge4(pa + pb + 2)) { hit_pow2 = true; break; }
                }
                if (hit_pow2) break;
            }
            if (!hit_pow2 && !A.spec.lengths.empty() && !B.spec.lengths.empty()) {
                desync_pairs.emplace_back(power_free_indices[i], power_free_indices[j],
                                          A.family + " + " + B.family);
            }
        }
    }

    auto t_end = std::chrono::steady_clock::now();
    double wall_s = std::chrono::duration<double>(t_end - t_start).count();

    std::cout << "\n=== SUMMARY BY FAMILY (Best Near-Miss / Power-Free Witness) ===\n";
    for (auto& [fam, idx] : best_per_family) {
        const auto& r = results[idx];
        std::cout << "  " << std::left << std::setw(24) << fam
                  << " n=" << std::setw(3) << r.n
                  << " bip=" << r.bipartite
                  << " 3ec=" << r.h_3ec
                  << " C8=" << std::setw(3) << r.best_c8
                  << " C16=" << std::setw(5) << r.best_c16
                  << " C32=" << std::setw(2) << r.best_c32_flag
                  << " dmin=" << std::setw(2) << r.d_min
                  << " odd_ok=" << r.spec.odd_ok
                  << " odd_m=" << std::setw(4) << r.spec.odd_margin
                  << " gap=" << std::fixed << std::setprecision(3) << r.spec.max_dyadic_ratio
                  << " eg_min=" << r.egrob.min_avoid_c8 << "+" << r.egrob.min_avoid_c16
                  << " m32=" << r.egrob.c32_missed_edges
                  << (r.spec.exact ? " [EXACT]" : " [SAMP]") << "\n";
    }
    std::cout << "\nPower-free g>=5 Near2 sides found (tau_e=1 EGRob candidates): " << power_free_indices.size() << "\n";
    std::cout << "Power-free SingleSideOddOctave violations: " << pf_odd_violations << "\n";
    std::cout << "Power-free SingleSideEvenOctave violations: " << pf_even_violations << "\n";
    std::cout << "Desynchronized 2-cut pairs (Pathway A counterexamples): " << desync_pairs.size() << "\n";
    std::cout << "Wall time: " << std::fixed << std::setprecision(2) << wall_s << "s\n" << std::flush;

    std::ofstream ofs(out_file);
    ofs << "{\n";
    ofs << "  \"agent\": \"wave11_agent6\",\n";
    ofs << "  \"mode\": \"" << (quick_mode ? "quick" : "full") << "\",\n";
    ofs << "  \"wall_seconds\": " << std::fixed << std::setprecision(2) << wall_s << ",\n";
    ofs << "  \"total_sa_jobs\": " << jobs.size() << ",\n";
    ofs << "  \"power_free_near2_count\": " << power_free_indices.size() << ",\n";
    ofs << "  \"power_free_odd_octave_violations\": " << pf_odd_violations << ",\n";
    ofs << "  \"power_free_even_octave_violations\": " << pf_even_violations << ",\n";
    ofs << "  \"power_free_max_dyadic_ratio\": " << std::setprecision(4) << pf_max_dyadic_gap << ",\n";
    ofs << "  \"desync_pairs_count\": " << desync_pairs.size() << ",\n";
    ofs << "  \"desync_pairs\": [\n";
    for (size_t i = 0; i < desync_pairs.size(); ++i) {
        auto [ia, ib, desc] = desync_pairs[i];
        ofs << "    {\"idx_a\": " << ia << ", \"idx_b\": " << ib << ", \"desc\": \"" << desc << "\"}"
            << (i + 1 < desync_pairs.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n";
    ofs << "  \"power_free_witnesses\": [\n";
    for (size_t i = 0; i < std::min<size_t>(power_free_indices.size(), 50); ++i) {
        const auto& r = results[power_free_indices[i]];
        ofs << "    {\n";
        ofs << "      \"family\": \"" << r.family << "\", \"n\": " << r.n
            << ", \"bipartite\": " << (r.bipartite ? "true" : "false")
            << ", \"h_3ec\": " << (r.h_3ec ? "true" : "false")
            << ", \"c8\": " << r.best_c8 << ", \"c16\": " << r.best_c16
            << ", \"c32_flag\": " << r.best_c32_flag << ", \"c64_hits\": " << r.best_c64_hits
            << ", \"d_min\": " << r.d_min << ", \"spec_exact\": " << (r.spec.exact ? "true" : "false")
            << ", \"odd_ok\": " << (r.spec.odd_ok ? "true" : "false")
            << ", \"even_ok\": " << (r.spec.even_ok ? "true" : "false")
            << ", \"odd_margin\": " << r.spec.odd_margin
            << ", \"even_margin\": " << r.spec.even_margin
            << ", \"max_dyadic_ratio\": " << std::setprecision(4) << r.spec.max_dyadic_ratio << ",\n";
        ofs << "      \"spectrum\": " << vec_to_json(r.spec.lengths) << ",\n";
        ofs << "      \"edges\": " << edges_to_json(r.best_graph) << "\n";
        ofs << "    }" << (i + 1 < std::min<size_t>(power_free_indices.size(), 50) ? "," : "") << "\n";
    }
    ofs << "  ],\n";
    ofs << "  \"best_per_family\": [\n";
    size_t fcnt = 0;
    for (auto& [fam, idx] : best_per_family) {
        const auto& r = results[idx];
        ofs << "    {\n";
        ofs << "      \"family\": \"" << r.family << "\", \"n\": " << r.n
            << ", \"bipartite\": " << (r.bipartite ? "true" : "false")
            << ", \"h_3ec\": " << (r.h_3ec ? "true" : "false")
            << ", \"c8\": " << r.best_c8 << ", \"c16\": " << r.best_c16
            << ", \"c32_flag\": " << r.best_c32_flag << ", \"c64_hits\": " << r.best_c64_hits
            << ", \"d_min\": " << r.d_min << ", \"spec_exact\": " << (r.spec.exact ? "true" : "false")
            << ", \"d_odd\": " << r.spec.d_odd << ", \"d_even\": " << r.spec.d_even
            << ", \"odd_iv\": [" << r.spec.odd_iv_lo << "," << r.spec.odd_iv_hi << "]"
            << ", \"even_iv\": [" << r.spec.even_iv_lo << "," << r.spec.even_iv_hi << "]"
            << ", \"odd_ok\": " << (r.spec.odd_ok ? "true" : "false")
            << ", \"even_ok\": " << (r.spec.even_ok ? "true" : "false")
            << ", \"odd_margin\": " << r.spec.odd_margin
            << ", \"even_margin\": " << r.spec.even_margin
            << ", \"max_dyadic_ratio\": " << std::setprecision(4) << r.spec.max_dyadic_ratio
            << ", \"egrob_min_avoid_c8\": " << r.egrob.min_avoid_c8
            << ", \"egrob_min_avoid_c16\": " << r.egrob.min_avoid_c16
            << ", \"egrob_c32_missed_edges\": " << r.egrob.c32_missed_edges
            << ", \"egrob_c64_missed_edges\": " << r.egrob.c64_missed_edges << ",\n";
        ofs << "      \"spectrum\": " << vec_to_json(r.spec.lengths) << ",\n";
        ofs << "      \"edges\": " << edges_to_json(r.best_graph) << "\n";
        ofs << "    }" << (++fcnt < best_per_family.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n";
    ofs << "}\n";
    ofs.close();
    std::cout << "Wrote " << out_file << "\n";
    return 0;
}
