// Wave 11 Agent 6 — Engine 2: High-Diameter g>=5 Serial-2-Cut Octave Breaker + g>=7 Near2 EGRob Hunter
// Compile: g++ -O3 -march=native -std=c++20 -fopenmp -Wall -Wextra wave11_agent6_octave_breaker.cpp -o wave11_agent6_octave_breaker

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <omp.h>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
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
    return 64 + __builtin_ctzll(static_cast<u64>(x >> 64));
}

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
        adj[u] |= bit128(v); adj[v] |= bit128(u);
        nbr[u][deg[u]++] = v; nbr[v][deg[v]++] = u;
    }
    void remove_edge(int u, int v) {
        if (!has_bit(adj[u], v)) return;
        adj[u] &= ~bit128(v); adj[v] &= ~bit128(u);
        for (int i = 0; i < deg[u]; ++i) if (nbr[u][i] == v) { nbr[u][i] = nbr[u][--deg[u]]; break; }
        for (int i = 0; i < deg[v]; ++i) if (nbr[v][i] == u) { nbr[v][i] = nbr[v][--deg[v]]; break; }
    }
    std::vector<std::pair<int, int>> edges() const {
        std::vector<std::pair<int, int>> res;
        res.reserve(3 * n / 2);
        for (int u = 0; u < n; ++u) {
            u128 m = adj[u] >> (u + 1);
            int off = u + 1;
            while (m) { int b = ctz128(m); res.emplace_back(u, off + b); m &= m - 1; }
        }
        return res;
    }
};

int shortest_path_dist(const Graph& G, int s, int t) {
    std::array<int, MAXN> dist; dist.fill(-1);
    std::array<int, MAXN> q; int head = 0, tail = 0;
    dist[s] = 0; q[tail++] = s;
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

int girth_of(const Graph& G) {
    int best = 999;
    std::array<int, MAXN> dist, par, q;
    for (int s = 0; s < G.n; ++s) {
        dist.fill(-1); par.fill(-1);
        int head = 0, tail = 0;
        dist[s] = 0; q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) break;
            for (int i = 0; i < G.deg[u]; ++i) {
                int w = G.nbr[u][i];
                if (dist[w] == -1) { dist[w] = dist[u] + 1; par[w] = u; q[tail++] = w; }
                else if (par[u] != w) { best = std::min(best, dist[u] + dist[w] + 1); }
            }
        }
    }
    return best;
}

bool is_connected(const Graph& G) {
    std::array<uint8_t, MAXN> vis{};
    std::array<int, MAXN> q; int head = 0, tail = 0;
    vis[0] = 1; q[tail++] = 0;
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
    std::array<int8_t, MAXN> col; col.fill(-1);
    std::array<int, MAXN> q;
    for (int s = 0; s < G.n; ++s) {
        if (col[s] != -1) continue;
        col[s] = 0; int head = 0, tail = 0; q[tail++] = s;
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

bool has_bridge_or_disconnected(const Graph& G, int fu = -1, int fv = -1) {
    std::array<int, MAXN> disc{}, low{};
    int timer = 0; bool found = false;
    auto dfs = [&](auto&& self, int u, int p) -> void {
        disc[u] = low[u] = ++timer;
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i];
            if ((u == fu && w == fv) || (u == fv && w == fu) || w == p) continue;
            if (disc[w]) low[u] = std::min(low[u], disc[w]);
            else {
                self(self, w, u);
                low[u] = std::min(low[u], low[w]);
                if (low[w] > disc[u]) { found = true; return; }
            }
            if (found) return;
        }
    };
    dfs(dfs, 0, -1);
    return found || (timer != G.n);
}

bool is_3_edge_connected(const Graph& G) {
    if (has_bridge_or_disconnected(G)) return false;
    for (auto [u, v] : G.edges()) if (has_bridge_or_disconnected(G, u, v)) return false;
    return true;
}

int64_t count_cycles_from_root(const Graph& G, int s, int L, u128 forb_mask) {
    const int half = L / 2;
    std::array<std::vector<u128>, MAXN> by_end;
    int64_t total = 0;
    struct Frame { int u; int d; u128 mask; };
    std::vector<Frame> st; st.reserve(512);
    st.push_back({s, 0, bit128(s)});
    while (!st.empty()) {
        auto [u, d, mask] = st.back(); st.pop_back();
        if (d == half) {
            u128 req = bit128(s) | bit128(u);
            auto& vec = by_end[u];
            for (u128 pm : vec) if ((mask & pm) == req) ++total;
            vec.push_back(mask);
            continue;
        }
        for (int i = 0; i < G.deg[u]; ++i) {
            int w = G.nbr[u][i]; u128 bw = bit128(w);
            if (!(forb_mask & bw) && !(mask & bw)) st.push_back({w, d + 1, mask | bw});
        }
    }
    return total;
}

int64_t count_cycles_global(const Graph& G, int L) {
    if (L > G.n) return 0;
    int64_t total = 0; u128 forb = 0;
    for (int s = 0; s <= G.n - L; ++s) { total += count_cycles_from_root(G, s, L, forb); forb |= bit128(s); }
    return total;
}

int64_t count_cycles_touching4(const Graph& G, int L, int r0, int r1, int r2, int r3) {
    if (L > G.n) return 0;
    int roots[4] = {r0, r1, r2, r3};
    int64_t total = 0; u128 forb = 0;
    for (int i = 0; i < 4; ++i) { total += count_cycles_from_root(G, roots[i], L, forb); forb |= bit128(roots[i]); }
    return total;
}

bool has_cycle_exact(const Graph& G, int L) {
    if (L > G.n) return false;
    const int half = L / 2; u128 forb = 0;
    for (int s = 0; s <= G.n - L; ++s) {
        std::array<std::vector<u128>, MAXN> by_end;
        struct Frame { int u; int d; u128 mask; };
        std::vector<Frame> st; st.reserve(1024);
        st.push_back({s, 0, bit128(s)});
        while (!st.empty()) {
            auto [u, d, mask] = st.back(); st.pop_back();
            if (d == half) {
                u128 req = bit128(s) | bit128(u);
                auto& vec = by_end[u];
                for (u128 pm : vec) if ((mask & pm) == req) return true;
                vec.push_back(mask);
                continue;
            }
            for (int i = 0; i < G.deg[u]; ++i) {
                int w = G.nbr[u][i]; u128 bw = bit128(w);
                if (!(forb & bw) && !(mask & bw)) st.push_back({w, d + 1, mask | bw});
            }
        }
        forb |= bit128(s);
    }
    return false;
}

bool build_random_cubic_girth(int n, int min_g, Graph& G, std::mt19937_64& rng) {
    int max_att = (min_g >= 7) ? 3000 : 400;
    for (int att = 0; att < max_att; ++att) {
        std::vector<int> stubs; stubs.reserve(3 * n);
        for (int v = 0; v < n; ++v) { stubs.push_back(v); stubs.push_back(v); stubs.push_back(v); }
        std::shuffle(stubs.begin(), stubs.end(), rng);
        G.clear(n);
        bool ok = true;
        while (!stubs.empty()) {
            int u = stubs.back(); stubs.pop_back();
            u128 bad = bit128(u), frontier = bit128(u);
            for (int r = 0; r < min_g - 2; ++r) {
                u128 next_f = 0, tmp = frontier;
                while (tmp) { int x = ctz128(tmp); tmp &= tmp - 1; next_f |= G.adj[x]; }
                next_f &= ~bad; bad |= next_f; frontier = next_f;
            }
            int sel = -1;
            for (int idx = static_cast<int>(stubs.size()) - 1; idx >= 0; --idx) {
                if (!has_bit(bad, stubs[idx])) { sel = idx; break; }
            }
            if (sel == -1) { ok = false; break; }
            int v = stubs[sel]; stubs[sel] = stubs.back(); stubs.pop_back();
            G.add_edge(u, v);
        }
        if (ok && is_connected(G) && is_3_edge_connected(G) && girth_of(G) >= min_g) return true;
    }
    return false;
}

bool can_switch_girth(Graph& G, int a, int b, int c, int d, int min_g) {
    if (a == c || a == d || b == c || b == d) return false;
    if (has_bit(G.adj[a], c) || has_bit(G.adj[b], d)) return false;
    if ((a == 0 && c == 1) || (a == 1 && c == 0) || (b == 0 && d == 1) || (b == 1 && d == 0)) return false;
    G.remove_edge(a, b); G.remove_edge(c, d); G.add_edge(0, 1);
    auto bfs_lim = [&](int s, int t, int lim) -> int {
        std::array<int, MAXN> dist; dist.fill(-1);
        std::array<int, MAXN> q; int head = 0, tail = 0;
        dist[s] = 0; q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (u == t) return dist[u];
            if (dist[u] >= lim) continue;
            for (int i = 0; i < G.deg[u]; ++i) {
                int w = G.nbr[u][i];
                if (dist[w] == -1) { dist[w] = dist[u] + 1; q[tail++] = w; }
            }
        }
        return 999;
    };
    bool ok = (bfs_lim(a, c, min_g - 2) >= min_g - 1) && (bfs_lim(b, d, min_g - 2) >= min_g - 1);
    if (ok && bfs_lim(a, d, min_g - 3) + bfs_lim(b, c, min_g - 3) + 2 < min_g) ok = false;
    if (ok && bfs_lim(a, b, min_g - 3) + bfs_lim(c, d, min_g - 3) + 2 < min_g) ok = false;
    G.remove_edge(0, 1); G.add_edge(a, b); G.add_edge(c, d);
    return ok;
}

bool build_highdiam_serial2cut(int K, int m0, int min_blk_dist, Graph& G, std::vector<int>& mod_id, std::mt19937_64& rng) {
    int n = K * m0;
    if (n + 2 > MAXN) return false;
    for (int attempt = 0; attempt < 300; ++attempt) {
        G.clear(n); mod_id.assign(n, 0);
        std::vector<std::pair<int, int>> lports(K), rports(K);
        bool ok = true;
        for (int k = 0; k < K; ++k) {
            Graph M;
            if (!build_random_cubic_girth(m0, 5, M, rng)) { ok = false; break; }
            int off = k * m0;
            for (int i = 0; i < m0; ++i) mod_id[off + i] = k;
            auto es = M.edges();
            std::shuffle(es.begin(), es.end(), rng);
            int best_d = -1, bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1;
            for (size_t i = 0; i < es.size(); ++i) {
                for (size_t j = i + 1; j < es.size(); ++j) {
                    auto [u1, v1] = es[i]; auto [u2, v2] = es[j];
                    if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) continue;
                    Graph M2 = M; M2.remove_edge(u1, v1); M2.remove_edge(u2, v2);
                    if (!is_connected(M2)) continue;
                    int d = std::min({shortest_path_dist(M2, u1, u2), shortest_path_dist(M2, u1, v2),
                                      shortest_path_dist(M2, v1, u2), shortest_path_dist(M2, v1, v2)});
                    if (d > best_d) { best_d = d; bu1 = u1; bv1 = v1; bu2 = u2; bv2 = v2; }
                }
            }
            if (best_d < min_blk_dist) { ok = false; break; }
            M.remove_edge(bu1, bv1); M.remove_edge(bu2, bv2);
            for (auto [a, b] : M.edges()) G.add_edge(off + a, off + b);
            lports[k] = {off + bu1, off + bv1};
            rports[k] = {off + bu2, off + bv2};
        }
        if (!ok) continue;
        for (int k = 0; k + 1 < K; ++k) {
            G.add_edge(rports[k].first, lports[k + 1].first);
            G.add_edge(rports[k].second, lports[k + 1].second);
        }
        G.n = n + 2; mod_id.push_back(-1); mod_id.push_back(-1);
        int u_port = n, v_port = n + 1;
        G.add_edge(u_port, lports[0].first); G.add_edge(u_port, lports[0].second);
        G.add_edge(v_port, rports[K - 1].first); G.add_edge(v_port, rports[K - 1].second);

        std::vector<int> perm(G.n); std::iota(perm.begin(), perm.end(), 0);
        std::swap(perm[0], perm[u_port]); std::swap(perm[1], perm[v_port]);
        std::vector<int> inv(G.n); for (int i = 0; i < G.n; ++i) inv[perm[i]] = i;

        Graph G2; G2.clear(G.n);
        for (auto [a, b] : G.edges()) G2.add_edge(inv[a], inv[b]);
        std::vector<int> mod2(G.n); for (int i = 0; i < G.n; ++i) mod2[inv[i]] = mod_id[i];

        Graph H = G2; H.add_edge(0, 1);
        if (girth_of(H) >= 5 && is_3_edge_connected(H)) { G = G2; mod_id = mod2; return true; }
    }
    return false;
}

struct SpectrumReport {
    bool exact = false;
    int d_min = -1, d_odd = -1, d_even = -1;
    int odd_iv_lo = -1, odd_iv_hi = -1;
    bool odd_ok = false, even_ok = false;
    int odd_margin = -999999, even_margin = -999999;
    double max_dyadic_ratio = 1.0;
    std::vector<int> lengths;
};

SpectrumReport compute_spectrum(const Graph& A, int64_t node_budget = 25000000LL) {
    SpectrumReport rep;
    rep.d_min = shortest_path_dist(A, 0, 1);
    std::array<uint8_t, MAXN> has_len{};
    int64_t visited = 0; bool exhausted = true;
    auto dfs = [&](auto&& self, int u, int len, u128 mask) -> void {
        if (++visited > node_budget) { exhausted = false; return; }
        for (int i = 0; i < A.deg[u]; ++i) {
            int w = A.nbr[u][i];
            if (w == 1) has_len[len + 1] = 1;
            else if (!has_bit(mask, w)) { self(self, w, len + 1, mask | bit128(w)); if (!exhausted) return; }
        }
    };
    dfs(dfs, 0, 0, bit128(0));
    rep.exact = exhausted;
    if (!exhausted) {
        std::mt19937_64 rng(777123ULL + A.n);
        for (int t = 0; t < 150000; ++t) {
            int curr = 0, len = 0; u128 mask = bit128(0);
            while (true) {
                if (has_bit(A.adj[curr], 1) && len > 0) has_len[len + 1] = 1;
                int cands[4], nc = 0;
                for (int i = 0; i < A.deg[curr]; ++i) {
                    int w = A.nbr[curr][i];
                    if (w != 1 && !has_bit(mask, w)) cands[nc++] = w;
                }
                if (nc == 0) break;
                int nxt = cands[rng() % nc]; mask |= bit128(nxt); curr = nxt; ++len;
            }
        }
    }
    std::vector<int> evens, odds;
    for (int L = 1; L < A.n; ++L) if (has_len[L]) {
        rep.lengths.push_back(L);
        if (L % 2 == 0) evens.push_back(L); else odds.push_back(L);
    }
    for (size_t i = 1; i < rep.lengths.size(); ++i)
        rep.max_dyadic_ratio = std::max(rep.max_dyadic_ratio, (double)rep.lengths[i] / rep.lengths[i - 1]);
    auto check_p = [](const std::vector<int>& v, int& dp, int& blo, int& bhi, bool& ok, int& bm) {
        if (v.empty()) return;
        dp = v[0]; int clo = v[0], chi = v[0]; blo = clo; bhi = chi; bm = chi - (2 * clo + dp - 2);
        for (size_t i = 1; i < v.size(); ++i) {
            if (v[i] == chi + 2) chi = v[i]; else clo = chi = v[i];
            int m = chi - (2 * clo + dp - 2);
            if (m > bm) { bm = m; blo = clo; bhi = chi; }
        }
        ok = (bm >= 0);
    };
    int elo = -1, ehi = -1;
    check_p(odds, rep.d_odd, rep.odd_iv_lo, rep.odd_iv_hi, rep.odd_ok, rep.odd_margin);
    check_p(evens, rep.d_even, elo, ehi, rep.even_ok, rep.even_margin);
    return rep;
}

int main(int argc, char** argv) {
    bool quick = false;
    for (int i = 1; i < argc; ++i) if (std::string(argv[i]) == "--quick") quick = true;

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== Wave 11 Agent 6 — Engine 2 (High-Diam Serial-2-Cut Octave Breaker + g>=7 Near2) ===\n" << std::flush;

    struct Res {
        std::string tag;
        int n = 0, g = 0;
        int64_t c8 = 0, c16 = 0;
        int c32 = -1;
        bool bip = false, h3ec = false;
        int dmin = -1;
        SpectrumReport spec;
        Graph G;
    };
    struct Task { std::string tag; int mode, p1, p2, p3, steps; uint64_t seed; };

    std::vector<Task> tasks;
    int steps_hd = quick ? 2000 : 40000;
    int steps_g7 = quick ? 3000 : 60000;

    std::vector<std::tuple<int, int, int>> hd_cfgs = quick
        ? std::vector<std::tuple<int, int, int>>{{2, 10, 2}, {3, 10, 2}, {3, 14, 3}}
        : std::vector<std::tuple<int, int, int>>{{2, 10, 2}, {3, 10, 2}, {4, 10, 2}, {5, 10, 2},
                                                 {2, 12, 2}, {3, 12, 2}, {4, 12, 2},
                                                 {2, 14, 3}, {3, 14, 3}, {4, 14, 3},
                                                 {2, 16, 3}, {3, 16, 3}};
    for (auto [K, m0, db] : hd_cfgs) {
        int rcnt = quick ? 1 : 8;
        for (int r = 0; r < rcnt; ++r) {
            tasks.push_back({"hd_serial_K" + std::to_string(K) + "_m" + std::to_string(m0) + "_d" + std::to_string(db),
                             0, K, m0, db, steps_hd, 60000ULL + K * 1000 + m0 * 20 + r});
        }
    }

    std::vector<int> g7_ns = quick
        ? std::vector<int>{24, 28}
        : std::vector<int>{24, 26, 28, 30, 32, 34, 36, 40};
    for (int n : g7_ns) {
        int rcnt = quick ? 2 : 16;
        for (int r = 0; r < rcnt; ++r) {
            tasks.push_back({"g7_near2_n" + std::to_string(n), 1, n, 7, 0, steps_g7, 70000ULL + n * 100 + r});
        }
    }

    std::vector<Res> out(tasks.size());
    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < static_cast<int>(tasks.size()); ++idx) {
        const auto& tk = tasks[idx];
        std::mt19937_64 rng(tk.seed);
        Graph G; std::vector<int> mod_id;
        bool built = false; int min_g = 5; bool preserve_mods = false;

        if (tk.mode == 0) {
            built = build_highdiam_serial2cut(tk.p1, tk.p2, tk.p3, G, mod_id, rng);
            preserve_mods = true;
        } else {
            min_g = tk.p2; Graph C;
            if (build_random_cubic_girth(tk.p1, min_g, C, rng)) {
                auto es = C.edges(); auto [du, dv] = es[rng() % es.size()];
                std::vector<int> perm(C.n); std::iota(perm.begin(), perm.end(), 0);
                std::swap(perm[0], perm[du]); int dv_pos = (dv == 0) ? du : dv; std::swap(perm[1], perm[dv_pos]);
                std::vector<int> inv(C.n); for (int i = 0; i < C.n; ++i) inv[perm[i]] = i;
                G.clear(C.n);
                for (auto [a, b] : C.edges()) if (!((a == du && b == dv) || (a == dv && b == du))) G.add_edge(inv[a], inv[b]);
                built = true;
            }
        }
        if (!built) { out[idx].tag = tk.tag; out[idx].n = -1; continue; }

        std::vector<std::pair<int, int>> swappable;
        for (auto [u, v] : G.edges()) if (!preserve_mods || (mod_id[u] >= 0 && mod_id[u] == mod_id[v])) swappable.emplace_back(u, v);

        int64_t c8 = count_cycles_global(G, 8), c16 = count_cycles_global(G, 16);
        int64_t score = 50 * c8 + c16; Graph bestG = G; int64_t best_sc = score;
        std::uniform_real_distribution<double> u01(0.0, 1.0);

        for (int step = 0; step < tk.steps; ++step) {
            if (c8 == 0 && c16 == 0) {
                Graph H = G; H.add_edge(0, 1);
                if (is_3_edge_connected(H)) { bestG = G; best_sc = 0; break; }
            }
            if (swappable.size() < 2) break;
            size_t i1 = rng() % swappable.size(), i2 = rng() % swappable.size();
            if (i1 == i2) continue;
            auto [a, b] = swappable[i1]; auto [c, d] = swappable[i2];
            if (preserve_mods && mod_id[a] != mod_id[c]) continue;
            if (rng() & 1) std::swap(c, d);
            if (!can_switch_girth(G, a, b, c, d, min_g)) continue;

            int64_t o8 = count_cycles_touching4(G, 8, a, b, c, d), o16 = count_cycles_touching4(G, 16, a, b, c, d);
            G.remove_edge(a, b); G.remove_edge(c, d); G.add_edge(a, c); G.add_edge(b, d);
            int64_t n8 = count_cycles_touching4(G, 8, a, b, c, d), n16 = count_cycles_touching4(G, 16, a, b, c, d);
            int64_t nc8 = c8 - o8 + n8, nc16 = c16 - o16 + n16, nsc = 50 * nc8 + nc16;

            int clen = std::max(1, tk.steps / 4);
            double temp = std::max(0.15, 10.0 * (1.0 - (double)(step % clen) / clen));
            if (nsc <= score || u01(rng) < std::exp(-(double)(nsc - score) / temp)) {
                swappable[i1] = {std::min(a, c), std::max(a, c)};
                swappable[i2] = {std::min(b, d), std::max(b, d)};
                c8 = nc8; c16 = nc16; score = nsc;
                if (score < best_sc) {
                    Graph H = G; H.add_edge(0, 1);
                    if (is_connected(G) && is_3_edge_connected(H)) { best_sc = score; bestG = G; }
                }
            } else {
                G.remove_edge(a, c); G.remove_edge(b, d); G.add_edge(a, b); G.add_edge(c, d);
            }
        }

        Res r; r.tag = tk.tag; r.n = bestG.n; r.G = bestG;
        r.c8 = count_cycles_global(bestG, 8); r.c16 = count_cycles_global(bestG, 16);
        r.bip = is_bipartite(bestG);
        Graph H = bestG; H.add_edge(0, 1);
        r.g = girth_of(H); r.h3ec = is_3_edge_connected(H);
        r.dmin = shortest_path_dist(bestG, 0, 1);
        if (bestG.n >= 32 && bestG.n <= 44 && r.c8 == 0 && r.c16 == 0) r.c32 = has_cycle_exact(bestG, 32) ? 1 : 0;
        out[idx] = r;
    }

    std::map<std::string, int> best_tag;
    int pf_cnt = 0;
    for (int i = 0; i < static_cast<int>(out.size()); ++i) {
        if (out[i].n <= 0) continue;
        if (out[i].c8 == 0 && out[i].c16 == 0 && (out[i].n < 32 || out[i].c32 == 0)) ++pf_cnt;
        auto it = best_tag.find(out[i].tag);
        auto key = [&](int k) { return std::make_tuple(out[k].c8, out[k].c16, -out[k].dmin); };
        if (it == best_tag.end() || key(i) < key(it->second)) best_tag[out[i].tag] = i;
    }

    for (auto& [tag, idx] : best_tag) {
        out[idx].spec = compute_spectrum(out[idx].G, (out[idx].n <= 32) ? 35000000LL : 6000000LL);
        const auto& r = out[idx];
        int bound = 3 * r.dmin - 2;
        std::cout << "  " << std::left << std::setw(24) << tag
                  << " n=" << std::setw(3) << r.n << " g=" << r.g << " bip=" << r.bip << " 3ec=" << r.h3ec
                  << " C8=" << std::setw(3) << r.c8 << " C16=" << std::setw(5) << r.c16
                  << " dmin=" << std::setw(2) << r.dmin << " (3d-2=" << bound << " vs n-1=" << (r.n - 1) << ")"
                  << " d_odd=" << std::setw(2) << r.spec.d_odd
                  << " odd_ok=" << r.spec.odd_ok << " odd_m=" << std::setw(4) << r.spec.odd_margin
                  << " gap=" << std::fixed << std::setprecision(3) << r.spec.max_dyadic_ratio
                  << (r.spec.exact ? " [EXACT]" : " [SAMP]") << "\n";
    }
    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Power-free Near2 witnesses in Engine 2: " << pf_cnt << "\n";
    std::cout << "Engine 2 finished in " << std::fixed << std::setprecision(2) << wall << "s\n";
    return 0;
}
