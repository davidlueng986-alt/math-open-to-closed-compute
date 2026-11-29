#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

// ============================================================================
// Wave 13 Agent 6 — Probe 2 (Move 7A: Stress-Testing Agent 1 & Agent 5 Open Corners)
//   Corner 1: Hamiltonian / heavily-interlacing-chord Near2 graphs (g >= 5, C_8 = 0)
//             minimizing non-overlapping MultiSlotChain bridges & testing whether
//             1-chord / K_4-subdivision / K_{3,3} vine rerouting ALWAYS hits 2^k.
//   Corner 2: Clustered g >= 7, C_8 = 0 subgraphs (|S| <= 84, h(S) <= 1/20)
//             maximizing N_7 while minimizing internal N_16 (testing Agent 5's theorem).
// All invariants computed in 100% EXACT integer / rational arithmetic (zero floats).
// ============================================================================

static constexpr int MAXN = 96;

struct BitSet {
    uint64_t w0 = 0, w1 = 0;
    inline void set(int i) { if (i < 64) w0 |= (1ULL << i); else w1 |= (1ULL << (i - 64)); }
    inline void reset(int i) { if (i < 64) w0 &= ~(1ULL << i); else w1 &= ~(1ULL << (i - 64)); }
    inline bool test(int i) const { return (i < 64) ? ((w0 >> i) & 1ULL) : ((w1 >> (i - 64)) & 1ULL); }
    inline bool empty() const { return (w0 | w1) == 0; }
    inline BitSet operator&(const BitSet& o) const { return {w0 & o.w0, w1 & o.w1}; }
    inline BitSet operator~() const { return {~w0, ~w1}; }
};

struct Graph {
    int n = 0;
    std::vector<std::vector<int>> adj;
    std::vector<BitSet> bmask;
    void init(int N) { n = N; adj.assign(n, {}); bmask.assign(n, {}); }
    void add_edge(int u, int v) { adj[u].push_back(v); adj[v].push_back(u); bmask[u].set(v); bmask[v].set(u); }
    void remove_edge(int u, int v) {
        auto& au = adj[u]; au.erase(std::find(au.begin(), au.end(), v));
        auto& av = adj[v]; av.erase(std::find(av.begin(), av.end(), u));
        bmask[u].reset(v); bmask[v].reset(u);
    }
    inline bool has_edge(int u, int v) const { return bmask[u].test(v); }
    std::vector<std::pair<int, int>> edges() const {
        std::vector<std::pair<int, int>> e;
        for (int u = 0; u < n; ++u) for (int v : adj[u]) if (u < v) e.push_back({u, v});
        return e;
    }
};

using i128 = __int128_t;
static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0; if (neg) x = -x;
    std::string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}
static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a; if (b < 0) b = -b;
    while (b != 0) { i128 t = a % b; a = b; b = t; }
    return a;
}
static std::string exact_ratio_str(i128 num, i128 den) {
    if (den == 0) return "INF";
    i128 g = gcd128(num, den);
    return i128_to_str(num / g) + "/" + i128_to_str(den / g);
}

static inline bool sa_accept(int64_t diff, int step, int total_steps, std::mt19937& rng) {
    if (diff <= 0) return true;
    int pct = (step * 100) / std::max(1, total_steps);
    if (pct >= 65) return false;
    int hot = 65 - pct;
    if (diff <= 5 && (int)(rng() % 100) < (hot / 2)) return true;
    if (diff <= 20 && (int)(rng() % 100) < (hot / 5)) return true;
    return false;
}

static int exact_girth(const Graph& g) {
    int best = 1000000;
    int dist[MAXN], par[MAXN], q[MAXN];
    for (int s = 0; s < g.n; ++s) {
        std::fill(dist, dist + g.n, -1); std::fill(par, par + g.n, -1);
        int head = 0, tail = 0; dist[s] = 0; q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) break;
            for (int v : g.adj[u]) {
                if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q[tail++] = v; }
                else if (par[u] != v) best = std::min(best, dist[u] + dist[v] + 1);
            }
        }
    }
    return best;
}

static bool is_connected(const Graph& g) {
    bool vis[MAXN]{}; int q[MAXN], head = 0, tail = 0;
    vis[0] = true; q[tail++] = 0;
    while (head < tail) {
        int u = q[head++];
        for (int v : g.adj[u]) if (!vis[v]) { vis[v] = true; q[tail++] = v; }
    }
    return tail == g.n;
}

static bool is_bipartite(const Graph& g) {
    int col[MAXN]; std::fill(col, col + g.n, -1); int q[MAXN];
    for (int s = 0; s < g.n; ++s) {
        if (col[s] != -1) continue;
        int head = 0, tail = 0; col[s] = 0; q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            for (int v : g.adj[u]) {
                if (col[v] == -1) { col[v] = col[u] ^ 1; q[tail++] = v; }
                else if (col[v] == col[u]) return false;
            }
        }
    }
    return true;
}

static void count_cycles_dfs(const Graph& g, int start, int cur, int rem, BitSet vis, uint64_t cap, uint64_t& cnt) {
    if (rem == 1) { if (g.has_edge(cur, start)) cnt++; return; }
    for (int nxt : g.adj[cur]) {
        if (nxt > start && !vis.test(nxt)) {
            BitSet nv = vis; nv.set(nxt);
            count_cycles_dfs(g, start, nxt, rem - 1, nv, cap, cnt);
            if (cap > 0 && cnt >= cap) return;
        }
    }
}

static uint64_t count_cycles_exact(const Graph& g, int L, uint64_t cap = 0) {
    if (L < 3 || L > g.n) return 0;
    uint64_t total = 0;
    for (int s = 0; s <= g.n - L; ++s) {
        BitSet vis; vis.set(s);
        for (int nxt : g.adj[s]) {
            if (nxt > s) {
                BitSet nv = vis; nv.set(nxt);
                count_cycles_dfs(g, s, nxt, L - 1, nv, cap ? cap * 2 : 0, total);
                if (cap > 0 && total >= cap * 2) return cap;
            }
        }
    }
    return total / 2;
}

static i128 compute_tr_b16_exact(const Graph& g) {
    struct DE { int u, v; };
    std::vector<DE> des; std::vector<std::vector<int>> out_de(g.n);
    for (int u = 0; u < g.n; ++u)
        for (int v : g.adj[u]) { out_de[u].push_back((int)des.size()); des.push_back({u, v}); }
    int M = (int)des.size();
    std::vector<std::vector<int>> next_de(M);
    for (int i = 0; i < M; ++i)
        for (int j : out_de[des[i].v])
            if (des[j].v != des[i].u) next_de[i].push_back(j);
    i128 tr16 = 0;
    std::vector<i128> cur(M), nxt(M);
    for (int s = 0; s < M; ++s) {
        std::fill(cur.begin(), cur.end(), 0); cur[s] = 1;
        for (int k = 1; k <= 16; ++k) {
            std::fill(nxt.begin(), nxt.end(), 0);
            for (int i = 0; i < M; ++i) {
                i128 c = cur[i]; if (c == 0) continue;
                for (int j : next_de[i]) nxt[j] += c;
            }
            cur.swap(nxt);
        }
        tr16 += cur[s];
    }
    return tr16;
}

static inline bool is_pow2_ge4(int x) { return x >= 4 && (x & (x - 1)) == 0; }

struct HamResult {
    int n = 0, w_vert = 0, girth = 0;
    bool bipartite = false;
    uint64_t n8 = 0, n16 = 0;
    int total_chords = 0, min_nonoverlap_bridges = 0, interlacing_pairs = 0, max_possible_interlacing = 0;
    int single_chord_pow2_hits = 0, k4_vine_pow2_hits = 0, k33_3chord_pow2_hits = 0;
    std::set<int> k4_vine_pow2_lengths;
    std::vector<std::pair<int, int>> edges;
};

static int compute_nonoverlap_chords(const std::vector<std::pair<int, int>>& chords) {
    auto s = chords;
    std::sort(s.begin(), s.end(), [](auto a, auto b) { return a.second < b.second; });
    int cnt = 0, last_r = -1;
    for (auto [l, r] : s) if (l > last_r) { cnt++; last_r = r; }
    return cnt;
}

static int compute_interlacing_pairs(const std::vector<std::pair<int, int>>& chords) {
    int inter = 0;
    for (size_t i = 0; i < chords.size(); ++i)
        for (size_t j = i + 1; j < chords.size(); ++j) {
            auto [a, c] = chords[i]; auto [b, d] = chords[j];
            if ((a < b && b < c && c < d) || (b < a && a < d && d < c)) inter++;
        }
    return inter;
}

static HamResult analyze_ham_chords(int n, int w_vert, const std::vector<std::pair<int, int>>& chords) {
    Graph g; g.init(n);
    for (int i = 0; i < n; ++i) g.add_edge(i, (i + 1) % n);
    for (auto [u, v] : chords) g.add_edge(u, v);

    HamResult r;
    r.n = n; r.w_vert = w_vert;
    r.girth = exact_girth(g); r.bipartite = is_bipartite(g);
    r.n8 = count_cycles_exact(g, 8);
    r.n16 = count_cycles_exact(g, 16, 50000);
    r.total_chords = (int)chords.size();
    r.min_nonoverlap_bridges = compute_nonoverlap_chords(chords);
    r.interlacing_pairs = compute_interlacing_pairs(chords);
    r.max_possible_interlacing = r.total_chords * (r.total_chords - 1) / 2;
    r.edges = g.edges();

    for (auto [a, c] : chords) {
        int L1 = (c - a) + 1, L2 = (n - (c - a)) + 1;
        if (is_pow2_ge4(L1)) { r.single_chord_pow2_hits++; r.k4_vine_pow2_lengths.insert(L1); }
        if (is_pow2_ge4(L2)) { r.single_chord_pow2_hits++; r.k4_vine_pow2_lengths.insert(L2); }
    }
    for (size_t i = 0; i < chords.size(); ++i) {
        for (size_t j = i + 1; j < chords.size(); ++j) {
            int a = chords[i].first, c = chords[i].second;
            int b = chords[j].first, d = chords[j].second;
            if (b < a) { std::swap(a, b); std::swap(c, d); }
            if (a < b && b < c && c < d) {
                int A = b - a, B = c - b, C = d - c, D = n - (d - a);
                int V1 = A + C + 2, V2 = B + D + 2;
                if (is_pow2_ge4(V1)) { r.k4_vine_pow2_hits++; r.k4_vine_pow2_lengths.insert(V1); }
                if (is_pow2_ge4(V2)) { r.k4_vine_pow2_hits++; r.k4_vine_pow2_lengths.insert(V2); }
            }
        }
    }
    for (size_t i = 0; i < chords.size(); ++i) {
        for (size_t j = i + 1; j < chords.size(); ++j) {
            for (size_t k = j + 1; k < chords.size(); ++k) {
                std::pair<int, int> t[3] = {chords[i], chords[j], chords[k]};
                std::sort(t, t + 3);
                if (t[0].first < t[1].first && t[1].first < t[2].first &&
                    t[2].first < t[0].second && t[0].second < t[1].second && t[1].second < t[2].second) {
                    int A1 = t[1].first - t[0].first, A2 = t[2].first - t[1].first;
                    int A3 = t[0].second - t[2].first, A4 = t[1].second - t[0].second;
                    int A5 = t[2].second - t[1].second, A6 = n - (t[2].second - t[0].first);
                    int W1 = A1 + A3 + A5 + 3, W2 = A2 + A4 + A6 + 3;
                    if (is_pow2_ge4(W1)) { r.k33_3chord_pow2_hits++; r.k4_vine_pow2_lengths.insert(W1); }
                    if (is_pow2_ge4(W2)) { r.k33_3chord_pow2_hits++; r.k4_vine_pow2_lengths.insert(W2); }
                }
            }
        }
    }
    return r;
}

static bool run_corner1_ham(int n, int restarts, int steps, HamResult& out_res) {
    int w_vert = n / 2;
    bool any_found = false;
    int best_nonov = 1000000, best_inter = -1;
    uint64_t best_c16 = UINT64_MAX;
    std::vector<std::pair<int, int>> best_chords;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937 rng(7777 + n * 53 + tid * 997);
        int l_nonov = 1000000, l_inter = -1;
        uint64_t l_c16 = UINT64_MAX;
        std::vector<std::pair<int, int>> l_chords;
        bool l_found = false;

        #pragma omp for schedule(dynamic, 1)
        for (int r = 0; r < restarts; ++r) {
            std::vector<int> verts;
            for (int v = 0; v < n; ++v) if (v != 0 && v != w_vert) verts.push_back(v);
            std::shuffle(verts.begin(), verts.end(), rng);
            std::vector<std::pair<int, int>> chords;
            for (size_t i = 0; i < verts.size(); i += 2)
                chords.push_back({std::min(verts[i], verts[i + 1]), std::max(verts[i], verts[i + 1])});
            auto build_g = [&](const std::vector<std::pair<int, int>>& ch) -> Graph {
                Graph g; g.init(n);
                for (int i = 0; i < n; ++i) g.add_edge(i, (i + 1) % n);
                for (auto [u, v] : ch) if (!g.has_edge(u, v)) g.add_edge(u, v);
                return g;
            };
            auto valid_chords = [&](const std::vector<std::pair<int, int>>& ch) -> bool {
                for (auto [u, v] : ch) if (std::min(v - u, n - (v - u)) <= 1) return false;
                return true;
            };
            for (int fix = 0; fix < 200 && !valid_chords(chords); ++fix) {
                int i = rng() % chords.size(), j = rng() % chords.size();
                if (i == j) continue;
                int a = chords[i].first, b = chords[i].second, c = chords[j].first, d = chords[j].second;
                if (rng() & 1) { chords[i] = {std::min(a, c), std::max(a, c)}; chords[j] = {std::min(b, d), std::max(b, d)}; }
                else { chords[i] = {std::min(a, d), std::max(a, d)}; chords[j] = {std::min(b, c), std::max(b, c)}; }
            }
            if (!valid_chords(chords)) continue;

            auto eval1 = [&](const std::vector<std::pair<int, int>>& ch) -> int64_t {
                Graph g = build_g(ch);
                int64_t c3 = (int64_t)count_cycles_exact(g, 3);
                int64_t c4 = (int64_t)count_cycles_exact(g, 4);
                int64_t c8 = (int64_t)count_cycles_exact(g, 8);
                int64_t cost = (c3 + c4) * 20 + c8 * 5;
                if (cost == 0 && is_bipartite(g)) cost += 30;
                return cost;
            };

            int64_t cur1 = eval1(chords);
            for (int s = 0; s < steps && cur1 > 0; ++s) {
                int i = rng() % chords.size(), j = rng() % chords.size();
                if (i == j) continue;
                auto old_i = chords[i], old_j = chords[j];
                int a = old_i.first, b = old_i.second, c = old_j.first, d = old_j.second;
                auto p1 = (rng() & 1) ? std::make_pair(std::min(a, c), std::max(a, c))
                                      : std::make_pair(std::min(a, d), std::max(a, d));
                auto p2 = (p1.second == c || p1.first == c) ? std::make_pair(std::min(b, d), std::max(b, d))
                                                            : std::make_pair(std::min(b, c), std::max(b, c));
                if (std::min(p1.second - p1.first, n - (p1.second - p1.first)) <= 1) continue;
                if (std::min(p2.second - p2.first, n - (p2.second - p2.first)) <= 1) continue;
                chords[i] = p1; chords[j] = p2;
                int64_t nc = eval1(chords);
                if (sa_accept(nc - cur1, s, steps, rng)) cur1 = nc;
                else { chords[i] = old_i; chords[j] = old_j; }
            }

            if (cur1 == 0) {
                int cur_nonov = compute_nonoverlap_chords(chords);
                int cur_inter = compute_interlacing_pairs(chords);
                for (int s = 0; s < steps / 2; ++s) {
                    int i = rng() % chords.size(), j = rng() % chords.size();
                    if (i == j) continue;
                    auto old_i = chords[i], old_j = chords[j];
                    int a = old_i.first, b = old_i.second, c = old_j.first, d = old_j.second;
                    auto p1 = (rng() & 1) ? std::make_pair(std::min(a, c), std::max(a, c))
                                          : std::make_pair(std::min(a, d), std::max(a, d));
                    auto p2 = (p1.second == c || p1.first == c) ? std::make_pair(std::min(b, d), std::max(b, d))
                                                                : std::make_pair(std::min(b, c), std::max(b, c));
                    if (std::min(p1.second - p1.first, n - (p1.second - p1.first)) <= 1) continue;
                    if (std::min(p2.second - p2.first, n - (p2.second - p2.first)) <= 1) continue;
                    chords[i] = p1; chords[j] = p2;
                    int n_nonov = compute_nonoverlap_chords(chords);
                    int n_inter = compute_interlacing_pairs(chords);
                    if (n_nonov < cur_nonov || (n_nonov == cur_nonov && n_inter >= cur_inter)) {
                        if (eval1(chords) == 0) { cur_nonov = n_nonov; cur_inter = n_inter; continue; }
                    }
                    chords[i] = old_i; chords[j] = old_j;
                }
                Graph g = build_g(chords);
                uint64_t c16 = count_cycles_exact(g, 16, 50000);
                if (cur_nonov < l_nonov || (cur_nonov == l_nonov && cur_inter > l_inter) ||
                    (cur_nonov == l_nonov && cur_inter == l_inter && c16 < l_c16)) {
                    l_nonov = cur_nonov; l_inter = cur_inter; l_c16 = c16; l_chords = chords; l_found = true;
                }
            }
        }
        #pragma omp critical
        {
            if (l_found && (l_nonov < best_nonov || (l_nonov == best_nonov && l_inter > best_inter) ||
                            (l_nonov == best_nonov && l_inter == best_inter && l_c16 < best_c16))) {
                best_nonov = l_nonov; best_inter = l_inter; best_c16 = l_c16;
                best_chords = l_chords; any_found = true;
            }
        }
    }
    if (!any_found) return false;
    out_res = analyze_ham_chords(n, w_vert, best_chords);
    return true;
}

struct ClusterResult {
    int n = 0, ports = 0, girth = 0;
    uint64_t n7 = 0, n8 = 0, n16 = 0;
    bool c16_capped = false;
    i128 tr_b16 = 0;
    std::string ratio_tr16_n7;
    std::vector<std::pair<int, int>> edges;
};

static Graph gen_random_cluster(int n, int ports, std::mt19937& rng) {
    Graph g;
    while (true) {
        g.init(n);
        std::vector<int> stubs;
        for (int v = 0; v < n; ++v) {
            int d = (v < ports) ? 2 : 3;
            for (int k = 0; k < d; ++k) stubs.push_back(v);
        }
        std::shuffle(stubs.begin(), stubs.end(), rng);
        bool ok = true;
        for (size_t i = 0; i < stubs.size(); i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v)) { ok = false; break; }
            g.add_edge(u, v);
        }
        if (ok && is_connected(g)) return g;
    }
}

static bool run_corner2_cluster(int n, int ports, int restarts, int steps, ClusterResult& out_res) {
    bool any_found = false;
    uint64_t best_c16 = UINT64_MAX, best_n7 = 0;
    Graph best_g;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937 rng(31415 + n * 71 + ports * 19 + tid * 991);
        uint64_t l_c16 = UINT64_MAX, l_n7 = 0;
        Graph l_g;
        bool l_found = false;

        #pragma omp for schedule(dynamic, 1)
        for (int r = 0; r < restarts; ++r) {
            Graph g = gen_random_cluster(n, ports, rng);
            auto eval_g7c8 = [&](const Graph& gr) -> int64_t {
                int64_t c3 = (int64_t)count_cycles_exact(gr, 3);
                int64_t c4 = (int64_t)count_cycles_exact(gr, 4);
                int64_t c5 = (int64_t)count_cycles_exact(gr, 5);
                int64_t c6 = (int64_t)count_cycles_exact(gr, 6);
                int64_t c8 = (int64_t)count_cycles_exact(gr, 8);
                return (c3 + c4 + c5 + c6) * 20 + c8 * 5;
            };

            int64_t cur = eval_g7c8(g);
            for (int s = 0; s < steps && cur > 0; ++s) {
                auto es = g.edges();
                int m = (int)es.size();
                int i1 = rng() % m, i2 = rng() % m;
                if (i1 == i2) continue;
                int a = es[i1].first, b = es[i1].second;
                int c = es[i2].first, d = es[i2].second;
                if (a == c || a == d || b == c || b == d) continue;
                int na1 = a, nb1 = (rng() & 1) ? c : d;
                int na2 = b, nb2 = (nb1 == c) ? d : c;
                if (g.has_edge(na1, nb1) || g.has_edge(na2, nb2)) continue;
                g.remove_edge(a, b); g.remove_edge(c, d);
                g.add_edge(na1, nb1); g.add_edge(na2, nb2);
                int64_t nc = eval_g7c8(g);
                if (sa_accept(nc - cur, s, steps, rng)) cur = nc;
                else {
                    g.remove_edge(na1, nb1); g.remove_edge(na2, nb2);
                    g.add_edge(a, b); g.add_edge(c, d);
                }
            }

            if (cur == 0 && is_connected(g)) {
                uint64_t cur_n7 = count_cycles_exact(g, 7);
                uint64_t cur_c16 = count_cycles_exact(g, 16, 20000);
                for (int s = 0; s < steps / 5; ++s) {
                    auto es = g.edges();
                    int m = (int)es.size();
                    int i1 = rng() % m, i2 = rng() % m;
                    if (i1 == i2) continue;
                    int a = es[i1].first, b = es[i1].second;
                    int c = es[i2].first, d = es[i2].second;
                    if (a == c || a == d || b == c || b == d) continue;
                    int na1 = a, nb1 = (rng() & 1) ? c : d;
                    int na2 = b, nb2 = (nb1 == c) ? d : c;
                    if (g.has_edge(na1, nb1) || g.has_edge(na2, nb2)) continue;
                    g.remove_edge(a, b); g.remove_edge(c, d);
                    g.add_edge(na1, nb1); g.add_edge(na2, nb2);
                    if (eval_g7c8(g) == 0 && is_connected(g)) {
                        uint64_t nn7 = count_cycles_exact(g, 7);
                        uint64_t nc16 = count_cycles_exact(g, 16, cur_c16 + 20);
                        if (nc16 < cur_c16 || (nc16 == cur_c16 && nn7 >= cur_n7)) {
                            cur_n7 = nn7; cur_c16 = nc16; continue;
                        }
                    }
                    g.remove_edge(na1, nb1); g.remove_edge(na2, nb2);
                    g.add_edge(a, b); g.add_edge(c, d);
                }
                if (cur_c16 < l_c16 || (cur_c16 == l_c16 && cur_n7 > l_n7)) {
                    l_c16 = cur_c16; l_n7 = cur_n7; l_g = g; l_found = true;
                }
            }
        }
        #pragma omp critical
        {
            if (l_found && (l_c16 < best_c16 || (l_c16 == best_c16 && l_n7 > best_n7))) {
                best_c16 = l_c16; best_n7 = l_n7; best_g = l_g; any_found = true;
            }
        }
    }
    if (!any_found) return false;
    out_res.n = n; out_res.ports = ports;
    out_res.girth = exact_girth(best_g);
    out_res.n7 = count_cycles_exact(best_g, 7);
    out_res.n8 = count_cycles_exact(best_g, 8);
    uint64_t cap = 50000;
    out_res.n16 = count_cycles_exact(best_g, 16, cap);
    out_res.c16_capped = (out_res.n16 >= cap);
    out_res.tr_b16 = compute_tr_b16_exact(best_g);
    out_res.ratio_tr16_n7 = exact_ratio_str(out_res.tr_b16, (i128)out_res.n7);
    out_res.edges = best_g.edges();
    return true;
}

static std::string set_to_json(const std::set<int>& s) {
    std::ostringstream oss; oss << "[";
    bool first = true;
    for (int x : s) { if (!first) oss << ","; oss << x; first = false; }
    oss << "]"; return oss.str();
}
static std::string edges_to_json(const std::vector<std::pair<int, int>>& es) {
    std::ostringstream oss; oss << "[";
    for (size_t i = 0; i < es.size(); ++i) {
        if (i) oss << ",";
        oss << "[" << es[i].first << "," << es[i].second << "]";
    }
    oss << "]"; return oss.str();
}

int main(int argc, char** argv) {
    bool quick = false;
    std::string out_json = "probe2_move7a_results.json";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--quick") quick = true;
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<HamResult> ham_res;
    std::vector<ClusterResult> cl_res;

    std::vector<int> ham_ns = quick ? std::vector<int>{24, 28} : std::vector<int>{24, 26, 28, 30, 32, 36, 40, 48};
    int ham_restarts = quick ? 32 : 96;
    int ham_steps = quick ? 5000 : 12000;

    for (int n : ham_ns) {
        HamResult hr;
        if (run_corner1_ham(n, ham_restarts, ham_steps, hr)) {
            std::cout << "[CORNER1_HAM] n=" << hr.n << " g=" << hr.girth << " C8=" << hr.n8
                      << " C16=" << hr.n16 << " chords=" << hr.total_chords
                      << " minNonov=" << hr.min_nonoverlap_bridges
                      << " interPairs=" << hr.interlacing_pairs << "/" << hr.max_possible_interlacing
                      << " 1chord_pow2=" << hr.single_chord_pow2_hits
                      << " K4_vine_pow2=" << hr.k4_vine_pow2_hits
                      << " K33_3chord_pow2=" << hr.k33_3chord_pow2_hits
                      << " vinePow2Lens=" << set_to_json(hr.k4_vine_pow2_lengths) << std::endl;
            ham_res.push_back(std::move(hr));
        } else {
            std::cout << "[CORNER1_HAM] n=" << n << " NOT_FOUND" << std::endl;
        }
    }

    std::vector<std::pair<int, int>> cl_jobs = quick
        ? std::vector<std::pair<int, int>>{{40, 2}, {60, 2}}
        : std::vector<std::pair<int, int>>{{36, 2}, {40, 2}, {48, 2}, {60, 2}, {61, 3}, {72, 2}, {80, 4}, {84, 4}};
    int cl_restarts = quick ? 24 : 64;
    int cl_steps = quick ? 8000 : 15000;

    for (auto [n, ports] : cl_jobs) {
        ClusterResult cr;
        if (run_corner2_cluster(n, ports, cl_restarts, cl_steps, cr)) {
            std::cout << "[CORNER2_CLUSTER] |S|=" << cr.n << " ports=" << cr.ports
                      << " h=" << cr.ports << "/" << cr.n
                      << " g=" << cr.girth << " N7=" << cr.n7 << " C8=" << cr.n8
                      << " N16=" << cr.n16 << (cr.c16_capped ? "+" : "")
                      << " TrB16=" << i128_to_str(cr.tr_b16)
                      << " TrB16/N7=" << cr.ratio_tr16_n7 << std::endl;
            cl_res.push_back(std::move(cr));
        } else {
            std::cout << "[CORNER2_CLUSTER] |S|=" << n << " ports=" << ports << " NOT_FOUND" << std::endl;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    std::ofstream ofs(out_json);
    ofs << "{\n  \"probe\": \"probe2_move7a_open_corners\",\n  \"wall_seconds\": " << secs
        << ",\n  \"threads\": " << omp_get_max_threads() << ",\n  \"corner1_hamiltonian\": [\n";
    for (size_t i = 0; i < ham_res.size(); ++i) {
        const auto& r = ham_res[i];
        ofs << "    {\"n\": " << r.n << ", \"w_vert\": " << r.w_vert << ", \"girth\": " << r.girth
            << ", \"bipartite\": " << (r.bipartite ? "true" : "false")
            << ", \"N8\": " << r.n8 << ", \"N16\": " << r.n16
            << ", \"total_chords\": " << r.total_chords
            << ", \"min_nonoverlap_bridges\": " << r.min_nonoverlap_bridges
            << ", \"interlacing_pairs\": " << r.interlacing_pairs
            << ", \"max_possible_interlacing\": " << r.max_possible_interlacing
            << ", \"single_chord_pow2_hits\": " << r.single_chord_pow2_hits
            << ", \"k4_vine_pow2_hits\": " << r.k4_vine_pow2_hits
            << ", \"k33_3chord_pow2_hits\": " << r.k33_3chord_pow2_hits
            << ", \"vine_pow2_lengths\": " << set_to_json(r.k4_vine_pow2_lengths)
            << ", \"edges\": " << edges_to_json(r.edges) << "}"
            << (i + 1 < ham_res.size() ? "," : "") << "\n";
    }
    ofs << "  ],\n  \"corner2_clusters\": [\n";
    for (size_t i = 0; i < cl_res.size(); ++i) {
        const auto& r = cl_res[i];
        ofs << "    {\"n\": " << r.n << ", \"ports\": " << r.ports
            << ", \"h_ratio\": \"" << r.ports << "/" << r.n << "\""
            << ", \"girth\": " << r.girth << ", \"N7\": " << r.n7 << ", \"N8\": " << r.n8
            << ", \"N16\": " << r.n16 << ", \"c16_capped\": " << (r.c16_capped ? "true" : "false")
            << ", \"Tr_B16\": \"" << i128_to_str(r.tr_b16) << "\""
            << ", \"Tr_B16_over_N7\": \"" << r.ratio_tr16_n7 << "\""
            << ", \"edges\": " << edges_to_json(r.edges) << "}"
            << (i + 1 < cl_res.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
    std::cout << "PROBE2_DONE wall_sec=" << secs << std::endl;
    return 0;
}
