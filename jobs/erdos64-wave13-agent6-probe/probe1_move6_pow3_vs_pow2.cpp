#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

// ============================================================================
// Wave 13 Agent 6 — Probe 1 (Move 6: Exact Analogous-World Differential)
//   Target World:  {2^k : k >= 2} = {4, 8, 16, 32, 64}
//   Control World: {3^k : k >= 2} = {9, 27, 81} (and {3, 9, 27, 81} since g >= 5)
//
// Searches for NONBIPARTITE 3-edge-connected g >= 5 (and g >= 7) cubic & Near2
// graphs that AVOID ALL powers of 3 ({3, 9, 27, 81}), and places them side by
// side against {2^k}-extremizers (C_8 = 0, minimal C_16) using 100% EXACT
// integer/rational arithmetic (zero floats for invariants!).
// ============================================================================

static constexpr int MAXN = 96;

struct BitSet {
    uint64_t w0 = 0, w1 = 0;
    inline void set(int i) { if (i < 64) w0 |= (1ULL << i); else w1 |= (1ULL << (i - 64)); }
    inline void reset(int i) { if (i < 64) w0 &= ~(1ULL << i); else w1 &= ~(1ULL << (i - 64)); }
    inline bool test(int i) const { return (i < 64) ? ((w0 >> i) & 1ULL) : ((w1 >> (i - 64)) & 1ULL); }
    inline bool empty() const { return (w0 | w1) == 0; }
    inline int popcount() const { return __builtin_popcountll(w0) + __builtin_popcountll(w1); }
    inline BitSet operator|(const BitSet& o) const { return {w0 | o.w0, w1 | o.w1}; }
    inline BitSet operator&(const BitSet& o) const { return {w0 & o.w0, w1 & o.w1}; }
    inline BitSet operator~() const { return {~w0, ~w1}; }
    inline BitSet& operator|=(const BitSet& o) { w0 |= o.w0; w1 |= o.w1; return *this; }
};

struct Graph {
    int n = 0;
    bool is_near2 = false;
    int w_vert = -1;
    std::vector<std::vector<int>> adj;
    std::vector<BitSet> bmask;

    void init(int N, bool near2 = false, int wv = -1) {
        n = N; is_near2 = near2; w_vert = wv;
        adj.assign(n, {}); bmask.assign(n, {});
    }
    void add_edge(int u, int v) {
        adj[u].push_back(v); adj[v].push_back(u);
        bmask[u].set(v); bmask[v].set(u);
    }
    void remove_edge(int u, int v) {
        auto& au = adj[u]; au.erase(std::find(au.begin(), au.end(), v));
        auto& av = adj[v]; av.erase(std::find(av.begin(), av.end(), u));
        bmask[u].reset(v); bmask[v].reset(u);
    }
    inline bool has_edge(int u, int v) const { return bmask[u].test(v); }
    std::vector<std::pair<int, int>> edges() const {
        std::vector<std::pair<int, int>> e;
        for (int u = 0; u < n; ++u)
            for (int v : adj[u])
                if (u < v) e.push_back({u, v});
        return e;
    }
};

static int exact_girth(const Graph& g) {
    int best = 1000000;
    int dist[MAXN], par[MAXN], q[MAXN];
    for (int s = 0; s < g.n; ++s) {
        std::fill(dist, dist + g.n, -1);
        std::fill(par, par + g.n, -1);
        int head = 0, tail = 0;
        dist[s] = 0; q[tail++] = s;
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

static bool is_3_edge_connected(const Graph& g_in) {
    Graph h = g_in;
    if (h.is_near2 && h.w_vert >= 0 && !h.has_edge(0, h.w_vert)) h.add_edge(0, h.w_vert);
    if (!is_connected(h)) return false;
    auto es = h.edges();
    int m = (int)es.size();
    bool vis[MAXN]; int q[MAXN];
    auto conn_without = [&](int u1, int v1, int u2, int v2) -> bool {
        std::fill(vis, vis + h.n, false);
        int head = 0, tail = 0; vis[0] = true; q[tail++] = 0;
        while (head < tail) {
            int u = q[head++];
            for (int v : h.adj[u]) {
                if (vis[v]) continue;
                if ((u == u1 && v == v1) || (u == v1 && v == u1)) continue;
                if ((u == u2 && v == v2) || (u == v2 && v == u2)) continue;
                vis[v] = true; q[tail++] = v;
            }
        }
        return tail == h.n;
    };
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (!conn_without(es[i].first, es[i].second, es[j].first, es[j].second)) return false;
    return true;
}

static void count_cycles_len_dfs(const Graph& g, int start, int cur, int rem, BitSet vis, uint64_t cap, uint64_t& cnt) {
    if (rem == 1) {
        if (g.has_edge(cur, start)) cnt++;
        return;
    }
    for (int nxt : g.adj[cur]) {
        if (nxt > start && !vis.test(nxt)) {
            BitSet nv = vis; nv.set(nxt);
            count_cycles_len_dfs(g, start, nxt, rem - 1, nv, cap, cnt);
            if (cap > 0 && cnt >= cap) return;
        }
    }
}

static uint64_t count_simple_cycles_exact(const Graph& g, int L, uint64_t cap = 0) {
    if (L < 3 || L > g.n) return 0;
    uint64_t total = 0;
    for (int s = 0; s <= g.n - L; ++s) {
        BitSet vis; vis.set(s);
        for (int nxt : g.adj[s]) {
            if (nxt > s) {
                BitSet nv = vis; nv.set(nxt);
                count_cycles_len_dfs(g, s, nxt, L - 1, nv, cap ? cap * 2 : 0, total);
                if (cap > 0 && total >= cap * 2) return cap;
            }
        }
    }
    return total / 2;
}

static bool has_cycle_exact(const Graph& g, int L) {
    if (L < 3 || L > g.n) return false;
    if (L <= 10) return count_simple_cycles_exact(g, L, 1) > 0;
    int half1 = (L - 1) / 2;
    int half2 = (L - 1) - half1;
    std::vector<std::vector<BitSet>> p1(g.n), p2(g.n);
    auto gen = [&](int s_min, int src, int depth, BitSet init_vis, std::vector<std::vector<BitSet>>& bucket) {
        auto rec = [&](auto&& self, int cur, int rem, BitSet vis) -> void {
            if (rem == 0) { bucket[cur].push_back(vis); return; }
            for (int nxt : g.adj[cur]) {
                if (nxt > s_min && !vis.test(nxt)) {
                    BitSet nv = vis; nv.set(nxt);
                    self(self, nxt, rem - 1, nv);
                }
            }
        };
        rec(rec, src, depth, init_vis);
    };
    for (int s = 0; s <= g.n - L; ++s) {
        for (int i = s + 1; i < g.n; ++i) p1[i].clear();
        BitSet vs; vs.set(s);
        gen(s, s, half1, vs, p1);
        for (int v : g.adj[s]) {
            if (v <= s) continue;
            for (int i = s + 1; i < g.n; ++i) p2[i].clear();
            BitSet vv; vv.set(s); vv.set(v);
            gen(s, v, half2, vv, p2);
            for (int m = s + 1; m < g.n; ++m) {
                if (p1[m].empty() || p2[m].empty()) continue;
                BitSet allowed_overlap; allowed_overlap.set(s); allowed_overlap.set(m);
                for (const auto& b1 : p1[m]) {
                    BitSet b1_inner = b1 & (~allowed_overlap);
                    for (const auto& b2 : p2[m]) {
                        if ((b1_inner & b2).empty()) return true;
                    }
                }
            }
        }
    }
    return false;
}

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

static std::vector<i128> compute_nb_traces_exact(const Graph& g, int max_k) {
    struct DE { int u, v; };
    std::vector<DE> des;
    std::vector<std::vector<int>> out_de(g.n);
    for (int u = 0; u < g.n; ++u)
        for (int v : g.adj[u]) { out_de[u].push_back((int)des.size()); des.push_back({u, v}); }
    int M = (int)des.size();
    std::vector<std::vector<int>> next_de(M);
    for (int i = 0; i < M; ++i)
        for (int j : out_de[des[i].v])
            if (des[j].v != des[i].u) next_de[i].push_back(j);
    std::vector<i128> tr(max_k + 1, 0);
    std::vector<i128> cur(M), nxt(M);
    for (int s = 0; s < M; ++s) {
        std::fill(cur.begin(), cur.end(), 0); cur[s] = 1;
        for (int k = 1; k <= max_k; ++k) {
            std::fill(nxt.begin(), nxt.end(), 0);
            for (int i = 0; i < M; ++i) {
                i128 c = cur[i]; if (c == 0) continue;
                for (int j : next_de[i]) nxt[j] += c;
            }
            cur.swap(nxt);
            tr[k] += cur[s];
        }
    }
    return tr;
}

struct BFSLCASpectrum {
    int max_peak_layer = 0;
    int max_peak_width = 0;
    std::set<int> peak_odd_cycles;
    std::set<int> peak_even_cycles;
    std::set<int> all_bfs_fund_cycles;
};

static BFSLCASpectrum compute_bfs_lca_spectrum(const Graph& g) {
    BFSLCASpectrum res;
    int dist[MAXN], par[MAXN], q[MAXN];
    for (int r = 0; r < g.n; ++r) {
        std::fill(dist, dist + g.n, -1); std::fill(par, par + g.n, -1);
        int head = 0, tail = 0; dist[r] = 0; q[tail++] = r;
        int max_d = 0; std::vector<int> layer_cnt(g.n + 1, 0);
        while (head < tail) {
            int u = q[head++]; layer_cnt[dist[u]]++; max_d = std::max(max_d, dist[u]);
            for (int v : g.adj[u]) if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q[tail++] = v; }
        }
        int peak_d = 0, peak_w = 0;
        for (int d = 0; d <= max_d; ++d) if (layer_cnt[d] >= peak_w) { peak_w = layer_cnt[d]; peak_d = d; }
        res.max_peak_layer = std::max(res.max_peak_layer, peak_d);
        res.max_peak_width = std::max(res.max_peak_width, peak_w);
        auto lca_dist = [&](int a, int b) -> int {
            int x = a, y = b, len = 0;
            while (dist[x] > dist[y]) { x = par[x]; len++; }
            while (dist[y] > dist[x]) { y = par[y]; len++; }
            while (x != y) { x = par[x]; y = par[y]; len += 2; }
            return len + 1;
        };
        for (int u = 0; u < g.n; ++u)
            for (int v : g.adj[u])
                if (u < v && par[u] != v && par[v] != u) {
                    int clen = lca_dist(u, v);
                    res.all_bfs_fund_cycles.insert(clen);
                    if (dist[u] == peak_d || dist[v] == peak_d) {
                        if (clen % 2 == 1) res.peak_odd_cycles.insert(clen);
                        else res.peak_even_cycles.insert(clen);
                    }
                }
    }
    return res;
}

struct FullInvariants {
    std::string label;
    std::string world;
    int n = 0, m = 0;
    bool is_near2 = false;
    int w_vert = -1;
    int girth = 0;
    bool bipartite = false;
    bool three_edge_conn = false;
    uint64_t n5 = 0, n7 = 0, n8 = 0, n9 = 0, n16 = 0;
    bool has_c27 = false, has_c32 = false, has_c64 = false, has_c81 = false;
    i128 tr_b9 = 0, tr_b16 = 0;
    std::string ratio_tr16_n7, ratio_tr9_n5;
    std::vector<int> present_cycles;
    int longest_contig_lo = 0, longest_contig_hi = 0;
    int max_gap_num = 1, max_gap_den = 1;
    int min_odd_cycle = 0, max_odd_cycle = 0;
    int odd_octave_margin = 0, odd_ternary_margin = 0;
    int max_odd_contig_lo = 0, max_odd_contig_hi = 0;
    int longest_cycle_len = 0, total_chords = 0, max_nonoverlap_chords = 0, max_interlacing_pairs = 0;
    BFSLCASpectrum bfs_lca;
    std::vector<std::pair<int, int>> edge_list;
};

static std::vector<int> find_long_cycle(const Graph& g) {
    std::vector<int> best;
    std::mt19937 rng(42);
    for (int trial = 0; trial < 200; ++trial) {
        int s = trial % g.n;
        std::vector<int> path = {s};
        BitSet vis; vis.set(s); int cur = s;
        while (true) {
            std::vector<int> cands;
            for (int v : g.adj[cur]) if (!vis.test(v)) cands.push_back(v);
            if (cands.empty()) break;
            int nxt = cands[rng() % cands.size()];
            path.push_back(nxt); vis.set(nxt); cur = nxt;
            if ((int)path.size() > (int)best.size() && g.has_edge(cur, s)) {
                best = path;
                if ((int)best.size() == g.n) return best;
            }
        }
    }
    return best;
}

static FullInvariants evaluate_full_invariants(const Graph& g, const std::string& label, const std::string& world) {
    FullInvariants inv;
    inv.label = label; inv.world = world;
    inv.n = g.n; inv.edge_list = g.edges(); inv.m = (int)inv.edge_list.size();
    inv.is_near2 = g.is_near2; inv.w_vert = g.w_vert;
    inv.girth = exact_girth(g);
    inv.bipartite = is_bipartite(g);
    inv.three_edge_conn = is_3_edge_connected(g);
    inv.n5 = count_simple_cycles_exact(g, 5);
    inv.n7 = count_simple_cycles_exact(g, 7);
    inv.n8 = count_simple_cycles_exact(g, 8);
    inv.n9 = count_simple_cycles_exact(g, 9);
    inv.n16 = (g.n <= 48) ? count_simple_cycles_exact(g, 16) : count_simple_cycles_exact(g, 16, 100000);
    inv.has_c27 = has_cycle_exact(g, 27);
    inv.has_c32 = (g.n >= 32) ? has_cycle_exact(g, 32) : false;
    inv.has_c64 = (g.n >= 64) ? has_cycle_exact(g, 64) : false;
    inv.has_c81 = (g.n >= 81) ? has_cycle_exact(g, 81) : false;

    auto tr = compute_nb_traces_exact(g, 16);
    inv.tr_b9 = tr[9]; inv.tr_b16 = tr[16];
    inv.ratio_tr16_n7 = exact_ratio_str(inv.tr_b16, (i128)inv.n7);
    inv.ratio_tr9_n5 = exact_ratio_str(inv.tr_b9, (i128)inv.n5);

    int spec_max = std::min(g.n, 36);
    for (int L = 5; L <= spec_max; ++L) if (has_cycle_exact(g, L)) inv.present_cycles.push_back(L);
    if (!inv.present_cycles.empty()) {
        int cur_lo = inv.present_cycles[0], cur_hi = inv.present_cycles[0];
        inv.longest_contig_lo = cur_lo; inv.longest_contig_hi = cur_hi;
        for (size_t i = 1; i < inv.present_cycles.size(); ++i) {
            if (inv.present_cycles[i] == inv.present_cycles[i - 1] + 1) {
                cur_hi = inv.present_cycles[i];
                if (cur_hi - cur_lo > inv.longest_contig_hi - inv.longest_contig_lo) {
                    inv.longest_contig_lo = cur_lo; inv.longest_contig_hi = cur_hi;
                }
            } else cur_lo = cur_hi = inv.present_cycles[i];
            int a = inv.present_cycles[i], b = inv.present_cycles[i - 1];
            if ((int64_t)a * inv.max_gap_den > (int64_t)inv.max_gap_num * b) {
                int gd = std::gcd(a, b);
                inv.max_gap_num = a / gd; inv.max_gap_den = b / gd;
            }
        }
        std::vector<int> odds;
        for (int L : inv.present_cycles) if (L % 2 == 1) odds.push_back(L);
        if (!odds.empty()) {
            inv.min_odd_cycle = odds.front(); inv.max_odd_cycle = odds.back();
            int olo = odds[0], ohi = odds[0];
            inv.max_odd_contig_lo = olo; inv.max_odd_contig_hi = ohi;
            for (size_t i = 1; i < odds.size(); ++i) {
                if (odds[i] == odds[i - 1] + 2) {
                    ohi = odds[i];
                    if (ohi - olo > inv.max_odd_contig_hi - inv.max_odd_contig_lo) {
                        inv.max_odd_contig_lo = olo; inv.max_odd_contig_hi = ohi;
                    }
                } else olo = ohi = odds[i];
            }
            inv.odd_octave_margin = inv.max_odd_contig_hi - 2 * inv.max_odd_contig_lo;
            inv.odd_ternary_margin = inv.max_odd_contig_hi - 3 * inv.max_odd_contig_lo;
        }
    }

    auto cyc = find_long_cycle(g);
    inv.longest_cycle_len = (int)cyc.size();
    if (inv.longest_cycle_len >= 6) {
        std::vector<int> pos(g.n, -1);
        for (int i = 0; i < (int)cyc.size(); ++i) pos[cyc[i]] = i;
        std::vector<std::pair<int, int>> chords;
        int L = (int)cyc.size();
        for (int i = 0; i < L; ++i)
            for (int v : g.adj[cyc[i]]) {
                int j = pos[v];
                if (j > i && j != i + 1 && !(i == 0 && j == L - 1)) chords.push_back({i, j});
            }
        inv.total_chords = (int)chords.size();
        int inter = 0;
        for (size_t a = 0; a < chords.size(); ++a)
            for (size_t b = a + 1; b < chords.size(); ++b) {
                auto [i1, j1] = chords[a]; auto [i2, j2] = chords[b];
                if ((i1 < i2 && i2 < j1 && j1 < j2) || (i2 < i1 && i1 < j2 && j2 < j1)) inter++;
            }
        inv.max_interlacing_pairs = inter;
        auto sorted_c = chords;
        std::sort(sorted_c.begin(), sorted_c.end(), [](auto a, auto b) { return a.second < b.second; });
        int nonov = 0, last_r = -1;
        for (auto [l, r] : sorted_c) if (l > last_r) { nonov++; last_r = r; }
        inv.max_nonoverlap_chords = nonov;
    }
    inv.bfs_lca = compute_bfs_lca_spectrum(g);
    return inv;
}

static Graph generate_random_graph(int n, bool near2, std::mt19937& rng) {
    Graph g;
    while (true) {
        g.init(n, near2, near2 ? 1 : -1);
        std::vector<int> stubs;
        for (int v = 0; v < n; ++v) {
            int d = (near2 && (v == 0 || v == 1)) ? 2 : 3;
            for (int k = 0; k < d; ++k) stubs.push_back(v);
        }
        std::shuffle(stubs.begin(), stubs.end(), rng);
        bool ok = true;
        for (size_t i = 0; i < stubs.size(); i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v) || (near2 && ((u == 0 && v == 1) || (u == 1 && v == 0)))) {
                ok = false; break;
            }
            g.add_edge(u, v);
        }
        if (ok && is_connected(g)) return g;
    }
}

static int64_t count_short_cycles(const Graph& g, int min_girth) {
    int64_t c = (int64_t)count_simple_cycles_exact(g, 3) + (int64_t)count_simple_cycles_exact(g, 4);
    if (min_girth >= 7) c += (int64_t)count_simple_cycles_exact(g, 5) + (int64_t)count_simple_cycles_exact(g, 6);
    return c;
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

static bool search_pow3_free(int n, bool near2, int min_girth, int restarts, int steps, Graph& out_g) {
    std::atomic<bool> found{false};
    Graph best_g;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937 rng(1337 + n * 97 + (near2 ? 17 : 0) + min_girth * 31 + tid * 997);
        #pragma omp for schedule(dynamic, 1)
        for (int r = 0; r < restarts; ++r) {
            if (found.load(std::memory_order_relaxed)) continue;
            Graph g = generate_random_graph(n, near2, rng);

            auto eval_cost = [&](const Graph& gr) -> int64_t {
                int64_t sc = count_short_cycles(gr, min_girth);
                int64_t c9 = (int64_t)count_simple_cycles_exact(gr, 9);
                int64_t cost = sc * 20 + c9 * 5;
                if (sc == 0 && c9 == 0) {
                    if (is_bipartite(gr)) cost += 30;
                    else {
                        if (n >= 27 && has_cycle_exact(gr, 27)) cost += 25;
                        if (cost == 0 && !is_3_edge_connected(gr)) cost += 25;
                    }
                }
                return cost;
            };

            int64_t cur_cost = eval_cost(g);
            for (int s = 0; s < steps && cur_cost > 0; ++s) {
                if (found.load(std::memory_order_relaxed)) break;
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
                if (near2 && ((na1 == 0 && nb1 == 1) || (na1 == 1 && nb1 == 0) ||
                              (na2 == 0 && nb2 == 1) || (na2 == 1 && nb2 == 0))) continue;
                g.remove_edge(a, b); g.remove_edge(c, d);
                g.add_edge(na1, nb1); g.add_edge(na2, nb2);

                int64_t nc = eval_cost(g);
                if (sa_accept(nc - cur_cost, s, steps, rng)) {
                    cur_cost = nc;
                } else {
                    g.remove_edge(na1, nb1); g.remove_edge(na2, nb2);
                    g.add_edge(a, b); g.add_edge(c, d);
                }
            }

            if (cur_cost == 0) {
                if (exact_girth(g) >= min_girth && !is_bipartite(g) && is_3_edge_connected(g) &&
                    count_simple_cycles_exact(g, 9, 1) == 0 &&
                    (n < 27 || !has_cycle_exact(g, 27)) &&
                    (n < 81 || !has_cycle_exact(g, 81))) {
                    if (!found.exchange(true)) best_g = g;
                }
            }
        }
    }
    if (found.load()) { out_g = best_g; return true; }
    return false;
}

static bool search_pow2_extremizer(int n, bool near2, int min_girth, int restarts, int steps, Graph& out_g) {
    Graph global_best;
    uint64_t global_best_c16 = UINT64_MAX;
    bool any_found = false;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937 rng(9001 + n * 131 + (near2 ? 23 : 0) + min_girth * 41 + tid * 991);
        Graph local_best;
        uint64_t local_best_c16 = UINT64_MAX;
        bool local_found = false;

        #pragma omp for schedule(dynamic, 1)
        for (int r = 0; r < restarts; ++r) {
            Graph g = generate_random_graph(n, near2, rng);
            auto cost1 = [&](const Graph& gr) -> int64_t {
                return count_short_cycles(gr, min_girth) * 20 + (int64_t)count_simple_cycles_exact(gr, 8) * 5;
            };
            int64_t c1 = cost1(g);
            for (int s = 0; s < steps && c1 > 0; ++s) {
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
                if (near2 && ((na1 == 0 && nb1 == 1) || (na1 == 1 && nb1 == 0) ||
                              (na2 == 0 && nb2 == 1) || (na2 == 1 && nb2 == 0))) continue;
                g.remove_edge(a, b); g.remove_edge(c, d);
                g.add_edge(na1, nb1); g.add_edge(na2, nb2);
                int64_t nc = cost1(g);
                if (sa_accept(nc - c1, s, steps, rng)) c1 = nc;
                else {
                    g.remove_edge(na1, nb1); g.remove_edge(na2, nb2);
                    g.add_edge(a, b); g.add_edge(c, d);
                }
            }
            if (c1 == 0 && !is_bipartite(g) && is_3_edge_connected(g)) {
                uint64_t cur_c16 = count_simple_cycles_exact(g, 16, 50000);
                for (int s = 0; s < steps / 4; ++s) {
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
                    if (near2 && ((na1 == 0 && nb1 == 1) || (na1 == 1 && nb1 == 0) ||
                                  (na2 == 0 && nb2 == 1) || (na2 == 1 && nb2 == 0))) continue;
                    g.remove_edge(a, b); g.remove_edge(c, d);
                    g.add_edge(na1, nb1); g.add_edge(na2, nb2);
                    if (cost1(g) == 0 && !is_bipartite(g) && is_3_edge_connected(g)) {
                        uint64_t nc16 = count_simple_cycles_exact(g, 16, cur_c16 + 50);
                        if (nc16 <= cur_c16) { cur_c16 = nc16; continue; }
                    }
                    g.remove_edge(na1, nb1); g.remove_edge(na2, nb2);
                    g.add_edge(a, b); g.add_edge(c, d);
                }
                if (cur_c16 < local_best_c16) {
                    local_best_c16 = cur_c16; local_best = g; local_found = true;
                }
            }
        }
        #pragma omp critical
        {
            if (local_found && local_best_c16 < global_best_c16) {
                global_best_c16 = local_best_c16; global_best = local_best; any_found = true;
            }
        }
    }
    if (any_found) { out_g = global_best; return true; }
    return false;
}

static std::string set_to_json(const std::set<int>& s) {
    std::ostringstream oss; oss << "[";
    bool first = true;
    for (int x : s) { if (!first) oss << ","; oss << x; first = false; }
    oss << "]"; return oss.str();
}
static std::string vec_to_json(const std::vector<int>& v) {
    std::ostringstream oss; oss << "[";
    for (size_t i = 0; i < v.size(); ++i) { if (i) oss << ","; oss << v[i]; }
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

static void print_inv_summary(const FullInvariants& inv) {
    std::cout << "[MOVE6] " << inv.label << " (" << inv.world << ")"
              << " n=" << inv.n << " m=" << inv.m << " g=" << inv.girth
              << " bip=" << inv.bipartite << " 3ec=" << inv.three_edge_conn
              << " N5=" << inv.n5 << " N7=" << inv.n7 << " N8=" << inv.n8
              << " N9=" << inv.n9 << " N16=" << inv.n16
              << " C27=" << inv.has_c27 << " C32=" << inv.has_c32
              << " TrB16=" << i128_to_str(inv.tr_b16)
              << " TrB16/N7=" << inv.ratio_tr16_n7
              << " contig=[" << inv.longest_contig_lo << ".." << inv.longest_contig_hi << "]"
              << " maxGap=" << inv.max_gap_num << "/" << inv.max_gap_den
              << " oddMargin2=" << inv.odd_octave_margin
              << " oddMargin3=" << inv.odd_ternary_margin
              << " Lcyc=" << inv.longest_cycle_len
              << " nonovChords=" << inv.max_nonoverlap_chords
              << " interPairs=" << inv.max_interlacing_pairs
              << " bfsPeakOdd=" << set_to_json(inv.bfs_lca.peak_odd_cycles)
              << " bfsPeakEven=" << set_to_json(inv.bfs_lca.peak_even_cycles)
              << std::endl;
}

int main(int argc, char** argv) {
    bool quick = false;
    std::string out_json = "probe1_move6_results.json";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--quick") quick = true;
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<FullInvariants> results;

    struct Job { std::string name; std::string world; int n; bool near2; int g; int restarts; int steps; };
    std::vector<Job> jobs;
    if (quick) {
        jobs = {
            {"pow3free_cubic_g5_n16", "POW3_FREE", 16, false, 5, 32, 4000},
            {"pow3free_cubic_g5_n20", "POW3_FREE", 20, false, 5, 32, 4000},
            {"pow3free_near2_g5_n24", "POW3_FREE", 24, true,  5, 32, 5000},
            {"pow2ext_near2_g5_n24",  "POW2_EXTREMIZER", 24, true, 5, 32, 5000},
        };
    } else {
        jobs = {
            {"pow3free_cubic_g5_n14", "POW3_FREE", 14, false, 5, 128, 6000},
            {"pow3free_cubic_g5_n16", "POW3_FREE", 16, false, 5, 128, 6000},
            {"pow3free_cubic_g5_n18", "POW3_FREE", 18, false, 5, 128, 6000},
            {"pow3free_cubic_g5_n20", "POW3_FREE", 20, false, 5, 128, 8000},
            {"pow3free_cubic_g5_n22", "POW3_FREE", 22, false, 5, 128, 8000},
            {"pow3free_near2_g5_n24", "POW3_FREE", 24, true,  5, 128, 8000},
            {"pow3free_cubic_g5_n24", "POW3_FREE", 24, false, 5, 128, 8000},
            {"pow3free_near2_g5_n26", "POW3_FREE", 26, true,  5, 128, 8000},
            {"pow3free_cubic_g5_n26", "POW3_FREE", 26, false, 5, 128, 8000},
            {"pow3free_cubic_g5_n28", "POW3_FREE", 28, false, 5, 192, 12000},
            {"pow3free_near2_g5_n28", "POW3_FREE", 28, true,  5, 192, 12000},
            {"pow3free_cubic_g5_n30", "POW3_FREE", 30, false, 5, 192, 12000},
            {"pow3free_cubic_g7_n36", "POW3_FREE", 36, false, 7, 128, 12000},
            {"pow2ext_near2_g5_n24",  "POW2_EXTREMIZER", 24, true,  5, 96, 8000},
            {"pow2ext_cubic_g5_n24",  "POW2_EXTREMIZER", 24, false, 5, 96, 8000},
            {"pow2ext_near2_g5_n26",  "POW2_EXTREMIZER", 26, true,  5, 96, 8000},
            {"pow2ext_cubic_g5_n26",  "POW2_EXTREMIZER", 26, false, 5, 96, 8000},
            {"pow2ext_cubic_g5_n28",  "POW2_EXTREMIZER", 28, false, 5, 96, 8000},
            {"pow2ext_near2_g5_n28",  "POW2_EXTREMIZER", 28, true,  5, 96, 8000},
            {"pow2ext_cubic_g5_n30",  "POW2_EXTREMIZER", 30, false, 5, 96, 10000},
            {"pow2ext_cubic_g7_n36",  "POW2_EXTREMIZER", 36, false, 7, 96, 12000},
        };
    }

    for (const auto& j : jobs) {
        Graph g;
        bool ok = false;
        if (j.world == "POW3_FREE") ok = search_pow3_free(j.n, j.near2, j.g, j.restarts, j.steps, g);
        else ok = search_pow2_extremizer(j.n, j.near2, j.g, j.restarts, j.steps, g);
        if (ok) {
            auto inv = evaluate_full_invariants(g, j.name, j.world);
            print_inv_summary(inv);
            results.push_back(std::move(inv));
        } else {
            std::cout << "[MOVE6] " << j.name << " (" << j.world << ") NOT_FOUND (n=" << j.n
                      << " g>=" << j.g << " restarts=" << j.restarts << ")" << std::endl;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    std::ofstream ofs(out_json);
    ofs << "{\n  \"probe\": \"probe1_move6_pow3_vs_pow2\",\n  \"wall_seconds\": " << secs
        << ",\n  \"threads\": " << omp_get_max_threads() << ",\n  \"entries\": [\n";
    for (size_t i = 0; i < results.size(); ++i) {
        const auto& r = results[i];
        ofs << "    {\n"
            << "      \"label\": \"" << r.label << "\",\n"
            << "      \"world\": \"" << r.world << "\",\n"
            << "      \"n\": " << r.n << ", \"m\": " << r.m
            << ", \"is_near2\": " << (r.is_near2 ? "true" : "false")
            << ", \"w_vert\": " << r.w_vert
            << ", \"girth\": " << r.girth
            << ", \"bipartite\": " << (r.bipartite ? "true" : "false")
            << ", \"three_edge_conn\": " << (r.three_edge_conn ? "true" : "false") << ",\n"
            << "      \"N5\": " << r.n5 << ", \"N7\": " << r.n7 << ", \"N8\": " << r.n8
            << ", \"N9\": " << r.n9 << ", \"N16\": " << r.n16
            << ", \"has_C27\": " << (r.has_c27 ? "true" : "false")
            << ", \"has_C32\": " << (r.has_c32 ? "true" : "false")
            << ", \"has_C64\": " << (r.has_c64 ? "true" : "false")
            << ", \"has_C81\": " << (r.has_c81 ? "true" : "false") << ",\n"
            << "      \"Tr_B9\": \"" << i128_to_str(r.tr_b9) << "\",\n"
            << "      \"Tr_B16\": \"" << i128_to_str(r.tr_b16) << "\",\n"
            << "      \"Tr_B16_over_N7\": \"" << r.ratio_tr16_n7 << "\",\n"
            << "      \"Tr_B9_over_N5\": \"" << r.ratio_tr9_n5 << "\",\n"
            << "      \"present_cycles\": " << vec_to_json(r.present_cycles) << ",\n"
            << "      \"longest_contig\": [" << r.longest_contig_lo << "," << r.longest_contig_hi << "],\n"
            << "      \"max_gap_ratio\": \"" << r.max_gap_num << "/" << r.max_gap_den << "\",\n"
            << "      \"odd_contig\": [" << r.max_odd_contig_lo << "," << r.max_odd_contig_hi << "],\n"
            << "      \"odd_octave_margin_2x\": " << r.odd_octave_margin << ",\n"
            << "      \"odd_ternary_margin_3x\": " << r.odd_ternary_margin << ",\n"
            << "      \"longest_cycle_len\": " << r.longest_cycle_len
            << ", \"total_chords\": " << r.total_chords
            << ", \"max_nonoverlap_chords\": " << r.max_nonoverlap_chords
            << ", \"max_interlacing_pairs\": " << r.max_interlacing_pairs << ",\n"
            << "      \"bfs_peak_layer\": " << r.bfs_lca.max_peak_layer
            << ", \"bfs_peak_width\": " << r.bfs_lca.max_peak_width
            << ", \"bfs_peak_odd_cycles\": " << set_to_json(r.bfs_lca.peak_odd_cycles)
            << ", \"bfs_peak_even_cycles\": " << set_to_json(r.bfs_lca.peak_even_cycles) << ",\n"
            << "      \"edges\": " << edges_to_json(r.edge_list) << "\n"
            << "    }" << (i + 1 < results.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
    std::cout << "PROBE1_DONE wall_sec=" << secs << " entries=" << results.size() << std::endl;
    return 0;
}
