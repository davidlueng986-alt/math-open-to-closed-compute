#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <chrono>
#include <cassert>
#include <omp.h>

using namespace std;

// Exact zero-float bitmask graph for n <= 32
struct SmallGraph {
    int n, n3;
    uint32_t adj[32];
    int deg[32];
    SmallGraph(int n=0, int def=0) : n(n), n3(n - def) {
        for (int i = 0; i < 32; ++i) { adj[i] = 0; deg[i] = 0; }
    }
    inline int tdeg(int v) const { return v < n3 ? 3 : 2; }
    inline void add_edge(int u, int v) {
        adj[u] |= (1U << v); adj[v] |= (1U << u);
        deg[u]++; deg[v]++;
    }
    inline void rem_edge(int u, int v) {
        adj[u] &= ~(1U << v); adj[v] &= ~(1U << u);
        deg[u]--; deg[v]--;
    }
    inline bool creates_c3_c4(int u, int v) const {
        if (adj[u] & adj[v]) return true;
        uint32_t nu = adj[u];
        while (nu) {
            int x = __builtin_ctz(nu); nu &= nu - 1;
            if (adj[x] & adj[v]) return true;
        }
        return false;
    }
    bool has_path_len(int u, int v, int len) const {
        int dist[32];
        for (int i = 0; i < n; ++i) dist[i] = 100;
        int q[32], head = 0, tail = 0;
        dist[v] = 0; q[tail++] = v;
        while (head < tail) {
            int x = q[head++];
            if (dist[x] >= len) continue;
            uint32_t nb = adj[x] & ~(1U << u);
            while (nb) {
                int y = __builtin_ctz(nb); nb &= nb - 1;
                if (dist[y] == 100) { dist[y] = dist[x] + 1; q[tail++] = y; }
            }
        }
        uint32_t forb = (1U << u) | (1U << v);
        auto dfs = [&](auto&& self, int cur, uint32_t vis, int rem) -> bool {
            if (rem == 1) return (adj[cur] & (1U << v)) != 0;
            uint32_t c = adj[cur] & ~vis;
            while (c) {
                int nxt = __builtin_ctz(c); c &= c - 1;
                if (dist[nxt] <= rem - 1) {
                    if (self(self, nxt, vis | (1U << nxt), rem - 1)) return true;
                }
            }
            return false;
        };
        return dfs(dfs, u, forb, len);
    }
    bool has_cycle_len(int L) const {
        if (L > n) return false;
        for (int s = 0; s <= n - L; ++s) {
            uint32_t allowed = (~((1U << (s + 1)) - 1)) & ((1U << n) - 1);
            auto dfs = [&](auto&& self, int u, uint32_t vis, int depth) -> bool {
                if (depth == L) return (adj[u] & (1U << s)) != 0;
                uint32_t cand = adj[u] & allowed & ~vis;
                while (cand) {
                    int v = __builtin_ctz(cand); cand &= cand - 1;
                    if (self(self, v, vis | (1U << v), depth + 1)) return true;
                }
                return false;
            };
            if (dfs(dfs, s, 0U, 1)) return true;
        }
        return false;
    }
};

static void bt_small(SmallGraph& g, int u, int v_start, bool check16, long long& nodes_vis, int& sols) {
    if (sols > 0) return;
    while (u < g.n && g.deg[u] == g.tdeg(u)) { u++; v_start = u + 1; }
    if (u == g.n) { sols++; return; }
    nodes_vis++;
    int need = g.tdeg(u) - g.deg[u];
    int avail = 0;
    for (int v = v_start; v < g.n; ++v) {
        if (u >= g.n3 && v >= g.n3) continue;
        if (g.deg[v] < g.tdeg(v) && !(g.adj[u] & (1U << v)) && !g.creates_c3_c4(u, v)) avail++;
    }
    if (avail < need) return;

    for (int v = v_start; v < g.n; ++v) {
        if (u >= g.n3 && v >= g.n3) continue;
        if (g.deg[v] < g.tdeg(v) && !(g.adj[u] & (1U << v))) {
            bool dup = false;
            for (int vp = v_start; vp < v; ++vp) {
                if (g.tdeg(vp) == g.tdeg(v) && g.deg[vp] == g.deg[v] && g.adj[vp] == g.adj[v]) {
                    dup = true; break;
                }
            }
            if (dup) continue;
            if (!g.creates_c3_c4(u, v) && !g.has_path_len(u, v, 7)) {
                if (!check16 || !g.has_path_len(u, v, 15)) {
                    g.add_edge(u, v);
                    bt_small(g, u, v + 1, check16, nodes_vis, sols);
                    g.rem_edge(u, v);
                    if (sols > 0) return;
                }
            }
        }
    }
}

static pair<int, long long> run_exact_case(int n, int def, bool check16) {
    int split_u = (n >= 18) ? 3 : 0;
    if (split_u == 0) {
        SmallGraph g(n, def);
        long long nv = 0; int sl = 0;
        bt_small(g, 0, 1, check16, nv, sl);
        return {sl, nv};
    }
    SmallGraph root(n, def);
    vector<SmallGraph> tasks;
    auto gen = [&](auto&& self, SmallGraph& g, int u, int v_start) -> void {
        while (u < g.n && g.deg[u] == g.tdeg(u)) { u++; v_start = u + 1; }
        if (u >= split_u) { tasks.push_back(g); return; }
        int need = g.tdeg(u) - g.deg[u];
        int avail = 0;
        for (int v = v_start; v < g.n; ++v) {
            if (u >= g.n3 && v >= g.n3) continue;
            if (g.deg[v] < g.tdeg(v) && !(g.adj[u] & (1U << v)) && !g.creates_c3_c4(u, v)) avail++;
        }
        if (avail < need) return;
        for (int v = v_start; v < g.n; ++v) {
            if (u >= g.n3 && v >= g.n3) continue;
            if (g.deg[v] < g.tdeg(v) && !(g.adj[u] & (1U << v))) {
                bool dup = false;
                for (int vp = v_start; vp < v; ++vp) {
                    if (g.tdeg(vp) == g.tdeg(v) && g.deg[vp] == g.deg[v] && g.adj[vp] == g.adj[v]) { dup = true; break; }
                }
                if (dup) continue;
                if (!g.creates_c3_c4(u, v) && !g.has_path_len(u, v, 7)) {
                    if (!check16 || !g.has_path_len(u, v, 15)) {
                        g.add_edge(u, v);
                        self(self, g, u, v + 1);
                        g.rem_edge(u, v);
                    }
                }
            }
        }
    };
    gen(gen, root, 0, 1);
    long long tot_nodes = 0;
    int tot_sols = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tot_nodes, tot_sols)
    for (size_t i = 0; i < tasks.size(); ++i) {
        SmallGraph g = tasks[i];
        long long nv = 0; int sl = 0;
        bt_small(g, split_u, split_u + 1, check16, nv, sl);
        tot_nodes += nv;
        tot_sols += sl;
    }
    return {tot_sols, tot_nodes};
}

struct LargeGraph {
    int n;
    vector<vector<int>> adj;
    LargeGraph(int n=0) : n(n), adj(n) {}
    void add_edge(int u, int v) { adj[u].push_back(v); adj[v].push_back(u); }
    bool has_cycle_len_fast(int L) const {
        if (L > n) return false;
        vector<uint8_t> vis(n, 0);
        bool found = false;
        auto dfs = [&](auto&& self, int s, int u, int depth) -> void {
            if (found) return;
            if (depth == L) {
                for (int v : adj[u]) if (v == s) { found = true; return; }
                return;
            }
            for (int v : adj[u]) {
                if (v > s && !vis[v]) {
                    vis[v] = 1;
                    self(self, s, v, depth + 1);
                    vis[v] = 0;
                    if (found) return;
                }
            }
        };
        for (int s = 0; s <= n - L && !found; ++s) {
            vis[s] = 1;
            dfs(dfs, s, s, 1);
            vis[s] = 0;
        }
        return found;
    }
    int girth_at_most(int lim) const {
        int best = lim + 1;
        vector<int> dist(n), par(n), q(n);
        for (int s = 0; s < n; ++s) {
            fill(dist.begin(), dist.end(), -1);
            fill(par.begin(), par.end(), -1);
            int h = 0, t = 0;
            dist[s] = 0; q[t++] = s;
            while (h < t) {
                int u = q[h++];
                if (dist[u] * 2 + 1 >= best) break;
                for (int v : adj[u]) {
                    if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q[t++] = v; }
                    else if (par[u] != v) best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
        return best;
    }
    bool has_any_pow2_cycle() const {
        for (int L : {4, 8, 16, 32, 64}) {
            if (L <= n && has_cycle_len_fast(L)) return true;
        }
        return false;
    }
};

static LargeGraph make_petersen() {
    LargeGraph g(10);
    for (int i = 0; i < 5; ++i) {
        g.add_edge(i, (i+1)%5);
        g.add_edge(i, i+5);
        g.add_edge(5+i, 5+(i+2)%5);
    }
    return g;
}

static LargeGraph make_dodecahedron() {
    LargeGraph g(20);
    for (int i = 0; i < 5; ++i) {
        g.add_edge(i, (i+1)%5);
        g.add_edge(i, 5+i);
        g.add_edge(5+i, 10+i);
        g.add_edge(5+i, 10+(i+4)%5);
        g.add_edge(10+i, 15+i);
        g.add_edge(15+i, 15+(i+1)%5);
    }
    return g;
}

static LargeGraph make_mcgee() {
    LargeGraph g(24);
    for (int i = 0; i < 24; ++i) g.add_edge(i, (i+1)%24);
    int lcf[3] = {12, 7, -7};
    for (int i = 0; i < 24; ++i) {
        int j = (i + lcf[i % 3] + 24) % 24;
        if (i < j) g.add_edge(i, j);
    }
    return g;
}

static LargeGraph make_coxeter() {
    LargeGraph g(28);
    for (int i = 0; i < 7; ++i) {
        g.add_edge(i, 7+i); g.add_edge(i, 14+i); g.add_edge(i, 21+i);
        g.add_edge(7+i, 7+(i+1)%7);
        g.add_edge(14+i, 14+(i+2)%7);
        g.add_edge(21+i, 21+(i+3)%7);
    }
    return g;
}

static int audit_minus_2_edges(const string& name, const LargeGraph& base) {
    vector<pair<int,int>> edges;
    for (int u = 0; u < base.n; ++u)
        for (int v : base.adj[u]) if (u < v) edges.push_back({u, v});
    int avoid_cnt = 0;
    int m = (int)edges.size();
    #pragma omp parallel for schedule(dynamic) reduction(+:avoid_cnt)
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            LargeGraph g(base.n);
            for (int e = 0; e < m; ++e) {
                if (e != i && e != j) g.add_edge(edges[e].first, edges[e].second);
            }
            if (!g.has_any_pow2_cycle()) avoid_cnt++;
        }
    }
    cout << "  " << name << " (n=" << base.n << ", g=" << base.girth_at_most(10)
         << ", pairs=" << (m*(m-1)/2) << "): pow2-free minus-2-edge count = " << avoid_cnt << "\n";
    return avoid_cnt;
}

int main() {
    auto t_start = chrono::steady_clock::now();
    cout << "=== WAVE 16 AGENT 3: EXACT ZERO-FLOAT NEAR4 (def<=4) SIEGE ===\n";
    cout << "OpenMP max threads: " << omp_get_max_threads() << "\n\n";

    cout << "[PART A] Exact Exhaustive UNSAT: 5 <= n <= 21, def<=4, D2 independent, g>=5, {C4,C8,C16}-free\n";
    for (int n = 5; n <= 21; ++n) {
        auto t0 = chrono::steady_clock::now();
        long long tot_nodes = 0;
        int tot_sols = 0;
        for (int def = (n % 2); def <= 4; def += 2) {
            if (def > n) continue;
            auto [sl, nv] = run_exact_case(n, def, n >= 16);
            tot_sols += sl;
            tot_nodes += nv;
        }
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "  n=" << n << ": " << (tot_sols == 0 ? "UNSAT (PROVED 0)" : "SAT")
             << " [nodes=" << tot_nodes << ", time=" << sec << "s]\n" << flush;
        assert(tot_sols == 0);
    }

    cout << "\n[PART B] Exact C8-Only Phase Transition (5 <= n <= 17 UNSAT, n=18 SAT via W18)\n";
    for (int n = 16; n <= 17; ++n) {
        int tot_sols = 0; long long tot_nodes = 0;
        for (int def = (n % 2); def <= 4; def += 2) {
            auto [sl, nv] = run_exact_case(n, def, false);
            tot_sols += sl; tot_nodes += nv;
        }
        cout << "  C8-only n=" << n << ": " << (tot_sols == 0 ? "UNSAT (PROVED 0)" : "SAT")
             << " [nodes=" << tot_nodes << "]\n" << flush;
        assert(tot_sols == 0);
    }
    SmallGraph w18(18, 4);
    vector<pair<int,int>> w18_edges = {
        {0,1},{0,2},{0,3},{1,4},{1,5},{2,6},{2,7},{3,8},{3,9},
        {4,10},{4,11},{5,12},{5,13},{6,10},{6,14},{7,11},{7,15},
        {8,12},{8,16},{9,13},{9,17},{10,15},{11,16},{12,17},{13,14}
    };
    for (auto [u, v] : w18_edges) w18.add_edge(u, v);
    bool w18_c3 = w18.has_cycle_len(3), w18_c4 = w18.has_cycle_len(4),
         w18_c5 = w18.has_cycle_len(5), w18_c8 = w18.has_cycle_len(8),
         w18_c16 = w18.has_cycle_len(16);
    cout << "  W18 witness (n=18, m=25, def=4): C3=" << w18_c3 << " C4=" << w18_c4
         << " C5=" << w18_c5 << " C8=" << w18_c8 << " C16=" << w18_c16 << "\n";
    assert(!w18_c3 && !w18_c4 && w18_c5 && !w18_c8 && w18_c16);

    cout << "\n[PART C] Exact Two-Edge-Deletion (def=4) Audit of Canonical g in {5,7} Cubic Graphs\n";
    int c_tot = 0;
    c_tot += audit_minus_2_edges("Petersen", make_petersen());
    c_tot += audit_minus_2_edges("Dodecahedron", make_dodecahedron());
    c_tot += audit_minus_2_edges("McGee", make_mcgee());
    c_tot += audit_minus_2_edges("Coxeter", make_coxeter());
    assert(c_tot == 0);

    auto t_end = chrono::steady_clock::now();
    cout << "\nALL CHECKS PASSED (EXHAUSTIVE, ZERO-FLOAT, 0 COUNTEREXAMPLES) in "
         << chrono::duration<double>(t_end - t_start).count() << "s\n";
    return 0;
}
