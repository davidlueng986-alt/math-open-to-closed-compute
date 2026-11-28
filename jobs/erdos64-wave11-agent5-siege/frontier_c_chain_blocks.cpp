#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <string>
#include <vector>

// Exact C++20 + OpenMP solver for Push 3 Frontier (c):
// Periodic 4-port chain block M on n_M vertices (ports 0,1 left deg 2; 2,3 right deg 2; 4..n_M-1 deg 3).
// Forbidden: any simple cycle of length 2^j (j >= 2) in M or M^{+k} for k in {2, 3, 5}.

static constexpr int MAXN = 24;

inline bool is_pow2_ge4(int x) {
    return x >= 4 && (x & (x - 1)) == 0;
}

struct GraphState {
    int n;
    uint32_t adj[MAXN];
    uint8_t deg[MAXN];
    uint8_t target[MAXN];
    int max_internal;
    int cur_u;
    int last_w;
};

static bool has_simple_path_len(const uint32_t* adj, int src, int dst, int L, uint32_t visited) {
    if (L == 1) {
        return (adj[src] & (1u << dst)) != 0;
    }
    uint32_t nbrs = adj[src] & ~visited & ~(1u << dst);
    while (nbrs) {
        int nxt = __builtin_ctz(nbrs);
        nbrs &= nbrs - 1;
        if (has_simple_path_len(adj, nxt, dst, L - 1, visited | (1u << nxt))) {
            return true;
        }
    }
    return false;
}

static uint32_t enum_path_lengths(const uint32_t* adj, int src, int dst, int depth, uint32_t visited) {
    uint32_t mask = 0;
    if (adj[src] & (1u << dst)) {
        mask |= (1u << depth);
    }
    uint32_t nbrs = adj[src] & ~visited & ~(1u << dst);
    while (nbrs) {
        int nxt = __builtin_ctz(nbrs);
        nbrs &= nbrs - 1;
        mask |= enum_path_lengths(adj, nxt, dst, depth + 1, visited | (1u << nxt));
    }
    return mask;
}

static bool has_pow2_cycle_in_M(const uint32_t* adj, int n) {
    for (int u = 0; u < n; ++u) {
        uint32_t nbrs = adj[u] & ~((1u << (u + 1)) - 1);
        while (nbrs) {
            int v = __builtin_ctz(nbrs);
            nbrs &= nbrs - 1;
            uint32_t forbidden = (1u << u) - 1;
            uint32_t visited = forbidden | (1u << u) | (1u << v);
            for (int L : {3, 7, 15}) {
                if (L + 1 > n) break;
                uint32_t first_nbrs = adj[v] & ~visited;
                while (first_nbrs) {
                    int w = __builtin_ctz(first_nbrs);
                    first_nbrs &= first_nbrs - 1;
                    if (has_simple_path_len(adj, w, u, L - 1, visited | (1u << w))) {
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

static bool ring_has_pow2_cycle(const uint32_t* adjM, int n_M, int k) {
    int N = k * n_M;
    std::vector<std::vector<int>> adj(N);
    for (int c = 0; c < k; ++c) {
        int off = c * n_M;
        for (int u = 0; u < n_M; ++u) {
            uint32_t m = adjM[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                adj[off + u].push_back(off + v);
            }
        }
        int next_off = ((c + 1) % k) * n_M;
        adj[off + 2].push_back(next_off + 0);
        adj[next_off + 0].push_back(off + 2);
        adj[off + 3].push_back(next_off + 1);
        adj[next_off + 1].push_back(off + 3);
    }

    std::vector<uint8_t> vis(N, 0);
    std::vector<int> targets;
    for (int L = 4; L <= N; L *= 2) targets.push_back(L);

    bool found = false;
    auto dfs = [&](auto&& self, int start, int cur, int depth, int targetL) -> void {
        if (found) return;
        if (depth == targetL - 1) {
            for (int nxt : adj[cur]) {
                if (nxt == start) {
                    found = true;
                    return;
                }
            }
            return;
        }
        for (int nxt : adj[cur]) {
            if (nxt > start && !vis[nxt]) {
                vis[nxt] = 1;
                self(self, start, nxt, depth + 1, targetL);
                vis[nxt] = 0;
                if (found) return;
            }
        }
    };

    for (int L : targets) {
        for (int s = 0; s < n_M; ++s) {
            vis[s] = 1;
            for (int nxt : adj[s]) {
                if (nxt > s) {
                    vis[nxt] = 1;
                    dfs(dfs, s, nxt, 1, L);
                    vis[nxt] = 0;
                    if (found) {
                        vis[s] = 0;
                        return true;
                    }
                }
            }
            vis[s] = 0;
        }
    }
    return false;
}

static bool check_complete_block(const GraphState& st, bool relax) {
    if (relax) return true;
    int n = st.n;
    if (has_pow2_cycle_in_M(st.adj, n)) return false;

    uint32_t p02 = enum_path_lengths(st.adj, 0, 2, 1, 1u << 0);
    uint32_t p13 = enum_path_lengths(st.adj, 1, 3, 1, 1u << 1);
    uint32_t p01 = enum_path_lengths(st.adj, 0, 1, 1, 1u << 0);
    uint32_t p23 = enum_path_lengths(st.adj, 2, 3, 1, 1u << 2);
    uint32_t p03 = enum_path_lengths(st.adj, 0, 3, 1, 1u << 0);
    uint32_t p12 = enum_path_lengths(st.adj, 1, 2, 1, 1u << 1);

    for (int a = 1; a < n; ++a) if (p02 & (1u << a)) {
        for (int b = a; b < n; ++b) if (p02 & (1u << b)) {
            if (is_pow2_ge4(a + b + 2)) return false;
        }
    }
    for (int a = 1; a < n; ++a) if (p13 & (1u << a)) {
        for (int b = a; b < n; ++b) if (p13 & (1u << b)) {
            if (is_pow2_ge4(a + b + 2)) return false;
        }
    }
    for (int a = 1; a < n; ++a) if (p01 & (1u << a)) {
        for (int b = 1; b < n; ++b) if (p23 & (1u << b)) {
            if (is_pow2_ge4(a + b + 2)) return false;
        }
    }
    for (int a = 1; a < n; ++a) if (p03 & (1u << a)) {
        for (int b = 1; b < n; ++b) if (p12 & (1u << b)) {
            if (is_pow2_ge4(a + b + 2)) return false;
        }
    }
    for (int a = 1; a < n; ++a) if (p02 & (1u << a)) {
        for (int b = a; b < n; ++b) if (p02 & (1u << b)) {
            for (int c = b; c < n; ++c) if (p02 & (1u << c)) {
                if (is_pow2_ge4(a + b + c + 3)) return false;
            }
        }
    }
    for (int a = 1; a < n; ++a) if (p13 & (1u << a)) {
        for (int b = a; b < n; ++b) if (p13 & (1u << b)) {
            for (int c = b; c < n; ++c) if (p13 & (1u << c)) {
                if (is_pow2_ge4(a + b + c + 3)) return false;
            }
        }
    }

    for (int k : {2, 3, 5}) {
        if (ring_has_pow2_cycle(st.adj, n, k)) return false;
    }
    return true;
}

static inline bool edge_ok(const GraphState& st, int u, int w, bool relax) {
    if (relax) return true;
    if (u == 0 && w == 2) return false;
    if (u == 1 && w == 3) return false;
    if (u == 2 && w == 3 && (st.adj[0] & (1u << 1))) return false;
    if (u == 1 && w == 2 && (st.adj[0] & (1u << 3))) return false;

    uint32_t nu = st.adj[u];
    uint32_t nw = st.adj[w];
    uint32_t m = nu;
    while (m) {
        int x = __builtin_ctz(m);
        m &= m - 1;
        if (st.adj[x] & nw) return false;
    }
    return true;
}

struct Stats {
    uint64_t nodes = 0;
    uint64_t complete_blocks = 0;
    uint64_t witnesses = 0;
};

static std::atomic<bool> g_found{false};
static std::mutex g_mtx;
static GraphState g_witness;

static void dfs_search(GraphState& st, bool relax, Stats& stats, int split_depth, std::vector<GraphState>* worklist) {
    if (g_found.load(std::memory_order_relaxed)) return;
    stats.nodes++;

    while (st.cur_u < st.n && st.deg[st.cur_u] == st.target[st.cur_u]) {
        st.cur_u++;
        st.last_w = st.cur_u;
        if (st.cur_u > st.max_internal) st.max_internal = st.cur_u;
    }

    if (st.cur_u == st.n) {
        stats.complete_blocks++;
        if (check_complete_block(st, relax)) {
            stats.witnesses++;
            if (!g_found.exchange(true)) {
                std::lock_guard<std::mutex> lk(g_mtx);
                g_witness = st;
            }
        }
        return;
    }

    if (worklist != nullptr && st.cur_u >= split_depth) {
        worklist->push_back(st);
        return;
    }

    int u = st.cur_u;
    int need = st.target[u] - st.deg[u];

    int avail = 0;
    for (int w = st.last_w + 1; w < st.n; ++w) {
        if (st.deg[w] < st.target[w] && !(st.adj[u] & (1u << w))) {
            avail++;
        }
    }
    if (avail < need) return;

    int max_w = std::min(st.n - 1, std::max(3, st.max_internal + 1));

    int saved_cur_u = st.cur_u;
    int saved_last_w = st.last_w;
    int saved_max_int = st.max_internal;

    for (int w = saved_last_w + 1; w <= max_w; ++w) {
        if (st.deg[w] >= st.target[w]) continue;
        if (st.adj[u] & (1u << w)) continue;
        if (!edge_ok(st, u, w, relax)) continue;

        st.adj[u] |= (1u << w);
        st.adj[w] |= (1u << u);
        st.deg[u]++;
        st.deg[w]++;
        if (w > st.max_internal) st.max_internal = w;
        st.last_w = w;

        bool prune = false;
        if (!relax) {
            if (has_simple_path_len(st.adj, 0, 2, 3, 1u << 0)) prune = true;
            else if (has_simple_path_len(st.adj, 1, 3, 3, 1u << 1)) prune = true;
            else if (u >= 3 && has_simple_path_len(st.adj, u, w, 7, (1u << u) | (1u << w))) prune = true;
        }

        if (!prune) {
            dfs_search(st, relax, stats, split_depth, worklist);
        }

        st.adj[u] &= ~(1u << w);
        st.adj[w] &= ~(1u << u);
        st.deg[u]--;
        st.deg[w]--;
        st.max_internal = saved_max_int;
        st.cur_u = saved_cur_u;
        st.last_w = saved_last_w;

        if (g_found.load(std::memory_order_relaxed)) return;
    }
}

int main(int argc, char** argv) {
    int n_M = 8;
    bool relax = false;
    int split_depth = 4;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n_M = std::stoi(argv[++i]);
        else if (a == "--relax") relax = true;
        else if (a == "--split" && i + 1 < argc) split_depth = std::stoi(argv[++i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    g_found.store(false);

    GraphState init{};
    init.n = n_M;
    for (int i = 0; i < n_M; ++i) {
        init.target[i] = (i < 4) ? 2 : 3;
    }
    init.max_internal = 3;
    init.cur_u = 0;
    init.last_w = 0;

    std::vector<GraphState> worklist;
    Stats prep_stats;
    dfs_search(init, relax, prep_stats, split_depth, &worklist);

    uint64_t total_nodes = prep_stats.nodes;
    uint64_t total_complete = prep_stats.complete_blocks;

    if (!g_found.load()) {
        #pragma omp parallel reduction(+:total_nodes, total_complete)
        {
            Stats local_stats;
            #pragma omp for schedule(dynamic, 1)
            for (size_t i = 0; i < worklist.size(); ++i) {
                if (g_found.load(std::memory_order_relaxed)) continue;
                GraphState st = worklist[i];
                dfs_search(st, relax, local_stats, 999, nullptr);
            }
            total_nodes += local_stats.nodes;
            total_complete += local_stats.complete_blocks;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "FRONTIER_C n_M=" << n_M
              << " relax=" << (relax ? 1 : 0)
              << " status=" << (g_found.load() ? "SAT" : "UNSAT")
              << " wall_sec=" << secs
              << " worklist=" << worklist.size()
              << " nodes=" << total_nodes
              << " complete_blocks=" << total_complete
              << " threads=" << omp_get_max_threads()
              << std::endl;

    if (g_found.load()) {
        std::cout << "WITNESS_EDGES:";
        for (int u = 0; u < n_M; ++u) {
            for (int v = u + 1; v < n_M; ++v) {
                if (g_witness.adj[u] & (1u << v)) {
                    std::cout << " (" << u << "," << v << ")";
                }
            }
        }
        std::cout << std::endl;
    }
    return 0;
}
