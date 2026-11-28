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

// Exact C++20 + OpenMP solver for Push 2 Frontier (b):
// Exact g >= 7 EG2-CORE on n vertices (n even).
// Exact Moore-tree B_3(0) decomposition (100% exhaustive, 3 disjoint cases):
//   Case 1: dist_G(0, w) = 2 => w = 3 in L_2, fixed tree 0..13 (14 vertices), free 14..n-1.
//   Case 2: dist_G(0, w) = 3 => w = 7 in L_3, fixed tree 0..14 (15 vertices), free 15..n-1.
//   Case 3: dist_G(0, w) >= 4 => fixed tree 0..14 (15 vertices), w = 15, free 16..n-1.

static constexpr int MAXN = 40;

struct G7State {
    int n;
    int w_vert;
    int free_start;
    uint64_t adj[MAXN];
    uint8_t deg[MAXN];
    uint8_t target[MAXN];
    int max_used;
    int cur_u;
    int last_v;
};

static inline bool creates_short_cycle_le6(const uint64_t* adj, int u, int v) {
    uint64_t u0 = 1ULL << u;
    uint64_t u1 = adj[u];
    uint64_t u2 = 0;
    for (uint64_t m = u1; m; m &= m - 1) u2 |= adj[__builtin_ctzll(m)];
    uint64_t u3 = 0;
    for (uint64_t m = u2 & ~(u0 | u1); m; m &= m - 1) u3 |= adj[__builtin_ctzll(m)];
    uint64_t ball_u3 = u0 | u1 | u2 | u3;

    uint64_t v0 = 1ULL << v;
    uint64_t v1 = adj[v];
    if (ball_u3 & (v0 | v1)) return true;
    uint64_t v2 = 0;
    for (uint64_t m = v1; m; m &= m - 1) v2 |= adj[__builtin_ctzll(m)];
    return (ball_u3 & v2) != 0;
}

static bool has_simple_path_len(const uint64_t* adj, int src, int dst, int L, uint64_t visited) {
    if (L == 1) {
        return (adj[src] & (1ULL << dst)) != 0;
    }
    uint64_t nbrs = adj[src] & ~visited & ~(1ULL << dst);
    while (nbrs) {
        int nxt = __builtin_ctzll(nbrs);
        nbrs &= nbrs - 1;
        if (has_simple_path_len(adj, nxt, dst, L - 1, visited | (1ULL << nxt))) {
            return true;
        }
    }
    return false;
}

static bool has_pow2_cycle_G(const uint64_t* adj, int n) {
    for (int L : {7, 15, 31}) {
        if (L + 1 > n) break;
        for (int u = 0; u < n; ++u) {
            uint64_t nbrs = adj[u] & ~((1ULL << (u + 1)) - 1);
            while (nbrs) {
                int v = __builtin_ctzll(nbrs);
                nbrs &= nbrs - 1;
                uint64_t visited = ((1ULL << u) - 1) | (1ULL << u) | (1ULL << v);
                uint64_t first = adj[v] & ~visited;
                while (first) {
                    int nxt = __builtin_ctzll(first);
                    first &= first - 1;
                    if (has_simple_path_len(adj, nxt, u, L - 1, visited | (1ULL << nxt))) {
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

struct Stats {
    uint64_t nodes = 0;
    uint64_t complete_graphs = 0;
    uint64_t witnesses = 0;
};

static std::atomic<bool> g_found{false};
static std::mutex g_mtx;
static G7State g_witness;

static void dfs_g7(G7State& st, bool relax, Stats& stats, int split_u, std::vector<G7State>* worklist) {
    if (g_found.load(std::memory_order_relaxed)) return;
    stats.nodes++;

    while (st.cur_u < st.n && st.deg[st.cur_u] == st.target[st.cur_u]) {
        st.cur_u++;
        st.last_v = st.cur_u;
        if (st.cur_u > st.max_used) st.max_used = st.cur_u;
    }

    if (st.cur_u == st.n) {
        stats.complete_graphs++;
        if (relax || !has_pow2_cycle_G(st.adj, st.n)) {
            stats.witnesses++;
            if (!g_found.exchange(true)) {
                std::lock_guard<std::mutex> lk(g_mtx);
                g_witness = st;
            }
        }
        return;
    }

    if (worklist != nullptr && st.cur_u >= split_u) {
        worklist->push_back(st);
        return;
    }

    int u = st.cur_u;
    int need = st.target[u] - st.deg[u];

    int avail = 0;
    for (int v = st.last_v + 1; v < st.n; ++v) {
        if (st.deg[v] < st.target[v] && !(st.adj[u] & (1ULL << v))) {
            avail++;
        }
    }
    if (avail < need) return;

    int max_v = std::min(st.n - 1, std::max(st.free_start - 1, st.max_used + 1));

    int saved_cur_u = st.cur_u;
    int saved_last_v = st.last_v;
    int saved_max_used = st.max_used;

    for (int v = saved_last_v + 1; v <= max_v; ++v) {
        if (st.deg[v] >= st.target[v]) continue;
        if (st.adj[u] & (1ULL << v)) continue;
        if (creates_short_cycle_le6(st.adj, u, v)) continue;
        if (!relax && has_simple_path_len(st.adj, u, v, 7, 1ULL << u)) continue;

        st.adj[u] |= (1ULL << v);
        st.adj[v] |= (1ULL << u);
        st.deg[u]++;
        st.deg[v]++;
        if (v > st.max_used) st.max_used = v;
        st.last_v = v;

        dfs_g7(st, relax, stats, split_u, worklist);

        st.adj[u] &= ~(1ULL << v);
        st.adj[v] &= ~(1ULL << u);
        st.deg[u]--;
        st.deg[v]--;
        st.max_used = saved_max_used;
        st.cur_u = saved_cur_u;
        st.last_v = saved_last_v;

        if (g_found.load(std::memory_order_relaxed)) return;
    }
}

static void add_fixed(G7State& st, int u, int v) {
    st.adj[u] |= (1ULL << v);
    st.adj[v] |= (1ULL << u);
    st.deg[u]++;
    st.deg[v]++;
}

static G7State make_case_state(int n, int case_id) {
    G7State st{};
    st.n = n;
    for (int i = 0; i < n; ++i) st.target[i] = 3;
    st.target[0] = 2;
    add_fixed(st, 0, 1);
    add_fixed(st, 0, 2);
    add_fixed(st, 1, 3);
    add_fixed(st, 1, 4);
    add_fixed(st, 2, 5);
    add_fixed(st, 2, 6);

    if (case_id == 1) {
        st.w_vert = 3;
        st.target[3] = 2;
        add_fixed(st, 3, 7);
        add_fixed(st, 4, 8);
        add_fixed(st, 4, 9);
        add_fixed(st, 5, 10);
        add_fixed(st, 5, 11);
        add_fixed(st, 6, 12);
        add_fixed(st, 6, 13);
        st.free_start = 14;
        st.max_used = 13;
        st.cur_u = 7;
        st.last_v = 7;
    } else if (case_id == 2) {
        st.w_vert = 7;
        st.target[7] = 2;
        add_fixed(st, 3, 7);
        add_fixed(st, 3, 8);
        add_fixed(st, 4, 9);
        add_fixed(st, 4, 10);
        add_fixed(st, 5, 11);
        add_fixed(st, 5, 12);
        add_fixed(st, 6, 13);
        add_fixed(st, 6, 14);
        st.free_start = 15;
        st.max_used = 14;
        st.cur_u = 7;
        st.last_v = 7;
    } else {
        st.w_vert = 15;
        st.target[15] = 2;
        add_fixed(st, 3, 7);
        add_fixed(st, 3, 8);
        add_fixed(st, 4, 9);
        add_fixed(st, 4, 10);
        add_fixed(st, 5, 11);
        add_fixed(st, 5, 12);
        add_fixed(st, 6, 13);
        add_fixed(st, 6, 14);
        st.free_start = 16;
        st.max_used = 15;
        st.cur_u = 7;
        st.last_v = 7;
    }
    return st;
}

int main(int argc, char** argv) {
    int n = 20;
    bool relax = false;
    int split_u = 10;
    int only_case = 0;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--relax") relax = true;
        else if (a == "--split" && i + 1 < argc) split_u = std::stoi(argv[++i]);
        else if (a == "--case" && i + 1 < argc) only_case = std::stoi(argv[++i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    g_found.store(false);
    uint64_t total_nodes = 0;
    uint64_t total_complete = 0;

    std::vector<int> cases;
    if (only_case > 0) cases.push_back(only_case);
    else cases = {1, 2, 3};

    for (int cid : cases) {
        if (g_found.load()) break;
        G7State init = make_case_state(n, cid);
        std::vector<G7State> worklist;
        Stats prep_stats;
        dfs_g7(init, relax, prep_stats, split_u, &worklist);
        total_nodes += prep_stats.nodes;
        total_complete += prep_stats.complete_graphs;

        if (!g_found.load()) {
            #pragma omp parallel reduction(+:total_nodes, total_complete)
            {
                Stats local_stats;
                #pragma omp for schedule(dynamic, 1)
                for (size_t i = 0; i < worklist.size(); ++i) {
                    if (g_found.load(std::memory_order_relaxed)) continue;
                    G7State st = worklist[i];
                    dfs_g7(st, relax, local_stats, 999, nullptr);
                }
                total_nodes += local_stats.nodes;
                total_complete += local_stats.complete_graphs;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "FRONTIER_B_G7 n=" << n
              << " case=" << only_case
              << " relax=" << (relax ? 1 : 0)
              << " status=" << (g_found.load() ? "SAT" : "UNSAT")
              << " wall_sec=" << secs
              << " nodes=" << total_nodes
              << " complete_graphs=" << total_complete
              << " threads=" << omp_get_max_threads()
              << std::endl;

    if (g_found.load()) {
        std::cout << "WITNESS_W=" << g_witness.w_vert << " EDGES:";
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (g_witness.adj[u] & (1ULL << v)) {
                    std::cout << " (" << u << "," << v << ")";
                }
            }
        }
        std::cout << std::endl;
    }
    return 0;
}
