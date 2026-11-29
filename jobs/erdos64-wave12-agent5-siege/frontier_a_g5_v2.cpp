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

// Wave 12 Agent 5 — Exact C++20 + OpenMP Solver v2 for Frontier (a):
// Exact g >= 5 EG2-CORE (Near2) on n vertices (n even, up to 32).
// Exact Moore-tree B_2(0) decomposition (100% exhaustive, 2 disjoint cases):
//   Case 1: dist_G(0, w) = 2 => w = 3 in L_2, fixed tree 0..6, free 7..n-1.
//   Case 2: dist_G(0, w) >= 3 => fixed tree 0..6, w = 7, free 8..n-1.

static constexpr int MAXN = 32;

struct G5State {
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

static inline uint64_t expand_nbrs(const uint64_t* adj, uint64_t mask) {
    uint64_t out = 0;
    while (mask) {
        int x = __builtin_ctzll(mask);
        mask &= mask - 1;
        out |= adj[x];
    }
    return out;
}

static bool has_simple_path_len(const uint64_t* adj, int src, int dst, int L, uint64_t visited) {
    if (L == 1) return (adj[src] & (1ULL << dst)) != 0;
    uint64_t nbrs = adj[src] & ~visited & ~(1ULL << dst);
    while (nbrs) {
        int nxt = __builtin_ctzll(nbrs);
        nbrs &= nbrs - 1;
        if (has_simple_path_len(adj, nxt, dst, L - 1, visited | (1ULL << nxt))) return true;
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

static bool is_bipartite(const uint64_t* adj, int n) {
    int col[MAXN];
    std::memset(col, -1, sizeof(col));
    int q[MAXN];
    for (int s = 0; s < n; ++s) {
        if (col[s] != -1) continue;
        int head = 0, tail = 0;
        col[s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            for (uint64_t m = adj[u]; m; m &= m - 1) {
                int v = __builtin_ctzll(m);
                if (col[v] == -1) { col[v] = col[u] ^ 1; q[tail++] = v; }
                else if (col[v] == col[u]) return false;
            }
        }
    }
    return true;
}

static bool is_3_edge_connected_H(const uint64_t* adjG, int n, int w_vert) {
    uint64_t adjH[MAXN];
    std::memcpy(adjH, adjG, sizeof(uint64_t) * n);
    adjH[0] |= (1ULL << w_vert);
    adjH[w_vert] |= (1ULL << 0);

    std::vector<std::pair<int, int>> edges;
    for (int u = 0; u < n; ++u)
        for (int v = u + 1; v < n; ++v)
            if (adjH[u] & (1ULL << v)) edges.push_back({u, v});

    auto is_conn = [&]() -> bool {
        uint64_t vis = 1ULL;
        int q[MAXN], head = 0, tail = 0;
        q[tail++] = 0;
        while (head < tail) {
            int u = q[head++];
            for (uint64_t m = adjH[u] & ~vis; m; m &= m - 1) {
                int v = __builtin_ctzll(m);
                vis |= (1ULL << v);
                q[tail++] = v;
            }
        }
        return __builtin_popcountll(vis) == n;
    };
    if (!is_conn()) return false;
    for (size_t i = 0; i < edges.size(); ++i) {
        auto [u1, v1] = edges[i];
        adjH[u1] &= ~(1ULL << v1); adjH[v1] &= ~(1ULL << u1);
        for (size_t j = i + 1; j < edges.size(); ++j) {
            auto [u2, v2] = edges[j];
            adjH[u2] &= ~(1ULL << v2); adjH[v2] &= ~(1ULL << u2);
            bool ok = is_conn();
            adjH[u2] |= (1ULL << v2); adjH[v2] |= (1ULL << u2);
            if (!ok) {
                adjH[u1] |= (1ULL << v1); adjH[v1] |= (1ULL << u1);
                return false;
            }
        }
        adjH[u1] |= (1ULL << v1); adjH[v1] |= (1ULL << u1);
    }
    return true;
}

struct Stats {
    uint64_t nodes = 0;
    uint64_t complete_graphs = 0;
    uint64_t pow2_free_near2 = 0;
    uint64_t eg2_core_witnesses = 0;
};

static std::atomic<bool> g_found{false};
static std::mutex g_mtx;
static G5State g_witness;

static void dfs_g5(G5State& st, bool relax, Stats& stats, int split_u, std::vector<G5State>* worklist) {
    if (g_found.load(std::memory_order_relaxed)) return;
    stats.nodes++;

    while (st.cur_u < st.n && st.deg[st.cur_u] == st.target[st.cur_u]) {
        st.cur_u++;
        st.last_v = st.cur_u;
        if (st.cur_u > st.max_used) st.max_used = st.cur_u;
    }

    if (st.cur_u == st.n) {
        stats.complete_graphs++;
        bool ok_pow2 = relax || !has_pow2_cycle_G(st.adj, st.n);
        if (ok_pow2) {
            stats.pow2_free_near2++;
            if (relax || (!is_bipartite(st.adj, st.n) && is_3_edge_connected_H(st.adj, st.n, st.w_vert))) {
                stats.eg2_core_witnesses++;
                if (!g_found.exchange(true)) {
                    std::lock_guard<std::mutex> lk(g_mtx);
                    g_witness = st;
                }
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

    uint64_t u0 = 1ULL << u;
    uint64_t u1 = st.adj[u];
    uint64_t u2 = expand_nbrs(st.adj, u1) & ~u0;
    uint64_t u3 = expand_nbrs(st.adj, u2) & ~u1;
    uint64_t forbid_le4 = u0 | u1 | u2 | u3;

    int avail = 0;
    for (int v = st.last_v + 1; v < st.n; ++v) {
        if (st.deg[v] < st.target[v] && !(forbid_le4 & (1ULL << v))) {
            avail++;
            if (avail >= need) break;
        }
    }
    if (avail < need) return;

    int max_v = std::min(st.n - 1, std::max(st.free_start - 1, st.max_used + 1));

    int saved_cur_u = st.cur_u;
    int saved_last_v = st.last_v;
    int saved_max_used = st.max_used;

    for (int v = saved_last_v + 1; v <= max_v; ++v) {
        if (st.deg[v] >= st.target[v]) continue;
        if (forbid_le4 & (1ULL << v)) continue;
        if (!relax && st.deg[v] > 0 && has_simple_path_len(st.adj, u, v, 7, 1ULL << u)) continue;

        st.adj[u] |= (1ULL << v);
        st.adj[v] |= (1ULL << u);
        st.deg[u]++;
        st.deg[v]++;
        if (v > st.max_used) st.max_used = v;
        st.last_v = v;

        dfs_g5(st, relax, stats, split_u, worklist);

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

static void add_fixed(G5State& st, int u, int v) {
    st.adj[u] |= (1ULL << v);
    st.adj[v] |= (1ULL << u);
    st.deg[u]++;
    st.deg[v]++;
}

static G5State make_case_state(int n, int case_id) {
    G5State st{};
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
        st.free_start = 7;
        st.max_used = 6;
        st.cur_u = 3;
        st.last_v = 3;
    } else {
        st.w_vert = 7;
        st.target[7] = 2;
        st.free_start = 8;
        st.max_used = 7;
        st.cur_u = 3;
        st.last_v = 3;
    }
    return st;
}

int main(int argc, char** argv) {
    int n = 24;
    bool relax = false;
    int split_u = 7;
    int only_case = 0;
    int shard_idx = 0;
    int shard_total = 1;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--relax") relax = true;
        else if (a == "--split" && i + 1 < argc) split_u = std::stoi(argv[++i]);
        else if (a == "--case" && i + 1 < argc) only_case = std::stoi(argv[++i]);
        else if (a == "--shard-idx" && i + 1 < argc) shard_idx = std::stoi(argv[++i]);
        else if (a == "--shard-total" && i + 1 < argc) shard_total = std::stoi(argv[++i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    g_found.store(false);
    uint64_t total_nodes = 0;
    uint64_t total_complete = 0;
    uint64_t total_pow2_free = 0;
    size_t total_worklist = 0;

    std::vector<int> cases;
    if (only_case > 0) cases.push_back(only_case);
    else cases = {1, 2};

    for (int cid : cases) {
        if (g_found.load()) break;
        G5State init = make_case_state(n, cid);
        std::vector<G5State> worklist;
        Stats prep_stats;
        dfs_g5(init, relax, prep_stats, split_u, &worklist);
        total_worklist += worklist.size();
        if (shard_idx == 0) {
            total_nodes += prep_stats.nodes;
            total_complete += prep_stats.complete_graphs;
            total_pow2_free += prep_stats.pow2_free_near2;
        }

        if (!g_found.load()) {
            #pragma omp parallel reduction(+:total_nodes, total_complete, total_pow2_free)
            {
                Stats local_stats;
                #pragma omp for schedule(dynamic, 1)
                for (size_t i = shard_idx; i < worklist.size(); i += shard_total) {
                    if (g_found.load(std::memory_order_relaxed)) continue;
                    G5State st = worklist[i];
                    dfs_g5(st, relax, local_stats, 999, nullptr);
                }
                total_nodes += local_stats.nodes;
                total_complete += local_stats.complete_graphs;
                total_pow2_free += local_stats.pow2_free_near2;
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "FRONTIER_A_G5_V2 n=" << n
              << " case=" << only_case
              << " shard=" << shard_idx << "/" << shard_total
              << " relax=" << (relax ? 1 : 0)
              << " status=" << (g_found.load() ? "SAT" : "UNSAT")
              << " wall_sec=" << secs
              << " worklist=" << total_worklist
              << " nodes=" << total_nodes
              << " complete_graphs=" << total_complete
              << " pow2_free_near2=" << total_pow2_free
              << " threads=" << omp_get_max_threads()
              << std::endl;

    if (g_found.load()) {
        std::cout << "WITNESS_W=" << g_witness.w_vert << " EDGES:";
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (g_witness.adj[u] & (1ULL << v))
                    std::cout << " (" << u << "," << v << ")";
        std::cout << std::endl;
    }
    return 0;
}
