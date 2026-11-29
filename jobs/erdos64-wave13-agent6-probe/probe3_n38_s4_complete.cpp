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

// Exact Shard-4 completion binary for g >= 7 EG2-CORE (Near2) at n = 38.
// Identical DFS & worklist generation to probe3_move7b_n36_n38_frontier.cpp,
// plus --sub-split to load-balance heavy Shard-4 subtrees across all 4 cores.

static constexpr int MAXN = 44;

struct G7State {
    int n, w_vert, free_start, case_id;
    uint64_t adj[MAXN];
    uint8_t deg[MAXN], target[MAXN];
    int max_used, cur_u, last_v;
};

static inline uint64_t expand_nbrs(const uint64_t* adj, uint64_t mask) {
    uint64_t out = 0;
    while (mask) { int x = __builtin_ctzll(mask); mask &= mask - 1; out |= adj[x]; }
    return out;
}

static inline bool has_c8_via_bitsets_g7(const uint64_t* adj, uint64_t u4, int v) {
    uint64_t v1 = adj[v]; if (!v1) return false;
    uint64_t v2 = expand_nbrs(adj, v1) & ~(1ULL << v); if (!v2) return false;
    uint64_t v3 = expand_nbrs(adj, v2) & ~v1;
    return (u4 & v3) != 0;
}

static bool has_simple_path_len(const uint64_t* adj, int src, int dst, int L, uint64_t visited) {
    if (L == 1) return (adj[src] & (1ULL << dst)) != 0;
    uint64_t nbrs = adj[src] & ~visited & ~(1ULL << dst);
    while (nbrs) {
        int nxt = __builtin_ctzll(nbrs); nbrs &= nbrs - 1;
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
                int v = __builtin_ctzll(nbrs); nbrs &= nbrs - 1;
                uint64_t visited = ((1ULL << u) - 1) | (1ULL << u) | (1ULL << v);
                uint64_t first = adj[v] & ~visited;
                while (first) {
                    int nxt = __builtin_ctzll(first); first &= first - 1;
                    if (has_simple_path_len(adj, nxt, u, L - 1, visited | (1ULL << nxt))) return true;
                }
            }
        }
    }
    return false;
}

struct Stats { uint64_t nodes = 0, complete_graphs = 0, witnesses = 0; };
static std::atomic<bool> g_found{false}, g_timeout{false};
static std::mutex g_mtx;
static G7State g_witness;
static double g_time_limit_sec = 0.0;
static std::chrono::steady_clock::time_point g_start_tp;

static void dfs_g7(G7State& st, Stats& stats, int split_u, std::vector<G7State>* worklist) {
    if (g_found.load(std::memory_order_relaxed) || g_timeout.load(std::memory_order_relaxed)) return;
    stats.nodes++;
    if (g_time_limit_sec > 0.0 && (stats.nodes & 0xFFFFF) == 0) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_start_tp).count();
        if (el >= g_time_limit_sec) { g_timeout.store(true, std::memory_order_relaxed); return; }
    }
    while (st.cur_u < st.n && st.deg[st.cur_u] == st.target[st.cur_u]) {
        st.cur_u++; st.last_v = st.cur_u;
        if (st.cur_u > st.max_used) st.max_used = st.cur_u;
    }
    if (st.cur_u == st.n) {
        stats.complete_graphs++;
        if (!has_pow2_cycle_G(st.adj, st.n)) {
            stats.witnesses++;
            if (!g_found.exchange(true)) { std::lock_guard<std::mutex> lk(g_mtx); g_witness = st; }
        }
        return;
    }
    if (worklist != nullptr && st.cur_u >= split_u) { worklist->push_back(st); return; }

    int u = st.cur_u, need = st.target[u] - st.deg[u];
    uint64_t u0 = 1ULL << u;
    uint64_t u1 = st.adj[u];
    uint64_t u2 = expand_nbrs(st.adj, u1) & ~u0;
    uint64_t u3 = expand_nbrs(st.adj, u2) & ~u1;
    uint64_t u4 = expand_nbrs(st.adj, u3) & ~u2;
    uint64_t u5 = expand_nbrs(st.adj, u4) & ~u3;
    uint64_t forbid_le6 = u0 | u1 | u2 | u3 | u4 | u5;
    int max_v = std::min(st.n - 1, std::max(st.free_start - 1, st.max_used + 1));

    int cands[MAXN], n_cands = 0, total_avail = 0;
    for (int v = st.last_v + 1; v < st.n; ++v) {
        if (st.deg[v] < st.target[v] && !(forbid_le6 & (1ULL << v))) {
            if (has_c8_via_bitsets_g7(st.adj, u4, v)) continue;
            total_avail++;
            if (v <= max_v) cands[n_cands++] = v;
        }
    }
    if (total_avail < need) return;

    int saved_cur_u = st.cur_u, saved_last_v = st.last_v, saved_max_used = st.max_used;
    for (int idx = 0; idx < n_cands; ++idx) {
        int v = cands[idx];
        st.adj[u] |= (1ULL << v); st.adj[v] |= (1ULL << u);
        st.deg[u]++; st.deg[v]++;
        if (v > st.max_used) st.max_used = v;
        st.last_v = v;
        dfs_g7(st, stats, split_u, worklist);
        st.adj[u] &= ~(1ULL << v); st.adj[v] &= ~(1ULL << u);
        st.deg[u]--; st.deg[v]--;
        st.max_used = saved_max_used; st.cur_u = saved_cur_u; st.last_v = saved_last_v;
        if (g_found.load(std::memory_order_relaxed) || g_timeout.load(std::memory_order_relaxed)) return;
    }
}

static void add_fixed(G7State& st, int u, int v) {
    st.adj[u] |= (1ULL << v); st.adj[v] |= (1ULL << u); st.deg[u]++; st.deg[v]++;
}

static G7State make_case_state(int n, int case_id) {
    G7State st{}; st.n = n; st.case_id = case_id;
    for (int i = 0; i < n; ++i) st.target[i] = 3;
    st.target[0] = 2;
    add_fixed(st, 0, 1); add_fixed(st, 0, 2);
    add_fixed(st, 1, 3); add_fixed(st, 1, 4);
    add_fixed(st, 2, 5); add_fixed(st, 2, 6);
    if (case_id == 1) {
        st.w_vert = 3; st.target[3] = 2;
        add_fixed(st, 3, 7); add_fixed(st, 4, 8); add_fixed(st, 4, 9);
        add_fixed(st, 5, 10); add_fixed(st, 5, 11); add_fixed(st, 6, 12); add_fixed(st, 6, 13);
        st.free_start = 14; st.max_used = 13; st.cur_u = 7; st.last_v = 7;
    } else if (case_id == 2) {
        st.w_vert = 7; st.target[7] = 2;
        add_fixed(st, 3, 7); add_fixed(st, 3, 8); add_fixed(st, 4, 9); add_fixed(st, 4, 10);
        add_fixed(st, 5, 11); add_fixed(st, 5, 12); add_fixed(st, 6, 13); add_fixed(st, 6, 14);
        st.free_start = 15; st.max_used = 14; st.cur_u = 7; st.last_v = 7;
    } else {
        st.w_vert = 15; st.target[15] = 2;
        add_fixed(st, 3, 7); add_fixed(st, 3, 8); add_fixed(st, 4, 9); add_fixed(st, 4, 10);
        add_fixed(st, 5, 11); add_fixed(st, 5, 12); add_fixed(st, 6, 13); add_fixed(st, 6, 14);
        st.free_start = 16; st.max_used = 15; st.cur_u = 7; st.last_v = 7;
    }
    return st;
}

int main(int argc, char** argv) {
    int n = 38, split_u = 13, sub_split = 16, shard_idx = 4, shard_total = 8;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--split" && i + 1 < argc) split_u = std::stoi(argv[++i]);
        else if (a == "--sub-split" && i + 1 < argc) sub_split = std::stoi(argv[++i]);
        else if (a == "--shard-idx" && i + 1 < argc) shard_idx = std::stoi(argv[++i]);
        else if (a == "--shard-total" && i + 1 < argc) shard_total = std::stoi(argv[++i]);
        else if (a == "--time-limit" && i + 1 < argc) g_time_limit_sec = std::stod(argv[++i]);
    }
    g_start_tp = std::chrono::steady_clock::now();
    uint64_t total_nodes = 0, total_complete = 0;

    std::vector<G7State> all_work;
    for (int cid : {1, 2, 3}) {
        G7State init = make_case_state(n, cid);
        Stats prep;
        dfs_g7(init, prep, split_u, &all_work);
    }

    // Expand ONLY shard_idx items to sub_split for 4-core load balance
    std::vector<G7State> sub_work;
    Stats sub_prep;
    size_t orig_shard_items = 0;
    for (size_t i = shard_idx; i < all_work.size(); i += shard_total) {
        orig_shard_items++;
        G7State st = all_work[i];
        dfs_g7(st, sub_prep, sub_split, &sub_work);
    }
    total_nodes += sub_prep.nodes;
    total_complete += sub_prep.complete_graphs;

    std::atomic<size_t> done_cnt{0};
    #pragma omp parallel reduction(+:total_nodes, total_complete)
    {
        Stats local;
        #pragma omp for schedule(dynamic, 1)
        for (size_t i = 0; i < sub_work.size(); ++i) {
            if (g_found.load(std::memory_order_relaxed) || g_timeout.load(std::memory_order_relaxed)) continue;
            G7State st = sub_work[i];
            dfs_g7(st, local, 999, nullptr);
            if (!g_timeout.load(std::memory_order_relaxed)) done_cnt.fetch_add(1, std::memory_order_relaxed);
        }
        total_nodes += local.nodes;
        total_complete += local.complete_graphs;
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_start_tp).count();
    std::string status = g_found.load() ? "SAT" : (g_timeout.load() ? "TIMEOUT_PARTIAL" : "UNSAT");
    std::cout << "PROBE3_G7_S4_COMPLETE n=" << n
              << " shard=" << shard_idx << "/" << shard_total
              << " orig_items=" << orig_shard_items
              << " sub_worklist=" << sub_work.size()
              << " sub_done=" << done_cnt.load() << "/" << sub_work.size()
              << " status=" << status
              << " wall_sec=" << secs
              << " nodes=" << total_nodes
              << " complete_graphs=" << total_complete
              << " threads=" << omp_get_max_threads()
              << std::endl;
    return 0;
}
