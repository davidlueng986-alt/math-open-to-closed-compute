#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <string>
#include <vector>

using u64 = uint64_t;

struct GraphState {
    int n;
    int max_def;
    int def_used;
    int first_unused;
    int open_used;
    u64 adj[64];
    u64 banned[64];
    int deg[64];
    u64 closed_d2;
    u64 open_mask;
};

static inline u64 expand1(const u64* adj, u64 frontier) {
    u64 res = 0;
    while (frontier) {
        int v = std::countr_zero(frontier);
        frontier &= frontier - 1;
        res |= adj[v];
    }
    return res;
}

static bool has_simple_path_dfs(const u64* adj, int curr, int target, int rem, u64 vis) {
    if (rem == 1) {
        return (adj[curr] >> target) & 1ULL;
    }
    u64 cand = adj[curr] & ~vis;
    if (rem == 2) {
        return (cand & adj[target]) != 0;
    }
    while (cand) {
        int nxt = std::countr_zero(cand);
        cand &= cand - 1;
        if (has_simple_path_dfs(adj, nxt, target, rem - 1, vis | (1ULL << nxt))) {
            return true;
        }
    }
    return false;
}

static bool has_cycle_of_len(const u64* adj, int n, int L) {
    if (L > n) return false;
    u64 lower_mask = 0;
    for (int u = 0; u < n; ++u) {
        lower_mask |= (1ULL << u);
        u64 nbrs = adj[u] & ~lower_mask;
        while (nbrs) {
            int v = std::countr_zero(nbrs);
            nbrs &= nbrs - 1;
            u64 vis = lower_mask | (1ULL << v);
            if (has_simple_path_dfs(adj, v, u, L - 1, vis)) {
                return true;
            }
        }
    }
    return false;
}

static bool verify_witness(const GraphState& st, int relax_level) {
    int n = st.n;
    int d2_cnt = 0;
    u64 d2_mask = 0;
    for (int i = 0; i < n; ++i) {
        int d = std::popcount(st.adj[i]);
        if (d < 2 || d > 3) return false;
        if (d == 2) { d2_cnt++; d2_mask |= (1ULL << i); }
        if ((st.adj[i] >> i) & 1ULL) return false;
        for (int j = 0; j < n; ++j) {
            if (((st.adj[i] >> j) & 1ULL) != ((st.adj[j] >> i) & 1ULL)) return false;
        }
    }
    if (d2_cnt > st.max_def) return false;
    for (int i = 0; i < n; ++i) {
        if ((d2_mask >> i) & 1ULL) {
            if (st.adj[i] & d2_mask) return false;
        }
    }
    u64 vis = 1ULL, front = 1ULL;
    while (front) {
        u64 nxt = expand1(st.adj, front) & ~vis;
        vis |= nxt;
        front = nxt;
    }
    if (std::popcount(vis) != n) return false;
    for (int L : {3, 4, 5, 6}) {
        if (has_cycle_of_len(st.adj, n, L)) return false;
    }
    if (relax_level <= 1 && has_cycle_of_len(st.adj, n, 8)) return false;
    if (relax_level == 0) {
        if (has_cycle_of_len(st.adj, n, 16)) return false;
        if (n >= 32 && has_cycle_of_len(st.adj, n, 32)) return false;
    }
    return true;
}

static inline void add_edge_state(GraphState& st, int u, int v) {
    st.adj[u] |= (1ULL << v);
    st.adj[v] |= (1ULL << u);
    if (st.deg[u] == 0 && u == st.first_unused) {
        st.first_unused++;
        st.open_used++;
    }
    if (st.deg[v] == 0 && v == st.first_unused) {
        st.first_unused++;
        st.open_used++;
    }
    st.deg[u]++;
    st.deg[v]++;
    if (st.deg[u] == 3) {
        st.open_mask &= ~(1ULL << u);
        st.open_used--;
    }
    if (st.deg[v] == 3) {
        st.open_mask &= ~(1ULL << v);
        st.open_used--;
    }
}

static std::atomic<bool> g_found{false};
static std::mutex g_mtx;
static GraphState g_witness;
static int g_relax = 0;

struct LocalStats {
    uint64_t nodes = 0;
    uint64_t complete = 0;
};

static int pick_mrv(const GraphState& st, u64& out_used_cands, bool& out_can_d2, bool& out_can_unused) {
    u64 used_open = st.open_mask & ((st.first_unused == 64) ? ~0ULL : ((1ULL << st.first_unused) - 1ULL));
    if (used_open == 0) return -2;

    bool has_unused = (st.first_unused < st.n);
    int best_u = -1;
    int best_score = 1000;
    u64 best_cands = 0;
    bool best_d2 = false;
    bool best_unused = false;

    if (!has_unused && st.def_used == st.max_def) {
        int rem_slots = 0;
        u64 m0 = used_open;
        while (m0) {
            int u = std::countr_zero(m0);
            m0 &= m0 - 1;
            rem_slots += (3 - st.deg[u]);
        }
        if (rem_slots & 1) return -1;
    }

    u64 m = used_open;
    while (m) {
        int u = std::countr_zero(m);
        m &= m - 1;
        u64 b0 = (1ULL << u);
        u64 b1 = st.adj[u];
        u64 b2 = expand1(st.adj, b1) & ~(b0 | b1);
        u64 b3 = expand1(st.adj, b2) & ~(b0 | b1 | b2);
        u64 b4 = expand1(st.adj, b3) & ~(b0 | b1 | b2 | b3);
        u64 b5 = expand1(st.adj, b4) & ~(b0 | b1 | b2 | b3 | b4);
        u64 forb = b0 | b1 | b2 | b3 | b4 | b5 | st.banned[u];
        u64 raw_cands = used_open & ~forb;
        bool can_d2 = (st.deg[u] == 2) && (st.def_used < st.max_def) && ((b1 & st.closed_d2) == 0);

        u64 cands = raw_cands;
        if (g_relax <= 1 && raw_cands) {
            u64 w1 = b1;
            u64 w2 = expand1(st.adj, w1);
            u64 w3 = expand1(st.adj, w2);
            u64 w4 = expand1(st.adj, w3);
            u64 filtered = 0;
            u64 cm = raw_cands;
            while (cm) {
                int v = std::countr_zero(cm);
                cm &= cm - 1;
                u64 v1 = st.adj[v];
                u64 v2 = expand1(st.adj, v1);
                u64 v3 = expand1(st.adj, v2);
                bool bad = false;
                if (w4 & v3) {
                    u64 vis = (1ULL << u) | (1ULL << v);
                    bad = has_simple_path_dfs(st.adj, u, v, 7, vis);
                }
                if (!bad) filtered |= (1ULL << v);
            }
            cands = filtered;
        }

        int deg_need_min = (can_d2 ? 0 : (3 - st.deg[u]));
        if (st.deg[u] < 2) deg_need_min = 2 - st.deg[u];
        int max_possible = std::popcount(cands) + (has_unused ? (st.n - st.first_unused) : 0);
        if (max_possible < deg_need_min) return -1;

        int score = std::popcount(cands) + (can_d2 ? 1 : 0) + (has_unused ? 1 : 0);
        if (score == 0) return -1;
        if (score < best_score) {
            best_score = score;
            best_u = u;
            best_cands = cands;
            best_d2 = can_d2;
            best_unused = has_unused;
            if (score == 1) break;
        }
    }
    out_used_cands = best_cands;
    out_can_d2 = best_d2;
    out_can_unused = best_unused;
    return best_u;
}

static void dfs_search(GraphState st, LocalStats& stats, int split_depth, std::vector<GraphState>* worklist) {
    if (g_found.load(std::memory_order_relaxed)) return;
    stats.nodes++;

    if (st.open_mask == 0) {
        if (st.first_unused < st.n) return;
        stats.complete++;
        bool ok = true;
        if (g_relax == 0) {
            if (has_cycle_of_len(st.adj, st.n, 16)) ok = false;
            if (ok && st.n >= 32 && has_cycle_of_len(st.adj, st.n, 32)) ok = false;
        }
        if (ok) {
            if (verify_witness(st, g_relax)) {
                bool expected = false;
                if (g_found.compare_exchange_strong(expected, true)) {
                    std::lock_guard<std::mutex> lk(g_mtx);
                    g_witness = st;
                }
            }
        }
        return;
    }

    if (st.open_used == 0) return;

    if (split_depth == 0 && worklist != nullptr) {
        worklist->push_back(st);
        return;
    }

    u64 used_cands = 0;
    bool can_d2 = false;
    bool can_unused = false;
    int u = pick_mrv(st, used_cands, can_d2, can_unused);
    if (u < 0) return;

    int next_split = (split_depth > 0) ? (split_depth - 1) : -1;

    if (can_d2) {
        GraphState nxt = st;
        nxt.closed_d2 |= (1ULL << u);
        nxt.def_used++;
        nxt.open_mask &= ~(1ULL << u);
        nxt.open_used--;
        dfs_search(nxt, stats, next_split, worklist);
        if (g_found.load(std::memory_order_relaxed)) return;
    }

    u64 m = used_cands;
    while (m) {
        int v = std::countr_zero(m);
        m &= m - 1;
        GraphState nxt = st;
        add_edge_state(nxt, u, v);
        dfs_search(nxt, stats, next_split, worklist);
        if (g_found.load(std::memory_order_relaxed)) return;
        st.banned[u] |= (1ULL << v);
        st.banned[v] |= (1ULL << u);
    }

    if (can_unused) {
        GraphState nxt = st;
        add_edge_state(nxt, u, st.first_unused);
        dfs_search(nxt, stats, next_split, worklist);
    }
}

static GraphState make_root_g7(int n, int max_def, int c1, int c2, int c3) {
    GraphState st{};
    st.n = n;
    st.max_def = max_def;
    st.def_used = 0;
    st.first_unused = 1;
    st.open_used = 1;
    st.closed_d2 = 0;
    st.open_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    add_edge_state(st, 0, 1);
    add_edge_state(st, 0, 2);
    add_edge_state(st, 0, 3);
    int l2[3][2];
    for (int b = 0; b < 3; ++b) {
        l2[b][0] = st.first_unused;
        add_edge_state(st, b + 1, l2[b][0]);
        l2[b][1] = st.first_unused;
        add_edge_state(st, b + 1, l2[b][1]);
    }
    int cs[3] = {c1, c2, c3};
    for (int b = 0; b < 3; ++b) {
        for (int j = 0; j < 2; ++j) {
            int w = l2[b][j];
            if (j < cs[b]) {
                add_edge_state(st, w, st.first_unused);
                st.closed_d2 |= (1ULL << w);
                st.def_used++;
                st.open_mask &= ~(1ULL << w);
                st.open_used--;
            } else {
                add_edge_state(st, w, st.first_unused);
                add_edge_state(st, w, st.first_unused);
            }
        }
    }
    return st;
}

int main(int argc, char** argv) {
    int n = 24;
    int max_def = 4;
    int split_depth = 8;
    int shard_idx = 0;
    int shard_total = 1;
    g_relax = 0;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--def" && i + 1 < argc) max_def = std::stoi(argv[++i]);
        else if (a == "--split" && i + 1 < argc) split_depth = std::stoi(argv[++i]);
        else if (a == "--shard-idx" && i + 1 < argc) shard_idx = std::stoi(argv[++i]);
        else if (a == "--shard-total" && i + 1 < argc) shard_total = std::stoi(argv[++i]);
        else if (a == "--relax" && i + 1 < argc) g_relax = std::stoi(argv[++i]);
        else if (a == "--relax") g_relax = 1;
    }

    auto t0 = std::chrono::steady_clock::now();

    std::vector<GraphState> roots;
    if (n >= 29 && max_def <= 4) {
        GraphState base = make_root_g7(n, max_def, 0, 0, 0);
        {
            GraphState r1 = base;
            add_edge_state(r1, 10, 14);
            roots.push_back(r1);
        }
        if (n > 22) {
            GraphState r2 = base;
            for (int v = 14; v <= 21; ++v) {
                r2.banned[10] |= (1ULL << v);
                r2.banned[v] |= (1ULL << 10);
            }
            add_edge_state(r2, 10, 22);
            roots.push_back(r2);
        }
    } else {
        for (int c1 = 0; c1 <= 2; ++c1) {
            for (int c2 = 0; c2 <= c1; ++c2) {
                for (int c3 = 0; c3 <= c2; ++c3) {
                    int k2 = c1 + c2 + c3;
                    if (k2 <= max_def && 22 - k2 <= n) {
                        roots.push_back(make_root_g7(n, max_def, c1, c2, c3));
                    }
                }
            }
        }
    }

    std::vector<GraphState> worklist;
    LocalStats pre_stats;
    for (const auto& r : roots) {
        dfs_search(r, pre_stats, split_depth, &worklist);
    }

    uint64_t total_nodes = pre_stats.nodes;
    uint64_t total_complete = pre_stats.complete;

    if (!g_found.load()) {
        int W = static_cast<int>(worklist.size());
        #pragma omp parallel reduction(+:total_nodes, total_complete)
        {
            LocalStats ls;
            #pragma omp for schedule(dynamic, 1)
            for (int i = shard_idx; i < W; i += shard_total) {
                if (g_found.load(std::memory_order_relaxed)) continue;
                dfs_search(worklist[i], ls, -1, nullptr);
            }
            total_nodes += ls.nodes;
            total_complete += ls.complete;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double wall = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "NEAR4_G7 n=" << n
              << " def<=" << max_def
              << " shard=" << shard_idx << "/" << shard_total
              << " relax=" << g_relax
              << " status=" << (g_found.load() ? "SAT" : "UNSAT")
              << " wall_sec=" << wall
              << " worklist=" << worklist.size()
              << " nodes=" << total_nodes
              << " complete_graphs=" << total_complete
              << " threads=" << omp_get_max_threads()
              << "\n";

    if (g_found.load()) {
        std::cout << "WITNESS_EDGES:";
        for (int u = 0; u < g_witness.n; ++u) {
            for (int v = u + 1; v < g_witness.n; ++v) {
                if ((g_witness.adj[u] >> v) & 1ULL) {
                    std::cout << " (" << u << "," << v << ")";
                }
            }
        }
        std::cout << "\n";
    }
    return 0;
}
