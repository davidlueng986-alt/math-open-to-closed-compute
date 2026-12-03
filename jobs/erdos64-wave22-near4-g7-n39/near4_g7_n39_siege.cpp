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
    int eff_max_def;
    int def_used;
    int first_unused;
    int open_used;
    u64 adj[64];
    u64 banned[64];
    uint8_t deg[64];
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
    if (rem == 3) {
        u64 t_nbrs = adj[target] & ~vis;
        if (!t_nbrs) return false;
        while (cand) {
            int nxt = std::countr_zero(cand);
            cand &= cand - 1;
            if ((adj[nxt] & t_nbrs & ~(1ULL << nxt)) != 0) return true;
        }
        return false;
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

struct EdgeUndo {
    int u, v;
    int prev_first_unused;
    int prev_open_used;
    u64 prev_open_mask;
};

static inline EdgeUndo add_edge_inplace(GraphState& st, int u, int v) {
    EdgeUndo undo{u, v, st.first_unused, st.open_used, st.open_mask};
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
    return undo;
}

static inline void remove_edge_inplace(GraphState& st, const EdgeUndo& undo) {
    st.adj[undo.u] &= ~(1ULL << undo.v);
    st.adj[undo.v] &= ~(1ULL << undo.u);
    st.deg[undo.u]--;
    st.deg[undo.v]--;
    st.first_unused = undo.prev_first_unused;
    st.open_used = undo.prev_open_used;
    st.open_mask = undo.prev_open_mask;
}

static inline void add_edge_state(GraphState& st, int u, int v) {
    (void)add_edge_inplace(st, u, v);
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

    if (!has_unused) {
        int rem_slots = 0;
        bool any_can_d2 = false;
        u64 m0 = used_open;
        while (m0) {
            int u = std::countr_zero(m0);
            m0 &= m0 - 1;
            rem_slots += (3 - st.deg[u]);
            if (st.deg[u] <= 2 && ((st.adj[u] & st.closed_d2) == 0)) {
                any_can_d2 = true;
            }
        }
        if (rem_slots & 1) {
            if (st.def_used >= st.eff_max_def || !any_can_d2) return -1;
        }
    }

    u64 b1_arr[64], b2_arr[64], b3_arr[64];
    u64 c8_bad[64];
    u64 c8_done[64];
    u64 mp = used_open;
    while (mp) {
        int u = std::countr_zero(mp);
        mp &= mp - 1;
        u64 b0 = (1ULL << u);
        u64 b1 = st.adj[u];
        u64 b2 = expand1(st.adj, b1) & ~(b0 | b1);
        u64 b3 = expand1(st.adj, b2) & ~(b0 | b1 | b2);
        b1_arr[u] = b1;
        b2_arr[u] = b2;
        b3_arr[u] = b3;
        c8_bad[u] = 0;
        c8_done[u] = 0;
    }

    int rem_unused = st.n - st.first_unused;
    u64 m = used_open;
    while (m) {
        int u = std::countr_zero(m);
        m &= m - 1;
        u64 b0 = (1ULL << u);
        u64 b1 = b1_arr[u];
        u64 b2 = b2_arr[u];
        u64 b3 = b3_arr[u];
        u64 b0123 = b0 | b1 | b2 | b3;
        u64 b4 = expand1(st.adj, b3) & ~b0123;
        u64 b01234 = b0123 | b4;
        u64 b5 = expand1(st.adj, b4) & ~b01234;
        u64 forb = b01234 | b5 | st.banned[u];
        u64 raw_cands = used_open & ~forb;
        bool can_d2 = (st.deg[u] == 2) && (st.def_used < st.eff_max_def) && ((b1 & st.closed_d2) == 0);

        u64 cands = raw_cands;
        if (g_relax <= 1 && raw_cands) {
            cands &= ~c8_bad[u];
            u64 unchecked = cands & ~c8_done[u];
            if (unchecked) {
                u64 u34 = b3 | b4;
                u64 cm = unchecked;
                while (cm) {
                    int v = std::countr_zero(cm);
                    cm &= cm - 1;
                    bool bad = false;
                    if (u34 & b3_arr[v]) {
                        u64 vis = (1ULL << u) | (1ULL << v);
                        bad = has_simple_path_dfs(st.adj, u, v, 7, vis);
                    }
                    c8_done[v] |= (1ULL << u);
                    if (bad) {
                        c8_bad[v] |= (1ULL << u);
                        cands &= ~(1ULL << v);
                    }
                }
            }
        }

        int deg_need_min = (can_d2 ? 0 : (3 - st.deg[u]));
        if (st.deg[u] < 2) deg_need_min = 2 - st.deg[u];
        int max_possible = std::popcount(cands) + (has_unused ? rem_unused : 0);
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

static void dfs_search(GraphState& st, LocalStats& stats, int split_depth, std::vector<GraphState>* worklist) {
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
        st.closed_d2 |= (1ULL << u);
        st.def_used++;
        st.open_mask &= ~(1ULL << u);
        st.open_used--;
        dfs_search(st, stats, next_split, worklist);
        st.closed_d2 &= ~(1ULL << u);
        st.def_used--;
        st.open_mask |= (1ULL << u);
        st.open_used++;
        if (g_found.load(std::memory_order_relaxed)) return;
    }

    u64 newly_banned = 0;
    u64 m = used_cands;
    while (m) {
        int v = std::countr_zero(m);
        m &= m - 1;
        EdgeUndo undo = add_edge_inplace(st, u, v);
        dfs_search(st, stats, next_split, worklist);
        remove_edge_inplace(st, undo);
        if (g_found.load(std::memory_order_relaxed)) break;
        st.banned[u] |= (1ULL << v);
        st.banned[v] |= (1ULL << u);
        newly_banned |= (1ULL << v);
    }

    if (can_unused && !g_found.load(std::memory_order_relaxed)) {
        EdgeUndo undo = add_edge_inplace(st, u, st.first_unused);
        dfs_search(st, stats, next_split, worklist);
        remove_edge_inplace(st, undo);
    }

    if (newly_banned) {
        st.banned[u] &= ~newly_banned;
        u64 ub = newly_banned;
        while (ub) {
            int v = std::countr_zero(ub);
            ub &= ub - 1;
            st.banned[v] &= ~(1ULL << u);
        }
    }
}

static GraphState make_root_g7(int n, int max_def, int c1, int c2, int c3) {
    GraphState st{};
    st.n = n;
    st.max_def = max_def;
    st.eff_max_def = ((max_def & 1) == (n & 1)) ? max_def : (max_def - 1);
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

static std::vector<GraphState> build_canonical_roots(int n, int max_def) {
    std::vector<GraphState> roots;
    int eff_def = ((max_def & 1) == (n & 1)) ? max_def : (max_def - 1);
    // Exact Moore-tree Pigeonhole Theorem:
    // Every w in D2 has |B2(w)| <= 1 + 2 + 4 = 7 (since D2 is independent).
    // Hence |union_{w in D2} B2(w)| <= 7 * eff_def.
    // Whenever n > 7 * eff_def and n >= 22, there exists v0 with dist(v0, D2) >= 3,
    // so B3(v0) is a complete cubic radius-3 tree on 1 + 3 + 6 + 12 = 22 vertices.
    if (n > 7 * eff_def && n >= 22) {
        GraphState base = make_root_g7(n, max_def, 0, 0, 0);

        // Class A: at least one edge inside L3 = {10..21}.
        // By Aut(B3(v0)) transitivity on cross-subtree leaf pairs, WLOG (10, 14) exists.
        GraphState r1 = base;
        add_edge_state(r1, 10, 14);

        // Subcase A-both3: neither 10 nor 14 is in D2 (both have degree 3).
        {
            // Subcase A-both3-S3: at least one of {10, 14} connects to Subtree 3 ({18..21}).
            // By Subtree 1 <-> Subtree 2 swap, WLOG 10 connects to Subtree 3;
            // by Aut(Subtree 3), WLOG (10, 18).
            GraphState r1b = r1;
            add_edge_state(r1b, 10, 18);
            // For 14's 3rd edge: 18 gives C3, 19 gives C5 (14-10-18-8-19);
            // inside B3(v0), only {20, 21} are legal and they are symmetric.
            {
                GraphState r1b_20 = r1b;
                add_edge_state(r1b_20, 14, 20);
                roots.push_back(r1b_20);
            }
            if (n > 22) {
                GraphState r1b_22 = r1b;
                for (int v : {20, 21}) {
                    r1b_22.banned[14] |= (1ULL << v);
                    r1b_22.banned[v] |= (1ULL << 14);
                }
                add_edge_state(r1b_22, 14, 22);
                roots.push_back(r1b_22);
            }

            // Subcase A-both3-out: neither 10 nor 14 connects to Subtree 3 ({18..21}).
            // Both connect to distinct external vertices (22 and 23, since 10-14-22 is C3).
            if (n > 23) {
                GraphState r1c = r1;
                for (int v = 18; v <= 21; ++v) {
                    r1c.banned[10] |= (1ULL << v);
                    r1c.banned[v] |= (1ULL << 10);
                    r1c.banned[14] |= (1ULL << v);
                    r1c.banned[v] |= (1ULL << 14);
                }
                add_edge_state(r1c, 10, 22);
                add_edge_state(r1c, 14, 23);
                roots.push_back(r1c);
            }
        }

        // Subcase A-d2: exactly one of {10, 14} is in D2 (possible only if eff_def >= 1).
        // By Subtree 1 <-> Subtree 2 swap, WLOG 10 in D2 and deg(14) = 3.
        if (eff_def >= 1) {
            GraphState r1a = r1;
            r1a.closed_d2 |= (1ULL << 10);
            r1a.def_used++;
            r1a.open_mask &= ~(1ULL << 10);
            r1a.open_used--;
            // 14's 3rd edge goes either to Subtree 3 (WLOG 18) or outside B3(v0) (WLOG 22).
            {
                GraphState r1a_18 = r1a;
                add_edge_state(r1a_18, 14, 18);
                roots.push_back(r1a_18);
            }
            if (n > 22) {
                GraphState r1a_22 = r1a;
                for (int v = 18; v <= 21; ++v) {
                    r1a_22.banned[14] |= (1ULL << v);
                    r1a_22.banned[v] |= (1ULL << 14);
                }
                add_edge_state(r1a_22, 14, 22);
                roots.push_back(r1a_22);
            }
        }

        // Class B: ZERO leaf-to-leaf edges inside L3 = {10..21} (L3 is an independent set).
        if (n > 22) {
            GraphState r2 = base;
            for (int u = 10; u <= 21; ++u) {
                for (int v = u + 1; v <= 21; ++v) {
                    r2.banned[u] |= (1ULL << v);
                    r2.banned[v] |= (1ULL << u);
                }
            }
            add_edge_state(r2, 10, 22);
            roots.push_back(r2);
        }
    } else {
        for (int c1 = 0; c1 <= 2; ++c1) {
            for (int c2 = 0; c2 <= c1; ++c2) {
                for (int c3 = 0; c3 <= c2; ++c3) {
                    int k2 = c1 + c2 + c3;
                    if (k2 <= eff_def && 22 - k2 <= n) {
                        roots.push_back(make_root_g7(n, max_def, c1, c2, c3));
                    }
                }
            }
        }
    }
    return roots;
}

int main(int argc, char** argv) {
    int n = 39;
    int max_def = 4;
    int split_depth = 12;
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

    std::vector<GraphState> roots = build_canonical_roots(n, max_def);
    std::vector<GraphState> worklist;
    LocalStats pre_stats;
    for (auto& r : roots) {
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
                GraphState st = worklist[i];
                dfs_search(st, ls, -1, nullptr);
            }
            total_nodes += ls.nodes;
            total_complete += ls.complete;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double wall = std::chrono::duration<double>(t1 - t0).count();

    int eff_def = ((max_def & 1) == (n & 1)) ? max_def : (max_def - 1);
    std::cout << "NEAR4_G7_W22 n=" << n
              << " def<=" << max_def
              << " eff_def<=" << eff_def
              << " shard=" << shard_idx << "/" << shard_total
              << " relax=" << g_relax
              << " status=" << (g_found.load() ? "SAT" : "UNSAT")
              << " wall_sec=" << wall
              << " roots=" << roots.size()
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
