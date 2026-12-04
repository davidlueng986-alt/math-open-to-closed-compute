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
    int num_edges;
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

static bool has_simple_path_pruned(const u64* adj, int curr, int target, int rem, u64 vis, const u64* reach_t) {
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
    cand &= reach_t[rem - 1];
    while (cand) {
        int nxt = std::countr_zero(cand);
        cand &= cand - 1;
        if (has_simple_path_pruned(adj, nxt, target, rem - 1, vis | (1ULL << nxt), reach_t)) {
            return true;
        }
    }
    return false;
}

// Exact check: does adding edge (u, v) to adj create a C_16?
// Equivalent to: does adj contain a simple path of length 15 between u and v?
// reach_v[k] = exact set of vertices at distance <= k from v in G \ {u}.
static inline bool closes_c16(const u64* adj, int u, int v) {
    u64 reach_v[15];
    reach_v[0] = (1ULL << v);
    u64 seen = reach_v[0] | (1ULL << u);
    u64 front = reach_v[0];
    for (int k = 1; k <= 14; ++k) {
        if (front) {
            front = expand1(adj, front) & ~seen;
            seen |= front;
        }
        reach_v[k] = reach_v[k - 1] | front;
    }
    if ((adj[u] & reach_v[14]) == 0) return false;
    u64 vis = (1ULL << u) | (1ULL << v);
    return has_simple_path_pruned(adj, u, v, 15, vis, reach_v);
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
    st.num_edges++;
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
    st.num_edges--;
    st.first_unused = undo.prev_first_unused;
    st.open_used = undo.prev_open_used;
    st.open_mask = undo.prev_open_mask;
}

static inline void add_edge_state(GraphState& st, int u, int v) {
    (void)add_edge_inplace(st, u, v);
}

static inline void ban_pair(GraphState& st, int u, int v) {
    st.banned[u] |= (1ULL << v);
    st.banned[v] |= (1ULL << u);
}

static std::atomic<bool> g_found{false};
static std::mutex g_mtx;
static GraphState g_witness;
static int g_relax = 0;

struct LocalStats {
    uint64_t nodes = 0;
    uint64_t complete = 0;
    uint64_t c16_pruned = 0;
};

// Exact MRV selection with:
// 1. O(1)-bitset dist(u,v) <= 5 check: (B_<=2(u) & B_<=3(v)) != 0
// 2. O(1)-bitset exact C_8 check (girth >= 7, dist >= 6): (N(B_3(u)) & B_3(v)) != 0
// 3. Exact forced-D2 independence & deficiency budget pruning when all vertices are used
// 4. Exact edge-capacity lower bound pruning when all vertices are used
static int pick_mrv(const GraphState& st, u64& out_used_cands, bool& out_can_d2, bool& out_can_unused) {
    u64 used_open = st.open_mask & ((st.first_unused == 64) ? ~0ULL : ((1ULL << st.first_unused) - 1ULL));
    if (used_open == 0) return -2;

    bool has_unused = (st.first_unused < st.n);
    int best_u = -1;
    int best_score = 1000;
    u64 best_cands = 0;
    bool best_d2 = false;
    bool best_unused = false;

    int rem_slots = 0;
    if (!has_unused) {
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

    int open_list[64];
    int num_open = 0;
    u64 b012[64], b0123[64], b3[64], e3[64];
    u64 mp = used_open;
    while (mp) {
        int u = std::countr_zero(mp);
        mp &= mp - 1;
        open_list[num_open++] = u;
        u64 b0 = (1ULL << u);
        u64 b1 = st.adj[u];
        u64 b2 = expand1(st.adj, b1) & ~(b0 | b1);
        u64 b012_u = b0 | b1 | b2;
        u64 b3_u = expand1(st.adj, b2) & ~b012_u;
        b012[u] = b012_u;
        b0123[u] = b012_u | b3_u;
        b3[u] = b3_u;
        if (g_relax <= 1) {
            e3[u] = expand1(st.adj, b3_u);
        }
    }

    u64 cands_arr[64];
    for (int i = 0; i < num_open; ++i) cands_arr[open_list[i]] = 0;

    for (int i = 0; i < num_open; ++i) {
        int u = open_list[i];
        u64 bu_012 = b012[u];
        u64 bu_e3 = (g_relax <= 1) ? e3[u] : 0ULL;
        u64 ban_u = st.banned[u];
        for (int j = i + 1; j < num_open; ++j) {
            int v = open_list[j];
            if ((ban_u >> v) & 1ULL) continue;
            // Exact dist(u,v) <= 5 equivalence:
            if (bu_012 & b0123[v]) continue;
            // Exact C_8 equivalence for girth >= 7 and dist(u,v) >= 6:
            if (g_relax <= 1 && (bu_e3 & b3[v])) continue;
            cands_arr[u] |= (1ULL << v);
            cands_arr[v] |= (1ULL << u);
        }
    }

    int rem_unused = st.n - st.first_unused;
    int def_left = st.eff_max_def - st.def_used;
    u64 forced_d2 = 0;
    int forced_d2_cnt = 0;
    int total_cand_deg = 0;

    for (int i = 0; i < num_open; ++i) {
        int u = open_list[i];
        u64 cands = cands_arr[u];
        int pc = std::popcount(cands);
        bool can_d2 = (st.deg[u] == 2) && (st.def_used < st.eff_max_def) && ((st.adj[u] & st.closed_d2) == 0);
        int deg_need_min = (can_d2 ? 0 : (3 - st.deg[u]));
        if (st.deg[u] < 2) deg_need_min = 2 - st.deg[u];
        int max_possible = pc + (has_unused ? rem_unused : 0);
        if (max_possible < deg_need_min) return -1;

        if (!has_unused) {
            total_cand_deg += pc;
            if (st.deg[u] + pc == 2) {
                if ((st.adj[u] & (st.closed_d2 | forced_d2)) != 0) return -1;
                forced_d2 |= (1ULL << u);
                forced_d2_cnt++;
                if (forced_d2_cnt > def_left) return -1;
            }
        }

        int score = pc + (can_d2 ? 1 : 0) + (has_unused ? 1 : 0);
        if (score == 0) return -1;
        if (score < best_score) {
            best_score = score;
            best_u = u;
            best_cands = cands;
            best_d2 = can_d2;
            best_unused = has_unused;
        }
    }

    if (!has_unused) {
        int min_edges = (rem_slots - def_left + 1) / 2;
        if (min_edges > 0 && (total_cand_deg / 2) < min_edges) return -1;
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
        // Exact monotone early C_16 pruning (active ONLY when g_relax == 0):
        // Adding (u, v) creates a C_16 iff adj already has a simple path of length 15 from u to v.
        // Since edge addition is monotone, any completion containing (u, v) also contains that C_16.
        if (g_relax == 0 && closes_c16(st.adj, u, v)) {
            stats.c16_pruned++;
            st.banned[u] |= (1ULL << v);
            st.banned[v] |= (1ULL << u);
            newly_banned |= (1ULL << v);
            continue;
        }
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
    st.num_edges = 0;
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
            {
                GraphState r1b_20 = r1b;
                add_edge_state(r1b_20, 14, 20);
                roots.push_back(r1b_20);
            }
            if (n > 22) {
                GraphState r1b_22 = r1b;
                for (int v : {20, 21}) ban_pair(r1b_22, 14, v);
                add_edge_state(r1b_22, 14, 22);
                roots.push_back(r1b_22);
            }

            // Subcase A-both3-out (r1c): neither 10 nor 14 connects to Subtree 3 ({18..21}).
            // Both connect to distinct external vertices (22 and 23, since 10-14-22 is C3).
            // Exact symmetry group of r1c has order 64:
            //   Aut(Subtree 3) (order 8, transitive on {18..21}),
            //   tau: (Subtree 1, 22) <-> (Subtree 2, 23) (order 2),
            //   12 <-> 13 (order 2), 16 <-> 17 (order 2).
            if (n > 23) {
                GraphState r1c = r1;
                for (int v = 18; v <= 21; ++v) {
                    ban_pair(r1c, 10, v);
                    ban_pair(r1c, 14, v);
                }
                add_edge_state(r1c, 10, 22);
                add_edge_state(r1c, 14, 23);

                // C1: edge between {22, 23} and {18..21} -> WLOG (22, 18)
                {
                    GraphState c1 = r1c;
                    add_edge_state(c1, 22, 18);
                    roots.push_back(c1);
                }
                // C2: ban {22,23}-{18..21}; edge between {11, 15} and {18..21} -> WLOG (11, 18)
                GraphState cur = r1c;
                for (int v = 18; v <= 21; ++v) {
                    ban_pair(cur, 22, v);
                    ban_pair(cur, 23, v);
                }
                {
                    GraphState c2 = cur;
                    add_edge_state(c2, 11, 18);
                    roots.push_back(c2);
                }
                // C3: ban {11,15}-{18..21}; edge between {12,13,16,17} and {18..21} -> WLOG (12, 18)
                for (int v = 18; v <= 21; ++v) {
                    ban_pair(cur, 11, v);
                    ban_pair(cur, 15, v);
                }
                {
                    GraphState c3 = cur;
                    add_edge_state(c3, 12, 18);
                    roots.push_back(c3);
                }
                // C4: ban {12,13,16,17}-{18..21}; vertex 18 (deg 1) cannot connect to {0..23} -> WLOG (18, 24)
                if (n > 24) {
                    for (int u : {12, 13, 16, 17}) {
                        for (int v = 18; v <= 21; ++v) ban_pair(cur, u, v);
                    }
                    add_edge_state(cur, 18, 24);
                    roots.push_back(cur);
                }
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
            {
                GraphState r1a_18 = r1a;
                add_edge_state(r1a_18, 14, 18);
                roots.push_back(r1a_18);
            }
            if (n > 22) {
                GraphState cur = r1a;
                for (int v = 18; v <= 21; ++v) ban_pair(cur, 14, v);
                add_edge_state(cur, 14, 22);
                // Exact symmetry group of r1a_22 has order 32:
                //   Aut(Subtree 3) (order 8), 12 <-> 13 (order 2), 16 <-> 17 (order 2).
                // A1: edge between 22 and {18..21} -> WLOG (22, 18)
                { GraphState s = cur; add_edge_state(s, 22, 18); roots.push_back(s); }
                for (int v = 18; v <= 21; ++v) ban_pair(cur, 22, v);
                // A2: edge between 11 and {18..21} -> WLOG (11, 18)
                { GraphState s = cur; add_edge_state(s, 11, 18); roots.push_back(s); }
                for (int v = 18; v <= 21; ++v) ban_pair(cur, 11, v);
                // A3: edge between 15 and {18..21} -> WLOG (15, 18)
                { GraphState s = cur; add_edge_state(s, 15, 18); roots.push_back(s); }
                for (int v = 18; v <= 21; ++v) ban_pair(cur, 15, v);
                // A4: edge between {12, 13} and {18..21} -> WLOG (12, 18)
                { GraphState s = cur; add_edge_state(s, 12, 18); roots.push_back(s); }
                for (int v = 18; v <= 21; ++v) { ban_pair(cur, 12, v); ban_pair(cur, 13, v); }
                // A5: edge between {16, 17} and {18..21} -> WLOG (16, 18)
                { GraphState s = cur; add_edge_state(s, 16, 18); roots.push_back(s); }
                for (int v = 18; v <= 21; ++v) { ban_pair(cur, 16, v); ban_pair(cur, 17, v); }
                // A6: no edges from {10..17, 22} to {18..21}; vertex 18 (deg 1) -> WLOG (18, 23)
                if (n > 23) {
                    add_edge_state(cur, 18, 23);
                    roots.push_back(cur);
                }
            }
        }

        // Class B: ZERO leaf-to-leaf edges inside L3 = {10..21} (L3 is an independent set).
        if (n > 22) {
            GraphState r2 = base;
            for (int u = 10; u <= 21; ++u) {
                for (int v = u + 1; v <= 21; ++v) {
                    ban_pair(r2, u, v);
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

// Built-in differential self-test: verifies closes_c16 against brute-force
// has_simple_path_dfs(..., 15) on `limit` real candidate edges during DFS.
static int run_self_test_c16(int n, uint64_t limit) {
    g_relax = 0;
    uint64_t checks = 0, hits = 0, mismatches = 0;
    auto roots = build_canonical_roots(n, 4);
    auto rec = [&](auto&& self, GraphState& st, int depth) -> void {
        if (checks >= limit || depth == 0) return;
        if (st.open_mask == 0 || st.open_used == 0) return;
        u64 used_cands = 0;
        bool can_d2 = false, can_unused = false;
        int u = pick_mrv(st, used_cands, can_d2, can_unused);
        if (u < 0) return;
        u64 m = used_cands;
        while (m && checks < limit) {
            int v = std::countr_zero(m);
            m &= m - 1;
            bool fast = closes_c16(st.adj, u, v);
            bool slow = has_simple_path_dfs(st.adj, u, v, 15, (1ULL << u) | (1ULL << v));
            checks++;
            if (fast) hits++;
            if (fast != slow) mismatches++;
            if (!fast) {
                EdgeUndo undo = add_edge_inplace(st, u, v);
                self(self, st, depth - 1);
                remove_edge_inplace(st, undo);
            }
        }
        if (can_unused && checks < limit) {
            EdgeUndo undo = add_edge_inplace(st, u, st.first_unused);
            self(self, st, depth - 1);
            remove_edge_inplace(st, undo);
        }
    };
    for (auto& r : roots) {
        if (checks >= limit) break;
        rec(rec, r, 45);
    }
    std::cout << "SELF_TEST_C16 n=" << n << " checks=" << checks
              << " c16_hits=" << hits << " mismatches=" << mismatches << "\n";
    return (mismatches == 0 && checks == limit) ? 0 : 1;
}

int main(int argc, char** argv) {
    int n = 41;
    int max_def = 4;
    int split_depth = 12;
    int shard_idx = 0;
    int shard_total = 1;
    bool self_test_c16 = false;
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
        else if (a == "--self-test-c16") self_test_c16 = true;
    }

    if (self_test_c16) {
        return run_self_test_c16(n, 20000);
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
    uint64_t total_c16_pruned = pre_stats.c16_pruned;

    if (!g_found.load()) {
        int W = static_cast<int>(worklist.size());
        #pragma omp parallel reduction(+:total_nodes, total_complete, total_c16_pruned)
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
            total_c16_pruned += ls.c16_pruned;
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double wall = std::chrono::duration<double>(t1 - t0).count();

    int eff_def = ((max_def & 1) == (n & 1)) ? max_def : (max_def - 1);
    std::cout << "NEAR4_G7_W24 n=" << n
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
              << " c16_pruned=" << total_c16_pruned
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
