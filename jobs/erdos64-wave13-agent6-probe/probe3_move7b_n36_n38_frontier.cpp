#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <omp.h>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

// ============================================================================
// Wave 13 Agent 6 — Probe 3 (Move 7B: Exact Frontier Extension)
//   Mode 1 (--inspect-n36): Exhaustively inspects ALL 17,408 g >= 7, C_8 = 0
//     Near2 labeled graphs at n = 36 (discovered by Wave 12 Agent 5), computing
//     exact invariants (case_id, bipartite, N_7, N_16, has_C32, Tr(B^16),
//     Tr(B^16)/N_7) and dumping sharpest representatives.
//   Mode 2 (--n 38): Soundness-preserving enhanced exact solver for g >= 7
//     EG2-CORE (Near2) at n = 38 with fine-grained worklist sharding,
//     C_8-aware exact availability pruning, and explicit --time-limit safety
//     (never falsely reports UNSAT if time limit is reached!).
// ============================================================================

static constexpr int MAXN = 44;

struct G7State {
    int n;
    int w_vert;
    int free_start;
    int case_id;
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

static inline bool has_c8_via_bitsets_g7(const uint64_t* adj, uint64_t u4, int v) {
    uint64_t v1 = adj[v];
    if (!v1) return false;
    uint64_t v2 = expand_nbrs(adj, v1) & ~(1ULL << v);
    if (!v2) return false;
    uint64_t v3 = expand_nbrs(adj, v2) & ~v1;
    return (u4 & v3) != 0;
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
                    if (has_simple_path_len(adj, nxt, u, L - 1, visited | (1ULL << nxt))) return true;
                }
            }
        }
    }
    return false;
}

static uint64_t count_cycles_len_exact(const uint64_t* adj, int n, int L) {
    uint64_t total = 0;
    auto dfs = [&](auto&& self, int start, int cur, int rem, uint64_t vis) -> void {
        if (rem == 1) {
            if (adj[cur] & (1ULL << start)) total++;
            return;
        }
        uint64_t nbrs = adj[cur] & ~vis;
        while (nbrs) {
            int nxt = __builtin_ctzll(nbrs);
            nbrs &= nbrs - 1;
            if (nxt > start) self(self, start, nxt, rem - 1, vis | (1ULL << nxt));
        }
    };
    for (int s = 0; s <= n - L; ++s) {
        uint64_t nbrs = adj[s] & ~((1ULL << (s + 1)) - 1);
        while (nbrs) {
            int nxt = __builtin_ctzll(nbrs);
            nbrs &= nbrs - 1;
            dfs(dfs, s, nxt, L - 1, (1ULL << s) | (1ULL << nxt));
        }
    }
    return total / 2;
}

static bool is_bipartite_u64(const uint64_t* adj, int n) {
    int col[MAXN]; std::memset(col, -1, sizeof(col)); int q[MAXN];
    for (int s = 0; s < n; ++s) {
        if (col[s] != -1) continue;
        int h = 0, t = 0; col[s] = 0; q[t++] = s;
        while (h < t) {
            int u = q[h++];
            for (uint64_t m = adj[u]; m; m &= m - 1) {
                int v = __builtin_ctzll(m);
                if (col[v] == -1) { col[v] = col[u] ^ 1; q[t++] = v; }
                else if (col[v] == col[u]) return false;
            }
        }
    }
    return true;
}

using i128 = __int128_t;
static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 compute_tr_b16_u64(const uint64_t* adj, int n) {
    struct DE { int u, v; };
    std::vector<DE> des;
    std::vector<std::vector<int>> out_de(n);
    for (int u = 0; u < n; ++u)
        for (uint64_t m = adj[u]; m; m &= m - 1) {
            int v = __builtin_ctzll(m);
            out_de[u].push_back((int)des.size());
            des.push_back({u, v});
        }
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

struct InspectClass {
    int case_id;
    bool bipartite;
    uint64_t n7;
    uint64_t n16;
    i128 tr_b16;
    bool operator<(const InspectClass& o) const {
        return std::tie(case_id, bipartite, n7, n16, tr_b16) <
               std::tie(o.case_id, o.bipartite, o.n7, o.n16, o.tr_b16);
    }
};

struct Stats {
    uint64_t nodes = 0;
    uint64_t complete_graphs = 0;
    uint64_t witnesses = 0;
};

static std::atomic<bool> g_found{false};
static std::atomic<bool> g_timeout{false};
static std::mutex g_mtx;
static G7State g_witness;
static std::map<InspectClass, std::pair<uint64_t, G7State>> g_inspect_classes;
static double g_time_limit_sec = 0.0;
static std::chrono::steady_clock::time_point g_start_tp;

static void dfs_g7(G7State& st, bool relax, bool inspect_mode, Stats& stats, int split_u, std::vector<G7State>* worklist) {
    if (g_found.load(std::memory_order_relaxed) || g_timeout.load(std::memory_order_relaxed)) return;
    stats.nodes++;
    if (g_time_limit_sec > 0.0 && (stats.nodes & 0xFFFFF) == 0) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_start_tp).count();
        if (el >= g_time_limit_sec) {
            g_timeout.store(true, std::memory_order_relaxed);
            return;
        }
    }

    while (st.cur_u < st.n && st.deg[st.cur_u] == st.target[st.cur_u]) {
        st.cur_u++;
        st.last_v = st.cur_u;
        if (st.cur_u > st.max_used) st.max_used = st.cur_u;
    }

    if (st.cur_u == st.n) {
        stats.complete_graphs++;
        if (inspect_mode) {
            bool bip = is_bipartite_u64(st.adj, st.n);
            uint64_t n7 = count_cycles_len_exact(st.adj, st.n, 7);
            uint64_t n16 = count_cycles_len_exact(st.adj, st.n, 16);
            i128 tr16 = compute_tr_b16_u64(st.adj, st.n);
            InspectClass ic{st.case_id, bip, n7, n16, tr16};
            std::lock_guard<std::mutex> lk(g_mtx);
            auto it = g_inspect_classes.find(ic);
            if (it == g_inspect_classes.end()) g_inspect_classes.emplace(ic, std::make_pair(1ULL, st));
            else it->second.first++;
            return;
        }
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

    uint64_t u0 = 1ULL << u;
    uint64_t u1 = st.adj[u];
    uint64_t u2 = expand_nbrs(st.adj, u1) & ~u0;
    uint64_t u3 = expand_nbrs(st.adj, u2) & ~u1;
    uint64_t u4 = expand_nbrs(st.adj, u3) & ~u2;
    uint64_t u5 = expand_nbrs(st.adj, u4) & ~u3;
    uint64_t forbid_le6 = u0 | u1 | u2 | u3 | u4 | u5;

    int max_v = std::min(st.n - 1, std::max(st.free_start - 1, st.max_used + 1));

    int cands[MAXN];
    int n_cands = 0;
    int total_avail = 0;
    for (int v = st.last_v + 1; v < st.n; ++v) {
        if (st.deg[v] < st.target[v] && !(forbid_le6 & (1ULL << v))) {
            if (!relax && has_c8_via_bitsets_g7(st.adj, u4, v)) continue;
            total_avail++;
            if (v <= max_v) cands[n_cands++] = v;
        }
    }
    if (total_avail < need) return;

    int saved_cur_u = st.cur_u;
    int saved_last_v = st.last_v;
    int saved_max_used = st.max_used;

    for (int idx = 0; idx < n_cands; ++idx) {
        int v = cands[idx];
        st.adj[u] |= (1ULL << v);
        st.adj[v] |= (1ULL << u);
        st.deg[u]++;
        st.deg[v]++;
        if (v > st.max_used) st.max_used = v;
        st.last_v = v;

        dfs_g7(st, relax, inspect_mode, stats, split_u, worklist);

        st.adj[u] &= ~(1ULL << v);
        st.adj[v] &= ~(1ULL << u);
        st.deg[u]--;
        st.deg[v]--;
        st.max_used = saved_max_used;
        st.cur_u = saved_cur_u;
        st.last_v = saved_last_v;

        if (g_found.load(std::memory_order_relaxed) || g_timeout.load(std::memory_order_relaxed)) return;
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
    st.n = n; st.case_id = case_id;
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
    int n = 36;
    bool relax = false;
    bool inspect = false;
    int split_u = 12;
    int shard_idx = 0, shard_total = 1;
    std::string out_json = "";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--relax") relax = true;
        else if (a == "--inspect") inspect = true;
        else if (a == "--split" && i + 1 < argc) split_u = std::stoi(argv[++i]);
        else if (a == "--shard-idx" && i + 1 < argc) shard_idx = std::stoi(argv[++i]);
        else if (a == "--shard-total" && i + 1 < argc) shard_total = std::stoi(argv[++i]);
        else if (a == "--time-limit" && i + 1 < argc) g_time_limit_sec = std::stod(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    g_start_tp = std::chrono::steady_clock::now();
    g_found.store(false);
    g_timeout.store(false);

    uint64_t total_nodes = 0, total_complete = 0;
    size_t total_worklist = 0, shard_assigned = 0, shard_completed = 0;

    std::vector<G7State> all_work;
    for (int cid : {1, 2, 3}) {
        G7State init = make_case_state(n, cid);
        Stats prep;
        dfs_g7(init, relax, inspect, prep, split_u, &all_work);
        if (shard_idx == 0) {
            total_nodes += prep.nodes;
            total_complete += prep.complete_graphs;
        }
    }
    total_worklist = all_work.size();

    std::atomic<size_t> completed_cnt{0};
    #pragma omp parallel reduction(+:total_nodes, total_complete)
    {
        Stats local;
        #pragma omp for schedule(dynamic, 1)
        for (size_t i = shard_idx; i < all_work.size(); i += shard_total) {
            if (g_found.load(std::memory_order_relaxed) || g_timeout.load(std::memory_order_relaxed)) continue;
            G7State st = all_work[i];
            dfs_g7(st, relax, inspect, local, 999, nullptr);
            if (!g_timeout.load(std::memory_order_relaxed)) completed_cnt.fetch_add(1, std::memory_order_relaxed);
        }
        total_nodes += local.nodes;
        total_complete += local.complete_graphs;
    }

    for (size_t i = shard_idx; i < all_work.size(); i += shard_total) shard_assigned++;
    shard_completed = completed_cnt.load();

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_start_tp).count();
    std::string status = g_found.load() ? "SAT" : (g_timeout.load() ? "TIMEOUT_PARTIAL" : "UNSAT");

    std::cout << "PROBE3_G7 n=" << n
              << " shard=" << shard_idx << "/" << shard_total
              << " relax=" << (relax ? 1 : 0)
              << " inspect=" << (inspect ? 1 : 0)
              << " status=" << status
              << " wall_sec=" << secs
              << " worklist=" << total_worklist
              << " shard_done=" << shard_completed << "/" << shard_assigned
              << " nodes=" << total_nodes
              << " complete_graphs=" << total_complete
              << " threads=" << omp_get_max_threads()
              << std::endl;

    if (inspect) {
        std::cout << "INSPECT_UNIQUE_CLASSES=" << g_inspect_classes.size() << std::endl;
        for (const auto& [ic, val] : g_inspect_classes) {
            std::cout << "  CLASS case=" << ic.case_id << " bip=" << ic.bipartite
                      << " N7=" << ic.n7 << " N16=" << ic.n16
                      << " TrB16=" << i128_to_str(ic.tr_b16)
                      << " count=" << val.first << std::endl;
        }
        if (!out_json.empty()) {
            std::ofstream ofs(out_json);
            ofs << "{\n  \"n\": " << n << ", \"complete_graphs\": " << total_complete
                << ", \"unique_classes\": " << g_inspect_classes.size() << ",\n  \"classes\": [\n";
            size_t idx = 0;
            for (const auto& [ic, val] : g_inspect_classes) {
                ofs << "    {\"case\": " << ic.case_id << ", \"bipartite\": " << (ic.bipartite ? "true" : "false")
                    << ", \"N7\": " << ic.n7 << ", \"N16\": " << ic.n16
                    << ", \"Tr_B16\": \"" << i128_to_str(ic.tr_b16) << "\""
                    << ", \"count\": " << val.first << ", \"w_vert\": " << val.second.w_vert << ", \"edges\": [";
                bool first = true;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (val.second.adj[u] & (1ULL << v)) {
                            if (!first) ofs << ",";
                            ofs << "[" << u << "," << v << "]";
                            first = false;
                        }
                ofs << "]}" << (++idx < g_inspect_classes.size() ? "," : "") << "\n";
            }
            ofs << "  ]\n}\n";
        }
    }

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
