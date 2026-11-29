#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <omp.h>
#include <string>
#include <tuple>
#include <vector>

// Wave 12 Agent 5 — Exact C++20 + OpenMP Solver for Frontier (c) Next-Tier:
// Non-Periodic 2-Block Alternating 4-Port Chains (M_1, M_2) on n_1, n_2 <= 16.
//
// Each 4-port block M on n_M vertices has:
//   - Left ports 0, 1 (degree 2), Right ports 2, 3 (degree 2)
//   - Internal vertices 4 .. n_M - 1 (degree 3)
//   - Simple graph with ZERO internal 2^j-cycles (j >= 2).
//
// Alternating ring (M_1, M_2)^{+k} (k in {1, 2, 3}) connects:
//   M_1(2)->M_2(0), M_1(3)->M_2(1), M_2(2)->next M_1(0), M_2(3)->next M_1(1).
//
// Stage 1: Exhaustively enumerate ALL internal-2^j-cycle-free 4-port blocks M on n_M vertices
//   (exact order-of-first-appearance symmetry breaking ONLY on internal vertices 4..n_M-1;
//    ports 0,1,2,3 are NOT symmetry-broken so all port orientations / twists are covered!).
//   Deduplicate by exact port-path signature (p01, p23, p02, p13, p03, p12, p_st_disj, p_cr_disj).
// Stage 2: Test ALL pairs (sig_1, sig_2) with n_1 <= n_2 using 100% sound algebraic cycle filters
//   followed by exact full simple 2^j-cycle enumeration on (M_1, M_2)^{+k} for k in {1, 2, 3}.

static constexpr int MAXN = 18;

inline bool is_pow2_ge4(int x) {
    return x >= 4 && (x & (x - 1)) == 0;
}

struct BlockSig {
    uint32_t p01, p23, p02, p13, p03, p12;
    uint32_t p_straight; // sums of vertex-disjoint (0->2) + (1->3)
    uint32_t p_cross;    // sums of vertex-disjoint (0->3) + (1->2)
    bool operator<(const BlockSig& o) const {
        return std::tie(p01, p23, p02, p13, p03, p12, p_straight, p_cross) <
               std::tie(o.p01, o.p23, o.p02, o.p13, o.p03, o.p12, o.p_straight, o.p_cross);
    }
};

struct BlockRep {
    int n;
    uint32_t adj[MAXN];
    BlockSig sig;
    uint64_t count;
};

static bool has_simple_path_len(const uint32_t* adj, int src, int dst, int L, uint32_t visited) {
    if (L == 1) return (adj[src] & (1u << dst)) != 0;
    uint32_t nbrs = adj[src] & ~visited & ~(1u << dst);
    while (nbrs) {
        int nxt = __builtin_ctz(nbrs);
        nbrs &= nbrs - 1;
        if (has_simple_path_len(adj, nxt, dst, L - 1, visited | (1u << nxt))) return true;
    }
    return false;
}

static bool has_pow2_cycle_in_M(const uint32_t* adj, int n) {
    for (int u = 0; u < n; ++u) {
        uint32_t nbrs = adj[u] & ~((1u << (u + 1)) - 1);
        while (nbrs) {
            int v = __builtin_ctz(nbrs);
            nbrs &= nbrs - 1;
            uint32_t visited = ((1u << u) - 1) | (1u << u) | (1u << v);
            for (int L : {3, 7, 15}) {
                if (L + 1 > n) break;
                uint32_t first = adj[v] & ~visited;
                while (first) {
                    int w = __builtin_ctz(first);
                    first &= first - 1;
                    if (has_simple_path_len(adj, w, u, L - 1, visited | (1u << w))) return true;
                }
            }
        }
    }
    return false;
}

static uint32_t enum_path_lengths(const uint32_t* adj, int src, int dst, int depth, uint32_t visited) {
    uint32_t mask = 0;
    if (adj[src] & (1u << dst)) mask |= (1u << depth);
    uint32_t nbrs = adj[src] & ~visited & ~(1u << dst);
    while (nbrs) {
        int nxt = __builtin_ctz(nbrs);
        nbrs &= nbrs - 1;
        mask |= enum_path_lengths(adj, nxt, dst, depth + 1, visited | (1u << nxt));
    }
    return mask;
}

static void collect_paths(const uint32_t* adj, int src, int dst, int depth, uint32_t visited,
                          std::vector<std::pair<int, uint32_t>>& out) {
    if (adj[src] & (1u << dst)) {
        out.push_back({depth, visited | (1u << dst)});
    }
    uint32_t nbrs = adj[src] & ~visited & ~(1u << dst);
    while (nbrs) {
        int nxt = __builtin_ctz(nbrs);
        nbrs &= nbrs - 1;
        collect_paths(adj, nxt, dst, depth + 1, visited | (1u << nxt), out);
    }
}

static BlockSig compute_sig(const uint32_t* adj) {
    BlockSig s{};
    s.p01 = enum_path_lengths(adj, 0, 1, 1, 1u << 0);
    s.p23 = enum_path_lengths(adj, 2, 3, 1, 1u << 2);
    s.p02 = enum_path_lengths(adj, 0, 2, 1, 1u << 0);
    s.p13 = enum_path_lengths(adj, 1, 3, 1, 1u << 1);
    s.p03 = enum_path_lengths(adj, 0, 3, 1, 1u << 0);
    s.p12 = enum_path_lengths(adj, 1, 2, 1, 1u << 1);

    std::vector<std::pair<int, uint32_t>> v02, v13, v03, v12;
    collect_paths(adj, 0, 2, 1, 1u << 0, v02);
    collect_paths(adj, 1, 3, 1, 1u << 1, v13);
    for (auto [l1, m1] : v02) {
        for (auto [l2, m2] : v13) {
            if ((m1 & m2) == 0 && l1 + l2 < 32) s.p_straight |= (1u << (l1 + l2));
        }
    }
    collect_paths(adj, 0, 3, 1, 1u << 0, v03);
    collect_paths(adj, 1, 2, 1, 1u << 1, v12);
    for (auto [l1, m1] : v03) {
        for (auto [l2, m2] : v12) {
            if ((m1 & m2) == 0 && l1 + l2 < 32) s.p_cross |= (1u << (l1 + l2));
        }
    }
    return s;
}

struct EnumState {
    int n;
    uint32_t adj[MAXN];
    uint8_t deg[MAXN];
    uint8_t target[MAXN];
    int max_internal;
    int cur_u;
    int last_w;
};

static void dfs_enum_blocks(EnumState& st, bool relax, uint64_t& nodes, uint64_t& total_blocks,
                            std::map<BlockSig, BlockRep>& sig_map) {
    nodes++;
    while (st.cur_u < st.n && st.deg[st.cur_u] == st.target[st.cur_u]) {
        st.cur_u++;
        st.last_w = st.cur_u;
        if (st.cur_u > st.max_internal) st.max_internal = st.cur_u;
    }
    if (st.cur_u == st.n) {
        if (!relax && has_pow2_cycle_in_M(st.adj, st.n)) return;
        total_blocks++;
        BlockSig sig = compute_sig(st.adj);
        auto it = sig_map.find(sig);
        if (it == sig_map.end()) {
            BlockRep rep{};
            rep.n = st.n;
            std::memcpy(rep.adj, st.adj, sizeof(st.adj));
            rep.sig = sig;
            rep.count = 1;
            sig_map.emplace(sig, rep);
        } else {
            it->second.count++;
        }
        return;
    }

    int u = st.cur_u;
    int need = st.target[u] - st.deg[u];
    int avail = 0;
    for (int w = st.last_w + 1; w < st.n; ++w) {
        if (st.deg[w] < st.target[w] && !(st.adj[u] & (1u << w))) avail++;
    }
    if (avail < need) return;

    int max_w = std::min(st.n - 1, std::max(3, st.max_internal + 1));
    int saved_cur_u = st.cur_u;
    int saved_last_w = st.last_w;
    int saved_max_int = st.max_internal;

    for (int w = saved_last_w + 1; w <= max_w; ++w) {
        if (st.deg[w] >= st.target[w]) continue;
        if (st.adj[u] & (1u << w)) continue;
        if (!relax) {
            uint32_t nu = st.adj[u];
            uint32_t nw = st.adj[w];
            bool c4 = false;
            for (uint32_t m = nu; m; m &= m - 1) {
                if (st.adj[__builtin_ctz(m)] & nw) { c4 = true; break; }
            }
            if (c4) continue;
        }

        st.adj[u] |= (1u << w);
        st.adj[w] |= (1u << u);
        st.deg[u]++;
        st.deg[w]++;
        if (w > st.max_internal) st.max_internal = w;
        st.last_w = w;

        bool prune = false;
        if (!relax && u >= 3 && has_simple_path_len(st.adj, u, w, 7, (1u << u) | (1u << w))) {
            prune = true;
        }
        if (!prune) {
            dfs_enum_blocks(st, relax, nodes, total_blocks, sig_map);
        }

        st.adj[u] &= ~(1u << w);
        st.adj[w] &= ~(1u << u);
        st.deg[u]--;
        st.deg[w]--;
        st.max_internal = saved_max_int;
        st.cur_u = saved_cur_u;
        st.last_w = saved_last_w;
    }
}

static bool pair_hits_pow2_alg(const BlockSig& a, const BlockSig& b) {
    auto check_sum2 = [](uint32_t m1, uint32_t m2, int add) -> bool {
        for (uint32_t x = m1; x; x &= x - 1) {
            int l1 = __builtin_ctz(x);
            for (uint32_t y = m2; y; y &= y - 1) {
                int l2 = __builtin_ctz(y);
                if (is_pow2_ge4(l1 + l2 + add)) return true;
            }
        }
        return false;
    };
    if (check_sum2(a.p02, b.p02, 2)) return true;
    if (check_sum2(a.p13, b.p13, 2)) return true;
    if (check_sum2(a.p01, b.p23, 2)) return true;
    if (check_sum2(a.p23, b.p01, 2)) return true;
    if (check_sum2(a.p03, b.p12, 2)) return true;
    if (check_sum2(a.p12, b.p03, 2)) return true;
    if (check_sum2(a.p_straight, b.p_cross, 4)) return true;
    if (check_sum2(a.p_cross, b.p_straight, 4)) return true;

    auto sum_mask = [](uint32_t m1, uint32_t m2) -> uint64_t {
        uint64_t out = 0;
        for (uint32_t x = m1; x; x &= x - 1) {
            int l1 = __builtin_ctz(x);
            for (uint32_t y = m2; y; y &= y - 1) {
                int l2 = __builtin_ctz(y);
                if (l1 + l2 < 64) out |= (1ULL << (l1 + l2));
            }
        }
        return out;
    };
    auto check_doubled = [&](uint32_t m1, uint32_t m2) -> bool {
        uint64_t s = sum_mask(m1, m2);
        for (uint64_t x = s; x; x &= x - 1) {
            int l1 = __builtin_ctzll(x);
            for (uint64_t y = x; y; y &= y - 1) {
                int l2 = __builtin_ctzll(y);
                if (is_pow2_ge4(l1 + l2 + 4)) return true;
            }
        }
        return false;
    };
    if (check_doubled(a.p02, b.p02)) return true;
    if (check_doubled(a.p13, b.p13)) return true;
    return false;
}

static bool alt_ring_has_pow2_cycle(const BlockRep& b1, const BlockRep& b2, int k) {
    int period = b1.n + b2.n;
    int N = k * period;
    std::vector<std::vector<int>> adj(N);
    for (int c = 0; c < k; ++c) {
        int off1 = c * period;
        int off2 = off1 + b1.n;
        int next1 = ((c + 1) % k) * period;

        for (int u = 0; u < b1.n; ++u) {
            for (uint32_t m = b1.adj[u]; m; m &= m - 1) {
                adj[off1 + u].push_back(off1 + __builtin_ctz(m));
            }
        }
        for (int u = 0; u < b2.n; ++u) {
            for (uint32_t m = b2.adj[u]; m; m &= m - 1) {
                adj[off2 + u].push_back(off2 + __builtin_ctz(m));
            }
        }
        adj[off1 + 2].push_back(off2 + 0); adj[off2 + 0].push_back(off1 + 2);
        adj[off1 + 3].push_back(off2 + 1); adj[off2 + 1].push_back(off1 + 3);
        adj[off2 + 2].push_back(next1 + 0); adj[next1 + 0].push_back(off2 + 2);
        adj[off2 + 3].push_back(next1 + 1); adj[next1 + 1].push_back(off2 + 3);
    }

    std::vector<uint8_t> vis(N, 0);
    std::vector<int> targets;
    for (int L = 4; L <= N; L *= 2) targets.push_back(L);

    bool found = false;
    auto dfs = [&](auto&& self, int start, int cur, int depth, int targetL) -> void {
        if (found) return;
        if (depth == targetL - 1) {
            for (int nxt : adj[cur]) {
                if (nxt == start) { found = true; return; }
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
        for (int s = 0; s < period; ++s) {
            vis[s] = 1;
            for (int nxt : adj[s]) {
                if (nxt > s) {
                    vis[nxt] = 1;
                    dfs(dfs, s, nxt, 1, L);
                    vis[nxt] = 0;
                    if (found) { vis[s] = 0; return true; }
                }
            }
            vis[s] = 0;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    int max_n = 12;
    bool relax = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--max-n" && i + 1 < argc) max_n = std::stoi(argv[++i]);
        else if (a == "--relax") relax = true;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<int> sizes;
    for (int n = 6; n <= max_n; n += 2) sizes.push_back(n);

    std::map<int, std::vector<BlockRep>> reps_by_n;
    for (int n : sizes) {
        auto ts0 = std::chrono::steady_clock::now();
        EnumState init{};
        init.n = n;
        for (int i = 0; i < n; ++i) init.target[i] = (i < 4) ? 2 : 3;
        init.max_internal = 3;
        init.cur_u = 0;
        init.last_w = 0;
        uint64_t nodes = 0, total_blocks = 0;
        std::map<BlockSig, BlockRep> sig_map;
        dfs_enum_blocks(init, relax, nodes, total_blocks, sig_map);
        std::vector<BlockRep> vec;
        vec.reserve(sig_map.size());
        for (auto& kv : sig_map) vec.push_back(kv.second);
        reps_by_n[n] = std::move(vec);
        auto ts1 = std::chrono::steady_clock::now();
        double ssec = std::chrono::duration<double>(ts1 - ts0).count();
        std::cout << "STAGE1_ENUM n=" << n
                  << " relax=" << (relax ? 1 : 0)
                  << " nodes=" << nodes
                  << " blocks=" << total_blocks
                  << " unique_sigs=" << reps_by_n[n].size()
                  << " sec=" << ssec << std::endl;
    }

    for (size_t i1 = 0; i1 < sizes.size(); ++i1) {
        for (size_t i2 = i1; i2 < sizes.size(); ++i2) {
            int n1 = sizes[i1], n2 = sizes[i2];
            const auto& v1 = reps_by_n[n1];
            const auto& v2 = reps_by_n[n2];
            auto tp0 = std::chrono::steady_clock::now();

            std::atomic<bool> found{false};
            uint64_t pairs_total = 0;
            uint64_t pairs_alg_pass = 0;
            int win_a = -1, win_b = -1;
            std::mutex mtx;

            #pragma omp parallel for schedule(dynamic, 1) reduction(+:pairs_total, pairs_alg_pass)
            for (size_t a = 0; a < v1.size(); ++a) {
                if (found.load(std::memory_order_relaxed)) continue;
                size_t b_start = (n1 == n2) ? a : 0;
                for (size_t b = b_start; b < v2.size(); ++b) {
                    if (found.load(std::memory_order_relaxed)) break;
                    pairs_total++;
                    if (!relax && pair_hits_pow2_alg(v1[a].sig, v2[b].sig)) continue;
                    pairs_alg_pass++;
                    bool ok = true;
                    if (!relax) {
                        for (int k : {1, 2, 3}) {
                            if (alt_ring_has_pow2_cycle(v1[a], v2[b], k)) {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if (ok) {
                        if (!found.exchange(true)) {
                            std::lock_guard<std::mutex> lk(mtx);
                            win_a = (int)a;
                            win_b = (int)b;
                        }
                    }
                }
            }
            auto tp1 = std::chrono::steady_clock::now();
            double psec = std::chrono::duration<double>(tp1 - tp0).count();
            std::cout << "FRONTIER_C_ALT n1=" << n1 << " n2=" << n2
                      << " relax=" << (relax ? 1 : 0)
                      << " status=" << (found.load() ? "SAT" : "UNSAT")
                      << " pairs_checked=" << pairs_total
                      << " alg_survivors=" << pairs_alg_pass
                      << " wall_sec=" << psec
                      << " threads=" << omp_get_max_threads()
                      << std::endl;
            if (found.load() && win_a >= 0) {
                auto print_edges = [](const BlockRep& br, const char* tag) {
                    std::cout << tag << "_EDGES:";
                    for (int u = 0; u < br.n; ++u)
                        for (int v = u + 1; v < br.n; ++v)
                            if (br.adj[u] & (1u << v))
                                std::cout << " (" << u << "," << v << ")";
                    std::cout << std::endl;
                };
                print_edges(v1[win_a], "WITNESS_M1");
                print_edges(v2[win_b], "WITNESS_M2");
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "TOTAL_WALL_SEC=" << std::chrono::duration<double>(t1 - t0).count() << std::endl;
    return 0;
}
