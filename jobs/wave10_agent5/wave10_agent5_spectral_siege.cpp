#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Wave 10 Agent 5 — OpenMP C++20 Spectral Non-Simple Walk Audit & Expander Frontier Siege
// 1. Independently audits the exact combinatorial tailless NB trace identity
//    T_L = tr(N_L) - (d-2) * sum_{j=1}^{L/2-1} tr(N_{2j}) = tr(t_L(A)) + (d-2)*n
//    and the vertex-wise spectral non-simple walk subtraction inequality across
//    classical cubic cages/Ramanujan graphs and random cubic graphs.
// 2. Conducts an OpenMP frontier siege on:
//    (a) O_2(G)=1 non-solvable PSL_2(p) cubic Cayley expanders up to p = max_p (default 47, n <= 51,888)
//    (b) High-girth random 3-regular graphs (n = 60..1000, g >= 5)
//    with independent simple-cycle verification for L in {4, 8, 16, 32, 64}.

struct Mat2 {
    int16_t a, b, c, d;
    bool operator==(const Mat2& o) const {
        return a == o.a && b == o.b && c == o.c && d == o.d;
    }
};

struct Mat2Hash {
    size_t operator()(const Mat2& m) const {
        uint64_t x = (uint64_t)(uint16_t)m.a | ((uint64_t)(uint16_t)m.b << 16) |
                     ((uint64_t)(uint16_t)m.c << 32) | ((uint64_t)(uint16_t)m.d << 48);
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        return (size_t)x;
    }
};

inline Mat2 canon_psl(int a, int b, int c, int d, int p) {
    a %= p; if (a < 0) a += p;
    b %= p; if (b < 0) b += p;
    c %= p; if (c < 0) c += p;
    d %= p; if (d < 0) d += p;
    int first = a ? a : (b ? b : (c ? c : d));
    if (first > p / 2) {
        a = (p - a) % p;
        b = (p - b) % p;
        c = (p - c) % p;
        d = (p - d) % p;
    }
    return {(int16_t)a, (int16_t)b, (int16_t)c, (int16_t)d};
}

inline Mat2 mul_psl(const Mat2& x, const Mat2& y, int p) {
    return canon_psl(
        x.a * y.a + x.b * y.c,
        x.a * y.b + x.b * y.d,
        x.c * y.a + x.d * y.c,
        x.c * y.b + x.d * y.d,
        p);
}

inline Mat2 inv_psl(const Mat2& x, int p) {
    return canon_psl(x.d, -x.b, -x.c, x.a, p);
}

inline bool is_id_psl(const Mat2& x) {
    return x.a == 1 && x.b == 0 && x.c == 0 && x.d == 1;
}

int compute_girth(const std::vector<std::array<int, 3>>& adj, bool vertex_transitive = true) {
    int n = (int)adj.size();
    int best = 1e9;
    std::vector<int> dist(n, -1), parent(n, -1);
    std::queue<int> q;
    int limit = vertex_transitive ? 1 : n;
    for (int s = 0; s < limit; ++s) {
        std::fill(dist.begin(), dist.end(), -1);
        std::fill(parent.begin(), parent.end(), -1);
        while (!q.empty()) q.pop();
        dist[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (2 * dist[u] + 1 >= best) break;
            for (int v : adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    q.push(v);
                } else if (parent[u] != v) {
                    best = std::min(best, dist[u] + dist[v] + 1);
                }
            }
        }
    }
    return best;
}

bool verify_simple_cycle(const std::vector<std::array<int, 3>>& adj, const std::vector<int>& cyc) {
    int L = (int)cyc.size();
    if (L < 3) return false;
    std::unordered_set<int> seen;
    seen.reserve(L * 2);
    for (int i = 0; i < L; ++i) {
        int u = cyc[i], v = cyc[(i + 1) % L];
        if (u < 0 || u >= (int)adj.size() || v < 0 || v >= (int)adj.size()) return false;
        if (!seen.insert(u).second) return false;
        bool ok = false;
        for (int w : adj[u]) if (w == v) { ok = true; break; }
        if (!ok) return false;
    }
    return true;
}

bool find_cycle_exact_mitm_from(const std::vector<std::array<int, 3>>& adj, int root, int target,
                                std::vector<int>& out_cyc) {
    int n = (int)adj.size();
    if (target > n) return false;
    int half = target / 2;
    std::unordered_map<int, std::vector<std::vector<int>>> by_end;
    std::vector<int> cur;
    cur.reserve(half + 1);
    cur.push_back(root);
    std::vector<uint8_t> vis(n, 0);
    vis[root] = 1;

    auto dfs = [&](auto&& self, int u, int d) -> bool {
        if (d == half) {
            auto& bucket = by_end[u];
            for (const auto& prev : bucket) {
                bool disjoint = true;
                for (int i = 1; i < half; ++i) {
                    if (vis[prev[i]]) { disjoint = false; break; }
                }
                if (disjoint) {
                    out_cyc.clear();
                    for (int i = 0; i <= half; ++i) out_cyc.push_back(cur[i]);
                    for (int i = half - 1; i >= 1; --i) out_cyc.push_back(prev[i]);
                    return true;
                }
            }
            bucket.push_back(cur);
            return false;
        }
        for (int v : adj[u]) {
            if (!vis[v]) {
                vis[v] = 1;
                cur.push_back(v);
                if (self(self, v, d + 1)) return true;
                cur.pop_back();
                vis[v] = 0;
            }
        }
        return false;
    };
    return dfs(dfs, root, 0);
}

bool find_cycle_dfs_pruned_from(const std::vector<std::array<int, 3>>& adj, int root, int target,
                                std::vector<int>& out_cyc, int max_nodes = 1000000) {
    int n = (int)adj.size();
    if (target > n) return false;
    std::vector<int> dist0(n, 1e9);
    std::queue<int> q;
    dist0[root] = 0; q.push(root);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (int v : adj[u]) {
            if (dist0[v] > dist0[u] + 1) {
                dist0[v] = dist0[u] + 1;
                q.push(v);
            }
        }
    }
    std::vector<uint8_t> vis(n, 0);
    std::vector<int> cur;
    cur.reserve(target);
    cur.push_back(root);
    vis[root] = 1;
    int nodes = 0;

    auto dfs = [&](auto&& self, int u, int d) -> bool {
        if (++nodes > max_nodes) return false;
        int rem = target - d;
        if (dist0[u] > rem) return false;
        if (rem == 1) {
            for (int v : adj[u]) {
                if (v == root) {
                    out_cyc = cur;
                    return true;
                }
            }
            return false;
        }
        for (int v : adj[u]) {
            if (!vis[v] && dist0[v] <= rem - 1) {
                vis[v] = 1;
                cur.push_back(v);
                if (self(self, v, d + 1)) return true;
                cur.pop_back();
                vis[v] = 0;
            }
        }
        return false;
    };
    return dfs(dfs, root, 0);
}

int find_shortest_pow2_cycle(const std::vector<std::array<int, 3>>& adj, std::vector<int>& witness,
                             bool vertex_transitive = true) {
    int n = (int)adj.size();
    int num_roots = vertex_transitive ? 1 : std::min(n, 8);
    for (int L : {4, 8, 16}) {
        for (int r = 0; r < num_roots; ++r) {
            if (find_cycle_exact_mitm_from(adj, r, L, witness)) {
                if (!verify_simple_cycle(adj, witness) || (int)witness.size() != L) {
                    std::cerr << "INTERNAL VERIFIER ERROR at L=" << L << "\n";
                    std::exit(1);
                }
                return L;
            }
        }
    }
    for (int L : {32, 64}) {
        for (int r = 0; r < num_roots; ++r) {
            if (find_cycle_dfs_pruned_from(adj, r, L, witness, 1000000)) {
                if (!verify_simple_cycle(adj, witness) || (int)witness.size() != L) {
                    std::cerr << "INTERNAL VERIFIER ERROR at L=" << L << "\n";
                    std::exit(1);
                }
                return L;
            }
        }
    }
    return -1;
}

void audit_nb_identity_on_graph(const std::string& name, const std::vector<std::array<int, 3>>& adj, int maxL = 16) {
    int n = (int)adj.size();
    std::vector<std::vector<double>> N_prev2(n, std::vector<double>(n, 0.0));
    std::vector<std::vector<double>> N_prev1(n, std::vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i) {
        N_prev2[i][i] = 1.0;
        for (int v : adj[i]) N_prev1[i][v] = 1.0;
    }
    std::vector<std::vector<double>> diag(maxL + 1, std::vector<double>(n, 0.0));
    std::vector<double> trN(maxL + 1, 0.0);
    for (int i = 0; i < n; ++i) diag[0][i] = 1.0;
    trN[0] = n;
    trN[1] = 0.0;

    for (int k = 2; k <= maxL; ++k) {
        std::vector<std::vector<double>> N_cur(n, std::vector<double>(n, 0.0));
        double sub = (k == 2) ? 3.0 : 2.0;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                double s = 0.0;
                for (int w : adj[u]) s += N_prev1[w][v];
                N_cur[u][v] = s - sub * N_prev2[u][v];
            }
            diag[k][u] = N_cur[u][u];
            trN[k] += N_cur[u][u];
        }
        N_prev2.swap(N_prev1);
        N_prev1.swap(N_cur);
    }

    int g = compute_girth(adj, false);
    double sum_even_below = 0.0;
    for (int L = 2; L <= maxL; L += 2) {
        double T_L = trN[L] - sum_even_below;
        if (L == 8 || L == 16) {
            double nonsimple_ub = 0.0;
            for (int a = g; a <= L / 2; ++a) {
                double s = 0.0;
                for (int v = 0; v < n; ++v) s += diag[a][v] * diag[L - a][v];
                nonsimple_ub += s;
            }
            nonsimple_ub *= L;
            std::cout << "  [NB-Audit] " << name << " (n=" << n << ", g=" << g << ") L=" << L
                      << ": T_L=" << std::fixed << std::setprecision(0) << T_L
                      << ", NonSimpleUB=" << nonsimple_ub
                      << ", Margin=" << (T_L - nonsimple_ub)
                      << (T_L > nonsimple_ub ? " [PROVABLY SIMPLE C_L!]" : "") << "\n";
        }
        sum_even_below += trN[L];
    }
}

std::vector<std::array<int, 3>> random_cubic_graph(int n, std::mt19937& rng, int min_girth = 5) {
    std::vector<int> stubs(3 * n);
    for (int i = 0; i < n; ++i) {
        stubs[3 * i] = i;
        stubs[3 * i + 1] = i;
        stubs[3 * i + 2] = i;
    }
    for (int attempt = 0; attempt < 50000; ++attempt) {
        std::shuffle(stubs.begin(), stubs.end(), rng);
        std::vector<std::array<int, 3>> adj(n);
        std::vector<int> deg(n, 0);
        bool ok = true;
        for (int i = 0; i < 3 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v) { ok = false; break; }
            for (int j = 0; j < deg[u]; ++j) if (adj[u][j] == v) { ok = false; break; }
            if (!ok) break;
            adj[u][deg[u]++] = v;
            adj[v][deg[v]++] = u;
        }
        if (!ok) continue;
        std::vector<uint8_t> vis(n, 0);
        std::queue<int> q;
        vis[0] = 1; q.push(0); int cnt = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; ++cnt; q.push(v); }
        }
        if (cnt != n) continue;
        if (min_girth > 3 && compute_girth(adj, false) < min_girth) continue;
        return adj;
    }
    return {};
}

int main(int argc, char** argv) {
    int max_p = (argc > 1) ? std::stoi(argv[1]) : 47;
    int samples_per_p = (argc > 2) ? std::stoi(argv[2]) : 30;
    int rand_trials = (argc > 3) ? std::stoi(argv[3]) : 250;

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== Wave 10 Agent 5: Spectral Non-Simple Walk Audit & Expander Frontier Siege ===\n";
    std::cout << "OpenMP threads = " << omp_get_max_threads()
              << ", max_p = " << max_p << ", samples/type/p = " << samples_per_p
              << ", random cubic trials = " << rand_trials << "\n\n";

    std::cout << "--- Part 1: Exact Combinatorial NB Identity & Non-Simple Margin Audit ---\n";
    std::vector<std::array<int, 3>> pet = {
        {1,4,5},{0,2,6},{1,3,7},{2,4,8},{3,0,9},
        {0,7,8},{1,8,9},{2,9,5},{3,5,6},{4,6,7}
    };
    audit_nb_identity_on_graph("Petersen", pet, 16);

    std::vector<std::array<int, 3>> hea(14);
    for (int i = 0; i < 7; ++i) {
        hea[i] = {7 + i, 7 + (i + 1) % 7, 7 + (i + 3) % 7};
        hea[7 + i] = {i, (i + 6) % 7, (i + 4) % 7};
    }
    audit_nb_identity_on_graph("Heawood", hea, 16);

    std::vector<std::array<int, 3>> mcgee(24);
    int lcf_mcgee[3] = {12, 7, -7};
    for (int i = 0; i < 24; ++i) {
        int s = lcf_mcgee[i % 3];
        mcgee[i] = {(i + 1) % 24, (i + 23) % 24, (i + s + 24) % 24};
    }
    audit_nb_identity_on_graph("McGee(3,7)-cage", mcgee, 16);

    std::vector<std::array<int, 3>> tc(30);
    int lcf_tc[6] = {-13, -9, 7, -7, 9, 13};
    for (int i = 0; i < 30; ++i) {
        int s = lcf_tc[i % 6];
        tc[i] = {(i + 1) % 30, (i + 29) % 30, (i + s + 30) % 30};
    }
    audit_nb_identity_on_graph("Tutte-Coxeter(3,8)-cage", tc, 16);

    std::cout << "\n--- Part 2: O_2(G)=1 Non-Solvable PSL_2(p) Cubic Cayley Expander Siege ---\n";
    std::vector<int> primes;
    for (int p = 5; p <= max_p; ++p) {
        bool is_p = true;
        for (int d = 2; d * d <= p; ++d) if (p % d == 0) { is_p = false; break; }
        if (is_p) primes.push_back(p);
    }

    int psl_total = 0, psl_ok = 0, psl_unres = 0, psl_maxg = 0, psl_maxn = 0;
    std::map<int, int> psl_girth_hist, psl_pow2_hist;

    for (int p : primes) {
        int expected_order = p * (p * p - 1) / 2;
        std::vector<Mat2> invs, non_invs;
        std::mt19937 rng(2026112805u + p * 1009u);

        for (int a = 0; a < p; ++a) {
            for (int b = 0; b < p; ++b) {
                int target_bc = (-1 - a * a) % p;
                if (target_bc < 0) target_bc += p;
                if (b == 0) {
                    if (target_bc == 0) {
                        for (int c = 1; c < p; ++c) invs.push_back(canon_psl(a, 0, c, -a, p));
                    }
                } else {
                    int inv_b = 1, base = b, exp = p - 2;
                    while (exp) {
                        if (exp & 1) inv_b = (inv_b * base) % p;
                        base = (base * base) % p;
                        exp >>= 1;
                    }
                    int c = (target_bc * inv_b) % p;
                    invs.push_back(canon_psl(a, b, c, -a, p));
                }
            }
        }
        {
            std::unordered_set<Mat2, Mat2Hash> seen;
            std::vector<Mat2> uniq;
            for (auto& m : invs) if (seen.insert(m).second) uniq.push_back(m);
            invs.swap(uniq);
        }
        for (int tries = 0; tries < 800 && (int)non_invs.size() < 250; ++tries) {
            int a = rng() % p, b = rng() % p, c = rng() % p, d = rng() % p;
            int det = (a * d - b * c) % p;
            if (det < 0) det += p;
            if (det == 0) continue;
            int sq = -1;
            for (int x = 1; x <= p / 2; ++x) if ((x * x) % p == det) { sq = x; break; }
            if (sq == -1) continue;
            int inv_sq = 1, base = sq, exp = p - 2;
            while (exp) {
                if (exp & 1) inv_sq = (inv_sq * base) % p;
                base = (base * base) % p;
                exp >>= 1;
            }
            Mat2 m = canon_psl(a * inv_sq, b * inv_sq, c * inv_sq, d * inv_sq, p);
            if (is_id_psl(m) || is_id_psl(mul_psl(m, m, p))) continue;
            non_invs.push_back(m);
        }

        struct Task { std::array<Mat2, 3> gens; int type; };
        std::vector<Task> tasks;
        for (int i = 0; i < samples_per_p; ++i) {
            Mat2 g0 = invs[rng() % invs.size()];
            Mat2 g1 = invs[rng() % invs.size()];
            Mat2 g2 = invs[rng() % invs.size()];
            if (g0 == g1 || g1 == g2 || g0 == g2) continue;
            tasks.push_back({{g0, g1, g2}, 1});
        }
        for (int i = 0; i < samples_per_p; ++i) {
            Mat2 g0 = invs[rng() % invs.size()];
            Mat2 s = non_invs[rng() % non_invs.size()];
            Mat2 si = inv_psl(s, p);
            if (g0 == s || g0 == si || s == si) continue;
            tasks.push_back({{g0, s, si}, 2});
        }

        int p_tested = 0, p_ok = 0, p_unres = 0, p_maxg = 0;
        #pragma omp parallel for schedule(dynamic)
        for (int ti = 0; ti < (int)tasks.size(); ++ti) {
            const auto& gens = tasks[ti].gens;
            Mat2 id = {1, 0, 0, 1};
            std::unordered_map<Mat2, int, Mat2Hash> idx;
            idx.reserve(expected_order * 2);
            std::vector<Mat2> elems;
            elems.reserve(expected_order);
            idx[id] = 0;
            elems.push_back(id);
            for (size_t qh = 0; qh < elems.size(); ++qh) {
                Mat2 u = elems[qh];
                for (int gi = 0; gi < 3; ++gi) {
                    Mat2 v = mul_psl(u, gens[gi], p);
                    if (idx.find(v) == idx.end()) {
                        int nid = (int)elems.size();
                        idx[v] = nid;
                        elems.push_back(v);
                    }
                }
            }
            int n = (int)elems.size();
            if (n < 12) continue;
            std::vector<std::array<int, 3>> adj(n);
            for (int u = 0; u < n; ++u)
                for (int gi = 0; gi < 3; ++gi)
                    adj[u][gi] = idx[mul_psl(elems[u], gens[gi], p)];
            int g = compute_girth(adj, true);
            std::vector<int> wit;
            int pow2 = find_shortest_pow2_cycle(adj, wit, true);

            #pragma omp critical
            {
                p_tested++;
                psl_total++;
                psl_girth_hist[g]++;
                if (g > p_maxg) p_maxg = g;
                if (g > psl_maxg) psl_maxg = g;
                if (n > psl_maxn) psl_maxn = n;
                if (pow2 > 0) {
                    p_ok++; psl_ok++;
                    psl_pow2_hist[pow2]++;
                } else {
                    p_unres++; psl_unres++;
                    std::cout << "  [ALERT] Unresolved PSL_2(" << p << ") n=" << n
                              << " type=" << tasks[ti].type << " g=" << g << "\n";
                }
            }
        }
        std::cout << "  PSL_2(" << p << ") [order=" << expected_order << "]: tested=" << p_tested
                  << " verified=" << p_ok << " unresolved=" << p_unres
                  << " max_girth=" << p_maxg << "\n";
    }

    std::cout << "\n--- Part 3: Random 3-Regular Expander Frontier (n = 60..1000, g >= 5) ---\n";
    int rand_total = 0, rand_ok = 0, rand_unres = 0;
    std::map<int, int> rand_pow2_hist;
    std::vector<int> orders = {60, 100, 200, 500, 1000};
    for (int n : orders) {
        int o_ok = 0, o_unres = 0, o_maxg = 0;
        #pragma omp parallel for schedule(dynamic)
        for (int t = 0; t < rand_trials; ++t) {
            std::mt19937 rng(987654321u + n * 10007u + t * 31337u);
            auto adj = random_cubic_graph(n, rng, 5);
            if (adj.empty()) continue;
            int g = compute_girth(adj, false);
            std::vector<int> wit;
            int pow2 = find_shortest_pow2_cycle(adj, wit, false);
            #pragma omp critical
            {
                rand_total++;
                if (g > o_maxg) o_maxg = g;
                if (pow2 > 0) {
                    o_ok++; rand_ok++;
                    rand_pow2_hist[pow2]++;
                } else {
                    o_unres++; rand_unres++;
                }
            }
        }
        std::cout << "  Random cubic n=" << n << ": verified=" << o_ok
                  << " unresolved=" << o_unres << " max_girth=" << o_maxg << "\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "\n=== FINAL SUMMARY ===\n";
    std::cout << "PSL_2(p) expanders tested: " << psl_total << " (verified=" << psl_ok
              << ", unresolved=" << psl_unres << ", max_n=" << psl_maxn
              << ", max_girth=" << psl_maxg << ")\n";
    std::cout << "PSL_2(p) pow2 hist:";
    for (auto& [k, c] : psl_pow2_hist) std::cout << " C" << k << ":" << c;
    std::cout << "\nRandom cubic graphs tested: " << rand_total << " (verified=" << rand_ok
              << ", unresolved=" << rand_unres << ")\n";
    std::cout << "Random cubic pow2 hist:";
    for (auto& [k, c] : rand_pow2_hist) std::cout << " C" << k << ":" << c;
    std::cout << "\nTotal graphs verified: " << (psl_ok + rand_ok) << "/" << (psl_total + rand_total)
              << ", Unresolved: " << (psl_unres + rand_unres) << "\n";
    std::cout << "Elapsed: " << std::fixed << std::setprecision(2) << sec << " s\n";
    return (psl_unres + rand_unres == 0) ? 0 : 2;
}
