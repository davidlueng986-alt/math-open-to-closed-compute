#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Wave 9 Agent 5 — OpenMP C++20 Cubic Cayley & Ramanujan Expander Hunter for Erdős Problem #64
// Tests cubic Cayley graphs (both Type I {a,b,c} and Type II {a,s,s^-1}) of:
//   PSL_2(p) for primes p in [5..max_p] (canonical cubic Ramanujan expanders across girths 3..18)
// Independently verifies every found 2^k-cycle (simple, valid edges, length in {4,8,16,32,64}).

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

int compute_girth(const std::vector<std::array<int, 3>>& adj) {
    int n = (int)adj.size();
    std::vector<int> dist(n, -1), parent(n, -1);
    std::queue<int> q;
    dist[0] = 0;
    q.push(0);
    int best = 1e9;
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
    return best;
}

bool verify_simple_cycle(const std::vector<std::array<int, 3>>& adj, const std::vector<int>& cyc) {
    int L = (int)cyc.size();
    if (L < 3) return false;
    std::unordered_set<int> seen;
    seen.reserve(L * 2);
    for (int i = 0; i < L; ++i) {
        int u = cyc[i], v = cyc[(i + 1) % L];
        if (!seen.insert(u).second) return false;
        bool ok = false;
        for (int w : adj[u]) if (w == v) { ok = true; break; }
        if (!ok) return false;
    }
    return true;
}

bool find_cycle_exact_mitm(const std::vector<std::array<int, 3>>& adj, int target, std::vector<int>& out_cyc) {
    int n = (int)adj.size();
    if (target > n) return false;
    int half = target / 2;
    std::unordered_map<int, std::vector<std::vector<int>>> by_end;
    std::vector<int> cur;
    cur.reserve(half + 1);
    cur.push_back(0);
    std::vector<uint8_t> vis(n, 0);
    vis[0] = 1;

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
    return dfs(dfs, 0, 0);
}

bool find_cycle_dfs_pruned(const std::vector<std::array<int, 3>>& adj, int target,
                           std::vector<int>& out_cyc, int max_nodes = 1000000) {
    int n = (int)adj.size();
    if (target > n) return false;
    std::vector<int> dist0(n, 1e9);
    std::queue<int> q;
    dist0[0] = 0; q.push(0);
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
    cur.push_back(0);
    vis[0] = 1;
    int nodes = 0;

    auto dfs = [&](auto&& self, int u, int d) -> bool {
        if (++nodes > max_nodes) return false;
        int rem = target - d;
        if (dist0[u] > rem) return false;
        if (rem == 1) {
            for (int v : adj[u]) {
                if (v == 0) {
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
    return dfs(dfs, 0, 0);
}

int find_shortest_pow2_cycle(const std::vector<std::array<int, 3>>& adj, std::vector<int>& witness) {
    for (int L : {4, 8, 16}) {
        if (find_cycle_exact_mitm(adj, L, witness)) {
            if (!verify_simple_cycle(adj, witness) || (int)witness.size() != L) {
                std::cerr << "INTERNAL VERIFIER ERROR at L=" << L << "\n";
                std::exit(1);
            }
            return L;
        }
    }
    for (int L : {32, 64}) {
        if (find_cycle_dfs_pruned(adj, L, witness, 1000000)) {
            if (!verify_simple_cycle(adj, witness) || (int)witness.size() != L) {
                std::cerr << "INTERNAL VERIFIER ERROR at L=" << L << "\n";
                std::exit(1);
            }
            return L;
        }
    }
    return -1;
}

struct Stats {
    int total_tested = 0;
    int verified_pow2 = 0;
    int unresolved = 0;
    std::map<int, int> girth_hist;
    std::map<int, int> pow2_hist;
    int max_girth = 0;
    int max_n = 0;
};

int main(int argc, char** argv) {
    int max_p = (argc > 1) ? std::stoi(argv[1]) : 37;
    int samples_per_p = (argc > 2) ? std::stoi(argv[2]) : 40;

    std::vector<int> primes;
    for (int p = 5; p <= max_p; ++p) {
        bool is_p = true;
        for (int d = 2; d * d <= p; ++d) if (p % d == 0) { is_p = false; break; }
        if (is_p) primes.push_back(p);
    }

    auto t0 = std::chrono::steady_clock::now();
    Stats global_stats;

    std::cout << "=== Wave 9 Agent 5: PSL_2(p) Cubic Cayley Ramanujan Expander Hunter ===\n";
    std::cout << "Primes up to " << max_p << ", samples/type/prime = " << samples_per_p
              << ", OpenMP threads = " << omp_get_max_threads() << "\n";

    for (int p : primes) {
        int expected_order = p * (p * p - 1) / 2;
        std::vector<Mat2> invs;
        std::vector<Mat2> non_invs;
        std::mt19937 rng(20261128u + p * 1009u);

        for (int a = 0; a < p; ++a) {
            for (int b = 0; b < p; ++b) {
                int target_bc = (-1 - a * a) % p;
                if (target_bc < 0) target_bc += p;
                if (b == 0) {
                    if (target_bc == 0) {
                        for (int c = 1; c < p; ++c) {
                            invs.push_back(canon_psl(a, 0, c, -a, p));
                        }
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

        for (int tries = 0; tries < 600 && (int)non_invs.size() < 250; ++tries) {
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
            if (is_id_psl(m)) continue;
            if (is_id_psl(mul_psl(m, m, p))) continue;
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
            for (int u = 0; u < n; ++u) {
                for (int gi = 0; gi < 3; ++gi) {
                    adj[u][gi] = idx[mul_psl(elems[u], gens[gi], p)];
                }
            }
            int g = compute_girth(adj);
            std::vector<int> wit;
            int pow2 = find_shortest_pow2_cycle(adj, wit);

            #pragma omp critical
            {
                p_tested++;
                global_stats.total_tested++;
                global_stats.girth_hist[g]++;
                if (g > p_maxg) p_maxg = g;
                if (g > global_stats.max_girth) global_stats.max_girth = g;
                if (n > global_stats.max_n) global_stats.max_n = n;
                if (pow2 > 0) {
                    p_ok++;
                    global_stats.verified_pow2++;
                    global_stats.pow2_hist[pow2]++;
                } else {
                    p_unres++;
                    global_stats.unresolved++;
                    std::cout << "  [ALERT] Unresolved PSL_2(" << p << ") n=" << n
                              << " type=" << tasks[ti].type << " girth=" << g << "\n";
                }
            }
        }
        std::cout << "PSL_2(" << p << ") [order=" << expected_order << "]: tested=" << p_tested
                  << " verified_pow2=" << p_ok << " unresolved=" << p_unres
                  << " max_girth=" << p_maxg << "\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "\n=== SUMMARY ===\n";
    std::cout << "Total cubic Cayley graphs tested: " << global_stats.total_tested << "\n";
    std::cout << "Independently verified pow2-cycle: " << global_stats.verified_pow2 << "\n";
    std::cout << "Unresolved (potential counterexamples): " << global_stats.unresolved << "\n";
    std::cout << "Max order n: " << global_stats.max_n << ", Max girth: " << global_stats.max_girth << "\n";
    std::cout << "Girth distribution:";
    for (auto& [g, c] : global_stats.girth_hist) std::cout << " g=" << g << ":" << c;
    std::cout << "\nShortest verified 2^k-cycle distribution:";
    for (auto& [k, c] : global_stats.pow2_hist) std::cout << " C" << k << ":" << c;
    std::cout << "\nElapsed: " << sec << " s\n";
    return (global_stats.unresolved == 0) ? 0 : 2;
}
