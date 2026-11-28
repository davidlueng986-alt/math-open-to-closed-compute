// jobs/jsp-w8-05-erdos993/erdos993_siege.cpp
// Multi-strategy OpenMP hunter for Erdős Problem #993 (JSP-000826)
// Alavi-Malde-Schwenk-Erdős (1987): Is the independence polynomial of every tree unimodal?
//
// Compile: g++ -O3 -fopenmp -std=c++17 erdos993_siege.cpp -o erdos993_siege
// Usage:   ./erdos993_siege <shard_id> <num_shards> <time_budget_sec>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <omp.h>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Poly {
    vector<double> c;
    double log_scale = 0.0;

    Poly() : c(1, 0.0), log_scale(0.0) {}
    explicit Poly(vector<double> v, double ls = 0.0) : c(std::move(v)), log_scale(ls) {
        normalize();
    }

    void normalize() {
        while (c.size() > 1 && c.back() == 0.0) c.pop_back();
        double mx = 0.0;
        for (double x : c) if (x > mx) mx = x;
        if (mx > 0.0 && (mx > 1e50 || mx < 1e-50)) {
            double inv = 1.0 / mx;
            for (double &x : c) x *= inv;
            log_scale += std::log(mx);
        }
    }
};

static inline Poly poly_mul(const Poly &a, const Poly &b) {
    size_t na = a.c.size(), nb = b.c.size();
    vector<double> r(na + nb - 1, 0.0);
    for (size_t i = 0; i < na; ++i) {
        double ai = a.c[i];
        if (ai == 0.0) continue;
        for (size_t j = 0; j < nb; ++j) r[i + j] += ai * b.c[j];
    }
    return Poly(std::move(r), a.log_scale + b.log_scale);
}

static inline Poly poly_add(const Poly &a, const Poly &b) {
    double ls = std::max(a.log_scale, b.log_scale);
    double sa = std::exp(a.log_scale - ls);
    double sb = std::exp(b.log_scale - ls);
    size_t n = std::max(a.c.size(), b.c.size());
    vector<double> r(n, 0.0);
    for (size_t i = 0; i < a.c.size(); ++i) r[i] += a.c[i] * sa;
    for (size_t i = 0; i < b.c.size(); ++i) r[i] += b.c[i] * sb;
    return Poly(std::move(r), ls);
}

static inline Poly poly_pow(Poly base, int k) {
    Poly res({1.0}, 0.0);
    while (k > 0) {
        if (k & 1) res = poly_mul(res, base);
        k >>= 1;
        if (k > 0) base = poly_mul(base, base);
    }
    return res;
}

struct RootedTree {
    Poly A;
    Poly B;
    int n = 1;
    string desc;
};

static inline RootedTree make_leaf() {
    return RootedTree{Poly({1.0}), Poly({0.0, 1.0}), 1, "L"};
}

static inline RootedTree combine_trees(const vector<pair<const RootedTree*, int>> &children, const string &desc) {
    Poly A({1.0});
    Poly B({0.0, 1.0});
    int total_n = 1;
    for (const auto &p : children) {
        if (p.second <= 0) continue;
        Poly S = poly_add(p.first->A, p.first->B);
        A = poly_mul(A, poly_pow(S, p.second));
        B = poly_mul(B, poly_pow(p.first->A, p.second));
        total_n += p.first->n * p.second;
    }
    return RootedTree{std::move(A), std::move(B), total_n, desc};
}

struct Metrics {
    bool non_unimodal = false;
    double valley = 0.0;        // > 1.0 means NON-UNIMODAL
    double bulk_inv_lc = 0.0;   // max (c[j-1]*c[j+1])/c[j]^2 where c[j] >= 1e-4 * c[mode]
    double max_inv_lc = 0.0;    // unrestricted max (c[j-1]*c[j+1])/c[j]^2
    double right_bump = 0.0;    // max c[j+1]/c[j] for j >= mode + 1 where c[j+1]/c[j] > c[j]/c[j-1]
    int valley_idx = -1;
    int bulk_lc_idx = -1;
    int mode = 0;
    int deg = 0;
};

static inline Metrics eval_poly(const Poly &P) {
    const auto &c = P.c;
    int m = (int)c.size();
    Metrics res;
    res.deg = m - 1;
    if (m <= 2) return res;

    int mode = 0;
    for (int i = 1; i < m; ++i) {
        if (c[i] > c[mode]) mode = i;
    }
    res.mode = mode;
    double peak = c[mode];

    // Strict unimodality check: once strictly decreasing, never strictly increasing
    bool dec = false;
    for (int i = 1; i < m; ++i) {
        if (c[i] < c[i - 1] * (1.0 - 1e-12)) {
            dec = true;
        } else if (dec && c[i] > c[i - 1] * (1.0 + 1e-12)) {
            res.non_unimodal = true;
            double v = c[i] / c[i - 1];
            if (v > res.valley) {
                res.valley = v;
                res.valley_idx = i;
            }
        }
    }

    for (int j = 1; j < m - 1; ++j) {
        if (c[j] > 0.0) {
            double lc = (c[j - 1] * c[j + 1]) / (c[j] * c[j]);
            if (lc > res.max_inv_lc) res.max_inv_lc = lc;
            if (c[j] >= peak * 1e-4 && lc > res.bulk_inv_lc) {
                res.bulk_inv_lc = lc;
                res.bulk_lc_idx = j;
            }
            if (j >= mode + 1 && lc > 1.0) {
                double r = c[j + 1] / c[j];
                if (r > res.right_bump) res.right_bump = r;
            }
        }
    }
    return res;
}

static inline Poly tree_poly_explicit(const vector<int> &parent) {
    int n = (int)parent.size();
    vector<vector<int>> ch(n);
    for (int i = 1; i < n; ++i) ch[parent[i]].push_back(i);
    vector<Poly> A(n), B(n);
    for (int u = n - 1; u >= 0; --u) {
        Poly a({1.0}), b({0.0, 1.0});
        for (int v : ch[u]) {
            Poly s = poly_add(A[v], B[v]);
            a = poly_mul(a, s);
            b = poly_mul(b, A[v]);
        }
        A[u] = std::move(a);
        B[u] = std::move(b);
    }
    return poly_add(A[0], B[0]);
}

int main(int argc, char **argv) {
    int shard_id = (argc > 1) ? atoi(argv[1]) : 0;
    int num_shards = (argc > 2) ? atoi(argv[2]) : 1;
    double time_budget = (argc > 3) ? atof(argv[3]) : 45.0;

    auto t0 = chrono::steady_clock::now();
    atomic<bool> found_counterexample{false};

    double global_best_bulk_lc = 0.0;
    double global_best_right_bump = 0.0;
    double global_best_max_lc = 0.0;
    string global_best_bulk_desc;
    string global_best_bump_desc;
    uint64_t total_tested = 0;

    RootedTree L = make_leaf();
    RootedTree P2 = combine_trees({{&L, 1}}, "P2");
    RootedTree P3 = combine_trees({{&P2, 1}}, "P3");
    RootedTree P4 = combine_trees({{&P3, 1}}, "P4");

    vector<RootedTree> base_pool;
    base_pool.push_back(L);
    base_pool.push_back(P2);
    base_pool.push_back(P3);
    base_pool.push_back(P4);
    for (int s = 2; s <= 15; ++s) base_pool.push_back(combine_trees({{&L, s}}, "K1_" + to_string(s)));
    for (int c = 2; c <= 20; ++c) base_pool.push_back(combine_trees({{&P2, c}}, "B(" + to_string(c) + ")"));
    for (int c = 2; c <= 10; ++c) base_pool.push_back(combine_trees({{&P3, c}}, "P3B(" + to_string(c) + ")"));
    for (int c = 1; c <= 6; ++c) {
        for (int s = 1; s <= 5; ++s) {
            base_pool.push_back(combine_trees({{&P2, c}, {&L, s}}, "M(" + to_string(c) + "," + to_string(s) + ")"));
        }
    }

    int nthreads = omp_get_max_threads();
    printf("[Erdos993 Siege] shard=%d/%d threads=%d budget=%.1fs base_pool=%zu\n",
           shard_id, num_shards, nthreads, time_budget, base_pool.size());
    fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xD1B54A32D192ED03ULL ^ ((uint64_t)(shard_id * 2027 + tid * 97 + 13) * 0x94D049BB133111EBULL));
        vector<RootedTree> pool = base_pool;

        double l_bulk_lc = 0.0, l_bump = 0.0, l_max_lc = 0.0;
        string l_bulk_desc, l_bump_desc;
        uint64_t l_tested = 0;

        // Phase 1 (60% budget): Hierarchical breeding up to n <= 800, optimizing bulk_inv_lc & right_bump
        while (!found_counterexample.load(memory_order_relaxed)) {
            double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (elapsed > time_budget * 0.60) break;

            int num_types = 1 + (int)(rng() % 3);
            vector<pair<const RootedTree*, int>> ch;
            int est_n = 1;
            string d = "R(";
            for (int t = 0; t < num_types; ++t) {
                int idx = (int)(rng() % pool.size());
                int max_cnt = std::max(1, std::min(15, (800 - est_n) / std::max(1, pool[idx].n)));
                int cnt = 1 + (int)(rng() % max_cnt);
                if (est_n + cnt * pool[idx].n > 850) cnt = 1;
                if (est_n + cnt * pool[idx].n > 850) continue;
                ch.push_back({&pool[idx], cnt});
                est_n += cnt * pool[idx].n;
                if (t > 0) d += "+";
                d += to_string(cnt) + "*" + pool[idx].desc;
            }
            d += ")";
            if (ch.empty()) continue;

            RootedTree T = combine_trees(ch, d);
            Poly I = poly_add(T.A, T.B);
            Metrics m = eval_poly(I);
            l_tested++;

            if (m.non_unimodal) {
                found_counterexample.store(true);
                #pragma omp critical
                {
                    printf("!!! COUNTEREXAMPLE CANDIDATE FOUND (BREEDING) !!!\n");
                    printf("n=%d deg=%d mode=%d valley=%.10f (idx=%d) desc=%s\n",
                           T.n, m.deg, m.mode, m.valley, m.valley_idx, T.desc.c_str());
                    fflush(stdout);
                }
            }
            if (m.bulk_inv_lc > l_bulk_lc) {
                l_bulk_lc = m.bulk_inv_lc;
                l_bulk_desc = "n=" + to_string(T.n) + " deg=" + to_string(m.deg) +
                              " mode=" + to_string(m.mode) + " lcidx=" + to_string(m.bulk_lc_idx) + " " + T.desc;
            }
            if (m.right_bump > l_bump) {
                l_bump = m.right_bump;
                l_bump_desc = "n=" + to_string(T.n) + " deg=" + to_string(m.deg) +
                              " mode=" + to_string(m.mode) + " " + T.desc;
            }
            if (m.max_inv_lc > l_max_lc) l_max_lc = m.max_inv_lc;

            if (T.n <= 220 && (m.bulk_inv_lc > 1.001 || m.right_bump > 0.75 || m.max_inv_lc > 5.0)) {
                if (pool.size() < 260) {
                    pool.push_back(std::move(T));
                } else {
                    int rep = (int)base_pool.size() + (int)(rng() % (pool.size() - base_pool.size()));
                    pool[rep] = std::move(T);
                }
            }
        }

        // Phase 2 (40% budget): Simulated annealing on general trees n in [26..140]
        while (!found_counterexample.load(memory_order_relaxed)) {
            double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (elapsed > time_budget) break;

            int n = 26 + (int)(rng() % 115);
            vector<int> parent(n, 0);
            int mode_init = (int)(rng() % 3);
            if (mode_init == 0) {
                // Kadrawi-Levit style seed
                int d = 3 + (int)(rng() % 5);
                int idx = 1;
                vector<int> roots;
                for (int i = 0; i < d && idx < n; ++i) { parent[idx] = 0; roots.push_back(idx++); }
                while (idx + 1 < n) {
                    int r = roots[rng() % roots.size()];
                    parent[idx] = r; parent[idx + 1] = idx; idx += 2;
                }
                while (idx < n) { parent[idx] = (int)(rng() % idx); idx++; }
            } else if (mode_init == 1) {
                // Caterpillar-of-stars seed
                int spine = 3 + (int)(rng() % std::min(15, n / 3));
                for (int i = 1; i < spine; ++i) parent[i] = i - 1;
                for (int i = spine; i < n; ++i) parent[i] = (int)(rng() % spine);
            } else {
                for (int i = 1; i < n; ++i) parent[i] = (int)(rng() % i);
            }

            Metrics cur = eval_poly(tree_poly_explicit(parent));
            l_tested++;
            double cur_score = cur.bulk_inv_lc + 2.0 * cur.right_bump;

            for (int step = 0; step < 350; ++step) {
                if (found_counterexample.load(memory_order_relaxed)) break;
                int u = 1 + (int)(rng() % (n - 1));
                int old_p = parent[u];
                int new_p = (int)(rng() % u);
                if (new_p == old_p) continue;
                parent[u] = new_p;

                Metrics nxt = eval_poly(tree_poly_explicit(parent));
                l_tested++;
                if (nxt.non_unimodal) {
                    found_counterexample.store(true);
                    #pragma omp critical
                    {
                        printf("!!! COUNTEREXAMPLE CANDIDATE FOUND (SA) !!!\n");
                        printf("n=%d deg=%d mode=%d valley=%.10f (idx=%d)\n",
                               n, nxt.deg, nxt.mode, nxt.valley, nxt.valley_idx);
                        printf("parent=[");
                        for (int i = 0; i < n; ++i) printf("%d%s", parent[i], (i + 1 < n ? "," : "]\n"));
                        fflush(stdout);
                    }
                    break;
                }
                if (nxt.bulk_inv_lc > l_bulk_lc) {
                    l_bulk_lc = nxt.bulk_inv_lc;
                    l_bulk_desc = "SA n=" + to_string(n) + " deg=" + to_string(nxt.deg) + " mode=" + to_string(nxt.mode);
                }
                if (nxt.right_bump > l_bump) {
                    l_bump = nxt.right_bump;
                    l_bump_desc = "SA n=" + to_string(n) + " deg=" + to_string(nxt.deg) + " mode=" + to_string(nxt.mode);
                }
                if (nxt.max_inv_lc > l_max_lc) l_max_lc = nxt.max_inv_lc;

                double nxt_score = nxt.bulk_inv_lc + 2.0 * nxt.right_bump;
                double temp = 0.02 * (1.0 - (double)step / 350.0) + 1e-4;
                if (nxt_score >= cur_score || uniform_real_distribution<double>(0.0, 1.0)(rng) < std::exp((nxt_score - cur_score) / temp)) {
                    cur = nxt;
                    cur_score = nxt_score;
                } else {
                    parent[u] = old_p;
                }
            }
        }

        #pragma omp critical
        {
            total_tested += l_tested;
            if (l_bulk_lc > global_best_bulk_lc) {
                global_best_bulk_lc = l_bulk_lc;
                global_best_bulk_desc = l_bulk_desc;
            }
            if (l_bump > global_best_right_bump) {
                global_best_right_bump = l_bump;
                global_best_bump_desc = l_bump_desc;
            }
            if (l_max_lc > global_best_max_lc) global_best_max_lc = l_max_lc;
        }
    }

    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("[Summary shard=%d/%d] tested=%llu elapsed=%.2fs found=%d\n",
           shard_id, num_shards, (unsigned long long)total_tested, elapsed, (int)found_counterexample.load());
    printf("  best_bulk_inv_lc = %.6f (%s)\n", global_best_bulk_lc, global_best_bulk_desc.c_str());
    printf("  best_right_bump  = %.6f (%s)\n", global_best_right_bump, global_best_bump_desc.c_str());
    printf("  best_max_inv_lc  = %.4f\n", global_best_max_lc);
    return 0;
}
