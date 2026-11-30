#include <cstring>
#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <chrono>
#include <cassert>
#include <thread>
#include <atomic>
#include <mutex>

using namespace std;

// WAVE 14 AMBITIOUS STRIKE 1: Direct Construction Hunt for H(2396) = H(4 * 599)
// via Theorem 5 (Egan et al. 2026, b=4 Legendre Quadruple on Z_598 = Z_2 x Z_13 x Z_23)
// with cyclic multiplier subgroup U = <gen> <= (Z/598Z)*.
// Target: sum_{k=0..3} P_{f_k}(d) = -4 for ALL d != 0 in Z_598 (automatically forces row sums {+-2,0,0,0}!).
// Exact zero-float C++17 Parseval-weighted Steepest-Descent ILS-Tabu + Full 598-shift Verification!

struct FlatEdge { int a, j, cnt; };

struct Z598OrbitProblem {
    static constexpr int N = 598;
    int gen;
    int u_ord;
    int M;
    int V;
    vector<int> elem_to_orb, orb_rep, orb_size;
    vector<vector<FlatEdge>> fwd_flat, bwd_flat;

    Z598OrbitProblem(int gen_) : gen(gen_) {
        vector<int> U;
        int cur = 1;
        while (true) {
            U.push_back(cur);
            cur = (cur * gen) % N;
            if (cur == 1) break;
        }
        u_ord = (int)U.size();

        elem_to_orb.assign(N, -1);
        for (int x = 0; x < N; ++x) {
            if (elem_to_orb[x] == -1) {
                int oid = (int)orb_rep.size();
                orb_rep.push_back(x);
                int cnt = 0;
                for (int mult : U) {
                    int y = (x * mult) % N;
                    if (elem_to_orb[y] == -1) {
                        elem_to_orb[y] = oid;
                        cnt++;
                    }
                }
                orb_size.push_back(cnt);
            }
        }
        M = (int)orb_rep.size();
        V = 4 * M;
        assert(orb_rep[0] == 0 && orb_size[0] == 1);

        vector<int> T(M * M * M, 0);
        for (int a = 0; a < M; ++a) {
            int va = orb_rep[a];
            for (int x = 0; x < N; ++x) {
                int i = elem_to_orb[x];
                int j = elem_to_orb[(x + va) % N];
                T[(a * M + i) * M + j]++;
            }
        }
        fwd_flat.resize(M);
        bwd_flat.resize(M);
        for (int i = 0; i < M; ++i) {
            for (int a = 1; a < M; ++a) {
                for (int j = 0; j < M; ++j) {
                    int cf = T[(a * M + i) * M + j];
                    if (cf > 0 && j != i) fwd_flat[i].push_back({a, j, cf});
                    int cb = T[(a * M + j) * M + i];
                    if (cb > 0 && j != i) bwd_flat[i].push_back({a, j, cb});
                }
            }
        }
    }

    vector<int> compute_paf(const vector<int>& c) const {
        vector<int> paf(M, 0);
        for (int a = 1; a < M; ++a) {
            int va = orb_rep[a];
            int s = 0;
            for (int k = 0; k < 4; ++k) {
                const int* ck = &c[k * M];
                for (int x = 0; x < N; ++x) {
                    s += ck[elem_to_orb[x]] * ck[elem_to_orb[(x + va) % N]];
                }
            }
            paf[a] = s;
        }
        return paf;
    }

    int64_t compute_E_full(const vector<int>& paf) const {
        int64_t E = 0;
        for (int a = 1; a < M; ++a) {
            int64_t diff = paf[a] + 4;
            E += (int64_t)orb_size[a] * diff * diff;
        }
        return E;
    }

    inline int64_t eval_flip_dp(const vector<int>& c, const vector<int>& paf, int idx, int* dp) const {
        memset(dp, 0, sizeof(int) * M);
        int k = idx / M;
        int i = idx % M;
        int neg2v = -2 * c[idx];
        const int* ck = &c[k * M];

        for (const auto& e : fwd_flat[i]) dp[e.a] += e.cnt * ck[e.j];
        for (const auto& e : bwd_flat[i]) dp[e.a] += e.cnt * ck[e.j];

        int64_t dE = 0;
        for (int a = 1; a < M; ++a) {
            int d = dp[a] * neg2v;
            dp[a] = d;
            if (d != 0) {
                int64_t diff = paf[a] + 4;
                dE += (int64_t)orb_size[a] * (int64_t)d * (2 * diff + d);
            }
        }
        return dE;
    }

    int64_t verify_full_group(const vector<int>& c) const {
        vector<int> f(4 * N);
        for (int k = 0; k < 4; ++k)
            for (int x = 0; x < N; ++x)
                f[k * N + x] = c[k * M + elem_to_orb[x]];
        int64_t full_E = 0;
        for (int d = 1; d < N; ++d) {
            int s = 0;
            for (int k = 0; k < 4; ++k) {
                const int* fk = &f[k * N];
                for (int x = 0; x < N; ++x) s += fk[x] * fk[(x + d) % N];
            }
            int64_t diff = s + 4;
            full_E += diff * diff;
        }
        return full_E;
    }
};

void solve_z598(int gen, int max_ms, int num_threads, uint64_t base_seed) {
    Z598OrbitProblem P(gen);
    int M = P.M, V = P.V;

    atomic<bool> solved(false);
    mutex mtx;
    int64_t global_best_E = 1e18;
    vector<int> global_best_c(V);
    atomic<int64_t> total_steps(0);
    atomic<int> total_restarts(0);

    auto t_start = chrono::steady_clock::now();

    auto worker = [&](int tid) {
        mt19937_64 rng(base_seed + (uint64_t)tid * 0x9e3779b97f4a7c15ULL);
        vector<int> c(V), dp(M), best_dp(M);
        vector<int> tabu(V, 0);

        while (!solved.load(memory_order_relaxed)) {
            auto now = chrono::steady_clock::now();
            if (chrono::duration_cast<chrono::milliseconds>(now - t_start).count() >= max_ms) break;
            total_restarts.fetch_add(1, memory_order_relaxed);

            for (int i = 0; i < V; ++i) c[i] = (rng() & 1) ? 1 : -1;
            vector<int> paf = P.compute_paf(c);
            int64_t E = P.compute_E_full(paf);
            int64_t run_best_E = E;
            vector<int> run_best_c = c;

            int step = 0;
            for (int kick = 0; kick < 24; ++kick) {
                if (E == 0 || solved.load(memory_order_relaxed)) break;
                auto ct = chrono::steady_clock::now();
                if (chrono::duration_cast<chrono::milliseconds>(ct - t_start).count() >= max_ms) break;

                if (kick > 0) {
                    c = run_best_c;
                    paf = P.compute_paf(c);
                    E = run_best_E;
                    int k_flips = 3 + (rng() % 7);
                    for (int f = 0; f < k_flips; ++f) {
                        int idx = rng() % V;
                        int64_t dE = P.eval_flip_dp(c, paf, idx, dp.data());
                        c[idx] = -c[idx];
                        for (int a = 1; a < M; ++a) paf[a] += dp[a];
                        E += dE;
                    }
                }

                fill(tabu.begin(), tabu.end(), 0);
                int no_imp = 0;
                while (no_imp < 400 && !solved.load(memory_order_relaxed)) {
                    step++;
                    if ((step & 127) == 0) {
                        auto tnow = chrono::steady_clock::now();
                        if (chrono::duration_cast<chrono::milliseconds>(tnow - t_start).count() >= max_ms) break;
                    }
                    total_steps.fetch_add(1, memory_order_relaxed);

                    int best_idx = -1;
                    int64_t best_dE = 1e18;
                    int ties = 0;
                    for (int idx = 0; idx < V; ++idx) {
                        int64_t dE = P.eval_flip_dp(c, paf, idx, dp.data());
                        bool is_tabu = (tabu[idx] > step);
                        if (is_tabu && E + dE >= run_best_E) continue;
                        if (dE < best_dE) {
                            best_dE = dE; best_idx = idx; ties = 1;
                            memcpy(best_dp.data(), dp.data(), sizeof(int) * M);
                        } else if (dE == best_dE) {
                            ties++;
                            if (rng() % ties == 0) {
                                best_idx = idx;
                                memcpy(best_dp.data(), dp.data(), sizeof(int) * M);
                            }
                        }
                    }
                    if (best_idx == -1) break;
                    c[best_idx] = -c[best_idx];
                    for (int a = 1; a < M; ++a) paf[a] += best_dp[a];
                    E += best_dE;
                    tabu[best_idx] = step + 5 + (rng() % 11);

                    if (E < run_best_E) {
                        run_best_E = E;
                        run_best_c = c;
                        no_imp = 0;
                        if (E == 0) { solved.store(true); break; }
                    } else {
                        no_imp++;
                    }
                }
            }

            {
                lock_guard<mutex> lk(mtx);
                if (run_best_E < global_best_E) {
                    global_best_E = run_best_E;
                    global_best_c = run_best_c;
                }
            }
        }
    };

    vector<thread> threads;
    for (int t = 0; t < num_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    auto t_end = chrono::steady_clock::now();
    auto ms = chrono::duration_cast<chrono::milliseconds>(t_end - t_start).count();

    auto check_paf = P.compute_paf(global_best_c);
    int64_t check_full_E = P.compute_E_full(check_paf);
    int64_t check_orb_E = 0;
    for (int a = 1; a < M; ++a) {
        int64_t diff = check_paf[a] + 4;
        check_orb_E += diff * diff;
    }

    int row_sums[4] = {0,0,0,0};
    for (int k = 0; k < 4; ++k)
        for (int i = 0; i < M; ++i)
            row_sums[k] += P.orb_size[i] * global_best_c[k * M + i];

    cout << "Z_598 (b=4) |U|=" << P.u_ord << " gen=" << gen << " (r=" << M << ", bits=" << V
         << ", threads=" << num_threads << ") | best_E_full=" << check_full_E << " (orb_E=" << check_orb_E
         << ") | row_sums=(" << row_sums[0] << "," << row_sums[1] << "," << row_sums[2] << "," << row_sums[3] << ")"
         << " | restarts=" << total_restarts.load() << " | steps=" << total_steps.load()
         << " | time=" << ms << "ms";
    if (check_full_E == 0) {
        int64_t vE = P.verify_full_group(global_best_c);
        cout << " | FULL_598_VERIFIED_E=" << vE << " [H(2396) EXACT SOLUTION!!]";
    } else {
        cout << " [BLOCKED]";
    }
    cout << endl;
    if (check_full_E == 0) {
        cout << "    H(2396) WITNESS ORBIT SIGNS (4 gens x " << M << " orbits):" << endl;
        for (int k = 0; k < 4; ++k) {
            cout << "      gen" << k << ": ";
            for (int i = 0; i < M; ++i) cout << (global_best_c[k * M + i] > 0 ? '+' : '-');
            cout << endl;
        }
    }
}

int main(int argc, char** argv) {
    if (argc == 5) {
        int gen = atoi(argv[1]);
        int ms = atoi(argv[2]);
        int nth = atoi(argv[3]);
        uint64_t seed = strtoull(argv[4], nullptr, 10);
        solve_z598(gen, ms, nth, seed);
        return 0;
    }
    cerr << "Usage: wave14_h2396_z598 gen max_ms threads seed" << endl;
    return 1;
}
