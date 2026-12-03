#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

using i64 = long long;
using u64 = uint64_t;

static constexpr int V = 594;
static constexpr int TARGET_IN_S = -20;
static constexpr int TARGET_OUT_S = 4;

// Group abstraction for order 594:
//   is_cyclic == true:  G = Z_594, S = {x : x % 6 == 0} (order 99, index 6)
//   is_cyclic == false: G = Z_2 x F_3^2 x F_3 x Z_11, S = {z2 == 0 && z == 0} (order 99, index 6)
struct Group594 {
    bool is_cyclic = true;
    std::array<int, V> add_tbl[V];
    std::array<int, V> neg_tbl;
    std::array<int, V> in_S;
    std::array<int, V> coset6; // 0..5

    static int enc_nc(int z2, int x, int y, int z, int z11) {
        return (((z2 * 3 + x) * 3 + y) * 3 + z) * 11 + z11;
    }
    static void dec_nc(int id, int& z2, int& x, int& y, int& z, int& z11) {
        z11 = id % 11; id /= 11;
        z = id % 3; id /= 3;
        y = id % 3; id /= 3;
        x = id % 3; id /= 3;
        z2 = id;
    }

    void init(bool cyclic) {
        is_cyclic = cyclic;
        if (cyclic) {
            for (int a = 0; a < V; ++a) {
                neg_tbl[a] = (V - a) % V;
                in_S[a] = (a % 6 == 0) ? 1 : 0;
                coset6[a] = a % 6;
                for (int b = 0; b < V; ++b) {
                    add_tbl[a][b] = (a + b) % V;
                }
            }
        } else {
            for (int a = 0; a < V; ++a) {
                int a2, ax, ay, az, a11;
                dec_nc(a, a2, ax, ay, az, a11);
                neg_tbl[a] = enc_nc(a2, (3 - ax) % 3, (3 - ay) % 3, (3 - az) % 3, (11 - a11) % 11);
                in_S[a] = (a2 == 0 && az == 0) ? 1 : 0;
                coset6[a] = a2 * 3 + az;
                for (int b = 0; b < V; ++b) {
                    int b2, bx, by, bz, b11;
                    dec_nc(b, b2, bx, by, bz, b11);
                    add_tbl[a][b] = enc_nc((a2 + b2) % 2, (ax + bx) % 3, (ay + by) % 3, (az + bz) % 3, (a11 + b11) % 11);
                }
            }
        }
    }
};

struct OrbitModel {
    std::string mode;
    Group594 G;
    int ordH = 0;
    int R = 0; // number of orbits
    int L = 0; // number of lag orbits
    std::vector<int> orb_of;
    std::vector<int> w;
    std::vector<int> lags;
    std::vector<int> lag_target; // -20 or +4
    std::vector<std::vector<int>> S_flat; // L x (R*R) symmetric off-diag coeff
    std::vector<std::vector<int>> diagC;  // L x R
    std::vector<std::vector<std::vector<std::pair<int, int>>>> adj;
    std::vector<std::array<int, 6>> coset_w;
};

static std::vector<std::array<int, V>> gen_cyclic_aut(const std::vector<int>& gens) {
    std::set<int> H = {1};
    std::vector<int> q = {1};
    while (!q.empty()) {
        int x = q.back(); q.pop_back();
        for (int g : gens) {
            int y = (x * g) % V;
            if (!H.count(y)) { H.insert(y); q.push_back(y); }
        }
    }
    std::vector<std::array<int, V>> maps;
    for (int h : H) {
        std::array<int, V> mp;
        for (int x = 0; x < V; ++x) mp[x] = (x * h) % V;
        maps.push_back(mp);
    }
    return maps;
}

struct NCGen {
    int a00, a01, a10, a11, c, m11;
    bool operator<(const NCGen& o) const {
        return std::tie(a00, a01, a10, a11, c, m11) < std::tie(o.a00, o.a01, o.a10, o.a11, o.c, o.m11);
    }
};

static NCGen compose_nc(const NCGen& A, const NCGen& B) {
    return {
        (A.a00 * B.a00 + A.a01 * B.a10) % 3,
        (A.a00 * B.a01 + A.a01 * B.a11) % 3,
        (A.a10 * B.a00 + A.a11 * B.a10) % 3,
        (A.a10 * B.a01 + A.a11 * B.a11) % 3,
        (A.c * B.c) % 3,
        (A.m11 * B.m11) % 11
    };
}

static std::vector<std::array<int, V>> gen_nc_aut(const std::vector<NCGen>& gens) {
    NCGen id = {1, 0, 0, 1, 1, 1};
    std::set<NCGen> H = {id};
    std::vector<NCGen> q = {id};
    while (!q.empty()) {
        NCGen cur = q.back(); q.pop_back();
        for (const auto& g : gens) {
            NCGen nxt = compose_nc(cur, g);
            if (!H.count(nxt)) { H.insert(nxt); q.push_back(nxt); }
        }
    }
    std::vector<std::array<int, V>> maps;
    for (const auto& h : H) {
        std::array<int, V> mp;
        for (int id_x = 0; id_x < V; ++id_x) {
            int z2, x, y, z, z11;
            Group594::dec_nc(id_x, z2, x, y, z, z11);
            int nx = (h.a00 * x + h.a01 * y) % 3;
            int ny = (h.a10 * x + h.a11 * y) % 3;
            int nz = (h.c * z) % 3;
            int n11 = (h.m11 * z11) % 11;
            mp[id_x] = Group594::enc_nc(z2, nx, ny, nz, n11);
        }
        maps.push_back(mp);
    }
    return maps;
}

static OrbitModel build_model(const std::string& mode) {
    OrbitModel M;
    M.mode = mode;
    std::vector<std::array<int, V>> auts;
    if (mode == "H594_2") {
        M.G.init(true);
        auts = gen_cyclic_aut({53, 163});
    } else if (mode == "H594_3") {
        M.G.init(true);
        auts = gen_cyclic_aut({593, 433});
    } else if (mode == "NC40_A") {
        M.G.init(false);
        auts = gen_nc_aut({{0, 1, 1, 1, 2, 10}, {1, 0, 0, 1, 1, 4}});
    } else if (mode == "NC40_B") {
        M.G.init(false);
        auts = gen_nc_aut({{0, 2, 1, 0, 1, 1}, {1, 0, 0, 1, 2, 10}, {1, 0, 0, 1, 1, 4}});
    } else if (mode == "NC40_C") {
        M.G.init(false);
        auts = gen_nc_aut({{0, 2, 1, 0, 1, 1}, {1, 0, 0, 1, 2, 1}, {1, 0, 0, 1, 1, 4}});
    } else if (mode == "NC20_A") {
        M.G.init(false);
        auts = gen_nc_aut({{0, 2, 1, 0, 2, 4}});
    } else {
        std::cerr << "Unknown mode: " << mode << "\n";
        std::exit(1);
    }

    M.ordH = (int)auts.size();
    M.orb_of.assign(V, -1);
    int r_id = 0;
    for (int x = 0; x < V; ++x) {
        if (M.orb_of[x] == -1) {
            int cnt = 0;
            std::array<int, 6> cw = {0, 0, 0, 0, 0, 0};
            for (const auto& mp : auts) {
                int y = mp[x];
                if (M.orb_of[y] == -1) {
                    M.orb_of[y] = r_id;
                    cnt++;
                    cw[M.G.coset6[y]]++;
                }
            }
            M.w.push_back(cnt);
            M.coset_w.push_back(cw);
            r_id++;
        }
    }
    M.R = r_id;

    std::vector<int> lvis(V, 0);
    lvis[0] = 1;
    for (int s = 1; s < V; ++s) {
        if (!lvis[s]) {
            int mn = V;
            for (const auto& mp : auts) {
                int y1 = mp[s];
                int y2 = M.G.neg_tbl[y1];
                lvis[y1] = lvis[y2] = 1;
                mn = std::min(mn, std::min(y1, y2));
            }
            M.lags.push_back(mn);
            M.lag_target.push_back(M.G.in_S[mn] ? TARGET_IN_S : TARGET_OUT_S);
        }
    }
    M.L = (int)M.lags.size();

    M.S_flat.assign(M.L, std::vector<int>(M.R * M.R, 0));
    M.diagC.assign(M.L, std::vector<int>(M.R, 0));
    M.adj.assign(M.L, std::vector<std::vector<std::pair<int, int>>>(M.R));

    for (int l = 0; l < M.L; ++l) {
        int s = M.lags[l];
        for (int x = 0; x < V; ++x) {
            int i = M.orb_of[x];
            int j = M.orb_of[M.G.add_tbl[x][s]];
            if (i == j) {
                M.diagC[l][i]++;
            } else {
                M.S_flat[l][i * M.R + j]++;
                M.S_flat[l][j * M.R + i]++;
            }
        }
        for (int i = 0; i < M.R; ++i) {
            for (int j = 0; j < M.R; ++j) {
                int c = M.S_flat[l][i * M.R + j];
                if (c != 0) M.adj[l][i].push_back({j, c});
            }
        }
    }
    return M;
}

static bool verify_full_594(const OrbitModel& M, const std::array<std::vector<int>, 4>& seqs) {
    std::array<std::array<int, V>, 4> full;
    for (int f = 0; f < 4; ++f) {
        for (int x = 0; x < V; ++x) {
            int v = seqs[f][M.orb_of[x]];
            if (v != 1 && v != -1) return false;
            full[f][x] = v;
        }
    }
    for (int d = 1; d < V; ++d) {
        int sum_paf = 0;
        for (int f = 0; f < 4; ++f) {
            for (int x = 0; x < V; ++x) {
                sum_paf += full[f][x] * full[f][M.G.add_tbl[x][d]];
            }
        }
        int target = M.G.in_S[d] ? TARGET_IN_S : TARGET_OUT_S;
        if (sum_paf != target) return false;
    }
    return true;
}

struct WorkerResult {
    bool solved = false;
    i64 best_E = (1LL << 62);
    i64 best_max_err = (1LL << 62);
    i64 steps_done = 0;
    std::array<std::vector<int>, 4> best_seqs;
};

static void run_worker(const OrbitModel& M, int tid, u64 seed, int seconds_limit,
                       std::atomic<bool>& global_found, WorkerResult& out) {
    std::mt19937_64 rng(seed);
    const int R = M.R, L = M.L;
    auto t_start = std::chrono::steady_clock::now();

    std::array<std::vector<int>, 4> a;
    for (int f = 0; f < 4; ++f) a[f].assign(R, 1);

    std::vector<i64> paf_sum(L, 0);
    std::array<std::vector<std::vector<i64>>, 4> dot;
    for (int f = 0; f < 4; ++f) dot[f].assign(L, std::vector<i64>(R, 0));

    auto init_state = [&]() -> i64 {
        for (int f = 0; f < 4; ++f)
            for (int i = 0; i < R; ++i)
                a[f][i] = (rng() & 1) ? 1 : -1;

        for (int l = 0; l < L; ++l) {
            i64 tot = 0;
            for (int f = 0; f < 4; ++f) {
                i64 pf2 = 0;
                for (int i = 0; i < R; ++i) {
                    i64 d = 0;
                    for (const auto& [j, c] : M.adj[l][i]) d += (i64)c * a[f][j];
                    dot[f][l][i] = d;
                    pf2 += d * a[f][i];
                    tot += M.diagC[l][i];
                }
                tot += pf2 / 2;
            }
            paf_sum[l] = tot;
        }
        i64 E = 0;
        for (int l = 0; l < L; ++l) {
            i64 err = paf_sum[l] - M.lag_target[l];
            E += err * err;
        }
        return E;
    };

    auto apply_flip = [&](int f, int k) {
        int old_v = a[f][k];
        for (int l = 0; l < L; ++l) {
            paf_sum[l] += -2LL * old_v * dot[f][l][k];
            for (const auto& [j, c] : M.adj[l][k]) {
                dot[f][l][j] -= 2LL * c * old_v;
            }
        }
        a[f][k] = -old_v;
    };

    int tenure = std::max(5, R / 5);
    std::array<std::vector<int>, 4> tabu;
    for (int f = 0; f < 4; ++f) tabu[f].assign(R, 0);

    while (!global_found.load(std::memory_order_relaxed)) {
        auto now = std::chrono::steady_clock::now();
        if (std::chrono::duration_cast<std::chrono::seconds>(now - t_start).count() >= seconds_limit)
            break;

        i64 E = init_state();
        for (int f = 0; f < 4; ++f) std::fill(tabu[f].begin(), tabu[f].end(), 0);
        i64 local_best = E;
        int stag = 0;

        const int MAX_STEPS = 40000;
        for (int step = 1; step <= MAX_STEPS && !global_found.load(std::memory_order_relaxed); ++step) {
            out.steps_done++;
            if (E < out.best_E) {
                out.best_E = E;
                i64 mx = 0;
                for (int l = 0; l < L; ++l) mx = std::max(mx, std::abs(paf_sum[l] - M.lag_target[l]));
                out.best_max_err = mx;
                out.best_seqs = a;
            }
            if (E == 0) {
                if (verify_full_594(M, a)) {
                    out.solved = true;
                    out.best_E = 0;
                    out.best_max_err = 0;
                    out.best_seqs = a;
                    global_found.store(true, std::memory_order_relaxed);
                    return;
                }
            }
            if (E < local_best) { local_best = E; stag = 0; }
            else stag++;

            if (stag >= 350) {
                stag = 0;
                int kicks = 2 + (int)(rng() % 3);
                for (int kk = 0; kk < kicks; ++kk) {
                    int rf = (int)(rng() & 3);
                    int rk = (int)(rng() % R);
                    apply_flip(rf, rk);
                }
                E = 0;
                for (int l = 0; l < L; ++l) {
                    i64 err = paf_sum[l] - M.lag_target[l];
                    E += err * err;
                }
                continue;
            }

            int best_f = -1, best_k = -1;
            i64 best_dE = (1LL << 62);
            for (int f = 0; f < 4; ++f) {
                for (int k = 0; k < R; ++k) {
                    i64 dE = 0;
                    int afk = a[f][k];
                    for (int l = 0; l < L; ++l) {
                        i64 ds = -2LL * afk * dot[f][l][k];
                        i64 old_err = paf_sum[l] - M.lag_target[l];
                        dE += ds * (2 * old_err + ds);
                    }
                    bool is_tabu = (tabu[f][k] >= step);
                    bool aspir = (E + dE < out.best_E);
                    if (!is_tabu || aspir) {
                        if (dE < best_dE || (dE == best_dE && (rng() & 1))) {
                            best_dE = dE; best_f = f; best_k = k;
                        }
                    }
                }
            }

            if (best_dE > 0 && E <= 2500 && R <= 48) {
                int best2_f = -1, best2_i = -1, best2_j = -1;
                i64 best2_dE = best_dE;
                int f = (int)(rng() & 3);
                for (int i = 0; i < R; ++i) {
                    int ai = a[f][i];
                    for (int j = i + 1; j < R; ++j) {
                        int aj = a[f][j];
                        i64 dE2 = 0;
                        for (int l = 0; l < L; ++l) {
                            i64 sij = M.S_flat[l][i * R + j];
                            i64 ds = -2LL * ai * dot[f][l][i] - 2LL * aj * dot[f][l][j] + 4LL * ai * aj * sij;
                            i64 old_err = paf_sum[l] - M.lag_target[l];
                            dE2 += ds * (2 * old_err + ds);
                        }
                        if (dE2 < best2_dE) {
                            best2_dE = dE2; best2_f = f; best2_i = i; best2_j = j;
                        }
                    }
                }
                if (best2_f != -1) {
                    apply_flip(best2_f, best2_i);
                    apply_flip(best2_f, best2_j);
                    tabu[best2_f][best2_i] = step + tenure + (int)(rng() % 5);
                    tabu[best2_f][best2_j] = step + tenure + (int)(rng() % 5);
                    E += best2_dE;
                    continue;
                }
            }

            if (best_f == -1) break;
            apply_flip(best_f, best_k);
            tabu[best_f][best_k] = step + tenure + (int)(rng() % 5);
            E += best_dE;

            if ((step & 4095) == 0) {
                auto nw = std::chrono::steady_clock::now();
                if (std::chrono::duration_cast<std::chrono::seconds>(nw - t_start).count() >= seconds_limit)
                    break;
            }
        }
    }
    (void)tid;
}

int main(int argc, char** argv) {
    std::string mode = "NC40_A";
    int threads = 4;
    int seconds = 5;
    u64 base_seed = 20261203ULL;

    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (std::string(argv[i]) == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (std::string(argv[i]) == "--seconds" && i + 1 < argc) seconds = std::atoi(argv[++i]);
        else if (std::string(argv[i]) == "--seed" && i + 1 < argc) base_seed = std::strtoull(argv[++i], nullptr, 10);
    }

    OrbitModel M = build_model(mode);
    std::atomic<bool> global_found{false};
    std::vector<WorkerResult> results(threads);
    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back(run_worker, std::cref(M), t, base_seed + (u64)t * 1000003ULL,
                          seconds, std::ref(global_found), std::ref(results[t]));
    }
    for (auto& th : pool) th.join();

    bool solved = false;
    i64 best_E = (1LL << 62), best_max = (1LL << 62), tot_steps = 0;
    int best_tid = 0;
    for (int t = 0; t < threads; ++t) {
        tot_steps += results[t].steps_done;
        if (results[t].best_E < best_E) {
            best_E = results[t].best_E;
            best_max = results[t].best_max_err;
            best_tid = t;
        }
        if (results[t].solved) { solved = true; best_tid = t; }
    }

    std::cout << "[" << M.mode << "] |H|=" << M.ordH << " orbits=" << M.R << " (4R=" << 4 * M.R
              << " bits) lags=" << M.L << " | threads=" << threads << " sec=" << seconds
              << " steps=" << tot_steps << " | SOLVED=" << (solved ? "YES_H2396_VERIFIED" : "NO")
              << " | best_E=" << best_E << " | best_max_err=" << best_max << "\n";
    if (solved) {
        std::cout << "=== VERIFIED H(2396) WIDTH-20 COSET-BORDERED GS WITNESS ===\n";
        for (int f = 0; f < 4; ++f) {
            std::cout << "SEQ_" << f << ":";
            for (int x : results[best_tid].best_seqs[f]) std::cout << " " << x;
            std::cout << "\n";
        }
    }
    return 0;
}
