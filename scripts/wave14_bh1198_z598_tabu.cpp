#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// ============================================================================
// WAVE 14/16: Direct Construction Hunt for H(2396) via Bordered
// 2-Circulant Quaternary BH(1198, 4) on Z_598 = Z_2 x Z_13 x Z_23
//
// Matrix M of order 1198 = 2*598 + 2:
//   M = [[ 1,  i,  1^T,  1^T ],
//        [ i,  1,  1^T, -1^T ],
//        [ 1,  1,   X,    Y  ],
//        [ 1, -1, -Y*,   X*  ]]
// Exact necessary & sufficient conditions for M M* = 1198 I_1198:
//   1) s_X = sum_{k=0}^{597} x_k = -1 + i
//   2) s_Y = sum_{k=0}^{597} y_k = 0
//   3) HPAF_X(d) + HPAF_Y(d) = -2   for all d = 1..597
// Turyn's morphism maps BH(1198, 4) -> explicit real Hadamard H(2396)
// with ZERO quantization loss. Strict zero-float int64 arithmetic throughout.
//
// O(M*E) Incremental Field-Table ILS-TABU:
//   - Maintains exact linear delta fields (ar, ai, br, bi) incrementally
//   - Evaluates EVERY 1-opt flip in O(E) and EVERY 2-opt swap in O(E)
// ============================================================================

static constexpr int N = 598;
static constexpr int8_t QR[4] = {1, -1, 0, 0};
static constexpr int8_t QI[4] = {0, 0, 1, -1};

static int pow_mod(int a, int e, int m) {
    int r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = (r * a) % m;
        a = (a * a) % m;
        e >>= 1;
    }
    return r;
}

static int crt598(int r2, int r13, int r23) {
    for (int x = 0; x < N; x++) {
        if (x % 2 == r2 && x % 13 == r13 && x % 23 == r23) return x;
    }
    assert(false);
    return 0;
}

struct OrbitData {
    int M;
    vector<vector<int>> orbs;
    vector<int> orb_of;
    vector<int> orb_size;
    vector<int> eq_orbs;
    int E;
    vector<int> T;
    vector<vector<int>> size_groups;
};

static OrbitData build_orbits(int d13, int d23) {
    assert(12 % d13 == 0 && 22 % d23 == 0);
    set<int> H13, H23, H;
    for (int k = 0; k < d13; k++) H13.insert(pow_mod(2, k * (12 / d13), 13));
    for (int k = 0; k < d23; k++) H23.insert(pow_mod(5, k * (22 / d23), 23));
    for (int a : H13) for (int b : H23) H.insert(crt598(1, a, b));

    OrbitData od;
    od.orb_of.assign(N, -1);
    for (int x = 0; x < N; x++) {
        if (od.orb_of[x] != -1) continue;
        int id = static_cast<int>(od.orbs.size());
        set<int> s;
        for (int h : H) s.insert((x * h) % N);
        vector<int> v(s.begin(), s.end());
        for (int el : v) od.orb_of[el] = id;
        od.orbs.push_back(v);
        od.orb_size.push_back(static_cast<int>(v.size()));
    }
    od.M = static_cast<int>(od.orbs.size());

    map<int, vector<int>> by_sz;
    for (int o = 0; o < od.M; o++) by_sz[od.orb_size[o]].push_back(o);
    for (auto &kv : by_sz) od.size_groups.push_back(kv.second);

    vector<bool> seen(od.M, false);
    seen[0] = true;
    for (int o = 1; o < od.M; o++) {
        if (seen[o]) continue;
        int rep = od.orbs[o][0];
        int neg_o = od.orb_of[(N - rep) % N];
        od.eq_orbs.push_back(o);
        seen[o] = true;
        seen[neg_o] = true;
    }
    od.E = static_cast<int>(od.eq_orbs.size());
    od.T.assign(static_cast<size_t>(od.M) * od.M * od.E, 0);

    for (int e = 0; e < od.E; e++) {
        int d_rep = od.orbs[od.eq_orbs[e]][0];
        for (int k = 0; k < N; k++) {
            int u = od.orb_of[k];
            int v = od.orb_of[(k + d_rep) % N];
            od.T[(static_cast<size_t>(u) * od.M + v) * od.E + e]++;
        }
    }
    return od;
}

static bool verify_full_z598(const OrbitData &od, const vector<int8_t> &x_orb,
                             const vector<int8_t> &y_orb, int64_t &out_err) {
    int8_t xr[N], xi[N], yr[N], yi[N];
    int64_t sxr = 0, sxi = 0, syr = 0, syi = 0;
    for (int k = 0; k < N; k++) {
        int o = od.orb_of[k];
        xr[k] = QR[x_orb[o]]; xi[k] = QI[x_orb[o]];
        yr[k] = QR[y_orb[o]]; yi[k] = QI[y_orb[o]];
        sxr += xr[k]; sxi += xi[k];
        syr += yr[k]; syi += yi[k];
    }
    int64_t err = (sxr + 1) * (sxr + 1) + (sxi - 1) * (sxi - 1) + syr * syr + syi * syi;
    for (int d = 1; d < N; d++) {
        int64_t pr = 0, pi = 0;
        for (int k = 0; k < N; k++) {
            int k2 = (k + d < N) ? (k + d) : (k + d - N);
            pr += xr[k] * xr[k2] + xi[k] * xi[k2] + yr[k] * yr[k2] + yi[k] * yi[k2];
            pi += xi[k] * xr[k2] - xr[k] * xi[k2] + yi[k] * yr[k2] - yr[k] * yi[k2];
        }
        int64_t dr = pr + 2;
        err += dr * dr + pi * pi;
    }
    out_err = err;
    return err == 0;
}

struct SolverResult {
    int64_t best_E;
    int64_t best_paf_E;
    int64_t best_sum_E;
    uint64_t iters;
    vector<int8_t> best_x, best_y;
};

static SolverResult run_ils_tabu(const OrbitData &od, double time_limit_sec, uint64_t seed,
                                 atomic<bool> &global_found, int sum_weight = 4) {
    const int M = od.M;
    const int E = od.E;
    mt19937_64 rng(seed);

    vector<int> Tsum(static_cast<size_t>(M) * M * E);
    vector<int> Tdif(static_cast<size_t>(M) * M * E);
    for (int u = 0; u < M; u++) {
        for (int v = 0; v < M; v++) {
            for (int e = 0; e < E; e++) {
                int a = od.T[(static_cast<size_t>(u) * M + v) * E + e];
                int b = od.T[(static_cast<size_t>(v) * M + u) * E + e];
                Tsum[(static_cast<size_t>(u) * M + v) * E + e] = (u == v) ? 0 : (a + b);
                Tdif[(static_cast<size_t>(u) * M + v) * E + e] = (u == v) ? 0 : (a - b);
            }
        }
    }

    vector<pair<int, int>> swap_pairs;
    for (const auto &grp : od.size_groups) {
        for (size_t i = 0; i < grp.size(); i++) {
            for (size_t j = i + 1; j < grp.size(); j++) {
                swap_pairs.push_back({grp[i], grp[j]});
            }
        }
    }

    vector<int8_t> x(M), y(M);
    vector<int> pr(E, 0), pi(E, 0);
    int sxr = 0, sxi = 0, syr = 0, syi = 0;

    vector<int> ar_all(static_cast<size_t>(2) * M * E, 0);
    vector<int> ai_all(static_cast<size_t>(2) * M * E, 0);
    vector<int> br_all(static_cast<size_t>(2) * M * E, 0);
    vector<int> bi_all(static_cast<size_t>(2) * M * E, 0);

    auto recompute_full = [&]() {
        sxr = sxi = syr = syi = 0;
        for (int i = 0; i < M; i++) {
            sxr += od.orb_size[i] * QR[x[i]];
            sxi += od.orb_size[i] * QI[x[i]];
            syr += od.orb_size[i] * QR[y[i]];
            syi += od.orb_size[i] * QI[y[i]];
        }
        fill(pr.begin(), pr.end(), 0);
        fill(pi.begin(), pi.end(), 0);
        fill(ar_all.begin(), ar_all.end(), 0);
        fill(ai_all.begin(), ai_all.end(), 0);
        fill(br_all.begin(), br_all.end(), 0);
        fill(bi_all.begin(), bi_all.end(), 0);

        for (int u = 0; u < M; u++) {
            int ux = QR[x[u]], uxi = QI[x[u]];
            int uy = QR[y[u]], uyi = QI[y[u]];
            int *ar0 = &ar_all[static_cast<size_t>(u) * E];
            int *ai0 = &ai_all[static_cast<size_t>(u) * E];
            int *br0 = &br_all[static_cast<size_t>(u) * E];
            int *bi0 = &bi_all[static_cast<size_t>(u) * E];
            int *ar1 = &ar_all[static_cast<size_t>(M + u) * E];
            int *ai1 = &ai_all[static_cast<size_t>(M + u) * E];
            int *br1 = &br_all[static_cast<size_t>(M + u) * E];
            int *bi1 = &bi_all[static_cast<size_t>(M + u) * E];
            for (int v = 0; v < M; v++) {
                int vx = QR[x[v]], vxi = QI[x[v]];
                int vy = QR[y[v]], vyi = QI[y[v]];
                int cr = ux * vx + uxi * vxi + uy * vy + uyi * vyi;
                int ci = uxi * vx - ux * vxi + uyi * vy - uy * vyi;
                const int *tptr = &od.T[(static_cast<size_t>(u) * M + v) * E];
                const int *ts = &Tsum[(static_cast<size_t>(u) * M + v) * E];
                const int *td = &Tdif[(static_cast<size_t>(u) * M + v) * E];
                for (int e = 0; e < E; e++) {
                    if (tptr[e]) {
                        pr[e] += tptr[e] * cr;
                        pi[e] += tptr[e] * ci;
                    }
                    ar0[e] += ts[e] * vx;
                    ai0[e] += ts[e] * vxi;
                    br0[e] += td[e] * vx;
                    bi0[e] += td[e] * vxi;
                    ar1[e] += ts[e] * vy;
                    ai1[e] += ts[e] * vyi;
                    br1[e] += td[e] * vy;
                    bi1[e] += td[e] * vyi;
                }
            }
        }
    };

    auto apply_single = [&](int blk, int u, int nv) {
        auto &arr = (blk == 0) ? x : y;
        int ov = arr[u];
        if (ov == nv) return;
        int dr = QR[nv] - QR[ov];
        int di = QI[nv] - QI[ov];
        int w_sz = od.orb_size[u];
        if (blk == 0) { sxr += w_sz * dr; sxi += w_sz * di; }
        else { syr += w_sz * dr; syi += w_sz * di; }

        const int *aru = &ar_all[static_cast<size_t>(blk * M + u) * E];
        const int *aiu = &ai_all[static_cast<size_t>(blk * M + u) * E];
        const int *bru = &br_all[static_cast<size_t>(blk * M + u) * E];
        const int *biu = &bi_all[static_cast<size_t>(blk * M + u) * E];
        for (int e = 0; e < E; e++) {
            pr[e] += dr * aru[e] + di * aiu[e];
            pi[e] += di * bru[e] - dr * biu[e];
        }

        for (int w = 0; w < M; w++) {
            if (w == u) continue;
            const int *ts = &Tsum[(static_cast<size_t>(w) * M + u) * E];
            const int *td = &Tdif[(static_cast<size_t>(w) * M + u) * E];
            int *arw = &ar_all[static_cast<size_t>(blk * M + w) * E];
            int *aiw = &ai_all[static_cast<size_t>(blk * M + w) * E];
            int *brw = &br_all[static_cast<size_t>(blk * M + w) * E];
            int *biw = &bi_all[static_cast<size_t>(blk * M + w) * E];
            if (dr != 0 && di != 0) {
                for (int e = 0; e < E; e++) {
                    arw[e] += ts[e] * dr; aiw[e] += ts[e] * di;
                    brw[e] += td[e] * dr; biw[e] += td[e] * di;
                }
            } else if (dr != 0) {
                for (int e = 0; e < E; e++) {
                    arw[e] += ts[e] * dr; brw[e] += td[e] * dr;
                }
            } else {
                for (int e = 0; e < E; e++) {
                    aiw[e] += ts[e] * di; biw[e] += td[e] * di;
                }
            }
        }
        arr[u] = static_cast<int8_t>(nv);
    };

    auto init_balanced = [&]() {
        for (const auto &grp : od.size_groups) {
            int gsz = static_cast<int>(grp.size());
            int w = od.orb_size[grp[0]];
            if (w == 1 && gsz == 2) {
                bool flip = (rng() & 1);
                x[grp[0]] = flip ? 1 : 2;
                x[grp[1]] = flip ? 2 : 1;
                int p = (rng() & 1) ? 0 : 2;
                bool fy = (rng() & 1);
                y[grp[0]] = static_cast<int8_t>(fy ? p : (p + 1));
                y[grp[1]] = static_cast<int8_t>(fy ? (p + 1) : p);
            } else if (gsz % 2 == 0) {
                vector<int> perm = grp;
                shuffle(perm.begin(), perm.end(), rng);
                for (int i = 0; i < gsz; i += 2) {
                    int p = (rng() & 1) ? 0 : 2;
                    x[perm[i]] = static_cast<int8_t>(p);
                    x[perm[i + 1]] = static_cast<int8_t>(p + 1);
                }
                shuffle(perm.begin(), perm.end(), rng);
                for (int i = 0; i < gsz; i += 2) {
                    int p = (rng() & 1) ? 0 : 2;
                    y[perm[i]] = static_cast<int8_t>(p);
                    y[perm[i + 1]] = static_cast<int8_t>(p + 1);
                }
            } else {
                for (int o : grp) {
                    x[o] = static_cast<int8_t>(rng() & 3);
                    y[o] = static_cast<int8_t>(rng() & 3);
                }
            }
        }
        recompute_full();
    };

    auto compute_split = [&]() {
        int64_t sumE = 1LL * (sxr + 1) * (sxr + 1) + 1LL * (sxi - 1) * (sxi - 1) +
                       1LL * syr * syr + 1LL * syi * syi;
        int64_t pafE = 0;
        for (int e = 0; e < E; e++) {
            int64_t dr = pr[e] + 2;
            int64_t di = pi[e];
            pafE += dr * dr + di * di;
        }
        return pair<int64_t, int64_t>{pafE, sumE};
    };

    init_balanced();
    auto sp0 = compute_split();
    int64_t curE = sp0.first + sum_weight * sp0.second;
    SolverResult best{curE, sp0.first, sp0.second, 0, x, y};

    vector<uint64_t> tabu(2 * M * 4, 0);
    uint64_t iter = 0;
    uint64_t last_improve = 0;
    const int tabu_base = max(7, M / 3);
    const uint64_t stag_limit = static_cast<uint64_t>(max(800, 30 * M));
    const int max_swap_sample = 160;

    auto t0 = chrono::steady_clock::now();
    while (!global_found.load(memory_order_relaxed)) {
        if ((iter & 511ULL) == 0) {
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (dt >= time_limit_sec) break;
        }
        iter++;

        int64_t best_move_E = (1LL << 62);
        int best_type = 0;
        int best_blk = -1, best_u = -1, best_v = -1, best_nv1 = -1, best_nv2 = -1;
        int ties = 0;

        for (int blk = 0; blk < 2; blk++) {
            const auto &arr = (blk == 0) ? x : y;
            for (int u = 0; u < M; u++) {
                const int *aru = &ar_all[static_cast<size_t>(blk * M + u) * E];
                const int *aiu = &ai_all[static_cast<size_t>(blk * M + u) * E];
                const int *bru = &br_all[static_cast<size_t>(blk * M + u) * E];
                const int *biu = &bi_all[static_cast<size_t>(blk * M + u) * E];
                int ov = arr[u];
                int w = od.orb_size[u];
                for (int nv = 0; nv < 4; nv++) {
                    if (nv == ov) continue;
                    int dr = QR[nv] - QR[ov];
                    int di = QI[nv] - QI[ov];
                    int64_t nsxr = sxr + (blk == 0 ? w * dr : 0);
                    int64_t nsxi = sxi + (blk == 0 ? w * di : 0);
                    int64_t nsyr = syr + (blk == 1 ? w * dr : 0);
                    int64_t nsyi = syi + (blk == 1 ? w * di : 0);
                    int64_t sumE = (nsxr + 1) * (nsxr + 1) + (nsxi - 1) * (nsxi - 1) +
                                   nsyr * nsyr + nsyi * nsyi;
                    int64_t pafE = 0;
                    for (int e = 0; e < E; e++) {
                        int64_t npr = pr[e] + dr * aru[e] + di * aiu[e] + 2;
                        int64_t npi = pi[e] + di * bru[e] - dr * biu[e];
                        pafE += npr * npr + npi * npi;
                    }
                    int64_t nE = pafE + sum_weight * sumE;
                    bool is_tabu = (tabu[(blk * M + u) * 4 + nv] > iter);
                    if (is_tabu && nE >= best.best_E) continue;
                    if (nE < best_move_E) {
                        best_move_E = nE; best_type = 1;
                        best_blk = blk; best_u = u; best_nv1 = nv;
                        ties = 1;
                    } else if (nE == best_move_E) {
                        ties++;
                        if (rng() % ties == 0) {
                            best_type = 1; best_blk = blk; best_u = u; best_nv1 = nv;
                        }
                    }
                }
            }
        }

        int nsw = static_cast<int>(swap_pairs.size());
        int tries = min(nsw, max_swap_sample);
        int64_t cur_sumE = 1LL * (sxr + 1) * (sxr + 1) + 1LL * (sxi - 1) * (sxi - 1) +
                           1LL * syr * syr + 1LL * syi * syi;
        for (int blk = 0; blk < 2; blk++) {
            const auto &arr = (blk == 0) ? x : y;
            for (int t = 0; t < tries; t++) {
                int pidx = (tries == nsw) ? t : static_cast<int>(rng() % nsw);
                int u = swap_pairs[pidx].first;
                int v = swap_pairs[pidx].second;
                int ou = arr[u], ov = arr[v];
                if (ou == ov) continue;

                const int *aru = &ar_all[static_cast<size_t>(blk * M + u) * E];
                const int *aiu = &ai_all[static_cast<size_t>(blk * M + u) * E];
                const int *bru = &br_all[static_cast<size_t>(blk * M + u) * E];
                const int *biu = &bi_all[static_cast<size_t>(blk * M + u) * E];
                const int *arv = &ar_all[static_cast<size_t>(blk * M + v) * E];
                const int *aiv = &ai_all[static_cast<size_t>(blk * M + v) * E];
                const int *brv = &br_all[static_cast<size_t>(blk * M + v) * E];
                const int *biv = &bi_all[static_cast<size_t>(blk * M + v) * E];
                const int *ts_uv = &Tsum[(static_cast<size_t>(u) * M + v) * E];
                const int *td_uv = &Tdif[(static_cast<size_t>(u) * M + v) * E];

                int cand_nu[3], cand_nv[3], nc = 0;
                cand_nu[nc] = ov; cand_nv[nc] = ou; nc++;
                if ((ou ^ 1) == ov) {
                    cand_nu[nc] = ou ^ 2; cand_nv[nc] = ov ^ 2; nc++;
                    cand_nu[nc] = ov ^ 2; cand_nv[nc] = ou ^ 2; nc++;
                }

                for (int c = 0; c < nc; c++) {
                    int nu = cand_nu[c], nv = cand_nv[c];
                    bool is_tabu = (tabu[(blk * M + u) * 4 + nu] > iter) &&
                                   (tabu[(blk * M + v) * 4 + nv] > iter);
                    int dru = QR[nu] - QR[ou], diu = QI[nu] - QI[ou];
                    int drv = QR[nv] - QR[ov], div = QI[nv] - QI[ov];
                    int cross_r = dru * drv + diu * div;
                    int cross_i = diu * drv - dru * div;
                    int64_t pafE = 0;
                    for (int e = 0; e < E; e++) {
                        int64_t npr = pr[e] + dru * aru[e] + diu * aiu[e]
                                            + drv * arv[e] + div * aiv[e]
                                            + cross_r * ts_uv[e] + 2;
                        int64_t npi = pi[e] + diu * bru[e] - dru * biu[e]
                                            + div * brv[e] - drv * biv[e]
                                            + cross_i * td_uv[e];
                        pafE += npr * npr + npi * npi;
                    }
                    int64_t nE = pafE + sum_weight * cur_sumE;
                    if (is_tabu && nE >= best.best_E) continue;
                    if (nE < best_move_E) {
                        best_move_E = nE; best_type = 2;
                        best_blk = blk; best_u = u; best_v = v;
                        best_nv1 = nu; best_nv2 = nv;
                        ties = 1;
                    } else if (nE == best_move_E) {
                        ties++;
                        if (rng() % ties == 0) {
                            best_type = 2; best_blk = blk; best_u = u; best_v = v;
                            best_nv1 = nu; best_nv2 = nv;
                        }
                    }
                }
            }
        }

        if (best_type == 0) {
            init_balanced();
            auto sp = compute_split();
            curE = sp.first + sum_weight * sp.second;
            fill(tabu.begin(), tabu.end(), 0);
            last_improve = iter;
            continue;
        }

        if (best_type == 1) {
            int ov = (best_blk == 0 ? x[best_u] : y[best_u]);
            apply_single(best_blk, best_u, best_nv1);
            tabu[(best_blk * M + best_u) * 4 + ov] = iter + tabu_base + (rng() % max(4, tabu_base / 2));
        } else {
            int ou = (best_blk == 0 ? x[best_u] : y[best_u]);
            int ov = (best_blk == 0 ? x[best_v] : y[best_v]);
            apply_single(best_blk, best_u, best_nv1);
            apply_single(best_blk, best_v, best_nv2);
            tabu[(best_blk * M + best_u) * 4 + ou] = iter + tabu_base + (rng() % max(4, tabu_base / 2));
            tabu[(best_blk * M + best_v) * 4 + ov] = iter + tabu_base + (rng() % max(4, tabu_base / 2));
        }
        curE = best_move_E;

        if (curE < best.best_E) {
            best.best_E = curE;
            best.best_x = x;
            best.best_y = y;
            auto sp = compute_split();
            best.best_paf_E = sp.first;
            best.best_sum_E = sp.second;
            last_improve = iter;
            if (curE == 0) {
                global_found.store(true, memory_order_relaxed);
                break;
            }
        }

        if (iter - last_improve >= stag_limit) {
            if ((rng() & 7) == 0) {
                init_balanced();
            } else {
                x = best.best_x;
                y = best.best_y;
                int kicks = max(3, M / 6);
                for (int k = 0; k < kicks; k++) {
                    if (!swap_pairs.empty() && (rng() & 3) != 0) {
                        int blk = rng() & 1;
                        auto &arr = (blk == 0) ? x : y;
                        auto sp = swap_pairs[rng() % swap_pairs.size()];
                        swap(arr[sp.first], arr[sp.second]);
                    } else {
                        int blk = rng() & 1;
                        int u = rng() % M;
                        if (blk == 0) x[u] = static_cast<int8_t>((x[u] + 1 + (rng() % 3)) & 3);
                        else y[u] = static_cast<int8_t>((y[u] + 1 + (rng() % 3)) & 3);
                    }
                }
                recompute_full();
            }
            auto sp = compute_split();
            curE = sp.first + sum_weight * sp.second;
            fill(tabu.begin(), tabu.end(), 0);
            last_improve = iter;
        }
    }

    best.iters = iter;
    return best;
}

int main(int argc, char **argv) {
    int d13 = 2, d23 = 11;
    double time_sec = 10.0;
    int threads = 2;
    int sum_weight = 8;
    uint64_t seed = 23961198ULL;
    string out_file;
    string json_file;

    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--d13" && i + 1 < argc) d13 = stoi(argv[++i]);
        else if (a == "--d23" && i + 1 < argc) d23 = stoi(argv[++i]);
        else if (a == "--time" && i + 1 < argc) time_sec = stod(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = stoi(argv[++i]);
        else if (a == "--sum-weight" && i + 1 < argc) sum_weight = stoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = stoull(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_file = argv[++i];
        else if (a == "--json" && i + 1 < argc) json_file = argv[++i];
    }

    OrbitData od = build_orbits(d13, d23);
    cout << "=== WAVE 14/16 BORDERED 2-CIRCULANT BH(1198,4) ON Z_598 | H13(" << d13
         << ")xH23(" << d23 << ") ===\n";
    cout << "Orbits/block M=" << od.M << " (" << (2 * od.M) << " quat vars) | eqs E=" << od.E
         << " | sum_w=" << sum_weight << " | threads=" << threads << " | time=" << time_sec << "s\n" << flush;

    atomic<bool> found(false);
    vector<SolverResult> res(threads);
    vector<thread> pool;
    for (int t = 0; t < threads; t++) {
        pool.emplace_back([&, t]() {
            res[t] = run_ils_tabu(od, time_sec, seed + 1000003ULL * (t + 1), found, sum_weight);
        });
    }
    for (auto &th : pool) th.join();

    int best_t = 0;
    uint64_t tot_iters = 0;
    for (int t = 0; t < threads; t++) {
        tot_iters += res[t].iters;
        if (res[t].best_E < res[best_t].best_E) best_t = t;
    }

    int64_t full_err = -1;
    bool ok = verify_full_z598(od, res[best_t].best_x, res[best_t].best_y, full_err);
    cout << "RESULT H13(" << d13 << ")xH23(" << d23 << "): best_E=" << res[best_t].best_E
         << " (paf_E=" << res[best_t].best_paf_E << ", sum_E=" << res[best_t].best_sum_E
         << ") | full_Z598_err=" << full_err << " | iters=" << tot_iters
         << " | HIT=" << (ok ? "YES_H2396_CLOSED" : "NO") << "\n" << flush;

    if (!json_file.empty()) {
        ofstream jf(json_file);
        jf << "{\n"
           << "  \"d13\": " << d13 << ",\n"
           << "  \"d23\": " << d23 << ",\n"
           << "  \"M\": " << od.M << ",\n"
           << "  \"E_eqs\": " << od.E << ",\n"
           << "  \"best_E\": " << res[best_t].best_E << ",\n"
           << "  \"best_paf_E\": " << res[best_t].best_paf_E << ",\n"
           << "  \"best_sum_E\": " << res[best_t].best_sum_E << ",\n"
           << "  \"full_Z598_err\": " << full_err << ",\n"
           << "  \"iters\": " << tot_iters << ",\n"
           << "  \"hit\": " << (ok ? "true" : "false") << "\n"
           << "}\n";
        jf.close();
    }

    if (ok) {
        string fn = out_file.empty() ? ("bh1198_witness_d13_" + to_string(d13) + "_d23_" + to_string(d23) + ".txt") : out_file;
        ofstream fout(fn);
        fout << "# EXACT BH(1198, 4) -> H(2396) WITNESS | full_Z598_err=0\n";
        fout << "# d13=" << d13 << " d23=" << d23 << " M=" << od.M << "\n";
        fout << "X_orb:";
        for (int i = 0; i < od.M; i++) fout << " " << static_cast<int>(res[best_t].best_x[i]);
        fout << "\nY_orb:";
        for (int i = 0; i < od.M; i++) fout << " " << static_cast<int>(res[best_t].best_y[i]);
        fout << "\n";
        fout.close();
        cout << "!!! SAVED EXACT BH(1198,4) -> H(2396) WITNESS TO " << fn << " !!!\n";
    }
    return 0;
}
