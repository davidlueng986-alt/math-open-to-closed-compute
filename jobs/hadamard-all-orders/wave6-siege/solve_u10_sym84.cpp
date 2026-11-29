// Exact Zero-Float OpenMP C++17 Solver for H(2396) via 84-Orbit Symmetric |U| = 10
// Group: G = Z_6 x Z_9 x Z_11 (|G| = 594, 4*594 + 20 = 2396, width-20 bordered GS)
// Symmetry U = QR_11 x <(a,y,z) -> (-a,-y,z)>, |U| = 10:
//   - 28 orbits on Q_54 = Z_6 x Z_9 (2 fixed points (0,0),(3,0) + 26 pairs)
//   - 3 Z_11 classes ({0}, QR_11, NQR_11) -> 84 orbits per block, 336 bits total
//   - Antisymmetric Cross_{A,B} = 0 vanishes IDENTICALLY for all 54 shifts!
//   - Full 594-shift PAF on G is 100% equivalent to:
//       (1) 28 Q54-sum equations PAF_A(da,dy) = 2176 (0,0), -220 (0,dy!=0), +44 (da!=0)
//       (2) 27 fiber-0 equations PAF_{z=0}(da,dy) = -20 (0,dy!=0), +4 (da!=0)
//   - Independent zero-float 594-shift verifier checks all 594 shifts upon E == 0.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int NA = 6;
static constexpr int NY = 9;
static constexpr int NZ = 11;
static constexpr int N54 = NA * NY;      // 54
static constexpr int NG = N54 * NZ;      // 594
static constexpr int NORB = 28;          // orbits of (a,y) <-> (-a,-y) on Z_6 x Z_9

struct OrbitInfo {
    int rep;
    int members[2];
    int sz;
};

static OrbitInfo g_orbs[NORB];
static int g_cell_to_orb[N54];
static int g_neg54[N54];
static int g_add54[N54][N54];
static int g_sub54[N54][N54];
static int g_target_A[NORB];
static int g_target_z0[NORB];
static int g_orb_mult[NORB];
static int g_zclass[NZ];

static void init_tables() {
    bool is_qr[NZ] = {};
    for (int x = 1; x < NZ; ++x) is_qr[(x * x) % NZ] = true;
    g_zclass[0] = 0;
    for (int z = 1; z < NZ; ++z) g_zclass[z] = is_qr[z] ? 1 : 2;

    for (int a = 0; a < NA; ++a) {
        for (int y = 0; y < NY; ++y) {
            int i = a * NY + y;
            int na = (NA - a) % NA;
            int ny = (NY - y) % NY;
            g_neg54[i] = na * NY + ny;
            for (int a2 = 0; a2 < NA; ++a2) {
                for (int y2 = 0; y2 < NY; ++y2) {
                    int j = a2 * NY + y2;
                    g_add54[i][j] = ((a + a2) % NA) * NY + ((y + y2) % NY);
                    g_sub54[i][j] = ((a - a2 + NA) % NA) * NY + ((y - y2 + NY) % NY);
                }
            }
        }
    }

    int oc = 0;
    std::memset(g_cell_to_orb, -1, sizeof(g_cell_to_orb));
    for (int i = 0; i < N54; ++i) {
        if (g_cell_to_orb[i] != -1) continue;
        int ni = g_neg54[i];
        g_orbs[oc].rep = i;
        g_orbs[oc].members[0] = i;
        g_cell_to_orb[i] = oc;
        if (ni == i) {
            g_orbs[oc].sz = 1;
            g_orbs[oc].members[1] = -1;
        } else {
            g_orbs[oc].sz = 2;
            g_orbs[oc].members[1] = ni;
            g_cell_to_orb[ni] = oc;
        }
        g_orb_mult[oc] = g_orbs[oc].sz;
        int a = i / NY;
        int y = i % NY;
        if (a == 0 && y == 0) {
            g_target_A[oc] = 2176;
            g_target_z0[oc] = 2376;
        } else if (a == 0) {
            g_target_A[oc] = -220;
            g_target_z0[oc] = -20;
        } else {
            g_target_A[oc] = 44;
            g_target_z0[oc] = 4;
        }
        ++oc;
    }
    if (oc != NORB) {
        std::fprintf(stderr, "FATAL: expected %d orbits, got %d\n", NORB, oc);
        std::exit(1);
    }
}

struct State {
    int8_t x[4][NORB][3];
    int16_t A[4][N54];
    int8_t xc[4][3][N54];
    int32_t pafA[NORB];
    int32_t pafZ0[NORB];
    int64_t energy;
    int64_t eA;
    int64_t eZ0;

    void recompute_all() {
        for (int f = 0; f < 4; ++f) {
            for (int o = 0; o < NORB; ++o) {
                int8_t v0 = x[f][o][0], v1 = x[f][o][1], v2 = x[f][o][2];
                int16_t a_val = (int16_t)(v0 + 5 * (v1 + v2));
                for (int m = 0; m < g_orbs[o].sz; ++m) {
                    int idx = g_orbs[o].members[m];
                    xc[f][0][idx] = v0;
                    xc[f][1][idx] = v1;
                    xc[f][2][idx] = v2;
                    A[f][idx] = a_val;
                }
            }
        }
        eA = 0;
        eZ0 = 0;
        for (int o = 0; o < NORB; ++o) {
            int d = g_orbs[o].rep;
            int32_t sA = 0, sZ = 0;
            for (int f = 0; f < 4; ++f) {
                for (int i = 0; i < N54; ++i) {
                    int j = g_add54[i][d];
                    sA += (int32_t)A[f][i] * (int32_t)A[f][j];
                    sZ += (int32_t)xc[f][0][i] * (int32_t)xc[f][0][j]
                        + 5 * (int32_t)xc[f][1][i] * (int32_t)xc[f][1][j]
                        + 5 * (int32_t)xc[f][2][i] * (int32_t)xc[f][2][j];
                }
            }
            pafA[o] = sA;
            pafZ0[o] = sZ;
            int64_t dA = (int64_t)sA - g_target_A[o];
            int64_t dZ = (int64_t)sZ - g_target_z0[o];
            eA += g_orb_mult[o] * dA * dA;
            eZ0 += g_orb_mult[o] * dZ * dZ;
        }
        energy = eA + 121LL * eZ0;
    }

    int64_t eval_flip_delta(int f, int o, int c, int32_t dA_out[NORB], int32_t dZ_out[NORB]) const {
        int old_v = x[f][o][c];
        int dv = -2 * old_v;
        int coeff = (c == 0) ? 1 : 5;
        int dA_val = coeff * dv;
        int sz = g_orbs[o].sz;
        int p0 = g_orbs[o].members[0];
        int p1 = (sz == 2) ? g_orbs[o].members[1] : -1;

        int64_t delta_E = 0;
        for (int so = 0; so < NORB; ++so) {
            int d = g_orbs[so].rep;
            int32_t sumA_neigh = 0;
            int32_t sumX_neigh = 0;
            int32_t self_pairs = 0;

            int q0p = g_add54[p0][d];
            int q0m = g_sub54[p0][d];
            sumA_neigh += A[f][q0p] + A[f][q0m];
            sumX_neigh += xc[f][c][q0p] + xc[f][c][q0m];
            if (q0p == p0) ++self_pairs;
            if (sz == 2) {
                int q1p = g_add54[p1][d];
                int q1m = g_sub54[p1][d];
                sumA_neigh += A[f][q1p] + A[f][q1m];
                sumX_neigh += xc[f][c][q1p] + xc[f][c][q1m];
                if (q1p == p1) ++self_pairs;
                if (q0p == p1) ++self_pairs;
                if (q1p == p0) ++self_pairs;
            }
            int32_t chA = dA_val * sumA_neigh + self_pairs * dA_val * dA_val;
            int32_t chZ = coeff * (dv * sumX_neigh + self_pairs * dv * dv);
            dA_out[so] = chA;
            dZ_out[so] = chZ;

            int64_t rA0 = (int64_t)pafA[so] - g_target_A[so];
            int64_t rA1 = rA0 + chA;
            int64_t rZ0 = (int64_t)pafZ0[so] - g_target_z0[so];
            int64_t rZ1 = rZ0 + chZ;
            delta_E += g_orb_mult[so] * ((rA1 * rA1 - rA0 * rA0) + 121LL * (rZ1 * rZ1 - rZ0 * rZ0));
        }
        return delta_E;
    }

    void apply_flip(int f, int o, int c, const int32_t dA_in[NORB], const int32_t dZ_in[NORB]) {
        int8_t nv = -x[f][o][c];
        x[f][o][c] = nv;
        int16_t a_val = (int16_t)(x[f][o][0] + 5 * (x[f][o][1] + x[f][o][2]));
        for (int m = 0; m < g_orbs[o].sz; ++m) {
            int idx = g_orbs[o].members[m];
            xc[f][c][idx] = nv;
            A[f][idx] = a_val;
        }
        eA = 0;
        eZ0 = 0;
        for (int so = 0; so < NORB; ++so) {
            pafA[so] += dA_in[so];
            pafZ0[so] += dZ_in[so];
            int64_t rA = (int64_t)pafA[so] - g_target_A[so];
            int64_t rZ = (int64_t)pafZ0[so] - g_target_z0[so];
            eA += g_orb_mult[so] * rA * rA;
            eZ0 += g_orb_mult[so] * rZ * rZ;
        }
        energy = eA + 121LL * eZ0;
    }
};

static int verify_full_594(const State& st) {
    int8_t full[4][NG];
    for (int f = 0; f < 4; ++f) {
        for (int a = 0; a < NA; ++a) {
            for (int y = 0; y < NY; ++y) {
                int o = g_cell_to_orb[a * NY + y];
                for (int z = 0; z < NZ; ++z) {
                    int idx = (a * NY + y) * NZ + z;
                    full[f][idx] = st.x[f][o][g_zclass[z]];
                }
            }
        }
    }
    int bad = 0;
    for (int da = 0; da < NA; ++da) {
        for (int dy = 0; dy < NY; ++dy) {
            for (int dz = 0; dz < NZ; ++dz) {
                int target = (da == 0 && dy == 0 && dz == 0) ? 2376 : (da == 0 ? -20 : 4);
                int sum = 0;
                for (int f = 0; f < 4; ++f) {
                    for (int a = 0; a < NA; ++a) {
                        int a2 = (a + da) % NA;
                        for (int y = 0; y < NY; ++y) {
                            int y2 = (y + dy) % NY;
                            for (int z = 0; z < NZ; ++z) {
                                int z2 = (z + dz) % NZ;
                                sum += full[f][(a * NY + y) * NZ + z] *
                                       full[f][(a2 * NY + y2) * NZ + z2];
                            }
                        }
                    }
                }
                if (sum != target) ++bad;
            }
        }
    }
    return bad;
}

int main(int argc, char** argv) {
    double time_limit_sec = (argc > 1) ? std::atof(argv[1]) : 180.0;
    init_tables();

    {
        State s;
        std::mt19937_64 rng(42);
        for (int f = 0; f < 4; ++f)
            for (int o = 0; o < NORB; ++o)
                for (int c = 0; c < 3; ++c)
                    s.x[f][o][c] = (rng() & 1) ? 1 : -1;
        s.recompute_all();
        for (int trial = 0; trial < 20; ++trial) {
            int f = rng() % 4, o = rng() % NORB, c = rng() % 3;
            int32_t dA[NORB], dZ[NORB];
            int64_t dE = s.eval_flip_delta(f, o, c, dA, dZ);
            int64_t oldE = s.energy;
            s.apply_flip(f, o, c, dA, dZ);
            int64_t incE = s.energy;
            s.recompute_all();
            if (incE != s.energy || oldE + dE != s.energy) {
                std::fprintf(stderr, "SELF-TEST FAILED\n");
                return 2;
            }
        }
        std::printf("SELF-TEST PASSED: incremental O(28) delta matches exact recompute (20/20).\n");
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<bool> found(false);
    std::atomic<int64_t> global_best_E(1LL << 60);
    std::atomic<uint64_t> total_steps(0);
    State best_state;
    int64_t best_eA = 0, best_eZ0 = 0;

    std::printf("Starting H(2396) 84-orbit symmetric |U|=10 Parallel Tempering + Polish (time=%.1fs, threads=%d)\n",
                time_limit_sec, omp_get_max_threads());
    std::fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ ((uint64_t)tid * 0xBF58476D1CE4E5B9ULL) ^ 2396ULL);

        const int L = 10;
        std::vector<State> ladder(L);
        double temps[L] = {
            2000.0, 6000.0, 18000.0, 55000.0, 160000.0,
            450000.0, 1200000.0, 3500000.0, 10000000.0, 30000000.0
        };
        for (int r = 0; r < L; ++r) {
            for (int f = 0; f < 4; ++f)
                for (int o = 0; o < NORB; ++o)
                    for (int c = 0; c < 3; ++c)
                        ladder[r].x[f][o][c] = (rng() & 1) ? 1 : -1;
            ladder[r].recompute_all();
        }

        uint64_t local_steps = 0;
        int32_t dA[NORB], dZ[NORB];
        std::uniform_real_distribution<double> U(0.0, 1.0);

        while (!found.load(std::memory_order_relaxed)) {
            if ((local_steps & 16383ULL) == 0) {
                double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (elapsed >= time_limit_sec) break;
            }

            for (int r = 0; r < L; ++r) {
                double invT = 1.0 / temps[r];
                for (int k = 0; k < 64; ++k) {
                    int f = (int)(rng() & 3);
                    int o = (int)(rng() % NORB);
                    int c = (int)(rng() % 3);
                    int64_t dE = ladder[r].eval_flip_delta(f, o, c, dA, dZ);
                    if (dE <= 0 || U(rng) < std::exp(-(double)dE * invT)) {
                        ladder[r].apply_flip(f, o, c, dA, dZ);
                        if (ladder[r].energy < global_best_E.load(std::memory_order_relaxed)) {
                            #pragma omp critical
                            {
                                if (ladder[r].energy < global_best_E.load()) {
                                    global_best_E.store(ladder[r].energy);
                                    best_state = ladder[r];
                                    best_eA = ladder[r].eA;
                                    best_eZ0 = ladder[r].eZ0;
                                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                    std::printf("[t=%.2fs] NEW BEST E=%lld (eA=%lld, eZ0=%lld)\n",
                                                el, (long long)best_state.energy, (long long)best_eA, (long long)best_eZ0);
                                    std::fflush(stdout);
                                    if (best_state.energy == 0) found.store(true);
                                }
                            }
                        }
                    }
                    ++local_steps;
                }
            }

            // Greedy polish on coldest replica
            for (int polish_iters = 0; polish_iters < 32 && !found.load(std::memory_order_relaxed); ++polish_iters) {
                int bf = -1, bo = -1, bc = -1;
                int64_t bdE = 0;
                int32_t bdA[NORB], bdZ[NORB];
                for (int f = 0; f < 4; ++f) {
                    for (int o = 0; o < NORB; ++o) {
                        for (int c = 0; c < 3; ++c) {
                            int64_t dE = ladder[0].eval_flip_delta(f, o, c, dA, dZ);
                            ++local_steps;
                            if (dE < bdE) {
                                bdE = dE; bf = f; bo = o; bc = c;
                                std::memcpy(bdA, dA, sizeof(dA));
                                std::memcpy(bdZ, dZ, sizeof(dZ));
                            }
                        }
                    }
                }
                if (bf == -1) break;
                ladder[0].apply_flip(bf, bo, bc, bdA, bdZ);
                if (ladder[0].energy < global_best_E.load(std::memory_order_relaxed)) {
                    #pragma omp critical
                    {
                        if (ladder[0].energy < global_best_E.load()) {
                            global_best_E.store(ladder[0].energy);
                            best_state = ladder[0];
                            best_eA = ladder[0].eA;
                            best_eZ0 = ladder[0].eZ0;
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::printf("[t=%.2fs] NEW BEST (polish) E=%lld (eA=%lld, eZ0=%lld)\n",
                                        el, (long long)best_state.energy, (long long)best_eA, (long long)best_eZ0);
                            std::fflush(stdout);
                            if (best_state.energy == 0) found.store(true);
                        }
                    }
                }
            }

            for (int r = 0; r < L - 1; ++r) {
                double dBeta = (1.0 / temps[r]) - (1.0 / temps[r + 1]);
                double dE = (double)(ladder[r + 1].energy - ladder[r].energy);
                if (dE <= 0.0 || U(rng) < std::exp(-dBeta * dE)) {
                    std::swap(ladder[r], ladder[r + 1]);
                }
            }
        }
        total_steps.fetch_add(local_steps, std::memory_order_relaxed);
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int bad594 = verify_full_594(best_state);
    std::printf("SUMMARY: elapsed=%.2fs steps=%llu best_E=%lld (eA=%lld, eZ0=%lld) full_594_bad=%d/594\n",
                elapsed, (unsigned long long)total_steps.load(),
                (long long)best_state.energy, (long long)best_eA, (long long)best_eZ0, bad594);

    if (best_state.energy == 0 && bad594 == 0) {
        std::printf("EXACT_H2396_WITNESS_VERIFIED_594_OF_594!\n");
        for (int f = 0; f < 4; ++f) {
            std::printf("BLOCK_%d:", f);
            for (int o = 0; o < NORB; ++o) {
                std::printf(" (%d,%d,%d)", (int)best_state.x[f][o][0],
                            (int)best_state.x[f][o][1], (int)best_state.x[f][o][2]);
            }
            std::printf("\n");
        }
    }
    return 0;
}
