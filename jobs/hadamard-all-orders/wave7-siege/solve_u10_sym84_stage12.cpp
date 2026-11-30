// Wave 7 Two-Stage Exact Zero-Float OpenMP C++17 Solver for H(2396)
// Group: G = Z_6 x Z_9 x Z_11 (|G| = 594, width-20 bordered GS: 4*594 + 20 = 2396)
// Symmetry: U = QR_11 x <(a,y,z) -> (-a,-y,z)>, |U| = 10 (28 Q54-orbits, 84 full orbits/block)

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int NA = 6;
static constexpr int NY = 9;
static constexpr int NZ = 11;
static constexpr int N54 = NA * NY;
static constexpr int NG = N54 * NZ;
static constexpr int NORB = 28;
static constexpr int16_t VALS[6] = {-11, -9, -1, 1, 9, 11};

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
}

struct Stage1State {
    int16_t a_orb[4][NORB];
    int16_t A[4][N54];
    int32_t pafA[NORB];
    int64_t eA;

    void recompute() {
        for (int f = 0; f < 4; ++f)
            for (int o = 0; o < NORB; ++o)
                for (int m = 0; m < g_orbs[o].sz; ++m)
                    A[f][g_orbs[o].members[m]] = a_orb[f][o];
        eA = 0;
        for (int so = 0; so < NORB; ++so) {
            int d = g_orbs[so].rep;
            int32_t s = 0;
            for (int f = 0; f < 4; ++f)
                for (int i = 0; i < N54; ++i)
                    s += (int32_t)A[f][i] * (int32_t)A[f][g_add54[i][d]];
            pafA[so] = s;
            int64_t r = (int64_t)s - g_target_A[so];
            eA += g_orb_mult[so] * r * r;
        }
    }

    int64_t eval_change(int f, int o, int16_t new_val, int32_t dA_out[NORB]) const {
        int32_t dval = (int32_t)new_val - (int32_t)a_orb[f][o];
        if (dval == 0) { std::memset(dA_out, 0, sizeof(int32_t) * NORB); return 0; }
        int sz = g_orbs[o].sz;
        int p0 = g_orbs[o].members[0];
        int p1 = (sz == 2) ? g_orbs[o].members[1] : -1;
        int64_t dE = 0;
        for (int so = 0; so < NORB; ++so) {
            int d = g_orbs[so].rep;
            int32_t neigh = 0, self_p = 0;
            int q0p = g_add54[p0][d], q0m = g_sub54[p0][d];
            neigh += A[f][q0p] + A[f][q0m];
            if (q0p == p0) ++self_p;
            if (sz == 2) {
                int q1p = g_add54[p1][d], q1m = g_sub54[p1][d];
                neigh += A[f][q1p] + A[f][q1m];
                if (q1p == p1) ++self_p;
                if (q0p == p1) ++self_p;
                if (q1p == p0) ++self_p;
            }
            int32_t ch = dval * neigh + self_p * dval * dval;
            dA_out[so] = ch;
            int64_t r0 = (int64_t)pafA[so] - g_target_A[so];
            int64_t r1 = r0 + ch;
            dE += g_orb_mult[so] * (r1 * r1 - r0 * r0);
        }
        return dE;
    }

    void apply_change(int f, int o, int16_t new_val, const int32_t dA_in[NORB]) {
        a_orb[f][o] = new_val;
        for (int m = 0; m < g_orbs[o].sz; ++m) A[f][g_orbs[o].members[m]] = new_val;
        eA = 0;
        for (int so = 0; so < NORB; ++so) {
            pafA[so] += dA_in[so];
            int64_t r = (int64_t)pafA[so] - g_target_A[so];
            eA += g_orb_mult[so] * r * r;
        }
    }

    void init_exact_norm(std::mt19937_64& rng) {
        for (int f = 0; f < 4; ++f)
            for (int o = 0; o < NORB; ++o)
                a_orb[f][o] = (rng() & 1) ? 1 : -1;
        std::vector<int> sz1, sz2;
        for (int o = 0; o < NORB; ++o) {
            if (g_orbs[o].sz == 1) sz1.push_back(o);
            else sz2.push_back(o);
        }
        int f0 = (int)(rng() & 3);
        int o0 = sz1[rng() % sz1.size()];
        a_orb[f0][o0] = (rng() & 1) ? 11 : -11;
        static const int k11_opts[4] = {1, 3, 5, 7};
        int k11 = k11_opts[rng() & 3];
        int k9 = (23 - 3 * k11) / 2;
        std::vector<std::pair<int,int>> pool;
        for (int f = 0; f < 4; ++f)
            for (int o : sz2) pool.push_back({f, o});
        std::shuffle(pool.begin(), pool.end(), rng);
        int idx = 0;
        for (int i = 0; i < k11; ++i, ++idx)
            a_orb[pool[idx].first][pool[idx].second] = (rng() & 1) ? 11 : -11;
        for (int i = 0; i < k9; ++i, ++idx)
            a_orb[pool[idx].first][pool[idx].second] = (rng() & 1) ? 9 : -9;
        recompute();
    }
};

struct Stage2State {
    int8_t x[4][NORB][3];
    int8_t xc[4][3][N54];
    int32_t pafZ0[NORB];
    int64_t eZ0;
    std::vector<std::pair<int,int>> free_slots;

    void init_from_stage1(const Stage1State& s1, std::mt19937_64& rng) {
        free_slots.clear();
        for (int f = 0; f < 4; ++f) {
            for (int o = 0; o < NORB; ++o) {
                int16_t a = s1.a_orb[f][o];
                if (a == 11)       { x[f][o][0]=1;  x[f][o][1]=1;  x[f][o][2]=1; }
                else if (a == -11) { x[f][o][0]=-1; x[f][o][1]=-1; x[f][o][2]=-1; }
                else if (a == 9)   { x[f][o][0]=-1; x[f][o][1]=1;  x[f][o][2]=1; }
                else if (a == -9)  { x[f][o][0]=1;  x[f][o][1]=-1; x[f][o][2]=-1; }
                else if (a == 1) {
                    int8_t s = (rng() & 1) ? 1 : -1;
                    x[f][o][0]=1; x[f][o][1]=s; x[f][o][2]=-s;
                    free_slots.push_back({f, o});
                } else {
                    int8_t s = (rng() & 1) ? 1 : -1;
                    x[f][o][0]=-1; x[f][o][1]=s; x[f][o][2]=-s;
                    free_slots.push_back({f, o});
                }
            }
        }
        recompute();
    }

    void recompute() {
        for (int f = 0; f < 4; ++f)
            for (int o = 0; o < NORB; ++o)
                for (int m = 0; m < g_orbs[o].sz; ++m) {
                    int idx = g_orbs[o].members[m];
                    xc[f][0][idx] = x[f][o][0];
                    xc[f][1][idx] = x[f][o][1];
                    xc[f][2][idx] = x[f][o][2];
                }
        eZ0 = 0;
        for (int so = 0; so < NORB; ++so) {
            int d = g_orbs[so].rep;
            int32_t sZ = 0;
            for (int f = 0; f < 4; ++f)
                for (int i = 0; i < N54; ++i) {
                    int j = g_add54[i][d];
                    sZ += (int32_t)xc[f][0][i] * xc[f][0][j]
                        + 5 * (int32_t)xc[f][1][i] * xc[f][1][j]
                        + 5 * (int32_t)xc[f][2][i] * xc[f][2][j];
                }
            pafZ0[so] = sZ;
            int64_t r = (int64_t)sZ - g_target_z0[so];
            eZ0 += g_orb_mult[so] * r * r;
        }
    }

    int64_t eval_flip_free(int f, int o, int32_t dZ_out[NORB]) const {
        int dv1 = -2 * x[f][o][1];
        int dv2 = -2 * x[f][o][2];
        int sz = g_orbs[o].sz;
        int p0 = g_orbs[o].members[0];
        int p1 = (sz == 2) ? g_orbs[o].members[1] : -1;
        int64_t dE = 0;
        for (int so = 0; so < NORB; ++so) {
            int d = g_orbs[so].rep;
            int32_t n1 = 0, n2 = 0, self_p = 0;
            int q0p = g_add54[p0][d], q0m = g_sub54[p0][d];
            n1 += xc[f][1][q0p] + xc[f][1][q0m];
            n2 += xc[f][2][q0p] + xc[f][2][q0m];
            if (q0p == p0) ++self_p;
            if (sz == 2) {
                int q1p = g_add54[p1][d], q1m = g_sub54[p1][d];
                n1 += xc[f][1][q1p] + xc[f][1][q1m];
                n2 += xc[f][2][q1p] + xc[f][2][q1m];
                if (q1p == p1) ++self_p;
                if (q0p == p1) ++self_p;
                if (q1p == p0) ++self_p;
            }
            int32_t ch = 5 * (dv1 * n1 + dv2 * n2 + self_p * (dv1 * dv1 + dv2 * dv2));
            dZ_out[so] = ch;
            int64_t r0 = (int64_t)pafZ0[so] - g_target_z0[so];
            int64_t r1 = r0 + ch;
            dE += g_orb_mult[so] * (r1 * r1 - r0 * r0);
        }
        return dE;
    }

    void apply_flip_free(int f, int o, const int32_t dZ_in[NORB]) {
        x[f][o][1] = -x[f][o][1];
        x[f][o][2] = -x[f][o][2];
        for (int m = 0; m < g_orbs[o].sz; ++m) {
            int idx = g_orbs[o].members[m];
            xc[f][1][idx] = x[f][o][1];
            xc[f][2][idx] = x[f][o][2];
        }
        eZ0 = 0;
        for (int so = 0; so < NORB; ++so) {
            pafZ0[so] += dZ_in[so];
            int64_t r = (int64_t)pafZ0[so] - g_target_z0[so];
            eZ0 += g_orb_mult[so] * r * r;
        }
    }
};

static int verify_full_594(const Stage2State& st) {
    int8_t full[4][NG];
    for (int f = 0; f < 4; ++f)
        for (int a = 0; a < NA; ++a)
            for (int y = 0; y < NY; ++y) {
                int o = g_cell_to_orb[a * NY + y];
                for (int z = 0; z < NZ; ++z)
                    full[f][(a * NY + y) * NZ + z] = st.x[f][o][g_zclass[z]];
            }
    int bad = 0;
    for (int da = 0; da < NA; ++da)
        for (int dy = 0; dy < NY; ++dy)
            for (int dz = 0; dz < NZ; ++dz) {
                int target = (da == 0 && dy == 0 && dz == 0) ? 2376 : (da == 0 ? -20 : 4);
                int sum = 0;
                for (int f = 0; f < 4; ++f)
                    for (int a = 0; a < NA; ++a) {
                        int a2 = (a + da) % NA;
                        for (int y = 0; y < NY; ++y) {
                            int y2 = (y + dy) % NY;
                            for (int z = 0; z < NZ; ++z)
                                sum += full[f][(a * NY + y) * NZ + z] *
                                       full[f][(a2 * NY + y2) * NZ + ((z + dz) % NZ)];
                        }
                    }
                if (sum != target) ++bad;
            }
    return bad;
}

static int64_t run_stage2(const Stage1State& s1, double sec, Stage2State& out_best, uint64_t& out_steps) {
    auto t0 = std::chrono::steady_clock::now();
    std::mt19937_64 rng(0xCAFEBABE12345678ULL ^ (uint64_t)s1.eA);
    const int L = 8;
    std::vector<Stage2State> lad(L);
    double temps[L] = {10.0, 30.0, 90.0, 270.0, 800.0, 2400.0, 7200.0, 20000.0};
    for (int i = 0; i < L; ++i) lad[i].init_from_stage1(s1, rng);
    out_best = lad[0];
    int64_t bestZ = lad[0].eZ0;
    int32_t dZ[NORB];
    std::uniform_real_distribution<double> U(0.0, 1.0);
    uint64_t steps = 0;
    int nf = (int)lad[0].free_slots.size();
    if (nf == 0) { out_steps = 0; return bestZ; }

    while (bestZ > 0) {
        if ((steps & 4095ULL) == 0) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= sec) break;
        }
        for (int i = 0; i < L; ++i) {
            double invT = 1.0 / temps[i];
            for (int k = 0; k < 64; ++k) {
                auto [f, o] = lad[i].free_slots[rng() % nf];
                int64_t dE = lad[i].eval_flip_free(f, o, dZ);
                if (dE <= 0 || U(rng) < std::exp(-(double)dE * invT)) {
                    lad[i].apply_flip_free(f, o, dZ);
                    if (lad[i].eZ0 < bestZ) {
                        bestZ = lad[i].eZ0;
                        out_best = lad[i];
                        if (bestZ == 0) break;
                    }
                }
                ++steps;
            }
            if (bestZ == 0) break;
        }
        for (int i = 0; i < L - 1; ++i) {
            double dB = (1.0 / temps[i]) - (1.0 / temps[i + 1]);
            double dE = (double)(lad[i + 1].eZ0 - lad[i].eZ0);
            if (dE <= 0.0 || U(rng) < std::exp(-dB * dE)) std::swap(lad[i], lad[i + 1]);
        }
    }
    out_steps = steps;
    return bestZ;
}

int main(int argc, char** argv) {
    double stage1_sec = (argc > 1) ? std::atof(argv[1]) : 240.0;
    double stage2_sec = (argc > 2) ? std::atof(argv[2]) : 30.0;
    init_tables();

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<bool> found_full(false);
    std::atomic<int64_t> best_eA(1LL << 60);
    std::atomic<int> stage1_hits(0);
    std::atomic<uint64_t> total_steps(0);
    Stage1State best_s1;
    Stage2State best_s2;

    std::printf("Starting Wave 7 Two-Stage |U|=10 Sym84 H(2396) (stage1=%.1fs, stage2=%.1fs, threads=%d)\n",
                stage1_sec, stage2_sec, omp_get_max_threads());
    std::fflush(stdout);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0xD1B54A32D192ED03ULL ^ ((uint64_t)tid * 0x9E3779B97F4A7C15ULL));
        const int L = 10;
        std::vector<Stage1State> lad(L);
        double temps[L] = {
            800.0, 2200.0, 6000.0, 16000.0, 45000.0,
            120000.0, 320000.0, 900000.0, 2500000.0, 7000000.0
        };
        for (int i = 0; i < L; ++i) lad[i].init_exact_norm(rng);
        int32_t dA[NORB], dA2[NORB];
        std::uniform_real_distribution<double> U(0.0, 1.0);
        uint64_t lsteps = 0;

        while (!found_full.load(std::memory_order_relaxed)) {
            if ((lsteps & 16383ULL) == 0) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= stage1_sec) break;
            }
            for (int r = 0; r < L; ++r) {
                double invT = 1.0 / temps[r];
                for (int k = 0; k < 64; ++k) {
                    if ((rng() & 3) == 0) {
                        int f1 = (int)(rng() & 3), o1 = (int)(rng() % NORB);
                        int f2 = (int)(rng() & 3), o2 = (int)(rng() % NORB);
                        if ((f1 != f2 || o1 != o2) && g_orbs[o1].sz == g_orbs[o2].sz) {
                            int16_t v1 = lad[r].a_orb[f1][o1], v2 = lad[r].a_orb[f2][o2];
                            int16_t nv1 = (rng() & 1) ? v2 : -v2;
                            int16_t nv2 = (rng() & 1) ? v1 : -v1;
                            int64_t d1 = lad[r].eval_change(f1, o1, nv1, dA);
                            lad[r].apply_change(f1, o1, nv1, dA);
                            int64_t d2 = lad[r].eval_change(f2, o2, nv2, dA2);
                            int64_t dE = d1 + d2;
                            if (dE <= 0 || U(rng) < std::exp(-(double)dE * invT)) {
                                lad[r].apply_change(f2, o2, nv2, dA2);
                            } else {
                                int32_t rev[NORB];
                                for (int s = 0; s < NORB; ++s) rev[s] = -dA[s];
                                lad[r].apply_change(f1, o1, v1, rev);
                            }
                        }
                    } else {
                        int f = (int)(rng() & 3), o = (int)(rng() % NORB);
                        int16_t nv = VALS[rng() % 6];
                        int64_t dE = lad[r].eval_change(f, o, nv, dA);
                        if (dE <= 0 || U(rng) < std::exp(-(double)dE * invT)) {
                            lad[r].apply_change(f, o, nv, dA);
                        }
                    }
                    ++lsteps;
                    if (lad[r].eA < best_eA.load(std::memory_order_relaxed)) {
                        #pragma omp critical
                        {
                            if (lad[r].eA < best_eA.load()) {
                                best_eA.store(lad[r].eA);
                                best_s1 = lad[r];
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::printf("[Stage1 t=%.2fs] NEW BEST eA=%lld (pafA[0]=%d)\n",
                                            el, (long long)best_s1.eA, best_s1.pafA[0]);
                                std::fflush(stdout);
                            }
                        }
                    }
                    if (lad[r].eA == 0) {
                        int hit = stage1_hits.fetch_add(1) + 1;
                        Stage2State s2;
                        uint64_t s2_steps = 0;
                        int64_t zE = run_stage2(lad[r], 4.0, s2, s2_steps);
                        #pragma omp critical
                        {
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::printf("[Stage1->2 HIT #%d t=%.2fs] EXACT eA=0! Stage2 best eZ0=%lld (free=%zu, steps=%llu)\n",
                                        hit, el, (long long)zE, s2.free_slots.size(), (unsigned long long)s2_steps);
                            std::fflush(stdout);
                            if (zE == 0) {
                                best_s1 = lad[r];
                                best_s2 = s2;
                                found_full.store(true);
                            }
                        }
                        lad[r].init_exact_norm(rng);
                    }
                }
            }
            for (int it = 0; it < 16 && !found_full.load(std::memory_order_relaxed); ++it) {
                int bf = -1, bo = -1; int16_t bv = 0; int64_t bdE = 0;
                int32_t bdA[NORB];
                for (int f = 0; f < 4; ++f)
                    for (int o = 0; o < NORB; ++o)
                        for (int vi = 0; vi < 6; ++vi) {
                            int16_t nv = VALS[vi];
                            if (nv == lad[0].a_orb[f][o]) continue;
                            int64_t dE = lad[0].eval_change(f, o, nv, dA);
                            ++lsteps;
                            if (dE < bdE) { bdE = dE; bf = f; bo = o; bv = nv; std::memcpy(bdA, dA, sizeof(dA)); }
                        }
                if (bf == -1) break;
                lad[0].apply_change(bf, bo, bv, bdA);
                if (lad[0].eA < best_eA.load(std::memory_order_relaxed)) {
                    #pragma omp critical
                    {
                        if (lad[0].eA < best_eA.load()) {
                            best_eA.store(lad[0].eA);
                            best_s1 = lad[0];
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::printf("[Stage1 t=%.2fs] NEW BEST (polish) eA=%lld (pafA[0]=%d)\n",
                                        el, (long long)best_s1.eA, best_s1.pafA[0]);
                            std::fflush(stdout);
                        }
                    }
                }
            }
            for (int r = 0; r < L - 1; ++r) {
                double dB = (1.0 / temps[r]) - (1.0 / temps[r + 1]);
                double dE = (double)(lad[r + 1].eA - lad[r].eA);
                if (dE <= 0.0 || U(rng) < std::exp(-dB * dE)) std::swap(lad[r], lad[r + 1]);
            }
        }
        total_steps.fetch_add(lsteps, std::memory_order_relaxed);
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!found_full.load()) {
        uint64_t s2_steps = 0;
        int64_t zE = run_stage2(best_s1, stage2_sec, best_s2, s2_steps);
        int bad594 = verify_full_594(best_s2);
        std::printf("SUMMARY: elapsed=%.2fs stage1_steps=%llu stage1_hits=%d best_eA=%lld stage2_best_eZ0=%lld (free=%zu) full_594_bad=%d/594\n",
                    el, (unsigned long long)total_steps.load(), stage1_hits.load(),
                    (long long)best_s1.eA, (long long)zE, best_s2.free_slots.size(), bad594);
    } else {
        int bad594 = verify_full_594(best_s2);
        std::printf("EXACT_H2396_WITNESS_VERIFIED_594_OF_594! bad=%d/594\n", bad594);
        for (int f = 0; f < 4; ++f) {
            std::printf("BLOCK_%d:", f);
            for (int o = 0; o < NORB; ++o)
                std::printf(" (%d,%d,%d)", (int)best_s2.x[f][o][0], (int)best_s2.x[f][o][1], (int)best_s2.x[f][o][2]);
            std::printf("\n");
        }
    }
    return 0;
}
