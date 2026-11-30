// Wave 14 Ambitious Strike 6: H(2396) Zero-Symmetry GS-Propus (B = C) Zero-Float C++17 Solver
//
// Mathematical note (exact mod-8 obstruction proved via Control-System Sanity Test):
//   For ANY symmetric {-1,+1} sequence x of odd length m, PAF_x(s) == m - 4*(x0_bit ^ x_{i*}_bit) (mod 8)
//   where 2*i* == +-s (mod m). Hence all-symmetric Propus (A,B,B,D) forces |s_A +- s_D| = 2, which
//   excludes ALL 6 Propus row-sum triples for m = 599 (|s_A - s_D| in {6,18,20,34,42}).
//   Removing symmetry (Goethals-Seidel Propus GS(A,B,B,D), where A,B,D are general circulant)
//   eliminates the mod-8 obstruction completely while preserving exact 4m x 4m Hadamard orthogonality:
//     GS(A,B,B,D) * GS(A,B,B,D)^T = (A A^T + 2 B B^T + D D^T) (x) I_4 = 4m I_{4m}
//   iff PAF_A(s) + 2*PAF_B(s) + PAF_D(s) == 0 for all s = 1..(m-1)/2.
//
// Exact O(m/2) incremental PAF updates, weight-preserving 2-bit swaps + 1-bit moves,
// integer-only Parallel Tempering + Steepest-Descent Tabu + WalkSAT-Escape.
// Zero floating-point types or operations anywhere.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

namespace {

constexpr int MAX_M = 1024;
constexpr int MAX_K = 512;
constexpr int MAX_DE_TABLE = 2048;

struct SplitMix64 {
    uint64_t state;
    explicit SplitMix64(uint64_t s) : state(s) {}
    inline uint64_t next64() {
        uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline uint32_t next32() { return static_cast<uint32_t>(next64() >> 32); }
    inline int next_int(int bound) {
        return static_cast<int>(next64() % static_cast<uint64_t>(bound));
    }
};

struct Seq {
    int m = 0;
    int target_sum = 0;
    int cur_sum = 0;
    int weight = 1;  // 1 for A, D; 2 for B
    // ext[i] = x[i % m], rev[j] = x[(m - j) % m] for j in [0..2m-1]
    // Then x[(p + s) % m] = ext[p + s] and x[(p - s) % m] = rev[(m - p) + s], both forward contiguous!
    alignas(64) int8_t ext[2 * MAX_M];
    alignas(64) int8_t rev[2 * MAX_M];
    std::vector<int> pos_list;  // indices p in [0..m-1] with x[p] == +1
    std::vector<int> neg_list;  // indices p in [0..m-1] with x[p] == -1
    int pos_slot[MAX_M];
    int tabu_until[MAX_M];

    inline void set_entry(int p, int8_t v) {
        ext[p] = v;
        ext[p + m] = v;
        int rp = (p == 0) ? 0 : (m - p);
        rev[rp] = v;
        rev[rp + m] = v;
    }

    void init(int m_, int s_target, int w_, SplitMix64& rng) {
        m = m_;
        target_sum = s_target;
        weight = w_;
        std::memset(ext, 0, sizeof(ext));
        std::memset(rev, 0, sizeof(rev));
        std::memset(pos_slot, 0, sizeof(pos_slot));
        std::memset(tabu_until, 0, sizeof(tabu_until));

        if (((m - s_target) & 1) != 0 || s_target < -m || s_target > m) {
            std::fprintf(stderr, "Invalid row sum %d for m=%d\n", s_target, m);
            std::exit(2);
        }
        int n_neg = (m - s_target) / 2;

        std::vector<int> perm(static_cast<size_t>(m));
        for (int i = 0; i < m; ++i) perm[static_cast<size_t>(i)] = i;
        for (int i = m - 1; i > 0; --i) {
            int j = rng.next_int(i + 1);
            std::swap(perm[static_cast<size_t>(i)], perm[static_cast<size_t>(j)]);
        }

        pos_list.clear();
        neg_list.clear();
        pos_list.reserve(static_cast<size_t>(m));
        neg_list.reserve(static_cast<size_t>(m));

        for (int idx = 0; idx < m; ++idx) {
            int p = perm[static_cast<size_t>(idx)];
            int8_t v = (idx < n_neg) ? static_cast<int8_t>(-1) : static_cast<int8_t>(1);
            set_entry(p, v);
            if (v == 1) {
                pos_slot[p] = static_cast<int>(pos_list.size());
                pos_list.push_back(p);
            } else {
                pos_slot[p] = static_cast<int>(neg_list.size());
                neg_list.push_back(p);
            }
        }
        cur_sum = s_target;
    }

    inline void flip_bit(int p) {
        int8_t old_v = ext[p];
        int8_t new_v = static_cast<int8_t>(-old_v);
        set_entry(p, new_v);
        cur_sum -= 2 * static_cast<int>(old_v);

        if (old_v == 1) {
            int slot = pos_slot[p];
            int last = pos_list.back();
            pos_list[static_cast<size_t>(slot)] = last;
            pos_slot[last] = slot;
            pos_list.pop_back();

            pos_slot[p] = static_cast<int>(neg_list.size());
            neg_list.push_back(p);
        } else {
            int slot = pos_slot[p];
            int last = neg_list.back();
            neg_list[static_cast<size_t>(slot)] = last;
            pos_slot[last] = slot;
            neg_list.pop_back();

            pos_slot[p] = static_cast<int>(pos_list.size());
            pos_list.push_back(p);
        }
    }
};

struct PropusState {
    int m = 0;
    int k = 0;
    Seq seq[3];  // 0=A (w=1), 1=B (w=2), 2=D (w=1)
    // P[s] = (PAF_A[s] + 2*PAF_B[s] + PAF_D[s]) / 4 for s = 1..k (exact integer)
    alignas(64) int32_t P[MAX_K + 1];
    int64_t energy = 0;  // sum_{s=1}^k P[s]^2  (E_paf_raw = 16 * energy)

    void init(int m_, int sA, int sB, int sD, SplitMix64& rng) {
        m = m_;
        k = m_ / 2;
        seq[0].init(m_, sA, 1, rng);
        seq[1].init(m_, sB, 2, rng);
        seq[2].init(m_, sD, 1, rng);
        recompute_full();
    }

    void recompute_full() {
        energy = 0;
        P[0] = 0;
        for (int s = 1; s <= k; ++s) {
            int32_t total = 0;
            for (int c = 0; c < 3; ++c) {
                int32_t paf = 0;
                const int8_t* e = seq[c].ext;
                for (int i = 0; i < m; ++i) {
                    paf += static_cast<int32_t>(e[i]) * static_cast<int32_t>(e[i + s]);
                }
                total += seq[c].weight * paf;
            }
            if ((total & 3) != 0) {
                std::fprintf(stderr, "FATAL: PAF_total[%d]=%d not divisible by 4!\n", s, total);
                std::exit(3);
            }
            P[s] = total / 4;
            energy += static_cast<int64_t>(P[s]) * static_cast<int64_t>(P[s]);
        }
    }

    // Evaluate 1-bit flip at index p in seq[c], filling d[1..k] and returning exact delta_energy.
    // Delta PAF_x[s] = -2 * x[p] * (ext[p+s] + rev[m-p+s]) -> Delta P[s] = w * (-x[p] * sum / 2).
    inline int64_t eval_1bit(int c, int p, int32_t* __restrict d) const {
        const Seq& sq = seq[c];
        const int8_t* __restrict ep = sq.ext + p;
        const int8_t* __restrict em = sq.rev + (m - p);
        const int32_t factor = -sq.weight * static_cast<int32_t>(sq.ext[p]);
        const int32_t* __restrict Pv = P;

        int64_t dE = 0;
        for (int s = 1; s <= k; ++s) {
            int32_t pair_sum = static_cast<int32_t>(ep[s]) + static_cast<int32_t>(em[s]);
            int32_t ds = (factor * pair_sum) >> 1;
            d[s] = ds;
            dE += static_cast<int64_t>(ds) * static_cast<int64_t>(2 * Pv[s] + ds);
        }
        return dE;
    }

    inline void apply_1bit(int c, int p, const int32_t* __restrict d, int64_t dE) {
        seq[c].flip_bit(p);
        for (int s = 1; s <= k; ++s) {
            P[s] += d[s];
        }
        energy += dE;
    }

    // Evaluate weight-preserving 2-bit swap (p with x[p]=+1, q with x[q]=-1) in seq[c].
    // Delta PAF_x[s] = 2 * ((x[q+s]+x[q-s]) - (x[p+s]+x[p-s])) (- 4 at s = s_dist)
    // Delta P[s] = w * (((x[q+s]+x[q-s]) - (x[p+s]+x[p-s])) >> 1) (- w at s = s_dist)
    inline int64_t eval_2bit_swap(int c, int p, int q, int32_t* __restrict d) const {
        const Seq& sq = seq[c];
        const int w = sq.weight;
        const int8_t* __restrict ep1 = sq.ext + p;
        const int8_t* __restrict ep2 = sq.rev + (m - p);
        const int8_t* __restrict eq1 = sq.ext + q;
        const int8_t* __restrict eq2 = sq.rev + (m - q);
        const int32_t* __restrict Pv = P;

        for (int s = 1; s <= k; ++s) {
            int32_t raw = (static_cast<int32_t>(eq1[s]) + static_cast<int32_t>(eq2[s])) -
                          (static_cast<int32_t>(ep1[s]) + static_cast<int32_t>(ep2[s]));
            d[s] = w * (raw >> 1);
        }
        int dist = (p > q) ? (p - q) : (q - p);
        int s_dist = (dist <= k) ? dist : (m - dist);
        d[s_dist] -= w;

        int64_t dE = 0;
        for (int s = 1; s <= k; ++s) {
            int32_t ds = d[s];
            dE += static_cast<int64_t>(ds) * static_cast<int64_t>(2 * Pv[s] + ds);
        }
        return dE;
    }

    inline void apply_2bit_swap(int c, int p, int q, const int32_t* __restrict d, int64_t dE) {
        seq[c].flip_bit(p);
        seq[c].flip_bit(q);
        for (int s = 1; s <= k; ++s) {
            P[s] += d[s];
        }
        energy += dE;
    }
};

// Independent O(m^2) exact orthogonality verifier for GS-Propus GS(A, B, B, D)
bool verify_propus_exact(const PropusState& st, int& out_sA, int& out_sB, int& out_sD) {
    const int m = st.m;
    const int k = st.k;
    int sums[3] = {0, 0, 0};
    for (int c = 0; c < 3; ++c) {
        for (int i = 0; i < m; ++i) {
            int8_t v = st.seq[c].ext[i];
            if (v != 1 && v != -1) return false;
            sums[c] += static_cast<int>(v);
        }
    }
    out_sA = sums[0];
    out_sB = sums[1];
    out_sD = sums[2];
    int64_t norm_sq = static_cast<int64_t>(out_sA) * out_sA +
                      2LL * static_cast<int64_t>(out_sB) * out_sB +
                      static_cast<int64_t>(out_sD) * out_sD;
    if (norm_sq != 4LL * m) return false;

    for (int s = 1; s <= k; ++s) {
        int64_t pafA = 0, pafB = 0, pafD = 0;
        for (int i = 0; i < m; ++i) {
            int j = (i + s >= m) ? (i + s - m) : (i + s);
            pafA += static_cast<int64_t>(st.seq[0].ext[i]) * st.seq[0].ext[j];
            pafB += static_cast<int64_t>(st.seq[1].ext[i]) * st.seq[1].ext[j];
            pafD += static_cast<int64_t>(st.seq[2].ext[i]) * st.seq[2].ext[j];
        }
        if (pafA + 2 * pafB + pafD != 0) return false;
    }
    return true;
}

void write_witness_file(const std::string& path, const PropusState& st, int sA, int sB, int sD) {
    std::ofstream ofs(path);
    ofs << "# VERIFIED EXACT GS-PROPUS (B = C) HADAMARD MATRIX H(" << (4 * st.m) << ")\n";
    ofs << "# Construction: Goethals-Seidel array GS(A, B, B, D) with general circulant A, B, D\n";
    ofs << "# m = " << st.m << ", (s_A, s_B, s_D) = (" << sA << ", " << sB << ", " << sD << ")\n";
    ofs << "# s_A^2 + 2*s_B^2 + s_D^2 = "
        << (static_cast<int64_t>(sA) * sA + 2LL * sB * sB + static_cast<int64_t>(sD) * sD)
        << " == " << (4 * st.m) << "\n";
    ofs << "# PAF_A(s) + 2*PAF_B(s) + PAF_D(s) == 0 for ALL s = 1.." << st.k << "\n";
    const char* names[3] = {"A", "B", "D"};
    for (int c = 0; c < 3; ++c) {
        ofs << names[c] << ":";
        for (int i = 0; i < st.m; ++i) {
            ofs << (st.seq[c].ext[i] == 1 ? '+' : '-');
        }
        ofs << "\n";
    }
    ofs.close();
}

// Pure integer-only Metropolis threshold table: thresh[d] = floor((2^32 - 1) * (num/den)^d)
struct IntTempTable {
    uint32_t thresh[MAX_DE_TABLE];
    uint64_t num = 1;
    uint64_t den = 1;

    void build(uint64_t num_, uint64_t den_) {
        num = num_;
        den = den_;
        uint64_t val = 0xFFFFFFFFULL;
        thresh[0] = static_cast<uint32_t>(val);
        for (int d = 1; d < MAX_DE_TABLE; ++d) {
            val = (val * num) / den;
            thresh[d] = static_cast<uint32_t>(val);
        }
    }

    inline bool accept(int64_t dE, SplitMix64& rng) const {
        if (dE <= 0) return true;
        if (dE >= MAX_DE_TABLE) return false;
        return rng.next32() < thresh[dE];
    }
};

struct Config {
    int m = 599;
    int sA = 43;
    int sB = 3;
    int sD = 23;
    int threads = 4;
    int seconds = 15;
    uint64_t seed = 20261201ULL;
    std::string out_path = "H2396_PROPUS_WITNESS.txt";
};

std::atomic<bool> g_found{false};
std::atomic<int64_t> g_global_best_e{1LL << 60};
std::atomic<uint64_t> g_total_evals{0};
std::mutex g_io_mutex;

void worker_thread(int tid, const Config& cfg,
                   std::chrono::steady_clock::time_point deadline) {
    SplitMix64 rng(cfg.seed ^ (0x9e3779b97f4a7c15ULL * static_cast<uint64_t>(tid + 1)));

    constexpr int NUM_PT = 6;
    PropusState pt[NUM_PT];
    IntTempTable temps[NUM_PT];
    // Rational decay factors (num/den) for delta E in reduced units (E_raw = 16 * E)
    // Cache-resident 6-replica ladder: cold (T~4) through hot mixing (T~128)
    const uint64_t nums_large[NUM_PT] = {3, 7, 15, 31, 63, 127};
    const uint64_t dens_large[NUM_PT] = {4, 8, 16, 32, 64, 128};
    const uint64_t nums_small[NUM_PT] = {1, 3, 7, 15, 31, 63};
    const uint64_t dens_small[NUM_PT] = {2, 4, 8, 16, 32, 64};

    for (int r = 0; r < NUM_PT; ++r) {
        if (cfg.m <= 50) {
            temps[r].build(nums_small[r], dens_small[r]);
        } else {
            temps[r].build(nums_large[r], dens_large[r]);
        }
        pt[r].init(cfg.m, cfg.sA, cfg.sB, cfg.sD, rng);
    }

    IntTempTable swap_tables[NUM_PT - 1];
    for (int r = 0; r < NUM_PT - 1; ++r) {
        uint64_t d_swap = 2 * temps[r].den;
        swap_tables[r].build(d_swap - 1, d_swap);
    }

    PropusState tabu;
    tabu.init(cfg.m, cfg.sA, cfg.sB, cfg.sD, rng);
    int tabu_step = 0;
    int tabu_stagnation = 0;
    int64_t tabu_best = tabu.energy;

    alignas(64) int32_t d_buf[MAX_K + 1];
    alignas(64) int32_t d_best[MAX_K + 1];

    uint64_t local_evals = 0;
    int64_t local_best = 1LL << 60;

    auto check_solution = [&](const PropusState& st) {
        if (st.energy < local_best) {
            local_best = st.energy;
            int64_t prev = g_global_best_e.load(std::memory_order_relaxed);
            while (local_best < prev &&
                   !g_global_best_e.compare_exchange_weak(prev, local_best,
                                                          std::memory_order_relaxed)) {}
        }
        if (st.energy == 0) {
            int sA_v = 0, sB_v = 0, sD_v = 0;
            if (verify_propus_exact(st, sA_v, sB_v, sD_v)) {
                bool expected = false;
                if (g_found.compare_exchange_strong(expected, true)) {
                    std::lock_guard<std::mutex> lk(g_io_mutex);
                    write_witness_file(cfg.out_path, st, sA_v, sB_v, sD_v);
                    std::printf("WITNESS_FOUND thread=%d m=%d (sA,sB,sD)=(%d,%d,%d) file=%s\n",
                                tid, st.m, sA_v, sB_v, sD_v, cfg.out_path.c_str());
                    std::fflush(stdout);
                }
            }
        }
    };

    for (int r = 0; r < NUM_PT; ++r) check_solution(pt[r]);
    check_solution(tabu);

    uint64_t iter = 0;
    while (!g_found.load(std::memory_order_relaxed)) {
        if ((iter & 255ULL) == 0ULL) {
            if (std::chrono::steady_clock::now() >= deadline) break;
        }
        ++iter;

        // 1. Run 32 exact 2-bit swap Metropolis steps on each PT replica
        for (int r = 0; r < NUM_PT; ++r) {
            PropusState& st = pt[r];
            for (int step = 0; step < 32; ++step) {
                int c = rng.next_int(3);
                const Seq& sq = st.seq[c];
                if (sq.pos_list.empty() || sq.neg_list.empty()) continue;
                int p = sq.pos_list[static_cast<size_t>(
                    rng.next_int(static_cast<int>(sq.pos_list.size())))];
                int q = sq.neg_list[static_cast<size_t>(
                    rng.next_int(static_cast<int>(sq.neg_list.size())))];
                int64_t dE = st.eval_2bit_swap(c, p, q, d_buf);
                ++local_evals;
                if (temps[r].accept(dE, rng)) {
                    st.apply_2bit_swap(c, p, q, d_buf, dE);
                    if (st.energy < local_best) {
                        check_solution(st);
                        if (g_found.load(std::memory_order_relaxed)) break;
                    }
                }
            }
            if (g_found.load(std::memory_order_relaxed)) break;
        }
        if (g_found.load(std::memory_order_relaxed)) break;

        // 2. Parallel Tempering replica exchange
        int parity = static_cast<int>(iter & 1ULL);
        for (int r = parity; r + 1 < NUM_PT; r += 2) {
            int64_t diff = pt[r + 1].energy - pt[r].energy;
            if (diff <= 0 || swap_tables[r].accept(diff, rng)) {
                std::swap(pt[r], pt[r + 1]);
            }
        }

        // 3. Steepest-Descent Tabu + WalkSAT-Escape on `tabu` state
        // Uses 1-bit flip at p + best non-tabu 1-bit counter-flip at q (exact row-sum lock)
        {
            ++tabu_step;
            if ((iter & 1023ULL) == 0ULL && pt[0].energy < tabu.energy) {
                tabu = pt[0];
                tabu_best = tabu.energy;
                tabu_stagnation = 0;
            }

            int c = rng.next_int(3);
            Seq& sq = tabu.seq[c];
            if (!sq.pos_list.empty() && !sq.neg_list.empty()) {
                int p = sq.pos_list[static_cast<size_t>(
                    rng.next_int(static_cast<int>(sq.pos_list.size())))];
                if ((tabu_step & 3) == 0) {
                    int best_s = 1;
                    int32_t max_abs = 0;
                    for (int s = 1; s <= tabu.k; ++s) {
                        int32_t a = tabu.P[s] >= 0 ? tabu.P[s] : -tabu.P[s];
                        if (a > max_abs) {
                            max_abs = a;
                            best_s = s;
                        }
                    }
                    int cand_p = (rng.next_int(tabu.m) + best_s) % tabu.m;
                    if (sq.ext[cand_p] == 1) p = cand_p;
                }

                int64_t dE1 = tabu.eval_1bit(c, p, d_buf);
                ++local_evals;
                tabu.apply_1bit(c, p, d_buf, dE1);

                int n_neg = static_cast<int>(sq.neg_list.size());
                int n_scan = (cfg.m <= 50) ? n_neg : std::min(n_neg, 24);
                int best_q = -1;
                int64_t best_dE2 = 1LL << 60;
                int tenure = (cfg.m <= 50) ? 4 : 20;

                for (int s_idx = 0; s_idx < n_scan; ++s_idx) {
                    int q = (n_scan == n_neg)
                                ? sq.neg_list[static_cast<size_t>(s_idx)]
                                : sq.neg_list[static_cast<size_t>(rng.next_int(n_neg))];
                    if (q == p) continue;
                    int64_t dE2 = tabu.eval_1bit(c, q, d_buf);
                    ++local_evals;
                    bool is_tabu = (sq.tabu_until[q] > tabu_step);
                    int64_t total_new_e = tabu.energy + dE2;
                    if ((!is_tabu || total_new_e < tabu_best) && dE2 < best_dE2) {
                        best_dE2 = dE2;
                        best_q = q;
                        std::memcpy(d_best + 1, d_buf + 1,
                                    static_cast<size_t>(tabu.k) * sizeof(int32_t));
                    }
                }

                if (best_q != -1) {
                    tabu.apply_1bit(c, best_q, d_best, best_dE2);
                    sq.tabu_until[p] = tabu_step + tenure;
                    sq.tabu_until[best_q] = tabu_step + tenure;
                    if (tabu.energy < tabu_best) {
                        tabu_best = tabu.energy;
                        tabu_stagnation = 0;
                        check_solution(tabu);
                    } else {
                        ++tabu_stagnation;
                    }
                } else {
                    int64_t rev_dE = tabu.eval_1bit(c, p, d_buf);
                    tabu.apply_1bit(c, p, d_buf, rev_dE);
                }

                if (tabu_stagnation > (cfg.m <= 50 ? 200 : 1200)) {
                    for (int kick = 0; kick < 4; ++kick) {
                        int kc = rng.next_int(3);
                        Seq& ksq = tabu.seq[kc];
                        if (ksq.pos_list.empty() || ksq.neg_list.empty()) continue;
                        int kp = ksq.pos_list[static_cast<size_t>(
                            rng.next_int(static_cast<int>(ksq.pos_list.size())))];
                        int kq = ksq.neg_list[static_cast<size_t>(
                            rng.next_int(static_cast<int>(ksq.neg_list.size())))];
                        int64_t kdE = tabu.eval_2bit_swap(kc, kp, kq, d_buf);
                        tabu.apply_2bit_swap(kc, kp, kq, d_buf, kdE);
                        ++local_evals;
                    }
                    tabu_stagnation = 0;
                }
            }
        }
    }

    g_total_evals.fetch_add(local_evals, std::memory_order_relaxed);
}

Config parse_args(int argc, char** argv) {
    Config cfg;
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--m" && i + 1 < argc) cfg.m = std::atoi(argv[++i]);
        else if (arg == "--sa" && i + 1 < argc) cfg.sA = std::atoi(argv[++i]);
        else if (arg == "--sb" && i + 1 < argc) cfg.sB = std::atoi(argv[++i]);
        else if (arg == "--sd" && i + 1 < argc) cfg.sD = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) cfg.threads = std::atoi(argv[++i]);
        else if (arg == "--seconds" && i + 1 < argc) cfg.seconds = std::atoi(argv[++i]);
        else if (arg == "--seed" && i + 1 < argc) cfg.seed = std::strtoull(argv[++i], nullptr, 10);
        else if (arg == "--out" && i + 1 < argc) cfg.out_path = argv[++i];
    }
    return cfg;
}

}  // namespace

int main(int argc, char** argv) {
    Config cfg = parse_args(argc, argv);
    if (cfg.m < 3 || (cfg.m % 2) == 0 || cfg.m >= MAX_M) {
        std::fprintf(stderr, "Error: m must be odd in [3, %d)\n", MAX_M);
        return 2;
    }
    int64_t sum_sq = static_cast<int64_t>(cfg.sA) * cfg.sA +
                     2LL * static_cast<int64_t>(cfg.sB) * cfg.sB +
                     static_cast<int64_t>(cfg.sD) * cfg.sD;
    if (sum_sq != 4LL * cfg.m) {
        std::fprintf(stderr, "Error: sA^2 + 2*sB^2 + sD^2 = %lld != 4*m = %lld\n",
                     static_cast<long long>(sum_sq), static_cast<long long>(4LL * cfg.m));
        return 2;
    }

    std::printf("START GS-Propus-H(%d) m=%d triple=(%d,%d,%d) threads=%d seconds=%d seed=%llu\n",
                4 * cfg.m, cfg.m, cfg.sA, cfg.sB, cfg.sD, cfg.threads, cfg.seconds,
                static_cast<unsigned long long>(cfg.seed));
    std::fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    auto deadline = t0 + std::chrono::seconds(cfg.seconds);

    std::vector<std::thread> pool;
    pool.reserve(static_cast<size_t>(cfg.threads));
    for (int t = 0; t < cfg.threads; ++t) {
        pool.emplace_back(worker_thread, t, std::cref(cfg), deadline);
    }
    for (auto& th : pool) th.join();

    auto t1 = std::chrono::steady_clock::now();
    int64_t elapsed_ms =
        std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    if (elapsed_ms < 1) elapsed_ms = 1;

    uint64_t evals = g_total_evals.load();
    uint64_t evals_per_sec = (evals * 1000ULL) / static_cast<uint64_t>(elapsed_ms);
    int64_t best_e_red = g_global_best_e.load();
    int64_t best_e_raw = 16LL * best_e_red;

    std::printf("SUMMARY m=%d triple=(%d,%d,%d) found=%d best_E_red=%lld best_E_raw=%lld "
                "evals=%llu elapsed_ms=%lld evals_per_sec=%llu\n",
                cfg.m, cfg.sA, cfg.sB, cfg.sD, g_found.load() ? 1 : 0,
                static_cast<long long>(best_e_red), static_cast<long long>(best_e_raw),
                static_cast<unsigned long long>(evals), static_cast<long long>(elapsed_ms),
                static_cast<unsigned long long>(evals_per_sec));
    return 0;
}
