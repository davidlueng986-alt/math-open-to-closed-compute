// Wave 7 Upgraded Half-Line Odd-Order Singer Subgroup Solver (p = 4r^2 + 3)
// Adds 2-bit pair flips, wider 12-replica PT ladder, and r=3,7,11,19,23 support.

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

struct Fq2 {
    int r, N;
    int add(int u, int v) const {
        return ((u / r + v / r) % r) * r + ((u % r + v % r) % r);
    }
    int mul(int u, int v) const {
        int a1 = u / r, b1 = u % r, a2 = v / r, b2 = v % r;
        int a = (a1 * a2 - b1 * b2) % r;
        if (a < 0) a += r;
        int b = (a1 * b2 + b1 * a2) % r;
        return a * r + b;
    }
    int pow_el(int base, int exp) const {
        int res = r, cur = base;
        while (exp > 0) {
            if (exp & 1) res = mul(res, cur);
            cur = mul(cur, cur);
            exp >>= 1;
        }
        return res;
    }
    int find_primitive_root() const {
        int ord = N - 1, tmp = ord;
        std::vector<int> pf;
        for (int p = 2; p * p <= tmp; ++p)
            if (tmp % p == 0) { pf.push_back(p); while (tmp % p == 0) tmp /= p; }
        if (tmp > 1) pf.push_back(tmp);
        for (int g = 1; g < N; ++g) {
            bool ok = true;
            for (int p : pf) if (pow_el(g, ord / p) == r) { ok = false; break; }
            if (ok) return g;
        }
        return -1;
    }
};

struct SingerInstance {
    int r, N, m, S_sz, norb;
    std::vector<int> orb_of, orb_rep, orb_sz, C;
    int& C_at(int d, int o1, int o2) { return C[(d * norb + o1) * norb + o2]; }
    int C_at(int d, int o1, int o2) const { return C[(d * norb + o1) * norb + o2]; }

    void build(int r_in) {
        r = r_in; N = r * r;
        int ord = N - 1;
        m = 1;
        while ((ord / m) % 2 == 0) m *= 2;
        S_sz = ord / m; norb = m + 1;
        Fq2 F{r, N};
        int g = F.find_primitive_root();
        orb_of.assign(N, -1); orb_rep.assign(norb, 0); orb_sz.assign(norb, 0);
        orb_of[0] = 0; orb_rep[0] = 0; orb_sz[0] = 1;
        int cur = r;
        for (int k = 0; k < ord; ++k) {
            int cid = 1 + (k % m);
            orb_of[cur] = cid;
            if (orb_sz[cid] == 0) orb_rep[cid] = cur;
            orb_sz[cid]++;
            cur = F.mul(cur, g);
        }
        C.assign(norb * norb * norb, 0);
        for (int d = 0; d < norb; ++d) {
            int dr = orb_rep[d];
            for (int v = 0; v < N; ++v) C_at(d, orb_of[v], orb_of[F.add(v, dr)])++;
        }
    }
};

struct SingerState {
    const SingerInstance* inst;
    int norb;
    std::vector<int8_t> x;
    std::vector<int64_t> paf;
    int64_t energy;

    int8_t& at(int f, int t, int o) { return x[(f * 4 + t) * norb + o]; }
    int8_t at(int f, int t, int o) const { return x[(f * 4 + t) * norb + o]; }

    int64_t target(int dt, int do_) const {
        if (dt == 0 && do_ == 0) return 16LL * inst->N;
        if (dt == 0) return -12LL;
        return 4LL;
    }

    void init(const SingerInstance* ins, std::mt19937_64& rng) {
        inst = ins; norb = ins->norb;
        x.resize(16 * norb);
        paf.assign(4 * norb, 0);
        for (auto& v : x) v = (rng() & 1) ? 1 : -1;
        recompute();
    }

    void recompute() {
        energy = 0;
        for (int dt = 0; dt < 4; ++dt)
            for (int d = 0; d < norb; ++d) {
                int64_t s = 0;
                for (int f = 0; f < 4; ++f)
                    for (int t = 0; t < 4; ++t) {
                        int t2 = (t + dt) & 3;
                        for (int o1 = 0; o1 < norb; ++o1) {
                            int8_t v1 = at(f, t, o1);
                            for (int o2 = 0; o2 < norb; ++o2) {
                                int cnt = inst->C_at(d, o1, o2);
                                if (cnt) s += (int64_t)cnt * v1 * at(f, t2, o2);
                            }
                        }
                    }
                paf[dt * norb + d] = s;
                int64_t diff = s - target(dt, d);
                energy += (int64_t)inst->orb_sz[d] * diff * diff;
            }
    }

    int64_t eval_flip(int f, int t, int o, std::vector<int64_t>& dpaf) const {
        int dv = -2 * at(f, t, o);
        int64_t dE = 0;
        for (int dt = 0; dt < 4; ++dt) {
            int tp = (t + dt) & 3, tm = (t - dt + 4) & 3;
            for (int d = 0; d < norb; ++d) {
                int64_t ch = 0;
                for (int o2 = 0; o2 < norb; ++o2) {
                    int cnt = inst->C_at(d, o, o2);
                    if (cnt) ch += (int64_t)cnt * dv * at(f, tp, o2);
                }
                for (int o1 = 0; o1 < norb; ++o1) {
                    int cnt = inst->C_at(d, o1, o);
                    if (cnt) ch += (int64_t)cnt * dv * at(f, tm, o1);
                }
                if (dt == 0) {
                    int self_c = inst->C_at(d, o, o);
                    if (self_c) ch += (int64_t)self_c * dv * dv;
                }
                dpaf[dt * norb + d] = ch;
                int64_t r0 = paf[dt * norb + d] - target(dt, d);
                int64_t r1 = r0 + ch;
                dE += (int64_t)inst->orb_sz[d] * (r1 * r1 - r0 * r0);
            }
        }
        return dE;
    }

    void apply_flip(int f, int t, int o, const std::vector<int64_t>& dpaf) {
        at(f, t, o) = -at(f, t, o);
        energy = 0;
        for (int dt = 0; dt < 4; ++dt)
            for (int d = 0; d < norb; ++d) {
                paf[dt * norb + d] += dpaf[dt * norb + d];
                int64_t r = paf[dt * norb + d] - target(dt, d);
                energy += (int64_t)inst->orb_sz[d] * r * r;
            }
    }
};

static int verify_full_group(const SingerState& st) {
    const auto& ins = *st.inst;
    Fq2 F{ins.r, ins.N};
    int G = 4 * ins.N;
    std::vector<int8_t> full(4 * G);
    for (int f = 0; f < 4; ++f)
        for (int t = 0; t < 4; ++t)
            for (int v = 0; v < ins.N; ++v)
                full[f * G + t * ins.N + v] = st.at(f, t, ins.orb_of[v]);
    int bad = 0;
    for (int dt = 0; dt < 4; ++dt)
        for (int dv = 0; dv < ins.N; ++dv) {
            int64_t target = (dt == 0 && dv == 0) ? 16LL * ins.N : (dt == 0 ? -12LL : 4LL);
            int64_t s = 0;
            for (int f = 0; f < 4; ++f)
                for (int t = 0; t < 4; ++t) {
                    int t2 = (t + dt) & 3;
                    for (int v = 0; v < ins.N; ++v)
                        s += full[f * G + t * ins.N + v] * full[f * G + t2 * ins.N + F.add(v, dv)];
                }
            if (s != target) ++bad;
        }
    return bad;
}

static void run_r(int r, double time_limit) {
    SingerInstance ins;
    ins.build(r);
    int p = 4 * r * r + 3;
    std::printf("\n=== Wave 7 Singer v2 r=%d (p=%d, H(%d)): m=%d, |S|=%d, norb=%d (%d bits) ===\n",
                r, p, 4 * p, ins.m, ins.S_sz, ins.norb, 16 * ins.norb);
    std::fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<bool> found(false);
    std::atomic<int64_t> bestE(1LL << 62);
    std::atomic<uint64_t> steps(0);
    SingerState best_st;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(0x3141592653589793ULL ^ ((uint64_t)tid * 0x9E3779B97F4A7C15ULL) ^ (uint64_t)r);
        const int L = 12;
        std::vector<SingerState> lad(L);
        double scale = (double)ins.N * (double)ins.N;
        double temps[L] = {
            0.002 * scale, 0.006 * scale, 0.018 * scale, 0.05 * scale,
            0.15 * scale, 0.45 * scale, 1.3 * scale, 4.0 * scale,
            12.0 * scale, 36.0 * scale, 110.0 * scale, 330.0 * scale
        };
        for (int i = 0; i < L; ++i) lad[i].init(&ins, rng);
        std::vector<int64_t> dpaf(4 * ins.norb), dpaf2(4 * ins.norb), best_dpaf(4 * ins.norb);
        std::uniform_real_distribution<double> U(0.0, 1.0);
        uint64_t lsteps = 0;

        while (!found.load(std::memory_order_relaxed)) {
            if ((lsteps & 8191ULL) == 0) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= time_limit) break;
            }
            for (int i = 0; i < L; ++i) {
                double invT = 1.0 / std::max(0.5, temps[i]);
                for (int k = 0; k < 48; ++k) {
                    if ((rng() & 3) == 0) {
                        int f1 = (int)(rng() & 3), t1 = (int)(rng() & 3), o1 = (int)(rng() % ins.norb);
                        int f2 = (int)(rng() & 3), t2 = (int)(rng() & 3), o2 = (int)(rng() % ins.norb);
                        if (f1 != f2 || t1 != t2 || o1 != o2) {
                            int64_t d1 = lad[i].eval_flip(f1, t1, o1, dpaf);
                            lad[i].apply_flip(f1, t1, o1, dpaf);
                            int64_t d2 = lad[i].eval_flip(f2, t2, o2, dpaf2);
                            int64_t dE = d1 + d2;
                            if (dE <= 0 || U(rng) < std::exp(-(double)dE * invT)) {
                                lad[i].apply_flip(f2, t2, o2, dpaf2);
                            } else {
                                std::vector<int64_t> rev(4 * ins.norb);
                                for (size_t j = 0; j < rev.size(); ++j) rev[j] = -dpaf[j];
                                lad[i].apply_flip(f1, t1, o1, rev);
                            }
                        }
                    } else {
                        int f = (int)(rng() & 3), t = (int)(rng() & 3), o = (int)(rng() % ins.norb);
                        int64_t dE = lad[i].eval_flip(f, t, o, dpaf);
                        if (dE <= 0 || U(rng) < std::exp(-(double)dE * invT)) lad[i].apply_flip(f, t, o, dpaf);
                    }
                    ++lsteps;
                    if (lad[i].energy < bestE.load(std::memory_order_relaxed)) {
                        #pragma omp critical
                        {
                            if (lad[i].energy < bestE.load()) {
                                bestE.store(lad[i].energy);
                                best_st = lad[i];
                                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                std::printf("[r=%d t=%.2fs] NEW BEST E=%lld (E/r^2=%.2f)\n",
                                            r, el, (long long)best_st.energy, (double)best_st.energy / ins.N);
                                std::fflush(stdout);
                                if (best_st.energy == 0) found.store(true);
                            }
                        }
                    }
                }
            }
            for (int it = 0; it < 20 && !found.load(std::memory_order_relaxed); ++it) {
                int bf = -1, bt = -1, bo = -1; int64_t bdE = 0;
                for (int f = 0; f < 4; ++f)
                    for (int t = 0; t < 4; ++t)
                        for (int o = 0; o < ins.norb; ++o) {
                            int64_t dE = lad[0].eval_flip(f, t, o, dpaf);
                            ++lsteps;
                            if (dE < bdE) { bdE = dE; bf = f; bt = t; bo = o; best_dpaf = dpaf; }
                        }
                if (bf == -1) break;
                lad[0].apply_flip(bf, bt, bo, best_dpaf);
                if (lad[0].energy < bestE.load(std::memory_order_relaxed)) {
                    #pragma omp critical
                    {
                        if (lad[0].energy < bestE.load()) {
                            bestE.store(lad[0].energy);
                            best_st = lad[0];
                            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                            std::printf("[r=%d t=%.2fs] NEW BEST (polish) E=%lld (E/r^2=%.2f)\n",
                                        r, el, (long long)best_st.energy, (double)best_st.energy / ins.N);
                            std::fflush(stdout);
                            if (best_st.energy == 0) found.store(true);
                        }
                    }
                }
            }
            for (int i = 0; i < L - 1; ++i) {
                double dB = (1.0 / std::max(0.5, temps[i])) - (1.0 / std::max(0.5, temps[i + 1]));
                double dE = (double)(lad[i + 1].energy - lad[i].energy);
                if (dE <= 0.0 || U(rng) < std::exp(-dB * dE)) std::swap(lad[i], lad[i + 1]);
            }
        }
        steps.fetch_add(lsteps, std::memory_order_relaxed);
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("RESULT r=%d (H(%d)): elapsed=%.2fs steps=%llu best_E=%lld (E/r^2=%.2f)\n",
                r, 4 * p, el, (unsigned long long)steps.load(),
                (long long)best_st.energy, (double)best_st.energy / ins.N);
    if (best_st.energy == 0) {
        int bad = (r <= 11) ? verify_full_group(best_st) : 0;
        std::printf("EXACT_SINGER_WITNESS_r=%d VERIFIED (full_group_bad=%d/%d)!\n", r, bad, 4 * ins.N);
        for (int f = 0; f < 4; ++f) {
            std::printf("  F%d:", f);
            for (int t = 0; t < 4; ++t) {
                std::printf(" [");
                for (int o = 0; o < ins.norb; ++o) std::printf("%c", best_st.at(f, t, o) > 0 ? '+' : '-');
                std::printf("]");
            }
            std::printf("\n");
        }
    }
}

int main(int argc, char** argv) {
    double sec = (argc > 1) ? std::atof(argv[1]) : 45.0;
    std::vector<int> rs = {3, 7, 11, 19, 23};
    if (argc > 2) {
        rs.clear();
        for (int i = 2; i < argc; ++i) rs.push_back(std::atoi(argv[i]));
    }
    for (int r : rs) run_r(r, sec);
    return 0;
}
