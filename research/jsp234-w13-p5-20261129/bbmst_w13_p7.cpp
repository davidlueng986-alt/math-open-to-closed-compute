#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

// ============================================================================
// Fast branchless complex number (avoids std::complex Smith-algorithm div)
// ============================================================================
struct C {
    double r, i;
    inline C() : r(0.0), i(0.0) {}
    inline C(double r_, double i_ = 0.0) : r(r_), i(i_) {}
    inline C operator+(const C& o) const { return {r + o.r, i + o.i}; }
    inline C operator-(const C& o) const { return {r - o.r, i - o.i}; }
    inline C operator*(const C& o) const { return {r * o.r - i * o.i, r * o.i + i * o.r}; }
    inline C operator*(double s) const { return {r * s, i * s}; }
    inline C& operator+=(const C& o) { r += o.r; i += o.i; return *this; }
    inline C& operator*=(const C& o) {
        double nr = r * o.r - i * o.i;
        i = r * o.i + i * o.r;
        r = nr;
        return *this;
    }
    inline C operator/(const C& o) const {
        double inv = 1.0 / (o.r * o.r + o.i * o.i);
        return {(r * o.r + i * o.i) * inv, (i * o.r - r * o.i) * inv};
    }
};
static inline C operator*(double s, const C& o) { return {s * o.r, s * o.i}; }
static inline C operator+(double s, const C& o) { return {s + o.r, o.i}; }
static inline C operator-(double s, const C& o) { return {s - o.r, -o.i}; }

// ============================================================================
// Piecewise-constant exact rational distortion schedule for P0 = 7:
//   delta(q) = 0     for q < 7
//   delta(q) = 1/5   for 7 <= q <= 31
//   delta(q) = 1/4   for 31 < q <= 1500
//   delta(q) = 1/5   for q > 1500
// ============================================================================
static inline double delta_schedule(int q) {
    if (q < 7) return 0.0;
    if (q <= 31) return 0.20;   // exact 1/5
    if (q <= 1500) return 0.25; // exact 1/4
    return 0.20;                // exact 1/5
}
static inline double beta_schedule(int q) { return 1.0 / (1.0 - delta_schedule(q)); }
static inline double inv_4d_schedule(int q) {
    double d = delta_schedule(q);
    return 1.0 / (4.0 * d * (1.0 - d));
}

// ============================================================================
// Deterministic 64-bit Miller-Rabin primality test (exact for all n < 2^64)
// ============================================================================
static inline u64 mul_mod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static inline u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m; a %= m;
    while (e > 0) { if (e & 1) r = mul_mod(r, a, m); a = mul_mod(a, a, m); e >>= 1; }
    return r;
}
static bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small_p) { if (n == p) return true; if (n % p == 0) return false; }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    static constexpr u64 bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (u64 a : bases) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) { x = mul_mod(x, x, n); if (x == n - 1) { comp = false; break; } }
        if (comp) return false;
    }
    return true;
}

static vector<int> sieve_primes(int N) {
    vector<uint8_t> is_p(N + 1, 1);
    is_p[0] = is_p[1] = 0;
    for (int i = 2; (long long)i * i <= N; ++i)
        if (is_p[i]) for (int j = i * i; j <= N; j += i) is_p[j] = 0;
    vector<int> ps;
    for (int i = 2; i <= N; ++i) if (is_p[i]) ps.push_back(i);
    return ps;
}

static int primitive_root(int p) {
    int phi = p - 1, t = phi;
    vector<int> facs;
    for (int d = 2; d * d <= t; ++d) {
        if (t % d == 0) { facs.push_back(d); while (t % d == 0) t /= d; }
    }
    if (t > 1) facs.push_back(t);
    for (int g = 2; g < p; ++g) {
        bool ok = true;
        for (int f : facs) if (pow_mod(g, phi / f, p) == 1) { ok = false; break; }
        if (ok) return g;
    }
    return -1;
}

// ============================================================================
// Exact shifted-prime enumeration + Cauchy-Schwarz diagonal Rankin tail
// ============================================================================
struct ExactQResult {
    int q;
    u64 Dmax;
    size_t num_smooth, num_shifted_primes;
    double exact_finite, a_tail, diag_rankin, best_sigma, total_upper;
};

static ExactQResult compute_exact_q(int q, u64 Dmax, const vector<int>& all_primes) {
    const double inv_4d = inv_4d_schedule(q);
    vector<int> small_p;
    for (int p : all_primes) { if (p >= q) break; small_p.push_back(p); }

    unordered_map<u64, double> A;
    A.reserve(1 << 21);
    size_t num_smooth = 0, num_sp = 0;
    vector<pair<int, int>> cur_facs;
    vector<u64> divs; divs.reserve(512);
    int Amax = (q == 7) ? 14 : 12;

    auto dfs = [&](auto&& self, size_t idx, u64 cur_d, double cur_beta) -> void {
        if (idx == small_p.size()) {
            if ((cur_d & 1ULL) != 0) return;
            ++num_smooth;
            double f = 0.0; u128 qa = q;
            for (int a = 1; a <= Amax; ++a) {
                u128 val = qa * (u128)cur_d + 1;
                if (val <= (u128)UINT64_MAX) {
                    if (is_prime_u64((u64)val)) { f += 1.0 / (double)qa; ++num_sp; }
                } else {
                    f += 1.0 / (double)qa;
                }
                qa *= (u128)q;
            }
            if (f == 0.0) return;
            double w = cur_beta * f / (double)cur_d;
            divs.clear(); divs.push_back(1ULL);
            for (auto [p, e] : cur_facs) {
                size_t sz = divs.size(); u64 pe = 1;
                for (int i = 0; i < e; ++i) {
                    pe *= (u64)p;
                    for (size_t j = 0; j < sz; ++j) divs.push_back(divs[j] * pe);
                }
            }
            for (u64 k : divs) A[k] += w;
            return;
        }
        int p = small_p[idx];
        self(self, idx + 1, cur_d, cur_beta);
        u64 v = cur_d; double nb = cur_beta * beta_schedule(p); int e = 0;
        while (v <= Dmax / (u64)p) {
            v *= (u64)p; ++e;
            cur_facs.push_back({p, e});
            self(self, idx + 1, v, nb);
            cur_facs.pop_back();
        }
    };
    dfs(dfs, 0, 1ULL, 1.0);

    double sum_sq = 0.0;
    for (const auto& [k, ak] : A) {
        u64 tmp = k; double psi = 1.0;
        for (int p : small_p) {
            if (tmp == 1) break;
            if (tmp % (u64)p == 0) {
                int e = 0; u64 pe_prev = 1;
                while (tmp % (u64)p == 0) { tmp /= (u64)p; if (e > 0) pe_prev *= (u64)p; ++e; }
                double dp = delta_schedule(p);
                psi *= (e == 1) ? ((double)p * (1.0 - dp) - 1.0) : ((double)pe_prev * (double)(p - 1) * (1.0 - dp));
            }
        }
        sum_sq += psi * ak * ak;
    }
    double exact_fin = sum_sq * inv_4d;

    double prod_unf = 3.0;
    for (int p : small_p) {
        if (p == 2) continue;
        prod_unf *= 1.0 + beta_schedule(p) * (3.0 * p - 1.0) / ((double)(p - 1) * (p - 1));
    }
    double sum_a_le = (1.0 - pow((double)q, -(double)Amax)) / (double)(q - 1);
    double sum_a_all = 1.0 / (double)(q - 1);
    double a_tail = (sum_a_all * sum_a_all - sum_a_le * sum_a_le) * prod_unf * inv_4d;

    double best_rt = 1e300, best_s = 0.0;
    for (int si = 1; si <= 49; ++si) {
        double s = si * 0.01, u2 = pow(2.0, s);
        double prod = (u2 * u2) / (2.0 - u2 * u2) * (1.0 + 2.0 * u2 / (2.0 - u2));
        for (int p : small_p) {
            if (p == 2) continue;
            double beta = beta_schedule(p), u = pow((double)p, s);
            prod *= 1.0 + beta / ((double)p - u * u) * (u * u + 2.0 * (double)p * u / ((double)p - u));
        }
        double val = pow((double)Dmax, -2.0 * s) * prod / ((double)(q - 1) * (q - 1)) * inv_4d;
        if (val < best_rt) { best_rt = val; best_s = s; }
    }
    double total_ub = pow(sqrt(exact_fin) + sqrt(best_rt), 2.0) + a_tail;
    return {q, Dmax, num_smooth, num_sp, exact_fin, a_tail, best_rt, best_s, total_ub};
}

static inline C euler_local_odd(int p, double beta, C u, C v) {
    double pd = (double)p;
    C uv = u * v;
    return 1.0 + beta * ((uv + (pd * u) / (pd - u) + (pd * v) / (pd - v)) / (pd - uv));
}
static inline C euler_local_2(C u, C v) {
    C uv = u * v;
    return (uv / (2.0 - uv)) * (1.0 + u / (2.0 - u) + v / (2.0 - v));
}

struct PrimeCharTable {
    int r = 0, g = 0;
    vector<int> dlog;
    vector<vector<C>> val;
    void init(int prime_r) {
        r = prime_r; g = primitive_root(r);
        dlog.assign(r, -1);
        int cur = 1;
        for (int e = 0; e < r - 1; ++e) { dlog[cur] = e; cur = (cur * g) % r; }
        val.assign(r - 1, vector<C>(r, C(0.0, 0.0)));
        const double PI = acos(-1.0);
        for (int k = 0; k < r - 1; ++k)
            for (int x = 1; x < r; ++x) {
                double ang = 2.0 * PI * (double)(k * dlog[x]) / (double)(r - 1);
                val[k][x] = C(cos(ang), sin(ang));
            }
    }
};

struct PureFilterEngine {
    vector<int> S0;
    vector<PrimeCharTable> tabs;
    int n_chars = 0;
    vector<vector<int>> k_tuples;
    vector<C> P;

    void init(const vector<int>& S0_in) {
        S0 = S0_in; tabs.resize(S0.size()); n_chars = 1;
        for (size_t i = 0; i < S0.size(); ++i) { tabs[i].init(S0[i]); n_chars *= (S0[i] - 1); }
        k_tuples.assign(n_chars, vector<int>(S0.size(), 0));
        for (int idx = 0; idx < n_chars; ++idx) {
            int tmp = idx;
            for (int j = (int)S0.size() - 1; j >= 0; --j) {
                int m = S0[j] - 1; k_tuples[idx][j] = tmp % m; tmp /= m;
            }
        }
        P.assign((size_t)n_chars * n_chars, C(1.0, 0.0));
        update_prime(2);
    }

    C char_val_at(int cidx, int p, int excl_j = -1) const {
        C res(1.0, 0.0);
        for (size_t j = 0; j < S0.size(); ++j) {
            if ((int)j == excl_j) continue;
            int k = k_tuples[cidx][j];
            if (k != 0) res *= tabs[j].val[k][p % S0[j]];
        }
        return res;
    }

    void update_prime(int p) {
        double beta = beta_schedule(p);
        int s_pos = -1;
        for (size_t j = 0; j < S0.size(); ++j) if (S0[j] == p) { s_pos = (int)j; break; }
        vector<C> cv(n_chars);
        for (int i = 0; i < n_chars; ++i) cv[i] = char_val_at(i, p, s_pos);

        if (p == 2) {
            for (int i = 0; i < n_chars; ++i)
                for (int j = i; j < n_chars; ++j) {
                    C f = euler_local_2(cv[i], cv[j]);
                    P[(size_t)i * n_chars + j] *= f;
                    if (j != i) P[(size_t)j * n_chars + i] = P[(size_t)i * n_chars + j];
                }
        } else if (s_pos >= 0) {
            double rm = (double)(p - 2) / (double)(p - 1);
            for (int i = 0; i < n_chars; ++i) {
                bool it = (k_tuples[i][s_pos] == 0); C u = cv[i];
                for (int j = i; j < n_chars; ++j) {
                    bool jt = (k_tuples[j][s_pos] == 0); C v = cv[j]; C fac;
                    if (!it && !jt) fac = C(1.0, 0.0);
                    else if (!it && jt) fac = rm + beta * (v / ((double)p - v));
                    else if (it && !jt) fac = rm + beta * (u / ((double)p - u));
                    else {
                        C uv = u * v;
                        C s11 = (uv / ((double)p - uv)) * (1.0 + u / ((double)p - u) + v / ((double)p - v));
                        fac = rm * rm + beta * (rm * (u / ((double)p - u) + v / ((double)p - v)) + s11);
                    }
                    P[(size_t)i * n_chars + j] *= fac;
                    if (j != i) P[(size_t)j * n_chars + i] = P[(size_t)i * n_chars + j];
                }
            }
        } else {
            double pd = (double)p;
            vector<C> pu(n_chars);
            for (int i = 0; i < n_chars; ++i) pu[i] = (pd * cv[i]) / (pd - cv[i]);
            for (int i = 0; i < n_chars; ++i)
                for (int j = i; j < n_chars; ++j) {
                    C uv = cv[i] * cv[j];
                    C f = 1.0 + beta * ((uv + pu[i] + pu[j]) / (pd - uv));
                    P[(size_t)i * n_chars + j] *= f;
                    if (j != i) P[(size_t)j * n_chars + i] = P[(size_t)i * n_chars + j];
                }
        }
    }

    double eval_Eq2(int q) const {
        vector<C> coeff(n_chars);
        for (int c = 0; c < n_chars; ++c) {
            double scale = 1.0; C chi_neg1(1.0, 0.0), chi_q(1.0, 0.0);
            for (size_t j = 0; j < S0.size(); ++j) {
                int r = S0[j], k = k_tuples[c][j];
                if (k != 0) {
                    scale *= -1.0 / (double)(r - 1);
                    chi_neg1 *= tabs[j].val[k][r - 1];
                    chi_q *= tabs[j].val[k][q % r];
                }
            }
            coeff[c] = scale * chi_neg1 * (chi_q / ((double)q - chi_q));
        }
        C tot(0.0, 0.0);
        for (int i = 0; i < n_chars; ++i) {
            const C* row = &P[(size_t)i * n_chars];
            C s(0.0, 0.0);
            for (int j = 0; j < n_chars; ++j) s += coeff[j] * row[j];
            tot += coeff[i] * s;
        }
        assert(fabs(tot.i) < 1e-6 * max(1.0, fabs(tot.r)));
        return tot.r;
    }
};

struct SelbergHybridEngine {
    vector<int> S0, S1;
    vector<PrimeCharTable> tabs0, tabs1;
    int n0 = 0;
    vector<vector<int>> k0_tuples;
    struct Slot1 { int c0, s1_idx, k1; };
    struct Slot2 { int c0, s1_a, k_a, s1_b, k_b; };
    vector<Slot1> slots1;
    vector<Slot2> slots2;
    vector<C> P1; // [N1 * N1]
    vector<C> P2; // [N2 * n0]
    vector<double> lam;

    void init(const vector<int>& S0_in, const vector<int>& S1_in) {
        S0 = S0_in; S1 = S1_in;
        tabs0.resize(S0.size()); n0 = 1;
        for (size_t i = 0; i < S0.size(); ++i) { tabs0[i].init(S0[i]); n0 *= (S0[i] - 1); }
        k0_tuples.assign(n0, vector<int>(S0.size(), 0));
        for (int idx = 0; idx < n0; ++idx) {
            int tmp = idx;
            for (int j = (int)S0.size() - 1; j >= 0; --j) {
                int m = S0[j] - 1; k0_tuples[idx][j] = tmp % m; tmp /= m;
            }
        }
        tabs1.resize(S1.size());
        for (size_t i = 0; i < S1.size(); ++i) tabs1[i].init(S1[i]);

        vector<double> a_vec(S1.size()), d_vec(S1.size());
        double S_sum = 0.0;
        for (size_t i = 0; i < S1.size(); ++i) {
            int r = S1[i]; double beta = beta_schedule(r);
            double L_r = 1.0 + beta * (3.0 * r - 1.0) / ((double)(r - 1) * (r - 1));
            double p1 = (1.0 / (double)(r - 1)) * (1.0 + beta / (double)(r - 1)) / L_r;
            double p12 = (1.0 / ((double)(r - 1) * (r - 1))) / L_r;
            a_vec[i] = 2.0 * p1;
            d_vec[i] = 2.0 * p1 + 2.0 * p12 - 4.0 * p1 * p1;
            S_sum += (a_vec[i] * a_vec[i]) / d_vec[i];
        }
        lam.resize(S1.size());
        for (size_t i = 0; i < S1.size(); ++i) lam[i] = -(a_vec[i] / d_vec[i]) / (1.0 + S_sum);

        slots1.clear();
        for (int c0 = 0; c0 < n0; ++c0) slots1.push_back({c0, -1, 0});
        for (int i = 0; i < (int)S1.size(); ++i)
            for (int k = 0; k < S1[i] - 1; ++k)
                for (int c0 = 0; c0 < n0; ++c0) slots1.push_back({c0, i, k});

        slots2.clear();
        for (int i = 0; i < (int)S1.size(); ++i)
            for (int j = i + 1; j < (int)S1.size(); ++j)
                for (int ki = 0; ki < S1[i] - 1; ++ki)
                    for (int kj = 0; kj < S1[j] - 1; ++kj)
                        for (int c0 = 0; c0 < n0; ++c0) slots2.push_back({c0, i, ki, j, kj});

        P1.assign(slots1.size() * slots1.size(), C(1.0, 0.0));
        P2.assign(slots2.size() * (size_t)n0, C(1.0, 0.0));
        update_prime(2);
    }

    C s0_val_excluding(int c0, int p, int excl_j) const {
        C res(1.0, 0.0);
        for (size_t j = 0; j < S0.size(); ++j) {
            if ((int)j == excl_j) continue;
            int k = k0_tuples[c0][j];
            if (k != 0) res *= tabs0[j].val[k][p % S0[j]];
        }
        return res;
    }
    C slot1_val_at(const Slot1& sl, int p, int excl_s0, int excl_s1) const {
        C res = s0_val_excluding(sl.c0, p, excl_s0);
        if (sl.s1_idx >= 0 && sl.s1_idx != excl_s1) res *= tabs1[sl.s1_idx].val[sl.k1][p % S1[sl.s1_idx]];
        return res;
    }
    C slot2_val_at(const Slot2& sl, int p, int excl_s0, int excl_s1) const {
        C res = s0_val_excluding(sl.c0, p, excl_s0);
        if (sl.s1_a != excl_s1) res *= tabs1[sl.s1_a].val[sl.k_a][p % S1[sl.s1_a]];
        if (sl.s1_b != excl_s1) res *= tabs1[sl.s1_b].val[sl.k_b][p % S1[sl.s1_b]];
        return res;
    }

    static inline C local_factor_at_s0(int r, double beta, bool it, bool jt, C u, C v) {
        double rm = (double)(r - 2) / (double)(r - 1);
        if (!it && !jt) return C(1.0, 0.0);
        if (!it && jt) return rm + beta * (v / ((double)r - v));
        if (it && !jt) return rm + beta * (u / ((double)r - u));
        C uv = u * v;
        C s11 = (uv / ((double)r - uv)) * (1.0 + u / ((double)r - u) + v / ((double)r - v));
        return rm * rm + beta * (rm * (u / ((double)r - u) + v / ((double)r - v)) + s11);
    }
    static inline C local_factor_at_s1(int r, double beta, bool ia, bool ja, C u, C v) {
        if (ia && ja) return C(1.0, 0.0);
        if (ia && !ja) return 1.0 + beta * (v / ((double)r - v));
        if (!ia && ja) return 1.0 + beta * (u / ((double)r - u));
        return euler_local_odd(r, beta, u, v);
    }

    void update_prime(int p) {
        double beta = beta_schedule(p);
        int s0_pos = -1, s1_pos = -1;
        for (size_t j = 0; j < S0.size(); ++j) if (S0[j] == p) { s0_pos = (int)j; break; }
        for (size_t j = 0; j < S1.size(); ++j) if (S1[j] == p) { s1_pos = (int)j; break; }

        size_t N1 = slots1.size(), N2 = slots2.size();
        vector<C> v1(N1), v2(N2), v0(n0);
        for (size_t i = 0; i < N1; ++i) v1[i] = slot1_val_at(slots1[i], p, s0_pos, s1_pos);
        for (size_t i = 0; i < N2; ++i) v2[i] = slot2_val_at(slots2[i], p, s0_pos, s1_pos);
        for (int i = 0; i < n0; ++i) v0[i] = s0_val_excluding(i, p, s0_pos);

        if (p == 2) {
            #pragma omp parallel for schedule(dynamic, 32)
            for (size_t i = 0; i < N1; ++i)
                for (size_t j = i; j < N1; ++j) {
                    C f = euler_local_2(v1[i], v1[j]);
                    P1[i * N1 + j] *= f;
                    if (j != i) P1[j * N1 + i] = P1[i * N1 + j];
                }
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < N2; ++i) {
                C* row = &P2[i * (size_t)n0];
                for (int j = 0; j < n0; ++j) row[j] *= euler_local_2(v2[i], v0[j]);
            }
        } else if (s0_pos >= 0) {
            #pragma omp parallel for schedule(dynamic, 32)
            for (size_t i = 0; i < N1; ++i) {
                bool it = (k0_tuples[slots1[i].c0][s0_pos] == 0);
                for (size_t j = i; j < N1; ++j) {
                    bool jt = (k0_tuples[slots1[j].c0][s0_pos] == 0);
                    C f = local_factor_at_s0(p, beta, it, jt, v1[i], v1[j]);
                    P1[i * N1 + j] *= f;
                    if (j != i) P1[j * N1 + i] = P1[i * N1 + j];
                }
            }
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < N2; ++i) {
                bool it = (k0_tuples[slots2[i].c0][s0_pos] == 0);
                C* row = &P2[i * (size_t)n0];
                for (int j = 0; j < n0; ++j)
                    row[j] *= local_factor_at_s0(p, beta, it, (k0_tuples[j][s0_pos] == 0), v2[i], v0[j]);
            }
        } else if (s1_pos >= 0) {
            #pragma omp parallel for schedule(dynamic, 32)
            for (size_t i = 0; i < N1; ++i) {
                bool ia = (slots1[i].s1_idx == s1_pos);
                for (size_t j = i; j < N1; ++j) {
                    bool ja = (slots1[j].s1_idx == s1_pos);
                    C f = local_factor_at_s1(p, beta, ia, ja, v1[i], v1[j]);
                    P1[i * N1 + j] *= f;
                    if (j != i) P1[j * N1 + i] = P1[i * N1 + j];
                }
            }
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < N2; ++i) {
                bool ia = (slots2[i].s1_a == s1_pos || slots2[i].s1_b == s1_pos);
                C* row = &P2[i * (size_t)n0];
                for (int j = 0; j < n0; ++j)
                    row[j] *= local_factor_at_s1(p, beta, ia, false, v2[i], v0[j]);
            }
        } else {
            double pd = (double)p;
            vector<C> pu1(N1), pu2(N2), pu0(n0);
            for (size_t i = 0; i < N1; ++i) pu1[i] = (pd * v1[i]) / (pd - v1[i]);
            for (size_t i = 0; i < N2; ++i) pu2[i] = (pd * v2[i]) / (pd - v2[i]);
            for (int i = 0; i < n0; ++i) pu0[i] = (pd * v0[i]) / (pd - v0[i]);

            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < N1; ++i) {
                C ui = v1[i], pui = pu1[i];
                C* __restrict__ row = &P1[i * N1];
                for (size_t j = 0; j < N1; ++j) {
                    C uv = ui * v1[j];
                    C num = uv + pui + pu1[j];
                    double dr = pd - uv.r, di = -uv.i;
                    double inv = beta / (dr * dr + di * di);
                    double fr = 1.0 + (num.r * dr + num.i * di) * inv;
                    double fi = (num.i * dr - num.r * di) * inv;
                    double rr = row[j].r, ri = row[j].i;
                    row[j].r = rr * fr - ri * fi;
                    row[j].i = rr * fi + ri * fr;
                }
            }
            #pragma omp parallel for schedule(static)
            for (size_t i = 0; i < N2; ++i) {
                C ui = v2[i], pui = pu2[i];
                C* row = &P2[i * (size_t)n0];
                for (int j = 0; j < n0; ++j) {
                    C uv = ui * v0[j];
                    C num = uv + pui + pu0[j];
                    double dr = pd - uv.r, di = -uv.i;
                    double inv = beta / (dr * dr + di * di);
                    C f(1.0 + (num.r * dr + num.i * di) * inv, (num.i * dr - num.r * di) * inv);
                    row[j] *= f;
                }
            }
        }
    }

    double eval_Eq2(int q) const {
        size_t N1 = slots1.size(), N2 = slots2.size();
        vector<double> s0_scale(n0, 1.0);
        vector<C> s0_neg1(n0, C(1.0, 0.0)), s0_q(n0, C(1.0, 0.0));
        for (int c = 0; c < n0; ++c) {
            for (size_t j = 0; j < S0.size(); ++j) {
                int r = S0[j], k = k0_tuples[c][j];
                if (k != 0) {
                    s0_scale[c] *= -1.0 / (double)(r - 1);
                    s0_neg1[c] *= tabs0[j].val[k][r - 1];
                    s0_q[c] *= tabs0[j].val[k][q % r];
                }
            }
        }
        vector<C> w0(n0);
        for (int c = 0; c < n0; ++c) w0[c] = s0_scale[c] * s0_neg1[c] * (s0_q[c] / ((double)q - s0_q[c]));

        vector<C> w_lin(N1, C(0.0, 0.0)), w_cross(N1, C(0.0, 0.0));
        for (size_t i = (size_t)n0; i < N1; ++i) {
            const auto& sl = slots1[i];
            int r = S1[sl.s1_idx];
            if (r >= q) continue;
            double lr = lam[sl.s1_idx];
            C neg1 = s0_neg1[sl.c0] * tabs1[sl.s1_idx].val[sl.k1][r - 1];
            C qv = s0_q[sl.c0] * tabs1[sl.s1_idx].val[sl.k1][q % r];
            C base = (s0_scale[sl.c0] / (double)(r - 1)) * neg1 * (qv / ((double)q - qv));
            w_lin[i] = (2.0 * lr + lr * lr) * base;
            w_cross[i] = lr * base;
        }

        double tot_re = 0.0, tot_im = 0.0;
        for (int i = 0; i < n0; ++i) {
            const C* row = &P1[(size_t)i * N1];
            C s(0.0, 0.0);
            for (int j = 0; j < n0; ++j) s += w0[j] * row[j];
            C t = w0[i] * s;
            tot_re += t.r; tot_im += t.i;
        }
        #pragma omp parallel for reduction(+:tot_re,tot_im) schedule(static)
        for (size_t i = (size_t)n0; i < N1; ++i) {
            if (w_cross[i].r == 0.0 && w_cross[i].i == 0.0) continue;
            const C* row = &P1[i * N1];
            C s0(0.0, 0.0), sc(0.0, 0.0);
            for (int j = 0; j < n0; ++j) s0 += w0[j] * row[j];
            for (size_t j = (size_t)n0; j < N1; ++j) sc += w_cross[j] * row[j];
            C t = 2.0 * (w_lin[i] * s0) + 2.0 * (w_cross[i] * sc);
            tot_re += t.r; tot_im += t.i;
        }
        #pragma omp parallel for reduction(+:tot_re,tot_im) schedule(static)
        for (size_t i = 0; i < N2; ++i) {
            const auto& sl = slots2[i];
            int ra = S1[sl.s1_a], rb = S1[sl.s1_b];
            if (ra >= q || rb >= q) continue;
            double la = lam[sl.s1_a], lb = lam[sl.s1_b];
            C neg1 = s0_neg1[sl.c0] * tabs1[sl.s1_a].val[sl.k_a][ra - 1] * tabs1[sl.s1_b].val[sl.k_b][rb - 1];
            C qv = s0_q[sl.c0] * tabs1[sl.s1_a].val[sl.k_a][q % ra] * tabs1[sl.s1_b].val[sl.k_b][q % rb];
            C wp = (la * lb * s0_scale[sl.c0] / ((double)(ra - 1) * (rb - 1))) * neg1 * (qv / ((double)q - qv));
            const C* row = &P2[i * (size_t)n0];
            C s(0.0, 0.0);
            for (int j = 0; j < n0; ++j) s += w0[j] * row[j];
            C t = 4.0 * (wp * s);
            tot_re += t.r; tot_im += t.i;
        }
        assert(fabs(tot_im) < 1e-6 * max(1.0, fabs(tot_re)));
        return tot_re;
    }
};

int main() {
    const int Q_EXACT_MAX = 31;
    const int Q1 = 1500;
    const int Q2 = 10000;
    const int Q_END = 2000000;

    auto primes = sieve_primes(Q_END);

    cout << "======================================================================\n";
    cout << "WAVE 13 RIGOROUS BBMST AUDIT: P0 = 7 (Proving min P^+(m) <= 5)\n";
    cout << "Schedule: delta=0 (q<7), 1/5 (7<=q<=31), 1/4 (31<q<=1500), 1/5 (q>1500)\n";
    cout << "======================================================================\n" << flush;

    vector<pair<int, u64>> exact_specs = {
        {7,  100000000000000ULL}, // 1e14
        {11, 1000000000000ULL},   // 1e12
        {13, 100000000000ULL},    // 1e11
        {17, 10000000000ULL},     // 1e10
        {19, 5000000000ULL},      // 5e9
        {23, 2000000000ULL},      // 2e9
        {29, 500000000ULL},       // 5e8
        {31, 300000000ULL},       // 3e8
    };
    double sum_exact = 0.0;
    cout << "\n[Region 1: Exact Shifted-Prime Enumeration + CS Diagonal Rankin Tail]\n";
    for (auto [q, Dmax] : exact_specs) {
        auto res = compute_exact_q(q, Dmax, primes);
        sum_exact += res.total_upper;
        cout << "  q=" << setw(2) << q
             << " Dmax=" << setw(15) << Dmax
             << " nd=" << setw(7) << res.num_smooth
             << " exact=" << fixed << setprecision(6) << res.exact_finite
             << " rt=" << scientific << setprecision(2) << res.diag_rankin
             << " (s=" << fixed << setprecision(2) << res.best_sigma << ")"
             << " => UB=" << fixed << setprecision(6) << res.total_upper << "\n" << flush;
    }
    cout << "  SUBTOTAL Region 1 (q in {7..31}) = " << fixed << setprecision(6) << sum_exact << "\n" << flush;

    // Tier 1: 31 < q <= Q1 (1500)
    double sum_t1 = 0.0;
    {
        SelbergHybridEngine eng1;
        eng1.init({3, 5, 7}, {11, 13, 17, 19, 23, 29, 31});
        for (int q : primes) {
            if (q == 2) continue;
            if (q > Q1) break;
            if (q > Q_EXACT_MAX) sum_t1 += eng1.eval_Eq2(q) * inv_4d_schedule(q);
            if (q < Q1) eng1.update_prime(q);
        }
    }
    cout << "\n[Region 2: Exact S0={3,5,7} + Degree-2 Selberg Sieve Tiers]\n";
    cout << "  Tier 1 (31 < q <= " << Q1 << ", S0={3,5,7}+Selb(11..31))  = " << sum_t1 << "\n" << flush;

    // Tier 2: Q1 < q <= Q2 (10000)
    double sum_t2 = 0.0;
    {
        SelbergHybridEngine eng2;
        eng2.init({3, 5, 7}, {11, 13, 17, 19});
        for (int q : primes) {
            if (q == 2) continue;
            if (q > Q2) break;
            if (q > Q1) sum_t2 += eng2.eval_Eq2(q) * inv_4d_schedule(q);
            if (q < Q2) eng2.update_prime(q);
        }
    }
    cout << "  Tier 2 (" << Q1 << " < q <= " << Q2 << ", S0={3,5,7}+Selb(11..19)) = " << sum_t2 << "\n" << flush;

    // Tier 3: Q2 < q <= Q_END (2000000) + P_unf
    double sum_t3 = 0.0;
    double P_unf = 3.0;
    {
        PureFilterEngine eng3;
        eng3.init({3, 5, 7});
        for (int q : primes) {
            if (q == 2) continue;
            if (q > Q2 && q <= Q_END) sum_t3 += eng3.eval_Eq2(q) * inv_4d_schedule(q);
            if (q < Q_END) eng3.update_prime(q);
            P_unf *= 1.0 + beta_schedule(q) * (3.0 * q - 1.0) / ((double)(q - 1) * (q - 1));
        }
    }
    cout << "  Tier 3 (" << Q2 << " < q <= " << Q_END << ", Pure S0={3,5,7})    = " << sum_t3 << "\n" << flush;

    // Infinite tails for q > Q_END (delta = 1/5, beta = 5/4, inv_4d = 25/16)
    double d_tail = 0.20;
    double inv_1md_t = 1.0 / (1.0 - d_tail);
    double inv_4d_t = 1.0 / (4.0 * d_tail * (1.0 - d_tail));
    double Qe = (double)Q_END;
    double c0 = (3.0 * Qe - 1.0) * Qe / ((Qe - 1.0) * (Qe - 1.0));
    double wheel = 5760.0 / 30030.0;
    double alpha = (c0 * inv_1md_t) * wheel;
    double Q0 = Qe - 30030.0;
    double tail_elem = P_unf * wheel * pow(Qe / (Qe - 1.0), 2.0) / (Q0 * (1.0 - alpha)) * inv_4d_t;

    double C_rs = c0 * inv_1md_t;
    double u0 = log(Q0);
    double rs_pref = exp(C_rs / (log(Qe) * log(Qe))) / pow(log(Qe), C_rs);
    double int_rs_upper = pow(u0, C_rs) * exp(-u0) / (1.0 - C_rs / u0);
    double tail_rs = P_unf * rs_pref * wheel * pow(Qe / (Qe - 1.0), 2.0) * int_rs_upper * inv_4d_t;

    double finite_sum = sum_exact + sum_t1 + sum_t2 + sum_t3;
    double tot_elem = finite_sum + tail_elem;
    double tot_rs = finite_sum + tail_rs;

    cout << "\n[Region 3: Infinite Tails (q > " << Q_END << ")]\n";
    cout << "  P_unf(Q_END) = " << scientific << setprecision(6) << P_unf << fixed << "\n";
    cout << "  alpha (30030-wheel) = " << alpha << " < 1\n";
    cout << "  tail_elem (100% elementary 30030-wheel) = " << tail_elem << "\n";
    cout << "  tail_rs   (Rosser-Schoenfeld Thm 5)     = " << tail_rs << "\n";
    cout << "\n======================================================================\n";
    cout << "  FINITE SUM = " << finite_sum << "\n";
    cout << "  TOT_ELEM   = " << tot_elem << (tot_elem < 1.0 ? "  < 1  [PROVED!]" : "  >= 1 [GAP]") << "\n";
    cout << "  TOT_RS     = " << tot_rs   << (tot_rs   < 1.0 ? "  < 1  [PROVED!]" : "  >= 1 [GAP]") << "\n";
    cout << "======================================================================\n";
    return 0;
}
