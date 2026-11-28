#include <numeric>
#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <unordered_map>
#include <vector>

using namespace std;

// Deterministic 64-bit Miller-Rabin (Sinclair 2011 bases, exact for all n < 2^64)
static uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}
static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (uint64_t p : small) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (uint64_t a : bases) {
        if (a % n == 0) continue;
        uint64_t x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

static vector<int> primes_up_to(int N) {
    vector<bool> s(N + 1, true);
    s[0] = s[1] = false;
    for (int i = 2; (int64_t)i * i <= N; ++i)
        if (s[i])
            for (int j = i * i; j <= N; j += i) s[j] = false;
    vector<int> ps;
    for (int i = 2; i <= N; ++i)
        if (s[i]) ps.push_back(i);
    return ps;
}

static int primitive_root(int r) {
    for (int g = 2; g < r; ++g) {
        int v = 1;
        bool ok = true;
        for (int k = 1; k < r - 1; ++k) {
            v = (v * g) % r;
            if (v == 1) { ok = false; break; }
        }
        if (ok) return g;
    }
    return -1;
}

struct ExactPrimeResult {
    int q;
    uint64_t M;
    size_t n_smooth;
    size_t n_shifted_primes;
    double A_q;
    double B_q;
    double best_sigma;
    double Eq2_upper;
};

static double rankin_tail(int q, uint64_t M, int P0, double d_const, const vector<int>& ps, double& best_sig) {
    double inv_1md = 1.0 / (1.0 - d_const);
    double best = 1e99;
    best_sig = 0.0;
    for (int k = 1; k <= 48; ++k) {
        double sigma = k / 100.0;
        double fq = 1.0 / pow(pow((double)q, 1.0 - sigma) - 1.0, 2.0);
        double z2 = pow(2.0, sigma - 1.0);
        double w2 = pow(2.0, 2.0 * sigma - 1.0);
        double f2 = w2 * (1.0 + z2) / ((1.0 - w2) * (1.0 - z2));
        double prod = fq * f2 * pow((double)M, -2.0 * sigma);
        for (int p : ps) {
            if (p == 2) continue;
            if (p >= q) break;
            double zp = pow((double)p, sigma - 1.0);
            double wp = pow((double)p, 2.0 * sigma - 1.0);
            double sp = (1.0 + zp) / ((1.0 - wp) * (1.0 - zp));
            if (p >= P0)
                prod *= 1.0 + inv_1md * (sp - 1.0);
            else
                prod *= sp;
        }
        if (prod < best) { best = prod; best_sig = sigma; }
    }
    return best;
}

static ExactPrimeResult compute_exact_prime(int q, uint64_t M, int P0, double d_const,
                                            const vector<int>& ps, bool verify_brute = false) {
    vector<int> small_p;
    for (int p : ps) {
        if (p <= q) small_p.push_back(p);
        else break;
    }
    vector<uint64_t> ms;
    ms.push_back((uint64_t)2 * q);
    for (int p : small_p) {
        size_t sz = ms.size();
        for (size_t i = 0; i < sz; ++i) {
            uint64_t v = ms[i];
            while (v <= M / p) {
                v *= p;
                ms.push_back(v);
            }
        }
    }
    size_t n_smooth = ms.size();

    vector<uint64_t> sp_ms;
    sp_ms.reserve(n_smooth / 5);
    for (uint64_t m : ms) {
        if (is_prime_u64(m + 1)) sp_ms.push_back(m);
    }

    double inv_1md = 1.0 / (1.0 - d_const);
    unordered_map<uint64_t, double> S_g;
    S_g.reserve(sp_ms.size() * 8);

    struct PF { int p; int e; };
    vector<PF> pfs;
    pfs.reserve(16);

    for (uint64_t m : sp_ms) {
        uint64_t d = m;
        while (d % q == 0) d /= q;
        pfs.clear();
        uint64_t tmp = d;
        double u_d = 1.0;
        for (int p : small_p) {
            if (p >= q) break;
            if (tmp % p == 0) {
                int e = 0;
                while (tmp % p == 0) { tmp /= p; ++e; }
                pfs.push_back({p, e});
                if (p >= P0) u_d *= inv_1md;
            }
        }
        double val = u_d / (double)m;
        vector<uint64_t> divs = {1};
        for (auto& pf : pfs) {
            size_t cur = divs.size();
            uint64_t pk = 1;
            for (int e = 1; e <= pf.e; ++e) {
                pk *= pf.p;
                for (size_t i = 0; i < cur; ++i) divs.push_back(divs[i] * pk);
            }
        }
        for (uint64_t g : divs) S_g[g] += val;
    }

    double A_q = 0.0;
    for (auto& kv : S_g) {
        uint64_t g = kv.first;
        double sg = kv.second;
        double psi = 1.0;
        uint64_t tmp = g;
        for (int p : small_p) {
            if (p >= q) break;
            if (tmp % p == 0) {
                int e = 0;
                uint64_t pe = 1;
                while (tmp % p == 0) { tmp /= p; ++e; pe *= p; }
                double dp = (p >= P0) ? d_const : 0.0;
                if (e == 1)
                    psi *= (1.0 - dp) * p - 1.0;
                else
                    psi *= (1.0 - dp) * (double)(pe - pe / p);
            }
        }
        A_q += psi * sg * sg;
    }

    if (verify_brute && sp_ms.size() <= 1500) {
        double brute = 0.0;
        for (size_t i = 0; i < sp_ms.size(); ++i) {
            uint64_t m1 = sp_ms[i], qa1 = 1, d1 = m1;
            while (d1 % q == 0) { qa1 *= q; d1 /= q; }
            for (size_t j = 0; j < sp_ms.size(); ++j) {
                uint64_t m2 = sp_ms[j], qa2 = 1, d2 = m2;
                while (d2 % q == 0) { qa2 *= q; d2 /= q; }
                uint64_t g = std::gcd(d1, d2);
                uint64_t lcm_d = (d1 / g) * d2;
                double dist = 1.0;
                for (int p : small_p) {
                    if (p >= P0 && p < q && lcm_d % p == 0) dist *= inv_1md;
                }
                brute += dist / ((double)qa1 * (double)qa2 * (double)lcm_d);
            }
        }
        assert(fabs(A_q - brute) < 1e-11);
    }

    double best_sig = 0.0;
    double B_q = rankin_tail(q, M, P0, d_const, ps, best_sig);
    double Eq2_up = pow(sqrt(A_q) + sqrt(B_q), 2.0);
    return {q, M, n_smooth, sp_ms.size(), A_q, B_q, best_sig, Eq2_up};
}

struct CharTierEngine {
    vector<int> S;
    int nc;
    vector<complex<double>> w;
    vector<vector<int>> ks;
    vector<vector<vector<complex<double>>>> chi_r;
    vector<complex<double>> P;

    inline size_t tri(int i, int j) const {
        return (size_t)i * nc - (size_t)i * (i - 1) / 2 + (j - i);
    }

    CharTierEngine(const vector<int>& S_in) : S(S_in) {
        size_t ns = S.size();
        chi_r.resize(ns);
        vector<vector<complex<double>>> w_r(ns);
        for (size_t idx = 0; idx < ns; ++idx) {
            int r = S[idx];
            int g = primitive_root(r);
            vector<int> dlog(r, 0);
            int v = 1;
            for (int a = 0; a < r - 1; ++a) { dlog[v] = a; v = (v * g) % r; }
            chi_r[idx].resize(r - 1);
            w_r[idx].resize(r - 1);
            w_r[idx][0] = 1.0;
            chi_r[idx][0].assign(r, complex<double>((double)(r - 2) / (r - 1), 0.0));
            chi_r[idx][0][0] = 1.0;
            for (int k = 1; k < r - 1; ++k) {
                double chi_neg1 = (k % 2 == 1) ? -1.0 : 1.0;
                w_r[idx][k] = complex<double>(-chi_neg1 / (r - 1), 0.0);
                chi_r[idx][k].assign(r, complex<double>(0.0, 0.0));
                for (int m = 1; m < r; ++m) {
                    double ang = 2.0 * M_PI * k * dlog[m] / (r - 1);
                    chi_r[idx][k][m] = complex<double>(cos(ang), sin(ang));
                }
            }
            for (int m = 0; m < r; ++m) {
                complex<double> sum = 0.0;
                for (int k = 0; k < r - 1; ++k) sum += w_r[idx][k] * chi_r[idx][k][m];
                double tgt = (m == r - 1) ? 0.0 : 1.0;
                assert(abs(sum - tgt) < 1e-12);
            }
        }
        w.push_back(1.0);
        ks.push_back({});
        for (size_t idx = 0; idx < ns; ++idx) {
            int r = S[idx];
            vector<complex<double>> nw;
            vector<vector<int>> nks;
            nw.reserve(w.size() * (r - 1));
            nks.reserve(ks.size() * (r - 1));
            for (size_t i = 0; i < w.size(); ++i) {
                for (int k = 0; k < r - 1; ++k) {
                    nw.push_back(w[i] * w_r[idx][k]);
                    auto v = ks[i];
                    v.push_back(k);
                    nks.push_back(move(v));
                }
            }
            w = move(nw);
            ks = move(nks);
        }
        nc = (int)w.size();
        P.resize((size_t)nc * (nc + 1) / 2);

        vector<complex<double>> z2(nc);
        for (int i = 0; i < nc; ++i) z2[i] = chi_val(i, 2, -1);
        for (int i = 0; i < nc; ++i) {
            complex<double> zi = z2[i];
            for (int j = i; j < nc; ++j) {
                complex<double> zj = z2[j];
                complex<double> z = zi * zj;
                P[tri(i, j)] = z * (4.0 - z) / ((2.0 - z) * (2.0 - zi) * (2.0 - zj));
            }
        }
    }

    inline complex<double> chi_val(int i, int p, int skip_idx) const {
        complex<double> res = 1.0;
        for (size_t idx = 0; idx < S.size(); ++idx) {
            if ((int)idx == skip_idx) continue;
            int k = ks[i][idx];
            if (k > 0) res *= chi_r[idx][k][p % S[idx]];
        }
        return res;
    }

    double eval_Eq2(int q) const {
        int ridx = -1;
        for (size_t idx = 0; idx < S.size(); ++idx)
            if (S[idx] == q) { ridx = (int)idx; break; }
        vector<complex<double>> wf(nc, 0.0);
        for (int i = 0; i < nc; ++i) {
            if (ridx >= 0 && ks[i][ridx] != 0) continue;
            complex<double> z = chi_val(i, q, ridx);
            wf[i] = w[i] * (z / ((double)q - z));
        }
        complex<double> acc = 0.0;
        for (int i = 0; i < nc; ++i) {
            complex<double> wi = wf[i];
            if (wi == 0.0) continue;
            size_t base = tri(i, i);
            acc += wi * wi * P[base];
            complex<double> row = 0.0;
            for (int j = i + 1; j < nc; ++j) {
                row += P[base + (j - i)] * wf[j];
            }
            acc += 2.0 * wi * row;
        }
        assert(fabs(acc.imag()) < 1e-9);
        assert(acc.real() >= -1e-11);
        return acc.real();
    }

    void advance_prime(int q, double inv_1md) {
        int ridx = -1;
        for (size_t idx = 0; idx < S.size(); ++idx)
            if (S[idx] == q) { ridx = (int)idx; break; }
        double dq = (double)q;
        if (ridx >= 0) {
            vector<complex<double>> z_oth(nc);
            vector<int> kr(nc);
            for (int i = 0; i < nc; ++i) {
                z_oth[i] = chi_val(i, q, ridx);
                kr[i] = ks[i][ridx];
            }
            double c0 = (dq - 2.0) / (dq - 1.0);
            for (int i = 0; i < nc; ++i) {
                complex<double> zi = z_oth[i];
                int ki = kr[i];
                double ci = (ki == 0) ? c0 : 1.0;
                complex<double> ti = (ki == 0) ? (zi / (dq - zi)) : 0.0;
                size_t base = tri(i, i);
                for (int j = i; j < nc; ++j) {
                    complex<double> zj = z_oth[j];
                    int kj = kr[j];
                    double cj = (kj == 0) ? c0 : 1.0;
                    complex<double> val = ci * cj;
                    if (ki == 0) val += inv_1md * cj * ti;
                    if (kj == 0) val += inv_1md * ci * (zj / (dq - zj));
                    if (ki == 0 && kj == 0) {
                        complex<double> z = zi * zj;
                        complex<double> S_full = dq * (dq * dq - z) / ((dq - z) * (dq - zi) * (dq - zj));
                        val += inv_1md * (z / dq) * S_full;
                    }
                    P[base + (j - i)] *= val;
                }
            }
        } else {
            vector<complex<double>> zq(nc);
            for (int i = 0; i < nc; ++i) zq[i] = chi_val(i, q, -1);
            for (int i = 0; i < nc; ++i) {
                complex<double> zi = zq[i];
                complex<double> dqi = dq - zi;
                size_t base = tri(i, i);
                for (int j = i; j < nc; ++j) {
                    complex<double> zj = zq[j];
                    complex<double> z = zi * zj;
                    complex<double> S_full = dq * (dq * dq - z) / ((dq - z) * dqi * (dq - zj));
                    P[base + (j - i)] *= (1.0 + inv_1md * (S_full - 1.0));
                }
            }
        }
    }
};

struct AuditConfig {
    string label;
    int P0;
    double d_const;
    vector<pair<int, uint64_t>> exact_primes;
    int Q1, Q2, Q3;
    vector<int> S1, S2, S3;
};

static void run_audit(const AuditConfig& cfg, const vector<int>& ps) {
    cout << "\n======================================================================\n";
    cout << "AUDIT: " << cfg.label << " (P0 = " << cfg.P0 << ", d = " << cfg.d_const << ")\n";
    cout << "======================================================================\n";
    double inv_4d = 1.0 / (4.0 * cfg.d_const * (1.0 - cfg.d_const));
    double inv_1md_hi = 1.0 / (1.0 - cfg.d_const);

    unordered_map<int, uint64_t> exact_map;
    for (auto& kv : cfg.exact_primes) exact_map[kv.first] = kv.second;

    double sum_exact = 0.0, sum_t1 = 0.0, sum_t2 = 0.0, sum_t3 = 0.0;

    for (auto& kv : cfg.exact_primes) {
        int q = kv.first;
        uint64_t M = kv.second;
        auto res = compute_exact_prime(q, M, cfg.P0, cfg.d_const, ps, (q == cfg.P0 && M <= 10000000));
        double loss = res.Eq2_upper * inv_4d;
        sum_exact += loss;
        cout << fixed << setprecision(6)
             << "  [EXACT] q=" << setw(2) << q << " (M=" << M << ", #sp=" << res.n_shifted_primes
             << "): A_q=" << res.A_q << ", B_q=" << scientific << setprecision(3) << res.B_q
             << fixed << setprecision(6) << " (sig=" << setprecision(2) << res.best_sigma
             << setprecision(6) << ") -> Eq2_up=" << res.Eq2_upper << ", loss=" << loss << "\n";
    }

    {
        CharTierEngine eng(cfg.S1);
        for (int q : ps) {
            if (q == 2) continue;
            if (q > cfg.Q1) break;
            double inv_1md = (q < cfg.P0) ? 1.0 : inv_1md_hi;
            if (q >= cfg.P0 && exact_map.find(q) == exact_map.end()) {
                sum_t1 += eng.eval_Eq2(q) * inv_4d;
            }
            eng.advance_prime(q, inv_1md);
        }
        cout << fixed << setprecision(6)
             << "  [TIER 1] S1 (|S1|=" << cfg.S1.size() << ", nc=" << eng.nc
             << "), q <= " << cfg.Q1 << ": loss = " << sum_t1 << "\n";
    }

    {
        CharTierEngine eng(cfg.S2);
        for (int q : ps) {
            if (q == 2) continue;
            if (q > cfg.Q2) break;
            double inv_1md = (q < cfg.P0) ? 1.0 : inv_1md_hi;
            if (q > cfg.Q1 && q >= cfg.P0 && exact_map.find(q) == exact_map.end()) {
                sum_t2 += eng.eval_Eq2(q) * inv_4d;
            }
            eng.advance_prime(q, inv_1md);
        }
        cout << fixed << setprecision(6)
             << "  [TIER 2] S2 (|S2|=" << cfg.S2.size() << ", nc=" << eng.nc
             << "), " << cfg.Q1 << " < q <= " << cfg.Q2 << ": loss = " << sum_t2 << "\n";
    }

    double P_unf = 3.0;
    {
        CharTierEngine eng(cfg.S3);
        for (int q : ps) {
            if (q == 2) continue;
            if (q > cfg.Q3) break;
            double inv_1md = (q < cfg.P0) ? 1.0 : inv_1md_hi;
            if (q > cfg.Q2 && q >= cfg.P0 && exact_map.find(q) == exact_map.end()) {
                sum_t3 += eng.eval_Eq2(q) * inv_4d;
            }
            eng.advance_prime(q, inv_1md);
            if (q < cfg.P0)
                P_unf *= (double)q * (q + 1) / ((double)(q - 1) * (q - 1));
            else
                P_unf *= 1.0 + inv_1md_hi * (3.0 * q - 1.0) / ((double)(q - 1) * (q - 1));
        }
        cout << fixed << setprecision(6)
             << "  [TIER 3] S3 (|S3|=" << cfg.S3.size() << ", nc=" << eng.nc
             << "), " << cfg.Q2 << " < q <= " << cfg.Q3 << ": loss = " << sum_t3 << "\n";
    }

    double Qe = (double)cfg.Q3;
    double c0 = (3.0 * Qe - 1.0) * Qe / ((Qe - 1.0) * (Qe - 1.0));
    double wheel = 5760.0 / 30030.0;
    double alpha = (c0 / (1.0 - cfg.d_const)) * wheel;
    assert(alpha < 1.0);
    double Q0 = Qe - 30030.0;
    double tail_elem = P_unf * wheel * pow(Qe / (Qe - 1.0), 2.0) / (Q0 * (1.0 - alpha)) * inv_4d;

    double C = c0 / (1.0 - cfg.d_const);
    double rs_pref = exp(C / (log(Qe) * log(Qe))) / pow(log(Qe), C);
    double u0 = log(Q0);
    assert(C < u0);
    double int_rs_upper = pow(u0, C) * exp(-u0) / (1.0 - C / u0);
    double tail_rs = P_unf * rs_pref * wheel * pow(Qe / (Qe - 1.0), 2.0) * int_rs_upper * inv_4d;

    double finite_sum = sum_exact + sum_t1 + sum_t2 + sum_t3;
    double tot_elem = finite_sum + tail_elem;
    double tot_rs = finite_sum + tail_rs;

    cout << fixed << setprecision(6)
         << "  [TAIL]   P_unf(Q3=" << cfg.Q3 << ") = " << P_unf << ", alpha = " << alpha << "\n"
         << "           tail_elem (30030-wheel) = " << tail_elem << "\n"
         << "           tail_rs   (RS Thm 5)    = " << tail_rs << "\n"
         << "  ------------------------------------------------------------------\n"
         << "  FINITE SUM = " << finite_sum << "\n"
         << "  TOT_ELEM   = " << tot_elem << (tot_elem < 1.0 ? "  < 1  [PROVED!]" : "  >= 1 [GAP]") << "\n"
         << "  TOT_RS     = " << tot_rs   << (tot_rs   < 1.0 ? "  < 1  [PROVED!]" : "  >= 1 [GAP]") << "\n";
}

int main() {
    auto ps = primes_up_to(500000);

    run_audit({
        "P0=13 Pure 5-Prime Character Filter (min P^+(m) <= 11)",
        13, 0.25,
        {},
        500, 20000, 500000,
        {3, 5, 7, 11, 13},
        {3, 5, 7, 11},
        {3, 5, 7}
    }, ps);

    run_audit({
        "P0=11 Hybrid Exact Primality + 5-Prime Filter (min P^+(m) <= 7)",
        11, 0.25,
        {{11, 10000000000ULL}, {13, 10000000000ULL}, {17, 2000000000ULL}, {19, 500000000ULL}},
        500, 20000, 500000,
        {3, 5, 7, 11, 13},
        {3, 5, 7, 11},
        {3, 5, 7}
    }, ps);

    return 0;
}
