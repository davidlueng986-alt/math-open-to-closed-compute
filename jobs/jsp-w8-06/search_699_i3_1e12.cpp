#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <omp.h>

using namespace std;

static inline bool no_carry_base_p(uint64_t n, uint64_t j, uint64_t p) {
    while (j > 0) {
        if ((j % p) > (n % p)) return false;
        j /= p;
        n /= p;
    }
    return true;
}

static inline uint64_t strip3_exact(uint64_t x) {
    if (x % 3 == 0 && x % 9 != 0) return x / 3;
    return x;
}

// Fast 64-bit modular arithmetic for Pollard-Rho / Miller-Rabin
static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}

static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

static bool is_prime64(uint64_t n) {
    if (n < 2) return false;
    for (uint64_t p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1, s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (uint64_t a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        uint64_t x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (uint64_t r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static uint64_t pollard_rho(uint64_t n) {
    if ((n & 1) == 0) return 2;
    for (uint64_t c = 1; ; ++c) {
        uint64_t x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (mul_mod(x, x, n) + c) % n;
            y = (mul_mod(y, y, n) + c) % n;
            y = (mul_mod(y, y, n) + c) % n;
            uint64_t diff = x > y ? x - y : y - x;
            d = __gcd(diff, n);
        }
        if (d != n) return d;
    }
}

static void factor_rec(uint64_t n, vector<uint64_t>& fac) {
    if (n <= 1) return;
    if (is_prime64(n)) { fac.push_back(n); return; }
    uint64_t d = pollard_rho(n);
    factor_rec(d, fac);
    factor_rec(n / d, fac);
}

static vector<pair<uint64_t, uint64_t>> factor_prime_powers(uint64_t n) {
    vector<uint64_t> fac;
    for (uint64_t p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL}) {
        while (n % p == 0) { fac.push_back(p); n /= p; }
    }
    factor_rec(n, fac);
    sort(fac.begin(), fac.end());
    vector<pair<uint64_t, uint64_t>> out;
    for (size_t i = 0; i < fac.size(); ) {
        size_t j = i;
        uint64_t pe = 1;
        while (j < fac.size() && fac[j] == fac[i]) { pe *= fac[i]; j++; }
        out.push_back({fac[i], pe});
        i = j;
    }
    return out;
}

static uint64_t mod_inv(uint64_t a, uint64_t m) {
    int64_t t = 0, nt = 1, r = (int64_t)m, nr = (int64_t)(a % m);
    while (nr != 0) {
        int64_t q = r / nr;
        int64_t tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (t < 0) t += (int64_t)m;
    return (uint64_t)t;
}

// Exhaustive exact verification of Erdos #699 for i = 3 up to N_MAX = 10^12
// using our unconditional 2-adic theorem (Theorem 5 in Erdos699.lean):
//   Every counterexample (n, 3, j) has n = 2^a * u (u odd, a >= 1),
//   R0 = strip3_exact(u) | j, R1 = strip3_exact(n - 1) | j*(j-1),
//   R2 = strip3_exact((n - 2) / 2) | j*(j-1)*(j-2).
// For half_M <= 4096 we loop t directly; for half_M > 4096 we solve CRT on prime powers of R1 and R2!
int main() {
    const uint64_t N_MAX = 1000000000000ULL; // 10^12
    auto t0 = chrono::steady_clock::now();

    atomic<uint64_t> n_candidates(0);
    atomic<uint64_t> crt_survivors(0);
    atomic<uint64_t> counterexamples(0);

    for (int a = 1; a <= 39; ++a) {
        uint64_t pow2 = 1ULL << a;
        uint64_t max_u_bound = (a >= 2) ? (9ULL << (a - 2)) + 3 : 10;
        uint64_t max_u = min(N_MAX / pow2, max_u_bound);

        #pragma omp parallel for schedule(dynamic, 1024)
        for (uint64_t u = 1; u <= max_u; u += 2) {
            uint64_t n = pow2 * u;
            if (n < 8 || n > N_MAX) continue;
            uint64_t R0 = strip3_exact(u);
            uint64_t M = n / R0;
            uint64_t half_M = M >> 1;
            uint64_t R1 = strip3_exact(n - 1);
            if ((__uint128_t)R1 > (__uint128_t)half_M * half_M) continue;

            n_candidates++;
            uint64_t R2 = (a >= 2) ? strip3_exact((n - 2) >> 1) : strip3_exact(n - 2);

            if (half_M <= 4096) {
                for (uint64_t t = 1; t <= half_M; ++t) {
                    if (((__uint128_t)t * (M - t)) % R1 != 0) continue;
                    uint64_t j = t * R0;
                    if (j <= 3) continue;
                    __uint128_t prod = ((__uint128_t)(j % R2) * ((j - 1) % R2)) % R2;
                    prod = (prod * ((j - 2) % R2)) % R2;
                    if (prod != 0) continue;
                    crt_survivors++;
                    auto pp0 = factor_prime_powers(R0);
                    auto pp1 = factor_prime_powers(R1);
                    auto pp2 = factor_prime_powers(R2);
                    bool ok = true;
                    for (auto& kv : pp0) if (!no_carry_base_p(n, j, kv.first)) { ok = false; break; }
                    if (ok) for (auto& kv : pp1) if (!no_carry_base_p(n, j, kv.first)) { ok = false; break; }
                    if (ok) for (auto& kv : pp2) if (!no_carry_base_p(n, j, kv.first)) { ok = false; break; }
                    if (ok) {
                        counterexamples++;
                        #pragma omp critical
                        cout << "i=3 COUNTEREXAMPLE FOUND: n=" << n << " j=" << j << endl;
                    }
                }
            } else {
                // Exact CRT over prime powers of R1: t = 0 or t = M (mod pe)
                // Wait: R1 | t * (M - t) and gcd(t, M - t) | M, gcd(R1, M) = 1 => gcd(t, M-t, R1) = 1!
                // So for each prime power pe || R1: either pe | t OR pe | (M - t), i.e., t = 0 or M (mod pe)!
                auto pp1 = factor_prime_powers(R1);
                // Quick check: if any prime p | R1 has p > n/2, impossible since p | C(n,3) => p | C(n,j)
                uint64_t half_n = n >> 1;
                bool big_p = false;
                for (auto& kv : pp1) if (kv.first > half_n) { big_p = true; break; }
                if (big_p) continue;

                // Sort largest prime powers first for instant pruning
                sort(pp1.begin(), pp1.end(), [](auto& x, auto& y){ return x.second > y.second; });
                vector<pair<uint64_t, uint64_t>> sols = {{0, 1}}; // (t mod m, m)
                for (auto& kv : pp1) {
                    uint64_t pe = kv.second;
                    uint64_t r2 = M % pe;
                    vector<pair<uint64_t, uint64_t>> nxt;
                    for (auto& sm : sols) {
                        uint64_t x = sm.first, m = sm.second;
                        uint64_t inv = mod_inv(m % pe, pe);
                        uint64_t nm = m * pe;
                        for (uint64_t rem : {0ULL, r2}) {
                            uint64_t diff = (rem >= x % pe) ? (rem - x % pe) : (pe - (x % pe - rem));
                            uint64_t k = mul_mod(diff, inv, pe);
                            __uint128_t y = (__uint128_t)x + (__uint128_t)m * k;
                            if (y <= half_M) {
                                nxt.push_back({(uint64_t)y, nm});
                            }
                        }
                    }
                    sols.swap(nxt);
                    if (sols.empty()) break;
                }
                for (auto& sm : sols) {
                    uint64_t t0_val = sm.first, mod_m = sm.second;
                    for (uint64_t t = t0_val; t <= half_M; t += mod_m) {
                        if (t == 0) continue;
                        uint64_t j = t * R0;
                        if (j <= 3) continue;
                        __uint128_t prod = ((__uint128_t)(j % R2) * ((j - 1) % R2)) % R2;
                        prod = (prod * ((j - 2) % R2)) % R2;
                        if (prod != 0) continue;
                        crt_survivors++;
                        auto pp0 = factor_prime_powers(R0);
                        auto pp2 = factor_prime_powers(R2);
                        bool ok = true;
                        for (auto& kv : pp0) if (!no_carry_base_p(n, j, kv.first)) { ok = false; break; }
                        if (ok) for (auto& kv : pp1) if (!no_carry_base_p(n, j, kv.first)) { ok = false; break; }
                        if (ok) for (auto& kv : pp2) if (!no_carry_base_p(n, j, kv.first)) { ok = false; break; }
                        if (ok) {
                            counterexamples++;
                            #pragma omp critical
                            cout << "i=3 COUNTEREXAMPLE FOUND: n=" << n << " j=" << j << endl;
                        }
                    }
                }
            }
        }
    }

    auto t1 = chrono::steady_clock::now();
    cout << "i=3 EXHAUSTIVE TO 10^12 DONE! n_candidates=" << n_candidates.load()
         << " | R1&R2 survivors=" << crt_survivors.load()
         << " | counterexamples=" << counterexamples.load()
         << " | elapsed_ms=" << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count()
         << endl;
    return (counterexamples.load() == 0) ? 0 : 2;
}
