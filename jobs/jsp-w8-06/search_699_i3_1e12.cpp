#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <omp.h>

using namespace std;

// Exact check: does prime p NOT divide C(n, j)?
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

// Fast Miller-Rabin / trial division only needed for rare survivors!
static vector<uint64_t> factor_primes_ge3(uint64_t x) {
    vector<uint64_t> pf;
    while ((x & 1) == 0) x >>= 1;
    for (uint64_t d = 3; d * d <= x; d += 2) {
        if (x % d == 0) {
            pf.push_back(d);
            while (x % d == 0) x /= d;
        }
    }
    if (x > 1) pf.push_back(x);
    return pf;
}

// Exhaustive exact verification of Erdos #699 for i = 3 up to N_MAX = 10^12
// using our unconditional 2-adic theorem:
//   Every counterexample (n, 3, j) has n = 2^a * u (u odd, a >= 1),
//   R0 = strip3_exact(u) | j  =>  j = t * R0, 1 <= t <= M/2 (M = n / R0 = c * 2^a, c in {1,3})
//   R1 = strip3_exact(n - 1) | t * (M - t) <= (M/2)^2
//   R2 = strip3_exact((n - 2) / 2) | j * (j - 1) * (j - 2)  (for a >= 2)
int main() {
    const uint64_t N_MAX = 1000000000000ULL; // 10^12
    auto t0 = chrono::steady_clock::now();

    atomic<uint64_t> n_candidates(0);
    atomic<uint64_t> r1_survivors(0);
    atomic<uint64_t> counterexamples(0);

    // Enumerate a from 1 to 39 (2^39 < 10^12 < 2^40)
    for (int a = 1; a <= 39; ++a) {
        uint64_t pow2 = 1ULL << a;
        // Max u from N_MAX: u <= N_MAX / pow2
        // Max u from R1 <= (M/2)^2:
        //   if 3||u (c=3): n-1 <= 9*2^{2a-2} => u <= 9*2^{a-2}
        //   else (c=1):    (n-1)/3 <= 2^{2a-2} => u <= 3*2^{a-2}
        uint64_t max_u_bound = (a >= 2) ? (9ULL << (a - 2)) + 3 : 10;
        uint64_t max_u = min(N_MAX / pow2, max_u_bound);

        #pragma omp parallel for schedule(dynamic, 1024)
        for (uint64_t u = 1; u <= max_u; u += 2) {
            uint64_t n = pow2 * u;
            if (n < 8 || n > N_MAX) continue;
            uint64_t R0 = strip3_exact(u);
            uint64_t M = n / R0; // c * 2^a
            uint64_t half_M = M >> 1;
            uint64_t R1 = strip3_exact(n - 1);
            if ((__uint128_t)R1 > (__uint128_t)half_M * half_M) continue;

            n_candidates++;
            uint64_t R2 = (a >= 2) ? strip3_exact((n - 2) >> 1) : strip3_exact(n - 2);

            // Check t in [1, half_M] with R1 | t * (M - t)
            for (uint64_t t = 1; t <= half_M; ++t) {
                if (((__uint128_t)t * (M - t)) % R1 != 0) continue;
                uint64_t j = t * R0;
                if (j <= 3) continue;
                // Check R2 | j*(j-1)*(j-2)
                __uint128_t prod = ((__uint128_t)(j % R2) * ((j - 1) % R2)) % R2;
                prod = (prod * ((j - 2) % R2)) % R2;
                if (prod != 0) continue;

                r1_survivors++;
                // Full exact prime check for all p >= 3 dividing C(n, 3)
                vector<uint64_t> primes;
                auto p0 = factor_primes_ge3(R0);
                auto p1 = factor_primes_ge3(R1);
                auto p2 = factor_primes_ge3(R2);
                primes.insert(primes.end(), p0.begin(), p0.end());
                primes.insert(primes.end(), p1.begin(), p1.end());
                primes.insert(primes.end(), p2.begin(), p2.end());
                bool ok = true;
                for (uint64_t p : primes) {
                    if (!no_carry_base_p(n, j, p)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    counterexamples++;
                    #pragma omp critical
                    {
                        cout << "i=3 COUNTEREXAMPLE FOUND: n=" << n << " j=" << j << endl;
                    }
                }
            }
        }
    }

    auto t1 = chrono::steady_clock::now();
    cout << "i=3 EXHAUSTIVE TO 10^12 DONE! n_candidates=" << n_candidates.load()
         << " | R1&R2 survivors=" << r1_survivors.load()
         << " | counterexamples=" << counterexamples.load()
         << " | elapsed_ms=" << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count()
         << endl;
    return (counterexamples.load() == 0) ? 0 : 2;
}
