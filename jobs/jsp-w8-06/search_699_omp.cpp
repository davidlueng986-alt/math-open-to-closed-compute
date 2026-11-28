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

static inline bool p_divides_binom(uint64_t n, uint64_t i, uint64_t p) {
    return !no_carry_base_p(n, i, p);
}

// Compute R'(x, i): product of prime powers p^e || x with p >= i,
// EXCEPT if p == i and e == 1 (excluded because v_i(C(n, i)) could be 0).
static inline uint32_t rough_part_prime_exact(uint32_t x, uint32_t i, const vector<uint32_t>& spf) {
    uint32_t res = 1;
    while (x > 1) {
        uint32_t p = spf[x];
        uint32_t pe = 1;
        uint32_t e = 0;
        while (x % p == 0) {
            x /= p;
            pe *= p;
            e++;
        }
        if (p > i || (p == i && e >= 2)) {
            res *= pe;
        }
    }
    return res;
}

int main(int argc, char** argv) {
    uint32_t N_MAX = 100000000;
    if (argc >= 2) {
        N_MAX = static_cast<uint32_t>(stoul(argv[1]));
    }

    auto t0 = chrono::steady_clock::now();
    cout << "Building SPF sieve up to N_MAX = " << N_MAX << "..." << endl;

    vector<uint32_t> spf(N_MAX + 1, 0);
    for (uint32_t i = 2; i <= N_MAX; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            if ((uint64_t)i * i <= N_MAX) {
                for (uint32_t j = i * i; j <= N_MAX; j += i) {
                    if (spf[j] == 0) spf[j] = i;
                }
            }
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Sieve built in "
         << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count()
         << " ms. Launching OpenMP search with " << omp_get_max_threads() << " threads..." << endl;

    atomic<uint64_t> total_pairs_checked(0);
    atomic<uint64_t> total_k_survived(0);
    atomic<uint64_t> counterexamples_found(0);

    #pragma omp parallel
    {
        uint64_t local_pairs = 0;
        uint64_t local_k = 0;
        vector<uint32_t> primes_in_block;
        vector<uint32_t> active_primes;
        primes_in_block.reserve(128);
        active_primes.reserve(128);

        #pragma omp for schedule(dynamic, 8192)
        for (uint32_t n = 8; n <= N_MAX; ++n) {
            uint32_t half_n = n >> 1;
            primes_in_block.clear();

            for (uint32_t k = 0; k < half_n; ++k) {
                uint32_t m = n - k;
                bool has_large_prime = false;
                uint32_t x = m;
                while (x > 1) {
                    uint32_t p = spf[x];
                    if (p > half_n) {
                        has_large_prime = true;
                        break;
                    }
                    primes_in_block.push_back(p);
                    while (x % p == 0) x /= p;
                }
                if (has_large_prime) break;

                uint32_t i = k + 1;
                if (i < 3) continue; // i = 1, 2 proved unconditionally

                local_pairs++;

                // Exact Legendre-Kummer obstruction:
                // R0 | j => j = t * R0, 1 <= t <= M/2 where M = n / R0
                // R1 | t * (M - t) <= (M/2)^2
                uint32_t R0 = rough_part_prime_exact(n, i, spf);
                if (R0 > half_n) continue;
                uint32_t M = n / R0;
                uint32_t half_M = M >> 1;
                uint32_t R1 = rough_part_prime_exact(n - 1, i, spf);
                if ((uint64_t)R1 > (uint64_t)half_M * half_M) continue;

                // Collect active primes p >= i dividing C(n, i)
                active_primes.clear();
                for (uint32_t p : primes_in_block) {
                    if (p < i) continue;
                    if (p == i && !p_divides_binom(n, i, p)) continue;
                    active_primes.push_back(p);
                }
                sort(active_primes.begin(), active_primes.end(), greater<uint32_t>());
                active_primes.erase(unique(active_primes.begin(), active_primes.end()), active_primes.end());

                for (uint32_t t = 1; t <= half_M; ++t) {
                    if (((uint64_t)t * (M - t)) % R1 != 0) continue;
                    uint32_t j = t * R0;
                    if (j <= i) continue;
                    local_k++;
                    bool ok = true;
                    for (uint32_t p : active_primes) {
                        if (!no_carry_base_p(n, j, p)) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) {
                        counterexamples_found++;
                        #pragma omp critical
                        {
                            cout << "COUNTEREXAMPLE FOUND: n=" << n
                                 << " i=" << i << " j=" << j << endl;
                        }
                    }
                }
            }
        }
        total_pairs_checked += local_pairs;
        total_k_survived += local_k;
    }

    auto t2 = chrono::steady_clock::now();
    cout << "EXHAUSTIVE DONE! N_MAX=" << N_MAX
         << " | pairs(n,i) checked=" << total_pairs_checked.load()
         << " | (t,j) survived R0/R1=" << total_k_survived.load()
         << " | counterexamples=" << counterexamples_found.load()
         << " | search_ms=" << chrono::duration_cast<chrono::milliseconds>(t2 - t1).count()
         << endl;

    return (counterexamples_found.load() == 0) ? 0 : 2;
}
