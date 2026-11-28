#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <omp.h>

using namespace std;

// Exact check: does prime p divide C(n, j)?
// By Kummer's theorem, p does NOT divide C(n, j) iff every base-p digit of j <= base-p digit of n.
static inline bool no_carry_base_p(uint32_t n, uint32_t j, uint32_t p) {
    while (j > 0) {
        if ((j % p) > (n % p)) return false;
        j /= p;
        n /= p;
    }
    return true;
}

// Exact check: does prime p divide C(n, i)?
// Returns true iff p | C(n, i), i.e., there is at least one carry when subtracting i from n in base p.
static inline bool p_divides_binom(uint32_t n, uint32_t i, uint32_t p) {
    return !no_carry_base_p(n, i, p);
}

int main(int argc, char** argv) {
    uint32_t N_MAX = 50000000;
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
    atomic<uint64_t> total_j_checked(0);
    atomic<uint64_t> counterexamples_found(0);

    #pragma omp parallel
    {
        uint64_t local_pairs = 0;
        uint64_t local_j = 0;
        vector<uint32_t> primes_in_block;
        vector<uint32_t> active_primes;
        primes_in_block.reserve(128);
        active_primes.reserve(128);

        #pragma omp for schedule(dynamic, 4096)
        for (uint32_t n = 8; n <= N_MAX; ++n) {
            uint32_t half_n = n >> 1;
            primes_in_block.clear();

            // Factor n, n-1, n-2, ... stopping as soon as any factor > half_n
            // Because if p > floor(n/2) divides (n - k), then for all i >= k + 1:
            // p > floor(n/2) >= j > i => p | C(n, i) and p nmid C(j, i) => p | C(n, j).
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
                if (i < 3) continue; // i = 1, 2 are proved unconditionally (gcd > 1)

                local_pairs++;

                // Deduplicate primes_in_block >= i that actually divide C(n, i)
                // Note: every prime p > i in primes_in_block automatically divides C(n, i).
                // For p == i (if i is prime), we check p_divides_binom(n, i, p).
                active_primes.clear();
                uint32_t max_p = 0;
                for (uint32_t p : primes_in_block) {
                    if (p < i) continue;
                    if (p == i && !p_divides_binom(n, i, p)) continue;
                    active_primes.push_back(p);
                    if (p > max_p) max_p = p;
                }
                // Deduplicate active_primes
                sort(active_primes.begin(), active_primes.end(), greater<uint32_t>());
                active_primes.erase(unique(active_primes.begin(), active_primes.end()), active_primes.end());

                if (active_primes.empty()) {
                    // Impossible by Sylvester-Schur, but flag if ever encountered
                    #pragma omp critical
                    {
                        cout << "ANOMALY (empty active_primes): n=" << n << " i=" << i << endl;
                    }
                    counterexamples_found++;
                    continue;
                }

                // Every valid counterexample j must satisfy max_p <= j <= half_n
                // AND (j % max_p) <= (n % max_p).
                uint32_t p0 = active_primes[0]; // == max_p
                uint32_t r0 = n % p0;
                uint32_t start_q = 1; // since j >= p0 > i (or j > i if p0 == i)
                uint32_t max_q = half_n / p0;

                for (uint32_t q = start_q; q <= max_q; ++q) {
                    uint32_t base_j = q * p0;
                    uint32_t r_lim = min(r0, half_n - base_j);
                    for (uint32_t r = 0; r <= r_lim; ++r) {
                        uint32_t j = base_j + r;
                        if (j <= i) continue;
                        local_j++;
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
        }
        total_pairs_checked += local_pairs;
        total_j_checked += local_j;
    }

    auto t2 = chrono::steady_clock::now();
    cout << "DONE! N_MAX=" << N_MAX
         << " | pairs(n,i) checked=" << total_pairs_checked.load()
         << " | candidate j checked=" << total_j_checked.load()
         << " | counterexamples=" << counterexamples_found.load()
         << " | search_ms=" << chrono::duration_cast<chrono::milliseconds>(t2 - t1).count()
         << endl;

    return (counterexamples_found.load() == 0) ? 0 : 2;
}
