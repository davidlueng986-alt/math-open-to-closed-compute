#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cmath>
#include <cstdint>
#include <chrono>

using namespace std;

static bool is_prime(uint64_t n) {
    if (n < 2) return false;
    if (n < 4) return true;
    if (n % 2 == 0 || n % 3 == 0) return false;
    for (uint64_t i = 5; i * i <= n; i += 6) {
        if (n % i == 0 || n % (i + 2) == 0) return false;
    }
    return true;
}

static vector<uint64_t> get_divisors(uint64_t L) {
    vector<uint64_t> divs = {1};
    uint64_t tmp = L;
    for (uint64_t p = 2; p * p <= tmp; ++p) {
        if (tmp % p == 0) {
            int cnt = 0;
            while (tmp % p == 0) { tmp /= p; cnt++; }
            size_t sz = divs.size();
            uint64_t pe = 1;
            for (int c = 0; c < cnt; ++c) {
                pe *= p;
                for (size_t i = 0; i < sz; ++i) divs.push_back(divs[i] * pe);
            }
        }
    }
    if (tmp > 1) {
        size_t sz = divs.size();
        for (size_t i = 0; i < sz; ++i) divs.push_back(divs[i] * tmp);
    }
    sort(divs.begin(), divs.end());
    return divs;
}

static void search_pminus1(const string& label, uint64_t L, int restarts, int iters) {
    auto divs = get_divisors(L);
    vector<uint64_t> mods;
    for (auto d : divs) {
        if (d >= 4 && (d % 2 == 0) && is_prime(d + 1)) mods.push_back(d);
    }
    int k = (int)mods.size();
    double sum_inv = 0.0;
    for (auto m : mods) sum_inv += 1.0 / (double)m;

    vector<uint16_t> cov(L, 0);
    vector<uint64_t> res(k, 0);
    mt19937_64 rng(20261129ULL + L);

    uint64_t best_uncov = L;
    for (int r = 0; r < restarts; ++r) {
        fill(cov.begin(), cov.end(), 0);
        for (int i = 0; i < k; ++i) {
            uint64_t m = mods[i];
            uint64_t best_a = 0;
            uint64_t best_gain = 0;
            uint64_t start_a = rng() % m;
            uint64_t tries = (m <= 2000) ? m : 256;
            for (uint64_t step = 0; step < tries; ++step) {
                uint64_t a = (m <= 2000) ? ((start_a + step) % m) : (rng() % m);
                uint64_t gain = 0;
                for (uint64_t x = a; x < L; x += m) {
                    if (cov[x] == 0) gain++;
                }
                if (gain > best_gain) {
                    best_gain = gain;
                    best_a = a;
                }
            }
            res[i] = best_a;
            for (uint64_t x = best_a; x < L; x += m) cov[x]++;
        }

        uint64_t uncov = 0;
        for (uint64_t x = 0; x < L; ++x) if (cov[x] == 0) uncov++;

        for (int it = 0; it < iters && uncov > 0; ++it) {
            int i = (int)(rng() % k);
            uint64_t m = mods[i];
            uint64_t old_a = res[i];
            for (uint64_t x = old_a; x < L; x += m) {
                if (--cov[x] == 0) uncov++;
            }
            uint64_t best_a = old_a;
            uint64_t best_gain = 0;
            uint64_t start_a = rng() % m;
            uint64_t tries = (m <= 1000) ? m : 128;
            for (uint64_t step = 0; step < tries; ++step) {
                uint64_t a = (m <= 1000) ? ((start_a + step) % m) : (rng() % m);
                uint64_t gain = 0;
                for (uint64_t x = a; x < L; x += m) {
                    if (cov[x] == 0) gain++;
                }
                if (gain > best_gain) {
                    best_gain = gain;
                    best_a = a;
                }
            }
            res[i] = best_a;
            for (uint64_t x = best_a; x < L; x += m) {
                if (cov[x]++ == 0) uncov--;
            }
        }

        if (uncov < best_uncov) best_uncov = uncov;
        if (best_uncov == 0) break;
    }

    cout << label << " (L=" << L << ", |M|=" << k << ", sum(1/m)=" << sum_inv
         << "): best_uncov=" << best_uncov << "/" << L
         << " (" << (100.0 * (double)best_uncov / (double)L) << "%)" << endl;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    cout << "=== JSP-000234 (Erdos #273) Track B: Smooth-LCM Constructive Search ===" << endl;

    search_pminus1("2^4*3^2*5*7*11",           55440ULL, 8, 1200);
    search_pminus1("2^4*3^3*5*7*11",          166320ULL, 6, 1000);
    search_pminus1("2^4*3^2*5*7*11*13",       720720ULL, 5,  800);
    search_pminus1("2^5*3^3*5*7*11*13",      2162160ULL, 4,  600);
    search_pminus1("2^5*3^3*5^2*7*11*13",   10810800ULL, 3,  400);
    search_pminus1("2^6*3^3*5^2*7*11*13",   21621600ULL, 2,  300);

    auto t1 = chrono::steady_clock::now();
    double secs = chrono::duration<double>(t1 - t0).count();
    cout << "Search completed in " << secs << "s." << endl;
    return 0;
}
