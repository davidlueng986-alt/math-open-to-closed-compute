#include <iostream>
#include <vector>
#include <cstdint>
#include <unordered_map>
#include <algorithm>
#include <chrono>

using u64 = uint64_t;

// Deterministic splitmix64 for collision-free 128-bit (two 64-bit) XOR hashing of squarefree kernels
static inline u64 splitmix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct Hash128 {
    u64 h1, h2;
    bool operator==(const Hash128& o) const { return h1 == o.h1 && h2 == o.h2; }
};

struct Hash128Hasher {
    size_t operator()(const Hash128& x) const { return (size_t)(x.h1 ^ (x.h2 * 0x9e3779b97f4a7c15ULL)); }
};

int main() {
    const int M_MAX = 2000000;
    const int K_MAX = 12;
    const int LIM = M_MAX + K_MAX + 5;

    auto t0 = std::chrono::steady_clock::now();

    std::vector<int> spf(LIM + 1, 0);
    std::vector<int> primes;
    for (int i = 2; i <= LIM; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            primes.push_back(i);
        }
        for (int p : primes) {
            if (p > spf[i] || (long long)i * p > LIM) break;
            spf[i * p] = p;
        }
    }

    std::vector<u64> sq1(LIM + 1, 0), sq2(LIM + 1, 0);
    for (int i = 2; i <= LIM; ++i) {
        int p = spf[i];
        u64 ph1 = splitmix64((u64)p);
        u64 ph2 = splitmix64((u64)p ^ 0x517cc1b727220a95ULL);
        sq1[i] = sq1[i / p] ^ ph1;
        sq2[i] = sq2[i / p] ^ ph2;
    }

    std::vector<u64> pref1(LIM + 1, 0), pref2(LIM + 1, 0);
    for (int i = 1; i <= LIM; ++i) {
        pref1[i] = pref1[i - 1] ^ sq1[i];
        pref2[i] = pref2[i - 1] ^ sq2[i];
    }

    auto t1 = std::chrono::steady_clock::now();
    std::cerr << "Sieve + prefix XOR up to " << M_MAX << " done in "
              << std::chrono::duration<double>(t1 - t0).count() << "s\n";

    for (int k = 3; k <= K_MAX; ++k) {
        std::unordered_map<Hash128, std::vector<int>, Hash128Hasher> buckets;
        buckets.reserve(M_MAX + 100);
        for (int x = 0; x <= M_MAX; ++x) {
            Hash128 key{pref1[x + k] ^ pref1[x], pref2[x + k] ^ pref2[x]};
            buckets[key].push_back(x);
        }
        long long pair_count = 0;
        std::vector<std::pair<int, int>> hits;
        for (auto& kv : buckets) {
            const auto& v = kv.second;
            if (v.size() >= 2) {
                for (size_t i = 0; i < v.size(); ++i) {
                    for (size_t j = i + 1; j < v.size(); ++j) {
                        if (v[j] >= v[i] + k) {
                            hits.push_back({v[i], v[j]});
                            pair_count++;
                        }
                    }
                }
            }
        }
        std::sort(hits.begin(), hits.end());
        std::cout << "k=" << k << " M_MAX=" << M_MAX << " total_hits=" << pair_count << "\n";
        for (auto& p : hits) {
            std::cout << "  HIT k=" << k << " n=" << p.first << " m=" << p.second << "\n";
        }
    }
    return 0;
}
