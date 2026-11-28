// JSP-000569 (Erdos Problem #699) — Wave 10 Targeted CRT / Divisor-Sieve Counterexample Hunt
// Tracks:
//   Track A1 (i=3): Exhaustive ALL v_2(n) in [4, A_MAX] to infinity via Master Divisibility D1 | t(c-t)
//                   + Exhaustive ALL n <= N3_MAX with v_2(n) >= A_MAX + 1 via Miller-Rabin / Pollard-Rho CRT.
//   Track A2 (i=4): Exhaustive ALL 3-smooth S0 <= S0_MAX4 (6|n to infinity, all n <= N4_MAX) via D1 | t(S0-t)
//                   + Exhaustive ALL n <= N4_MAX with S0 > S0_MAX4 via 3-smooth multiplier enumeration + CRT.
//   Track A3 (i=5..20): Targeted smooth-S0 CRT counterexample hunt for large n (up to ~10^14).

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

static inline u64 mul_mod(u64 a, u64 b, u64 m) {
    return (u64)((u128)a * b % m);
}

static u64 pow_mod(u64 a, u64 d, u64 m) {
    u64 r = 1;
    a %= m;
    while (d > 0) {
        if (d & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        d >>= 1;
    }
    return r;
}

static bool is_prime_64(u64 n) {
    if (n < 2) return false;
    static const u64 small_primes[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small_primes) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const u64 witnesses[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (u64 a : witnesses) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; r++) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static u64 pollard_rho(u64 n) {
    if ((n & 1) == 0) return 2;
    if (n % 3 == 0) return 3;
    for (u64 c = 1; c < n; c++) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) { return (mul_mod(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u64 diff = x > y ? x - y : y - x;
            d = std::gcd(diff, n);
        }
        if (d != n) return d;
    }
    return n;
}

static void factor_64_rec(u64 n, std::vector<u64>& out) {
    if (n <= 1) return;
    if (is_prime_64(n)) {
        out.push_back(n);
        return;
    }
    u64 d = pollard_rho(n);
    factor_64_rec(d, out);
    factor_64_rec(n / d, out);
}

static std::vector<std::pair<u64, int>> factor_64(u64 n) {
    std::vector<std::pair<u64, int>> res;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53};
    for (u64 p : sp) {
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; e++; }
            res.push_back({p, e});
        }
    }
    if (n == 1) return res;
    std::vector<u64> pf;
    factor_64_rec(n, pf);
    std::sort(pf.begin(), pf.end());
    for (size_t i = 0; i < pf.size(); ) {
        size_t j = i;
        while (j < pf.size() && pf[j] == pf[i]) j++;
        res.push_back({pf[i], (int)(j - i)});
        i = j;
    }
    return res;
}

static inline bool has_carry(u64 n, u64 j, u64 p) {
    u64 k = n - j;
    while (j > 0 || k > 0) {
        if ((j % p) + (k % p) >= p) return true;
        j /= p;
        k /= p;
    }
    return false;
}

static bool verify_triple_ok(u64 n, int i, u64 j) {
    for (int r = 0; r < i; r++) {
        u64 val = n - (u64)r;
        auto fac = factor_64(val);
        for (auto [p, e] : fac) {
            if (p < (u64)i) continue;
            if (p == (u64)i && e == 1) continue;
            if (has_carry(n, j, p)) return true;
        }
    }
    return false;
}

struct SPFSieve {
    int limit;
    std::vector<int> spf;
    explicit SPFSieve(int lim) : limit(lim), spf(lim + 1, 0) {
        for (int i = 2; i <= lim; i++) {
            if (spf[i] == 0) {
                spf[i] = i;
                if ((u64)i * i <= (u64)lim) {
                    for (int j = i * i; j <= lim; j += i) {
                        if (spf[j] == 0) spf[j] = i;
                    }
                }
            }
        }
    }
    void factor_into(int x, std::vector<std::pair<int, int>>& out) const {
        while (x > 1) {
            int p = spf[x];
            int e = 0;
            while (x % p == 0) { x /= p; e++; }
            out.push_back({p, e});
        }
    }
};

template <typename Fn>
static void dfs_divisors(const std::vector<std::pair<int, int>>& fac, size_t idx, u64 cur, Fn&& fn) {
    if (idx == fac.size()) {
        fn(cur);
        return;
    }
    int p = fac[idx].first;
    int e = fac[idx].second;
    u64 pe = 1;
    for (int k = 0; k <= e; k++) {
        dfs_divisors(fac, idx + 1, cur * pe, fn);
        pe *= (u64)p;
    }
}

static void run_track_i3(int a_max, u64 n3_max, const SPFSieve& sieve) {
    auto t0 = std::chrono::steady_clock::now();
    std::atomic<u64> t_checked{0};
    std::atomic<u64> cand_checked{0};
    std::atomic<u64> counterexamples{0};

    for (int a = 4; a <= a_max; a++) {
        for (int mult3 : {1, 3}) {
            u64 c = (u64)mult3 * (1ULL << a);
            u64 t_min = std::max<u64>(1, (u64)std::floor((double)c / std::pow(2.0, (double)a / 3.0)) - 2);
            u64 t_max = c / 2;

            #pragma omp parallel for schedule(dynamic, 4096)
            for (u64 t = t_min; t <= t_max; t++) {
                u64 ct = c - t;
                std::vector<std::pair<int, int>> raw, merged;
                raw.reserve(16);
                merged.reserve(16);
                sieve.factor_into((int)t, raw);
                sieve.factor_into((int)ct, raw);
                std::sort(raw.begin(), raw.end());
                for (size_t k = 0; k < raw.size(); ) {
                    int p = raw[k].first;
                    int e = 0;
                    while (k < raw.size() && raw[k].first == p) { e += raw[k].second; k++; }
                    if (p >= 3) merged.push_back({p, e});
                }

                u64 local_cands = 0;
                u64 local_ce = 0;
                const int max_d_idx = (mult3 == 3) ? 1 : 2;
                const u64 deltas[2] = {1, 3};

                dfs_divisors(merged, 0, 1ULL, [&](u64 d1) {
                    for (int di = 0; di < max_d_idx; di++) {
                        u64 delta1 = deltas[di];
                        u64 n = delta1 * d1 + 1;
                        if (n % c != 0) continue;
                        u64 D0 = n / c;
                        if (D0 == 0 || (D0 & 1) == 0) continue;
                        if (mult3 == 3 && (D0 % 3 == 0)) continue;
                        u64 j = t * D0;
                        if (j <= 3 || 2 * j > n) continue;
                        local_cands++;
                        if (!verify_triple_ok(n, 3, j)) {
                            #pragma omp critical
                            {
                                std::printf("COUNTEREXAMPLE (i=3, Part1): n=%llu i=3 j=%llu\n",
                                            (unsigned long long)n, (unsigned long long)j);
                            }
                            local_ce++;
                        }
                    }
                });
                t_checked.fetch_add(1, std::memory_order_relaxed);
                if (local_cands) cand_checked.fetch_add(local_cands, std::memory_order_relaxed);
                if (local_ce) counterexamples.fetch_add(local_ce, std::memory_order_relaxed);
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    long long ms1 = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    std::printf("[Track A1-Part1] i=3 EXHAUSTIVE ALL v2(n) in [4..%d] (to INFINITY, max n<=%.2e): t_checked=%llu | candidates=%llu | counterexamples=%llu | %lld ms\n",
                a_max, 2.25 * std::pow(2.0, 2 * a_max),
                (unsigned long long)t_checked.load(),
                (unsigned long long)cand_checked.load(),
                (unsigned long long)counterexamples.load(),
                ms1);

    u64 step = 1ULL << (a_max + 1);
    u64 k_max = n3_max / step;
    std::atomic<u64> p2_n_checked{0};
    std::atomic<u64> p2_crt_cands{0};
    std::atomic<u64> p2_ce{0};

    #pragma omp parallel for schedule(dynamic, 1024)
    for (u64 k = 1; k <= k_max; k++) {
        u64 n = k * step;
        p2_n_checked.fetch_add(1, std::memory_order_relaxed);

        if (is_prime_64(n - 1)) continue;

        u64 D0 = k;
        while ((D0 & 1) == 0) D0 >>= 1;
        if (D0 % 3 == 0 && D0 % 9 != 0) D0 /= 3;

        u64 nm1 = n - 1;
        auto fac1 = factor_64(nm1);
        std::vector<u64> pp;
        pp.reserve(16);
        bool killed = false;
        for (auto [p, e] : fac1) {
            if (p == 3 && e == 1) continue;
            u64 pe = 1;
            for (int r = 0; r < e; r++) pe *= p;
            if (p > n / 2) { killed = true; break; }
            pp.push_back(pe);
        }
        if (killed) continue;

        std::sort(pp.rbegin(), pp.rend());

        auto crt_merge = [](u64 r1, u64 m1, u64 r2, u64 m2) -> std::pair<u64, u64> {
            int64_t a = (int64_t)(m1 % m2), b = (int64_t)m2, x0 = 1, x1 = 0;
            while (b != 0) {
                int64_t q = a / b;
                int64_t tmp = a - q * b; a = b; b = tmp;
                tmp = x0 - q * x1; x0 = x1; x1 = tmp;
            }
            if (x0 < 0) x0 += (int64_t)m2;
            u64 diff = (r2 >= r1 % m2) ? (r2 - r1 % m2) : (m2 - (r1 % m2 - r2));
            u64 t = mul_mod(diff, (u64)x0, m2);
            u128 mod = (u128)m1 * (u128)m2;
            u128 rem = (u128)r1 + (u128)m1 * (u128)t;
            return {(u64)rem, (mod > (u128)UINT64_MAX) ? 0ULL : (u64)mod};
        };

        struct State { u64 rem; u64 mod; size_t idx; };
        std::vector<State> stack;
        stack.reserve(32);
        stack.push_back({0, D0, 0});
        u64 half_n = n / 2;

        while (!stack.empty()) {
            auto [rem, mod, idx] = stack.back();
            stack.pop_back();
            if (idx == pp.size()) {
                u64 start_j = (rem == 0) ? mod : rem;
                if (mod == 0) {
                    if (rem > 3 && rem <= half_n) {
                        p2_crt_cands.fetch_add(1, std::memory_order_relaxed);
                        if (!verify_triple_ok(n, 3, rem)) {
                            #pragma omp critical
                            std::printf("COUNTEREXAMPLE (i=3, Part2): n=%llu i=3 j=%llu\n",
                                        (unsigned long long)n, (unsigned long long)rem);
                            p2_ce.fetch_add(1, std::memory_order_relaxed);
                        }
                    }
                } else {
                    for (u64 j = start_j; j <= half_n; j += mod) {
                        if (j <= 3) continue;
                        p2_crt_cands.fetch_add(1, std::memory_order_relaxed);
                        if (!verify_triple_ok(n, 3, j)) {
                            #pragma omp critical
                            std::printf("COUNTEREXAMPLE (i=3, Part2): n=%llu i=3 j=%llu\n",
                                        (unsigned long long)n, (unsigned long long)j);
                            p2_ce.fetch_add(1, std::memory_order_relaxed);
                        }
                    }
                }
                continue;
            }
            u64 pe = pp[idx];
            if (mod == 0 || mod > half_n) {
                if (rem <= half_n && (rem % pe == 0 || rem % pe == 1)) {
                    stack.push_back({rem, 0, idx + 1});
                }
            } else {
                for (u64 r2 : {0ULL, 1ULL}) {
                    auto [nr, nm] = crt_merge(rem, mod, r2, pe);
                    if (nr <= half_n) {
                        stack.push_back({nr, nm, idx + 1});
                    }
                }
            }
        }
    }

    auto t2 = std::chrono::steady_clock::now();
    long long ms2 = std::chrono::duration_cast<std::chrono::milliseconds>(t2 - t1).count();
    std::printf("[Track A1-Part2] i=3 EXHAUSTIVE ALL v2(n)>=%d, n<=%llu: n_checked=%llu | crt_cands=%llu | counterexamples=%llu | %lld ms\n",
                a_max + 1, (unsigned long long)n3_max,
                (unsigned long long)p2_n_checked.load(),
                (unsigned long long)p2_crt_cands.load(),
                (unsigned long long)p2_ce.load(),
                ms2);
}

static void run_track_i4(u64 s0_max, u64 n4_max, const SPFSieve& sieve) {
    auto t0 = std::chrono::steady_clock::now();

    std::vector<u64> smooth3_small;
    for (u64 p2 = 1; p2 <= s0_max; p2 *= 2) {
        for (u64 p3 = p2; p3 <= s0_max; p3 *= 3) {
            if (p3 >= 2) smooth3_small.push_back(p3);
        }
    }
    std::sort(smooth3_small.begin(), smooth3_small.end());

    std::vector<u64> pow2, pow3;
    for (u64 v = 1; v <= n4_max; v *= 2) {
        pow2.push_back(v);
        if (v > n4_max / 2) break;
    }
    for (u64 v = 1; v <= n4_max; v *= 3) {
        pow3.push_back(v);
        if (v > n4_max / 3) break;
    }

    std::atomic<u64> t_checked{0};
    std::atomic<u64> cands{0};
    std::atomic<u64> ce{0};

    for (u64 S0 : smooth3_small) {
        const std::vector<u64>* s1_list = nullptr;
        static const std::vector<u64> only_one = {1};
        if (S0 % 6 == 0) s1_list = &only_one;
        else if (S0 % 2 == 0) s1_list = &pow3;
        else s1_list = &pow2;

        u64 t_max = S0 / 2;
        #pragma omp parallel for schedule(dynamic, 1024)
        for (u64 t = 1; t <= t_max; t++) {
            u64 ct = S0 - t;
            std::vector<std::pair<int, int>> raw, merged;
            raw.reserve(16);
            merged.reserve(16);
            sieve.factor_into((int)t, raw);
            sieve.factor_into((int)ct, raw);
            std::sort(raw.begin(), raw.end());
            for (size_t k = 0; k < raw.size(); ) {
                int p = raw[k].first;
                int e = 0;
                while (k < raw.size() && raw[k].first == p) { e += raw[k].second; k++; }
                if (p >= 5) merged.push_back({p, e});
            }

            u64 local_cands = 0, local_ce = 0;
            dfs_divisors(merged, 0, 1ULL, [&](u64 d1) {
                for (u64 S1 : *s1_list) {
                    if (S0 % 6 != 0 && S1 > n4_max / d1) break;
                    u64 n = S1 * d1 + 1;
                    if (S0 % 6 != 0 && n > n4_max) break;
                    if (n % S0 != 0) continue;
                    u64 D0 = n / S0;
                    if (D0 == 0 || (D0 % 2 == 0) || (D0 % 3 == 0)) continue;
                    u64 j = t * D0;
                    if (j <= 4 || 2 * j > n) continue;
                    local_cands++;
                    if (!verify_triple_ok(n, 4, j)) {
                        #pragma omp critical
                        std::printf("COUNTEREXAMPLE (i=4, Part1): n=%llu i=4 j=%llu\n",
                                    (unsigned long long)n, (unsigned long long)j);
                        local_ce++;
                    }
                }
            });
            t_checked.fetch_add(1, std::memory_order_relaxed);
            if (local_cands) cands.fetch_add(local_cands, std::memory_order_relaxed);
            if (local_ce) ce.fetch_add(local_ce, std::memory_order_relaxed);
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    long long ms1 = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    std::printf("[Track A2-Part1] i=4 EXHAUSTIVE S0<=%llu (6|n to INF, all n<=%llu): S0_cnt=%zu | t_checked=%llu | cands=%llu | ce=%llu | %lld ms\n",
                (unsigned long long)s0_max, (unsigned long long)n4_max,
                smooth3_small.size(), (unsigned long long)t_checked.load(),
                (unsigned long long)cands.load(), (unsigned long long)ce.load(), ms1);

    std::vector<u64> smooth3_large;
    for (u64 p2 = 1; p2 <= n4_max; p2 *= 2) {
        for (u64 p3 = p2; p3 <= n4_max; p3 *= 3) {
            if (p3 > s0_max) smooth3_large.push_back(p3);
            if (p3 > n4_max / 3) break;
        }
        if (p2 > n4_max / 2) break;
    }
    std::sort(smooth3_large.begin(), smooth3_large.end());

    std::vector<std::pair<u64, u64>> p2_pairs;
    for (u64 S0 : smooth3_large) {
        u64 dmax = n4_max / S0;
        for (u64 D0 = 1; D0 <= dmax; D0++) {
            if (D0 % 2 != 0 && D0 % 3 != 0) {
                p2_pairs.push_back({S0, D0});
            }
        }
    }

    std::atomic<u64> p2_cands{0}, p2_ce{0};
    #pragma omp parallel for schedule(dynamic, 1024)
    for (size_t idx = 0; idx < p2_pairs.size(); idx++) {
        u64 S0 = p2_pairs[idx].first;
        u64 D0 = p2_pairs[idx].second;
        u64 n = S0 * D0;
        if (n < 10) continue;
        if (is_prime_64(n - 1)) continue;

        auto fac1 = factor_64(n - 1);
        std::vector<u64> pp;
        bool killed = false;
        for (auto [p, e] : fac1) {
            if (p < 5) continue;
            if (p > n / 2) { killed = true; break; }
            u64 pe = 1;
            for (int r = 0; r < e; r++) pe *= p;
            pp.push_back(pe);
        }
        if (killed) continue;
        std::sort(pp.rbegin(), pp.rend());

        u128 prod_pp = D0;
        for (u64 pe : pp) {
            if (prod_pp <= (u128)n) prod_pp *= pe;
        }

        auto crt_merge = [](u64 r1, u64 m1, u64 r2, u64 m2) -> std::pair<u64, u64> {
            int64_t a = (int64_t)(m1 % m2), b = (int64_t)m2, x0 = 1, x1 = 0;
            while (b != 0) {
                int64_t q = a / b;
                int64_t tmp = a - q * b; a = b; b = tmp;
                tmp = x0 - q * x1; x0 = x1; x1 = tmp;
            }
            if (x0 < 0) x0 += (int64_t)m2;
            u64 diff = (r2 >= r1 % m2) ? (r2 - r1 % m2) : (m2 - (r1 % m2 - r2));
            u64 t = mul_mod(diff, (u64)x0, m2);
            u128 mod = (u128)m1 * (u128)m2;
            u128 rem = (u128)r1 + (u128)m1 * (u128)t;
            return {(u64)rem, (mod > (u128)UINT64_MAX) ? 0ULL : (u64)mod};
        };

        std::vector<std::pair<u64, int>> constraints;
        for (u64 pe : pp) constraints.push_back({pe, 1});
        if (prod_pp < (u128)(n / 100)) {
            auto fac2 = factor_64(n - 2);
            for (auto [p, e] : fac2) {
                if (p < 5) continue;
                if (p > n / 2) { killed = true; break; }
                u64 pe = 1;
                for (int r = 0; r < e; r++) pe *= p;
                constraints.push_back({pe, 2});
            }
            if (killed) continue;
        }
        std::sort(constraints.begin(), constraints.end(),
                  [](auto& a, auto& b) { return a.first > b.first; });

        struct State { u64 rem; u64 mod; size_t idx; };
        std::vector<State> stack;
        stack.reserve(64);
        stack.push_back({0, D0, 0});
        u64 half_n = n / 2;

        while (!stack.empty()) {
            auto [rem, mod, ci] = stack.back();
            stack.pop_back();
            if (ci == constraints.size()) {
                if (mod == 0) {
                    if (rem > 4 && rem <= half_n) {
                        p2_cands.fetch_add(1, std::memory_order_relaxed);
                        if (!verify_triple_ok(n, 4, rem)) {
                            #pragma omp critical
                            std::printf("COUNTEREXAMPLE (i=4, Part2): n=%llu i=4 j=%llu\n",
                                        (unsigned long long)n, (unsigned long long)rem);
                            p2_ce.fetch_add(1, std::memory_order_relaxed);
                        }
                    }
                } else {
                    u64 start_j = (rem == 0) ? mod : rem;
                    for (u64 j = start_j; j <= half_n; j += mod) {
                        if (j <= 4) continue;
                        p2_cands.fetch_add(1, std::memory_order_relaxed);
                        if (!verify_triple_ok(n, 4, j)) {
                            #pragma omp critical
                            std::printf("COUNTEREXAMPLE (i=4, Part2): n=%llu i=4 j=%llu\n",
                                        (unsigned long long)n, (unsigned long long)j);
                            p2_ce.fetch_add(1, std::memory_order_relaxed);
                        }
                    }
                }
                continue;
            }
            auto [pe, max_r] = constraints[ci];
            if (mod == 0 || mod > half_n) {
                if (rem <= half_n && (rem % pe) <= (u64)max_r) {
                    stack.push_back({rem, 0, ci + 1});
                }
            } else {
                for (int r2 = 0; r2 <= max_r; r2++) {
                    auto [nr, nm] = crt_merge(rem, mod, (u64)r2, pe);
                    if (nr <= half_n) {
                        stack.push_back({nr, nm, ci + 1});
                    }
                }
            }
        }
    }

    auto t2 = std::chrono::steady_clock::now();
    long long ms2 = std::chrono::duration_cast<std::chrono::milliseconds>(t2 - t1).count();
    std::printf("[Track A2-Part2] i=4 EXHAUSTIVE S0>%llu, n<=%llu: n_checked=%zu | crt_cands=%llu | ce=%llu | %lld ms\n",
                (unsigned long long)s0_max, (unsigned long long)n4_max,
                p2_pairs.size(), (unsigned long long)p2_cands.load(),
                (unsigned long long)p2_ce.load(), ms2);
}

static void run_track_general_smooth(int i_max, u64 s0_lim, const SPFSieve& sieve) {
    auto t0 = std::chrono::steady_clock::now();
    static const int primes[] = {2, 3, 5, 7, 11, 13, 17, 19};

    std::atomic<u64> total_cands{0}, total_ce{0};
    for (int i = 5; i <= i_max; i++) {
        std::vector<u64> smooth = {1};
        for (int p : primes) {
            if (p >= i) break;
            size_t cur = smooth.size();
            for (size_t idx = 0; idx < cur; idx++) {
                u64 v = smooth[idx];
                while (v <= s0_lim / (u64)p) {
                    v *= (u64)p;
                    smooth.push_back(v);
                }
            }
        }
        std::sort(smooth.begin(), smooth.end());
        std::vector<u64> target;
        for (u64 s : smooth) {
            if (s >= 4 && s <= 5000) target.push_back(s);
        }
        for (size_t k = (smooth.size() > 300 ? smooth.size() - 300 : 0); k < smooth.size(); k++) {
            if (smooth[k] > 5000) target.push_back(smooth[k]);
        }

        u64 i_cands = 0, i_ce = 0;
        #pragma omp parallel for schedule(dynamic, 16) reduction(+:i_cands, i_ce)
        for (size_t si = 0; si < target.size(); si++) {
            u64 S0 = target[si];
            u64 t_max = S0 / 2;
            u64 t_start = (t_max > 500) ? (t_max - 500) : 1;
            for (u64 t = t_start; t <= t_max; t++) {
                u64 ct = S0 - t;
                std::vector<std::pair<int, int>> raw, merged;
                sieve.factor_into((int)t, raw);
                sieve.factor_into((int)ct, raw);
                std::sort(raw.begin(), raw.end());
                for (size_t k = 0; k < raw.size(); ) {
                    int p = raw[k].first, e = 0;
                    while (k < raw.size() && raw[k].first == p) { e += raw[k].second; k++; }
                    if (p >= i) merged.push_back({p, e});
                }
                dfs_divisors(merged, 0, 1ULL, [&](u64 d1) {
                    u64 n = d1 + 1;
                    if (n % S0 != 0) return;
                    u64 D0 = n / S0;
                    if (D0 == 0) return;
                    u64 j = t * D0;
                    if (j <= (u64)i || 2 * j > n) return;
                    i_cands++;
                    if (!verify_triple_ok(n, i, j)) {
                        #pragma omp critical
                        std::printf("COUNTEREXAMPLE (i=%d, Smooth-CRT): n=%llu i=%d j=%llu\n",
                                    i, (unsigned long long)n, i, (unsigned long long)j);
                        i_ce++;
                    }
                });
            }
        }
        total_cands += i_cands;
        total_ce += i_ce;
    }
    auto t1 = std::chrono::steady_clock::now();
    long long ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    std::printf("[Track A3] Targeted Smooth-CRT hunt i=5..%d (S0<=%llu): cands=%llu | ce=%llu | %lld ms\n",
                i_max, (unsigned long long)s0_lim,
                (unsigned long long)total_cands.load(),
                (unsigned long long)total_ce.load(), ms);
}

int main(int argc, char** argv) {
    int a_max = (argc > 1) ? std::atoi(argv[1]) : 23;
    u64 n3_max = (argc > 2) ? std::strtoull(argv[2], nullptr, 10) : 100000000000000ULL; // 10^14
    u64 s0_max4 = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 1000000ULL;        // 10^6
    u64 n4_max = (argc > 4) ? std::strtoull(argv[4], nullptr, 10) : 500000000000ULL;    // 5*10^11

    int spf_lim = (int)std::max<u64>(3ULL * (1ULL << a_max), s0_max4) + 16;
    std::printf("JSP-000569 (Erdos #699) Wave 10 Dual-Track Siege | threads=%d | spf_lim=%d\n",
                omp_get_max_threads(), spf_lim);
    auto t0 = std::chrono::steady_clock::now();
    SPFSieve sieve(spf_lim);
    auto t1 = std::chrono::steady_clock::now();
    std::printf("SPF sieve built in %lld ms.\n",
                (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count());

    run_track_i3(a_max, n3_max, sieve);
    run_track_i4(s0_max4, n4_max, sieve);
    run_track_general_smooth(20, 500000, sieve);

    std::printf("ALL TRACKS COMPLETE.\n");
    return 0;
}
