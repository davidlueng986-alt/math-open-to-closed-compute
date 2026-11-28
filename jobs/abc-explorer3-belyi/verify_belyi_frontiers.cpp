#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

vector<int> sieve_primes(int limit) {
    vector<bool> is_p(limit + 1, true);
    is_p[0] = is_p[1] = false;
    for (int i = 2; (long long)i * i <= limit; ++i)
        if (is_p[i])
            for (int j = i * i; j <= limit; j += i) is_p[j] = false;
    vector<int> ps;
    for (int i = 2; i <= limit; ++i) if (is_p[i]) ps.push_back(i);
    return ps;
}

inline u64 addmod(u64 a, u64 b, u64 m) { u64 r = a + b; return r >= m ? r - m : r; }
inline u64 submod(u64 a, u64 b, u64 m) { return a >= b ? a - b : a + m - b; }
inline u64 mulmod(u64 a, u64 b, u64 m) { return (u128)a * b % m; }

u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

u64 invmod_p2(u64 a, u64 p) {
    u64 inv_p = powmod(a % p, p - 2, p);
    u64 m = p * p;
    u64 t = submod(2 % m, mulmod(a % m, inv_p, m), m);
    return mulmod(inv_p, t, m);
}

struct QMod { u64 re, im; };

QMod qmul(QMod x, QMod y, u64 D, u64 m) {
    u64 re = submod(mulmod(x.re, y.re, m), mulmod(D % m, mulmod(x.im, y.im, m), m), m);
    u64 im = addmod(mulmod(x.re, y.im, m), mulmod(x.im, y.re, m), m);
    return {re, im};
}

QMod qpow(QMod x, u64 e, u64 D, u64 m) {
    QMod r = {1 % m, 0};
    while (e) {
        if (e & 1) r = qmul(r, x, D, m);
        x = qmul(x, x, D, m);
        e >>= 1;
    }
    return r;
}

int chi_neg2(u64 p) {
    u64 r = p % 8;
    return (r == 1 || r == 3) ? 1 : -1;
}

void verify_wieferich_sylow_123(const vector<int>& primes, int limit) {
    int divisors = 0, repeated = 0, mismatches = 0;
    for (int p_int : primes) {
        if (p_int < 5 || p_int > limit) continue;
        u64 p = p_int;
        u64 y = submod(p, powmod(3, p - 2, p), p);
        int chi = chi_neg2(p);
        u64 order_bound = (chi == 1) ? (p - 1) : (p + 1);
        int v2 = __builtin_ctzll(order_bound);
        int hit_j = -1;
        for (int j = 0; j < v2; ++j) {
            if (y == 0) { hit_j = j; break; }
            y = submod(mulmod(2, mulmod(y, y, p), p), 1, p);
        }
        if (hit_j != -1) {
            divisors++;
            u64 m = p * p;
            u64 y2 = submod(m, invmod_p2(3, p), m);
            for (int j = 0; j < hit_j; ++j)
                y2 = submod(mulmod(2, mulmod(y2, y2, m), m), 1, m);
            bool direct_rep = (y2 == 0);

            u64 L = order_bound >> (hit_j + 1);
            QMod alpha = {m - 1, 2};
            QMod lhs = qpow(alpha, order_bound, 2, m);
            u64 cj2 = powmod(9, 1ULL << hit_j, m);
            u64 u = submod(m, cj2, m);
            u64 rhs_re = powmod(u, L, m);
            bool wief_rep = (lhs.re == rhs_re && lhs.im == 0);
            if (direct_rep != wief_rep) mismatches++;
            if (direct_rep) repeated++;
        }
    }
    cout << "wieferich_sylow_123 limit=" << limit
         << " divisors=" << divisors << " repeated=" << repeated
         << " equivalence_mismatches=" << mismatches << "\n";
}

void scan_chebyshev_T3_123(const vector<int>& primes, int limit) {
    int divisors = 0, repeated = 0;
    for (int p_int : primes) {
        if (p_int < 5 || p_int > limit) continue;
        u64 p = p_int;
        int chi = chi_neg2(p);
        u64 ord = (chi == 1) ? (p - 1) : (p + 1);
        int v3 = 0;
        u64 tmp = ord;
        while (tmp % 3 == 0) { tmp /= 3; v3++; }
        if (v3 == 0) continue;
        u64 inv3 = powmod(3, p - 2, p);
        u64 inv2 = (p + 1) / 2;
        u64 y = inv3;
        u64 t1 = inv2, t2 = p - inv2;
        int hit_j = -1, which = 0;
        for (int j = 0; j < v3; ++j) {
            if (y == t1) { hit_j = j; which = 1; break; }
            if (y == t2) { hit_j = j; which = 2; break; }
            u64 y3 = mulmod(y, mulmod(y, y, p), p);
            y = submod(mulmod(4, y3, p), mulmod(3, y, p), p);
        }
        if (hit_j != -1) {
            divisors++;
            u64 m = p * p;
            u64 y2 = invmod_p2(3, p);
            for (int j = 0; j < hit_j; ++j) {
                u64 y3 = mulmod(y2, mulmod(y2, y2, m), m);
                y2 = submod(mulmod(4, y3, m), mulmod(3, y2, m), m);
            }
            u64 inv2_m = (m + 1) / 2;
            u64 target = (which == 1) ? inv2_m : (m - inv2_m);
            if (y2 == target) repeated++;
        }
    }
    cout << "chebyshev_T3_123 limit=" << limit
         << " divisors=" << divisors << " repeated=" << repeated << "\n";
}

void scan_superattracting_123(const vector<int>& primes, int limit) {
    auto step = [](u64 x, u64 m) -> u64 {
        u64 x2 = mulmod(x, x, m);
        u64 t = submod(3 % m, addmod(x, x, m), m);
        return mulmod(x2, t, m);
    };
    int divisors = 0, repeated = 0;
    for (int p_int : primes) {
        if (p_int < 5 || p_int > limit) continue;
        u64 p = p_int;
        u64 x0 = powmod(3, p - 2, p);
        u64 inv2 = (p + 1) / 2;
        u64 t1 = mulmod(3, inv2, p);
        u64 t2 = p - inv2;
        u64 slow = step(x0, p), fast = step(step(x0, p), p);
        while (slow != fast) {
            slow = step(slow, p);
            fast = step(step(fast, p), p);
        }
        int mu = 0;
        slow = x0;
        while (slow != fast) { slow = step(slow, p); fast = step(fast, p); mu++; }
        int lam = 1;
        fast = step(slow, p);
        while (slow != fast) { fast = step(fast, p); lam++; }
        int total = mu + lam;
        u64 x = x0;
        int hit_j = -1, which = 0;
        for (int j = 0; j < total; ++j) {
            if (x == t1) { hit_j = j; which = 1; break; }
            if (x == t2) { hit_j = j; which = 2; break; }
            x = step(x, p);
        }
        if (hit_j != -1) {
            divisors++;
            u64 m = p * p;
            u64 x2 = invmod_p2(3, p);
            for (int j = 0; j < hit_j; ++j) x2 = step(x2, m);
            u64 inv2_m = (m + 1) / 2;
            u64 tm = (which == 1) ? mulmod(3, inv2_m, m) : (m - inv2_m);
            if (x2 == tm) repeated++;
        }
    }
    cout << "superattracting_123 limit=" << limit
         << " divisors=" << divisors << " repeated=" << repeated << "\n";
}

int main() {
    auto primes = sieve_primes(5000000);
    verify_wieferich_sylow_123(primes, 5000000);
    scan_chebyshev_T3_123(primes, 5000000);
    scan_superattracting_123(primes, 100000);
    return 0;
}
