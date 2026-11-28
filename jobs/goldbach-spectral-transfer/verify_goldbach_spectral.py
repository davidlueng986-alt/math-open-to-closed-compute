#!/usr/bin/env python3
"""
Reproducible verification suite for Binary Goldbach Spectral & Projective-Density
Mark Transfer theorems (GOLDBACH-BINARY / JSP-000008).
"""

import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_up_to(n: int):
    return [p for p in range(2, n + 1) if is_prime(p)]


def factorize(n: int):
    f = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def verify_detH_marks():
    checked = 0
    bad_z2_checks = 0
    for H in [6, 10, 12, 14, 15, 21, 30, 42]:
        for u in range(1, 18):
            if math.gcd(u, H) != 1:
                continue
            for v in range(1, 18):
                if math.gcd(u, v) != 1 or math.gcd(v, H) != 1:
                    continue
                inv_v = pow(v, -1, u)
                c = ((-H) * inv_v) % u
                e = (H + v * c) // u
                assert u * e - v * c == H
                for z1 in range(-5, 6):
                    for z2 in range(-5, 6):
                        if math.gcd(z1, z2) != 1:
                            continue
                        w1 = u * z1 + c * z2
                        w2 = v * z1 + e * z2
                        lhs = (math.gcd(w1, w2) == 1)
                        rhs = (math.gcd(w1, H) == 1)
                        assert lhs == rhs
                        checked += 1
                        for p in factorize(H):
                            if z2 % p == 0:
                                assert w1 % p != 0
                                bad_z2_checks += 1
    return {"detH_mark_checks": checked, "infinity_point_safe_checks": bad_z2_checks}


def verify_projective_fibers():
    primes = primes_up_to(31)
    total_vectors = 0
    for q in primes:
        for z1 in range(q):
            for z2 in range(q):
                if z1 == 0 and z2 == 0:
                    continue
                cnt = 0
                for u in range(q):
                    for c in range(q):
                        if u == 0 and c == 0:
                            continue
                        if (u * z1 + c * z2) % q == 0:
                            cnt += 1
                assert cnt == q - 1
                total_vectors += 1
    return {"primes_tested": len(primes), "nonzero_vectors_tested": total_vectors}


def verify_unit_convolution():
    checks = 0
    for H in [6, 10, 12, 30, 42]:
        f = lambda n: (n * n + 3) % 17 - 8
        g = lambda n: (2 * n + 5) % 13 - 6
        fH = lambda n: f(n) if math.gcd(n, H) == 1 else 0
        gH = lambda n: g(n) if math.gcd(n, H) == 1 else 0
        for n in range(1, 61):
            divs = [d for d in range(1, n + 1) if n % d == 0]
            lhs = sum(f(d) * g(n // d) for d in divs) if math.gcd(n, H) == 1 else 0
            rhs = sum(fH(d) * gH(n // d) for d in divs)
            assert lhs == rhs
            checks += 1
    return {"unit_convolution_checks": checks}


def verify_spectral_asymmetry():
    C2 = 1.0
    for p in primes_up_to(50000):
        if p > 2:
            C2 *= 1.0 - 1.0 / ((p - 1) ** 2)

    results = []
    for N in [30, 60, 120, 210, 1000, 2310, 10000]:
        units = [a for a in range(1, N) if math.gcd(a, N) == 1]
        phi = len(units)
        lam = {a: 0.0 for a in units}
        for p in primes_up_to(N - 1):
            lp = math.log(p)
            pk = p
            while pk < N:
                if pk in lam:
                    lam[pk] = lp
                pk *= p
        R2_star = sum(lam[a] * lam[N - a] for a in units)
        L2_norm = sum(lam[a] ** 2 for a in units)
        E_plus = sum(((lam[a] + lam[N - a]) / 2.0) ** 2 for a in units)
        E_minus = sum(((lam[a] - lam[N - a]) / 2.0) ** 2 for a in units)
        S_princ = sum(lam[a] for a in units)
        E_princ = (S_princ ** 2) / phi
        f_bar = S_princ / phi
        E_plus_np = sum((((lam[a] + lam[N - a]) / 2.0) - f_bar) ** 2 for a in units)

        assert abs((E_plus + E_minus) - L2_norm) < 1e-9
        assert abs((E_plus - E_minus) - R2_star) < 1e-9
        assert abs((E_princ + E_plus_np) - E_plus) < 1e-9

        g_N = N / phi
        S_N = 2.0 * C2
        for p in factorize(N):
            if p > 2:
                S_N *= (p - 1.0) / (p - 2.0)
        ratio = S_N / g_N
        assert 0.0 < ratio < 1.0

        results.append({
            "N": N,
            "phi": phi,
            "R2_star": round(R2_star, 4),
            "E_princ": round(E_princ, 4),
            "E_plus_np_minus_E_minus": round(E_plus_np - E_minus, 4),
            "L2_norm": round(L2_norm, 4),
            "S_N_over_g_N": round(ratio, 6),
        })
    return results


def verify_odd_real_char_obstruction():
    checks = 0
    for q in [3, 7, 11, 19, 23]:
        for k in [2, 4, 6, 10]:
            N = k * q
            for a in range(1, N):
                if math.gcd(a, q) != 1:
                    continue
                b = N - a
                chi_a = 1 if pow(a, (q - 1) // 2, q) == 1 else -1
                chi_b = 1 if pow(b, (q - 1) // 2, q) == 1 else -1
                assert chi_a * chi_b == -1
                checks += 1
    return {"odd_real_char_checks": checks}


def main():
    summary = {
        "status": "PASS",
        "detH_marks": verify_detH_marks(),
        "projective_fibers": verify_projective_fibers(),
        "unit_convolution": verify_unit_convolution(),
        "spectral_asymmetry": verify_spectral_asymmetry(),
        "odd_real_char_obstruction": verify_odd_real_char_obstruction(),
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
