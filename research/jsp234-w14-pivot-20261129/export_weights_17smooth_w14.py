#!/usr/bin/env python3
"""
Wave 14 Exact Rational Weight Exporter for 17-Smooth LCMs (P^+(L) >= 19)
for JSP-000234 (Erdos Problem #273).

1. Computes exact `fractions.Fraction` sums of 1/m over all even 17-smooth m >= 4
   avoiding m == -1 (mod r) for r in F = {3, 5, 7, 11} (plus disjoint shifted-prime
   exceptions m = 4, 6, 10), grouped by g = gcd(m, 12252240) where
   12252240 = 720 * 7 * 11 * 13 * 17.
2. Subtracts ALL verified compositeness witnesses up to M_exc = 10,000,000
   (each certified by an explicit nontrivial divisor 1 < d < m + 1 dividing m + 1).
3. Exports sound exact integer ceiling upper bounds ceil(K * S_ub(g)) with K = 10^12
   for `verify_17smooth_forced46_w14.cpp`.
"""

from fractions import Fraction
import math
import time


def smallest_factor(n: int) -> int:
    if n % 2 == 0:
        return 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return d
    return n


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_power_residues(p: int, k_start: int, M: int) -> dict[int, Fraction]:
    seen = {}
    seq = []
    val = pow(p, k_start, M)
    k = k_start
    while val not in seen:
        seen[val] = len(seq)
        seq.append((k, val))
        val = (val * p) % M
        k += 1
    pre = seen[val]
    period = len(seq) - pre
    cp: dict[int, Fraction] = {}
    for idx in range(pre):
        ki, u = seq[idx]
        cp[u] = cp.get(u, Fraction(0, 1)) + Fraction(1, p ** ki)
    denom = p ** period - 1
    p_per = p ** period
    for idx in range(pre, len(seq)):
        ki, u = seq[idx]
        cp[u] = cp.get(u, Fraction(0, 1)) + Fraction(p_per, (p ** ki) * denom)
    return cp


def convolve_mod(V: dict[int, Fraction], cp: dict[int, Fraction], M: int) -> dict[int, Fraction]:
    if len(cp) == 1:
        (u2, v2), = cp.items()
        if u2 == 1 and v2 == 1:
            return dict(V)
        newV: dict[int, Fraction] = {}
        for u1, v1 in V.items():
            u = (u1 * u2) % M
            newV[u] = newV.get(u, Fraction(0, 1)) + v1 * v2
        return newV
    newV = {}
    for u1, v1 in V.items():
        for u2, v2 in cp.items():
            u = (u1 * u2) % M
            newV[u] = newV.get(u, Fraction(0, 1)) + v1 * v2
    return newV


def exact_total_by_g(primes: list[int], F: list[int], D_base_exps: dict[int, int]) -> dict[int, Fraction]:
    M = 1
    for r in F:
        M *= r
    D_base = 1
    for p, e in D_base_exps.items():
        D_base *= p ** e

    base_primes = sorted(D_base_exps.keys())
    buckets = {}
    for p in base_primes:
        e_max = D_base_exps[p]
        k_min = 1 if p == 2 else 0
        b_list = []
        for a in range(k_min, e_max):
            b_list.append((p ** a, {pow(p, a, M): Fraction(1, p ** a)}))
        b_list.append((p ** e_max, prime_power_residues(p, e_max, M)))
        buckets[p] = b_list

    order_p = [11, 13, 7, 5, 3, 2, 17]
    assert set(order_p) == set(base_primes)

    valid_u = [all(u % r != r - 1 for r in F) for u in range(M)]
    last_p = order_p[-1]
    last_buckets = buckets[last_p]

    res: dict[int, Fraction] = {}

    def rec(idx: int, cur_g: int, cur_V: dict[int, Fraction]) -> None:
        if idx == len(order_p) - 1:
            for pa, cp in last_buckets:
                s = Fraction(0, 1)
                for u1, v1 in cur_V.items():
                    for u2, v2 in cp.items():
                        if valid_u[(u1 * u2) % M]:
                            s += v1 * v2
                res[cur_g * pa] = s
            return
        p = order_p[idx]
        for pa, cp in buckets[p]:
            rec(idx + 1, cur_g * pa, convolve_mod(cur_V, cp, M))

    rec(0, 1, {1 % M: Fraction(1, 1)})

    for r in F:
        if r >= 5:
            m = r - 1
            tmp = m
            for p in primes:
                while tmp % p == 0:
                    tmp //= p
            if tmp == 1:
                g = math.gcd(m, D_base)
                res[g] += Fraction(1, m)
    return res


def generate_smooth_filtered(primes: list[int], F: list[int], M_exc: int) -> list[int]:
    smooth = [1]
    for p in primes:
        ns = []
        for x in smooth:
            v = x
            while v <= M_exc:
                ns.append(v)
                v *= p
        smooth = ns
    return sorted(m for m in smooth if m >= 4 and m % 2 == 0 and all(m % r != r - 1 for r in F))


def export_17smooth_weights(
    filename: str = "weights_17smooth_12252240.txt",
    M_exc: int = 10_000_000,
    K: int = 10 ** 12,
) -> None:
    t0 = time.time()
    primes = [2, 3, 5, 7, 11, 13, 17]
    F = [3, 5, 7, 11]
    D_exps = {2: 4, 3: 2, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1}
    D_base = 720 * 7 * 11 * 13 * 17
    assert D_base == 12_252_240

    tot_g = exact_total_by_g(primes, F, D_exps)
    euler_tot = sum(tot_g.values())
    no46_euler = euler_tot - Fraction(1, 4) - Fraction(1, 6)
    assert no46_euler < 1
    print(f"  Exact F={F} 17-smooth Euler product = {euler_tot.numerator} / {euler_tot.denominator}")
    print(f"    float = {float(euler_tot):.10f}, excluding {{4,6}} = {float(no46_euler):.10f} < 1 [ZERO-WITNESS FORCED {{4,6}}!]")

    cands = generate_smooth_filtered(primes, F, M_exc)
    S_ub = dict(tot_g)
    n_comp = 0
    for m in cands:
        if not is_prime(m + 1):
            d = smallest_factor(m + 1)
            assert 1 < d < m + 1 and (m + 1) % d == 0
            S_ub[math.gcd(m, D_base)] -= Fraction(1, m)
            n_comp += 1

    total_ub = sum(S_ub.values())
    no4_ub = total_ub - Fraction(1, 4)
    print(f"  Witnesses <= {M_exc}: n_comp = {n_comp}, total_ub = {float(total_ub):.10f}, no4_ub = {float(no4_ub):.10f}")

    with open(filename, "w") as f:
        f.write(f"{D_base} {K} {len(S_ub)}\n")
        for g in sorted(S_ub):
            val = S_ub[g]
            assert val >= 0
            cval = (val.numerator * K + val.denominator - 1) // val.denominator
            f.write(f"{g} {cval}\n")

    print(f"[VERIFIED EXACT] Exported {len(S_ub)} buckets to {filename} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    export_17smooth_weights()
