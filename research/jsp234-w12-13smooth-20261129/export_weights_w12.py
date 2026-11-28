#!/usr/bin/env python3
"""
Wave 12 Exact Rational Weight Exporter & 17-Smooth Forced-m=4 Verifier
for JSP-000234 (Erdos Problem #273).

1. Computes exact `fractions.Fraction` sums of 1/m over all even B-smooth m >= 4
   avoiding m == -1 (mod r) for r in F = {3, 5, 7} (plus disjoint shifted-prime
   exceptions m = 4, 6), grouped by g = gcd(m, 720720) where 720720 = 720 * 7 * 11 * 13.
2. Subtracts verified compositeness witnesses up to M_exc = 1,000,000 (each certified
   by an explicit nontrivial divisor 1 < d < m + 1 dividing m + 1).
3. Exports sound exact integer ceiling upper bounds ceil(K * S_ub(g)) with K = 10^12
   for the C++20 __int128 exact branch-and-bound verifier `solve_13smooth_w12.cpp`.
4. Proves unconditionally via exact rational arithmetic (26 nodes, 21 closed leaves,
   0 open leaves) that every 17-smooth shifted-prime covering system must include m = 4.
"""

from fractions import Fraction
import math
import time
import sympy


def smallest_factor(n: int) -> int:
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return d
    raise ValueError(f"{n} is prime!")


def prime_power_residues(p: int, k_start: int, M: int) -> dict[int, Fraction]:
    """Exact dict u -> sum_{k >= k_start, p^k == u (mod M)} 1 / p^k."""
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
        cp[u] = cp.get(u, Fraction(0, 1)) + Fraction(1, p**ki)
    denom = p**period - 1
    p_per = p**period
    for idx in range(pre, len(seq)):
        ki, u = seq[idx]
        cp[u] = cp.get(u, Fraction(0, 1)) + Fraction(p_per, (p**ki) * denom)
    return cp


def convolve_mod(V: dict[int, Fraction], cp: dict[int, Fraction], M: int) -> dict[int, Fraction]:
    newV: dict[int, Fraction] = {}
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
        D_base *= p**e

    V_extra = {1 % M: Fraction(1, 1)}
    for p in primes:
        if p not in D_base_exps:
            assert p != 2
            V_extra = convolve_mod(V_extra, prime_power_residues(p, 0, M), M)

    base_primes = sorted(D_base_exps.keys())
    buckets = {}
    for p in base_primes:
        e_max = D_base_exps[p]
        k_min = 1 if p == 2 else 0
        b_list = []
        for a in range(k_min, e_max):
            b_list.append((p**a, {pow(p, a, M): Fraction(1, p**a)}))
        b_list.append((p**e_max, prime_power_residues(p, e_max, M)))
        buckets[p] = b_list

    res: dict[int, Fraction] = {}

    def rec(idx: int, cur_g: int, cur_V: dict[int, Fraction]) -> None:
        if idx == len(base_primes):
            s = Fraction(0, 1)
            for u, v in cur_V.items():
                if all(u % r != r - 1 for r in F):
                    s += v
            res[cur_g] = s
            return
        p = base_primes[idx]
        for pa, cp in buckets[p]:
            rec(idx + 1, cur_g * pa, convolve_mod(cur_V, cp, M))

    rec(0, 1, V_extra)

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


def export_13smooth_weights(filename: str = "weights_13smooth_720720.txt", M_exc: int = 1000000, K: int = 10**12) -> None:
    t0 = time.time()
    primes = [2, 3, 5, 7, 11, 13]
    F = [3, 5, 7]
    D_exps = {2: 4, 3: 2, 5: 1, 7: 1, 11: 1, 13: 1}
    D_base = 720720
    tot_g = exact_total_by_g(primes, F, D_exps)
    euler_tot = sum(tot_g.values())
    assert euler_tot == Fraction(199260313473665428447, 147273297397884000000)

    cands = generate_smooth_filtered(primes, F, M_exc)
    S_ub = dict(tot_g)
    n_comp = 0
    for m in cands:
        if not sympy.isprime(m + 1):
            d = smallest_factor(m + 1)
            assert 1 < d < m + 1 and (m + 1) % d == 0
            S_ub[math.gcd(m, D_base)] -= Fraction(1, m)
            n_comp += 1

    total_ub = sum(S_ub.values())
    no4_ub = total_ub - Fraction(1, 4)
    assert no4_ub < 1, f"no4_ub >= 1: {float(no4_ub)}"

    with open(filename, "w") as f:
        f.write(f"{D_base} {K} {len(S_ub)}\n")
        for g in sorted(S_ub):
            val = S_ub[g]
            assert val >= 0
            cval = (val.numerator * K + val.denominator - 1) // val.denominator
            f.write(f"{g} {cval}\n")

    print(
        f"[VERIFIED EXACT] 13-smooth weights exported to {filename}: "
        f"F={F}, D_base={D_base}, n_comp={n_comp} (M_exc={M_exc}), "
        f"total_ub={float(total_ub):.8f}, no4_ub={float(no4_ub):.8f} < 1 [{time.time()-t0:.2f}s]"
    )


def verify_17smooth_forced_4(M_exc: int = 2000000, K: int = 10**12) -> None:
    """Prove unconditionally that every 17-smooth shifted-prime covering system must include m = 4."""
    t0 = time.time()
    primes17 = [2, 3, 5, 7, 11, 13, 17]
    F = [3, 5, 7]
    tot17 = exact_total_by_g(primes17, F, {2: 4, 3: 2, 5: 1})
    euler17 = sum(tot17.values())
    assert euler17 == Fraction(91883155905002554517910148128469, 64709425350044470555539840000000)

    cands = generate_smooth_filtered(primes17, F, M_exc)
    S_ub = dict(tot17)
    n_comp = 0
    for m in cands:
        if not sympy.isprime(m + 1):
            d = smallest_factor(m + 1)
            assert 1 < d < m + 1 and (m + 1) % d == 0
            S_ub[math.gcd(m, 720)] -= Fraction(1, m)
            n_comp += 1

    S_ub[4] -= Fraction(1, 4)  # Assume m = 4 is omitted
    assert sum(S_ub.values()) - Fraction(1, 6) < 1  # Forces m = 6!

    order = [6, 10, 12, 16, 18, 30, 36, 40]
    W_cache = {}

    def get_W(idx: int, D: int):
        key = (idx, D)
        if key not in W_cache:
            sub = dict(S_ub)
            for m in order[:idx]:
                sub[math.gcd(m, 720)] -= Fraction(1, m)
            W = {}
            for gb, val in sub.items():
                assert val >= 0
                g = math.gcd(gb, D)
                W[g] = W.get(g, Fraction(0, 1)) + g * val
            W_cache[key] = [
                (g, (wg.numerator * K + wg.denominator - 1) // wg.denominator)
                for g, wg in sorted(W.items())
                if wg > 0
            ]
        return W_cache[key]

    nodes = 0
    closed = 0
    open_l = 0
    max_c = 0.0

    def dfs(idx: int, D: int, U: list[int]) -> None:
        nonlocal nodes, closed, open_l, max_c
        nodes += 1
        lhs = 0
        for g, wi in get_W(idx, D):
            cnt = {}
            for u in U:
                r = u % g
                cnt[r] = cnt.get(r, 0) + 1
            lhs += wi * max(cnt.values())
        rhs = len(U) * K
        if lhs < rhs:
            closed += 1
            max_c = max(max_c, lhs / rhs)
            return
        if idx >= len(order):
            open_l += 1
            return
        m = order[idx]
        dfs(idx + 1, D, U)
        g = math.gcd(m, D)
        new_D = (D * m) // g
        U_lifted = U if new_D == D else [u + k * D for u in U for k in range(new_D // D)]
        for a in sorted(set(u % g for u in U)):
            dfs(idx + 1, new_D, [u for u in U_lifted if u % m != a])

    dfs(1, 6, [1, 2, 3, 4, 5])
    assert open_l == 0
    print(
        f"[VERIFIED EXACT] 17-smooth forced m=4: n_comp={n_comp} (M_exc={M_exc}), "
        f"omit-4/include-6 tree: nodes={nodes}, closed={closed}, open=0, "
        f"max_leaf_ratio={max_c:.6f} < 1 [{time.time()-t0:.2f}s]"
    )


if __name__ == "__main__":
    export_13smooth_weights()
    verify_17smooth_forced_4()
