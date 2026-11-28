#!/usr/bin/env python3
"""
Wave 11 Exact Rational Verification for JSP-000234 (Erdos Problem #273):
  1. Unconditional 5-smooth closure (6 compositeness witnesses).
  2. Unconditional 7-smooth closure (15-node exact rational tree).
  3. Unconditional 11-smooth closure (P^+(L) >= 13) via exact per-g (g | 720)
     mod-3 Euler product (3773/2592) minus 243 verified compositeness witnesses
     (m <= 20,000) and exact rational branch-and-bound (0 open leaves).
  4. Unconditional 13-smooth forced m=4 theorem: sum_{m 13-smooth, m>=6, m+1 prime} 1/m < 1
     via exact mod-3 Euler product (49049/31104) minus 908 verified compositeness witnesses.

All arithmetic is performed using exact python `fractions.Fraction` (zero floating-point
error in any proof step).
"""

import math
import time
from fractions import Fraction
import sympy


def smallest_factor(n: int) -> int:
    """Return a non-trivial divisor d of composite n (1 < d < n)."""
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return d
    raise ValueError(f"{n} is prime!")


def exact_total_by_g720(primes: list[int]) -> dict[int, Fraction]:
    """
    Exact rational sum of 1/m over ALL even B-smooth m >= 4 with m != 2 (mod 3),
    grouped by g = gcd(m, 720).
    Uses exact identity: for 3 \nmid m, 1_{m != 2 mod 3} = (1 + chi_3(m)) / 2.
    Note that m = 2 satisfies 2 == 2 (mod 3), so m = 2 is excluded automatically.
    """
    res: dict[int, Fraction] = {}
    extra_g0 = Fraction(1, 1)
    extra_chi = Fraction(1, 1)
    for p in primes:
        if p > 5:
            extra_g0 *= Fraction(p, p - 1)
            c3 = 1 if p % 3 == 1 else -1
            extra_chi *= Fraction(p, p - c3)
    for a in range(1, 5):
        f2 = Fraction(1, 2**a) if a < 4 else Fraction(1, 2**3)
        c2 = Fraction((-1) ** a, 2**a) if a < 4 else Fraction(1, 24)
        for b in range(0, 3):
            f3 = Fraction(1, 3**b) if b < 2 else Fraction(1, 6)
            for c in range(0, 2):
                f5 = Fraction(1, 1) if c == 0 else Fraction(1, 4)
                c5 = Fraction(1, 1) if c == 0 else Fraction(-1, 6)
                g = (2**a) * (3**b) * (5**c)
                if b >= 1:
                    val = f2 * f3 * f5 * extra_g0
                else:
                    val = Fraction(1, 2) * (f2 * f5 * extra_g0 + c2 * c5 * extra_chi)
                res[g] = val
    return res


def generate_smooth_even_mod3(primes: list[int], M_exc: int) -> list[int]:
    smooth = [1]
    for p in primes:
        ns = []
        for x in smooth:
            v = x
            while v <= M_exc:
                ns.append(v)
                v *= p
        smooth = ns
    return sorted(m for m in smooth if m >= 4 and m % 2 == 0 and m % 3 != 2)


def verify_exact_tree(
    name: str,
    primes: list[int],
    M_exc: int,
    order: list[int],
    expected_euler: Fraction,
) -> dict:
    t0 = time.time()
    tot_g = exact_total_by_g720(primes)
    assert sum(tot_g.values()) == expected_euler, (
        f"Euler sum mismatch: {sum(tot_g.values())} != {expected_euler}"
    )

    even_m3 = generate_smooth_even_mod3(primes, M_exc)
    S_ub_720 = dict(tot_g)
    comp_witnesses = []
    for m in even_m3:
        if not sympy.isprime(m + 1):
            d = smallest_factor(m + 1)
            assert 1 < d < m + 1 and (m + 1) % d == 0
            S_ub_720[math.gcd(m, 720)] -= Fraction(1, m)
            comp_witnesses.append((m, d, (m + 1) // d))

    total_ub = sum(S_ub_720.values())
    no4_ub = total_ub - Fraction(1, 4)
    assert no4_ub < 1, f"{name}: without m=4 sum {float(no4_ub):.6f} >= 1"

    common_den = 1
    for v in S_ub_720.values():
        common_den = math.lcm(common_den, v.denominator)
    for m in order:
        common_den = math.lcm(common_den, m)

    W_cache: dict[tuple[int, int], list[tuple[int, int]]] = {}

    def get_W_int(idx: int, D: int) -> list[tuple[int, int]]:
        key = (idx, D)
        if key not in W_cache:
            sub = dict(S_ub_720)
            for m in order[:idx]:
                sub[math.gcd(m, 720)] -= Fraction(1, m)
            W: dict[int, Fraction] = {}
            for g720, val in sub.items():
                assert val >= 0
                g = math.gcd(g720, D)
                W[g] = W.get(g, Fraction(0, 1)) + g * val
            W_cache[key] = [(g, int(wg * common_den)) for g, wg in sorted(W.items())]
            for g, wi in W_cache[key]:
                assert Fraction(wi, common_den) == W[g]
        return W_cache[key]

    def is_closed_exact(U: list[int], idx: int, D: int) -> tuple[bool, Fraction]:
        nU = len(U)
        assert nU > 0
        lhs_int = 0
        for g, wi in get_W_int(idx, D):
            cnt: dict[int, int] = {}
            for u in U:
                r = u % g
                cnt[r] = cnt.get(r, 0) + 1
            lhs_int += wi * max(cnt.values())
        rhs_int = nU * common_den
        return (lhs_int < rhs_int), Fraction(lhs_int, rhs_int)

    nodes = 0
    closed = 0
    open_leaves = 0
    max_depth = 0
    worst_closed_ratio = Fraction(0, 1)

    def dfs(idx: int, D: int, U: list[int]) -> None:
        nonlocal nodes, closed, open_leaves, max_depth, worst_closed_ratio
        nodes += 1
        if idx > max_depth:
            max_depth = idx
        ok, ratio = is_closed_exact(U, idx, D)
        if ok:
            closed += 1
            if ratio > worst_closed_ratio:
                worst_closed_ratio = ratio
            return
        if idx >= len(order):
            open_leaves += 1
            return
        m = order[idx]
        dfs(idx + 1, D, U)
        g = math.gcd(m, D)
        new_D = (D * m) // g
        U_lifted = U if new_D == D else [u + k * D for u in U for k in range(new_D // D)]
        for a in sorted(set(u % g for u in U)):
            dfs(idx + 1, new_D, [u for u in U_lifted if u % m != a])

    dfs(1, 4, [1, 2, 3])
    dt = time.time() - t0
    assert open_leaves == 0, f"{name}: FAILED with {open_leaves} open leaves!"
    print(
        f"[VERIFIED EXACT] {name}: Euler={expected_euler}, #comp_witnesses={len(comp_witnesses)} "
        f"(M_exc={M_exc}), no4_ub={float(no4_ub):.6f} < 1, nodes={nodes}, closed_leaves={closed}, "
        f"open=0, max_depth={max_depth}, max_leaf_ratio={float(worst_closed_ratio):.6f} < 1 [{dt:.2f}s]"
    )
    return {
        "name": name,
        "euler": expected_euler,
        "num_witnesses": len(comp_witnesses),
        "no4_ub": no4_ub,
        "nodes": nodes,
        "closed": closed,
        "max_depth": max_depth,
        "max_leaf_ratio": worst_closed_ratio,
    }


def verify_13smooth_forced_4() -> None:
    primes13 = [2, 3, 5, 7, 11, 13]
    tot_g = exact_total_by_g720(primes13)
    euler13 = sum(tot_g.values())
    assert euler13 == Fraction(49049, 31104)
    even_m3 = generate_smooth_even_mod3(primes13, 200000)
    cur = euler13 - Fraction(1, 4)
    n_w = 0
    max_m = 0
    for m in even_m3:
        if not sympy.isprime(m + 1):
            d = smallest_factor(m + 1)
            assert 1 < d < m + 1 and (m + 1) % d == 0
            cur -= Fraction(1, m)
            n_w += 1
            max_m = m
            if cur < 1:
                break
    assert cur < 1
    print(
        f"[VERIFIED EXACT] 13-smooth forced m=4: Euler={euler13}, "
        f"sum(m>=6, m+1 prime) <= {float(cur):.6f} < 1 using {n_w} composite witnesses (max m={max_m})"
    )


if __name__ == "__main__":
    print("=== Wave 11 Exact Rational Smooth-LCM Verification (JSP-000234 / Erdos #273) ===")
    e5 = sum(exact_total_by_g720([2, 3, 5]).values())
    assert e5 == Fraction(10, 9)
    w5 = [24, 48, 54, 64, 90, 120]
    s5 = e5 - sum(Fraction(1, m) for m in w5)
    for m in w5:
        d = smallest_factor(m + 1)
        assert 1 < d < m + 1 and (m + 1) % d == 0
    assert s5 < 1
    print(f"[VERIFIED EXACT] 5-smooth closure: Euler={e5}, after 6 witnesses = {s5} ({float(s5):.6f}) < 1")

    verify_exact_tree(
        "7-smooth closure",
        [2, 3, 5, 7],
        M_exc=1000,
        order=[4, 6, 10, 12, 16, 18],
        expected_euler=Fraction(35, 27),
    )

    verify_exact_tree(
        "11-smooth closure (P^+(L) >= 13)",
        [2, 3, 5, 7, 11],
        M_exc=20000,
        order=[4, 6, 10, 12, 16, 18, 30, 36, 40],
        expected_euler=Fraction(3773, 2592),
    )

    verify_13smooth_forced_4()
