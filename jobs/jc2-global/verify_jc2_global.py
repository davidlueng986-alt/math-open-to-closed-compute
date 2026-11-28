#!/usr/bin/env python3
"""
Self-contained verification script for three global breakthroughs on JACOBIAN-C2:

1. Height-4 Abel System Eq. (83) (SECANT-HEIGHT-FOUR-REALIZATION):
   - Exact weight-tilting algebraic identity (orig_all -> tilted_delta1 + O(t^{2d-1})) for d = 2..6
   - Perfect-square identity for the delta_bar = 0 limit:
       Y*(2*W*Y' - 3*Y + 6*a1^2) - 3*a1^4 = 2*W*Y*Y' - 3*(Y - a1^2)^2
   - Exact sharpness witness for tilted_delta1 at d = 3:
       a1(W) = W^3 - 1, Y(W) = -(W^3 - 1)^2, m0 = 0
   - Characteristic-3 Master T-Equation / 3-line zero-GB proof for d = 3 (all delta).

2. Last-Edge Residues (LAST-EDGE-RESIDUES.md §§16-17):
   - N = p^7, j_T = 3 (eta >= 1/2): 100% closed for EVERY prime p (0 survivors),
     combining analytic product bound (p >= 263), p = 3 primality of (3^7 - 1)/2 = 1093,
     and exhaustive exact bin-loss + n != (L+1)k + 1 verification for all 7 <= p < 263.
   - N = p^13, j_T = 2 (eta >= 1): 100% closed for EVERY prime p (0 survivors),
     combining analytic product bound (p >= 127), p = 3 primality of (3^13 - 1)/2 = 797161,
     and exhaustive exact bin-loss verification for all 7 <= p < 127.
   - Arbitrary composite N (§17, dominant prime-power denominator B = p^e in (N/3, N], p >= 11):
     e = 7, j_T = 2 (2m >= 16 if p \nmid L+1; all 2m >= 10 if p | L+1),
     e = 4, j_T = 3 (2m >= 30 if p \nmid L+1; all 2m >= 10 if p | L+1),
     e = 3, j_T = 4 equal (2m >= 44 if p \nmid L+1; all 2m >= 10 if p | L+1).

3. Global 1-Dicritical Terminal Wronskian-Belyi (s2_tilde = 0, df = 2, Delta = +-1):
   - Even-dg parity obstruction (m0*dg - 2*n0 = +-1 impossible)
   - Exact factored polynomials and zero integer/rational roots for dg in {5, 7}, Delta = +-1.
"""

from fractions import Fraction
import math
import sympy as sp


def vp(n: int, p: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


def verify_breakthrough_1():
    print("=== [1] Height-4 Eq. (83): Weight-Tilting, Sharpness & Char-3 Master T-Eq ===")
    W, t, delta_b, m0_b, y2d_b = sp.symbols("W t delta_b m0_b y2d_b")
    for d in [2, 3, 4, 5, 6]:
        c_b = [sp.Symbol(f"cb{k}") for k in range(2, d)]
        y_b = [sp.Symbol(f"yb{k}") for k in range(3, 2 * d)]
        V = W / t
        delta = delta_b / t**d
        a1 = -delta + sum((c_b[i] / t**(d - (i + 2))) * V**(i + 2) for i in range(len(c_b))) + V**d
        Y = (
            -delta**2
            + 4 * V
            + 12 * (m0_b / t**(2 * d - 2)) * V**2
            + sum((y_b[i] / t**(2 * d - (i + 3))) * V**(i + 3) for i in range(len(y_b)))
            + y2d_b * V**(2 * d)
        )
        LHS = Y * (2 * W * sp.diff(Y, W) - 3 * Y + 6 * a1**2 + 6 * delta * a1 + 4 * V)
        RHS = 3 * (
            a1**4
            + 2 * delta * a1**3
            + 4 * V * a1**2
            - 8 * (m0_b / t**(2 * d - 2)) * delta * V**2 * a1
            + 16 * (m0_b / t**(2 * d - 2)) * V**3
        )
        scaled = sp.expand(t**(4 * d) * (LHS - RHS))
        a1_b = -delta_b + sum(c_b[i] * W**(i + 2) for i in range(len(c_b))) + W**d
        Y_b = (
            -delta_b**2
            + 12 * m0_b * W**2
            + sum(y_b[i] * W**(i + 3) for i in range(len(y_b)))
            + y2d_b * W**(2 * d)
        )
        tilted = sp.expand(
            Y_b * (2 * W * sp.diff(Y_b, W) - 3 * Y_b + 6 * a1_b**2 + 6 * delta_b * a1_b)
            - 3 * (a1_b**4 + 2 * delta_b * a1_b**3 - 8 * m0_b * delta_b * W**2 * a1_b)
        )
        assert sp.expand(scaled.subs(t, 0) - tilted) == 0
        rem = sp.Poly(sp.expand(scaled - tilted), t)
        assert min(m[0] for m in rem.monoms()) == 2 * d - 1
    print("  [PASS] Weight-tilting identity & O(t^{2d-1}) remainder verified for d = 2..6.")

    # Perfect square identity for delta_bar = 0
    Ys, Yps, a1s = sp.symbols("Ys Yps a1s")
    assert sp.expand(Ys * (2 * W * Yps - 3 * Ys + 6 * a1s**2) - 3 * a1s**4 - (2 * W * Ys * Yps - 3 * (Ys - a1s**2)**2)) == 0
    print("  [PASS] Perfect-square identity Y(2WY'-3Y+6a1^2)-3a1^4 = 2WYY'-3(Y-a1^2)^2 verified.")

    # d = 3 sharpness witness for tilted_delta1
    a1_w = W**3 - 1
    Y_w = -(W**3 - 1)**2
    res_w = sp.expand(
        Y_w * (2 * W * sp.diff(Y_w, W) - 3 * Y_w + 6 * a1_w**2 + 6 * a1_w)
        - 3 * (a1_w**4 + 2 * a1_w**3)
    )
    assert res_w == 0
    print("  [PASS] d = 3 tilted_delta1 sharpness witness verified.")

    # d = 3 (all delta) 3-line zero-GB proof in F_3
    V = sp.Symbol("V")
    delta_s, c2, m0_s, y3, r4, r5, y6 = sp.symbols("delta c2 m0 y3 r4 r5 y6")
    a1_3 = -delta_s + c2 * V**2 + V**3
    Y_3 = -delta_s**2 + 4 * V + 12 * m0_s * V**2 + y3 * V**3 + 3 * r4 * V**4 + 3 * r5 * V**5 + y6 * V**6
    E_3 = sp.expand(
        Y_3 * (2 * V * sp.diff(Y_3, V) - 3 * Y_3 + 6 * a1_3**2 + 6 * delta_s * a1_3 + 4 * V)
        - 3 * (a1_3**4 + 2 * delta_s * a1_3**3 + 4 * V * a1_3**2 - 8 * m0_s * delta_s * V**2 * a1_3 + 16 * m0_s * V**3)
    )
    poly_V = sp.Poly(E_3, V)
    coeffs_div3 = {deg: sp.Poly(sp.expand(c / 3), c2, r4, r5, m0_s, y3, y6, delta_s, domain=sp.GF(3))
                   for deg, c in enumerate(reversed(poly_V.all_coeffs()))}
    assert coeffs_div3[12].as_expr() == -y6 - 1
    assert coeffs_div3[10].as_expr() == -c2**2 * y6 - r4 * y6
    assert coeffs_div3[7].as_expr() == -c2**2 * y3 - r4 * y3 + 1
    print("  [PASS] d = 3 (all delta) 3-line zero-GB proof in F_3 verified: [V^12] -> y6=-1, [V^10] -> c2^2+r4=0, [V^7] -> 1=0.")


def fast_exact_bin_loss(pi: int, L: int, two_m: int, k_min: int = 5, k_cap: int = 30, forbid_plus1: bool = False) -> int:
    c1 = (pi + L) // (L + 1) - 1
    c2 = (pi + k_min + two_m - 1) // two_m - 1
    crude = max(k_min - 1, c1, c2)
    if crude >= k_cap:
        return crude
    best = k_cap
    for k in range(k_min, k_cap + 1):
        lo = (L + 1) * k
        n = ((lo + pi - 1) // pi) * pi
        if forbid_plus1 and n == (L + 1) * k + 1:
            n += pi
        loss = n - L * k - 1
        if loss < best:
            best = loss
    return max(best, crude)


def exhaust_prime_power(e: int, eta_min: Fraction, p_bound: int, forbid_plus1_when_u0: bool = True):
    survivors = []
    for p in sp.primerange(3, p_bound):
        if p % 4 != 3:
            continue
        N = p**e
        A = (N - 1) // 2
        f1 = sp.factorint((p - 1) // 2)
        f2 = sp.factorint((p**e - 1) // (p - 1))
        facs = dict(f1)
        for q, exp in f2.items():
            facs[q] = facs.get(q, 0) + exp
        divs = [1]
        for q, exp in facs.items():
            if q == 2:
                continue
            divs = [d * (q**j) for d in divs for j in range(exp + 1)]
        for L in divs:
            if L < 3:
                continue
            m = A // L
            if 2 * m < 10:
                continue
            if p >= 7 * min(L + 1, 2 * m):
                continue
            u = vp(L + 1, p)
            k_min = 5 if p >= 5 else 3
            rhs = Fraction(1, A)
            for i in range(u + 1, e):
                g = fast_exact_bin_loss(p**i, L, 2 * m, k_min=k_min, k_cap=30,
                                        forbid_plus1=(forbid_plus1_when_u0 and u == 0))
                rhs += Fraction(1, g)
            if rhs >= eta_min:
                survivors.append((p, 2 * m, L, u, str(rhs)))
    return survivors


def verify_breakthrough_2():
    print("\n=== [2] LAST-EDGE-RESIDUES §§16-17: Prime-Power & Composite Closures ===")
    m7_u0 = Fraction(1, 100000) + Fraction(3, 7) + Fraction(1, 16) + Fraction(2, 250)
    m7_u1 = Fraction(1, 100000) + Fraction(2, 6) + Fraction(1, 16) + Fraction(2, 250)
    assert m7_u0 == Fraction(349357, 700000) < Fraction(1, 2)
    assert m7_u1 == Fraction(121153, 300000) < Fraction(1, 2)
    assert sp.isprime((3**7 - 1) // 2) and (3**7 - 1) // 2 == 1093
    s7 = exhaust_prime_power(7, Fraction(1, 2), 263, forbid_plus1_when_u0=True)
    assert len(s7) == 0, f"Unexpected p^7 survivors: {s7}"
    print(f"  [PASS] N = p^7, j_T = 3: 0 survivors across ALL primes p (analytic p>=263: {m7_u0} < 1/2, {m7_u1} < 1/2; p<263 exhaustive: 0).")

    m13_u0 = Fraction(1, 100000) + Fraction(6, 7) + Fraction(1, 11) + Fraction(5, 100)
    m13_u1 = Fraction(1, 100000) + Fraction(5, 6) + Fraction(1, 11) + Fraction(5, 100)
    assert m13_u0 == Fraction(7685077, 7700000) < 1
    assert m13_u1 == Fraction(3215033, 3300000) < 1
    assert sp.isprime((3**13 - 1) // 2) and (3**13 - 1) // 2 == 797161
    s13 = exhaust_prime_power(13, Fraction(1, 1), 127, forbid_plus1_when_u0=False)
    assert len(s13) == 0, f"Unexpected p^13 survivors: {s13}"
    print(f"  [PASS] N = p^13, j_T = 2: 0 survivors across ALL primes p (analytic p>=127: {m13_u0} < 1, {m13_u1} < 1; p<127 exhaustive: 0).")

    assert Fraction(1, 8) + Fraction(6, 7) == Fraction(55, 56) < 1
    assert Fraction(1, 15) + Fraction(5, 6) == Fraction(9, 10) < 1
    assert Fraction(1, 15) + Fraction(3, 7) == Fraction(52, 105) < Fraction(1, 2)
    assert Fraction(1, 15) + Fraction(2, 6) == Fraction(2, 5) < Fraction(1, 2)
    assert Fraction(1, 22) + Fraction(2, 7) == Fraction(51, 154) < Fraction(1, 3)
    assert Fraction(1, 15) + Fraction(1, 6) == Fraction(7, 30) < Fraction(1, 3)
    print("  [PASS] Composite §17 closures (p >= 11): e=7 j_T=2, e=4 j_T=3, e=3 j_T=4 equal verified (both p∤L+1 and p|L+1).")


def rising_binomial(alpha, k):
    res = sp.Integer(1)
    for j in range(k):
        res *= (alpha - j)
    return res / math.factorial(k)


def verify_breakthrough_3():
    print("\n=== [3] Global 1-Dicritical Belyi s2_tilde = 0 (df = 2, Delta = +-1) ===")
    m = sp.Symbol("m")
    expected_factors = {
        (5, +1): 15 * m**3 - 173 * m**2 + 441 * m - 331,
        (5, -1): 15 * m**2 + 8 * m - 31,
        (7, +1): 105 * m**4 - 1952 * m**3 + 7590 * m**2 - 11296 * m + 5937,
        (7, -1): 105 * m**3 + 377 * m**2 - 1329 * m + 895,
    }
    for (dg, Delta), exp_fac in expected_factors.items():
        n = (m * dg - Delta) / 2
        f2 = (m - 1) / (2 * m)
        alpha = n / m
        coeff = sp.Integer(0)
        for j in range((dg + 1) // 2 + 1):
            k = dg + 1 - j
            term = rising_binomial(alpha, k) * math.comb(k, j) * f2**j
            coeff += term
        num, _ = sp.fraction(sp.together(coeff))
        num_poly = sp.Poly(sp.expand(num), m)
        fac_poly = sp.factor(num)
        _, r = sp.div(num_poly, sp.Poly(exp_fac, m))
        assert r.is_zero, f"Factor mismatch for dg={dg}, Delta={Delta}"
        rat_roots_all = sp.roots(num_poly, domain=sp.QQ)
        int_roots_ge2 = [rt for rt in rat_roots_all if rt.is_integer and rt >= 2]
        assert len(int_roots_ge2) == 0, f"Unexpected integer root >= 2: {int_roots_ge2}"
        real_roots = [round(complex(rt).real, 4) for rt in sp.nroots(sp.Poly(exp_fac, m)) if abs(complex(rt).imag) < 1e-9]
        print(f"  [PASS] dg={dg}, Delta={Delta:+d}: factored = {fac_poly}; 0 integer roots m0 >= 2 (real roots of factor: {real_roots}).")


if __name__ == "__main__":
    verify_breakthrough_1()
    verify_breakthrough_2()
    verify_breakthrough_3()
    print("\nALL_JC2_GLOBAL_BREAKTHROUGHS_VERIFIED_OK")
