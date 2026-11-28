#!/usr/bin/env python3
"""
Exact symbolic verification for the Noncommutative / Moyal / Char-p lens on JC_2:
1. Exact Poisson-Jacobian homotopy identity {G*P_x, Q} + {P, G*Q_x} = G_x*{P,Q} + G*d_x({P,Q}).
2. Formal Moyal quantization & exact Hamiltonian gauge reduction for tame automorphisms.
3. Exact 2-dicritical Moyal obstruction B_3(x^(au)y^(av), x^(bu)y^(bv)) factorization.
4. Characteristic-p Weyl algebra A_1(F_p) center and commutator-power verification for p = 3, 5, 7.
"""
from math import comb, factorial as mfact
import sympy as sp
from sympy import symbols, diff, expand, integrate, Poly, Rational, factorial, binomial

x, y, h = symbols('x y h')

def poisson(f, g):
    return expand(diff(f, x) * diff(g, y) - diff(f, y) * diff(g, x))

def star_prod(f, g, max_n=12):
    res = 0
    for n in range(max_n + 1):
        s = 0
        for k in range(n + 1):
            t1 = diff(f, x, n - k, y, k)
            if t1 == 0:
                continue
            t2 = diff(g, x, k, y, n - k)
            if t2 == 0:
                continue
            s += ((-1)**k) * binomial(n, k) * t1 * t2
        if s != 0:
            res += Rational(1, (2**n) * factorial(n)) * h**n * s
    return expand(res)

def moyal_bracket(f, g, max_n=12):
    return expand(star_prod(f, g, max_n) - star_prod(g, f, max_n))

def verify_homotopy_and_moyal():
    u = x + y**2
    v = expand(y + u**2)
    w = expand(u + v**2)
    P, Q = w, v
    assert poisson(P, Q) == 1

    G = 3*x**3*y - 2*x*y**2 + 5*y**3 - 7*x + 11
    lhs_x = expand(poisson(G * diff(P, x), Q) + poisson(P, G * diff(Q, x)))
    lhs_y = expand(poisson(G * diff(P, y), Q) + poisson(P, G * diff(Q, y)))
    assert lhs_x == expand(diff(G, x))
    assert lhs_y == expand(diff(G, y))

    H = x**2*y**2 + 4*x*y - 3*x**3 + y
    assert expand(poisson(poisson(P, H), Q) + poisson(P, poisson(Q, H))) == 0

    u_hat = x + y**2
    v_hat = expand(y + star_prod(u_hat, u_hat, 6))
    w_hat = expand(u_hat + star_prod(v_hat, v_hat, 10))
    assert moyal_bracket(w_hat, v_hat, 12) == h
    assert expand(w_hat.subs(h, 0) - P) == 0
    assert expand(v_hat.subs(h, 0) - Q) == 0

    mb_raw = moyal_bracket(P, Q, 10)
    R2 = -Poly(mb_raw, h).nth(3)
    assert R2 == 2
    G2 = integrate(R2, x)
    P2_canon = expand(G2 * diff(P, x))
    Q2_canon = expand(G2 * diff(Q, x))
    assert expand(poisson(P2_canon, Q) + poisson(P, Q2_canon) + Poly(mb_raw, h).nth(3)) == 0

    u2 = x + y**3
    v2 = expand(y + u2**3)
    assert poisson(u2, v2) == 1
    u2_hat = x + y**3
    u2_sq = star_prod(u2_hat, u2_hat, 6)
    u2_cu = star_prod(u2_sq, u2_hat, 8)
    v2_hat = expand(y + u2_cu)
    assert moyal_bracket(u2_hat, v2_hat, 12) == h
    assert expand(v2_hat.subs(h, 0) - v2) == 0
    print("[PASS] Homotopy identity, gauge kernel, and exact polynomial Moyal quantization verified.")

def verify_2dicritical_B3():
    a, b, u, v = symbols('a b u v', integer=True)
    def ff(n, k):
        r = 1
        for i in range(k):
            r *= (n - i)
        return r
    total = 0
    for k in range(4):
        total += ((-1)**k) * binomial(3, k) * ff(a*u, 3-k) * ff(a*v, k) * ff(b*u, k) * ff(b*v, 3-k)
    expected = 2 * a * b * u * v * (a - b) * (u - v) * (a*u + a*v + b*u + b*v - 3)
    assert expand(total - expected) == 0
    print("[PASS] Exact 2-dicritical B_3 factorization verified.")

def verify_char_p_weyl():
    for p in [3, 5, 7]:
        def mul_weyl(A, B):
            res = {}
            for (a, b), ca in A.items():
                for (c, d), cb in B.items():
                    prod_c = (ca * cb) % p
                    if prod_c == 0:
                        continue
                    for r in range(min(b, c) + 1):
                        mult = (mfact(r) * comb(b, r) * comb(c, r)) % p
                        if mult == 0:
                            continue
                        key = (a + c - r, b + d - r)
                        res[key] = (res.get(key, 0) + prod_c * mult) % p
            return {k: v for k, v in res.items() if v % p != 0}

        def sub_weyl(A, B):
            res = dict(A)
            for k, v in B.items():
                res[k] = (res.get(k, 0) - v) % p
            return {k: v for k, v in res.items() if v % p != 0}

        def pow_weyl(A, e):
            res = {(0, 0): 1}
            base = dict(A)
            while e > 0:
                if e & 1:
                    res = mul_weyl(res, base)
                base = mul_weyl(base, base)
                e >>= 1
            return res

        X = {(1, 0): 1}
        Y = {(0, 1): 1}
        ONE = {(0, 0): 1}
        assert sub_weyl(mul_weyl(Y, X), mul_weyl(X, Y)) == ONE

        Xp = pow_weyl(X, p)
        Yp = pow_weyl(Y, p)
        assert sub_weyl(mul_weyl(Y, Xp), mul_weyl(Xp, Y)) == {}
        assert sub_weyl(mul_weyl(Yp, X), mul_weyl(X, Yp)) == {}

        P_frob = {(1, 0): 1, (p, 0): 1}
        Q_frob = {(0, 1): 1}
        assert sub_weyl(mul_weyl(Q_frob, P_frob), mul_weyl(P_frob, Q_frob)) == ONE
        P_frob_p = pow_weyl(P_frob, p)
        assert P_frob_p == {(p, 0): 1, (p*p, 0): 1}
        assert sub_weyl(mul_weyl(Y, P_frob_p), mul_weyl(P_frob_p, Y)) == {}

        P_tame = {(1, 0): 1, (0, 2): 1}
        P_tame_sq = mul_weyl(P_tame, P_tame)
        Q_tame = dict(P_tame_sq)
        Q_tame[(0, 1)] = (Q_tame.get((0, 1), 0) + 1) % p
        Q_tame = {k: v for k, v in Q_tame.items() if v != 0}
        assert sub_weyl(mul_weyl(Q_tame, P_tame), mul_weyl(P_tame, Q_tame)) == ONE
        Pt_p = pow_weyl(P_tame, p)
        for (i, j) in Pt_p:
            assert i % p == 0 and j % p == 0
            assert (i // p) + (j // p) <= 2
    print("[PASS] Characteristic-p Weyl algebra A_1(F_p) center, Frobenius lift, and degree bound verified for p=3,5,7.")

if __name__ == "__main__":
    verify_homotopy_and_moyal()
    verify_2dicritical_B3()
    verify_char_p_weyl()
    print("ALL CHECKS PASSED.")
