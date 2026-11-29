#!/usr/bin/env python3
"""
Wave 17 (JC2 Q* Push): Exact Symbolic Verification for Monic (6, 14) & General Monic (6, 2e).
ZERO floating-point arithmetic. All checks performed over exact Q / Z / F_2 in SymPy.
"""

import sympy as sp


def binom_rat(r, k):
    res = sp.Rational(1)
    for m in range(k):
        res *= (r - m) / (m + 1)
    return res


def g_adic_poly_div(poly_x, g_poly, x):
    rem = sp.Poly(sp.expand(poly_x), x)
    gP = sp.Poly(g_poly, x)
    coeffs = []
    while not rem.is_zero:
        q, r = sp.div(rem, gP)
        coeffs.append(r.as_expr())
        rem = q
    return coeffs


def test_1_exact_levels_614():
    print("=== [Test 1] Exact g_P-adic Levels 1, 2, 3 of P^(7/3) vs Laurent series in 1/x ===")
    x, a, t = sp.symbols("x a t")
    a1, b1, a0, b0 = sp.symbols("a1 b1 a0 b0")
    g = x**2 + a
    A1 = a1 * x + b1
    A0 = a0 * x + b0
    P = sp.expand(g**3 + A1 * g + A0)
    P_t = sp.expand(P.subs(x, 1 / t) * t**6)

    # Direct g-adic computation
    r_levels = {1: sp.Integer(0), 2: sp.Integer(0), 3: sp.Integer(0)}
    for i in range(0, 10):
        for j in range(0, 6):
            if 3 * i + 5 * j > 21:
                continue
            p = 7 - 2 * i - 3 * j
            if p >= 0:
                continue
            c = binom_rat(sp.Rational(7, 3), i + j) * sp.binomial(i + j, i)
            if c == 0:
                continue
            dm = g_adic_poly_div(A1**i * A0**j, g, x)
            for L in [1, 2, 3]:
                m = -L - p
                if 0 <= m < len(dm):
                    r_levels[L] = sp.expand(r_levels[L] + c * dm[m])

    # Laurent series check
    s = sp.series(P_t ** sp.Rational(7, 3), t, 0, 14 + 7).removeO()
    cs = [sp.expand(s.coeff(t, 14 + k)) for k in range(1, 7)]
    r1_chk = sp.expand(cs[0] * x + cs[1])
    r2_chk = sp.expand((cs[2] + a * cs[0]) * x + (cs[3] + a * cs[1]))
    r3_chk = sp.expand((cs[4] + 2 * a * cs[2] + a**2 * cs[0]) * x + (cs[5] + 2 * a * cs[3] + a**2 * cs[1]))

    assert sp.expand(r_levels[1] - r1_chk) == 0, "Level 1 mismatch!"
    assert sp.expand(r_levels[2] - r2_chk) == 0, "Level 2 mismatch!"
    assert sp.expand(r_levels[3] - r3_chk) == 0, "Level 3 mismatch!"
    print("  PASS: Level 1, Level 2, Level 3 exact match (diff = 0).")


def test_2_split_root_614_and_critical_boundary():
    print("\n=== [Test 2] Split-Root Valuation & Critical Boundary for Monic (6, 14) ===")
    v, u = sp.symbols("v u")
    # F1^(7)(v, u) = (14/27)*v*u^2 - (7/243)*v^4
    # F2^(7)(v, u) = (14/81)*u^3 - (28/243)*v^3*u
    F1 = sp.Rational(14, 27) * v * u**2 - sp.Rational(7, 243) * v**4
    F2 = sp.Rational(14, 81) * u**3 - sp.Rational(28, 243) * v**3 * u
    assert sp.expand(F1 - sp.Rational(7, 243) * v * (18 * u**2 - v**3)) == 0
    assert sp.expand(F2 - sp.Rational(14, 243) * u * (3 * u**2 - 2 * v**3)) == 0

    # Linear combination eliminating v^3 and u^2:
    # 2 * (18*u^2 - v^3) - (3*u^2 - 2*v^3) = 33*u^2
    elim_u = sp.expand(2 * (18 * u**2 - v**3) - (3 * u**2 - 2 * v**3))
    # 6 * (3*u^2 - 2*v^3) - (18*u^2 - v^3) = -11*v^3
    elim_v = sp.expand(6 * (3 * u**2 - 2 * v**3) - (18 * u**2 - v**3))
    assert elim_u == 33 * u**2
    assert elim_v == -11 * v**3
    print(f"  PASS: F1 = 7/243 * v * (18u^2 - v^3), F2 = 14/243 * u * (3u^2 - 2v^3)")
    print(f"  PASS: Elimination identities: 2*(18u^2-v^3) - (3u^2-2v^3) = {elim_u}, 6*(3u^2-2v^3) - (18u^2-v^3) = {elim_v}")


def test_3_universal_odd_power_pascal():
    print("\n=== [Test 3] Universal Odd-Power Pure-a Formula r_L(g^(k-1/2)) ===")
    x, a, t = sp.symbols("x a t")
    for j in [-3, -1, 1, 3, 5, 7, 9, 11, 13, 15, 17]:
        k = (j + 1) // 2  # j = 2k - 1
        order = max(0, j) + 7
        s = sp.series((1 + a * t**2) ** sp.Rational(j, 2), t, 0, order).removeO()
        cs = [sp.expand(s.coeff(t, j + m)) if (j + m) >= 0 else sp.Integer(0) for m in range(1, 7)]
        r_actual = [
            sp.expand(cs[0] * x + cs[1]),
            sp.expand((cs[2] + a * cs[0]) * x + (cs[3] + a * cs[1])),
            sp.expand((cs[4] + 2 * a * cs[2] + a**2 * cs[0]) * x + (cs[5] + 2 * a * cs[3] + a**2 * cs[1])),
        ]
        for L in [1, 2, 3]:
            n = k + L - 1
            expected = sp.Integer(0) if n < 0 else binom_rat(sp.Rational(2 * n - 1, 2), n) * a**n * x
            assert sp.expand(r_actual[L - 1] - expected) == 0, f"Mismatch at j={j}, L={L}"
            if n >= 0:
                c_val = binom_rat(sp.Rational(2 * n - 1, 2), n)
                assert c_val == sp.binomial(2 * n, n) / sp.Integer(4) ** n
                assert c_val > 0
    print("  PASS: Exact formula r_L(g^(k-1/2)) = C(n-1/2, n) * a^n * x verified for all odd j in [-3..17], L in {1,2,3}.")


def test_4_universal_critical_boundary_ode():
    print("\n=== [Test 4] Universal Critical-Boundary Recurrence & gcd=1 for General (6, 2e), 3 not| e ===")
    z, u = sp.symbols("z u")

    def F_poly_u(e, L):
        expr = sp.Integer(0)
        for j in range(0, (e + L) // 3 + 1):
            rem = e + L - 3 * j
            if rem % 2 == 0:
                i = rem // 2
                c = binom_rat(sp.Rational(e, 3), i + j) * sp.binomial(i + j, i)
                expr += c * u**j
        return sp.expand(expr)

    for e in range(2, 21):
        if e % 3 == 0:
            continue
        f = (1 + z**2 + u * z**3) ** sp.Rational(e, 3)
        s = sp.series(f, z, 0, e + 6).removeO()
        c = [sp.expand(s.coeff(z, m)) for m in range(e + 6)]
        assert sp.expand(c[e + 1] - F_poly_u(e, 1)) == 0
        assert sp.expand(c[e + 2] - F_poly_u(e, 2)) == 0
        for n in range(2, e + 5):
            lhs = (n + 1) * c[n + 1]
            rhs = (sp.Rational(2 * e, 3) - n + 1) * c[n - 1] + (e + 2 - n) * u * c[n - 2]
            assert sp.expand(lhs - rhs) == 0, f"Recurrence failed at e={e}, n={n}"
        assert sp.expand(c[e + 3] + sp.Rational(1, 3) * c[e + 1]) == 0

    tested_e = []
    for e in range(2, 61):
        if e % 3 == 0:
            continue
        f1 = sp.Poly(F_poly_u(e, 1), u)
        f2 = sp.Poly(F_poly_u(e, 2), u)
        g = sp.gcd(f1, f2)
        assert g.degree() == 0, f"Unexpected common root at e={e}: {g}"
        tested_e.append(e)
    print(f"  PASS: ODE recurrence & c_{{e+3}} = -(1/3)c_{{e+1}} verified for e in [2..20], 3 not| e.")
    print(f"  PASS: gcd(F1^(e)(1, u), F2^(e)(1, u)) = 1 verified for all {len(tested_e)} values of e in [2..60] with 3 not| e.")


def test_5_control_systems():
    print("\n=== [Test 5] Mandatory Control-System Sanity Tests ===")
    x, y, z = sp.symbols("x y z")

    # (i) Char-2 Frobenius of monic (6, 14)
    P_frob1 = x**6 + y
    Q_frob1 = x**14 + x
    det1 = sp.expand(sp.diff(P_frob1, x) * sp.diff(Q_frob1, y) - sp.diff(P_frob1, y) * sp.diff(Q_frob1, x))
    det1_mod2 = sp.Poly(det1, x, y, modulus=2).as_expr()
    assert det1_mod2 == 1, f"Frob1 det mod 2 = {det1_mod2}"

    # Nontrivial Frobenius with g_P = x^2 + y^2 (d=2), A1=0, A0=y (w0=2):
    P_frob2 = sp.expand((x**2 + y**2) ** 3 + y)
    Q_frob2 = sp.expand((x**2 + y**2) ** 7 + x)
    det2 = sp.expand(sp.diff(P_frob2, x) * sp.diff(Q_frob2, y) - sp.diff(P_frob2, y) * sp.diff(Q_frob2, x))
    det2_mod2 = sp.Poly(det2, x, y, modulus=2).as_expr()
    assert det2_mod2 == 1, f"Frob2 det mod 2 = {det2_mod2}"
    print(f"  (i) Char-2 Frobenius (6, 14): det J(x^6+y, x^14+x) = {det1} == {det1_mod2} (mod 2);")
    print(f"      det J((x^2+y^2)^3+y, (x^2+y^2)^7+x) == {det2_mod2} (mod 2). [PASS: 6=0 & double root break lemmas]")

    # (ii) Alpoge 3D unimodular map with deg_x(P, Q) = (6, 14)
    P_3d = x**6 + y
    Q_3d = x**14 + z
    R_3d = x
    J_3d = sp.Matrix([
        [sp.diff(P_3d, x), sp.diff(P_3d, y), sp.diff(P_3d, z)],
        [sp.diff(Q_3d, x), sp.diff(Q_3d, y), sp.diff(Q_3d, z)],
        [sp.diff(R_3d, x), sp.diff(R_3d, y), sp.diff(R_3d, z)],
    ])
    det_3d = sp.expand(J_3d.det())
    assert det_3d == 1
    print(f"  (ii) Alpoge 3D control: det J(x^6+y, x^14+z, x) = {det_3d}. [PASS: 2D bracket [P,Q]=1 absent]")

    # (iii) Valid char-0 tame Keller towers (6, 12) and (6, 18)
    P_tame = sp.expand((x**2 + y) ** 3 + x)
    Q_612 = sp.expand(P_tame**2 + (x**2 + y))
    Q_618 = sp.expand(P_tame**3 + (x**2 + y))
    det_612 = sp.expand(sp.diff(P_tame, x) * sp.diff(Q_612, y) - sp.diff(P_tame, y) * sp.diff(Q_612, x))
    det_618 = sp.expand(sp.diff(P_tame, x) * sp.diff(Q_618, y) - sp.diff(P_tame, y) * sp.diff(Q_618, x))
    assert det_612 == 1, f"det_612 = {det_612}"
    assert det_618 == 1, f"det_618 = {det_618}"
    u = sp.symbols("u")
    for e in [6, 9]:
        f = (1 + z**2 + u * z**3) ** sp.Rational(e, 3)
        s = sp.series(f, z, 0, e + 4).removeO()
        assert sp.expand(s.coeff(z, e + 1)) == 0
        assert sp.expand(s.coeff(z, e + 2)) == 0
    print(f"  (iii) Char-0 tame Keller towers (6,12) & (6,18): det J = {det_612}, {det_618}; F1=F2=0 identically for 3|e. [PASS]")


if __name__ == "__main__":
    test_1_exact_levels_614()
    test_2_split_root_614_and_critical_boundary()
    test_3_universal_odd_power_pascal()
    test_4_universal_critical_boundary_ode()
    test_5_control_systems()
    print("\nALL WAVE 17 EXACT SYMBOLIC CHECKS PASSED (ZERO FLOATS)!")
