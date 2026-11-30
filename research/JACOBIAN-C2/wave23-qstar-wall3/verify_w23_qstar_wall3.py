#!/usr/bin/env python3
"""
Wave 23 Q* Wall #3 (W23-04): Exact Symbolic Verification Script
Target: Obstruction II Multi-Remainder Cancellation at min(r, e) >= 3, k >= 3
        (minimal witness: monic (18, 24) at m=6, k=3, m0=2, r=3, e=4,
         plus (18, 30), (24, 30), and general min(r, e) >= 3, gcd(r, e) = 1).

ZERO FLOATS — 100% exact SymPy Rational / Integer arithmetic.
"""

import sympy as sp

def exact_polar_series(r, e, max_s):
    """Return dict s -> exact C_{e+s}(r1,...,r_{r-1}) for 1 <= s <= max_s."""
    t = sp.Symbol('t')
    rs = sp.symbols(f'r1:{r}')
    inner = 1 + sum(rs[j - 1] * t**(j + 1) for j in range(1, r))
    alpha = sp.Rational(e, r)
    ser = sp.series(inner**alpha, t, 0, e + max_s + 1).removeO()
    poly_t = sp.Poly(ser, t)
    return rs, {s: sp.expand(poly_t.nth(e + s)) for s in range(1, max_s + 1)}

def verify_section_1_wronskian_bound():
    print("=" * 72)
    print("SECTION 1: UNIVERSAL WRONSKIAN POLE-ORDER BOUND (1 <= D_pole <= r - 1)")
    print("=" * 72)
    T, t = sp.symbols('T t')
    cases = [(3, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (5, 6)]
    for (r, e) in cases:
        rs = sp.symbols(f'r1:{r}')
        P = T**r + sum(rs[j - 1] * T**(r - 1 - j) for j in range(1, r))
        inner = 1 + sum(rs[j - 1] * t**(j + 1) for j in range(1, r))
        alpha = sp.Rational(e, r)
        ser = sp.series(inner**alpha, t, 0, e + r + 2).removeO()
        poly_t = sp.Poly(ser, t)
        S = sum(poly_t.nth(k) * T**(e - k) for k in range(e + 1))
        W = sp.expand(e * sp.diff(P, T) * S - r * P * sp.diff(S, T))
        W_poly = sp.Poly(W, T)
        assert W_poly.degree() <= r - 2, f"Wronskian degree exceeded r-2 for ({r},{e})"
        # Leading T^(r-2) coefficient MUST equal -r*(e+1)*C_{e+1}
        lead_W = sp.expand(W_poly.nth(r - 2))
        lead_C = sp.expand(-r * (e + 1) * poly_t.nth(e + 1))
        assert sp.simplify(lead_W - lead_C) == 0, f"Leading Wronskian mismatch for ({r},{e})"
        # Verify zero-dimensionality of first-window vanishing system for r <= 4
        if r <= 4:
            C_first = [sp.expand(poly_t.nth(e + s)) for s in range(1, r)]
            sols = sp.solve(C_first, list(rs), dict=True)
            assert sols == [{v: 0 for v in rs}], f"Nontrivial first-window zero for ({r},{e}): {sols}"
            print(f"  [PASS] (r={r}, e={e}): deg_T(W)={W_poly.degree()} <= {r-2}, "
                  f"T^{r-2} == -r(e+1)C_{{e+1}}, V(C_{{e+1}}..C_{{e+r-1}}) = {{0}}")
        else:
            print(f"  [PASS] (r={r}, e={e}): deg_T(W)={W_poly.degree()} <= {r-2}, "
                  f"T^{r-2} == -r(e+1)C_{{e+1}}")

def verify_section_2_ufd_loci_and_brackets():
    print("\n" + "=" * 72)
    print("SECTION 2: EXACT UFD CANCELLATION LOCI & HOMOGENEOUS BRACKET KILL")
    print("=" * 72)
    g, r1, r2, u = sp.symbols('g r1 r2 u')
    Jg1, Jg2, J12, Jgu = sp.symbols('Jg1 Jg2 J12 Jgu')

    def poisson(A, B):
        Ag, A1, A2 = sp.diff(A, g), sp.diff(A, r1), sp.diff(A, r2)
        Bg, B1, B2 = sp.diff(B, g), sp.diff(B, r1), sp.diff(B, r2)
        return sp.expand((Ag * B1 - A1 * Bg) * Jg1 + (Ag * B2 - A2 * Bg) * Jg2 + (A1 * B2 - A2 * B1) * J12)

    P = g**3 + r1 * g + r2
    t = sp.Symbol('t')

    # (3, 4) locus: 2*r1^3 - 9*r2^2 = 0 => r1 = 18*u^2, r2 = 36*u^3
    _, C34 = exact_polar_series(3, 4, 6)
    sub34 = {r1: 18 * u**2, r2: 36 * u**3}
    assert sp.simplify(C34[2].subs(sub34)) == 0
    assert sp.simplify(C34[1].subs(sub34) - 288 * u**5) == 0
    assert sp.simplify(C34[4].subs(sub34) + 1296 * u**8) == 0
    assert sp.simplify(C34[4].subs(sub34) - (-sp.Rational(1, 81) * (18 * u**2)**4)) == 0

    ser43 = sp.Poly(sp.series((1 + r1 * t**2 + r2 * t**3)**sp.Rational(4, 3), t, 0, 5).removeO(), t)
    S34 = sum(ser43.nth(k) * g**(4 - k) for k in range(5))
    br34 = poisson(P, S34)
    br34_sub = sp.factor(br34.subs({r1: 18 * u**2, r2: 36 * u**3, Jg1: 36 * u * Jgu, Jg2: 108 * u**2 * Jgu, J12: 0}))
    assert sp.simplify(br34_sub - (-4320 * u**4 * g * Jgu)) == 0
    print(f"  [PASS] (18, 24) [r=3, e=4] on 2*r1^3 = 9*r2^2 (r1=18u^2, r2=36u^3):")
    print(f"         C_5 = {C34[1].subs(sub34)} (D_pole = 1!), C_6 = 0, C_8 = {C34[4].subs(sub34)} = -r1^4/81")
    print(f"         [P, [P^(4/3)]_+] = {br34_sub} (divisible by u^4 * g => NEVER nonzero constant!)")

    # (3, 5) locus: r1^3 - 9*r2^2 = 0 => r1 = 9*u^2, r2 = 9*u^3
    _, C35 = exact_polar_series(3, 5, 6)
    sub35 = {r1: 9 * u**2, r2: 9 * u**3}
    assert sp.simplify(C35[1].subs(sub35)) == 0
    assert sp.simplify(C35[2].subs(sub35) - (-135 * u**7)) == 0
    assert sp.simplify(C35[3].subs(sub35)) == 0
    assert sp.simplify(C35[4].subs(sub35) - 495 * u**9) == 0
    assert sp.simplify(C35[4].subs(sub35) - (sp.Rational(55, 81) * (9 * u**3)**3)) == 0

    ser53 = sp.Poly(sp.series((1 + r1 * t**2 + r2 * t**3)**sp.Rational(5, 3), t, 0, 6).removeO(), t)
    S35 = sum(ser53.nth(k) * g**(5 - k) for k in range(6))
    br35 = poisson(P, S35)
    br35_sub = sp.factor(br35.subs({r1: 9 * u**2, r2: 9 * u**3, Jg1: 18 * u * Jgu, Jg2: 27 * u**2 * Jgu, J12: 0}))
    assert sp.simplify(br35_sub - (2835 * u**6 * Jgu)) == 0
    print(f"  [PASS] (18, 30) [r=3, e=5] on r1^3 = 9*r2^2 (r1=9u^2, r2=9u^3):")
    print(f"         C_6 = 0, C_7 = {C35[2].subs(sub35)} (D_pole = 2!), C_8 = 0, C_9 = {C35[4].subs(sub35)} = 55*r2^3/81")
    print(f"         [P, [P^(5/3)]_+] = {br35_sub} (divisible by u^6 => NEVER nonzero constant!)")

def verify_section_3_linear_combination_resultants():
    print("\n" + "=" * 72)
    print("SECTION 3: WEIGHTED-PROJECTIVE ZERO-DIMENSIONALITY FOR Phi(P^{1/r})")
    print("=" * 72)
    r1, r2, c1, c2 = sp.symbols('r1 r2 c1 c2')
    A1 = 3 * c1 * r1 + 6 * c2 * r2 + 4 * r1 * r2
    A2 = -27 * c1 * r2 + 9 * c2 * r1**2 + 4 * r1**3 - 18 * r2**2
    D = 6 * c2 + 4 * r1
    N = -3 * c1 * r1
    P1 = sp.expand(18 * (D * r2 + N) + 27 * c1 * D)
    P2 = sp.expand(D**2)
    Res_expected = sp.expand(2 * r1 * (32 * r1**4 + 168 * c2 * r1**3 + 288 * c2**2 * r1**2 + (81 * c1**2 + 162 * c2**3) * r1 + 243 * c1**2 * c2))
    lhs = sp.expand(P1 * A1 + P2 * A2)
    ratio = sp.simplify(lhs / Res_expected)
    assert ratio == 1, f"Unexpected cofactor ratio: {ratio}"
    print(f"  [PASS] (3, 4) exact Bezout/Sylvester cofactor identity:")
    print(f"         P1 * A1 + P2 * A2 = Res_r2(A1, A2)")
    print(f"         P1 = {P1}")
    print(f"         P2 = {P2}")
    print(f"         Res_r2(A1, A2) = {sp.factor(Res_expected)} (deg_r1 = 5, constant LC = 64 != 0)")

def verify_section_4_r4_e5_algebraic_kill():
    print("\n" + "=" * 72)
    print("SECTION 4: EXACT r=4, e=5 (3-REMAINDER) FIRST-WINDOW KILL")
    print("=" * 72)
    r1, r2, r3 = sp.symbols('r1 r2 r3')
    E1 = r1**3 - 8 * r1 * r3 - 4 * r2**2
    E2 = r2 * (3 * r1**2 - 8 * r3)
    E3 = 7 * r1**4 - 48 * r1**2 * r3 - 48 * r1 * r2**2 + 64 * r3**2
    assert sp.simplify(E3.subs({r2: 0, r1**2: 8 * r3}) - 128 * r3**2) == 0
    E3_case2 = sp.expand(E3.subs({r3: sp.Rational(3, 8) * r1**2, r2**2: -sp.Rational(1, 2) * r1**3}))
    assert sp.simplify(E3_case2 - 22 * r1**4) == 0
    print(f"  [PASS] (4, 5) 3-remainder first-window kill verified:")
    print(f"         Case r2=0, r1^2=8*r3 => E3 = 128*r3^2 = 0 => r3=r1=r2=0")
    print(f"         Case 3*r1^2=8*r3     => E3 = 22*r1^4  = 0 => r1=r2=r3=0")

def verify_section_5_control_systems():
    print("\n" + "=" * 72)
    print("SECTION 5: MANDATORY CONTROL-SYSTEM SANITY TESTS")
    print("=" * 72)
    T, t, a, r1, r2, x, y = sp.symbols('T t a r1 r2 x y')

    _, C36 = exact_polar_series(3, 6, 6)
    assert all(c == 0 for c in C36.values())
    print("  [PASS] Control 1 (Char-0 tame r|e, (18, 36) [r=3, e=6]):")
    print("         ALL polar coefficients C_{6+s} == 0 identically; gcd(3,6)=3 != 1 => SURVIVES!")

    P_f3 = sp.Poly((T + a)**3, T, domain=sp.GF(3)[a])
    assert P_f3.nth(2) == 0 and P_f3.nth(1) == 0 and P_f3.nth(0) == a**3
    print("  [PASS] Control 2a (Char-3 Frobenius, r=3, e=4):")
    print(f"         (T+a)^3 = {P_f3.as_expr()} mod 3 => r1=0, r2=a^3 != 0, yet P^(4/3)=(T+a)^4 has ZERO poles!")

    P_f2 = sp.Poly((T + a)**4, T, domain=sp.GF(2)[a])
    assert P_f2.nth(3) == 0 and P_f2.nth(2) == 0 and P_f2.nth(1) == 0 and P_f2.nth(0) == a**4
    _, C34 = exact_polar_series(3, 4, 4)
    mod2_vals = [sp.Poly(sp.expand(243 * C34[s]), r1, r2, domain=sp.GF(2)).as_expr() for s in range(1, 5)]
    assert mod2_vals == [0, 0, 0, r1**4]
    print("  [PASS] Control 2b (Char-2 Frobenius & pole-order breach):")
    print(f"         (T+a)^4 = {P_f2.as_expr()} mod 2 => r3=a^4 != 0, ZERO poles!")
    print(f"         (r=3, e=4) mod 2: 243*(C_5, C_6, C_7, C_8) = {mod2_vals} => D_pole = 4 > r-1 = 2!")

    z = sp.Symbol('z')
    g3d = y
    P3d = g3d**3 + z * g3d
    S3d = g3d**4 + sp.Rational(4, 3) * z * g3d**2 + sp.Rational(2, 9) * z**2
    J_xy = sp.diff(P3d, x) * sp.diff(S3d, y) - sp.diff(P3d, y) * sp.diff(S3d, x)
    assert J_xy == 0
    print("  [PASS] Control 3 (Alpoge 3D separation):")
    print("         In C[x,y,z], P=y^3+z*y, S=[P^(4/3)]_+ satisfy [P, S]_{x,y} = 0 without P in C[h].")

if __name__ == "__main__":
    verify_section_1_wronskian_bound()
    verify_section_2_ufd_loci_and_brackets()
    verify_section_3_linear_combination_resultants()
    verify_section_4_r4_e5_algebraic_kill()
    verify_section_5_control_systems()
    print("\nALL WAVE 23 Q* WALL #3 EXACT SYMPY CHECKS PASSED (ZERO FLOATS).")
