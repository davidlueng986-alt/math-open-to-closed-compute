#!/usr/bin/env python3
"""
Wave 21 (W21-05): Recursive Approximate-Root Tower for All Composite Obstruction II
Exact SymPy Verification Script (ZERO FLOATS!)
"""

import sympy as sp


def jac2(f, h, x, y):
    return sp.expand(sp.diff(f, x) * sp.diff(h, y) - sp.diff(f, y) * sp.diff(h, x))


def test_universal_annihilator_and_pascal_catalan():
    print("=== 1. Universal L_{g_P^s} Annihilator & Generalized Pascal/Catalan Nonvanishing ===")
    z, w = sp.symbols('z w')
    for k in range(2, 7):
        for s in range(1, 4):
            for q in range(1, 2 * k):
                if q % k == 0:
                    continue
                for n in range(1, 8):
                    num = 1
                    for j in range(n):
                        factor = (s - j) * k + q
                        assert factor % k == q % k and factor != 0
                        num *= factor
                    assert num != 0
                    b = sp.binomial(sp.Rational(s * k + q, k), n)
                    assert b == sp.Rational(num, k**n * sp.factorial(n)) and b != 0
    print("  [PASS] Generalized binomial numerator != 0 verified for k=2..6, s=1..3, all k \\nmid q, n=1..7.")

    for k in [2, 3, 4, 5]:
        for ell in range(2, k + 1):
            W_mono = 1 + w * z**ell
            for s in [1, 2]:
                for q in range(1, k):
                    alpha = sp.Rational(s * k + q, k)
                    n0 = (s * k + q) // ell + 1
                    deg_z = ell * n0
                    assert deg_z > s * k + q
                    coeff = sp.binomial(alpha, n0) * w**n0
                    assert coeff != 0
                    ser = sp.series(W_mono**alpha, z, 0, deg_z + 1).removeO()
                    assert sp.simplify(sp.expand(ser).coeff(z, deg_z) - coeff) == 0
    print("  [PASS] Monomial perturbation W(z) = 1 + w*z^ell: first negative H-power matches exact binomial formula.")

    W_sq = (1 + w * z**2)**2
    for q in [1, 2, 3]:
        alpha = sp.Rational(4 + q, 4)
        ser = sp.series(W_sq**alpha, z, 0, 4 + q + 5).removeO()
        neg_coeffs = [sp.simplify(sp.expand(ser).coeff(z, 4 + q + j)) for j in range(1, 5)]
        if q == 2:
            assert all(c == 0 for c in neg_coeffs), f"Expected zero for k=4, q=2 square case, got {neg_coeffs}"
            assert sp.expand(ser - (1 + w * z**2)**3) == 0
        else:
            assert any(c != 0 for c in neg_coeffs), f"Expected nonzero for k=4, q={q}"
    print("  [PASS] Composite k=4 exact-square W(z)=(1+w*z^2)^2: q=2 gives exact poly (descends k:4->2); q=1,3 nonzero.")


def test_k3_monic_12_18():
    print("\n=== 2. Minimal Sharp k=3 Case: Monic (12, 18) (m=6, k=3, m0=2, r=2, e=3) ===")
    H, a, c0, w2, w3, z = sp.symbols('H a c0 w2 w3 z')
    W = 1 + w2 * z**2 + w3 * z**3
    disc = sp.factor(sp.discriminant(W, z))
    assert sp.expand(disc + (4 * w2**3 + 27 * w3**2)) == 0
    print(f"  [PASS] Discriminant(1 + w2*z^2 + w3*z^3) = {disc}")

    G_rep = H**3 - 3 * a**2 * H + 2 * a**3
    u = H - a
    assert sp.expand(G_rep - u**2 * (u + 3 * a)) == 0
    r1_rep = c0 * u * (u + 3 * a)
    assert sp.simplify(sp.Rational(3, 8) * r1_rep**2 / G_rep - sp.Rational(3, 8) * c0**2 * (H + 2 * a)) == 0
    assert sp.simplify(-sp.Rational(1, 16) * r1_rep**3 / G_rep**3 + c0**3 / (16 * u**3)) == 0

    P_rep = G_rep**2 + r1_rep
    assert sp.expand(P_rep - u * (u + 3 * a) * (u**3 * (u + 3 * a) + c0)) == 0
    print("  [PASS] Repeated-root cluster-peeling: G = u^2(u+3a), r1 = c0*u(u+3a), n=2 poly, n=3 triple pole -c0^3/(16*u^3), v_u(P)=1.")

    W_rep = (1 - a * z)**2 * (1 + 2 * a * z)
    expected_H_neg1 = {
        1: -sp.Rational(8, 3) * a**5,
        2: sp.Rational(35, 9) * a**6,
        4: -sp.Rational(77, 9) * a**8,
        5: sp.Rational(1040, 81) * a**9,
    }
    for q, exp_val in expected_H_neg1.items():
        alpha = sp.Rational(3 + q, 3)
        ser = sp.series(W_rep**alpha, z, 0, 3 + q + 2).removeO()
        got = sp.simplify(sp.expand(ser).coeff(z, 3 + q + 1))
        assert sp.simplify(got - exp_val) == 0, f"q={q}: got {got}, expected {exp_val}"
    print("  [PASS] Repeated-root L_G(G^{q/3}) [H^-1] coeffs verified: q=1 (-8/3 a^5), q=2 (35/9 a^6), q=4 (-77/9 a^8), q=5 (1040/81 a^9).")

    x, y = sp.symbols('x y')
    Hf = sp.Function('H')(x, y)
    af = sp.Function('a')(x, y)
    cf = sp.Function('c0')(x, y)
    uf = Hf - af
    Gf = uf**2 * (uf + 3 * af)
    r1f = cf * uf * (uf + 3 * af)
    Pf = Gf**2 + r1f
    Q1f = Gf**3 + sp.Rational(3, 2) * r1f * Gf + sp.Rational(3, 8) * cf**2 * (Hf + 2 * af)
    J_exact = jac2(Pf, Q1f, x, y)
    J_expected = sp.Rational(9, 8) * cf**2 * (Hf + 2 * af) * (
        (Hf + af) * jac2(Hf, cf, x, y)
        - 2 * af * jac2(af, cf, x, y)
        + cf * jac2(Hf, af, x, y)
    )
    assert sp.simplify(J_exact - J_expected) == 0
    H_nm = x**2 + y
    G_nm = (H_nm - x)**2 * (H_nm + 2 * x)
    r1_nm = c0 * (H_nm - x) * (H_nm + 2 * x)
    P_nm = G_nm**2 + r1_nm
    Q1_nm = G_nm**3 + sp.Rational(3, 2) * r1_nm * G_nm + sp.Rational(3, 8) * c0**2 * (H_nm + 2 * x)
    assert sp.Poly(P_nm, x, y).total_degree() == 12
    assert sp.Poly(Q1_nm, x, y).total_degree() == 18
    J_nm = sp.factor(jac2(P_nm, Q1_nm, x, y))
    assert sp.simplify(J_nm + sp.Rational(9, 8) * c0**3 * (H_nm + 2 * x)) == 0
    print(f"  [PASS] Exact Jac(P, Q1) identity & (12,18) near-miss verified: deg 28 -> deg 2, Jac = {J_nm}.")


def test_non_squarefree_V():
    print("\n=== 3. Non-Squarefree V (m0 >= 3) Divisibility Gap & Universal r=2 Lower Bound ===")
    for k in range(2, 12):
        for ei in range(1, 10):
            lhs = (k * ei + 1) // 2
            assert lhs >= ei
    r, k, e1, e2 = 2, 3, 2, 1
    ceil_ke1_r = (k * e1 + r - 1) // r
    e1_ceil_k_r = e1 * ((k + r - 1) // r)
    assert ceil_ke1_r == 3 and e1_ceil_k_r == 4 and ceil_ke1_r < e1_ceil_k_r
    L1, L2 = sp.symbols('L1 L2')
    V = L1**2 * L2
    g_top = V**3
    r1_top = L1**3 * L2**2
    assert sp.simplify(r1_top**2 / g_top - L2) == 0
    q_poly, rem_poly = sp.div(r1_top, V**2, L1, L2)
    assert q_poly == 0 and rem_poly == r1_top
    print("  [PASS] Non-squarefree V = L1^2*L2, k=3, r=2: g* | (r1*)^2 holds for r1*=L1^3*L2^2 (V^2 \\nmid r1*), while V | r1* always holds for r=2.")


def test_arbitrary_r_ge_3():
    print("\n=== 4. Arbitrary r >= 3: (r=3, e=2, 4, 5) Polar Tails & Exact Jacobian Identities ===")
    g, r1, r2, eps = sp.symbols('g r1 r2 eps')
    s23 = sp.series((1 + r1 * eps**2 + r2 * eps**3)**sp.Rational(2, 3), eps, 0, 7).removeO()
    assert sp.simplify(sp.expand(s23).coeff(eps, 3) - sp.Rational(2, 3) * r2) == 0
    assert sp.simplify(sp.expand(s23).coeff(eps, 4) + sp.Rational(1, 9) * r1**2) == 0

    s43 = sp.series((1 + r1 * eps**2 + r2 * eps**3)**sp.Rational(4, 3), eps, 0, 9).removeO()
    c43_m1 = sp.simplify(sp.expand(s43).coeff(eps, 5))
    c43_m2 = sp.simplify(sp.expand(s43).coeff(eps, 6))
    c43_m3 = sp.simplify(sp.expand(s43).coeff(eps, 7))
    c43_m4 = sp.simplify(sp.expand(s43).coeff(eps, 8))
    assert sp.simplify(c43_m1 - sp.Rational(4, 9) * r1 * r2) == 0
    assert sp.simplify(c43_m2 + sp.Rational(2, 81) * (2 * r1**3 - 9 * r2**2)) == 0
    assert sp.simplify(c43_m3 + sp.Rational(4, 27) * r1**2 * r2) == 0
    assert sp.simplify(c43_m4 - sp.Rational(1, 243) * r1 * (5 * r1**3 - 36 * r2**2)) == 0
    assert sp.simplify(c43_m4.subs(r2**2, sp.Rational(2, 9) * r1**3) + sp.Rational(1, 81) * r1**4) == 0

    s53 = sp.series((1 + r1 * eps**2 + r2 * eps**3)**sp.Rational(5, 3), eps, 0, 10).removeO()
    c53_m1 = sp.simplify(sp.expand(s53).coeff(eps, 6))
    c53_m2 = sp.simplify(sp.expand(s53).coeff(eps, 7))
    c53_m3 = sp.simplify(sp.expand(s53).coeff(eps, 8))
    c53_m4 = sp.simplify(sp.expand(s53).coeff(eps, 9))
    assert sp.simplify(c53_m1 + sp.Rational(5, 81) * (r1**3 - 9 * r2**2)) == 0
    assert sp.simplify(c53_m2 + sp.Rational(5, 27) * r1**2 * r2) == 0
    assert sp.simplify(c53_m3 - sp.Rational(5, 243) * r1 * (r1**3 - 9 * r2**2)) == 0
    assert sp.simplify(c53_m4 - sp.Rational(5, 243) * r2 * (4 * r1**3 - 3 * r2**2)) == 0
    assert sp.simplify(c53_m4.subs(r1**3, 9 * r2**2) - sp.Rational(55, 81) * r2**3) == 0
    print("  [PASS] r=3 polar tails (e=2,4,5) verified; cancellation loci 2r1^3=9r2^2 and r1^3=9r2^2 still yield nonzero deeper poles (-1/81 r1^4 and 55/81 r2^3).")

    x, y = sp.symbols('x y')
    gf = sp.Function('g')(x, y)
    r1f = sp.Function('r1')(x, y)
    r2f = sp.Function('r2')(x, y)
    P3 = gf**3 + r1f * gf + r2f
    Q0_34 = gf**4 + sp.Rational(4, 3) * r1f * gf**2 + sp.Rational(4, 3) * r2f * gf + sp.Rational(2, 9) * r1f**2
    J34 = jac2(P3, Q0_34, x, y)
    J34_exp = (
        sp.Rational(4, 9) * (3 * gf * r2f - r1f**2) * jac2(r1f, gf, x, y)
        + sp.Rational(4, 3) * (gf * r1f + r2f) * jac2(r2f, gf, x, y)
        - sp.Rational(4, 9) * r1f * jac2(r1f, r2f, x, y)
    )
    assert sp.simplify(J34 - J34_exp) == 0
    print("  [PASS] Exact polynomial identity Jac(P, Q0) for r=3, e=4 verified.")


def test_control_systems():
    print("\n=== 5. Mandatory Control-System Sanity Tests ===")
    x, y, z = sp.symbols('x y z')

    h = x**2 + y
    g = h**3 + x
    for r_val in [2, 3, 4]:
        P = g**r_val + h
        for q_val in [1, 2, 3]:
            Q = P**q_val + g
            assert sp.simplify(jac2(P, Q, x, y) + 1) == 0
            assert sp.Poly(P, x, y).total_degree() == 6 * r_val
            assert sp.Poly(Q, x, y).total_degree() == 6 * r_val * q_val
    print("  [PASS] Control (i) char-0 tame k=3 towers (r=2,3,4; q=1,2,3; r|e): Jac(P,Q)=-1, all survive cleanly.")

    H, c = sp.symbols('H c')
    for p in [2, 3, 5]:
        poly = sp.Poly((H + c)**p - (H**p + c**p), H, c, modulus=p)
        assert poly.is_zero
    print("  [PASS] Control (ii) char-p Frobenius (p=2,3,5): (H+c)^p == H^p + c^p (mod p), confirming char-0 necessity.")

    V3 = x**2 + y**2 + z**2
    U3 = x * y + y * z + z * x
    Q3 = V3**3 + V3 * U3**2
    R3 = V3**2 * U3 + U3**3
    J3 = sp.Matrix([
        [sp.diff(V3, x), sp.diff(V3, y), sp.diff(V3, z)],
        [sp.diff(Q3, x), sp.diff(Q3, y), sp.diff(Q3, z)],
        [sp.diff(R3, x), sp.diff(R3, y), sp.diff(R3, z)],
    ])
    assert sp.simplify(J3.det()) == 0
    print("  [PASS] Control (iii) 3D Jacobian kernel: det J(V, Q(V,U), R(V,U)) = 0 identically for independent U, confirming 2D-specificity.")


if __name__ == "__main__":
    test_universal_annihilator_and_pascal_catalan()
    test_k3_monic_12_18()
    test_non_squarefree_V()
    test_arbitrary_r_ge_3()
    test_control_systems()
    print("\nALL WAVE 21 (W21-05) EXACT SYMPY VERIFICATIONS PASSED (ZERO FLOATS)!")
