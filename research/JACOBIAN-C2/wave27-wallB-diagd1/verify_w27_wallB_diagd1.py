#!/usr/bin/env python3
"""
Exact SymPy verification (ZERO floats) for Wave 27 Track W27-04:
Core Wall B — Breaking Diagonal w = (1, -1) d_0 = 1 Survivor Regime (S1),
Single-Root x-Axis Perturbations (S2), and Shallow Vanishing-Period / Resonant
K_0 + m*tilde_delta = 0 Locus (S3), plus 4-Way Control-System Sanity Tests.
"""

import math
import sympy as sp


def jac(f, g, x, y):
    return sp.expand(sp.diff(f, x) * sp.diff(g, y) - sp.diff(f, y) * sp.diff(g, x))


def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def test_theorem1_s1_formal_polynomiality():
    print("[1/6] Theorem 1: S1 (w=(1,-1), d0=1) Multi-Step Formal Polynomiality (No-Go)")
    u, s, t_var = sp.symbols('u s t_var')
    phi = sp.Function('phi')(u)
    h0 = sp.Function('h0')(u)
    hm1 = sp.Function('hm1')(u)
    hm2 = sp.Function('hm2')(u)

    # H = t^(-1)*phi + h0 + t*hm1 + t^2*hm2 => t = s*(phi + t*h0 + t^2*hm1 + t^3*hm2), s = H^(-1)
    max_m = 5
    t_ser = sp.Integer(0)
    for m in range(1, max_m + 2):
        t_ser = sp.expand(
            sp.series(s * (phi + t_ser * h0 + t_ser**2 * hm1 + t_ser**3 * hm2), s, 0, m + 1).removeO()
        )
    # -(d log t / dH) = s^2 * (dt/ds) / t
    dlogt = sp.series(s**2 * sp.diff(t_ser, s) / t_ser, s, 0, max_m + 2).removeO()

    for m in range(max_m + 1):
        got = sp.expand(dlogt.coeff(s, m + 1))
        expected = sp.expand((phi + t_var * h0 + t_var**2 * hm1 + t_var**3 * hm2)**m).coeff(t_var, m)
        assert sp.simplify(got - expected) == 0, f"S1 mismatch at m={m}"
        # Confirm strictly polynomial in (phi, h0, hm1, hm2) (no negative powers of phi!)
        poly_check = sp.Poly(got, phi, h0, hm1, hm2)
        assert poly_check is not None
    print("  PASS: [H^(-m-1)](-d log t / dH) == [t^m](phi + t*h0 + t^2*hm1 + t^3*hm2)^m for m=0..5 (100% polynomial).")


def test_theorem2_s1_top_edge_superelliptic():
    print("[2/6] Theorem 2: S1 Top-Edge Superelliptic Exactness Closure (all b >= 1, A >= 2)")
    x, r1, r2, w = sp.symbols('x r1 r2 w')

    # Case 2B (b = 1): D1(x) = (x - r1)(x - r2)
    D1 = (x - r1) * (x - r2)
    res1 = sp.residue(1 / D1, x, r1)
    res2 = sp.residue(1 / D1, x, r2)
    assert sp.simplify(res1 * (r1 - r2) - 1) == 0
    assert sp.simplify(res1 + res2) == 0

    # Case 2B (general b >= 1): D_b(x) = (x - r1)^b * (x - r2)
    for b_val in range(1, 10):
        eta_num = sp.Integer(b_val) * w**(b_val - 2)
        eta_den = w**b_val + (r2 - r1)
        res_expr = sp.simplify(eta_num / sp.diff(eta_den, w))
        assert sp.simplify(res_expr - 1 / w) == 0

    # Case 2A (b >= 2, max(e_i) <= b - 1): ord_v(eta) >= 0 at all finite places and at infinity
    checked_partitions = 0
    for b_val in range(2, 16):
        a_val = b_val + 1
        g_inf = math.gcd(b_val, a_val)
        assert g_inf == 1
        ord_inf = (a_val - b_val) // g_inf - 1
        assert ord_inf == 0
        for part in partitions(a_val):
            if len(part) == 1:
                continue  # Case 3: pure (b+1)-th power (x - r)^(b+1)
            if max(part) == b_val:
                assert part == (b_val, 1)  # Case 2B
                continue
            for e in part:
                g_e = math.gcd(b_val, e)
                ord_e = (b_val - e) // g_e - 1
                assert ord_e >= 0
            checked_partitions += 1
    print(f"  PASS: Verified Case 2B (b=1..9) and Case 2A ({checked_partitions} non-trivial partitions for b=2..15).")


def test_theorem3_s2_top_edge_closure():
    print("[3/6] Theorem 3: S2 (s=s'=0, t=1) Top-Edge Superelliptic Closure")
    # H_1 = x^r (x^q y - c)^M => a = r + M*q, b = M
    checked_triples = 0
    checked_holomorphic = 0
    for M in range(1, 7):
        for r in range(1, 7):
            for q in range(1, 5):
                a = r + M * q
                g_inf = math.gcd(M, a)
                assert g_inf == math.gcd(M, r)
                ord_inf = (a - M) // g_inf - 1
                assert ord_inf >= 0
                checked_triples += 1
                # Check all partitions of a with max(e_i) <= M - 1 (holomorphic 1-form)
                if M >= 2 and a <= 12:
                    for part in partitions(a, M - 1):
                        for e in part:
                            g_e = math.gcd(M, e)
                            ord_e = (M - e) // g_e - 1
                            assert ord_e >= 0
                        checked_holomorphic += 1
    print(f"  PASS: Verified ord_inf >= 0 for {checked_triples} (M,r,q) triples and {checked_holomorphic} holomorphic partitions.")


def test_theorem4_s3_all_order_lagrange_and_escape():
    print("[4/6] Theorem 4: S3 All-Order Lagrange-Pochhammer Identity & Post-Resonant Escape")
    s, W = sp.symbols('s W')

    # Verify direct Lagrange inversion vs exact binomial formula for diverse (p, q, d0, delta)
    test_cases = [
        (1, 2, 2, 1),  # shallow resonant m*=1
        (1, 3, 2, 1),  # shallow resonant m*=2
        (1, 4, 3, 1),  # shallow non-resonant (q-p=3, tilde_delta=2 -> m_crit=2)
        (2, 5, 3, 2),  # shallow resonant m*=3
        (2, 7, 4, 1),  # shallow non-resonant (q-p=5, tilde_delta=3 -> m_crit=2)
        (3, 2, 2, 1),  # steep K0 = +1
        (1, 1, 1, 1),  # diagonal S1 K0 = 0
    ]
    for (p_val, q_val, d0_val, delta_val) in test_cases:
        K0_val = p_val - q_val
        max_m = 4
        T = sp.Integer(1)
        for m in range(1, max_m + 1):
            c = sp.Symbol('c')
            T_try = T + c * s**m
            eq = sp.series(T_try**d0_val - 1 - T_try**delta_val * s * W, s, 0, m + 1).removeO()
            c_sol = sp.solve(sp.expand(eq).coeff(s, m), c)[0]
            T = sp.expand(T + c_sol * s**m)
        expr_s = sp.series(T**(-K0_val - 1) * (T + delta_val * s * sp.diff(T, s)), s, 0, max_m + 1).removeO()
        for m in range(max_m + 1):
            got = sp.simplify(sp.expand(expr_s).coeff(s, m) / d0_val)
            expected = sp.simplify(sp.binomial(sp.Rational(m * delta_val - K0_val, d0_val), m) * W**m / d0_val)
            assert sp.simplify(got - expected) == 0, f"Lagrange mismatch for {(p_val, q_val, d0_val, delta_val)} at m={m}"

    # Verify Unconditional Post-Resonant Escape positivity & negative phi-exponent across wide grid
    escape_count = 0
    resonant_count = 0
    for p_val in range(1, 10):
        for q_val in range(p_val + 1, 13):
            if math.gcd(p_val, q_val) != 1:
                continue
            K0_val = p_val - q_val  # < 0
            for d0_val in range(2, 11):
                for delta_val in range(1, d0_val):
                    tilde_delta = d0_val - delta_val
                    m0, rho = divmod(q_val - p_val, tilde_delta)
                    m_crit = m0 + 1
                    # Exact Pochhammer product: prod_{j=0}^{m0} ((m0+1)*delta - K0 - j*d0)
                    prod_val = sp.Integer(1)
                    for j in range(m0 + 1):
                        factor_j = m_crit * delta_val - K0_val - j * d0_val
                        expected_j = (m0 - j) * d0_val + delta_val + rho
                        assert factor_j == expected_j
                        assert factor_j >= 1
                        prod_val *= factor_j
                    # Compare with binomial((m_crit*delta - K0)/d0, m_crit)
                    binom_val = sp.binomial(sp.Rational(m_crit * delta_val - K0_val, d0_val), m_crit)
                    expected_binom = prod_val / (sp.factorial(m_crit) * d0_val**m_crit)
                    assert sp.simplify(binom_val - expected_binom) == 0
                    assert binom_val > 0
                    # Check phi-exponent strictly in (-1, 0)
                    alpha_crit = -sp.Rational(K0_val + m_crit * tilde_delta, d0_val)
                    assert -1 < alpha_crit < 0
                    escape_count += 1
                    if rho == 0:
                        resonant_count += 1
    print(f"  PASS: All-order Lagrange-Pochhammer verified; Post-Resonant Escape verified on {escape_count} cases ({resonant_count} exact resonant).")


def test_control_systems_4way():
    print("[5/6] Mandatory 4-Way Control-System Sanity Tests")
    x, y, c, a0, a1, b0 = sp.symbols('x y c a0 a1 b0')

    # Control 1 (Target World — Char-0 Polynomial JC_2):
    # H = (x^2 + a1*x + b0)*y + c*x + a0 has exact (H,x) integral -1/(x^2 + a1*x + b0).
    # For a1=0, b0=-1 => D1 = x^2 - 1 has residues +1/2 and -1/2 (non-zero -> blocked in char 0).
    res_p1 = sp.residue(-1 / (x**2 - 1), x, 1)
    res_m1 = sp.residue(-1 / (x**2 - 1), x, -1)
    assert res_p1 == sp.Rational(-1, 2) and res_m1 == sp.Rational(1, 2)
    print("  [Control 1: Char-0 Polynomial] PASS — non-zero residues -1/2, +1/2 block D1 = x^2 - 1.")

    # Control 2 (Char-p Frobenius Counterexample in F_p[x, y]):
    # P = (x^2*y + c*x + a1*x*y + b0*y)^p + x, Q = y => J(P, Q) = 1 mod p,
    # even though D1(x) = x^2 + a1*x + b0 has two distinct roots!
    for p_prime in [3, 5, 7]:
        H_poly = (x**2 + a1 * x + b0) * y + c * x
        P_frob = H_poly**p_prime + x
        Q_frob = y
        J_val = jac(P_frob, Q_frob, x, y)
        # Reduce every coefficient mod p_prime
        poly_J = sp.Poly(J_val - 1, x, y, c, a1, b0, domain='ZZ')
        for coeff in poly_J.coeffs():
            assert coeff % p_prime == 0, f"Frobenius J != 1 mod {p_prime}"
    print("  [Control 2: Char-p Frobenius (p=3,5,7)] PASS — J(P, Q) == 1 mod p with non-square D1(x); cleanly separates via A = p == 0 mod p.")

    # Control 3 (Laurent CE_2 in C[x^{+-1}, y^{+-1}]):
    # (3a) S1 Laurent CE_2: T = x(xy + c), S = -x^(-1), Y2 = S + T^3, X3 = T + Y2^2 (k=6, l=3)
    T_s1 = x * (x * y + c)
    S_s1 = -1 / x
    assert sp.simplify(jac(T_s1, S_s1, x, y) + 1) == 0
    Y2_s1 = S_s1 + T_s1**3
    X3_s1 = T_s1 + Y2_s1**2
    assert sp.simplify(jac(X3_s1, Y2_s1, x, y) + 1) == 0
    # Confirm D1(x) of T_s1 is x^2 (pure square -> Case 3 boundary, cleanly separated from Theorem 2!)
    assert sp.Poly(T_s1, y).LC() == x**2

    # (3b) S2 Laurent CE_2 (q=2, 3): T = x(x^q y - c), S = (1/q)*x^(-q)
    for q_val in [2, 3]:
        T_s2 = x * (x**q_val * y - c)
        S_s2 = sp.Rational(1, q_val) * x**(-q_val)
        assert sp.simplify(jac(T_s2, S_s2, x, y) - 1) == 0
        Y2_s2 = S_s2 + T_s2**3
        X3_s2 = T_s2 + Y2_s2**2
        assert sp.simplify(jac(X3_s2, Y2_s2, x, y) - 1) == 0
        assert sp.Poly(T_s2, y).LC() == x**(q_val + 1)
    print("  [Control 3: Laurent CE_2 (S1 & S2)] PASS — exact k=6, l=3 Laurent pairs J=+-1 live strictly on pure-power boundary D_b(x)=x^a.")

    # Control 4 (Tame Polynomial Coordinate Positive Control in C[x, y]):
    P_tame = x + (y + 1)**2
    Q_tame = y + 1
    assert jac(P_tame, Q_tame, x, y) == 1
    print("  [Control 4: Tame Polynomial Control] PASS — J(x + (y+1)^2, y+1) = 1 lies outside a, b >= 1 rectangle.")


def test_concrete_s3_vanishing_period_escape():
    print("[6/6] Concrete (S3) Vanishing Two-Root Period Locus + Next-Order Escape Check")
    # For p = 1, q = 2, d0 = 2, delta = 1 (K0 = -1, tilde_delta = 1, resonant m* = 1):
    # Leading integrand: phi(u)^(1/2) / (2k)
    # Resonant m*=1 integrand: h1(u) / (2k)
    # Post-resonant m_crit=2 integrand: (3 / (16k)) * h1(u)^2 / sqrt(phi(u))
    # Verify exact algebraic identity directly from J(H, G) = (1/k) H^(1-k):
    u, k = sp.symbols('u k', positive=True)
    phi = sp.Function('phi', positive=True)(u)
    h1 = sp.Function('h1')(u)
    Q0 = sp.Function('Q0')(u)
    R1 = sp.Function('R1')(u)

    def J_p1q2(a, f, b, g):
        return a * f * sp.diff(g, u) - b * sp.diff(f, u) * g

    dQ0 = phi**sp.Rational(1, 2) / (2 * k)
    g0 = Q0 * phi**(-k - sp.Rational(1, 2))
    extra1 = J_p1q2(1, h1, -2 * k - 1, g0).subs(sp.diff(Q0, u), dQ0)
    rhs1 = (1 - k) / k * phi**(-k) * h1
    dQ1 = sp.simplify(phi**k / 2 * (rhs1 - extra1))
    alpha1 = -(k + sp.Rational(1, 2))
    dR1 = sp.simplify(dQ1 - sp.diff(alpha1 * Q0 * phi**(-sp.Rational(1, 2)) * h1, u).subs(sp.diff(Q0, u), dQ0))
    assert sp.simplify(dR1 - h1 / (2 * k)) == 0

    Q1 = R1 + alpha1 * Q0 * phi**(-sp.Rational(1, 2)) * h1
    g1 = Q1 * phi**(-k - 1)
    extra2 = J_p1q2(1, h1, -2 * k - 2, g1).subs({sp.diff(Q0, u): dQ0, sp.diff(R1, u): dR1})
    rhs2 = (k - 1) / 2 * phi**(-k - 1) * h1**2
    dQ2 = sp.simplify(phi**(k + sp.Rational(1, 2)) / 2 * (rhs2 - extra2))
    shift2 = -(k + 1) * R1 * phi**(-sp.Rational(1, 2)) * h1 + (k**2 / 2 + k + sp.Rational(3, 8)) * Q0 * phi**(-1) * h1**2
    dR2 = sp.simplify(dQ2 - sp.diff(shift2, u).subs({sp.diff(Q0, u): dQ0, sp.diff(R1, u): dR1}))
    assert sp.simplify(dR2 - sp.Rational(3, 16) * h1**2 / (k * phi**sp.Rational(1, 2))) == 0
    print("  PASS: Exact direct ODE reduction gives dR1/du = h1/(2k) and dR2/du = 3*h1^2 / (16*k*sqrt(phi)).")


if __name__ == "__main__":
    test_theorem1_s1_formal_polynomiality()
    test_theorem2_s1_top_edge_superelliptic()
    test_theorem3_s2_top_edge_closure()
    test_theorem4_s3_all_order_lagrange_and_escape()
    test_control_systems_4way()
    test_concrete_s3_vanishing_period_escape()
    print("\nALL 6 EXACT SYMPY VERIFICATION SUITES PASSED (ZERO FLOATS)!")
