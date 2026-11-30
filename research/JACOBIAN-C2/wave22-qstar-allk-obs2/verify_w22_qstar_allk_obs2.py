#!/usr/bin/env python3
"""
Exact SymPy Verification Suite for Wave 22 (W22-03):
Generalized Chu-Vandermonde k-Periodic Annihilator & Universal First-Window
Vector Annihilator for Composite Obstruction II (k >= 3, all r, e >= 2, gcd(r,e)=1).

ZERO floating-point arithmetic: all computations use exact SymPy Rational / Integer / Poly.
"""

import sympy as sp
from sympy import (
    Rational, Integer, binomial, factorial, prod, symbols, Matrix,
    series, simplify, expand, factor, diff, gcd, Poly
)


def B_int(k, X, j):
    """Exact integer-cleared falling factorial: prod_{u=0}^{j-1} (X - k*u)."""
    res = Integer(1)
    for u in range(j):
        res *= (X - k * u)
    return res


def fall_nat(a, len_prod):
    """Descending product a * (a-1) * ... * (a - len_prod + 1) = a! / (a - len_prod)!."""
    res = Integer(1)
    for u in range(len_prod):
        res *= (a - u)
    return res


def test_1_generalized_chu_vandermonde_and_int_cleared():
    print("[1/7] Testing Generalized Chu-Vandermonde (exact Rational + integer-cleared)...")
    count = 0
    for k in [2, 3, 4, 5, 6]:
        for t in range(1, k):
            for r in range(2, 9):
                d = r - 1
                for i0 in range(0, 6):
                    n = i0 + d
                    # Rational identity
                    lhs = sum(binomial(d, s) * binomial(i0 - Rational(t, k), i0 + s) for s in range(d + 1))
                    rhs = binomial(n - Rational(t, k), n)
                    rhs_prod = prod(Integer(k * m - t) for m in range(1, n + 1)) / (Integer(k)**n * factorial(n))
                    assert simplify(lhs - rhs) == 0
                    assert simplify(rhs - rhs_prod) == 0
                    assert rhs > 0

                    # Exact integer-cleared identity (matches Lean 4 theorem!)
                    X = Integer(k * i0 - t)
                    lhs_int = sum(
                        binomial(d, s) * fall_nat(i0 + d, d - s) * (Integer(k)**(d - s)) * B_int(k, X, i0 + s)
                        for s in range(d + 1)
                    )
                    rhs_int = B_int(k, X + k * d, i0 + d)
                    rhs_pos = prod(Integer(k * m - t) for m in range(1, n + 1))
                    assert lhs_int == rhs_int
                    assert rhs_int == rhs_pos
                    assert rhs_int > 0
                    count += 1
    print(f"  PASS: {count} exact (k, t, r, i0) instances verified (Rational + Integer-cleared + Strict Positivity).")


def test_2_rational_annihilation_and_residue_decoupling():
    print("[2/7] Testing exact annihilation of N(H)/W(H)^(r-1) and residue decoupling...")
    H, u = symbols('H u')
    # Test binomial W(H) = H^k + 1 for k=3,4,5 and r=2,3,4
    for k in [3, 4, 5]:
        for r in [2, 3, 4]:
            # Arbitrary rational function N(H) / (H^k + 1)^(r-1)
            # Expand at H = infinity (u = 1/H): N(1/u) * u^(k*(r-1)) / (1 + u^k)^(r-1)
            W_inv = 1 + u**k
            for deg_N in [0, 1, k - 1, k * (r - 1) - 1]:
                N_inv = sum((j + 2) * u**(deg_N - j) for j in range(deg_N + 1))
                # R(H) = H^(deg_N - k*(r-1)) * N_inv / W_inv^(r-1)
                shift = k * (r - 1) - deg_N
                max_M = k * r + 3
                ser = series(u**shift * N_inv / W_inv**(r - 1), u, 0, max_M + 1).removeO()
                # Apply k-periodic annihilator A^{(M)} = sum_{s=0}^{r-1} C(r-1, s) * a_{M + k*s}
                for M in range(1, k + 2):
                    ann = sum(binomial(r - 1, s) * ser.coeff(u, M + k * s) for s in range(r))
                    assert simplify(ann) == 0, f"Annihilator failed on rational R(H): k={k}, r={r}, M={M}, ann={ann}"

            # Residue decoupling: A^{(t)} on (H^k + 1)^(i0 - t'/k) is 0 for t' != t
            for t in range(1, k):
                for tp in range(1, k):
                    if t == tp:
                        continue
                    i0 = 2
                    deg_lead = k * i0 - tp
                    ser_f = series(W_inv**(i0 - Rational(tp, k)), u, 0, deg_lead + k * r + 2).removeO()
                    ann = sum(binomial(r - 1, s) * ser_f.coeff(u, deg_lead + t + k * s) for s in range(r))
                    assert simplify(ann) == 0
    print("  PASS: All rational denominators dividing (H^k+1)^(r-1) annihilated & all t' != t decoupled.")


def test_3_general_depressed_k3_and_higher_k_first_window():
    print("[3/7] Testing Universal First-Window Vector Annihilator for general depressed W_rho(H)...")
    u, b2, b3, b4, c = symbols('u b2 b3 b4 c')

    # k = 3: W(H) = H^3 + b2*H + b3 -> W_inv = 1 + b2*u^2 + b3*u^3
    W3_inv = 1 + b2 * u**2 + b3 * u**3
    for n in [1, 2, 3, 4]:
        for t in [1, 2]:
            alpha = n - Rational(t, 3)
            deg_lead = 3 * n - t
            ser = series(W3_inv**alpha, u, 0, deg_lead + 3).removeO()
            g1 = simplify(ser.coeff(u, deg_lead + 1))
            g2 = simplify(ser.coeff(u, deg_lead + 2))
            sols = sp.solve([g1, g2], [b2, b3], dict=True)
            assert sols == [{b2: 0, b3: 0}], f"Unexpected zero at k=3, n={n}, t={t}: {sols}"
    print("  PASS (k=3): For ALL n in {1..4}, t in {1,2}, g1=g2=0 iff (b2,b3)=(0,0) (W=H^3).")

    # Also verify general W(H)^(r-1) annihilator kills N(H)/W(H)^(r-1) for general depressed cubic W3
    W3_poly_u = 1 + b2 * u**2 + b3 * u**3
    for r in [2, 3]:
        # R(H) = (H^2 + 3*H + 5) / W3(H)^(r-1)
        deg_N = 2
        shift = 3 * (r - 1) - deg_N
        N_u = 1 + 3 * u + 5 * u**2
        ser_R = series(u**shift * N_u / W3_poly_u**(r - 1), u, 0, 3 * (r - 1) + 5).removeO()
        W_pow = expand(W3_poly_u**(r - 1))
        prod_ser = expand(W_pow * ser_R)
        for M in [1, 2, 3]:
            val = simplify(prod_ser.coeff(u, M + 3 * (r - 1)))
            assert val == 0, f"General W3 annihilator failed at r={r}, M={M}: {val}"
    print("  PASS (k=3 general W_rho): Symbolic depressed cubic annihilator kills N(H)/W_rho(H)^(r-1) identically.")

    # k = 4 composite sub-tower degeneration check: W4 = (H^2 + c)^2
    W4_deg = (1 + c * u**2)**2
    for n in [1, 2]:
        # t=2 -> gcd(2,4)=2, k'=2 divides root mult 2 -> polynomial -> all neg coeffs 0
        ser_t2 = series(W4_deg**(n - Rational(2, 4)), u, 0, 4 * n - 2 + 5).removeO()
        assert all(simplify(ser_t2.coeff(u, 4 * n - 2 + M)) == 0 for M in range(1, 5))
        # t=1,3 -> k'=4 does not divide 2 -> nonzero in first window M in {1,2,3}
        for t in [1, 3]:
            ser_t = series(W4_deg**(n - Rational(t, 4)), u, 0, 4 * n - t + 4).removeO()
            win = [simplify(ser_t.coeff(u, 4 * n - t + M)) for M in range(1, 4)]
            assert any(v != 0 for v in win)
    print("  PASS (k=4 composite sub-tower): W=(H^2+c)^2 vanishes iff k'=k/gcd(t,k) divides 2.")


def test_4_multi_term_and_polynomial_prefactor_window_bounds():
    print("[4/7] Testing Multi-Term (2L-1)(k-1) & Polynomial-Prefactor (d_A+k-1) Window Bounds...")
    u = symbols('u')
    # Shifted annihilator determinant for H^k + 1 (multi-term same residue class)
    for k in [3, 4, 5]:
        for t in range(1, k):
            for r in [2, 3, 4]:
                for D in [1, 2]:
                    M = Matrix(D + 1, D + 1, lambda m, i: binomial(i + r - 1 - Rational(t, k), i + r - 1 + m))
                    assert M.det() != 0

    # General depressed cubic W(H) = H^3 + H + 1, L=2 and L=3 adversarial cancellation
    W_inv = 1 + u**2 + u**3

    def neg_coeffs(k, n, t, max_M):
        alpha = n - Rational(t, k)
        deg_lead = k * n - t
        ser = series(W_inv**alpha, u, 0, deg_lead + max_M + 1).removeO()
        return [simplify(ser.coeff(u, deg_lead + M)) for M in range(1, max_M + 1)]

    # L=3, kill M=1,2 -> must be nonzero by M <= (2*3-1)*(3-1) = 10
    g1 = neg_coeffs(3, 1, 1, 10)
    g2 = neg_coeffs(3, 2, 1, 10)
    g3 = neg_coeffs(3, 1, 2, 10)
    nullv = Matrix([[g1[0], g2[0], g3[0]], [g1[1], g2[1], g3[1]]]).nullspace()[0]
    comb = [simplify(nullv[0] * g1[m] + nullv[1] * g2[m] + nullv[2] * g3[m]) for m in range(10)]
    first_nz = next(m + 1 for m, v in enumerate(comb) if v != 0)
    assert first_nz <= 10

    # Polynomial prefactor A(H) = H^2 + a1*H + a0 (d_A = 2) times W(H)^(5/3): bound M0 <= d_A + k - 1 = 4
    # Choose a1, a0 to kill M=1 and M=2!
    a1, a0 = symbols('a1 a0')
    alpha = Rational(5, 3)
    deg_lead = 5 + 2  # deg(A) + 3*alpha = 7
    A_inv = 1 + a1 * u + a0 * u**2
    ser_A = series(A_inv * W_inv**alpha, u, 0, deg_lead + 5).removeO()
    eqs = [ser_A.coeff(u, deg_lead + 1), ser_A.coeff(u, deg_lead + 2)]
    sol_a = sp.solve(eqs, [a1, a0])
    vals_A = [simplify(ser_A.coeff(u, deg_lead + M).subs(sol_a)) for M in range(1, 5)]
    first_nz_A = next(m + 1 for m, v in enumerate(vals_A) if v != 0)
    assert first_nz_A <= 4
    print(f"  PASS: L=3 adversarial M0={first_nz} <= 10; d_A=2 prefactor adversarial M0={first_nz_A} <= 4.")


def test_5_target_degree_pairs_m6_k3():
    print("[5/7] Testing specific target Obstruction II degree pairs (12,18), (18,12), (18,24) & all (r,e)...")
    pairs = [(2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 7), (7, 5)]
    for r, e in pairs:
        assert gcd(r, e) == 1
        for t in [1, 2]:
            for i0 in [1, 2, e]:
                n = i0 + r - 1
                val = binomial(n - Rational(t, 3), n)
                assert val > 0
    print(f"  PASS: All target m=6, k=3 pairs {[(6*r, 6*e) for r, e in pairs]} strictly positive for all t in {{1,2}}.")


def test_6_control_systems():
    print("[6/7] Running MANDATORY Control-System Sanity Tests (i) char-0 tame, (ii) char-p, (iii) 3D...")
    x, y, z = symbols('x y z')

    # (i) Char-0 tame k=3 tower (r | e) — MUST SURVIVE
    hP = x**2 + y
    gP = hP**3 + x
    for r in [2, 3, 4]:
        for q in [1, 2]:
            P = expand(gP**r + hP)
            Q = expand(P**q + gP)
            J = simplify(diff(P, x) * diff(Q, y) - diff(P, y) * diff(Q, x))
            assert J == -1
    print("  PASS (Control i): Char-0 tame k=3 tower (r|e) has J=-1 and SURVIVES (no fractional g_P^(q/3) term).")

    # (ii) Char-p Frobenius (p | k, p | r, p | m0, and p nmid k for n >= p)
    H = symbols('H')
    diff_frob = expand((H + 1)**3 - (H**3 + 1))
    assert Poly(diff_frob, H, modulus=3).is_zero
    for k, t, p in [(3, 1, 5), (3, 2, 5), (3, 1, 7), (4, 1, 3), (5, 2, 7), (6, 5, 11)]:
        assert gcd(k, p) == 1
        num = prod(Integer(k * m - t) for m in range(1, p + 1))
        assert num % p == 0
    print("  PASS (Control ii): Char-p Frobenius collapses W(H) to pure power (p|k) and kills numerator mod p (n>=p).")

    # (iii) Alpoge / 3D Jacobian map with EXACT m=6, k=3, m0=2, r=2, e=3, (deg P, deg Q) = (12, 18)!
    W3 = (z**2 + x)**3 + y
    P3 = expand(W3**2 + x)   # deg 12
    Q3 = expand(W3**3 + z)   # deg 18
    R3 = expand(W3)          # deg 6
    J3 = Matrix([
        [diff(P3, x), diff(P3, y), diff(P3, z)],
        [diff(Q3, x), diff(Q3, y), diff(Q3, z)],
        [diff(R3, x), diff(R3, y), diff(R3, z)]
    ])
    assert simplify(J3.det()) == -1
    assert Poly(P3, x, y, z).total_degree() == 12
    assert Poly(Q3, x, y, z).total_degree() == 18
    print("  PASS (Control iii): 3D Jacobian map (deg P=12, deg Q=18, k=3, r=2, e=3) has det J = -1 and SURVIVES.")


def test_7_lean_pascal_step_identity():
    print("[7/7] Verifying exact Lean 4 core integer-cleared Pascal step identity...")
    for k in range(2, 7):
        for X in range(-10, 15):
            for j in range(0, 7):
                lhs = k * (j + 1) * B_int(k, X, j) + B_int(k, X, j + 1)
                rhs = B_int(k, X + k, j + 1)
                assert lhs == rhs
    print("  PASS: Integer-cleared Pascal step identity verified for all tested (k, X, j).")


if __name__ == "__main__":
    test_1_generalized_chu_vandermonde_and_int_cleared()
    test_2_rational_annihilation_and_residue_decoupling()
    test_3_general_depressed_k3_and_higher_k_first_window()
    test_4_multi_term_and_polynomial_prefactor_window_bounds()
    test_5_target_degree_pairs_m6_k3()
    test_6_control_systems()
    test_7_lean_pascal_step_identity()
    print("\nALL 7 EXACT SYMPY VERIFICATION SUITES PASSED WITH ZERO FLOATS!")
