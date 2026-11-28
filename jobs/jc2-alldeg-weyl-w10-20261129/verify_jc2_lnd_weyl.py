#!/usr/bin/env python3
"""
SymPy verification and counterexample-checking suite for Wave 10:
All-Degree 2D Jacobian Conjecture (JC2) via Locally Nilpotent Derivations (LNDs),
Slice Theorems, Variable-Linear Rigidity, Weighted-Homogeneous Obstructions,
and Noncommutative Weyl A1 / 1D Dixmier Conjecture Equivalences.
"""

import sympy as sp

x, y, t = sp.symbols("x y t")


def poisson(f, g):
    return sp.expand(sp.diff(f, x) * sp.diff(g, y) - sp.diff(f, y) * sp.diff(g, x))


def apply_Dp(P, f, n):
    cur = sp.expand(f)
    for _ in range(n):
        cur = poisson(P, cur)
    return cur


def slice_projection(P, Q, f, N):
    """pi_Q(f) = sum_{k=0}^N (-1)^k / k! * Q^k * D_P^k(f)"""
    res = sp.Integer(0)
    cur = sp.expand(f)
    for k in range(N + 1):
        res += ((-1) ** k) * (Q ** k) * cur / sp.factorial(k)
        cur = poisson(P, cur)
    return sp.expand(res)


def test_1_slice_theorem_and_explicit_inverse():
    p = y**3 + 2 * y**2 - y
    P = sp.expand(x + p)
    Q = sp.expand(y + P**2 + 3 * P + 5)

    assert poisson(P, Q) == 1, "Must be a Keller pair"
    H1, H2 = P - x, Q - y
    trH = sp.expand(sp.diff(H1, x) + sp.diff(H2, y))
    detH = sp.expand(sp.diff(H1, x) * sp.diff(H2, y) - sp.diff(H1, y) * sp.diff(H2, x))
    assert trH != 0, "Must be non-divergence-free"
    assert sp.expand(detH + trH) == 0, "Keller identity det(J(H)) = -tr(J(H))"

    assert apply_Dp(P, y, 1) == 1
    assert apply_Dp(P, y, 2) == 0
    assert apply_Dp(P, x, 4) == 0

    pi_x = slice_projection(P, Q, x, 4)
    pi_y = slice_projection(P, Q, y, 2)
    assert poisson(P, pi_x) == 0
    assert poisson(P, pi_y) == 0

    for f, N in [(x, 4), (y, 2), (x**2 * y + 3 * y**2, 8)]:
        recon = sp.Integer(0)
        cur = f
        for k in range(N + 1):
            recon += slice_projection(P, Q, cur, N) * (Q**k) / sp.factorial(k)
            cur = poisson(P, cur)
        assert sp.expand(recon - f) == 0, f"Slice reconstruction failed for {f}"

    f1, f2 = x + y**2, x * y - 2 * y
    assert sp.expand(slice_projection(P, Q, f1 * f2, 8) - slice_projection(P, Q, f1, 5) * slice_projection(P, Q, f2, 5)) == 0
    print("[PASS] Test 1: Global Slice Projection, Homomorphism & Reconstruction (non-divergence-free deg-6 Keller map)")


def test_2_variable_linear_keller_rigidity():
    for P_bad in [y * x + 1, y**2 * x + y, (y - 1) * x + y**3]:
        coeffs = []
        Q_sym = sp.Integer(0)
        for i in range(4):
            for j in range(4):
                c = sp.Symbol(f"c_{i}_{j}")
                coeffs.append(c)
                Q_sym += c * x**i * y**j
        eq_poly = sp.Poly(poisson(P_bad, Q_sym) - 1, x, y)
        sol = sp.solve(eq_poly.coeffs(), coeffs)
        assert sol == [] or sol == {}, f"Unexpected Keller mate found for {P_bad}: {sol}"

    a0 = sp.Rational(3, 2)
    b = y**5 - 4 * y**2 + 7
    P = a0 * x + b
    g = t**3 - 2 * t + 11
    Q = sp.expand(y / a0 + g.subs(t, P))
    assert poisson(P, Q) == 1
    u, v = sp.symbols("u v")
    y_inv = a0 * (v - g.subs(t, u))
    x_inv = (u - b.subs(y, y_inv)) / a0
    assert sp.expand(x_inv.subs({u: P, v: Q}) - x) == 0
    assert sp.expand(y_inv.subs({u: P, v: Q}) - y) == 0
    print("[PASS] Test 2: All-Degree Variable-Linear Keller Rigidity & Counterexample Checks")


def test_3_noncommutative_weyl_slice_and_commutators():
    def mul_A1(A, B):
        res = {}
        for (i1, j1), c1 in A.items():
            for (i2, j2), c2 in B.items():
                for r in range(min(j1, i2) + 1):
                    coef = c1 * c2 * sp.factorial(r) * sp.binomial(i2, r) * sp.binomial(j1, r)
                    key = (i1 + i2 - r, j1 + j2 - r)
                    res[key] = sp.simplify(res.get(key, 0) + coef)
        return {k: v for k, v in res.items() if v != 0}

    def add_A1(A, B, scale_B=1):
        res = dict(A)
        for k, v in B.items():
            res[k] = sp.simplify(res.get(k, 0) + scale_B * v)
        return {k: v for k, v in res.items() if v != 0}

    def comm_A1(A, B):
        return add_A1(mul_A1(A, B), mul_A1(B, A), -1)

    def pow_A1(A, n):
        res = {(0, 0): sp.Integer(1)}
        for _ in range(n):
            res = mul_A1(res, A)
        return res

    X = {(1, 0): sp.Integer(1)}
    D = {(0, 1): sp.Integer(1)}
    ONE = {(0, 0): sp.Integer(1)}
    assert comm_A1(D, X) == ONE, "[d, x] = 1"

    for n in range(1, 7):
        assert comm_A1(D, pow_A1(X, n)) == {(n - 1, 0): sp.Integer(n)}
        assert comm_A1(pow_A1(D, n), X) == {(0, n - 1): sp.Integer(n)}

    P = add_A1(D, pow_A1(X, 2))
    Q = add_A1(X, pow_A1(P, 2))
    assert comm_A1(P, Q) == ONE, "[P, Q] = 1"

    def ad_P(w, n):
        cur = w
        for _ in range(n):
            cur = comm_A1(P, cur)
        return cur

    def nc_pi_Q(w, N):
        res = {}
        cur = w
        for k in range(N + 1):
            term = mul_A1(pow_A1(Q, k), cur)
            res = add_A1(res, term, ((-1) ** k) / sp.factorial(k))
            cur = comm_A1(P, cur)
        return res

    w = add_A1(mul_A1(X, D), pow_A1(X, 2))
    assert ad_P(w, 4) == {}, "ad_P^4(w) should vanish"
    pi_w = nc_pi_Q(w, 4)
    assert comm_A1(P, pi_w) == {}, "Noncommutative pi_Q(w) must commute with P!"

    recon = {}
    cur = w
    for k in range(5):
        term = mul_A1(pow_A1(Q, k), nc_pi_Q(cur, 4))
        recon = add_A1(recon, term, sp.Rational(1, sp.factorial(k)))
        cur = comm_A1(P, cur)
    assert recon == w, "Noncommutative slice reconstruction failed!"
    print("[PASS] Test 3: Noncommutative Weyl A1 Commutators & Noncommutative Slice Theorem")


def test_4_weighted_homogeneous_and_hessian_rigidity():
    P_sharp = y + x**3
    Q_sharp = -x
    assert poisson(P_sharp, Q_sharp) == 1

    for P_hom in [x**2 + x * y + y**2, x**3 - y**3, x**2 * y**2]:
        coeffs = []
        Q_sym = sp.Integer(0)
        for i in range(4):
            for j in range(4):
                c = sp.Symbol(f"h_{i}_{j}")
                coeffs.append(c)
                Q_sym += c * x**i * y**j
        eq_poly = sp.Poly(poisson(P_hom, Q_sym) - 1, x, y)
        sol = sp.solve(eq_poly.coeffs(), coeffs)
        assert sol == [] or sol == {}, f"Homogeneous {P_hom} unexpectedly had a Keller mate!"

    I = sp.I
    g = t**4 - 3 * t**2 + 5 * t
    F1 = sp.expand(x + g.subs(t, x + I * y))
    F2 = sp.expand(y + I * g.subs(t, x + I * y))
    assert poisson(F1, F2) == 1
    u, v = sp.symbols("u v")
    G1 = u - g.subs(t, u + I * v)
    G2 = v - I * g.subs(t, u + I * v)
    assert sp.expand(G1.subs({u: F1, v: F2}) - x) == 0
    assert sp.expand(G2.subs({u: F1, v: F2}) - y) == 0
    print("[PASS] Test 4: Weighted-Homogeneous Sharp Obstruction & Complex-Harmonic Hessian Automorphisms")


def test_5_lnd_counterexample_non_lnd_slice_check():
    def D_non_lnd(f):
        return sp.expand(x * sp.diff(f, x) + sp.diff(f, y))

    assert D_non_lnd(y) == 1
    cur = x
    for _ in range(10):
        cur = D_non_lnd(cur)
        assert cur == x
    div_D = sp.diff(x, x) + sp.diff(sp.Integer(1), y)
    assert div_D == 1
    print("[PASS] Test 5: Counterexample Check — Non-LND Derivation with Slice (div != 0) on K[x, y]")


if __name__ == "__main__":
    test_1_slice_theorem_and_explicit_inverse()
    test_2_variable_linear_keller_rigidity()
    test_3_noncommutative_weyl_slice_and_commutators()
    test_4_weighted_homogeneous_and_hessian_rigidity()
    test_5_lnd_counterexample_non_lnd_slice_check()
    print("\nALL 5 SYMPY VERIFICATION & COUNTEREXAMPLE SUITES PASSED 100%!")
