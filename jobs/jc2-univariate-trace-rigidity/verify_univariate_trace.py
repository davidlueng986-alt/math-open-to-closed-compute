#!/usr/bin/env python3
"""
Reproducible exact symbolic verification for the Univariate-Trace Rigidity Theorem
for the 2D Jacobian Conjecture over any field K of characteristic 0.
"""
import sympy as sp


def test_monge_ampere_and_shear():
    x, y, u, v = sp.symbols('x y u v')
    a0, a1, a2, a3, a4, b0, b1, b2, c0, c1, c2 = sp.symbols(
        'a0 a1 a2 a3 a4 b0 b1 b2 c0 c1 c2'
    )
    h = b2 * x**2 + b1 * x + b0
    H0 = sp.integrate(h, x) + c0
    H0_int = sp.integrate(H0, x)
    H = a4 * y**4 + (a3 * x + c1) * y**3 + (a2 * x**2 + c2 * x) * y**2 + a1 * x * y + a0 * x**3

    P = H0 + sp.diff(H, y)
    Q = -sp.diff(H, x)
    J = sp.Matrix([[sp.diff(P, x), sp.diff(P, y)], [sp.diff(Q, x), sp.diff(Q, y)]])
    assert sp.simplify(J.trace() - h) == 0
    ma = sp.diff(H, x, 2) * sp.diff(H, y, 2) - sp.diff(H, x, y)**2 - h * sp.diff(H, x, y)
    assert sp.simplify(J.det() - ma) == 0

    H_tilde = sp.expand(H.subs(y, y - u * x - v) - u * H0_int)
    ma_tilde = (
        sp.diff(H_tilde, x, 2) * sp.diff(H_tilde, y, 2)
        - sp.diff(H_tilde, x, y)**2
        - h * sp.diff(H_tilde, x, y)
    )
    assert sp.simplify(ma_tilde - ma.subs(y, y - u * x - v)) == 0
    print("[PASS] 1-2. Monge-Ampere PDE & affine shear invariance")


def test_explicit_inverses():
    x, y, X, Y = sp.symbols('x y X Y')
    alpha, beta, gamma, delta, kappa, c, c0, d0, h0, h1, h2 = sp.symbols(
        'alpha beta gamma delta kappa c c0 d0 h0 h1 h2'
    )

    a0_1 = h2 * x**3 + h1 * x**2 + h0 * x
    h_1 = -alpha - kappa / alpha
    H0_1 = h_1 * x + c0
    H_1 = (alpha * x + beta) * y + a0_1
    P_1 = sp.expand(H0_1 + sp.diff(H_1, y))
    Q_1 = sp.expand(-sp.diff(H_1, x))
    R_1 = -(alpha / kappa) * (X - c0 - beta)
    S_1 = -(1 / alpha) * (Y + sp.diff(a0_1, x).subs(x, R_1))
    assert sp.simplify(R_1.subs({X: P_1, Y: Q_1}) - x) == 0
    assert sp.simplify(S_1.subs({X: P_1, Y: Q_1}) - y) == 0
    assert sp.simplify(P_1.subs({x: R_1, y: S_1}) - X) == 0
    assert sp.simplify(Q_1.subs({x: R_1, y: S_1}) - Y) == 0

    h_2 = h2 * x**2 + h1 * x + h0
    H0_2 = sp.integrate(h_2, x) + c0
    a0_pp_2 = (kappa + alpha**2 + alpha * h_2) / (2 * c)
    a0_p_2 = sp.integrate(a0_pp_2, x) + d0
    a0_2 = sp.integrate(a0_p_2, x)
    H_2 = c * y**2 + (alpha * x + beta) * y + a0_2
    P_2 = sp.expand(H0_2 + sp.diff(H_2, y))
    Q_2 = sp.expand(-sp.diff(H_2, x))
    const_2 = alpha * (c0 + beta) - 2 * c * d0
    R_2 = -(alpha * X + 2 * c * Y - const_2) / kappa
    S_2 = (X - H0_2.subs(x, R_2) - alpha * R_2 - beta) / (2 * c)
    assert sp.simplify(R_2.subs({X: P_2, Y: Q_2}) - x) == 0
    assert sp.simplify(S_2.subs({X: P_2, Y: Q_2}) - y) == 0
    assert sp.simplify(P_2.subs({x: R_2, y: S_2}) - X) == 0
    assert sp.simplify(Q_2.subs({x: R_2, y: S_2}) - Y) == 0

    g2, g3, g4 = sp.symbols('g2 g3 g4')
    g_y = g4 * y**4 + g3 * y**3 + g2 * y**2
    H_3 = g_y + (alpha * x + beta) * y + (gamma * x + delta)
    h_3 = -alpha - kappa / alpha
    H0_3 = h_3 * x + c0
    P_3 = sp.expand(H0_3 + sp.diff(H_3, y))
    Q_3 = sp.expand(-sp.diff(H_3, x))
    S_3 = -(Y + gamma) / alpha
    R_3 = -(alpha / kappa) * (X - c0 - beta - sp.diff(g_y, y).subs(y, S_3))
    assert sp.simplify(R_3.subs({X: P_3, Y: Q_3}) - x) == 0
    assert sp.simplify(S_3.subs({X: P_3, Y: Q_3}) - y) == 0
    assert sp.simplify(P_3.subs({x: R_3, y: S_3}) - X) == 0
    assert sp.simplify(Q_3.subs({x: R_3, y: S_3}) - Y) == 0
    print("[PASS] 3. Explicit polynomial inverses for m=1, m=2, and m>=3 sub-critical")


def test_case_iii_identity():
    d, n, k, cn, cnk = sp.symbols('d n k cn cnk')
    ggpp = cn * cnk * ((n - k) * (n - k - 1) + n * (n - 1))
    gp2 = 2 * n * (n - k) * cn * cnk
    tgpgpp = n * (n - k) * ((n - k - 1) + (n - 1)) * cn * cnk
    H_coeff = d * n * (d * n + 1) * ggpp - (d * n - d + 1)**2 * gp2 - d * (d - 1) * tgpgpp
    R_coeff = (-n * cn) * cnk * ((d * n - d + 1) * (n - k) - d * (n - k) * (n - k - 1))
    expected = n * (d * k + 1) * (d * k * (n - 1) + k - n) * cn * cnk
    assert sp.simplify(H_coeff - R_coeff - expected) == 0

    x, y = sp.symbols('x y')
    for d_val in range(2, 6):
        for n_val in range(2, 6):
            for k_val in range(1, n_val):
                F0 = cn * x**n_val * y + cnk * x**(n_val - k_val) * y**(k_val * d_val + 1)
                gam = -n_val * cn
                expr = sp.expand(
                    sp.diff(F0, x, 2) * sp.diff(F0, y, 2)
                    - sp.diff(F0, x, y)**2
                    - gam * x**(n_val - 1) * sp.diff(F0, x, y)
                )
                got = sp.Poly(expr, x, y).coeff_monomial(
                    x**(2 * n_val - 2 - k_val) * y**(k_val * d_val)
                )
                exp_val = expected.subs({d: d_val, n: n_val, k: k_val})
                assert sp.simplify(got - exp_val) == 0
                assert d_val * k_val * (n_val - 1) + k_val - n_val > 0
    print("[PASS] 4. Case (iii) universal downward-induction identity & positivity")


def test_separable_sharpness():
    x, y, X, Y = sp.symbols('x y X Y')
    P = y - 3 * x**2
    Q = sp.Rational(1, 2) * (y - 3 * x**2)**2 - x
    J = sp.Matrix([[sp.diff(P, x), sp.diff(P, y)], [sp.diff(Q, x), sp.diff(Q, y)]])
    assert sp.simplify(J.det() - 1) == 0
    assert sp.simplify(J.trace() - (y - 3 * x**2 - 6 * x)) == 0
    R = sp.Rational(1, 2) * X**2 - Y
    S = X + 3 * R**2
    assert sp.simplify(R.subs({X: P, Y: Q}) - x) == 0
    assert sp.simplify(S.subs({X: P, Y: Q}) - y) == 0
    assert sp.simplify(P.subs({x: R, y: S}) - X) == 0
    assert sp.simplify(Q.subs({x: R, y: S}) - Y) == 0
    print("[PASS] 5. Separable-trace Jung-length-2 sharpness witness")


if __name__ == "__main__":
    test_monge_ampere_and_shear()
    test_explicit_inverses()
    test_case_iii_identity()
    test_separable_sharpness()
    print("ALL VERIFICATION CHECKS PASSED.")
