#!/usr/bin/env python3
"""
Wave 11 Verification Script for All-Degree 2D Jacobian Conjecture (JC2):
  (A) Divergence-Free Derivations with a Slice, Taylor-Slice Projection,
      Coordinate-Frame Identity, and 3 Sharp Counterexamples.
  (B) All-Degree 2D Symmetric-Jacobian / Hessian Reduction,
      2D Gordan-Noether Rigidity, and Explicit Global Inverse (BCW Degree Rigidity).
"""

import sympy as sp

x, y, u = sp.symbols('x y u')
I = sp.I


def jac(f, g):
    return sp.expand(sp.diff(f, x) * sp.diff(g, y) - sp.diff(f, y) * sp.diff(g, x))


def apply_D(a, b, f):
    return sp.together(a * sp.diff(f, x) + b * sp.diff(f, y))


def verify_part_A():
    print("=== PART (A): Divergence-Free Derivations with a Slice ===")

    # 1. Verify Hamiltonian derivation properties for a generic degree-3 polynomial P
    coeffs = sp.symbols('a0:10')
    P = (
        coeffs[0]
        + coeffs[1] * x + coeffs[2] * y
        + coeffs[3] * x**2 + coeffs[4] * x * y + coeffs[5] * y**2
        + coeffs[6] * x**3 + coeffs[7] * x**2 * y + coeffs[8] * x * y**2 + coeffs[9] * y**3
    )
    aP = -sp.diff(P, y)
    bP = sp.diff(P, x)
    div_DP = sp.expand(sp.diff(aP, x) + sp.diff(bP, y))
    assert div_DP == 0, f"Expected div(D_P) = 0, got {div_DP}"
    assert jac(P, P) == 0, "Expected D_P(P) = 0"
    print("[PASS] A1: Generic deg-3 Hamiltonian derivation D_P satisfies div(D_P) = 0 and D_P(P) = 0.")

    # 2. Verify commuting derivations [D_P, D_Q] = 0 and coordinate-frame identity
    #    for a non-linear tame Keller pair (P, Q) of degrees (3, 6)
    P_k = sp.expand(x + y**3)
    Q_k = sp.expand(y + P_k**2)
    assert jac(P_k, Q_k) == 1, "Expected J(P_k, Q_k) = 1"
    f_test = x**2 * y + 3 * x * y**2 - 5 * y**3 + 7 * x
    comm = sp.expand(jac(P_k, jac(Q_k, f_test)) - jac(Q_k, jac(P_k, f_test)))
    assert comm == 0, f"Expected [D_P, D_Q](f) = 0, got {comm}"
    fx_rec = sp.expand(sp.diff(Q_k, x) * jac(P_k, f_test) - sp.diff(P_k, x) * jac(Q_k, f_test))
    fy_rec = sp.expand(sp.diff(Q_k, y) * jac(P_k, f_test) - sp.diff(P_k, y) * jac(Q_k, f_test))
    assert sp.expand(fx_rec - sp.diff(f_test, x)) == 0
    assert sp.expand(fy_rec - sp.diff(f_test, y)) == 0
    print("[PASS] A2: Keller pair (P, Q) of deg (3, 6) satisfies [D_P, D_Q] = 0 and exact coordinate-frame identity.")

    # 3. Verify Taylor-Slice Projection telescoping identity:
    #    D(pi_{s, N}(f)) = ((-s)^N / N!) * D^{N+1}(f)
    #    Tested on the NON-LND derivation D = x*d_x + d_y with slice s = y
    a_ce3, b_ce3 = x, sp.Integer(1)
    s_ce3 = y
    f0 = x**2 * y + x * y**2
    for N in range(1, 5):
        pi_N = sp.Integer(0)
        cur = f0
        for k in range(N + 1):
            pi_N = sp.expand(pi_N + ((-s_ce3)**k / sp.factorial(k)) * cur)
            cur = sp.expand(apply_D(a_ce3, b_ce3, cur))
        lhs = sp.expand(apply_D(a_ce3, b_ce3, pi_N))
        rhs = sp.expand(((-s_ce3)**N / sp.factorial(N)) * cur)
        assert sp.expand(lhs - rhs) == 0, f"Telescoping identity failed at N={N}"
    print("[PASS] A3: Taylor-slice telescoping identity D(pi_{s,N}(f)) = ((-s)^N/N!) D^{N+1}(f) verified for N=1..4.")

    # 4. Verify Sharp Counterexample 1: Laurent div-free (non-exact) with POLYNOMIAL slice s = x*y, NOT LND
    a1, b1 = x, -y + 1 / x
    assert sp.together(sp.diff(a1, x) + sp.diff(b1, y)) == 0
    assert sp.together(apply_D(a1, b1, x * y)) == 1
    cur = x
    for n in range(1, 8):
        cur = sp.together(apply_D(a1, b1, cur))
        assert cur == x, f"Expected D1^{n}(x) = x, got {cur}"
    print("[PASS] A4 (CE1): Laurent div-free D = x d_x + (x^-1 - y) d_y has polynomial slice s = xy, div = 0, D^n(x) = x != 0.")

    # 5. Verify Sharp Counterexample 2: Exact POLYNOMIAL Hamiltonian D_P (P = x^2*y) with LAURENT slice s = 1/x, NOT LND
    P2 = x**2 * y
    a2, b2 = -sp.diff(P2, y), sp.diff(P2, x)
    assert sp.expand(sp.diff(a2, x) + sp.diff(b2, y)) == 0
    assert sp.together(apply_D(a2, b2, 1 / x)) == 1
    cur = x
    for n in range(1, 8):
        cur = sp.expand(apply_D(a2, b2, cur))
        expected = (-1)**n * sp.factorial(n) * x**(n + 1)
        assert sp.expand(cur - expected) == 0, f"Mismatch at n={n}: {cur} vs {expected}"
    print("[PASS] A5 (CE2): Polynomial Hamiltonian D_{x^2 y} = -x^2 d_x + 2xy d_y has Laurent slice s = x^-1, div = 0, D^n(x) = (-1)^n n! x^{n+1} != 0.")

    # 6. Verify Sharp Counterexample 3 (W10-02 baseline): Polynomial non-div-free with polynomial slice s = y, NOT LND
    assert sp.expand(sp.diff(a_ce3, x) + sp.diff(b_ce3, y)) == 1
    assert sp.expand(apply_D(a_ce3, b_ce3, y)) == 1
    cur = x
    for n in range(1, 8):
        cur = sp.expand(apply_D(a_ce3, b_ce3, cur))
        assert cur == x
    print("[PASS] A6 (CE3): Polynomial D = x d_x + d_y has div = 1 != 0, slice s = y, D^n(x) = x != 0.")


def verify_part_B():
    print("\n=== PART (B): 2D Symmetric-Jacobian / Hessian Reduction & BCW Degree Rigidity ===")

    # 1. Generic 2x2 determinant-trace-Cayley-Hamilton identity
    a, b, c, d = sp.symbols('a b c d')
    M = sp.Matrix([[a, b], [c, d]])
    I2 = sp.eye(2)
    assert sp.expand((I2 + M).det() - (1 + M.trace() + M.det())) == 0
    assert (M**2 - M.trace() * M + M.det() * I2).applyfunc(sp.expand) == sp.zeros(2, 2)
    print("[PASS] B1: Generic 2x2 identities det(I + M) = 1 + tr(M) + det(M) and Cayley-Hamilton verified.")

    # 2. All-degree 2D nilpotent-Hessian family H(x, y) = phi(x + eps*I*y) for degrees 2..6
    c_syms = sp.symbols('c2:7')
    for eps in (1, -1):
        phi = sum(c_syms[k - 2] * u**k for k in range(2, 7))
        H = sp.expand(phi.subs(u, x + eps * I * y))
        Hx = sp.expand(sp.diff(H, x))
        Hy = sp.expand(sp.diff(H, y))
        Hxx = sp.expand(sp.diff(Hx, x))
        Hxy = sp.expand(sp.diff(Hx, y))
        Hyy = sp.expand(sp.diff(Hy, y))
        assert sp.expand(Hxx + Hyy) == 0, "Expected Delta H = 0"
        assert sp.expand(Hxx * Hyy - Hxy**2) == 0, "Expected det(Hess(H)) = 0"
        Hess = sp.Matrix([[Hxx, Hxy], [Hxy, Hyy]])
        assert (Hess**2).applyfunc(sp.expand) == sp.zeros(2, 2), "Expected Hess(H)^2 = 0"
        assert sp.expand((I2 + Hess).det()) == 1, "Expected det(I + Hess(H)) = 1"

        F1, F2 = x + Hx, y + Hy
        G1, G2 = x - Hx, y - Hy
        assert sp.expand(F1 + eps * I * F2 - (x + eps * I * y)) == 0
        assert sp.expand(G1 + eps * I * G2 - (x + eps * I * y)) == 0

        # Verify exact two-sided inverse F(G(x, y)) = (x, y) and G(F(x, y)) = (x, y)
        phi4 = c_syms[0] * u**2 + c_syms[1] * u**3 + c_syms[2] * u**4
        H4 = sp.expand(phi4.subs(u, x + eps * I * y))
        H4x, H4y = sp.expand(sp.diff(H4, x)), sp.expand(sp.diff(H4, y))
        F41, F42 = x + H4x, y + H4y
        G41, G42 = x - H4x, y - H4y
        fg1 = sp.expand(F41.subs({x: G41, y: G42}, simultaneous=True))
        fg2 = sp.expand(F42.subs({x: G41, y: G42}, simultaneous=True))
        gf1 = sp.expand(G41.subs({x: F41, y: F42}, simultaneous=True))
        gf2 = sp.expand(G42.subs({x: F41, y: F42}, simultaneous=True))
        assert fg1 == x and fg2 == y, f"F(G) failed for eps={eps}"
        assert gf1 == x and gf2 == y, f"G(F) failed for eps={eps}"
    print("[PASS] B2: Nilpotent-Hessian family H = phi(x +/- i y) satisfies Delta H = 0, Hess(H)^2 = 0, det(I+Hess(H)) = 1, invariant x +/- i y, and exact inverse F^{-1} = id - grad(H) (BCW deg(F^{-1}) = deg(F)).")

    # 3. Verify non-nilpotent quadratic Hessian Keller map (degree-2 sharpness barrier)
    H_quad = sp.Rational(1, 2) * x**2 - sp.Rational(1, 4) * y**2
    Hq_hess = sp.hessian(H_quad, (x, y))
    assert (I2 + Hq_hess).det() == 1
    assert Hq_hess.trace() == sp.Rational(1, 2)
    assert Hq_hess.det() == -sp.Rational(1, 2)
    assert Hq_hess**2 != sp.zeros(2, 2)
    print("[PASS] B3 (Degree-2 Barrier): H = x^2/2 - y^2/4 has det(I + Hess(H)) = 1 with tr = 1/2 != 0, det = -1/2 != 0, Hess(H)^2 != 0.")

    print("\nALL SYMPY VERIFICATIONS PASSED (9/9)!")


if __name__ == "__main__":
    verify_part_A()
    verify_part_B()
