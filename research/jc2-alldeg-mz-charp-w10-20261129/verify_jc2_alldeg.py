#!/usr/bin/env python3
"""
Symbolic Verification Suite for the All-Degree 2D Jacobian Conjecture (JC2) Attack:
  (A) Formal Inversion, Bass-Connell-Wright / Picard Tree Truncation,
      Exponential Taylor-Lie Inverse, & Gradient-Hessian / Laplace Operators
  (B) Mathieu-Zhao Subspaces, Locally Nilpotent Slice Integral, & Iterated Leibniz
  (C) Characteristic-p p-Curvature Derivation Theorem, Vanishing Obstruction,
      and Char-p Non-Invertible Keller Family
"""

import sympy as sp
from sympy import symbols, diff, expand, Poly, binomial, factorial, Rational, GF

x, y, a, b, c = symbols('x y a b c')
_tx, _ty = symbols('_tx _ty')


def sub_xy(expr, P, Q):
    """Fast simultaneous substitution of (x, y) -> (P, Q)."""
    return expand(expr.subs(x, _tx).subs(y, _ty).subs(_tx, P).subs(_ty, Q))


def J(P, Q):
    """2D Jacobian / Poisson bracket {P, Q} = P_x Q_y - P_y Q_x."""
    return expand(diff(P, x) * diff(Q, y) - diff(P, y) * diff(Q, x))


def D_op(P, f):
    """Hamiltonian derivation D_P(f) = J(P, f)."""
    return J(P, f)


def D_iter(P, f, n):
    """n-th iterate D_P^n(f)."""
    cur = expand(f)
    for _ in range(n):
        cur = D_op(P, cur)
    return cur


def D_iter_mod_p(P, f, n, p):
    """n-th iterate D_P^n(f) modulo prime p."""
    cur = Poly(f, x, y, domain=GF(p))
    Px = Poly(diff(P, x), x, y, domain=GF(p))
    Py = Poly(diff(P, y), x, y, domain=GF(p))
    for _ in range(n):
        cx = cur.diff(x)
        cy = cur.diff(y)
        cur = Px * cy - Py * cx
    return cur


def truncate_poly(expr, max_deg):
    """Keep only terms of total degree <= max_deg in (x, y)."""
    p = Poly(expand(expr), x, y)
    res = sp.Integer(0)
    for (i, j), coeff in p.terms():
        if i + j <= max_deg:
            res += coeff * x**i * y**j
    return expand(res)


def picard_formal_inverse(H1, H2, max_deg, steps=None):
    """
    Compute the formal inverse G = (U, V) of F = (x - H1, y - H2)
    up to total degree max_deg via Picard / BCW tree iteration:
      G^{(0)} = (x, y),  G^{(k+1)} = (x + H1(G^{(k)}), y + H2(G^{(k)})).
    """
    if steps is None:
        steps = max_deg + 1
    U, V = x, y
    for _ in range(steps):
        U_new = truncate_poly(x + sub_xy(H1, U, V), max_deg)
        V_new = truncate_poly(y + sub_xy(H2, U, V), max_deg)
        if U_new == U and V_new == V:
            break
        U, V = U_new, V_new
    return U, V


def verify_pillar_A():
    print("=== PILLAR (A): Formal Inversion, BCW Truncation & Hessian/Laplace ===", flush=True)

    # A1. Chain rule & Jacobi identity on generic degree-3 polynomials
    P = x + 2*x**2*y - 3*y**3 + x*y
    Q = y - x**3 + 5*x*y**2 - 2*x**2
    R = x**2 - 4*x*y + 7*y**2 + x**3
    U = x**2 + 3*x*y - y**2
    V = 2*x - y**3 + x*y

    lhs_chain = J(sub_xy(U, P, Q), sub_xy(V, P, Q))
    rhs_chain = expand(sub_xy(J(U, V), P, Q) * J(P, Q))
    assert expand(lhs_chain - rhs_chain) == 0, "Chain rule failed!"

    jac = expand(J(P, J(Q, R)) + J(Q, J(R, P)) + J(R, J(P, Q)))
    assert jac == 0, "Jacobi identity failed!"
    print("[OK] A1: 2D Jacobian chain rule & Jacobi identity verified.", flush=True)

    # A2. Non-trivial degree-6 Keller pair via composition of 2 triangular automorphisms:
    #   F = (x + y^2, y + (x + y^2)^3)  (total degree 6)
    P_kel = expand(x + y**2)
    Q_kel = expand(y + (x + y**2)**3)
    assert J(P_kel, Q_kel) == 1, "F is not a Keller pair!"

    h_test = x**3*y**2 - 5*x*y**4 + 7*x**2 - 3*y + 11
    comm = expand(D_op(P_kel, D_op(Q_kel, h_test)) - D_op(Q_kel, D_op(P_kel, h_test)))
    assert comm == 0, "Keller commutativity failed!"

    hx_rec = expand(diff(Q_kel, x)*D_op(P_kel, h_test) - diff(P_kel, x)*D_op(Q_kel, h_test))
    hy_rec = expand(diff(Q_kel, y)*D_op(P_kel, h_test) - diff(P_kel, y)*D_op(Q_kel, h_test))
    assert expand(hx_rec - diff(h_test, x)) == 0, "dh/dx reconstruction failed!"
    assert expand(hy_rec - diff(h_test, y)) == 0, "dh/dy reconstruction failed!"
    print("[OK] A2: Keller commutativity & exact partial-derivative reconstruction verified (deg 6).", flush=True)

    # A3. Explicit Exponential Taylor-Lie Inverse via locally nilpotent D_P, D_Q
    assert D_iter(P_kel, x, 3) == 0 and D_iter(P_kel, y, 2) == 0
    assert D_iter(Q_kel, x, 7) == 0 and D_iter(Q_kel, y, 4) == 0
    X_var, Y_var = symbols('X Y')
    U_inv = sp.Integer(0)
    V_inv = sp.Integer(0)
    for i in range(7):
        for j in range(3):
            c_x = ((-1)**i * D_iter(Q_kel, D_iter(P_kel, x, j), i)).subs(x, 0).subs(y, 0)
            c_y = ((-1)**i * D_iter(Q_kel, D_iter(P_kel, y, j), i)).subs(x, 0).subs(y, 0)
            U_inv += Rational(1, factorial(i) * factorial(j)) * c_x * X_var**i * Y_var**j
            V_inv += Rational(1, factorial(i) * factorial(j)) * c_y * X_var**i * Y_var**j
    U_inv = expand(U_inv)
    V_inv = expand(V_inv)
    assert expand(U_inv.subs(X_var, P_kel).subs(Y_var, Q_kel) - x) == 0
    assert expand(V_inv.subs(X_var, P_kel).subs(Y_var, Q_kel) - y) == 0
    assert Poly(U_inv, X_var, Y_var).total_degree() == 6
    print(f"[OK] A3: Exponential Taylor-Lie inverse exact! U_inv={U_inv}, V_inv={V_inv}", flush=True)

    # A4. BCW / Picard Formal Inversion truncation up to degree 7 (Gabber bound = deg(F) = 6)
    H1_kel = expand(x - P_kel)
    H2_kel = expand(y - Q_kel)
    U_pic, V_pic = picard_formal_inverse(H1_kel, H2_kel, max_deg=7, steps=5)
    assert Poly(U_pic, x, y).total_degree() == 6, "High-degree terms (7) did not cancel!"
    assert Poly(V_pic, x, y).total_degree() == 3, "V_pic degree mismatch!"
    assert expand(U_pic - U_inv.subs(X_var, x).subs(Y_var, y)) == 0
    assert expand(V_pic - V_inv.subs(X_var, x).subs(Y_var, y)) == 0
    print("[OK] A4: Picard/BCW formal inverse up to deg 7 truncates cleanly at deg 6 (= deg F).", flush=True)

    # Non-Keller perturbation: high-degree terms persist
    H1_bad = -y**2
    H2_bad = -(x + y**2)**3 - x**2
    U_bad, V_bad = picard_formal_inverse(H1_bad, H2_bad, max_deg=7, steps=5)
    assert Poly(V_bad, x, y).total_degree() == 7, "Expected non-truncating formal inverse!"
    print("[OK] A4b: Non-Keller perturbation has non-vanishing degree-7 formal inverse terms.", flush=True)

    # A5. Gradient-Hessian Keller Identity & Planar-Wave Laplace-Hessian operator
    H_gen = x**4 + 3*x**2*y**2 - 2*x*y**3 + 5*y**4
    Hess_H = expand(diff(H_gen, x, 2)*diff(H_gen, y, 2) - diff(H_gen, x, y)**2)
    J_grad = J(x + diff(H_gen, y), y - diff(H_gen, x))
    assert expand(J_grad - (1 + Hess_H)) == 0, "Gradient-Hessian identity failed!"

    # Planar-wave family H = phi(a*x + b*y) of degree 5
    L = a*x + b*y
    H_pw = expand(c*L**5 + 2*L**3 - 7*L**2)
    Hess_pw = expand(diff(H_pw, x, 2)*diff(H_pw, y, 2) - diff(H_pw, x, y)**2)
    assert Hess_pw == 0, "Planar-wave Hessian != 0!"
    P_pw = expand(x + diff(H_pw, y))
    Q_pw = expand(y - diff(H_pw, x))
    assert J(P_pw, Q_pw) == 1, "Planar-wave not Keller!"
    U_pw = expand(x - diff(H_pw, y))
    V_pw = expand(y + diff(H_pw, x))
    assert expand(sub_xy(U_pw, P_pw, Q_pw) - x) == 0
    assert expand(sub_xy(V_pw, P_pw, Q_pw) - y) == 0
    assert D_iter(P_pw, L, 2) == 0 and D_iter(P_pw, x, 5) == 0 and D_iter(P_pw, y, 5) == 0
    for k in range(1, 4):
        Hk = expand(H_pw**k)
        Delta_c = expand(b**2*diff(Hk, x, 2) - 2*a*b*diff(Hk, x, y) + a**2*diff(Hk, y, 2))
        assert Delta_c == 0, f"Delta_c(H^{k}) != 0!"
    print("[OK] A5: Gradient-Hessian identity, planar-wave inverse, & Delta_c(H^k)=0 (k=1..3) verified.", flush=True)


def verify_pillar_B():
    print("\n=== PILLAR (B): Mathieu-Zhao Subspaces, Slice Integral & Iterated Leibniz ===", flush=True)

    # B1. Locally nilpotent slice integral: D(int_D(f)) = f
    P_kel = expand(x + y**2)
    Q_kel = expand(y + (x + y**2)**3)
    f_test = x**2*y + 3*y**2 - 4*x + 5
    N = 0
    while D_iter(P_kel, f_test, N + 1) != 0:
        N += 1
    integral = sp.Integer(0)
    for k in range(N + 1):
        integral += Rational((-1)**k, factorial(k + 1)) * Q_kel**(k + 1) * D_iter(P_kel, f_test, k)
    integral = expand(integral)
    assert expand(D_op(P_kel, integral) - f_test) == 0, "Slice integral right-inverse failed!"
    print(f"[OK] B1: Locally nilpotent slice integral verified (nilpotency order N={N}).", flush=True)

    # B2. Iterated Leibniz rule D^n(f*g) = sum C(n,k) D^k(f) D^{n-k}(g)
    P_arb = x**2*y - 3*x*y**2 + y**3
    f1 = x**2 + 2*y
    g1 = x*y - y**2 + 1
    for n in range(1, 5):
        lhs = D_iter(P_arb, f1 * g1, n)
        rhs = expand(sum(binomial(n, k) * D_iter(P_arb, f1, k) * D_iter(P_arb, g1, n - k)
                         for k in range(n + 1)))
        assert expand(lhs - rhs) == 0, f"Iterated Leibniz failed at n={n}!"
    print("[OK] B2: Iterated Leibniz formula verified for n=1..4 on general derivation D_P.", flush=True)

    # B3. K[P, Q] subset im(D_P) via P^a Q^b = D_P(P^a Q^{b+1} / (b+1))
    for i in range(3):
        for j in range(3):
            mon = expand(P_kel**i * Q_kel**j)
            pre = expand(Rational(1, j + 1) * P_kel**i * Q_kel**(j + 1))
            assert expand(D_op(P_kel, pre) - mon) == 0
    print("[OK] B3: K[P, Q] subset im(D_P) verified for all monomials P^i Q^j (0 <= i,j <= 2).", flush=True)


def verify_pillar_C():
    print("\n=== PILLAR (C): Characteristic-p p-Curvature & Obstructions ===", flush=True)

    # C1. D_P^p is a derivation in char p, and D_P(f^p) = 0 mod p
    P_arb = x**2*y + 2*x*y**2 - y**3 + x
    f_arb = x**2 + 3*x*y - y**2 + 1
    g_arb = 2*x*y - x**2 + 5
    for p in [2, 3, 5, 7]:
        assert D_iter_mod_p(P_arb, f_arb**p, 1, p).is_zero, f"Frobenius kernel failed mod {p}!"
        lhs = D_iter_mod_p(P_arb, f_arb * g_arb, p, p)
        f_p = Poly(f_arb, x, y, domain=GF(p))
        g_p = Poly(g_arb, x, y, domain=GF(p))
        rhs = D_iter_mod_p(P_arb, f_arb, p, p) * g_p + f_p * D_iter_mod_p(P_arb, g_arb, p, p)
        assert (lhs - rhs).is_zero, f"D_P^p derivation rule failed mod {p}!"
    print("[OK] C1: Frobenius kernel & D_P^p derivation property verified for p in {2, 3, 5, 7}.", flush=True)

    # C2. p-Curvature vanishes for invertible Keller pair F = (x + y^2, y + (x + y^2)^3)
    P_kel = expand(x + y**2)
    Q_kel = expand(y + (x + y**2)**3)
    for p in [2, 3, 5, 7]:
        assert D_iter_mod_p(P_kel, x, p, p).is_zero
        assert D_iter_mod_p(P_kel, y, p, p).is_zero
        assert D_iter_mod_p(Q_kel, x, p, p).is_zero
        assert D_iter_mod_p(Q_kel, y, p, p).is_zero
    print("[OK] C2: p-curvature D_P^p = D_Q^p = 0 verified for deg-6 invertible Keller pair (p=2,3,5,7).", flush=True)

    # C3. Non-vanishing p-curvature obstruction on non-Keller polynomial P = x*y + x^2 + y^3
    P_obs = x*y + x**2 + y**3
    obs_hits = []
    for p in [3, 5, 7]:
        dp_x = D_iter_mod_p(P_obs, x, p, p)
        dp_y = D_iter_mod_p(P_obs, y, p, p)
        assert (not dp_x.is_zero) or (not dp_y.is_zero), f"Expected non-zero p-curvature mod {p}!"
        obs_hits.append((p, not dp_x.is_zero, not dp_y.is_zero))
    print(f"[OK] C3: Non-vanishing p-curvature obstruction verified on P=x*y+x^2+y^3: {obs_hits}", flush=True)

    # C4. Char-p non-invertible Keller counterexample F = (x - x^p, y)
    for p in [2, 3, 5, 7]:
        P_cp = x - x**p
        Q_cp = y
        J_cp = Poly(J(P_cp, Q_cp), x, y, domain=GF(p))
        assert J_cp == Poly(1, x, y, domain=GF(p)), f"J(x-x^p, y) != 1 mod {p}!"
        assert (0 - 0**p) % p == (1 - 1**p) % p == 0
        assert D_iter_mod_p(P_cp, x, p, p).is_zero and D_iter_mod_p(P_cp, y, p, p).is_zero
        assert D_iter_mod_p(Q_cp, x, p, p).is_zero and D_iter_mod_p(Q_cp, y, p, p).is_zero
    print("[OK] C4: Char-p non-invertible Keller family (x - x^p, y) verified for p in {2, 3, 5, 7}.", flush=True)


if __name__ == "__main__":
    verify_pillar_A()
    verify_pillar_B()
    verify_pillar_C()
    print("\nALL SYMPY VERIFICATIONS PASSED WITH ZERO ERRORS.", flush=True)
