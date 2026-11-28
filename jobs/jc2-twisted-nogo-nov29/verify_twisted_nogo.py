#!/usr/bin/env python3
"""Independent symbolic verification for 2D Twisted-Keller No-Go & 3D/Char-2 Dichotomy."""
import sympy as sp

def verify_alpoge_3d():
    x, y, z = sp.symbols('x y z')
    f1 = (1 + x*y)**3 * z + y**2 * (1 + x*y) * (4 + 3*x*y)
    f2 = y + 3*x*(1 + x*y)**2 * z + 3*x*y**2*(4 + 3*x*y)
    f3 = 2*x - 3*x**2*y - x**3*z
    J = sp.Matrix([f1, f2, f3]).jacobian([x, y, z])
    det_val = sp.simplify(J.det())
    assert det_val == -2, f"Expected -2, got {det_val}"
    assert sp.simplify(f3.subs(x, 0)) == 0, "f3 must be divisible by x"
    pts = [
        (0, 0, sp.Rational(-1, 4)),
        (1, sp.Rational(-3, 2), sp.Rational(13, 2)),
        (-1, sp.Rational(3, 2), sp.Rational(13, 2)),
    ]
    vals = [tuple(sp.simplify(f.subs({x: px, y: py, z: pz})) for f in (f1, f2, f3)) for px, py, pz in pts]
    assert all(v == (sp.Rational(-1, 4), 0, 0) for v in vals), f"Unexpected collision values: {vals}"
    print("[PASS] Alpoge 3D counterexample: det J = -2, x | f3, 3-point collision at (-1/4, 0, 0)")

def verify_mondello_char2():
    x, y = sp.symbols('x y')
    P = x + x**2*y + x**4 + x**6*y**2
    Q = y + x**5 + x**6*y + x**7*y**2 + x**8*y**3
    J = sp.expand(sp.diff(P, x)*sp.diff(Q, y) - sp.diff(P, y)*sp.diff(Q, x))
    J_mod2 = sp.Poly(J, x, y, modulus=2).as_expr()
    assert J_mod2 == 1, f"Expected 1 mod 2, got {J_mod2}"
    assert sp.simplify(P.subs(x, 0)) == 0, "P must be divisible by x"
    pts = [(0, 1), (1, 0), (1, 1)]
    vals = [(int(P.subs({x: px, y: py})) % 2, int(Q.subs({x: px, y: py})) % 2) for px, py in pts]
    assert all(v == (0, 1) for v in vals), f"Unexpected char-2 collision: {vals}"
    P_plus = x + x**2*y
    Q_plus = y
    lhs = sp.expand(1 * P_plus * sp.diff(Q_plus, y) + 1 * Q_plus * sp.diff(P_plus, y))
    rhs = sp.expand(1 * x * (sp.diff(P_plus, x)*sp.diff(Q_plus, y) - sp.diff(P_plus, y)*sp.diff(Q_plus, x)))
    assert sp.expand(lhs - rhs) == 0, "Weighted Euler identity failed"
    assert sp.Poly(lhs, x, y, modulus=2).as_expr() == x, "Char-2 leading form identity failed"
    print("[PASS] Mondello 2D char-2 counterexample: det J = 1 (mod 2), x | P, 3-point collision, obstruction 2 = 0 (mod 2)")

def verify_euler_jacobian_identity():
    x, y = sp.symbols('x y')
    u = x**3 * y**2
    c0, c1, c2, e0, e1, e2 = sp.symbols('c0 c1 c2 e0 e1 e2')
    P_plus = x * (c0 + c1*u + c2*u**2)
    Q_plus_3b = y * (e0 + e1*u + e2*u**2)
    J_3b = sp.expand(sp.diff(P_plus, x)*sp.diff(Q_plus_3b, y) - sp.diff(P_plus, y)*sp.diff(Q_plus_3b, x))
    lhs_3b = sp.expand(2 * P_plus * sp.diff(Q_plus_3b, y) + 3 * Q_plus_3b * sp.diff(P_plus, y))
    assert sp.expand(lhs_3b - 2 * x * J_3b) == 0
    top_coeff = sp.Poly(lhs_3b, x, y).coeff_monomial(x**13 * y**8)
    assert sp.simplify(top_coeff - (2*5 + 3*4)*c2*e2) == 0
    print("[PASS] Weighted Euler-Jacobian identity & leading-monomial coefficient verified symbolically")

def verify_monomial_curve_identity():
    x, y = sp.symbols('x y')
    for r, s in [(1, 1), (1, 2), (2, 3)]:
        t = x**r * y**s
        a0, a1, a2 = sp.symbols('a0 a1 a2')
        P = a0 + a1*t + a2*t**2
        assert sp.expand(s * x * sp.diff(P, x) - r * y * sp.diff(P, y)) == 0
    print("[PASS] Monomial-curve Euler identity s*x*P_x = r*y*P_y verified for (r,s) in {(1,1),(1,2),(2,3)}")

if __name__ == "__main__":
    verify_alpoge_3d()
    verify_mondello_char2()
    verify_euler_jacobian_identity()
    verify_monomial_curve_identity()
    print("ALL SYMBOLIC CHECKS PASSED")
