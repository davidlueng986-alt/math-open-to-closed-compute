#!/usr/bin/env python3
"""
Wave 11 Verification Script for 2D Jacobian Conjecture (JC2):
(A) Sub-Leading Weighted-Homogeneous Term Obstruction & Critical Weight Threshold
(B) Approximate-Root Rigidity (Existence, Uniqueness, Transitivity, Jacobian Degree Drop)
(C) Adversarial Tame Keller Pairs & Non-Keller Obstruction Tests
"""

import sympy as sp

x, y = sp.symbols("x y")


def jac(P, Q):
    return sp.expand(sp.diff(P, x) * sp.diff(Q, y) - sp.diff(P, y) * sp.diff(Q, x))


def w_components(P, u, v):
    """Decompose P into w-homogeneous components for positive weight w = (u, v)."""
    poly = sp.Poly(sp.expand(P), x, y)
    comps = {}
    for (i, j), coeff in poly.terms():
        deg = u * i + v * j
        comps[deg] = comps.get(deg, sp.Integer(0)) + coeff * x**i * y**j
    return {k: sp.expand(val) for k, val in comps.items() if sp.expand(val) != 0}


def w_deg(P, u, v):
    comps = w_components(P, u, v)
    return max(comps.keys()) if comps else -1


def app_root_x(P, d):
    """Compute the unique d-th approximate root App_d(P) in K[y][x] for monic P of x-deg d*m."""
    poly = sp.Poly(sp.expand(P), x)
    deg = poly.degree()
    assert deg % d == 0, f"x-degree {deg} not divisible by {d}"
    assert sp.simplify(poly.LC() - 1) == 0, f"P is not monic in x: LC={poly.LC()}"
    m = deg // d
    g = x**m
    for k in range(1, m + 1):
        diff_poly = sp.Poly(sp.expand(P - g**d), x)
        coeff = diff_poly.nth(deg - k)
        ck = sp.simplify(coeff / d)
        g = sp.expand(g + ck * x ** (m - k))
    rem = sp.Poly(sp.expand(P - g**d), x)
    assert rem.is_zero or rem.degree() < (d - 1) * m, (
        f"Remainder degree {rem.degree()} >= {(d - 1) * m}"
    )
    return g


def test_part_a_identities():
    print("=== PART (A): Sub-Leading Weighted-Homogeneous Obstructions ===")
    c1, c2 = sp.symbols("c1 c2")
    h = x**2 + 3 * x * y + 2 * y**2
    p_k = 5 * x**2 * y - y**3
    q_k = x**5 + 2 * x**3 * y**2 - 7 * y**5
    for d, e in [(2, 3), (2, 4), (3, 5), (4, 6)]:
        lhs = sp.expand(jac(c1 * h**d, q_k) + jac(p_k, c2 * h**e))
        L = sp.expand(c1 * d * q_k - c2 * e * h ** (e - d) * p_k)
        rhs = sp.expand(h ** (d - 1) * jac(h, L))
        assert sp.expand(lhs - rhs) == 0, f"Linearization failed for (d={d}, e={e})"
    print("[PASS] Exact sub-leading linearization J(c1*h^d, q_k) + J(p_k, c2*h^e) = h^(d-1) * J(h, L_k)")

    A = x**2 * y + 4 * x - y**3
    B = 2 * x * y**2 - 3 * y + x**3
    for r, s in [(1, 1), (2, 1), (2, 3), (3, 4)]:
        lhs = jac(h**r * A, h**s * B)
        rhs = sp.expand(h ** (r + s - 1) * (h * jac(A, B) + r * A * jac(h, B) + s * B * jac(A, h)))
        assert sp.expand(lhs - rhs) == 0, f"h-adic product rule failed for (r={r}, s={s})"
    print("[PASS] Exact h-adic Jacobian valuation identity J(h^r A, h^s B) = h^(r+s-1)(...)")

    for (u, v), h_w, s in [
        ((1, 1), x**2 + 2 * x * y - y**2, 3),
        ((1, 2), x**2 + 5 * y, 4),
        ((2, 3), x**3 + 7 * y**2, 2),
        ((3, 5), x**5 - 2 * y**3, 3),
    ]:
        m = w_deg(h_w, u, v)
        L_w = sp.expand(11 * h_w**s)
        m_L = w_deg(L_w, u, v)
        assert jac(h_w, L_w) == 0
        assert sp.expand(m * h_w * sp.diff(L_w, x) - m_L * L_w * sp.diff(h_w, x)) == 0
        assert sp.expand(m * h_w * sp.diff(L_w, y) - m_L * L_w * sp.diff(h_w, y)) == 0
    print("[PASS] Weighted Euler logarithmic-derivative identities across weights (1,1), (1,2), (2,3), (3,5)")


def test_part_b_approx_roots():
    print("\n=== PART (B): Approximate-Root Existence, Transitivity & Power-Tower Rigidity ===")
    g_base = x**2 + (y + 1) * x + (y**3 - 2 * y + 5)
    for d1, d2 in [(2, 2), (2, 3), (3, 2), (3, 3)]:
        d = d1 * d2
        m = 2
        pert = (y**2 + 1) * x ** ((d - 1) * m - 1) - 3 * y * x + (y**4 - 7)
        P = sp.expand(g_base**d + pert)
        g_direct = app_root_x(P, d)
        g_nested = app_root_x(app_root_x(P, d1), d2)
        assert sp.expand(g_direct - g_nested) == 0, f"Transitivity failed for ({d1}, {d2})"
        assert sp.expand(g_direct - g_base) == 0, f"Recovery failed for ({d1}, {d2})"

    P0 = sp.expand((x**3 + y * x - 2) ** 2 + (y**2 + 1) * x**2 + 3 * y)
    g0 = app_root_x(P0, 2)
    for k in [2, 3]:
        S = (y - 4) * x ** ((k * 2 - 1) * 3 - 1) + y**3 * x + 9
        Q = sp.expand(P0**k + S)
        gQ = app_root_x(Q, k * 2)
        assert sp.expand(gQ - g0) == 0, f"Power-tower stability failed for k={k}"
    print("[PASS] Approximate-root existence, uniqueness, nesting App_{d1*d2} = App_{d2} o App_{d1}, and power-tower stability")


def test_part_c_adversarial_keller_pairs():
    print("\n=== PART (C): Adversarial Tame Keller Pairs & Critical Threshold Verification ===")
    pairs = []

    u1 = x**2 + y
    v2 = x + u1**2
    p1 = sp.expand(u1 + v2**2)
    q1 = sp.expand(v2)
    pairs.append(("Tame (8,4) quadratic tower", p1, q1, (1, 2), [(2, 1, 4), (4, 2, 2), (8, 4, 1)]))

    u2 = (x + 1) ** 2 + y
    v3 = x + u2**3
    p2 = sp.expand(u2 + v3**2)
    q2 = sp.expand(v3)
    pairs.append(("Tame (12,6) shifted cubic-quad tower", p2, q2, (1, 2), [(2, 1, 6), (4, 2, 3), (6, 3, 2), (12, 6, 1)]))

    a1 = x**3 + y
    b1 = x + a1**2
    c1 = sp.expand(a1 + b1**3)
    pairs.append(("Tame (18,6) cubic-quad-cubic tower", c1, b1, (1, 3), [(3, 1, 6), (6, 2, 3), (9, 3, 2), (18, 6, 1)]))

    X0, Y0 = x + y, y
    Y1 = sp.expand(Y0 + X0**2)
    X1 = sp.expand(X0 + Y1**2)
    Y2 = sp.expand(Y1 + X1**2)
    pairs.append(("Tame (8,4) linear-twisted w=(1,1)", Y2, X1, (1, 1), [(2, 1, 4), (4, 2, 2), (8, 4, 1)]))

    for name, P, Q, (u, v), splits in pairs:
        Jval = jac(P, Q)
        assert Jval in (1, -1), f"{name}: J={Jval} not ±1"
        dP = w_deg(P, u, v)
        dQ = w_deg(Q, u, v)
        k_crit = dP + dQ - (u + v)
        P_comps = w_components(P, u, v)
        Q_comps = w_components(Q, u, v)
        for k in range(0, k_crit + 1):
            jk = sp.Integer(0)
            for a in range(0, k + 1):
                b = k - a
                pa = P_comps.get(dP - a, sp.Integer(0))
                qb = Q_comps.get(dQ - b, sp.Integer(0))
                if pa != 0 and qb != 0:
                    jk += jac(pa, qb)
            jk = sp.expand(jk)
            if k < k_crit:
                assert jk == 0, f"{name}: super-critical J_{k} != 0"
            else:
                assert jk == Jval, f"{name}: critical J_{k_crit} = {jk} != {Jval}"

        for d, e, m in splits:
            gP = app_root_x(P, d)
            gQ = app_root_x(Q, e)
            J_app = jac(gP, gQ)
            deg_J = -1 if J_app == 0 else sp.Poly(J_app, x).degree()
            assert deg_J <= m - 2, f"{name} split {(d,e,m)}: deg_x(J(gP,gQ))={deg_J} > {m-2}"
        print(f"[PASS] {name}: J={Jval}, w=({u},{v}), k_crit={k_crit}, all {len(splits)} splits satisfy deg_x(J(App_d, App_e)) <= m-2")

    g = x**2 + 2 * x * y + y**2 + y
    assert jac(g**2, g**3 + 5 * g) == 0
    print("[PASS] Functional dependence J(A(g), B(g)) = 0 verified")
    print("\nALL WAVE 11 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    test_part_a_identities()
    test_part_b_approx_roots()
    test_part_c_adversarial_keller_pairs()
