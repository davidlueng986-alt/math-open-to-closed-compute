#!/usr/bin/env python3
"""
Exact SymPy verification (ZERO floats) for Wave 26 Track W26-07:
Core Wall B3 — Mixed-Sign Edge w = (p, -q) Coupling & Char-0 2-Form / A_1(C)
Pochhammer Period Obstruction for V = x^a y^b (a > b >= 1, gcd(a, b) = 1, k >= 6).

Includes all 5 proved theorems and mandatory 4-way Control-System Sanity Tests.
"""

import sympy as sp
from math import gcd
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix

x, y, u, c = sp.symbols("x y u c")


def J(f, g):
    return sp.expand(sp.diff(f, x) * sp.diff(g, y) - sp.diff(f, y) * sp.diff(g, x))


def solve_single_edge_ode(p, q, r, s, phi_expr, M):
    """
    Solve (r - s)*phi*Psi + u*(d0*phi*Psi' - dF*phi'*Psi) = phi^M
    for Laurent polynomial Psi(u) in Q[u, u^{-1}] and also check if
    F_w = x^{(M-1)*r + 1} y^{(M-1)*s + 1} Psi(x^q y^p) lies in Q[x, y].
    """
    d0 = p * r - q * s
    dF = (M - 1) * d0 + (p - q)
    m = sp.degree(phi_expr, u)
    L_cand = (r - s) // d0 if (d0 > 0 and (r - s) % d0 == 0 and (r - s) // d0 >= 1) else 0
    k_min_laurent = -L_cand
    # Polynomiality in (x, y) requires:
    # (M-1)*r + 1 + k*q >= 0 and (M-1)*s + 1 + k*p >= 0
    def ceil_div(num, den):
        return -((-num) // den)

    k_min_xy = max(ceil_div(-((M - 1) * r + 1), q), ceil_div(-((M - 1) * s + 1), p))
    k_max = max((M - 1) * m + 2, 2)

    # Laurent solvability
    ks_L = list(range(k_min_laurent, k_max + 1))
    solv_L = False
    if ks_L:
        cs = sp.symbols(f"a0:{len(ks_L)}")
        Psi = sum(cs[i] * u ** ks_L[i] for i in range(len(ks_L)))
        lhs = sp.expand(
            (r - s) * phi_expr * Psi
            + u * (d0 * phi_expr * sp.diff(Psi, u) - dF * sp.diff(phi_expr, u) * Psi)
        )
        rhs = sp.expand(phi_expr ** M)
        num, _ = sp.fraction(sp.together(lhs - rhs))
        eqs = sp.Poly(sp.expand(num), u).coeffs() if num != 0 else []
        solv_L = len(sp.linsolve(eqs, cs)) > 0

    # Polynomial in (x, y) solvability
    ks_xy = list(range(max(k_min_laurent, k_min_xy), k_max + 1))
    solv_xy = False
    if ks_xy:
        cs2 = sp.symbols(f"b0:{len(ks_xy)}")
        Psi2 = sum(cs2[i] * u ** ks_xy[i] for i in range(len(ks_xy)))
        lhs2 = sp.expand(
            (r - s) * phi_expr * Psi2
            + u * (d0 * phi_expr * sp.diff(Psi2, u) - dF * sp.diff(phi_expr, u) * Psi2)
        )
        rhs2 = sp.expand(phi_expr ** M)
        num2, _ = sp.fraction(sp.together(lhs2 - rhs2))
        eqs2 = sp.Poly(sp.expand(num2), u).coeffs() if num2 != 0 else []
        solv_xy = len(sp.linsolve(eqs2, cs2)) > 0

    return solv_L, solv_xy, L_cand


def test_theorem_1():
    print("=== THEOREM 1: Master Mixed-Sign Reduction & Integrating Factor ===")
    p_s, q_s, r_s, s_s, m_s, M_s = sp.symbols("p q r s m M", integer=True)
    d0_s = p_s * r_s - q_s * s_s
    a_s = r_s + m_s * q_s
    b_s = s_s + m_s * p_s
    alpha_s = (r_s - s_s) / d0_s - 1
    beta_s = -(p_s - q_s) / d0_s
    assert sp.simplify(alpha_s + m_s * beta_s + 1 - (a_s - b_s) / d0_s) == 0

    for (p, q, r, s, M, phi_u, psi_u) in [
        (1, 1, 1, 0, 6, u + c, (u + c) ** 5),
        (2, 1, 2, 0, 2, u + 1, u ** 2 + 3 * u + 1),
        (2, 3, 2, 1, 3, u ** 2 + c * u + 1, u ** 3 - 2 * u + 5),
    ]:
        u_xy = x ** q * y ** p
        H0 = x ** r * y ** s * phi_u.subs(u, u_xy)
        alpha_exp = (M - 1) * r + 1
        beta_exp = (M - 1) * s + 1
        F = x ** alpha_exp * y ** beta_exp * psi_u.subs(u, u_xy)
        d0 = p * r - q * s
        dF = (M - 1) * d0 + (p - q)
        lhs = J(H0, F)
        bracket = (r - s) * phi_u * psi_u + u * (
            d0 * phi_u * sp.diff(psi_u, u) - dF * sp.diff(phi_u, u) * psi_u
        )
        rhs = sp.expand(x ** (M * r) * y ** (M * s) * bracket.subs(u, u_xy))
        assert sp.expand(lhs - rhs) == 0

    H_b1 = x * (x * y + c)
    for N in range(0, 8):
        Fw_b1 = x ** (N + 1) * y * (x * y + c) ** N
        assert sp.expand(J(H_b1, Fw_b1) - H_b1 ** (N + 1)) == 0
    print("  PASS: Master Jacobian ODE reduction, Pochhammer exponent identity, and W18-B1 N=0..7 verified.")


def test_theorem_2():
    print("=== THEOREM 2: Unconditional Char-0 Obstruction for Steep Edges (p > q >= 1) ===")
    tested = 0
    solvable = 0
    for p in range(2, 6):
        for q in range(1, p):
            if gcd(p, q) != 1:
                continue
            for r in range(0, 6):
                for s in range(0, 5):
                    d0 = p * r - q * s
                    if d0 <= 0:
                        continue
                    for phi_expr, m in [(u + 1, 1), ((u + 1) ** 2, 2), ((u + 1) * (u + 2), 2)]:
                        a = r + m * q
                        b = s + m * p
                        if not (a > b >= 1 and gcd(a, b) == 1):
                            continue
                        assert p * (r - s) <= d0
                        for M in [1, 2, 6, 7]:
                            tested += 1
                            solv_L, solv_xy, L_cand = solve_single_edge_ode(p, q, r, s, phi_expr, M)
                            assert L_cand == 0
                            if solv_L or solv_xy:
                                solvable += 1
    assert solvable == 0 and tested > 150
    print(f"  PASS: {tested} steep mixed-sign cases (p > q >= 1, M in {{1,2,6,7}}) tested -> 0 Laurent/poly solutions.")


def test_theorem_3():
    print("=== THEOREM 3: Unconditional Coordinate-Axis Obstruction for M = 0 (J(H0, Fw) = 1) ===")
    tested = 0
    poly_sols = 0
    laurent_sols = 0
    for p in range(1, 5):
        for q in range(1, 5):
            if gcd(p, q) != 1:
                continue
            for r in range(0, 5):
                for s in range(0, 5):
                    d0 = p * r - q * s
                    if d0 <= 0:
                        continue
                    for m in [1, 2]:
                        a = r + m * q
                        b = s + m * p
                        if not (a > b >= 1 and gcd(a, b) == 1):
                            continue
                        tested += 1
                        solv_L, solv_xy, _ = solve_single_edge_ode(p, q, r, s, (u + 1) ** m, 0)
                        if solv_xy:
                            poly_sols += 1
                        if solv_L:
                            laurent_sols += 1
    assert poly_sols == 0 and tested > 80 and laurent_sols > 0
    print(f"  PASS: {tested} M=0 cases tested -> 0 polynomial solutions in Q[x,y] ({laurent_sols} Laurent solutions killed by i>=0).")


def test_theorem_4():
    print("=== THEOREM 4: Shallow Edge (p < q) Pochhammer Non-Integrality & Axis-Hit (s=0, p>=2) ===")
    tested = 0
    mismatches = 0
    axis_hit_non_pth_tested = 0
    axis_hit_non_pth_sols = 0
    for q in range(2, 6):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            for r in range(0, 6):
                for s in range(0, 5):
                    d0 = p * r - q * s
                    if d0 <= 0:
                        continue
                    for phi_expr, mults in [(u + 1, [1]), ((u + 1) ** 2, [2]), ((u + 1) * (u + 2), [1, 1])]:
                        m = sum(mults)
                        a = r + m * q
                        b = s + m * p
                        if not (a > b >= 1 and gcd(a, b) == 1):
                            continue
                        for M in [1, 2, 6]:
                            tested += 1
                            solv_L, _, L_cand = solve_single_edge_ode(p, q, r, s, phi_expr, M)
                            t_prime = sum(
                                1 for mu in mults if ((q - p) * mu) % d0 != 0 or (M - 1) * d0 < (q - p)
                            )
                            if L_cand < t_prime and solv_L:
                                mismatches += 1
                            if s == 0 and p >= 2 and any(mu % p != 0 for mu in mults):
                                axis_hit_non_pth_tested += 1
                                if solv_L:
                                    axis_hit_non_pth_sols += 1
    assert mismatches == 0 and axis_hit_non_pth_sols == 0 and tested > 200
    t_var = sp.symbols("t")
    period_val = sp.integrate(t_var ** 2 * (t_var + 1) ** 2 * (t_var + 2) ** 2, (t_var, -2, -1))
    assert period_val == sp.Rational(8, 105)
    solv_L_ex, _, L_ex = solve_single_edge_ode(1, 3, 4, 1, (u + 1) * (u + 2), 2)
    assert (not solv_L_ex) and L_ex == 3
    print(f"  PASS: {tested} shallow (p<q) cases verified with 0 mismatches; {axis_hit_non_pth_tested} axis-hit (s=0,p>=2) non-p-th-power cases -> 0 solutions.")
    print(f"  PASS: Two-root period integral int_{{-2}}^{{-1}} t^2(t+1)^2(t+2)^2 dt = {period_val} != 0 blocks (1,3,4,1,M=2) despite L=3>=t'=2.")


def test_theorem_5():
    print("=== THEOREM 5: Two-Edge Coupling Obstruction on W18-B1 Survivor w1 = (1, -1) ===")
    C = sp.symbols("C")
    for (r, s, rp, sp_, M) in [(4, 1, 2, 0, 2), (4, 1, 2, 0, 6), (4, 1, 2, 0, 7), (3, 1, 1, 0, 6)]:
        d0 = r - s
        delta = d0 - (rp - sp_)
        H0 = x ** r * y ** s * (x * y + 1)
        H1 = x ** rp * y ** sp_
        F0 = (sp.Rational(1, d0) * x * y + C) * H0 ** (M - 1)
        assert sp.expand(J(H0, F0) - H0 ** M) == 0
        shift = (M - 1) * (sp.Rational(1, d0) * x * y + C) * H0 ** (M - 2) * H1
        rem = sp.expand(
            M * H0 ** (M - 1) * H1
            - J(H1, F0)
            - J(H0, shift)
            - sp.Rational(delta, d0) * H0 ** (M - 1) * H1
        )
        assert rem == 0

    sub_tested = 0
    sub_mismatches = 0
    for (r, s, rp, sp_, m) in [
        (4, 1, 2, 0, 1),
        (4, 1, 1, 0, 1),
        (3, 1, 1, 0, 1),
        (5, 2, 2, 0, 2),
        (5, 1, 2, 0, 1),
        (5, 1, 1, 0, 1),
        (6, 1, 3, 0, 1),
    ]:
        d0 = r - s
        delta = d0 - (rp - sp_)
        K0 = d0 + r * sp_ - s * rp
        assert 1 <= delta < d0 and K0 + m * delta > 0
        L_sub = K0 // d0 if (K0 % d0 == 0 and K0 > 0) else 0
        t_sub = 1 if (delta * m) % d0 != 0 else 0
        if L_sub < t_sub:
            sub_tested += 1
            M = 6
            phi = (u + 1) ** m
            dFt = (M - 1) * d0 - delta
            ks = list(range(-L_sub - 2, (M - 1) * m + 3))
            cs = sp.symbols(f"s0:{len(ks)}")
            Psi = sum(cs[i] * u ** ks[i] for i in range(len(ks)))
            lhs = sp.expand(K0 * phi * Psi + u * (d0 * phi * sp.diff(Psi, u) - dFt * sp.diff(phi, u) * Psi))
            rhs = sp.expand(sp.Rational(delta, d0) * phi ** (M - 1))
            num, _ = sp.fraction(sp.together(lhs - rhs))
            sol = sp.linsolve(sp.Poly(sp.expand(num), u).coeffs(), cs)
            if len(sol) > 0:
                sub_mismatches += 1
    assert sub_mismatches == 0 and sub_tested == 7

    H_full = x ** 2 + x ** 4 * y + x ** 5 * y ** 2
    for M in [1, 2, 3]:
        mons = [(i, j) for i in range(5 * M + 1) for j in range(2 * M + 1)]
        cs = sp.symbols(f"f0:{len(mons)}")
        F_ans = sum(cs[idx] * x ** i * y ** j for idx, (i, j) in enumerate(mons))
        diff = sp.expand(J(H_full, F_ans) - H_full ** M)
        sol = sp.linsolve(sp.Poly(diff, x, y).coeffs(), cs)
        assert len(sol) == 0
    print(f"  PASS: Exact C-eliminating shift, {sub_tested} coupled subleading obstructions (M=6), and full bivariate H=x^2+x^4y+x^5y^2 (M=1,2,3) verified.")


def test_four_way_controls():
    print("=== MANDATORY 4-WAY CONTROL-SYSTEM SANITY TESTS ===")

    # CONTROL 1: Char-5 False-World Control for Theorem 2
    H_c1 = x ** 2 * (x * y ** 2 + 1)
    Psi_c1 = 3 + 3 * u
    F_c1 = sp.expand(x * y * Psi_c1.subs(u, x * y ** 2))
    diff_c1 = sp.Poly(sp.expand(J(H_c1, F_c1) - H_c1), x, y, domain=GF(5))
    assert diff_c1.is_zero
    print(f"  CONTROL 1 (Char-5 False World) PASS: F_w = {F_c1} satisfies J(x^2(xy^2+1), F_w) == x^2(xy^2+1) in F_5[x,y] (blocked in char 0!).")

    # CONTROL 2: Laurent Control for Theorem 3
    H_c2 = x * (x * y + c)
    F_c2_laurent = x ** (-1)
    assert sp.simplify(J(H_c2, F_c2_laurent) - 1) == 0
    print("  CONTROL 2 (Laurent / Axis-Drop) PASS: J(x(xy+c), x^{-1}) == 1 in Q[x^{+-1}, y^{+-1}] (blocked in Q[x,y] by Theorem 3!).")

    # CONTROL 3: Single-Edge Survivor Control for Theorem 5
    H_e1 = x ** 4 * y * (x * y + 1)
    F_e1_M6 = sp.Rational(1, 3) * x * y * H_e1 ** 5
    assert sp.expand(J(H_e1, F_e1_M6) - H_e1 ** 6) == 0
    solv_e2_L, solv_e2_xy, _ = solve_single_edge_ode(1, 2, 2, 0, u + 1, 6)
    assert solv_e2_L and solv_e2_xy
    print("  CONTROL 3 (Single-Edge Decoupling) PASS: E1 (w1=(1,-1)) and E2 (w2=(1,-2)) each admit exact M=6 poly solutions, while coupled H is blocked!")

    # CONTROL 4: Resonant Zero-Period Control for Theorem 5
    for m_val, expected in [(1, True), (2, False)]:
        r, s, rp, sp_, M = 5, 2, 2, 0, 6
        d0 = r - s
        delta = d0 - (rp - sp_)
        K0 = d0 + r * sp_ - s * rp
        phi = (u + 1) ** m_val
        dFt = (M - 1) * d0 - delta
        ks = list(range(-2, (M - 1) * m_val + 3))
        cs = sp.symbols(f"r0:{len(ks)}")
        Psi = sum(cs[i] * u ** ks[i] for i in range(len(ks)))
        lhs = sp.expand(K0 * phi * Psi + u * (d0 * phi * sp.diff(Psi, u) - dFt * sp.diff(phi, u) * Psi))
        rhs = sp.expand(sp.Rational(delta, d0) * phi ** (M - 1))
        num, _ = sp.fraction(sp.together(lhs - rhs))
        has_sol = len(sp.linsolve(sp.Poly(sp.expand(num), u).coeffs(), cs)) > 0
        assert has_sol == expected
    print("  CONTROL 4 (Resonant K0+m*delta=0 Boundary) PASS: m=1 (K0+m*delta=0) solvable, m=2 (K0+m*delta=1>0) obstructed!")


if __name__ == "__main__":
    test_theorem_1()
    test_theorem_2()
    test_theorem_3()
    test_theorem_4()
    test_theorem_5()
    test_four_way_controls()
    print("\nALL TESTS AND 4-WAY CONTROL SYSTEMS PASSED WITH ZERO FLOATS.")
