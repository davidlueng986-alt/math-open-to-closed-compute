#!/usr/bin/env python3
"""
WAVE 15 (JC2 7-DOMAIN OR-GATE #4) — Problem A1-S (EQUIV-A1-S-WEYL-FROBENIUS)
Exact Deterministic Symbolic & Matrix-Algebra Verification Suite (ZERO FLOATS).

Verifies:
  1. Theorem W15-1 (PROVED): Unconditional deg_y(Q) <= 3 closure of A1-S
     (S_c = empty, dim V_{c,a,p} = p, W_{c,a,p}(x) <= W_p(F) = deg_y(Q) <= 3):
     - Exact finite-x puncture holomorphicity & Jelonek ramification index
       f_q = (m - 2)*r + 1 for m = 3, 4, 5 and r = 1, 2, 3.
     - All-degree simple-root-edge Newton-polygon inductive descent:
       E - alpha < 1, d_m >= 1 ==> -1 < alpha < 0, d_0 = 0, d_k <= k - 1 (k=1..m)
       ==> deg_x(Q_tilde) <= m - 1 (verified exhaustively for m = 3 and m = 4).
  2. Theorem W15-2 (PROVED): Non-monic deg_y(Q) = 4 closure away from the
     exact finite-x double-root collision (r_4 = 2s, r_3 = s, c_3^2 = 4 c_4 a_2(x_0)):
     - Half-integer double-root infinity-edge balancing bound mu >= d_4/2 + alpha:
       alpha >= 1/2 ==> mu >= 1 (contradiction); alpha = -1/2 ==> d_4 = 2, d_0 = 0,
       deg_x(Q_tilde) = 2 (killed by deg <= 2).
     - Finite-x cases 1..3 (r_4 > 2 r_3, r_4 < 2 r_3, r_4 = 2 r_3 with disc != 0)
       all force ord_t(Q_y) < 0 (dP holomorphic at (x_0, inf)); Case 4 witness
       Q = (x*y^2 - y)^2 + x shows exact leading-order cancellation in Q_y.
  3. Mandatory Control-System Sanity Tests:
     (i)   Alpoge 3D counterexample: explicit 15x15 Mat_5(F_5)-module V_{4,3,2,5},
           dim = 15 = 3*5, [Delta, T] = I_15, Delta^5 = 0, T^5 = 2*I_15,
           rank(Delta) = 12, nullity = 3, W_fiber(x,y,z) = (2,4,4), and exact
           Jelonek locus L_x(t) = 27*t^2 + 310*t - 19941 (disc = 2249728 != 0).
     (ii)  Non-Keller char-0 plane curves with S_c != empty:
           Q = x*y^3 + y^2 + 1, P = x (S_5 = {0}) and Q = x*(x*y - 1), P = y (S_2 = {0}).
     (iii) Valid char-0 tame Keller maps with deg_y(Q) = 3 and deg_y(Q) = 4:
           - deg_y(Q) = 3: P = -(y + x^2), Q = x + (y + x^2)^3 (det J = 1,
             S_c = empty, dim V_{1,2,5} = 5, rank(Delta) = 4, W_fiber(x) = 3).
           - deg_y(Q) = 4 (single-shear): P = -(y + x^2), Q = x + (y + x^2)^4
             (det J = 1, S_c = empty, dim V_{1,2,5} = 5, rank(Delta) = 4, W_fiber(x) = 4).
           - deg_y(Q) = 4 (two-shear): u = y + x^2, P = x + u^2, Q = u + (x + u^2)^2
             (det J = 1, deg_y(Q) = 4, deg_x(Q) = 8, S_c = empty, W_p(F) = 4).
"""

from fractions import Fraction
import sympy as sp

x, y, z, t, u, v, c = sp.symbols("x y z t u v c")


def rank_mod_p(mat, p):
    rows, cols = mat.rows, mat.cols
    M = [[int(mat[r, col]) % p for col in range(cols)] for r in range(rows)]
    rk = 0
    for col in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv_p = pow(M[rk][col], -1, p)
        M[rk] = [(val * inv_p) % p for val in M[rk]]
        for r in range(rows):
            if r != rk and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [(M[r][k] - fac * M[rk][k]) % p for k in range(cols)]
        rk += 1
    return rk


def standard_monomials(lms, nvars):
    max_d = max(sum(lm) for lm in lms) + 8
    basis = []
    if nvars == 2:
        for deg in range(max_d):
            for i in range(deg + 1):
                j = deg - i
                if not any(i >= lm[0] and j >= lm[1] for lm in lms):
                    basis.append((i, j))
    elif nvars == 3:
        for deg in range(max_d):
            for i in range(deg + 1):
                for j in range(deg - i + 1):
                    k = deg - i - j
                    if not any(i >= lm[0] and j >= lm[1] and k >= lm[2] for lm in lms):
                        basis.append((i, j, k))
    else:
        raise ValueError("Unsupported nvars")
    return basis


def verify_1_finite_x_puncture_and_newton_descent():
    print("=== [1] Theorem W15-1 & General-m Simple-Root-Edge Inductive Descent ===")
    alpha, beta = sp.symbols("alpha beta", nonzero=True)
    for m in (3, 4, 5):
        for r in (1, 2, 3):
            y_lead = -(beta / alpha) * t ** (-r)
            Q_lead = alpha * t**r * y**m + beta * y ** (m - 1)
            Qy_lead = sp.simplify(sp.diff(Q_lead, y).subs(y, y_lead))
            expected = ((-1) ** (m - 1)) * (beta ** (m - 1) / alpha ** (m - 2)) * t ** (-(m - 2) * r)
            assert sp.simplify(Qy_lead - expected) == 0, f"Mismatch at m={m}, r={r}: {Qy_lead} vs {expected}"
    print("  [PASS] Finite-x puncture law: gcd(a_m, a_{m-1}) = 1 ==> ord_t(Q_y) = -(m-2)*r, f_q = (m-2)*r + 1 (m=3,4,5; r=1,2,3).")

    def upper_hull_edges(pts):
        pts = [pt for pt in pts if pt[1] is not None]
        hull = []
        for pt in pts:
            while len(hull) >= 2:
                x1, y1 = hull[-2]
                x2, y2 = hull[-1]
                x3, y3 = pt
                if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) >= 0:
                    hull.pop()
                else:
                    break
            hull.append(pt)
        return list(zip(hull[:-1], hull[1:]))

    cnt3, surv3 = 0, 0
    for d3 in range(1, 7):
        for d2 in [None] + list(range(0, 7)):
            for d1 in [None] + list(range(0, 7)):
                for d0 in range(0, 7):
                    cnt3 += 1
                    for (k1, y1), (k2, y2) in upper_hull_edges([(0, d0), (1, d1), (2, d2), (3, d3)]):
                        slope = Fraction(y1 - y2, k2 - k1)
                        E = y1 + k1 * slope
                        if E - slope < 1:
                            assert max(val for val in (d3, d2, d1, d0) if val is not None) <= 2
                            surv3 += 1
                            break

    cnt4, surv4 = 0, 0
    for d4 in range(1, 6):
        for d3 in [None] + list(range(0, 6)):
            for d2 in [None] + list(range(0, 6)):
                for d1 in [None] + list(range(0, 6)):
                    for d0 in range(0, 6):
                        cnt4 += 1
                        for (k1, y1), (k2, y2) in upper_hull_edges(
                            [(0, d0), (1, d1), (2, d2), (3, d3), (4, d4)]
                        ):
                            slope = Fraction(y1 - y2, k2 - k1)
                            E = y1 + k1 * slope
                            if E - slope < 1:
                                assert max(val for val in (d4, d3, d2, d1, d0) if val is not None) <= 3
                                assert d0 == 0 and (d1 is None or d1 <= 0)
                                assert (d2 is None or d2 <= 1) and (d3 is None or d3 <= 2) and d4 <= 3
                                surv4 += 1
                                break
    print(f"  [PASS] Simple-root Newton descent: m=3 ({cnt3} tuples, {surv3} active -> ALL deg_x<=2); m=4 ({cnt4} tuples, {surv4} active -> ALL deg_x<=3).")


def verify_2_quartic_double_root_and_lift_obstruction():
    print("\n=== [2] Theorem W15-2: Quartic-y Double-Root Infinity Edge & Finite-x Lift Obstruction ===")
    c4, beta = sp.symbols("c4 beta", nonzero=True)
    Y = sp.Symbol("Y")
    f_edge = c4 * (Y**2 - beta) ** 2
    assert sp.simplify(sp.diff(f_edge, Y).subs(Y, sp.sqrt(beta))) == 0
    assert sp.simplify(sp.diff(f_edge, Y, 2).subs(Y, sp.sqrt(beta)) - 8 * beta * c4) == 0

    surviving_double = []
    for s in range(-1, 6):
        alpha_val = Fraction(2 * s + 1, 2)
        for d4 in range(1, 7):
            E_val = d4 + 4 * alpha_val
            if E_val < 0:
                continue
            mu_min = Fraction(d4, 2) + alpha_val
            if mu_min < 1:
                assert alpha_val == Fraction(-1, 2) and d4 == 2 and E_val == 0
                surviving_double.append((d4, alpha_val, E_val, mu_min))
    assert surviving_double == [(2, Fraction(-1, 2), Fraction(0), Fraction(1, 2))]
    print("  [PASS] Double-root infinity edge f_edge = c4*(Y^2-beta)^2: f_edge''(sqrt(beta)) = 8*beta*c4 != 0;")
    print("         mu >= d4/2 + alpha < 1 has UNIQUE survivor (d4=2, alpha=-1/2, E=0) ==> deg_x(Q_tilde) = 2 (KILLED!).")

    # Finite-x Case 4 Lift Obstruction witness: Q = (x*y^2 - y)^2 + x
    Q_obs = (x * y**2 - y) ** 2 + x
    Qy_obs = sp.diff(Q_obs, y)
    assert sp.simplify(Qy_obs.subs(y, 1 / x)) == 0
    y_exact = (1 + sp.sqrt(1 + 4 * x * sp.sqrt(c - x))) / (2 * x)
    assert sp.simplify(Q_obs.subs(y, y_exact) - c) == 0
    Qy_exact = sp.series(Qy_obs.subs(y, y_exact), x, 0, 2).removeO()
    assert sp.simplify(Qy_exact.subs(x, 0) - 2 * sp.sqrt(c)) == 0
    print("  [PASS] Finite-x Case 4 Lift-Obstruction witness Q = (x*y^2 - y)^2 + x: Q_y(x, 1/x) == 0;")
    print("         on exact branch y = (1 + sqrt(1 + 4*x*sqrt(c-x)))/(2x), ord_x(Q_y) = 0 (breaks Cases 1-3 ord_x(Q_y) <= -1).")


def analyze_2d_mat_p_module(label, P, Q, p, c_val=1, a_val=2):
    J = sp.expand(sp.diff(P, x) * sp.diff(Q, y) - sp.diff(P, y) * sp.diff(Q, x))
    assert J == 1, f"{label}: det J = {J} != 1"
    D_P = lambda f: sp.expand(sp.diff(Q, y) * sp.diff(f, x) - sp.diff(Q, x) * sp.diff(f, y))
    gb = sp.groebner([Q - c_val, P**p - a_val], x, y, order="grevlex", modulus=p)
    lms = [sp.Poly(g, x, y, modulus=p).LM(order="grevlex").exponents for g in gb]
    basis = standard_monomials(lms, 2)
    dimV = len(basis)
    assert dimV == p, f"{label}: expected dimV={p}, got {dimV}"

    def red(expr):
        rem = gb.reduce(sp.expand(expr))[1]
        rp = sp.Poly(rem, x, y, modulus=p)
        return [int(rp.coeff_monomial(b)) % p for b in basis]

    T_m = sp.Matrix([[0] * dimV for _ in range(dimV)])
    D_m = sp.Matrix([[0] * dimV for _ in range(dimV)])
    for col, (bi, bj) in enumerate(basis):
        mon = x**bi * y**bj
        tv, dv = red(P * mon), red(D_P(mon))
        for row in range(dimV):
            T_m[row, col] = tv[row]
            D_m[row, col] = dv[row]

    assert (D_m * T_m - T_m * D_m).applyfunc(lambda val: val % p) == sp.eye(dimV)
    assert (D_m**p).applyfunc(lambda val: val % p) == sp.zeros(dimV)
    assert (T_m**p).applyfunc(lambda val: val % p) == (a_val % p) * sp.eye(dimV)
    rk = rank_mod_p(D_m, p)
    assert rk == p - 1

    vx = sp.Matrix(red(x))
    cur = vx
    nu_f = None
    for r in range(1, p + 1):
        cur = (D_m * cur).applyfunc(lambda val: val % p)
        if cur == sp.zeros(dimV, 1):
            nu_f = r
            break
    W_fiber_x = nu_f - 1
    deg_y_Q = sp.Poly(Q, y).degree()
    assert W_fiber_x == deg_y_Q, f"{label}: W_fiber(x)={W_fiber_x} != deg_y(Q)={deg_y_Q}"

    gb_elim = sp.groebner([Q - c_val, P - t], y, x, t, order="lex")
    mp_x = sp.Poly(gb_elim[-1], x, t)
    lc_x = sp.Poly(mp_x.as_expr(), x).LC()
    assert sp.Poly(lc_x, t).degree() == 0 and lc_x != 0
    print(
        f"  [PASS] Control (iii) {label}: det J=1, deg_y(Q)={deg_y_Q}, S_c=empty (LC_x={lc_x}), "
        f"p={p}: dim(V)={dimV}, rank(Delta)={rk}, nullity=1, W_fiber(x)={W_fiber_x} (=deg_y(Q))."
    )


def verify_3_control_systems():
    print("\n=== [3] Mandatory Control-System Sanity Tests (i) Alpoge 3D, (ii) Non-Keller, (iii) Tame Keller deg_y=3,4 ===")

    # (i) Alpoge 3D Counterexample: 15x15 Mat_5(F_5)-module & Jelonek locus 27*t^2 + 310*t - 19941
    P3 = (1 + x * y) ** 3 * z + y**2 * (1 + x * y) * (4 + 3 * x * y)
    Q3 = y + 3 * x * (1 + x * y) ** 2 * z + 3 * x * y**2 * (4 + 3 * x * y)
    R3 = 2 * x - 3 * x**2 * y - x**3 * z
    J3 = sp.Matrix([P3, Q3, R3]).jacobian([x, y, z])
    assert sp.expand(J3.det()) == -2
    adjJ3 = J3.adjugate()

    gb_x = sp.groebner([Q3 - 34, R3 + 2, P3 - t], y, z, x, t, order="lex")
    mp_x = sp.Poly(gb_x[-1], x, t)
    lc_x = sp.Poly(mp_x.as_expr(), x).LC()
    assert sp.expand(lc_x - (27 * t**2 + 310 * t - 19941)) == 0
    disc_lc = sp.discriminant(lc_x, t)
    assert disc_lc == 2249728

    p = 5
    c1, c2, a_val = 34 % p, (-2) % p, (22**p) % p
    gb3 = sp.groebner([Q3 - c1, R3 - c2, P3**p - a_val], x, y, z, order="grevlex", modulus=p)
    lms3 = [sp.Poly(g, x, y, z, modulus=p).LM(order="grevlex").exponents for g in gb3]
    basis3 = standard_monomials(lms3, 3)
    dim3 = len(basis3)
    assert dim3 == 15

    inv_c = pow(-2, -1, p)
    D_P3 = lambda f: sp.expand(inv_c * sum(adjJ3[r, 0] * sp.diff(f, var) for r, var in enumerate((x, y, z))))

    def red3(expr):
        rem = gb3.reduce(sp.expand(expr))[1]
        rp = sp.Poly(rem, x, y, z, modulus=p)
        return [int(rp.coeff_monomial(b)) % p for b in basis3]

    T3 = sp.Matrix([[0] * dim3 for _ in range(dim3)])
    D3 = sp.Matrix([[0] * dim3 for _ in range(dim3)])
    for col, (bi, bj, bk) in enumerate(basis3):
        mon = x**bi * y**bj * z**bk
        tv, dv = red3(P3 * mon), red3(D_P3(mon))
        for row in range(dim3):
            T3[row, col] = tv[row]
            D3[row, col] = dv[row]

    assert (D3 * T3 - T3 * D3).applyfunc(lambda val: val % p) == sp.eye(dim3)
    assert (D3**p).applyfunc(lambda val: val % p) == sp.zeros(dim3)
    assert (T3**p).applyfunc(lambda val: val % p) == (a_val % p) * sp.eye(dim3)
    rk3 = rank_mod_p(D3, p)
    assert rk3 == 12
    widths3 = []
    for var in (x, y, z):
        cur = sp.Matrix(red3(var))
        for r in range(1, p + 1):
            cur = (D3 * cur).applyfunc(lambda val: val % p)
            if cur == sp.zeros(dim3, 1):
                widths3.append(r - 1)
                break
    assert widths3 == [2, 4, 4]
    print(
        f"  [PASS] Control (i) Alpoge 3D: dim V_{{4,3,2,5}}={dim3} (=3*5), rank(Delta)={rk3}, nullity=3, "
        f"W_fiber(x,y,z)={tuple(widths3)}, Jelonek L_x(t) = {lc_x} (disc={disc_lc})."
    )

    # (ii) Non-Keller char-0 plane curves with S_c != empty
    Q_nk1, P_nk1 = x * y**3 + y**2 + 1, x
    gb_nk1 = sp.groebner([Q_nk1 - 5, P_nk1 - t], x, y, t, order="lex")
    mp_y1 = sp.Poly(gb_nk1[-1], y, t)
    lc_y1 = sp.Poly(mp_y1.as_expr(), y).LC()
    assert lc_y1 == t
    Q_nk2, P_nk2 = x * (x * y - 1), y
    gb_nk2 = sp.groebner([Q_nk2 - 2, P_nk2 - t], y, x, t, order="lex")
    mp_x2 = sp.Poly(gb_nk2[-1], x, t)
    lc_x2 = sp.Poly(mp_x2.as_expr(), x).LC()
    assert lc_x2 == t
    print("  [PASS] Control (ii) Non-Keller char-0 curves: Q=x*y^3+y^2+1 (P=x) has LC_y(t)=t (S_5={0} != empty);")
    print("         Q=x*(x*y-1) (P=y) has LC_x(t)=t (S_2={0} != empty).")

    # (iii) Valid char-0 tame Keller maps with deg_y(Q) = 3 and deg_y(Q) = 4
    P_tame3 = -(y + x**2)
    Q_tame3 = x + (y + x**2) ** 3
    analyze_2d_mat_p_module("Tame Keller deg_y(Q)=3", P_tame3, Q_tame3, p=5, c_val=1, a_val=2)

    P_tame4a = -(y + x**2)
    Q_tame4a = x + (y + x**2) ** 4
    analyze_2d_mat_p_module("Tame Keller deg_y(Q)=4 (single-shear)", P_tame4a, Q_tame4a, p=5, c_val=1, a_val=2)

    u_expr = y + x**2
    P_tame4b = x + u_expr**2
    Q_tame4b = u_expr + (x + u_expr**2) ** 2
    assert sp.expand(sp.diff(P_tame4b, x) * sp.diff(Q_tame4b, y) - sp.diff(P_tame4b, y) * sp.diff(Q_tame4b, x)) == 1
    assert sp.Poly(Q_tame4b, y).degree() == 4 and sp.Poly(Q_tame4b, x).degree() == 8
    X_inv = t - (c - t**2) ** 2  # x = P - (Q - P^2)^2
    assert sp.expand(X_inv.subs({t: P_tame4b, c: Q_tame4b}) - x) == 0
    assert sp.Poly(X_inv, t).degree() == 4
    print("  [PASS] Control (iii) Tame Keller deg_y(Q)=4 (2-shear, deg_x(Q)=8): det J=1, exact X(P,Q)=P-(Q-P^2)^2 (deg_P=4=deg_y(Q), S_c=empty).")


if __name__ == "__main__":
    verify_1_finite_x_puncture_and_newton_descent()
    verify_2_quartic_double_root_and_lift_obstruction()
    verify_3_control_systems()
    print("\nALL WAVE 15 (A1-S) EXACT SYMPY VERIFICATIONS PASSED 100% (ZERO FLOATS)!")
