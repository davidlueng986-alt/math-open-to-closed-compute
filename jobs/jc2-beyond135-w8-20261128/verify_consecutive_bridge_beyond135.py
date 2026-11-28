#!/usr/bin/env python3
"""
SymPy & exact arithmetic verification for Wave 8:
  (A) Regular-Horizontal Chart-Bridge, Consecutive (k+1, k) G = 2 Lock,
      Regime 3 Endpoint 2 Exact Angle Count, and Laurent Keller G=2/D=2 Witness.
  (B) Case I Regular-Corner Lattice-Step Elimination across Infinite Families
      and the Degree-135+ Frontier (including Degree 140, 144, 147, 150).
"""
import math
import sympy as sp


def verify_laurent_keller_witness():
    x, y, a_p, b, Y_p, t = sp.symbols("x y a_p b Y_p t", positive=True)
    U = 2 * x**2 * y
    V = 1 / (2 * x)
    jac_UV = sp.simplify(sp.diff(U, x) * sp.diff(V, y) - sp.diff(U, y) * sp.diff(V, x))
    assert jac_UV == 1, f"Expected [U, V] = 1, got {jac_UV}"

    P = U**4
    Q = U**6 + sp.Rational(1, 4) * U**(-3) * V
    jac_PQ = sp.simplify(sp.diff(P, x) * sp.diff(Q, y) - sp.diff(P, y) * sp.diff(Q, x))
    assert jac_PQ == 1, f"Expected [P, Q] = 1, got {jac_PQ}"

    rem = sp.simplify(Q - U**6)
    assert rem == sp.Rational(1, 64) / (x**7 * y**3)

    rem_reg = sp.series(rem.subs(y, a_p * x + b).subs(x, 1 / t), t, 0, 12)
    assert sp.simplify(rem_reg.removeO().coeff(t, 10) - 1 / (64 * a_p**3)) == 0
    for k_pow in range(0, 10):
        assert rem_reg.removeO().coeff(t, k_pow) == 0

    rem_hor = sp.series(rem.subs(y, Y_p).subs(x, 1 / t), t, 0, 9)
    assert sp.simplify(rem_hor.removeO().coeff(t, 7) - 1 / (64 * Y_p**3)) == 0
    for k_pow in range(0, 7):
        assert rem_hor.removeO().coeff(t, k_pow) == 0

    U2 = 2 * x**2 * y + 3 * x + 5
    assert sp.simplify(sp.diff(U2, x) * sp.diff(V, y) - sp.diff(U2, y) * sp.diff(V, x)) == 1
    P2 = sp.expand(U2**2 + 4 * U2 + V)
    Q2 = sp.expand(P2**3 + 7 * P2 - U2)
    assert sp.simplify(sp.diff(P2, x) * sp.diff(Q2, y) - sp.diff(P2, y) * sp.diff(Q2, x)) == 1
    rem2 = sp.sqrt(P2 + 4) - (U2 + 2)
    r2_reg = sp.series(rem2.subs(y, a_p * x + b).subs(x, 1 / t), t, 0, 5)
    r2_hor = sp.series(rem2.subs(y, Y_p).subs(x, 1 / t), t, 0, 4)
    assert sp.simplify(r2_reg.removeO().coeff(t, 4) - 1 / (8 * a_p)) == 0
    assert sp.simplify(r2_hor.removeO().coeff(t, 3) - 1 / (8 * Y_p)) == 0
    print("[PASS] Laurent Keller G=2/D=2 witness & Chart-Bridge prefix coupling verified.")


def verify_chart_bridge_and_endpoint2():
    for p1 in range(2, 10):
        for p2 in range(1, p1):
            if math.gcd(p1, p2) != 1:
                continue
            for g in range(1, 15):
                m = g * (p1 + p2)
                d = g * p1
                for s in range(-g - 3, g + 3):
                    lhs_reg = (p1 + p2) * s > 2 - m
                    lhs_hor = p1 * s > 1 - d
                    rhs = s >= 1 - g
                    assert lhs_reg == rhs and lhs_hor == rhs

    for p1 in range(2, 9):
        for p2 in range(1, p1):
            if math.gcd(p1, p2) != 1:
                continue
            for g in range(1, 25):
                for D in range(1, g + 1):
                    if g % D != 0:
                        continue
                    d = g * p1
                    r = g * p2
                    ex = p1 * D
                    surv = [m for m in range(1, r) if (m * ex) % d == 0]
                    assert len(surv) == p2 * D - 1
                    if p1 == 2 and p2 == 1 and D == 1:
                        assert surv == []
                    if p1 == 2 and p2 == 1 and D == 2:
                        assert surv == [g // 2]
    print("[PASS] Chart-Bridge index ranges & Endpoint 2 exact counts verified.")


def verify_case1_infinite_families_and_beyond135():
    for S in range(4, 15):
        for a in range(1, 25):
            for b in range(a + 1, 50):
                assert math.gcd(S * b - 1, S * a - 1) == math.gcd(b - a, S * a - 1)

    for G in range(1, 15):
        for k in range(1, 15):
            a, b = G * k, G * (k + 1)
            for m in range(2, 10):
                for n in range(m + 1, 12):
                    if math.gcd(m, n) != 1:
                        continue
                    S = m + n
                    assert math.gcd(S * b - 1, S * a - 1) == 1
                    rho = S * b - 1
                    assert rho > m * b and rho > n * b

    for a in range(1, 20):
        b = 3 * a
        for m in range(2, 10):
            for n in range(m + 1, 12):
                if math.gcd(m, n) != 1:
                    continue
                S = m + n
                if (S * a) % 2 == 0:
                    assert math.gcd(S * b - 1, S * a - 1) == 1
                    assert S * b - 1 > n * b

    for a in range(1, 20):
        b = 4 * a
        for m in range(2, 10):
            for n in range(m + 1, 12):
                if math.gcd(m, n) != 1:
                    continue
                S = m + n
                if (S * a) % 3 != 1:
                    assert math.gcd(S * b - 1, S * a - 1) == 1
                    assert S * b - 1 > n * b

    for m in range(2, 8):
        for n in range(m + 1, 10):
            if math.gcd(m, n) != 1:
                continue
            l = m + n
            for b in range(2, 12):
                for a in range(2, l * b):
                    if math.gcd(l * b - 1, a - 1) == 1:
                        num = l * (l * b - 1)
                        den = l * a - l
                        g = math.gcd(num, den)
                        rho = num // g
                        assert rho == l * b - 1
                        assert math.gcd(rho, l) == 1
                        delta_b = rho // math.gcd(rho, l)
                        assert delta_b == l * b - 1 > n * b

    for (a, l, b, exp_rho, exp_s) in [(16, 5, 6, 29, 15), (18, 5, 8, 39, 17)]:
        for (m, n) in [(3, 2), (2, 3)]:
            S = m + n
            num = l * (S * b - 1)
            den = S * a - l
            g = math.gcd(num, den)
            rho, s = num // g, den // g
            delta_b = rho // math.gcd(rho, l)
            assert (rho, s) == (exp_rho, exp_s)
            assert delta_b == exp_rho > max(m, n) * b

    corners = [
        (4, 12), (6, 15), (6, 18), (6, 24), (7, 21),
        (8, 28), (8, 32), (8, 40), (9, 21), (9, 24),
        (9, 27), (9, 36), (10, 25), (10, 30), (10, 40),
        (11, 33), (12, 28), (12, 30), (12, 33), (12, 36),
        (14, 35), (15, 35), (18, 30),
    ]
    total = 0
    blocked = 0
    for a, b in corners:
        s_ab = a + b
        for n in range(3, 160 // s_ab + 1):
            d2 = n * s_ab
            if not (135 < d2 <= 160):
                continue
            for m in range(2, n):
                if math.gcd(m, n) != 1:
                    continue
                total += 1
                S = m + n
                g = math.gcd(S * b - 1, S * a - 1)
                rho = (S * b - 1) // g
                if rho > n * b:
                    blocked += 1
    assert total == 35 and blocked == 26
    print(f"[PASS] All Case I infinite families & 135<d2<=160 frontier ({blocked}/{total} Case I blocked) verified.")


if __name__ == "__main__":
    verify_laurent_keller_witness()
    verify_chart_bridge_and_endpoint2()
    verify_case1_infinite_families_and_beyond135()
    print("ALL WAVE 8 VERIFICATIONS PASSED.")
