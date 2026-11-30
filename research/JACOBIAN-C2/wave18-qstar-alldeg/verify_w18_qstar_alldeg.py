#!/usr/bin/env python3
"""
Wave 18 (All-Degree Full-Closure Siege on Q* => JC_2):
Exact Symbolic Verification of:
  1. Universal All-r Critical-Boundary ODE Vanishing Cascade (r >= 2, gcd(r, e) = 1)
  2. Exact g_P-adic Levels 1..r for r=4, m=2 (Monic (8, 10)) & Universal Odd-Power Formula
  3. Stage 2 Squarefree m >= 3 Fractional-Power Nonvanishing via ODE Cascade
  4. Stage 2 Repeated-Root Lift-Obstruction Witness (Nilpotent Perturbation & Power Collapse)
  5. Mandatory Control-System Sanity Tests (Char-p Frobenius p|r & p|m, Alpoge 3D, Char-0 Tame Towers)

ZERO floating-point arithmetic. All checks performed over exact Q / Z / F_p in SymPy.
"""

import sympy as sp
from math import gcd


def test_1_all_r_ode_vanishing_cascade():
    print("=== [Test 1] Universal All-r Critical-Boundary ODE Vanishing Cascade ===")
    z = sp.Symbol("z")
    total_checked = 0
    for r in [2, 3, 4, 5, 6]:
        u = sp.symbols(f"u2:{r+1}")
        U = 1 + sum(u[k - 2] * z**k for k in range(2, r + 1))
        e_vals = [e for e in range(2, 2 * r + 5) if gcd(r, e) == 1][:5]
        for e in e_vals:
            H = sp.series(U ** sp.Rational(e, r), z, 0, e + r + 3).removeO()
            c = [sp.expand(H.coeff(z, n)) for n in range(e + r + 3)]
            # Exact ODE recurrence:
            # r*(n+1)*c_{n+1} = sum_{k=2..r} ((e+r)*k - r*(n+1)) * u_k * c_{n+1-k}
            for n in range(r - 1, e + r + 2):
                lhs = r * (n + 1) * c[n + 1]
                rhs = sum(
                    ((e + r) * k - r * (n + 1)) * u[k - 2] * c[n + 1 - k]
                    for k in range(2, r + 1)
                )
                assert sp.expand(lhs - rhs) == 0, f"ODE mismatch at r={r}, e={e}, n={n}"
            # Critical decoupling at n = e + r - 1: coefficient of c_e (k = r) vanishes identically!
            n_crit = e + r - 1
            assert (e + r) * r - r * (n_crit + 1) == 0
            lhs_crit = r * (e + r) * c[e + r]
            rhs_crit = sum(
                ((e + r) * k - r * (e + r)) * u[k - 2] * c[e + r - k]
                for k in range(2, r)
            )
            assert sp.expand(lhs_crit - rhs_crit) == 0
            total_checked += 1
        print(f"  r={r}: PASS exact ODE recurrence & decoupling at n=e+r-1 for e in {e_vals}")

    # Explicitly verify unique trivial solution u2=u3=u4=0 for r=4, e in {3, 5}
    u2, u3, u4 = sp.symbols("u2 u3 u4")
    U4 = 1 + u2 * z**2 + u3 * z**3 + u4 * z**4
    for e in [3, 5]:
        H4 = sp.series(U4 ** sp.Rational(e, 4), z, 0, e + 5).removeO()
        eqs = [sp.expand(H4.coeff(z, e + L)) for L in [1, 2, 3]]
        sols = sp.solve(eqs, [u2, u3, u4], dict=True)
        assert sols == [{u2: 0, u3: 0, u4: 0}], f"Unexpected solution at r=4, e={e}: {sols}"
    print("  r=4, e in {3, 5}: PASS unique solution u2=u3=u4=0 to c_{e+1}=c_{e+2}=c_{e+3}=0.")

    # Verify why gcd(r, e) > 1 (r=4, e=2 => monic (8, 4)) allows U4 = (1 + u2/2 * z^2)^2
    H42 = sp.series(U4 ** sp.Rational(2, 4), z, 0, 7).removeO()
    eqs42 = [sp.expand(H42.coeff(z, 2 + L)) for L in [1, 2, 3]]
    sols42 = sp.solve(eqs42, [u2, u3, u4], dict=True)
    assert sols42 == [{u3: 0, u4: u2**2 / 4}]
    print(f"  r=4, e=2 (gcd=2 > 1): Confirmed U(z) = (1 + (u2/2)z^2)^2 satisfies c3=c4=c5=0: {sols42}")
    print(f"  PASS: {total_checked} (r, e) ODE cascades verified identically.")


def test_2_stage1_all_r_odd_power_formula():
    print("\n=== [Test 2] Stage 1 (m=2, General r): Exact Odd-Power Pure-a Formula ===")
    x, a, t = sp.symbols("x a t")
    # Verify r_L(g^(kap - 1/2)) = C(2n, n)/4^n * a^n * x for n = kap + L - 1 >= 0, else 0
    # across r=4 (L=1..4) and r=5 (L=1..5) and odd j from -(2r-3) up to 11
    for r in [4, 5]:
        for j in range(-(2 * r - 3), 12, 2):
            kap = (j + 1) // 2
            order = max(0, j) + 2 * r + 2
            s = sp.series((1 + a * t**2) ** sp.Rational(j, 2), t, 0, order).removeO()
            cs = [
                sp.expand(s.coeff(t, j + m)) if (j + m) >= 0 else sp.Integer(0)
                for m in range(1, 2 * r + 1)
            ]
            for L in range(1, r + 1):
                rL = sum(
                    sp.binomial(L - 1, s_idx)
                    * a**s_idx
                    * (cs[2 * L - 2 - 2 * s_idx] * x + cs[2 * L - 1 - 2 * s_idx])
                    for s_idx in range(L)
                )
                rL = sp.expand(rL)
                n = kap + L - 1
                expected = (
                    sp.Integer(0)
                    if n < 0
                    else sp.binomial(2 * n, n) / sp.Integer(4) ** n * a**n * x
                )
                assert sp.expand(rL - expected) == 0, f"Mismatch r={r}, j={j}, L={L}"
        print(f"  r={r}: PASS exact r_L(g^(k-1/2)) = C(2n,n)/4^n * a^n * x for all L=1..{r}, odd j in [{-(2*r-3)}..11].")


def test_3_stage2_squarefree_and_obstructions():
    print("\n=== [Test 3] Stage 2 (m >= 3): Squarefree Nonvanishing & Repeated-Root Obstructions ===")
    x, a1, a0, t, c = sp.symbols("x a1 a0 t c")

    # (3a) Verify r_L(g^(j/3)) != 0 for all (a1, a0) != (0, 0), j in [1,2,4,5,7,8], L in [1,2,3]
    g3 = x**3 + a1 * x + a0
    g3_t = sp.expand(g3.subs(x, 1 / t) * t**3)
    for j in [1, 2, 4, 5, 7, 8]:
        order = j + 10
        s = sp.series(g3_t ** sp.Rational(j, 3), t, 0, order).removeO()
        tail = sum(s.coeff(t, j + k) * t**k for k in range(1, 10))
        rem_tail = tail
        for L in [1, 2, 3]:
            prod = sp.expand(g3_t * rem_tail)
            c2 = sp.expand(prod.coeff(t, 1))
            c1 = sp.expand(prod.coeff(t, 2))
            c0 = sp.expand(prod.coeff(t, 3))
            sols_a1_1 = sp.solve([c2.subs(a1, 1), c1.subs(a1, 1), c0.subs(a1, 1)], a0)
            sols_a1_0 = sp.solve([c2.subs(a1, 0), c1.subs(a1, 0), c0.subs(a1, 0)], [a0], dict=True)
            assert sols_a1_1 == [], f"Unexpected vanishing at a1=1, j={j}, L={L}: {sols_a1_1}"
            assert sols_a1_0 == [{a0: 0}], f"Unexpected vanishing at a1=0, j={j}, L={L}: {sols_a1_0}"
            new_rem = sp.expand(prod - (c2 * t + c1 * t**2 + c0 * t**3))
            rem_tail = sum(new_rem.coeff(t, k) * t ** (k - 3) for k in range(4, 10 - 3 * (L - 1)))
    print("  (3a) m=3 fractional powers: PASS r_L(g_P*^(j/3)) != 0 for all (a1, a0) != (0, 0), j in [1..8], L=1..3.")

    # (3b) Obstruction I: Repeated root nilpotency at m=3, r=2, e=3 (Monic (6, 9))
    g_rep = sp.expand((x - 1) ** 2 * (x + 2))
    A0_nil = sp.expand((x - 1) * (x + 2))
    q_sq, r_sq = sp.div(A0_nil**2, g_rep, x)
    assert r_sq == 0 and sp.expand(q_sq - (x + 2)) == 0
    # Full Level-1 calculation of (g_rep^2 + c*A0_nil)^(3/2):
    P_nil = sp.expand(g_rep**2 + c * A0_nil)
    P_nil_t = sp.expand(P_nil.subs(x, 1 / t) * t**6)
    s_nil = sp.series(P_nil_t ** sp.Rational(3, 2), t, 0, 16).removeO()
    tail_nil = sum(sp.expand(s_nil.coeff(t, 9 + k)) * t**k for k in range(1, 7))
    g_rep_t = sp.expand(g_rep.subs(x, 1 / t) * t**3)
    prod1 = sp.expand(g_rep_t * tail_nil)
    r1_nil = sp.expand(prod1.coeff(t, 1) * x**2 + prod1.coeff(t, 2) * x + prod1.coeff(t, 3))
    assert r1_nil == -c**3 / 16
    print(f"  (3b) Obstruction I (m=3 repeated root): (A0*)^2 = (x+2)*g_P* + 0 (nilpotent mod g_P*);")
    print(f"       leading c^2 (weight 4T) term vanishes identically, dropping r_1 to {r1_nil} (weight 6T-6d < 4T).")

    # (3c) Obstruction II: Exact fractional-power collapse at m=4 when g_P* = (x^2 - 1)^2
    g4_sq = sp.expand((x**2 - 1) ** 2)
    g4_sq_t = sp.expand(g4_sq.subs(x, 1 / t) * t**4)
    # For j=2 (4 not| 2, gcd(4,2)=2): g4_sq^(2/4) = x^2 - 1 is polynomial => ALL r_L = 0!
    s4_2 = sp.series(g4_sq_t ** sp.Rational(2, 4), t, 0, 10).removeO()
    for k in range(3, 10):
        assert sp.expand(s4_2.coeff(t, k)) == 0
    print("  (3c) Obstruction II (m=4 perfect-square g_P* = (x^2-1)^2): g_P*^(2/4) = x^2-1 has r_L == 0 for ALL L >= 1!")


def test_4_control_systems():
    print("\n=== [Test 4] Mandatory Control-System Sanity Tests ===")
    x, y, z = sp.symbols("x y z")

    # (i-a) Char-p Frobenius with p | r (m=2, p=3 -> (6,10); p=5 -> (10,14); p=2 -> (8,10))
    for p, r, e in [(2, 4, 5), (3, 3, 5), (5, 5, 7)]:
        P_f = sp.expand((x**2 + y) ** r + x)
        Q_f = sp.expand(x ** (2 * e) + y)
        det_f = sp.expand(sp.diff(P_f, x) * sp.diff(Q_f, y) - sp.diff(P_f, y) * sp.diff(Q_f, x))
        det_mod = sp.Poly(det_f, x, y, modulus=p).as_expr()
        assert det_mod == 1, f"Char-{p} (p|r) failed: {det_mod}"
    print("  (i-a) Char-p Frobenius (p | r): (8,10) mod 2, (6,10) mod 3, (10,14) mod 5 all have det J == 1 (mod p). [PASS]")

    # (i-b) Char-p Frobenius with p | m (m=p, r=2, e=3 -> (2p, 3p) for p=3, 5)
    for p, r, e in [(3, 2, 3), (5, 2, 3)]:
        P_m = sp.expand((x**p + y**p) ** r - y)
        Q_m = sp.expand((x**p + y**p) ** e + x)
        det_m = sp.expand(sp.diff(P_m, x) * sp.diff(Q_m, y) - sp.diff(P_m, y) * sp.diff(Q_m, x))
        det_mod = sp.Poly(det_m, x, y, modulus=p).as_expr()
        assert det_mod == 1, f"Char-{p} (p|m) failed: {det_mod}"
    print("  (i-b) Char-p Frobenius (p | m): (6,9) mod 3 and (10,15) mod 5 have det J == 1 (mod p). [PASS]")

    # (ii) Alpoge 3D unimodular control for general (rm, em)
    for r, m, e in [(4, 2, 5), (5, 2, 7), (2, 3, 3), (3, 3, 4)]:
        P3 = x ** (r * m) + y
        Q3 = x ** (e * m) + z
        R3 = x
        J3 = sp.Matrix([
            [sp.diff(P3, x), sp.diff(P3, y), sp.diff(P3, z)],
            [sp.diff(Q3, x), sp.diff(Q3, y), sp.diff(Q3, z)],
            [sp.diff(R3, x), sp.diff(R3, y), sp.diff(R3, z)],
        ])
        assert sp.expand(J3.det()) == 1
    print("  (ii) Alpoge 3D control: det J(x^(rm)+y, x^(em)+z, x) = 1 for (8,10), (10,14), (6,9), (9,12). [PASS]")

    # (iii) Valid char-0 tame Keller towers (2r, 2kr) and (rm, krm) where r | e
    for r, m, k in [(4, 2, 2), (4, 2, 3), (5, 2, 2), (2, 3, 2), (3, 3, 2)]:
        P_t = sp.expand((x**m + y) ** r + x)
        Q_t = sp.expand(P_t**k + (x**m + y))
        det_t = sp.expand(sp.diff(P_t, x) * sp.diff(Q_t, y) - sp.diff(P_t, y) * sp.diff(Q_t, x))
        assert det_t == 1, f"Tame tower failed at r={r}, m={m}, k={k}: {det_t}"
    # Verify ODE truncation at e = k*r: c_{kr+1} = ... = c_{kr+r-1} = 0 identically for U(z)^k
    u2, u3, u4 = sp.symbols("u2 u3 u4")
    U4 = 1 + u2 * z**2 + u3 * z**3 + u4 * z**4
    for k in [1, 2]:
        e = 4 * k
        H = sp.series(U4 ** sp.Rational(e, 4), z, 0, e + 5).removeO()
        for L in [1, 2, 3]:
            assert sp.expand(H.coeff(z, e + L)) == 0
    print("  (iii) Char-0 tame Keller towers (8,16), (8,24), (10,20), (6,12), (9,18): det J = 1 & ODE truncates for r|e. [PASS]")


if __name__ == "__main__":
    test_1_all_r_ode_vanishing_cascade()
    test_2_stage1_all_r_odd_power_formula()
    test_3_stage2_squarefree_and_obstructions()
    test_4_control_systems()
    print("\nALL WAVE 18 EXACT SYMBOLIC VERIFICATIONS PASSED (ZERO FLOATS)!")
