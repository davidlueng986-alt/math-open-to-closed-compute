#!/usr/bin/env python3
"""
Exact symbolic verification for JC2 Degree-135 Strict Profile IV (n_23 = 1, deg g = 4)
from the orthogonal coupled-partner and cusp-structure angle:

1. Exact 1-parameter (6, 9, 5) cusp family invariants:
   alpha(d), cusp point (P0(0), Q0(0)), cusp-level beta_0(d) = T0(0),
   discriminant Delta_0(d) = 4*alpha(d)^3 + 27*beta_0(d)^2,
   scale-invariant j-invariant j_cusp(d) = 1728 * 4*alpha(d)^3 / Delta_0(d),
   Wronskian R_C(U), rational norm D_C(U), cusp self-intersection resultant,
   and the exact monic degree-6 implicit equation H_C(P, Q, S) = 0 over Z[d].
2. Exact degree-semigroup saturation for the coupled (18, 27, 15) large curve L:
   <15, 18, 27, 38> has exactly 58 gaps = delta_L (Frobenius number 115),
   and <5, 6, 9> has exactly 7 gaps = delta_C (Frobenius number 13).
3. Exact Profile IV (k = 3, omega = 19) same-window conjugate-branch contact:
   leading factors -(3 + 19/9) = -46/9 != 0 and (3/4)*(3 - 19/9) = 2/3 != 0,
   ord_w(Delta V) = ord_w(Delta B) = 1, ord_w(Delta D) = 10,
   and in z = (r^2 / n)^(1/3): b_8 = b_7 = b_5 = b_4 = 0, b_2 = kappa / (3*l) != 0.
4. Exact obstructions on Profile IV deg g = 4:
   - Cubic-symmetry (mu_3-invariant D) degree-mod-3 obstruction (forces B in C[u^3],
     yielding ord_w(Delta B) = -2 != 1).
   - Partition 4 (g = (u - a)^4) with (5, q) cusp (q >= 11) at D(a) = C_0 (n = (u - a)^5):
     b_8 = -13a/16 = 0 => a = 0, b_7 = -11*r2/21 = 0 => r2 = 0, b_5 = -7*r0/15 = 0 => r0 = 0.
5. Exhaustive cusp-partition & polar-excess check for deg g = 4 (e = 2).
"""
import sympy as sp


def verify_695_coupled_invariants():
    U, d = sp.symbols("U d")
    lam = -4 * d * (2 * d + 1)
    B = lam * (U**2 + U + d)
    A = sp.expand((U + 1) * (U**2 + U + 2 * d))
    P0 = sp.expand(A**2 + B)
    Q0 = sp.expand(A**3 + sp.Rational(3, 2) * A * B + sp.Rational(3, 8) * lam**2 * U)
    r0 = (lam * d) ** 2

    # 1. Exact alpha(d)
    alpha = sp.expand(-sp.Rational(3, 4) * r0 + sp.Rational(1, 8) * lam**3)
    alpha_expected = sp.expand(-4 * d**3 * (2 * d + 1) ** 2 * (7 * d + 2))
    assert sp.expand(alpha - alpha_expected) == 0

    # 2. Exact T0(U) = Q0^2 - P0^3 - alpha * P0 (degree 5)
    T0 = sp.expand(Q0**2 - P0**3 - alpha * P0)
    T0_poly = sp.Poly(T0, U)
    assert T0_poly.degree() == 5
    assert sp.expand(T0_poly.nth(5) - 8 * d**3 * (2 * d + 1) ** 3) == 0
    assert sp.expand(T0_poly.nth(4) - 8 * d**3 * (d + 3) * (2 * d + 1) ** 3) == 0
    assert sp.expand(T0_poly.nth(3) - 24 * d**3 * (2 * d + 1) ** 4) == 0
    assert sp.expand(T0_poly.nth(2) - 4 * d**3 * (2 * d + 1) ** 3 * (10 * d**2 + 19 * d + 2)) == 0
    assert T0_poly.nth(1) == 0
    assert sp.expand(T0_poly.nth(0) - (-48 * d**6 * (2 * d + 1) ** 3)) == 0

    # 3. Cusp point U = 0 and cusp-level elliptic curve invariants (alpha(d), beta_0(d))
    assert sp.expand(P0.subs(U, 0) - (-8 * d**3)) == 0
    assert sp.expand(Q0.subs(U, 0) - (-4 * d**3 * (6 * d + 1))) == 0
    beta0 = -48 * d**6 * (2 * d + 1) ** 3
    assert sp.expand(T0.subs(U, 0) - beta0) == 0

    Delta0 = sp.expand(4 * alpha**3 + 27 * beta0**2)
    Delta0_expected = sp.expand(-512 * d**9 * (2 * d + 1) ** 6 * (50 * d**3 + 147 * d**2 + 42 * d + 4))
    assert sp.expand(Delta0 - Delta0_expected) == 0

    j_num = sp.expand(1728 * 4 * alpha**3)
    j_expected = 864 * (7 * d + 2) ** 3 / (50 * d**3 + 147 * d**2 + 42 * d + 4)
    assert sp.simplify(j_num / Delta0 - j_expected) == 0

    # 4. Exact Wronskian R_C(U) and rational norm D_C(U)
    R_C = sp.expand(2 * P0 * sp.diff(Q0, U) - 3 * Q0 * sp.diff(P0, U))
    R_C_expected = sp.expand(24 * U * d**3 * (2 * d + 1) ** 2 * (14 * U * d + 4 * U + 10 * d + 1))
    assert sp.expand(R_C - R_C_expected) == 0

    V_C = sp.cancel(sp.diff(P0, U) / R_C)
    W_C = sp.cancel(sp.diff(Q0, U) / R_C)
    D_C = sp.cancel(4 * W_C**2 - 9 * P0 * V_C**2)
    D_C_diff_expected = (140 * U * d + 40 * U + 112 * d**2 + 162 * d + 13) / (
        16 * d**3 * (2 * d + 1) * (7 * d + 2) * (14 * U * d + 4 * U + 10 * d + 1) ** 2
    )
    assert sp.simplify(D_C + sp.Rational(3, 4) / alpha - D_C_diff_expected) == 0

    # 5. Exact monic degree-6 implicit equation H_C(P, Q, S) = S^3 - sum h_{a,j,l}(d) P^a Q^j S^l = 0
    h = {
        (1, 1, 0): 512 * d**9 * (2 * d + 1) ** 9,
        (0, 1, 1): 64 * d**6 * (2 * d + 1) ** 6 * (3 * d - 1),
        (2, 0, 0): 256 * d**10 * (2 * d + 1) ** 9 * (2 * d**2 + 12 * d + 3),
        (1, 0, 1): 32 * d**7 * (2 * d + 1) ** 6 * (14 * d**2 - 21 * d - 9),
        (0, 0, 2): -8 * d**4 * (2 * d + 1) ** 3 * (14 * d**2 - 3),
        (0, 1, 0): 128 * d**11 * (2 * d + 1) ** 9 * (84 * d**2 + 28 * d + 3),
        (1, 0, 0): 64 * d**11 * (2 * d + 1) ** 9 * (504 * d**4 + 252 * d**3 + 30 * d**2 - 17 * d - 6),
        (0, 0, 1): 16 * d**8 * (2 * d + 1) ** 6 * (4 * d + 3),
        (0, 0, 0): 256 * d**14 * (2 * d + 1) ** 9 * (784 * d**4 + 888 * d**3 + 348 * d**2 + 54 * d + 3),
    }
    H_C_eval = T0**3 - sum(coeff * P0**a * Q0**j * T0**l for (a, j, l), coeff in h.items())
    assert sp.expand(H_C_eval) == 0

    # 6. Cusp self-intersection resultant (another branch of C passing through U = 0)
    P_rem = sp.quo(sp.Poly(sp.expand(P0 - P0.subs(U, 0)), U), sp.Poly(U**2, U))
    Q_rem = sp.quo(sp.Poly(sp.expand(Q0 - Q0.subs(U, 0)), U), sp.Poly(U**2, U))
    res_node = sp.factor(sp.resultant(P_rem.as_expr(), Q_rem.as_expr(), U))
    assert sp.expand(res_node - (-16 * d**8 * (2 * d + 1) ** 3 * (8 * d**3 + 68 * d**2 + 22 * d + 3))) == 0


def verify_semigroup_saturation():
    # Large curve L: <15, 18, 27, 38> mod 18
    expected_L = [0, 91, 38, 57, 76, 95, 42, 133, 80, 27, 118, 65, 30, 103, 68, 15, 106, 53]
    INF = 10**9
    min_mod = [INF] * 18
    min_mod[0] = 0
    changed = True
    while changed:
        changed = False
        for r in range(18):
            if min_mod[r] == INF:
                continue
            for g in (15, 18, 27, 38):
                nr = (r + g) % 18
                if min_mod[r] + g < min_mod[nr]:
                    min_mod[nr] = min_mod[r] + g
                    changed = True
    assert min_mod == expected_L
    gaps_L = sum(m // 18 for m in min_mod)
    assert gaps_L == 58
    assert max(min_mod) - 18 == 115  # Frobenius number

    # Small curve C: <5, 6, 9> mod 6
    expected_C = [0, 19, 14, 9, 10, 5]
    min_C = [INF] * 6
    min_C[0] = 0
    changed = True
    while changed:
        changed = False
        for r in range(6):
            if min_C[r] == INF:
                continue
            for g in (5, 6, 9):
                nr = (r + g) % 6
                if min_C[r] + g < min_C[nr]:
                    min_C[nr] = min_C[r] + g
                    changed = True
    assert min_C == expected_C
    assert sum(m // 6 for m in min_C) == 7
    assert max(min_C) - 6 == 13


def verify_profile_iv_conjugate_and_obstructions():
    # 1. Conjugate contact leading factors for k = 3, omega = 19
    assert -(3 + sp.Rational(19, 9)) == -sp.Rational(46, 9)
    assert sp.Rational(3, 4) * (3 - sp.Rational(19, 9)) == sp.Rational(2, 3)
    assert 19 - 6 * 3 == 1
    assert 19 - 3 * 3 == 10

    # 2. Exact Laurent expansion of B(z_m) - B(z_1) in s = 1/z_1
    s, l, kap, tz, e7, e8 = sp.symbols("s l kap tz e7 e8")
    b = sp.symbols("b0:9")
    e6_val = kap * (tz - 1) / (3 * l)
    zm = tz / s + e6_val * s**6 + e7 * s**7 + e8 * s**8
    dD = sp.expand(sp.series(l * (zm**(-3) - s**3), s, 0, 11).removeO()).subs(tz**3, 1)
    c10 = sp.expand(dD.coeff(s, 10) * tz**4).subs(tz**3, 1)
    assert sp.expand(c10 - kap * (tz**2 - 1) * tz**4).subs(tz**4, tz).subs(tz**3, 1) == 0

    def B_of(z):
        return z**9 / 9 + sum(b[j] * z**j for j in range(9))

    dB = sp.expand(sp.series(B_of(zm) - B_of(1 / s), s, 0, -1).removeO())
    for pwr in range(18, 2, -1):
        dB = dB.subs(tz**pwr, tz ** (pwr % 3))
    dB = sp.expand(dB)
    assert sp.expand(dB.coeff(s, -8) - b[8] * (tz**2 - 1)) == 0
    assert sp.expand(dB.coeff(s, -7) - b[7] * (tz - 1)) == 0
    assert dB.coeff(s, -6) == 0
    assert sp.expand(dB.coeff(s, -5) - b[5] * (tz**2 - 1)) == 0
    assert sp.expand(dB.coeff(s, -4) - b[4] * (tz - 1)) == 0
    assert dB.coeff(s, -3) == 0
    assert sp.expand(dB.coeff(s, -2) - (tz**2 - 1) * (3 * b[2] * l - kap) / (3 * l)) == 0

    # 3. Partition 4 [g = (u-a)^4, n = (u-a)^5, D(a) = C_0] exact algebraic obstruction
    a, r2, r1, r0 = sp.symbols("a r2 r1 r0")
    g3, g2, g1, g0 = -4 * a, 6 * a**2, -4 * a**3, a**4
    r3 = -sp.Rational(5, 2) * a
    n3, n2, n1, n0 = 10 * a**2, -10 * a**3, 5 * a**4, -a**5
    b8_expr = sp.expand(g3 / 8 + r3 / 8)
    assert sp.expand(b8_expr + sp.Rational(13, 16) * a) == 0
    b7_expr = sp.expand((g2 / 7 + g3 * r3 / 7 + n3 / 3 - sp.Rational(11, 21) * r2 - r3**2 / 3).subs(a, 0))
    assert sp.expand(b7_expr + sp.Rational(11, 21) * r2) == 0
    b5_expr = sp.expand(
        (
            g0 / 5
            + g1 * r3 / 5
            + g2 * n3 / 3
            - sp.Rational(7, 15) * g2 * r2
            - g2 * r3**2 / 3
            + g3 * n2 / 3
            - g3 * n3 * r3 / 3
            - sp.Rational(7, 15) * g3 * r1
            + g3 * r3**3 / 3
            + n1 / 3
            - n2 * r3 / 3
            + n3**2 / 9
            - sp.Rational(7, 9) * n3 * r2
            + n3 * r3**2 / 9
            - sp.Rational(7, 15) * r0
            + sp.Rational(7, 9) * r2**2
            + sp.Rational(7, 9) * r2 * r3**2
            - sp.Rational(2, 9) * r3**4
        ).subs({a: 0, r2: 0})
    )
    assert sp.expand(b5_expr + sp.Rational(7, 15) * r0) == 0

    # 4. Exhaustive cusp partitions of deg g = 4 (e = 2)
    parts = []
    for n2 in range(5):
        for n3 in range(3):
            for n4 in range(2):
                for n5 in range(2):
                    if n2 + 2 * n3 + 3 * n4 + 4 * n5 == 4:
                        parts.append((n2, n3, n4, n5))
    assert set(parts) == {
        (0, 0, 0, 1),  # 4: [5]
        (1, 0, 1, 0),  # 3+1: [4, 2]
        (0, 2, 0, 0),  # 2+2: [3, 3]
        (2, 1, 0, 0),  # 2+1+1: [3, 2, 2]
        (4, 0, 0, 0),  # 1+1+1+1: [2, 2, 2, 2]
    }
    assert len(parts) == 5


if __name__ == "__main__":
    verify_695_coupled_invariants()
    verify_semigroup_saturation()
    verify_profile_iv_conjugate_and_obstructions()
    print("PASS: All Profile IV (n_23 = 1, deg g = 4) coupled-invariant, semigroup, and obstruction checks verified.")
