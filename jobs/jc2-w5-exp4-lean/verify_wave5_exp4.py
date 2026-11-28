#!/usr/bin/env python3
"""
Exact SymPy verification suite for JACOBIAN-C2 Wave 5 Explorer 4:
Doubled All-d=1(mod 3) & Strict-Slope All-d=2(mod 3) 3-Adic Obstructions
for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83)).
"""
import sympy as sp


def verify_rescaled_ode_and_vanishing():
    print("[1] Verifying exact rescaled general-delta ODE and leading-variable vanishing...")
    W, X, s, t3, e5, hy2, dt, delta, m0 = sp.symbols("W X s t3 e5 hy2 dt delta m0", positive=True)
    d = sp.Symbol("d", integer=True, positive=True)
    A_fn = sp.Function("A")(W)
    Ys_fn = sp.Function("Ys")(W)

    V_sub = W / s
    a1_sub = A_fn / s**d
    Y_sub = t3 * Ys_fn / s**(2 * d)
    Yp_sub = t3 * sp.diff(Ys_fn, W) / s**(2 * d - 1)

    ode_orig_scaled = sp.expand(
        (
            2 * V_sub * Y_sub * Yp_sub
            - t3**2 * Y_sub**2
            + 2 * t3**2 * Y_sub * a1_sub**2
            + 2 * t3**2 * delta * Y_sub * a1_sub
            + 4 * V_sub * Y_sub
            - t3**2 * a1_sub**4
            - 2 * t3**2 * delta * a1_sub**3
            - 4 * t3**2 * V_sub * a1_sub**2
            + 8 * t3**2 * m0 * delta * V_sub**2 * a1_sub
            - 16 * t3**2 * m0 * V_sub**3
        )
        * s**(4 * d)
        / t3**2
    )

    ode_gen = sp.expand(
        2 * W * Ys_fn * sp.diff(Ys_fn, W)
        - A_fn**4
        + 2 * t3 * Ys_fn * A_fn**2
        - t3**2 * Ys_fn**2
        + 4 * e5 * W * Ys_fn
        - 4 * e5 * t3 * W * A_fn**2
        - 4 * e5 * hy2 * W**3
        - 2 * dt * A_fn**3
        + 2 * dt * t3 * Ys_fn * A_fn
        + (2 * dt * hy2 / t3) * W**2 * A_fn
    )

    subs_def = {
        dt: delta * s**d,
        e5: s**(2 * d - 1) / t3,
        hy2: 12 * m0 * s**(2 * d - 2) / t3,
    }
    assert sp.simplify((ode_orig_scaled - ode_gen.subs(subs_def)).subs(t3, sp.sqrt(3))) == 0

    u0, u1, u2, a0, a1, a2 = sp.symbols("u0 u1 u2 a0 a1 a2")
    du0, du1, du2, da0, da1, da2 = sp.symbols("du0 du1 du2 da0 da1 da2")
    U = u0 + W * u1 + W**2 * u2
    A = a0 + W * a1 + W**2 * a2
    WU_p = 3 * du0 + W * (u1 + 3 * du1) + W**2 * (2 * u2 + 3 * du2)
    WA_p = 3 * da0 + W * (a1 + 3 * da1) + W**2 * (2 * da2 + 3 * da2)

    Ys1 = U - t3 * A**2
    WYs1_p = WU_p - 2 * t3 * A * WA_p
    ode1 = (
        2 * Ys1 * WYs1_p - A**4 + 2 * t3 * Ys1 * A**2 - t3**2 * Ys1**2
        + 4 * e5 * W * Ys1 - 4 * e5 * t3 * W * A**2 - 4 * e5 * hy2 * W**3
        - 2 * dt * A**3 + 2 * dt * t3 * Ys1 * A + (2 * dt * hy2 / t3) * W**2 * A
    )
    pW1 = sp.Poly(sp.expand(ode1 * t3), W)
    comp0_d1 = sum(coeff * X**(deg // 3) for (deg,), coeff in pW1.terms() if deg % 3 == 0)
    assert sp.simplify(comp0_d1.subs({a0: 0, a2: 0, u0: 0, u1: 0, dt: 0, e5: 0, da0: 0, da2: 0, du0: 0, du1: 0})) == 0

    p1_t3 = sp.Poly(sp.expand(comp0_d1), t3)
    assert sp.simplify(p1_t3.nth(0) - 2 * X * a1 * dt * hy2) == 0
    non3_t0 = sum(term for term in sp.Add.make_args(sp.expand(p1_t3.nth(1))) if int(term.as_coeff_Mul()[0]) % 3 != 0)
    expected_t0 = -4 * X * a1**3 * (a0 + dt / 2) + 4 * X * e5 * (u2 - hy2) - 4 * X**2 * a2**3 * (a0 + dt / 2) - a0**3 * (a0 + 2 * dt)
    assert sp.simplify(non3_t0 - expected_t0) == 0

    Ys2 = U + t3 * A**2
    WYs2_p = WU_p + 2 * t3 * A * WA_p
    ode2 = (
        2 * Ys2 * WYs2_p - A**4 + 2 * t3 * Ys2 * A**2 - t3**2 * Ys2**2
        + 4 * e5 * W * Ys2 - 4 * e5 * t3 * W * A**2 - 4 * e5 * hy2 * W**3
        - 2 * dt * A**3 + 2 * dt * t3 * Ys2 * A + (2 * dt * hy2 / t3) * W**2 * A
    )
    pW2 = sp.Poly(sp.expand(ode2 * t3), W)
    comp0_d2 = sum(coeff * X**(deg // 3) for (deg,), coeff in pW2.terms() if deg % 3 == 0)
    comp1_d2 = sum(coeff * X**(deg // 3) for (deg,), coeff in pW2.terms() if deg % 3 == 1)
    assert sp.simplify(comp0_d2.subs({a0: 0, a1: 0, u0: 0, u2: 0, dt: 0, e5: 0, da0: 0, da1: 0, du0: 0, du2: 0})) == 0
    assert sp.simplify(comp1_d2.subs({a0: 0, a1: 0, u0: 0, u2: 0, dt: 0, e5: 0, da0: 0, da1: 0, du0: 0, du2: 0})) == 0
    print("  [PASS] Rescaled ODE & exact leading-variable vanishing verified for d=1,2 (mod 3).")


def verify_mod3_cancellations_and_linearized_audit():
    print("[2] Verifying mod-3 perturbation cancellations and v3=1/2 linearized shift audit...")
    W, X, c = sp.symbols("W X c")
    a0, a1, a2 = sp.symbols("a0 a1 a2")
    da0, da1, da2 = sp.symbols("da0 da1 da2")

    A = a0 + W * a1 + W**2 * a2
    WAp = 3 * da0 + W * (a1 + 3 * da1) + W**2 * (2 * a2 + 3 * da2)
    expr = sp.Poly(sp.expand(A**3 * (4 * WAp - A)), W)
    c0 = sum(coeff * X**(deg // 3) for (deg,), coeff in expr.terms() if deg % 3 == 0)
    p_c0 = sp.Poly(sp.expand(c0 + (a0**3 + X * a1**3 + X**2 * a2**3) * a0), X, a0, a1, a2, da0, da1, da2, modulus=3)
    assert p_c0.is_zero

    quad_sum = sp.expand(-10 * X**2 * a2**2 * (c * a1**2) - 8 * X * a1 * a2 * (c * X * a1 * a2))
    assert quad_sum == -18 * c * X**2 * a1**2 * a2**2
    assert (-18) % 3 == 0

    H = sp.Function("H")(W)
    for b_val in [4, 7, 10]:
        A0 = W**b_val * H**3
        Y0 = c * W**(2 * b_val) * H**6
        Y1 = -A0**2
        lin = sp.expand(2 * W * sp.diff(Y0 * Y1, W) + 2 * Y0 * A0**2)
        lin_sub = sp.expand(lin.subs(sp.diff(H, W), 0))
        coeff_int = int(sp.simplify(lin_sub / (c * W**(4 * b_val) * H**12)))
        assert coeff_int % 3 == 0
    print("  [PASS] Mod-3 perturbation cancellations and v3=1/2 linearized shift audit verified.")


def verify_d3_mod9_exclusion():
    print("[3] Verifying d = 3 (delta = 0) 3-integral mod-9 Groebner basis [1] over GF(3)...")
    V, X, m0, F, dF, g1, g2, a0, a1, a2 = sp.symbols("V X m0 F dF g1 g2 a0 a1 a2")
    Y0 = V + F
    Gp = g1 + 2 * V * g2
    A = a0 + V * a1 + V**2 * a2
    LHS = 2 * V * Y0 * (1 + V**2 * dF + Gp)
    RHS = (Y0 - A**2)**2 + 4 * V * A**2 + 16 * m0 * V**3
    diff = sp.Poly(sp.expand(LHS - RHS), V)
    comp = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    for (deg,), coeff in diff.terms():
        comp[deg % 3] += coeff * X**(deg // 3)

    c2, y3, y6, g1_0, g1_1, g2_1 = sp.symbols("c2 y3 y6 g1_0 g1_1 g2_1")
    subs3 = {a0: X, a1: 0, a2: c2, F: y3 * X + y6 * X**2, dF: y3 + 2 * y6 * X, g1: g1_0 + g1_1 * X, g2: m0 + g2_1 * X}
    eqs3 = []
    for j in [0, 1, 2]:
        expr = sp.Poly(sp.expand(comp[j].subs(subs3)), X)
        for k in range(expr.degree() + 1):
            ck = expr.nth(k)
            if ck != 0:
                eqs3.append(ck)
    gb3 = sp.groebner(eqs3, c2, y3, y6, m0, g1_0, g1_1, g2_1, order="grevlex", modulus=3)
    assert list(gb3) == [1]
    print("  [PASS] d = 3 (delta = 0) 3-integral mod-9 GB = [1] over GF(3).")


if __name__ == "__main__":
    verify_rescaled_ode_and_vanishing()
    verify_mod3_cancellations_and_linearized_audit()
    verify_d3_mod9_exclusion()
    print("\nALL WAVE 5 EXPLORER 4 SYMPY VERIFICATIONS PASSED 100%.")
