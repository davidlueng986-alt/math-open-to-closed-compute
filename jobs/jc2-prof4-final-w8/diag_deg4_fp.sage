#!/usr/bin/env sage
"""
Fast diagnostic for JC2 Profile IV deg g = 4 over GF(32003):
1. Check available fast Groebner engines (msolve, giac, Singular slimgb/groebner).
2. Build compact system with n4, g2, g0, n0 eliminated (polynomial!) and m=1..17 evaluated.
3. Test r3 = 0 (n5 = 1) and generic slice r3 = 1 (n5 = 1) using slimgb with wp weights.
"""
import time, subprocess, pathlib, shutil
from sage.all import GF, PolynomialRing, PowerSeriesRing

print("Available tools:", {t: shutil.which(t) for t in ['Singular', 'msolve', 'giac', 'M2', 'magma', 'f4']}, flush=True)

def to_sing(f):
    return str(f).replace('**', '^')

def build_and_solve(p_mod, r3_val, label, timeout_s=180):
    t0 = time.monotonic()
    F = GF(p_mod)
    # Variables: r2, r1, r0, n3, n2, n1, g1, A4, p0, z_eps (only 10 vars!)
    # Wait: let's also test keeping C[8..0] un-substituted vs substituted!
    # First, substitute up to m=17 (which only uses A[13..0] and C[22..5], NO p0!)
    vnames = ['r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'g1', 'A4', 'p0', 'eps', 'z_eps']
    weights = [2, 3, 4, 2, 3, 4, 3, 9, 18, 28, 1]
    R = PolynomialRing(F, names=vnames, order='degrevlex')
    r2, r1, r0, n3, n2, n1, g1, A4, p0, eps, z_eps = R.gens()
    r3 = R(r3_val)

    n4 = F(13)/F(8) * r3
    g2 = -F(7)/F(3)*n3 + F(11)/F(3)*r2 + F(119)/F(96)*r3**2
    # First solve g0 and n0 dynamically using auxiliary ring
    Raux = PolynomialRing(R, names=['g0', 'n0'])
    g0_v, n0_v = Raux.gens()

    gt_c = [g0_v, Raux(g1), Raux(g2), Raux.zero(), Raux.one()]
    r_c = [Raux(r0), Raux(r1), Raux(r2), Raux(r3), Raux.one()]
    N_c = [n0_v, Raux(n1), Raux(n2), Raux(n3), Raux(n4), Raux.one(), Raux.zero(), Raux.zero(), Raux.zero()]
    Ht_c = [Raux.zero()] * 9
    for i in range(5):
        for j in range(5):
            Ht_c[i + j] += r_c[i] * r_c[j]
    for i in range(6):
        Ht_c[i] += N_c[i]
    rp_c = [F(k) * r_c[k] for k in range(1, 5)]
    Htp_c = [F(k) * Ht_c[k] for k in range(1, 9)]

    def mul_at(cs1, cs2, d, zero):
        s = zero
        for i in range(max(0, d - len(cs2) + 1), min(len(cs1), d + 1)):
            c1, c2 = cs1[i], cs2[d - i]
            if c1 != 0 and c2 != 0:
                s += c1 * c2
        return s

    A = [None] * 14; A[13] = Raux.one()
    C = [None] * 23; C[22] = Raux.one()
    p_c = [None] * 19; p_c[18] = Raux.one()
    A2_c = [None] * 27; A2_c[26] = Raux.one()

    def eval_eq3(d, Htc, Htpc, rc, rpc, Ac, Cc, zero):
        t1 = zero
        for i in range(9):
            if 0 <= d - i <= 21:
                t1 += F(2) * Htc[i] * F(d - i + 1) * Cc[d - i + 1]
        t2 = zero
        for i in range(8):
            if 0 <= d - i <= 22:
                t2 += Htpc[i] * Cc[d - i]
        t3 = zero
        for i in range(max(0, d - 16), min(14, d + 1)):
            j = d - i
            wj = zero
            for rb in range(5):
                if 0 <= j - rb <= 12:
                    wj += F(j - rb + 1) * Ac[j - rb + 1] * rc[rb]
            for rb in range(4):
                if 0 <= j - rb <= 13:
                    wj -= Ac[j - rb] * rpc[rb]
            t3 += F(4) * Ac[i] * wj
        return t1 - t2 - t3

    def eval_eq2(d, pc, A2c, Cc, zero):
        c2 = zero
        for i in range(max(0, d - 22), min(23, d + 1)):
            c2 += Cc[i] * Cc[d - i]
        pa2 = zero
        for i in range(max(0, d - 26), min(19, d + 1)):
            pa2 += pc[i] * A2c[d - i]
        return c2 - pa2

    for m in range(1, 9):
        A[13 - m] = Raux.zero(); C[22 - m] = Raux.zero()
        p_c[18 - m] = F(18)/F(18 - m) * mul_at(gt_c, A, 17 - m, Raux.zero())
        A2_c[26 - m] = mul_at(A, A, 26 - m, Raux.zero())
        b1 = eval_eq2(44 - m, p_c, A2_c, C, Raux.zero())
        b2 = eval_eq3(29 - m, Ht_c, Htp_c, r_c, rp_c, A, C, Raux.zero())
        a11 = -(F(18)/F(18 - m) + F(2)); a12 = F(2)
        a21 = -F(4)*F(18 - m); a22 = F(36 - 2*m); det = F(4)*F(9 - m)
        A[13 - m] = (-b1 * a22 + a12 * b2) / det
        C[22 - m] = (-a11 * b2 + b1 * a21) / det
        p_c[18 - m] = F(18)/F(18 - m) * mul_at(gt_c, A, 17 - m, Raux.zero())
        A2_c[26 - m] = mul_at(A, A, 26 - m, Raux.zero())

    # Solve g0 from [X^2]B = 0 and n0 from [X^1]B = 0
    PS = PowerSeriesRing(Raux, 'w', default_prec=10)
    w = PS.gen()
    gr_c = [mul_at(gt_c, r_c, d, Raux.zero()) for d in range(9)]
    P_gr = sum(gr_c[8 - j] * w**j for j in range(9))
    P_p = PS(1) + sum(p_c[18 - j] * w**j for j in range(1, 9))
    def pow_series(P, alpha, deg_max):
        Q = P - PS(1); res = PS(1); qpow = PS(1); binom = F(1)
        for j in range(1, deg_max + 1):
            binom = binom * (alpha - F(j - 1)) / F(j)
            qpow = (qpow * Q).truncate(deg_max + 1)
            res = res + binom * qpow
        return res
    eq_X2 = (P_gr * pow_series(P_p, -F(2)/F(18), 7)).truncate(8)[7]
    # coeff of g0 is -129/110
    c_g0 = eq_X2.coefficient({g0_v: 1, n0_v: 0})
    assert c_g0 == -F(129)/F(110)
    g0_sol = -(eq_X2.subs(g0=0, n0=0)) / c_g0
    g0_sol = R(g0_sol)

    eq_X1 = (P_gr * pow_series(P_p, -F(1)/F(18), 8)).truncate(9)[8]
    eq_X1_sub = eq_X1.subs(g0=g0_sol)
    c_n0 = eq_X1_sub.coefficient({g0_v: 0, n0_v: 1})
    assert c_n0 == -F(11)/F(5)
    n0_sol = R(-(eq_X1_sub.subs(n0=0)) / c_n0)

    # Now work purely in R (11 variables, g0 and n0 substituted!)
    def to_R(expr):
        return R(expr.subs(g0=g0_sol, n0=n0_sol))

    gt_c = [g0_sol, g1, g2, R.zero(), R.one()]
    r_c = [r0, r1, r2, r3, R.one()]
    Ht_c = [to_R(c) for c in Ht_c]
    rp_c = [F(k) * r_c[k] for k in range(1, 5)]
    Htp_c = [F(k) * Ht_c[k] for k in range(1, 9)]
    A = [to_R(c) if c is not None else None for c in A]
    C = [to_R(c) if c is not None else None for c in C]
    p_c = [to_R(c) if c is not None else None for c in p_c]
    A2_c = [to_R(c) if c is not None else None for c in A2_c]

    # m = 9
    A[4] = A4; C[13] = R.zero()
    p_c[9] = F(2) * mul_at(gt_c, A, 8, R.zero())
    A2_c[17] = mul_at(A, A, 17, R.zero())
    b1_9 = eval_eq2(35, p_c, A2_c, C, R.zero())
    b2_9 = eval_eq3(20, Ht_c, Htp_c, r_c, rp_c, A, C, R.zero())
    elim9 = F(9) * b1_9 - b2_9
    C[13] = -b1_9 / F(2)

    # m = 10..13
    for m in range(10, 14):
        A[13 - m] = R.zero(); C[22 - m] = R.zero()
        p_c[18 - m] = F(18)/F(18 - m) * mul_at(gt_c, A, 17 - m, R.zero())
        A2_c[26 - m] = mul_at(A, A, 26 - m, R.zero())
        b1 = eval_eq2(44 - m, p_c, A2_c, C, R.zero())
        b2 = eval_eq3(29 - m, Ht_c, Htp_c, r_c, rp_c, A, C, R.zero())
        a11 = -(F(18)/F(18 - m) + F(2)); a12 = F(2)
        a21 = -F(4)*F(18 - m); a22 = F(36 - 2*m); det = F(4)*F(9 - m)
        A[13 - m] = (-b1 * a22 + a12 * b2) / det
        C[22 - m] = (-a11 * b2 + b1 * a21) / det
        p_c[18 - m] = F(18)/F(18 - m) * mul_at(gt_c, A, 17 - m, R.zero())
        A2_c[26 - m] = mul_at(A, A, 26 - m, R.zero())

    # m = 14..17
    eqs_m14_17 = []
    for m in range(14, 18):
        p_c[18 - m] = F(18)/F(18 - m) * mul_at(gt_c, A, 17 - m, R.zero())
        A2_c[26 - m] = mul_at(A, A, 26 - m, R.zero())
        C[22 - m] = R.zero()
        C[22 - m] = -eval_eq2(44 - m, p_c, A2_c, C, R.zero()) / F(2)
        eqs_m14_17.append(eval_eq3(29 - m, Ht_c, Htp_c, r_c, rp_c, A, C, R.zero()))

    # m = 18..22
    p_c[0] = p0
    A2_c[8] = mul_at(A, A, 8, R.zero())
    C[4] = R.zero(); C[4] = -eval_eq2(26, p_c, A2_c, C, R.zero()) / F(2)
    for m in range(19, 23):
        A2_c[26 - m] = mul_at(A, A, 26 - m, R.zero())
        C[22 - m] = R.zero(); C[22 - m] = -eval_eq2(44 - m, p_c, A2_c, C, R.zero()) / F(2)
    for d in range(3, -1, -1):
        A2_c[d] = mul_at(A, A, d, R.zero())

    # Collect equations in order of increasing complexity!
    eqs = [elim9] + eqs_m14_17
    # Add e3(11..8) and e2(21..18) first? Let's print term counts of all remaining eqs!
    wron_rem = [eval_eq3(d, Ht_c, Htp_c, r_c, rp_c, A, C, R.zero()) for d in range(11, -1, -1)]
    e2_hi = [eval_eq2(d, p_c, A2_c, C, R.zero()) for d in range(21, 8, -1)]
    eps_expr = eval_eq2(8, p_c, A2_c, C, R.zero())
    eqs_all = [elim9] + eqs_m14_17 + wron_rem[:6] + e2_hi[:6] + [eps - eps_expr, z_eps * eps - R.one()]
    print(f"[{label}] Built in {time.monotonic()-t0:.2f}s. Terms: elim9={len(elim9.monomials())}, m14..17={[len(e.monomials()) for e in eqs_m14_17]}, wron11..6={[len(e.monomials()) for e in wron_rem[:6]]}, e2_21..16={[len(e.monomials()) for e in e2_hi[:6]]}", flush=True)

    # Run Singular slimgb on [elim9] + eqs_m14_17 + wron_rem[:4] + e2_hi[:4] (NO eps saturation first, just 9 vars!)
    out = pathlib.Path(f"/tmp/fast_{label}")
    out.mkdir(parents=True, exist_ok=True)
    v9 = vnames[:9]
    w9 = weights[:9]
    eqs9 = [elim9] + eqs_m14_17 + wron_rem[:4] + e2_hi[:4]
    code = [
        f"ring r = {p_mod},({','.join(v9)}),wp({','.join(map(str, w9))});",
        "short=0;",
        "ideal I = " + ",\n".join(to_sing(e) for e in eqs9 if e != 0) + ";",
        "option(redSB);",
        "ideal G = slimgb(I);",
        f'print("DONE_{label}");',
        'print("SIZE:"); print(size(G));',
        'print("DIM:"); print(dim(G));',
        'if (reduce(1, G) == 0) { print("UNIT_IDEAL"); } else { print("NONUNIT_IDEAL"); print("VDIM:"); print(vdim(G)); if (vdim(G) >= 0 && vdim(G) <= 30) { print(G); } }',
        "quit;"
    ]
    (out / "run.sing").write_text("\n".join(code) + "\n")
    t1 = time.monotonic()
    try:
        res = subprocess.run(["Singular", "-q", "run.sing"], cwd=str(out), text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s)
        print(f"[{label} slimgb] finished in {time.monotonic()-t1:.2f}s (rc={res.returncode})", flush=True)
        print(res.stdout[-4000:], flush=True)
    except subprocess.TimeoutExpired:
        print(f"[{label} slimgb] TIMEOUT after {timeout_s}s", flush=True)

if __name__ == '__main__':
    build_and_solve(32003, 0, "r3_0", timeout_s=150)
    build_and_solve(32003, 1, "r3_1", timeout_s=150)
