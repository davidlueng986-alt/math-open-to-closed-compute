#!/usr/bin/env sage
"""
Fast modular (F_p) Groebner diagnostic for JC2 Degree-135 Strict Profile IV,
final remaining branch: n_{23} = 1, deg g = 4 (deg r = 4, deg N = 5).
"""
import time, subprocess, pathlib
from sage.all import GF, PolynomialRing, PowerSeriesRing

def run_diag(p_mod):
    t0 = time.monotonic()
    print(f"=== DIAGNOSTIC OVER GF({p_mod}) ===", flush=True)
    F = GF(p_mod)
    # 12 variables: r3, r2, r1, r0, n3, n2, n1, n0, g1, g0, A4, p0, plus z_eps
    vnames = ['r3', 'r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'n0', 'g1', 'g0', 'A4', 'p0', 'z_eps']
    R = PolynomialRing(F, names=vnames, order='degrevlex')
    r3, r2, r1, r0, n3, n2, n1, n0, g1, g0, A4, p0, z_eps = R.gens()

    # Normalization: g3 = 0 (translation u -> u + c), n5 = 1 (scaling u -> rho * u)
    # From [X^5]B = 0 and [X^4]B = 0:
    n4 = F(13) / F(8) * r3
    g2 = -F(7) / F(3) * n3 + F(11) / F(3) * r2 + F(119) / F(96) * r3**2
    g3 = R.zero()

    gt_c = [g0, g1, g2, g3, R.one()]
    r_c = [r0, r1, r2, r3, R.one()]

    # Ht = r^2 + N, where N = u^5 + n4 u^4 + n3 u^3 + n2 u^2 + n1 u + n0
    N_c = [n0, n1, n2, n3, n4, R.one(), R.zero(), R.zero(), R.zero()]
    Ht_c = [R.zero()] * 9
    for i in range(5):
        for j in range(5):
            Ht_c[i + j] += r_c[i] * r_c[j]
    for i in range(6):
        Ht_c[i] += N_c[i]
    rp_c = [F(k) * r_c[k] for k in range(1, 5)]
    Htp_c = [F(k) * Ht_c[k] for k in range(1, 9)]

    def mul_at(cs1, cs2, d):
        s = R.zero()
        for i in range(max(0, d - len(cs2) + 1), min(len(cs1), d + 1)):
            c1, c2 = cs1[i], cs2[d - i]
            if c1 != 0 and c2 != 0:
                s += c1 * c2
        return s

    A = [None] * 14
    A[13] = R.one()
    C = [None] * 23
    C[22] = R.one()
    p_c = [None] * 19
    p_c[18] = R.one()
    A2_c = [None] * 27
    A2_c[26] = R.one()

    def eval_eq3(d):
        t1 = R.zero()
        for i in range(9):
            if 0 <= d - i <= 21:
                t1 += F(2) * Ht_c[i] * F(d - i + 1) * C[d - i + 1]
        t2 = R.zero()
        for i in range(8):
            if 0 <= d - i <= 22:
                t2 += Htp_c[i] * C[d - i]
        t3 = R.zero()
        for i in range(max(0, d - 16), min(14, d + 1)):
            j = d - i
            wj = R.zero()
            for rb in range(5):
                if 0 <= j - rb <= 12:
                    wj += F(j - rb + 1) * A[j - rb + 1] * r_c[rb]
            for rb in range(4):
                if 0 <= j - rb <= 13:
                    wj -= A[j - rb] * rp_c[rb]
            t3 += F(4) * A[i] * wj
        return t1 - t2 - t3

    def eval_eq2(d):
        c2 = R.zero()
        for i in range(max(0, d - 22), min(23, d + 1)):
            c2 += C[i] * C[d - i]
        pa2 = R.zero()
        for i in range(max(0, d - 26), min(19, d + 1)):
            pa2 += p_c[i] * A2_c[d - i]
        return c2 - pa2

    # m = 1..8
    for m in range(1, 9):
        # Solve linearly for A[13-m], C[22-m]
        # Temporarily set A[13-m] = 0, C[22-m] = 0 to get constant parts
        A[13 - m] = R.zero()
        C[22 - m] = R.zero()
        p_c[18 - m] = F(18) / F(18 - m) * mul_at(gt_c, A, 17 - m)
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        b1 = eval_eq2(44 - m)
        b2 = eval_eq3(29 - m)
        a11 = -(F(18) / F(18 - m) + F(2))
        a12 = F(2)
        a21 = -F(4) * F(18 - m)
        a22 = F(36 - 2 * m)
        det = F(4) * F(9 - m)
        solA = (-b1 * a22 + a12 * b2) / det
        solC = (-a11 * b2 + b1 * a21) / det
        A[13 - m] = solA
        C[22 - m] = solC
        p_c[18 - m] = F(18) / F(18 - m) * mul_at(gt_c, A, 17 - m)
        A2_c[26 - m] = mul_at(A, A, 26 - m)

    # m = 9 singular step
    A[4] = A4
    C[13] = R.zero()
    p_c[9] = F(2) * mul_at(gt_c, A, 8)
    A2_c[17] = mul_at(A, A, 17)
    b1_9 = eval_eq2(35)
    b2_9 = eval_eq3(20)
    # a12 = 2, a22 = 18 => elim9 = 18*b1_9 - 2*b2_9 = 0, and C[13] = -b1_9 / 2
    elim9 = F(9) * b1_9 - b2_9
    C[13] = -b1_9 / F(2)

    # Cubic phase equations [X^2]B = 0 and [X^1]B = 0 (depend only on p[17..10] and gt*r!)
    # Compute power series P_gr(w) * P_p(w)^{-k/18} up to w^8
    PS = PowerSeriesRing(R, 'w', default_prec=10)
    w = PS.gen()
    gr_c = [mul_at(gt_c, r_c, d) for d in range(9)]
    P_gr = sum(gr_c[8 - j] * w**j for j in range(9))
    P_p = PS(1) + sum(p_c[18 - j] * w**j for j in range(1, 9))

    def pow_series(P, alpha, deg_max):
        # P = 1 + Q, Q = O(w)
        Q = P - PS(1)
        res = PS(1)
        qpow = PS(1)
        binom = F(1)
        for j in range(1, deg_max + 1):
            binom = binom * (alpha - F(j - 1)) / F(j)
            qpow = (qpow * Q).truncate(deg_max + 1)
            res = res + binom * qpow
        return res

    # Verify [X^5]B = 0 and [X^4]B = 0
    s5 = (P_gr * pow_series(P_p, -F(5)/F(18), 4)).truncate(5)
    assert s5[4] == 0, f"[X^5]B != 0: {s5[4]}"
    s4 = (P_gr * pow_series(P_p, -F(4)/F(18), 5)).truncate(6)
    assert s4[5] == 0, f"[X^4]B != 0: {s4[5]}"
    s2 = (P_gr * pow_series(P_p, -F(2)/F(18), 7)).truncate(8)
    eq_X2 = s2[7]
    s1 = (P_gr * pow_series(P_p, -F(1)/F(18), 8)).truncate(9)
    eq_X1 = s1[8]

    # m = 10..13
    for m in range(10, 14):
        A[13 - m] = R.zero()
        C[22 - m] = R.zero()
        p_c[18 - m] = F(18) / F(18 - m) * mul_at(gt_c, A, 17 - m)
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        b1 = eval_eq2(44 - m)
        b2 = eval_eq3(29 - m)
        a11 = -(F(18) / F(18 - m) + F(2))
        a12 = F(2)
        a21 = -F(4) * F(18 - m)
        a22 = F(36 - 2 * m)
        det = F(4) * F(9 - m)
        solA = (-b1 * a22 + a12 * b2) / det
        solC = (-a11 * b2 + b1 * a21) / det
        A[13 - m] = solA
        C[22 - m] = solC
        p_c[18 - m] = F(18) / F(18 - m) * mul_at(gt_c, A, 17 - m)
        A2_c[26 - m] = mul_at(A, A, 26 - m)

    # m = 14..17 (A is complete; p[4..1] come from gt*A; C[8..5] come from eval_eq2)
    eqs_m14_17 = []
    for m in range(14, 18):
        p_c[18 - m] = F(18) / F(18 - m) * mul_at(gt_c, A, 17 - m)
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        C[22 - m] = R.zero()
        b1 = eval_eq2(44 - m)
        C[22 - m] = -b1 / F(2)
        eqs_m14_17.append(eval_eq3(29 - m))

    # m = 18: p[0] = p0
    p_c[0] = p0
    A2_c[8] = mul_at(A, A, 8)
    C[4] = R.zero()
    C[4] = -eval_eq2(26) / F(2)

    # m = 19..22: C[3..0]
    for m in range(19, 23):
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        C[22 - m] = R.zero()
        C[22 - m] = -eval_eq2(44 - m) / F(2)

    # Remaining A2_c[3..0]
    for d in range(3, -1, -1):
        A2_c[d] = mul_at(A, A, d)

    # Collect all equations!
    eqs_wron = [eval_eq3(d) for d in range(11, -1, -1)]
    eqs_e2_hi = [eval_eq2(d) for d in range(21, 8, -1)]
    eps_expr = eval_eq2(8)
    eqs_e2_lo = [eval_eq2(d) - eps_expr * Ht_c[d] for d in range(7, -1, -1)]

    all_eqs = [elim9, eq_X2, eq_X1] + eqs_m14_17 + eqs_wron + eqs_e2_hi + eqs_e2_lo
    all_eqs = [e for e in all_eqs if e != 0]
    print(f"Built {len(all_eqs)} nonzero equations in {time.monotonic() - t0:.2f}s.", flush=True)
    for idx, e in enumerate(all_eqs[:15]):
        print(f"  eq[{idx}]: deg={e.total_degree()}, terms={len(e.monomials())}", flush=True)

    # Run Singular on (all_eqs + [z_eps * eps_expr - 1])
    out = pathlib.Path(f"/tmp/diag_{p_mod}")
    out.mkdir(parents=True, exist_ok=True)
    eqs_with_sat = all_eqs + [z_eps * eps_expr - R.one()]

    def to_sing(f):
        return str(f).replace('**', '^')

    sing_code = [
        f"ring r = {p_mod},({','.join(vnames)}),dp;",
        "short=0;",
        "ideal I = " + ",\n".join(to_sing(e) for e in eqs_with_sat) + ";",
        "option(redSB);",
        "ideal G = slimgb(I);",
        'print("SLIMGB_DONE");',
        'print("SIZE:"); print(size(G));',
        'print("DIM:"); print(dim(G));',
        'if (reduce(1, G) == 0) { print("UNIT_IDEAL"); } else { print("NONUNIT_IDEAL"); print("VDIM:"); print(vdim(G)); print(G); }',
        "quit;"
    ]
    (out / "run.sing").write_text("\n".join(sing_code) + "\n")
    t1 = time.monotonic()
    res = subprocess.run(["Singular", "-q", "run.sing"], cwd=str(out), text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    print(f"Singular finished in {time.monotonic() - t1:.2f}s (rc={res.returncode}):", flush=True)
    print(res.stdout[-8000:], flush=True)

if __name__ == '__main__':
    run_diag(32003)
    run_diag(32009)
