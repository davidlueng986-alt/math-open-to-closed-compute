"""
Complete, self-contained verification of the unconditional exclusion of the
j_T = 5 uncanceled stationary-value system (Eq. (506) of LAST-EDGE-RESIDUES.md).
"""
import numpy as np
import sympy as sp
import mpmath as mp
from mpmath import iv

iv.dps = 20
mp.mp.dps = 40

w, rho_s, t, tau, u, z, v, y = sp.symbols('w rho t tau u z v y')

den = (rho_s + 1) * (rho_s**2 - 6*rho_s + 1)
num = (rho_s**2 - 3*rho_s + 1) * (5*rho_s**2 - 2*rho_s + 5)
sigma = num / (11 * den)
S = sp.Poly((w - 1)**2 * (w - rho_s)**2 * (w - sigma), w)
J = sum(S.nth(j) * w**j / (1 + 2*j) for j in range(6))
J1 = sp.factor(J.subs(w, 1))
B = sp.cancel((J1 - J) / ((w - 1) * (w - rho_s)))
Bp = sp.diff(B, w)
B_num, _ = sp.fraction(B)

D2 = 7*t**2 - 19*t - 14
D4 = 432*t**4 - 8208*t**3 + 47007*t**2 - 26524*t - 339652
N2 = 12*(1647*t**6 - 35208*t**5 + 248079*t**4 - 422354*t**3 - 1663020*t**2 + 3459944*t + 4463808)
N3 = 36*(t - 7)*(270*t**5 - 3834*t**4 + 12817*t**3 + 27682*t**2 - 95988*t - 122184)
Q8 = 351*t**8 - 18009*t**7 + 341397*t**6 - 2315479*t**5 + 1296708*t**4 + 29433576*t**3 - 15848752*t**2 - 116241264*t - 60705984

tau0_t = 3*(t - 3)*(5*t - 2) / (2*D2)
e1_t = (31*t**2 - 79*t - 86) / D2
e2_t = N2 / (D2 * D4)
e3_t = N3 / (D2 * D4)

E_num, _ = sp.fraction(sp.cancel(2*tau*w*Bp + (w - 1)*(w - rho_s)*(w - sigma)))
res = sp.Poly(sp.resultant(B_num, E_num, w), tau)
lc = res.LC()
for k, expected in [(2, -e1_t), (1, e2_t), (0, -e3_t)]:
    assert sp.cancel(res.nth(k)/lc - expected.subs(t, rho_s + 1/rho_s)) == 0
print("[PROVED] Lemma 1a: Residue cubic tau^3 - e1(t)*tau^2 + e2(t)*tau - e3(t) = 0 verified.", flush=True)

t1, t2, s_sym, p_sym = sp.symbols('t1 t2 s p')
def sym_eq(f):
    n, d = sp.fraction(sp.cancel(f))
    diff = sp.expand(n.subs(t, t1)*d.subs(t, t2) - n.subs(t, t2)*d.subs(t, t1))
    q, r = sp.div(diff, t1 - t2, t1)
    assert r == 0
    poly_s, rem, mapping = sp.symmetrize(q, [t1, t2], formal=True)
    assert rem == 0
    return sp.factor(sp.expand(poly_s.subs({mapping[0][0]: s_sym, mapping[1][0]: p_sym})))

assert sp.expand(sym_eq(tau0_t) - 48*(3*p_sym - 14*s_sym + 44)) == 0
p_of_s = sp.Rational(2, 3)*(7*s_sym - 22)
r2_num, _ = sp.fraction(sp.cancel(sym_eq(e2_t).subs(p_sym, p_of_s)))
r3_num, _ = sp.fraction(sp.cancel(sym_eq(e3_t).subs(p_sym, p_of_s)))
g_s = sp.gcd(r2_num, r3_num)
assert sp.Poly(g_s, s_sym).monic().as_expr() == s_sym - sp.Rational(19, 7)
assert p_of_s.subs(s_sym, sp.Rational(19, 7)) == -2
print("[PROVED] Lemma 1b: Quadratic t forces 7t^2 - 19t - 14 = 0 (contradiction), hence t in Q.", flush=True)

disc = sp.cancel(e1_t**2*e2_t**2 - 4*e2_t**3 - 4*e1_t**3*e3_t - 27*e3_t**2 + 18*e1_t*e2_t*e3_t)
assert sp.cancel(disc - (-144*(t - 2)*(t + 2)*Q8**2 / (D2**4 * D4**3))) == 0
assert sp.Poly(Q8, t).ground_roots() == {}
assert sp.Poly(Q8, t, domain=sp.QQ).is_irreducible
print("[PROVED] Lemma 2a: disc(P_res) = -144*(t^2-4)*Q8^2 / (D2^4*D4^3), Q8 irreducible over Q => disc > 0 strictly.", flush=True)

polys = [D2, D4, (t-3)*(5*t-2), 31*t**2 - 79*t - 86, N2, N3, (t-2)*(t+2), Q8]
crit = sorted(set(mp.mpf(str(r.evalf(30))) for P in polys for r in sp.real_roots(sp.Poly(P, t))))
pts = [crit[0] - 5] + [(crit[i] + crit[i+1])/2 for i in range(len(crit)-1)] + [crit[-1] + 5]
valid_idx = [i for i, x in enumerate(pts) if (
    float(tau0_t.subs(t, x)) > 0 and float(e1_t.subs(t, x)) > 0 and
    float(e2_t.subs(t, x)) > 0 and float(e3_t.subs(t, x)) > 0 and
    float((-(t**2 - 4)*D4).subs(t, x)) > 0
)]
assert len(valid_idx) == 4
r_N3 = sorted([mp.mpf(str(r.evalf(30))) for r in sp.real_roots(sp.Poly(N3, t))])
rho_I1_end = (r_N3[0] + mp.sqrt(r_N3[0]**2 - 4)) / 2
rho_I2_end = (3 + mp.sqrt(5)) / 2
rho_I3_beg = (r_N3[2] + mp.sqrt(r_N3[2]**2 - 4)) / 2
rho_I4_end = (7 + 3*mp.sqrt(5)) / 2
assert rho_I1_end < mp.mpf('-0.75865')
assert rho_I2_end < mp.mpf('2.619')
assert mp.mpf('3.215') < rho_I3_beg and rho_I4_end < mp.mpf('6.855')
print("[PROVED] Lemma 2b: Exact rho-domain strictly covered by (-1, -0.75865] u (1, 2.619] u [3.215, 6.855].", flush=True)

tau0_rho = sp.cancel(tau0_t.subs(t, rho_s + 1/rho_s))
tau_w = sp.cancel(-(w - 1)*(w - rho_s)*(w - sigma) / (2 * w * Bp))

def iv_func(expr, syms):
    return sp.lambdify(syms, expr, modules=[{'log': iv.log, 'abs': abs}, iv])

def flt_func(expr, syms):
    return sp.lambdify(syms, expr, 'numpy')

def iv_centered_r(f_iv, df_dr_iv, x_pt, ri):
    m = iv.mpf(ri.mid)
    return f_iv(x_pt, m) + df_dr_iv(x_pt, ri) * (ri - m)

def iv_centered_2d(f_iv, df_dx_iv, df_dr_iv, xi, ri):
    mx, mr = iv.mpf(xi.mid), iv.mpf(ri.mid)
    return f_iv(mx, mr) + df_dx_iv(xi, ri) * (xi - mx) + df_dr_iv(xi, ri) * (ri - mr)

def iv_certify_3_roots(poly_cs_flt, f_iv, df_dw_iv, df_dr_iv, ri):
    mid_r = float(ri.mid.a)
    cs = [float(c(mid_r)) for c in poly_cs_flt]
    approx_rts = sorted([float(r.real) for r in np.roots(cs)])
    min_sep = min(approx_rts[1] - approx_rts[0], approx_rts[2] - approx_rts[1])
    width_r = float(ri.delta)
    boxes = []
    for r0 in approx_rts:
        slope = abs(float(df_dr_iv(iv.mpf(r0), iv.mpf(mid_r)).mid.a) / float(df_dw_iv(iv.mpf(r0), iv.mpf(mid_r)).mid.a))
        eps0 = max(slope * width_r * 0.6, width_r * 0.05, 1e-6)
        found = None
        for mult in [1.0, 2.0, 5.0]:
            eps = eps0 * mult
            if eps >= 0.4 * min_sep:
                break
            lo_pt, hi_pt = iv.mpf(r0 - eps), iv.mpf(r0 + eps)
            flo = iv_centered_r(f_iv, df_dr_iv, lo_pt, ri)
            fhi = iv_centered_r(f_iv, df_dr_iv, hi_pt, ri)
            if (flo.b < 0 and fhi.a > 0) or (flo.a > 0 and fhi.b < 0):
                found = iv.mpf([lo_pt.a, hi_pt.b])
                break
        assert found is not None
        boxes.append(found)
    assert boxes[0].b < boxes[1].a and boxes[1].b < boxes[2].a
    return boxes

def verify_negative_adaptive(eval_fn, x_lo, x_hi, init_N=40, max_depth=8, label=""):
    stack = []
    lo_iv, hi_iv = iv.mpf(x_lo), iv.mpf(x_hi)
    for i in range(init_N):
        a = lo_iv + (hi_iv - lo_iv) * i / init_N
        b = lo_iv + (hi_iv - lo_iv) * (i + 1) / init_N
        stack.append((a.a, b.b, 0))
    count, max_upper = 0, -1e9
    while stack:
        a, b, depth = stack.pop()
        xi = iv.mpf([a, b])
        try:
            val = eval_fn(xi)
            if val.b < 0:
                count += 1
                if float(val.b) > max_upper: max_upper = float(val.b)
                continue
        except (AssertionError, ZeroDivisionError):
            pass
        if depth >= max_depth:
            raise RuntimeError(f"Failed {label} on [{a}, {b}]")
        mid = (a + b) / 2
        stack.append((a, mid, depth + 1))
        stack.append((mid, b, depth + 1))
    print(f"[PROVED iv] {label}: upper bound <= {max_upper:.6f} < 0 on [{x_lo}, {x_hi}] ({count} subintervals)", flush=True)

B_z = sp.cancel(B_num.subs({rho_s: 1 + u, w: 1 + u*z}) / u**3)
Bz_poly = sp.Poly(B_z, z)
Bz_cs_flt = [flt_func(Bz_poly.nth(k), (u,)) for k in range(3, -1, -1)]
f_Bz, f_dBz_dz, f_dBz_du = iv_func(B_z, (z, u)), iv_func(sp.diff(B_z, z), (z, u)), iv_func(sp.diff(B_z, u), (z, u))
tau_z = sp.cancel(tau_w.subs({rho_s: 1 + u, w: 1 + u*z}))
z_prime = sp.cancel(-sp.diff(B_z, u) / sp.diff(B_z, z))
dtau_z_du = sp.cancel(sp.diff(tau_z, u) + sp.diff(tau_z, z) * z_prime)
dlog_z_du = sp.cancel(-z_prime / (1 - z) - z_prime / z)
tau0_u = sp.cancel(tau0_rho.subs(rho_s, 1 + u))
dtau0_u = sp.cancel(sp.diff(tau0_u, u))
f_tau_z, f_dtau_z, f_dlog_z = iv_func(tau_z, (z, u)), iv_func(dtau_z_du, (z, u)), iv_func(dlog_z_du, (z, u))
f_tau0_u, f_dtau0_u = iv_func(tau0_u, (u,)), iv_func(dtau0_u, (u,))

def eval_Lprime_1(ui):
    rts = iv_certify_3_roots(Bz_cs_flt, f_Bz, f_dBz_dz, f_dBz_du, ui)
    lp = f_dtau0_u(ui) * iv.log(1 + ui) + f_tau0_u(ui) / (1 + ui)
    for zr in rts:
        ratio = (1 - zr) / zr
        assert ratio.b < 0 or ratio.a > 0
        abs_ratio = -ratio if ratio.b < 0 else ratio
        lp += f_dtau_z(zr, ui) * iv.log(abs_ratio) + f_tau_z(zr, ui) * f_dlog_z(zr, ui)
    return lp

verify_negative_adaptive(eval_Lprime_1, '0', '0.05', init_N=40, max_depth=6, label="L'(1+u)    [0, 0.05]")

B_vm1 = sp.cancel(v**3 * B_num.subs({rho_s: -1 + u, w: 1/v}))
B_vm1_poly = sp.Poly(B_vm1, v)
Bvm1_cs_flt = [flt_func(B_vm1_poly.nth(k), (u,)) for k in range(3, -1, -1)]
f_Bvm1, f_dBvm1_dv, f_dBvm1_du = iv_func(B_vm1, (v, u)), iv_func(sp.diff(B_vm1, v), (v, u)), iv_func(sp.diff(B_vm1, u), (v, u))
B_y = sp.cancel(B_vm1.subs(v, u*y) / u)
f_By, f_dBy_dy, f_dBy_du = iv_func(B_y, (y, u)), iv_func(sp.diff(B_y, y), (y, u)), iv_func(sp.diff(B_y, u), (y, u))
tau_vm1 = sp.cancel(tau_w.subs({rho_s: -1 + u, w: 1/v}))
vp_m1 = sp.cancel(-sp.diff(B_vm1, u) / sp.diff(B_vm1, v))
dtau_vm1 = sp.cancel(sp.diff(tau_vm1, u) + sp.diff(tau_vm1, v) * vp_m1)
dlog_vm1 = sp.cancel((-v + (1 - u)*vp_m1)/(1 + (1 - u)*v) + vp_m1/(1 - v))
tau_y = sp.cancel(tau_vm1.subs(v, u*y))
yp = sp.cancel(-sp.diff(B_y, u) / sp.diff(B_y, y))
dtau_y = sp.cancel(sp.diff(tau_y, u) + sp.diff(tau_y, y) * yp)
ve, vpe = u*y, y + u*yp
dlog_y = sp.cancel((-ve + (1 - u)*vpe)/(1 + (1 - u)*ve) + vpe/(1 - ve))
tau0_m1 = sp.cancel(tau0_rho.subs(rho_s, -1 + u))
dtau0_m1 = sp.cancel(sp.diff(tau0_m1, u))
f_tau_vm1, f_dtau_vm1, f_dlog_vm1 = iv_func(tau_vm1, (v, u)), iv_func(dtau_vm1, (v, u)), iv_func(dlog_vm1, (v, u))
f_tau_y, f_dtau_y, f_dlog_y = iv_func(tau_y, (y, u)), iv_func(dtau_y, (y, u)), iv_func(dlog_y, (y, u))
f_tau0_m1, f_dtau0_m1 = iv_func(tau0_m1, (u,)), iv_func(dtau0_m1, (u,))

def eval_Lprime_m1(ui):
    rts = iv_certify_3_roots(Bvm1_cs_flt, f_Bvm1, f_dBvm1_dv, f_dBvm1_du, ui)
    v_neg, v_pos = rts[0], rts[2]
    y_iv = iv.mpf(['0.5', '2.0'])
    assert (f_By(iv.mpf('0.5'), ui).b < 0 and f_By(iv.mpf('2.0'), ui).a > 0) or (f_By(iv.mpf('0.5'), ui).a > 0 and f_By(iv.mpf('2.0'), ui).b < 0)
    for _ in range(4):
        m = iv.mpf(y_iv.mid)
        fm = iv_centered_r(f_By, f_dBy_du, m, ui)
        df = f_dBy_dy(y_iv, ui)
        assert df.b < 0 or df.a > 0
        n_iv = m - fm / df
        y_iv = iv.mpf([max(y_iv.a, n_iv.a), min(y_iv.b, n_iv.b)])
    v_zero = ui * y_iv
    assert v_neg.b < v_zero.a and v_zero.b < v_pos.a
    lp = f_dtau0_m1(ui) * iv.log(1 - ui) - f_tau0_m1(ui) / (1 - ui)
    for vr in [v_neg, v_pos]:
        ratio = (1 + (1 - ui)*vr) / (1 - vr)
        assert ratio.a > 0
        lp += f_dtau_vm1(vr, ui) * iv.log(ratio) + f_tau_vm1(vr, ui) * f_dlog_vm1(vr, ui)
    ratio_y = (1 + (1 - ui)*ui*y_iv) / (1 - ui*y_iv)
    assert ratio_y.a > 0
    lp += f_dtau_y(y_iv, ui) * iv.log(ratio_y) + f_tau_y(y_iv, ui) * f_dlog_y(y_iv, ui)
    return lp

verify_negative_adaptive(eval_Lprime_m1, '0', '0.05', init_N=40, max_depth=6, label="L'(-1+u)   [0, 0.05]")

tzn, tzd = sp.fraction(tau_z)
f_tzn, f_dtzn_z, f_dtzn_u = iv_func(tzn, (z, u)), iv_func(sp.diff(tzn, z), (z, u)), iv_func(sp.diff(tzn, u), (z, u))
f_tzd, f_dtzd_z, f_dtzd_u = iv_func(tzd, (z, u)), iv_func(sp.diff(tzd, z), (z, u)), iv_func(sp.diff(tzd, u), (z, u))
def eval_L_z(ui):
    rts = iv_certify_3_roots(Bz_cs_flt, f_Bz, f_dBz_dz, f_dBz_du, ui)
    L = f_tau0_u(ui) * iv.log(1 + ui)
    for zr in rts:
        ratio = (1 - zr) / zr
        assert ratio.b < 0 or ratio.a > 0
        abs_ratio = -ratio if ratio.b < 0 else ratio
        tn = iv_centered_2d(f_tzn, f_dtzn_z, f_dtzn_u, zr, ui)
        td = iv_centered_2d(f_tzd, f_dtzd_z, f_dtzd_u, zr, ui)
        assert td.b < 0 or td.a > 0
        L += (tn / td) * iv.log(abs_ratio)
    return L

B_poly = sp.Poly(B_num, w)
B_cs_flt = [flt_func(B_poly.nth(k), (rho_s,)) for k in range(3, -1, -1)]
f_B, f_dB_dw, f_dB_dr = iv_func(B_num, (w, rho_s)), iv_func(sp.diff(B_num, w), (w, rho_s)), iv_func(sp.diff(B_num, rho_s), (w, rho_s))
tw_n, tw_d = sp.fraction(tau_w)
f_twn, f_dtwn_w, f_dtwn_r = iv_func(tw_n, (w, rho_s)), iv_func(sp.diff(tw_n, w), (w, rho_s)), iv_func(sp.diff(tw_n, rho_s), (w, rho_s))
f_twd, f_dtwd_w, f_dtwd_r = iv_func(tw_d, (w, rho_s)), iv_func(sp.diff(tw_d, w), (w, rho_s)), iv_func(sp.diff(tw_d, rho_s), (w, rho_s))
f_tau0_rho = iv_func(tau0_rho, (rho_s,))
def eval_L_w(ri):
    rts = iv_certify_3_roots(B_cs_flt, f_B, f_dB_dw, f_dB_dr, ri)
    abs_ri = -ri if ri.b < 0 else ri
    L = f_tau0_rho(ri) * iv.log(abs_ri)
    for wr in rts:
        ratio = (ri - wr) / (1 - wr)
        assert ratio.b < 0 or ratio.a > 0
        abs_ratio = -ratio if ratio.b < 0 else ratio
        tn = iv_centered_2d(f_twn, f_dtwn_w, f_dtwn_r, wr, ri)
        td = iv_centered_2d(f_twd, f_dtwd_w, f_dtwd_r, wr, ri)
        assert td.b < 0 or td.a > 0
        L += (tn / td) * iv.log(abs_ratio)
    return L

B_v = sp.cancel(v**3 * B_num.subs(w, 1/v))
B_v_poly = sp.Poly(B_v, v)
Bv_cs_flt = [flt_func(B_v_poly.nth(k), (rho_s,)) for k in range(3, -1, -1)]
f_Bv, f_dBv_dv, f_dBv_dr = iv_func(B_v, (v, rho_s)), iv_func(sp.diff(B_v, v), (v, rho_s)), iv_func(sp.diff(B_v, rho_s), (v, rho_s))
Bv_q = sp.cancel((B_v - B_v.subs(v, 0)) / v)
tau_v_smooth = sp.cancel((1 - v) * (1 - rho_s * v) * (11 * Bv_q - 3 * num) / (2 * sp.diff(B_v, v)))
tv_n, tv_d = sp.fraction(tau_v_smooth)
f_tvn, f_dtvn_v, f_dtvn_r = iv_func(tv_n, (v, rho_s)), iv_func(sp.diff(tv_n, v), (v, rho_s)), iv_func(sp.diff(tv_n, rho_s), (v, rho_s))
f_tvd, f_dtvd_v, f_dtvd_r = iv_func(tv_d, (v, rho_s)), iv_func(sp.diff(tv_d, v), (v, rho_s)), iv_func(sp.diff(tv_d, rho_s), (v, rho_s))
def eval_L_v(ri):
    rts = iv_certify_3_roots(Bv_cs_flt, f_Bv, f_dBv_dv, f_dBv_dr, ri)
    abs_ri = -ri if ri.b < 0 else ri
    L = f_tau0_rho(ri) * iv.log(abs_ri)
    for vr in rts:
        ratio = (ri * vr - 1) / (vr - 1)
        assert ratio.b < 0 or ratio.a > 0
        abs_ratio = -ratio if ratio.b < 0 else ratio
        tn = iv_centered_2d(f_tvn, f_dtvn_v, f_dtvn_r, vr, ri)
        td = iv_centered_2d(f_tvd, f_dtvd_v, f_dtvd_r, vr, ri)
        assert td.b < 0 or td.a > 0
        L += (tn / td) * iv.log(abs_ratio)
    return L

verify_negative_adaptive(eval_L_w, '-0.95', '-0.75865', init_N=80, max_depth=8, label="I1 compact [-0.95, -0.75865]")
verify_negative_adaptive(eval_L_z, '0.05', '0.3', init_N=20, max_depth=6, label="I2 near-1  [1.05, 1.3] (z-chart)")
verify_negative_adaptive(eval_L_w, '1.3', '2.619', init_N=30, max_depth=6, label="I2 compact [1.3, 2.619]")
verify_negative_adaptive(eval_L_w, '3.215', '5.5', init_N=40, max_depth=6, label="I3 part 1  [3.215, 5.5]")
verify_negative_adaptive(eval_L_v, '5.5', '6.855', init_N=100, max_depth=8, label="I3 u I4 p2 [5.5, 6.855] (v=1/w)")
print("\n=== 100% CERTIFIED: LAST-EDGE-RESIDUES.md EQ. (506) UNCONDITIONALLY EXCLUDED! ===", flush=True)
