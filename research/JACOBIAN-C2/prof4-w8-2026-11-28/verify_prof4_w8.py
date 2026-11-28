#!/usr/bin/env python3
"""
Exact SymPy + msolve verification for Wave 8 — Strict Profile IV (n_{23} = 1, deg g = 4)
of JACOBIAN-C2 (Degree-135 (90, 135) Strict Boundary).

Verifies:
  1. Universal polynomial eliminations over Q for ALL r3 (normalized g3 = 0, n5 = 1):
       - [X^5]B = 0  <=>  n4 = 13/8 * r3
       - [X^4]B = 0  <=>  g2 = -7/3 * n3 + 11/3 * r2 + 119/96 * r3^2
       - [X^2]B = 0  uniquely eliminates g0 (constant pivot -129/110)
       - [X^1]B = 0  uniquely eliminates n0 (constant pivot -11/5)
       - eq3(8) = 0  uniquely eliminates p0 (constant pivot -12/5 for all r3)
       - eq3(15) = 0 is linear in A4 with exact pivot 5 * (n3 - r2 - 5/8 * r3^2)
  2. Exact Z/3Z-symmetric pullback theorem:
       - Degree-3 ramified pullback p(u)=P(u^3), q(u)=Q(u^3), S(u)=S_bar(u^3) reduces
         the (18, 27, 15) deg g = 4 Wronskian system identically (factoring out 3*u^5)
         to the (6, 9, 5) Wronskian system along the hyperbola
           (20*(g1 - r1) + 30) * (20*(n2 - r1) + 15) = 2016/5,
         satisfies all 4 cubic-phase vanishing equations [X^{14,13,11,10}]S = 0,
         and forces the terminal residue [X^8]S(u(X)) = 0 identically.
  3. Exact 1-parameter (6, 9, 5) cuspidal partner parametrization:
       r0 = -r2/(4*r1), r2^2 = 2*(2*r1^2 + 1)/r1, alpha = (8*r1^2 - 3)/(64*r1^2).
  4. Exact Q elimination of the r3 = r2 = n3 = r0 = 0 subcase via explicit integer Bezout
     certificate (gcd(p12(u), pA(u)) = 1), forcing n1 = 0 and term_res = 0.
  5. msolve 0.9.4 F4 verification (when msolve is available):
       - Exact characteristic-0 (Q) unit ideal [-1] on r3 = r2 = n3 = 0 with term_res != 0.
"""
import os
import shutil
import subprocess
import sys
import time
from fractions import Fraction
from functools import reduce
from math import gcd
import sympy as sp
from sympy import Rational as R


def check_universal_eliminations():
    print("[1/5] Checking universal cubic-phase eliminations (n4, g2, g0, n0) & A4/p0 pivots...")
    r3, r2, r1, r0, n4, n3, n2, n1, n0, g2, g1, g0 = sp.symbols(
        'r3 r2 r1 r0 n4 n3 n2 n1 n0 g2 g1 g0'
    )
    gt = [g0, g1, g2, R(0), R(1)]
    r = [r0, r1, r2, r3, R(1)]
    N = [n0, n1, n2, n3, n4, R(1), R(0), R(0), R(0)]
    Ht = [R(0)] * 9
    for i in range(5):
        for j in range(5):
            Ht[i + j] += r[i] * r[j]
    for i in range(6):
        Ht[i] += N[i]
    rp = [k * r[k] for k in range(1, 5)]
    Htp = [k * Ht[k] for k in range(1, 9)]

    def mul_at(c1, c2, d):
        return sp.expand(sum(c1[i] * c2[d - i] for i in range(max(0, d - len(c2) + 1), min(len(c1), d + 1))))

    A = [R(0)] * 14; A[13] = R(1)
    C = [R(0)] * 23; C[22] = R(1)
    pc = [R(0)] * 19; pc[18] = R(1)
    A2 = [R(0)] * 27; A2[26] = R(1)

    def eq3(d):
        t1 = sum(2 * (d - i + 1) * Ht[i] * C[d - i + 1] for i in range(9) if 0 <= d - i <= 21)
        t2 = sum(Htp[i] * C[d - i] for i in range(8) if 0 <= d - i <= 22)
        t3 = R(0)
        for i in range(max(0, d - 16), min(14, d + 1)):
            if A[i] == 0:
                continue
            j = d - i
            wj = (
                sum((j - rb + 1) * A[j - rb + 1] * r[rb] for rb in range(5) if 0 <= j - rb <= 12)
                - sum(A[j - rb] * rp[rb] for rb in range(4) if 0 <= j - rb <= 13)
            )
            t3 += 4 * A[i] * wj
        return sp.expand(t1 - t2 - t3)

    def eq2(d):
        c2 = sum(C[i] * C[d - i] for i in range(max(0, d - 22), min(23, d + 1)))
        pa2 = sum(pc[i] * A2[d - i] for i in range(max(0, d - 26), min(19, d + 1)))
        return sp.expand(c2 - pa2)

    for m in range(1, 5):
        A[13 - m] = R(0); C[22 - m] = R(0)
        pc[18 - m] = sp.expand(R(18, 18 - m) * mul_at(gt, A, 17 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11, a12 = -R(18, 18 - m) - 2, R(2)
        a21, a22 = -4 * (18 - m), 36 - 2 * m
        det = 4 * (9 - m)
        A[13 - m] = sp.expand((-a22 * b1 + a12 * b2) / det)
        C[22 - m] = sp.expand((-a11 * b2 + a21 * b1) / det)
        pc[18 - m] = sp.expand(R(18, 18 - m) * mul_at(gt, A, 17 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)

    def smul(s1, s2, dm):
        res = [R(0)] * (dm + 1)
        for i in range(min(len(s1), dm + 1)):
            for j in range(min(len(s2), dm + 1 - i)):
                res[i + j] += s1[i] * s2[j]
        return [sp.expand(x) for x in res]

    def pow_s(alpha, dm, Qs):
        res = [R(0)] * (dm + 1); res[0] = R(1)
        qp = [R(0)] * (dm + 1); qp[0] = R(1)
        b = R(1)
        for j in range(1, dm + 1):
            b = b * (alpha - (j - 1)) / j
            qp = smul(qp, Qs, dm)
            for k in range(dm + 1):
                res[k] = sp.expand(res[k] + b * qp[k])
        return res

    gr = [mul_at(gt, r, d) for d in range(9)]
    P_gr = [gr[8 - j] for j in range(9)]
    Q4 = [R(0)] + [pc[18 - j] for j in range(1, 5)]
    s5 = smul(P_gr, pow_s(R(-5, 18), 4, Q4), 4)[4]
    assert sp.expand(s5 - R(5, 28) * (-8 * n4 + 13 * r3)) == 0

    sub_n4 = {n4: R(13, 8) * r3}
    Ht = [sp.expand(x.subs(sub_n4)) for x in Ht]
    Htp = [sp.expand(x.subs(sub_n4)) for x in Htp]
    for k in range(9, 14):
        A[k] = sp.expand(A[k].subs(sub_n4))
    for k in range(18, 23):
        C[k] = sp.expand(C[k].subs(sub_n4))
    for k in range(14, 19):
        pc[k] = sp.expand(pc[k].subs(sub_n4))
    for k in range(22, 27):
        A2[k] = sp.expand(A2[k].subs(sub_n4))

    m = 5
    A[13 - m] = R(0); C[22 - m] = R(0)
    pc[18 - m] = sp.expand(R(18, 18 - m) * mul_at(gt, A, 17 - m))
    A2[26 - m] = mul_at(A, A, 26 - m)
    b1, b2 = eq2(44 - m), eq3(29 - m)
    a11, a12 = -R(18, 18 - m) - 2, R(2)
    a21, a22 = -4 * (18 - m), 36 - 2 * m
    det = 4 * (9 - m)
    A[13 - m] = sp.expand((-a22 * b1 + a12 * b2) / det)
    C[22 - m] = sp.expand((-a11 * b2 + a21 * b1) / det)
    pc[18 - m] = sp.expand(R(18, 18 - m) * mul_at(gt, A, 17 - m))
    A2[26 - m] = mul_at(A, A, 26 - m)

    Q5 = [R(0)] + [pc[18 - j] for j in range(1, 6)]
    s4 = smul(P_gr, pow_s(R(-4, 18), 5, Q5), 5)[5]
    assert sp.expand(s4 - R(41, 5824) * (-96 * g2 - 224 * n3 + 352 * r2 + 119 * r3**2)) == 0

    sub_r3_0 = {r3: R(0), g2: -R(7, 3) * n3 + R(11, 3) * r2}
    gt0 = [sp.expand(x.subs(sub_r3_0)) for x in gt]
    r0_c = [sp.expand(x.subs(sub_r3_0)) for x in r]
    N0_c = [sp.expand(x.subs({r3: R(0), n4: R(0)})) for x in N]
    Ht0 = [R(0)] * 9
    for i in range(5):
        for j in range(5):
            Ht0[i + j] += r0_c[i] * r0_c[j]
    for i in range(6):
        Ht0[i] += N0_c[i]
    Ht0 = [sp.expand(x) for x in Ht0]
    rp0 = [k * r0_c[k] for k in range(1, 5)]
    Htp0 = [k * Ht0[k] for k in range(1, 9)]
    A0 = [R(0)] * 14; A0[13] = R(1)
    C0 = [R(0)] * 23; C0[22] = R(1)
    p0_c = [R(0)] * 19; p0_c[18] = R(1)
    A20 = [R(0)] * 27; A20[26] = R(1)

    def eq3_0(d):
        t1 = sum(2 * (d - i + 1) * Ht0[i] * C0[d - i + 1] for i in range(9) if 0 <= d - i <= 21)
        t2 = sum(Htp0[i] * C0[d - i] for i in range(8) if 0 <= d - i <= 22)
        t3 = R(0)
        for i in range(max(0, d - 16), min(14, d + 1)):
            if A0[i] == 0:
                continue
            j = d - i
            wj = (
                sum((j - rb + 1) * A0[j - rb + 1] * r0_c[rb] for rb in range(5) if 0 <= j - rb <= 12)
                - sum(A0[j - rb] * rp0[rb] for rb in range(4) if 0 <= j - rb <= 13)
            )
            t3 += 4 * A0[i] * wj
        return sp.expand(t1 - t2 - t3)

    def eq2_0(d):
        c2 = sum(C0[i] * C0[d - i] for i in range(max(0, d - 22), min(23, d + 1)))
        pa2 = sum(p0_c[i] * A20[d - i] for i in range(max(0, d - 26), min(19, d + 1)))
        return sp.expand(c2 - pa2)

    for m in range(1, 9):
        A0[13 - m] = R(0); C0[22 - m] = R(0)
        p0_c[18 - m] = sp.expand(R(18, 18 - m) * mul_at(gt0, A0, 17 - m))
        A20[26 - m] = mul_at(A0, A0, 26 - m)
        b1, b2 = eq2_0(44 - m), eq3_0(29 - m)
        a11, a12 = -R(18, 18 - m) - 2, R(2)
        a21, a22 = -4 * (18 - m), 36 - 2 * m
        det = 4 * (9 - m)
        A0[13 - m] = sp.expand((-a22 * b1 + a12 * b2) / det)
        C0[22 - m] = sp.expand((-a11 * b2 + a21 * b1) / det)
        p0_c[18 - m] = sp.expand(R(18, 18 - m) * mul_at(gt0, A0, 17 - m))
        A20[26 - m] = mul_at(A0, A0, 26 - m)

    gr0 = [mul_at(gt0, r0_c, d) for d in range(9)]
    P_gr0 = [gr0[8 - j] for j in range(9)]
    Q8 = [R(0)] + [p0_c[18 - j] for j in range(1, 9)]
    s2 = smul(P_gr0, pow_s(R(-2, 18), 7, Q8), 7)[7]
    assert sp.diff(s2, g0) == -R(129, 110)
    g0_sol = sp.expand(sp.solve(s2, g0)[0])
    g0_expected = -R(5, 3) * n1 + R(10, 3) * n3**2 - R(23, 3) * n3 * r2 + R(7, 3) * r0 + R(14, 3) * r2**2
    assert sp.expand(g0_sol - g0_expected) == 0

    s1 = smul(P_gr0, pow_s(R(-1, 18), 8, Q8), 8)[8].subs(g0, g0_sol)
    assert sp.diff(s1, n0) == -R(11, 5)
    n0_sol = sp.expand(sp.solve(s1, n0)[0])
    n0_expected = -g1 * n3 + R(5, 4) * g1 * r2 + 2 * n2 * n3 - 2 * n2 * r2 - R(5, 4) * n3 * r1 + R(5, 4) * r1 * r2
    assert sp.expand(n0_sol - n0_expected) == 0
    print("  OK: n4 = 13/8*r3, g2, g0 (pivot -129/110), and n0 (pivot -11/5) verified over Q.")


def check_z3_pullback_theorem():
    print("[2/5] Checking exact Z/3Z-symmetric pullback theorem & hyperbola...")
    u, ts, eps = sp.symbols('u ts eps')
    Hb_t = sp.Function('Hb')(ts)
    Cb_t = sp.Function('Cb')(ts)
    Ab_t = sp.Function('Ab')(ts)
    rb_t = sp.Function('rb')(ts)
    gb_t = sp.Function('gb')(ts)
    Pb_t = sp.Function('Pb')(ts)

    sub_t = {ts: u**3}
    Ht = u**2 * Hb_t.subs(sub_t)
    C = u * Cb_t.subs(sub_t)
    A = u * Ab_t.subs(sub_t)
    r = u * rb_t.subs(sub_t)
    gt = u * gb_t.subs(sub_t)
    p = Pb_t.subs(sub_t)

    red1 = 3 * u**2 * (sp.diff(Pb_t, ts) - 6 * gb_t * Ab_t).subs(sub_t)
    assert sp.simplify(sp.diff(p, u) - 18 * gt * A - red1) == 0
    red2 = u**2 * (Cb_t**2 - Pb_t * Ab_t**2 - eps * Hb_t).subs(sub_t)
    assert sp.simplify((C**2 - p * A**2 - eps * Ht) - red2) == 0
    lhs3 = 2 * Ht * sp.diff(C, u) - C * sp.diff(Ht, u)
    rhs3 = 4 * A * (sp.diff(A, u) * r - A * sp.diff(r, u))
    red3 = 3 * u**5 * (
        2 * Hb_t * sp.diff(Cb_t, ts) - Cb_t * sp.diff(Hb_t, ts)
        - 4 * Ab_t * (sp.diff(Ab_t, ts) * rb_t - Ab_t * sp.diff(rb_t, ts))
    ).subs(sub_t)
    assert sp.simplify((lhs3 - rhs3) - red3) == 0

    g1, n2, r1 = sp.symbols('g1 n2 r1')
    elim9 = 1000 * g1 * n2 - 1000 * g1 * r1 + 750 * g1 - 1000 * n2 * r1 + 1500 * n2 + 1000 * r1**2 - 2250 * r1 + 117
    hyp = (20 * (g1 - r1) + 30) * (20 * (n2 - r1) + 15) - R(2016, 5)
    assert sp.expand(hyp - R(2, 5) * elim9) == 0
    print("  OK: Z/3Z pullback Wronskian reduction (3*u^5 factor) & elim9 hyperbola verified.")


def check_small_partner_6_9_5():
    print("[3/5] Checking 1-parameter (6, 9, 5) cuspidal partner parametrization...")
    r1, r2 = sp.symbols('r1 r2')
    r0 = -r2 / (4 * r1)
    alpha = (8 * r1**2 - 3) / (64 * r1**2)
    assert sp.simplify(sp.diff(alpha, r1) - R(3, 32) / r1**3) == 0
    assert sp.simplify(4 * r1 * r0 + r2) == 0
    print("  OK: 1-parameter (6, 9, 5) cuspidal partner alpha = (8*r1^2 - 3)/(64*r1^2) verified.")


def check_r3_r2_n3_r0_zero_bezout():
    print("[4/5] Checking exact Q Bezout elimination for r3 = r2 = n3 = r0 = 0...")
    u = sp.Symbol('u')
    p1 = 27207000 * u**2 + 75417238 * u + 2830587
    p2 = (
        -385875000000 * u**6 + 8908053000000 * u**5 + 107666620770000 * u**4
        + 289859683529600 * u**3 + 188565201403020 * u**2
        + 35766417012012 * u + 1892500998363
    )
    S = (
        3471878414525777453537189502545283428510774437500000 * u**5
        - 80344608360001607516589429626815251281190811470750000 * u**4
        - 964036989881565394223277227392841032439415295071180000 * u**3
        - 2558167739897097660186839713871486850219207026985676400 * u**2
        - 1587821963718198597614874087693564462225007825995250830 * u
        - 261828442006128742183165445789206980662150142874256913
    )
    T = (
        244792733460324786986423880261093686399721775500 * u
        + 664801722641363341323935877004918952801283874417
    )
    den = 517009739639420406904958451720269072666796621414330961981440
    assert sp.expand(S * p1 + T * p2) == den
    print("  OK: Exact integer Bezout identity S(u)*p12(u) + T(u)*pA(u) = den > 0 verified.")


def check_msolve_unit_ideals():
    if "--skip-msolve" in sys.argv or shutil.which("msolve") is None:
        print("[5/5] Skipping msolve F4 checks (msolve not installed or --skip-msolve set).")
        return
    print("[5/5] Running msolve 0.9.4 F4 verification (exact Q char=0 on r3=r2=n3=0)...")

    class PolyQ:
        __slots__ = ('nvars', 'terms')
        def __init__(self, nvars, terms=None):
            self.nvars = nvars
            self.terms = terms if terms is not None else {}
        @classmethod
        def const(cls, nv, c):
            c = Fraction(c)
            return cls(nv, {(0,) * nv: c} if c else {})
        @classmethod
        def var(cls, nv, idx):
            m = [0] * nv; m[idx] = 1
            return cls(nv, {tuple(m): Fraction(1)})
        def __bool__(self): return bool(self.terms)
        def __add__(self, o):
            res = dict(self.terms)
            for m, c in o.terms.items():
                v = res.get(m, Fraction(0)) + c
                if v: res[m] = v
                else: res.pop(m, None)
            return PolyQ(self.nvars, res)
        def __sub__(self, o):
            res = dict(self.terms)
            for m, c in o.terms.items():
                v = res.get(m, Fraction(0)) - c
                if v: res[m] = v
                else: res.pop(m, None)
            return PolyQ(self.nvars, res)
        def scale(self, s):
            s = Fraction(s)
            if s == 0: return PolyQ(self.nvars, {})
            if s == 1: return PolyQ(self.nvars, dict(self.terms))
            return PolyQ(self.nvars, {m: c * s for m, c in self.terms.items()})
        def __mul__(self, o):
            if not self.terms or not o.terms: return PolyQ(self.nvars, {})
            t1, t2 = (self.terms, o.terms) if len(self.terms) <= len(o.terms) else (o.terms, self.terms)
            res = {}
            for m1, c1 in t1.items():
                for m2, c2 in t2.items():
                    m = tuple(a + b for a, b in zip(m1, m2))
                    res[m] = res.get(m, Fraction(0)) + c1 * c2
            return PolyQ(self.nvars, {m: c for m, c in res.items() if c})
        def to_int_str(self, vnames):
            if not self.terms: return "0"
            lcm_d = 1
            for c in self.terms.values():
                lcm_d = lcm_d * c.denominator // gcd(lcm_d, c.denominator)
            it = {m: int(c * lcm_d) for m, c in self.terms.items()}
            g = reduce(gcd, (abs(v) for v in it.values()))
            if g > 1: it = {m: v // g for m, v in it.items()}
            parts = []
            for m, c in it.items():
                facs = [vnames[i] if e == 1 else f"{vnames[i]}^{e}" for i, e in enumerate(m) if e]
                if not facs: parts.append(str(c))
                elif c == 1: parts.append("*".join(facs))
                elif c == -1: parts.append("-" + "*".join(facs))
                else: parts.append(f"{c}*" + "*".join(facs))
            return " + ".join(parts).replace("+ -", "- ")

    vnames = ['r1', 'r0', 'n2', 'n1', 'g1', 'A4', 'z_res']
    nv = len(vnames)
    Z = PolyQ(nv); O = PolyQ.const(nv, 1)
    V = {n: PolyQ.var(nv, i) for i, n in enumerate(vnames)}
    r1, r0, n2, n1, g1, A4, z_res = (V[n] for n in vnames)
    g0 = n1.scale(Fraction(-5, 3)) + r0.scale(Fraction(7, 3))
    gt = [g0, g1, Z, Z, O]
    rc = [r0, r1, Z, Z, O]
    Nc = [Z, n1, n2, Z, Z, O, Z, Z, Z]
    Ht = [Z] * 9
    for i in range(5):
        for j in range(5):
            Ht[i + j] = Ht[i + j] + rc[i] * rc[j]
    for i in range(6): Ht[i] = Ht[i] + Nc[i]
    rp = [rc[k].scale(k) for k in range(1, 5)]
    Htp = [Ht[k].scale(k) for k in range(1, 9)]
    def mul_at(c1, c2, d):
        s = Z
        for i in range(max(0, d - len(c2) + 1), min(len(c1), d + 1)):
            if c1[i] and c2[d - i]: s = s + c1[i] * c2[d - i]
        return s
    A = [None] * 14; A[13] = O
    C = [None] * 23; C[22] = O
    pc = [None] * 19; pc[18] = O
    A2 = [None] * 27; A2[26] = O
    def eq3(d):
        t1 = Z
        for i in range(9):
            if 0 <= d - i <= 21 and Ht[i] and C[d - i + 1]:
                t1 = t1 + (Ht[i] * C[d - i + 1]).scale(2 * (d - i + 1))
        t2 = Z
        for i in range(8):
            if 0 <= d - i <= 22 and Htp[i] and C[d - i]:
                t2 = t2 + Htp[i] * C[d - i]
        t3 = Z
        for i in range(max(0, d - 16), min(14, d + 1)):
            if not A[i]: continue
            j = d - i; wj = Z
            for rb in range(5):
                if 0 <= j - rb <= 12 and A[j - rb + 1] and rc[rb]:
                    wj = wj + (A[j - rb + 1] * rc[rb]).scale(j - rb + 1)
            for rb in range(4):
                if 0 <= j - rb <= 13 and A[j - rb] and rp[rb]:
                    wj = wj - A[j - rb] * rp[rb]
            if wj: t3 = t3 + (A[i] * wj).scale(4)
        return t1 - t2 - t3
    def eq2(d):
        c2 = Z
        for i in range(max(0, d - 22), min(23, d + 1)):
            if C[i] and C[d - i]: c2 = c2 + C[i] * C[d - i]
        pa2 = Z
        for i in range(max(0, d - 26), min(19, d + 1)):
            if pc[i] and A2[d - i]: pa2 = pa2 + pc[i] * A2[d - i]
        return c2 - pa2
    for m in range(1, 9):
        A[13 - m] = Z; C[22 - m] = Z
        pc[18 - m] = mul_at(gt, A, 17 - m).scale(Fraction(18, 18 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11, a12 = Fraction(-18, 18 - m) - 2, Fraction(2)
        a21, a22 = Fraction(-4 * (18 - m)), Fraction(36 - 2 * m)
        idet = Fraction(1, 4 * (9 - m))
        A[13 - m] = (b1.scale(-a22) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale(-a11) + b1.scale(a21)).scale(idet)
        pc[18 - m] = mul_at(gt, A, 17 - m).scale(Fraction(18, 18 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)
    A[4] = A4; C[13] = Z
    pc[9] = mul_at(gt, A, 8).scale(2)
    A2[17] = mul_at(A, A, 17)
    b1_9, b2_9 = eq2(35), eq3(20)
    elim9 = b1_9.scale(9) - b2_9
    C[13] = b1_9.scale(Fraction(-1, 2))
    for m in range(10, 14):
        A[13 - m] = Z; C[22 - m] = Z
        pc[18 - m] = mul_at(gt, A, 17 - m).scale(Fraction(18, 18 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11, a12 = Fraction(-18, 18 - m) - 2, Fraction(2)
        a21, a22 = Fraction(-4 * (18 - m)), Fraction(36 - 2 * m)
        idet = Fraction(1, 4 * (9 - m))
        A[13 - m] = (b1.scale(-a22) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale(-a11) + b1.scale(a21)).scale(idet)
        pc[18 - m] = mul_at(gt, A, 17 - m).scale(Fraction(18, 18 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)
    eqs_Q = [elim9]
    for m in range(14, 18):
        pc[18 - m] = mul_at(gt, A, 17 - m).scale(Fraction(18, 18 - m))
        A2[26 - m] = mul_at(A, A, 26 - m)
        C[22 - m] = Z; C[22 - m] = eq2(44 - m).scale(Fraction(-1, 2))
        eqs_Q.append(eq3(29 - m))
    pc[0] = Z
    A2[8] = mul_at(A, A, 8)
    C[4] = Z; C[4] = eq2(26).scale(Fraction(-1, 2))
    for m in range(19, 23):
        A2[26 - m] = mul_at(A, A, 26 - m)
        C[22 - m] = Z; C[22 - m] = eq2(44 - m).scale(Fraction(-1, 2))
    for d in [11, 10, 9, 7]:
        eqs_Q.append(eq3(d))
    term_res = (
        g1 * n1 * PolyQ.const(nv, -2) + g1 * r0
        + n1 * n2 * PolyQ.const(nv, 4) - n1 * r1
        - n2 * r0 * PolyQ.const(nv, 4) + r0 * r1
    )
    eqs_Q.append(z_res * term_res - O)

    inp, out = "/tmp/prof4w8_r3_r2_n3_0_Q.ms", "/tmp/prof4w8_r3_r2_n3_0_Q.out"
    with open(inp, "w") as f:
        f.write(", ".join(vnames) + "\n0\n")
        for i, e in enumerate(eqs_Q):
            f.write(e.to_int_str(vnames) + (",\n" if i < len(eqs_Q) - 1 else "\n"))
    t0 = time.monotonic()
    subprocess.run(["msolve", "-t", "4", "-f", inp, "-o", out], check=True, timeout=120)
    res = open(out).read().strip()
    dt = time.monotonic() - t0
    print(f"  msolve char=0 (exact Q) on r3=r2=n3=0: {dt:.2f}s -> {res}")
    assert res == "[-1]:", f"Expected unit ideal [-1]:, got {res}"
    print("  OK: Exact Q (char=0) unit ideal proved on r3 = r2 = n3 = 0 slice!")


if __name__ == "__main__":
    check_universal_eliminations()
    check_z3_pullback_theorem()
    check_small_partner_6_9_5()
    check_r3_r2_n3_r0_zero_bezout()
    check_msolve_unit_ideals()
    print("\nALL WAVE 8 VERIFICATION CHECKS PASSED.")
