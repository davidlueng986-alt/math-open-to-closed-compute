#!/usr/bin/env python3
"""
Wave 9: 9 -> 7 Variable Elimination + Exact-Q / GF(32003) msolve 0.9.4 F4 Runner
for JC2 Degree-135 Strict Profile IV (n_{23} = 1, deg g = 4).

Supports:
  - Full r3 = 0 (r2, n3 both free) and general r3 = 1 (r2, n3 both free)
  - 7-var elimination (both g1 from elim9 and A4 from eq3(15) eliminated, denominators cleared,
    saturated by z_sat * term_res * P_g1 * P_A4 - 1 = 0)
  - 8-var elimination (A4 eliminated from eq3(15), g1 kept via degree-3 elim9,
    saturated by z_sat * term_res * P_A4 - 1 = 0)
  - Singular-pivot branches:
      * S_A4: P_A4 = 5*(n3 - r2 - 5/8*r3^2) = 0  (eliminates n3 linearly!)
      * S_g1: P_g1 = 45/128*(-128*n2 + 48*n3*r3 + 128*r1 + 64*r2*r3 - 15*r3^3 - 96) = 0
              (eliminates n2 linearly!)
  - Exact Q (char = 0) and GF(32003) (char = 32003)
"""
import argparse
import os
import subprocess
import sys
import time
from fractions import Fraction
from functools import reduce
from math import gcd


class PolyMod:
    __slots__ = ('p', 'nvars', 'terms')

    def __init__(self, p, nvars, terms=None):
        self.p = p
        self.nvars = nvars
        self.terms = terms if terms is not None else {}

    @classmethod
    def const(cls, p, nvars, c):
        c %= p
        return cls(p, nvars, {(0,) * nvars: c} if c else {})

    @classmethod
    def var(cls, p, nvars, idx):
        m = [0] * nvars
        m[idx] = 1
        return cls(p, nvars, {tuple(m): 1})

    def __bool__(self):
        return bool(self.terms)

    def __add__(self, other):
        p = self.p
        res = dict(self.terms)
        for m, c in other.terms.items():
            v = (res.get(m, 0) + c) % p
            if v:
                res[m] = v
            else:
                res.pop(m, None)
        return PolyMod(p, self.nvars, res)

    def __sub__(self, other):
        p = self.p
        res = dict(self.terms)
        for m, c in other.terms.items():
            v = (res.get(m, 0) - c) % p
            if v:
                res[m] = v
            else:
                res.pop(m, None)
        return PolyMod(p, self.nvars, res)

    def scale(self, s):
        p = self.p
        s %= p
        if s == 0:
            return PolyMod(p, self.nvars, {})
        if s == 1:
            return PolyMod(p, self.nvars, dict(self.terms))
        return PolyMod(p, self.nvars, {m: (c * s) % p for m, c in self.terms.items()})

    def __mul__(self, other):
        p = self.p
        nv = self.nvars
        if not self.terms or not other.terms:
            return PolyMod(p, nv, {})
        t1, t2 = self.terms, other.terms
        if len(t1) > len(t2):
            t1, t2 = t2, t1
        res = {}
        for m1, c1 in t1.items():
            for m2, c2 in t2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                res[m] = (res.get(m, 0) + c1 * c2) % p
        return PolyMod(p, nv, {m: c for m, c in res.items() if c})

    def max_deg(self):
        return max((sum(m) for m in self.terms), default=0)

    def deg_in(self, vidx):
        return max((m[vidx] for m in self.terms), default=0)

    def coeff_in(self, vidx, k):
        res = {}
        for m, c in self.terms.items():
            if m[vidx] == k:
                m0 = list(m)
                m0[vidx] = 0
                res[tuple(m0)] = c
        return PolyMod(self.p, self.nvars, res)

    def to_str(self, vnames):
        if not self.terms:
            return "0"
        parts = []
        for m, c in self.terms.items():
            facs = [vnames[i] if e == 1 else f"{vnames[i]}^{e}" for i, e in enumerate(m) if e]
            if not facs:
                parts.append(str(c))
            elif c == 1:
                parts.append("*".join(facs))
            else:
                parts.append(f"{c}*" + "*".join(facs))
        return " + ".join(parts)


class PolyQ:
    __slots__ = ('nvars', 'terms')

    def __init__(self, nvars, terms=None):
        self.nvars = nvars
        self.terms = terms if terms is not None else {}

    @classmethod
    def const(cls, nvars, c):
        c = Fraction(c)
        return cls(nvars, {(0,) * nvars: c} if c else {})

    @classmethod
    def var(cls, nvars, idx):
        m = [0] * nvars
        m[idx] = 1
        return cls(nvars, {tuple(m): Fraction(1)})

    def __bool__(self):
        return bool(self.terms)

    def __add__(self, other):
        res = dict(self.terms)
        for m, c in other.terms.items():
            v = res.get(m, Fraction(0)) + c
            if v:
                res[m] = v
            else:
                res.pop(m, None)
        return PolyQ(self.nvars, res)

    def __sub__(self, other):
        res = dict(self.terms)
        for m, c in other.terms.items():
            v = res.get(m, Fraction(0)) - c
            if v:
                res[m] = v
            else:
                res.pop(m, None)
        return PolyQ(self.nvars, res)

    def scale(self, s):
        s = Fraction(s)
        if s == 0:
            return PolyQ(self.nvars, {})
        if s == 1:
            return PolyQ(self.nvars, dict(self.terms))
        return PolyQ(self.nvars, {m: c * s for m, c in self.terms.items()})

    def __mul__(self, other):
        nv = self.nvars
        if not self.terms or not other.terms:
            return PolyQ(nv, {})
        t1, t2 = self.terms, other.terms
        if len(t1) > len(t2):
            t1, t2 = t2, t1
        res = {}
        for m1, c1 in t1.items():
            for m2, c2 in t2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                res[m] = res.get(m, Fraction(0)) + c1 * c2
        return PolyQ(nv, {m: c for m, c in res.items() if c})

    def max_deg(self):
        return max((sum(m) for m in self.terms), default=0)

    def deg_in(self, vidx):
        return max((m[vidx] for m in self.terms), default=0)

    def coeff_in(self, vidx, k):
        res = {}
        for m, c in self.terms.items():
            if m[vidx] == k:
                m0 = list(m)
                m0[vidx] = 0
                res[tuple(m0)] = c
        return PolyQ(self.nvars, res)

    def primitive(self):
        if not self.terms:
            return self
        lcm_d = 1
        for c in self.terms.values():
            lcm_d = lcm_d * c.denominator // gcd(lcm_d, c.denominator)
        it = {m: int(c * lcm_d) for m, c in self.terms.items()}
        g = reduce(gcd, (abs(v) for v in it.values()))
        if g > 1:
            it = {m: v // g for m, v in it.items()}
        return PolyQ(self.nvars, {m: Fraction(v) for m, v in it.items()})

    def to_str(self, vnames):
        if not self.terms:
            return "0"
        lcm_d = 1
        for c in self.terms.values():
            lcm_d = lcm_d * c.denominator // gcd(lcm_d, c.denominator)
        it = {m: int(c * lcm_d) for m, c in self.terms.items()}
        g = reduce(gcd, (abs(v) for v in it.values()))
        if g > 1:
            it = {m: v // g for m, v in it.items()}
        parts = []
        for m, c in it.items():
            facs = [vnames[i] if e == 1 else f"{vnames[i]}^{e}" for i, e in enumerate(m) if e]
            if not facs:
                parts.append(str(c))
            elif c == 1:
                parts.append("*".join(facs))
            elif c == -1:
                parts.append("-" + "*".join(facs))
            else:
                parts.append(f"{c}*" + "*".join(facs))
        return " + ".join(parts).replace("+ -", "- ")


class FieldOps:
    def __init__(self, char):
        self.char = char

    def rat(self, num, den=1):
        if self.char == 0:
            return Fraction(num, den)
        return (num * pow(den % self.char, self.char - 2, self.char)) % self.char

    def inv(self, a):
        if self.char == 0:
            return Fraction(1, a)
        return pow(a % self.char, self.char - 2, self.char)

    def zero(self, nv):
        return PolyQ(nv) if self.char == 0 else PolyMod(self.char, nv)

    def const(self, nv, c):
        return PolyQ.const(nv, c) if self.char == 0 else PolyMod.const(self.char, nv, c)

    def var(self, nv, idx):
        return PolyQ.var(nv, idx) if self.char == 0 else PolyMod.var(self.char, nv, idx)

    def make(self, nv, terms):
        return PolyQ(nv, terms) if self.char == 0 else PolyMod(self.char, nv, terms)


def sub_poly(poly, vidx, repl, F):
    d = poly.deg_in(vidx)
    if d == 0:
        return poly
    res = F.zero(poly.nvars)
    pows = [F.const(poly.nvars, 1)]
    for _ in range(d):
        pows.append(pows[-1] * repl)
    for k in range(d + 1):
        ck = poly.coeff_in(vidx, k)
        if ck:
            res = res + ck * pows[k]
    return res


def sub_rat(poly, vidx, num, den, F):
    d = poly.deg_in(vidx)
    if d == 0:
        return poly
    nv = poly.nvars
    res = F.zero(nv)
    num_pows = [F.const(nv, 1)]
    den_pows = [F.const(nv, 1)]
    for _ in range(d):
        num_pows.append(num_pows[-1] * num)
        den_pows.append(den_pows[-1] * den)
    for k in range(d + 1):
        ck = poly.coeff_in(vidx, k)
        if ck:
            res = res + ck * num_pows[k] * den_pows[d - k]
    if F.char == 0:
        res = res.primitive()
    return res


def project_vars(poly, keep_indices, F):
    nv_new = len(keep_indices)
    terms = {}
    for m, c in poly.terms.items():
        m_new = tuple(m[i] for i in keep_indices)
        terms[m_new] = c
    return F.make(nv_new, terms)


def build_system(r3_val, mode, char=32003, include_p0_eqs=False, eq3_min_d=7, eq2_list=()):
    F = FieldOps(char)

    if mode == 'sing_A4':
        geom_vars = ['r2', 'r1', 'r0', 'n2', 'n1', 'g1', 'A4']
    elif mode == 'sing_g1':
        geom_vars = ['r2', 'r1', 'r0', 'n3', 'n1', 'g1', 'A4']
    else:
        geom_vars = ['r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'g1', 'A4']

    p1_vars = geom_vars + ['g0_tmp', 'n0_tmp']
    nv1 = len(p1_vars)
    idx1 = {n: i for i, n in enumerate(p1_vars)}
    Z1, O1 = F.zero(nv1), F.const(nv1, 1)
    V1 = {n: F.var(nv1, i) for n, i in idx1.items()}

    r3_1 = F.const(nv1, r3_val)
    r2_1, r1_1, r0_1 = V1['r2'], V1['r1'], V1['r0']
    if mode == 'sing_A4':
        n3_1 = r2_1 + F.const(nv1, F.rat(5 * r3_val * r3_val, 8))
    else:
        n3_1 = V1['n3']
    if mode == 'sing_g1':
        n2_1 = (
            r1_1
            + n3_1.scale(F.rat(3 * r3_val, 8))
            + r2_1.scale(F.rat(r3_val, 2))
            + F.const(nv1, F.rat(-15 * r3_val**3 - 96, 128))
        )
    else:
        n2_1 = V1['n2']
    n1_1, g1_1 = V1['n1'], V1['g1']
    g0_1, n0_1 = V1['g0_tmp'], V1['n0_tmp']

    n4_1 = F.const(nv1, F.rat(13 * r3_val, 8))
    g2_1 = (
        n3_1.scale(F.rat(-7, 3))
        + r2_1.scale(F.rat(11, 3))
        + F.const(nv1, F.rat(119 * r3_val * r3_val, 96))
    )

    def run_recurrence(nv, Z, O, r_c, gt_c, N_c, up_to_m, A4_poly=None, p0_poly=None):
        Ht_c = [Z] * 9
        for i in range(5):
            for j in range(5):
                Ht_c[i + j] = Ht_c[i + j] + r_c[i] * r_c[j]
        for i in range(6):
            Ht_c[i] = Ht_c[i] + N_c[i]
        rp_c = [r_c[k].scale(k) for k in range(1, 5)]
        Htp_c = [Ht_c[k].scale(k) for k in range(1, 9)]

        def mul_at(c1, c2, d):
            s = Z
            for i in range(max(0, d - len(c2) + 1), min(len(c1), d + 1)):
                if c1[i] and c2[d - i]:
                    s = s + c1[i] * c2[d - i]
            return s

        A = [None] * 14
        A[13] = O
        C = [None] * 23
        C[22] = O
        p_c = [None] * 19
        p_c[18] = O
        A2_c = [None] * 27
        A2_c[26] = O

        def eq3(d):
            t1 = Z
            for i in range(9):
                if 0 <= d - i <= 21 and Ht_c[i] and C[d - i + 1]:
                    t1 = t1 + (Ht_c[i] * C[d - i + 1]).scale(2 * (d - i + 1))
            t2 = Z
            for i in range(8):
                if 0 <= d - i <= 22 and Htp_c[i] and C[d - i]:
                    t2 = t2 + Htp_c[i] * C[d - i]
            t3 = Z
            for i in range(max(0, d - 16), min(14, d + 1)):
                if not A[i]:
                    continue
                j = d - i
                wj = Z
                for rb in range(5):
                    if 0 <= j - rb <= 12 and A[j - rb + 1] and r_c[rb]:
                        wj = wj + (A[j - rb + 1] * r_c[rb]).scale(j - rb + 1)
                for rb in range(4):
                    if 0 <= j - rb <= 13 and A[j - rb] and rp_c[rb]:
                        wj = wj - A[j - rb] * rp_c[rb]
                if wj:
                    t3 = t3 + (A[i] * wj).scale(4)
            return t1 - t2 - t3

        def eq2(d):
            c2 = Z
            for i in range(max(0, d - 22), min(23, d + 1)):
                if C[i] and C[d - i]:
                    c2 = c2 + C[i] * C[d - i]
            pa2 = Z
            for i in range(max(0, d - 26), min(19, d + 1)):
                if p_c[i] and A2_c[d - i]:
                    pa2 = pa2 + p_c[i] * A2_c[d - i]
            return c2 - pa2

        for m in range(1, min(9, up_to_m + 1)):
            A[13 - m] = Z
            C[22 - m] = Z
            p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(F.rat(18, 18 - m))
            A2_c[26 - m] = mul_at(A, A, 26 - m)
            b1, b2 = eq2(44 - m), eq3(29 - m)
            a11 = F.rat(-18, 18 - m) - 2
            a12 = 2
            a21 = -4 * (18 - m)
            a22 = 36 - 2 * m
            idet = F.rat(1, 4 * (9 - m))
            A[13 - m] = (b1.scale(-a22) + b2.scale(a12)).scale(idet)
            C[22 - m] = (b2.scale(-a11) + b1.scale(a21)).scale(idet)
            p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(F.rat(18, 18 - m))
            A2_c[26 - m] = mul_at(A, A, 26 - m)

        elim9 = None
        if up_to_m >= 9:
            A[4] = A4_poly
            C[13] = Z
            p_c[9] = mul_at(gt_c, A, 8).scale(2)
            A2_c[17] = mul_at(A, A, 17)
            b1_9, b2_9 = eq2(35), eq3(20)
            elim9 = b1_9.scale(9) - b2_9
            C[13] = b1_9.scale(F.rat(-1, 2))

        for m in range(10, min(14, up_to_m + 1)):
            A[13 - m] = Z
            C[22 - m] = Z
            p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(F.rat(18, 18 - m))
            A2_c[26 - m] = mul_at(A, A, 26 - m)
            b1, b2 = eq2(44 - m), eq3(29 - m)
            a11 = F.rat(-18, 18 - m) - 2
            a12 = 2
            a21 = -4 * (18 - m)
            a22 = 36 - 2 * m
            idet = F.rat(1, 4 * (9 - m))
            A[13 - m] = (b1.scale(-a22) + b2.scale(a12)).scale(idet)
            C[22 - m] = (b2.scale(-a11) + b1.scale(a21)).scale(idet)
            p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(F.rat(18, 18 - m))
            A2_c[26 - m] = mul_at(A, A, 26 - m)

        eq3_out = {}
        if up_to_m >= 14:
            for m in range(14, 18):
                p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(F.rat(18, 18 - m))
                A2_c[26 - m] = mul_at(A, A, 26 - m)
                C[22 - m] = Z
                C[22 - m] = eq2(44 - m).scale(F.rat(-1, 2))
                eq3_out[29 - m] = eq3(29 - m)
            p_c[0] = p0_poly if p0_poly is not None else Z
            A2_c[8] = mul_at(A, A, 8)
            C[4] = Z
            C[4] = eq2(26).scale(F.rat(-1, 2))
            for m in range(19, 23):
                A2_c[26 - m] = mul_at(A, A, 26 - m)
                C[22 - m] = Z
                C[22 - m] = eq2(44 - m).scale(F.rat(-1, 2))
            for d in range(3, -1, -1):
                A2_c[d] = mul_at(A, A, d)

        return A, C, p_c, A2_c, elim9, eq3_out, eq3, eq2, mul_at

    def smul(s1, s2, dm, z):
        res = [z] * (dm + 1)
        for i in range(min(len(s1), dm + 1)):
            if not s1[i]:
                continue
            for j in range(min(len(s2), dm + 1 - i)):
                if not s2[j]:
                    continue
                res[i + j] = res[i + j] + s1[i] * s2[j]
        return res

    def pser(alpha, dm, Qs, z, o):
        res = [z] * (dm + 1)
        res[0] = o
        qp = [z] * (dm + 1)
        qp[0] = o
        b = F.rat(1)
        for j in range(1, dm + 1):
            b = b * (alpha - (j - 1)) * F.inv(j)
            if char:
                b %= char
            qp = smul(qp, Qs, dm, z)
            for k in range(dm + 1):
                if qp[k]:
                    res[k] = res[k] + qp[k].scale(b)
        return res

    gt1 = [g0_1, g1_1, g2_1, Z1, O1]
    r1_c = [r0_1, r1_1, r2_1, r3_1, O1]
    N1 = [n0_1, n1_1, n2_1, n3_1, n4_1, O1, Z1, Z1, Z1]
    _, _, p_c1, _, _, _, _, _, mul1 = run_recurrence(nv1, Z1, O1, r1_c, gt1, N1, up_to_m=8)
    gr1 = [mul1(gt1, r1_c, d) for d in range(9)]
    P_gr1 = [gr1[8 - j] for j in range(9)]
    Q1 = [Z1] + [p_c1[18 - j] for j in range(1, 9)]
    s2 = smul(P_gr1, pser(F.rat(-2, 18), 7, Q1, Z1, O1), 7, Z1)[7]
    ig0, in0 = idx1['g0_tmp'], idx1['n0_tmp']
    c_g0 = F.rat(-129, 110)
    m_g0 = tuple(1 if i == ig0 else 0 for i in range(nv1))
    assert s2.terms.get(m_g0, 0) == c_g0
    inv_cg0 = -F.inv(c_g0)
    if char:
        inv_cg0 %= char
    g0_sol1 = F.make(nv1, {m: (c * inv_cg0) % char if char else c * inv_cg0 for m, c in s2.terms.items() if m != m_g0})

    s1 = smul(P_gr1, pser(F.rat(-1, 18), 8, Q1, Z1, O1), 8, Z1)[8]
    s1_sub = sub_poly(s1, ig0, g0_sol1, F)
    c_n0 = F.rat(-11, 5)
    m_n0 = tuple(1 if i == in0 else 0 for i in range(nv1))
    assert s1_sub.terms.get(m_n0, 0) == c_n0
    inv_cn0 = -F.inv(c_n0)
    if char:
        inv_cn0 %= char
    n0_sol1 = F.make(nv1, {m: (c * inv_cn0) % char if char else c * inv_cn0 for m, c in s1_sub.terms.items() if m != m_n0})

    p2_vars = geom_vars + (['p0_tmp'] if include_p0_eqs else [])
    nv2 = len(p2_vars)
    idx2 = {n: i for i, n in enumerate(p2_vars)}
    Z2, O2 = F.zero(nv2), F.const(nv2, 1)
    V2 = {n: F.var(nv2, i) for n, i in idx2.items()}

    def lift2(poly):
        ng = len(geom_vars)
        if include_p0_eqs:
            return F.make(nv2, {m[:ng] + (0,): c for m, c in poly.terms.items()})
        return F.make(nv2, {m[:ng]: c for m, c in poly.terms.items()})

    g0_s, n0_s = lift2(g0_sol1), lift2(n0_sol1)
    r3_2 = F.const(nv2, r3_val)
    r2_2, r1_2, r0_2 = V2['r2'], V2['r1'], V2['r0']
    if mode == 'sing_A4':
        n3_2 = r2_2 + F.const(nv2, F.rat(5 * r3_val * r3_val, 8))
    else:
        n3_2 = V2['n3']
    if mode == 'sing_g1':
        n2_2 = (
            r1_2
            + n3_2.scale(F.rat(3 * r3_val, 8))
            + r2_2.scale(F.rat(r3_val, 2))
            + F.const(nv2, F.rat(-15 * r3_val**3 - 96, 128))
        )
    else:
        n2_2 = V2['n2']
    n1_2, g1_2, A4_2 = V2['n1'], V2['g1'], V2['A4']
    n4_2 = F.const(nv2, F.rat(13 * r3_val, 8))
    g2_2 = (
        n3_2.scale(F.rat(-7, 3))
        + r2_2.scale(F.rat(11, 3))
        + F.const(nv2, F.rat(119 * r3_val * r3_val, 96))
    )
    gt2 = [g0_s, g1_2, g2_2, Z2, O2]
    r2_c = [r0_2, r1_2, r2_2, r3_2, O2]
    N2 = [n0_s, n1_2, n2_2, n3_2, n4_2, O2, Z2, Z2, Z2]
    p0_v = V2['p0_tmp'] if include_p0_eqs else Z2

    A, C, p_c, A2_c, elim9, eq3_out, eq3_fn, eq2_fn, mul2 = run_recurrence(
        nv2, Z2, O2, r2_c, gt2, N2, up_to_m=22, A4_poly=A4_2, p0_poly=p0_v
    )

    gr2 = [mul2(gt2, r2_c, d) for d in range(9)]
    P_gr2 = [gr2[8 - j] for j in range(9)] + [Z2, Z2]
    Q2 = [Z2] + [p_c[18 - j] for j in range(1, 11)]
    term_res = smul(P_gr2, pser(F.rat(1, 18), 10, Q2, Z2, O2), 10, Z2)[10]

    eq_map = {'elim9': elim9}
    for d in [15, 14, 13, 12]:
        eq_map[f'eq3({d})'] = eq3_out[d]
    for d in [11, 10, 9]:
        eq_map[f'eq3({d})'] = eq3_fn(d)

    if include_p0_eqs:
        ip0 = nv2 - 1
        e8 = eq3_fn(8)
        c_p0 = F.rat(-12, 5)
        m_p0 = tuple(1 if i == ip0 else 0 for i in range(nv2))
        assert e8.terms.get(m_p0, 0) == c_p0
        inv_cp0 = -F.inv(c_p0)
        if char:
            inv_cp0 %= char
        p0_sol = F.make(nv2, {m: (c * inv_cp0) % char if char else c * inv_cp0 for m, c in e8.terms.items() if m != m_p0})
        for d in range(7, eq3_min_d - 1, -1):
            eq_map[f'eq3({d})'] = sub_poly(eq3_fn(d), ip0, p0_sol, F)
        for d in eq2_list:
            eq_map[f'eq2({d})'] = sub_poly(eq2_fn(d), ip0, p0_sol, F)
        keep_g = list(range(len(geom_vars)))
        eq_map = {k: project_vars(v, keep_g, F) for k, v in eq_map.items()}
        term_res = project_vars(term_res, keep_g, F)
    else:
        if r3_val == 0:
            eq_map['eq3(7)'] = eq3_fn(7)

    cur_vars = list(geom_vars)
    iA4 = cur_vars.index('A4')
    ig1 = cur_vars.index('g1')

    if mode == 'elim8_A4':
        e15 = eq_map.pop('eq3(15)')
        P_A4 = e15.coeff_in(iA4, 1)
        Q_A4 = e15.coeff_in(iA4, 0)
        assert e15.deg_in(iA4) == 1
        num_A4 = Q_A4.scale(-1)
        eqs_list = [(k, sub_rat(poly, iA4, num_A4, P_A4, F)) for k, poly in eq_map.items()]
        sat_poly = term_res * P_A4
        keep = [i for i, v in enumerate(cur_vars) if v != 'A4']
        out_vars = [cur_vars[i] for i in keep] + ['z_sat']
        eqs_proj = [project_vars(p, keep, F) for _, p in eqs_list]
        sat_proj = project_vars(sat_poly, keep, F)

    elif mode == 'elim7':
        e15 = eq_map.pop('eq3(15)')
        P_A4 = e15.coeff_in(iA4, 1)
        Q_A4 = e15.coeff_in(iA4, 0)
        assert e15.deg_in(iA4) == 1
        num_A4 = Q_A4.scale(-1)
        e9 = eq_map.pop('elim9')
        P_g1 = e9.coeff_in(ig1, 1)
        Q_g1 = e9.coeff_in(ig1, 0)
        assert e9.deg_in(ig1) == 1 and e9.deg_in(iA4) == 0
        num_g1 = Q_g1.scale(-1)

        eqs_list = []
        for k, poly in eq_map.items():
            p1 = sub_rat(poly, iA4, num_A4, P_A4, F)
            p2 = sub_rat(p1, ig1, num_g1, P_g1, F)
            eqs_list.append((k, p2))
        term_res_7 = sub_rat(term_res, ig1, num_g1, P_g1, F)
        sat_poly = term_res_7 * P_A4 * P_g1
        keep = [i for i, v in enumerate(cur_vars) if v not in ('A4', 'g1')]
        out_vars = [cur_vars[i] for i in keep] + ['z_sat']
        eqs_proj = [project_vars(p, keep, F) for _, p in eqs_list]
        sat_proj = project_vars(sat_poly, keep, F)

    else:
        out_vars = cur_vars + ['z_sat']
        eqs_proj = [p for p in eq_map.values() if p]
        sat_proj = term_res

    nv_out = len(out_vars)
    O_out = F.const(nv_out, 1)
    z_var = F.var(nv_out, nv_out - 1)
    final_eqs = []
    for p in eqs_proj:
        if not p:
            continue
        lifted = F.make(nv_out, {m + (0,): c for m, c in p.terms.items()})
        if char == 0:
            lifted = lifted.primitive()
        final_eqs.append(lifted)
    sat_lifted = F.make(nv_out, {m + (0,): c for m, c in sat_proj.terms.items()})
    if char == 0:
        sat_lifted = sat_lifted.primitive()
    final_eqs.append(z_var * sat_lifted - O_out)
    return out_vars, final_eqs


def run_msolve_case(label, r3_val, mode, char, include_p0_eqs, eq3_min_d, eq2_list, threads, timeout_s):
    t0 = time.monotonic()
    vnames, eqs = build_system(r3_val, mode, char=char, include_p0_eqs=include_p0_eqs, eq3_min_d=eq3_min_d, eq2_list=eq2_list)
    dt_build = time.monotonic() - t0
    inp = f"/tmp/{label}.ms"
    out = f"/tmp/{label}.out"
    with open(inp, "w") as f:
        f.write(", ".join(vnames) + "\n")
        f.write(f"{char}\n")
        for i, e in enumerate(eqs):
            f.write(e.to_str(vnames) + (",\n" if i < len(eqs) - 1 else "\n"))
    sz = os.path.getsize(inp)
    max_deg = max((e.max_deg() for e in eqs), default=0)
    tot_terms = sum(len(e.terms) for e in eqs)
    print(f"[{label}] built in {dt_build:.2f}s | vars={len(vnames)} ({','.join(vnames)}) | eqs={len(eqs)} | char={char} | max_deg={max_deg} | terms={tot_terms} | file={sz} bytes", flush=True)
    t1 = time.monotonic()
    try:
        proc = subprocess.run(
            ["msolve", "-t", str(threads), "-f", inp, "-o", out],
            capture_output=True, text=True, timeout=timeout_s
        )
        dt = time.monotonic() - t1
        res = open(out).read().strip() if os.path.exists(out) else "(no output)"
        print(f"[{label}] DONE in {dt:.2f}s (rc={proc.returncode}) -> {res[:400]}", flush=True)
        if proc.stderr.strip():
            print(f"[{label}] STDERR: {proc.stderr.strip()[:300]}", flush=True)
        return res
    except subprocess.TimeoutExpired:
        print(f"[{label}] TIMEOUT after {timeout_s}s", flush=True)
        return "TIMEOUT"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--case", required=True)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=1500)
    args = ap.parse_args()

    c = args.case
    if c == "r3_0_sing_branches":
        run_msolve_case("r3_0_sing_A4_GF32003", 0, "sing_A4", 32003, False, 7, (), args.threads, 300)
        run_msolve_case("r3_0_sing_A4_Q",       0, "sing_A4", 0,     False, 7, (), args.threads, args.timeout)
        run_msolve_case("r3_0_sing_g1_GF32003", 0, "sing_g1", 32003, False, 7, (), args.threads, 300)
        run_msolve_case("r3_0_sing_g1_Q",       0, "sing_g1", 0,     False, 7, (), args.threads, args.timeout)
    elif c == "r3_1_sing_branches":
        run_msolve_case("r3_1_sing_A4_GF32003", 1, "sing_A4", 32003, True, 7, (), args.threads, 600)
        run_msolve_case("r3_1_sing_A4_Q",       1, "sing_A4", 0,     True, 7, (), args.threads, args.timeout)
        run_msolve_case("r3_1_sing_g1_GF32003", 1, "sing_g1", 32003, True, 7, (), args.threads, 600)
        run_msolve_case("r3_1_sing_g1_Q",       1, "sing_g1", 0,     True, 7, (), args.threads, args.timeout)
    elif c == "r3_0_elim7_gf":
        run_msolve_case("r3_0_elim7_p0free_GF32003", 0, "elim7", 32003, False, 7, (), args.threads, args.timeout)
    elif c == "r3_0_elim8_A4_gf":
        run_msolve_case("r3_0_elim8_A4_p0free_GF32003", 0, "elim8_A4", 32003, False, 7, (), args.threads, args.timeout)
    elif c == "r3_0_elim7_Q":
        run_msolve_case("r3_0_elim7_p0free_Q", 0, "elim7", 0, False, 7, (), args.threads, args.timeout)
    elif c == "r3_0_elim8_A4_Q":
        run_msolve_case("r3_0_elim8_A4_p0free_Q", 0, "elim8_A4", 0, False, 7, (), args.threads, args.timeout)
    elif c == "r3_1_elim7_gf":
        run_msolve_case("r3_1_elim7_eq3_7_GF32003", 1, "elim7", 32003, True, 7, (), args.threads, args.timeout)
    elif c == "r3_1_elim8_A4_gf":
        run_msolve_case("r3_1_elim8_A4_eq3_7_GF32003", 1, "elim8_A4", 32003, True, 7, (), args.threads, args.timeout)
    elif c == "r3_1_elim8_A4_Q":
        run_msolve_case("r3_1_elim8_A4_eq3_7_Q", 1, "elim8_A4", 0, True, 7, (), args.threads, args.timeout)
    elif c == "r3_1_elim7_Q":
        run_msolve_case("r3_1_elim7_eq3_7_Q", 1, "elim7", 0, True, 7, (), args.threads, args.timeout)
    else:
        raise ValueError(f"Unknown case: {c}")


if __name__ == "__main__":
    main()
