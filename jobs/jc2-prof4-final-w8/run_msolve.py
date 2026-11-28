#!/usr/bin/env python3
"""
Fast msolve runner for JC2 Profile IV (deg g = 4) with p0 eliminated from eq3(8)
(constant coeff -12/5 for all r3) and terminal residue saturation z_res*term_res - 1 = 0.
"""
import os, subprocess, sys, time
from fractions import Fraction
from math import gcd
from functools import reduce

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
            if v: res[m] = v
            else: res.pop(m, None)
        return PolyMod(p, self.nvars, res)

    def __sub__(self, other):
        p = self.p
        res = dict(self.terms)
        for m, c in other.terms.items():
            v = (res.get(m, 0) - c) % p
            if v: res[m] = v
            else: res.pop(m, None)
        return PolyMod(p, self.nvars, res)

    def scale(self, s):
        p = self.p
        s %= p
        if s == 0: return PolyMod(p, self.nvars, {})
        if s == 1: return PolyMod(p, self.nvars, dict(self.terms))
        return PolyMod(p, self.nvars, {m: (c * s) % p for m, c in self.terms.items()})

    def __mul__(self, other):
        p = self.p
        nv = self.nvars
        if not self.terms or not other.terms:
            return PolyMod(p, nv, {})
        t1, t2 = self.terms, other.terms
        if len(t1) > len(t2): t1, t2 = t2, t1
        res = {}
        for m1, c1 in t1.items():
            for m2, c2 in t2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                res[m] = (res.get(m, 0) + c1 * c2) % p
        return PolyMod(p, nv, {m: c for m, c in res.items() if c})

    def to_str(self, vnames):
        if not self.terms:
            return "0"
        parts = []
        for m, c in self.terms.items():
            facs = []
            for idx, e in enumerate(m):
                if e == 1: facs.append(vnames[idx])
                elif e > 1: facs.append(f"{vnames[idx]}^{e}")
            if not facs: parts.append(str(c))
            elif c == 1: parts.append("*".join(facs))
            else: parts.append(f"{c}*" + "*".join(facs))
        return " + ".join(parts)

class PolyQ:
    """Exact multivariate polynomial over Q."""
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
            if v: res[m] = v
            else: res.pop(m, None)
        return PolyQ(self.nvars, res)

    def __sub__(self, other):
        res = dict(self.terms)
        for m, c in other.terms.items():
            v = res.get(m, Fraction(0)) - c
            if v: res[m] = v
            else: res.pop(m, None)
        return PolyQ(self.nvars, res)

    def scale(self, s):
        s = Fraction(s)
        if s == 0: return PolyQ(self.nvars, {})
        if s == 1: return PolyQ(self.nvars, dict(self.terms))
        return PolyQ(self.nvars, {m: c * s for m, c in self.terms.items()})

    def __mul__(self, other):
        nv = self.nvars
        if not self.terms or not other.terms:
            return PolyQ(nv, {})
        t1, t2 = self.terms, other.terms
        if len(t1) > len(t2): t1, t2 = t2, t1
        res = {}
        for m1, c1 in t1.items():
            for m2, c2 in t2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                res[m] = res.get(m, Fraction(0)) + c1 * c2
        return PolyQ(nv, {m: c for m, c in res.items() if c})

    def to_int_str(self, vnames):
        if not self.terms:
            return "0"
        lcm_d = 1
        for c in self.terms.values():
            lcm_d = lcm_d * c.denominator // gcd(lcm_d, c.denominator)
        int_terms = {m: int(c * lcm_d) for m, c in self.terms.items()}
        g = reduce(gcd, (abs(v) for v in int_terms.values()))
        if g > 1:
            int_terms = {m: v // g for m, v in int_terms.items()}
        parts = []
        for m, c in int_terms.items():
            facs = []
            for idx, e in enumerate(m):
                if e == 1: facs.append(vnames[idx])
                elif e > 1: facs.append(f"{vnames[idx]}^{e}")
            if not facs:
                parts.append(str(c))
            elif c == 1:
                parts.append("*".join(facs))
            elif c == -1:
                parts.append("-" + "*".join(facs))
            else:
                parts.append(f"{c}*" + "*".join(facs))
        return " + ".join(parts).replace("+ -", "- ")

def inv(a, p):
    return pow(a % p, p - 2, p)

def build_case_modp(p, subs=None, eq3_min_d=5, include_p0_elim=True):
    """
    Build deg g = 4 system mod p with g0, n0 eliminated from [X^2]B, [X^1]B,
    and optionally p0 eliminated from eq3(8) (exact constant coeff -12/5).
    subs: dict mapping var name -> int value (e.g. {'r3': 0} or {'r3': 1}).
    """
    subs = subs or {}
    base_vars = [v for v in ['r3', 'r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'g1', 'A4', 'z_res'] if v not in subs]
    full_names = base_vars + ['g0_tmp', 'n0_tmp']
    nv = len(full_names)
    idx = {name: i for i, name in enumerate(full_names)}
    ZERO = PolyMod(p, nv)
    ONE = PolyMod.const(p, nv, 1)
    V = {name: PolyMod.var(p, nv, i) for name, i in idx.items()}
    def getv(name):
        if name in subs:
            return PolyMod.const(p, nv, subs[name])
        return V[name]

    r3, r2, r1, r0 = getv('r3'), getv('r2'), getv('r1'), getv('r0')
    n3, n2, n1 = getv('n3'), getv('n2'), getv('n1')
    g1, A4 = getv('g1'), getv('A4')
    g0_v, n0_v = V['g0_tmp'], V['n0_tmp']

    n4 = r3.scale(13 * inv(8, p))
    g2 = n3.scale((-7 * inv(3, p)) % p) + r2.scale(11 * inv(3, p)) + (r3 * r3).scale(119 * inv(96, p))
    gt_c = [g0_v, g1, g2, ZERO, ONE]
    r_c = [r0, r1, r2, r3, ONE]
    N_c = [n0_v, n1, n2, n3, n4, ONE, ZERO, ZERO, ZERO]
    Ht_c = [ZERO] * 9
    for i in range(5):
        for j in range(5):
            Ht_c[i + j] = Ht_c[i + j] + r_c[i] * r_c[j]
    for i in range(6):
        Ht_c[i] = Ht_c[i] + N_c[i]
    rp_c = [r_c[k].scale(k) for k in range(1, 5)]
    Htp_c = [Ht_c[k].scale(k) for k in range(1, 9)]

    def mul_at(cs1, cs2, d):
        s = ZERO
        for i in range(max(0, d - len(cs2) + 1), min(len(cs1), d + 1)):
            c1, c2 = cs1[i], cs2[d - i]
            if c1 and c2: s = s + c1 * c2
        return s

    A = [None] * 14; A[13] = ONE
    C = [None] * 23; C[22] = ONE
    p_c = [None] * 19; p_c[18] = ONE
    A2_c = [None] * 27; A2_c[26] = ONE

    def eval_eq3(d):
        t1 = ZERO
        for i in range(9):
            if 0 <= d - i <= 21 and Ht_c[i] and C[d - i + 1]:
                t1 = t1 + (Ht_c[i] * C[d - i + 1]).scale(2 * (d - i + 1))
        t2 = ZERO
        for i in range(8):
            if 0 <= d - i <= 22 and Htp_c[i] and C[d - i]:
                t2 = t2 + Htp_c[i] * C[d - i]
        t3 = ZERO
        for i in range(max(0, d - 16), min(14, d + 1)):
            if not A[i]: continue
            j = d - i; wj = ZERO
            for rb in range(5):
                if 0 <= j - rb <= 12 and A[j - rb + 1] and r_c[rb]:
                    wj = wj + (A[j - rb + 1] * r_c[rb]).scale(j - rb + 1)
            for rb in range(4):
                if 0 <= j - rb <= 13 and A[j - rb] and rp_c[rb]:
                    wj = wj - A[j - rb] * rp_c[rb]
            if wj: t3 = t3 + (A[i] * wj).scale(4)
        return t1 - t2 - t3

    def eval_eq2(d):
        c2 = ZERO
        for i in range(max(0, d - 22), min(23, d + 1)):
            if C[i] and C[d - i]: c2 = c2 + C[i] * C[d - i]
        pa2 = ZERO
        for i in range(max(0, d - 26), min(19, d + 1)):
            if p_c[i] and A2_c[d - i]: pa2 = pa2 + p_c[i] * A2_c[d - i]
        return c2 - pa2

    for m in range(1, 9):
        A[13 - m] = ZERO; C[22 - m] = ZERO
        p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        b1, b2 = eval_eq2(44 - m), eval_eq3(29 - m)
        a11 = (-18 * inv(18 - m, p) - 2) % p; a12 = 2
        a21 = (-4 * (18 - m)) % p; a22 = (36 - 2 * m) % p; idet = inv(4 * (9 - m), p)
        A[13 - m] = (b1.scale((-a22) % p) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale((-a11) % p) + b1.scale(a21)).scale(idet)
        p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul_at(A, A, 26 - m)

    gr_c = [mul_at(gt_c, r_c, d) for d in range(9)]
    P_gr = [gr_c[8 - j] for j in range(9)]
    Q = [ZERO] + [p_c[18 - j] for j in range(1, 9)]

    def series_mul(s1, s2, deg_max, z):
        res = [z] * (deg_max + 1)
        for i in range(min(len(s1), deg_max + 1)):
            if not s1[i]: continue
            for j in range(min(len(s2), deg_max + 1 - i)):
                if not s2[j]: continue
                res[i + j] = res[i + j] + s1[i] * s2[j]
        return res

    def pow_series(alpha, deg_max, Qs, z, o):
        res = [z] * (deg_max + 1); res[0] = o
        qpow = [z] * (deg_max + 1); qpow[0] = o
        binom = 1
        for j in range(1, deg_max + 1):
            binom = (binom * (alpha - (j - 1)) * inv(j, p)) % p
            qpow = series_mul(qpow, Qs, deg_max, z)
            for k in range(deg_max + 1):
                if qpow[k]: res[k] = res[k] + qpow[k].scale(binom)
        return res

    s2 = series_mul(P_gr, pow_series((-2 * inv(18, p)) % p, 7, Q, ZERO, ONE), 7, ZERO)[7]
    ig0, in0 = idx['g0_tmp'], idx['n0_tmp']
    c_g0 = (-129 * inv(110, p)) % p
    m_g0 = tuple(1 if i == ig0 else 0 for i in range(nv))
    assert s2.terms.get(m_g0, 0) == c_g0
    g0_sol = PolyMod(p, nv, {m: (-c * inv(c_g0, p)) % p for m, c in s2.terms.items() if m != m_g0})

    s1 = series_mul(P_gr, pow_series((-1 * inv(18, p)) % p, 8, Q, ZERO, ONE), 8, ZERO)[8]
    def sub_linear(poly, vidx, repl):
        res = ZERO
        for m, c in poly.terms.items():
            e = m[vidx]
            if e == 0:
                res = res + PolyMod(p, nv, {m: c})
            else:
                m0 = list(m); m0[vidx] = 0
                term = PolyMod(p, nv, {tuple(m0): c})
                for _ in range(e): term = term * repl
                res = res + term
        return res

    s1_sub = sub_linear(s1, ig0, g0_sol)
    c_n0 = (-11 * inv(5, p)) % p
    m_n0 = tuple(1 if i == in0 else 0 for i in range(nv))
    assert s1_sub.terms.get(m_n0, 0) == c_n0
    n0_sol = PolyMod(p, nv, {m: (-c * inv(c_n0, p)) % p for m, c in s1_sub.terms.items() if m != m_n0})

    # Rebuild in base_vars + ['p0_tmp'] if include_p0_elim else base_vars
    ring_vars = base_vars + (['p0_tmp'] if include_p0_elim else [])
    nv2 = len(ring_vars)
    def lift(poly):
        if include_p0_elim:
            return PolyMod(p, nv2, {m[:len(base_vars)] + (0,): c for m, c in poly.terms.items()})
        return PolyMod(p, nv2, {m[:nv2]: c for m, c in poly.terms.items()})

    g0_s, n0_s = lift(g0_sol), lift(n0_sol)
    ZERO2 = PolyMod(p, nv2); ONE2 = PolyMod.const(p, nv2, 1)
    V2 = {name: PolyMod.var(p, nv2, i) for i, name in enumerate(ring_vars)}
    def getv2(name):
        if name in subs: return PolyMod.const(p, nv2, subs[name])
        return V2[name]

    r3, r2, r1, r0 = getv2('r3'), getv2('r2'), getv2('r1'), getv2('r0')
    n3, n2, n1 = getv2('n3'), getv2('n2'), getv2('n1')
    g1, A4, z_res = getv2('g1'), getv2('A4'), getv2('z_res')
    n4 = r3.scale(13 * inv(8, p))
    g2 = n3.scale((-7 * inv(3, p)) % p) + r2.scale(11 * inv(3, p)) + (r3 * r3).scale(119 * inv(96, p))
    gt_c = [g0_s, g1, g2, ZERO2, ONE2]
    r_c = [r0, r1, r2, r3, ONE2]
    N_c = [n0_s, n1, n2, n3, n4, ONE2, ZERO2, ZERO2, ZERO2]
    Ht_c = [ZERO2] * 9
    for i in range(5):
        for j in range(5):
            Ht_c[i + j] = Ht_c[i + j] + r_c[i] * r_c[j]
    for i in range(6):
        Ht_c[i] = Ht_c[i] + N_c[i]
    rp_c = [r_c[k].scale(k) for k in range(1, 5)]
    Htp_c = [Ht_c[k].scale(k) for k in range(1, 9)]

    def mul2(cs1, cs2, d):
        s = ZERO2
        for i in range(max(0, d - len(cs2) + 1), min(len(cs1), d + 1)):
            c1, c2 = cs1[i], cs2[d - i]
            if c1 and c2: s = s + c1 * c2
        return s

    A = [None] * 14; A[13] = ONE2
    C = [None] * 23; C[22] = ONE2
    p_c = [None] * 19; p_c[18] = ONE2
    A2_c = [None] * 27; A2_c[26] = ONE2

    def eq3(d):
        t1 = ZERO2
        for i in range(9):
            if 0 <= d - i <= 21 and Ht_c[i] and C[d - i + 1]:
                t1 = t1 + (Ht_c[i] * C[d - i + 1]).scale(2 * (d - i + 1))
        t2 = ZERO2
        for i in range(8):
            if 0 <= d - i <= 22 and Htp_c[i] and C[d - i]:
                t2 = t2 + Htp_c[i] * C[d - i]
        t3 = ZERO2
        for i in range(max(0, d - 16), min(14, d + 1)):
            if not A[i]: continue
            j = d - i; wj = ZERO2
            for rb in range(5):
                if 0 <= j - rb <= 12 and A[j - rb + 1] and r_c[rb]:
                    wj = wj + (A[j - rb + 1] * r_c[rb]).scale(j - rb + 1)
            for rb in range(4):
                if 0 <= j - rb <= 13 and A[j - rb] and rp_c[rb]:
                    wj = wj - A[j - rb] * rp_c[rb]
            if wj: t3 = t3 + (A[i] * wj).scale(4)
        return t1 - t2 - t3

    def eq2(d):
        c2 = ZERO2
        for i in range(max(0, d - 22), min(23, d + 1)):
            if C[i] and C[d - i]: c2 = c2 + C[i] * C[d - i]
        pa2 = ZERO2
        for i in range(max(0, d - 26), min(19, d + 1)):
            if p_c[i] and A2_c[d - i]: pa2 = pa2 + p_c[i] * A2_c[d - i]
        return c2 - pa2

    for m in range(1, 9):
        A[13 - m] = ZERO2; C[22 - m] = ZERO2
        p_c[18 - m] = mul2(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul2(A, A, 26 - m)
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11 = (-18 * inv(18 - m, p) - 2) % p; a12 = 2
        a21 = (-4 * (18 - m)) % p; a22 = (36 - 2 * m) % p; idet = inv(4 * (9 - m), p)
        A[13 - m] = (b1.scale((-a22) % p) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale((-a11) % p) + b1.scale(a21)).scale(idet)
        p_c[18 - m] = mul2(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul2(A, A, 26 - m)

    A[4] = A4; C[13] = ZERO2
    p_c[9] = mul2(gt_c, A, 8).scale(2)
    A2_c[17] = mul2(A, A, 17)
    b1_9, b2_9 = eq2(35), eq3(20)
    elim9 = b1_9.scale(9) - b2_9
    C[13] = b1_9.scale((-inv(2, p)) % p)

    for m in range(10, 14):
        A[13 - m] = ZERO2; C[22 - m] = ZERO2
        p_c[18 - m] = mul2(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul2(A, A, 26 - m)
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11 = (-18 * inv(18 - m, p) - 2) % p; a12 = 2
        a21 = (-4 * (18 - m)) % p; a22 = (36 - 2 * m) % p; idet = inv(4 * (9 - m), p)
        A[13 - m] = (b1.scale((-a22) % p) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale((-a11) % p) + b1.scale(a21)).scale(idet)
        p_c[18 - m] = mul2(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul2(A, A, 26 - m)

    # Terminal residue: [w^10](P_gr(w) * (1 + Q(w))^{1/18})
    gr_c2 = [mul2(gt_c, r_c, d) for d in range(9)]
    P_gr2 = [gr_c2[8 - j] for j in range(9)] + [ZERO2, ZERO2]
    Q2 = [ZERO2] + [p_c[18 - j] for j in range(1, 11)]
    term_res = series_mul(P_gr2, pow_series(inv(18, p), 10, Q2, ZERO2, ONE2), 10, ZERO2)[10]

    eqs = [elim9, z_res * term_res - ONE2]
    for m in range(14, 18):
        p_c[18 - m] = mul2(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul2(A, A, 26 - m)
        C[22 - m] = ZERO2
        C[22 - m] = eq2(44 - m).scale((-inv(2, p)) % p)
        eqs.append(eq3(29 - m))

    # Set p_c[0] = p0_tmp (or 0 if not include_p0_elim, since eq3(11..9) and r3=0 eq3(7) are p0-free)
    p_c[0] = V2['p0_tmp'] if include_p0_elim else ZERO2
    A2_c[8] = mul2(A, A, 8)
    C[4] = ZERO2; C[4] = eq2(26).scale((-inv(2, p)) % p)
    for m in range(19, 23):
        A2_c[26 - m] = mul2(A, A, 26 - m)
        C[22 - m] = ZERO2; C[22 - m] = eq2(44 - m).scale((-inv(2, p)) % p)
    for d in range(3, -1, -1):
        A2_c[d] = mul2(A, A, d)

    # eq3(11), eq3(10), eq3(9) are ALWAYS p0-free
    for d in [11, 10, 9]:
        eqs.append(eq3(d))

    if include_p0_elim:
        ip0 = nv2 - 1
        e8 = eq3(8)
        c_p0 = (-12 * inv(5, p)) % p
        m_p0 = tuple(1 if i == ip0 else 0 for i in range(nv2))
        assert e8.terms.get(m_p0, 0) == c_p0, f"Unexpected p0 coeff: {e8.terms.get(m_p0, 0)}"
        p0_sol = PolyMod(p, nv2, {m: (-c * inv(c_p0, p)) % p for m, c in e8.terms.items() if m != m_p0})
        def sub_p0(poly):
            res = ZERO2
            for m, c in poly.terms.items():
                e = m[ip0]
                if e == 0:
                    res = res + PolyMod(p, nv2, {m: c})
                else:
                    m0 = list(m); m0[ip0] = 0
                    term = PolyMod(p, nv2, {tuple(m0): c})
                    for _ in range(e): term = term * p0_sol
                    res = res + term
            return res
        for d in range(7, eq3_min_d - 1, -1):
            eqs.append(sub_p0(eq3(d)))
        # Drop p0_tmp
        nv_out = len(base_vars)
        eqs = [PolyMod(p, nv_out, {m[:nv_out]: c for m, c in e.terms.items()}) for e in eqs]
    else:
        if subs.get('r3', None) == 0:
            eqs.append(eq3(7))

    return base_vars, eqs

def run_msolve(name, vnames, eqs, char, timeout=180, threads=4, is_Q=False):
    inp = f"/tmp/{name}.ms"
    out = f"/tmp/{name}.out"
    with open(inp, "w") as f:
        f.write(", ".join(vnames) + "\n")
        f.write(f"{char}\n")
        for i, e in enumerate(eqs):
            s = e.to_int_str(vnames) if is_Q else e.to_str(vnames)
            f.write(s + (",\n" if i < len(eqs) - 1 else "\n"))
    sz = os.path.getsize(inp)
    max_deg = max((max((sum(m) for m in e.terms), default=0) for e in eqs), default=0)
    print(f"[{name}] {len(vnames)} vars, {len(eqs)} eqs, char={char}, max_deg={max_deg}, file={sz} bytes", flush=True)
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["msolve", "-t", str(threads), "-f", inp, "-o", out],
            capture_output=True, text=True, timeout=timeout
        )
        dt = time.monotonic() - t0
        res = open(out).read().strip() if os.path.exists(out) else "(no output)"
        print(f"[{name}] DONE in {dt:.2f}s (rc={proc.returncode})", flush=True)
        print(f"[{name}] OUTPUT: {res[:300]}", flush=True)
        if proc.stderr.strip():
            print(f"[{name}] STDERR: {proc.stderr.strip()[:200]}", flush=True)
        return res
    except subprocess.TimeoutExpired:
        print(f"[{name}] TIMEOUT after {timeout}s", flush=True)
        return "TIMEOUT"

def main():
    p = 32003
    # 1. r3 = 0 FULL, p0-free ONLY (9 vars, 10 eqs, max_deg=9!)
    t0 = time.monotonic()
    v1, e1 = build_case_modp(p, subs={'r3': 0}, include_p0_elim=False)
    print(f"[r3_0_FULL_p0free] Built in {time.monotonic()-t0:.2f}s", flush=True)
    run_msolve("r3_0_FULL_p0free", v1, e1, p, timeout=180)

    # 2. r3 = 0 FULL, p0 eliminated from eq3(8), with eq3(7..5) (9 vars, 13 eqs)
    t0 = time.monotonic()
    v2, e2 = build_case_modp(p, subs={'r3': 0}, eq3_min_d=5, include_p0_elim=True)
    print(f"[r3_0_FULL_p0elim] Built in {time.monotonic()-t0:.2f}s", flush=True)
    run_msolve("r3_0_FULL_p0elim", v2, e2, p, timeout=180)

    # 3. r3 = 1 FULL, p0 eliminated from eq3(8), with eq3(7..5) (9 vars, 13 eqs)
    t0 = time.monotonic()
    v3, e3 = build_case_modp(p, subs={'r3': 1}, eq3_min_d=5, include_p0_elim=True)
    print(f"[r3_1_FULL_p0elim] Built in {time.monotonic()-t0:.2f}s", flush=True)
    run_msolve("r3_1_FULL_p0elim", v3, e3, p, timeout=180)

if __name__ == '__main__':
    main()
