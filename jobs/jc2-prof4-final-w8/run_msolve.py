#!/usr/bin/env python3
"""
Test msolve F4 over GF(32003) WITH the exact nonzero terminal residue condition
  terminal_res := [w^10] (P_gr(w) * P_p(w)^{1/18}) != 0
which kills the Z/3Z-symmetric pullback family p(u) = P(u^3), q(u) = Q(u^3)!
"""
import subprocess, time, pathlib

class PolyMod:
    __slots__ = ('p', 'nvars', 'terms')
    def __init__(self, p, nvars, terms=None):
        self.p = p; self.nvars = nvars; self.terms = terms if terms is not None else {}
    @classmethod
    def const(cls, p, nvars, c):
        c %= p
        return cls(p, nvars, {(0,) * nvars: c} if c else {})
    @classmethod
    def var(cls, p, nvars, idx):
        m = [0] * nvars; m[idx] = 1
        return cls(p, nvars, {tuple(m): 1})
    def __bool__(self): return bool(self.terms)
    def __add__(self, other):
        p = self.p; res = dict(self.terms)
        for m, c in other.terms.items():
            v = (res.get(m, 0) + c) % p
            if v: res[m] = v
            else: res.pop(m, None)
        return PolyMod(p, self.nvars, res)
    def __sub__(self, other):
        p = self.p; res = dict(self.terms)
        for m, c in other.terms.items():
            v = (res.get(m, 0) - c) % p
            if v: res[m] = v
            else: res.pop(m, None)
        return PolyMod(p, self.nvars, res)
    def scale(self, s):
        p = self.p; s %= p
        if s == 0: return PolyMod(p, self.nvars, {})
        if s == 1: return PolyMod(p, self.nvars, dict(self.terms))
        return PolyMod(p, self.nvars, {m: (c * s) % p for m, c in self.terms.items()})
    def __mul__(self, other):
        p = self.p; nv = self.nvars
        if not self.terms or not other.terms: return PolyMod(p, nv, {})
        res = {}
        t1, t2 = self.terms, other.terms
        if len(t1) > len(t2): t1, t2 = t2, t1
        for m1, c1 in t1.items():
            for m2, c2 in t2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                res[m] = (res.get(m, 0) + c1 * c2) % p
        return PolyMod(p, nv, {m: c for m, c in res.items() if c})
    def max_deg(self):
        return max((sum(m) for m in self.terms), default=0)
    def to_str(self, vnames):
        if not self.terms: return "0"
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

def inv(a, p): return pow(a % p, p - 2, p)

def run_ms(p, vnames, eqs, label, timeout_s=120):
    eqs = [e for e in eqs if e]
    inp = pathlib.Path(f"/tmp/{label}.ms")
    out = pathlib.Path(f"/tmp/{label}.out")
    lines = [", ".join(vnames), str(p)]
    for i, e in enumerate(eqs):
        lines.append(e.to_str(vnames) + ("," if i < len(eqs) - 1 else ""))
    inp.write_text("\n".join(lines) + "\n")
    print(f"[{label}] {len(vnames)} vars, {len(eqs)} eqs, max_deg={max(e.max_deg() for e in eqs)}, file={inp.stat().st_size} bytes", flush=True)
    t0 = time.monotonic()
    try:
        res = subprocess.run(["msolve", "-f", str(inp), "-o", str(out), "-t", "4", "-v", "1"],
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s)
        print(f"[{label}] DONE in {time.monotonic()-t0:.2f}s (rc={res.returncode})", flush=True)
        if out.exists():
            print(f"[{label}] OUTPUT: {out.read_text()[:1000]}", flush=True)
        else:
            print(res.stdout[-1000:], flush=True)
    except subprocess.TimeoutExpired:
        print(f"[{label}] TIMEOUT after {timeout_s}s", flush=True)

def test_r3_0(p, fix_dict, label, sat_res=True, timeout_s=120):
    all_v = ['r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'g1', 'A4', 'p0']
    vnames = [v for v in all_v if v not in fix_dict]
    if sat_res: vnames.append('z_res')
    nv = len(vnames)
    ZERO = PolyMod(p, nv); ONE = PolyMod.const(p, nv, 1)
    V = {name: PolyMod.var(p, nv, i) for i, name in enumerate(vnames)}
    def getv(name):
        if name in fix_dict:
            v = fix_dict[name]
            return PolyMod.const(p, nv, v) if isinstance(v, int) else V[v]
        return V[name]

    r2, r1, r0 = getv('r2'), getv('r1'), getv('r0')
    n3, n2, n1 = getv('n3'), getv('n2'), getv('n1')
    g1, A4, p0 = getv('g1'), getv('A4'), getv('p0')

    g2 = n3.scale((-7 * inv(3, p)) % p) + r2.scale(11 * inv(3, p))
    g0 = (n1.scale((-5 * inv(3, p)) % p) + (n3 * n3).scale(10 * inv(3, p))
          + (n3 * r2).scale((-23 * inv(3, p)) % p) + r0.scale(7 * inv(3, p))
          + (r2 * r2).scale(14 * inv(3, p)))
    n0 = ((g1 * n3).scale(p - 1) + (g1 * r2).scale(5 * inv(4, p))
          + (n2 * n3).scale(2) + (n2 * r2).scale(p - 2)
          + (n3 * r1).scale((-5 * inv(4, p)) % p) + (r1 * r2).scale(5 * inv(4, p)))

    gt_c = [g0, g1, g2, ZERO, ONE]
    r_c = [r0, r1, r2, ZERO, ONE]
    N_c = [n0, n1, n2, n3, ZERO, ONE, ZERO, ZERO, ZERO]
    Ht_c = [ZERO] * 9
    for i in range(5):
        for j in range(5): Ht_c[i + j] = Ht_c[i + j] + r_c[i] * r_c[j]
    for i in range(6): Ht_c[i] = Ht_c[i] + N_c[i]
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

    def eq3(d):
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

    def eq2(d):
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
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11 = (-18 * inv(18 - m, p) - 2) % p; a12 = 2
        a21 = (-4 * (18 - m)) % p; a22 = (36 - 2 * m) % p; idet = inv(4 * (9 - m), p)
        A[13 - m] = (b1.scale((-a22) % p) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale((-a11) % p) + b1.scale(a21)).scale(idet)
        p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul_at(A, A, 26 - m)

    A[4] = A4; C[13] = ZERO
    p_c[9] = mul_at(gt_c, A, 8).scale(2)
    A2_c[17] = mul_at(A, A, 17)
    b1_9, b2_9 = eq2(35), eq3(20)
    elim9 = b1_9.scale(9) - b2_9
    C[13] = b1_9.scale((-inv(2, p)) % p)

    for m in range(10, 14):
        A[13 - m] = ZERO; C[22 - m] = ZERO
        p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        b1, b2 = eq2(44 - m), eq3(29 - m)
        a11 = (-18 * inv(18 - m, p) - 2) % p; a12 = 2
        a21 = (-4 * (18 - m)) % p; a22 = (36 - 2 * m) % p; idet = inv(4 * (9 - m), p)
        A[13 - m] = (b1.scale((-a22) % p) + b2.scale(a12)).scale(idet)
        C[22 - m] = (b2.scale((-a11) % p) + b1.scale(a21)).scale(idet)
        p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul_at(A, A, 26 - m)

    # Compute terminal residue: [w^10] (P_gr(w) * P_p(w)^{1/18})
    gr_c = [mul_at(gt_c, r_c, d) for d in range(9)]
    P_gr = [gr_c[8 - j] for j in range(9)] + [ZERO, ZERO]
    Q = [ZERO] + [p_c[18 - j] for j in range(1, 11)]
    def smul(s1, s2, dm):
        res = [ZERO] * (dm + 1)
        for i in range(dm + 1):
            if not s1[i]: continue
            for j in range(dm + 1 - i):
                if not s2[j]: continue
                res[i + j] = res[i + j] + s1[i] * s2[j]
        return res
    alpha = inv(18, p)
    spow = [ZERO] * 11; spow[0] = ONE
    qpow = [ZERO] * 11; qpow[0] = ONE
    binom = 1
    for j in range(1, 11):
        binom = (binom * (alpha - (j - 1)) * inv(j, p)) % p
        qpow = smul(qpow, Q, 10)
        for k in range(11):
            if qpow[k]: spow[k] = spow[k] + qpow[k].scale(binom)
    term_res = ZERO
    for i in range(9):
        if P_gr[i] and spow[10 - i]:
            term_res = term_res + P_gr[i] * spow[10 - i]

    eqs = [elim9]
    for m in range(14, 18):
        p_c[18 - m] = mul_at(gt_c, A, 17 - m).scale(18 * inv(18 - m, p))
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        C[22 - m] = ZERO; C[22 - m] = eq2(44 - m).scale((-inv(2, p)) % p)
        eqs.append(eq3(29 - m))

    p_c[0] = p0
    A2_c[8] = mul_at(A, A, 8)
    C[4] = ZERO; C[4] = eq2(26).scale((-inv(2, p)) % p)
    for m in range(19, 23):
        A2_c[26 - m] = mul_at(A, A, 26 - m)
        C[22 - m] = ZERO; C[22 - m] = eq2(44 - m).scale((-inv(2, p)) % p)

    for d in range(11, 5, -1): eqs.append(eq3(d))
    for d in range(21, 17, -1): eqs.append(eq2(d))
    if sat_res:
        eqs.append(V['z_res'] * term_res - ONE)
    run_ms(p, vnames, eqs, label, timeout_s=timeout_s)

if __name__ == '__main__':
    p = 32003
    test_r3_0(p, {'r2': 0, 'n3': 0}, "sat_res_r2_n3_0", sat_res=True, timeout_s=60)
    test_r3_0(p, {'n3': 'r2'}, "sat_res_n3_eq_r2", sat_res=True, timeout_s=120)
    test_r3_0(p, {'r2': 1}, "sat_res_r2_1", sat_res=True, timeout_s=120)
