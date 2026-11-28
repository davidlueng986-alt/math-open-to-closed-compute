#!/usr/bin/env python3
"""
Test msolve F4 over GF(32003) WITH nonzero terminal residue [w^10](P_gr * P_p^(1/18)) != 0 on:
  1. r3 = 0, r2 = 0 (9 vars)
  2. r3 = 0 FULL (10 vars: r2, r1, r0, n3, n2, n1, g1, A4, p0, z_res)
  3. r3 = 1, n5 = 1 (generic r3 slice, 10 vars)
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

def run_ms(p, vnames, eqs, label, timeout_s=240):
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

def build_and_run(p, r3_val, fix_dict, label, timeout_s=240):
    t0 = time.monotonic()
    all_v = ([] if r3_val is not None else ['r3']) + ['r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'g1', 'A4', 'p0']
    vnames = [v for v in all_v if v not in fix_dict] + ['z_res']
    full_names = vnames + ['g0_tmp', 'n0_tmp']
    nv = len(full_names)
    idx = {name: i for i, name in enumerate(full_names)}
    ZERO = PolyMod(p, nv); ONE = PolyMod.const(p, nv, 1)
    V = {name: PolyMod.var(p, nv, i) for name, i in idx.items()}
    def getv(name):
        if name == 'r3' and r3_val is not None: return PolyMod.const(p, nv, r3_val)
        if name in fix_dict:
            v = fix_dict[name]
            return PolyMod.const(p, nv, v) if isinstance(v, int) else V[v]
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
        for j in range(5): Ht_c[i + j] = Ht_c[i + j] + r_c[i] * r_c[j]
    for i in range(6): Ht_c[i] = Ht_c[i] + N_c[i]
    rp_c = [r_c[k].scale(k) for k in range(1, 5)]
    Htp_c = [Ht_c[k].scale(k) for k in range(1, 9)]

    def mul_at(cs1, cs2, d, Z):
        s = Z
        for i in range(max(0, d - len(cs2) + 1), min(len(cs1), d + 1)):
            c1, c2 = cs1[i], cs2[d - i]
            if c1 and c2: s = s + c1 * c2
        return s
    def eval_eq3(d, Htc, Htpc, rc, rpc, Ac, Cc, Z):
        t1 = Z
        for i in range(9):
            if 0 <= d - i <= 21 and Htc[i] and Cc[d - i + 1]:
                t1 = t1 + (Htc[i] * Cc[d - i + 1]).scale(2 * (d - i + 1))
        t2 = Z
        for i in range(8):
            if 0 <= d - i <= 22 and Htpc[i] and Cc[d - i]:
                t2 = t2 + Htpc[i] * Cc[d - i]
        t3 = Z
        for i in range(max(0, d - 16), min(14, d + 1)):
            if not Ac[i]: continue
            j = d - i; wj = Z
            for rb in range(5):
                if 0 <= j - rb <= 12 and Ac[j - rb + 1] and rc[rb]:
                    wj = wj + (Ac[j - rb + 1] * rc[rb]).scale(j - rb + 1)
            for rb in range(4):
                if 0 <= j - rb <= 13 and Ac[j - rb] and rpc[rb]:
                    wj = wj - Ac[j - rb] * rpc[rb]
            if wj: t3 = t3 + (Ac[i] * wj).scale(4)
        return t1 - t2 - t3
    def eval_eq2(d, pc, A2c, Cc, Z):
        c2 = Z
        for i in range(max(0, d - 22), min(23, d + 1)):
            if Cc[i] and Cc[d - i]: c2 = c2 + Cc[i] * Cc[d - i]
        pa2 = Z
        for i in range(max(0, d - 26), min(19, d + 1)):
            if pc[i] and A2c[d - i]: pa2 = pa2 + pc[i] * A2c[d - i]
        return c2 - pa2

    A = [None]*14; A[13] = ONE; C = [None]*23; C[22] = ONE
    p_c = [None]*19; p_c[18] = ONE; A2_c = [None]*27; A2_c[26] = ONE
    for m in range(1, 9):
        A[13-m] = ZERO; C[22-m] = ZERO
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO)
        b1 = eval_eq2(44-m, p_c, A2_c, C, ZERO); b2 = eval_eq3(29-m, Ht_c, Htp_c, r_c, rp_c, A, C, ZERO)
        a11 = (-18 * inv(18-m, p) - 2) % p; a12 = 2
        a21 = (-4*(18-m)) % p; a22 = (36 - 2*m) % p; idet = inv(4*(9-m), p)
        A[13-m] = (b1.scale((-a22)%p) + b2.scale(a12)).scale(idet)
        C[22-m] = (b2.scale((-a11)%p) + b1.scale(a21)).scale(idet)
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO)

    gr_c = [mul_at(gt_c, r_c, d, ZERO) for d in range(9)]
    P_gr = [gr_c[8-j] for j in range(9)]
    Q = [ZERO] + [p_c[18-j] for j in range(1, 9)]
    def smul(s1, s2, dm, Z):
        res = [Z]*(dm+1)
        for i in range(dm+1):
            if not s1[i]: continue
            for j in range(dm+1-i):
                if not s2[j]: continue
                res[i+j] = res[i+j] + s1[i]*s2[j]
        return res
    def pser(alpha, dm, Qs, Z, O):
        res = [Z]*(dm+1); res[0] = O; qpow = [Z]*(dm+1); qpow[0] = O; binom = 1
        for j in range(1, dm+1):
            binom = (binom * (alpha - (j-1)) * inv(j, p)) % p
            qpow = smul(qpow, Qs, dm, Z)
            for k in range(dm+1):
                if qpow[k]: res[k] = res[k] + qpow[k].scale(binom)
        return res
    s2 = smul(P_gr, pser((-2*inv(18,p))%p, 7, Q, ZERO, ONE), 7, ZERO)[7]
    ig0 = idx['g0_tmp']; in0 = idx['n0_tmp']
    c_g0 = (-129*inv(110,p))%p; m_g0 = tuple(1 if i==ig0 else 0 for i in range(nv))
    g0_sol = PolyMod(p, nv, {m: (-c*inv(c_g0,p))%p for m,c in s2.terms.items() if m!=m_g0})
    s1 = smul(P_gr, pser((-1*inv(18,p))%p, 8, Q, ZERO, ONE), 8, ZERO)[8]
    def sub_lin(poly, vidx, repl):
        res = ZERO
        for m, c in poly.terms.items():
            e = m[vidx]
            if e == 0: res = res + PolyMod(p, nv, {m: c})
            else:
                m0 = list(m); m0[vidx] = 0; term = PolyMod(p, nv, {tuple(m0): c})
                for _ in range(e): term = term * repl
                res = res + term
        return res
    s1_sub = sub_lin(s1, ig0, g0_sol)
    c_n0 = (-11*inv(5,p))%p; m_n0 = tuple(1 if i==in0 else 0 for i in range(nv))
    n0_sol = PolyMod(p, nv, {m: (-c*inv(c_n0,p))%p for m,c in s1_sub.terms.items() if m!=m_n0})

    nv2 = len(vnames)
    def drop2(poly): return PolyMod(p, nv2, {m[:nv2]: c for m,c in poly.terms.items()})
    g0_s, n0_s = drop2(g0_sol), drop2(n0_sol)
    ZERO2 = PolyMod(p, nv2); ONE2 = PolyMod.const(p, nv2, 1)
    V2 = {name: PolyMod.var(p, nv2, i) for i, name in enumerate(vnames)}
    def getv2(name):
        if name == 'r3' and r3_val is not None: return PolyMod.const(p, nv2, r3_val)
        if name in fix_dict:
            v = fix_dict[name]
            return PolyMod.const(p, nv2, v) if isinstance(v, int) else V2[v]
        return V2[name]
    r3, r2, r1, r0 = getv2('r3'), getv2('r2'), getv2('r1'), getv2('r0')
    n3, n2, n1 = getv2('n3'), getv2('n2'), getv2('n1')
    g1, A4, p0 = getv2('g1'), getv2('A4'), getv2('p0')
    n4 = r3.scale(13 * inv(8, p))
    g2 = n3.scale((-7 * inv(3, p)) % p) + r2.scale(11 * inv(3, p)) + (r3 * r3).scale(119 * inv(96, p))
    gt_c = [g0_s, g1, g2, ZERO2, ONE2]; r_c = [r0, r1, r2, r3, ONE2]
    N_c = [n0_s, n1, n2, n3, n4, ONE2, ZERO2, ZERO2, ZERO2]
    Ht_c = [ZERO2]*9
    for i in range(5):
        for j in range(5): Ht_c[i+j] = Ht_c[i+j] + r_c[i]*r_c[j]
    for i in range(6): Ht_c[i] = Ht_c[i] + N_c[i]
    rp_c = [r_c[k].scale(k) for k in range(1, 5)]; Htp_c = [Ht_c[k].scale(k) for k in range(1, 9)]
    A = [None]*14; A[13] = ONE2; C = [None]*23; C[22] = ONE2
    p_c = [None]*19; p_c[18] = ONE2; A2_c = [None]*27; A2_c[26] = ONE2
    for m in range(1, 9):
        A[13-m] = ZERO2; C[22-m] = ZERO2
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO2).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO2)
        b1 = eval_eq2(44-m, p_c, A2_c, C, ZERO2); b2 = eval_eq3(29-m, Ht_c, Htp_c, r_c, rp_c, A, C, ZERO2)
        a11 = (-18 * inv(18-m, p) - 2) % p; a12 = 2
        a21 = (-4*(18-m)) % p; a22 = (36 - 2*m) % p; idet = inv(4*(9-m), p)
        A[13-m] = (b1.scale((-a22)%p) + b2.scale(a12)).scale(idet)
        C[22-m] = (b2.scale((-a11)%p) + b1.scale(a21)).scale(idet)
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO2).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO2)
    A[4] = A4; C[13] = ZERO2
    p_c[9] = mul_at(gt_c, A, 8, ZERO2).scale(2)
    A2_c[17] = mul_at(A, A, 17, ZERO2)
    b1_9 = eval_eq2(35, p_c, A2_c, C, ZERO2); b2_9 = eval_eq3(20, Ht_c, Htp_c, r_c, rp_c, A, C, ZERO2)
    elim9 = b1_9.scale(9) - b2_9
    C[13] = b1_9.scale((-inv(2, p)) % p)
    for m in range(10, 14):
        A[13-m] = ZERO2; C[22-m] = ZERO2
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO2).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO2)
        b1 = eval_eq2(44-m, p_c, A2_c, C, ZERO2); b2 = eval_eq3(29-m, Ht_c, Htp_c, r_c, rp_c, A, C, ZERO2)
        a11 = (-18 * inv(18-m, p) - 2) % p; a12 = 2
        a21 = (-4*(18-m)) % p; a22 = (36 - 2*m) % p; idet = inv(4*(9-m), p)
        A[13-m] = (b1.scale((-a22)%p) + b2.scale(a12)).scale(idet)
        C[22-m] = (b2.scale((-a11)%p) + b1.scale(a21)).scale(idet)
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO2).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO2)

    gr_c2 = [mul_at(gt_c, r_c, d, ZERO2) for d in range(9)]
    P_gr2 = [gr_c2[8-j] for j in range(9)] + [ZERO2, ZERO2]
    Q2 = [ZERO2] + [p_c[18-j] for j in range(1, 11)]
    spow = pser(inv(18, p), 10, Q2, ZERO2, ONE2)
    term_res = ZERO2
    for i in range(9):
        if P_gr2[i] and spow[10-i]: term_res = term_res + P_gr2[i]*spow[10-i]

    eqs = [elim9]
    for m in range(14, 18):
        p_c[18-m] = mul_at(gt_c, A, 17-m, ZERO2).scale(18 * inv(18-m, p))
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO2)
        C[22-m] = ZERO2; C[22-m] = eval_eq2(44-m, p_c, A2_c, C, ZERO2).scale((-inv(2,p))%p)
        eqs.append(eval_eq3(29-m, Ht_c, Htp_c, r_c, rp_c, A, C, ZERO2))
    p_c[0] = p0; A2_c[8] = mul_at(A, A, 8, ZERO2)
    C[4] = ZERO2; C[4] = eval_eq2(26, p_c, A2_c, C, ZERO2).scale((-inv(2,p))%p)
    for m in range(19, 23):
        A2_c[26-m] = mul_at(A, A, 26-m, ZERO2)
        C[22-m] = ZERO2; C[22-m] = eval_eq2(44-m, p_c, A2_c, C, ZERO2).scale((-inv(2,p))%p)
    for d in range(11, 5, -1): eqs.append(eval_eq3(d, Ht_c, Htp_c, r_c, rp_c, A, C, ZERO2))
    for d in range(21, 17, -1): eqs.append(eval_eq2(d, p_c, A2_c, C, ZERO2))
    eqs.append(V2['z_res'] * term_res - ONE2)
    print(f"[{label}] Built in {time.monotonic()-t0:.2f}s", flush=True)
    run_ms(p, vnames, eqs, label, timeout_s=timeout_s)

if __name__ == '__main__':
    p = 32003
    build_and_run(p, 0, {'r2': 0}, "r3_0_r2_0", timeout_s=120)
    build_and_run(p, 0, {}, "r3_0_FULL", timeout_s=300)
    build_and_run(p, 1, {'r2': 0}, "r3_1_r2_0", timeout_s=180)
