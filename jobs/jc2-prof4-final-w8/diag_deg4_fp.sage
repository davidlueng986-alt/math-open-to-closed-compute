#!/usr/bin/env sage
"""
Fast sparse F_p Groebner diagnostic for JC2 Degree-135 Strict Profile IV,
final remaining branch: n_{23} = 1, deg g = 4.
Tests BOTH:
  (A) Sparse Wronskian system (low-degree, un-substituted A, C, p, r, N, g) with weighted wp order over GF(32003).
  (B) Sparse (R, S, D) system from STRICT-IV-QUARTIC with weighted wp order over GF(32003).
"""
import time, subprocess, pathlib
from sage.all import GF, PolynomialRing, PowerSeriesRing

def to_sing(f):
    return str(f).replace('**', '^')

def run_singular(p_mod, vnames, weights, eqs, label, timeout_s=180):
    out = pathlib.Path(f"/tmp/sing_{label}_{p_mod}")
    out.mkdir(parents=True, exist_ok=True)
    w_str = ",".join(str(w) for w in weights)
    code = [
        f"ring r = {p_mod},({','.join(vnames)}),wp({w_str});",
        "short=0;",
        "ideal I = " + ",\n".join(to_sing(e) for e in eqs if e != 0) + ";",
        "option(redSB);",
        "ideal G = std(I);",
        f'print("DONE_{label}");',
        'print("SIZE:"); print(size(G));',
        'print("DIM:"); print(dim(G));',
        'if (reduce(1, G) == 0) { print("UNIT_IDEAL"); } else { print("NONUNIT_IDEAL"); print("VDIM:"); print(vdim(G)); if (vdim(G) >= 0 && vdim(G) <= 50) { print(G); } }',
        "quit;"
    ]
    (out / "run.sing").write_text("\n".join(code) + "\n")
    t0 = time.monotonic()
    try:
        res = subprocess.run(["Singular", "-q", "run.sing"], cwd=str(out), text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s)
        print(f"[{label} mod {p_mod}] finished in {time.monotonic()-t0:.2f}s (rc={res.returncode})", flush=True)
        print(res.stdout[-4000:], flush=True)
    except subprocess.TimeoutExpired as e:
        print(f"[{label} mod {p_mod}] TIMEOUT after {timeout_s}s", flush=True)

def test_rsd_fp(p_mod):
    t0 = time.monotonic()
    F = GF(p_mod)
    # 17 variables from STRICT-IV-QUARTIC triangular reduction? No, keep all 21 (very sparse!)
    # Weights: t has weight 1, R has weight 9 -> r_i has weight 9-i.
    # S_8 = 1 has weight 10 (from R^2 + S), so s_i has weight 18-i (actually wait: S^2 = R*U + V
    # has S^2 weight 36, R weight 9 -> U weight 27, V weight 36, not homogeneous in t unless S_8 has weight 10).
    # In fact, with t weight 1, S_8 = 1 breaks homogeneity by 10, so weights r_i: 9-i, s_i: 18-i, d_i: 4-i, z: 1.
    vnames = [f'r{i}' for i in range(7, -1, -1)] + [f's{i}' for i in range(7, -1, -1)] + ['d3', 'd2', 'd1', 'd0', 'z']
    weights = [9 - i for i in range(7, -1, -1)] + [18 - i for i in range(7, -1, -1)] + [1, 2, 3, 4, 1]
    C = PolynomialRing(F, names=vnames, order='degrevlex')
    g = C.gens_dict()
    A = PolynomialRing(C, 't'); t = A.gen()
    R = t**9 + sum(g[f'r{i}'] * t**i for i in range(8))
    S = t**8 + sum(g[f's{i}'] * t**i for i in range(8))
    U, V = (S**2).quo_rem(R)
    P = R**2 + S
    Pprime = 2 * R * R.derivative() + S.derivative()
    E = F(1)/F(8) * (S**3 - 6 * V * R**2) - F(9)/F(8) * V * S + F(9)/F(64) * U**2
    W = (24 * V * R.derivative() - 6 * R * V.derivative() + 6 * S * U.derivative() - 9 * U * S.derivative()) / F(8)
    H = U * U.derivative() - 4 * S * V.derivative()
    lam = E[18]
    TT = E - lam * P
    D = t**4 + g['d3']*t**3 + g['d2']*t**2 + g['d1']*t + g['d0']

    base = [C(W[i]) for i in range(9, 17)]
    base += [C(TT[17]), C(TT[16]), C(W[8] + 36*lam), C(V[8]), C(V[7]), C(g['z']*TT[15] - 1)]
    base += [
        C(TT[14]),
        C(6*TT[13] - 5*TT[15]*P[16]),
        C(216*TT[11] - 156*TT[13]*P[16] - 168*TT[14]*P[15] - 180*TT[15]*P[14] + 145*TT[15]*P[16]**2),
        C(162*TT[10] - 108*TT[12]*P[16] - 117*TT[13]*P[15] - 126*TT[14]*P[14] + 98*TT[14]*P[16]**2 - 135*TT[15]*P[13] + 210*TT[15]*P[16]*P[15]),
    ]
    Wsmall = sum(W[i]*t**i for i in range(9))
    Hsmall = sum(H[i]*t**i for i in range(14))
    # Instead of expanding remainders, introduce quotient variables? No, Wsmall mod D has only 5 steps!
    remW = Wsmall % D
    remH = Hsmall % D
    remP = Pprime % D
    Qprime = F(3)/F(2)*R*Pprime + F(3)/F(2)*S*R.derivative() + F(3)/F(8)*U.derivative()
    remQ = Qprime % D
    eqs_low = base + [C(remW[i]) for i in range(4)] + [C(remH[i]) for i in range(4)]
    eqs_full = eqs_low + [C(remP[i]) for i in range(4)] + [C(remQ[i]) for i in range(4)]
    print(f"Built RSD system over GF({p_mod}) in {time.monotonic()-t0:.2f}s: {len(eqs_full)} eqs", flush=True)
    run_singular(p_mod, vnames, weights, eqs_full, "rsd_full", timeout_s=180)

def test_wronskian_sparse_fp(p_mod):
    t0 = time.monotonic()
    F = GF(p_mod)
    # Keep A[0..10], C[0..19] as variables so every equation is degree 2 or 3!
    # Wait: let's eliminate A[12]=0, C[21]=0, A[11], C[20], A[10], C[19] (tiny, deg <= 2),
    # and keep A[9..0], C[18..0] as variables? That's 10+19+11 = 40 vars, all quadratic/cubic.
    # Actually let's substitute m = 1..6 (deg <= 6, tiny!) and keep A[6..0], C[15..0], p[0], eps, z_eps.
    # Even simpler: keep ALL A[11..0], C[20..0], p[16..0], r3..r0, n3..n0, g1, g0, eps, z_eps
    # Wait: p[17..1] are linear in A and g, so p[17-k] is quadratic, no need for p variables except p0!
    vnames = (
        ['r3', 'r2', 'r1', 'r0', 'n3', 'n2', 'n1', 'n0', 'g1', 'g0']
        + [f'A{k}' for k in range(11, -1, -1)]
        + [f'C{k}' for k in range(20, -1, -1)]
        + ['p0', 'eps', 'z_eps']
    )
    weights = (
        [1, 2, 3, 4, 2, 3, 4, 5, 3, 4]
        + [13 - k for k in range(11, -1, -1)]
        + [22 - k for k in range(20, -1, -1)]
        + [18, 28, 1]
    )
    R = PolynomialRing(F, names=vnames, order='degrevlex')
    gd = R.gens_dict()
    r3, r2, r1, r0 = gd['r3'], gd['r2'], gd['r1'], gd['r0']
    n3, n2, n1, n0 = gd['n3'], gd['n2'], gd['n1'], gd['n0']
    g1, g0 = gd['g1'], gd['g0']
    p0, eps, z_eps = gd['p0'], gd['eps'], gd['z_eps']

    n4 = F(13)/F(8)*r3
    g2 = -F(7)/F(3)*n3 + F(11)/F(3)*r2 + F(119)/F(96)*r3**2
    gt_c = [g0, g1, g2, R.zero(), R.one()]
    r_c = [r0, r1, r2, r3, R.one()]
    N_c = [n0, n1, n2, n3, n4, R.one(), R.zero(), R.zero(), R.zero()]
    Ht_c = [R.zero()] * 9
    for i in range(5):
        for j in range(5):
            Ht_c[i + j] += r_c[i] * r_c[j]
    for i in range(6):
        Ht_c[i] += N_c[i]
    rp_c = [F(k) * r_c[k] for k in range(1, 5)]
    Htp_c = [F(k) * Ht_c[k] for k in range(1, 9)]

    A = [gd[f'A{k}'] for k in range(12)] + [R.zero(), R.one()]
    C = [gd[f'C{k}'] for k in range(21)] + [R.zero(), R.one()]

    def mul_at(cs1, cs2, d):
        s = R.zero()
        for i in range(max(0, d - len(cs2) + 1), min(len(cs1), d + 1)):
            c1, c2 = cs1[i], cs2[d - i]
            if c1 != 0 and c2 != 0:
                s += c1 * c2
        return s

    p_c = [p0] + [F(18)/F(k) * mul_at(gt_c, A, k - 1) for k in range(1, 18)] + [R.one()]
    A2_c = [mul_at(A, A, d) for d in range(27)]

    eqs = []
    # Ct^2 - p * At^2 = eps * Ht (d = 0..43)
    for d in range(44):
        c2 = mul_at(C, C, d)
        pa2 = mul_at(p_c, A2_c, d)
        rhs = eps * Ht_c[d] if d <= 8 else R.zero()
        eqs.append(c2 - pa2 - rhs)

    # 2*Ht*Ct' - Ct*Ht' = 4*At*(At'*r - At*r') (d = 0..28)
    for d in range(29):
        t1 = sum(F(2) * Ht_c[i] * F(d - i + 1) * C[d - i + 1] for i in range(9) if 0 <= d - i <= 21)
        t2 = sum(Htp_c[i] * C[d - i] for i in range(8) if 0 <= d - i <= 22)
        t3 = R.zero()
        for i in range(max(0, d - 16), min(14, d + 1)):
            j = d - i
            wj = sum(F(j - rb + 1) * A[j - rb + 1] * r_c[rb] for rb in range(5) if 0 <= j - rb <= 12)
            wj -= sum(A[j - rb] * rp_c[rb] for rb in range(4) if 0 <= j - rb <= 13)
            t3 += F(4) * A[i] * wj
        eqs.append(t1 - t2 - t3)

    # Cubic phase [X^2]B = 0 and [X^1]B = 0
    PS = PowerSeriesRing(R, 'w', default_prec=10)
    w = PS.gen()
    gr_c = [mul_at(gt_c, r_c, d) for d in range(9)]
    P_gr = sum(gr_c[8 - j] * w**j for j in range(9))
    P_p = PS(1) + sum(p_c[18 - j] * w**j for j in range(1, 9))
    def pow_series(P, alpha, deg_max):
        Q = P - PS(1)
        res = PS(1)
        qpow = PS(1)
        binom = F(1)
        for j in range(1, deg_max + 1):
            binom = binom * (alpha - F(j - 1)) / F(j)
            qpow = (qpow * Q).truncate(deg_max + 1)
            res = res + binom * qpow
        return res
    s2 = (P_gr * pow_series(P_p, -F(2)/F(18), 7)).truncate(8)
    s1 = (P_gr * pow_series(P_p, -F(1)/F(18), 8)).truncate(9)
    eqs.append(s2[7])
    eqs.append(s1[8])
    eqs.append(z_eps * eps - R.one())

    eqs = [e for e in eqs if e != 0]
    print(f"Built sparse Wronskian system over GF({p_mod}) in {time.monotonic()-t0:.2f}s: {len(eqs)} eqs, max deg={max(e.total_degree() for e in eqs)}", flush=True)
    run_singular(p_mod, vnames, weights, eqs, "wron_sparse", timeout_s=180)

if __name__ == '__main__':
    test_rsd_fp(32003)
    test_wronskian_sparse_fp(32003)
