#!/usr/bin/env python3
"""
Optimized root-split + lossless triangular-elimination msolve 0.9.4 F4 runner
for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83)), d = 8, delta = 0.

Uses Transfer-Theorem-eligible primes p in {31991, 31973} (both p > max(3, 16),
p not| 29, Legendre(6, p) = +1 so 29*y16^2 + 6*y16 - 3 splits over F_p).
Eliminates y3 (via V^4, deg 2), y15 (via V^31, deg 1), y14 (via V^30, deg 2)
losslessly over F_p to keep max_deg = 4 while dropping from 20 to 17 variables.
"""
import argparse
import os
import subprocess
import sys
import time
import sympy as sp


def build_eliminated_delta0(d: int, p: int, y_top_val: int, elim_steps: list):
    m0 = sp.Symbol("m0")
    cs = [sp.Symbol(f"c{k}") for k in range(2, d)]
    ys = [sp.Symbol(f"y{k}") for k in range(3, 2 * d)]
    all_vars = [m0] + cs + ys

    def make_poly(expr):
        return sp.Poly(expr, *all_vars, modulus=p)

    def zero_p():
        return sp.Poly(0, *all_vars, modulus=p)

    def const_p(c):
        return sp.Poly(c % p, *all_vars, modulus=p)

    A_c = [zero_p(), zero_p()] + [make_poly(c) for c in cs] + [const_p(1)]
    Y_c = [zero_p(), const_p(4), make_poly(12 * m0)] + [make_poly(y) for y in ys] + [const_p(y_top_val)]

    def mul_list(P, Q):
        res = [zero_p() for _ in range(len(P) + len(Q) - 1)]
        for i, a in enumerate(P):
            if not a.is_zero:
                for j, b in enumerate(Q):
                    if not b.is_zero:
                        res[i + j] = res[i + j] + a * b
        return res

    Yp_c = [Y_c[k].mul_ground(k) for k in range(1, len(Y_c))]
    VYp_c = [zero_p()] + Yp_c
    A2_c = mul_list(A_c, A_c)
    A4_c = mul_list(A2_c, A2_c)

    L1_c = [zero_p() for _ in range(len(Y_c))]
    for k in range(len(Y_c)):
        L1_c[k] = VYp_c[k].mul_ground(2) - Y_c[k].mul_ground(3) + A2_c[k].mul_ground(6)
        if k == 1:
            L1_c[k] = L1_c[k] + const_p(4)

    YL1_c = mul_list(Y_c, L1_c)
    cur_eqs = {}
    for k in range(4, 4 * d):
        ek = YL1_c[k] - A4_c[k].mul_ground(3)
        if k - 1 < len(A2_c):
            ek = ek - A2_c[k - 1].mul_ground(12)
        if not ek.is_zero:
            cur_eqs[k] = ek.as_expr()

    cur_vars = list(all_vars)
    for vk, y_idx in elim_steps:
        y_sym = ys[y_idx - 3]
        eq_v = cur_eqs.pop(vk)
        pv = sp.Poly(eq_v, y_sym)
        assert pv.degree() == 1 and pv.LC().is_number, f"Non-linear pivot at V^{vk} for y{y_idx}"
        lc_inv = pow(int(pv.LC()) % p, -1, p)
        rem_v = [v for v in cur_vars if v != y_sym]
        y_sol = sp.Poly((-pv.nth(0) * lc_inv), *rem_v, modulus=p).as_expr()
        cur_vars = rem_v
        new_eqs = {}
        for k, e in cur_eqs.items():
            if e.has(y_sym):
                e = sp.Poly(e.subs(y_sym, y_sol), *cur_vars, modulus=p).as_expr()
            if e != 0:
                new_eqs[k] = e
        cur_eqs = new_eqs

    # Order variables: remaining y's first, then m0, then c_{d-1}..c_2
    rem_ys = [v for v in cur_vars if str(v).startswith("y")]
    rem_cs = sorted([v for v in cur_vars if str(v).startswith("c")], key=lambda s: int(str(s)[1:]), reverse=True)
    ordered_vars = rem_ys + [m0] + rem_cs
    eq_strs = []
    for k in sorted(cur_eqs.keys()):
        p_e = sp.Poly(cur_eqs[k], *ordered_vars, modulus=p)
        if not p_e.is_zero:
            eq_strs.append(sp.sstr(p_e.as_expr()).replace("**", "^"))
    return [str(v) for v in ordered_vars], eq_strs


def run_msolve(d: int, p: int, y_top_val: int, elim_steps: list, threads: int, timeout_s: int):
    t0 = time.monotonic()
    assert ( (4 * d - 3) * y_top_val * y_top_val + 6 * y_top_val - 3 ) % p == 0
    vlist, eqs = build_eliminated_delta0(d, p, y_top_val, elim_steps)
    inp = f"/tmp/d{d}_p{p}_r{y_top_val}.ms"
    out = f"/tmp/d{d}_p{p}_r{y_top_val}.out"
    with open(inp, "w") as f:
        f.write(", ".join(vlist) + "\n")
        f.write(f"{p}\n")
        f.write(",\n".join(eqs) + "\n")
    dt_build = time.monotonic() - t0
    print(f"[BUILD d={d} p={p} y_top={y_top_val}] {len(vlist)} vars, {len(eqs)} eqs, {os.path.getsize(inp)}B in {dt_build:.2f}s", flush=True)

    t1 = time.monotonic()
    try:
        proc = subprocess.run(
            ["msolve", "-t", str(threads), "-f", inp, "-o", out],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        dt = time.monotonic() - t1
        res = open(out).read().strip() if os.path.exists(out) else "(no output)"
        is_unit = (res == "[-1]:")
        print(f"CERT_MSOLVE d={d} p={p} y_top={y_top_val} elapsed={dt:.2f}s rc={proc.returncode} unit={is_unit} out={res[:120]}", flush=True)
        return is_unit
    except subprocess.TimeoutExpired:
        print(f"CERT_MSOLVE d={d} p={p} y_top={y_top_val} TIMEOUT after {timeout_s}s", flush=True)
        return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--root", type=int, required=True)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=1200)
    args = ap.parse_args()

    # Sanity check d = 6 (p = 31991, 21*y^2 + 6*y - 3 = 0 => disc = 288 = 144*2; check legendre(2,31991)=1)
    if args.d == 8:
        # Sanity check d=6 at p=31991 with one root first (~1s)
        r2 = sp.sqrt_mod(2, 31991)
        y12 = ((-3 + 6 * r2) * pow(21, -1, 31991)) % 31991
        ok_san = run_msolve(6, 31991, y12, [(4, 3), (23, 11), (22, 10)], args.threads, 60)
        assert ok_san, "Sanity check d=6 failed!"
        ok = run_msolve(8, args.p, args.root, [(4, 3), (31, 15), (30, 14)], args.threads, args.timeout)
        sys.exit(0 if ok else 1)
    else:
        ok = run_msolve(args.d, args.p, args.root, [(4, 3), (4 * args.d - 1, 2 * args.d - 1)], args.threads, args.timeout)
        sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
