#!/usr/bin/env python3
"""
Fast Certified F_p msolve F4 Solver for standalone Tilted Branch B (tilted_gamma1):
  3*(Y - a^2)^2 = 2*W*Y*Y' + 24*W^2*a
  a(W) = sum_{k=2}^{d-1} c_k W^k + W^d
  Y(W) = sum_{k=2}^{2d} y_k W^k
and d=8 tilted_delta1 benchmark.

Uses 100% lossless exact triangular eliminations over F_p:
  - If (3d/p) = +1: root-split (4d-3)*y_{2d}^2 + 6*y_{2d} - 3 = 0 into two branches.
  - Top linear eliminations: y_{2d-1}, y_{2d-2} (when root-split).
  - Bottom linear eliminations: c_2 = -y_2^2/24 from [W^4], c_3 = -y_2*y_3/6 from [W^5].
"""
import argparse, pathlib, subprocess, sys, time
import sympy as sp


def sqrt_mod_p(a, p):
    roots = sp.ntheory.residue_ntheory.sqrt_mod(a % p, p, all_roots=True)
    if not roots:
        return None
    return sorted(set(roots))


def solve_linear_mod_p(eq, var, p):
    poly = sp.Poly(eq, var)
    if poly.degree() != 1:
        return None
    c1 = poly.nth(1)
    if not c1.is_number:
        return None
    c1_int = int(c1) % p
    if c1_int == 0:
        return None
    inv_c1 = pow(c1_int, p - 2, p)
    c0 = poly.nth(0)
    if c0.free_symbols:
        return sp.Poly((-c0 * inv_c1), *c0.free_symbols, modulus=p).as_expr()
    return sp.Integer((-int(c0) * inv_c1) % p)


def run_msolve(label, vnames, final_eqs, p, threads=4, timeout_s=180):
    inp = pathlib.Path(f"/tmp/{label}.ms")
    out = pathlib.Path(f"/tmp/{label}.out")
    lines = [", ".join(vnames), str(p)]
    for i, e in enumerate(final_eqs):
        s_eq = sp.sstr(e).replace("**", "^")
        lines.append(s_eq + ("," if i < len(final_eqs) - 1 else ""))
    inp.write_text("\n".join(lines) + "\n")
    t1 = time.monotonic()
    try:
        res = subprocess.run(
            ["msolve", "-f", str(inp), "-o", str(out), "-t", str(threads), "-v", "1"],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s,
        )
        dt = time.monotonic() - t1
        out_txt = out.read_text().strip() if out.exists() else ""
        is_empty = out_txt.startswith("[-1]")
        print(f"CERT {label} rc={res.returncode} elapsed={dt:.2f}s empty={is_empty} out={out_txt[:100]}", flush=True)
        return is_empty
    except subprocess.TimeoutExpired:
        print(f"CERT {label} TIMEOUT after {timeout_s}s", flush=True)
        return False


def certify_tilted_gamma1(d, p, n_top_elim=2, threads=4, timeout_s=180):
    assert sp.isprime(p) and p > max(3, 2 * d) and (4 * d - 3) % p != 0
    roots_sq = sqrt_mod_p(3 * d, p)
    W = sp.Symbol("W")
    cs = [sp.Symbol(f"c{k}") for k in range(2, d)]
    ys = [sp.Symbol(f"y{k}") for k in range(2, 2 * d)]
    y2d_sym = sp.Symbol(f"y{2 * d}")

    branches = []
    if roots_sq is not None and len(roots_sq) == 2:
        inv_a = pow((4 * d - 3) % p, p - 2, p)
        for idx, s in enumerate(roots_sq):
            rval = ((-3 + 2 * s) * inv_a) % p
            assert ((4 * d - 3) * rval * rval + 6 * rval - 3) % p == 0
            branches.append((f"r{idx}", sp.Integer(rval), False))
    else:
        branches.append(("unsplit", y2d_sym, True))

    all_ok = True
    for bname, y2d_val, is_unsplit in branches:
        t0 = time.monotonic()
        label = f"d{d}_tilted_gamma1_p{p}_{bname}"
        a = sum(cs[k - 2] * W**k for k in range(2, d)) + W**d
        Y = sum(ys[k - 2] * W**k for k in range(2, 2 * d)) + y2d_val * W**(2 * d)
        ode = sp.Poly(sp.expand(3 * (Y - a**2)**2 - 2 * W * Y * sp.diff(Y, W) - 24 * W**2 * a), W)
        all_vars = ys + ([y2d_sym] if is_unsplit else []) + list(reversed(cs))

        eq_by_deg = {}
        for k in range(ode.degree() + 1):
            c = ode.nth(k)
            if c != 0:
                p_c = sp.Poly(c, *all_vars, modulus=p).as_expr()
                if p_c != 0:
                    eq_by_deg[k] = p_c

        elim_subs = {}
        elim_vars = set()

        # Bottom eliminations: c2 from [W^4], c3 from [W^5]
        for ck, deg_eq in [(sp.Symbol("c2"), 4), (sp.Symbol("c3"), 5)]:
            if ck in all_vars and deg_eq in eq_by_deg:
                e = eq_by_deg[deg_eq].subs(elim_subs)
                sol = solve_linear_mod_p(e, ck, p)
                if sol is not None:
                    elim_subs[ck] = sol
                    elim_vars.add(ck)
                    del eq_by_deg[deg_eq]

        # Top eliminations when root-split: y_{2d-1}, y_{2d-2}
        if not is_unsplit:
            for step in range(1, n_top_elim + 1):
                yk = sp.Symbol(f"y{2 * d - step}")
                deg_eq = 4 * d - step
                if yk in all_vars and deg_eq in eq_by_deg:
                    e = eq_by_deg[deg_eq].subs(elim_subs)
                    sol = solve_linear_mod_p(e, yk, p)
                    if sol is not None:
                        elim_subs[yk] = sol
                        elim_vars.add(yk)
                        del eq_by_deg[deg_eq]

        rem_vars = [v for v in all_vars if v not in elim_vars]
        final_eqs = []
        for k in sorted(eq_by_deg.keys()):
            e = sp.Poly(eq_by_deg[k].subs(elim_subs), *rem_vars, modulus=p).as_expr()
            if e != 0:
                final_eqs.append(e)

        print(f"[{label}] eliminated {len(elim_vars)} vars -> {len(final_eqs)} eqs in {len(rem_vars)} vars (prep {time.monotonic()-t0:.2f}s)", flush=True)
        ok = run_msolve(label, [str(v) for v in rem_vars], final_eqs, p, threads=threads, timeout_s=timeout_s)
        all_ok = all_ok and ok

    print(f"SUMMARY tilted_gamma1 d={d} p={p} ALL_EMPTY={all_ok}", flush=True)
    return all_ok


def certify_tilted_delta1(d, p, n_top_elim=2, n_bot_elim=2, threads=4, timeout_s=180):
    assert sp.isprime(p) and p > max(3, 2 * d) and (4 * d - 3) % p != 0
    roots_sq = sqrt_mod_p(3 * d, p)
    assert roots_sq is not None and len(roots_sq) == 2
    inv_a = pow((4 * d - 3) % p, p - 2, p)
    V, m0 = sp.symbols("V m0")
    cs = [sp.Symbol(f"c{k}") for k in range(2, d)]
    ys = [sp.Symbol(f"y{k}") for k in range(3, 2 * d)]
    all_vars = ys + [m0] + list(reversed(cs))

    all_ok = True
    for idx, s in enumerate(roots_sq):
        t0 = time.monotonic()
        rval = ((-3 + 2 * s) * inv_a) % p
        label = f"d{d}_tilted_delta1_p{p}_r{idx}"
        a1 = -1 + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = -1 + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d)) + sp.Integer(rval) * V**(2 * d)
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * a1)
            - 3 * (a1**4 + 2 * a1**3 - 8 * m0 * V**2 * a1),
            V,
        )
        eq_by_deg = {}
        for k in range(ode.degree() + 1):
            c = ode.nth(k)
            if c != 0:
                p_c = sp.Poly(c, *all_vars, modulus=p).as_expr()
                if p_c != 0:
                    eq_by_deg[k] = p_c

        elim_subs = {}
        elim_vars = set()
        for step in range(1, n_top_elim + 1):
            yk = sp.Symbol(f"y{2 * d - step}")
            deg_eq = 4 * d - step
            if deg_eq in eq_by_deg:
                sol = solve_linear_mod_p(eq_by_deg[deg_eq].subs(elim_subs), yk, p)
                if sol is not None:
                    elim_subs[yk] = sol
                    elim_vars.add(yk)
                    del eq_by_deg[deg_eq]
        for step in range(n_bot_elim):
            yk = sp.Symbol(f"y{4 + step}")
            deg_eq = 4 + step
            if yk not in elim_vars and deg_eq in eq_by_deg:
                sol = solve_linear_mod_p(eq_by_deg[deg_eq].subs(elim_subs), yk, p)
                if sol is not None:
                    elim_subs[yk] = sol
                    elim_vars.add(yk)
                    del eq_by_deg[deg_eq]

        rem_vars = [v for v in all_vars if v not in elim_vars]
        final_eqs = []
        for k in sorted(eq_by_deg.keys()):
            e = sp.Poly(eq_by_deg[k].subs(elim_subs), *rem_vars, modulus=p).as_expr()
            if e != 0:
                final_eqs.append(e)
        print(f"[{label}] eliminated {len(elim_vars)} vars -> {len(final_eqs)} eqs in {len(rem_vars)} vars (prep {time.monotonic()-t0:.2f}s)", flush=True)
        ok = run_msolve(label, [str(v) for v in rem_vars], final_eqs, p, threads=threads, timeout_s=timeout_s)
        all_ok = all_ok and ok

    print(f"SUMMARY tilted_delta1 d={d} p={p} ALL_EMPTY={all_ok}", flush=True)
    return all_ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["tilted_gamma1", "tilted_delta1"], required=True)
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--timeout", type=int, default=180)
    args = ap.parse_args()
    if args.mode == "tilted_gamma1":
        ok = certify_tilted_gamma1(args.d, args.p, timeout_s=args.timeout)
    else:
        ok = certify_tilted_delta1(args.d, args.p, timeout_s=args.timeout)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
