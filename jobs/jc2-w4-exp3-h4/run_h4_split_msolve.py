#!/usr/bin/env python3
"""
Fast Root-Split + Exact-Elimination Certified F_p msolve F4 Solver
for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83)).

For any prime p > max(3, 2*d) with p ∤ (4*d - 3) and Legendre(3*d, p) = +1:
  (4*d - 3)*y_{2d}^2 + 6*y_{2d} - 3 = 0 splits into TWO distinct roots r_+, r_- in F_p.
  I = <1> in F_p[...] iff both branches y_{2d} = r_+ and y_{2d} = r_- give <1>.
  Exact triangular polynomial eliminations (top: y_{2d-1}, y_{2d-2}; bottom: y_3, y_4, ...)
  preserve the ideal quotient ring up to isomorphism (100% lossless).
"""
import argparse, pathlib, subprocess, sys, time
import sympy as sp

def sqrt_mod_p(a, p):
    # Tonelli-Shanks via sympy
    roots = sp.ntheory.residue_ntheory.sqrt_mod(a % p, p, all_roots=True)
    assert roots and len(roots) == 2, f"{a} is not a QR mod {p}"
    return sorted(roots)

def solve_linear_mod_p(eq, var, p):
    """If eq is linear in var with nonzero constant coeff in F_p, return expr = var mod p."""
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
    return sp.Poly((-c0 * inv_c1), *c0.free_symbols, modulus=p).as_expr() if c0.free_symbols else sp.Integer((-int(c0) * inv_c1) % p)

def build_and_run_branch(d, mode, p, root_idx, n_top_elim=2, n_bot_elim=2, threads=4, timeout_s=450):
    assert sp.isprime(p) and p > max(3, 2 * d) and (4 * d - 3) % p != 0
    # Compute the two roots of (4*d - 3)*y^2 + 6*y - 3 = 0 mod p:
    # y = (-3 +- 2*sqrt(3*d)) / (4*d - 3)
    s = sqrt_mod_p(3 * d, p)[root_idx]
    inv_a = pow((4 * d - 3) % p, p - 2, p)
    r_val = ((-3 + 2 * s) * inv_a) % p
    assert ((4 * d - 3) * r_val * r_val + 6 * r_val - 3) % p == 0

    label = f"d{d}_{mode}_p{p}_r{root_idx}"
    t0 = time.monotonic()

    V, delta, m0 = sp.symbols('V delta m0')
    cs = [sp.Symbol(f'c{k}') for k in range(2, d)]
    ys = [sp.Symbol(f'y{k}') for k in range(3, 2 * d)]  # y_3 .. y_{2d-1}; y_{2d} = r_val
    y2d = sp.Integer(r_val)

    if mode == "orig_all":
        a1 = -delta + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y  = -delta**2 + 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d)) + y2d * V**(2 * d)
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * delta * a1 + 4 * V)
            - 3 * (a1**4 + 2 * delta * a1**3 + 4 * V * a1**2 - 8 * m0 * delta * V**2 * a1 + 16 * m0 * V**3),
            V,
        )
        all_vars = ys + [m0] + list(reversed(cs)) + [delta]
    elif mode == "tilted_delta1":
        a1 = -1 + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y  = -1 + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d)) + y2d * V**(2 * d)
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * a1)
            - 3 * (a1**4 + 2 * a1**3 - 8 * m0 * V**2 * a1),
            V,
        )
        all_vars = ys + [m0] + list(reversed(cs))
    elif mode == "orig_delta0":
        a1 = sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y  = 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d)) + y2d * V**(2 * d)
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 4 * V)
            - 3 * (a1**4 + 4 * V * a1**2 + 16 * m0 * V**3),
            V,
        )
        all_vars = ys + [m0] + list(reversed(cs))
    else:
        raise ValueError(mode)

    # Extract nonzero mod-p equations indexed by degree k
    eq_by_deg = {}
    for k in range(ode.degree() + 1):
        c = ode.nth(k)
        if c != 0:
            p_c = sp.Poly(c, *all_vars, modulus=p).as_expr()
            if p_c != 0:
                eq_by_deg[k] = p_c

    elim_subs = {}
    elim_vars = set()

    # 1. Top eliminations: y_{2d-1} from [V^{4d-1}], y_{2d-2} from [V^{4d-2}], ...
    for step in range(1, n_top_elim + 1):
        yk = sp.Symbol(f'y{2 * d - step}')
        deg_eq = 4 * d - step
        if deg_eq in eq_by_deg:
            e = eq_by_deg[deg_eq].subs(elim_subs)
            sol = solve_linear_mod_p(e, yk, p)
            if sol is not None:
                elim_subs[yk] = sol
                elim_vars.add(yk)
                del eq_by_deg[deg_eq]

    # 2. Bottom eliminations:
    # - orig_delta0: y3 from [V^4], y4 from [V^5], ...
    # - tilted_delta1: y4 from [V^4], y5 from [V^5], ...
    # - orig_all: y3 from [V^4] (linear in y3 with coeff 12!), y4 from [V^5] (linear in y4 with coeff 20!)
    bot_targets = []
    if mode in ("orig_delta0", "orig_all"):
        for step in range(n_bot_elim):
            bot_targets.append((sp.Symbol(f'y{3 + step}'), 4 + step))
    elif mode == "tilted_delta1":
        for step in range(n_bot_elim):
            bot_targets.append((sp.Symbol(f'y{4 + step}'), 4 + step))

    for yk, deg_eq in bot_targets:
        if yk not in elim_vars and deg_eq in eq_by_deg:
            e = eq_by_deg[deg_eq].subs(elim_subs)
            sol = solve_linear_mod_p(e, yk, p)
            if sol is not None:
                elim_subs[yk] = sol
                elim_vars.add(yk)
                del eq_by_deg[deg_eq]

    rem_vars = [v for v in all_vars if v not in elim_vars]
    vnames = [str(v) for v in rem_vars]
    final_eqs = []
    for k in sorted(eq_by_deg.keys()):
        e = sp.Poly(eq_by_deg[k].subs(elim_subs), *rem_vars, modulus=p).as_expr()
        if e != 0:
            final_eqs.append(e)

    inp = pathlib.Path(f"/tmp/{label}.ms")
    out = pathlib.Path(f"/tmp/{label}.out")
    lines = [", ".join(vnames), str(p)]
    for i, e in enumerate(final_eqs):
        s_eq = sp.sstr(e).replace("**", "^")
        lines.append(s_eq + ("," if i < len(final_eqs) - 1 else ""))
    inp.write_text("\n".join(lines) + "\n")
    print(f"[{label}] y2d={r_val}, eliminated {len(elim_vars)} vars -> {len(final_eqs)} eqs in {len(vnames)} vars ({inp.stat().st_size} bytes) in {time.monotonic()-t0:.2f}s", flush=True)

    t1 = time.monotonic()
    try:
        res = subprocess.run(
            ["msolve", "-f", str(inp), "-o", str(out), "-t", str(threads), "-v", "1"],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s,
        )
        dt = time.monotonic() - t1
        out_txt = out.read_text().strip() if out.exists() else ""
        is_empty = out_txt.startswith("[-1]")
        print(f"CERT {label} rc={res.returncode} elapsed={dt:.2f}s empty={is_empty} out={out_txt[:120]}", flush=True)
        if not is_empty:
            print(res.stdout[-1200:], flush=True)
        return is_empty
    except subprocess.TimeoutExpired:
        print(f"CERT {label} TIMEOUT after {timeout_s}s", flush=True)
        return False

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--mode", required=True)
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--top", type=int, default=2)
    ap.add_argument("--bot", type=int, default=2)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=450)
    args = ap.parse_args()
    ok0 = build_and_run_branch(args.d, args.mode, args.p, 0, args.top, args.bot, args.threads, args.timeout)
    ok1 = build_and_run_branch(args.d, args.mode, args.p, 1, args.top, args.bot, args.threads, args.timeout)
    print(f"SUMMARY d={args.d} mode={args.mode} p={args.p} both_branches_empty={ok0 and ok1}", flush=True)
    sys.exit(0 if (ok0 and ok1) else 1)

if __name__ == "__main__":
    main()
