#!/usr/bin/env python3
"""
Wave 4 Explorer 1 — Certified F_p msolve (F4) Transfer-Theorem Runner
for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83)).

By Wave 3's Universal Finite-Prime Transfer Theorem (Height4TransferAllD.lean,
Run 46145645325), for any d >= 2 and any prime p > max(3, 2*d) with p ∤ (4*d - 3):
  - delta = 0: G(I_orig_delta0) = [1] over F_p  ==>  NO solution over C (PROVED).
  - All delta: G(I_orig_all) = [1] AND G(I_tilted_delta1) = [1] over F_p
               ==>  NO solution over C for ANY delta in C (PROVED).
"""
import argparse
import os
import subprocess
import sys
import time
import sympy as sp


def build_system(d, mode, p, quad_aux=False):
    V, delta, m0 = sp.symbols("V delta m0")
    cs = [sp.Symbol(f"c{k}") for k in range(2, d)]
    ys = [sp.Symbol(f"y{k}") for k in range(3, 2 * d + 1)]

    if mode == "orig_all":
        a1 = -delta + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = -delta**2 + 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)] + ["delta"]
        if not quad_aux:
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * delta * a1 + 4 * V)
                - 3 * (a1**4 + 2 * delta * a1**3 + 4 * V * a1**2 - 8 * m0 * delta * V**2 * a1 + 16 * m0 * V**3),
                V,
            )
            extra_eqs = []
        else:
            # Exact degree-2 reformulation: A(V) = a1(V)^2 (triangular linear elimination of A_k)
            As = [sp.Symbol(f"A{k}") for k in range(0, 2 * d)]
            A = sum(As[k] * V**k for k in range(0, 2 * d)) + V**(2 * d)
            a1sq_poly = sp.Poly(sp.expand(a1**2 - A), V)
            extra_eqs = [sp.expand(a1sq_poly.nth(k)) for k in range(0, 2 * d)]
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * A + 6 * delta * a1 + 4 * V)
                - 3 * (A**2 + 2 * delta * A * a1 + 4 * V * A - 8 * m0 * delta * V**2 * a1 + 16 * m0 * V**3),
                V,
            )
            vlist = [f"A{k}" for k in range(0, 2 * d)] + vlist
    elif mode == "tilted_delta1":
        a1 = -1 + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = -1 + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
        if not quad_aux:
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * a1)
                - 3 * (a1**4 + 2 * a1**3 - 8 * m0 * V**2 * a1),
                V,
            )
            extra_eqs = []
        else:
            As = [sp.Symbol(f"A{k}") for k in range(0, 2 * d)]
            A = sum(As[k] * V**k for k in range(0, 2 * d)) + V**(2 * d)
            a1sq_poly = sp.Poly(sp.expand(a1**2 - A), V)
            extra_eqs = [sp.expand(a1sq_poly.nth(k)) for k in range(0, 2 * d)]
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * A + 6 * a1)
                - 3 * (A**2 + 2 * A * a1 - 8 * m0 * V**2 * a1),
                V,
            )
            vlist = [f"A{k}" for k in range(0, 2 * d)] + vlist
    elif mode == "orig_delta0":
        a1 = sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
        if not quad_aux:
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 4 * V)
                - 3 * (a1**4 + 4 * V * a1**2 + 16 * m0 * V**3),
                V,
            )
            extra_eqs = []
        else:
            As = [sp.Symbol(f"A{k}") for k in range(4, 2 * d)]
            A = sum(As[k - 4] * V**k for k in range(4, 2 * d)) + V**(2 * d)
            a1sq_poly = sp.Poly(sp.expand(a1**2 - A), V)
            extra_eqs = [sp.expand(a1sq_poly.nth(k)) for k in range(4, 2 * d)]
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * A + 4 * V)
                - 3 * (A**2 + 4 * V * A + 16 * m0 * V**3),
                V,
            )
            vlist = [f"A{k}" for k in range(4, 2 * d)] + vlist
    else:
        raise ValueError(f"Unknown mode: {mode}")

    eqs = [sp.expand(ode.nth(k)) for k in range(ode.degree() + 1) if ode.nth(k) != 0] + extra_eqs
    # Reduce integer coefficients mod p cleanly
    syms = [sp.Symbol(v) for v in vlist]
    mod_eqs = []
    for e in eqs:
        pe = sp.Poly(e, *syms, modulus=p)
        if not pe.is_zero:
            mod_eqs.append(sp.sstr(pe.as_expr()).replace("**", "^"))
    return vlist, mod_eqs


def run_msolve(d, mode, p, quad_aux=False, timeout_s=600, threads=4):
    tag = f"d{d}_{mode}_p{p}" + ("_quad" if quad_aux else "")
    vlist, eqs = build_system(d, mode, p, quad_aux=quad_aux)
    inp = f"/tmp/{tag}.ms"
    out = f"/tmp/{tag}.out"
    with open(inp, "w") as f:
        f.write(", ".join(vlist) + "\n")
        f.write(f"{p}\n")
        for i, e in enumerate(eqs):
            f.write(e + (",\n" if i < len(eqs) - 1 else "\n"))
    print(f"[{tag}] {len(vlist)} vars, {len(eqs)} eqs, p={p}, file={os.path.getsize(inp)} bytes", flush=True)
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["msolve", "-g", "2", "-t", str(threads), "-f", inp, "-o", out],
            capture_output=True, text=True, timeout=timeout_s,
        )
        dt = time.monotonic() - t0
        res = open(out).read().strip() if os.path.exists(out) else "(no output)"
        is_unit = ("1:" in res or res.strip() == "[1]:" or res.strip().startswith("1\n") or res.strip() == "1" or res.strip() == "[-1]:")
        print(f"[{tag}] DONE in {dt:.2f}s (rc={proc.returncode}) UNIT={is_unit}", flush=True)
        print(f"[{tag}] GB_OUT: {res[:300]}", flush=True)
        return is_unit
    except subprocess.TimeoutExpired:
        print(f"[{tag}] TIMEOUT after {timeout_s}s", flush=True)
        return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--mode", choices=["orig_delta0", "tilted_delta1", "orig_all"], required=True)
    ap.add_argument("--primes", default="32003,31991")
    ap.add_argument("--quad", action="store_true")
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args()

    all_ok = True
    for p_str in args.primes.split(","):
        p = int(p_str.strip())
        ok = run_msolve(args.d, args.mode, p, quad_aux=args.quad, timeout_s=args.timeout)
        all_ok = all_ok and ok
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
