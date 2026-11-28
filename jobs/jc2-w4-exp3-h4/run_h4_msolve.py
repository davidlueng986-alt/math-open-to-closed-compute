#!/usr/bin/env python3
"""
Certified F_p msolve F4 solver for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83))
using the Universal Finite-Prime Transfer Theorem (Wave 3, Lean 4.36.0 verified).
"""
import argparse, pathlib, subprocess, sys, time
import sympy as sp

def build_equations(d, mode, quadratic=False):
    V, delta, m0 = sp.symbols('V delta m0')
    cs = [sp.Symbol(f'c{k}') for k in range(2, d)]
    ys = [sp.Symbol(f'y{k}') for k in range(3, 2 * d + 1)]
    if mode == "orig_all":
        a1 = -delta + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y  = -delta**2 + 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * delta * a1 + 4 * V)
            - 3 * (a1**4 + 2 * delta * a1**3 + 4 * V * a1**2 - 8 * m0 * delta * V**2 * a1 + 16 * m0 * V**3),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)] + ["delta"]
        eqs = [sp.expand(ode.nth(k)) for k in range(ode.degree() + 1) if ode.nth(k) != 0]
    elif mode == "tilted_delta1":
        a1 = -1 + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y  = -1 + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * a1)
            - 3 * (a1**4 + 2 * a1**3 - 8 * m0 * V**2 * a1),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
        eqs = [sp.expand(ode.nth(k)) for k in range(ode.degree() + 1) if ode.nth(k) != 0]
    elif mode == "orig_delta0":
        a1 = sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y  = 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        if not quadratic:
            ode = sp.Poly(
                Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 4 * V)
                - 3 * (a1**4 + 4 * V * a1**2 + 16 * m0 * V**3),
                V,
            )
            vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
            eqs = [sp.expand(ode.nth(k)) for k in range(ode.degree() + 1) if ode.nth(k) != 0]
        else:
            As = [sp.Symbol(f'A{k}') for k in range(4, 2 * d)]
            A = sum(As[k - 4] * V**k for k in range(4, 2 * d)) + V**(2 * d)
            ode = sp.Poly(
                2 * V * Y * (sp.diff(Y, V) - 4) + 12 * V**2 - 48 * m0 * V**3 - 3 * (A - Y + 2 * V)**2,
                V,
            )
            a_rel = sp.Poly(A - a1**2, V)
            vlist = ([f"A{k}" for k in range(4, 2 * d)]
                     + [f"y{k}" for k in range(3, 2 * d + 1)]
                     + ["m0"]
                     + [f"c{k}" for k in range(d - 1, 1, -1)])
            eqs = ([sp.expand(ode.nth(k)) for k in range(ode.degree() + 1) if ode.nth(k) != 0]
                   + [sp.expand(a_rel.nth(k)) for k in range(a_rel.degree() + 1) if a_rel.nth(k) != 0])
    else:
        raise ValueError(f"Unknown mode: {mode}")
    return vlist, eqs

def run_msolve(d, mode, p, quadratic=False, threads=4, timeout_s=600):
    assert p > max(3, 2 * d) and (4 * d - 3) % p != 0, f"Ineligible prime {p} for d={d}"
    label = f"d{d}_{mode}_{'quad_' if quadratic else ''}p{p}"
    t0 = time.monotonic()
    vlist, eqs = build_equations(d, mode, quadratic=quadratic)
    inp = pathlib.Path(f"/tmp/{label}.ms")
    out = pathlib.Path(f"/tmp/{label}.out")
    lines = [", ".join(vlist), str(p)]
    for i, e in enumerate(eqs):
        s = sp.sstr(e).replace("**", "^")
        lines.append(s + ("," if i < len(eqs) - 1 else ""))
    inp.write_text("\n".join(lines) + "\n")
    print(f"[{label}] Built {len(eqs)} eqs in {len(vlist)} vars ({inp.stat().st_size} bytes) in {time.monotonic()-t0:.2f}s", flush=True)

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
            print(res.stdout[-1500:], flush=True)
        return is_empty
    except subprocess.TimeoutExpired:
        print(f"CERT {label} TIMEOUT after {timeout_s}s", flush=True)
        return False

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--mode", required=True)
    ap.add_argument("--p", type=int, default=32003)
    ap.add_argument("--quadratic", action="store_true")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=600)
    args = ap.parse_args()
    ok = run_msolve(args.d, args.mode, args.p, quadratic=args.quadratic, threads=args.threads, timeout_s=args.timeout)
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
