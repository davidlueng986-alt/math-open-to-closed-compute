#!/usr/bin/env python3
"""
Fast msolve 0.9.4 F4 runner for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83))
under the Universal Finite-Prime Transfer Theorem (eligible primes p = 32003, 31991).

Modes:
  - orig_delta0:   delta = 0 original denominator-free ODE (Y = 4X)
  - tilted_delta1: weight-homogeneous tilted ODE with delta = 1
  - orig_all:      general delta original denominator-free ODE (Y = 4X)

Usage:
  python3 run_h4_msolve.py <d> <mode> <prime> [timeout_s]
"""
import os
import subprocess
import sys
import time
import sympy as sp


def build_h4_system(d: int, mode: str, p: int):
    V, delta, m0 = sp.symbols('V delta m0')
    cs = [sp.Symbol(f'c{k}') for k in range(2, d)]
    ys = [sp.Symbol(f'y{k}') for k in range(3, 2 * d + 1)]

    if mode == "orig_all":
        a1 = -delta + sum(cs[k - 2] * V ** k for k in range(2, d)) + V ** d
        Y = -delta ** 2 + 4 * V + 12 * m0 * V ** 2 + sum(ys[k - 3] * V ** k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1 ** 2 + 6 * delta * a1 + 4 * V)
            - 3 * (a1 ** 4 + 2 * delta * a1 ** 3 + 4 * V * a1 ** 2 - 8 * m0 * delta * V ** 2 * a1 + 16 * m0 * V ** 3),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)] + ["delta"]
    elif mode == "tilted_delta1":
        a1 = -1 + sum(cs[k - 2] * V ** k for k in range(2, d)) + V ** d
        Y = -1 + 12 * m0 * V ** 2 + sum(ys[k - 3] * V ** k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1 ** 2 + 6 * a1)
            - 3 * (a1 ** 4 + 2 * a1 ** 3 - 8 * m0 * V ** 2 * a1),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
    elif mode == "orig_delta0":
        a1 = sum(cs[k - 2] * V ** k for k in range(2, d)) + V ** d
        Y = 4 * V + 12 * m0 * V ** 2 + sum(ys[k - 3] * V ** k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1 ** 2 + 4 * V)
            - 3 * (a1 ** 4 + 4 * V * a1 ** 2 + 16 * m0 * V ** 3),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
    else:
        raise ValueError(f"Unknown mode: {mode}")

    sym_vars = [sp.Symbol(v) for v in vlist]
    eqs = []
    for k in range(ode.degree() + 1):
        c = ode.nth(k)
        if c != 0:
            poly_mod = sp.Poly(sp.expand(c), *sym_vars, modulus=p)
            if not poly_mod.is_zero:
                eqs.append(sp.sstr(poly_mod.as_expr()).replace("**", "^"))
    return vlist, eqs


def run_case(d: int, mode: str, p: int, timeout_s: int = 900, threads: int = 4):
    t0 = time.monotonic()
    vlist, eqs = build_h4_system(d, mode, p)
    inp = f"/tmp/h4_d{d}_{mode}_p{p}.ms"
    out = f"/tmp/h4_d{d}_{mode}_p{p}.out"
    with open(inp, "w") as f:
        f.write(", ".join(vlist) + "\n")
        f.write(f"{p}\n")
        for i, e in enumerate(eqs):
            f.write(e + (",\n" if i < len(eqs) - 1 else "\n"))
    build_dt = time.monotonic() - t0
    print(f"[d={d} mode={mode} p={p}] Built {len(vlist)} vars, {len(eqs)} eqs in {build_dt:.2f}s (file={os.path.getsize(inp)}B)", flush=True)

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
        print(f"CERT_MSOLVE d={d} mode={mode} p={p} elapsed={dt:.2f}s rc={proc.returncode} unit={is_unit} out={res[:120]}", flush=True)
        if not is_unit:
            if proc.stderr.strip():
                print(f"STDERR: {proc.stderr.strip()[:300]}", flush=True)
            return False
        return True
    except subprocess.TimeoutExpired:
        print(f"CERT_MSOLVE d={d} mode={mode} p={p} TIMEOUT after {timeout_s}s", flush=True)
        return False


if __name__ == "__main__":
    d = int(sys.argv[1])
    mode = sys.argv[2]
    p = int(sys.argv[3])
    timeout_s = int(sys.argv[4]) if len(sys.argv) > 4 else 900
    ok = run_case(d, mode, p, timeout_s=timeout_s)
    sys.exit(0 if ok else 1)
