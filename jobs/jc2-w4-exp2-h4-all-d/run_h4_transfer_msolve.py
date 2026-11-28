#!/usr/bin/env python3
"""
Wave 4 Explorer 2: Universal Finite-Prime Transfer Certificates for
SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83)) at d = 7 (all delta) and d = 8.

Uses msolve F4 (-g 2 -t 4) over eligible primes p = 32003 and p = 31991
(Lean-certified eligible for all 2 <= d <= 15 in Height4TransferAllD.lean, Run 46145645325).
"""
import argparse
import os
import subprocess
import sys
import time
import sympy as sp


def build_ideal(d: int, mode: str):
    """Build the EXACT Transfer-Theorem ideal from Height4TransferAllD.lean."""
    V, delta, m0 = sp.symbols("V delta m0")
    cs = [sp.Symbol(f"c{k}") for k in range(2, d)]
    ys = [sp.Symbol(f"y{k}") for k in range(3, 2 * d + 1)]

    if mode == "orig_all":
        a1 = -delta + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = -delta**2 + 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * delta * a1 + 4 * V)
            - 3 * (a1**4 + 2 * delta * a1**3 + 4 * V * a1**2 - 8 * m0 * delta * V**2 * a1 + 16 * m0 * V**3),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)] + ["delta"]
    elif mode == "tilted_delta1":
        a1 = -1 + sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = -1 + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 6 * a1)
            - 3 * (a1**4 + 2 * a1**3 - 8 * m0 * V**2 * a1),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
    elif mode == "orig_delta0":
        a1 = sum(cs[k - 2] * V**k for k in range(2, d)) + V**d
        Y = 4 * V + 12 * m0 * V**2 + sum(ys[k - 3] * V**k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1**2 + 4 * V)
            - 3 * (a1**4 + 4 * V * a1**2 + 16 * m0 * V**3),
            V,
        )
        vlist = [f"y{k}" for k in range(3, 2 * d + 1)] + ["m0"] + [f"c{k}" for k in range(d - 1, 1, -1)]
    else:
        raise ValueError(f"Unknown mode: {mode}")

    eqs = [sp.expand(ode.nth(k)) for k in range(ode.degree() + 1) if ode.nth(k) != 0]
    return vlist, eqs


def run_msolve(d: int, mode: str, p: int, threads: int, timeout_s: int):
    t0 = time.time()
    vlist, eqs = build_ideal(d, mode)
    build_t = time.time() - t0
    in_file = f"d{d}_{mode}_p{p}.ms"
    out_file = f"d{d}_{mode}_p{p}.out"
    with open(in_file, "w") as f:
        f.write(", ".join(vlist) + "\n")
        f.write(f"{p}\n")
        for idx, eq in enumerate(eqs):
            s = sp.sstr(eq).replace("**", "^")
            sep = "," if idx + 1 < len(eqs) else ""
            f.write(f"{s}{sep}\n")
    size_bytes = os.path.getsize(in_file)
    print(f"[d={d} mode={mode} p={p}] Built {len(vlist)} vars, {len(eqs)} eqs ({size_bytes} B) in {build_t:.2f}s", flush=True)

    t1 = time.time()
    try:
        res = subprocess.run(
            ["msolve", "-g", "2", "-t", str(threads), "-f", in_file, "-o", out_file],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        print(f"[d={d} mode={mode} p={p}] TIMEOUT after {timeout_s}s", flush=True)
        return False

    elapsed = time.time() - t1
    out_text = open(out_file).read().strip() if os.path.exists(out_file) else ""
    preview = out_text[:300].replace("\n", " ")
    # msolve -g 2 outputs a single polynomial "1" (possibly with header/trailing colon) for unit ideal
    lines = [ln.strip() for ln in out_text.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    # Last non-comment line or token check:
    is_unit = (res.returncode == 0) and (len(lines) >= 1) and (lines[-1].rstrip(":, ") in ("1", "[1]"))
    print(f"CERT_MSOLVE d={d} mode={mode} p={p} rc={res.returncode} elapsed={elapsed:.2f}s is_unit={is_unit} out_preview={preview}", flush=True)
    if res.stderr.strip():
        print(f"  stderr: {res.stderr.strip()[:300]}", flush=True)
    return is_unit


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--modes", nargs="+", required=True)
    ap.add_argument("--primes", nargs="+", type=int, default=[32003])
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=900)
    args = ap.parse_args()

    all_ok = True
    for mode in args.modes:
        for p in args.primes:
            ok = run_msolve(args.d, mode, p, args.threads, args.timeout)
            all_ok = all_ok and ok
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
