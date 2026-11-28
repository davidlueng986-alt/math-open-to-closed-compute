#!/usr/bin/env python3
"""
Deterministic F_p msolve F4 certifier for SECANT-HEIGHT-FOUR-REALIZATION
(OPPOSITE-EDGE.md Eq. (83)) via Wave 3's Universal Finite-Prime Transfer Theorem.

For any d >= 2 and prime p > max(3, 2d) with p not dividing (4d - 3):
  - delta = 0 slice: I_orig_delta0 == [1] over F_p => PROVED empty over C.
  - all delta in C:  I_orig_all == [1] AND I_tilted_delta1 == [1] over F_p => PROVED empty over C.
"""
import argparse, pathlib, subprocess, sys, time
import sympy as sp


def build_h4_msolve_input(d: int, mode: str, p: int, out_path: pathlib.Path):
    t0 = time.monotonic()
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
    lines = [", ".join(vlist), str(p)]
    for i, e in enumerate(eqs):
        s = sp.sstr(e).replace("**", "^")
        lines.append(s + ("," if i < len(eqs) - 1 else ""))
    out_path.write_text("\n".join(lines) + "\n")
    dt = time.monotonic() - t0
    print(f"[BUILD d={d} mode={mode} p={p}] {len(vlist)} vars, {len(eqs)} eqs in {dt:.2f}s ({out_path.stat().st_size} bytes)", flush=True)


def run_case(d: int, mode: str, p: int, threads: int, timeout_s: int) -> bool:
    assert p > max(3, 2 * d) and (4 * d - 3) % p != 0, f"Ineligible prime p={p} for d={d}"
    label = f"d{d}_{mode}_p{p}"
    inp = pathlib.Path(f"/tmp/{label}.ms")
    out = pathlib.Path(f"/tmp/{label}.out")
    build_h4_msolve_input(d, mode, p, inp)

    t0 = time.monotonic()
    try:
        res = subprocess.run(
            ["msolve", "-f", str(inp), "-o", str(out), "-t", str(threads), "-g", "2", "-v", "1"],
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=timeout_s,
        )
        dt = time.monotonic() - t0
        txt = out.read_text().strip() if out.exists() else ""
        # In msolve -g 2, unit ideal outputs "[1]:" or "1" (single generator 1)
        is_unit = (res.returncode == 0) and (txt in ("[1]:", "[1]", "1", "1:") or txt.startswith("[1]"))
        print(f"CERT d={d} mode={mode} p={p} elapsed={dt:.2f}s rc={res.returncode} unit={is_unit} out={txt[:200]!r}", flush=True)
        if not is_unit:
            print(f"[{label} stdout tail]:\n{res.stdout[-1200:]}", flush=True)
        return is_unit
    except subprocess.TimeoutExpired:
        print(f"CERT d={d} mode={mode} p={p} TIMEOUT after {timeout_s}s", flush=True)
        return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", choices=["d7_all", "d8_frontier"], required=True)
    ap.add_argument("--threads", type=int, default=4)
    args = ap.parse_args()

    ok = True
    if args.suite == "d7_all":
        cases = [
            (5, "orig_all", 32003, 60),
            (5, "tilted_delta1", 32003, 60),
            (6, "orig_all", 32003, 180),
            (6, "tilted_delta1", 32003, 180),
            (7, "orig_delta0", 32003, 300),
            (7, "tilted_delta1", 32003, 420),
            (7, "orig_all", 32003, 420),
            (7, "tilted_delta1", 31991, 420),
            (7, "orig_all", 31991, 420),
        ]
    else:
        cases = [
            (8, "orig_delta0", 32003, 600),
            (8, "orig_delta0", 31991, 600),
            (8, "tilted_delta1", 32003, 600),
            (8, "orig_all", 32003, 600),
        ]

    for d, mode, p, tmo in cases:
        res = run_case(d, mode, p, args.threads, tmo)
        if not res:
            ok = False

    print(f"SUITE {args.suite} ALL_PASSED={ok}", flush=True)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
