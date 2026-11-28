#!/usr/bin/env python3
"""
Root-split + lossless triangular linear elimination msolve 0.9.4 F4 runner
for SECANT-HEIGHT-FOUR-REALIZATION (OPPOSITE-EDGE.md Eq. (83)) at d = 8.

Uses Transfer-Theorem-eligible primes p = 31991 and p = 31973 where
29 * y16^2 + 6 * y16 - 3 = 0 splits into two distinct roots in F_p:
  p = 31991: roots 29245, 20396
  p = 31973: roots 12188, 1042

Usage:
  python3 run_d8_msolve.py <mode> <prime> <root_idx:0|1> <elim_level:5|7> [timeout_s]
"""
import os
import subprocess
import sys
import time
import sympy as sp

ROOTS = {
    31991: (29245, 20396),
    31973: (12188, 1042),
}


def solve_linear_mod_p(expr, var, p):
    poly = sp.Poly(sp.expand(expr), var)
    assert poly.degree() == 1, f"Expected degree 1 in {var}, got {poly.degree()}"
    lc = int(poly.LC()) % p
    assert lc != 0, f"Zero leading coeff for {var} mod {p}"
    inv = pow(lc, -1, p)
    rhs = sp.expand(-poly.nth(0) * inv)
    if rhs.free_symbols:
        return sp.Poly(rhs, *sorted(rhs.free_symbols, key=str), modulus=p).as_expr()
    return sp.Integer(int(rhs) % p)


def build_d8_system(mode: str, p: int, root_val: int, elim_level: int):
    d = 8
    V, m0 = sp.symbols("V m0")
    cs = [sp.Symbol(f"c{k}") for k in range(2, d)]
    ys = [sp.Symbol(f"y{k}") for k in range(3, 2 * d + 1)]

    if mode == "orig_delta0":
        a1 = sum(cs[k - 2] * V ** k for k in range(2, d)) + V ** d
        Y = 4 * V + 12 * m0 * V ** 2 + sum(ys[k - 3] * V ** k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1 ** 2 + 4 * V)
            - 3 * (a1 ** 4 + 4 * V * a1 ** 2 + 16 * m0 * V ** 3),
            V,
        )
        if elim_level == 5:
            elim_list = [(4, ys[0]), (5, ys[1]), (31, ys[12]), (30, ys[11]), (29, ys[10])]
        elif elim_level == 7:
            elim_list = [
                (4, ys[0]), (5, ys[1]), (6, ys[2]),
                (31, ys[12]), (30, ys[11]), (29, ys[10]), (28, ys[9]),
            ]
        else:
            raise ValueError(f"Unsupported elim_level={elim_level}")
    elif mode == "tilted_delta1":
        a1 = -1 + sum(cs[k - 2] * V ** k for k in range(2, d)) + V ** d
        Y = -1 + 12 * m0 * V ** 2 + sum(ys[k - 3] * V ** k for k in range(3, 2 * d + 1))
        ode = sp.Poly(
            Y * (2 * V * sp.diff(Y, V) - 3 * Y + 6 * a1 ** 2 + 6 * a1)
            - 3 * (a1 ** 4 + 2 * a1 ** 3 - 8 * m0 * V ** 2 * a1),
            V,
        )
        # In tilted_delta1, V^31..V^28 are strictly linear in y15..y12 (with y16 fixed)
        if elim_level == 5:
            elim_list = [(31, ys[12]), (30, ys[11]), (29, ys[10]), (28, ys[9]), (27, ys[8])]
        elif elim_level == 7:
            elim_list = [
                (31, ys[12]), (30, ys[11]), (29, ys[10]),
                (28, ys[9]), (27, ys[8]), (26, ys[7]), (25, ys[6]),
            ]
        else:
            raise ValueError(f"Unsupported elim_level={elim_level}")
    else:
        raise ValueError(f"Unknown mode: {mode}")

    cur_subs = {ys[-1]: sp.Integer(root_val)}
    used_k = {32}
    # Verify root satisfies V^32 == 0 mod p
    v32_check = int(ode.nth(32).subs(cur_subs)) % p
    assert v32_check == 0, f"Root {root_val} failed V^32 check mod {p}: {v32_check}"

    for k, var in elim_list:
        e = ode.nth(k).subs(cur_subs)
        cur_subs[var] = solve_linear_mod_p(e, var, p)
        used_k.add(k)

    rem_vars = [v for v in (ys + [m0] + list(reversed(cs))) if v not in cur_subs]
    vlist = [str(v) for v in rem_vars]
    eqs = []
    for k in range(ode.degree() + 1):
        if k in used_k:
            continue
        c = ode.nth(k)
        if c == 0:
            continue
        c_sub = sp.expand(c.subs(cur_subs))
        pe = sp.Poly(c_sub, *rem_vars, modulus=p)
        if not pe.is_zero:
            eqs.append(sp.sstr(pe.as_expr()).replace("**", "^"))
    return vlist, eqs


def run_case(mode: str, p: int, root_idx: int, elim_level: int, timeout_s: int = 900, threads: int = 4):
    root_val = ROOTS[p][root_idx]
    t0 = time.monotonic()
    vlist, eqs = build_d8_system(mode, p, root_val, elim_level)
    tag = f"d8_{mode}_p{p}_r{root_idx}_e{elim_level}"
    inp = f"/tmp/{tag}.ms"
    out = f"/tmp/{tag}.out"
    with open(inp, "w") as f:
        f.write(", ".join(vlist) + "\n")
        f.write(f"{p}\n")
        for i, e in enumerate(eqs):
            f.write(e + (",\n" if i < len(eqs) - 1 else "\n"))
    build_dt = time.monotonic() - t0
    print(
        f"[{tag}] root={root_val} vars={len(vlist)} eqs={len(eqs)} "
        f"built in {build_dt:.2f}s ({os.path.getsize(inp)}B)",
        flush=True,
    )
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
        is_unit = res == "[-1]:"
        print(
            f"CERT_MSOLVE {tag} elapsed={dt:.2f}s rc={proc.returncode} "
            f"unit={is_unit} out={res[:120]}",
            flush=True,
        )
        if not is_unit and proc.stderr.strip():
            print(f"STDERR: {proc.stderr.strip()[:300]}", flush=True)
        return is_unit
    except subprocess.TimeoutExpired:
        print(f"CERT_MSOLVE {tag} TIMEOUT after {timeout_s}s", flush=True)
        return False


if __name__ == "__main__":
    mode = sys.argv[1]
    p = int(sys.argv[2])
    root_idx = int(sys.argv[3])
    elim_level = int(sys.argv[4])
    timeout_s = int(sys.argv[5]) if len(sys.argv) > 5 else 900
    ok = run_case(mode, p, root_idx, elim_level, timeout_s=timeout_s)
    sys.exit(0 if ok else 1)
