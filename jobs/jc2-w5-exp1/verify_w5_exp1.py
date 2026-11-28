#!/usr/bin/env python3
"""
Wave 5 Explorer 1 — Independent SymPy Verification Suite for JACOBIAN-C2.
"""
from fractions import Fraction
import time
import sympy as sp


def verify_coupled_char3():
    print("[1] Verifying Coupled Char-3 System (d = 5, 8, 11, all q) and Infinite t = 0 Family...")
    W = sp.Symbol("W")
    v0, v1, v2 = sp.symbols("v0 v1 v2")
    V = v0 + v1 * W + v2 * W**2
    e1 = sp.Poly(sp.expand(1 * (1 - W**2 * V**12) - 1**3 - W**2 * (-V**4)**3), W, v0, v1, v2, modulus=3)
    e2 = sp.Poly(sp.expand((1 - W**2 * V**12) * 1 - 1 + W**2 * 1 * (V**3)**4), W, v0, v1, v2, modulus=3)
    assert e1.is_zero and e2.is_zero
    print("  PASS: Infinite t=0 sharpness family verified identically in F_3[W, v0, v1, v2].")

    for k, q in [(3, 0), (5, 0), (7, 1), (7, 0)]:
        t0 = time.monotonic()
        s = k - 2 - 4 * q
        b = (2 * k + 2 + 4 * q) // 4
        t = k - b
        d = (3 * k + 1) // 2
        bs = [1] + [sp.Symbol(f"b{i}") for i in range(1, b + 1)]
        ts = [1] + [sp.Symbol(f"t{i}") for i in range(1, t + 1)]
        ss = [1] + [sp.Symbol(f"s{i}") for i in range(1, s + 1)]
        rs = [sp.Symbol(f"r{i}") for i in range(t)]
        ls = [sp.Symbol(f"l{i}") for i in range(q + 1)]
        B_p = sum(bs[i] * W**i for i in range(b + 1))
        T_p = sum(ts[i] * W**i for i in range(t + 1))
        S_p = sum(ss[i] * W**i for i in range(s + 1))
        R_p = sum(rs[i] * W**i for i in range(t))
        L_p = sum(ls[i] * W**i for i in range(q + 1))

        all_vars = bs[1:] + ts[1:] + ss[1:] + rs + ls
        eq1 = sp.Poly(sp.expand(S_p * B_p - T_p**3 - W**2 * R_p**3), W)
        eq2 = sp.Poly(sp.expand(B_p * T_p - 1 + W**2 * S_p * L_p**4), W)
        subs = {ts[-1]: 1}
        polys = []
        for poly in (eq1, eq2):
            for j in range(poly.degree() + 1):
                expr = sp.Poly(poly.nth(j).subs(subs), *all_vars, modulus=3).as_expr()
                if expr != 0:
                    polys.append(expr)
        z = sp.Symbol("z")
        nz_prod = bs[-1] * ss[-1] * ls[-1]
        rem_vars = [v for v in all_vars if v not in subs] + [z]
        gb = sp.groebner(polys + [1 - z * nz_prod], *rem_vars, modulus=3, order="grevlex")
        assert list(gb) == [1], f"Failed for (k,q)=({k},{q})"
        print(f"  PROVED (F_3-GB=[1], {time.monotonic()-t0:.2f}s): d={d} (k={k}, q={q}, s={s}, b={b}, t={t})")


def verify_d8_transfer_primes():
    print("\n[2] Verifying d = 8 Transfer-Eligible Root-Splitting Primes...")
    for p, r1, r2 in [(31991, 20396, 29245), (31973, 12188, 1042)]:
        assert sp.isprime(p) and p > 16 and p % 29 != 0
        assert (29 * r1 * r1 + 6 * r1 - 3) % p == 0
        assert (29 * r2 * r2 + 6 * r2 - 3) % p == 0
        assert r1 != r2
        print(f"  PASS: p={p} prime, p > 16, p not| 29, roots=({r1}, {r2})")


def exact_bin_loss(p, two_m, L, i):
    m = two_m // 2
    pi = p**i
    best = None
    for k in range(5, m + 1):
        lo = (L + 1) * k
        n = ((lo + pi - 1) // pi) * pi
        if n > p**3:
            continue
        loss = n - L * k - 1
        if best is None or loss < best:
            best = loss
    return best


def verify_last_edge_prime_cubes():
    print("\n[3] Verifying LAST-EDGE-RESIDUES §16 (N = p^3, j_T = 4) Exact Bin-Loss Closures...")
    closed_6 = [
        (7, 38, 9, 6, 16),
        (7, 18, 19, 6, 13),
        (11, 38, 35, 7, 12),
        (19, 54, 127, 9, 26),
        (23, 158, 77, 5, 36),
        (23, 154, 79, 8, 30),
    ]
    for p, two_m, L, exp_g1, exp_g2 in closed_6:
        assert two_m * L == p**3 - 1
        g1 = exact_bin_loss(p, two_m, L, 1)
        g2 = exact_bin_loss(p, two_m, L, 2)
        assert g1 == exp_g1 and g2 == exp_g2
        A = (two_m // 2) * L
        assert Fraction(1, A) + Fraction(1, g1) + Fraction(1, g2) < Fraction(1, 4)

    surv_13, surv_14, crude_60 = [], [], []
    for p in range(7, 443):
        if not (sp.isprime(p) and p % 4 == 3):
            continue
        M = p**3 - 1
        for L in sp.divisors(M):
            if L < 3 or L == M or L % 2 == 0:
                continue
            two_m = M // L
            if two_m % 2 != 0 or two_m < 10 or (L + 1) % p == 0:
                continue
            A = (two_m // 2) * L
            g1 = exact_bin_loss(p, two_m, L, 1)
            g2 = exact_bin_loss(p, two_m, L, 2)
            eta_ub = Fraction(1, A) + Fraction(1, g1) + Fraction(1, g2)
            if eta_ub >= Fraction(1, 3):
                surv_13.append((p, two_m, L))
            if eta_ub >= Fraction(1, 4):
                surv_14.append((p, two_m, L))
            if p >= 13 and not (21 * (L + 1) < p**2 or 21 * two_m < p**2 + 5):
                assert g2 >= 24
                crude_60.append((p, two_m, L, g2))

    assert surv_13 == [(11, 70, 19)]
    assert surv_14 == [(7, 114, 3), (11, 70, 19), (11, 14, 95)]
    assert len(crude_60) == 60
    print("  PASS: 6/7 equal-residue triples closed; ALL p >= 13 opposite-residue closed (60/60 crude survivors).")


if __name__ == "__main__":
    verify_coupled_char3()
    verify_d8_transfer_primes()
    verify_last_edge_prime_cubes()
    print("\nALL WAVE 5 EXPLORER 1 SYMPY VERIFICATIONS PASSED.")
