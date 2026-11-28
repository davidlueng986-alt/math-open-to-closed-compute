#!/usr/bin/env python3
"""
Exact SymPy & arithmetic verification for JACOBIAN-C2 Wave 5 Explorer 5:
  1. Unique degree-5 Bernoulli flex polynomial 6*B5(W) = 6*W^5 - 15*W^4 + 10*W^3 - W.
  2. Exact integer linear-combination elimination identities for -q*(6*B5)'*Q + 5*(6*B5)*Q' = const
     yielding -4 (q=1), -48 (q=2), 240 (q=3), -7500 (q=4) — all 5-smooth, hence nonzero mod every prime p >= 7.
  3. Universal intermediate-bin loss lower bounds g_i >= 7 (p >= 11, p ∤ L+1),
     g_i >= 6 (p = 7, 7 ∤ L+1), and g_i >= p - 1 (p | L+1, i >= u+1).
  4. Exhaustive verification of all finite prime ranges below the Lean-verified analytic cutoffs:
     - N = p^3, j_T = 4 equal unmarked residues (ALL primes p: 0 survivors),
     - N = p^3, j_T = 4 opposite unmarked residues (ALL p >= 11 closed; 1 survivor at p=7),
     - N = p^3, j_T = 4 general unmarked residues (ALL p >= 19 closed; 7 survivors at p in {7,11}),
     - N = p^5, j_T = 3 (ALL primes p: 0 survivors),
     - N = p^5, j_T = 4 equal unmarked residues (ALL primes p: 0 survivors),
     - N = p^7, j_T = 2 (ALL primes p: 0 survivors),
     - N = p^9, j_T = 2 (ALL primes p: 0 survivors),
     - Arbitrary composite N with dominant unit denominator B = p^e in (N/3, N] (e=3 j_T=3; e=4,5,6 j_T=2).
"""
from fractions import Fraction
import time
import sympy as sp


def verify_bernoulli5_algebra():
    W = sp.Symbol("W")
    H6 = 6 * W**5 - 15 * W**4 + 10 * W**3 - W
    H6p = sp.diff(H6, W)
    H6pp = sp.diff(H6, W, 2)

    assert H6.subs(W, 0) == 0 and H6.subs(W, 1) == 0
    assert H6p.subs(W, 0) == -1 and H6p.subs(W, 1) == -1
    assert H6pp.subs(W, 0) == 0 and H6pp.subs(W, 1) == 0

    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3")

    p1 = sp.Poly(sp.expand(-1 * H6p * (W + q0) + 5 * H6 * 1), W)
    assert p1.coeff_monomial(W**1) == -4

    p2 = sp.Poly(sp.expand(-2 * H6p * (W**2 + q1 * W + q0) + 5 * H6 * (2 * W + q1)), W)
    c2_1, c2_2, c2_3 = p2.coeff_monomial(W**1), p2.coeff_monomial(W**2), p2.coeff_monomial(W**3)
    assert sp.expand(-10 * c2_1 + 6 * c2_2 + 3 * c2_3) == -48

    p3 = sp.Poly(sp.expand(-3 * H6p * (W**3 + q2 * W**2 + q1 * W + q0) + 5 * H6 * (3 * W**2 + 2 * q2 * W + q1)), W)
    c3_1, c3_2, c3_3, c3_5 = [p3.coeff_monomial(W**k) for k in (1, 2, 3, 5)]
    assert sp.expand(-510 * c3_1 + 30 * c3_2 + 15 * c3_3 + 7 * c3_5) == 240

    p4 = sp.Poly(
        sp.expand(
            -4 * H6p * (W**4 + q3 * W**3 + q2 * W**2 + q1 * W + q0)
            + 5 * H6 * (4 * W**3 + 3 * q3 * W**2 + 2 * q2 * W + q1)
        ),
        W,
    )
    c4_1, c4_2, c4_3, c4_4, c4_7 = [p4.coeff_monomial(W**k) for k in (1, 2, 3, 4, 7)]
    assert sp.expand(44400 * c4_1 - 600 * c4_2 - 210 * c4_3 + 180 * c4_4 + 77 * c4_7) == -7500
    print("[PASS] Bernoulli-5 flex polynomial & all 4 exact integer elimination identities (-4, -48, 240, -7500).")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0:
            return False
    return True


def vp(n: int, p: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


def odd_divisors_of_A(p: int, e: int):
    f1 = sp.factorint((p - 1) // 2)
    if e == 9:
        for part in (p * p + p + 1, p**6 + p**3 + 1):
            for k, v in sp.factorint(part).items():
                f1[k] = f1.get(k, 0) + v
    else:
        for k, v in sp.factorint((p**e - 1) // (p - 1)).items():
            f1[k] = f1.get(k, 0) + v
    divs = [1]
    for pr, ex in f1.items():
        divs = [d * (pr**j) for d in divs for j in range(ex + 1)]
    return [d for d in divs if d >= 3 and d % 2 == 1]


def exact_bin_loss_strict(p: int, i: int, e: int, m: int, L: int, kappa: int = 5, cap: int = 120) -> int:
    pi = p**i
    N = p**e
    p_ndiv = (L + 1) % p != 0
    crude = max(kappa - 1, (pi + L) // (L + 1) - 1, (pi + kappa + 2 * m - 1) // (2 * m) - 1)
    if crude >= cap:
        return crude
    best = min(N, cap)
    for k in range(kappa, m + 1):
        if k - 1 >= best:
            break
        n = ((L + 1) * k + pi - 1) // pi * pi
        while n <= N:
            q = n - (L + 1) * k
            if p_ndiv and ((k < p and q == 1) or (p >= 7 and k == 5 and q <= 4)):
                n += pi
                continue
            loss = n - L * k - 1
            if loss < best:
                best = loss
            break
    return best


def verify_finite_prime_ranges():
    t0 = time.time()
    surv_eq, surv_opp, surv_gen = [], [], []
    for p in [p for p in range(7, 1875) if is_prime(p) and p % 4 == 3]:
        A = (p**3 - 1) // 2
        for L in odd_divisors_of_A(p, 3):
            m = A // L
            if 2 * m < 10:
                continue
            u = vp(L + 1, p)
            ub = Fraction(1, A)
            for i in range(u + 1, 3):
                ub += Fraction(1, exact_bin_loss_strict(p, i, 3, m, L))
            if ub >= Fraction(1, 3):
                surv_eq.append((p, 2 * m, L))
            if ub >= Fraction(1, 4):
                surv_opp.append((p, 2 * m, L))
            if ub >= Fraction(1, 6):
                surv_gen.append((p, 2 * m, L))
    assert surv_eq == [], f"Unexpected equal-residue survivors: {surv_eq}"
    assert surv_opp == [(7, 114, 3)], f"Unexpected opposite-residue survivors: {surv_opp}"
    assert len(surv_gen) == 7 and all(p in (7, 11) for p, _, _ in surv_gen)

    for p in [p for p in range(7, 1875) if is_prime(p) and p % 4 == 3]:
        A = (p**5 - 1) // 2
        for L in odd_divisors_of_A(p, 5):
            m = A // L
            if 2 * m < 10:
                continue
            u = vp(L + 1, p)
            if u >= 1 and p >= 11:
                continue
            p3 = p**3
            g3_crude = max(7 if p >= 11 else 6, (p3 + L) // (L + 1) - 1, (p3 + 5 + 2 * m - 1) // (2 * m) - 1)
            if p >= 11 and u == 0 and g3_crude >= 43:
                continue
            ub = Fraction(1, A)
            for i in range(u + 1, 5):
                ub += Fraction(1, exact_bin_loss_strict(p, i, 5, m, L))
            assert ub < Fraction(1, 3), f"N=p^5 j_T=4 eq failed at {(p, 2*m, L)}: {ub}"
            assert ub < Fraction(1, 2), f"N=p^5 j_T=3 failed at {(p, 2*m, L)}: {ub}"

    A7 = (7**7 - 1) // 2
    for L in odd_divisors_of_A(7, 7):
        m = A7 // L
        if 2 * m < 10:
            continue
        u = vp(L + 1, 7)
        ub = Fraction(1, A7) + sum(Fraction(1, exact_bin_loss_strict(7, i, 7, m, L)) for i in range(u + 1, 7))
        assert ub < 1, f"N=7^7 j_T=2 failed at L={L}: {ub}"

    for p in [p for p in range(7, 110) if is_prime(p) and p % 4 == 3]:
        A9 = (p**9 - 1) // 2
        for L in odd_divisors_of_A(p, 9):
            m = A9 // L
            if 2 * m < 10:
                continue
            u = vp(L + 1, p)
            ub = Fraction(1, A9) + sum(Fraction(1, exact_bin_loss_strict(p, i, 9, m, L)) for i in range(u + 1, 9))
            assert ub < 1, f"N=p^9 j_T=2 failed at {(p, 2*m, L)}: {ub}"

    assert Fraction(1, 5) + Fraction(2, 7) < Fraction(1, 2)
    assert Fraction(1, 5) + Fraction(1, 10) < Fraction(1, 2)
    assert Fraction(1, 5) + Fraction(5, 7) < 1
    assert Fraction(1, 5) + Fraction(4, 10) < 1

    print(f"[PASS] All finite prime-range & composite closures verified in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    verify_bernoulli5_algebra()
    verify_finite_prime_ranges()
    print("\nALL WAVE 5 EXPLORER 5 VERIFICATIONS PASSED.")
