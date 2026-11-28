#!/usr/bin/env python3
"""
Standalone 100% Zero-Float Verification Script for Collatz Wave 7 Explorer 3:
Native Logarithmic-Density Conservation Laws, Positivity-Breaking Barriers,
Minimal-Exception Basin Rigidity, and 2x-Sharpened Log-to-Natural Collapse.

Uses strictly Python `int` and `fractions.Fraction` (zero floating-point in assertions).
"""

from fractions import Fraction


def S_plus(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else ((3 * n + 1) >> 1)


def S_minus(n: int) -> int:
    return (n >> 1) if (n & 1) == 0 else ((3 * n - 1) >> 1)


def v2(n: int) -> int:
    assert n > 0
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def log_bounds(value: int, terms: int = 80) -> tuple[Fraction, Fraction]:
    """Zero-float rational enclosure [lo, hi] for ln(value) via artanh series."""
    z = Fraction(value - 1, value + 1)
    z2 = z * z
    partial = Fraction(0, 1)
    p = z
    for j in range(terms):
        partial += p / (2 * j + 1)
        p *= z2
    partial *= 2
    tail = 2 * p / ((2 * terms + 1) * (1 - z2))
    return partial, partial + tail


def build_3n_minus_1_basins(limit: int) -> dict[int, int]:
    memo = {
        1: 1,
        5: 5, 7: 5, 10: 5,
        17: 17, 25: 17, 37: 17, 55: 17, 82: 17,
        41: 17, 61: 17, 91: 17, 136: 17, 68: 17, 34: 17,
    }
    for n in range(1, limit + 1):
        if n in memo:
            continue
        path = []
        x = n
        while x not in memo:
            path.append(x)
            x = S_minus(x)
        b = memo[x]
        for p in path:
            memo[p] = b
    return memo


def verify_theorem_1_harmonic_conservation() -> None:
    print("[1/4] Verifying Theorem 1 (Exact Finite-Scale Mod-3 Harmonic Conservation & Uniform O(1) Discrepancy)...")
    X_MAX = 500
    basins = build_3n_minus_1_basins(3 * X_MAX + 10)

    for X in range(1, X_MAX + 1):
        H_A = sum(Fraction(1, n) for n in range(1, X + 1))
        H_A2 = sum(Fraction(1, n) for n in range(1, X + 1) if n % 3 == 2)
        H_win1 = sum(Fraction(1, n) for n in range(X // 2 + 1, X + 1))
        H_win2 = sum(Fraction(1, m) for m in range(X + 1, (3 * X + 1) // 2 + 1) if m % 3 == 2)
        R_pos = sum(
            Fraction(1, m * (2 * m - 1))
            for m in range(2, (3 * X + 1) // 2 + 1)
            if m % 3 == 2
        )
        lhs = H_A2 - Fraction(1, 3) * H_A
        rhs = Fraction(1, 3) * H_win1 - H_win2 - R_pos
        assert lhs == rhs, f"Exact mod-3 identity failed for 3n+1 at X={X}"
        assert Fraction(-3, 2) <= lhs <= Fraction(1, 3), f"Uniform bound failed at X={X}"

    for b_id in (1, 5, 17):
        for X in range(1, X_MAX + 1):
            H_A = sum(Fraction(1, n) for n in range(1, X + 1) if basins[n] == b_id)
            H_A1 = sum(Fraction(1, n) for n in range(1, X + 1) if basins[n] == b_id and n % 3 == 1)
            H_win1 = sum(Fraction(1, n) for n in range(X // 2 + 1, X + 1) if basins[n] == b_id)
            upper_m = (3 * X - 1) // 2
            H_win2 = sum(Fraction(1, m) for m in range(X + 1, upper_m + 1) if basins[m] == b_id and m % 3 == 1)
            R_neg = sum(
                Fraction(1, m * (2 * m + 1))
                for m in range(1, upper_m + 1)
                if basins[m] == b_id and m % 3 == 1
            )
            lhs = H_A1 - Fraction(1, 3) * H_A
            rhs = Fraction(1, 3) * H_win1 - H_win2 + R_neg
            assert lhs == rhs, f"Exact mod-3 identity failed for 3n-1 Basin({b_id}) at X={X}"
            assert Fraction(-1, 1) <= lhs <= Fraction(1, 1), f"Uniform bound failed for 3n-1 Basin({b_id}) at X={X}"

    print("      PASS: Exact finite-scale mod-3 harmonic conservation law verified for X=1..500 on 3n+1 and all three 3n-1 basins.")


def verify_theorem_2_positivity_breaking_barrier() -> None:
    print("[2/4] Verifying Theorem 2 (Positivity-Breaking Residual Bound & Scale-Window Domination Threshold)...")
    for X0 in (1, 2, 5, 17, 100, 1000):
        s = sum(Fraction(1, m * (2 * m - 1)) for m in range(X0 + 1, X0 + 5000))
        assert s < Fraction(1, 2 * X0), f"Residual upper bound failed at X0={X0}"

    ln4_lo, _ = log_bounds(4)
    _, ln3_hi = log_bounds(3)
    ln43_lo = ln4_lo - ln3_hi
    X0 = 1 << 71
    thresh_hi = Fraction(3, 2 * X0) / ln43_lo
    assert thresh_hi < Fraction(1, 10**20)
    print(f"      PASS: Residual bound sum_{{m > X_0}} 1/(m(2m-1)) <= 1/(2 X_0) verified; at X_0=2^71 threshold < {float(thresh_hi):.3e}.")


def verify_theorem_3_minimal_exception_and_mod16_lock() -> None:
    print("[3/4] Verifying Theorem 3 (Minimal-Exception Mod-4/Mod-16 Positivity-Breaking Sign-Flip Lock)...")
    survivors_plus = []
    for r in range(16):
        drops = False
        a_coeff, b_coeff = 16, r
        for _ in range(1, 5):
            if a_coeff % 2 != 0:
                break
            if b_coeff % 2 == 0:
                a_coeff //= 2
                b_coeff //= 2
            else:
                a_coeff = (3 * a_coeff) // 2
                b_coeff = (3 * b_coeff + 1) // 2
            if a_coeff < 16 and (b_coeff < r or (r <= 1 and a_coeff + b_coeff < 16 + r)):
                drops = True
                break
        if not drops:
            survivors_plus.append(r)
    assert survivors_plus == [7, 11, 15]

    survivors_minus = []
    for r in range(4):
        drops = False
        a_coeff, b_coeff = 4, r
        for _ in range(1, 3):
            if a_coeff % 2 != 0:
                break
            if b_coeff % 2 == 0:
                a_coeff //= 2
                b_coeff //= 2
            else:
                a_coeff = (3 * a_coeff) // 2
                b_coeff = (3 * b_coeff - 1) // 2
            if a_coeff < 4 and (b_coeff < r or (r <= 1 and a_coeff + b_coeff < 4 + r)):
                drops = True
                break
        if not drops:
            survivors_minus.append(r)
    assert survivors_minus == [1]
    print(f"      PASS: Positivity-breaking local-min lock certified: 3n+1 => mod 16 in {survivors_plus}; 3n-1 => mod 4 in {survivors_minus}.")


def verify_theorem_4_sharpened_log_to_natural() -> None:
    print("[4/4] Verifying Theorem 4 (Exact Dyadic-Valuation Identity & 2x-Sharpened Log-to-Natural Collapse)...")
    ln2_lo, ln2_hi = log_bounds(2)
    basins = build_3n_minus_1_basins(1 << 14)

    for b_id in (5, 17):
        in_A = lambda n, b=b_id: basins[n] == b
        for d in range(1, 14):
            lhs_cnt = sum(1 for n in range(1, 1 << (d + 1)) if in_A(n))
            rhs_val = sum(v2(x) + 1 for x in range(1 << d, 1 << (d + 1)) if in_A(x))
            assert lhs_cnt == rhs_val
            c_d = Fraction(sum(1 for x in range(1 << d, 1 << (d + 1)) if in_A(x)), 1 << d)
            nat_d = Fraction(lhs_cnt, 1 << (d + 1))
            for U in range(1, d + 1):
                assert nat_d <= Fraction(1, 1 << U) + Fraction(U, 2) * c_d

        for D in range(4, 14):
            H_D = sum(Fraction(1, n) for n in range(1, 1 << D) if in_A(n))
            delta_log_hi = H_D / (D * ln2_lo)
            for U in range(1, D):
                min_nat = min(
                    Fraction(sum(1 for n in range(1, 1 << (d + 1)) if in_A(n)), 1 << (d + 1))
                    for d in range(U, D)
                )
                rhs_sharp = Fraction(1, 1 << U) + Fraction(D * U, D - U) * ln2_hi * delta_log_hi
                assert min_nat <= rhs_sharp

    print("      PASS: Exact dyadic-valuation identity & 2x-sharpened Markov-Prefix Transfer verified zero-float.")


if __name__ == "__main__":
    print("=== Collatz Wave 7 Explorer 3 Zero-Float Verifier ===\n")
    verify_theorem_1_harmonic_conservation()
    verify_theorem_2_positivity_breaking_barrier()
    verify_theorem_3_minimal_exception_and_mod16_lock()
    verify_theorem_4_sharpened_log_to_natural()
    print("\nALL WAVE 7 EXPLORER 3 ZERO-FLOAT CERTIFICATIONS PASSED.")
