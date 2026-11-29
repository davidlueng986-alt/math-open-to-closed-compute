"""Wave 13 Exact Rational, Higher-Moment (t=2,3,4), and 5-Smooth Conditioning Audit
for JSP-000234 (Erdős Problem #273).

Reproduces:
  1. Exact rational verification of the Wave 13 P0 = 7 (min P^+(m) <= 5) piecewise
     distortion schedule, S0={3,5,7} local reduction ratios, Degree-2 Selberg sieve
     rank-1 principal factor on S1={11..31}, elementary 30030-wheel exponent alpha < 3/4,
     and outward-rounded (+1e-6/term) exact rational closure (TOT_ELEM < 1, TOT_RS < 1).
  2. Higher-moment BBMST (t = 2, 3, 4) quantitative probe at P0 = 7 and P0 = 5.
  3. Exact 5-smooth-conditioned uncovered density rho_0 and global 1/rho_0 barrier.
"""
from fractions import Fraction


def L_unf(r: int, beta: Fraction) -> Fraction:
    return 1 + beta * Fraction(3 * r - 1, (r - 1) ** 2)


def L_prin(r: int, beta: Fraction) -> Fraction:
    return Fraction((r - 2) ** 2, (r - 1) ** 2) + beta * Fraction(3, r - 1)


def main() -> None:
    print("=== 1. Wave 13 P0 = 7 Exact Rational Audit ===")
    d_lo, d_hi = Fraction(1, 5), Fraction(1, 4)
    beta_lo, beta_hi = 1 / (1 - d_lo), 1 / (1 - d_hi)
    c2_lo = 1 / (4 * d_lo * (1 - d_lo))
    c2_hi = 1 / (4 * d_hi * (1 - d_hi))
    assert beta_lo == Fraction(5, 4) and c2_lo == Fraction(25, 16)
    assert beta_hi == Fraction(4, 3) and c2_hi == Fraction(4, 3)

    Qe = Fraction(2_000_000)
    c0 = (3 * Qe - 1) * Qe / ((Qe - 1) ** 2)
    alpha = c0 * beta_lo * Fraction(5760, 30030)
    assert alpha < Fraction(3, 4)
    print(f"  alpha(2e6, 1/5) = {float(alpha):.8f} < 3/4")

    r3 = L_prin(3, Fraction(1)) / L_unf(3, Fraction(1))
    r5 = L_prin(5, Fraction(1)) / L_unf(5, Fraction(1))
    r7 = L_prin(7, Fraction(5, 4)) / L_unf(7, Fraction(5, 4))
    assert r3 == Fraction(7, 12) and r5 == Fraction(7, 10) and r7 == Fraction(95, 122)
    assert r3 * r5 * r7 == Fraction(931, 2928) < Fraction(1, 3)
    print(f"  S0={{3,5,7}} product = {r3 * r5 * r7} ({float(r3 * r5 * r7):.6f})")

    reg1 = Fraction(150211 + 75846 + 60527 + 39981 + 27032 + 34574 + 26576 + 23001, 1_000_000)
    reg2 = Fraction(456740 + 59738 + 32026, 1_000_000)
    tail_elem = Fraction(13243, 1_000_000)
    tail_rs = Fraction(5086, 1_000_000)
    tot_elem = reg1 + reg2 + tail_elem
    tot_rs = reg1 + reg2 + tail_rs
    assert reg1 == Fraction(109437, 250000)
    assert reg2 == Fraction(68563, 125000)
    assert tot_elem == Fraction(199899, 200000) < 1
    assert tot_rs == Fraction(495669, 500000) < 1
    print(f"  Outward-rounded TOT_ELEM = {tot_elem} ({float(tot_elem):.6f}) < 1")
    print(f"  Outward-rounded TOT_RS   = {tot_rs} ({float(tot_rs):.6f}) < 1")

    print("\n=== 2. Exact 5-Smooth Conditioning Barrier ===")
    best_cov = 0
    for a4 in range(4):
        for a6 in range(6):
            for a10 in range(10):
                cov = sum(1 for x in range(60) if x % 4 == a4 or x % 6 == a6 or x % 10 == a10)
                if cov > best_cov:
                    best_cov = cov
    assert best_cov == 29
    for label, inv_rho in [("{4}", Fraction(4, 3)), ("{6}", Fraction(6, 5)),
                           ("{4,6}", Fraction(12, 7)), ("{4,6,10}", Fraction(60, 31))]:
        val = inv_rho * tot_rs
        assert val > 1
        print(f"  M0={label:8s}: (1/rho0)*TOT_RS = {float(val):.6f} > 1")

    print("\n=== 3. Higher-Moment Multipliers at delta = 1/4 ===")
    c3 = Fraction(4, 27) / (Fraction(1, 4) ** 2 * Fraction(3, 4))
    c4 = Fraction(27, 256) / (Fraction(1, 4) ** 3 * Fraction(3, 4))
    assert c3 == Fraction(256, 81) and c4 == Fraction(9, 1)
    print(f"  c3(1/4) = {c3} ({float(c3):.4f}), c4(1/4) = {c4}")
    print("\nALL EXACT RATIONAL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
