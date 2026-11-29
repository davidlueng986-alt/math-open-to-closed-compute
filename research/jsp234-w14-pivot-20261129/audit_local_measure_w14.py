#!/usr/bin/env python3
"""
Wave 14 Move B Exact Rational Verifier: Local-Fiber Distortion & Non-Uniform Base
Measure Minimax on U0 subset Z/4Z, Z/6Z, Z/12Z for JSP-000234 (Erdos #273).

Verifies in 100% exact `fractions.Fraction` arithmetic (zero floats):
  1. M0 = {4} (U0 = {1,2,3} mod 4):
     - Full adversarial (per-stage) von Neumann minimax:
         w2* = 6/17, w1* = w3* = 11/34  =>  E2* = 66/17, ratio = 22/17 < 4/3,
         and (22/17) * TOT_RS > 1 (proving static non-uniform mu_0 cannot close M0={4}).
     - Primal dual certificate (adversary mixed strategy proving E2* >= 66/17 for ALL mu_0).
  2. M0 = {6} (U0 = {1,2,3,4,5} mod 6):
     - Unfiltered p=3: w_e = 3/14, w_o = w_3 = 4/21 => V* = 72/7, ratio = 8/7 < 6/5.
     - S0={3}-filtered p=3: w_e = 7/34, w_o = w_3 = 10/51 => V* = 105/17, ratio = 20/17 < 6/5.
     - Primal dual certificates proving both lower bounds for ALL mu_0 on U0.
  3. M0 = {4, 6} (U0 subset Z/12Z, S0={3}-filtered p=3):
     - Alignment A (0 mod 4, 0 mod 6; |U0|=8):
         w_2 = w_10 = 21/152, w_odd = 55/456 => V* = 1155/152, ratio = 55/38 < 3/2.
     - Alignment B (0 mod 4, 1 mod 6; |U0|=7):
         w_2 = w_6 = w_10 = 20/137, w_3 = w_5 = w_9 = w_11 = 77/548
         => V* = 1155/137, ratio = 220/137 < 12/7.
     - Primal dual certificates (adversary mixed strategies) proving exact minimax optimality.
"""

from fractions import Fraction


def verify_m4():
    print("=== 1. M0 = {4} on U0 = {1, 2, 3} mod 4 ===")
    U0 = [1, 2, 3]
    strats = [(x, t) for x in (0, 1) for t in (1, 2, 3)]
    M = []
    for x, t in strats:
        row = []
        for r in U0:
            h1 = (r % 2 == x)
            h2 = (r % 4 == t)
            row.append(Fraction((1 if h1 else 0) + (6 if h2 else 0) + (4 if (h1 and h2) else 0)))
        M.append(row)

    w = [Fraction(11, 34), Fraction(6, 17), Fraction(11, 34)]
    assert sum(w) == 1 and all(x >= 0 for x in w)
    vals = [sum(w[i] * row[i] for i in range(3)) for row in M]
    V_upper = max(vals)
    assert V_upper == Fraction(66, 17)

    p_dual = {
        (0, 2): Fraction(6, 17),
        (1, 1): Fraction(11, 34),
        (1, 3): Fraction(11, 34),
    }
    assert sum(p_dual.values()) == 1
    for j, r in enumerate(U0):
        exp_r = sum(prob * M[strats.index(st)][j] for st, prob in p_dual.items())
        assert exp_r == Fraction(66, 17), f"r={r}: {exp_r}"

    tot_rs = Fraction(495669, 500000)
    ratio = V_upper / 3
    assert ratio == Fraction(22, 17) < Fraction(4, 3)
    assert ratio * tot_rs > 1
    print(f"  [VERIFIED EXACT] V* = {V_upper} ({float(V_upper):.8f}), ratio = {ratio} ({float(ratio):.8f}) < 4/3")
    print(f"  [VERIFIED EXACT] Dual adversary mix proves E2(mu_0) >= 66/17 for ALL mu_0 on U0.")
    print(f"  [VERIFIED EXACT] (22/17) * TOT_RS = {float(ratio * tot_rs):.6f} > 1.")


def verify_m6():
    print("\n=== 2. M0 = {6} on U0 = {1, 2, 3, 4, 5} mod 6 ===")
    U0 = [1, 2, 3, 4, 5]
    strats = [(b, c) for b in (0, 1) for c in (0, 1, 2)]
    for label, T00, T01, T11, w_dict, p_dual, V_exp, r_exp in [
        (
            "Unfiltered p=3",
            Fraction(1), Fraction(1), Fraction(1),
            {1: Fraction(4, 21), 2: Fraction(3, 14), 3: Fraction(4, 21), 4: Fraction(3, 14), 5: Fraction(4, 21)},
            {(0, 1): Fraction(3, 14), (0, 2): Fraction(3, 14),
             (1, 0): Fraction(4, 21), (1, 1): Fraction(4, 21), (1, 2): Fraction(4, 21)},
            Fraction(72, 7), Fraction(8, 7),
        ),
        (
            "S0={3}-filtered p=3",
            Fraction(1, 4), Fraction(1, 2), Fraction(1, 1),
            {1: Fraction(10, 51), 2: Fraction(7, 34), 3: Fraction(10, 51), 4: Fraction(7, 34), 5: Fraction(10, 51)},
            {(0, 1): Fraction(7, 34), (0, 2): Fraction(7, 34),
             (1, 0): Fraction(10, 51), (1, 1): Fraction(10, 51), (1, 2): Fraction(10, 51)},
            Fraction(105, 17), Fraction(20, 17),
        ),
    ]:
        A_hit = 6 * (T00 + 3 * T01 + 3 * T11)
        A_miss = 6 * T00
        M = []
        for b, c in strats:
            row = []
            for r in U0:
                if r % 2 != b:
                    row.append(Fraction(0))
                else:
                    row.append(A_hit if r % 3 == c else A_miss)
            M.append(row)
        w = [w_dict[r] for r in U0]
        assert sum(w) == 1
        V_up = max(sum(w[i] * row[i] for i in range(5)) for row in M)
        assert V_up == V_exp
        assert sum(p_dual.values()) == 1
        for j, r in enumerate(U0):
            exp_r = sum(prob * M[strats.index(st)][j] for st, prob in p_dual.items())
            assert exp_r == V_exp, f"{label} r={r}: {exp_r} != {V_exp}"
        unif = 3 * (T00 + T01 + T11)
        assert V_exp / unif == r_exp < Fraction(6, 5)
        tot_rs = Fraction(495669, 500000)
        assert r_exp * tot_rs > 1
        print(f"  [{label}] V* = {V_exp} ({float(V_exp):.8f}), ratio = {r_exp} ({float(r_exp):.8f}) < 6/5, ratio*TOT_RS = {float(r_exp*tot_rs):.6f} > 1")


def verify_m46():
    print("\n=== 3. M0 = {4, 6} on U0 subset Z/12Z (S0={3}-filtered p=3) ===")
    T00, T01, T11 = Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)
    unif_23 = Fraction(21, 4)
    strats = [(x, t, c) for x in (0, 1) for t in (0, 1, 2, 3) for c in (0, 1, 2)]

    def payoff(r, x, t, c):
        h1 = (r % 2 == x)
        h2 = (r % 4 == t)
        e2 = (1 if h1 else 0) + (6 if h2 else 0) + (4 if (h1 and h2) else 0)
        e3 = (T00 + 3 * T01 + 3 * T11) if (r % 3 == c) else T00
        return e2 * e3

    U_A = [1, 2, 3, 5, 7, 9, 10, 11]
    w_A = {r: (Fraction(21, 152) if r in (2, 10) else Fraction(55, 456)) for r in U_A}
    assert sum(w_A.values()) == 1
    V_A = max(sum(w_A[r] * payoff(r, x, t, c) for r in U_A) for x, t, c in strats)
    assert V_A == Fraction(1155, 152)
    p_A = {(0, 2, 1): Fraction(21, 152), (0, 2, 2): Fraction(21, 152)}
    for t in (1, 3):
        for c in (0, 1, 2):
            p_A[(1, t, c)] = Fraction(55, 456)
    assert sum(p_A.values()) == 1
    for r in U_A:
        exp_r = sum(prob * payoff(r, x, t, c) for (x, t, c), prob in p_A.items())
        assert exp_r == V_A, f"AlignA r={r}: {exp_r} != {V_A}"
    r_A = V_A / unif_23
    assert r_A == Fraction(55, 38) < Fraction(3, 2)
    print(f"  [Align A |U0|=8] V* = {V_A} ({float(V_A):.8f}), ratio = {r_A} ({float(r_A):.8f}) < 3/2")

    U_B = [2, 3, 5, 6, 9, 10, 11]
    w_B = {r: (Fraction(20, 137) if r in (2, 6, 10) else Fraction(77, 548)) for r in U_B}
    assert sum(w_B.values()) == 1
    V_B = max(sum(w_B[r] * payoff(r, x, t, c) for r in U_B) for x, t, c in strats)
    assert V_B == Fraction(1155, 137)
    p_B = {(0, 2, c): Fraction(20, 137) for c in (0, 1, 2)}
    for t in (1, 3):
        for c in (0, 2):
            p_B[(1, t, c)] = Fraction(77, 548)
    assert sum(p_B.values()) == 1
    for r in U_B:
        exp_r = sum(prob * payoff(r, x, t, c) for (x, t, c), prob in p_B.items())
        assert exp_r == V_B, f"AlignB r={r}: {exp_r} != {V_B}"
    r_B = V_B / unif_23
    assert r_B == Fraction(220, 137) < Fraction(12, 7)
    print(f"  [Align B |U0|=7] V* = {V_B} ({float(V_B):.8f}), ratio = {r_B} ({float(r_B):.8f}) < 12/7")
    print("\nALL MOVE B EXACT RATIONAL PRIMAL-DUAL MINIMAX ASSERTIONS PASSED.")


if __name__ == "__main__":
    verify_m4()
    verify_m6()
    verify_m46()
