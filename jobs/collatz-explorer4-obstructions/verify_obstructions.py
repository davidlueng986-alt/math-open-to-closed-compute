#!/usr/bin/env python3
"""
Exact zero-float verification & disproof-obstruction suite for Collatz Explorer 4.
"""

import json
import math
from fractions import Fraction


def eval_C_from_A(m, A):
    total = 0
    for i in range(m):
        total = total * 3 + (1 << A[i])
    return total


def sturmian_A(m, S, phi=0):
    base = phi // m
    return [(i * S + phi) // m - base for i in range(m)]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def lll_exact(basis, delta=Fraction(3, 4)):
    n = len(basis)
    B = [list(row) for row in basis]

    def gram_schmidt(M):
        ortho = []
        mu = [[Fraction(0)] * n for _ in range(n)]
        norms = []
        for i in range(n):
            v = [Fraction(x) for x in M[i]]
            for j in range(i):
                if norms[j] != 0:
                    mu[i][j] = dot(v, ortho[j]) / norms[j]
                    v = [v[k] - mu[i][j] * ortho[j][k] for k in range(len(v))]
            ortho.append(v)
            norms.append(dot(v, v))
        return ortho, mu, norms

    ortho, mu, norms = gram_schmidt(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                B[k] = [B[k][idx] - q * B[j][idx] for idx in range(len(B[k]))]
                ortho, mu, norms = gram_schmidt(B)
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            ortho, mu, norms = gram_schmidt(B)
            k = max(k - 1, 1)
    return B


def T(n):
    return (3 * n + 1) // 2 if (n & 1) else n // 2


def parity_vector(n, k):
    bits = []
    x = n
    for _ in range(k):
        bits.append(x & 1)
        x = T(x)
    return bits


def invert_parity_vector(bits):
    k = len(bits)
    r = 0
    for j in range(k):
        x = r
        for _ in range(j):
            x = T(x)
        if (x & 1) != bits[j]:
            r |= (1 << j)
    return r


def main():
    report = {}

    cf = [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9, 2, 5, 7]
    p, q = [0, 1], [1, 0]
    for a in cf:
        p.append(a * p[-1] + p[-2])
        q.append(a * q[-1] + q[-2])
    p, q = p[2:], q[2:]

    for k in range(10):
        lhs = 1 << p[k]
        rhs = pow(3, q[k])
        if k % 2 == 1:
            assert lhs > rhs
        else:
            assert lhs < rhs

    det_21_22 = p[21] * q[22] - p[22] * q[21]
    assert det_21_22 == 1
    m0 = q[21] + q[22]
    S0 = p[21] + p[22]
    assert m0 == 72057431991
    assert S0 == 114208327604
    assert q[23] == 137528045312
    assert p[23] == 217976794617
    report["farey_min_barina_admissible"] = {
        "m0": m0,
        "S0": S0,
        "L0": m0 + S0,
        "det_p21_q22": det_21_22,
        "q23": q[23],
        "p23": p[23],
    }

    A_17 = [0, 1, 2, 3, 5, 6, 7]
    C_17 = eval_C_from_A(7, A_17)
    D_17 = pow(3, 7) - (1 << 11)
    assert C_17 == 17 * D_17

    A_pert = [0, 1, 2, 3, 4, 5, 6]
    C_pert = eval_C_from_A(7, A_pert)
    w17 = [(pow(3, 6 - i) * (1 << A_pert[i])) % D_17 for i in range(1, 7)]
    t17 = (-C_pert) % D_17
    r17, N17 = 6, D_17 * 10
    B17 = [[2 if j == i else (N17 * w17[i] if j == r17 + 1 else 0) for j in range(r17 + 2)] for i in range(r17)]
    B17.append([1] * (r17 + 1) + [N17 * t17])
    B17.append([0] * (r17 + 1) + [N17 * D_17])
    red17 = lll_exact(B17)
    lll_cal_ok = False
    for row in red17:
        if row[-1] == 0 and abs(row[-2]) == 1:
            sgn = row[-2]
            xv = [(1 - sgn * row[i]) // 2 for i in range(r17)]
            if all(v in (0, 1) for v in xv) and (C_pert + sum(xv[i] * w17[i] for i in range(r17))) % D_17 == 0:
                lll_cal_ok = True
                break
    assert lll_cal_ok

    x = 319
    for _ in range(5):
        y = 3 * x + 13
        while y % 2 == 0:
            y //= 2
        x = y
    assert x == 319

    sturm_results = {}
    for mv, Sv in [(5, 8), (41, 65), (306, 485)]:
        Dv = (1 << Sv) - pow(3, mv)
        hits = 0
        max_g = 1
        for phi in range(mv):
            Av = sturmian_A(mv, Sv, phi)
            if all(Av[i + 1] > Av[i] for i in range(mv - 1)) and Sv > Av[-1]:
                Cv = eval_C_from_A(mv, Av)
                if Cv % Dv == 0:
                    hits += 1
                max_g = max(max_g, math.gcd(Cv, Dv))
        assert hits == 0
        sturm_results[f"{mv}_{Sv}"] = {"phases_tested": mv, "hits": hits, "max_gcd": max_g}

    D15601 = (1 << 24727) - pow(3, 15601)
    A15601 = sturmian_A(15601, 24727, 0)
    Cmod = 0
    for i in range(15601):
        Cmod = (Cmod * 3 + (1 << A15601[i])) % D15601
    assert Cmod != 0 and math.gcd(Cmod, D15601) == 1
    sturm_results["15601_24727_phi0"] = {"hits": 0, "gcd": 1}

    D41 = (1 << 65) - pow(3, 41)
    A41 = sturmian_A(41, 65, 0)
    idxs = [i for i in range(1, 40) if A41[i] + 1 < A41[i + 1]][:14]
    C41 = eval_C_from_A(41, A41)
    w41 = [(pow(3, 40 - i) * (1 << A41[i])) % D41 for i in idxs]
    t41 = (-C41) % D41
    r41, N41 = len(idxs), 100
    B41 = [[2 if j == i else (N41 * w41[i] if j == r41 + 1 else 0) for j in range(r41 + 2)] for i in range(r41)]
    B41.append([1] * (r41 + 1) + [N41 * t41])
    B41.append([0] * (r41 + 1) + [N41 * D41])
    red41 = lll_exact(B41)
    hits41 = 0
    for row in red41:
        if row[-1] == 0 and abs(row[-2]) == 1:
            sgn = row[-2]
            xv = [(1 - sgn * row[i]) // 2 for i in range(r41)]
            if all(v in (0, 1) for v in xv) and (C41 + sum(xv[i] * w41[i] for i in range(r41))) % D41 == 0:
                hits41 += 1
    assert hits41 == 0
    report["sturmian_and_lll"] = {
        "lll_calibration_passed": lll_cal_ok,
        "sturmian_positive": sturm_results,
        "lll_41_65_hits": hits41,
    }

    LIMIT = 200000
    is_prime = bytearray(b"\x01") * (LIMIT + 1)
    is_prime[0] = is_prime[1] = 0
    for pr in range(2, int(LIMIT ** 0.5) + 1):
        if is_prime[pr]:
            is_prime[pr * pr : LIMIT + 1 : pr] = bytearray(len(range(pr * pr, LIMIT + 1, pr)))
    primes = [pr for pr in range(5, LIMIT + 1) if is_prime[pr]]

    prime_screen = {}
    for name, mv, Sv in [
        ("semiconv_k23_j1", 72057431991, 114208327604),
        ("conv_k23", 137528045312, 217976794617),
        ("conv_k25", 5409303924479, 8573543875303),
    ]:
        divs = [pr for pr in primes if pow(2, Sv, pr) == pow(3, mv, pr)]
        assert divs == []
        prime_screen[name] = {"m": mv, "S": Sv, "prime_divisors_le_200000": divs}
    report["prime_screen"] = prime_screen

    def thue_morse_biased(k):
        tm = [0]
        while len(tm) < k:
            tm = tm + [1 - b for b in tm]
        out = []
        for b in tm:
            out.extend([1, 1] if b else [1, 0])
            if len(out) >= k:
                break
        return out[:k]

    escaping = {}
    for label, bits in [
        ("pure_ascent_256", [1] * 256),
        ("sturmian_3_4_256", [1 if (i * 3) % 4 != 0 else 0 for i in range(256)]),
        ("thue_morse_3_4_256", thue_morse_biased(256)),
    ]:
        k = len(bits)
        r = invert_parity_vector(bits)
        n0 = r if r > (1 << 71) else r + (1 << k)
        assert parity_vector(n0, k) == bits
        x = n0
        for _ in range(k):
            x = T(x)
        peak_bits = x.bit_length() - 1
        steps = 0
        odd_post = 0
        while x > 1:
            if x & 1:
                odd_post += 1
            x = T(x)
            steps += 1
        escaping[label] = {
            "log2_n0": n0.bit_length() - 1,
            "log2_peak": peak_bits,
            "post_steps_to_1": steps,
            "post_odd_frac": round(odd_post / steps, 4),
        }
    report["escaping_seeds"] = escaping

    print(json.dumps(report, indent=2))
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
