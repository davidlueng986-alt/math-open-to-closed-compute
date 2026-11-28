#!/usr/bin/env python3
"""
Reproducible numerical verification of Theorems 1-4 for GOLDBACH-BINARY.
"""
import json
import math
import sys

def sieve_data(N):
    spf = list(range(N + 1))
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    is_prime = [False] * (N + 1)
    lam = [0.0] * (N + 1)
    mu = [0] * (N + 1)
    liouv = [0] * (N + 1)
    omega = [0] * (N + 1)
    min_p = [N + 1] * (N + 1)
    mu[1] = 1
    liouv[1] = 1
    for n in range(2, N + 1):
        p = spf[n]
        min_p[n] = p
        m = n // p
        omega[n] = omega[m] + 1
        liouv[n] = -liouv[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
        if p == n:
            is_prime[n] = True
            lam[n] = math.log(p)
        elif lam[m] > 0.0 and spf[m] == p:
            lam[n] = math.log(p)
    return spf, is_prime, lam, mu, liouv, omega, min_p

def lambda_D(h, D, spf, mu):
    if mu[h] == 0:
        return 0.0
    primes = []
    x = h
    while x > 1:
        p = spf[x]
        primes.append(p)
        x //= p
    divs = [1]
    for p in primes:
        divs.extend([d * p for d in divs if d * p <= D])
    logD = math.log(D)
    return sum(mu[d] * (logD - math.log(d)) for d in divs)

def singular_series(N):
    C2 = 0.6601618158468695739278121100145557784326233602847334133194484233
    val = 2.0 * C2
    x = N
    while x % 2 == 0:
        x //= 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            val *= (d - 1.0) / (d - 2.0)
            while x % d == 0:
                x //= d
        d += 2
    if x > 1:
        val *= (x - 1.0) / (x - 2.0)
    return val

def check_N(N, spf, is_prime, lam, mu, liouv, omega, min_p):
    Z = 2
    while Z ** 4 < N:
        Z += 1
    D = Z * Z

    S1Z = TZ = PZ = GZ = 0.0
    S_star = L_star = G_D = P_D = R3 = 0.0
    S_even_tot = T_even_tot = S_even_star = L_even_star = 0.0
    max_triple_err = 0.0
    triple_count = 0

    for h in range(1, N):
        if mu[h] == 0:
            continue
        if h > 1 and min_p[h] <= Z:
            continue
        w = lam[N - h]
        lD = lambda_D(h, D, spf, mu)
        lh = lam[h]

        if w != 0.0:
            S1Z += w * lD
            TZ += w * (lh - lD)
            if is_prime[h]:
                if is_prime[N - h]:
                    GZ += w * lh
                else:
                    PZ += w * lh

        if h >= 2:
            k = omega[h]
            assert k in (1, 2, 3), f"N={N}, h={h}: omega={k}"
            if k == 1:
                assert abs(lD - min(math.log(h), math.log(D))) < 1e-11
                assert lD > 0.0
            elif k == 3:
                expected = math.log(h) - 2.0 * math.log(D)
                max_triple_err = max(max_triple_err, abs(lD - expected))
                assert lD < 0.0
                triple_count += 1
            if w != 0.0:
                S_star += w * lD
                L_star += w * lD * liouv[h]
                if k == 1:
                    if is_prime[N - h]:
                        G_D += w * lD
                    else:
                        P_D += w * lD
                elif k == 3:
                    R3 += w * (-lD)

        if math.gcd(h, N) == 1:
            ap = 1 + liouv[h]
            if ap != 0:
                S_even_tot += ap * lD
                T_even_tot += ap * (lh - lD)
                if h >= 2:
                    S_even_star += ap * lD
                    L_even_star += ap * lD * liouv[h]

    err_thm1 = abs((S1Z + TZ - PZ) - GZ)
    err_thm3 = abs((G_D + P_D) - (0.5 * (S_star - L_star) + R3))
    err_thm4a = abs(S_even_tot + T_even_tot)
    err_thm4b = abs(S_even_star - L_even_star)

    assert err_thm1 < 1e-8, f"Thm1 err {err_thm1}"
    assert err_thm3 < 1e-8, f"Thm3 err {err_thm3}"
    assert err_thm4a < 1e-8, f"Thm4a err {err_thm4a}"
    assert err_thm4b < 1e-8, f"Thm4b err {err_thm4b}"
    assert R3 >= -1e-12
    assert G_D > 0.0
    assert (S_star - L_star) > 2.0 * P_D

    SN_N = singular_series(N) * N
    return {
        "N": N,
        "Z": Z,
        "D": D,
        "S_star_norm": round(S_star / SN_N, 6),
        "L_star_norm": round(L_star / SN_N, 6),
        "L_over_S": round(L_star / S_star, 6),
        "G_D_norm": round(G_D / SN_N, 6),
        "R3_norm": round(R3 / SN_N, 6),
        "P_D_norm": round(P_D / SN_N, 6),
        "triple_count": triple_count,
        "max_triple_err": max_triple_err,
        "err_thm1": err_thm1,
        "err_thm3": err_thm3,
        "err_thm4a": err_thm4a,
        "err_thm4b": err_thm4b,
    }

def main():
    samples = [16, 100, 1000, 10000, 50000, 100000, 250000]
    exhaustive_max = 1000
    maxN = max(samples[-1], exhaustive_max)
    spf, is_prime, lam, mu, liouv, omega, min_p = sieve_data(maxN)

    exhaustive_count = 0
    for N in range(16, exhaustive_max + 1, 2):
        check_N(N, spf, is_prime, lam, mu, liouv, omega, min_p)
        exhaustive_count += 1

    sample_records = []
    for N in samples:
        rec = check_N(N, spf, is_prime, lam, mu, liouv, omega, min_p)
        sample_records.append(rec)
        print(
            f"N={rec['N']:6d} Z={rec['Z']:2d} D={rec['D']:4d} | "
            f"S*/X={rec['S_star_norm']:.5f} L*/X={rec['L_star_norm']:+.5f} "
            f"L*/S*={rec['L_over_S']:+.5f} R3/X={rec['R3_norm']:.5f} "
            f"err3={rec['err_thm3']:.1e}"
        )

    asymptotics = {
        "alpha": 0.5,
        "beta": 0.25,
        "S1_exact": 0.5,
        "S2_exact": math.log(1.5),
        "S3_exact": 0.0,
        "S_tot_exact": 0.5 + math.log(1.5),
        "L_star_exact": math.log(1.5) - 0.5,
        "L_over_S_exact": (math.log(1.5) - 0.5) / (math.log(1.5) + 0.5),
        "S_even_exact": 2.0 * math.log(1.5),
        "Sigma2_even_exact": 2.0 * math.log(1.5),
        "parity_even_gap": 0.0,
        "linear_sieve_f_at_2": 0.0,
    }

    out_path = sys.argv[1] if len(sys.argv) > 1 else "results.json"
    summary = {
        "status": "PASS",
        "exhaustive_even_range": [16, exhaustive_max],
        "exhaustive_even_count": exhaustive_count,
        "samples": sample_records,
        "asymptotics_fourth_root": asymptotics,
    }
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"PASS: verified {exhaustive_count} exhaustive even N in [16,{exhaustive_max}] and {len(samples)} samples up to {samples[-1]}.")

if __name__ == "__main__":
    main()
