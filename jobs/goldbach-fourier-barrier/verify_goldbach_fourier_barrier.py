#!/usr/bin/env python3
"""
Reproducible verification of the Fourier Reflection-Asymmetry Equivalence
and the Zero-Goldbach Reflection-Paired Rademacher Barrier.
"""
import cmath
import json
import math
import random
from itertools import product


def sieve_primes(limit):
    if limit < 2:
        return []
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, int(limit**0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = [False] * len(range(p * p, limit + 1, p))
    return [i for i, v in enumerate(is_p) if v]


def dft(f):
    N = len(f)
    out = []
    for xi in range(N):
        s = 0j
        for x, val in enumerate(f):
            if val != 0:
                s += val * cmath.exp(-2j * math.pi * xi * x / N)
        out.append(s)
    return out


def verify_fourier_identities(N_list):
    max_err_refl = 0.0
    max_err_fourier = 0.0
    max_err_transfer = 0.0
    results = []
    for N in N_list:
        primes = set(sieve_primes(N - 1))
        f = [1.0 if x in primes else 0.0 for x in range(N)]
        R2_direct = sum(f[x] * f[(N - x) % N] for x in range(N))

        f_plus = [0.5 * (f[x] + f[(N - x) % N]) for x in range(N)]
        f_minus = [0.5 * (f[x] - f[(N - x) % N]) for x in range(N)]
        R2_refl = sum(v * v for v in f_plus) - sum(v * v for v in f_minus)
        max_err_refl = max(max_err_refl, abs(R2_direct - R2_refl))

        f_hat = dft(f)
        re_energy = sum(z.real ** 2 for z in f_hat)
        im_energy = sum(z.imag ** 2 for z in f_hat)
        R2_fourier = (re_energy - im_energy) / N
        max_err_fourier = max(max_err_fourier, abs(R2_direct - R2_fourier))

        odd_density = sum(f[x] for x in range(1, N, 2)) / (N // 2)
        g = [odd_density if (x % 2 == 1) else 0.0 for x in range(N)]
        h = [f[x] - g[x] for x in range(N)]
        h_plus = [0.5 * (h[x] + h[(N - x) % N]) for x in range(N)]
        h_minus = [0.5 * (h[x] - h[(N - x) % N]) for x in range(N)]
        R2_transfer = (
            sum(v * v for v in g)
            + 2.0 * sum(g[x] * h[x] for x in range(N))
            + sum(v * v for v in h_plus)
            - sum(v * v for v in h_minus)
        )
        max_err_transfer = max(max_err_transfer, abs(R2_direct - R2_transfer))

        results.append({
            "N": N,
            "pi_N_minus_1": len(primes),
            "R2_N": int(round(R2_direct)),
            "re_energy_div_N": round(re_energy / N, 6),
            "im_energy_div_N": round(im_energy / N, 6),
            "max_minor_fourier_primes": round(max(abs(f_hat[xi]) for xi in range(1, N) if xi != N // 2), 4),
        })

    assert max_err_refl < 1e-9
    assert max_err_fourier < 1e-7
    assert max_err_transfer < 1e-9
    return {
        "max_err_refl": max_err_refl,
        "max_err_fourier": max_err_fourier,
        "max_err_transfer": max_err_transfer,
        "samples": results,
    }


def verify_exact_rademacher_averaging():
    N = 30
    S = [1, 7, 11, 13]
    num_orient = 1 << len(S)
    re_ref = None
    im_sq_sum = [0.0] * N

    for bits in product([1, -1], repeat=len(S)):
        A = set(x if s == 1 else N - x for x, s in zip(S, bits))
        assert len(A) == len(S)
        assert all((N - a) not in A for a in A)
        f = [1.0 if x in A else 0.0 for x in range(N)]
        f_hat = dft(f)
        for xi in range(N):
            expected_re = sum(math.cos(2 * math.pi * xi * x / N) for x in S)
            expected_im = -sum(s * math.sin(2 * math.pi * xi * x / N) for x, s in zip(S, bits))
            assert abs(f_hat[xi].real - expected_re) < 1e-10
            assert abs(f_hat[xi].imag - expected_im) < 1e-10
            im_sq_sum[xi] += f_hat[xi].imag ** 2
        if re_ref is None:
            re_ref = [z.real for z in f_hat]
        else:
            for xi in range(N):
                assert abs(f_hat[xi].real - re_ref[xi]) < 1e-10

    max_avg_err = max(
        abs(im_sq_sum[xi] / num_orient - sum(math.sin(2 * math.pi * xi * x / N) ** 2 for x in S))
        for xi in range(N)
    )
    assert max_avg_err < 1e-10
    return {
        "N": N,
        "S": S,
        "orientations_checked": num_orient,
        "max_second_moment_err": max_avg_err,
        "status": "PASS",
    }


def verify_zero_goldbach_pseudorandom_model(N=2010, seed=42):
    rng = random.Random(seed)
    primes = set(sieve_primes(N - 1))
    target_size = len(primes)
    W = 6
    candidates = [x for x in range(1, N // 2) if math.gcd(x, W) == 1 and math.gcd(N - x, W) == 1]
    assert len(candidates) >= target_size
    S = sorted(rng.sample(candidates, target_size))
    sigma = [rng.choice([1, -1]) for _ in S]
    A = set(x if s == 1 else N - x for x, s in zip(S, sigma))

    assert len(A) == target_size
    R2_A_at_N = sum(1 for a in A if (N - a) in A)
    assert R2_A_at_N == 0

    adjacent = {}
    for M in [N - 6, N - 4, N - 2, N, N + 2, N + 4]:
        adjacent[str(M)] = {
            "R2_model_A": sum(1 for a in A if (M - a) in A),
            "R2_primes": sum(1 for p in primes if (M - p) in primes),
        }

    hat_A = dft([1.0 if x in A else 0.0 for x in range(N)])
    hat_P = dft([1.0 if x in primes else 0.0 for x in range(N)])
    minor_xi = [xi for xi in range(1, N) if (N // math.gcd(N, xi)) > 6]
    return {
        "N": N,
        "pi_N_minus_1": target_size,
        "R2_A_at_N": R2_A_at_N,
        "max_minor_A": round(max(abs(hat_A[xi]) for xi in minor_xi), 4),
        "max_minor_P": round(max(abs(hat_P[xi]) for xi in minor_xi), 4),
        "hoeffding_scale_sqrt_2_pi_log2N": round(math.sqrt(2.0 * target_size * math.log(2.0 * N)), 4),
        "adjacent_targets": adjacent,
    }


def main():
    report = {
        "fourier_identities": verify_fourier_identities([10, 30, 100, 210, 500, 1000]),
        "exact_rademacher_averaging": verify_exact_rademacher_averaging(),
        "zero_goldbach_model_N2010": verify_zero_goldbach_pseudorandom_model(2010, seed=42),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
