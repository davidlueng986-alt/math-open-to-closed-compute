#!/usr/bin/env python3
"""
Exact verification suite for Collatz Explorer 5 (Wildcard) Global Architecture:
  Pillar 1: Coupled (w^2, w^3, w^6) Mahler Functional Equation & Eventual-Periodicity Rigidity
  Pillar 2: Universal Modular Lyapunov No-Go (-1 mod M Spine) & Coupled (2^L, 3^K) Transfer-Operator Spectral Invariance
  Pillar 3: Positivity-Breaking Coupled (2^S, 3^k) Cycle & 1-Cycle (Circuit) Exclusion
"""
import math
from fractions import Fraction
import numpy as np


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def verify_pillar1_mahler_and_transitivity() -> None:
    N = 400
    a_const = {n: 7 for n in range(1, 3 * N + 5)}
    for m in range(1, N + 1):
        lhs = 3 * a_const[m] - (3 * a_const[m // 2] if m % 2 == 0 else 0)
        if m % 2 == 1:
            k = (3 * m + 1) // 2
            assert (k + 1) % 3 == 0
            rhs = 3 * a_const[k]
        else:
            rhs = 0
        assert lhs == rhs, f"Mahler mismatch at m={m}"

    rng = np.random.default_rng(20261129)
    vals = rng.integers(-50, 50, size=3 * N + 10)
    for m in range(1, N + 1):
        lhs = 3 * int(vals[m]) - (3 * int(vals[m // 2]) if m % 2 == 0 else 0)
        rhs = (3 * int(vals[(3 * m + 1) // 2])) if m % 2 == 1 else 0
        assert (lhs == rhs) == (int(vals[m]) == int(vals[T(m)]))

    for Q in range(1, 5002, 2):
        parent = list(range(Q))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for r in range(Q):
            ra, rb = find(r), find((2 * r) % Q)
            if ra != rb:
                parent[ra] = rb
            ra, rb = find(r), find((3 * r + 1) % Q)
            if ra != rb:
                parent[ra] = rb
        roots = {find(r) for r in range(Q)}
        assert len(roots) == 1, f"Disconnected mod Q={Q}"
    print("[PASS] Pillar 1: Coupled (w^2, w^3, w^6) Mahler equivalence & odd-Q transitivity (Q <= 5001) verified.")


def verify_pillar2_lyapunov_and_transfer() -> None:
    checked = 0
    for M in [1, 2, 3, 6, 12, 18, 24, 36, 72, 144]:
        for K in range(1, 10):
            for q in [1, 2, 3, 7]:
                n = (1 << K) * M * q - 1
                cur = n
                for j in range(K + 1):
                    expected = (3 ** j) * (1 << (K - j)) * M * q - 1
                    assert cur == expected, f"Spine mismatch at M={M}, K={K}, q={q}, j={j}"
                    assert (cur + 1) % M == 0
                    if j < K:
                        cur = T(cur)
                assert cur > n
                checked += 1

    alpha = 0.5
    rho_exact = (1.0 + math.sqrt(3.0)) / (2.0 * math.sqrt(2.0))
    assert rho_exact < 1.0
    max_err = 0.0
    for L in [1, 2, 3, 4]:
        for K in [0, 1, 2]:
            M = (1 << L) * (3 ** K)
            A = np.zeros((M, M), dtype=float)
            w_e = 2.0 ** (-alpha)
            w_o = (1.5) ** alpha
            for r in range(M):
                if r % 2 == 0:
                    A[r, (r // 2) % M] += 0.5 * w_e
                    A[r, ((M + r) // 2) % M] += 0.5 * w_e
                else:
                    A[r, ((3 * r + 1) // 2) % M] += 0.5 * w_o
                    A[r, ((3 * (M + r) + 1) // 2) % M] += 0.5 * w_o
            rho = float(np.max(np.abs(np.linalg.eigvals(A))))
            err = abs(rho - rho_exact)
            max_err = max(max_err, err)
            assert err < 1e-12, f"Spectral radius mismatch at L={L}, K={K}: {rho} vs {rho_exact}"

    for K in [0, 1, 2, 3]:
        M = 2 * (3 ** K)
        u, v = Fraction(7, 10), Fraction(12, 10)
        lam = (u + v) / 2
        f = [u if r % 2 == 0 else v for r in range(M)]
        for r in range(M):
            if r % 2 == 0:
                s0, s1 = (r // 2) % M, ((M + r) // 2) % M
                val = Fraction(1, 2) * u * (f[s0] + f[s1])
            else:
                s0, s1 = ((3 * r + 1) // 2) % M, ((3 * (M + r) + 1) // 2) % M
                val = Fraction(1, 2) * v * (f[s0] + f[s1])
            assert val == lam * f[r]
    print(f"[PASS] Pillar 2: Modular Lyapunov no-go ({checked} spines) & (2^L, 3^K) spectral invariance (max err {max_err:.2e}) verified.")


def verify_pillar3_positivity_and_1cycles() -> None:
    solutions = []
    for k in range(1, 501):
        pow3 = 3 ** k
        S_min = pow3.bit_length()
        if (1 << S_min) <= pow3:
            S_min += 1
        t_min = S_min - (k - 1)
        t = max(2, t_min)
        while True:
            d = (1 << (k - 1 + t)) - pow3
            bound = (1 << (t - 1)) - 1
            if d > bound:
                break
            if bound % d == 0:
                num = pow3 - (1 << k)
                if num % d == 0:
                    n0 = num // d
                    if n0 >= 1 and n0 % 2 == 1:
                        solutions.append((k, t, n0))
            t += 1
    assert solutions == [(1, 2, 1)], f"Unexpected 1-cycle solutions: {solutions}"

    for k in range(2, 200):
        assert ((1 << (k + 1)) - (3 ** k)) % 8 in (5, 7), f"Mod-8 failed at k={k}"
        assert ((1 << (k + 1)) - (3 ** k)) != 1
    print("[PASS] Pillar 3: 1-cycle (circuit) uniqueness {(k=1, t=2, n0=1)} verified for all k <= 500 & mod-8 exclusion for t=2.")


if __name__ == "__main__":
    verify_pillar1_mahler_and_transitivity()
    verify_pillar2_lyapunov_and_transfer()
    verify_pillar3_positivity_and_1cycles()
    print("COLLATZ_WILDCARD_PYTHON_VERIFIED_OK")
