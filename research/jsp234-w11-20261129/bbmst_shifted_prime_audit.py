#!/usr/bin/env python3
"""
Wave 11 Shifted-Prime Dirichlet-Character BBMST Distortion Audit (JSP-000234 / Erdos #273).

Proves unconditional upper-prime cutoffs min_{m in C} P^+(m) <= P_cut for any covering
system C with distinct shifted-prime moduli m = p - 1 (p >= 5 prime), by embedding the
exact shifted-prime modular filter prod_{r in S} 1_{m != -1 (mod r)} into the BBMST
second-moment distortion bound (Balister-Bollobas-Morris-Sahasrabudhe-Tiba 2022,
arXiv:2211.01417, Lemma 3.2 & prime-power extension).

Results verified with BOTH:
  - 100% elementary 30030-wheel infinite tail (zero PNT / zero Rosser-Schoenfeld), AND
  - Rosser-Schoenfeld (1962) Theorem 5 prime-harmonic infinite tail.

Hierarchy of unconditional cutoffs proved:
  - Baseline W10-06 (even moduli only):  min P^+(m) <= 97  (P0 = 101)
  - S = {3}:                             min P^+(m) <= 43  (P0 = 47)
  - S = {3, 5}:                          min P^+(m) <= 29  (P0 = 31)
  - S = {3, 5, 7}:                       min P^+(m) <= 17  (P0 = 19)
  - S = {3, 5, 7, 11}:                   min P^+(m) <= 13  (P0 = 17, TOT_ELEM = 0.95155 < 1, TOT_RS = 0.92169 < 1)
  - Remaining BBMST gap at P0 = 13:      TOT_RS = 1.07772 (only 0.07772 above 1!)
"""

import cmath
import math
import time
from itertools import product
import numpy as np
import sympy


def build_char_tables(S: list[int]):
    tables = []
    for r in S:
        g = sympy.primitive_root(r)
        dlog = {}
        v = 1
        for e in range(r - 1):
            dlog[v] = e
            v = (v * g) % r
        weights = [1.0 + 0j] + [complex(-((-1) ** k) / (r - 1), 0.0) for k in range(1, r - 1)]
        tables.append((r, dlog, weights))
    return tables


def verify_character_identities(S: list[int]) -> None:
    """Verify exact identity 1_{m != -1 mod r} = g_0(m) + sum_{k=1}^{r-2} w_k chi_k(m) on all 0 <= m < r."""
    tables = build_char_tables(S)
    for r, dlog, weights in tables:
        for m in range(r):
            if m == 0:
                val = 1.0 + 0j
            else:
                e = dlog[m]
                val = complex((r - 2) / (r - 1), 0.0)
                for k in range(1, r - 1):
                    val += weights[k] * cmath.exp(2j * math.pi * k * e / (r - 1))
            expected = 0.0 if m == r - 1 else 1.0
            assert abs(val - expected) < 1e-12, f"Identity failed at r={r}, m={m}: {val} != {expected}"
    print(f"[VERIFIED] Exact Dirichlet-character indicator identities for S={S}")


def run_tier(S: list[int], P0: int, d_const: float, Q_start: int, Q_end: int, primes_all: list[int]) -> float:
    assert all(r < P0 for r in S)
    tables = build_char_tables(S)
    K_list = list(product(*[range(r - 1) for r in S]))
    nK = len(K_list)
    W = np.array(
        [np.prod([tables[idx][2][k[idx]] for idx in range(len(S))]) for k in K_list],
        dtype=np.complex128,
    )
    K_arr = np.array(K_list, dtype=np.int32)
    phase_tabs = []
    for idx, (r, dlog, _) in enumerate(tables):
        ks = K_arr[:, idx]
        tab = [None] * r
        for rem in range(1, r):
            e = dlog[rem]
            tab[rem] = np.where(ks > 0, np.exp(2j * math.pi * ks * e / (r - 1)), 1.0 + 0j)
        phase_tabs.append(tab)

    P = np.ones((nK, nK), dtype=np.complex128)
    S_set = set(S)
    inv_4d = 1.0 / (4.0 * d_const * (1.0 - d_const))
    s_tot = 0.0

    for q in primes_all:
        if q >= Q_end:
            break
        d_q = 0.0 if q < P0 else d_const
        if q >= Q_start:
            cv = np.ones(nK, dtype=np.complex128)
            for idx, (r, _, _) in enumerate(tables):
                cv *= phase_tabs[idx][q % r]
            qv = cv / (q - cv)
            vec = W * qv
            e_sq = (vec @ P @ vec).real
            assert e_sq >= -1e-12
            s_tot += e_sq * inv_4d
        inv_1md = 1.0 / (1.0 - d_q)
        if q == 2:
            cv = np.ones(nK, dtype=np.complex128)
            for idx, (r, _, _) in enumerate(tables):
                cv *= phase_tabs[idx][2 % r]
            c1, c2 = cv[:, None], cv[None, :]
            sd = (c1 * c2) / (2.0 - c1 * c2)
            P *= inv_1md * (sd * (1.0 + c2 / (2.0 - c2) + c1 / (2.0 - c1)))
        elif q in S_set:
            idx_q = S.index(q)
            r = q
            c_other = np.ones(nK, dtype=np.complex128)
            for idx, (rp, _, _) in enumerate(tables):
                if idx != idx_q:
                    c_other *= phase_tabs[idx][q % rp]
            is_chi_q = K_arr[:, idx_q] > 0
            f0 = np.where(is_chi_q, 1.0, (r - 2.0) / (r - 1.0))
            fpos = np.where(is_chi_q, 0.0, 1.0)
            c1, c2 = c_other[:, None], c_other[None, :]
            f1_0, f2_0 = f0[:, None], f0[None, :]
            f1_p, f2_p = fpos[:, None], fpos[None, :]
            sd = (c1 * c2) / (r - c1 * c2)
            sp = sd * (1.0 + c2 / (r - c2) + c1 / (r - c1))
            P *= f1_0 * f2_0 + inv_1md * (
                f1_0 * f2_p * (c2 / (r - c2))
                + f1_p * f2_0 * (c1 / (r - c1))
                + f1_p * f2_p * sp
            )
        else:
            cv = np.ones(nK, dtype=np.complex128)
            for idx, (r, _, _) in enumerate(tables):
                cv *= phase_tabs[idx][q % r]
            c1, c2 = cv[:, None], cv[None, :]
            sd = (c1 * c2) / (q - c1 * c2)
            sp = sd * (1.0 + c2 / (q - c2) + c1 / (q - c1))
            P *= 1.0 + inv_1md * (c2 / (q - c2) + c1 / (q - c1) + sp)
    return s_tot


def run_mod3_and_tail(P0: int, d_const: float, Q_start: int, Q_end: int, primes_all: list[int]):
    def chi3(n: int) -> float:
        r = n % 3
        return 0.0 if r == 0 else (1.0 if r == 1 else -1.0)

    def loc3(r: int, ic1: bool, ic2: bool, dr: float, is2: bool = False, is3: bool = False) -> float:
        inv = 1.0 / (1.0 - dr)
        if is3:
            f1_0, f1_p = (1.0, 0.0) if ic1 else (0.5, 1.0)
            f2_0, f2_p = (1.0, 0.0) if ic2 else (0.5, 1.0)
            return f1_0 * f2_0 + 0.5 * (f1_0 * f2_p + f1_p * f2_0) + f1_p * f2_p
        c1 = chi3(r) if ic1 else 1.0
        c2 = chi3(r) if ic2 else 1.0
        sd = (c1 * c2) / (r - c1 * c2)
        sp = sd * (1.0 + c2 / (r - c2) + c1 / (r - c1))
        return inv * sp if is2 else 1.0 + inv * (c2 / (r - c2) + c1 / (r - c1) + sp)

    P00 = loc3(2, False, False, 0.0, is2=True)
    P01 = loc3(2, False, True, 0.0, is2=True)
    P11 = loc3(2, True, True, 0.0, is2=True)
    P_unf = 3.0
    s3 = 0.0
    inv_4d = 1.0 / (4.0 * d_const * (1.0 - d_const))

    for q in primes_all[1:]:
        if q >= Q_end:
            break
        d_q = 0.0 if q < P0 else d_const
        if q >= Q_start:
            q0 = 1.0 / (q - 1.0)
            q1 = chi3(q) / (q - chi3(q))
            s3 += (P00 * q0 * q0 + P01 * q0 * q1 + 0.25 * P11 * q1 * q1) * inv_4d
        is3 = q == 3
        P00 *= loc3(q, False, False, d_q, is3=is3)
        P01 *= loc3(q, False, True, d_q, is3=is3)
        P11 *= loc3(q, True, True, d_q, is3=is3)
        P_unf *= 1.0 + (3 * q - 1) / ((1.0 - d_q) * (q - 1) ** 2)

    wheel = 192.0 / 1001.0
    c_eff = (3.0 / (1.0 - d_const)) * (Q_end / (Q_end - 1.0)) ** 2
    alpha = c_eff * wheel
    assert alpha < 1.0
    Q0 = Q_end - 30030.0
    tail_elem = P_unf * wheel * ((Q_end / (Q_end - 1.0)) ** 2) / (Q0 * (1.0 - alpha)) * inv_4d

    beta = c_eff / math.log(Q_end)
    tail_rs = (
        P_unf
        * math.exp(c_eff / (math.log(Q_end) ** 2))
        * ((Q_end / (Q_end - 1.0)) ** 2)
        / (Q_end * (1.0 - beta))
        * inv_4d
        * wheel
    )
    return s3, tail_elem, tail_rs


if __name__ == "__main__":
    print("=== Wave 11 Shifted-Prime Dirichlet-Character BBMST Audit ===")
    verify_character_identities([3, 5, 7, 11])
    primes_500k = list(sympy.primerange(2, 500000))

    s3_47, te_47, trs_47 = run_mod3_and_tail(47, 0.28, 47, 500000, primes_500k)
    print(f"S={{3}}        P0=47 (d=0.28): TOT_ELEM={s3_47+te_47:.5f} (<1? {s3_47+te_47<1}), TOT_RS={s3_47+trs_47:.5f}")
    assert s3_47 + te_47 < 1.0

    t1 = run_tier([3, 5], 31, 0.27, 31, 30000, primes_500k)
    s3_31, te_31, trs_31 = run_mod3_and_tail(31, 0.27, 30000, 500000, primes_500k)
    print(f"S={{3,5}}      P0=31 (d=0.27): TOT_ELEM={t1+s3_31+te_31:.5f} (<1? {t1+s3_31+te_31<1}), TOT_RS={t1+s3_31+trs_31:.5f}")
    assert t1 + s3_31 + te_31 < 1.0

    t1 = run_tier([3, 5, 7], 19, 0.26, 19, 30000, primes_500k)
    s3_19, te_19, trs_19 = run_mod3_and_tail(19, 0.26, 30000, 500000, primes_500k)
    print(f"S={{3,5,7}}    P0=19 (d=0.26): TOT_ELEM={t1+s3_19+te_19:.5f} (<1? {t1+s3_19+te_19<1}), TOT_RS={t1+s3_19+trs_19:.5f}")
    assert t1 + s3_19 + te_19 < 1.0

    t0 = time.time()
    s1 = run_tier([3, 5, 7, 11], 17, 0.26, 17, 2000, primes_500k)
    s2 = run_tier([3, 5, 7], 17, 0.26, 2000, 30000, primes_500k)
    s3, te, trs = run_mod3_and_tail(17, 0.26, 30000, 500000, primes_500k)
    print(
        f"S={{3,5,7,11}} P0=17 (d=0.26): s1={s1:.5f} + s2={s2:.5f} + s3={s3:.5f} + te={te:.5f} "
        f"=> TOT_ELEM={s1+s2+s3+te:.5f} (<1? {s1+s2+s3+te<1}) | TOT_RS={s1+s2+s3+trs:.5f} [{time.time()-t0:.1f}s]"
    )
    assert s1 + s2 + s3 + te < 1.0

    s1_13 = run_tier([3, 5, 7, 11], 13, 0.26, 13, 2000, primes_500k)
    s2_13 = run_tier([3, 5, 7], 13, 0.26, 2000, 30000, primes_500k)
    s3_13, te_13, trs_13 = run_mod3_and_tail(13, 0.26, 30000, 500000, primes_500k)
    print(
        f"S={{3,5,7,11}} P0=13 (d=0.26): TOT_ELEM={s1_13+s2_13+s3_13+te_13:.5f} | "
        f"TOT_RS={s1_13+s2_13+s3_13+trs_13:.5f} (remaining gap above 1: {s1_13+s2_13+s3_13+trs_13 - 1.0:.5f})"
    )
