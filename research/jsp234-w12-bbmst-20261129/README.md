# Wave 12 Attack on `JSP-000234` (Erdős Problem #273)

**Date:** November 29, 2026  
**Status:** **OPEN** (two-step unconditional BBMST cutoff breakthrough from $\min P^+(m) \le 13$ to **$\min P^+(m) \le 7$** with both elementary 30030-wheel and Rosser–Schoenfeld tails; rigorous quantitative barrier proved for naive small-modulus branching full closure; zero fake closure)

## Summary of Wave 12 Breakthroughs

1. **Broke the Wave 11 `0.07772` BBMST gap at $P_0 = 13$ (proving $\min P^+(m) \le 11$ unconditionally)**:
   - Adding $r = 13$ ($P^+(13 - 1) = P^+(12) = 3 < 13$) to the shifted-prime character filter gives the exact 5-prime reduction $\frac{249787}{1098240} \approx 0.22744$ ($4.40\times$ cut).
   - Pure multi-tier character filter (`S1 = {3,5,7,11,13}` on $q \le 500$, `S2 = {3,5,7,11}` on $500 < q \le 20000$, `S3 = {3,5,7}` on $20000 < q \le 500000$, unfiltered infinite tail $q > 500000$):
     - **`TOT_ELEM = 0.986481 < 1`** (100% elementary 30030-wheel tail, zero PNT / zero Rosser–Schoenfeld)
     - **`TOT_RS   = 0.958677 < 1`** (Rosser–Schoenfeld Theorem 5 tail)

2. **Pushed $\min P^+(m)$ two full primes lower to $\min P^+(m) \le 7$ unconditionally ($P_0 = 11$)**:
   - Hybrid **Exact Primality + Rigorous Rankin Tail** on $q \in \{11, 13, 17, 19, 23\}$ (`M = 2e10, 2e10, 5e9, 2e9, 5e8`, using exact $g$-decomposition + deterministic 64-bit Miller–Rabin + Cauchy–Schwarz Rankin tail) combined with the multi-tier 5-prime character filter (`Q1 = 1000`, `Q2 = 40000`, `Q3 = 5000000`):
     - **`FINITE SUM = 0.980948`**
     - **`TOT_ELEM   = 0.989128 < 1`** (100% elementary 30030-wheel infinite tail)
     - **`TOT_RS     = 0.983559 < 1`** (Rosser–Schoenfeld Theorem 5 infinite tail)
   - Combined with Wave 11's unconditional 11-smooth closure ($\max P^+(m) \ge 13$), every covering system of $\mathbb{Z}$ with distinct shifted-prime moduli $m = p - 1$ ($p \ge 5$ prime) must now satisfy:
     $$\min_{m \in \mathcal{M}} P^+(m) \le 7 < 13 \le \max_{m \in \mathcal{M}} P^+(m).$$

3. **Critical Full-Closure Test (Small-Modulus Branching + BBMST) — Quantitative Barrier**:
   - Branching on $\mathcal{M}_0 = \{4, 6\}$ ($L = 12$) gives worst-case branch $a_4 = 0, a_6 = 1$ with uncovered density $\rho_0 = 7/12$ and exact $(p=2,3)$ distortion multiplier $\frac{250}{147} \approx 1.70068$, keeping the remaining $q \ge 7$ BBMST total $> 1.5$ (and $> 2.5$ with $q = 3, 5$).
   - Growing $\mathcal{M}_0 = \{r - 1 : 5 \le r \le R\}$ faces a structural barrier: even replacing adversarial worst-case $\rho_0$ by the strictly larger probabilistic upper bound $\rho_{\text{indep}}(R) = \prod_{5 \le r \le R} (1 - \frac{1}{r-1})$, $T(P_0 = 7, S_{\le R}) / \rho_{\text{indep}}(R) > 1.22$ even at $R = 499$ ($|S| = 94$ primes) before adding $q = 3, 5$.

## Files in `research/jsp234-w12-bbmst-20261129/`
- `Erdos273BBMSTW12.lean`: Lean 4.36.0 formalization (zero `sorry`, `#print axioms`, `-DwarningAsError=true` clean).
- `bbmst_w12_audit.cpp`: C++20 verifier for `P_0 = 13` (pure 5-prime character filter) and `P_0 = 11` initial run.
- `bbmst_w12_p11.cpp`: C++20 fast inline-complex verifier proving `P_0 = 11` (`min P^+(m) <= 7`) with both `TOT_ELEM = 0.989128 < 1` and `TOT_RS = 0.983559 < 1`.
- `bbmst_w12_rational_and_branching_audit.py`: Exact `fractions.Fraction` audit of multi-prime reductions, 30030-wheel exponents, small-modulus branching barrier, and final rational totals.
