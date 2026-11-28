# Wave 11 Attack on `JSP-000234` (Erdős Problem #273)

**Date:** November 29, 2026  
**Status:** **OPEN** (significant two-sided unconditional narrowing from Wave 10; zero fake closure)

## Summary of Wave 11 Breakthroughs

Wave 10 (`W10-06`) unconditionally closed 5-smooth and 7-smooth LCMs ($P^+(L) \ge 11$) and established the BBMST even-modulus upper-prime cutoff $\min P^+(m) \le 97$ (via $0.982904 < 1$ at $P_0 = 101$).

Wave 11 attacks **both ends** of the remaining gap:

### 1. Attack (A) — Unconditional Smooth-LCM Closure Beyond 7-Smooth (`verify_11smooth_exact.py`)
- **Theorem A1 (Unconditional 11-Smooth Closure, $P^+(L) \ge 13$):** No covering system of $\mathbb{Z}$ with distinct moduli $m_i = p_i - 1$ ($p_i \ge 5$ prime) can have an **11-smooth** LCM $L = 2^{e_2} 3^{e_3} 5^{e_5} 7^{e_7} 11^{e_{11}}$ (for arbitrary exponents $e_p \ge 0$).
  - **Method:** Exact mod-3-filtered per-$g$ ($g \mid 720$) Euler product ($\sum_{m \text{ even 11-smooth}, m \not\equiv 2 \pmod 3} \frac{1}{m} = \frac{3773}{2592}$) minus 243 verified compositeness witnesses ($m \le 20{,}000$), combined with exact-rational (`fractions.Fraction`) translation-symmetry-broken branch-and-bound on `[4, 6, 10, 12, 16, 18, 30, 36, 40]` (`7,967` nodes, `7,495` closed leaves, `0` open leaves, max leaf ratio `0.997773 < 1`).
- **Theorem A2 (Unconditional 13-Smooth Forced $m = 4$):** Every 13-smooth shifted-prime covering system must include $m = 4$ ($p = 5$), proved via exact rational arithmetic: $\frac{49049}{31104} - \frac{1}{4} - \sum_{m \in W_{13}} \frac{1}{m} \le 0.999998 < 1$ using 908 verified compositeness witnesses ($m \le 169{,}344$).
- **Theorem A3 (Minimal Witness Bounds):** 5-smooth closes with just 6 witnesses (`8597/8640 < 1`); 7-smooth forces $m = 4$ with 2 witnesses (`425/432 < 1`); 11-smooth forces $m = 4$ with 27 witnesses (`102306373/102453120 < 1`).

### 2. Attack (B) — Shifted-Prime Dirichlet-Character BBMST Bound (`bbmst_shifted_prime_audit.py`)
Embedding the exact shifted-prime indicator $\prod_{r \in S} \mathbf{1}_{m \not\equiv -1 \pmod r}$ (via Dirichlet characters modulo $r \in S$) into the BBMST second-moment distortion method (Balister–Bollobás–Morris–Sahasrabudhe–Tiba 2022, `arXiv:2211.01417`) slashes the unconditional upper-prime cutoff from **97 down to 13** (eliminating 19 primes: $17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97$):

| Filter Set $S$ | Cutoff $P_0$ | Proved $\min P^+(m) \le$ | $\delta$ | Elementary 30030-Wheel Total | Rosser–Schoenfeld Total |
|---|---:|---:|---:|---:|---:|
| Baseline W10-06 (even only) | 101 | 97 | — | — | 0.98290 |
| $S = \{3\}$ | 47 | **43** | 0.28 | **0.96965** (< 1) | 0.94163 |
| $S = \{3, 5\}$ | 31 | **29** | 0.27 | **0.92273** (< 1) | 0.89483 |
| $S = \{3, 5, 7\}$ | 19 | **17** | 0.26 | **0.97780** (< 1) | 0.94956 |
| $S = \{3, 5, 7, 11\}$ | 17 | **13** | 0.26 | **0.95155** (< 1) | **0.92169** |
| $S = \{3, 5, 7, 11\}$ (gap check) | 13 | *(target 11)* | 0.26 | 1.10977 | 1.07772 |

### 3. Remaining Gap Toward Full Closure
- **Smooth-LCM lower bound:** $P^+(L) \ge 13$ (11-smooth closed; 13-smooth forces $m = 4$ but full 13-smooth tree on $D \mid 720$ still has worst-case uniform ratio `1.1068`).
- **BBMST upper-prime cutoff:** $\min P^+(m) \le 13$ (every covering system must contain at least one 13-smooth modulus; pushing to $\min P^+(m) \le 11$ at $P_0 = 13$ has a remaining BBMST gap of only `0.07772` above `1`).

## Files in This Directory
- `Erdos273W11.lean` — Lean 4.36.0 + Mathlib formalization (zero `sorry`, standard axioms only, `#print axioms`, warning-clean).
- `verify_11smooth_exact.py` — Exact `fractions.Fraction` verification of 5/7/11-smooth closures and 13-smooth forced-$m=4$.
- `bbmst_shifted_prime_audit.py` — Multi-tier shifted-prime Dirichlet-character BBMST audit with elementary 30030-wheel and Rosser–Schoenfeld infinite tails.
- `README.md` — This summary.
