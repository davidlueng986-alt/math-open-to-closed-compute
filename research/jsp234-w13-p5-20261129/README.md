# Wave 13 — `JSP-000234` (Erdős Problem #273): Unconditional Proof of $\min_{m \in \mathcal{M}} P^+(m) \le 5$ & Higher-Moment / 5-Smooth Barrier Audit

## Executive Summary

1. **UNCONDITIONALLY PROVED (`PROVED`):** Every covering system of $\mathbb{Z}$ with distinct shifted-prime moduli $m = p - 1$ ($p \ge 5$ prime) satisfies
   $$\min_{m \in \mathcal{M}} P^+(m) \le 5$$
   (i.e. $P_0 = 7$ is unconditionally impossible: at least one 5-smooth shifted-prime modulus $m = 2^a 3^b 5^c \in \{4, 6, 10, 12, 16, 18, 30, 36, 40, 60, \dots\}$ must appear). Combined with Wave 12 (`W12-02`, $P^+(L) \ge 17$), every hypothetical covering system satisfies $\min P^+(m) \le 5 < 17 \le \max P^+(m)$.
   - **100% Elementary 30030-Wheel Total:** **`TOT_ELEM = 0.999484 < 1`** (outward-rounded rational $\le \frac{199899}{200000} < 1$, zero PNT / zero Rosser–Schoenfeld).
   - **Rosser–Schoenfeld Theorem 5 Total:** **`TOT_RS = 0.991327 < 1`** (outward-rounded rational $\le \frac{495669}{500000} < 1$).

2. **$P_0 = 5$ ($\min P^+(m) \le 3$) Probe (`OPEN` under $t = 2$ BBMST):**
   - Exact shifted-prime enumeration for $q \in \{5, 7, 11, 13, 17, 19, 23\}$ at $\delta = 1/5$ already totals `0.664526` (with $q = 5$ alone contributing `0.257976`), and the $q > 23$ sum with `S0={3,5,7} + Selb(11..101)` adds `0.61701`, totaling `~1.28 > 1`. Standard $t = 2$ BBMST does not close $P_0 = 5$.

3. **Higher-Moment ($t = 3, 4$) BBMST Probe (`CLOSED_DEAD_END`):**
   - Pointwise moment inequality: $\max(0, \alpha - \delta)/(1-\delta) \le c_t(\delta)\,\alpha^t$ with $c_t(\delta) = \frac{(t-1)^{t-1}}{t^t \delta^{t-1}(1-\delta)}$.
   - However, the $t$-fold LCM Euler product explodes exponentially in $t$: $E_2^{(2)} = 3$, $E_2^{(3)} = 13$, $E_2^{(4)} = 75$, and $S_p^{(t)} \sim (2^t - 1)/p$.
   - At $P_0 = 7$ (with 10-prime principal filter $S_{10}$): $t = 2$ gives `1.209` (closing to `0.9913 < 1` with exact $q \le 31$ + Selberg), whereas $t = 3$ jumps to **`12.233`** ($10\times$ worse; $q = 7$ alone is `1.618 > 1`), and $t = 4$ explodes to **`4702.5`** (with elementary wheel exponent $\alpha_4 = 3.596 > 3 = t - 1$, diverging).

4. **5-Smooth Conditioning Full-Closure Barrier (`OPEN`):**
   - Under global $1/\rho_0$ conditioning on the uncovered set $U_5 \subset \mathbb{Z}/Q_5\mathbb{Z}$, even a single 5-smooth modulus breaks below-1 closure: $M_0 = \{4\}$ ($\rho_0 = 3/4 \implies \frac{4}{3}\cdot 0.9913 = 1.3218 > 1$), $M_0 = \{6\}$ ($\rho_0 = 5/6 \implies \frac{6}{5}\cdot 0.9913 = 1.1896 > 1$), $M_0 = \{4, 6\}$ ($\rho_0 = 7/12 \implies 1.6994 > 1$), $M_0 = \{4, 6, 10\}$ ($\rho_0 = 31/60 \implies 1.9187 > 1$).

---

## Methodological Breakthroughs (Wave 13)

1. **Sum-of-Squares Exact Shifted-Prime Collapse ($O(N^2) \to O(N \cdot \tau(d))$):**
   Using $w(d_1, d_2) = \frac{\beta(d_1)}{d_1}\frac{\beta(d_2)}{d_2}\sum_{k \mid \gcd(d_1, d_2)} \psi(k)$ with $\psi(p) = p(1-\delta_p)-1 > 0$ and $\psi(p^e) = p^{e-1}(p-1)(1-\delta_p) > 0$, the double sum over $(d_1, d_2)$ collapses to $\sum_k \psi(k) A[k]^2$, enabling exact shifted-prime enumeration up to $D_{\max} = 10^{14}$ ($q = 7$) through $D_{\max} = 3 \times 10^8$ ($q = 31$).
2. **Cauchy–Schwarz Diagonal Rankin Tail:**
   Splitting $A[k] = A_{\le D_{\max}}[k] + A_{> D_{\max}}[k]$ yields $E_q^{(2)} \le \bigl(\sqrt{E_{q,\le D_{\max}}^{\text{exact}}} + \sqrt{E_{q, > D_{\max}}^{\text{Rankin}}}\bigr)^2 + E_{q, a > A_{\max}}$, where the diagonal tail requires **both** $d_1, d_2 > D_{\max}$ (giving $D_{\max}^{-2\sigma}$ decay).
3. **Hybrid Exact $S_0$ + Degree-2 Selberg Sieve Character Filter:**
   Pointwise upper bound
   $$H(d_1, d_2) = \left(\prod_{r \in S_0} \mathbf{1}_{r \nmid (q^{a_1} d_1 + 1)} \mathbf{1}_{r \nmid (q^{a_2} d_2 + 1)}\right) \left(1 + \sum_{r \in S_1} \lambda_r \bigl(A_r^{(1)}(d_1) + A_r^{(2)}(d_2)\bigr)\right)^2$$
   with $S_0 = \{3, 5, 7\}$ and $S_1 = \{11, 13, 17, 19, 23, 29, 31\}$ evaluates **all** principal and non-principal character pairs exactly while cutting character-pair count from $\sim 10^{18}$ to $\sim 4 \times 10^7$.
4. **Piecewise-Constant Exact Rational Distortion Schedule:**
   $$\delta(q) = \begin{cases} 0 & q < 7, \\ 1/5 & 7 \le q \le 31, \\ 1/4 & 31 < q \le 1500, \\ 1/5 & q > 1500. \end{cases}$$

---

## Exact C++20 Audit Table (`bbmst_w13_p7.cpp`, `-std=c++20 -O3 -march=native -fopenmp`)

| Region / Tier | Prime Range $q$ | Method / Filter | Computed Upper Bound | Outward Rational UB |
| :--- | :--- | :--- | :---: | :---: |
| Region 1 ($q=7$) | $q = 7$ | Exact ($D \le 10^{14}$, $4{,}991$ smooths) + CS Rankin (`4.28e-10`) | `0.150210` | `150211 / 10^6` |
| Region 1 ($q=11$) | $q = 11$ | Exact ($D \le 10^{12}$, $13{,}373$ smooths) + CS Rankin (`1.01e-07`) | `0.075845` | `75846 / 10^6` |
| Region 1 ($q=13$) | $q = 13$ | Exact ($D \le 10^{11}$, $27{,}049$ smooths) + CS Rankin (`2.63e-06`) | `0.060526` | `60527 / 10^6` |
| Region 1 ($q=17$) | $q = 17$ | Exact ($D \le 10^{10}$, $39{,}476$ smooths) + CS Rankin (`3.40e-05`) | `0.039980` | `39981 / 10^6` |
| Region 1 ($q=19$) | $q = 19$ | Exact ($D \le 5\cdot 10^9$, $63{,}726$ smooths) + CS Rankin (`1.26e-04`) | `0.027031` | `27032 / 10^6` |
| Region 1 ($q=23$) | $q = 23$ | Exact ($D \le 2\cdot 10^9$, $85{,}411$ smooths) + CS Rankin (`3.72e-04`) | `0.034573` | `34574 / 10^6` |
| Region 1 ($q=29$) | $q = 29$ | Exact ($D \le 5\cdot 10^8$, $86{,}204$ smooths) + CS Rankin (`1.08e-03`) | `0.026575` | `26576 / 10^6` |
| Region 1 ($q=31$) | $q = 31$ | Exact ($D \le 3\cdot 10^8$, $101{,}981$ smooths) + CS Rankin (`2.14e-03`) | `0.023000` | `23001 / 10^6` |
| **Region 1 Subtotal** | $7 \le q \le 31$ | Exact + CS Diagonal Rankin Tail | **`0.437741`** | `109437 / 250000` |
| Region 2 (Tier 1) | $31 < q \le 1500$ | Exact $S_0=\{3,5,7\}$ + Deg-2 Selberg $\{11..31\}$ ($\delta=1/4$) | `0.456739` | `456740 / 10^6` |
| Region 2 (Tier 2) | $1500 < q \le 10000$ | Exact $S_0=\{3,5,7\}$ + Deg-2 Selberg $\{11..19\}$ ($\delta=1/5$) | `0.059737` | `59738 / 10^6` |
| Region 2 (Tier 3) | $10000 < q \le 2\cdot 10^6$ | Pure Exact $S_0=\{3,5,7\}$ ($\delta=1/5$) | `0.032025` | `32026 / 10^6` |
| **Finite Sum** | $7 \le q \le 2\cdot 10^6$ | Region 1 + Region 2 | **`0.986243`** | `986252 / 10^6` |
| Region 3 (`tail_elem`) | $q > 2\cdot 10^6$ | 100% Elementary 30030-wheel ($\alpha = 0.719281 < 3/4$) | `0.013242` | `13243 / 10^6` |
| Region 3 (`tail_rs`) | $q > 2\cdot 10^6$ | Rosser–Schoenfeld Theorem 5 | `0.005085` | `5086 / 10^6` |
| **`TOT_ELEM`** | All $q \ge 7$ | 100% Elementary | **`0.999484 < 1`** | **`199899 / 200000 < 1`** |
| **`TOT_RS`** | All $q \ge 7$ | Rosser–Schoenfeld Thm 5 | **`0.991327 < 1`** | **`495669 / 500000 < 1`** |

## Files
- `bbmst_w13_p7.cpp` — Self-contained C++20 OpenMP verifier for $P_0 = 7$.
- `bbmst_w13_rational_and_higher_moment_audit.py` — Exact rational audit script.
- `Erdos273P5W13.lean` — Lean 4.36.0 formalization (zero `sorry`, `#print axioms`, `-DwarningAsError=true` clean).
- `README.md` — This summary.
