# Wave 12 Unconditional 13-Smooth LCM Closure for `JSP-000234` (Erdős Problem #273)

**Date:** November 29, 2026  
**13-Smooth Closure Verdict:** **UNCONDITIONALLY CLOSED ($P^+(L) \ge 17$)** — `0` open leaves!  
**17-Smooth Frontier Verdict:** **OPEN**, with **$m = 4$ unconditionally forced** (`26`-node exact tree, `0` open leaves).

## 1. Main Theorems Proved

### Theorem W12-1 (Unconditional 13-Smooth LCM Closure, $P^+(L) \ge 17$)
No covering system of $\mathbb{Z}$ with distinct shifted-prime moduli $m_i = p_i - 1$ ($p_i \ge 5$ prime) can have a **13-smooth** least common multiple $L = 2^{e_2} 3^{e_3} 5^{e_5} 7^{e_7} 11^{e_{11}} 13^{e_{13}}$ (for arbitrary exponents $e_p \ge 0$).

**Exact Proof Architecture (Zero Floating-Point Trust):**
1. **Multi-Prime Shifted-Prime Residue Filter ($F = \{3, 5, 7\}$):**
   Every shifted-prime modulus $m = p - 1$ ($p \ge 5$) avoids $m \equiv -1 \pmod r$ for $r \in \{3, 5, 7\}$, except for the two disjoint exceptions $m = 4$ ($p = 5$) and $m = 6$ ($p = 7$). This slashes the exact 13-smooth Euler product from W11-06's $\frac{49049}{31104} \approx 1.576935$ down to:
   $$E_{13}^{\{3,5,7\}} = \frac{199260313473665428447}{147273297397884000000} \approx 1.35299689.$$
   Excluding $\{4, 6\}$, the exact filtered sum is $\frac{137896439557880428447}{147273297397884000000} \approx 0.93633022 < 1$, forcing $4 \in C \lor 6 \in C$ with **zero** compositeness witnesses.
2. **Verified Compositeness Witnesses ($m \le 10^6$):**
   Subtracting all `1,331` composite-successor even 13-smooth integers $m \le 10^6$ avoiding $-1 \pmod{3,5,7}$ (each certified by an explicit divisor $1 < d < m + 1$) lowers the exact total upper bound to `1.24743275`, and `no4_ub = 0.99743275 < 1` (unconditionally forcing $m = 4$).
3. **Exact Integer Ceiling-Minus-Floor Arithmetic ($K = 10^{12}$, `__int128`):**
   Every per-$g$ bucket ($g \mid 720720 = 720 \cdot 7 \cdot 11 \cdot 13$) is stored as the exact integer ceiling $\lceil K \cdot S_{\text{ub}}(g) \rceil$; subtracting $\lfloor K / m \rfloor$ for branched moduli preserves exact upper bounds (`ceil_sub_floor_sound`).
4. **$\mathrm{AGL}_1(\mathbb{Z}/D\mathbb{Z})$ Affine Symmetry + Virtual Coprime-Prime Lifting (`22, 28, 52`) + Exact Asymmetric Integer Weights:**
   - Stage 1 (`m ∈ {4, 6, 12, 16, 18}`, `D ≤ 144`): `179` nodes, `28` closed leaves, reducing to **`109` unique $\mathrm{AGL}_1$-canonical surviving states**.
   - Stage 2 (`m ∈ {10, 22*, 28*, 52*, 30, 36, 40, 60, 72}` with exact virtual lifting of coprime-prime moduli `22, 28, 52` keeping `D ≤ 720` and exact nonnegative integer dual weights $w : U \to \mathbb{Z}_{\ge 0}$ verified in `__int128`):
     - **Total nodes:** `163,209` (`179` Stage-1 + `163,030` Stage-2)
     - **Closed leaves:** `155,197`
     - **Open leaves:** **`0`**
     - **Max depth reached:** `13` (did not even need `m = 72`)
     - **Max closed leaf ratio:** `0.99999952 < 1` (exact `__int128` strict inequality `lhs < rhs` at every leaf)

### Theorem W12-2 (17-Smooth Frontier: Unconditional Forced $m = 4$)
For 17-smooth LCMs ($B = \{2, 3, 5, 7, 11, 13, 17\}$):
- Exact $F = \{3, 5, 7\}$ filtered Euler product: $\frac{91883155905002554517910148128469}{64709425350044470555539840000000} \approx 1.41993466$.
- Even over actual shifted primes $m \le 10^7$ (`2,602` primes), $\sum_{m \ge 6} 1/m \approx 1.045703 > 1$, so $m = 4$ is **not** forced by the bare reciprocal sum alone.
- However, excluding `{4, 6}` plus the single compositeness witness `m = 24` (`5 * 5 = 25`) gives `0.961601 < 1` (forcing `4 ∈ C ∨ 6 ∈ C`), and a **26-node exact-rational branch-and-bound tree** (`21` closed leaves, `0` open leaves, max leaf ratio `0.998622 < 1`, using `2,555` verified witnesses $m \le 2 \times 10^6$) unconditionally closes the `omit 4, include 6` branch — proving **$m = 4$ is unconditionally forced for all 17-smooth LCMs**. Full 17-smooth closure remains open (`total_ub = 1.296574`).

## 2. Files in This Directory
- `Erdos273Smooth13W12.lean` — Lean 4.36.0 + Mathlib formalization (zero `sorry`, `#print axioms`, warning-clean for `-DwarningAsError=true`).
- `export_weights_w12.py` — Exact `fractions.Fraction` weight exporter (`D = 720720`, `K = 10^12`), witness factorizer, and 17-smooth forced-$m=4$ verifier.
- `solve_13smooth_w12.cpp` — OpenMP C++20 exact `__int128` verifier reproducing the `163,209`-node, `0`-open-leaf 13-smooth closure.
- `README.md` — This summary.

## 3. Reproduction
```bash
python3 export_weights_w12.py
g++ -O3 -fopenmp -std=c++20 solve_13smooth_w12.cpp -o solve_13smooth_w12
./solve_13smooth_w12 weights_13smooth_720720.txt
```
