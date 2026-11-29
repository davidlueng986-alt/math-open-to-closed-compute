# Wave 14 — `JSP-000234` (Erdős Problem #273): Orthogonal Wall-Breaking Pivot (`17-Smooth Forced {4, 6}` & `Exact Local-Measure Minimax Barrier`)

**Date:** November 29, 2026  
**Global Sandwich Status:** $\min_{m \in \mathcal{M}} P^+(m) \le 5 < 17 \le \max_{m \in \mathcal{M}} P^+(m)$ (`PROVED` in W12-02 + W13-02).  
**Wave 14 Move A (17-Smooth Closure) Verdict:** **Full 17-smooth closure (`P^+(L) >= 19`) remains `OPEN`** at depth 14 (`max_open_ratio = 1.028476`), **while BOTH $m = 4$ AND $m = 6$ (hence $12 \mid L$) are now UNCONDITIONALLY FORCED (`PROVED`)** for all 17-smooth LCMs, together with **zero-witness forced `{4, 6}`** via $F = \{3, 5, 7, 11\}$ and **unconditional forced $m = 12$ in Alignment A** ($a_4 \equiv a_6 \pmod 2$).  
**Wave 14 Move B (Local-Fiber Non-Uniform Base Measure $\mu_0$ Pivot) Verdict:** **`PROVED` strict improvement over global $1/\rho_0$**, AND **`CLOSED_DEAD_END` for static non-uniform $\mu_0$ full closure** (with exact primal-dual von Neumann minimax lower bounds proving every static $\mu_0$ on $U_0 \subset \mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/6\mathbb{Z}, \mathbb{Z}/12\mathbb{Z}$ still yields $> 1$ on $q \ge 7$ alone).

---

## 1. Move A — 17-Smooth LCM Frontier (`P^+(L) >= 19`)

### New Unconditional Theorems (`PROVED`, Exact Rational / `__int128` Arithmetic)
1. **Zero-Witness Forced `{4, 6}` for 17-Smooth LCMs (`PROVED`):**
   Upgrading the exact shifted-prime filter from W12-02's $F = \{3, 5, 7\}$ ($M = 105$, `1.419935`, which needed the witness $m = 24$) to **$F = \{3, 5, 7, 11\}$** ($M = 1155$) gives the exact rational 17-smooth Euler product
   $$E_{17}^{\{3,5,7,11\}} \approx 1.3852336155,$$
   and excluding $\{4, 6\}$ gives **`0.9685669489 < 1`** — unconditionally forcing $4 \in \mathcal{C} \lor 6 \in \mathcal{C}$ with **zero compositeness witnesses**.
2. **Unconditional Forced $\{4, 6\}$ (`12 | L`) for All 17-Smooth LCMs (`PROVED`):**
   Subtracting all `4,374` verified compositeness witnesses $m \le 10^7$ (each certified by an explicit divisor $1 < d < m + 1$) lowers the exact 17-smooth upper bound from W12-02's `1.296574` to **`1.29603651`** (within `0.00057` of the actual shifted-prime sum $\le 2 \times 10^6$). Using exact `__int128` ceiling-minus-floor updates ($K = 10^{12}$) + virtual coprime-prime lifting + asymmetric nonnegative integer dual weights (`verify_17smooth_forced46_w14.cpp`):
   - `Omit 4 / Include 6`: **CLOSED** (`83` nodes, `66` closed leaves, `0` open leaves, `max_depth = 6`, `max_c = 0.99621691 < 1`, `0.011s`).
   - `Include 4 / Omit 6`: **CLOSED** (`441` nodes, `312` closed leaves, `0` open leaves, `max_depth = 8`, `max_c = 0.99992212 < 1`, `0.277s`).
   - Together with `Omit 4 / Omit 6` (`0.968567 < 1`), **every 17-smooth shifted-prime covering system must include BOTH $m = 4$ and $m = 6$** (upgrading W12-02's forced $m = 4$ to forced $\{4, 6\}$ and $12 \mid L$).
3. **Unconditional Forced $m = 12$ in Alignment A (`PROVED`):**
   Whenever $a_4 \equiv a_6 \pmod 2$ ($U_0 = \{1, 2, 3, 5, 7, 9, 10, 11\} \pmod{12}$), the `Omit 12` branch closes unconditionally (`128` nodes, `90` closed leaves, `0` open leaves, `max_depth = 7`, `max_c = 0.99998597 < 1`, `0.063s`).

### Honest Frontier Diagnosis for Full 17-Smooth Closure (`OPEN`)
- With `order_mod = {4, 6, 12, 16, 18, 10, -22, -28, -52, 30, 36, 40, 60, 72}` (the exact 14-modulus depth that closed 13-smooth in `163,209` nodes), Stage 1 (`AGL_1`-canonicalized at depth 5) leaves `141` surviving states (`12:8, 36:31, 48:20, 144:82`).
- Depth-14 open leaves genuinely survive with **`max_open_ratio = 1.02847582 > 1`** (e.g. `state 58`, `D=144, |U|=78` alone expands `147,939` nodes with `446` real depth-14 open leaves).
- **Exact Bottleneck:** The `0.0285` excess is genuine shifted-prime reciprocal mass from unbranched moduli `{42, 66, 70, 78, 88, 96, 102, 136}` (`1/42 = 0.0238`, `1/66 = 0.0152`, `1/70 = 0.0143`, `1/78 = 0.0128`, `1/102 = 0.0098`). Closing 17-smooth requires multi-modulus virtual lifting per coprime prime (`{28, 42, 70}` for `7`; `{22, 66, 88}` for `11`; `{52, 78}` for `13`; `{102, 136}` for `17`) plus dynamic branching.

---

## 2. Move B — Exact Local-Fiber Distortion / Non-Uniform Base Measure $\mu_0$ Pivot

Instead of multiplying the $q \ge 7$ second-moment BBMST bound by global $1/\rho_0$, we solved the **exact primal-dual von Neumann minimax problem** over all probability measures $\mu_0$ on the uncovered residue set $U_0 \subset \mathbb{Z}/Q_0\mathbb{Z}$ against an adversary who may choose any residue assignment per prime stage $q$ (`audit_local_measure_w14.py` & `Erdos273PivotW14.lean`):

| Conditioned Set $M_0$ | $U_0 \subset \mathbb{Z}/Q_0\mathbb{Z}$ | Global $1/\rho_0$ | Exact Minimax Ratio $V^*/E_{\text{unif}}$ | Optimal Non-Uniform $\mu_0^*$ | Ratio $\times$ W13 `TOT_RS` | Status |
| :--- | :--- | :---: | :---: | :--- | :---: | :--- |
| $M_0 = \{4\}$ | $\{1, 2, 3\} \pmod 4$ | $4/3 \approx 1.3333$ | **`22/17 ≈ 1.2941`** ($V^* = 66/17$) | $w_2 = 6/17,\; w_1 = w_3 = 11/34$ | `1.282908 > 1` | `CLOSED_DEAD_END` (static $\mu_0$) |
| $M_0 = \{6\}$ (unfilt. $p=3$) | $\{1,2,3,4,5\} \pmod 6$ | $6/5 = 1.2000$ | **`8/7 ≈ 1.1429`** ($V^* = 72/7$) | $w_{2,4} = 3/14,\; w_{1,3,5} = 4/21$ | `1.132958 > 1` | `CLOSED_DEAD_END` (static $\mu_0$) |
| $M_0 = \{6\}$ ($S_0=\{3\}$-filt.) | $\{1,2,3,4,5\} \pmod 6$ | $6/5 = 1.2000$ | **`20/17 ≈ 1.1765`** ($V^* = 105/17$) | $w_{2,4} = 7/34,\; w_{1,3,5} = 10/51$ | `1.166280 > 1` | `CLOSED_DEAD_END` (static $\mu_0$) |
| $M_0 = \{4, 6\}$ Align A | $|U_0| = 8 \pmod{12}$ | $3/2 = 1.5000$ | **`55/38 ≈ 1.4474`** ($V^* = 1155/152$) | $w_{2,10} = 21/152,\; w_{\text{odd}} = 55/456$ | `1.434831 > 1` | `CLOSED_DEAD_END` (static $\mu_0$) |
| $M_0 = \{4, 6\}$ Align B | $|U_0| = 7 \pmod{12}$ | $12/7 \approx 1.7143$ | **`220/137 ≈ 1.6058`** ($V^* = 1155/137$) | $w_{2,6,10} = 20/137,\; w_{\text{odd}} = 77/548$ | `1.591930 > 1` | `CLOSED_DEAD_END` (static $\mu_0$) |

### Exact Structural Diagnosis (Why Static $\mu_0$ Fails & What Mechanism Is Missing)
- **Strict Improvement (`PROVED`):** Weighting even uncovered residues slightly higher than odd uncovered residues (e.g., $w_2 = 6/17 > 11/34 = w_1, w_3$ on $U_0 \subset \mathbb{Z}/4\mathbb{Z}$) strictly beats global $1/\rho_0$ in every case (`22/17 < 4/3`, `20/17 < 6/5`, `55/38 < 3/2`, `220/137 < 12/7`).
- **Exact Static-Measure Wall (`CLOSED_DEAD_END`):** Explicit dual adversary mixed strategies prove that NO static probability measure $\mu_0$ on $U_0$ can achieve a factor below `66/17` (for $\{4\}$), `105/17` (for $\{6\}$), `1155/152` (Align A), or `1155/137` (Align B), so static $\mu_0$ cannot drop the $q \ge 7$ total below `1` even before adding $q \in \{3, 5\}$.
- **Constant-Split Separation (`PROVED`):** If the adversary used a constant mod-4 split across primes $q$, the worst-case fiber factor drops all the way to $\approx 2.0758 < 3$ (e.g. `51/25 = 2.04` at $\phi_{\text{ev}} = 0, \theta_1 = \theta_3 = 1/5, \theta_2 = 3/5$, giving $(17/25) \cdot \mathrm{TOT}_{\mathrm{RS}} \approx 0.674 < 1$). The entire jump from `2.076` to `66/17 = 3.882` comes from the adversary switching its concentrated residue class $r_q \in U_0$ across different prime stages $q$. Breaking below `1` therefore requires a **stage-coupled / nonlinear (convex) distortion functional across primes $q$** rather than any static base measure $\mu_0$.

---

## 3. Files in This Directory
- `Erdos273PivotW14.lean` — Lean 4.36.0 + Mathlib formalization (zero `sorry`, `#print axioms`, clean for `-DwarningAsError=true`).
- `audit_local_measure_w14.py` — Exact rational primal-dual minimax verifier for Move B (`M_0 ∈ {{4}, {6}, {4, 6}}`).
- `export_weights_17smooth_w14.py` — Exact rational `F = {3, 5, 7, 11}` 17-smooth weight exporter (`M_exc = 10^7`, `4,374` verified witnesses, `K = 10^12`).
- `verify_17smooth_forced46_w14.cpp` — Exact `__int128` C++20 verifier for 17-smooth forced `{4, 6}` and Alignment-A forced `12`.
- `README.md` — This summary.
