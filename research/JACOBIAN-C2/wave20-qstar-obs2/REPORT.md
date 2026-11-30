# Wave 20 (`JC2` All-In `Q*` Closure Campaign — Sub-Wall 4: Obstruction II, Composite $m = k m_0 \ge 4$, $g_P^* = V^k$ Fractional-Power Collapse)

**Date**: November 30, 2026  
**Builds directly on**: W19-01 (`research/JACOBIAN-C2/wave19-qstar-reproot/`, commit `dddadbe4800bdea7a2002f3b12797329739581d5`) — zero re-proving of linear-power exclusion (`m_0 >= 2`).

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism / Exact Obstruction |
| :--- | :---: | :--- |
| **Theorem A — Universal $h_P$-adic Rigidity for ALL Composite $m = k m_0$ ($k \ge 2, m_0 \ge 2$, squarefree $V$, ALL $r \ge 2, e \ge 2, \gcd(r, e) = 1$)** | **`PROVED`** | Nesting $h_P = \operatorname{App}_{rk}(P) = \operatorname{App}_k(g_P)$ + Degree-Lockout (`obs2_degree_lockout`, $\deg_x(P - g_P^r) \le (rk - k)m_0 - 1$) + Quotient-Carry Slope Drop (`obs2_quotient_carry_strict_slope`) force $T_h = T_w = \max_{2 \le i \le k} W(w_i)/i > 0$ ($g_P \ne h_P^k$ unconditionally) and strict sub-dominance $W(A_{r-j, a}) < (jk - a) T_h$. |
| **Theorem B — Universal $g_P$-Annihilator Operator $\mathcal{L}_{g_P}$ & Exact Separation of $\gcd(r, e) = 1$ vs. $r \mid e$** | **`PROVED`** | $(\mathcal{L}_{g_P} r)_L := r_{L+k}^{(h)} + \sum_{i=2}^k w_i r_{L+k-i}^{(h)}$ annihilates $r_1^{(g)}(S)/g_P$ identically while acting non-trivially on every $g_P^{q/2}$ ($q$ odd: $\binom{q/2 + 1}{(q+3)/2} w_2^{(q+3)/2} \ne 0$). Separates $r \mid e$ (where $P^{e/r}$ is polynomial, W19-01 tame witness survives) from $\gcd(r, e) = 1$ (genuine fractional $r$-th root cascade). |
| **Theorem C — Minimal Sharp Obstruction II: Full Unconditional Closure of ALL Monic $(8, 12)$ ($m = 4, k = 2, m_0 = 2, r = 2, e = 3, g_P^* = V^2$)** | **`PROVED`** | **100% FULL CLOSURE** of the Obstruction II stratum at $(8, 12)$: $h_P$-adic Rigidity + $\mathcal{L}_{g_P} r = r_3^{(h)} + w_2 r_1^{(h)}$ lockout of $c_{10} = c_6 = c_2 = 0$ (`obs2_m4_k2_r2_all_odd_e_qstar_lockout`, `obs2_m4_k2_r2_e3_c10_c6_c2_level4_self_lockout`) + Level-2 $s \ge 1$ carry dominance + Level-4 odd-power lockout (including $j^* = -5$ Jacobian boundary) + 2-root opposite-vanishing exclusion (`obs2_m4_k2_r2_e3_level2_carry_and_opp_vanishing_lockout`). |
| **Theorem D — All-Odd-$e$ Lift at $m = 4, k = 2, r = 2$ (ALL Monic $(8, 4e)$, $e = 2\ell + 1 \ge 3$, $g_P^* = V^2$, non-vanishing $w_2^*$ at both roots of $V$)** | **`PROVED`** | Effective-weight grading $W_{\mathrm{eff}}(h_P) = T_h, W_{\mathrm{eff}}(g_P) = 2 T_h, W_{\mathrm{eff}}(A_0) = \mu T_h$ ($\mu = \max(\alpha+1, \beta) < 4$) + Complex-Norm Non-Cancellation ($\max(W(r_1)+T_h, W(r_2)) = (\ell+1)\mu T_h$) + Universal Lockout Margin $(\ell+1)(q^*+6) - (\ell+2)(q^*+2) = 4\ell + 2 - q^* \ge 1$ (`obs2_m4_k2_r2_all_odd_e_qstar_lockout`, `obs2_m4_k2_r2_level4_odd_power_lockout`). |
| **Remaining Composite Obstruction II Stratum** ($m = 4, k = 2, r = 2, e \ge 5$ with 2-root opposite-vanishing $w_2^*(\rho_2) = 0$; $r \ge 3$; $k \ge 3$; non-squarefree $V$ at $m_0 \ge 3$) | **`OPEN`** | **Razor-Sharp Lift-Obstruction Diagnosis (Section 4)**: (1) at $e \ge 5$ odd with $w_2^*(\rho_2) = 0$ and $A_{0,1}^*(\rho_1) = A_{0,0}^*(\rho_1) = 0$, the $\rho_2$-residue drops from $(\ell+1)\mu_2$ to $\frac{2e+L}{3}\alpha_2$; (2) at $r \ge 3$, multi-level valuation stratification across $A_{r-2}, \dots, A_0$; (3) at $k \ge 3$, $W(z) = 1 + \sum_{i=2}^k w_i z^i$ can itself have repeated roots or nontrivial power sub-collapse; (4) at $m_0 \ge 3$, $V$ itself may have repeated roots (Obstruction I inside $h_P^*$). |

---

## 2. Core Wall-Breaking Architecture

### 2.1 Universal $h_P$-adic Rigidity (Theorem A — `PROVED` for ALL composite $m = k m_0$, squarefree $V$)
Let $(P, Q) \in \mathbb{C}[x, y]^2$ be a Tschirnhausen-normalized monic Jacobian pair of $x$-degrees $(rm, em)$ with $m = k m_0$ ($k \ge 2, m_0 \ge 2$), $r \ge 2, e \ge 2$, $\gcd(r, e) = 1$, and $g_P^* = V^k$ with $V$ squarefree (automatic at $m_0 = 2$ since $[x^1] V = 0, V \ne x^2 \implies V = x^2 - \alpha^2 y^d$).

1. **Nested Approximate Root**: $h_P := \operatorname{App}_{rk}(P) = \operatorname{App}_k(g_P)$ has $h_P^* = V$, $W(h_P) = m_0 p$, and
   $$g_P = h_P^k + \sum_{i=2}^k w_i h_P^{k-i}, \qquad P = g_P^r + \sum_{j=2}^r \left(\sum_{a=0}^{k-1} A_{r-j, a} h_P^a\right) g_P^{r-j}, \qquad \deg_x w_i, \deg_x A_{r-j, a} \le m_0 - 1.$$
2. **Degree-Lockout (`obs2_degree_lockout`)**: Because $\deg_x(P - g_P^r) \le (k m_0 - 1) + (r - 2) k m_0 = (rk - k) m_0 - 1 < (rk - k) m_0$, the top $k - 1$ $h_P$-adic coefficients $B_{rk-2}, \dots, B_{rk-k}$ of $P$ come **100% exclusively from $g_P^r$** (with zero contribution from $A_{r-j}$).
3. **Quotient-Carry Slope Drop (`obs2_quotient_carry_strict_slope`)**: Any $s \ge 1$ carry from reducing products of $w_i$ modulo $h_P$ has slope $\frac{J T_h - s m_0 p}{J - s} = T_h - \frac{s(m_0 p - T_h)}{J - s} < T_h$.
4. **Char-0 Recovery & Strict Sub-Dominance**: By Wave 18 Theorems A, B, C applied to $h_P$ at $(R, m_0, E) = (rk, m_0, ek)$, at every root $\rho$ of squarefree $V$, $U_h(z)^e = H_{ek}(z)^r$. Since $\gcd(r, e) = 1$, UFD gives $U_h(z) = W_\rho(z)^r$ ($\deg W_\rho \le k, [z^1] W_\rho = 0$). Matching $[z^2], \dots, [z^k]$ in char $0$ ($r \ne 0$) forces:
   $$T_h = T_w := \max_{2 \le i \le k} \frac{W(w_i)}{i} > 0 \quad (g_P \ne h_P^k), \qquad W(A_{r-j, a}) < (jk - a) T_h \quad \forall j \in \{2, \dots, r\},\; a \in \{0, \dots, k-1\}.$$

### 2.2 Universal $g_P$-Annihilator Operator $\mathcal{L}_{g_P}$ & Separation of $\gcd(r, e) = 1$ vs. $r \mid e$ (Theorem B — `PROVED`)
Since $g_P = h_P^k + \sum_{i=2}^k w_i h_P^{k-i}$, the operator $(\mathcal{L}_{g_P} r)_L := r_{L+k}^{(h)} + \sum_{i=2}^k w_i r_{L+k-i}^{(h)}$ annihilates the entire $g_P$-adic Level-1 residue $r_1^{(g)}/g_P$ identically and extracts the $h_P$-components of $r_2^{(g)}$.
- **At $k = 2$**: $(\mathcal{L}_{g_P} r)_1 = r_3^{(h)} + w_2 r_1^{(h)}$ vanishes identically on $r_1^{(g)}/g_P$, eliminates $c_4 P^{1/2}$ completely, and on every odd $m_0$-divisible power $g_P^{q/2} = (h_P^2 + w_2)^{q/2}$ ($q$ odd) evaluates by Pascal's identity to $\binom{q/2 + 1}{(q+3)/2} w_2^{(q+3)/2} \ne 0$ at weight $(q + 3) T_h$.
- **Exact Separation**: When $r \mid e$ (W19-01 tame witness $Q = P^q + g_P$), $P^{e/r} = P^q$ is polynomial ($r_L^{(g)}(P^{e/r}) \equiv 0$) and $g_P = P^{1/r} + \dots$ has $e' = 1$, placing its first residue directly at the Jacobian Level $r$. When $\gcd(r, e) = 1$ ($r, e \ge 2$), $P^{e/r}$ is a genuine fractional $r$-th root whose non-polynomial cascade cannot be absorbed.

### 2.3 Full Unconditional Closure of Monic $(8, 12)$ & All-Odd-$e$ Lift at $m = 4, k = 2, r = 2$ (Theorems C & D — `PROVED`)
Assign effective weights $W_{\mathrm{eff}}(h_P) = T_h$, $W_{\mathrm{eff}}(w_2) = 2 T_h$, $W_{\mathrm{eff}}(g_P) = 2 T_h$, and $W_{\mathrm{eff}}(A_0) = \mu T_h$ where $\mu := \max(\alpha + 1, \beta) < 4$ ($\alpha = W(A_{0,1})/T_h < 3$, $\beta = W(A_{0,0})/T_h < 4$, $M := 2p / T_h > 1$). For ANY odd $e = 2\ell + 1 \ge 3$:
1. **Complex-Norm Non-Cancellation**: On $g_P = h_P^2 + w_2 = 0$ ($h_P = \pm\sqrt{-w_2}$), $R_{1,0} \pm R_{1,1}\sqrt{-w_2} = \binom{e/2}{\ell+1} (a_0 \pm a_1\sqrt{-w_2})^{\ell+1}$. Since both signs cannot vanish simultaneously when $w_2^*(\rho) \ne 0$ and $(a_0, a_1) \ne (0, 0)$, we get $\max(W(r_1^{(h)}(P^{e/2})) + T_h,\, W(r_2^{(h)}(P^{e/2}))) = (\ell + 1)\mu T_h$ with zero cancellation.
2. **Effective-Weight Bounds**: Because $g_P^{-1}$ is annihilated by $\mathcal{L}_{g_P}$, every $m_s \ge 1$ term in $P^{e/2}$ contributes at most $(\ell + 1)\mu + m_s(\mu - 4) + 1 \le (\ell + 2)\mu - 3$ to $r_3^{(h)} + w_2 r_1^{(h)}$, and $W(r_4^{(h)}(P^{e/2})) \le ((\ell + 1)\mu + 2) T_h$.
3. **Universal Lockout of ALL Odd $m_0$-Divisible Powers (`obs2_m4_k2_r2_all_odd_e_qstar_lockout`)**: If $c_{2q^*} P^{q^*/4}$ ($q^* \le 4\ell + 1$) is cancelled in $r_3 + w_2 r_1 = 0$ by $P^{e/2}$, then $(\ell + 2)\mu \ge q^* + 6$, forcing
   $$(\ell + 2)\bigl((\ell + 1)\mu - (q^* + 2)\bigr) \ge (\ell + 1)(q^* + 6) - (\ell + 2)(q^* + 2) = 4\ell + 2 - q^* \ge 1 > 0,$$
   so $P^{e/2}$ strictly dominates $c_{2q^*} P^{q^*/4}$ (effective weight $(q^* + 2) T_h$) at Levels 1 & 2.
4. **Universal Level-4 Odd-Power Lockout (`obs2_m4_k2_r2_level4_odd_power_lockout`)**: Any odd fractional power $c_j P^{j/8}$ ($2 \nmid j$) supported by $P^{e/2}$ at Level 4 satisfies $W_4 \le (\ell + 1)\mu + 2 T_h$, hence at Level 2 has weight $W_4 - 2 M T_h < (\ell + 1)\mu T_h$ and at Level 1 has effective weight $W_4 - 3 M T_h + T_h < (\ell + 1)\mu T_h$.
5. **Full Unconditional Closure of Monic $(8, 12)$ ($e = 3$, $\ell = 1$)**: Combining `obs2_m4_k2_r2_e3_c10_c6_c2_level4_self_lockout`, `obs2_m4_k2_r2_e3_level2_carry_and_opp_vanishing_lockout`, the $j^* = -5$ Jacobian boundary exclusion ($W(w_2) \ge p \implies 4 T_h \ge 2p > p$), and the 2-root opposite-vanishing exclusion at $\rho_2$ (where $a_1^3$ or odd $j^*$ at Level 4 is unopposed) closes ALL monic $(8, 12)$ with $g_P^* = V^2$ unconditionally.

---

## 3. Mandatory Control-System Sanity Tests (`verify_w20_qstar_obs2.py`, ZERO floats)

1. **Exact W19-01 Tame Witness ($r \mid e$)**: $P = ((x^2 + y)^2 + x)^r + (x^2 + y)$, $Q = P^q + ((x^2 + y)^2 + x)$ has $\det J = -1$ and $[x^{4r-1}] P = 0$ for $(r, q) \in \{(2,1), (2,2), (2,3), (3,1), (3,2)\}$. **Zero false contradiction**: Theorem A holds genuinely ($T_h = 1/2$, $W(A_{0,1}) = 0 < (2r-1)/2$), while Theorems C & D require $\gcd(r, e) = 1$ ($r \nmid e$, $e \ge 2$).
2. **Char-$p$ Frobenius ($p \mid k$)**: $(((x^2+y)^p)^2 + x, ((x^2+y)^p)^3 + y)$ has $\det J \equiv 1 \pmod p$ for $p \in \{2, 3\}$ ($(8,12) \bmod 2$, $(12,18) \bmod 3$). **Zero false contradiction**: $p \mid k$ kills $1/(rk m_0)$ and $(1 + w_p z^p) = (1 + w z)^p$.
3. **Char-$p$ Frobenius ($p \mid m_0$)**: $(((x^p+y^p)^2)^2 - y, ((x^p+y^p)^2)^3 + x)$ has $\det J \equiv 1 \pmod p$ for $p \in \{2, 3\}$. **Zero false contradiction**: $V = (x+y)^p$ is non-squarefree and $p \mid m_0$ kills the residue denominator.
4. **Char-$p$ Frobenius ($p \mid r$)**: $(((x^2+y)^2)^p + x, x^{4e} + y)$ has $\det J \equiv 1 \pmod p$ for $(8,12) \bmod 2$, $(12,8) \bmod 3$, $(20,8) \bmod 5$. **Zero false contradiction**: $r = 0$ in $\mathbb{F}_p$ destroys the triangular pivot $r \ne 0$ in Theorem A.
5. **Alpöge 3D Control**: $(x^{rm} + y, x^{em} + z, x)$ has $\det J = 1$ identically in $\mathbb{C}[x, y, z]$ for $(8, 12), (8, 20), (12, 8), (12, 18)$. **Zero false contradiction**: 3D unimodularity bypasses the 2D bracket $[P, Q] = 1$.

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (What Remains `OPEN` in Obstruction II)

1. **$m = 4, k = 2, r = 2, e \ge 5$ odd with 2-Root Opposite-Vanishing ($w_2^*(\rho_2) = 0$ and $A_{0,1}^*(\rho_1) = A_{0,0}^*(\rho_1) = 0$)**: When $w_2^*$ vanishes at $\rho_2$ and $A_0^*$ vanishes at $\rho_1$, $g_P \equiv h_P^2$ at $\rho_2$, so $P^{e/2}$ at $\rho_2$ drops from $(\ell + 1)\mu_2$ to $\frac{2e + L}{3} \alpha_2$ (for the unique $L \in \{1, 2, 3\}$ with $3 \mid (2e + L)$), creating a gap against global $s \ge 1$ carries of $a_1^i w_2^j$ into $\rho_1$. Closing this requires a secondary Puiseux blow-up at $x = \rho_2 y^{d/2}$ (exactly mirroring Obstruction I).
2. **Higher $r \ge 3$ (e.g., monic $(12, 8)$ at $r = 3, e = 2, k = 2$)**: Multi-level valuation stratification across $A_{r-2}, \dots, A_0$ couples the $g_P$-adic levels $r_1^{(g)}, \dots, r_{r-1}^{(g)}$; the single-level Complex-Norm identity must be lifted to a multi-level ODE cascade over the split branches $h_P = \pm\sqrt{-w_2}$.
3. **Higher $k \ge 3$ (e.g., monic $(12, 18)$ at $k = 3, r = 2, e = 3$)**: The polynomial $W_\rho(z) = 1 + \sum_{i=2}^k w_i^*(\rho) z^i$ can itself have repeated roots (e.g., $h_P^3 + w_2 h_P + w_3$ with $4 w_2^3 + 27 w_3^2 = 0$), re-introducing Obstruction I (nilpotent perturbations modulo $g_P$) at the intermediate $h_P$-level.
4. **Non-Squarefree $V$ ($m_0 \ge 3$)**: When $V = h_P^*$ has a repeated root, Wave 18 Theorem A & C at the $h_P$-level encounter Obstruction I directly inside $V$ before $U_h = W^r$ can be extracted.
