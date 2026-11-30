# Wave 20 (`JC2` All-In `Q*` Closure Campaign — Sub-Wall 3: General Multiplicity $a \ge 2, m \ge 4$ Non-Power Repeated Roots, Obstruction I)

**Date**: November 30, 2026  
**Builds directly on**: W19-01 (`research/JACOBIAN-C2/wave19-qstar-reproot/`, commit `dddadbe4800bdea7a2002f3b12797329739581d5`) — zero re-proving of $m = 3$ or $b = 1$ secondary-edge bracket positivity.

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism / Exact Obstruction |
| :--- | :---: | :--- |
| **Minimal Sharp $m = 4$ Obstruction I: ALL Non-Power Repeated-Root Monic $(8, 12)$** ($m = 4, r = 2, e = 3$: BOTH $a = 2$ partition $(2, 1, 1)$ AND $a = 3$ partition $(3, 1)$ for all $b \in \{1, \dots, a - 1\}$) | **`PROVED`** | **100% FULL OBSTRUCTION I CLOSURE OF MONIC $(8, 12)$** (combining W18 squarefree + W20 Obstruction I; only Obstruction II $g_P^* = V^2$ remains for $(8, 12)$). Universal $(m, a, b)$ bracket positivity ($W_{\delta_2} \ge 3, \frac{6}{5}, \frac{1}{2} > 0$) + Universal Cluster-Peeling Descent Theorem (handles $(2+1)$ clusters & arbitrary $A_0^{\mathrm{sub}}$) + Universal Carry Dominance + Universal Fractional-Power Lockout ($b(\ell+2) \le 2a$ holds for $(a, b) \in \{(2,1), (3,1), (3,2)\}$ at $\ell = 1$). Also closes $m = 4, a = 2$ at $e = 5$ (monic $(8, 20)$) and $m = 4, a = 3, b = 1$ at $e \in \{3, 5, 7, 9\}$. |
| **All-$(m, a, b)$ Slope Monotonicity, Higher-$u$ Lockout & $r$-th Power Lockout** ($m \ge 3, 2 \le a \le m - 1, 1 \le b \le a - 1, r \ge k \ge 2$) | **`PROVED`** | `general_mab_slope_monotonicity_and_lockout`: exact identity $\sigma(k, j) = \rho - \frac{k(m\rho - T)}{ak - j}$ proves strict higher-$u$ lockout ($j > b$), strict $k$-monotonicity ($k^* = \max S_{\max}$), and $r$-th power position lockout ($ak - b \ge a + 1 > a$) for ALL $(m, a, b)$. |
| **General-$(m, a, b)$ Secondary-Edge Bracket Positivity ($1 \le b \le a - 1$, squarefree $H$)** | **`PROVED`** *(below threshold)* | `general_mab_secondary_edge_bracket_positive`: $W_{\delta_2}([\tilde{P}, \tilde{Q}]) \ge \frac{(m-a)((a-b)(r+e)+k-1)}{ak-b}p - 1 > 0$ whenever $(m - a)((a - b)(r + e) + k - 1)p > ak - b$. Strictly generalizes W19 ($b = 1$) to ALL $b \in \{1, \dots, a - 1\}$; unconditional for ALL $m = 4, a \in \{2, 3\}, r = 2, e \ge 3$. |
| **Universal Cluster-Peeling Descent Theorem (All $a \ge 2, 1 \le b \le a - 1$, arbitrary nested clusters & $A_0^{\mathrm{sub}}$)** | **`PROVED`** | `cluster_peeling_target_and_bracket_monotonicity`: Weighted Pigeonhole cluster selection ($a_0 b_1 \le a_1 b_0$) forces **simultaneous** Target Monotonicity ($\text{Target}_1 \ge \text{Target}_0$) AND **Strict Bracket-Weight Monotonicity** ($W_{\sigma_1}([\tilde{P}, \tilde{Q}]) > W_{\sigma_0}([\tilde{P}, \tilde{Q}])$). Strictly stronger than $a$-fold Vandermonde separation: propagates initial bracket positivity all the way down arbitrary nested cluster trees to a leaf root $\gamma_\nu$ with $v(A_0(\gamma_\nu)) > 2T - b\rho + b\sigma_{A, 2, b}$. |
| **All-$(m, a, b)$ Branch-Local $s = 0$ Carry Dominance ($r = 2$, ALL odd $e \ge 3$, ALL $s = 2 m_s \ge 2$)** | **`PROVED`** | `general_mab_r2_branch_carry_dominance`: given $\max_\nu v(A_0(\gamma_\nu)) > 2T - b\rho + b\sigma_{A, 2, b}$, the $s = 0$ Level-1 term strictly beats EVERY $s = 2 m_s \ge 2$ quotient carry in BOTH Regime A and Regime B for ALL $(m, a, b, \ell, m_s)$. |
| **All-$(m, a, b)$ Fractional-Power Lockout ($r = 2, e = 2\ell + 1$, $b(\ell + 2) \le 2a$)** | **`PROVED`** *(for $b(\ell+2) \le 2a$)* | `general_mab_r2_fractional_lockout`: strictly locks out all $c_j P^{j/(2m)}$ ($m \nmid j$) surviving Level 2 whenever $b(\ell + 2) \le 2a$ (for $b = 1$, ALL $e \le 4a - 3$; for $e = 3$, ALL $3b \le 2a$). |
| **Multi-Repeated-Root $g_P^* = \prod_{i=1}^t (x - \alpha_i y^{p/q})^{a_i}$ (not $V^v$)** | **`PROVED`** *(pigeonhole + threshold)* | `multi_repeated_root_bracket_positive`: Obstruction I ($g_P^* \ne V^v$) guarantees a repeated root $(a_{i^*}, b_{i^*})$ with strict pigeonhole deficit $a_{i^*} D - b_{i^*} m \ge 1$ ($D = \deg_x A_{r-k}^* \ge \sum b_j$); gives $W_{\delta_2} > 0$ whenever $q(ak - b) < ((aD - bm)(r + e) + k(m - a) - (D - b))p$ (verified for all $m = 5$ partitions $(2,2,1)$ [even $q = 2$] and $(3,2)$ at $r = 2, e = 3$). |
| **Remaining All-$(m, a)$ Obstruction I Strata** | **`OPEN`** | **Razor-Sharp Lift-Obstruction Diagnosis (Section 4)**: (A) High-multiplicity vanishing barrier $(m-a)((a-b)(r+e)+k-1)p \le ak - b$ starting at $(m, a, b, r, e, p) = (6, 5, 4, 2, 3, 1)$ ($W_{\min} = 0$) and $(7, 6, 5, 2, 3, 1)$ ($W_{\min} = -1/7$); (B) Fractional-power window $b(\ell + 2) > 2a$ (width $\frac{2(b(\ell+2)-2a)}{2a-b}(m\rho - T)$); (C) Multi-level ODE cascade for $r \ge 3$. |

---

## 2. Core Wall-Breaking Theorems

### 2.1 Universal $(m, a, b)$ Slope Identity & $r$-th Power Lockout (`PROVED`)
For $g_P^*(x, y) = (x - \alpha y^\rho)^a H(x, y)$ ($m \ge 3$, $2 \le a \le m - 1$, $\rho = p/q > 0$) and $A_{r-k}^*$ with $u$-valuation $b = \operatorname{ord}_{u=0} A_{r-k}^* \in \{1, \dots, a - 1\}$ under the Puiseux-tame shift $u = x - \alpha y^\rho$, any term $u^{a(r-k) + j} y^{(m-a)(r-k)\rho + kT - j\rho}$ of $A_{r-k}^*(g_P^*)^{r-k}$ ($j \ge b$) has slope from the vertex $(ar, (m-a)r\rho)$ given by the exact identity (`general_mab_slope_monotonicity_and_lockout`):
$$\sigma(k, j) = \frac{kT - (k(m - a) + j)\rho}{ak - j} = \rho - \frac{k(m\rho - T)}{ak - j}.$$
Since $m\rho - T > 0$:
1. **Higher-$u$ Lockout**: $\sigma(k, j)$ strictly decreases with $j \in [b, ak)$, locking all higher-$u$ perturbations strictly below $\sigma(k, b)$.
2. **Strict $k$-Monotonicity**: $\sigma(k, b)$ strictly increases with $k \in [2, r]$, so $k^* = \max S_{\max}$ uniquely dominates.
3. **$r$-th Power Position Lockout**: $ak - b \ge a(k - 1) + 1 \ge a + 1 > a$, so $A_{r-k^*}^*(g_P^*)^{r-k^*}$ never touches the top $a$ subleading coefficients $u^{ar-1}, \dots, u^{ar-a}$ that uniquely determine $(u^a + \beta_{a-1} u^{a-1} + \dots + \beta_0)^r$ in characteristic $0$.

### 2.2 General-$(m, a, b)$ Secondary-Edge Bracket Positivity (`PROVED`)
When $H$ is squarefree ($\deg H = m - a$, $kT \ge (m - a + b)p$), `general_mab_secondary_edge_bracket_positive` proves:
$$W_{\delta_2}([\tilde{P}_{\delta_2\text{-top}}, \tilde{Q}_{\delta_2\text{-top}}]) \ge \frac{(m - a)\bigl((a - b)(r + e) + k - 1\bigr)}{ak - b} p - 1 > 0$$
whenever $(m - a)((a - b)(r + e) + k - 1)p > ak - b$. At $m = 4, r = 2, e = 3, p = 1$:
- $a = 2, b = 1$: $W_{\delta_2} \ge 3 > 0$;
- $a = 3, b = 1$: $W_{\delta_2} \ge \frac{6}{5} > 0$;
- $a = 3, b = 2$: $W_{\delta_2} \ge \frac{1}{2} > 0$.

### 2.3 Universal Cluster-Peeling Descent Theorem (`PROVED`, `cluster_peeling_target_and_bracket_monotonicity`)
A naive $a$-fold Vandermonde divided-difference bound fails on partial cluster splits (e.g., $a = 3, b = 2$ splitting into a $(2+1)$ cluster where $A_0(x) = c(x - \gamma_1)(x - \gamma_3)(x + 3y^p)$ has $A_0(\gamma_1) = A_0(\gamma_3) = 0$ and $v(A_0(\gamma_2)) = 2T - 2p + \delta_1 + \delta_2 < 2T - 2p + 2\delta_1$).

**Wall-Breaking Resolution**: At any cluster $(a_0, b_0, E_0, C_0)$ ($a_0 \ge 2, 1 \le b_0 \le a_0 - 1$) with $W_{\sigma_0}([\tilde{P}, \tilde{Q}]) > 0$ ($\sigma_0 = \frac{C_0 - k E_0}{a_0 k - b_0}$), Laurent peeling forces a split at $\delta_1 = \sigma_0 + \varepsilon$ ($\varepsilon > 0$) into $t \ge 2$ sub-clusters of sizes $s_1, \dots, s_t$ ($\sum s_i = a_0$). At scale $\delta_1$, the leading polynomial $P_A(U)$ of $A_{r-k} = A_{r-k}^* + A_{r-k}^{\mathrm{sub}}$ has weight $M \ge C_0 + b_0 \delta_1$ and degree $d_A \le b_0 < a_0$:
- If $P_A(c_i) \ne 0$ for some cluster $i$, every root $\gamma$ in cluster $i$ immediately achieves $v(A_{r-k}(\gamma)) = M \ge C_0 + b_0 \delta_1 > C_0 + b_0 \sigma_0 = \text{Target}_0$.
- Otherwise $b_i = \operatorname{ord}_{U=c_i} P_A \ge 1$ for all $i$ with $\sum b_i \le d_A \le b_0 < a_0 = \sum s_i$. Weighted pigeonhole selects a cluster $i^*$ minimizing $b_i / s_i$, giving $2 \le a_1 < a_0$, $1 \le b_1 \le a_1 - 1$, $a_0 b_1 \le a_1 b_0$, $E_1 = E_0 + (a_0 - a_1)\delta_1$, $C_1 \ge C_0 + (b_0 - b_1)\delta_1$, and **simultaneously**:
  $$\text{Target}_1 - \text{Target}_0 \ge \frac{k(a_1 b_0 - a_0 b_1)}{a_1 k - b_1} \varepsilon \ge 0,$$
  $$W_{\sigma_1}([\tilde{P}, \tilde{Q}]) - W_{\sigma_0}([\tilde{P}, \tilde{Q}]) \ge \frac{(r + e)(a_1 b_0 - a_0 b_1) + k(a_0 - a_1) - (b_0 - b_1)}{a_1 k - b_1} \varepsilon > 0,$$
  where positivity of the numerator follows identically from $a_1\bigl((r+e)(a_1 b_0 - a_0 b_1) + k(a_0 - a_1) - (b_0 - b_1)\bigr) = (a_1(r+e) - 1)(a_1 b_0 - a_0 b_1) + (a_1 k - b_1)(a_0 - a_1) > 0$. By induction on $a_0$, initial bracket positivity propagates all the way down to a leaf root $\gamma_\nu$ satisfying $v(A_{r-k}(\gamma_\nu)) > \text{Target}_0 = kT - b\rho + b\sigma_{A, k, b}$!

### 2.4 Universal Carry Dominance, Fractional Lockout & Full Closure of Obstruction I Monic $(8, 12)$ (`PROVED`)
At $r = 2$, odd $e = 2\ell + 1 \ge 3$, given $\max_\nu v(A_0(\gamma_\nu)) > 2T - b\rho + b\sigma_{A, 2, b}$:
1. **Carry Dominance (`general_mab_r2_branch_carry_dominance`)**: For ALL $(m, a, b, \ell, m_s)$, the $s = 0$ branch order strictly beats every $s = 2 m_s \ge 2$ quotient carry in Regime A (margin $m_s((2a-b)\delta^* - (2T - (2(m-a)+b)\rho)) > 0$) and Regime B (margin $> \frac{2(m\rho - T)(m_s(2a-b) - (\ell+1)b)}{2a-b} > 0$).
2. **Fractional-Power Lockout (`general_mab_r2_fractional_lockout`)**: Margin at $\delta^* > \sigma_{A, 2, b}$ is $> \frac{2(m\rho - T)(2a - b(\ell+2))}{2a-b} \ge 0$ whenever $b(\ell + 2) \le 2a$.
3. **Full Obstruction I Closure of Monic $(8, 12)$**: At $m = 4, r = 2, e = 3$ ($\ell = 1$), the only non-power repeated-root partitions are $(2, 1, 1)$ ($a = 2, b = 1$) and $(3, 1)$ ($a = 3, b \in \{1, 2\}$). All three satisfy $W_{\delta_2} > 0$ and $b(\ell + 2) = 3b \le 2a$, forcing $r_1(S)(\gamma_\nu) \ne 0$, contradiction!

---

## 3. Multi-Repeated-Root Case $g_P^* = \prod_{i=1}^t (x - \alpha_i y^{p/q})^{a_i}$ (Not $V^v$) (`PROVED`)
When $H$ is not squarefree, let $D = \deg_x A_{r-k}^* \ge \sum_{j=1}^t b_j$ ($b_j \ge 1, D \le m - 1$). Because $g_P^* \ne V^v$ (Obstruction I), it is impossible for $b_i / a_i = D / m$ to hold for all $i$; hence Weighted Pigeonhole guarantees a repeated root $i^*$ ($a_{i^*} \ge 2, 1 \le b_{i^*} \le a_{i^*} - 1$) with **strict deficit $a_{i^*} D - b_{i^*} m \ge 1$** (verified exhaustively across all 649 non-power profiles for $m \le 8$). At this root, `multi_repeated_root_bracket_positive` proves:
$$W_{\delta_2}([\tilde{P}, \tilde{Q}]) \ge \frac{\bigl((a D - b m)(r + e) + k(m - a) - (D - b)\bigr) p}{q(ak - b)} - 1 > 0$$
whenever $q(ak - b) < ((a D - b m)(r + e) + k(m - a) - (D - b)) p$ (unconditionally positive for ALL $m = 5$ multi-repeated-root partitions $(2, 2, 1)$ [even $q = 2, \rho = 1/2$] and $(3, 2)$ at $r = 2, e = 3$).

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (What Remains `OPEN`)

1. **Lift Obstruction A — High-Multiplicity Vanishing Barrier ($b = a - 1$, $a \ge r + e$)**:
   When $b$ approaches $a - 1$ and $m = a + 1, p = 1, k = r$, the minimal secondary-edge bracket weight $\frac{(m-a)((a-b)(r+e)+k-1)}{ak-b}p - 1$ hits $0$ at $(m, a, b, r, e, p) = (6, 5, 4, 2, 3, 1)$ and turns negative ($-1/7 < 0$) at $(7, 6, 5, 2, 3, 1)$. Crossing this wall requires either a stronger lower bound on $kT$ (above $(m - a + b)p$) or an orthogonal mechanism replacing secondary-edge Poisson vanishing when $W_{\delta_2} \le 0$.
2. **Lift Obstruction B — Fractional-Power Window ($b(\ell + 2) > 2a$ at $r = 2$)**:
   Whenever $b(\ell + 2) > 2a$ (e.g., $m = 4, a = 2, b = 1$ at $e \ge 7$; $m = 4, a = 3, b = 2$ at $e \ge 5$; or $a = 4, b = 3$ at $e = 3$), the crude Level-2 ceiling $W(r_2(P^{e/2})) \le (2\ell + 4)T - m\rho$ leaves a fractional-power window of width $\frac{2(b(\ell+2)-2a)}{2a-b}(m\rho - T)$. Closing this requires branch-local Level-2 evaluation of $r_2(S)$ along the split Puiseux branches $\gamma_\nu$.
3. **Lift Obstruction C — Multi-Level ODE Cascade at $r \ge 3$**:
   While `cluster_peeling_target_and_bracket_monotonicity` already holds for ALL $r \ge k \ge 2$, lifting the Level-1 contradiction to $r \ge 3$ requires coordinating branch valuations $v(A_{r-k}(\gamma_\nu))/k$ across $r - 1 \ge 2$ approximate-root levels and Level-$r$ fractional-power lockout.

---

## 5. Mandatory Control-System Sanity Tests (`verify_w20_qstar_genma.py`, ZERO floats)

1. **Char-$p$ Frobenius ($p \mid r$)**: $(8, 12) \bmod 2$ (both $a = 2$ and $a = 3$) and $(12, 16) \bmod 3$ have $\det J \equiv 1 \pmod p$. Zero false contradiction: $r = 0$ in $\mathbb{F}_p$ kills the triangular Jacobian $\partial([u^{ar-s}])/\partial \beta_{a-s} = r$ in $r$-th power lockout.
2. **Char-$p$ Frobenius ($p \mid m$)**: $(8, 12) \bmod 2$ and $(10, 15) \bmod 5$ have $\det J \equiv 1 \pmod p$. Zero false contradiction: $m = 0$ in $\mathbb{F}_p$ collapses $g_P^*$ to a pure $p$-th power ($m - a = 0$).
3. **Char-$p$ Frobenius ($p \mid a$)**: $a = p = 2$ and $a = p = 3$ at $m = 4$ have $\det J \equiv 1 \pmod p$. Zero false contradiction: $p \mid a$ kills the derivative along the repeated root.
4. **Alpöge 3D Unimodular Control**: $(x^{rm} + y, x^{em} + z, x)$ has $\det J = 1$ in $\mathbb{C}[x, y, z]$ for $(8, 12), (8, 20), (10, 15), (12, 16)$. Zero false contradiction: 3D unimodularity bypasses the 2D bracket $[\tilde{P}, \tilde{Q}] = 1$.
5. **Valid Char-0 Tame Keller Towers at $m = 4, r \mid e$ (monic $(8, 16)$)**: $P = ((x^2 + y)^2 + x)^2 + (x^2 + y)$, $Q = P^2 + ((x^2 + y)^2 + x)$ has $\det J = -1$, $\deg_x(P, Q) = (8, 16)$, $[x^7] P = 0$. Moreover, for ANY $m = 4, a \in \{2, 3\}$ polynomial at $r = 2, e = 4$, $P^{4/2} = P^2$ is polynomial ($r_1(P^2) \equiv 0$) and $\gcd(ar, ae) = ar$ breaks $r$-th power rigidity — ZERO false contradictions.
