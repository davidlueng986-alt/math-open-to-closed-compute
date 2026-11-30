# Wave 19 (`JC2` Precision Wall-Breaking Siege on `Q*` Final Repeated-Root Stratum, $m \ge 3$)

**Date**: November 30, 2026  
**Builds directly on**: W18-01 (`research/JACOBIAN-C2/wave18-qstar-alldeg/`, commit `c2095044b3f036d7fec42d616fc8d8b3f6e0e023`) — zero re-proving of $(2r, 2e)$ or squarefree $g_P^*(x, 1)$.

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism / Exact Obstruction |
| :--- | :---: | :--- |
| **Obstruction I — Minimal Sharp Repeated-Root Stratum: ALL Monic $(6, 9)$ & $(6, 15)$** ($m = 3, r = 2, e \in \{3, 5\}$, repeated root $g_P^* = (x - \alpha y^p)^2(x + 2\alpha y^p)$) | **`PROVED`** | **100% FULL CLOSURE** (combining W18 squarefree + W19 repeated-root). Secondary-Edge Poisson Vanishing ($W_{\delta_2}([\tilde{P}, \tilde{Q}]) \ge \frac{2}{2r-1} > 0$) + $r$-th Power Lockout of $A_0^*$ + Laurent Peeling Root-Splitting ($\delta^* > \frac{2T - 3p}{3}$) + Exact Quadratic Difference Identity + Branch-Local $s = 0$ Carry Dominance + Level-2 Fractional-Power Lockout. |
| **Obstruction I — Unconditional Root-Splitting & Squarefreeness of $g_P(x, y)$ at $m = 3$ for ALL $r \ge 2, e \ge 2, \gcd(r, e) = 1$** | **`PROVED`** | `m3_secondary_edge_bracket_positive` + `m3_slope_monotonicity_and_lockout_gap`: for EVERY $(r, e)$ with $\gcd(r, e) = 1$, $\delta_2 > \sigma_{A, k^*}$ strictly and Laurent peeling forces $g_P(x, y) = 0$ to split at $\delta^* > \sigma_{A, k^*}$ ($\operatorname{disc}_x(g_P) \not\equiv 0$ unconditionally). |
| **Obstruction I — Branch-Local $s = 0$ Carry Dominance at $m = 3, r = 2$ for ALL odd $e \ge 3$** | **`PROVED`** | `m3_r2_branch_carry_dominance`: for ALL odd $e = 2\ell + 1 \ge 3$ and ALL $s = 2 m_s \ge 2$, $\delta^* > \frac{2T - 3p}{3}$ forces the branch-local $s = 0$ term $\binom{e/2}{\ell+1} A_0(\gamma_\nu)^{\ell+1}$ to strictly dominate every $s \ge 2$ quotient carry in both regimes ($\ell + 1 \ge 3 m_s$ and $\ell + 1 < 3 m_s$). |
| **Obstruction I — General Multiplicity $a \ge 2$ ($m \ge 3, 2 \le a \le m-1$, squarefree cofactor $H$, $b = 1$)** | **`PROVED`** | `general_ma_secondary_edge_bracket_positive`: Universal Secondary-Edge Poisson Bracket Positivity $W_{\delta_2}([\tilde{P}, \tilde{Q}]) \ge \frac{(m-a)((a-1)(r+e)+k-1)}{ak-1} p - 1 \ge \frac{2a-2}{ak-1} > 0$ for ALL $r \ge k \ge 2, e \ge 2, p \ge 1$. |
| **Obstruction II — Linear-Power Exclusion & $(rk)$-th Approximate-Root Reduction ($g_P^* = V^k$, $k \ge 2$)** | **`PROVED`** | `obstruction2_no_linear_power_collapse`: $[x^{m-1}] g_P^* = 0$ in char $0$ forces $m_0 = \deg V \ge 2$ (Obstruction II is **vacuous for all prime $m$**, including $m = 3$; minimal case is $m = 4, k = 2, V = x^2 - \alpha^2 y^d$). Passing to $h_P = \operatorname{App}_{rk}(P)$ converts $m_0$-divisible powers to integer $h_P$-levels and forces $U_h(z) = W(z)^r$ ($\deg W \le k, [z^1] W = 0$) at roots of squarefree $V$. |
| **Remaining Repeated-Root `Q*` Stratum** ($m = 3, r = 2, e \ge 7$; $m = 3, r \ge 3$; $m \ge 4$ repeated roots & Obstruction II) | **`OPEN`** | **Razor-Sharp Lift-Obstruction Diagnosis (Section 4)**: (1) at $m = 3, r = 2, e \ge 7$, subleading $A_0^{\mathrm{sub}}$ can inflate $W(r_2(P^{e/2}))$ up to $(e+3)T - 3p$, opening a fractional-power window $[(\ell+1)(2T - p + \delta^*),\, (e+3)T - 6p]$; (2) at $m = 3, r \ge 3$, multi-coefficient valuation stratification across $r - 1$ levels; (3) in Obstruction II ($k \ge 2$), nontrivial $W(z) = 1 + \sum_{j=2}^k w_j z^j$ is genuinely realized by char-0 tame towers $P = ((x^2+y)^2 + x)^r + (x^2+y)$ ($U_h = (1 + x z^2)^r$), reconstructing $g_P$ and reducing back to Obstruction I + $m_0$-divisible powers ($k \nmid q$). |

---

## 2. Wall-Breaking Architecture: Secondary-Edge Peeling & Branch-Local Cascade

### 2.1 Obstruction I at $m = 3$ (ALL $r \ge 2, e \ge 2, \gcd(r, e) = 1$)
At $m = 3$, Tschirnhausen normalization $[x^2] g_P^* = 0$ and $g_P^* \ne x^3$ force the **unique** repeated-root form (up to scaling, with $q = 1, p \ge 1$):
$$g_P^*(x, y) = (x - y^p)^2 (x + 2 y^p) = x^3 - 3 x y^{2p} + 2 y^{3p}.$$
Wave 18 Theorem A evaluated at the two distinct roots $x = y^p$ and $x = -2 y^p$ forces, for every active $k \in S_{\max}$ ($2 \le k \le r$, $W(A_{r-k}^*) = kT < 3kp$):
$$A_{r-k}^*(x, y) = c_k \, y^{kT - 2p} (x - y^p)(x + 2 y^p), \qquad c_k \ne 0, \quad kT \ge 2p.$$

1. **Tame Shift & Secondary-Edge Poisson Vanishing (`PROVED`, `m3_secondary_edge_bracket_positive`)**:
   Under the tame automorphism $x = u + y^p$, $\tilde{P}(u, y) = P(u + y^p, y)$ has top edge from $(3r, 0)$ to $(2r, rp)$ with $\tilde{P}_{\mathrm{top}} = u^{2r}(u + 3 y^p)^r$. For $k \in S_{\max}$, $A_{r-k}^*(g_P^*)^{r-k}$ contributes $3^{r-k+1} c_k u^{2r - 2k + 1} y^{(r-k)p + kT - p}$, whose slope from $(2r, rp)$ is:
   $$\sigma_{A, k} = \frac{kT - (k + 1)p}{2k - 1} = \frac{T - p}{2} - \frac{3p - T}{2(2k - 1)} \ge -\frac{(k - 1)p}{2k - 1}.$$
   Since $3p - T > 0$, $\sigma_{A, k}$ is strictly increasing in $k$ (`m3_slope_monotonicity_and_lockout_gap`), maximized uniquely at $k^* := \max S_{\max} \in \{2, \dots, r\}$. The secondary Newton-polygon slope $\delta_2 := \max_{i < 2r} \frac{j - rp}{2r - i} \ge \sigma_{A, k^*}$ satisfies:
   $$W_{\delta_2}([\tilde{P}_{\delta_2\text{-top}}, \tilde{Q}_{\delta_2\text{-top}}]) = (2r + 2e - 1)\delta_2 + (r + e)p - 1 \ge \frac{r + e + k^* - 1}{2k^* - 1} p - 1 \ge \frac{2}{2r - 1} > 0,$$
   forcing $[\tilde{P}_{\delta_2\text{-top}}, \tilde{Q}_{\delta_2\text{-top}}] = 0$ unconditionally. Since $\gcd(2r, 2e) = 2$,
   $$\tilde{P}_{\delta_2\text{-top}}(u, y) = 3^r y^{rp} \bigl(u^2 + \beta_1 u y^{\delta_2} + \beta_0 y^{2\delta_2}\bigr)^r.$$

2. **$r$-th Power Lockout & Laurent Peeling Root-Splitting (`PROVED`, `m3_slope_monotonicity_and_lockout_gap`)**:
   No $A_{r-k} g_P^{r-k}$ ($k \ge 2$) can hit $u^{2r-1}$ (since $\deg_u \le 2r - 2$), and the only term reaching $u^{2r-2}$ ($k = 2$) has slope $\le T - 2p < \frac{2T - 3p}{3} = \sigma_{A, 2} \le \sigma_{A, k^*}$. Hence $[u^{2r-1}]$ and $[u^{2r-2}]$ of $\tilde{P}_{\delta_2\text{-top}}$ come **exclusively** from $g_P^r$. In characteristic $0$ ($r \ne 0$), these two coefficients uniquely determine $(\beta_1, \beta_0)$ from $g_P$ alone, forcing $\tilde{P}_{\delta_2\text{-top}} = (g_P^r)_{\delta_2\text{-top}}$ and locking $A_{r-k^*}^*$ strictly below the $\delta_2$-edge:
   $$\delta_2 > \sigma_{A, k^*}.$$
   If $u^2 + \beta_1 u y^{\delta_2} + \beta_0 y^{2\delta_2} = (u + \gamma y^{\delta_2})^2$ is a double root, applying the Laurent shift $v = u + \gamma y^{\delta_2}$ (which preserves $[v, y] = 1$ in $\mathbb{C}((y^{-1}))[u]$ and leaves $3^{r-k^*+1} c_{k^*} v^{2r - 2k^* + 1} y^{(r-k^*)p + k^* T - p}$ invariant since $\delta_2 < p$) strictly lowers the secondary slope. Because the slope can never reach $\sigma_{A, k^*}$, peeling terminates at a **squarefree quadratic splitting edge** $\delta^* > \sigma_{A, k^*}$ where $g_P(x, y) = 0$ splits into two distinct Puiseux roots $\gamma_1(y), \gamma_2(y)$ with $\gamma_1 - \gamma_2 = 2\sqrt{-\tilde{d}_0/3}\, y^{\delta^*} + o(y^{\delta^*})$. In particular, $\operatorname{disc}_x(g_P) \not\equiv 0$ unconditionally.

### 2.2 Full Closure of Monic $(6, 9)$ & $(6, 15)$ ($m = 3, r = 2, e \in \{3, 5\}$) (`PROVED`)
At $r = 2$, $k^* = 2$ and $\delta^* > \frac{2T - 3p}{3}$:
1. **Exact Quadratic Difference Lower Bound**: For arbitrary $A_0 = A_0^* + A_0^{\mathrm{sub}}$ ($\deg_x A_0 \le 2$),
   $$A_0(\gamma_1) - A_0(\gamma_2) = (\gamma_1 - \gamma_2) A_0'\!\left(\frac{\gamma_1 + \gamma_2}{2}\right) = 6 c \sqrt{-\tilde{d}_0 / 3}\, y^{2T - p + \delta^*} + o(y^{2T - p + \delta^*}) \ne 0,$$
   so $\max\bigl(v(A_0(\gamma_1)),\, v(A_0(\gamma_2))\bigr) \ge 2T - p + \delta^* > \frac{8T - 6p}{3} \ge \frac{2p}{3} > 0$.
2. **Branch-Local $s = 0$ Carry Dominance (`PROVED` for ALL odd $e = 2\ell + 1 \ge 3$, `m3_r2_branch_carry_dominance`)**:
   At the maximizing branch $\gamma_\nu$, the $s = 0$ Level-1 term $\binom{e/2}{\ell+1} A_0(\gamma_\nu)^{\ell+1}$ has $y$-degree $\ge (\ell+1)(2T - p + \delta^*)$. For every $s = 2 m_s \ge 2$ quotient carry ($k = \ell + 1 + m_s$):
   - When $\ell + 1 \ge 3 m_s$, $(A_0^*)^k / (g_P^*)^{2 m_s}$ retains $(x - y^p)^{\ell + 1 - 3 m_s}$, giving strict margin $m_s(3\delta^* - 2T + 3p) > 0$.
   - When $\ell + 1 < 3 m_s$, the pure $W$-weight bound $2(\ell + 1 + m_s)T - 6 m_s p$ gives strict margin $> \frac{2(3 m_s - \ell - 1)}{3}(3p - T) > 0$.
   Every lower $m$-divisible power $c_{3q} P^{q/2}$ ($q < e$) has order $\le \frac{q+1}{2} v(A_0(\gamma_\nu)) < (\ell+1) v(A_0(\gamma_\nu))$.
3. **Fractional-Power Lockout at $e \in \{3, 5\}$ (`PROVED`, `m3_r2_e3_e5_fractional_lockout`)**:
   At Level 2, $P^{e/2}$ has no $s = 0$ term ($r = 2$), so $W(r_2(P^{e/2})) \le (e + 3)T - 3p$. Since $g_P^*$ is not a cube, every fractional power $c_j P^{j/6}$ ($3 \nmid j$) surviving Level 2 satisfies $(j + 6)p \le (e + 3)T - 3p \implies (j + 3)p \le (2\ell + 4)T - 6p$. For $\ell \in \{1, 2\}$ ($e \in \{3, 5\}$):
   $$(\ell + 1)(2T - p + \delta^*) - \bigl((2\ell + 4)T - 6p\bigr) > \frac{2(2 - \ell)}{3}(3p - T) \ge 0,$$
   strictly locking out all fractional powers at Level 1. Thus $r_1(S)(\gamma_\nu) \ne 0$, contradicting $r_1(S) \equiv 0$.

---

## 3. General Multiplicity $a \ge 2$ & Obstruction II ($g_P^* = V^k$)

- **General Multiplicity $a \ge 2$ (`PROVED`, `general_ma_secondary_edge_bracket_positive`)**:
  For $g_P^* = (x - y^p)^a H(x, y)$ ($m \ge 3$, $2 \le a \le m - 1$, $H$ squarefree of degree $m - a \ge 1$) and $(x - y^p)^1 \parallel A_{r-k}^*$, we have $kT \ge (m - a + 1)p$, $\delta_2 \ge -\frac{(k - 1)(m - a)p}{ak - 1}$, and
  $$W_{\delta_2}([\tilde{P}_{\delta_2\text{-top}}, \tilde{Q}_{\delta_2\text{-top}}]) \ge \frac{(m - a)\bigl((a - 1)(r + e) + k - 1\bigr)}{ak - 1} p - 1 \ge \frac{2a - 2}{ak - 1} > 0$$
  for ALL $r \ge k \ge 2, e \ge 2, p \ge 1$.
- **Obstruction II (`PROVED` Linear-Power Exclusion & $(rk)$-th Reduction, `obstruction2_no_linear_power_collapse`)**:
  If $g_P^* = V^k$ ($k \ge 2$), then $[x^{m-1}] g_P^* = 0$ and $g_P^* \ne x^m$ force $m_0 = \deg V \ge 2$ in char $0$ (vacuous for all prime $m$). Passing to the $(rk)$-th approximate root $h_P = \operatorname{App}_{rk}(P)$ ($\deg_x h_P = m_0, h_P^* = V$) absorbs all $m_0$-divisible powers $c_{qm_0} P^{q/(rk)}$ into integer $h_P$-levels; when $V$ is squarefree (automatic at $m_0 = 2$), Wave 18 Theorem C locks out all $m_0 \nmid j$ powers and Theorem A forces $U_h(z) = W(z)^r$ ($\deg W \le k, [z^1] W = 0$) at every root of $V$.

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (What Remains `OPEN`)

1. **$m = 3, r = 2, e \ge 7$ ($\ell \ge 3$)**: While branch-local $s = 0$ carry dominance is `PROVED` for ALL odd $e \ge 3$, the crude Level-2 bound $W(r_2(P^{e/2})) \le (e+3)T - 3p$ leaves a fractional-power window $[(\ell+1)(2T - p + \delta^*),\, (2\ell+4)T - 6p]$ of width $\frac{2(\ell-2)}{3}(3p - T)$ whenever $A_0^{\mathrm{sub}}$ breaks $(g_P^*)^{\lfloor k/2 \rfloor}$-divisibility of $r_2(P^{e/2})$ at cost $O(1)$. Closing $e \ge 7$ requires evaluating $r_2(S)$ on the **split Puiseux branches** $\gamma_1, \gamma_2$ (or showing $A_0^{\mathrm{sub}}$ terms inflating $r_2$ simultaneously force a larger cross-term in $r_1$, as seen in Probe 8).
2. **$m = 3, r \ge 3, \gcd(r, e) = 1$**: Root-splitting ($\delta^* > \sigma_{A, k^*}$) is `PROVED` for ALL $r, e \ge 2$, but lifting the branch-local ODE cascade across $r - 1 \ge 2$ levels requires tracking potentially distinct branch valuations $v(A_{r-k}(\gamma_\nu))/k$ across $k \in \{2, \dots, r\}$ together with Level-$r$ fractional-power lockout.
3. **Obstruction II ($g_P^* = V^k$, $k \ge 2$, $m \ge 4$ composite)**: The $(rk)$-th ODE cascade equation $U_h(z) = W(z)^r$ ($\deg W \le k, [z^1] W = 0$) admits genuine nontrivial solutions — concretely realized by the valid char-0 tame Keller tower $P = ((x^2 + y)^2 + x)^r + (x^2 + y)$ with $U_h(z) = (1 + x z^2)^r$! Thus $U_h = W^r$ only reconstructs $g_P = h_P^k + w_2 h_P^{k-2} + \dots + w_k$, feeding directly back into Obstruction I plus $m_0$-divisible powers $c_{q m_0} P^{q/(rk)}$ ($k \nmid q$).

---

## 5. Mandatory Control-System Sanity Tests (`verify_w19_qstar_reproot.py`, ZERO floats)

1. **Char-$p$ Frobenius ($p \mid r$)**: $((x-y)^2(x+2y))^r + x$, $x^{em} + y$ has $\det J \equiv 1 \pmod p$ for $(6, 9) \bmod 2$, $(9, 12) \bmod 3$, $(15, 6) \bmod 5$. Zero false contradiction: $r = 0$ in $\mathbb{F}_p$ destroys $[u^{2r-1}] = r \beta_1$ recovery and $r$-th power extraction.
2. **Char-$p$ Frobenius ($p \mid m$)**: $((x^p + y^p)^r - y, (x^p + y^p)^e + x)$ has $\det J \equiv 1 \pmod p$ for $(6, 9) \bmod 3$ and $(10, 15) \bmod 5$. Zero false contradiction: $m = 0$ in $\mathbb{F}_p$ breaks linear-power exclusion (`obstruction2_no_linear_power_collapse`) and forces $a = m = p$ ($m - a = 0$).
3. **Char-$p$ Frobenius ($p \mid a_i$)**: $((x^p + y^p)^2 + x, (x^p + y^p)^3 + y)$ has $\det J \equiv 1 \pmod p$ for $a_i = p \in \{2, 3\}$. Zero false contradiction: $p \mid a_i$ kills the derivative along the repeated root.
4. **Alpöge 3D Control**: $(x^{rm} + y, x^{em} + z, x)$ has $\det J = 1$ in $\mathbb{C}[x, y, z]$ for $(6, 9), (6, 15), (9, 12), (8, 12)$. Zero false contradiction: 3D unimodularity bypasses the 2D bracket $[\tilde{P}, \tilde{Q}] = 1$.
5. **Valid Char-0 Tame Keller Towers with Repeated Top Roots ($r \mid e$)**: $P = ((x^2 + y)^2 + x)^r + (x^2 + y)$, $Q = P^k + ((x^2 + y)^2 + x)$ has $\det J = -1$, $[x^{4r-1}] P = 0$, and $g_P^* = (x^2 + y)^2$ (both Obstruction I and Obstruction II!). Also $P = ((x + y^2)^m + y)^2 + (x + y^2)$, $Q = P^2 + ((x + y^2)^m + y)$ has $\det J = 1$. Zero false contradiction: $r \mid e$ gives $\gcd(ar, ae) = ar$ (no $r$-th power rigidity) and $U_h = (1 + x z^2)^r$ is genuinely satisfied.
