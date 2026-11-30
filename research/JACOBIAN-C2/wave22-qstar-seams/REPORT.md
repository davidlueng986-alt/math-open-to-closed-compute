# Wave 22 (`JC2` Final Wave 3/3 of All-In `Q*` Closure Campaign — W22-04: Sealing Seam 1 `W21-03` Micro-Crack A' & Seam 2 `W21-05` Non-Pure-Power $V = \prod L_i^{e_i}$)

**Date**: December 1, 2026  
**Builds directly on**: `W21-03` (`research/JACOBIAN-C2/wave21-qstar-highmult/REPORT.md`, commit `4da5a13c`) and `W21-05` (`research/JACOBIAN-C2/wave21-qstar-obs2rec/REPORT.md`, commit `25dc2984`).  
**Files**:
- `JC2QStarSeamsW22.lean` (Pure Lean 4.36.0 core, zero imports, zero `sorry`, `#print axioms`, `-DwarningAsError=true` clean)
- `verify_w22_qstar_seams.py` (Exact SymPy verification, zero floats — 100% PASS)

---

## 1. Executive Verdict & Epistemic Ledger

| Target | Status | Summary / Exact Mechanism |
| :--- | :---: | :--- |
| **Seam 1 (`W21-03` Micro-Crack A') — Global $u_0$-Divisibility Floor ($\delta_1 > \delta_{\mathrm{poly}}^{(0)} > \delta_{\mathrm{crit}}^{(0)}$)** | **`PROVED`** | For ALL $m \ge q a_0 + 1, a_0 \ge 2, r \ge 2, e \ge 3, \gcd(r,e)=1, p, q \ge 1$, global polynomiality in $\mathbb{C}[u_0, y^{1/q}]$ forces $\delta_1 > \delta_{\mathrm{poly}}^{(0)} := \frac{1/(qe) - E_0}{a_0} > \delta_{\mathrm{crit}}^{(0)}$ strictly (`global_u0_divisibility_floor_exceeds_crit`). Immediately kills W21-03's first $(2,3)$ witness $(E_0=3, a_0=22, \delta_1=-1/8)$ as well as $(8, -1/3)$ and $(27, -1/10)$ (`u0_divisibility_floor_kills_level0_witnesses`). |
| **Seam 1 (`W21-03` Micro-Crack A') — Zero-Weight Wronskian Impossibility ($E_s = a_s$)** | **`PROVED`** | At ANY depth $s \ge 0$ (even in $\mathbb{C}[u_s, y^{\pm 1/Q_s}]$), $E_s = a_s$ ($W_{\mathrm{num}} = 0$) forces $W_P = W_Q = 0$, hence $[\tilde{P}_{s,\mathrm{top}}, \tilde{Q}_{s,\mathrm{top}}] = W_Q f' g - W_P f g' \equiv 0 \ne 1$ (`zero_weight_wronskian_impossibility`). Unconditionally kills ALL $E_{s+1} = a_{s+1}$ divisibility hits. |
| **Seam 1 (`W21-03` Micro-Crack A') — Local Single-Branch Polynomiality Barrier** | **`REFUTED`** *(as standalone closure for $\delta_1 > \delta_{\mathrm{poly}}^{(0)}, W_{\mathrm{num}} > 0$)* | Explicit pure-$\mathbb{Q}$ polynomial witness $(P_9, Q_9) \in \mathbb{Q}[u_0, y]^2$ at $(E_0=3, a_0=9, a_1=2, \delta_1 = -1/4 > -8/27 = \delta_{\mathrm{poly}}^{(0)})$ achieves $[\tilde{P}_{1, \delta_{\mathrm{crit}}^{(1)}\text{-top}}, \tilde{Q}_{1, \delta_{\mathrm{crit}}^{(1)}\text{-top}}]_{u_1, y} = 1$ identically with **zero** negative $y$-powers in the top edge, while globally $[P_9, Q_9]_{u_0, y} = u_0^4 y \ne 1$ (vanishing at $u_0 = 0$). Residual Micro-Crack A' for $\delta_1 > \delta_{\mathrm{poly}}^{(0)}, W_{\mathrm{num}} > 0$ remains **`OPEN`** and strictly requires **global multi-branch coupling** ($u_0 = 0$ vs $u_1 = 0$). |
| **Seam 2 (`W21-05` Lift-Obstruction #2) — Minimal Case $m_0 = 3, V = L_1^2 L_2, k = 3, r = 2, e = 3$ (Monic $(18, 27)$)** | **`PROVED`** | **100% CLOSED** across ALL $d_1 \in \{5, 6, 7, 8\}$ and ALL splitting slopes $\delta_2 \ge \sigma$ (`seam2_minimal_18_27_complete_closure`): (i) $\delta_2 = \sigma$ is killed at $d_1 = 5$ by $\delta_2 > \delta_{\mathrm{poly}}^{(0)} = -4/9$ and at $d_1 \in \{6, 7, 8\}$ by Remainder-Degree Factorization (`deg_X(R_\sigma) = 3 < 6 = deg_X(\tilde{G}_\sigma + G_\sigma)`); (ii) $\delta_2 > \sigma$ forces $\delta_2 \ge 0$ for $d_1 \in \{6,7,8\}$ (closed by W21-03), while for $d_1 = 5$ the unique negative slope $\delta_2 = -1/3$ ($d=3, a_1=2, E_1=5/3$) preserves $Q_1(a_1-E_1) = 1 \le a_1 - 1$, has $\sigma_1 = -7/12 > -22/27 = \delta_{\mathrm{crit}}^{(1)}$ ($W_{\sigma_1} = 25/12 > 0$), and admits no nested sub-cluster $a_2 \ge 2$. |
| **Seam 2 (`W21-05` Lift-Obstruction #2) — General $V = \prod L_i^{e_i}$ ($r = 2$, odd $k \ge 3$, odd $e \ge 3$)** | **`PROVED`** *(at $\sigma$-edge & homogeneous layer)* / **`CONDITIONAL`** *(on Residual Seam 1 A' for $\delta_2 > \sigma$ negative splits)* | Universal Homogeneous Residual Jacobian Nonvanishing (`seam2_homogeneous_residual_degree_and_no_D2_cancel`) and Universal Remainder-Degree Factorization (`seam2_sigma_slope_strictly_below_one_and_deg_bound`) hold for **ALL** non-pure-power $V = \prod L_i^{e_i}$. The ONLY remaining lift obstruction at high $a_0 = k e_1 \ge 8$ reduces directly to **Seam 1's Residual Micro-Crack A'**! |

---

## 2. Core Wall-Breaking Theorems

### 2.1 Seam 1: Global $u_0$-Divisibility Floor Theorem (`PROVED`, `global_u0_divisibility_floor_exceeds_crit`)
Let $\tilde{P}_0, \tilde{Q}_0 \in \mathbb{C}[u_0, y^{1/q}]$ satisfy $[\tilde{P}_0, \tilde{Q}_0]_{u_0, y} = 1$ with Level-0 vertices $(a_0 r, E_0 r)$ and $(a_0 e, E_0 e)$ where $E_0 = (m - a_0) p / q$, $m \ge q a_0 + 1$, $a_0 \ge 2$, $r \ge 2$, $e \ge 3$, $\gcd(r, e) = 1$, $p, q \ge 1$. Let $\delta_1 < p/q$ be the Level-0 secondary edge slope.
- **If $\delta_1 < \delta_{\mathrm{poly}}^{(0)} := \frac{1/(qe) - E_0}{a_0}$**: Then $q W_{\delta_1}(\tilde{P}_0) < q W_{\delta_1}(\tilde{Q}_0) < 1$, so neither $\tilde{P}_0$ nor $\tilde{Q}_0$ can contain any monomial $u_0^0 y^{j/q}$ ($j \ge 1$). Hence $\tilde{P}_0(0, y), \tilde{Q}_0(0, y) \in \mathbb{C}$, forcing $u_0 \mid \partial_y \tilde{P}_0$ and $u_0 \mid \partial_y \tilde{Q}_0$, so $u_0 \mid [\tilde{P}_0, \tilde{Q}_0]_{u_0, y} = 1$, contradiction.
- **If $\delta_1 = \delta_{\mathrm{poly}}^{(0)}$**: Then $q W_{\delta_1}(\tilde{Q}_0) = 1$ while $q W_{\delta_1}(\tilde{P}_0) = r/e < 1$, so $u_0^0 y^{1/q}$ MUST appear in $\tilde{Q}_{0, \delta_1\text{-top}} = c_Q H^e$. Hence $H(0, y) \ne 0$, which forces $\tilde{P}_{0, \delta_1\text{-top}} = c_P H^r$ to contain a nonzero $u_0^0$-term of $y$-exponent $\frac{r}{qe} \notin \frac{1}{q}\mathbb{Z}$ (since $\gcd(r, e) = 1, e \ge 3$), contradicting $\tilde{P}_0 \in \mathbb{C}[u_0, y^{1/q}]$.
- **Strict Dominance over $\delta_{\mathrm{crit}}^{(0)}$**:
  $$\delta_{\mathrm{poly}}^{(0)} - \delta_{\mathrm{crit}}^{(0)} = \frac{e\bigl((m - a_0)p - a_0(q - 1)\bigr) + a_0 r - 1}{q e a_0 (a_0(r + e) - 1)} > 0 \quad \text{UNCONDITIONALLY!}$$
  This immediately eliminates W21-03's first $(2,3)$ witness $(E_0 = 3, a_0 = 22, \delta_1 = -1/8 \le -4/33 = \delta_{\mathrm{poly}}^{(0)})$, as well as $(8, -1/3)$ and $(27, -1/10)$.

### 2.2 Seam 1: Zero-Weight Wronskian Impossibility & Anti-Fake-Closure Sharpness Witness (`PROVED` / `REFUTED`)
At any level $s \ge 0$, writing $\tilde{P}_{s,\mathrm{top}} = y^{W_P} f(Z)$ and $\tilde{Q}_{s,\mathrm{top}} = y^{W_Q} g(Z)$ ($Z = u_s y^{-\delta_{\mathrm{crit}}^{(s)}}$), the bracket equation $[\tilde{P}_{s,\mathrm{top}}, \tilde{Q}_{s,\mathrm{top}}]_{u_s, y} = 1$ reduces identically to $W_Q f'(Z) g(Z) - W_P f(Z) g'(Z) = 1$.
- Whenever $E_s = a_s$ ($W_{\mathrm{num}} = 0$), $W_P = W_Q = 0$ gives $0 = 1$, killing ALL $E_{s+1} = a_{s+1}$ hits unconditionally (`zero_weight_wronskian_impossibility`).
- **Local Realizability Sharpness Witness (Anti-Fake-Closure)**: At $(E_0 = 3, a_0 = 9, a_1 = 2, \delta_1 = -1/4 > -8/27 = \delta_{\mathrm{poly}}^{(0)})$, the pure-$\mathbb{Q}$ polynomial pair
  $$P_9 = \tfrac{1}{256} u_0^2 y^2 (u_0^4 y - 1)^4 + \tfrac{1}{2} u_0^2 y (u_0^4 y - 1), \quad Q_9 = \tfrac{4}{3}\!\left(\tfrac{1}{4096} u_0^3 y^3 (u_0^4 y - 1)^6 + \tfrac{3}{64} u_0^3 y^2 (u_0^4 y - 1)^3 + \tfrac{3}{2} u_0^3 y\right)$$
  satisfies $[\tilde{P}_{1, -7/12\text{-top}}, \tilde{Q}_{1, -7/12\text{-top}}]_{u_1, y} = 1$ identically (with ZERO negative $y$-powers in the top edge!), while globally $[P_9, Q_9]_{u_0, y} = u_0^4 y \ne 1$ (vanishing at $u_0 = 0$).

### 2.3 Seam 2: Universal Homogeneous Residual Jacobian & Remainder-Degree Factorization (`PROVED`)
For any non-pure-power $V = \prod_{i=1}^t L_i^{e_i}$ ($\gcd(e_1, \dots, e_t) = 1, t \ge 2, m_0 = \sum e_i \ge 3$), odd $k \ge 3$, $r = 2, e = 3$, and $V^k \mid (r_1^*)^2$ with $V^{\lceil k/2 \rceil} \nmid r_1^*$:
1. **Homogeneous Residual Jacobian Nonvanishing**: With $T_2^* = \frac{3}{8}(r_1^*)^2 / g_P^* \in \mathbb{C}[x, y]$,
   $$\operatorname{Jac}(r_1^*, T_2^*) = -\frac{3}{8} \frac{(r_1^*)^2}{(g_P^*)^2} \operatorname{Jac}(r_1^*, g_P^*) \ne 0$$
   (since $\operatorname{Jac}(r_1^*, V) = 0$ would force $r_1^* = \lambda V^s$ with $2s \ge k \implies V^{\lceil k/2 \rceil} \mid r_1^*$, contradiction!). Its degree is $3 d_1 - m - 2 \ge \frac{m-1}{2} \ge 4 > 0$, and no $D_2 \in \mathbb{C}[x,y]$ with $\operatorname{Jac}(P^*, D_2^*) \ne 0$ can cancel it since $2m + d_2 - 2 > 3 d_1 - m - 2$ (`seam2_homogeneous_residual_degree_and_no_D2_cancel`).
2. **Universal Remainder-Degree Factorization on the $\sigma$-Edge**: In coordinates $(X, Y) = (L_1, L_2)$ with $a = k e_1$ and $b = v_{L_1}(r_1^*) < a$, the slope $\sigma = \frac{(d_1 - b) - 2(m - a)}{2a - b}$ satisfies $1 - \sigma = \frac{2m - d_1}{2a - b} > 0$ unconditionally (`seam2_sigma_slope_strictly_below_one_and_deg_bound`). Hence every monomial $X^i Y^j$ of $r_1$ with $i \ge a$ has strictly smaller $W_\sigma$-weight than $X^b Y^{d_1 - b}$, so $\deg_X(R_\sigma) \le a - 1 < a = \deg_X(\tilde{G}_\sigma + G_\sigma)$. Whenever $W_{\delta_2}([P, Q]) > 0$, $(\tilde{G}_{\delta_2} - G_{\delta_2})(\tilde{G}_{\delta_2} + G_{\delta_2}) = R_{\delta_2}$ forces $R_{\delta_2} = 0$, killing $\delta_2 = \sigma$ unconditionally!
3. **Complete Closure of Minimal $V = L_1^2 L_2, k = 3, r = 2, e = 3$ (Monic $(18, 27)$)**: Verified exhaustively for all $d_1 \in \{5, 6, 7, 8\}$ and all $\delta_2 \ge \sigma$ (`seam2_minimal_18_27_complete_closure`).

---

## 3. Mandatory Control-System Sanity Tests (`verify_w22_qstar_seams.py`, ZERO floats)

1. **Laurent $\mathrm{CE}_2$ ($\mathbb{C}[u^{\pm 1}, y^{\pm 1}]$)**: Seam 1's Global $u_0$-Divisibility Floor **genuinely breaks** for Laurent polynomials — at $(6, 5, 4, 2, 3, 1)$, $\tilde{P}_{\mathrm{top}} = -3 u^{10} y^2 + u^{-2}$, $\tilde{Q}_{\mathrm{top}} = u^{15} y^3 - \frac{1}{2} u^3 y$ violates $W_{\delta_1}(\tilde{Q}_0) \ge 1$ (having $W_{-1/6} = 1/2 < 1$) yet satisfies $[\tilde{P}_{\mathrm{top}}, \tilde{Q}_{\mathrm{top}}] = 1$.
2. **Char-$p$ Frobenius ($p \mid r, k, m_0$)**: Verified $\det J \equiv 1 \pmod p$ at $(18, 27)$ mod $2$ and mod $3$; moreover, $\operatorname{Jac}(r_1^*, T_2^*) \equiv 0 \pmod 3$ at $f = 1$ ($2f + 1 = 3 \equiv 0 \pmod 3$), confirming our residual Jacobian rigidity is genuinely char-0 specific.
3. **Valid Char-0 Tame Keller Towers ($r \mid e$)**: $U = y + x^9, V = x + U^2, W = U + V^2$ has $\det J(V, W) = 1$ and degrees $(18, 36)$ ($m = 9, r = 2, e = 4$).
4. **Alpöge 3D Control**: $(x^{18} + y, x^{27} + z, x)$ has $\det J = 1$, and $\det J(V, V^2 + U, V^3 + U^2) = 0$ for $V = x^2 y, U = yz$ confirms 2D Euler Jacobian rigidity is genuinely 2D-specific.

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (Unifying Seam 1 & Seam 2)

- **Seam 2 Minimal Case ($m_0 = 3, V = L_1^2 L_2, k = 3, r = 2, e = 3$, Monic $(18, 27)$)**: **100% SEALED (`PROVED`)**.
- **Seam 2 General Lift ($V = \prod L_i^{e_i}$, high $a_0 = k e_1 \ge 8$) $\to$ Unified into Seam 1 Residual Micro-Crack A' (`OPEN`)**:
  - Both Theorem 2.3(1) (Homogeneous Residual Jacobian Nonvanishing) and Theorem 2.3(2) ($\sigma$-Edge Remainder-Degree Factorization) lift unconditionally to ALL $V = \prod L_i^{e_i}$.
  - The **only** remaining lift obstruction for general $V = \prod L_i^{e_i}$ occurs when $g_P$ splits strictly above $\sigma$ along a strictly negative slope $\delta_2 \in (\max(\sigma, \delta_{\mathrm{poly}}^{(0)}), 0)$ into a sub-cluster $a_1 \ge 2$ that lands inside **Seam 1's Residual Micro-Crack A'** ($W_{\mathrm{num}} = Q_1(a_1 - E_1) \ge a_1$ AND $a_1(r+e)-1$ divides $r W_{\mathrm{num}}$ or $e W_{\mathrm{num}}$).
- **Exact Missing Mechanism for Residual Seam 1 Micro-Crack A' (`OPEN`)**:
  - Our pure-$\mathbb{Q}$ witness $(P_9, Q_9)$ proves that NO purely local single-branch $\delta_{\mathrm{crit}}^{(1)}$-edge polynomiality argument can kill $\delta_1 > \delta_{\mathrm{poly}}^{(0)}$ with $W_{\mathrm{num}} > 0$.
  - Closing Residual Micro-Crack A' requires a **global multi-branch coupling theorem** linking the negative-slope branch $u_1 = u_0 - c_1 y^{\delta_1}$ (where $[P_9, Q_9] = (u_0^d y)^k$ evaluates to $1$) with the $u_0 = 0$ branch (where $(u_0^d y)^k$ vanishes), proving that no lower-weight polynomial perturbation in $\mathbb{C}[u_0, y^{1/q}]$ can simultaneously restore $[P_0, Q_0]|_{u_0=0} = 1$ without pushing a term strictly above the $\delta_{\mathrm{crit}}^{(1)}$-edge at $u_1 = 0$.
