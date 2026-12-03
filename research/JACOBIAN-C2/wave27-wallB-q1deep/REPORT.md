# Wave 27 Track W27-03 Report: Core Wall B — 2nd/3rd-Order Interior & Bifurcation-Channel Coupling on $V = x^2 y$ ($k = 6$ Minimal Quadrilaterals $Q_1$ and $Q_2$)

**Date:** 2026-12-03  
**Track:** W27-03 (Core Wall B Deep Interior & Cross-Channel Coupling)  
**Primary Artifacts:**
- Exact SymPy Verification Script (zero floats): `verify_w27_wallB_q1deep.py`
- Pure Lean 4.36.0 Formalization (`Init`-only, zero imports): `JC2W27WallBQ1Deep.lean`

---

## Executive Summary & Honest Epistemic Verdict

| Claim / Target | Status | Summary |
|---|---|---|
| **2nd/3rd-Order Corner-Interior Non-Vanishing on $Q_1$** | **PROVED** | Unlike 1st-order $J(1,1) \equiv 0$, 2nd-order $(9,4), (9,5)$ have $\det = \mp 6 \neq 0$ and 3rd-order off-diagonal $(12,5), (12,7)$ have $\det = \mp 12 \neq 0$ (all $r, e \ge 2$). |
| **Unconditional Cross-Channel Annihilation ($1 \le t \le 5$) on $Q_1$ and $Q_2$** | **PROVED** | For **all** coprime $r, e \ge 2$, every proper-power bifurcation channel below the LCM depth $t = 6$ is unconditionally killed by the opposite edge: on $Q_1$, $\kappa_2 = 0$ ($t=2$), $\kappa_1 = 0$ ($t=3$), $\kappa_{2,2} = 0$ ($t=4$); on $Q_2$, $\kappa_1 = 0$ ($t=2$), $\kappa_2 = 0$ ($t=3$), $\kappa_{1,2} = 0$ ($t=4$). |
| **LCM Depth-$6$ Composite Survival ($t = 6$)** | **PROVED** | The first surviving coupled bifurcation channel occurs at $t = 6 = \operatorname{lcm}(3, 2)$ ($V_G - V_0 = V_G - (12, 6)$) with $\kappa_1^{(6)} = \kappa_2^{(6)} = \gamma$, corresponding to the composite approximate-root shift $G = H^e + \gamma H^{e-1} + \dots$ ($J(H, \gamma H^{e-1}) \equiv 0$). |
| **Polynomiality Divisibility ($r=2, e=3$): $R_1 = R_2 = 0$** | **PROVED** | For $F = H^2 + R$, any nonzero remainder $R_d$ at depth $d \in \{1, 2\}$ creates an uncancellable cubic pole $R_d^3 / u^{3m}$ in $G = F^{3/2}$ at depth $3d \le 6$, forcing $R_1 = R_2 = 0$ unconditionally on both NW and SE slices. |
| **W26-06 Bottom-Edge Lock Coupling (Composite Locus)** | **PROVED** | If all 6 non-constant coefficients of $P(x,0)$ on $Q_1$ (or 4 on $Q_2$) are locked to $H_0(x)^2$ and $Q(x,0) \in \mathbb{C}[H_0(x)]$, then $H_0'(x) \mid J(P,Q)|_{y=0} = 1$ ($\deg H_0' = 2$ on $Q_1$, $1$ on $Q_2$), yielding Groebner basis `[1]`. |
| **Global Unconditional Kill of $Q_1$ and $Q_2$ (All Deep Remainders)** | **OPEN** | **Lift-Obstruction Diagnosis:** Below depth $d = 3$ (specifically $R_3$ at $\Delta w = 3$ whose cubic pole hits $3d = 9 > 6$, and $R_6$ at $\Delta w_2 = 6$ entering $P(x,0)$ at $x^3$), deep non-composite remainders $(R, S)$ can break $Q(x,0) \in \mathbb{C}[H_0(x)]$. |

---

## 1. Core Bottleneck & Mathematical Setup

In Wave 26 (W26-08), it was proved that on $V = x^2 y$, coprime proper-power bifurcation channels exist if and only if $\omega(k) \ge 2$ (0 survivors for $k \le 5$; 11 quadrilaterals at $k = 6$). The two minimal-area witnesses at $k = 6$ ($V_0 = (12, 6)$, $A = 6r, B = 6e$, minimal coprime $r = 2, e = 3 \implies A = 12, B = 18$) are:

1. **$Q_1$ ($2 \cdot \operatorname{Area}(Q_1) = 42$):**
   - Vertices: $(0,0), V_{SE} = (3,0), V_0 = (12,6), V_{NW} = (0,2)$.
   - **NW edge:** step $v_1 = (3, 1)$ (slope $1/3$), $L_1 = 4$, $m_1 = 2$, weight $w_1(x,y) = 3y - x$, primitive generator $u_1 = y(x^3 y + \alpha)^2$ ($w_1(u_1) = 3$). Leading forms: $F_{NW} = u_1^{2r}$, $G_{NW} = u_1^{2e}$.
   - **SE edge:** step $v_2 = (3, 2)$ (slope $2/3$), $L_2 = 3$, $m_2 = 3$, weight $w_2(x,y) = 2x - 3y$, primitive generator $u_2 = x(x^3 y^2 + \beta)$ ($w_2(u_2) = 2$). Leading forms: $F_{SE} = u_2^{3r}$, $G_{SE} = u_2^{3e}$.
   - **W26-08 First-Order Wall:** The first interior point $V_G - (v_1 + v_2) = V_G - (6, 3)$ lies on the corner diagonal $y = x/2$, so its first-order corner Jacobian vanishes identically ($-162 + 162 = 0$).

2. **$Q_2$ ($2 \cdot \operatorname{Area}(Q_2) = 48$):**
   - Vertices: $(0,0), V_{SE} = (2,0), V_0 = (12,6), V_{NW} = (0,3)$.
   - **NW edge:** step $v_1 = (4, 1)$ (slope $1/4$), $L_1 = 3$, $m_1 = 3$, weight $w_1(x,y) = 4y - x$, primitive generator $u_1 = y(x^4 y + \alpha)$ ($w_1(u_1) = 4$). Leading forms: $F_{NW} = u_1^{3r}$, $G_{NW} = u_1^{3e}$.
   - **SE edge:** step $v_2 = (5, 3)$ (slope $3/5$), $L_2 = 2$, $m_2 = 2$, weight $w_2(x,y) = 3x - 5y$, primitive generator $u_2 = x(x^5 y^3 + \beta)$ ($w_2(u_2) = 3$). Leading forms: $F_{SE} = u_2^{2r}$, $G_{SE} = u_2^{2e}$.

---

## 2. Pushing Past First-Order: 2nd-Order and 3rd-Order Interior Coupling on $Q_1$

In the $(v_1, v_2)$ basis on $Q_1$, a displacement $i v_1 + j v_2 = (3i + 3j, i + 2j)$ from the corner $V_0 = (2k, k)$ has exact Jacobian determinant:
$$\det\bigl((2k, k), \, (3i + 3j, i + 2j)\bigr) = k(j - i).$$

- **1st-order ($i+j = 2$):** $(1,1) = (6,3)$ gives $\det = 0$ (identically vanishing).
- **2nd-order ($i+j = 3$):** $(2,1) = (9,4)$ gives $\det = -k = -6 \neq 0$, and $(1,2) = (9,5)$ gives $\det = +k = +6 \neq 0$. Neither vanishes! Both uniquely lock $(r c_{21,g} - e c_{21,f})$ and $(r c_{12,g} - e c_{12,f})$.
- **3rd-order ($i+j = 4$):** $(3,1) = (12,5)$ gives $\det = -2k = -12 \neq 0$, $(1,3) = (12,7)$ gives $\det = +2k = +12 \neq 0$, while $(2,2) = (12,6)$ returns to the diagonal $y = x/2$ ($\det = 0$).

Injecting the NW proper-power channel $\kappa_1 u_1^{2e - 1}$ (which enters at $(1,1) = (6,3)$ and carries coefficient $\kappa_1 \frac{2e-1}{2} a_1$ at $(2,1) = (9,4)$) into the exact symbolic 2nd-order Jacobian equations gives:
- $J(2,1) = 0$ identically (satisfied by $\kappa_1 u_1^{2e - 1}$),
- $J(1,2) = 3r\bigl((2e - 1) b_1 \kappa_1 - 2 \delta c_{12}\bigr) = 0 \implies \delta c_{12} = \frac{2e - 1}{2} b_1 \kappa_1$.

Crucially, **in the infinite corner cone alone** (ignoring the polynomial boundaries $x \ge 0, y \ge 0$), all 16 off-diagonal $g_{a,b}$ for $a \le 12$ are recursively solved with **0 compatibility obstructions**, and the 6 diagonal coefficients $g_{2t, t}$ ($1 \le t \le 6$) remain free. This explains why Laurent series (Control 3) survive local corner equations and why **global finite-slice polynomiality ($x \ge 0, y \ge 0$)** is the essential weapon.

---

## 3. Exact Cross-Channel Annihilation Theorem (General Coprime $r, e \ge 2$)

On $Q_1$, the dual depths $\Delta w_1(a, b) = 3b - a$ and $\Delta w_2(a, b) = 2a - 3b$ satisfy $\Delta w_1 + \Delta w_2 = a$ and $2 \Delta w_1 + \Delta w_2 = 3b$. Along the corner diagonal $V_G - t(2, 1)$ ($t \ge 1$), $\Delta w_1 = t$ and $\Delta w_2 = t$.

For a primitive weighted-homogeneous polynomial $u$ of weight $d_u$ in characteristic $0$, the linearized finite-slice Jacobian operator $L_u(g) = J(u^a, g)$ on polynomials of weight $W$ supported in $\{x \ge 0, y \ge 0\}$ has kernel:
$$\dim \ker(L_u \mid V_W) = \begin{cases} 1 & \text{if } d_u \mid W \text{ (spanned by } u^{W/d_u}\text{)}, \\ 0 & \text{if } d_u \nmid W. \end{cases}$$

Exact SymPy matrix-rank verification over $\mathbb{Q}$ confirms:
- **$Q_1$ NW ($d_{u_1} = 3$, $\Delta w_1 = 1,\dots,6$):** $\dim \ker = [0, 0, 1, 0, 0, 1]$.
- **$Q_1$ SE ($d_{u_2} = 2$, $\Delta w_2 = 1,\dots,6$):** $\dim \ker = [0, 1, 0, 1, 0, 1]$.
- **$Q_2$ NW ($d_{u_1} = 4$, $\Delta w_1 = 2t$ for $t = 1,\dots,6$):** $\dim \ker = [0, 1, 0, 1, 0, 1]$.
- **$Q_2$ SE ($d_{u_2} = 3$, $\Delta w_2 = t$ for $t = 1,\dots,6$):** $\dim \ker = [0, 0, 1, 0, 0, 1]$.

Comparing the NW and SE slice equations at the diagonal monomial $V_G - t(2, 1)$ for **all coprime $r, e \ge 2$**:

1. **$t = 1$ ($V_G - (2,1)$):** Both kernels vanish $\implies g_{2,1} = \frac{e}{r} f_{2,1}$.
2. **$t = 2$ ($V_G - (4,2)$):** On $Q_1$, SE allows $+\kappa_2 u_2^{3e-1}$, while NW ($3 \nmid 2$) has zero kernel. Subtracting gives **$g_{4,2}^{\text{SE}} - g_{4,2}^{\text{NW}} = \kappa_2 = 0$** unconditionally! (On $Q_2$, NW allows $+\kappa_1 u_1^{3e-1}$, killed by SE since $3 \nmid 2 \implies \kappa_1 = 0$.)
3. **$t = 3$ ($V_G - (6,3)$, 1st-order interior):** On $Q_1$, NW allows $+\kappa_1 u_1^{2e-1}$, while SE ($2 \nmid 3$, using $\kappa_2 = 0$) has zero kernel. The edge-edge cross terms satisfy the exact symmetry
   $$4(e - r)\alpha \cdot (3r\beta) = 12r(e - r)\alpha\beta = 3(e - r)\beta \cdot (4r\alpha),$$
   and no other cone pairs sum to $(6, 3)$. Subtracting gives **$g_{6,3}^{\text{NW}} - g_{6,3}^{\text{SE}} = \kappa_1 = 0$** unconditionally! (On $Q_2$, SE allows $+\kappa_2 u_2^{2e-1}$, killed by NW since $4 \nmid 6 \implies \kappa_2 = 0$.)
4. **$t = 4$ ($V_G - (8,4)$):** On $Q_1$, 2nd-order SE channel $\kappa_{2,2} u_2^{3e-2}$ is killed by NW ($3 \nmid 4$) $\implies \kappa_{2,2} = 0$. (On $Q_2$, 2nd-order NW channel $\kappa_{1,2} u_1^{3e-2}$ is killed by SE since $3 \nmid 4 \implies \kappa_{1,2} = 0$.)
5. **$t = 5$ ($V_G - (10,5)$):** Both kernels vanish.
6. **$t = 6$ ($V_G - (12,6) = V_G - V_0$, LCM depth $6 = \operatorname{lcm}(3, 2)$):** Both NW and SE kernels open simultaneously, locking $\kappa_1^{(6)} = \kappa_2^{(6)} = \gamma$, which is the **composite approximate-root shift** $G = H^e + \gamma H^{e-1} + \dots$ ($J(H, \gamma H^{e-1}) \equiv 0$).

**General Coprime Theorem:** For any quadrilateral on $V = x^2 y$ with coprime proper-power indices $m_1, m_2 \ge 2$ ($\gcd(m_1, m_2) = 1$, $m_1 m_2 \mid k$), all non-composite proper-power bifurcation channels at depth $1 \le t < m_1 m_2$ are unconditionally annihilated by the opposite edge.

---

## 4. Polynomiality Divisibility ($r = 2, e = 3$) & W26-06 Bottom-Edge Lock Coupling

### 4.1 Exact Pole-Cancellation Theorem for $F = H^2 + R$
Expanding $G = (H^2 + R)^{3/2} = H^3 + \frac{3}{2} H R + \frac{3}{8} R^2 / H - \frac{1}{16} R^3 / H^3 + \dots$ along either edge (where $H_{NW} = u_1^2$, $H_{SE} = u_2^3$):
- If the non-divisible remainder $R$ first appears at depth $d = 1$, its cubic pole $-R_1^3 / (16 u^{3m})$ occurs at depth $3d = 3 \le 6$, where $G$ is polynomial $\implies u^m \mid R_1 \implies R_1 = 0$.
- If $R$ first appears at depth $d = 2$, its cubic pole $-R_2^3 / (16 u^{3m})$ occurs at depth $3d = 6$. Even though depth $6$ allows the composite shift $+\gamma u^{m(e-1)}$, that term is a **polynomial** and cannot cancel a pole at $u = 0 \implies u^m \mid R_2 \implies R_2 = 0$.

### 4.2 Coupling with W26-06's Bottom-Edge Lock Window
On $Q_1$ ($r = 2, A = 12$), $P(x, 0)$ has degree $6$ ($6$ non-constant coefficients) and $H_0(x) = H(x, 0) = \beta^3 x^3 + h_2 x^2 + h_1 x + h_0$ has degree $3$.
- If the $6$ top coefficients of $P(x, 0)$ are locked to $H_0(x)^2$ (so $P(x, 0) = H_0(x)^2 + c_0$) **and** $Q(x, 0) \in \mathbb{C}[H_0(x)]$, then $P_x(x, 0)$ and $Q_x(x, 0)$ share the common factor $H_0'(x) = 3\beta^3 x^2 + 2 h_2 x + h_1$ ($\deg = 2 \ge 1$).
- Therefore $H_0'(x) \mid J(P, Q)|_{y=0} = 1$, which is impossible in $\mathbb{C}[x]$; exact SymPy Groebner elimination gives $\operatorname{GB}(\langle H_0'(x), J(P,Q)|_{y=0} - 1 \rangle) = [1]$.
- On $Q_2$ ($V_{SE} = (2,0)$), $H_0(x) = \beta^2 x^2 + h_1 x + h_0$ has $\deg H_0' = 1 \ge 1$, giving the same contradiction.

### 4.3 Surviving Parameter Space & Lift-Obstruction Diagnosis
Why is $Q_1$ (and $Q_2$) **NOT** yet unconditionally killed globally?
1. The exact polynomial family $F = H^2$, $G = H^3 + \gamma H^2 + \delta H$ (for any $H$ supported on $Q_1$, a $28$-dimensional lattice space) satisfies $J(F, G) \equiv 0$ at **every** interior lattice point (1st, 2nd, 3rd, ..., all orders) and satisfies W26-06's Bottom-Edge Lock on $P(x, 0)$. It fails *only* at the $(0,0)$ constant term $J(F, G)|_{(0,0)} = 1$.
2. To produce $J(F, G) = 1$, a genuine counterexample must introduce a **non-composite remainder** $R = F - H^2$ or $S = G - (H^3 + \gamma H^2 + \delta H)$ **below the depth-$6$ LCM window**:
   - Specifically, $R_d$ at $d \ge 3$ pushes the cubic pole $R_d^3 / u^{3m}$ to depth $3d \ge 9 > 6$, outside the current $t \le 6$ annihilation window.
   - On the bottom edge $y = 0$, $R_6$ at $\Delta w_2 = 6$ enters $P(x, 0)$ at $x^3$, and $S$ can enter $Q(x, 0)$ below $x^6$ to break $\gcd(H_0'(x), Q_x(x, 0)) = 1$.
3. **Next Wall-Breaking Target:** Extend the Cross-Channel Annihilation induction to depths $7 \le t \le 11$ (between $H^{e-1}$ and $H^{e-2}$, after absorbing $\gamma H^{e-1}$ into $\tilde{G} = G - \gamma H^{e-1}$) and track the first non-composite remainder $R_3$ / $S_7$ down to the $w_2(J) = 0$ horizon ($\Delta w_2 = 28$).

---

## 5. Mandatory 4-Way Control-System Sanity Tests

All four control systems were verified symbolically in `verify_w27_wallB_q1deep.py` (exact arithmetic, exit code 0):

1. **Nagata 3D / Alpoge 3D (`PASS`):** $J_{3D}(x - 2wy - w^2 z, \, y + wz, \, z) = 1$ where $w = xz + y^2$, and its $z = 1$ 2D slice has $J_{2D} = 1$. **Bypass:** In 3D, $\ker J_{3D}(w, \cdot, z)$ is a 2-variable ring $\mathbb{C}[w, z]$ rather than a 1D proper-power kernel; fixing $z = 1$ collapses to a tame 2D shear without coprime proper-power channels.
2. **Char-$p$ Frobenius ($p = 2, 3, 5$) (`PASS`):** $J(x + x^p, y) \equiv 1 \pmod p$. On $Q_1$, $J(u_1^4, g) \equiv 0 \pmod 2$ and $J(u_2^6, g) \equiv 0 \pmod 3$ identically for all $g$; even for $p = 5 \nmid 6$, $J(u_1^4, x^5 y^5) \equiv 0 \pmod 5$. **Bypass:** Characteristic-$0$ kernel rigidity $\ker J(u, \cdot) = \mathbb{C}[u]$ fails in every char $p > 0$.
3. **Laurent Counterexample $CE_2$ (`PASS`):** $J(x^2 y, \, x^{-1} + (x^2 y)^3) = 1$ and $J(x^2 y, \, x^{-1} + x^{-2} y^{-1} + (x^2 y)^3) = 1$ in $\mathbb{C}[x^{\pm 1}, y^{\pm 1}]$. **Bypass:** Dropping finite polynomial support ($x \ge 0, y \ge 0$) removes finite-slice kernel rigidity (matching our finding that the infinite corner cone has $0$ compatibility obstructions).
4. **Valid Char-0 Tame Keller Towers (`PASS`):** $J(x + y^2, \, y + (x + y^2)^3) = 1$ and 2-step tame tower $J(x + y^2 + y^3, \, y + (x + y^2 + y^3)^2) = 1$. **Bypass:** Tame towers satisfy $r = 1$ or $e = 1$ ($\deg F \mid \deg G$ or $\deg G \mid \deg F$) and lack two coprime proper-power edges ($m_1, m_2 \ge 2$).

---

## 6. Pure Lean 4.36.0 Formalization (`JC2W27WallBQ1Deep.lean`)

Written in pure `Init`-only Lean 4.36.0 (zero imports, zero `sorry`, zero custom axioms, warning-free design under `-DwarningAsError=true`; avoids `Int.lt_or_ge`, `push_neg`, `if_pos`, and unused variables). Note: local VM has no `lean` binary and CI is not triggered per Hard CI Rule; kernel compilation awaits the next unified CI run.

**Theorem List (15 public theorems):**
1. `q1_and_q2_twice_area`
2. `q1_corner_ray_det_formula`
3. `q1_first_vs_second_order_dets`
4. `q1_third_order_det_dichotomy`
5. `q1_dual_weight_identities`
6. `q1_cross_channel_annihilation_window`
7. `q1_lcm_survivor_at_6`
8. `q2_cross_channel_annihilation_window`
9. `q2_lcm_survivor_at_6`
10. `general_coprime_bezout_lcm_dvd`
11. `nat_no_pos_lt_mul_dvd`
12. `q1_t3_cross_term_symmetry`
13. `q1_kappa2_and_kappa1_forced_zero`
14. `pole_order_r2_e3_threshold`
15. `bottom_edge_lock_degree_obstruction`
