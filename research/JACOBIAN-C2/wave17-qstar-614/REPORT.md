# Wave 17 (`JC2` `Q*` Push): Breaking the Monic $(6, 14)$ Split-Root Mixed-Pole Wall & Universal Closure of General Monic $(6, 2e)$ ($3 \nmid e$)

**Date**: November 29, 2026  
**Builds directly on**: W16-01 (`research/JACOBIAN-C2/wave16-qstar/`, commit `2a5556aeb69a4573e8dc4c4755c9882db078b5cc`) — zero re-proving of $(6, 4), (6, 8), (6, 9), (6, 10)$, or W16-01 Theorem 1.

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism |
| :--- | :---: | :--- |
| **General Monic $(6, 14)$** | **`PROVED`** | Split-root asymmetry at Level 2 ($(A_0^*)^3 \bmod g_P^*$), critical-boundary elimination ($33 u_\pm^2 = 0$), universal even-power weight dominance, and Level-3 odd-power lockout. |
| **General Monic $(6, 2e)$ for ALL $e \ge 2$ with $3 \nmid e$** | **`PROVED`** | Parity/mod-3 pure-power level selection ($L_1, L_0 \in \{1, 2\}$), universal even-power weight dominance, Level-3 odd-power lockout, and the **Universal Critical-Boundary ODE Vanishing Cascade** on $(1 + z^2 + u z^3)^{e/3}$. |
| **Non-monic $(6, 2e)$, higher approximate-root degree $r \ge 4$ (e.g., monic $(8, 10)$, $(8, 14)$)** | **`OPEN`** | See Section 5 (Lift-Obstruction Diagnosis). |

---

## 2. Normal Form & Three-Level $g_P$-adic Architecture

For any monic Jacobian pair $(P, Q) \in \mathbb{C}[x, y]^2$ with $\deg_x(P, Q) = (6, 2e)$ ($e \ge 2$, $3 \nmid e$) and $[P, Q] = 1$:

1. **Approximate-root decomposition**: Killing $[x^5]P$ via $x \mapsto x - b(y)/6$ yields $g_P = x^2 + a(y)$ and $P = g_P^3 + A_1(x, y) g_P + A_0(x, y)$ with $\deg_x A_1, \deg_x A_0 \le 1$.
2. **Newton-polygon top edge (`PROVED`)**: Since $P \notin \mathbb{C}[x]$, $\delta = \max_{(i,j)\in\operatorname{supp}(P), i<6} \frac{j}{6-i} \ge 1/6$. At weight $(\delta, 1)$, $\operatorname{wt}(P) = 6\delta$, $\operatorname{wt}(Q) = 2e\delta$, and $(6 + 2e - 1)\delta - 1 \ge 9(1/6) - 1 = 1/2 > 0$, forcing $[P_{\mathrm{top}}, Q_{\mathrm{top}}] = 0$. Because $\gcd(6, 2e) = 2$ and $[x^5]P = 0$, $P_{\mathrm{top}} = H^3$ and $Q_{\mathrm{top}} = H^e$ for a monic quadratic $H = x^2 - \alpha^2 y^d$ with $\alpha \ne 0$ and $d = 2\delta = \deg_y(a) \in \mathbb{Z}_{\ge 1}$.
3. **Integer weight grading**: Assigning $W(x) = d$, $W(y) = 2$ gives $W(g_P) = 2d$, $g_P^* = (x - \alpha y^{d/2})(x + \alpha y^{d/2})$, $w_1 = W(A_1) < 4d$, $w_0 = W(A_0) < 6d$. Not both $w_1 \le 0$ and $w_0 \le 0$ (else $P \in \mathbb{C}[g_P]$, contradicting $[P, Q] = 1$). Define $t_1 = w_1 / 2$, $t_0 = w_0 / 3$, and $T = \max(t_1, t_0) \in (0, 2d)$ with $T_6 = 6T = \max(3w_1, 2w_0) \in [2, 12d)$.
4. **Three-level residue system (W16-01 Theorem 1)**: Expanding $Q = S(x) + \sum_{k} c_{6k} P^k + (\frac{y}{6} + K_0) P^{-5/6} + K_{-6} P^{-6/6} + \sum_{j \ge 7} c_{-j}(y) P^{-j/6}$ with $S(x) = P^{e/3} + \sum_{j \in \{-4, \dots, 2e-1\}, 6 \nmid j} c_j P^{j/6}$ ($c_j \in \mathbb{C}$ constant), the $g_P$-adic tail $r_L(S) = [g_P^{-L}] S$ satisfies:
   - **Level 1**: $r_1(S) = \Phi_1 x + \Phi_2 = 0$,
   - **Level 2**: $r_2(S) = gL_1 x + gL_2 = (\Phi_3 + a\Phi_1)x + (\Phi_4 + a\Phi_2) = 0$,
   - **Level 3**: $r_3(S) = M_1 x + M_2 = (\Phi_5 + 2a\Phi_3 + a^2\Phi_1)x + (\Phi_6 + 2a\Phi_4 + a^2\Phi_2) = (-\frac{y}{6} - K_0)x - K_{-6}$ (weight $\le d + 2$).

---

## 3. Core Theorems Proved

### Theorem A — Breaking the Monic $(6, 14)$ Split-Root Mixed-Pole Wall (`PROVED`)
In the split-root basis $v_\pm = A_1^*(\pm \alpha)$, $u_\pm = A_0^*(\pm \alpha)$:
- **Regime $3 w_1 < 2 w_0$ (which includes the entire split-root mixed-pole wall $1 < \mu_0/\mu_1 < 3/2$)**: Even though Level 1's leading term $\frac{14}{27}(u_+^2 v_+, u_-^2 v_-)$ self-cancels when $v_+ = 0, u_- = 0$ (i.e., $A_1^* = c_1(x-\alpha)$, $A_0^* = c_0(x+\alpha)$), **Level 2** has the unique strictly dominant term $(0, 3)$ of weight $3 w_0$:
  $$r_2^*(+\alpha) = \frac{14}{81} u_+^3, \qquad r_2^*(-\alpha) = \frac{14}{81} u_-^3.$$
  Since $A_0^* \not\equiv 0$ requires $(u_+, u_-) \ne (0, 0)$, Level 2 cannot vanish (`split_root_level2_nonvanishing`).
- **Regime $3 w_1 > 2 w_0$**: Level 1 has the unique strictly dominant term $(4, 0)$ of weight $4 w_1$: $-\frac{7}{243}(v_+^4, v_-^4)$, forcing $A_1^* \equiv 0$, contradiction.
- **Critical Boundary $3 w_1 = 2 w_0 > 0$**: Level 1 (weight $4 w_1$) and Level 2 (weight $3 w_0$) give, at each root $x = \pm \alpha$:
  $$F_1^{(7)}(v_\pm, u_\pm) = \frac{7}{243} v_\pm (18 u_\pm^2 - v_\pm^3) = 0, \qquad F_2^{(7)}(v_\pm, u_\pm) = \frac{14}{243} u_\pm (3 u_\pm^2 - 2 v_\pm^3) = 0.$$
  Eliminating $v_\pm^3$ gives $2(18 u_\pm^2 - v_\pm^3) - (3 u_\pm^2 - 2 v_\pm^3) = 33 u_\pm^2 = 0$, forcing $v_\pm = u_\pm = 0$ (`monic614_critical_boundary_elim`).

### Theorem B — Universal Even-Power Weight Dominance (`PROVED`)
For **every** $e \ge 2$ and every term $(i, j, k)$ of any even power $c_{2m} P^{m/3}$ ($m \le e$, $3 \nmid m$) contributing to Level $L \in \{1, 2, 3\}$ (so $2i + 3j = m + L + k$, $k \ge 0$), its integer weight satisfies:
$$W_L^{(2m)}(i, j, k) = i w_1 + j w_0 - 2 k d = 2i t_1 + 3j t_0 - 2 k d \le (m + L) T - k(2d - T) \le (e + L) T$$
with equality **if and only if** $m = e$, $k = 0$, and ($j = 0$ if $t_1 > t_0$; $i = 0$ if $t_0 > t_1$; arbitrary $2i + 3j = e + L$ if $t_1 = t_0 = T$). Consequently, **no lower even power $c_{2m} P^{m/3}$ ($m < e$) can ever tie or cancel the leading $P^{e/3}$ pole** (`even_weight_dominance_A1`, `even_weight_dominance_A0`).

### Theorem C — Universal Odd-Power Lockout via Pascal Positivity & Level 3 (`PROVED`)
For every odd $j = 2k - 1 \in \{-3, -1, 1, \dots, 2e - 1\}$ and every Level $L \in \{1, 2, 3\}$, the pure-$a$ leading term of $P^{j/6}$ is
$$r_L^{\text{pure-}a}(g^{k - 1/2}) = \binom{k + L - \frac{3}{2}}{k + L - 1} a^{k + L - 1} x = \frac{1}{4^n}\binom{2n}{n} a^n x \quad (n = k + L - 1 \ge 0),$$
which is strictly nonzero of weight $(j + 2L)d$, growing at slope $+2d$ per level versus slope $T < 2d$ for even powers. Hence:
- If the largest active odd power $j^*$ tied or beat $(e + 1)T$ at Level 1, its Level-2 weight $(j^* + 4)d \ge (e + 1)T + 2d > (e + 2)T$ would be uncancelled at Level 2 ($r_2 = 0$).
- If $j^* \ge -3$ tied or beat $(e + 2)T$ at Level 2, its Level-3 weight $(j^* + 6)d$ strictly beats **both** $(e + 3)T$ and the Level-3 Jacobian residue weight $d + 2$ (`odd_power_lockout`).
Thus odd powers cannot touch the decisive leading weight at Level 1 or Level 2.

### Theorem D — Universal Closure of General Monic $(6, 2e)$ for ALL $e \ge 2, 3 \nmid e$ (`PROVED`)
- **Off-critical ($t_1 > t_0$ or $t_0 > t_1$)**: Since $3 \nmid e$, there exist $L_1 \in \{1, 2\}$ with $2 \mid (e + L_1)$ and $L_0 \in \{1, 2\}$ with $3 \mid (e + L_0)$ (`pure_power_level_existence`). The pure-$A_1$ term $\binom{e/3}{(e+L_1)/2} v_\pm^{(e+L_1)/2}$ (at $L_1$ when $t_1 > t_0$) or pure-$A_0$ term $\binom{e/3}{(e+L_0)/3} u_\pm^{(e+L_0)/3}$ (at $L_0$ when $t_0 > t_1$) is uniquely dominant and nonzero in $\mathbb{Q}$, forcing $A_1^* \equiv 0$ or $A_0^* \equiv 0$, contradiction.
- **Critical boundary ($t_1 = t_0 = T > 0$)**: Evaluating Level 1 and Level 2 at $x = \pm \alpha$ and scaling $v_\pm = \lambda^2, u_\pm = \lambda^3 u$ gives $c_{e+1}(u) = c_{e+2}(u) = 0$ where $H_e(z) = (1 + z^2 + u z^3)^{e/3} = \sum_{n \ge 0} c_n(u) z^n$. Differentiating yields the exact ODE recurrence
  $$(n + 1) c_{n+1} = \left(\frac{2e}{3} - n + 1\right) c_{n-1} + (e + 2 - n) u c_{n-2} \qquad (n \ge 2).$$
  At $n = e + 2$, the coefficient $(e + 2 - n)$ vanishes identically, decoupling $c_e$ and giving $c_{e+3} = -\frac{1}{3} c_{e+1} = 0$. By induction (`universal_ode_vanishing_cascade`), $c_n(u) = 0$ for **all** $n \ge e + 1$, so $H_e(z) \in \mathbb{C}[z]$ and $H_e(z)^3 = (1 + z^2 + u z^3)^e$. Since $3 \nmid e$ and $\mathbb{C}[z]$ is a UFD, $1 + z^2 + u z^3 = (1 + \lambda z)^3$, contradicting the vanishing $z^1$ coefficient (`cubic_perfect_power_obstruction`).

---

## 4. Mandatory Control-System Sanity Tests (`verify_w17_qstar_614.py`, ZERO floats)

1. **Char-2 Frobenius of monic $(6, 14)$**:
   - $P_1 = x^6 + y$, $Q_1 = x^{14} + x \implies \det J = -14 x^{13} - 1 \equiv 1 \pmod 2$.
   - $P_2 = (x^2 + y^2)^3 + y$, $Q_2 = (x^2 + y^2)^7 + x \implies \det J \equiv 1 \pmod 2$ (with $d = 2, w_0 = 2$).
   - **Zero false contradictions**: In char 2, $6 = 0$ breaks Tschirnhausen normalization and $K_{-5}'(y) = 1/6$; $g_P^* = x^2 + y^2 = (x + y)^2$ has a double root ($\alpha = -\alpha$); odd-power denominators $2^n$ and the ODE factor $(n+1)$ fail mod 2.
2. **Alpöge 3D control**:
   - $(P, Q, R) = (x^6 + y, x^{14} + z, x)$ has $\det J = 1$ identically in $\mathbb{C}[x, y, z]$ with $\deg_x(P, Q) = (6, 14)$.
   - **Zero false contradictions**: 3D unimodularity bypasses the 2D Poisson bracket $[P, Q] = 1$ and the 2D residue identity $M_1 = -y/6 - K_0$.
3. **Valid char-0 tame Keller towers $(6, 12)$ and $(6, 18)$**:
   - $P = (x^2 + y)^3 + x$, $Q_{6,12} = P^2 + (x^2 + y)$ ($\det J = 1$), $Q_{6,18} = P^3 + (x^2 + y)$ ($\det J = 1$).
   - **Zero false contradictions**: Here $e \in \{6, 9\}$ satisfies $3 \mid e$, so $P^{e/3}$ is polynomial with identically zero $F_1^{(e)} \equiv F_2^{(e)} \equiv 0$, and $H_e(z) = (1 + z^2 + u z^3)^{e/3}$ genuinely truncates at degree $e$.

---

## 5. Lift-Obstruction Diagnosis (What Remains `OPEN`)

1. **Higher approximate-root exponent $r \ge 4$ (e.g., monic $(8, 10), (8, 14), (10, 14)$)**:
   When $P = g_P^r + A_{r-2} g_P^{r-2} + \dots + A_0$ with $r \ge 4$, there are $r - 1 \ge 3$ perturbation polynomials. At the critical boundary, $H_e(z) = (1 + z^2 + u_1 z^3 + \dots + u_{r-2} z^r)^{e/r}$ satisfies an ODE linking $c_{n+1}$ to $r - 1$ preceding terms $(c_{n-1}, \dots, c_{n-r+1})$. For $r = 3$, Level 1 + Level 2 ($c_{e+1} = c_{e+2} = 0$) is **exact** because $r - 1 = 2$ matches the number of homogeneous zero levels ($r_1 = r_2 = 0$) below the Level-3 Jacobian residue $M_1 = -y/6 - K_0$. For $r = 4$, the ODE cascade requires **three** consecutive vanishing levels ($c_{e+1} = c_{e+2} = c_{e+3} = 0$), which reaches Level 3 and collides with the inhomogeneous residue if $r_3$ is non-zero (for $n = 8, q = 2$, $n - 1 = 7$ sits at Level 4, so $r_1 = r_2 = r_3 = 0$ STILL holds for $(8, 2e)$ — **promising Wave 18 target!** — whereas for $r = 5, q = 2$ or $n = 10$, $n - 1 = 9$ sits at Level 5, so $r_1 = \dots = r_4 = 0$ also holds!).
2. **Non-monic $(6, 2e)$**:
   When $[x^6]P$ or $[x^{2e}]Q$ has positive $y$-degree, the Newton polygon can have multiple top edges or a leading edge whose homogeneous part is not a pure cube in $\mathbb{C}[x, y]$, breaking the polynomial $g_P$-adic expansion over $\mathbb{C}[y][x]$.
3. **Monic $(6, 3m)$ ($2 \nmid m$, $\gcd(6, 3m) = 3$)**:
   Uses the 2nd approximate root $h_P = x^3 + \dots$ ($P = h_P^2 + B_0$, single perturbation $B_0$ with $\deg_x B_0 \le 2$); requires adapting the odd-power lockout to $h_P$'s 3 roots rather than $g_P$'s 2 roots.
