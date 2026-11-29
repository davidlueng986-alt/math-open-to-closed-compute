# Wave 17 (`JC2` `P*` + `A1-S` Push): Attacking $\deg_y(Q) = 6$ Walls

**Date:** November 29, 2026  
**Frontier Inherited:** W16-05 (`research/JACOBIAN-C2/wave16-pstar-deg5/`, commit `0831c3a4ef72ad71d1b3b4e3aa2ac57b6c3a7bad`) closed all $\deg_y(Q) \le 5$ on both `P*` and `A1-S`.

## 1. Executive Verdict

- **Wall 2 (Infinity Positive-Slope Triple-Root Wall, $Q_{\text{lead}} = x(y^2 - x)^3$)**: **`PROVED` (100% CLOSED)** in characteristic $0$, together with **every** positive-weight non-proper-power face at $x = \infty$ satisfying $w(Q) \ge u + v$.
- **Wall 1 (Finite-$x$ Proper-Power Wall, $Q_{\text{lead}} = y^2(t^r y - 1)^4 = H^2$)**: **`PROVED` (100% CLOSED)** in characteristic $0$ for **all integers $r \ge 1$** (no bound on $m$ or $\deg_y(P)$).
- **Remaining $\deg_y(Q) = 6$ Frontier**: **`OPEN`** — sharply localized to (i) finite-$x$ proper-cube, fractional-slope, and multi-root square faces ($y^3(t^r y - 1)^3$, $y^2(t^p y^2 - 1)^2$, $y^2(t^r y - \lambda_1)^2(t^r y - \lambda_2)^2$), and (ii) infinity proper-power faces with non-trivial $x$-factor ($x^3(y^2 - x)^3$, $x^2(y^3 - x)^2$).

---

## 2. Wall 2 Closure: Positive-Weight Coprime Jacobian Peeling (`PROVED`)

**Theorem (Positive-Weight Coprime Peeling at $x = \infty$).**  
Let $u, v \in \mathbb{Z}_{>0}$ and $w(x^a y^b) = u a + v b$. Suppose $Q \in \mathbb{C}[x, y]$ has $w$-leading form $Q_{\text{lead}}$ of weight $D = w(Q) \ge u + v$ such that $Q_{\text{lead}}$ is **not** a proper power in $\mathbb{C}[x, y]$ (the gcd of its irreducible factor multiplicities is $1$). Then no $P \in \mathbb{C}[x, y]$ satisfies $J(P, Q) = 1$.

**Proof.**  
For any non-constant $P \in \mathbb{C}[x, y]$, $w(P) \ge 1$, so $w(J(P_{\text{lead}}, Q_{\text{lead}})) = w(P) + D - (u + v) \ge w(P) > 0 = w(1)$, forcing $J(P_{\text{lead}}, Q_{\text{lead}}) = 0$. By the characteristic-$0$ Weighted Homogeneous Euler/Jacobian Theorem, $P_{\text{lead}}^D = c \cdot Q_{\text{lead}}^{w(P)}$. Since $Q_{\text{lead}}$ is not a proper power, UFD in $\mathbb{C}[x, y]$ forces $D \mid w(P)$ and $P_{\text{lead}} = c_1 Q_{\text{lead}}^k$ ($k \ge 1$). Replacing $P \mapsto P - c_1 Q^k$ preserves $J(P, Q) = 1$ and strictly decreases $w(P) \in \mathbb{Z}_{\ge 0}$. Descent terminates at $w(P_N) = 0$ ($P_N \in \mathbb{C}$), contradicting $J(P_N, Q) = 0 \ne 1$. $\square$

**Application to Wall 2:** For $Q_{\text{lead}} = x(y^2 - x)^3$ with $u = 2, v = 1$: $D = 8 \ge 3 = u + v$ and $\gcd(1, 3) = 1$. Killed immediately.

---

## 3. Wall 1 Closure: Finite-$x$ Proper-Power Wall $Q_{\text{lead}} = y^2(t^r y - 1)^4 = H^2$ (`PROVED`)

Change to $(t, u)$ with $u = t^r y$ ($y = t^{-r} u$), so $J_{t, y}(P, Q) = t^r J_{t, u}(P, Q)$ and $H = t^{-r} h(u)$ where $h(u) = u(u - 1)^2$.

### 3A. Square-Root Peeling ODE Obstruction — Kills $r = 2$ and All $r \ge 4$ (`PROVED`)
In $\mathcal{R} = \mathbb{C}((t))[u, h(u)^{-1}]$, $Q = t^{-2r} h(u)^2 + O(t^{-2r+1})$ has a unique square root $S = Q^{1/2} = t^{-r} h(u) + O(t^{-r+1}) \in \mathcal{R}$. Any $P \in \mathbb{C}[t, y]$ with $J_{t, y}(P, Q) = 1$ satisfies $J_{t, y}(P, S) = \frac{1}{2S} = \frac{t^r}{2h(u)} + O(t^{r+1})$. Peeling $P$ by $S^j$ ($j \in \mathbb{Z}, j \ge -1$) in $\mathcal{R}$ reaches $v_t(\tilde{P}) = r + 1$, whose leading coefficient $\tilde{p}(u) \in \mathbb{C}(u)$ must satisfy:
$$r \, h(u) \, \tilde{p}'(u) + (r + 1) \, h'(u) \, \tilde{p}(u) = \frac{1}{2 h(u)}.$$
- Any pole at $u_0 \notin \{0, 1\}$ is impossible (LHS valuation $-e - 1 < 0 = \text{RHS}$).
- **$r = 2$**: At $u = 1$, $v_1(h) = 2$ gives indicial coefficient $2b + 6 = 0$ right at $b = -3$, so the $(u-1)^{-2}$ coefficient of LHS vanishes and no Laurent series solution exists at $u = 1$.
- **$r \ge 4$**:
  - At $u = 0$: $r a + r + 1 \ne 0$ for all $a \in \mathbb{Z} \implies v_0(\tilde{p}) = -1$.
  - At $u = 1$: $r b + 2(r + 1) \ne 0$ for all $b \in \mathbb{Z} \implies v_1(\tilde{p}) = -3$.
  - At $u = \infty$: $r d + 3(r + 1) \ne 0$ for all $d \in \mathbb{Z} \implies \deg(\tilde{p}) = -5$.
  - Thus $\tilde{p}(u) = A(u) / (u(u - 1)^3)$ with $\deg(A) = -5 + 4 = -1 < 0$, impossible.

*(Exact rational solutions exist ONLY at $r = 1$: $\tilde{p}(u) = \frac{u + 2C}{2 h(u)^2}$, and $r = 3$: $\tilde{p}(u) = -\frac{1}{2 u (u - 1)^3}$.)*

### 3B. $r = 1$ Complete Closure — `(t, v)` Newton-Edge Trichotomy (`PROVED`)
Set $v = u - 1 = t y - 1$ ($J_{t, y} = t J_{t, v} = 1$), so $Q = t^{-2}(1 + v)^2 v^4 + t^{-1}(a_0 + a_1 v + a_2 v^2 + \dots) + q_0(v) + \dots$:
1. **Case 1a ($a_0 \ne 0$, $\omega = (4, 1)$)**: $Q_{\text{lead}, \omega} = t^{-2}(v^4 + a_0 t)$ ($\gcd(-2, 1) = 1$). Peeling reaches $\omega(P) = 5$; top $v$-term of $J_{t, y}(P_{\text{lead}}, Q_{\text{lead}})$ has coefficient $(4K + 6) c_K \ne 0$ and $v$-degree $4K + 4 \ge 4$, never $1$.
2. **Case 1b ($a_0 = 0, a_1 \ne 0$, $\omega = (3, 1)$)**: $Q_{\text{lead}, \omega} = t^{-2} v(v^3 + a_1 t)$ ($\gcd = 1$). Peeling reaches $\omega(P) = 3$; top $v$-term has coefficient $(2K + 4) c_K \ne 0$ and $v$-degree $3K + 3 \ge 3$, never $1$.
3. **Case 1c ($a_0 = a_1 = 0$, $\omega = (2, 1)$)**: $\omega(Q) = 0$ with $Q_0(w) = w^4 + a_2 w^2 + b_0$ (even in $w = v / t^{1/2}$). $\omega(P) < 0$ is impossible since $Q_0'(w) \ne 0$; thus $\omega(P) \ge 0$, and the $\omega = 0$ part of $J_{t, y}(P, Q) = 1$ is $P_{1/2}(w) Q_0'(w) - P_0'(w) Q_{1/2}(w) = 2$ with $P_0, Q_0$ even and $P_{1/2}, Q_{1/2}$ odd. At $w = 0$: $0 = 2$, contradiction.

### 3C. $r = 3$ Complete Closure — 8-Slope Exhaustion + Proper-Square ODEs (`PROVED`)
Set $v = t^3 y - 1$ ($J_{t, y} = t^3 J_{t, v} = 1$), $Q = t^{-6}(1 + v)^2 v^4 + \sum_{i \ge -5} t^i q_i(v)$:
- **On/above critical line $2i + 3j = 0$ ($\omega = (2, 3)$)**: $\omega(Q) = 0$ ($Q_0(w) = w^4 + c_2 w^2 + c_0$ even in $w = v/t^{3/2}$) and $\omega(J_{t, y}) = \omega(P) + \omega(Q) + 1$. $\omega(P) \le -2$ gives $P_{\text{lead}} Q_0' = 0$; $\omega(P) = -1$ gives $-\frac{1}{2} f(w) Q_0'(w) = 1$ with both factors odd ($0 = 1$ at $w = 0$); $\omega(P) \ge 0$ gives $\omega(J_{t, y}) \ge 1 > 0$.
- **Strictly below $2i + 3j = 0$**: Exactly 8 slopes $(p, q) \in \{(4,1), (3,1), (2,1), (3,2), (4,3), (1,1), (4,5), (3,4)\}$ ($p/q > 2/3$, $M_{\text{crit}} = 4p - 3q \ge 0$).
  - *Non-square $Q_{\text{lead}, \omega}$*: Peeling reaches $M_{\text{crit}}$; top $v$-term of $J_{t, y}(P_{\text{lead}}, Q_{\text{lead}})$ has $v$-degree $j_{\text{top}} + 3 \ge 3$ and coefficient proportional to $(16p - 12q) + (6p - 4q) j_{\text{top}} > 0$ (unless $4p - 3q = 0, j_{\text{top}} = 0 \implies P_{\text{lead}}$ constant, $J = 0 \ne 1$).
  - *Proper-square $Q_{\text{lead}, \omega} = K^2$*: Occurs only on slope $(2, 1)$ with $K = t^{-3}(v^2 + c t)$ ($c \ne 0$) or slope $(1, 1)$ with $K = t^{-3}(v - g_1 t)(v - g_2 t)$.
    - Slope $(2, 1)$, $c \ne 0$: Square-root ODE $2(z^2 + c) f' + 5 z f = \frac{1}{2(z^2 + c)}$ has odd indicial coefficients $4n + 5 \ne 0$ (at $\pm\sqrt{-c}$, forcing $v = -1$) and $2d + 5 \ne 0$ (at $\infty$, forcing $d = -3$), giving $\deg(\text{num}) = -3 + 2 = -1 < 0$.
    - Slope $(1, 1)$, $g_1 \ne g_2$: Square-root ODE $\frac{d}{dz}((z-g_1)(z-g_2)f) = \frac{1}{2(z-g_1)(z-g_2)}$ has nonzero residue $\frac{1}{2(g_1 - g_2)}$ at $z = g_1$, impossible for a rational derivative.
    - Slope $(1, 1)$, $g_1 = g_2 = \gamma$: Shifting $\tilde{v} = v - \gamma t$ eliminates the $(1, 1)$ edge and strictly lowers the slope into $\{(4,5), (3,4), (2,3)\}$, all already killed.

---

## 4. Lift-Obstruction Diagnosis (What Remains Open at $\deg_y(Q) = 6$)

While both targeted W16-05 walls at $\deg_y(Q) = 6$ are now **100% closed**, closing *all* of $\deg_y(Q) = 6$ on `P*` + `A1-S` still requires lifting the Square-Root Peeling ODE + $(t, v)$-Newton method to two remaining classes:
1. **Finite-$x$ proper-cube, fractional-slope, and multi-root square faces**:
   - $Q_{\text{lead}} = y^3(t^r y - 1)^3 = H^3$ ($m = 3$, cube-root peeling yields $J(P, S) = \frac{1}{3 S^2}$ with $v_t = 2r$, giving $r h \tilde{p}' + (2r + 1) h' \tilde{p} = \frac{1}{3 h^2}$ where simple roots of $h = u(u-1)$ may admit rational solutions for more values of $r$).
   - Fractional-slope proper powers $y^2(t^p y^2 - 1)^2$ ($q = 2$) and two-root squares $y^2(t^r y - \lambda_1)^2(t^r y - \lambda_2)^2$ ($\lambda_1 \ne \lambda_2$).
2. **Infinity proper-power faces with non-trivial $x$-factor**: e.g., $Q_{\text{lead}} = x^3(y^2 - x)^3$ ($m = 3$) and $x^2(y^3 - x)^2$ ($m = 2$), which escape single-step coprime peeling at $\infty$ and require sub-leading approximate-root peeling at $x = \infty$.

---

## 5. Control-System Sanity Test Summary (`verify_w17_pstar_deg6.py`, zero floats)

- **Control (i) Non-Keller $Q_1, Q_2$**: $Q_1 = y^2(t y - 1)^4 = H^2$ has $J(H, Q_1) = 0$; $Q_2 = x(y^2 - x)^3$ has $J(Q_2^k, Q_2) = 0$. Both only die when $J(P, Q) = 1$ is enforced.
- **Control (ii) Char-2 & Char-3 Frobenius non-monic sextics**:
  - $P = x, Q = x(y^2 - x)^3 + y \implies J(P, Q) = 1 + 6 x y (y^2 - x)^2 \equiv 1 \pmod 2 \text{ and } \pmod 3$.
  - $P = -y, Q = y^2(t y - 1)^4 + t \implies J(P, Q) \equiv 1 \pmod 2$.
  - $P = -y, Q = y^3(t y - 1)^3 + t \implies J(P, Q) \equiv 1 \pmod 3$.
- **Control (iii) Valid char-0 tame Keller towers ($\deg_y(Q) = 6$)**:
  - Tower A: $P = x + y^2, Q = y + (x + y^2)^3$ ($J = 1$, monic in $y$, $(2,1)$-lead is proper cube $\gcd = 3$).
  - Tower B: $P = -y, Q = x + y^6$ ($J = 1$, $(6,1)$-weight $6 < 7 = u + v$).
  - **Zero false contradictions.**
