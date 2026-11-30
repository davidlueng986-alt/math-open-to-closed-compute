# Wave 21 (W21-05): Recursive Approximate-Root Tower for All Composite Obstruction II ($k \ge 3$, Arbitrary $r \ge 3$, & Non-Squarefree $V$)

**Date**: November 30, 2026  
**Campaign**: `JACOBIAN-C2` — All-In `Q*` Closure Campaign (Wave 2/3, W21-05)  
**Predecessor**: W20-04 (`research/JACOBIAN-C2/wave20-qstar-obs2/REPORT.md`, commit `b20d145c`)  
**Files**:
- `JC2QStarObs2RecW21.lean` (Pure Lean 4.36.0 core, zero imports, zero `sorry`, `#print axioms`, `-DwarningAsError=true` clean)
- `verify_w21_qstar_obs2rec.py` (Exact SymPy verification, zero floats — 100% PASS)

---

## 1. Executive Verdict & Epistemic Ledger

| Claim / Wall | Status | Summary |
|---|---|---|
| **Universal Kummer–$\mathcal{L}_{g_P^s}$ Annihilator Theorem** (ALL $k \ge 2$, ALL $s \ge 1$, ALL $V$ squarefree or non-squarefree) | **`PROVED`** | For any $g_P(H) = H^k + b_2 H^{k-2} + \dots + b_k \neq H^k$ in char 0, $\mathcal{L}_{g_P^s}(R(H)/g_P^j) = 0$ for all $1 \le j \le s$, while $\mathcal{L}_{g_P^s}(\sum_{q \in S} \beta_q g_P^{q/k}) = 0 \iff \beta_q = 0$ for all $d_0 \nmid q$, where $d_0 = k / r_{\max} \ge 2$. For every prime $k$ (including $k=3$ with repeated-root $W_\rho$), $r_{\max} = 1, d_0 = k$ unconditionally. |
| **Composite $k = d k'$ Approximate-Root Tower Descent** | **`PROVED`** | Whenever $r_{\max} = k' \ge 2$ (e.g., $k=4, g_P = (H^2+c)^2, q=2$), $g_P = \tilde{g}^{k'}$ strictly descends $(g_P, r, k) \mapsto (\tilde{g}, r k', d)$ with $d < k$, terminating in $\le \Omega(k)$ steps at $r_{\max} = 1$. |
| **Minimal Sharp $k=3$ Case: Monic $(12, 18)$** ($m=6, k=3, m_0=2, r=2, e=3$, $\rho$-leading Obstruction II layer — BOTH squarefree AND repeated-root $W_\rho(z)$) | **`PROVED`** | Squarefree $W_\rho$ ($4w_2^3 + 27w_3^2 \neq 0$) dies at $n=2$. Repeated-root $W_\rho$ ($w_2=-3a^2, w_3=2a^3$) forces $r_{1,\rho} = c_0(H-a)(H+2a)$, which is killed via **Cluster-Peeling Descent** ($u = H-a$): odd multiplicity $v_u(P_\rho)=1$ gives triple pole $-c_0^3/(16u^3)$ (killing $d_1 > 6$), while exact $\operatorname{Jac}(P_\rho, Q_1)$ + $\mathcal{L}_{G_\rho}(G_\rho^{q/3}) \neq 0$ kills $d_1 \le 6$. |
| **Non-Squarefree $V$: Pure-Power $V = U^{k_1}$** (including ALL non-squarefree $m_0 = 2$) | **`PROVED`** | Inductive approximate-root tower $P \to g_P \to h_P \to h_P^{(1)} \to \dots \to h_P^{(L)}$ strictly decreases degree $m > m_0 > m_1 > \dots \ge 1$ in $\le \Omega(m)$ steps, and $\mathcal{L}_{g_P^s}$ holds at every level. |
| **Non-Squarefree $V$: Non-Pure-Power $V = \prod L_i^{e_i}$** ($m_0 \ge 3$, minimal $V = L_1^2 L_2$) | **`CONDITIONAL` / `OPEN`** | $\mathcal{L}_{g_P^s}$ and $V \mid r_1^*$ (for $r=2$) are **`PROVED`**, but **Lift-Obstruction #2** is localized: for $r \nmid k$ and $e_1 \ge 2$ (e.g., $r=2, k=3, e_1=2$), $\lceil k e_1 / r \rceil = 3 < 4 = e_1 \lceil k/r \rceil$, so $r_1^* = L_1^3 L_2^2$ satisfies $V^3 \mid (r_1^*)^2$ without $V^2 \mid r_1^*$, triggering Obstruction I at the inner $h_P$-level. |
| **Arbitrary $r \ge 3$: Monic $(12, 8)$** ($m=4, k=2, r=3, e=2$) | **`PROVED`** | Closed by $(P, Q) \leftrightarrow (Q, P)$ swap to W20-04 $(8, 12)$, and independently verified via $P^{2/3}$ + $\mathcal{L}_{g_P^2}$. |
| **Arbitrary $r \ge 3$ General ($\min(r, e) \ge 3, \gcd(r,e)=1$, minimal $(12, 16)$)** | **`CONDITIONAL` / `OPEN`** | $\mathcal{L}_{g_P^s}$ (all $s \ge 1$), exact $\operatorname{Jac}(P, Q_0)$ for $(3,4)$, and polar non-simultaneity on cancellation loci ($2r_1^3 = 9r_2^2$ and $r_1^3 = 9r_2^2$) are **`PROVED`**; **Lift-Obstruction #3** is localized to coupled $(r_1, \dots, r_{r-1})$ multi-remainder cancellation pushing poles to negative total degree. |

---

## 2. Core Wall-Breaking Theorems

### 2.1 Universal Kummer–$\mathcal{L}_{g_P^s}$ Annihilator Theorem (`PROVED`)

Let $K$ be a field of characteristic $0$, $k \ge 2$, and $g_P(H) = H^k + b_2 H^{k-2} + \dots + b_k = H^k W(H^{-1}) \in K[H]$ be the $h_P$-adic expansion of the $r$-th approximate root $g_P$ with respect to its $k$-th approximate root $H = h_P$ (so $b_1 = w_1 = 0$), with $g_P \neq H^k$. For any $s \ge 1$, define the linear annihilator operator on formal Laurent series $f \in K((H^{-1}))$:
$$\mathcal{L}_{g_P^s}(f) := [H^{<0}]\!\left(g_P(H)^s \cdot f(H)\right).$$

**Theorem 1 (`PROVED`)**:
1. **Annihilation of Rational $g_P$-Poles**: For every $1 \le j \le s$ and every polynomial $R(H) \in K[H]$,
   $$\mathcal{L}_{g_P^s}\!\left(\frac{R(H)}{g_P(H)^j}\right) = [H^{<0}]\!\left(g_P(H)^{s-j} R(H)\right) = 0.$$
   In particular, $\mathcal{L}_{g_P}(r_1^{(g)} / g_P) = 0$ and $\mathcal{L}_{g_P}((r_1^{(g)})^2 / g_P) = 0$.
2. **Exact Nonvanishing on Linear Combinations of Fractional Powers**: Let $r_{\max} \mid k$ be the largest divisor of $k$ such that $g_P(H) = \tilde{g}(H)^{r_{\max}}$ for some monic $\tilde{g} \in K[H]$, and set $d_0 := k / r_{\max}$.
   - Because $b_1 = 0$, $\operatorname{char}(K) = 0$, and $g_P \neq H^k$, we have $r_{\max} < k$, hence **$d_0 \ge 2$**.
   - For ANY finite set $S \subset \mathbb{Z}_{\ge 1}$ and ANY $\beta_q \in K$:
     $$\mathcal{L}_{g_P^s}\!\left(\sum_{q \in S} \beta_q g_P(H)^{q/k}\right) = 0 \quad \Longleftrightarrow \quad \beta_q = 0 \text{ for all } q \in S \text{ with } d_0 \nmid q.$$
3. **Generalized Pascal/Catalan Binomial Nonvanishing**: For any monomial perturbation $W(z) = 1 + w_\ell z^\ell$ ($2 \le \ell \le k, w_\ell \neq 0$) and any $k \nmid q$, setting $n_0 := \lfloor (sk+q)/\ell \rfloor + 1$, every factor $(s - j)k + q \equiv q \not\equiv 0 \pmod k$ is strictly nonzero, so the generalized binomial coefficient $\binom{s + q/k}{n_0} w_\ell^{n_0} \neq 0$ witnesses $\mathcal{L}_{g_P^s}(g_P^{q/k}) \neq 0$ directly.
4. **Composite-$k$ Tower Descent (`PROVED`)**: If $k$ is prime (e.g. $k = 2, 3, 5, \dots$), then $r_{\max} = 1$ and $d_0 = k$ unconditionally — **even when $W_\rho(z)$ has repeated roots**. If $k$ is composite and $r_{\max} = k' \ge 2$ (witnessed explicitly at $k = 4, W(z) = (1 + w z^2)^2, q = 2$ where $\mathcal{L}_{g_P}(g_P^{2/4}) = 0$), then $g_P = \tilde{g}^{k'}$ strictly descends $(g_P, r, k) \mapsto (\tilde{g}, r k', d_0)$ with $d_0 < k$ and $r_{\max}(\tilde{g}) = 1$.

---

### 2.2 Minimal Sharp $k = 3$ Case: Monic $(12, 18)$ Closure (`PROVED` at $\rho$-Leading Obstruction II Layer)

Here $m = 6, k = 3, m_0 = 2, r = 2, e = 3$, $P = g_P^2 + r_1^{(g)}$, $g_P = h_P^3 + b_2 h_P + b_3$, $W_\rho(z) = 1 + w_2 z^2 + w_3 z^3$ with $\Delta_z(W_\rho) = -(4 w_2^3 + 27 w_3^2)$.

- **Exact Polynomial Jacobian Identity (`PROVED`)**: Setting $Q_0 = g_P^3 + \alpha_2 P + (\frac{3}{2} r_1^{(g)} + \alpha_1) g_P$ and $D = Q - Q_0 \in \mathbb{C}[x,y]$,
  $$\operatorname{Jac}(P, Q_0) = \left(\frac{3}{2} r_1^{(g)} + \alpha_1\right) \operatorname{Jac}(r_1^{(g)}, g_P).$$
- **Case 1 — Squarefree $W_\rho(z)$ ($4 w_2^3 + 27 w_3^2 \neq 0$)**: $G_\rho(H) = H^3 + w_2 H + w_3$ is squarefree in $H$. Polynomiality of $\frac{3}{8} r_{1,\rho}^2 / G_\rho$ forces $G_\rho \mid r_{1,\rho}^2 \implies G_\rho \mid r_{1,\rho}$, contradicting $0 \neq \deg_H(r_{1,\rho}) < 3$. By Theorem 1 ($k = 3$ prime $\implies d_0 = 3$), no $\sum_{3 \nmid q} \beta_q g_P^{q/3}$ can compensate.
- **Case 2 — Repeated-Root $W_\rho(z)$ ($4 w_2^3 + 27 w_3^2 = 0$, $w_2 = -3a^2, w_3 = 2a^3, a \neq 0$)**:
  1. $G_\rho(H) = (H - a)^2 (H + 2a)$ is still non-cubic ($r_{\max} = 1, d_0 = 3$), so Theorem 1 STILL kills all fractional powers $\sum_{3 \nmid q} \beta_q g_P^{q/3}$. Explicit $[H^{-1}]$ coefficients of $G_\rho^{1+q/3}$: $-\frac{8}{3}a^5$ ($q=1$), $\frac{35}{9}a^6$ ($q=2$), $-\frac{77}{9}a^8$ ($q=4$), $\frac{1040}{81}a^9$ ($q=5$).
  2. At $n = 2$, $G_\rho \mid r_{1,\rho}^2$ forces the unique 1-parameter family $r_{1,\rho}(H) = c_0 (H - a)(H + 2a)$ ($c_0 \neq 0$), where $\frac{3}{8} r_{1,\rho}^2 / G_\rho = \frac{3}{8} c_0^2 (H + 2a)$ cancels into a polynomial.
  3. **Cluster-Peeling Descent ($u := H - a$)**:
     - $G_\rho(u) = u^2 (u + 3a)$, $r_{1,\rho}(u) = c_0 u (u + 3a)$, and
       $$P_\rho(u) = u (u + 3a) \bigl(u^3 (u + 3a) + c_0\bigr)$$
       has **odd valuation $v_u(P_\rho) = 1$** at $u = 0$, producing a non-zero triple pole $T_3(u) = -\frac{c_0^3}{16 u^3}$ at $n = 3$ (killing all $d_1 > 6$ immediately).
     - For $d_1 \le 6$ (where $\deg T_3 \le 0$), setting $Q_1 = G_\rho^3 + \frac{3}{2} r_{1,\rho} G_\rho + \frac{3}{8} c_0^2 (H + 2a)$, we prove the **exact polynomial identity**:
       $$\operatorname{Jac}(P_\rho, Q_1) = \frac{9}{8} c_0^2 (H + 2a) \bigl[(H + a)\operatorname{Jac}(H, c_0) - 2a \operatorname{Jac}(a, c_0) + c_0 \operatorname{Jac}(H, a)\bigr].$$
       On the concrete extremal near-miss $H = x^2 + y, a = x, c_0 \in \mathbb{C}^\times$, $\deg P_\rho = 12, \deg Q_1 = 18$, and $\operatorname{Jac}(P_\rho, Q_1) = -\frac{9}{8} c_0^3 (x^2 + y + 2x)$ achieves a **26-degree cancellation** ($28 \to 2$), yet cannot reach degree $0$ because the required compensating term $D_2 \sim -\frac{9}{8} c_0^2 G_\rho^{1/3}$ is killed by $\mathcal{L}_{G_\rho}(G_\rho^{1/3}) \neq 0$.

---

## 3. Control-System Sanity Tests (100% Exact SymPy Verified)

1. **Control (i) — Valid Char-0 Tame $k=3$ Towers ($r \mid e$)**:
   $h_P = x^2 + y$, $g_P = h_P^3 + x$, $P = g_P^r + h_P$, $Q = P^q + g_P$ ($e = rq$). Verified $\operatorname{Jac}(P, Q) = -1$ for all $r \in \{2,3,4\}, q \in \{1,2,3\}$. **Survives cleanly**: $r \mid e$ eliminates all polar terms in $P^{e/r} = P^q$, and $Q - P^q = g_P = g_P^{3/3}$ has $3 \mid 3$, so $\mathcal{L}_{g_P}(g_P) = 0$; meanwhile $V = x^2$ descends $P \to g_P \to h_P \to x$ to a linear coordinate.
2. **Control (ii) — Char-$p$ Frobenius ($p \mid k, m_0, r$)**:
   - $p \mid k$: Verified $(H + c)^p \equiv H^p + c^p \pmod p$ for $p \in \{2, 3, 5\}$; $w_1 = p c \equiv 0 \pmod p$ allows non-trivial pure $p$-th powers, so Theorem 1 explicitly requires $\operatorname{char}(K) = 0$.
   - $p \mid r$: Fractional power coefficients ($\frac{e}{r}, \binom{e/r}{n}$) divide by $r$; requires $\operatorname{char} \nmid r$.
   - $p \mid m_0$: Euler's identity $x V_x + y V_y = m_0 V$ degenerates mod $p$, breaking 2D Jacobian rigidity $\operatorname{Jac}(V, f) = 0 \implies f = c V^q$.
3. **Control (iii) — 3D Alpöge / Higher-Dimensional Jacobian Kernel**:
   Verified $\det J(V, Q(V, U), R(V, U)) = 0$ identically for $V = x^2+y^2+z^2$ and independent $U = xy+yz+zx$: in 3D, $\det J(P^*, \cdot, \cdot) = 0$ has an infinite-dimensional functional kernel $\mathbb{C}[V, U]$ instead of the 1D 2D-Euler kernel $\mathbb{C}[V]$, confirming our rigidity theorems are genuinely 2D-specific.

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (`OPEN` Walls for Full `Q*`)

1. **Lift-Obstruction #1 (Multi-Scale Sub-Leading Perturbation Cascade below the $\rho$-Edge)**:
   Our $(12, 18)$ closure eliminates the $\rho$-leading Obstruction II layer for both squarefree and repeated-root $W_\rho(z)$, and rules out low-degree $g_P^{q/3}$ compensators via $\mathcal{L}_{g_P}$. Extending to an unconditional proof for arbitrary $(12, 18)$ polynomials requires controlling arbitrary multi-scale lower-weight perturbations in $r_1^{(g)}$ and $b_2, b_3$ below the $\rho$-edge where $\operatorname{Jac}(r_1, g_P)$ experiences degenerate lower-degree cancellation.
2. **Lift-Obstruction #2 (Non-Squarefree, Non-Pure-Power $V = \prod L_i^{e_i}$, $m_0 \ge 3$)**:
   While $\mathcal{L}_{g_P^s}$ and $V \mid r_1^*$ (for $r=2$) hold unconditionally, whenever $r \nmid k$ and $\max e_i \ge 2$ (minimal case $m_0 = 3, V = L_1^2 L_2, k = 3, r = 2$), the strict inequality $\lceil k e_1 / r \rceil = 3 < 4 = e_1 \lceil k/r \rceil$ allows $r_1^* = L_1^3 L_2^2$ to satisfy $V^3 \mid (r_1^*)^2$ **without** $V^2 \mid r_1^*$. This breaks pure $h_P$-adic polynomiality at the top homogeneous level and triggers **Obstruction I** (multi-branch infinity at $[L_1=0]$ vs $[L_2=0]$), requiring a coupled outer-tower + inner-dicritical-branch obstruction.
3. **Lift-Obstruction #3 (Coupled Multi-Remainder Cancellation for $\min(r, e) \ge 3$, e.g. Monic $(12, 16)$)**:
   For $r \ge 3$, $P = g_P^r + r_1 g_P^{r-2} + \dots + r_{r-1}$ has $r - 1 \ge 2$ remainders whose cross-terms can cancel a single polar order (e.g., $2 r_1^3 - 9 r_2^2 = 0$ at $g^{-2}$ in $P^{4/3}$, or $r_1^3 - 9 r_2^2 = 0$ at $g^{-1}$ in $P^{5/3}$). Although we proved the deeper $g^{-4}$ poles remain nonzero ($-\frac{1}{81} r_1^4$ and $\frac{55}{81} r_2^3$), pushing the first surviving pole to order $g^{-s}$ ($s \ge 2$) can drop its total degree below $0$, requiring a simultaneous $h_P$-cluster resultant bound on $(r_1, \dots, r_{r-1})$.
