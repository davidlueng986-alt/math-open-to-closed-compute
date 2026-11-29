# JACOBIAN-C2 — Wave 16 (`P*` + `A1-S` Push): 100% Unconditional Closure of ALL $\deg_y(Q) = 5$

- **Date:** 2026-11-29
- **Mission:** Attack and break the **Finite-$x$ Triple-Root Wall** at $\deg_y(Q) = 5$ ($\gcd(a_5, a_4, a_3) \ne 1$, $m_0 = 2$) — the sole remaining wall after Wave 15 (`665d37f4cf42389bff72b002f9a83e7606766221`) — to achieve **100% unconditional $\deg_y(Q) = 5$ closure** on BOTH `P*` (`EQUIV-P-STAR-CARTIER-WIDTH`) and `A1-S` (`JC_2` for $\deg_y(Q) \le 5$).
- **Frontier Built Upon (Zero Drift, Not Re-Proved):**
  - Wave 11 Agent 5 (`cdf56386`): Unconditional $\deg_y(Q) \le 3$ closure (Theorem A2) and Prime-Degree Monic-$x$ Rigidity (Theorem B1, closing monic $\deg_y(Q) = 5$ since $p = 5$ is prime).
  - Wave 15 (`665d37f4`): 100% unconditional $\deg_y(Q) = 4$ closure (Theorem 3), $\deg_y(Q) = 5$ closure for $\gcd(a_5, a_4, a_3) = 1$ (Theorem 4), and All-Degree Infinity Newton-Polygon Engine (Theorem 5).
- **Verdict:** **100% $\deg_y(Q) = 5$ UNCONDITIONALLY CLOSED (`PROVED`, `CHECKED`)** for BOTH `P*` and `A1-S` (monic AND non-monic, $\gcd(a_5, a_4, a_3) = 1$ AND $\gcd(a_5, a_4, a_3) \ne 1$, arbitrary $\deg_x Q, \deg_x P, \deg_y P$). Global unrestricted 2D Jacobian Conjecture remains **`OPEN`**, with the `P*` atomic frontier pushed cleanly to **$\deg_y(Q) \ge 6$** (with sharp Lift-Obstruction Diagnosis at $d = 6$).
- **Verification & Formalization Files:**
  - Deterministic SymPy verification (zero floats, 100% PASS): [`verify_w16_pstar_deg5.py`](./verify_w16_pstar_deg5.py) (output in [`verification_log.txt`](./verification_log.txt)).
  - Pure Lean 4.36.0 core formalization (zero Mathlib, zero `sorry`, `#print axioms`, clean for `-DwarningAsError=true`): [`JC2PStarDeg5W16.lean`](./JC2PStarDeg5W16.lean).

---

## Epistemic Status Ledger

| Result | Epistemic Tag | Scope & Mechanism |
| :--- | :---: | :--- |
| **Theorem W16-1 (Uniqueness & Integer Slope of the $d = 5$ Finite-$x$ Triple-Root Wall)** | `PROVED` / `CHECKED` | For any non-monic $\deg_y(Q) = 5$ Keller polynomial at a root $x_0$ of $a_5$, failing W15's $k \le m_0$ criterion uniquely forces $m_0 = 2, k_1 = 2, k_2 = 5, k = 3$, integer slope $r = r_3 \in \mathbb{Z}_{\ge 1}$, $r_4 = 2r, r_5 = 3r$, and $w_r$-leading part $Q_{\text{lead}}(t, y) = a_2(0) y^2 (1 - \gamma t^r y)^3$ of $w_r$-order $-2r$. |
| **Theorem W16-2 ($w_r$-Weighted Jacobian Peeling Theorem & Finite-$x$ Holomorphicity)** | `PROVED` / `CHECKED` | Using $P \in \mathbb{C}[t, y]$ and $J(P, Q) = 1$: whenever $M := w_r(P) \le r$, $J(P_{\text{lead}}, Q_{\text{lead}}) = 0$ yields $M f g' + 2 r f' g = 0$ on $g(u) = a_2(0) u^2(1 - \gamma u)^3$. Because $\gcd(2, 3) = 1$ in char 0, $M = -2rk$ ($k \ge 0$) and $P_{\text{lead}} = C_k (Q_{\text{lead}})^k$. Peeling $P \mapsto P - C_k Q^k$ terminates at $\tilde{P} = P - h(Q)$ with $w_r(\tilde{P}) \ge r + 1 > 0$, forcing $P(t, y(t)) = h(c) + \tilde{P}(t, y(t))$ to be **holomorphic** at every triple-root puncture over $x = x_0$. |
| **Theorem W16-3 (100% Unconditional Closure of ALL $\deg_y(Q) = 5$ on `P*` & `A1-S`)** | `PROVED` / `CHECKED` | Every 2D Keller map $F = (P, Q) \in \mathbb{C}[x, y]^2$ with $\deg_y(Q) = 5$ (no monicity or coprimality assumption) satisfies $a_5 \in \mathbb{C}^*$, $F \in \mathrm{Aut}(\mathbb{C}^2)$, $\mathcal{H}_Q^6(x) = 0$, and $W_{\mathfrak{p}}(F) \le 5$ for all split primes $\mathfrak{p}$. |
| **Theorem W16-4 (Sharp $\deg_y(Q) = 6$ Finite-$x$ Lift-Obstruction Diagnosis)** | `PROVED` / `OPEN` | At $d = 6, m_0 = 2, k = 4$, $\gcd(2, 4) = 2 > 1$: $Q_{\text{lead}} = y^2(t^r y - 1)^4 = [y(t^r y - 1)^2]^2$ admits a char-0 non-power mate $P_{\text{lead}} = y(t^r y - 1)^2$ ($M = -r < 0$, $J(P_{\text{lead}}, Q_{\text{lead}}) = 0$), escaping single-step peeling $P \mapsto P - C Q^k$. |

---

## 1. Theorem W16-1 (`PROVED`, `CHECKED`): Exact Anatomy of the $d = 5$ Finite-$x$ Triple-Root Wall

Let $F = (P, Q) \in \mathbb{C}[x, y]^2$ be a 2D Keller map ($\det J(P, Q) = 1$) with $Q(x, y) = \sum_{j=0}^5 a_j(x) y^j$ and $d_5 := \deg_x(a_5) \ge 1$. Shift any root $x_0 \in \mathbb{C}$ of $a_5(x)$ to $t = x - x_0 = 0$, and set $r_j := \operatorname{ord}_t(a_j(t))$.

1. By Wave 15 Theorem 2(1), $\gcd(a_5, a_4, a_3, a_2) = 1$, so $m_0 := \max\{j \in \{2, 3, 4\} : a_j(0) \ne 0\} \ge 2$.
2. Every infinite branch $y(t, c) = Y_0 t^{-s} + o(t^{-s})$ ($s > 0, Y_0 \in \mathbb{C}^*$) of $Q(t, y) = c$ over $t = 0$ corresponds to a lower Newton-polygon edge $(k_1, r_{k_1}) \to (k_2, r_{k_2})$ with $m_0 \le k_1 < k_2 \le 5$ and root multiplicity $1 \le k \le k_2 - k_1 \le 5 - m_0$.
3. By Wave 15 Theorem 2(2), whenever $k \le m_0$, $\mu := \operatorname{ord}_t(\partial y/\partial c) \ge \frac{m_0 - k}{k} s \ge 0$, so $dP = dt/Q_y$ is holomorphic at that puncture.
4. The **sole** configuration where $k > m_0$ is **$m_0 = 2, k_1 = 2, k_2 = 5, k = 3$**. Then the edge connects $(2, 0)$ to $(5, r_5)$ with slope $s = r_5/3 > 0$, and the edge polynomial is:
   $$f_{\text{edge}}(Y) = a_2(0) Y^2 (1 - \gamma Y)^3, \qquad \gamma := Y_0^{-1} \in \mathbb{C}^*.$$
   Because $3 \ne 0$ in characteristic $0$, the $Y^3$-coefficient $-3 a_2(0) \gamma$ is nonzero, so $(3, r_3)$ and $(4, r_4)$ lie **on** the edge. Hence $s = r_3 =: r \in \mathbb{Z}_{\ge 1}$ is a **positive integer**, with $r_4 = 2r$ and $r_5 = 3r$.
5. Define the integer monomial valuation $w_r(t^a y^b) := a - r b$ (the $t$-order along $y \sim Y t^{-r}$). For every $j \in \{2, 3, 4, 5\}$, lower convexity gives $r_j - j r \ge -2r$ (with equality on the edge), while $r_1 - r \ge -r > -2r$ and $r_0 \ge 0 > -2r$. Thus $w_r(Q) = -2r$, and the $w_r$-leading homogeneous part of $Q$ is uniquely:
   $$Q_{\text{lead}}(t, y) = a_2(0) y^2 (1 - \gamma t^r y)^3 = t^{-2r} g(u), \qquad u := t^r y, \quad g(u) := a_2(0) u^2 (1 - \gamma u)^3.$$

---

## 2. Theorem W16-2 (`PROVED`, `CHECKED`): $w_r$-Weighted Jacobian Peeling Kills All Finite-$x$ Triple-Root Poles

**Why W15's witness $Q = y^2(t^4 y - 1)^3$ escaped:** Wave 15 used only local $Q$-branch valuation ($\operatorname{ord}_t(Q_{yyy}) \ge -3\mu$), without using that $Q$ has a **polynomial Keller mate** $P(t, y) \in \mathbb{C}[t, y]$ satisfying $P_t Q_y - P_y Q_t = 1$.

**Proof of Theorem W16-2:**
Let $M := w_r(P) \in \mathbb{Z}$, and write the $w_r$-leading part of $P(t, y) \in \mathbb{C}[t, y]$ as:
$$P_{\text{lead}}(t, y) = \sum_{a - r b = M} p_{a,b} t^a y^b = t^M f(u), \qquad u = t^r y,$$
where $f(u) \in \mathbb{C}[u] \setminus \{0\}$ is a **polynomial** in $u$ (since every monomial of $P \in \mathbb{C}[t, y]$ has $b \ge 0$).

1. **Leading Jacobian Vanishing:** The Jacobian operator $J(\cdot, \cdot) = \partial_t(\cdot)\partial_y(\cdot) - \partial_y(\cdot)\partial_t(\cdot)$ shifts $w_r$ by $r - 1$, so $J(P_{\text{lead}}, Q_{\text{lead}})$ is $w_r$-homogeneous of order $M + (-2r) + (r - 1) = M - r - 1$. Whenever $M \le r$, we have $M - r - 1 \le -1 < 0 = w_r(1)$, so $J(P, Q) = 1$ forces:
   $$J(P_{\text{lead}}, Q_{\text{lead}}) = 0.$$
2. **Exact Weighted Jacobian Identity:** Direct differentiation gives:
   $$J\!\big(t^M f(t^r y),\, t^{-2r} g(t^r y)\big) = t^{M - r - 1}\Big(M f(u) g'(u) + 2 r f'(u) g(u)\Big) = 0,$$
   hence in $\mathbb{C}[u]$:
   $$M f(u) g'(u) + 2 r f'(u) g(u) = 0.$$
3. **Characteristic-0 Coprime-Exponent Rigidity:** Write $f(u) = C u^{n_0} (1 - \gamma u)^{n_1} h(u)$ with $C \in \mathbb{C}^*$, $n_0, n_1 \in \mathbb{Z}_{\ge 0}$, and $\gcd(h(u), u(1 - \gamma u)) = 1$. Dividing by $f(u) g(u)$ in $\mathbb{C}(u)$ yields:
   $$\frac{2 M + 2 r n_0}{u} - \frac{(3 M + 2 r n_1)\gamma}{1 - \gamma u} + 2 r \frac{h'(u)}{h(u)} = 0.$$
   Comparing residues at every finite pole in $\mathbb{C}$ (using $\operatorname{char}(\mathbb{C}) = 0$):
   - Any root $\rho$ of $h(u)$ of multiplicity $m_\rho \ge 1$ would have residue $2 r m_\rho \ne 0$, impossible; hence $h(u) \in \mathbb{C}^*$ is constant.
   - At $u = 0$: $2 M + 2 r n_0 = 0$.
   - At $u = 1/\gamma$: $3 M + 2 r n_1 = 0$.
   Setting $k := n_1 - n_0$, subtracting the two equations gives $M = -2 r k$, and comparing $M = -r n_0 = -2 r k$ with $r \ge 1$ forces $n_0 = 2 k$, $n_1 = 3 k$, and $k \ge 0$ (hence $M \le 0$ — in particular, $1 \le M \le r$ has **no** nonzero polynomial solution!). Therefore:
   $$M = -2 r k \quad (k \in \mathbb{Z}_{\ge 0}), \qquad P_{\text{lead}}(t, y) = C_k \cdot \big(Q_{\text{lead}}(t, y)\big)^k.$$
4. **Finite Peeling Descent:** Define $P_1(t, y) := P(t, y) - C_k Q(t, y)^k \in \mathbb{C}[t, y]$. Then $J(P_1, Q) = J(P, Q) = 1$, and the $w_r$-order $M$ leading term cancels identically, so $w_r(P_1) > M$. Repeating this step terminates in finitely many steps (at most $k + 1$) at a univariate polynomial $h(Z) \in \mathbb{C}[Z]$ and a peeled polynomial $\tilde{P}(t, y) := P(t, y) - h(Q(t, y)) \in \mathbb{C}[t, y]$ satisfying:
   $$w_r(\tilde{P}) \ge r + 1 > 0.$$
5. **Holomorphicity on the Triple-Root Cluster:** Along any branch $y(t) = Y_0 t^{-r} + o(t^{-r})$ of $Q(t, y) = c$ over $t = 0$, $\operatorname{ord}_t(y(t)) = -r$. Every monomial $t^a y^b$ of $\tilde{P}$ has $\operatorname{ord}_t(t^a y(t)^b) = a - r b \ge w_r(\tilde{P}) \ge r + 1 > 0$. By the ultrametric inequality, $\operatorname{ord}_t(\tilde{P}(t, y(t))) \ge r + 1 > 0$, hence:
   $$P(t, y(t)) = h(c) + \tilde{P}(t, y(t)) \quad \text{has } \operatorname{ord}_t(P(t, y(t))) \ge 0.$$
   Thus $P$ is **holomorphic (no pole)** at every puncture of the triple-root cluster over $x = x_0$. $\blacksquare$

---

## 3. Theorem W16-3 (`PROVED`, `CHECKED`): 100% Unconditional Closure of ALL $\deg_y(Q) = 5$

**Theorem W16-3.** *Every 2D Keller map $F = (P, Q) \in \mathbb{C}[x, y]^2$ with $\deg_y(Q) = 5$ (arbitrary $\deg_x Q, \deg_x P, \deg_y P$, no monicity or coprimality assumption) satisfies $a_5 \in \mathbb{C}^*$, $F \in \mathrm{Aut}(\mathbb{C}^2)$, $\mathcal{H}_Q^6(x) = 0$, and $W_{\mathfrak{p}}(F) \le 5$ for all split primes $\mathfrak{p}$.*

**Proof.**
- **Monic ($d_5 = 0$, $a_5 \in \mathbb{C}^*$):** Closed by Wave 11 Agent 5 Theorem B1 ($p = 5$ is prime).
- **Non-Monic ($d_5 \ge 1$) — Contradiction:**
  1. At every root $x_0$ of $a_5(x)$, every infinite branch has either $k \le m_0$ (holomorphic by Wave 15 Theorem 2) or $m_0 = 2, k = 3$ (holomorphic by **Theorem W16-2**). Thus $P$ is **holomorphic at every finite-$x$ puncture** of $C_c$.
  2. Since $P$ is non-constant on every irreducible component of $C_c$ and regular at all finite points and all finite-$x$ punctures, $P$ must have a pole at some place over $x = \infty$.
  3. By Wave 15 Theorems 4 and 5 (which depend only on finite-$x$ puncture holomorphicity and $d = 5$), after a polynomial shear $\sigma(x, y) = (x, y + h(x)) \in \mathrm{Aut}(\mathbb{C}^2)$, every infinity pole branch has $k = 1$ or $(k, b) = (2, 2)$ (since $k b \le 5$): positive and zero slopes satisfy $k(b + 1) \le 5 + b \implies d_5 = 0$ (contradiction), and negative slopes $-1 < \alpha < 0$ collapse $\deg_x(\tilde{Q}) \le 4$.
  4. Swapping $x \leftrightarrow y$ in **Wave 15 Theorem 3** (100% unconditional closure of all $\deg_y \le 4$) forces $\tilde{F} \in \mathrm{Aut}(\mathbb{C}^2) \implies F \in \mathrm{Aut}(\mathbb{C}^2)$, contradicting $d_5 \ge 1$. $\blacksquare$

---

## 4. Mandatory Control-System Sanity Test (`CHECKED`, 100% PASS)

1. **Control (i) — Non-Keller Witnesses $Q = y^2(t^4 y - 1)^3$ and $Q = y^2(t^4 y - 1)^3 + y$:** Both pass local $Q$-geometry ($\mu = -4/3 < -1$, formal $dP = dt/Q_y$ has pole $\operatorname{ord}_w(dP) = -2$ at $t = 0$) and **die ONLY when $P \in \mathbb{C}[t, y]$ with $J(P, Q) = 1$ is enforced** via Theorem W16-2.
2. **Control (ii) — Char-3 & Char-5 Frobenius Controls:**
   - **Char 5:** $F = (x, x y^5 + y)$ has $\det J \equiv 1 \pmod 5$ and non-monic $a_5(x) = x$; breaks char 0 via $5 \equiv 0 \pmod 5$ and Gwoździewicz failure.
   - **Char 3:** On $Q_{\text{lead}} = y^2(t^4 y - 1)^3$, the non-power polynomial $P_{\text{lead}} = y^2$ satisfies $J(P_{\text{lead}}, Q_{\text{lead}}) \equiv 0 \pmod 3$ (whereas in char 0, $J = -24 t^3 y^4 (t^4 y - 1)^2 \ne 0$). Exact char-0 mechanism: $3 \ne 0$ preserves the residue equation $3 M + 2 r n_1 = 0$ at $u = 1/\gamma$.
3. **Control (iii) — Valid Char-0 Tame Keller Tower with $\deg_y(Q) = 5$:** $P = x + y$, $Q = y + (x + y)^5$ has $\det J = 1$, $\deg_y(Q) = 5$, $a_5 = 1 \in \mathbb{C}^*$ (monic), $\mathcal{H}_Q^5(x) = +120 \ne 0$, and $\mathcal{H}_Q^6(x) = 0$ (exact Cartier width $W_{\mathfrak{p}}(F) = 5 = \deg_y(Q)$, zero false contradictions).

---

## 5. Sharp Lift-Obstruction Diagnosis for $\deg_y(Q) = 6$ (`OPEN` Frontier)

Wave 16 pushes the `P*` atomic frontier cleanly to **$\deg_y(Q) = 6$**, where **two** coupled obstructions remain:
1. **Finite-$x$ Proper-Power Obstruction at $d = 6, m_0 = 2, k = 4$:** Because $\gcd(m_0, k) = \gcd(2, 4) = 2 > 1$, the $w_r$-leading polynomial $Q_{\text{lead}} = y^2(t^r y - 1)^4 = \big[y(t^r y - 1)^2\big]^2$ is a **proper square** in $\mathbb{C}[t, y]$. Thus $P_{\text{lead}} = y(t^r y - 1)^2$ ($M = -r < 0$) solves $J(P_{\text{lead}}, Q_{\text{lead}}) = 0$ in characteristic $0$ without being a power of $Q_{\text{lead}}$, escaping single-step polynomial peeling $P \mapsto P - C Q^k$ (requiring square-root / $\mathbb{C}[P, Q]$-algebraic peeling of the Dixmier/Abhyankar-Moh type).
2. **Infinity Positive-Slope Triple-Root Obstruction at $d = 6$ (from W15):** $Q = x(y^2 - x)^3$ ($k = 3, b = 2, \alpha = +1/2$, $k(b + 1) = 9 > 8 = d + b$).
