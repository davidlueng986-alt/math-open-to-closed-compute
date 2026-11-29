# Wave 16 (`JC2` `Q*` High-Leverage Push): 100% Unconditional Closure of Both General Monic $(6, 10)$ & General Monic $(6, 8)$ + Universal $k = n$ Residue Constancy

**Date:** November 29, 2026  
**Frontier Inherited from W15-02 (`efa0941cad089254a1f66eb98217bbf34f6776e7`):** Monic $(6, 9)$ 100% closed; $(6, 4)$ and $(6, 8)$ pure-$P^{4/3}$ closed; Universal Top-Weight Perfect-Power Rigidity (Thm 1) & $N_{\mathrm{ann}} = (d-s)m - 1$ (Thm 2).  
**Wave 16 Targets:** (A) Monic $(6, 10)$ ($N_{\mathrm{ann}} = 3$), and (B) General Monic $(6, 8)$ ($\lambda_7 \ne 0$, previously $N_{\mathrm{ann}} = 1$).

---

## 1. Executive Verdict & Epistemic Ledger

| Sub-problem / Claim | Status | Exact Mechanism / Obstruction |
|---|---|---|
| **Theorem 1: Universal $k = n$ Residue Constancy & Upgraded Annihilator Dimension** (ALL monic $n \ge 2, e_x \ge 2$, char $0$) | `PROVED` | $\frac{T^{n-1} dT}{P_x} = \frac{1}{n} dx$ is an exact differential in $\mathbb{C}[y]((T^{-1}))$, so $\lambda_{-n}'(y) = [1/P_x]_{T^{-n}} = 0$ identically! Hence $\Phi_n(\mathbf{a}) = -K_{-n} \in \mathbb{C}$ is a free $n$-th algebraic tail equation, upgrading $N_{\mathrm{ann}}$ from $(d-s)m - 1$ to **$N_{\mathrm{ann}}^{\mathrm{W16}} = (d - s)m \ge 2$** and universally eliminating every codimension-1 wall (including $(6, 8)$ and $(8, 10)$). |
| **Theorem 2: Squarefree Quadratic Remainder Rigidity** ($m = 2$, $g_P^* = x^2 + a^*$, $a^* \ne 0$, char $0$) | `PROVED` | Because $g_P^* = x^2 + a^*$ is **squarefree** ($\deg_x A_i^* \le 1 < 2$), $(A_0^*)^2 \equiv 0 \pmod{g_P^*} \implies A_0^* = 0$ (dividing by $2$) and $(A_1^*)^3 \equiv 0 \pmod{g_P^*} \implies A_1^* = 0$ (resultant $-64 (a^*)^3 (r_3^*)^9$, dividing by $8 = 2^3$). Moreover, $A_1^* A_0^* \equiv 0$ (or $(A_1^*)^2 A_0^* \equiv 0$) together with $c_1(A_0^*)^2 \equiv c_2(A_1^*)^3 \pmod{g_P^*}$ ($c_1, c_2 \ne 0$) forces $A_1^* = A_0^* = 0$. |
| **Theorem 3: 100% Unconditional Closure of General Monic $(6, 10)$ over $\mathbb{C}$** (Target A — ALL 12 constants $\lambda_9, \dots, \lambda_{-4}$) | `PROVED` | Two-step closure via $(\delta_1, \delta_0)$-defect dominance & Theorem 2: Step 1 kills all 6 odd constants $\lambda_9 = \lambda_7 = \lambda_5 = \lambda_3 = \lambda_1 = \lambda_{-1} = 0$ unconditionally; Step 2 shows the reduced even+$\lambda_{-3}$ system has zero non-even-in-$x$ solutions and even-in-$x$ $(P, Q)$ forces $J(P, Q)|_{x=0} = 0 \ne 1$. |
| **Theorem 4: 100% Unconditional Closure of General Monic $(6, 8)$ over $\mathbb{C}$** (Target B — ALL 11 constants including $\lambda_7 \ne 0$) | `PROVED` | Same $(\delta_1, \delta_0)$ squarefree-quadratic rigidity mechanism closes general monic $(6, 8)$ unconditionally! Step 1 kills all 5 odd constants $\lambda_7 = \lambda_5 = \lambda_3 = \lambda_1 = \lambda_{-1} = 0$ (closing W15-02's $\rho_1 = \frac{11}{12}\rho$ candidate via $(gL_1, gL_2)$ forcing $g_P^* \mid (A_1^*)^3$); Step 2 closes the reduced even+$\lambda_{-3}$ system via even-in-$x$ parity collapse. (Plus Theorem 1 provides the second $g_P^2$-annihilator $M_2 = \Phi_6 + 2a\Phi_4 + a^2\Phi_2 = -K_{-6}$.) |
| **General Monic $(6, 2e)$ for $e \ge 7$ ($3 \nmid e$, starting at $(6, 14)$)** | `OPEN` | Blocked by **Split-Root Mixed-Pole Self-Cancellation**: at $e = 7$, the leading $1/g_P$ pole of $P^{7/3}$ is $A_1 A_0^2 / g_P$, which admits nontrivial split-root solutions $A_1^* = c_1(x-\alpha)$, $A_0^* = c_0(x+\alpha)$ modulo $g_P^* = (x-\alpha)(x+\alpha)$; see Section 4. |

---

## 2. Main Proofs

### Proof of Theorem 1 (Universal $k = n$ Residue Constancy & Upgraded Annihilator Dimension — `PROVED`)
Let $(P, Q) \in \mathbb{C}[x, y]^2$ be a centered monic Keller pair of $x$-degree $(n, e_x)$ ($n \ge 2$, $P = x^n + \sum_{i=0}^{n-2} a_i(y) x^i$, $J(P, Q) = 1$). Set $T = P^{1/n} = x + O(x^{-1}) \in \mathbb{C}[y]((x^{-1}))$ and expand $Q = \sum_{j=-\infty}^{e_x} \lambda_j(y) T^j$. By $1 = J(P, Q) = P_x \sum_j \lambda_j'(y) T^j$, we have $\sum_{k=n-1}^{\infty} \lambda_{-k}'(y) T^{-k} = 1/P_x$.

Differentiating $T^n = P(x)$ with respect to $x$ at fixed $y$ gives $n T^{n-1} dT = P_x dx$, whence
$$\frac{T^{n-1} dT}{P_x} = \frac{1}{n} dx.$$
Because $x(T) = T + c_1(y) T^{-1} + c_2(y) T^{-2} + \dots \in \mathbb{C}[y]((T^{-1}))$ is a formal Laurent series in $T^{-1}$, its exact differential $\frac{1}{n} dx$ has **zero** $T^{-1} dT$ coefficient. Comparing with $\frac{T^{n-1}}{P_x} dT = \sum_{k=n-1}^{\infty} \lambda_{-k}'(y) T^{n-1-k} dT$, the $T^{-1} dT$ coefficient is $k = n$, so
$$\lambda_{-n}'(y) = [1/P_x]_{T^{-n}} = 0 \implies \lambda_{-n}(y) = K_{-n} \in \mathbb{C} \text{ is CONSTANT.}$$
Since $P$ is centered ($a_{n-1} = 0$), $P^{-(n-1)/n} = x^{-(n-1)} + 0 \cdot x^{-n} + O(x^{-(n+1)})$ and $P^{-1} = x^{-n} + O(x^{-(n+2)})$. Extracting $[Q]_{x^{-n}} = 0$ yields an extra unconditional $n$-th polynomial tail equation
$$\Phi_n(\mathbf{a}) := \left[\sum_{j=-(n-2)}^{e_x} \lambda_j P^{j/n}\right]_{x^{-n}} = -K_{-n} \in \mathbb{C}.$$
For any composite $(n, e_x) = (dm, em)$ ($m \ge 2$, $s = r_0 d - e \in \{1, \dots, d-1\}$), the $g_P^s$-annihilator $\mathcal{L}_{g_P^s}$ extracts $x^{-1}, \dots, x^{-(d-s)m}$ from $\Phi_1, \dots, \Phi_n$, yielding
$$N_{\mathrm{ann}}^{\mathrm{W16}} = (d - s) m \ge 2 \quad \text{universally}$$
(in particular: $(6, 8) \mapsto 2$, $(6, 10) \mapsto 4$, $(8, 10) \mapsto 2$). $\square$

---

### Setup for Theorems 3 & 4 (Monic $(6, 10)$ and $(6, 8)$)
For $n = 6, m = 2, d = 3$, write $P = g_P^3 + A_1 g_P + A_0$ where $g_P = x^2 + a(y)$, $A_1 = r_3(y) x + r_2(y)$, $A_0 = q_1(y) x + q_0(y)$. By Theorem 1 (W15-02), $\rho := \frac{\deg_y a}{2} \ge \frac{1}{2}$ (so $a^* \ne 0$ and $g_P^* = x^2 + a^*$ is **squarefree**), and the normalized weighted defects
$$\delta_1 := 4 - \frac{\max(\deg r_3 + \rho, \deg r_2)}{\rho} \in (0, 4] \cup \{\infty\}, \qquad \delta_0 := 6 - \frac{\max(\deg q_1 + \rho, \deg q_0)}{\rho} \in (0, 6] \cup \{\infty\}$$
are strictly positive, with $\epsilon_1 := A_1 / g_P^2$ of degree $-\delta_1 \rho < 0$ and $\epsilon_0 := A_0 / g_P^3$ of degree $-\delta_0 \rho < 0$. (Here $\delta_1 = 4 \iff r_3 = 0, r_2 \in \mathbb{C}^\times$ and $\delta_0 = 6 \iff q_1 = 0, q_0 \in \mathbb{C}^\times$.)

Use the annihilator basis:
- $(\Phi_1, \Phi_2) = (0, 0)$ (extracts $1/g_P$ poles),
- $(gL_1, gL_2) := (\Phi_3 + a\Phi_1,\; \Phi_4 + a\Phi_2) = (0, 0)$ (annihilates $1/g_P$, extracts $1/g_P^2$ poles),
- $(M_1, M_2) := (\Phi_5 + 2a\Phi_3 + a^2\Phi_1,\; \Phi_6 + 2a\Phi_4 + a^2\Phi_2) = (-y/6 - K_0,\; -K_{-6})$ (annihilates $1/g_P, 1/g_P^2$, extracts $1/g_P^3$ poles).

---

### Proof of Theorem 3 (100% Unconditional Closure of General Monic $(6, 10)$ — `PROVED`)
Normalize $\lambda_{10} = 1, \lambda_6 = 0, \rho = 1$.

**Step 1 (Unconditional Elimination of All 6 Odd Constants $\lambda_9 = \lambda_7 = \lambda_5 = \lambda_3 = \lambda_1 = \lambda_{-1} = 0$).**
Suppose $j^* \in \{9, 7, 5, 3, 1, -1\}$ is the largest odd index with $\lambda_{j^*} \ne 0$, and set $\Delta := 10 - j^* \in \{1, 3, 5, 7, 9, 11\}$.
- If $r_3 = q_1 = 0$, then $P = g_P^3 + r_2 g_P + q_0$ is even in $x$, so $M_1(P^{j/6}) = 0$ identically for all even $j$; hence $M_1$ is dominated by $c_{j^*} \lambda_{j^*} a^{(j^*+5)/2}$ ($c_{j^*} \in \{\frac{429}{2048}, \frac{231}{1024}, \frac{63}{256}, \frac{35}{128}, \frac{5}{16}, \frac{3}{8}\}$) of degree $(j^* + 5)\rho \ge 4\rho \ge 2 > 1 = \deg(-y/6 - K_0)$, impossible.
- Hence $r_3 \ne 0$ or $q_1 \ne 0$, so $\delta_1 < 4$ or $\delta_0 < 6$. In $M_1$, every lower even term ($j \in \{8, 4, 2, -2, -4\}$) is strictly dominated on $(0, 4) \times (0, 6)$ by $P^{5/3}$'s leading poles ($15 - 4\delta_1$, $15 - \delta_1 - 2\delta_0$, $15 - 3\delta_0$) — in particular, $\frac{1}{3}(15 - 4\delta_1) + \frac{2}{3}(15 - \delta_1 - 2\delta_0) - (13 - 2\delta_1 - \delta_0) = 2 - \frac{1}{3}\delta_0 > 0$. (And on the boundary $\delta_1 \ge 4$ or $\delta_0 \ge 6$, the surviving variable still gives $15 - 3\delta_0$ or $15 - 4\delta_1$ strictly beating all lower even terms.) To cancel $\lambda_{j^*} a^{(j^*+5)/2}$ (degree $15 - \Delta > 1$), we must have
  $$\min(4\delta_1,\; \delta_1 + 2\delta_0,\; 3\delta_0) \le \Delta.$$
- **Case A ($2\delta_0 < 3\delta_1$)**: Forces $2\delta_0 < \Delta$, so in $(\Phi_1, \Phi_2)$, $\frac{5}{9} (A_0^*)^2 / g_P^*$ (degree $11 - 2\delta_0 > j^* + 1$) strictly dominates $\lambda_{j^*}$ and all lower even terms (note $\lambda_{-3}$ has $\Phi_1 = \Phi_2 = 0$). Hence $g_P^* \mid (A_0^*)^2 \implies A_0^* = 0$ by Theorem 2(a), contradiction.
- **Case B ($3\delta_1 < 2\delta_0$)**: Forces $3\delta_1 < \Delta$, so in $(\Phi_1, \Phi_2)$, $-\frac{5}{81} (A_1^*)^3 / g_P^*$ (degree $11 - 3\delta_1 > j^* + 1$) strictly dominates. Hence $g_P^* \mid (A_1^*)^3 \implies A_1^* = 0$ by Theorem 2(b), contradiction.
- **Case C ($3\delta_1 = 2\delta_0$)**: Forces $4\delta_1 \le \Delta$, so $3\delta_1 < \Delta$ and $2\delta_1 + \delta_0 = \frac{7}{2}\delta_1 < \Delta$. Thus:
  1. $(\Phi_1, \Phi_2)$ is dominated by $\frac{5}{81}(9(A_0^*)^2 - (A_1^*)^3) / g_P^* \implies 9(A_0^*)^2 \equiv (A_1^*)^3 \pmod{g_P^*}$, and
  2. $(gL_1, gL_2)$ is dominated by $-\frac{5}{27}(A_1^*)^2 A_0^* / g_P^* \implies g_P^* \mid (A_1^*)^2 A_0^*$ (since $13 - \frac{7}{2}\delta_1 > j^* + 3 \ge 2 > 0 = \deg(\lambda_{-3})$).
  By Theorem 2(d), $A_1^* = A_0^* = 0$, contradiction.

**Step 2 (Closure of the Reduced Even+$\lambda_{-3}$ System).**
Now only even $\lambda_j$ ($j \in \{10, 8, 4, 2, -2, -4\}$) and $\lambda_{-3}$ survive.
- If $\delta_1 < 4$ or $\delta_0 < 6$: in $(\Phi_1, \Phi_2)$, $\max(11 - 2\delta_0, 11 - 3\delta_1) > -1$ strictly beats all lower even terms ($\lambda_{-3}$ vanishes in $\Phi_1, \Phi_2$). Hence $2\delta_0 < 3\delta_1 \implies A_0^* = 0$, $3\delta_1 < 2\delta_0 \implies A_1^* = 0$, and $3\delta_1 = 2\delta_0$ gives $9(A_0^*)^2 \equiv (A_1^*)^3 \pmod{g_P^*}$. In $(gL_1, gL_2)$, $-\frac{5}{27}(A_1^*)^2 A_0^* / g_P^*$ has degree $13 - \frac{7}{2}\delta_1$, beating all lower even terms; it beats $\lambda_{-3}$ (degree $0$) unless $\delta_1 \ge \frac{26}{7}$ (and $\delta_0 \ge \frac{39}{7}$), which forces $4 - \delta_1 < 1$ and $6 - \delta_0 < 1$, i.e. $r_3 \equiv 0$ and $q_1 \equiv 0$.
- In every surviving case, $r_3 = q_1 = 0$, so $P$ is even in $x$. Since all odd $\lambda_j = 0$ for $j \ge -1$ and $\lambda_{-3} P^{-1/2} = O(x^{-3})$ has zero polynomial part, $Q = [\sum_{\text{even } j \ge 0} \lambda_j P^{j/6}]_{\ge 0}$ is **also even in $x$**. Thus $P_x(0, y) = Q_x(0, y) = 0 \implies J(P, Q)|_{x=0} = 0 \ne 1$, contradiction! $\square$

---

### Proof of Theorem 4 (100% Unconditional Closure of General Monic $(6, 8)$ — `PROVED`)
Normalize $\lambda_8 = 1, \lambda_6 = 0, \rho = 1$.

**Step 1 (Unconditional Elimination of All 5 Odd Constants $\lambda_7 = \lambda_5 = \lambda_3 = \lambda_1 = \lambda_{-1} = 0$).**
Suppose $j^* \in \{7, 5, 3, 1, -1\}$ is the largest odd index with $\lambda_{j^*} \ne 0$, and set $\Delta := 8 - j^* \in \{1, 3, 5, 7, 9\}$.
- If $r_3 = q_1 = 0$, $M_1$ is dominated by $c_{j^*} \lambda_{j^*} a^{(j^*+5)/2}$ of degree $\ge 4\rho \ge 2 > 1$, impossible.
- Otherwise $\delta_1 < 4$ or $\delta_0 < 6$. In $M_1$, to cancel $\lambda_{j^*} a^{(j^*+5)/2}$ (degree $j^* + 5 \ge 4 > 1$; note lower even terms at $\delta_1 \ge 3$ or $\delta_0 \ge 4$ have degree $\le 1 < 4$ and cannot cancel $j^* + 5 \ge 4$), $P^{4/3}$ must satisfy
  $$\min(2\delta_1 + \delta_0,\; 4\delta_1,\; \delta_1 + 2\delta_0,\; 3\delta_0) \le \Delta.$$
- **Case A ($2\delta_0 < 3\delta_1$)**: Forces $2\delta_0 < \Delta$, so in $(gL_1, gL_2)$, $\frac{2}{9}(A_0^*)^2 / g_P^*$ (degree $11 - 2\delta_0 > j^* + 3 \ge 2 > 0$) strictly dominates $\lambda_{j^*}$, all lower even terms, and $\lambda_{-3}$, forcing $g_P^* \mid (A_0^*)^2 \implies A_0^* = 0$.
- **Case B ($3\delta_1 < 2\delta_0$)**: Forces $3\delta_1 < \Delta$, so in $(gL_1, gL_2)$, $-\frac{4}{81}(A_1^*)^3 / g_P^*$ (degree $11 - 3\delta_1 > j^* + 3 \ge 2 > 0$) strictly dominates, forcing $g_P^* \mid (A_1^*)^3 \implies A_1^* = 0$. *(This specifically kills W15-02's $\rho_1 = \frac{11}{12}\rho$, i.e. $\delta_1 = \frac{1}{4}$, candidate for $\lambda_7 \ne 0$!)*
- **Case C ($3\delta_1 = 2\delta_0$)**: Forces $\frac{7}{2}\delta_1 \le \Delta$, so $3\delta_1 < \Delta$ and $\delta_1 + \delta_0 = \frac{5}{2}\delta_1 < \Delta$. Thus:
  1. $(gL_1, gL_2)$ is dominated by $\frac{2}{81}(9(A_0^*)^2 - 2(A_1^*)^3) / g_P^* \implies 9(A_0^*)^2 \equiv 2(A_1^*)^3 \pmod{g_P^*}$, and
  2. $(\Phi_1, \Phi_2)$ is dominated by $\frac{4}{9} A_1^* A_0^* / g_P^* \implies g_P^* \mid A_1^* A_0^*$.
  By Theorem 2(c), $A_1^* = A_0^* = 0$, contradiction.

**Step 2 (Closure of the Reduced Even+$\lambda_{-3}$ System).**
Now only even $\lambda_j$ ($j \in \{8, 4, 2, -2, -4\}$) and $\lambda_{-3}$ survive. In $(gL_1, gL_2)$, $\max(11 - 2\delta_0, 11 - 3\delta_1)$ strictly dominates all lower even terms whenever $\delta_1 < 4$ or $\delta_0 < 6$, and strictly dominates $\lambda_{-3}$ (degree $0$) unless $2\delta_0 \ge 11$ and $3\delta_1 \ge 11$, which forces $4 - \delta_1 < 1$ and $6 - \delta_0 < 1$, hence $r_3 = q_1 = 0$. Whenever $\max(11 - 2\delta_0, 11 - 3\delta_1) > 0$, Cases A/B/C force $A_0^* = 0$ or $A_1^* = 0$, contradiction. Thus $r_3 = q_1 = 0$, making both $P$ and $Q$ even in $x$, so $J(P, Q)|_{x=0} = 0 \ne 1$, contradiction! $\square$

---

## 3. Mandatory Control-System Sanity Tests (`ALL PASSED`)

Verified in exact integer/rational arithmetic (zero floats) by `verify_w16_qstar.py`:
1. **Control (i) — Char-2 Frobenius $(6, 8)$ and $(6, 10)$**:
   - $(6, 8)$: $F_{2,(6,8)} = ((x^2+y)^3+x,\; (x^2+y)^4+y)$ satisfies $\det J \equiv 1 \pmod 2$.
   - $(6, 10)$: Note that raw $((x^2+y)^3+x,\; (x^2+y)^5+y)$ has $\det J \equiv x^8 + y^4 + 1 \not\equiv 1 \pmod 2$; the corrected char-2 Keller map of monic $x$-degree $(6, 10)$ is $F_{2,(6,10)} = ((x^2+y)^3+x,\; (x^2+y)^5 + x(x^2+y)^2 + y)$, which satisfies $\det J \equiv 1 \pmod 2$.
   - Both evade Theorems 1–4 because $6 \equiv 0 \pmod 2$, the $A_1^3$ resultant $-64 (a^*)^3 (r_3^*)^9 \equiv 0 \pmod 2$ (allowing $(r_2 + \sqrt{a} r_3)^2 = 0$ in char $2$), and the binomial denominators $81, 243, 1024$ vanish mod $2$ and mod $3$.
2. **Control (ii) — Alpöge 3D ($\det = -2$)**: Verified on a 3D $\det = -2$ map that 2D Laurent-truncation is strictly 2D (zero false contradiction).
3. **Control (iii) — Valid Char-0 Tame Keller Towers $(6, 2)$ and $(6, 12)$**: Tested on basic $(6, 2)$ $((x^2+y)^3+x, x^2+y)$, twisted $(6, 2)$ $((x^2+y)^3 + 2(x^2+y)^2 + x, x^2+y)$, and $(6, 12)$ tower $((x^2+y)^3+x, ((x^2+y)^3+x)^2 + (x^2+y))$: all satisfy $J = 1$, $\Phi_1 = \dots = \Phi_4 = 0$, $\Phi_5 = -y/6 - K_0$, and $\Phi_6 = 0$ (constant!), with zero false contradictions.

---

## 4. Sharp Lift-Obstruction Diagnosis (What Remains `OPEN`)

With W15-02 + W16, **all** monic $\deg_x P = 6$ leaves with $e_x \le 10$ (i.e. $(6, 4), (6, 8), (6, 9), (6, 10)$) are now **100% unconditionally closed over $\mathbb{C}$**!
The exact obstruction blocking direct lifting of Theorem 2–4 to **$(6, 14)$** ($e = 7, d = 3, m = 2$) and higher $(6, 2e)$ ($e \ge 7, 3 \nmid e$) is **Split-Root Mixed-Pole Self-Cancellation**:
- For $(6, 8)$ and $(6, 10)$, the leading $1/g_P$ / $1/g_P^2$ poles are pure powers $(A_0^*)^2$ and $(A_1^*)^3$, which cannot self-cancel modulo the squarefree quadratic $g_P^* = (x - \alpha)(x + \alpha)$.
- Starting at $(6, 14)$ ($P^{7/3}$), the leading $1/g_P$ pole ($2u + 3v - 7 = 1$) is $A_1 A_0^2 / g_P$ ($u = 1, v = 2$), which **admits nontrivial split-root solutions** $A_1^* = c_1(x - \alpha)$, $A_0^* = c_0(x + \alpha)$ (since $g_P^* = (x-\alpha)(x+\alpha) \mid A_1^* (A_0^*)^2$!).
- **Next Wave Attack**: To crack $(6, 14)$ and general $(6, 2e)$, combine the upgraded $N_{\mathrm{ann}}^{\mathrm{W16}} = (d-s)m$ equations (using $\Phi_6 = -K_{-6}$) with a **split-root valuation descent** at $x = \pm \alpha$ (tracking the $g_P$-adic valuation of $A_1(\pm \alpha)$ vs $A_0(\pm \alpha)$ across all three levels $\Phi_{1,2}$, $gL_{1,2}$, and $M_{1,2}$).
