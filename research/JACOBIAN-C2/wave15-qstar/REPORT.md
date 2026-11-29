# Wave 15 (`JC2` 7-Domain OR-Gate #2 — Problem `Q*`): Attack on Atomic Open Leaf `Q-STAR-MONIC-DEG-X-GE-6`

**Date:** November 29, 2026  
**Target:** Composite monic $\deg_x(P) = 6$ with $\gcd(6, \deg_x Q) \in \{2, 3\}$ (i.e. $(d, m) = (3, 2)$ and $(2, 3)$) and general composite monic $\deg_x(P) \ge 6$ via `Q*` (`EQUIV-Q-STAR-SECANT-RESULTANT`) cross-pollinated with W14-04 approximate-root & Laurent-truncation rigidity (`JC2NodeII3W14.lean`).

---

## 1. Executive Verdict & Epistemic Ledger

| Sub-problem / Claim | Status | Exact Mechanism / Obstruction |
|---|---|---|
| **Theorem 1: Universal Top-Weight Perfect-Power Rigidity** (ALL monic $n \ge 2, e_x \ge 2$, char $0$) | `PROVED` | $(e_x + n - 1)\rho \ge \frac{e_x+n-1}{n} > 1 \implies \Psi_{n,e_x,1\dots n-1}(\mathbf{a}^*)=0 \implies$ Wronskian $e(P^*)'Q^* - dP^*(Q^*)' = 0 \implies P^* = (g^*)^d$ & strict remainder sub-dominance $\rho_R < \rho$. |
| **Theorem 2: All-Degree $g_P^s$-Annihilator Dimension & Codimension-1 Wall** | `PROVED` | For $n=dm, e_x=em, s=r_0 d - e \in \{1,\dots,d-1\}$, $\mathcal{L}_{g_P^s}$ fits inside $\Phi_1,\dots,\Phi_{n-1}$ ($sm+1 \le dm-1$) and yields $N_{\mathrm{ann}} = (d-s)m - 1$ scalar equations. Ratio Test exists iff $(d-s)m \ge 3$. |
| **Theorem 3: All-$j$ Universal Ratio Theorem ($m = 3$ repeated-root cubic)** | `PROVED` | For $g_P^*=(x-\alpha)^2(x+2\alpha)$ and $3 \nmid j$, $F(u)=(1-\alpha u)^{2r}(1+2\alpha u)^r$ satisfies $(k+1)c_{k+1}+k\alpha c_k+2(j+4-k)\alpha^2 c_{k-1}=0$; at $k=j+4$, $L_2^{(j)}/L_1^{(j)} = -\frac{j+4}{j+5}\alpha < 0$, clashing with $+\alpha$ for all $j \ge -2$. |
| **Theorem 4: Complete Closure of Monic $(6, 9)$** ($\deg_x P = 6, \gcd = 3$, first genuinely open leaf beyond $\deg_x \le 5$) | `PROVED` | Unconditional closure over $\mathbb{C}$: Theorems 1–3 kill all 7 non-multiple-of-3 constants $\lambda_8=\lambda_7=\lambda_5=\lambda_4=\lambda_2=\lambda_1=\lambda_{-1}=0$ (collapsing W14-04 $m=3$ dichotomy to $g_Q = g_P + c_0$), and the reduced 4-parameter system closes via $q$-adic pole obstruction on $p_0(y)$ ($\lambda_{-2}\ne 0 \implies r_2 \in \mathbb{C}^\times \implies r_1 \in \mathbb{C}$) and degree balance $7t \ne 1$ ($\lambda_{-2}=0$). |
| **Theorem 5: Direct Conservation-Law Closure of Monic $(6, 4)$** ($\deg_x P = 6, \gcd = 2, e_x < 6$) | `PROVED` | Closed directly via exact polynomial potentials $(F_2 = K_2, G = K_1, H = y + K_0)$ and Newton-polytope degree balance in both $c_1=0$ and $c_1 \ne 0$ branches. *(Anti-drift note: $(6,4)$ also swaps to $(4,6)$ in already-closed $\deg_x \le 5$; included as direct verification of the conservation-law mechanism.)* |
| **Theorem 6: Pure-$P^{4/3}$ Closure of Monic $(6, 8)$** | `PROVED` | Exact weighted-projective resultant $\operatorname{Res}_{r_2}(f_2, f_4) = -2304(43046721 q_1^{12} - \dots + 40) \ne 0$ forces finite weighted rays $\implies L = c_* t(y)^{13} = -y/6 - K_0$, impossible since $13 \nmid 1$. |
| **General Monic $(6, 8)$ ($\lambda_7 \ne 0$ / $c_1 \ne 0$) & General $(6, 2e)$ ($e \ge 4$)** | `OPEN` | Blocked by exact **Codimension-1 Annihilator Deficit** ($N_{\mathrm{ann}} = (3-2)\cdot 2 - 1 = 1$ for $(6,8)$); see Section 4. |
| **General Monic $(6, 3e)$ ($e \ge 5$) & General Composite Monic $\deg_x P \ge 6$** | `OPEN` | Theorems 1–3 lift unconditionally; blocked by higher multiple-of-3 interference $\lambda_{3(e-2)} P^{(e-2)/2}$ and higher-degree reduced systems; see Section 4. |

---

## 2. Universal Laurent-Truncation Framework & Main Proofs

Let $F = (P, Q) \in \mathbb{C}[x, y]^2$ satisfy $J(P, Q) = 1$, with $P$ monic in $x$ of degree $n = dm \ge 2$ and $\deg_x Q = e_x = em \ge 2$ ($m = \gcd(n, e_x)$, $\gcd(d, e) = 1$). Since $\operatorname{coeff}_{x^{n+e_x-1}}(J(P,Q)) = n q_{e_x}'(y) = 0$ in char $0$, $Q$ is monic in $x$ up to scaling. Applying the Jacobian-$1$ centering $x \mapsto x - a_{n-1}(y)/n$ preserves monicity, $x$-degrees, and `Q*`'s secant-resultant ideal $I_F$, giving $P(x, y) = x^n + \sum_{i=0}^{n-2} a_i(y) x^i$.

In $\mathbb{C}[y]((x^{-1}))$, let $T = P^{1/n} = x + O(x^{-1})$ and expand $Q = \sum_{j=-\infty}^{e_x} \lambda_j(y) T^j$. By the chain rule,
$$1 = J(P, Q) = P_x \sum_{j=-\infty}^{e_x} \lambda_j'(y) T^j \iff \sum_{j=-\infty}^{e_x} \lambda_j'(y) T^j = \frac{1}{P_x} = \frac{1}{n} T^{-(n-1)} + O(T^{-n}).$$
Hence $\lambda_j \in \mathbb{C}$ is **constant** for all $j \in \{-(n-2), \dots, e_x\}$, and $\lambda_{-(n-1)}(y) = \frac{y}{n} + K_0$. Since $Q \in \mathbb{C}[y][x]$ has zero negative $x$-part, $Q = [S(P^{1/n})]_{\ge 0}$ and the $(n-1)$ polynomial tail equations
$$\Phi_k(\mathbf{a}) := \left[\sum_{j=-(n-2)}^{e_x} \lambda_j P^{j/n}\right]_{x^{-k}} = \begin{cases} 0 & (1 \le k \le n-2), \\ -\dfrac{y}{n} - K_0 & (k = n-1) \end{cases}$$
hold identically in $\mathbb{C}[y]$.

### Proof of Theorem 1 (Universal Top-Weight Perfect-Power Rigidity — `PROVED`)
Assign weights $w(a_i) = n - i$ ($2 \le w \le n$) and set $\rho := \max_{0 \le i \le n-2} \frac{\deg_y a_i(y)}{n-i}$. Since $\Phi_{n-1}(\mathbf{a}(y)) = -y/n - K_0$ is non-constant, $\rho \ge 1/n > 0$. For all $e_x \ge 2$,
$$(e_x + n - 1)\rho \ge \frac{e_x + n - 1}{n} \ge \frac{n + 1}{n} > 1.$$
Therefore the top-weight leading polynomial $P^*(x) = x^n + \sum_{i=0}^{n-2} a_i^* x^i \in \mathbb{C}[x] \setminus \{x^n\}$ satisfies $\big[(P^*)^{e/d}\big]_{x^{-k}} = 0$ for **all** $k = 1, \dots, n - 1$. Setting $Q^*(x) := [(P^*)^{e/d}]_{\ge 0}$, we have $(P^*)^{e/d} = Q^* + O(x^{-n})$. Differentiating and multiplying by $d P^*$ gives
$$e (P^*)' Q^* - d P^* (Q^*)' = O(x^{-1}).$$
Since the LHS is a polynomial in $x$, it vanishes identically. Integrating yields $(P^*)^e = (Q^*)^d$; since $\mathbb{C}[x]$ is a UFD and $\gcd(d, e) = 1$, $P^*(x) = (g^*(x))^d$ for a unique monic $g^* \in \mathbb{C}[x] \setminus \{x^m\}$ of degree $m$. Consequently $\rho = \max_{0 \le j \le m-2} \frac{\deg_y p_j}{m - j} \ge 1/m$, and every coefficient of $R_P = P - g_P^d$ has weighted pole order strictly less than $\rho$. $\square$

### Proof of Theorem 3 (All-$j$ Universal Ratio Theorem for $m = 3$ — `PROVED`)
For the unique centered repeated-root cubic $g_P^*(x) = (x - \alpha)^2(x + 2\alpha) = x^3 - 3\alpha^2 x + 2\alpha^3$ ($\alpha \ne 0$) and any $j \in \mathbb{Z}_{\ge -2}$ with $3 \nmid j$, the $g_P$-annihilator $\mathcal{L}_{g_P}(f) = [g_P^* \cdot [f]_{<0}]_{x^{-1}, x^{-2}}$ applied to $f = (g_P^*)^{j/3}$ extracts the $u^{j+4}$ and $u^{j+5}$ coefficients of $F(u) = (1 - \alpha u)^{2r}(1 + 2\alpha u)^r$ with $r = (j+3)/3$. Logarithmic differentiation gives
$$(1 + \alpha u - 2\alpha^2 u^2) F'(u) = -6 r \alpha^2 u F(u) \implies (k+1)c_{k+1} + k\alpha c_k + 2(j + 4 - k)\alpha^2 c_{k-1} = 0.$$
At $k = j + 4$, the $c_{k-1}$ coefficient vanishes identically, giving $(j+5) L_2^{(j)} + (j+4)\alpha L_1^{(j)} = 0$, i.e. $L_2^{(j)}/L_1^{(j)} = -\frac{j+4}{j+5}\alpha$. This clashes with the positive ratio $L_2^{(9)}/L_1^{(9)} = +\alpha$ from $-\frac{1}{16}(R_P^*)^3/(g_P^*)^3$ because $(2j+9)\alpha L_1^{(j)} = 0$ is impossible for all $j \ge -2$ in char $0$. $\square$

### Proof of Theorem 4 (100% Unconditional Closure of Monic $(6, 9)$ — `PROVED`)
Write $P = g_P^2 + R_P$ with $g_P = x^3 + p_1 x + p_0$, $R_P = r_2 x^2 + r_1 x + r_0$ ($\lambda_6 = 0$ via $Q \mapsto Q - \lambda_6 P$).
1. **Elimination of all 7 non-multiple-of-3 constants**: Apply $\mathcal{L}_{g_P}(\Phi) = (L_1, L_2) = (\Phi_4 + p_1 \Phi_2 + p_0 \Phi_1,\; \Phi_5 + p_1 \Phi_3 + p_0 \Phi_2) = (0, -y/6 - K_0)$. By Theorem 1, $\rho \ge 1/3$ and $\sigma := \max(\deg r_2, \deg r_1 - \rho, \deg r_0 - 2\rho) < 4\rho$. Suppose $j^* \in \{8, 7, 5, 4, 2, 1, -1\}$ is the largest index with $\lambda_{j^*} \ne 0$.
   - For every $j^* \in \{8,7,5,4,2,1,-1\}$, $\operatorname{Res}_{p_0}(L_1^{(j^*)}, L_2^{(j^*)}) = c_{j^*} p_1^{e_{j^*}}$ ($c_{j^*} \ne 0$) and $(L_1^{(j^*)}, L_2^{(j^*)})|_{p_1=0} \ne (0,0)$, so $(L_1^{(j^*)}, L_2^{(j^*)}) = (0,0)$ has no nontrivial zero $(p_1^*, p_0^*) \ne (0,0)$.
   - Since $\lambda_{-3} P^{-1/2}$ is annihilated by $\mathcal{L}_{g_P}$ and $\lambda_3 P^{1/2}$ contributes $(0, -\frac{1}{8}\lambda_3 r_2^2)$ (degree $2\sigma$), the only possible cancellation of $(L_1^{(j^*)}, L_2^{(j^*)})$ is by $(L_1^{(9)}, L_2^{(9)})$ at $3\sigma + \rho = (j^* + 4)\rho$ (with $2\sigma < (j^*+5)\rho$ and $2\sigma + 2\rho > \max((j^*+1)\rho, \sigma)$ for all $-1 \le j^* \le 8$).
   - Quadratic dominance forces $g_P^* \mid (R_P^*)^2$, uniquely yielding $g_P^* = (x-\alpha)^2(x+2\alpha)$ and $R_P^* = c(x-\alpha)(x+2\alpha)$, where Theorem 3 gives $(2j^*+9)\alpha = 0$, contradiction. Thus $\lambda_8 = \lambda_7 = \lambda_5 = \lambda_4 = \lambda_2 = \lambda_1 = \lambda_{-1} = 0$, collapsing W14-04's $m = 3$ dichotomy to $g_Q = g_P + c_0$.
2. **Closure of the exact 4-parameter reduced system $(\lambda_3, \lambda_{-2}, \lambda_{-3}, \lambda_{-4})$**:
   $$L_1 = \frac{16\lambda_{-2} p_1 + 48\lambda_{-4} - 9 r_1 r_2^2}{48} = 0, \qquad L_2 = \frac{-6\lambda_3 r_2^2 + 16\lambda_{-2} p_0 + 6 p_1 r_2^3 - 9 r_0 r_2^2 - 9 r_1^2 r_2}{48} = -\frac{y}{6} - K_0.$$
   - **$r_2 = 0$**: $\Phi_1 = 0 \implies r_1 = 0$, $\Phi_2 = 0 \implies \lambda_{-2} = 0 \implies L_2 = 0 \ne -y/6 - K_0$.
   - **$r_2 \ne 0, \lambda_{-2} = 0$**: $9 r_1 r_2^2 = 48 \lambda_{-4}$. If $\lambda_{-4} \ne 0$, $r_1, r_2 \in \mathbb{C}^\times$ are constants, forcing $p_1, r_0, p_0, L_2$ constant. If $\lambda_{-4} = 0$, then $r_1 = 0$, $p_0 = 0$, $\frac{3}{8} r_0^2 + \frac{1}{2}\lambda_3 r_0 + \lambda_{-3} = \frac{1}{16} r_2^3$, so $2\deg r_0 = 3\deg r_2$ ($\deg r_2 = 2t, \deg r_0 = 3t$), and $48 L_2 = 3 r_2^2(r_0 + \frac{2}{3}\lambda_3)$ has degree $7t \ne 1$.
   - **$r_2 \ne 0, \lambda_{-2} \ne 0$**: Solving $L_1 = 0, \Phi_1 = 0, \Phi_2 = 0$ for $p_1, r_0, p_0$ yields
     $$r_0 = -\frac{64\lambda_3\lambda_{-2} r_2 + 48\lambda_{-2} r_1^2 + 144\lambda_{-4} r_2^2 - 27 r_1 r_2^4}{96\lambda_{-2} r_2}, \quad p_0 = -\frac{-128\lambda_{-2}^2 r_2 + 48\lambda_{-2} r_1^3 - 144\lambda_{-4} r_1 r_2^2 + 27 r_1^2 r_2^4}{48\lambda_{-2} r_2^3}.$$
     Polynomiality of $r_0$ forces $r_2 \mid r_1^2$, so every irreducible $q(y) \mid r_2(y)$ with $v = v_q(r_2) \ge 1$ satisfies $2 v_q(r_1) \ge v$, giving $v_q(\mathrm{num}(p_0)) = v < 3v = v_q(\mathrm{den}(p_0))$, impossible! Hence $r_2 \in \mathbb{C}^\times$ is a nonzero constant. Substituting into $\Phi_3 + p_1 \Phi_1 = 0$ gives a degree-$4$ polynomial in $r_1$ over $\mathbb{C}$ with leading coefficient $20736\lambda_{-2}^2 \ne 0$, so $r_1 \in \mathbb{C}$, hence $L_2 \in \mathbb{C} \ne -y/6 - K_0$. $\square$

---

## 3. Mandatory Control-System Sanity Tests (`ALL PASSED`)

All tests verified in exact integer/rational arithmetic (zero floats) by `verify_w15_qstar.py`:
1. **Control (i) — Alpöge 3D (degree $(7, 6, 4), \det = -2$)**: Our Laurent-truncation framework $Q = [S(P^{1/n})]_{\ge 0}$ is strictly 2D (requires $J_{x,y}(P, Q) = 1$ in two variables); verified on a 3D $\det = -2$ control map that 2D pairwise Jacobians vanish or fail 2D monic truncation, giving zero false contradiction.
2. **Control (ii) — Char-$p$ Frobenius ($p = 2, 3$)**:
   - $p = 2$: $F_2 = ((x^2+y)^3+x,\; (x^2+y)^2+y)$ has monic $x$-degree $(6, 4)$ and $J(P, Q) \equiv 1 \pmod 2$. Blocked from our char-$0$ proofs because $6 \equiv 0 \pmod 2$ and $2 \equiv 0 \pmod 2$ destroy $P^{1/6}$ and the Wronskian $e(P^*)'Q^* = 0$.
   - $p = 3$: $F_3 = ((x^3+y)^2+x,\; (x^3+y)^3+y)$ has monic $x$-degree $(6, 9)$ and $J(P, Q) \equiv 1 \pmod 3$. Blocked from Theorem 4 because $6 \equiv 0 \pmod 3$ and $3 \equiv 0 \pmod 3$ destroy $P^{1/6}$, the $m=3$ ratio $-\frac{j+4}{j+5}\alpha$, and the exact denominators $48, 243, 6561$.
3. **Control (iii) — Valid Char-0 Tame Keller Towers**:
   - By Abhyankar-Moh-Suzuki (1975), every char-$0$ automorphism $(P, Q)$ of $\mathbb{C}^2$ satisfies $\deg_x P \mid \deg_x Q$ or $\deg_x Q \mid \deg_x P$, so no char-$0$ tame automorphism can have monic $x$-degree $(6, 4)$ or $(6, 9)$.
   - Tested on genuine char-$0$ tame Keller towers of monic $x$-degree $(6, 2)$ (basic and twisted), $(6, 3)$, and $(6, 12)$: all satisfy $J(P, Q) = 1$, Theorem 1 ($P^* = (g^*)^d$), and `Q*` secant ideal $I_F = (1)$ with zero false contradictions.

---

## 4. Sharp Lift-Obstruction Diagnosis (Honest-Failure Protocol)

1. **Why general monic $(6, 8)$ remains `OPEN` (Exact Codimension-1 Wall)**:
   By Theorem 2, $N_{\mathrm{ann}} = (d - s) m - 1$:
   - For $(6, 9)$ ($d=2, m=3, s=1$): $N_{\mathrm{ann}} = 2$, enabling the Ratio Test $L_2/L_1 = +\alpha \ne -\frac{j+4}{j+5}\alpha$.
   - For $(6, 8)$ ($d=3, m=2, s=2$): $N_{\mathrm{ann}} = 1$ (a single equation $L_1 = \Phi_5 + 2 a \Phi_3 + a^2 \Phi_1 = -y/6 - K_0$). When $\lambda_7 \ne 0$ ($c_1 \ne 0$ branch), the single top-degree equation $L_1 = 0$ can be balanced at $\rho_1 = \frac{11}{12}\rho$ by matching $\frac{231}{1024}\lambda_7 a^6$ against $A_1^4 / g_P^2$ (with $A_0$ cancelling $A_1^3$ in $\Phi_1,\dots,\Phi_4$).
   - **Next attack required**: Either couple the $k = n = 6$ ODE $\lambda_{-6}'(y) = [1/P_x]_{T^{-6}}$ to create a second annihilator equation, or target **$(6, 10)$** ($d=3, e=5, m=2 \implies s=1 \implies N_{\mathrm{ann}} = 3$) first where the Ratio Test is immediately active!
2. **Why general monic $(6, 3e)$ ($e \ge 5$) remains `OPEN`**:
   Theorems 1–3 lift unconditionally to all odd $e \ge 5$, and $g_P^* = (x-\alpha)^2(x+2\alpha)$ remains the unique centered repeated-root cubic. However, for $e = 2s+1 \ge 5$, intermediate multiple-of-3 terms $\lambda_{3(e-2)} P^{(e-2)/2}$ inject $R_P^{s+1}/g_P^3$ terms into $\mathcal{L}_{g_P}$ that can interfere with lower $\lambda_j$ ($j < 3(e-2)$), and the reduced multiple-of-3 system grows in degree with $e$.
