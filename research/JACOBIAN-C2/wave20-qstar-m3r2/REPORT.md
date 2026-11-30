# Wave 20 (All-In `Q*` Closure Campaign — Sub-Wall 1: 100% Unconditional Closure of ALL Monic $(6, 3e)$ for ALL Odd $e \ge 3$)

**Date**: November 30, 2026  
**Builds directly on**: W18-01 (`c2095044`) + W19-01 (`research/JACOBIAN-C2/wave19-qstar-reproot/REPORT.md`, commit `5b2590a0`) — zero re-proving of $(6, 9)$, $(6, 15)$, squarefree $g_P^*$, root-splitting, or $s = 0$ carry dominance.

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism / Exact Result |
| :--- | :---: | :--- |
| **Sub-Wall 1: ALL Monic $(6, 3e)$ for ALL Odd $e = 2\ell + 1 \ge 3$** ($m = 3, r = 2$, both squarefree AND repeated-root $g_P^*$) | **`PROVED`** | **100% UNCONDITIONAL FULL CLOSURE** for ALL odd $e \ge 3$ (closing the entire Wave 19 $e \ge 7$ fractional-power window $[(\ell+1)(2T-p+\delta^*),\, (2\ell+4)T-6p]$ with an $\ell$-independent strict margin $> \frac{2}{3}(6p - W_0) > 0$!). |
| **3-Branch Sup-Norm Polynomial Division Operator Bound** ($\|R(F, A_0)\| \le \|F\| + M$, $\|Q(F, A_0)\| \le \|F\| + W_0 - 2p - \delta^*$) | **`PROVED`** | Exact Lagrange interpolation across all 3 split Puiseux branches $\gamma_1, \gamma_2, \gamma_3$ of $g_P(x, y) = 0$ gives $\|B_{k, s}\| \le (k - s) M + s(W_0 - 2p - \delta^*)$ for ALL $k \ge 1, 0 \le s \le \lfloor 2k/3 \rfloor$, unifying Level-1 carry dominance (no Regime A/B split) and Level-2 sup-norm bounding for ALL integer $W_0 = 2T \in [2p, 6p - 1]$ and ANY sign of $\delta^* \in (\frac{W_0 - 3p}{3}, p)$. |
| **Exact Pascal Nonvanishing of Level-2 Fractional-Power Remainders** ($r_2((g_P^*)^{j/3})(y^p, y) \ne 0$ for ALL $j \ge 1, 3 \nmid j$) | **`PROVED`** | Exact closed form $r_2((g_P^*)^{j/3})(y^p, y) = r_1((g_P^*)^{(j+3)/3})(y^p, y) = 3^{j+6} \binom{j/3 + 2}{j + 6} y^{(j+6)p} \ne 0$ in characteristic $0$ (every numerator factor $j + 6 - 3i \equiv j \not\equiv 0 \pmod 3$, formalized in `m3_r2_pascal_factor_nonzero`). |
| **Remaining `Q*` Repeated-Root Strata** ($m = 3, r \ge 3, \gcd(r, e) = 1$; $m \ge 4$ repeated roots & Obstruction II) | **`OPEN`** | **Lift-Obstruction Diagnosis (Section 4)**: Lifting the 3-branch sup-norm operator to $m = 3, r \ge 3$ requires bounding multi-level products $A_{r-k_1} \cdots A_{r-k_t}$ across $r - 1 \ge 2$ coefficient strata $k \in \{2, \dots, r\}$ and controlling the Level-$r$ fractional-power remainder; lifting to $m \ge 4$ faces Obstruction II ($g_P^* = V^k, k \ge 2$) and $a \ge 3$ multi-root splitting trees. |

---

## 2. Wall-Breaking Proof: 3-Branch Sup-Norm Operator & Exact Pascal Lockout

### 2.1 Setup (From Wave 19 Baseline)
Let $(P, Q) \in \mathbb{C}[x, y]^2$ be a Tschirnhausen-normalized monic Keller pair ($[P, Q] = 1$, $[x^5] P = 0$) of degrees $(6, 3e)$ with $m = 3, r = 2$, and odd $e = 2\ell + 1 \ge 3$. Write $P = g_P^2 + A_0$ ($\deg_x g_P = 3$, $[x^2] g_P = 0$, $\deg_x A_0 \le 2$). By W18-01, we may assume $g_P^*$ has a repeated root; up to scaling, $g_P^*(x, y) = (x - y^p)^2(x + 2y^p)$ with $p \in \mathbb{Z}_{\ge 1}$, and $W_0 := W(A_0) = 2T \in \mathbb{Z}$ satisfies $2p \le W_0 < 6p$ with $A_0^*(x, y) = c y^{W_0 - 2p}(x - y^p)(x + 2y^p)$ ($c \ne 0$).

By Wave 19 (`PROVED` unconditionally for all $r, e \ge 2, \gcd(r, e) = 1$), Laurent peeling terminates at a squarefree splitting edge $\delta^* \in (\frac{W_0 - 3p}{3}, p)$ where $g_P(x, y) = 0$ has three distinct Puiseux roots $\gamma_1, \gamma_2, \gamma_3 \in \mathbb{C}((y^{-1/2}))$:
$$\gamma_{1, 2}(y) = y^p + \phi(y) \pm \alpha y^{\delta^*} + o(y^{\delta^*}), \qquad \gamma_3(y) = -2 y^p + o(y^p), \qquad \alpha \ne 0, \quad v(\phi) < p,$$
where $v(\cdot) := \deg_y(\cdot)$ is the standard ultrametric valuation on $\mathbb{C}((y^{-1/2}))$. In particular, $v(\gamma_i) = p$ for $i \in \{1, 2, 3\}$, $v(\gamma_1 - \gamma_2) = \delta^* < p$, and $v(\gamma_1 - \gamma_3) = v(\gamma_2 - \gamma_3) = p$, so:
$$v(g_P'(\gamma_1)) = v(g_P'(\gamma_2)) = p + \delta^* < 2p = v(g_P'(\gamma_3)).$$

### 2.2 The 3-Branch Sup-Norm Operator Lemma (`PROVED`)
For any polynomial $F(x) = f_2 x^2 + f_1 x + f_0 \in \mathbb{C}((y^{-1/2}))[x]$ of degree $\le 2$, define its **3-branch sup-norm**:
$$\|F\| := \max_{i \in \{1, 2, 3\}} v\bigl(F(\gamma_i)\bigr), \qquad M := \|A_0\| = \max_{i \in \{1, 2, 3\}} v\bigl(A_0(\gamma_i)\bigr).$$
By Wave 19's exact quadratic difference identity $A_0(\gamma_1) - A_0(\gamma_2) = (\gamma_1 - \gamma_2) A_0'\bigl(\frac{\gamma_1 + \gamma_2}{2}\bigr)$ and $v\bigl(A_0'(\frac{\gamma_1 + \gamma_2}{2})\bigr) = W_0 - p$ (since $W((A_0^{\mathrm{sub}})') < W_0 - p$), we have:
$$M \ge \max\bigl(v(A_0(\gamma_1)),\, v(A_0(\gamma_2))\bigr) \ge W_0 - p + \delta^* > \frac{4 W_0 - 6p}{3} \ge \frac{2p}{3} > 0.$$

Now let $F(x) A_0(x) = R(x) + Q(x) g_P(x)$ ($\deg_x R \le 2, \deg_x Q \le 1$) be Euclidean division by the monic Tschirnhausen cubic $g_P(x) = x^3 + g_1 x + g_0$.
1. **Remainder bound**: Since $g_P(\gamma_i) = 0$, $R(\gamma_i) = F(\gamma_i) A_0(\gamma_i)$, so $\|R\| \le \|F\| + M$.
2. **Quotient bound**: By Lagrange interpolation at $\gamma_1, \gamma_2, \gamma_3$,
   $$f_2 = \sum_{i=1}^3 \frac{F(\gamma_i)}{g_P'(\gamma_i)}, \qquad f_1 = -\sum_{i=1}^3 \frac{F(\gamma_i) \sum_{j \ne i} \gamma_j}{g_P'(\gamma_i)}.$$
   Since $\min_i v(g_P'(\gamma_i)) = p + \delta^*$ and $v(\gamma_j) = p$, the ultrametric inequality yields:
   $$v(f_2) \le \|F\| - p - \delta^*, \qquad v(f_1) \le \|F\| - \delta^*.$$
   Writing $A_0(x) = a_2 x^2 + a_1 x + a_0$ with $v(a_2) \le W_0 - 2p$, $v(a_1) \le W_0 - p$, exact division gives $Q(x) = f_2 a_2 x + (f_2 a_1 + f_1 a_2)$, whence for every $i \in \{1, 2, 3\}$:
   $$v(Q(\gamma_i)) \le \max\bigl(v(f_2) + v(a_2) + p,\; v(f_2) + v(a_1),\; v(f_1) + v(a_2)\bigr) \le \|F\| + W_0 - 2p - \delta^*.$$
   Thus $\|Q\| \le \|F\| + W_0 - 2p - \delta^*$.

Expanding $A_0^k = \sum_{s = 0}^{\lfloor 2k/3 \rfloor} B_{k, s} g_P^s$ ($\deg_x B_{k, s} \le 2$), the recurrence $B_{k+1, s} = R(B_{k, s}, A_0) + Q(B_{k, s-1}, A_0)$ gives by immediate induction on $k$:
$$\|B_{k, s}\| \le (k - s) M + s(W_0 - 2p - \delta^*) \qquad \forall\, k \ge 1,\; 0 \le s \le \lfloor 2k/3 \rfloor.$$

### 2.3 Unified All-$\ell$ Level-1 Carry Dominance & Level-2 Fractional-Power Lockout (`PROVED`)
Define the step-down gap $G := M - 2(W_0 - 2p - \delta^*)$. By `m3_r2_step_down_gap_pos`:
$$G \ge (W_0 - p + \delta^*) - 2(W_0 - 2p - \delta^*) = 3\delta^* - W_0 + 3p > 0.$$
Recall $\operatorname{tail}(P^{e/2}) = \sum_{m \ge 0} \binom{e/2}{\ell+1+m} A_0^{\ell+1+m} g_P^{-(2m+1)}$, so:
$$r_1(P^{e/2}) = \sum_{m \ge 0} \binom{e/2}{\ell+1+m} B_{\ell+1+m, \, 2m}, \qquad r_2(P^{e/2}) = \sum_{m \ge 1} \binom{e/2}{\ell+1+m} B_{\ell+1+m, \, 2m - 1}.$$
1. **Level-1 carry dominance** (`m3_r2_all_e_level1_carry_dominance`): For EVERY $m \ge 1$,
   $$\|B_{\ell+1+m, \, 2m}\| \le (\ell + 1 - m) M + 2m(W_0 - 2p - \delta^*) = (\ell + 1) M - m G < (\ell + 1) M.$$
   At the maximizing branch $\gamma_\nu$ ($v(A_0(\gamma_\nu)) = M$), the $s = 0$ term $\binom{e/2}{\ell+1} A_0(\gamma_\nu)^{\ell+1}$ has exact valuation $(\ell + 1) M$ and strictly dominates every $m \ge 1$ carry term AND every lower odd power $c_{3q} P^{q/2}$ ($q = 2\ell' + 1 < e$, valuation $\le (\ell' + 1) M < (\ell + 1) M$ since $M > 0$).
2. **Level-2 sup-norm bound** (`m3_r2_all_e_level2_supnorm_bound`): For EVERY $m \ge 1$,
   $$\|B_{\ell+1+m, \, 2m-1}\| \le (\ell + 2 - m) M + (2m - 1)(W_0 - 2p - \delta^*) = (\ell + 1) M + (W_0 - 2p - \delta^*) - (m - 1) G \le (\ell + 1) M + W_0 - 2p - \delta^*.$$
   Hence $\|r_2(P^{e/2})\| \le (\ell + 1) M + W_0 - 2p - \delta^*$ (and every lower odd power $q < e$ satisfies the strict inequality).
3. **Exact Pascal nonvanishing of fractional powers at Level 2** (`m3_r2_pascal_factor_nonzero`):
   In $u = x - y^p$, $g_P^* = u^2(u + 3 y^p)$, so $(g_P^*)^{j/3} = u^j (1 + 3 y^p / u)^{j/3}$ has tail $\sum_{k \ge j+1} \binom{j/3}{k} (3y^p)^k u^{j - k}$. Multiplying by $g_P^* = u^3 + 3 y^p u^2$ and setting $u = 0$ gives via Pascal's identity:
   $$r_1\bigl((g_P^*)^{j/3}\bigr)(y^p, y) = 3^{j+3} \left(\binom{j/3}{j+2} + \binom{j/3}{j+3}\right) y^{(j+3)p} = 3^{j+3} \binom{j/3 + 1}{j + 3} y^{(j+3)p}.$$
   Since $r_2((g_P^*)^{j/3}) = r_1((g_P^*)^{(j+3)/3})$, we obtain for ALL $j \ge 1$ with $3 \nmid j$:
   $$r_2\bigl((g_P^*)^{j/3}\bigr)(y^p, y) = 3^{j+6} \binom{j/3 + 2}{j + 6} y^{(j+6)p} \ne 0,$$
   because every numerator factor $j + 6 - 3i \equiv j \not\equiv 0 \pmod 3$. Since $W(r_2(P^{j/6}) - r_2((g_P^*)^{j/3})) < (j + 6)p$, we have $v(r_2(P^{j/6})(\gamma_1)) = (j + 6)p$ unconditionally.
4. **Complete All-$\ell$ Fractional-Power Lockout** (`m3_r2_all_e_fractional_power_lockout` & `m3_r2_lower_q_and_neg_j_lockout`):
   Let $S = P^{e/2} + \sum_{j = -4}^{3e - 1} c_j P^{j/6}$ ($c_j \in \mathbb{C}$). Since $[P, Q] = 1$ and $[x^5] P = 0$, $\operatorname{tail}(S) = -(\frac{y}{6} + c_{-5, 0}) x^{-5} - c_{-6} x^{-6} + O(x^{-7})$, so $r_1(S) \equiv 0$ and $W(r_2(S)) = p + 1 \le 2p$.
   If any positive fractional power $3 \nmid j \ge 1$ has $c_j \ne 0$, let $j_{\max}$ be the largest. Since $(j_{\max} + 6)p \ge 7p > 2p \ge W(r_2(S))$, evaluating $r_2(S)$ at $\gamma_1$ forces:
   $$(j_{\max} + 6)p \le \|r_2(P^{e/2})\| \le (\ell + 1) M + W_0 - 2p - \delta^*.$$
   Subtracting $3p$ gives the Level-1 bound:
   $$(j_{\max} + 3)p \le (\ell + 1) M + W_0 - 5p - \delta^* < (\ell + 1) M - \frac{2}{3}(6p - W_0) < (\ell + 1) M.$$
   If instead no positive $j \ge 1$ ($3 \nmid j$) is active, negative fractional powers $j \le -1$ have $W(r_1(P^{j/6})) \le 2p < (\ell + 1) M$ for all $\ell \ge 2$ (`m3_r2_lower_q_and_neg_j_lockout`; $\ell = 1$ is already closed in W19).
   In EVERY case, $v(r_1(S)(\gamma_\nu)) = (\ell + 1) M \implies r_1(S)(\gamma_\nu) \ne 0$, contradicting $r_1(S) \equiv 0$. **Q.E.D.**

---

## 3. Control-System Sanity Tests & Exact SymPy Verification (`verify_w20_qstar_m3r2.py`, ZERO floats)

All 4 test suites in `verify_w20_qstar_m3r2.py` pass with exact $\mathbb{Q}/\mathbb{Z}/\mathbb{F}_p$ arithmetic:
1. **Exact Pascal Identity**: Verified $r_2((g_P^*)^{j/3})(1) = 3^{j+6} \binom{j/3 + 2}{j + 6} \ne 0$ and $r_2(-2) = -2 r_2(1)$ for all 24 non-multiples of 3 in $1 \le j \le 35$.
2. **Universal Algebraic Identities**: Verified all 6 symbolic identities (step-down gap, Level-1/Level-2 bounds, fractional margin, Lagrange interpolation for $f_2, f_1$, exact division quotient $Q = f_2 a_2 x + f_2 a_1 + f_1 a_2$).
3. **Adversarial $e \in \{7, 9, 11\}$ Probes**: Verified on odd $W_0 = 23$ with nontrivial peeling shift $\phi(y) = y^4$ and adversarial $A_0^{\mathrm{sub}}$ maximizing $v(A_0(\gamma_3)) = 22 > v(A_0(\gamma_{1, 2})) = 21$, AND on odd $W_0 = 13$ with **strictly negative** $\delta^* = -1$. Every Level-1 carry and Level-2 fractional-power bound holds strictly.
4. **Mandatory Control-System Sanity Tests (ZERO false contradictions)**:
   - **(i) Char-$p$ Frobenius ($p \in \{2, 3\}$)**: For $(6, 21), (6, 27), (6, 33)$, $P = ((x-y)^2(x+2y))^2 + x, Q = x^{3e} + y$ has $\det J \equiv 1 \pmod 2$ ($r = 2 = 0$ breaks $r$-th power lockout and $\binom{e/2}{\ell+1}$), and $P = (x^3+y^3)^2 - y, Q = (x^3+y^3)^e + x$ has $\det J \equiv 1 \pmod 3$ ($m = 3 = 0$ collapses $g_P^*$ to a cube and kills the Pascal factor $3^{j+6} \binom{j/3+2}{j+6}$).
   - **(ii) Alpöge 3D Control**: $(x^6 + y, x^{3e} + z, x)$ has $\det J = 1$ for $(6, 21), (6, 27), (6, 33)$ (3D unimodularity does not force $[P, Q]_{x, y} = 1$ or constant $c_j$).
   - **(iii) Valid Char-0 Tame Keller Towers with Repeated Top Roots ($2 \mid e$)**: For $(6, 12)$ and $(6, 18)$, $P = ((x + y^2)^3 + y)^2 + (x + y^2)$, $Q = P^k + ((x + y^2)^3 + y)$ ($k \in \{2, 3\}$) has $\det J = 1$ identically; because $2 \mid e$, $P^{e/2} = P^k$ is a pure polynomial ($\operatorname{tail}(P^{e/2}) \equiv 0$, no $s = 0$ term) and $\gcd(4, 2e) = 4$ removes $r$-th power rigidity.

---

## 4. Lift-Obstruction Diagnosis (Remaining `Q*` Strata)

With Sub-Wall 1 (**ALL monic $(6, 3e)$, $e$ odd $\ge 3$**) now **100% CLOSED**, the exact obstructions to lifting this 3-branch sup-norm mechanism to the remaining `Q*` repeated-root strata are:
1. **$m = 3, r \ge 3, \gcd(r, e) = 1$ (`OPEN`)**: Wave 19 proved unconditional root-splitting ($\delta^* > \sigma_{A, k^*}$) for all $r, e \ge 2$, and the 3-branch sup-norm operator $\|R(F, A_{r-k})\| \le \|F\| + \|A_{r-k}\|$, $\|Q(F, A_{r-k})\| \le \|F\| + W(A_{r-k}) - 2p - \delta^*$ lifts verbatim to each individual $A_{r-k}$ ($2 \le k \le r$). However, $P^{e/r}$ expands in mixed products $\prod_{k=2}^r A_{r-k}^{n_k} g_P^{-s}$ across $r - 1 \ge 2$ coefficient strata, requiring a multi-stratum valuation comparison between $\max_k \|A_{r-k}\|/k$ and the Level-$r$ fractional-power threshold $(j + 3r)p$.
2. **$m \ge 4$ Repeated Roots & Obstruction II (`OPEN`)**: For $m \ge 4$, $g_P$ can have multiplicity $a \ge 3$ (requiring a multi-step Puiseux splitting tree for $\min_i v(g_P'(\gamma_i))$) or power collapse $g_P^* = V^k$ ($k \ge 2$, Obstruction II), where $m_0$-divisible powers $c_{q m_0} P^{q/(rk)}$ ($k \nmid q$) survive inside the $(rk)$-th approximate root cascade.
