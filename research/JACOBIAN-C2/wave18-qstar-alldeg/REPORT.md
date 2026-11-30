# Wave 18 (`JC2` All-Degree `Q*` Siege): Lifting the Critical-Boundary ODE Cascade to ALL Monic $(2r, 2e)$ & Squarefree $(rm, em)$ — and Exact Repeated-Root Lift-Obstruction Diagnosis

**Date**: November 30, 2026  
**Builds directly on**: W17-03 (`research/JACOBIAN-C2/wave17-qstar-614/`, commit `68cf8d3011231217f0e9e43086fae370c5e3d114`) — zero re-proving of $(6, 2e)$ ($3 \nmid e$).

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism / Obstruction |
| :--- | :---: | :--- |
| **Stage 1 — ALL Monic $(2r, 2e)$ with $r \ge 2, e \ge 2, \gcd(r, e) = 1$** (equivalently ALL monic $(n, e_x)$ with $\gcd(n, e_x) = 2$, $n \nmid e_x, e_x \nmid n$, at arbitrary $y$-degree) | **`PROVED`** | Universal All-$r$ Critical-Boundary ODE Vanishing Cascade (`all_r_ode_vanishing_cascade`), Universal $m$-Divisible Weight Dominance (`all_rm_weight_dominance`), Universal Odd-Power Lockout (`all_rm_fractional_power_lockout`), and automatic squarefreeness of $g_P^* = x^2 - \alpha^2 y^d$ ($\alpha \ne 0$). |
| **Stage 2a — ALL Monic $(rm, em)$ with $r \ge 2, m \ge 2, e \ge 2, \gcd(r, e) = 1$ AND squarefree $g_P^*(x, 1)$** | **`PROVED`** | Exact same 3-piece engine lifts verbatim to ALL $r \ge 2, m \ge 2$: (i) $k = rm$ residue constancy ($r_1 = \dots = r_{r-1} = 0$, $W(r_r) \le p + q$), (ii) all-$(r, m)$ weight dominance + fractional-power lockout (with $r_L(g_P^{* j/m}) \not\equiv 0$ proved by applying the **same** ODE cascade to $g_P^{* j/m}$!), and (iii) all-$r$ ODE cascade evaluated at the $m$ distinct roots of $g_P^*(x, 1)$. |
| **Stage 2b — Full `Q*` $\implies$ Full `JC_2`: Monic $(rm, em)$ ($m \ge 3, r \ge 2, e \ge 2, \gcd(r, e) = 1$) with REPEATED ROOTS in $g_P^*(x, 1)$** | **`OPEN`** | **Exact Lift-Obstruction Diagnosis (Section 4)**: Repeated roots of $g_P^*(x, 1)$ break BOTH (I) evaluation-at-roots injectivity on $\mathbb{C}[x]/(g_P^*)$ via nilpotent perturbations $A_{r-k}^* \in \operatorname{rad}(g_P^*)/(g_P^*)$ (verified explicitly at $(6, 9)$ where $(A_0^*)^2 \equiv 0 \pmod{g_P^*}$ drops Level 1 from weight $4T$ to $6T - 6p$), and (II) fractional-power nonvanishing when $g_P^* = V^k$ ($k \mid m, k \ge 2$) and $(m/k) \mid j$ (verified at $m = 4$, $g_P^* = (x^2 - 1)^2$). |
| **Non-coprime $(2r, 2e)$ with $r \nmid e$ and $d_0 = \gcd(r, e) > 1$** (e.g., monic $(8, 12)$) | **`OPEN`** | Belongs to Stage 2 with maximal gcd $m' = 2 d_0 \ge 4$; the $r$-th approximate-root ODE cascade genuinely admits $U(z) = V(z)^{r/d_0}$ ($\deg V \le d_0$, e.g. $U(z) = (1 + \frac{u_2}{2} z^2)^2$ at $r = 4, e = 2$). |

---

## 2. All-Degree Architecture for Monic $(rm, em)$ ($\gcd(r, e) = 1$)

Let $(P, Q) \in \mathbb{C}[x, y]^2$ be a monic Jacobian pair with $\deg_x(P, Q) = (rm, em)$, $r \ge 2, m \ge 2, e \ge 2$, $\gcd(r, e) = 1$, and $[P, Q] = 1$.

1. **Tschirnhausen Normalization & Approximate Root**:
   Killing $[x^{rm-1}] P$ via $x \mapsto x - \frac{1}{rm}[x^{rm-1}] P$ gives the unique monic $r$-th approximate root $g_P \in \mathbb{C}[y][x]$ ($\deg_x g_P = m$, $[x^{m-1}] g_P = 0$) with $g_P$-adic expansion
   $$P = g_P^r + \sum_{k=2}^{r} A_{r-k}(x, y)\, g_P^{r-k}, \qquad \deg_x A_{r-k} \le m - 1.$$
2. **Universal Newton-Polygon Top Edge (`PROVED`, `newton_polygon_bracket_positive`)**:
   With $\delta = \max_{(i,j)\in\operatorname{supp}(P), i < rm} \frac{j}{rm - i} = p/q \in \mathbb{Q}_{>0}$ ($\gcd(p, q) = 1$, $p \ge 1$, $1 \le q \le m$), since $\delta \ge \frac{1}{rm}$ we have
   $$(rm + em - 1) p - q \ge (em - 1) p \ge 3p > 0,$$
   forcing $[P_{\mathrm{top}}, Q_{\mathrm{top}}] = 0$, hence $P_{\mathrm{top}} = (g_P^*)^r$ and $Q_{\mathrm{top}} = c_Q (g_P^*)^e$ for a monic weighted-homogeneous $g_P^*(x, y) \ne x^m$ of weight $mp$ under $W(x) = p, W(y) = q$.
   Define $w_k := W(A_{r-k}) < kmp$, slopes $t_k := w_k / k < mp$, maximal slope $T := \max_{2 \le k \le r} t_k = T_{\mathrm{num}} / D \in [1/r, mp)$ (with $1 \le D \le r$, $1 \le T_{\mathrm{num}} < D m p$), and active set $S_{\max} := \{k \in \{2, \dots, r\} : t_k = T\} \ne \emptyset$.
3. **Universal $r$-Level Residue System & $k = rm$ Constancy (`PROVED`)**:
   Expanding $Q = S(x) + \sum_k c_{rmk} P^k + (\frac{y}{rm} + K_0) P^{-(rm-1)/(rm)} + K_{-rm} P^{-1} + O(x^{-(rm+1)})$ where $S(x) = P^{e/r} + \sum_{j \in \{-(rm-2), \dots, em-1\}, rm \nmid j} c_j P^{j/(rm)}$ ($c_j \in \mathbb{C}$ constant):
   Since $[x^{rm-1}] P = 0$, $[x^{-1}](P_x P^{-(rm-1)/(rm)}) = 0$, so $K_{-rm} \in \mathbb{C}$ is constant for ALL $r, m \ge 2$. Because $\deg_x g_P = m$, the Jacobian residue sits at **Level $r$**:
   $$r_1(S) = r_2(S) = \dots = r_{r-1}(S) = 0, \qquad r_r(S) = \left(-\frac{y}{rm} - K_0\right) x - K_{-rm} \quad (W(r_r) \le p + q).$$

---

## 3. Core All-Degree Theorems Proved

### Theorem A — Universal All-$r$ Critical-Boundary ODE Vanishing Cascade (`PROVED`, `all_r_ode_vanishing_cascade`, `all_r_perfect_power_obstruction`)
For **every** $r \ge 2$, $e \ge 1$, and $U(z) = 1 + \sum_{k=2}^r u_k z^k$ (note $u_1 = 0$), let $H_e(z) = U(z)^{e/r} = \sum_{n \ge 0} c_n z^n$. Differentiating $r U H_e' = e U' H_e$ yields the exact recurrence:
$$r (n + 1) c_{n+1} = \sum_{k=2}^{r} \bigl((e + r) k - r (n + 1)\bigr) u_k c_{n+1-k} \qquad (n \ge r - 1).$$
At the critical index $n = e + r - 1$, the $k = r$ coefficient $(e + r) r - r (e + r)$ **vanishes identically**, decoupling $c_e$. Hence the $r - 1$ homogeneous level equations $c_{e+1} = c_{e+2} = \dots = c_{e+r-1} = 0$ trigger a complete induction forcing $c_n = 0$ for **all** $n \ge e + 1$. Thus $H_e(z) \in \mathbb{C}[z]$ satisfies $H_e(z)^r = U(z)^e$. When $\gcd(r, e) = 1$, UFD factorization in $\mathbb{C}[z]$ forces $U(z) = (1 + \lambda z)^r$; since $[z^1] U(z) = r \lambda = 0$ in characteristic $0$, $\lambda = 0$ and $u_2 = \dots = u_r = 0$.

### Theorem B — Universal All-$(r, m)$ Weight Dominance (`PROVED`, `all_rm_weight_dominance`)
For **every** $r \ge 2, m \ge 2$ and every $m$-divisible power $c_{qm} P^{q/r}$ ($q \le e$, $r \nmid q$), any multinomial term $\prod_{k=2}^r A_{r-k}^{i_k} g_P^{q - \sum k i_k}$ contributing to Level $L \in \{1, \dots, r\}$ via $g_P$-adic quotient $g_P^s$ ($s \ge 0$, so $\sum k i_k = q + L + s$) has weight:
$$W_L^{(qm)}(\mathbf{i}, s) = \sum_{k=2}^r i_k w_k - s m p \le (q + L) T - s (mp - T) \le (e + L) T,$$
with equality **if and only if** $q = e$, $s = 0$, and $i_k = 0$ for all $k \notin S_{\max}$.

### Theorem C — Universal All-$(r, m)$ Fractional-Power Lockout for Squarefree $g_P^*$ (`PROVED`, `all_rm_fractional_power_lockout`)
For **every** $r \ge 2, m \ge 2, e \ge 2$ and any fractional power $c_j P^{j/(rm)}$ ($m \nmid j$):
1. **Nonvanishing of pure-$g_P^*$ residue (squarefree $g_P^*$)**: For $j + Lm \ge 1$, if $j + (L-1)m \le 0$ then $r_L(g_P^{* j/m})$ is monic in $x$ of degree $j + Lm \in \{1, \dots, m-1\}$, hence nonzero. If $E := j + (L-1)m \ge 1$ ($m \nmid E$), then $r_L(g_P^{* j/m}) \equiv 0$ would imply $[t^{E+1}] g_t^{E/m} = \dots = [t^{E+m}] g_t^{E/m} = 0$, which by **Theorem A** (at degree $m$) forces $g_t^{E/m} \in \mathbb{C}[t]$, hence $g_P^* = V^{m/\gcd(m,E)}$ with $m/\gcd(m, E) \ge 2$, contradicting squarefreeness of $g_P^*$.
   *(For $m = 2$, this simplifies to the exact closed form $r_L(g_P^{\kappa - 1/2}) = \frac{1}{4^n} \binom{2n}{n} a^n x$ for $n = \kappa + L - 1 \ge 0$.)*
2. **Lockout induction**: The pure-$g_P^*$ weight $(j + Lm)p$ grows at slope $+mp > T$ per level and strictly dominates all perturbation terms of $P^{j/(rm)}$. If the largest active fractional power $j^*$ tied or beat $(e + L)T$ at any Level $L \in \{1, \dots, r-2\}$, it would strictly beat $(e + L + 1)T$ at homogeneous Level $L + 1$. If $j^*$ is active at Level $r - 1$ ($j^* + (r - 1)m \ge 1$) and ties or beats $(e + r - 1)T$, then at Level $r$ it strictly beats **both** $(e + r)T$ and the Jacobian residue weight $p + q$ (the boundary case $j^* + (r-1)m = 1, p = 1$ is ruled out because $(e + r - 1) T \ge (r + 1)/r > 1$).

### Theorem D — Unified Closure Corollaries (`PROVED`)
- **Stage 1 Closure (ALL Monic $(2r, 2e)$ with $r \ge 2, e \ge 2, \gcd(r, e) = 1$)**: For $m = 2$, $[x^1] g_P^* = 0$ and $g_P^* \ne x^2$ force $g_P^*(x, y) = x^2 - \alpha^2 y^p$ ($\alpha \ne 0$), which is automatically squarefree. Evaluating Levels $1, \dots, r - 1$ at $x = \pm \alpha y^{p/2}$ triggers Theorem A directly, forcing $A_{r-k}^*(\pm \alpha y^{p/2}) = 0 \implies A_{r-k}^* \equiv 0$ for all $k \in S_{\max}$, contradiction.
- **Stage 2a Closure (ALL Squarefree Monic $(rm, em)$ with $\gcd(r, e) = 1$)**: Evaluating Levels $1, \dots, r - 1$ at the $m$ distinct roots $\rho_1, \dots, \rho_m$ of $g_P^*(x, 1)$ triggers Theorem A at each root, forcing $A_{r-k}^*(\rho_\nu) = 0$ for all $\nu \implies A_{r-k}^* \equiv 0$ for all $k \in S_{\max}$, contradiction.

---

## 4. Exact All-Degree Lift-Obstruction Diagnosis (Why Full `Q*` / `JC_2` Remains `OPEN` at $m \ge 3$)

Full `Q*` ($\implies$ full `JC_2`) is reduced to a **single geometric stratum**: monic $(rm, em)$ with $m \ge 3$, $\gcd(r, e) = 1$, where $g_P^*(x, 1)$ has a **repeated root**. Two concrete obstructions appear immediately:

1. **Obstruction I — Nilpotent Perturbations in $\mathbb{C}[x]/(g_P^*)$ (`stage2_nilpotent_weight_drop`)**:
   At $m = 3, r = 2, e = 3$ (monic $(6, 9)$), take $g_P^*(x) = (x - 1)^2 (x + 2) = x^3 - 3x + 2$ and $A_0^*(x) = c(x - 1)(x + 2) \not\equiv 0 \pmod{g_P^*}$. Because $(A_0^*)^2 = c^2(x + 2) g_P^* \equiv 0 \pmod{g_P^*}$, the expected leading Level-1 weight-$4T$ term $\frac{3}{8}(A_0^*)^2 \bmod g_P^*$ vanishes identically. Exact SymPy expansion gives
   $$r_1\bigl((g_P^{*2} + c A_0^*)^{3/2}\bigr) = -\frac{c^3}{16},$$
   coming from the $s = 2$ quotient carry of $(A_0^*)^3 / g_P^{*3}$ at weight $6T - 6p < 4T$, where subleading perturbations $A_0^{\mathrm{sub}}$ and fractional powers (locked out only above $4T$) can cancel it.
2. **Obstruction II — Exact Fractional-Power Collapse when $g_P^* = V^k$**:
   At $m = 4$, if $g_P^*(x) = (x^2 - 1)^2$, then for $j = 2$ ($4 \nmid 2$, $\gcd(4, 2) = 2$), $g_P^{* 2/4} = x^2 - 1$ is a polynomial with $r_L(g_P^{* 2/4}) \equiv 0$ for **all** $L \ge 1$, breaking fractional-power lockout.

*Wall-breaking implication*: Closing repeated-root $g_P^*$ at $m \ge 3$ requires passing from the single-step $g_P$-adic grading to a **Puiseux / Abhyankar-Moh secondary root-cluster blow-up** around the repeated root $\alpha$ of $g_P^*(x, 1)$ (splitting the nilpotent ideal $\operatorname{rad}(g_P^*)/(g_P^*)$ via a secondary approximate root).

---

## 5. Mandatory Control-System Sanity Tests (`verify_w18_qstar_alldeg.py`, ZERO floats)

1. **Char-$p$ Frobenius ($p \mid r$)**: $(P, Q) = ((x^2 + y)^r + x, x^{2e} + y)$ has $\det J \equiv 1 \pmod p$ for $(8, 10) \bmod 2$, $(6, 10) \bmod 3$, $(10, 14) \bmod 5$. Zero false contradiction: $r = 0$ in $\mathbb{F}_p$ breaks $[P_{\mathrm{top}}, Q_{\mathrm{top}}] = 0$, the residue $1/(rm)$, the ODE LHS $r(n+1)c_{n+1}$, and $r \lambda = 0 \implies \lambda = 0$ (indeed $(1 + \lambda z)^p = 1 + \lambda^p z^p$ has $[z^1] = 0$).
2. **Char-$p$ Frobenius ($p \mid m$)**: $(P, Q) = ((x^p + y^p)^r - y, (x^p + y^p)^e + x)$ has $\det J \equiv 1 \pmod p$ for $(6, 9) \bmod 3$ and $(10, 15) \bmod 5$. Zero false contradiction: $g_P^* = (x + y)^p$ has a $p$-fold repeated root and $p = 0$ breaks $1/(rm)$ and the ODE divisor.
3. **Alpöge 3D Control**: $(x^{rm} + y, x^{em} + z, x)$ has $\det J = 1$ identically in $\mathbb{C}[x, y, z]$ for $(8, 10), (10, 14), (6, 9), (9, 12)$. Zero false contradiction: 3D unimodularity bypasses the 2D bracket $[P, Q] = 1$.
4. **Valid Char-0 Tame Keller Towers ($r \mid e$)**: $P = (x^m + y)^r + x$, $Q = P^k + (x^m + y)$ has $\det J = 1$ for $(8, 16), (8, 24), (10, 20), (6, 12), (9, 18)$. Zero false contradiction: $r \mid e$ implies $H_e(z) = U(z)^k$ genuinely truncates at degree $e = kr$.
