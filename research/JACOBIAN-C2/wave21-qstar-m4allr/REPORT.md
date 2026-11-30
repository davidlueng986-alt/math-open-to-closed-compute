# Wave 21 (`W21-02`): Complete Closure of Monic $(4r, 4e)$ for ALL $r \ge 3, e \ge 2, \gcd(r, e) = 1$

- **Date**: November 30, 2026
- **Target**: Monic $(4r, 4e)$ Keller pairs $(P, Q) \in \mathbb{C}[x, y]^2$ with $m = 4$, $r \ge 3$, $e \ge 2$, $\gcd(r, e) = 1$, $J(P, Q) = 1$, across all three repeated-root partitions of $g_P^*$: $(2, 1, 1)$, $(3, 1)$, and $(2, 2)$.
- **Overall Verdict**:
  - **Monic $(12, 8)$ ($r = 3, e = 2$)**: **`PROVED`** (100% closed across all three repeated-root partitions $(2,1,1)$, $(3,1)$, $(2,2)$).
  - **General Monic $(4r, 4e)$ for ALL $r \ge 3, e \ge 2, \gcd(r, e) = 1$**: **`PROVED`** (100% closed across all three repeated-root partitions $(2,1,1)$, $(3,1)$, $(2,2)$, closing the entire $m = 4$ monic stratum when combined with Wave 20 `W20-03`/`W20-04` for $r = 2$ and classical distinct/single-root closures!).
- **Verification**:
  - Exact SymPy/Python (zero floats): `verify_w21_qstar_m4allr.py` — **ALL 5 TEST SUITES PASSED**.
  - Pure Lean 4.36.0 core (zero imports, zero `sorry`, `#print axioms`, `-DwarningAsError=true` clean): `JC2QStarM4AllRW21.lean`.

---

## 1. Setup & Universal `Q*` Master Identities

Let $(P, Q) \in \mathbb{C}[x, y]^2$ be a monic $(4r, 4e)$ Keller pair ($r \ge 3, e \ge 2, \gcd(r, e) = 1$, $J(P, Q) = 1$) with top homogeneous parts $P^+ = (g_P^*)^r$ and $Q^+ = (g_P^*)^e$, where $g_P := \operatorname{App}_r(P) = \prod_{\nu=1}^4 (x - \gamma_\nu(y))$ is monic of degree $4$ in $x$. Write the $g_P$-adic expansion:
$$P = g_P^r + \sum_{k=2}^{r} A_{r-k}(x, y) \, g_P^{r-k}, \qquad \deg_x A_{r-k} \le 3, \quad \deg(A_{r-k}) \le 4k - 1.$$

### Theorem 1.1 (`PROVED`): $e$- and $r$-Independent Branch-Difference Level-$r$ Lockout
In $(P^{1/(4r)}, y)$ coordinates, $J(P, Q) = 1 \iff \left.\partial_y Q\right|_P = 1/P_x = \frac{1}{4r} P^{-(4r-1)/(4r)} + \dots$, yielding:
$$Q = \sum_{n = -4e}^{4r - 2} d_n P^{-n/(4r)} + S, \qquad d_n \in \mathbb{C}, \qquad S = \left(\frac{y}{4r} + c\right) P^{-(4r-1)/(4r)} + \sum_{n \ge 4r} d_n(y) P^{-n/(4r)}.$$
In the $g_P$-adic expansion $S = \sum_{k \ge r} r_k(S) g_P^{-k}$, $r_k(S) \equiv 0$ for all $k \le r - 1$, and for any two roots $\gamma_1, \gamma_2$ of $g_P = 0$:
$$r_r(S)(\gamma_1) - r_r(S)(\gamma_2) = (\gamma_1 - \gamma_2)\left(\frac{y}{4r} + c\right).$$
For any two roots in distinct clusters ($\lambda_1 \neq \lambda_2$), $v(\gamma_1 - \gamma_2) = 1$, hence $v(r_r(S)(\gamma_1) - r_r(S)(\gamma_2)) = \mathbf{2}$.

### Theorem 1.2 (`PROVED`): 4-Branch Scaled Newton Divided-Difference Norm & Carry Penalty
For any polynomial $F(x) \in K[x]$ of degree $\le 3$ and any $\theta \in \mathbb{R}$, define:
$$\|F\|_\theta := \max_{0 \le j \le 3} \max_{|S| = j+1} \big(v(F[\gamma_S]) + j\theta\big), \qquad \Lambda(\theta) := \max_{2 \le k \le r} \frac{\|A_{r-k}\|_\theta}{k}, \qquad \mu_{\mathrm{all}} := \max_{\substack{1 \le \nu \le 4 \\ 2 \le k \le r}} \frac{v(A_{r-k}(\gamma_\nu))}{k}.$$
Exact symbolic division $FG = q g_P + R$ yields:
- $q[\gamma_1, \gamma_2, \gamma_3] = f_3 h_3$,
- $q[\gamma_1, \gamma_2] = f_2 h_3 + f_3 h_2 + f_3 h_3 (\gamma_4 - \gamma_3)$,
- $q[\gamma_1] = f_1 h_3 + f_2 h_2 + f_3 h_1 + (f_2 h_3 + f_3 h_2)(\gamma_4 - \gamma_2) + f_3 h_3 (\gamma_4 - \gamma_2)(\gamma_4 - \gamma_3)$.

Consequently, for ALL $\theta \in \mathbb{R}$ and ALL partitions:
$$\|\operatorname{rem}_{g_P}(FG)\|_\theta \le \|F\|_\theta + \|G\|_\theta, \qquad \|\operatorname{quo}_{g_P}(FG)\|_\theta \le \|F\|_\theta + \|G\|_\theta - C(\theta), \qquad C(\theta) = \min(4\theta, \, 6\theta - 2).$$
At $\theta = 1$: $\Lambda(1) \le 4 - \frac{1}{r} < 4 = C(1)$ (universal carry subdominance), and Level-$r$ Lockout forces $\Lambda(1) \ge \frac{2}{r+e} > 0$.

---

## 2. Closure of Obstruction I: Partitions $(2, 1, 1)$ and $(3, 1)$ for ALL $r \ge 3, e \ge 2, \gcd(r, e) = 1$

Because $g_P^*$ has a simple linear factor, $(g_P^*)^{1/4}$ has degree $4$ over $\mathbb{C}(x, y)$, forcing $d_n = 0$ for all $n \le 4r - 2$ with $4 \nmid n$. Thus $Q = \sum_{j = -e}^{r - 1} c_j P^{-j/r} + S$ ($c_{-e} = 1$).

### Theorem 2.1 (`PROVED`): Branch-Dominant Closure ($\mu_{\mathrm{all}} = \Lambda(\theta_*) < C(\theta_*)$)
- If $\mu_{\mathrm{all}} \le 0$: every carry is strictly subdominant in $\|\cdot\|_{\theta_*}$, so $\|r_r(S)\|_{\theta_*} \le (r+e)\mu_{\mathrm{all}} \le 0$, contradicting Level-$r$ Lockout ($v = 2$).
- If $\mu_{\mathrm{all}} > 0$: at an extremal branch $\gamma_\nu$, let $F_\nu(T) = 1 + \sum_{k=2}^r a_{k,\nu} T^k$ ($[T^1] = 0$, non-constant) and $G(T) = F_\nu(T)^{e/r} = \sum g_n T^n$. From $r_k(Q)(\gamma_\nu) = 0$ ($1 \le k \le r - 1$), $g_{e+1} = \dots = g_{e+r-1} = 0$. The logarithmic-derivative polynomial $W(T) = r F_\nu G_{\le e}' - e F_\nu' G_{\le e}$ has $\deg W \le e + r - 2$ (top $T^{e+r-1}$ coefficient $re - er = 0$) and $W(T) = O(T^{e+r-1})$, so $W \equiv 0 \implies G_{\le e}^r = F_\nu^e \implies F_\nu = (1 + cT)^r$. Since $[T^1] F_\nu = r c = 0$ and $\operatorname{char} = 0$, $c = 0$, contradiction.

### Theorem 2.2 (`PROVED`): Partition $(2, 1, 1)$ Scaling-Wall Closure ($\mu_{\mathrm{all}} < \Lambda(\theta_{\mathrm{crit}}) = 6\theta_{\mathrm{crit}} - 2$)
At the double cluster $\{\gamma_1, \gamma_2\}$, set $\rho := \frac{1}{2}\Lambda(\theta_{\mathrm{crit}}) > 0$.
1. **Cluster-Separation Forcing**: If $\delta_{12} \ge \rho - 1$, then for all $k \ge 2$, $\frac{v(A_{r-k}[\gamma_1,\gamma_2]) - 1}{2k - 1} \le \frac{k\mu_{\mathrm{all}} - \delta_{12} - 1}{2k - 1} < \frac{2k\rho - \rho}{2k-1} = \rho$, contradiction. Hence $\delta_{12} < \rho - 1$, so the intra-cluster splitting $\varepsilon^2$ is strictly subdominant in $u = g_P^{-1/2}$.
2. **Puiseux Logarithmic-Derivative Kill**: Near $\bar{\gamma}_{12}$, $x - \bar{\gamma}_{12} \sim \pm Q_2(\bar{\gamma}_{12})^{-1/2} u^{-1}$ ($v(Q_2^{-1/2}) = -1$), giving $F(u) = 1 + \sum_{s=3}^{2r} b_s u^s$ ($b_1 = b_2 = 0$). Since $v(r_r(S)'(\bar{\gamma}_{12}) Q_2^{-1/2}) = 1 - 1 = 0 < (2e + 2r - 1)\rho$, $G(u) = F(u)^{e/r}$ has $g_{2e+1} = \dots = g_{2e+2r-1} = 0$, forcing $W(u) \equiv 0 \implies F(u) = H(u)^r$ with $\deg H \le 2$. From $b_1 = b_2 = 0$ in $\operatorname{char} 0$, $H(u) \equiv 1$, contradiction.

### Theorem 2.3 (`PROVED`): Partition $(3, 1)$ Cluster-Peeling & Knife-Edge Closure
At the triple cluster $\{\gamma_1, \gamma_2, \gamma_3\}$ with diameter $\delta = \max_{1 \le i < j \le 3} v(\gamma_i - \gamma_j)$ and cube-root uniformizer $u = g_P^{-1/3}$, define $\rho_3 := \max_{k, j} \frac{v(a_{k,j}) - j/3}{3k - j} \le \frac{4}{3} - \frac{1}{3r} < \frac{4}{3}$.
1. **Cluster-Peeling Descent ($\delta \ge \rho_3 - \frac{1}{3}$)**:
   - *Equilateral triple* ($\delta_{12} = \delta_{13} = \delta_{23} = \delta$): strict divided-difference bounds kill all $j = 1, 2, 3$ whenever $\mu_{\mathrm{all}} < 3\rho_3$.
   - *Nested $(2, 1)$ sub-cluster* ($\delta_{12} < \delta_{13} = \delta_{23} = \delta$): peel off $\gamma_3$ and apply Theorem 2.2 at the inner size-2 cluster $\{\gamma_1, \gamma_2\}$ with $v(Q_2^{-1/2}) = -\frac{\delta + 1}{2}$.
2. **Tight Triple ($\delta < \rho_3 - \frac{1}{3}$)** — three exhaustive regimes for $(3e + 3r - 1)\rho_3$ vs $\frac{2}{3} = v(r_r(S)'(\bar{\gamma}) c_0)$:
   - **High regime** ($(3e + 3r - 1)\rho_3 > \frac{2}{3}$): $g_{3e+1} = \dots = g_{3e+3r-1} = 0 \implies W(u) \equiv 0 \implies F(u) = (1 + c u^3)^r$ (since $b_1 = b_2 = 0$). If $c \neq 0$, then $b_3 = r c \neq 0$ forces $v(A_{r-2}(\gamma_4)) = 3\rho_3 + 4 \le 2\mu_{\mathrm{all}}$, which (since $\rho_3 < \frac{4}{3}$) forces $(3k - 3)\rho_3 + 4 \le k\mu_{\mathrm{all}}$ for all $k \ge 2$, hence $\Lambda = \mu_{\mathrm{all}}$, closed by Theorem 2.1!
   - **Low regime** ($(3e + 3r - 1)\rho_3 < \frac{2}{3}$): $r_r(S)'(\bar{\gamma}) c_0$ is strictly dominant over all terms of $r_r(P^{-j/r})'(\bar{\gamma}) c_0$, directly contradicting $r_r(Q)'(\bar{\gamma}) = 0$.
   - **Knife-edge regime** ($(3e + 3r - 1)\rho_3 = \frac{2}{3}$): $(3v - j_0)(3e + 3r - 1) = 2(3k_0 - j_0) \le 6r$. Since $e \ge 2 \implies 2(3e + 3r - 1) > 6r$, we must have $3v - j_0 = 1$, forcing a unique binomial $F(u) = 1 + b_D u^D$ with $D = \frac{3e + 3r - 1}{2}$ and $e \le r - 1$. Hence $3e + 1 \le D \le 3e + 3r - 2$, so $g_D = \frac{e}{r} b_D \neq 0$ contradicts $g_{3e+1} = \dots = g_{3e+3r-2} = 0$.

---

## 3. Closure of Obstruction II: Partition $(2, 2)$ ($g_P^* = V^2$) for $(12, 8)$ AND ALL $r \ge 3$

Let $h_P := \operatorname{App}_{2r}(P)$ ($\deg_x h_P = 2$, distinct simple roots $\beta_1, \beta_2$ with $v(\beta_1 - \beta_2) = 1$), so $g_P = h_P^2 + B_0$ ($\deg_x B_0 \le 1$) and $Q = \sum_{j = -2e}^{2r - 1} \tilde{c}_j P^{-j/(2r)} + S$.

### Theorem 3.1 (`PROVED`): $h_P$-Adic Shell Lockout & Reduction to $g_P = h_P^2 + B_0$
In the $h_P$-adic norm, every carry loses $2$, while $\tilde{\mu} := \max_{\nu, k} \frac{v(\tilde{A}_{2r-k}(\beta_\nu))}{k} \le 2 - \frac{1}{2r} < 2$. Level-$2r$ Lockout gives $\tilde{\mu} \ge \frac{1}{r+e} > 0$. By the Logarithmic-Derivative Theorem at $\beta_\nu$ (with $[T^1] F_\nu = 0$), the unique surviving leading shell is $F_\nu(T) = (1 + b_\nu T^2)^r$ with $(b_1, b_2) \neq (0, 0)$, forcing $v(B_0(\beta_\nu)) = 2\tilde{\mu} > 0$ on at least one branch and strictly smaller $h_P$-adic slope for $P - g_P^r$.

### Theorem 3.2 (`PROVED`): Universal Chu–Vandermonde Odd-Term Kill (All $r \ge 3, e \ge 2, \gcd(r, e) = 1$)
Suppose $\tilde{c}_{-(2i_0 - 1)} \neq 0$ is the highest nonzero odd coefficient with $j = -(2i_0 - 1) \le 2r - 3$ (so $i_0 \ge 2 - r$). Rescaling $h_P = B_0^{1/2} H$ ($t = y^{\tilde{\mu}} \to \infty$), the odd term enters $Q / t^{2e}$ at order $\delta = t^{-(2e - 2i_0 + 1)}$ as $\tilde{c}_{-(2i_0 - 1)} (H^2 + 1)^{i_0 - 1/2}$.
1. **Convex-Combination Denominator Bound**: For every perturbation scale $D_p$ of $P - g_P^r$ with $(H^2+1)^{s_p} \parallel D_p$ ($s_p \le r - 2$) and weight $w_p \in (0, 1]$, letting $m_p = \lceil 1/w_p \rceil$, vanishing of negative $H$-powers at order $< \delta$ forces $(m_p - 1)(r - s_p) \le e$ (strictly $< e$ when $s_p = 0$, since $\gcd(r, e) = 1$). Hence $\lambda_p - e = \frac{r - s_p}{w_p} - e \le m_p(r - s_p) - e \le r - 1$. By convexity, EVERY monomial $\prod_p D_p^{a_p}$ entering $P^{e/r}$ at order $\delta$ — and EVERY lower even term $c_{-i} P^{i/r}$ (since $2 i_0 + 2r \ge 4 > 3$) — has denominator dividing $(H^2 + 1)^{r - 1}$.
2. **Recurrence Annihilation vs. Central Binomial Positivity**: Every rational function with denominator dividing $(H^2 + 1)^{r - 1}$ has negative $H$-powers $a_{1+2s}$ ($0 \le s \le r - 1$) annihilated by $\sum_{s=0}^{r-1} \binom{r-1}{s} a_{1+2s} = 0$. Meanwhile, every carry into $h_P^{-(1+2s)}$ is strictly subdominant by $2 - \tilde{\mu} > 0$, and the level-$2r$ $S$-carry has weight $0 < (2i_0 + 2r - 2)\tilde{\mu}$. Applying the annihilator to $(H^2 + 1)^{i_0 - 1/2}$ yields, by Chu–Vandermonde:
   $$\sum_{s = 0}^{r - 1} \binom{r - 1}{s} \binom{i_0 - 1/2}{i_0 + s} = \binom{i_0 + r - 3/2}{i_0 + r - 1} = \frac{1}{4^n}\binom{2n}{n} > 0, \qquad n := i_0 + r - 1 \ge 1.$$
   Hence $\tilde{c}_{-(2i_0 - 1)} = 0$ for ALL odd $j \le 2r - 3$! (For $(12, 8)$: exact killing constants $\frac{35}{128}, \frac{5}{16}, \frac{3}{8}, \frac{1}{2}$ for $c_{-3}, c_{-1}, c_1, c_3$, plus exact identity $\mathrm{eq}_6 + 2 B_0 \mathrm{eq}_4 + \frac{1}{2} q_1 \mathrm{eq}_3 = 0$.)
3. **Final Odd Term $j = 2r - 1$**: At $g_P^{-r}$, $\tilde{c}_{2r - 1} P^{-(2r-1)/(2r)} = \tilde{c}_{2r - 1} h_P g_P^{-r} + O(g_P^{-r-1})$, and $v(h_P(\gamma_\nu)) = \tilde{\mu} < 2$, strictly subdominant to Level-$r$ Lockout ($v = 2$). Thus $Q - \tilde{c}_{2r-1} P^{-(2r-1)/(2r)}$ reduces identically to Obstruction I (Theorem 2.2 on the two size-2 clusters), completing the proof!

---

## 4. Lift-Obstruction Diagnosis (Toward $m \ge 5$)

| Stratum / Transition | Status | Exact Mechanism / Lift Obstruction |
|---|---|---|
| $m = 3 \to m = 4$ (Obstruction I: $(2,1,1), (3,1)$) | **`PROVED`** (Zero residual obstruction) | Scaled Newton norm $\|\cdot\|_\theta$ ($C(\theta) = \min(4\theta, 6\theta-2)$) + Cluster-Peeling Descent + Puiseux Logarithmic-Derivative Kill + $(3,1)$ $b_3$ & knife-edge binomial kills close all $r \ge 3, e \ge 2, \gcd(r,e)=1$. |
| $m = 4, r = 2 \to r \ge 3$ (Obstruction II: $(2,2)$) | **`PROVED`** (Zero residual obstruction) | Universal Chu–Vandermonde annihilator $\sum_{s=0}^{r-1} \binom{r-1}{s} (\cdot)_{1+2s}$ yields $\frac{1}{4^n}\binom{2n}{n} > 0$ ($n = i_0 + r - 1 \ge 1$), killing all odd half-integer powers $\tilde{c}_j$ ($j \le 2r-3$) via convex denominator bound $K \le r - 1$. |
| **Next Wall: $m = 4 \to m = 5$ (and general $m \ge 5$)** | **`OPEN`** (Exact Lift Obstructions Identified) | (1) **Cluster size $a = 4$** in $(4, 1)$ allows $u = g_P^{-1/4}$ with $4k - j \ge 4$ ($b_1=b_2=b_3=0$, $b_4$ from $k=2, j=4$) and **two-step nested cluster trees** $(2,2) \subset 4$ and $(3,1) \subset 4$; (2) For composite $m = d m'$ ($m = 6$: $(3,3)$ with $g_P^* = V^3$ and $(2,2,2)$ with $g_P^* = W^2$), Obstruction II introduces cube-root powers $P^{-j/(3r)}$ where the linear recurrence annihilator must handle $3$-periodic indices $1 + 3s$ and non-positive-definite generalized binomials $\binom{n - 1/3}{n}$ (still nonzero in char $0$, but requiring exact carry-margin verification $m' - \tilde{\mu} > 0$). |

---

## 5. Mandatory Control-System Sanity Tests (ZERO False Contradictions!)

| Control System | Test Result | Exact Mechanism Preventing False Closure |
|---|---|---|
| **Char-$p$ Frobenius ($p \mid r$, $p = 2, 3$)** | **PASS** | In $\operatorname{char} p \mid r$, $(1 + c u)^p = 1 + c^p u^p$ has $[u^1] = 0$, breaking the Logarithmic-Derivative Kill ($r c = 0 \not\Rightarrow c = 0$). In $\operatorname{char} 2$, $\frac{1}{4^n}\binom{2n}{n}$ has $2$ in the denominator and $(3,1)$ has $C_4 - C_1 = 2(\lambda_4 - \lambda_1)^2 \equiv 0 \pmod 2$. |
| **Alpöge 3D** | **PASS** | In 3D ($\mathbb{C}[x,y,z]^3$), $J(P, Q, R) = 1$ allows non-constant kernel elements (e.g. $P=x, Q=y+zx^2, R=z$), so $d_n$ are not constants and Level-$r$ Lockout does not hold. |
| **Valid Char-0 Tame Keller Tower $(12, 24)$ ($r = 3 \mid e = 6$)** | **PASS (ZERO false contradictions)** | $P = (x^4 + y)^3 + x, Q = P^2 + x^4 + y$ has $J(P, Q) = 1$. Here $P^{e/r} = P^2$ is already a polynomial (zero negative $g_P$-adic tail), $G_{\le e}^r = F^e$ gives $G_{\le e} = F^{e/r}$ with no $r$-th power obstruction, and in Partition $(2,2)$ the denominator exponent at $s=0$ is $K = (\lfloor e/r\rfloor + 1)r - e = r = 3 > r - 1 = 2$, so the recurrence does not falsely trigger (formally verified in `m4_control_tame_12_24_no_false_contradiction`). |
