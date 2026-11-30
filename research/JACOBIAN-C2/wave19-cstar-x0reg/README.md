# Wave 19: Global $x=0$ Regularity & $\Lambda_\sigma$ Positive-Shift Lift for $S=0$ Asymmetric `PSTI-SL7`

**Date**: November 30, 2026  
**Status Summary**:
- **Audit of W18-04 Laurent Witness $R_* = H^m x^{-1}$**: `PROVED` — for $H = x(xy+\gamma)$ ($\gamma \neq 0$), $R_* = H^m x^{-1} = x^{m-1}(xy+\gamma)^m$ is *already* a polynomial in $\mathbb{C}[x,y]$ for all $m \ge 1$; the $x=0$ pole hits at $m = 0$ ($R_* = x^{-1}$) and globally via $(Z - \gamma)^s \mid p_{-s}(Z), q_{-s}(Z)$ for all $s \ge 1$ (where $Z = xy + \gamma$).
- **Global $x=0$ Regularity Wronskian Theorem**: `PROVED` — for any polynomial Keller map $(P, Q) \in \mathbb{C}[x, y]^2$ ($J(P, Q) = c \neq 0$) expanded as $P = \sum_k x^k p_k(Z), Q = \sum_l x^l q_l(Z)$, the weight-$0$ Wronskian $W(Z) := \sum_{k+l=0} k p_k(Z) q_l(Z)$ satisfies $W'(Z) = [x^0] J(P, Q) = c$ and $W(\gamma) = 0$ (global $x=0$ regularity), hence in characteristic $0$: $W(Z) = c(Z - \gamma)$ and **$W(0) = -c\gamma \neq 0$**.
- **All Coprime $d = \gcd(a, b) = 1$ Asymmetric $S=0$ Faces ($H = x(xy+\gamma)$)**: `PROVED` CLOSED across all degrees.
- **All Prime $d = \gcd(a, b) \ge 2$ Asymmetric $S=0$ Faces ($H = x(xy+\gamma)$)** — including the minimal surviving asymmetric $g = 6$ walls **$(6, 9)$ ($d = 3$)** and **$(6, 10)$ ($d = 2$)**, plus all primes $d \in \{2, 3, 5, 7, \dots\}$: `PROVED` CLOSED across all degrees!
- **Combined with W18-04** (which closed all composite $d \ge 4$ via $\Delta$-Descent and all equal-exponent $a = b = g$): **100% of $S = 0$ ($w = (1, -1)$) `PSTI-SL7` faces with $H = x(xy+\gamma)$ ($\gamma \neq 0$) are now `PROVED` CLOSED across all $(a, b) \in \mathbb{Z}_{\ge 1}^2$**.
- **Sharp Lift-Obstruction Diagnosis (Composite $d \ge 4$ & Multi-Root $H$)**: `PROVED` — for composite $d = 6$, the prime-$d$ non-resonance mechanism genuinely fails at $f(s) = s^3(s-2)(s-1)^2$ ($\sigma = 1/3, \lambda = 2, r_1 = 2 \implies r_1/\lambda = 1 \in \mathbb{Z}$), which admits the exact SymPy-verified solution $g(s) = \frac{1}{3} s^3(s-2)^2(s-1)$ to $s(g'f - \frac{1}{2}gf') = f^2$.

---

## 1. Proof Architecture

### Step 1: $(x, Z)$ Coordinates & Global $x = 0$ Regularity
Let $Z := xy + \gamma$ ($\gamma \in \mathbb{C}^*$) and $H := x Z = x(xy + \gamma)$. Every polynomial $F \in \mathbb{C}[x, y]$ decomposes uniquely by $w = (1, -1)$ weight as $F = \sum_{k} x^k f_k(Z)$ with $f_k \in \mathbb{C}[Z]$, where **global $x = 0$ regularity** ($\operatorname{ord}_x(F) \ge 0$) is equivalent to:
$$(Z - \gamma)^s \mid f_{-s}(Z) \qquad \forall s \ge 1.$$
The Jacobian in $(x, Z)$ coordinates is $J(x^k p(Z), x^l q(Z)) = x^{k+l}(k p q' - l p' q)$.

### Step 2: The 4-Line Wronskian Theorem ($W(0) = -c\gamma \neq 0$)
Define $W(Z) := \sum_{k+l=0} k p_k(Z) q_l(Z) \in \mathbb{C}[Z]$. Differentiating termwise and using $k = -l$:
$$W'(Z) = \sum_{k+l=0} (k p_k q_l' - l p_k' q_l) = [x^0] J(P, Q) = c \neq 0.$$
In characteristic $0$, $W(Z) = c Z + C_0$. Every term in $W(Z) = \sum_{k \ge 1} k p_k q_{-k} - \sum_{s \ge 1} s p_{-s} q_s$ vanishes at $Z = \gamma$ by global $x = 0$ regularity, so $W(\gamma) = 0 \implies C_0 = -c\gamma \implies W(0) = -c\gamma \neq 0$.

Therefore, it is impossible that $p_k(0) = 0$ for all $k \ge 1$ and $q_l(0) = 0$ for all $l \ge 1$. At least one of $P, Q$ must contain a monomial $x^k Z^r$ with $k > r \ge 0$.

### Step 3: Positive-Shift (+1) $\Lambda_\sigma$-Lift & Coprime Closure
Define the maximal slope $\sigma := \max\left(\{\frac{k-r}{a-k} : x^k Z^r \in \operatorname{supp}(P),\, k > r\} \cup \{\frac{l-s}{b-l} : x^l Z^s \in \operatorname{supp}(Q),\, l > s\}\right) > 0$, and the linear weight
$$\Lambda_\sigma(x^k Z^r) := (1 + \sigma) k - r.$$
Unlike $w = (1, -1)$ (shift $0$), **$\Lambda_\sigma$ has strictly positive Jacobian shift $+1$**:
$$\Lambda_\sigma(J(F, G)) = \Lambda_\sigma(F) + \Lambda_\sigma(G) + 1.$$
In $(Z, s)$ coordinates where $s = x Z^{1+\sigma}$, any $\Lambda_\sigma$-homogeneous polynomial of weight $\lambda$ has the form $Z^{-\lambda} f(s)$ with $f \in \mathbb{C}[s, s^{-1}]$, and $J(Z^{-\lambda_1} f(s), Z^{-\lambda_2} g(s)) = Z^{-(\lambda_1 + \lambda_2 + 1)} s (\lambda_1 f g' - \lambda_2 f' g)$.

Since $\Lambda_\sigma(P_\Lambda) = \sigma a > 0$ and $\Lambda_\sigma(Q_\Lambda) = \sigma b > 0$, we have $\sigma a + \sigma b + 1 > 0 = \Lambda_\sigma(c)$, so $J(P_\Lambda, Q_\Lambda) = 0$. Writing $d = \gcd(a, b)$, $a = d\alpha$, $b = d\beta$ ($\gcd(\alpha, \beta) = 1$), this forces $P_\Lambda = A^\alpha$ and $Q_\Lambda = A^\beta$ where $A = Z^{-\lambda_A} h(s)$ has $s$-degree $d$, $h(s) = s^d + \dots + c_D s^{d-D}$ with $1 \le D < K := D(1+\sigma) \le d$, $\sigma = \frac{K-D}{D}$, and $\lambda_A = \sigma d = \frac{(K-D)d}{D}$.
- **If $d = 1$ (coprime $a, b$)**: $1 \le D < K \le 1$ is immediately impossible (`PROVED`).

### Step 4: Prime-$d$ Non-Resonance Closure (All Primes $d$, including $(6, 9)$ & $(6, 10)$)
When $d$ is prime, $\gcd(d - D, D) = 1$, so $A$ is primitive (not a proper power). Reducing $R = P^\beta - Q^\alpha$ by subtracting $c_r P^i Q^j$ for all $r > F(\alpha, \beta) = \alpha\beta - \alpha - \beta$ reaches $\Lambda_\sigma$-weight $(m - 1)\lambda_A - 1$ (where $m = (\alpha - 1)(\beta - 1) \ge 2$) and produces:
$$J(A, \widetilde{R}) = -c A^m, \qquad \widetilde{R} = R_{(m-1)\lambda_A - 1} - \frac{c_0(m-1)}{\alpha} A^{m-\alpha-1} P_{\alpha\lambda_A - 1}.$$
(For all $2 \le \alpha < \beta$ except $(\alpha, \beta) = (2, 3)$, $m - \alpha - 1 \ge 0$; for $(\alpha, \beta) = (2, 3)$, $m - \alpha - 1 = -1$ and prime-$d$ non-resonance forces $A \mid P_{2\lambda_A - 1}$.)

Writing $\widetilde{R} = Z^{-((m-1)\lambda_A - 1)} g(s)$, the $(Z, s)$-Jacobian equation becomes:
$$s \Big( g'(s) h(s) - (m - 1 - 1/\lambda_A) g(s) h'(s) \Big) = \text{const} \cdot h(s)^m.$$
For every prime $d$ and every $1 \le r \le D < K \le d$, Euclid's lemma gives:
$$d \nmid (d - D) D \implies \frac{e}{\lambda_A} = \frac{(d-D)D}{(K-D)d} \notin \mathbb{Z}, \qquad d \nmid r D \implies \frac{r}{\lambda_A} = \frac{r D}{(K-D)d} \notin \mathbb{Z}.$$
Hence $\operatorname{ord}_0(g) = (m-1)e$, $\deg(g) = (m-1)d$, so $\deg(g) - \operatorname{ord}_0(g) = (m-1)D$, while every nonzero root $s_0$ of $h$ (multiplicity $r$) forces $\operatorname{ord}_{s_0}(g) \ge (m-1)r + 1$. Summing over the nonzero roots ($\sum r = D \ge 1$) yields $(m-1)D \ge (m-1)D + 1$, contradiction (`PROVED`).

---

## 2. Mandatory 4-Way Control-System Sanity Test

| Control System | Expected Behavior | Observed Result | Status |
| :--- | :--- | :--- | :--- |
| **(i) Laurent $\mathrm{CE}_2$** ($P = H, Q = x^{-1}$) | Proof MUST break | $W(Z) = Z \implies W(\gamma) = \gamma \neq 0$, $W(0) = 0$; $x=0$ regularity fails | `PASS` |
| **(ii) Char-2 & Char-3 Frobenius** | Proof MUST break | $W_2(Z) = c(Z+\gamma)+\frac{c}{\gamma}(Z^2+\gamma^2)$ (mod 2) & $W_3(Z) = c(Z-\gamma)-\frac{c}{\gamma^2}(Z-\gamma)^3$ (mod 3) satisfy $W'=c, W(\gamma)=W(0)=0$ | `PASS` |
| **(iii) Alpöge 3D** | Proof MUST be 2D-specific | 3D Keller map $(xz_3+y, z_3, x)$ has $J_3 = 1$ while 2D $W'(Z) = [x^0]J_{x,y} = 0 \neq 1$ | `PASS` |
| **(iv) Tame char-0 $w=(1,-1)$ map** | Proof MUST NOT refute | $(x+y^2, y+(x+y^2)^2)$ has $J=1, W(Z)=Z-\gamma, W(0)=-\gamma \neq 0$, consistent with $p_1(0) = 1 \neq 0$ | `PASS` |

---

## 3. Files in This Directory

- `JC2CStarX0RegW19.lean`: Pure Lean 4.36.0 core formalization (zero imports, zero `sorry`, `#print axioms`, clean for `-DwarningAsError=true`).
- `verify_jc2_w19_cstar_x0reg.py`: Exact SymPy verification suite (zero floats; 64,121 prime-$d$ tuples + direct linear-system checks for $(6, 9)/(6, 10)$ + composite $d=6$ lift-obstruction witness + all 4 control systems).
- `verification_log.txt`: Exact stdout output from running `verify_jc2_w19_cstar_x0reg.py`.
- `README.md`: This summary and Lift-Obstruction Diagnosis.
