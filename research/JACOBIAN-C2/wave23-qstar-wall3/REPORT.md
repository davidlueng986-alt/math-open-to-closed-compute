# Wave 23 (`W23-04`): Shattering Wall #3 — Obstruction II Multi-Remainder Cancellation at $\min(r, e) \ge 3, k \ge 3$

**Date**: December 1, 2026  
**Target**: Wall #3 of the `Q* ==> JC_2` siege — Obstruction II Multi-Remainder Cancellation at $\min(r, e) \ge 3, k \ge 3$ (minimal witness: monic $(18, 24)$ at $m = 6, k = 3, m_0 = 2, r = 3, e = 4$, and lift to all $\min(r, e) \ge 3, k \ge 3, \gcd(r, e) = 1$).  
**Verification**: Exact SymPy (`verify_w23_qstar_wall3.py`, zero floats) + pure Lean 4.36.0 core (`JC2QStarWall3W23.lean`, zero imports, zero `sorry`).

---

## 1. Executive Verdict & Epistemic Ledger

| Claim / Milestone | Status | Scope & Exact Mechanism |
|---|---|---|
| **Theorem 1 (Universal Wronskian Pole-Order Ceiling)** | `PROVED` | For ALL $r \ge 2, e \ge 1, \gcd(r, e) = 1$ in char $0$, $P = g_P^r + \sum_{j=1}^{r-1} r_j g_P^{r-1-j}$ with $(r_1, \dots, r_{r-1}) \neq 0$ satisfies **$1 \le D_{\text{pole}}(P^{e/r}) \le r - 1$** unconditionally. Multi-remainder cancellation can **NEVER** push $D_{\text{pole}}$ past $r - 1$. |
| **Theorem 2 (Leading-Form Non-Cancellation Floor)** | `PROVED` | Let $M = \max_{1 \le j \le r-1} \frac{\deg(r_j)}{j+1}$. At least one $s_0 \in \{1, \dots, r-1\}$ has **zero leading-form cancellation**, giving $\max_{1 \le s \le r-1} \deg(C_{e+s} g_P^{-s}) \ge (e + r - 1) M - (r - 1) m$. Whenever $M \ge \frac{(r-1)m}{e+r-1}$ (for $(18, 24)$: $M \ge 2$), a first-window pole of **non-negative total degree** is guaranteed. |
| **Theorem 3 (Weighted-Projective Zero-Dimensionality for ALL $\Phi(P^{1/r})$)** | `PROVED` | For ANY constant linear combination $\Phi(Z) = Z^e + \sum_{j=0}^{e-1} c_j Z^j \in \mathbb{C}[Z]$ ($r \ge 2, \gcd(r, e) = 1$), first-window vanishing $A_1 = \dots = A_{r-1} = 0$ defines a **0-dimensional (finite)** affine variety in $\mathbb{C}^{r-1}$, forcing $(r_1, \dots, r_{r-1}) \in \mathbb{C}^{r-1}$ (constants) $\implies P \in \mathbb{C}[g_P] \implies [P, Q] = c$ impossible. Thus **$1 \le D_{\text{pole}}(\Phi) \le r - 1$ ALWAYS**. |
| **Theorem 4 (UFD Homogeneous Bracket Kill on Cancellation Loci)** | `PROVED` | On EVERY 1-parameter UFD cancellation locus $r_j = \alpha_j u^{j+1}$ (covering ALL $r = 3$ cancellation loci $a r_1^3 = b r_2^2$, including $2 r_1^3 = 9 r_2^2$ for $(18, 24)$ with $r_1 = 18 u^2, r_2 = 36 u^3$, and $r_1^3 = 9 r_2^2$ for $(18, 30)$ with $r_1 = 9 u^2, r_2 = 9 u^3$), $[P, [P^{e/r}]_+] = u^e H(g_P, u) [g_P, u]$, which **NEVER** equals $c \in \mathbb{C}^\times$. |
| **Unconditional Closure of Full `Q* ==> JC_2` at $\min(r, e) \ge 3, k \ge 3$** | `OPEN` | Multi-remainder cancellation is **completely shattered**, but two genuine residual lift obstructions remain: **L1** (low-slope sub-zero-degree regime $0 < M < \frac{(r-1)m}{e+r-1}$) and **L2** (nonzero polynomial defect $R_0 = Q - [\Phi(P^{1/r})]_+ \neq 0$). |

---

## 2. Core Mathematical Proofs

### 2.1 Theorem 1 (`PROVED`): Universal Wronskian First-Window Pole-Order Ceiling

Let $R$ be any integral domain of characteristic $0$ with fraction field $K$, let $r \ge 2$, $e \ge 1$ with $\gcd(r, e) = 1$, and let
$$P(T) = T^r + r_1 T^{r-2} + r_2 T^{r-3} + \dots + r_{r-1} \in R[T]$$
with $(r_1, \dots, r_{r-1}) \neq (0, \dots, 0)$. Write the formal Laurent expansion in $K((T^{-1}))$ as
$$P(T)^{e/r} = S(T) + E(T), \qquad S(T) = [P(T)^{e/r}]_+ \in R[T], \qquad E(T) = \sum_{s=1}^{\infty} C_{e+s} T^{-s}.$$

**Claim**: $E(T) \neq 0$, and $D_{\text{pole}} := \min\{s \ge 1 : C_{e+s} \neq 0\}$ satisfies $1 \le D_{\text{pole}} \le r - 1$.

**Proof**:
1. **Zero-Tail Kill**: If $E(T) \equiv 0$, then $P(T)^{e/r} = S(T) \in K[T]$, so $P(T)^e = S(T)^r$ in the UFD $K[T]$. Since $\gcd(r, e) = 1$, every irreducible factor of $P(T)$ has multiplicity divisible by $r$, so $P(T) = H(T)^r$ for some monic $H(T) = T + a \in K[T]$. Comparing the $T^{r-1}$ coefficient of $P(T)$ ($0$) with $(T + a)^r$ ($r a$) gives $r a = 0$. In characteristic $0$, $a = 0$, so $P(T) = T^r$ and $r_1 = \dots = r_{r-1} = 0$, contradiction.
2. **Wronskian Degree-Order Clash**: Hence $E(T) \neq 0$, with leading term $C_{e+D} T^{-D}$ ($D = D_{\text{pole}} \ge 1$, $C_{e+D} \neq 0$). Differentiating $P(T)^{e/r} = S(T) + E(T)$ in $K((T^{-1}))$ and multiplying by $r P(T)$ yields:
   $$W(T) := e P'(T) S(T) - r P(T) S'(T) = r P(T) E'(T) - e P'(T) E(T).$$
   - The LHS $W(T) \in K[T]$ is a **polynomial** in $T$ (every nonzero term has $T$-exponent $\ge 0$).
   - On the RHS, since $P(T) = T^r + O(T^{r-2})$ and $P'(T) = r T^{r-1} + O(T^{r-3})$:
     $$r P(T) E'(T) - e P'(T) E(T) = -r(e + D) C_{e+D} T^{r - 1 - D} + O(T^{r - 2 - D}).$$
   - In characteristic $0$, $r \ge 2$, $e + D \ge 2$, and $C_{e+D} \neq 0$, so $-r(e + D) C_{e+D} \neq 0$.
   - Because $W(T) \in K[T]$ has no negative $T$-exponents, we must have $r - 1 - D \ge 0$, i.e. **$D \le r - 1$**. $\blacksquare$

**Immediate Consequence**: For every $r \ge 2, e \ge 1$ with $\gcd(r, e) = 1$, the system of $r - 1$ weighted-homogeneous equations $C_{e+1} = C_{e+2} = \dots = C_{e+r-1} = 0$ has **only the trivial solution** $(0, \dots, 0)$ over $\mathbb{C}$ (verified by exact Gröbner bases and Lean 4 for $(3, 4), (3, 5), (4, 5)$, and proved universally by Theorem 1).

---

### 2.2 Theorem 2 (`PROVED`): Leading-Form Non-Cancellation Floor

Let $R = \mathbb{C}[x, y]$, $\deg(g_P) = m$, and define the maximum normalized remainder slope
$$M := \max_{1 \le j \le r-1} \frac{\deg(r_j)}{j + 1}.$$
Let $J := \{j \in \{1, \dots, r-1\} : \deg(r_j) / (j + 1) = M\} \neq \emptyset$, and define the leading-form tuple $\tilde{r}_j := \operatorname{LT}(r_j)$ for $j \in J$ and $\tilde{r}_j := 0$ for $j \notin J$.
Because each $C_{e+s}(r_1, \dots, r_{r-1})$ is weighted-homogeneous of weight $e + s$ under $\operatorname{wt}(r_j) = j + 1$, its homogeneous component of degree $(e + s) M$ is **exactly** $C_{e+s}(\tilde{r}_1, \dots, \tilde{r}_{r-1})$.
Applying Theorem 1 to the nonzero tuple $(\tilde{r}_1, \dots, \tilde{r}_{r-1}) \in \mathbb{C}[x, y]^{r-1}$ guarantees an index $s_0 \in \{1, \dots, r - 1\}$ with $C_{e+s_0}(\tilde{r}_1, \dots, \tilde{r}_{r-1}) \neq 0$, hence:
$$\deg\big(C_{e+s_0} g_P^{-s_0}\big) = (e + s_0) M - s_0 m \ge (e + r - 1) M - (r - 1) m.$$
Whenever $M \ge \frac{(r - 1) m}{e + r - 1}$ (for $(18, 24)$: $M \ge 2$, i.e. $\deg(r_1) \ge 4$ or $\deg(r_2) \ge 6$), the first-window polar tail **cannot** be dropped below degree $0$ by multi-remainder cancellation!

---

### 2.3 Theorem 3 (`PROVED`): Weighted-Projective Zero-Dimensionality for ALL Constant Linear Combinations $\Phi(P^{1/r})$

Let $\Phi(Z) = Z^e + \sum_{j=0}^{e-1} c_j Z^j \in \mathbb{C}[Z]$ ($c_j \in \mathbb{C}$), and write $\Phi(P^{1/r}) = [\Phi(P^{1/r})]_+ + \sum_{s \ge 1} A_s(r_1, \dots, r_{r-1}) g_P^{-s}$.
1. Under $\operatorname{wt}(r_i) = i + 1$, the **unique top weighted-homogeneous component** of $A_s$ is $C_{e+s}$ (weight $e + s$), while every lower $c_j P^{j/r}$ term has weight $j + s < e + s$.
2. By Theorem 1, the common zero locus $V(C_{e+1}, \dots, C_{e+r-1}) \subset \mathbb{C}^{r-1}$ is $\{0\}$.
3. Therefore, in the weighted projective closure $\mathbb{P}(1, 2, 3, \dots, r)$, the subscheme $V(\widetilde{A}_1, \dots, \widetilde{A}_{r-1})$ has **empty intersection** with the hyperplane at infinity $\{z_0 = 0\}$. Hence $V(A_1, \dots, A_{r-1}) \subset \mathbb{C}^{r-1}$ is **0-dimensional (finite)**.
4. Any polynomial map $(x, y) \mapsto (r_1(x, y), \dots, r_{r-1}(x, y)) \in V(A_1, \dots, A_{r-1})$ must be **constant**: $(r_1, \dots, r_{r-1}) \in \mathbb{C}^{r-1}$.
5. Then $P = \psi(g_P) \in \mathbb{C}[g_P]$ with $\deg \psi = r \ge 2$, so $[P, Q] = \psi'(g_P)[g_P, Q] = c \in \mathbb{C}^\times$ is **impossible** (since $\deg(\psi'(g_P)) = (r - 1) m \ge 1$). Thus **$1 \le D_{\text{pole}}(\Phi) \le r - 1$ ALWAYS**.

For $(r, e) = (3, 4)$, the explicit Sylvester resultant (verified in SymPy) is:
$$\operatorname{Res}_{r_2}(A_1, A_2) = 2 r_1 \Big(32 r_1^4 + 168 c_2 r_1^3 + 288 c_2^2 r_1^2 + (81 c_1^2 + 162 c_2^3) r_1 + 243 c_1^2 c_2\Big),$$
with constant nonzero leading coefficient $64$ independent of $(c_1, c_2) \in \mathbb{C}^2$!

---

### 2.4 Theorem 4 (`PROVED`): Exact UFD Parameterization & Homogeneous Bracket Kill

On **any** 1-parameter UFD weighted-homogeneous cancellation locus $r_j = \alpha_j u^{j+1}$ ($u \in \mathbb{C}[x, y]$):
- For $(18, 24)$ ($r = 3, e = 4$) on $2 r_1^3 = 9 r_2^2$: exact UFD parameterization is $r_1 = 18 u^2, r_2 = 36 u^3$ (note: $r_1 = 6 u^2, r_2 = 4 u^3$ gives $432 u^6 \neq 144 u^6$, corrected to $(18 u^2, 36 u^3)$ where $2 \cdot 18^3 = 9 \cdot 36^2 = 11664$). Then:
  - $C_5 = 288 u^5 \neq 0$ ($D_{\text{pole}} = 1$!), $C_6 = 0$, $C_8 = -1296 u^8 = -\frac{1}{81} r_1^4$,
  - $[P, [P^{4/3}]_+] = -4320 u^4 g_P [g_P, u]$ — divisible by $u^4 g_P$, so **NEVER** a nonzero constant $c \in \mathbb{C}^\times$!
- For $(18, 30)$ ($r = 3, e = 5$) on $r_1^3 = 9 r_2^2$: exact UFD parameterization is $r_1 = 9 u^2, r_2 = 9 u^3$. Then:
  - $C_6 = 0$, $C_7 = -135 u^7 \neq 0$ ($D_{\text{pole}} = 2$!), $C_8 = 0$, $C_9 = 495 u^9 = \frac{55}{81} r_2^3$,
  - $[P, [P^{5/3}]_+] = 2835 u^6 [g_P, u]$ — divisible by $u^6$, so **NEVER** a nonzero constant $c \in \mathbb{C}^\times$!
- **All-$r$ Generalization**: For any $r \ge 3, e \ge 1, \gcd(r, e) = 1$, on $r_j = \alpha_j u^{j+1}$, both $P(g_P, u)$ and $S(g_P, u) = [P^{e/r}]_+$ are homogeneous in $(g_P, u)$ of degrees $r$ and $e$, and $\deg_{g_P}([P, S]) \le r - 2$. Hence $\frac{\partial(P, S)}{\partial(g_P, u)}$ is homogeneous of degree $r + e - 2$ with $g_P$-degree $\le r - 2$, forcing $u^e \mid [P, S] = u^e H(g_P, u) [g_P, u]$, which can never equal $c \in \mathbb{C}^\times$!

---

## 3. Mandatory Control-System Sanity Tests (ZERO Fake Closure!)

| Control System | Expected Behavior | Result & Exact Separating Invariant |
|---|---|---|
| **Control 1: Char-0 tame $r \mid e$** — $(18, 36)$ at $m = 6, k = 3, r = 3, e = 6$ | **MUST SURVIVE** | **PASS**: $P^{6/3} = P^2 \in R[g_P]$ has $C_{6+s} \equiv 0$ for all $s \ge 1$. Theorem 1 requires $\gcd(r, e) = 1$, which fails ($\gcd(3, 6) = 3$). Valid tame towers survive untouched. |
| **Control 2a: Char-$3$ Frobenius** ($p = 3, r = 3, e = 4$) | **MUST SEPARATE** | **PASS**: In $\mathbb{F}_3[a][T]$, $P = (T + a)^3 = T^3 + a^3$ has $r_1 = 0, r_2 = a^3 \neq 0$, yet $P^{4/3} = (T + a)^4$ has ZERO poles. Theorem 1 fails because $r = 3 \equiv 0 \pmod 3$ breaks both $r a = 0 \implies a = 0$ and $-r(e+D) \neq 0$. |
| **Control 2b: Char-$2$ Frobenius & Pole-Order Breach** ($p = 2$) | **MUST SEPARATE** | **PASS**: (i) At $(r=4, e=5)$, $(T+a)^4 = T^4 + a^4$ has $r_3 = a^4 \neq 0$ and zero poles. (ii) Even at $(r=3, e=4)$ where $2 \nmid r$, $243(C_5, C_6, C_7, C_8) \equiv (0, 0, 0, r_1^4) \pmod 2$, pushing $D_{\text{pole}} = 4 > r - 1 = 2$ because $r(e+D) = 3(4+4) = 24 \equiv 0 \pmod 2$! |
| **Control 3: Alpöge 3D** ($\mathbb{C}[x, y, z]$) | **MUST SEPARATE** | **PASS**: Theorems 1–3 hold over any char-0 UFD (including $\mathbb{C}[x, y, z]$), while the 2D bracket closure separates sharply: in $\mathbb{C}[x, y, z]$, $P = y^3 + z y, S = [P^{4/3}]_+$ satisfy $[P, S]_{x,y} = 0$ without $P \in \mathbb{C}[h]$ because $\operatorname{tr.deg} \mathbb{C}(x, y, z) = 3$. |

---

## 4. Honest Lift-Obstruction Diagnosis (`OPEN`)

Multi-remainder cancellation itself is **completely shattered** by Theorems 1–4: no combination of $r - 1$ remainders (even with arbitrary constant linear combinations $\Phi(P^{1/r})$) can push $D_{\text{pole}}$ past $r - 1$ or cancel the top leading-form degree across all first-window poles $1 \le s \le r - 1$.

However, lifting Theorems 1–4 to an unconditional proof of `Q* ==> JC_2` at $\min(r, e) \ge 3, k \ge 3$ hits **two sharply localized residual obstructions**:

1. **Lift Obstruction L1 (Low-Slope Sub-Zero-Degree Window: $0 < M < \frac{(r - 1) m}{e + r - 1}$)**:
   - Theorem 2 guarantees a non-negative total-degree first-window pole whenever $M \ge \frac{(r-1)m}{e+r-1}$ (for $(18, 24)$: $M \ge 2$).
   - When $0 < M < \frac{(r-1)m}{e+r-1}$ (e.g., for $(18, 24)$: $\deg(r_1) \le 3, \deg(r_2) \le 5$), even a **single** nonzero remainder (with zero multi-remainder cancellation, e.g. $r_2 = 0, \deg(r_1) = 3$) already has $D_{\text{pole}} = 2$ with total degree $6 M - 12 = -3 < 0$.
   - Closing L1 requires a **lower bound on the remainder slope $M$** (or direct Jacobian/Newton-polygon descent when $\deg(P - g_P^r)$ is small relative to $(r - 1) m$).
2. **Lift Obstruction L2 (Nonzero Polynomial Defect $R_0 = Q - [\Phi(P^{1/r})]_+ \neq 0$)**:
   - The identity $[P, \Phi_-] = -[P, [\Phi(P^{1/r})]_+] \in \mathbb{C}[x, y]$ holds automatically for *every* polynomial $P$ (even non-Jacobian polynomials), so polynomiality of $[P, \Phi_-]$ alone imposes no constraint.
   - In the exact bracket equation $[P, R_0] - c = [P, \Phi_-]$, the RHS has $g_P$-degree $r - 1 - D_{\text{pole}} \in \{0, \dots, r - 2\}$. When $R_0 \neq 0$, $[P, R_0]$ can cancel the positive-degree part of $[P, \Phi_-]$.
   - Closing L2 requires coupling our first-window survival $1 \le D_{\text{pole}} \le r - 1$ to an external upper bound on $\deg([P, R_0])$ (from `W22-03`'s vector annihilator / Abhyankar–Moh–Appelgate–Onishi Newton-polygon defect bounds) forcing $\deg([P, R_0]) < \deg([P, \Phi_-])$.
