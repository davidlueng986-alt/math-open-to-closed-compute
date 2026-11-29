# Wave 15 (`JC2` 7-Domain OR-Gate #7) — Problem `C* / PSTI` (`EQUIV-C-STAR-PSTI`): Attack on Atomic Open Leaf `PSTI-SL7-NONCOPRIME-COMB`

**Date:** November 29, 2026  
**Target Leaf:** `PSTI-SL7-NONCOPRIME-COMB` — polynomial Keller pairs $(P, Q) \in K[x,y]^2$ ($\operatorname{char} K = 0$, $J(P, Q) = 1$) with $\gcd(\deg P, \deg Q) > 1$ and monomial leading form $\operatorname{in}_{(1,1)}(P) = c x^a y^b$ ($a, b \ge 1$).  
**Frontier Inherited (Not Re-Proved):** 5-way `PSTI <=> JC_2` equivalence and `SL-1..SL-6` (`research/JACOBIAN-C2/wave11-agent-3/README.md`, commit `5f972485a028a778f3cb590d75de4b7c2111b30b`) + W14-05 Theorem 7 (`JC2NodeIII3W14.lean`: $\operatorname{in}_w(P) = c x^A y^B$ with $A, B \ge 1$ forces non-LND unbounded Poisson-comb growth).

---

## 1. Executive Verdict on `PSTI-SL7-NONCOPRIME-COMB`

| Claim / Sub-Family | Status | Mechanism |
|---|---|---|
| **Exact Poisson-comb growth dichotomy** ($\operatorname{in}_{(1,1)}(P) = c x^a y^b, a,b \ge 1 \implies D_P$ non-LND) | **PROVED** | Exact nonzero factorial-product formula on $x$ (if $a \ge b$) or $y$ (if $b \ge a$); no polynomial automorphism can have $\operatorname{in}_{(1,1)}(P) = c x^a y^b$ ($a, b \ge 1$). |
| **Theorem A**: $\gcd(a, b) = 1$ (covers exact CE2 exponent $(2, 1)$, all $\min(a, b) = 1$, and $(1, 1)$) | **PROVED** | Leading Jacobian vanishing in $K[x,y]$ ($\deg Q \ge 1$) forces $(a+b) \mid \deg Q$ and $\operatorname{in}_{(1,1)}(Q) = c' (x^a y^b)^k$; Euclidean reduction $Q \mapsto Q - \lambda P^k$ descends to $\deg Q = 1$, which is impossible in $\operatorname{char} 0$. |
| **Theorem B**: Divisibility cases ($\deg P \mid \deg Q$ or $\deg Q \mid \deg P$, i.e. $g \mid k$ or $k \mid g$) | **PROVED** | Writing $g = \gcd(a,b), a_0 = a/g, b_0 = b/g$, leading proportionality forces $\operatorname{in}_{(1,1)}(Q) = c' (x^{a_0} y^{b_0})^k$; elementary reductions eliminate all $g \mid k$ and $k \mid g$, reducing `PSTI-SL7` to $g, k \ge 2$, $g \nmid k$, $k \nmid g$. |
| **Theorem C & D**: Equal exponents $a = b = g$ with $\gcd(g, k) = 1$ (closes ALL prime $a = b = p$ for arbitrary $\deg Q$, including $(2,2), (3,3), (5,5), \dots$) | **PROVED** | 4-step **Quasihomogeneous UFD Factorization + Negative-Weight Diagonal Collapse**: (1) positive-weight $H^g$ rigidity forces $\operatorname{supp}(P) \subseteq [0,g]^2, \operatorname{supp}(Q) \subseteq [0,k]^2$; (2) axis weights $(1,0), (0,1)$ + translation force lower terms into $[0,g-1]^2$; (3) negative-component weight $w = (u,-v)$ ($u > v > 0$, $u - v > 0$) forces $H = xy$, collapsing $\operatorname{supp}(P)$ to the diagonal $i = j$; (4) $P = f(xy) \implies f'(xy) \mid J(P, Q) = 1$, impossible since $\deg f'(xy) = 2g - 2 \ge 2$. |
| **Half-Rectangle Containment** for $b_0 = 1$ (arbitrary $a_0 \ge 1$) and $\gcd(g, k) = 1$ | **PROVED** | No multiple of $g$ lies in $(g a_0, g(a_0 + 1))$, forcing $\deg_x(P) = g a_0$ and $\deg_x(Q) = k a_0$. |
| **Full `PSTI-SL7-NONCOPRIME-COMB`** (remaining open core: $g, k \ge 2$, $g \nmid k, k \nmid g$, with either $\gcd(g, k) > 1$ or $\max(a_0, b_0) \ge 2$) | **OPEN** | Equivalent to ruling out the two-point-at-infinity monomial-leading normal form of general `JC_2` counterexamples (see Section 4 Lift-Obstruction Diagnosis). |

---

## 2. Abdesselam / BCW Feynman-Tree Inversion Analysis (Polynomial $K[x,y]$ vs. Laurent CE2)

For a normalized Keller map $F(u, v) = (u, v) - H(u, v)$ ($H$ of order $\ge 2$, $\det DF = 1$), the formal inverse $G(U, V) = (U, V) + \sum_{m \ge 2} G_{(m)}(U, V)$ is given by the Bass–Connell–Wright / Abdesselam rooted-tree expansion $G_{(m)} = \sum_{T} \frac{1}{|\operatorname{Aut}(T)|} P_T(H)$.

- **What happens on Laurent CE2 ($P = x^2 y, Q = x^{-1}$)** (`PROVED` via exact SymPy recursion to $m = 6$):
  Shifting to $(1, 1)$ ($x = 1 + u, y = 1 + v$) and normalizing $DF(0, 0) = I$ gives $F_1 = -(Q(1+u, 1+v) - 1) = \sum_{k \ge 1} (-1)^{k-1} u^k$ and $F_2 = (P(1+u,1+v) - 1) + 2(Q(1+u,1+v) - 1)$. Its exact formal inverse is:
  $$G_1(U, V) = (1 - U)^{-1} - 1 = \sum_{m=1}^{\infty} U^m, \qquad G_2(U, V) = (1 + V + 2U)(1 - U)^2 - 1.$$
  Thus $G_{1,(m)} = U^m \ne 0$ for **all** $m \ge 1$ (**PSTI fails**: no tree-sum cancellation for $m > d$), while $G_{2,(m)} = 0$ for $m \ge 4$.
- **Why CE2 succeeds in $K[x, x^{-1}, y]$ while failing in $K[x, y]$** (`PROVED`):
  In $K[x, y]$, every non-constant mate $Q$ has $\deg_{(1,1)}(Q) \ge 1$, so $\deg P + \deg Q - 2 \ge (a+b) + 1 - 2 = a + b - 1 \ge 1 > 0$. This forces $J(\operatorname{in}_{(1,1)} P, \operatorname{in}_{(1,1)} Q) = 0$. On Laurent CE2, $Q = x^{-1}$ has $\deg_{(1,1)}(Q) = -1$, making $\deg P + \deg Q - 2 = 3 + (-1) - 2 = 0$, so $J(\operatorname{in} P, \operatorname{in} Q) = 1 \ne 0$ and the leading-form proportionality identity is completely bypassed.
- **Exact Poisson-Comb Mechanism** (`PROVED`):
  For $\operatorname{in}_{(1,1)}(P) = c x^a y^b$ ($a, b \ge 1$):
  - If $a \ge b$, then $D_{x^a y^b}^n(x) = (-1)^n \bigl(\prod_{r=0}^{n-1} (r(a-b)+b)\bigr) x^{1 + n(a-1)} y^{n(b-1)} \ne 0$ for all $n \ge 0$.
  - If $b \ge a$, then $D_{x^a y^b}^n(y) = \bigl(\prod_{r=0}^{n-1} (r(b-a)+a)\bigr) x^{n(a-1)} y^{1 + n(b-1)} \ne 0$ for all $n \ge 0$.
  Hence $D_P$ is never LND on $K[x, y]$, so no polynomial automorphism (equivalently, no map with $G_{(m > d)} \equiv 0$) can have $\operatorname{in}_{(1,1)}(P) = c x^a y^b$ ($a, b \ge 1$).

---

## 3. Proofs of Theorems A, B, C, D

### Theorem A (`PROVED`): Complete Impossibility for $\gcd(a, b) = 1$
Let $P, Q \in K[x, y]$ ($\operatorname{char} K = 0$) with $J(P, Q) = 1$ and $\operatorname{in}_{(1,1)}(P) = c x^a y^b$ ($c \ne 0, a, b \ge 1, \gcd(a, b) = 1$).
1. Since $Q$ is non-constant, $d_Q = \deg_{(1,1)}(Q) \ge 1$, so $(a+b) + d_Q - 2 \ge 1 > 0$, forcing $J(c x^a y^b, \operatorname{in}_{(1,1)} Q) = 0$.
2. For each monomial $x^i y^j$ in $\operatorname{in}_{(1,1)}(Q)$ ($i+j = d_Q$), $J(x^a y^b, x^i y^j) = (aj - bi) x^{a+i-1} y^{b+j-1} = 0$ forces $a j = b i$.
3. Because $\gcd(a, b) = 1$, $a j = b i \implies i = a k, j = b k$ for $k = \gcd(i, j) \ge 1$, so $(a+b) \mid d_Q$ and $\operatorname{in}_{(1,1)}(Q) = c' (x^a y^b)^k$.
4. In particular, $d_Q = 1$ is impossible (since $a + b \ge 2$ cannot divide $1$; directly, $J(c x^a y^b, \alpha x + \beta y) = 0 \implies \beta a = \alpha b = 0 \implies \alpha = \beta = 0$).
5. For $d_Q \ge 2$, replace $Q \leftarrow Q - \frac{c'}{c^k} P^k$, which preserves $J(P, Q) = 1$ and strictly lowers $d_Q$. By strong induction on $d_Q$, no polynomial Keller mate $Q$ can exist. $\square$

*(This unconditionally closes $(a, b) = (2, 1)$ — the exact CE2 exponent — as well as all $\min(a, b) = 1$ and $(a, b) = (1, 1)$.)*

### Theorem B (`PROVED`): Leading Proportionality & Divisibility Reduction
For general $a, b \ge 1$, let $g = \gcd(a, b)$, $a_0 = a/g$, $b_0 = b/g$, $d_0 = a_0 + b_0 \ge 2$. The same leading-Jacobian calculation forces $\operatorname{in}_{(1,1)}(Q) = c' (x^{a_0} y^{b_0})^k$ ($k \ge 1$), $\deg P = g d_0$, $\deg Q = k d_0$, and $\gcd(\deg P, \deg Q) = \gcd(g, k) d_0 \ge 2$. Whenever $g \mid k$ (resp. $k \mid g$), the elementary reduction $Q \leftarrow Q - \lambda P^{k/g}$ (resp. $P \leftarrow P - \mu Q^{g/k}$) strictly lowers $\max(\deg P, \deg Q)$ while preserving $J(P, Q) = 1$. Since $\deg \le 1$ is impossible, any remaining counterexample must reduce to $g^* \ge 2, k^* \ge 2, g^* \nmid k^*, k^* \nmid g^*$. $\square$

### Theorem C & D (`PROVED`): Complete Closure of $a = b = g$ with $\gcd(g, k) = 1$ (All Prime $a = b = p$)
Let $\operatorname{in}_{(1,1)}(P) = c x^g y^g$, $\operatorname{in}_{(1,1)}(Q) = c' x^k y^k$ with $g, k \ge 2$, $\gcd(g, k) = 1$.

**Quasihomogeneous Jacobian UFD Lemma:** For any weight $w = (u, v) \in \mathbb{Z}^2$ with $D = u + v \ne 0$ (even if $v < 0$!), if $F, G \in K[x, y]$ are $w$-quasihomogeneous of $w$-degrees $g D, k D$ with $\gcd(g, k) = 1$ and $J(F, G) = 0$, then Euler's identities $u x F_x + v y F_y = g D F$ and $u x G_x + v y G_y = k D G$ combine with $F_x G_y - F_y G_x = 0$ to yield $g F G_y = k F_y G$ and $g F G_x = k F_x G$, so $\partial_x(G^g / F^k) = \partial_y(G^g / F^k) = 0$. In $\operatorname{char} K = 0$, $G^g = \lambda F^k$ in the UFD $K[x, y]$; since $\gcd(g, k) = 1$, $F = \alpha H^g$ and $G = \beta H^k$ for a $w$-quasihomogeneous polynomial $H \in K[x, y]$ of $w$-degree $D$.

1. **Step 1 (Square Containment $\operatorname{supp}(P) \subseteq [0, g]^2$, $\operatorname{supp}(Q) \subseteq [0, k]^2$):**
   If $P$ has a monomial $(i, j)$ with $i > g$ or $Q$ has $(i', j')$ with $i' > k$, let $r = u/v = \min(\min_{i>g} \frac{g-j}{i-g}, \min_{i'>k} \frac{k-j'}{i'-k}) > 1$ ($u > v > 0$). Then $w = (u, v)$ gives $\deg_w(P) = g(u+v)$, $\deg_w(Q) = k(u+v)$, $\deg_w P + \deg_w Q - (u+v) = (g+k-1)(u+v) > 0$, so $J(\operatorname{in}_w P, \operatorname{in}_w Q) = 0$. Thus $\operatorname{in}_w(P) = \alpha H^g$ with $H$ of $w$-degree $u+v$ containing both $xy$ and a monomial $(i', j')$ with $i' \ge 2$. But $u i' + v j' \ge 2u > u + v$, contradiction! By $x \leftrightarrow y$ symmetry, $\operatorname{supp}(P) \subseteq [0,g]^2$ and $\operatorname{supp}(Q) \subseteq [0,k]^2$.
2. **Step 2 (Axis Weights $(1,0), (0,1)$ & Translation):**
   Applying the UFD lemma to $w = (1, 0)$ ($D = 1$) and $w = (0, 1)$ ($D = 1$) forces $\operatorname{in}_{(1,0)}(P) = c x^g (y - y_0)^g$ and $\operatorname{in}_{(0,1)}(P) = c (x - x_0)^g y^g$. Translating $(x, y) \mapsto (x + x_0, y + y_0)$ preserves $J(P, Q) = 1$ and the square bounds while killing all $(g, j)$ ($j < g$) and $(i, g)$ ($i < g$) in $P$ (and similarly in $Q$). Thus all non-leading monomials of $P$ lie in $[0, g-1]^2$ (and of $Q$ in $[0, k-1]^2$).
3. **Step 3 (Negative-Component Weight $w = (u, -v)$, Diagonal Collapse):**
   If any monomial of $P$ has $i > j$ or any monomial of $Q$ has $i' > j'$, let $s = u/v = \max(\max_{i<g, i>j} \frac{g-j}{g-i}, \max_{i'<k, i'>j'} \frac{k-j'}{k-i'}) > 1$ ($u > v > 0$). For $w = (u, -v)$, $D = u - v \ge 1 > 0$, $\deg_w(P) = g(u-v)$, $\deg_w(Q) = k(u-v)$, and $(g+k-1)(u-v) > 0$, so $J(\operatorname{in}_w P, \operatorname{in}_w Q) = 0$. Thus $\operatorname{in}_w(P) = \alpha H^g$ with $\operatorname{supp}(H) \subseteq [0, 1]^2$ and $H$ of $w$-degree $u - v$. Checking all $(i', j') \in [0, 1]^2$: $i' = 0 \implies -v j' \le 0 < u - v$, and $i' = 1 \implies u - v j' = u - v \implies j' = 1$. Hence $H = xy$ is a monomial, contradicting the existence of a second monomial on the $w$-face! By $x \leftrightarrow y$ symmetry (with $w = (-v, u)$), every monomial of $P$ satisfies $i = j$.
4. **Step 4 (Contradiction):**
   Thus $P = f(xy) \in K[xy]$ with $\deg f = g \ge 2$, giving $1 = J(P, Q) = f'(xy) J(xy, Q)$. Since $\deg f'(xy) = 2g - 2 \ge 2$, $f'(xy)$ is not a unit in $K[x, y]$, contradiction. $\square$

*(Corollary: For every prime $p \ge 2$, $\operatorname{in}_{(1,1)}(P) = c x^p y^p$ is unconditionally impossible for ANY $\deg Q$, since either $p \mid k$ [closed by Theorem B] or $\gcd(p, k) = 1$ [closed by Theorem D]!)*

---

## 4. Sharp Lift-Obstruction Diagnosis (What Remains `OPEN` in `PSTI-SL7-NONCOPRIME-COMB`)

Theorem D cannot be naively lifted to full `PSTI-SL7-NONCOPRIME-COMB` due to **two exact, witnessed algebraic obstructions** (both verified symbolically in SymPy and formalized in Lean 4):

1. **Obstruction 1 — Non-Coprime $(g, k)$ with $d = \gcd(g, k) > 1$ (smallest case: $a = b = 4, k = 6$, $\deg P = 8, \deg Q = 12$):**
   When $d = \gcd(g, k) > 1$, the Quasihomogeneous UFD Lemma only factors $\operatorname{in}_w(P) = \alpha H^{g/d}$ where $H$ has top vertex $(d, d)$ instead of $(1, 1)$. For $d = 2$, $H = x^2 y^2 + x^3$ is $(2, 1)$-quasihomogeneous of weight $6$, and $F = H^2 = x^4 y^4 + 2 x^5 y^2 + x^6$, $G = H^3$ satisfy $J(F, G) = 0$ with $\operatorname{in}_{(1,1)}(F) = x^4 y^4$ yet protrude past $x = 4$ to $(6, 0)$.
2. **Obstruction 2 — Asymmetric Primitive Ratio $\max(a_0, b_0) \ge 2$ with $g \ge 2$ (smallest case: $(a_0, b_0) = (2, 1)$, $g = 2, k = 3$, $\deg P = 6, \deg Q = 9$):**
   Even when $\gcd(g, k) = 1$, for $(a_0, b_0) = (2, 1)$ and $w = (1, 2)$, $H = x^2 y + y^2 = y(x^2 + y)$ has $w$-degree $4 = w(2, 1)$ and protrudes past $y = 1$ to $(0, 2)$, so $F = H^2 = x^4 y^2 + 2 x^2 y^3 + y^4$, $G = H^3$ satisfy $J(F, G) = 0$ with $\operatorname{in}_{(1,1)}(F) = x^4 y^2$ yet break left-edge containment.

**Missing Mechanism Needed to Cross the Wall:** Both obstructions show that single-step quasihomogeneous leading-form rigidity is insufficient once $H$ can carry non-monomial edges; crossing them requires the full multi-step dicritical / Abhyankar–Moh approximate-root tower (or a global BCW tree-cancellation obstruction that tracks sub-leading coupling across multiple Newton edges simultaneously).

---

## 5. Mandatory Control-System Sanity Test

Every theorem proved above **STRICTLY FAILS** on all three required control systems:

| Control System | Explicit Witness | Why Theorems A–D Fail on It |
|---|---|---|
| **(i) Laurent CE2** ($K[x, x^{-1}, y]$) | $P = x^2 y, \; Q = x^{-1}$, $J(P, Q) = 1$, $(a, b) = (2, 1)$ | $\deg_{(1,1)}(Q) = -1 < 1 \implies \deg P + \deg Q - 2 = 0$, breaking $J(\operatorname{in} P, \operatorname{in} Q) = 0$; negative exponents also break $\mathbb{N}^2$-support containment in Steps 1 & 3. |
| **(ii) 3D Polynomial / Alpöge-type 3D** ($K[x, y, z]$) | $P = x^2 y^2 + z, \; Q = x, \; R = y$, $J_3(P, Q, R) = 1$ | In 3D, $d(\operatorname{in} P) \wedge d(\operatorname{in} Q) \wedge d(\operatorname{in} R) = 0$ only gives algebraic dependence of 3 forms, not pairwise proportionality $G^g = \lambda F^k$. |
| **(iii) Char-$p$ Frobenius** ($\mathbb{F}_p[x, y]$) | $P = x^p y + x, \; Q = y$ (for Thm A); $P = x^p y^p + x, \; Q = y$ (for Thm D) | $p \equiv 0 \pmod p$ makes $J(x^p y, y) = 0$ and $J(x^p y^p, y) = 0$, allowing a linear mate $Q = y$, and collapses $f'(xy) = p(xy)^{p-1} = 0$. |

---

## 6. Verification Artifacts

- `verify_jc2_w15_cstar.py`: Exact SymPy verification suite (ZERO floats; all 6 suites passed).
- `JC2CStarW15.lean`: Pure Lean 4.36.0 core formalization (zero imports, zero `sorry`, `#print axioms`, clean for `-DwarningAsError=true`).
