# Wave 26 Track W26-03 (Core Wall A3): Direct Closure of Seam 2 ($\delta_1 = 0$) & Seam 3 ($\delta_{\mathrm{top}} < 1$) for Primes $m = 17, 19$ & General $m \ge 17$

**Date**: 2026-12-03  
**Target**: Direct closure of the two minimal-corner $(a, E) = (12, 4)$ embedding seams identified in Wave 25 (`W25-07` Global Seam Audit):
- **Seam 3**: Fractional top-edge slope $\delta_{\mathrm{top}} = p/q < 1$ when $P_{\mathrm{top}}^{\mathrm{hom}} = x^{rm}$ (1 point at infinity), where $a_0 = 12$ and $\delta_{\mathrm{top}} = 4/(m - 12) < 1$ (e.g., $4/5$ at prime $m = 17$; $4/7$ at prime $m = 19$).
- **Seam 2**: Depth-2 constant shift $u_1 = u_0 - c_1$ ($\delta_1 = 0$) splitting $a_0 = m - 4 \to a_1 = 12$ while keeping $E_1 = E_0 = 4$ (leaving $a_0 - a_1 = m - 16 \ge 1$ sibling roots at $u_0 = c_1' \ne c_1$).

---

## 1. Executive Verdict (`PROVED` vs. `OPEN`)

| Seam / Regime | Scope | Epistemic Status | Core Mechanism |
| :--- | :--- | :--- | :--- |
| **Seam 3** ($\delta_{\mathrm{top}} = p/q < 1$, $p \ge 2$) | **All $m \ge 17$ with $4 \nmid m$** (incl. **ALL primes $m = 17, 19, 23, 29, \dots$** & all $m \equiv 2 \pmod 4$) | **`PROVED`** | Toric-Bézout $\mathbb{C}(U)((V^{-1}))$ Centralizer ODE Rigidity: $p(s + \deg W) = 1 \implies p = 1$ (contradicting $p \ge 2$). |
| **Seam 3** ($\delta_{\mathrm{top}} = 1/q < 1$, $p = 1$) | **All $m \ge 17$ with $4 \mid m$** ($m = 20, 24, 28, \dots$) | **`PROVED`** | Same theorem forces $s = 1$ (unique factor $(x^q - \lambda y)^{r E_0}$); tame shear $y \mapsto y + \lambda^{-1} x^q$ strictly reduces $m = 12 + 4q \to 16$ ($\delta_{\mathrm{top}} = 1$). |
| **Seam 3 (Global)** | **ALL $m \ge 17$ (primes & composites)** | **`PROVED` (100% CLOSED)** | Eliminates all fractional $\delta_{\mathrm{top}} < 1$ embeddings of $(12, 4)$ unconditionally. |
| **Seam 2** ($\delta_1 = 0$, $s \ge 2$ clusters) | **All $m \ge 17$ with $4 \nmid m$** (incl. **ALL primes $m = 17, 19, 23, 29, \dots$**) | **`PROVED`** | $(0, 1)$-Centralizer Divisibility Theorem: $a_0 = E_0(s + \deg W) \implies 4 \mid (m - 4) \iff 4 \mid m$. |
| **Seam 2** ($\delta_1 = 0$, $s = 2$ clusters) | **ALL $m \ge 17$** (incl. all $m = 16 + 4k, k \ge 1$) | **`PROVED`** | 2-Cluster Residue Obstruction: $\operatorname{Res}_{x=0}(x^{-3}(x - 1)^{-k}) = (-1)^k \frac{k(k+1)}{2} \ne 0$ forbids rational $w_1(x) \in \mathbb{C}(x)$. |
| **Seam 2** ($\delta_1 = 0$, $s \ge 3$ clusters) | **All $17 \le m \le 40$** (incl. $m = 20, 24, 28, 32, 36, 40$) | **`PROVED`** | Sibling-Corner Pigeonhole ($\min_{j \ge 2} n_j + 4 \le 15 \implies$ killed by `W24-01` Thm A + `W22-03/W23`) + explicit $m = 40$ $(12, 12, 12)$ resultant $R = 800 \ne 0$ (Bézout certificate $= 20$). |
| **Seam 2** ($\delta_1 = 0$, $s \ge 3$, all $n_j \ge 12$) | **$4 \mid m$, $m \ge 44$** ($s \ge 3$, every sibling $n_j \ge 12$) | **`OPEN`** | First surviving regime requires $\sum_{j=1}^s n_j \ge 40$ with every $n_j \ge 12$ and simultaneous vanishing of all residues/ODE constraints. |

**Net Impact on Prime $m$ Inventory**:
- **Primes $m = 17, 19$ (and EVERY prime $m \ge 17$)**: **BOTH Seam 2 and Seam 3 are 100% UNCONDITIONALLY CLOSED (`PROVED`)**! Neither Seam 2 nor Seam 3 can embed the $(12, 4)$ corner into any prime $m \ge 17$ (nor any $m \not\equiv 0 \pmod 4$, nor any $m \in [17, 40]$).

---

## 2. Proof of Seam 3 Closure (`PROVED` — All $m \ge 17$)

Let $(P, Q) \in \mathbb{C}[x, y]^2$ satisfy $J(P, Q) = 1$, with $\deg P = r m$, $\deg Q = e m$ ($r, e \ge 2$, $\gcd(r, e) = 1$). Suppose $P_{\mathrm{top}}^{\mathrm{hom}} = c_P x^{r m}$ and the top edge $E$ of $\mathrm{NP}(P)$ connects right vertex $R = (r_1, r_2) = (r m, 0)$ to left vertex $L = (l_1, l_2) = (r a_0, r E_0)$ ($a_0, E_0 \ge 1$) with fractional slope
$$\delta_{\mathrm{top}} = \frac{E_0}{m - a_0} = \frac{p}{q} < 1, \qquad 1 \le p < q, \quad \gcd(p, q) = 1.$$
Assign weights $w(x) = p$, $w(y) = q$, so $N = w(P) = p r_1 + q r_2 = p l_1 + q l_2 = p r m$ and $D = (r_1 - l_1)/q = (l_2 - r_2)/p \ge 1$. The $(p, q)$-leading form of $P$ is
$$P_{(p, q)}(x, y) = \mu \, x^{l_1} y^{r_2} \prod_{j=1}^{s} (x^q - \lambda_j y^p)^{e_j}, \qquad \sum_{j=1}^s e_j = D, \quad \lambda_j \in \mathbb{C}^\times \text{ distinct}.$$

### Step 1: Toric-Bézout Linearization
Choose integers $u, v \in \mathbb{Z}_{\ge 0}$ ($u \ge 1$) satisfying Bézout's identity $u q - v p = 1$, and substitute
$$x = U^u V^p, \qquad y = U^v V^q.$$
Then:
1. **Jacobian**: $\frac{\partial(x, y)}{\partial(U, V)} = (u q - v p) U^{u + v - 1} V^{p + q - 1} = U^{u + v - 1} V^{p + q - 1}$, so $A(U, V) = P(U^u V^p, U^v V^q)$ and $B(U, V) = Q(U^u V^p, U^v V^q)$ satisfy $J_{U, V}(A, B) = U^{u + v - 1} V^{p + q - 1}$.
2. **Factor linearization**: $x^q - \lambda_j y^p = U^{v p} V^{p q} (U^{u q - v p} - \lambda_j) = U^{v p} V^{p q} (U - \lambda_j)$.
3. **Exact $V$-leading form**: $A(U, V) = a_N(U) V^N + O(V^{N - 1})$ with
   $$a_N(U) = \mu \, U^{\alpha} \prod_{j=1}^s (U - \lambda_j)^{e_j}, \qquad \alpha = u l_1 + v l_2.$$
   Using $l_1 = r_1 - D q$, $l_2 = r_2 + D p$, and $u q - v p = 1$, the $U$-degree simplifies identically:
   $$\deg_U(a_N) = \alpha + D = u(r_1 - D q) + v(r_2 + D p) + D = u r_1 + v r_2.$$

### Step 2: $\mathbb{C}(U)((V^{-1}))$ Centralizer ODE
Since $J_{U, V}(a_N V^N, b_M V^M) = 0$ and $\gcd(r, e) = 1$, $a_N(U) = \alpha_0 h(U)^r$ and $b_M(U) = \beta_0 h(U)^e$ for a polynomial $h \in \mathbb{C}[U]$. Thus $T_0 = A^{1/(c r)} \in \mathbb{C}(U)((V^{-1}))$ (where $h = h_*^c$ with $h_*$ primitive). Subtracting constant multiples of powers of $T_0$ from $B$ preserves $J_{U, V}(A, B) = U^{u+v-1} V^{p+q-1}$ and terminates at a unique first non-commuting term $w_1(U) V^k \in \mathbb{C}(U) V^k$ satisfying
$$k = p + q - N, \qquad (p + q - N) a_N'(U) w_1(U) - N a_N(U) w_1'(U) = U^{u + v - 1}.$$
Equivalently, in characteristic $0$:
$$\frac{d}{dU} \Big( w_1(U) \, a_N(U)^{1 - \frac{p+q}{N}} \Big) = -\frac{1}{N} \, U^{u + v - 1} \, a_N(U)^{-\frac{p+q}{N}}.$$

### Step 3: Pole-Order Rigidity & Leading Cancellation
Let $F(U) = w_1(U) a_N(U)^{1 - (p+q)/N}$.
- Outside $\{0, \lambda_1, \dots, \lambda_s\}$, $F'(U)$ is regular, so $w_1(U)$ has no poles there.
- At each $\lambda_j \ne 0$, $\operatorname{ord}_{\lambda_j}(F') = -e_j (p + q)/N < 0$, forbidding $\operatorname{ord}_{\lambda_j}(F) = 0$ and forcing $\operatorname{ord}_{\lambda_j}(w_1) = 1 - e_j$.
- At $U = 0$, the numerator of $\operatorname{ord}_0(F') = (u + v - 1) - \alpha \frac{p+q}{N}$ satisfies the exact Bézout identity:
  $$(u + v - 1) N - (p + q)(u l_1 + v l_2) = -(1 + p) l_1 - (q - 1) l_2 < 0$$
  (strictly negative since $p \ge 1, q \ge 2, l_1, l_2 \ge 1$). Hence $\operatorname{ord}_0(F) \ne 0$ and $\operatorname{ord}_0(w_1) = u + v - \alpha$.

Therefore $w_1(U) = U^{u + v - \alpha} \prod_{j=1}^s (U - \lambda_j)^{-(e_j - 1)} W(U)$ for a polynomial $W \in \mathbb{C}[U]$ of degree $d_W = \deg W \ge 0$, with $\deg_U(w_1) = u + v - (u r_1 + v r_2) + s + d_W$.

Because $s + d_W \ge 1$, the LHS $(p + q - N) a_N' w_1 - N a_N w_1'$ has formal $U$-degree $u + v - 1 + s + d_W > u + v - 1 = \deg_U(U^{u + v - 1})$, so its leading coefficient MUST vanish:
$$(p + q - N)(u r_1 + v r_2) - N \big(u + v - (u r_1 + v r_2) + s + d_W\big) = 0$$
$$\iff (p + q)(u r_1 + v r_2) - N(u + v) = N (s + d_W).$$
By the exact Bézout identity $(p + q)(u r_1 + v r_2) - (p r_1 + q r_2)(u + v) = (u q - v p)(r_1 - r_2) = r_1 - r_2$:
$$\mathbf{(p r_1 + q r_2)(s + d_W) = r_1 - r_2.}$$

### Step 4: Immediate Closure of Seam 3 for ALL $m \ge 17$
- If $r_2 \ge 1$: $(p r_1 + q r_2)(s + d_W) \ge r_1 + 2 r_2 > r_1 - r_2$, impossible.
- For $r_2 = 0$ (touching the $x$-axis at $(r_1, 0) = (r m, 0)$): dividing by $r_1 \ge 1$ yields
  $$\mathbf{p \cdot (s + d_W) = 1 \implies p = 1, \quad s = 1, \quad d_W = 0.}$$
- **For $(a_0, E_0) = (12, 4)$ and all $m \ge 17$**:
  - Whenever $4 \nmid m$ (including **all primes $m = 17, 19, 23, 29, \dots$** where $p = 4$, and all $m \equiv 2 \pmod 4$ where $p = 2$), $p \ge 2$ directly contradicts $p = 1$.
  - Whenever $4 \mid m$ ($m = 12 + 4 q, q \ge 2$), $p = 1, s = 1$ forces $P_{(1, q)} = \mu x^{12 r} (x^q - \lambda y)^{4 r}$, so the elementary tame shear $(x, y) \mapsto (x, y + \lambda^{-1} x^q)$ eliminates $(r m, 0)$ and strictly reduces $m = 12 + 4 q \to 16$ ($\delta_{\mathrm{top}} = 1$). $\blacksquare$

---

## 3. Proof of Seam 2 Closure (`PROVED` for All Primes $m \ge 17$, All $m \not\equiv 0 \pmod 4$, All $s = 2$, and All $17 \le m \le 40$)

In Seam 2, $(P, Q) \in \mathbb{C}[x, y]^2$ with $J(P, Q) = 1$ has a horizontal Depth-1 ($\delta_1 = 0$, weight $(0, 1)$) leading form:
$$P_{(0, 1)}(x, y) = p_N(x) y^N = \alpha \, y^{r E_0} \prod_{j=1}^s (x - \lambda_j)^{r n_j}, \qquad N = r E_0, \quad \sum_{j=1}^s n_j = a_0 = m - E_0,$$
with $s \ge 2$ distinct roots $\lambda_1, \dots, \lambda_s \in \mathbb{C}$ (splitting $a_0 = m - 4 \to a_1 = 12$ at $\lambda_1 = c_1$ with $E_0 = 4$ and sibling multiplicities $\sum_{j=2}^s n_j = m - 16 \ge 1$).

### Theorem A: $(0, 1)$-Centralizer Divisibility (`PROVED`, All $m \not\equiv 0 \pmod 4$ & All Primes $m \ge 17$)
Expanding $Q$ in descending powers of $T_0 = P^{1/(c r)} \in \mathbb{C}(x)((y^{-1}))$, the first non-commuting term $w_1(x) y^k \in \mathbb{C}(x) y^k$ satisfies $k = 1 - N$ and the exact ODE:
$$(1 - N) p_N'(x) w_1(x) - N p_N(x) w_1'(x) = 1 \iff \frac{d}{dx}\Big( w_1(x) \, p_N(x)^{1 - 1/N} \Big) = -\frac{1}{N} p_N(x)^{-1/N}.$$
By identical pole-order rigidity, $w_1(x) = W(x) / \prod_{j=1}^s (x - \lambda_j)^{r n_j - 1}$ with $W \in \mathbb{C}[x]$, $\deg W = d_W \ge 0$, and $\deg(w_1) = d_W - r a_0 + s$.
- When $s = 1$, $\deg(\text{LHS}) = d_W + s - 1 = 0$ matches $\deg(1) = 0$ with no cancellation (leaving the $m = 16$ corner $(12, 4)$ untouched!).
- When $s \ge 2$ (**Seam 2**), $d_W + s - 1 \ge 1 > 0 = \deg(1)$, so leading $x$-degree cancellation MUST hold:
  $$(1 - r E_0)(r a_0) - (r E_0)(d_W - r a_0 + s) = 0 \iff r \big(a_0 - E_0(s + d_W)\big) = 0 \iff \mathbf{a_0 = E_0 (s + d_W).}$$
  Hence **$E_0 \mid a_0$** and $a_0 \ge s E_0$. For $E_0 = 4, a_0 = m - 4$, this requires **$4 \mid m$** — **unconditionally killing Seam 2 for ALL primes $m \ge 17$ (including $m = 17, 19$) and ALL $m \not\equiv 0 \pmod 4$**. $\blacksquare$

### Theorem B: Universal 2-Cluster ($s = 2$) Residue Obstruction (`PROVED`, All $m \ge 17$)
For any $4 \mid m$ ($m = 16 + 4 k, k \ge 1$) with $s = 2$, the two multiplicities are $(n_1, n_2) = (12, 4k)$. Then $n_1 / E_0 = 3 \in \mathbb{Z}$ and $n_2 / E_0 = k \in \mathbb{Z}$, so $F(x) = w_1(x) p_N(x)^{1 - 1/N}$ is single-valued around $x = \lambda_1$ (normalized to $\lambda_1 = 0, \lambda_2 = 1$) and $F'(x) = c \, x^{-3} (x - 1)^{-k}$ must have zero residue at $x = 0$. However:
$$\operatorname{Res}_{x = 0} \left( \frac{1}{x^3 (x - 1)^k} \right) = (-1)^k \binom{k + 1}{2} = (-1)^k \frac{k(k + 1)}{2} \ne 0 \qquad (\forall k \ge 1).$$
Thus **EVERY 2-cluster Seam 2 split $(12, m - 16)$ is unconditionally killed for ALL $m \ge 17$**. $\blacksquare$

### Theorem C: Sibling-Corner Pigeonhole & $m = 40$ Closure (`PROVED`, All $17 \le m \le 40$)
For $4 \mid m$ and $s \ge 3$, translate to any sibling root $x_j = x - \lambda_j$ ($j \ge 2$). Under any negative-slope weight $(-p_1, q_1)$ ($p_1, q_1 > 0$), higher powers of $x_j$ have strictly lower weight, so the translated polynomial $P(x_j, y)$ exhibits the exact negative-slope corner $(n_j, 4)$.
- For $m \in \{20, 24, 28, 32, 36\}$: $\sum_{j=2}^s n_j = m - 16 \le 20$ with $s - 1 \ge 2$ siblings, so $\min_{j \ge 2} n_j \le 10$, giving $n_j + 4 \le 14 \le 15$, which is unconditionally killed by `W22-03/W23-01/W23-02/W23-04` (in-band) + `W24-01` Theorem A (`W25-07` Test 2, above-band for all $a + E \le 15$).
- For $m = 40$ ($a_0 = 36$, sibling sum $= 24$):
  - $s = 2$: killed by Theorem B ($k = 6 \implies \operatorname{Res}_0 = 21 \ne 0$).
  - $s \ge 4$: $\min_{j \ge 2} n_j \le 8 \implies n_j + 4 \le 12 \le 15$, killed by Sibling-Corner Pigeonhole.
  - $s = 3$ with all $n_j \ge 12$: unique partition $(12, 12, 12)$. Normalizing $(\lambda_1, \lambda_2, \lambda_3) = (0, 1, t)$ gives
    $$\operatorname{Res}_{x=0}\!\left(\frac{1}{x^3(x-1)^3(x-t)^3}\right) = \frac{3(2t^2 + 3t + 2)}{t^5}, \qquad \operatorname{Res}_{x=1}\!\left(\frac{1}{x^3(x-1)^3(x-t)^3}\right) = -\frac{3(2t^2 - 7t + 7)}{(t-1)^5}.$$
    Their exact resultant is $R = 800 \ne 0$, certified by the exact polynomial Bézout identity
    $$(3 - t)(2 t^2 + 3 t + 2) + (t + 2)(2 t^2 - 7 t + 7) = 20,$$
    proving ZERO common roots $t \in \mathbb{C} \setminus \{0, 1\}$. $\blacksquare$

### Honest Residual (`OPEN`)
For **$4 \mid m$ with $m \ge 44$ and $s \ge 3$**, where **every** sibling root has $n_j \ge 12$ (e.g., $m = 44$ with $(12, 14, 14)$ or $(12, 15, 13)$; note $(12, 16, 12)$ has empty residue locus), closing Seam 2 requires either killing $(a, 4)$ corners with $a \ge 12$ directly or proving global incompatibility of the Seam-2 ODE with the polynomiality of $P, Q$. We honestly mark this $4 \mid m, m \ge 44, s \ge 3$ residual **`OPEN`**.

---

## 4. Exact SymPy Verification & 4-Way Control-System Sanity Tests

Script: `verify_w26_wallA3_seam23.py` (100% exact `sympy.Integer` / `sympy.Rational`, **ZERO floats**).
- **Test 1 (Seam 3)**: Verified all 5 symbolic Toric-Bézout identities + explicit Bézout pairs for $m = 17 \dots 28$ (`m=17` $\delta=4/5$, `m=19` $\delta=4/7$, etc.) — **100% PASS**.
- **Test 2 (Seam 2)**: Verified symbolic leading-degree cancellation, all 19 primes in $[17, 100]$, all $s = 2$ splits $(12, 4k)$ for $k = 1 \dots 25$ ($m = 20 \dots 116$), all $4 \mid m \in [20, 36]$ pigeonhole bounds, and $m = 40$ $(12, 12, 12)$ resultant $R = 800$ — **100% PASS**.
- **Test 3 (4-Way Control-System Sanity Tests — ZERO False Contradictions)**:
  1. **Control 1 (Char-3 Frobenius)**: $P = x + (x^5 - y^4)^3$, $Q = y + (x^5 - y^4)^6$ satisfies $J(P, Q) \equiv 1 \pmod 3$ with $\delta_{\mathrm{top}} = 4/5$; Seam 3 ODE legitimately breaks in char 3 because $3 \mid N = 60$.
  2. **Control 2 (Laurent $CE_2$)**: $P = x y^{-1}, Q = \frac{1}{2} y^2$ satisfies $J(P, Q) = 1$; for $r_2 = -5 < 0$, $4 \cdot 7 + 5(-5) = 3 < 7 - (-5) = 12$ shows polynomiality ($r_2 \ge 0$) is strictly required.
  3. **Control 3 (Char-0 Tame $r \mid e$)**: $P = x + (y + x^2)^3, Q = y + x^2$ satisfies $J(P, Q) = 1$ with $\delta_{\mathrm{top}} = 1/2$ ($p = 1, q = 2, s = 1$), attaining exact equality $p(s + d_W) = 1 \cdot 1 = 1$, and tame shear $y \mapsto y - x^2$ reduces $P \mapsto x + y^3$.
  4. **Control 4 (Transcendental $Q$ & $s = 1$ Boundary)**: $P = y x (x - 1), Q = \log(x/(x - 1))$ satisfies $J(P, Q) = 1$ with $s = 2, a_0 = 2, E_0 = 1$ (transcendental $Q \notin \mathbb{C}(x)[y]$); and at $s = 1$, $(12, 4)$ at $m = 16$ satisfies $a_0 - E_0 = 8 \ne 0$ cleanly.

---

## 5. Pure Lean 4.36.0 Formalization

File: `JC2W26WallA3Seam23.lean` (`Init` only, zero imports, zero `sorry`, zero custom axioms, `#print axioms` on all 13 public theorems):
1. `seam3_toric_bezout_degree_identity`
2. `seam3_origin_order_strictly_negative`
3. `seam3_infinity_cancellation_identity`
4. `seam3_x_axis_rigidity_forces_p1_s1_dW0`
5. `seam3_strict_interior_r2_impossible`
6. `seam3_complete_closure_all_m_ge_17`
7. `seam2_leading_degree_cancellation_forces_divisibility`
8. `seam2_kills_all_non_mult4_and_primes_ge_17`
9. `seam2_two_cluster_residue_nonzero_all_k`
10. `seam2_sibling_pigeonhole_closes_mult4_le_36`
11. `seam2_m40_complete_closure`
12. `primes_17_and_19_seam2_seam3_closed`
13. `control_system_sanity_w26_wallA3`
