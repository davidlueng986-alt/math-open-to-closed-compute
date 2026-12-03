# Wave 26 Track W26-07: Core Wall B3 — Mixed-Sign Edge $w = (p, -q)$ Coupling & Char-0 2-Form / $A_1(\mathbb{C})$ Pochhammer Obstruction for $V = x^a y^b$ ($k \ge 6$)

**Date:** 2026-12-03  
**Track:** Wave 26 / W26-07 (Core Wall B3, Orthogonal Cross-Field Pivot)  
**Target:** $V = x^a y^b$ with $a > b \ge 1$, $\gcd(a, b) = 1$, $k \ge 6$, mixed-sign Newton edge $w = (p, -q)$ ($p, q \in \mathbb{Z}_{>0}$, $\gcd(p, q) = 1$).  
**Epistemic Verdict:**
- **PROVED (Unconditional, Char 0):** Theorems 1–5 below — complete classification of the mixed-sign edge equation $J(H_0, F_w) = H_0^M$ via the universal $M$-independent Pochhammer / 2-form differential $\Omega_{H_0}$, unconditional char-0 non-existence for **all** steep mixed-sign edges $p > q \ge 1$ ($M \ge 1$, all $k \ge 6$), unconditional coordinate-axis non-existence for $M = 0$ ($J(H_0, F_w) = 1$, all $p, q \ge 1$), shallow-edge ($p < q$) Pochhammer non-integrality and axis-hit ($s = 0, p \ge 2$) $p$-th-power obstructions, and two-edge coupling obstruction eliminating the `W18-B1` survivor $w_1 = (1, -1)$ whenever $1 \le \delta < d_0$, $L_{\mathrm{sub}} < t_{\mathrm{sub}}$, and $K_0 + m\delta > 0$.
- **OPEN (Full $\mathrm{JC}_2$ Closure on Core Wall B3):** Full elimination of the surviving single-edge/coupled regimes (`S1`–`S3`: $w=(1,-1)$ with $a-b=1$, single-root $x$-axis perturbations with $L_{\mathrm{sub}} = 1$, shallow Pochhammer-integral edges, and the resonant $K_0 + m\delta = 0$ zero-period locus) and lifting from $J(H, F) = H^M$ to a general Jacobian pair $J(P, Q) = 1$ with arbitrary interior Newton-polygon support.

---

## 1. Core Bottleneck & Bypass of Dead End #19

On Core Wall B ($V = x^a y^b$, $a > b \ge 1$, $\gcd(a, b) = 1$), prior work established two critical landmarks:
- `W18-B1` (`3a2e0d30`) demonstrated that a single mixed-sign edge $w = (1, -1)$ with $H_0 = x(xy + c)$ admits exact polynomial solutions $F_w = x^{N+1} y (xy + c)^N$ to $J(H_0, F_w) = H_0^{N+1}$ for every $N \ge 0$.
- `W18-B3` bridged $V = x^{e_1} y^{e_2}$ to the $(e_2, -e_1)$ weight-0 toric slice, where standalone $\Pi_0$ fails (**Dead End #19**).

**Orthogonal Cross-Field Pivot:** We **completely bypass Dead End #19** (zero reliance on standalone weight-0 $\Pi_0$) by:
1. Transferring the general mixed-sign edge $w = (p, -q)$ ($d_0 = p a - q b > 0$) directly to an **exact Char-0 2-Form / Dixmier $A_1(\mathbb{C})$ Pochhammer period differential** $\Omega_{H_0}(u) = u^{\alpha} \phi(u)^{\beta} \, du$ whose exponents are **completely independent of $M$**; and
2. **Coupling two adjacent edges** of the Newton polygon — both (a) the mixed-sign edge $E_w$ with the coordinate-axis non-negativity boundary ($i \ge 0$ / $s = 0$), and (b) the `W18-B1` surviving edge $w_1 = (1, -1)$ with an adjacent lower-boundary edge $E_2$ ($w_2 = (p_2, -q_2)$, $p_2/q_2 < 1$), eliminating the free kernel constant $C$ identically.

---

## 2. Main Proved Theorems (Characteristic 0)

Let $K$ be a field of characteristic $0$, $w = (p, -q)$ with $p, q \in \mathbb{Z}_{>0}$, $\gcd(p, q) = 1$, and $u := x^q y^p$ (so $\mathrm{wt}_w(u) = 0$). Any $w$-quasihomogeneous leading edge with top-right vertex $(a, b) = (r + m q, s + m p)$ ($a > b \ge 1$, $r, s \in \mathbb{Z}_{\ge 0}$, $m \ge 1$) and positive $w$-weight $d_0 := p r - q s = p a - q b > 0$ has the form
$$H_0(x, y) = x^r y^s \phi(u), \qquad \phi(u) \in K[u],\quad \deg \phi = m \ge 1,\quad \phi(0) \neq 0.$$

### Theorem 1 (Master Mixed-Sign 2-Form / Pochhammer Reduction) — `PROVED`
For every $M \in \mathbb{Z}_{\ge 0}$, projecting $F_w$ to $w$-weight $d_F := (M - 1) d_0 + (p - q)$ writes
$$F_w(x, y) = x^{(M-1)r + 1} y^{(M-1)s + 1} \Psi(u), \qquad \Psi(u) \in K[u, u^{-1}],$$
and reduces $J(H_0, F_w) = H_0^M$ equivalently to the exact linear ODE
$$(r - s) \phi(u) \Psi(u) + u \big( d_0 \phi(u) \Psi'(u) - d_F \phi'(u) \Psi(u) \big) = \phi(u)^M.$$
With the integrating factor $\mu(u) = u^{\alpha + 1} \phi(u)^{-(M - 1) + \beta}$, this becomes the exact differential identity
$$d_0 \frac{d}{du} \Big( u^{\alpha + 1} \phi(u)^{-(M - 1) + \beta} \Psi(u) \Big) = u^{\alpha} \phi(u)^{\beta} =: \Omega_{H_0}(u),$$
where the universal $M$-independent Pochhammer exponents satisfy
$$\alpha = \frac{r - s}{d_0} - 1, \qquad \beta = -\frac{p - q}{d_0}, \qquad \alpha + m\beta + 1 = \frac{(r - s) - m(p - q)}{d_0} = \frac{a - b}{d_0} > 0.$$

*Why `W18-B1` survived:* For $H_0 = x(xy + c)$ ($p = q = 1$, $r = 1$, $s = 0$, $d_0 = 1$), both exponents vanish identically ($\alpha = 0$, $\beta = 0$), so $\Omega_{H_0} = du$ integrates to $u$, yielding $\Psi(u) = (u + c)^{M - 1}$ and $F_w = x^{N+1} y (xy + c)^N$ for $M = N + 1 \ge 1$.

### Theorem 2 (Unconditional Char-0 Obstruction for ALL Steep Mixed-Sign Edges $p > q \ge 1$) — `PROVED`
If $p > q \ge 1$, then for **every** $M \ge 1$ (in particular all $k \ge 6$), **every** $a > b \ge 1$, **every** $(r, s) \in \mathbb{Z}_{\ge 0}^2$ with $d_0 = p r - q s > 0$, and **every** nonconstant $\phi(u) \in K[u]$ with $\phi(0) \neq 0$, the equation $J(H_0, F_w) = H_0^M$ has **no** solution $F_w \in K[x^{\pm 1}, y^{\pm 1}]$ (not even Laurent polynomial).

**Proof (4-Step Char-0 Valuation Proof):**
1. **Lower-left boundary ($u = 0$):** Since $p > q \ge 1$ and $s \ge 0$, $p(r - s) = p r - p s \le p r - q s = d_0$. Since $p \ge 2$ and $d_0 > 0$, $(r - s) - d_0 L < 0$ for every integer $L \ge 1$. Thus $\Psi(u)$ cannot have any pole $u^{-L}$ at $u = 0$, forcing $\Psi(u) \in K[u]$.
2. **Finite roots ($u_j \neq 0$ of $\phi$):** Factor $\phi(u) = c_0 \prod_{j=1}^t (u - u_j)^{\mu_j}$ over $\overline{K}$ ($t \ge 1$, $\sum \mu_j = m$). At each root $u_j \neq 0$, let $n_j = v_{u_j}(\Psi) \ge 0$. If $n_j \le (M - 1)\mu_j$, then $\mu_j + n_j - 1 < M \mu_j$ forces $d_0 (n_j - (M - 1)\mu_j) = (p - q) \mu_j$. Since $d_0 > 0$ and $p > q$, LHS $\le 0 <$ RHS, contradiction. Hence $n_j \ge (M - 1)\mu_j + 1$ for all $j = 1, \dots, t$.
3. **Degree lower bound:** $\deg_u \Psi \ge \sum_{j=1}^t ((M - 1)\mu_j + 1) = (M - 1) m + t \ge (M - 1) m + 1$.
4. **Top-right vertex $(a, b)$ ($u = \infty$):** For $D = \deg_u \Psi \ge (M - 1) m + 1$, the coefficient of $u^{m + D}$ on the LHS is $d_0(D - (M - 1)m) + (a - b) \ge d_0 + (a - b) > 0$, strictly nonzero in characteristic $0$. Hence $\deg(\mathrm{LHS}) = m + D \ge M m + 1 > M m = \deg(\phi^M)$, contradiction. $\square$

### Theorem 3 (Unconditional Coordinate-Axis Coupling Obstruction for $M = 0$: $J(H_0, F_w) = 1$) — `PROVED`
For **every** mixed-sign edge $w = (p, -q)$ ($p, q \ge 1$, including $p = q = 1$ and $p < q$), every $(r, s) \in \mathbb{Z}_{\ge 0}^2$ with $d_0 = p r - q s > 0$, and every nonconstant $\phi(u)$ with $a > b \ge 1$, the equation $J(H_0, F_w) = 1$ has **no** polynomial solution $F_w \in K[x, y]$.

**Proof:** Any non-negative $u$-degree $D \ge 0$ yields leading coefficient $d_0(D + m) + (a - b) > 0$ at $u^{m+D}$ ($m + D \ge 1 > 0 = \deg 1$), contradiction. Thus every monomial of $\Psi(u)$ has $k \le -1$. Since $p r = d_0 + q s > 0$ forces $r \ge 1$, every monomial $x^{1 - r + k q} y^{1 - s + k p}$ of $F_w$ has $x$-exponent $1 - r + k q \le 1 - 1 - q \le -1 < 0$, violating the coordinate-axis boundary $i \ge 0$. $\square$

### Theorem 4 (Shallow Edge $p < q$: Pochhammer Non-Integrality & Axis-Hit $p$-th Power Obstruction) — `PROVED`
Let $1 \le p < q$, $\gcd(p, q) = 1$, $d_0 = p r - q s > 0$. Let $t'$ be the number of distinct nonzero roots $u_j$ of $\phi(u)$ (multiplicity $\mu_j$) failing the Pochhammer integrality/positivity condition $d_0 \mid (q - p)\mu_j \land (M - 1)d_0 \ge q - p$, and let $L_{\mathrm{cand}} = (r - s)/d_0$ if $d_0 \mid (r - s)$ and $r > s$, else $0$.
1. **General Bound:** If $L_{\mathrm{cand}} < t'$, then $J(H_0, F_w) = H_0^M$ has **no** solution $F_w \in K[x^{\pm 1}, y^{\pm 1}]$. In particular, for $M = 1$, $d_0 n \ge 0 > (p - q)\mu_j$ blocks every root unconditionally.
2. **Axis-Hit Corollary ($s = 0, p \ge 2$):** When the edge hits the $x$-axis ($s = 0$) and $p \ge 2$, $r - (p r) L < 0$ for all $L \ge 1$, so $L_{\mathrm{cand}} = 0$ unconditionally. Any solution therefore requires $t' = 0$, hence $p \mid (q - p)\mu_j$ for all $j$. By Bézout coprimality ($u p + v q = 1$), $p \mid \mu_j$ for **every** root $u_j$, forcing $\phi(u) = \tilde{\phi}(u)^p$ to be a **$p$-th power** (and $p^2 \mid b$).
3. **Two-Root Period Obstruction:** Even when $L_{\mathrm{cand}} \ge t'$, if $\phi(u)$ has two distinct roots $u_1 \neq u_2$ where $\mu(u)\Psi(u)$ vanishes, the definite period $\int_{u_1}^{u_2} \Omega_{H_0}(u)$ must vanish; e.g. for $(p, q, r, s, M) = (1, 3, 4, 1, 2)$ and $\phi = (u + 1)(u + 2)$ ($L_{\mathrm{cand}} = 3 \ge t' = 2$), $\int_{-2}^{-1} t^2(t+1)^2(t+2)^2 \, dt = \frac{8}{105} \neq 0$ blocks solvability.

### Theorem 5 (Two-Edge Coupling Obstruction on the `W18-B1` Survivor $w_1 = (1, -1)$) — `PROVED`
Couple the `W18-B1` surviving edge $H_{d_0} = x^r y^s \phi(xy)$ ($w_1 = (1, -1)$, $d_0 = r - s = a - b \ge 1$) with a lower-weight adjacent edge perturbation $H_{d_0 - \delta}$ ($1 \le \delta \le d_0$): $H = H_{d_0} + H_{d_0 - \delta} + \cdots$. For every $M \ge 2$ (including all $k \ge 6$):
1. **Exact Kernel-Eliminating Shift:** The leading solution $F_{(M-1)d_0} = (\frac{1}{d_0} xy + C) H_{d_0}^{M-1}$ carries a free kernel constant $C \in K$. Setting $\widetilde{F} := F_{(M-1)d_0 - \delta} - (M - 1)(\frac{1}{d_0} xy + C) H_{d_0}^{M - 2} H_{d_0 - \delta}$ eliminates $C$ and $J(H_{d_0}, H_{d_0 - \delta})$ identically via $M d_0 - (d_0 - \delta) - (M - 1) d_0 = \delta$, reducing the coupled subleading equation to:
   $$J(H_{d_0}, \widetilde{F}) = \frac{\delta}{d_0} H_{d_0}^{M - 1} H_{d_0 - \delta}.$$
2. **Coupled Pochhammer Obstruction:** For a corner monomial $H_{d_0 - \delta} = c' x^{r'} y^{s'}$ ($r' - s' = d_0 - \delta$, $c' \neq 0$), set $K_0 := d_0 + r s' - s r'$. The exact subleading integrating factor has exponents $\alpha_{\mathrm{sub}} = K_0/d_0 - 1$ and $\beta_{\mathrm{sub}} = \delta/d_0 - 1$. Whenever $1 \le \delta < d_0$, $K_0 + m\delta > 0$, and $L_{\mathrm{sub}} < t_{\mathrm{sub}}$ (where $t_{\mathrm{sub}} = \#\{j : d_0 \nmid \delta \mu_j\}$ and $L_{\mathrm{sub}} = K_0/d_0$ if $d_0 \mid K_0$ and $K_0 > 0$, else $0$), the coupled equation has **no** polynomial or Laurent solution $\widetilde{F} \in K[x^{\pm 1}, y^{\pm 1}]$ for any $M \ge 2$.

---

## 3. Sharp Lift-Obstruction Diagnosis (Surviving Regimes & Open Gap)

To avoid overclaiming, we localize the **exact surviving regimes** where Theorems 1–5 do not yet close $\mathrm{JC}_2$ on Core Wall B3:

1. **Diagonal $d_0 = a - b = 1$ (`S1`):** When $w_1 = (1, -1)$ and $a - b = 1$ (e.g. $V = x^{b+1} y^b$, including `W18-B1`'s $V = x^2 y$), the range $1 \le \delta < d_0$ is empty; the only lower-weight step is $\delta = 1 = d_0$, giving $\beta_{\mathrm{sub}} = 0 \in \mathbb{Z}$. Higher-order ($\ge 2$-step) coupling or global curve genus/residue obstructions on $H = \lambda$ are required.
2. **Single-root $x$-axis perturbations (`S2`):** When $w_1 = (1, -1)$, $d_0 \ge 2$, $s = s' = 0$ (both edges on $y = 0$), and $\phi(u) = (u + c)^m$ has a single root ($t = 1$), $K_0 = d_0 \implies L_{\mathrm{sub}} = 1 \ge t_{\mathrm{sub}} = 1$. (Two or more distinct roots with $d_0 \nmid \delta \mu_j$ are already killed since $t_{\mathrm{sub}} \ge 2 > 1$.)
3. **Shallow Pochhammer-integral & resonant zero-period loci (`S3`):** For $p < q$ when $L_{\mathrm{cand}} \ge t'$ (with vanishing two-root periods), or for two-edge coupling on the exact resonance $K_0 + m\delta = 0$ (where $\alpha_{\mathrm{sub}} + m\beta_{\mathrm{sub}} + 2 = 0$ makes the Pochhammer Beta integral vanish identically, as verified in Control 4).
4. **Global $\mathrm{JC}_2$ Lift Gap:** Theorems 2–5 unconditionally obstruct $J(H_0, F_w) = H_0^M$ and $J(H, F) = H^M$. Lifting to full $\mathrm{JC}_2$ ($J(P, Q) = 1$ with $P_w = H_0^k, Q_w = \lambda H_0^\ell$) requires proving that the Abhyankar–Moh / Moh subleading elimination tower for a putative counterexample cannot stay inside $\mathrm{Im}(J(H_0, \cdot))$ using interior Newton-polygon terms before hitting an obstructed $H_0^M$ (or nonzero $H^1_{\mathrm{dR}}(C_\lambda)$ period) class.

---

## 4. Exact SymPy Verification & 4-Way Control-System Sanity Tests

Executed `verify_w26_wallB3_mixed_edge.py` with **ZERO floating-point operations** (exact $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{F}_5$, and symbolic SymPy):

| Suite / Control | Scope Tested | Exact Result |
|---|---|---|
| **Theorem 1** | Symbolic ODE reduction, $\alpha + m\beta + 1 = (a-b)/d_0$, `W18-B1` $N=0..7$ | **PASS** |
| **Theorem 2** | **344** steep cases ($p > q \ge 1$, $M \in \{1, 2, 6, 7\}$, repeated & distinct roots) | **PASS** (0 solutions) |
| **Theorem 3** | **82** $M=0$ cases ($p, q \in [1, 4]$, $J(H_0, F_w) = 1$) | **PASS** (0 poly sols; 26 Laurent sols killed by $i \ge 0$) |
| **Theorem 4** | **495** shallow ($p < q$) cases; **96** axis-hit ($s=0, p \ge 2$) non-$p$-th-power cases; 2-root period $\int_{-2}^{-1} t^2(t+1)^2(t+2)^2\,dt = 8/105 \neq 0$ | **PASS** (0 mismatches) |
| **Theorem 5** | Exact $C$-eliminating shift ($M=2,6,7$); **7** coupled subleading cases ($M=6$); full bivariate $H = x^2 + x^4 y + x^5 y^2$ ($M=1,2,3$) | **PASS** (0 solutions) |
| **Control 1 (Char-5 False World)** | $H_0 = x^2(xy^2 + 1)$ ($p=2, q=1, a=3, b=2, M=1$): blocked in char 0, explicit $F_w = 3x^2 y^3 + 3xy \in \mathbb{F}_5[x, y]$ satisfies $J(H_0, F_w) \equiv H_0 \pmod 5$ | **PASS** (proves char-0 necessity) |
| **Control 2 (Laurent / Axis-Drop)** | $H_0 = x(xy+c)$, $M=0$: blocked in $\mathbb{Q}[x, y]$, explicit $F_w = x^{-1} \in \mathbb{Q}[x^{\pm 1}, y^{\pm 1}]$ satisfies $J(H_0, x^{-1}) = 1$ | **PASS** (proves $i \ge 0$ sharpness) |
| **Control 3 (Single-Edge Decoupling)** | $E_1$: $x^4 y(xy+1)$ and $E_2$: $x^2(x^2 y + 1)$ each admit exact $M=6$ poly solutions individually, while coupled $H = x^2 + x^4 y + x^5 y^2$ is blocked | **PASS** (proves coupling necessity) |
| **Control 4 (Resonant $K_0+m\delta=0$)** | $(r,s,r',s')=(5,2,2,0)$: $m=1$ ($K_0+m\delta=0$) is solvable, $m=2$ ($K_0+m\delta=1>0$) is obstructed | **PASS** (proves $K_0+m\delta>0$ sharpness) |

---

## 5. Pure Lean 4.36.0 Formalization (`JC2W26WallB3MixedEdge.lean`)

Pure Lean 4.36.0 (`Init` only, zero `import`, zero placeholders, zero custom axioms, warning-free under `-DwarningAsError=true`; avoids `Int.lt_or_ge`, `push_neg`, `if_pos`, unused variables). Formalizes **16 public theorems** (plus 2 private helpers):
1. `pochhammer_exponent_sum_identity`
2. `steep_edge_no_u0_pole`
3. `steep_edge_root_valuation_lower_bound`
4. `steep_edge_infinity_leading_coeff_pos`
5. `steep_edge_global_contradiction`
6. `m0_infinity_forces_neg_deg`
7. `m0_neg_u_violates_x_axis`
8. `shallow_edge_M1_valuation_obstruction`
9. `axis_hit_no_u0_pole`
10. `coprime_p_dvd_mu`
11. `two_edge_kernel_shift_cancellation`
12. `two_edge_subleading_infinity_pos`
13. `two_edge_subleading_root_valuation_div`
14. `char5_control_leading_coeff_vanishes`
15. `resonant_control_K0_plus_mdelta_boundary`
16. `steep_edge_strict_gap_check`

*(Note: Per Hard CI Rule, no GitHub Actions Lean CI workflow was triggered or polled.)*
