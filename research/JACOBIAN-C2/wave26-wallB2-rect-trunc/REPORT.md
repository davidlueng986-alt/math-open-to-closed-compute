# Wave 26 Track W26-06 (Core Wall B2): Simultaneous Four-Edge Rectangle Confinement & Corner `(0, 0)` Truncation for $V = x^a y^b$

**Date:** 2026-12-03  
**Track:** `W26-06` (Core Wall B2, Gate `G1` — Sole Surviving Non-Squarefree Top Form $V = x^a y^b$, $a > b \ge 1$, $\gcd(a, b) = 1$, all $k \ge 2$, specifically $k \ge 6$)  
**Baseline:** `W18-B1` / `W26-5` (commits `3a2e0d30` & `1c6cfe32`, proving unconditional Rectangle Confinement $\mathrm{NP}(P) \subseteq [0, aA] \times [0, bA]$ and $\mathrm{NP}(Q) \subseteq [0, aB] \times [0, bB]$)  
**Verification:** `6/6 EXACT PASS` (`verify_w26_wallB2_rect_trunc.py`, 100% exact SymPy/rational/integer arithmetic, zero floats) + 4/4 Control-System Sanity Tests + Pure Lean 4.36.0 (`JC2W26WallB2RectTrunc.lean`, `Init` only, zero imports, zero `sorry`, zero custom axioms)  
**Epistemic Verdict:**
- **Universal Four-Edge, Diagonal-Penetration, Lower-Right/Upper-Left Homothety, & Strip-Cutoff Laws (Theorems 1–7):** `PROVED` (exact proofs + zero-float SymPy + pure Lean 4.36.0 formalization).
- **Closure of Full $V = x^a y^b$ ($k \ge 6$) via Rectangle Confinement + Four-Edge Boundary Truncation Alone:** `REFUTED` (as a standalone boundary-truncation closure) / `OPEN` (global `JACOBIAN-C2` Wall B2). We prove an exact closed-form strip-overdetermination law $E_s - V_s = s^2 - (a+b)(A+B)$ and construct an explicit $\mathbb{Q}[x, y]$ family of 4-edge boundary survivors for all $k \ge 2$ (verified at $V = x^2 y$, $k = 6, 7, 8$ and $V = x^3 y$, $k = 6$) satisfying all four edges, corner $(0, 0)$, and both $(b, -a)$ and $(-b, a)$ homotheties simultaneously.

---

## 1. Core Bottleneck & Setup

Let $(P, Q) \in \mathbb{C}[x, y]^2$ satisfy $J(P, Q) := P_x Q_y - P_y Q_x = 1$ with top homogeneous forms
$$P_{\mathrm{top}} = V^A = x^{aA} y^{bA}, \qquad Q_{\mathrm{top}} = V^B = x^{aB} y^{bB}, \qquad V = x^a y^b, \quad a > b \ge 1, \quad \gcd(a, b) = 1,$$
where $A = k r$, $B = k e$ with $k = \gcd(A, B) \ge 1$ and $\gcd(r, e) = 1$ ($2 \le r < e$ in a minimal non-divisible counterexample). Thus $\gcd(\deg P, \deg Q) = (a + b)k$: for $V = x^2 y$ ($a+b = 3$), Heitmann's bound ($\gcd \le 15$) closes $k \le 5$, leaving $k \ge 6$ ($\gcd \ge 18$) as the first open regime.

By **W18-B1 Theorem 3**, Rectangle Confinement holds unconditionally:
$$\mathrm{NP}(P) \subseteq [0, aA] \times [0, bA], \qquad \mathrm{NP}(Q) \subseteq [0, aB] \times [0, bB].$$
Any translation $(x, y) \mapsto (x + x_0, y + y_0)$ preserves $J(P, Q) = 1$, $V^A, V^B$, and Rectangle Confinement.

---

## 2. Proved Universal Obstructions (All $a > b \ge 1$, $\gcd(a, b) = 1$, All $k \ge 1$)

### Theorem 1 (`PROVED`) — Top & Right Edge Exact Power Factorization
Writing $P = \sum_{j=0}^{bA} P_j(x) y^j = \sum_{i=0}^{aA} \tilde{P}_i(y) x^i$ (and similarly for $Q$), the top-edge $[y^{b(A+B)-1}] J(P, Q) = 0$ and right-edge $[x^{a(A+B)-1}] J(P, Q) = 0$ equations force
$$P_{bA}(x)^e = Q_{bB}(x)^r \implies P_{bA}(x) = U(x)^r,\; Q_{bB}(x) = U(x)^e \quad (U \in \mathbb{C}[x] \text{ monic, } \deg U = ak),$$
$$\tilde{P}_{aA}(y)^e = \tilde{Q}_{aB}(y)^r \implies \tilde{P}_{aA}(y) = W(y)^r,\; \tilde{Q}_{aB}(y) = W(y)^e \quad (W \in \mathbb{C}[y] \text{ monic, } \deg W = bk).$$

### Theorem 2 (`PROVED`) — Left-Edge, Bottom-Edge, & Corner $(0, 0)$ Bézout–Compatibility Identities
Evaluating $J(P, Q) = 1$ on the polynomial boundaries $x = 0$, $y = 0$, and at $(0, 0)$ forces:
1. **Left edge ($x = 0$):** $f_1(y) g_0'(y) - f_0'(y) g_1(y) = 1$ in $\mathbb{C}[y]$, hence $\gcd(f_0', g_0') = 1$ (cannot both be constant).
2. **Bottom edge ($y = 0$):** $h_0'(x) \ell_1(x) - h_1(x) \ell_0'(x) = 1$ in $\mathbb{C}[x]$, hence $\gcd(h_0', \ell_0') = 1$ (cannot both be constant).
3. **Corner $(0, 0)$ & first derivatives $(1, 0), (0, 1)$:**
   $$p_{1,0} q_{0,1} - p_{0,1} q_{1,0} = 1,$$
   $$2 p_{2,0} q_{0,1} + p_{1,0} q_{1,1} - p_{1,1} q_{1,0} - 2 p_{0,1} q_{2,0} = 0, \qquad p_{1,1} q_{0,1} + 2 p_{1,0} q_{0,2} - 2 p_{0,2} q_{1,0} - p_{0,1} q_{1,1} = 0.$$

### Theorem 3 (`PROVED` + Lean `thm1_lower_right_weight_strict`, `thm2_bottom_edge_penetration`) — Unconditional Strict Lower-Triangle Penetration & Full Lower-Right Homothety to $\tilde{w} = (b, -a)$
For **every** lower-right weight $w = (p, -q)$ ($p, q \ge 1$) with slope $p/q \ge b/a$ (i.e. $qb \le pa$, including $\tilde{w} = (b, -a)$):
$$w(P) + w(Q) \ge (A + B)(pa - qb) > p - q \implies J(P_w, Q_w) = 0 \quad \text{unconditionally.}$$
By Theorem 2 (bottom-edge non-constancy), at least one of $P(x, 0), Q(x, 0)$ contains a monomial $x^i y^0$ ($i \ge 1$), whose $\tilde{w}$-weight is $b i \ge b \ge 1 > 0$. Since $\ker J(\cdot, V) = \mathbb{C}[V]$ in characteristic $0$ (weight $0$), neither $M_P := \max_{\mathrm{NP}(P)}(bi - aj)$ nor $M_Q := \max_{\mathrm{NP}(Q)}(bi - aj)$ can vanish. Clockwise homothety from $(aA, bA)$ through every slope $p/q \ge b/a$ forces:
$$M_P = r M_0 > 0, \qquad M_Q = e M_0 > 0 \quad (M_0 \ge 1), \qquad P_{\tilde{w}} = c_P H_{\tilde{w}}^r,\; Q_{\tilde{w}} = c_Q H_{\tilde{w}}^e, \quad \mathrm{NP}(H_{\tilde{w}}) \subseteq [0, ak] \times [0, bk].$$

### Theorem 4 (`PROVED` + Lean `thm3_upper_diagonal_obstruction`, `thm4_upper_left_homothety_sharp`, `cor4a`, `cor4b`) — Unconditional Strict Upper-Diagonal Penetration & Sharp Upper-Left Homothety Criterion
For $w = (-b, a)$ (weight shift $q - p = a - b > 0$), $W_P + W_Q \ge a - b > 0$ always. Equality $W_P + W_Q = a - b$ is **unconditionally impossible** in $\mathbb{C}[x, y]$: nonnegative exponent bounds $i_1 + i_2 \le 1$, $j_1 + j_2 \le 1$ with $W_P, W_Q \ge 0$ force $((i_1, j_1), (i_2, j_2)) \in \{((0,0),(1,1)), ((1,1),(0,0))\}$, yielding $J(\phi(V), xy\psi(V)) = (a-b) V \phi'(V)\psi(V) \equiv 0 \pmod{V}$, which cannot equal $1$. Hence $W_P + W_Q > a - b$, $J(P_{(-b,a)}, Q_{(-b,a)}) = 0$, and **both $W_P > 0$ and $W_Q > 0$ unconditionally**.

Furthermore, for any upper-left edge $w = (-p, q)$ of $\mathrm{NP}(P) \subseteq [0, aA] \times [0, bA]$ with $p, q \ge 1$, $q \le aA$, and $\delta := qb - pa \ge 1$, the identity $a(q - p) = (a - b)q + \delta$ proves:
$$(a - b) A \le A + B \iff (a - b - 1) r \le e \implies q - p < (A + B)(qb - pa) \implies J(P_w, Q_w) = 0.$$
Thus **full upper-left homothety** ($W_P = r W_0 > 0, W_Q = e W_0 > 0$, $P_{(-b,a)} = d_P \tilde{H}^r, Q_{(-b,a)} = d_Q \tilde{H}^e$) holds unconditionally for:
- **100% of $a - b = 1$** (including $V = x^2 y, x^3 y^2, \dots$) for **all $A, B \ge 1$**, and
- **100% of $a - b = 2$** (including $V = x^3 y$) for **all $1 \le A \le B$** (including $(r, e) = (2, 3)$ for all $k \ge 1$).

### Theorem 5 (`PROVED` + Lean `thm5_strip_truncation_dof_identity`, `cor5a_strip_overdet_iff`) — Exact Two-Sided Strip-Truncation Overdetermination Law
For simultaneous depth-$s$ boundary strips $J(P, Q) \equiv 1 \pmod{x^s}$ and $\pmod{y^s}$ with $1 \le s \le \min(aA, bA, aB, bB)$, the exact variable count $V_s = V_P(s) + V_Q(s)$ and equation count $E_s$ satisfy the closed-form identity:
$$E_s - V_s = s^2 - (a + b)(A + B) = s^2 - (a + b)(r + e)k.$$
Consequently, two-sided boundary truncation is **strictly underdetermined** ($V_s \ge E_s$) for all $s \le \sqrt{(a+b)(A+B)}$, and crosses into overdetermination ($E_s > V_s$) **only** at the interior depth
$$s^* = \lfloor \sqrt{(a + b)(A + B)} \rfloor + 1,$$
which fits inside the rectangle height $bA$ iff $b^2 r^2 k > (a + b)(r + e)$.

### Theorem 6 (`PROVED` + Lean `thm6_bottom_approx_root_lock`) — Bottom-Edge Approximate-Root Lock Window
Writing $P = H^r + \Delta P$ with approximate $r$-th root $H$ ($\deg H = D = (a+b)k$, $\mathrm{NP}(H) \subseteq [0, ak] \times [0, bk]$, $\deg \Delta P < (r-1)D$):
- The entire left edge $P(0, y)$ lies strictly below $(r-1)D$ (zero locked terms).
- On the bottom edge $P(x, 0)$, whenever $a > b(r - 1)$, the top $k\big(a - b(r-1)\big)$ coefficients of $P(x, 0)$ (and symmetrically $k\big(a - b(e-1)\big)$ of $Q(x, 0)$ when $a > b(e-1)$) lie strictly above $(r-1)D$ and are rigidly locked to $H(x, 0)^r$.

---

## 3. Exact Zero-Float SymPy Results (`V = x^2 y` at `k = 6, 7, 8` & `V = x^3 y` at `k = 6`)

All computations executed in `verify_w26_wallB2_rect_trunc.py` with 100% exact SymPy rational/integer arithmetic (zero floats, exit code `0`, `6/6 PASS`):

| Top Form $V$ | $k$ | $(A, B)$ | $\gcd(\deg P, \deg Q)$ | Upper-Left Homothety | Bottom Approx-Root Lock $(P, Q)$ | 4-Edge ($s=1$) DOF Surplus | Exact Strip Crossover $s^*$ vs. Height $bA$ | Explicit 4-Edge Survivor? |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $x^2 y$ | 1 | $(2, 3)$ | 3 | `True` | $(1, 0)$ | $+9$ | $4 > 2$ (none in rect) | collides with $y=2$ |
| $x^2 y$ | 2 | $(4, 6)$ | 6 | `True` | $(2, 0)$ | $+27$ | $6 > 4$ (none in rect) | **YES** (`EXACT`) |
| $x^2 y$ | 4 | $(8, 12)$ | 12 | `True` | $(4, 0)$ | $+63$ | $8 \le 8$ (`True`) | **YES** |
| **$x^2 y$** | **6** | **$(12, 18)$** | **18** | **`True`** | **$(6, 0)$** | **$+99$** | **$s^* = 10 \le 12$ ($V_{10}=790 < E_{10}=800$)** | **YES** (`EXACT`) |
| **$x^2 y$** | **7** | **$(14, 21)$** | **21** | **`True`** | **$(7, 0)$** | **$+117$** | **$s^* = 11 \le 14$ ($V_{11}=1018 < E_{11}=1034$)** | **YES** (`EXACT`) |
| **$x^2 y$** | **8** | **$(16, 24)$** | **24** | **`True`** | **$(8, 0)$** | **$+135$** | **$s^* = 11 \le 16$ ($V_{11}=1198 < E_{11}=1199$)** | **YES** (`EXACT`) |
| $x^3 y$ | 1 | $(2, 3)$ | 4 | `True` | $(2, 1)$ | $+15$ | $5 > 2$ (none in rect) | collides with $y=2$ |
| $x^3 y$ | 2 | $(4, 6)$ | 8 | `True` | $(4, 2)$ | $+39$ | $7 > 4$ (none in rect) | **YES** (`EXACT`) |
| **$x^3 y$** | **6** | **$(12, 18)$** | **24** | **`True`** | **$(12, 6)$** | **$+135$** | **$s^* = 11 \le 12$ ($V_{11}=1198 < E_{11}=1199$)** | **YES** (`EXACT`) |

**Explicit Universal 4-Edge Boundary Survivor Witness (all $k \ge 2$, $b \ge 1$, $(r, e) = (2, 3)$):**
$$P = V^{2k} + x + x^2 + y^2 + \frac{8}{3} x y + \frac{1}{9} x y^2, \qquad Q = V^{3k} + y - \frac{4}{3} y^2 + y^3 + x^3 - 2 x y + 4 x^2 y + \frac{104}{27} x y^2 + \frac{1}{6} x y^3.$$
Verified in exact $\mathbb{Q}[x, y]$: $\mathrm{NP}(P) \subseteq [0, aA]\times[0, bA]$, $\mathrm{NP}(Q) \subseteq [0, aB]\times[0, bB]$, exact top/right edges $V^A, V^B$, $J(P, Q)|_{x=0} \equiv 1$, $J(P, Q)|_{y=0} \equiv 1$, $J(P, Q)(0,0) = 1$, $M_P : M_Q = 2b : 3b = 2 : 3$, and $W_P : W_Q = 2a : 3a = 2 : 3$ with $W_P + W_Q = 5a > a - b$.

---

## 4. Mandatory 4-Way Control-System Sanity Tests (`4/4 PASS`)

1. **Control 1 — Laurent Keller Lift `CE_2`** ($P_m = (x^{2m+1} y)^2 + x^{-m}$, $Q_m = -\frac{2}{3m}((x^{2m+1} y)^3 + \frac{3}{2} x^{m+1} y)$, $m = 1, 2, 3$):
   - $J(P_m, Q_m) = 1$ identically.
   - Cleanly escapes **Theorem 2** via $x^{-m}$ ($i = -m < 0$), escapes **Theorem 3** with $M_{P_m} = M_{Q_m} = 0$, and escapes **Theorem 4** on $w = (-2, 5m+2)$ where $q = 5m+2 > 4m+2 = aA$ and $w(P_m) + w(Q_m) = 5m = q - p$ (formalized in Lean `thm7_control_ce2_escape`).
2. **Control 2 — Characteristic-$p$ Frobenius** ($P = x + (x^2 y)^{2p}$, $Q = y + (x^2 y)^{3p}$ in $\mathbb{F}_p[x, y]$, $p \in \{2, 3, 5\}$):
   - $J(P, Q) \equiv 1 \pmod{p}$ **strictly inside** $[0, 4p] \times [0, 2p]$ and $[0, 6p] \times [0, 3p]$.
   - Cleanly escapes **Theorems 3 & 4** ($M_P = 1, M_Q = 0$; $W_P = 0, W_Q = 2$) because $\partial_x(V^{rp}) \equiv \partial_y(V^{rp}) \equiv 0 \pmod{p}$, proving our obstructions genuinely require characteristic $0$.
3. **Control 3 — Tame Automorphism Control** ($P = x + y^2$, $Q = y + (x + y^2)^2$):
   - $J(P, Q) = 1$ identically; satisfies Theorem 2 on $x = 0$, $y = 0$, and $(0, 0)$ while escaping $b \ge 1$.
4. **Control 4 — Balanced Two-Factor Control ($V = xy$, $a = b = 1$) vs. Unbalanced ($a > b \ge 1$)**:
   - $J(xy, x^p y^p) = 0$ collapses the defect equation (closed by `W18-B1`), whereas $J(x^a y^b, x^{aN+1} y^{bN+1}) = (a-b) V^{N+1} \neq 0$ survives for $a > b \ge 1$.

---

## 5. Pure Lean 4.36.0 Formalization Summary (`JC2W26WallB2RectTrunc.lean`)

Zero imports (`Init` only), zero `sorry`, zero custom axioms, warning-free under `-DwarningAsError=true`:
- `thm1_lower_right_weight_strict` — Unconditional lower-right weight strictness $(p - q) < (A+B)(pa - qb)$ for all $a > b \ge 1$, $p/q \ge b/a$.
- `thm2_bottom_edge_penetration` & `thm2_laurent_negative_weight` — Positive $(b, -a)$ weight on polynomial bottom edge vs. negative weight on Laurent $x^{-m}$.
- `thm3_upper_diagonal_obstruction` — Exact nonnegative exponent case split proving $W_P + W_Q = a - b$ forces $V$-divisibility.
- `thm4_upper_left_homothety_sharp`, `cor4a_v_x2y_ul_homothety`, `cor4b_v_x3y_ul_homothety` — Sharp upper-left homothety criterion $(a - b)A \le A + B$, covering 100% of $V = x^2 y$ (all $A, B \ge 1$) and $V = x^3 y$ (all $A \le B$).
- `thm5_strip_truncation_dof_identity` & `cor5a_strip_overdet_iff` — Exact strip-truncation DOF identity $eJ + (a+b)(A+B) = vP + vQ + s^2$ and overdetermination equivalence.
- `thm6_bottom_approx_root_lock` — Exact bottom-edge approximate-root lock count $k(a - b(r-1))$.
- `thm7_control_ce2_escape` — Formal proof of Laurent `CE_2` escape ($aA < q$ and $(A+B)(qb-pa) = q - p$).

---

## 6. Honest Verdict & Next Wall-Breaking Direction

- **PROVED:** Unconditional 4-edge factorization & Bézout rigidity (Theorems 1–2), full lower-right homothety to $(b, -a)$ (Theorem 3), strict upper-diagonal penetration + sharp upper-left homothety covering 100% of $V = x^2 y$ and $V = x^3 y$ ($A \le B$) (Theorem 4), exact strip-truncation crossover $s^* = \lfloor \sqrt{(a+b)(A+B)} \rfloor + 1$ (Theorem 5), and bottom-edge approximate-root lock (Theorem 6).
- **OPEN (Core Wall B2):** Simultaneous 4-edge boundary truncation ($s = 1$) and any fixed-depth strip truncation $s \le \sqrt{(a+b)(A+B)}$ **cannot** close $V = x^a y^b$ for $k \ge 6$ on their own because the interior cross-terms $J(H^r, \Delta Q) + J(\Delta P, H^e)$ only couple to the left/bottom strips at depth $s^* \sim \sqrt{(a+b)(r+e)k}$ (specifically $s^* = 10$ for $V = x^2 y, k = 6$; $s^* = 11$ for $V = x^2 y, k = 7, 8$ and $V = x^3 y, k = 6$). Closing Wall B2 requires coupling the **global approximate-root descent** ($P = H^r + \Delta P$, $Q = \Phi(H) + \Delta Q$) directly with the **two-sided homothety + bottom-edge lock** across the full interior depth $s \ge s^*$ (or an orthogonal global invariant such as the 2-form / dicritical surface rigidity from Gate `G4/G5`).
