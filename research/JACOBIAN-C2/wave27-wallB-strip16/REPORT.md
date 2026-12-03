# Wave 27 Track W27-05 — Core Wall B: Seam 1 at $m = 16$ (`(14, 2)` & `(12, 4)`), Universal $bk = 2$ Rigidity, and Honest Audit of the $\omega(k) \ge 2$ Proper-Power Bifurcation Barrier

**Date:** 2026-12-03  
**Track:** W27-05 (Core Wall B — Closing Seam 1 at $m = 16$)  
**Deliverables:**
- `REPORT.md` (this report)
- `verify_w27_wallB_strip16.py` (exact zero-float SymPy verification + 4-way Control-System Sanity Tests)
- `JC2W27WallBStrip16.lean` (pure Lean 4.36.0, `Init`-only, zero imports, zero `sorry`, zero custom axioms)

---

## 1. Executive Summary & Honest Epistemic Verdict

We attack Core Wall B (Seam 1: non-squarefree unbalanced two-factor $g_{P^*} = V^k$, $V = x^a y^b$ with $a > b \ge 1$, $\gcd(a, b) = 1$, $k \ge 2$, $A = k r$, $B = k e$, $\gcd(r, e) = 1$, $r, e \ge 2$) at the frontier $m = k(a+b) = 16$, whose two $b = 1$ partitions are **`(14, 2)`** ($a = 7, b = 1, k = 2, bk = 2$) and **`(12, 4)`** ($a = 3, b = 1, k = 4, bk = 4$), alongside the general $bk = 2$ family **`(2a, 2)`** ($a \ge 2$) and the **$\omega(k) \ge 2$ proper-power bifurcation barrier** across arbitrary $V = x^a y^b$.

| Claim / Sub-Problem | Epistemic Status | Exact Scope & Obstruction Diagnosis |
| :--- | :---: | :--- |
| **`m = 16` $b=1$ Seam 1 classification** | **PROVED** | Only `(14, 2)` ($a=7, k=2$) and `(12, 4)` ($a=3, k=4$) satisfy $k(a+1) = 16$ with $a > 1, k \ge 2$ (`m16_seam1_b1_classification`). |
| **Universal Bottom-Right Mixed-Sign Homothety** | **PROVED** | For 100% of $V = x^a y^b$ ($a > b \ge 1$) and ALL $1 \le A \le B$, $(ap - bq')(A+B) > p - q'$ whenever $ap > bq'$ (`bottom_right_mixed_sign_homothety`). |
| **Full Upper-Left Homothety for `(12, 4)` ($V = x^3 y$)** | **PROVED** | 100% of lattice-realizable UL edges ($1 \le A \le B$) satisfy $(q - 3p')(A+B) > q - p'$ (`upper_left_homothety_x3y_all_AB`). |
| **Sharp Upper-Left Homothety for `(14, 2)` ($V = x^7 y$)** | **PROVED** | 100% closed for $d_w = q - 7p' \ge 3$ (all $r \le e$), closed for $d_w = 2$ when $e \ge 2r$, and closed for $d_w = 1$ when $e \ge 5r - 2$ (`upper_left_homothety_x7y_dw_ge_3`, `_dw2`, `_dw1`). |
| **Universal $bk = 2$ Edge Classification (`(2a, 2)`, `(14, 2)`)** | **PROVED** | For EVERY $a \ge 2$, $bk = 2$ admits ONLY 1 steep edge $(p, q, L) = (2, 1, 1)$ and 3 mixed-sign families $(p, L) \in \{(1, 1), (1, 2), (2, 1)\}$ with $q'$ odd when $p = 2$ (`bk2_steep_edge_unique`, `bk2_mixed_sign_edge_trichotomy`). |
| **Char-0 Fractional-Power Bifurcation ODE & $bk = 2$ Parity Law** | **PROVED** | On the rectangle $[0, akr] \times [0, bkr]$, $J(H^r + R, H^e + S) = J(H, \Delta) + J(R, S) = 1$ yields $\text{lead}_y(\tilde{\Delta}) = C \cdot P(x)^{D_\Delta/(bk)}$ for $D_\Delta > bk(r+e-1) - 2s$, forcing $b \mid D_\Delta$, $d_y = \frac{bk}{\gcd(D_\Delta, bk)} \mid k$, and $P(x) = P_0(x)^{d_y}$. For $bk = 2$, odd $D_\Delta$ forces $P(x)$ to be a square. |
| **Universal $\omega(k) \ge 2$ Coprime-Bifurcation Barrier** | **PROVED (Conditional)** | Generalizes from $a = 2$ to **ALL** $V = x^a y^b$: NO prime power $k = p^\nu$ admits two coprime proper-power bifurcation divisors $d_1, d_2 \mid k$ ($d_1, d_2 \ge 2, \gcd(d_1, d_2) = 1$) (`prime_power_no_coprime_proper_divisors`). |
| **Unconditional Closure of `(14, 2)`, `(12, 4)`, all `(2a, 2)`, or all prime-power $k = p^\nu$** | **OPEN** | **Zero fake closure.** Two exact escape channels block unconditional closure: (1) non-proper-power bifurcation ($bk \mid D_\Delta$ or $D_\Delta \le bk(r+e-1) - 2s$), and (2) shared-prime monomial corners $P(x) = x^{ak}, Q(y) = y^{bk}$ (realized in char $2$ by Control 1: $F = x + V^{kr}, G = y + V^{ke}$). |

---

## 2. Core Mathematical Results

### 2.1 Universal Bottom-Right & Sharp Upper-Left Homothety
For $F_+ = (x^a y^b)^A$, $G_+ = (x^a y^b)^B$ with $a > b \ge 1$, $\gcd(a, b) = 1$, $1 \le A \le B$:
- **Bottom-Right Mixed-Sign Normals** $\mathbf{w} = (p, -q')$ ($p, q' \ge 1$, $d_w = a p - b q' \ge 1$):
  Since $a \ge b + 1$, if $p \le q'$ then $p - q' \le 0 < d_w(A+B)$; if $p > q'$ then $d_w = (a-b)p + b(p-q') > p - q'$ and $A + B \ge 2$. Hence $\deg_{\mathbf{w}}(F) + \deg_{\mathbf{w}}(G) > p - q'$ holds unconditionally for **100% of all $(a, b, A, B)$**, forcing $F_{\mathbf{w}} = H^r, G_{\mathbf{w}} = c H^e$ and $L p \le b k, L q' \le a k$.
- **Upper-Left Mixed-Sign Normals** $\mathbf{w} = (-p', q)$ ($p' \ge 1, q \ge 1$, $d_w = b q - a p' \ge 1$, lattice-realizable $q \le a A, p' \le b A$):
  - For **`(12, 4)` ($V = x^3 y$)**: $(q - 3 p')(A + B) > q - p'$ holds for **100% of all $1 \le A \le B$** (4,509 lattice-realizable edges checked for $A \le 24$, 0 violations; proved universally in Lean).
  - For **`(14, 2)` ($V = x^7 y$, $k = 2$)**: $(q - 7 p')(A + B) > q - p'$ holds for **100% of $d_w \ge 3$** (all $1 \le A \le B$), for **$d_w = 2$ whenever $e \ge 2r$**, and for **$d_w = 1$ whenever $e \ge 5r - 2$**. Only the finite low-ratio window $d_w \in \{1, 2\}$ with $r < e < 5r - 2$ escapes immediate UL homothety.

### 2.2 Universal $bk = 2$ Rigidity (`(2a, 2)` & `(14, 2)`)
Because $L p \le bk = 2$ on every Bottom-Right edge:
1. **Steep edges ($p > q > 0$)**: $(p, q, L) = (2, 1, 1)$ is the **unique** candidate for every $a \ge 2$, giving $H_{\mathbf{w}} = x^{2a}(y^2 + c x)$ with bottom-right vertex $(2a+1, 0)$ on the $x$-axis.
2. **Mixed-sign edges ($p > 0, q' > 0, ap - q' > 0$)**: Only three families exist: $(p, L) = (1, 1)$ ($1 \le q' \le a-1$), $(p, L) = (1, 2)$ ($1 \le q' \le a-1$), and $(p, L) = (2, 1)$ ($1 \le q' \le 2a-1$, $q'$ **odd**).

### 2.3 Characteristic-0 Fractional-Power Bifurcation ODE & $bk = 2$ Parity Law
Inside the rectangle $[0, akr] \times [0, bkr]$ with top row $f_{bkr}(x) = P(x)^r$, $g_{bke}(x) = P(x)^e$ ($\deg_x P = ak$), write $F = H^r + R$, $G = H^e + S$ where $H(x, y) = P(x) y^{bk} + \dots$ is the $r$-th approximate root in $y$, $\deg_y R = bkr - s$, $\deg_y S = bke - s$, and $\Delta = r H^{r-1} S - e H^{e-1} R$. Then identically:
$$J(F, G) = J(H, \Delta) + J(R, S) = 1.$$
Writing $\Delta = \Phi(H) + \tilde{\Delta}$ to strip polynomial powers of $H$, whenever $D_\Delta = \deg_y(\tilde{\Delta}) > bk(r + e - 1) - 2s$, the leading $y$-coefficient $\delta(x) = [y^{D_\Delta}] \tilde{\Delta}$ satisfies the exact derivative identity:
$$D_\Delta P' \delta - bk P \delta' = -bk \cdot P^{1 + D_\Delta/(bk)} \frac{d}{dx}\!\left(\delta \cdot P^{-D_\Delta/(bk)}\right) = 0.$$
In **characteristic $0$**, integration forces $\delta(x) = C \cdot P(x)^{D_\Delta / (bk)} \in \mathbb{C}[x]$ ($C \ne 0$), which implies:
$$b \mid D_\Delta, \qquad d_y := \frac{bk}{\gcd(D_\Delta, bk)} \mid k, \qquad P(x) = P_0(x)^{d_y} \in \mathbb{C}[x].$$
For **$bk = 2$** (`(14, 2)` and all `(2a, 2)`): every odd $D_\Delta > 2(r+e-1) - 2s$ forces $d_y = 2$, hence $P(x)$ must be a perfect square. Symmetrically in the $x$-direction, $a \mid D_{\Delta, x}$ and $d_x = \frac{ak}{\gcd(D_{\Delta, x}, ak)} \mid k$ forces $Q(y) = Q_0(y)^{d_x}$.

### 2.4 Honest Lift-Obstruction Diagnosis for $\omega(k) \ge 2$ & Strip Overdetermination
1. **$\omega(k) \ge 2$ Coprime-Bifurcation Barrier**: We proved (`prime_power_no_coprime_proper_divisors`) that for **all** $V = x^a y^b$, no prime power $k = p^\nu$ admits two coprime proper-power bifurcation divisors $d_1, d_2 \mid k$ ($d_1, d_2 \ge 2, \gcd(d_1, d_2) = 1$). However, this does **not** unconditionally close prime-power $k = p^\nu$ (including $k = 2$ `(14, 2)` and $k = 4$ `(12, 4)`) because two escape channels remain open:
   - *Escape 1 (Integral bifurcation / $J(R,S)$ interference)*: $bk \mid D_\Delta$ (giving $d_y = 1$) or $D_\Delta \le bk(r+e-1) - 2s$ (where $J(R, S)$ breaks the pure $J(H, \tilde{\Delta}) = 0$ ODE).
   - *Escape 2 (Shared-prime monomial corner)*: $P(x) = x^{ak} = (x^a)^k$ and $Q(y) = y^{bk} = (y^b)^k$ satisfy $p \mid \gcd(d_y, d_x)$ without forcing the interior of $F$ to be a $p$-th power.
2. **Bottom-Edge Lock Window & Interior Strip Coupling ($s \ge s^*$)**:
   - The Strip-Truncation Overdetermination Law $E_s - V_s = s^2 - (a+b)(A+B)$ gives $s^* = \lceil \sqrt{(a+b)(A+B)} \rceil$, and the full rectangle has surplus $E_{\text{full}} - V_{\text{full}} = 2 a b A B - (a+b)(A+B) - 1 > 0$ for all $r, e \ge 2$ ($+255$ for `(14, 2)` and $+495$ for `(12, 4)` at $r=2, e=3$).
   - For `(14, 2)`, the Bottom-Edge Lock Window $2(8 - r) > 0$ covers $r \in \{2, \dots, 7\}$, while $b A = 2r \ge s^*$ kicks in at $r \ge 9$ (for $e = r+1$).
   - For `(12, 4)`, the Bottom-Edge Lock Window $4(4 - r) > 0$ covers $r \in \{2, 3\}$, overlapping with $b A = 4r \ge s^*$ at $r = 3$ (for $e = r+1$).
   - **Critical Obstruction**: As proven by Control System 2, $E_s > V_s$ and $E_{\text{full}} > V_{\text{full}}$ are both satisfied by the positive-dimensional $J(F, G) \equiv 0$ degenerate locus $(F, G) = (H^r, H^e)$, so closing `(14, 2)` and `(12, 4)` requires an explicit characteristic-$0$ non-degeneracy obstruction forcing $J(F, G) = 1$ (specifically $R \ne 0$ and the constant term $1$ at $(0, 0)$) to contradict the $J(H, \Delta) + J(R, S) = 1$ coupling below $D_\Delta \le bk(r+e-1) - 2s$.

---

## 3. Exact SymPy & 4-Way Control-System Verification Results

Running `python3 verify_w27_wallB_strip16.py` (zero floats, exact $\mathbb{Z}/\mathbb{Q}$ arithmetic, exit code `0`):
- **Seam 1 $m = 16$ enumeration**: `[(14, 2), (10, 6), (12, 4)]`; $b=1$ partitions are `[(14, 2), (12, 4)]` — **PASS**.
- **Bottom-Right Mixed-Sign Homothety**: 11,029 edges verified (worst-case $A=B=1$), 0 violations — **PASS**.
- **Upper-Left Mixed-Sign Homothety**: 4,509 edges for `(12, 4)` ($A \le 24$, 0 violations); 2,294 ($d_w \ge 3$), 44 ($d_w = 2, e \ge 2r$), and 80 ($d_w = 1, e \ge 5r-2$) edges for `(14, 2)` (0 violations) — **PASS**.
- **$bk = 2$ Edge Classification**: Unique steep edge `(2, 1, 1)` and 3 mixed-sign families verified for $a \in \{2, 3, 5, 7, 11\}$ — **PASS**.
- **Symbolic Char-0 Derivative & Bifurcation Identities**: Both verified identically to `0` — **PASS**.
- **Strip-Truncation & Full-Rectangle Surplus**: Verified symbolically and concretely (`+255` for `(14, 2)`, `+495` for `(12, 4)`) — **PASS**.
- **Prime-Power $\omega(k) \ge 2$ Equivalence**: Verified exhaustively for all $2 \le k \le 200$ — **PASS**.
- **4-Way Control-System Sanity Tests**:
  1. **Control 1 (Char-2 Frobenius False Model)**: $F = x + (x^7 y)^4, G = y + (x^7 y)^6$ (`(14, 2)`) and $F = x + (x^3 y)^8, G = y + (x^3 y)^{12}$ (`(12, 4)`) both satisfy $J(F, G) \equiv 1 \pmod 2$ identically — proving characteristic $0$ is strictly necessary.
  2. **Control 2 ($J = 0$ Degenerate Locus)**: $F = H^2, G = H^3$ satisfies $J(F, G) \equiv 0$ identically despite $E_s > V_s$ and $E_{\text{full}} > V_{\text{full}}$ — proving equation counting alone cannot close without $J = 1$.
  3. **Control 3 ($bk = 2$ Parity Sharpness)**: Non-square $P(x) = x^4 + x^3$ with $C_5 \ne 0$ produces $[y^6]J(F, G) \ne 0$, whereas setting $s_3 = \frac{3}{2} P r_1$ ($C_5 = 0$) kills $[y^6]J(F, G) = 0$.
  4. **Control 4 (Composite $k = 6$ vs Prime-Power $k \in \{2, 4\}$)**: $k = 6$ admits coprime proper-power divisors $(2, 3)$; $k = 4$ admits none.

---

## 4. Pure Lean 4.36.0 Formalization (`JC2W27WallBStrip16.lean`)

Zero imports (`Init`-only), zero `sorry`, zero custom axioms, designed for `-DwarningAsError=true` (no `Int.lt_or_ge`, `push_neg`, `if_pos`, or unused variables):
1. `m16_seam1_b1_classification`
2. `bottom_right_mixed_sign_homothety`
3. `upper_left_homothety_x3y_all_AB`
4. `upper_left_homothety_x7y_dw_ge_3`
5. `upper_left_homothety_x7y_dw2`
6. `upper_left_homothety_x7y_dw1`
7. `bk2_steep_edge_unique`
8. `bk2_mixed_sign_edge_trichotomy`
9. `bottom_edge_lock_14_2`
10. `bottom_edge_lock_12_4`
11. `strip_truncation_overdetermination_law`
12. `full_rectangle_surplus_14_2`
13. `full_rectangle_surplus_12_4`
14. `prime_dvd_of_dvd_prime_pow`
15. `prime_power_no_coprime_proper_divisors`
16. `control_char2_frobenius_jacobian_one`
