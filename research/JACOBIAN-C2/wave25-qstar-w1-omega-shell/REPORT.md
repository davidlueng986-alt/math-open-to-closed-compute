# Wave 25 (`W25-01` — Wall 1A): Sub-Leading $\Omega_\mu$-Shell Coupling for the $q_1 \mid E_0$ Negative-Slope $i_{\min} = 0$ Family

- **Date**: December 3, 2026
- **Builds directly on**: Wave 24 `W24-01` (`85485576`) — zero re-proving of $E_0 = 3$, $m \le 15$, or Theorem A ($q_1 \mid E_0$, $j_{\min} \mid (d_Z - E_0/q_1)$).
- **Files**:
  - `JC2QStarW1OmegaW25.lean` (Pure Lean 4.36.0 core, zero imports, zero `sorry`, zero custom axioms, `#print axioms` on all 8 theorems, `-DwarningAsError=true` clean)
  - `verify_w25_qstar_w1_omega_shell.py` (Exact SymPy verification, ZERO floats — 100% PASS)

## 1. Executive Verdict & Epistemic Ledger

**Honest Verdict**: **PARTIAL CLOSURE + RAZOR-SHARP LIFT-OBSTRUCTION DIAGNOSIS (`OPEN` for the full $q_1 \mid E_0$ family starting at $m = 16$).**

Attacking the $q_1 \mid E_0$ negative-slope $i_{\min} = 0$ Obstruction I-C family via **sub-leading $\Omega_\mu$-shell coupling** produces four unconditionally proved structural theorems — closing 100% of **$m = 20$ and $m = 24$** (and all $m \in \{17..20, 22..24, 26..27, 29, 31, 34..35\}$) across ALL coprime $r, e \ge 2$, killing the **entire pure-$\mu_{\mathrm{target}}$-congruence sub-algebra** via $Z = 0$ centralizer-ODE coupling ($\psi(0) = -c/(r j_{\min} \Phi(0)^r) \ne 0$), locking out $P_{w_P - 1}$ via the Newton polygon, forcing the first off-congruence shell $\Delta\sigma = 1$ to zero at $m = 16$ ($\det M_1 = \frac{5(2 \mp \sqrt{6})}{26244} \ne 0$) and $\Delta\sigma \in \{1, 3, 7\}$ to zero at $m = 28$ ($-\frac{1}{16} \ne 0$), and rigidly pinning multi-root ($s = 2$) root ratios ($a = 3/2$ at $m = 28$, $a = 7/5$ at $m = 32$, $a = \frac{3 \pm \sqrt{5}}{2}$ at $m = 25$).

Crucially, however, we **prove why local sub-leading $\Omega_\mu$-shell coupling at $Z = 1$ CANNOT universally kill the $q_1 \mid E_0$ family**: at every sub-leading $t$-shell $\Delta\sigma = k \Delta w$ ($k \ge 1$), the linear system of $(g - t_{\min}) + 1$ pole equations in $L_F$ variables satisfies the **Exact Dimension-Balance Identity**
$$L_F \ge (g - t_{\min}) + 1 \iff L_F + t_{\min} > g,$$
which is **algebraically identical** to the Obstruction I-C survival inequality. At the minimal witness $m = 16$ (`(16, 12, 4, 3, 3, 4, -1/4)`), we explicitly solve $\Delta\sigma = 5$ ($a_1 = -1, b_1 = -2 c_2$), $\Delta\sigma = 10$ ($a_2 = -1, b_2 = -c_2$), and the sub-leading $w = -14$ centralizer ODE ($a_3 = -2$, uniquely pinning $F_7(Z) = -(Z - 1)^5(2Z - 3)(Z^2 - Z + 1)$ and rational $\psi_2(Z)$), while the $w = -12$ ODE has identically zero symplectic residue.

| Claim / Component | Status | Scope & Exact Mechanism |
| :--- | :---: | :--- |
| **Universal Coprimality & Pure-Congruence $Z = 0$ Kill (Theorems 1–2)** | **`PROVED`** | $D = (e+r)q_1 j_{\min} - (q_1 - p_1) = g \Delta w \equiv p_1 \pmod{q_1} \implies \gcd(q_1, D) = \gcd(q_1, g) = \gcd(q_1, \Delta w) = 1$. Whenever $\Delta w > r j_{\min}$, every pure-congruence $P$ has $(P^{e/r})_{w_R} \equiv 0$ at $Z = 0$, contradicting $\psi(0) = -c/(r j_{\min} \Phi(0)^r) \ne 0$. (`coprime_q_D_universal`, `pure_congruence_Z0_obstruction`) |
| **Universal All-$(r, e)$ Closure of $c_{\mathrm{num}} \le a_1$ & $m \in \{20, 24\}$ (Theorems 3, 6)** | **`PROVED`** | For all coprime $r, e \ge 2$ and $a_1 \ge 2$, $g \le c_{\mathrm{num}} \le a_1 \implies L_F + t_{\min} \le g$. Closes 100% of $m = 20$ (all 3 positive-$c_{\mathrm{num}}$ tuples have $c_{\mathrm{num}} \le a_1$) and $m = 24$ (0 tuples pass Theorem A). (`cnum_le_a1_universal_closure`, `m20_m24_all_re_closed_cert`) |
| **Newton-Polygon Top-Weight Lockout & $\Delta\sigma = 1$ Rigidity (Theorem 4)** | **`PROVED`** | Whenever $\mu_{\mathrm{target}} < 1$ ($D_0 < \Delta w$), $P_{w_P - 1}$ requires $g_{\min} \ge r d_Z > r d_Z - 1 = k_{\max}$. At $m = 16$ ($r=3,e=4$), $\Delta\sigma = 1$ is forced to $0$ ($\det M_1 = \frac{5(2\mp\sqrt{6})}{26244} \ne 0$); at $m = 28$ ($r=2,e=5$), $\Delta\sigma \in \{1, 3, 7\}$ are forced to $0$ ($-\frac{1}{16} \ne 0$). (`newton_polygon_top_weight_lockout`) |
| **Exact $s = 1$ Sub-Leading $t$-Ratio & $s = 2$ Root Rigidity** | **`PROVED`** | For all $s = 1$ ($\Phi = (Z-1)^{d_Z}$) $q_1 \mid E_0$ tuples, $u = Z/(Z-1)$ gives a unique rational $\psi(Z) \in \mathbb{Q}(Z)$ with exact $t^1/t^0$ ratio $\frac{(1-q_1)(q_1(k_\infty-1)+1)}{q_1(q_1(k_\infty-2)+1)} - \frac{1}{q_1}$. For $s = 2$, the ODE pins $a = \frac{3\pm\sqrt{5}}{2}$ ($m=25$), $a = 3/2$ ($m=28$), $a = 7/5$ ($m=32$). |
| **Lift-Obstruction Dimension-Balance Identity (Theorem 5)** | **`PROVED`** | At every sub-leading $t$-shell $\Delta\sigma = k \Delta w$, $\#P\text{-vars} = L_F$ vs. $\#Q\text{-eqs} = (g - t_{\min}) + 1$, giving $L_F \ge (g - t_{\min}) + 1 \iff L_F + t_{\min} > g$. (`subleading_shell_dimension_balance`, `m16_m28_m32_subleading_witnesses`) |
| **Universal All-$(m, r, e)$ Closure of $q_1 \mid E_0$ ($m \ge 16$)** | **`OPEN`** | Local sub-leading $\Omega_\mu$-shell coupling is explicitly solvable at $m = 16$ through $\Delta\sigma = 15$ and $w = -14$. See Section 3 for the exact surviving family and missing global mechanism. |

## 2. Sub-Leading $\Omega_\mu$-Shell Coupling Analysis ($m = 16, 20, 24, 25, 28, 32$)

Using the exact symplectic coordinate change $u_0 = v^{-1}, y = v^{q_1} Z$ (for $p_1 = 1$, where $[F, G]_{u_0, y} = -v^{-2} [F, G]_{v, Z}$ and $w(v^k F(Z)) = k$) and $\Omega_\mu$-shell index $\sigma(v^w t^\gamma) = \Delta w \cdot \gamma - D_0 \cdot w$:

1. **Why Pure-$\mu_{\mathrm{target}}$-Congruence Fails Everywhere ($\Delta w > r j_{\min}$)**:
   Setting $Z = 0$ in the leading centralizer ODE $[H^r, R_{w_R}] = c$ gives $\psi(0) = -\frac{c}{r j_{\min} \Phi(0)^r} \ne 0$. Since $\gcd(q_1, \Delta w) = 1$, the first lower congruence weight $w = r q_1 j_{\min} - k \Delta w$ divisible by $q_1$ is at $k = q_1$, giving $w = q_1(r j_{\min} - \Delta w) \le -q_1 < 0$ whenever $\Delta w > r j_{\min}$. Hence $P(0, y) = \Phi(0)^r y^{r j_{\min}}$ has no lower $y$-terms, forcing $(P^{e/r})_{w_R}/(u_0 y^{1 - r j_{\min}})$ to vanish at $Z = 0$, contradicting $\psi(0) \ne 0$. Thus off-congruence sub-leading shells MUST be nonzero.
2. **Explicit Solution at the Minimal Witness $m = 16$ (`(16, 12, 4, 3, 3, 4, -1/4)`)**:
   Here $q_1 = 4, p_1 = 1, j_{\min} = 1, d_Z = 3, s = 1, \Phi(Z) = (Z - 1)^3, N = 20, D = 25, c_{\mathrm{num}} = g = 5, D_0 = 4, \Delta w = 5, L_F = 2, t_{\min} = 4$:
   - **$\Delta\sigma = 0$**: $c_2 = \frac{6 \pm \sqrt{6}}{18} c_1^2$.
   - **$\Delta\sigma = 1$** ($P_{[-2]}: w \in \{8, 3\}$): $2 \times 2$ homogeneous system with $\det M_1 = \frac{5(2 \mp \sqrt{6})}{26244} \ne 0 \implies P_{[-2]} \equiv 0$.
   - **$\Delta\sigma = 4$**: $w = 11$ is locked out by the Newton polygon ($g_{\min} = 9 > 8 = k_{\max}$).
   - **$\Delta\sigma = 5$ ($t^1$) & $\Delta\sigma = 10$ ($t^2$)**: Square $2 \times 2$ systems matching $w = -4$ ($t^{-3}, t^{-2}$) and $w = -9$ ($t^{-7}, t^{-6}$ of $(1+t)^{-2}(1 - 4t)/(15 t^8)$) yield unique exact solutions $a_1 = -1, b_1 = -2 c_2$ and $a_2 = -1, b_2 = -c_2$.
   - **Sub-leading $w = -14$ ODE** ($[P_{12}, R_{-14}] + [P_7, R_{-9}] = 0$): Rational solvability forces $2 b_2 + 5 b_3 = 0 \implies a_3 = -2$, uniquely pinning $F_7(Z) = -(Z - 1)^5(2Z - 3)(Z^2 - Z + 1)$ and exact rational $\psi_2(Z) = -\frac{108 Z^4 - 405 Z^3 + 600 Z^2 - 472 Z + 180}{270(Z - 1)^{12}}$.
   - **Sub-leading $w = -12$ ODE** ($[P_{12}, R_{-12}] + [P_9, R_{-9}] = 0$): $[P_{12}, R_{-12}]/u_0^3 = -12 \frac{d}{dZ}((Z - 1)^9 \psi_{-12})$, whose RHS has $\operatorname{Res}_{Z = 1} \equiv 0$ identically for all $\deg F_9 \le 8$ by symplectic exactness.

## 3. Razor-Sharp Lift-Obstruction Diagnosis

- **Exact Surviving Parameter Family**: $q_1 \mid E_0$ negative-slope $i_{\min} = 0$ tuples satisfying $j_{\min} \mid (d_Z - E_0/q_1)$, $k_\infty = (d_Z - E_0/q_1)/j_{\min} \ge s \ge 1$, and $c_{\mathrm{num}} > a_1$ with $L_F + t_{\min} > g$ (for $s = 1$, all $\Phi = (Z-1)^{d_Z}$ survive the leading ODE; for $s \ge 2$, only isolated rigid root ratios survive).
- **Minimal Witnesses**:
  - **Minimal $s = 1$ witness**: $m = 16$, $(16, 12, 4, 3, 3, 4, -1/4)$ ($L_F = 2, t_{\min} = 4, g = 5$).
  - **Next $s = 1$ witnesses**: $m = 21$ $(r=3, e=7)$, $m = 25$ $(r=5, e=9)$, $m = 28$ $(r=2, e=5, L_F = 1)$.
  - **Minimal $s = 2$ witnesses**: $m = 25$ $(r=2, e=3, a = \frac{3\pm\sqrt{5}}{2})$, $m = 28$ $(r=2, e=3, a = 3/2)$, $m = 32$ $(r=3, e=7, a = 7/5)$.
- **Exact Missing Mechanism**: Local $Z = 1$ $\Omega_\mu$-shell perturbation theory cannot break the $L_F \ge (g - t_{\min}) + 1$ dimension balance, while off-congruence $\gamma_s P^{s/r}$ terms ($s < e$) absorb $Z = 0$ forcing. Closing Wall 1A requires **global simultaneous $Z = 0 \leftrightarrow Z = 1$ finite-degree termination** (coupling Newton-polygon degree caps across all $w$-shells with the $u_0 = 0$ Bézout identity $P_{u_0}(0, y) Q_y(0, y) - P_y(0, y) Q_{u_0}(0, y) = c$) or an **orthogonal global genus / Belyi / Abhyankar–Moh topological obstruction**.

## 4. Mandatory 4-Way Control-System Sanity Tests (`verify_w25_qstar_w1_omega_shell.py`, ZERO floats)

| Control System | Result | Exact Mechanism Preventing False Closure |
| :--- | :---: | :--- |
| **(i) Alpöge 3D Unimodular Control ($m \in \{16, 20, 24, 32\}$)** | **PASS** | $\det J(x^{2m}+y, x^{3m}+z, x) = 1$; 2D centralizer escapes 1D centralizer-ODE & $\Omega_\mu$-shell rigidity. |
| **(ii) Char-$p$ Frobenius ($p \in \{2, 3, 5, 7\}$)** | **PASS** | $\det J \equiv 1 \pmod p$ survives for all $p \in \{2, 3, 5, 7\}$; mod $p = 2 \mid q_1 = 4$, the $m = 16$ ODE collapses algebraically to $\psi(Z) = 1/(Z+1)^8 \in \mathbb{F}_2(Z)$. |
| **(iii) Laurent $\mathrm{CE}_2$ ($\mathbb{C}[u_0^{\pm 1}, y^{\pm 1}]$)** | **PASS** | $[-3 u_0^{10} y^2 + u_0^{-2}, \; u_0^{15} y^3 - \frac{1}{2} u_0^3 y] = 1$ escapes with $d_Z = 0 < 2, j_{\min} = 0 < 1$. |
| **(iv) Valid Char-0 Tame Keller Towers ($r \mid e$, $m \in \{16, 20, 24, 32\}$)** | **PASS (ZERO false kills)** | $g = y + x^m, P = g^3 + x, Q = P^2 + g$ has $\det J = 1$ ($\gcd(r, e) = 3 \ne 1, E_0 = 0$). |
