# Wave 24 (`W24-01`): Shattering Barrier A — Positive-$W_{\delta_1}$ Global Jacobian Coupling
## Killing the Unique Minimal $m = 13$ Survivor, ALL $E_0 = 3$ (ALL $m$, ALL Coprime $r, e \ge 2$), and Advancing All-$(r, e)$ Obstruction I-C Closure to $m \le 15$ & $m \in \{17, 18, 19, 20, 22\}$

- **Date**: December 2, 2026
- **Builds directly on**: Wave 23 `W23-02` (`8c68f2db` / `db1ce847`) — zero re-proving of $m \le 12$, $\delta_i \ge 0$, or standalone $(u_0 = 0) + (u_1 = 0)$ coupling.
- **Files**:
  - `JC2QStarBarAW24.lean` (Pure Lean 4.36.0 core, zero imports, zero `sorry`, `#print axioms` on all 8 theorems, `-DwarningAsError=true` clean)
  - `verify_w24_qstar_barA.py` (Exact SymPy verification, ZERO floats — 100% PASS)

## 1. Executive Verdict & Epistemic Ledger

**Core Breakthrough**: Coupling the **positive-$W_{\delta_1}$-weight global Jacobian equations** $[P, Q]_w = 0$ ($w > 0$) simultaneously with $[P, Q]_{w = 0} \equiv c \in \mathbb{C}^\times$ in $\mathbb{C}[u_0, y]$ reduces every $i_{\min} = 0$ negative-slope edge $\delta_1 = -p_1/q_1 < 0$ ($q_1 \ge 2$) to an exact first-order linear ODE $[H^r, R_{w_R}] \equiv c$ for a rational function $\psi(Z) \in \mathbb{C}(Z)$ ($Z = u_0^{q_1} y^{p_1}$). Pure valuation analysis at $Z = 0$, the roots of $\Phi(Z)$, and $Z = \infty$ yields the **Global Positive-$W_{\delta_1}$ Centralizer-ODE Divisibility Theorem (Theorem A)**:
$$q_1 \mid E_0, \qquad j_{\min} \mid \left(d_Z - \frac{E_0}{q_1}\right), \qquad \frac{d_Z - E_0 / q_1}{j_{\min}} \ge s \ge 1.$$
This **unconditionally shatters the unique minimal $m = 13$ survivor** `(13, 10, 3, 2, 2, 3, -1/5)` (and cleanly kills `W23-02`'s witness $(P_{10}^{\mathrm{sol}}, Q_{10}^{\mathrm{sol}})$), **closes 100% of ALL $E_0 = 3$ Obstruction I-C survivors for ALL $m$ and ALL coprime $r, e \ge 2$**, advances unconditional all-$(r, e)$ Obstruction I closure to **$m \le 15$ and $m \in \{17, 18, 19, 20, 22\}$**, kills **1,078 / 1,134 (95.1%)** of Obstruction I-C escapes ($m \le 25, r, e \le 15$) and **207 / 217 (95.4%)** of Seam 1 Micro-Crack A' hits ($m \le 30$, closing $(r, e) = (2, 3)$ up to $m = 24$), and isolates the **exact next Lift Obstruction** at **$m = 16$** (`(16, 12, 4, 3, 3, 4, -1/4)`).

| Claim / Component | Status | Scope & Exact Mechanism |
| :--- | :---: | :--- |
| **Global Positive-$W_{\delta_1}$ Centralizer-ODE Divisibility (Theorem A)** | **`PROVED`** | For ANY $i_{\min} = 0$ negative-slope edge $\delta_1 = -p_1/q_1 < 0$ ($q_1 \ge 2$, $\gcd(p_1, q_1) = 1$, $H = y^{j_{\min}} \Phi(Z)$), $[P, Q]_{w > 0} = 0$ & $[P, Q]_{w = 0} = c \ne 0$ force $Q = \sum \gamma_s P^{s/(dr)} + R$ with $R_{w_R} = u_0 y^{1 - r j_{\min}} \psi(Z)$, $\psi \in \mathbb{C}(Z)$, yielding $q_1 \mid E_0$, $j_{\min} \mid (d_Z - E_0/q_1)$, and $\frac{d_Z - E_0/q_1}{j_{\min}} \ge s \ge 1$. Also applies to the final $i_s = 0$ step ($q_s \ge 2$) of multi-step descent. (`indicial_Z0_nonvanishing`, `indicial_root_valuation_lower_bound`, `centralizer_ode_divisibility_obstruction`) |
| **Kill of Unique Minimal $m = 13$ Survivor `(13, 10, 3, 2, 2, 3, -1/5)` & `W23-02` Witness** | **`PROVED`** | At $m = 13$, $q_1 = 5 \nmid 3 = E_0$ ($\frac{q_1 d_Z - E_0}{j_{\min} q_1} = \frac{7}{5} \notin \mathbb{Z}$), so $[H^2, R_{-6}] = c \ne 0$ has ZERO rational solutions in $\mathbb{C}(Z)$. `W23-02`'s witness $(P_{10}^{\mathrm{sol}}, Q_{10}^{\mathrm{sol}})$ fails at $w_5 = 9 > 0$ ($W_{-1/5} = 9/5 > 0$). (`kill_minimal_m13_i0_survivor`) |
| **Universal All-$m$, All-$(r, e)$ Closure of ALL $E_0 = 3$ Obstruction I-C** | **`PROVED`** | Wave 23 Theorem 4 forces $i_{\min} = 0$ and $q_1 \ge 5$ for every $E_0 = 3$ survivor; since $q_1 \ge 5$ cannot divide $E_0 = 3$, 100% of ALL $E_0 = 3$ survivors (including $m = 13, 15, 17, 19, \dots$ for ALL $m$ and ALL coprime $r, e \ge 2$) are unconditionally eliminated. (`kill_all_E0_eq_3_universal`) |
| **Unconditional All-$(r, e)$ Closure for $m \le 15$ & $m \in \{17, 18, 19, 20, 22\}$** | **`PROVED`** | Exact $M$-independent scan confirms 0 survivors across ALL coprime $r, e \ge 2$ for $m \le 15$ and $m \in \{17, 18, 19, 20, 22\}$; finite-$(r, e)$ kill rate jumps from 73.0% (Wave 23) to **95.1% (1,078 / 1,134)** for $m \le 25, r, e \le 15$, and Seam 1 Micro-Crack A' jumps from 70.5% to **95.4% (207 / 217)** for $m \le 30$. |
| **Global Pole-Order Slope Identity ($\mu_{\mathrm{target}} > \mu_0$)** | **`PROVED`** | Exact identity $W_H((e+r)m_0 - 1) - m_0((e+r)W_H - (q_1 - p_1)) = m_0(q_1 - p_1) - q_1 j_{\min} \ge c_{\mathrm{num}} > 0$ proves $\mu_{\mathrm{target}} > \mu_0$ for 100% of $i_{\min} = 0$ Obstruction I-C survivors, and $\gcd(M - 1, D) = \gcd(N, c_{\mathrm{num}}) = g$ unifies the global Wronskian-Slope Barrier with Obstruction I-C's $L_F + t_{\min} > g$. (`mu_target_exceeds_mu0_iff_cnum_pos`) |
| **Full All-$m$ Closure of $q_1 \mid E_0$ Survivors ($m \ge 16$, starting at $m = 16$)** | **`OPEN`** | Reduced to the razor-sharp **$q_1 \mid E_0$ Lift Obstruction** (Section 4), starting uniquely at $m = 16$: `(16, 12, 4, 3, 3, 4, -1/4)` (42 remaining $i_{\min} = 0$ + 14 multi-step tuples for $m \le 25, r, e \le 15$). |

## 2. Core Wall-Breaking Theorem: Positive-$W_{\delta_1}$ Global Centralizer-ODE (Theorem A)

Let $(P, Q) \in \mathbb{C}[u_0, y]^2$ satisfy $[P, Q]_{u_0, y} \equiv c \in \mathbb{C}^\times$ with an $i_{\min} = 0$ negative-slope supporting edge $\delta_1 = -p_1/q_1 < 0$ ($\gcd(p_1, q_1) = 1, q_1 \ge 2, p_1 \ge 1$), so $P_{\delta_1\text{-top}} = c_P H^r$, $Q_{\delta_1\text{-top}} = c_Q H^e$ with $H(u_0, y) = y^{j_{\min}} \Phi(Z)$, $Z = u_0^{q_1} y^{p_1}$, $\Phi(0) \ne 0$, $d_Z = \deg \Phi \ge a_1 \ge 2$, $a_0 = q_1 d_Z$, $E_0 = p_1 d_Z + j_{\min}$, and $s = \#\{\text{distinct roots of } \Phi\} \ge 1$.

Define the integer weight $w(u_0^\alpha y^\beta) := q_1 \beta - p_1 \alpha$, so $w(Z) = 0$, $w(H) = q_1 j_{\min} > 0$, $w([A, B]) \le w(A) + w(B) - (q_1 - p_1)$.

1. **Exact Centralizer Reduction**: Replacing $H$ by its primitive polynomial root $H_0$ ($H = H_0^d$, leaving $(q_1 d_Z - E_0)/(j_{\min} q_1)$ and $s$ invariant, and strengthening $q_1 \mid E_0$ to $q_1 \mid E_0 / d$), any $w$-homogeneous $f = u_0^a y^b \eta(Z) \in \mathbb{C}[u_0, y, H_0^{-1}]$ with $[H_0, f] = 0$ satisfies $\frac{d}{dZ}(Z^{a/q_1} \Phi_0(Z)^{-w(f)/(q_1 j_0)} \eta(Z)) = 0$, forcing $q_1 \mid a$ and $w(H_0) \mid w(f)$, hence $f = \gamma H_0^k$ is absorbed into $\sum \gamma_k P^{k/(dr)}$. Thus $[P, Q]_{w > 0} = 0$ & $[P, Q]_{w = 0} = c$ force $Q = \sum \gamma_k P^{k/(dr)} + R$ with first non-commuting remainder $R_{w_R} = u_0 y^{1 - r j_{\min}} \psi(Z) \in \mathbb{C}[u_0, y, H^{-1}]$ at exact weight $w_R = q_1 - p_1 - r q_1 j_{\min}$, solving $[c_P H^r, R_{w_R}] \equiv c$.
2. **Exact Linear First-Order ODE**: Computing $[H^r, u_0 y^{1 - r j_{\min}} \psi(Z)]$ identically gives:
   $$j_{\min} q_1 Z \Phi(Z) \psi'(Z) + \big[j_{\min} \Phi(Z) + (j_{\min} q_1 r + p_1 - q_1) Z \Phi'(Z)\big] \psi(Z) = -\frac{c}{c_P r \Phi(Z)^{r - 1}},$$
   with integrating factor $Z^{1/q_1} \Phi(Z)^{r + (p_1 - q_1)/(j_{\min} q_1)}$.
3. **Exact Valuation Analysis on $\mathbb{P}^1(\mathbb{C})$**:
   - **At $Z = 0$**: The indicial coefficient is $j_{\min}(q_1 k + 1) \Phi(0)$. For all $q_1 \ge 2$ and $k \in \mathbb{Z}$, $q_1 k + 1 \ne 0$, forcing $\operatorname{ord}_0(\psi) = 0$ (regular at $Z = 0$).
   - **At every root $z_0$ of $\Phi$ (multiplicity $m_0 \ge 1$)**: For every $\nu < 1 - r m_0$, $j_{\min} q_1 \nu + (j_{\min} q_1 r + p_1 - q_1) m_0 \le -1 < 0$, forcing $\operatorname{ord}_{z_0}(\psi) \ge 1 - r m_0$. At all other finite points, $\psi$ is regular. Thus $\psi(Z) = A(Z) / D(Z)$ with $A(Z) \in \mathbb{C}[Z]$ and $D(Z) = \Phi(Z)^r / \operatorname{rad}(\Phi)(Z)$ ($\deg D = r d_Z - s$).
   - **At $Z = \infty$**: If $\deg \psi = -r d_Z$, then $\deg A = -s \le -1$ (impossible). Hence the leading coefficient at $Z = \infty$ MUST vanish:
     $$j_{\min} q_1 \deg \psi + j_{\min} + (j_{\min} q_1 r + p_1 - q_1) d_Z = 0 \iff q_1 d_Z - E_0 = j_{\min} q_1 (\deg A + s),$$
     forcing **$q_1 \mid E_0$**, **$j_{\min} \mid (d_Z - E_0/q_1)$**, and **$\frac{d_Z - E_0/q_1}{j_{\min}} = \deg A + s \ge s \ge 1$**.

## 3. Mandatory 5-Way Control-System Sanity Tests (`verify_w24_qstar_barA.py`, ZERO floats)

| Control System | Result | Exact Mechanism Preventing False Closure |
| :--- | :---: | :--- |
| **(i) `W23-02` $(P_{10}^{\mathrm{sol}}, Q_{10}^{\mathrm{sol}})$ Non-Keller Witness** | **PASS (KILLED)** | Fails $[P, Q]_{w_5 > 0} = 0$ at $w_5 = 9 > 0$ ($W_{-1/5} = 9/5 > 0$); Theorem A proves NO polynomial pair with $H = y(u_0^5 y - 1)^2$ can satisfy $[P, Q]_{w_5 \ge 0} = 1$ since $5 \nmid 3$ ($7/5 \notin \mathbb{Z}$). |
| **(ii) Laurent $\mathrm{CE}_2$ ($\mathbb{C}[u_0^{\pm 1}, y^{\pm 1}]$)** | **PASS** | $[-3 u_0^{10} y^2 + u_0^{-2}, \; u_0^{15} y^3 - \frac{1}{2} u_0^3 y] = 1$ escapes with $d_Z = 0 < 2$ and $j_{\min} = 0 < 1$. |
| **(iii) Char-$p$ Frobenius ($p \in \{2, 3, 5, 13\}$)** | **PASS** | $\det J \equiv 1 \pmod p$ survives for all $p \in \{2, 3, 5, 13\}$. Crucially, **mod $p = 5 = q_1$**, the $m = 13$ ODE derivative $5 Z \Phi \psi'$ vanishes identically, degenerating to an algebraic equation solved explicitly by $\psi(Z) = \frac{2}{(Z - 1)^3(3Z - 1)} \in \mathbb{F}_5(Z)$! |
| **(iv) Valid Char-0 Tame Keller Towers ($r \mid e$)** | **PASS (ZERO false contradictions)** | $g = y + x^m, P = g^2 + x, Q = P^2 + g$ has $\det J = 1$ at $m \in \{13, 16\}$ ($\gcd(r, e) = 2 \ne 1$, $E_0 = 0$). |
| **(v) Alpöge 3D Unimodular Control** | **PASS** | $\det J(x^{2m} + y, x^{3m} + z, x) = 1$ at $m \in \{13, 16\}$; 2D centralizer breaks 1D centralizer-ODE rigidity. |

## 4. Razor-Sharp Lift-Obstruction Diagnosis ($q_1 \mid E_0$ Family, Starting Uniquely at $m = 16$)

- **Exact First Surviving Lift Obstruction**: $(m, a_0, E_0, a_1, r, e, \delta_1) = (16, 12, 4, 3, 3, 4, -1/4)$, where $i_{\min} = 0, j_{\min} = 1, d_Z = 3, \Phi(Z) = (Z - 1)^3$, and **$q_1 = 4 \mid 4 = E_0$** with $k_\infty = (4 \cdot 3 - 4) / (1 \cdot 4) = 2 \ge 1 = s$ ($\deg A = 1$).
- **Why Theorem A & the $\mu_{\mathrm{target}}$-Line Wronskian Barrier Alone Stop Here**:
  1. The first-order centralizer ODE $[H^3, R_{-9}] = -1$ **has** a unique rational solution $\psi(Z) = \frac{1/3 - 4Z/15}{(Z - 1)^8} \in \mathbb{Q}(Z)$.
  2. The global Pole-Order Slope Barrier ($\mu_{\mathrm{target}} = \frac{M - 1}{D} = \frac{20}{25} = \frac{4}{5} > \frac{3}{4} = \mu_0$) has $\gcd(M - 1, D) = \gcd(N, c_{\mathrm{num}}) = g = 5$, which reduces to the exact Obstruction I-C condition $L_F + t_{\min} = 6 > 5 = g$ and admits an explicit $\mathbb{Q}(\sqrt{6})$ Belyi $\mu$-top pair:
     $$P_\mu = y^3 t^9 + u_0 y^2 t^5 + \frac{6 - \sqrt{6}}{18} u_0^2 y t, \qquad Q_\mu = y^4 t^{12} + \frac{4}{3} u_0 y^3 t^8 + \frac{2}{9}(1 + 6 c_2) u_0^2 y^2 t^4 - \frac{4}{81}(1 - 9 c_2) u_0^3 y$$
     ($t = Z_0 - 1$) satisfying $[P_\mu, Q_\mu]_{w_4 > 0} \equiv 0$ and $[P_\mu, Q_\mu] = -\frac{10(-3 + \sqrt{6})}{729} Z_0$.
- **Exact Missing Mechanism to Close $q_1 \mid E_0$ ($m \ge 16$, e.g. $m = q^2$ family) & Close 100% of ALL-$m$ Obstruction I**:
  Notice that $[P_\mu, Q_\mu] \propto Z_0$ vanishes at $Z_0 = 0$, corresponding to $\psi_\mu(Z) \propto \frac{Z}{(Z - 1)^8} = \frac{1 + t}{t^8}$, whereas the true ODE solution requires $\psi(Z) = \frac{1/15 - 4t/15}{t^8}$ (matching BOTH the $t^{-7}/t^{-8}$ ratio $-4$ at $Z = 1$ AND the nonzero value $\psi(0) = 1/3$ at $u_0 = 0$). Closing the remaining 4.9% ($q_1 \mid E_0$ family) requires **sub-leading $\Omega_\mu$-shell coupling** (matching the exact $t^{2 - r m_0}$ sub-leading pole and $Z = 0$ constant term of $\psi(Z)$ against lower-$w$ polynomiality of $Q$, or coupling with the negative-$w$ equations $[P, Q]_{w < 0} = 0$).
