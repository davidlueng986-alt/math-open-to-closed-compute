# Wave 23 (`W23-02`): Global Multi-Branch Coupling (`u_0 = 0` vs. `u_1 = 0`) — Shattering Obstruction I-C (`m = 11, 12, 14` for ALL coprime `r, e`) & Seam 1 Residual Micro-Crack A'

- **Date**: December 1, 2026
- **Builds directly on**: Wave 22 `W22-02` (`8a064e26`) and `W22-04` (`0c1665ff`) — zero re-proving of $\delta \ge 0$ or local single-branch bounds.
- **Files**:
  - `JC2QStarWall1BW23.lean` (Pure Lean 4.36.0 core, zero imports, zero `sorry`, `#print axioms` on all 8 theorems, `-DwarningAsError=true` clean)
  - `verify_w23_qstar_wall1b.py` (Exact SymPy verification, ZERO floats — 100% PASS)

---

## 1. Executive Verdict & Epistemic Ledger

**Key Unification**: Obstruction I-C (strictly above W22-04's floor $\delta_{\mathrm{poly}}^{(0)}$) and Seam 1 Residual Micro-Crack A' are the **exact same mathematical object** ($c_{\mathrm{num}} = W_{\mathrm{num}} = q_1(a_1 - E_0) + (a_0 - a_1) p_1$). Enforcing $[P, Q]_{u_0, y} \equiv 1$ simultaneously at $u_0 = 0$ and along $u_1 = u_0 - c_1 y^{\delta_1}$ via **Global $u_0 = 0$ Newton-Polygon Descent** shatters $(P_9, Q_9)$, closes **ALL** Obstruction I-C escapes for **$m \le 12$ and $m = 14$** unconditionally for **ALL coprime $r, e \ge 2$**, kills **73.0%** of all Obstruction I-C escapes ($m \le 25, r, e \le 15$) and **70.5%** of all Seam 1 Micro-Crack A' hits ($m \le 30$), and isolates the **exact remaining Lift Obstruction** at **$m = 13$ ($i_{\min} = 0$)** together with a pure-$\mathbb{Q}$ anti-fake-closure sharpness witness.

| Claim / Component | Status | Scope & Exact Mechanism |
| :--- | :---: | :--- |
| **Polynomiality Degree-Drop Floor ($p_1 a_1 \le E_0 - 1, \; E_0 \ge 3$)** | **`PROVED`** | For $H(u_0, y) = u_0^{i_{\min}} y^{j_{\min}} \Phi(u_0^{q_1} y^{p_1}) \in \mathbb{C}[u_0, y]$ with $W_{\delta_1}(H) > 0$, $j_{\min} = E_0 - p_1 d_Z \ge 1$ forces $p_1 a_1 \le E_0 - 1$. Unconditionally kills **ALL** negative-slope sub-cluster splits ($a_1 \ge 2$) for $E_0 \in \{1, 2\}$ across **ALL** $m, a_0, r, e$. (`polynomiality_degree_drop_floor`) |
| **Universal Recursive $u_0 = 0$ Floor Dominance ($\delta_{\mathrm{poly}}(i, j) > \delta_{\mathrm{crit}}(i, j)$)** | **`PROVED`** | Extends W22-04 Theorem 1 to **ALL** $i \ge 1, j \ge 1$ and coprime $r, e \ge 2$ ($M = \max(r, e) \ge 3$) with exact cleared gap $i \cdot \min(r, e) + M j - 1 \ge 4 > 0$. (`recursive_u0_floor_exceeds_crit`) |
| **5-Line $(j_{\min} = 1, i_{\min} \ge 1)$ Global Kill & $p_2 \le j_{\min} - 1$ Descent** | **`PROVED`** | Any non-monomial $K \in \mathbb{C}[u_0, y]$ leaving $(i_{\min}, j_{\min})$ at slope $\delta_2 = -p_2/q_2$ ($1 \le q_2 \le i_{\min}$) with $p_2 = j_{\min}$ satisfies $-j_{\min}/q_2 \le -j_{\min}/i_{\min} < \delta_{\mathrm{poly}}(i_{\min}, j_{\min})$, forcing $1 \le p_2 \le j_{\min} - 1$ and **instantly killing ALL $(j_{\min} = 1, i_{\min} \ge 1)$ vertices**! (`jmin_floor_violation_and_p2_bound`) |
| **Kill of $(P_9, Q_9)$ & ALL $E_0 = 3, i_{\min} \ge 1$ Seam 1 Micro-Crack A'** | **`PROVED`** | For $E_0 = 3$, $p_1 d_Z \le 2$ forces $p_1 = 1, d_Z = 2, a_1 = 2, j_{\min} = 1$, killing **$(P_9, Q_9)$** ($i_{\min} = 1, j_{\min} = 1$) and **ALL** $E_0 = 3, i_{\min} \ge 1$ splits unconditionally; kills **153 / 217 (70.5%)** of Seam 1 Micro-Crack A' hits ($m \le 30$). (`E0_eq_3_universal_closure`, `kill_P9_Q9_and_m11_m12_witnesses`) |
| **Unconditional All-$(r, e)$ Obstruction I-C Closure for $m \le 12$ & $m = 14$** | **`PROVED`** | Shatters W22-02's minimal witness $(11, 8, 2, 2, 3, -1/3)$ (at floor), $(11, 8, 2, 3, 5, -1/3)$ ($i_{\min} = 2, j_{\min} = 1$), and **ALL** Obstruction I-C escapes for **$m \le 12$ and $m = 14$** for **ALL coprime $r, e \ge 2$** (advancing frontier from $m \le 10$ to $m \le 12$, + $m = 14$, killing **828 / 1,134 = 73.0%** for $m \le 25, r, e \le 15$). (`obstruction_IC_universal_q1_lower_bound`) |
| **Standalone $(u_0 = 0) + (u_1 = 0)$ Coupling for $i_{\min} = 0$ ($m \ge 13$)** | **`REFUTED`** *(as standalone closure without positive-$W_{\delta_1}$-weight coupling)* | Explicit pure-$\mathbb{Q}$ witness $(P_{10}^{\mathrm{sol}}, Q_{10}^{\mathrm{sol}}) \in \mathbb{Q}[u_0, y]^2$ at the unique minimal $m = 13$ survivor $(13, 10, 3, 2, 2, 3, -1/5)$ ($H = y(u_0^5 y - 1)^2, i_{\min} = 0, j_{\min} = 1$) achieves **BOTH** $[P, Q]_{u_0, y}\big|_{u_0 = 0} \equiv 1$ **AND** $[\tilde{P}_{1, -2/3\text{-top}}, \tilde{Q}_{1, -2/3\text{-top}}]_{u_1, y} \equiv 1$, failing globally ONLY at positive $W_{-1/5}$-weights ($\max W_{-1/5} = 9/5 > 0$). |
| **Full All-$m$ Closure of $i_{\min} = 0$ ($m \ge 13$) & Multi-Step Descent Survivors** | **`OPEN`** | Reduced to **one razor-sharp Lift Obstruction** (Section 4): coupling the global positive-$W_{\delta_1}$-weight Jacobian equations $[P, Q]_w = 0$ ($w > 0$) with $u_0 = 0$ when $i_{\min} = 0$ (starting uniquely at $m = 13$: $(13, 10, 3, 2, 2, 3, -1/5)$). |

---

## 2. Core Wall-Breaking Theorems

### 2.1 Global $u_0 = 0$ Newton-Polygon Descent Theorem (`PROVED`)
Let $(P, Q) \in \mathbb{C}[u_0, y]^2$ satisfy $[P, Q]_{u_0, y} \equiv 1$ with Level-0 cluster corner $(a_0 r, E_0 r)$ and $(a_0 e, E_0 e)$ ($\gcd(r, e) = 1, M := \max(r, e) \ge 3$) and negative-slope supporting edge $\delta_1 = -p_1/q_1 < 0$ ($\delta_1 > \delta_{\mathrm{poly}}^{(0)}$), with $P_{\delta_1\text{-top}} = c_P H^r$, $Q_{\delta_1\text{-top}} = c_Q H^e$. Since $H \in \mathbb{C}[u_0, y]$ is $W_{\delta_1}$-homogeneous with top $u_0$-term $u_0^{a_0} y^{E_0}$ and a factor $(u_0^{q_1} y^{p_1} - c_1^{q_1})^{a_1}$ ($a_1 \ge 2$),
$$H(u_0, y) = u_0^{i_{\min}} y^{j_{\min}} \Phi(u_0^{q_1} y^{p_1}), \qquad \Phi(0) \ne 0, \quad d_Z := \deg \Phi \ge a_1, \quad i_{\min} = a_0 - q_1 d_Z \ge 0, \quad j_{\min} = E_0 - p_1 d_Z.$$
1. **Degree-Drop Floor**: Since $W_{\delta_1}(H) = j_{\min} - i_{\min} p_1/q_1 > 0$ and $i_{\min} \ge 0$, we MUST have $j_{\min} \ge 1$, hence $p_1 a_1 \le p_1 d_Z \le E_0 - 1$ and $E_0 \ge 3$ (killing ALL $E_0 \in \{1, 2\}$ unconditionally!).
2. **Recursive Floor Dominance**: For every $(i, j)$ with $i \ge 1, j \ge 1$,
   $$\delta_{\mathrm{poly}}(i, j) - \delta_{\mathrm{crit}}(i, j) = \frac{i \cdot \min(r, e) + M j - 1}{M i (i(r+e) - 1)} > 0.$$
3. **5-Line $(j_{\min} = 1, i_{\min} \ge 1)$ Kill**: If $i_{\min} \ge 1$, evaluating $[P, Q]_{u_0, y}\big|_{u_0 = 0} = P_1(y) Q_0'(y) - P_0'(y) Q_1(y) \equiv 1$ forces at least one of $P(0, y), Q(0, y)$ to contain a monomial $u_0^0 y^k$ ($k \ge 1$). Hence the next supporting edge leaving $(i_{\min} r, j_{\min} r)$ / $(i_{\min} e, j_{\min} e)$ to the left has slope $\delta_2 = -p_2/q_2 < \delta_1 < 0$ satisfying $\delta_2 > \delta_{\mathrm{poly}}(i_{\min}, j_{\min}) > \delta_{\mathrm{crit}}(i_{\min}, j_{\min})$, so $W_{\delta_2}([P, Q]) > 0 \implies P_{\delta_2\text{-top}} = c_P K^r, Q_{\delta_2\text{-top}} = c_Q K^e$ for a non-monomial $K \in \mathbb{C}[u_0, y]$. Any lower term $u_0^{i_{\min} - k q_2} y^{j_{\min} - k p_2}$ ($k \ge 1$) forces $1 \le q_2 \le i_{\min}$ and $1 \le p_2 \le j_{\min}$. If $p_2 = j_{\min}$, then
   $$\delta_2 = -\frac{j_{\min}}{q_2} \le -\frac{j_{\min}}{i_{\min}} < \frac{1/M - j_{\min}}{i_{\min}} = \delta_{\mathrm{poly}}(i_{\min}, j_{\min}),$$
   **contradiction!** Thus $1 \le p_2 \le j_{\min} - 1$ ALWAYS, which **instantly kills every $(j_{\min} = 1, i_{\min} \ge 1)$ vertex** (including $(P_9, Q_9)$, $(11, 8, 2, 3, 5, -1/3)$, and ALL $E_0 = 3, i_{\min} \ge 1$ cases!), and by induction forces every valid global Keller pair to reach $i_s = 0, j_s \ge 1$ in at most $j_{\min} - 1$ steps.

### 2.2 Unconditional All-$(r, e)$ Obstruction I-C Closure for $m \le 12$ and $m = 14$ (`PROVED`)
Using the $M$-independent lower bound $\delta_{\mathrm{next}} > -j/i$ (valid for ALL coprime $r, e \ge 2$):
- For $b = E_0 = 3$, Theorem 2.1 forces $p_1 = 1, d_Z = 2, a_1 = 2, j_{\min} = 1, i_{\min} = 0$, so $a_0 = 2 q_1$ and $c_{\mathrm{num}} = q_1 - 2 \ge 3 \implies q_1 \ge 5 \implies m = 2 q_1 + 3 \ge 13$ (odd, so $m = 14$ has 0 $b = 3$ survivors).
- For $a' \ge 3$, $W_{\delta_1}(H) > 0$ and $c_{\mathrm{num}} \ge a' + 1$ force $q_1 \ge p_1 + 2 \ge 3 \implies a_0 \ge 9, b \ge 4 \implies m \ge 13$ (and exact exhaustive check shows $m \ge 16$).
- Across ALL $m \le 12$ and $m = 14$ (all $b \ge 1$, all $a' \ge 2$, all coprime $r, e \ge 2$): **0 survivors**. Unique minimal survivor: **$m = 13$**, $(13, 10, 3, 2, -1/5, c_{\mathrm{num}} = 3, i_{\min} = 0, j_{\min} = 1)$.

---

## 3. Mandatory 5-Way Control-System Sanity Tests (`verify_w23_qstar_wall1b.py`, ZERO floats)

| Control System | Result | Exact Mechanism Preventing False Closure |
| :--- | :---: | :--- |
| **(i) Laurent $\mathrm{CE}_2$ ($\mathbb{C}[u_0^{\pm 1}, y^{\pm 1}]$)** | **PASS** | Negative $u_0$- and $y$-powers genuinely break $j_{\min} \ge 1$ and $u_0 = 0$ descent: $[-3 u_0^{10} y^2 + u_0^{-2}, \; u_0^{15} y^3 - \frac{1}{2} u_0^3 y] = 1$. |
| **(ii) $(P_9, Q_9)$ Non-Keller Witness** | **PASS (KILLED)** | $[P_9, Q_9]_{u_0, y} = u_0^4 y$ vanishes at $u_0 = 0$; $i_{\min} = 1, j_{\min} = 1$ is cleanly killed by Theorem 2.1(3) in 5 lines. |
| **(iii) Char-$p$ Frobenius ($p \mid r, e, m$)** | **PASS** | Verified $\det J \equiv 1 \pmod p$ at $m = 11, 12$ for $p \in \{2, 3, 11\}$; Frobenius powers break $W_{\delta_2}([P, Q]) > 0 \implies P_{\delta_2\text{-top}} = c_P K^r, Q_{\delta_2\text{-top}} = c_Q K^e$. |
| **(iv) Valid Char-0 Tame Keller Towers ($r \mid e$)** | **PASS (ZERO false contradictions)** | Verified $\det J = 1$ for $g = y + x^m, P = g^2 + x, Q = P^2 + g$ at $m \in \{11, 12, 13\}$ ($\gcd(r, e) = 2 \ne 1$, $E_0 = 0$). |
| **(v) Alpöge 3D Unimodular Control** | **PASS** | Verified $\det J(x^{2m} + y, x^{3m} + z, x) = 1$ at $m \in \{11, 12, 13\}$; 2D centralizer breaks 2D $K^r, K^e$ rigidity. |

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis ($i_{\min} = 0$, Starting Uniquely at $m = 13$)

- **Exact First Surviving Lift Obstruction**: $(m, a_0, E_0, a_1, r, e, \delta_1) = (13, 10, 3, 2, 2, 3, -1/5)$, where $i_{\min} = 0, j_{\min} = 1$, and $H(u_0, y) = y(u_0^5 y - 1)^2$ already hits the $y$-axis ($u_0 = 0$) at $(0, 1)$.
- **Anti-Fake-Closure Sharpness Witness (`REFUTED` as standalone $(u_0 = 0) + (u_1 = 0)$ closure)**: With $Z_0 = u_0^5 y$,
  $$P_{10}^{\mathrm{sol}} = \tfrac{1}{625} y^2 (Z_0 - 1)^4 + \tfrac{1}{5} u_0^2 y (Z_0 - 1) + y(Z_0 - 1)^2 + \tfrac{1}{250} u_0,$$
  $$Q_{10}^{\mathrm{sol}} = \tfrac{40}{3}\!\left(\tfrac{1}{15625} y^3 (Z_0 - 1)^6 + \tfrac{3}{250} u_0^2 y^2 (Z_0 - 1)^3 + \tfrac{3}{8} u_0^4 y\right) + u_0 (Z_0 - 1) + \tfrac{2}{625} u_0 y (Z_0 - 1)^2$$
  satisfies **BOTH** $[P_{10}^{\mathrm{sol}}, Q_{10}^{\mathrm{sol}}]_{u_0, y}\big|_{u_0 = 0} \equiv 1$ **AND** $[\tilde{P}_{1, -2/3\text{-top}}, \tilde{Q}_{1, -2/3\text{-top}}]_{u_1, y} \equiv 1$, failing globally ONLY at positive $W_{-1/5}$-weights ($\max W_{-1/5}([P_{10}^{\mathrm{sol}}, Q_{10}^{\mathrm{sol}}]) = 9/5 > 0$).
- **Exact Missing Mechanism to Close $i_{\min} = 0$ ($m \ge 13$)**: At $i_{\min} = 0$, $P(0, y)$ and $Q(0, y)$ are already non-constant, and negative fractional powers $P^{-k/r}$ commute with $P$ so $Q = \sum c_k P^{k/r} + R$ can absorb negative $y$-powers at $u_0 = 0$ below $W_{\delta_1}(R) = 1 + \delta_1 - r j_{\min}$. Closing $i_{\min} = 0$ requires coupling the **positive-$W_{\delta_1}$-weight global Jacobian equations** $[P, Q]_w = 0$ ($w > 0$) in $\mathbb{C}[u_0, y]$ with the $u_0 = 0$ and $u_1 = 0$ boundary conditions simultaneously.
