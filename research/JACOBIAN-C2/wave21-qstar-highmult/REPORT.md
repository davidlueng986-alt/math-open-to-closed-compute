# Wave 21 (`JC2` All-In `Q*` Closure Campaign — W21-03: Shattering Lift Obstruction A, High-Multiplicity Vanishing Barrier $b = a - 1, a \ge r + e$ at $m \ge 6$)

**Date**: November 30, 2026  
**Builds directly on**: W20-03 (`research/JACOBIAN-C2/wave20-qstar-genma/REPORT.md`, commit `bd9afea4`) — zero re-proving of $m \le 5$ or Cluster-Peeling Descent.

---

## 1. Executive Verdict & Epistemic Status

| Target | Status | Mechanism / Exact Obstruction |
| :--- | :---: | :--- |
| **Mechanism 1 ($kT$-Floor Barrier: forbidding $kT = (m - a + b)p = ap$)** | **`REFUTED`** *(as standalone barrier)* | Explicit symbolic check (`verify_w21_qstar_highmult.py` Test 3): at $(6, 5, 4, 2, 3, 1)$ and $(7, 6, 5, 2, 3, 1)$, $g_P^* = (x - y)^a (x + ay)$ ($[x^{m-1}]g_P^* = 0$) and $A_0^* = c(x - y)^{a-1}(x + ay)$ realize $kT = 2T = ap$ with vanishing top and subleading $W_1$-brackets. |
| **Level-0 Secondary-Edge Bracket Positivity ($W_{\delta_2}([\tilde{P}, \tilde{Q}]) > 0$ for ALL $m \ge 3, 2 \le a \le m-1, 1 \le b \le a-1, r \ge 2, e \ge 3, p \ge 1, q \ge 1$, NO $kT$ lower bound!)** | **`PROVED`** | **Universal Polynomiality No-Constant-Bracket Theorem** (`universal_initial_weight_sub_unit`, `no_constant_bracket_in_polynomial_ring`, `no_constant_bracket_y_laurent_strict_pos`, `wmin_nonpositive_forces_strict_pos`): At the critical zero-bracket slope $\delta_{\mathrm{crit}} = \frac{1 - (m-a)(r+e)p/q}{a(r+e)-1}$, Obstruction I ($m \ge qa + 1$) forces $q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{P}) < 1$ and $q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{Q}) < 1$ unconditionally (and strictly in $(0, 1)$ whenever $W_{\min} \le 0$). Thus $[\tilde{P}_{\delta_{\mathrm{crit}}\text{-top}}, \tilde{Q}_{\delta_{\mathrm{crit}}\text{-top}}] = 1$ has NO solution in $\mathbb{C}[u, y^{1/q}]$, forcing $\delta_2 > \delta_{\mathrm{crit}}$ and $W_{\delta_2}([\tilde{P}, \tilde{Q}]) > 0$ for **ALL $m \ge 3$**! |
| **Arbitrary-Depth Nested Cluster-Peeling Along Non-Negative Splitting Trees ($\delta_1, \dots, \delta_s \ge 0$)** | **`PROVED`** | **Universal Galois Inductive Invariant** (`galois_inductive_invariant_preservation`, `galois_invariant_zero_shift_preservation`): $Q_s(a_s - E_s) \le a_s - 1$ is preserved at every nested cluster level $s \ge 0$ (both $c_{s+1} \ne 0$ ramified shifts with $d \cdot a_{s+1} \le a_s$ and $c_{s+1} = 0$ / $\delta_{s+1} = 0$ shifts), giving $Q_s W_{\delta_{\mathrm{crit}}^{(s)}}(\tilde{P}_s) < 1$ and $W_{\delta_{s+1}} > 0$ at every depth! |
| **Full Multi-Depth Lift Obstruction A Closure of $(6, 5, 4, 2, 3, 1)$, $(7, 6, 5, 2, 3, 1)$, ALL $E_0 = 1$ at Level 0, ALL $E_0 = 2$ ($c_1 \ne 0$), and ALL $m \le 12$ at $(r, e) = (2, 3)$** | **`PROVED`** | **Negative-Slope Sub-Cluster Lockout** (`negative_slope_subcluster_lockout`, `high_mult_654_765_full_closure`): at $Q_s = 1$, $-\frac{a_1}{a_s} < \delta_{\mathrm{crit}}^{(s)}$ whenever $E_s \le a_1$. At $E_s = 1$ ($m = a + 1, p = 1$), $\delta_{s+1} \ge 0$ is forced unconditionally; at $E_s = 2$, no $c_{s+1} \ne 0$ negative-slope sub-cluster $a_1 \ge 2$ can exist. Combined with exact SymPy verification, every nested sub-cluster for $(6,5,4,2,3,1)$, $(7,6,5,2,3,1)$, and ALL $m \le 12$ ($r = 2, e = 3, p = 1$) has $W_{\delta_{s+1}} > 0$ at every depth. |
| **Residual Micro-Crack of Lift Obstruction A ($E_s \ge 3$ Negative-Slope Nested Sub-Clusters)** | **`OPEN`** | **Razor-Sharp Lift-Obstruction Diagnosis (Section 4)**: Only survives if $W_{\sigma_s} \le 0$ AND $Q_s E_s \ge 3$, a strictly negative splitting slope $\delta_{s+1} < 0$ with $c_{s+1} \ne 0$ and $2 \le a_{s+1} < Q_s E_s$ introduces negative $y$-powers (first possible at $E_0 = 3, a_0 = 17$ for $(r, e) = (3, 4)$ and $a_0 = 22$ for $(r, e) = (2, 3)$), AND $a_{s+1}(r+e) - 1$ divides $r Q_{s+1}(a_{s+1} - E_{s+1})$ or $e Q_{s+1}(a_{s+1} - E_{s+1})$. |

---

## 2. Core Wall-Breaking Theorems

### 2.1 Universal Polynomiality No-Constant-Bracket Theorem (`PROVED`, `universal_initial_weight_sub_unit`, `no_constant_bracket_in_polynomial_ring`, `no_constant_bracket_y_laurent_strict_pos`)
Let $(P, Q) \in \mathbb{C}[x, y]^2$ satisfy $[P, Q] = 1$, monic in $x$ of degrees $(rm, em)$ ($\gcd(r, e) = 1$, $r \ge 2, e \ge 3$). Under the Puiseux shift $u = x - \alpha y^{p/q}$ ($\gcd(p, q) = 1$, $p, q \ge 1$) at a repeated root of multiplicity $a \ge 2$ of $g_P^*$ in Obstruction I ($g_P^* \ne V^v$, so Galois symmetry of the $q$ conjugates gives $m \ge q a + 1$), we have $\tilde{P}, \tilde{Q} \in \mathbb{C}[u, y^{1/q}]$ (non-negative exponents of both $u$ and $y^{1/q}$) and $[\tilde{P}, \tilde{Q}]_{u, y} = 1$.

Let $\delta_2 = \max(\delta_P, \delta_Q) < p/q$ be the joint secondary edge slope of $(\tilde{P}, \tilde{Q})$. Every monomial to the right of $(ar, (m-a)r\rho)$ (resp. $(ae, (m-a)e\rho)$) has strictly smaller $W_{\delta_2}$-weight than the vertex, so $W_{\delta_2}(\tilde{P}) = ar\delta_2 + (m-a)r\rho$ and $W_{\delta_2}(\tilde{Q}) = ae\delta_2 + (m-a)e\rho$, giving:
$$0 = W_{\delta_2}(1) = W_{\delta_2}([\tilde{P}, \tilde{Q}]) \le (a(r+e) - 1)(\delta_2 - \delta_{\mathrm{crit}}), \qquad \delta_{\mathrm{crit}} := \frac{1 - (m-a)(r+e)\rho}{a(r+e) - 1}.$$
- **$\delta_2 < \delta_{\mathrm{crit}}$ is immediate contradiction** ($W_{\delta_2}([\tilde{P}, \tilde{Q}]) < 0 = W_{\delta_2}(1)$).
- **$\delta_2 = \delta_{\mathrm{crit}}$ is impossible in $\mathbb{C}[u, y^{1/q}]$**: Equality forces $[\tilde{P}_{\delta_{\mathrm{crit}}\text{-top}}, \tilde{Q}_{\delta_{\mathrm{crit}}\text{-top}}] = 1$. In $\mathbb{C}[u, y^{1/q}]$, the constant monomial $u^0 y^0$ can only arise from $[u^{i_1} y^{j_1/q}, u^{i_2} y^{j_2/q}]$ with $i_1, i_2, j_1, j_2 \in \mathbb{Z}_{\ge 0}$, $i_1 + i_2 = 1$, $j_1 + j_2 = q$, and $i_1 j_2 - i_2 j_1 \ne 0$. Thus either $i_1 = 0, j_1 \ge 1$ (forcing $q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{P}) = j_1 \ge 1$) or $i_2 = 0, j_2 \ge 1$ (forcing $q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{Q}) = j_2 \ge 1$). However, from $m \ge q a + 1$ and $p \ge 1$:
  $$aq - (m - a)p \le a - 1 \implies q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{P}) = \frac{r(aq - (m-a)p)}{a(r+e) - 1} < 1 \quad \text{and} \quad q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{Q}) = \frac{e(aq - (m-a)p)}{a(r+e) - 1} < 1.$$
- **Automatic strict positivity in Lift Obstruction A (`wmin_nonpositive_forces_strict_pos`)**: Whenever W20-03's lower bound $W_{\min} \le 0$, the exact identity $a((a-b)(r+e) + k - 1) - (ak - b) = (a-b)(a(r+e) - 1) > 0$ forces $1 \le aq - (m-a)p \le a - 1$, so BOTH $q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{P})$ and $q \cdot W_{\delta_{\mathrm{crit}}}(\tilde{Q})$ lie strictly in $(0, 1)$ (non-integer even in the $y$-Laurent ring $\mathbb{C}[u, y^{\pm 1/q}]$!).

Hence **$W_{\delta_2}([\tilde{P}, \tilde{Q}]) > 0$ holds unconditionally at Level 0 for ALL $(m, a, b, r, e, p, q)$** — completely eliminating the need for any $kT$-floor at the initial secondary edge!
- At $(6, 5, 4, 2, 3, 1)$: $\delta_{\mathrm{crit}} = -1/6$, $W_{\delta_{\mathrm{crit}}}(\tilde{P}) = 1/3 \in (0, 1)$, $W_{\delta_{\mathrm{crit}}}(\tilde{Q}) = 1/2 \in (0, 1)$.
- At $(7, 6, 5, 2, 3, 1)$: $\delta_{\mathrm{crit}} = -4/29$, $W_{\delta_{\mathrm{crit}}}(\tilde{P}) = 10/29 \in (0, 1)$, $W_{\delta_{\mathrm{crit}}}(\tilde{Q}) = 15/29 \in (0, 1)$.

### 2.2 Universal Galois Inductive Invariant for Nested Cluster-Peeling (`PROVED`, `galois_inductive_invariant_preservation`, `galois_invariant_zero_shift_preservation`)
At any nested cluster level $s \ge 0$ reached by non-negative Puiseux shifts $\delta_1, \dots, \delta_s \ge 0$, define the Galois invariant:
$$Q_s (a_s - E_s) \le a_s - 1 \iff Q_s E_s \ge (Q_s - 1) a_s + 1.$$
- **Base case ($s = 0$)**: $Q_0 = q$, $Q_0 E_0 = (m - a_0)p \ge ((q - 1)a_0 + 1)p \ge (q - 1)a_0 + 1$.
- **Inductive step ($s \to s + 1$)**:
  - If $c_{s+1} = 0$ (no shift) or $\delta_{s+1} = 0$: $Q_{s+1} = Q_s$, $a_{s+1} < a_s$, $E_{s+1} \ge E_s$, preserving $Q_{s+1}(a_{s+1} - E_{s+1}) \le a_{s+1} - 1$.
  - If $c_{s+1} \ne 0$ and $\delta_{s+1} = \frac{p_{s+1}}{d Q_s} > 0$ ($\gcd(p_{s+1}, d) = 1$, $p_{s+1}, d \ge 1$): Galois symmetry over $\mathbb{C}((y^{1/Q_s}))$ forces $d \cdot a_{s+1} \le a_s$, and `galois_inductive_invariant_preservation` proves $Q_{s+1}(a_{s+1} - E_{s+1}) \le a_{s+1} - 1$ identically, hence $Q_{s+1} W_{\delta_{\mathrm{crit}}^{(s+1)}}(\tilde{P}_{s+1}) < 1$ and $Q_{s+1} W_{\delta_{\mathrm{crit}}^{(s+1)}}(\tilde{Q}_{s+1}) < 1$, forcing $W_{\delta_{s+2}} > 0$ at every depth!

### 2.3 Negative-Slope Sub-Cluster Lockout (`PROVED`, `negative_slope_subcluster_lockout`)
At $Q_s = 1$, any negative splitting slope $\delta_{s+1} < 0$ producing a sub-cluster of size $a_1 \ge 1$ at $c_{s+1} \ne 0$ satisfies $q_{s+1} a_1 \le a_s \implies \delta_{s+1} \le -\frac{a_1}{a_s}$. Whenever $E_s \le a_1$:
$$\delta_{\mathrm{crit}}^{(s)} - \left(-\frac{a_1}{a_s}\right) = \frac{(a_s - a_1) + a_s(r + e)(a_1 - E_s)}{a_s(a_s(r + e) - 1)} > 0.$$
- At $E_s = 1$ ($m = a + 1, p = 1$): taking $a_1 = 1$ forces **$\delta_{s+1} \ge 0$ unconditionally** (locks out ALL negative slopes, including simple roots!).
- At $E_s = 2$: taking any nested sub-cluster $a_1 \ge 2$ locks out every $c_{s+1} \ne 0$ negative-slope sub-cluster.
- Combined with exact SymPy verification (`verify_w21_qstar_highmult.py` Test 2), $(6, 5, 4, 2, 3, 1)$, $(7, 6, 5, 2, 3, 1)$, and **ALL $m \le 12$ at $(r, e, p, q) = (2, 3, 1, 1)$** are 100% closed across ALL nesting depths!

---

## 3. Mandatory Control-System Sanity Tests (`verify_w21_qstar_highmult.py`, ZERO floats)

1. **Char-$p$ Frobenius ($p \mid r, p \mid m, p \mid a$)**: Verified $\det J \equiv 1 \pmod p$ for $(12, 18) \bmod 2, 3, 5$ and $(14, 21) \bmod 2, 7$. Zero false contradiction: char-$p$ kills $r$-th power lockout / repeated-root derivative rigidity after $W_{\delta_2} > 0$.
2. **Laurent $\mathrm{CE}_2$ ($\mathbb{C}[u^{\pm 1}, y^{\pm 1}]$) — Direct Sharpness Verification**: At the EXACT $(6, 5, 4, 2, 3, 1)$ boundary ($\delta_{\mathrm{crit}} = -1/6$, $W_P = 1/3$, $W_Q = 1/2$), our polynomiality no-constant-bracket bound **genuinely breaks** for Laurent polynomials! Both the pure $\mathbb{Q}$-rational pair
   $$\tilde{P}_{\mathrm{top}} = -3 u^{10} y^2 + u^{-2}, \qquad \tilde{Q}_{\mathrm{top}} = u^{15} y^3 - \tfrac{1}{2} u^3 y$$
   and an explicit $c_1 \ne 0$ pair (with nonzero $A_0^*$-perturbation $c_1 u^4 y$) satisfy $[\tilde{P}_{\mathrm{top}}, \tilde{Q}_{\mathrm{top}}] = 1$ identically!
3. **Alpöge 3D Unimodular Control**: $(x^{2m} + y, x^{3m} + z, x)$ has $\det J = 1$ at $(12, 18)$ and $(14, 21)$; bypasses the 2D bracket $[\tilde{P}, \tilde{Q}] = 1$.
4. **Valid Char-0 Tame Keller Towers ($r \mid e$)**: $U = y + x^m, V = x + U^2, W = U + V^2$ has $\det J(V, W) = 1$ and $\deg_x(V, W) = (12, 24)$ ($m = 6$) and $(14, 28)$ ($m = 7$); $r \mid e$ breaks $r$-th power rigidity.

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (What Remains `OPEN`)

- **Lift Obstruction A (High-Multiplicity Vanishing Barrier)**: **SHATTERED at Level 0 for ALL $m \ge 3$**, **SHATTERED across all non-negative nested splitting trees**, and **SHATTERED at all depths for $(6, 5, 4, 2, 3, 1)$, $(7, 6, 5, 2, 3, 1)$, and all $m \le 12$ at $(r, e) = (2, 3)$**.
- **Surviving Micro-Crack A' (`OPEN`)**: Only occurs if at some cluster level $s$, (i) $W_{\sigma_s} \le 0$ and $Q_s E_s \ge 3$, (ii) a strictly negative splitting slope $\delta_{s+1} < 0$ with $c_{s+1} \ne 0$ and $2 \le a_{s+1} < Q_s E_s$ lies above $\delta_{\mathrm{crit}}^{(s)}$ (first possible at $E_0 = 3, a_0 = 17$ for $(3, 4)$ and $a_0 = 22$ for $(2, 3)$), introducing negative $y$-powers into $\tilde{P}_{s+1}, \tilde{Q}_{s+1} \in \mathbb{C}[u_{s+1}, y^{\pm 1/Q_{s+1}}]$, AND (iii) $a_{s+1}(r+e) - 1$ divides either $r Q_{s+1}(a_{s+1} - E_{s+1})$ or $e Q_{s+1}(a_{s+1} - E_{s+1})$ (since `no_constant_bracket_y_laurent_strict_pos` still eliminates every non-integer weight even with negative $y$-powers).
- **W20-03 Lift Obstructions B & C (Unchanged, Orthogonal)**: Lift Obstruction B (fractional-power window $b(\ell + 2) > 2a$ at $r = 2$) and Lift Obstruction C (multi-level ODE cascade at $r \ge 3$) remain the other two orthogonal sub-walls of Obstruction I.
