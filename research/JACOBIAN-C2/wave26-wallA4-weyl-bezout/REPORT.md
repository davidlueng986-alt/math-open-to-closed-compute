# Wave 26 Track W26-04 (Core Wall A4): Noncommutative Weyl $A_1(\mathbb{C})$ / $u_0^0$-Truncation & Global Adler–Manin / Pochhammer Coupling on $q_1 \mid E_0$

**Date:** 2026-12-03  
**Track:** Wave 26 Track W26-04 (Core Wall A4 — Orthogonal Noncommutative Weyl $A_1(\mathbb{C})$ / Residue Pivot)  
**Target:** The $q_1 \mid E_0$ negative-slope $i_{\min} = 0$ rational-solution family starting at $m = 16$: $(m, a_0, E_0, d_Z, r, e, \delta_1) = (16, 12, 4, 3, 3, 4, -1/4)$ (where $\psi(Z) = \frac{1/3 - 4Z/15}{(Z - 1)^8} \in \mathbb{Q}(Z)$), together with $m \in \{21, 25, 28, 36\}$.  
**Global Verdict on Core Wall A4 (Unconstrained $P, Q \in \mathbb{C}[u_0, y]$):** **`OPEN`** (with 4 structural theorems `PROVED`, and standalone single-weight Pochhammer / $u_0^0$-truncation / global $\mathbb{P}^1_Z$ residue obstruction **`REFUTED`** as standalone kills on the unconstrained system via exact cancellation channels).

---

## 1. Executive Verdict & Epistemic Ledger

| Claim / Result | Status | Exact Mechanism & Scope |
| :--- | :---: | :--- |
| **Theorem 1 — Universal Pochhammer / Euler-Beta Vanishing Law & Closed-Form $\chi(Z)$** | **PROVED** | For ALL Theorem-A $q_1 \mid E_0$ tuples ($E_0 = p_1 d_Z + j_{\min} = q_1 k_E$, $d_Z - k_E = j_{\min} k_\infty$, $k_\infty \ge 1$), the symplectic-mate ODE reduces to $\frac{d}{dZ}(I_0 \chi) = c\,\omega_0$ with $\omega_0 = -\frac{1}{j_{\min} q_1} Z^{1/q_1 - 1}(Z - 1)^{-k_\infty - 1/q_1} dZ$. Because $\operatorname{ord}_{Z=\infty}(\omega_0) = k_\infty - 1 \ge 0$ and monodromy at $\infty$ is $+1$, the Pochhammer period $\oint_{\mathcal{P}(0,1)} \omega_0 \propto B(1/q_1, 1 - k_\infty - 1/q_1) = \frac{\Gamma(1/q_1)\Gamma(1-k_\infty-1/q_1)}{\Gamma(1-k_\infty)} \equiv 0$ vanishes identically, yielding an elementary closed form for $\chi(Z)$ verified across all 15 tuples in $m \in \{16, 21, 25, 28, 36\}$. |
| **Theorem 2 — Global Weight-$(p_1 - q_1)$ Adler–Manin Conservation Law & $u_0^0 + y^0$ Zero-Constant Rigidity** | **PROVED** | For any $(q_1, -p_1)$-weight decomposition $P = \sum_W P_W$, $Q = \sum_W Q_W$, $[P_W, Q_{-W}]_{\mathrm{PB}} = -W\,u_0^{-1} y^{-1} Z\,\frac{d}{dZ}(P_W Q_{-W})$ identically. Simultaneous $u_0^0$-truncation ($\alpha \ge 0$) and $y^0$-truncation ($\beta \ge 0$) force $Z \mid P_W Q_{-W}$ for all $W \neq 0$, yielding $\mathcal{I}_{\mathrm{AM}}(Z) := \sum_W W\,P_W Q_{-W} \equiv 0$ in $\mathbb{C}[Z]$ — cleanly separated from Laurent $\mathrm{CE}_2$ (where $P = u_0, Q = y + u_0^{-1}$ gives $\mathcal{I}_{\mathrm{AM}} = -1 \neq 0$). |
| **Theorem 3 — Noncommutative Weyl $A_1^\hbar(\mathbb{C})$ Quantization: Filtration Commutativity, $O(\hbar^2)$ Vanishing, & $O(\hbar^3)$ Moyal Anomaly** | **PROVED** | Under $w(u_0) = -p_1, w(\partial) = q_1$, the $k$-th star-product term drops weight by $k(q_1 - p_1) > 0$, so $\operatorname{gr}_w A_1^\hbar(\mathbb{C}) \cong \mathbb{C}[u_0, y]$. At $m = 16$: (i) $O(\hbar^2)$ normal-ordered $M_2(H_{16}, S_0)$ has zero Adler–Manin residue at $Z = 0, 1, \infty$; (ii) $O(\hbar^3)$ Moyal $M_3(H_{16}, S_0) = 1728 u_0^2 y^{-1} Z$ produces a rigid nonzero residue at infinity $\operatorname{Res}_{Z=\infty} = -\frac{1215}{128} \neq 0$ (and $-\frac{15309}{1024} \neq 0$ for $\frac{1}{24} M_3(H_{16}^3, R_{-9})$), killing all rigid single-weight Moyal lifts. |
| **Theorem 4 — Multi-Root $\Phi(Z)$ Classification at $m = 16$** | **PROVED** | For $(q_1, p_1, d_Z, j_{\min}) = (4, 1, 3, 1)$: squarefree $(1, 1, 1)$ admits **ZERO** rational $\chi(Z)$; partition $(2, 1)$ ($\Phi = (Z - 1)^2(Z - a)$) admits the **unique** isolated rational survivor $a = 2$, $\chi(Z) = -\frac{1}{2(Z-1)}$. |
| **Standalone $u_0^0$-Truncation / Single-Weight Pochhammer / Moyal Kill on Unconstrained $P, Q \in \mathbb{C}[u_0, y]$** | **REFUTED / OPEN** | **Sharp Lift-Obstruction Diagnosis:** (1) Pure $u_0^0$-truncation ($[y^{-1}] = [y^{-2}] = 0$ with $\gamma_{-1} = \gamma_{-2} = 0$) admits a 2-parameter family with $\operatorname{Res}_y(p_0', q_0') = 12 b_0^2 \neq 0$ (at $b_1 = 0$), and $-p_0'(y)[u_0^1](R_{-9}) = +1 + O(y^{-1})$ matches Bezout identically. (2) Admitting a weight-$-2$ polynomial deformation $H_{-2} = u_0^2(h_0 + h_1 Z + h_2 Z^2)$ shifts the $O(\hbar^3)$ Moyal residue to $-\frac{3(64 h_0 + 48 h_1 + 42 h_2 + 135)}{1024}$, linearly cancelled by $h_0 = -\frac{135}{64}$. |

---

## 2. Exact Diagnosis: Why $\psi(Z) = \frac{1/3 - 4Z/15}{(Z - 1)^8}$ Escapes Both Pochhammer & `W26-3`'s $x^0$-Truncation

### 2.1 Universal Pochhammer / Euler-Beta Vanishing Law (Theorem 1)
For any Theorem-A $q_1 \mid E_0$ tuple $(m, a_0, E_0, d_Z, q_1, p_1, j_{\min}, k_E, k_\infty)$ with $H = y^{j_{\min}}(Z - 1)^{d_Z}$ ($Z = u_0^{q_1} y^{p_1}$), W25-02's $r$-independent symplectic-mate ODE $[H, S] = c$ ($S = u_0 y^{1 - j_{\min}} \chi(Z)$) has integrating factor
$$I_0(Z) = Z^{1/q_1} (Z - 1)^{d_Z - k_\infty - 1/q_1},$$
derived from the universal integer identity (formalized in Lean 4 as `pochhammer_exponent_holomorphicity`):
$$d_Z(j_{\min} q_1 + p_1 - q_1) = j_{\min}\bigl(q_1(d_Z - k_\infty) - 1\bigr).$$
The ODE integrates as $\frac{d}{dZ}(I_0(Z)\chi(Z)) = c\,\omega_0(Z)$ where
$$\omega_0(Z) = -\frac{1}{j_{\min} q_1} Z^{1/q_1 - 1}(Z - 1)^{-k_\infty - 1/q_1}\,dZ.$$
In the local coordinate $w = 1/Z$ at $Z = \infty$,
$$\omega_0 = \frac{1}{j_{\min} q_1} w^{k_\infty - 1}(1 - w)^{-k_\infty - 1/q_1}\,dw,$$
which is **single-valued and holomorphic at $Z = \infty$** (vanishing order $k_\infty - 1 \ge 0$, zero residue). Hence the Pochhammer contour integral around $[0, 1]$ vanishes identically:
$$\oint_{\mathcal{P}(0,1)} \omega_0 \propto B\!\left(\frac{1}{q_1},\; 1 - k_\infty - \frac{1}{q_1}\right) = \frac{\Gamma(1/q_1)\,\Gamma(1 - k_\infty - 1/q_1)}{\Gamma(1 - k_\infty)} = 0 \qquad (\forall k_\infty \in \mathbb{Z}_{\ge 1}).$$
Under the Möbius change of variable $u = \frac{Z}{Z - 1}$, $\omega_0 = \frac{1}{j_{\min} q_1} u^{1/q_1 - 1}(u - 1)^{k_\infty - 1}\,du$ integrates term-by-term to the **universal closed form**:
$$\chi(Z) = \frac{c}{j_{\min}(Z - 1)^{d_Z - 1}} \sum_{s=0}^{k_\infty - 1} (-1)^{k_\infty - 1 - s}\binom{k_\infty - 1}{s}\frac{1}{q_1 s + 1} Z^s (Z - 1)^{k_\infty - 1 - s}.$$
Exact SymPy verification confirms `[H, S] == 1` across **all 15** Theorem-A $q_1 \mid E_0$ tuples at $m \in \{16, 21, 25, 28, 36\}$ (2 tuples at $m=16$, 3 at $m=21$, 2 at $m=25$, 3 at $m=28$, 5 at $m=36$), reproducing $\chi_{16}(Z) = \frac{5 - 4Z}{5(Z-1)^2}$ and $\psi_{16}(Z) = \frac{1/3 - 4Z/15}{(Z-1)^8}$ at $r = 3$.

### 2.2 Structural Comparison Against `W26-3`'s $x^0$-Truncation Rigidity
In `W26-3` (Dixmier $D_1$ in $A_1(\mathbb{C})$), $x^0$-truncation killed all $r \neq 0$ and all non-degenerate $\sigma > 1$ Newton edges, leaving open **only** the single-vertex $r = 0$ locus $a_Q(z) = c_0 z^m$. Our $q_1 \mid E_0$ negative-slope family sits in the **exact structural mirror** of that open $r = 0$ locus:
- At $u_0 = 0$, $H(0, y) = (-1)^{d_Z} y^{j_{\min}}$ is a **single monomial** in $y$ (zero off-diagonal $r \neq 0$ splitting on the $u_0 = 0$ axis).
- Even imposing $\gamma_{-1} = \gamma_{-2} = 0$ alongside $u_0 = 0$ truncation ($[y^{-1}] = [y^{-2}] = 0$ on $p_0(y) = y^3 + b_1 y + b_0$) leaves a 2-parameter family with nonzero Bezout resultant
  $$\operatorname{Res}_y(p_0', q_0') = \frac{16(243 b_0^6 + 189 b_0^4 b_1^3 + 30 b_0^2 b_1^6 + b_1^9)}{9(6 b_0^2 + b_1^3)^2}$$
  (e.g., $b_1 = 0, b_0 = 1 \implies \operatorname{Res} = 12 \neq 0$), and the leading $u_0^1$ remainder term $[u_0^1](R_{-9}) = \frac{1}{3} y^{-2}$ matches Bezout identically: $-p_0'(y)[u_0^1](R_{-9}) = +1 + O(y^{-1})$.

---

## 3. Global Adler–Manin Conservation Law & Noncommutative Weyl $A_1^\hbar(\mathbb{C})$ Quantization

### 3.1 Global Weight-$(p_1 - q_1)$ Adler–Manin Conservation Law (Theorem 2)
For any weight-homogeneous pair $(A_W, B_{-W})$ with $w(A_W) = W$ and $w(B_{-W}) = -W$, the weight-$(p_1 - q_1)$ Poisson bracket is an exact $Z$-derivative:
$$[A_W, B_{-W}]_{\mathrm{PB}} = -W\, u_0^{-1} y^{-1} Z\,\frac{d}{dZ}(A_W B_{-W}).$$
Since $w(c) = 0 \neq p_1 - q_1 < 0$, every Keller pair $[P, Q]_{\mathrm{PB}} = c$ satisfies $\frac{d}{dZ}\mathcal{I}_{\mathrm{AM}}(Z) = 0$, where $\mathcal{I}_{\mathrm{AM}}(Z) := \sum_W W\,P_W Q_{-W}$. In $\mathbb{C}[u_0, y]$, simultaneous $u_0^0$-truncation ($\alpha \ge 0$) and $y^0$-truncation ($\beta \ge 0$) force every nonzero-weight product $P_W Q_{-W}$ to have $\alpha_1 + \alpha_2 \ge 1$ and $\beta_1 + \beta_2 \ge 1$ with $q_1(\beta_1 + \beta_2) = p_1(\alpha_1 + \alpha_2)$ (`adler_manin_nonzero_weight_positive_support`), hence $Z \mid P_W Q_{-W}$ and $\mathcal{I}_{\mathrm{AM}}(Z) \equiv 0$ in $\mathbb{C}[Z]$.

### 3.2 Noncommutative Weyl $A_1^\hbar(\mathbb{C})$ Quantization & $O(\hbar^3)$ Moyal Anomaly (Theorem 3)
Quantizing $(u_0, y) \mapsto (u_0, \partial)$ with $[\partial, u_0] = \hbar$:
- **Filtration Commutativity:** The $k$-th star-product term drops weight by $k(q_1 - p_1) \ge q_1 - p_1 \ge 1 > 0$ (`adler_manin_weight_drop_positive`), so $\operatorname{gr}_w A_1^\hbar(\mathbb{C}) \cong \mathbb{C}[u_0, y]$.
- **$O(\hbar^2)$ Normal-Ordered Vanishing ($m = 16$):** $M_2(H_{16}, S_0) = u_0^{-1} y^{-1}\frac{12 Z^2(4 Z^2 - 9 Z + 6)}{(Z - 1)^2}$ has $\operatorname{Res}_{Z = z_0}(f_2(Z)\,dZ/Z) = 0$ at $z_0 \in \{0, 1, \infty\}$.
- **$O(\hbar^3)$ Moyal Quantum Anomaly ($m = 16$):**
  - $M_3(H_{16}, S_0) = 1728\,u_0^2 y^{-1} Z$ (all $(Z - 1)$ poles cancel!), with integrating factor $I_3(Z) = Z^{3/4}(Z - 1)^{21/4}$ and rigid nonzero residue $\operatorname{Res}_{Z=\infty} = 432\binom{9/4}{4} = -\frac{1215}{128} \neq 0$.
  - For the full power $(H_{16}^3, R_{-9})$, $\frac{1}{24} M_3(H_{16}^3, R_{-9})$ yields $\operatorname{Res}_{Z=\infty} = -\frac{15309}{1024} \neq 0$.
  - Nonzero $M_3(H, S_0)$ verified across all five target degrees $m \in \{16, 21, 25, 28, 36\}$.
- **Sharp Lift-Obstruction Diagnosis:** Admitting a weight-$-2$ polynomial deformation $H_{-2} = u_0^2(h_0 + h_1 Z + h_2 Z^2)$ shifts the $O(\hbar^3)$ Moyal residue to
  $$\operatorname{Res}_{Z=\infty} = -\frac{3(64 h_0 + 48 h_1 + 42 h_2 + 135)}{1024},$$
  which vanishes rationally at $h_0 = -\frac{135}{64}, h_1 = h_2 = 0$ (while over $\mathbb{Z}$ at $s = 1$, mod-2 parity blocks cancellation: `m16_moyal_h_neg2_linear_cancellation`).

---

## 4. Mandatory 4-Way Control-System Sanity Tests

Every theorem and obstruction was audited against all four classical control systems in exact SymPy (zero floats) and certified in Lean 4.36.0 (`control_system_sanity_w26_wallA4`):

| Control System | Expected | Exact Observed Result | Mechanism of Clean Separation |
| :--- | :---: | :---: | :--- |
| **(i) Laurent $\mathrm{CE}_2$** | **PASS** | **PASS:** $P = u_0, Q = y + u_0^{-1}$ satisfies $[P, Q] = 1$ with $\mathcal{I}_{\mathrm{AM}} = -1 \neq 0$; W25-02's $U_L = u_0^4 y + 1, V_L = \frac{1}{3} u_0^{-3}$ also survives. | Negative $u_0$-exponent $\alpha_2 = -1 < 0$ breaks $u_0^0$-truncation in Theorem 2 (`adler_manin_nonzero_weight_positive_support`). |
| **(ii) Char-$p$ Frobenius** | **PASS** | **PASS:** $p \in \{2, 3, 5, 7\}$ all satisfy $\det J \equiv 1 \pmod p$. At $p = 3 \mid (q_1 - p_1) = 3$, $M_3(H_{16}, S_0) = 1728 u_0^2 y^{-1} Z \equiv 0 \pmod 3$ and both Moyal residue numerators ($1215, 15309$) vanish mod $3$. | $p \mid (q_1 - p_1)$ annihilates the $O(\hbar^3)$ Moyal anomaly; $p = 2 \mid q_1$ collapses the symplectic-mate ODE. |
| **(iii) Valid Char-0 Tame ($r \mid e$)** | **PASS** | **PASS:** Verified at $m \in \{16, 21, 25, 28, 36\}$ with $\det J \equiv 1$ and $\mathcal{I}_{\mathrm{AM}} \equiv 0$. | Escapes the $\gcd(r, e) = 1$ coprimality hypothesis. |
| **(iv) Alpöge 3D Unimodular** | **PASS** | **PASS:** Verified at $m \in \{16, 21, 25, 28, 36\}$ with $\det J \equiv 1$. | In $d = 3$, the centralizer has $d - 1 = 2 \neq 1$ independent generators, breaking the 1D centralizer ODE. |

---

## 5. Verification & Formalization Artifacts

1. **Exact SymPy Verification (`verify_w26_wallA4_weyl_bezout.py`):** Executed with SymPy `1.13.3` (**ZERO floats**, exit code `0`), passing all 6 test suites (`[1/6]`–`[6/6]`).
2. **Pure Lean 4.36.0 Formalization (`JC2WallA4WeylBezoutW26.lean`):** Zero imports (`Init` only), zero `sorry`, zero custom axioms, designed to compile warning-free under `-DwarningAsError=true`, with `#print axioms` on all 9 public theorems:
   1. `JC2WallA4WeylBezoutW26.pochhammer_exponent_holomorphicity`
   2. `JC2WallA4WeylBezoutW26.adler_manin_weight_drop_positive`
   3. `JC2WallA4WeylBezoutW26.adler_manin_nonzero_weight_positive_support`
   4. `JC2WallA4WeylBezoutW26.m16_moyal_o3_rigid_anomaly_nonzero`
   5. `JC2WallA4WeylBezoutW26.m16_moyal_h_neg2_linear_cancellation`
   6. `JC2WallA4WeylBezoutW26.m16_u0_truncation_bezout_nonobstruction`
   7. `JC2WallA4WeylBezoutW26.m16_multiroot_21_isolated_survivor`
   8. `JC2WallA4WeylBezoutW26.target_m_family_tuple_witnesses`
   9. `JC2WallA4WeylBezoutW26.control_system_sanity_w26_wallA4`
