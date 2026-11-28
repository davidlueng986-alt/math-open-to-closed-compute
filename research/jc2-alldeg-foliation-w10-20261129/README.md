# All-Degree 2D Jacobian Conjecture (`JC2`) — Global Topological, Foliation, Riemann–Hurwitz & Abhyankar–Moh Pencil Obstructions

Date: November 29, 2026
Branch: `ci/jc2-alldeg-foliation-w10-20261129`

## Summary of Proved All-Degree Global Theorems

Let $F = (P, Q) : \mathbb{C}^2 \to \mathbb{C}^2$ be a 2D Keller map ($\det JF = P_x Q_y - P_y Q_x \equiv \lambda \in \mathbb{C}^\times$) of geometric degree $N \ge 1$. Every fiber $P^{-1}(c)$ is smooth ($\nabla P \neq 0$ everywhere), and on every smooth connected component $C$ of genus $g$ with $r = r_- + r_0$ punctures at infinity ($r_- \ge 1$ poles of $Q|_C$ with orders $\sum m_i = N$, and $r_0 \ge 0$ finite-value punctures with ramification indices $e_j \ge 1$), the restriction $q = Q|_C : C \to \mathbb{A}^1$ is étale ($dq \neq 0$ everywhere on $C$).

1. **Algebraic Curve-Non-Omission (`keller_no_algebraic_relation_derivs`)**:
   If $H(P, Q) = \text{const}$ on $\mathbb{C}^2$, Cramer elimination with $J \neq 0$ forces $H_u = H_v = 0$. Hence $\mathbb{C}^2 \setminus F(\mathbb{C}^2)$ contains no algebraic curve (is finite), so $Q|_{C_{\mathrm{gen}}} : C_{\mathrm{gen}} \to \mathbb{A}^1$ is **surjective** ($\sum_{\overline{q}(p_j)=a} e_j \le N - 1$ for all $a \in \mathbb{C}$).

2. **Exact Fiberwise Riemann–Hurwitz & Missing-Sheet Identities (`E0_eq_N_sub_chi`, `proper_rigidity`)**:
   $$R_0 = \sum_{j=1}^{r_0} (e_j - 1) = N + r_- + 2g - 2, \qquad E_0 = \sum_{j=1}^{r_0} e_j = N - \chi(C),$$
   and $r_0 = 0 \iff (N = 1 \wedge g = 0 \wedge r_- = 1 \wedge \chi(C) = 1)$ across all degrees.

3. **All-Degree Sheet-Count, Puncture, Euler Gap & Asymptotic-Value Obstructions**:
   - **No $N = 2$ counterexample (`no_degree_two_keller`, `non_invertible_N_ge_three`)**: Every non-invertible 2D Keller map of any polynomial degrees satisfies **$N \ge 3$**.
   - **Puncture lower bounds (`surj_rh_bound`, `non_invertible_rZero_ge_two`, `non_invertible_totalPunctures_ge_three`)**:
     $r_0 (N - 2) \ge N + r_- + 2g - 2$, forcing **$r_0 \ge 2$** and **$r = r_- + r_0 \ge 3$**.
   - **Strict Euler-characteristic gap (`euler_characteristic_gap`, `non_invertible_chi_le_neg_one`)**:
     $\chi_{\mathrm{gen}} \neq 0$ for EVERY 2D Keller map of ANY degree (either $\chi_{\mathrm{gen}} = 1$ invertible, or $\chi_{\mathrm{gen}} \le -1$ non-invertible; $\mathbb{C}^*$ generic fibers are globally obstructed).
   - **Distinct finite asymptotic values (`distinct_asymptotic_values_bound`)**:
     $k(N - 1) \ge N - \chi_{\mathrm{gen}}$, forcing **$k \ge 2$** distinct finite asymptotic values.
   - **Sharp $N = 3$ bounds (`degree_three_sharp_bounds`)**:
     $r_0 \ge r_- + 2g + 1 \ge 2$ and $r \ge 2r_- + 2g + 1 \ge 3$.

4. **Global Suzuki–Zaidenberg–Kaliman Smooth Pencil Obstructions**:
   - **Low-jump obstruction (`non_invertible_totalJump_ge_two`)**: $\sum_{c \in B} \Delta \chi_c = 1 - \chi_{\mathrm{gen}} \ge 2$.
   - **Component-wise $\mathbb{A}^1$-bound (`fiberChi_le_a1Count`)**: $\chi(P^{-1}(c)) \le a_c$ (the number of $\mathbb{A}^1$-components of $P^{-1}(c)$).
   - **Single-atypical-value obstruction (`single_atypical_fiber_has_A1`, `single_connected_atypical_forces_A1`)**: $|B| = 1 \implies \chi(P^{-1}(c_0)) = 1$ and $a_{c_0} \ge 1$; if $P^{-1}(c_0)$ is connected, $P^{-1}(c_0) \cong \mathbb{A}^1$ (forcing invertibility by Abhyankar–Moh–Suzuki).
   - **Zero-$\mathbb{A}^1$-component obstruction (`no_A1_components_forces_two_atypical_values`)**: If no atypical fiber contains an $\mathbb{A}^1$-component, then $|B| \ge 2$.

5. **Dicritical-Divisor Obstructions & Exact Multi-Dicritical Cancellation Barrier**:
   - **Single-dicritical obstruction (`single_dicritical_forces_invertible`)**: $s = 1 \implies$ invertible; every non-invertible Keller map has **$s \ge 2$** ($s_- \ge 1, s_0 \ge 1$).
   - **Simple-dicritical lower bound (`simple_fin_dicriticals_ge_three`)**: If all finite-value dicriticals are 1-sections ($n_j = 1$), then **$s \ge 3$**.
   - **Two-dicritical degree bound (`two_dicriticals_fin_deg_ge_two`)**: $s = 2 \implies$ unique finite-value dicritical has intersection degree **$n_0 \ge 2$** (and $\tilde{Q}|_{H_0}$ is non-constant since $k \ge 2$).
   - **Formal sharpness / non-obstruction witness (`multi_dicritical_witness_exists`)**: For EVERY $N \ge 3$, the explicit family $q_N(t) = t^N - N t$ on $\mathbb{P}^1 \setminus \{\infty, \mu_{N-1}\}$ ($g = 0, r_- = 1, r_0 = N - 1, e_j = 2, k = N - 1, s = 2, n_0 = N - 1, \chi = 2 - N$) satisfies all fiberwise Riemann–Hurwitz, surjectivity, SZK, and dicritical-partition constraints.

## Exact Remaining Barrier to Full `JC2`

Because multi-dicritical cancellation ($s_- \ge 1, s_0 \ge 1$ with $n_0 \ge 2$ and $\sum_{c \in B} \Delta \chi_c = 2g + r - 1 \ge 2$) is combinatorially and fiberwise feasible for every $N \ge 3$, closing full `JC2` requires **2D global surface-level obstructions** beyond fiberwise étale restriction and Euler-characteristic accounting: specifically, the negative-definiteness and adjunction ($K_X$) rigidity of the 2D dual resolution graph / splice diagram at infinity coupled with $\pi_1(\mathbb{C}^2) = 1$ monodromy restrictions on the Jelonek non-properness curve $S_F$.

## Verification

- **SymPy**: `python3 verify_jc2_foliation.py`
- **Lean 4.36.0**: `lake env lean -DwarningAsError=true JC2FoliationObstructions.lean` (zero `sorry`, standard axioms only).
