# Orthogonal Coupled-Partner & Cusp-Structure Analysis of Strict Degree-135 Profile IV (`n_{23} = 1, deg g = 4`)

Date: 2026-11-28
Compute CI branch (`davidlueng986-alt/math-open-to-closed-compute`): `ci/jc2-prof4-coupled-w8-20261128`
Mirrored research branch (`davidlueng986-alt/math-open-to-closed`): `research/jc2-prof4-coupled-w8-20261128`
Lean 4.36.0 formalization: `ProfileIVCoupled.lean`
Symbolic verification: `verify_profile4_coupled.py`

## 1. Honest Verdict on Strict Profile IV (`n_{23} = 1, deg g = 4`)

**Status: OPEN (Partial Obstructions, Exact Coupled Parameterization, and Structural Saturation — Not Yet Closed).**

No fake closure is claimed. We establish exact coupled-partner invariants, exact degree-semigroup saturation, and two new algebraic obstructions on the `(18, 27, 15)` branch, while proving precisely why neither (a) `ProfileII695`-style `(B, D)` conjugate-contact + `Cusp695` polar-excess bounds alone nor (b) Profile I's pole-semigroup gap argument closes all of `n_{23} = 1, deg g = 4`:

1. **Why `e = 2` escapes `ProfileII695`'s local-excess trap**: On the `e = 2` large `(18, 27, 15)` branch (`f = 1`, hence `r = 1`), `Cusp695`'s sharp bound $K \ge 3r - 2$ reduces to $K \ge 1$. Unlike Profile II (`e = 4`, excess `8` with `deg g = 3`, which forced high Puiseux exponents `(4, 9)`, `(3, 10)`, or `(2, 7)` and hence high-order vanishing of $\mathfrak{D} - \mathfrak{D}(0)$), every cusp of multiplicity $m_0$ on an `e = 2` branch already contributes $m_0 - 1$ to $\deg g = 4$ even at its minimal Puiseux type $(m_0, m_0 + 1)$ (where $q - m_0 = 1$ imposes no extra vanishing on $\mathfrak{D}$). All **5 integer partitions of 4** — `[5]`, `[4, 2]`, `[3, 3]`, `[3, 2, 2]`, `[2, 2, 2, 2]` — survive with minimal $\delta$-sums $10, 7, 6, 5, 4 \le 58 = \delta_L$.
2. **Why Profile I's degree-8 semigroup gap does not kill Profile IV**: The coupled restriction $H_C(p_L, Y_L)$ has degree $38$, and $\Gamma_0 = \langle 15, 18, 27, 38 \rangle$ has **exact gap count $58 = \delta_L$** (Frobenius number $115$). Thus degree $38$ saturates $\delta_L = 58$ without contradiction, while rigidly pinning $\Gamma_L = \langle 15, 18, 27, 38 \rangle$.

## 2. Exact Coupled Invariants of the Pinned 1-Parameter `(6, 9, 5)` Family

In Strict Profile IV `n_{23} = 1`, `Cusp695.lean` pins the small `(6, 9, 5)` branch (`e = 4`) to $\lambda(d) = -4d(2d+1)$ ($d \neq 0, -1/2$, and $14d^2 + 14d + 1 \neq 0$ since $3 \nmid 4$ excludes `(2, 5)`). We prove in `ProfileIVCoupled.lean` and `verify_profile4_coupled.py`:

- **Shared Weierstrass invariant $\alpha(d)$ and new forbidden parameter (`cusp_695_invariants`, `cusp_695_alpha_nonzero_excludes`)**:
  $$\alpha(d) = -4 d^3 (2d + 1)^2 (7d + 2).$$
  Because the nodal cubic $x$-image forces $\alpha \neq 0$ (`CUSP-INCIDENCE-135.md` §1), this unconditionally excludes **$d = -2/7$** in addition to $d = 0, -1/2$ and $14d^2 + 14d + 1 = 0$.
- **Cusp-level elliptic-curve invariants $(\alpha(d), \beta_0(d))$, discriminant, and $j$-invariant (`cusp_695_invariants`, `cusp_695_j_invariant`)**:
  At the unique cusp $U = 0$, $(P_0(0), Q_0(0)) = (-8d^3, -4d^3(6d+1))$, and the Weierstrass cubic passing through the cusp has $\beta_0(d) = T_0(0) = -48 d^6 (2d+1)^3$, discriminant
  $$\Delta_0(d) = 4\alpha(d)^3 + 27\beta_0(d)^2 = -512 d^9 (2d+1)^6 (50 d^3 + 147 d^2 + 42 d + 4),$$
  and scale-invariant $j$-invariant
  $$j_{\text{cusp}}(d) = \frac{1728 \cdot 4\alpha(d)^3}{\Delta_0(d)} = \frac{864 (7d + 2)^3}{50 d^3 + 147 d^2 + 42 d + 4}.$$
- **Exact Wronskian, rational norm, and cusp self-intersection (`cusp_695_curve_and_wronskian`)**:
  $$R_C(U) = 24 U d^3 (2d+1)^2 (14 U d + 4 U + 10 d + 1),$$
  $$\mathfrak{D}_C(U) + \frac{3}{4\alpha(d)} = \frac{140 U d + 40 U + 112 d^2 + 162 d + 13}{16 d^3 (2d+1)(7d+2)(14 U d + 4 U + 10 d + 1)^2}.$$
  Another branch of $C(d)$ passes through the cusp $U = 0$ if and only if $8d^3 + 68d^2 + 22d + 3 = 0$.
- **Exact monic degree-6 implicit equation (`cusp_695_implicit_equation`)**:
  $H_C(P, Q, S) = S^3 - \sum_{6a+9j+5l \le 15} h_{ajl}(d) P^a Q^j S^l = 0$ is computed explicitly over $\mathbb{Z}[d]$ for all 9 basis terms in $\{1, S, S^2, Q, QS, QS^2\}$ over $\mathbb{C}[P]$, ready for direct coupling via $\deg H_C(p_L, Y_L) = 38$.

## 3. Exact Degree-Semigroup Saturation (`profile_IV_semigroup_saturation`)

The 18 minimal elements of $\langle 15, 18, 27, 38 \rangle \bmod 18$ are
$$\{0, 91, 38, 57, 76, 95, 42, 133, 80, 27, 118, 65, 30, 103, 68, 15, 106, 53\},$$
with exact gap sum $\sum \lfloor m_r / 18 \rfloor = 58 = \delta_L$ and Frobenius number $115$. Hence $\Gamma_L = \langle 15, 18, 27, 38 \rangle$ exactly, pinning $\mathbb{C}[p_L, Y_L]$ to the 18-element $\mathbb{C}[p_L]$-basis $\{1, S_L, S_L^2, Y_L, Y_L S_L, Y_L S_L^2\} \cdot \{1, H_C, H_C^2\}$ and forbidding all 58 gap degrees.

## 4. Profile IV (`k = 3, \omega = 19`) Conjugate-Branch Contact & Obstructions

- **Exact conjugate-branch orders (`profile_IV_conjugate_contact_orders`)**: Leading factors $-(3 + 19/9) = -46/9 \neq 0$ and $\frac{3}{4}(3 - 19/9) = 2/3 \neq 0$ force $\operatorname{ord}_w \Delta V = \operatorname{ord}_w \Delta B = 1$ and $\operatorname{ord}_w \Delta \mathfrak{D} = 10$.
- **Exact Laurent constraints in $z = (r^2 / n)^{1/3}$**: With $\mathfrak{D} - C_0 = l / z^3$ and the three conjugate branches $z_m / z_1 \sim \tilde{\zeta} \in \mu_3 \setminus \{1\}$ satisfying $\Delta \mathfrak{D} = \kappa (\tilde{\zeta}^2 - 1) s^{10} + O(s^{11})$, expanding $B(z) = z^9/9 + \sum_{j \le 8} b_j z^j$ forces
  $$b_8 = b_7 = b_5 = b_4 = 0, \qquad b_2 = \frac{\kappa}{3l} \neq 0.$$
- **Cubic-symmetry ($\mu_3$-invariant $\mathfrak{D}$) obstruction (`profile_IV_mu3_degree_obstruction`)**: No Profile IV `deg g = 4` curve can have $\mu_3$-invariant $\mathfrak{D}$ (i.e., $r = u(u^3 + a)$, $n = u^2(u^3 + c)$). Degree-mod-3 matching on $p' = g A$ with $\deg A_1 = 13$, $\deg A_0, \deg A_2 \le 6$, and $\deg(p')_{1 \bmod 3} = 10$ forces $g_2 = g_0 = 0$, hence $B' = g r$ is $2 \bmod 3$ and $B \in \mathbb{C}[u^3]$, giving $\operatorname{ord}_w \Delta B = -2 \neq 1$.
- **Exclusion of Partition `4` `(5, q)` ($q \ge 11$) at $\mathfrak{D}(a) = C_0$ (`profile_IV_deg4_cusp5_C0_impossible`)**: When $g = (u - a)^4$ and $n = (u - a)^5$ ($n_4 = 2 r_3$), $b_8 = -13a/16 = 0 \implies a = 0$, $b_7 = -11 r_2 / 21 = 0 \implies r_2 = 0$, and $b_5 = -7 r_0 / 15 = 0 \implies r_0 = 0$, contradicting $r(0) \neq 0$.

## 5. Remaining Exact Frontier for Profile IV (`n_{23} = 1, deg g = 4`)

Closing `DEGREE-135-IV-GCD-FOUR` requires coupling the pinned 1-parameter small curve $C(d)$ (via shared $\alpha(d) = -4d^3(2d+1)^2(7d+2)$ and $\deg H_C(p_L, Y_L) = 38$, plus the 12-sheet covering norm equation in `CUSP-INCIDENCE-135.md` §7) with the non-$\mu_3$-symmetric `(18, 27, 15)` branch across the 5 surviving cusp partitions of $\deg g = 4$. The planar Jacobian Conjecture over $\mathbb{C}$ remains open.
