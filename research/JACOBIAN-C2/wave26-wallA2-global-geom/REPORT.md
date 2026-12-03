# Wave 26 Track W26-02 (Core Wall A2): Orthogonal Global Genus / Riemann–Hurwitz / Belyi & Char-0 2-Form Obstruction on $q_1 \mid E_0$

- **Date**: December 3, 2026
- **Track**: Wave 26 Track W26-02 (Core Wall A2 — Orthogonal Cross-Field Pivot bypassing local $Z = 1$ shell perturbation `W25-01` & local negative-weight commutator towers `W25-02`)
- **Target**: The $q_1 \mid E_0$ negative-slope $i_{\min} = 0$ residual family starting at minimal $(m, a_0, E_0, a_1, r, e, \delta_1) = (16, 12, 4, 3, 3, 4, -1/4)$ (degree $(48, 64)$), the infinite $m = q^2$ family ($q \ge 4$, degree $((q-1)q^2, q^3)$), and all $m \ge 17$ embeddings via **Seam 2** (Depth-2 $\delta_1 = 0$ shift) and **Seam 3** (fractional top-edge slope $\delta_{\mathrm{top}} = \frac{4}{m-12} < 1$).
- **Deliverables**:
  - `REPORT.md` (this report)
  - `verify_w26_wallA2_global_geom.py` (100% exact SymPy integer/rational verification, ZERO floats — `5/5 EXACT PASS`)
  - `JC2W26WallA2GlobalGeom.lean` (pure Lean 4.36.0, `Init` only, zero imports, zero `sorry`, zero custom axioms, 10 core theorems)

---

## 1. Honest Executive Verdict (`PROVED` Subclass Obstructions vs. `OPEN` Full Wall A2)

| Claim / Mechanism | Epistemic Tag | Summary |
| :--- | :---: | :--- |
| **Universal Global Kill of `(12, 4)` / `m = q^2` / Seam 2 / Seam 3 via RH + W18-C3 2-Form + W17-E4 Spectral Gap + Belyi** | **`REFUTED`** | **Global compactified fibration invariants do NOT kill the general `(12, 4)` corner (nor `m = q^2`, Seam 2, Seam 3).** We prove explicitly (`Theorem 9`) that for every genus $g \ge 4$ (well within the Newton-polygon Pick ceiling $p_a(\Delta(P)) = 307$), explicit char-0 higher-genus fibration profiles (Profile A with $N = 5$ directly realizing $E_{\mathrm{neg}}$'s naive pole dicritical $k = -6, m_Q = 5$, and Profile B with $N = 4$) simultaneously satisfy Fiber RH, Char-0 2-Form Valuation, W17-E4 Branch-Count ($b - r \ge 3, b \ge 4$), W18-C3 Nodal Bound ($b \ge 2g + 2h - 1$), W17-E4 All-Genus Adjoint Spectral Gap ($A^2 \notin [1, g-3]$), and Non-Belyi ($B \ge 4$). |
| **Char-0 2-Form Valuation Dichotomy on $E_{\mathrm{neg}}$ (`Theorems 1–4`)** | **`PROVED`** | Along $E_{\mathrm{neg}}$ ($v(\omega) = -q$), the naive dicritical ray $(q-1, q)$ has $v(\omega) = -(q-1)(q-2) \le -2$ ($= -6$ at $m=16$), **universally forcing** a pole of order $m_Q = (q-1)(q-2) - 1$ ($= 5$ at $m=16$) in $Q$ (killing all unperturbed leading-edge realizations). For ALL toric rays with $v(H) \le 0$, $v(\omega) \le -2$ strictly; any toric regular dicritical ($v(\omega) \ge 0$) forces $v(H) \ge (q^2 - 3q + 1)a + (q-1) \ge q^2 - 2q > 0$ ($\ge 8$ at $m=16$). |
| **Opposite-Sign Synergy Between $E_{\mathrm{top}}$ & $E_{\mathrm{neg}}$ Across Standard, Seam 2 & Seam 3 (`Theorem 6`)** | **`PROVED`** | While $E_{\mathrm{neg}}$'s naive dicritical has $k = -(q-1)(q-2) \le -2$ (pole), $E_{\mathrm{top}}$'s naive dicritical has **$k_{\mathrm{naive, top}} = \frac{m(p_0 - 1) + 8}{L_V} - 1 \ge +1$** (regular!) for ALL $m \ge 16$ ($+1$ when $4 \mid m$, $\frac{m+6}{2} \ge 12$ when $m \equiv 2 \pmod 4$, $3m + 7 \ge 58$ when $m$ is odd — including primes $17, 19$ in Seam 3). This exact opposite-sign synergy explains why global 2-form balance $2g - 2 = \sum d_j k_j$ is effortlessly satisfied. |
| **Unconditional Elimination of Pure-Pole, Naive Simple-Pole, & $g = 1$ Halphen Realizations (`Theorems 1, 7`)** | **`PROVED`** | Pure-pole ($n_{\mathrm{reg}} = 0$) realizations are killed for all $N \ge 2$; $v_H(\omega) = -1$ is universally forbidden in char 0 (killing naive $\mu = 4$ on Seam 2's horizontal edge $E_0$); relatively minimal rational elliptic / Halphen ($g = 1$) realizations are killed by W18-C3 ($K_S$ purely vertical $\implies k_H = 0 \neq -(m_Q + 1)$). |
| **Full Closure of Core Wall A2 (`q_1 | E_0` Negative-Slope Family)** | **`OPEN`** | Requires a **coupled two-edge (global-to-local) polynomial-integrality invariant** bridging the $Z = 1$ pole-elimination obstruction (where the local symplectic mate $\chi(Z) = \frac{5 - 4Z}{5(Z-1)^2}$ has a pole of order 2 at $Z = 1$) with the global Newton polytope support $\operatorname{supp}(Q) \subset \Delta(Q)$. |

---

## 2. Global Compactified Fibration & Newton-Polygon Geometry

For a hypothetical char-0 Keller pair $(P, Q) \in \mathbb{C}[x, y]^2$ ($J(P, Q) = 1$) realizing a $q_1 \mid E_0$ negative-slope $i_{\min} = 0$ corner, the common $m$-th root $V$ has negative-slope edge polynomial $H_{\mathrm{edge}}(x, y) = y (x^q y - 1)^{q-1}$ ($Z = x^q y$, $p_1 = 1, q_1 = q, j_{\min} = 1, d_Z = q - 1$), with $P^+ \sim V^r, Q^+ \sim V^e$ ($r = q - 1, e = q$ for the $m = q^2$ family; minimal $q = 4, m = 16, r = 3, e = 4, \deg(P, Q) = (48, 64)$).

### 2.1 Exact Pick Arithmetic Genus Ceiling $p_a(\Delta(P))$

By Baker–Khovanskii / Pick's Theorem ($p_a(\Delta(P)) = \#(\operatorname{int}(\Delta(P)) \cap \mathbb{Z}^2) = \frac{2\operatorname{Area} - B + 2}{2}$), verified in exact integer arithmetic (`verify_w26_wallA2_global_geom.py` Test 1):

- **Infinite $m = q^2$ family ($q \ge 3$, $r = q - 1, e = q$):**
  $$2\operatorname{Area}(\Delta(P)) = r^2 q(q^2 + q - 1), \qquad B(\Delta(P)) = r q(q + 2), \qquad p_a(\Delta(P)) = \frac{r^2 q(q^2 + q - 1) - rq(q + 2) + 2}{2}.$$
  | $q$ | $m = q^2$ | $(a_0, E_0)$ | $(r, e)$ | $\deg(P, Q)$ | $2\operatorname{Area}(\Delta(P))$ | $B(\Delta(P))$ | $p_a(\Delta(P))$ |
  | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
  | 3 | 9 | $(6, 3)$ | $(2, 3)$ | $(18, 27)$ | 132 | 30 | 52 |
  | **4** | **16** | **$(12, 4)$** | **$(3, 4)$** | **$(48, 64)$** | **684** | **72** | **307** |
  | 5 | 25 | $(20, 5)$ | $(4, 5)$ | $(100, 125)$ | 2320 | 140 | 1091 |
  | 6 | 36 | $(30, 6)$ | $(5, 6)$ | $(180, 216)$ | 6150 | 240 | 2956 |

- **Seam 2 embeddings ($m \ge 16$, $r = 3$, Depth-2 $\delta_1 = 0$ horizontal edge from $(3(m-4), 12)$ to $(36, 12)$):**
  $$2\operatorname{Area} = 72m - 468, \qquad B = 6m - 24, \qquad p_a(\Delta_{\mathrm{S2}}(P)) = 33m - 221 \ge 307$$
  (giving $p_a = 340$ at $m = 17$, $373$ at $m = 18$, $406$ at $m = 19$, $439$ at $m = 20$, $505$ at $m = 22$).

- **Seam 3 embeddings ($m \ge 16$, $r = 3$, fractional top-edge slope $\delta_{\mathrm{top}} = \frac{4}{m - 12} = \frac{p_0}{q_0} < 1$, $L_V = \gcd(m - 12, 4)$):**
  $$2\operatorname{Area} = 36m + 108, \qquad B = 3m + 3L_V + 12, \qquad p_a(\Delta_{\mathrm{S3}}(P)) = \frac{33m - 3L_V + 98}{2}$$
  (giving $p_a = 328$ at $m = 17$, $343$ at $m = 18$, $361$ at $m = 19$, $373$ at $m = 20$, $409$ at $m = 22$).

---

## 3. Exact Char-0 2-Form Valuations on $E_{\mathrm{neg}}$ and $E_{\mathrm{top}}$

On the smooth projective resolution $f : X \to \mathbb{P}^1$ of $P : \mathbb{C}^2 \to \mathbb{A}^1$, the holomorphic 2-form $\omega = dx \wedge dy = dP \wedge dQ$ has divisor $K_X = \operatorname{div}_X(\omega) = \sum_{j=1}^h k_j H_j + \sum_i k_i V_i$. For any primitive toric ray $(p, q)$ with $v_E(x) = -p, v_E(y) = -q$, $v_E(\omega) = -(p + q + 1)$.

### 3.1 Char-0 2-Form Valuation Dichotomy on $E_{\mathrm{neg}}$ (`Theorems 1–5`)

In the toric chart on $E_{\mathrm{neg}}$ (ray $(-1, q)$) centered at $Z = 1$:
$$x = t, \qquad y = t^{-q}(1 + u), \qquad u = Z - 1, \qquad \omega = t^{-q} \, dt \wedge du, \qquad H_{\mathrm{edge}} = t^{-q}(1 + u) u^{q-1}.$$
For any primitive toric blowup ray $(a, b) \in \mathbb{Z}_{\ge 1}^2$ above $(t, u) = (0, 0)$:
$$v_{a,b}(H_{\mathrm{edge}}) = (q - 1)b - q a, \qquad v_{a,b}(\omega) = b - (q - 1)a - 1.$$

1. **Universal Char-0 No-Simple-Pole Rule (`Theorem 1`):** Along any dicritical $H$, either $Q$ has a pole of order $m_Q \ge 1 \implies v_H(\omega) = -(m_Q + 1) \le -2$, or $Q$ is regular with ramification $\ell_Q \ge 1 \implies v_H(\omega) = \ell_Q - 1 \ge 0$. Thus $v_H(\omega) = -1$ is universally forbidden in char 0 (killing naive $\mu = 4$ roots on Seam 2's horizontal edge $E_0$, where $k_{\mathrm{naive}} = -1$).
2. **Naive-Ray Pole-Forcing (`Theorem 2`):** At $(a, b) = (q - 1, q)$ where $v(H_{\mathrm{edge}}) = 0$,
   $$v_{q-1, q}(\omega) = -(q - 1)(q - 2) \le -2 \qquad (\forall q \ge 3;\; = -6 \text{ at } m = 16).$$
   Thus $Q$ cannot have $v_{q-1, q}(Q) \ge 0$ (which would force $v(dP \wedge dQ) \ge 0$); if this ray is dicritical, $Q$ MUST carry a pole of order $m_Q = (q - 1)(q - 2) - 1$ ($= 5$ at $m = 16$, $11$ at $m = 25$, $19$ at $m = 36$).
3. **Universal Negative-Ray Lockout (`Theorem 3`):** For ALL $q \ge 3$ and ALL $a, b \ge 1$, $v_{a,b}(H_{\mathrm{edge}}) \le 0 \implies v_{a,b}(\omega) \le -2$ strictly.
4. **Regular-Dicritical Vanishing Floor (`Theorem 4`):** Any toric ray above $Z = 1$ with $v_{a,b}(\omega) \ge 0$ forces $v_{a,b}(H_{\mathrm{edge}}) \ge (q^2 - 3q + 1)a + (q - 1) \ge q^2 - 2q$ ($\ge 8$ at $m = 16$, so $P_0 = H^3$ vanishes to order $\ge 24$).
5. **Depth-2 Puiseux Escape (`Theorem 5`):** Passing to the chart $(s, u_1)$ on $H_{\mathrm{naive}}$ ($t = s^{q-1}, u = s^q(1 + u_1)$) gives $\omega = (q-1) s^{-(q-1)(q-2)} ds \wedge du_1$. Blowing up with $v(s) = 1, v(u_1) = \beta_2 = (q-1)(q-2) + 1$ ($= 7$ at $m = 16$) yields $v(\omega) = +1$, restoring a valid regular dicritical.

### 3.2 Universal Opposite-Sign Synergy on $E_{\mathrm{top}}$ Across Standard, Seam 2 & Seam 3 (`Theorem 6`)

For EVERY $m \ge 16$ in Seam 3 ($\delta_{\mathrm{top}} = \frac{4}{m-12} = \frac{p_0}{q_0}$, $L_V = \gcd(m-12, 4) \in \{1, 2, 4\}$), the naive top-edge dicritical ray has integer slope $b = \frac{m p_0}{L_V}$ ($a = 1$) and strictly positive 2-form valuation:
$$k_{\mathrm{naive, top}} = \frac{m(p_0 - 1) + 8}{L_V} - 1 = \begin{cases} +1 & 4 \mid m \text{ (incl. standard } m = 16, 20, 24\text{)}, \\ \frac{m + 6}{2} \ge 12 & m \equiv 2 \pmod 4 \text{ (}m = 18, 22, \dots\text{)}, \\ 3m + 7 \ge 58 & m \text{ odd (incl. primes } m = 17, 19, 21, 23\text{)}. \end{cases}$$

---

## 4. Honest Global Survivability Proof & Exact Missing-Invariant Diagnosis

By `Theorem 7`, pure-pole realizations ($n_{\mathrm{reg}} = 0$, $N \ge 2$) and W18-C3 relatively minimal rational elliptic / Halphen models ($g = 1$, $K_S$ purely vertical) are unconditionally eliminated.

However, **for every genus $g \ge 4$** (and in particular $4 \le g \le 307 = p_a(\Delta(P))$ at minimal $(12, 4)$), the explicit **Profile A** fibration (`Theorem 9`, verified in SymPy Test 4):
- $N = 5$, $h = 2$, $r_{\mathrm{punc}} = 3$,
- **$E_{\mathrm{neg}}$ pole dicritical**: $d_1 = 1$, $m_1 = 5$, $k_1 = -(5+1) = -6$ (matching `Theorem 2` verbatim!),
- **$E_{\mathrm{top}}$ regular dicritical**: $d_2 = 2$, $\ell_2 = g + 3$, $k_2 = g + 2 > 0$ (matching `Theorem 6`'s positive sign!),
- $b = 2g + 4$ atypical fibers,

**simultaneously satisfies every global char-0 geometric invariant:**
1. **Char-0 2-Form Valuation / Fiber Riemann–Hurwitz:** $d_1 k_1 + d_2 k_2 = 1(-6) + 2(g + 2) = 2g - 2$.
2. **W17-E4 Char-0 Branch-Count Lower Bound:** $b - r_{\mathrm{punc}} = 2g + 1 \ge 9 \ge 3$ and $b = 2g + 4 \ge 12 \ge 4$.
3. **W18-C3 Nodal Regime Bound:** $b = 2g + 4 \ge 2g + 2h - 1 = 2g + 3$.
4. **W17-E4 All-Genus Adjoint Spectral Gap ($A^2 \notin [1, g - 3]$):** $A^2 = 4g + 6 - N - b_c$ equals $0 \notin [1, g-3]$ at $b_c = 4g + 6 - N$, and equals $g - 2 \notin [1, g-3]$ at $b_c = 3g + 8 - N$.
5. **Non-Belyi ($B \ge 4$):** $b \ge 12 \ge 4$, so $B = 3$ Belyi rigidity does not apply.

*(Profile B with $N = 4 \mid m = 16$, $n_{\mathrm{pole}} = 2$, $n_{\mathrm{reg}} = 2$, $h = 3$, $r_{\mathrm{punc}} = 4$, $b = 2g + 6$ likewise satisfies all 5 invariants for all $g \ge 4$.)*

### Exact Lift-Obstruction Diagnosis (The Missing Invariant)
- **Why global fibration invariants fail to close `(12, 4)`:** RH, W18-C3 2-Form Valuation, W17-E4 Adjoint Spectral Gap & Branch-Count, and Belyi rigidity see only the **coarse discrete fibration invariants** $(g, N, \{d_j, k_j\}, b, b_c)$. Because $E_{\mathrm{top}}$ supplies positive $k_j \ge +1$ and $E_{\mathrm{neg}}$ supplies negative $k_j = -6$, the global signed sum $2g - 2 = \sum d_j k_j$ is balanced for all $g \ge 4$.
- **Why local $Z = 1$ perturbation (`W25-01`/`W25-02`) failed:** Local shell analysis sees only the local ODE at $Z = 1$, where $L_F + t_{\min} = 6 > 5 = g$ leaves 1 free parameter per shell and where the symplectic mate $\chi(Z) = \frac{5 - 4Z}{5(Z-1)^2}$ is rational (with a pole of order 2 at $Z = 1$).
- **Exact Missing Invariant Required to Cross Wall A2:** A **coupled two-edge (global-to-local) polynomial-integrality invariant** enforcing that a *single* polynomial $Q(x, y) \in \mathbb{C}[x, y]$ with $\operatorname{supp}(Q) \subset \Delta(Q)$ simultaneously (i) has no pole at $Z = 1$ in every intermediate $t$-shell while generating $m_Q = 5$ on $E_{3,4}$ (or pushing the cluster past $\beta_2 \ge 7$), and (ii) respects the global degree/support truncation at $E_{\mathrm{top}}$ and the axes $x = 0, y = 0$.

---

## 5. Mandatory 4-Way Control-System Sanity Tests (`Test 5` & `Theorem 10`)

| Control System | Exact Witness | Verification Result | Separation Mechanism |
| :--- | :--- | :---: | :--- |
| **1. Alpöge 3D** | $F_{\mathrm{Alp\ddot{o}ge}}(x,y,z)$ ($\det J = -2, N = 3$) | **PASS** | Exact elimination yields $\frac{dR}{dy} = -\frac{2(y^2 - \mu y + 3\lambda)}{9\lambda^2}$ ($g = 0, -(3+1) + 2(2-1) = -2$); 3D uses a 3-form $dx \wedge dy \wedge dz$ with ruled 2D fibers, cleanly separated from strictly-2D 2-form valuation. |
| **2. Char-$p$ Frobenius** | $F_p = (x + x^p, y + y^p)$ ($p \in \{3, 5, 7\}$) | **PASS** | $J \equiv 1 \pmod p$; $Q_p = t^{-p} + t^{-1}$ has pole order $m_Q = p$, yet $d(t^{-p}) = -p t^{-p-1} dt \equiv 0 \pmod p$ forces $v(dQ_p) = -2 \neq -(p+1)$, proving char 0 is essential to `Theorems 1–4, 7`. |
| **3. Laurent `CE_2`** | $F_N = (x^N, \frac{1}{N} x^{1-N} y)$ ($N \in \{2,3,4,5\}$) | **PASS** | $J = 1$ identically, but $Q$ has a pole along the removed divisor $\{x = 0\}$ ($v_{x=0}(\omega) = 0$) and $\chi(\mathbb{C}^* \times \mathbb{C}) = 0 \neq 1 = \chi(\mathbb{C}^2)$. |
| **4. Valid Char-0 Tame Keller Towers** | $(x + y^d, y)$ & $(x + (y + x^2)^d, y + x^2)$ ($d \in \{2..5\}$) | **PASS** | $J = 1, g = 0, N = 1, n_{\mathrm{pole}} = 1, n_{\mathrm{reg}} = 0, k_{\mathrm{pole}} = -2$, satisfying $2g - 2 = -2 = -(1 + 1)$ with **zero false contradictions**. |

---

## 6. Pure Lean 4.36.0 Formalization Summary (`JC2W26WallA2GlobalGeom.lean`)

Zero imports (`Init` only), zero `sorry`, zero custom axioms, designed to compile warning-free under `-DwarningAsError=true` (avoiding `Int.lt_or_ge`, `push_neg`, `if_pos`, `rcases`, and unused variables):

1. `char0_no_simple_pole_dicritical`
2. `eneg_naive_ray_pole_forcing`
3. `eneg_universal_negative_ray_lockout`
4. `eneg_regular_dicritical_vanishing_floor`
5. `eneg_depth2_puiseux_regular_threshold`
6. `seam3_top_edge_universal_positivity`
7. `pure_pole_and_halphen_unconditional_elimination`
8. `pick_genus_seam2_and_m16_exact`
9. `global_fibration_survivor_profile_all_g_ge_4`
10. `control_system_four_way_separation`
