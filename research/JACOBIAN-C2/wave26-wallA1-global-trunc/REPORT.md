# Wave 26 Track W26-01 (Core Wall A1): Global Simultaneous $Z = 0 \leftrightarrow Z = 1$ Finite-Degree Truncation for the $q_1 \mid E_0$ Family ($m = 16$ & $m = q^2$)

- **Date:** 2026-12-03
- **Track:** Wave 26 Track `W26-01` (Core Wall A1 — coupling W25-01 `efe833c1` and W25-02 `1831cbe8`)
- **Deliverables:**
  - `REPORT.md` (this report)
  - `verify_w26_wallA1_global_trunc.py` (exact SymPy verification, **ZERO floats**, 100% PASS)
  - `JC2WallA1GlobalTruncW26.lean` (pure Lean 4.36.0 `Init`-only formalization, zero imports, zero `sorry`, zero custom axioms, `-DwarningAsError=true` clean, `#print axioms` on all 8 public theorems)

---

## 1. Executive Verdict & Epistemic Ledger

**Honest Verdict:** **UNCONDITIONAL KILL OF THE ENTIRE CONGRUENCE-LATTICE $q_1 \mid E_0$ FAMILY (INCLUDING ALL NEGATIVE WEIGHTS $P_{w < 0}$ & ALL $\gamma_{-s} P^{-s/r}$) + INSTANT KILL OF W25-02's 4-WEIGHT $P_{-3}$ ANSATZ + RAZOR-SHARP OFF-CONGRUENCE LIFT-OBSTRUCTION DIAGNOSIS (`OPEN` FOR UNCONSTRAINED FULL $P \in \mathbb{C}[u_0, y]$ AT $m = 16$ AND $m = q^2$).**

Coupling W25-01's $Z = 1$ $\Omega_\mu$-shell polynomiality, W25-02's negative-weight commutator tower, and the global finite-degree polynomiality cap $\alpha + \beta \le r m$ ($\alpha \ge 0, \beta \ge 0$) simultaneously at $Z = 0$ and $Z = 1$ yields four unconditionally proved structural theorems and pinpoints the exact remaining off-congruence bottleneck:

| Claim / Component | Status | Scope & Exact Mechanism |
| :--- | :---: | :--- |
| **Theorem 1 — Universal Congruence-Lattice $Z = 0$ Kill (ALL $P_{w < 0}$ & ALL $\gamma_{-s} P^{-s/r}$)** | **`PROVED`** | Whenever $\Delta w > r j_{\min}$ and $\gcd(q_1, \Delta w) = 1$, EVERY polynomial $P$ supported on $w \equiv w_P \pmod{\Delta w}$ — **even with arbitrary negative-weight blocks $P_{-3}, P_{-8}, \dots$ and arbitrary fractional powers $\gamma_{-s} P^{-s/r}$** — has $P(0, y) = \Phi(0)^r y^{r j_{\min}}$, forcing $\gamma_{-s} = 0$ for all $-s q_1 j_{\min} > w_R$ (always including $s = 1$), while $P_{u_0}(0, y)$ has at most one congruence weight $\ge -p_1$ (strictly $> w_R$) and all lower $\gamma_{-s}$ shift strictly below $w_R$. Thus $[Q_{u_0}(0, y)]_{w_R} = c \psi(0) \ne 0$ forces $c = 0$. (`congruence_Z0_gamma_m1_vanishing`, `congruence_Z0_alpha1_second_weight_negative`, `congruence_Z0_lower_gamma_below_wR`) |
| **Theorem 2 — Universal $m = 16$ ($2 \le r < e$) Coverage & Sharp $m = q^2$ Threshold** | **`PROVED`** | At $m = 16$ ($q = 4, c_{\text{num}} = 5$), $\Delta w > r$ holds for **100% of coprime $2 \le r < e$** (verified algebraically for all $r < e$ and computationally across all 1,042 coprime pairs $2 \le r < e \le 60$). Across the infinite $m = q^2$ ($q \ge 4$) family, $\Delta w > r \iff (g - q) r < q(e - 1) + 1$, covering all $m \in \{16, 21, 25, 28, 36\}$ witnesses while isolating the exact sharp boundary $(q = 5, r = 12, e = 13, g = 11, \Delta w = 11 < 12)$. (`m16_all_r_lt_e_dw_gt_r`, `mq2_sharp_dw_gt_r_criterion`) |
| **Theorem 3 — Exact Coupled $m = 16$ $Z = 1$ + $P_{-3}$ + Step 1/2 System & 4-Weight Kill** | **`PROVED`** | In exact $\mathbb{Q}(\sqrt{6})$ (zero floats): $t^1$ pins $(a_1, b_1) = (-1, -2 c_2)$ and $t^2$ pins $(a_2, b_2) = (-1, -c_2)$, **instantly killing W25-02's truncated 4-weight $P_{-3}$ ansatz** (which had $a_2 = 0$). At $t^3$, $d_0 = P_{-3}(Z = 1)$ enters via $a_3 = -3 + \frac{27}{5}(6 + \sqrt{6}) d_0$ and $b_3 = -\frac{4}{3} + \frac{2}{9}\sqrt{6} + 3(6 + \sqrt{6}) d_0$; Step 1 ($w = -5$) imposes $3 a_4 - 4 a_3 = 8$ (uniquely pinning $d_0 = c_2 / 9 \ne 0$ if $a_4 = 0$), and Step 2 ($w = -10$) gives an exact linear-quadratic relation in $(d_0, b_4, \dots, b_8)$. (`m16_coupled_step1_and_4weight_kill`) |
| **Theorem 4 — Off-Congruence Forcing & Razor-Sharp Lift-Obstruction Diagnosis** | **`PROVED`** | By Theorem 1, ANY polynomial Keller pair at $m = 16$ MUST activate off-congruence weights $w \not\equiv 12 \pmod 5$. At $Z = 1$, $\Delta\sigma = 1$ is rigid ($\det M_1 = \frac{5(2 - \sqrt{6})}{26244} \ne 0 \implies a_{8,6} = a_{3,2} = 0$), whereas $\Delta\sigma = 2$ ($2 \times 3$, rank 2), $\Delta\sigma = 3$ ($2 \times 4$), and $\Delta\sigma = 4$ ($1 \times 2$, $w = 11$ locked out) remain underdetermined. At $Z = 0$ with $p_0(y) = -y^3$, $Q_{u_0}(0, y)$ yields $\gamma_1 q_1 - 2 \gamma_2 q_0 = 0$ and $\gamma_1 q_0 = -c \ne 0$, exposing the exact minimal off-congruence escape channel $(\gamma_1 P^{1/3}, P_{-1})$. (`m16_offcongruence_minimal_escape_channel`) |
| **Full Unconstrained $P \in \mathbb{C}[u_0, y]$ Closure at $m = 16$ and $m = q^2$** | **`OPEN`** | Simultaneous $Z = 0 \leftrightarrow Z = 1$ finite-degree truncation unconditionally kills the entire congruence lattice (including $P_{-3}, P_{-8}, \dots$ and $\gamma_{-s} P^{-s/r}$), but leaves the off-congruence $(\gamma_1 P^{1/3}, P_{-1})$ / $(P_8, P_4, P_3, P_{-1}, \gamma_2, \gamma_1)$ channel open. See Section 3. |

---

## 2. Core Proved Theorems

### Theorem 1 (`PROVED`): Universal Congruence-Lattice $Z = 0$ Kill Including ALL Negative Weights $P_{w < 0}$ and ALL $\gamma_{-s} P^{-s/r}$
Let $(q_1, p_1, d_Z, j_{\min}, r, e)$ be any Theorem-A $q_1 \mid E_0$ negative-slope $i_{\min} = 0$ tuple with $\gcd(p_1, q_1) = 1$, $\gcd(r, e) = 1$, $r, e \ge 2$, and $\Delta w > r j_{\min}$. Suppose $P \in \mathbb{C}[u_0, y]$ is supported on the $\mu_{\mathrm{target}}$-congruence lattice $w \equiv w_P \pmod{\Delta w}$ — with **no truncation of negative-weight blocks $P_{w < 0}$** (so $P_{-3}, P_{-8}, P_{-13}, \dots$ are all admitted) and **arbitrary fractional powers $\sum_{s \ge 1} \gamma_{-s} P^{-s/r}$** in $Q$:

1. **Zero-th $u_0$-order ($\alpha = 0$):** Since $\gcd(q_1, \Delta w) = 1$ (W25-01 Theorem 1), the first lower congruence weight $w = r q_1 j_{\min} - k \Delta w$ divisible by $q_1$ is at $k = q_1$, giving $w \le -q_1 < 0$ (impossible for $\alpha = 0, \beta \ge 0$). Hence $P(0, y) = \Phi(0)^r y^{r j_{\min}}$, and $P(0, y)^{e/r} = \Phi(0)^e y^{e j_{\min}}$ has **zero negative $y$-powers**.
2. **Exact $\gamma_{-s}$ Annihilation above $w_R$:** Every $\gamma_{-s} P^{-s/r}$ ($s \ge 1$) contributes $\gamma_{-s} \Phi(0)^{-s} y^{-s j_{\min}}$ at $u_0 = 0$ (weight $-s q_1 j_{\min}$). Whenever $-s q_1 j_{\min} > w_R = q_1 - p_1 - r q_1 j_{\min}$ — which **always** holds for $s = 1$ since $(r - 1) q_1 j_{\min} > q_1 - p_1$ for all $r \ge 2, q_1 \ge 2, 1 \le p_1 < q_1, j_{\min} \ge 1$ — $R$ has zero contribution at weight $-s q_1 j_{\min}$, so $Z = 0$ polynomiality of $Q(0, y)$ forces $\gamma_{-s} = 0$.
3. **First $u_0$-order ($\alpha = 1$) Contradiction at $w_R$:** Any monomial $u_0 y^\beta$ ($\alpha = 1, \beta \ge 0$) has weight $w = q_1 \beta - p_1 \ge -p_1$. The congruence $k \Delta w \equiv p_1 \pmod{q_1}$ has a unique solution $1 \le k_1 \le q_1$; the second solution $k_1 + q_1$ gives weight $r q_1 j_{\min} - (k_1 + q_1)\Delta w \le -q_1 - \Delta w < -p_1$ (impossible). Moreover, at $k = g$ ($D = g \Delta w = (e + r) q_1 j_{\min} - (q_1 - p_1)$), $r q_1 j_{\min} - g \Delta w = -e q_1 j_{\min} + q_1 - p_1 < -p_1$, so the unique $\alpha = 1$ congruence weight $\ge -p_1$ (if it exists) maps in $P^{e/r}$ to $w_Q - k_1 \Delta w > w_R$. Finally, any surviving $\gamma_{-s} P^{-s/r}$ with $-s q_1 j_{\min} \le w_R$ shifts at $\alpha = 1$ to $-s q_1 j_{\min} - k_1 \Delta w < w_R$. Hence zero terms from $P^{e/r}$ or $\sum_{s \ge 1} \gamma_{-s} P^{-s/r}$ hit $u_0 y^{1 - r j_{\min}}$ at $w_R$, contradicting $R_{w_R}\big|_{u_0^1} = c \psi(0) u_0 y^{1 - r j_{\min}} \ne 0$.

### Theorem 2 (`PROVED`): Universal $m = 16$ ($2 \le r < e$) Coverage & Sharp $m = q^2$ Threshold
For the infinite $m = q^2$ ($q \ge 4$) family $(q_1, p_1, d_Z, j_{\min}) = (q, 1, q - 1, 1)$, we have $D = q(e + r - 1) + 1 = g \Delta w$ with $g = \gcd(q^2 - 3q + 1, (q - 1)(e + r) - 1)$. Therefore:
$$\Delta w > r \iff (g - q) r < q(e - 1) + 1.$$
- **At $m = 16$ ($q = 4, c_{\text{num}} = 5$):** $g \le 5 \implies g - q \le 1$, so for **ALL** coprime $2 \le r < e$, $(g - 4) r \le r < 4r + 1 \le 4(e - 1) + 1$, proving $\Delta w > r$ unconditionally for 100% of $2 \le r < e$ at $m = 16$.
- **All Prompt Witnesses ($m = 16, 21, 25, 28, 36$):** All satisfy $\Delta w > r j_{\min}$ (`m=16: 5>3`, `m=21: 4>3`, `m=25 (5,9): 6>5`, `m=25 (2,3): 21>2`, `m=28 (2,5): 11>2`, `m=36 (5,11): 91>5`, `m=36 (2,5): 37>2`).
- **Sharp Boundary Discovery ($q = 5$):** At $q = 5$ ($m = 25, c_{\text{num}} = 11$), the pair $(r, e) = (12, 13)$ has $g = 11$, $D = 121$, $\Delta w = 11 < 12 = r$, proving the threshold $(g - q) r < q(e - 1) + 1$ is sharp.

### Theorem 3 (`PROVED`): Exact Coupled $m = 16$ $Z = 1$ $\Omega_\mu$-Shell + $P_{-3}$ + W25-02 Step 1/2 System
Working in exact $\mathbb{Q}(\sqrt{6})$ ($c_2 = \frac{6 - \sqrt{6}}{18}$, $c = \frac{10(3 - \sqrt{6})}{729}$, $\gamma_{-1} = 0$ by Theorem 1) with $P_7 = u_0 y^2 t^5 (1 + \sum_{k=1}^4 a_k t^k)$, $P_2 = u_0^2 y t (c_2 + \sum_{k=1}^8 b_k t^k)$, and $P_{-3} = u_0^3 (d_0 + d_1 t + \dots)$ capped by $\alpha + \beta \le 48$:
1. **$t^1$ & $t^2$ Shells ($w = -4, -9$):** Uniquely force $(a_1, b_1) = (-1, -2 c_2)$ and $(a_2, b_2) = (-1, -c_2)$. Because $a_2 = -1 \ne 0$, this **instantly kills W25-02's truncated 4-weight $P_{-3}$ ansatz** (which truncated $P_7$ at $t^6$, forcing $a_2 = 0$).
2. **$t^3$ Shell ($P_{-3}$ Pole Injection at $w = -4$):** The $t^{-1}$ pole $\frac{4}{9} d_0 t^{-1}$ injected by $P_{-3}$ into $P^{4/3}\big|_{w=-4}$ couples linearly with $(a_3, b_3)$:
   $$a_3 = -3 + \frac{27}{5}(6 + \sqrt{6}) d_0, \qquad b_3 = -\frac{4}{3} + \frac{2}{9}\sqrt{6} + 3(6 + \sqrt{6}) d_0.$$
3. **Step 1 ($w = -5$ ODE) & Step 2 ($w = -10$ ODE) Coupling:**
   - Step 1 compatibility forces $3 a_4 - 4 a_3 = 8$. Under the strict top-homogeneous cap $\alpha + \beta \le 47$ for $w < 12$ ($a_4 = 0$), this uniquely forces $a_3 = -2$ and $d_0 = \frac{6 - \sqrt{6}}{162} = \frac{c_2}{9} \ne 0$. Under $\alpha + \beta \le 48$, $a_4 = -\frac{4}{3} + \frac{36}{5}(6 + \sqrt{6}) d_0$.
   - Step 2 ($w = -10$) residue at $Z = \infty$ equals:
     $$\operatorname{Res}_{Z=\infty}(\text{Step 2}) = \frac{35}{4608} b_4 - \frac{35}{6144} b_5 + \frac{455}{98304} b_6 - \frac{1547}{393216} b_7 + \frac{10829}{3145728} b_8 - \frac{2457(7 + 2\sqrt{6})}{262144} d_0^2 - \frac{8659(6 + \sqrt{6})}{262144} d_0 - \frac{35945}{14155776} = 0,$$
     which is linearly absorbed by $(b_4, \dots, b_8)$ at $Z = 1$ alone (whereas Theorem 1 kills the entire congruence lattice at $Z = 0$).

---

## 3. Razor-Sharp Lift-Obstruction Diagnosis (`OPEN` for Unconstrained $P \in \mathbb{C}[u_0, y]$)

Why does simultaneous $Z = 0 \leftrightarrow Z = 1$ finite-degree truncation ($\alpha + \beta \le 48$) NOT yet unconditionally eliminate an **unconstrained** polynomial $P \in \mathbb{C}[u_0, y]$ at $m = 16$?

By Theorem 1, any surviving polynomial Keller pair at $m = 16$ **must** activate off-congruence weights $w \not\equiv 12 \pmod 5$. Exact symbolic computation exposes the exact surviving off-congruence channel:
1. **At $Z = 1$ ($\Omega_\mu$-shell pole matrices for $\Delta\sigma \in \{1, 2, 3, 4\}$):**
   - $\Delta\sigma = 1$ ($w_P \in \{8, 3\}$, poles $w_Q \in \{-3, -8\}$): $2 \times 2$ homogeneous matrix with $\det M_1 = \frac{5(2 - \sqrt{6})}{26244} \ne 0$, forcing the leading shell $(a_{8,6}, a_{3,2}) = (0, 0)$ (sub-leading $t^7..t^9$ in $P_8$ and $t^3..t^9$ in $P_3$ survive).
   - $\Delta\sigma = 2$ ($w_P \in \{9, 4\} + \gamma_2 P^{2/3}$, poles $w_Q \in \{-2, -7\}$): $2 \times 3$ matrix of rank 2 (1 free parameter $\gamma_2$).
   - $\Delta\sigma = 3$ ($w_P \in \{10, 5, 0\} + \gamma_1 P^{1/3}$, poles $w_Q \in \{-1, -6\}$): $2 \times 4$ matrix (2 free parameters, including $\gamma_1$).
   - $\Delta\sigma = 4$ ($w_P \in \{6, 1\}$, $w_P = 11$ locked out by Newton polygon, pole $w_Q = -5$): $1 \times 2$ matrix (1 free parameter).
2. **At $Z = 0$ ($u_0 = 0$ and $u_0^1$ polynomiality):**
   Even when $P(0, y) = -y^3$ ($p_2 = p_1 = p_0 = 0 \implies \gamma_{-1} = 0$), writing $P_{u_0}(0, y) = q_2 y^2 + q_1 y + q_0$ yields:
   $$[Q_{u_0}(0, y)]_{y^{-1}} = \frac{1}{3}(\gamma_1 q_1 - 2 \gamma_2 q_0) = 0, \qquad [Q_{u_0}(0, y)]_{y^{-2}} = \frac{1}{3}\gamma_1 q_0 = -\frac{c}{3} \ne 0.$$
   Thus $\gamma_1 P^{1/3}$ ($\Delta\sigma_Q = 3$) paired with $P_{-1} = u_0 F_{-1}(Z)$ ($\Delta\sigma_P = 7$, $F_{-1}(0) = q_0 \ne 0$, 10 free coefficients under $\alpha + \beta \le 48$) cleanly bridges $Z = 0$ and $Z = 1$.
3. **Exact Next Mechanism Required:** Closing full unconstrained $P \in \mathbb{C}[u_0, y]$ at $m = 16$ requires either (a) coupling the off-congruence $(\gamma_1 P^{1/3}, P_{-1})$ channel with **global $y = 0$ / $u_0$-adic / higher-$u_0^k$ ($k \ge 2$) finite-degree truncation** across all $w \in [-48, 12]$, or (b) an **orthogonal global topological / genus / Belyi-degree obstruction** on the affine curve $P = 0$.

---

## 4. Mandatory 4-Way Control-System Sanity Tests (ZERO False Contradictions!)

| Control System | Expected | Exact SymPy Result (`verify_w26_wallA1_global_trunc.py`) | Exact Mechanism of Separation |
| :--- | :---: | :---: | :--- |
| **(i) Alpöge 3D Unimodular Control ($m \in \{16, 21, 25, 28, 36\}$)** | **PASS** | $\det J(x^{3m}+y, x^{4m}+z, x) \equiv 1$ | Dim $3 > 2$ has 2D centralizer, escaping 1D ODE & $Z = 0$ evaluation. |
| **(ii) Char-$p$ Frobenius ($p \in \{2, 3, 5, 7\}$)** | **PASS** | $\det J \equiv 1 \pmod p$ survives; mod $p = 2 \mid q_1 = 4$, $m = 16$ ODE collapses algebraically to $\chi(Z) = 1/(Z-1)^2$. | $p \mid q_1$ or $p \mid r$ degenerates the $w$-weighted derivative / $1/r$ factor. |
| **(iii) Laurent $\mathrm{CE}_2$ ($\mathbb{C}[u_0^{\pm 1}, y^{\pm 1}]$)** | **PASS** | $[U_L + V_L, (U_L + V_L)^2 + V_L] = 1$ ($V_L = \frac{1}{3} u_0^{-3}$) and $[-3 u_0^{10} y^2 + u_0^{-2}, u_0^{15} y^3 - \frac{1}{2} u_0^3 y] = 1$. | Negative exponents ($\alpha < 0, \beta < 0$) legally absorb $y^{-1}, y^{-2}$ poles, escaping Theorem 1's polynomiality hypothesis. |
| **(iv) Valid Char-0 Tame Keller Towers ($r \mid e$, $m \in \{16, 21, 25, 28, 36\}$)** | **PASS** | $g = y + x^m, P = g^3 + x, Q = P^2 + g \implies \det J \equiv 1$ | $\gcd(r, e) = 3 \ne 1$ escapes Obstruction I-C's coprimality hypothesis (ZERO false kills). |
