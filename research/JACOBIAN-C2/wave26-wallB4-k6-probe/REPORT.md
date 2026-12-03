# Wave 26 Track W26-08 — Core Wall B4 Adversarial Extremal-Anatomy Probe ($V = x^2 y, k = 6$) & Wave 25 16-File Lean 4.36.0 CI Telemetry

**Date:** 2026-12-03  
**Track:** W26-08 (Core Wall B4 — Minimal Open Witness $V = x^2 y$, $k = 6$)  
**Epistemic Summary:**
- **PROVED (Algebraic & Exact SymPy + Lean 4.36.0-formatted, pending CI kernel run):**
  1. Single-side diagonal obstruction: any Newton polygon $P \subset [0, 2k] \times [0, k]$ supported entirely on or below $y = x/2$ (or entirely on or above $y = x/2$) cannot support a char-0 Keller pair $J(f, g) = c \neq 0$.
  2. Strict positivity of mixed-sign corner Jacobian $w$-degree shifts $\Delta_{\text{NW}} > 0$ and $\Delta_{\text{SE}} > 0$ for all $k \ge 1, r, e \ge 2$, forcing $J(f_w, g_w) = 0$ and $f_w = \alpha h_w^r, g_w = \beta h_w^e$ on both corner-incident edges.
  3. **Exact Algebraic Invariant Separating $k \le 5$ from $k = 6$:** Any proper-power edge-bifurcation index $m_1$ on an axis-hitting NW edge and $m_2$ on an axis-hitting SE edge must satisfy $m_1 \mid k$ and $m_2 \mid k$. Consequently, independent coprime proper-power bifurcation channels ($m_1 \ge 2, m_2 \ge 2, \gcd(m_1, m_2) = 1$) exist **if and only if $\omega(k) \ge 2$** (at least two distinct prime factors dividing $k$). For all $1 \le k \le 5$, $\omega(k) \le 1$ (zero surviving polygons); **$k = 6 = 2 \cdot 3$ is the unique minimal threshold** (11 surviving axis-hitting quadrilaterals, minimal Pick area $2 \cdot \operatorname{Area}(Q_1) = 42$).
  4. Pure 4-vertex + linear sparse polynomials on the minimal $k = 6$ witness $Q_1$ at $(r, e) = (2, 3)$ are **impossible** (exact SymPy Gröbner basis = `[1]` under Rabinowitsch non-degeneracy $z \cdot a_1 a_2 \lambda = 1$).
- **OPEN (Honest Wall B4 Diagnosis):**
  - On the minimal-area $k = 6$ surviving quadrilateral $Q_1$ ($V_{\text{NW}} = (0, 2)$, $V_{\text{SE}} = (3, 0)$, $Q = (12, 6)$), **both local mixed-sign proper-power bifurcation channels** ($u_1 = y(x^3 y + \alpha)^2$ with $m_1 = 2, \delta_{\text{NW}} = 3$ and $u_2 = x(x^3 y^2 + \beta)$ with $m_2 = 3, \delta_{\text{SE}} = 2$) AND the **first-order interior corner Jacobian** ($2(p_1 + p_2) - (q_1 + q_2) = 0$) are **locally algebraically consistent**. Thus local corner/edge mixed-sign compatibility does **not** close Wall B at $k = 6$; closing $k = 6$ globally requires a genuinely global (deep-interior / genus / global approximate-root / Abhyankar-Moh-Heitmann higher-order) obstruction beyond the first mixed-sign edge layer.

---

## PART A — Adversarial Extremal-Anatomy & Exact Boundary Probe ($V = x^2 y, k = 6$)

### 1. Target Locus & Obstruction Filter
We target the minimal open Core Wall B locus:
- Primitive top form $V = x^a y^b = x^2 y$ ($a = 2, b = 1$, $\deg V = 3$).
- Reduced Newton polygon $P \subset R_k = [0, 2k] \times [0, k]$ with top-right vertex $Q = (2k, k)$.
- Scaled Keller pair $(f, g) \in \mathbb{C}[x, y]^2$ with $f_{\text{top}} = (x^2 y)^{kr}$, $g_{\text{top}} = (x^2 y)^{ke}$, coprime $2 \le r < e$, $\gcd(\deg f, \deg g) = 3k$.
- At $k = 6$: $d = 3k = 18 = 2 \cdot 3^2$, escaping:
  - **Abhyankar-Moh (1975)**: $d > 1$, $\deg f \nmid \deg g$, $\ge 2$ points at infinity ($a, b \ge 1$).
  - **Nagata (1988) / Appelgate-Onishi (1985)**: $d = 18$ is neither prime $p$, nor $2p$, nor $\le 8$ ($\Omega(d) = 3, \omega(d) = 2$).
  - **Heitmann (1990) $k \le 5$**: $d = 3k \le 15 \iff k \le 5$; $k = 6$ gives $d = 18 > 15$.
  - **Moh (1983) $\deg \le 100$**: Minimal coprime $(r, e) = (2, 3)$ gives degrees $(36, 54)$ (reduced $k = 6$ probe scale; closed globally by Moh), while the identical reduced polygon $P \subset [0, 12] \times [0, 6]$ at $(r, e) = (6, 7)$ gives degrees $(108, 126) > 100$, escaping Moh.
  - **W18-B1 (Single-side / tame-reducible edge obstructions)**: Excludes polygons on one side of $y = x/2$, horizontal top edges ($y_1 = k$), vertical right edges ($x_2 = 2k$), and unit-tower / single-factor reductions.

### 2. Exact Algebraic Invariant Separating $k \le 5$ from $k = 6$
Consider an axis-hitting quadrilateral $P = \operatorname{conv}\{(0,0), V_{\text{SE}} = (x_2, 0), Q = (2k, k), V_{\text{NW}} = (0, y_1)\}$ with $1 \le y_1 < k$ and $1 \le x_2 < 2k$:
- **NW edge** $E_{\text{NW}}$ from $(0, y_1)$ to $(2k, k)$: step vector $(q_1, p_1)$, lattice length $L_1 = \gcd(2k, k - y_1)$, outward normal $w_{\text{NW}} = (-p_1, q_1)$, $w$-degree $d_{w_{\text{NW}}}(P) = (q_1 - 2 p_1) k > 0$.
- **SE edge** $E_{\text{SE}}$ from $(x_2, 0)$ to $(2k, k)$: step vector $(q_2, p_2)$, lattice length $L_2 = \gcd(2k - x_2, k)$, outward normal $w_{\text{SE}} = (p_2, -q_2)$, $w$-degree $d_{w_{\text{SE}}}(P) = (2 p_2 - q_2) k > 0$.

On each edge $E$, the subleading Jacobian equation at $w$-degree drop $\delta \ge 1$ is
$$J\!\left(h_w, \, r h_w^{r-1} g_\delta - e h_w^{e-1} f_\delta\right) = 0.$$
In $\operatorname{char} 0$:
- If $h_w$ is **primitive** (e.g., $\operatorname{Res}_T(\Phi, \Phi') \neq 0$), then $r g_\delta = e f_\delta h_w^{e-r}$ for all $1 \le \delta < d_w(h)$ — locking $(f, g)$ to a single approximate-root tower all the way down to drop $d_w(h)$.
- An earlier bifurcation at $\delta = d_w(h)/m < d_w(h)$ requires $h_w = u^m$ to be a **proper $m$-th power** ($m \ge 2$, forcing $\operatorname{Res}_T(\Phi, \Phi') = 0$ when $m \mid L$).
- **Divisibility Law (PROVED):** $m_1 \mid y_1$ and $m_1 \mid L_1$ with $y_1 + L_1 p_1 = k \implies m_1 \mid k$; similarly $m_2 \mid L_2$ with $L_2 p_2 = k \implies m_2 \mid k$.
- **Exact Separator ($k \le 5$ vs. $k = 6$):** Independent coprime proper-power bifurcation channels ($m_1 \ge 2, m_2 \ge 2, \gcd(m_1, m_2) = 1$) require $m_1 m_2 \mid k$, i.e. **$\omega(k) \ge 2$**.

| $k$ | $d = 3k$ | $\omega(k)$ | $\Omega(d)$ | Axis-Hitting Quads | Coprime $(L_1, L_2 \ge 2)$ | Coprime Proper-Power Bifurcations $(m_1, m_2)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 0 | 1 | 0 | 0 | **0** |
| 2 | 6 | 1 | 2 | 3 | 0 | **0** |
| 3 | 9 | 1 | 2 | 10 | 1 | **0** |
| 4 | 12 | 1 | 3 | 21 | 0 | **0** |
| 5 | 15 | 1 | 2 | 36 | 2 | **0** |
| **6** | **18** | **2** | **3** | **55** | **8** | **11** |
| 7 | 21 | 1 | 2 | 78 | 3 | **0** |
| 8 | 24 | 1 | 4 | 105 | 0 | **0** |

### 3. Complete Enumeration of All 11 Minimal Surviving $k = 6$ Quadrilaterals (Sorted by $2 \cdot \operatorname{Area}$)
| ID | $V_{\text{NW}}$ | NW $(p_1/q_1, L_1, m_{1,\max}, d_{w_{\text{NW}}})$ | $V_{\text{SE}}$ | SE $(p_2/q_2, L_2, m_{2,\max}, d_{w_{\text{SE}}})$ | $2\cdot\text{Area}$ | $\det$ | $(m_1, m_2)$ |
|---|---|---|---|---|---:|---:|---|
| **Q1** | $(0,2)$ | $(1/3, 4, 2, 6)$ | $(3,0)$ | $(2/3, 3, 3, 6)$ | **42** | **3** | $(2, 3)$ |
| **Q2** | $(0,3)$ | $(1/4, 3, 3, 12)$ | $(2,0)$ | $(3/5, 2, 2, 6)$ | **48** | **7** | $(3, 2)$ |
| Q3 | $(0,2)$ | $(1/3, 4, 2, 6)$ | $(6,0)$ | $(1/1, 6, 6, 6)$ | 60 | 2 | $(2, 3)$ |
| Q4 | $(0,3)$ | $(1/4, 3, 3, 12)$ | $(4,0)$ | $(3/4, 2, 2, 12)$ | 60 | 8 | $(3, 2)$ |
| Q5 | $(0,4)$ | $(1/6, 2, 2, 24)$ | $(3,0)$ | $(2/3, 3, 3, 6)$ | 66 | 9 | $(2, 3)$ |
| Q6 | $(0,3)$ | $(1/4, 3, 3, 12)$ | $(6,0)$ | $(1/1, 6, 6, 6)$ | 72 | 3 | $(3, 2)$ |
| Q7 | $(0,2)$ | $(1/3, 4, 2, 6)$ | $(9,0)$ | $(2/1, 3, 3, 18)$ | 78 | 5 | $(2, 3)$ |
| Q8 | $(0,4)$ | $(1/6, 2, 2, 24)$ | $(6,0)$ | $(1/1, 6, 6, 6)$ | 84 | 5 | $(2, 3)$ |
| Q9 | $(0,3)$ | $(1/4, 3, 3, 12)$ | $(8,0)$ | $(3/2, 2, 2, 24)$ | 84 | 10 | $(3, 2)$ |
| Q10 | $(0,3)$ | $(1/4, 3, 3, 12)$ | $(10,0)$ | $(3/1, 2, 2, 30)$ | 96 | 11 | $(3, 2)$ |
| Q11 | $(0,4)$ | $(1/6, 2, 2, 24)$ | $(9,0)$ | $(2/1, 3, 3, 18)$ | 102 | 11 | $(2, 3)$ |

### 4. Exact Gröbner, Resultant & Mixed-Sign Edge Compatibility Results (SymPy 1.13.3, Zero Floats)
1. **Pure 4-Vertex + Linear Sparse Model on $Q_1$ ($k = 6, r = 2, e = 3$):**  
   $f = x^{24} y^{12} + a_1 x^6 + a_2 y^4 + u_1 x + u_2 y$, $g = x^{36} y^{18} + b_1 x^9 + b_2 y^6 + v_1 x + v_2 y$.  
   With Rabinowitsch constraint $z \cdot a_1 a_2 \lambda - 1 = 0$, the exact `grevlex` Gröbner basis of $J(f, g) - \lambda = 0$ is **`[1]`** $\implies$ **PROVED IMPOSSIBLE** (intermediate edge/interior terms are strictly forced).
2. **Exact Edge Resultant $\operatorname{Res}_T(\Phi, \Phi')$:**  
   Generic degree-3 edge $\Phi(T) = T^3 + s_1 T^2 + s_2 T + s_3$ has $\operatorname{Res}_T(\Phi, \Phi') \neq 0$ (primitive, locking subleading layers), whereas proper-power edge $(T + c)^3$ has $\operatorname{Res}_T(\Phi, \Phi') = 0$ identically, opening the $\delta = d_w(h)/3$ bifurcation channel.
3. **Exact Mixed-Sign Corner Compatibility on $Q_1$ vs. $Q_2$:**  
   General symbolic corner interior Jacobian coefficient:
   $$-k \bigl(2(p_1 + p_2) - (q_1 + q_2)\bigr)\bigl(-a_1 b_1 e r (e - r) - c_f e + c_g r\bigr).$$
   - On **$Q_1$** ($p_1/q_1 = 1/3, p_2/q_2 = 2/3$): $2(p_1 + p_2) - (q_1 + q_2) = 0$, so the first interior corner monomial $M_1 = Q - (6, 3)$ lies **on the diagonal $y = x/2$** and the corner Jacobian vanishes identically ($-162 + 162 = 0$).
   - On **$Q_2$** ($p_1/q_1 = 1/4, p_2/q_2 = 3/5$): $2(p_1 + p_2) - (q_1 + q_2) = -1 \neq 0$, locking $2 c_g - 3 c_f = 6 a_1 b_1$.
   - On **$Q_1$**, both local bifurcation channels $u_1 = y(x^3 y + \alpha)^2$ ($J(u_1^4, u_1^5) = 0$) and $u_2 = x(x^3 y^2 + \beta)$ ($J(u_2^6, u_2^8) = 0$) are **locally consistent**.

### 5. Mandatory 4-Way Control-System Sanity Tests (All PASS, Exact SymPy)
| # | Control System | Exact Symbolic Witness | Result | Structural Separation Verified |
|---|---|---|---|---|
| 1 | **3D Non-Tame / Alpoge-3D class** | Nagata 3D automorphism $(x - 2yw - zw^2, \, y + zw, \, z)$, $w = xz + y^2$ | $\det J = 1$ (**PASS**) | Wild in 3D (Shestakov-Umirbaev); planar 2D $[0,2A]\times[0,A]$ argument does not falsely exclude 3D maps. |
| 2 | **Char-$p$ Frobenius** ($p \in \{2, 3, 5\}$) | $f = x + (x^2 y)^p$, $g = y + (x^2 y)^p$ | $J(f, g) \equiv 1 \pmod p$ (**PASS**) | Pure diagonal top form $V = x^2 y$ succeeds in $\operatorname{char} p$ because Weighted Euler Lemma fails; proves $\operatorname{char} 0$ is essential. |
| 3 | **Laurent $CE_2$** ($\mathbb{C}[x^{\pm 1}, y^{\pm 1}]$) | $f = x^2 y + x$, $g = x^{-1} + (x^2 y + x)^2$ | $J(f, g) = 1$ (**PASS**) | Has $V = x^2 y$ top form and $J = 1$, escaping strictly via negative exponent $x^{-1}$ outside $[0, 2A]\times[0, A]$. |
| 4 | **Valid Char-0 Tame Keller Tower** | 3-shear composition $(t_{3,x}, t_{3,y})$ of degrees $(4, 12)$ | $J(t_{3,x}, t_{3,y}) = 1$ (**PASS**) | $\deg f \mid \deg g$ ($4 \mid 12$) and single point at infinity; cleanly separated from Wall B non-tame locus. |

### 6. Pure Lean 4.36.0 Formalization (`JC2WallB4K6ProbeW26.lean`)
Written in pure `Init`-only Lean 4.36.0 (zero imports, zero `sorry`, zero custom axioms, warning-free design under `-DwarningAsError=true`; avoids `Int.lt_or_ge`, `push_neg`, `if_pos`, and unused variables). **Note:** Local VM has no `lean` binary and CI is not triggered per Hard CI Rule, so Lean kernel verification is pending the next unified CI run.

**Theorem List (11 public theorems + 1 private helper):**
1. `nw_edge_jac_shift_pos`
2. `se_edge_jac_shift_pos`
3. `nw_proper_power_divides_k`
4. `se_proper_power_divides_k`
5. `no_coprime_proper_power_divisors_le_five`
6. `k6_admits_coprime_proper_power_divisors`
7. `k6_minimal_witness_Q1_anatomy`
8. `diagonal_below_blocks_constant_jac`
9. `corner_interior_Q1_vanishes`
10. `corner_interior_Q2_locking`
11. `heitmann_k_threshold_separation`

---

## PART B — Wave 25 16-File Unified Lean 4.36.0 CI Telemetry (Read-Only Snapshot)

- **Repository:** `davidlueng986-alt/math-open-to-closed-compute`
- **Workflow:** `.github/workflows/wave25-unified-lean-audit-20261203.yml` ("Wave 25 Unified Lean 4.36.0 Audit (7 New W25 + 9 Repaired W23-W24)")
- **Branch / Commit:** `ci/wave25-unified-lean-audit-20261203` / `6e1bec1b0007c59ad4c03fc863bddb9fea27fe71`
- **Run ID / Job ID:** Run `47081872911` / Job `144167614395` (`unified-lean-audit`)
- **Status / Conclusion:** `completed` / **`failure`** (2026-12-03T10:01:25Z – 10:03:43Z)
- **Container & Lean Binary:** `ghcr.io/davidlueng986-alt/math-compute-lean:sha-a8ed7fee0a7647cdc0cd1873e18a4499c336107a` — `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Exact Failure Root Cause (Workflow Shell Bug — NOT a Lean Compilation Error):**
  - The step `Run non-aborting Lean 4.36.0 audit across all 16 files` omitted `shell: bash` inside the container, causing GitHub Actions to run it with **`shell: sh -e {0}`** (POSIX `dash`).
  - Immediately after `lean --version`, line 5 declared a Bash array `FILES=( ... )`, which crashed `/bin/sh` with:
    `/__w/_temp/673c7cd6-8fe4-4404-8971-11af5afae65f.sh: 5: Syntax error: "(" unexpected`
    `Process completed with exit code 2.`
- **Per-File PASS/FAIL Summary:** **0 / 16 executed (0 PASS, 0 FAIL, 16 UNAUDITED)** — none of the 16 Lean files (7 new Wave 25 + 9 repaired Wave 23–24) were compiled before `sh` exited.
- **Recommended One-Line Fix (Not Triggered per Hard CI Rule):** Add `shell: bash` to the audit step in `wave25-unified-lean-audit-20261203.yml` (or use POSIX-compatible newline-delimited iteration instead of a Bash array).
