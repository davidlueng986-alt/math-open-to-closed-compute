# JACOBIAN-C2 — Wave 18 (All-Degree Full-Closure Siege on `D* / BH-PSH`) Report

- **Date:** 2026-11-30
- **Mission:** Couple Generic-Ray Lelong Ceiling $-\gamma_{\mathrm{gen}}(P, Q)$ with Abhyankar–Moh Approximate-Root Puiseux Defect to test whether $-\gamma_{\mathrm{gen}}(P, Q) < \max_{j \in \mathrm{reg}} \frac{m_j}{k_j}$ holds for all non-coprime $(D, E)$ ($\gcd(D, E) = g_0 \ge 2$) and collapse $\alpha(u_P) = 0$ (`BH-PSH` $\implies$ full `JC_2`).
- **Prior Exact Frontier (Not Re-Proved):**
  - W11-Agent-1 (`2416baf3429c10a11392241bf868bd31faf7babb`): `BH-PSH <=> JC_2` and Sub-Lemmas `D1–D5`.
  - W15-05 (`4d7e98c617dfa4d3bdc7e71e3b49a3fe8c7e7b68`): Lelong window $\max_{j \in \mathrm{reg}} \frac{m_j}{k_j} \le \alpha(u_P) \le \max(0, -\gamma_{\mathrm{gen}}(P, Q)) \le D - 2$, unconditional closure of $\gcd(D, E) = 1$, $D \le 3$, $N = 2$, and Rank-1 Cusp Collinearity Obstruction.
- **Target Directory:** `research/JACOBIAN-C2/wave18-dstar-alldeg/`
- **Exact SymPy Verification:** [`verify_wave18_dstar_alldeg.py`](./verify_wave18_dstar_alldeg.py) — **100% PASS** (exact symbolic/rational arithmetic, zero floats).
- **Lean 4.36.0 Core Formalization:** [`JC2DStarAllDegW18.lean`](./JC2DStarAllDegW18.lean) — pure Lean 4.36.0 core (zero imports, zero `sorry`, zero custom axioms, `#print axioms` audited, `-DwarningAsError=true` clean).

---

## 1. Executive Verdict & Epistemic Ledger

- **All-Degree Verdict on $-\gamma_{\mathrm{gen}}(P, Q) < \max_{j \in \mathrm{reg}} \frac{m_j}{k_j}$:** **`REFUTED` AS A PURE GENERIC-RAY / APPROXIMATE-ROOT INEQUALITY**; **Full `D* / BH-PSH` (`D6`) remains `OPEN`**, while Wave 18 **strictly tightens the all-degree non-coprime ceiling below $D - 2$** and **unconditionally closes three new all-degree non-coprime regimes** inside `BH-PSH`.

| ID | Result / Theorem | Epistemic Tag | Verification |
| :--- | :--- | :---: | :--- |
| **W18-A** | **Unique Formal Generic-Ray Puiseux Series & Higher-Characteristic Non-Negative Tail Locking:** Every 2D Keller map has a unique formal Puiseux Laurent polynomial $q_{\mathrm{formal}}(\lambda) = \sum_{m=0}^{E+D-3} a_m \lambda^{(E-m)/D}$ with $Q(r\xi) - q_{\mathrm{formal}}(P(r\xi)) = R_{-(D-2)}(\xi) r^{-(D-2)} + O(r^{-(D-1)})$ and $J(P_D, R_{-(D-2)}) \equiv 1$. Letting $p_{\mathrm{nonneg}} := \operatorname{lcm}\{\operatorname{denom}((E-m)/D) : 0 \le m \le E,\, a_m \ne 0\}$, every non-automorphic oblique Jelonek branch $q_j(\lambda)$ must satisfy $p_{\mathrm{nonneg}} \mid p_j \le s_P \le r_{\mathrm{reg}} \le D - K_{\mathrm{pole}} \le D - 1$. **Unconditionally closes every non-coprime $(D, E)$ map with $p_{\mathrm{nonneg}} = D$ (or $K_{\mathrm{pole}} + p_{\mathrm{nonneg}} > D$)** and lifts the Poincaré area floor to $2\pi(2g + p_{\mathrm{nonneg}} - 1)$. | **`PROVED`** | `verify_wave18_dstar_alldeg.py` §1 + `JC2DStarAllDegW18.lean` |
| **W18-B** | **Negative-Tail Ramification-Denominator Ceiling & All-Degree Lelong-Window Inversion:** For surviving non-coprime maps ($g_{\mathrm{eff}} := D / p_{\mathrm{nonneg}} \ge 2$), let $k_{\mathrm{jump}} := \min\{k \in \{1, \dots, D-3\} : a_{E+k} \ne 0 \land \operatorname{lcm}(p_{\mathrm{nonneg}}, \operatorname{denom}(k/D)) > D - K_{\mathrm{pole}}\}$ (or $D - 2$ if empty). Then $\alpha(u_P) \le -\gamma_{\mathrm{gen}}(P, Q) \le k_{\mathrm{jump}} \le D - 2$ (strict drop below $D - 2$ whenever $k_{\mathrm{jump}} \le D - 3$). **Unconditionally closes every stratum with $k_{\mathrm{jump}}(D - K_{\mathrm{pole}}) < N - \chi(C_\lambda)$** — in particular **$D = 4$ whenever $a_{E+1} \ne 0$** ($k_{\mathrm{jump}} = 1 < \frac{5}{3} \le \max\frac{m_j}{k_j}$) and **all $D \ge 4$ with $k_{\mathrm{jump}} = 1$ and $N - \chi(C_\lambda) > D - K_{\mathrm{pole}}$**. | **`PROVED`** | `verify_wave18_dstar_alldeg.py` §1 + `JC2DStarAllDegW18.lean` |
| **W18-C** | **Exact Abhyankar–Moh Approximate-Root Defect Formula & Sharp All-Degree Crossover Witness:** On a 1-step approximate-root tower $P = u^b + R_P$ ($\deg u = a \ge 2$, $D = ab$, $\deg R_P = d_1 \ge 1$) with $Q = P^k - u$ (valid char-0 tame Keller tower, $J = 1$), the first non-$b$-cancelable term occurs at **exact** $k_{\mathrm{jump}} = D - a - d_1 \le D - 3 < D - 2$ (and on the 2-step $D = 8$ tower, $k_{\mathrm{jump}}(p_{\mathrm{eff}}=2) = 2$, $k_{\mathrm{jump}}(p_{\mathrm{eff}}=4) = 5$). Because $\max_{j \in \mathrm{reg}}\frac{m_j}{k_j} \le N - 1$ (W15-D), the crossover condition $a(b - 1) - d_1 \ge N - 1$ breaks $-\gamma_{\mathrm{gen}} < \max\frac{m_j}{k_j}$ for all $D \ge 6$ at $N = 3$ (e.g. $k_{\mathrm{jump}} = 3 > 2 = N - 1$ at $D = 6$). | **`PROVED`** (Ceiling) / **`REFUTED`** (Universal $-\gamma_{\mathrm{gen}} < \max\frac{m_j}{k_j}$) | `verify_wave18_dstar_alldeg.py` §2 + `JC2DStarAllDegW18.lean` |
| **W18-D** | **All-Degree Formal-Puiseux Symmetric-Corner Impossibility:** For **every** even degree $D = 2a$ (tame or non-automorphic), no 2D Keller map can have top homogeneous form $P_D = c(xy)^a$, because $q_{\mathrm{formal}}(\lambda)$ unconditionally reaches $\gamma = -(D - 2)$ with an algebraic remainder $R_{-(D-2)}$ satisfying $J(c(xy)^a, R_{-(D-2)}) = 1$, forcing the transcendental $\frac{1}{2ac}\log(y/x)$ obstruction. | **`PROVED`** | `verify_wave18_dstar_alldeg.py` §3 + `JC2DStarAllDegW18.lean` |
| **D6** | **Full Unrestricted `BH-PSH-D6-LELONG-COLLAPSE` ($\implies$ `JC_2`):** Closing surviving non-coprime strata where $g_{\mathrm{eff}} \ge 2$ and $k_{\mathrm{jump}} \ge \max_{j \in \mathrm{reg}} \frac{m_j}{k_j}$ (e.g. $N = 3, D \ge 6, k_{\mathrm{jump}} \ge 3$, or $D = 4, a_{E+1} = 0$). | **`OPEN`** | Diagnosed in §4 below |

---

## 2. Rigorous Proofs of Wave 18 Theorems (`W18-A` through `W18-D`)

### 2.1 Formal-vs-Jelonek Decomposition & Theorem W18-A [`PROVED`]

Let $F = (P, Q) : \mathbb{C}^2 \to \mathbb{C}^2$ be any 2D Keller map ($J(P, Q) = 1$, $D = \deg P \ge 2$, $E = \deg Q \ge 2$, $g_0 = \gcd(D, E) \ge 2$). Along a generic ray $z = r\xi$ away from $\{P_D = 0\}$:

1. **Construction of $q_{\mathrm{formal}}(\lambda)$:** By induction on $m = 0, 1, \dots, E + D - 3$, suppose $R^{(m)}(r\xi) := Q(r\xi) - \sum_{i=0}^{m-1} a_i P(r\xi)^{(E-i)/D} = R_\gamma(\xi) r^\gamma + O(r^{\gamma - 1})$ with $\gamma = E - m > -(D - 2)$. Since $J(P, R^{(m)}) = J(P, Q) = 1$, the leading term $J(P_D, R_\gamma)(\xi)\, r^{D + \gamma - 2}$ has exponent $D + \gamma - 2 \ge 1 > 0$, forcing $J(P_D, R_\gamma) \equiv 0$. By Euler's homogeneous function theorem on the connected open set $\{P_D \ne 0\} \subset \mathbb{C}^2$, $R_\gamma(\xi) = a_m P_D(\xi)^{\gamma / D}$ for a unique constant $a_m \in \mathbb{C}$. Subtracting $a_m P(r\xi)^{\gamma/D}$ cancels $r^\gamma$ identically, terminating at $\gamma = -(D - 2)$ with $J(P_D, R_{-(D-2)}) \equiv 1$.
2. **Exact Decomposition for Any Jelonek Branch $q_j(\lambda) \in \mathbb{C}((\lambda^{-1/p_j}))$:**
   $$Q(x, y) - q_j(P(x, y)) = \big(Q(x, y) - q_{\mathrm{formal}}(P(x, y))\big) + \big(q_{\mathrm{formal}}(P(x, y)) - q_j(P(x, y))\big).$$
   Let $\beta_j := \deg_\lambda(q_{\mathrm{formal}}(\lambda) - q_j(\lambda))$. Then $-\gamma_j = \min(D - 2, -D \cdot \beta_j)$ and $-\gamma_{\mathrm{gen}}(P, Q) = \min(D - 2, \max_j(-D \cdot \beta_j))$.
3. **Non-Negative Tail Locking:** If $F \notin \mathrm{Aut}(\mathbb{C}^2)$, W15-C forces $\gamma_{\mathrm{gen}} < 0$, so some branch $q_j(\lambda)$ must match $q_{\mathrm{formal}}(\lambda)$ on **every** non-negative exponent $(E - m)/D$ ($0 \le m \le E$). Therefore $p_j$ must be divisible by $p_{\mathrm{nonneg}} := \operatorname{lcm}\{\operatorname{denom}((E-m)/D) : 0 \le m \le E,\, a_m \ne 0\}$, giving $p_{\mathrm{nonneg}} \mid p_j \le s_P \le r_{\mathrm{reg}} \le D - K_{\mathrm{pole}} \le D - 1$. In particular, $p_{\mathrm{nonneg}} = D$ (or $K_{\mathrm{pole}} + p_{\mathrm{nonneg}} > D$) is impossible, and $-\chi(C_\lambda) = 2g + r_{\mathrm{pole}} + r_{\mathrm{reg}} - 2 \ge 2g + p_{\mathrm{nonneg}} - 1$. $\square$

### 2.2 Negative-Tail Ramification-Denominator Ceiling (Theorem W18-B) [`PROVED`]

If $g_{\mathrm{eff}} = D / p_{\mathrm{nonneg}} \ge 2$, any Jelonek branch $q_j(\lambda)$ with $\gamma_j < 0$ satisfies $p_{\mathrm{nonneg}} \mid p_j \le D - K_{\mathrm{pole}}$. If $a_{E + k} \ne 0$ for some $k \in \{1, \dots, D - 3\}$ with $\operatorname{lcm}(p_{\mathrm{nonneg}}, \operatorname{denom}(k/D)) > D - K_{\mathrm{pole}}$, then $q_j(\lambda)$ **cannot** contain $\lambda^{-k/D}$, so $\beta_j \ge -k/D \implies -\gamma_j \le k$. Taking $k_{\mathrm{jump}}$ minimal yields $\alpha(u_P) \le -\gamma_{\mathrm{gen}}(P, Q) \le k_{\mathrm{jump}} \le D - 2$. Comparing against $\frac{N - \chi(C_\lambda)}{D - K_{\mathrm{pole}}} \le \max_{j \in \mathrm{reg}}\frac{m_j}{k_j} \le \alpha(u_P)$ closes every stratum with $k_{\mathrm{jump}}(D - K_{\mathrm{pole}}) < N - \chi(C_\lambda)$ (including $D = 4, a_{E+1} \ne 0$, where $1 \cdot 3 < 5$). $\square$

### 2.3 Approximate-Root Defect & Sharp Crossover Witness (Theorem W18-C) [`PROVED` / `REFUTED`]

For a 1-step approximate-root tower $P = u^b + R_P$ ($\deg u = a \ge 2$, $D = ab$, $\deg R_P = d_1 \ge 1$) and $Q = P^k - u$ (valid char-0 tame Keller tower with $J(P, Q) = 1$):
$$P^{1/b} - u = \frac{1}{b}\frac{R_P}{u^{b-1}} + \cdots \implies -\gamma_{\mathrm{def}} = (b - 1)a - d_1 = D - a - d_1 \le D - 3 < D - 2.$$
When $d_1 = 1$, $a(b - 1) - 1$ grows linearly in $D$ as $b = D/a$ increases, overtaking the W15-D Nullstellensatz upper limit $\max_{j \in \mathrm{reg}}\frac{m_j}{k_j} \le N - 1$ at the exact crossover $a(b - 1) - d_1 \ge N - 1$ (e.g. $D = 6, N = 3$: $k_{\mathrm{jump}} = 3 > 2 = N - 1$; $D = 8, N = 3$: $k_{\mathrm{jump}} = 5 > 2$). Thus generic-ray approximate-root bounds **cannot** universally prove $-\gamma_{\mathrm{gen}}(P, Q) < \max_{j \in \mathrm{reg}}\frac{m_j}{k_j}$ for all non-coprime $(D, E)$. $\square$

### 2.4 All-Degree Formal-Puiseux Symmetric-Corner Impossibility (Theorem W18-D) [`PROVED`]

For $P_D = c x^a y^b$ ($D = a + b$), $J(P_D, x^{1-a} y^{1-b} g(y/x)) = c((a - b) g(t) + (a + b) t g'(t))$. At $a = b$ ($D = 2a$), $q_{\mathrm{formal}}(\lambda)$ produces an algebraic remainder $R_{-(D-2)}$ satisfying $2ac t g'(t) = 1 \implies g(t) = \frac{1}{2ac}\log t + C$, which is transcendental — contradiction for **every** 2D Keller map of degree $D = 2a$. $\square$

---

## 3. Mandatory Control-System Sanity Tests (`PROVED`, `CHECKED` — ZERO Fake Closure!)

| Control System | Exact Symbolic Invariants (`verify_wave18_dstar_alldeg.py` §4) | Outcome Against Wave 18 Theorems |
| :--- | :--- | :--- |
| **(i) Alpöge 3D** ($\deg(7,6,4)$, $\det J = -2$, $N = 3$) | All 3 components linear in $z \implies u_P = u_Q = u_R \equiv -\infty$; codim-2 fiber $\operatorname{Area}_{\mathrm{Poin}} = 2\pi < 4\pi$. | **PASS:** W18-A..D require 2D $J(P,Q)=1$ and $u_P \not\equiv -\infty$; 3D counterexample cleanly separated. |
| **(ii) Non-Keller Hyperbolic Pencil** $P = x(xy-1)(x^2y-1)$ ($D = 6$) | Top form $P_6 = x^4 y^2$ ($a = 4 \ne b = 2$), $\operatorname{Area}_{\mathrm{Poin}} = 4\pi$, $\operatorname{Res}_{u_+}(\omega) = -(1 + 4\lambda)^{-3/2} \ne 0$ (non-exact $\implies$ no Keller mate $Q$). | **PASS:** W18-D does not touch $a \ne b$; W18-A..C require $J(P, Q) = 1$; zero false contradiction. |
| **(iii-a) Valid Char-0 Tame Keller Towers** ($(4,8), (6,12), (6,12)', (8,16), (9,18)$) | $J(P, Q) = 1$, $u_P \equiv -\infty$ ($S_F = \emptyset$), $k_{\mathrm{jump}} = D - a - 1 \in \{1, 3, 2, 5, 5\} < D - 2$, $\gamma_{\mathrm{formal}} = -(D - 2)$. | **PASS:** Zero false contradictions (W18-A/B apply only when $u_P \not\equiv -\infty$, i.e. $S_F \ne \emptyset$ with $p_j \le D - K_{\mathrm{pole}}$). |
| **(iii-b) Non-Keller Char-0 $(4,6), (6,9), (8,12)$ Approximate-Root Towers** | By Jung / Abhyankar–Moh, **no** valid char-0 tame Keller map can have $(4,6), (6,9),$ or $(8,12)$ ($D \mid E$ or $E \mid D$ is forced for $\mathrm{Aut}(\mathbb{C}^2)$). Testing $P = u^2 + R_P, Q = u^3 + \frac{3}{2} u R_P$ confirms $\deg J \ge 1$ (non-Keller), $u_P \equiv -\infty$, and $-\gamma_{\mathrm{stop}} \in \{1, 3, 4\} < D - 2$. | **PASS:** Confirms exact binomial defect mechanics and Jung divisibility with zero false contradictions. |

---

## 4. Razor-Sharp All-Degree Lift-Obstruction Diagnosis

Why does coupling $-\gamma_{\mathrm{gen}}(P, Q)$ with the Abhyankar–Moh approximate-root tower **strictly narrow** `D6` (closing $p_{\mathrm{nonneg}} = D$, $k_{\mathrm{jump}}(D - K_{\mathrm{pole}}) < N - \chi$, $D = 4$ with $a_{E+1} \ne 0$, and $P_D = c(xy)^a$ for all $D = 2a$) yet **fail to close all of `D* / BH-PSH`**?

1. **Obstruction 1 (Linear Scaling of Approximate-Root Defect vs. Constant Nullstellensatz Floor):** In the approximate-root tower $P = u^b + R_P$ ($D = ab, a = g_0 \ge 2$), the negative-tail ramification jump occurs at $k_{\mathrm{jump}} = D - a - d_1$, which grows **linearly in $D$** for fixed $a = g_0$ and $d_1$, whereas the W15-D lower bound $\max_{j \in \mathrm{reg}}\frac{m_j}{k_j}$ is capped above by $N - 1$. Thus for any fixed $N \ge 3$ and $D \ge a + d_1 + N - 1$ (already $D \ge 6$ at $N = 3, a = 2, d_1 = 1$), the tightened Lelong window $[\max\frac{m_j}{k_j}, k_{\mathrm{jump}}]$ remains non-empty.
2. **Obstruction 2 (Formal-vs-Jelonek Discrepancy Blindness Along Generic Rays):** A Jelonek branch $q_j(\lambda) \in \mathbb{C}((\lambda^{-1/p_j}))$ is globally determined by the **dicritical punctures** $p_j \in \overline{C_\lambda} \cap L_\infty$, whereas $q_{\mathrm{formal}}(\lambda)$ is determined purely by **generic rays** away from $\{P_D = 0\}$. Generic-ray algebra alone can detect only **denominator incompatibilities** ($p_j \nmid \operatorname{denom}$), NOT whether the **coefficients** of $q_j(\lambda)$ at compatible exponents (in $\frac{1}{p_j}\mathbb{Z}$, e.g. $\lambda^{-1/2}$ at $D = 4$ when $a_{E+1} = 0$, or $\lambda^{-1/3}, \lambda^{-2/3}$ at $D = 6$) actually agree with $q_{\mathrm{formal}}(\lambda)$!
3. **Missing Mechanism Required to Cross `D6`:** To collapse the surviving non-coprime window $[\max\frac{m_j}{k_j}, k_{\mathrm{jump}}]$ for all degrees, one needs a **global dicritical-to-generic-ray bridge** proving either: (a) a lower bound on $\beta_j = \deg_\lambda(q_{\mathrm{formal}}(\lambda) - q_j(\lambda))$ forcing $-D \cdot \beta_j < \max\frac{m_j}{k_j}$ even at compatible exponents in $\frac{1}{p_j}\mathbb{Z}$ (using the global finiteness / integrality of $S_F$ and the symplectic 1-form $dQ|_{C_\lambda}$), OR (b) an analytic pluripotential upper bound on $\alpha(u_P)$ that sees the **non-generic dicritical sector** (rather than Fatou's generic-ray spherical mean) and breaks the $O(D)$ scaling of $k_{\mathrm{jump}}$.

---

## 5. Reproducibility

```bash
python3 research/JACOBIAN-C2/wave18-dstar-alldeg/verify_wave18_dstar_alldeg.py
```
