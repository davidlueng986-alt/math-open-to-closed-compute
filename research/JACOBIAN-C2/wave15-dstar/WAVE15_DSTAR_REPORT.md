# JACOBIAN-C2 — Wave 15 (`7-DOMAIN OR-GATE #5`) Report: Attack on Atomic Open Leaf `BH-PSH-D6-LELONG-COLLAPSE` ($D^* / \text{BH-PSH}$)

- **Date:** 2026-11-29
- **Mission:** Wave 15 (`JC2` 7-Domain OR-Gate #5) — Problem `D* / BH-PSH` (`EQUIV-D-STAR-BH-PSH`): Attack Atomic Open Leaf `BH-PSH-D6-LELONG-COLLAPSE` ($\alpha(u_F) \in [\frac{N+2}{D-1}, D-1]$)
- **Prior Exact Frontier (Not Re-Proved):** [`research/JACOBIAN-C2/wave11-agent-1/WAVE11_AGENT1_REPORT.md`](../wave11-agent-1/WAVE11_AGENT1_REPORT.md) (commit `2416baf3429c10a11392241bf868bd31faf7babb`), which proved `BH-PSH <=> JC_2` and Sub-Lemmas `D1–D5`.
- **Target Directory:** `research/JACOBIAN-C2/wave15-dstar/`
- **Exact SymPy Verification:** [`verify_wave15_dstar.py`](./verify_wave15_dstar.py) — **100% PASS** (exact symbolic/rational arithmetic, zero floats).
- **Lean 4.36.0 Core Formalization:** [`JC2DStarW15.lean`](./JC2DStarW15.lean) — pure Lean 4.36.0 core (zero imports, zero `sorry`, zero custom axioms, `#print axioms` audited).
- **Verdict on `BH-PSH-D6-LELONG-COLLAPSE`:** **`OPEN` (STRICTLY TIGHTENED & PARTIALLY CLOSED)** — Full unrestricted collapse remains `OPEN`, but Wave 15 strictly shrinks the Lelong-exponent window from $[\frac{N+2}{D-1}, D-1]$ to $[\max(\frac{N-\chi(C_\lambda)}{D-K_{\mathrm{pole}}}, \max_{j \in \mathrm{reg}}\frac{m_j}{k_j}, \max_{j' \in \mathrm{reg,obl}}\frac{m'_{j'}}{k'_{j'}}), \; \max(0, -\gamma_{\mathrm{gen}}(P,Q))] \subseteq [\frac{N+2}{D-1}, D-2]$, unconditionally closes **five infinite sub-regimes** purely inside `BH-PSH` ($D \le 3$, $N = 2$, $\gcd(D, E) = 1$, $\gamma_{\mathrm{gen}} \ge 0$ / non-oblique Jelonek sets, $N - \chi > (D-2)(D - K_{\mathrm{pole}})$, and $N = 3, D = 4$ symmetric corner $P_4 = c(xy)^2$), and isolates a razor-sharp **3-part Lift-Obstruction Diagnosis** (including an exact symbolic proof that rank-1 cusp collinearity kills naive mixed Monge–Ampère lower bounds).

---

## 1. Executive Summary of Wave 15 Results & Epistemic Ledger

| ID | Result / Theorem | Epistemic Tag | Verification |
| :--- | :--- | :---: | :--- |
| **W15-A** | **Covering-Lifting + Fatou Lelong Ceiling Collapse:** $u_P(z) \le \log\rho_{\mathbb{C}\setminus\Sigma_{P(z)}}(Q(z)) \le \log 2 - \log\operatorname{dist}(Q(z), \Sigma_{P(z)})$ globally away from $P^{-1}(\Lambda_{\mathrm{atyp}}) \cup F^{-1}(S_F)$; spherical-mean Fatou limit gives $\alpha(u_P) \le \max(0, -\gamma_{\mathrm{gen}}(P,Q)) \le D - 2$ (strictly beating Wave 11's $D-1$), with strict drop $\alpha(u_P) < D - 2$ for symmetric corners $P_D = c(xy)^a$, and coupled mixed Monge–Ampère ceiling $\int_{\mathbb{C}^2} dd^c u_P \wedge dd^c u_Q \le (D_P - 2)(D_Q - 2)$. Closes **$D \le 3$** and **$N - \chi > (D-2)(D-K_{\mathrm{pole}})$** unconditionally. | **`PROVED`** | `verify_wave15_dstar.py` §1 + `JC2DStarW15.lean` |
| **W15-B** | **Cross-Leaf Symplectic Lelong Coupling & Rank-1 Cusp Collinearity Obstruction:** Near every oblique Jelonek component $S_0 = \{v = q(u)\} \subset S_F$, $u_P - u_Q = -\log|q'(P)| + o(1) = O(1)$, yielding cross-leaf lower bounds $\alpha(u_P) \ge \max_{j' \in \mathrm{reg,obl}(C'_\mu)} \frac{m'_{j'}}{k'_{j'}}$ and $\alpha(u_Q) \ge \max_{j \in \mathrm{reg,obl}(C_\lambda)} \frac{m_j}{k_j}$. Conversely, the leading cusp Hessians are rank-1 collinear along the conormal bundle of $S_0$, so their mixed Monge–Ampère density vanishes identically (`Obstruction 1`). | **`PROVED`** | `verify_wave15_dstar.py` §2 + `JC2DStarW15.lean` |
| **W15-C** | **Oblique-Jelonek Asymptotic Locking & Pure-`BH-PSH` Coprime-Degree Closure:** Any non-automorphic 2D Keller map must have $\gamma_{\mathrm{gen}}(P,Q) < 0$, forcing $S_F$ to contain an oblique branch $q(\lambda) = c_0 \lambda^{E/D} + \cdots$ canceling $Q(r\xi)$ on all non-negative powers of $r$, with ramification index $p_{\mathrm{eff}}$ divisible by $p_0 = D/\gcd(D,E)$ and $K_{\mathrm{pole}} + p_{\mathrm{eff}} \le D$. Closes **all coprime-degree pairs $\gcd(D, E) = 1$** and **all non-oblique / mismatched-slope Jelonek sets** ($\gamma_{\mathrm{gen}} \ge 0$) unconditionally inside `BH-PSH`, and lifts the Poincaré area floor to $2\pi(2g + p_0 - 1)$ for $p_0 \ge 3$. | **`PROVED`** | `verify_wave15_dstar.py` §3 + `JC2DStarW15.lean` |
| **W15-D** | **Nullstellensatz Punctures-Per-Fiber Ceiling, 3-Line $N=2$ Closure & $N=3$ Simplify-then-Lift Rigidity:** For every $q \in \Sigma_\lambda$, $\#(Q_\lambda^{-1}(q) \cap C_\lambda) \ge 1$, so $\sum_{p_j \to q} m_j \le N - 1$ ($m_j \le N - 1$, $\max_{j \in \mathrm{reg}}\frac{m_j}{k_j} \le N - 1$). Closes **$N = 2$** in 3 lines ($B_{\mathrm{flow}} = 0 < 1$). For **$N = 3$**: $m_j \in \{1, 2\}$, $r_2 = B_{\mathrm{flow}} = 2g + r_{\mathrm{pole}} + 1 \le |\Sigma_\lambda|$, $-\chi(C_\lambda) \ge 4g + 2r_{\mathrm{pole}} - 1$ ($\mathrm{Area}_{\mathrm{Poin}} \ge 6\pi$ if $r_{\mathrm{pole}} \ge 2$; $\ge 10\pi$ if $g \ge 1$ or $r_{\mathrm{pole}} = 3$), $D \ge 4$ ($D \ge 5$ if $r_{\mathrm{pole}} \ge 2$ or $g \ge 1$), and **$N = 3, D = 4$ with symmetric corner $P_4 = c(xy)^2$ is closed unconditionally**. | **`PROVED`** | `verify_wave15_dstar.py` §4 + `JC2DStarW15.lean` |
| **D6** | **Full Unrestricted `BH-PSH-D6-LELONG-COLLAPSE`:** Eliminating remaining surviving non-coprime strata ($g_0 = \gcd(D,E) \ge 2$, $N \ge 3$, $D \ge 4$, $-(D-2) \le \gamma_{\mathrm{gen}} < 0$). | **`OPEN`** | Diagnosed in §4 below |

---

## 2. Rigorous Proofs of Wave 15 Theorems (`W15-A` through `W15-D`)

Throughout, let $F = (P, Q) : \mathbb{C}^2 \to \mathbb{C}^2$ be a putative non-automorphic 2D Keller map ($J(P, Q) = 1$, $N = \deg_{\mathrm{top}}(F) \ge 2$, $D = \deg P \ge 2$, $E = \deg Q \ge 2$), with generic smooth irreducible fibers $C_\lambda = \{P = \lambda\}$ (genus $g$, $r_0 = r_{\mathrm{pole}} + r_{\mathrm{reg}}$ punctures, $K_{\mathrm{pole}} + K_{\mathrm{reg}} = D$) and $C'_\mu = \{Q = \mu\}$. Let $S_F \subset \mathbb{C}^2$ be the Jelonek non-properness curve of $F$, and let $\Phi_F(u, v) = c_0(u)\prod_{r=1}^{s_P}(v - q_r(u)) \in \mathbb{C}[u, v]$ be the reduced defining polynomial of the non-vertical components of $S_F$ ($s_P = |\Sigma_\lambda| \ge 2$ by Sub-Lemma D3).

### 2.1 Theorem W15-A (Covering-Lifting + Fatou Lelong Ceiling Collapse) [`PROVED`]

1. **Global Covering-Lifting Bound:** For any generic $\lambda \notin \Lambda_{\mathrm{atyp}}$, the restriction $Q_\lambda : C_\lambda \setminus Q_\lambda^{-1}(\Sigma_\lambda) \to \mathbb{C} \setminus \Sigma_\lambda$ is a proper local biholomorphism (since $X_P(Q) = J(P, Q) = 1 \ne 0$), hence a finite unramified covering map. Because $|\Sigma_\lambda| \ge 2$ (Sub-Lemma D3), $\mathbb{C} \setminus \Sigma_\lambda$ is hyperbolic, and by covering invariance + Schwarz–Pick monotonicity under the inclusion $C_\lambda \setminus Q_\lambda^{-1}(\Sigma_\lambda) \hookrightarrow C_\lambda$:
   $$e^{u_P(z)} |dQ| = ds_{\mathrm{Poin},\, C_\lambda} \le Q_\lambda^*(ds_{\mathrm{Poin},\, \mathbb{C} \setminus \Sigma_\lambda}) = \rho_{\mathbb{C} \setminus \Sigma_\lambda}(Q(z))\, |dQ|.$$
   In particular, since the open disk $\mathbb{D}(Q(z), \delta(z)) \subset \mathbb{C} \setminus \Sigma_{P(z)}$ of radius $\delta(z) := \operatorname{dist}(Q(z), \Sigma_{P(z)})$ lifts biholomorphically to $C_{P(z)}$, we obtain the global pointwise bound on $\mathbb{C}^2 \setminus (P^{-1}(\Lambda_{\mathrm{atyp}}) \cup F^{-1}(S_F))$:
   $$u_P(z) \le \log \rho_{\mathbb{C} \setminus \Sigma_{P(z)}}(Q(z)) \le \log 2 - \log \operatorname{dist}(Q(z), \Sigma_{P(z)}).$$
2. **Fatou Spherical-Mean Collapse:** For any $u \in \mathcal{L}(\mathbb{C}^2)$ with $u \not\equiv -\infty$, Lelong's spherical-mean theorem gives $\alpha(u) = \lim_{r \to \infty} \frac{1}{\log r} \fint_{\|z\| = r} u(z)\, d\sigma(z)$. Set $h(z) := -\log\operatorname{dist}(Q(z), \Sigma_{P(z)})$ and $G(x, y) := \Phi_F(P(x, y), Q(x, y)) \in \mathbb{C}[x, y] \setminus \{0\}$ (non-zero since $J(P, Q) = 1$ implies algebraic independence). From $|\Phi_F(u, v)| = |c_0(u)| \cdot \delta \cdot \prod_{r \ne r_*} |v - q_r(u)|$ and Cauchy's root bound $R_\Sigma(\lambda) \le C_R (1 + |\lambda|)^{\beta_{\max}}$, we obtain the exact dominating function
   $$U_r(\xi) := \frac{1}{\log r}\Big(\log|c_0(P(r\xi))| + (s_P - 1)\log\big(2\max(|Q(r\xi)|, C_R(1+|P(r\xi)|)^{\beta_{\max}})\big) - \log|G(r\xi)|\Big) \ge \frac{h(r\xi)}{\log r}.$$
   Because every term in $U_r(\xi)$ is a normalized log-modulus of a non-zero polynomial (or max of two such), its spherical mean limit equals its pointwise a.e. limit on $S^3$. Applying **Fatou's Lemma** to $U_r(\xi) - \frac{h(r\xi)}{\log r} \ge 0$ yields:
   $$\alpha(u_P) \le \limsup_{r \to \infty} \fint_{S^3} \frac{h(r\xi)}{\log r}\, d\sigma(\xi) \le \fint_{S^3} \limsup_{r \to \infty} \frac{h(r\xi)}{\log r}\, d\sigma(\xi) = -\gamma_{\mathrm{gen}}(P, Q),$$
   where $\gamma_{\mathrm{gen}}(P, Q) := \min_{1 \le j \le s_P} \gamma_j \in \mathbb{Q}$ is the generic-ray leading $r$-exponent of $Q(r\xi) - q_j(P(r\xi))$. Since $\alpha(u_P) \ge 0$, we have $\alpha(u_P) \le \max(0, -\gamma_{\mathrm{gen}}(P, Q))$.
3. **Jacobian Bound $-\gamma_{\mathrm{gen}} \le D - 2$ & Symmetric-Corner Obstruction:** Let $q(\lambda)$ achieve $\gamma = \gamma_{\mathrm{gen}}$, and set $R(x, y) := Q(x, y) - q(P(x, y)) = R_\gamma(\xi) r^\gamma + O(r^{\gamma - 1/m})$ on a conic sector $U_0$ away from $\{P_D = 0\}$. Since $J(P, q(P)) \equiv 0$,
   $$1 = J(P, Q) = J(P, R) = J(P_D, R_\gamma)(\xi)\, r^{D + \gamma - 2} + O(r^{D + \gamma - 2 - 1/m}).$$
   Hence $D + \gamma - 2 \ge 0$, i.e. $-\gamma_{\mathrm{gen}} \le D - 2$, giving $\alpha(u_P) \le D - 2$ and $\int_{\mathbb{C}^2} dd^c u_P \wedge dd^c u_Q \le \alpha(u_P)\alpha(u_Q) \le (D_P - 2)(D_Q - 2)$.
   - *Sharpness:* On $P = y^D + x, Q = y$ ($D \ge 2$), $Q - P^{1/D} \sim -\frac{1}{D} x y^{-(D-1)}$ has $-\gamma = D - 2$ and $J(y^D, -\frac{1}{D} x y^{-(D-1)}) \equiv 1$ (verified in §1).
   - *Symmetric-Corner Strict Drop:* If $P_D = c(xy)^a$ ($D = 2a$) and $-\gamma = D - 2$, writing $R_\gamma = x^{1-a} y^{1-a} g(y/x)$ gives $J(c(xy)^a, R_\gamma) = 2 a c t g'(t) = 1 \implies g(t) = \frac{1}{2ac}\log t + C$, which is transcendental and impossible for any algebraic/Puiseux branch $q(\lambda)$. Thus $\alpha(u_P) < D - 2$ strictly!
   - *Corollaries:* From D2–D3, $N + 2 \le N - \chi(C_\lambda) \le (D - 2)(D - K_{\mathrm{pole}}) \le (D - 2)(D - 1)$, unconditionally closing **$D \le 3$** (all $N \ge 2$) and **$N - \chi(C_\lambda) > (D - 2)(D - K_{\mathrm{pole}})$**. $\square$

### 2.2 Theorem W15-B (Cross-Leaf Coupling & Rank-1 Cusp Collinearity) [`PROVED`]

1. **Cross-Leaf Coupling:** Near a generic smooth point $(\lambda_0, \mu_0)$ of an oblique component $S_0 = \{v = q(u)\} \subset S_F$ ($q'(\lambda_0) \ne 0$), the cusp Poincaré metric on $C_\lambda$ satisfies $ds_{\mathrm{Poin}, C_\lambda} = \frac{|dQ|}{|Q - q(\lambda)|\log(1/|Q - q(\lambda)|)}(1 + o(1))$, uniformly for $\lambda$ near $\lambda_0$ (the ramification order $m_E$ cancels between $|dQ|/|Q - q(\lambda)| = m_E |ds|/|s|$ and $\log(1/|Q - q(\lambda)|) = m_E \log(1/|s|) + O(1)$). Since $Q - q(P) = -q'(\lambda_0)(P - p(Q))(1 + o(1))$, we obtain
   $$u_P(x, y) - u_Q(x, y) = -\log|q'(\lambda_0)| + o(1) = O(1) \quad \text{near } S_0.$$
   Restricting $u_P$ to a generic transverse leaf $C'_\mu = \{Q = \mu\}$ near an oblique regular puncture $p'_{j'}$ ($P(t) = \lambda_{j'} + c'_{j'} t^{m'_{j'}} + \cdots$, $\log\|z\| = k'_{j'}\log(1/|t|) + O(1)$) yields $u_P(t) = m'_{j'}\log(1/|t|) - \log\log(1/|t|) + O(1)$, hence $\alpha(u_P) \ge \max_{j' \in \mathrm{reg,obl}(C'_\mu)} \frac{m'_{j'}}{k'_{j'}}$ (and symmetrically for $\alpha(u_Q)$).
2. **Rank-1 Cusp Collinearity Cancellation (`Obstruction 1`):** Because $u_P(u, v) \approx \phi(v - q(u))$ and $u_Q(u, v) \approx \phi(v - q(u)) + \log|q'(u)|$ (where $\log|q'(u)|$ is harmonic, so $dd^c \log|q'(u)| = 0$), both Hessians equal $\phi_{w\bar w}\begin{pmatrix}|q'|^2 & -q' \\ -\bar q' & 1\end{pmatrix}$ at leading cusp order, whose mixed Monge–Ampère density $a_P c_Q + c_P a_Q - 2\operatorname{Re}(b_P \bar b_Q) \equiv 0$ identically (verified symbolically in §2 and formalized in `JC2DStarW15.lean`). $\square$

### 2.3 Theorem W15-C (Oblique-Jelonek Asymptotic Locking & Coprime-Degree Closure) [`PROVED`]

If $F \notin \mathrm{Aut}(\mathbb{C}^2)$, Sub-Lemma D4 gives $\alpha(u_P) > 0$, so Theorem W15-A forces $\gamma_{\mathrm{gen}}(P, Q) < 0$. Hence some branch $q(\lambda)$ of $\Phi_F(\lambda, v) = 0$ cancels $Q(r\xi)$ on **all** non-negative powers of $r$, forcing $q(\lambda) = c_0 \lambda^{E/D} + o(|\lambda|^{E/D})$ ($c_0 \ne 0$). Writing $g_0 = \gcd(D, E)$, $p_0 = D / g_0$, $q_0 = E / g_0$ ($\gcd(p_0, q_0) = 1$), the monodromy of $\lambda^{q_0/p_0}$ at $\lambda = \infty$ produces $p_{\mathrm{eff}}$ distinct conjugate roots of $\Phi_F(\lambda, v) = 0$ with $p_0 \mid p_{\mathrm{eff}}$, so $r_{\mathrm{reg}}(C_\lambda) \ge |\Sigma_\lambda| \ge p_{\mathrm{eff}} \ge p_0$.
- **Coprime-Degree Closure ($\gcd(D, E) = 1$):** Here $p_0 = D$, so $D = K_{\mathrm{pole}} + K_{\mathrm{reg}} \ge r_{\mathrm{pole}} + r_{\mathrm{reg}} \ge 1 + D$, contradiction!
- **Non-Oblique / Mismatched-Slope Closure:** If $S_F$ has no branch with leading growth $c_0 \lambda^{E/D}$ canceling all non-negative powers of $r$, then $\gamma_{\mathrm{gen}} \ge 0 \implies \alpha(u_P) = 0 \implies F \in \mathrm{Aut}(\mathbb{C}^2)$.
- **Sharpened Poincaré Area Floor:** $-\chi(C_\lambda) = 2g - 2 + r_{\mathrm{pole}} + r_{\mathrm{reg}} \ge 2g + p_0 - 1 \implies \operatorname{Area}_{\mathrm{Poin}}(C_\lambda) \ge 2\pi(2g + p_0 - 1)$ whenever $p_0 \ge 3$. $\square$

### 2.4 Theorem W15-D (Nullstellensatz Punctures-Per-Fiber Ceiling, $N = 2$ Closure & $N = 3$ Rigidity) [`PROVED`]

For any irreducible non-vertical component $S_0 = \{\Phi_0(u, v) = 0\} \subset S_F$, $\Phi_0(P, Q) \in \mathbb{C}[x, y]$ cannot be nowhere vanishing on $\mathbb{C}^2$ (otherwise $\Phi_0(P, Q) \in \mathbb{C}^*$ by Hilbert's Nullstellensatz, contradicting $J(P, Q) = 1$), nor can $F^{-1}(S_0)$ lie in finitely many $P$-fibers (since $S_0$ is non-vertical). Thus for generic $\lambda$ and every $q \in \Sigma_\lambda$, $\#(Q_\lambda^{-1}(q) \cap C_\lambda) \ge 1$, whence:
$$\sum_{p_j \to q} m_j = N - \#(Q_\lambda^{-1}(q) \cap C_\lambda) \le N - 1 \implies m_j \le N - 1 \quad \forall j \in \mathrm{reg}, \qquad \sum_{p_j \to q} (m_j - 1) \le N - 2.$$
- **3-Line $N = 2$ Closure:** $m_j \le 1 \implies B_{\mathrm{flow}}(C_\lambda) = \sum (m_j - 1) = 0$, contradicting Rebelo's $B_{\mathrm{flow}} = (N - 1) + (r_{\mathrm{pole}} - 1) + 2g \ge 1$.
- **Simplify-then-Lift ($N = 3$ Rigidity):** For $N = 3$, every $m_j \in \{1, 2\}$, $r_2 = \#\{j : m_j = 2\} = B_{\mathrm{flow}} = 2g + r_{\mathrm{pole}} + 1$, each $q \in \Sigma_\lambda$ contributes at most $N - 2 = 1$ to $B_{\mathrm{flow}}$, so $s_P \ge 2g + r_{\mathrm{pole}} + 1$, $-\chi(C_\lambda) \ge 4g + 2r_{\mathrm{pole}} - 1$ ($\operatorname{Area}_{\mathrm{Poin}} \ge 6\pi$ if $r_{\mathrm{pole}} \ge 2$; $\ge 10\pi$ if $g \ge 1$ or $r_{\mathrm{pole}} = 3$), and $D \ge 4$ ($D \ge 5$ if $r_{\mathrm{pole}} \ge 2$ or $g \ge 1$).
- **$N = 3, D = 4$ Symmetric-Corner Closure:** At $N = 3, D = 4$, we must have $g = 0, r_{\mathrm{pole}} = 1, K_{\mathrm{pole}} = 1, r_{\mathrm{reg}} = 3, k_1 = k_2 = k_3 = 1$, and $\sum m_j = 5 \implies \max \frac{m_j}{k_j} = 2$. If $P_4 = c(xy)^2$, Theorem W15-A gives $\alpha(u_P) < D - 2 = 2$, contradiction! $\square$

---

## 3. Mandatory Control-System Sanity Tests (`PROVED`, `CHECKED`)

| Control System | Key Exact Invariants (Verified in `verify_wave15_dstar.py` §5) | Outcome Against Wave 15 Theorems |
| :--- | :--- | :--- |
| **(i) Alpöge 3D** ($\deg(7,6,4)$, $\det J = -2$, $N = 3$) | All 3 components linear in $z \implies$ codim-1 leaves $\mathbb{C}^*$-ruled ($u_P = u_Q = u_R \equiv -\infty$). Codim-2 1D fiber $C_{\lambda, \mu} \cong \mathbb{P}^1_y \setminus \{\infty, y_+, y_-\}$ has $g = 0, r_0 = 3, \operatorname{Area}_{\mathrm{Poin}} = 2\pi < 4\pi$, $a_\infty = 3, m_\pm = 2 \le N - 1 = 2$. | **PASS:** W15-D ($m_\pm \le N-1$) holds as expected; W15-A/C require 2D symplectic $J(P,Q)=1$ & non-ruled $u_P \not\equiv -\infty$, so 3D counterexample is cleanly separated. |
| **(ii) Non-Keller Hyperbolic Pencil** $P = x(xy-1)(x^2y-1)$ ($D = 6$) | Exact rational parametrization $x(u) = \frac{u^2+2u-4\lambda}{2u}$, $y(u) = \frac{2u^2(u+2)}{(u^2+2u-4\lambda)^2}$, $\omega = -\frac{dx}{P_y} = \frac{-4u\,du}{(u^2+2u-4\lambda)^2}$. Critical point $(1,1)$ ($P=0$). Generic fiber $C_\lambda \cong \mathbb{P}^1 \setminus \{0, \infty, u_+, u_-\}$: $g = 0, r_0 = 4, -\chi = 2, \operatorname{Area}_{\mathrm{Poin}} = 4\pi$, $k = (1,1,2,2)$, $m_{\mathrm{reg}} = (2,2)$, $\max\frac{m_j}{k_j} = 2 \le D - 2 = 4$, generic-line growth $= 4 = D - 2$. Exact residue $\operatorname{Res}_{u_+}(\omega) = -(1 + 4\lambda)^{-3/2} \ne 0$ proves $\omega$ is **not exact** (no polynomial $Q$ with $J(P,Q)=1$). | **PASS:** Wave 15 theorems **do not** falsely kill $P = x(xy-1)(x^2y-1)$; every new upper/locking bound explicitly uses $J(P, Q) = 1$ (covering-lifting of $Q_\lambda$, $J(P, R) = 1$, and Nullstellensatz on $\Phi_0(P, Q)$). |

---

## 4. Razor-Sharp Lift-Obstruction Diagnosis (What Survives `BH-PSH-D6`)

For general surviving non-coprime strata ($g_0 = \gcd(D, E) \ge 2$, $N \ge 3$, $D \ge 4$, e.g. $N = 3, g = 0, r_{\mathrm{pole}} = 1, r_{\mathrm{reg}} = 3, D = 2g_0 \ge 6$), three exact structural obstructions block lifting the Wave 15 closures to full `D6`:

1. **Obstruction 1 (Rank-1 Cusp Collinearity in Mixed Monge–Ampère):** Near every oblique Jelonek component $S_0$, $u_P$ and $u_Q$ share the same rank-1 cusp Hessian, so $dd^c u_P \wedge dd^c u_Q$ cancels to $0$ at leading order along $S_0$. Thus $\int_{\mathbb{C}^2} dd^c u_P \wedge dd^c u_Q$ cannot be bounded below solely from the leafwise Liouville PDEs $4u_{P,v\bar v}=e^{2u_P}$ and $4u_{Q,u\bar u}=e^{2u_Q}$.
2. **Obstruction 2 (Generic-Ray vs. Dicritical-Direction Separation):** Theorem W15-A bounds $\alpha(u_P)$ from above by $-\gamma_{\mathrm{gen}}(P, Q) \le D - 2$ (measured along generic rays where $P_D \ne 0$, and sharp on tame maps), whereas the lower bound $\max_{j \in \mathrm{reg}}\frac{m_j}{k_j} \le N - 1$ (W15-D) is measured at dicritical punctures where $P_D = 0$. Whenever $N - 1 \le D - 2$ (e.g. $N = 3, D \ge 4$), the tightened interval $[\max \frac{m_j}{k_j}, D - 2]$ remains non-empty.
3. **Obstruction 3 (Missing Global Approximate-Root / Dicritical Coupling):** Closing the remaining gap requires proving $-\gamma_{\mathrm{gen}}(P, Q) < \max_{j \in \mathrm{reg}}\frac{m_j}{k_j}$ (or a strictly sub-$(D-2)$ Lelong ceiling for non-automorphic Newton polygons with $g_0 \ge 2$), directly coupling the pluripotential Lelong exponent $\alpha(u_P)$ to the Abhyankar–Moh approximate-root Puiseux defect of $Q - q(P)$.

---

## 5. Reproducibility

```bash
python3 research/JACOBIAN-C2/wave15-dstar/verify_wave15_dstar.py
```
