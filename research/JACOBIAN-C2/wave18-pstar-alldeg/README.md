# Wave 18 (`JC2` `P*` + `A1-S` All-Degree Siege): Universal $m$-th Root Peeling ODE & Lift-Obstruction Diagnosis

**Date:** November 30, 2026  
**Frontier Inherited:** W15-01 (`665d37f4`), W16-05 (`0831c3a4`), and W17-04 (`e90aa66a`) closed all $\deg_y(Q) \le 5$, all non-proper-power positive-weight infinity faces ($D \ge u_w + v_w$), and the finite-$x$ wall $Q_{\text{lead}} = y^2(t^r y - 1)^4$ for all $r \ge 1$.

---

## 1. Executive Verdict

- **Unified Universal $m$-th Root Peeling ODE (`PROVED`, ALL $d \ge 2$, ALL $m \ge 2$)**: Both finite-$x$ (arbitrary rational slope $p/q > 0$) and $x = \infty$ (arbitrary positive weight $(u_w, v_w)$) proper-power leading edges $Q_{\text{lead}} = H^m$ ($m \ge 2$) collapse to a **single universal first-order linear ODE** with parameter $\Lambda$ ($\Lambda = p - q$ at finite $x$; $\Lambda = u_w + v_w \ge 2$ at $x = \infty$):
  $$K \, h(u) \, \tilde{p}'(u) + (m K - \Lambda) \, h'(u) \, \tilde{p}(u) = \frac{C_0}{h(u)^{m - 1}} \quad \Longleftrightarrow \quad \frac{d}{du}\!\left(h(u)^{m - \frac{\Lambda}{K}} \tilde{p}(u)\right) = \frac{C_0}{K} \, h(u)^{-\frac{\Lambda}{K}}.$$
  Whenever $\Lambda \ge 1$, **every** root valuation $v_{\lambda_i}(\tilde{p}) = 1 - m a_i$ is unconditionally forced (unless critical root resonance $\Lambda a_i = K$ kills it immediately), giving the exact numerator-degree obstruction $\deg(A) = 1 - N_{\text{roots}} < 0$ (non-resonant) or $\deg(A) \le L - N_{\text{roots}}$ where $L = \frac{\Lambda D_h}{K}$ (resonant).
- **Universal Infinity Non-Monic Proper-Power Elimination (`PROVED`, ALL $d \ge 2$, ALL $m \ge 2$)**: Every positive-weight $(u_w, v_w)$ proper-power face at $x = \infty$ with a non-trivial $x$-factor ($c \ge 1$) and $N_{\text{roots}} \ge 2$ (including **both** W17-04 open infinity sextic walls $x^3(y^2 - x)^3$ and $x^2(y^3 - x)^2$, plus all higher-degree analogues $[x^c y^{a_0} \prod_{i=1}^s (y^{u_w} - \lambda_i x^{v_w})^{a_i}]^m$) is **100% CLOSED** in characteristic $0$. *(Audit catch: the single-root case $N_{\text{roots}} = 1$, i.e. $H = x^c (y - \lambda x^{v_w})^{a_1}$ with $u_w = 1, a_0 = 0, s = 1$, admits an exact rational ODE solution when $c \ne a_1$, and reduces by tame shear $y \mapsto y + \lambda x^{v_w}$ to the pure monomial $x^c y^{a_1}$.)*
- **Universal Finite-$x$ Slope & Multiplicity Cutoffs (`PROVED`, ALL $d \ge 2$, ALL $m \ge 2$)**: For any finite-$x$ proper-power face $Q_{\text{lead}} = y^{m a_0} \prod_{i=1}^s (t^r y - \lambda_i)^{m a_i}$ ($a_0 \ge 1, s \ge 1$), every integer slope $r \ge 2$ with $r \nmid D_h$ (in particular **all $r > D_h = \deg_y(Q_{\text{lead}})/m$**) is **100% CLOSED**, and whenever $D_h \le (s + 1) a_0$ (covering **all** squarefree, equal-multiplicity, and $a_0$-dominant $h$), **every $r \ge 2$ is 100% CLOSED**.
- **$\deg_y(Q) = 6$ Status (`PARTIAL` / `OPEN` — Sharply Localized)**:
  - **100% CLOSED at $\deg_y(Q) = 6$**: Every infinity non-monic proper-power face ($x^3(y^2-x)^3$, $x^2(y^3-x)^2$, etc.); every finite-$x$ integer slope $r \ge 2$ for $y^3(t^r y - 1)^3$, $y^4(t^r y - 1)^2$, $y^2(t^r y - \lambda_1)^2(t^r y - \lambda_2)^2$, and sub-edge $y^2(t^r y - 1)^2$; every odd fractional slope $p \ge 3$ for $y^2(t^p y^2 - 1)^2$; plus all $r \ge 1$ for $y^2(t^r y - 1)^4$ (W17-04).
  - **Remaining $\deg_y(Q) = 6$ & All-$d$ Open Wall (`OPEN`)**: The single-step $m$-th Root Peeling ODE does **not** close all of `P*` unconditionally. Its exact resonant escapes are isolated in Section 4 (Lift-Obstruction Diagnosis).

---

## 2. Unified Universal $m$-th Root Peeling ODE (`PROVED`)

Let $Q \in \mathbb{C}[x, y]$ have a proper $m$-th power leading edge $Q_{\text{lead}} = H^m$ ($m \ge 2$, maximal so $H$ is not itself a proper power).

- **Finite-$x$ regime** ($t = x - x_0$, rational slope $p/q > 0$, $\gcd(p, q) = 1$, $\tau = t^{1/q}$, $u = \tau^p y$, $H = \tau^{-K} h(u)$ with $K \ge 1$):
  $$J_{t, y}(\tau^\alpha f(u), \tau^\beta g(u)) = \frac{1}{q} \tau^{\alpha + \beta + p - q} (\alpha f g' - \beta f' g).$$
  Peeling $P$ by $S^j$ ($S = Q^{1/m} \in \mathbb{C}((\tau))[u, h^{-1}]$) reaches $\alpha = m K - (p - q)$, giving the ODE with $\Lambda = p - q$, $C_0 = \frac{q}{m}$. (For integer slope $r \ge 1$ and $a_0 = 1$, $K = r$, $\Lambda = r - 1$, $m K - \Lambda = (m - 1) r + 1$, recovering the exact prompt ODE $r h \tilde{p}' + ((m - 1) r + 1) h' \tilde{p} = \frac{1}{m h^{m-1}}$.)
- **Infinity regime** (positive weights $(u_w, v_w)$, $\gcd(u_w, v_w) = 1$, $x = s^{u_w}$, $y = s^{v_w} z$, $H(x, y) = s^K h(z)$ with $K \ge 1$):
  $$J_{x, y}(s^\alpha f(z), s^\beta g(z)) = \frac{1}{u_w} s^{\alpha + \beta - (u_w + v_w)} (\alpha f g' - \beta f' g).$$
  Peeling $P$ by $S^j$ ($S = Q^{1/m} \in \mathbb{C}((s^{-1}))[z, h^{-1}]$) reaches $\alpha = (u_w + v_w) - m K$, giving the **exact same ODE** with $\Lambda = u_w + v_w \ge 2$, $C_0 = -\frac{u_w}{m}$.

### Theorem 1 (Universal $\Lambda \ge 1$ Valuation & Numerator-Degree Obstruction — `PROVED`)
Let $h(u) = c_0 \prod_{i=1}^{N} (u - \lambda_i)^{a_i}$ ($a_i \ge 1$, $D_h = \sum_{i=1}^N a_i$) and assume $\Lambda \ge 1, K \ge 1, m \ge 2, C_0 \ne 0$. If $\tilde{p}(u) \in \mathbb{C}(u)$ solves $K h \tilde{p}' + (m K - \Lambda) h' \tilde{p} = C_0 / h^{m - 1}$, then:
1. $\tilde{p}$ has no poles outside $\{\lambda_1, \dots, \lambda_N\}$.
2. At every root $\lambda_i$, the indicial coefficient $I_i(b) = K(b + m a_i) - \Lambda a_i$ is strictly negative for all $b \le -m a_i$, while $b \ge 2 - m a_i$ gives $v_{\lambda_i}(\text{LHS}) > -(m-1) a_i = v_{\lambda_i}(\text{RHS})$. Thus $v_{\lambda_i}(\tilde{p}) = 1 - m a_i$ is uniquely forced, and **critical root resonance $\Lambda a_i = K$ yields an immediate contradiction**.
3. Writing $\tilde{p}(u) = A(u) / \prod_{i=1}^N (u - \lambda_i)^{m a_i - 1}$ with $A \in \mathbb{C}[u]$:
   - If $K \nmid \Lambda D_h$: $\deg(\tilde{p}) = 1 - m D_h$ is forced, so $\deg(A) = 1 - N < 0$ whenever **$N \ge 2$** (**CONTRADICTION**).
   - If $K \mid \Lambda D_h$ with $L := \frac{\Lambda D_h}{K} \in \mathbb{Z}_{\ge 1}$: **$L = 1$** gives critical infinity resonance $I_\infty(1 - m D_h) = 0$ (**CONTRADICTION**); for $L \ge 2$, $\deg(A) \le L - N$, so **$L < N$** gives **CONTRADICTION**.

---

## 3. All-Degree Corollaries (`PROVED`)

### Corollary 1 (Universal Infinity Non-Monic Proper-Power Elimination — `PROVED`)
For any $H(x, y) = x^c y^{a_0} \prod_{i=1}^s (y^{u_w} - \lambda_i x^{v_w})^{a_i}$ with $c \ge 1$, $s \ge 1$, $\gcd(u_w, v_w) = 1$, and $N = \mathbf{1}_{a_0 \ge 1} + u_w s \ge 2$:
$K = u_w c + v_w D_h > v_w D_h$ and $\Lambda = u_w + v_w$, so $L = \frac{(u_w + v_w) D_h}{u_w c + v_w D_h} < 1 + \frac{u_w}{v_w}$.
- $v_w \ge 2, u_w = 1 \implies L < 3/2 \implies L \le 1$ (critical $\infty$ resonance).
- $v_w \ge 2, u_w \ge 2 \implies L < 1 + u_w/2 \le u_w \le N$ ($\deg(A) < 0$).
- $v_w = 1 \implies L < u_w + 1 \implies L \le u_w \le N$; equality $L = u_w = N$ forces $a_0 = 0, s = 1, a_1 = u_w c \implies K = (u_w + 1) a_1 = \Lambda a_1$ (critical root resonance).
Hence **no $P \in \mathbb{C}[x, y]$ satisfies $J(P, Q) = 1$** for ANY $m \ge 2$ and ANY degree $d \ge 2$.

### Corollary 2 (Universal Infinity Monic-in-$y$ Proper-Power Dichotomy — `PROVED`)
When $c = 0$ (monic in $y$), $K = v_w D_h$ so $L = 1 + u_w / v_w$:
- $v_w \ge 2, N \ge 2$: $K \nmid \Lambda D_h \implies \deg(A) = 1 - N < 0$ (**100% CLOSED**).
- $v_w = 1, N > u_w + 1$: $L = u_w + 1 < N \implies \deg(A) < 0$ (**100% CLOSED**).
- $v_w = 1, s = 1, a_0 = a_1 \ge 1$: $\Lambda a_0 = K$ critical root resonance (**100% CLOSED**).
- **Exact escaping monic infinity faces**: (a) tame-tower faces $(y^{u_w} - \lambda x)^m$ and $(y - \lambda x^{v_w})^m$, and (b) monic asymmetric two-factor faces $[y^{a_0}(y^{u_w} - \lambda x)^{a_1}]^m$ ($a_0 \ne a_1$, $v_w = 1$, plus linear shears at $u_w = 1$), which admit the explicit rational ODE solution $\tilde{p}(z) = \frac{1}{m \lambda (a_1 - a_0) z^{m a_0 - 1} (z^{u_w} - \lambda)^{m a_1 - 1}}$.

### Corollary 3 (Universal Finite-$x$ Cutoffs — `PROVED`)
For $Q_{\text{lead}} = y^{m a_0} \prod_{i=1}^s (t^r y - \lambda_i)^{m a_i}$ ($a_0 \ge 1, s \ge 1, r \ge 2$, $K = r a_0, \Lambda = r - 1$):
- Necessary escape conditions: $r \mid D_h$, $a_0 \mid (r - 1)(D_h / r)$, and $L = \frac{(r - 1) D_h}{r a_0} \ge s + 1$.
- Hence **all $r \nmid D_h$** (including all $r > D_h$) are **100% CLOSED**, and whenever $D_h \le (s + 1) a_0$ (all squarefree, equal-multiplicity, or $a_0$-dominant $h$), **all $r \ge 2$ are 100% CLOSED**.
- For $\deg_y(Q) = 6$ fractional slope $y^2(t^p y^2 - 1)^2$ ($q = 2$): $L = \frac{3(p - 2)}{p} < 3 = N$ kills **all odd $p \ge 3$**.

---

## 4. All-Degree Lift-Obstruction Diagnosis (`OPEN`)

The Universal $m$-th Root Peeling ODE is a **single-edge (leading-jet)** obstruction. It fails to close all of `P*` at **four sharply localized resonant frontiers**, each admitting an explicit rational ODE solution $\tilde{p}(u) \in \mathbb{C}(u)$:

1. **Finite-$x$ unit slope ($r = 1$, $\Lambda = 0$)**: For **every** $m \ge 2$ and **every** $h(u)$, $\tilde{p}(u) = \frac{u + C}{m K h(u)^m}$ solves the ODE identically. At $d = 6$, this leaves $r = 1$ for $y^3(t y - 1)^3$, $y^4(t y - 1)^2$, and $y^2(t y - \lambda_1)^2(t y - \lambda_2)^2$. Crucially, for balanced exponents like $y^3(t y - 1)^3$ ($N = M = 3$), the $(t, v)$ critical line has slope $(1, 1)$ ($w = v/t$), which lacks the half-integer parity obstruction ($w = v/t^{1/2}$) that closed $y^2(t y - 1)^4$ in W17-04.
2. **Finite-$x$ sub-unit fractional slopes ($0 < p < q$, $\Delta = q - p \ge 1$) with root resonance ($K \mid \Delta a_i$)**: At $d = 6$, this leaves $y^2(t y^2 - 1)^2$ ($p/q = 1/2$, where $\tilde{p} = \frac{\int h}{2 h^3}$).
3. **Finite-$x$ super-unit asymmetric resonant slopes ($\alpha = p/q > 1$) with $a_0 < D_h / N$, $p \mid D_h$, and $L \ge N$**: At $d = 6$, the unique example is $y^2(t^3 y - 1)^4$ ($r = 3$), already closed in W17-04; at higher $d$ (e.g., $d \ge 8$ with $h = u(u-1)^3$, $D_h = 4, r = 4, L = 3 \ge 2$), this forms a sparse finite set of slopes $r \mid D_h$ per degree.
4. **Infinity monic asymmetric two-factor faces ($v_w = 1, c = 0, a_0 \ne a_1$) and single-root non-monic faces ($N = 1, u_w = 1, c \ne a_1$)**: At $d = 6$, the unique monic example is homogeneous $y^2(y - \lambda x)^4$. Closing these requires sub-leading approximate-root peeling or global two-point-at-infinity obstructions.

---

## 5. Mandatory Control-System Sanity Test (`verify_w18_pstar_alldeg.py`, zero floats)

| Control System | Test Case | Expected Behavior | Result |
| :--- | :--- | :--- | :--- |
| **(i) Non-Keller proper powers** | $Q = [y(t^r y - 1)^2]^m$, $Q = [x(y^2 - x)]^m$ ($m = 2..5$) | Admit $J(H, Q) = 0$ mates; only die when $J(P, Q) = 1$ | **PASS** |
| **(ii) Char-$p$ Frobenius** | $p \mid m$ ($p = 2, 3, 5$) and $p = 3 \mid d = 6$ ($3 \nmid m = 2$) | Satisfy $J \equiv 1 \pmod p$; ODE breaks as $m \equiv 0$ or $I_i \equiv 0 \pmod p$ | **PASS** |
| **(iii) Alpöge 3D** | $(x, y, z + [x(y^2 - x)]^m)$ ($m = 2..4$) | $\det J_{x,y,z} = 1$; confirms 2D-specificity of 1-variable ODE | **PASS** |
| **(iv) Char-0 tame Keller towers** | $P = x + y^2$, $Q = y + (x + y^2)^m$ ($m = 2..6$) | $J = 1$; $K = 2, \Lambda = 3, L = 3 \ge 2 = N$; exact $\tilde{p}(z) = \frac{-z}{m(1+z^2)^{m-1}}$ | **PASS** (zero false contradictions) |

---

## 6. Files & Formalization

- `JC2PStarAllDegW18.lean`: Pure Lean 4.36.0 core (zero Mathlib, zero `sorry`, `#print axioms`, `-DwarningAsError=true` hygiene) formalizing 15 all-degree theorems across Parts 1–4.
- `verify_w18_pstar_alldeg.py`: Exact SymPy (zero-float) verification of all ODE identities, 10,836 infinity non-monic configurations, complete $\deg_y(Q) = 6$ proper-power audit, and all 4 control families.
- `verification_log.txt`: Verbatim execution output.
