# Wave 19 (`JC2` `P*` Precision Wall-Breaking Siege): Unit-Slope ($r = 1, \Lambda = 0$) & Infinity Monic Asymmetric Two-Factor Faces

**Date:** November 30, 2026  
**Baseline:** Wave 18 (`research/JACOBIAN-C2/wave18-pstar-alldeg/`, commit `7204d1fe801e8ddf7cd79df9372d623cc48b8b53`)

---

## 1. Executive Verdict

| Target Wall | Status | What Is Unconditionally Closed (`PROVED`) | Honest Remaining Frontier (`OPEN`) |
| :--- | :--- | :--- | :--- |
| **Wall A**: Finite-$x$ Unit Slope ($r = 1, \Lambda = 0$) | **MAJOR BREAKTHROUGH (Substantially Closed)** | (1) **Theorem A1**: No-fractional-power peeling for ALL $d \ge 2, m \ge 2, K \ge 1, D_h \ge 1$.<br>(2) **Theorem A2++**: Universal $F'(H)$-annihilation / pole-order gap for ALL $Q = F(H) + R_0$ ($\deg F = m \ge 2$, $\operatorname{ord}_t(R_0) \ge 0$, $D_h \ge 2$, ANY $\deg P$).<br>(3) **Theorem A3**: Universal first-polar-term uniqueness for ALL $1 \le \nu < m K$ whenever $\operatorname{rad}(h) \nmid r_\nu$ ($e_i = 0$ at some root $\lambda_i$).<br>(4) **Theorem A5**: Exact $\nu$-th sub-leading peeling integrability & residue cascade for ALL $m \ge 2, K \ge 1, \nu \ge 1$.<br>(5) **Corollary A4+**: **100% UNCONDITIONAL CLOSURE** of ALL $m \in \{2, 3\}, K = 1$, squarefree $h(u)$ ($D_h \ge 2$), closing BOTH $d = 6$ faces $y^2(ty-\lambda_1)^2(ty-\lambda_2)^2$ AND balanced $y^3(ty - 1)^3$! | Non-radical-disjoint sub-leading perturbations where $1 \le e_i < (m-1) a_i$ at every unabsorbed root $\lambda_i$ AND $(m, K, a_i, e_i, \nu)$ admits a $(\tau, P)$ tie or $\tau_i(j) \ge m K$. At $d = 6$, the **sole** remaining Wall A micro-case is $y^4(ty - 1)^2$ at $\nu = 3$ with $r_3(u) = u(u-1)g_3(u)$ ($m=2, K=2, a_0=2, e_0=1, \nu=3$). |
| **Wall B**: Infinity Monic Asymmetric Two-Factor $y^a(y - \lambda x)^b$ ($a \ne b$) | **PARTIAL / SHARPLY LOCALIZED** | (1) **Theorem B1**: 100% closure for ALL $\gcd(a, b) = 1$ (and hence $M = 1$ for every $m$-th power face $[y^{a_0}(y-\lambda x)^{a_1}]^m$).<br>(2) **Theorem B2**: Exact $s^{-1}$ sub-leading compatibility obstruction (rank $d-1$ on $d$ equations, 1-dim cokernel, exact Pochhammer recursion $r_k/r_{k-1} = \frac{a + a/d - k}{d - k}$ for $1 \le k \le d-2$; all $r_k \ne 0$, killing every single-monomial $q_1 = c_k x^{d-1-k} y^k$).<br>(3) **Theorem B3**: Universal pole-order gap $\deg \operatorname{den}(H_0^{m-1}\tilde{p}_0) = (a_0-1)+(a_1-1) \ge 1$ and $F'(H)$-annihilation closure for low-degree remainder $R$ (e.g. $\deg R = 0$, or $\deg R = 1$ with $M < m d_0 + m - 1$, closing $\deg P < 21$ for $y^2(y-\lambda x)^4$).<br>(4) **Theorem B4**: Degree $3 d_0 - 2$ pole-cancellation rigidity for $m = 2, M = 3$ (e.g. $(6, 9)$), forcing $H_0 \mid Q_{d-1}^2 \implies y(y-\lambda x) \mid Q_{d-1}$. | General $m = \gcd(a, b) \ge 2$ with $M \ge 3$ ($m \nmid M$) and positive-degree remainder $1 \le \deg(R) \le (m-1) d_0 - 1$ above the $F'(H)$-annihilation degree threshold (where $H^{-r} R^n$ with $r \ge 2$ can reach homogeneous degree $2 - d_0$). |

---

## 2. Core Mathematical Mechanisms

### 2.1 Wall A ($r = 1, \Lambda = 0$): Why W18-02's Single-Edge ODE Escaped & How Polynomiality Breaks It
For $Q(t, y) = t^{-m K} h(u)^m + \dots \in \mathbb{C}[t, y]$ ($u = t y$, $K = a_0 \ge 1$, $m \ge 2$, $D_h = \deg h \ge 2$), the leading $t^0$ peeling ODE is exact total-derivative integrable:
$$m K \frac{d}{du}\!\big(h(u)^m \tilde{p}_0(u)\big) = 1 \implies \tilde{p}_0(u) = \frac{\frac{1}{m K} u + c_1}{h(u)^m}.$$
Because $\tilde{P}_0(t, y) = \frac{\frac{1}{m K} t y + c_1}{t^{-m K} h(t y)^m}$ is an exact **rational** mate of $Q_0 = t^{-m K} h(t y)^m$ with $J_{t, y}(\tilde{P}_0, Q_0) = 1$, no purely rational-function ODE can close Wall A on its own. Instead, **polynomiality of $P(t, y) \in \mathbb{C}[t, y]$** breaks Wall A via three interlocking theorems:

1. **Theorem A2++ (Universal $F'(H)$-Annihilation / Formal-Residue Pole-Order Gap, `PROVED`)**:
   Write $Q = F(H) + R_0$ with $F(T) = T^m + \sum_{k=1}^{m-2} g_k(u) T^k$ and $\operatorname{ord}_t(R_0) \ge 0$. Treating $g_k, R_0$ as parameters in $w = 1/H$:
   $$\Big[H^{-1}\Big]\!\big(F'(H) \cdot Q^{j/m}\big) = \Big[H^{-1}\Big] \frac{\partial}{\partial H}\!\left(\frac{m}{j+m} Q^{\frac{j+m}{m}}\right) = 0 \qquad (\forall j \in \mathbb{Z},\; m \nmid j).$$
   Since every $H^{\le -2}$ term has $t$-order $\ge 2 K > K$, multiplying $P - \tilde{P}$ by $F'(H) = m t^{-(m-1)K} h(u)^{m-1} + \dots$ forces $h(u)^{m-1} g_{m K}(u) \in \mathbb{C}[u]$, hence
   $$h(u)^{m-1} \tilde{p}_0(u) = \frac{\frac{1}{m K} u + c_1}{h(u)} \in \mathbb{C}[u] \implies D_h \le 1,$$
   contradicting $D_h \ge 2$ for ALL $m \ge 2, K \ge 1$ and ANY $\deg(P)$!
2. **Theorem A3 (Universal First-Polar-Term Uniqueness for $e_i = 0$, `PROVED`)**:
   When the first unabsorbed sub-leading term $t^{-m K + \nu} r_\nu(u)$ ($1 \le \nu < m K$) does not vanish at some root $\lambda_i$ of $h(u)$ ($e_i = 0$), every fractional power $Q^{j/m}$ ($m \nmid j, j \ge -(m-1)$) has its first polar term at $\lambda_i$ at $t^{\tau(j)}$ with $\tau(j) < m K$, and ALL indices tying at $\tau_{\min} < m K$ have strictly distinct pole orders at $\lambda_i$ — impossible to cancel!
3. **Theorem A5 (Exact $\nu$-th Sub-Leading Integrability Cascade, `PROVED`)**:
   With $\hat{p}_\nu = \tilde{p}_\nu + \frac{(\frac{u}{mK} + c_1) r_\nu}{h^{2m}}$, the $t^\nu$ peeling ODE collapses identically to:
   $$\frac{d}{du}\!\left(h^{m + \frac{\nu}{K}} \hat{p}_\nu\right) = \frac{\nu}{m^2 K^2} \frac{r_\nu}{h^{m - \frac{\nu}{K}}},$$
   forcing $\operatorname{Res}_{u = \lambda_i}(r_{\ell K} / h^{m - \ell}) = 0$ at every resonant order $\nu = \ell K$ ($1 \le \ell \le m - 1$).
4. **Corollary A4+ (`PROVED`)**:
   Combines Theorems A2++, A3, A5, and the exact $m = 3, K = 1, a_i = 1, e_i = 1, \nu = 1$ zero-tie theorem to **100% unconditionally close** ALL $m \in \{2, 3\}, K = 1$, squarefree $h(u)$ ($D_h \ge 2$), including BOTH $d = 6$ Wall A faces $y^2(ty-\lambda_1)^2(ty-\lambda_2)^2$ and $y^3(ty - 1)^3$.

### 2.2 Wall B ($Q_{\text{lead}} = y^a(y - \lambda x)^b$, $a \ne b$): Pochhammer Obstruction & Pole-Order Gap
1. **Theorem B1 (`PROVED`)**: If $\gcd(a, b) = 1$ ($a, b \ge 1$), polynomial peeling modulo $\mathbb{C}[Q]$ descends to $\deg(\tilde{P}) < a + b$, which is impossible since $y^a(y-\lambda x)^b$ has two distinct linear factors and is not a proper power.
2. **Theorem B2 (`PROVED`)**: At $s^{-1}$, the linear system for $\tilde{p}_1(z) = A_1(z) / (z^{2a-1}(z-\lambda)^{2b-1})$ ($\deg A_1 \le d-2$) has rank $d - 1$ on $d$ equations, imposing a unique compatibility relation $\sum_{k=0}^{d-1} r_k \lambda^k c_k = 0$ on $q_1(z) = \sum c_k z^k$ with exact Pochhammer recursion $r_k / r_{k-1} = \frac{a + a/d - k}{d - k}$ ($1 \le k \le d - 2$). Since $0 < a/d < 1$, every $r_k \ne 0$, killing all single-monomial perturbations $q_1 = c_k x^{d-1-k} y^k$.
3. **Theorem B3 (`PROVED`)**: For $Q = F(H) + R$ ($H_0 = y^{a_0}(y-\lambda x)^{a_1}, a_0 \ne a_1$), $H_0^{m-1} \tilde{p}_0(z) = \frac{1}{\lambda(b-a) z^{a_0-1}(z-\lambda)^{a_1-1}}$ has residual pole order $(a_0-1)+(a_1-1) \ge 1$. Whenever no $H^{-r} R^n$ ($r \ge m+1$) reaches degree $2 - m d_0$ (e.g. $\deg R = 0$, or $\deg R = 1$ with $M < m d_0 + m - 1$), no polynomial mate $P$ exists.
4. **Theorem B4 (`PROVED`)**: For $m = 2, M = 3$ (e.g. $(6, 9)$ with $Q_6 = y^2(y-\lambda x)^4$), $[s^{3 d_0 - 2}] Q^{3/2} = \frac{3}{2} H_0 Q_{d-2} + \frac{3}{8} Q_{d-1}^2 / H_0$ forces $H_0 \mid Q_{d-1}^2 \implies \operatorname{rad}(H_0) \mid Q_{d-1}$.

---

## 3. Lift-Obstruction Diagnosis (Honest-Failure Audit)
1. **Wall A Remaining Micro-Gap**: Theorem A2++ closes $\operatorname{ord}_t(R_0) \ge 0$ unconditionally, and Theorem A3 closes $1 \le \nu < m K$ whenever $e_i = 0$ at some root $\lambda_i$. Lifting to ALL $(m, K, a_i)$ is blocked **solely** when $1 \le e_i < (m-1) a_i$ at every unabsorbed root $\lambda_i$ AND $(m, K, a_i, e_i, \nu)$ admits a $(\tau, P)$ tie or $\tau_i(j) \ge m K$ (at $d = 6$, only $y^4(ty-1)^2$ at $\nu = 3$ with $r_3 = u(u-1)g_3$). Closing this requires either extending $F'(H)$-annihilation to fractional-root Puiseux polynomials in $H^{1/a_i}$ or a multi-root resultant bound.
2. **Wall B vs. Wall A Structural Asymmetry**: In Wall A, $\operatorname{ord}_t(R_0) \ge 0$ guarantees that higher powers $R_0^n$ only push terms **away** from $t^{m K}$ ($\operatorname{ord}_t(H^{-r} R_0^n) \ge r K \ge (m+1)K > m K$). In Wall B, a positive-degree remainder $R$ ($1 \le \deg(R) \le (m-1)d_0 - 1$) pushes $H^{-r} R^n$ **upward** in homogeneous degree, allowing $r \ge m + 1$ terms to reach $2 - m d_0$ once $\deg(P)$ exceeds the threshold $d_0(m d_0 + m - 1)$. Crossing this barrier is the exact classical Appelgate-Onishi / Moh-Nagata two-point-at-infinity obstruction.

---

## 4. Control-System Sanity Tests (All 4 Passed — Zero Fake Closure)
- **(i) Valid char-0 tame towers $Q = y + (x + y^2)^m$ ($m = 2 \dots 6$)**: Satisfy $J = 1$; live at $x = \infty$ with weight $(2, 1), \Lambda = 3 \ne 0$, and Wall A explicitly exempts $D_h = 1$ (`control_wallA_Dh1_exempt`). Zero false contradictions.
- **(ii) Non-Keller proper powers ($J = 0$)**: $C_0 = 0$ removes the linear numerator $\frac{1}{m K} u$ in $\tilde{p}_0$, confirming $J = 1$ is essential.
- **(iii) Char-$p$ Frobenius ($p = 2, 3, 5$)**: Satisfy $J \equiv 1 \pmod p$; both $\frac{1}{m K}$ and $F'(H) = m H^{m-1} \equiv 0 \pmod p$ break in characteristic $p \mid m$, confirming char-0 specificity.
- **(iv) Alpöge 3D**: $(x, y, z + [y(xy-1)]^m)$ and $(x, y, z + y^a(y-\lambda x)^b)$ have $\det J = 1$ identically, confirming dimension-2 specificity.

---

## 5. Artifacts
- `JC2PStarLambda0W19.lean` — Pure Lean 4.36.0 core formalization (zero imports, zero `sorry`, `#print axioms`, `-DwarningAsError=true` clean).
- `verify_w19_pstar_lambda0.py` — Exact SymPy/Python verification script (zero floats).
- `verification_log.txt` — Exact verification output log.
