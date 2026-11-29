# JACOBIAN-C2 — Wave 15 (7-Domain OR-Gate #4): Problem `A1-S` (`EQUIV-A1-S-WEYL-FROBENIUS`)

- **Date:** November 29, 2026
- **Target Leaf:** `A1S-S-OPEN` ($\deg_y(Q) = 3$ & General $\deg_y(Q) \ge 3$ Single-Prime $\mathrm{Mat}_p(\overline{\mathbb{F}}_p)$-Irreducibility $\dim V_{c,a,p} = p$ / $S_c = \emptyset$)
- **Baselines Built Upon (NOT Re-Proved):**
  - Wave 10 Agent 6 (`1ce40744`): Strictly-2D 6-way equivalence `E1–E6` (`A1-S ⟺ JC_2`), mod-$p^2$ Weyl–Frobenius Tower `S_3`, and Alpöge 3D separation.
  - Wave 11 Agent 6 (`b8119619`): Exact $V_{c,a,p} \leftrightarrow W_p(F)$ coupling and 100% $\deg_y(Q) = 2$ closure.
  - Wave 11 Agent 5 (`cdf56386`): Unconditional $\deg_y(Q) \le 3$ closure on `P*`, Coprime/Prime-Degree Monic-$x$ Rigidity, and Full Monic Quartic-$x$ ($\deg_x(P) = 4$).
- **Global Status:** **`OPEN`** (unrestricted $\mathrm{JC}_2$ / general $\deg_y(Q) \ge 4$ remains open; every claim below is strictly tagged `PROVED`, `CONDITIONAL`, `REFUTED`, or `OPEN`).
- **Artifacts:**
  - Pure Lean 4.36.0 core formalization: [`JC2A1SW15.lean`](./JC2A1SW15.lean) (13 axiom-audited theorems, zero external imports, zero `sorry`, clean for `-DwarningAsError=true`; ready for coordinator batch Lean CI).
  - Exact SymPy verification suite (ZERO floats): [`verify_jc2_a1s_w15.py`](./verify_jc2_a1s_w15.py) — **100% PASS** (see [`verification_log.txt`](./verification_log.txt)).

---

## 1. Epistemic Status Ledger

| Result | Epistemic Tag | Exact Scope & Mechanism |
| :--- | :---: | :--- |
| **Theorem W15-1:** Unconditional $\deg_y(Q) \le 3$ Closure on `A1-S` | `PROVED` | Cross-pollinating Wave 11 Agent 5 (`cdf56386`) with `A1-S` (`1ce40744`, `b8119619`) closes **100% of $\deg_y(Q) \le 3$** (arbitrary $d_P, d_Q$; by symmetry all $\min(\deg_x P, \deg_y P, \deg_x Q, \deg_y Q) \le 3$): $F \in \mathrm{Aut}(\mathbb{C}^2)$, $S_c = \emptyset$ ($\forall c \in \mathbb{C}$), $H^1_{\mathrm{dR}}(C_c) = 0$, $\dim_{\overline{\mathbb{F}}_p} V_{c,a,p} = p$ (irreducible $\mathrm{Mat}_p(\overline{\mathbb{F}}_p)$-module at every good prime $p$), and $W_{c,a,p}(x) \le W_p(F) = \deg_y(Q) \le 3$ (via exact coordinate identity $\deg_P(X(P, Q)) = \deg_y(Q)$). Also closes all monic prime-degree-$y$ and all monic $\deg_y(Q) = 4$ maps on `A1-S`. |
| **Theorem W15-2:** All-Degree Simple-Root-Edge Newton Descent & Non-Monic $\deg_y(Q) = 4$ Closure Away from Finite-$x$ Case-4 Collision | `PROVED` | **New Theorem beyond Wave 11 Agent 5.** (a) For **any** $m = \deg_y(Q) \ge 3$ with $d_m \ge 1$, if all finite-$x$ punctures are $P$-regular (automatic when $\gcd(a_m, a_{m-1}) = 1$, where every root $x_0$ of $a_m$ of order $r$ yields a finite Jelonek place $P(q) \in S_c$ with exact ramification $f_q = (m - 2)r + 1 \ge m - 1$) and the active infinity branch sits on a simple-root Newton edge, then $-1 < \alpha < 0$ and $\tilde{d}_k \le k - 1$ ($k = 1 \dots m$), forcing $\deg_x(\tilde{Q}) \le m - 1$. (b) At **$m = 4$**, the unique fractional-slope multiple-root infinity edge $f_{\text{edge}}(Y) = c_4(Y^2 - \beta)^2$ satisfies the balancing bound $\mu \ge \frac{d_4}{2} + \alpha$ (since $f_{\text{edge}}''(\pm\sqrt{\beta}) = 8\beta c_4 \neq 0$), which kills all $\alpha \ge \frac{1}{2}$ ($\mu \ge 1$) and forces the unique survivor $(\alpha = -\frac{1}{2}, d_4 = 2, E = 0) \implies \deg_x(\tilde{Q}) = 2$ (killed by $\deg \le 2$). (c) At finite $x_0$ with $a_4(x_0) = a_3(x_0) = 0$ (necessarily $a_2(x_0) \neq 0$ by codimension-2 non-degeneracy), Cases 1–3 ($r_4 > 2 r_3$, $r_4 < 2 r_3$, or $r_4 = 2 r_3$ with $c_3^2 \neq 4 c_4 a_2(x_0)$) all force $\operatorname{ord}_t(Q_y) < 0$ ($dP$ holomorphic). Thus **ALL $\deg_y(Q) = 4$ maps are unconditionally closed on `A1-S`** except the codimension-1 finite-$x$ double-root collision ($r_4 = 2s, r_3 = s, c_3^2 = 4 c_4 a_2(x_0)$). |
| **Conditional All-Degree Closure** | `CONDITIONAL` | Assuming (i) finite-$x$ $P$-regularity and (ii) simple-root infinity edges at each step, inductive descent closes all $m = \deg_y(Q) \ge 4$ on `A1-S`. |
| **Pure Local $p$-Curvature / Mod-$p^2$ Obstruction Without 2D Embedding** | `REFUTED` | Refuted by Alpöge 3D (`V_{4,3,2,5}` has $\dim = 15 = 3 \cdot 5$, $[\Delta, T] = I_{15}$, $\Delta^5 = 0$, $(-\Theta_P)^5 = 0$, $L_x(t) = 27 t^2 + 310 t - 19941$): local $p$-curvature vanishing and the entire Weyl–Frobenius tower hold identically on reducible 3D sliced curves. |
| **General $\deg_y(Q) \ge 4$ (Case-4 Collision) & Unrestricted $S_c = \emptyset$** | `OPEN` | Remains open; sharp Lift-Obstruction Diagnosis given in §2. |

---

## 2. Sharp Lift-Obstruction Diagnosis for General $\deg_y(Q) \ge 4$ & $S_c = \emptyset$

1. **Exact Finite-$x$ Obstruction at $\deg_y(Q) = 4$ (Case-4 Double-Root Collision):**
   When $a_4(x_0) = a_3(x_0) = 0$, $a_2(x_0) \neq 0$, $r_4 = 2s$, $r_3 = s$, and $c_3^2 = 4 c_4 a_2(x_0)$, the finite-$x$ edge polynomial $c_4 Y^2(Y - \gamma)^2$ has a double root at $Y = \gamma \neq 0$. On the explicit witness $Q_{\text{obs}} = (x y^2 - y)^2 + x$ ($r_4 = 2, r_3 = 1, c_4 = 1, c_3 = -2, a_2(0) = 1$), $Q_y(x, 1/x) \equiv 0$ cancels at leading order and along the exact branch $y = (1 + \sqrt{1 + 4x\sqrt{c - x}})/(2x)$ we get $\operatorname{ord}_x(Q_y) = 0$ (breaking Cases 1–3's $\operatorname{ord}_x(Q_y) \le -1$). This permits $dP = dx/Q_y$ to acquire a pole at the finite-$x$ puncture $(x_0, \infty)$ instead of at $x = \infty$, breaking the infinity-shear descent.
2. **Higher-Degree Infinity Multiple-Root Obstruction ($\deg_y(Q) \ge 5$):**
   At $m \ge 5$, higher-order multiple roots $(Y^k - \beta)^r$ ($r \ge 3$) on fractional-slope infinity edges weaken the balancing lower bound to $\mu \ge \frac{E - r \alpha}{r}$, which no longer forces $\deg_x(\tilde{Q}) \le m - 1$ without resolving deep Puiseux sub-branches.
3. **Why Local $p$-Curvature / Dixmier–Tsuchimoto / Belov-Kanel–Kontsevich (BKK) Alone Cannot Close `A1S-S-OPEN`:**
   - Local $p$-curvature vanishing ($D_P^p = 0$, $(-\Theta_P)^p = 0$) and the $\mathrm{Mat}_p(\overline{\mathbb{F}}_p)$-module structure on $V_{c,a,p}$ are intrinsic to the 1D curve $C_c$ and its étale map $P|_{C_c}$; as Alpöge 3D proves, they hold identically when $N = 3$ ($\dim V_{4,3,2,5} = 15 = 3 \cdot 5$, $S_{34,-2} \neq \emptyset$).
   - By Tsuchimoto (2005) and Belov-Kanel–Kontsevich (2007), the Dixmier Conjecture $\mathrm{DC}_1$ ($A_1(\mathbb{C})$-endomorphism surjectivity) is stably equivalent to $\mathrm{JC}_2$ via reduction mod $p$ and ultraproducts, where the missing global ingredient is **2D plane-curve embedding rigidity** of $C_c = \{Q(x, y) = c\} \subset \mathbb{A}^2$ (controlling global Newton-Puiseux / $\mathbb{P}^2$-blow-up boundary divisors so no finite Jelonek place $q \in \overline{C_c} \setminus C_c$ can balance a pole at infinity).

---

## 3. Mandatory Control-System Sanity Tests (`verify_jc2_a1s_w15.py` — 100% PASS)

1. **(i) Alpöge 3D Counterexample ($P_3, Q_3, R_3$, $\det J = -2$):**
   - Exact Gröbner basis over $\mathbb{F}_5$ on $V_{4,3,2,5}$ yields explicit $15 \times 15$ matrices $(T, \Delta)$ with $\dim V = 15 = 3 \cdot 5$, $[\Delta, T] = I_{15}$, $\Delta^5 = 0$, $T^5 = 2 I_{15}$, $\mathrm{rank}_{\mathbb{F}_5}(\Delta) = 12$, $\text{nullity} = 3$, and $W_{\text{fiber}}(x, y, z) = (2, 4, 4)$.
   - Exact elimination gives Jelonek leading polynomial $L_x(t) = 27 t^2 + 310 t - 19941$ ($\mathrm{disc} = 2249728 \neq 0$, $L_x(1) \equiv 0 \pmod{13}$).
2. **(ii) Non-Keller Char-0 Plane Curves with $S_c \neq \emptyset$:**
   - $Q = x y^3 + y^2 + 1, P = x$: exact elimination gives $L_y(t) = t$ ($S_5 = \{0\} \neq \emptyset$).
   - $Q = x(x y - 1), P = y$: exact elimination gives $L_x(t) = t$ ($S_2 = \{0\} \neq \emptyset$).
3. **(iii) Valid Char-0 Tame Keller Maps with $\deg_y(Q) = 3, 4$ (Zero False Contradictions):**
   - $\deg_y(Q) = 3$: $P = -(y + x^2), Q = x + (y + x^2)^3$ ($\det J = 1$, $S_c = \emptyset$, $\dim V_{1,2,5} = 5$, $\mathrm{rank}(\Delta) = 4$, nullity $= 1$, $W_{\text{fiber}}(x) = 3 = \deg_y(Q)$).
   - $\deg_y(Q) = 4$ (single-shear): $P = -(y + x^2), Q = x + (y + x^2)^4$ ($\det J = 1$, $S_c = \emptyset$, $\dim V_{1,2,5} = 5$, $\mathrm{rank}(\Delta) = 4$, nullity $= 1$, $W_{\text{fiber}}(x) = 4 = \deg_y(Q)$).
   - $\deg_y(Q) = 4$ (two-shear, $\deg_x(Q) = 8$): $u = y + x^2, P = x + u^2, Q = u + (x + u^2)^2$ ($\det J = 1$, exact inverse $X(P, Q) = P - (Q - P^2)^2$ with $\deg_P(X) = 4 = \deg_y(Q)$, $S_c = \emptyset$).

---

## 4. Reproducibility

```bash
python3 research/JACOBIAN-C2/wave15-a1s/verify_jc2_a1s_w15.py
```
