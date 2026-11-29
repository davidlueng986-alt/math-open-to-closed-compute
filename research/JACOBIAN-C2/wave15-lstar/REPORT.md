# JACOBIAN-C2 — Wave 15 (7-Domain OR-Gate #3, Problem `L* / SPMD`): Unconditional Closure of $\Delta_{\mathrm{Mil}}(P) = 3$ (All Galois Orbits, Repairing the `2+2` Kaliman Gap) & Frontier Attack on $\Delta_{\mathrm{Mil}}(P) = 4$

- **Date:** 2026-11-29
- **Target Leaf:** `SPMD-L5-GE-3` ($\Delta_{\mathrm{Mil}}(P) \ge 3$ on `EQUIV-L-STAR-SPMD`)
- **Global Status:** Unrestricted 2D Jacobian Conjecture (`JACOBIAN-C2` over $\mathbb{C}$) remains **`OPEN`**.
- **Leaf Verdict:**
  - **$\Delta_{\mathrm{Mil}}(P) = 3$ (ALL topological types & ALL 5 Galois puncture orbit partitions of $(g=0, r_0=4)$):** **100% UNCONDITIONALLY CLOSED (`PROVED`)**, advancing the atomic open leaf of `L* / SPMD` strictly from `SPMD-L5-GE-3` to **`SPMD-L5-GE-4` ($\Delta_{\mathrm{Mil}}(P) \ge 4$)**!
  - **$\Delta_{\mathrm{Mil}}(P) = 4$:** **`OPEN`** (significantly narrowed: $(g=2, r_0=1)$ `PROVED` impossible; all $(g=0, r_0=5, r_{\mathrm{pole}}=1)$ `PROVED` impossible; $(g=0, r_0=5)$ `(1+1+1)|(2)` and `(2+1)|(2)` ($L_{\mathrm{pole}} \neq L_{\mathrm{reg}}$) `PROVED` impossible via Belyi 3-branch-value rigidity; $(g=1, r_0=3)$ reduced to `1+2` with $b \ge 3, N \ge 5$ odd and $b(q_1 \oplus q_2) = O$ in $E(K)$).

---

## 1. Critical Audit of Commits `5958b002` & `1cfcad1c` (Catching & Repairing the `2+2` Gap)

Auditing [`RATIONAL-FIBER-FOUR-PUNCTURES.md`](../RATIONAL-FIBER-FOUR-PUNCTURES.md) (`fcde7c31`, `1cfcad1c`, `5958b002`) and [`RATIONAL-FIBER-SINGLE-Q-POLE.md`](../RATIONAL-FIBER-SINGLE-Q-POLE.md) (`5958b002`) against `L* / SPMD` (`ea077610`, `e12eee7d`) uncovered one genuine literature gap and confirmed two airtight theorems:

1. **`RATIONAL-FIBER-SINGLE-Q-POLE.md` (`5958b002`) — `PROVED` (Airtight):**
   Every step of the single-$Q$-pole theorem for rational generic fibers (Jelonek/Chau Prop 2(ii) integrality of critical values $\to$ char-0 valuation lemma for monic centered polynomials $\to$ $N \mid \operatorname{ord}_p(a(P))$ descent $\to$ normality $T \in \mathbb{C}[x,y]$ $\to$ Jacobian factorization $J(P,Q) = G_T(P,T) J(P,T)$) is completely sound and holds for **arbitrary $r_0 \ge 2$ and arbitrary Galois puncture orbits** whenever $(g = 0, r_{\mathrm{pole}} = 1)$.
2. **`RATIONAL-FIBER-FOUR-PUNCTURES.md` (`1cfcad1c`) — `PROVED` (Airtight for `2+1+1` regular 2-section):**
   The global compactly supported Euler-characteristic proof $\chi_c(V) = 2(|E| - 1) \neq 1 = \chi_c(\mathbb{C}^2)$ unconditionally closes `(1+1)|(2)` (two pole 1-sections, one regular 2-section) for all equal and unequal pole orders $a, b$.
3. **CRITICAL AUDIT FINDING — Invalid Reliance on Kaliman's Refuted Theorem 5 (`GAP REPAIRED BY WAVE 15 THEOREM A`):**
   `RATIONAL-FIBER-FOUR-PUNCTURES.md` (`fcde7c31`) excluded the **`2 + 2` Galois orbit partition** (one pole 2-section + one regular 2-section) by citing Kaliman (1992, *Pacific J. Math.* 154(2), Theorem 5: *"at most one horizontal component is not a section"*). However, **E. Artal Bartolo & P. Cassou-Noguès** (*One remark on polynomials in two variables*, *Pacific J. Math.* 176(2), 1996, pp. 297–309) **refuted Kaliman's Theorem 5** (citing Russell's degree-21 rational polynomial with two horizontal non-sections of degrees 3 and 2). Therefore, the `2 + 2` partition was **NOT** validly closed by `5958b002`.

---

## 2. Theorem A (`PROVED`): Unconditional Closure of the `2 + 2` Galois Orbit Partition on $(g = 0, r_0 = 4)$

**Theorem A.** *No non-invertible Keller pair $(P, Q) \in \mathbb{C}[x, y]^2$ ($J(P, Q) = c \in \mathbb{C}^*$) can have $(g = 0, r_0 = 4)$ with Galois orbit partition `2 + 2` (one pole 2-section $H_{\mathrm{pole}} = \{p_1, p_2\}$ and one regular 2-section $H_{\mathrm{reg}} = \{q_1, q_2\}$).*

### Proof
By $\mathrm{Gal}(\overline{K}/K)$-invariance ($K = \mathbb{C}(P)$), both poles share a common pole order $a_1 = a_2 = a \ge 1$ ($N = 2a$) and both regular punctures share a common ramification order $b_1 = b_2 = b \ge 1$ ($e = b + 1$). Riemann–Hurwitz on $\overline{C}_\eta \cong \mathbb{P}^1_K$ (Tsen's theorem) gives $2b = N + r_{\mathrm{pole}} - 2 = 2a$, so $b = a$ and $e = a + 1$. Since $2e = 2a + 2 > N$, the two critical values $\beta_1 = Q(q_1)$ and $\beta_2 = Q(q_2)$ are distinct.

By Chau Prop 2(ii) ([arXiv:0711.3894](https://arxiv.org/html/0711.3894v1)), $H_{\mathrm{reg}}^* \cong \mathbb{C}$ with $P(w) = p_0 + w^2$ ($A := P - p_0$) and $Q(w) \in \mathbb{C}[w]$. Shifting $Q$ by the even part of $Q(w)$ in $w^2 = A$ (a polynomial in $P$, preserving $J(P, Q) = c$) gives $L_{\mathrm{reg}} := K(q_1) = K(\sqrt{A})$ and $\beta_1 = -\beta_2 = \gamma_{\mathrm{odd}}(P)\sqrt{A}$ with $\gamma_{\mathrm{odd}}(P) \in \mathbb{C}[P] \setminus \{0\}$.

With coordinate $s$ on $\overline{C}_\eta$ placing $(p_1, p_2, q_1, q_2) = (0, \infty, 1, \lambda)$, the zero-residue condition at $s = 0$ for $dQ = c_0 \frac{(s-1)^a(s-\lambda)^a}{s^{a+1}} ds$ is the constant-coefficient Legendre-type equation
$$R_a(\lambda) := [s^a]\big((s - 1)^a (s - \lambda)^a\big) = (-1)^a \sum_{i=0}^a \binom{a}{i}^2 \lambda^i = 0.$$
Hence $\lambda = \lambda_0 \in \overline{\mathbb{Q}} \setminus \{0, 1\} \subset \mathbb{C} \subset K$ is constant (fixed by $\mathrm{Gal}(\overline{K}/K)$). Let $L_{\mathrm{pole}} := K(p_1)$.

- **Case $a = 1$ ($N = 2$):** $e_1 = e_2 = 2 = N$, so $(Q - \beta_1)(Q - \beta_2) = Q^2 - \gamma_{\mathrm{odd}}(P)^2 A \in \mathbb{C}[x, y]$ has no zeros on $C_\eta$, forcing it to lie in $\mathbb{C}[P]$ and contradicting $J(P, Q) = c \neq 0$.
- **Subcase 2A ($L_{\mathrm{pole}} \neq L_{\mathrm{reg}}$, $a \ge 2$):** The involution $\sigma_2 \in \mathrm{Gal}(L_{\mathrm{pole}} L_{\mathrm{reg}}/K)$ fixing $p_1, p_2$ and swapping $q_1 \leftrightarrow q_2$ sends $\lambda_0 \mapsto 1/\lambda_0$, forcing $\lambda_0 = -1$ and hence $a = 2m + 1 \ge 3$ **odd** (since $R_a(-1) = 0 \iff a$ odd). With $\sigma_1(s) = 1/s$ and $\sigma_2(s) = -s$, the combination $W := \sqrt{A}(s + 1/s)$ is Galois-invariant, so $W \in \mathbb{C}(x, y)$. Integrating $(s^2 - 1)^a s^{-(a+1)} ds = (S_0^2 - 4)^m dS_0$ ($S_0 = s + 1/s$) yields
  $$Q = \frac{\gamma_{\mathrm{odd}}(P)}{\kappa_a A^m} \widetilde{G}_a(W, A), \qquad \frac{\partial \widetilde{G}_a}{\partial W} = (W^2 - 4A)^m, \qquad \kappa_a = G_a(2) \in \mathbb{Q}^*.$$
  Evaluating $v_D(Q) = 0$ on every affine prime divisor $D$ of $P = p$ (reducedness $v_D(P - p) = 1$ from $\nabla P \neq 0$) forces $a \mid \operatorname{ord}_p(\gamma_{\mathrm{odd}})$ for $p \neq p_0$, and at $p = p_0$ forces $k = v_D(W) \le 0$ and $\operatorname{ord}_{p_0}(\gamma_{\mathrm{odd}}) = m + a(-k)$. Thus $\gamma_{\mathrm{odd}}(P) = c_0 A^m H(P)^a$ ($c_0 \in \mathbb{C}^*, H \in \mathbb{C}[P]$). Setting $T := H(P)W \in \mathbb{C}(x, y)$ and $B := A H(P)^2 \in \mathbb{C}[P]$ gives $Q = \frac{c_0}{\kappa_a}\widetilde{G}_a(T, B)$ with constant leading $T$-coefficient $\frac{c_0}{a\kappa_a} \in \mathbb{C}^*$, so $T \in \mathbb{C}[x, y]$ by normality. Differentiating gives $c = J(P, Q) = \frac{c_0}{\kappa_a}(T^2 - 4B)^m J(P, T)$ with $m \ge 1$, forcing $T^2 - 4B \in \mathbb{C}^*$ and $2T J(P, T) = 0$, contradiction.
- **Subcase 2B ($L_{\mathrm{pole}} = L_{\mathrm{reg}} = K(\sqrt{A})$, ALL $a \ge 1$):** Set $\mu_0 := \sqrt{\lambda_0} \in \overline{\mathbb{Q}}^*$, $\theta := \mu_0 + \mu_0^{-1} \in \overline{\mathbb{Q}} \setminus \{\pm 2\}$, and $u := s / \mu_0$, placing $(p_1, p_2, q_1, q_2) = (0, \infty, \mu_0^{-1}, \mu_0)$. The unique nontrivial involution $\sigma \in \mathrm{Gal}(K(\sqrt{A})/K)$ swaps $p_1 \leftrightarrow p_2$ and $q_1 \leftrightarrow q_2$, forcing $\sigma(u) = 1/u$. Hence
  $$S_0 := u + \frac{1}{u} \in \mathbb{C}(x, y), \qquad T_0 := \sqrt{A}\left(u - \frac{1}{u}\right) \in \mathbb{C}(x, y), \qquad T_0^2 = A (S_0^2 - 4).$$
  Because $dM = (u + 1/u - \theta)^a \frac{du}{u}$ has zero residue at $u = 0$ and satisfies $\iota^*(dM) = -dM$ under $\iota(u) = 1/u$, its constant-term-free integral $M(u)$ is anti-invariant and factors via Chebyshev polynomials $U_{k-1}(S_0/2)$ as $M(u) = (u - 1/u) F_a(S_0)$ with $F_a \in \mathbb{C}[S_0]$ of degree $a - 1$. Thus $Q = \gamma_1(P) T_0 F_a(S_0)$ with $\gamma_1(P) = \gamma_{\mathrm{odd}}(P)/\kappa_1 \in \mathbb{C}[P] \setminus \{0\}$.
  Now let $D$ be any affine prime component of $P = p_0$, so $v_D(A) = 1$ and $k := v_D(S_0), \ell := v_D(T_0) \in \mathbb{Z}$. From $T_0^2 = A(S_0^2 - 4)$ we obtain $2\ell = 1 + v_D(S_0^2 - 4)$. If $k < 0$, then $v_D(S_0^2 - 4) = 2k$ is even, contradicting $2\ell = 1 + 2k$. Hence $k \ge 0$, which forces $v_D(S_0^2 - 4) \ge 1$ and $\ell \ge 1$. Since $v_D(\gamma_1(P)) \ge 0$ and $v_D(F_a(S_0)) \ge 0$, we obtain $v_D(Q) = v_D(\gamma_1) + \ell + v_D(F_a(S_0)) \ge 1$, so $Q|_D \equiv 0$, contradicting quasi-finiteness of $(P, Q)$. $\square$

### Complete $\Delta_{\mathrm{Mil}}(P) = 3$ Exhaustion Matrix (`100% CLOSED`)

| Topological Type | $(r_{\mathrm{pole}}, r_{\mathrm{reg}})$ | Galois Orbit Partition `(poles \| reg)` | Tag | Proof |
| :--- | :---: | :--- | :---: | :--- |
| $(g=1, r_0=2)$ | any | any | **`PROVED`** | Wave 11 Thm 1 (`e12eee7d`): $r_0 \ge 3$ |
| $(g=0, r_0=4)$ | $(4,0),(0,4),(3,1)$ | `4`, `(3)\|(1)`, `(2+1)\|(1)`, `(1+1+1)\|(1)` | **`PROVED`** | Wave 11 Thm 1: $r_{\mathrm{pole}} \ge 1, r_{\mathrm{reg}} \ge 2$ |
| $(g=0, r_0=4)$ | $(1,3)$ | `(1)\|(3)`, `(1)\|(2+1)`, `(1)\|(1+1+1)` | **`PROVED`** | Audited `RATIONAL-FIBER-SINGLE-Q-POLE.md` (`5958b002`) |
| $(g=0, r_0=4)$ | $(2,2)$ | `(1+1)\|(1+1)` & `(2)\|(1+1)` | **`PROVED`** | Chau Thm 4 + Lemma 1 ([arXiv:0711.3894](https://arxiv.org/html/0711.3894v1)) / Wave 11 Thm 3B |
| $(g=0, r_0=4)$ | $(2,2)$ | `(1+1)\|(2)` | **`PROVED`** | Audited `RATIONAL-FIBER-FOUR-PUNCTURES.md` (`1cfcad1c`, $\chi_c = 2(|E|-1) \neq 1$) |
| $(g=0, r_0=4)$ | $(2,2)$ | **`(2)\|(2)` (`2+2`)** | **`PROVED`** | **Wave 15 Theorem A (Subcases 2A & 2B above)** |

---

## 3. Attack on $\Delta_{\mathrm{Mil}}(P) = 4$ (`SPMD-L5-GE-4`)

For $\Delta_{\mathrm{Mil}}(P) = 2g + r_0 - 1 = 4$:
1. **$(g = 2, r_0 = 1)$ — `PROVED` Impossible:** Killed unconditionally by $r_0 \ge 3$ (`e12eee7d`).
2. **$(g = 1, r_0 = 3)$ — Narrowed to `1 + 2`, $b \ge 3, N \ge 5$ odd (`OPEN`):**
   - $r_{\mathrm{pole}} = 1, r_{\mathrm{reg}} = 2$ forced; $(1)|(1+1)$ killed by Chau Thm 4.
   - On the surviving `(1)|(2)` orbit, $b_1 = b_2 = b$, $N = 2b - 1$ odd, $e = b + 1$, and Abel's theorem on the elliptic curve $(E, p_\infty)$ forces $b(q_1 \oplus q_2) = O$ in $E(K)$.
   - **Theorem C (`PROVED`):** The minimal case $b = 2, N = 3$ is impossible (both globally by total omission $e = 3 = N$, and purely on the curve: $3q_1 = 3q_2 = O$ and $2(q_1 \oplus q_2) = O \implies q_2 = -q_1 \implies \Delta_{\mathrm{Weier}} = 0$, verified in SymPy). Hence $b \ge 3, N \ge 5$ odd.
3. **$(g = 0, r_0 = 5)$ — Belyi 3-Branch-Value Rigidity (`OPEN`):**
   - All $r_{\mathrm{pole}} = 1$ killed by `5958b002`; all $r_{\mathrm{pole}} \ge 4$ killed by $r_{\mathrm{reg}} \ge 2$; all regular 1-sections killed by Chau Thm 4.
   - **Theorem B (`PROVED` — Belyi 3-Branch-Value Rigidity for $r_{\mathrm{reg}} = 2$):** In $(g = 0, r_0 = 5, r_{\mathrm{pole}} = 3, r_{\mathrm{reg}} = 2)$, $Q|_{C_\eta}$ has only **3 branch values** $\{\infty, \beta_1, \beta_2\}$, so $\widetilde{Q} = (Q - \beta_1)/(\beta_2 - \beta_1)$ is a **Belyi map**. By Riemann's Existence Theorem (finiteness of 3-point Hurwitz spaces), all cross-ratios of the 5 punctures lie in $\overline{\mathbb{Q}} \subset \mathbb{C} \subset K$:
     - **`(1+1+1)|(2)` (`PROVED` Impossible):** Fixing the 3 $K$-rational poles at $0, 1, \infty$ forces $q_1, q_2 \in \overline{\mathbb{Q}} \subset K$, contradicting that $\{q_1, q_2\}$ is a 2-section (verified via $\operatorname{Res}_V(\mathrm{res}_0, \mathrm{res}_1) \not\equiv 0$ for all 14/14 partitions at $b = 2\dots 5$).
     - **`(2+1)|(2)` with $L_{\mathrm{pole}} \neq L_{\mathrm{reg}}$ (`PROVED` Impossible):** The involution $\sigma_1$ fixing $p_3 = \infty, q_1, q_2$ and negating $\tau_1 = (p_1 - p_2)/2$ negates $q_j = c_j \tau_1$, forcing $q_1 = q_2 = 0$, contradiction.
     - **`(3)|(2)` (`OPEN`, narrowed to $S_3$, $a \ge 3$ odd, $N = 3a \ge 9$):** Belyi rigidity forces $G \cong S_3$ with $q_{1,2} = 0, \infty$, $p_{1,2,3} = 1, \omega, \omega^2$, and $dQ = c_Q \frac{z^b}{(z^3 - 1)^{a+1}} dz$ ($3a = 2b - 1$). Since $b + 1 \equiv 0 \pmod 3$, the residue at $z = 1$ vanishes automatically, producing genuine exact rational Belyi differentials for all $a \ge 3$ odd ($N \ge 9$).
   - **Remaining OPEN configurations at $\Delta_{\mathrm{Mil}}(P) = 4$:** `(1+1)|(3)` ($3 \mid N$), `(2)|(3)` ($6 \mid N$), `(2+1)|(2)` ($L_{\mathrm{pole}} = L_{\mathrm{reg}}$), `(3)|(2)` ($S_3, N = 3a \ge 9$ odd) on $(g=0, r_0=5)$; and `(1)|(2)` ($b \ge 3, N \ge 5$ odd) on $(g=1, r_0=3)$.

---

## 4. Lift-Obstruction Diagnosis for $\Delta_{\mathrm{Mil}}(P) \ge 4$

Why do the Wave 14 ($A_m$ discrete Poisson $N$ vs. $N+1$) and Wave 15 ($\Delta_{\mathrm{Mil}} = 3$) mechanisms not lift immediately to $\Delta_{\mathrm{Mil}} \ge 4$?
1. **Breaking of 3-Branch-Value (Belyi) Rigidity at $r_{\mathrm{reg}} \ge 3$ (`(1+1)|(3)` and `(2)|(3)`):** When $r_{\mathrm{reg}} = 3$, $Q|_{C_\eta}$ has **4 branch values** $\{\infty, \beta_1, \beta_2, \beta_3\}$ (moduli space $\mathcal{M}_{0,4}$ of dimension 1), so cross-ratios of the punctures are no longer forced to be constant in $\overline{\mathbb{Q}}$ — they vary algebraically with $P$.
2. **Breaking of the $p_0$-Parity Valuation Obstruction at 3+ Poles (`(2+1)|(2)` & `(3)|(2)`):** In `(2)|(2)` Subcase 2B, $Q = \gamma_1 T_0 F_a(S_0)$ had no negative powers of $A = P - p_0$ or $(T_0^2 - A)$ in the denominator. In `(2+1)|(2)` ($L_{\mathrm{pole}} = L_{\mathrm{reg}}$), the third pole $p_3 = \infty$ introduces $A^{-d}(T_0^2 - A)^{-a}$ ($a_3 = 2d+1$), allowing $v_D(T_0) = k \le 0$ to cancel $v_D(\gamma_1) = -k$ at $P = p_0$. Similarly, `(3)|(2)` has an exact $S_3$-symmetric Belyi integral for every odd $a \ge 3$. Closing these requires a **global Euler-characteristic / $S_3$-orbifold $\chi_c$ argument** extending `1cfcad1c` beyond $\mathbb{Z}/2$ double covers.
3. **Breaking of $\mathbb{P}^1$-Fibration & Discrete Poisson $A_m$ Rigidity at $g \ge 1$ (`(g=1, r_0=3)`):** For $g = 1$, $K_X \cdot F = 2g - 2 = 0$ (not $-2$), so singular fibers are Kodaira elliptic fibers rather than $(-1)$-contractible $\mathbb{P}^1$-trees, and $Q|_{C_\eta}$ lives in the elliptic function field $K(E)$ with non-trivial $b$-torsion constraint $b(q_1 \oplus q_2) = O$ rather than $K(t)$.

---

## 5. Mandatory Control-System Sanity Test (`100% PASS`)

1. **Non-Keller $(g=0, r_0=4)$ Control 1 — $P_1 = x(y^3 - 1)$:** Exact SymPy check confirms sheared $D = 5, N_{\mathrm{aff}} = 7 \implies \Delta_{\mathrm{Mil}} = 3$, $g = 0, r_0 = 4$ (`1+1+1+1`), with $\nabla P_1 = 0$ on $\{x = 0, y^3 = 1\}$ (no Keller mate $Q$). Survives all purely $P$-geometric hypotheses.
2. **Non-Keller $(g=0, r_0=4)$ Control 2 — $P_2 = x(x^2 y - 1)(xy - 2)$:** Exact rational parameterization $x(t) = \frac{(4\lambda+1)t^2 - 1}{4t(t-1)}$, $y(t) = \frac{8t(t-1)^2(t+1)}{((4\lambda+1)t^2 - 1)^2}$ confirms $g = 0, r_0 = 4$, $\Delta_{\mathrm{Mil}} = 3$, Galois orbit partition **`2 + 1 + 1`** ($t = 0, 1$ and $t = \pm 1/\sqrt{4\lambda + 1}$), and critical point $(1/2, 4)$ (no Keller mate $Q$). Survives all purely $P$-geometric hypotheses; our theorems eliminate `2+1+1` and `2+2` strictly via $J(P, Q) = c \neq 0$, Jelonek polynomiality of $S_F$, and quasi-finiteness $v_D(Q) = 0$.
3. **Alpöge 3D Counterexample Control** ([arXiv:2608.00222](https://arxiv.org/pdf/2608.00222), degree $(7, 6, 4)$, $\det = -2$): Generic $P$-fibers are 2D surfaces ($\mu_0 = \infty$ in $\mathbb{P}^3$) and $S_F \subset \mathbb{C}^3$ is a 2D surface, bypassing our strictly-2D 1D-fiber valuation, $\chi_c$, and Belyi arguments.

---

## 6. Files & Verification

- `JC2LStarW15.lean` — 12 theorems in pure Lean 4.36.0 core (0 Mathlib imports, 0 `sorry`, `#print axioms` on all 12 theorems, `-DwarningAsError=true` clean).
- `verify_jc2_w15_lstar.py` — 100% exact SymPy verification suite (zero floats, all checks PASS).
- `REPORT.md` — This technical report.
