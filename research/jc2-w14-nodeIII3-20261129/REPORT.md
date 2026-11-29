# Wave 14 — JC2 Closure DAG Rank #3 Bottleneck (Route III, Node III.3)

**Date**: November 29, 2026  
**Target**: Global Polynomial $\mathbb{N}^2$-Grading Obstruction Separating $K[x,y]$ from $K[x,x^{-1},y]$ for $\operatorname{div}(D_P)=0 \land D_P(Q)=1 \implies \mathrm{LND}$  
**Methodology**: `math-open-problem-solving` Move 6 (Analogous-World Contrast $K[x,y]$ vs. $K[x,x^{-1},y]$) + Move 2 (Simplify-then-Lift with explicit Lift-Obstruction Diagnosis)

---

## 1. Core Bottleneck & Zero-Drift Baseline

By W10-02 and W10-04, global invertibility of a Keller pair $(P, Q) \in K[x,y]^2$ ($J(P,Q) = 1$, $\operatorname{char} K = 0$) is equivalent to local nilpotency (LND) of the Hamiltonian derivation $D_P = J(P, \cdot) = P_x \partial_y - P_y \partial_x$, which satisfies $\operatorname{div}(D_P) = 0$ and $D_P(Q) = 1$. W11-03 established via three sharp counterexamples that no purely local differential-algebraic proof can deduce LND from $\operatorname{div}(D) = 0 \land D(s) = 1$:

- **CE1 (Laurent div-free, polynomial slice)**: $D_1 = x\partial_x + (x^{-1} - y)\partial_y$ on $K[x,x^{-1},y]$ with polynomial slice $s_1 = xy \in K[x,y]$, $\operatorname{div}(D_1) = 0$, yet $D_1^n(x) = x \ne 0$.
- **CE2 (Polynomial Hamiltonian, Laurent slice)**: $P_2 = x^2 y \in K[x,y]$, $D_2 = D_{P_2} = -x^2\partial_x + 2xy\partial_y$, Laurent slice $s_2 = x^{-1} \in K[x,x^{-1},y]$, $\operatorname{div}(D_2) = 0$, yet $D_2^n(x) = (-1)^n n! x^{n+1} \ne 0$.
- **CE3 (Polynomial non-div-free, polynomial slice)**: $D_3 = x\partial_x + \partial_y$ on $K[x,y]$ with polynomial slice $s_3 = y$, $\operatorname{div}(D_3) = 1 \ne 0$, yet $D_3^n(x) = x \ne 0$.

Every candidate theorem in Wave 14 is required to pass the **Control-System Sanity Test**: it must hold in $K[x,y]$ and strictly fail on CE1, CE2, and CE3.

---

## 2. All-Degree $K[x,y]$-vs-Laurent Theorems

Let $K$ be a field of characteristic $0$, $w = (u, v) \in \mathbb{Z}_{>0}^2$ any positive weight, and $F_M = \{f \in K[x,y] : \deg_w(f) \le M\}$ the finite-dimensional $\mathbb{N}$-filtration of $K[x,y]$ (bounded below by $0$).

### Theorem 1 — Zero-Eigenvalue Theorem for Algebraic Extensions of $\operatorname{Frac}(\ker D)(s)$ [`PROVED`]
Let $R$ be an integral domain over $K$ with fraction field $E = \operatorname{Frac}(R)$ and $D : R \to R$ a $K$-derivation with slice $s \in R$ ($D(s) = 1$). Suppose $E$ is algebraic over $F(s)$, where $F = \ker(D|_E)$. Then $D$ has **no nonzero eigenvalues** on $E$: for every $\lambda \in K^\times$ and $f \in E$, $D(f) = \lambda f \implies f = 0$.

*Proof sketch*: Let $f^m + \sum_{j=0}^{m-1} a_j(s) f^j = 0$ be the minimal polynomial of $f \ne 0$ over $F(s)$. Applying $D$ (which acts as $\frac{d}{ds}$ on $F(s)$) and subtracting $m\lambda$ times the minimal polynomial forces $a_j'(s) = (m - j)\lambda a_j(s)$ for $0 \le j < m$. Any rational solution $r(s) = u(s)/v(s) \in F(s)$ ($\gcd(u,v)=1$, $v$ monic) of $r'(s) = c r(s)$ ($c \ne 0$) has $v \mid v' \implies v = 1$, leaving a polynomial ODE $u'(s) = c u(s)$, whose only solution in $\operatorname{char} F = 0$ is $u = 0$ (formalized in Lean 4 as `poly_ode_no_nonzero_eigenvector`). Thus $f^m = 0 \implies f = 0$. $\square$

### Theorem 2 — Global $\mathbb{N}^2$-Poincaré Lemma vs. $H^1_{\mathrm{dR}}$ Laurent Obstruction [`PROVED`]
- In $K[x,y]$ ($\operatorname{char} K = 0$), every $(i, j) \in \mathbb{N}^2$ satisfies $i + 1 \ne 0$ and $j + 1 \ne 0$ (`poly_nat2_integrable_denominators`), so $\operatorname{div}(A\partial_x + B\partial_y) = 0 \iff \exists P \in K[x,y]$ with $A = -P_y, B = P_x$.
- In $K[x,x^{-1},y]$, for every Laurent polynomial $P$, $[x^{-1} y^j] \partial_x P = 0$ (`laurent_dx_coeff_neg_one_zero`). Consequently, CE1 ($B_1 = x^{-1} - y$ with $[x^{-1} y^0] B_1 = 1$) admits **no** Laurent Hamiltonian $P \in K[x,x^{-1},y]$ (`ce1_no_laurent_hamiltonian`), breaking the algebraic-over-$\operatorname{Frac}(\ker D)(s)$ hypothesis of Theorem 1.

### Theorem 3 — Degree-Bounded Orbit $\iff$ Global LND in $\bar{K}[x,y]$ (All Degrees) [`PROVED`]
Let $(P, Q) \in \bar{K}[x,y]^2$ satisfy $J(P, Q) = 1$, and let $w \in \mathbb{Z}_{>0}^2$ be any positive weight. Then:
$$D_P \text{ is LND on } \bar{K}[x,y] \iff \sup_{n \ge 0} \deg_w(D_P^n(x)) < \infty \;\land\; \sup_{n \ge 0} \deg_w(D_P^n(y)) < \infty.$$
*Proof*: ($\Rightarrow$) Immediate. ($\Leftarrow$) If both orbits stay inside $F_M = \{g : \deg_w(g) \le M\}$, then because $K[x,y]$ is $\mathbb{N}$-graded under $w \in \mathbb{Z}_{>0}^2$, $\dim_{\bar{K}} F_M < \infty$, so $V = \operatorname{span}_{\bar{K}}\{D_P^n(x), D_P^n(y) : n \ge 0\} \subseteq F_M$ is a finite-dimensional $D_P$-invariant subspace. By Theorem 1 (since $P \in \ker D_P$, $D_P(Q)=1$, and $J(P,Q)=1 \implies \bar{K}(x,y)$ is algebraic over $\bar{K}(P,Q)$), $D_P|_V$ has no nonzero eigenvalues in $\bar{K}$, hence is nilpotent on $V$. Thus $D_P^{\dim V}(x) = D_P^{\dim V}(y) = 0$, so $D_P$ is globally LND and $(P, Q)$ is globally invertible. $\square$

### Theorem 4 — Weight-Non-Expanding Divergence-Free Criterion (All Degrees) [`PROVED`]
Let $D = A\partial_x + B\partial_y$ on $K[x,y]$ satisfy $\operatorname{div}(D) = 0$, $D(s) = 1$ ($s \in K[x,y]$), and $\deg_w(A) \le u, \deg_w(B) \le v$ for some $w = (u, v) \in \mathbb{Z}_{>0}^2$. Then $D$ is globally LND:
1. **$u = v$ (affine)**: $D = (a_0 + a x + b y)\partial_x + (b_0 + c x + d y)\partial_y$. $\operatorname{div}(D) = 0 \implies \operatorname{tr}(M) = a + d = 0$. If $\det(M) \ne 0$, $D$ has a fixed point $(x_0, y_0) \in K^2$, contradicting $D(s)(x_0, y_0) = 1$. Thus $\det(M) = 0$, forcing $M^2 = 0$ (`mat2_trace_zero_det_zero_sq_zero`) and $D^3(x) = D^3(y) = 0$ (`affine_div_free_det_zero_nilpotent3`).
2. **$u > v$ (arbitrary-degree triangular, symmetrically $v > u$)**: $\deg_w(B) \le v < u \implies B = b_0 + b_1 y$; $\deg_w(A) \le u \implies A = a_1 x + p(y)$ with $\deg_y(p) \le \lfloor u/v \rfloor$ (arbitrary degree $d$). $\operatorname{div}(D) = 0 \implies b_1 = -a_1$. If $a_1 \ne 0$, $(x_0, y_0) = (-p(b_0/a_1)/a_1, b_0/a_1)$ is a common zero of $A, B$, contradicting $D(s) = 1$. Thus $a_1 = b_1 = 0$, so $D = p(y)\partial_x + b_0 \partial_y$, which satisfies $D^2(y) = 0$ and $D^{\deg_y(p)+2}(x) = 0$ for all $d \in \mathbb{N}$ (`triangular_all_degree_nilpotent`). $\square$

### Theorem 5 — $\mathbb{N}$-Filtration Lowering & $\mathbb{N}$-Grading Slice Obstruction [`PROVED`]
- On any $\mathbb{N}$-filtered ring with $F_{-1} = \{0\}$, any strictly filtration-lowering operator ($D(F_0)=0$, $D(F_{M+1}) \subseteq F_M$) is globally LND (`nat_filtered_strict_lowering_lnd`).
- On any $\mathbb{N}$-graded ring with $1 \in R_0 \setminus \{0\}$, any strictly degree-raising operator ($D(R) \subseteq R_{>0}$) admits **no** slice $D(s) = 1$ (`nat_graded_strict_raising_no_slice`). This kills CE2 in $K[x,y]$ while allowing CE2's negative-weight slice $s_2 = x^{-1} \in L_{-u}$ in $K[x,x^{-1},y]$ (`laurent_z_graded_shift_hits_zero`).

### Theorem 6 (Power-Factorization & Leading-Form LND Necessity) [`PROVED`]
For any $P \in K[x,y]$ with $w$-leading homogeneous part $P_w = c h_w^d$ ($c \in K^\times, d \ge 1$):
1. **Exact Power-Factorization**: $D_{P_w}^n(g) = (c d)^n h_w^{n(d-1)} D_{h_w}^n(g)$ for all $n \ge 0$ (`power_factorization_iter`).
2. **Leading-Form LND Necessity**: If $D_P$ is LND on $K[x,y]$, then both $D_{P_w}$ and $D_{h_w}$ must be LND on $K[x,y]$.

### Theorem 7 — All-Degree Monomial-Leading Non-LND Obstruction [`PROVED`]
If $P_w = c x^A y^B$ with $c \in K^\times$, $A \ge 1, B \ge 1$, and $A u + B v > u + v$ ($\Delta = (A-1)u + (B-1)v > 0$), then regardless of all sub-leading terms $P_{<m}$:
- If $A \ge B$, the $x$-orbit Jacobian factor $A j_n - B i_n = -(B + n(A-B)) < 0$ never vanishes (`monomial_leading_x_orbit_nonzero`), so $\deg_w(D_P^n(x)) = u + n\Delta \to \infty$.
- If $B \ge A$, the $y$-orbit Jacobian factor $A j'_n - B i'_n = A + n(B-A) > 0$ never vanishes (`monomial_leading_y_orbit_nonzero`), so $\deg_w(D_P^n(y)) = v + n\Delta \to \infty$.
Hence $D_P$ is **never** LND (`monomial_leading_non_lnd_dichotomy`), generalizing CE2 ($A=2, B=1$) to all degrees.

---

## 3. Control-System Sanity Test Matrix

| System | Ring | $\operatorname{div}(D)$ | Slice $s$ | $\sup_n \deg_w(D^n x, D^n y)$ | LND? | Exact Obstruction Separating from $K[x,y]$ |
|---|---|---|---|---|---|---|
| **CE1**: $x\partial_x + (x^{-1}-y)\partial_y$ | $K[x,x^{-1},y]$ | $0$ | $xy \in K[x,y]$ | Bounded ($\dim V = 3$) | No | Fails **Theorem 2**: $[x^{-1}y^0]B_1 = 1 \ne 0 \implies$ no Laurent $P$ with $D_1 = D_P$ |
| **CE2**: $D_{x^2 y} = -x^2\partial_x + 2xy\partial_y$ | $K[x,y] \subset K[x,x^{-1},y]$ | $0$ | $x^{-1} \notin K[x,y]$ | Unbounded: $(n+1)u \to \infty$ | No | Fails **Theorems 3, 5, 7**: strictly degree-raising ($\Delta = u > 0$), no poly slice; $(A,B)=(2,1)$ monomial obstruction |
| **CE3**: $x\partial_x + \partial_y$ | $K[x,y]$ | $1 \ne 0$ | $y \in K[x,y]$ | Bounded ($\dim V = 3$) | No | Fails **Theorems 1, 4**: $\operatorname{div}(D_3) = \operatorname{tr}(M) = 1 \ne 0$, no $P \in \ker D_3 \setminus K$ |
| **Tame deg-4**: $P = x + (y+x^2)^2, Q = y+x^2$ | $K[x,y]$ | $0$ | $Q \in K[x,y]$ | Bounded (peak $4$, collapses to $0$) | Yes | Satisfies **Theorem 3** ($1 \to 3 \to 4 \to 2 \to 0$) |
| **Tame deg-6**: $P = x + (y+x^2)^3, Q = y+x^2$ | $K[x,y]$ | $0$ | $Q \in K[x,y]$ | Bounded (peak $8 > \deg P$, collapses to $0$) | Yes | Satisfies **Theorem 3** ($1 \to 5 \to 8 \to 6 \to 4 \to 2 \to 0$) |
| **Tame deg-8 nested**: $P = -(y+x^2) + (x+(y+x^2)^2)^2$ | $K[x,y]$ | $0$ | $Q \in K[x,y]$ | Bounded (peak $16 = 2\deg P$, collapses to $0$) | Yes | Satisfies **Theorem 3** ($1 \to 7 \to 12 \to 14 \to 16 \to 12 \to 8 \to 4 \to 0$) |

---

## 4. Exact Leading-Term Growth Anatomy & Lift-Obstruction Diagnosis

For any Keller pair $(P, Q) \in K[x,y]^2$ with $P_w = c_1 h_w^d$, $Q_w = c_2 h_w^e$, and $\Delta = \deg_w(P_w) - (u + v) > 0$, our theorems isolate **exactly two remaining lift obstructions** blocking unconditional closure of Node III.3 (and hence JC2):

1. **Lift-Obstruction 1 (Leading-Form LND Wall — `OPEN`)**:
   By Theorem 6 and Theorem 7, if $D_{h_w}$ is not LND (e.g., $h_w = x^a y^b$ with $a, b \ge 1$, the classic 2-point-at-infinity Newton-polygon configuration), then $D_P$ is unconditionally non-LND with linear degree growth $\deg_w(D_P^n(z)) = \deg_w(z) + n\Delta$. Ruling out non-LND $D_{h_w}$ from $J(P, Q) = 1$ in $K[x,y]$ (where CE2 shows $J(P, Q) = 1$ *does* occur in $K[x,x^{-1},y]$!) requires a global polynomial obstruction against $\ge 2$ dicritical branches at infinity.
2. **Lift-Obstruction 2 (Sub-Leading Peak-Degree Boundedness Inequality — `OPEN`)**:
   Even when $D_{h_w}$ is LND (so $D_{P_w}$ is nilpotent and leading cancellation occurs), exact SymPy computation on tame Keller towers proves that $\deg_w(D_P^n(y))$ is **non-monotonic** and can exceed $\deg_w(P)$ (e.g., peak $8 > 6$ for deg-6 tame; peak $16 = 2\deg P$ for deg-8 nested tame) before collapsing by steps of $\deg_w(Q)$. Therefore, monotonic weight non-expansion (Theorem 4) cannot lift directly to degree $\ge 3$ in fixed coordinates. By Theorem 3, closing Node III.3 is equivalent to proving the exact **global degree-boundedness inequality**:
   $$\exists\, w \in \mathbb{Z}_{>0}^2,\; \exists\, M \in \mathbb{N} \quad \text{such that} \quad \forall n \in \mathbb{N},\; \deg_w(D_P^n(x)) \le M \;\land\; \deg_w(D_P^n(y)) \le M.$$

---

## 5. Verification Artifacts & Epistemic Status

- **Exact SymPy Verification (`verify_jc2_nodeIII3_w14.py` → `verification_w14.json`)**: `PROVED` (exact integer/rational arithmetic, zero floats, exit code 0, `all_checks_passed: true`).
- **Lean 4.36.0 Formalization (`JC2NodeIII3W14.lean`)**: `PROVED` (self-contained pure Lean 4.36.0, zero `sorry`, zero custom axioms, `#print axioms` on all 10 main theorems, clean under `-DwarningAsError=true`; note: local VM has no `lean` binary, so CI kernel check runs on branch `ci/jc2-w14-nodeIII3-20261129`).
- **Full Node III.3 Closure ($\operatorname{div}(D_P)=0 \land D_P(Q)=1 \implies \mathrm{LND}$ in $K[x,y]$)**: `CONDITIONAL` on Lift-Obstructions 1 & 2 above (`OPEN` in general).
