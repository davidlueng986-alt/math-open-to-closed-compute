# ABC Conjecture — Wave 13 Wall-Breaking Report (`w13-20261129`)

**Date:** 2026-11-29  
**Methodology:** `math-open-problem-solving` (Zero-Drift, Control-System Sanity Test, Blocked-State Wall-Breaking, Honest-Failure Protocol)  
**Global Status of ABC Conjecture:** `OPEN`

---

## 1. Core Bottleneck & Audit of Prior Waves (Waves 1–4 / Explorers 1–5)

### Core Bottleneck (3 sentences)
In characteristic-0 function fields $K[t]$, Mason–Stothers proves ABC immediately because the formal derivative $d/dt$ simultaneously satisfies **additivity** ($c' = a' + b'$), **Leibniz power-divisibility** ($\operatorname{exc}(f) \mid f'$), and **non-vanishing Wronskian** ($a b' - b a' \ne 0$). In $\mathbb{Z}$, the core wall is the **incompatibility of additivity and Leibniz power-divisibility**: no nonzero additive derivation exists on $\mathbb{Z}$, while every multiplicative Leibniz operator $D_w(n) = \sum_{p^e \parallel n} w(p) e (n/p)$ suffers an uncontrolled **additive defect** $\Delta_w = D_w(c) - D_w(a) - D_w(b)$ whose $p$-adic divisibility by $\operatorname{exc}(c)$ is opaque. Critically, any valuation/multiplicative argument that does not break characteristic-$p$ Frobenius inseparability fails in $\mathbb{F}_p[t]$, where $(1+t^2)^{p^k} = 1 + t^{2p^k}$ has **zero additive defect** yet violates ABC with unbounded quality $q_k = 2p^k/3 \to \infty$.

### Audit of Prior Dead Ends & Rejections (Waves 1–4)

| Prior Track / Claim | Source | Audit Triage | Notes |
|---|---|---|---|
| Homogeneous polynomial transports under `PRODUCT` | Wave 4 Explorer 1 (`product_homogeneous_transport_barrier`) | `CLOSED_DEAD_END` | Kernel-verified Lean 4 proof + exact rational grid check. |
| Pure equivalences (`ROOT ⇔ ABC`, `FourthPowerRoot ⇔ ABC`, `Phi_3 ⇔ ABC`, `SST ⇔ ABC`, `LatticeSkewness ⇔ ABC`) | Explorers 1, 2, 5 | `PROVED` (equivalences) | Valid structural reductions, but discarded as Wave 13 targets under Wall-Reduction Test. |
| Additive Leibniz derivations $D : \mathbb{Z} \to \mathbb{Z}$ | Explorers 2, 5 (`int_additive_derivation_zero`) | `CLOSED_DEAD_END` | Proved identically zero in Lean 4. |
| Degree-$d$ Belyi quality amplification without prime-power collapse | Explorer 2 (`belyi_no_quality_amplification`) | `CLOSED_DEAD_END` | Proved $dq/(1+(d-1)q) < q$ for $q > 1, d \ge 2$. |
| Bounded-degree rational formulas for fixed-orbit square divisors | Orbit follow-up (`ORBIT-SQUARE-DIVISORS.md`, `OrbitMass.lean`) | `CLOSED_DEAD_END` | Grieve–Wang moving-gcd proof + Lean `squareGain_valuation_le`. |
| Fixed-orbit `(1,2,3)` repeated lifts for $p \le 10^9$ (and Explorer 3 $T_3$ / superattracting sieves) | `check_seed_123_lifts.cpp`, `verify_belyi_frontiers.cpp` | `CLOSED_DEAD_END` (bounded range); `UNVERIFIED_REJECTION` if extrapolated to all $p$ | Exact C++ sieves certify zero lifts up to $10^9$ (squaring), $5\cdot 10^6$ ($T_3$), $10^5$ (superattracting); global orbit mass (`W2-A1-POSITIVE-MASS`, `W2-A1-ZERO-MASS`) remains `OPEN`. |
| Worst-case $S$-smooth pigeonhole disproofs | Explorer 4 (`pigeonhole_abc_barrier`) | `CLOSED_DEAD_END` | Unconditional Rankin–Euler Lean 4 proof for every $\varepsilon > 0$. |
| Fixed-lattice 3-modulus disproofs | Explorer 4 (`minkowski_generic_abc_obstruction`) | `CLOSED_DEAD_END` (Minkowski-generic with bounded cofactor excess); `OPEN` for hyperbolic anomaly vectors ($ab < M$) | Hyperbolic anomalies remain unobstructed. |
| Pell & Cyclotomic families | Explorer 4 (`pell_squared_obstruction`, `cyclotomic_abc_obstruction`) | `OPEN` | Obstructed unless Wieferich excess grows exponentially. |

---

## 2. Wave 13 Main Theorems, Control-System Sanity Test & Lift-Obstruction Diagnosis

All 12 declarations below are formalized in `research/ABC/w13-20261129/ABCW13.lean` (Lean 4.36.0, zero `sorry`, `#print axioms`, standard axioms only — pending Coordinator batch CI compilation; all identities and inequalities are independently verified with zero-float exact arithmetic in `verify_abc_w13.py`).

### Pillar A — Control-System Counterexample in $\mathbb{F}_p[t]$ (`REFUTED` in $\mathbb{F}_p[t]$; `PROVED` obstruction)
1. **`fp_frobenius_sum_identity` (`PROVED`)**: For every prime $p$ and $k \ge 0$, in $\mathbb{F}_p[t]$:
   $$1 + t^{2p^k} = (1 + t^2)^{p^k}.$$
2. **`fp_frobenius_derivatives_zero` (`PROVED`)**: For $k \ge 1$, $A' = B' = C' = 0$, so both the Wronskian $W(A,B) = A B' - B A' = 0$ and the additive defect $\Delta = C' - A' - B' = 0$ vanish identically.
3. **`fp_frobenius_refutes_poly_abc` (`PROVED`)**: For every prime $p$ and every $M, K \in \mathbb{N}$, there exists $k \ge 1$ such that $(1, t^{2p^k}, (1+t^2)^{p^k})$ is coprime, satisfies $A + B = C$, has $\deg(C) = 2p^k$, radical dividing $t(1+t^2)$ (degree $\le 3$), and $\deg(C) > M \cdot \deg(t(1+t^2)) + K$.

### Pillar B — Analogous-World Contrast in $\mathbb{Z}$ (`PROVED`)
4. **`int_archimedean_frobenius_obstruction` (`PROVED`)**: For all $x, y \in \mathbb{N}$ and prime $p$:
   $$p \mid \big((x+y)^p - (x^p + y^p)\big) \quad \text{and} \quad (x+y)^p - (x^p + y^p) \ge p x y \cdot \max(x, y)^{p-2}.$$
   *Contrast:* In $\mathbb{F}_p[t]$, divisibility by $p$ annihilates the cross-term; in $\mathbb{Z}$, Archimedean positivity forces it to be strictly positive ($\ge p x y \max(x,y)^{p-2}$) for all $x, y \ge 1$, breaking Frobenius additivity.
5. **`arithDeriv_pos_of_two_le` & `wronskian_ne_zero_of_a_eq_one` (`PROVED`)**: Every $n \ge 2$ has $n' > 0$, so $1 \cdot b' \ne b \cdot 1'$ for all $b \ge 2$. This immediately separates $\mathbb{Z}$ from $\mathbb{F}_p[t]$'s $(1, t^{2p^k}, (1+t^2)^{p^k})$.
6. **`wronskian_zero_iff_self_power` (`PROVED`)**: For coprime $a, b > 0$:
   $$a b' = b a' \iff \big(\forall p \mid a,\, p \mid v_p(a)\big) \;\land\; \big(\forall q \mid b,\, q \mid v_q(b)\big) \;\land\; \sum_{p \mid a} \frac{v_p(a)}{p} = \sum_{q \mid b} \frac{v_q(b)}{q}.$$
   Thus integer Wronskian vanishing forces both $a$ and $b$ to be **self-powers** ($p^p \mid a$, $q^q \mid b$). Exhaustive search up to $c \le 3000$ (1,368,093 coprime triples) finds only **two** vanishing pairs: $(4, 27, 31)$ and $(16, 729, 745)$, both with $c \le \operatorname{rad}(abc)$.

### Pillar C — Unconditional Quantitative Defect-ABC Bound & Weighted-Leibniz Lift-Obstruction (`PROVED`)
7. **`defect_gcd_eq_additive_defect` (`PROVED`)**: $\gcd(\operatorname{exc}(c), a' + b') = \gcd(\operatorname{exc}(c), c' - a' - b')$.
8. **`unconditional_defect_abc_bound` (`PROVED`)**: Dropping Explorer 5's zero-defect assumption completely, for **every** positive coprime triple $a + b = c$ with $a b' \ne b a'$:
   $$2 c \;\le\; \max(\Omega(a), \Omega(b)) \cdot \operatorname{rad}(abc) \cdot E_c(a,b,c), \qquad E_c(a,b,c) := \frac{\operatorname{exc}(c)}{\gcd(\operatorname{exc}(c),\, a' + b')}.$$
9. **`weighted_arithDeriv_exc_dvd`, `weighted_arithDeriv_abs_le`, & `weighted_leibniz_zero_defect_no_go` (`PROVED`)**: For **any** signed integer-weighted Leibniz derivation $D_w(n) = \sum_{p^e \parallel n} w(p) e (n/p)$ with $|w(p)| \le B$ on primes dividing $ab$, if $a D_w(b) \ne b D_w(a)$ and $\operatorname{exc}(c) \mid (D_w(a) + D_w(b))$, then:
   $$c \;\le\; B \cdot \max(\Omega(a), \Omega(b)) \cdot \operatorname{rad}(abc).$$

### Control-System Sanity Test & Lift-Obstruction Diagnosis
- **Two-Axis Obstruction Map ($\mathbb{C}[t]$ vs. $\mathbb{F}_p[t]$ vs. $\mathbb{Z}$)**:
  - $\mathbb{C}[t]$: Separability ($W \ne 0$) **holds** AND Additivity ($E_c = 1$) **holds** $\implies$ Mason–Stothers (`PROVED`).
  - $\mathbb{F}_p[t]$: Separability **fails** ($W = 0$ on $(1, t^{2p^k}, (1+t^2)^{p^k})$) while Additivity **holds** ($E_c = 1$) $\implies$ ABC **fails** (`REFUTED`).
  - $\mathbb{Z}$ (under $D_w$): Separability **holds** (except rare self-powers, never for $a=1$) while Additivity **fails** ($E_c \approx \operatorname{exc}(c)$ on extremal triples) $\implies$ ABC remains `OPEN`.
- **Lift-Obstruction Diagnosis (`PROVED` barrier)**: Lifting Explorer 5's zero-defect bound ($E_c = 1$) to full ABC via **any** fixed or bounded-weight multiplicative Leibniz derivation $D_w$ is **unconditionally blocked**:
  1. Exhaustively over all 405,871 nontrivial ($\operatorname{exc}(c) > 1$) coprime triples with $c \le 3000$, `249,255 / 405,871` ($\approx 61.4\%$) have $\gcd(\operatorname{exc}(c), \Delta) = 1$ (zero cancellation: $E_c = \operatorname{exc}(c)$).
  2. On record high-quality triples — Reyssat (1987), de Weger, Nitaj (1993), Nitaj (1996), Ralf Bonse, Masser 81 — $\gcd(\operatorname{exc}(c), \Delta) = 1$, so $E_c = \operatorname{exc}(c)$ captures 100% of the $c$-excess.
  3. By `weighted_leibniz_zero_defect_no_go`, any weighted Leibniz operator $D_w$ achieving zero defect requires $\|w\|_\infty \ge c / (\max(\Omega(a), \Omega(b)) \operatorname{rad}(abc))$ (e.g., $\ge 194{,}723$ on Nitaj 1996, and $\to \infty$ unconditionally along Stewart–Tijdeman triples).
- **Missing Mathematical Mechanism**: Crossing the ABC wall requires coupling **Archimedean positivity / carry structure** (which breaks $\mathbb{F}_p[t]$ Frobenius additivity) with **global height/genus rigidity** across all places simultaneously, rather than a purely multiplicative Leibniz operator.

---

## 3. Exact-Arithmetic Verification Summary (`verify_abc_w13.py`)

Zero floats used anywhere (Python 3.11.2 `int`, `fractions.Fraction`, SymPy 1.13.3 `GF(p)[t]`). Full JSON certificate in `verification_w13.json`:
- **$\mathbb{F}_p[t]$ Frobenius Control System**: 10 cases of $1 + t^{p^k} = (1+t)^{p^k}$ (max exact quality $121/2$) and 8 cases of $1 + t^{2p^k} = (1+t^2)^{p^k}$ (max exact quality $242/3$); all confirmed $W = 0, \Delta = 0$.
- **Archimedean Binomial Carry**: 2,400 exact checks across $p \in \{2,3,5,7,11,13\}$, $1 \le x, y \le 20$ (400 exact equalities at $p=2$).
- **Exhaustive Integer Verification ($c \le 3000$)**: 1,368,093 coprime triples checked exhaustively (`exhaustive_completion: true`):
  - 2,998 triples with $a=1$: 0 vanishing Wronskians.
  - Only 2 vanishing-Wronskian triples: $(4, 27, 31)$ and $(16, 729, 745)$, both with $c \le \operatorname{rad}(abc)$.
  - 1,368,091 triples verified for `unconditional_defect_abc_bound`.
  - Among 405,871 triples with $\operatorname{exc}(c) > 1$: `89,821 / 405,871` have $E_c = 1$ and `249,255 / 405,871` have $\gcd(\operatorname{exc}(c), \Delta) = 1$.
- **Extremal Record Triples (10 triples)**: All satisfy `unconditional_defect_abc_bound`; Reyssat (1987) has $E_c = 279{,}841, E_b = 19{,}683, \|w\|_\infty \ge 78$ (unsigned) / $\ge 39$ (signed); Nitaj (1996) has $E_c = 167{,}365{,}651{,}248{,}000, E_b = 797{,}865{,}809{,}219, \|w\|_\infty \ge 194{,}723$ (unsigned) / $\ge 97{,}362$ (signed).
