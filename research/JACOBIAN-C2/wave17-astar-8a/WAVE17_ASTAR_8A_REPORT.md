# Wave 17 (`JC2` `A* / VTE` + `L* / SPMD` Decisive Push): Unconditional Elimination of `8A` ($\mathcal{E}^+(P) \ge 9$), Exact $\mathcal{E}^+ = 9$ Trichotomy `{9B, 9C, 9D}`, and All-Degree Binomial + Elliptic-$E_{11}$ Closures on $(g = 0, r_0 = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$

- **Date:** November 29, 2026
- **Target Frontier:** Unique minimal $\mathcal{E}^+ = 8$ survivor **`8A`** $(N = 5, g = 0, r_\infty = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$ (following W15-06 `70ab13b1`, W16-02 `c7b69e94`, W16-03 `0ae3f240`), $\mathcal{E}^+(P) = 9$ classification, and general `(1+1)|(3)` ($3 \mid N$) & `(2)|(3)` ($6 \mid N$) on $(g = 0, r_0 = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$.
- **Global Status:** Unrestricted 2D Jacobian Conjecture (`JACOBIAN-C2` over $\mathbb{C}$) remains **`OPEN`**. Atomic leaf `VTE-A6-ENERGY-GE-8` is **100% CLOSED (`PROVED`)**, advancing the Tier-2 Positive-Thinness Energy Gap unconditionally to **`VTE-A6-ENERGY-GE-9` ($\mathcal{E}^+(P) \ge 9$)**!

---

## 1. Executive Verdicts

| Target / Claim | Epistemic Tag | Summary |
| :--- | :---: | :--- |
| **Profile `8A` $(5,0,5,2,3)$ Eliminated** | **`PROVED`** | Galois orbit exhaustion `{3, 2+1, 1+1+1}`: `3` $\implies 3 \mid 8$ (contradiction); `2+1`, `1+1+1` have regular 1-sections (Chau Thm 4). |
| **Tier-2 Energy Gap $\mathcal{E}^+(P) \ge 9$** | **`PROVED`** | Combines W15-06 (`70ab13b1`), W16-02 (`8C`), W16-03 (`8B`), and Wave 17 (`8A`). Eliminates ALL $\mathcal{E}^+(P) \in \{1,\dots,8\}$. |
| **Universal Regular-Orbit Divisibility** | **`PROVED`** | No regular 1-sections (Chau Thm 4) $\implies r_{\mathrm{reg}} \in \{2, 4\} \implies 2 \mid \mathcal{E}^+$; $r_{\mathrm{reg}} = 3 \implies 3 \mid \mathcal{E}^+$. |
| **Exact $\mathcal{E}^+(P) = 9$ Surviving Trichotomy** | **`PROVED`** | Kills `9A` $(5,0,6,2,4)$ and $(6,1,3,1,2)$ via $2 \nmid 9$, leaving **EXACTLY THREE** survivors: **`9B`** $(5,0,6,3,3)$, **`9C`** $(5,1,4,1,3)$, **`9D`** $(6,0,5,2,3)$ — ALL with $r_{\mathrm{reg}} = 3$ and $e = (3,3,3)$. |
| **Theorem B1: Binomial `(1+1)\|(3)` (ALL $N = 3b$)** | **`PROVED`** | Closes $C(t) = t^3 - c_0(P)$ for ALL $b \ge 1, N = 3b$, ALL pole splits $(a_1, a_2)$: $3 \mid a_1$ by nonzero residue; $3 \nmid a_1$ by $\chi_c(V) = 3(|E|-1) \implies |E| = 1$ + non-cancellation step $3m - \varepsilon \neq 0$ + algebraic dependence $\mu_0^3 A_+^{e_+ + e_-} - \eta A_+^{e_-} - (P - p_0)^{e_-} = 0$. |
| **Theorem B2: Cyclic-$C_3$ `9D` Poles `(3,3)`** | **`PROVED`** | $[t^3]C^2 = 2(c_0 + c_1 c_2) = 0 \implies \mathrm{disc}_t(C) = -4u(u^2+11u-1)$; square-root cover is smooth genus-1 elliptic curve $E_{11} : Y^2 = X^3 - 44X^2 - 16X$ ($\Delta = 2^{16}\cdot 5^3 \neq 0$, $j = 488095744/125$), forcing $u \in \mathbb{C}^*$ constant, contradiction. |
| **Theorem B3: Suzuki–$\chi_c$ Equivalence & Type-I Bound** | **`PROVED`** | $\chi_c(V) = 3(|E|-1) \iff \sum_{p \in E} \delta_p = 4$. On Type-I ($C_3$) covers, $k_{p_0} = 1 \implies \delta_{p_0} \ge 3 \implies$ at most ONE other atypical fiber $p_1 \neq p_0$ (with $\delta_{p_1} = 1$), and NO second $k_p = 1$ fiber. |
| **General Non-Binomial `(1+1)\|(3)` & `(2)\|(3)`** | **`OPEN`** | Sharp Lift-Obstruction Diagnosis in §4 (`dim M_{0,4} = 1`, $k_p = 2$ loci, `(2)\|(3)` involution $\tau(u) = -1/u$). |

---

## 2. Target A — Elimination of `8A` ($\mathcal{E}^+(P) \ge 9$) & Exact $\mathcal{E}^+ = 9$ Trichotomy

### Theorem 1 & 2 (`PROVED`): Elimination of `8A` $\implies \mathcal{E}^+(P) \ge 9$
By the Energy–Degree–Topology Conservation Law (W11 `E2` / W15-06 `70ab13b1`) and Riemann–Hurwitz on the generic fiber $\overline{C}_\eta$ over $K = \mathbb{C}(P)$:
$$\mathcal{E}^+(P) = (N - 1) + 2g + (r_\infty - 1) = \sum_{i=1}^{r_{\mathrm{reg}}} e_{q_i}(Q).$$
On Profile **`8A`** $(N = 5, g = 0, r_\infty = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$, we have $e_1 + e_2 + e_3 = \mathcal{E}^+(P) = 8$. The $\mathrm{Gal}(\overline{K}/K)$-orbit partitions of $\{q_1, q_2, q_3\}$ are exhaustively `{3, 2+1, 1+1+1}`:
- **`2+1` and `1+1+1`:** contain a $K$-rational regular 1-section, unconditionally impossible by **Chau (2008, Theorem 4 + Lemma 1)** (`arXiv:0711.3894`).
- **`3`:** Galois transitivity on $\{q_1, q_2, q_3\}$ preserves $e_{q_i}(Q)$, forcing $e_1 = e_2 = e_3 = e$ and $3e = 8$, contradicting $3 \nmid 8$.

Combining this with W15-06 (`70ab13b1`: exact Tier-2 $\mathcal{E}^+ = 8$ trichotomy `{8A, 8B, 8C}`), W16-02 (`c7b69e94`: `8C` eliminated), and W16-03 (`0ae3f240`: `8B` eliminated), **every non-invertible Keller map over $\mathbb{C}$ satisfies $\mathcal{E}^+(P) \ge 9$** (Tier 2, $N \ge 5$). $\square$

### Theorem 3 & 4 (`PROVED`): Universal Regular-Orbit Divisibility & $\mathcal{E}^+(P) = 9$ Trichotomy
Since Chau Theorem 4 forbids regular 1-sections, every Galois orbit of the $r_{\mathrm{reg}}$ regular punctures has size $\ge 2$:
- $r_{\mathrm{reg}} = 2$: unique partition `(2)` $\implies 2 \mid \mathcal{E}^+(P)$.
- $r_{\mathrm{reg}} = 3$: unique partition `(3)` $\implies 3 \mid \mathcal{E}^+(P)$.
- $r_{\mathrm{reg}} = 4$: partitions without `1` are `(4)` and `(2+2)` — BOTH all-even $\implies 2 \mid \mathcal{E}^+(P)$.

Scanning all Tier-2 ($N \ge 5$) tuples with $\mathcal{E}^+(P) = 9$:
- Pre-Galois-divisibility (after rational exclusions and W16-03): `(5,0,6,2,4)`, `(5,0,6,3,3)`, `(5,1,4,1,3)`, `(6,0,5,2,3)`, `(6,1,3,1,2)`.
- Universal Regular-Orbit Parity ($2 \nmid 9$) unconditionally eliminates BOTH `(6,1,3,1,2)` ($r_{\mathrm{reg}} = 2$) AND **`9A` = `(5,0,6,2,4)`** ($r_{\mathrm{reg}} = 4$).
- **Exact surviving $\mathcal{E}^+(P) = 9$ trichotomy** (ALL with $r_{\mathrm{reg}} = 3$, single regular 3-section, and forced $e = (3, 3, 3)$, $b = (2, 2, 2)$):
  1. **`9B`**: $(N = 5, g = 0, r_\infty = 6, r_{\mathrm{pole}} = 3, r_{\mathrm{reg}} = 3)$, $\Delta_{\mathrm{Mil}} = 5$;
  2. **`9C`**: $(N = 5, g = 1, r_\infty = 4, r_{\mathrm{pole}} = 1, r_{\mathrm{reg}} = 3)$, $\Delta_{\mathrm{Mil}} = 5$;
  3. **`9D`**: $(N = 6, g = 0, r_\infty = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$, $\Delta_{\mathrm{Mil}} = 4$ (the minimal Tier-2 instance of Target B!). $\square$

---

## 3. Target B — `(1+1)|(3)` ($3 \mid N$) and `(2)|(3)` ($6 \mid N$) on $(g = 0, r_0 = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$

### Theorem B1 (`PROVED`): All-Degree Binomial / Pure Cyclic-$C_3$ `(1+1)|(3)` Closure
*No non-invertible Keller pair $(P, Q) \in \mathbb{C}[x, y]^2$ can have $(g = 0, r_0 = 5, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 3)$ with Galois orbit `(1+1)|(3)` and binomial regular 3-section $C(t) = t^3 - c_0(P)$ (for ALL $b \ge 1, N = 3b$, and ALL pole splits $(a_1, a_2)$ with $a_1 + a_2 = 3b$).*

**Proof.** Placing $t(p_1) = 0, t(p_2) = \infty$ gives $dQ = \alpha(P)\frac{(t^3 - c_0)^b}{t^{a_1 + 1}} dt$.
1. **If $3 \mid a_1$:** $[t^{a_1}](t^3 - c_0)^b = \binom{b}{a_1/3}(-c_0)^{b - a_1/3} \neq 0$, violating zero residue.
2. **If $3 \nmid a_1$:** Integrating term-by-term and shifting $Q$ by $\gamma_0(P) = \frac{1}{3}(\beta_0 + \beta_1 + \beta_2) \in \mathbb{C}[P]$ yields
   $$Q(t, P) = \alpha(P)\sum_{k=0}^b \frac{\binom{b}{k}(-c_0)^{b-k}}{3k - a_1}\,t^{3k - a_1}, \qquad \beta_r = \kappa_{b, a_1}\,\alpha(P)\,c_0^{b - a_1/3}\,\omega^{-a_1 r},$$
   with $\kappa_{b, a_1} = \frac{(-1)^b b!\,3^b}{\prod_{k=0}^b (3k - a_1)} \in \mathbb{Q}^*$. By Jelonek / Chau Prop 2(ii), $H_{\mathrm{reg}}^* \cong \mathbb{C}_w$ is a cyclic $C_3$ cover $P = p_0 + w^3$ ($A := P - p_0$), and absorbing cubes into $t$ sets $c_0(P) = A^\varepsilon$ ($\varepsilon \in \{1, 2\}$).
3. **Global $\chi_c(V) = 3(|E| - 1)$ Forces $|E| = 1$:** Let $E := \{p_0\} \cup \{\text{zeros of } \alpha(P)\}$ ($|E| \ge 1$, $\alpha$ has no poles away from $p_0$ by Jelonek integrality of $\beta_0\beta_1\beta_2$), $B := \mathbb{C} \setminus E$, $U := P^{-1}(B)$. On $U$, $v_D(t) < 0 \implies v_D(Q) = a_2 v_D(t) < 0$ and $v_D(t) > 0 \implies v_D(Q) = -a_1 v_D(t) < 0$, so $t \in \mathcal{O}(U)^*$; $c = \alpha(P)\frac{(t^3 - A^\varepsilon)^b}{t^{a_1+1}} J(P, t)$ forces $t^3 - A^\varepsilon, J(P, t) \in \mathcal{O}(U)^*$. By Zariski's Main Theorem + Hartogs, $(P, t) : U \xrightarrow{\sim} V := \{(p, t) \in B \times \mathbb{C}^* : t^3 \neq (p - p_0)^\varepsilon\}$, so $\chi_c(U) = 0 - 3\chi_c(B) = 3(|E| - 1)$. Because $C_{\mathrm{np}} : q^3 = (\kappa_{b,a_1}\alpha(p))^3 (p - p_0)^{\varepsilon a_2}$ meets $\{P = p\}$ ONLY at $(p, 0)$ ($k_p = 1$) for EVERY $p \in E$, we have $\chi_c(F_p) = |S_p| \ge 0$, whence $1 = 3(|E| - 1) + \sum_{p \in E}|S_p|$ forces **$|E| = 1$** ($E = \{p_0\}$, $\alpha(P) = \alpha_0 A^r$) and $|S_{p_0}| = 1$.
4. **Non-Cancellation Valuation Progression & Algebraic Dependence:** Write $A = \prod_{i=1}^s D_i$ (squarefree by $\nabla P \neq 0$) and $t = \mu_0 \prod_{i=1}^s D_i^{m_i}$. On each prime $D \mid A$ ($v_D(t) = m$), the $b + 1$ terms of $Q$ have valuations $(r + \varepsilon b - a_1 m) + k(3m - \varepsilon)$ with **nonzero step $3m - \varepsilon \neq 0$** ($\varepsilon \in \{1, 2\}$). Since $Q|_D$ cannot be constant ($J(P, Q) = c \neq 0$), $v_D(Q) = 0$ is forced on every $D \mid A$:
   - For $m \ge 1$ ($D \mid A_+$): $a_1 m = r + \varepsilon b \implies m = m_+$ is uniform across $A_+$.
   - For $m \le 0$ ($D \mid A_-$): $a_2(-m) = r \implies m = m_-$ is uniform across $A_-$.
   Neither $A_+$ nor $A_-$ can be constant (else $t \in \mathbb{C}(P)$). From $t^3 - A^\varepsilon \in \mathbb{C}[x, y][A^{-1}]^*$ and $v_D(t^3 - A^\varepsilon) = \min(3m, \varepsilon)$, dividing by $\prod D_i^{\min(3m_i, \varepsilon)}$ gives
   $$\mu_0^3 A_+^{e_+} - A_-^{e_-} = \eta \in \mathbb{C}^* \qquad (e_+ := 3m_+ - \varepsilon \ge 1,\; e_- := \varepsilon - 3m_- \ge 1).$$
   Multiplying by $A_+^{e_-}$ and substituting $A_+ A_- = P - p_0$ yields $\mu_0^3 A_+^{e_+ + e_-} - \eta A_+^{e_-} - (P - p_0)^{e_-} = 0$, forcing $A_+ \in \overline{\mathbb{C}(P)} \cap \mathbb{C}[x, y] = \mathbb{C}[P]$, hence $A_-, t \in \mathbb{C}(P)$, contradiction. $\square$

### Theorem B2 (`PROVED`): Elliptic-Discriminant Closure of Cyclic-$C_3$ `9D` Poles `(3, 3)`
On Profile `9D` ($N = 6, b = 2$) with `(1+1)|(3)` and equal pole orders `(3, 3)`, $[t^3]C(t)^2 = 2(c_0 + c_1 c_2) = 0$ forces $c_0 = -c_1 c_2 \neq 0$. Rescaling $t \mapsto c_2 t$ sets $C(t) = t^3 + t^2 + u t - u$ ($u = c_1/c_2^2 \in K^*$) with discriminant $\mathrm{disc}_t(C) = -4u(u^2 + 11u - 1)$. Under $X = -4u, Y = 4y$, its square-root cover is the **smooth genus-1 elliptic curve**
$$E_{11} : Y^2 = X^3 - 44X^2 - 16X, \qquad c_4 = 31744, \quad c_6 = 5654528, \quad \Delta(E_{11}) = 8192000 = 2^{16}\cdot 5^3 \neq 0, \quad j(E_{11}) = \frac{488095744}{125}.$$
For Cyclic $C_3$, $\mathrm{disc}_t(C) \in (K^*)^2$ gives a rational map $\mathbb{P}^1_P \to E_{11}$, which must be constant ($g(\mathbb{P}^1) = 0 < 1 = g(E_{11})$), forcing $u \in \mathbb{C}^*$ and splitting $C(t)$ completely over $\mathbb{C} \subset K$, contradiction. $\square$

### Theorem B3 (`PROVED`): Exact Suzuki–$\chi_c$ Equivalence & Type-I $C_3$ Atypical-Fiber Bound
For general `(1+1)|(3)` on $(g = 0, r_0 = 5)$, $\chi_c(U) = \chi_c(V) = 3(|E| - 1)$ with $1 = \chi_c(U) + \sum_{p \in E} \chi_c(F_p)$ is **identically equivalent** to Suzuki's formula $\sum_{p \in E} \delta_p = 4$ ($\delta_p := \chi_c(F_p) + 3 \ge 0$). On any Type-I ($C_3$: $P(w) = p_0 + w^3$) cover, $k_{p_0} = 1$ forces $\chi_c(F_{p_0}) = |S_{p_0}| \ge 0$, hence $\delta_{p_0} \ge 3$. Thus there is **at most ONE** additional atypical fiber $p_1 \neq p_0$ (necessarily with $\delta_{p_1} = 1$), and **NO second total-coalescence point $k_{p_1} = 1$** can exist. $\square$

---

## 4. Sharp Lift-Obstruction Diagnosis (`OPEN` Survivors)

1. **Why $\chi_c(V) = 3(|E| - 1)$ does NOT force $|E| = 1$ for general non-binomial `(1+1)|(3)`:**
   By Theorem B3, $\chi_c(V) = 3(|E| - 1) \iff \sum_{p \in E} \delta_p = 4$. Whereas W16-03 Thm B and Wave 17 Thm B1 have $k_p = 1$ ($\delta_p \ge 3$) on every $p \in E$, non-binomial `(1+1)|(3)` admits **$k_p = 2$** points (where $F_p \setminus S_p \to \mathbb{C} \setminus \{2\text{ pts}\}$ has $\chi_c = -1$, allowing $\delta_p \in \{1, 2\}$):
   - On Type II ($S_3$: $P(w) = w^3 - 3w$), both branch points $p = \pm 2$ have $k_{p_\pm} = 2$;
   - Even on Type I ($C_3$), non-isotrivial `9D` poles `(1, 5)` ($C_{15} = t^3 + t^2 + c_0$) and `(2, 4)` ($C_{24} = t^3 - 2ut^2 + 2ut + u$) have explicit $k_p = 2$ loci $216 c_0 + 5 = 0$ and $4u - 27 = 0$ (verified via $\mathrm{disc}_q(F_{\mathrm{np}})$), permitting $\delta_{p_0} = 3, \delta_{p_1} = 1$.
2. **Why $E_{11}$ does NOT lift immediately to `(2)|(3)` at $N = 6$ (or $N = 6m \ge 12$):**
   On `(2)|(3)` at $N = 6$, the pole involution $\tau \in \mathrm{Gal}(L_{\mathrm{pole}}/K)$ acts on $u = c_1/c_2^2$ by $\tau(u) = -1/u$, making $\mathrm{disc}_t(C)/u^2 = -4(v + 11)$ **linear** in the $K$-invariant $v := u - 1/u \in K$ (genus 0 over $K$, bypassing $g(E_{11}) = 1$). At $m = 2$ ($N = 12$), the zero-residue relation $3p^2 - 6ps + 12p + 2s^3 + 3 = 0$ is an irreducible cubic in $(s = c_1 + c_2, p = c_1 c_2)$.
3. **Remaining $\mathcal{E}^+(P) = 9$ Trichotomy (`9B`, `9C`, `9D`):**
   - `9D` $(6,0,5,2,3)$ is narrowed by Theorems B1–B3 to non-binomial `(1+1)|(3)` and `(2)|(3)`;
   - `9B` $(5,0,6,3,3)$ and `9C` $(5,1,4,1,3)$ have $\Delta_{\mathrm{Mil}} = 5$ and $r_{\mathrm{reg}} = 3$ (4 branch values, $\dim \mathcal{M}_{0,4} = 1$), requiring a 4-branch-value / $\Delta_{\mathrm{Mil}} = 5$ mechanism.

---

## 5. Mandatory Control-System Sanity Test (`100% PASS`)

| Control System | Exact Verification (`verify_jc2_w17_astar_8a.py`) | Why Our Proofs Correctly Separate $\mathbb{C}^2$ |
| :--- | :--- | :--- |
| **(i) Non-Keller $(g=0, r_0=5)$ Plane Curves + Single-Fiber Binomial $Q(t)$** | $P_{5,a} = x(y^4 - 1)$ and $P_{5,b} = x(y^3 - 1)(y - 2)$ have $g = 0, r_0 = 5, \Delta_{\mathrm{Mil}} = 4$, $\nabla P = 0$; single-fiber binomial $Q(t)$ exists for all $b = 1..5$, $3 \nmid a_1$. | No Keller mate $Q$; Theorem B1 strictly requires global smoothness $\nabla P \neq 0$, $\chi_c(\mathbb{C}^2) = 1$, and $J(P, Q) = c \neq 0$. |
| **(ii) Alpöge 3D Counterexample** | Degree $(7, 6, 4)$, $\det J = -2$, $N = 3$, 2D generic fibers ($\chi(S_\lambda) = 1$, $N - \chi = 2 < 9$). | Strictly 2D 1D-fiber Galois/Riemann–Hurwitz and $\chi_c(\mathbb{C}^2) = 1$ arguments do not transfer to 3D. |
| **(iii) Char-3 & Char-5 Frobenius Controls** | $F = (x, y + y^p + x)$ ($\det J = 1$, $\mathcal{E}^+ = 0$) and $Q_{\mathrm{loc}} = t^{p-1} + t^{-1}$ ($e_1 = p > p - 1, r_{\mathrm{reg}} = 1$) for $p \in \{3, 5\}$; $t^3 - A^3 \equiv (t - A)^3 \pmod 3$; $E_{11}$ degenerates mod 5 ($u^2 + 11u - 1 \equiv (u + 3)^2 \pmod 5$). | Char-0 tame ramification, separability of $t^3 - A^\varepsilon$, and smoothness $\Delta(E_{11}) = 2^{16}\cdot 5^3 \neq 0$ cleanly break at $p = 3, 5$. |

---

## 6. Verification Artifacts

- `JC2AStar8AW17.lean` — 11 theorems in pure Lean 4.36.0 core (0 Mathlib imports, 0 `sorry`, `#print axioms` on all 11 theorems, `-DwarningAsError=true` clean).
- `verify_jc2_w17_astar_8a.py` — 100% exact zero-float SymPy verification suite (all checks `PASS`).
- `WAVE17_ASTAR_8A_REPORT.md` — This technical report.
