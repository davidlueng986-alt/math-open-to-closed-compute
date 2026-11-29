# JACOBIAN-C2 — Wave 15 (`EQUIV-A-STAR-VTE` / 7-Domain OR-Gate #6) Report: Elimination of $\mathcal{E}^+(P) \in \{4, 5\}$ (Repo-Only) and $\mathcal{E}^+(P) \in \{4, 5, 6, 7\}$ (with Orevkov–Domrina) on `VTE-A6-ENERGY-GE-4`

- **Date:** 2026-11-29
- **Target Leaf:** `VTE-A6-ENERGY-GE-4` (`EQUIV-A-STAR-VTE`, Problem `A*`)
- **Baseline Frontier:** Wave 11 Agent 2 (`391acdff7b716a17847a015c1c25f8907ca662a2`, proving `VTE <=> JC_2`, `A1–A5`, $\mathcal{E}^+(P) \notin \{1, 2, 3\}$, and unique minimal $\mathcal{E}^+(P) = 4$ profile), W14-03 (`d753d34b`, closing $(g=0, r_\infty=2)$ via $\mathbb{P}^1$-fibration $A_m$ discrete Poisson $N$ vs. $N+1$ differential), and commits `2d46fd4c` + `5958b002` (closing $g=0, r_\infty \in \{3, 4\}$ and all $g=0, r_{\mathrm{pole}}=1$).
- **Global Status:** Unrestricted `JACOBIAN-C2` over $\mathbb{C}$ remains **`OPEN`**. Atomic leaf `VTE-A6-ENERGY-GE-4` is **STRICTLY NARROWED** to **`VTE-A6-ENERGY-GE-6`** (Tier 1, 100% repo-only) and **`VTE-A6-ENERGY-GE-8`** (Tier 2, with Orevkov 1987 + Domrina 2000).
- **Deliverables:**
  - `JC2AStarW15.lean` — Pure Lean 4.36.0 core (zero Mathlib, zero `sorry`, `#print axioms` on all 11 theorems, clean for `-DwarningAsError=true`).
  - `verify_jc2_w15_astar.py` — Exact SymPy verification suite (**100% PASS**, zero floats).

---

## 1. Executive Verdict on $\mathcal{E}^+(P) = 4, 5, 6, 7, 8$

Recall the exact Energy–Degree–Topology Conservation Law (Wave 11 `E2`, **`PROVED`**):
$$\mathcal{E}^+(P) := \int_{\mathcal{V}_\infty^{>0}} A(\nu)\,d\mu_P(\nu) = (N - 1) + 2g(\overline{C}_\lambda) + (r_\infty(C_\lambda) - 1) = N - \chi_{\mathrm{top}}(C_\lambda) = \sum_{i=1}^{r_{\mathrm{reg}}} e_{q_i}(Q) \in \mathbb{Z}_{\ge 0},$$
where $r_\infty = r_{\mathrm{pole}} + r_{\mathrm{reg}}$, $r_{\mathrm{pole}} \ge 1$, $r_{\mathrm{reg}} \ge 2$, and $1 \le e_i = b_{E_{\nu_i}} A(\nu_i) \le N - 1$ (`A3–A5`).

| Energy $\mathcal{E}^+(P)$ | Tier 1 Verdict (Repo-Only, $N \ge 3$) | Tier 2 Verdict (with Orevkov 1987 + Domrina 2000, $N \ge 5$) | Exact Surviving Minimal Profiles $(N, g, r_\infty, r_{\mathrm{pole}}, r_{\mathrm{reg}})$ |
| :---: | :---: | :---: | :--- |
| **$\mathcal{E}^+ = 4$** | **ELIMINATED (`PROVED`)** | **ELIMINATED (`PROVED`)** | None. Unique A2–A5 tuple $(3,0,3,1,2)$ double-killed by `2d46fd4c` ($r_\infty=3$) & `5958b002` ($r_{\mathrm{pole}}=1$); $(4,0,2)$ killed by W14-03 & A4; $(3,1,1)$ killed by Theorem 2 & A4. |
| **$\mathcal{E}^+ = 5$** | **ELIMINATED (`PROVED`)** | **ELIMINATED (`PROVED`)** | None. All $g \ge 1$ excluded by Theorem 2 ($\mathcal{E}^+ \ge 8$); $(4,0,3)$ killed by `2d46fd4c`/`5958b002`; $(3,0,4)$ killed by `5958b002` (four-puncture rational exclusion); $(5,0,2)$ killed by W14-03 & A4. |
| **$\mathcal{E}^+ = 6$** | **UNIQUE SURVIVOR (`OPEN` in Tier 1)** | **ELIMINATED (`PROVED` via Orevkov $N \neq 3$)** | Tier 1 unique survivor: **$(3, 0, 5, 2, 3)$** with poles $(2,1)$, $e=(2,2,2)$, $m_{\mathrm{val}}=3$, $Q(t)=at^2+bt+c+d/t$. Eliminated in Tier 2 by Orevkov (1987). |
| **$\mathcal{E}^+ = 7$** | **2 SURVIVORS (`OPEN` in Tier 1)** | **ELIMINATED (`PROVED` via Orevkov + Domrina $N \ge 5$)** | Tier 1 survivors: $(3,0,6,2,4)$ and $(4,0,5,2,3)$. Both eliminated in Tier 2 by $N \ge 5$. |
| **$\mathcal{E}^+ = 8$** | **9 SURVIVORS (`OPEN`)** | **EXACT TRICHOTOMY: 3 SURVIVORS (`OPEN`)** | **8A:** $(5,0,5,2,3)$; **8B:** $(5,0,5,3,2)$ ($e=(4,4), m_{\mathrm{val}}=2$); **8C:** $(5,1,3,1,2)$ ($e=(4,4), m_{\mathrm{val}}=2$). |

---

## 2. New Theorems Proved & Formalized (`JC2AStarW15.lean`)

1. **Theorem 1 — Universal Genus–Degree–Puncture Ramification Inequality (`ramification_energy_ineq`, `PROVED`):**
   Combining $\mathcal{E}^+(P) = \sum_{i=1}^{r_{\mathrm{reg}}} e_i$ (`A3`) with $e_i \le N - 1$ (`A5`) yields $\mathcal{E}^+(P) \le r_{\mathrm{reg}}(N - 1)$, which is algebraically equivalent (for $N \ge 2, r_{\mathrm{pole}} \ge 1$) to:
   $$(N - 2) + 2g + r_{\mathrm{pole}} \le r_{\mathrm{reg}}(N - 2).$$
2. **Theorem 2 — Universal Positive-Genus Energy Floor (`positive_genus_energy_floor` & `positive_genus_energy_general_lower_bound`, `PROVED`):**
   For **every** non-invertible Keller map with $g \ge 1$ and $N \ge 3$:
   $$\mathcal{E}^+(P) \ge 2g + 6 \ge 8.$$
   *Proof sketch:* Case-split on $N \in \{3, 4\}$ vs. $N \ge 5$ using Theorem 1: for $N = 3$, $r_{\mathrm{reg}} \ge 2g + r_{\mathrm{pole}} + 1 \ge 2g + 2 \implies \mathcal{E}^+ \ge 4g + 4 \ge 2g + 6$; for $N = 4$, $2r_{\mathrm{reg}} \ge 2g + r_{\mathrm{pole}} + 2 \ge 2g + 3 \implies r_{\mathrm{reg}} \ge g + 2 \implies \mathcal{E}^+ \ge 3g + 5 \ge 2g + 6$; for $N \ge 5$, $\mathcal{E}^+ \ge 4 + 2g + 2 = 2g + 6$. $\square$
   *Consequence:* **Every** positive-energy profile with $\mathcal{E}^+(P) \in \{4, 5, 6, 7\}$ is **forced to be rational ($g = 0$)**!
3. **Theorem 3 — Positive-Genus Equality Classification (`positive_genus_energy_eq8_classification`, `PROVED`):**
   Equality $\mathcal{E}^+(P) = 8$ with $g \ge 1$ holds if and only if $g = 1$ and $(N, r_{\mathrm{pole}}, r_{\mathrm{reg}}) \in \{(3, 1, 4), (4, 1, 3), (5, 1, 2)\}$.
4. **Theorem 4 & 5 — Tier-1 Energy Gap Push $\mathcal{E}^+(P) \ge 6$ & Unique $\mathcal{E}^+ = 6$ Profile (`tier1_energy_gap_ge_6`, `tier1_unique_minimal_E6_profile`, `PROVED`):**
   Using only self-contained repo results ($N \ge 3$ from Wave 11 `A2`, $(g=0, r_\infty=2)$ from W14-03, $(g=0, r_\infty \in \{3,4\})$ and $(g=0, r_{\mathrm{pole}}=1)$ from commits `2d46fd4c` and `5958b002`) together with Theorem 2:
   - $\mathcal{E}^+(P) \notin \{1, 2, 3, 4, 5\}$ unconditionally (**`PROVED`**).
   - The **unique** surviving Tier-1 profile at $\mathcal{E}^+(P) = 6$ is $(N=3, g=0, r_\infty=5, r_{\mathrm{pole}}=2, r_{\mathrm{reg}}=3)$, with forced pole orders $(2, 1)$, forced $m_{\mathrm{val}} = 3$, forced $e_1 = e_2 = e_3 = 2$, exact positive thinness $A(\nu) = 2/b_{E_\nu}$ on every $\nu \in \mathcal{D}^+(P)$, and generic-fiber normal form $Q(t) = a(P)t^2 + b(P)t + c(P) + d(P)/t$.
5. **Theorem 6, 7 & 8 — Tier-2 Energy Gap Push $\mathcal{E}^+(P) \ge 8$ & Exact Minimal Trichotomy (`tier2_energy_gap_ge_8`, `tier2_minimal_E8_trichotomy`, `minimal_E8_two_reg_ramification`, `PROVED`):**
   Incorporating Orevkov (1987, *Math. USSR-Izv.* 29, 587–596: $N \notin \{2, 3\}$) and Domrina–Orevkov (1998) / Domrina (2000, *Izv. Math.* 64:1, 1–33: $N \neq 4$), every non-invertible Keller map has $N \ge 5$:
   - $\mathcal{E}^+(P) \notin \{1, 2, 3, 4, 5, 6, 7\}$ unconditionally (**`PROVED`**).
   - At $\mathcal{E}^+(P) = 8$, there are **exactly three** surviving minimal profiles:
     - **8A:** $(N=5, g=0, r_\infty=5, r_{\mathrm{pole}}=2, r_{\mathrm{reg}}=3)$,
     - **8B:** $(N=5, g=0, r_\infty=5, r_{\mathrm{pole}}=3, r_{\mathrm{reg}}=2, e=(4,4), m_{\mathrm{val}}=2, n_{v_1}=n_{v_2}=1)$,
     - **8C:** $(N=5, g=1, r_\infty=3, r_{\mathrm{pole}}=1, r_{\mathrm{reg}}=2, e=(4,4), m_{\mathrm{val}}=2, n_{v_1}=n_{v_2}=1)$.
   - Explicit transitive $S_5$ monodromy triples (verified in `verify_jc2_w15_astar.py` §3) confirm that local Riemann–Hurwitz covers exist for both 8B (poles $(3,1,1)$ and $(2,2,1)$) and 8C (pole $(5)$), proving that purely local/Hurwitz arguments cannot eliminate them.

---

## 3. Mandatory Control-System Sanity Tests (`PROVED`, `CHECKED`)

Every theorem was stress-tested against all three required control systems (both in `verify_jc2_w15_astar.py` §4 and in `JC2AStarW15.lean` Theorems 9–10):

1. **Alpöge 3D Counterexample** ($\deg(7,6,4)$, $\det J = -2$, $N = 3$):
   The toric valuation $\nu = (1, -1, 1)$ has positive thinness $A(\nu) = +1 > 0$ yet polar escape $d(F, \nu) = +2 > 0$ ($\nu(P)=-2, \nu(Q)=-1, \nu(R)=+1$), and $\chi_{\mathrm{top}}(S_\lambda(P)) = 1$, giving $N - \chi = 2 < 4$. This cleanly separates 2D from 3D because Sub-Lemma `E1` ($A(\nu) > 0 \implies d(F, \nu) \le 0$) fails in 3D.
2. **Non-Keller 2D Polynomial with $\mathcal{E}^+(P) = 4$:** $P(x, y) = x(xy - 1)(x^2 y - 1)$:
   Exact SymPy parameterization $x(s) = (s^2 + s - c)/s$, $y(s) = s^2(s+1)/(s^2+s-c)^2$ confirms $\deg P = 6$, $g = 0$, $r_\infty = 4$, with dicriticals:
   - $s = 0$: $b_E = 1, d_P = 1, A(\nu) = +2 \implies +2$;
   - $s = \infty$: $b_E = 1, d_P = 1, A(\nu) = +2 \implies +2$;
   - $2$ roots of $s^2 + s - c = 0$: $b_E = 2, d_P = 2, A(\nu) = -1/2 \implies -2$.
   Total mass $= 6 = \deg P$, $\mathcal{E}(P) = 2 = 2g + r_\infty - 2$, $\mathcal{E}^-(P) = -2$, and **$\mathcal{E}^+(P) = 4$**! It satisfies all purely $P$-geometric valuative-tree identities without contradiction and is excluded **strictly** by $J(P, Q) = 1$ (both $N \ge 3$ and commit `5958b002`'s four-puncture exclusion).
3. **Char-$p$ Frobenius Keller Controls ($p \in \{2, 3, 5, 7\}$):**
   - Global $F(x, y) = (x, y + y^p + x)$ has $\det J = 1 \pmod p$, $N = p$, $g = 0$, $r_{\mathrm{pole}} = 1$, $r_{\mathrm{reg}} = 0$, $\mathcal{E}^+(P) = 0$ — breaking both `E3` and the char-0 single-$Q$-pole theorem (`5958b002`).
   - Local $Q(t) = t^{p-1} + t^{-1}$ over $\mathbb{F}_p$ at $p = 3$ realizes $N = 3, g = 0, r_\infty = 3, r_{\mathrm{pole}} = 2, r_{\mathrm{reg}} = 1$ with $N - \chi = 4$ and $e_1 = 3 = N$ (wild ramification $\operatorname{ord}(Q') = 3 \neq e_1 - 1$), breaking `A3`, `A4` ($r_{\mathrm{reg}} \ge 2$), and `A5` ($e_i \le N - 1$).

---

## 4. Sharp Lift-Obstruction Diagnosis (What Blocks $\mathcal{E}^+(P) \ge 8$)

The atomic open frontier on `A* / VTE` is now **`VTE-A6-ENERGY-GE-8`** (or **`VTE-A6-ENERGY-GE-6`** if restricted strictly to self-contained repo proofs without Orevkov–Domrina). Three exact structural obstructions block lifting our Wave 14/15 mechanisms across $\mathcal{E}^+(P) = 8$:

1. **Five-Puncture Rational Obstruction (Profiles 8A & 8B, and Tier-1 $\mathcal{E}^+ = 6$):**
   - With $r_{\mathrm{pole}} \ge 2$, the single-$Q$-pole valuation lemma (`RATIONAL-FIBER-SINGLE-Q-POLE.md`) fails because $Q(t)$ is a Laurent/rational function with $\ge 2$ poles rather than a monic polynomial in $K[t]$ (scaling cannot eliminate the extra pole coefficients).
   - With $r_\infty = 5$, $\chi_c(C_\lambda) = 2 - 5 = -3$ is **odd**, so the mod-2 Euler-characteristic parity obstruction $\chi_c(V) = 2(|E|-1) \not\equiv 1 \pmod 2$ that closed 4 punctures (`RATIONAL-FIBER-FOUR-PUNCTURES.md`) breaks down: $\chi_c(V) = 3(|E|-1)$ can be compensated mod 3 by reducible fibers containing $\mathbb{A}^1$-components ($\chi_c = +1$).
   - W14-03's $A_m$ discrete Poisson $N$ vs. $N+1$ gap breaks down because $h \ge 3$ horizontal components allow fiber-component excess $\sum(k_c - 1) \ge 2$ and non-$A_m$ vertical trees with $V^2 \le -3$.
2. **Elliptic Single-Pole Obstruction (Profile 8C: $N = 5, g = 1, r_\infty = 3, r_{\mathrm{pole}} = 1, r_{\mathrm{reg}} = 2, e = (4, 4)$):**
   - Even though $r_{\mathrm{pole}} = 1$, the generic fiber $\overline{C}_\lambda$ is an **elliptic curve** ($g = 1$), so `RATIONAL-FIBER-SINGLE-Q-POLE.md` fails (no rational coordinate $t$ with $Q \in K[t]$; instead $Q$ lies in the Weierstrass ring $K[u, v]/(v^2 - u^3 - g_2 u - g_3)$) and W14-03's $\mathbb{P}^1$-fibration contraction fails ($K_X \cdot F = 2g - 2 = 0 \neq -2$).
   - *Next Wall-Breaking Target:* Profile 8C is a **rigid elliptic Belyi cover** (constant $j$-invariant over $\mathbb{C}(P)$!) with $r_{\mathrm{pole}} = 1$ and $n_{v_1} = n_{v_2} = 1$ — an **elliptic-curve valuation lemma** for degree-5 Weierstrass functions $Q(u, v) = c_0 + c_1 u + c_2 v + c_3 u^2 + c_4 u v$ with integral critical values is the sharpest next attack on 8C.
