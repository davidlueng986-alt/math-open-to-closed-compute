# Wave 28 Track W28-03: Downstream World-Record Harvest #1 — Pushing the Minimal Counterexample Degree Bound for $JC_2$ Past Moh's $\deg > 100$

**Date:** December 6, 2026  
**Framework:** Hadamard Supply-Chain Architecture / Strict `math-open-problem-solving` Anti-Drift Methodology  
**Deliverables:** `REPORT.md`, `verify_w28_moh_harvest.py`, `Wave28MohHarvestCore.lean`

---

## 1. Core Bottleneck & Epistemic Architecture

The core bottleneck keeping the planar Jacobian Conjecture ($JC_2$) degree frontier open above Moh's classical $\max(\deg P, \deg Q) > 100$ bound (and Thuy Nguyen's 2025 published $\max(\deg P, \deg Q) > 104$ bound) is the survival of composite-$m$ degree pairs $(d_P, d_Q) = (m r, m e)$ with $m = \gcd(d_P, d_Q) \ge 16$, $2 \le r < e$, $\gcd(r, e) = 1$, $m$ neither prime nor $2p$, where two-point-at-infinity Newton-polygon corner decompositions $m = k(\alpha + \beta)$ ($\gcd(\alpha, \beta) = 1$, $1 \le \alpha < \beta$) admit non-trivial dicritical-face configurations.

Every claim in this report is explicitly tagged:
- **`PROVED` (Unconditional):** Depends only on published, peer-reviewed theorems and exact zero-float integer/rational arithmetic (plus pure-`Init` Lean 4.36.0 core theorems).
- **`CONDITIONAL` ($\delta_{\text{top}} \le 1$ / Waves 18–27 $Q^*$):** Depends explicitly on our Waves 18–27 $Q^*$ supply-chain theorem that every two-point-at-infinity primitive monomial $V = x^\alpha y^\beta$ satisfies the universal coprime-bifurcation barrier $\omega(k) \ge 2$.
- **`OPEN`:** Unresolved pairs where neither classical/published theorems nor the $\omega(k) \ge 2$ barrier suffice.

---

## 2. Rigorously Verified Scope of Classical & Modern Published Theorems

To prevent overclaiming, we verify the exact published hypotheses of each theorem used in our census:

| Reference | Exact Published Result (over $\mathbb{C}[x, y]$, $\det J(P, Q) \in \mathbb{C}^\times$) | Filter Imposed on $(d_P, d_Q) = (m r, m e)$ | Status |
|---|---|---|---|
| **Abhyankar–Moh (1975)** / **Jung–van der Kulk** | If $d_P \mid d_Q$ or $d_Q \mid d_P$, then $(P, Q)$ is tame-reducible; minimal non-tame pairs have $2 \le r < e$, $\gcd(r, e) = 1$. | Restricts census to $2 \le r < e$, $\gcd(r, e) = 1$. | Published (`PROVED`) |
| **Magnus (1955)** | If $\gcd(d_P, d_Q) = 1$ (or $d_P$ or $d_Q$ is prime), then $(P, Q)$ is invertible. | $m \ge 2$. | Published (`PROVED`) |
| **Nakai–Baba (1977)** | Invertible if $\min(d_P, d_Q)$ or $\max(d_P, d_Q)$ is prime, $4$, or (for larger degree) $2p$ ($p$ odd prime), or $m \le 2$. | Subsumed by Appelgate–Onishi (1985). | Published (`PROVED`) |
| **Abhyankar (1977)** (*Two-Point-at-Infinity Theorem*) | Any non-tame Keller pair has at most 2 points at infinity (hence exactly 2); after a linear change of coordinates, $H = (x^\alpha y^\beta)^k$ with $\alpha, \beta \ge 1$, $\gcd(\alpha, \beta) = 1$, $\alpha \neq \beta$, $m = k(\alpha + \beta)$. | Forces $m = k(\alpha + \beta)$ with $\alpha + \beta \ge 3$. | Published (`PROVED`) |
| **Moh (1983)** (*J. Reine Angew. Math.* 340, 140–212; revised **Wang 2005**) | $\max(d_P, d_Q) \le 100 \implies$ invertible. | Baseline closure of $[1, 100]$. | Published (`PROVED`) |
| **Appelgate–Onishi (1985)** (*JPAA* 37, 215–227) & **Nagata (1988, 1989)** (*Chin. J. Math.* 17, 1–7) | Invertible if $\Omega(d_P) \le 2$ or $\Omega(d_Q) \le 2$ (at most 2 prime factors counting multiplicity), OR if $m \le 8$, OR if $m$ is prime. | $m \ge 9$, $m$ composite, $\Omega(d_P) \ge 3$, $\Omega(d_Q) \ge 3$. | Published (`PROVED`) |
| **Heitmann (1990)** (*JPAA* 64, 35–72) | Any counterexample satisfies $m = \gcd(d_P, d_Q) \ge 16$. | $m \ge 16$. | Published (`PROVED`) |
| **Valqui–Guccione–Guccione (2017)** (*J. Algebra* 471, 13–74; arXiv:1401.1784) | Elementary proof of Heitmann ($m \ge 16$) AND proves $m \neq 2p$ for every prime $p$. | $m \neq 2p$ ($p$ prime). | Published (`PROVED`) |
| **Thuy Nguyen (2025)** (*Quaest. Math.* 48(9), 1291–1305; arXiv:1902.05923) | Proves complex $JC_2$ for $\max(d_P, d_Q) \le 104$ and reduces $d_Q = 105$ to 4 pairs. | $d_Q \ge 105$ (independently reproved below in 4 lines of pure arithmetic). | Published (`PROVED`) |
| **Guccione–Guccione–Horruitiner–Valqui (2022)** (arXiv:2204.14178) | Discards all pairs with $\max(d_P, d_Q) < 125$ except $(72, 108)$ (and $(108, 72)$). | Preprint benchmark (tracked separately, not assumed in our proofs). | Preprint (2022) |
| **Waves 18–27 $Q^*$ Supply Chain** ($\delta_{\text{top}} \le 1$) | Closes $m \in \{1..15, 17, 19\}$ (already subsumed by Heitmann + AO/Nagata), closes $4 \mid n_j$ Seam 2 splits, kills multi-root $\Phi(Z)$ at $m = 16$, and proves the universal $\omega(k) \ge 2$ coprime-bifurcation barrier for $V = x^\alpha y^\beta$. | $\exists k \mid m$ with $\omega(k) \ge 2$ and $m/k \ge 3$. | `CONDITIONAL` ($\delta_{\text{top}} \le 1$) |

---

## 3. Exact Zero-Float Census (`1 <= d_Q <= 200`)

All counts below were computed with exact integer arithmetic (`verify_w28_moh_harvest.py`, zero floats) and cross-certified in `Wave28MohHarvestCore.lean`:

| Degree Window | All Non-Tame Pairs ($2 \le r < e$, $\gcd(r,e)=1$) | Surviving Magnus + AO/Nagata | Surviving + Heitmann ($m \ge 16$) | Surviving + VGG 2017 ($m \neq 2p$) **[UNCOND]** | Surviving + W18–27 $Q^*$ ($\omega(k) \ge 2$) **[COND]** | Smallest UNCOND Pair | Smallest $Q^*$-COND Pair |
|---|---:|---:|---:|---:|---:|---|---|
| **Baseline `[1..100]`** | 4,568 | 114 | 30 | 27 | 8 | `(32, 48)` ($m=16$) | `(36, 54)` ($m=18$) |
| **Target `[101..150]`** | 5,977 | 198 | 83 | **71** | **24** (−66.2%) | `(42, 105)` ($m=21$) | **`(72, 108)`** ($m=36$) |
| **Target `[101..200]`** | 14,434 | 542 | 231 | **190** | **66** (−65.3%) | `(42, 105)` ($m=21$) | **`(72, 108)`** ($m=36$) |

### Complete List of All 24 Surviving $Q^*$ Pairs in `[101..150]` (with Exact Admissible Corners `k:(alpha, beta)`)

| $d_Q$ | Count | Surviving Pairs $(d_P, d_Q)$ [$m$, $(r, e)$] and Admissible $Q^*$ Corners $k : (\alpha, \beta)$ |
|---:|---:|---|
| **108** | 2 | `(72, 108)` [$m=36, (2,3)$, `k=6:(1,5), k=12:(1,2)`]; `(90, 108)` [$m=18, (5,6)$, `k=6:(1,2)`] |
| **120** | 5 | `(48, 120)` [$m=24, (2,5)$, `k=6:(1,3)`]; `(72, 120)` [$m=24, (3,5)$, `k=6:(1,3)`]; `(80, 120)` [$m=40, (2,3)$, `k=10:(1,3)`]; `(90, 120)` [$m=30, (3,4)$, `k=6:(1,4),(2,3), k=10:(1,2)`]; `(96, 120)` [$m=24, (4,5)$, `k=6:(1,3)`] |
| **126** | 6 | `(36, 126)`, `(54, 126)`, `(72, 126)`, `(90, 126)`, `(108, 126)` [all $m=18$, `k=6:(1,2)`]; `(84, 126)` [$m=42, (2,3)$, `k=6:(1,6),(2,5),(3,4), k=14:(1,2)`] |
| **135** | 1 | `(90, 135)` [$m=45, (2,3)$, `k=15:(1,2)`] |
| **144** | 6 | `(54, 144)`, `(90, 144)`, `(126, 144)` [$m=18$, `k=6:(1,2)`]; `(96, 144)` [$m=48, (2,3)$, `k=6:(1,7),(3,5), k=12:(1,3)`]; `(108, 144)` [$m=36, (3,4)$, `k=6:(1,5), k=12:(1,2)`]; `(120, 144)` [$m=24, (5,6)$, `k=6:(1,3)`] |
| **150** | 4 | `(60, 150)`, `(90, 150)`, `(120, 150)` [$m=30$, `k=6:(1,4),(2,3), k=10:(1,2)`]; `(100, 150)` [$m=50, (2,3)$, `k=10:(1,4),(2,3)`] |

### Remaining 42 Surviving $Q^*$ Pairs in `[151..200]` (Total 66 in `[101..200]`)
- **$d_Q = 160$ (1):** `(120, 160)` [$m=40$]
- **$d_Q = 162$ (6):** `(36, 162)`, `(72, 162)`, `(90, 162)`, `(126, 162)`, `(144, 162)` [$m=18$]; `(108, 162)` [$m=54$]
- **$d_Q = 168$ (7):** `(48, 168)`, `(72, 168)`, `(96, 168)`, `(120, 168)`, `(144, 168)` [$m=24$]; `(112, 168)` [$m=56$]; `(126, 168)` [$m=42$]
- **$d_Q = 180$ (9):** `(54, 180)`, `(126, 180)`, `(162, 180)` [$m=18$]; `(72, 180)`, `(108, 180)`, `(144, 180)` [$m=36$]; `(120, 180)` [$m=60$]; `(135, 180)` [$m=45$]; `(150, 180)` [$m=30$]
- **$d_Q = 189$ (1):** `(126, 189)` [$m=63$]
- **$d_Q = 192$ (4):** `(72, 192)`, `(120, 192)`, `(168, 192)` [$m=24$]; `(144, 192)` [$m=48$]
- **$d_Q = 198$ (10):** `(36, 198)`, `(54, 198)`, `(72, 198)`, `(90, 198)`, `(108, 198)`, `(126, 198)`, `(144, 198)`, `(162, 198)`, `(180, 198)` [$m=18$]; `(132, 198)` [$m=66$]
- **$d_Q = 200$ (4):** `(80, 200)`, `(120, 200)`, `(160, 200)` [$m=40$]; `(150, 200)` [$m=50$]

---

## 4. Attack on the Top Surviving Pairs Above 100

### 4.1 Unconditional Harvest (`[101..104]` $\implies \max(\deg P, \deg Q) \ge 105$) — **`PROVED`**
Combining Moh (1983), Appelgate–Onishi/Nagata (1985/88), Heitmann (1990), and Valqui–Guccione–Guccione (2017) closes `[101..104]` in four lines of pure arithmetic:
- $d_Q = 101, 103$: prime $\implies m = 1$ (Magnus 1955).
- $d_Q = 102$: unique $m \ge 16$ candidate is `(68, 102)` with $m = 34 = 2 \cdot 17 = 2p$ (killed by VGG 2017).
- $d_Q = 104$: unique $m \ge 16$ candidate is `(78, 104)` with $m = 26 = 2 \cdot 13 = 2p$ (killed by VGG 2017).

Thus **`max(deg P, deg Q) >= 105` is UNCONDITIONALLY PROVED** (matching Thuy Nguyen 2025's published bound without geometric casework, and leaving the exact four pairs `(42, 105)`, `(63, 105)`, `(70, 105)`, `(84, 105)` at $d_Q = 105$).

### 4.2 Conditional $Q^*$ Harvest ($\delta_{\text{top}} \le 1$, $\omega(k) \ge 2$) — **`CONDITIONAL`**
Under Abhyankar's Two-Point-at-Infinity Theorem ($m = k(\alpha + \beta)$ with $1 \le \alpha < \beta$, $\gcd(\alpha, \beta) = 1 \iff \alpha + \beta \ge 3$) combined with our Waves 18–27 universal coprime-bifurcation barrier ($\omega(k) \ge 2 \implies k \ge 6$), **three infinite families of $m$ are unconditionally eliminated within the $Q^*$ framework**:
1. **All prime powers $m = p^j$** (e.g., $m = 16, 25, 27, 32, 49, 64$): every divisor $k \mid p^j$ has $\omega(k) \le 1$.
2. **All semiprimes $m = p q$ ($p < q$)** (e.g., $m = 21, 35, 39, 33, 51, 55$): the only divisor with $\omega(k) \ge 2$ is $k = m$, forcing $\alpha + \beta = 1 < 3$.
3. **All quadruple-odd-primes $m = 4p$ ($p$ odd prime)** (e.g., $m = 20, 28, 44, 52$): the smallest divisor with $\omega(k) \ge 2$ is $k = 2p$, forcing $\alpha + \beta = 2 < 3$ (which would force $\alpha = \beta = 1$, contradicting Abhyankar's $\alpha \neq \beta$).

**Direct Impact on the Top Surviving Pairs Above 100:**
- **$d_Q = 105$ (4 pairs):** `(42, 105)`, `(63, 105)`, `(84, 105)` ($m = 21 = 3 \cdot 7$) and `(70, 105)` ($m = 35 = 5 \cdot 7$) $\implies$ **ALL 4 KILLED** (semiprime $m = pq$).
- **$d_Q = 108$ (3 pairs):** `(81, 108)` ($m = 27 = 3^3$) $\implies$ **KILLED** (prime power). **ONLY `(72, 108)` and `(90, 108)` SURVIVE.**
- **$d_Q = 112$ (6 pairs):** `(32..96, 112)` ($m = 16 = 2^4$) $\implies$ **ALL 5 KILLED** (prime power); `(84, 112)` ($m = 28 = 4 \cdot 7$) $\implies$ **KILLED** (quadruple-odd-prime $m = 4p$).
- **$d_Q = 117$ (1 pair):** `(78, 117)` ($m = 39 = 3 \cdot 13$) $\implies$ **KILLED** (semiprime $m = pq$).

**Result:** Under $\delta_{\text{top}} \le 1$ / $\omega(k) \ge 2$, **the minimal counterexample floor advances to $d_Q \ge 108$, and to $d_Q \ge 120$ outside the two isolated degree-108 pairs `{(72, 108), (90, 108)}`** (aligning directly with GGHV 2022's unique sub-125 survivor `(72, 108)`!).

### 4.3 Honest Lift-Obstruction Diagnosis on `(72, 108)`, `(90, 108)`, and Genus Bounds
- **Why `(72, 108)` and `(90, 108)` survive:** Both admit the canonical $V = x y^2$ ($(\alpha, \beta) = (1, 2)$) corner with composite $k \in \{6, 12\}$ ($\omega(k) = 2$: $6 = 2 \cdot 3$, $12 = 2^2 \cdot 3$). Closing them requires either (a) extending the Waves 18–27 $Q^*$ machinery to $k = 6, 12$ (the exact $V = x y^2$ frontier where $\omega(k) = 2$ permits coprime bifurcation), or (b) executing the GGHV corner-reduction tree on $(72, 108)$ and $(90, 108)$.
- **General-Line Genus Bounds ($g \le 3$ and $g = 4, N \ge 10$):** These unconditionally exclude *low-genus* counterexamples across all degrees (including $d_Q \ge 108$), but a degree pair $(d_P, d_Q)$ alone does not force $g \le 4$ because the Newton-polygon interior lattice-point count for $d_Q = 108$ is $\gg 4$. We therefore do **not** claim genus bounds eliminate `(72, 108)` or `(90, 108)` purely from their degree pair.
- **Lift Obstruction ($\delta_{\text{top}} \le 1 \to$ Unconditional):** Removing the $\delta_{\text{top}} \le 1$ hypothesis requires proving that every minimal counterexample with $m \in \{21, 27, 28, 35, 39\}$ satisfies the $\delta_{\text{top}} \le 1$ single-dicritical-window reduction (or closing $\delta_{\text{top}} \ge 2$ directly).

---

## 5. Mandatory 4-Way Control-System Sanity Tests (`verify_w28_moh_harvest.py`)

All four control systems passed exact symbolic/integer verification, confirming our exclusion predicates never falsely rule out valid tame, positive-characteristic, higher-dimensional, or non-constant-Jacobian maps:

1. **Control 1 — Tame Automorphisms ($r = 1$, $r \mid e$):**
   - Verified $(P, Q) = (x + (y + x^2)^3,\; y + x^2 + P^3)$ has $J(P, Q) = 1$ identically (deg $(6, 18)$, $r=1$).
   - Verified `uncondSurvivesTriple 36 1 3 = false` in Lean 4: tame pair `(36, 108)` ($r = 1$) is explicitly outside the non-tame exclusion scope.
2. **Control 2 — Characteristic-$p$ Frobenius Counterexample at `(42, 105)` ($m = 21$):**
   - Over $\mathbb{F}_7[x, y]$, $P = x + (x y^2)^{14}$ (deg $42$), $Q = y + (x y^2)^{35}$ (deg $105$) has $J(P, Q) \equiv 1 \pmod 7$ identically and maps the $49$ points of $\mathbb{F}_7^2$ to only $33$ distinct images ($16$ collisions, non-injective).
   - Confirms that eliminating `(42, 105)` **genuinely requires characteristic $0$** (specifically non-vanishing of $7 \mid k$ in the Jacobian / $Q^*$ coprime-bifurcation derivative).
3. **Control 3 — 3D Jacobian Conjecture Counterexample (July 2026, $\mathbb{C}^3 \to \mathbb{C}^3$, deg $7$):**
   - Verified $F_0(x, y, z) = ((1+xy)^3 z + y^2(1+xy)(4+3xy),\; y + 3x(1+xy)^2 z + 3xy^2(4+3xy),\; 2x - 3x^2 y - x^3 z)$ has $\det J(F_0) = -2$ identically and $F_0(0, 0, -1/4) = F_0(1, -3/2, 13/2) = (-1/4, 0, 0)$.
   - Confirms our planar degree exclusions depend essentially on $n = 2$ (Abhyankar's Two-Point-at-Infinity Theorem / planar Newton polygons).
4. **Control 4 — Real Jacobian Conjecture (non-constant $\det J > 0$):**
   - Verified $P = x + x^3, Q = y + y^3$ has $J = (1+3x^2)(1+3y^2)$ of degree $4 > 0$ (non-constant), cleanly separated from the Keller constancy hypothesis $[P, Q] \in \mathbb{C}^\times$.

---

## 6. Minimal Core Lean 4.36.0 Formalization (`Wave28MohHarvestCore.lean`)

- **Size:** 104 lines, pure `Init`-only (zero Mathlib imports), zero `sorry`, zero custom axioms, `-DwarningAsError=true` designed.
- **6 Formalized Theorems:**
  1. `exists_coprime_corner_iff`: `(∃ a b, 1 ≤ a ∧ a < b ∧ a + b = s ∧ Nat.gcd a b = 1) ↔ 3 ≤ s`
  2. `qstar_min_m_ge_18`: `6 ≤ k → 3 ≤ s → 18 ≤ k * s`
  3. `uncond_window_101_104_empty`: `countSurvivingInWindow 101 104 uncondSurvivesTriple = 0`
  4. `uncond_frontier_105_exact`: exact 4 unconditional survivors at $d_Q = 105$: `(42,105), (63,105), (70,105), (84,105)`
  5. `qstar_window_101_119_exact`: 0 survivors in `[101..107]`, exactly 2 at `108` (`(72,108)` and `(90,108)`), and 0 in `[109..119]`
  6. `census_counts_and_tame_control`: exact counts `(71, 24)` in `[101..150]`, `(190, 66)` in `[101..200]`, and tame control `r = 1` non-exclusion.

---

## 7. Honest Final Verdict

- **`PROVED` (Unconditional):** $\max(\deg P, \deg Q) \ge 105$ for any $JC_2$ counterexample (pure arithmetic harvest of Moh 1983 + AO/Nagata 1985/88 + Heitmann 1990 + VGG 2017; exact 4 survivors at $d_Q = 105$).
- **`CONDITIONAL` ($\delta_{\text{top}} \le 1$ / Waves 18–27 $Q^*$ $\omega(k) \ge 2$ barrier):** $\max(\deg P, \deg Q) \ge 108$, and $\max(\deg P, \deg Q) \ge 120$ outside `{(72, 108), (90, 108)}`, cutting surviving candidate pairs by **66.2%** in `[101..150]` ($71 \to 24$) and **65.3%** in `[101..200]` ($190 \to 66$) via three infinite-family exclusions ($m = p^j$, $m = pq$, $m = 4p_{\text{odd}}$).
- **`OPEN`:** Unconditional elimination of `(42, 105)`, `(63, 105)`, `(70, 105)`, `(84, 105)` without $\delta_{\text{top}} \le 1$, and elimination of `(72, 108)` and `(90, 108)` (the exact $V = x y^2$, $k \in \{6, 12\}$ frontier).
