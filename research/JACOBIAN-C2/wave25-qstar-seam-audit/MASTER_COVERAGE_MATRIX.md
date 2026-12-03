# Wave 25 Track W25-07: Exhaustive Case-Split Coverage Matrix (`JC_2 -> Q*`)

- **Date**: December 3, 2026
- **Companion Files**: `SEAM_AUDIT_REPORT.md`, `QStarMasterSeamSkeleton.lean`, `verify_w25_seam_audit.py`
- **Epistemic Tags**: `PROVED` (unconditionally closed), `CONDITIONAL` (closed only under an explicit restriction noted in the seam column), `OPEN` (genuinely unclosed), `REFUTED` (previously claimed closed in Waves 18–24, disproved by seam audit).

---

## 1. Stage 0: Front-End Reduction (`JC_2` Counterexample $\to$ Normalized `Q*`)

| Stage | Reduction Step | Required Hypotheses | Output Parameter Space | Status | Source / Seam Audit |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **0.1** | Arbitrary $(P, Q) \in \mathbb{C}[x, y]^2$ with $\det J(P, Q) \in \mathbb{C}^\times$, non-automorphism $\to$ minimize $\deg P + \deg Q$ over $\mathrm{Aut}(\mathbb{C}[x, y])$ | $\operatorname{char} = 0$, $\mathbb{C}$ algebraically closed | $\deg P = mr, \; \deg Q = me$, $\gcd(r, e) = 1$, $2 \le r < e$ ($e \ge 3$) | **`PROVED`** | Abhyankar–Moh (1975), `W15-Q*` ([`efa0941c`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/efa0941cad089254a1f66eb98217bbf34f6776e7)) |
| **0.2** | Generic $\mathrm{GL}_2(\mathbb{C})$ linear shear | $\mathbb{C}$ infinite | Monic in $x$ with $\deg_x P = mr, \; \deg_x Q = me \implies$ top Newton edge slope **$\delta_{\mathrm{top}} \le 1$** | **`PROVED`** | **Seam 3 & Seam 6**: Enforces $\delta_{\mathrm{top}} \le 1$, NOT $\delta_{\mathrm{top}} = 1$! |
| **0.3** | Linear Tschirnhausen centering ($[x^{rm-1}]P = 0$) | $\operatorname{char} = 0$ ($rm \ne 0$) | Preserves $\delta_{\mathrm{top}} \le 1$; kills $m = 1$ (Magnus 1955 / AM 1975) and kills `(m)` when $\delta_{\mathrm{top}} = 1$ | **`PROVED`** | `W18-01` ([`c2095044`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/c2095044b3f036d7fec42d616fc8d8b3f6e0e023)); when $P_{\mathrm{top}}^{\mathrm{hom}} = x^{rm}$, falls into $\delta_{\mathrm{top}} < 1$ (Seam 3) |
| **0.4** | Standalone `Q*` with $\delta_{\mathrm{top}} > 1$ (not reachable from minimal $\mathrm{JC}_2$) | N/A | $\delta_{\mathrm{top}} = p/q > 1$ | **`OPEN` (`OPEN #6`)** | **Seam 5**: `W24-05` Level-$r$ Lockout floor $1 + 1/\delta < 2$ breaks here; irrelevant to $\mathrm{JC}_2$ |

---

## 2. Stage 1: Partition Type of $g_P^*$ ($\delta_{\mathrm{top}} \le 1$, $m \ge 2$)

Let $g_P^* = \prod_{i=1}^s L_i^{a_i}$ with $\sum_{i=1}^s a_i = m$ and $k := \gcd(a_1, \dots, a_s) \ge 1$.

| Partition Class | Exact Condition | Minimal $m$ | Branch Destination | Status | Seam Notes |
| :--- | :--- | :---: | :--- | :---: | :--- |
| **P0: Single root `(m)` at $\delta_{\mathrm{top}} = 1$** | $s = 1, a_1 = m, \delta_{\mathrm{top}} = 1$ | $m \ge 2$ | Killed by $[x^{m-1}]g_P^* = 0$ in char 0 | **`PROVED`** | `W18-01` ([`c2095044`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/c2095044b3f036d7fec42d616fc8d8b3f6e0e023)) |
| **P1: Genuine Obstruction I** | $s \ge 2$ and $\gcd(a_1, \dots, a_s) = 1$ | $m = 2$ `(1,1)` | **Stage 2 (Obstruction I Tree)** | **PARTIAL (`OPEN #1`)** | Closed for ALL corners $a + E \le 15$; **OPEN** for $a + E \ge 16$ ($q_1 \mid E$) |
| **P2: Squarefree $V^k$ (Obstruction II-A)** | $s \ge 2$, $k = \gcd(a_i) \ge 2$, all $a_i = k$ ($V = \prod L_i$ squarefree) | $m = 4$ `(2,2)` | **Stage 3 (Squarefree $V^k$ Tree)** | **PARTIAL (`OPEN #2–#4`)** | Closed for $k \in \{2, 3, 4, 6\}$ and $k \le e + r + 1$; **OPEN** for $k > e + r + 1$ & $k \ge 8$ |
| **P3: Non-Squarefree $V^k$ (Obstruction II-B)** | $s \ge 2$, $k = \gcd(a_i) \ge 2$, $\exists a_i \ne a_j$ ($V$ non-squarefree) | **$m = 6$ `(4,2)`** | **Stage 4 (Non-Squarefree $V^k$)** | **`OPEN` (`OPEN #5`)** | **Seam 1 (`REFUTED` W24 claim)**: Misclassified as P1 in `W23-01` & `W24-03`! Reopens $m = 6, 8, 9$! |

---

## 3. Stage 2: Genuine Obstruction I Tree ($\gcd(a_i) = 1$, Partition Class P1)

Classified by `(splitting-tree slope delta_i >= 0 vs. < 0) × (band regime: in-band unbalanced / in-band balanced / above-band J_wt > 0) × (corner depth & top-edge slope delta_top)`:

| Branch ID | Tree Slope $\delta_i$ | Band Regime | Corner / Depth / $\delta_{\mathrm{top}}$ | Status | Proved Module / Remaining Gap |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **I-1** | All $\delta_i \ge 0$ | N/A | All $m$, all coprime $(r, e)$, all $\delta_{\mathrm{top}} \le 1$ | **`PROVED`** | `W22-01`, `W22-03` ([`9e46bcfe`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/9e46bcfeed74ea940be0e2cf07a2263afafe34dc)) |
| **I-2** | $\exists \delta_i < 0$ | In-band **unbalanced** ($J_{\mathrm{wt}} \le 0$) | All $m$, all coprime $(r, e)$ | **`PROVED`** | `W22-03`, `W23-01` `TNDD` ([`53308245`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/53308245bb3d79c90820f18741c1b81649fbfd09)) |
| **I-3** | $\exists \delta_i < 0$ | In-band **balanced** ($J_{\mathrm{wt}} = 0$) | All $m$, all coprime $(r, e)$ | **`PROVED`** | `W23-02`, `W23-04` ([`cb77d894`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/cb77d894dbfc0f1a5bcd97791226340ab09ead69)) |
| **I-4A** | $\exists \delta_i < 0$ | Above-band ($J_{\mathrm{wt}} > 0$) | Any corner $(a, E)$ failing `W24-01` Theorem A ($q_1 \nmid E$ or $j_{\min} \nmid (d_Z - E/q_1)$) — **includes ALL $a + E \le 15$ (all $m \le 15$, all depths, all $\delta_{\mathrm{top}} \le 1$)** | **`PROVED`** | `W24-01` Theorem A ([`85485576`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/8548557652df0ac3e1f1b68249943b25a0b324fa)) + `verify_w25_seam_audit.py` Test 2 (kills ALL $E = 3$ universally, kills $m = 13$) |
| **I-4B** | $\exists \delta_i < 0$ | Above-band ($J_{\mathrm{wt}} > 0$) | **Collapse Locus ($q_1 \mid E$, $a + E \ge 16$)**: minimal corner $(12, 4)$ at $m = 16$ ($\delta_{\mathrm{top}} = 1$), AND embedded into **ALL $m \ge 17$** (incl. primes $17, 19$) via **Seam 2** ($\delta_1 = 0$ shift $a_0 = m - 4 \to 12$) and **Seam 3** ($\delta_{\mathrm{top}} = \frac{4}{m - 12} < 1$ at $u_0 = x$) | **`OPEN` (`OPEN #1`)** | **Seams 2 & 3 (`REFUTED` W24 claim for $m \in \{17, 18, 19, 20, 22\}$)**. Needs sub-leading $\Omega_\mu$-shell / negative-$w$ coupling! |

---

## 4. Stage 3: Squarefree $V^k$ Tree ($g_P^* = V^k$, $V$ squarefree, $k \ge 2$, Partition Class P2)

Classified by `(divisor chain / prime vs. composite k) × (k vs. e + r + 1) × (terminal root multiplicity)`:

| Branch ID | Exponent $k$ / Chain Type | Parameter Regime | Status | Proved Module / Remaining Gap |
| :--- | :--- | :--- | :---: | :--- |
| **II-A1** | $k \in \{2, 3\}$ (pure-square & pure-cube) | All $m = k m_0$, all coprime $(r, e)$, all $\delta_{\mathrm{top}} \le 1$ | **`PROVED`** | `W23-03` ([`607eff2f`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/607eff2f2ffe2c099de3c992405db62cfaefb3d0)) + `W24-05` Level-$r$ Lockout ([`03f112ea`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/03f112ea2f7b0212d0f031981a384509687c94eb)) |
| **II-A2** | Prime $k \ge 5$ | $k \le e + r + 1$, $\delta_{\mathrm{top}} \le 1$ | **`PROVED`** | `W24-02` Barrier B1 ([`33dd61b4`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/33dd61b4d6b33195f35dcf7c03c9822d3e0c0a82)) + `W24-05` Level-$r$ Lockout |
| **II-A3** | Composite $k \in \{4, 6\}$ | All $m = k m_0$, all coprime $(r, e)$, $\delta_{\mathrm{top}} \le 1$ ($d_s \le 3$, 1-step carry) | **`PROVED`** | `W24-04` Barrier C1 ([`57058696`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/570586968b1dd25fd8c7054a5b734cdb4d6c3522)) + `W24-02` (closes $m = 8$ `(4,4)`, $m = 12$ `(6,6)`, etc. for squarefree $V$) |
| **II-A4** | Any $k > e + r + 1$ | Multi-scale $\Delta_{s_0} = 1$ simple-root shift (minimal: $r = 2, e = 3, k = 7$) | **`OPEN` (`OPEN #2`)** | **Seam 4A**: `W24-02` Lift Obstruction E-2; needs shifted-root $\tilde{D}_{\mathrm{LCM}}$ |
| **II-A5** | Composite $k \ge 8$, terminal $d_s \ge 4$ | Terminal root multiplicity $\ge 3$ in `W24-04` $v_s$ Vector Annihilator | **`OPEN` (`OPEN #3`)** | **Seam 4B**: `W24-02` vs. `W24-04` integration gap |
| **II-A6** | Composite $k \ge 8$, silent cascade depth $\ge 2$ | Multi-step $\hat{h}_s$-carry decay ($k = d_0 > d_1 > \dots > d_s$, $\ge 2$ silent steps) | **`OPEN` (`OPEN #4`)** | **Seam 4C**: `W24-02` Lift Obstruction F-2 |

---

## 5. Stage 4: Non-Squarefree $V^k$ Tree ($g_P^* = V^k$, $V$ non-squarefree, $k \ge 2$, Partition Class P3)

| Branch ID | Minimal Witnesses | Why Unclosed | Status |
| :--- | :--- | :--- | :---: |
| **II-B1** | **$m = 6$**: `(4, 2)` ($V = L_1^2 L_2, k = 2$)<br>**$m = 8$**: `(6, 2)`, `(4, 2, 2)` ($k = 2$)<br>**$m = 9$**: `(6, 3)` ($V = L_1^2 L_2, k = 3$)<br>**$m = 10$**: 5 partitions; **$m = 12$**: 9 partitions; ... | **Seam 1**: Both Obstruction I ($r_L \not\equiv 0$) and Obstruction II ($V$ squarefree $\implies V'(x_i) \ne 0$) hypotheses fail simultaneously. `W22-04` only closed `(6, 3)` at $(r, e) = (2, 3)$; `W23-05`/`W24-03` Part 2 only proved $J_{\mathrm{wt}} > 0$ on the splitting tree. | **`OPEN` (`OPEN #5`)** |

---

## 6. Per-$m$ Honest Closure Rollup ($m = 1..19$, All Coprime $r, e \ge 2$, All $\delta_{\mathrm{top}} \le 1$)

| $m$ | Prime? | Obs I (P1) | Squarefree $V^k$ (P2) | Non-SqFree $V^k$ (P3) | **True Global Status** | Wave 24 Claim vs. Audit |
| :-: | :-: | :---: | :---: | :---: | :---: | :--- |
| **1** | No | N/A | N/A | N/A | **`PROVED`** | Confirmed (Magnus / AM) |
| **2, 3, 5, 7, 11, 13** | **Yes** | `PROVED` (Test 2: $a+E \le 15$) | Empty | Empty | **`PROVED`** | Confirmed (**all primes $m \le 13$**) |
| **4** | No | `PROVED` | `PROVED` `(2,2)` | Empty | **`PROVED`** | Confirmed (only closed composite $m$) |
| **6** | No | `PROVED` | `PROVED` `(3,3),(2,2,2)` | **`OPEN`** `(4,2)` | **`OPEN` (Seam 1)** | **Retracted** from W24 "ALL $m \le 9$" |
| **8** | No | `PROVED` | `PROVED` `(4,4),(2,2,2,2)` | **`OPEN`** `(6,2),(4,2,2)` | **`OPEN` (Seam 1)** | **Retracted** from W24 "ALL $m \le 9$" |
| **9** | No | `PROVED` | `PROVED` `(3,3,3)` | **`OPEN`** `(6,3)` | **`OPEN` (Seam 1)** | **Retracted** from W24 "ALL $m \le 9$" |
| **10, 12, 14, 15** | No | `PROVED` (Test 2: $a+E \le 15$) | Partial (`OPEN #2/#3`) | **`OPEN`** (5, 9, 13, 6 parts) | **`OPEN` (Seams 1, 4)** | Correctly open (Obs I closed) |
| **16** | No | **`OPEN`** `(12,4)` | Partial (`OPEN #2–#4`) | **`OPEN`** (18 parts) | **`OPEN` (Seams 1, 4, `OPEN #1`)** | Correctly open |
| **17, 19** | **Yes** | **`OPEN`** `(12,4)` via **Seams 2 & 3** | Empty | Empty | **`OPEN` (Seams 2 & 3)** | **Retracted** from W24 "ALL primes $m \le 19$" |
| **18** | No | **`OPEN`** `(12,4)` via **Seams 2 & 3** | Partial | **`OPEN`** (33 parts) | **`OPEN` (Seams 1–4)** | **Retracted** Obs I closure claim |
