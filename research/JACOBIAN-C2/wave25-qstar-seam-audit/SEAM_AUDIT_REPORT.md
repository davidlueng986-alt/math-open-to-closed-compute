# Wave 25 Track W25-07: Global Exhaustive Seam Audit (`Q* => JC_2`)

- **Date**: December 3, 2026
- **Scope**: Adversarial audit of Waves 18–24 (`W18` through `W24-05`) in `davidlueng986-alt/math-open-to-closed` (`main`)
- **Accompanying Deliverables**:
  - `MASTER_COVERAGE_MATRIX.md` — Exhaustive logical case-split tree from arbitrary $\mathrm{JC}_2$ counterexample $(P, Q) \in \mathbb{C}[x, y]^2$ through every partition, slope, band, and composite-divisor branch.
  - `QStarMasterSeamSkeleton.lean` — Pure Lean 4.36.0 core (`Init` only, zero imports, zero `sorry`, `#print axioms` on every public theorem) formalizing the exact logical exhaustiveness of the case split and isolating the exact remaining open hypotheses as explicit theorem parameters.
  - `verify_w25_seam_audit.py` — Exact zero-float Python/SymPy verifier reproducing every seam finding and control-system sanity check (100% PASS).

---

## 1. Executive Verdict: Honest `PROVED` vs. `OPEN` Ledger

**GLOBAL VERDICT**: **`OPEN` — `Q* => JC_2` is NOT near unconditional closure, and two flagship Wave 24 closure headlines contain genuine mathematical seams that retract previously claimed closed values of $m$.**

Specifically, our adversarial seam audit uncovered **6 distinct structural seams** across Waves 18–24, of which **3 are critical mathematical gaps that directly refute headline Wave 24 claims**:

| Headline Wave 24 Claim (`WAVE24_JC2_QSTAR_FINAL_SUMMARY_20261202.md`, [`a895e095`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/a895e095576c993c03c12e701c47b1262a679467)) | Audit Verdict | True Unconditional Status | Exact Seam Causing Retraction |
| :--- | :---: | :--- | :--- |
| **"100% ALL $m \in \{1, \dots, 9\}$ CLOSED"** | **`REFUTED`** | Only **$m \in \{1, 2, 3, 4, 5, 7\}$** are 100% unconditionally closed among $m \le 9$. **$m \in \{6, 8, 9\}$ are `OPEN`!** | **Seam 1 (Non-Squarefree $V^k$ Misclassification)**: `W23-01` & `W24-03` misclassified `(4,2)` ($m=6$), `(6,2),(4,2,2)` ($m=8$), and `(6,3)` ($m=9$) as Obstruction I; they are Obstruction II ($g_P^* = V^k$, $V$ non-squarefree), explicitly noted as open by `W24-05` Sec. 3! |
| **"100% ALL primes $m \le 19$ CLOSED" & "$m \in \{17, 18, 19, 20, 22\}$ CLOSED"** | **`REFUTED`** | Only **primes $m \in \{2, 3, 5, 7, 11, 13\}$** (all primes $\le 13$) and all Obstruction I with $a_0 + E_0 \le 15$ are unconditionally closed. **$m \in \{17, 18, 19, 20, 22\}$ (including primes $17, 19$) are `REOPENED`!** | **Seam 2 (Depth-2 $\delta_1 = 0$ Constant Shift)** AND **Seam 3 (Fractional Top-Edge Slope $\delta_{\mathrm{top}} = p/q < 1$ at $u_0 = x$)** both embed the unique minimal `W24-01`-surviving corner $(a, E) = (12, 4)$ into EVERY $m \ge 17$! |
| **"`Q* => JC_2` Front-End Reduction"** | **`PROVED` (with $\delta \le 1$ caveat)** | Airtight over $\mathbb{C}$ ($\operatorname{char} 0$) to monic $(mr, me)$ with $2 \le r < e$, $\gcd(r,e) = 1$, $m \ge 2$, and top-edge slope **$\delta \le 1$**. | **Seam 3 & Seam 6**: The reduction guarantees $\delta \le 1$ (NOT $\delta = 1$!). Waves 20–24 silently assumed $\delta = 1$, dropping $\delta = p/q < 1$ at $u_0 = x$. |
| **"All $\delta_i \ge 0$ trees, all pure-square & pure-cube ($V$ squarefree), all unbalanced & balanced negative-slope in-band"** | **`PROVED`** | Genuinely proved for $\delta = 1$ (and $\delta \le 1$ where $V$ is squarefree and $k$ satisfies Barrier B1/C1/C2 hypotheses). | Subject to **Seam 4** (composite $k \ge 8$ / $k > e + r + 1$ / multi-step $\hat{h}_s$-carry) and **Seam 5** ($\delta > 1$ for standalone `Q*`). |

**True Unconditionally Closed $m$-Inventory (All Coprime $r, e \ge 2$, All Partitions, All $\delta \le 1$, All Depths)**:
- **`PROVED` (100% Unconditionally Closed)**: **$m \in \{1, 2, 3, 4, 5, 7, 11, 13\}$** (all primes $m \le 13$, plus $m = 1$ and $m = 4$).
- **`OPEN` (First Unclosed Composite $m$)**: **$m = 6$** via partition `(4, 2)` ($V = L_1^2 L_2, k = 2$, Seam 1).
- **`OPEN` (First Unclosed Prime $m$)**: **$m = 17$** via corner $(12, 4)$ embedded by Depth-2 $\delta_1 = 0$ shift ($a_0 = 13 \to a_1 = 12, E_0 = 4$, Seam 2) OR fractional top-edge slope $\delta_{\mathrm{top}} = 4/5 < 1$ at $u_0 = x$ (Seam 3).

---

## 2. Detailed Adversarial Findings: All 6 Seams

### SEAM 1 (CRITICAL — `REFUTED` Wave 24 Claim): Misclassification of Non-Squarefree $g_P^* = V^k$ in $m \in \{6, 8, 9, 10, 12, \dots\}$

- **Affected Modules**:
  - `W23-01` ([`53308245`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/53308245bb3d79c90820f18741c1b81649fbfd09))
  - `W24-03` ([`7974a7d3`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/7974a7d313208e9a421690543cd80321b36127ee), `verify_w24_qstar_barB2.py` line 44: `obs1_p9 = [p for p in all_p9 if len(set(p)) > 1]`)
  - `W24-05` ([`03f112ea`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/03f112ea2f7b0212d0f031981a384509687c94eb), Section 3 — explicitly flagged this!)
  - `WAVE24_JC2_QSTAR_FINAL_SUMMARY_20261202.md` ([`a895e095`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/a895e095576c993c03c12e701c47b1262a679467) — contradicted `W24-05` Sec. 3 by claiming "100% ALL $m \in \{1..9\}$ CLOSED").
- **Exact Mechanism of the Seam**:
  - Obstruction I (where $r_L(x) \not\equiv 0$ for all $1 \le j < m$) holds **if and only if** $\gcd(a_1, \dots, a_s) = 1$.
  - Whenever $k := \gcd(a_1, \dots, a_s) \ge 2$, we have $g_P^* = V^k$ with $m = k m_0$, so $(g_P^*)^{j/m} = V^{j/m_0} \in \mathbb{C}[x]$ whenever $m_0 \mid j$, collapsing the fractional Puiseux remainder $r_L \equiv 0$! This is **Obstruction II**, NOT Obstruction I — regardless of whether the multiplicities $a_i$ are equal!
  - `W24-03` filtered Obstruction I by `len(set(p)) > 1` (unequal multiplicities) instead of `math.gcd(*p) == 1`. That erroneously routed **4 non-squarefree $V^k$ partitions in $m \le 9$** into Obstruction I:
    - **$m = 6$**: `(4, 2)` $\implies V = L_1^2 L_2, \; k = 2$
    - **$m = 8$**: `(6, 2)` ($V = L_1^3 L_2, k = 2$) and `(4, 2, 2)` ($V = L_1^2 L_2 L_3, k = 2$)
    - **$m = 9$**: `(6, 3)` $\implies V = L_1^2 L_2, \; k = 3$
    - (And for $m = 10..18$: 5 partitions at $m=10$, 9 at $m=12$, 13 at $m=14$, 6 at $m=15$, 18 at $m=16$, 33 at $m=18$ — verified in `verify_w25_seam_audit.py` Test 1.)
  - **Why Neither Side Closes Them**:
    - Obstruction I proofs (`W23-01` `TNDD`, `W24-01`) assume $r_L \not\equiv 0$ (which fails at $m_0 \mid j$).
    - Obstruction II $h_P$-adic proofs (`W23-03` Thm 1, `W24-02`, `W24-04` Thm 3, `W24-05` Thm 2) explicitly require **$V$ squarefree** so that $V'(x_i) \ne 0$ at every root of $V$. When $V = L_1^2 L_2$ has a multiple root $L_1$, $V'|_{L_1=0} = 0$ breaks the $V$-adic / $h_P$-adic residue denominator and Level-$r$ Lockout!
    - `W22-04` ([`0c1665ff`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/0c1665ff5c05e3556147d4e90468164ebf70aa6f)) only closed `(6, 3)` for the single pair $(r, e) = (2, 3)$, and `W23-05` ([`f1f7a420`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/f1f7a420d10a62ae930ad09404cc33bd6594bebe)) / `W24-03` Part 2 only proved $J_{\mathrm{wt}} > 0$ along the splitting tree (not an all-$(r, e)$ kill of the non-squarefree $h_P$-adic fractional terms).
- **Epistemic Verdict**: **`OPEN` (Hypothesis `OPEN #5`)**. True closed composite $m \le 9$ drops from $\{4, 6, 8, 9\}$ to **$\{4\}$ only**.

---

### SEAM 2 (CRITICAL — `REFUTED` Wave 24 Claim): `W24-01` Depth-1-Only Scan Misses Depth-2 $\delta_1 = 0$ Constant-Shift Embeddings for ALL $m \ge 17$

- **Affected Modules**: `W24-01` ([`85485576`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/8548557652df0ac3e1f1b68249943b25a0b324fa), `verify_w24_qstar_barA.py` `test_3`), `WAVE24_JC2_QSTAR_FINAL_SUMMARY_20261202.md` ([`a895e095`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/a895e095576c993c03c12e701c47b1262a679467)).
- **Exact Mechanism of the Seam**:
  - `W24-01` `test_3` (3A/3B) scanned only Depth-1 corners $(a_0, E_0)$ satisfying **$a_0 + E_0 = m$**.
  - However, in $\mathbb{C}[u_0, y]$, a valid polynomial coordinate shift $u_1 = u_0 - c_1$ (**slope $\delta_1 = 0$**) can split a root $u_0^{a_0} y^{E_0}$ ($E_0 = m - a_0$) into $(u_0 - c_1)^{a_1} \cdot (\text{other factors of degree } a_0 - a_1) \cdot y^{E_0}$, yielding a Depth-2 corner $(a_1, E_1)$ with **$a_1 < a_0$ and $E_1 = E_0 = m - a_0$**, so **$a_1 + E_1 < m$**!
  - Because `W24-01` proved that the unique minimal corner $(a, E)$ surviving BOTH Theorem A ($q_1 \mid E$) and Obstruction I-C ($L_F + t_{\min} > g$) is **$(a, E) = (12, 4)$** ($a' = 3, \delta = -1/4, c_{\mathrm{num}} = 5, r = 3, e = 4, N = 20, g = 5, D_0 = 4, L_F + t_{\min} = 6 > 5$):
    - **For ALL $a + E \le 15$**: Our exhaustive $M$-independent scan (`verify_w25_seam_audit.py` Test 2) proves **ZERO** corners survive Theorem A! Hence **$m \le 15$ (including prime $m = 13$) remains 100% CLOSED** under Seam 2!
    - **For EVERY $m \ge 17$** (specifically reopening $m \in \{17, 18, 19, 20, 22\}$, including **primes $m = 17$ and $m = 19$**!): Setting $a_0 = m - 4 \ge 13$ ($E_0 = 4$) and applying a $\delta_1 = 0$ shift $a_0 \to a_1 = 12$ produces the exact surviving corner $(a_1, E_1) = (12, 4)$!
- **Epistemic Verdict**: **`OPEN` (subsumed into Hypothesis `OPEN #1`)**. Reopens $m \in \{17, 18, 19, 20, 22\}$ (primes $17, 19$).

---

### SEAM 3 (CRITICAL — `REFUTED` Wave 24 Claim): Fractional Top-Edge Slope $\delta_{\mathrm{top}} = p/q < 1$ at $u_0 = x$ Reopens ALL $m \ge 17$ Without Even Needing Depth 2

- **Affected Modules**: All Waves 20–24 Obstruction I & II modules (`W20`–`W24-05`) that hardcoded $E_0 = m - a_0$ ($\delta_{\mathrm{top}} = 1$).
- **Exact Mechanism of the Seam**:
  - For a minimal-degree $\mathrm{JC}_2$ counterexample $(P, Q)$ after generic $\mathrm{GL}_2(\mathbb{C})$ shear, $\deg_x P = \deg P = rm$. If $P$ has **1 point at infinity** ($P_{\mathrm{top}}^{\mathrm{hom}} = x^{rm}$), the top Newton polygon edge has slope $\delta_{\mathrm{top}} = p/q$ with **$0 < p < q, \; \gcd(p, q) = 1$** ($\delta_{\mathrm{top}} < 1$).
  - Nonzero roots of $g_P^*$ have multiplicity $a_0 \le m/q \le m/2$ (High Regime), **but the $\mu_q$-fixed root $u_0 = x$** can have arbitrary $a_0 > m/2$ with $q \mid (m - a_0)$ and Newton-polygon corner $(a_0, E_0)$ where **$E_0 = (m - a_0) \cdot \frac{p}{q} < m - a_0$** (hence $a_0 + E_0 < m$)!
  - **Exact Consequence (`verify_w25_seam_audit.py` Tests 2 & 3)**:
    - For ALL $m \le 15$: since $a_0 + E_0 < m \le 15$, Test 2 proves **ZERO** Theorem-A survivors exist! Thus $m \le 15$ (including prime $m = 13$) is **genuinely safe** from Seam 3!
    - For EVERY $m \ge 17$: taking $a_0 = 12$ and $\delta_{\mathrm{top}} = \frac{4}{m - 12} < 1$ (e.g., $\delta_{\mathrm{top}} = 4/5$ at **prime $m = 17$**, $\delta_{\mathrm{top}} = 2/3$ at $m = 18$, $\delta_{\mathrm{top}} = 4/7$ at **prime $m = 19$**, $\delta_{\mathrm{top}} = 1/2$ at $m = 20$, $\delta_{\mathrm{top}} = 2/5$ at $m = 22$) creates the exact `W24-01`-surviving corner $(a_0, E_0) = (12, 4)$ directly at Depth 1!
- **Epistemic Verdict**: **`OPEN` (subsumed into Hypothesis `OPEN #1`)**. Independently refutes Wave 24's closure claim for $m \in \{17, 18, 19, 20, 22\}$ (primes $17, 19$).

---

### SEAM 4 (HIGH — Documented + Integration Gaps): Composite-$k$ and Large-$k$ Lift Obstructions in Squarefree $V^k$

- **Affected Modules**: `W24-02` ([`33dd61b4`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/33dd61b4d6b33195f35dcf7c03c9822d3e0c0a82)), `W24-04` ([`57058696`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/570586968b1dd25fd8c7054a5b734cdb4d6c3522)).
- **Three Distinct Sub-Seams**:
  - **Seam 4A (`OPEN #2` — Lift Obstruction E-2)**: `W24-02` closes squarefree $V^k$ when $k \le e + r + 1$, but leaves open the multi-scale $\Delta_{s_0} = 1$ simple-root shift when **$k > e + r + 1$** (minimal witness: $r = 2, e = 3, k = 7 > 6$). Requires a shifted-root $\tilde{D}_{\mathrm{LCM}}$.
  - **Seam 4B (`OPEN #3` — `W24-04` vs. `W24-02` Integration Seam)**: `W24-04` Barrier C1 proves the augmented-valuation $v_s$ Vector Annihilator ONLY for squarefree $W_{s,\nu}$ and double-root $d_s = 3$ (covering all $k \in \{4, 6\}$). Terminal $d_s \ge 4$ ($k \ge 8$) with root multiplicity $\ge 3$ was solved at the $h_P$-residue level in `W24-02`, but has **NOT** been lifted through `W24-04`'s global polynomial multiplier $\hat{D}_{\mathrm{LCM}}$ on $v_s$.
  - **Seam 4C (`OPEN #4` — Lift Obstruction F-2)**: Multi-step $\hat{h}_s$-carry decay in silent composite-$k$ cascades ($k = d_0 > d_1 > \dots > d_s$ with $\ge 2$ silent steps) is only proved for 1-step $m = 8$ `(4, 4)` ($k = 4 \to 2, m_0 = 2$).

---

### SEAM 5 (MEDIUM — Scope Boundary): `W24-05` Level-$r$ Lockout Floor Requires $\delta \le 1$ (Breaks for Standalone `Q*` with $\delta > 1$)

- **Affected Modules**: `W24-05` ([`03f112ea`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/03f112ea2f7b0212d0f031981a384509687c94eb), Theorem 2).
- **Exact Mechanism**: `W24-05` Thm 2 hardcodes the valuation floor `2` from $v(\gamma_u - \gamma_v) + v(y) = 1 + 1/\delta = 2$ (at $\delta = 1$). Since $1 + 1/\delta \ge 2 \iff \delta \le 1$ (formalized in `QStarMasterSeamSkeleton.lean` as `seam5_lockout_floor_dichotomy`), the floor **holds** for all $\mathrm{JC}_2$ counterexamples (which satisfy $\delta \le 1$ after linear shear), **but fails** for standalone `Q*` pairs with $\delta = p/q > 1$ (where $1 + q/p \in (1, 2)$).
- **Epistemic Verdict**: Safe for `Q* => JC_2` ($\delta \le 1$), **`OPEN` (`OPEN #6`)** for unconstrained standalone `Q*` ($\delta > 1$).

---

### SEAM 6 (LOW / VERIFIED AIRTIGHT WITH CAVEAT): 7-Domain OR-Gate & `Q* => JC_2` Front-End Reduction

- **Affected Modules**: `W15-Q*` ([`efa0941c`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/efa0941cad089254a1f66eb98217bbf34f6776e7)), `W18-01` ([`c2095044`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/c2095044b3f036d7fec42d616fc8d8b3f6e0e023)), `EQUIVALENT_SMALL_PROBLEMS_DAG.md` ([`220f4836`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/220f483683cfe3246954df35b80286a094f214e7)).
- **Step-by-Step Audit of the Reduction Chain**:
  1. **Arbitrary $\mathrm{JC}_2$ counterexample $(P, Q) \in \mathbb{C}[x, y]^2$** $\to$ minimize $\deg P + \deg Q$ over $\mathrm{Aut}(\mathbb{C}[x, y])$.
  2. **Non-divisibility**: Abhyankar–Moh / Suzuki / Jung implies $\deg P \nmid \deg Q$ and $\deg Q \nmid \deg P$, so $\deg P = mr, \; \deg Q = me$ with $m = \gcd(\deg P, \deg Q) \ge 1$, $\gcd(r, e) = 1$, and WLOG $2 \le r < e$ ($e \ge 3$).
  3. **Generic $\mathrm{GL}_2(\mathbb{C})$ linear shear**: Makes both $P, Q$ monic in $x$ with $\deg_x P = \deg P = mr$ and $\deg_x Q = \deg Q = me$. This **strictly enforces $\delta_{\mathrm{top}} \le 1$** (no monomial $x^i y^j$ has $i + j > mr$, so every Newton-polygon edge left of $(mr, 0)$ has slope $\delta \le 1$).
  4. **Linear Tschirnhausen centering** ($x \mapsto x - c y$ to kill $[x^{rm-1}]P$): Preserves total degree and $\delta_{\mathrm{top}} \le 1$ (char 0 required to divide by $rm$).
  5. **$m = 1$ elimination**: Magnus (1955) / Abhyankar–Moh (1975) + Tschirnhausen forces $m \ge 2$.
  6. **Single-root partition `(m)` elimination**: $[x^{m-1}]g_P^* = 0$ in char 0 forces $g_P^* \ne (x - c y)^m$ (when $P_{\mathrm{top}}^{\mathrm{hom}} = x^{rm}$, this lands in $\delta_{\mathrm{top}} < 1$, i.e. Seam 3).
- **Verdict**: The `JC_2 => Q*` front-end reduction (with $\delta_{\mathrm{top}} \le 1$, char 0) is **`PROVED`** and has no hidden gap in the 7-Domain OR-Gate itself, **provided** downstream `Q*` modules handle $\delta_{\mathrm{top}} < 1$ (Seam 3) rather than assuming $\delta_{\mathrm{top}} = 1$.

---

## 3. Exact Summary of Remaining Open Frontier (5 + 1 Hypotheses)

To achieve an unconditional proof of `Q* => JC_2` (and hence $\mathrm{JC}_2$ over $\mathbb{C}$), **all 5** of the following isolated hypotheses (formalized as explicit parameters in `QStarMasterSeamSkeleton.lean`) must be closed:

1. **`OPEN #1` (Obstruction I-C Collapse Locus, $a + E \ge 16$, $q_1 \mid E$)**: Close the $q_1 \mid E$ sub-leading $\Omega_\mu$-shell obstruction starting at corner $(12, 4)$ ($m = 16$ at $\delta = 1$, and embedded into ALL $m \ge 17$ — including primes $17, 19$ — via Seam 2 Depth-2 $\delta_1 = 0$ shift and Seam 3 $\delta_{\mathrm{top}} < 1$).
2. **`OPEN #2` (Seam 4A — Lift Obstruction E-2)**: Close squarefree $V^k$ multi-scale $\Delta_{s_0} = 1$ simple-root shift for $k > e + r + 1$ (first at $r = 2, e = 3, k = 7$).
3. **`OPEN #3` (Seam 4B — Barrier C1 / B1 Integration for $k \ge 8$, mult $\ge 3$)**: Lift `W24-02`'s $h_P$-residue kill for terminal $d_s \ge 4$ ($k \ge 8$) with root multiplicity $\ge 3$ through `W24-04`'s global polynomial multiplier $\hat{D}_{\mathrm{LCM}}$ on $v_s$.
4. **`OPEN #4` (Seam 4C — Lift Obstruction F-2)**: Prove multi-step $\hat{h}_s$-carry decay for silent composite-$k$ cascades of depth $\ge 2$.
5. **`OPEN #5` (Seam 1 — Non-Squarefree $V^k$ Obstruction II)**: Close ALL partitions with $\gcd(a_1, \dots, a_s) = k \ge 2$ and unequal multiplicities (starting at $m = 6$ `(4, 2)`, $m = 8$ `(6, 2), (4, 2, 2)`, $m = 9$ `(6, 3)`), where $V'(x_i) = 0$ breaks squarefree $h_P$-adic and Level-$r$ Lockout proofs.
6. *(Standalone `Q*` only, not needed for $\mathrm{JC}_2$)* **`OPEN #6` (Seam 5)**: Level-$r$ Lockout for $\delta_{\mathrm{top}} > 1$.
