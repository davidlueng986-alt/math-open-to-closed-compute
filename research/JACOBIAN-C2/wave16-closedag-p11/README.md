# JACOBIAN-C2 — Wave 16 (Close-DAG Mission): Cross-Prime $\wp = 3 \leftrightarrow \wp = 11$ Global Coupling on `LAST-EDGE-RESIDUES` `(p=3, 2m=22, L=11)`

- **Date:** November 29, 2026
- **Target Classical DAG Leaf:** `LAST-EDGE-RESIDUES` ($N = p^5, j_T = 4$, general unmarked residues) at the sole remaining prime-fifth-power triple **`(p=3, 2m=22, L=11, u=1)`** ($N = 3^5 = 243, A = mL = 121$), residual bin-2 window $\delta_{\min} \le \frac{1}{4}, \eta \in [\frac{1}{6}, \frac{123}{242})$.
- **Baselines Built Upon (NOT Re-Proved):**
  - Wave 15 (`wave15-closedag-lasteres`, [`b8ed91b7`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/b8ed91b7995cb14ec5943486608ea54803cf9d2b)): Killed $k(t_{\text{prev}}) = 4$ and all $\delta_{\min} > \frac{1}{4}$ ($\eta < \frac{123}{242}$), **PROVED Theorem W15-3** (global $\wp = 11$ integrality of $G_h(W)$ in max-root normalization), and **REFUTED** purely local $\eta$-disk mod-3/mod-9 flex closure via $\tilde{B}_w(W) = 1 - \frac{33}{4} W^4 + \frac{27}{4} W^5$ at $\delta_{\min} = \frac{1}{4}$.
  - Wave 11 Agent 6 ([`b8119619`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/b81196199dab9d137801d14976934500d139ccff)): Complete $R(\eta) \ge 2$ closure ($\eta \le \frac{383}{2420} < \frac{1}{6}$) and all 34 upper-interval prime-power obstructions in $(81, 243)$.
- **Verdict on Pure Char-11 Shabat–Frobenius Global Closure:** **`REFUTED`** as a standalone char-11 obstruction (proved via exact $m = L$ control systems AND a direct `(m=11, L=11, N=243)` char-11 witness).
- **Verdict on Full Closure of `LAST-EDGE-RESIDUES` `(p=3, 2m=22, L=11)` Bin-2 ($\delta_{\min} \le \frac{1}{4}, \eta \in [\frac{1}{6}, \frac{123}{242})$):** **`OPEN`** (sharply constrained by the new $\wp = 11$ dichotomy Theorems W16-1 to W16-3 + explicit Lift-Obstruction Diagnosis).
- **Artifacts:**
  - Pure Lean 4.36.0 core formalization: [`JC2LastEdgeP11W16.lean`](./JC2LastEdgeP11W16.lean) (7 axiom-audited theorems, zero external imports, zero `sorry`, clean for `-DwarningAsError=true`; ready for coordinator batch Lean CI).
  - Exact Python/SymPy verification suite (ZERO floats): [`verify_jc2_w16_p11.py`](./verify_jc2_w16_p11.py) — **100% PASS** (see [`verification_log.txt`](./verification_log.txt)).

---

## 1. Epistemic Status Ledger

| Result | Epistemic Tag | Exact Scope & Mechanism |
| :--- | :---: | :--- |
| **Theorem W16-1:** Exact Char-$L$ Shabat–Frobenius Decomposition, Exact $\mathbb{Z}$-Cartier Identity, Automatic $B = 121$ Redundancy & Order Ceiling $\le Le + 1$ | `PROVED` | For any odd prime $L$ and any $L$-integral odd Shabat polynomial $G_h(W) = \int_0^W C_h(t)^L\, dt$ ($\deg C_h = 2m$, $\deg G_h = 2mL + 1 \equiv 1 \pmod L$), $\overline{G}_h(W) = A(W^L) + W \overline{C}_h(W)^L = E(W)^L + W \overline{C}_h(W)^L \in \overline{\mathbb{F}}_L[W]$ with $E$ odd of degree $\le 2m - 1$. Over $\mathbb{Z}$, $(Lr - 1)[W^{Lr - 1}] C_h^L = L [W^{Lr - 1}](W C_h^{L-1} C_h')$ identically, yielding $A'(U) = -\mathcal{C}(W \overline{C}_h^{L-1} \overline{C}_h')$ (Cartier operator). Because $A'(U)$ is a derivative in char $L$, its $U^{L-1}$ term vanishes automatically — so **§17's $B = 11^2 = 121$ condition $v_{11}([W^{120}] C_h^{11}) \ge 2$ is automatically satisfied by every char-11 Shabat–Frobenius solution**. Moreover, at every nonzero root $\bar{\alpha}$ of $\overline{C}_h$ of multiplicity $e \ge 1$, $[t^{Le+1}]\overline{G}_h(\bar{\alpha} + t) = (\overline{C}_h^{[e]}(\bar{\alpha}))^L \neq 0$, forcing $\operatorname{ord}_{\bar{\alpha}}(\overline{G}_h(W) - \overline{G}_h(\bar{\alpha})) \le Le + 1$. |
| **Theorem W16-2:** Complete $\wp = 11$ Dichotomy for `(p=3, 2m=22, L=11)` (**Regime A** Square-Free vs **Regime B** Forced Opposite-Sign Coalescence) | `PROVED` | Every surviving `(p=3, 2m=22, L=11)` profile (globally $11$-integral by Theorem W15-3, critical values $\pm v$) lies in one of two rigid $\wp = 11$ regimes:<br>• **Regime A ($v_{11}(v) = 0$):** $12 e \le \operatorname{ord}_{\bar{\alpha}}(\overline{G}_h - \bar{v}) \le 11 e + 1 \implies e = 1$. Thus **$\overline{C}_h(W)$ is 100% square-free in $\overline{\mathbb{F}}_{11}[W]$ with $\overline{C}_h(0) \neq 0$**, forcing $v_{11}(\alpha_i) = 0$, $v_{11}(\alpha_i \pm \alpha_j) = 0$ ($i \neq j$), and **$v_{11}(\rho) = v_{11}(\rho - 1) = v_{11}(\rho + 1) = 0$** (contrasting with $v_3(\rho - 1) = \eta \ge \frac{1}{6}$ at $\wp = 3$).<br>• **Regime B ($v_{11}(v) > 0$):** Every unshared root ($e_- = 0$ or $e_+ = 0$) must be simple ($e = 1$), $\operatorname{ord}_{\bar{\alpha}}(E) \ge \max(e_+, e_-)$ (strictly $\ge e + 1$ when $e_+ = e_- \ge 1$), and **$\overline{C}_+, \overline{C}_-$ CANNOT be coprime** ($\deg \gcd(\overline{C}_+, \overline{C}_-) \ge 2$: coprimality forces $\sum \operatorname{ord}(E) \ge 1 + 22 = 23 > 21 = \deg E \implies E \equiv 0 \implies \overline{C}_h = (W^2 - \beta^2)^{11}$ with $1 \le e_+, e_- \le 10$ and $2\min(e_+, e_-) \ge 2$). |
| **Theorem W16-3:** Global $\wp$-Integrality Across All 32 Primes $\{11\} \cup (\text{31 primes in } (81, 243])$ | `PROVED` | Combining Theorem W15-3 ($\wp = 11$) with Wave 11 Agent 6 Theorem 1B (all 31 primes $\wp \in (81, 243]$), $G_h(W)$ is globally $\wp$-integral at all 32 primes $\wp \in \{11, 83, 89, \dots, 241\}$, with $\deg(\overline{G}_h) = 243$ at every one of them ($\wp \nmid 243$). |
| **Standalone Char-11 Shabat–Frobenius Global Closure of `(p=3, 2m=22, L=11)`** | `REFUTED` | Refuted by exact control systems (`m=1, L∈{3,5,7,11}`; `m=2, L=5`; exact $m = L$ analogue `m=3, L=3` with 7 Regime-A solutions over $\mathbb{F}_{3^7}$ and 2 Regime-B families) AND by the direct `(m=11, L=11, N=243)` Regime-B witness $\overline{C}_+(W) = (W - 1)^6(W + 1)^5$, $\overline{G}_h(W) = W(W^2 - 1)^{121}$ in $\mathbb{F}_{11}[W]$. |
| **Full Closure of `LAST-EDGE-RESIDUES` `(p=3, 2m=22, L=11)` Bin-2 ($\delta_{\min} \le \frac{1}{4}, \eta \in [\frac{1}{6}, \frac{123}{242})$)** | `OPEN` | Remains open; sharp Lift-Obstruction Diagnosis in §2. |

---

## 2. Mandatory Control-System Sanity Tests & Lift-Obstruction Diagnosis

### 2.1 Control-System Sanity Tests (`100% PASS`, ZERO Floats)
Verified in [`verify_jc2_w16_p11.py`](./verify_jc2_w16_p11.py):
1. **Control 1 ($m = 1, L \in \{3, 5, 7, 11\}, N = 2L + 1$):** $C_h(W) = W^2 - 1$ yields globally $L$-integral char-0 Shabat polynomials with $v_L(v) = 0$ and $v \equiv -2 \pmod L$, matching the exact Cartier formula $A_1 \equiv -2 \pmod L$.
2. **Control 2 ($m = 2, L = 5, N = 21$):** $C_h(W) = (W^2 - 1)(W^2 - a)$ has 10 genuine char-0 Shabat polynomials; **all 10** are globally $5$-integral, have $v_5(v) = 0$, and reduce to square-free Regime-A solutions over $\mathbb{F}_{5^3}, \mathbb{F}_{5^4}$.
3. **Control 3 ($m = 3, L = 3, N = 19 = 2 \cdot 3^2 + 1$, exact $m = L$ analogue of $m = 11, L = 11$):**
   - **Regime A ($v_3(v) = 0$):** Exact $\mathbb{F}_3$-Gröbner basis of $Q(W)^3 + W \overline{C}_-(W)^3 \equiv 0 \pmod{\overline{C}_+(W)}$ yields **7 exact square-free solutions** over $\mathbb{F}_{3^7}$ (minimal polynomial $a_2^7 - a_2^5 + a_2^4 + a_2^3 + a_2^2 + a_2 + 1 = 0$), **all 7** of which automatically satisfy the exact multinomial $A_1, A_5$ identities AND the $B = 3^2 = 9$ obstruction $v_3([W^8] C_h^3) \ge 2$ (`gb_base == gb_full`).
   - **Regime B ($v_3(v) > 0$):** Exact $\mathbb{F}_3$-Gröbner basis yields 2 surviving families: $\overline{C}_+(W) = W^2(W + 1)$ ($a_3 = 1, E \not\equiv 0$) and $\overline{C}_+(W) = (W - 1)^2(W + 1)$ ($a_3 = 0, E \equiv 0, \overline{G}_h = W(W^2 - 1)^9$).
4. **Direct Target Witness (`m = 11, L = 11, N = 243`):** $\overline{C}_+(W) = (W - 1)^6(W + 1)^5$, $\overline{C}_-(W) = (W + 1)^6(W - 1)^5$, $\overline{C}_h(W) = (W^2 - 1)^{11}$, $E(W) \equiv 0$, $\overline{G}_h(W) = W(W^2 - 1)^{121} \in \mathbb{F}_{11}[W]$ satisfies $\overline{G}_h' = \overline{C}_h^{11}$, $\overline{C}_+^{12} \mid \overline{G}_h$ ($72 \le 121, 60 \le 121$), $\overline{C}_-^{12} \mid \overline{G}_h$, $v_{11}([W^{120}] C_h^{11}) \ge 2$, AND the char-11 flex equations $\overline{C}_h''(\pm 1) = 0, \overline{C}_h'(1) = \overline{C}_h'(-1) = 0$.

### 2.2 Sharp Lift-Obstruction Diagnosis (What Blocks Global Closure & What Is Needed Next)
1. **Why Char-11 Shabat–Frobenius + 34 Upper-Interval Prime Powers Cannot Close `(p=3, 2m=22, L=11)` Alone:**
   - In Regime A ($v_{11}(v) = 0$), the char-11 Bezout–Frobenius congruence $Q(W)^{11} + W \overline{C}_-(W)^{11} \equiv 0 \pmod{\overline{C}_+(W)}$ is a 0-dimensional system (11 equations in 11 unknowns) that is non-empty over $\overline{\mathbb{F}}_L$ even for $m = L$ (Control 3A) and automatically absorbs the $B = 11^2 = 121$ constraint (Theorem W16-1).
   - In Regime B ($v_{11}(v) > 0$), $\overline{G}_h = W(W^2 - 1)^{121}$ survives all char-11 Shabat, §17, and flex equations simultaneously.
   - The 31 upper-interval primes $\wp \in (81, 243]$ are tame ($\wp > 11$) and each imposes only one codimension-1 equation $[W^{\wp-1}] \overline{C}_h^{11} = 0$ on a 10-dimensional parameter space over $\overline{\mathbb{F}}_\wp$, which cannot couple across distinct primes without a global Archimedean/height bound.
   - Similarly, cross-prime valuation data ($v_3(\rho - 1) \ge \frac{1}{6}$ vs $v_{11}(\rho - 1) = 0$ in Regime A) cannot contradict the product formula $\prod_v |\rho - 1|_v = 1$ without bounding $|\rho - 1|_\infty$ and $v_\wp(\rho - 1)$ at intermediate primes $\wp \in \{5, 7, 13, \dots, 79\}$.
2. **Concrete Next Wall-Breaking Moves to Close `(p=3, 2m=22, L=11)`:**
   - **Move A (Global $N = 243$ Belyi / Dessin d'Enfant Combinatorics):** Classify odd planar bicolored trees of degree $243$ with $11$ black and $11$ white vertices of degree $12$ (and $111$ leaves of each color), and rule out the existence of two flex vertices $a, b$ ($C_h''(a) = C_h''(b) = 0, C_h'(a) = C_h'(b)$) or bound their algebraic heights.
   - **Move B (Multi-Shell $\wp = 3$ Global Coupling at $\delta_{\min} \le \frac{1}{4}$):** Couple W15-08's inner $k(\eta) = 3$ disk with the outer $r \ge 4$ shell ($k(t_{\text{prev}}) \ge 7$) at $t_{\text{prev}}$, imposing the global critical-value equations $G_h(\alpha_j) = \pm v$ on the outer-shell roots (which W15-08's local witness $\tilde{B}_w = 1 - \frac{33}{4} W^4 + \frac{27}{4} W^5$ does not satisfy globally).

---

## 3. Reproducibility

```bash
python3 research/JACOBIAN-C2/wave16-closedag-p11/verify_jc2_w16_p11.py
```
