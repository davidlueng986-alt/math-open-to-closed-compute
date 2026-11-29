# JACOBIAN-C2 — Wave 15 (Close-DAG Mission): `LAST-EDGE-RESIDUES` Bin-2 (`1 ≤ R(η) < 2`)

- **Date:** November 29, 2026
- **Target Classical DAG Leaf:** `LAST-EDGE-RESIDUES` ($N = p^5, j_T = 4$, general unmarked residues) at the sole remaining prime-fifth-power triple **`(p=3, 2m=22, L=11, u=1)`** ($N = 3^5 = 243, A = mL = 121$), residual **bin-2 window $1 \le R(\eta) < 2$**.
- **Baselines Built Upon (NOT Re-Proved):**
  - Wave 10 Agent 2 ([`192468ef`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/192468ef09cb4b268d4f830ed8d96580d763b238)): 100% all-prime $p \ge 7$ closure of `LAST-EDGE-RESIDUES` $N = p^5, j_T = 4$, plus $p = 3$ sharpness witness $(19, -39, 15, -1, 6)$ attaining $v_3(\rho - 1) = 1/6$.
  - Wave 11 Agent 6 ([`b8119619`](https://github.com/davidlueng986-alt/math-open-to-closed/commit/b81196199dab9d137801d14976934500d139ccff)): $\mathbb{F}_3$ flex exclusion of $k(\eta) \in \{4, 5\}$, uniqueness $\overline{H}_\eta(W) = W^3 - W$ at $k(\eta) = 3$, 100% closure of $R(\eta) \ge 2$ ($\eta \le \frac{383}{2420} < \frac{1}{6}$), and all 34 upper-interval prime-power obstructions in $(81, 243)$.
- **Verdict on Bin-2 ($1 \le R(\eta) < 2$):** **`OPEN` (SHARPLY NARROWED WITH EXACT LOCAL THRESHOLD $\delta_{\min} \le \frac{1}{4}$, EXACT RATIONAL LOCAL WITNESSES, AND LIFT-OBSTRUCTION DIAGNOSIS)**.
- **Artifacts:**
  - Pure Lean 4.36.0 core formalization: [`JC2LastEdgeBin2W15.lean`](./JC2LastEdgeBin2W15.lean) (9 axiom-audited theorems, zero external imports, zero `sorry`, clean for `-DwarningAsError=true`; ready for coordinator batch Lean CI).
  - Exact Python/SymPy verification suite (ZERO floats): [`verify_jc2_w15_lasteres.py`](./verify_jc2_w15_lasteres.py) — **100% PASS** (see [`verification_log.txt`](./verification_log.txt)).

---

## 1. Epistemic Status Ledger

| Result | Epistemic Tag | Exact Scope & Mechanism |
| :--- | :---: | :--- |
| **Theorem W15-1:** Exact All-Degree Flex Parameterization & Shell-Multiplicity Floor at $k(\eta) = 3$ | `PROVED` | Solving $(H\tilde{B})''(0) = 0$, $(H\tilde{B})'(1) = (H\tilde{B})'(0)$, $(H\tilde{B})''(1) = 0$ for $H(W) = W(W-1)(W+1+d)$ and $\tilde{B}(W) = 1 + \sum_{r=1}^{19} s_r W^r$ yields the exact all-degree rational solution $d = \frac{s_1}{1 - s_1}$, $u := \tilde{B}(1) - 1 = \frac{3 - s_1}{s_1 - 2}$, $v := \tilde{B}'(1) = \frac{3 - 2s_1}{(s_1 - 2)^2}$. Unconditionally forces $v_3(s_1) > \delta_{\min} := \eta - t_{\text{prev}}$ (killing $r = 1$, hence **$k(t_{\text{prev}}) = 4$ and Wave 11's worst bin-3 state `(54, 4, loss=9)` are unconditionally impossible**), $r \ge 3$ ($k(t_{\text{prev}}) \ge 6$) whenever $\delta_{\min} < \frac{1}{2}$, and $r \ge 2$ ($k(t_{\text{prev}}) \ge 5 \implies n \ge 81$ in bin 3) at $\delta_{\min} = \frac{1}{2}$. Thus bins 5–4–3 satisfy $t_2 \le \frac{383}{2420} < \frac{1}{6}$ universally across all $k(\eta) \in \{3, 6 \dots 11\}$. |
| **Theorem W15-2:** Exact $\mathbb{Z}_3$ Flex–Integral Obstruction at $j = 27$ — Complete Elimination of $\delta_{\min} > \frac{1}{4}$ for $(k(\eta)=3, n(\eta)=36, R(\eta)=1)$ | `PROVED` | For any $\delta_{\min} > \frac{1}{4}$, $v_3(s_r) \ge 4\delta_{\min} > 1$ ($r \ge 4$) and $2(u - s_1) - (v - s_1) = -s_3 + O(3^{1+\varepsilon})$ force $v_3(s_1) > \frac{3}{4}$, $s_2 \equiv -3 \pmod{3^{1+\varepsilon}}$, and $s_3 \equiv s_1 - 3 \pmod{3^{1+\varepsilon}}$. Substituting into $[W^{26}](H^{11}\tilde{B}^{11})$ gives $2310 s_1 - 5082 s_3 + O(3^{2+\varepsilon}) = -2772 s_1 + 15246 + O(3^{2+\varepsilon})$. Since $9 \mid (-2772)$ ($v_3(-2772 s_1) > \frac{11}{4} > 2$) and $15246 = 9 \cdot 1694$ ($1694 \equiv 2 \pmod 3$), we get $v_3([W^{26}]) = 2 \implies v_3(\tilde{f}_{27}) = 0 \implies \overline{f}_{27} \neq 0$, contradicting $\overline{F}_\eta(W) = c_0(W^3 - W)^{12} = c_0(W^{36} - W^{30} - W^{18} + W^{12})$. Cuts the global bin-2 ceiling from $\frac{5266}{7623} \approx 0.690804$ down to **$<\frac{123}{242} \approx 0.508264$** ($\le \frac{4557}{9680} \approx 0.470764$ at $\delta_{\min} = \frac{1}{4}$ where $r \ge 4 \implies k(t_{\text{prev}}) \ge 7$); all strictly open bin-2 ($1 < R(\eta) < 2$, where $\overline{F}_\eta = Q^9$ forces $n(\eta) \ge 54$ at $k(\eta) = 3$) and all $k(\eta) \ge 6$ satisfy $\eta \le \frac{867}{2420} \approx 0.358264$. |
| **Theorem W15-3:** Global $\wp = 11$ Integrality of $G_h(W)$ | `PROVED` | At $\wp = 11 = L$, $C_h(W)^{11} \equiv \sum_{j=0}^{11} \overline{c}_{2j}^{11} W^{22j} \pmod{\mathfrak{m}_{11}}$ forces $11 \mid [W^{d-1}] C_h^{11}$ for all 11 odd multiples $d \in \{11, 33, \dots, 231\}$ ($d - 1 \equiv 10 \pmod{11}$). Only $d = 121 = 11^2$ has $v_{11}(d) = 2$, and §17 ($121 < 133 = m(L+1)+1$) forces $v_{11}([W^{120}] C_h^{11}) \ge 2$. Since $243 \equiv 1 \pmod{11}$, **$G_h(W)$ is globally $11$-integral** in max-root normalization. |
| **Purely Local $\eta$-Disk Mod-$3$ / Mod-$9$ Flex Closure of Bin-2** | `REFUTED` | Refuted by explicit exact rational local witnesses at $(k=3, n=36, R=1, \delta_{\min}=1/4)$ and $(k=6, n=72, \overline{H}=W^3(W-1)^3)$. |
| **Full Closure of `LAST-EDGE-RESIDUES` `(p=3, 2m=22, L=11, u=1)` Bin-2 ($\eta \in [\frac{1}{6}, \frac{123}{242})$)** | `OPEN` | Remains open; sharp Lift-Obstruction Diagnosis in §2. |

---

## 2. Sharp Lift-Obstruction Diagnosis & Exact Local Witnesses

1. **Exact Sharpness Witness at $\delta_{\min} = \frac{1}{4}$ (WITH All 3 Physical Flex Equations):**
   $$H(W) = W^3 - W \quad (d = 0, s_1 = 0), \qquad \tilde{B}_w(W) = 1 - \frac{33}{4} W^4 + \frac{27}{4} W^5.$$
   Verified in [`verify_jc2_w15_lasteres.py`](./verify_jc2_w15_lasteres.py) (zero floats):
   - Satisfies all three exact physical flex equations: $(H\tilde{B}_w)''(0) = 0$, $(H\tilde{B}_w)''(1) = 0$, $(H\tilde{B}_w)'(1) = (H\tilde{B}_w)'(0)$.
   - $3 \int_0^W H(t)^{11} \tilde{B}_w(t)^{11}\, dt$ is globally $3$-integral with exact mod-$3$ reduction $2(W^3 - W)^{12} = 2W^{36} + W^{30} + W^{18} + 2W^{12}$ ($\overline{f}_{27} = 0$, $n(\eta) = 36, R(\eta) = 1$).
   - Vanishes mod $3$ at both $W = 1$ and $W = -1$ ($v_3(\tilde{F}_w(\pm 1)) = 1$).
   - Has $v_3(-33/4) = 1$ and $v_3(27/4) = 3$, placing $r = 4$ outer roots at exact valuation $\delta_{\min} = \frac{1}{4}$.
   Thus **$\delta_{\min} \le \frac{1}{4}$ is the exact sharp limit** of local $\eta$-disk flex–integral obstructions for $(k=3, n=36, R=1)$.

2. **Exact $k(\eta) = 6$ Local Witness:**
   At $k(\eta) = 6, n(\eta) = 72$, $\overline{H}_6(W) = W^3(W - 1)^3$ has $\overline{H}_6(W)^{11} = W^{33}(W^3 - 1)^{11} \pmod 3$, so $[W^{j-1}](\overline{H}_6^{11}) \equiv 0 \pmod 3$ for every $3 \mid j \le 72$, passing all local mod-$3$ derivative-degree checks for $1 \le R(\eta) < 2$.

3. **Exact Lift-Obstruction Diagnosis (What Is Needed to Close Bin-2):**
   - Purely local $\eta$-disk $3$-adic flex/derivative-degree constraints cannot eliminate $\delta_{\min} \le \frac{1}{4}$ at $(k=3, n=36, R=1)$ or $\overline{H}_6 = W^3(W-1)^3$ at $(k=6, n=72)$, and Wave 10 Agent 2's $p = 3$ residue-moment witness $\mu = (2, 79, 25, 41, 34), \gamma = 1/40$ realizes $v_3(\rho - 1) = \frac{1}{6} < \frac{867}{2420} < \frac{123}{242}$.
   - Closing the residual bin-2 window requires a **global degree-$243$ Shabat/Belyi obstruction** coupling the $11$-root critical-value system across multiple shells or primes — specifically, pairing the $3$-adic nested-disk tree with the globally $11$-integral reduction $\overline{G}_h(W) \in \overline{\mathbb{F}}_{11}[W]$ (Theorem W15-3) and the 34 upper-interval prime-power constraints of Wave 11 Agent 6 Theorem 1B.

---

## 3. Mandatory Control-System Sanity Test (`100% PASS`)

- **Non-Flex Local Control at $\delta_{\min} = \frac{1}{2}$:** $H(W) = W^3 - W$, $\tilde{B}_{\text{ctrl}}(W) = 1 + 3 W^2$ (violating $(H\tilde{B})'(1) = (H\tilde{B})'(0)$) passes **every** local $3$-adic integrality check, reduces to $2(W^3 - W)^{12} \pmod 3$ with $\overline{f}_{27} = 0$, and vanishes mod $3$ at $W = \pm 1$. This confirms **zero false-positive eliminations**: Theorem W15-2's elimination of $\delta_{\min} \in (\frac{1}{4}, \frac{1}{2}]$ genuinely depends on the physical flex equations of `LAST-EDGE-RESIDUES.md` §10.

---

## 4. Reproducibility

```bash
python3 research/JACOBIAN-C2/wave15-closedag-lasteres/verify_jc2_w15_lasteres.py
```
