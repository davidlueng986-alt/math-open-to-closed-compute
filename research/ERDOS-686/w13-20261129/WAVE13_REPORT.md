# ERDOS-686 — Wave 13 Wall-Breaking Attack Report (2026-11-29)

**Problem (`ERDOS-686`, Erdős 1979):** Can every integer $N \ge 2$ be written as
$$N = \frac{\prod_{i=1}^{k}(m+i)}{\prod_{i=1}^{k}(n+i)} = \frac{P_k(m)}{P_k(n)}$$
for some integers $k \ge 2$, $n \ge 0$, and $m \ge n + k$?

**Status as of 2026-11-29:** `OPEN` (verified on [erdosproblemaday.com/problem/686](https://erdosproblemaday.com/problem/686), [FormalConjectures/ErdosProblems/686.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean), and [conjectures.io](https://conjectures.io/problems/erdos686-erdos-686-variants-twenty-five)). Non-squares $N \ge 2$ are solved at $k = 2$ via Pell's equation (`PROVED`), reducing `ERDOS-686` to squares $N = q^2$ ($q \ge 2$).

---

## 1. Core Bottleneck & Prior Dead-End Audit

### Core Bottleneck
Because $P_k(m) = q^2 P_k(n)$ has no local $p$-adic obstructions and carries universal positive-rank rational points ($\operatorname{rk} E_q(\mathbb{Q}) \ge 1$ at $k = 3$, $\operatorname{rk} J(H_q)(\mathbb{Q}) \ge 5$ at $k = 5$), proving even a single square $q^2$ (or a positive-density set of squares) unrepresentable requires controlling **both** unbounded heights $H = \infty$ at odd $k \ge 3$ (bridging Baker's $\exp(q^{O(1)})$ to determinant heights $\exp(Q^{\gamma_k})$) and unbounded block lengths $k \to \infty$ simultaneously. Even on the even-$k$ front alone, Wave 8's unconditional $H = \infty$ density-zero theorem stalls at stretched-exponential $k \le \exp(c_2 (\log Q)^{1/(\kappa+1)})$ solely because its degree floor on non-overlapping rational sections of $S_k$ loses a $(\log k)^\kappa$ factor, while the External Closure Attempt's three proposed bridges (Theorem A, Proposition B, Proposition C) remained unaudited.

### Prior Dead-End & External-Attempt Audit
| Claim / Route | Source | Audit Finding | Epistemic Tag |
| :--- | :--- | :--- | :--- |
| Universal local solvability (no mod-$p$ obstruction for any $(N,k)$) | Wave 1 | Checked subtle $p \le k - 1$ case where $p \mid (k-1)!$: setting $m = n = -1 + p^r t$ with $r = v_p((k-1)!) + 1$ gives $F(m,n) = p^r (t_m - N t_n)(k-1)! + O(p^{2r})$, so higher-order Hensel lifting succeeds for every prime $p$. | `PROVED` (`CLOSED_DEAD_END`) |
| Permanent high-rank Chabauty obstruction on $k=5$ quotient $H_q$ | Wave 8 | Independently verified via exact symbolic arithmetic (`verify_w13.py`) that all 10 finite $t$-values (22 projective $\mathbb{Q}(q)$-points including $\infty$) make $f_q(t)$ an exact square in $\mathbb{Q}(q)$. | `PROVED` (`CLOSED_DEAD_END`) |
| Prime-power closures at $k = 28, 32$ | Wave 8 | Wave 8 report cites Explorer #5 C runs with no committed source code in `research/ERDOS-686/`. Retained as un-replayed locally rather than silently rubber-stamped. | `UNVERIFIED_REJECTION` (for $k=28,32$ C code; $k \le 12$ verified in `verify_erdos_686.py`) |
| External Attempt Theorem A (degree-$\le 2$ & affine-line sections for all $k \ge 4$) | External Attempt (2026-11-23) | **Completely resolved algebraically** across all 3 flagged checkpoints (double pole, no-real-pole compact conic, affine-line cancellations) for **all $k \ge 4$ (even AND odd)** over $\mathbb{R}(q)$, eliminating the unverified real-analytic continuation. | `PROVED` |
| External Attempt Proposition B ($D(k-D) \le p+3$) | External Attempt (2026-11-23) | Singular-point bound via non-unibranch $\delta$-invariant is airtight and upgraded to $D(k-D+1) \le p+2$, but **Lift-Obstruction diagnosed** below (generic height gives only $p \ll D^5 \log k$; wrap-around lines appear at $p = k + 1$). | `CONDITIONAL` (bound `PROVED`, small good prime `OPEN`) |
| External Attempt Proposition C ($\sum \log h(q) \le C Q \log Q \Rightarrow$ disproof) | External Attempt (2026-11-23) | Implication is valid, but no arithmetic mechanism exists to bound $\min_k h(q)$ on average without solving $k = 3$ generic-$q$ effective heights. | `CONDITIONAL` (implication `PROVED`, hypothesis `OPEN`) |

---

## 2. Main Theorems, Constructions & Lift-Obstruction Diagnosis

### Theorem W13-A — Complete Algebraic Classification of Degree-$\le 2$ and Affine-Line Sections (`PROVED`, ALL $k \ge 4$, even & odd)
For every integer $k \ge 4$ (both even and odd):
1. **No-Admissible Degree-$\le 2$ $\mathbb{R}(q)$-Sections (`PROVED`):** Every non-constant degree-$\le 2$ rational section $(n(q), m(q)) \in \mathbb{R}(q)^2$ of $S_k: P_k(m) = q^2 P_k(n)$ takes the normal form $m(q) = a + c q^2 / W(q)$, $n(q) = b + d / W(q)$ with $a, b \in \{-1, \dots, -k\}$ and monic quadratic $W(q)$ ($W(0) \ne 0$).
   - **Checkpoint 1 (Double pole $W(q) = (q-t)^2$, $t \ne 0$):** Matching $u^{-2k+1}$ in the Laurent expansion at $u = q - t$ forces $2k/t = 2/t \implies k = 1$, impossible for all $k \ge 2$ (`Erdos686W13.double_pole_obstruction`).
   - **Checkpoint 2 (Complex-conjugate poles $W(q) = q^2 - 2R\cos\theta\cdot q + R^2$, $\sin\theta \ne 0, \cos\theta \ne 0$):** Setting $A = a + \frac{k+1}{2}, B = b + \frac{k+1}{2}$, equating the imaginary and real parts of the $u^{-k+1}$ Laurent coefficient at $q = R e^{i\theta}$ forces
     $$\frac{B R^2}{d} = \frac{A}{c} = -\lambda, \qquad \lambda = \frac{k-1}{2k \sin^2\theta},$$
     so $M(q) = m(q) + \frac{k+1}{2} = A\bigl(1 - \frac{q^2}{\lambda W(q)}\bigr)$ and $N(q) = n(q) + \frac{k+1}{2} = B\bigl(1 - \frac{R^2}{\lambda W(q)}\bigr)$. From the exact algebraic identity $W(q) = (q\cos\theta - R)^2 + (\sin^2\theta) q^2 \ge (\sin^2\theta) q^2 > 0$, we obtain $0 \le \frac{q^2}{\lambda W(q)} \le \frac{2k}{k-1}$, hence $|M(q)| \le \frac{k+1}{k-1}|A| \le \frac{k+1}{2}$ and
     $$-k - 1 \le m(q) \le 0 \quad\text{and}\quad -k - 1 \le n(q) \le 0 \qquad \forall q \in \mathbb{R}$$
     (`Erdos686W13.no_real_pole_admissibility_bound`). No real specialization is ever admissible ($m \ge n + k > 0$).
   - **Real distinct poles or purely imaginary poles:** Force $W(q) = q^2 \pm R^2$, reducing immediately to an affine line $m = rn + s$.
2. **Complete Affine-Line Classification (`PROVED`):** Any non-constant $\mathbb{C}(q)$-section on $m = rn + s$ must have genus $0$, forcing $c = k - 1$ common roots between $P_k(rn+s)$ and $P_k(n)$. For $k \ge 4$, deleting 1 element from $\{-k, \dots, -1\}$ leaves two consecutive integers (`Erdos686W13.pigeonhole_consecutive_after_delete`), forcing $r \in \mathbb{Z} \setminus \{0\}$, and for $|r| = p \ge 2$ at most $\lfloor(k-1)/p\rfloor + 1 < k - 1$ integers can be hit (`Erdos686W13.affine_line_root_cancellation_bound`). Thus $r = \pm 1$, leaving only overlapping/reflected shifts $m = n \pm 1$ and $m = -n - k, -n - k - 2$, none admissible.
3. **Control-System Sanity Test (`PROVED`):** At $k = 3$, $\lfloor(3-1)/2\rfloor + 1 = 2 = 3 - 1$, allowing the exact degree-2 affine-line sections $n(q) = \frac{12}{q^2 - 8} - 1, m(q) = 2n(q) + 3$ (admissible at $q = 3$: $n = 11, m = 25$) and $n(q) = \frac{12}{8 - q^2} - 3, m(q) = 2n(q) + 1$ (`Erdos686W13.k3_affine_section_upper`, `k3_affine_section_lower`).

### Theorem W13-B — Sharpened Grid Bound, Bézout-Hadamard Height, & Lift-Obstruction Diagnosis for Proposition B (`PROVED` / `OPEN`)
1. **Sharpened Grid Bound (`PROVED`):** For any non-overlapping $\mathbb{Q}(q)$-section with degree-$D$ plane image $\Gamma \subset \mathbb{P}^2$, excluding only the single point $q = \infty$ in Riemann–Hurwitz yields
   $$M := \#\bigl(\Gamma(\mathbb{Z}) \cap \{-1, \dots, -k\}^2\bigr) \ge (k - 2) D + 1 - \frac{(D-1)(D-2)}{2},$$
   upgrading External Attempt Proposition B from $D(k-D) \le p+3$ to **$D(k - D + 1) \le p + 2$** (`Erdos686W13.proposition_B_sharpened_grid_inequality`).
2. **Bézout-Hadamard Uniqueness & Height Bound (`PROVED`):** Whenever $3D + 1 < 2k$, we have $M > D^2$ (`Erdos686W13.bezout_uniqueness_threshold`). By Bézout's theorem, the degree-$\le D$ evaluation matrix on the $M$ grid points has a **1-dimensional kernel** spanned by the primitive integral defining polynomial $F(n, m) \in \mathbb{Z}[n, m]$ of $\Gamma$, giving the Hadamard height bound $\|F\|_\infty \le \exp(O(D^3 \log k))$.
3. **Explicit Lift-Obstruction Diagnosis (Why Removing $(\log k)^\kappa$ Remains `OPEN`):**
   - *Height-driven prime avoidance fails:* Noether forms for absolute irreducibility of $F$ have degree $O(D^2)$ in the coefficients of $F$, yielding bad-reduction integers of bit-length $O(D^5 \log k)$. Avoiding all bad primes guarantees only $p \ll D^5 \log k$, which plugged into $D(k - D + 1) \le p + 2$ gives $D \gg (k/\log k)^{1/4}$ — strictly weaker than Wave 8's $D \gg k / (\log k)^\kappa$ from BCN/BCK.
   - *Finite-field wrap-around obstruction at $p = k + 1$ (`PROVED` & verified):* At any prime $p = k + 1$, $P_k(\alpha n) \equiv \alpha^k P_k(n) \pmod p$ identically for every $\alpha \in \mathbb{F}_p^\times$ (by Fermat/Wilson, $P_{p-1}(x) \equiv x^{p-1} - 1 \pmod p$), spawning $(p-1)/2$ spurious wrap-around linear components $m = \alpha n$ on $S_k \bmod p$ that do not exist in characteristic $0$. Any mod-$p$ Frobenius/splitting route to a pure linear degree floor $D \ge c_1 k$ must work at primes $p > 2k$ (or control wrap-around slopes explicitly) and prove $\Gamma \bmod p$ cannot shatter into $\ge \frac{k}{p} D$ components.

---

## 3. Exact-Arithmetic Boundary Probe (`PROVED` / `CHECKED`, Zero Floats)

Using a linear smallest-prime-factor sieve and 128-bit prefix-XOR hashing of squarefree kernels (`sqfree_probe.cpp`, compiled with `g++ -O3 -std=c++20`, followed by 100% exact arbitrary-precision `Fraction`/`math.isqrt` post-verification in `verify_w13.py`), we exhaustively scanned **all $k \in \{3, 4, 5, 6, 7, 8, 9, 10, 11, 12\}$** and **all $0 \le n < m \le 2{,}000{,}000$ ($m \ge n + k$)** simultaneously over **all $q \in \mathbb{Q}_{>0}$** (both integer squares and rational squares). Completion status: **EXHAUSTIVE, ZERO HASH COLLISIONS, ZERO FLOATS**.

- **$k \in \{5, 6, 7, 8, 9, 10, 11, 12\}$:** **0** integer-square solutions and **0** rational-square solutions for all $m \le 2{,}000{,}000$.
- **$k = 4$:** **1** unique solution: $(n, m) = (32, 1679)$, $q = 2378$, $N = 5{,}654{,}884$.
- **$k = 3$:** **9** integer-square solutions and **16** non-integer rational-square solutions:
  - Integer-square hits $(n, m, q)$: $(0, 47, 140)$, $(1, 47, 70)$, $(4, 13, 4)$, $(4, 1679, 4756)$, $(11, 25, 3)$, $(13, 1679, 1189)$, $(89, 13453, 1798)$, $(167, 57119, 6214)$, $(336, 114241, 6214)$ (all 10 integer witnesses formalized in `Erdos686W13.verified_k3_k4_exact_witnesses`).
  - Notably, 7 of the $k = 3$ rational/integer hits — $(11, 25, 3/1)$, $(431, 865, 17/6)$, $(14699, 29401, 99/35)$, $(499391, 998785, 577/204)$ on $m = 2n + 3$, and $(72, 145, 14/5)$, $(2520, 5041, 82/29)$, $(85680, 171361, 478/169)$ on $m = 2n + 1$ — are **exact Pell-convergent specializations to $\sqrt{8}$** of the two $k = 3$ affine-line sections, empirically confirming why $k = 3$ is the exact sharp boundary of Theorem W13-A.

---

## 4. Files & Reproducibility

- `research/ERDOS-686/w13-20261129/Erdos686W13.lean`: Lean 4.36.0 formalization (zero `sorry`, zero `native_decide`, `#print axioms`, clean for `-DwarningAsError=true`).
- `research/ERDOS-686/w13-20261129/verify_w13.py`: Exact-arithmetic Python verifier (`python3 verify_w13.py`).
- `research/ERDOS-686/w13-20261129/sqfree_probe.cpp`: Exact-integer C++20 squarefree-kernel sieve (`g++ -O3 -std=c++20 sqfree_probe.cpp -o sqfree_probe && ./sqfree_probe`).
- `research/ERDOS-686/w13-20261129/WAVE13_REPORT.md`: This report.
