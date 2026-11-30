# JACOBIAN-C2 — Wave 19 Free-Claim Agent #2 (`W19-FC2`): Noncommutative $(1,-1)$-Grading & Difference-Operator Attack on Dixmier Conjecture $D_1$ (`A1-S`)

- **Date:** 2026-11-30
- **Claimed Unclaimed Small Problem:** **Dixmier Conjecture $D_1$ on the First Weyl Algebra $A_1(\mathbb{C}) = \mathbb{C}\langle p, q \mid [p, q] = 1\rangle$** — specifically the **unclaimed `A1-S` Noncommutative $(1,-1)$-Grading / Generalized Weyl Algebra Strip** (`EQUIVALENT_SMALL_PROBLEMS_DAG.md` active frontier: *"Global multi-prime / char-0 lift beyond $S=0$ weight $w=(-1,1)$"*).
- **Implication to `JC_2`:** `PROVED` ($D_1 \implies \mathrm{JC}_2$ via Tsuchimoto 2005 and Belov-Kanel–Kontsevich 2007). Completely orthogonal to all five Wave 19 active tracks (`W19-01` `Q*`, `W19-02` `A*`, `W19-03` `C*`, `W19-04` `P*`, `W19-05` `D*`).
- **Target Directory (`main` mirror):** `research/JACOBIAN-C2/wave19-fc2/`
- **Exact SymPy Verification:** [`verify_jc2_w19_fc2.py`](./verify_jc2_w19_fc2.py) (`verification_log.txt`) — **100% PASS** (exact symbolic/rational arithmetic, zero floats).
- **Lean 4.36.0 Core Formalization:** [`JC2FreeClaim2W19.lean`](./JC2FreeClaim2W19.lean) — 11 pure Lean 4.36.0 core theorems (zero imports, zero `sorry`, zero custom axioms, `#print axioms` audited, `-DwarningAsError=true` clean).

---

## 1. Problem Selection & Wall-Reduction Audit

Why claim **Dixmier Conjecture $D_1$ (`A1-S`) via the noncommutative $(1,-1)$-grading**?
1. **Zero Duplication:** On the 7-Domain OR-Gate (`EQUIVALENT_SMALL_PROBLEMS_DAG.md`), `Q*`, `A*`, `C*`, `P*`, and `D*` are all actively claimed in Wave 19 (`W19-01`–`W19-05`), while `A1-S` is completely unclaimed and its prior Wave 15–18 work only used commutative Poisson / char-$p$ Cartier shadows.
2. **Wall-Reduction Test (PASS):** For every weight $w = (\rho, \sigma)$ with $\rho + \sigma > 0$, $\operatorname{gr}_w(A_1) \cong \mathbb{C}[p, q]$ is commutative (Poisson). At the **unique** zero-sum weight $w = (1, -1)$, $A_1(\mathbb{C}) = \bigoplus_{k \in \mathbb{Z}} \mathbb{C}[h] e_k$ ($h = pq$, $e_k = p^k$ for $k \ge 0$, $e_{-k} = q^k$ for $k > 0$) is **genuinely noncommutative**:
   $$p^k f(h) = f(h + k) p^k, \qquad q^k f(h) = f(h - k) q^k, \qquad p^k q^k = (h)^{(k)}, \qquad q^k p^k = (h - 1)_k.$$
   This converts commutative Poisson equations (where arbitrary pure powers $(h - \alpha)^m$ and Laurent shadows survive) into **exact finite-difference equations over $\mathbb{C}[h]$**.

---

## 2. Executive Verdict & Epistemic Ledger

- **Overall Verdict on Full $D_1$ (`A1-S`) $\implies \mathrm{JC}_2$:** **`OPEN`** — Wave 19 Free-Claim #2 achieves **four all-degree unconditional wall-breaking closures** (`FC2-A` through `FC2-D`, closing 100% of one-sided $(1,-1)$-support, 100% of divisible / unit-width strips $\min(a,b,c,d) \le 1$, and 100% of pure-power $(1,-1)$-edges for all $b \neq d, k_+ \ge 1$) and isolates the **exact Lift-Obstruction Diagnosis** at the surviving minimal non-divisible two-sided stratum ($u, v \ge 2, \gcd(u, v) = 1$).

| ID | Result / Theorem | Epistemic Tag | Verification |
| :--- | :--- | :---: | :--- |
| **FC2-A** | **Universal Cross-Sign Commutator Non-Vanishing & Exact $h$-Degree:** For all nonzero $f, g \in \mathbb{C}[h]$ (degrees $m_f, m_g \ge 0$, leading coeffs $L_f, L_g$) and all $i, j \ge 1$: $\deg_h([f(h) p^i, g(h) q^j]) = m_f + m_g + \min(i, j) - 1$ with exact leading coefficient $L_f L_g (i j + i m_g + j m_f) > 0$. Pins $[f_c p^c, g_{-c} q^c] = 1 \implies c = 1, m_f = m_g = 0$. | **`PROVED`** | `verify_jc2_w19_fc2.py` §2 (256/256 grid + symbolic) + `JC2FreeClaim2W19.lean` |
| **FC2-B** | **All-Degree Unconditional One-Sided Closure & Two-Sided Divisible-Strip Tame Descent:** (1) If $\min(a, b, c, d) = 0$, then $(P, Q)$ is a tame automorphism of $A_1(\mathbb{C})$ (via rotated positive-sum weight Poisson obstruction $1 + v n + (u+v) m \ge 4 > 0$). (2) If $a, b, c, d \ge 1$, continuous positive-sum weight homothety on $\theta \in (-\frac{\pi}{4}, \frac{3\pi}{4})$ forces $a d = b c$ and $\frac{a}{c} = \frac{b}{d} = \frac{\deg(P)}{\deg(Q)} = \frac{u}{v}$ ($\gcd(u,v)=1$). Whenever $u = 1$ or $v = 1$ (in particular all $\min(a,b,c,d) = 1$), $b$-periodicity forces $g_d(h) = \lambda \prod_{s=0}^{v-1} f_b(h + s b)$ and tame descent $Q \mapsto Q - \lambda P^v$ drops degree strictly. Every minimal counterexample satisfies $u, v \ge 2, \gcd(u, v) = 1$ ($\min(a,b,c,d) \ge 2, \max(a,c), \max(b,d) \ge 3$). | **`PROVED`** | `verify_jc2_w19_fc2.py` §3 + `JC2FreeClaim2W19.lean` |
| **FC2-C** | **All-Degree Noncommutative Finite-Difference Factorization, Center-of-Mass Quantization Shift & Universal Pure-Power Impossibility:** On every $\alpha + r_+\mathbb{Z}$ orbit ($r_+ = \gcd(b, d), b = r_+ u, d = r_+ v$), the root-multiplicity Laurent polynomials satisfy $A_\alpha(z) = \Phi_u^{\mathrm{sum}}(z^{-1}) U_\alpha(z), B_\alpha(z) = \Phi_v^{\mathrm{sum}}(z^{-1}) U_\alpha(z)$ ($U_\alpha \in \mathbb{Z}[z, z^{-1}]$), forcing exact quantized center-of-mass shift $\frac{S_1(f_b)}{u} - \frac{S_1(g_d)}{v} = \frac{d - b}{2} k_+ \neq 0$ ($k_+ \ge 1, b \neq d$) and unconditionally eliminating 100% of pure-power $(1,-1)$-edges $f_b = c(h-\alpha)^m, g_d = c'(h-\beta)^n$ for all $b \neq d$. | **`PROVED`** | `verify_jc2_w19_fc2.py` §4 + `JC2FreeClaim2W19.lean` |
| **FC2-D** | **Exact $(1,-1)$-Degree-0 Telescoping & Fock Vacuum-Trace Identity:** $[f_k p^k, g_{-k} q^k] = \Phi_k^+(h) - \Phi_k^+(h - k)$ with $\Phi_k^+(h) = f_k(h) g_{-k}(h+k) (h)^{(k)}$ vanishing identically on $\{-k+1, \dots, 0\}$, giving $\sum_{k=1}^{\min(b,c)} \sum_{m=N-k+1}^N \Phi_k^+(m) - \sum_{k=1}^{\min(a,d)} \sum_{m=N-k+1}^N \Phi_k^-(m) = N$ ($\forall N \ge 1$) with zero lower boundary terms, and Fock vacuum trace $\sum k! (f_k(1) g_{-k}(1+k) - g_k(1) f_{-k}(1+k)) = 1$. Blocks any unique max-$h$-degree term $M_0 \ge 2$. | **`PROVED`** | `verify_jc2_w19_fc2.py` §5 + `JC2FreeClaim2W19.lean` |
| **D1-RES** | **Full Unrestricted $D_1$ (`A1-S`) at $u, v \ge 2, \gcd(u, v) = 1$:** Two-sided strips with $\min(a,b,c,d) \ge 2$ (Stratum I: constant top edge $k_+ = 0$; Stratum II: non-pure-power shift-product top edge $k_+ \ge 1$). | **`OPEN`** | Diagnosed in §5 below |

---

## 3. Proofs of Wave 19 Free-Claim #2 Theorems (`FC2-A`–`FC2-D`)

### 3.1 Theorem FC2-A: Universal Cross-Sign Commutator Non-Vanishing [`PROVED`]
For $i \ge j \ge 1$:
$$[f(h) p^i, g(h) q^j] = \Big( f(h) g(h + i) (h + i - j)^{(j)} - g(h) f(h - j) (h - 1)_j \Big) p^{i - j}.$$
For $j > i \ge 1$:
$$[f(h) p^i, g(h) q^j] = \Big( f(h) g(h + i) (h)^{(i)} - g(h) f(h - j) (h - 1 - (j - i))_i \Big) q^{j - i}.$$
In both regimes, the top $h^{m_f + m_g + \min(i,j)}$ term $L_f L_g$ cancels, and the coefficient of $h^{m_f + m_g + \min(i,j) - 1}$ is identically
$$L_f L_g \big(i m_g + j m_f + i j\big) > 0.$$
Hence $[f p^i, g q^j] \neq 0$ for all $i, j \ge 1$ in characteristic $0$. In particular, $[f_c p^c, g_{-c} q^c] = 1$ forces $m_f + m_g + c - 1 = 0$, pinning $c = 1, m_f = m_g = 0$. $\square$

### 3.2 Theorem FC2-B: One-Sided Closure & Two-Sided Divisible-Strip Tame Descent [`PROVED`]
1. **One-Sided ($a = 0$):** Since $[P, Q]_0 = 1$, $c \ge 1$. Lowest degree $-c$ gives $[f_0(h), g_{-c}(h) q^c] = 0 \implies f_0 \in \mathbb{C}$ (subtract WLOG). Lowest degree $i_0 - c$ and `FC2-A` force $i_0 = c = 1$ and $f_1 = \lambda_1 \in \mathbb{C}^*, g_{-1} = \lambda_1^{-1}$. If $M_P = \max_{i \ge 2} \deg_h(f_i) = 0$, then $P \in \mathbb{C}[p]$ of degree $b \ge 2$, forcing $-P'(p) r_1(p) = 1$, impossible. If $M_P \ge 1$, rotate the positive-sum weight $w_t = (-1, 1 + t)$ ($t > 0$, $w_t(p) + w_t(q) = t > 0$) to the first supporting edge $t = \min(t_P, t_Q) = u/v$ ($\gcd(u,v)=1, u,v \ge 1$). Since $w_t(P) + w_t(Q) - t = (-1) + (1+t) - t = 0$, $\{P_{w_t}, Q_{w_t}\} = 1$. Writing $Z = p^{u+v} q^v$, $P_{w_t} = p \alpha(Z), Q_{w_t} = q \beta(Z)$ with $\deg_Z \alpha = m, \deg_Z \beta = n$, we have
   $$\{p \alpha(Z), q \beta(Z)\} = \alpha \beta + v Z \alpha \beta' + (u + v) Z \alpha' \beta,$$
   whose leading $Z^{m+n}$-coefficient is $A B (1 + v n + (u + v) m) > 0$, contradicting $\{P_{w_t}, Q_{w_t}\} = 1$ whenever $m + n \ge 1$. Thus $b = 1$, $P = \lambda_1 p + \lambda_0$, $Q = \lambda_1^{-1} q + \phi(p)$.
2. **Two-Sided Homothety & Divisible Descent ($a, b, c, d \ge 1$):** For any nonlinear $[P, Q] = 1$ with $a, b, c, d \ge 1$, every weight $w_\theta = (\cos\theta, \sin\theta)$ on $\theta \in (-\frac{\pi}{4}, \frac{3\pi}{4})$ satisfies $w_\theta(P) + w_\theta(Q) > \cos\theta + \sin\theta$, so $\{P_{w_\theta}, Q_{w_\theta}\} = 0$ everywhere on $(-\frac{\pi}{4}, \frac{3\pi}{4})$, forcing $w_\theta(P)/w_\theta(Q) \equiv u/v$ ($\gcd(u,v)=1$). Taking $\theta \to -\frac{\pi}{4}^+$ and $\theta \to \frac{3\pi}{4}^-$ yields $\frac{b}{d} = \frac{a}{c} = \frac{u}{v}$ ($a d = b c$). When $u = 1$ ($d = v b, c = v a$), $f_b(h) g_d(h+b) = g_d(h) f_b(h+vb)$ implies $g_d(h) / \prod_{s=0}^{v-1} f_b(h+sb)$ is $b$-periodic over $\mathbb{C}(h)$, hence constant $\lambda \in \mathbb{C}^*$, and homothety locks the same $\lambda$ at the bottom edge, so $Q \mapsto Q - \lambda P^v$ strictly reduces $\deg(Q)$. $\square$

### 3.3 Theorem FC2-C: Shift-Product Factorization & Pure-Power Impossibility [`PROVED`]
Grouping roots of $f_b, g_d$ into cosets $\alpha + r_+ \mathbb{Z}$ ($r_+ = \gcd(b, d), b = r_+ u, d = r_+ v$), $f_b(h) g_d(h + b) = g_d(h) f_b(h + d)$ becomes $(1 - z^{-v}) A_\alpha(z) = (1 - z^{-u}) B_\alpha(z)$ in $\mathbb{Z}[z, z^{-1}]$. Dividing by $1 - z^{-1}$ and using $\gcd(\Phi_u^{\mathrm{sum}}, \Phi_v^{\mathrm{sum}}) = 1$ yields $A_\alpha(z) = \Phi_u^{\mathrm{sum}}(z^{-1}) U_\alpha(z)$, $B_\alpha(z) = \Phi_v^{\mathrm{sum}}(z^{-1}) U_\alpha(z)$. Differentiating at $z = 1$ gives $\frac{S_1(f_b)}{u} - \frac{S_1(g_d)}{v} = \frac{d - b}{2} k_+ \neq 0$. For pure powers $f_b = (h - \alpha)^m, g_d = (h - \beta)^n$ ($m, n \ge 1$), root-set matching $\{\alpha, \beta - b\} = \{\beta, \alpha - d\}$ with $b, d \ge 1$ forces $\alpha = \beta$ and $b = d$, impossible for $b \neq d$. $\square$

### 3.4 Theorem FC2-D: Telescoping & Fock Vacuum-Trace Identity [`PROVED`]
For every $k \ge 1$, $\Phi_k^+(h) = f_k(h) g_{-k}(h+k) (h)^{(k)}$ satisfies $\Phi_k^+(h - k) = f_k(h-k) g_{-k}(h) (h-1)_k$, so $[f_k p^k, g_{-k} q^k] = \Phi_k^+(h) - \Phi_k^+(h-k)$. Since $(h)^{(k)}$ vanishes on $\{-k+1, \dots, 0\}$, summing $[P, Q]_0(h) = 1$ over $h = 1, \dots, N$ cancels all lower boundary terms and yields the exact identity in §2, specializing at $N = 1$ to the Fock Vacuum-Trace Identity. $\square$

---

## 4. Mandatory 4-Control-System Sanity Audit (`100% PASS`, Zero Floats)

| Control System | Exact Symbolic Verification (`verify_jc2_w19_fc2.py` §6) | Outcome Against `FC2-A`–`FC2-D` |
| :--- | :--- | :--- |
| **(i) Alpöge 3D** ($\deg(7,6,4), \det J = -2, N = 3$) | 3D Jacobian map ($n = 3$), outside $A_1(\mathbb{C})$ ($n = 1$). | **PASS:** Cleanly separated; requires 1-Weyl $[P, Q] = 1$. |
| **(ii) Char-$p$ Frobenius & Non-Frobenius $A_1(\mathbb{F}_3)$** | BOTH $[p + p^3, q] \equiv 1 \pmod 3$ AND exact non-Frobenius one-sided witness $P = p + (h+2) p^2, Q = q$ with $[P, Q] = 1 + 3(h+1) p \equiv 1 \pmod 3$. | **PASS:** Both `FC2-A` ($i j + i m_g + j m_f = 3 \equiv 0 \pmod 3$) and `FC2-B` ($1 + v n + (u+v) m = 3 \equiv 0 \pmod 3$) vanish mod 3 on the nose! |
| **(iii) Laurent $\mathrm{CE}_2$ & Localized $A_1(\mathbb{C})[p^{-1}]$** | Commutative $J(x^2 y, x^{-1}) = 1$; exact noncommutative Wave 18-04 shadow $H = (h + \gamma) p$ with $[H, p^{-1}] = 1$ in $A_1(\mathbb{C})[p^{-1}]$ and $[H, H^{m-1}(h+\gamma)] = H^m$ in $A_1(\mathbb{C})$ ($m \ge 1$). | **PASS:** Negative $h$-degree / $p^{-1}$ localization breaks `FC2-A`/`FC2-B` positivity, while $H \in A_1(\mathbb{C})$ has no $A_1(\mathbb{C})$-mate by `FC2-B`. |
| **(iv) Valid Char-0 Tame Weyl Automorphisms** | One-sided $(3p+5, \frac{1}{3}q + 7 + 2p - p^3)$ and 29 two-sided tame pairs ($a d = b c$, Fock vacuum trace $= 1$). | **PASS:** Zero false contradictions across all 30 tame checks. |

---

## 5. Razor-Sharp Lift-Obstruction Diagnosis (`OPEN` at $u, v \ge 2, \gcd(u, v) = 1$)

Why do the noncommutative $(1,-1)$-grading theorems (`FC2-A`–`FC2-D`) close 100% of one-sided strips, 100% of divisible / unit-width strips ($\min(a,b,c,d) \le 1$), and 100% of pure-power edges ($b \neq d, k_+ \ge 1$), yet **stop short of closing all of $D_1$**?

1. **Noncommutative Shift-Product Survival at $u, v \ge 2$:** Unlike pure powers $(h - \alpha)^m$ (killed by `FC2-C`), genuine shift-product polynomials $f_b(h) = \prod_{j=0}^{u-1} u_0(h + j r_+), g_d(h) = \prod_{k=0}^{v-1} u_0(h + k r_+)$ — and even non-positive-$U(z)$ factorizations such as $f_2(h) = h(h+3), g_3(h) = h(h+2)(h+4)$ — solve $[f_b p^b, g_d p^d] = 0$ identically for all $u, v \ge 2, k_+ \ge 1$, while $k_+ = 0$ ($f_b, g_d \in \mathbb{C}^*$) satisfies it trivially.
2. **Formal Pseudo-Differential Commutant Shadow in $A_1(\mathbb{C})((p^{-1}))$:** In the Ore/pseudo-differential completion $A_1(\mathbb{C})((p^{-1}))$, any $P$ with $b = r_+ u$ admits a formal $u$-th root $R = P^{1/u}$, so $Q = R^v + \dots$ solves $[P, Q] = 0$ order-by-order down to $(1,-1)$-degree $0$; purely local top-edge difference peeling cannot see the global polynomiality wall.
3. **Two-Sided Telescoping Cancellation at $(1,-1)$-Degree $0$:** When $a, b, c, d \ge 2$, both $\min(b, c) \ge 2$ and $\min(a, d) \ge 2$ are active, allowing high $h$-degrees in $\sum \Delta_{-k} \Phi_k^+(h)$ and $\sum \Delta_{-k} \Phi_k^-(h)$ to cancel against each other (just as in valid two-sided tame pairs like $P = (p+q)^2 + q, Q = -(p+q)$).
4. **Missing Global Mechanism Required to Cross $u, v \ge 2$:** Closing the surviving minimal non-divisible two-sided stratum requires coupling the char-$0$ shift-product root rigidity (`FC2-C`) with a **global noncommutative invariant absent in $A_1(\mathbb{C})((p^{-1}))$** — specifically either (a) **Dixmier–Bavula holonomic $D$-module index / Bernstein multiplicity coupling** on $A_1 / A_1 P$ across both ends $[-a, b]$, or (b) **Tsuchimoto–Belov-Kanel–Kontsevich multi-prime $p$-curvature coupling** linking the exact shift-product roots $A_\alpha(z) = \Phi_u^{\mathrm{sum}}(z^{-1}) U_\alpha(z)$ to the Azumaya center $\mathbb{F}_p[p^p, q^p]$ at primes $p \equiv 1 \pmod{\operatorname{lcm}(u, v)}$.

---

## 6. Reproducibility

```bash
python3 research/JACOBIAN-C2/wave19-fc2/verify_jc2_w19_fc2.py
```
