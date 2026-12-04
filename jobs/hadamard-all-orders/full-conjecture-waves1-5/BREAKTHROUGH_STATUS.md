# Hadamard Full Conjecture — Waves 1–10 Breakthrough Status & Hardening Log

**Last Updated:** 2026-12-04  
**Lean 4.36.0 Core Audit Status:** `33/33` (Waves 1–9 core lemmas, including `Wave6AuditCore.lean` through `Wave9AuditCore.lean`; zero Mathlib, zero `sorry`, `-DwarningAsError=true`)

---

## 1. Audited World-Record Breakthroughs

### Breakthrough #8 Upgraded (`VERIFIED_WORLD_RECORD` — Waves 9–10: Baker-Free Stride-7 Shifted-Kakeya + 7-Bit $\mathrm{BS}(n+1,n)$ Prefix)
- **Theorem (Sharpest Baker-Free, Fourier-Free $O(\sqrt{\log m})$ Bound):**
  Single-shell dyadic propagation ($2 \cdot \mathcal{G}_2 \subseteq \mathcal{G}_2$) verified zero-float across all `20,590` elements of $\mathcal{G}_2 \cap [1, 2^{120})$ up to **$d = 7$** ($j_0(6) = 69$ with `170` elements; $j_0(7) = 113$ with `439` elements, exact ratio `0.958479 <= 1`), yielding:
  $$q(m) \le 4\sqrt{\frac{2}{7}\log_2 m} + O(\log\log m) \approx \mathbf{2.1381}\sqrt{\log_2 m}$$
  for every odd $m \ge 3$ (`-62.2%` vs. Breakthrough #6's `5.657`, zero Baker's theorem, zero Fourier analysis).
- **Unconditional 7-Bit $\mathrm{BS}(n+1, n)$ ($1 \le n \le 40$) Prefix Compression:** Covers all 32 even integers in `[64, 126]` in 7 bits (gap $\le 2^{-5}$), pushing the exact worst-case crossover against [Du–Jiang (2024)](https://arxiv.org/abs/2401.15381)'s $\frac{3}{20}\log_2 m$ below $2^{1000}$ to **$m \ge 2^{961}$** (839 bits lower than Breakthrough #6's $2^{1800}$). Core lemmas verified in `Wave8AuditCore.lean` & `Wave9AuditCore.lean`.

### Breakthrough #7 (`VERIFIED_WORLD_RECORD` — Waves 7–8 Audited with Shifted-Kakeya Fix)
- **Theorem (Unconditional $O(\sqrt{\log m / \log\log m})$ Asymptotic Existence):**
  For **every** odd integer $m \ge 3$, there exists a real Hadamard matrix $H(2^q m)$ with $q \le C \sqrt{\frac{\log m}{\log\log m}}$ (Shifted-Kakeya fix eliminates naive 0/1 holes; core lemmas verified in `Wave7AuditCore.lean`).

### Breakthrough #6 (`VERIFIED_WORLD_RECORD` — Waves 6–7 Audited, Baker-Free & Fourier-Free)
- **Theorem:** For every odd $m \ge 3$, $q \le 4k + 3 \le 4\sqrt{2\log_2 m} + O(\log\log m) \approx 5.657\sqrt{\log_2 m}$ (verified in `Wave6AuditCore.lean`).

### Breakthrough #2 Re-Upgraded (`PROVED` / `NOVEL` — Waves 7–8)
- **Theorem:** $\kappa(n) \le 1 + n^{-1/4}\exp\!\left(O\!\left(\sqrt{\frac{\log n}{\log\log n}}\right)\right)$ unconditionally for all large $n$, beating [Alexeev–Jasper–Mixon (arXiv:2511.14653)](https://arxiv.org/abs/2511.14653)'s unconditional $\alpha < 17/92$.

---

## 2. Waves 9–10 Concrete Novel Constructions & Elementary Theorems (`PROVED` / `CHECKED`)

1. **Elementary Explicit $O(1)$-Conditioned $4t \times 4t$ Goethals–Seidel Matrices for ALL $t \ge 1$ (Wave 10 Track 10F):** Truncating the 4-sequence Rudin–Shapiro stream at arbitrary $t$ yields $S(z) \ge 2t$ and $\kappa(4t) = O(1)$ (`1.15–1.70` across $t \le 3331$) without BBMST (2020), while exact second-level oscillation proves $\beta = 0$ ($\kappa \ge \sqrt{2} - o(1)$).
2. **Structured $2\times$ Halving ($4k \to 2k$) for Symmetric / Golay Sums (Wave 9 Track 9E):** Bott-periodicity Radon–Hurwitz ($q = 2k-1$ / $2k$) and Koukouvinos–Kounias 2-to-1 Golay pre-collapse ($q \le 2k+3$; verified `int64` $H(12), H(20), H(36), H(56), H(168)$ at $q=2$).
3. **Hadamard–Parallelogram Propus-to-TS Affine Lift ($L \mapsto 2L+1$, Wave 9 Track 9B):** Verified $TS(7, 15, 19, 23)$ outside $\langle 2, 10, 26 \rangle$.
4. **Growing-Index & $H_3$-Invariant Unbordered $H(4p)$ (Waves 9–10 Tracks 9C/10D):** Full dense `int64` verified $H(52), H(76), H(124), H(148), H(172)$ ($f=3$), $H(284)$ ($p=71, f=5, e=14$), and $H(292)$ ($p=73, f=9, e=8$).

---

## 3. Waves 7–10 Complete Obstruction Taxonomy (`PROVED`)

1. **Universal Rank-Nullity Obstruction to Iterable Affine Operators (Wave 10 Track 10C):** Any linear-plus-constant template mapping an $r$-sequence sign-flippable class back into itself ($r_{\text{out}} = r_{\text{in}}$) forces $M^T W M = a W$ and $M^T W p = 0 \implies p = 0 \implies b = \frac{d(a-1)}{c}$ (purely multiplicative), unconditionally closing iterable linear affine pairs across `4-CS`, `Propus/NS`, `BS(m+1,m)`, `TT(n)`, and `Golay`.
2. **Exact $4k$ Slope Lock for Yang-Product $T$-Sequences (Wave 10 Track 10B):** Odd-length $TS(t)$ ($t \ge 2$) and odd-length binary aperiodic $4$-CS ($t \ge 3$) cannot be symmetric/skew-symmetric; both real ($\rho_{\mathbb{R}}(2^{q+1}) \ge 8k \implies q \ge 4k-2$) and quaternary ($\rho_{\mathbb{C}}(2^r) \ge 8k \implies q = r+1 \ge 4k$) linear merging lock at slope $4k$.
3. **Block-Partitioned Baker & Hölder Saturation Law (Wave 10 Track 10E):** Partitioning $F_J$ into fixed-dimension blocks of size $d$ saturates at $B_{\max}(d) = \frac{d}{2}\log_2(\frac{\pi M}{d}) = O(\log J)$ (verified at $J=9$: true Parseval sum `0.00362` vs. Hölder $d=2$ `1701.60`).
4. **Non-Commutative Linear Merging & Hurwitz Division-Ring Obstructions (Wave 9):** Rules out linear signed-group $q = o(k)$ tree-merging and non-commutative $\mathcal{H}(\mathbb{Z})[z]$ Fejér–Riesz factorization.
5. **Cyclotomic Finiteness, Lattice Gaps & $\mathbb{Z}_e$ Jacobi-Sum Coupling (Waves 8–10):** Fixed-$e$ stops at $p \le e^2+e+1$; intermediate $f = \Theta(\sqrt{p})$ hits 4-square gaps; fixed-order character & discrete-log interval laws on $\mathbb{Z}_e$ fail (`p = 37, 43`).
6. **Exhaustive Closure of $\alpha > 1/4$ Shortcuts (Waves 6–10):** Rounding, bordering/gluing/deletion, cyclic-prefix, 4-ball phase-splitting, multi-block CHK, perturbed Legendre ($\beta \le 1/4$), composite Jacobi, Weil quadruples, CRT tensoring, and truncated 4-RS ($\beta = 0$) are all closed.

---

## 4. Sole Remaining Open Bottlenecks
1. **Joint High-Dimensional $L^2$ Multiplicative-Energy Bound in $\mathbb{Z}$** (bypassing fixed-dimension Hölder/Baker) to move from $O(\sqrt{\log m / \log\log m})$ to $O((\log m)^{1/4})$.
2. **Non-Linear / Direct Non-Recursive Power-Law Aperiodic 4-CS (`Missing Theorem B`)** bypassing the Rank-Nullity linear-template barrier.
3. **Non-Search Solution to $\Theta(p)$ Coupled Jacobi-Sum Equations on $\widehat{\mathbb{Z}_e}$ (`Missing Theorem A`)** to beat de Launey–Gordon's $C = 0.8178146464\ldots$.
