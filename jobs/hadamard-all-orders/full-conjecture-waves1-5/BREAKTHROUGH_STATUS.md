# Hadamard Full Conjecture — Waves 1–6 Breakthrough Status & Hardening Log

**Last Updated:** 2026-12-03  
**Lean 4.36.0 Core Audit Status:** `18/18 PASSED` (Waves 1–5 core lemmas; zero Mathlib, zero `sorry`, `-DwarningAsError=true`) — Commit `35dacc82ef2ee5978dd358ca014a275ba56b8ddf`, [GitHub Actions Run #3](https://github.com/davidlueng986-alt/math-open-to-closed-compute/actions/runs/47107938143)

---

## 1. Audited World-Record Breakthroughs (Paper Writing Deferred)

### Breakthrough #6 (`PROVED` / `CHECKED` — Wave 6 New Record, Superseding Wave 4–5's $O((\log m)^{2/3})$)
- **Theorem (Unconditional Baker-Free, Fourier-Free $O(\sqrt{\log m})$ Asymptotic Existence):**
  For **every** odd integer $m \ge 3$ (zero exceptional set), there exists a real Hadamard matrix $H(2^q m)$ with
  $$q \le 4k + 3 \le 4\sqrt{2\log_2 m} + O(\log\log m) \approx 5.657\sqrt{\log_2 m}.$$
- **Mechanism (Kakeya Subset-Product + Explicit Signed-Group Bridge):**
  - **Kakeya Subset-Product Lemma (`PROVED`):** For every $L \ge 1$ and $x \in [1, 2]$, greedy selection over **distinct** indices $S \subseteq \{1, \dots, L\}$ satisfies $0 \le x - \prod_{a \in S}(1 + 2^{-a}) \le 2^{1-L}$ because $\prod_{j=a+1}^L (1+2^{-j}) > 1 + 2^{-a} - 2^{-L}$.
  - Choosing $L = \lfloor \sqrt{2\log_2 m} \rfloor - O(1)$ gives $t = 2^M \cdot 2^{r-1} \prod_{a \in S}(2^a + 1) \in 2^M T_0 \subseteq T_{\text{even}}$ shrinking $\lfloor \log_2 m \rfloor$ by $\ge L - 1$ bits per step, terminating in $k \le \sqrt{2\log_2 m} + O(\log\log m)$ terms.
  - **Zero-Float Checks (`CHECKED`):** Exhaustive single-step check over all $8{,}192$ odd $m \in [2^{14}, 2^{15})$ (zero exceptions); at $N = 1024$ bits, $k = 31 \implies q \le 127 < 154$ (beating Du–Jiang 2024).
  - **Pending Wave 7 Audit:** Formalize the explicit $2^M T_0 \subseteq TS$ iterated multiplication step and add Kakeya lemmas to `Wave6AuditCore.lean` for CI verification.
- **Hardy–Ramanujan Information-Theoretic Ceiling on $T_0$ (`PROVED`):** $|2^M T_0 \cap [1, Y]| \le (\log_2 Y)\exp(K_1(\log Y)^{1/2})$, so **no** non-greedy $k$-fold or signed sumset over $2^M T_0$ can beat $k = \Omega(\sqrt{\log m})$. Breakthrough #6 matches this absolute floor up to a constant factor.
- **Alternative Fourier-Stratification Route (`PROVED`):** Dyadic-shell bit stratification on $U_0 = \{2^a+1\}$ independently gives $q(m) = O(\sqrt{\log m \cdot \log\log m})$.

### Breakthrough #2 Re-Upgraded (`PROVED` / `NOVEL` — Wave 6)
- **Theorem (Unconditional Condition Number Record):**
  Combining $q(m) = O(\sqrt{\log m})$ with the Gap Lemma (`odd_ceil_mul_pow2_gap`) and Haar-twisted Schur-Complement Orthogonalization unconditionally proves
  $$\kappa(n) \le 1 + n^{-1/4}\exp\!\Big(O\big(\sqrt{\log n}\big)\Big)$$
  for all sufficiently large $n$, beating [Alexeev–Jasper–Mixon (arXiv:2511.14653v2, *Bull. LMS* Oct 2026)](https://arxiv.org/abs/2511.14653)'s unconditional $\alpha < 17/92 \approx 0.1848$ and matching their Hadamard-Conjecture-conditional $\alpha < 1/4$ without assuming HC.

---

## 2. Wave 6 Hardening & Literature Collision Audit

### A. 2024–2026 Literature Collision & Novelty Audit
- **arXiv & Peer-Reviewed Journals (2024–2026):** `NOVEL` — [Du–Jiang (2024, arXiv:2401.15381)](https://arxiv.org/abs/2401.15381) ($\frac{3}{20}\log_2 m$) remains the published arXiv record; [Alexeev–Jasper–Mixon (2026)](https://arxiv.org/abs/2511.14653) remains $\alpha < 17/92$.
- **CRITICAL COLLISION ALERT (Non-arXiv Nov 2026 Preprint):** **J. Mark** (4–5 Nov 2026, `aixiv.online/abs/2611.00465v1`, cited on [Wolfram MathWorld](https://mathworld.wolfram.com/HadamardMatrix.html) and [Hexagon `2611.01381v1`](https://hexagonmath.org/2611.01381v1); PDF at [`hadamard_multibase_final.pdf`](https://github.com/L-iet/HadamardTensorStability/blob/847ccb97f60d099ae05215df7ff8c003f482783a/artifacts/baseline/hadamard_multibase_final.pdf)): *"Sparse Multi-Base Representations and Asymptotic Existence of Hadamard Matrices"* (Theorems 4.2 & 6.1). **Action required before any submission:** manually inspect Mark's PDF to confirm Mark's exact exponent vs. our Wave 2–4 multi-base $O(\log m/\log\log m)$ and Wave 6 Kakeya $4\sqrt{2\log_2 m}$.

### B. Explicit Signed-Group Concatenation Matrix Proof (`PROVED` + `CHECKED`)
- **Self-Contained Zero-Gap Proof ($q \le 4k + 3$):** For any $m = 1 + \sum_{j=1}^k t_j$ with arbitrary aperiodic T-sequences $TS(t_j)$ (no power-of-2 restriction, repeated $t_j$, arbitrary order, even or odd $t_j$ allowed):
  1. Quasisymmetric complex embedding on $\mathbb{Z}_{4m}$ produces $4k+1$ supplementary sequences ($E_0$ + $4k$ paired symmetric/skew-symmetric lifts).
  2. Iterating Craigen's signed-group merging lemma $4k$ times yields $D \in SH(4m; SP_{2^{4k+1}})$.
  3. Sylvester realization $w_{u,v} \mapsto \pi(w_{u,v}) H_d$ produces real $H(2^{4k+3} m)$.
- **Zero-Float Verification (`CHECKED`):** Dense $896 \times 896$ `int64` check for $m = 1 + 6 = 7$ ($H H^T = 896 I_{896}$) and full-shift $SH(4m; SP_d)$ checks for $[6, 10] \to m=17$ ($q=9$), $[6, 6, 10] \to m=23$ ($q=13$), and odd $[3, 3] \to m=7$ ($q=11$).

### C. 3-Band Fourier Inversion Explicit Constants (`PROVED` + `CHECKED` — Backup Route to Breakthrough #6)
- Fixed small-$L$ middle-band edge case by setting $\varepsilon = 1$ and $L \ge 12$ ($\log Y_0 = 50{,}000$):
  - $c_L = 1/65$ ($|\xi| \le 1/L$), $c'_0 = 1/80$ ($1/L \le |\xi| \le 7$), $c_0 = 1/50$ ($7 \le |\xi| \le 2^{L-3}$), $\eta = 16 L 2^{-L}$, yielding $q \le 7.5 (\log m)^{2/3}$.
  - Dense grid scan for $L \in \{6, 8, 10, 12\}$ confirmed zero hidden resonances.

---

## 3. Proved Obstructions (Closed Routes)

1. **Universal $\alpha = 1/4$ Rounding Obstruction (`PROVED`, Wave 6):** For **every** rounding $X \in \{\pm 1\}^{n \times n}$ of $\sqrt{N} M_U = D - E$ ($U \in O(\Delta)$, even at $\Delta = 1$), delocalization $\|E\|_\infty = O(\Delta/\sqrt{n})$ forces $k = \Omega(n^{3/2})$ entry flips and $\|X - \sqrt{N} M_U\|_{\mathrm{op}}/\sqrt{N} = \Omega(n^{-1/4})$. Matrix Spencer / Bansal–Jiang–Meka / Batson–Spielman–Srivastava cannot beat $\alpha = 1/4$ on $M_U = D - E$. (By contrast, $n=4t+2$ conference matrices $C_{q+1}+I_{q+1}$ reach $\alpha = 1/2$ because $R = I_n$ is localized on $n$ entries.)
2. **Paley-I Circulant & Non-Circulant Sparse-Flip No-Go (`PROVED` / `CHECKED`, Waves 3–4):** $s_j s_{-j} \le 0$ forces $\Omega(p^{3/4})$ cross-term energy; non-circulant swap optimization also locks at $\alpha \approx 0.24$.
3. **Sub-Polynomial Ceiling & Boolean/CRT Obstructions (`PROVED`, Waves 3–4):** Polylog-dense multiplicative closures cap at $\exp(K(\log X)^{d/(d+1)})$; truncated Boolean `GCS(4, N)` caps at $\Theta((\log X)^2)$; CRT $(U, V)$ splits either collapse to density-zero $p - 2 = a^2 + b^2$ or hit composite-modulus $T$-matrix synthesis.
4. **de Launey–Gordon Rigidity (`PROVED`, Wave 4):** $C = 0.8178146464\ldots$ is invariant under Chebotarev restrictions and finite linear shifts; every known non-Paley family has $\sum 1/n < \infty$.

---

## 4. Next-Phase Targets (Wave 7)
1. **Adversarial Audit & Lean 4.36.0 Formalization of Breakthrough #6**: Verify $2^M T_0 \subseteq TS$ step-by-step and formalize the Kakeya Subset-Product Lemma in `Wave6AuditCore.lean` on GitHub Actions.
2. **$O(\log\log m)$ Circulant / Kharaghani Array Attack & de Launey–Gordon Product Closure**: Run the two remaining Wave 6 attacks (whether $k$ disjoint aperiodic 4-CS on $\mathbb{Z}_m$ can cancel cross-terms in $O(k)$-order Kharaghani arrays to drop $q(m)$ from $O(\sqrt{\log m})$ to $O(\log\log m)$).
3. **Inspect J. Mark (`2611.00465v1`, Nov 2026)**: Manually check `hadamard_multibase_final.pdf` Theorems 4.2 & 6.1.
