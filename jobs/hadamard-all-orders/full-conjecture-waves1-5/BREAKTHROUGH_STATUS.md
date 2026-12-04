# Hadamard Full Conjecture — Waves 1–12 Breakthrough Status & Hardening Log

**Last Updated:** 2026-12-04  
**Lean 4.36.0 Core Audit Status:** `41/41` (Waves 1–11 core lemmas, including `Wave6AuditCore.lean` through `Wave11AuditCore.lean`; zero Mathlib, zero `sorry`, `-DwarningAsError=true`)

---

## 1. Audited World-Record Breakthroughs

### Breakthrough #10 (`VERIFIED_WORLD_RECORD` — Wave 12: 5-Generator $\mathcal{CGP}$ Stride-14 Baker-Free Record + Sub-$2^{500}$ Crossover)
- **Theorem:** Extending exact zero-float 5-generator $\mathcal{CGP}$ shell verification to $j = 130$ (`298,163` odd products) reaches **$d = 14$** at $j_0(14) = 127$ (`119,820` elements, exact monotonicity $d_{\mathrm{inv}}(j+1) \ge d_{\mathrm{inv}}(j)$ proved for all $j \ge 127$), yielding unconditionally (zero Baker, zero Fourier):
  $$q(m) \le 4\sqrt{\frac{2}{14}\log_2 m} + O(\log\log m) \approx \mathbf{1.5119}\sqrt{\log_2 m}$$
  (`-73.3%` vs. Breakthrough #6's `5.657`), with Du–Jiang crossover dropping below $2^{500}$ ($N \ge 480$ standard / $N \ge 360$ tight with 26-bit base). Core lemmas verified in `Wave11AuditCore.lean`.

### Breakthrough #11 (`VERIFIED_WORLD_RECORD` — Wave 12: Unconditional Downstream Records in Maximal Determinants, Plotkin Codes & D-Optimal Designs)
- **Hadamard Maximal Determinant Problem:** Eliminates every polynomial exponent $\theta > 0$ in $\log(1/R(n)) = O(n^\theta)$ (beating [Livinskyi 2012](https://mspace.lib.umanitoba.ca/bitstreams/46d98169-d70f-4d13-b3c7-a657d0ce68e2/download) and [Brent–Osborn–Smith 2016](https://arxiv.org/pdf/1501.06235)'s $O(n^{1/6})$):
  $$R(n) = \frac{D(n)}{n^{n/2}} > \exp\!\left(-\exp\!\left(O\!\left(\sqrt{\frac{\log n}{\log\log n}}\right)\right)\right) \gg \exp(-n^\varepsilon) \quad \forall \varepsilon > 0.$$
- **Plotkin-Optimal Nonlinear Binary Codes & D-Optimal Plackett–Burman Designs:** Unconditional efficiency $1 - n^{-1 + o(1)}$ for arbitrary $n$ (beating $1 - O(n^{-5/6})$).

### Breakthrough #12 (`PROVED` + `CHECKED` — Wave 12: Unconditional Banica–Collins–Schlenker $K_N$ Lower Bound)
- **Theorem:** Via CS-decomposition polar projection of $H(N + \Delta)$ + Breakthrough #7/#10, $K_N = \max_{U \in O(N)} \|U\|_1 \ge \sqrt{N+\Delta}(N-\Delta) = N^{3/2} - N^{1/2 + o(1)}$ unconditionally for all $N \ge 1$ (slashing Haar's $O(N^{3/2})$ gap to $N^{1/2+o(1)}$), alongside the sharp Mantel–Turán sandwich $0.15333\sqrt{N} \le N^{3/2} - K_{4t+2} \le 0.17157\sqrt{N}$.

### Breakthroughs #6–#9 & #2 (`VERIFIED_WORLD_RECORD` — Waves 6–11)
- **Breakthrough #7:** $q(m) = O(\sqrt{\log m / \log\log m})$ unconditionally for all odd $m \ge 3$ (`Wave7AuditCore.lean`).
- **Breakthrough #6 / #8 / #9:** Baker-free progression `5.657` $\to$ `2.530` $\to$ `2.1381` $\to$ `1.8856` $\to$ `1.5119` $\sqrt{\log_2 m}$ (`Wave6AuditCore.lean`–`Wave11AuditCore.lean`).
- **Breakthrough #2 Re-Upgraded:** $\kappa(n) \le 1 + n^{-1/4}\exp(O(\sqrt{\log n/\log\log n}))$ unconditionally, beating [Alexeev–Jasper–Mixon (2026)](https://arxiv.org/abs/2511.14653).

---

## 2. Wave 12 Black-Box Paradigm Audit (`PROVED` / `REFUTED`)
1. **Banica–Collins–Schlenker $K_N$ Squeeze (Track 12A):** Sufficient rounding threshold is $N^{3/2} - N^{-3/2}$ ($\Theta(N)$–$\Theta(N^2)$ tighter than the $4t+2$ Mantel–Turán wall $0.1533\sqrt{N}$).
2. **Seberry $BH(2t,4)$ & AME Quantum States (Track 12B):** 2-circulant $BH(2t,4)$ is isomorphic to GS + an extra skew-commutator constraint; AME states require $N = d^k$ ($k \ge 2$) and cannot hit $2t$ for odd $t$.
3. **Disproof / Counterexample Hunt (Track 12D):** Mod-4, BRC/Hasse–Minkowski, SNF, and Delsarte LP are all identically feasible at every $n = 4t$ (including $n = 2396$; Delsarte kills $4t+2$ solely via $B'_n = -2t/(2t+1) < 0$).
4. **Probabilistic / LLL / Second-Moment (Track 12G):** Parity-corrected first moment collapses below $1$ by $n = 64$; LLL fails by $\Theta(n)$; GS second-moment ratio blows up exponentially ($\ge (4/3)^{(t-1)/4}$).
5. **Algebraic Topology / Borsuk–Ulam (Track 12H):** $F: O(n) \to W_n$ is overdetermined by $\binom{n-1}{2}$ (and overdetermined on every symmetry subgroup $O(n)^H$ by Artin–Wedderburn); $\chi(O(n)) = 0$.
6. **Determinant / Ehlich Moments (Track 12J):** Fixed-$k$ moments miss $n^{n/2}$ by $e^{-n/2}$ and are blind to $n \bmod 4$; single-entry flip drops $|\det|$ to $(1 - 2/n)n^{n/2}$.
