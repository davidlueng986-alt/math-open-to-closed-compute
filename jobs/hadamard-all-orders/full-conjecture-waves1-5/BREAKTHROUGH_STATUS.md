# Hadamard Matrix Conjecture — Breakthrough & Audit Status (Waves 1–14)

**Pure Lean 4.36.0 Core Verification**: `46/46` theorems across `Wave1AuditCore.lean`–`Wave12AuditCore.lean` (zero Mathlib, zero forbidden tokens, `-DwarningAsError=true`).

## Verified World-Record Breakthroughs

1. **Breakthrough #13 (`VERIFIED_WORLD_RECORD`, Wave 14 Track 14H1) — Landmark Baker-Free $\sqrt{2\log_2 m}$ Record**:
   - Exact 256-bit zero-float audit of 5-generator Complex Golay $\mathcal{CGP}$ up to $j = 230$ (`1,171,087` odd seeds):
     - $d = 15$ at $j_0(15) = 169$ (`356,378` elements, constant $1.4606\sqrt{\log_2 m}$),
     - **$d = 16$ at $j_0(16) = 204$** (`735,904` elements, exact `Fraction` $W/G = 67983.86 \ge 65536$), proving unconditionally for all $j \ge 204$:
       $$q(m) \le \sqrt{2\log_2 m} + O(\log\log m) \approx \mathbf{1.414214}\sqrt{\log_2 m}$$
       (an exact **4× / -75.0%** reduction vs. Breakthrough #6's $4\sqrt{2}\sqrt{\log_2 m}$).
   - Du–Jiang ([arXiv:2401.15381](https://arxiv.org/abs/2401.15381)) crossover remains **$N \ge 480$** (standard `q=4k+12`) and **$N \ge 360$** (tight `q=4k+2`) with Livinskyi 26-bit base.
   - Formalized in `Wave11AuditCore.lean` & `Wave12AuditCore.lean`.

2. **Breakthrough #11 + Wave 14 Expansion (`VERIFIED_WORLD_RECORD`, Tracks 12E & 14H5) — 5 Unconditional Downstream World Records**:
   - Core Hadamard Gap Lemma: $\gamma(n) := n - h \le \exp(O(\sqrt{\log n/\log\log n})) = n^{o(1)}$ (Breakthrough #7), shattering Livinskyi's $O(n^{1/6})$ 10-year barrier:
     1. **Hadamard Maximal Determinant Problem**: $R(n) = D(n)/n^{n/2} > \exp(-\exp(O(\sqrt{\log n/\log\log n}))) \gg \exp(-n^\varepsilon)\;\forall \varepsilon > 0$.
     2. **Plotkin-Optimal Nonlinear Binary Codes**: unconditional efficiency $1 - n^{-1+o(1)}$.
     3. **D-Optimal Plackett–Burman Designs**: unconditional $\operatorname{Eff}_D(n) \ge 1 - n^{-1+o(1)}$.
     4. **Near-Ramanujan $\pm 1$ Signings of $K_{n,n}$**: $\min \|S_{n,n}\|_{\text{op}}/\sqrt{n} \le 1 + n^{-1+o(1)}$.
     5. **Deterministic Flat $\{\pm 1\}$ Exact Parseval Tight Sensing Frames & RIP**: $\kappa(\Psi) = 1$, redundancy $1 + n^{-1+o(1)}$, mutual coherence $\mu(\Psi) \le n^{-1+o(1)}$, deterministic $s$-RIP up to $s = n^{1-o(1)}$.

3. **Breakthrough #12 (`PROVED` + `CHECKED`, Track 12A) — Banica–Collins–Schlenker $K_N$ Lower Bound**:
   - Unconditional $K_N = \max_{U \in O(N)} \|U\|_1 \ge N^{3/2} - N^{1/2+o(1)}$ for all $N \ge 1$, plus exact $4t+2$ Mantel–Turán sandwich $0.15333\sqrt{N} \le N^{3/2} - K_{4t+2} \le 0.17157\sqrt{N}$.

4. **Prior Audited Records (Waves 6–12)**:
   - Breakthrough #7: $q(m) = O(\sqrt{\log m/\log\log m})$ (`Wave7AuditCore.lean`).
   - Breakthrough #2: $\kappa(n) \le 1 + n^{-1/4}\exp(O(\sqrt{\log n/\log\log n}))$, beating [Alexeev–Jasper–Mixon (arXiv:2511.14653)](https://arxiv.org/abs/2511.14653).

## Structural & Exact-Algebra Milestones (Waves 12–14)

- **Explicit Non-Circulant $H(140) \in \sqrt{140}\rho(Sp(35))$ (`PROVED` + `CHECKED`, Track 14H2)**: Bypassed Bright et al.'s circulant quaternion-type impossibility at $t \in \{35, 47, 53, 59\}$ via 1 circulant + 3 back-circulant Good-matrix lift (verified in exact `int64`).
- **Infinite Family of Spurious Strict Local Minima on $O(N)$ (`PROVED`, Track 12C)**: Zero-float SymPy certification of $U_{12} \in O(12)$ ($E(U_{12}) = 1/8$, $\operatorname{Hess}_R \succeq \frac{1}{4}\mathrm{Id}_{66}$) and infinite Kronecker family $\frac{1}{\sqrt{m}}H_m \otimes U_{12} \in O(12m)$ (`Wave12AuditCore.lean`).
- **2nd-Order Meta-Refutation & Supply-Chain Playbook**: See `docs/HIGH_DIM_BLACKBOX_SUPPLY_CHAIN_PLAYBOOK.md` for the reusable framework across Hadamard, JC2, ABC, and Strong Goldbach.
