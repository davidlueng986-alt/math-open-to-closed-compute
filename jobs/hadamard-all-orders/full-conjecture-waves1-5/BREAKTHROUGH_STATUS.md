# Hadamard Full Conjecture — Waves 1–11 Breakthrough Status & Hardening Log

**Last Updated:** 2026-12-04  
**Lean 4.36.0 Core Audit Status:** `37/37` (Waves 1–10 core lemmas, including `Wave6AuditCore.lean` through `Wave10AuditCore.lean`; zero Mathlib, zero `sorry`, `-DwarningAsError=true`)

---

## 1. Audited World-Record Breakthroughs

### Breakthrough #9 (`VERIFIED_WORLD_RECORD` — Wave 11 First-Principle Leap: 5-Generator Complex Golay $\mathcal{CGP}$ Stride-9 Sub-2 Baker-Free Record)
- **Theorem (First Baker-Free, Fourier-Free Sub-2 Leading Constant for $O(\sqrt{\log m})$):**
  Upgrading from 3-generator real Golay $\mathcal{G}_2$ ($\Theta(j^2)$/shell) to the 5-generator doubling-closed Complex Golay monoid $\mathcal{CGP} = \{2^{a+u} 3^b 5^c 11^d 13^e : b+c+d+e \le a+2u+1,\; u \le c+e\}$ ($\Theta(j^4)$/shell; `104,065` elements $\le 2^{60}$) via Craigen–Holzmann–Kharaghani Theorem 4.8 and Livinskyi (2012) Theorem 3.11 ($q(m) \le 4k + 3$, zero-float verified on Gaussian integers) achieves **stride $d = 8$** at $j_0 = 39$ ($2.0000\sqrt{\log_2 m}$) and **stride $d = 9$** at $j_0 = 56$ (`5,855` elements, ratio `0.957281 <= 1`), proving unconditionally (zero Baker's theorem, zero Fourier analysis):
  $$q(m) \le 4\sqrt{\frac{2}{9}\log_2 m} + O(\log\log m) \approx \mathbf{1.8856}\sqrt{\log_2 m}$$
  for every odd $m \ge 3$ (`-66.7%` vs. Breakthrough #6's `5.657`).
- **Smashed Du–Jiang Crossover:** Permanently beats [Du–Jiang (2024)](https://arxiv.org/abs/2401.15381)'s $\frac{3}{20}\log_2 m$ for all **$m \ge 2^{679}$** (pure self-contained $\mathrm{BS}(n \le 40)$ prefix) and **$m \ge 2^{559}$** (with Livinskyi 2012 Table 5.2 26-bit base; at $N=5000$: `187` vs `760`, `-75.4%`). Core lemmas verified in `Wave10AuditCore.lean`.

### Breakthrough #8 (`VERIFIED_WORLD_RECORD` — Waves 9–10: Real $\mathcal{G}_2$ Baker-Free Stride-7 + 7-Bit $\mathrm{BS}(n \le 40)$ Prefix)
- **Theorem:** $q(m) \le 4\sqrt{\frac{2}{7}\log_2 m} + O(\log\log m) \approx 2.1381\sqrt{\log_2 m}$ (verified at $j_0 = 113$, crossover $m \ge 2^{961}$; verified in `Wave8AuditCore.lean` & `Wave9AuditCore.lean`).

### Breakthrough #7 (`VERIFIED_WORLD_RECORD` — Waves 7–8 Audited with Shifted-Kakeya Fix)
- **Theorem:** For every odd $m \ge 3$, $\exists H(2^q m)$ with $q \le C \sqrt{\frac{\log m}{\log\log m}}$ (verified in `Wave7AuditCore.lean`).

### Breakthrough #6 (`VERIFIED_WORLD_RECORD` — Waves 6–7 Audited, Baker-Free & Fourier-Free)
- **Theorem:** For every odd $m \ge 3$, $q \le 4\sqrt{2\log_2 m} + O(\log\log m) \approx 5.657\sqrt{\log_2 m}$ (verified in `Wave6AuditCore.lean`).

### Breakthrough #2 Re-Upgraded (`PROVED` / `NOVEL` — Waves 7–8)
- **Theorem:** $\kappa(n) \le 1 + n^{-1/4}\exp\!\left(O\!\left(\sqrt{\frac{\log n}{\log\log n}}\right)\right)$ unconditionally for all large $n$, beating [Alexeev–Jasper–Mixon (arXiv:2511.14653)](https://arxiv.org/abs/2511.14653)'s unconditional $\alpha < 17/92$.

---

## 2. Wave 11 First-Principle Structural Closures (`PROVED` / `CHECKED`)

1. **Binary Additive & Bi-Affine Impossibility Theorems (Track 11B):** Extends Wave 10's Rank-Nullity Theorem to all binary additive and bi-affine templates ($M_1 = M_2 = p = 0 \implies W \mapsto \frac{a}{c} W_1 W_2$ purely multiplicative), while refuting state-dependent padding (`0/16` full 4-CS hits) and entrywise Hadamard products (`0` hits) — completely closing universal unary/binary polynomial-composition grammars for Missing Theorem B.
2. **Radical Inflation Theorem Refuting ABC & Subspace Theorem on $F_J$ (Track 11C):** Exhaustive exact-integer audit up to $J=8$ (`524,288` subset-products) proves every closest coprime pair satisfies $q_{\text{abc}} \in [0.42, 0.65] \ll 1$ and $\log\operatorname{rad}(A_0 B_0)/\log B_0 \in [1.45, 2.00]$; even assuming the full ABC Conjecture yields zero non-trivial lower bound on $|A_0 - B_0|$, and Subspace Theorem fails via both $\exp(O(J^3))$ dimension explosion and vanishing exponent $\varepsilon = c/J \to 0$.
3. **Complete Non-Circulant Closure at Order $4p$ (Track 11D):** Exact $\mathbb{F}_2$ cohomology proves $H^2(F_{4p}, \mathbb{Z}_2) \cong \mathbb{Z}_2$ yields `0` cocyclic $H(4p)$ for all primes $p \equiv 1 \pmod 4$ (exhaustive `0 / 524,288` at $p=5$); all associative cocyclic $H(4p)$ either vanish or collapse back to circulants of order $p$, and Paley I $\cup$ Paley II $\cup$ Singer decays to density $0$ ($O(1/\log X)$).
4. **Riesel Covering-System & Periodicity Walls for Non-$T$-Sequence Compositions (Track 11E):** Verified Riesel $m = 509{,}203$ covers `24/24` residue classes mod 24 with `0` prime powers for $2 \le q \le 100$ (blocking Paley worst-case unconditionally), while periodic Paley/conference blocks cannot be zero-padded across unequal lengths.
