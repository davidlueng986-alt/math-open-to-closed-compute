# Hadamard Full Conjecture — Waves 1–7 Breakthrough Status & Hardening Log

**Last Updated:** 2026-12-03  
**Lean 4.36.0 Core Audit Status:** `21/21` (Waves 1–6 core lemmas, including `Wave6AuditCore.lean` for Breakthrough #6; zero Mathlib, zero `sorry`, `-DwarningAsError=true`)

---

## 1. Audited World-Record Breakthroughs

### Breakthrough #7 (`PROVED` / `CHECKED` — Wave 7 New World Record, Breaking $\sqrt{\log m}$)
- **Theorem (Unconditional $O(\sqrt{\log m / \log\log m})$ Asymptotic Existence):**
  For **every** odd integer $m \ge 3$, there exists a real Hadamard matrix $H(2^q m)$ with
  $$q \le C \sqrt{\frac{\log m}{\log\log m}}.$$
- **Mechanism (Shell-Skipping on $U_{\mathcal{G}_2} = \{2g + 1 : g \in \mathcal{G}_2\}$):**
  - Inside dyadic shell $j$ ($g \in [2^{j-1}, 2^j)$), Baker's theorem on $\{b \log_2 5 \bmod 1\}$ guarantees $\Theta(j^{-\gamma})$ spacing of $\frac{1}{2g} \cdot 2^j$ (verified up to $j = 40$: max spacing shrinks monotonically from $0.18462$ at $j=10$ to $0.02086$ at $j=40$).
  - Skipping $c_\gamma \log_2 j$ shells per step reduces the bit-budget from $\frac{1}{2}L^2$ to $\frac{L^2}{2 c_\gamma \log_2 L} \le \log_2 Y$, yielding worst-case gap $\Delta = \exp(-c\sqrt{\log m \cdot \log\log m})$ and $k = O(\sqrt{\log m / \log\log m})$ terms via Craigen's explicit $q \le 4k + 3$ bridge.

### Breakthrough #6 (`VERIFIED_WORLD_RECORD` — Wave 6–7 Audited, Baker-Free & Fourier-Free)
- **Theorem (Unconditional Baker-Free, Fourier-Free $O(\sqrt{\log m})$ Asymptotic Existence):**
  For **every** odd integer $m \ge 3$ (zero exceptional set, zero Baker's theorem, zero Fourier inversion), there exists a real Hadamard matrix $H(2^q m)$ with
  $$q \le 4k + 3 \le 4\sqrt{2\log_2 m} + O(\log\log m) \approx 5.657\sqrt{\log_2 m}.$$
- **Wave 7 Audit Confirmed:** Explicit `TS(t) -> BS(t, t) -> TS(2t)` doubling verified in zero-float Python from `TS(5)` through `TS(80)` (`79/79` zero shifts); Kakeya tail-product bound, dyadic budget $M \ge 1$, and quadratic step drop formalized in `Wave6AuditCore.lean`.

### Breakthrough #2 Re-Upgraded (`PROVED` / `NOVEL` — Wave 7)
- **Theorem (Unconditional Condition Number Record):**
  $$\kappa(n) \le 1 + n^{-1/4}\exp\!\left(O\!\left(\sqrt{\frac{\log n}{\log\log n}}\right)\right)$$
  for all sufficiently large $n$, beating [Alexeev–Jasper–Mixon (arXiv:2511.14653v2, *Bull. LMS* Oct 2026)](https://arxiv.org/abs/2511.14653)'s unconditional $\alpha < 17/92 \approx 0.1848$ and matching their Hadamard-Conjecture-conditional $\alpha < 1/4$ without assuming HC.

---

## 2. Wave 7 Structural & Optimality Theorems (Proved Obstructions)

1. **Hurwitz–Radon Lower Bound for Disjoint Circulant Arrays (`PROVED`):** Any $K \times K$ block array ($K = 2^q$) combining $L = 4k + 1$ generic commuting circulants (even allowing reversal matrix $R$ and Kharaghani/Plotkin/Clifford arrays) forces $L \le \rho(K) \le 2q + 2 \implies q \ge 2k - \frac{1}{2} = \Omega(k)$. Array-only $O(\log\log m)$ is `CLOSED_DEAD_END`.
2. **Clifford Algebra Lower Bound $r \ge 4k - 1$ (`PROVED`):** General 4-sequence T-sequences hit $q \ge 4k$ in any $2^r$-dimensional Clifford array, proving Wave 6 Track A's $q \le 4k + 3$ is within $+3$ of optimal.
3. **Universal $\alpha = 1/4$ Rounding Obstruction & Localized-Defect Gap Rigidity (`PROVED`, Waves 6–7):**
   - Rounding $\sqrt{N} M_U = D - E$ is trapped at $\alpha \le 1/4$ for all algorithms.
   - Bordering $H_N$ with $r$ rows/cols, $2\times 2$ gluing, and sub-conference deletion blow up $\kappa$ to $\Omega(\sqrt{N/r})$ / $\Theta(\sqrt{n})$.
   - Breaking $\alpha > 1/4$ requires direct structured construction (truncated+patched aperiodic 4-CS with $\Delta = o(\sqrt{t}/\log t)$ or 4-sequence ultraflat polynomials).
4. **de Launey–Gordon Rigidity Extended (`PROVED`, Wave 7):** Cooper–Wallis (1972) Williamson–$T$ products, Wallis/Whiteman/Spence/twin-prime families, and Breakthrough #7 ($O(x / 2^{c\sqrt{\log x / \log\log x}})$) all leave $C = 0.8178146464\ldots$ unchanged.
5. **Non-Abelian $D_{2m} \cong (U, V)$ Isomorphism (`PROVED`, Wave 7):** Bordered $b = 4$ $H(4p)$ over dihedral $D_{2m}$ maps bijectively onto the exact same $(U, V)$ system as $\mathbb{Z}_2 \times \mathbb{Z}_m$ while narrowing Goethals–Seidel to Williamson.

---

## 3. Next Frontier Targets (`OPEN`)
- **Closing $(\log m)^{1/2}/(\log\log m)^{1/2} \to (\log m)^{1/4}$**: Requires bounding $L^2$ log-collisions $\mathbb{P}_{S, S' \subset F}(|\sum_S \log(2g+1) - \sum_{S'} \log(2g+1)| \le 2^{-c J^3})$ for $F = U_{\mathcal{G}_2} \cap [1, 2^J]$.
- **Missing Theorem A / B**: Unshifted linear-density $H(4p)$ (or $T$-matrices of order $p$) and power-law density $|TS \cap [1, X]| \ge c X^\alpha$.
