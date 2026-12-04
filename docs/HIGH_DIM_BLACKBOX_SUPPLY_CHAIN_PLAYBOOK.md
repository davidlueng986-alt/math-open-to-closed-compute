# High-Dimensional Black-Box Lifting & Supply-Chain Meta-Refutation Playbook

A reusable research methodology extracted from Waves 1–14 of the Hadamard Matrix Conjecture audit (`46/46` pure Lean 4.36.0 core theorems) and stress-tested across **JC2 (2D Jacobian Conjecture)**, the **ABC Conjecture**, and the **Strong Goldbach Conjecture**.

## 1. Core Architecture: Two Orthogonal Attack Axes

### Axis A: High-Dimensional Black-Box Lifting
Embed a discrete or low-dimensional conjecture into a higher-dimensional continuous, algebraic, or geometric ambient space $\mathcal{M}$ where global invariants, symmetries, or optimization landscapes become accessible:

1. **Continuous Manifold / Norm Lifting**: Embed discrete solutions as global extrema of a smooth functional on a compact manifold (e.g., Hadamard $\hookrightarrow O(N)$ via $K_N = \max \|U\|_1$ or $E(U) = \|U\|_4^4 - 1$; polynomial automorphisms $\hookrightarrow$ high-dimensional Drużkowski cubic-linear maps $x + (Ax)^3$).
2. **Symmetry-Selective Submanifold Lifting**: When $\mathcal{M}$ is blind to the conjecture's key arithmetic condition, lift into a structured subgroup that *only exists* under that arithmetic condition (e.g., Quaternionic Symplectic Group $Sp(t) \subset O(4t)$ exists iff $4 \mid N$; Bott-periodic Clifford algebras $Cl_{0,k}$).
3. **Polytope & Semidefinite (SOS / Lasserre) Lifting**: Lift existence to membership in a high-dimensional projection (e.g., Birkhoff barycenter $J_N/N \in \mathcal{OS}_N$ orthostochastic sheet; real Positivstellensatz / SOS refutation degree $d_{\mathrm{SOS}}$).
4. **Lattice, Spectral, & Modular Lifting**: Map discrete objects to unimodular lattices / Siegel theta series, Toeplitz/Hankel prime-convolution operators, or Frey–Hellegouarch elliptic curves.

### Axis B: Bidirectional Supply-Chain / Recursive Meta-Refutation ("套娃反證鏈")
Treat a **refutation itself as a mathematical proposition** and build contrapositive implication chains in **both** directions:

- **Forward Supply Chain (Proof of $\mathcal{C}$ by Contradiction)**:
  $$\neg \mathcal{C} \implies P_1 \implies P_2 \implies \dots \implies P_k \implies \bot$$
  AND-architecture: every link $P_i$ is a necessary condition forced by a minimal counterexample. Refuting **any single node** collapses the entire chain backward and closes $\mathcal{C}$.
- **Reverse Supply Chain (Non-Constructive Disproof Check, Mertens-style)**:
  $$\mathcal{C} \implies Q_1 \implies Q_2 \implies \dots \implies \bot$$
  Useful when truth is genuinely uncertain (e.g., high-dim Jacobian Conjecture $\implies$ Dixmier Conjecture $\implies$ Weyl-algebra rigidity).
- **2nd-Order Meta-Refutation ($R_{\mathcal{P}}$ Pruning Filter)**: Let $R_{\mathcal{P}}(x)$ be *"there exists a refutation of $x$ in proof system $\mathcal{P}$"*. Proving $\neg R_{\mathcal{P}}$ rigorously prunes weak proof systems—while respecting the **Implication Reversal Law** ($P_A \preceq P_B \implies (\neg R_{P_B} \implies \neg R_{P_A})$, never upward without rounding).

## 2. Mandatory Guardrails (Anti-Drift & Control-System Pruning)

Every high-dimensional lift or supply-chain link MUST pass three gates:

1. **Control-System Sanity Test (Zero-Tolerance Pruning Gate)**:
   - **Hadamard**: $N = 4t$ (target) vs. $N = 4t+2$ (false control).
   - **JC2**: Characteristic $0$ (target) vs. Characteristic $p > 0$ (false control $x + x^p$).
   - **ABC**: $\mathbb{Z}$ (target) vs. $\mathbb{C}[t]$ (true control: Mason–Stothers via Wronskian) vs. $\mathbb{F}_p[t]$ (false control: inseparable Frobenius $t^{p^k} + 1 = (t+1)^{p^k}$).
   - **Strong Goldbach**: $\mathbb{Z}$ (target) vs. $\mathbb{F}_q[t]$ (true control: Sawin–Shusterman via char-$p$ derivative $\mu \to \chi_2$) vs. Selberg Parity-Twisted Sieve Model $a_n^{\text{even}} = (1 + \lambda(n))\mathbf{1}_{2N-n \in \mathbb{P}}$ (false control).
2. **Non-Isomorphic Weapon Swap (Wall-Reduction Test)**: Discard pure equivalences (`X <-> C`) that merely translate the same obstruction into new notation.
3. **Zero-Float Exact Verification & Honest-Failure Tagging**: Use exact integer, rational (`Fraction`), or symbolic (`SymPy`) arithmetic and tag every claim (`VERIFIED_WORLD_RECORD`, `PROVED`, `PUBLISHED`, `CHECKED`, `PARTIAL`, `REFUTED`, `OPEN`).

## 3. Verified Cross-Problem Wall Map (Waves 1–14)

| Conjecture | High-Dim / Supply-Chain Frontier | Control-Test Diagnosis | Single Highest-Leverage Open Bottleneck |
| :--- | :--- | :--- | :--- |
| **Hadamard** | $q(m) \le \sqrt{2\log_2 m}$ (B#13); $H(140) \in Sp(35)$ via 1 circ + 3 back-circ; $U_{12}$ infinite spurious family | $4t+2$ kills continuous $K_N$, low-deg SOS ($d < N$), and unrestricted Siegel–Weil; $Sp(t)$ & $\alpha_2^{\text{odd}}$ pass | Global $\{\pm 1\}$ integrality coupling at $k \ge 4t - 7$ rows or SOS degree $d = \Theta(N)$; Missing Theorem A/B for $H(4p)$ |
| **JC2** | Drużkowski cubic-linear $x + (Ax)^3$; $\gcd(m,n) \ge 16$, $\deg > 100$ | $\gcd > 1$ & nilpotency break in char $p$ (PASS); formal power-series inversion survives char $p$ (FAIL) | Drużkowski boundary $N = 9, 10$ ($\operatorname{rank} = 5, \operatorname{corank} = 4$) and 2D $\gcd = 16$ dicritical divisors |
| **ABC** | Frey–Hellegouarch $E_{a,b} \to$ Szpiro / modular degree $\deg(\phi: X_0(N_E) \to E)$ | Mason–Stothers holds in $\mathbb{C}[t]$, fails in $\mathbb{F}_p[t]$ ($W \equiv 0$) | Polynomial bound on $\deg(\phi)$ in $N_E$ combining Archimedean place $\infty$ + Arakelov/modularity |
| **Strong Goldbach** | Circle-method minor arcs; minimal $2N_0 > 4\times 10^{18}$ ($E(X) < X^{0.72}$, $2^a p_{\text{big}}$ extremal) | GRH hits $L^2$ Parseval floor ($\log 2N$); EH/GEH & pure sieves fail Selberg Parity Barrier; $\mathbb{F}_q[t]$ succeeds via char-$p$ derivative | Parity-breaking shifted-prime bilinear cancellation $\sum_{p < 2N} \lambda(2N-p) = o(\pi(2N))$ or signed minor-arc cancellation $> \log(2N)$ |
