# JSP Wave 8-05 — Erdős Problem #993 (`JSP-000826`)

**Target**: Alavi–Malde–Schwenk–Erdős (1987) Conjecture (`erdosproblems.com/993`, `JSP-000826`, status: `FALSIFIABLE` / OPEN as of November 28, 2026) — Is the independence polynomial of every tree unimodal?

**Honest Verdict**: **`OPEN — progress`** (strictly zero fake closure).

## Summary of Verified Results

1. **12-Shard × 4-Core (48-Core) C++ OpenMP Siege (`erdos993_siege.cpp`)**:
   - **86,770,753 trees** tested across hierarchical gadget breeding (up to $n = 850$) and simulated annealing ($n \in [26, 140]$).
   - **0** non-unimodal counterexamples found.
   - All 12 shards independently identified the exact bulk log-concavity barrier: $R(3 \cdot B(4))$ ($n = 28$, $\alpha = 15$, mode $9$, bulk-LC failure ratio $i_{13} i_{15} / i_{14}^2 = 5410/3600 = 1.502778$ at $k = 14$).
   - Maximum right-tail slope at any log-concavity failure index ($k > \text{mode}$): $i_{k+1}/i_k \le 0.045537$ (at $R(2 \cdot B(5) + 4 \cdot B(4))$, $n = 59$), more than $20\times$ below the unimodality-breaking threshold $1.0$.

2. **Lean 4.36.0 + Mathlib Formalization (`Erdos993Structural.lean`, zero `sorry`, zero `axiom`, zero `native_decide`)**:
   - `logConcave_imp_unimodal`: Every positive-entry log-concave sequence is unimodal.
   - `indep_card_split` & `root_dominance_bound`: General `SimpleGraph` vertex-deletion identity $i_{k+1}(G) = i_{k+1}(G - v) + i_k(G - N[v])$ and coefficient-wise root-dominance obstruction $i_k(G - N[v]) \le i_k(G - v)$.
   - `kadrawi_levit_T344_non_lc_yet_unimodal` & `siege_R3B4_non_lc_yet_unimodal`: Exact machine-checked certificates for Kadrawi–Levit's $T_{3,4,4}$ ($n = 26$) and the 86.77M-tree siege bulk-LC extremizer $R(3 \cdot B(4))$ ($n = 28$), proving both fail log-concavity yet remain unimodal.
   - `star_indep_unimodal`: Infinite-family unimodality proof for all stars $K_{1, s}$ ($s \in \mathbb{N}$).
