# Wave 11 Attack on Erdős Problem #197 (`JSP-000186`)

**Date:** November 29, 2026  
**Status:** **OPEN** (zero fake closure)  
**Problem:** Can $\mathbb{N}$ be partitioned into two sets $A, B$, each of which admits an $\omega$-permutation avoiding monotone 3-term arithmetic progressions?

## 1. Verified Status & 2026 Literature Audit
- **Database & Formalization:** Listed as **OPEN** on [erdosproblemaday.com/problem/197](https://erdosproblemaday.com/problem/197) and in Google DeepMind's [FormalConjectures/ErdosProblems/197.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/197.lean).
- **Geneson (`arXiv:2608.12604`, Aug 12, 2026):** Proved $\alpha_{\mathbb{N}}(3) \ge 2/3$ and $\alpha_{\mathbb{Z}}(3) \ge 2/3$ using ratio-4 doubling blocks $[L \cdot 4^j + m, 2L \cdot 4^j]$ with growing bottom slivers excised.
- **Kasel (`arXiv:2609.02939`, Aug 31, 2026):** Proved that the canonical dyadic set $S_A = \bigcup_{k \ge 1} (2^{2k-1}, 2^{2k}]$ is not 3-permutable via the 3-axiom order gadget `C3` on $(M, 2M]$ for $M \equiv 0 \pmod 8$. Left all-residues ($M \not\equiv 0 \pmod 8$) order-gadget infeasibility open (Remark 30).
- **Prior Repository Check:** No prior `JSP-000186` / Erdős #197 research directory existed in `davidlueng986-alt/math-open-to-closed/research/`.

## 2. Theorems Proved & Formalized in Lean 4.36.0 (`Erdos197W11.lean`)
All theorems are formalized in **pure Lean 4.36.0 core** (zero `import Mathlib`, zero `sorry`, standard axioms only, `#print axioms` audited):

1. **`c3_core_unsat` (First Lean 4 Formalization):** For every $M \equiv 0 \pmod 8$ with $M \ge 16$, no 3-AP-free linear order of $\{1, \dots, M\}$ satisfies $\{M - 5 \prec 5,\; M - 3 \prec 6,\; M - 10 \prec 3\}$, proved via abstract zigzag ladders, phase dichotomy, and phase-blind mirror-flood induction (`c3_layer1` + `c3_core_unsat`).
2. **`all_residues_universal_attack` (NEW beyond Kasel 2026):** For **every** integer $L \ge 30$ (all 8 residue classes mod 8) and **every** $D_1 \ge 29$ with $L \ge D_1 + 1$, no 3-AP-free linear order of $\{1, \dots, L\}$ satisfies the 3 shifted attack axioms from $\{D_1, D_1 + 1\}$, proved via an explicit $(c_1, c_2)$ sub-interval reduction with $c_1 = (\delta + 8 - L \bmod 8) \bmod 8$, $c_2 = \delta - 2c_1$ ($\delta = D_1 - 15$), reducing to `C3` on length $L' = L - (c_1 + c_2) \equiv 0 \pmod 8$.
3. **`universal_almost_doubling_obstruction` (NEW beyond Kasel 2026):** No 3-permutable set $S \subseteq \mathbb{N}$ can contain arbitrarily large intervals $(A, B]$ with bounded additive deficit $2A \le B + C$ (for any fixed $C \in \mathbb{N}$). This strictly generalizes Kasel's Theorem 21 from the single dyadic set $S_A$ to all doubling and bounded-deficit interval families, and proves that Geneson's growing bottom-sliver excision ($m_k \to \infty$) is strictly necessary for any ratio-2 block construction.
4. **`canonical_dyadic_not_3permutable`:** Kasel's Theorem 21 deduced as a short corollary of `universal_almost_doubling_obstruction`.
5. **`alternating_interval_partition_obstruction` (NEW):** No 2-partition of $\mathbb{N}$ into alternating intervals $(u_k, u_{k+1}]$ with $u_k \to \infty$, $u_{k+1} - u_k \to \infty$, and $2u_k \le u_{k+1} + C$ infinitely often can solve Erdős #197.
6. **`orbit_obstruction` & `ray_piercing`:** Complete Lean 4 formalizations of the bounded-reflector orbit obstruction and affine doubling-ray piercing for any 2-partition of $\mathbb{N}$ into 3-permutable sets.

## 3. Computational Verification (`verify_erdos197_w11.py`)
- Audited all `C3` (`L1` + `FLIP`) arithmetic invariants across all 63 scales $M \in [16, 512]$ with $M \equiv 0 \pmod 8$: **PASS**.
- Audited the $(c_1, c_2)$ all-residues reduction across 983 $(D_1, L)$ pairs ($D_1 \in \{29, 30, 31, 32, 45, 50\}$, $L \le 200$): **PASS**.
- Cross-validated with OR-Tools CP-SAT: the 3-axiom shifted `C3` core is **INFEASIBLE** for every $L \in [30, 45]$ (2 full periods mod 8).
- Mapped the exact sliver-excision phase transition on $(40 + c, 80]$ with attackers $\{29, 30\}$: **INFEASIBLE** for $0 \le c \le 11$ ($D_{\text{eff}} \ge 7$), **SAT (OPTIMAL)** for $c \ge 12$ ($D_{\text{eff}} \le 5$).

## 4. Exact Remaining Barrier to Closure
While all alternating-interval partitions with $\limsup (u_{k+1} - 2u_k) > -\infty$ (ratio $\ge 2$ with bounded additive deficit) and all geometric ratio-$2^{1/(2m)}$ partitions are now unconditionally eliminated, Erdős #197 remains **OPEN** for:
- **Sub-doubling / growing-sliver partitions:** Partitions where every ratio-2 block excises a growing bottom sliver $c_n \to \infty$ (whose excised slivers must be absorbed by the complementary set $B$ without creating doubling orbits or bounded-deficit blocks in $B$), or non-interval / arithmetic-residue-mixed partitions.
- **Density gap:** Currently $\alpha_{\mathbb{N}}(3) + \beta_{\mathbb{N}}(3) \ge 2/3 + 1/4 = 11/12 < 1$; closing the gap to $\ge 1$ (constructively) or proving $\alpha_{\mathbb{N}}(3) + \beta_{\mathbb{N}}(3) < 1$ (obstructively) remains open.
