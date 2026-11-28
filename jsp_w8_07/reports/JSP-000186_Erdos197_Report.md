# JSP-000186 / Erdős Problem #197 — Structural Obstructions & Run-Length Spectrum Equivalence

- **Date**: 2026-11-28
- **Target**: `JSP-000186` / Erdős Problem #197 (`https://erdosproblemaday.com/problem/197`)
- **Verdict**: **OPEN — progress** (strictly honest; full 2-set problem remains open)
- **Lean 4 Formalization**: `jsp_w8_07/lean/Erdos197Obstructions.lean` (pure Lean 4, zero `sorry`, standard axioms only)

## Problem Statement
Can $\mathbb{N}$ be partitioned into two sets $A \sqcup B = \mathbb{N}$ such that both $A$ and $B$ can be permuted (in order type $\omega$) to avoid monotone 3-term arithmetic progressions?

## Verified Theorems (Lean 4 Kernel-Checked)
1. **Doubling-Orbit Obstruction** (`doubling_orbit_obstruction`, `eventually_doubling_orbit_obstruction`): If $A$ admits a permutation avoiding strictly increasing 3-APs, then for no $x \in A, d > 0, K \in \mathbb{N}$ can $\{x + 2^k d : k \ge K\} \subseteq A$.
2. **No Infinite AP & No Eventually Periodic 2-Partition** (`no_infinite_ap`, `degs_nat_not_admissible`, `no_periodic_two_partition`): Re-proves Davis–Entringer–Graham–Simmons (1977) for $\mathbb{N}$ and rules out every eventually periodic 2-partition of $\mathbb{N}$.
3. **Multi-Anchor Block-Syndetic Obstruction** (`block_syndetic_obstruction`): For every $G \ge 1$, if $A$ contains a contiguous block $\{x, \dots, x+G-1\}$ AND is eventually $G$-syndetic, then $A$ is not admissibly permutable.
4. **Four-Way Run-Length Spectrum Equivalence** (`run_length_four_way_equiv`): In any valid solution $(A, B)$ to Erdős #197, for every $G \ge 1$,
   $$\operatorname{HasBlock}(A, G) \iff \operatorname{HasBlock}(B, G) \iff \operatorname{HasInfBlocks}(A, G) \iff \operatorname{HasInfBlocks}(B, G).$$
   In particular, both $A$ and $B$ must contain infinitely many adjacent pairs $\{x, x+1\}$ (`both_sides_infinitely_many_adjacent_pairs`), and either both sides have unbounded run lengths or both share the exact same finite maximum run length $L \ge 2$ attained infinitely often.
5. **Thue–Morse Partition Impossibility** (`thue_morse_not_admissible`): Even the canonical aperiodic $L = 2$ partition (Thue–Morse) fails Erdős #197 via the doubling orbit $\{0, 3 \cdot 2^k\}$.
6. **Positive Benchmark** (`bitRev_no_3ap`): Every finite dyadic interval $\{0, \dots, 2^m - 1\}$ admits a monotone-3-AP-free ordering via bit-reversal, confirming faithfulness of the `HasMonotone3AP` definition.
