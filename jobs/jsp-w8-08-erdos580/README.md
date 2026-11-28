# JSP W8-08: Erdős Problem #580 (`JSP-000470`) — Structural Embedding Theorems in Lean 4

- **Target**: Erdős Problem #580 / `JSP-000470` (Loebl–Komlós–Sós `(n/2-n/2-n/2)` conjecture, literal vertex formulation).
- **Verdict (Nov 28, 2026)**: `OPEN — progress` (full conjecture remains open for `20 <= n < n_0(Zhao)`).
- **Formalized Results (`Erdos580Structural.lean`)**:
  1. `edge_minimal_host_reduction`: reduces any Loebl host to an exact `m`-set `L`, independent complement `S = V \ L`, and preserved degree `≥ m` on `L`.
  2. `bipartite_embeds_in_complete_biclique`: embeds any bipartite graph on `A ⊔ B` into `K_{|A|, |B|}`.
  3. `independent_L_embeds_all_bipartite`: independent `L` forces `K_{m,m} ⊆ G`, embedding all bipartite graphs on `≤ m` vertices.
  4. `delta_le_one_bipartite_averaging`: for all `m ≥ 1`, if `Δ(G[L]) ≤ 1`, subset-averaging over `S.powersetCard |B|` yields a complete biclique `K_{|A|, |B|} ⊆ G` embedding every bipartite graph on `≤ m` vertices.
  5. `core_in_L_leaf_completion`: any leaf extension of a core embedded in `L` extends greedily to all `≤ m` vertices.
  6. `loebl_high_delta_star_core`: `Δ(G[L]) ≥ r` embeds every star-core (`|core| ≤ r + 1`) tree on `≤ m` vertices.
  7. `loebl_core_le_three_closure`: unconditional closure for all `m ≥ 1` of every bipartite graph on `≤ m` vertices with star-core of size `≤ 3` (all stars, double stars, and 3-center trees; 100% of trees for `n ≤ 10`, 17/106 at `n = 20`, 21/235 at `n = 22`).
