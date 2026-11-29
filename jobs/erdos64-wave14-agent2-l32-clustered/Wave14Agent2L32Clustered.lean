import Wave13Agent5ClusterClosure

/-!
# Wave 14 Agent 2 (`wave14_agent2`): `L = 32` (`T_16^2`) Clustered Non-Expanders,
# Control-System Sanity Test, Universal Cut-Leakage Wall, and Unbounded-`n` Girth-15 Closure

Builds directly on `Wave13Agent5ClusterClosure.lean` (commit `ca6820120e831176e61bd56eebae954227999422`):
1.  `bipartite_no_pow3_cycle`: Control-system sanity test — every bipartite graph is `{3^k}`-free.
2.  `bipartite_taillessCount_pow3_eq_zero`: Every bipartite graph has `Tr(B^{3^k}) = 0` for all `k ≥ 1`.
3.  `clusterRayleighLB_neg_of_m_ge_41_at_h20`: Universal Cut-Leakage Wall — at `h = 1/20`,
    `clusterRayleighLB G 3 m S < 0` for all `m ≥ 41` (`L = 2m ≥ 82`).
4.  `clusterRayleighLB_neg_of_pow2_ge_128_at_h20`: Corollary for all powers of two `L = 2^k ≥ 128`.
5.  `unbounded_n_cluster_tailless32_ge_param`: Universal unbounded-`n` `L = 32` (`T_16^2`) cluster floor.
6.  `unbounded_n_cluster_tailless32_ge_18276867n`: At `|S_i| ≤ 84, h ≤ 1/20`, `18276867 * n ≤ Tr(B^32)`.
7.  `nbWalks_eight_card_le_one_of_girth15_noC16`: Exact 8-walk uniqueness in `{C_3..C_14, C_16}`-free graphs.
8.  `taillessCount_sixteen_eq_zero_of_girth15_noC16`: `Tr(B^16) = 0` in `{C_3..C_14, C_16}`-free graphs.
9.  `simpleCycleWalkCount15_le_384n_of_girth15_noC16`: Global `C_15`-density ceiling `W_15 ≤ 384 * n`.
10. `nonSimpleTaillessCount32_le_16384_W15_of_girth15_noC16`: `D_32 ≤ 16384 * W_15` at `g ≥ 15, N_16 = 0`.
11. `nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16`: Global ceiling `D_32 ≤ 6291456 * n`.
12. `cubic_girth15_le_668_hasPower`: Unconditional closed `g ≥ 15` closure up to `n ≤ 668`
    (first non-vacuous girth-15 range above Moore bound `382`, covering smallest known `n = 620`).
13. `unbounded_n_girth15_clustered_le_240_hasPower`: Unconditional unbounded-`n` clustered `g ≥ 15`
    closure for `|S_i| ≤ 240, h ≤ 1/20` (nearly 3× beyond `L = 16`'s `|S_i| ≤ 82`).
-/

set_option maxHeartbeats 1600000

namespace E64Wave14Agent2
open SimpleGraph Erdos64Closure E64NonBacktrackingGirth E64Wave5Agent6 E64Wave11Agent4 E64Wave12Agent4 E64Wave13Agent5 Matrix
open scoped Sym2

section ControlSystemSanity

variable {V : Type*} {G : SimpleGraph V}

private theorem pow3_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem walk_color_parity (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) :
    ∀ {u v : V} (w : G.Walk u v), c v = xor (c u) (decide (w.length % 2 = 1))
  | _, _, .nil => by simp
  | u, v, .cons (v := x) h rest => by
      have ih := walk_color_parity c hc rest
      have hux : c x = !c u := by
        have hne := hc u x h
        cases hcu : c u <;> cases hcx : c x <;> simp_all
      rw [ih, hux, Walk.length_cons]
      cases hcu : c u <;> cases hmod : (rest.length % 2 == 1) <;>
        simp_all [Nat.add_mod]

private theorem bipartite_closed_walk_even (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v)
    {v : V} (w : G.Walk v v) : w.length % 2 = 0 := by
  have h := walk_color_parity c hc w
  by_contra hne
  have h1 : w.length % 2 = 1 := by omega
  rw [h1] at h
  cases hcv : c v <;> simp_all

/-- **Theorem 1 (`bipartite_no_pow3_cycle`)**:
**Control-System Sanity Test (Part 1)**: Every bipartite graph (witnessed by a proper 2-coloring)
has `NoCycleLen G (3 ^ k)` for all `k : ℕ`, proving `{3^k}`-freeness holds trivially on arbitrary
unbounded-order bipartite cubic graphs. -/
theorem bipartite_no_pow3_cycle (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v)
    (k : ℕ) : NoCycleLen G (3 ^ k) := by
  intro v p _ hlen
  have hev := bipartite_closed_walk_even c hc p
  have hodd := pow3_mod_two k
  omega

/-- **Theorem 2 (`bipartite_taillessCount_pow3_eq_zero`)**:
**Control-System Sanity Test (Part 2)**: Every finite bipartite graph has `taillessCount G (3 ^ k) = 0`
for all `k : ℕ`, showing that odd-power trace counts vanish identically on bipartite cubic graphs
whereas even powers (`L = 32 = 2 * 16`) carry strictly positive squared-Chebyshev trace mass. -/
theorem bipartite_taillessCount_pow3_eq_zero [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (k : ℕ) :
    taillessCount G (3 ^ k) = 0 := by
  classical
  unfold taillessCount
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hp
  have hev := bipartite_closed_walk_even c hc p
  have hodd := pow3_mod_two k
  omega

end ControlSystemSanity

section CutLeakageWallAndL32Floor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 3 (`clusterRayleighLB_neg_of_m_ge_41_at_h20`)**:
**Universal Cut-Leakage Wall**: At edge-expansion `h(S) ≥ 1/20` (`S.card ≤ 20 * edgeCut G S`),
for EVERY `m ≥ 41` (`L = 2m ≥ 82`), the Chebyshev cluster Rayleigh lower bound
`clusterRayleighLB G 3 m S` is STRICTLY NEGATIVE. -/
theorem clusterRayleighLB_neg_of_m_ge_41_at_h20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hne : S.Nonempty) (hexp : S.card ≤ 20 * edgeCut G S)
    (m : ℕ) (hm : 41 ≤ m) :
    clusterRayleighLB G 3 m S < 0 := by
  unfold clusterRayleighLB
  have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hratio : (1 : ℚ) / 20 ≤ (edgeCut G S : ℚ) / (S.card : ℚ) := by
    rw [le_div_iff₀ hpos]
    have hcast : (S.card : ℚ) ≤ (20 : ℚ) * (edgeCut G S : ℚ) := by exact_mod_cast hexp
    linarith
  have hm1 : 1 ≤ m := by omega
  have hpow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
    ring
  have hpow_ge : (21 : ℚ) ≤ (2 : ℚ) ^ (m - 1) := by
    have h40 : (21 : ℚ) ≤ (2 : ℚ) ^ (40 : ℕ) := by norm_num
    have hmono : (2 : ℚ) ^ (40 : ℕ) ≤ (2 : ℚ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h40 hmono
  have hmul : (m : ℚ) * (2 : ℚ) ^ (m - 1) * ((1 : ℚ) / 20) ≤
      (m : ℚ) * (2 : ℚ) ^ (m - 1) * ((edgeCut G S : ℚ) / (S.card : ℚ)) := by
    apply mul_le_mul_of_nonneg_left hratio
    positivity
  have hm_q : (41 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h3sub : ((3 - 1 : ℕ) : ℚ) = 2 := by norm_num
  rw [h3sub, hpow]
  nlinarith

/-- **Theorem 4 (`clusterRayleighLB_neg_of_pow2_ge_128_at_h20`)**:
**Cut-Leakage Wall for All Powers of Two `L = 2^k ≥ 128`**: At `h(S) ≥ 1/20`,
no Chebyshev doubling step `L = 2^k ≥ 128` (`m = 2^(k-1) ≥ 64`) can yield a positive
cluster Rayleigh lower bound. -/
theorem clusterRayleighLB_neg_of_pow2_ge_128_at_h20 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hne : S.Nonempty) (hexp : S.card ≤ 20 * edgeCut G S)
    (k : ℕ) (hk : 7 ≤ k) :
    clusterRayleighLB G 3 (2 ^ (k - 1)) S < 0 := by
  refine clusterRayleighLB_neg_of_m_ge_41_at_h20 G S hne hexp (2 ^ (k - 1)) ?_
  have h1 : 2 ^ 6 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Theorem 5 (`unbounded_n_cluster_tailless32_ge_param`)**:
**Universal Unbounded-`n` `L = 32` (`T_16^2`) Cluster Trace Floor**:
In ANY cubic graph `G` of arbitrary unbounded order `n > 0` partitioned into disjoint clusters
`S_i` with `|S_i| ≤ M` and `h(S_i) ≤ 1/20`, if `(131071 + c) * M ≤ (196613 / 5)^2`, then
`c * n ≤ taillessCount G 32`. Holds unconditionally without assuming `Tr(B^16) = 0`. -/
theorem unbounded_n_cluster_tailless32_ge_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (M c : ℕ) (hM : 0 < M)
    (hconst : ((131071 + c : ℕ) : ℚ) * (M : ℚ) ≤ ((196613 : ℚ) / 5) ^ 2)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ M)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    c * Fintype.card V ≤ taillessCount G 32 := by
  have hq_lb : ∀ i : ι, (196613 : ℚ) / 5 ≤ clusterRayleighLB G 3 16 (S i) := by
    intro i
    unfold clusterRayleighLB
    have hpos : (0 : ℚ) < ((S i).card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne i))
    have hratio : (edgeCut G (S i) : ℚ) / ((S i).card : ℚ) ≤ 1 / 20 := by
      rw [div_le_iff₀ hpos]
      have hcast : (20 : ℚ) * (edgeCut G (S i) : ℚ) ≤ ((S i).card : ℚ) := by exact_mod_cast hexp i
      linarith
    norm_num; linarith
  have hbes := symm_disjoint_clusters_sq_trace_sharp (chebMat G 3 16) (chebMat_symm G 3 16) hn S hdisj hne
  have hsq_ge : ∑ i : ι, (clusterRayleighLB G 3 16 (S i)) ^ 2 ≤
      ∑ i : ι, (clusterQuad (chebMat G 3 16) (S i)) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have hle := clusterRayleighLB_le_clusterQuad G (d := 3) (by decide) hreg (L := 16) (by decide) (hne i)
      have hi := hq_lb i; nlinarith
  have hsum_card : (∑ i : ι, ((S i).card : ℚ)) = (Fintype.card V : ℚ) := by exact_mod_cast hcover
  have hrc : (Fintype.card V : ℚ) ≤ (M : ℚ) * (Fintype.card ι : ℚ) := by
    calc (Fintype.card V : ℚ) = ∑ i : ι, ((S i).card : ℚ) := hsum_card.symm
      _ ≤ ∑ _i : ι, (M : ℚ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hsize i
      _ = (M : ℚ) * (Fintype.card ι : ℚ) := by simp [Finset.sum_const, mul_comm]
  have hsum_sq : (Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2 ≤
      ∑ i : ι, (clusterRayleighLB G 3 16 (S i)) ^ 2 := by
    calc (Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2
        = ∑ _i : ι, ((196613 : ℚ) / 5) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, (clusterRayleighLB G 3 16 (S i)) ^ 2 :=
          Finset.sum_le_sum fun i _ => by have hi := hq_lb i; nlinarith
  have htr_id := taillessCount_eq_chebMat_trace G (d := 3) (by decide) hreg 16 (by decide)
  rw [chebMat_double G 3 16, Matrix.trace_sub, Matrix.trace_smul] at htr_id
  simp only [Matrix.trace_one, smul_eq_mul] at htr_id
  norm_num at htr_id
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hsq_nn : 0 ≤ (Matrix.trace (chebMat G 3 16) - ∑ i : ι, clusterQuad (chebMat G 3 16) (S i)) ^ 2 :=
    sq_nonneg _
  have htr_sq_ge : (Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2 ≤
      Matrix.trace (chebMat G 3 16 * chebMat G 3 16) := by
    have hmul_n : (Fintype.card V : ℚ) * ((Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2) ≤
        (Fintype.card V : ℚ) * Matrix.trace (chebMat G 3 16 * chebMat G 3 16) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul_n hn_pos
  have htr_lin : ((131071 + c : ℕ) : ℚ) * (Fintype.card V : ℚ) ≤
      Matrix.trace (chebMat G 3 16 * chebMat G 3 16) := by
    have hι_ge : (Fintype.card V : ℚ) / (M : ℚ) ≤ (Fintype.card ι : ℚ) := by
      rw [div_le_iff₀ hM_pos]; linarith
    have h1 : ((131071 + c : ℕ) : ℚ) * (Fintype.card V : ℚ) ≤
        ((Fintype.card V : ℚ) / (M : ℚ)) * ((196613 : ℚ) / 5) ^ 2 := by
      have hmul_v := mul_le_mul_of_nonneg_left hconst (div_nonneg hn_pos.le hM_pos.le)
      have hL : (Fintype.card V : ℚ) / (M : ℚ) * (((131071 + c : ℕ) : ℚ) * (M : ℚ)) =
          ((131071 + c : ℕ) : ℚ) * (Fintype.card V : ℚ) := by field_simp
      rw [hL] at hmul_v
      exact hmul_v
    nlinarith
  have hqc : (c : ℚ) * (Fintype.card V : ℚ) ≤ (taillessCount G 32 : ℚ) := by
    push_cast at htr_lin
    linarith
  exact_mod_cast hqc

/-- **Theorem 6 (`unbounded_n_cluster_tailless32_ge_18276867n`)**:
Explicit `L = 32` cluster trace floor at `|S_i| ≤ 84, h(S_i) ≤ 1/20`:
`18276867 * n ≤ taillessCount G 32` (5 orders of magnitude above `L = 16`'s `5 * n`). -/
theorem unbounded_n_cluster_tailless32_ge_18276867n {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ 84)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    18276867 * Fintype.card V ≤ taillessCount G 32 :=
  unbounded_n_cluster_tailless32_ge_param G hreg hn 84 18276867 (by decide) (by norm_num)
    S hdisj hne hcover hsize hexp

end CutLeakageWallAndL32Floor

section RotationHelpers

variable {V : Type*}

private theorem rot1_injective_w14 {G : SimpleGraph V} : Function.Injective (rot1 (G := G)) := by
  rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ heq
  cases p₁ with
  | nil =>
      cases p₂ with
      | nil => simpa [rot1] using heq
      | cons _ _ =>
          have hl := congrArg (fun z : (v : V) × G.Walk v v => z.2.length) heq
          simp [rot1] at hl
  | cons _ r₁ =>
      cases p₂ with
      | nil =>
          have hl := congrArg (fun z : (v : V) × G.Walk v v => z.2.length) heq
          simp [rot1] at hl
      | cons _ r₂ =>
          simp only [rot1, Sigma.mk.inj_iff] at heq
          rcases heq with ⟨rfl, hwalk⟩
          have hrev := congrArg Walk.reverse (eq_of_heq hwalk)
          simp only [Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append,
            Walk.cons_append, Walk.cons.injEq] at hrev
          rcases hrev with ⟨rfl, hrev_eq⟩
          have hr_eq : r₁ = r₂ := by
            have := congrArg Walk.reverse (eq_of_heq hrev_eq); simpa using this
          subst hr_eq; rfl

private theorem rot1_iterate_append_w14 {G : SimpleGraph V} :
    ∀ {u x : V} (a : G.Walk u x) (b : G.Walk x u),
      (rot1 (G := G))^[a.length] ⟨u, a.append b⟩ = ⟨x, b.append a⟩
  | _, _, .nil, b => by simp
  | _, _, .cons h rest, b => by
      simp only [Walk.length_cons, Walk.cons_append]
      rw [Function.iterate_succ_apply]
      have h1 : rot1 ⟨_, Walk.cons h (rest.append b)⟩ =
          ⟨_, rest.append (b.append (Walk.cons h Walk.nil))⟩ := by
        simp only [rot1]; congr 1; rw [Walk.append_assoc]
      rw [h1, rot1_iterate_append_w14 rest (b.append (Walk.cons h Walk.nil))]
      congr 1; rw [← Walk.append_assoc]; rfl

private theorem rot1_cnb_w14 {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hcyc : IsCyclicallyNonBacktracking p) :
    IsCyclicallyNonBacktracking (rot1 ⟨v, p⟩).2 := by
  cases p with
  | nil => exact hcyc
  | cons h rest =>
      simp only [rot1, IsCyclicallyNonBacktracking] at hcyc ⊢
      have h1 : IsNonBacktracking (rest.append (Walk.cons h rest)) :=
        isNonBacktracking_of_append_right (p := .cons h .nil) (q := rest.append (.cons h rest)) hcyc
      have h2 : IsNonBacktracking ((Walk.cons h rest).append (Walk.cons h Walk.nil)) := by
        have heq : (Walk.cons h rest).append (Walk.cons h rest) =
            ((Walk.cons h rest).append (Walk.cons h Walk.nil)).append rest := by
          rw [Walk.cons_append, Walk.cons_append, Walk.cons_append, ← Walk.append_assoc]; rfl
        exact isNonBacktracking_of_append_left (heq ▸ hcyc)
      have h3 : (rest.append (Walk.cons h Walk.nil)).append (rest.append (Walk.cons h Walk.nil)) =
          rest.append ((Walk.cons h rest).append (Walk.cons h Walk.nil)) := by
        simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      rw [h3]
      cases rest with
      | nil => simpa using h2
      | cons h₂ rest₂ =>
          have hne := rev_snd_ne_snd_of_nb_append_local (.cons h₂ rest₂) (.cons h (.cons h₂ rest₂)) h1 (by simp) (by simp)
          exact isNonBacktracking_append_of_ne_local (.cons h₂ rest₂)
            ((Walk.cons h (.cons h₂ rest₂)).append (.cons h .nil))
            (isNonBacktracking_of_append_left h1) h2 (by simp) (by simp)
            (by simpa [Walk.cons_append] using hne)

private theorem rot1_iterate_cnb_w14 {G : SimpleGraph V} (k : ℕ) {v : V} {p : G.Walk v v}
    (hcyc : IsCyclicallyNonBacktracking p) :
    IsCyclicallyNonBacktracking ((rot1 (G := G))^[k] ⟨v, p⟩).2 := by
  induction k generalizing v p with
  | zero => exact hcyc
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (rot1_cnb_w14 hcyc)

private theorem nb_closed_le_16_isCycle_15 {G : SimpleGraph V}
    (hg : GirthAtLeast G 15) (hno16 : NoCycleLen G 16)
    {x : V} (w : G.Walk x x) (hnb : IsNonBacktracking w) (hpos : 1 ≤ w.length) (hle : w.length ≤ 16) :
    IsCyclicallyNonBacktracking w ∧ w.IsCycle ∧ w.length = 15 := by
  have hge := girth_le_length_of_nonBacktracking_closed hg _ w rfl hpos hnb
  have hne_tail : w.reverse.snd ≠ w.snd := by
    intro heq
    cases w with
    | nil => simp at hpos
    | cons h₁ rest =>
        cases hrv : rest.reverse with
        | nil =>
            have h0 := congrArg Walk.length hrv
            rw [Walk.length_reverse, Walk.length_nil] at h0
            simp only [Walk.length_cons] at hge
            omega
        | cons hlast rrev =>
            rename_i y z
            have h1 : (Walk.cons h₁ rest).reverse.snd = z := by
              rw [Walk.reverse_cons, hrv]; simp [Walk.cons_append]
            rw [h1, Walk.snd_cons] at heq
            subst heq
            have hrest_eq : rest = rrev.reverse.append (.cons hlast.symm .nil) := by
              have := congrArg Walk.reverse hrv; simpa using this
            have hnb_rest : IsNonBacktracking rest :=
              isNonBacktracking_of_append_right (p := .cons h₁ .nil) (q := rest) hnb
            have hnb_rrev : IsNonBacktracking rrev.reverse :=
              isNonBacktracking_of_append_left (hrest_eq ▸ hnb_rest)
            have hrl1 : rest.length = rrev.reverse.length + 1 := by
              have := congrArg Walk.length hrest_eq
              simpa [Walk.length_append] using this
            have hrlen : rrev.reverse.length + 2 = (Walk.cons h₁ rest).length := by
              rw [Walk.length_cons, hrl1]
            have hge2 := girth_le_length_of_nonBacktracking_closed hg _ rrev.reverse rfl (by omega) hnb_rrev
            omega
  have hcyc : IsCyclicallyNonBacktracking w :=
    isNonBacktracking_append_of_ne_local w w hnb hnb hpos hpos hne_tail
  have hci : w.IsCycle :=
    tailless_nonBacktracking_lt_two_girth_isCycle hg w hcyc hpos (by omega)
  have hne16 := hno16 x w hci
  exact ⟨hcyc, hci, by omega⟩

private theorem nonSimple_cnb32_exists_c15_split {G : SimpleGraph V}
    (hg : GirthAtLeast G 15) (hno16 : NoCycleLen G 16)
    {v : V} (p : G.Walk v v) (hcyc : IsCyclicallyNonBacktracking p)
    (hlen : p.length = 32) (hnc : ¬ p.IsCycle) :
    ∃ (k : ℕ), k < 32 ∧
      let y := (rot1 (G := G))^[k] ⟨v, p⟩
      ∃ (c q : G.Walk y.1 y.1),
        y.2 = c.append q ∧ IsCyclicallyNonBacktracking c ∧ c.IsCycle ∧ c.length = 15 ∧
        q.length = 17 ∧ IsNonBacktracking q ∧ q.snd ≠ c.reverse.snd := by
  have hnb_p : IsNonBacktracking p := isNonBacktracking_of_append_left hcyc
  have hnot_nd : ¬ p.support.tail.Nodup := fun hnd =>
    hnc (isCycle_of_nb_nodup_tail_local p hnb_p (by omega) hnd)
  obtain ⟨x, w₁, w₂, w₃, hp_eq, hw₁_pos, hw₂_pos⟩ :=
    exists_split_of_not_nodup_support_tail_local p hnot_nd
  have hlen_sum : w₁.length + w₂.length + w₃.length = 32 := by
    have := congrArg Walk.length hp_eq; simp [Walk.length_append] at this; omega
  have hrot1 : (rot1 (G := G))^[w₁.length] ⟨v, p⟩ = ⟨x, w₂.append (w₃.append w₁)⟩ := by
    have h1 : p = w₁.append (w₂.append w₃) := hp_eq
    rw [h1, rot1_iterate_append_w14 w₁ (w₂.append w₃)]
    congr 1; simp [Walk.append_assoc]
  have hcyc_rot1 : IsCyclicallyNonBacktracking (w₂.append (w₃.append w₁)) := by
    have := rot1_iterate_cnb_w14 w₁.length hcyc
    rw [hrot1] at this; exact this
  have hnb_rot1 : IsNonBacktracking (w₂.append (w₃.append w₁)) :=
    isNonBacktracking_of_append_left hcyc_rot1
  by_cases hw2_le : w₂.length ≤ 16
  · have hnb2 : IsNonBacktracking w₂ := isNonBacktracking_of_append_left hnb_rot1
    obtain ⟨hcyc2, hc2, hl2⟩ := nb_closed_le_16_isCycle_15 hg hno16 w₂ hnb2 hw₂_pos hw2_le
    have hnb_q : IsNonBacktracking (w₃.append w₁) := isNonBacktracking_of_append_right hnb_rot1
    have hq_len : (w₃.append w₁).length = 17 := by simp [Walk.length_append]; omega
    have hne : (w₃.append w₁).snd ≠ w₂.reverse.snd :=
      Ne.symm (rev_snd_ne_snd_of_nb_append_local w₂ (w₃.append w₁) hnb_rot1 (by omega) (by omega))
    refine ⟨w₁.length, by omega, ?_⟩
    rw [hrot1]
    exact ⟨w₂, w₃.append w₁, rfl, hcyc2, hc2, hl2, hq_len, hnb_q, hne⟩
  · cases w₃ with
    | nil =>
        have hp_eq' : p = w₁.append w₂ := by simpa using hp_eq
        have hnb1 : IsNonBacktracking w₁ := isNonBacktracking_of_append_left (hp_eq' ▸ hnb_p)
        have hnb2 : IsNonBacktracking w₂ := isNonBacktracking_of_append_right (hp_eq' ▸ hnb_p)
        have hw1_le : w₁.length ≤ 16 := by simp at hlen_sum; omega
        obtain ⟨hcyc1, hc1, hl1⟩ := nb_closed_le_16_isCycle_15 hg hno16 w₁ hnb1 hw₁_pos hw1_le
        have hne : w₂.snd ≠ w₁.reverse.snd :=
          Ne.symm (rev_snd_ne_snd_of_nb_append_local w₁ w₂ (hp_eq' ▸ hnb_p) (by omega) (by omega))
        refine ⟨0, by decide, ?_⟩
        simp only [Function.iterate_zero, id_eq]
        exact ⟨w₁, w₂, hp_eq', hcyc1, hc1, hl1, by simp at hlen_sum; omega, hnb2, hne⟩
    | cons hw3_h hw3_r =>
        let w₃' := Walk.cons hw3_h hw3_r
        have hrot2 : (rot1 (G := G))^[w₁.length + w₂.length] ⟨v, p⟩ = ⟨x, (w₃'.append w₁).append w₂⟩ := by
          rw [add_comm, Function.iterate_add_apply, hrot1, rot1_iterate_append_w14 w₂ (w₃'.append w₁)]
        have hcyc_rot2 : IsCyclicallyNonBacktracking ((w₃'.append w₁).append w₂) := by
          have := rot1_iterate_cnb_w14 (w₁.length + w₂.length) hcyc
          rw [hrot2] at this; exact this
        have hnb_rot2 : IsNonBacktracking ((w₃'.append w₁).append w₂) :=
          isNonBacktracking_of_append_left hcyc_rot2
        have hnb31 : IsNonBacktracking (w₃'.append w₁) := isNonBacktracking_of_append_left hnb_rot2
        have hl31_pos : 1 ≤ (w₃'.append w₁).length := by simp [w₃', Walk.length_append]
        have hl31_le : (w₃'.append w₁).length ≤ 16 := by simp [w₃', Walk.length_append] at hlen_sum ⊢; omega
        obtain ⟨hcyc31, hc31, hl31⟩ := nb_closed_le_16_isCycle_15 hg hno16 (w₃'.append w₁) hnb31 hl31_pos hl31_le
        have hl31' : w₃'.length + w₁.length = 15 := by simpa [Walk.length_append] using hl31
        have hnb2 : IsNonBacktracking w₂ := isNonBacktracking_of_append_right hnb_rot2
        have hne : w₂.snd ≠ (w₃'.append w₁).reverse.snd :=
          Ne.symm (rev_snd_ne_snd_of_nb_append_local (w₃'.append w₁) w₂ hnb_rot2 (by omega) (by omega))
        have hw3_pos : 1 ≤ w₃'.length := by simp [w₃']
        have hsum' : w₁.length + w₂.length + w₃'.length = 32 := hlen_sum
        refine ⟨w₁.length + w₂.length, by omega, ?_⟩
        rw [hrot2]
        exact ⟨w₃'.append w₁, w₂, rfl, hcyc31, hc31, hl31, by omega, hnb2, hne⟩

private theorem walk_append_eq_of_heq {G : SimpleGraph V} {v u₁ u₂ : V} (hu : u₁ = u₂)
    (a₁ : G.Walk v u₁) (b₁ : G.Walk u₁ v) (a₂ : G.Walk v u₂) (b₂ : G.Walk u₂ v)
    (h1 : HEq a₁ a₂) (h2 : HEq b₁ b₂) :
    a₁.append b₁ = a₂.append b₂ := by
  subst hu
  rw [eq_of_heq h1, eq_of_heq h2]

private theorem sigma_walk_eq_of_eq {G : SimpleGraph V} {a b : (v : V) × G.Walk v v}
    {w : V} {p : G.Walk w w}
    (ha1 : a.1 = w) (ha2 : a.2 = ha1 ▸ p)
    (hb1 : b.1 = w) (hb2 : b.2 = hb1 ▸ p) : a = b := by
  rcases a with ⟨va, wa⟩; rcases b with ⟨vb, wb⟩
  dsimp only at ha1 ha2 hb1 hb2
  subst ha1; subst hb1
  rw [ha2, hb2]

end RotationHelpers

section Girth15UnboundedClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 7 (`nbWalks_eight_card_le_one_of_girth15_noC16`)**:
**Exact 8-Walk Uniqueness at `g ≥ 15, N_16 = 0`**:
In any `{C_3..C_14, C_16}`-free graph (`GirthAtLeast G 15`, `NoCycleLen G 16`),
between any two vertices `u, v : V`, there is at most ONE non-backtracking walk of length `8`. -/
theorem nbWalks_eight_card_le_one_of_girth15_noC16 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : GirthAtLeast G 15) (hno16 : NoCycleLen G 16) (u v : V) :
    (nbWalks G 8 u v).card ≤ 1 := by
  have hgen : ∀ (k : ℕ), k ≤ 8 → ∀ {a b : V} (p₁ p₂ : G.Walk a b),
      p₁.length = k → p₂.length = k →
      IsNonBacktracking p₁ → IsNonBacktracking p₂ → p₁ = p₂ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk a b p₁ p₂ hl₁ hl₂ hnb₁ hnb₂
        cases p₁ with
        | nil =>
            cases p₂ with
            | nil => rfl
            | cons _ _ => simp at hl₁ hl₂; omega
        | cons h₁ r₁ =>
            cases p₂ with
            | nil => simp at hl₁ hl₂; omega
            | cons h₂ r₂ =>
                rename_i x₁ x₂
                by_cases hx : x₁ = x₂
                · subst hx
                  have hr₁ : IsNonBacktracking r₁ :=
                    isNonBacktracking_of_append_right (p := .cons h₁ .nil) (q := r₁) hnb₁
                  have hr₂ : IsNonBacktracking r₂ :=
                    isNonBacktracking_of_append_right (p := .cons h₂ .nil) (q := r₂) hnb₂
                  have heq := ih r₁.length (by simp at hl₁; omega) (by simp at hl₁; omega)
                    r₁ r₂ rfl (by simp at hl₁ hl₂; omega) hr₁ hr₂
                  subst heq; rfl
                · by_cases hrev : (Walk.cons h₁ r₁).reverse.snd = (Walk.cons h₂ r₂).reverse.snd
                  · cases hq₁ : (Walk.cons h₁ r₁).reverse with
                    | nil => have := congrArg Walk.length hq₁; simp at this
                    | cons ea ta =>
                        cases hq₂ : (Walk.cons h₂ r₂).reverse with
                        | nil => have := congrArg Walk.length hq₂; simp at this
                        | cons eb tb =>
                            rw [hq₁, hq₂, Walk.snd_cons, Walk.snd_cons] at hrev
                            subst hrev
                            have hrev1 : IsNonBacktracking (Walk.cons ea ta) :=
                              hq₁ ▸ isNonBacktracking_reverse_local hnb₁
                            have hrev2 : IsNonBacktracking (Walk.cons eb tb) :=
                              hq₂ ▸ isNonBacktracking_reverse_local hnb₂
                            have hta_nb : IsNonBacktracking ta :=
                              isNonBacktracking_of_append_right (p := .cons ea .nil) (q := ta) hrev1
                            have htb_nb : IsNonBacktracking tb :=
                              isNonBacktracking_of_append_right (p := .cons eb .nil) (q := tb) hrev2
                            have hta_l : ta.length = k - 1 := by
                              have := congrArg Walk.length hq₁
                              rw [Walk.length_reverse, hl₁, Walk.length_cons] at this; omega
                            have htb_l : tb.length = k - 1 := by
                              have := congrArg Walk.length hq₂
                              rw [Walk.length_reverse, hl₂, Walk.length_cons] at this; omega
                            have heq_t := ih (k - 1) (by simp at hl₁; omega) (by omega)
                              ta tb hta_l htb_l hta_nb htb_nb
                            subst heq_t
                            have hrev_eq : (Walk.cons h₁ r₁).reverse = (Walk.cons h₂ r₂).reverse := by
                              rw [hq₁, hq₂]
                            have := congrArg Walk.reverse hrev_eq
                            simpa using this
                  · exfalso
                    let pA := Walk.cons h₁ r₁
                    let pB := Walk.cons h₂ r₂
                    let c : G.Walk a a := pA.append pB.reverse
                    have hnb_c : IsNonBacktracking c :=
                      isNonBacktracking_append_of_ne_local pA pB.reverse hnb₁
                        (isNonBacktracking_reverse_local hnb₂) (by simp [pA]) (by simp [pB]) hrev
                    have hrev_c : c.reverse.snd = x₂ := by
                      have h1 : c.reverse = pB.append pA.reverse := by simp [c, Walk.reverse_append]
                      rw [h1]; simp [pB, Walk.cons_append]
                    have hc_snd : c.snd = x₁ := by simp [c, pA, Walk.cons_append]
                    have hcyc_c : IsCyclicallyNonBacktracking c :=
                      isNonBacktracking_append_of_ne_local c c hnb_c hnb_c
                        (by simp [c, pA, pB]) (by simp [c, pA, pB])
                        (by rw [hrev_c, hc_snd]; exact Ne.symm hx)
                    have hc_len : c.length = 2 * k := by
                      have h1 : c.length = pA.length + pB.length := by simp [c]
                      have hA : pA.length = k := hl₁
                      have hB : pB.length = k := hl₂
                      omega
                    have hc_cyc : c.IsCycle :=
                      tailless_nonBacktracking_lt_two_girth_isCycle hg c hcyc_c
                        (by simp [c, pA, pB]) (by omega)
                    have hge15 := hg a c hc_cyc
                    have h16 : c.length = 16 := by omega
                    exact hno16 a c hc_cyc h16
  rw [Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hp₁ hp₂
  exact hgen 8 (le_refl 8) p₁ p₂ hp₁.1 hp₂.1 hp₁.2 hp₂.2

/-- **Theorem 8 (`taillessCount_sixteen_eq_zero_of_girth15_noC16`)**:
In any `{C_3..C_14, C_16}`-free graph, `taillessCount G 16 = 0`. -/
theorem taillessCount_sixteen_eq_zero_of_girth15_noC16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : GirthAtLeast G 15) (hno16 : NoCycleLen G 16) :
    taillessCount G 16 = 0 := by
  classical
  unfold taillessCount
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hp
  have hcyc : p.IsCycle :=
    tailless_nonBacktracking_lt_two_girth_isCycle hg p hp.2 (by omega) (by omega)
  exact hno16 v p hcyc hp.1.1

private theorem cubic_nbWalks_from_card_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (v : V) (m : ℕ) :
    ((Finset.univ : Finset V).sigma fun u => nbWalks G (m + 1) v u).card ≤ 3 * 2 ^ m := by
  let LHS := (Finset.univ : Finset V).sigma fun u => nbWalks G (m + 1) v u
  let RHS := (G.neighborFinset v).sigma fun w => nbStartAvoid G m w v
  have hcard_eq : LHS.card = RHS.card := by
    refine Finset.card_bij
      (fun x _ => match x with
        | ⟨_, .nil⟩ => ⟨v, ⟨v, .nil⟩⟩
        | ⟨u, .cons (v := w) _ q⟩ => ⟨w, ⟨u, q⟩⟩)
      (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun y hy => ?_)
    · rcases x with ⟨u, p⟩
      simp only [LHS, Finset.mem_sigma, Finset.mem_univ, true_and, nbWalks, Finset.mem_filter,
        mem_finsetWalkLength_iff] at hx
      cases p with
      | nil => simp at hx
      | cons hvw q =>
          refine Finset.mem_sigma.mpr ⟨(G.mem_neighborFinset v _).mpr hvw, ?_⟩
          simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
            true_and, nbWalks, mem_finsetWalkLength_iff]
          refine ⟨⟨by simpa using hx.1, ?_⟩, ?_⟩
          · cases q with | nil => trivial | cons _ _ => exact hx.2.2
          · cases q with
            | nil => left; simpa using hx.1.symm
            | cons _ _ => right; simpa [Walk.snd_cons] using Ne.symm hx.2.1
    · rcases x₁ with ⟨u₁, p₁⟩; rcases x₂ with ⟨u₂, p₂⟩
      simp only [LHS, Finset.mem_sigma, Finset.mem_univ, true_and, nbWalks, Finset.mem_filter,
        mem_finsetWalkLength_iff] at hx₁ hx₂
      cases p₁ with
      | nil => simp at hx₁
      | cons h₁ q₁ =>
          cases p₂ with
          | nil => simp at hx₂
          | cons h₂ q₂ =>
              simp only [Sigma.mk.inj_iff] at heq
              rcases heq with ⟨rfl, hq⟩
              have hq' := eq_of_heq hq
              simp only [Sigma.mk.inj_iff] at hq'
              rcases hq' with ⟨rfl, hw⟩
              have hw' := eq_of_heq hw
              subst hw'; rfl
    · rcases y with ⟨w, ⟨u, q⟩⟩
      simp only [RHS, Finset.mem_sigma, nbStartAvoid, Finset.mem_filter, Finset.mem_univ,
        true_and, nbWalks, mem_finsetWalkLength_iff] at hy
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hy.1
      have hnb_c : IsNonBacktracking (Walk.cons hvw q) := by
        cases q with
        | nil => trivial
        | cons _ _ =>
            rcases hy.2.2 with h0 | hne
            · simp at hy; omega
            · exact ⟨by simpa [Walk.snd_cons] using Ne.symm hne, hy.2.1.2⟩
      refine ⟨⟨u, Walk.cons hvw q⟩, ?_, rfl⟩
      simp [LHS, nbWalks, mem_finsetWalkLength_iff, hy.2.1.1, hnb_c]
  change LHS.card ≤ 3 * 2 ^ m
  rw [hcard_eq, Finset.card_sigma]
  calc (∑ w ∈ G.neighborFinset v, (nbStartAvoid G m w v).card)
      ≤ ∑ _w ∈ G.neighborFinset v, (3 - 1) ^ m := Finset.sum_le_sum fun w hw =>
        nbStartAvoid_card_le G hreg m w v ((G.mem_neighborFinset v w).mp hw).symm
    _ = (G.neighborFinset v).card * 2 ^ m := by simp [Finset.sum_const, smul_eq_mul]
    _ = 3 * 2 ^ m := by rw [G.card_neighborFinset_eq_degree, hreg v]

/-- **Theorem 9 (`simpleCycleWalkCount15_le_384n_of_girth15_noC16`)**:
**Global `C_15`-Density Ceiling**: In any `{C_3..C_14, C_16}`-free cubic graph on `n` vertices,
every vertex lies in at most `384` oriented rooted simple `C_15`'s, so
`simpleCycleWalkCount G 15 ≤ 384 * n`. -/
theorem simpleCycleWalkCount15_le_384n_of_girth15_noC16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 15) :
    simpleCycleWalkCount G 15 ≤ 384 * Fintype.card V := by
  classical
  unfold simpleCycleWalkCount
  have hv_le : ∀ v : V,
      ((nbWalks G 15 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle).card ≤ 384 := by
    intro v
    let C15v := (nbWalks G 15 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle
    let T := (Finset.univ : Finset V).sigma fun u => nbWalks G 8 v u
    have hT : T.card ≤ 384 :=
      le_trans (cubic_nbWalks_from_card_local G hreg v 7) (by norm_num)
    have hex : ∀ p ∈ C15v, ∃ (u : V) (p₁ : G.Walk v u) (p₂ : G.Walk u v),
        p = p₁.append p₂ ∧ p₁ ∈ nbWalks G 8 v u ∧ p₂.reverse ∈ nbWalks G 7 v u := by
      intro p hp
      simp only [C15v, Finset.mem_filter, nbWalks, mem_finsetWalkLength_iff] at hp
      obtain ⟨u, p₁, p₂, heq, hl₁⟩ := walk_split_at_local G 8 p (by omega)
      have hl₂ : p₂.length = 7 := by
        have := congrArg Walk.length heq; rw [Walk.length_append] at this; omega
      have hnb₁ : IsNonBacktracking p₁ := isNonBacktracking_of_append_left (heq ▸ hp.1.2)
      have hnb₂ : IsNonBacktracking p₂ := isNonBacktracking_of_append_right (heq ▸ hp.1.2)
      exact ⟨u, p₁, p₂, heq,
        by simp [nbWalks, mem_finsetWalkLength_iff, hl₁, hnb₁],
        by simp [nbWalks, mem_finsetWalkLength_iff, hl₂, isNonBacktracking_reverse_local hnb₂]⟩
    choose fu fp1 fp2 hpeq hp1m hp2m using hex
    have huniq7 : ∀ {u₁ u₂ : V} (hu : u₁ = u₂) (q₁ : G.Walk u₁ v) (q₂ : G.Walk u₂ v),
        q₁.reverse ∈ nbWalks G 7 v u₁ → q₂.reverse ∈ nbWalks G 7 v u₂ → HEq q₁ q₂ := by
      intro u₁ u₂ hu q₁ q₂ hm₁ hm₂
      subst hu
      simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hm₁ hm₂
      have hrev := nbWalk_eq_of_len_add_lt_girth hg 14 q₁.reverse q₂.reverse (by omega) hm₁.2 hm₂.2 (by decide)
      have := congrArg Walk.reverse hrev
      simpa using heq_of_eq this
    have hinj : C15v.card ≤ T.card := by
      by_cases hne : C15v.Nonempty
      · obtain ⟨p0, hp0⟩ := hne
        refine Finset.card_le_card_of_injOn
          (fun p => if hp : p ∈ C15v then ⟨fu p hp, fp1 p hp⟩ else ⟨fu p0 hp0, fp1 p0 hp0⟩)
          (fun p hp => by
            simp only [Finset.mem_coe] at hp ⊢
            simp only [hp, ↓reduceDIte]
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hp1m p hp⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        simp only [Finset.mem_coe] at hp₁ hp₂
        simp only [hp₁, hp₂, ↓reduceDIte, Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hu_eq, hp1_heq⟩
        have h2eq : HEq (fp2 p₁ hp₁) (fp2 p₂ hp₂) :=
          huniq7 hu_eq (fp2 p₁ hp₁) (fp2 p₂ hp₂) (hp2m p₁ hp₁) (hp2m p₂ hp₂)
        rw [hpeq p₁ hp₁, hpeq p₂ hp₂]
        exact walk_append_eq_of_heq hu_eq (fp1 p₁ hp₁) (fp2 p₁ hp₁) (fp1 p₂ hp₂) (fp2 p₂ hp₂)
          hp1_heq h2eq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    exact le_trans hinj hT
  calc (∑ v : V, ((nbWalks G 15 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle).card)
      ≤ ∑ _v : V, 384 := Finset.sum_le_sum fun v _ => hv_le v
    _ = 384 * Fintype.card V := by simp [Finset.sum_const, mul_comm]

/-- **Theorem 10 (`nonSimpleTaillessCount32_le_16384_W15_of_girth15_noC16`)**:
**Exact Upper Bound on `D_32` at `g ≥ 15, N_16 = 0`**:
In any `{C_3..C_14, C_16}`-free cubic graph,
`nonSimpleTaillessCount G 32 ≤ 16384 * simpleCycleWalkCount G 15`. -/
theorem nonSimpleTaillessCount32_le_16384_W15_of_girth15_noC16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hg : GirthAtLeast G 15) (hno16 : NoCycleLen G 16) :
    nonSimpleTaillessCount G 32 ≤ 16384 * simpleCycleWalkCount G 15 := by
  classical
  let S : Finset ((v : V) × G.Walk v v) :=
    (Finset.univ : Finset V).sigma fun v =>
      (nbWalks G 32 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ ¬ p.IsCycle
  have hScard : S.card = nonSimpleTaillessCount G 32 := by
    simp only [S, nonSimpleTaillessCount, Finset.card_sigma]
  let CycSet15 : Finset ((w : V) × G.Walk w w) :=
    (Finset.univ : Finset V).sigma fun w =>
      (nbWalks G 15 w w).filter fun c => IsCyclicallyNonBacktracking c ∧ c.IsCycle
  have hCyc15_card : CycSet15.card = simpleCycleWalkCount G 15 := by
    simp only [CycSet15, simpleCycleWalkCount, Finset.card_sigma]
  let T :=
    (Finset.univ : Finset (Fin 32)).sigma fun _ =>
      CycSet15.sigma fun cw =>
        nbStartAvoid G 9 cw.1 cw.2.reverse.snd
  have hT_le : T.card ≤ 16384 * simpleCycleWalkCount G 15 := by
    rw [Finset.card_sigma]
    have hk : ∀ _k : Fin 32,
        (CycSet15.sigma fun cw => nbStartAvoid G 9 cw.1 cw.2.reverse.snd).card ≤
        512 * CycSet15.card := by
      intro _
      rw [Finset.card_sigma]
      calc (∑ cw ∈ CycSet15, (nbStartAvoid G 9 cw.1 cw.2.reverse.snd).card)
          ≤ ∑ _cw ∈ CycSet15, 512 := by
            refine Finset.sum_le_sum fun cw hcw => ?_
            simp only [CycSet15, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
              nbWalks, mem_finsetWalkLength_iff] at hcw
            have hadj : G.Adj cw.1 cw.2.reverse.snd := by
              cases hrv : cw.2.reverse with
              | nil => have := congrArg Walk.length hrv; simp [hcw.1.1] at this
              | cons ha _ => rw [Walk.snd_cons]; exact ha
            exact le_trans (nbStartAvoid_card_le G hreg 9 cw.1 cw.2.reverse.snd hadj) (by norm_num)
        _ = 512 * CycSet15.card := by simp [Finset.sum_const, mul_comm]
    calc (∑ k : Fin 32, _) ≤ ∑ _k : Fin 32, 512 * CycSet15.card := Finset.sum_le_sum fun k _ => hk k
      _ = 16384 * simpleCycleWalkCount G 15 := by simp [Finset.sum_const, hCyc15_card]; ring
  have hex : ∀ x ∈ S, ∃ y ∈ T,
      ∃ (hw : ((rot1 (G := G))^[y.1.1] x).1 = y.2.1.1)
        (qt : G.Walk y.2.2.1 y.2.1.1),
        qt ∈ nbWalks G 8 y.2.2.1 y.2.1.1 ∧
        ((rot1 (G := G))^[y.1.1] x).2 = hw ▸ (y.2.1.2.append (y.2.2.2.append qt)) := by
    intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      nbWalks, mem_finsetWalkLength_iff] at hx
    obtain ⟨k, hk, c, q, hsp, hcyc_c, hc_cyc, hc_len, hq_len, hnb_q, hqsnd⟩ :=
      nonSimple_cnb32_exists_c15_split hg hno16 x.2 hx.2.1 hx.1.1 hx.2.2
    obtain ⟨u, q₁, q₂, hq_eq, hq1_len⟩ := walk_split_at_local G 9 q (by omega)
    have hq2_len : q₂.length = 8 := by
      have := congrArg Walk.length hq_eq; rw [Walk.length_append] at this; omega
    have hnb_q1 : IsNonBacktracking q₁ := isNonBacktracking_of_append_left (hq_eq ▸ hnb_q)
    have hnb_q2 : IsNonBacktracking q₂ := isNonBacktracking_of_append_right (hq_eq ▸ hnb_q)
    have hq1_snd : q₁.snd = q.snd := by
      rw [hq_eq]
      cases q₁ with | nil => simp at hq1_len | cons _ _ => simp [Walk.cons_append]
    have hc_mem : (⟨((rot1 (G := G))^[k] x).1, c⟩ : (w : V) × G.Walk w w) ∈ CycSet15 := by
      simp only [CycSet15, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        nbWalks, mem_finsetWalkLength_iff]
      exact ⟨⟨hc_len, isNonBacktracking_of_append_left hcyc_c⟩, hcyc_c, hc_cyc⟩
    have hq1_mem : (⟨u, q₁⟩ : (u : V) × G.Walk ((rot1 (G := G))^[k] x).1 u) ∈
        nbStartAvoid G 9 ((rot1 (G := G))^[k] x).1 c.reverse.snd := by
      simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
        true_and, nbWalks, mem_finsetWalkLength_iff]
      exact ⟨⟨hq1_len, hnb_q1⟩, Or.inr (by rw [hq1_snd]; exact hqsnd)⟩
    let y : (k : Fin 32) × (cw : (w : V) × G.Walk w w) × ((u : V) × G.Walk cw.1 u) :=
      ⟨⟨k, hk⟩, ⟨⟨((rot1 (G := G))^[k] x).1, c⟩, ⟨u, q₁⟩⟩⟩
    have hy_mem : y ∈ T := by
      simp only [y, T, Finset.mem_sigma, Finset.mem_univ, true_and]
      exact ⟨hc_mem, hq1_mem⟩
    exact ⟨y, hy_mem, rfl, q₂,
      by simp [nbWalks, mem_finsetWalkLength_iff, hq2_len, hnb_q2],
      by rw [hsp, hq_eq]⟩
  choose f hf_mem hf_rec using hex
  have hinj : S.card ≤ T.card := by
    by_cases hne : S.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ S then f x hx else f x0 hx0)
        (fun x hx => by simp only [Finset.mem_coe] at hx ⊢; simp only [hx, ↓reduceDIte]; exact hf_mem x hx)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      simp only [Finset.mem_coe] at hx₁ hx₂
      simp only [hx₁, hx₂, ↓reduceDIte] at heq
      obtain ⟨hw1, qt1, hqt1, heq1⟩ := hf_rec x₁ hx₁
      obtain ⟨hw2, qt2, hqt2, heq2⟩ := hf_rec x₂ hx₂
      have hrot_eq : (rot1 (G := G))^[((f x₁ hx₁).1 : ℕ)] x₁ =
          (rot1 (G := G))^[((f x₁ hx₁).1 : ℕ)] x₂ := by
        have hsame := heq
        generalize f x₁ hx₁ = y₁ at hw1 qt1 hqt1 heq1 hsame
        generalize f x₂ hx₂ = y₂ at hw2 qt2 hqt2 heq2 hsame
        subst hsame
        have hqt_eq : qt1 = qt2 := by
          have hcard := nbWalks_eight_card_le_one_of_girth15_noC16 hg hno16 y₁.2.2.1 y₁.2.1.1
          rw [Finset.card_le_one] at hcard; exact hcard qt1 hqt1 qt2 hqt2
        subst hqt_eq
        exact sigma_walk_eq_of_eq hw1 heq1 hw2 heq2
      exact (rot1_injective_w14.iterate (f x₁ hx₁).1.1) hrot_eq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  rw [← hScard]
  exact le_trans hinj hT_le

/-- **Theorem 11 (`nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16`)**:
Global linear ceiling on `D_32` at `g ≥ 15, N_16 = 0`:
`nonSimpleTaillessCount G 32 ≤ 6291456 * n`. -/
theorem nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hg : GirthAtLeast G 15) (hno16 : NoCycleLen G 16) :
    nonSimpleTaillessCount G 32 ≤ 6291456 * Fintype.card V := by
  have h1 := nonSimpleTaillessCount32_le_16384_W15_of_girth15_noC16 G hreg hg hno16
  have h2 := simpleCycleWalkCount15_le_384n_of_girth15_noC16 G hreg hg
  omega

private theorem hasPower_of_simpleCycleWalkCount32_pos_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < simpleCycleWalkCount G 32) : HasPower G := by
  classical
  unfold simpleCycleWalkCount at hpos
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv)
  simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hmem
  exact ⟨5, v, p, by decide, hmem.2.2, by simpa using hmem.1.1⟩

/-- **Theorem 12 (`cubic_girth15_le_668_hasPower`)**:
**UNCONDITIONAL CLOSED `g ≥ 15` CLOSURE UP TO `n ≤ 668`**:
Every cubic graph `G` of girth `g ≥ 15` on `0 < n ≤ 668` vertices unconditionally satisfies
`HasPower G` (contains a simple `C_16` or `C_32`). This closes the first non-vacuous range
above the cubic girth-15 Moore bound `382` (including the smallest known girth-15 cubic graph `n = 620`). -/
theorem cubic_girth15_le_668_hasPower (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V) (hn668 : Fintype.card V ≤ 668)
    (hg : GirthAtLeast G 15) : HasPower G := by
  by_contra hnp
  have hno16 : NoCycleLen G 16 := fun v c hc hlen => hnp ⟨4, v, c, by decide, hc, hlen⟩
  have hW32 : simpleCycleWalkCount G 32 = 0 := by
    by_contra hne0
    exact hnp (hasPower_of_simpleCycleWalkCount32_pos_local G (Nat.pos_of_ne_zero hne0))
  have hzero : taillessCount G (2 * 8) = 0 := taillessCount_sixteen_eq_zero_of_girth15_noC16 G hg hno16
  have hsharp := taillessCount_double_sharp G (d := 3) (by decide) hreg hn (m := 8) (by decide) hzero
  have h1 : (2 * (2 * 8) : ℕ) = 32 := rfl
  rw [h1] at hsharp
  have hdec : taillessCount G 32 = nonSimpleTaillessCount G 32 := by
    have := taillessCount_eq_simple_add_nonSimple G 32; omega
  have hD : nonSimpleTaillessCount G 32 ≤ 6291456 * Fintype.card V :=
    nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16 G hreg hg hno16
  have hD_q : (taillessCount G 32 : ℚ) ≤ 6291456 * (Fintype.card V : ℚ) := by
    rw [hdec]; exact_mod_cast hD
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have hn668_q : (Fintype.card V : ℚ) ≤ 668 := by exact_mod_cast hn668
  norm_num at hsharp
  nlinarith

/-- **Theorem 13 (`unbounded_n_girth15_clustered_le_240_hasPower`)**:
**UNCONDITIONAL UNBOUNDED-`n` CLUSTERED `g ≥ 15` CLOSURE (`|S_i| ≤ 240, h ≤ 1/20`)**:
Every cubic graph `G` of girth `g ≥ 15` and ARBITRARY UNBOUNDED ORDER `n` partitioned into
disjoint clusters of size `≤ 240` and `h(S_i) ≤ 1/20` unconditionally satisfies `HasPower G`
(contains a simple `C_16` or `C_32`). -/
theorem unbounded_n_girth15_clustered_le_240_hasPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 15)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ 240)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    HasPower G := by
  by_contra hnp
  have hno16 : NoCycleLen G 16 := fun v c hc hlen => hnp ⟨4, v, c, by decide, hc, hlen⟩
  have hW32 : simpleCycleWalkCount G 32 = 0 := by
    by_contra hne0
    exact hnp (hasPower_of_simpleCycleWalkCount32_pos_local G (Nat.pos_of_ne_zero hne0))
  have hge := unbounded_n_cluster_tailless32_ge_param G hreg hn 240 6291457 (by decide)
    (by norm_num) S hdisj hne hcover hsize hexp
  have hdec := taillessCount_eq_simple_add_nonSimple G 32
  have hns := nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16 G hreg hg hno16
  omega

end Girth15UnboundedClosure

#print axioms bipartite_no_pow3_cycle
#print axioms bipartite_taillessCount_pow3_eq_zero
#print axioms clusterRayleighLB_neg_of_m_ge_41_at_h20
#print axioms clusterRayleighLB_neg_of_pow2_ge_128_at_h20
#print axioms unbounded_n_cluster_tailless32_ge_param
#print axioms unbounded_n_cluster_tailless32_ge_18276867n
#print axioms nbWalks_eight_card_le_one_of_girth15_noC16
#print axioms taillessCount_sixteen_eq_zero_of_girth15_noC16
#print axioms simpleCycleWalkCount15_le_384n_of_girth15_noC16
#print axioms nonSimpleTaillessCount32_le_16384_W15_of_girth15_noC16
#print axioms nonSimpleTaillessCount32_le_6291456n_of_girth15_noC16
#print axioms cubic_girth15_le_668_hasPower
#print axioms unbounded_n_girth15_clustered_le_240_hasPower

end E64Wave14Agent2
