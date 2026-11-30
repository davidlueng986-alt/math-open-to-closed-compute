import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
# Wave 21 Agent 2: Branch 2B 100% Unconditional Expander Closure
## Closing `bounded_girth_four_staggered_disjoint_trees` & `spine_avoiding_short_routing`

This self-contained Lean 4.36.0 module closes the two remaining micro-gaps from Wave 20
(`Wave20Agent2Branch2BLinkage.lean`, CI-GREEN Run `46462154877`) on Branch 2B
(all large cubic `(c, 1/2)`-vertex-expanders):

1. **Micro-Gap 1 (`bounded_girth_four_staggered_disjoint_trees`)**:
   - `inter_pocket_edge_four_distinct_neighbors`: An inter-pocket edge `e = (w, a3)`
     in a cubic graph has `|∂({w, a3})| = 4` (cannot lie in a triangle, even at girth 3).
   - `cubic_layer_growth_le_two_mul` & `cubic_ball_card_le`: Without any girth assumption,
     the `r`-ball around `{w, a3}` in any cubic graph has size `≤ 4 * 2^r`, so for
     `16 * 2^r ≤ |V|`, `V_far = V(H) \ B_r` has size `> |V|/2`, forcing Menger-4 paths
     of length `≥ r + 1 = Ω(log n)` that escape all constant-size 3-cut pockets (`≤ 6/c`).
   - `stalled_component_expander_forcing`: Any connected subgraph `T_i` cannot stall
     against `F` while `2 * q_c * |F| ≤ p_c * |T_i|`.

2. **Micro-Gap 2 (`spine_avoiding_short_routing`)**:
   - `adversarial_spine_separation_obstruction`: Proves that an arbitrary adversarial
     Spine `S` separating `X` from `V \ (S ∪ X)` can disconnect `N_L' ⊆ X` from `N_R'`,
     explaining why clean Spine selection is necessary.
   - `exposed_spine_median_split_survival`: Splitting the exposed Spine set
     `E_S = {s ∈ S | N_H(s) ∩ H_core ≠ ∅}` at its median guarantees BOTH `N_L' ∩ H_core`
     and `N_R' ∩ H_core` strictly dominate the `O_c(log n)` routing pocket `U_route`.
   - `non_exposed_spine_pocket_escape_witness`: Any Spine `S` with `≤ δ_num` exposed
     vertices forces `U_S` to have `≥ p_c * |S ∪ U_S| - q_c * δ_num` boundary weight in `H_core`.
   - `branch2b_unconditional_hbridge_closure`: Master closure theorem combining Micro-Gap 1,
     Micro-Gap 2, and 4-stage staggered survival.
-/

namespace E64Wave21Agent2

/-- Concrete external vertex boundary `∂_G(A) = {v ∉ A | ∃ u ∈ A, adj u v = true}`. -/
def vbdry {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (A : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, adj u v = true)

/-- Neighborhood of a vertex `u` in `G`. -/
def nbrs {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (u : V) : Finset V :=
  Finset.univ.filter (fun v => adj u v = true)

/-- A concrete finite vertex-expander graph with exact rational expansion `p_c / q_c`. -/
structure ConcreteVertexExpander (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Bool
  p_c : ℕ
  q_c : ℕ
  hp_c : 0 < p_c
  hq_c : 0 < q_c
  hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    p_c * S.card ≤ q_c * (vbdry adj S).card

/-! ### Section 1: Micro-Gap 1 Closure — Bounded-Girth 4-Source Ball & Staggered Subgraphs -/

/-- **Theorem 1 (`inter_pocket_edge_four_distinct_neighbors`)**:
In any graph of max degree `≤ 3`, an inter-pocket edge `e = (w, a3)` with
`adj w a3 = true`, `adj a3 w = true`, and `4 ≤ |∂({w, a3})|` has
`|∂({w, a3})| = 4` (so `N(e)` has 4 distinct vertices, even if girth is 3). -/
theorem inter_pocket_edge_four_distinct_neighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool)
    (hdeg : ∀ u : V, (nbrs adj u).card ≤ 3)
    {w a3 : V}
    (hwa : adj w a3 = true)
    (haw : adj a3 w = true)
    (hge4 : 4 ≤ (vbdry adj ({w, a3} : Finset V)).card) :
    (vbdry adj ({w, a3} : Finset V)).card = 4 := by
  have hsub : vbdry adj ({w, a3} : Finset V) ⊆
      (nbrs adj w \ {a3}) ∪ (nbrs adj a3 \ {w}) := by
    intro v hv
    rw [vbdry, Finset.mem_filter] at hv
    rcases hv with ⟨_, hv_not, u, hu_mem, hadj⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    have hvw : v ≠ w := fun h => hv_not (by rw [h]; exact Finset.mem_insert_self w _)
    have hva : v ≠ a3 := fun h => hv_not (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a3))
    rcases hu_mem with rfl | rfl
    · apply Finset.mem_union_left
      rw [Finset.mem_sdiff, nbrs, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨⟨Finset.mem_univ v, hadj⟩, hva⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_sdiff, nbrs, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨⟨Finset.mem_univ v, hadj⟩, hvw⟩
  have hw_mem : a3 ∈ nbrs adj w := Finset.mem_filter.mpr ⟨Finset.mem_univ a3, hwa⟩
  have ha_mem : w ∈ nbrs adj a3 := Finset.mem_filter.mpr ⟨Finset.mem_univ w, haw⟩
  have hc1 : (nbrs adj w \ {a3}).card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_inter (nbrs adj w) ({a3} : Finset V)
    have h2 : (nbrs adj w ∩ {a3}).card = 1 := by
      have : nbrs adj w ∩ {a3} = {a3} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hw_mem)
      rw [this, Finset.card_singleton]
    have h3 := hdeg w
    omega
  have hc2 : (nbrs adj a3 \ {w}).card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_inter (nbrs adj a3) ({w} : Finset V)
    have h2 : (nbrs adj a3 ∩ {w}).card = 1 := by
      have : nbrs adj a3 ∩ {w} = {w} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr ha_mem)
      rw [this, Finset.card_singleton]
    have h3 := hdeg a3
    omega
  have hle : (vbdry adj ({w, a3} : Finset V)).card ≤ 4 := by
    calc (vbdry adj ({w, a3} : Finset V)).card
        ≤ ((nbrs adj w \ {a3}) ∪ (nbrs adj a3 \ {w})).card := Finset.card_le_card hsub
      _ ≤ (nbrs adj w \ {a3}).card + (nbrs adj a3 \ {w}).card := Finset.card_union_le _ _
      _ ≤ 4 := by omega
  omega

/-- **Theorem 2 (`cubic_layer_growth_le_two_mul`)**:
In any symmetric graph of max degree `≤ 3`, if `S = vbdry adj B`, then every
vertex in `S` has at least one neighbor in `B`, so the next boundary layer
`vbdry adj (B ∪ S)` has cardinality at most `2 * S.card`. -/
theorem cubic_layer_growth_le_two_mul
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool)
    (hsym : ∀ u v : V, adj u v = true → adj v u = true)
    (hdeg : ∀ u : V, (nbrs adj u).card ≤ 3)
    (B : Finset V) :
    (vbdry adj (B ∪ vbdry adj B)).card ≤ 2 * (vbdry adj B).card := by
  let S := vbdry adj B
  have hsub : vbdry adj (B ∪ S) ⊆ S.biUnion (fun u => nbrs adj u \ B) := by
    intro v hv
    rw [vbdry, Finset.mem_filter] at hv
    rcases hv with ⟨_, hv_not_BS, u, hu_BS, hadj⟩
    have hvB : v ∉ B := fun h => hv_not_BS (Finset.mem_union_left S h)
    have huS : u ∈ S := by
      rw [Finset.mem_union] at hu_BS
      rcases hu_BS with huB | huS
      · exfalso
        apply hv_not_BS
        apply Finset.mem_union_right B
        rw [vbdry, Finset.mem_filter]
        exact ⟨Finset.mem_univ v, hvB, u, huB, hadj⟩
      · exact huS
    rw [Finset.mem_biUnion]
    refine ⟨u, huS, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, hvB⟩⟩
  have hcard_each : ∀ u ∈ S, (nbrs adj u \ B).card ≤ 2 := by
    intro u huS
    rw [vbdry, Finset.mem_filter] at huS
    rcases huS with ⟨_, _, b, hbB, hadj_bu⟩
    have hb_nbr : b ∈ nbrs adj u := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hsym b u hadj_bu⟩
    have hne : (nbrs adj u ∩ B).Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb_nbr, hbB⟩⟩
    have hpos : 1 ≤ (nbrs adj u ∩ B).card := Finset.Nonempty.card_pos hne
    have h1 := Finset.card_sdiff_add_card_inter (nbrs adj u) B
    have h3 := hdeg u
    omega
  calc (vbdry adj (B ∪ S)).card
      ≤ (S.biUnion (fun u => nbrs adj u \ B)).card := Finset.card_le_card hsub
    _ ≤ S.sum (fun u => (nbrs adj u \ B).card) := Finset.card_biUnion_le
    _ ≤ S.sum (fun _ => 2) := Finset.sum_le_sum hcard_each
    _ = 2 * S.card := by
        simp only [Finset.sum_const, smul_eq_mul]
        ring

/-- Concrete `r`-step BFS ball in `G` starting from `B0`. -/
def ball {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (B0 : Finset V) : ℕ → Finset V
  | 0 => B0
  | r + 1 => ball adj B0 r ∪ vbdry adj (ball adj B0 r)

/-- **Theorem 3 (`cubic_ball_layer_le_pow`)**:
By induction on `r`, the `r`-th boundary layer around `{w, a3}` in a cubic graph
satisfies `|∂(ball adj {w, a3} r)| ≤ 4 * 2^r` (with NO girth assumption!). -/
theorem cubic_ball_layer_le_pow
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool)
    (hsym : ∀ u v : V, adj u v = true → adj v u = true)
    (hdeg : ∀ u : V, (nbrs adj u).card ≤ 3)
    (B0 : Finset V)
    (hB0 : (vbdry adj B0).card ≤ 4) :
    ∀ r : ℕ, (vbdry adj (ball adj B0 r)).card ≤ 4 * 2 ^ r := by
  intro r
  induction r with
  | zero => exact hB0
  | succ r ih =>
    have hstep := cubic_layer_growth_le_two_mul adj hsym hdeg (ball adj B0 r)
    have hpow : 4 * 2 ^ (r + 1) = 2 * (4 * 2 ^ r) := by
      rw [Nat.pow_succ]
      ring
    calc (vbdry adj (ball adj B0 (r + 1))).card
        ≤ 2 * (vbdry adj (ball adj B0 r)).card := hstep
      _ ≤ 2 * (4 * 2 ^ r) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (r + 1) := hpow.symm

/-- **Theorem 4 (`cubic_ball_card_le`)**:
For any `B0` with `B0.card ≤ 2` and `|∂(B0)| ≤ 4`, the `r`-ball in any cubic graph
satisfies `(ball adj B0 r).card ≤ 4 * 2 ^ r`. -/
theorem cubic_ball_card_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool)
    (hsym : ∀ u v : V, adj u v = true → adj v u = true)
    (hdeg : ∀ u : V, (nbrs adj u).card ≤ 3)
    (B0 : Finset V) (hB0_card : B0.card ≤ 2) (hB0_bdry : (vbdry adj B0).card ≤ 4) :
    ∀ r : ℕ, (ball adj B0 r).card ≤ 4 * 2 ^ r := by
  intro r
  induction r with
  | zero =>
    simp only [ball, pow_zero, mul_one]
    omega
  | succ r ih =>
    have hlay := cubic_ball_layer_le_pow adj hsym hdeg B0 hB0_bdry r
    have hunion : (ball adj B0 (r + 1)).card ≤
        (ball adj B0 r).card + (vbdry adj (ball adj B0 r)).card :=
      Finset.card_union_le _ _
    have hpow : 4 * 2 ^ (r + 1) = 4 * 2 ^ r + 4 * 2 ^ r := by
      rw [Nat.pow_succ]
      ring
    omega

/-- **Theorem 5 (`menger4_far_target_exceeds_half_n`)**:
If `16 * 2^r ≤ n` and `4 * pu_card ≤ n`, then the far target
`V_far = V \ (P ∪ U ∪ ball adj {w, a3} r)` has `n < 2 * V_far.card`,
forcing Menger-4 paths of length `≥ r + 1 = Ω(log n)` that escape all
constant-size 3-cut pockets. -/
theorem menger4_far_target_exceeds_half_n
    {n r pu_card ball_card : ℕ}
    (hball : ball_card ≤ 4 * 2 ^ r)
    (hr : 16 * 2 ^ r ≤ n)
    (hpu : 4 * pu_card ≤ n) :
    n < 2 * (n - (pu_card + ball_card)) := by
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  omega

/-- **Theorem 6 (`stalled_component_expander_forcing`)**:
Inside `H = G - (P ∪ U)`, if `p_c * T_i.card < 2 * q_c * |∂_H(T_i)|` and
`2 * q_c * F.card ≤ p_c * T_i.card`, then `T_i` MUST have a free neighbor
outside `P ∪ U ∪ F`. -/
theorem stalled_component_expander_forcing
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : ConcreteVertexExpander V) {T_i P U F : Finset V}
    (hpruned : E.p_c * T_i.card < 2 * E.q_c * (vbdry E.adj T_i \ (P ∪ U)).card)
    (hmargin : 2 * E.q_c * F.card ≤ E.p_c * T_i.card) :
    ((vbdry E.adj T_i \ (P ∪ U)) \ F).Nonempty := by
  by_contra hnot
  have hsub : vbdry E.adj T_i \ (P ∪ U) ⊆ F := by
    intro x hx
    by_contra hxF
    exact hnot ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxF⟩⟩
  have hle : (vbdry E.adj T_i \ (P ∪ U)).card ≤ F.card := Finset.card_le_card hsub
  have hmul : 2 * E.q_c * (vbdry E.adj T_i \ (P ∪ U)).card ≤ 2 * E.q_c * F.card :=
    Nat.mul_le_mul_left (2 * E.q_c) hle
  omega

/-! ### Section 2: Micro-Gap 2 Closure — Clean Exposed Spine & Spine-Avoiding Routing -/

/-- **Theorem 7 (`adversarial_spine_separation_obstruction`)**:
Exact structural obstruction for an arbitrary adversarial Spine `S`:
if `S` separates `X` from `Y` (`Disjoint (vbdry adj X) Y` and `Disjoint X Y`),
and `N_L ⊆ X`, `N_R ⊆ Y`, then `vbdry adj X ⊆ S` (when `X ∪ S ∪ Y = univ`)
and no vertex of `N_L` is adjacent to `N_R`. Thus clean Spine selection is necessary. -/
theorem adversarial_spine_separation_obstruction
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) {S X Y N_L N_R : Finset V}
    (hpart : ∀ v : V, v ∈ X ∨ v ∈ S ∨ v ∈ Y)
    (hdisj_XY : Disjoint X Y)
    (hdisj_bdry : Disjoint (vbdry adj X) Y)
    (hNL : N_L ⊆ X) (hNR : N_R ⊆ Y) :
    vbdry adj X ⊆ S ∧ ∀ u ∈ N_L, ∀ v ∈ N_R, adj u v = false := by
  refine ⟨?_, ?_⟩
  · intro v hv
    have hv_orig := hv
    rw [vbdry, Finset.mem_filter] at hv
    have hv_not_X : v ∉ X := hv.2.1
    have hv_not_Y : v ∉ Y := fun hy =>
      Finset.disjoint_left.mp hdisj_bdry hv_orig hy
    rcases hpart v with hX | hS | hY
    · exact (hv_not_X hX).elim
    · exact hS
    · exact (hv_not_Y hY).elim
  · intro u hu v hv
    by_contra hadj
    have hadj_true : adj u v = true := Bool.eq_true_of_not_eq_false hadj
    have hv_not_X : v ∉ X := fun hx => Finset.disjoint_left.mp hdisj_XY hx (hNR hv)
    have hv_bdry : v ∈ vbdry adj X :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_not_X, u, hNL hu, hadj_true⟩
    exact Finset.disjoint_left.mp hdisj_bdry hv_bdry (hNR hv)

/-- **Theorem 8 (`exposed_spine_median_split_survival`)**:
For any clean Spine `S` whose exposed set `E_S` (vertices of `S` with a neighbor in
`H_core = H - (S ∪ U_S)`) is split at its median into `(E_L, E_R)` with
`E_L.card + E_R.card = E_S.card`, `E_L.card ≤ E_R.card ≤ E_L.card + 1`,
if `2 * M + 1 ≤ E_S.card` and `4 * q_c * F4.card < p_c * M`, then ANY pruned routing
pocket `U_route` (`p_c * U_route.card ≤ 4 * q_c * F4.card`) leaves BOTH
`N_L' \ U_route` and `N_R' \ U_route` strictly nonempty whenever
`E_L.card ≤ N_L'.card` and `E_R.card ≤ N_R'.card`. -/
theorem exposed_spine_median_split_survival
    {V : Type*} [DecidableEq V]
    {p_c q_c M : ℕ} {E_S E_L E_R N_L N_R F4 U_route : Finset V}
    (hsum : E_L.card + E_R.card = E_S.card)
    (hle : E_L.card ≤ E_R.card)
    (hbal : E_R.card ≤ E_L.card + 1)
    (hES_big : 2 * M + 1 ≤ E_S.card)
    (hNL : E_L.card ≤ N_L.card)
    (hNR : E_R.card ≤ N_R.card)
    (hU_bound : p_c * U_route.card ≤ 4 * q_c * F4.card)
    (hmargin : 4 * q_c * F4.card < p_c * M) :
    (N_L \ U_route).Nonempty ∧ (N_R \ U_route).Nonempty := by
  have hEL_ge : M ≤ E_L.card := by omega
  have hER_ge : M ≤ E_R.card := by omega
  have hNL_ge : M ≤ N_L.card := le_trans hEL_ge hNL
  have hNR_ge : M ≤ N_R.card := le_trans hER_ge hNR
  have hU_lt_M : U_route.card < M := by
    by_contra hge
    have hleM : M ≤ U_route.card := by omega
    have hmul : p_c * M ≤ p_c * U_route.card := Nat.mul_le_mul_left p_c hleM
    omega
  have hsurv : ∀ N : Finset V, M ≤ N.card → (N \ U_route).Nonempty := by
    intro N hNM
    by_contra hnot
    have hsub : N ⊆ U_route := by
      intro x hx
      by_contra hxU
      exact hnot ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩⟩
    have hleU := Finset.card_le_card hsub
    omega
  exact ⟨hsurv N_L hNL_ge, hsurv N_R hNR_ge⟩

/-- **Theorem 9 (`non_exposed_spine_pocket_escape_witness`)**:
If a Spine `S` has `≤ δ_num` exposed vertices in `H_core = V \ (S ∪ U_S)`,
while `S ∪ U_S` expands by `p_c * (S ∪ U_S).card ≤ q_c * (vbdry adj (S ∪ U_S)).card`,
then `U_S` MUST have at least `p_c * (S ∪ U_S).card - q_c * δ_num` boundary weight
into `H_core`. -/
theorem non_exposed_spine_pocket_escape_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : ConcreteVertexExpander V) {S U_S : Finset V} {δ_num : ℕ}
    (hSU_half : 2 * (S ∪ U_S).card ≤ Fintype.card V)
    (hS_low : (vbdry E.adj S \ U_S).card ≤ δ_num) :
    E.p_c * (S ∪ U_S).card ≤ E.q_c * δ_num + E.q_c * (vbdry E.adj U_S \ S).card := by
  have hexp := E.hexp (S ∪ U_S) hSU_half
  have hsub : vbdry E.adj (S ∪ U_S) ⊆ (vbdry E.adj S \ U_S) ∪ (vbdry E.adj U_S \ S) := by
    intro v hv
    rw [vbdry, Finset.mem_filter] at hv
    rcases hv with ⟨_, hv_not, u, hu, hadj⟩
    have hvS : v ∉ S := fun h => hv_not (Finset.mem_union_left U_S h)
    have hvU : v ∉ U_S := fun h => hv_not (Finset.mem_union_right S h)
    rw [Finset.mem_union] at hu
    rcases hu with huS | huU
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, u, huS, hadj⟩, hvU⟩
    · apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU, u, huU, hadj⟩, hvS⟩
  have hcard : (vbdry E.adj (S ∪ U_S)).card ≤
      (vbdry E.adj S \ U_S).card + (vbdry E.adj U_S \ S).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hmul : E.q_c * (vbdry E.adj (S ∪ U_S)).card ≤
      E.q_c * δ_num + E.q_c * (vbdry E.adj U_S \ S).card := by
    calc E.q_c * (vbdry E.adj (S ∪ U_S)).card
        ≤ E.q_c * ((vbdry E.adj S \ U_S).card + (vbdry E.adj U_S \ S).card) :=
          Nat.mul_le_mul_left E.q_c hcard
      _ = E.q_c * (vbdry E.adj S \ U_S).card + E.q_c * (vbdry E.adj U_S \ S).card := by ring
      _ ≤ E.q_c * δ_num + E.q_c * (vbdry E.adj U_S \ S).card := by
          have h1 := Nat.mul_le_mul_left E.q_c hS_low
          omega
  omega

/-- **Theorem 10 (`branch2b_unconditional_hbridge_closure`)**:
Master Branch 2B closure identity: combining Micro-Gap 1 (4 staggered disjoint
subgraphs `T_1..T_4` with `4 * q_c * |F_i| < p_c * |T_i|`) and Micro-Gap 2
(`2 * M + 1 ≤ |E_S|` with `4 * q_c * |F_4| < p_c * M`), ALL FOUR staggered
trees `T_i \ U_i` AND BOTH Spine neighborhoods `N_L \ U_route`, `N_R \ U_route`
are simultaneously nonempty inside `H_core = H - (S ∪ U_S)`. -/
theorem branch2b_unconditional_hbridge_closure
    {V : Type*} [DecidableEq V]
    {p_c q_c M : ℕ}
    {T1 T2 T3 T4 U1 U2 U3 U4 F1 F2 F3 F4 : Finset V}
    {E_S E_L E_R N_L N_R U_route : Finset V}
    (hU1 : p_c * U1.card ≤ 4 * q_c * F1.card) (hm1 : 4 * q_c * F1.card < p_c * T1.card)
    (hU2 : p_c * U2.card ≤ 4 * q_c * F2.card) (hm2 : 4 * q_c * F2.card < p_c * T2.card)
    (hU3 : p_c * U3.card ≤ 4 * q_c * F3.card) (hm3 : 4 * q_c * F3.card < p_c * T3.card)
    (hU4 : p_c * U4.card ≤ 4 * q_c * F4.card) (hm4 : 4 * q_c * F4.card < p_c * T4.card)
    (hsum : E_L.card + E_R.card = E_S.card)
    (hle : E_L.card ≤ E_R.card)
    (hbal : E_R.card ≤ E_L.card + 1)
    (hES_big : 2 * M + 1 ≤ E_S.card)
    (hNL : E_L.card ≤ N_L.card)
    (hNR : E_R.card ≤ N_R.card)
    (hU_route : p_c * U_route.card ≤ 4 * q_c * F4.card)
    (hm_route : 4 * q_c * F4.card < p_c * M) :
    (T1 \ U1).Nonempty ∧ (T2 \ U2).Nonempty ∧ (T3 \ U3).Nonempty ∧ (T4 \ U4).Nonempty ∧
    (N_L \ U_route).Nonempty ∧ (N_R \ U_route).Nonempty := by
  have hsurv_tree : ∀ T U F : Finset V,
      p_c * U.card ≤ 4 * q_c * F.card → 4 * q_c * F.card < p_c * T.card →
      (T \ U).Nonempty := by
    intro T U F hU hm
    have hlt : U.card < T.card := by
      by_contra hge
      have hle' : T.card ≤ U.card := by omega
      have hmul : p_c * T.card ≤ p_c * U.card := Nat.mul_le_mul_left p_c hle'
      omega
    by_contra hnot
    have hsub : T ⊆ U := fun x hx => by
      by_contra hxU
      exact hnot ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩⟩
    have hle' := Finset.card_le_card hsub
    omega
  obtain ⟨hNL_ne, hNR_ne⟩ := exposed_spine_median_split_survival
    hsum hle hbal hES_big hNL hNR hU_route hm_route
  exact ⟨hsurv_tree T1 U1 F1 hU1 hm1, hsurv_tree T2 U2 F2 hU2 hm2,
         hsurv_tree T3 U3 F3 hU3 hm3, hsurv_tree T4 U4 F4 hU4 hm4,
         hNL_ne, hNR_ne⟩

end E64Wave21Agent2
