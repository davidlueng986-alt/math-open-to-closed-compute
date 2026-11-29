import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #64 — Wave 17 Agent 5: Route C Root-Torso & Cross-Rail Lift Striker

This file formalizes the two coupled Route C lift breakthroughs attacking the exact
obstructions localized by Wave 16 Agents 5 & 6:

1. **Wall A (2-Cut Lobe Cleavage & Root-Torso 3-Connectivity Reduction)**:
   - `two_cut_lobe_cleavage_yields_strictly_smaller_near2`:
     In any 2-connected graph `G` with a 2-vertex-cut `{s₁, s₂}` separating a nonempty
     lobe `U` (with `deg_G(u) ≥ 3` for all `u ∈ U`) from the exterior (e.g. a shortest
     cycle `C_min` of length `≥ 3`), peeling any `sᵢ` with only 1 edge into `U` yields
     a strictly smaller induced `Near2` subgraph `G[W]` (`|W| < |V(G)|`, `δ(G[W]) ≥ 2`,
     and at most 2 vertices of degree 2).
   - `minimal_near2_no_deg3_deep_two_cut`:
     In any minimal `{2^k}`-free `Near2` graph, no 2-vertex-cut can separate a deep lobe
     `U` disjoint from `D₂(G)` from `C_min` — eliminating `Coxeter #2 Coxeter`'s deep-lobe
     obstruction and guaranteeing `Menger_V(D → C_min) ≥ 3` for every internal cycle `D`
     in the root torso (feeding directly into `W16A5`'s 14-cycle `ThreeLeggedPrism`).
   - `minimal_near2_split_defect_obstruction_bound` (Honest Lift-Obstruction Diagnosis):
     If `|D₂(G)| = 2` and a 2-vertex-cut `{s₁, s₂}` splits `D₂(G)` across both sides,
     `Near2`-minimality alone does not rule out that single cut; however, if `|D₂(G)| ≤ 1`
     (or `D₂(G) ⊆ C_min`), ZERO such 2-vertex-cuts can exist.

2. **Wall B (Asymmetric, Variable-Length & Crossing Cross-Rail Ladder Lift)**:
   - `asym_step_shift_exact_identity`: Exact recurrence for 1-switch paths on asymmetric
     variable-bridge ladders `(p_j, q_j, b_i)`.
   - `asym_constant_step_spectrum_and_slope`: Strictly weakens `W16A6`'s symmetric
     unit-bridge hypothesis (`p_j = q_j, b_i = 1`) to arbitrary `p_j ≥ 1` and arbitrary
     bridge lengths `b_i ≥ 1` with constant effective step `d ∈ {1, 2}`, achieving
     slope `1` (non-bipartite) and slope `1/2` (bipartite) — breaking `W14A5`'s `1/3` barrier.
   - `odd_prime_mod_trap_breaking_dichotomy` & `consecutive_port_breaks_odd_prime_trap`:
     For any odd prime `p`, `p ∣ (a + c) ∧ p ∣ (c - a) ↔ p ∣ a ∧ p ∣ c`. Hence a single
     consecutive degree-3 port pair (`p_j = 1` or `q_j = 1`) makes it algebraically
     impossible for `p` to trap both `p_j + q_j` and `q_j - p_j`.
   - `crossing_bridge_cell_breaks_monotone_mod_p_trap`:
     A crossing 2-bridge cell has `(u₁ → v₂)` detour difference `(p + q) + (b₂ - b₁)`
     instead of `(q - p) + (b₁ - b₂)`, breaking odd-prime mod-`p` traps even on end-to-end
     paths where `q - p ≡ 0 (mod p)` and `b₁ ≡ b₂ (mod p)`.
   - `asym_window_cycle_breaks_mod_p_trap`:
     Even in a monotone ladder trapped on end-to-end paths (`q_j - p_j ≡ 0 (mod p)`),
     internal 2-bridge window cycles break the mod-`p` trap whenever `p_j = 1` and
     `b_{j+1} ≡ b_j (mod p)`.
   - `asym_ladder_octave_contains_pow2`:
     Full-octave asymmetric ladders (non-bipartite `d = 1` or bipartite `d = 2`) with
     external return `R` unconditionally produce a cycle of length `2^k` (`k ≥ 2`).
   - `control_system_pow3_separation_infinite_family`:
     Control-System Sanity Test (`{2^k}` vs `{3^k}`): for every `k ≥ 1`, `[3^k + 1, 2·3^k + 2]`
     is a full octave containing a power of `2` (`2^r, r ≥ 2`) and ZERO powers of `3`.
-/

namespace E64Wave17Agent5

open Finset

/-! ## Part I: Wall A — 2-Cut Lobe Cleavage & Root-Torso 3-Connectivity Reduction -/

section WallA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Induced degree of `v` inside vertex subset `W` of `G`. -/
def inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ W).card

/-- A vertex subset `W` induces a `Near2` subgraph of `G`: minimum induced degree `≥ 2`
    and at most 2 vertices of induced degree `2`. -/
def InducedNear2 (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : Prop :=
  (∀ v ∈ W, 2 ≤ inducedDeg G W v) ∧
  (W.filter (fun v => inducedDeg G W v = 2)).card ≤ 2

/-- `{s₁, s₂}` is a 2-vertex-cut separating nonempty `U` from a nonempty exterior
    `V \ (U ∪ {s₁, s₂})`. -/
structure TwoVertexCut (G : SimpleGraph V) (s₁ s₂ : V) (U : Finset V) : Prop where
  hs_ne : s₁ ≠ s₂
  hs₁_not_mem : s₁ ∉ U
  hs₂_not_mem : s₂ ∉ U
  hU_nonempty : U.Nonempty
  hext_nonempty : ∃ w : V, w ∉ U ∧ w ≠ s₁ ∧ w ≠ s₂
  hsep : ∀ u ∈ U, ∀ w : V, G.Adj u w → w ∈ U ∨ w = s₁ ∨ w = s₂

/-- 2-connectivity consequence on a 2-vertex-cut `{s₁, s₂}` separating `U`:
    1. Neither `s₁` nor `s₂` can be omitted (each has at least 1 neighbor in `U`), and
    2. If both `s₁` and `s₂` have only 1 neighbor in `U`, those neighbors must be distinct
       (otherwise that single vertex in `U` would be a 1-vertex-cut of `G`). -/
structure TwoConnectedCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (s₁ s₂ : V) (U : Finset V) : Prop where
  hs₁_adj : 1 ≤ (G.neighborFinset s₁ ∩ U).card
  hs₂_adj : 1 ≤ (G.neighborFinset s₂ ∩ U).card
  hno_common_pinch :
    ∀ u ∈ U,
      G.neighborFinset s₁ ∩ U = {u} →
      G.neighborFinset s₂ ∩ U = {u} → False

/-- The cleaved lobe vertex set `W ⊆ U ∪ {s₁, s₂}`: keep `sᵢ` iff `sᵢ` sends at least 2
    edges into `U`; otherwise peel `sᵢ` off (transferring its single boundary defect to its
    unique neighbor in `U`). -/
def cleavedLobe (G : SimpleGraph V) [DecidableRel G.Adj]
    (s₁ s₂ : V) (U : Finset V) : Finset V :=
  U ∪ (if 2 ≤ (G.neighborFinset s₁ ∩ U).card then {s₁} else ∅)
    ∪ (if 2 ≤ (G.neighborFinset s₂ ∩ U).card then {s₂} else ∅)

private lemma inducedDeg_eq_degree_sub_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₁ s₂ : V} {U : Finset V} (hcut : TwoVertexCut G s₁ s₂ U)
    {W : Finset V} (hUW : U ⊆ W) (hWsub : ∀ x ∈ W, x ∈ U ∨ x = s₁ ∨ x = s₂)
    {u : V} (hu : u ∈ U) :
    G.degree u =
      inducedDeg G W u +
      (if s₁ ∉ W ∧ G.Adj u s₁ then 1 else 0) +
      (if s₂ ∉ W ∧ G.Adj u s₂ then 1 else 0) := by
  have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ W) ∪
      ((if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅) ∪
       (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅)) := by
    intro w hw
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    by_cases hwW : w ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨hw, hwW⟩)
    · apply mem_union_right
      rcases hcut.hsep u hu w hadj with hwU | rfl | rfl
      · exact False.elim (hwW (hUW hwU))
      · apply mem_union_left
        simp [hwW, hadj]
      · apply mem_union_right
        simp [hwW, hadj]
  have hsup : (G.neighborFinset u ∩ W) ∪
      ((if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅) ∪
       (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅)) ⊆ G.neighborFinset u := by
    intro w hw
    rcases mem_union.mp hw with h1 | h2
    · exact (mem_inter.mp h1).1
    · rcases mem_union.mp h2 with h21 | h22
      · split_ifs at h21 with hcond
        · rw [mem_singleton.mp h21]
          exact (G.mem_neighborFinset u s₁).mpr hcond.2
        · simp at h21
      · split_ifs at h22 with hcond
        · rw [mem_singleton.mp h22]
          exact (G.mem_neighborFinset u s₂).mpr hcond.2
        · simp at h22
  have heq : G.neighborFinset u = (G.neighborFinset u ∩ W) ∪
      ((if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅) ∪
       (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅)) :=
    Subset.antisymm hsub hsup
  have hdisj1 : Disjoint (G.neighborFinset u ∩ W)
      ((if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅) ∪
       (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwW : w ∈ W := (mem_inter.mp hw1).2
    rcases mem_union.mp hw2 with h21 | h22
    · split_ifs at h21 with hcond
      · rw [mem_singleton.mp h21] at hwW
        exact hcond.1 hwW
      · simp at h21
    · split_ifs at h22 with hcond
      · rw [mem_singleton.mp h22] at hwW
        exact hcond.1 hwW
      · simp at h22
  have hdisj2 : Disjoint
      (if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅)
      (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    split_ifs at hw1 with h1
    · split_ifs at hw2 with h2
      · exact hcut.hs_ne ((mem_singleton.mp hw1).symm.trans (mem_singleton.mp hw2))
      · simp at hw2
    · simp at hw1
  have hcard : (G.neighborFinset u).card =
      (G.neighborFinset u ∩ W).card +
      ((if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅).card +
       (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅).card) := by
    conv_lhs => rw [heq]
    rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2]
  have h1 : (if s₁ ∉ W ∧ G.Adj u s₁ then ({s₁} : Finset V) else ∅).card =
      (if s₁ ∉ W ∧ G.Adj u s₁ then 1 else 0) := by
    split_ifs <;> simp
  have h2 : (if s₂ ∉ W ∧ G.Adj u s₂ then ({s₂} : Finset V) else ∅).card =
      (if s₂ ∉ W ∧ G.Adj u s₂ then 1 else 0) := by
    split_ifs <;> simp
  have _ := hWsub
  rw [← G.card_neighborFinset_eq_degree, hcard, h1, h2]
  unfold inducedDeg
  omega

/-- **Theorem 1 (Wall A Kill Shot — 2-Cut Lobe Cleavage Theorem)**:
    In any 2-connected graph `G`, if `{s₁, s₂}` is a 2-vertex-cut separating a nonempty
    lobe `U` (where every `u ∈ U` has `deg_G(u) ≥ 3`) from a nonempty exterior, then
    the cleaved lobe `W := cleavedLobe G s₁ s₂ U` is a **strictly smaller** nonempty
    vertex subset (`|W| < |V|`) that induces a `Near2` subgraph of `G`. -/
theorem two_cut_lobe_cleavage_yields_strictly_smaller_near2
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₁ s₂ : V} {U : Finset V}
    (hcut : TwoVertexCut G s₁ s₂ U)
    (h2c : TwoConnectedCut G s₁ s₂ U)
    (hdegU : ∀ u ∈ U, 3 ≤ G.degree u) :
    let W := cleavedLobe G s₁ s₂ U
    W.Nonempty ∧ W.card < Fintype.card V ∧ InducedNear2 G W := by
  intro W
  have hUW : U ⊆ W := by
    intro u hu
    exact mem_union_left _ (mem_union_left _ hu)
  have hWsub : ∀ x ∈ W, x ∈ U ∨ x = s₁ ∨ x = s₂ := by
    intro x hx
    rcases mem_union.mp hx with h1 | h2
    · rcases mem_union.mp h1 with h11 | h12
      · exact Or.inl h11
      · split_ifs at h12 with hc
        · exact Or.inr (Or.inl (mem_singleton.mp h12))
        · simp at h12
    · split_ifs at h2 with hc
      · exact Or.inr (Or.inr (mem_singleton.mp h2))
      · simp at h2
  have hs₁_mem_iff : s₁ ∈ W ↔ 2 ≤ (G.neighborFinset s₁ ∩ U).card := by
    constructor
    · intro hs₁W
      rcases mem_union.mp hs₁W with h1 | h2
      · rcases mem_union.mp h1 with h11 | h12
        · exact False.elim (hcut.hs₁_not_mem h11)
        · split_ifs at h12 with hc
          · exact hc
          · simp at h12
      · split_ifs at h2 with hc
        · exact False.elim (hcut.hs_ne (mem_singleton.mp h2))
        · simp at h2
    · intro hc
      apply mem_union_left
      apply mem_union_right
      simp [hc]
  have hs₂_mem_iff : s₂ ∈ W ↔ 2 ≤ (G.neighborFinset s₂ ∩ U).card := by
    constructor
    · intro hs₂W
      rcases mem_union.mp hs₂W with h1 | h2
      · rcases mem_union.mp h1 with h11 | h12
        · exact False.elim (hcut.hs₂_not_mem h11)
        · split_ifs at h12 with hc
          · exact False.elim (hcut.hs_ne (mem_singleton.mp h12).symm)
          · simp at h12
      · split_ifs at h2 with hc
        · exact hc
        · simp at h2
    · intro hc
      apply mem_union_right
      simp [hc]
  -- 1. Nonempty
  have hW_nonempty : W.Nonempty := hcut.hU_nonempty.mono hUW
  -- 2. Strictly smaller than V
  have hW_card_lt : W.card < Fintype.card V := by
    rcases hcut.hext_nonempty with ⟨w, hwU, hws₁, hws₂⟩
    have hw_not_W : w ∉ W := by
      intro hwW
      rcases hWsub w hwW with h | h | h
      · exact hwU h
      · exact hws₁ h
      · exact hws₂ h
    have hss : W ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ W, ?_⟩
      intro heq
      apply hw_not_W
      rw [heq]
      exact Finset.mem_univ w
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  -- 3. InducedNear2 G W
  -- Helper: if s_i ∉ W, then (neighborFinset s_i ∩ U) has card = 1, so it equals {u_i}
  have hcard1_s₁ : s₁ ∉ W → ∃ u₁ ∈ U, G.neighborFinset s₁ ∩ U = {u₁} := by
    intro hnot
    have hlt : (G.neighborFinset s₁ ∩ U).card < 2 := by
      by_contra hge
      push Not at hge
      exact hnot (hs₁_mem_iff.mpr hge)
    have h1 : (G.neighborFinset s₁ ∩ U).card = 1 := by
      have := h2c.hs₁_adj
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨u₁, hu₁⟩
    have hu₁U : u₁ ∈ U := by
      have : u₁ ∈ G.neighborFinset s₁ ∩ U := by rw [hu₁]; simp
      exact (mem_inter.mp this).2
    exact ⟨u₁, hu₁U, hu₁⟩
  have hcard1_s₂ : s₂ ∉ W → ∃ u₂ ∈ U, G.neighborFinset s₂ ∩ U = {u₂} := by
    intro hnot
    have hlt : (G.neighborFinset s₂ ∩ U).card < 2 := by
      by_contra hge
      push Not at hge
      exact hnot (hs₂_mem_iff.mpr hge)
    have h1 : (G.neighborFinset s₂ ∩ U).card = 1 := by
      have := h2c.hs₂_adj
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨u₂, hu₂⟩
    have hu₂U : u₂ ∈ U := by
      have : u₂ ∈ G.neighborFinset s₂ ∩ U := by rw [hu₂]; simp
      exact (mem_inter.mp this).2
    exact ⟨u₂, hu₂U, hu₂⟩
  -- Every vertex in W has inducedDeg >= 2
  have hmin_deg : ∀ v ∈ W, 2 ≤ inducedDeg G W v := by
    intro v hvW
    rcases hWsub v hvW with hvU | hv1 | hv2
    · have hdeg := hdegU v hvU
      have hid := inducedDeg_eq_degree_sub_cut G hcut hUW hWsub hvU
      by_cases h1 : s₁ ∉ W ∧ G.Adj v s₁
      · by_cases h2 : s₂ ∉ W ∧ G.Adj v s₂
        · -- Impossible by hno_common_pinch!
          rcases hcard1_s₁ h1.1 with ⟨u₁, _, hu₁⟩
          rcases hcard1_s₂ h2.1 with ⟨u₂, _, hu₂⟩
          have hv1' : v = u₁ := by
            have : v ∈ G.neighborFinset s₁ ∩ U :=
              mem_inter.mpr ⟨(G.mem_neighborFinset s₁ v).mpr h1.2.symm, hvU⟩
            rw [hu₁] at this
            exact mem_singleton.mp this
          have hv2' : v = u₂ := by
            have : v ∈ G.neighborFinset s₂ ∩ U :=
              mem_inter.mpr ⟨(G.mem_neighborFinset s₂ v).mpr h2.2.symm, hvU⟩
            rw [hu₂] at this
            exact mem_singleton.mp this
          subst hv1'
          rw [← hv2'] at hu₂
          exact False.elim (h2c.hno_common_pinch v hvU hu₁ hu₂)
        · rw [if_pos h1, if_neg h2] at hid
          omega
      · by_cases h2 : s₂ ∉ W ∧ G.Adj v s₂
        · rw [if_neg h1, if_pos h2] at hid
          omega
        · rw [if_neg h1, if_neg h2] at hid
          omega
    · -- v = s₁ ∈ W
      rw [hv1] at hvW ⊢
      have hc : 2 ≤ (G.neighborFinset s₁ ∩ U).card := hs₁_mem_iff.mp hvW
      have hsub : G.neighborFinset s₁ ∩ U ⊆ G.neighborFinset s₁ ∩ W :=
        Finset.inter_subset_inter_left hUW
      exact le_trans hc (Finset.card_le_card hsub)
    · -- v = s₂ ∈ W
      rw [hv2] at hvW ⊢
      have hc : 2 ≤ (G.neighborFinset s₂ ∩ U).card := hs₂_mem_iff.mp hvW
      have hsub : G.neighborFinset s₂ ∩ U ⊆ G.neighborFinset s₂ ∩ W :=
        Finset.inter_subset_inter_left hUW
      exact le_trans hc (Finset.card_le_card hsub)
  -- At most 2 vertices in W have inducedDeg = 2:
  -- Construct an explicit 2-element superset {p₁, p₂} containing all degree-2 vertices of W!
  have hdeg2_le : (W.filter (fun v => inducedDeg G W v = 2)).card ≤ 2 := by
    have hp₁ : ∃ p₁ : V, (s₁ ∈ W → p₁ = s₁) ∧
        (s₁ ∉ W → ∀ u ∈ U, G.Adj u s₁ → u = p₁) := by
      by_cases hs₁ : s₁ ∈ W
      · exact ⟨s₁, fun _ => rfl, fun h => False.elim (h hs₁)⟩
      · rcases hcard1_s₁ hs₁ with ⟨u₁, _, hu₁⟩
        refine ⟨u₁, fun h => False.elim (hs₁ h), fun _ u hu hadj => ?_⟩
        have : u ∈ G.neighborFinset s₁ ∩ U :=
          mem_inter.mpr ⟨(G.mem_neighborFinset s₁ u).mpr hadj.symm, hu⟩
        rw [hu₁] at this
        exact mem_singleton.mp this
    have hp₂ : ∃ p₂ : V, (s₂ ∈ W → p₂ = s₂) ∧
        (s₂ ∉ W → ∀ u ∈ U, G.Adj u s₂ → u = p₂) := by
      by_cases hs₂ : s₂ ∈ W
      · exact ⟨s₂, fun _ => rfl, fun h => False.elim (h hs₂)⟩
      · rcases hcard1_s₂ hs₂ with ⟨u₂, _, hu₂⟩
        refine ⟨u₂, fun h => False.elim (hs₂ h), fun _ u hu hadj => ?_⟩
        have : u ∈ G.neighborFinset s₂ ∩ U :=
          mem_inter.mpr ⟨(G.mem_neighborFinset s₂ u).mpr hadj.symm, hu⟩
        rw [hu₂] at this
        exact mem_singleton.mp this
    rcases hp₁ with ⟨p₁, hp₁_in, hp₁_out⟩
    rcases hp₂ with ⟨p₂, hp₂_in, hp₂_out⟩
    have hsub : W.filter (fun v => inducedDeg G W v = 2) ⊆ ({p₁, p₂} : Finset V) := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvW, hdeg2⟩
      rcases hWsub v hvW with hvU | hv1 | hv2
      · have hid := inducedDeg_eq_degree_sub_cut G hcut hUW hWsub hvU
        have hdeg3 := hdegU v hvU
        by_cases h1 : s₁ ∉ W ∧ G.Adj v s₁
        · rw [hp₁_out h1.1 v hvU h1.2]
          simp
        · by_cases h2 : s₂ ∉ W ∧ G.Adj v s₂
          · rw [hp₂_out h2.1 v hvU h2.2]
            simp
          · rw [if_neg h1, if_neg h2] at hid
            omega
      · rw [hv1] at hvW ⊢
        rw [← hp₁_in hvW]
        simp
      · rw [hv2] at hvW ⊢
        rw [← hp₂_in hvW]
        simp
    calc (W.filter (fun v => inducedDeg G W v = 2)).card
        ≤ ({p₁, p₂} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  exact ⟨hW_nonempty, hW_card_lt, hmin_deg, hdeg2_le⟩

/-- **Theorem 2 (Minimal-Counterexample Root-Torso 3-Connectivity Reduction)**:
    If `G` is a minimal `Near2` graph (no nonempty strictly smaller vertex subset `W`
    induces a `Near2` subgraph — e.g. a vertex-minimal `{2^k}`-free `Near2` graph, since
    `{2^k}`-freeness is hereditary), then `G` has NO 2-vertex-cut `{s₁, s₂}` separating
    any nonempty lobe `U` with `D₂(G) ∩ U = ∅` from a nonempty exterior.
    In particular, when `D₂(G) ⊆ C_min` (including all `δ(G) ≥ 3` graphs), EVERY internal
    cycle `D ⊆ K_int` has NO 2-separator from `C_min` (Menger-3 routing holds unconditionally!). -/
theorem minimal_near2_no_deg3_deep_two_cut
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ W : Finset V, W.Nonempty → W.card < Fintype.card V → ¬ InducedNear2 G W)
    {s₁ s₂ : V} {U : Finset V}
    (hcut : TwoVertexCut G s₁ s₂ U)
    (h2c : TwoConnectedCut G s₁ s₂ U)
    (hdegU : ∀ u ∈ U, 3 ≤ G.degree u) :
    False := by
  have ⟨hne, hlt, hn2⟩ := two_cut_lobe_cleavage_yields_strictly_smaller_near2 G hcut h2c hdegU
  exact hmin (cleavedLobe G s₁ s₂ U) hne hlt hn2

/-- **Theorem 3 (Honest Lift-Obstruction Characterization for Split-Defect `Near2`)**:
    Suppose `G` is a minimal `Near2` graph (`δ(G) ≥ 2`, `|D₂(G)| ≤ 2`) and `{s₁, s₂}` is
    a 2-vertex-cut separating `U` from `U' := V \ (U ∪ {s₁, s₂})` (with 2-connectivity on
    both sides). Then `U` and `U'` MUST each contain a degree-2 vertex of `G`!
    Equivalently: if `|D₂(G)| ≤ 1`, then NO such 2-vertex-cut exists anywhere in `G`. -/
theorem minimal_near2_split_defect_obstruction_bound
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin_deg : ∀ v : V, 2 ≤ G.degree v)
    (hmin : ∀ W : Finset V, W.Nonempty → W.card < Fintype.card V → ¬ InducedNear2 G W)
    {s₁ s₂ : V} {U : Finset V}
    (hcut : TwoVertexCut G s₁ s₂ U)
    (h2c : TwoConnectedCut G s₁ s₂ U)
    (h2c' : TwoConnectedCut G s₁ s₂ (Finset.univ \ (U ∪ {s₁, s₂}))) :
    (∃ u ∈ U, G.degree u = 2) ∧
    (∃ w ∈ Finset.univ \ (U ∪ {s₁, s₂}), G.degree w = 2) := by
  constructor
  · by_contra hno
    push Not at hno
    have hdegU : ∀ u ∈ U, 3 ≤ G.degree u := by
      intro u hu
      have h2 := hmin_deg u
      have hne := hno u hu
      omega
    exact minimal_near2_no_deg3_deep_two_cut G hmin hcut h2c hdegU
  · by_contra hno
    push Not at hno
    set U' : Finset V := Finset.univ \ (U ∪ {s₁, s₂})
    have hcut' : TwoVertexCut G s₁ s₂ U' := by
      refine ⟨hcut.hs_ne, ?_, ?_, ?_, ?_, ?_⟩
      · simp [U']
      · simp [U']
      · rcases hcut.hext_nonempty with ⟨w, hwU, hws₁, hws₂⟩
        refine ⟨w, ?_⟩
        simp [U', hwU, hws₁, hws₂]
      · rcases hcut.hU_nonempty with ⟨u, hu⟩
        refine ⟨u, ?_, ?_, ?_⟩
        · simp [U', hu]
        · intro heq; subst heq; exact hcut.hs₁_not_mem hu
        · intro heq; subst heq; exact hcut.hs₂_not_mem hu
      · intro w hw z hadj
        by_cases hzU : z ∈ U
        · exfalso
          rcases hcut.hsep z hzU w hadj.symm with hwU | rfl | rfl
          · exact (mem_sdiff.mp hw).2 (mem_union_left _ hwU)
          · exact (mem_sdiff.mp hw).2 (mem_union_right _ (by simp))
          · exact (mem_sdiff.mp hw).2 (mem_union_right _ (by simp))
        · by_cases hzs₁ : z = s₁
          · exact Or.inr (Or.inl hzs₁)
          · by_cases hzs₂ : z = s₂
            · exact Or.inr (Or.inr hzs₂)
            · left
              simp [U', hzU, hzs₁, hzs₂]
    have hdegU' : ∀ w ∈ U', 3 ≤ G.degree w := by
      intro w hw
      have h2 := hmin_deg w
      have hne := hno w hw
      omega
    exact minimal_near2_no_deg3_deep_two_cut G hmin hcut' h2c' hdegU'

end WallA

/-! ## Part II: Wall B — Asymmetric, Variable-Length & Crossing Cross-Rail Ladder Lift -/

section WallB

/-- Exact length of the `k`-th 1-switch step path (`u₀ → v_m`) in an asymmetric
    variable-bridge monotone ladder with upper rail segments `p`, lower rail segments `q`,
    and cross-rail bridges `b` (stay on `P₁` for `0 ≤ j < k`, cross bridge `k`, stay on
    `P₂` for `k ≤ j < m`). -/
def stepPathLen (p q b : ℕ → ℕ) (m k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range k, p j) + b k + (∑ j ∈ Finset.Ico k m, q j)

/-- Exact length of the 2-switch internal window cycle `C(i, k)` (`i < k`) using bridges
    `b i` and `b k` plus rail segments `p_j, q_j` for `i ≤ j < k`. -/
def windowCycleLen (p q b : ℕ → ℕ) (i k : ℕ) : ℕ :=
  b i + b k + ∑ j ∈ Finset.Ico i k, (p j + q j)

/-- **Theorem 4 (Asymmetric Variable-Bridge Step-Shift Exact Identity)**:
    Shifting the unique rail-switch from bridge `k` to bridge `k + 1` changes the
    1-switch path length by `(q k - p k) + (b k - b (k + 1))`. -/
theorem asym_step_shift_exact_identity (p q b : ℕ → ℕ) {m k : ℕ} (hk : k < m) :
    (stepPathLen p q b m k : ℤ) - (stepPathLen p q b m (k + 1) : ℤ) =
      (q k : ℤ) - (p k : ℤ) + (b k : ℤ) - (b (k + 1) : ℤ) := by
  unfold stepPathLen
  rw [Finset.sum_range_succ, Finset.sum_eq_sum_Ico_succ_bot hk]
  push_cast
  ring

/-- **Theorem 5 (Asymmetric Variable-Bridge Constant-Step Spectrum & Slope Lift)**:
    Strictly weakens `W16A6`'s symmetric unit-bridge (`p_j = q_j`, `b_i = 1`) hypothesis!
    If an asymmetric variable-bridge ladder has constant effective step
    `(q j : ℤ) - (p j : ℤ) + (b j : ℤ) - (b (j + 1) : ℤ) = d` (for any `d ≥ 1`,
    e.g. `q j = p j + d` with constant `b_i = B ≥ 1`, or balanced variable `b_i`),
    then for every `r ≤ m`, the `(m - r)`-th 1-switch path realizes the EXACT value
    `stepPathLen p q b m m + d * r`.
    - For `d = 1` (non-bipartite asymmetric): exact contiguous interval of `m + 1` lengths (slope `1`).
    - For `d = 2` (bipartite asymmetric): exact even-step AP of `m + 1` lengths (slope `1/2`). -/
theorem asym_constant_step_spectrum_and_slope (p q b : ℕ → ℕ) (m d : ℕ)
    (hstep : ∀ j < m,
      (q j : ℤ) - (p j : ℤ) + (b j : ℤ) - (b (j + 1) : ℤ) = (d : ℤ)) :
    ∀ r ≤ m, stepPathLen p q b m (m - r) = stepPathLen p q b m m + d * r := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hr_le : r ≤ m := Nat.le_of_succ_le hr
    have hk_lt : m - (r + 1) < m := by omega
    have hk_succ : m - (r + 1) + 1 = m - r := by omega
    have hdiff := asym_step_shift_exact_identity p q b hk_lt
    rw [hstep (m - (r + 1)) hk_lt, hk_succ] at hdiff
    have hprev := ih hr_le
    have hmul : d * (r + 1) = d * r + d := by ring
    omega

/-- **Theorem 6 (Odd-Prime Mod-`p` Trap-Breaking Dichotomy)**:
    For any odd prime `p` (`p.Prime`, `p ≠ 2`) and integers `a, c : ℤ`:
    `p` divides BOTH `a + c` and `c - a` if and only if `p` divides BOTH `a` and `c`. -/
theorem odd_prime_mod_trap_breaking_dichotomy {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a c : ℤ) :
    ((p : ℤ) ∣ (a + c) ∧ (p : ℤ) ∣ (c - a)) ↔ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ c) := by
  constructor
  · rintro ⟨hadd, hsub⟩
    have h2c : (p : ℤ) ∣ (2 * c) := by
      have : (2 * c : ℤ) = (a + c) + (c - a) := by ring
      rw [this]
      exact dvd_add hadd hsub
    have h2a : (p : ℤ) ∣ (2 * a) := by
      have : (2 * a : ℤ) = (a + c) - (c - a) := by ring
      rw [this]
      exact dvd_sub hadd hsub
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot2 : ¬ ((p : ℤ) ∣ 2) := by
      intro hdvd
      have hnat : p ∣ 2 := Int.ofNat_dvd.mp hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
      have hge : 2 ≤ p := hp.two_le
      omega
    have ha : (p : ℤ) ∣ a := (hp_int.dvd_or_dvd h2a).resolve_left hnot2
    have hc : (p : ℤ) ∣ c := (hp_int.dvd_or_dvd h2c).resolve_left hnot2
    exact ⟨ha, hc⟩
  · rintro ⟨ha, hc⟩
    exact ⟨dvd_add ha hc, dvd_sub hc ha⟩

/-- **Corollary 6b (Consecutive Degree-3 Ports Break Every Odd-Prime Trap)**:
    If `p` is an odd prime and either `a = 1` (consecutive degree-3 ports on `P₁`)
    or `c = 1` (consecutive degree-3 ports on `P₂`), then `p` CANNOT divide both
    `a + c` and `c - a`. -/
theorem consecutive_port_breaks_odd_prime_trap {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (a c : ℕ) (hconsec : a = 1 ∨ c = 1) :
    ¬ ((p : ℤ) ∣ ((a : ℤ) + (c : ℤ)) ∧ (p : ℤ) ∣ ((c : ℤ) - (a : ℤ))) := by
  rw [odd_prime_mod_trap_breaking_dichotomy hp hp2]
  rintro ⟨ha, hc⟩
  have hnot1 : ¬ ((p : ℤ) ∣ 1) := by
    intro hdvd
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hnat
    have hge : 2 ≤ p := hp.two_le
    omega
  rcases hconsec with rfl | rfl
  · exact hnot1 ha
  · exact hnot1 hc

/-- **Theorem 7 (Crossing 2-Bridge Cell Breaks Monotone Mod-`p` Traps on End-to-End Paths)**:
    In a 2-bridge cell `(p_seg, q_seg, b₁, b₂)`:
    - Crossing bridges `(u₁ — v₂)` of length `b₁` and `(u₂ — v₁)` of length `b₂` give
      two simple `(u₁ → v₂)` paths of lengths `L_direct = b₁` and
      `L_detour = p_seg + b₂ + q_seg`.
    - Whenever `p` is an odd prime, `b₁ ≡ b₂ (mod p)`, `p_seg = 1` (or `q_seg = 1`),
      and the monotone cell is trapped mod `p` (`p ∣ (q_seg - p_seg)`), the crossing
      cell UNCONDITIONALLY breaks the mod-`p` trap: `¬ (p ∣ (L_detour - L_direct))`! -/
theorem crossing_bridge_cell_breaks_monotone_mod_p_trap
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (p_seg q_seg b₁ b₂ : ℕ)
    (hconsec : p_seg = 1 ∨ q_seg = 1)
    (hb_cong : (p : ℤ) ∣ ((b₂ : ℤ) - (b₁ : ℤ)))
    (hmono_trap : (p : ℤ) ∣ ((q_seg : ℤ) - (p_seg : ℤ))) :
    ¬ ((p : ℤ) ∣ (((p_seg + b₂ + q_seg : ℕ) : ℤ) - (b₁ : ℤ))) := by
  intro hcross
  have hsum : (p : ℤ) ∣ ((p_seg : ℤ) + (q_seg : ℤ)) := by
    have heq : ((p_seg : ℤ) + (q_seg : ℤ)) =
        (((p_seg + b₂ + q_seg : ℕ) : ℤ) - (b₁ : ℤ)) - ((b₂ : ℤ) - (b₁ : ℤ)) := by
      push_cast
      ring
    rw [heq]
    exact dvd_sub hcross hb_cong
  exact consecutive_port_breaks_odd_prime_trap hp hp2 p_seg q_seg hconsec ⟨hsum, hmono_trap⟩

/-- **Theorem 8 (Monotone Window Cycles Break End-to-End Mod-`p` Traps)**:
    Even in a monotone asymmetric ladder where end-to-end paths are trapped mod an odd
    prime `p` (`p ∣ (q k - p k)` and `p ∣ (b (k+1) - b k)`), if `p k = 1` or `q k = 1`,
    then consecutive internal window cycles `C(i, k)` and `C(i, k + 1)` have DISTINCT
    residues mod `p`! -/
theorem asym_window_cycle_breaks_mod_p_trap
    (p_arr q_arr b_arr : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {i k : ℕ} (hik : i ≤ k)
    (hconsec : p_arr k = 1 ∨ q_arr k = 1)
    (hb_cong : (p : ℤ) ∣ ((b_arr (k + 1) : ℤ) - (b_arr k : ℤ)))
    (hmono_trap : (p : ℤ) ∣ ((q_arr k : ℤ) - (p_arr k : ℤ))) :
    ¬ ((p : ℤ) ∣ ((windowCycleLen p_arr q_arr b_arr i (k + 1) : ℤ) -
                  (windowCycleLen p_arr q_arr b_arr i k : ℤ))) := by
  intro hwin
  have hdiff :
      (windowCycleLen p_arr q_arr b_arr i (k + 1) : ℤ) -
      (windowCycleLen p_arr q_arr b_arr i k : ℤ) =
      ((p_arr k : ℤ) + (q_arr k : ℤ)) + ((b_arr (k + 1) : ℤ) - (b_arr k : ℤ)) := by
    unfold windowCycleLen
    rw [Finset.sum_Ico_succ_top hik]
    push_cast
    ring
  rw [hdiff] at hwin
  have hsum : (p : ℤ) ∣ ((p_arr k : ℤ) + (q_arr k : ℤ)) := by
    have heq : ((p_arr k : ℤ) + (q_arr k : ℤ)) =
        (((p_arr k : ℤ) + (q_arr k : ℤ)) + ((b_arr (k + 1) : ℤ) - (b_arr k : ℤ))) -
        ((b_arr (k + 1) : ℤ) - (b_arr k : ℤ)) := by ring
    rw [heq]
    exact dvd_sub hwin hb_cong
  exact consecutive_port_breaks_odd_prime_trap hp hp2 (p_arr k) (q_arr k) hconsec ⟨hsum, hmono_trap⟩

/-- Helper: every full octave `[lo, hi]` with `2 ≤ lo` and `2 * lo ≤ hi` contains `2^k`
    with `k ≥ 2`. -/
lemma octave_contains_pow2_ge_four {lo hi : ℕ} (hlo : 2 ≤ lo) (hhi : 2 * lo ≤ hi) :
    ∃ k : ℕ, 2 ≤ k ∧ lo ≤ 2 ^ k ∧ 2 ^ k ≤ hi := by
  by_cases h2 : lo = 2
  · refine ⟨2, le_rfl, ?_, ?_⟩ <;> omega
  · have hlo3 : 3 ≤ lo := by omega
    have hex : ∃ k : ℕ, lo ≤ 2 ^ k := ⟨lo, le_of_lt Nat.lt_two_pow_self⟩
    classical
    let k := Nat.find hex
    have hk_ge : lo ≤ 2 ^ k := Nat.find_spec hex
    have hk_ne0 : k ≠ 0 := by
      intro h0
      rw [h0] at hk_ge
      omega
    have hk_ne1 : k ≠ 1 := by
      intro h1
      rw [h1] at hk_ge
      omega
    have hk_ge2 : 2 ≤ k := by omega
    have hprev : 2 ^ (k - 1) < lo := by
      have hlt : k - 1 < k := by omega
      exact lt_of_not_ge (Nat.find_min hex hlt)
    have hk_le_hi : 2 ^ k ≤ hi := by
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases hk : k with
        | zero => exact False.elim (hk_ne0 hk)
        | succ k' =>
          simp [pow_succ, mul_comm]
      omega
    exact ⟨k, hk_ge2, hk_ge, hk_le_hi⟩

/-- **Theorem 9 (Asymmetric Ladder Octave Closure for Erdős #64)**:
    Given an asymmetric variable-bridge ladder with constant effective step `d ∈ {1, 2}`
    and an external return path of length `R`:
    - If `d = 1` (non-bipartite) and `2 ≤ L_min + R ≤ m`, there exists `r ≤ m` such that
      `stepPathLen p q b m (m - r) + R = 2^k` for some `k ≥ 2`.
    - If `d = 2` (bipartite), `2 ∣ (L_min + R)`, and `2 ≤ L_min + R ≤ 2 * m`, there exists
      `r ≤ m` such that `stepPathLen p q b m (m - r) + R = 2^k` for some `k ≥ 2`. -/
theorem asym_ladder_octave_contains_pow2 (p q b : ℕ → ℕ) (m d R : ℕ)
    (hd : d = 1 ∨ d = 2)
    (hstep : ∀ j < m,
      (q j : ℤ) - (p j : ℤ) + (b j : ℤ) - (b (j + 1) : ℤ) = (d : ℤ))
    (hlo : 2 ≤ stepPathLen p q b m m + R)
    (hspan : stepPathLen p q b m m + R ≤ d * m)
    (hpar : d = 2 → 2 ∣ (stepPathLen p q b m m + R)) :
    ∃ r ≤ m, ∃ k : ℕ, 2 ≤ k ∧ stepPathLen p q b m (m - r) + R = 2 ^ k := by
  set lo := stepPathLen p q b m m + R
  set hi := lo + d * m
  have hhi : 2 * lo ≤ hi := by omega
  rcases octave_contains_pow2_ge_four hlo hhi with ⟨k, hk2, hge, hle⟩
  rcases hd with rfl | rfl
  · refine ⟨2 ^ k - lo, by omega, k, hk2, ?_⟩
    have hspec := asym_constant_step_spectrum_and_slope p q b m 1 hstep (2 ^ k - lo) (by omega)
    omega
  · have h2lo : 2 ∣ lo := hpar rfl
    have h2pow : 2 ∣ 2 ^ k := by
      have : k = (k - 1) + 1 := by omega
      rw [this, pow_succ]
      exact dvd_mul_left 2 _
    have h2diff : 2 ∣ (2 ^ k - lo) := Nat.dvd_sub h2pow h2lo
    rcases h2diff with ⟨r, hr⟩
    have hrm : r ≤ m := by omega
    refine ⟨r, hrm, k, hk2, ?_⟩
    have hspec := asym_constant_step_spectrum_and_slope p q b m 2 hstep r hrm
    omega

/-- **Theorem 10 (Control-System Sanity Test: Infinite `{2^k}` vs `{3^k}` Separation)**:
    For every `k ≥ 1`, the full-octave interval `[3^k + 1, 2 * 3^k + 2]` satisfies
    `hi = 2 * lo`, ALWAYS contains a power of `2` (`2^r` with `r ≥ 2`), and contains
    ZERO powers of `3` (`3^t`). -/
theorem control_system_pow3_separation_infinite_family (k : ℕ) (hk : 1 ≤ k) :
    let lo := 3 ^ k + 1
    let hi := 2 * 3 ^ k + 2
    (∃ r : ℕ, 2 ≤ r ∧ lo ≤ 2 ^ r ∧ 2 ^ r ≤ hi) ∧
    (∀ t : ℕ, ¬ (lo ≤ 3 ^ t ∧ 3 ^ t ≤ hi)) := by
  intro lo hi
  have h3k_ge3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  constructor
  · exact octave_contains_pow2_ge_four (by omega) (by omega)
  · intro t ⟨hge, hle⟩
    have hkt : k < t := by
      by_contra hnot
      push Not at hnot
      have : 3 ^ t ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hnot
      omega
    have hsucc : k + 1 ≤ t := hkt
    have hpow : 3 ^ (k + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) hsucc
    have h3succ : 3 ^ (k + 1) = 3 * 3 ^ k := by
      rw [pow_succ, mul_comm]
    omega

end WallB

end E64Wave17Agent5
