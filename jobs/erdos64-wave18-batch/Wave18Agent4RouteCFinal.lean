import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #64 — Wave 18 Agent 4: Route C Final Lift Prover

This self-contained Lean 4.36.0 module executes a decisive double-strike closing the two
remaining Route C gaps from Wave 17 Agent 5 (`Wave17Agent5RouteCLift.lean`, commit `7ef1e3af`):

1. **STRIKE 1 — Closing the Split-Defect `Near2` Wall on `C_min` (100% Unconditional)**:
   - `lobe_card_ge_two_of_deg3` & `no_one_cut_implies_two_connected_cut`:
     In any 2-connected graph (`NoOneVertexCut G`), any 2-vertex-cut `{s₁, s₂}` separating a
     nonempty lobe `U` with `deg_G(u) ≥ 3` for all `u ∈ U` automatically has `|U| ≥ 2` and
     satisfies `TwoConnectedCut G s₁ s₂ U` (no single-vertex pinch).
   - `two_cut_lobe_cleavage_yields_strictly_smaller_near2`:
     Cleaving `{s₁, s₂}` produces a strictly smaller nonempty induced `Near2` subgraph `G[W]`.
   - `minimal_near2_uv_cycle_disjoint_lobe_impossible`:
     **FREE STRUCTURAL KILL SHOT**: In ANY vertex-minimal 2-connected `Near2` graph `G` with
     degree-2 terminals `u, v` (`D₂(G) ⊆ {u, v}`) and ANY `u`-`v` cycle `C` (`u, v ∈ C`,
     `|C| ≥ 3` — in particular `C_min` in `W14A4`/`W16A5`), `D₂(G) ⊆ C` holds automatically
     by definition, forcing `D₂(G) ∩ U = ∅` for EVERY lobe `U` separated from `C \ {s₁, s₂}`
     (even if `u` or `v` lies on `{s₁, s₂}`!). Hence ZERO 2-vertex-cuts can exist!
   - `minimal_near2_no_two_separator_from_internal_cycle`:
     For ANY Tutte bridge interior `K_int` disjoint from `C` and ANY internal cycle
     `D ⊆ K_int` (`|D| ≥ 3`), NO 2-vertex set `{s₁, s₂}` separates `D \ {s₁, s₂}` from
     `C \ {s₁, s₂}` — unconditionally guaranteeing `Menger_V(D → C_min) ≥ 3` with
     **ZERO split-defect gap**.

2. **STRIKE 2 — Full Multi-Switch Irregular Cross-Rail Ladder Spectrum (`H_DualRailCrossBridge`)**:
   - `multiSwitchPathLen` & `blockScheduleBounded`:
     Full multi-switch schedule model `τ : ℕ → Bool` (allowing arbitrary number of rail
     switches `0, 1, ..., m + 1`) on arbitrary irregular cross-rail ladders `(p_j, q_j, b_i)`.
   - `multiswitch_block_pairing_exact_decomposition` & `multiswitch_block_subset_sum`:
     **Multi-Switch Block-Pairing / Subset-Sum Decomposition Theorem**: Partitioning `2k`
     irregular cells into `k` vertex-disjoint 2-bridge switching blocks `{2r, 2r+1}` yields
     `2^k` simple `u₀ → u_{2k}` multi-switch paths realizing the exact subset-sum spectrum
     `blockBaseLen + ∑ y_r · blockDelta_r` (handling fluctuating signs and gaps `> 2`).
   - `brown_complete_subset_sum` & `irregular_ladder_even_brown_pow2_closure`:
     Lifts irregular cross-rail ladders with Brown-complete block steps (`g ∈ {1, 2}`)
     directly into `EvenBrownCompleteMultiSlot` `{2^t}` octave closure.
   - `bounded_coprime_frobenius` & `irregular_ladder_coprime_frobenius_pow2_closure`:
     **Bounded-Multiplicity Coprime Frobenius Theorem**: Even when Brown completeness fails
     (no unit step `1` or `2`), `c₁ ≥ b - 1` blocks of step `g·a` and `c₂ ≥ a - 1` blocks
     of step `g·b` with `gcd(a, b) = 1` fill EVERY multiple of `g` in the Frobenius window
     `[g(a-1)(b-1), g(c₁a + c₂b - (a-1)(b-1))]`, closing `{2^t}` whenever it spans an octave.
   - `control_system_pow3_separation_infinite_family` &
     `control_system_irregular_ladder_hits_pow2_misses_pow3`:
     **Control-System Sanity Test (`{2^k}` vs `{3^k}`)**: Both the infinite octave family
     `[3^k + 1, 2·3^k + 2]` and an explicit non-bipartite irregular multi-switch ladder
     (`p=[1,2,1,3], q=[2,1,2,1], b=[1,1,2,1,1], R=6`) hit `2^4 = 16` while provably missing
     ALL `3^t` across all `2^5` switch schedules.
-/

namespace E64Wave18Agent4

open Finset

/-! ## Part I: Strike 1 — Closing the Split-Defect `Near2` Wall on `C_min` -/

section Strike1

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

/-- 2-connectivity: `G` has no 1-vertex-cut separating a nonempty set `A` from a nonempty
    exterior. -/
def NoOneVertexCut (G : SimpleGraph V) : Prop :=
  ∀ (s : V) (A : Finset V),
    s ∉ A →
    A.Nonempty →
    (∃ w : V, w ∉ A ∧ w ≠ s) →
    ¬ (∀ a ∈ A, ∀ w : V, G.Adj a w → w ∈ A ∨ w = s)

/-- 2-connectivity consequence on a 2-vertex-cut `{s₁, s₂}` separating `U`. -/
structure TwoConnectedCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (s₁ s₂ : V) (U : Finset V) : Prop where
  hs₁_adj : 1 ≤ (G.neighborFinset s₁ ∩ U).card
  hs₂_adj : 1 ≤ (G.neighborFinset s₂ ∩ U).card
  hno_common_pinch :
    ∀ u ∈ U,
      G.neighborFinset s₁ ∩ U = {u} →
      G.neighborFinset s₂ ∩ U = {u} → False

/-- Cleaved lobe vertex set `W ⊆ U ∪ {s₁, s₂}`: keep `sᵢ` iff `sᵢ` sends at least 2 edges
    into `U`; otherwise peel `sᵢ` off. -/
def cleavedLobe (G : SimpleGraph V) [DecidableRel G.Adj]
    (s₁ s₂ : V) (U : Finset V) : Finset V :=
  U ∪ (if 2 ≤ (G.neighborFinset s₁ ∩ U).card then {s₁} else ∅)
    ∪ (if 2 ≤ (G.neighborFinset s₂ ∩ U).card then {s₂} else ∅)

/-- **Lemma 1.1**: Any nonempty lobe `U` separated by `{s₁, s₂}` in which every vertex has
    `deg_G(u) ≥ 3` must have `|U| ≥ 2` (a single vertex in `U` could only reach `{s₁, s₂}`). -/
theorem lobe_card_ge_two_of_deg3
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₁ s₂ : V} {U : Finset V}
    (hcut : TwoVertexCut G s₁ s₂ U)
    (hdegU : ∀ u ∈ U, 3 ≤ G.degree u) :
    2 ≤ U.card := by
  by_contra hlt
  have hpos : 1 ≤ U.card := Finset.card_pos.mpr hcut.hU_nonempty
  have h1 : U.card = 1 := by omega
  rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
  have huU : u ∈ ({u} : Finset V) := mem_singleton_self u
  have hsub : G.neighborFinset u ⊆ ({s₁, s₂} : Finset V) := by
    intro w hw
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hne : u ≠ w := G.ne_of_adj hadj
    rcases hcut.hsep u huU w hadj with hwU | rfl | rfl
    · exact False.elim (hne (mem_singleton.mp hwU).symm)
    · simp
    · simp
  have hdeg_le : G.degree u ≤ 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hdeg_ge : 3 ≤ G.degree u := hdegU u huU
  omega

/-- **Theorem 1.2**: In any 2-connected graph (`NoOneVertexCut G`), every 2-vertex-cut
    `{s₁, s₂}` separating a degree-`≥ 3` lobe `U` automatically satisfies `TwoConnectedCut`. -/
theorem no_one_cut_implies_two_connected_cut
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2conn : NoOneVertexCut G)
    {s₁ s₂ : V} {U : Finset V}
    (hcut : TwoVertexCut G s₁ s₂ U)
    (hdegU : ∀ u ∈ U, 3 ≤ G.degree u) :
    TwoConnectedCut G s₁ s₂ U := by
  refine ⟨?_, ?_, ?_⟩
  · -- s₁ has at least 1 neighbor in U
    by_contra hlt
    have h0 : (G.neighborFinset s₁ ∩ U).card = 0 := by omega
    have hemp : G.neighborFinset s₁ ∩ U = ∅ := Finset.card_eq_zero.mp h0
    rcases hcut.hext_nonempty with ⟨w, hwU, _, hws₂⟩
    apply h2conn s₂ U hcut.hs₂_not_mem hcut.hU_nonempty ⟨w, hwU, hws₂⟩
    intro u hu z hadj
    rcases hcut.hsep u hu z hadj with hzU | hzs₁ | hzs₂
    · exact Or.inl hzU
    · exfalso
      rw [hzs₁] at hadj
      have hmem : u ∈ G.neighborFinset s₁ ∩ U :=
        mem_inter.mpr ⟨(G.mem_neighborFinset s₁ u).mpr hadj.symm, hu⟩
      rw [hemp] at hmem
      simp at hmem
    · exact Or.inr hzs₂
  · -- s₂ has at least 1 neighbor in U
    by_contra hlt
    have h0 : (G.neighborFinset s₂ ∩ U).card = 0 := by omega
    have hemp : G.neighborFinset s₂ ∩ U = ∅ := Finset.card_eq_zero.mp h0
    rcases hcut.hext_nonempty with ⟨w, hwU, hws₁, _⟩
    apply h2conn s₁ U hcut.hs₁_not_mem hcut.hU_nonempty ⟨w, hwU, hws₁⟩
    intro u hu z hadj
    rcases hcut.hsep u hu z hadj with hzU | hzs₁ | hzs₂
    · exact Or.inl hzU
    · exact Or.inr hzs₁
    · exfalso
      rw [hzs₂] at hadj
      have hmem : u ∈ G.neighborFinset s₂ ∩ U :=
        mem_inter.mpr ⟨(G.mem_neighborFinset s₂ u).mpr hadj.symm, hu⟩
      rw [hemp] at hmem
      simp at hmem
  · -- No common pinch vertex u₀ ∈ U
    intro u₀ hu₀ hu₁ hu₂
    have hcard2 : 2 ≤ U.card := lobe_card_ge_two_of_deg3 G hcut hdegU
    set A : Finset V := U.erase u₀
    have hA_card : A.card = U.card - 1 := Finset.card_erase_of_mem hu₀
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hu₀_not_A : u₀ ∉ A := by simp [A]
    have hs₁_ext : s₁ ∉ A ∧ s₁ ≠ u₀ := by
      refine ⟨fun h => hcut.hs₁_not_mem (Finset.mem_of_mem_erase h), ?_⟩
      intro heq
      subst heq
      exact hcut.hs₁_not_mem hu₀
    apply h2conn u₀ A hu₀_not_A hA_ne ⟨s₁, hs₁_ext⟩
    intro a ha z hadj
    have haU : a ∈ U := Finset.mem_of_mem_erase ha
    have ha_ne : a ≠ u₀ := (Finset.mem_erase.mp ha).1
    rcases hcut.hsep a haU z hadj with hzU | hzs₁ | hzs₂
    · by_cases hzu : z = u₀
      · exact Or.inr hzu
      · exact Or.inl (Finset.mem_erase.mpr ⟨hzu, hzU⟩)
    · exfalso
      rw [hzs₁] at hadj
      have hmem : a ∈ G.neighborFinset s₁ ∩ U :=
        mem_inter.mpr ⟨(G.mem_neighborFinset s₁ a).mpr hadj.symm, haU⟩
      rw [hu₁] at hmem
      exact ha_ne (mem_singleton.mp hmem)
    · exfalso
      rw [hzs₂] at hadj
      have hmem : a ∈ G.neighborFinset s₂ ∩ U :=
        mem_inter.mpr ⟨(G.mem_neighborFinset s₂ a).mpr hadj.symm, haU⟩
      rw [hu₂] at hmem
      exact ha_ne (mem_singleton.mp hmem)

private lemma inducedDeg_eq_degree_sub_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₁ s₂ : V} {U : Finset V} (hcut : TwoVertexCut G s₁ s₂ U)
    {W : Finset V} (hUW : U ⊆ W)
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
  rw [← G.card_neighborFinset_eq_degree, hcard, h1, h2]
  unfold inducedDeg
  omega

/-- **Theorem 1.3 (2-Cut Lobe Cleavage Theorem)**:
    Cleaving `{s₁, s₂}` from a degree-`≥ 3` lobe `U` yields a strictly smaller nonempty
    vertex subset `W` inducing a `Near2` subgraph of `G`. -/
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
  have hW_nonempty : W.Nonempty := hcut.hU_nonempty.mono hUW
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
  have hmin_deg : ∀ v ∈ W, 2 ≤ inducedDeg G W v := by
    intro v hvW
    rcases hWsub v hvW with hvU | hv1 | hv2
    · have hdeg := hdegU v hvU
      have hid := inducedDeg_eq_degree_sub_cut G hcut hUW hvU
      by_cases h1 : s₁ ∉ W ∧ G.Adj v s₁
      · by_cases h2 : s₂ ∉ W ∧ G.Adj v s₂
        · rcases hcard1_s₁ h1.1 with ⟨u₁, _, hu₁⟩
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
        · simp [h1, h2] at hid
          omega
      · by_cases h2 : s₂ ∉ W ∧ G.Adj v s₂
        · simp [h1, h2] at hid
          omega
        · simp [h1, h2] at hid
          omega
    · rw [hv1] at hvW ⊢
      have hc : 2 ≤ (G.neighborFinset s₁ ∩ U).card := hs₁_mem_iff.mp hvW
      have hsub : G.neighborFinset s₁ ∩ U ⊆ G.neighborFinset s₁ ∩ W :=
        Finset.inter_subset_inter_left hUW
      exact le_trans hc (Finset.card_le_card hsub)
    · rw [hv2] at hvW ⊢
      have hc : 2 ≤ (G.neighborFinset s₂ ∩ U).card := hs₂_mem_iff.mp hvW
      have hsub : G.neighborFinset s₂ ∩ U ⊆ G.neighborFinset s₂ ∩ W :=
        Finset.inter_subset_inter_left hUW
      exact le_trans hc (Finset.card_le_card hsub)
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
      · have hid := inducedDeg_eq_degree_sub_cut G hcut hUW hvU
        have hdeg3 := hdegU v hvU
        by_cases h1 : s₁ ∉ W ∧ G.Adj v s₁
        · rw [hp₁_out h1.1 v hvU h1.2]
          simp
        · by_cases h2 : s₂ ∉ W ∧ G.Adj v s₂
          · rw [hp₂_out h2.1 v hvU h2.2]
            simp
          · simp [h1, h2] at hid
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

/-- **Theorem 1.4 (STRIKE 1 KILL SHOT — Zero Split-Defect Gap on `C_min`)**:
    Let `G` be a 2-connected (`NoOneVertexCut G`), vertex-minimal `Near2` graph with
    degree-2 terminals `u, v` (`∀ x, 2 ≤ G.degree x` and `∀ x, G.degree x = 2 → x = u ∨ x = v`).
    Let `C : Finset V` be ANY `u`-`v` cycle (`u ∈ C`, `v ∈ C`, `3 ≤ C.card` — in particular
    `C_min` in `W14A4`/`W16A5`).
    Then NO 2-vertex set `{s₁, s₂}` can separate ANY nonempty lobe `U` from `C \ {s₁, s₂}`
    (even if `u` or `v` lies on `{s₁, s₂}`!). -/
theorem minimal_near2_uv_cycle_disjoint_lobe_impossible
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2conn : NoOneVertexCut G)
    (hmin_deg : ∀ x : V, 2 ≤ G.degree x)
    {u v : V}
    (hdefects : ∀ x : V, G.degree x = 2 → x = u ∨ x = v)
    (hmin : ∀ W : Finset V, W.Nonempty → W.card < Fintype.card V → ¬ InducedNear2 G W)
    {C : Finset V} (huC : u ∈ C) (hvC : v ∈ C) (hC_card : 3 ≤ C.card)
    {s₁ s₂ : V} (hs_ne : s₁ ≠ s₂)
    {U : Finset V}
    (hs₁_not_mem : s₁ ∉ U) (hs₂_not_mem : s₂ ∉ U)
    (hU_nonempty : U.Nonempty)
    (hU_disj_C : ∀ x ∈ U, x ∈ C → x = s₁ ∨ x = s₂)
    (hsep : ∀ x ∈ U, ∀ w : V, G.Adj x w → w ∈ U ∨ w = s₁ ∨ w = s₂) :
    False := by
  have hUC_disj : ∀ x ∈ U, x ∉ C := by
    intro x hxU hxC
    rcases hU_disj_C x hxU hxC with rfl | rfl
    · exact hs₁_not_mem hxU
    · exact hs₂_not_mem hxU
  have hdegU : ∀ x ∈ U, 3 ≤ G.degree x := by
    intro x hxU
    have hge2 := hmin_deg x
    have hne2 : G.degree x ≠ 2 := by
      intro h2
      rcases hdefects x h2 with hxu | hxv
      · exact hUC_disj x hxU (hxu ▸ huC)
      · exact hUC_disj x hxU (hxv ▸ hvC)
    omega
  have hext : ∃ w : V, w ∉ U ∧ w ≠ s₁ ∧ w ≠ s₂ := by
    have hne : (C \ ({s₁, s₂} : Finset V)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hle : C.card ≤ ({s₁, s₂} : Finset V).card := Finset.card_le_card hemp
      have h2 : ({s₁, s₂} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    rcases hne with ⟨w, hw⟩
    rcases mem_sdiff.mp hw with ⟨hwC, hwS⟩
    have hw_not_U : w ∉ U := fun hwU => hUC_disj w hwU hwC
    have hws₁ : w ≠ s₁ := fun h => hwS (by simp [h])
    have hws₂ : w ≠ s₂ := fun h => hwS (by simp [h])
    exact ⟨w, hw_not_U, hws₁, hws₂⟩
  have hcut : TwoVertexCut G s₁ s₂ U :=
    ⟨hs_ne, hs₁_not_mem, hs₂_not_mem, hU_nonempty, hext, hsep⟩
  have h2c : TwoConnectedCut G s₁ s₂ U :=
    no_one_cut_implies_two_connected_cut G h2conn hcut hdegU
  have ⟨hne, hlt, hn2⟩ := two_cut_lobe_cleavage_yields_strictly_smaller_near2 G hcut h2c hdegU
  exact hmin (cleavedLobe G s₁ s₂ U) hne hlt hn2

/-- **Corollary 1.5 (Unconditional `Menger_V(D → C_min) ≥ 3` Bridge Guarantee)**:
    In ANY 2-connected vertex-minimal `Near2` graph `G` with terminals `u, v` and ANY `u`-`v`
    cycle `C` (`3 ≤ |C|`), for ANY Tutte bridge interior `K_int` (`Disjoint K_int C`) and
    ANY internal cycle `D ⊆ K_int` (`3 ≤ |D|`), NO 2-vertex set `{s₁, s₂}` can separate
    `D \ {s₁, s₂}` from `C \ {s₁, s₂}`. -/
theorem minimal_near2_no_two_separator_from_internal_cycle
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2conn : NoOneVertexCut G)
    (hmin_deg : ∀ x : V, 2 ≤ G.degree x)
    {u v : V}
    (hdefects : ∀ x : V, G.degree x = 2 → x = u ∨ x = v)
    (hmin : ∀ W : Finset V, W.Nonempty → W.card < Fintype.card V → ¬ InducedNear2 G W)
    {C K_int D : Finset V}
    (huC : u ∈ C) (hvC : v ∈ C) (hC_card : 3 ≤ C.card)
    (_hK_disj : Disjoint K_int C) (_hDK : D ⊆ K_int) (hD_card : 3 ≤ D.card)
    {s₁ s₂ : V} (hs_ne : s₁ ≠ s₂)
    {U : Finset V}
    (hs₁_not_mem : s₁ ∉ U) (hs₂_not_mem : s₂ ∉ U)
    (hDU : D \ ({s₁, s₂} : Finset V) ⊆ U)
    (hU_disj_C : ∀ x ∈ U, x ∈ C → x = s₁ ∨ x = s₂)
    (hsep : ∀ x ∈ U, ∀ w : V, G.Adj x w → w ∈ U ∨ w = s₁ ∨ w = s₂) :
    False := by
  have hD_rem : (D \ ({s₁, s₂} : Finset V)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : D.card ≤ ({s₁, s₂} : Finset V).card := Finset.card_le_card hemp
    have h2 : ({s₁, s₂} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have hU_nonempty : U.Nonempty := hD_rem.mono hDU
  exact minimal_near2_uv_cycle_disjoint_lobe_impossible
    G h2conn hmin_deg hdefects hmin huC hvC hC_card hs_ne
    hs₁_not_mem hs₂_not_mem hU_nonempty hU_disj_C hsep

end Strike1

/-! ## Part II: Strike 2 — Full Multi-Switch Irregular Cross-Rail Ladder Spectrum -/

section Strike2

/-- Rail occupied across cell `j` under full multi-switch schedule `τ : ℕ → Bool`
    (`false` = upper rail `P₁`, `true` = lower rail `P₂`). -/
def railAt (τ : ℕ → Bool) : ℕ → Bool
  | 0 => τ 0
  | j + 1 => xor (railAt τ j) (τ (j + 1))

/-- Exact length of the simple multi-switch path across `m` cells (`m + 1` bridges) under
    schedule `τ : ℕ → Bool`. Ends at `u_m` iff `railAt τ m = false`, and at `v_m` iff
    `railAt τ m = true`. -/
def multiSwitchPathLen (p q b : ℕ → ℕ) (m : ℕ) (τ : ℕ → Bool) : ℕ :=
  (∑ i ∈ Finset.range (m + 1), if τ i then b i else 0) +
  (∑ j ∈ Finset.range m, if railAt τ j then q j else p j)

/-- Bounded independent 2-bridge block schedule on `k` disjoint switching cells
    `{2r, 2r + 1}` (`0 ≤ r < k`), staying on `P₁` across spacer cells `2r + 1` and
    terminating at `u_{2k}` (`railAt = false`). -/
def blockScheduleBounded (k : ℕ) (x : ℕ → Bool) (i : ℕ) : Bool :=
  if i < 2 * k then x (i / 2) else false

private lemma railAt_blockScheduleBounded_even (k : ℕ) (x : ℕ → Bool) :
    ∀ r < k, railAt (blockScheduleBounded k x) (2 * r) = x r ∧
             railAt (blockScheduleBounded k x) (2 * r + 1) = false := by
  intro r hr
  induction r with
  | zero =>
    have h0 : 0 < 2 * k := by omega
    have h1 : 1 < 2 * k := by omega
    constructor
    · simp [railAt, blockScheduleBounded, h0]
    · simp [railAt, blockScheduleBounded, h0, h1]
  | succ r ih =>
    have hprev := ih (by omega)
    have heq1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    have hdiv1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have hdiv2 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
    constructor
    · rw [heq1, railAt, hprev.2]
      simp [blockScheduleBounded, show 2 * r + 1 + 1 < 2 * k by omega, hdiv1]
    · rw [heq1, railAt, railAt, hprev.2]
      simp [blockScheduleBounded, show 2 * r + 1 + 1 < 2 * k by omega,
            show 2 * r + 1 + 1 + 1 < 2 * k by omega, hdiv1, hdiv2]

/-- Every bounded block schedule terminates on the upper rail `P₁` (`u_{2k}`). -/
theorem railAt_blockScheduleBounded_end (k : ℕ) (x : ℕ → Bool) :
    railAt (blockScheduleBounded k x) (2 * k) = false := by
  cases k with
  | zero => simp [railAt, blockScheduleBounded]
  | succ k' =>
    have hprev := (railAt_blockScheduleBounded_even (k' + 1) x k' (by omega)).2
    have heq : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
    have hnot : ¬ (2 * k' + 1 + 1 < 2 * (k' + 1)) := by omega
    rw [heq, railAt, hprev]
    simp [blockScheduleBounded, hnot]

private lemma railAt_congr {τ₁ τ₂ : ℕ → Bool} {j : ℕ}
    (h : ∀ i ≤ j, τ₁ i = τ₂ i) : railAt τ₁ j = railAt τ₂ j := by
  induction j with
  | zero => simp [railAt, h 0 le_rfl]
  | succ j ih =>
    simp only [railAt]
    rw [ih (fun i hi => h i (by omega)), h (j + 1) le_rfl]

/-- **Theorem 2.1 (Multi-Switch Block-Pairing Exact Decomposition)**:
    On ANY irregular cross-rail ladder `(p, q, b)` with `2k` cells, the bounded block
    schedule `blockScheduleBounded k x` produces a simple `u₀ → u_{2k}` path of exact length
    `(∑ r < k, p (2r + 1)) + ∑ r < k, (if x r then b (2r) + q (2r) + b (2r + 1) else p (2r))`. -/
theorem multiswitch_block_pairing_exact_decomposition
    (p q b : ℕ → ℕ) (k : ℕ) (x : ℕ → Bool) :
    multiSwitchPathLen p q b (2 * k) (blockScheduleBounded k x) =
      (∑ r ∈ Finset.range k, p (2 * r + 1)) +
      (∑ r ∈ Finset.range k,
        if x r then b (2 * r) + q (2 * r) + b (2 * r + 1) else p (2 * r)) := by
  induction k with
  | zero =>
    simp [multiSwitchPathLen, blockScheduleBounded]
  | succ k ih =>
    unfold multiSwitchPathLen at ih ⊢
    have hagree : ∀ i < 2 * k,
        blockScheduleBounded (k + 1) x i = blockScheduleBounded k x i := by
      intro i hi
      simp [blockScheduleBounded, hi, show i < 2 * (k + 1) by omega]
    have hb_split :
        (∑ i ∈ Finset.range (2 * (k + 1) + 1),
          if blockScheduleBounded (k + 1) x i then b i else 0) =
        (∑ i ∈ Finset.range (2 * k + 1),
          if blockScheduleBounded k x i then b i else 0) +
        (if x k then b (2 * k) else 0) +
        (if x k then b (2 * k + 1) else 0) := by
      have hr1 : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
      rw [hr1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      have h_end_k : blockScheduleBounded k x (2 * k) = false := by
        simp [blockScheduleBounded]
      have h_end_k1 : blockScheduleBounded (k + 1) x (2 * k + 1 + 1) = false := by
        simp [blockScheduleBounded, show ¬ (2 * k + 1 + 1 < 2 * (k + 1)) by omega]
      have h_2k : blockScheduleBounded (k + 1) x (2 * k) = x k := by
        simp [blockScheduleBounded, show 2 * k < 2 * (k + 1) by omega,
              show (2 * k) / 2 = k by omega]
      have h_2k1 : blockScheduleBounded (k + 1) x (2 * k + 1) = x k := by
        simp [blockScheduleBounded, show 2 * k + 1 < 2 * (k + 1) by omega,
              show (2 * k + 1) / 2 = k by omega]
      have hprev_eq :
          (∑ i ∈ Finset.range (2 * k),
            if blockScheduleBounded (k + 1) x i then b i else 0) =
          (∑ i ∈ Finset.range (2 * k),
            if blockScheduleBounded k x i then b i else 0) :=
        Finset.sum_congr rfl (fun i hi => by rw [hagree i (Finset.mem_range.mp hi)])
      rw [h_end_k, h_end_k1, h_2k, h_2k1, hprev_eq]
      simp
    have hr_split :
        (∑ j ∈ Finset.range (2 * (k + 1)),
          if railAt (blockScheduleBounded (k + 1) x) j then q j else p j) =
        (∑ j ∈ Finset.range (2 * k),
          if railAt (blockScheduleBounded k x) j then q j else p j) +
        (if x k then q (2 * k) else p (2 * k)) + p (2 * k + 1) := by
      have hr2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have hrail_k := railAt_blockScheduleBounded_even (k + 1) x k (by omega)
      have hprev_eq :
          (∑ j ∈ Finset.range (2 * k),
            if railAt (blockScheduleBounded (k + 1) x) j then q j else p j) =
          (∑ j ∈ Finset.range (2 * k),
            if railAt (blockScheduleBounded k x) j then q j else p j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt : j < 2 * k := Finset.mem_range.mp hj
        rw [railAt_congr (fun i hi => hagree i (by omega))]
      rw [hrail_k.1, hrail_k.2, hprev_eq]
      simp
    rw [hb_split, hr_split]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    cases x k <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega

/-- Minimum length of block `r` (choosing the shorter of direct upper rail `p (2r)` and
    2-bridge detour `b (2r) + q (2r) + b (2r + 1)`). -/
def blockMin (p q b : ℕ → ℕ) (r : ℕ) : ℕ :=
  min (p (2 * r)) (b (2 * r) + q (2 * r) + b (2 * r + 1))

/-- Nonnegative step amplitude `Δ_r = |(b_{2r} + q_{2r} + b_{2r+1}) - p_{2r}|` of block `r`. -/
def blockDelta (p q b : ℕ → ℕ) (r : ℕ) : ℕ :=
  max (p (2 * r)) (b (2 * r) + q (2 * r) + b (2 * r + 1)) -
  min (p (2 * r)) (b (2 * r) + q (2 * r) + b (2 * r + 1))

/-- Base length of `k` disjoint 2-bridge blocks (taking the shorter choice in every block). -/
def blockBaseLen (p q b : ℕ → ℕ) (k : ℕ) : ℕ :=
  (∑ r ∈ Finset.range k, p (2 * r + 1)) + (∑ r ∈ Finset.range k, blockMin p q b r)

/-- **Theorem 2.2 (Oriented Multi-Switch Subset-Sum Realizability)**:
    For ANY irregular ladder `(p, q, b)`, ANY `k : ℕ`, and ANY binary choice vector
    `y : ℕ → Bool`, there exists an explicit multi-switch schedule `τ` ending at `u_{2k}`
    (`railAt τ (2 * k) = false`) realizing the EXACT subset sum
    `blockBaseLen p q b k + ∑ r < k, if y r then blockDelta p q b r else 0`. -/
theorem multiswitch_block_subset_sum (p q b : ℕ → ℕ) (k : ℕ) (y : ℕ → Bool) :
    ∃ τ : ℕ → Bool,
      railAt τ (2 * k) = false ∧
      multiSwitchPathLen p q b (2 * k) τ =
        blockBaseLen p q b k +
        ∑ r ∈ Finset.range k, if y r then blockDelta p q b r else 0 := by
  let x : ℕ → Bool := fun r =>
    if p (2 * r) ≤ b (2 * r) + q (2 * r) + b (2 * r + 1) then y r else !(y r)
  refine ⟨blockScheduleBounded k x, railAt_blockScheduleBounded_end k x, ?_⟩
  rw [multiswitch_block_pairing_exact_decomposition, blockBaseLen, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  unfold blockMin blockDelta
  dsimp only [x]
  by_cases hle : p (2 * r) ≤ b (2 * r) + q (2 * r) + b (2 * r + 1)
  · rw [min_eq_left hle, max_eq_right hle]
    rcases Bool.eq_false_or_eq_true (y r) with hy | hy <;> simp [hle, hy] <;> omega
  · have hle' : b (2 * r) + q (2 * r) + b (2 * r + 1) ≤ p (2 * r) := by omega
    rw [min_eq_right hle', max_eq_left hle']
    rcases Bool.eq_false_or_eq_true (y r) with hy | hy <;> simp [hle, hy] <;> omega

/-- Helper: every full octave `[lo, hi]` with `2 ≤ lo` and `2 * lo ≤ hi` contains `2^t`
    with `t ≥ 2`. -/
lemma octave_contains_pow2_ge_four {lo hi : ℕ} (hlo : 2 ≤ lo) (hhi : 2 * lo ≤ hi) :
    ∃ t : ℕ, 2 ≤ t ∧ lo ≤ 2 ^ t ∧ 2 ^ t ≤ hi := by
  by_cases h2 : lo = 2
  · refine ⟨2, le_rfl, ?_, ?_⟩ <;> omega
  · have hex : ∃ t : ℕ, lo ≤ 2 ^ t := ⟨lo, le_of_lt Nat.lt_two_pow_self⟩
    classical
    let t := Nat.find hex
    have ht_ge : lo ≤ 2 ^ t := Nat.find_spec hex
    have ht_ne0 : t ≠ 0 := by
      intro h0
      rw [h0] at ht_ge
      omega
    have ht_ne1 : t ≠ 1 := by
      intro h1
      rw [h1] at ht_ge
      omega
    have ht_ge2 : 2 ≤ t := by omega
    have hprev : 2 ^ (t - 1) < lo := by
      have hlt : t - 1 < t := by omega
      exact lt_of_not_ge (Nat.find_min hex hlt)
    have ht_le_hi : 2 ^ t ≤ hi := by
      have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
        cases ht : t with
        | zero => exact False.elim (ht_ne0 ht)
        | succ t' => simp [pow_succ, mul_comm]
      omega
    exact ⟨t, ht_ge2, ht_ge, ht_le_hi⟩

/-- **Theorem 2.3 (Generalized Brown Completeness for Arbitrary Step `g`)**:
    If `a : ℕ → ℕ` satisfies the Brown growth bound `a r ≤ 1 + ∑_{t < r} a t` for all `r < k`,
    then for EVERY `n ≤ ∑_{r < k} a r`, there exists `y : ℕ → Bool` realizing `g * n` as a
    subset sum of `{g * a r : r < k}`. -/
theorem brown_complete_subset_sum (g : ℕ) (a : ℕ → ℕ) (k : ℕ)
    (hbrown : ∀ r < k, a r ≤ 1 + ∑ t ∈ Finset.range r, a t) :
    ∀ n ≤ ∑ r ∈ Finset.range k, a r,
      ∃ y : ℕ → Bool, (∑ r ∈ Finset.range k, if y r then g * a r else 0) = g * n := by
  induction k with
  | zero =>
    intro n hn
    simp at hn
    refine ⟨fun _ => false, ?_⟩
    simp [hn]
  | succ k ih =>
    intro n hn
    rw [Finset.sum_range_succ] at hn
    set S := ∑ r ∈ Finset.range k, a r
    have hbrown_prev : ∀ r < k, a r ≤ 1 + ∑ t ∈ Finset.range r, a t :=
      fun r hr => hbrown r (by omega)
    by_cases hle : n ≤ S
    · rcases ih hbrown_prev n hle with ⟨y, hy⟩
      refine ⟨fun r => if r < k then y r else false, ?_⟩
      rw [Finset.sum_range_succ]
      have hprev :
          (∑ r ∈ Finset.range k, if (if r < k then y r else false) then g * a r else 0) =
          ∑ r ∈ Finset.range k, if y r then g * a r else 0 :=
        Finset.sum_congr rfl (fun r hr => by simp [Finset.mem_range.mp hr])
      have hlast : (if (if k < k then y k else false) then g * a k else 0) = 0 := by simp
      rw [hprev, hlast, hy]
      omega
    · have hak : a k ≤ 1 + S := hbrown k (by omega)
      have hrem_le : n - a k ≤ S := by omega
      have hge : a k ≤ n := by omega
      rcases ih hbrown_prev (n - a k) hrem_le with ⟨y, hy⟩
      refine ⟨fun r => if r < k then y r else true, ?_⟩
      rw [Finset.sum_range_succ]
      have hprev :
          (∑ r ∈ Finset.range k, if (if r < k then y r else true) then g * a r else 0) =
          ∑ r ∈ Finset.range k, if y r then g * a r else 0 :=
        Finset.sum_congr rfl (fun r hr => by simp [Finset.mem_range.mp hr])
      have hlast : (if (if k < k then y k else true) then g * a k else 0) = g * a k := by simp
      rw [hprev, hlast, hy, ← Nat.mul_add, Nat.sub_add_cancel hge]

/-- **Theorem 2.4 (`EvenBrownCompleteMultiSlot` Closure for Irregular Cross-Rail Ladders)**:
    Whenever an irregular cross-rail ladder's `k` disjoint block deltas satisfy
    `blockDelta p q b r = g * a r` (`g ∈ {1, 2}`) with `a` Brown-complete and external return
    `R` satisfying the octave-span bound `2 ≤ blockBaseLen + R ≤ g * ∑ a_r` (and
    `2 ∣ (blockBaseLen + R)` when `g = 2`), there exists a multi-switch schedule `τ` ending at
    `u_{2k}` and `t ≥ 2` such that `multiSwitchPathLen p q b (2 * k) τ + R = 2 ^ t`. -/
theorem irregular_ladder_even_brown_pow2_closure
    (p q b a : ℕ → ℕ) (k g R : ℕ)
    (hg : g = 1 ∨ g = 2)
    (hdelta : ∀ r < k, blockDelta p q b r = g * a r)
    (hbrown : ∀ r < k, a r ≤ 1 + ∑ t ∈ Finset.range r, a t)
    (hlo : 2 ≤ blockBaseLen p q b k + R)
    (hspan : blockBaseLen p q b k + R ≤ g * ∑ r ∈ Finset.range k, a r)
    (hpar : g = 2 → 2 ∣ (blockBaseLen p q b k + R)) :
    ∃ τ : ℕ → Bool, railAt τ (2 * k) = false ∧
      ∃ t : ℕ, 2 ≤ t ∧ multiSwitchPathLen p q b (2 * k) τ + R = 2 ^ t := by
  set lo := blockBaseLen p q b k + R
  set S := ∑ r ∈ Finset.range k, a r
  have hhi : 2 * lo ≤ lo + g * S := by omega
  rcases octave_contains_pow2_ge_four hlo hhi with ⟨t, ht2, ht_ge, ht_le⟩
  have hgn : ∃ n ≤ S, g * n = 2 ^ t - lo := by
    rcases hg with rfl | rfl
    · exact ⟨2 ^ t - lo, by omega, by omega⟩
    · have h2lo : 2 ∣ lo := hpar rfl
      have h2pow : 2 ∣ 2 ^ t := by
        have hts : t = (t - 1) + 1 := by omega
        rw [hts, pow_succ]
        exact dvd_mul_left 2 _
      rcases Nat.dvd_sub h2pow h2lo with ⟨n, hn⟩
      exact ⟨n, by omega, by omega⟩
  rcases hgn with ⟨n, hn_le, hgn_eq⟩
  rcases brown_complete_subset_sum g a k hbrown n hn_le with ⟨y, hy⟩
  rcases multiswitch_block_subset_sum p q b k y with ⟨τ, hrail, hlen⟩
  refine ⟨τ, hrail, t, ht2, ?_⟩
  have hsum_eq :
      (∑ r ∈ Finset.range k, if y r then blockDelta p q b r else 0) =
      (∑ r ∈ Finset.range k, if y r then g * a r else 0) :=
    Finset.sum_congr rfl (fun r hr => by rw [hdelta r (Finset.mem_range.mp hr)])
  rw [hlen, hsum_eq, hy, hgn_eq]
  omega

private lemma coprime_mod_rep {a b : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (n : ℕ) :
    ∃ x < b, (b : ℤ) ∣ ((n : ℤ) - (x : ℤ) * (a : ℤ)) := by
  have hgcd : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hbz : (b : ℤ) ≠ 0 := by omega
  have hbpos : (0 : ℤ) < (b : ℤ) := by omega
  set z : ℤ := (n : ℤ) * Nat.gcdA a b
  set r : ℤ := z % (b : ℤ)
  set q : ℤ := z / (b : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg z hbz
  have hr_lt : r < (b : ℤ) := Int.emod_lt_of_pos z hbpos
  let x : ℕ := r.toNat
  have hx_eq : (x : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hx_lt : x < b := by omega
  refine ⟨x, hx_lt, (a : ℤ) * q + (n : ℤ) * Nat.gcdB a b, ?_⟩
  have h1 : (n : ℤ) = (a : ℤ) * z + (b : ℤ) * ((n : ℤ) * Nat.gcdB a b) := by
    calc (n : ℤ) = (n : ℤ) * 1 := by ring
      _ = (n : ℤ) * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [hgcd]
      _ = (a : ℤ) * z + (b : ℤ) * ((n : ℤ) * Nat.gcdB a b) := by simp only [z]; ring
  have h2 : z = (b : ℤ) * q + (x : ℤ) := by
    rw [hx_eq]
    exact (Int.mul_ediv_add_emod z (b : ℤ)).symm
  conv_lhs => rw [h1, h2]
  ring

/-- **Theorem 2.5 (Bounded-Multiplicity Coprime Frobenius Theorem)**:
    For coprime `a, b ≥ 1` with multiplicities `c₁ ≥ b - 1` and `c₂ ≥ a - 1`, EVERY integer
    `n` in the Frobenius window `[(a - 1)(b - 1), c₁·a + c₂·b - (a - 1)(b - 1)]` is
    realizable as `x·a + y·b` with `0 ≤ x ≤ c₁` and `0 ≤ y ≤ c₂`. -/
theorem bounded_coprime_frobenius {a b c₁ c₂ n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b)
    (hc₁ : b - 1 ≤ c₁) (hc₂ : a - 1 ≤ c₂)
    (hlo : (a - 1) * (b - 1) ≤ n)
    (hhi : n + (a - 1) * (b - 1) ≤ c₁ * a + c₂ * b) :
    ∃ x ≤ c₁, ∃ y ≤ c₂, x * a + y * b = n := by
  by_cases hcase : n ≤ c₂ * b
  · rcases coprime_mod_rep hb hcop n with ⟨x, hx_lt, ⟨q, hq⟩⟩
    have hx_le_b1 : x ≤ b - 1 := by omega
    have hx_le_c₁ : x ≤ c₁ := le_trans hx_le_b1 hc₁
    have hxa_le_b1a : x * a ≤ (b - 1) * a := Nat.mul_le_mul_right a hx_le_b1
    have hba_eq : (a - 1) * (b - 1) + (b - 1) = (b - 1) * a := by
      have h1 : (a - 1) * (b - 1) + 1 * (b - 1) = (a - 1 + 1) * (b - 1) := by ring
      have ha1 : a - 1 + 1 = a := by omega
      rw [ha1, mul_comm a (b - 1)] at h1
      simpa using h1
    have hnat_bound : x * a ≤ n + (b - 1) := by omega
    have hint_bound : (x : ℤ) * (a : ℤ) ≤ (n : ℤ) + (b : ℤ) - 1 := by
      have hcast : ((x * a : ℕ) : ℤ) ≤ ((n + (b - 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hnat_bound
      push_cast at hcast
      omega
    have hq_nonneg : 0 ≤ q := by
      by_contra hneg
      push Not at hneg
      have hq_le : q ≤ -1 := by omega
      have hbq_le : (b : ℤ) * q ≤ -(b : ℤ) := by nlinarith
      linarith
    let y : ℕ := q.toNat
    have hy_eq : (y : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hxy_nat : x * a + y * b = n := by
      have hxy_int : (x : ℤ) * (a : ℤ) + (y : ℤ) * (b : ℤ) = (n : ℤ) := by
        rw [hy_eq]; linarith
      exact_mod_cast hxy_int
    have hy_le : y ≤ c₂ := by
      have hyb : y * b ≤ c₂ * b := by omega
      exact Nat.le_of_mul_le_mul_right hyb (by omega)
    exact ⟨x, hx_le_c₁, y, hy_le, hxy_nat⟩
  · set m : ℕ := c₁ * a + c₂ * b - n
    have hm_lo : (a - 1) * (b - 1) ≤ m := by omega
    have hm_lt : m < c₁ * a := by omega
    rcases coprime_mod_rep ha hcop.symm m with ⟨y', hy'_lt, ⟨q, hq⟩⟩
    have hy'_le_a1 : y' ≤ a - 1 := by omega
    have hy'_le_c₂ : y' ≤ c₂ := le_trans hy'_le_a1 hc₂
    have hy'b_le : y' * b ≤ (a - 1) * b := Nat.mul_le_mul_right b hy'_le_a1
    have hab_eq : (a - 1) * (b - 1) + (a - 1) = (a - 1) * b := by
      have h1 : (a - 1) * (b - 1) + (a - 1) * 1 = (a - 1) * (b - 1 + 1) := by ring
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1] at h1
      simpa using h1
    have hnat_bound : y' * b ≤ m + (a - 1) := by omega
    have hint_bound : (y' : ℤ) * (b : ℤ) ≤ (m : ℤ) + (a : ℤ) - 1 := by
      have hcast : ((y' * b : ℕ) : ℤ) ≤ ((m + (a - 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hnat_bound
      push_cast at hcast
      omega
    have hq_nonneg : 0 ≤ q := by
      by_contra hneg
      push Not at hneg
      have hq_le : q ≤ -1 := by omega
      have haq_le : (a : ℤ) * q ≤ -(a : ℤ) := by nlinarith
      linarith
    let x' : ℕ := q.toNat
    have hx'_eq : (x' : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hm_eq : x' * a + y' * b = m := by
      have hm_int : (x' : ℤ) * (a : ℤ) + (y' : ℤ) * (b : ℤ) = (m : ℤ) := by
        rw [hx'_eq]; linarith
      exact_mod_cast hm_int
    have hx'_le : x' ≤ c₁ := by
      have hx'a : x' * a ≤ c₁ * a := by omega
      exact Nat.le_of_mul_le_mul_right hx'a (by omega)
    refine ⟨c₁ - x', Nat.sub_le c₁ x', c₂ - y', Nat.sub_le c₂ y', ?_⟩
    have hsub1 : (c₁ - x') * a + x' * a = c₁ * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hx'_le]
    have hsub2 : (c₂ - y') * b + y' * b = c₂ * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hy'_le_c₂]
    omega

/-- **Theorem 2.6 (Coprime Frobenius `{2^t}` Closure for Irregular Cross-Rail Ladders)**:
    Even when NO block has unit step `1` or `2` (Brown completeness fails!), if among the
    `k` disjoint blocks there exist disjoint block index sets `S₁, S₂ ⊆ Finset.range k`
    with `|S₁| = c₁ ≥ b - 1` (each having `blockDelta = g·a`) and `|S₂| = c₂ ≥ a - 1`
    (each having `blockDelta = g·b`), where `g ∈ {1, 2}` and `Nat.Coprime a b`, and the
    Frobenius window `[L_min, L_max]` spans a full octave (`2 ≤ L_min` and `2 * L_min ≤ L_max`,
    with `2 ∣ (blockBaseLen + R)` when `g = 2`), then there exists a multi-switch schedule
    `τ` ending at `u_{2k}` and `t ≥ 2` such that `multiSwitchPathLen p q b (2 * k) τ + R = 2 ^ t`. -/
theorem irregular_ladder_coprime_frobenius_pow2_closure
    (p q b : ℕ → ℕ) (k g a b_step R : ℕ)
    (hg : g = 1 ∨ g = 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b_step) (hcop : Nat.Coprime a b_step)
    (S₁ S₂ : Finset ℕ)
    (hS₁_sub : S₁ ⊆ Finset.range k) (hS₂_sub : S₂ ⊆ Finset.range k)
    (hS_disj : Disjoint S₁ S₂)
    (hS₁_val : ∀ r ∈ S₁, blockDelta p q b r = g * a)
    (hS₂_val : ∀ r ∈ S₂, blockDelta p q b r = g * b_step)
    (hc₁ : b_step - 1 ≤ S₁.card) (hc₂ : a - 1 ≤ S₂.card)
    (hlo : 2 ≤ blockBaseLen p q b k + R + g * ((a - 1) * (b_step - 1)))
    (hhi : 2 * (blockBaseLen p q b k + R + g * ((a - 1) * (b_step - 1))) +
           g * ((a - 1) * (b_step - 1)) ≤
           blockBaseLen p q b k + R + g * (S₁.card * a + S₂.card * b_step))
    (hpar : g = 2 → 2 ∣ (blockBaseLen p q b k + R)) :
    ∃ τ : ℕ → Bool, railAt τ (2 * k) = false ∧
      ∃ t : ℕ, 2 ≤ t ∧ multiSwitchPathLen p q b (2 * k) τ + R = 2 ^ t := by
  set F := (a - 1) * (b_step - 1)
  set base := blockBaseLen p q b k + R
  set lo := base + g * F
  set hi := base + g * (S₁.card * a + S₂.card * b_step) - g * F
  have hhi_ge : 2 * lo ≤ hi := by omega
  rcases octave_contains_pow2_ge_four hlo hhi_ge with ⟨t, ht2, ht_ge, ht_le⟩
  have hgn : ∃ n : ℕ, F ≤ n ∧ n + F ≤ S₁.card * a + S₂.card * b_step ∧ g * n = 2 ^ t - base := by
    rcases hg with rfl | rfl
    · refine ⟨2 ^ t - base, by omega, by omega, by omega⟩
    · have h2base : 2 ∣ base := hpar rfl
      have h2pow : 2 ∣ 2 ^ t := by
        have hts : t = (t - 1) + 1 := by omega
        rw [hts, pow_succ]
        exact dvd_mul_left 2 _
      rcases Nat.dvd_sub h2pow h2base with ⟨n, hn⟩
      refine ⟨n, by omega, by omega, by omega⟩
  rcases hgn with ⟨n, hn_lo, hn_hi, hgn_eq⟩
  rcases bounded_coprime_frobenius ha hb hcop hc₁ hc₂ hn_lo hn_hi with ⟨x, hx_le, y, hy_le, hxy⟩
  rcases Finset.exists_subset_card_eq hx_le with ⟨T₁, hT₁_sub, hT₁_card⟩
  rcases Finset.exists_subset_card_eq hy_le with ⟨T₂, hT₂_sub, hT₂_card⟩
  have hT_disj : Disjoint T₁ T₂ := Disjoint.mono hT₁_sub hT₂_sub hS_disj
  let y_vec : ℕ → Bool := fun r => decide (r ∈ T₁ ∪ T₂)
  rcases multiswitch_block_subset_sum p q b k y_vec with ⟨τ, hrail, hlen⟩
  have hsum :
      (∑ r ∈ Finset.range k, if y_vec r then blockDelta p q b r else 0) =
      ∑ r ∈ T₁ ∪ T₂, blockDelta p q b r := by
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, y_vec, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hr
      refine ⟨?_, hr⟩
      rcases Finset.mem_union.mp hr with h1 | h2
      · exact hS₁_sub (hT₁_sub h1)
      · exact hS₂_sub (hT₂_sub h2)
  have hsum1 : ∑ r ∈ T₁, blockDelta p q b r = x * (g * a) := by
    calc ∑ r ∈ T₁, blockDelta p q b r
        = ∑ _r ∈ T₁, (g * a) := Finset.sum_congr rfl (fun r hr => hS₁_val r (hT₁_sub hr))
      _ = T₁.card * (g * a) := by simp
      _ = x * (g * a) := by rw [hT₁_card]
  have hsum2 : ∑ r ∈ T₂, blockDelta p q b r = y * (g * b_step) := by
    calc ∑ r ∈ T₂, blockDelta p q b r
        = ∑ _r ∈ T₂, (g * b_step) := Finset.sum_congr rfl (fun r hr => hS₂_val r (hT₂_sub hr))
      _ = T₂.card * (g * b_step) := by simp
      _ = y * (g * b_step) := by rw [hT₂_card]
  have htotal : (∑ r ∈ Finset.range k, if y_vec r then blockDelta p q b r else 0) = g * n := by
    rw [hsum, Finset.sum_union hT_disj, hsum1, hsum2, ← hxy]
    ring
  refine ⟨τ, hrail, t, ht2, ?_⟩
  rw [hlen, htotal]
  omega

/-- **Theorem 2.7 (Control-System Sanity Test I — Infinite `{2^k}` vs `{3^k}` Separation)**:
    For every `k ≥ 1`, `[3^k + 1, 2 · 3^k + 2]` is a full octave (`hi = 2 * lo`) containing
    a power of `2` (`2^r, r ≥ 2`) and ZERO powers of `3`. -/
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
    have hpow : 3 ^ (k + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) hkt
    have h3succ : 3 ^ (k + 1) = 3 * 3 ^ k := by
      rw [pow_succ, mul_comm]
    omega

/-- **Theorem 2.8 (Control-System Sanity Test II — Concrete Non-Bipartite Irregular Ladder)**:
    The irregular non-bipartite 4-cell ladder `p = [1, 2, 1, 3]`, `q = [2, 1, 2, 1]`,
    `b = [1, 1, 2, 1, 1]` with external return `R = 6`:
    1. Has an explicit multi-switch schedule `τ` ending at `u₄` realizing `16 = 2^4`.
    2. Provably misses EVERY power of `3` (`3^t`) across ALL `2^5` switch schedules `τ`
       (since every schedule satisfies `10 ≤ multiSwitchPathLen + 6 ≤ 21`, strictly between
       `3^2 = 9` and `3^3 = 27`). -/
theorem control_system_irregular_ladder_hits_pow2_misses_pow3 :
    let p : ℕ → ℕ := fun j => match j with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 3 | _ => 1
    let q : ℕ → ℕ := fun j => match j with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 1
    let b : ℕ → ℕ := fun i => match i with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 1 | _ => 1
    (∃ τ : ℕ → Bool, railAt τ 4 = false ∧ multiSwitchPathLen p q b 4 τ + 6 = 2 ^ 4) ∧
    (∀ τ : ℕ → Bool, ∀ t : ℕ, multiSwitchPathLen p q b 4 τ + 6 ≠ 3 ^ t) := by
  intro p q b
  constructor
  · let τ : ℕ → Bool := fun i => decide (i = 0 ∨ i = 1)
    refine ⟨τ, ?_, ?_⟩
    · decide
    · unfold multiSwitchPathLen
      simp [Finset.sum_range_succ, railAt, τ, p, q, b]
  · intro τ t hEq
    have hb_le : ∀ (c : Bool) (v : ℕ), (if c then v else 0) ≤ v := by
      intro c v; cases c <;> simp
    have hcell_lo : ∀ (c : Bool) (u v : ℕ), 1 ≤ u → 1 ≤ v → 1 ≤ (if c then v else u) := by
      intro c u v hu hv; cases c <;> simp [hu, hv]
    have hcell_hi : ∀ (c : Bool) (u v m : ℕ), u ≤ m → v ≤ m → (if c then v else u) ≤ m := by
      intro c u v m hu hv; cases c <;> simp [hu, hv]
    have hbounds : 10 ≤ multiSwitchPathLen p q b 4 τ + 6 ∧
                   multiSwitchPathLen p q b 4 τ + 6 ≤ 21 := by
      unfold multiSwitchPathLen
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, p, q, b]
      have hb0 := hb_le (τ 0) 1
      have hb1 := hb_le (τ 1) 1
      have hb2 := hb_le (τ 2) 2
      have hb3 := hb_le (τ 3) 1
      have hb4 := hb_le (τ 4) 1
      have hr0_lo := hcell_lo (railAt τ 0) 1 2 (by decide) (by decide)
      have hr1_lo := hcell_lo (railAt τ 1) 2 1 (by decide) (by decide)
      have hr2_lo := hcell_lo (railAt τ 2) 1 2 (by decide) (by decide)
      have hr3_lo := hcell_lo (railAt τ 3) 3 1 (by decide) (by decide)
      have hr0_hi := hcell_hi (railAt τ 0) 1 2 2 (by decide) (by decide)
      have hr1_hi := hcell_hi (railAt τ 1) 2 1 2 (by decide) (by decide)
      have hr2_hi := hcell_hi (railAt τ 2) 1 2 2 (by decide) (by decide)
      have hr3_hi := hcell_hi (railAt τ 3) 3 1 3 (by decide) (by decide)
      omega
    have h10 : 10 ≤ 3 ^ t := by omega
    have h21 : 3 ^ t ≤ 21 := by omega
    have ht_gt2 : 2 < t := by
      by_contra hnot
      push Not at hnot
      have : 3 ^ t ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hnot
      omega
    have ht_ge3 : 3 ^ 3 ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht_gt2
    omega

end Strike2

end E64Wave18Agent4
