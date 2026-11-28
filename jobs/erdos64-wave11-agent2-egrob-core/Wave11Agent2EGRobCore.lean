import Mathlib

/-!
# Erdős Problem #64 — Wave 11 Agent 2: Direct Attack on `EGRob3ConnCoreSharp` / `NoCubicHittingEdge3EC`

Anti-drift formalization targeting arbitrary 3-edge-connected cubic graphs `H` and putative
hitting edges `e = s(u, v) ∈ H.edgeSet` (so `G = H.deleteEdges {s(u, v)}` is a `Near2` graph).
No Cayley/group/symmetry assumptions, no `δ ≥ 4`, no `C_k`-factor assumptions, no growing girth,
and no bounded-order gadget catalogs.

## Contents
1. **Unconditional Structural Core of `G = H - e`** (`SimpleGraph V`):
   - `cubic_deleteEdge_isNear2`: exact `Near2` degree profile of `G = H - e`.
   - `cutEdges_deleteEdge_card_ge` & `cutEdges_deleteEdge_card_eq_of_same_side`: exact cut shift.
   - `cubic_3ec_deleteEdge_twoEdgeConn`: `G = H - e` is 2-edge-connected.
   - `cubic_3ec_deleteEdge_twoCut_separates_ports`: every 2-edge-cut of `G` separates `u` and `v`.
   - `subcubic_twoEdgeConn_no_cutVertex`: `G = H - e` is 2-vertex-connected.
   - `uv_cycle_cross_bridge_cut_ge_one`: every `u`-`v` cycle in `G = H - e` has a cross-bridge in `G - {u, v}`.
2. **Exact $\mathbb{F}_2$ Theta-Graph & $K_4$-Subdivision Cycle-Space Identities**:
   - `uv_theta_cycle_space_identity` & `uv_theta_even_parity_dichotomy`.
   - `k4_subdivision_seven_cycles_parity`.
3. **Generalized Signed-Detour Brown & Even-Brown Dyadic-Octave Forcing**:
   - `exists_pow2_in_dyadic_interval` & `exists_pow2_in_even_dyadic_interval`.
   - `brown_complete_subset_sums` & `even_brown_complete_subset_sums`.
   - `signed_detour_brown_interval`, `signed_detour_dyadic_octave_forcing`,
     `signed_detour_even_octave_forcing`, `egrob_signed_detour_slack_edge_avoidance`.
4. **Graph-Level Realization on `SimpleGraph V` (Alternating Choice-Slot Rings)**:
   - `isCycle_of_support_tail_nodup`: clean cycle criterion for closed walks of length `≥ 3`.
   - `SlotChain.evalWalk_isCycle`: every boolean choice on a disjoint `SlotChain` yields a genuine
     `SimpleGraph.Walk.IsCycle` of exact length `L_min + ∑_{σ i} |Δ_i|`.
   - `hasPow2Cycle_of_slotChain_brown`, `hasPow2Cycle_of_slotChain_evenBrown`, and
     `no_hitting_edge_of_slotChain`: unconditional `NoCubicHittingEdge3EC` closure gate.
-/

namespace E64Wave11Agent2

open Finset SimpleGraph

/-! ### Section 1: Core Definitions -/

def IsPow2Ge4 (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2Ge4 p.length

def CutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2

def IsKEdgeConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ (CutEdges G S).card

def IsCubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 3

def IsNear2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 ∧
    ∀ w : V, w ≠ u → w ≠ v → G.degree w = 3

/-! ### Section 2: Unconditional Structural Core of `G = H - e` -/

lemma deleteEdge_adj_iff {V : Type*} (H : SimpleGraph V) (u v x y : V) :
    (H.deleteEdges {s(u, v)}).Adj x y ↔ H.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  simp [SimpleGraph.deleteEdges_adj]

theorem cubic_deleteEdge_isNear2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : IsCubic H) {u v : V} (huv : H.Adj u v) :
    IsNear2 (H.deleteEdges {s(u, v)}) u v := by
  classical
  have hne : u ≠ v := H.ne_of_adj huv
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · simp [SimpleGraph.deleteEdges_adj]
  · have hnf : (H.deleteEdges {s(u, v)}).neighborFinset u = (H.neighborFinset u).erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hneq⟩
        refine ⟨?_, hadj⟩
        intro hw
        apply hneq
        exact Or.inl ⟨trivial, hw⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hw rfl
        · exact hne h1
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H u v).mpr huv)]
    have := hH u
    rw [SimpleGraph.degree] at this
    omega
  · have hnf : (H.deleteEdges {s(u, v)}).neighborFinset v = (H.neighborFinset v).erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hneq⟩
        refine ⟨?_, hadj⟩
        intro hw
        apply hneq
        exact Or.inr ⟨trivial, hw⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact hne h1.symm
        · exact hw rfl
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H v u).mpr huv.symm)]
    have := hH v
    rw [SimpleGraph.degree] at this
    omega
  · intro w hwu hwv
    have hnf : (H.deleteEdges {s(u, v)}).neighborFinset w = H.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff]
      constructor
      · exact fun h => h.1
      · intro hadj
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hwu h1
        · exact hwv h1
    rw [SimpleGraph.degree, hnf]
    exact hH w

theorem cutEdges_deleteEdge_card_eq_of_same_side {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (S : Finset V) (hsame : u ∈ S ↔ v ∈ S) :
    (CutEdges (H.deleteEdges {s(u, v)}) S).card = (CutEdges H S).card := by
  classical
  congr 1
  ext ⟨a, b⟩
  simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, hadj, _⟩
    exact ⟨hab, hadj⟩
  · rintro ⟨⟨ha, hb⟩, hadj⟩
    refine ⟨⟨ha, hb⟩, hadj, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hb (hsame.mp ha)
    · exact hb (hsame.mpr ha)

theorem cutEdges_deleteEdge_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (S : Finset V) :
    (CutEdges H S).card ≤ (CutEdges (H.deleteEdges {s(u, v)}) S).card + 1 := by
  classical
  by_cases hsame : u ∈ S ↔ v ∈ S
  · rw [cutEdges_deleteEdge_card_eq_of_same_side H u v S hsame]
    omega
  · have hcases : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
      by_cases hu : u ∈ S
      · exact Or.inl ⟨hu, fun hv => hsame ⟨fun _ => hv, fun _ => hu⟩⟩
      · by_cases hv : v ∈ S
        · exact Or.inr ⟨hv, hu⟩
        · exfalso; exact hsame ⟨fun h => absurd h hu, fun h => absurd h hv⟩
    rcases hcases with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hsub : CutEdges H S ⊆ insert (u, v) (CutEdges (H.deleteEdges {s(u, v)}) S) := by
        intro ⟨a, b⟩ hab
        simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
        simp only [Finset.mem_insert, Prod.mk.injEq, CutEdges, Finset.mem_filter,
          Finset.mem_product, Finset.mem_compl, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        by_cases hEq : a = u ∧ b = v
        · exact Or.inl hEq
        · right
          refine ⟨hab.1, hab.2, ?_⟩
          rintro (h1 | ⟨rfl, rfl⟩)
          · exact hEq h1
          · exact hv hab.1.1
      calc (CutEdges H S).card
          ≤ (insert (u, v) (CutEdges (H.deleteEdges {s(u, v)}) S)).card := Finset.card_le_card hsub
        _ ≤ (CutEdges (H.deleteEdges {s(u, v)}) S).card + 1 := Finset.card_insert_le _ _
    · have hsub : CutEdges H S ⊆ insert (v, u) (CutEdges (H.deleteEdges {s(u, v)}) S) := by
        intro ⟨a, b⟩ hab
        simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
        simp only [Finset.mem_insert, Prod.mk.injEq, CutEdges, Finset.mem_filter,
          Finset.mem_product, Finset.mem_compl, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        by_cases hEq : a = v ∧ b = u
        · exact Or.inl hEq
        · right
          refine ⟨hab.1, hab.2, ?_⟩
          rintro (⟨rfl, rfl⟩ | h2)
          · exact hu hab.1.1
          · exact hEq h2
      calc (CutEdges H S).card
          ≤ (insert (v, u) (CutEdges (H.deleteEdges {s(u, v)}) S)).card := Finset.card_le_card hsub
        _ ≤ (CutEdges (H.deleteEdges {s(u, v)}) S).card + 1 := Finset.card_insert_le _ _

theorem cubic_3ec_deleteEdge_twoEdgeConn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h3 : IsKEdgeConn H 3) (u v : V) :
    IsKEdgeConn (H.deleteEdges {s(u, v)}) 2 := by
  classical
  intro S hS hSc
  have hH3 := h3 S hS hSc
  have hge := cutEdges_deleteEdge_card_ge H u v S
  omega

theorem cubic_3ec_deleteEdge_twoCut_separates_ports {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h3 : IsKEdgeConn H 3) (u v : V) (S : Finset V)
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcut2 : (CutEdges (H.deleteEdges {s(u, v)}) S).card = 2) :
    (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  classical
  by_contra hnot
  have hsame : u ∈ S ↔ v ∈ S := by
    constructor
    · intro hu
      by_contra hv
      exact hnot (Or.inl ⟨hu, hv⟩)
    · intro hv
      by_contra hu
      exact hnot (Or.inr ⟨hv, hu⟩)
  have heq := cutEdges_deleteEdge_card_eq_of_same_side H u v S hsame
  have hH3 := h3 S hS hSc
  omega

theorem subcubic_twoEdgeConn_no_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ w : V, G.degree w ≤ 3)
    (h2 : IsKEdgeConn G 2)
    (x : V) (A B : Finset V)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hxA : x ∉ A) (hxB : x ∉ B)
    (hdisj : Disjoint A B)
    (hcov : ∀ w : V, w = x ∨ w ∈ A ∨ w ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  by_contra hno
  push Not at hno
  have hAc : Aᶜ.Nonempty := ⟨x, Finset.mem_compl.mpr hxA⟩
  have hBc : Bᶜ.Nonempty := ⟨x, Finset.mem_compl.mpr hxB⟩
  have hcutA := h2 A hA hAc
  have hcutB := h2 B hB hBc
  have hmapA : (CutEdges G A).card ≤ (A.filter (G.Adj x)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      have hp2 : p.2 = x := by
        rcases hcov p.2 with rfl | h2A | h2B
        · rfl
        · exact absurd h2A hp.1.2
        · exact absurd hp.2 (hno p.1 hp.1.1 p.2 h2B)
      rw [hp2] at hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.1, hp.2.symm⟩)
    · intro p hp q hq hfst
      simp only [Finset.mem_coe, CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp hq
      have hp2 : p.2 = x := by
        rcases hcov p.2 with rfl | h2A | h2B
        · rfl
        · exact absurd h2A hp.1.2
        · exact absurd hp.2 (hno p.1 hp.1.1 p.2 h2B)
      have hq2 : q.2 = x := by
        rcases hcov q.2 with rfl | h2A | h2B
        · rfl
        · exact absurd h2A hq.1.2
        · exact absurd hq.2 (hno q.1 hq.1.1 q.2 h2B)
      exact Prod.ext hfst (hp2.trans hq2.symm)
  have hmapB : (CutEdges G B).card ≤ (B.filter (G.Adj x)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      have hp2 : p.2 = x := by
        rcases hcov p.2 with rfl | h2A | h2B
        · rfl
        · exact absurd hp.2.symm (hno p.2 h2A p.1 hp.1.1)
        · exact absurd h2B hp.1.2
      rw [hp2] at hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.1, hp.2.symm⟩)
    · intro p hp q hq hfst
      simp only [Finset.mem_coe, CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp hq
      have hp2 : p.2 = x := by
        rcases hcov p.2 with rfl | h2A | h2B
        · rfl
        · exact absurd hp.2.symm (hno p.2 h2A p.1 hp.1.1)
        · exact absurd h2B hp.1.2
      have hq2 : q.2 = x := by
        rcases hcov q.2 with rfl | h2A | h2B
        · rfl
        · exact absurd hq.2.symm (hno q.2 h2A q.1 hq.1.1)
        · exact absurd h2B hq.1.2
      exact Prod.ext hfst (hp2.trans hq2.symm)
  have hdisjF : Disjoint (A.filter (G.Adj x)) (B.filter (G.Adj x)) :=
    Finset.disjoint_filter_filter hdisj
  have hsubN : (A.filter (G.Adj x)) ∪ (B.filter (G.Adj x)) ⊆ G.neighborFinset x := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
    rcases hw with ⟨_, hadj⟩ | ⟨_, hadj⟩ <;> exact hadj
  have hsum : (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card ≤ G.degree x := by
    rw [← Finset.card_union_of_disjoint hdisjF, SimpleGraph.degree]
    exact Finset.card_le_card hsubN
  have hdeg := hsub x
  omega

theorem uv_cycle_cross_bridge_cut_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : IsCubic H) (h3 : IsKEdgeConn H 3)
    {u v : V} (huv : H.Adj u v)
    (A B : Finset V)
    (hA : A.Nonempty) (_hB : B.Nonempty)
    (huA : u ∉ A) (hvA : v ∉ A) (_huB : u ∉ B) (_hvB : v ∉ B)
    (hdisj : Disjoint A B)
    (hcov : ∀ w : V, w = u ∨ w = v ∨ w ∈ A ∨ w ∈ B)
    (hu_in_B : ∃ b ∈ B, (H.deleteEdges {s(u, v)}).Adj u b)
    (hv_in_B : ∃ b ∈ B, (H.deleteEdges {s(u, v)}).Adj v b) :
    ∃ a ∈ A, ∃ b ∈ B, (H.deleteEdges {s(u, v)}).Adj a b := by
  classical
  let G := H.deleteEdges {s(u, v)}
  have hnear : IsNear2 G u v := cubic_deleteEdge_isNear2 H hH huv
  by_contra hno
  push Not at hno
  have hAc : Aᶜ.Nonempty := ⟨u, Finset.mem_compl.mpr huA⟩
  have hcutH : 3 ≤ (CutEdges H A).card := h3 A hA hAc
  have hsame : u ∈ A ↔ v ∈ A := ⟨fun h => absurd h huA, fun h => absurd h hvA⟩
  have hcutEq : (CutEdges G A).card = (CutEdges H A).card :=
    cutEdges_deleteEdge_card_eq_of_same_side H u v A hsame
  have hpart : CutEdges G A ⊆
      ((A.filter (G.Adj u)).image fun a => (a, u)) ∪
      ((A.filter (G.Adj v)).image fun a => (a, v)) := by
    intro p hp
    simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    rcases hcov p.2 with rfl | rfl | h2A | h2B
    · exact Or.inl ⟨p.1, ⟨hp.1.1, hp.2.symm⟩, rfl, rfl⟩
    · exact Or.inr ⟨p.1, ⟨hp.1.1, hp.2.symm⟩, rfl, rfl⟩
    · exact absurd h2A hp.1.2
    · exact absurd hp.2 (hno p.1 hp.1.1 p.2 h2B)
  have hu_card : (A.filter (G.Adj u)).card ≤ 1 := by
    rcases hu_in_B with ⟨bu, hbuB, hbuAdj⟩
    have hbuNotA : bu ∉ A := Finset.disjoint_right.mp hdisj hbuB
    have hsub : A.filter (G.Adj u) ⊆ (G.neighborFinset u).erase bu := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => hbuNotA (h ▸ hw.1), hw.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u bu).mpr hbuAdj)] at h1
    have hdu := hnear.2.2.1
    rw [SimpleGraph.degree] at hdu
    omega
  have hv_card : (A.filter (G.Adj v)).card ≤ 1 := by
    rcases hv_in_B with ⟨bv, hbvB, hbvAdj⟩
    have hbvNotA : bv ∉ A := Finset.disjoint_right.mp hdisj hbvB
    have hsub : A.filter (G.Adj v) ⊆ (G.neighborFinset v).erase bv := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => hbvNotA (h ▸ hw.1), hw.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v bv).mpr hbvAdj)] at h1
    have hdv := hnear.2.2.2.1
    rw [SimpleGraph.degree] at hdv
    omega
  have hle : (CutEdges G A).card ≤ 2 := by
    calc (CutEdges G A).card
        ≤ (((A.filter (G.Adj u)).image fun a => (a, u)) ∪
            ((A.filter (G.Adj v)).image fun a => (a, v))).card := Finset.card_le_card hpart
      _ ≤ ((A.filter (G.Adj u)).image fun a => (a, u)).card +
          ((A.filter (G.Adj v)).image fun a => (a, v)).card := Finset.card_union_le _ _
      _ ≤ (A.filter (G.Adj u)).card + (A.filter (G.Adj v)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 1 + 1 := Nat.add_le_add hu_card hv_card
      _ = 2 := rfl
  omega

/-! ### Section 3: Exact F_2 Theta-Graph & K_4-Subdivision Cycle-Space Identities -/

theorem uv_theta_cycle_space_identity (a1 b1 a2 b2 q : ℕ) :
    let L0 := a1 + b1 + a2 + b2
    let Lu := a1 + a2 + q
    let Lv := b1 + b2 + q
    let P12 := a1 + q + b2
    let P21 := a2 + q + b1
    Lu + Lv = L0 + 2 * q ∧ Lu + Lv = P12 + P21 ∧ Even (L0 + Lu + Lv) := by
  refine ⟨by omega, by omega, ?_⟩
  refine ⟨a1 + b1 + a2 + b2 + q, by omega⟩

theorem uv_theta_even_parity_dichotomy (a1 b1 a2 b2 q : ℕ) :
    let L0 := a1 + b1 + a2 + b2
    let Lu := a1 + a2 + q
    let Lv := b1 + b2 + q
    (Even L0 ∨ Even Lu ∨ Even Lv) ∧ (Odd L0 → (Even Lu ↔ Odd Lv)) := by
  have hsum : Even ((a1 + b1 + a2 + b2) + (a1 + a2 + q) + (b1 + b2 + q)) :=
    ⟨a1 + b1 + a2 + b2 + q, by omega⟩
  constructor
  · by_cases h0 : Even (a1 + b1 + a2 + b2)
    · exact Or.inl h0
    · by_cases hu : Even (a1 + a2 + q)
      · exact Or.inr (Or.inl hu)
      · right; right
        rw [Nat.not_even_iff_odd] at h0 hu
        rcases h0 with ⟨k0, hk0⟩
        rcases hu with ⟨ku, hku⟩
        rcases hsum with ⟨ks, hks⟩
        exact ⟨ks - k0 - ku - 1, by omega⟩
  · intro hodd
    rcases hodd with ⟨k0, hk0⟩
    rcases hsum with ⟨ks, hks⟩
    constructor
    · rintro ⟨ku, hku⟩
      exact ⟨ks - k0 - ku - 1, by omega⟩
    · rintro ⟨kv, hkv⟩
      exact ⟨ks - k0 - kv - 1, by omega⟩

theorem k4_subdivision_seven_cycles_parity (x1 x2 x3 x4 q1 q2 : ℕ) :
    let L := x1 + x2 + x3 + x4
    let C1 := x1 + x2 + q1
    let C2 := x3 + x4 + q1
    let C3 := x2 + x3 + q2
    let C4 := x4 + x1 + q2
    let C5 := x1 + x3 + q1 + q2
    let C6 := x2 + x4 + q1 + q2
    C1 + C2 = L + 2 * q1 ∧
    C3 + C4 = L + 2 * q2 ∧
    C5 + C6 = L + 2 * q1 + 2 * q2 ∧
    3 ≤ (if Even L then 1 else 0) + (if Even C1 then 1 else 0) +
        (if Even C2 then 1 else 0) + (if Even C3 then 1 else 0) +
        (if Even C4 then 1 else 0) + (if Even C5 then 1 else 0) +
        (if Even C6 then 1 else 0) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have h_even_iff : ∀ n : ℕ, Even n ↔ n % 2 = 0 := fun n => Nat.even_iff
  simp only [h_even_iff]
  by_cases hL : (x1 + x2 + x3 + x4) % 2 = 0 <;>
  by_cases h1 : (x1 + x2 + q1) % 2 = 0 <;>
  by_cases h3 : (x2 + x3 + q2) % 2 = 0 <;>
  by_cases h5 : (x1 + x3 + q1 + q2) % 2 = 0 <;>
  split_ifs <;> omega

/-! ### Section 4: Dyadic-Octave, Brown, Even-Brown, & Signed-Detour Forcing -/

theorem exists_pow2_in_dyadic_interval {a b : ℕ}
    (_ha : 3 ≤ a) (hb : 4 ≤ b) (hspan : 2 * a ≤ b + 2) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ IsPow2Ge4 L := by
  by_cases ha4 : a ≤ 4
  · exact ⟨4, ha4, hb, ⟨2, le_rfl, rfl⟩⟩
  · have hne : a - 1 ≠ 0 := by omega
    set k := Nat.log 2 (a - 1) + 1
    have hlog_le : 2 ^ Nat.log 2 (a - 1) ≤ a - 1 := Nat.pow_log_le_self 2 hne
    have hlt_pow : a - 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (a - 1)
    have hk2 : 2 ≤ k := by
      have h4 : 2 ^ 2 ≤ a - 1 := by omega
      have h2le : 2 ≤ Nat.log 2 (a - 1) := Nat.le_log_of_pow_le (by norm_num) h4
      omega
    have hpow_le : 2 ^ k ≤ 2 * (a - 1) := by
      rw [show k = Nat.log 2 (a - 1) + 1 from rfl, pow_succ]
      omega
    refine ⟨2 ^ k, by omega, by omega, ⟨k, hk2, rfl⟩⟩

theorem exists_pow2_in_even_dyadic_interval {a b : ℕ}
    (ha : 4 ≤ a) (ha_even : Even a) (hspan : 2 * a ≤ b + 4) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ Even L ∧ IsPow2Ge4 L := by
  by_cases hpow : ∃ k : ℕ, 2 ≤ k ∧ a = 2 ^ k
  · rcases hpow with ⟨k, hk, rfl⟩
    exact ⟨2 ^ k, le_rfl, by omega, ha_even, ⟨k, hk, rfl⟩⟩
  · have hne : a - 1 ≠ 0 := by omega
    set k := Nat.log 2 (a - 1) + 1
    have hlog_le : 2 ^ Nat.log 2 (a - 1) ≤ a - 1 := Nat.pow_log_le_self 2 hne
    have hlt_pow : a - 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (a - 1)
    have hk2 : 2 ≤ k := by
      have hlog1 : 1 ≤ Nat.log 2 (a - 1) :=
        Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ a - 1)
      omega
    have hlog_ge2 : 2 ≤ Nat.log 2 (a - 1) := by
      by_contra hlt
      have hlog_eq : Nat.log 2 (a - 1) = 1 := by
        have h1 : 1 ≤ Nat.log 2 (a - 1) :=
          Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ a - 1)
        omega
      have hk_eq : k = 2 := by omega
      rw [hk_eq] at hlt_pow
      have : a = 4 := by omega
      exact hpow ⟨2, le_rfl, this⟩
    have hpow_even : Even (2 ^ Nat.log 2 (a - 1)) := by
      rw [Nat.even_pow]
      exact ⟨⟨1, rfl⟩, by omega⟩
    have hstrict : 2 ^ Nat.log 2 (a - 1) ≤ a - 2 := by
      rcases ha_even with ⟨m, hm⟩
      rcases hpow_even with ⟨r, hr⟩
      omega
    have hpow_le : 2 ^ k ≤ 2 * (a - 2) := by
      rw [show k = Nat.log 2 (a - 1) + 1 from rfl, pow_succ]
      omega
    have h2k_even : Even (2 ^ k) := by
      rw [Nat.even_pow]
      exact ⟨⟨1, rfl⟩, by omega⟩
    refine ⟨2 ^ k, by omega, by omega, h2k_even, ⟨k, hk2, rfl⟩⟩

/-- Brown completeness with step `s` (`s = 1` contiguous, `s = 2` even-stride).
    Stored in reverse-prefix (append) order: `ds` has each element `d ≤ s + prefix_sum`. -/
def StepComplete (s : ℕ) : List ℕ → Prop
  | [] => True
  | d :: rest => StepComplete s rest ∧ d ≤ s + rest.sum

def SubsetSumOf : List ℕ → ℕ → Prop
  | [], t => t = 0
  | d :: rest, t => SubsetSumOf rest t ∨ (d ≤ t ∧ SubsetSumOf rest (t - d))

theorem brown_complete_subset_sums (ds : List ℕ) (hB : StepComplete 1 ds) :
    ∀ t : ℕ, t ≤ ds.sum → SubsetSumOf ds t := by
  induction ds with
  | nil =>
    intro t ht
    simp only [List.sum_nil] at ht
    exact Nat.eq_zero_of_le_zero ht
  | cons d rest ih =>
    rcases hB with ⟨hrest, hd⟩
    intro t ht
    simp only [List.sum_cons] at ht
    by_cases hle : t ≤ rest.sum
    · exact Or.inl (ih hrest t hle)
    · right
      have hd_le : d ≤ t := by omega
      refine ⟨hd_le, ih hrest (t - d) (by omega)⟩

theorem even_brown_complete_subset_sums (ds : List ℕ)
    (heven : ∀ d ∈ ds, Even d) (hB : StepComplete 2 ds) :
    ∀ t : ℕ, Even t → t ≤ ds.sum → SubsetSumOf ds t := by
  induction ds with
  | nil =>
    intro t _ ht
    simp only [List.sum_nil] at ht
    exact Nat.eq_zero_of_le_zero ht
  | cons d rest ih =>
    rcases hB with ⟨hrest, hd⟩
    have hd_even : Even d := heven d (List.mem_cons_self ..)
    have hrest_even : ∀ x ∈ rest, Even x := fun x hx => heven x (List.mem_cons_of_mem d hx)
    intro t ht_even ht_le
    simp only [List.sum_cons] at ht_le
    by_cases hle : t ≤ rest.sum
    · exact Or.inl (ih hrest_even hrest t ht_even hle)
    · right
      have hrest_sum_even : Even rest.sum := by
        clear hd hle ht_le ht_even hd_even hrest ih heven
        induction rest with
        | nil => exact ⟨0, rfl⟩
        | cons a l ihl =>
          simp only [List.sum_cons]
          exact Even.add (hrest_even a (List.mem_cons_self ..))
            (ihl fun x hx => hrest_even x (List.mem_cons_of_mem a hx))
      have hd_le : d ≤ t := by
        rcases ht_even with ⟨kt, hkt⟩
        rcases hrest_sum_even with ⟨kr, hkr⟩
        omega
      have hsub_even : Even (t - d) := by
        rcases ht_even with ⟨kt, hkt⟩
        rcases hd_even with ⟨kd, hkd⟩
        exact ⟨kt - kd, by omega⟩
      refine ⟨hd_le, ih hrest_even hrest (t - d) hsub_even (by omega)⟩

/-- Realized signed subset sum of `deltas : List ℤ` selected by boolean list `mask`. -/
def signedSum : List ℤ → List Bool → ℤ
  | [], _ => 0
  | _, [] => 0
  | d :: ds, b :: bs => (if b then d else 0) + signedSum ds bs

def posSum (deltas : List ℤ) : ℕ :=
  (deltas.filter (fun d => decide (0 < d))).map Int.natAbs |>.sum

def negSum (deltas : List ℤ) : ℕ :=
  (deltas.filter (fun d => decide (d < 0))).map Int.natAbs |>.sum

lemma posSum_add_negSum (deltas : List ℤ) :
    posSum deltas + negSum deltas = (deltas.map Int.natAbs).sum := by
  induction deltas with
  | nil => rfl
  | cons d ds ih =>
    simp only [posSum, negSum, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hpos : 0 < d
    · have hnotneg : ¬ (d < 0) := by omega
      simp [hpos, hnotneg]
      omega
    · by_cases hneg : d < 0
      · simp [hpos, hneg]
        omega
      · have hd0 : d = 0 := by omega
        subst hd0
        simp [ih]

lemma exists_mask_of_subsetSum_abs (deltas : List ℤ) {t : ℕ}
    (ht : SubsetSumOf (deltas.map Int.natAbs) t) :
    ∃ mask : List Bool, mask.length = deltas.length ∧
      signedSum deltas mask = (t : ℤ) - (negSum deltas : ℤ) := by
  induction deltas generalizing t with
  | nil =>
    simp only [List.map_nil, SubsetSumOf] at ht
    subst ht
    exact ⟨[], rfl, by simp [signedSum, negSum]⟩
  | cons d ds ih =>
    simp only [List.map_cons, SubsetSumOf] at ht
    rcases ht with hskip | ⟨hle, htake⟩
    · rcases ih hskip with ⟨mask, hlen, hsum⟩
      by_cases hneg : d < 0
      · refine ⟨true :: mask, by simp [hlen], ?_⟩
        simp only [signedSum, ite_true, negSum, List.filter_cons, decide_eq_true hneg,
          List.map_cons, List.sum_cons, Nat.cast_add]
        have hd_eq : d = - (d.natAbs : ℤ) := by omega
        rw [hsum]
        simp only [negSum] at *
        omega
      · refine ⟨false :: mask, by simp [hlen], ?_⟩
        simp only [signedSum, Bool.false_eq_true, ite_false, zero_add, negSum, List.filter_cons,
          decide_eq_false hneg]
        exact hsum
    · rcases ih htake with ⟨mask, hlen, hsum⟩
      by_cases hneg : d < 0
      · refine ⟨false :: mask, by simp [hlen], ?_⟩
        simp only [signedSum, Bool.false_eq_true, ite_false, zero_add, negSum, List.filter_cons,
          decide_eq_true hneg, ite_true, List.map_cons, List.sum_cons, Nat.cast_add]
        rw [hsum]
        simp only [negSum] at *
        omega
      · refine ⟨true :: mask, by simp [hlen], ?_⟩
        simp only [signedSum, ite_true, negSum, List.filter_cons, decide_eq_false hneg,
          Bool.false_eq_true, ite_false]
        have hd_eq : d = (d.natAbs : ℤ) := by omega
        rw [hsum]
        simp only [negSum] at *
        omega

theorem signed_detour_brown_interval (L : ℕ) (deltas : List ℤ)
    (hB : StepComplete 1 (deltas.map Int.natAbs))
    (hL : negSum deltas ≤ L) :
    ∀ target : ℕ, L - negSum deltas ≤ target → target ≤ L + posSum deltas →
      ∃ mask : List Bool, mask.length = deltas.length ∧
        (L : ℤ) + signedSum deltas mask = (target : ℤ) := by
  intro target hlo hhi
  set t := target - (L - negSum deltas)
  have ht_le : t ≤ (deltas.map Int.natAbs).sum := by
    rw [← posSum_add_negSum]
    omega
  have hss := brown_complete_subset_sums (deltas.map Int.natAbs) hB t ht_le
  rcases exists_mask_of_subsetSum_abs deltas hss with ⟨mask, hlen, hsum⟩
  refine ⟨mask, hlen, ?_⟩
  rw [hsum]
  omega

theorem signed_detour_dyadic_octave_forcing (L : ℕ) (deltas : List ℤ)
    (hB : StepComplete 1 (deltas.map Int.natAbs))
    (hmin : negSum deltas + 3 ≤ L)
    (hmax : 4 ≤ L + posSum deltas)
    (hspan : L ≤ posSum deltas + 2 * negSum deltas + 2) :
    ∃ mask : List Bool, ∃ target : ℕ, mask.length = deltas.length ∧
      (L : ℤ) + signedSum deltas mask = (target : ℤ) ∧ IsPow2Ge4 target := by
  have hdyad := exists_pow2_in_dyadic_interval (a := L - negSum deltas) (b := L + posSum deltas)
    (by omega) hmax (by omega)
  rcases hdyad with ⟨target, hlo, hhi, hpow⟩
  rcases signed_detour_brown_interval L deltas hB (by omega) target hlo hhi with ⟨mask, hlen, heq⟩
  exact ⟨mask, target, hlen, heq, hpow⟩

theorem signed_detour_even_octave_forcing (L : ℕ) (deltas : List ℤ)
    (hLeven : Even L)
    (hDeven : ∀ d ∈ deltas, Even d.natAbs)
    (hB : StepComplete 2 (deltas.map Int.natAbs))
    (hmin : negSum deltas + 4 ≤ L)
    (hspan : L ≤ posSum deltas + 2 * negSum deltas + 4) :
    ∃ mask : List Bool, ∃ target : ℕ, mask.length = deltas.length ∧
      (L : ℤ) + signedSum deltas mask = (target : ℤ) ∧ IsPow2Ge4 target := by
  have hneg_even : Even (negSum deltas) := by
    have hsub : ∀ d ∈ deltas.filter (fun d => decide (d < 0)), Even d.natAbs :=
      fun d hd => hDeven d (List.mem_of_mem_filter hd)
    unfold negSum
    generalize deltas.filter (fun d => decide (d < 0)) = xs at hsub ⊢
    induction xs with
    | nil => exact ⟨0, rfl⟩
    | cons x l ihl =>
      simp only [List.map_cons, List.sum_cons]
      exact Even.add (hsub x (List.mem_cons_self ..))
        (ihl fun y hy => hsub y (List.mem_cons_of_mem x hy))
  have ha_even : Even (L - negSum deltas) := by
    rcases hLeven with ⟨kL, hkL⟩
    rcases hneg_even with ⟨kn, hkn⟩
    exact ⟨kL - kn, by omega⟩
  have hdyad := exists_pow2_in_even_dyadic_interval (a := L - negSum deltas) (b := L + posSum deltas)
    (by omega) ha_even (by omega)
  rcases hdyad with ⟨target, hlo, hhi, ht_even, hpow⟩
  set t := target - (L - negSum deltas)
  have ht_even' : Even t := by
    rcases ht_even with ⟨k1, hk1⟩
    rcases ha_even with ⟨k2, hk2⟩
    exact ⟨k1 - k2, by omega⟩
  have ht_le : t ≤ (deltas.map Int.natAbs).sum := by
    rw [← posSum_add_negSum]
    omega
  have hmap_even : ∀ x ∈ deltas.map Int.natAbs, Even x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    exact hDeven d hd
  have hss := even_brown_complete_subset_sums (deltas.map Int.natAbs) hmap_even hB t ht_even' ht_le
  rcases exists_mask_of_subsetSum_abs deltas hss with ⟨mask, hlen, hsum⟩
  refine ⟨mask, target, hlen, ?_, hpow⟩
  rw [hsum]
  omega

theorem egrob_signed_detour_slack_edge_avoidance (L : ℕ) (d0 : ℤ) (rest : List ℤ)
    (hB : StepComplete 1 (rest.map Int.natAbs))
    (hmin0 : negSum rest + 3 ≤ L)
    (hmax0 : 4 ≤ L + posSum rest)
    (hspan0 : L ≤ posSum rest + 2 * negSum rest + 2)
    (hmin1 : negSum rest + 3 ≤ (L : ℤ) + d0)
    (hmax1 : 4 ≤ (L : ℤ) + d0 + posSum rest)
    (hspan1 : (L : ℤ) + d0 ≤ posSum rest + 2 * negSum rest + 2) :
    (∃ mask : List Bool, ∃ t0 : ℕ, mask.length = rest.length ∧
        (L : ℤ) + signedSum (d0 :: rest) (false :: mask) = (t0 : ℤ) ∧ IsPow2Ge4 t0) ∧
    (∃ mask : List Bool, ∃ t1 : ℕ, mask.length = rest.length ∧
        (L : ℤ) + signedSum (d0 :: rest) (true :: mask) = (t1 : ℤ) ∧ IsPow2Ge4 t1) := by
  constructor
  · rcases signed_detour_dyadic_octave_forcing L rest hB hmin0 hmax0 hspan0 with
      ⟨mask, t0, hlen, heq, hpow⟩
    refine ⟨mask, t0, hlen, ?_, hpow⟩
    simpa [signedSum] using heq
  · set L1 : ℕ := ((L : ℤ) + d0).toNat
    have hL1 : (L1 : ℤ) = (L : ℤ) + d0 := Int.toNat_of_nonneg (by omega)
    rcases signed_detour_dyadic_octave_forcing L1 rest hB (by omega) (by omega) (by omega) with
      ⟨mask, t1, hlen, heq, hpow⟩
    refine ⟨mask, t1, hlen, ?_, hpow⟩
    simp only [signedSum, ite_true]
    omega

/-! ### Section 5: Graph-Level Realization on `SimpleGraph V` (Alternating Choice-Slot Rings) -/

private lemma walk_getVert_eq_support_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.support.length),
      p.getVert i = p.support[i]'hi
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ q, i + 1, hi => by
    simpa [SimpleGraph.Walk.getVert, SimpleGraph.Walk.support_cons] using
      walk_getVert_eq_support_getElem q i (by simpa [SimpleGraph.Walk.support_cons] using hi)

private lemma walk_edges_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.edges.length),
      p.edges[i]'hi = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => by simp [SimpleGraph.Walk.getVert]
  | _, _, .cons _ q, i + 1, hi => by
    simpa [SimpleGraph.Walk.getVert, SimpleGraph.Walk.edges_cons] using
      walk_edges_getElem q i (by simpa [SimpleGraph.Walk.edges_cons] using hi)

private lemma walk_support_cons_tail {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (q : G.Walk u v), q.support = u :: q.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma walk_support_tail_append {V : Type*} {G : SimpleGraph V} :
    ∀ {u w v : V} (p : G.Walk u w) (q : G.Walk w v),
      (p.append q).support.tail = p.support.tail ++ q.support.tail
  | _, _, _, .nil, _ => by simp
  | _, _, _, .cons _ .nil, q => by
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.singleton_append]
    exact walk_support_cons_tail q
  | _, _, _, .cons _ (.cons h' p'), q => by
    have ih := walk_support_tail_append (.cons h' p') q
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons,
      List.tail_cons, List.cons_append] at ih ⊢
    rw [ih]

/-- A closed walk of length `≥ 3` with `p.support.tail.Nodup` is a genuine simple cycle. -/
theorem isCycle_of_support_tail_nodup {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) :
    p.IsCycle := by
  have hne : p ≠ SimpleGraph.Walk.nil := by
    intro h
    subst h
    simp at hlen
  have htrail : p.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, List.nodup_iff_injective_get]
    have hsymm : ∀ a b : Fin p.edges.length, p.edges.get a = p.edges.get b → a.val < b.val → False := by
      intro i j hij hlt
      have hi_len : i.val < p.length := by simpa [SimpleGraph.Walk.length_edges] using i.isLt
      have hj_len : j.val < p.length := by simpa [SimpleGraph.Walk.length_edges] using j.isLt
      have he_i : p.edges.get i = s(p.getVert i.val, p.getVert (i.val + 1)) := by
        rw [List.get_eq_getElem]
        exact walk_edges_getElem p i.val i.isLt
      have he_j : p.edges.get j = s(p.getVert j.val, p.getVert (j.val + 1)) := by
        rw [List.get_eq_getElem]
        exact walk_edges_getElem p j.val j.isLt
      rw [he_i, he_j, Sym2.eq_iff] at hij
      have htail_inj : ∀ a b : ℕ, a < p.length → b < p.length →
          p.getVert (a + 1) = p.getVert (b + 1) → a = b := by
        intro a b ha hb heq
        have hlen_tail : p.support.tail.length = p.length := by
          simp [SimpleGraph.Walk.length_support]
        have ha' : a < p.support.tail.length := by omega
        have hb' : b < p.support.tail.length := by omega
        have hga : p.support.tail.get ⟨a, ha'⟩ = p.getVert (a + 1) := by
          rw [List.get_eq_getElem, List.getElem_tail,
            walk_getVert_eq_support_getElem p (a + 1) (by rw [SimpleGraph.Walk.length_support]; omega)]
        have hgb : p.support.tail.get ⟨b, hb'⟩ = p.getVert (b + 1) := by
          rw [List.get_eq_getElem, List.getElem_tail,
            walk_getVert_eq_support_getElem p (b + 1) (by rw [SimpleGraph.Walk.length_support]; omega)]
        have hget : p.support.tail.get ⟨a, ha'⟩ = p.support.tail.get ⟨b, hb'⟩ := by
          rw [hga, hgb, heq]
        have hfin := (List.nodup_iff_injective_get.mp hnodup) hget
        exact congrArg Fin.val hfin
      rcases hij with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have := htail_inj i.val j.val hi_len hj_len h2
        omega
      · by_cases hi0 : i.val = 0
        · have hv0 : p.getVert 0 = p.getVert p.length := by
            simp [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
          rw [hi0] at h1 h2
          rw [hv0] at h1
          have hjp : j.val + 1 = p.length := by
            have := htail_inj (p.length - 1) j.val (by omega) hj_len (by
              have : p.length - 1 + 1 = p.length := by omega
              rw [this]; exact h1)
            omega
          have hj1 : j.val = 1 := by
            have := htail_inj 0 (j.val - 1) (by omega) (by omega) (by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this]; exact h2)
            omega
          omega
        · have hjm : j.val = i.val + 1 := by
            have := htail_inj i.val (j.val - 1) hi_len (by omega) (by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this]; exact h2)
            omega
          have := htail_inj (i.val - 1) j.val (by omega) hj_len (by
            have : i.val - 1 + 1 = i.val := by omega
            rw [this]; exact h1)
          omega
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hlt (fun h => hsymm i j hij h)
    · exact Fin.ext heq
    · exact absurd hgt (fun h => hsymm j i hij.symm h)
  exact SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk htrail hne) hnodup

/-- Inductive Alternating Choice-Slot Chain from `u` to `v` in `G`.
    Each slot offers two walks `p0, p1 : G.Walk u w` with `p0.length ≤ p1.length`. -/
inductive SlotChain {V : Type*} (G : SimpleGraph V) : V → V → Type _
  | nil (u : V) : SlotChain G u u
  | cons {u w v : V} (p0 p1 : G.Walk u w) (rest : SlotChain G w v) : SlotChain G u v

namespace SlotChain

def len {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, SlotChain G u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.len + 1

def baseLen {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, SlotChain G u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons p0 _ rest => p0.length + rest.baseLen

def shiftList {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, SlotChain G u v → List ℕ
  | _, _, .nil _ => []
  | _, _, .cons p0 p1 rest => (p1.length - p0.length) :: rest.shiftList

def AllMonotone {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, SlotChain G u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons p0 p1 rest => p0.length ≤ p1.length ∧ rest.AllMonotone

def tailVerts {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, SlotChain G u v → List V
  | _, _, .nil _ => []
  | _, _, .cons p0 p1 rest => p0.support.tail ++ p1.support.tail ++ rest.tailVerts

def IsDisjoint {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, SlotChain G u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons p0 p1 rest =>
    p0.support.tail.Nodup ∧ p1.support.tail.Nodup ∧
    List.Disjoint p0.support.tail rest.tailVerts ∧
    List.Disjoint p1.support.tail rest.tailVerts ∧
    rest.IsDisjoint

def evalWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, SlotChain G u v → List Bool → G.Walk u v
  | _, _, .nil _, _ => SimpleGraph.Walk.nil
  | _, _, .cons p0 _p1 rest, [] => p0.append (rest.evalWalk [])
  | _, _, .cons p0 p1 rest, b :: bs => (if b then p1 else p0).append (rest.evalWalk bs)

lemma evalWalk_support_tail_subset {V : Type*} {G : SimpleGraph V}
    {u v : V} (c : SlotChain G u v) (mask : List Bool) :
    ∀ x ∈ (c.evalWalk mask).support.tail, x ∈ c.tailVerts := by
  induction c generalizing mask with
  | nil _ =>
    intro x hx
    simp [evalWalk] at hx
  | cons _ _ rest ih =>
    cases mask with
    | nil =>
      intro x hx
      simp only [evalWalk, walk_support_tail_append, List.mem_append, tailVerts] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (ih [] x h2)
    | cons b bs =>
      intro x hx
      simp only [evalWalk, walk_support_tail_append, List.mem_append, tailVerts] at hx ⊢
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (ih bs x h2)
      · simp only [ite_true] at hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (ih bs x h2)

lemma evalWalk_support_tail_nodup {V : Type*} {G : SimpleGraph V}
    {u v : V} (c : SlotChain G u v) (hD : c.IsDisjoint) (mask : List Bool) :
    (c.evalWalk mask).support.tail.Nodup := by
  induction c generalizing mask with
  | nil _ => simp [evalWalk]
  | cons _ _ rest ih =>
    rcases hD with ⟨hn0, hn1, hd0, hd1, hrest⟩
    cases mask with
    | nil =>
      simp only [evalWalk, walk_support_tail_append]
      refine List.nodup_append.mpr ⟨hn0, ih hrest [], ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hd0 hx (evalWalk_support_tail_subset rest [] x hy)
    | cons b bs =>
      simp only [evalWalk, walk_support_tail_append]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine List.nodup_append.mpr ⟨hn0, ih hrest bs, ?_⟩
        intro x hx y hy hxy
        subst hxy
        exact hd0 hx (evalWalk_support_tail_subset rest bs x hy)
      · simp only [ite_true]
        refine List.nodup_append.mpr ⟨hn1, ih hrest bs, ?_⟩
        intro x hx y hy hxy
        subst hxy
        exact hd1 hx (evalWalk_support_tail_subset rest bs x hy)

lemma exists_evalWalk_length_of_subsetSum {V : Type*} {G : SimpleGraph V}
    {u v : V} (c : SlotChain G u v) (hM : c.AllMonotone) {t : ℕ}
    (ht : SubsetSumOf c.shiftList t) :
    ∃ mask : List Bool, (c.evalWalk mask).length = c.baseLen + t := by
  induction c generalizing t with
  | nil _ =>
    simp only [shiftList, SubsetSumOf] at ht
    subst ht
    exact ⟨[], by simp [evalWalk, baseLen]⟩
  | cons _ _ rest ih =>
    rcases hM with ⟨hle01, hrestM⟩
    simp only [shiftList, SubsetSumOf] at ht
    rcases ht with hskip | ⟨hdle, htake⟩
    · rcases ih hrestM hskip with ⟨bs, hbs⟩
      refine ⟨false :: bs, ?_⟩
      simp only [evalWalk, Bool.false_eq_true, ite_false, SimpleGraph.Walk.length_append,
        baseLen, hbs]
      omega
    · rcases ih hrestM htake with ⟨bs, hbs⟩
      refine ⟨true :: bs, ?_⟩
      simp only [evalWalk, ite_true, SimpleGraph.Walk.length_append, baseLen, hbs]
      omega

theorem evalWalk_isCycle {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : SlotChain G v0 v0) (hD : ring.IsDisjoint)
    (mask : List Bool) (hlen : 3 ≤ (ring.evalWalk mask).length) :
    (ring.evalWalk mask).IsCycle :=
  isCycle_of_support_tail_nodup (ring.evalWalk mask) hlen
    (evalWalk_support_tail_nodup ring hD mask)

theorem hasPow2Cycle_of_slotChain_brown {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : SlotChain G v0 v0)
    (hD : ring.IsDisjoint)
    (hM : ring.AllMonotone)
    (hB : StepComplete 1 ring.shiftList)
    (hmin : 3 ≤ ring.baseLen)
    (hmax : 4 ≤ ring.baseLen + ring.shiftList.sum)
    (hspan : ring.baseLen ≤ ring.shiftList.sum + 2) :
    HasPow2Cycle G := by
  rcases exists_pow2_in_dyadic_interval (a := ring.baseLen)
      (b := ring.baseLen + ring.shiftList.sum) hmin hmax (by omega) with
    ⟨L, hlo, hhi, hpow⟩
  have hss := brown_complete_subset_sums ring.shiftList hB (L - ring.baseLen) (by omega)
  rcases exists_evalWalk_length_of_subsetSum ring hM hss with ⟨mask, hlen⟩
  have hlenL : (ring.evalWalk mask).length = L := by omega
  have hcyc : (ring.evalWalk mask).IsCycle :=
    evalWalk_isCycle ring hD mask (by omega)
  exact ⟨v0, ring.evalWalk mask, hcyc, hlenL ▸ hpow⟩

theorem hasPow2Cycle_of_slotChain_evenBrown {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : SlotChain G v0 v0)
    (hD : ring.IsDisjoint)
    (hM : ring.AllMonotone)
    (hbase_even : Even ring.baseLen)
    (hshift_even : ∀ d ∈ ring.shiftList, Even d)
    (hB : StepComplete 2 ring.shiftList)
    (hmin : 4 ≤ ring.baseLen)
    (hspan : ring.baseLen ≤ ring.shiftList.sum + 4) :
    HasPow2Cycle G := by
  rcases exists_pow2_in_even_dyadic_interval (a := ring.baseLen)
      (b := ring.baseLen + ring.shiftList.sum) hmin hbase_even (by omega) with
    ⟨L, hlo, hhi, hLeven, hpow⟩
  have hdiff_even : Even (L - ring.baseLen) := by
    rcases hLeven with ⟨k1, hk1⟩
    rcases hbase_even with ⟨k2, hk2⟩
    exact ⟨k1 - k2, by omega⟩
  have hss := even_brown_complete_subset_sums ring.shiftList hshift_even hB
    (L - ring.baseLen) hdiff_even (by omega)
  rcases exists_evalWalk_length_of_subsetSum ring hM hss with ⟨mask, hlen⟩
  have hlenL : (ring.evalWalk mask).length = L := by omega
  have hcyc : (ring.evalWalk mask).IsCycle :=
    evalWalk_isCycle ring hD mask (by omega)
  exact ⟨v0, ring.evalWalk mask, hcyc, hlenL ▸ hpow⟩

/-- Direct `NoCubicHittingEdge3EC` / `EGRob3ConnCoreSharp` Closure Gate:
    If `H - e` admits a Brown-complete or Even-Brown-complete disjoint `SlotChain` ring
    meeting the dyadic-octave span bound, then `e = s(u, v)` CANNOT hit all `2^k`-cycles of `H`. -/
theorem no_hitting_edge_of_slotChain {V : Type*}
    (H : SimpleGraph V) (u v v0 : V)
    (ring : SlotChain (H.deleteEdges {s(u, v)}) v0 v0)
    (hD : ring.IsDisjoint) (hM : ring.AllMonotone)
    (hcrit :
      (StepComplete 1 ring.shiftList ∧ 3 ≤ ring.baseLen ∧
        4 ≤ ring.baseLen + ring.shiftList.sum ∧ ring.baseLen ≤ ring.shiftList.sum + 2) ∨
      (Even ring.baseLen ∧ (∀ d ∈ ring.shiftList, Even d) ∧
        StepComplete 2 ring.shiftList ∧ 4 ≤ ring.baseLen ∧
        ring.baseLen ≤ ring.shiftList.sum + 4)) :
    HasPow2Cycle (H.deleteEdges {s(u, v)}) := by
  rcases hcrit with ⟨hB, hmin, hmax, hspan⟩ | ⟨he, hse, hB, hmin, hspan⟩
  · exact hasPow2Cycle_of_slotChain_brown ring hD hM hB hmin hmax hspan
  · exact hasPow2Cycle_of_slotChain_evenBrown ring hD hM he hse hB hmin hspan

end SlotChain

end E64Wave11Agent2
