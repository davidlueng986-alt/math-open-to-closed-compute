import Mathlib

/-!
# Wave 16 Agent 5 — Single Giant High-Attachment Tutte Bridge Closer (Erdős Problem #64)

Attacks the single remaining gap on DAG Branch 2C localized by Wave 14 Agent 4
(`Wave14Agent4K33DynamicDescentCore.lean`, commit `dc8e21d1`):
when `G \ C_min` collapses into a **single giant high-attachment Tutte bridge `K`** on `C_min`
in a `Near2` graph `G = H - e`.

## Audited Unbounded-`n` Structural Theorems (12 Theorems, Zero `sorry`, Standard Axioms Only)
1. `isCycle_of_support_tail_nodup_of_three_le`
2. `giant_bridge_degree_sum_identity` (`3 * |K_int| = 2 * |E(G[K_int])| + e_att`)
3. `giant_bridge_tree_impossibility` (`e_att ≤ |K_int| + 1 → |K_int| ≤ |E(G[K_int])|`)
4. `single_giant_bridge_non_tree_of_n_gt_2L_sub_4` (`e_att ≤ L - 2` and `L ≤ |K_int| + 3 → |K_int| ≤ |E(G[K_int])|`)
5. `exists_cycle_of_card_edges_ge_card_verts` (`|V| ≤ |E| → ∃ simple cycle`)
6. `giant_bridge_contains_internal_cycle` (unconditional internal simple cycle `D ⊆ G[K_int]`)
7. `three_legged_prism_fourteen_cycles` (all 14 simple cycles of `C ∪ D ∪ P_1 ∪ P_2 ∪ P_3`)
8. `three_legged_prism_sum_and_box_identities` (2-slot box, opposite-corner sum invariance, 12-cycle sum)
9. `even_interval_contains_pow2` (every even interval `[a, 2a]`, `a ≥ 4`, contains `2^k`)
10. `three_legged_prism_hasPower_of_even_octave_span` (3-legged prism → `HasPower G`)
11. `control_system_even_interval_separates_pow2_from_pow3` (`{2^k}` vs `{3^k}` control-system check)
12. `three_legged_prism_no_two_separator` (Honest-Failure pigeonhole certification of the 2-cut wall)
-/

namespace E64Wave16Agent5

open SimpleGraph Finset

section BasicDefs

/-- Power of two of cycle length (`≥ 4`). -/
def IsPowerOfTwo (m : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ m = 2 ^ k

/-- Control-system target: power of three of cycle length (`≥ 3`). -/
def IsPowerOfThree (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ m = 3 ^ k

/-- Graph `G` contains a simple cycle of exact length `m`. -/
def HasCycleOfLength {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = m

/-- Erdős #64 target predicate: `G` has a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPower {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, IsPowerOfTwo m ∧ HasCycleOfLength G m

/-- `Near2 G u v`: `u ≠ v`, `deg(u) = deg(v) = 2`, and every other vertex has degree `3`. -/
def Near2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Prop :=
  u ≠ v ∧ G.degree u = 2 ∧ G.degree v = 2 ∧ ∀ w : V, w ≠ u → w ≠ v → G.degree w = 3

end BasicDefs

/-! ## Section 1: Clean Cycle Criterion (`support.tail.Nodup` + `length ≥ 3`) -/

section CycleCriterion

private lemma mem_edges_implies_not_first_last_of_nodup {V : Type*} {G : SimpleGraph V}
    {w u : V} (q : G.Walk w u) (hnodup : q.support.Nodup) (hlen : 2 ≤ q.length) :
    s(u, w) ∉ q.edges := by
  cases q with
  | nil =>
    simp at hlen
  | @cons _ b _ h1 r =>
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    constructor
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact G.ne_of_adj h1 rfl
      · have hlen_r : 1 ≤ r.length := by
          simp only [Walk.length_cons] at hlen
          omega
        cases r with
        | nil => simp at hlen_r
        | @cons _ _ _ _ r' =>
          rw [Walk.support_cons, Walk.support_cons] at hnodup
          have hu_not_in : u ∉ r'.support :=
            (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          exact hu_not_in (Walk.end_mem_support r')
    · intro hmem
      have hw_in : w ∈ r.support := by
        rw [Sym2.eq_swap] at hmem
        exact Walk.fst_mem_support_of_mem_edges r hmem
      have hnodup' : w ∉ r.support := by
        rw [Walk.support_cons] at hnodup
        exact (List.nodup_cons.mp hnodup).1
      exact hnodup' hw_in

/-- A closed walk `p : G.Walk u u` with `p.length ≥ 3` and `p.support.tail.Nodup` is a simple cycle. -/
theorem isCycle_of_support_tail_nodup_of_three_le {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hlen : 3 ≤ p.length) (hnodup : p.support.tail.Nodup) :
    p.IsCycle := by
  cases p with
  | nil =>
    simp at hlen
  | @cons _ w _ h q =>
    have hq_nodup : q.support.Nodup := by
      simpa [Walk.support_cons] using hnodup
    have hq_path : q.IsPath := Walk.IsPath.mk' hq_nodup
    have hq_trail : q.IsTrail := hq_path.isTrail
    have hq_len : 2 ≤ q.length := by
      simp only [Walk.length_cons] at hlen
      omega
    have hnotmem : s(u, w) ∉ q.edges := mem_edges_implies_not_first_last_of_nodup q hq_nodup hq_len
    have hp_trail : (Walk.cons h q).IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
      exact ⟨hnotmem, hq_trail.edges_nodup⟩
    exact Walk.IsCycle.mk ⟨hp_trail, by simp⟩ hnodup

end CycleCriterion

/-! ## Section 2: Giant Tutte Bridge Degree-Sum, Betti Number, and Tree-Bridge Impossibility -/

section GiantBridgeBetti

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of attachment edges between `K_int` and `C_verts`. -/
def attEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (K_int C_verts : Finset V) : ℕ :=
  ∑ w ∈ K_int, (G.neighborFinset w ∩ C_verts).card

/--
**Theorem 2 (`giant_bridge_degree_sum_identity`)**:
In a `Near2 G u v` graph, for any Tutte bridge interior `K_int` of a `u`-`v` cycle `C_verts`:
`3 * |K_int| = 2 * |E(G[K_int])| + attEdgeCount G K_int C_verts`.
-/
theorem giant_bridge_degree_sum_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hN2 : Near2 G u v)
    (K_int C_verts : Finset V)
    (hdisj : Disjoint K_int C_verts)
    (huC : u ∈ C_verts) (hvC : v ∈ C_verts)
    (hclosed : ∀ w ∈ K_int, ∀ z : V, G.Adj w z → z ∈ K_int ∨ z ∈ C_verts) :
    3 * K_int.card =
      2 * (G.induce (K_int : Set V)).edgeFinset.card + attEdgeCount G K_int C_verts := by
  let GK : SimpleGraph (K_int : Set V) := G.induce (K_int : Set V)
  have hdeg3 : ∀ w ∈ K_int, G.degree w = 3 := by
    intro w hw
    have hwu : w ≠ u := fun h => (Finset.disjoint_left.mp hdisj hw) (h ▸ huC)
    have hwv : w ≠ v := fun h => (Finset.disjoint_left.mp hdisj hw) (h ▸ hvC)
    exact hN2.2.2.2 w hwu hwv
  have hsplit : ∀ w ∈ K_int,
      G.degree w = (G.neighborFinset w ∩ K_int).card + (G.neighborFinset w ∩ C_verts).card := by
    intro w hw
    rw [← G.card_neighborFinset_eq_degree w]
    have hunion : G.neighborFinset w = (G.neighborFinset w ∩ K_int) ∪ (G.neighborFinset w ∩ C_verts) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro hadj
        rcases hclosed w hw z hadj with hzK | hzC
        · exact Or.inl ⟨hadj, hzK⟩
        · exact Or.inr ⟨hadj, hzC⟩
      · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
    have hd : Disjoint (G.neighborFinset w ∩ K_int) (G.neighborFinset w ∩ C_verts) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
    calc (G.neighborFinset w).card
        = ((G.neighborFinset w ∩ K_int) ∪ (G.neighborFinset w ∩ C_verts)).card :=
            congrArg Finset.card hunion
      _ = (G.neighborFinset w ∩ K_int).card + (G.neighborFinset w ∩ C_verts).card :=
            Finset.card_union_of_disjoint hd
  have hsum_deg : ∑ w ∈ K_int, G.degree w = 3 * K_int.card := by
    calc ∑ w ∈ K_int, G.degree w
        = ∑ _w ∈ K_int, (3 : ℕ) := Finset.sum_congr rfl (fun w hw => hdeg3 w hw)
      _ = K_int.card * 3 := by simp
      _ = 3 * K_int.card := by ring
  have hsum_split : ∑ w ∈ K_int, G.degree w =
      (∑ w ∈ K_int, (G.neighborFinset w ∩ K_int).card) + attEdgeCount G K_int C_verts := by
    unfold attEdgeCount
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w hw => hsplit w hw)
  have hdeg_induce : ∀ w : (K_int : Set V),
      GK.degree w = (G.neighborFinset w.1 ∩ K_int).card := by
    intro w
    rw [← GK.card_neighborFinset_eq_degree w]
    refine Finset.card_bij (fun (z : (K_int : Set V)) _ => z.1) ?_ ?_ ?_
    · intro z hz
      rw [mem_neighborFinset] at hz
      simp only [Finset.mem_inter, mem_neighborFinset]
      exact ⟨hz, z.2⟩
    · intro z1 _ z2 _ h
      exact Subtype.ext h
    · intro z hz
      simp only [Finset.mem_inter, mem_neighborFinset] at hz
      refine ⟨⟨z, hz.2⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hz.1
  have hsum_GK : ∑ w ∈ K_int, (G.neighborFinset w ∩ K_int).card = ∑ w : (K_int : Set V), GK.degree w := by
    rw [← Finset.sum_coe_sort K_int (fun w => (G.neighborFinset w ∩ K_int).card)]
    exact Finset.sum_congr rfl (fun w _ => (hdeg_induce w).symm)
  have hhandshake : ∑ w : (K_int : Set V), GK.degree w = 2 * GK.edgeFinset.card :=
    GK.sum_degrees_eq_twice_card_edges
  linarith

/--
**Theorem 3 (`giant_bridge_tree_impossibility`)**:
If `attEdgeCount G K_int C_verts ≤ K_int.card + 1`, then
`K_int.card ≤ (G.induce (K_int : Set V)).edgeFinset.card`, so `K_int` cannot be a tree.
-/
theorem giant_bridge_tree_impossibility (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hN2 : Near2 G u v)
    (K_int C_verts : Finset V)
    (hdisj : Disjoint K_int C_verts)
    (huC : u ∈ C_verts) (hvC : v ∈ C_verts)
    (hclosed : ∀ w ∈ K_int, ∀ z : V, G.Adj w z → z ∈ K_int ∨ z ∈ C_verts)
    (hatt : attEdgeCount G K_int C_verts ≤ K_int.card + 1) :
    K_int.card ≤ (G.induce (K_int : Set V)).edgeFinset.card := by
  have hid := giant_bridge_degree_sum_identity G hN2 K_int C_verts hdisj huC hvC hclosed
  omega

/--
**Theorem 4 (`single_giant_bridge_non_tree_of_n_gt_2L_sub_4`)**:
In a `Near2 G u v` graph with cycle vertex set `C_verts` (`u, v ∈ C_verts`, every `x ∈ C_verts`
having `≥ 2` neighbors in `C_verts`):
1. `attEdgeCount G K_int C_verts ≤ C_verts.card - 2`,
2. Whenever `C_verts.card ≤ K_int.card + 3` (i.e., `n > 2L - 4` for a single bridge),
   `K_int.card ≤ (G.induce (K_int : Set V)).edgeFinset.card`.
-/
theorem single_giant_bridge_non_tree_of_n_gt_2L_sub_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hN2 : Near2 G u v)
    (K_int C_verts : Finset V)
    (hdisj : Disjoint K_int C_verts)
    (huC : u ∈ C_verts) (hvC : v ∈ C_verts)
    (hclosed : ∀ w ∈ K_int, ∀ z : V, G.Adj w z → z ∈ K_int ∨ z ∈ C_verts)
    (hC_deg2 : ∀ x ∈ C_verts, 2 ≤ (G.neighborFinset x ∩ C_verts).card)
    (hsize : C_verts.card ≤ K_int.card + 3) :
    attEdgeCount G K_int C_verts ≤ C_verts.card - 2 ∧
      K_int.card ≤ (G.induce (K_int : Set V)).edgeFinset.card := by
  have hdouble : attEdgeCount G K_int C_verts =
      ∑ x ∈ C_verts, (G.neighborFinset x ∩ K_int).card := by
    unfold attEdgeCount
    calc ∑ w ∈ K_int, (G.neighborFinset w ∩ C_verts).card
        = ∑ w ∈ K_int, ∑ x ∈ C_verts, if G.Adj w x then 1 else 0 := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x
            simp [mem_neighborFinset, and_comm]
      _ = ∑ x ∈ C_verts, ∑ w ∈ K_int, if G.Adj w x then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ C_verts, (G.neighborFinset x ∩ K_int).card := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext w
            simp [mem_neighborFinset, adj_comm, and_comm]
  have hbound_x : ∀ x ∈ C_verts,
      (G.neighborFinset x ∩ K_int).card ≤ if (x = u ∨ x = v) then 0 else 1 := by
    intro x hx
    have hdisj_nx : Disjoint (G.neighborFinset x ∩ C_verts) (G.neighborFinset x ∩ K_int) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj.symm)
    have hsub : (G.neighborFinset x ∩ C_verts) ∪ (G.neighborFinset x ∩ K_int) ⊆ G.neighborFinset x :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hcard_le : (G.neighborFinset x ∩ C_verts).card + (G.neighborFinset x ∩ K_int).card ≤ G.degree x := by
      rw [← Finset.card_union_of_disjoint hdisj_nx, ← G.card_neighborFinset_eq_degree x]
      exact Finset.card_le_card hsub
    have h2 := hC_deg2 x hx
    by_cases hxu : x = u
    · subst hxu
      simp only [true_or, ↓reduceIte]
      have hd := hN2.2.1
      omega
    · by_cases hxv : x = v
      · subst hxv
        simp only [or_true, ↓reduceIte]
        have hd := hN2.2.2.1
        omega
      · simp only [hxu, hxv, or_self, ↓reduceIte]
        have hd := hN2.2.2.2 x hxu hxv
        omega
  have hatt_le : attEdgeCount G K_int C_verts ≤ C_verts.card - 2 := by
    rw [hdouble]
    have hsum_le : ∑ x ∈ C_verts, (G.neighborFinset x ∩ K_int).card ≤
        ∑ x ∈ C_verts, if (x = u ∨ x = v) then 0 else 1 :=
      Finset.sum_le_sum hbound_x
    have hsub_uv : ({u, v} : Finset V) ⊆ C_verts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_uv : ({u, v} : Finset V).card = 2 := Finset.card_pair hN2.1
    have hfilt : C_verts.filter (fun x => ¬(x = u ∨ x = v)) = C_verts \ {u, v} := by
      ext x
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    have hsum_eq : (∑ x ∈ C_verts, if (x = u ∨ x = v) then 0 else 1) =
        (C_verts.filter (fun x => ¬(x = u ∨ x = v))).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : x = u ∨ x = v <;> simp [h]
    rw [hsum_eq, hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_uv, hcard_uv] at hsum_le
    exact hsum_le
  refine ⟨hatt_le, ?_⟩
  exact giant_bridge_tree_impossibility G hN2 K_int C_verts hdisj huC hvC hclosed (by omega)

end GiantBridgeBetti

/-! ## Section 3: Unconditional Cycle Extraction (`|V| ≤ |E|` ⇒ Simple Cycle `D`) -/

section CycleExtraction

private lemma exists_cycle_of_min_degree_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hdeg : ∀ x : W, 2 ≤ H.degree x) :
    ∃ (v : W) (p : H.Walk v v), p.IsCycle := by
  let P : Set ℕ := {k | ∃ (a b : W) (p : H.Walk a b), p.IsPath ∧ p.length = k}
  have hP_ne : P.Nonempty := by
    obtain ⟨x⟩ := hne
    exact ⟨0, x, x, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hP_bdd : BddAbove P := by
    refine ⟨Fintype.card W, ?_⟩
    rintro k ⟨a, b, p, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card W := hp.support_nodup.length_le_card
    have hsup : p.support.length = p.length + 1 := Walk.length_support p
    omega
  let kmax := sSup P
  have hkmax_mem : kmax ∈ P := Nat.sSup_mem hP_ne hP_bdd
  rcases hkmax_mem with ⟨a, b, p, hp, hplen⟩
  cases p with
  | nil =>
    have hda : 1 ≤ (H.neighborFinset a).card := by
      rw [H.card_neighborFinset_eq_degree]; have := hdeg a; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset a).card)
    rw [mem_neighborFinset] at hz
    have h1_mem : 1 ∈ P := by
      refine ⟨z, a, Walk.cons hz.symm Walk.nil, ?_, rfl⟩
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_nil]
      simp [H.ne_of_adj hz.symm]
    have hle : 1 ≤ kmax := le_csSup hP_bdd h1_mem
    simp at hplen
    omega
  | @cons _ w _ h1 q =>
    have hda : 2 ≤ (H.neighborFinset a).card := by
      rw [H.card_neighborFinset_eq_degree]; exact hdeg a
    have hsub : 1 ≤ ((H.neighborFinset a).erase w).card := by
      have hw_mem : w ∈ H.neighborFinset a := (mem_neighborFinset H a w).mpr h1
      rw [Finset.card_erase_of_mem hw_mem]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset a).erase w).card)
    rw [Finset.mem_erase, mem_neighborFinset] at hz
    rcases hz with ⟨hzw, haz⟩
    have hz_in : z ∈ (Walk.cons h1 q).support := by
      by_contra hnot
      have hp' : (Walk.cons haz.symm (Walk.cons h1 q)).IsPath :=
        Walk.IsPath.cons hp hnot
      have hmem : (Walk.cons h1 q).length + 1 ∈ P :=
        ⟨z, b, Walk.cons haz.symm (Walk.cons h1 q), hp', rfl⟩
      have hle : (Walk.cons h1 q).length + 1 ≤ kmax := le_csSup hP_bdd hmem
      omega
    let r : H.Walk a z := (Walk.cons h1 q).takeUntil z hz_in
    have hr_path : r.IsPath := hp.takeUntil hz_in
    have hza : z ≠ a := H.ne_of_adj haz.symm
    have hr_len : 2 ≤ r.length := by
      have hq_mem : z ∈ q.support := by
        rw [Walk.support_cons] at hz_in
        exact (List.mem_cons.mp hz_in).resolve_left hza
      have htake : r = Walk.cons h1 (q.takeUntil z hq_mem) := by
        dsimp [r]
        rw [Walk.takeUntil_cons (h := hza.symm)]
      rw [htake, Walk.length_cons]
      have hpos : 1 ≤ (q.takeUntil z hq_mem).length := by
        cases q.takeUntil z hq_mem with
        | nil => exact absurd rfl hzw.symm
        | cons _ _ => simp
      omega
    let cyc : H.Walk z z := Walk.cons haz.symm r
    have hcyc_len : 3 ≤ cyc.length := by
      simp only [cyc, Walk.length_cons]
      omega
    have hcyc_nodup : cyc.support.tail.Nodup := by
      simp only [cyc, Walk.support_cons, List.tail_cons]
      exact hr_path.support_nodup
    exact ⟨z, cyc, isCycle_of_support_tail_nodup_of_three_le cyc hcyc_len hcyc_nodup⟩

/--
**Theorem 5 (`exists_cycle_of_card_edges_ge_card_verts`)**:
Every nonempty finite simple graph `H` with `|V(H)| ≤ |E(H)|` contains a simple cycle.
-/
theorem exists_cycle_of_card_edges_ge_card_verts.{u} {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hne : Nonempty W) (hedge : Fintype.card W ≤ H.edgeFinset.card) :
    ∃ (v : W) (p : H.Walk v v), p.IsCycle := by
  suffices ∀ (n : ℕ) (U : Type u) [Fintype U] [DecidableEq U]
      (G : SimpleGraph U) [DecidableRel G.Adj],
      Fintype.card U = n → 1 ≤ n → n ≤ G.edgeFinset.card →
      ∃ (v : U) (p : G.Walk v v), p.IsCycle by
    exact this (Fintype.card W) W H rfl Fintype.card_pos hedge
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ G _ hcard h1 hedge'
    by_cases hdeg : ∀ x : U, 2 ≤ G.degree x
    · exact exists_cycle_of_min_degree_two G (Fintype.card_pos_iff.mp (by omega)) hdeg
    · push Not at hdeg
      obtain ⟨x, hx⟩ := hdeg
      let S : Finset U := Finset.univ.erase x
      let G' : SimpleGraph (S : Set U) := G.induce (S : Set U)
      have hcard_S : Fintype.card (S : Set U) = n - 1 := by
        have h1_coe : Fintype.card (S : Set U) = S.card := Fintype.card_coe S
        rw [h1_coe, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have h1_S : 1 ≤ n - 1 := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        have hzero : G.edgeFinset.card = 0 := by
          have hsum := G.sum_degrees_eq_twice_card_edges
          have hdeg0 : ∀ y : U, G.degree y = 0 := by
            intro y
            rw [← G.card_neighborFinset_eq_degree]
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
            intro z hz
            rw [mem_neighborFinset] at hz
            have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
            exact G.ne_of_adj hz (Subsingleton.elim z y).symm
          have h0 : ∑ y : U, G.degree y = 0 := Finset.sum_eq_zero (fun y _ => hdeg0 y)
          omega
        omega
      -- Handshaking relation: `2 * |E(G)| = 2 * |E(G')| + 2 * deg_G(x)`
      have hdeg_rel : ∀ y : (S : Set U),
          G.degree y.1 = G'.degree y + if G.Adj y.1 x then 1 else 0 := by
        intro y
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        have hbij : (G'.neighborFinset y).card = (G.neighborFinset y.1 ∩ S).card := by
          refine Finset.card_bij (fun (z : (S : Set U)) _ => z.1) ?_ ?_ ?_
          · intro z hz
            rw [mem_neighborFinset] at hz
            simp only [Finset.mem_inter, mem_neighborFinset]
            exact ⟨hz, z.2⟩
          · intro z1 _ z2 _ h; exact Subtype.ext h
          · intro z hz
            simp only [Finset.mem_inter, mem_neighborFinset] at hz
            refine ⟨⟨z, hz.2⟩, ?_, rfl⟩
            rw [mem_neighborFinset]; exact hz.1
        rw [hbij]
        by_cases hadj : G.Adj y.1 x
        · simp only [hadj, ↓reduceIte]
          have hx_mem : x ∈ G.neighborFinset y.1 := (mem_neighborFinset G y.1 x).mpr hadj
          have heq : G.neighborFinset y.1 ∩ S = (G.neighborFinset y.1).erase x := by
            ext z; simp [S, Finset.mem_erase, and_comm]
          rw [heq, Finset.card_erase_of_mem hx_mem]
          have hpos : 1 ≤ (G.neighborFinset y.1).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
          omega
        · simp only [hadj, ↓reduceIte, add_zero]
          have heq : G.neighborFinset y.1 ∩ S = G.neighborFinset y.1 := by
            ext z
            simp only [S, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
              mem_neighborFinset, and_iff_left_iff_imp]
            intro hzy hzx
            exact hadj (hzx ▸ hzy)
          rw [heq]
      have hsum_S : ∑ y ∈ S, G.degree y =
          (∑ y : (S : Set U), G'.degree y) + G.degree x := by
        have hcoe1 : ∑ y ∈ S, G.degree y = ∑ y : (S : Set U), G.degree y.1 :=
          (Finset.sum_coe_sort S (fun y => G.degree y)).symm
        have hcoe2 : ∑ y : (S : Set U), (if G.Adj y.1 x then 1 else 0) =
            ∑ y ∈ S, (if G.Adj y x then 1 else 0) :=
          Finset.sum_coe_sort S (fun y => if G.Adj y x then 1 else 0)
        rw [hcoe1]
        have h1' : ∑ y : (S : Set U), G.degree y.1 =
            (∑ y : (S : Set U), G'.degree y) +
            ∑ y : (S : Set U), (if G.Adj y.1 x then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun y _ => hdeg_rel y)
        rw [h1', hcoe2]
        congr 1
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
        have hfilt : S.filter (fun y => G.Adj y x) = G.neighborFinset x := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            mem_neighborFinset]
          constructor
          · rintro ⟨_, h⟩; exact h.symm
          · intro h; exact ⟨G.ne_of_adj h.symm, h.symm⟩
        rw [← hfilt, Finset.sum_filter]
      have hsum_all : ∑ y : U, G.degree y = G.degree x + ∑ y ∈ S, G.degree y := by
        rw [← Finset.add_sum_erase Finset.univ (fun y => G.degree y) (Finset.mem_univ x)]
      have hhand_G := G.sum_degrees_eq_twice_card_edges
      have hhand_G' := G'.sum_degrees_eq_twice_card_edges
      have hedge_S : n - 1 ≤ G'.edgeFinset.card := by omega
      obtain ⟨v', p', hp'⟩ := ih (n - 1) (by omega) (S : Set U) G' hcard_S h1_S hedge_S
      let f : G' →g G := (Embedding.induce (S : Set U)).toHom
      let p : G.Walk (f v') (f v') := p'.map f
      have hp_len : 3 ≤ p.length := by
        dsimp [p]
        rw [Walk.length_map]
        exact hp'.three_le_length
      have hp_nodup : p.support.tail.Nodup := by
        have hsup : p.support.tail = p'.support.tail.map f := by
          dsimp [p]
          rw [Walk.support_map]
          cases p'.support with
          | nil => rfl
          | cons _ _ => rfl
        rw [hsup]
        exact hp'.support_nodup.map Subtype.val_injective
      exact ⟨f v', p, isCycle_of_support_tail_nodup_of_three_le p hp_len hp_nodup⟩

/--
**Theorem 6 (`giant_bridge_contains_internal_cycle`)**:
In a `Near2 G u v` graph, whenever a nonempty Tutte bridge interior `K_int` of `C_verts`
satisfies `attEdgeCount G K_int C_verts ≤ K_int.card + 1` (in particular whenever `n > 2L - 4`
for a single bridge), the induced subgraph `G[K_int]` unconditionally contains an internal
simple cycle `D`.
-/
theorem giant_bridge_contains_internal_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hN2 : Near2 G u v)
    (K_int C_verts : Finset V)
    (hK_ne : K_int.Nonempty)
    (hdisj : Disjoint K_int C_verts)
    (huC : u ∈ C_verts) (hvC : v ∈ C_verts)
    (hclosed : ∀ w ∈ K_int, ∀ z : V, G.Adj w z → z ∈ K_int ∨ z ∈ C_verts)
    (hatt : attEdgeCount G K_int C_verts ≤ K_int.card + 1) :
    ∃ (w : (K_int : Set V)) (D : (G.induce (K_int : Set V)).Walk w w), D.IsCycle := by
  have hedge := giant_bridge_tree_impossibility G hN2 K_int C_verts hdisj huC hvC hclosed hatt
  have hne : Nonempty (K_int : Set V) := by
    obtain ⟨x, hx⟩ := hK_ne
    exact ⟨⟨x, hx⟩⟩
  have hcard : Fintype.card (K_int : Set V) = K_int.card := Fintype.card_coe K_int
  exact exists_cycle_of_card_edges_ge_card_verts (G.induce (K_int : Set V)) hne (hcard.symm ▸ hedge)

end CycleExtraction

/-! ## Section 4: Menger-3 Tripod / 3-Legged Prism (`C ∪ D ∪ P_1 ∪ P_2 ∪ P_3`) — 14 Simple Cycles -/

section ThreeLeggedPrismSection

/-- Two paths are internally disjoint if any shared vertex is an endpoint of both. -/
def DisjInt {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) : Prop :=
  ∀ z : V, z ∈ p.support → z ∈ q.support → (z = u ∨ z = v) ∧ (z = x ∨ z = y)

private lemma disjInt_symm {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (h : DisjInt p q) : DisjInt q p := by
  intro z hq hp
  exact (h z hp hq).symm

private lemma disjInt_reverse_left {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (h : DisjInt p q) : DisjInt p.reverse q := by
  intro z hp hq
  rw [Walk.support_reverse, List.mem_reverse] at hp
  rcases h z hp hq with ⟨h1 | h2, hxy⟩
  · exact ⟨Or.inr h1, hxy⟩
  · exact ⟨Or.inl h2, hxy⟩

private lemma disjInt_reverse_right {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} {q : G.Walk x y} (h : DisjInt p q) : DisjInt p q.reverse :=
  disjInt_symm (disjInt_reverse_left (disjInt_symm h))

private lemma mem_support_tail_iff_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {z : V} :
    z ∈ p.support.tail ↔ z ∈ p.support ∧ z ≠ u := by
  cases p with
  | nil =>
    simp
  | @cons _ w _ h q =>
    have hnodup : (u :: q.support).Nodup := by
      simpa [Walk.support_cons] using hp.support_nodup
    have hu_not : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    constructor
    · intro hz
      exact ⟨Or.inr hz, fun heq => hu_not (heq ▸ hz)⟩
    · rintro ⟨rfl | hz, hne⟩
      · exact absurd rfl hne
      · exact hz

private lemma disjoint_support_tail_of_disjInt {V : Type*} {G : SimpleGraph V}
    {u v x y : V} {p : G.Walk u v} {q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hdisj : DisjInt p q) (hvy : v ≠ y) :
    ∀ a ∈ p.support.tail, ∀ b ∈ q.support.tail, a ≠ b := by
  intro a hap b hbq heq
  subst heq
  rw [mem_support_tail_iff_of_isPath hp] at hap
  rw [mem_support_tail_iff_of_isPath hq] at hbq
  rcases hdisj a hap.1 hbq.1 with ⟨h1 | h2, h3 | h4⟩
  · exact hap.2 h1
  · exact hap.2 h1
  · exact hbq.2 h3
  · exact hvy (h2.symm.trans h4)

private lemma support_tail_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil p)]

private lemma isCycle_of_three_paths {V : Type*} {G : SimpleGraph V}
    {w0 w1 w2 : V}
    {p0 : G.Walk w0 w1} {p1 : G.Walk w1 w2} {p2 : G.Walk w2 w0}
    (hp0 : p0.IsPath) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hl0 : 1 ≤ p0.length) (hl1 : 1 ≤ p1.length) (hl2 : 1 ≤ p2.length)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (d01 : DisjInt p0 p1) (d02 : DisjInt p0 p2) (d12 : DisjInt p1 p2) :
    HasCycleOfLength G (p0.length + p1.length + p2.length) := by
  let c : G.Walk w0 w0 := p0.append (p1.append p2)
  have hlen : c.length = p0.length + p1.length + p2.length := by
    simp [c, Walk.length_append, Nat.add_assoc]
  have h3 : 3 ≤ c.length := by omega
  have hnodup : c.support.tail.Nodup := by
    simp only [c, support_tail_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨hp0.support_nodup.tail, ⟨hp1.support_nodup.tail, hp2.support_nodup.tail,
      disjoint_support_tail_of_disjInt hp1 hp2 d12 h02.symm⟩, ?_⟩
    intro z hz0 y hy12
    rcases List.mem_append.mp hy12 with hy1 | hy2
    · exact disjoint_support_tail_of_disjInt hp0 hp1 d01 h12 z hz0 y hy1
    · exact disjoint_support_tail_of_disjInt hp0 hp2 d02 h01.symm z hz0 y hy2
  exact ⟨w0, c, isCycle_of_support_tail_nodup_of_three_le c h3 hnodup, hlen⟩

private lemma isCycle_of_four_paths {V : Type*} {G : SimpleGraph V}
    {w0 w1 w2 w3 : V}
    {p0 : G.Walk w0 w1} {p1 : G.Walk w1 w2} {p2 : G.Walk w2 w3} {p3 : G.Walk w3 w0}
    (hp0 : p0.IsPath) (hp1 : p1.IsPath) (hp2 : p2.IsPath) (hp3 : p3.IsPath)
    (hl0 : 1 ≤ p0.length) (hl1 : 1 ≤ p1.length) (hl2 : 1 ≤ p2.length) (hl3 : 1 ≤ p3.length)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (d01 : DisjInt p0 p1) (d02 : DisjInt p0 p2) (d03 : DisjInt p0 p3)
    (d12 : DisjInt p1 p2) (d13 : DisjInt p1 p3) (d23 : DisjInt p2 p3) :
    HasCycleOfLength G (p0.length + p1.length + p2.length + p3.length) := by
  let c : G.Walk w0 w0 := p0.append (p1.append (p2.append p3))
  have hlen : c.length = p0.length + p1.length + p2.length + p3.length := by
    simp [c, Walk.length_append, Nat.add_assoc]
  have h3 : 3 ≤ c.length := by omega
  have hnodup : c.support.tail.Nodup := by
    simp only [c, support_tail_append]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨hp0.support_nodup.tail, ⟨hp1.support_nodup.tail, ⟨hp2.support_nodup.tail,
      hp3.support_nodup.tail,
      disjoint_support_tail_of_disjInt hp2 hp3 d23 h03.symm⟩, ?_⟩, ?_⟩
    · intro z hz1 y hy23
      rcases List.mem_append.mp hy23 with hy2 | hy3
      · exact disjoint_support_tail_of_disjInt hp1 hp2 d12 h23 z hz1 y hy2
      · exact disjoint_support_tail_of_disjInt hp1 hp3 d13 h02.symm z hz1 y hy3
    · intro z hz0 y hy123
      rcases List.mem_append.mp hy123 with hy1 | hy23
      · exact disjoint_support_tail_of_disjInt hp0 hp1 d01 h12 z hz0 y hy1
      · rcases List.mem_append.mp hy23 with hy2 | hy3
        · exact disjoint_support_tail_of_disjInt hp0 hp2 d02 h13 z hz0 y hy2
        · exact disjoint_support_tail_of_disjInt hp0 hp3 d03 h01.symm z hz0 y hy3
  exact ⟨w0, c, isCycle_of_support_tail_nodup_of_three_le c h3 hnodup, hlen⟩

private lemma isCycle_of_five_paths {V : Type*} {G : SimpleGraph V}
    {w0 w1 w2 w3 w4 : V}
    {p0 : G.Walk w0 w1} {p1 : G.Walk w1 w2} {p2 : G.Walk w2 w3}
    {p3 : G.Walk w3 w4} {p4 : G.Walk w4 w0}
    (hp0 : p0.IsPath) (hp1 : p1.IsPath) (hp2 : p2.IsPath) (hp3 : p3.IsPath) (hp4 : p4.IsPath)
    (hl0 : 1 ≤ p0.length) (hl1 : 1 ≤ p1.length) (hl2 : 1 ≤ p2.length)
    (hl3 : 1 ≤ p3.length) (hl4 : 1 ≤ p4.length)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h04 : w0 ≠ w4)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4)
    (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (d01 : DisjInt p0 p1) (d02 : DisjInt p0 p2) (d03 : DisjInt p0 p3) (d04 : DisjInt p0 p4)
    (d12 : DisjInt p1 p2) (d13 : DisjInt p1 p3) (d14 : DisjInt p1 p4)
    (d23 : DisjInt p2 p3) (d24 : DisjInt p2 p4) (d34 : DisjInt p3 p4) :
    HasCycleOfLength G (p0.length + p1.length + p2.length + p3.length + p4.length) := by
  let c : G.Walk w0 w0 := p0.append (p1.append (p2.append (p3.append p4)))
  have hlen : c.length = p0.length + p1.length + p2.length + p3.length + p4.length := by
    simp [c, Walk.length_append, Nat.add_assoc]
  have h3 : 3 ≤ c.length := by omega
  have hnodup : c.support.tail.Nodup := by
    simp only [c, support_tail_append]
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨hp0.support_nodup.tail, ⟨hp1.support_nodup.tail, ⟨hp2.support_nodup.tail,
      ⟨hp3.support_nodup.tail, hp4.support_nodup.tail,
       disjoint_support_tail_of_disjInt hp3 hp4 d34 h04.symm⟩, ?_⟩, ?_⟩, ?_⟩
    · intro z hz2 y hy34
      rcases List.mem_append.mp hy34 with hy3 | hy4
      · exact disjoint_support_tail_of_disjInt hp2 hp3 d23 h34 z hz2 y hy3
      · exact disjoint_support_tail_of_disjInt hp2 hp4 d24 h03.symm z hz2 y hy4
    · intro z hz1 y hy234
      rcases List.mem_append.mp hy234 with hy2 | hy34
      · exact disjoint_support_tail_of_disjInt hp1 hp2 d12 h23 z hz1 y hy2
      · rcases List.mem_append.mp hy34 with hy3 | hy4
        · exact disjoint_support_tail_of_disjInt hp1 hp3 d13 h24 z hz1 y hy3
        · exact disjoint_support_tail_of_disjInt hp1 hp4 d14 h02.symm z hz1 y hy4
    · intro z hz0 y hy1234
      rcases List.mem_append.mp hy1234 with hy1 | hy234
      · exact disjoint_support_tail_of_disjInt hp0 hp1 d01 h12 z hz0 y hy1
      · rcases List.mem_append.mp hy234 with hy2 | hy34
        · exact disjoint_support_tail_of_disjInt hp0 hp2 d02 h13 z hz0 y hy2
        · rcases List.mem_append.mp hy34 with hy3 | hy4
          · exact disjoint_support_tail_of_disjInt hp0 hp3 d03 h14 z hz0 y hy3
          · exact disjoint_support_tail_of_disjInt hp0 hp4 d04 h01.symm z hz0 y hy4
  exact ⟨w0, c, isCycle_of_support_tail_nodup_of_three_le c h3 hnodup, hlen⟩

private lemma isCycle_of_six_paths {V : Type*} {G : SimpleGraph V}
    {w0 w1 w2 w3 w4 w5 : V}
    {p0 : G.Walk w0 w1} {p1 : G.Walk w1 w2} {p2 : G.Walk w2 w3}
    {p3 : G.Walk w3 w4} {p4 : G.Walk w4 w5} {p5 : G.Walk w5 w0}
    (hp0 : p0.IsPath) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hp3 : p3.IsPath) (hp4 : p4.IsPath) (hp5 : p5.IsPath)
    (hl0 : 1 ≤ p0.length) (hl1 : 1 ≤ p1.length) (hl2 : 1 ≤ p2.length)
    (hl3 : 1 ≤ p3.length) (hl4 : 1 ≤ p4.length) (hl5 : 1 ≤ p5.length)
    (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h04 : w0 ≠ w4) (h05 : w0 ≠ w5)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h15 : w1 ≠ w5)
    (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h25 : w2 ≠ w5)
    (h34 : w3 ≠ w4) (h35 : w3 ≠ w5) (h45 : w4 ≠ w5)
    (d01 : DisjInt p0 p1) (d02 : DisjInt p0 p2) (d03 : DisjInt p0 p3)
    (d04 : DisjInt p0 p4) (d05 : DisjInt p0 p5)
    (d12 : DisjInt p1 p2) (d13 : DisjInt p1 p3) (d14 : DisjInt p1 p4) (d15 : DisjInt p1 p5)
    (d23 : DisjInt p2 p3) (d24 : DisjInt p2 p4) (d25 : DisjInt p2 p5)
    (d34 : DisjInt p3 p4) (d35 : DisjInt p3 p5) (d45 : DisjInt p4 p5) :
    HasCycleOfLength G (p0.length + p1.length + p2.length + p3.length + p4.length + p5.length) := by
  let c : G.Walk w0 w0 := p0.append (p1.append (p2.append (p3.append (p4.append p5))))
  have hlen : c.length = p0.length + p1.length + p2.length + p3.length + p4.length + p5.length := by
    simp [c, Walk.length_append, Nat.add_assoc]
  have h3 : 3 ≤ c.length := by omega
  have hnodup : c.support.tail.Nodup := by
    simp only [c, support_tail_append]
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨hp0.support_nodup.tail, ⟨hp1.support_nodup.tail, ⟨hp2.support_nodup.tail,
      ⟨hp3.support_nodup.tail, ⟨hp4.support_nodup.tail, hp5.support_nodup.tail,
       disjoint_support_tail_of_disjInt hp4 hp5 d45 h05.symm⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro z hz3 y hy45
      rcases List.mem_append.mp hy45 with hy4 | hy5
      · exact disjoint_support_tail_of_disjInt hp3 hp4 d34 h45 z hz3 y hy4
      · exact disjoint_support_tail_of_disjInt hp3 hp5 d35 h04.symm z hz3 y hy5
    · intro z hz2 y hy345
      rcases List.mem_append.mp hy345 with hy3 | hy45
      · exact disjoint_support_tail_of_disjInt hp2 hp3 d23 h34 z hz2 y hy3
      · rcases List.mem_append.mp hy45 with hy4 | hy5
        · exact disjoint_support_tail_of_disjInt hp2 hp4 d24 h35 z hz2 y hy4
        · exact disjoint_support_tail_of_disjInt hp2 hp5 d25 h03.symm z hz2 y hy5
    · intro z hz1 y hy2345
      rcases List.mem_append.mp hy2345 with hy2 | hy345
      · exact disjoint_support_tail_of_disjInt hp1 hp2 d12 h23 z hz1 y hy2
      · rcases List.mem_append.mp hy345 with hy3 | hy45
        · exact disjoint_support_tail_of_disjInt hp1 hp3 d13 h24 z hz1 y hy3
        · rcases List.mem_append.mp hy45 with hy4 | hy5
          · exact disjoint_support_tail_of_disjInt hp1 hp4 d14 h25 z hz1 y hy4
          · exact disjoint_support_tail_of_disjInt hp1 hp5 d15 h02.symm z hz1 y hy5
    · intro z hz0 y hy12345
      rcases List.mem_append.mp hy12345 with hy1 | hy2345
      · exact disjoint_support_tail_of_disjInt hp0 hp1 d01 h12 z hz0 y hy1
      · rcases List.mem_append.mp hy2345 with hy2 | hy345
        · exact disjoint_support_tail_of_disjInt hp0 hp2 d02 h13 z hz0 y hy2
        · rcases List.mem_append.mp hy345 with hy3 | hy45
          · exact disjoint_support_tail_of_disjInt hp0 hp3 d03 h14 z hz0 y hy3
          · rcases List.mem_append.mp hy45 with hy4 | hy5
            · exact disjoint_support_tail_of_disjInt hp0 hp4 d04 h15 z hz0 y hy4
            · exact disjoint_support_tail_of_disjInt hp0 hp5 d05 h01.symm z hz0 y hy5
  exact ⟨w0, c, isCycle_of_support_tail_nodup_of_three_le c h3 hnodup, hlen⟩

/--
A **3-legged prism** (`C ∪ D ∪ P_1 ∪ P_2 ∪ P_3`) in `G`:
- Cycle `C` partitioned by `a1, a2, a3` into internally disjoint paths `A12, A23, A31`
  of lengths `x3, x1, x2 ≥ 1` (`L = x1 + x2 + x3`);
- Cycle `D` partitioned by `b1, b2, b3` into internally disjoint paths `B12, B23, B31`
  of lengths `y3, y1, y2 ≥ 1` (`M = y1 + y2 + y3`);
- 3 mutually vertex-disjoint tripod legs `P1 : a1 ~> b1`, `P2 : a2 ~> b2`, `P3 : a3 ~> b3`
  of lengths `p1, p2, p3 ≥ 1`, internally disjoint from `C` and `D`.
-/
structure ThreeLeggedPrism {V : Type*} (G : SimpleGraph V) where
  a1 : V
  a2 : V
  a3 : V
  b1 : V
  b2 : V
  b3 : V
  A12 : G.Walk a1 a2
  A23 : G.Walk a2 a3
  A31 : G.Walk a3 a1
  B12 : G.Walk b1 b2
  B23 : G.Walk b2 b3
  B31 : G.Walk b3 b1
  P1 : G.Walk a1 b1
  P2 : G.Walk a2 b2
  P3 : G.Walk a3 b3
  -- 6 pairwise distinct junctions
  ha12 : a1 ≠ a2
  ha13 : a1 ≠ a3
  ha23 : a2 ≠ a3
  hb12 : b1 ≠ b2
  hb13 : b1 ≠ b3
  hb23 : b2 ≠ b3
  hab11 : a1 ≠ b1
  hab12 : a1 ≠ b2
  hab13 : a1 ≠ b3
  hab21 : a2 ≠ b1
  hab22 : a2 ≠ b2
  hab23 : a2 ≠ b3
  hab31 : a3 ≠ b1
  hab32 : a3 ≠ b2
  hab33 : a3 ≠ b3
  -- All 9 segments are paths of length ≥ 1
  hA12 : A12.IsPath
  hA23 : A23.IsPath
  hA31 : A31.IsPath
  hB12 : B12.IsPath
  hB23 : B23.IsPath
  hB31 : B31.IsPath
  hP1 : P1.IsPath
  hP2 : P2.IsPath
  hP3 : P3.IsPath
  hlA12 : 1 ≤ A12.length
  hlA23 : 1 ≤ A23.length
  hlA31 : 1 ≤ A31.length
  hlB12 : 1 ≤ B12.length
  hlB23 : 1 ≤ B23.length
  hlB31 : 1 ≤ B31.length
  hlP1 : 1 ≤ P1.length
  hlP2 : 1 ≤ P2.length
  hlP3 : 1 ≤ P3.length
  -- Pairwise internal disjointness across all 36 pairs of the 9 segments
  d_A12_A23 : DisjInt A12 A23
  d_A12_A31 : DisjInt A12 A31
  d_A23_A31 : DisjInt A23 A31
  d_B12_B23 : DisjInt B12 B23
  d_B12_B31 : DisjInt B12 B31
  d_B23_B31 : DisjInt B23 B31
  d_P1_P2 : DisjInt P1 P2
  d_P1_P3 : DisjInt P1 P3
  d_P2_P3 : DisjInt P2 P3
  d_A12_B12 : DisjInt A12 B12
  d_A12_B23 : DisjInt A12 B23
  d_A12_B31 : DisjInt A12 B31
  d_A23_B12 : DisjInt A23 B12
  d_A23_B23 : DisjInt A23 B23
  d_A23_B31 : DisjInt A23 B31
  d_A31_B12 : DisjInt A31 B12
  d_A31_B23 : DisjInt A31 B23
  d_A31_B31 : DisjInt A31 B31
  d_A12_P1 : DisjInt A12 P1
  d_A12_P2 : DisjInt A12 P2
  d_A12_P3 : DisjInt A12 P3
  d_A23_P1 : DisjInt A23 P1
  d_A23_P2 : DisjInt A23 P2
  d_A23_P3 : DisjInt A23 P3
  d_A31_P1 : DisjInt A31 P1
  d_A31_P2 : DisjInt A31 P2
  d_A31_P3 : DisjInt A31 P3
  d_B12_P1 : DisjInt B12 P1
  d_B12_P2 : DisjInt B12 P2
  d_B12_P3 : DisjInt B12 P3
  d_B23_P1 : DisjInt B23 P1
  d_B23_P2 : DisjInt B23 P2
  d_B23_P3 : DisjInt B23 P3
  d_B31_P1 : DisjInt B31 P1
  d_B31_P2 : DisjInt B31 P2
  d_B31_P3 : DisjInt B31 P3

namespace ThreeLeggedPrism

variable {V : Type*} {G : SimpleGraph V} (T : ThreeLeggedPrism G)

def x3 : ℕ := T.A12.length
def x1 : ℕ := T.A23.length
def x2 : ℕ := T.A31.length
def y3 : ℕ := T.B12.length
def y1 : ℕ := T.B23.length
def y2 : ℕ := T.B31.length
def p1 : ℕ := T.P1.length
def p2 : ℕ := T.P2.length
def p3 : ℕ := T.P3.length
def L : ℕ := T.x1 + T.x2 + T.x3
def M : ℕ := T.y1 + T.y2 + T.y3

end ThreeLeggedPrism

/--
**Theorem 7 (`three_legged_prism_fourteen_cycles`)**:
Every `ThreeLeggedPrism G` realizes all **14 simple cycles** in `G`:
- Base cycles `C` (length `L`) and `D` (length `M`),
- 4 two-leg cycles for pair `(1, 2)`,
- 4 two-leg cycles for pair `(2, 3)`,
- 4 two-leg cycles for pair `(3, 1)`.
-/
theorem three_legged_prism_fourteen_cycles {V : Type*} {G : SimpleGraph V}
    (T : ThreeLeggedPrism G) :
    HasCycleOfLength G T.L ∧
    HasCycleOfLength G T.M ∧
    -- Pair (1, 2): 4 cycles
    HasCycleOfLength G (T.p1 + T.p2 + T.x3 + T.y3) ∧
    HasCycleOfLength G (T.p1 + T.p2 + T.x3 + (T.y1 + T.y2)) ∧
    HasCycleOfLength G (T.p1 + T.p2 + (T.x1 + T.x2) + T.y3) ∧
    HasCycleOfLength G (T.p1 + T.p2 + (T.x1 + T.x2) + (T.y1 + T.y2)) ∧
    -- Pair (2, 3): 4 cycles
    HasCycleOfLength G (T.p2 + T.p3 + T.x1 + T.y1) ∧
    HasCycleOfLength G (T.p2 + T.p3 + T.x1 + (T.y2 + T.y3)) ∧
    HasCycleOfLength G (T.p2 + T.p3 + (T.x2 + T.x3) + T.y1) ∧
    HasCycleOfLength G (T.p2 + T.p3 + (T.x2 + T.x3) + (T.y2 + T.y3)) ∧
    -- Pair (3, 1): 4 cycles
    HasCycleOfLength G (T.p3 + T.p1 + T.x2 + T.y2) ∧
    HasCycleOfLength G (T.p3 + T.p1 + T.x2 + (T.y3 + T.y1)) ∧
    HasCycleOfLength G (T.p3 + T.p1 + (T.x3 + T.x1) + T.y2) ∧
    HasCycleOfLength G (T.p3 + T.p1 + (T.x3 + T.x1) + (T.y3 + T.y1)) := by
  -- Helper shorthand for reverse path properties
  have hlrA12 : 1 ≤ T.A12.reverse.length := by simpa using T.hlA12
  have hlrA23 : 1 ≤ T.A23.reverse.length := by simpa using T.hlA23
  have hlrA31 : 1 ≤ T.A31.reverse.length := by simpa using T.hlA31
  have hlrB12 : 1 ≤ T.B12.reverse.length := by simpa using T.hlB12
  have hlrB23 : 1 ≤ T.B23.reverse.length := by simpa using T.hlB23
  have hlrB31 : 1 ≤ T.B31.reverse.length := by simpa using T.hlB31
  have hlrP1 : 1 ≤ T.P1.reverse.length := by simpa using T.hlP1
  have hlrP2 : 1 ≤ T.P2.reverse.length := by simpa using T.hlP2
  have hlrP3 : 1 ≤ T.P3.reverse.length := by simpa using T.hlP3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Cycle C: A12 -> A23 -> A31
  · have h := isCycle_of_three_paths T.hA12 T.hA23 T.hA31 T.hlA12 T.hlA23 T.hlA31
      T.ha12 T.ha13 T.ha23 T.d_A12_A23 T.d_A12_A31 T.d_A23_A31
    simpa [ThreeLeggedPrism.L, ThreeLeggedPrism.x1, ThreeLeggedPrism.x2, ThreeLeggedPrism.x3,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 2. Cycle D: B12 -> B23 -> B31
  · have h := isCycle_of_three_paths T.hB12 T.hB23 T.hB31 T.hlB12 T.hlB23 T.hlB31
      T.hb12 T.hb13 T.hb23 T.d_B12_B23 T.d_B12_B31 T.d_B23_B31
    simpa [ThreeLeggedPrism.M, ThreeLeggedPrism.y1, ThreeLeggedPrism.y2, ThreeLeggedPrism.y3,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 3. Pair (1,2) short-short: P1 (a1->b1) -> B12 (b1->b2) -> P2.rev (b2->a2) -> A12.rev (a2->a1)
  · have h := isCycle_of_four_paths T.hP1 T.hB12 T.hP2.reverse T.hA12.reverse
      T.hlP1 T.hlB12 hlrP2 hlrA12
      T.hab11 T.hab12 T.ha12 T.hb12 T.hab21.symm T.hab22.symm
      (disjInt_symm T.d_B12_P1) (disjInt_reverse_right T.d_P1_P2)
      (disjInt_reverse_right (disjInt_symm T.d_A12_P1))
      (disjInt_reverse_right T.d_B12_P2) (disjInt_reverse_right (disjInt_symm T.d_A12_B12))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A12_P2)))
    simpa [ThreeLeggedPrism.p1, ThreeLeggedPrism.p2, ThreeLeggedPrism.x3, ThreeLeggedPrism.y3,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 4. Pair (1,2) shortC-longD: P1 (a1->b1) -> B31.rev (b1->b3) -> B23.rev (b3->b2) -> P2.rev (b2->a2) -> A12.rev (a2->a1)
  · have h := isCycle_of_five_paths T.hP1 T.hB31.reverse T.hB23.reverse T.hP2.reverse T.hA12.reverse
      T.hlP1 hlrB31 hlrB23 hlrP2 hlrA12
      T.hab11 T.hab13 T.hab12 T.ha12
      T.hb13 T.hb12 T.hab21.symm
      T.hb23.symm T.hab23.symm T.hab22.symm
      (disjInt_reverse_right (disjInt_symm T.d_B31_P1))
      (disjInt_reverse_right (disjInt_symm T.d_B23_P1))
      (disjInt_reverse_right T.d_P1_P2)
      (disjInt_reverse_right (disjInt_symm T.d_A12_P1))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_B23_B31)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B31_P2))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A12_B31)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B23_P2))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A12_B23)))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A12_P2)))
    simpa [ThreeLeggedPrism.p1, ThreeLeggedPrism.p2, ThreeLeggedPrism.x3,
      ThreeLeggedPrism.y1, ThreeLeggedPrism.y2,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 5. Pair (1,2) longC-shortD: P1 (a1->b1) -> B12 (b1->b2) -> P2.rev (b2->a2) -> A23 (a2->a3) -> A31 (a3->a1)
  · have h := isCycle_of_five_paths T.hP1 T.hB12 T.hP2.reverse T.hA23 T.hA31
      T.hlP1 T.hlB12 hlrP2 T.hlA23 T.hlA31
      T.hab11 T.hab12 T.ha12 T.ha13
      T.hb12 T.hab21.symm T.hab31.symm
      T.hab22.symm T.hab32.symm T.ha23
      (disjInt_symm T.d_B12_P1)
      (disjInt_reverse_right T.d_P1_P2)
      (disjInt_symm T.d_A23_P1)
      (disjInt_symm T.d_A31_P1)
      (disjInt_reverse_right T.d_B12_P2)
      (disjInt_symm T.d_A23_B12)
      (disjInt_symm T.d_A31_B12)
      (disjInt_reverse_left (disjInt_symm T.d_A23_P2))
      (disjInt_reverse_left (disjInt_symm T.d_A31_P2))
      T.d_A23_A31
    simpa [ThreeLeggedPrism.p1, ThreeLeggedPrism.p2, ThreeLeggedPrism.x1, ThreeLeggedPrism.x2,
      ThreeLeggedPrism.y3, Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 6. Pair (1,2) longC-longD: P1 (a1->b1) -> B31.rev (b1->b3) -> B23.rev (b3->b2) -> P2.rev (b2->a2) -> A23 (a2->a3) -> A31 (a3->a1)
  · have h := isCycle_of_six_paths T.hP1 T.hB31.reverse T.hB23.reverse T.hP2.reverse T.hA23 T.hA31
      T.hlP1 hlrB31 hlrB23 hlrP2 T.hlA23 T.hlA31
      T.hab11 T.hab13 T.hab12 T.ha12 T.ha13
      T.hb13 T.hb12 T.hab21.symm T.hab31.symm
      T.hb23.symm T.hab23.symm T.hab33.symm
      T.hab22.symm T.hab32.symm T.ha23
      (disjInt_reverse_right (disjInt_symm T.d_B31_P1))
      (disjInt_reverse_right (disjInt_symm T.d_B23_P1))
      (disjInt_reverse_right T.d_P1_P2)
      (disjInt_symm T.d_A23_P1)
      (disjInt_symm T.d_A31_P1)
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_B23_B31)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B31_P2))
      (disjInt_reverse_left (disjInt_symm T.d_A23_B31))
      (disjInt_reverse_left (disjInt_symm T.d_A31_B31))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B23_P2))
      (disjInt_reverse_left (disjInt_symm T.d_A23_B23))
      (disjInt_reverse_left (disjInt_symm T.d_A31_B23))
      (disjInt_reverse_left (disjInt_symm T.d_A23_P2))
      (disjInt_reverse_left (disjInt_symm T.d_A31_P2))
      T.d_A23_A31
    simpa [ThreeLeggedPrism.p1, ThreeLeggedPrism.p2, ThreeLeggedPrism.x1, ThreeLeggedPrism.x2,
      ThreeLeggedPrism.y1, ThreeLeggedPrism.y2,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 7. Pair (2,3) short-short: P2 (a2->b2) -> B23 (b2->b3) -> P3.rev (b3->a3) -> A23.rev (a3->a2)
  · have h := isCycle_of_four_paths T.hP2 T.hB23 T.hP3.reverse T.hA23.reverse
      T.hlP2 T.hlB23 hlrP3 hlrA23
      T.hab22 T.hab23 T.ha23 T.hb23 T.hab32.symm T.hab33.symm
      (disjInt_symm T.d_B23_P2) (disjInt_reverse_right T.d_P2_P3)
      (disjInt_reverse_right (disjInt_symm T.d_A23_P2))
      (disjInt_reverse_right T.d_B23_P3) (disjInt_reverse_right (disjInt_symm T.d_A23_B23))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A23_P3)))
    simpa [ThreeLeggedPrism.p2, ThreeLeggedPrism.p3, ThreeLeggedPrism.x1, ThreeLeggedPrism.y1,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 8. Pair (2,3) shortC-longD: P2 (a2->b2) -> B12.rev (b2->b1) -> B31.rev (b1->b3) -> P3.rev (b3->a3) -> A23.rev (a3->a2)
  · have h := isCycle_of_five_paths T.hP2 T.hB12.reverse T.hB31.reverse T.hP3.reverse T.hA23.reverse
      T.hlP2 hlrB12 hlrB31 hlrP3 hlrA23
      T.hab22 T.hab21 T.hab23 T.ha23
      T.hb12.symm T.hb23 T.hab32.symm
      T.hb13 T.hab31.symm T.hab33.symm
      (disjInt_reverse_right (disjInt_symm T.d_B12_P2))
      (disjInt_reverse_right (disjInt_symm T.d_B31_P2))
      (disjInt_reverse_right T.d_P2_P3)
      (disjInt_reverse_right (disjInt_symm T.d_A23_P2))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B12_B31))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B12_P3))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A23_B12)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B31_P3))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A23_B31)))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A23_P3)))
    simpa [ThreeLeggedPrism.p2, ThreeLeggedPrism.p3, ThreeLeggedPrism.x1,
      ThreeLeggedPrism.y2, ThreeLeggedPrism.y3,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 9. Pair (2,3) longC-shortD: P2 (a2->b2) -> B23 (b2->b3) -> P3.rev (b3->a3) -> A31 (a3->a1) -> A12 (a1->a2)
  · have h := isCycle_of_five_paths T.hP2 T.hB23 T.hP3.reverse T.hA31 T.hA12
      T.hlP2 T.hlB23 hlrP3 T.hlA31 T.hlA12
      T.hab22 T.hab23 T.ha23 T.ha12.symm
      T.hb23 T.hab32.symm T.hab12.symm
      T.hab33.symm T.hab13.symm T.ha13.symm
      (disjInt_symm T.d_B23_P2)
      (disjInt_reverse_right T.d_P2_P3)
      (disjInt_symm T.d_A31_P2)
      (disjInt_symm T.d_A12_P2)
      (disjInt_reverse_right T.d_B23_P3)
      (disjInt_symm T.d_A31_B23)
      (disjInt_symm T.d_A12_B23)
      (disjInt_reverse_left (disjInt_symm T.d_A31_P3))
      (disjInt_reverse_left (disjInt_symm T.d_A12_P3))
      (disjInt_symm T.d_A12_A31)
    simpa [ThreeLeggedPrism.p2, ThreeLeggedPrism.p3, ThreeLeggedPrism.x2, ThreeLeggedPrism.x3,
      ThreeLeggedPrism.y1, Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 10. Pair (2,3) longC-longD: P2 (a2->b2) -> B12.rev (b2->b1) -> B31.rev (b1->b3) -> P3.rev (b3->a3) -> A31 (a3->a1) -> A12 (a1->a2)
  · have h := isCycle_of_six_paths T.hP2 T.hB12.reverse T.hB31.reverse T.hP3.reverse T.hA31 T.hA12
      T.hlP2 hlrB12 hlrB31 hlrP3 T.hlA31 T.hlA12
      T.hab22 T.hab21 T.hab23 T.ha23 T.ha12.symm
      T.hb12.symm T.hb23 T.hab32.symm T.hab12.symm
      T.hb13 T.hab31.symm T.hab11.symm
      T.hab33.symm T.hab13.symm T.ha13.symm
      (disjInt_reverse_right (disjInt_symm T.d_B12_P2))
      (disjInt_reverse_right (disjInt_symm T.d_B31_P2))
      (disjInt_reverse_right T.d_P2_P3)
      (disjInt_symm T.d_A31_P2)
      (disjInt_symm T.d_A12_P2)
      (disjInt_reverse_left (disjInt_reverse_right T.d_B12_B31))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B12_P3))
      (disjInt_reverse_left (disjInt_symm T.d_A31_B12))
      (disjInt_reverse_left (disjInt_symm T.d_A12_B12))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B31_P3))
      (disjInt_reverse_left (disjInt_symm T.d_A31_B31))
      (disjInt_reverse_left (disjInt_symm T.d_A12_B31))
      (disjInt_reverse_left (disjInt_symm T.d_A31_P3))
      (disjInt_reverse_left (disjInt_symm T.d_A12_P3))
      (disjInt_symm T.d_A12_A31)
    simpa [ThreeLeggedPrism.p2, ThreeLeggedPrism.p3, ThreeLeggedPrism.x2, ThreeLeggedPrism.x3,
      ThreeLeggedPrism.y2, ThreeLeggedPrism.y3,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 11. Pair (3,1) short-short: P3 (a3->b3) -> B31 (b3->b1) -> P1.rev (b1->a1) -> A31.rev (a1->a3)
  · have h := isCycle_of_four_paths T.hP3 T.hB31 T.hP1.reverse T.hA31.reverse
      T.hlP3 T.hlB31 hlrP1 hlrA31
      T.hab33 T.hab31 T.ha13.symm T.hb13.symm T.hab13.symm T.hab11.symm
      (disjInt_symm T.d_B31_P3) (disjInt_reverse_right (disjInt_symm T.d_P1_P3))
      (disjInt_reverse_right (disjInt_symm T.d_A31_P3))
      (disjInt_reverse_right T.d_B31_P1) (disjInt_reverse_right (disjInt_symm T.d_A31_B31))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A31_P1)))
    simpa [ThreeLeggedPrism.p3, ThreeLeggedPrism.p1, ThreeLeggedPrism.x2, ThreeLeggedPrism.y2,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 12. Pair (3,1) shortC-longD: P3 (a3->b3) -> B23.rev (b3->b2) -> B12.rev (b2->b1) -> P1.rev (b1->a1) -> A31.rev (a1->a3)
  · have h := isCycle_of_five_paths T.hP3 T.hB23.reverse T.hB12.reverse T.hP1.reverse T.hA31.reverse
      T.hlP3 hlrB23 hlrB12 hlrP1 hlrA31
      T.hab33 T.hab32 T.hab31 T.ha13.symm
      T.hb23.symm T.hb13.symm T.hab13.symm
      T.hb12.symm T.hab12.symm T.hab11.symm
      (disjInt_reverse_right (disjInt_symm T.d_B23_P3))
      (disjInt_reverse_right (disjInt_symm T.d_B12_P3))
      (disjInt_reverse_right (disjInt_symm T.d_P1_P3))
      (disjInt_reverse_right (disjInt_symm T.d_A31_P3))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_B12_B23)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B23_P1))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A31_B23)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B12_P1))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A31_B12)))
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_A31_P1)))
    simpa [ThreeLeggedPrism.p3, ThreeLeggedPrism.p1, ThreeLeggedPrism.x2,
      ThreeLeggedPrism.y3, ThreeLeggedPrism.y1,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 13. Pair (3,1) longC-shortD: P3 (a3->b3) -> B31 (b3->b1) -> P1.rev (b1->a1) -> A12 (a1->a2) -> A23 (a2->a3)
  · have h := isCycle_of_five_paths T.hP3 T.hB31 T.hP1.reverse T.hA12 T.hA23
      T.hlP3 T.hlB31 hlrP1 T.hlA12 T.hlA23
      T.hab33 T.hab31 T.ha13.symm T.ha23.symm
      T.hb13.symm T.hab13.symm T.hab23.symm
      T.hab11.symm T.hab21.symm T.ha12
      (disjInt_symm T.d_B31_P3)
      (disjInt_reverse_right (disjInt_symm T.d_P1_P3))
      (disjInt_symm T.d_A12_P3)
      (disjInt_symm T.d_A23_P3)
      (disjInt_reverse_right T.d_B31_P1)
      (disjInt_symm T.d_A12_B31)
      (disjInt_symm T.d_A23_B31)
      (disjInt_reverse_left (disjInt_symm T.d_A12_P1))
      (disjInt_reverse_left (disjInt_symm T.d_A23_P1))
      T.d_A12_A23
    simpa [ThreeLeggedPrism.p3, ThreeLeggedPrism.p1, ThreeLeggedPrism.x3, ThreeLeggedPrism.x1,
      ThreeLeggedPrism.y2, Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  -- 14. Pair (3,1) longC-longD: P3 (a3->b3) -> B23.rev (b3->b2) -> B12.rev (b2->b1) -> P1.rev (b1->a1) -> A12 (a1->a2) -> A23 (a2->a3)
  · have h := isCycle_of_six_paths T.hP3 T.hB23.reverse T.hB12.reverse T.hP1.reverse T.hA12 T.hA23
      T.hlP3 hlrB23 hlrB12 hlrP1 T.hlA12 T.hlA23
      T.hab33 T.hab32 T.hab31 T.ha13.symm T.ha23.symm
      T.hb23.symm T.hb13.symm T.hab13.symm T.hab23.symm
      T.hb12.symm T.hab12.symm T.hab22.symm
      T.hab11.symm T.hab21.symm T.ha12
      (disjInt_reverse_right (disjInt_symm T.d_B23_P3))
      (disjInt_reverse_right (disjInt_symm T.d_B12_P3))
      (disjInt_reverse_right (disjInt_symm T.d_P1_P3))
      (disjInt_symm T.d_A12_P3)
      (disjInt_symm T.d_A23_P3)
      (disjInt_reverse_left (disjInt_reverse_right (disjInt_symm T.d_B12_B23)))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B23_P1))
      (disjInt_reverse_left (disjInt_symm T.d_A12_B23))
      (disjInt_reverse_left (disjInt_symm T.d_A23_B23))
      (disjInt_reverse_left (disjInt_reverse_right T.d_B12_P1))
      (disjInt_reverse_left (disjInt_symm T.d_A12_B12))
      (disjInt_reverse_left (disjInt_symm T.d_A23_B12))
      (disjInt_reverse_left (disjInt_symm T.d_A12_P1))
      (disjInt_reverse_left (disjInt_symm T.d_A23_P1))
      T.d_A12_A23
    simpa [ThreeLeggedPrism.p3, ThreeLeggedPrism.p1, ThreeLeggedPrism.x3, ThreeLeggedPrism.x1,
      ThreeLeggedPrism.y3, ThreeLeggedPrism.y1,
      Walk.length_reverse, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/--
**Theorem 8 (`three_legged_prism_sum_and_box_identities`)**:
Exact opposite-corner sum invariance for each of the 3 two-leg 4-cycle boxes and total
12-cycle sum identity `8 * (p1 + p2 + p3) + 6 * (L + M)`.
-/
theorem three_legged_prism_sum_and_box_identities {V : Type*} {G : SimpleGraph V}
    (T : ThreeLeggedPrism G) :
    ((T.p1 + T.p2 + T.x3 + T.y3) + (T.p1 + T.p2 + (T.x1 + T.x2) + (T.y1 + T.y2)) =
      2 * (T.p1 + T.p2) + T.L + T.M) ∧
    ((T.p1 + T.p2 + T.x3 + (T.y1 + T.y2)) + (T.p1 + T.p2 + (T.x1 + T.x2) + T.y3) =
      2 * (T.p1 + T.p2) + T.L + T.M) ∧
    ((T.p2 + T.p3 + T.x1 + T.y1) + (T.p2 + T.p3 + (T.x2 + T.x3) + (T.y2 + T.y3)) =
      2 * (T.p2 + T.p3) + T.L + T.M) ∧
    ((T.p3 + T.p1 + T.x2 + T.y2) + (T.p3 + T.p1 + (T.x3 + T.x1) + (T.y3 + T.y1)) =
      2 * (T.p3 + T.p1) + T.L + T.M) ∧
    (((T.p1 + T.p2 + T.x3 + T.y3) + (T.p1 + T.p2 + T.x3 + (T.y1 + T.y2)) +
      (T.p1 + T.p2 + (T.x1 + T.x2) + T.y3) + (T.p1 + T.p2 + (T.x1 + T.x2) + (T.y1 + T.y2))) +
     ((T.p2 + T.p3 + T.x1 + T.y1) + (T.p2 + T.p3 + T.x1 + (T.y2 + T.y3)) +
      (T.p2 + T.p3 + (T.x2 + T.x3) + T.y1) + (T.p2 + T.p3 + (T.x2 + T.x3) + (T.y2 + T.y3))) +
     ((T.p3 + T.p1 + T.x2 + T.y2) + (T.p3 + T.p1 + T.x2 + (T.y3 + T.y1)) +
      (T.p3 + T.p1 + (T.x3 + T.x1) + T.y2) + (T.p3 + T.p1 + (T.x3 + T.x1) + (T.y3 + T.y1))) =
     8 * (T.p1 + T.p2 + T.p3) + 6 * (T.L + T.M)) := by
  dsimp [ThreeLeggedPrism.L, ThreeLeggedPrism.M]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end ThreeLeggedPrismSection

/-! ## Section 5: Even-Brown Multi-Slot / Octave-Span Closure & Control-System Sanity Test -/

section OctaveClosureAndControl

/--
**Theorem 9 (`even_interval_contains_pow2`)**:
For every integer `a ≥ 4`, the interval `[a, 2 * a]` contains an even power of two `2^k` (`k ≥ 2`).
-/
theorem even_interval_contains_pow2 (a : ℕ) (ha : 4 ≤ a) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ 2 * a ∧ 2 ∣ m ∧ IsPowerOfTwo m := by
  let k : ℕ := Nat.log 2 (2 * a)
  have h2a_pos : 2 * a ≠ 0 := by omega
  have h2a_ge8 : 8 ≤ 2 * a := by omega
  have hk_ge3 : 3 ≤ k := by
    change 3 ≤ Nat.log 2 (2 * a)
    rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) h2a_pos]
    omega
  have hle : 2 ^ k ≤ 2 * a := Nat.pow_log_le_self 2 h2a_pos
  have hlt : 2 * a < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * a)
  have hge : a ≤ 2 ^ k := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have heven : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega : k ≠ 0)
  exact ⟨2 ^ k, hge, hle, heven, ⟨k, by omega, rfl⟩⟩

/--
**Theorem 10 (`three_legged_prism_hasPower_of_even_octave_span`)**:
If a `ThreeLeggedPrism G` has a subset of its 14 realized cycles covering every even integer
in some octave `[a, 2 * a]` (`a ≥ 4`), then `HasPower G`.
In particular, if one of its 4-cycle boxes (or the union of its 14 cycles) hits an even
octave cover, `G` unconditionally has a `2^k`-cycle.
-/
theorem three_legged_prism_hasPower_of_even_octave_span {V : Type*} {G : SimpleGraph V}
    (T : ThreeLeggedPrism G) (a : ℕ) (ha : 4 ≤ a)
    (hcover : ∀ m : ℕ, a ≤ m → m ≤ 2 * a → 2 ∣ m →
      m = T.L ∨ m = T.M ∨
      m = T.p1 + T.p2 + T.x3 + T.y3 ∨
      m = T.p1 + T.p2 + T.x3 + (T.y1 + T.y2) ∨
      m = T.p1 + T.p2 + (T.x1 + T.x2) + T.y3 ∨
      m = T.p1 + T.p2 + (T.x1 + T.x2) + (T.y1 + T.y2) ∨
      m = T.p2 + T.p3 + T.x1 + T.y1 ∨
      m = T.p2 + T.p3 + T.x1 + (T.y2 + T.y3) ∨
      m = T.p2 + T.p3 + (T.x2 + T.x3) + T.y1 ∨
      m = T.p2 + T.p3 + (T.x2 + T.x3) + (T.y2 + T.y3) ∨
      m = T.p3 + T.p1 + T.x2 + T.y2 ∨
      m = T.p3 + T.p1 + T.x2 + (T.y3 + T.y1) ∨
      m = T.p3 + T.p1 + (T.x3 + T.x1) + T.y2 ∨
      m = T.p3 + T.p1 + (T.x3 + T.x1) + (T.y3 + T.y1)) :
    HasPower G := by
  obtain ⟨m, hge, hle, heven, hpow⟩ := even_interval_contains_pow2 a ha
  have h14 := three_legged_prism_fourteen_cycles T
  refine ⟨m, hpow, ?_⟩
  rcases hcover m hge hle heven with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h14.1
  · exact h14.2.1
  · exact h14.2.2.1
  · exact h14.2.2.2.1
  · exact h14.2.2.2.2.1
  · exact h14.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h14.2.2.2.2.2.2.2.2.2.2.2.2.2

/--
**Theorem 11 (`control_system_even_interval_separates_pow2_from_pow3`)**:
Control-System Sanity Test (`{2^k}` vs `{3^k}`):
1. No even integer is a power of three (`2 ∣ m → ¬ IsPowerOfThree m`).
2. Even without parity restriction, the octave `[4, 8]` contains two powers of two (`4, 8`)
   while containing **zero** powers of three (`∀ m, 4 ≤ m → m ≤ 8 → ¬ IsPowerOfThree m`).
-/
theorem control_system_even_interval_separates_pow2_from_pow3 :
    (∀ m : ℕ, 2 ∣ m → ¬ IsPowerOfThree m) ∧
    (∃ m : ℕ, 4 ≤ m ∧ m ≤ 8 ∧ IsPowerOfTwo m) ∧
    (∀ m : ℕ, 4 ≤ m → m ≤ 8 → ¬ IsPowerOfThree m) := by
  refine ⟨?_, ⟨4, by omega, by omega, ⟨2, by omega, by norm_num⟩⟩, ?_⟩
  · rintro m ⟨t, rfl⟩ ⟨k, _, hmk⟩
    have hodd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    rw [← hmk] at hodd
    rcases hodd with ⟨r, hr⟩
    omega
  · rintro m hm4 hm8 ⟨k, hk1, rfl⟩
    have hcases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases hcases with rfl | rfl | hk3
    · norm_num at hm4
    · norm_num at hm8
    · have h27 : 27 ≤ 3 ^ k := by
        calc (27 : ℕ) = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      omega

end OctaveClosureAndControl

/-! ## Section 6: Honest-Failure Localization (Exact 2-Cut Obstruction on Branch 2C) -/

section HonestFailureLocalization

/--
**Theorem 12 (`three_legged_prism_no_two_separator`)**:
Honest-Failure Wall Localization on Branch 2C (Exact 2-Cut Obstruction):
In any `ThreeLeggedPrism G`, no vertex set `S : Finset V` of cardinality `S.card ≤ 2`
can hit all three mutually vertex-disjoint tripod legs `P1, P2, P3`.
Equivalently, if every internal cycle `D ⊆ K_int` is separated from `C_min` by a `≤ 2`-cut `S`,
then no `ThreeLeggedPrism G` exists on `(C_min, D)`, localizing the remaining gap cleanly
to the 2-cut cleavage / root-block branch.
-/
theorem three_legged_prism_no_two_separator {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (T : ThreeLeggedPrism G) (S : Finset V) (hS : S.card ≤ 2) :
    ¬ ((∃ s1 ∈ S, s1 ∈ T.P1.support) ∧
       (∃ s2 ∈ S, s2 ∈ T.P2.support) ∧
       (∃ s3 ∈ S, s3 ∈ T.P3.support)) := by
  rintro ⟨⟨s1, hs1S, hs1P⟩, ⟨s2, hs2S, hs2P⟩, ⟨s3, hs3S, hs3P⟩⟩
  have h12 : s1 ≠ s2 := by
    intro heq; subst heq
    rcases T.d_P1_P2 s1 hs1P hs2P with ⟨h1 | h1, h2 | h2⟩
    · exact T.ha12 (h1.symm.trans h2)
    · exact T.hab12 (h1.symm.trans h2)
    · exact T.hab21 (h2.symm.trans h1)
    · exact T.hb12 (h1.symm.trans h2)
  have h13 : s1 ≠ s3 := by
    intro heq; subst heq
    rcases T.d_P1_P3 s1 hs1P hs3P with ⟨h1 | h1, h3 | h3⟩
    · exact T.ha13 (h1.symm.trans h3)
    · exact T.hab13 (h1.symm.trans h3)
    · exact T.hab31 (h3.symm.trans h1)
    · exact T.hb13 (h1.symm.trans h3)
  have h23 : s2 ≠ s3 := by
    intro heq; subst heq
    rcases T.d_P2_P3 s2 hs2P hs3P with ⟨h2 | h2, h3 | h3⟩
    · exact T.ha23 (h2.symm.trans h3)
    · exact T.hab23 (h2.symm.trans h3)
    · exact T.hab32 (h3.symm.trans h2)
    · exact T.hb23 (h2.symm.trans h3)
  have hsub : ({s1, s2, s3} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({s1, s2, s3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle : 3 ≤ S.card := by
    rw [← hcard3]
    exact Finset.card_le_card hsub
  omega

end HonestFailureLocalization

end E64Wave16Agent5
