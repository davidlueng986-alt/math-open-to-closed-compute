import Mathlib

/-!
# Erdős Problem #64 — Wave 13 Agent 1: Unconditional Menger-2 `u`-`v` Cycle Existence
# & Interlacing Chord-Pair / Tripod 4-Branch `MultiSlotChain` Core for `EGRob3ConnCoreSharp`

Zero-drift formalization building directly on Wave 12 Agent 2's GREEN Lean 4.36.0 foundation
(`Wave12Agent2MultiSlotCore.lean`, commit `c8bdcc46e4ef0f7111a92ff370658afd32dc5cf9`).
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); machine-checked in Lean 4.36.0.

## Main Wall-Breaking Results
1. **Bridge 1 (Unconditional `u`-`v` Cycle in `H - e`)**:
   - `near2_isTwoEdgeConn`: deleting one edge from a 3-edge-connected graph leaves a 2-edge-connected graph.
   - `exists_two_edgeDisjoint_paths_of_twoEdgeConn`: full self-contained Menger 2-edge-disjoint paths theorem
     on every finite 2-edge-connected simple graph (via residual-digraph augmenting path + flow peeling).
   - `near2_exists_uv_cycle`: plugs directly into Wave 12 Agent 2's `subcubic_uv_cycle_of_edgeDisjoint_paths`
     to yield a simple `u`-`v` cycle in `H - e` unconditionally for every 3-edge-connected cubic graph `H`.
2. **Bridge 2 (Interlacing Bridges / Dense-Chord Hamiltonian Regime)**:
   - `interlacing_pair_creates_four_branch_slot`: converts any interlacing chord or bridge pair on a cycle
     into a 4-branch `IsDisjoint` `MultiSlotChain` slot (strictly breaking Wave 12's non-overlapping 1-chord wall).
   - `k4_subdivision_seven_cycles`: extracts all 7 simple cycles of the resulting `K_4`-subdivision
     (including the two crossing/Möbius cycles `d1 + d3 + p1 + p2` and `d2 + d4 + p1 + p2`).
   - `tripod_bridge_creates_four_branch_slot`: converts any 3-attachment non-chord bridge with a tripod
     into a 4-branch `IsDisjoint` `MultiSlotChain` slot.
   - `hamiltonian_near2_nonCrossing_hasPow2Cycle` & `hamiltonian_near2_hasPow2Cycle_or_interlacing`:
     every Hamiltonian `Near2` graph on `n ≥ 6` vertices with no interlacing chords unconditionally contains
     a `4`-cycle (`HasPow2Cycle`); hence every `4`-cycle-free Hamiltonian `Near2` graph MUST contain an
     interlacing chord pair.
-/

namespace E64Wave13Agent1

open Finset SimpleGraph

/-! ### Section 1: Core Definitions (Compatible with Wave 12 Agent 2) -/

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

lemma cubic_deleteEdge_isNear2 {V : Type*} [Fintype V] [DecidableEq V]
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
        exact ⟨fun hw => hneq (Or.inl ⟨rfl, hw⟩), hadj⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hw rfl
        · exact hne h1
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (H.mem_neighborFinset.mpr huv)]
    have := hH u
    rw [SimpleGraph.degree] at this
    omega
  · have hnf : (H.deleteEdges {s(u, v)}).neighborFinset v = (H.neighborFinset v).erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hneq⟩
        exact ⟨fun hw => hneq (Or.inr ⟨rfl, hw⟩), hadj⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact hne h1.symm
        · exact hw rfl
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (H.mem_neighborFinset.mpr huv.symm)]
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
    intro i j hij
    by_contra hneq
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm (Ne.symm hneq) (by omega)
    have hi_len : i.val < p.length := by simpa [SimpleGraph.Walk.length_edges] using i.isLt
    have hj_len : j.val < p.length := by simpa [SimpleGraph.Walk.length_edges] using j.isLt
    have he_i : p.edges.get i = s(p.getVert i.val, p.getVert (i.val + 1)) := by
      have := SimpleGraph.Walk.getElem_edges p hi_len
      simpa using this
    have he_j : p.edges.get j = s(p.getVert j.val, p.getVert (j.val + 1)) := by
      have := SimpleGraph.Walk.getElem_edges p hj_len
      simpa using this
    rw [he_i, he_j, Sym2.eq_iff] at hij
    have htail_inj : ∀ a b : ℕ, a < p.length → b < p.length →
        p.getVert (a + 1) = p.getVert (b + 1) → a = b := by
      intro a b ha hb heq
      have hlen_tail : p.support.tail.length = p.length := by
        simp [SimpleGraph.Walk.length_support]
      have ha' : a < p.support.tail.length := by omega
      have hb' : b < p.support.tail.length := by omega
      have hga : p.support.tail[a]'ha' = p.getVert (a + 1) := by
        rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
      have hgb : p.support.tail[b]'hb' = p.getVert (b + 1) := by
        rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
      have hget : p.support.tail[a]'ha' = p.support.tail[b]'hb' := by
        rw [hga, hgb, heq]
      exact (List.nodup_iff_injective_getElem.mp hnodup) hget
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
  exact SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk htrail hne) hnodup

lemma path_internal_two_distinct_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {w : V}
    (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ x y : V, x ≠ y ∧ s(w, x) ∈ p.edges ∧ s(w, y) ∈ p.edges ∧ G.Adj w x ∧ G.Adj w y := by
  rcases List.mem_iff_getElem.mp hw with ⟨i, hi_lt, hi_eq⟩
  have hi_le : i ≤ p.length := by
    have := p.length_support
    omega
  have hw_get : p.getVert i = w := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi_le]
    exact hi_eq
  have hi_pos : 0 < i := by
    by_contra h0
    have : i = 0 := by omega
    subst this
    rw [SimpleGraph.Walk.getVert_zero] at hw_get
    exact hwu hw_get.symm
  have hi_lt_len : i < p.length := by
    by_contra hge
    have : i = p.length := by omega
    subst this
    rw [SimpleGraph.Walk.getVert_length] at hw_get
    exact hwv hw_get.symm
  refine ⟨p.getVert (i - 1), p.getVert (i + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hnodup : p.support.Nodup := hp.support_nodup
    have h1 : i - 1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have h2 : i + 1 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    have hget : p.support[i - 1]'h1 = p.support[i + 1]'h2 := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
      exact heq
    have := (List.nodup_iff_injective_getElem.mp hnodup) hget
    omega
  · have hmem : p.edges[i - 1]'(by rw [SimpleGraph.Walk.length_edges]; omega) ∈ p.edges :=
      List.getElem_mem ..
    rw [SimpleGraph.Walk.getElem_edges p (by omega)] at hmem
    have heq : i - 1 + 1 = i := by omega
    rw [heq, hw_get, Sym2.eq_swap] at hmem
    exact hmem
  · have hmem : p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; omega) ∈ p.edges :=
      List.getElem_mem ..
    rw [SimpleGraph.Walk.getElem_edges p hi_lt_len, hw_get] at hmem
    exact hmem
  · have hadj := p.adj_getVert_succ (i := i - 1) (by omega)
    have heq : i - 1 + 1 = i := by omega
    rw [heq, hw_get] at hadj
    exact hadj.symm
  · have hadj := p.adj_getVert_succ hi_lt_len
    rw [hw_get] at hadj
    exact hadj

lemma subcubic_edgeDisjoint_uv_paths_internally_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ w : V, G.degree w ≤ 3) {u v : V}
    (p1 p2 : G.Walk u v) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hed : List.Disjoint p1.edges p2.edges) :
    ∀ w : V, w ∈ p1.support → w ∈ p2.support → w = u ∨ w = v := by
  intro w hw1 hw2
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hwu, hwv⟩
  rcases path_internal_two_distinct_edges p1 hp1 hw1 hwu hwv with
    ⟨x1, y1, hxy1, hx1e, hy1e, hx1a, hy1a⟩
  rcases path_internal_two_distinct_edges p2 hp2 hw2 hwu hwv with
    ⟨x2, y2, hxy2, hx2e, hy2e, hx2a, hy2a⟩
  have h12_1 : x1 ≠ x2 := fun h => hed (h ▸ hx1e) hx2e
  have h12_2 : x1 ≠ y2 := fun h => hed (h ▸ hx1e) hy2e
  have h12_3 : y1 ≠ x2 := fun h => hed (h ▸ hy1e) hx2e
  have h12_4 : y1 ≠ y2 := fun h => hed (h ▸ hy1e) hy2e
  have hsub4 : ({x1, y1, x2, y2} : Finset V) ⊆ G.neighborFinset w := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [SimpleGraph.mem_neighborFinset]
    rcases ha with rfl | rfl | rfl | rfl
    · exact hx1a
    · exact hy1a
    · exact hx2a
    · exact hy2a
  have hcard4 : ({x1, y1, x2, y2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy2]
    · simp [h12_3, h12_4]
    · simp [hxy1, h12_1, h12_2]
  have hdeg4 : 4 ≤ G.degree w := by
    rw [SimpleGraph.degree]
    calc 4 = ({x1, y1, x2, y2} : Finset V).card := hcard4.symm
      _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub4
  have := hsub w
  omega

lemma subcubic_uv_cycle_of_edgeDisjoint_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ w : V, G.degree w ≤ 3) {u v : V}
    (p1 p2 : G.Walk u v) (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (hed : List.Disjoint p1.edges p2.edges)
    (hlen : 3 ≤ p1.length + p2.length) :
    (p1.append p2.reverse).IsCycle ∧
      u ∈ (p1.append p2.reverse).support ∧
      v ∈ (p1.append p2.reverse).support := by
  have hint := subcubic_edgeDisjoint_uv_paths_internally_disjoint G hsub p1 p2 hp1 hp2 hed
  have hnodup1 : p1.support.tail.Nodup := hp1.support_nodup.sublist (List.tail_sublist _)
  have hnodup2 : p2.reverse.support.tail.Nodup :=
    hp2.reverse.support_nodup.sublist (List.tail_sublist _)
  have hdisj_tail : List.Disjoint p1.support.tail p2.reverse.support.tail := by
    intro w hw1 hw2
    have hw1_sup : w ∈ p1.support := List.mem_of_mem_tail hw1
    have hw2_sup : w ∈ p2.support := by
      have := List.mem_of_mem_tail hw2
      simpa [SimpleGraph.Walk.support_reverse] using this
    rcases hint w hw1_sup hw2_sup with rfl | rfl
    · have hcons : p1.support = u :: p1.support.tail := by
        cases p1 <;> rfl
      have hnd1 := hp1.support_nodup
      rw [hcons, List.nodup_cons] at hnd1
      exact hnd1.1 hw1
    · have hcons : p2.reverse.support = v :: p2.reverse.support.tail := by
        generalize p2.reverse = q
        cases q <;> rfl
      have hnd := hp2.reverse.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hw2
  have hnodup_app : (p1.append p2.reverse).support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_append,
      List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
    exact List.nodup_append.mpr ⟨hnodup1, hnodup2, hdisj_tail⟩
  have hlen_app : 3 ≤ (p1.append p2.reverse).length := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    exact hlen
  refine ⟨isCycle_of_support_tail_nodup (p1.append p2.reverse) hlen_app hnodup_app, ?_, ?_⟩
  · exact SimpleGraph.Walk.start_mem_support _
  · rw [SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support p1)

/-- Minkowski sumset membership (from Wave 12 Agent 2). -/
def MinkowskiSumOf : List (List ℕ) → ℕ → Prop
  | [], t => t = 0
  | A :: rest, t => ∃ a ∈ A, a ≤ t ∧ MinkowskiSumOf rest (t - a)

/-- Inductive Multi-Branch Choice-Slot Chain from `u` to `v` in `G` (from Wave 12 Agent 2). -/
inductive MultiSlotChain {V : Type*} (G : SimpleGraph V) : V → V → Type _
  | nil (u : V) : MultiSlotChain G u u
  | cons {u w v : V} (alts : List (G.Walk u w)) (rest : MultiSlotChain G w v) :
      MultiSlotChain G u v

namespace MultiSlotChain

def tailVerts {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, MultiSlotChain G u v → List V
  | _, _, .nil _ => []
  | _, _, .cons alts rest => (alts.flatMap fun p => p.support.tail) ++ rest.tailVerts

def IsDisjoint {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, MultiSlotChain G u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons alts rest =>
      (∀ p ∈ alts, p.support.tail.Nodup ∧ List.Disjoint p.support.tail rest.tailVerts) ∧
      rest.IsDisjoint

def lenLists {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, MultiSlotChain G u v → List (List ℕ)
  | _, _, .nil _ => []
  | _, _, .cons alts rest => (alts.map SimpleGraph.Walk.length) :: rest.lenLists

lemma exists_evalWalk_of_minkowskiSum {V : Type*} {G : SimpleGraph V}
    {u v : V} (c : MultiSlotChain G u v) (hD : c.IsDisjoint) {L : ℕ}
    (hL : MinkowskiSumOf c.lenLists L) :
    ∃ p : G.Walk u v, p.length = L ∧ p.support.tail.Nodup ∧
      ∀ x ∈ p.support.tail, x ∈ c.tailVerts := by
  induction c generalizing L with
  | nil u =>
    simp only [lenLists, MinkowskiSumOf] at hL
    subst hL
    exact ⟨SimpleGraph.Walk.nil, rfl, by simp, fun x hx => by simp at hx⟩
  | cons alts rest ih =>
    rcases hD with ⟨hal, hrestD⟩
    simp only [lenLists, MinkowskiSumOf] at hL
    rcases hL with ⟨a, ha_mem, ha_le, hrestL⟩
    rcases List.mem_map.mp ha_mem with ⟨p0, hp0_mem, rfl⟩
    rcases ih hrestD hrestL with ⟨p_rest, hlen_rest, hnodup_rest, hsub_rest⟩
    rcases hal p0 hp0_mem with ⟨hnodup0, hdisj0⟩
    refine ⟨p0.append p_rest, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, hlen_rest]
      omega
    · rw [SimpleGraph.Walk.support_append,
        List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
      refine List.nodup_append.mpr ⟨hnodup0, hnodup_rest, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hdisj0 hx (hsub_rest x hy)
    · intro x hx
      rw [SimpleGraph.Walk.support_append,
        List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)] at hx
      simp only [tailVerts, List.mem_append, List.mem_flatMap] at hx ⊢
      rcases hx with h1 | h2
      · exact Or.inl ⟨p0, hp0_mem, h1⟩
      · exact Or.inr (hsub_rest x h2)

lemma exists_cycle_of_minkowskiSum {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : MultiSlotChain G v0 v0) (hD : ring.IsDisjoint) {L : ℕ}
    (hL : MinkowskiSumOf ring.lenLists L) (hlen : 3 ≤ L) :
    ∃ p : G.Walk v0 v0, p.IsCycle ∧ p.length = L := by
  rcases exists_evalWalk_of_minkowskiSum ring hD hL with ⟨p, hplen, hnodup, _⟩
  exact ⟨p, isCycle_of_support_tail_nodup p (by omega) hnodup, hplen⟩

end MultiSlotChain

/-! ### Section 2: Bridge 1 — Unconditional Menger-2 & `u`-`v` Cycle in `H - e` -/

/-- Theorem 1: Deleting a single edge from a 3-edge-connected graph leaves a 2-edge-connected graph. -/
theorem near2_isTwoEdgeConn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h3 : IsKEdgeConn H 3) {u v : V} (_huv : H.Adj u v) :
    IsKEdgeConn (H.deleteEdges {s(u, v)}) 2 := by
  classical
  intro S hSne hScne
  have hcutH : 3 ≤ (CutEdges H S).card := h3 S hSne hScne
  set G := H.deleteEdges {s(u, v)}
  have hsub : CutEdges H S ⊆
      CutEdges G S ∪ (if u ∈ S then {(u, v)} else {(v, u)}) := by
    intro ⟨a, b⟩ hab
    simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
    simp only [Finset.mem_union, CutEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    by_cases hEq : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · right
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hab.1.1]
      · have huNot : u ∉ S := hab.1.2
        simp [huNot]
    · left
      exact ⟨hab.1, hab.2, hEq⟩
  have hcard_le : (CutEdges H S).card ≤
      (CutEdges G S).card + (if u ∈ S then ({(u, v)} : Finset (V × V)) else {(v, u)}).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard1 : (if u ∈ S then ({(u, v)} : Finset (V × V)) else {(v, u)}).card = 1 := by
    split_ifs <;> simp
  omega

/-- Directed walk in a finite arc set `F : Finset (V × V)`. -/
inductive DiWalk {V : Type*} (F : Finset (V × V)) : V → V → Type _
  | nil (u : V) : DiWalk F u u
  | cons {u w v : V} (h : (u, w) ∈ F) (rest : DiWalk F w v) : DiWalk F u v

def DiReach {V : Type*} (F : Finset (V × V)) (u v : V) : Prop :=
  Nonempty (DiWalk F u v)

def outDeg {V : Type*} [DecidableEq V] (F : Finset (V × V)) (x : V) : ℕ :=
  (F.filter fun e => e.1 = x).card

def inDeg {V : Type*} [DecidableEq V] (F : Finset (V × V)) (x : V) : ℕ :=
  (F.filter fun e => e.2 = x).card

namespace DiWalk

def support {V : Type*} {F : Finset (V × V)} : ∀ {u v : V}, DiWalk F u v → List V
  | _, _, .nil u => [u]
  | _, _, .cons (u := u) _ rest => u :: rest.support

def arcs {V : Type*} {F : Finset (V × V)} : ∀ {u v : V}, DiWalk F u v → List (V × V)
  | _, _, .nil _ => []
  | _, _, .cons (u := u) (w := w) _ rest => (u, w) :: rest.arcs

def append {V : Type*} {F : Finset (V × V)} :
    ∀ {u w v : V}, DiWalk F u w → DiWalk F w v → DiWalk F u v
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h rest, q => .cons h (rest.append q)

def toWalk {V : Type*} {G : SimpleGraph V} {F : Finset (V × V)}
    (hF : ∀ e ∈ F, G.Adj e.1 e.2) : ∀ {u v : V}, DiWalk F u v → G.Walk u v
  | _, _, .nil _ => .nil
  | _, _, .cons h rest => .cons (hF _ h) (rest.toWalk hF)

lemma toWalk_support {V : Type*} {G : SimpleGraph V} {F : Finset (V × V)}
    (hF : ∀ e ∈ F, G.Adj e.1 e.2) {u v : V} (p : DiWalk F u v) :
    (p.toWalk hF).support = p.support := by
  induction p with
  | nil u => rfl
  | cons _ rest ih => simp [toWalk, support, ih]

lemma toWalk_edges_mem {V : Type*} {G : SimpleGraph V} {F : Finset (V × V)}
    (hF : ∀ e ∈ F, G.Adj e.1 e.2) {u v : V} (p : DiWalk F u v) :
    ∀ e ∈ (p.toWalk hF).edges, ∃ a ∈ p.arcs, s(a.1, a.2) = e := by
  induction p with
  | nil _ => intro e he; simp [toWalk] at he
  | cons (u := u) (w := w) _ rest ih =>
    intro e he
    simp only [toWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨(u, w), List.mem_cons_self .., rfl⟩
    · rcases ih e he' with ⟨a, ha, hEq⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hEq⟩

lemma arcs_mem_F {V : Type*} {F : Finset (V × V)} {u v : V} (p : DiWalk F u v) :
    ∀ e ∈ p.arcs, e ∈ F := by
  induction p with
  | nil _ => intro e he; simp [arcs] at he
  | cons h rest ih =>
    intro e he
    simp only [arcs, List.mem_cons] at he
    rcases he with rfl | he'
    · exact h
    · exact ih e he'

lemma start_mem_support {V : Type*} {F : Finset (V × V)} {u v : V} (p : DiWalk F u v) :
    u ∈ p.support := by
  cases p <;> simp [support]

lemma arc_fst_mem_support {V : Type*} {F : Finset (V × V)} {u v : V} (p : DiWalk F u v) :
    ∀ e ∈ p.arcs, e.1 ∈ p.support := by
  induction p with
  | nil _ => intro e he; simp [arcs] at he
  | cons (u := u) _ rest ih =>
    intro e he
    simp only [arcs, List.mem_cons] at he
    rcases he with rfl | he'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih e he')

lemma arcs_nodup_of_support_nodup {V : Type*} {F : Finset (V × V)} {u v : V}
    (p : DiWalk F u v) (hnd : p.support.Nodup) : p.arcs.Nodup := by
  induction p with
  | nil _ => simp [arcs]
  | cons (u := u) (w := w) _ rest ih =>
    simp only [support, List.nodup_cons] at hnd
    simp only [arcs, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    exact hnd.1 (rest.arc_fst_mem_support (u, w) hmem)

lemma dropFrom_nodup {V : Type*} [DecidableEq V] {F : Finset (V × V)} {u v : V}
    (p : DiWalk F u v) (hnd : p.support.Nodup) :
    ∀ (x : V), x ∈ p.support →
    ∃ q : DiWalk F x v, q.support.Nodup ∧ ∀ e ∈ q.arcs, e ∈ p.arcs := by
  induction p with
  | nil u =>
    intro x hx
    simp only [support, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil u, hnd, fun _ h => h⟩
  | cons (u := u) (w := w) h rest ih =>
    intro x hx
    by_cases hxu : x = u
    · subst hxu
      exact ⟨.cons h rest, hnd, fun _ he => he⟩
    · simp only [support, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact absurd rfl hxu
      · simp only [support, List.nodup_cons] at hnd
        rcases ih hnd.2 x hx' with ⟨q, hq_nd, hq_arcs⟩
        exact ⟨q, hq_nd, fun e he => List.mem_cons_of_mem _ (hq_arcs e he)⟩

/-- Every directed walk contains a simple directed path (`support.Nodup`). -/
lemma exists_simple {V : Type*} [DecidableEq V] {F : Finset (V × V)} {u v : V}
    (p : DiWalk F u v) :
    ∃ q : DiWalk F u v, q.support.Nodup ∧ ∀ e ∈ q.arcs, e ∈ p.arcs := by
  induction p with
  | nil u =>
    exact ⟨.nil u, by simp [support], fun _ h => h⟩
  | cons (u := u) (w := w) h rest ih =>
    rcases ih with ⟨q, hq_nd, hq_arcs⟩
    by_cases hu : u ∈ q.support
    · rcases q.dropFrom_nodup hq_nd u hu with ⟨q', hq'_nd, hq'_arcs⟩
      exact ⟨q', hq'_nd, fun e he => List.mem_cons_of_mem _ (hq_arcs e (hq'_arcs e he))⟩
    · refine ⟨.cons h q, ?_, ?_⟩
      · simp only [support, List.nodup_cons]
        exact ⟨hu, hq_nd⟩
      · intro e he
        simp only [arcs, List.mem_cons] at he
        rcases he with rfl | he'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hq_arcs e he')

end DiWalk

lemma sum_outDeg_eq_card_filter {V : Type*} [DecidableEq V]
    (F : Finset (V × V)) (S : Finset V) :
    ∑ x ∈ S, outDeg F x = (F.filter fun e => e.1 ∈ S).card := by
  unfold outDeg
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hxS, heF, rfl⟩
      exact ⟨heF, hxS⟩
    · rintro ⟨heF, heS⟩
      exact ⟨e.1, heS, heF, rfl⟩
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter] at he1 he2
    exact hxy (he1.2.symm.trans he2.2)

lemma sum_inDeg_eq_card_filter {V : Type*} [DecidableEq V]
    (F : Finset (V × V)) (S : Finset V) :
    ∑ x ∈ S, inDeg F x = (F.filter fun e => e.2 ∈ S).card := by
  unfold inDeg
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hxS, heF, rfl⟩
      exact ⟨heF, hxS⟩
    · rintro ⟨heF, heS⟩
      exact ⟨e.2, heS, heF, rfl⟩
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter] at he1 he2
    exact hxy (he1.2.symm.trans he2.2)

/-- Exact finite-digraph cut handshaking identity on any vertex subset `S`. -/
theorem digraph_cut_handshaking {V : Type*} [DecidableEq V]
    (F : Finset (V × V)) (S : Finset V) :
    (∑ x ∈ S, outDeg F x) + (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card =
      (∑ x ∈ S, inDeg F x) + (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card := by
  rw [sum_outDeg_eq_card_filter, sum_inDeg_eq_card_filter]
  have h1 := Finset.filter_card_add_filter_neg_card_eq_card
    (s := F.filter fun e => e.1 ∈ S) (p := fun e => e.2 ∈ S)
  have h2 := Finset.filter_card_add_filter_neg_card_eq_card
    (s := F.filter fun e => e.2 ∈ S) (p := fun e => e.1 ∈ S)
  have heq1 : ((F.filter fun e => e.1 ∈ S).filter fun e => e.2 ∈ S) =
      ((F.filter fun e => e.2 ∈ S).filter fun e => e.1 ∈ S) := by
    ext e; simp [and_comm]
  have heq2 : ((F.filter fun e => e.1 ∈ S).filter fun e => e.2 ∉ S) =
      (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S) := by
    ext e; simp [and_assoc]
  have heq3 : ((F.filter fun e => e.2 ∈ S).filter fun e => e.1 ∉ S) =
      (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S) := by
    ext e; simp [and_comm, and_assoc]
  rw [heq2] at h1
  rw [heq3, ← heq1] at h2
  omega

/-- Flow-peeling reachability lemma: if `u` has strictly positive net out-degree in `F`
    and every vertex `w ∉ {u, v}` is balanced (`outDeg = inDeg`), then `v` is reachable from `u`. -/
theorem diReach_of_excess_outDeg {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (V × V)) {u v : V}
    (hu : inDeg F u < outDeg F u)
    (hbal : ∀ w : V, w ≠ u → w ≠ v → outDeg F w = inDeg F w) :
    DiReach F u v := by
  classical
  by_contra hnr
  let S : Finset V := Finset.univ.filter fun x => DiReach F u x
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨.nil u⟩⟩
  have hvS : v ∉ S := fun hv => hnr (Finset.mem_filter.mp hv).2
  have hout0 : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab ⟨haS, hbS⟩
    rcases (Finset.mem_filter.mp haS).2 with ⟨wa⟩
    exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨wa.append (.cons hab (.nil b))⟩⟩)
  have hhand := digraph_cut_handshaking F S
  rw [hout0, add_zero] at hhand
  have hsum_lt : ∑ x ∈ S, inDeg F x < ∑ x ∈ S, outDeg F x := by
    refine Finset.sum_lt_sum ?_ ⟨u, huS, hu⟩
    intro x hxS
    by_cases hxu : x = u
    · subst hxu; omega
    · have hxv : x ≠ v := fun h => hvS (h ▸ hxS)
      have := hbal x hxu hxv
      omega
  omega

lemma outDeg_erase {V : Type*} [DecidableEq V] (F : Finset (V × V)) {a b : V}
    (hab : (a, b) ∈ F) (x : V) :
    outDeg (F.erase (a, b)) x + (if x = a then 1 else 0) = outDeg F x := by
  unfold outDeg
  by_cases hxa : x = a
  · subst hxa
    have hmem : (x, b) ∈ F.filter fun e => e.1 = x := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have heq : (F.erase (x, b)).filter (fun e => e.1 = x) =
        (F.filter fun e => e.1 = x).erase (x, b) := by
      ext e; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ (F.filter fun e => e.1 = x).card := Finset.card_pos.mpr ⟨(x, b), hmem⟩
    simp; omega
  · have heq : (F.erase (a, b)).filter (fun e => e.1 = x) = F.filter fun e => e.1 = x := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hmem, rfl⟩
        exact ⟨⟨fun h => hxa h.1, hmem⟩, rfl⟩
    rw [heq]; simp [hxa]

lemma inDeg_erase {V : Type*} [DecidableEq V] (F : Finset (V × V)) {a b : V}
    (hab : (a, b) ∈ F) (x : V) :
    inDeg (F.erase (a, b)) x + (if x = b then 1 else 0) = inDeg F x := by
  unfold inDeg
  by_cases hxb : x = b
  · subst hxb
    have hmem : (a, x) ∈ F.filter fun e => e.2 = x := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have heq : (F.erase (a, x)).filter (fun e => e.2 = x) =
        (F.filter fun e => e.2 = x).erase (a, x) := by
      ext e; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ (F.filter fun e => e.2 = x).card := Finset.card_pos.mpr ⟨(a, x), hmem⟩
    simp; omega
  · have heq : (F.erase (a, b)).filter (fun e => e.2 = x) = F.filter fun e => e.2 = x := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hmem, rfl⟩
        exact ⟨⟨fun h => hxb h.2, hmem⟩, rfl⟩
    rw [heq]; simp [hxb]

lemma diWalk_arcs_degree_balance {V : Type*} [DecidableEq V] {F : Finset (V × V)}
    {u v : V} (p : DiWalk F u v) (hnd : p.arcs.Nodup) (x : V) :
    outDeg p.arcs.toFinset x + (if x = v then 1 else 0) =
      inDeg p.arcs.toFinset x + (if x = u then 1 else 0) := by
  induction p with
  | nil u =>
    simp [DiWalk.arcs, outDeg, inDeg]
  | cons (u := u) (w := w) _ rest ih =>
    simp only [DiWalk.arcs, List.nodup_cons] at hnd
    have hnotmem : (u, w) ∉ rest.arcs.toFinset := by simpa using hnd.1
    have hto : (DiWalk.cons _ rest).arcs.toFinset = insert (u, w) rest.arcs.toFinset := by
      simp [DiWalk.arcs]
    have her : (insert (u, w) rest.arcs.toFinset).erase (u, w) = rest.arcs.toFinset :=
      Finset.erase_insert hnotmem
    have hout := outDeg_erase (insert (u, w) rest.arcs.toFinset) (Finset.mem_insert_self _ _) x
    have hin := inDeg_erase (insert (u, w) rest.arcs.toFinset) (Finset.mem_insert_self _ _) x
    rw [her] at hout hin
    have ihx := ih hnd.2
    rw [hto]
    split_ifs at hout hin ihx ⊢ <;> omega

lemma outDeg_sdiff {V : Type*} [DecidableEq V] (F P : Finset (V × V)) (hsub : P ⊆ F) (x : V) :
    outDeg (F \ P) x + outDeg P x = outDeg F x := by
  unfold outDeg
  have hdisj : Disjoint ((F \ P).filter fun e => e.1 = x) (P.filter fun e => e.1 = x) :=
    Finset.disjoint_filter_filter Finset.sdiff_disjoint
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨heF, _⟩, hx⟩ | ⟨heP, hx⟩)
    · exact ⟨heF, hx⟩
    · exact ⟨hsub heP, hx⟩
  · rintro ⟨heF, hx⟩
    by_cases heP : e ∈ P
    · exact Or.inr ⟨heP, hx⟩
    · exact Or.inl ⟨⟨heF, heP⟩, hx⟩

lemma inDeg_sdiff {V : Type*} [DecidableEq V] (F P : Finset (V × V)) (hsub : P ⊆ F) (x : V) :
    inDeg (F \ P) x + inDeg P x = inDeg F x := by
  unfold inDeg
  have hdisj : Disjoint ((F \ P).filter fun e => e.2 = x) (P.filter fun e => e.2 = x) :=
    Finset.disjoint_filter_filter Finset.sdiff_disjoint
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨heF, _⟩, hx⟩ | ⟨heP, hx⟩)
    · exact ⟨heF, hx⟩
    · exact ⟨hsub heP, hx⟩
  · rintro ⟨heF, hx⟩
    by_cases heP : e ∈ P
    · exact Or.inr ⟨heP, hx⟩
    · exact Or.inl ⟨⟨heF, heP⟩, hx⟩

/-- Residual-digraph reachability: in any 2-edge-connected graph `G`, for any anti-parallel-free
    unit `u`-`v` flow `P` (`P ⊆ G`), `v` is reachable from `u` in `Res G P = G \ P`. -/
theorem diReach_residual_of_twoEdgeConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsKEdgeConn G 2) {u v : V} (huv : u ≠ v)
    (P : Finset (V × V))
    (hP_adj : ∀ e ∈ P, G.Adj e.1 e.2)
    (hP_anti : ∀ e ∈ P, (e.2, e.1) ∉ P)
    (hP_bal : ∀ x : V, outDeg P x + (if x = v then 1 else 0) =
        inDeg P x + (if x = u then 1 else 0)) :
    DiReach (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2 ∧ e ∉ P) u v := by
  classical
  set R : Finset (V × V) := Finset.univ.filter fun e => G.Adj e.1 e.2 ∧ e ∉ P
  by_contra hnr
  let S : Finset V := Finset.univ.filter fun x => DiReach R u x
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨.nil u⟩⟩
  have hvS : v ∉ S := fun hv => hnr (Finset.mem_filter.mp hv).2
  have hSne : S.Nonempty := ⟨u, huS⟩
  have hScne : Sᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr hvS⟩
  have hcut2 : 2 ≤ (CutEdges G S).card := h2 S hSne hScne
  have hcut_sub : CutEdges G S ⊆ P.filter fun e => e.1 ∈ S ∧ e.2 ∉ S := by
    intro ⟨a, b⟩ hab
    simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
    simp only [Finset.mem_filter]
    refine ⟨?_, hab.1.1, hab.1.2⟩
    by_contra hnotP
    have habR : (a, b) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2, hnotP⟩
    rcases (Finset.mem_filter.mp hab.1.1).2 with ⟨wa⟩
    exact hab.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨wa.append (.cons habR (.nil b))⟩⟩)
  have hPin0 : (P.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab ⟨haS, hbS⟩
    have hba_notP : (b, a) ∉ P := hP_anti (a, b) hab
    have hba_adj : G.Adj b a := (hP_adj (a, b) hab).symm
    have hbaR : (b, a) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba_adj, hba_notP⟩
    rcases (Finset.mem_filter.mp hbS).2 with ⟨wb⟩
    exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨wb.append (.cons hbaR (.nil a))⟩⟩)
  have hhand := digraph_cut_handshaking P S
  rw [hPin0, add_zero] at hhand
  have hsum_bal : ∑ x ∈ S, outDeg P x = (∑ x ∈ S, inDeg P x) + 1 := by
    have h1 : ∑ x ∈ S, (outDeg P x + if x = v then 1 else 0) =
        ∑ x ∈ S, (inDeg P x + if x = u then 1 else 0) :=
      Finset.sum_congr rfl fun x _ => hP_bal x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hv_sum : ∑ x ∈ S, (if x = v then (1 : ℕ) else 0) = 0 := by
      simp [hvS]
    have hu_sum : ∑ x ∈ S, (if x = u then (1 : ℕ) else 0) = 1 := by
      simp [huS]
    rw [hv_sum, hu_sum] at h1
    omega
  have hPout1 : (P.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card = 1 := by omega
  have hle1 : (CutEdges G S).card ≤ 1 := by
    calc (CutEdges G S).card ≤ (P.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card :=
          Finset.card_le_card hcut_sub
      _ = 1 := hPout1
  omega

/-- Theorem 2 (Menger's 2-Edge-Disjoint Paths Theorem on Finite 2-Edge-Connected Graphs):
    Every finite 2-edge-connected simple graph `G` has two edge-disjoint simple paths between
    any two distinct vertices `u ≠ v`. -/
theorem exists_two_edgeDisjoint_paths_of_twoEdgeConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : IsKEdgeConn G 2) {u v : V} (huv : u ≠ v) :
    ∃ (p1 p2 : G.Walk u v), p1.IsPath ∧ p2.IsPath ∧ List.Disjoint p1.edges p2.edges := by
  classical
  let AG : Finset (V × V) := Finset.univ.filter fun e => G.Adj e.1 e.2
  have hAG_adj : ∀ e ∈ AG, G.Adj e.1 e.2 := fun e he => (Finset.mem_filter.mp he).2
  have hreach1 : DiReach AG u v := by
    by_contra hnr
    let S : Finset V := Finset.univ.filter fun x => DiReach AG u x
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨.nil u⟩⟩
    have hvS : v ∉ S := fun hv => hnr (Finset.mem_filter.mp hv).2
    have hcut2 : 2 ≤ (CutEdges G S).card := h2 S ⟨u, huS⟩ ⟨v, Finset.mem_compl.mpr hvS⟩
    have hne : (CutEdges G S).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨⟨a, b⟩, hab⟩
    simp only [CutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
    have habAG : (a, b) ∈ AG := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2⟩
    rcases (Finset.mem_filter.mp hab.1.1).2 with ⟨wa⟩
    exact hab.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨wa.append (.cons habAG (.nil b))⟩⟩)
  rcases hreach1 with ⟨w0⟩
  rcases w0.exists_simple with ⟨p0, hp0_nd, _⟩
  have hp0_arcs_nd : p0.arcs.Nodup := p0.arcs_nodup_of_support_nodup hp0_nd
  set P : Finset (V × V) := p0.arcs.toFinset
  have hP_adj : ∀ e ∈ P, G.Adj e.1 e.2 := fun e he =>
    hAG_adj e (p0.arcs_mem_F e (List.mem_toFinset.mp he))
  have hP_anti : ∀ e ∈ P, (e.2, e.1) ∉ P := by
    intro ⟨a, b⟩ hab hba
    have h1 : (a, b) ∈ p0.arcs := List.mem_toFinset.mp hab
    have h2' : (b, a) ∈ p0.arcs := List.mem_toFinset.mp hba
    have hno_anti : ∀ {x y : V} (r : DiWalk AG x y), r.support.Nodup →
        ∀ a b : V, (a, b) ∈ r.arcs → (b, a) ∉ r.arcs := by
      intro x y r hr
      induction r with
      | nil _ => intro a b h; simp [DiWalk.arcs] at h
      | cons (u := x) (w := w) _ rest ih =>
        intro a b h1 h2
        simp only [DiWalk.support, List.nodup_cons] at hr
        simp only [DiWalk.arcs, List.mem_cons, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | h1'
        · rcases h2 with ⟨hba1, _⟩ | h2'
          · exact hr.1 (hba1 ▸ rest.start_mem_support)
          · exact hr.1 (by
              have : ∀ {s t : V} (q : DiWalk AG s t) (e : V × V), e ∈ q.arcs → e.2 ∈ q.support := by
                intro s t q
                induction q with
                | nil _ => intro e he; simp [DiWalk.arcs] at he
                | cons (u := s) (w := w') _ rest' ih' =>
                  intro e he
                  simp only [DiWalk.arcs, List.mem_cons] at he
                  rcases he with rfl | he'
                  · exact List.mem_cons_of_mem _ rest'.start_mem_support
                  · exact List.mem_cons_of_mem _ (ih' e he')
              exact this rest (w, x) h2')
        · rcases h2 with ⟨rfl, rfl⟩ | h2'
          · exact hr.1 (rest.arc_fst_mem_support (b, a) h1')
          · exact ih hr.2 a b h1' h2'
    exact hno_anti p0 hp0_nd a b h1 h2'
  have hP_bal : ∀ x : V, outDeg P x + (if x = v then 1 else 0) =
      inDeg P x + (if x = u then 1 else 0) :=
    diWalk_arcs_degree_balance p0 hp0_arcs_nd
  have hreach2 := diReach_residual_of_twoEdgeConn G h2 huv P hP_adj hP_anti hP_bal
  rcases hreach2 with ⟨w1⟩
  rcases w1.exists_simple with ⟨q0, hq0_nd, _⟩
  have hq0_arcs_nd : q0.arcs.Nodup := q0.arcs_nodup_of_support_nodup hq0_nd
  set Q : Finset (V × V) := q0.arcs.toFinset
  have hQ_res : ∀ e ∈ Q, G.Adj e.1 e.2 ∧ e ∉ P := fun e he =>
    (Finset.mem_filter.mp (q0.arcs_mem_F e (List.mem_toFinset.mp he))).2
  have hQ_bal : ∀ x : V, outDeg Q x + (if x = v then 1 else 0) =
      inDeg Q x + (if x = u then 1 else 0) :=
    diWalk_arcs_degree_balance q0 hq0_arcs_nd
  let Pkeep : Finset (V × V) := P.filter fun e => (e.2, e.1) ∉ Q
  let Qkeep : Finset (V × V) := Q.filter fun e => (e.2, e.1) ∉ P
  let F : Finset (V × V) := Pkeep ∪ Qkeep
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro e heP heQ
    exact (hQ_res e heQ).2 heP
  have hF_disj : Disjoint Pkeep Qkeep :=
    Finset.disjoint_filter_filter hPQ_disj
  have hF_adj : ∀ e ∈ F, G.Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2'
    · exact hP_adj e (Finset.mem_filter.mp h1).1
    · exact (hQ_res e (Finset.mem_filter.mp h2').1).1
  have hQ_anti : ∀ e ∈ Q, (e.2, e.1) ∉ Q := by
    intro ⟨a, b⟩ hab hba
    have h1 : (a, b) ∈ q0.arcs := List.mem_toFinset.mp hab
    have h2' : (b, a) ∈ q0.arcs := List.mem_toFinset.mp hba
    have hno_anti : ∀ {R : Finset (V × V)} {x y : V} (r : DiWalk R x y), r.support.Nodup →
        ∀ a b : V, (a, b) ∈ r.arcs → (b, a) ∉ r.arcs := by
      intro R x y r hr
      induction r with
      | nil _ => intro a b h; simp [DiWalk.arcs] at h
      | cons (u := x) (w := w) _ rest ih =>
        intro a b h1 h2
        simp only [DiWalk.support, List.nodup_cons] at hr
        simp only [DiWalk.arcs, List.mem_cons, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | h1'
        · rcases h2 with ⟨hba1, _⟩ | h2'
          · exact hr.1 (hba1 ▸ rest.start_mem_support)
          · exact hr.1 (by
              have : ∀ {s t : V} (q : DiWalk R s t) (e : V × V), e ∈ q.arcs → e.2 ∈ q.support := by
                intro s t q
                induction q with
                | nil _ => intro e he; simp [DiWalk.arcs] at he
                | cons (u := s) (w := w') _ rest' ih' =>
                  intro e he
                  simp only [DiWalk.arcs, List.mem_cons] at he
                  rcases he with rfl | he'
                  · exact List.mem_cons_of_mem _ rest'.start_mem_support
                  · exact List.mem_cons_of_mem _ (ih' e he')
              exact this rest (w, x) h2')
        · rcases h2 with ⟨rfl, rfl⟩ | h2'
          · exact hr.1 (rest.arc_fst_mem_support (b, a) h1')
          · exact ih hr.2 a b h1' h2'
    exact hno_anti q0 hq0_nd a b h1 h2'
  have hF_anti : ∀ e ∈ F, (e.2, e.1) ∉ F := by
    intro ⟨a, b⟩ hab hba
    rcases Finset.mem_union.mp hab with h1 | h2' <;>
    rcases Finset.mem_union.mp hba with h3 | h4
    · exact hP_anti (a, b) (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h3).1
    · exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h4).1
    · exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h3).1
    · exact hQ_anti (a, b) (Finset.mem_filter.mp h2').1 (Finset.mem_filter.mp h4).1
  have hF_bal : ∀ x : V, outDeg F x + (if x = v then 2 else 0) =
      inDeg F x + (if x = u then 2 else 0) := by
    intro x
    let C1 : Finset (V × V) := P.filter fun e => (e.2, e.1) ∈ Q
    let C2 : Finset (V × V) := Q.filter fun e => (e.2, e.1) ∈ P
    have houtF : outDeg F x = outDeg Pkeep x + outDeg Qkeep x := by
      unfold outDeg F
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hF_disj)]
    have hinF : inDeg F x = inDeg Pkeep x + inDeg Qkeep x := by
      unfold inDeg F
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hF_disj)]
    have houtP : outDeg Pkeep x + outDeg C1 x = outDeg P x := by
      unfold outDeg Pkeep C1
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
    have hinP : inDeg Pkeep x + inDeg C1 x = inDeg P x := by
      unfold inDeg Pkeep C1
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
    have houtQ : outDeg Qkeep x + outDeg C2 x = outDeg Q x := by
      unfold outDeg Qkeep C2
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
    have hinQ : inDeg Qkeep x + inDeg C2 x = inDeg Q x := by
      unfold inDeg Qkeep C2
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
    have hC_out_in : outDeg C1 x = inDeg C2 x := by
      unfold outDeg inDeg C1 C2
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter] at h
        exact ⟨(b, a), by simp only [Finset.mem_filter]; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    have hC_in_out : inDeg C1 x = outDeg C2 x := by
      unfold outDeg inDeg C1 C2
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter] at h
        exact ⟨(b, a), by simp only [Finset.mem_filter]; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    have hPb := hP_bal x
    have hQb := hQ_bal x
    split_ifs at hPb hQb ⊢ <;> omega
  have hreachF1 : DiReach F u v := by
    refine diReach_of_excess_outDeg F ?_ ?_
    · have := hF_bal u; simp [huv] at this; omega
    · intro w hwu hwv; have := hF_bal w; simp [hwu, hwv] at this; omega
  rcases hreachF1 with ⟨wd1⟩
  rcases wd1.exists_simple with ⟨d1, hd1_nd, _⟩
  have hd1_arcs_nd : d1.arcs.Nodup := d1.arcs_nodup_of_support_nodup hd1_nd
  set D1 : Finset (V × V) := d1.arcs.toFinset
  have hD1_sub : D1 ⊆ F := fun e he => d1.arcs_mem_F e (List.mem_toFinset.mp he)
  set F2 : Finset (V × V) := F \ D1
  have hF2_adj : ∀ e ∈ F2, G.Adj e.1 e.2 := fun e he => hF_adj e (Finset.mem_sdiff.mp he).1
  have hD1_bal := diWalk_arcs_degree_balance d1 hd1_arcs_nd
  have hreachF2 : DiReach F2 u v := by
    refine diReach_of_excess_outDeg F2 ?_ ?_
    · have hbF := hF_bal u
      have hb1 := hD1_bal u
      have ho := outDeg_sdiff F D1 hD1_sub u
      have hi := inDeg_sdiff F D1 hD1_sub u
      simp [huv] at hbF hb1
      omega
    · intro w hwu hwv
      have hbF := hF_bal w
      have hb1 := hD1_bal w
      have ho := outDeg_sdiff F D1 hD1_sub w
      have hi := inDeg_sdiff F D1 hD1_sub w
      simp [hwu, hwv] at hbF hb1
      omega
  rcases hreachF2 with ⟨wd2⟩
  rcases wd2.exists_simple with ⟨d2, hd2_nd, _⟩
  refine ⟨d1.toWalk hF_adj, d2.toWalk hF2_adj, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, d1.toWalk_support hF_adj]; exact hd1_nd
  · rw [SimpleGraph.Walk.isPath_def, d2.toWalk_support hF2_adj]; exact hd2_nd
  · intro e he1 he2
    rcases d1.toWalk_edges_mem hF_adj e he1 with ⟨a1, ha1, rfl⟩
    rcases d2.toWalk_edges_mem hF2_adj s(a1.1, a1.2) he2 with ⟨a2, ha2, hEq⟩
    have ha1_D1 : a1 ∈ D1 := List.mem_toFinset.mpr ha1
    have ha2_F2 : a2 ∈ F2 := d2.arcs_mem_F a2 ha2
    have ha2_F : a2 ∈ F := (Finset.mem_sdiff.mp ha2_F2).1
    have ha2_notD1 : a2 ∉ D1 := (Finset.mem_sdiff.mp ha2_F2).2
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · have : a2 = a1 := Prod.ext h1 h2'
      exact ha2_notD1 (this ▸ ha1_D1)
    · have : a2 = (a1.2, a1.1) := Prod.ext h1 h2'
      exact hF_anti a1 (hD1_sub ha1_D1) (this ▸ ha2_F)

/-- Theorem 3 (Bridge 1 Unconditional Closure):
    In `G = H - e` for ANY 3-edge-connected cubic graph `H` and ANY edge `e = s(u, v)`,
    there unconditionally exists a simple cycle `C` in `G` containing BOTH `u` and `v`. -/
theorem near2_exists_uv_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : IsCubic H) (h3 : IsKEdgeConn H 3) {u v : V} (huv : H.Adj u v) :
    ∃ p : (H.deleteEdges {s(u, v)}).Walk u u,
      p.IsCycle ∧ u ∈ p.support ∧ v ∈ p.support := by
  classical
  set G := H.deleteEdges {s(u, v)} with hGdef
  have hnear : IsNear2 G u v := by
    rw [hGdef]
    exact cubic_deleteEdge_isNear2 H hH huv
  have hsub : ∀ w : V, G.degree w ≤ 3 := by
    intro w
    by_cases hwu : w = u
    · subst hwu; have := hnear.2.2.1; omega
    · by_cases hwv : w = v
      · subst hwv; have := hnear.2.2.2.1; omega
      · have := hnear.2.2.2.2 w hwu hwv; omega
  have h2 : IsKEdgeConn G 2 := by
    rw [hGdef]
    exact near2_isTwoEdgeConn H h3 huv
  rcases exists_two_edgeDisjoint_paths_of_twoEdgeConn G h2 hnear.1 with
    ⟨p1, p2, hp1, hp2, hed⟩
  have hlen1 : 2 ≤ p1.length := by
    cases p1 with
    | nil => exact absurd rfl hnear.1
    | cons h1 rest1 =>
      cases rest1 with
      | nil => exact absurd h1 hnear.2.1
      | cons _ _ => simp
  have hlen2 : 2 ≤ p2.length := by
    cases p2 with
    | nil => exact absurd rfl hnear.1
    | cons h2' rest2 =>
      cases rest2 with
      | nil => exact absurd h2' hnear.2.1
      | cons _ _ => simp
  have hcyc := subcubic_uv_cycle_of_edgeDisjoint_paths G hsub p1 p2 hp1 hp2 hed (by omega)
  exact ⟨p1.append p2.reverse, hcyc⟩

/-! ### Section 3: Bridge 2 — Interlacing Chord-Pair & Tripod 4-Branch `MultiSlotChain` Engine -/

lemma support_tail_append {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  rw [SimpleGraph.Walk.support_append,
    List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil p)]

lemma nodup_append_tail {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c)
    (hp : p.support.tail.Nodup) (hq : q.support.tail.Nodup)
    (hd : List.Disjoint p.support.tail q.support.tail) :
    (p.append q).support.tail.Nodup := by
  rw [support_tail_append]
  exact List.nodup_append.mpr ⟨hp, hq, hd⟩

lemma mem_reverse_support_tail_imp {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {x : V} (hx : x ∈ p.reverse.support.tail) :
    x = a ∨ x ∈ p.support.tail := by
  have hmem : x ∈ p.support := by
    have := List.mem_of_mem_tail hx
    simpa [SimpleGraph.Walk.support_reverse] using this
  have hcons : p.support = a :: p.support.tail := by cases p <;> rfl
  rw [hcons, List.mem_cons] at hmem
  exact hmem

lemma not_end_mem_reverse_support_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : b ∉ p.reverse.support.tail := by
  have hnd := hp.reverse.support_nodup
  have hcons : p.reverse.support = b :: p.reverse.support.tail := by
    generalize p.reverse = r
    cases r <;> rfl
  rw [hcons, List.nodup_cons] at hnd
  exact hnd.1

/-- Theorem 4 (Interlacing Chord-Pair / Bridge-Pair 4-Branch `MultiSlotChain` Extraction):
    Given a cycle decomposed into four consecutive arcs `w1 : a1 → a2`, `w2 : a2 → b1`,
    `w3 : b1 → b2`, `w4 : b2 → a1`, plus ANY two internally disjoint interlacing paths/chords
    `q1 : a1 → b1` and `q2 : a2 → b2`, the 4-branch slot
      `[w1 ++ w2 ++ w3, q1 ++ w3, w1 ++ q2, q1 ++ w2.reverse ++ q2]`
    forms an `IsDisjoint` `MultiSlotChain` with `w4`, realizing ALL 4 cycle lengths
    `{d1+d2+d3+d4, p1+d3+d4, d1+p2+d4, p1+d2+p2+d4}` (strictly breaking Wave 12's 1-chord wall). -/
theorem interlacing_pair_creates_four_branch_slot {V : Type*} {G : SimpleGraph V}
    {a1 a2 b1 b2 : V}
    (w1 : G.Walk a1 a2) (w2 : G.Walk a2 b1) (w3 : G.Walk b1 b2) (w4 : G.Walk b2 a1)
    (q1 : G.Walk a1 b1) (q2 : G.Walk a2 b2)
    (hw1 : w1.IsPath) (hw2 : w2.IsPath) (hw3 : w3.IsPath) (hw4 : w4.IsPath)
    (hq1 : q1.IsPath) (hq2 : q2.IsPath)
    (hd12 : List.Disjoint w1.support.tail w2.support.tail)
    (hd13 : List.Disjoint w1.support.tail w3.support.tail)
    (hd14 : List.Disjoint w1.support.tail w4.support.tail)
    (hd23 : List.Disjoint w2.support.tail w3.support.tail)
    (hd24 : List.Disjoint w2.support.tail w4.support.tail)
    (hd34 : List.Disjoint w3.support.tail w4.support.tail)
    (hq1_w1 : List.Disjoint q1.support.tail w1.support.tail)
    (hq1_w2 : ∀ x ∈ q1.support.tail, x ∈ w2.support.tail → x = b1)
    (hq1_w3 : List.Disjoint q1.support.tail w3.support.tail)
    (hq1_w4 : List.Disjoint q1.support.tail w4.support.tail)
    (hq2_w1 : List.Disjoint q2.support.tail w1.support.tail)
    (hq2_w2 : List.Disjoint q2.support.tail w2.support.tail)
    (hq2_w3 : ∀ x ∈ q2.support.tail, x ∈ w3.support.tail → x = b2)
    (hq2_w4 : List.Disjoint q2.support.tail w4.support.tail)
    (hq12 : List.Disjoint q1.support.tail q2.support.tail)
    (ha2_ne_a1 : a2 ∉ w4.support.tail) :
    let alts : List (G.Walk a1 b2) :=
      [w1.append (w2.append w3), q1.append w3, w1.append q2, q1.append (w2.reverse.append q2)]
    let ring : MultiSlotChain G a1 a1 :=
      MultiSlotChain.cons alts (MultiSlotChain.cons [w4] (MultiSlotChain.nil a1))
    ring.IsDisjoint ∧
      ring.lenLists =
        [[w1.length + (w2.length + w3.length),
          q1.length + w3.length,
          w1.length + q2.length,
          q1.length + (w2.length + q2.length)],
         [w4.length]] := by
  dsimp only
  have ht1 : w1.support.tail.Nodup := hw1.support_nodup.sublist (List.tail_sublist _)
  have ht2 : w2.support.tail.Nodup := hw2.support_nodup.sublist (List.tail_sublist _)
  have ht2r : w2.reverse.support.tail.Nodup := hw2.reverse.support_nodup.sublist (List.tail_sublist _)
  have ht3 : w3.support.tail.Nodup := hw3.support_nodup.sublist (List.tail_sublist _)
  have ht4 : w4.support.tail.Nodup := hw4.support_nodup.sublist (List.tail_sublist _)
  have htq1 : q1.support.tail.Nodup := hq1.support_nodup.sublist (List.tail_sublist _)
  have htq2 : q2.support.tail.Nodup := hq2.support_nodup.sublist (List.tail_sublist _)
  have ha2_not_q1 : a2 ∉ q1.support.tail := by
    intro h
    have ha2_w1 : a2 ∈ w1.support.tail := by
      cases w1 with
      | nil =>
        have hnd := hq1.support_nodup
        have hcons : q1.support = a1 :: q1.support.tail := by cases q1 <;> rfl
        rw [hcons, List.nodup_cons] at hnd
        exact absurd h hnd.1
      | cons _ rest =>
        simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support]
    exact hq1_w1 h ha2_w1
  have ha2_not_q2 : a2 ∉ q2.support.tail := by
    have hnd := hq2.support_nodup
    have hcons : q2.support = a2 :: q2.support.tail := by cases q2 <;> rfl
    rw [hcons, List.nodup_cons] at hnd
    exact hnd.1
  have hd_q1_w2r : List.Disjoint q1.support.tail w2.reverse.support.tail := by
    intro x hx1 hx2
    rcases mem_reverse_support_tail_imp w2 hx2 with rfl | hxw2
    · exact ha2_not_q1 hx1
    · have hxb1 := hq1_w2 x hx1 hxw2
      subst hxb1
      exact not_end_mem_reverse_support_tail w2 hw2 hx2
  have hd_w2r_q2 : List.Disjoint w2.reverse.support.tail q2.support.tail := by
    intro x hx1 hx2
    rcases mem_reverse_support_tail_imp w2 hx1 with rfl | hxw2
    · exact ha2_not_q2 hx2
    · exact hq2_w2 hx2 hxw2
  have hd_w2r_w4 : List.Disjoint w2.reverse.support.tail w4.support.tail := by
    intro x hx1 hx4
    rcases mem_reverse_support_tail_imp w2 hx1 with rfl | hxw2
    · exact ha2_ne_a1 hx4
    · exact hd24 hxw2 hx4
  refine ⟨⟨?_, ?_, trivial⟩, ?_⟩
  · intro p hp
    simp only [MultiSlotChain.tailVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨nodup_append_tail w1 (w2.append w3) ht1
        (nodup_append_tail w2 w3 ht2 ht3 hd23) ?_, ?_⟩
      · rw [support_tail_append]
        exact List.disjoint_append_right.mpr ⟨hd12, hd13⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr ⟨hd14, List.disjoint_append_left.mpr ⟨hd24, hd34⟩⟩
    · exact ⟨nodup_append_tail q1 w3 htq1 ht3 hq1_w3, by
        rw [support_tail_append]
        exact List.disjoint_append_left.mpr ⟨hq1_w4, hd34⟩⟩
    · exact ⟨nodup_append_tail w1 q2 ht1 htq2 hq2_w1.symm, by
        rw [support_tail_append]
        exact List.disjoint_append_left.mpr ⟨hd14, hq2_w4⟩⟩
    · refine ⟨nodup_append_tail q1 (w2.reverse.append q2) htq1
        (nodup_append_tail w2.reverse q2 ht2r htq2 hd_w2r_q2) ?_, ?_⟩
      · rw [support_tail_append]
        exact List.disjoint_append_right.mpr ⟨hd_q1_w2r, hq12⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr ⟨hq1_w4, List.disjoint_append_left.mpr ⟨hd_w2r_w4, hq2_w4⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨ht4, by simp [MultiSlotChain.tailVerts]⟩
  · simp [MultiSlotChain.lenLists, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]

/-- Theorem 5 (Full 7-Cycle `K_4`-Subdivision Spectrum & Crossing-Cycle Switching):
    Any interlacing pair `q1 : a1 → b1`, `q2 : a2 → b2` on a cycle `w1 ++ w2 ++ w3 ++ w4`
    (with `w1, w2, w3, w4, q1, q2` positive-length paths) produces ALL 7 simple cycles:
    the base cycle `d1+d2+d3+d4`, the four 1-chord/bridge cycles, AND both crossing/Möbius
    cycles `d1+d3+p1+p2` and `d2+d4+p1+p2`. -/
theorem k4_subdivision_seven_cycles {V : Type*} {G : SimpleGraph V}
    {a1 a2 b1 b2 : V}
    (w1 : G.Walk a1 a2) (w2 : G.Walk a2 b1) (w3 : G.Walk b1 b2) (w4 : G.Walk b2 a1)
    (q1 : G.Walk a1 b1) (q2 : G.Walk a2 b2)
    (hw1 : w1.IsPath) (hw2 : w2.IsPath) (hw3 : w3.IsPath) (hw4 : w4.IsPath)
    (hq1 : q1.IsPath) (hq2 : q2.IsPath)
    (hl1 : 1 ≤ w1.length) (hl2 : 1 ≤ w2.length) (hl3 : 1 ≤ w3.length) (hl4 : 1 ≤ w4.length)
    (hp1 : 1 ≤ q1.length) (hp2 : 1 ≤ q2.length)
    (hd12 : List.Disjoint w1.support.tail w2.support.tail)
    (hd13 : List.Disjoint w1.support.tail w3.support.tail)
    (hd14 : List.Disjoint w1.support.tail w4.support.tail)
    (hd23 : List.Disjoint w2.support.tail w3.support.tail)
    (hd24 : List.Disjoint w2.support.tail w4.support.tail)
    (hd34 : List.Disjoint w3.support.tail w4.support.tail)
    (hq1_w1 : List.Disjoint q1.support.tail w1.support.tail)
    (hq1_w2 : ∀ x ∈ q1.support.tail, x ∈ w2.support.tail → x = b1)
    (hq1_w3 : List.Disjoint q1.support.tail w3.support.tail)
    (hq1_w4 : List.Disjoint q1.support.tail w4.support.tail)
    (hq2_w1 : List.Disjoint q2.support.tail w1.support.tail)
    (hq2_w2 : List.Disjoint q2.support.tail w2.support.tail)
    (hq2_w3 : ∀ x ∈ q2.support.tail, x ∈ w3.support.tail → x = b2)
    (hq2_w4 : List.Disjoint q2.support.tail w4.support.tail)
    (hq12 : List.Disjoint q1.support.tail q2.support.tail)
    (ha2_not_w4 : a2 ∉ w4.support.tail)
    (hb1_not_w1 : b1 ∉ w1.support.tail)
    (ha1_not_q2 : a1 ∉ q2.support.tail) :
    (∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = w1.length + w2.length + w3.length + w4.length) ∧
    (∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = w1.length + w2.length + q1.length) ∧
    (∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = q1.length + w3.length + w4.length) ∧
    (∃ c : G.Walk a2 a2, c.IsCycle ∧ c.length = w2.length + w3.length + q2.length) ∧
    (∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = w1.length + q2.length + w4.length) ∧
    (∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = q1.length + w2.length + q2.length + w4.length) ∧
    (∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = w1.length + q2.length + w3.length + q1.length) := by
  have hslot := interlacing_pair_creates_four_branch_slot w1 w2 w3 w4 q1 q2
    hw1 hw2 hw3 hw4 hq1 hq2 hd12 hd13 hd14 hd23 hd24 hd34
    hq1_w1 hq1_w2 hq1_w3 hq1_w4 hq2_w1 hq2_w2 hq2_w3 hq2_w4 hq12 ha2_not_w4
  set alts : List (G.Walk a1 b2) :=
    [w1.append (w2.append w3), q1.append w3, w1.append q2, q1.append (w2.reverse.append q2)]
  set ring : MultiSlotChain G a1 a1 :=
    MultiSlotChain.cons alts (MultiSlotChain.cons [w4] (MultiSlotChain.nil a1))
  have hD : ring.IsDisjoint := hslot.1
  have hL : ring.lenLists =
      [[w1.length + (w2.length + w3.length),
        q1.length + w3.length,
        w1.length + q2.length,
        q1.length + (w2.length + q2.length)],
       [w4.length]] := hslot.2
  have hmk : ∀ len : ℕ, len ∈ [w1.length + (w2.length + w3.length),
      q1.length + w3.length, w1.length + q2.length,
      q1.length + (w2.length + q2.length)] → 3 ≤ len + w4.length →
      ∃ c : G.Walk a1 a1, c.IsCycle ∧ c.length = len + w4.length := by
    intro len hmem hlen3
    have hM : MinkowskiSumOf ring.lenLists (len + w4.length) := by
      rw [hL]
      simp only [MinkowskiSumOf]
      refine ⟨len, hmem, Nat.le_add_right _ _, ?_⟩
      refine ⟨w4.length, by simp, by omega, by omega⟩
    exact MultiSlotChain.exists_cycle_of_minkowskiSum ring hD hM hlen3
  have ht1 : w1.support.tail.Nodup := hw1.support_nodup.sublist (List.tail_sublist _)
  have ht2 : w2.support.tail.Nodup := hw2.support_nodup.sublist (List.tail_sublist _)
  have ht3 : w3.support.tail.Nodup := hw3.support_nodup.sublist (List.tail_sublist _)
  have ht3r : w3.reverse.support.tail.Nodup := hw3.reverse.support_nodup.sublist (List.tail_sublist _)
  have htq1r : q1.reverse.support.tail.Nodup := hq1.reverse.support_nodup.sublist (List.tail_sublist _)
  have htq2 : q2.support.tail.Nodup := hq2.support_nodup.sublist (List.tail_sublist _)
  have htq2r : q2.reverse.support.tail.Nodup := hq2.reverse.support_nodup.sublist (List.tail_sublist _)
  have ha1_not_w1 : a1 ∉ w1.support.tail := by
    have hnd := hw1.support_nodup
    have hcons : w1.support = a1 :: w1.support.tail := by cases w1 <;> rfl
    rw [hcons, List.nodup_cons] at hnd; exact hnd.1
  have ha1_not_w2 : a1 ∉ w2.support.tail := by
    intro h
    have ha1_w4 : a1 ∈ w4.support.tail := by
      cases w4 with
      | nil => simp at hl4
      | cons _ rest => simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support]
    exact hd24 h ha1_w4
  have ha2_not_w2 : a2 ∉ w2.support.tail := by
    have hnd := hw2.support_nodup
    have hcons : w2.support = a2 :: w2.support.tail := by cases w2 <;> rfl
    rw [hcons, List.nodup_cons] at hnd; exact hnd.1
  have ha2_not_w3 : a2 ∉ w3.support.tail := by
    intro h
    have ha2_w1 : a2 ∈ w1.support.tail := by
      cases w1 with
      | nil => simp at hl1
      | cons _ rest => simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support]
    exact hd13 ha2_w1 h
  have ha1_not_w3 : a1 ∉ w3.support.tail := by
    intro h
    have ha1_w4 : a1 ∈ w4.support.tail := by
      cases w4 with
      | nil => simp at hl4
      | cons _ rest => simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support]
    exact hd34 h ha1_w4
  have hb1_not_q2 : b1 ∉ q2.support.tail := by
    intro h
    have hb1_w2 : b1 ∈ w2.support.tail := by
      cases w2 with
      | nil => simp at hl2
      | cons _ rest => simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support]
    exact hq2_w2 h hb1_w2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmk (w1.length + (w2.length + w3.length)) (by simp) (by omega) with ⟨c, hc, hlen⟩
    exact ⟨c, hc, by omega⟩
  · let c := (w1.append w2).append q1.reverse
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail (w1.append w2) q1.reverse
        (nodup_append_tail w1 w2 ht1 ht2 hd12) htq1r ?_
      rw [support_tail_append]
      intro x hx hxr
      rcases mem_reverse_support_tail_imp q1 hxr with rfl | hxq1
      · rcases List.mem_append.mp hx with h1 | h2
        · exact ha1_not_w1 h1
        · exact ha1_not_w2 h2
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hq1_w1 hxq1 h1
        · have hxb1 := hq1_w2 x hxq1 h2
          subst hxb1
          exact not_end_mem_reverse_support_tail q1 hq1 hxr
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · rcases hmk (q1.length + w3.length) (by simp) (by omega) with ⟨c, hc, hlen⟩
    exact ⟨c, hc, by omega⟩
  · let c := (w2.append w3).append q2.reverse
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail (w2.append w3) q2.reverse
        (nodup_append_tail w2 w3 ht2 ht3 hd23) htq2r ?_
      rw [support_tail_append]
      intro x hx hxr
      rcases mem_reverse_support_tail_imp q2 hxr with rfl | hxq2
      · rcases List.mem_append.mp hx with h1 | h2
        · exact ha2_not_w2 h1
        · exact ha2_not_w3 h2
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hq2_w2 hxq2 h1
        · have hxb2 := hq2_w3 x hxq2 h2
          subst hxb2
          exact not_end_mem_reverse_support_tail q2 hq2 hxr
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · rcases hmk (w1.length + q2.length) (by simp) (by omega) with ⟨c, hc, hlen⟩
    exact ⟨c, hc, by omega⟩
  · rcases hmk (q1.length + (w2.length + q2.length)) (by simp) (by omega) with ⟨c, hc, hlen⟩
    exact ⟨c, hc, by omega⟩
  · let c := (w1.append q2).append (w3.reverse.append q1.reverse)
    have hd_w3r_q1r : List.Disjoint w3.reverse.support.tail q1.reverse.support.tail := by
      intro x hx1 hx2
      rcases mem_reverse_support_tail_imp w3 hx1 with rfl | hxw3
      · exact not_end_mem_reverse_support_tail q1 hq1 hx2
      · rcases mem_reverse_support_tail_imp q1 hx2 with rfl | hxq1
        · exact ha1_not_w3 hxw3
        · exact hq1_w3 hxq1 hxw3
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail (w1.append q2) (w3.reverse.append q1.reverse)
        (nodup_append_tail w1 q2 ht1 htq2 hq2_w1.symm)
        (nodup_append_tail w3.reverse q1.reverse ht3r htq1r hd_w3r_q1r) ?_
      rw [support_tail_append, support_tail_append]
      intro x hxL hxR
      rcases List.mem_append.mp hxL with hxw1 | hxq2 <;>
      rcases List.mem_append.mp hxR with hxw3r | hxq1r
      · rcases mem_reverse_support_tail_imp w3 hxw3r with rfl | hxw3
        · exact hb1_not_w1 hxw1
        · exact hd13 hxw1 hxw3
      · rcases mem_reverse_support_tail_imp q1 hxq1r with rfl | hxq1
        · exact ha1_not_w1 hxw1
        · exact hq1_w1 hxq1 hxw1
      · rcases mem_reverse_support_tail_imp w3 hxw3r with rfl | hxw3
        · exact hb1_not_q2 hxq2
        · have hxb2 := hq2_w3 x hxq2 hxw3
          subst hxb2
          exact not_end_mem_reverse_support_tail w3 hw3 hxw3r
      · rcases mem_reverse_support_tail_imp q1 hxq1r with rfl | hxq1
        · exact ha1_not_q2 hxq2
        · exact hq12 hxq1 hxq2
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega

/-- Theorem 6 (3-Attachment Non-Chord Bridge Tripod 4-Branch `MultiSlotChain` Extraction):
    In the non-Hamiltonian regime, any non-chord bridge with 3 attachments `x1, x2, x3`
    on a cycle `w1 ++ w2 ++ w3` and a tripod `(r1, r2, r3)` meeting at center `c` yields
    a 4-branch `IsDisjoint` `MultiSlotChain` slot with lengths
    `[d1 + d2, len(r1) + len(r3), d1 + len(r2) + len(r3), len(r1) + len(r2) + d2]`. -/
theorem tripod_bridge_creates_four_branch_slot {V : Type*} {G : SimpleGraph V}
    {x1 x2 x3 c : V}
    (w1 : G.Walk x1 x2) (w2 : G.Walk x2 x3) (w3 : G.Walk x3 x1)
    (r1 : G.Walk x1 c) (r2 : G.Walk x2 c) (r3 : G.Walk x3 c)
    (hw1 : w1.IsPath) (hw2 : w2.IsPath) (hw3 : w3.IsPath)
    (hr1 : r1.IsPath) (hr2 : r2.IsPath) (hr3 : r3.IsPath)
    (hd12 : List.Disjoint w1.support.tail w2.support.tail)
    (hd13 : List.Disjoint w1.support.tail w3.support.tail)
    (hd23 : List.Disjoint w2.support.tail w3.support.tail)
    (hr1_w : ∀ z ∈ r1.support.tail, z ∉ w1.support.tail ∧ z ∉ w2.support.tail ∧ z ∉ w3.support.tail)
    (hr2_w : ∀ z ∈ r2.support.tail, z ∉ w1.support.tail ∧ z ∉ w2.support.tail ∧ z ∉ w3.support.tail)
    (hr3_w : ∀ z ∈ r3.support.tail, z ∉ w1.support.tail ∧ z ∉ w2.support.tail ∧ z ∉ w3.support.tail)
    (hr12 : ∀ z ∈ r1.support.tail, z ∈ r2.support.tail → z = c)
    (hr13 : ∀ z ∈ r1.support.tail, z ∈ r3.support.tail → z = c)
    (hr23 : ∀ z ∈ r2.support.tail, z ∈ r3.support.tail → z = c)
    (hx2_not_w3 : x2 ∉ w3.support.tail)
    (hx3_not_w3 : x3 ∉ w3.support.tail)
    (hx3_not_w1 : x3 ∉ w1.support.tail)
    (hx3_not_r1 : x3 ∉ r1.support.tail)
    (hx3_not_r2 : x3 ∉ r2.support.tail)
    (hx2_not_r1 : x2 ∉ r1.support.tail) :
    let alts : List (G.Walk x1 x3) :=
      [w1.append w2,
       r1.append r3.reverse,
       w1.append (r2.append r3.reverse),
       r1.append (r2.reverse.append w2)]
    let ring : MultiSlotChain G x1 x1 :=
      MultiSlotChain.cons alts (MultiSlotChain.cons [w3] (MultiSlotChain.nil x1))
    ring.IsDisjoint ∧
      ring.lenLists =
        [[w1.length + w2.length,
          r1.length + r3.length,
          w1.length + (r2.length + r3.length),
          r1.length + (r2.length + w2.length)],
         [w3.length]] := by
  dsimp only
  have ht1 : w1.support.tail.Nodup := hw1.support_nodup.sublist (List.tail_sublist _)
  have ht2 : w2.support.tail.Nodup := hw2.support_nodup.sublist (List.tail_sublist _)
  have ht3 : w3.support.tail.Nodup := hw3.support_nodup.sublist (List.tail_sublist _)
  have htr1 : r1.support.tail.Nodup := hr1.support_nodup.sublist (List.tail_sublist _)
  have htr2 : r2.support.tail.Nodup := hr2.support_nodup.sublist (List.tail_sublist _)
  have htr2r : r2.reverse.support.tail.Nodup := hr2.reverse.support_nodup.sublist (List.tail_sublist _)
  have htr3r : r3.reverse.support.tail.Nodup := hr3.reverse.support_nodup.sublist (List.tail_sublist _)
  have hd_r1_r3r : List.Disjoint r1.support.tail r3.reverse.support.tail := by
    intro z hz1 hz3
    rcases mem_reverse_support_tail_imp r3 hz3 with rfl | hzr3
    · exact hx3_not_r1 hz1
    · have hzc := hr13 z hz1 hzr3
      subst hzc
      exact not_end_mem_reverse_support_tail r3 hr3 hz3
  have hd_r2_r3r : List.Disjoint r2.support.tail r3.reverse.support.tail := by
    intro z hz2 hz3
    rcases mem_reverse_support_tail_imp r3 hz3 with rfl | hzr3
    · exact hx3_not_r2 hz2
    · have hzc := hr23 z hz2 hzr3
      subst hzc
      exact not_end_mem_reverse_support_tail r3 hr3 hz3
  have hd_r1_r2r : List.Disjoint r1.support.tail r2.reverse.support.tail := by
    intro z hz1 hz2
    rcases mem_reverse_support_tail_imp r2 hz2 with rfl | hzr2
    · exact hx2_not_r1 hz1
    · have hzc := hr12 z hz1 hzr2
      subst hzc
      exact not_end_mem_reverse_support_tail r2 hr2 hz2
  have hd_r3r_w3 : List.Disjoint r3.reverse.support.tail w3.support.tail := by
    intro z hz1 hz3
    rcases mem_reverse_support_tail_imp r3 hz1 with rfl | hzr3
    · exact hx3_not_w3 hz3
    · exact (hr3_w z hzr3).2.2 hz3
  have hd_r2r_w2 : List.Disjoint r2.reverse.support.tail w2.support.tail := by
    intro z hz1 hz2
    rcases mem_reverse_support_tail_imp r2 hz1 with rfl | hzr2
    · have hnd := hw2.support_nodup
      have hcons : w2.support = x2 :: w2.support.tail := by cases w2 <;> rfl
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hz2
    · exact (hr2_w z hzr2).2.1 hz2
  have hd_r2r_w3 : List.Disjoint r2.reverse.support.tail w3.support.tail := by
    intro z hz1 hz3
    rcases mem_reverse_support_tail_imp r2 hz1 with rfl | hzr2
    · exact hx2_not_w3 hz3
    · exact (hr2_w z hzr2).2.2 hz3
  refine ⟨⟨?_, ?_, trivial⟩, ?_⟩
  · intro p hp
    simp only [MultiSlotChain.tailVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨nodup_append_tail w1 w2 ht1 ht2 hd12, by
        rw [support_tail_append]
        exact List.disjoint_append_left.mpr ⟨hd13, hd23⟩⟩
    · exact ⟨nodup_append_tail r1 r3.reverse htr1 htr3r hd_r1_r3r, by
        rw [support_tail_append]
        exact List.disjoint_append_left.mpr ⟨fun z hz => (hr1_w z hz).2.2, hd_r3r_w3⟩⟩
    · refine ⟨nodup_append_tail w1 (r2.append r3.reverse) ht1
        (nodup_append_tail r2 r3.reverse htr2 htr3r hd_r2_r3r) ?_, ?_⟩
      · rw [support_tail_append]
        refine List.disjoint_append_right.mpr ⟨fun z hzw1 hzr2 => (hr2_w z hzr2).1 hzw1, ?_⟩
        intro z hzw1 hzr3r
        rcases mem_reverse_support_tail_imp r3 hzr3r with rfl | hzr3
        · exact hx3_not_w1 hzw1
        · exact (hr3_w z hzr3).1 hzw1
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr
          ⟨hd13, List.disjoint_append_left.mpr ⟨fun z hz => (hr2_w z hz).2.2, hd_r3r_w3⟩⟩
    · refine ⟨nodup_append_tail r1 (r2.reverse.append w2) htr1
        (nodup_append_tail r2.reverse w2 htr2r ht2 hd_r2r_w2) ?_, ?_⟩
      · rw [support_tail_append]
        exact List.disjoint_append_right.mpr
          ⟨hd_r1_r2r, fun z hzr1 hzw2 => (hr1_w z hzr1).2.1 hzw2⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr
          ⟨fun z hz => (hr1_w z hz).2.2, List.disjoint_append_left.mpr ⟨hd_r2r_w3, hd23⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨ht3, by simp [MultiSlotChain.tailVerts]⟩
  · simp [MultiSlotChain.lenLists, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]

/-! ### Section 4: Bridge 2 — Outerplanar Non-Interlacing Hamiltonian `Near2` `C_4`-Forcing Dichotomy -/

/-- Two chords `(a1, b1)` and `(a2, b2)` (with `a1 < b1`, `a2 < b2`) interlace on `C_n`. -/
def ChordsInterlace (a1 b1 a2 b2 : ℕ) : Prop :=
  (a1 < a2 ∧ a2 < b1 ∧ b1 < b2) ∨ (a2 < a1 ∧ a1 < b2 ∧ b2 < b1)

/-- Hamiltonian `u`-`v` cycle chord-matching data on a `Near2` graph `G` with `n ≥ 6` vertices:
    `idx : Fin n ↪ V` embeds the Hamiltonian cycle, ports are `0` and `v0` (`2 ≤ v0.val ≤ n - 2`),
    and every non-port vertex `i` has a unique chord partner `mate i` not adjacent to `i` on `C_n`. -/
structure HamNear2ChordData {V : Type*} (G : SimpleGraph V) (n : ℕ) where
  hn6 : 6 ≤ n
  idx : Fin n ↪ V
  v0 : Fin n
  hv0_lo : 2 ≤ v0.val
  hv0_hi : v0.val + 2 ≤ n
  hcyc_adj : ∀ i : Fin n, G.Adj (idx i) (idx ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
  mate : Fin n → Fin n
  hmate_adj : ∀ i : Fin n, i.val ≠ 0 → i ≠ v0 → G.Adj (idx i) (idx (mate i))
  hmate_nonport : ∀ i : Fin n, i.val ≠ 0 → i ≠ v0 → (mate i).val ≠ 0 ∧ mate i ≠ v0
  hmate_inv : ∀ i : Fin n, i.val ≠ 0 → i ≠ v0 → mate (mate i) = i
  hmate_not_self : ∀ i : Fin n, i.val ≠ 0 → i ≠ v0 → mate i ≠ i
  hmate_not_next : ∀ i : Fin n, i.val ≠ 0 → i ≠ v0 → (mate i).val ≠ (i.val + 1) % n
  hmate_not_prev : ∀ i : Fin n, i.val ≠ 0 → i ≠ v0 → i.val ≠ ((mate i).val + 1) % n

/-- Non-crossing predicate: no two chords of `D` interlace on the Hamiltonian cycle. -/
def HamNear2ChordData.IsNonCrossing {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (D : HamNear2ChordData G n) : Prop :=
  ∀ i j : Fin n, i.val ≠ 0 → i ≠ D.v0 → j.val ≠ 0 → j ≠ D.v0 →
    ¬ ChordsInterlace (min i.val (D.mate i).val) (max i.val (D.mate i).val)
                      (min j.val (D.mate j).val) (max j.val (D.mate j).val)

/-- Lemma 7a: In a non-crossing Hamiltonian `Near2` graph, NO chord can have both endpoints
    strictly inside the first open `u`-`v` arc `(0, v0)`. -/
theorem hamiltonian_near2_nonCrossing_no_intra_arc_A {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (D : HamNear2ChordData G n) (hnc : D.IsNonCrossing) :
    ∀ i : Fin n, 0 < i.val → i.val < D.v0.val → ¬ (0 < (D.mate i).val ∧ (D.mate i).val < D.v0.val) := by
  have hmain : ∀ span : ℕ, ∀ i : Fin n,
      0 < i.val → i.val < (D.mate i).val → (D.mate i).val < D.v0.val →
      (D.mate i).val - i.val = span → False := by
    intro span
    induction span using Nat.strong_induction_on with
    | _ s ih =>
      intro i hi0 hilt hltv hspan
      have hi_ne0 : i.val ≠ 0 := by omega
      have hi_nev : i ≠ D.v0 := fun h => by rw [h] at hltv; omega
      have hnot_next := D.hmate_not_next i hi_ne0 hi_nev
      have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by have := D.hv0_hi; omega)
      rw [hmod] at hnot_next
      have hgap : i.val + 2 ≤ (D.mate i).val := by omega
      let z : Fin n := ⟨i.val + 1, by have := D.hv0_hi; omega⟩
      have hz_ne0 : z.val ≠ 0 := by simp [z]
      have hz_nev : z ≠ D.v0 := fun h => by
        have := congrArg Fin.val h; simp [z] at this; omega
      have hmz_ne_z := D.hmate_not_self z hz_ne0 hz_nev
      have hmz_ne_i : D.mate z ≠ i := by
        intro h
        have h1 : z = D.mate i := by
          calc z = D.mate (D.mate z) := (D.hmate_inv z hz_ne0 hz_nev).symm
            _ = D.mate i := congrArg D.mate h
        have := congrArg Fin.val h1; simp [z] at this; omega
      have hmz_ne_mi : D.mate z ≠ D.mate i := by
        intro h
        have h1 : z = i := by
          calc z = D.mate (D.mate z) := (D.hmate_inv z hz_ne0 hz_nev).symm
            _ = D.mate (D.mate i) := congrArg D.mate h
            _ = i := D.hmate_inv i hi_ne0 hi_nev
        have := congrArg Fin.val h1; simp [z] at this
      have hnc_iz := hnc i z hi_ne0 hi_nev hz_ne0 hz_nev
      have hmin_i : min i.val (D.mate i).val = i.val := Nat.min_eq_left (by omega)
      have hmax_i : max i.val (D.mate i).val = (D.mate i).val := Nat.max_eq_right (by omega)
      rw [hmin_i, hmax_i] at hnc_iz
      by_cases hlt_low : (D.mate z).val < i.val
      · apply hnc_iz
        right
        have hmin_z : min z.val (D.mate z).val = (D.mate z).val := Nat.min_eq_right (by simp [z]; omega)
        have hmax_z : max z.val (D.mate z).val = z.val := Nat.max_eq_left (by simp [z]; omega)
        rw [hmin_z, hmax_z]; simp [z]; omega
      · by_cases hgt_hi : (D.mate i).val < (D.mate z).val
        · apply hnc_iz
          left
          have hmin_z : min z.val (D.mate z).val = z.val := Nat.min_eq_left (by simp [z]; omega)
          have hmax_z : max z.val (D.mate z).val = (D.mate z).val := Nat.max_eq_right (by simp [z]; omega)
          rw [hmin_z, hmax_z]; simp [z]; omega
        · have hmz_ne_iv : (D.mate z).val ≠ i.val := fun h => hmz_ne_i (Fin.ext h)
          have hmz_ne_miv : (D.mate z).val ≠ (D.mate i).val := fun h => hmz_ne_mi (Fin.ext h)
          have hmz_ne_zv : (D.mate z).val ≠ z.val := fun h => hmz_ne_z (Fin.ext h)
          have hmz_in : i.val < (D.mate z).val ∧ (D.mate z).val < (D.mate i).val := by omega
          by_cases hzm : z.val < (D.mate z).val
          · exact ih ((D.mate z).val - z.val) (by simp [z]; omega) z (by simp [z]) hzm (by omega) rfl
          · have hmz_lt_z : (D.mate z).val < z.val := by omega
            have hinv := D.hmate_inv z hz_ne0 hz_nev
            exact ih (z.val - (D.mate z).val) (by simp [z]; omega) (D.mate z)
              (by omega) (by rw [hinv]; exact hmz_lt_z) (by rw [hinv]; simp [z]; omega)
              (by rw [hinv])
  intro i hi0 hiv ⟨hm0, hmv⟩
  have hi_ne0 : i.val ≠ 0 := by omega
  have hi_nev : i ≠ D.v0 := fun h => by rw [h] at hiv; omega
  have hne : (D.mate i).val ≠ i.val := fun h => D.hmate_not_self i hi_ne0 hi_nev (Fin.ext h)
  by_cases hlt : i.val < (D.mate i).val
  · exact hmain ((D.mate i).val - i.val) i hi0 hlt hmv rfl
  · have hinv := D.hmate_inv i hi_ne0 hi_nev
    exact hmain (i.val - (D.mate i).val) (D.mate i) hm0 (by rw [hinv]; omega) (by rw [hinv]; omega)
      (by rw [hinv])

/-- Lemma 7b: In a non-crossing Hamiltonian `Near2` graph, NO chord can have both endpoints
    strictly inside the second open `u`-`v` arc `(v0, n)`. -/
theorem hamiltonian_near2_nonCrossing_no_intra_arc_B {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (D : HamNear2ChordData G n) (hnc : D.IsNonCrossing) :
    ∀ i : Fin n, D.v0.val < i.val → ¬ (D.v0.val < (D.mate i).val) := by
  have hmain : ∀ span : ℕ, ∀ i : Fin n,
      D.v0.val < i.val → i.val < (D.mate i).val →
      (D.mate i).val - i.val = span → False := by
    intro span
    induction span using Nat.strong_induction_on with
    | _ s ih =>
      intro i hiv hilt hspan
      have hi_ne0 : i.val ≠ 0 := by have := D.hv0_lo; omega
      have hi_nev : i ≠ D.v0 := fun h => by rw [h] at hiv; omega
      have hnot_next := D.hmate_not_next i hi_ne0 hi_nev
      have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by have := (D.mate i).isLt; omega)
      rw [hmod] at hnot_next
      have hgap : i.val + 2 ≤ (D.mate i).val := by omega
      let z : Fin n := ⟨i.val + 1, by have := (D.mate i).isLt; omega⟩
      have hz_ne0 : z.val ≠ 0 := by simp [z]
      have hz_nev : z ≠ D.v0 := fun h => by
        have := congrArg Fin.val h; simp [z] at this; omega
      have hmz_ne_z := D.hmate_not_self z hz_ne0 hz_nev
      have hmz_ne_i : D.mate z ≠ i := by
        intro h
        have h1 : z = D.mate i := by
          calc z = D.mate (D.mate z) := (D.hmate_inv z hz_ne0 hz_nev).symm
            _ = D.mate i := congrArg D.mate h
        have := congrArg Fin.val h1; simp [z] at this; omega
      have hmz_ne_mi : D.mate z ≠ D.mate i := by
        intro h
        have h1 : z = i := by
          calc z = D.mate (D.mate z) := (D.hmate_inv z hz_ne0 hz_nev).symm
            _ = D.mate (D.mate i) := congrArg D.mate h
            _ = i := D.hmate_inv i hi_ne0 hi_nev
        have := congrArg Fin.val h1; simp [z] at this
      have hnc_iz := hnc i z hi_ne0 hi_nev hz_ne0 hz_nev
      have hmin_i : min i.val (D.mate i).val = i.val := Nat.min_eq_left (by omega)
      have hmax_i : max i.val (D.mate i).val = (D.mate i).val := Nat.max_eq_right (by omega)
      rw [hmin_i, hmax_i] at hnc_iz
      by_cases hlt_low : (D.mate z).val < i.val
      · apply hnc_iz
        right
        have hmin_z : min z.val (D.mate z).val = (D.mate z).val := Nat.min_eq_right (by simp [z]; omega)
        have hmax_z : max z.val (D.mate z).val = z.val := Nat.max_eq_left (by simp [z]; omega)
        rw [hmin_z, hmax_z]; simp [z]; omega
      · by_cases hgt_hi : (D.mate i).val < (D.mate z).val
        · apply hnc_iz
          left
          have hmin_z : min z.val (D.mate z).val = z.val := Nat.min_eq_left (by simp [z]; omega)
          have hmax_z : max z.val (D.mate z).val = (D.mate z).val := Nat.max_eq_right (by simp [z]; omega)
          rw [hmin_z, hmax_z]; simp [z]; omega
        · have hmz_ne_iv : (D.mate z).val ≠ i.val := fun h => hmz_ne_i (Fin.ext h)
          have hmz_ne_miv : (D.mate z).val ≠ (D.mate i).val := fun h => hmz_ne_mi (Fin.ext h)
          have hmz_ne_zv : (D.mate z).val ≠ z.val := fun h => hmz_ne_z (Fin.ext h)
          have hmz_in : i.val < (D.mate z).val ∧ (D.mate z).val < (D.mate i).val := by omega
          by_cases hzm : z.val < (D.mate z).val
          · exact ih ((D.mate z).val - z.val) (by simp [z]; omega) z (by simp [z]; omega) hzm rfl
          · have hmz_lt_z : (D.mate z).val < z.val := by omega
            have hinv := D.hmate_inv z hz_ne0 hz_nev
            exact ih (z.val - (D.mate z).val) (by simp [z]; omega) (D.mate z)
              (by omega) (by rw [hinv]; exact hmz_lt_z) (by rw [hinv])
  intro i hiv hmv
  have hi_ne0 : i.val ≠ 0 := by have := D.hv0_lo; omega
  have hi_nev : i ≠ D.v0 := fun h => by rw [h] at hiv; omega
  have hne : (D.mate i).val ≠ i.val := fun h => D.hmate_not_self i hi_ne0 hi_nev (Fin.ext h)
  by_cases hlt : i.val < (D.mate i).val
  · exact hmain ((D.mate i).val - i.val) i hiv hlt rfl
  · have hinv := D.hmate_inv i hi_ne0 hi_nev
    exact hmain (i.val - (D.mate i).val) (D.mate i) hmv (by rw [hinv]; omega) (by rw [hinv])

/-- Theorem 8 (Outerplanar Non-Interlacing Hamiltonian `Near2` `C_4`-Forcing Theorem):
    Every non-crossing Hamiltonian `Near2` graph on `n ≥ 6` vertices unconditionally contains
    a `4`-cycle (`HasPow2Cycle G`). -/
theorem hamiltonian_near2_nonCrossing_hasPow2Cycle {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (D : HamNear2ChordData G n) (hnc : D.IsNonCrossing) :
    HasPow2Cycle G := by
  have hA := hamiltonian_near2_nonCrossing_no_intra_arc_A D hnc
  have hB := hamiltonian_near2_nonCrossing_no_intra_arc_B D hnc
  have hA_to_B : ∀ i : Fin n, 0 < i.val → i.val < D.v0.val → D.v0.val < (D.mate i).val := by
    intro i hi0 hiv
    have hi_ne0 : i.val ≠ 0 := by omega
    have hi_nev : i ≠ D.v0 := fun h => by rw [h] at hiv; omega
    have hnp := D.hmate_nonport i hi_ne0 hi_nev
    have hne_v : (D.mate i).val ≠ D.v0.val := fun h => hnp.2 (Fin.ext h)
    have hnotA := hA i hi0 hiv
    omega
  have hB_to_A : ∀ j : Fin n, D.v0.val < j.val → 0 < (D.mate j).val ∧ (D.mate j).val < D.v0.val := by
    intro j hjv
    have hj_ne0 : j.val ≠ 0 := by have := D.hv0_lo; omega
    have hj_nev : j ≠ D.v0 := fun h => by rw [h] at hjv; omega
    have hnp := D.hmate_nonport j hj_ne0 hj_nev
    have hne_v : (D.mate j).val ≠ D.v0.val := fun h => hnp.2 (Fin.ext h)
    have hnotB := hB j hjv
    omega
  have hv3 : 3 ≤ D.v0.val := by
    by_contra hlt
    have hv2 : D.v0.val = 2 := by have := D.hv0_lo; omega
    let j1 : Fin n := ⟨3, by have := D.hn6; omega⟩
    let j2 : Fin n := ⟨4, by have := D.hn6; omega⟩
    have hm1 := hB_to_A j1 (by simp [j1, hv2])
    have hm2 := hB_to_A j2 (by simp [j2, hv2])
    have heq1 : (D.mate j1).val = 1 := by omega
    have heq2 : (D.mate j2).val = 1 := by omega
    have hm_eq : D.mate j1 = D.mate j2 := Fin.ext (heq1.trans heq2.symm)
    have h12 : j1 = j2 := by
      calc j1 = D.mate (D.mate j1) := (D.hmate_inv j1 (by simp [j1]) (fun h => by
            have := congrArg Fin.val h; simp [j1, hv2] at this)).symm
        _ = D.mate (D.mate j2) := congrArg D.mate hm_eq
        _ = j2 := D.hmate_inv j2 (by simp [j2]) (fun h => by
            have := congrArg Fin.val h; simp [j2, hv2] at this)
    have := congrArg Fin.val h12; simp [j1, j2] at this
  let a1 : Fin n := ⟨1, by have := D.hn6; omega⟩
  let a2 : Fin n := ⟨2, by have := D.hn6; omega⟩
  have ha1_ne0 : a1.val ≠ 0 := by simp [a1]
  have ha1_nev : a1 ≠ D.v0 := fun h => by have := congrArg Fin.val h; simp [a1] at this; omega
  have ha2_ne0 : a2.val ≠ 0 := by simp [a2]
  have ha2_nev : a2 ≠ D.v0 := fun h => by have := congrArg Fin.val h; simp [a2] at this; omega
  set b1 : Fin n := D.mate a1
  set b2 : Fin n := D.mate a2
  have hb1_gt : D.v0.val < b1.val := hA_to_B a1 (by simp [a1]) (by simp [a1]; omega)
  have hb2_gt : D.v0.val < b2.val := hA_to_B a2 (by simp [a2]) (by simp [a2]; omega)
  have hb12_ne : b1 ≠ b2 := by
    intro h
    have h12 : a1 = a2 := by
      calc a1 = D.mate b1 := (D.hmate_inv a1 ha1_ne0 ha1_nev).symm
        _ = D.mate b2 := congrArg D.mate h
        _ = a2 := D.hmate_inv a2 ha2_ne0 ha2_nev
    have := congrArg Fin.val h12; simp [a1, a2] at this
  have hb2_lt_b1 : b2.val < b1.val := by
    by_contra hge
    have hne : b1.val ≠ b2.val := fun h => hb12_ne (Fin.ext h)
    have hlt : b1.val < b2.val := by omega
    apply hnc a1 a2 ha1_ne0 ha1_nev ha2_ne0 ha2_nev
    left
    have hmin1 : min a1.val b1.val = 1 := Nat.min_eq_left (by simp [a1]; omega)
    have hmax1 : max a1.val b1.val = b1.val := Nat.max_eq_right (by simp [a1]; omega)
    have hmin2 : min a2.val b2.val = 2 := Nat.min_eq_left (by simp [a2]; omega)
    have hmax2 : max a2.val b2.val = b2.val := Nat.max_eq_right (by simp [a2]; omega)
    rw [hmin1, hmax1, hmin2, hmax2]
    omega
  have hb1_eq : b1.val = b2.val + 1 := by
    by_contra hne
    have hgap : b2.val + 1 < b1.val := by omega
    let z : Fin n := ⟨b2.val + 1, by have := b1.isLt; omega⟩
    have hz_gt : D.v0.val < z.val := by simp [z]; omega
    have hz_ne0 : z.val ≠ 0 := by simp [z]
    have hz_nev : z ≠ D.v0 := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    have hmz := hB_to_A z hz_gt
    have hmz_ne_a1 : D.mate z ≠ a1 := by
      intro h
      have hz_eq : z = b1 := by
        calc z = D.mate (D.mate z) := (D.hmate_inv z hz_ne0 hz_nev).symm
          _ = b1 := congrArg D.mate h
      have := congrArg Fin.val hz_eq; simp [z] at this; omega
    have hmz_ne_a2 : D.mate z ≠ a2 := by
      intro h
      have hz_eq : z = b2 := by
        calc z = D.mate (D.mate z) := (D.hmate_inv z hz_ne0 hz_nev).symm
          _ = b2 := congrArg D.mate h
      have := congrArg Fin.val hz_eq; simp [z] at this
    have hmz_gt2 : 2 < (D.mate z).val := by
      have h1 : (D.mate z).val ≠ 1 := fun h => hmz_ne_a1 (Fin.ext h)
      have h2 : (D.mate z).val ≠ 2 := fun h => hmz_ne_a2 (Fin.ext h)
      omega
    apply hnc a2 z ha2_ne0 ha2_nev hz_ne0 hz_nev
    left
    have hmin2 : min a2.val b2.val = 2 := Nat.min_eq_left (by simp [a2]; omega)
    have hmax2 : max a2.val b2.val = b2.val := Nat.max_eq_right (by simp [a2]; omega)
    have hminz : min z.val (D.mate z).val = (D.mate z).val := Nat.min_eq_right (by simp [z]; omega)
    have hmaxz : max z.val (D.mate z).val = z.val := Nat.max_eq_left (by simp [z]; omega)
    rw [hmin2, hmax2, hminz, hmaxz]
    simp [z]; omega
  have h12 : G.Adj (D.idx a1) (D.idx a2) := by
    have h := D.hcyc_adj a1
    have hfin : (⟨(a1.val + 1) % n, Nat.mod_lt _ (by have := D.hn6; omega)⟩ : Fin n) = a2 := by
      apply Fin.ext
      simp only [a1, a2]
      exact Nat.mod_eq_of_lt (by have := D.hn6; omega)
    rwa [hfin] at h
  have h2b2 : G.Adj (D.idx a2) (D.idx b2) := D.hmate_adj a2 ha2_ne0 ha2_nev
  have hb2b1 : G.Adj (D.idx b2) (D.idx b1) := by
    have h := D.hcyc_adj b2
    have hfin : (⟨(b2.val + 1) % n, Nat.mod_lt _ (by have := D.hn6; omega)⟩ : Fin n) = b1 := by
      apply Fin.ext
      have hlt : b2.val + 1 < n := by have := b1.isLt; omega
      simp [Nat.mod_eq_of_lt hlt, hb1_eq]
    rwa [hfin] at h
  have hb11 : G.Adj (D.idx b1) (D.idx a1) := (D.hmate_adj a1 ha1_ne0 ha1_nev).symm
  let c4 : G.Walk (D.idx a1) (D.idx a1) :=
    SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h2b2
        (SimpleGraph.Walk.cons hb2b1
          (SimpleGraph.Walk.cons hb11 .nil)))
  have hnd : c4.support.tail.Nodup := by
    simp only [c4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    have hinj := D.idx.injective
    refine ⟨⟨fun h => by have := congrArg Fin.val (hinj h); simp [a2] at this; omega,
             fun h => by have := congrArg Fin.val (hinj h); simp [a2] at this; omega,
             fun h => by have := congrArg Fin.val (hinj h); simp [a1, a2] at this⟩,
            ⟨fun h => by have := congrArg Fin.val (hinj h); omega,
             fun h => by have := congrArg Fin.val (hinj h); simp [a1] at this; omega⟩,
            fun h => by have := congrArg Fin.val (hinj h); simp [a1] at this; omega⟩
  exact ⟨D.idx a1, c4, isCycle_of_support_tail_nodup c4 (by simp [c4]) hnd, ⟨2, le_rfl, rfl⟩⟩

/-- Theorem 9 (Hamiltonian `Near2` Dichotomy):
    Every Hamiltonian `Near2` graph on `n ≥ 6` vertices EITHER already has a `4`-cycle
    (`HasPow2Cycle G`) OR MUST contain an interlacing chord pair (unlocking Theorem 4 & Theorem 5). -/
theorem hamiltonian_near2_hasPow2Cycle_or_interlacing {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (D : HamNear2ChordData G n) :
    HasPow2Cycle G ∨
      ∃ i j : Fin n, i.val ≠ 0 ∧ i ≠ D.v0 ∧ j.val ≠ 0 ∧ j ≠ D.v0 ∧
        ChordsInterlace (min i.val (D.mate i).val) (max i.val (D.mate i).val)
                        (min j.val (D.mate j).val) (max j.val (D.mate j).val) := by
  by_cases hnc : D.IsNonCrossing
  · exact Or.inl (hamiltonian_near2_nonCrossing_hasPow2Cycle D hnc)
  · right
    unfold HamNear2ChordData.IsNonCrossing at hnc
    push_neg at hnc
    rcases hnc with ⟨i, j, hi0, hiv, hj0, hjv, hint⟩
    exact ⟨i, j, hi0, hiv, hj0, hjv, hint⟩

end E64Wave13Agent1
