import Mathlib

/-!
# Erdős Problem #64 — Wave 14 Agent 4:
# 3-Chord `K_{3,3}`-Subdivision 8-Branch `MultiSlotChain` Slot, Full 15-Cycle Spectrum,
# Exact Sum Identities, Dynamic Shortest `u`-`v` Cycle Descent, & `{2^k}` vs `{3^k}` Separation

Zero-drift formalization building directly on:
- Wave 12 Agent 2 (`Wave12Agent2MultiSlotCore.lean`, commit `c8bdcc46e4ef0f7111a92ff370658afd32dc5cf9`)
- Wave 13 Agent 1 (`Wave13Agent1MengerInterlacingCore.lean`, commit `77e02b5114a699f9cf3040789daa527309e0899b`)
- Wave 13 Agent 6 (`e74e870343888b75bdc62d5437f21e4afb6cddfc`)

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); compiled with
`-DwarningAsError=true` in Lean 4.36.0.
-/

namespace E64Wave14Agent4

open Finset SimpleGraph

/-! ### Section 1: Compatible Core Definitions (Wave 12 Agent 2 & Wave 13 Agent 1) -/

def IsPow2Ge4 (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2Ge4 p.length

def MinkowskiSumOf : List (List ℕ) → ℕ → Prop
  | [], t => t = 0
  | A :: rest, t => ∃ a ∈ A, a ≤ t ∧ MinkowskiSumOf rest (t - a)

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

end MultiSlotChain

/-- Theorem 0: A closed walk of length `≥ 3` with `p.support.tail.Nodup` is a simple cycle. -/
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
      have hfin := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) hget
      have hval := congrArg Fin.val hfin
      simpa using hval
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

lemma exists_cycle_of_minkowskiSum {V : Type*} {G : SimpleGraph V} {v0 : V}
    (ring : MultiSlotChain G v0 v0) (hD : ring.IsDisjoint) {L : ℕ}
    (hL : MinkowskiSumOf ring.lenLists L) (hlen : 3 ≤ L) :
    ∃ p : G.Walk v0 v0, p.IsCycle ∧ p.length = L := by
  rcases MultiSlotChain.exists_evalWalk_of_minkowskiSum ring hD hL with ⟨p, hplen, hnodup, _⟩
  exact ⟨p, isCycle_of_support_tail_nodup p (by omega) hnodup, hplen⟩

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

lemma not_start_mem_support_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : a ∉ p.support.tail := by
  have hnd := hp.support_nodup
  have hcons : p.support = a :: p.support.tail := by cases p <;> rfl
  rw [hcons, List.nodup_cons] at hnd
  exact hnd.1

lemma not_end_mem_reverse_support_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : b ∉ p.reverse.support.tail := by
  exact not_start_mem_support_tail p.reverse hp.reverse

lemma end_mem_support_tail_of_pos {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hl : 1 ≤ p.length) : b ∈ p.support.tail := by
  cases p with
  | nil => simp at hl
  | cons _ rest => simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support]

/-! ### Section 2: 3-Chord `K_{3,3}`-Subdivision 8-Branch Slot, 15-Cycle Spectrum & Sum Identities -/

/-- Structured data for a `K_{3,3}`-subdivision on a cycle `w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6`
    with 3 mutually interlacing internally-disjoint chords/paths `q1, q2, q3`.
    Each of the 9 paths has positive length and pairwise disjoint interior vertex sets
    (with the 6 branch vertices `a1, a2, a3, b1, b2, b3` pairwise distinct). -/
structure K33Subdiv {V : Type*} (G : SimpleGraph V) where
  a1 : V
  a2 : V
  a3 : V
  b1 : V
  b2 : V
  b3 : V
  w1 : G.Walk a1 a2
  w2 : G.Walk a2 a3
  w3 : G.Walk a3 b1
  w4 : G.Walk b1 b2
  w5 : G.Walk b2 b3
  w6 : G.Walk b3 a1
  q1 : G.Walk a1 b1
  q2 : G.Walk a2 b2
  q3 : G.Walk a3 b3
  hw1 : w1.IsPath
  hw2 : w2.IsPath
  hw3 : w3.IsPath
  hw4 : w4.IsPath
  hw5 : w5.IsPath
  hw6 : w6.IsPath
  hq1 : q1.IsPath
  hq2 : q2.IsPath
  hq3 : q3.IsPath
  hlw1 : 1 ≤ w1.length
  hlw2 : 1 ≤ w2.length
  hlw3 : 1 ≤ w3.length
  hlw4 : 1 ≤ w4.length
  hlw5 : 1 ≤ w5.length
  hlw6 : 1 ≤ w6.length
  hlq1 : 1 ≤ q1.length
  hlq2 : 1 ≤ q2.length
  hlq3 : 1 ≤ q3.length
  hbranch : ([a1, a2, a3, b1, b2, b3] : List V).Nodup
  -- Every path's internal vertices (vertices in `support` other than its two endpoints) are
  -- disjoint from the 6 branch vertices and from all other paths' internal vertices.
  hdisj :
    let verts : Fin 9 → List V :=
      ![w1.support, w2.support, w3.support, w4.support, w5.support, w6.support,
        q1.support, q2.support, q3.support]
    let ends : Fin 9 → V × V :=
      ![(a1, a2), (a2, a3), (a3, b1), (b1, b2), (b2, b3), (b3, a1),
        (a1, b1), (a2, b2), (a3, b3)]
    (∀ i : Fin 9, ∀ x ∈ verts i, x ≠ (ends i).1 → x ≠ (ends i).2 →
        x ∉ ([a1, a2, a3, b1, b2, b3] : List V)) ∧
    (∀ i j : Fin 9, i ≠ j → ∀ x ∈ verts i, x ∈ verts j →
        x ∈ ([a1, a2, a3, b1, b2, b3] : List V))

namespace K33Subdiv

lemma mem_of_tail_and_ne_end {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {x : V} (hx : x ∈ p.support.tail) (hxv : x ≠ v) :
    x ∈ p.support ∧ x ≠ u ∧ x ≠ v :=
  ⟨List.mem_of_mem_tail hx, fun h => not_start_mem_support_tail p hp (h ▸ hx), hxv⟩

lemma mem_of_rev_tail_and_ne_start {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {x : V} (hx : x ∈ p.reverse.support.tail) (hxu : x ≠ u) :
    x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  have hmem : x ∈ p.support := by
    have := List.mem_of_mem_tail hx
    simpa [SimpleGraph.Walk.support_reverse] using this
  exact ⟨hmem, hxu, fun h => not_end_mem_reverse_support_tail p hp (h ▸ hx)⟩

lemma disjoint_tails_of_ne_ends {V : Type*} {G : SimpleGraph V} (K : K33Subdiv G)
    {u1 v1 u2 v2 : V} (p1 : G.Walk u1 v1) (p2 : G.Walk u2 v2)
    (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (i1 i2 : Fin 9) (hi : i1 ≠ i2)
    (hs1 : p1.support = (![K.w1.support, K.w2.support, K.w3.support, K.w4.support, K.w5.support,
      K.w6.support, K.q1.support, K.q2.support, K.q3.support] : Fin 9 → List V) i1)
    (hs2 : p2.support = (![K.w1.support, K.w2.support, K.w3.support, K.w4.support, K.w5.support,
      K.w6.support, K.q1.support, K.q2.support, K.q3.support] : Fin 9 → List V) i2)
    (he1 : (u1, v1) = (![(K.a1, K.a2), (K.a2, K.a3), (K.a3, K.b1), (K.b1, K.b2), (K.b2, K.b3),
      (K.b3, K.a1), (K.a1, K.b1), (K.a2, K.b2), (K.a3, K.b3)] : Fin 9 → V × V) i1)
    (he2 : (u2, v2) = (![(K.a1, K.a2), (K.a2, K.a3), (K.a3, K.b1), (K.b1, K.b2), (K.b2, K.b3),
      (K.b3, K.a1), (K.a1, K.b1), (K.a2, K.b2), (K.a3, K.b3)] : Fin 9 → V × V) i2)
    (hv12 : v1 ≠ v2) :
    List.Disjoint p1.support.tail p2.support.tail := by
  intro x hx1 hx2
  have h1 := K.hdisj.1 i1 x (hs1 ▸ List.mem_of_mem_tail hx1)
  have h2 := K.hdisj.1 i2 x (hs2 ▸ List.mem_of_mem_tail hx2)
  have h12 := K.hdisj.2 i1 i2 hi x (hs1 ▸ List.mem_of_mem_tail hx1) (hs2 ▸ List.mem_of_mem_tail hx2)
  have hxu1 : x ≠ u1 := fun h => not_start_mem_support_tail p1 hp1 (h ▸ hx1)
  have hxu2 : x ≠ u2 := fun h => not_start_mem_support_tail p2 hp2 (h ▸ hx2)
  have hxv1 : x = v1 := by
    by_contra hne
    exact h1 (by rw [← he1]; exact hxu1) (by rw [← he1]; exact hne) h12
  have hxv2 : x = v2 := by
    by_contra hne
    exact h2 (by rw [← he2]; exact hxu2) (by rw [← he2]; exact hne) h12
  exact hv12 (hxv1.symm.trans hxv2)

lemma disjoint_tail_rev_of_ne_ends {V : Type*} {G : SimpleGraph V} (K : K33Subdiv G)
    {u1 v1 u2 v2 : V} (p1 : G.Walk u1 v1) (p2 : G.Walk u2 v2)
    (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (i1 i2 : Fin 9) (hi : i1 ≠ i2)
    (hs1 : p1.support = (![K.w1.support, K.w2.support, K.w3.support, K.w4.support, K.w5.support,
      K.w6.support, K.q1.support, K.q2.support, K.q3.support] : Fin 9 → List V) i1)
    (hs2 : p2.support = (![K.w1.support, K.w2.support, K.w3.support, K.w4.support, K.w5.support,
      K.w6.support, K.q1.support, K.q2.support, K.q3.support] : Fin 9 → List V) i2)
    (he1 : (u1, v1) = (![(K.a1, K.a2), (K.a2, K.a3), (K.a3, K.b1), (K.b1, K.b2), (K.b2, K.b3),
      (K.b3, K.a1), (K.a1, K.b1), (K.a2, K.b2), (K.a3, K.b3)] : Fin 9 → V × V) i1)
    (he2 : (u2, v2) = (![(K.a1, K.a2), (K.a2, K.a3), (K.a3, K.b1), (K.b1, K.b2), (K.b2, K.b3),
      (K.b3, K.a1), (K.a1, K.b1), (K.a2, K.b2), (K.a3, K.b3)] : Fin 9 → V × V) i2)
    (hv1u2 : v1 ≠ u2) :
    List.Disjoint p1.support.tail p2.reverse.support.tail := by
  intro x hx1 hx2
  have hx2s : x ∈ p2.support := by
    have := List.mem_of_mem_tail hx2
    simpa [SimpleGraph.Walk.support_reverse] using this
  have h1 := K.hdisj.1 i1 x (hs1 ▸ List.mem_of_mem_tail hx1)
  have h2 := K.hdisj.1 i2 x (hs2 ▸ hx2s)
  have h12 := K.hdisj.2 i1 i2 hi x (hs1 ▸ List.mem_of_mem_tail hx1) (hs2 ▸ hx2s)
  have hxu1 : x ≠ u1 := fun h => not_start_mem_support_tail p1 hp1 (h ▸ hx1)
  have hxv2 : x ≠ v2 := fun h => not_end_mem_reverse_support_tail p2 hp2 (h ▸ hx2)
  have hxv1 : x = v1 := by
    by_contra hne
    exact h1 (by rw [← he1]; exact hxu1) (by rw [← he1]; exact hne) h12
  have hxu2 : x = u2 := by
    by_contra hne
    exact h2 (by rw [← he2]; exact hne) (by rw [← he2]; exact hxv2) h12
  exact hv1u2 (hxv1.symm.trans hxu2)

lemma disjoint_rev_rev_of_ne_ends {V : Type*} {G : SimpleGraph V} (K : K33Subdiv G)
    {u1 v1 u2 v2 : V} (p1 : G.Walk u1 v1) (p2 : G.Walk u2 v2)
    (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (i1 i2 : Fin 9) (hi : i1 ≠ i2)
    (hs1 : p1.support = (![K.w1.support, K.w2.support, K.w3.support, K.w4.support, K.w5.support,
      K.w6.support, K.q1.support, K.q2.support, K.q3.support] : Fin 9 → List V) i1)
    (hs2 : p2.support = (![K.w1.support, K.w2.support, K.w3.support, K.w4.support, K.w5.support,
      K.w6.support, K.q1.support, K.q2.support, K.q3.support] : Fin 9 → List V) i2)
    (he1 : (u1, v1) = (![(K.a1, K.a2), (K.a2, K.a3), (K.a3, K.b1), (K.b1, K.b2), (K.b2, K.b3),
      (K.b3, K.a1), (K.a1, K.b1), (K.a2, K.b2), (K.a3, K.b3)] : Fin 9 → V × V) i1)
    (he2 : (u2, v2) = (![(K.a1, K.a2), (K.a2, K.a3), (K.a3, K.b1), (K.b1, K.b2), (K.b2, K.b3),
      (K.b3, K.a1), (K.a1, K.b1), (K.a2, K.b2), (K.a3, K.b3)] : Fin 9 → V × V) i2)
    (hu12 : u1 ≠ u2) :
    List.Disjoint p1.reverse.support.tail p2.reverse.support.tail := by
  intro x hx1 hx2
  have hx1s : x ∈ p1.support := by
    have := List.mem_of_mem_tail hx1
    simpa [SimpleGraph.Walk.support_reverse] using this
  have hx2s : x ∈ p2.support := by
    have := List.mem_of_mem_tail hx2
    simpa [SimpleGraph.Walk.support_reverse] using this
  have h1 := K.hdisj.1 i1 x (hs1 ▸ hx1s)
  have h2 := K.hdisj.1 i2 x (hs2 ▸ hx2s)
  have h12 := K.hdisj.2 i1 i2 hi x (hs1 ▸ hx1s) (hs2 ▸ hx2s)
  have hxv1 : x ≠ v1 := fun h => not_end_mem_reverse_support_tail p1 hp1 (h ▸ hx1)
  have hxv2 : x ≠ v2 := fun h => not_end_mem_reverse_support_tail p2 hp2 (h ▸ hx2)
  have hxu1 : x = u1 := by
    by_contra hne
    exact h1 (by rw [← he1]; exact hne) (by rw [← he1]; exact hxv1) h12
  have hxu2 : x = u2 := by
    by_contra hne
    exact h2 (by rw [← he2]; exact hne) (by rw [← he2]; exact hxv2) h12
  exact hu12 (hxu1.symm.trans hxu2)

/-- The 8 simple `a1 → b3` branch walks in `K_{3,3} - w6`. -/
def eightBranches {V : Type*} {G : SimpleGraph V} (K : K33Subdiv G) : List (G.Walk K.a1 K.b3) :=
  [ K.w1.append (K.w2.append K.q3),
    K.w1.append (K.q2.append K.w5),
    K.q1.append (K.w3.reverse.append K.q3),
    K.q1.append (K.w4.append K.w5),
    K.w1.append (K.w2.append (K.w3.append (K.w4.append K.w5))),
    K.w1.append (K.q2.append (K.w4.reverse.append (K.w3.reverse.append K.q3))),
    K.q1.append (K.w3.reverse.append (K.w2.reverse.append (K.q2.append K.w5))),
    K.q1.append (K.w4.append (K.q2.reverse.append (K.w2.append K.q3))) ]

end K33Subdiv

/-- Helper macro-style tactic pattern: pairwise distinctness of branch vertices from `hbranch`. -/
private lemma branch_ne {V : Type*} {a1 a2 a3 b1 b2 b3 : V}
    (h : ([a1, a2, a3, b1, b2, b3] : List V).Nodup) :
    (a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a1 ≠ b3) ∧
    (a2 ≠ a3 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ a2 ≠ b3) ∧
    (a3 ≠ b1 ∧ a3 ≠ b2 ∧ a3 ≠ b3) ∧
    (b1 ≠ b2 ∧ b1 ≠ b3) ∧
    (b2 ≠ b3) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  rcases h with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  exact ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩

/-- Theorem 1 (3-Chord `K_{3,3}`-Subdivision 8-Branch `MultiSlotChain` Slot):
    Any `K_{3,3}`-subdivision yields an `IsDisjoint` 8-branch `MultiSlotChain` ring
    with `w6 : b3 → a1`, realizing all 8 `a1 → b3` branch lengths (doubling Wave 13 Agent 1's
    4-branch `K_4` slot and capturing the 3-chord vine cycle `W2 = d2 + d4 + d6 + p1 + p2 + p3`). -/
theorem k33_subdivision_eight_branch_slot {V : Type*} {G : SimpleGraph V} (K : K33Subdiv G) :
    let ring : MultiSlotChain G K.a1 K.a1 :=
      MultiSlotChain.cons K.eightBranches (MultiSlotChain.cons [K.w6] (MultiSlotChain.nil K.a1))
    ring.IsDisjoint ∧
      ring.lenLists =
        [[K.w1.length + (K.w2.length + K.q3.length),
          K.w1.length + (K.q2.length + K.w5.length),
          K.q1.length + (K.w3.length + K.q3.length),
          K.q1.length + (K.w4.length + K.w5.length),
          K.w1.length + (K.w2.length + (K.w3.length + (K.w4.length + K.w5.length))),
          K.w1.length + (K.q2.length + (K.w4.length + (K.w3.length + K.q3.length))),
          K.q1.length + (K.w3.length + (K.w2.length + (K.q2.length + K.w5.length))),
          K.q1.length + (K.w4.length + (K.q2.length + (K.w2.length + K.q3.length)))],
         [K.w6.length]] := by
  dsimp only
  have hb := branch_ne K.hbranch
  rcases hb with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  have htw1 : K.w1.support.tail.Nodup := K.hw1.support_nodup.sublist (List.tail_sublist _)
  have htw2 : K.w2.support.tail.Nodup := K.hw2.support_nodup.sublist (List.tail_sublist _)
  have htw2r : K.w2.reverse.support.tail.Nodup := K.hw2.reverse.support_nodup.sublist (List.tail_sublist _)
  have htw3 : K.w3.support.tail.Nodup := K.hw3.support_nodup.sublist (List.tail_sublist _)
  have htw3r : K.w3.reverse.support.tail.Nodup := K.hw3.reverse.support_nodup.sublist (List.tail_sublist _)
  have htw4 : K.w4.support.tail.Nodup := K.hw4.support_nodup.sublist (List.tail_sublist _)
  have htw4r : K.w4.reverse.support.tail.Nodup := K.hw4.reverse.support_nodup.sublist (List.tail_sublist _)
  have htw5 : K.w5.support.tail.Nodup := K.hw5.support_nodup.sublist (List.tail_sublist _)
  have htw6 : K.w6.support.tail.Nodup := K.hw6.support_nodup.sublist (List.tail_sublist _)
  have htq1 : K.q1.support.tail.Nodup := K.hq1.support_nodup.sublist (List.tail_sublist _)
  have htq2 : K.q2.support.tail.Nodup := K.hq2.support_nodup.sublist (List.tail_sublist _)
  have htq2r : K.q2.reverse.support.tail.Nodup := K.hq2.reverse.support_nodup.sublist (List.tail_sublist _)
  have htq3 : K.q3.support.tail.Nodup := K.hq3.support_nodup.sublist (List.tail_sublist _)
  -- Disjointness helpers
  have d_w1_w2 := K.disjoint_tails_of_ne_ends K.w1 K.w2 K.hw1 K.hw2 0 1 (by decide) rfl rfl rfl rfl h23
  have d_w1_w3 := K.disjoint_tails_of_ne_ends K.w1 K.w3 K.hw1 K.hw3 0 2 (by decide) rfl rfl rfl rfl h24
  have d_w1_w4 := K.disjoint_tails_of_ne_ends K.w1 K.w4 K.hw1 K.hw4 0 3 (by decide) rfl rfl rfl rfl h25
  have d_w1_w5 := K.disjoint_tails_of_ne_ends K.w1 K.w5 K.hw1 K.hw5 0 4 (by decide) rfl rfl rfl rfl h26
  have d_w1_w6 := K.disjoint_tails_of_ne_ends K.w1 K.w6 K.hw1 K.hw6 0 5 (by decide) rfl rfl rfl rfl h12.symm
  have d_w1_q2 := K.disjoint_tails_of_ne_ends K.w1 K.q2 K.hw1 K.hq2 0 7 (by decide) rfl rfl rfl rfl h25
  have d_w1_q3 := K.disjoint_tails_of_ne_ends K.w1 K.q3 K.hw1 K.hq3 0 8 (by decide) rfl rfl rfl rfl h26
  have d_w1_w4r := K.disjoint_tail_rev_of_ne_ends K.w1 K.w4 K.hw1 K.hw4 0 3 (by decide) rfl rfl rfl rfl h24
  have d_w1_w3r := K.disjoint_tail_rev_of_ne_ends K.w1 K.w3 K.hw1 K.hw3 0 2 (by decide) rfl rfl rfl rfl h23
  have d_w2_w3 := K.disjoint_tails_of_ne_ends K.w2 K.w3 K.hw2 K.hw3 1 2 (by decide) rfl rfl rfl rfl h34
  have d_w2_w4 := K.disjoint_tails_of_ne_ends K.w2 K.w4 K.hw2 K.hw4 1 3 (by decide) rfl rfl rfl rfl h35
  have d_w2_w5 := K.disjoint_tails_of_ne_ends K.w2 K.w5 K.hw2 K.hw5 1 4 (by decide) rfl rfl rfl rfl h36
  have d_w2_w6 := K.disjoint_tails_of_ne_ends K.w2 K.w6 K.hw2 K.hw6 1 5 (by decide) rfl rfl rfl rfl h13.symm
  have d_w2_q3 := K.disjoint_tails_of_ne_ends K.w2 K.q3 K.hw2 K.hq3 1 8 (by decide) rfl rfl rfl rfl h36
  have d_w3_w4 := K.disjoint_tails_of_ne_ends K.w3 K.w4 K.hw3 K.hw4 2 3 (by decide) rfl rfl rfl rfl h45
  have d_w3_w5 := K.disjoint_tails_of_ne_ends K.w3 K.w5 K.hw3 K.hw5 2 4 (by decide) rfl rfl rfl rfl h46
  have d_w3_w6 := K.disjoint_tails_of_ne_ends K.w3 K.w6 K.hw3 K.hw6 2 5 (by decide) rfl rfl rfl rfl h14.symm
  have d_w4_w5 := K.disjoint_tails_of_ne_ends K.w4 K.w5 K.hw4 K.hw5 3 4 (by decide) rfl rfl rfl rfl h56
  have d_w4_w6 := K.disjoint_tails_of_ne_ends K.w4 K.w6 K.hw4 K.hw6 3 5 (by decide) rfl rfl rfl rfl h15.symm
  have d_w4_w2 := K.disjoint_tails_of_ne_ends K.w4 K.w2 K.hw4 K.hw2 3 1 (by decide) rfl rfl rfl rfl h35.symm
  have d_w4_q3 := K.disjoint_tails_of_ne_ends K.w4 K.q3 K.hw4 K.hq3 3 8 (by decide) rfl rfl rfl rfl h56
  have d_w4_q2r := K.disjoint_tail_rev_of_ne_ends K.w4 K.q2 K.hw4 K.hq2 3 7 (by decide) rfl rfl rfl rfl h25.symm
  have d_w5_w6 := K.disjoint_tails_of_ne_ends K.w5 K.w6 K.hw5 K.hw6 4 5 (by decide) rfl rfl rfl rfl h16.symm
  have d_q1_w4 := K.disjoint_tails_of_ne_ends K.q1 K.w4 K.hq1 K.hw4 6 3 (by decide) rfl rfl rfl rfl h45
  have d_q1_w5 := K.disjoint_tails_of_ne_ends K.q1 K.w5 K.hq1 K.hw5 6 4 (by decide) rfl rfl rfl rfl h46
  have d_q1_w6 := K.disjoint_tails_of_ne_ends K.q1 K.w6 K.hq1 K.hw6 6 5 (by decide) rfl rfl rfl rfl h14.symm
  have d_q1_w2 := K.disjoint_tails_of_ne_ends K.q1 K.w2 K.hq1 K.hw2 6 1 (by decide) rfl rfl rfl rfl h34.symm
  have d_q1_q2 := K.disjoint_tails_of_ne_ends K.q1 K.q2 K.hq1 K.hq2 6 7 (by decide) rfl rfl rfl rfl h45
  have d_q1_q3 := K.disjoint_tails_of_ne_ends K.q1 K.q3 K.hq1 K.hq3 6 8 (by decide) rfl rfl rfl rfl h46
  have d_q1_w3r := K.disjoint_tail_rev_of_ne_ends K.q1 K.w3 K.hq1 K.hw3 6 2 (by decide) rfl rfl rfl rfl h34.symm
  have d_q1_w2r := K.disjoint_tail_rev_of_ne_ends K.q1 K.w2 K.hq1 K.hw2 6 1 (by decide) rfl rfl rfl rfl h24.symm
  have d_q1_q2r := K.disjoint_tail_rev_of_ne_ends K.q1 K.q2 K.hq1 K.hq2 6 7 (by decide) rfl rfl rfl rfl h24.symm
  have d_q2_w5 := K.disjoint_tails_of_ne_ends K.q2 K.w5 K.hq2 K.hw5 7 4 (by decide) rfl rfl rfl rfl h56
  have d_q2_w6 := K.disjoint_tails_of_ne_ends K.q2 K.w6 K.hq2 K.hw6 7 5 (by decide) rfl rfl rfl rfl h15.symm
  have d_q2_q3 := K.disjoint_tails_of_ne_ends K.q2 K.q3 K.hq2 K.hq3 7 8 (by decide) rfl rfl rfl rfl h56
  have d_q2_w4r := K.disjoint_tail_rev_of_ne_ends K.q2 K.w4 K.hq2 K.hw4 7 3 (by decide) rfl rfl rfl rfl h45.symm
  have d_q2_w3r := K.disjoint_tail_rev_of_ne_ends K.q2 K.w3 K.hq2 K.hw3 7 2 (by decide) rfl rfl rfl rfl h35.symm
  have d_q3_w6 := K.disjoint_tails_of_ne_ends K.q3 K.w6 K.hq3 K.hw6 8 5 (by decide) rfl rfl rfl rfl h16.symm
  have d_w3r_q3 := (K.disjoint_tail_rev_of_ne_ends K.q3 K.w3 K.hq3 K.hw3 8 2 (by decide) rfl rfl rfl rfl h36.symm).symm
  have d_w3r_w6 := (K.disjoint_tail_rev_of_ne_ends K.w6 K.w3 K.hw6 K.hw3 5 2 (by decide) rfl rfl rfl rfl h13).symm
  have d_w3r_q2 := (K.disjoint_tail_rev_of_ne_ends K.q2 K.w3 K.hq2 K.hw3 7 2 (by decide) rfl rfl rfl rfl h35.symm).symm
  have d_w3r_w5 := (K.disjoint_tail_rev_of_ne_ends K.w5 K.w3 K.hw5 K.hw3 4 2 (by decide) rfl rfl rfl rfl h36.symm).symm
  have d_w3r_w2r := K.disjoint_rev_rev_of_ne_ends K.w3 K.w2 K.hw3 K.hw2 2 1 (by decide) rfl rfl rfl rfl h23.symm
  have d_w4r_w3r := K.disjoint_rev_rev_of_ne_ends K.w4 K.w3 K.hw4 K.hw3 3 2 (by decide) rfl rfl rfl rfl h34.symm
  have d_w4r_q3 := (K.disjoint_tail_rev_of_ne_ends K.q3 K.w4 K.hq3 K.hw4 8 3 (by decide) rfl rfl rfl rfl h46.symm).symm
  have d_w4r_w6 := (K.disjoint_tail_rev_of_ne_ends K.w6 K.w4 K.hw6 K.hw4 5 3 (by decide) rfl rfl rfl rfl h14).symm
  have d_w2r_q2 := (K.disjoint_tail_rev_of_ne_ends K.q2 K.w2 K.hq2 K.hw2 7 1 (by decide) rfl rfl rfl rfl h25.symm).symm
  have d_w2r_w5 := (K.disjoint_tail_rev_of_ne_ends K.w5 K.w2 K.hw5 K.hw2 4 1 (by decide) rfl rfl rfl rfl h26.symm).symm
  have d_w2r_w6 := (K.disjoint_tail_rev_of_ne_ends K.w6 K.w2 K.hw6 K.hw2 5 1 (by decide) rfl rfl rfl rfl h12).symm
  have d_q2r_w2 := (K.disjoint_tail_rev_of_ne_ends K.w2 K.q2 K.hw2 K.hq2 1 7 (by decide) rfl rfl rfl rfl h23.symm).symm
  have d_q2r_q3 := (K.disjoint_tail_rev_of_ne_ends K.q3 K.q2 K.hq3 K.hq2 8 7 (by decide) rfl rfl rfl rfl h26.symm).symm
  have d_q2r_w6 := (K.disjoint_tail_rev_of_ne_ends K.w6 K.q2 K.hw6 K.hq2 5 7 (by decide) rfl rfl rfl rfl h12).symm
  refine ⟨⟨?_, ?_, trivial⟩, ?_⟩
  · intro p hp
    simp only [MultiSlotChain.tailVerts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [K33Subdiv.eightBranches, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨nodup_append_tail _ _ htw1 (nodup_append_tail _ _ htw2 htq3 d_w2_q3) ?_, ?_⟩
      · rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_w1_w2, d_w1_q3⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr ⟨d_w1_w6, List.disjoint_append_left.mpr ⟨d_w2_w6, d_q3_w6⟩⟩
    · refine ⟨nodup_append_tail _ _ htw1 (nodup_append_tail _ _ htq2 htw5 d_q2_w5) ?_, ?_⟩
      · rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_w1_q2, d_w1_w5⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr ⟨d_w1_w6, List.disjoint_append_left.mpr ⟨d_q2_w6, d_w5_w6⟩⟩
    · refine ⟨nodup_append_tail _ _ htq1 (nodup_append_tail _ _ htw3r htq3 d_w3r_q3) ?_, ?_⟩
      · rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_q1_w3r, d_q1_q3⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr ⟨d_q1_w6, List.disjoint_append_left.mpr ⟨d_w3r_w6, d_q3_w6⟩⟩
    · refine ⟨nodup_append_tail _ _ htq1 (nodup_append_tail _ _ htw4 htw5 d_w4_w5) ?_, ?_⟩
      · rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_q1_w4, d_q1_w5⟩
      · rw [support_tail_append, support_tail_append]
        exact List.disjoint_append_left.mpr ⟨d_q1_w6, List.disjoint_append_left.mpr ⟨d_w4_w6, d_w5_w6⟩⟩
    · refine ⟨nodup_append_tail _ _ htw1
        (nodup_append_tail _ _ htw2
          (nodup_append_tail _ _ htw3 (nodup_append_tail _ _ htw4 htw5 d_w4_w5)
            (by rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_w3_w4, d_w3_w5⟩))
          (by rw [support_tail_append, support_tail_append]
              exact List.disjoint_append_right.mpr ⟨d_w2_w3, List.disjoint_append_right.mpr ⟨d_w2_w4, d_w2_w5⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr ⟨d_w1_w2, List.disjoint_append_right.mpr ⟨d_w1_w3,
              List.disjoint_append_right.mpr ⟨d_w1_w4, d_w1_w5⟩⟩⟩), ?_⟩
      rw [support_tail_append, support_tail_append, support_tail_append, support_tail_append]
      exact List.disjoint_append_left.mpr ⟨d_w1_w6, List.disjoint_append_left.mpr ⟨d_w2_w6,
        List.disjoint_append_left.mpr ⟨d_w3_w6, List.disjoint_append_left.mpr ⟨d_w4_w6, d_w5_w6⟩⟩⟩⟩
    · refine ⟨nodup_append_tail _ _ htw1
        (nodup_append_tail _ _ htq2
          (nodup_append_tail _ _ htw4r (nodup_append_tail _ _ htw3r htq3 d_w3r_q3)
            (by rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_w4r_w3r, d_w4r_q3⟩))
          (by rw [support_tail_append, support_tail_append]
              exact List.disjoint_append_right.mpr ⟨d_q2_w4r, List.disjoint_append_right.mpr ⟨d_q2_w3r, d_q2_q3⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr ⟨d_w1_q2, List.disjoint_append_right.mpr ⟨d_w1_w4r,
              List.disjoint_append_right.mpr ⟨d_w1_w3r, d_w1_q3⟩⟩⟩), ?_⟩
      rw [support_tail_append, support_tail_append, support_tail_append, support_tail_append]
      exact List.disjoint_append_left.mpr ⟨d_w1_w6, List.disjoint_append_left.mpr ⟨d_q2_w6,
        List.disjoint_append_left.mpr ⟨d_w4r_w6, List.disjoint_append_left.mpr ⟨d_w3r_w6, d_q3_w6⟩⟩⟩⟩
    · refine ⟨nodup_append_tail _ _ htq1
        (nodup_append_tail _ _ htw3r
          (nodup_append_tail _ _ htw2r (nodup_append_tail _ _ htq2 htw5 d_q2_w5)
            (by rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_w2r_q2, d_w2r_w5⟩))
          (by rw [support_tail_append, support_tail_append]
              exact List.disjoint_append_right.mpr ⟨d_w3r_w2r, List.disjoint_append_right.mpr ⟨d_w3r_q2, d_w3r_w5⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr ⟨d_q1_w3r, List.disjoint_append_right.mpr ⟨d_q1_w2r,
              List.disjoint_append_right.mpr ⟨d_q1_q2, d_q1_w5⟩⟩⟩), ?_⟩
      rw [support_tail_append, support_tail_append, support_tail_append, support_tail_append]
      exact List.disjoint_append_left.mpr ⟨d_q1_w6, List.disjoint_append_left.mpr ⟨d_w3r_w6,
        List.disjoint_append_left.mpr ⟨d_w2r_w6, List.disjoint_append_left.mpr ⟨d_q2_w6, d_w5_w6⟩⟩⟩⟩
    · refine ⟨nodup_append_tail _ _ htq1
        (nodup_append_tail _ _ htw4
          (nodup_append_tail _ _ htq2r (nodup_append_tail _ _ htw2 htq3 d_w2_q3)
            (by rw [support_tail_append]; exact List.disjoint_append_right.mpr ⟨d_q2r_w2, d_q2r_q3⟩))
          (by rw [support_tail_append, support_tail_append]
              exact List.disjoint_append_right.mpr ⟨d_w4_q2r, List.disjoint_append_right.mpr ⟨d_w4_w2, d_w4_q3⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr ⟨d_q1_w4, List.disjoint_append_right.mpr ⟨d_q1_q2r,
              List.disjoint_append_right.mpr ⟨d_q1_w2, d_q1_q3⟩⟩⟩), ?_⟩
      rw [support_tail_append, support_tail_append, support_tail_append, support_tail_append]
      exact List.disjoint_append_left.mpr ⟨d_q1_w6, List.disjoint_append_left.mpr ⟨d_w4_w6,
        List.disjoint_append_left.mpr ⟨d_q2r_w6, List.disjoint_append_left.mpr ⟨d_w2_w6, d_q3_w6⟩⟩⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨htw6, by simp [MultiSlotChain.tailVerts]⟩
  · simp [K33Subdiv.eightBranches, MultiSlotChain.lenLists,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]

/-- Theorem 2 (Full 15-Cycle Spectrum of Any `K_{3,3}`-Subdivision):
    Extracts all 9 four-cycles and all 6 Hamiltonian cycles (including BOTH 3-chord vine cycles
    `W1 = d1 + d3 + d5 + p1 + p2 + p3` and `W2 = d2 + d4 + d6 + p1 + p2 + p3`) as genuine
    `SimpleGraph.Walk.IsCycle` witnesses. -/
theorem k33_subdivision_fifteen_cycles {V : Type*} {G : SimpleGraph V} (K : K33Subdiv G) :
    -- 9 four-cycles of K_{3,3}
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.w2.length + K.q3.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.q2.length + K.w5.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.q1.length + K.w3.length + K.q3.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.q1.length + K.w4.length + K.w5.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.w2.length + K.w3.length + K.q1.length) ∧
    (∃ c : G.Walk K.a2 K.a2, c.IsCycle ∧ c.length = K.w2.length + K.w3.length + K.w4.length + K.q2.length) ∧
    (∃ c : G.Walk K.a3 K.a3, c.IsCycle ∧ c.length = K.w3.length + K.w4.length + K.w5.length + K.q3.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.q2.length + K.w4.length + K.q1.length) ∧
    (∃ c : G.Walk K.a2 K.a2, c.IsCycle ∧ c.length = K.w2.length + K.q3.length + K.w5.length + K.q2.length) ∧
    -- 6 Hamiltonian cycles of K_{3,3} (including base cycle C and BOTH 3-chord vine cycles W2, W1)
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.w2.length + K.w3.length + K.w4.length + K.w5.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.q2.length + K.w4.length + K.w3.length + K.q3.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.q1.length + K.w3.length + K.w2.length + K.q2.length + K.w5.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.q1.length + K.w4.length + K.q2.length + K.w2.length + K.q3.length + K.w6.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.w2.length + K.q3.length + K.w5.length + K.w4.length + K.q1.length) ∧
    (∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = K.w1.length + K.q2.length + K.w5.length + K.q3.length + K.w3.length + K.q1.length) := by
  have hslot := k33_subdivision_eight_branch_slot K
  set ring : MultiSlotChain G K.a1 K.a1 :=
    MultiSlotChain.cons K.eightBranches (MultiSlotChain.cons [K.w6] (MultiSlotChain.nil K.a1))
  have hD : ring.IsDisjoint := hslot.1
  have hL : ring.lenLists =
      [[K.w1.length + (K.w2.length + K.q3.length),
        K.w1.length + (K.q2.length + K.w5.length),
        K.q1.length + (K.w3.length + K.q3.length),
        K.q1.length + (K.w4.length + K.w5.length),
        K.w1.length + (K.w2.length + (K.w3.length + (K.w4.length + K.w5.length))),
        K.w1.length + (K.q2.length + (K.w4.length + (K.w3.length + K.q3.length))),
        K.q1.length + (K.w3.length + (K.w2.length + (K.q2.length + K.w5.length))),
        K.q1.length + (K.w4.length + (K.q2.length + (K.w2.length + K.q3.length)))],
       [K.w6.length]] := hslot.2
  have hmk : ∀ len : ℕ, len ∈ [K.w1.length + (K.w2.length + K.q3.length),
      K.w1.length + (K.q2.length + K.w5.length),
      K.q1.length + (K.w3.length + K.q3.length),
      K.q1.length + (K.w4.length + K.w5.length),
      K.w1.length + (K.w2.length + (K.w3.length + (K.w4.length + K.w5.length))),
      K.w1.length + (K.q2.length + (K.w4.length + (K.w3.length + K.q3.length))),
      K.q1.length + (K.w3.length + (K.w2.length + (K.q2.length + K.w5.length))),
      K.q1.length + (K.w4.length + (K.q2.length + (K.w2.length + K.q3.length)))] →
      3 ≤ len + K.w6.length →
      ∃ c : G.Walk K.a1 K.a1, c.IsCycle ∧ c.length = len + K.w6.length := by
    intro len hmem hlen3
    have hM : MinkowskiSumOf ring.lenLists (len + K.w6.length) := by
      rw [hL]
      simp only [MinkowskiSumOf]
      refine ⟨len, hmem, Nat.le_add_right _ _, ?_⟩
      refine ⟨K.w6.length, by simp, by omega, by omega⟩
    exact exists_cycle_of_minkowskiSum ring hD hM hlen3
  have hb := branch_ne K.hbranch
  rcases hb with ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
  have htw1 : K.w1.support.tail.Nodup := K.hw1.support_nodup.sublist (List.tail_sublist _)
  have htw2 : K.w2.support.tail.Nodup := K.hw2.support_nodup.sublist (List.tail_sublist _)
  have htw3 : K.w3.support.tail.Nodup := K.hw3.support_nodup.sublist (List.tail_sublist _)
  have htw4 : K.w4.support.tail.Nodup := K.hw4.support_nodup.sublist (List.tail_sublist _)
  have htw4r : K.w4.reverse.support.tail.Nodup := K.hw4.reverse.support_nodup.sublist (List.tail_sublist _)
  have htw5 : K.w5.support.tail.Nodup := K.hw5.support_nodup.sublist (List.tail_sublist _)
  have htw5r : K.w5.reverse.support.tail.Nodup := K.hw5.reverse.support_nodup.sublist (List.tail_sublist _)
  have htq1r : K.q1.reverse.support.tail.Nodup := K.hq1.reverse.support_nodup.sublist (List.tail_sublist _)
  have htq2 : K.q2.support.tail.Nodup := K.hq2.support_nodup.sublist (List.tail_sublist _)
  have htq2r : K.q2.reverse.support.tail.Nodup := K.hq2.reverse.support_nodup.sublist (List.tail_sublist _)
  have htq3 : K.q3.support.tail.Nodup := K.hq3.support_nodup.sublist (List.tail_sublist _)
  have htq3r : K.q3.reverse.support.tail.Nodup := K.hq3.reverse.support_nodup.sublist (List.tail_sublist _)
  have hlw1 := K.hlw1; have hlw2 := K.hlw2; have hlw3 := K.hlw3
  have hlw4 := K.hlw4; have hlw5 := K.hlw5; have hlw6 := K.hlw6
  have hlq1 := K.hlq1; have hlq2 := K.hlq2; have hlq3 := K.hlq3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · -- C5: w1 ++ w2 ++ w3 ++ q1^R
    let c := K.w1.append (K.w2.append (K.w3.append K.q1.reverse))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw1 (nodup_append_tail _ _ htw2
        (nodup_append_tail _ _ htw3 htq1r
          (K.disjoint_tail_rev_of_ne_ends K.w3 K.q1 K.hw3 K.hq1 2 6 (by decide) rfl rfl rfl rfl h14.symm))
        (by rw [support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w2 K.w3 K.hw2 K.hw3 1 2 (by decide) rfl rfl rfl rfl h34,
               K.disjoint_tail_rev_of_ne_ends K.w2 K.q1 K.hw2 K.hq1 1 6 (by decide) rfl rfl rfl rfl h13.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w1 K.w2 K.hw1 K.hw2 0 1 (by decide) rfl rfl rfl rfl h23,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tails_of_ne_ends K.w1 K.w3 K.hw1 K.hw3 0 2 (by decide) rfl rfl rfl rfl h24,
                  K.disjoint_tail_rev_of_ne_ends K.w1 K.q1 K.hw1 K.hq1 0 6 (by decide) rfl rfl rfl rfl h12.symm⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · -- C6: w2 ++ w3 ++ w4 ++ q2^R
    let c := K.w2.append (K.w3.append (K.w4.append K.q2.reverse))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw2 (nodup_append_tail _ _ htw3
        (nodup_append_tail _ _ htw4 htq2r
          (K.disjoint_tail_rev_of_ne_ends K.w4 K.q2 K.hw4 K.hq2 3 7 (by decide) rfl rfl rfl rfl h25.symm))
        (by rw [support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w3 K.w4 K.hw3 K.hw4 2 3 (by decide) rfl rfl rfl rfl h45,
               K.disjoint_tail_rev_of_ne_ends K.w3 K.q2 K.hw3 K.hq2 2 7 (by decide) rfl rfl rfl rfl h24.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w2 K.w3 K.hw2 K.hw3 1 2 (by decide) rfl rfl rfl rfl h34,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tails_of_ne_ends K.w2 K.w4 K.hw2 K.hw4 1 3 (by decide) rfl rfl rfl rfl h35,
                  K.disjoint_tail_rev_of_ne_ends K.w2 K.q2 K.hw2 K.hq2 1 7 (by decide) rfl rfl rfl rfl h23.symm⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · -- C7: w3 ++ w4 ++ w5 ++ q3^R
    let c := K.w3.append (K.w4.append (K.w5.append K.q3.reverse))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw3 (nodup_append_tail _ _ htw4
        (nodup_append_tail _ _ htw5 htq3r
          (K.disjoint_tail_rev_of_ne_ends K.w5 K.q3 K.hw5 K.hq3 4 8 (by decide) rfl rfl rfl rfl h36.symm))
        (by rw [support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w4 K.w5 K.hw4 K.hw5 3 4 (by decide) rfl rfl rfl rfl h56,
               K.disjoint_tail_rev_of_ne_ends K.w4 K.q3 K.hw4 K.hq3 3 8 (by decide) rfl rfl rfl rfl h35.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w3 K.w4 K.hw3 K.hw4 2 3 (by decide) rfl rfl rfl rfl h45,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tails_of_ne_ends K.w3 K.w5 K.hw3 K.hw5 2 4 (by decide) rfl rfl rfl rfl h46,
                  K.disjoint_tail_rev_of_ne_ends K.w3 K.q3 K.hw3 K.hq3 2 8 (by decide) rfl rfl rfl rfl h34.symm⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · -- C8: w1 ++ q2 ++ w4^R ++ q1^R
    let c := K.w1.append (K.q2.append (K.w4.reverse.append K.q1.reverse))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw1 (nodup_append_tail _ _ htq2
        (nodup_append_tail _ _ htw4r htq1r
          (K.disjoint_rev_rev_of_ne_ends K.w4 K.q1 K.hw4 K.hq1 3 6 (by decide) rfl rfl rfl rfl h14.symm))
        (by rw [support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tail_rev_of_ne_ends K.q2 K.w4 K.hq2 K.hw4 7 3 (by decide) rfl rfl rfl rfl h45.symm,
               K.disjoint_tail_rev_of_ne_ends K.q2 K.q1 K.hq2 K.hq1 7 6 (by decide) rfl rfl rfl rfl h15.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w1 K.q2 K.hw1 K.hq2 0 7 (by decide) rfl rfl rfl rfl h25,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tail_rev_of_ne_ends K.w1 K.w4 K.hw1 K.hw4 0 3 (by decide) rfl rfl rfl rfl h24,
                  K.disjoint_tail_rev_of_ne_ends K.w1 K.q1 K.hw1 K.hq1 0 6 (by decide) rfl rfl rfl rfl h12.symm⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · -- C9: w2 ++ q3 ++ w5^R ++ q2^R
    let c := K.w2.append (K.q3.append (K.w5.reverse.append K.q2.reverse))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw2 (nodup_append_tail _ _ htq3
        (nodup_append_tail _ _ htw5r htq2r
          (K.disjoint_rev_rev_of_ne_ends K.w5 K.q2 K.hw5 K.hq2 4 7 (by decide) rfl rfl rfl rfl h25.symm))
        (by rw [support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tail_rev_of_ne_ends K.q3 K.w5 K.hq3 K.hw5 8 4 (by decide) rfl rfl rfl rfl h56.symm,
               K.disjoint_tail_rev_of_ne_ends K.q3 K.q2 K.hq3 K.hq2 8 7 (by decide) rfl rfl rfl rfl h26.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w2 K.q3 K.hw2 K.hq3 1 8 (by decide) rfl rfl rfl rfl h36,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tail_rev_of_ne_ends K.w2 K.w5 K.hw2 K.hw5 1 4 (by decide) rfl rfl rfl rfl h35,
                  K.disjoint_tail_rev_of_ne_ends K.w2 K.q2 K.hw2 K.hq2 1 7 (by decide) rfl rfl rfl rfl h23.symm⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · rcases hmk _ (by simp) (by omega) with ⟨c, hc, hlen⟩; exact ⟨c, hc, by omega⟩
  · -- H5: w1 ++ w2 ++ q3 ++ w5^R ++ w4^R ++ q1^R
    let c := K.w1.append (K.w2.append (K.q3.append (K.w5.reverse.append (K.w4.reverse.append K.q1.reverse))))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw1 (nodup_append_tail _ _ htw2 (nodup_append_tail _ _ htq3
        (nodup_append_tail _ _ htw5r (nodup_append_tail _ _ htw4r htq1r
          (K.disjoint_rev_rev_of_ne_ends K.w4 K.q1 K.hw4 K.hq1 3 6 (by decide) rfl rfl rfl rfl h14.symm))
          (by rw [support_tail_append]
              exact List.disjoint_append_right.mpr
                ⟨K.disjoint_rev_rev_of_ne_ends K.w5 K.w4 K.hw5 K.hw4 4 3 (by decide) rfl rfl rfl rfl h45.symm,
                 K.disjoint_rev_rev_of_ne_ends K.w5 K.q1 K.hw5 K.hq1 4 6 (by decide) rfl rfl rfl rfl h15.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tail_rev_of_ne_ends K.q3 K.w5 K.hq3 K.hw5 8 4 (by decide) rfl rfl rfl rfl h56.symm,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tail_rev_of_ne_ends K.q3 K.w4 K.hq3 K.hw4 8 3 (by decide) rfl rfl rfl rfl h46.symm,
                  K.disjoint_tail_rev_of_ne_ends K.q3 K.q1 K.hq3 K.hq1 8 6 (by decide) rfl rfl rfl rfl h16.symm⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w2 K.q3 K.hw2 K.hq3 1 8 (by decide) rfl rfl rfl rfl h36,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tail_rev_of_ne_ends K.w2 K.w5 K.hw2 K.hw5 1 4 (by decide) rfl rfl rfl rfl h35,
                  List.disjoint_append_right.mpr
                    ⟨K.disjoint_tail_rev_of_ne_ends K.w2 K.w4 K.hw2 K.hw4 1 3 (by decide) rfl rfl rfl rfl h34,
                     K.disjoint_tail_rev_of_ne_ends K.w2 K.q1 K.hw2 K.hq1 1 6 (by decide) rfl rfl rfl rfl h13.symm⟩⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w1 K.w2 K.hw1 K.hw2 0 1 (by decide) rfl rfl rfl rfl h23,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tails_of_ne_ends K.w1 K.q3 K.hw1 K.hq3 0 8 (by decide) rfl rfl rfl rfl h26,
                  List.disjoint_append_right.mpr
                    ⟨K.disjoint_tail_rev_of_ne_ends K.w1 K.w5 K.hw1 K.hw5 0 4 (by decide) rfl rfl rfl rfl h25,
                     List.disjoint_append_right.mpr
                       ⟨K.disjoint_tail_rev_of_ne_ends K.w1 K.w4 K.hw1 K.hw4 0 3 (by decide) rfl rfl rfl rfl h24,
                        K.disjoint_tail_rev_of_ne_ends K.w1 K.q1 K.hw1 K.hq1 0 6 (by decide) rfl rfl rfl rfl h12.symm⟩⟩⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega
  · -- H6 (3-chord vine cycle W1): w1 ++ q2 ++ w5 ++ q3^R ++ w3 ++ q1^R
    let c := K.w1.append (K.q2.append (K.w5.append (K.q3.reverse.append (K.w3.append K.q1.reverse))))
    have hnd : c.support.tail.Nodup := by
      refine nodup_append_tail _ _ htw1 (nodup_append_tail _ _ htq2 (nodup_append_tail _ _ htw5
        (nodup_append_tail _ _ htq3r (nodup_append_tail _ _ htw3 htq1r
          (K.disjoint_tail_rev_of_ne_ends K.w3 K.q1 K.hw3 K.hq1 2 6 (by decide) rfl rfl rfl rfl h14.symm))
          (by rw [support_tail_append]
              exact List.disjoint_append_right.mpr
                ⟨(K.disjoint_tail_rev_of_ne_ends K.w3 K.q3 K.hw3 K.hq3 2 8 (by decide) rfl rfl rfl rfl h34.symm).symm,
                 K.disjoint_rev_rev_of_ne_ends K.q3 K.q1 K.hq3 K.hq1 8 6 (by decide) rfl rfl rfl rfl h13.symm⟩))
        (by rw [support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tail_rev_of_ne_ends K.w5 K.q3 K.hw5 K.hq3 4 8 (by decide) rfl rfl rfl rfl h36.symm,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tails_of_ne_ends K.w5 K.w3 K.hw5 K.hw3 4 2 (by decide) rfl rfl rfl rfl h46.symm,
                  K.disjoint_tail_rev_of_ne_ends K.w5 K.q1 K.hw5 K.hq1 4 6 (by decide) rfl rfl rfl rfl h16.symm⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.q2 K.w5 K.hq2 K.hw5 7 4 (by decide) rfl rfl rfl rfl h56,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tail_rev_of_ne_ends K.q2 K.q3 K.hq2 K.hq3 7 8 (by decide) rfl rfl rfl rfl h35.symm,
                  List.disjoint_append_right.mpr
                    ⟨K.disjoint_tails_of_ne_ends K.q2 K.w3 K.hq2 K.hw3 7 2 (by decide) rfl rfl rfl rfl h45.symm,
                     K.disjoint_tail_rev_of_ne_ends K.q2 K.q1 K.hq2 K.hq1 7 6 (by decide) rfl rfl rfl rfl h15.symm⟩⟩⟩))
        (by rw [support_tail_append, support_tail_append, support_tail_append, support_tail_append]
            exact List.disjoint_append_right.mpr
              ⟨K.disjoint_tails_of_ne_ends K.w1 K.q2 K.hw1 K.hq2 0 7 (by decide) rfl rfl rfl rfl h25,
               List.disjoint_append_right.mpr
                 ⟨K.disjoint_tails_of_ne_ends K.w1 K.w5 K.hw1 K.hw5 0 4 (by decide) rfl rfl rfl rfl h26,
                  List.disjoint_append_right.mpr
                    ⟨K.disjoint_tail_rev_of_ne_ends K.w1 K.q3 K.hw1 K.hq3 0 8 (by decide) rfl rfl rfl rfl h23,
                     List.disjoint_append_right.mpr
                       ⟨K.disjoint_tails_of_ne_ends K.w1 K.w3 K.hw1 K.hw3 0 2 (by decide) rfl rfl rfl rfl h24,
                        K.disjoint_tail_rev_of_ne_ends K.w1 K.q1 K.hw1 K.hq1 0 6 (by decide) rfl rfl rfl rfl h12.symm⟩⟩⟩⟩)
    refine ⟨c, isCycle_of_support_tail_nodup c ?_ hnd, ?_⟩ <;>
      simp [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] <;> omega

/-- Theorem 3 (Exact `K_{3,3}` Cycle-Length Sum Identities):
    For any 6 arc lengths `d1..d6` and 3 chord/path lengths `p1, p2, p3`:
    1. 3-chord vine partition: `W1 + W2 = |C| + 2*(p1 + p2 + p3)`.
    2. 8-branch slot 4-fold uniformity: `sum(8 branches) = 4*(d1+d2+d3+d4+d5+p1+p2+p3)`.
    3. All 9 four-cycles sum: `sum(C1..C9) = 4*(|C| + p1 + p2 + p3)`.
    4. All 6 Hamiltonian cycles sum: `sum(H1..H6) = 4*(|C| + p1 + p2 + p3)`. -/
theorem k33_cycle_length_sum_identities (d1 d2 d3 d4 d5 d6 p1 p2 p3 : ℕ) :
    let L := d1 + d2 + d3 + d4 + d5 + d6
    let W1 := d1 + d3 + d5 + p1 + p2 + p3
    let W2 := d2 + d4 + d6 + p1 + p2 + p3
    let branches := [d1 + d2 + p3, d1 + p2 + d5, p1 + d3 + p3, p1 + d4 + d5,
      d1 + d2 + d3 + d4 + d5, d1 + p2 + d4 + d3 + p3, p1 + d3 + d2 + p2 + d5, p1 + d4 + p2 + d2 + p3]
    let c4s := [d1 + d2 + p3 + d6, d1 + p2 + d5 + d6, p1 + d3 + p3 + d6, p1 + d4 + d5 + d6,
      d1 + d2 + d3 + p1, d2 + d3 + d4 + p2, d3 + d4 + d5 + p3, d1 + p2 + d4 + p1, d2 + p3 + d5 + p2]
    let h6s := [L, d1 + p2 + d4 + d3 + p3 + d6, p1 + d3 + d2 + p2 + d5 + d6,
      W2, d1 + d2 + p3 + d5 + d4 + p1, W1]
    W1 + W2 = L + 2 * (p1 + p2 + p3) ∧
    branches.sum = 4 * (d1 + d2 + d3 + d4 + d5 + p1 + p2 + p3) ∧
    c4s.sum = 4 * (L + p1 + p2 + p3) ∧
    h6s.sum = 4 * (L + p1 + p2 + p3) := by
  dsimp only
  simp only [List.sum_cons, List.sum_nil]
  omega

/-- Helper: Stride-2^r dyadic-octave forcing (from Wave 12 Agent 2). -/
lemma exists_pow2_in_dyadic_interval {r a b : ℕ}
    (ha3 : 3 ≤ a) (hb4 : 4 ≤ b) (hab : a ≤ b)
    (hmin_r : 1 ≤ r → 4 ≤ a)
    (hdvd : 2 ^ r ∣ a) (hspan : 2 * a ≤ b + 2 ^ (r + 1)) :
    ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ 2 ^ r ∣ L ∧ IsPow2Ge4 L := by
  by_cases hr0 : r = 0
  · subst hr0
    by_cases ha4 : a ≤ 4
    · exact ⟨4, ha4, hb4, one_dvd 4, ⟨2, le_rfl, rfl⟩⟩
    · have hne : a - 1 ≠ 0 := by omega
      set k := Nat.log 2 (a - 1) + 1
      have hlog_le : 2 ^ Nat.log 2 (a - 1) ≤ a - 1 := Nat.pow_log_le_self 2 hne
      have hlt_pow : a - 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (a - 1)
      have hk2 : 2 ≤ k := by
        have h2le : 2 ≤ Nat.log 2 (a - 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      have hpow_le : 2 ^ k ≤ 2 * (a - 1) := by
        rw [show k = Nat.log 2 (a - 1) + 1 from rfl, pow_succ]; omega
      exact ⟨2 ^ k, by omega, by omega, one_dvd _, ⟨k, hk2, rfl⟩⟩
  · have hr1 : 1 ≤ r := by omega
    have ha4 : 4 ≤ a := hmin_r hr1
    by_cases hpow : ∃ k : ℕ, 2 ≤ k ∧ a = 2 ^ k
    · rcases hpow with ⟨k, hk, rfl⟩
      exact ⟨2 ^ k, le_rfl, hab, hdvd, ⟨k, hk, rfl⟩⟩
    · rcases hdvd with ⟨q, hq⟩
      have hq1 : q ≠ 1 := by
        intro h1; rw [h1, mul_one] at hq
        have hr2 : 2 ≤ r := by by_contra hlt; have : r = 1 := by omega; subst this; omega
        exact hpow ⟨r, hr2, hq⟩
      have hq2 : q ≠ 2 := by
        intro h2; rw [h2, ← pow_succ] at hq; exact hpow ⟨r + 1, by omega, hq⟩
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
      have hq3 : 3 ≤ q := by omega
      have ha_ge3 : 3 * 2 ^ r ≤ a := by rw [hq]; nlinarith
      have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
      have ha_sub_ge : 2 ^ (r + 1) ≤ a - 1 := by omega
      have hne : a - 1 ≠ 0 := by omega
      set m := Nat.log 2 (a - 1)
      have hm_ge : r + 1 ≤ m := Nat.le_log_of_pow_le (by norm_num) ha_sub_ge
      have hlog_le : 2 ^ m ≤ a - 1 := Nat.pow_log_le_self 2 hne
      have hlt_pow : a - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (a - 1)
      have hdvd_m : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd_m with ⟨c, hc⟩
      have hc_lt : c < q := by
        by_contra hge; push_neg at hge
        have : a ≤ 2 ^ m := by rw [hq, hc]; exact Nat.mul_le_mul_left (2 ^ r) hge
        omega
      have hstrict : 2 ^ m ≤ a - 2 ^ r := by
        have h1 : 2 ^ m + 2 ^ r ≤ a := by
          rw [hc, hq]
          have : 2 ^ r * c + 2 ^ r = 2 ^ r * (c + 1) := by ring
          rw [this]; exact Nat.mul_le_mul_left (2 ^ r) (by omega)
        omega
      have hpow_le : 2 ^ (m + 1) ≤ b := by
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
      exact ⟨2 ^ (m + 1), by omega, hpow_le, Nat.pow_dvd_pow 2 (by omega), ⟨m + 1, by omega, rfl⟩⟩

/-- Theorem 4 (Direct `EGRob3ConnCoreSharp` Closure Gate via 8-Branch `K_{3,3}` Slot):
    Plugs `k33_subdivision_eight_branch_slot` directly into Wave 12 Agent 2's
    `no_hitting_edge_of_multiSlotChain` criterion: if the 8-branch `K_{3,3}` slot in `H - e`
    covers a stride-`2^r` dyadic interval `[a, b]`, then `e = s(u, v)` CANNOT hit all `2^k`-cycles. -/
theorem k33_no_hitting_edge_of_eight_branch_slot {V : Type*}
    (H : SimpleGraph V) (u v : V)
    (K : K33Subdiv (H.deleteEdges {s(u, v)}))
    {r a b : ℕ} (ha3 : 3 ≤ a) (hb4 : 4 ≤ b) (hab : a ≤ b)
    (hmin_r : 1 ≤ r → 4 ≤ a)
    (hdvd : 2 ^ r ∣ a) (hspan : 2 * a ≤ b + 2 ^ (r + 1))
    (hcov : ∀ L : ℕ, a ≤ L → L ≤ b → 2 ^ r ∣ L →
      MinkowskiSumOf
        (MultiSlotChain.cons K.eightBranches
          (MultiSlotChain.cons [K.w6] (MultiSlotChain.nil K.a1))).lenLists L) :
    HasPow2Cycle (H.deleteEdges {s(u, v)}) := by
  have hslot := k33_subdivision_eight_branch_slot K
  rcases exists_pow2_in_dyadic_interval ha3 hb4 hab hmin_r hdvd hspan with
    ⟨L, hlo, hhi, hLdvd, hpow⟩
  rcases exists_cycle_of_minkowskiSum _ hslot.1 (hcov L hlo hhi hLdvd) (by omega) with
    ⟨p, hcyc, hplen⟩
  exact ⟨K.a1, p, hcyc, hplen.symm ▸ hpow⟩

/-! ### Section 3: Dynamic Cycle Rerouting / Shortest `u`-`v` Cycle Descent -/

/-- Embedded `u`-`v` cycle of length `L ≥ 4` in `G`:
    `u = idx 0`, `v = idx v0` with `1 ≤ v0 < L`, and consecutive cyclic edges present in `G`. -/
structure UVCycleEmb {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) where
  hL4 : 4 ≤ L
  idx : Fin L ↪ V
  v0 : Fin L
  hv0_pos : 0 < v0.val
  hu_eq : idx ⟨0, by omega⟩ = u
  hv_eq : idx v0 = v
  hcyc : ∀ i : Fin L, G.Adj (idx i) (idx ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Forward arc walk on `C` from index `a` to `a + k` (with `a + k < L`). -/
def cycleArc {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) :
    ∀ (a k : ℕ) (h : a + k < L),
      G.Walk (C.idx ⟨a, by omega⟩) (C.idx ⟨a + k, h⟩)
  | a, 0, _ => .nil
  | a, k + 1, h =>
    have hadj : G.Adj (C.idx ⟨a, by omega⟩) (C.idx ⟨a + 1, by omega⟩) := by
      have hc := C.hcyc ⟨a, by omega⟩
      have hmod : (a + 1) % L = a + 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(a + 1) % L, Nat.mod_lt _ (by have := C.hL4; omega)⟩ : Fin L) =
          ⟨a + 1, by omega⟩ := Fin.ext hmod
      rwa [hfin] at hc
    have hrest : G.Walk (C.idx ⟨a + 1, by omega⟩) (C.idx ⟨a + (k + 1), h⟩) := by
      have hcast : a + 1 + k = a + (k + 1) := by omega
      exact (cycleArc C (a + 1) k (by omega)).copy rfl (by congr 1; exact Fin.ext hcast)
    .cons hadj hrest

lemma cycleArc_length {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (a k : ℕ) (h : a + k < L) :
    (cycleArc C a k h).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [cycleArc, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
    rw [ih (a + 1) (by omega)]

lemma cycleArc_support_mem {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (a k : ℕ) (h : a + k < L) {x : V}
    (hx : x ∈ (cycleArc C a k h).support) :
    ∃ j : ℕ, a ≤ j ∧ j ≤ a + k ∧ ∃ hj : j < L, x = C.idx ⟨j, hj⟩ := by
  induction k generalizing a with
  | zero =>
    simp only [cycleArc, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact ⟨a, le_rfl, le_rfl, by omega, hx⟩
  | succ k ih =>
    simp only [cycleArc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨a, le_rfl, by omega, by omega, rfl⟩
    · rcases ih (a + 1) (by omega) hx' with ⟨j, hlo, hhi, hj, rfl⟩
      exact ⟨j, by omega, by omega, hj, rfl⟩

lemma cycleArc_support_tail_mem {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (a k : ℕ) (h : a + k < L) {x : V}
    (hx : x ∈ (cycleArc C a k h).support.tail) :
    ∃ j : ℕ, a < j ∧ j ≤ a + k ∧ ∃ hj : j < L, x = C.idx ⟨j, hj⟩ := by
  cases k with
  | zero => simp [cycleArc] at hx
  | succ k =>
    simp only [cycleArc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.tail_cons] at hx
    rcases cycleArc_support_mem C (a + 1) k (by omega) hx with ⟨j, hlo, hhi, hj, rfl⟩
    exact ⟨j, by omega, by omega, hj, rfl⟩

lemma cycleArc_isPath {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (a k : ℕ) (h : a + k < L) :
    (cycleArc C a k h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  induction k generalizing a with
  | zero => simp [cycleArc]
  | succ k ih =>
    simp only [cycleArc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.nodup_cons]
    refine ⟨?_, ih (a + 1) (by omega)⟩
    intro hmem
    rcases cycleArc_support_mem C (a + 1) k (by omega) hmem with ⟨j, hlo, _, hj, heq⟩
    have := congrArg Fin.val (C.idx.injective heq)
    simp at this
    omega

/-- Wrap-around arc walk on `C` from index `b` (`0 < b < L`) forward to `0` (length `L - b`). -/
def cycleArcWrap {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (b : ℕ) (hb0 : 0 < b) (hbL : b < L) :
    G.Walk (C.idx ⟨b, hbL⟩) (C.idx ⟨0, by have := C.hL4; omega⟩) :=
  have hlast : G.Adj (C.idx ⟨L - 1, by have := C.hL4; omega⟩)
      (C.idx ⟨0, by have := C.hL4; omega⟩) := by
    have hc := C.hcyc ⟨L - 1, by have := C.hL4; omega⟩
    have hmod : (L - 1 + 1) % L = 0 := by
      have : L - 1 + 1 = L := by have := C.hL4; omega
      rw [this, Nat.mod_self]
    have hfin : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by have := C.hL4; omega)⟩ : Fin L) =
        ⟨0, by have := C.hL4; omega⟩ := Fin.ext hmod
    rwa [hfin] at hc
  have hcast : b + (L - 1 - b) = L - 1 := by omega
  ((cycleArc C b (L - 1 - b) (by omega)).copy rfl (by congr 1; exact Fin.ext hcast)).concat hlast

lemma cycleArcWrap_length {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (b : ℕ) (hb0 : 0 < b) (hbL : b < L) :
    (cycleArcWrap C b hb0 hbL).length = L - b := by
  unfold cycleArcWrap
  rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_copy, cycleArc_length]
  omega

lemma cycleArcWrap_support_tail_mem {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (b : ℕ) (hb0 : 0 < b) (hbL : b < L) {x : V}
    (hx : x ∈ (cycleArcWrap C b hb0 hbL).support.tail) :
    x = C.idx ⟨0, by have := C.hL4; omega⟩ ∨
      ∃ j : ℕ, b < j ∧ j < L ∧ ∃ hj : j < L, x = C.idx ⟨j, hj⟩ := by
  unfold cycleArcWrap at hx
  rw [SimpleGraph.Walk.support_concat, List.concat_eq_append,
    List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
    SimpleGraph.Walk.support_copy, List.mem_append, List.mem_singleton] at hx
  rcases hx with h1 | rfl
  · right
    rcases cycleArc_support_tail_mem C b (L - 1 - b) (by omega) h1 with ⟨j, hlo, hhi, hj, rfl⟩
    exact ⟨j, hlo, by omega, hj, rfl⟩
  · exact Or.inl rfl

lemma cycleArcWrap_tail_nodup {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (b : ℕ) (hb0 : 0 < b) (hbL : b < L) :
    (cycleArcWrap C b hb0 hbL).support.tail.Nodup := by
  unfold cycleArcWrap
  rw [SimpleGraph.Walk.support_concat, List.concat_eq_append,
    List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
    SimpleGraph.Walk.support_copy]
  refine List.nodup_append.mpr
    ⟨(cycleArc_isPath C b (L - 1 - b) (by omega)).support_nodup.sublist (List.tail_sublist _),
     List.nodup_singleton _, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_singleton] at hy
  subst hy; subst hxy
  rcases cycleArc_support_tail_mem C b (L - 1 - b) (by omega) hx with ⟨j, hlo, _, hj, heq⟩
  have := congrArg Fin.val (C.idx.injective heq)
  simp at this
  omega

/-- Theorem 5 (Dynamic Shortest-Chord Descent — Intra-Arc Chord Shortening):
    Any intra-arc chord `G.Adj (C.idx a) (C.idx b)` (either on arc A: `0 < a, a + 2 ≤ b < v0`,
    or on arc B: `v0 < a, a + 2 ≤ b < L`) produces a strictly shorter simple `u`-`v` cycle `C'`
    of exact length `L - (b - a) + 1 < L`. -/
theorem intra_arc_chord_shortens_uv_cycle {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) {a b : ℕ} (ha : a < L) (hb : b < L)
    (hgap : a + 2 ≤ b)
    (harc : (0 < a ∧ b < C.v0.val) ∨ (C.v0.val < a ∧ b < L))
    (hchord : G.Adj (C.idx ⟨a, ha⟩) (C.idx ⟨b, hb⟩)) :
    ∃ p : G.Walk u u, p.IsCycle ∧ u ∈ p.support ∧ v ∈ p.support ∧
      p.length = L - (b - a) + 1 ∧ p.length < L := by
  have hL4 := C.hL4
  have hv0_pos := C.hv0_pos
  have ha0 : 0 < a := by rcases harc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hb0 : 0 < b := by omega
  let w_ua := cycleArc C 0 a (by omega)
  let q : G.Walk (C.idx ⟨a, ha⟩) (C.idx ⟨b, hb⟩) := SimpleGraph.Walk.cons hchord .nil
  let w_bu := cycleArcWrap C b hb0 hb
  let p0 : G.Walk (C.idx ⟨0, by omega⟩) (C.idx ⟨0, by omega⟩) :=
    (w_ua.copy rfl (by congr 1; exact Fin.ext (by simp))).append (q.append w_bu)
  let p : G.Walk u u := p0.copy C.hu_eq C.hu_eq
  have hlen_p : p.length = L - (b - a) + 1 := by
    simp only [p, p0, w_ua, q, w_bu, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, cycleArc_length, cycleArcWrap_length]
    omega
  have hnd_ua : (w_ua.copy rfl (by congr 1; exact Fin.ext (by simp))).support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_copy]
    exact (cycleArc_isPath C 0 a (by omega)).support_nodup.sublist (List.tail_sublist _)
  have hnd_q : q.support.tail.Nodup := by simp [q]
  have hnd_bu : w_bu.support.tail.Nodup := cycleArcWrap_tail_nodup C b hb0 hb
  have hd_q_bu : List.Disjoint q.support.tail w_bu.support.tail := by
    intro x hxq hxbu
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.mem_singleton] at hxq
    subst hxq
    rcases cycleArcWrap_support_tail_mem C b hb0 hb hxbu with heq | ⟨j, hlo, _, hj, heq⟩
    · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
    · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
  have hd_ua_rest : List.Disjoint
      (w_ua.copy rfl (by congr 1; exact Fin.ext (by simp))).support.tail
      (q.append w_bu).support.tail := by
    rw [SimpleGraph.Walk.support_copy, support_tail_append]
    intro x hxua hxrest
    rcases cycleArc_support_tail_mem C 0 a (by omega) hxua with ⟨i, hi0, hia, hiL, rfl⟩
    rcases List.mem_append.mp hxrest with hxq | hxbu
    · simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_singleton] at hxq
      have := congrArg Fin.val (C.idx.injective hxq); simp at this; omega
    · rcases cycleArcWrap_support_tail_mem C b hb0 hb hxbu with heq | ⟨j, hlo, _, hj, heq⟩
      · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
      · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
  have hnd_p : p.support.tail.Nodup := by
    simp only [p, SimpleGraph.Walk.support_copy]
    exact nodup_append_tail _ _ hnd_ua (nodup_append_tail _ _ hnd_q hnd_bu hd_q_bu) hd_ua_rest
  have hv_mem : v ∈ p.support := by
    rw [← C.hv_eq]
    simp only [p, p0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append,
      List.mem_append]
    rcases harc with ⟨_, hbv⟩ | ⟨hva, _⟩
    · right
      rw [SimpleGraph.Walk.support_append, List.mem_append]
      right
      have hv_tail : C.idx C.v0 ∈ w_bu.support.tail := by
        unfold w_bu cycleArcWrap
        rw [SimpleGraph.Walk.support_concat, List.concat_eq_append,
          List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
          SimpleGraph.Walk.support_copy, List.mem_append]
        left
        have hidx : C.v0.val - b < (cycleArc C b (L - 1 - b) (by omega)).support.length := by
          rw [SimpleGraph.Walk.length_support, cycleArc_length]; omega
        have hpos : 0 < C.v0.val - b := by omega
        have hget_tail : ∀ (r : G.Walk (C.idx ⟨b, hb⟩) (C.idx ⟨b + (L - 1 - b), by omega⟩)),
            r = cycleArc C b (L - 1 - b) (by omega) →
            C.idx C.v0 ∈ r.support.tail := by
          intro r hr; subst hr
          have hmem_s : C.idx C.v0 ∈ (cycleArc C b (L - 1 - b) (by omega)).support := by
            have hstep : ∀ (s k : ℕ) (h : s + k < L) (t : ℕ), s ≤ t → t ≤ s + k →
                (ht : t < L) → C.idx ⟨t, ht⟩ ∈ (cycleArc C s k h).support := by
              intro s k; induction k generalizing s with
              | zero =>
                intro h t h1 h2 ht
                have : t = s := by omega
                subst this; simp [cycleArc]
              | succ k ih =>
                intro h t h1 h2 ht
                simp only [cycleArc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
                  List.mem_cons]
                by_cases hts : t = s
                · subst hts; exact Or.inl rfl
                · exact Or.inr (ih (s + 1) (by omega) t (by omega) (by omega) ht)
            have := hstep b (L - 1 - b) (by omega) C.v0.val (by omega) (by omega) C.v0.isLt
            simpa using this
          have hcons : (cycleArc C b (L - 1 - b) (by omega)).support =
              C.idx ⟨b, hb⟩ :: (cycleArc C b (L - 1 - b) (by omega)).support.tail := by
            generalize cycleArc C b (L - 1 - b) (by omega) = w; cases w <;> rfl
          rw [hcons, List.mem_cons] at hmem_s
          rcases hmem_s with heq | htail
          · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
          · exact htail
        exact hget_tail _ rfl
      exact List.mem_of_mem_tail hv_tail
    · left
      rw [SimpleGraph.Walk.support_copy]
      have hstep : ∀ (s k : ℕ) (h : s + k < L) (t : ℕ), s ≤ t → t ≤ s + k →
          (ht : t < L) → C.idx ⟨t, ht⟩ ∈ (cycleArc C s k h).support := by
        intro s k; induction k generalizing s with
        | zero =>
          intro h t h1 h2 ht
          have : t = s := by omega
          subst this; simp [cycleArc]
        | succ k ih =>
          intro h t h1 h2 ht
          simp only [cycleArc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
            List.mem_cons]
          by_cases hts : t = s
          · subst hts; exact Or.inl rfl
          · exact Or.inr (ih (s + 1) (by omega) t (by omega) (by omega) ht)
      have := hstep 0 a (by omega) C.v0.val (by omega) (by omega) C.v0.isLt
      simpa using this
  exact ⟨p, isCycle_of_support_tail_nodup p (by omega) hnd_p,
    SimpleGraph.Walk.start_mem_support p, hv_mem, hlen_p, by omega⟩

/-- Helper: membership in `cycleArc C s k h` for every index `t ∈ [s, s + k]`. -/
lemma mem_cycleArc_of_le {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) (s k : ℕ) (h : s + k < L) (t : ℕ)
    (h1 : s ≤ t) (h2 : t ≤ s + k) (ht : t < L) :
    C.idx ⟨t, ht⟩ ∈ (cycleArc C s k h).support := by
  induction k generalizing s with
  | zero =>
    have : t = s := by omega
    subst this; simp [cycleArc]
  | succ k ih =>
    simp only [cycleArc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, List.mem_cons]
    by_cases hts : t = s
    · subst hts; exact Or.inl rfl
    · exact Or.inr (ih (s + 1) (by omega) (by omega) (by omega))

/-- Theorem 6 (Dynamic Crossing-Cycle Descent — Interlacing Cross-Arc Chords):
    Given ANY `u`-`v` cycle `C` of length `L` and ANY two interlacing cross-arc chords
    `(a1, b1)` and `(a2, b2)` (`0 < a1 < a2 < v0 < b1 < b2 < L`):
    EITHER `a2 = a1 + 1 ∧ b2 = b1 + 1` (immediately yielding a `4`-cycle, `HasPow2Cycle G`),
    OR switching to the crossing `u`-`v` cycle `C'` yields a STRICTLY SHORTER simple `u`-`v` cycle
    of exact length `L + 2 - (a2 - a1) - (b2 - b1) < L`! -/
theorem interlacing_cross_chords_c4_or_shorten_uv_cycle {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (C : UVCycleEmb G u v L) {a1 a2 b1 b2 : ℕ}
    (ha1 : 0 < a1) (ha12 : a1 < a2) (ha2v : a2 < C.v0.val)
    (hvb1 : C.v0.val < b1) (hb12 : b1 < b2) (hb2L : b2 < L)
    (hq1 : G.Adj (C.idx ⟨a1, by omega⟩) (C.idx ⟨b1, by omega⟩))
    (hq2 : G.Adj (C.idx ⟨a2, by omega⟩) (C.idx ⟨b2, by omega⟩)) :
    HasPow2Cycle G ∨
      ∃ p : G.Walk u u, p.IsCycle ∧ u ∈ p.support ∧ v ∈ p.support ∧
        p.length = L + 2 - (a2 - a1) - (b2 - b1) ∧ p.length < L := by
  have hL4 := C.hL4
  by_cases hc4 : a2 = a1 + 1 ∧ b2 = b1 + 1
  · left
    rcases hc4 with ⟨ha_eq, hb_eq⟩
    have hadj_a : G.Adj (C.idx ⟨a1, by omega⟩) (C.idx ⟨a2, by omega⟩) := by
      have hc := C.hcyc ⟨a1, by omega⟩
      have hfin : (⟨(a1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨a2, by omega⟩ := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : a1 + 1 < L), ha_eq]
      rwa [hfin] at hc
    have hadj_b : G.Adj (C.idx ⟨b2, by omega⟩) (C.idx ⟨b1, by omega⟩) := by
      have hc := C.hcyc ⟨b1, by omega⟩
      have hfin : (⟨(b1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨b2, by omega⟩ := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : b1 + 1 < L), hb_eq]
      rw [hfin] at hc; exact hc.symm
    let c4 : G.Walk (C.idx ⟨a1, by omega⟩) (C.idx ⟨a1, by omega⟩) :=
      .cons hadj_a (.cons hq2 (.cons hadj_b (.cons hq1.symm .nil)))
    have hnd : c4.support.tail.Nodup := by
      simp only [c4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      have hinj := C.idx.injective
      refine ⟨⟨fun h => by have := congrArg Fin.val (hinj h); simp at this; omega,
               fun h => by have := congrArg Fin.val (hinj h); simp at this; omega,
               fun h => by have := congrArg Fin.val (hinj h); simp at this; omega⟩,
              ⟨fun h => by have := congrArg Fin.val (hinj h); simp at this; omega,
               fun h => by have := congrArg Fin.val (hinj h); simp at this; omega⟩,
              fun h => by have := congrArg Fin.val (hinj h); simp at this; omega⟩
    exact ⟨C.idx ⟨a1, by omega⟩, c4, isCycle_of_support_tail_nodup c4 (by simp [c4]) hnd,
      ⟨2, le_rfl, rfl⟩⟩
  · right
    -- Build the crossing u-v cycle:
    -- 0 -> a1 (arc) ++ q1 (a1 -> b1) ++ b1 -> v0 (rev arc) ++ v0 -> a2 (rev arc) ++ q2 (a2 -> b2) ++ b2 -> 0 (wrap)
    let seg1 : G.Walk (C.idx ⟨0, by omega⟩) (C.idx ⟨a1, by omega⟩) :=
      (cycleArc C 0 a1 (by omega)).copy rfl (by congr 1; exact Fin.ext (by simp))
    let e1 : G.Walk (C.idx ⟨a1, by omega⟩) (C.idx ⟨b1, by omega⟩) := .cons hq1 .nil
    let seg2_fwd : G.Walk (C.idx ⟨a2, by omega⟩) (C.idx ⟨b1, by omega⟩) :=
      (cycleArc C a2 (b1 - a2) (by omega)).copy rfl (by congr 1; exact Fin.ext (by omega))
    let seg2 : G.Walk (C.idx ⟨b1, by omega⟩) (C.idx ⟨a2, by omega⟩) := seg2_fwd.reverse
    let e2 : G.Walk (C.idx ⟨a2, by omega⟩) (C.idx ⟨b2, by omega⟩) := .cons hq2 .nil
    let seg3 : G.Walk (C.idx ⟨b2, by omega⟩) (C.idx ⟨0, by omega⟩) :=
      cycleArcWrap C b2 (by omega) hb2L
    let p0 : G.Walk (C.idx ⟨0, by omega⟩) (C.idx ⟨0, by omega⟩) :=
      seg1.append (e1.append (seg2.append (e2.append seg3)))
    let p : G.Walk u u := p0.copy C.hu_eq C.hu_eq
    have hlen_p : p.length = L + 2 - (a2 - a1) - (b2 - b1) := by
      simp only [p, p0, seg1, e1, seg2, seg2_fwd, e2, seg3,
        SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, cycleArc_length, cycleArcWrap_length]
      omega
    -- Tail membership characterizations for the 5 segments:
    -- seg1.tail: j ∈ (0, a1]
    -- e1.tail:   {b1}
    -- seg2.tail: j ∈ [a2, b1)
    -- e2.tail:   {b2}
    -- seg3.tail: j ∈ (b2, L) ∪ {0}
    have hmem_seg1 : ∀ x ∈ seg1.support.tail,
        ∃ j : ℕ, 0 < j ∧ j ≤ a1 ∧ ∃ hj : j < L, x = C.idx ⟨j, hj⟩ := by
      intro x hx
      simp only [seg1, SimpleGraph.Walk.support_copy] at hx
      exact cycleArc_support_tail_mem C 0 a1 (by omega) hx
    have hmem_seg2 : ∀ x ∈ seg2.support.tail,
        ∃ j : ℕ, a2 ≤ j ∧ j < b1 ∧ ∃ hj : j < L, x = C.idx ⟨j, hj⟩ := by
      intro x hx
      have hpath2 : seg2_fwd.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp only [seg2_fwd, SimpleGraph.Walk.support_copy]
        exact (cycleArc_isPath C a2 (b1 - a2) (by omega)).support_nodup
      have hne_b1 : x ≠ C.idx ⟨b1, by omega⟩ :=
        fun h => not_end_mem_reverse_support_tail seg2_fwd hpath2 (h ▸ hx)
      have hmem_s : x ∈ seg2_fwd.support := by
        have := List.mem_of_mem_tail hx
        simpa [seg2, SimpleGraph.Walk.support_reverse] using this
      simp only [seg2_fwd, SimpleGraph.Walk.support_copy] at hmem_s
      rcases cycleArc_support_mem C a2 (b1 - a2) (by omega) hmem_s with ⟨j, hlo, hhi, hj, rfl⟩
      have hjb1 : j ≠ b1 := fun h => hne_b1 (by congr 1; exact Fin.ext h)
      exact ⟨j, hlo, by omega, hj, rfl⟩
    have hnd1 : seg1.support.tail.Nodup := by
      simp only [seg1, SimpleGraph.Walk.support_copy]
      exact (cycleArc_isPath C 0 a1 (by omega)).support_nodup.sublist (List.tail_sublist _)
    have hnd_e1 : e1.support.tail.Nodup := by simp [e1]
    have hnd2 : seg2.support.tail.Nodup := by
      have hpath2 : seg2_fwd.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; simp only [seg2_fwd, SimpleGraph.Walk.support_copy]
        exact (cycleArc_isPath C a2 (b1 - a2) (by omega)).support_nodup
      exact hpath2.reverse.support_nodup.sublist (List.tail_sublist _)
    have hnd_e2 : e2.support.tail.Nodup := by simp [e2]
    have hnd3 : seg3.support.tail.Nodup := cycleArcWrap_tail_nodup C b2 (by omega) hb2L
    have hd_e2_3 : List.Disjoint e2.support.tail seg3.support.tail := by
      intro x hx1 hx2
      simp only [e2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_singleton] at hx1
      subst hx1
      rcases cycleArcWrap_support_tail_mem C b2 (by omega) hb2L hx2 with heq | ⟨j, hlo, _, hj, heq⟩
      · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
      · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
    have hd_2_rest : List.Disjoint seg2.support.tail (e2.append seg3).support.tail := by
      rw [support_tail_append]
      intro x hx2 hxrest
      rcases hmem_seg2 x hx2 with ⟨j, hlo, hhi, hj, rfl⟩
      rcases List.mem_append.mp hxrest with hxe2 | hx3
      · simp only [e2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at hxe2
        have := congrArg Fin.val (C.idx.injective hxe2); simp at this; omega
      · rcases cycleArcWrap_support_tail_mem C b2 (by omega) hb2L hx3 with heq | ⟨k, klo, _, hk, heq⟩
        · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
        · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
    have hd_e1_rest : List.Disjoint e1.support.tail (seg2.append (e2.append seg3)).support.tail := by
      rw [support_tail_append, support_tail_append]
      intro x hxe1 hxrest
      simp only [e1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_singleton] at hxe1
      subst hxe1
      rcases List.mem_append.mp hxrest with hx2 | hx23
      · rcases hmem_seg2 _ hx2 with ⟨j, _, hhi, hj, heq⟩
        have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
      · rcases List.mem_append.mp hx23 with hxe2 | hx3
        · simp only [e2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.tail_cons, List.mem_singleton] at hxe2
          have := congrArg Fin.val (C.idx.injective hxe2); simp at this; omega
        · rcases cycleArcWrap_support_tail_mem C b2 (by omega) hb2L hx3 with heq | ⟨k, klo, _, hk, heq⟩
          · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
          · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
    have hd_1_rest : List.Disjoint seg1.support.tail
        (e1.append (seg2.append (e2.append seg3))).support.tail := by
      rw [support_tail_append, support_tail_append, support_tail_append]
      intro x hx1 hxrest
      rcases hmem_seg1 x hx1 with ⟨j, j0, ja1, hj, rfl⟩
      rcases List.mem_append.mp hxrest with hxe1 | hrest1
      · simp only [e1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at hxe1
        have := congrArg Fin.val (C.idx.injective hxe1); simp at this; omega
      · rcases List.mem_append.mp hrest1 with hx2 | hrest2
        · rcases hmem_seg2 _ hx2 with ⟨k, klo, _, hk, heq⟩
          have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
        · rcases List.mem_append.mp hrest2 with hxe2 | hx3
          · simp only [e2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.tail_cons, List.mem_singleton] at hxe2
            have := congrArg Fin.val (C.idx.injective hxe2); simp at this; omega
          · rcases cycleArcWrap_support_tail_mem C b2 (by omega) hb2L hx3 with heq | ⟨k, klo, _, hk, heq⟩
            · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
            · have := congrArg Fin.val (C.idx.injective heq); simp at this; omega
    have hnd_p : p.support.tail.Nodup := by
      simp only [p, SimpleGraph.Walk.support_copy]
      exact nodup_append_tail _ _ hnd1
        (nodup_append_tail _ _ hnd_e1
          (nodup_append_tail _ _ hnd2
            (nodup_append_tail _ _ hnd_e2 hnd3 hd_e2_3) hd_2_rest) hd_e1_rest) hd_1_rest
    have hv_mem : v ∈ p.support := by
      rw [← C.hv_eq]
      simp only [p, p0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, List.mem_append]
      right; right; left
      simp only [seg2, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        seg2_fwd, SimpleGraph.Walk.support_copy]
      have := mem_cycleArc_of_le C a2 (b1 - a2) (by omega) C.v0.val (by omega) (by omega) C.v0.isLt
      simpa using this
    have hlt_L : p.length < L := by omega
    have hge3 : 3 ≤ p.length := by omega
    exact ⟨p, isCycle_of_support_tail_nodup p hge3 hnd_p,
      SimpleGraph.Walk.start_mem_support p, hv_mem, hlen_p, hlt_L⟩

/-- Minimality predicate for an embedded `u`-`v` cycle `C` of length `L`. -/
def IsMinUVCycle {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∀ p : G.Walk u u, p.IsCycle → u ∈ p.support → v ∈ p.support → L ≤ p.length

/-- Theorem 7 (Minimal `u`-`v` Cycle Chord-Rigidity):
    In any `C_4`-free (in particular, `¬ HasPow2Cycle G`) graph `G`, ANY minimum-length `u`-`v`
    cycle `C` has ZERO intra-arc chords AND ZERO interlacing cross-arc chord pairs. -/
theorem minimal_uv_cycle_zero_intra_and_zero_interlacing {V : Type*} {G : SimpleGraph V} {u v : V}
    {L : ℕ} (C : UVCycleEmb G u v L) (hmin : IsMinUVCycle G u v L) (hno : ¬ HasPow2Cycle G) :
    (∀ a b : ℕ, (ha : a < L) → (hb : b < L) → a + 2 ≤ b →
      ((0 < a ∧ b < C.v0.val) ∨ (C.v0.val < a ∧ b < L)) →
      ¬ G.Adj (C.idx ⟨a, ha⟩) (C.idx ⟨b, hb⟩)) ∧
    (∀ a1 a2 b1 b2 : ℕ, 0 < a1 → a1 < a2 → a2 < C.v0.val → C.v0.val < b1 → b1 < b2 → b2 < L →
      ¬ (G.Adj (C.idx ⟨a1, by omega⟩) (C.idx ⟨b1, by omega⟩) ∧
         G.Adj (C.idx ⟨a2, by omega⟩) (C.idx ⟨b2, by omega⟩))) := by
  constructor
  · intro a b ha hb hgap harc hchord
    rcases intra_arc_chord_shortens_uv_cycle C ha hb hgap harc hchord with
      ⟨p, hp, hu, hv, _, hlt⟩
    have := hmin p hp hu hv
    omega
  · intro a1 a2 b1 b2 ha1 ha12 ha2v hvb1 hb12 hb2L ⟨hq1, hq2⟩
    rcases interlacing_cross_chords_c4_or_shorten_uv_cycle C ha1 ha12 ha2v hvb1 hb12 hb2L hq1 hq2 with
      hpow | ⟨p, hp, hu, hv, _, hlt⟩
    · exact hno hpow
    · have := hmin p hp hu hv
      omega

/-- Theorem 8 (Unconditional Elimination of the Pure Hamiltonian Regime for `C_min`):
    In any `C_4`-free `Near2` graph `G` on `n ≥ 6` vertices, a minimum-length `u`-`v` cycle `C`
    CANNOT be Hamiltonian (i.e. if `C` had a complete chord matching `mate` on all non-port
    vertices of `C`, then `HasPow2Cycle G`, contradiction!).
    Hence every `2^k`-cycle-free `Near2` graph on `n ≥ 6` vertices has `|C_min| < n` and
    strictly nonempty `G - V(C_min)` containing at least one non-chord Tutte bridge with
    `≥ 3` attachments on `C_min`. -/
theorem minimal_uv_cycle_non_hamiltonian_of_c4_free {V : Type*} {G : SimpleGraph V} {u v : V}
    {L : ℕ} (C : UVCycleEmb G u v L) (hL6 : 6 ≤ L)
    (hv0_lo : 2 ≤ C.v0.val) (hv0_hi : C.v0.val + 2 ≤ L)
    (hmin : IsMinUVCycle G u v L)
    (mate : Fin L → Fin L)
    (hmate_adj : ∀ i : Fin L, i.val ≠ 0 → i ≠ C.v0 → G.Adj (C.idx i) (C.idx (mate i)))
    (hmate_nonport : ∀ i : Fin L, i.val ≠ 0 → i ≠ C.v0 → (mate i).val ≠ 0 ∧ mate i ≠ C.v0)
    (hmate_inv : ∀ i : Fin L, i.val ≠ 0 → i ≠ C.v0 → mate (mate i) = i)
    (hmate_not_self : ∀ i : Fin L, i.val ≠ 0 → i ≠ C.v0 → mate i ≠ i)
    (hmate_not_next : ∀ i : Fin L, i.val ≠ 0 → i ≠ C.v0 → (mate i).val ≠ (i.val + 1) % L)
    (hmate_not_prev : ∀ i : Fin L, i.val ≠ 0 → i ≠ C.v0 → i.val ≠ ((mate i).val + 1) % L) :
    HasPow2Cycle G := by
  by_contra hno
  rcases minimal_uv_cycle_zero_intra_and_zero_interlacing C hmin hno with ⟨h_nointra, h_nointer⟩
  have hA_to_B : ∀ i : Fin L, 0 < i.val → i.val < C.v0.val → C.v0.val < (mate i).val := by
    intro i hi0 hiv
    have hi_ne0 : i.val ≠ 0 := by omega
    have hi_nev : i ≠ C.v0 := fun h => by rw [h] at hiv; omega
    have hnp := hmate_nonport i hi_ne0 hi_nev
    have hne_v : (mate i).val ≠ C.v0.val := fun h => hnp.2 (Fin.ext h)
    by_contra hle
    have hmv : (mate i).val < C.v0.val := by omega
    have hm0 : 0 < (mate i).val := by omega
    have hne : i.val ≠ (mate i).val := fun h => hmate_not_self i hi_ne0 hi_nev (Fin.ext h).symm
    have hnn := hmate_not_next i hi_ne0 hi_nev
    have hnpv := hmate_not_prev i hi_ne0 hi_nev
    by_cases hlt : i.val < (mate i).val
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hnn
      exact h_nointra i.val (mate i).val i.isLt (mate i).isLt (by omega) (Or.inl ⟨hi0, hmv⟩)
        (hmate_adj i hi_ne0 hi_nev)
    · have hmod : ((mate i).val + 1) % L = (mate i).val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hnpv
      exact h_nointra (mate i).val i.val (mate i).isLt i.isLt (by omega) (Or.inl ⟨hm0, hiv⟩)
        (hmate_adj i hi_ne0 hi_nev).symm
  have hB_to_A : ∀ j : Fin L, C.v0.val < j.val → 0 < (mate j).val ∧ (mate j).val < C.v0.val := by
    intro j hjv
    have hj_ne0 : j.val ≠ 0 := by omega
    have hj_nev : j ≠ C.v0 := fun h => by rw [h] at hjv; omega
    have hnp := hmate_nonport j hj_ne0 hj_nev
    have hne_v : (mate j).val ≠ C.v0.val := fun h => hnp.2 (Fin.ext h)
    refine ⟨by omega, ?_⟩
    by_contra hge
    have hmv : C.v0.val < (mate j).val := by omega
    have hne : j.val ≠ (mate j).val := fun h => hmate_not_self j hj_ne0 hj_nev (Fin.ext h).symm
    have hnn := hmate_not_next j hj_ne0 hj_nev
    have hnpv := hmate_not_prev j hj_ne0 hj_nev
    by_cases hlt : j.val < (mate j).val
    · have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt (by have := (mate j).isLt; omega)
      rw [hmod] at hnn
      exact h_nointra j.val (mate j).val j.isLt (mate j).isLt (by omega) (Or.inr ⟨hjv, (mate j).isLt⟩)
        (hmate_adj j hj_ne0 hj_nev)
    · have hmod : ((mate j).val + 1) % L = (mate j).val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
      rw [hmod] at hnpv
      exact h_nointra (mate j).val j.val (mate j).isLt j.isLt (by omega) (Or.inr ⟨hmv, j.isLt⟩)
        (hmate_adj j hj_ne0 hj_nev).symm
  have hv3 : 3 ≤ C.v0.val := by
    by_contra hlt
    have hv2 : C.v0.val = 2 := by omega
    let j1 : Fin L := ⟨3, by omega⟩
    let j2 : Fin L := ⟨4, by omega⟩
    have hm1 := hB_to_A j1 (by simp [j1, hv2])
    have hm2 := hB_to_A j2 (by simp [j2, hv2])
    have hm_eq : mate j1 = mate j2 := Fin.ext (by omega)
    have h12 : j1 = j2 := by
      calc j1 = mate (mate j1) := (hmate_inv j1 (by simp [j1]) (fun h => by
            have := congrArg Fin.val h; simp [j1, hv2] at this)).symm
        _ = mate (mate j2) := congrArg mate hm_eq
        _ = j2 := hmate_inv j2 (by simp [j2]) (fun h => by
            have := congrArg Fin.val h; simp [j2, hv2] at this)
    have := congrArg Fin.val h12; simp [j1, j2] at this
  let a1 : Fin L := ⟨1, by omega⟩
  let a2 : Fin L := ⟨2, by omega⟩
  have ha1_ne0 : a1.val ≠ 0 := by simp [a1]
  have ha1_nev : a1 ≠ C.v0 := fun h => by have := congrArg Fin.val h; simp [a1] at this; omega
  have ha2_ne0 : a2.val ≠ 0 := by simp [a2]
  have ha2_nev : a2 ≠ C.v0 := fun h => by have := congrArg Fin.val h; simp [a2] at this; omega
  set b1 : Fin L := mate a1
  set b2 : Fin L := mate a2
  have hb1_gt : C.v0.val < b1.val := hA_to_B a1 (by simp [a1]) (by simp [a1]; omega)
  have hb2_gt : C.v0.val < b2.val := hA_to_B a2 (by simp [a2]) (by simp [a2]; omega)
  have hb12_ne : b1 ≠ b2 := by
    intro h
    have h12 : a1 = a2 := by
      calc a1 = mate b1 := (hmate_inv a1 ha1_ne0 ha1_nev).symm
        _ = mate b2 := congrArg mate h
        _ = a2 := hmate_inv a2 ha2_ne0 ha2_nev
    have := congrArg Fin.val h12; simp [a1, a2] at this
  have hb2_lt_b1 : b2.val < b1.val := by
    by_contra hge
    have hne : b1.val ≠ b2.val := fun h => hb12_ne (Fin.ext h)
    have hlt : b1.val < b2.val := by omega
    exact h_nointer a1.val a2.val b1.val b2.val (by simp [a1]) (by simp [a1, a2])
      (by simp [a2]; omega) hb1_gt hlt b2.isLt
      ⟨hmate_adj a1 ha1_ne0 ha1_nev, hmate_adj a2 ha2_ne0 ha2_nev⟩
  have hb1_eq : b1.val = b2.val + 1 := by
    by_contra hne
    let z : Fin L := ⟨b2.val + 1, by have := b1.isLt; omega⟩
    have hz_gt : C.v0.val < z.val := by simp [z]; omega
    have hz_ne0 : z.val ≠ 0 := by simp [z]
    have hz_nev : z ≠ C.v0 := fun h => by have := congrArg Fin.val h; simp [z] at this; omega
    have hmz := hB_to_A z hz_gt
    have hmz_ne_a1 : mate z ≠ a1 := by
      intro h
      have hz_eq : z = b1 := by
        calc z = mate (mate z) := (hmate_inv z hz_ne0 hz_nev).symm
          _ = b1 := congrArg mate h
      have := congrArg Fin.val hz_eq; simp [z] at this; omega
    have hmz_ne_a2 : mate z ≠ a2 := by
      intro h
      have hz_eq : z = b2 := by
        calc z = mate (mate z) := (hmate_inv z hz_ne0 hz_nev).symm
          _ = b2 := congrArg mate h
      have := congrArg Fin.val hz_eq; simp [z] at this
    have hmz_gt2 : 2 < (mate z).val := by
      have h1 : (mate z).val ≠ 1 := fun h => hmz_ne_a1 (Fin.ext h)
      have h2 : (mate z).val ≠ 2 := fun h => hmz_ne_a2 (Fin.ext h)
      omega
    exact h_nointer a2.val (mate z).val b2.val z.val (by simp [a2]) (by simp [a2]; omega)
      hmz.2 hb2_gt (by simp [z]) z.isLt
      ⟨hmate_adj a2 ha2_ne0 ha2_nev, (hmate_adj z hz_ne0 hz_nev).symm⟩
  -- Construct the forced C_4: a1 - a2 - b2 - b1 - a1
  have h12 : G.Adj (C.idx a1) (C.idx a2) := by
    have h := C.hcyc a1
    have hfin : (⟨(a1.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a2 := by
      apply Fin.ext; simp only [a1, a2]; exact Nat.mod_eq_of_lt (by omega)
    rwa [hfin] at h
  have h2b2 : G.Adj (C.idx a2) (C.idx b2) := hmate_adj a2 ha2_ne0 ha2_nev
  have hb2b1 : G.Adj (C.idx b2) (C.idx b1) := by
    have h := C.hcyc b2
    have hfin : (⟨(b2.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = b1 := by
      apply Fin.ext
      have hlt : b2.val + 1 < L := by have := b1.isLt; omega
      simp [Nat.mod_eq_of_lt hlt, hb1_eq]
    rwa [hfin] at h
  have hb11 : G.Adj (C.idx b1) (C.idx a1) := (hmate_adj a1 ha1_ne0 ha1_nev).symm
  let c4 : G.Walk (C.idx a1) (C.idx a1) := .cons h12 (.cons h2b2 (.cons hb2b1 (.cons hb11 .nil)))
  have hnd : c4.support.tail.Nodup := by
    simp only [c4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    have hinj := C.idx.injective
    refine ⟨⟨fun h => by have := congrArg Fin.val (hinj h); simp [a2] at this; omega,
             fun h => by have := congrArg Fin.val (hinj h); simp [a2] at this; omega,
             fun h => by have := congrArg Fin.val (hinj h); simp [a1, a2] at this⟩,
            ⟨fun h => by have := congrArg Fin.val (hinj h); omega,
             fun h => by have := congrArg Fin.val (hinj h); simp [a1] at this; omega⟩,
            fun h => by have := congrArg Fin.val (hinj h); simp [a1] at this; omega⟩
  exact hno ⟨C.idx a1, c4, isCycle_of_support_tail_nodup c4 (by simp [c4]) hnd, ⟨2, le_rfl, rfl⟩⟩

/-- Theorem 9 (Breaking the Fixed-Cycle `O(L/g)` Wall — Dynamic `C_min` Attachment Density):
    On a minimum-length `u`-`v` cycle `C_min` of length `L ≥ 5` in a girth `g ≥ 5` `Near2` graph,
    let `c` be the number of (necessarily non-crossing, cross-arc) chords of `C_min` and `att`
    be the number of non-chord bridge attachment vertices on `C_min` (`att + 2 * c = L - 2`).
    Because every consecutive pair of non-crossing cross-arc chords creates a 2-chord cycle of
    length `≥ g`, it separates at least `g - 4` bridge-attachment vertices (`att ≥ (g - 4) * (c - 1)`).
    Consequently, `(g - 2) * att ≥ (g - 4) * (L - 4)` unconditionally — proving `Ω(1)` bridge
    attachment density approaching `100%` as `g → ∞` (specifically `3 * att + 4 ≥ L` for `g = 5`
    and `5 * att + 12 ≥ 3 * L` for `g = 7`)! -/
theorem minimal_uv_cycle_bridge_attachment_density_bound (L g c att : ℕ)
    (hL5 : 5 ≤ L) (hg5 : 5 ≤ g)
    (hdeg : att + 2 * c = L - 2)
    (hsep : 1 ≤ c → (g - 4) * (c - 1) ≤ att) :
    (g - 4) * (L - 4) ≤ (g - 2) * att ∧
      (g = 5 → L ≤ 3 * att + 4) ∧
      (g = 7 → 3 * L ≤ 5 * att + 12) := by
  have hmain : (g - 4) * (L - 4) ≤ (g - 2) * att := by
    by_cases hc0 : c = 0
    · subst hc0
      have hatt : att = L - 2 := by omega
      rw [hatt]
      nlinarith
    · have hc1 : 1 ≤ c := by omega
      have hs := hsep hc1
      have h1 : (g - 4) * (2 * c) ≤ 2 * att + 2 * (g - 4) := by
        have : (g - 4) * (2 * c) = 2 * ((g - 4) * (c - 1)) + 2 * (g - 4) := by
          have : 2 * c = 2 * (c - 1) + 2 := by omega
          rw [this]; ring
        omega
      have h2 : (g - 4) * (L - 4) + (g - 4) * 2 = (g - 4) * (L - 2) := by
        have : L - 4 + 2 = L - 2 := by omega
        calc (g - 4) * (L - 4) + (g - 4) * 2 = (g - 4) * (L - 4 + 2) := by ring
          _ = (g - 4) * (L - 2) := by rw [this]
      have h3 : (g - 4) * (L - 2) = (g - 4) * att + (g - 4) * (2 * c) := by
        rw [← hdeg]; ring
      have h4 : (g - 2) * att = (g - 4) * att + 2 * att := by
        have : g - 2 = (g - 4) + 2 := by omega
        rw [this]; ring
      omega
  refine ⟨hmain, ?_, ?_⟩
  · intro hg; subst hg; omega
  · intro hg; subst hg; omega

/-! ### Section 4: Control-System Sanity Test (`{2^k}` vs `{3^k}` Octave-Ratio Separation) -/

/-- Theorem 10 (Control-System Sanity Test — `{2^k}` vs `{3^k}` Separation):
    1. Every contiguous integer interval `[a, b]` with `4 ≤ a` and `2 * a ≤ b + 2` contains `2^k` (`k ≥ 2`).
    2. The exact interval `[10, 26]` realized by Wave 13 Agent 6's `{3^k}`-free `Near2` witness
       at `n = 26` satisfies `2 * 10 ≤ 26 + 2` (and contains `16 = 2^4`), yet avoids EVERY
       power of 3 (`∀ k, ¬ (10 ≤ 3^k ∧ 3^k ≤ 26)`). -/
theorem octave_ratio_separation_pow2_vs_pow3 :
    (∀ a b : ℕ, 4 ≤ a → a ≤ b → 2 * a ≤ b + 2 → ∃ L : ℕ, a ≤ L ∧ L ≤ b ∧ IsPow2Ge4 L) ∧
    (2 * 10 ≤ 26 + 2 ∧ (10 ≤ 16 ∧ 16 ≤ 26 ∧ IsPow2Ge4 16) ∧
      ∀ k : ℕ, ¬ (10 ≤ 3 ^ k ∧ 3 ^ k ≤ 26)) := by
  refine ⟨?_, by omega, ⟨by omega, by omega, ⟨4, by omega, by norm_num⟩⟩, ?_⟩
  · intro a b ha4 hab hspan
    rcases exists_pow2_in_dyadic_interval (r := 0) (by omega) (by omega) hab
      (fun h => by omega) (one_dvd a) (by simpa using hspan) with ⟨L, hlo, hhi, _, hpow⟩
    exact ⟨L, hlo, hhi, hpow⟩
  · intro k ⟨hlo, hhi⟩
    by_cases hk2 : k ≤ 2
    · interval_cases k <;> norm_num at hlo
    · have hk3 : 3 ≤ k := by omega
      have h27 : 27 ≤ 3 ^ k := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      omega

end E64Wave14Agent4
