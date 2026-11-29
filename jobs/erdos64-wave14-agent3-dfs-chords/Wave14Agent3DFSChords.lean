import Mathlib

/-!
# Erdős Problem #64 — Wave 14 Agent 3 (DAG Branch 2B: Uniform Cubic c-Expanders)

Executing Wave 13 Agent 4's orthogonal pivot (`374d2097`, Run `46213397251`) from BFS-tree
collision to **Krivelevich DFS-Path + δ(G) = 3 Third-Edge / Chord-Adjuster & Chordless-Cycle
External-Port Forcing** for arbitrary unbounded `n → ∞`.

## Formalized Unbounded-n Theorems (All Zero-Sorry, Standard Axioms Only)
1. `cubic_path_internal_third_edge_partition`:
   In any 3-regular graph, every internal vertex of a simple path `P` has a unique third
   incident edge (chord or external port), partitioning internal vertices into
   `|I_chord| + |I_ext| = P.length - 2`. (Fails on `H^(3)` control system.)
2. `cubic_path_cut_le_card_add_two`:
   In any 3-regular graph, any simple path `P` satisfies `edgeCut G P.toFinset ≤ P.length + 2`
   (tightening Krivelevich DFS path length by 3x from `(c/3)⌊n/2⌋` to `c⌊n/2⌋ - 2`).
3. `path_disjoint_chords_subset_sum_cycles`:
   Given a simple path `P`, an enclosing external bridge `Q` (length `q ≥ 1`) between `P[b]`
   and `P[a]` (`a < b`), and `t` pairwise-disjoint inner chords `(i_r, j_r)` inside `[a, b]`,
   every subset `S ⊆ {0, ..., t-1}` yields a simple cycle of length
   `(b - a + q) - ∑_{r ∈ S} (j_r - i_r - 1)`.
4. `even_dyadic_interval_hasPower` & `path_disjoint_chords_step2_hasPower`:
   Any graph containing all even cycle lengths in `[2m, 4m]` (`m ≥ 1`) satisfies `HasPower G`;
   in particular, `t` disjoint step-2 chord adjusters inside an even-base bridge with
   `2 ≤ B - 2t` and `B ≤ 4t` force `HasPower G`. (Distinguishes `{2^k}` from `{3^k}` on
   bipartite cubic expanders.)
5. `path_nested_rainbow_distinct_cycles` & `path_mobius_ladder_distinct_cycles`:
   `k` nested rainbow chords on `P` force `k` strictly distinct cycle lengths;
   `k` Möbius-ladder crossing chords on `P` force `k - 1` strictly distinct cycle lengths.
6. `chord_matching_trichotomy`:
   Any matching of `m > t * (k * k + 1)` chords on `P` contains EITHER `t + 1` pairwise-disjoint
   chords (feeding Theorem 3), OR `k + 1` nested rainbow chords (Theorem 5a), OR `k + 1`
   Möbius-ladder crossing chords (Theorem 5b).
7. `cubic_expander_chordless_cycle_arc_growth` & `cubic_expander_chordless_cycle_ear_bound`:
   In a cubic `(c_num / c_den)`-edge-expander, for any chordless cycle `C = C₁ ⊔ C₂`
   (`edgeCutBetween G C₁ C₂ ≤ 2`), the `r`-step neighborhood `B_r` of `C₁` in `G - C₂`
   satisfies `c_num * |B_r| ≤ c_den * (2 + 3 * |B_{r+1} \ B_r|)` until hitting `C₂`,
   forcing exponential growth `(9 * c_den + c_num)^r * |C₁| ≤ (9 * c_den)^r * |B_r|`
   and an external ear of length `O_c(log n)`.
-/

namespace E64Wave14Agent3

open Finset

variable {V : Type*}

/-! ## Section 0: Core Definitions -/

/-- `G` has a simple cycle of exact length `m`. -/
def HasCycleOfLength (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m

/-- Erdős #64 target predicate: `G` contains a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPower (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasCycleOfLength G (2 ^ k)

/-- A simple path represented as a nodup list of vertices with consecutive adjacency. -/
def IsSimplePath (G : SimpleGraph V) (P : List V) : Prop :=
  P.Nodup ∧ ∀ i (h : i + 1 < P.length), G.Adj P[i] P[i + 1]

/-- Number of edges between two vertex finsets `A` and `B` (directed count). -/
def edgeCutBetween [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0

/-- Edge cut `e(S, Sᶜ)` of a vertex set `S`. -/
def edgeCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  edgeCutBetween G S Sᶜ

/-- Exact rational edge expansion: for every `S` with `2 * |S| ≤ |V|`,
    `c_num * |S| ≤ c_den * edgeCut G S`. -/
def IsEdgeExpander [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c_num c_den : ℕ) : Prop :=
  0 < c_num ∧ 0 < c_den ∧
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → c_num * S.card ≤ c_den * edgeCut G S

/-! ## Section 1: Cycle Walk Builder from a Nodup Cyclic List -/

private def walkOfCons (G : SimpleGraph V) :
    (a : V) → (t : List V) →
    (hadj : ∀ i (h : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1]) →
    G.Walk a ((a :: t).getLast (by simp))
  | _, [], _ => SimpleGraph.Walk.nil
  | a, b :: t, hadj =>
    SimpleGraph.Walk.cons (hadj 0 (by simp))
      (walkOfCons G b t (fun i hi => hadj (i + 1) (by simpa using hi)))

private lemma walkOfCons_support (G : SimpleGraph V) :
    ∀ (a : V) (t : List V)
      (hadj : ∀ i (h : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1]),
    (walkOfCons G a t hadj).support = a :: t
  | _, [], _ => rfl
  | a, b :: t, hadj => by
    change a :: (walkOfCons G b t (fun i hi => hadj (i + 1) (by simpa using hi))).support = a :: b :: t
    rw [walkOfCons_support]

private lemma walkOfCons_length (G : SimpleGraph V) (a : V) (t : List V)
    (hadj : ∀ i (h : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1]) :
    (walkOfCons G a t hadj).length = t.length := by
  have h := SimpleGraph.Walk.length_support (walkOfCons G a t hadj)
  rw [walkOfCons_support] at h
  simp only [List.length_cons] at h
  omega

private lemma walkOfCons_isPath (G : SimpleGraph V) (a : V) (t : List V)
    (hnodup : (a :: t).Nodup)
    (hadj : ∀ i (h : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1]) :
    (walkOfCons G a t hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walkOfCons_support]
  exact hnodup

private lemma mem_edges_walkOfCons_iff (G : SimpleGraph V) (e : Sym2 V) :
    ∀ (a : V) (t : List V)
      (hadj : ∀ i (h : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1]),
    e ∈ (walkOfCons G a t hadj).edges →
    ∃ i, ∃ (h : i + 1 < (a :: t).length), e = s((a :: t)[i], (a :: t)[i + 1])
  | _, [], _, he => by simp [walkOfCons] at he
  | a, b :: t, hadj, he => by
    change e ∈ s(a, b) :: (walkOfCons G b t (fun i hi => hadj (i + 1) (by simpa using hi))).edges at he
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_edges_walkOfCons_iff G e b t _ he'
      exact ⟨i + 1, by simpa using hi, rfl⟩

/-- Any nodup list `L` of length `≥ 3` with consecutive adjacency and closing edge
    `G.Adj L.getLast L.head` produces a genuine `SimpleGraph.Walk.IsCycle` of length `L.length`. -/
lemma hasCycleOfLength_of_list (G : SimpleGraph V) (L : List V)
    (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i (h : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hclose : G.Adj (L.getLast (by intro h; simp [h] at hlen))
                    (L.head (by intro h; simp [h] at hlen))) :
    HasCycleOfLength G L.length := by
  cases L with
  | nil => simp at hlen
  | cons a t =>
    let p := walkOfCons G a t hadj
    have hp_path : p.IsPath := walkOfCons_isPath G a t hnodup hadj
    have hclose' : G.Adj ((a :: t).getLast (by simp)) a := hclose
    let c : G.Walk ((a :: t).getLast (by simp)) ((a :: t).getLast (by simp)) :=
      SimpleGraph.Walk.cons hclose' p
    have hnotmem : s((a :: t).getLast (by simp), a) ∉ p.edges := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := mem_edges_walkOfCons_iff G _ a t hadj hmem
      have hhead : a = (a :: t)[0] := rfl
      have hlast : (a :: t).getLast (by simp) = (a :: t)[(a :: t).length - 1] :=
        List.getLast_eq_getElem (by simp)
      rw [hlast, hhead, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi1 : (a :: t).length - 1 = i := (List.Nodup.getElem_inj_iff hnodup).mp h1
        omega
      · have hi1 : (a :: t).length - 1 = i + 1 := (List.Nodup.getElem_inj_iff hnodup).mp h1
        have hi2 : 0 = i := (List.Nodup.getElem_inj_iff hnodup).mp h2
        omega
    have hc_edges : c.edges.Nodup := by
      simp only [c, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnotmem, hp_path.isTrail.edges_nodup⟩
    have hc_cycle : c.IsCycle :=
      { edges_nodup := hc_edges
        ne_nil := by simp [c]
        support_nodup := by
          simp only [c, SimpleGraph.Walk.support_cons, List.tail_cons]
          rw [walkOfCons_support]
          exact hnodup }
    refine ⟨(a :: t).getLast (by simp), c, hc_cycle, ?_⟩
    simp only [c, SimpleGraph.Walk.length_cons, List.length_cons]
    rw [walkOfCons_length]

/-! ## Section 2: Theorem 1 & Theorem 2 — Cubic Path Third-Edge Partition & Tight Cut Bound -/

section CubicPathSection
open Classical

/-- **Theorem 1**: In any 3-regular graph `G`, every internal vertex `P[i]` (`0 < i < P.length - 1`)
    of a simple path `P` has a unique third neighbor outside `{P[i-1], P[i+1]}`, giving an exact
    partition of internal vertices into chord-incident vs. external-port vertices. -/
theorem cubic_path_internal_third_edge_partition
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (P : List V) (hP : IsSimplePath G P) (hlen : 2 ≤ P.length) :
    let internals := Finset.Ioo 0 (P.length - 1)
    let chordIdxs := internals.filter fun i =>
      ∃ (h : i < P.length), ∃ w ∈ P, G.Adj P[i] w ∧
        (∀ h1 : i - 1 < P.length, w ≠ P[i - 1]) ∧
        (∀ h2 : i + 1 < P.length, w ≠ P[i + 1])
    let extIdxs := internals.filter fun i =>
      ∃ (h : i < P.length), ∃ w, w ∉ P ∧ G.Adj P[i] w
    chordIdxs.card + extIdxs.card = P.length - 2 ∧ Disjoint chordIdxs extIdxs := by
  intro internals chordIdxs extIdxs
  have huniq : ∀ i (hi0 : 0 < i) (hi1 : i < P.length - 1),
      ∃! w : V, G.Adj (P[i]'(by omega)) w ∧
        w ≠ P[i - 1]'(by omega) ∧
        w ≠ P[i + 1]'(by omega) := by
    intro i hi0 hi1
    let u := P[i]'(by omega)
    let prev := P[i - 1]'(by omega)
    let next := P[i + 1]'(by omega)
    have hprev_adj : G.Adj u prev := by
      have := hP.2 (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      simp only [hidx] at this
      exact (G.adj_comm _ _).mp this
    have hnext_adj : G.Adj u next := hP.2 i (by omega)
    have hne_pn : prev ≠ next := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hP.1).mp heq
      omega
    let S := (G.neighborFinset u).erase prev |>.erase next
    have hprev_mem : prev ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u prev).mpr hprev_adj
    have hnext_mem : next ∈ (G.neighborFinset u).erase prev :=
      Finset.mem_erase.mpr ⟨hne_pn.symm, (SimpleGraph.mem_neighborFinset G u next).mpr hnext_adj⟩
    have hcardS : S.card = 1 := by
      rw [Finset.card_erase_of_mem hnext_mem, Finset.card_erase_of_mem hprev_mem]
      have hd : (G.neighborFinset u).card = 3 := hreg u
      omega
    obtain ⟨w, hwS⟩ := Finset.card_eq_one.mp hcardS
    refine ⟨w, ?_, ?_⟩
    · have hw : w ∈ S := by rw [hwS]; simp
      simp only [S, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨hw.2.2, hw.2.1, hw.1⟩
    · intro y ⟨hyadj, hy1, hy2⟩
      have hy : y ∈ S := by
        simp only [S, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨hy2, hy1, hyadj⟩
      rw [hwS, Finset.mem_singleton] at hy
      exact hy
  have hdisj : Disjoint chordIdxs extIdxs := by
    rw [Finset.disjoint_left]
    intro i hci hei
    have hi : i ∈ internals := (Finset.mem_filter.mp hci).1
    have hi' := Finset.mem_Ioo.mp hi
    obtain ⟨w0, ⟨_, _, _⟩, hw0_uniq⟩ := huniq i hi'.1 hi'.2
    obtain ⟨_, _, w1, hw1P, hw1adj, hw1p, hw1n⟩ := Finset.mem_filter.mp hci
    obtain ⟨_, _, w2, hw2nP, hw2adj⟩ := Finset.mem_filter.mp hei
    have h1 : w1 = w0 := hw0_uniq w1 ⟨hw1adj, hw1p (by omega), hw1n (by omega)⟩
    have hw2p : w2 ≠ P[i - 1]'(by omega) := fun h => hw2nP (h ▸ List.getElem_mem _)
    have hw2n : w2 ≠ P[i + 1]'(by omega) := fun h => hw2nP (h ▸ List.getElem_mem _)
    have h2 : w2 = w0 := hw0_uniq w2 ⟨hw2adj, hw2p, hw2n⟩
    rw [← h1] at h2
    exact hw2nP (h2 ▸ hw1P)
  have hunion : chordIdxs ∪ extIdxs = internals := by
    ext i
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h) <;> exact (Finset.mem_filter.mp h).1
    · intro hi
      have hi' := Finset.mem_Ioo.mp hi
      obtain ⟨w0, ⟨hw0adj, hw0p, hw0n⟩, _⟩ := huniq i hi'.1 hi'.2
      by_cases hw0P : w0 ∈ P
      · left
        exact Finset.mem_filter.mpr ⟨hi, by omega, w0, hw0P, hw0adj, fun _ => hw0p, fun _ => hw0n⟩
      · right
        exact Finset.mem_filter.mpr ⟨hi, by omega, w0, hw0P, hw0adj⟩
  refine ⟨?_, hdisj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp only [internals, Nat.card_Ioo]
  omega

end CubicPathSection

/-- **Theorem 2**: In any 3-regular graph `G`, any simple path `P` has edge cut
    `edgeCut G P.toFinset ≤ P.length + 2`. -/
theorem cubic_path_cut_le_card_add_two
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (P : List V) (hP : IsSimplePath G P) (hne : 1 ≤ P.length) :
    edgeCut G P.toFinset ≤ P.length + 2 := by
  let S := P.toFinset
  have hcut : edgeCut G S = ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card := by
    unfold edgeCut edgeCutBetween
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext v
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [hcut]
  have hsum_eq : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card =
      ∑ i : Fin P.length, (G.neighborFinset P[i.val] ∩ Sᶜ).card := by
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin P.length)),
        ∀ b ∈ (Finset.univ : Finset (Fin P.length)), P[a.val] = P[b.val] → a = b := by
      intro a _ b _ h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hP.1).mp h)
    have hbij : Finset.image (fun i : Fin P.length => P[i.val]) Finset.univ = S := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    rw [← hbij, Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
  rw [hsum_eq]
  by_cases hlen1 : P.length = 1
  · have hle : ∀ i : Fin P.length, (G.neighborFinset P[i.val] ∩ Sᶜ).card ≤ 3 := fun i => by
      calc (G.neighborFinset P[i.val] ∩ Sᶜ).card ≤ (G.neighborFinset P[i.val]).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ = 3 := hreg P[i.val]
    calc ∑ i : Fin P.length, (G.neighborFinset P[i.val] ∩ Sᶜ).card
        ≤ ∑ _i : Fin P.length, 3 := Finset.sum_le_sum fun i _ => hle i
      _ = P.length * 3 := by simp
      _ = P.length + 2 := by omega
  have hlen2 : 2 ≤ P.length := by omega
  have hbound : ∀ i : Fin P.length,
      (G.neighborFinset P[i.val] ∩ Sᶜ).card ≤
        1 + (if i.val = 0 then 1 else 0) + (if i.val = P.length - 1 then 1 else 0) := by
    intro i
    have hsplit : (G.neighborFinset P[i.val] ∩ S).card + (G.neighborFinset P[i.val] ∩ Sᶜ).card = 3 := by
      have hd : Disjoint (G.neighborFinset P[i.val] ∩ S) (G.neighborFinset P[i.val] ∩ Sᶜ) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_compl] at hx1 hx2
        exact hx2.2 hx1.2
      have hu : (G.neighborFinset P[i.val] ∩ S) ∪ (G.neighborFinset P[i.val] ∩ Sᶜ) =
          G.neighborFinset P[i.val] := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
      exact hreg P[i.val]
    by_cases h0 : i.val = 0
    · have h1 : 1 < P.length := by omega
      have hadj : G.Adj P[i.val] P[1] := by
        have := hP.2 0 h1
        simpa [h0] using this
      have hmem : P[1] ∈ G.neighborFinset P[i.val] ∩ S := by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj, List.mem_toFinset.mpr (List.getElem_mem h1)⟩
      have hge1 : 1 ≤ (G.neighborFinset P[i.val] ∩ S).card := Finset.card_pos.mpr ⟨P[1], hmem⟩
      simp only [h0, ↓reduceIte]
      omega
    · by_cases hlast : i.val = P.length - 1
      · have hprev_lt : P.length - 2 < P.length := by omega
        have hadj : G.Adj P[i.val] P[P.length - 2] := by
          have := hP.2 (P.length - 2) (by omega)
          have hidx : P.length - 2 + 1 = i.val := by omega
          have h1 : G.Adj P[P.length - 2] P[i.val] := by simpa [hidx] using this
          exact (G.adj_comm _ _).mp h1
        have hmem : P[P.length - 2] ∈ G.neighborFinset P[i.val] ∩ S := by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          exact ⟨hadj, List.mem_toFinset.mpr (List.getElem_mem hprev_lt)⟩
        have hge1 : 1 ≤ (G.neighborFinset P[i.val] ∩ S).card :=
          Finset.card_pos.mpr ⟨P[P.length - 2], hmem⟩
        simp only [hlast, ↓reduceIte]
        omega
      · have hlt1 : i.val - 1 < P.length := by omega
        have hlt2 : i.val + 1 < P.length := by omega
        have hadj1 : G.Adj P[i.val] P[i.val - 1] := by
          have := hP.2 (i.val - 1) (by omega)
          have hidx : i.val - 1 + 1 = i.val := by omega
          exact (G.adj_comm _ _).mp (by simpa [hidx] using this)
        have hadj2 : G.Adj P[i.val] P[i.val + 1] := hP.2 i.val (by omega)
        have hne12 : P[i.val - 1] ≠ P[i.val + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hP.1).mp heq
          omega
        have hsub : ({P[i.val - 1], P[i.val + 1]} : Finset V) ⊆ G.neighborFinset P[i.val] ∩ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨hadj1, List.mem_toFinset.mpr (List.getElem_mem hlt1)⟩
          · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨hadj2, List.mem_toFinset.mpr (List.getElem_mem hlt2)⟩
        have hge2 : 2 ≤ (G.neighborFinset P[i.val] ∩ S).card := by
          calc 2 = ({P[i.val - 1], P[i.val + 1]} : Finset V).card := (Finset.card_pair hne12).symm
            _ ≤ (G.neighborFinset P[i.val] ∩ S).card := Finset.card_le_card hsub
        simp only [h0, hlast, ↓reduceIte]
        omega
  calc ∑ i : Fin P.length, (G.neighborFinset P[i.val] ∩ Sᶜ).card
      ≤ ∑ i : Fin P.length,
          (1 + (if i.val = 0 then 1 else 0) + (if i.val = P.length - 1 then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = (∑ _i : Fin P.length, 1) +
        (∑ i : Fin P.length, if i.val = 0 then 1 else 0) +
        (∑ i : Fin P.length, if i.val = P.length - 1 then 1 else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = P.length + 1 + 1 := by
        have h1 : (∑ _i : Fin P.length, (1 : ℕ)) = P.length := by simp
        have h2 : (∑ i : Fin P.length, if i.val = 0 then (1 : ℕ) else 0) = 1 := by
          have heq : ∀ i : Fin P.length, (i.val = 0) ↔ (i = ⟨0, by omega⟩) :=
            fun i => by simp [Fin.ext_iff]
          simp_rw [heq]
          simp
        have h3 : (∑ i : Fin P.length, if i.val = P.length - 1 then (1 : ℕ) else 0) = 1 := by
          have heq : ∀ i : Fin P.length, (i.val = P.length - 1) ↔ (i = ⟨P.length - 1, by omega⟩) :=
            fun i => by simp [Fin.ext_iff]
          simp_rw [heq]
          simp
        omega
    _ = P.length + 2 := by omega

/-! ## Section 3: Theorem 3 & Theorem 4 — Disjoint Chord-Adjuster Subset-Sum Engine -/

/-- Strictly ordered list of pairwise-disjoint inner chords on `[lo, hi]`. -/
def DisjointChords (G : SimpleGraph V) (P : List V) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | lo, hi, [] => lo ≤ hi
  | lo, hi, (i, j) :: rest =>
    lo ≤ i ∧ i + 2 ≤ j ∧ j ≤ hi ∧
    (∃ (hiL : i < P.length) (hjL : j < P.length), G.Adj P[i] P[j]) ∧
    DisjointChords G P (j + 1) hi rest

/-- Spliced index sequence along `[lo, hi]` according to a boolean activation mask. -/
def spliceIndices : ℕ → ℕ → List (ℕ × ℕ) → List Bool → List ℕ
  | lo, hi, [], _ => List.range' lo (hi - lo + 1)
  | lo, hi, (_, _) :: _, [] => List.range' lo (hi - lo + 1)
  | lo, hi, (i, j) :: rest, b :: bs =>
    if b then
      List.range' lo (i - lo + 1) ++ spliceIndices j hi rest bs
    else
      List.range' lo (j - lo) ++ spliceIndices j hi rest bs

/-- Total length savings of activated chords. -/
def chordSavings : List (ℕ × ℕ) → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | (i, j) :: rest, b :: bs =>
    (if b then j - i - 1 else 0) + chordSavings rest bs

private lemma list_range'_strictMono (a n : ℕ) : (List.range' a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [List.range'_succ, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih (a + 1)⟩
    rw [List.mem_range'] at hx
    omega

private lemma append_adj_step (G : SimpleGraph V) (P : List V) (A R : List ℕ)
    (hA : ∀ k (hk : k + 1 < A.length), A[k + 1] = A[k] + 1)
    (hR : ∀ k (hk : k + 1 < R.length),
      R[k + 1] = R[k] + 1 ∨
      ∃ (hiL : R[k] < P.length) (hjL : R[k + 1] < P.length), G.Adj P[R[k]] P[R[k + 1]])
    (hbridge : ∀ (hAne : 0 < A.length) (hRne : 0 < R.length),
      R[0] = A[A.length - 1] + 1 ∨
      ∃ (hiL : A[A.length - 1] < P.length) (hjL : R[0] < P.length),
        G.Adj P[A[A.length - 1]] P[R[0]]) :
    ∀ k (hk : k + 1 < (A ++ R).length),
      (A ++ R)[k + 1] = (A ++ R)[k] + 1 ∨
      ∃ (hiL : (A ++ R)[k] < P.length) (hjL : (A ++ R)[k + 1] < P.length),
        G.Adj P[(A ++ R)[k]] P[(A ++ R)[k + 1]] := by
  intro k hk
  have hk_len : k + 1 < A.length + R.length := by simpa [List.length_append] using hk
  by_cases hk1 : k + 1 < A.length
  · left
    rw [List.getElem_append_left hk1, List.getElem_append_left (by omega)]
    exact hA k hk1
  · by_cases hk2 : k < A.length
    · have hkeq : k = A.length - 1 := by omega
      have h0 : k + 1 - A.length = 0 := by omega
      have h1 : (A ++ R)[k]'(by omega) = A[A.length - 1]'(by omega) := by
        rw [List.getElem_append_left hk2]; simp [hkeq]
      have h2 : (A ++ R)[k + 1]'hk = R[0]'(by omega) := by
        rw [List.getElem_append_right (by omega)]; simp [h0]
      rw [h1, h2]
      exact hbridge (by omega) (by omega)
    · have h1 : (A ++ R)[k]'(by omega) = R[k - A.length]'(by omega) :=
        List.getElem_append_right (by omega)
      have h2 : (A ++ R)[k + 1]'hk = R[(k - A.length) + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [h1, h2]
      exact hR (k - A.length) (by omega)

private lemma spliceIndices_head_last_strict (G : SimpleGraph V) (P : List V) :
    ∀ (chords : List (ℕ × ℕ)) (mask : List Bool) (lo hi : ℕ),
      DisjointChords G P lo hi chords →
      chords.length = mask.length →
      let idxs := spliceIndices lo hi chords mask
      idxs ≠ [] ∧
      idxs.Pairwise (· < ·) ∧
      (∀ x ∈ idxs, lo ≤ x ∧ x ≤ hi) ∧
      idxs.head? = some lo ∧
      idxs.getLast? = some hi ∧
      idxs.length + chordSavings chords mask = hi - lo + 1 ∧
      (∀ k (hk : k + 1 < idxs.length),
        idxs[k + 1] = idxs[k] + 1 ∨
        ∃ (hiL : idxs[k] < P.length) (hjL : idxs[k + 1] < P.length),
          G.Adj P[idxs[k]] P[idxs[k + 1]])
  | [], [], lo, hi, hdc, _ => by
    have hle : lo ≤ hi := hdc
    dsimp only [spliceIndices, chordSavings]
    have hlen : (List.range' lo (hi - lo + 1)).length = hi - lo + 1 := List.length_range'
    refine ⟨by intro h; have := congrArg List.length h; simp [hlen] at this,
      list_range'_strictMono lo (hi - lo + 1),
      fun x hx => by rw [List.mem_range'] at hx; omega,
      by rw [List.range'_succ]; rfl,
      ?_, by omega, ?_⟩
    · rw [List.getLast?_eq_getElem?]
      simp [hlen]
      omega
    · intro k hk
      left
      simp only [List.getElem_range']
      omega
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen
  | (i, j) :: rest, b :: bs, lo, hi, hdc, hlen_eq => by
    rcases hdc with ⟨hlo_i, hij, hj_hi, ⟨hiL, hjL, hadj_ij⟩, hrest⟩
    have hrest_j : DisjointChords G P j hi rest := by
      cases rest with
      | nil => exact hj_hi
      | cons hd tl =>
        rcases hrest with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by omega, h2, h3, h4, h5⟩
    have hml : rest.length = bs.length := by simpa using hlen_eq
    obtain ⟨hneR, hpairR, hmemR, hheadR, hlastR, hlenR, hadjR⟩ :=
      spliceIndices_head_last_strict G P rest bs j hi hrest_j hml
    let R := spliceIndices j hi rest bs
    have hR_pos : 0 < R.length := List.length_pos_iff.mpr hneR
    have hR_head : R[0]'hR_pos = j := by
      have := List.head?_eq_getElem? (l := R)
      rw [hheadR, List.getElem?_eq_getElem hR_pos] at this
      exact (Option.some.inj this).symm
    cases b with
    | true =>
      change
        let A := List.range' lo (i - lo + 1)
        (A ++ R) ≠ [] ∧
        (A ++ R).Pairwise (· < ·) ∧
        (∀ x ∈ A ++ R, lo ≤ x ∧ x ≤ hi) ∧
        (A ++ R).head? = some lo ∧
        (A ++ R).getLast? = some hi ∧
        (A ++ R).length + ((j - i - 1) + chordSavings rest bs) = hi - lo + 1 ∧
        (∀ k (hk : k + 1 < (A ++ R).length),
          (A ++ R)[k + 1] = (A ++ R)[k] + 1 ∨
          ∃ (hiL : (A ++ R)[k] < P.length) (hjL : (A ++ R)[k + 1] < P.length),
            G.Adj P[(A ++ R)[k]] P[(A ++ R)[k + 1]])
      intro A
      have hAlen : A.length = i - lo + 1 := List.length_range'
      have hAne : A ≠ [] := by intro h; have := congrArg List.length h; simp [hAlen] at this
      have hpair : (A ++ R).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨list_range'_strictMono lo (i - lo + 1), hpairR, fun x hx y hy => ?_⟩
        rw [List.mem_range'] at hx
        have := hmemR y hy
        omega
      refine ⟨List.append_ne_nil_of_right_ne_nil A hneR, hpair, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.mem_range'] at hx; omega
        · have := hmemR x hx; omega
      · rw [List.head?_append_of_ne_nil _ hAne]
        dsimp only [A]
        rw [List.range'_succ]; rfl
      · rw [List.getLast?_append_of_ne_nil _ hneR, hlastR]
      · rw [List.length_append, hAlen]
        have hlenR' : R.length + chordSavings rest bs = hi - j + 1 := hlenR
        omega
      · refine append_adj_step G P A R ?_ hadjR ?_
        · intro k hk
          simp only [A, List.getElem_range']; omega
        · intro hAne' hRne'
          right
          have hlastA : A[A.length - 1]'(by omega) = i := by
            simp only [A, List.getElem_range']
            have hAlen' : (List.range' lo (i - lo + 1)).length = i - lo + 1 := List.length_range'
            omega
          rw [hlastA, hR_head]
          exact ⟨hiL, hjL, hadj_ij⟩
    | false =>
      change
        let A := List.range' lo (j - lo)
        (A ++ R) ≠ [] ∧
        (A ++ R).Pairwise (· < ·) ∧
        (∀ x ∈ A ++ R, lo ≤ x ∧ x ≤ hi) ∧
        (A ++ R).head? = some lo ∧
        (A ++ R).getLast? = some hi ∧
        (A ++ R).length + (0 + chordSavings rest bs) = hi - lo + 1 ∧
        (∀ k (hk : k + 1 < (A ++ R).length),
          (A ++ R)[k + 1] = (A ++ R)[k] + 1 ∨
          ∃ (hiL : (A ++ R)[k] < P.length) (hjL : (A ++ R)[k + 1] < P.length),
            G.Adj P[(A ++ R)[k]] P[(A ++ R)[k + 1]])
      intro A
      have hAlen : A.length = j - lo := List.length_range'
      have hAne : A ≠ [] := by intro h; have := congrArg List.length h; simp [hAlen] at this; omega
      have hpair : (A ++ R).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨list_range'_strictMono lo (j - lo), hpairR, fun x hx y hy => ?_⟩
        rw [List.mem_range'] at hx
        have := hmemR y hy
        omega
      refine ⟨List.append_ne_nil_of_right_ne_nil A hneR, hpair, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [List.mem_range'] at hx; omega
        · have := hmemR x hx; omega
      · have hm : j - lo = (j - lo - 1) + 1 := by omega
        rw [List.head?_append_of_ne_nil _ hAne]
        dsimp only [A]
        rw [hm, List.range'_succ]; rfl
      · rw [List.getLast?_append_of_ne_nil _ hneR, hlastR]
      · rw [List.length_append, hAlen]
        have hlenR' : R.length + chordSavings rest bs = hi - j + 1 := hlenR
        omega
      · refine append_adj_step G P A R ?_ hadjR ?_
        · intro k hk
          simp only [A, List.getElem_range']; omega
        · intro hAne' hRne'
          left
          have hlastA : A[A.length - 1]'(by omega) = j - 1 := by
            simp only [A, List.getElem_range']
            have hAlen' : (List.range' lo (j - lo)).length = j - lo := List.length_range'
            omega
          rw [hlastA, hR_head]
          omega

/-- **Theorem 3 (Disjoint Chord-Adjuster Subset-Sum Engine)** -/
theorem path_disjoint_chords_subset_sum_cycles
    (G : SimpleGraph V) (P : List V) (hP : IsSimplePath G P)
    (a b : ℕ) (hab : a + 2 ≤ b) (hbL : b < P.length)
    (chords : List (ℕ × ℕ)) (hdc : DisjointChords G P a b chords)
    (Q_int : List V) (hQ_nodup : Q_int.Nodup)
    (hQ_adj : ∀ k (hk : k + 1 < Q_int.length), G.Adj Q_int[k] Q_int[k + 1])
    (hQ_disj : ∀ w ∈ Q_int, ∀ i, a ≤ i → i ≤ b → (hi : i < P.length) → w ≠ P[i])
    (hQ_connect :
      match Q_int with
      | [] => G.Adj P[b] P[a]
      | q0 :: qt =>
        G.Adj P[b] q0 ∧
        G.Adj ((q0 :: qt).getLast (by simp)) P[a])
    (mask : List Bool) (hml : chords.length = mask.length)
    (hmin : 3 ≤ (b - a + Q_int.length + 1) - chordSavings chords mask) :
    HasCycleOfLength G ((b - a + Q_int.length + 1) - chordSavings chords mask) := by
  have hQ_nil : Q_int = [] → G.Adj P[b] P[a] := by
    intro h; subst h; exact hQ_connect
  have hQ_cons : ∀ (hneQ : Q_int ≠ []),
      G.Adj P[b] (Q_int.head hneQ) ∧ G.Adj (Q_int.getLast hneQ) P[a] := by
    cases Q_int with
    | nil => intro h; exact absurd rfl h
    | cons q0 qt => intro _; exact hQ_connect
  obtain ⟨hneI, hpairI, hmemI, hheadI, hlastI, hlenI, hadjI⟩ :=
    spliceIndices_head_last_strict G P chords mask a b hdc hml
  let idxs := spliceIndices a b chords mask
  have hneI' : 0 < idxs.length := List.length_pos_iff.mpr hneI
  have hlenI' : idxs.length + chordSavings chords mask = b - a + 1 := hlenI
  have hltP : ∀ x ∈ idxs, x < P.length := fun x hx => by
    have := hmemI x hx; omega
  let P_sub : List V := idxs.pmap (fun x hx => P[x]'hx) hltP
  have hPsub_len : P_sub.length = idxs.length := List.length_pmap
  have hPsub_get : ∀ k (hk : k < idxs.length),
      P_sub[k]'(by omega) = P[idxs[k]]'(hltP idxs[k] (List.getElem_mem hk)) := fun k hk => by
    simp [P_sub]
  have hPsub_nodup : P_sub.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hi : i.val < idxs.length := by omega
    have hj : j.val < idxs.length := by omega
    rw [hPsub_get i.val hi, hPsub_get j.val hj] at hij
    have hidx_eq : idxs[i.val] = idxs[j.val] := (List.Nodup.getElem_inj_iff hP.1).mp hij
    have hpair_nodup : idxs.Nodup := hpairI.imp (fun h => ne_of_lt h)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpair_nodup).mp hidx_eq)
  have hPsub_ne : P_sub ≠ [] := by
    intro h; simp [h] at hPsub_len; omega
  have hPsub_head : P_sub.head hPsub_ne = P[a] := by
    rw [List.head_eq_getElem, hPsub_get 0 hneI']
    have h0 : idxs[0]'hneI' = a := by
      have := List.head?_eq_getElem? (l := idxs)
      rw [hheadI, List.getElem?_eq_getElem hneI'] at this
      exact (Option.some.inj this).symm
    simp only [h0]
  have hPsub_last : P_sub.getLast hPsub_ne = P[b] := by
    rw [List.getLast_eq_getElem]
    have hpos : 0 < idxs.length := List.length_pos_iff.mpr hneI
    have hlast_idx : idxs[idxs.length - 1]'(by omega) = b := by
      have := List.getLast?_eq_getElem? (l := idxs)
      rw [hlastI, List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    have hget := hPsub_get (idxs.length - 1) (by omega)
    simpa [hPsub_len, hlast_idx] using hget
  have hPsub_adj : ∀ k (hk : k + 1 < P_sub.length), G.Adj P_sub[k] P_sub[k + 1] := by
    intro k hk
    rw [hPsub_get k (by omega), hPsub_get (k + 1) (by omega)]
    rcases hadjI k (by omega) with hstep | ⟨_, _, hadj_c⟩
    · have hlt : idxs[k]'(by omega) + 1 < P.length := by
        have hstep' : idxs[k + 1]'(by omega) = idxs[k]'(by omega) + 1 := hstep
        have := hltP (idxs[k + 1]'(by omega)) (List.getElem_mem (by omega))
        omega
      have hpeq : P[idxs[k]'(by omega) + 1]'hlt =
          P[idxs[k + 1]'(by omega)]'(hltP _ (List.getElem_mem (by omega))) := by
        congr 1
        exact hstep.symm
      rw [← hpeq]
      exact hP.2 (idxs[k]'(by omega)) hlt
    · exact hadj_c
  let cyc := P_sub ++ Q_int
  have hcyc_len : cyc.length = (b - a + Q_int.length + 1) - chordSavings chords mask := by
    simp only [cyc, List.length_append, hPsub_len]
    omega
  have hcyc_nodup : cyc.Nodup := by
    rw [List.nodup_append]
    refine ⟨hPsub_nodup, hQ_nodup, fun v hvP w hwQ heq => ?_⟩
    subst heq
    rw [List.mem_iff_getElem] at hvP
    rcases hvP with ⟨k, hk, rfl⟩
    rw [hPsub_get k (by omega)] at hwQ
    have hm := hmemI (idxs[k]'(by omega)) (List.getElem_mem (by omega))
    exact hQ_disj _ hwQ (idxs[k]'(by omega)) hm.1 hm.2 (hltP _ (List.getElem_mem (by omega))) rfl
  have hcyc_adj : ∀ k (hk : k + 1 < cyc.length), G.Adj cyc[k] cyc[k + 1] := by
    intro k hk
    have hk_len : k + 1 < P_sub.length + Q_int.length := by simpa [cyc, List.length_append] using hk
    by_cases hk1 : k + 1 < P_sub.length
    · simp only [cyc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
      exact hPsub_adj k hk1
    · by_cases hk2 : k < P_sub.length
      · have hneQ : Q_int ≠ [] := by intro h; simp [h] at hk_len; omega
        have hkeq : k = P_sub.length - 1 := by omega
        have h1 : cyc[k]'(by omega) = P[b] := by
          simp only [cyc]; rw [List.getElem_append_left hk2]
          simpa [hkeq, List.getLast_eq_getElem] using hPsub_last
        have h2 : cyc[k + 1]'hk = Q_int.head hneQ := by
          simp only [cyc]; rw [List.getElem_append_right (by omega), List.head_eq_getElem hneQ]
          congr 1; omega
        rw [h1, h2]
        exact (hQ_cons hneQ).1
      · simp only [cyc]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hshift : k + 1 - P_sub.length = (k - P_sub.length) + 1 := by omega
        simp only [hshift]
        exact hQ_adj (k - P_sub.length) (by omega)
  have hcyc_ne : cyc ≠ [] := by intro h; simp [h] at hcyc_len; omega
  have hcyc_close : G.Adj (cyc.getLast hcyc_ne) (cyc.head hcyc_ne) := by
    have hhead_cyc : cyc.head hcyc_ne = P[a] := by
      simp only [cyc]
      rw [List.head_append_of_ne_nil hPsub_ne]
      exact hPsub_head
    rw [hhead_cyc]
    by_cases hQnil : Q_int = []
    · have hlast_cyc : cyc.getLast hcyc_ne = P[b] := by
        simp only [cyc, hQnil, List.append_nil]; exact hPsub_last
      rw [hlast_cyc]
      exact hQ_nil hQnil
    · have hlast_cyc : cyc.getLast hcyc_ne = Q_int.getLast hQnil := by
        simp only [cyc]
        exact List.getLast_append_of_ne_nil _ hQnil
      rw [hlast_cyc]
      exact (hQ_cons hQnil).2
  have hres := hasCycleOfLength_of_list G cyc (by omega) hcyc_nodup hcyc_adj hcyc_close
  rwa [hcyc_len] at hres

/-- **Theorem 4a (Even Dyadic Interval Forces `HasPower G`)** -/
theorem even_dyadic_interval_hasPower (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (heven : ∀ r : ℕ, 2 * m ≤ 2 * r → 2 * r ≤ 4 * m → HasCycleOfLength G (2 * r)) :
    HasPower G := by
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨2, le_rfl, heven 2 (by omega) (by omega)⟩
  · have hm2 : 2 ≤ m := by omega
    let k := Nat.log 2 (2 * m - 1) + 1
    have hk_ge : 2 ≤ k := by
      have h1 : 1 ≤ Nat.log 2 (2 * m - 1) := by
        exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    have hlow : 2 * m ≤ 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * m - 1)
      dsimp only [k]
      omega
    have hhigh : 2 ^ k ≤ 4 * m := by
      have hle := Nat.pow_log_le_self 2 (by omega : 2 * m - 1 ≠ 0)
      have hpow : 2 ^ k = 2 * 2 ^ Nat.log 2 (2 * m - 1) := by
        simp [k, pow_succ']
      omega
    have h2dvd : 2 ^ k = 2 * (2 ^ (k - 1)) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    refine ⟨k, hk_ge, ?_⟩
    rw [h2dvd]
    exact heven (2 ^ (k - 1)) (by omega) (by omega)

/-- **Theorem 4b (Step-2 Disjoint Chord-Adjuster Closure)**:
    If a simple path `P` has an even-base enclosing bridge (`2 ∣ B`, `B = b - a + Q_int.length + 1`)
    and `t` pairwise-disjoint inner chords each with saving `j - i - 1 = 2`, and `4 ≤ 2 * (B - 2 * t)`
    and `B ≤ 4 * t` (so `[B - 2t, B]` has dyadic ratio ≥ 2), then `HasPower G` holds! -/
theorem path_disjoint_chords_step2_hasPower
    (G : SimpleGraph V) (P : List V) (hP : IsSimplePath G P)
    (a b : ℕ) (hab : a + 2 ≤ b) (hbL : b < P.length)
    (chords : List (ℕ × ℕ)) (hdc : DisjointChords G P a b chords)
    (hstep2 : ∀ c ∈ chords, c.2 - c.1 - 1 = 2)
    (Q_int : List V) (hQ_nodup : Q_int.Nodup)
    (hQ_disj : ∀ v ∈ Q_int, ∀ idx, a ≤ idx → idx ≤ b → (h : idx < P.length) → v ≠ P[idx])
    (hQ_adj : ∀ k (hk : k + 1 < Q_int.length), G.Adj Q_int[k] Q_int[k + 1])
    (hQ_connect :
      match Q_int with
      | [] => G.Adj P[b] P[a]
      | q0 :: qt => G.Adj P[b] q0 ∧ G.Adj ((q0 :: qt).getLast (by simp)) P[a])
    (m : ℕ) (hm : 2 ≤ m)
    (hBeven : b - a + Q_int.length + 1 = 2 * (m + chords.length))
    (hratio : m ≤ chords.length) :
    HasPower G := by
  have hmask_sav : ∀ (cs : List (ℕ × ℕ)), (∀ c ∈ cs, c.2 - c.1 - 1 = 2) →
      ∀ s ≤ cs.length, ∃ mask : List Bool, cs.length = mask.length ∧ chordSavings cs mask = 2 * s := by
    intro cs hcs
    induction cs with
    | nil =>
      intro s hs
      have hs0 : s = 0 := by simp at hs; omega
      exact ⟨[], rfl, by simp [chordSavings, hs0]⟩
    | cons c tl ih =>
      intro s hs
      have hc2 : c.2 - c.1 - 1 = 2 := hcs c (by simp)
      have htl : ∀ x ∈ tl, x.2 - x.1 - 1 = 2 := fun x hx => hcs x (by simp [hx])
      by_cases hs0 : s = 0
      · obtain ⟨mask, hml, hsav⟩ := ih htl 0 (Nat.zero_le _)
        exact ⟨false :: mask, by simpa using hml, by simp [chordSavings, hsav, hs0]⟩
      · obtain ⟨mask, hml, hsav⟩ := ih htl (s - 1) (by simp at hs; omega)
        refine ⟨true :: mask, by simpa using hml, ?_⟩
        simp only [chordSavings, ↓reduceIte, hc2, hsav]
        omega
  apply even_dyadic_interval_hasPower G m (by omega)
  intro r hlow hhigh
  have hr_le : r ≤ m + chords.length := by omega
  let s := m + chords.length - r
  have hs_le : s ≤ chords.length := by omega
  obtain ⟨mask, hml, hsav⟩ := hmask_sav chords hstep2 s hs_le
  have hlen_eq : (b - a + Q_int.length + 1) - chordSavings chords mask = 2 * r := by
    rw [hBeven, hsav]; omega
  have hcyc := path_disjoint_chords_subset_sum_cycles G P hP a b hab hbL chords hdc
    Q_int hQ_nodup hQ_adj hQ_disj hQ_connect mask hml (by omega)
  rwa [hlen_eq] at hcyc

/-! ## Section 4: Theorem 5 & Theorem 6 — Rainbow, Möbius Ladder & Chord-Matching Trichotomy -/

/-- **Theorem 5a (Nested Rainbow Chords Force `k` Distinct Cycle Lengths)**:
    `k` nested chords `(i_r, j_r)` on a simple path `P` (`i_0 < ... < i_{k-1} < j_{k-1} < ... < j_0`)
    unconditionally force `k` strictly distinct simple cycle lengths in `G`. -/
theorem path_nested_rainbow_distinct_cycles
    (G : SimpleGraph V) (P : List V) (hP : IsSimplePath G P)
    (k : ℕ) (i j : Fin k → ℕ)
    (hi_mono : StrictMono i) (hj_anti : StrictAnti j)
    (hcross : ∀ r : Fin k, i r + 2 ≤ j r)
    (hbound : ∀ r : Fin k, j r < P.length)
    (hchord : ∀ r : Fin k, G.Adj (P[i r]'(by have := hcross r; have := hbound r; omega))
                                 (P[j r]'(hbound r))) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧ ∀ r : Fin k, HasCycleOfLength G (f r) := by
  refine ⟨fun r => j r - i r + 1, ?_, ?_⟩
  · intro r1 r2 heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hi_mono hlt
      have h2 := hj_anti hlt
      have h3 := hcross r2
      omega
    · have h1 := hi_mono hgt
      have h2 := hj_anti hgt
      have h3 := hcross r1
      omega
  · intro r
    have hdc : DisjointChords G P (i r) (j r) [] := by
      dsimp only [DisjointChords]; have := hcross r; omega
    have hcyc := path_disjoint_chords_subset_sum_cycles G P hP (i r) (j r) (hcross r) (hbound r)
      [] hdc [] (by simp) (by simp) (by simp) ((G.adj_comm _ _).mp (hchord r)) [] rfl
      (by simp [chordSavings]; have := hcross r; omega)
    simpa [chordSavings] using hcyc

/-- **Theorem 5b (Möbius-Ladder Crossing Chords Force `k - 1` Distinct Cycle Lengths)**:
    `k` pairwise-crossing chords `(i_r, j_r)` on `P` (`i_0 < ... < i_{k-1} < j_0 < ... < j_{k-1}`)
    unconditionally force `k - 1` strictly distinct simple cycle lengths
    `(i_r - i_0) + (j_r - j_0) + 2` for `r = 1, ..., k - 1`. -/
theorem path_mobius_ladder_distinct_cycles
    (G : SimpleGraph V) (P : List V) (hP : IsSimplePath G P)
    (k : ℕ) (hk : 1 ≤ k) (i j : Fin k → ℕ)
    (hi_mono : StrictMono i) (hj_mono : StrictMono j)
    (hsep : ∀ r1 r2 : Fin k, i r1 < j r2)
    (hbound : ∀ r : Fin k, j r < P.length)
    (hchord : ∀ r : Fin k, G.Adj (P[i r]'(by have := hsep r r; have := hbound r; omega))
                                 (P[j r]'(hbound r))) :
    ∃ f : Fin (k - 1) → ℕ, Function.Injective f ∧ ∀ r : Fin (k - 1), HasCycleOfLength G (f r) := by
  let r0 : Fin k := ⟨0, by omega⟩
  let toFin : Fin (k - 1) → Fin k := fun r => ⟨r.val + 1, by omega⟩
  refine ⟨fun r => (i (toFin r) - i r0) + (j (toFin r) - j r0) + 2, ?_, ?_⟩
  · intro r1 r2 heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : toFin r1 < toFin r2 := Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; omega)
      have h1 := hi_mono hlt'
      have h2 := hj_mono hlt'
      have h01 : r0 < toFin r1 := Fin.mk_lt_mk.mpr (by omega)
      have hi0 := hi_mono h01
      have hj0 := hj_mono h01
      omega
    · have hgt' : toFin r2 < toFin r1 := Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hgt; omega)
      have h1 := hi_mono hgt'
      have h2 := hj_mono hgt'
      have h02 : r0 < toFin r2 := Fin.mk_lt_mk.mpr (by omega)
      have hi0 := hi_mono h02
      have hj0 := hj_mono h02
      omega
  · intro r
    let rr := toFin r
    have h0r : r0 < rr := Fin.mk_lt_mk.mpr (by omega)
    have hi0r : i r0 < i rr := hi_mono h0r
    have hj0r : j r0 < j rr := hj_mono h0r
    have hsep_r : i rr < j r0 := hsep rr r0
    have hbd_r : j rr < P.length := hbound rr
    let A := List.range' (i r0) (i rr - i r0 + 1)
    let B := (List.range' (j r0) (j rr - j r0 + 1)).reverse
    let idxs := A ++ B
    have hAlen : A.length = i rr - i r0 + 1 := List.length_range'
    have hBlen : B.length = j rr - j r0 + 1 := by simp [B]
    have hIlen : idxs.length = (i rr - i r0) + (j rr - j r0) + 2 := by
      simp [idxs, hAlen, hBlen]; omega
    have hltP : ∀ x ∈ idxs, x < P.length := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_range'] at hx; omega
      · rw [List.mem_reverse, List.mem_range'] at hx; omega
    have hInodup : idxs.Nodup := by
      rw [List.nodup_append]
      refine ⟨(list_range'_strictMono _ _).imp (fun h => ne_of_lt h),
        List.nodup_reverse.mpr ((list_range'_strictMono _ _).imp (fun h => ne_of_lt h)),
        fun x hx y hy heq => ?_⟩
      subst heq
      rw [List.mem_range'] at hx
      rw [List.mem_reverse, List.mem_range'] at hy
      omega
    let cyc : List V := idxs.pmap (fun x hx => P[x]'hx) hltP
    have hcyc_len : cyc.length = idxs.length := List.length_pmap
    have hcyc_get : ∀ t (ht : t < idxs.length),
        cyc[t]'(by omega) = P[idxs[t]]'(hltP idxs[t] (List.getElem_mem ht)) := fun t ht => by
      simp [cyc]
    have hcyc_nodup : cyc.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      rw [hcyc_get a.val (by omega), hcyc_get b.val (by omega)] at hab
      have heq := (List.Nodup.getElem_inj_iff hP.1).mp hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hInodup).mp heq)
    have hB_get : ∀ t (ht : t < B.length), B[t] = j rr - t := by
      intro t ht
      simp only [B, List.getElem_reverse, List.length_range', List.getElem_range']
      omega
    have hcyc_adj : ∀ t (ht : t + 1 < cyc.length), G.Adj cyc[t] cyc[t + 1] := by
      intro t ht
      rw [hcyc_get t (by omega), hcyc_get (t + 1) (by omega)]
      by_cases ht1 : t + 1 < A.length
      · have h1 : idxs[t]'(by omega) = i r0 + t := by
          simp only [idxs]; rw [List.getElem_append_left (by omega)]; simp [A]
        have h2 : idxs[t + 1]'(by omega) = i r0 + t + 1 := by
          simp only [idxs]; rw [List.getElem_append_left ht1]; simp [A]; omega
        simp only [h1, h2]
        exact hP.2 (i r0 + t) (by omega)
      · by_cases ht2 : t < A.length
        · have h1 : idxs[t]'(by omega) = i rr := by
            simp only [idxs]; rw [List.getElem_append_left ht2]; simp [A]; omega
          have h2 : idxs[t + 1]'(by omega) = j rr := by
            simp only [idxs]; rw [List.getElem_append_right (by omega)]
            have hz : t + 1 - A.length = 0 := by omega
            simp only [hz, hB_get 0 (by omega), Nat.sub_zero]
          simp only [h1, h2]
          exact hchord rr
        · have htB : t - A.length < B.length := by omega
          have htB1 : t + 1 - A.length < B.length := by omega
          have h1 : idxs[t]'(by omega) = j rr - (t - A.length) := by
            simp only [idxs]; rw [List.getElem_append_right (by omega)]; exact hB_get _ htB
          have h2 : idxs[t + 1]'(by omega) = j rr - (t + 1 - A.length) := by
            simp only [idxs]; rw [List.getElem_append_right (by omega)]; exact hB_get _ htB1
          have hstep : j rr - (t + 1 - A.length) + 1 = j rr - (t - A.length) := by omega
          simp only [h1, h2]
          have := hP.2 (j rr - (t + 1 - A.length)) (by omega)
          exact (G.adj_comm _ _).mp (by simpa [hstep] using this)
    have hcyc_close : G.Adj (cyc.getLast (by intro h; simp [h] at hcyc_len; omega))
                            (cyc.head (by intro h; simp [h] at hcyc_len; omega)) := by
      have hhead : cyc.head (by intro h; simp [h] at hcyc_len; omega) =
          P[i r0]'(by have := hsep r0 r0; have := hbound r0; omega) := by
        rw [List.head_eq_getElem, hcyc_get 0 (by omega)]
        have h0 : idxs[0]'(by omega) = i r0 := by
          simp only [idxs]; rw [List.getElem_append_left (by omega)]; simp [A]
        simp only [h0]
      have hlast : cyc.getLast (by intro h; simp [h] at hcyc_len; omega) =
          P[j r0]'(hbound r0) := by
        rw [List.getLast_eq_getElem, hcyc_get (cyc.length - 1) (by omega)]
        have hL : idxs[cyc.length - 1]'(by omega) = j r0 := by
          simp only [idxs]; rw [List.getElem_append_right (by omega)]
          rw [hB_get (cyc.length - 1 - A.length) (by omega)]
          omega
        simp only [hL]
      rw [hlast, hhead]
      exact (G.adj_comm _ _).mp (hchord r0)
    have hres := hasCycleOfLength_of_list G cyc (by omega) hcyc_nodup hcyc_adj hcyc_close
    rw [hcyc_len, hIlen] at hres
    exact hres

/-- Standard Erdős–Szekeres theorem on a strictly-ordered finite sequence of distinct naturals:
    a sequence of length `> k * k` contains either a strictly increasing or strictly decreasing
    subsequence of length `k + 1`. -/
lemma erdos_szekeres_nat {n k : ℕ} (hn : k * k < n)
    (a : Fin n → ℕ) (hinj : Function.Injective a) :
    (∃ s : Fin (k + 1) → Fin n, StrictMono s ∧ StrictMono (a ∘ s)) ∨
    (∃ s : Fin (k + 1) → Fin n, StrictMono s ∧ StrictAnti (a ∘ s)) := by
  classical
  let incChains (x : Fin n) : Set ℕ :=
    {L | ∃ (s : Fin L → Fin n), StrictMono s ∧ StrictMono (a ∘ s) ∧
      ∃ hL : 0 < L, s ⟨L - 1, by omega⟩ = x}
  let decChains (x : Fin n) : Set ℕ :=
    {L | ∃ (s : Fin L → Fin n), StrictMono s ∧ StrictAnti (a ∘ s) ∧
      ∃ hL : 0 < L, s ⟨L - 1, by omega⟩ = x}
  have hinc_bdd : ∀ x, BddAbove (incChains x) := fun x =>
    ⟨n, fun L ⟨s, hs, _, _⟩ => by
      have hcard := Fintype.card_le_of_injective s hs.injective
      simpa using hcard⟩
  have hdec_bdd : ∀ x, BddAbove (decChains x) := fun x =>
    ⟨n, fun L ⟨s, hs, _, _⟩ => by
      have hcard := Fintype.card_le_of_injective s hs.injective
      simpa using hcard⟩
  have h1_inc : ∀ x, 1 ∈ incChains x := fun x =>
    ⟨fun _ => x, fun u v h => by omega, fun u v h => by omega, by omega, rfl⟩
  have h1_dec : ∀ x, 1 ∈ decChains x := fun x =>
    ⟨fun _ => x, fun u v h => by omega, fun u v h => by omega, by omega, rfl⟩
  let fInc (x : Fin n) : ℕ := sSup (incChains x)
  let fDec (x : Fin n) : ℕ := sSup (decChains x)
  have hfInc_mem : ∀ x, fInc x ∈ incChains x := fun x =>
    Nat.sSup_mem ⟨1, h1_inc x⟩ (hinc_bdd x)
  have hfDec_mem : ∀ x, fDec x ∈ decChains x := fun x =>
    Nat.sSup_mem ⟨1, h1_dec x⟩ (hdec_bdd x)
  have hfInc_pos : ∀ x, 1 ≤ fInc x := fun x =>
    le_csSup (hinc_bdd x) (h1_inc x)
  have hfDec_pos : ∀ x, 1 ≤ fDec x := fun x =>
    le_csSup (hdec_bdd x) (h1_dec x)
  by_cases hI : ∃ x, k + 1 ≤ fInc x
  · left
    obtain ⟨x, hx⟩ := hI
    obtain ⟨s, hs, has, _⟩ := hfInc_mem x
    refine ⟨fun r => s ⟨r.val, by omega⟩,
      fun u v huv => hs (Fin.mk_lt_mk.mpr (Fin.lt_def.mp huv)),
      fun u v huv => has (Fin.mk_lt_mk.mpr (Fin.lt_def.mp huv))⟩
  · by_cases hD : ∃ x, k + 1 ≤ fDec x
    · right
      obtain ⟨x, hx⟩ := hD
      obtain ⟨s, hs, has, _⟩ := hfDec_mem x
      refine ⟨fun r => s ⟨r.val, by omega⟩,
        fun u v huv => hs (Fin.mk_lt_mk.mpr (Fin.lt_def.mp huv)),
        fun u v huv => has (Fin.mk_lt_mk.mpr (Fin.lt_def.mp huv))⟩
    · exfalso
      push Not at hI hD
      let phi : Fin n → Fin k × Fin k := fun x =>
        (⟨fInc x - 1, by have := hI x; have := hfInc_pos x; omega⟩,
         ⟨fDec x - 1, by have := hD x; have := hfDec_pos x; omega⟩)
      have hstep_contra : ∀ x y : Fin n, x < y → phi x = phi y → False := by
        intro x y hlt hxy
        have hEqI : fInc x = fInc y := by
          have h1 := congrArg (fun p => p.1.val) hxy
          dsimp only [phi] at h1
          have := hfInc_pos x; have := hfInc_pos y; omega
        have hEqD : fDec x = fDec y := by
          have h2 := congrArg (fun p => p.2.val) hxy
          dsimp only [phi] at h2
          have := hfDec_pos x; have := hfDec_pos y; omega
        have hane : a x ≠ a y := fun h => ne_of_lt hlt (hinj h)
        rcases lt_or_gt_of_ne hane with halt | hagt
        · obtain ⟨s, hs, has, hLpos, hlast⟩ := hfInc_mem x
          let L := fInc x
          let s' : Fin (L + 1) → Fin n := fun r =>
            if h : r.val < L then s ⟨r.val, h⟩ else y
          have hs'_mono : StrictMono s' := by
            intro u v huv
            have huv' : u.val < v.val := Fin.lt_def.mp huv
            by_cases hv : v.val < L
            · have hu : u.val < L := by omega
              simp only [s', hu, hv, ↓reduceDIte]
              exact hs (Fin.mk_lt_mk.mpr huv')
            · have hu : u.val < L := by omega
              simp only [s', hu, hv, ↓reduceDIte]
              have hle : s ⟨u.val, hu⟩ ≤ s ⟨L - 1, by omega⟩ :=
                hs.monotone (Fin.mk_le_mk.mpr (by omega))
              rw [hlast] at hle
              exact lt_of_le_of_lt hle hlt
          have has'_mono : StrictMono (a ∘ s') := by
            intro u v huv
            have huv' : u.val < v.val := Fin.lt_def.mp huv
            by_cases hv : v.val < L
            · have hu : u.val < L := by omega
              simp only [Function.comp_apply, s', hu, hv, ↓reduceDIte]
              exact has (Fin.mk_lt_mk.mpr huv')
            · have hu : u.val < L := by omega
              simp only [Function.comp_apply, s', hu, hv, ↓reduceDIte]
              have hle : a (s ⟨u.val, hu⟩) ≤ a (s ⟨L - 1, by omega⟩) :=
                has.monotone (Fin.mk_le_mk.mpr (by omega))
              rw [hlast] at hle
              exact lt_of_le_of_lt hle halt
          have hmem : L + 1 ∈ incChains y :=
            ⟨s', hs'_mono, has'_mono, by omega, by simp [s']⟩
          have hle : L + 1 ≤ fInc y := le_csSup (hinc_bdd y) hmem
          omega
        · obtain ⟨s, hs, has, hLpos, hlast⟩ := hfDec_mem x
          let L := fDec x
          let s' : Fin (L + 1) → Fin n := fun r =>
            if h : r.val < L then s ⟨r.val, h⟩ else y
          have hs'_mono : StrictMono s' := by
            intro u v huv
            have huv' : u.val < v.val := Fin.lt_def.mp huv
            by_cases hv : v.val < L
            · have hu : u.val < L := by omega
              simp only [s', hu, hv, ↓reduceDIte]
              exact hs (Fin.mk_lt_mk.mpr huv')
            · have hu : u.val < L := by omega
              simp only [s', hu, hv, ↓reduceDIte]
              have hle : s ⟨u.val, hu⟩ ≤ s ⟨L - 1, by omega⟩ :=
                hs.monotone (Fin.mk_le_mk.mpr (by omega))
              rw [hlast] at hle
              exact lt_of_le_of_lt hle hlt
          have has'_anti : StrictAnti (a ∘ s') := by
            intro u v huv
            have huv' : u.val < v.val := Fin.lt_def.mp huv
            by_cases hv : v.val < L
            · have hu : u.val < L := by omega
              simp only [Function.comp_apply, s', hu, hv, ↓reduceDIte]
              exact has (Fin.mk_lt_mk.mpr huv')
            · have hu : u.val < L := by omega
              simp only [Function.comp_apply, s', hu, hv, ↓reduceDIte]
              have hle : a (s ⟨L - 1, by omega⟩) ≤ a (s ⟨u.val, hu⟩) :=
                has.antitone (Fin.mk_le_mk.mpr (by omega))
              rw [hlast] at hle
              exact lt_of_lt_of_le hagt hle
          have hmem : L + 1 ∈ decChains y :=
            ⟨s', hs'_mono, has'_anti, by omega, by simp [s']⟩
          have hle : L + 1 ≤ fDec y := le_csSup (hdec_bdd y) hmem
          omega
      have hphi_inj : Function.Injective phi := by
        intro x y hxy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hstep_contra x y hlt hxy
        · exact hstep_contra y x hgt hxy.symm
      have hcard := Fintype.card_le_of_injective phi hphi_inj
      simp only [Fintype.card_fin, Fintype.card_prod] at hcard
      omega

/-- Greedy interval-scheduling dichotomy on finite intervals `(i, j)` with `i < j`:
    if `t * M < C.card`, then EITHER there exist `t + 1` pairwise-disjoint intervals in `C`,
    OR some point `x` is contained in `> M` intervals of `C`. -/
lemma interval_greedy_dichotomy (t M : ℕ) :
    ∀ (C : Finset (ℕ × ℕ)),
      (∀ c ∈ C, c.1 < c.2) →
      t * M < C.card →
      (∃ s : Fin (t + 1) → ℕ × ℕ,
        (∀ r, s r ∈ C) ∧ ∀ r1 r2, r1 < r2 → (s r1).2 < (s r2).1) ∨
      (∃ x : ℕ, M < (C.filter fun c => c.1 ≤ x ∧ x ≤ c.2).card) := by
  induction t with
  | zero =>
    intro C _ hcard
    left
    have hne : C.Nonempty := Finset.card_pos.mp (by simpa using hcard)
    obtain ⟨c0, hc0⟩ := hne
    exact ⟨fun _ => c0, fun _ => hc0, fun r1 r2 h => by omega⟩
  | succ t' ih =>
    intro C hlt hcard
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c0, hc0_mem, hc0_min⟩ := Finset.exists_min_image C Prod.snd hne
    let hit := C.filter fun c => c.1 ≤ c0.2 ∧ c0.2 ≤ c.2
    let rem := C.filter fun c => c0.2 < c.1
    have hcover : C ⊆ hit ∪ rem := by
      intro c hc
      rw [Finset.mem_union]
      by_cases h1 : c.1 ≤ c0.2
      · left; exact Finset.mem_filter.mpr ⟨hc, h1, hc0_min c hc⟩
      · right; exact Finset.mem_filter.mpr ⟨hc, by omega⟩
    have hcard_le : C.card ≤ hit.card + rem.card :=
      le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    by_cases hhit : M < hit.card
    · right; exact ⟨c0.2, hhit⟩
    · have hrem_card : t' * M < rem.card := by
        have hmul : (t' + 1) * M = t' * M + M := Nat.succ_mul t' M
        omega
      have hrem_lt : ∀ c ∈ rem, c.1 < c.2 := fun c hc => hlt c (Finset.mem_filter.mp hc).1
      rcases ih rem hrem_lt hrem_card with ⟨s, hs_mem, hs_disj⟩ | ⟨x, hx⟩
      · left
        let s' : Fin (t' + 2) → ℕ × ℕ := fun r =>
          if h : r.val = 0 then c0 else s ⟨r.val - 1, by omega⟩
        refine ⟨s', ?_, ?_⟩
        · intro r
          by_cases hr : r.val = 0
          · simp only [s', hr, ↓reduceDIte]
            exact hc0_mem
          · simp only [s', hr, ↓reduceDIte]
            exact (Finset.mem_filter.mp (hs_mem _)).1
        · intro r1 r2 hr12
          have hr12' : r1.val < r2.val := Fin.lt_def.mp hr12
          by_cases h1 : r1.val = 0
          · have h2 : r2.val ≠ 0 := by omega
            simp only [s', h1, h2, ↓reduceDIte]
            exact (Finset.mem_filter.mp (hs_mem _)).2
          · have h2 : r2.val ≠ 0 := by omega
            simp only [s', h1, h2, ↓reduceDIte]
            exact hs_disj ⟨r1.val - 1, by omega⟩ ⟨r2.val - 1, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega))
      · right
        refine ⟨x, lt_of_lt_of_le hx (Finset.card_le_card fun c hc => ?_)⟩
        simp only [Finset.mem_filter, rem] at hc ⊢
        exact ⟨hc.1.1, hc.2⟩

/-- **Theorem 6 (Chord-Matching Trichotomy on a Path)**:
    Given ANY matching `C` of `m > t * (k * k + 1)` chords on a path (pairwise distinct
    endpoints, `i < j`), EITHER:
    1. `C` contains `t + 1` pairwise-disjoint chords, OR
    2. `C` contains `k + 1` nested rainbow chords (`i_0 < ... < i_k < j_k < ... < j_0`), OR
    3. `C` contains `k + 1` Möbius-ladder crossing chords (`i_0 < ... < i_k < j_0 < ... < j_k`). -/
theorem chord_matching_trichotomy
    (t k : ℕ) (C : Finset (ℕ × ℕ))
    (hlt : ∀ c ∈ C, c.1 < c.2)
    (hmatch : ∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 →
      c1.1 ≠ c2.1 ∧ c1.2 ≠ c2.2 ∧ c1.1 ≠ c2.2 ∧ c1.2 ≠ c2.1)
    (hcard : t * (k * k + 1) < C.card) :
    (∃ s : Fin (t + 1) → ℕ × ℕ,
      (∀ r, s r ∈ C) ∧ ∀ r1 r2, r1 < r2 → (s r1).2 < (s r2).1) ∨
    (∃ s : Fin (k + 1) → ℕ × ℕ,
      (∀ r, s r ∈ C) ∧ StrictMono (fun r => (s r).1) ∧ StrictAnti (fun r => (s r).2) ∧
      ∀ r1 r2, (s r1).1 < (s r2).2) ∨
    (∃ s : Fin (k + 1) → ℕ × ℕ,
      (∀ r, s r ∈ C) ∧ StrictMono (fun r => (s r).1) ∧ StrictMono (fun r => (s r).2) ∧
      ∀ r1 r2, (s r1).1 < (s r2).2) := by
  rcases interval_greedy_dichotomy t (k * k + 1) C hlt hcard with hdisj | ⟨x, hx⟩
  · left; exact hdisj
  · right
    let hit := C.filter fun c => c.1 ≤ x ∧ x ≤ c.2
    have hx' : k * k + 1 < hit.card := hx
    let strict := hit.filter fun c => c.1 < x ∧ x < c.2
    let bdry := hit.filter fun c => c.1 = x ∨ c.2 = x
    have hbdry_le : bdry.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c1 hc1 c2 hc2
      by_contra hne
      simp only [bdry, hit, Finset.mem_filter] at hc1 hc2
      have hm := hmatch c1 hc1.1.1 c2 hc2.1.1 hne
      rcases hc1.2 with h1 | h1 <;> rcases hc2.2 with h2 | h2
      · exact hm.1 (h1.trans h2.symm)
      · exact hm.2.2.1 (h1.trans h2.symm)
      · exact hm.2.2.2 (h1.trans h2.symm)
      · exact hm.2.1 (h1.trans h2.symm)
    have hsub : hit ⊆ strict ∪ bdry := by
      intro c hc
      rw [Finset.mem_union]
      have hcx := (Finset.mem_filter.mp hc).2
      by_cases hb : c.1 = x ∨ c.2 = x
      · right; exact Finset.mem_filter.mpr ⟨hc, hb⟩
      · left
        push Not at hb
        exact Finset.mem_filter.mpr ⟨hc, lt_of_le_of_ne hcx.1 hb.1, lt_of_le_of_ne hcx.2 hb.2.symm⟩
    have hstrict_card : k * k < strict.card := by
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le strict bdry)
      omega
    let lefts := strict.image Prod.fst
    have hleft_inj : Set.InjOn Prod.fst (strict : Set (ℕ × ℕ)) := by
      intro c1 hc1 c2 hc2 heq
      by_contra hne
      have hm := hmatch c1 (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).1
                        c2 (Finset.mem_filter.mp (Finset.mem_filter.mp hc2).1).1 hne
      exact hm.1 heq
    have hlefts_card : lefts.card = strict.card := Finset.card_image_of_injOn hleft_inj
    let emb := lefts.orderEmbOfFin hlefts_card
    have hex_chord : ∀ r : Fin strict.card, ∃ c ∈ strict, c.1 = emb r := by
      intro r
      have hmem : emb r ∈ lefts := Finset.orderEmbOfFin_mem lefts hlefts_card r
      rw [Finset.mem_image] at hmem
      exact hmem
    let ch : Fin strict.card → ℕ × ℕ := fun r => (hex_chord r).choose
    have hch_mem : ∀ r, ch r ∈ strict := fun r => (hex_chord r).choose_spec.1
    have hch_fst : ∀ r, (ch r).1 = emb r := fun r => (hex_chord r).choose_spec.2
    have hch_C : ∀ r, ch r ∈ C := fun r =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hch_mem r)).1).1
    have hch_x : ∀ r, (ch r).1 < x ∧ x < (ch r).2 := fun r =>
      (Finset.mem_filter.mp (hch_mem r)).2
    have hch_fst_mono : StrictMono (fun r => (ch r).1) := fun r1 r2 h => by
      dsimp only
      rw [hch_fst r1, hch_fst r2]
      exact emb.strictMono h
    have hch_snd_inj : Function.Injective (fun r => (ch r).2) := by
      intro r1 r2 heq
      by_contra hne
      have hch_ne : ch r1 ≠ ch r2 := fun h => by
        have h1 : (ch r1).1 = (ch r2).1 := congrArg Prod.fst h
        exact hne (hch_fst_mono.injective h1)
      exact (hmatch (ch r1) (hch_C r1) (ch r2) (hch_C r2) hch_ne).2.1 heq
    rcases erdos_szekeres_nat hstrict_card (fun r => (ch r).2) hch_snd_inj with
      ⟨s, hs_mono, hs_inc⟩ | ⟨s, hs_mono, hs_dec⟩
    · right
      refine ⟨fun r => ch (s r), fun r => hch_C (s r),
        fun r1 r2 h => hch_fst_mono (hs_mono h),
        fun r1 r2 h => hs_inc h,
        fun r1 r2 => lt_trans (hch_x (s r1)).1 (hch_x (s r2)).2⟩
    · left
      refine ⟨fun r => ch (s r), fun r => hch_C (s r),
        fun r1 r2 h => hch_fst_mono (hs_mono h),
        fun r1 r2 h => hs_dec h,
        fun r1 r2 => lt_trans (hch_x (s r1)).1 (hch_x (s r2)).2⟩

/-! ## Section 5: Theorem 7 — Chordless-Cycle Arc-Preserving Exponential Growth & Short-Ear Bound -/

/-- One-step neighborhood expansion of `B` avoiding `C₂`. -/
def stepBall [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₂ B : Finset V) : Finset V :=
  B ∪ (Finset.univ.filter fun v => v ∉ C₂ ∧ ∃ u ∈ B, G.Adj u v)

/-- Iterated `r`-step ball starting from `C₁` avoiding `C₂`. -/
def iterBall [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ : Finset V) : ℕ → Finset V
  | 0 => C₁
  | r + 1 => stepBall G C₂ (iterBall G C₁ C₂ r)

/-- **Theorem 7a (Chordless-Cycle Arc-Preserving One-Step Expansion)**:
    In a cubic `(c_num / c_den)`-edge-expander `G`, let `C₁, C₂` be disjoint sets with
    `edgeCutBetween G C₁ C₂ ≤ 2` (the two arcs of a chordless cycle `C`).
    For any `B ⊇ C₁` disjoint from `C₂` with `2 * |B| ≤ |V|`, if `B \ C₁` has NO edges to `C₂`
    (i.e. the BFS wave has not yet formed an external ear to `C₂`), then:
    `c_num * |B| ≤ c_den * (2 + 3 * |(stepBall G C₂ B) \ B|)`. -/
theorem cubic_expander_chordless_cycle_arc_growth
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (c_num c_den : ℕ) (hexp : IsEdgeExpander G c_num c_den)
    (C₁ C₂ B : Finset V) (hC₁B : C₁ ⊆ B) (hBC₂ : Disjoint B C₂)
    (hchordless : edgeCutBetween G C₁ C₂ ≤ 2)
    (hno_ear : edgeCutBetween G (B \ C₁) C₂ = 0)
    (hhalf : 2 * B.card ≤ Fintype.card V) :
    c_num * B.card ≤ c_den * (2 + 3 * ((stepBall G C₂ B) \ B).card) := by
  have hexpB : c_num * B.card ≤ c_den * edgeCut G B := hexp.2.2 B hhalf
  have hcut_split : edgeCut G B =
      edgeCutBetween G B C₂ + edgeCutBetween G B (Bᶜ \ C₂) := by
    unfold edgeCut edgeCutBetween
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hC₂sub : C₂ ⊆ Bᶜ := Finset.subset_compl_iff_disjoint_left.mpr hBC₂
    have hunion : C₂ ∪ (Bᶜ \ C₂) = Bᶜ := Finset.union_sdiff_of_subset hC₂sub
    rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]
  have hBC₂_le : edgeCutBetween G B C₂ ≤ 2 := by
    have hsplitB : C₁ ∪ (B \ C₁) = B := Finset.union_sdiff_of_subset hC₁B
    have hdisjB : Disjoint C₁ (B \ C₁) := Finset.disjoint_sdiff
    have heq : edgeCutBetween G B C₂ = edgeCutBetween G C₁ C₂ + edgeCutBetween G (B \ C₁) C₂ := by
      unfold edgeCutBetween
      conv_lhs => rw [← hsplitB]
      rw [Finset.sum_union hdisjB]
    omega
  have hrest_le : edgeCutBetween G B (Bᶜ \ C₂) ≤ 3 * ((stepBall G C₂ B) \ B).card := by
    unfold edgeCutBetween
    rw [Finset.sum_comm]
    have hsub : (Bᶜ \ C₂).filter (fun v => ∃ u ∈ B, G.Adj u v) ⊆ (stepBall G C₂ B) \ B := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl] at hv
      simp only [stepBall, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inr ⟨hv.1.2, hv.2⟩, hv.1.1⟩
    calc ∑ v ∈ Bᶜ \ C₂, ∑ u ∈ B, (if G.Adj u v then 1 else 0)
        = ∑ v ∈ (Bᶜ \ C₂).filter (fun v => ∃ u ∈ B, G.Adj u v),
            ∑ u ∈ B, (if G.Adj u v then 1 else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnv => ?_
          simp only [Finset.mem_filter, not_and, not_exists] at hnv
          refine Finset.sum_eq_zero fun u hu => ?_
          have hna : ¬ G.Adj u v := fun hadj => by
            exact hnv ‹v ∈ Bᶜ \ C₂› u hu hadj
          simp [hna]
      _ ≤ ∑ v ∈ (Bᶜ \ C₂).filter (fun v => ∃ u ∈ B, G.Adj u v), 3 := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          calc (B.filter fun u => G.Adj u v).card
              ≤ (G.neighborFinset v).card := by
                refine Finset.card_le_card fun u hu => ?_
                simp only [Finset.mem_filter] at hu
                exact (SimpleGraph.mem_neighborFinset G v u).mpr ((G.adj_comm _ _).mp hu.2)
            _ = 3 := hreg v
      _ = ((Bᶜ \ C₂).filter (fun v => ∃ u ∈ B, G.Adj u v)).card * 3 := by simp
      _ ≤ ((stepBall G C₂ B) \ B).card * 3 := Nat.mul_le_mul_right 3 (Finset.card_le_card hsub)
      _ = 3 * ((stepBall G C₂ B) \ B).card := Nat.mul_comm _ _
  calc c_num * B.card
      ≤ c_den * edgeCut G B := hexpB
    _ = c_den * (edgeCutBetween G B C₂ + edgeCutBetween G B (Bᶜ \ C₂)) := by rw [hcut_split]
    _ ≤ c_den * (2 + 3 * ((stepBall G C₂ B) \ B).card) :=
        Nat.mul_le_mul_left c_den (Nat.add_le_add hBC₂_le hrest_le)

/-- **Theorem 7b (Exponential Ball Growth & `O_c(log n)` External-Ear Forcing)**:
    Whenever `3 * c_den ≤ c_num * |C₁|`, if the iterated ball `iterBall G C₁ C₂` has not hit `C₂`
    and stays `≤ |V|/2` for `r` steps, then `(9 * c_den + c_num)^r * |C₁| ≤ (9 * c_den)^r * |B_r|`.
    Hence `B_r` MUST collide with `C₂` (producing an external ear of length `≤ r + 1 = O_c(log n)`)
    before `2 * (9 * c_den + c_num)^r * |C₁| > (9 * c_den)^r * |V|`. -/
theorem cubic_expander_chordless_cycle_ear_bound
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (c_num c_den : ℕ) (hexp : IsEdgeExpander G c_num c_den)
    (C₁ C₂ : Finset V) (hdisj : Disjoint C₁ C₂)
    (hchordless : edgeCutBetween G C₁ C₂ ≤ 2)
    (hseed : 3 * c_den ≤ c_num * C₁.card)
    (r : ℕ)
    (hno_ear : ∀ t < r, edgeCutBetween G ((iterBall G C₁ C₂ t) \ C₁) C₂ = 0)
    (hhalf : ∀ t < r, 2 * (iterBall G C₁ C₂ t).card ≤ Fintype.card V) :
    (9 * c_den + c_num) ^ r * C₁.card ≤ (9 * c_den) ^ r * (iterBall G C₁ C₂ r).card := by
  have hsub_C₁ : ∀ t, C₁ ⊆ iterBall G C₁ C₂ t := by
    intro t
    induction t with
    | zero => exact Subset.refl _
    | succ k ih => exact Subset.trans ih Finset.subset_union_left
  have hdisj_t : ∀ t, Disjoint (iterBall G C₁ C₂ t) C₂ := by
    intro t
    induction t with
    | zero => exact hdisj
    | succ k ih =>
      simp only [iterBall, stepBall, Finset.disjoint_union_left]
      refine ⟨ih, Finset.disjoint_left.mpr fun v hv => (Finset.mem_filter.mp hv).2.1⟩
  induction r with
  | zero => simp [iterBall]
  | succ k ih =>
    have ihk := ih (fun t ht => hno_ear t (by omega)) (fun t ht => hhalf t (by omega))
    let Bk := iterBall G C₁ C₂ k
    have hstep := cubic_expander_chordless_cycle_arc_growth G hreg c_num c_den hexp
      C₁ C₂ Bk (hsub_C₁ k) (hdisj_t k) hchordless (hno_ear k (by omega)) (hhalf k (by omega))
    have hcard_Bk : C₁.card ≤ Bk.card := Finset.card_le_card (hsub_C₁ k)
    have hseed_k : 3 * c_den ≤ c_num * Bk.card :=
      le_trans hseed (Nat.mul_le_mul_left c_num hcard_Bk)
    have hcard_succ : (iterBall G C₁ C₂ (k + 1)).card = Bk.card + (stepBall G C₂ Bk \ Bk).card := by
      simp only [iterBall]
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      congr 1
      exact (Finset.union_sdiff_of_subset Finset.subset_union_left).symm
    have hratio_step : (9 * c_den + c_num) * Bk.card ≤ 9 * c_den * (iterBall G C₁ C₂ (k + 1)).card := by
      rw [hcard_succ]
      have h1 : 3 * (c_num * Bk.card) ≤ 3 * (c_den * (2 + 3 * (stepBall G C₂ Bk \ Bk).card)) :=
        Nat.mul_le_mul_left 3 hstep
      have h2 : 2 * (3 * c_den) ≤ 2 * (c_num * Bk.card) := Nat.mul_le_mul_left 2 hseed_k
      nlinarith
    calc (9 * c_den + c_num) ^ (k + 1) * C₁.card
        = (9 * c_den + c_num) * ((9 * c_den + c_num) ^ k * C₁.card) := by ring
      _ ≤ (9 * c_den + c_num) * ((9 * c_den) ^ k * Bk.card) :=
          Nat.mul_le_mul_left _ ihk
      _ = (9 * c_den) ^ k * ((9 * c_den + c_num) * Bk.card) := by ring
      _ ≤ (9 * c_den) ^ k * (9 * c_den * (iterBall G C₁ C₂ (k + 1)).card) :=
          Nat.mul_le_mul_left _ hratio_step
      _ = (9 * c_den) ^ (k + 1) * (iterBall G C₁ C₂ (k + 1)).card := by ring

end E64Wave14Agent3

#print axioms E64Wave14Agent3.cubic_path_internal_third_edge_partition
#print axioms E64Wave14Agent3.cubic_path_cut_le_card_add_two
#print axioms E64Wave14Agent3.path_disjoint_chords_subset_sum_cycles
#print axioms E64Wave14Agent3.even_dyadic_interval_hasPower
#print axioms E64Wave14Agent3.path_disjoint_chords_step2_hasPower
#print axioms E64Wave14Agent3.path_nested_rainbow_distinct_cycles
#print axioms E64Wave14Agent3.path_mobius_ladder_distinct_cycles
#print axioms E64Wave14Agent3.chord_matching_trichotomy
#print axioms E64Wave14Agent3.cubic_expander_chordless_cycle_arc_growth
#print axioms E64Wave14Agent3.cubic_expander_chordless_cycle_ear_bound
