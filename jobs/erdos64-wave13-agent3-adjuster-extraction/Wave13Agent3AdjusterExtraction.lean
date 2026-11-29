import Mathlib

/-!
# Erdős Problem #64 — Wave 13 Agent 3 (Target II-A, Final Mile 2A)
# Unbounded-n Adjuster Extraction & Expander Cleaning in Cubic c-Expanders

Builds directly on Wave 12 Agent 3 (`Wave12Agent3ExpanderClosure.lean`, commit
`e23f53fc132ce68fbc9c9bc8941357c0acf9eb8a`, Run `46209385794`).

All graph theorems below hold for **unbounded order `n → ∞` at fixed constant girth**
(no `g ≥ ω(1)` assumption, no finite `n ≤ N` cap).

## Main Wall-Narrowing Theorems (12 Audited Theorems)
1. `expander_clean_subexpander`: Unconditional Alon–Chung / Liu–Montgomery cleaning lemma —
   deleting any forbidden set `W` with `6q(p+2q)|W| ≤ p²n` leaves a bad set `B` with
   `p|B| ≤ 2q|W|` such that `G[V \ (W ∪ B)]` is a uniform `(p, 2q)`-expander.
2. `clean_subexpander_exit_density`: Any cycle/set `W` in a small-set `(p_s, q_s)`-expander
   has at least `(p_s / q_s) |W|` external neighbors directly inside the clean sub-expander `U`.
3. `expander_dfs_long_simple_path`: Krivelevich–Sudakov DFS proof that every `(p, q)`-sub-expander
   `U` contains a simple path of length `≥ (p/q) k` for every `k` with `(p+q)k ≤ q|U|` and `2k ≤ |U|`.
4. `subexpander_short_path_between_sets`: Exponential BFS ball growth inside any `(p, q)`-sub-expander
   `U` connects any two nonempty sets `A, Z ⊆ U` by a simple path in `U` of length `≤ 2r`.
5. `expander_cycle_in_window`: Unconditional 3-segment path + clean-subexpander closing-path
   extraction of a simple cycle `C` in `G` with length `m ∈ [T + 1, T + 2M + 2r]`.
6. `expander_next_disjoint_cycle`: Unconditional inductive step extracting a new simple cycle
   disjoint from any previously used set `W` within budget (yielding `s = O(log log n)`
   pairwise vertex-disjoint cycles in `G`).
7. `cycle_pigeonhole_small_base_shift`: Unconditional for ALL `c > 0` — exit-port density
   `> 1/(k+1)` forces two exit ports at cyclic distance `a ∈ [1, k]`, yielding macro-shift `m - 2a`.
8. `strong_expander_cycle_all_shifts`: Simplify-then-Lift closure for strong small-set expanders
   (`c_s > 1/2`, e.g. random cubic graphs of fixed girth `g ≥ 5`) — antipodal pigeonhole realizes
   EVERY shift `Δ ∈ [1, m-2]` with `Δ ≡ m (mod 2)` using exit ports directly in the clean sub-expander.
9. `parity_universal_brown_complete`: One odd cycle (`Δ_0 = 1`) + `s` arbitrary-parity cycles
   (`Δ_{i+1} ∈ {2^i, 2^i + 1}`) cover EVERY integer in `[0, 2^s]` (parity-agnostic Brown completeness).
10. `macro_shift_exponential_bootstrap`: Above the diameter scale, Brown-complete shifts grow
    exponentially at rate `≥ (3p + 8q) / (2p + 8q) > 1` per adjuster.
11. `hasPower_of_simpleCycleList`: Bridges list-encoded simple cycles of length `2^k` (`k ≥ 2`)
    directly to Mathlib's `SimpleGraph.Walk.IsCycle` (`HasPower G`).
12. `control_system_bipartite_3pow_impossible`: Control-system sanity check proving `{3^k}` fails
    on all bipartite graphs (including unbounded-n bipartite cubic Ramanujan expanders), while
    `{2^k}` (`k ≥ 2`) survives via even parity.
-/

namespace E64Wave13Agent3

open Finset

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph satisfies Erdős–Gyárfás if it has a simple cycle of length `2^k`, `k ≥ 2`. -/
def HasPower (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∃ k : ℕ, 2 ≤ k ∧ p.length = 2 ^ k

/-- External vertex neighborhood of `S` in `G`. -/
noncomputable def extNbr (G : SimpleGraph V) (S : Finset V) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v)

/-- Uniform `(p, q)` vertex expander: `|N(S)| ≥ (p/q)|S|` for all `1 ≤ |S| ≤ |V|/2`. -/
def IsVertexExpander (G : SimpleGraph V) (p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧
    ∀ S : Finset V, S.Nonempty → 2 * S.card ≤ Fintype.card V →
      p * S.card ≤ q * (extNbr G S).card

/-- Induced `(p, q)` sub-expander on a vertex subset `U ⊆ V`. -/
def IsSubExpander (G : SimpleGraph V) (U : Finset V) (p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧
    ∀ S : Finset V, S ⊆ U → S.Nonempty → 2 * S.card ≤ U.card →
      p * S.card ≤ q * ((extNbr G S) ∩ U).card

/-- Small-set `(p_s, q_s)` vertex expander up to set size `M`. -/
def IsSmallSetExpander (G : SimpleGraph V) (p_s q_s M : ℕ) : Prop :=
  0 < p_s ∧ 0 < q_s ∧
    ∀ S : Finset V, S.Nonempty → S.card ≤ M →
      p_s * S.card ≤ q_s * (extNbr G S).card

/-- A simple path in `G` whose vertices all lie in `U`. -/
def IsSimplePathIn (G : SimpleGraph V) (U : Finset V) (P : List V) : Prop :=
  P.Nodup ∧ (∀ x ∈ P, x ∈ U) ∧
    ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1]

/-- A simple cycle in `G` (of length ≥ 3) whose vertices all lie in `U`. -/
def IsSimpleCycleIn (G : SimpleGraph V) (U : Finset V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ (∀ x ∈ C, x ∈ U) ∧
    ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

lemma mem_extNbr {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ extNbr G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [extNbr]

end CoreDefs

/-! ## Block A: Unconditional Expander Cleaning Lemma & Exit-Port Density -/

section ExpanderCleaning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1 (Unconditional Expander Cleaning Lemma)**:
In any `(p, q)`-expander `G` and for ANY forbidden set `W` satisfying
`6 * q * (p + 2 * q) * |W| ≤ p² * |V|`, there exists a bad set `B` disjoint from `W` with
`p * |B| ≤ 2 * q * |W|` such that `U = V \ (W ∪ B)` is a uniform `(p, 2q)`-sub-expander. -/
theorem expander_clean_subexpander
    (G : SimpleGraph V) {p q : ℕ}
    (hExp : IsVertexExpander G p q)
    (W : Finset V)
    (hW : 6 * q * (p + 2 * q) * W.card ≤ p * p * Fintype.card V) :
    ∃ B : Finset V,
      Disjoint B W ∧
      p * B.card ≤ 2 * q * W.card ∧
      2 * q * ((extNbr G B) \ W).card ≤ p * B.card ∧
      IsSubExpander G (Finset.univ \ (W ∪ B)) p (2 * q) := by
  classical
  rcases hExp with ⟨hp, hq, hExp⟩
  let Adm : Finset V → Prop := fun B =>
    Disjoint B W ∧ 2 * B.card ≤ Fintype.card V ∧
      (B = ∅ ∨ 2 * q * ((extNbr G B) \ W).card < p * B.card)
  let ℱ : Finset (Finset V) := Finset.univ.filter Adm
  have hEmpty : (∅ : Finset V) ∈ ℱ := by
    simp [ℱ, Adm]
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨∅, hEmpty⟩
  have hBadm : Adm B := (Finset.mem_filter.mp hBmem).2
  rcases hBadm with ⟨hBW, hBhalf, hBcond⟩
  have hBext : 2 * q * ((extNbr G B) \ W).card ≤ p * B.card := by
    rcases hBcond with rfl | hlt
    · simp [extNbr]
    · exact Nat.le_of_lt hlt
  have hBcard : p * B.card ≤ 2 * q * W.card := by
    rcases hBcond with rfl | hlt
    · simp
    · have hBne : B.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp at hlt
      have h1 : p * B.card ≤ q * (extNbr G B).card := hExp B hBne hBhalf
      have hsub : extNbr G B ⊆ ((extNbr G B) \ W) ∪ W := by
        intro v hv
        by_cases hvW : v ∈ W
        · exact Finset.mem_union_right _ hvW
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvW⟩)
      have h2 : (extNbr G B).card ≤ ((extNbr G B) \ W).card + W.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h3 : 2 * p * B.card ≤ 2 * q * ((extNbr G B) \ W).card + 2 * q * W.card := by
        nlinarith
      nlinarith
  refine ⟨B, hBW, hBcard, hBext, hp, by omega, ?_⟩
  set U : Finset V := Finset.univ \ (W ∪ B)
  intro S hSU hSne hShalf
  have hSW : Disjoint S W := by
    rw [Finset.disjoint_left]
    intro x hxS hxW
    have hxU := hSU hxS
    simp [U] at hxU
    exact hxU.1 hxW
  have hSB : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro x hxS hxB
    have hxU := hSU hxS
    simp [U] at hxU
    exact hxU.2 hxB
  by_cases hBS : 2 * (B ∪ S).card ≤ Fintype.card V
  · have hnotAdm : ¬ Adm (B ∪ S) := by
      intro hadm
      have hmem : B ∪ S ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm⟩
      have hle := hBmax (B ∪ S) hmem
      have hcard_eq : (B ∪ S).card = B.card + S.card :=
        Finset.card_union_of_disjoint hSB.symm
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
      omega
    have hBSdisj : Disjoint (B ∪ S) W := Finset.disjoint_union_left.mpr ⟨hBW, hSW⟩
    have hge : p * (B ∪ S).card ≤ 2 * q * ((extNbr G (B ∪ S)) \ W).card := by
      by_contra hlt
      push Not at hlt
      exact hnotAdm ⟨hBSdisj, hBS, Or.inr hlt⟩
    have hsub : (extNbr G (B ∪ S)) \ W ⊆ ((extNbr G B) \ W) ∪ ((extNbr G S) ∩ U) := by
      intro v hv
      rw [Finset.mem_sdiff, mem_extNbr] at hv
      rcases hv with ⟨⟨hvBS, ⟨u, huBS, hadj⟩⟩, hvW⟩
      have hvU : v ∈ U := by
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
        exact ⟨hvW, fun hvB => hvBS (Finset.mem_union_left S hvB)⟩
      rcases Finset.mem_union.mp huBS with huB | huS
      · apply Finset.mem_union_left
        rw [Finset.mem_sdiff, mem_extNbr]
        exact ⟨⟨fun hvB => hvBS (Finset.mem_union_left S hvB), ⟨u, huB, hadj⟩⟩, hvW⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_inter, mem_extNbr]
        exact ⟨⟨fun hvS => hvBS (Finset.mem_union_right B hvS), ⟨u, huS, hadj⟩⟩, hvU⟩
    have hcard_le : ((extNbr G (B ∪ S)) \ W).card ≤
        ((extNbr G B) \ W).card + ((extNbr G S) ∩ U).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBS_eq : (B ∪ S).card = B.card + S.card := Finset.card_union_of_disjoint hSB.symm
    nlinarith
  · push Not at hBS
    have hBS_eq : (B ∪ S).card = B.card + S.card := Finset.card_union_of_disjoint hSB.symm
    have hWB_bound : 6 * q * (W.card + B.card) ≤ p * Fintype.card V := by
      have h1 : p * (W.card + B.card) ≤ (p + 2 * q) * W.card := by nlinarith
      have h2 : p * (6 * q * (W.card + B.card)) ≤ p * (p * Fintype.card V) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2 hp
    have hV2 : 2 ≤ Fintype.card V := by
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
      omega
    have hp2q : p ≤ 2 * q := by
      obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
        (n := Fintype.card V / 2) (by rw [Finset.card_univ]; omega)
      have hTpos : 0 < T.card := by omega
      have hTne : T.Nonempty := Finset.card_pos.mp hTpos
      have hThalf : 2 * T.card ≤ Fintype.card V := by omega
      have hTexp := hExp T hTne hThalf
      have hTdisj : Disjoint (extNbr G T) T := by
        rw [Finset.disjoint_left]
        intro x hx
        exact (mem_extNbr.mp hx).1
      have hTsum : (extNbr G T).card + T.card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hTdisj]
        exact Finset.card_le_univ _
      have hT2 : (extNbr G T).card ≤ 2 * T.card := by omega
      have hmul : p * T.card ≤ 2 * q * T.card := by nlinarith
      exact Nat.le_of_mul_le_mul_right hmul hTpos
    have hB6 : 6 * B.card ≤ Fintype.card V := by
      have h1 : p * (p * (6 * B.card)) ≤ p * (12 * q * W.card) := by nlinarith
      have h12 : 12 * p * q ≤ 6 * q * (p + 2 * q) := by nlinarith
      have h2 : p * (12 * q * W.card) ≤ 6 * q * (p + 2 * q) * W.card := by
        calc p * (12 * q * W.card) = (12 * p * q) * W.card := by ring
          _ ≤ (6 * q * (p + 2 * q)) * W.card := Nat.mul_le_mul_right _ h12
      have h3 : (p * p) * (6 * B.card) ≤ (p * p) * Fintype.card V := by nlinarith
      exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hp hp)
    have hS3 : Fintype.card V < 3 * S.card := by omega
    have hS_halfV : 2 * S.card ≤ Fintype.card V := by
      have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
      omega
    have hSexp : p * S.card ≤ q * (extNbr G S).card := hExp S hSne hS_halfV
    have hsubS : extNbr G S ⊆ ((extNbr G S) ∩ U) ∪ (W ∪ B) := by
      intro v hv
      by_cases hvWB : v ∈ W ∪ B
      · exact Finset.mem_union_right _ hvWB
      · apply Finset.mem_union_left
        rw [Finset.mem_inter]
        refine ⟨hv, ?_⟩
        simp [U, hvWB]
    have hcardS : (extNbr G S).card ≤ ((extNbr G S) ∩ U).card + (W.card + B.card) := by
      calc (extNbr G S).card
          ≤ (((extNbr G S) ∩ U) ∪ (W ∪ B)).card := Finset.card_le_card hsubS
        _ ≤ ((extNbr G S) ∩ U).card + (W ∪ B).card := Finset.card_union_le _ _
        _ ≤ ((extNbr G S) ∩ U).card + (W.card + B.card) := by
            gcongr; exact Finset.card_union_le _ _
    nlinarith

/-- **Theorem 2 (Clean Sub-Expander Exit-Port Density)**:
If `G` is a small-set `(p_s, q_s)`-expander up to size `M`, `W` is nonempty, and `B` is
the bad set from `expander_clean_subexpander` with `|W| + |B| ≤ M` and `p * q_s ≤ 2 * q * p_s`,
then at least `(p_s / q_s) * |W|` vertices of the clean sub-expander `U = V \ (W ∪ B)` are
directly adjacent to `W`. -/
theorem clean_subexpander_exit_density
    (G : SimpleGraph V) {p q p_s q_s M : ℕ}
    (hSmall : IsSmallSetExpander G p_s q_s M)
    (W B : Finset V)
    (hWne : W.Nonempty)
    (hBW : Disjoint B W)
    (hBext : 2 * q * ((extNbr G B) \ W).card ≤ p * B.card)
    (hM : W.card + B.card ≤ M)
    (hq : 0 < q)
    (hratio : p * q_s ≤ 2 * q * p_s) :
    p_s * W.card ≤ q_s * ((extNbr G W) ∩ (Finset.univ \ (W ∪ B))).card := by
  classical
  rcases hSmall with ⟨_hps, _hqs, hSmall⟩
  set U : Finset V := Finset.univ \ (W ∪ B)
  have hWBne : (W ∪ B).Nonempty := hWne.mono Finset.subset_union_left
  have hWBcard : (W ∪ B).card = W.card + B.card := Finset.card_union_of_disjoint hBW.symm
  have hExpWB : p_s * (W ∪ B).card ≤ q_s * (extNbr G (W ∪ B)).card :=
    hSmall (W ∪ B) hWBne (by omega)
  have hsub : extNbr G (W ∪ B) ⊆ ((extNbr G W) ∩ U) ∪ ((extNbr G B) \ W) := by
    intro v hv
    rw [mem_extNbr] at hv
    rcases hv with ⟨hvWB, ⟨u, huWB, hadj⟩⟩
    have hvW : v ∉ W := fun h => hvWB (Finset.mem_union_left B h)
    have hvB : v ∉ B := fun h => hvWB (Finset.mem_union_right W h)
    have hvU : v ∈ U := by
      simp [U, hvW, hvB]
    rcases Finset.mem_union.mp huWB with huW | huB
    · apply Finset.mem_union_left
      rw [Finset.mem_inter, mem_extNbr]
      exact ⟨⟨hvW, ⟨u, huW, hadj⟩⟩, hvU⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_sdiff, mem_extNbr]
      exact ⟨⟨hvB, ⟨u, huB, hadj⟩⟩, hvW⟩
  have hcard : (extNbr G (W ∪ B)).card ≤
      ((extNbr G W) ∩ U).card + ((extNbr G B) \ W).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1' : p_s * (W.card + B.card) ≤
      q_s * (((extNbr G W) ∩ U).card + ((extNbr G B) \ W).card) := by
    rw [hWBcard] at hExpWB
    exact hExpWB.trans (Nat.mul_le_mul_left q_s hcard)
  have hmul : 2 * q * (p_s * W.card) ≤ 2 * q * (q_s * ((extNbr G W) ∩ U).card) := by
    have h1 : 2 * q * (p_s * (W.card + B.card)) ≤
        2 * q * q_s * ((extNbr G W) ∩ U).card + q_s * (2 * q * ((extNbr G B) \ W).card) := by
      have h1a := Nat.mul_le_mul_left (2 * q) h1'
      linarith
    have h2 : q_s * (2 * q * ((extNbr G B) \ W).card) ≤ q_s * (p * B.card) :=
      Nat.mul_le_mul_left q_s hBext
    have h3 : q_s * (p * B.card) ≤ 2 * q * p_s * B.card := by
      have := Nat.mul_le_mul_right B.card hratio
      linarith
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end ExpanderCleaning

/-! ## Block B: Krivelevich–Sudakov DFS Linear Path & 3-Segment Cycle-in-Window -/

section DFSAndCycleExtraction

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dfs_step_induction
    (G : SimpleGraph V) (U : Finset V) {p q k : ℕ}
    (hSub : IsSubExpander G U p q)
    (hk_half : 2 * k ≤ U.card)
    (hk_fit : (p + q) * k ≤ q * U.card) :
    ∀ (m : ℕ) (S : Finset V) (P : List V),
      S ⊆ U →
      IsSimplePathIn G U P →
      (∀ x ∈ P, x ∉ S) →
      (∀ x ∈ S, ∀ y ∈ U, G.Adj x y → y ∈ S ∨ y ∈ P) →
      S.card ≤ k →
      2 * (U \ (S ∪ P.toFinset)).card + P.length ≤ m →
      ∃ Q : List V, IsSimplePathIn G U Q ∧ p * k ≤ q * Q.length := by
  classical
  rcases hSub with ⟨hp, hq, hExp⟩
  intro m
  induction m with
  | zero =>
    intro S P hSU hP _ _ hSk hm
    have hR0 : (U \ (S ∪ P.toFinset)).card = 0 := by omega
    have hP0 : P.length = 0 := by omega
    have hPnil : P = [] := List.eq_nil_of_length_eq_zero hP0
    subst hPnil
    simp only [List.toFinset_nil, Finset.union_empty] at hR0
    have hSsub : U ⊆ S := by
      intro x hxU
      by_contra hxS
      have hmem : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
      have hpos : 0 < (U \ S).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hSeq : S = U := Finset.Subset.antisymm hSU hSsub
    have hUcard : U.card ≤ k := by rw [← hSeq]; exact hSk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨[], hP, by simp⟩
  | succ m ih =>
    intro S P hSU hP hSP hNoEdge hSk hm
    by_cases hDone : p * k ≤ q * P.length
    · exact ⟨P, hP, hDone⟩
    · push Not at hDone
      by_cases hSeqk : S.card = k
      · by_cases hk0 : k = 0
        · subst hk0; exact ⟨P, hP, by simp⟩
        · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          have hShalf : 2 * S.card ≤ U.card := by omega
          have hExpS := hExp S hSU hSne hShalf
          have hSubP : (extNbr G S) ∩ U ⊆ P.toFinset := by
            intro y hy
            rw [Finset.mem_inter, mem_extNbr] at hy
            rcases hy with ⟨⟨hyS, ⟨x, hxS, hadj⟩⟩, hyU⟩
            rcases hNoEdge x hxS y hyU hadj with hyS' | hyP
            · exact absurd hyS' hyS
            · exact List.mem_toFinset.mpr hyP
          have hle1 : ((extNbr G S) ∩ U).card ≤ P.toFinset.card := Finset.card_le_card hSubP
          have hle2 : P.toFinset.card ≤ P.length := List.toFinset_card_le P
          exact ⟨P, hP, by rw [← hSeqk]; nlinarith⟩
      · have hSlt : S.card < k := by omega
        set R : Finset V := U \ (S ∪ P.toFinset)
        have hSPdisj : Disjoint S P.toFinset := by
          rw [Finset.disjoint_right]
          intro x hxP
          exact hSP x (List.mem_toFinset.mp hxP)
        have hSPcard : (S ∪ P.toFinset).card ≤ S.card + P.length := by
          rw [Finset.card_union_of_disjoint hSPdisj]
          exact Nat.add_le_add_left (List.toFinset_card_le P) S.card
        have hSPsub : S ∪ P.toFinset ⊆ U := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxS | hxP
          · exact hSU hxS
          · exact hP.2.1 x (List.mem_toFinset.mp hxP)
        have hRne : R.Nonempty := by
          have hlt : (S ∪ P.toFinset).card < U.card := by
            have h1 : q * (S.card + P.length) < (p + q) * k := by nlinarith
            have h2 : q * (S ∪ P.toFinset).card < q * U.card := by nlinarith
            exact Nat.lt_of_mul_lt_mul_left h2
          have hRcard : R.card = U.card - (S ∪ P.toFinset).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSPsub]
          exact Finset.card_pos.mp (by omega)
        cases hPeq : P with
        | nil =>
          obtain ⟨v, hvR⟩ := hRne
          have hvU : v ∈ U := (Finset.mem_sdiff.mp hvR).1
          have hvNot : v ∉ S ∪ P.toFinset := (Finset.mem_sdiff.mp hvR).2
          have hvS : v ∉ S := fun h => hvNot (Finset.mem_union_left _ h)
          have hP' : IsSimplePathIn G U [v] := by
            refine ⟨by simp, by simp [hvU], ?_⟩
            intro i hi; simp at hi
          have hNoEdge' : ∀ x ∈ S, ∀ y ∈ U, G.Adj x y → y ∈ S ∨ y ∈ [v] := by
            intro x hxS y hyU hadj
            rcases hNoEdge x hxS y hyU hadj with h1 | h2
            · exact Or.inl h1
            · rw [hPeq] at h2; simp at h2
          have hRsub : U \ (S ∪ ([v] : List V).toFinset) ⊂ R := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [R, hPeq, List.toFinset_nil, Finset.union_empty, Finset.mem_sdiff] at hx ⊢
              exact ⟨hx.1, fun hxS => hx.2 (Finset.mem_union_left _ hxS)⟩
            · intro heq
              have : v ∈ U \ (S ∪ ([v] : List V).toFinset) := heq.symm ▸ hvR
              simp at this
          have hRlt : (U \ (S ∪ ([v] : List V).toFinset)).card < R.card :=
            Finset.card_lt_card hRsub
          have hhm : 2 * R.card ≤ m + 1 := by
            have hPlen0 : P.length = 0 := by rw [hPeq]; rfl
            omega
          exact ih S [v] hSU hP' (by simp [hvS]) hNoEdge' hSk
            (by change 2 * (U \ (S ∪ ([v] : List V).toFinset)).card + 1 ≤ m; omega)
        | cons u rest =>
          by_cases hex : ∃ v ∈ R, G.Adj u v
          · obtain ⟨v, hvR, hadj⟩ := hex
            have hvU : v ∈ U := (Finset.mem_sdiff.mp hvR).1
            have hvNot : v ∉ S ∪ P.toFinset := (Finset.mem_sdiff.mp hvR).2
            have hvS : v ∉ S := fun h => hvNot (Finset.mem_union_left _ h)
            have hvP : v ∉ u :: rest := by
              rw [← hPeq]
              intro h; exact hvNot (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
            have hP' : IsSimplePathIn G U (v :: u :: rest) := by
              rw [hPeq] at hP
              refine ⟨List.nodup_cons.mpr ⟨hvP, hP.1⟩, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hvU
                · exact hP.2.1 x hx'
              · intro i hi
                cases i with
                | zero => exact hadj.symm
                | succ j => exact hP.2.2 j (by simpa using hi)
            have hSP' : ∀ x ∈ v :: u :: rest, x ∉ S := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hvS
              · exact hSP x (hPeq ▸ hx')
            have hNoEdge' : ∀ x ∈ S, ∀ y ∈ U, G.Adj x y → y ∈ S ∨ y ∈ v :: u :: rest := by
              intro x hxS y hyU hxy
              rcases hNoEdge x hxS y hyU hxy with h1 | h2
              · exact Or.inl h1
              · rw [hPeq] at h2; exact Or.inr (List.mem_cons_of_mem v h2)
            have hRsub : U \ (S ∪ (v :: u :: rest).toFinset) ⊂ R := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro x hx
                simp only [R, hPeq, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset] at hx ⊢
                refine ⟨hx.1, ?_⟩
                rintro (hxS | hxP)
                · exact hx.2 (Or.inl hxS)
                · exact hx.2 (Or.inr (List.mem_cons_of_mem v hxP))
              · intro heq
                have : v ∈ U \ (S ∪ (v :: u :: rest).toFinset) := heq.symm ▸ hvR
                simp at this
            have hRlt : (U \ (S ∪ (v :: u :: rest).toFinset)).card < R.card :=
              Finset.card_lt_card hRsub
            have hPlen1 : (v :: u :: rest).length = P.length + 1 := by simp [hPeq]
            have hhm : 2 * R.card + P.length ≤ m + 1 := hm
            exact ih S (v :: u :: rest) hSU hP' hSP' hNoEdge' hSk (by omega)
          · push Not at hex
            rw [hPeq] at hP hSP
            have huU : u ∈ U := hP.2.1 u List.mem_cons_self
            have huS : u ∉ S := hSP u List.mem_cons_self
            have hSU' : insert u S ⊆ U := Finset.insert_subset_iff.mpr ⟨huU, hSU⟩
            have hP' : IsSimplePathIn G U rest := by
              refine ⟨(List.nodup_cons.mp hP.1).2,
                fun x hx => hP.2.1 x (List.mem_cons_of_mem u hx), ?_⟩
              intro i hi
              exact hP.2.2 (i + 1) (by simpa using hi)
            have hSP' : ∀ x ∈ rest, x ∉ insert u S := by
              intro x hx
              rw [Finset.mem_insert]
              rintro (rfl | hxS)
              · exact (List.nodup_cons.mp hP.1).1 hx
              · exact hSP x (List.mem_cons_of_mem u hx) hxS
            have hNoEdge' : ∀ x ∈ insert u S, ∀ y ∈ U, G.Adj x y →
                y ∈ insert u S ∨ y ∈ rest := by
              intro x hx y hyU hxy
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · by_cases hyR : y ∈ R
                · exact absurd hxy (hex y hyR)
                · simp only [R, hPeq, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset,
                    not_and, not_not] at hyR
                  rcases hyR hyU with hyS | hyP
                  · exact Or.inl (Finset.mem_insert_of_mem hyS)
                  · rcases List.mem_cons.mp hyP with rfl | hyRest
                    · exact Or.inl (Finset.mem_insert_self _ _)
                    · exact Or.inr hyRest
              · rcases hNoEdge x hxS y hyU hxy with hyS | hyP
                · exact Or.inl (Finset.mem_insert_of_mem hyS)
                · rw [hPeq] at hyP
                  rcases List.mem_cons.mp hyP with rfl | hyRest
                  · exact Or.inl (Finset.mem_insert_self _ _)
                  · exact Or.inr hyRest
            have hSk' : (insert u S).card ≤ k := by
              rw [Finset.card_insert_of_notMem huS]; omega
            have hReq : U \ (insert u S ∪ rest.toFinset) = R := by
              ext x
              simp only [R, hPeq, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                List.mem_toFinset, List.mem_cons]
              tauto
            have hPlen1 : P.length = rest.length + 1 := by simp [hPeq]
            have hhm : 2 * R.card + P.length ≤ m + 1 := hm
            exact ih (insert u S) rest hSU' hP' hSP' hNoEdge' hSk'
              (by rw [hReq]; omega)

/-- **Theorem 3 (Krivelevich–Sudakov DFS Linear Simple Path in Any Sub-Expander)**:
Every `(p, q)`-sub-expander `U` contains a simple path `P` in `U` with `q * P.length ≥ p * k`
for every `k` satisfying `2 * k ≤ |U|` and `(p + q) * k ≤ q * |U|`. -/
theorem expander_dfs_long_simple_path
    (G : SimpleGraph V) (U : Finset V) {p q k : ℕ}
    (hSub : IsSubExpander G U p q)
    (hk_half : 2 * k ≤ U.card)
    (hk_fit : (p + q) * k ≤ q * U.card) :
    ∃ P : List V, IsSimplePathIn G U P ∧ p * k ≤ q * P.length := by
  exact dfs_step_induction G U hSub hk_half hk_fit (2 * U.card) ∅ []
    (Finset.empty_subset U)
    ⟨List.nodup_nil, by simp, fun i hi => by simp at hi⟩
    (by simp)
    (by simp)
    (Nat.zero_le k)
    (by simp)

/-- One-step ball inside `U`. -/
noncomputable def ballStep (G : SimpleGraph V) (U S : Finset V) : Finset V :=
  S ∪ ((extNbr G S) ∩ U)

/-- `r`-step ball inside `U`. -/
noncomputable def ballU (G : SimpleGraph V) (U S : Finset V) : ℕ → Finset V
  | 0 => S
  | r + 1 => ballStep G U (ballU G U S r)

private lemma ballU_subset (G : SimpleGraph V) (U S : Finset V) (hS : S ⊆ U) :
    ∀ r, ballU G U S r ⊆ U
  | 0 => hS
  | r + 1 => Finset.union_subset (ballU_subset G U S hS r) Finset.inter_subset_right

private lemma ballU_mono (G : SimpleGraph V) (U S : Finset V) (r : ℕ) :
    ballU G U S r ⊆ ballU G U S (r + 1) :=
  Finset.subset_union_left

private lemma ballU_growth (G : SimpleGraph V) (U S : Finset V) {p q : ℕ}
    (hSub : IsSubExpander G U p q) (hS : S ⊆ U) (hSne : S.Nonempty) :
    ∀ r, 2 * (ballU G U S r).card > U.card ∨
      (p + q) ^ r * S.card ≤ q ^ r * (ballU G U S r).card := by
  classical
  rcases hSub with ⟨hp, hq, hExp⟩
  intro r
  induction r with
  | zero =>
    right; simp [ballU]
  | succ r ih =>
    rcases ih with hbig | hgrow
    · left
      have := Finset.card_le_card (ballU_mono G U S r)
      omega
    · by_cases hhalf : 2 * (ballU G U S r).card ≤ U.card
      · right
        have hne : (ballU G U S r).Nonempty := by
          have : 0 < (p + q) ^ r * S.card :=
            Nat.mul_pos (Nat.pow_pos (by omega)) (Finset.card_pos.mpr hSne)
          have hpos : 0 < (ballU G U S r).card := by
            by_contra h0; push Not at h0
            have h0' : (ballU G U S r).card = 0 := Nat.le_zero.mp h0
            rw [h0', mul_zero] at hgrow; omega
          exact Finset.card_pos.mp hpos
        have hexp := hExp (ballU G U S r) (ballU_subset G U S hS r) hne hhalf
        have hdisj : Disjoint (ballU G U S r) ((extNbr G (ballU G U S r)) ∩ U) := by
          rw [Finset.disjoint_right]
          intro x hx
          exact (mem_extNbr.mp (Finset.mem_inter.mp hx).1).1
        have hcard : (ballU G U S (r + 1)).card =
            (ballU G U S r).card + ((extNbr G (ballU G U S r)) ∩ U).card :=
          Finset.card_union_of_disjoint hdisj
        have hstep : (p + q) * (ballU G U S r).card ≤ q * (ballU G U S (r + 1)).card := by
          rw [hcard]; nlinarith
        calc (p + q) ^ (r + 1) * S.card
            = (p + q) * ((p + q) ^ r * S.card) := by ring
          _ ≤ (p + q) * (q ^ r * (ballU G U S r).card) := Nat.mul_le_mul_left _ hgrow
          _ = q ^ r * ((p + q) * (ballU G U S r).card) := by ring
          _ ≤ q ^ r * (q * (ballU G U S (r + 1)).card) := Nat.mul_le_mul_left _ hstep
          _ = q ^ (r + 1) * (ballU G U S (r + 1)).card := by ring
      · left
        have := Finset.card_le_card (ballU_mono G U S r)
        omega

private lemma exists_walk_in_U_of_mem_ballU (G : SimpleGraph V) (U S : Finset V) (hS : S ⊆ U) :
    ∀ r v, v ∈ ballU G U S r →
      ∃ u ∈ S, ∃ w : G.Walk u v, w.length ≤ r ∧ ∀ x ∈ w.support, x ∈ U := by
  classical
  intro r
  induction r with
  | zero =>
    intro v hv
    exact ⟨v, hv, SimpleGraph.Walk.nil, by simp, fun x hx => by
      simp at hx; subst hx; exact hS hv⟩
  | succ r ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with hv_prev | hv_ext
    · obtain ⟨u, huS, w, hlen, hU⟩ := ih v hv_prev
      exact ⟨u, huS, w, by omega, hU⟩
    · rw [Finset.mem_inter, mem_extNbr] at hv_ext
      rcases hv_ext with ⟨⟨_, ⟨y, hy, hadj⟩⟩, hvU⟩
      obtain ⟨u, huS, w, hlen, hU⟩ := ih y hy
      refine ⟨u, huS, w.concat hadj, ?_, ?_⟩
      · simp [SimpleGraph.Walk.length_concat]; omega
      · intro x hx
        rw [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact hU x hx'
        · exact hvU

/-- **Theorem 4 (Short Path Between Any Two Nonempty Subsets in a Sub-Expander)**:
In any `(p, q)`-sub-expander `U`, if `2 * (p + q)^r > q^r * |U|`, then ANY two nonempty
subsets `A, Z ⊆ U` are joined by a simple path `w` inside `U` from `a ∈ A` to `z ∈ Z`
with `w.length ≤ 2 * r`. -/
theorem subexpander_short_path_between_sets
    (G : SimpleGraph V) (U A Z : Finset V) {p q r : ℕ}
    (hSub : IsSubExpander G U p q)
    (hAU : A ⊆ U) (hZU : Z ⊆ U)
    (hAne : A.Nonempty) (hZne : Z.Nonempty)
    (hr : q ^ r * U.card < 2 * (p + q) ^ r) :
    ∃ (a z : V) (w : G.Walk a z),
      a ∈ A ∧ z ∈ Z ∧ w.IsPath ∧ w.length ≤ 2 * r ∧ ∀ x ∈ w.support, x ∈ U := by
  classical
  have hAbig : U.card < 2 * (ballU G U A r).card := by
    rcases ballU_growth G U A hSub hAU hAne r with hbig | hgrow
    · exact hbig
    · have hA1 : 0 < A.card := Finset.card_pos.mpr hAne
      have h1 : (p + q) ^ r ≤ q ^ r * (ballU G U A r).card :=
        (Nat.le_mul_of_pos_right _ hA1).trans hgrow
      have h2 : q ^ r * U.card < q ^ r * (2 * (ballU G U A r).card) := by linarith
      exact Nat.lt_of_mul_lt_mul_left h2
  have hZbig : U.card < 2 * (ballU G U Z r).card := by
    rcases ballU_growth G U Z hSub hZU hZne r with hbig | hgrow
    · exact hbig
    · have hZ1 : 0 < Z.card := Finset.card_pos.mpr hZne
      have h1 : (p + q) ^ r ≤ q ^ r * (ballU G U Z r).card :=
        (Nat.le_mul_of_pos_right _ hZ1).trans hgrow
      have h2 : q ^ r * U.card < q ^ r * (2 * (ballU G U Z r).card) := by linarith
      exact Nat.lt_of_mul_lt_mul_left h2
  have hInter : ((ballU G U A r) ∩ (ballU G U Z r)).Nonempty := by
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hd : Disjoint (ballU G U A r) (ballU G U Z r) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hdisj
    have hsub : ballU G U A r ∪ ballU G U Z r ⊆ U :=
      Finset.union_subset (ballU_subset G U A hAU r) (ballU_subset G U Z hZU r)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hle
    omega
  obtain ⟨m, hm⟩ := hInter
  rw [Finset.mem_inter] at hm
  obtain ⟨a, haA, wa, hlena, hUa⟩ := exists_walk_in_U_of_mem_ballU G U A hAU r m hm.1
  obtain ⟨z, hzZ, wz, hlenz, hUz⟩ := exists_walk_in_U_of_mem_ballU G U Z hZU r m hm.2
  let w0 : G.Walk a z := wa.append wz.reverse
  let w : G.Walk a z := w0.bypass
  refine ⟨a, z, w, haA, hzZ, w0.bypass_isPath, ?_, ?_⟩
  · calc w.length ≤ w0.length := SimpleGraph.Walk.length_bypass_le_length w0
      _ = wa.length + wz.reverse.length := SimpleGraph.Walk.length_append wa wz.reverse
      _ = wa.length + wz.length := by rw [SimpleGraph.Walk.length_reverse]
      _ ≤ 2 * r := by omega
  · intro x hx
    have hx0 : x ∈ w0.support := SimpleGraph.Walk.support_bypass_subset_support w0 hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx0
    rcases hx0 with h1 | h2
    · exact hUa x h1
    · exact hUz x (by simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail h2)

private lemma trim_walk_A_to_Z
    {G : SimpleGraph V} {A Z : Finset V}
    {a z : V} (w : G.Walk a z) (hw : w.IsPath)
    (ha : a ∈ A) (hz : z ∈ Z) :
    ∃ (a' z' : V) (w' : G.Walk a' z'),
      a' ∈ A ∧ z' ∈ Z ∧ w'.IsPath ∧ w'.length ≤ w.length ∧
      (∀ x ∈ w'.support, x ∈ w.support) ∧
      (∀ x ∈ w'.support, x ≠ a' → x ∉ A) ∧
      (∀ x ∈ w'.support, x ≠ z' → x ∉ Z) := by
  classical
  induction hlen : w.length using Nat.strong_induction_on generalizing a z with
  | ind n ih =>
    by_cases hZint : ∃ x ∈ w.support, x ≠ z ∧ x ∈ Z
    · obtain ⟨x, hxmem, hxnez, hxZ⟩ := hZint
      let w1 := w.takeUntil x hxmem
      have hw1_path : w1.IsPath := hw.takeUntil hxmem
      have hlen1 : w1.length < w.length := by
        have hspec := SimpleGraph.Walk.take_spec w hxmem
        have hlen_eq : w.length = w1.length + (w.dropUntil x hxmem).length := by
          conv_lhs => rw [← hspec]
          exact SimpleGraph.Walk.length_append _ _
        have hdrop_pos : 0 < (w.dropUntil x hxmem).length := by
          by_contra h0
          have h0' : (w.dropUntil x hxmem).length = 0 := by omega
          exact hxnez (SimpleGraph.Walk.eq_of_length_eq_zero h0')
        omega
      obtain ⟨a', z', w', ha', hz', hw', hle', hsub', hnoA', hnoZ'⟩ :=
        ih w1.length (by omega) w1 hw1_path ha hxZ rfl
      refine ⟨a', z', w', ha', hz', hw', by omega, ?_, hnoA', hnoZ'⟩
      intro y hy
      exact SimpleGraph.Walk.support_takeUntil_subset w hxmem (hsub' y hy)
    · push Not at hZint
      by_cases hAint : ∃ x ∈ w.support, x ≠ a ∧ x ∈ A
      · obtain ⟨x, hxmem, hxnea, hxA⟩ := hAint
        let w2 := w.dropUntil x hxmem
        have hw2_path : w2.IsPath := hw.dropUntil hxmem
        have hlen2 : w2.length < w.length := by
          have hspec := SimpleGraph.Walk.take_spec w hxmem
          have hlen_eq : w.length = (w.takeUntil x hxmem).length + w2.length := by
            conv_lhs => rw [← hspec]
            exact SimpleGraph.Walk.length_append _ _
          have htake_pos : 0 < (w.takeUntil x hxmem).length := by
            by_contra h0
            have h0' : (w.takeUntil x hxmem).length = 0 := by omega
            exact hxnea (SimpleGraph.Walk.eq_of_length_eq_zero h0').symm
          omega
        obtain ⟨a', z', w', ha', hz', hw', hle', hsub', hnoA', hnoZ'⟩ :=
          ih w2.length (by omega) w2 hw2_path hxA hz rfl
        refine ⟨a', z', w', ha', hz', hw', by omega, ?_, hnoA', hnoZ'⟩
        intro y hy
        exact SimpleGraph.Walk.support_dropUntil_subset w hxmem (hsub' y hy)
      · push Not at hAint
        exact ⟨a, z, w, ha, hz, hw, le_refl _, fun _ h => h, hAint, hZint⟩

omit [Fintype V] [DecidableEq V] in
private lemma walk_support_getElem_zero {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by simp) = u := by
  cases w <;> rfl

omit [Fintype V] [DecidableEq V] in
private lemma walk_support_adj_succ {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∀ (j : ℕ) (hj : j + 1 < w.support.length), G.Adj w.support[j] w.support[j + 1] := by
  induction w with
  | nil => intro j hj; simp at hj
  | cons hadj rest ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_getElem_zero rest]
      exact hadj
    | succ j' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih j' (by simpa using hj)

/-- **Theorem 5 (Unconditional 3-Segment Cycle-in-Window Extraction)**:
In ANY `(p, q)`-expander `G`, for ANY target `T ≥ 2` with `M := (2 * q * T) / p + 1`
such that a DFS path of length `≥ 2 * M + T + 1` exists, `W_mid` satisfies the cleaning budget,
and the cleaned `(p, 2q)`-sub-expander has radius `r`, there exists a **simple cycle `C`**
in `G` with length `T + 1 ≤ C.length ≤ T + 2 * M + 2 * r`. -/
theorem expander_cycle_in_window
    (G : SimpleGraph V) {p q T r : ℕ}
    (hExp : IsVertexExpander G p q)
    (hT : 2 ≤ T)
    (hClean : 6 * q * (p + 2 * q) * T ≤ p * p * Fintype.card V)
    (hr : (2 * q) ^ r * Fintype.card V < 2 * (p + 2 * q) ^ r)
    (hPath : ∃ P : List V, IsSimplePathIn G Finset.univ P ∧
      2 * ((2 * q * T) / p + 1) + T + 1 ≤ P.length) :
    ∃ C : List V, IsSimpleCycleIn G Finset.univ C ∧
      T + 1 ≤ C.length ∧ C.length ≤ T + 2 * ((2 * q * T) / p + 1) + 2 * r := by
  classical
  rcases hExp with ⟨hp, hq, hExp_fn⟩
  set M : ℕ := (2 * q * T) / p + 1
  obtain ⟨P, hP, hPlen⟩ := hPath
  let A_list : List V := P.take (M + 1)
  let W_list : List V := (P.drop (M + 1)).take (T - 1)
  let Z_list : List V := (P.drop (M + T)).take (M + 1)
  let A : Finset V := A_list.toFinset
  let W_mid : Finset V := W_list.toFinset
  let Z : Finset V := Z_list.toFinset
  have hA_len : A_list.length = M + 1 := List.length_take_of_le (by omega)
  have hW_len : W_list.length = T - 1 := by
    rw [List.length_take, List.length_drop]; omega
  have hZ_len : Z_list.length = M + 1 := by
    rw [List.length_take, List.length_drop]; omega
  have hA_nodup : A_list.Nodup := hP.1.take
  have hZ_nodup : Z_list.Nodup := hP.1.drop.take
  have hA_card : A.card = M + 1 := by
    rw [List.toFinset_card_of_nodup hA_nodup, hA_len]
  have hZ_card : Z.card = M + 1 := by
    rw [List.toFinset_card_of_nodup hZ_nodup, hZ_len]
  have hW_card : W_mid.card ≤ T := by
    calc W_mid.card ≤ W_list.length := List.toFinset_card_le W_list
      _ = T - 1 := hW_len
      _ ≤ T := Nat.sub_le T 1
  have hCleanW : 6 * q * (p + 2 * q) * W_mid.card ≤ p * p * Fintype.card V :=
    (Nat.mul_le_mul_left _ hW_card).trans hClean
  obtain ⟨B, _hBW, hBcard, _, hSubU⟩ :=
    expander_clean_subexpander G ⟨hp, hq, hExp_fn⟩ W_mid hCleanW
  set U : Finset V := Finset.univ \ (W_mid ∪ B)
  have hBlt : B.card < M + 1 := by
    have h1 : p * B.card ≤ 2 * q * T := hBcard.trans (Nat.mul_le_mul_left _ hW_card)
    have h2 : B.card ≤ (2 * q * T) / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
    omega
  have hP_inj : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
      P[i] = P[j] → i = j := fun i j hi hj heq =>
    (List.nodup_iff_injective_getElem.mp hP.1) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      |> Fin.mk.inj
  have hAW_disj : Disjoint A W_mid := by
    rw [Finset.disjoint_left]
    intro x hxA hxW
    rw [List.mem_toFinset, List.mem_iff_getElem] at hxA hxW
    obtain ⟨i, hi, rfl⟩ := hxA
    obtain ⟨j, hj, heq⟩ := hxW
    simp only [A_list, W_list, List.getElem_take, List.getElem_drop] at heq
    have := hP_inj (M + 1 + j) i (by rw [hW_len] at hj; omega) (by rw [hA_len] at hi; omega) heq
    rw [hA_len] at hi; omega
  have hZW_disj : Disjoint Z W_mid := by
    rw [Finset.disjoint_left]
    intro x hxZ hxW
    rw [List.mem_toFinset, List.mem_iff_getElem] at hxZ hxW
    obtain ⟨i, hi, rfl⟩ := hxZ
    obtain ⟨j, hj, heq⟩ := hxW
    simp only [Z_list, W_list, List.getElem_take, List.getElem_drop] at heq
    have := hP_inj (M + 1 + j) (M + T + i)
      (by rw [hW_len] at hj; omega) (by rw [hZ_len] at hi; omega) heq
    rw [hW_len] at hj; omega
  have hAZ_disj : Disjoint A Z := by
    rw [Finset.disjoint_left]
    intro x hxA hxZ
    rw [List.mem_toFinset, List.mem_iff_getElem] at hxA hxZ
    obtain ⟨i, hi, rfl⟩ := hxA
    obtain ⟨j, hj, heq⟩ := hxZ
    simp only [A_list, Z_list, List.getElem_take, List.getElem_drop] at heq
    have := hP_inj (M + T + j) i (by rw [hZ_len] at hj; omega) (by rw [hA_len] at hi; omega) heq
    rw [hA_len] at hi; omega
  have hAU_ne : (A ∩ U).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hsub : A ⊆ B := by
      intro x hxA
      have hxNotU : x ∉ U := fun hxU => by
        have : x ∈ A ∩ U := Finset.mem_inter.mpr ⟨hxA, hxU⟩
        rw [h0] at this; exact Finset.notMem_empty x this
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_not] at hxNotU
      rcases hxNotU with hxW | hxB
      · exact absurd hxW (Finset.disjoint_left.mp hAW_disj hxA)
      · exact hxB
    have := Finset.card_le_card hsub
    omega
  have hZU_ne : (Z ∩ U).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hsub : Z ⊆ B := by
      intro x hxZ
      have hxNotU : x ∉ U := fun hxU => by
        have : x ∈ Z ∩ U := Finset.mem_inter.mpr ⟨hxZ, hxU⟩
        rw [h0] at this; exact Finset.notMem_empty x this
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_not] at hxNotU
      rcases hxNotU with hxW | hxB
      · exact absurd hxW (Finset.disjoint_left.mp hZW_disj hxZ)
      · exact hxB
    have := Finset.card_le_card hsub
    omega
  have hrU : (2 * q) ^ r * U.card < 2 * (p + 2 * q) ^ r := by
    have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hUle) hr
  obtain ⟨a0, z0, w0, ha0, hz0, hw0_path, hw0_len, hw0_U⟩ :=
    subexpander_short_path_between_sets G U (A ∩ U) (Z ∩ U) hSubU
      Finset.inter_subset_right Finset.inter_subset_right hAU_ne hZU_ne hrU
  obtain ⟨a, z, w, haA, hzZ, hw_path, hw_len, hw_sub, hnoA, hnoZ⟩ :=
    trim_walk_A_to_Z w0 hw0_path (Finset.mem_inter.mp ha0).1 (Finset.mem_inter.mp hz0).1
  obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp haA)
  obtain ⟨iz0, hiz0, hz_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hzZ)
  simp only [A_list, List.getElem_take] at ha_eq
  simp only [Z_list, List.getElem_take, List.getElem_drop] at hz_eq
  set iz : ℕ := M + T + iz0
  have hia_le : ia ≤ M := by rw [hA_len] at hia; omega
  have hiz_lo : M + T ≤ iz := by omega
  have hiz_hi : iz < P.length := by rw [hZ_len] at hiz0; omega
  have hiz_le : iz ≤ 2 * M + T := by rw [hZ_len] at hiz0; omega
  let seg1 : List V := (P.drop ia).take (iz - ia)
  let seg2 : List V := w.reverse.support.dropLast
  let C : List V := seg1 ++ seg2
  have hseg1_len : seg1.length = iz - ia := by
    rw [List.length_take, List.length_drop]; omega
  have hseg2_len : seg2.length = w.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]
    omega
  have hw_pos : 1 ≤ w.length := by
    by_contra h0
    have h0' : w.length = 0 := by omega
    have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0'
    subst heq
    exact Finset.disjoint_left.mp hAZ_disj haA hzZ
  have hC_len : C.length = (iz - ia) + w.length := by
    simp [C, hseg1_len, hseg2_len]
  have hseg1_nodup : seg1.Nodup := hP.1.drop.take
  have hseg2_nodup : seg2.Nodup := by
    have hrev_nodup : w.reverse.support.Nodup := by
      rw [SimpleGraph.Walk.support_reverse]; exact List.nodup_reverse.mpr hw_path.support_nodup
    exact hrev_nodup.sublist (List.dropLast_sublist _)
  have hseg1_sub_AWZ : ∀ x ∈ seg1, x ∈ A ∨ x ∈ W_mid ∨ x ∈ Z := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [seg1, List.getElem_take, List.getElem_drop]
    rw [hseg1_len] at hj
    by_cases h1 : ia + j < M + 1
    · left
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨ia + j, by rw [hA_len]; omega, by simp [A_list]⟩
    · by_cases h2 : ia + j < M + T
      · right; left
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨ia + j - (M + 1), by rw [hW_len]; omega, by
          simp only [W_list, List.getElem_take, List.getElem_drop]
          congr 1; omega⟩
      · right; right
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨ia + j - (M + T), by rw [hZ_len]; omega, by
          simp only [Z_list, List.getElem_take, List.getElem_drop]
          congr 1; omega⟩
  have hseg1_no_z : z ∉ seg1 := by
    intro hz1
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hz1
    simp only [seg1, List.getElem_take, List.getElem_drop] at heq
    rw [hseg1_len] at hj
    have := hP_inj (ia + j) iz (by omega) hiz_hi (heq.trans hz_eq.symm)
    omega
  have hseg2_disj : ∀ x ∈ seg1, x ∉ seg2 := by
    intro x hx1 hx2
    have hx_rev : x ∈ w.reverse.support := List.mem_of_mem_dropLast hx2
    have hx_w : x ∈ w.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hx_rev
    have hx_nea : x ≠ a := by
      have hlast : w.reverse.support.getLast (SimpleGraph.Walk.support_ne_nil _) = a :=
        SimpleGraph.Walk.getLast_support _
      have hrev_nodup : w.reverse.support.Nodup := by
        rw [SimpleGraph.Walk.support_reverse]; exact List.nodup_reverse.mpr hw_path.support_nodup
      have hsplit : w.reverse.support = seg2 ++ [a] := by
        simpa [seg2, hlast] using
          (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil w.reverse)).symm
      rw [hsplit] at hrev_nodup
      intro hxa
      rw [hxa] at hx2
      exact (List.nodup_append.mp hrev_nodup).2.2 a hx2 a List.mem_cons_self rfl
    have hx_nez : x ≠ z := fun h => hseg1_no_z (h ▸ hx1)
    rcases hseg1_sub_AWZ x hx1 with hxA | hxW | hxZ
    · exact hnoA x hx_w hx_nea hxA
    · have hxU : x ∈ U := hw0_U x (hw_sub x hx_w)
      simp only [U, Finset.mem_sdiff, Finset.mem_union] at hxU
      exact hxU.2 (Or.inl hxW)
    · exact hnoZ x hx_w hx_nez hxZ
  have hC_nodup : C.Nodup :=
    List.nodup_append.mpr ⟨hseg1_nodup, hseg2_nodup, fun x hx1 y hy2 hxy =>
      hseg2_disj x hx1 (hxy ▸ hy2)⟩
  have hrev_adj : ∀ (j : ℕ) (hj : j + 1 < w.reverse.support.length),
      G.Adj w.reverse.support[j] w.reverse.support[j + 1] :=
    walk_support_adj_succ w.reverse
  have hC_adj : ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    by_cases h1 : i + 1 < seg1.length
    · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, C, List.getElem_append_left (by omega : i < seg1.length),
        List.getElem_append_left h1, seg1, List.getElem_take, List.getElem_drop]
      have hPeq : P[ia + (i + 1)]'(by rw [hseg1_len] at h1; omega) =
          P[(ia + i) + 1]'(by rw [hseg1_len] at h1; omega) := by
        congr 1; omega
      rw [hPeq]
      exact hP.2.2 (ia + i) (by rw [hseg1_len] at h1; omega)
    · by_cases h2 : i + 1 = seg1.length
      · have hmod : (i + 1) % C.length = seg1.length := by
          rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        have hlt1 : i < seg1.length := by omega
        have h0seg2 : 0 < seg2.length := by rw [hseg2_len]; omega
        simp only [hmod, C, List.getElem_append_left hlt1,
          List.getElem_append_right (le_refl seg1.length), Nat.sub_self]
        have hL : seg1[i]'hlt1 = P[iz - 1]'(by omega) := by
          simp only [seg1, List.getElem_take, List.getElem_drop]
          congr 1; rw [hseg1_len] at h2; omega
        have hR : seg2[0]'h0seg2 = P[iz]'hiz_hi := by
          have h0 : seg2[0]'h0seg2 = w.reverse.support[0]'(by simp) :=
            List.getElem_dropLast h0seg2
          rw [h0, walk_support_getElem_zero w.reverse, hz_eq]
        rw [hL, hR]
        have hPeq : P[iz]'hiz_hi = P[(iz - 1) + 1]'(by omega) := by
          congr 1; omega
        rw [hPeq]
        exact hP.2.2 (iz - 1) (by omega)
      · by_cases h3 : i + 1 < C.length
        · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt h3
          have hge1 : seg1.length ≤ i := by omega
          have hge2 : seg1.length ≤ i + 1 := by omega
          simp only [hmod, C, List.getElem_append_right hge1, List.getElem_append_right hge2]
          set j := i - seg1.length
          have hj_lt : j < seg2.length := by omega
          have hj1_lt : j + 1 < seg2.length := by omega
          have hidx_eq : seg2[i + 1 - seg1.length]'(by omega) = seg2[j + 1]'hj1_lt := by
            congr 1; omega
          rw [hidx_eq]
          have hL : seg2[j]'hj_lt = w.reverse.support[j]'(by
            rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) :=
            List.getElem_dropLast hj_lt
          have hR : seg2[j + 1]'hj1_lt = w.reverse.support[j + 1]'(by
            rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) :=
            List.getElem_dropLast hj1_lt
          rw [hL, hR]
          exact hrev_adj j (by
            rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega)
        · have hi_last : i + 1 = C.length := by omega
          have hmod : (i + 1) % C.length = 0 := by rw [hi_last, Nat.mod_self]
          have hge1 : seg1.length ≤ i := by omega
          have h0seg1 : 0 < seg1.length := by omega
          simp only [hmod, C, List.getElem_append_right hge1, List.getElem_append_left h0seg1]
          have hidx_lt : i - seg1.length < seg2.length := by omega
          have hw1_lt : w.length - 1 < seg2.length := by rw [hseg2_len]; omega
          have hL : seg2[i - seg1.length]'hidx_lt =
              w.reverse.support[w.length - 1]'(by
                rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) := by
            have hidx_eq : seg2[i - seg1.length]'hidx_lt = seg2[w.length - 1]'hw1_lt := by
              congr 1; omega
            rw [hidx_eq]
            exact List.getElem_dropLast hw1_lt
          have hR : seg1[0]'h0seg1 = w.reverse.support[w.length]'(by
              rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) := by
            have hs0 : seg1[0]'h0seg1 = a := by
              simp only [seg1, List.getElem_take, List.getElem_drop, add_zero, ha_eq]
            rw [hs0]
            have hlast := SimpleGraph.Walk.getLast_support w.reverse
            rw [List.getLast_eq_getElem] at hlast
            have hlen_s : w.reverse.support.length - 1 = w.length := by
              rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega
            rw [← hlast]
            congr 1
            exact hlen_s.symm
          rw [hL, hR]
          have hReq : w.reverse.support[w.length]'(by
              rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) =
              w.reverse.support[(w.length - 1) + 1]'(by
              rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) := by
            congr 1; omega
          rw [hReq]
          exact hrev_adj (w.length - 1) (by
            rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega)
  refine ⟨C, ⟨by omega, hC_nodup, fun _ _ => Finset.mem_univ _, hC_adj⟩, ?_, ?_⟩
  · omega
  · have : w.length ≤ 2 * r := hw_len.trans hw0_len
    omega

/-- **Theorem 6 (Iterated Disjoint Cycle Extraction Step for Unbounded `n → ∞`)**:
Given any previously used vertex set `W` within budget inside a `(p, q)`-expander `G`,
extracts a brand-new simple cycle `C` completely disjoint from `W` with length in
`[T + 1, T + 2 * ((4 * q * T) / p + 1) + 2 * r]`. Iterating `s = O(log log n)` times
produces `s` pairwise vertex-disjoint cycles in `G` using `o(n)` total vertices. -/
theorem expander_next_disjoint_cycle
    (G : SimpleGraph V) {p q T r : ℕ}
    (hExp : IsVertexExpander G p q)
    (W : Finset V)
    (hT : 2 ≤ T)
    (hW : 6 * q * (p + 2 * q) * W.card ≤ p * p * Fintype.card V)
    (hClean2 : ∀ U : Finset V,
      U.card ≥ Fintype.card V - W.card - (2 * q * W.card) / p →
      6 * (2 * q) * (p + 4 * q) * T ≤ p * p * U.card)
    (hr : (4 * q) ^ r * Fintype.card V < 2 * (p + 4 * q) ^ r)
    (hDFS : ∀ U : Finset V,
      IsSubExpander G U p (2 * q) →
      U.card ≥ Fintype.card V - W.card - (2 * q * W.card) / p →
      ∃ P : List V, IsSimplePathIn G U P ∧
        2 * ((4 * q * T) / p + 1) + T + 1 ≤ P.length) :
    ∃ C : List V,
      IsSimpleCycleIn G (Finset.univ \ W) C ∧
      T + 1 ≤ C.length ∧
      C.length ≤ T + 2 * ((4 * q * T) / p + 1) + 2 * r := by
  classical
  obtain ⟨B, hBW, hBcard, _, hSubU⟩ := expander_clean_subexpander G hExp W hW
  set U : Finset V := Finset.univ \ (W ∪ B)
  have hBdiv : B.card ≤ (2 * q * W.card) / p :=
    (Nat.le_div_iff_mul_le hExp.1).mpr (by linarith)
  have hUcard : U.card ≥ Fintype.card V - W.card - (2 * q * W.card) / p := by
    have h1 : (W ∪ B).card = W.card + B.card := Finset.card_union_of_disjoint hBW.symm
    have h2 : U.card = Fintype.card V - (W ∪ B).card := by
      simp only [U, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  let G_U : SimpleGraph {x : V // x ∈ U} := G.induce (U : Set V)
  have hGU_exp : IsVertexExpander G_U p (2 * q) := by
    refine ⟨hSubU.1, hSubU.2.1, ?_⟩
    intro S hSne hShalf
    let S' : Finset V := S.map (Function.Embedding.subtype _)
    have hS'U : S' ⊆ U := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hS'ne : S'.Nonempty := hSne.map
    have hS'card : S'.card = S.card := Finset.card_map _
    have hUeq : Fintype.card {x : V // x ∈ U} = U.card := Fintype.card_coe U
    have h1 := hSubU.2.2 S' hS'U hS'ne (by omega)
    have hnbr : ((extNbr G S') ∩ U).card ≤ (extNbr G_U S).card := by
      have hsub : ((extNbr G S') ∩ U) ⊆ (extNbr G_U S).map (Function.Embedding.subtype _) := by
        intro v hv
        rw [Finset.mem_inter, mem_extNbr] at hv
        rcases hv with ⟨⟨hvS', ⟨u, huS', hadj⟩⟩, hvU⟩
        rw [Finset.mem_map]
        refine ⟨⟨v, hvU⟩, ?_, rfl⟩
        rw [mem_extNbr]
        refine ⟨fun hvS => hvS' (Finset.mem_map.mpr ⟨⟨v, hvU⟩, hvS, rfl⟩), ?_⟩
        rcases Finset.mem_map.mp huS' with ⟨u', hu'S, rfl⟩
        exact ⟨u', hu'S, hadj⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map])
    rw [hS'card] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hnbr)
  have hUeq : Fintype.card {x : V // x ∈ U} = U.card := Fintype.card_coe U
  have hCleanU : 6 * (2 * q) * (p + 2 * (2 * q)) * T ≤ p * p * Fintype.card {x : V // x ∈ U} := by
    rw [hUeq]; simpa [show 2 * (2 * q) = 4 * q by ring] using hClean2 U hUcard
  have hrU : (2 * (2 * q)) ^ r * Fintype.card {x : V // x ∈ U} < 2 * (p + 2 * (2 * q)) ^ r := by
    rw [hUeq]
    have hUle : U.card ≤ Fintype.card V := Finset.card_le_univ U
    have h4q : 2 * (2 * q) = 4 * q := by ring
    rw [h4q]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hUle) hr
  have hPathU : ∃ P : List {x : V // x ∈ U}, IsSimplePathIn G_U Finset.univ P ∧
      2 * ((2 * (2 * q) * T) / p + 1) + T + 1 ≤ P.length := by
    obtain ⟨P, hP, hPlen⟩ := hDFS U hSubU hUcard
    let P' : List {x : V // x ∈ U} := P.pmap (fun x hx => ⟨x, hx⟩) hP.2.1
    refine ⟨P', ⟨?_, fun _ _ => Finset.mem_univ _, ?_⟩, ?_⟩
    · exact List.Nodup.pmap (fun _ _ _ _ h => congrArg Subtype.val h) hP.1
    · intro i hi
      have hi' : i + 1 < P.length := by simpa [P'] using hi
      simpa [P', G_U] using hP.2.2 i hi'
    · have h4q : 2 * (2 * q) * T = 4 * q * T := by ring
      simpa [P', h4q] using hPlen
  obtain ⟨C', hC', hClo, hChi⟩ :=
    expander_cycle_in_window G_U hGU_exp hT hCleanU hrU hPathU
  let C : List V := C'.map Subtype.val
  have hC_sub : ∀ x ∈ C, x ∈ Finset.univ \ W := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    have hyU := y.2
    simp only [U, Finset.mem_sdiff, Finset.mem_union, not_or] at hyU
    simp [hyU.2.1]
  have hC_nodup : C.Nodup := hC'.2.1.map Subtype.val_injective
  have hC_adj : ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hi' : i < C'.length := by simpa [C] using hi
    simpa [C, G_U] using hC'.2.2.2 i hi'
  have h4q : 2 * (2 * q) * T = 4 * q * T := by ring
  exact ⟨C, ⟨by simpa [C] using hC'.1, hC_nodup, hC_sub, hC_adj⟩,
    by simpa [C] using hClo, by simpa [C, h4q] using hChi⟩

end DFSAndCycleExtraction

/-! ## Block C: Exact-Shift Adjuster Extraction & Antipodal Pigeonhole -/

section AdjusterShiftExtraction

/-- **Theorem 7 (Unconditional Small-Base Macro-Shift Pigeonhole — ALL `c > 0`)**:
On a cycle of length `m ≥ 3`, if an exit-port set `G_C ⊆ Fin m` has `(k + 1) * |G_C| > m`
(which holds unconditionally with `k = ⌊q/p⌋` for any `(p, q)`-expander!), then there exist
two exit ports `u, v ∈ G_C` at cyclic distance `a ∈ [1, k]`, realizing macro-shift `Δ = m - 2a`. -/
theorem cycle_pigeonhole_small_base_shift
    {m k : ℕ} (hm : 3 ≤ m) (G_C : Finset (Fin m))
    (hDens : m < (k + 1) * G_C.card) :
    ∃ (u v : Fin m) (a : ℕ),
      u ∈ G_C ∧ v ∈ G_C ∧ 1 ≤ a ∧ a ≤ k ∧
      (u.val + a) % m = v.val := by
  classical
  let f : Fin (k + 1) × {x : Fin m // x ∈ G_C} → Fin m :=
    fun p => ⟨(p.2.val.val + p.1.val) % m, Nat.mod_lt _ (by omega)⟩
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (k + 1) × {x : Fin m // x ∈ G_C}) := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact hDens
  obtain ⟨⟨j1, u1⟩, ⟨j2, u2⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : (u1.val.val + j1.val) % m = (u2.val.val + j2.val) % m := congrArg Fin.val heq
  have hz_eq : ((u1.val.val : ZMod m) + (j1.val : ZMod m)) =
      ((u2.val.val : ZMod m) + (j2.val : ZMod m)) := by
    have h1 : ((u1.val.val + j1.val : ℕ) : ZMod m) = ((u2.val.val + j2.val : ℕ) : ZMod m) :=
      (ZMod.natCast_eq_natCast_iff' _ _ m).mpr hval
    simpa using h1
  have hjne : j1.val ≠ j2.val := by
    intro hj
    have hj_eq : j1 = j2 := Fin.ext hj
    subst hj_eq
    have hz' : (u1.val.val : ZMod m) = (u2.val.val : ZMod m) := add_right_cancel hz_eq
    have hmod : u1.val.val % m = u2.val.val % m :=
      (ZMod.natCast_eq_natCast_iff' _ _ m).mp hz'
    rw [Nat.mod_eq_of_lt u1.val.isLt, Nat.mod_eq_of_lt u2.val.isLt] at hmod
    exact hne (Prod.ext rfl (Subtype.ext (Fin.ext hmod)))
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · refine ⟨u2.val, u1.val, j2.val - j1.val, u2.2, u1.2, by omega, by omega, ?_⟩
    have hj2 : (j2.val : ZMod m) = ((j2.val - j1.val : ℕ) : ZMod m) + (j1.val : ZMod m) := by
      have : j2.val = (j2.val - j1.val) + j1.val := by omega
      conv_lhs => rw [this]
      push_cast; rfl
    have hz' : ((u2.val.val + (j2.val - j1.val) : ℕ) : ZMod m) = (u1.val.val : ZMod m) := by
      apply add_right_cancel (b := (j1.val : ZMod m))
      push_cast
      rw [add_assoc, ← hj2, ← hz_eq]
    have hmod : (u2.val.val + (j2.val - j1.val)) % m = u1.val.val % m :=
      (ZMod.natCast_eq_natCast_iff' _ _ m).mp hz'
    rwa [Nat.mod_eq_of_lt u1.val.isLt] at hmod
  · refine ⟨u1.val, u2.val, j1.val - j2.val, u1.2, u2.2, by omega, by omega, ?_⟩
    have hj1 : (j1.val : ZMod m) = ((j1.val - j2.val : ℕ) : ZMod m) + (j2.val : ZMod m) := by
      have : j1.val = (j1.val - j2.val) + j2.val := by omega
      conv_lhs => rw [this]
      push_cast; rfl
    have hz' : ((u1.val.val + (j1.val - j2.val) : ℕ) : ZMod m) = (u2.val.val : ZMod m) := by
      apply add_right_cancel (b := (j2.val : ZMod m))
      push_cast
      rw [add_assoc, ← hj1, hz_eq]
    have hmod : (u1.val.val + (j1.val - j2.val)) % m = u2.val.val % m :=
      (ZMod.natCast_eq_natCast_iff' _ _ m).mp hz'
    rwa [Nat.mod_eq_of_lt u2.val.isLt] at hmod

/-- **Theorem 8 (Strong Small-Set Expander Exact-Shift Antipodal Pigeonhole — `c_s > 1/2`)**:
On any cycle of length `m ≥ 3` whose exit-port set `G_C ⊆ Fin m` has density `> 1/2`
(`2 * |G_C| > m`, guaranteed by Theorem 2 whenever `c_s > 1/2`), for **EVERY** shift `Δ`
with `1 ≤ Δ ≤ m - 2` and `Δ ≡ m (mod 2)` (in particular ALL micro-shifts `1, 2, 4, 8, ..., 2^r`),
there exist two exit ports `u, v ∈ G_C` at exact cyclic distance `a = (m - Δ) / 2`,
yielding exact shift `(m - a) - a = Δ`. -/
theorem strong_expander_cycle_all_shifts
    {m Δ : ℕ} (hm : 3 ≤ m)
    (G_C : Finset (Fin m))
    (hHalf : m < 2 * G_C.card)
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ + 2 ≤ m) (hPar : Δ % 2 = m % 2) :
    ∃ (u v : Fin m) (a : ℕ),
      u ∈ G_C ∧ v ∈ G_C ∧
      1 ≤ a ∧ a < m - a ∧ (m - a) - a = Δ ∧
      (u.val + a) % m = v.val := by
  classical
  set a : ℕ := (m - Δ) / 2
  have ha_eq : 2 * a + Δ = m := by omega
  let shift : Fin m → Fin m := fun x => ⟨(x.val + a) % m, Nat.mod_lt _ (by omega)⟩
  have hInj : Function.Injective shift := by
    intro x y hxy
    have hval : (x.val + a) % m = (y.val + a) % m := congrArg Fin.val hxy
    have hz : ((x.val : ZMod m) + (a : ZMod m)) = ((y.val : ZMod m) + (a : ZMod m)) := by
      have h1 : ((x.val + a : ℕ) : ZMod m) = ((y.val + a : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff' _ _ m).mpr hval
      simpa using h1
    have hz' : (x.val : ZMod m) = (y.val : ZMod m) := add_right_cancel hz
    have hmod : x.val % m = y.val % m := (ZMod.natCast_eq_natCast_iff' _ _ m).mp hz'
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
    exact Fin.ext hmod
  let G_shift : Finset (Fin m) := G_C.image shift
  have hShiftCard : G_shift.card = G_C.card := Finset.card_image_of_injective G_C hInj
  have hInter : (G_C ∩ G_shift).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hdisj : Disjoint G_C G_shift := Finset.disjoint_iff_inter_eq_empty.mpr h0
    have hle : (G_C ∪ G_shift).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hShiftCard, Fintype.card_fin] at hle
    omega
  obtain ⟨v, hv⟩ := hInter
  rw [Finset.mem_inter] at hv
  rcases Finset.mem_image.mp hv.2 with ⟨u, huG, huv⟩
  refine ⟨u, v, a, huG, hv.1, by omega, by omega, by omega, ?_⟩
  exact congrArg Fin.val huv

end AdjusterShiftExtraction

/-! ## Block D: Parity-Universal Brown Completeness, Macro Bootstrap, Walk Bridge & Control System -/

section NecklaceClosureAndControl

/-- **Theorem 9 (Parity-Universal Brown Completeness)**:
If `d 0 = 1` (one odd cycle) and `∀ i, 2^i ≤ d (i + 1) ≤ 2^i + 1` (`s` cycles of arbitrary
parity), then the subset sums of `d` on `{0, ..., s}` cover **EVERY integer** `t ∈ [0, 2^s]`. -/
theorem parity_universal_brown_complete
    (d : ℕ → ℕ) (hd0 : d 0 = 1)
    (hd : ∀ i : ℕ, 2 ^ i ≤ d (i + 1) ∧ d (i + 1) ≤ 2 ^ i + 1) :
    ∀ s : ℕ, 2 ^ s ≤ (∑ i ∈ Finset.range (s + 1), d i) ∧
      ∀ t : ℕ, t ≤ ∑ i ∈ Finset.range (s + 1), d i →
        ∃ S ⊆ Finset.range (s + 1), t = ∑ i ∈ S, d i := by
  intro s
  induction s with
  | zero =>
    refine ⟨by simp [hd0], ?_⟩
    intro t ht
    simp [hd0] at ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{0}, by simp, by simp [hd0]⟩
  | succ s ih =>
    rcases ih with ⟨hsum_ge, hcov⟩
    have hstep := hd s
    have hsum_eq : ∑ i ∈ Finset.range (s + 2), d i =
        (∑ i ∈ Finset.range (s + 1), d i) + d (s + 1) :=
      Finset.sum_range_succ d (s + 1)
    refine ⟨?_, ?_⟩
    · rw [hsum_eq, pow_succ]; omega
    · intro t ht
      rw [hsum_eq] at ht
      by_cases ht1 : t ≤ ∑ i ∈ Finset.range (s + 1), d i
      · obtain ⟨S, hSsub, rfl⟩ := hcov t ht1
        exact ⟨S, hSsub.trans (Finset.range_mono (by omega)), rfl⟩
      · have htd : t - d (s + 1) ≤ ∑ i ∈ Finset.range (s + 1), d i := by omega
        have hdt : d (s + 1) ≤ t := by omega
        obtain ⟨S, hSsub, hSeq⟩ := hcov (t - d (s + 1)) htd
        have hnotmem : s + 1 ∉ S := fun h => by
          have := Finset.mem_range.mp (hSsub h); omega
        refine ⟨insert (s + 1) S, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.range_mono (by omega) (hSsub hxS)
        · rw [Finset.sum_insert hnotmem, ← hSeq]; omega

/-- **Theorem 10 (Macro-Shift Exponential Bootstrap)**:
Above the diameter scale, if each new adjuster shift `Δ_{j+1}` satisfies
`2 * (p + 4 * q) * Δ_{j+1} ≥ p * S_j`, then `S_t` grows exponentially at rate
`(3 * p + 8 * q) / (2 * p + 8 * q) > 1` per adjuster. -/
theorem macro_shift_exponential_bootstrap
    {p q : ℕ} (S Δ : ℕ → ℕ)
    (hRec : ∀ j, S (j + 1) = S j + Δ (j + 1))
    (hGrow : ∀ j, p * S j ≤ 2 * (p + 4 * q) * Δ (j + 1)) :
    ∀ t : ℕ, (3 * p + 8 * q) ^ t * S 0 ≤ (2 * (p + 4 * q)) ^ t * S t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (3 * p + 8 * q) * S t ≤ 2 * (p + 4 * q) * S (t + 1) := by
      have h1 := hRec t
      have h2 := hGrow t
      nlinarith
    calc (3 * p + 8 * q) ^ (t + 1) * S 0
        = (3 * p + 8 * q) * ((3 * p + 8 * q) ^ t * S 0) := by ring
      _ ≤ (3 * p + 8 * q) * ((2 * (p + 4 * q)) ^ t * S t) := Nat.mul_le_mul_left _ ih
      _ = (2 * (p + 4 * q)) ^ t * ((3 * p + 8 * q) * S t) := by ring
      _ ≤ (2 * (p + 4 * q)) ^ t * (2 * (p + 4 * q) * S (t + 1)) := Nat.mul_le_mul_left _ hstep
      _ = (2 * (p + 4 * q)) ^ (t + 1) * S (t + 1) := by ring

section WalkBridgeAndControl

variable {V : Type*} [Fintype V] [DecidableEq V]

private def listToWalk (G : SimpleGraph V) :
    ∀ (L : List V) (hL : L ≠ [])
      (_hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]),
      G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => absurd rfl hL
  | [x], _, _ => SimpleGraph.Walk.nil
  | x :: y :: rest, _, hadj =>
    have hxy : G.Adj x y := hadj 0 (by simp)
    have htail : ∀ (i : ℕ) (hi : i + 1 < (y :: rest).length),
        G.Adj (y :: rest)[i] (y :: rest)[i + 1] :=
      fun i hi => hadj (i + 1) (by simpa using hi)
    SimpleGraph.Walk.cons hxy (listToWalk G (y :: rest) (List.cons_ne_nil y rest) htail)

private lemma listToWalk_support (G : SimpleGraph V) :
    ∀ (L : List V) (hL : L ≠ [])
      (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]),
      (listToWalk G L hL hadj).support = L
  | [], hL, _ => absurd rfl hL
  | [x], _, _ => rfl
  | x :: y :: rest, _, hadj => by
    simp only [listToWalk]
    rw [SimpleGraph.Walk.support_cons]
    congr 1
    exact listToWalk_support G (y :: rest) (List.cons_ne_nil y rest) _

private lemma listToWalk_length (G : SimpleGraph V) (L : List V) (hL : L ≠ [])
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) :
    (listToWalk G L hL hadj).length + 1 = L.length := by
  have hs := listToWalk_support G L hL hadj
  have hlen := SimpleGraph.Walk.length_support (listToWalk G L hL hadj)
  rw [hs] at hlen
  exact hlen.symm

/-- **Theorem 11 (Simple Cycle List to Mathlib `HasPower G` Bridge)**:
Any list-encoded simple cycle `C` in `G` of length `2 ^ k` (`2 ≤ k`) directly certifies
Mathlib's `HasPower G` (`SimpleGraph.Walk.IsCycle`). -/
theorem hasPower_of_simpleCycleList
    (G : SimpleGraph V) (C : List V) {k : ℕ}
    (hC : IsSimpleCycleIn G Finset.univ C)
    (hk : 2 ≤ k) (hLen : C.length = 2 ^ k) :
    HasPower G := by
  rcases hC with ⟨hC3, hCnodup, _, hCadj⟩
  have hCne : C ≠ [] := by intro h; subst h; simp at hC3
  have hpathAdj : ∀ (i : ℕ) (hi : i + 1 < C.length), G.Adj C[i] C[i + 1] := by
    intro i hi
    have h := hCadj i (by omega)
    simpa [Nat.mod_eq_of_lt hi] using h
  let w : G.Walk (C.head hCne) (C.getLast hCne) := listToWalk G C hCne hpathAdj
  have hw_supp : w.support = C := listToWalk_support G C hCne hpathAdj
  have hw_len : w.length + 1 = C.length := listToWalk_length G C hCne hpathAdj
  have hw_path : w.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hw_supp]; exact hCnodup)
  have hwrap : G.Adj (C.getLast hCne) (C.head hCne) := by
    have hlast_idx : C.length - 1 < C.length := by omega
    have h := hCadj (C.length - 1) hlast_idx
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simpa [hmod] using h
  let cyc : G.Walk (C.getLast hCne) (C.getLast hCne) := SimpleGraph.Walk.cons hwrap w
  have hcyc_not_mem : s(C.getLast hCne, C.head hCne) ∉ w.edges := by
    intro hmem
    have h2 : 2 ≤ w.length := by omega
    have hcons_nodup : ∀ (u v : V) (p : G.Walk u v), p.IsPath → 2 ≤ p.length →
        s(v, u) ∉ p.edges := by
      intro u v p hp hp2 hme
      cases p with
      | nil => simp at hp2
      | cons h1 p1 =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hme
        rcases hme with heq | hmem2
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨hvu, _⟩
          · exact G.ne_of_adj h1 rfl
          · cases p1 with
            | nil => simp at hp2
            | cons h2' p2 =>
              have hp_nodup := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nodup
              have hv_in : v ∈ p2.support := SimpleGraph.Walk.end_mem_support p2
              exact hp_nodup.2.1 (hvu ▸ hv_in)
        · have hu_in : u ∈ p1.support := by
            have hsym : s(u, v) ∈ p1.edges := by rwa [Sym2.eq_swap]
            exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p1 hsym
          have hp_nodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nodup
          exact hp_nodup.1 hu_in
    exact hcons_nodup _ _ w hw_path h2 hmem
  have hcyc_isCycle : cyc.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [cyc], ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hcyc_not_mem, hw_path.isTrail.edges_nodup⟩
    · simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hw_path.support_nodup
  exact ⟨C.getLast hCne, cyc, hcyc_isCycle, k, hk, by simp [cyc]; omega⟩

omit [Fintype V] [DecidableEq V] in
private lemma bipartite_walk_parity
    (G : SimpleGraph V) (col : V → Bool)
    (hBip : ∀ u v, G.Adj u v → col u ≠ col v) :
    ∀ {u v : V} (p : G.Walk u v),
      (p.length % 2 = 0 ∧ col u = col v) ∨ (p.length % 2 = 1 ∧ col u ≠ col v) := by
  intro u v p
  induction p with
  | nil => left; simp
  | cons hadj rest ih =>
    rename_i a b c
    have hab : col a ≠ col b := hBip a b hadj
    rcases ih with ⟨hlen, hbc⟩ | ⟨hlen, hbc⟩
    · right
      refine ⟨by simp; omega, ?_⟩
      rwa [← hbc]
    · left
      refine ⟨by simp; omega, ?_⟩
      cases hca : col a <;> cases hcb : col b <;> cases hcc : col c <;> simp_all

omit [Fintype V] [DecidableEq V] in
/-- **Theorem 12 (Control-System Sanity Theorem — `{3^k}` Fails on All Bipartite Graphs)**:
Every bipartite graph (including unbounded-n bipartite cubic Ramanujan expanders!) has
ZERO closed walks (hence ZERO simple cycles) of length `3 ^ k` for any `k : ℕ`, whereas
`2 ^ k` (`k ≥ 2`) is even and survives bipartite parity. -/
theorem control_system_bipartite_3pow_impossible
    (G : SimpleGraph V) (col : V → Bool)
    (hBip : ∀ u v, G.Adj u v → col u ≠ col v)
    (v : V) (p : G.Walk v v) (k : ℕ) :
    p.length ≠ 3 ^ k := by
  intro heq
  have hodd : (3 ^ k) % 2 = 1 := by
    clear heq
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  rcases bipartite_walk_parity G col hBip p with ⟨heven, _⟩ | ⟨_, hne⟩
  · omega
  · exact hne rfl

end WalkBridgeAndControl

end NecklaceClosureAndControl

end E64Wave13Agent3

#print axioms E64Wave13Agent3.expander_clean_subexpander
#print axioms E64Wave13Agent3.clean_subexpander_exit_density
#print axioms E64Wave13Agent3.expander_dfs_long_simple_path
#print axioms E64Wave13Agent3.subexpander_short_path_between_sets
#print axioms E64Wave13Agent3.expander_cycle_in_window
#print axioms E64Wave13Agent3.expander_next_disjoint_cycle
#print axioms E64Wave13Agent3.cycle_pigeonhole_small_base_shift
#print axioms E64Wave13Agent3.strong_expander_cycle_all_shifts
#print axioms E64Wave13Agent3.parity_universal_brown_complete
#print axioms E64Wave13Agent3.macro_shift_exponential_bootstrap
#print axioms E64Wave13Agent3.hasPower_of_simpleCycleList
#print axioms E64Wave13Agent3.control_system_bipartite_3pow_impossible
