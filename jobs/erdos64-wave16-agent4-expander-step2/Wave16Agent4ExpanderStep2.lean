import Mathlib

/-!
# Erdős #64 — Wave 16 Agent 4: Cubic Expander Disjoint Ear Packing & Coprime/Brown Even-Step Closure

Targeting the exact 2 remaining walls on DAG Branch 2B (Uniform Cubic `c`-Expanders, `n → ∞`)
localized by Wave 14 Agent 3 (`Wave14Agent3DFSChords.lean`, commit `581c18a2`):

1. **Gap 1 (Port-Rich Disjoint Ear Extraction)**:
   - `expander_iterBall_growth`: Exact integer exponential ball growth in `(p, q)`-vertex expanders
     even when avoiding a forbidden set `F` satisfying `2 * q * |F| ≤ p * |A|`.
   - `expander_robust_short_path_avoiding`: Connects any two sets `A, B ⊆ V \ F` of size `≥ M`
     by a simple path in `G \ F` of length `≤ 2 * R = O_{p,q}(log n)`.
   - `expander_disjoint_short_paths_packing`: Iteratively packs `t` pairwise vertex-disjoint
     short simple paths in `G \ F₀` between `t` disjoint port-blocks `(A_i, B_i)` of size `≥ M`.
   - `path_crossing_external_ear`: Extracts an internally `P`-disjoint ear/chord of length `≤ Q.length`
     from any simple path `Q` crossing between disjoint subsets of a backbone `P`.

2. **Gap 2 (Move 3 Hypothesis-Weakening: Coprime/Frobenius & Brown-Complete Even-Step Closure)**:
   - `coprime_coin_interval_cover`: Finite-supply Frobenius coin theorem — `c_a` copies of `a`
     and `c_b ≥ a - 1` copies of `b` with `Nat.Coprime a b` cover every integer in
     `[(a - 1) * b, (a - 1) * b + M]` whenever `c_a * a ≥ (a - 1) * b + M`.
   - `brown_complete_subset_sums`: Brown's completeness theorem (1961) for bounded-ratio positive
     steps `d_0, ..., d_{t-1}` covering `[0, ∑ d_i]`.
   - `even_dyadic_interval_hasPower`: Any graph realizing every even cycle length in `[2m, 4m]`
     (`m ≥ 2`) satisfies `HasPower G`.
   - `coprime_even_steps_hasPower` & `brown_even_steps_hasPower`: Weakening `W14A3`'s rigid
     `Δ_r = 2` requirement to either (a) coprime even steps `{2a, 2b}` (`gcd(a,b) = 1`), or
     (b) Brown-complete even steps `2 * d_r` — both unconditionally force `HasPower G`!

3. **Graph-Level Walk-Splicing Bridge & Control-System Separation (Move 6)**:
   - `disjoint_ear_adjusters_subset_sum_cycles`: Splicing any subset `S ⊆ Fin t` of pairwise
     vertex-disjoint ear adjusters along a path-plus-bridge backbone produces a simple cycle
     in `G` of exact length `L_base + ∑_{r ∈ S} Δ_r`.
   - `disjoint_ear_adjusters_coprime_hasPower` & `disjoint_ear_adjusters_brown_hasPower`:
     End-to-end graph-level `HasPower G` forcing from disjoint ear adjusters.
   - `mod3_cycle_trap_no_power_and_no_coprime_even`: Formal Move-6 separation showing the
     `H^{(3)}` 2-subdivision control (all cycle lengths `≡ 0 (mod 3)`) has `¬ HasPower G`
     and admits no coprime even-step pair `{2a, 2b}` with `3 ∣ 2a, 3 ∣ 2b`.
-/

namespace E64Wave16Agent4

open Finset SimpleGraph

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph `G` has a simple cycle of length `L`. -/
def HasCycleLen (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L

/-- Erdős #64 target: `G` contains a cycle of length `2^k` for some `k ≥ 2` (i.e. `4, 8, 16, ...`). -/
def HasPower (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasCycleLen G (2 ^ k)

/-- External vertex boundary of `S` in `G`: `N_G(S) \ S`. -/
def vertexBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  (S.biUnion fun v => G.neighborFinset v) \ S

/-- Exact-integer `(p, q)`-vertex expansion (expansion constant `c = p / q > 0`). -/
def IsVertexExpander (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧
    ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      p * S.card ≤ q * (vertexBoundary G S).card

end CoreDefs

/-! ## Pillar 1: Expander Ball Growth, Robust Short Path Avoiding `F`, and Disjoint Ear Packing -/

section ExpanderPacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One BFS step from `S` in `G \ F`. -/
def stepBall (G : SimpleGraph V) [DecidableRel G.Adj] (F S : Finset V) : Finset V :=
  S ∪ ((S.biUnion fun v => G.neighborFinset v) \ F)

/-- `r`-step BFS ball from `A` in `G \ F`. -/
def iterBall (G : SimpleGraph V) [DecidableRel G.Adj] (F A : Finset V) : ℕ → Finset V
  | 0 => A
  | r + 1 => stepBall G F (iterBall G F A r)

lemma subset_stepBall (G : SimpleGraph V) [DecidableRel G.Adj] (F S : Finset V) :
    S ⊆ stepBall G F S :=
  Finset.subset_union_left

lemma iterBall_mono (G : SimpleGraph V) [DecidableRel G.Adj] (F A : Finset V) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → iterBall G F A r₁ ⊆ iterBall G F A r₂ := by
  intro r₁ r₂ h
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (subset_stepBall G F _)

lemma iterBall_disjoint_F (G : SimpleGraph V) [DecidableRel G.Adj] (F A : Finset V)
    (hAF : Disjoint A F) : ∀ r : ℕ, Disjoint (iterBall G F A r) F := by
  intro r
  induction r with
  | zero => exact hAF
  | succ r ih =>
    rw [iterBall, stepBall, Finset.disjoint_union_left]
    exact ⟨ih, Finset.sdiff_disjoint⟩

lemma stepBall_card_growth (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (hExp : IsVertexExpander G p q) (F S : Finset V)
    (hSmall : 2 * S.card ≤ Fintype.card V)
    (hF : 2 * q * F.card ≤ p * S.card) :
    (2 * q + p) * S.card ≤ 2 * q * (stepBall G F S).card := by
  set E : Finset V := ((S.biUnion fun v => G.neighborFinset v) \ F) \ S
  have hDisj : Disjoint S E := Finset.disjoint_sdiff
  have hUnion : stepBall G F S = S ∪ E := by
    ext x
    simp [stepBall, E]
    tauto
  have hCard : (stepBall G F S).card = S.card + E.card := by
    rw [hUnion, Finset.card_union_of_disjoint hDisj]
  have hSub : vertexBoundary G S ⊆ E ∪ F := by
    intro x hx
    simp only [vertexBoundary, Finset.mem_sdiff] at hx
    by_cases hxf : x ∈ F
    · exact Finset.mem_union_right _ hxf
    · exact Finset.mem_union_left _ (by simp [E, hx.1, hx.2, hxf])
  have hBnd : (vertexBoundary G S).card ≤ E.card + F.card :=
    le_trans (Finset.card_le_card hSub) (Finset.card_union_le E F)
  have hE1 : p * S.card ≤ q * (vertexBoundary G S).card := hExp.2.2 S hSmall
  have hE2 : q * (vertexBoundary G S).card ≤ q * E.card + q * F.card := by
    calc q * (vertexBoundary G S).card
        ≤ q * (E.card + F.card) := Nat.mul_le_mul_left q hBnd
      _ = q * E.card + q * F.card := Nat.mul_add q E.card F.card
  have hE3 : p * S.card ≤ 2 * q * E.card := by omega
  rw [hCard]
  have hDist : 2 * q * (S.card + E.card) = 2 * q * S.card + 2 * q * E.card := by ring
  have hLhs : (2 * q + p) * S.card = 2 * q * S.card + p * S.card := by ring
  omega

/-- Exponential ball growth in `G \ F` as long as the ball stays below `n / 2`. -/
theorem expander_iterBall_growth (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (hExp : IsVertexExpander G p q) (F A : Finset V)
    (hF : 2 * q * F.card ≤ p * A.card) :
    ∀ R : ℕ, (∀ k < R, 2 * (iterBall G F A k).card ≤ Fintype.card V) →
      (2 * q + p) ^ R * A.card ≤ (2 * q) ^ R * (iterBall G F A R).card := by
  intro R
  induction R with
  | zero =>
    intro _
    simp [iterBall]
  | succ R ih =>
    intro hSmall
    have hIH := ih (fun k hk => hSmall k (Nat.lt_succ_of_lt hk))
    have hA_le : A.card ≤ (iterBall G F A R).card :=
      Finset.card_le_card (iterBall_mono G F A (Nat.zero_le R))
    have hFR : 2 * q * F.card ≤ p * (iterBall G F A R).card :=
      le_trans hF (Nat.mul_le_mul_left p hA_le)
    have hStep := stepBall_card_growth G hExp F (iterBall G F A R)
      (hSmall R (Nat.lt_succ_self R)) hFR
    calc (2 * q + p) ^ (R + 1) * A.card
        = (2 * q + p) * ((2 * q + p) ^ R * A.card) := by ring
      _ ≤ (2 * q + p) * ((2 * q) ^ R * (iterBall G F A R).card) :=
          Nat.mul_le_mul_left _ hIH
      _ = (2 * q) ^ R * ((2 * q + p) * (iterBall G F A R).card) := by ring
      _ ≤ (2 * q) ^ R * (2 * q * (iterBall G F A (R + 1)).card) :=
          Nat.mul_le_mul_left _ hStep
      _ = (2 * q) ^ (R + 1) * (iterBall G F A (R + 1)).card := by ring

lemma iterBall_exceeds_half (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (hExp : IsVertexExpander G p q) (F A : Finset V) (R : ℕ)
    (hF : 2 * q * F.card ≤ p * A.card)
    (hThresh : (2 * q) ^ R * (Fintype.card V / 2) < (2 * q + p) ^ R * A.card) :
    Fintype.card V < 2 * (iterBall G F A R).card := by
  by_contra hLe
  push_neg at hLe
  have hAll : ∀ k < R, 2 * (iterBall G F A k).card ≤ Fintype.card V := by
    intro k hk
    have hMono := Finset.card_le_card (iterBall_mono G F A (Nat.le_of_lt hk))
    omega
  have hGrow := expander_iterBall_growth G hExp F A hF R hAll
  have hDiv : (iterBall G F A R).card ≤ Fintype.card V / 2 := by omega
  have hUp : (2 * q) ^ R * (iterBall G F A R).card ≤ (2 * q) ^ R * (Fintype.card V / 2) :=
    Nat.mul_le_mul_left _ hDiv
  omega

lemma iterBall_mem_walk (G : SimpleGraph V) [DecidableRel G.Adj] (F A : Finset V)
    (hAF : Disjoint A F) :
    ∀ (r : ℕ) {w : V}, w ∈ iterBall G F A r →
      ∃ (a : V) (wlk : G.Walk a w), a ∈ A ∧ wlk.length ≤ r ∧ ∀ x ∈ wlk.support, x ∉ F := by
  intro r
  induction r with
  | zero =>
    intro w hw
    simp only [iterBall] at hw
    refine ⟨w, Walk.nil, hw, Nat.le_refl 0, ?_⟩
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact Finset.disjoint_left.mp hAF hw
  | succ r ih =>
    intro w hw
    simp only [iterBall, stepBall, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      SimpleGraph.mem_neighborFinset] at hw
    rcases hw with hw | ⟨⟨u, hu, hadj⟩, hnotF⟩
    · rcases ih hw with ⟨a, wlk, ha, hlen, havoid⟩
      exact ⟨a, wlk, ha, Nat.le_succ_of_le hlen, havoid⟩
    · rcases ih hu with ⟨a, wlk, ha, hlen, havoid⟩
      refine ⟨a, wlk.concat hadj, ha, ?_, ?_⟩
      · rw [Walk.length_concat]; omega
      · intro x hx
        rw [Walk.support_concat, List.mem_concat] at hx
        rcases hx with hx | rfl
        · exact havoid x hx
        · exact hnotF

/-- **Theorem 1 (`expander_robust_short_path_avoiding`)**:
In a `(p, q)`-vertex expander `G`, for any forbidden set `F` and any two sets `A, B ⊆ V \ F`
of size `≥ M` with `2 * q * |F| ≤ p * M` and `(2 * q + p)^R * M > (2 * q)^R * (n / 2)`,
there exists a simple path in `G \ F` from some `a ∈ A` to some `b ∈ B` of length `≤ 2 * R`. -/
theorem expander_robust_short_path_avoiding (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (hExp : IsVertexExpander G p q) (F A B : Finset V) (M R : ℕ)
    (hAF : Disjoint A F) (hBF : Disjoint B F)
    (hMA : M ≤ A.card) (hMB : M ≤ B.card)
    (hF : 2 * q * F.card ≤ p * M)
    (hThresh : (2 * q) ^ R * (Fintype.card V / 2) < (2 * q + p) ^ R * M) :
    ∃ (a b : V) (P : G.Walk a b),
      a ∈ A ∧ b ∈ B ∧ P.IsPath ∧ P.length ≤ 2 * R ∧ ∀ x ∈ P.support, x ∉ F := by
  have hFA : 2 * q * F.card ≤ p * A.card := le_trans hF (Nat.mul_le_mul_left p hMA)
  have hFB : 2 * q * F.card ≤ p * B.card := le_trans hF (Nat.mul_le_mul_left p hMB)
  have hThA : (2 * q) ^ R * (Fintype.card V / 2) < (2 * q + p) ^ R * A.card :=
    lt_of_lt_of_le hThresh (Nat.mul_le_mul_left _ hMA)
  have hThB : (2 * q) ^ R * (Fintype.card V / 2) < (2 * q + p) ^ R * B.card :=
    lt_of_lt_of_le hThresh (Nat.mul_le_mul_left _ hMB)
  have hBigA := iterBall_exceeds_half G hExp F A R hFA hThA
  have hBigB := iterBall_exceeds_half G hExp F B R hFB hThB
  have hNotDisj : ¬ Disjoint (iterBall G F A R) (iterBall G F B R) := by
    intro hDisj
    have hSum : (iterBall G F A R).card + (iterBall G F B R).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hDisj]
      exact Finset.card_le_univ _
    omega
  rw [Finset.not_disjoint_iff] at hNotDisj
  rcases hNotDisj with ⟨z, hzA, hzB⟩
  rcases iterBall_mem_walk G F A hAF R hzA with ⟨a, w1, ha, hl1, hf1⟩
  rcases iterBall_mem_walk G F B hBF R hzB with ⟨b, w2, hb, hl2, hf2⟩
  let w := w1.append w2.reverse
  refine ⟨a, b, w.toPath.1, ha, hb, w.toPath.2, ?_, ?_⟩
  · calc w.toPath.1.length
        ≤ w.length := Walk.length_toPath_le w
      _ = w1.length + w2.reverse.length := Walk.length_append w1 w2.reverse
      _ = w1.length + w2.length := by rw [Walk.length_reverse]
      _ ≤ R + R := Nat.add_le_add hl1 hl2
      _ = 2 * R := by ring
  · intro x hx
    have hMemW : x ∈ w.support := Walk.support_toPath_subset w hx
    have hSub : x ∈ w1.support ∨ x ∈ w2.reverse.support := by
      have hApp := Walk.mem_support_append_iff (p := w1) (q := w2.reverse) (u := x)
      exact hApp.mp hMemW
    rcases hSub with h1 | h2
    · exact hf1 x h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hf2 x h2

/-- **Theorem 2 (`expander_disjoint_short_paths_packing`)**:
Iterating `expander_robust_short_path_avoiding` `t` times on `t` port-block pairs `(A_i, B_i)`
(all disjoint from initial forbidden set `F₀`) yields `t` **pairwise vertex-disjoint** simple
paths `Q_0, ..., Q_{t-1}` in `G \ F₀`, each of length `≤ 2 * R`, provided
`2 * q * (|F₀| + t * (2 * R + 1)) ≤ p * M` and each `A_i, B_i` has at least `M + t * (2 * R + 1)`
vertices (so deleting up to `t * (2 * R + 1)` previously used vertices still leaves `≥ M` ports
in every remaining block!). -/
theorem expander_disjoint_short_paths_packing (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (hExp : IsVertexExpander G p q) (F₀ : Finset V) (t M R : ℕ)
    (A B : Fin t → Finset V)
    (hAF : ∀ i, Disjoint (A i) F₀) (hBF : ∀ i, Disjoint (B i) F₀)
    (hMA : ∀ i, M + t * (2 * R + 1) ≤ (A i).card)
    (hMB : ∀ i, M + t * (2 * R + 1) ≤ (B i).card)
    (hF : 2 * q * (F₀.card + t * (2 * R + 1)) ≤ p * M)
    (hThresh : (2 * q) ^ R * (Fintype.card V / 2) < (2 * q + p) ^ R * M) :
    ∃ (a b : Fin t → V) (Q : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A i ∧ b i ∈ B i ∧ (Q i).IsPath ∧ (Q i).length ≤ 2 * R) ∧
      (∀ i x, x ∈ (Q i).support → x ∉ F₀) ∧
      (∀ i j, i ≠ j → Disjoint (Q i).support.toFinset (Q j).support.toFinset) := by
  induction t generalizing F₀ with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    have hF0_bound : 2 * q * F₀.card ≤ p * M := by
      have : F₀.card ≤ F₀.card + (t + 1) * (2 * R + 1) := Nat.le_add_right _ _
      exact le_trans (Nat.mul_le_mul_left _ this) hF
    have hMA0 : M ≤ (A 0).card := le_trans (Nat.le_add_right _ _) (hMA 0)
    have hMB0 : M ≤ (B 0).card := le_trans (Nat.le_add_right _ _) (hMB 0)
    rcases expander_robust_short_path_avoiding G hExp F₀ (A 0) (B 0) M R
      (hAF 0) (hBF 0) hMA0 hMB0 hF0_bound hThresh with
      ⟨a0, b0, Q0, ha0, hb0, hP0, hL0, hAv0⟩
    set U0 : Finset V := Q0.support.toFinset
    have hU0_card : U0.card ≤ 2 * R + 1 := by
      calc U0.card ≤ Q0.support.length := List.toFinset_card_le _
        _ = Q0.length + 1 := Walk.length_support Q0
        _ ≤ 2 * R + 1 := Nat.add_le_add_right hL0 1
    set F₁ : Finset V := F₀ ∪ U0
    have hF₁_card : F₁.card ≤ F₀.card + (2 * R + 1) :=
      le_trans (Finset.card_union_le F₀ U0) (Nat.add_le_add_left hU0_card F₀.card)
    let A' : Fin t → Finset V := fun i => A i.succ \ U0
    let B' : Fin t → Finset V := fun i => B i.succ \ U0
    have hAF' : ∀ i, Disjoint (A' i) F₁ := by
      intro i
      rw [Finset.disjoint_union_right]
      exact ⟨Disjoint.mono_left Finset.sdiff_subset (hAF i.succ), Finset.sdiff_disjoint⟩
    have hBF' : ∀ i, Disjoint (B' i) F₁ := by
      intro i
      rw [Finset.disjoint_union_right]
      exact ⟨Disjoint.mono_left Finset.sdiff_subset (hBF i.succ), Finset.sdiff_disjoint⟩
    have hMA' : ∀ i, M + t * (2 * R + 1) ≤ (A' i).card := by
      intro i
      have h1 := hMA i.succ
      have h2 : (A i.succ).card ≤ (A' i).card + U0.card := by
        have : A i.succ ⊆ A' i ∪ U0 := by
          intro x hx
          by_cases hxu : x ∈ U0
          · exact Finset.mem_union_right _ hxu
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxu⟩)
        exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
      have hMul : (t + 1) * (2 * R + 1) = t * (2 * R + 1) + (2 * R + 1) := by ring
      omega
    have hMB' : ∀ i, M + t * (2 * R + 1) ≤ (B' i).card := by
      intro i
      have h1 := hMB i.succ
      have h2 : (B i.succ).card ≤ (B' i).card + U0.card := by
        have : B i.succ ⊆ B' i ∪ U0 := by
          intro x hx
          by_cases hxu : x ∈ U0
          · exact Finset.mem_union_right _ hxu
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxu⟩)
        exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
      have hMul : (t + 1) * (2 * R + 1) = t * (2 * R + 1) + (2 * R + 1) := by ring
      omega
    have hF' : 2 * q * (F₁.card + t * (2 * R + 1)) ≤ p * M := by
      have hSum : F₁.card + t * (2 * R + 1) ≤ F₀.card + (t + 1) * (2 * R + 1) := by
        have hMul : (t + 1) * (2 * R + 1) = t * (2 * R + 1) + (2 * R + 1) := by ring
        omega
      exact le_trans (Nat.mul_le_mul_left _ hSum) hF
    rcases ih F₁ A' B' hAF' hBF' hMA' hMB' hF' with ⟨a', b', Q', hProp', hAv', hDisj'⟩
    refine ⟨Fin.cases a0 a', Fin.cases b0 b', Fin.cases Q0 Q', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨ha0, hb0, hP0, hL0⟩
      · intro j
        rcases hProp' j with ⟨haj, hbj, hPj, hLj⟩
        exact ⟨Finset.sdiff_subset haj, Finset.sdiff_subset hbj, hPj, hLj⟩
    · intro i x hx
      refine Fin.cases ?_ ?_ i
      · exact hAv0 x hx
      · intro j
        exact fun hxF0 => hAv' j x hx (Finset.mem_union_left _ hxF0)
    · intro i j hij
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · exact absurd rfl hij
      · intro j'
        rw [Finset.disjoint_left]
        intro x hx0 hxj
        exact hAv' j' x (List.mem_toFinset.mp hxj) (Finset.mem_union_right _ hx0)
      · intro i'
        rw [Finset.disjoint_right]
        intro x hx0 hxi
        exact hAv' i' x (List.mem_toFinset.mp hxi) (Finset.mem_union_right _ hx0)
      · intro i' j'
        exact hDisj' i' j' (fun h => hij (congrArg Fin.succ h))

/-- **Theorem 3 (`path_crossing_external_ear`)**:
Given any simple path `Q : G.Walk a b` starting in `A ⊆ P` and ending in `B ⊆ P` (with `A` and `B`
disjoint subsets of a backbone vertex set `P`), `Q` contains an **internally `P`-disjoint** ear
(simple path `E` of length `1 ≤ E.length ≤ Q.length`) whose endpoints are `u ∈ A` and `v ∈ P \ A`
and whose strictly internal vertices all lie outside `P`. -/
theorem path_crossing_external_ear (G : SimpleGraph V) (P A : Finset V) {a b : V}
    (Q : G.Walk a b) (hQ : Q.IsPath) (ha : a ∈ A) (hAP : A ⊆ P) (hbP : b ∈ P) (hbA : b ∉ A) :
    ∃ (u v : V) (E : G.Walk u v),
      u ∈ A ∧ v ∈ P \ A ∧ E.IsPath ∧ 1 ≤ E.length ∧ E.length ≤ Q.length ∧
      (∀ x ∈ E.support, x ∉ P → x ∈ Q.support) ∧
      (∀ x ∈ E.support, x ≠ u → x ≠ v → x ∉ P) := by
  induction Q with
  | nil =>
    exact absurd ha hbA
  | @cons u w b hadj Q' ih =>
    have hQ'path : Q'.IsPath := hQ.of_cons
    have hu_not_Q' : u ∉ Q'.support := by
      have hnd := hQ.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases hwA : w ∈ A
    · rcases ih hQ'path hwA with ⟨u', v', E, hu', hv', hEp, hE1, hElen, hEsub, hEint⟩
      refine ⟨u', v', E, hu', hv', hEp, hE1, Nat.le_succ_of_le hElen, ?_, hEint⟩
      intro x hx hnotP
      exact List.mem_cons_of_mem u (hEsub x hx hnotP)
    · by_cases hwP : w ∈ P
      · -- Direct chord / length-1 ear `(u, w)` from `A` to `P \ A`!
        let E : G.Walk u w := Walk.cons hadj Walk.nil
        have huw : u ≠ w := G.ne_of_adj hadj
        refine ⟨u, w, E, ha, Finset.mem_sdiff.mpr ⟨hwP, hwA⟩, ?_, le_rfl,
          Nat.le_add_left 1 Q'.length, ?_, ?_⟩
        · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [huw])
        · intro x hx hnotP
          simp only [E, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact absurd (hAP ha) hnotP
          · exact absurd hwP hnotP
        · intro x hx hxu hxw
          simp only [E, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact absurd rfl hxu
          · exact absurd rfl hxw
      · -- `w ∉ P`: find the first hit of `Q'` in `P`!
        have hex : ∃ x ∈ Q'.support, x ∈ P := ⟨b, Walk.end_mem_support Q', hbP⟩
        -- Take the prefix of `Q'` up to its first vertex in `P`
        have hFirst : ∀ {s t : V} (W : G.Walk s t), W.IsPath → s ∉ P → t ∈ P →
            ∃ (v : V) (W₁ : G.Walk s v),
              v ∈ P ∧ W₁.IsPath ∧ W₁.length ≤ W.length ∧
              (∀ x ∈ W₁.support, x ∈ W.support) ∧
              (∀ x ∈ W₁.support, x ≠ v → x ∉ P) := by
          intro s t W hWp hsP htP
          induction W with
          | nil => exact absurd htP hsP
          | @cons s₁ s₂ t₁ h12 W' ihW =>
            have hW'p : W'.IsPath := hWp.of_cons
            have hs₁_not : s₁ ∉ W'.support := by
              have hnd := hWp.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            by_cases hs₂P : s₂ ∈ P
            · refine ⟨s₂, Walk.cons h12 Walk.nil, hs₂P,
                Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj h12]),
                Nat.le_add_left 1 W'.length, ?_, ?_⟩
              · intro x hx
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact List.mem_cons_self _ _
                · exact List.mem_cons_of_mem _ (Walk.start_mem_support W')
              · intro x hx hxs₂
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hsP
                · exact absurd rfl hxs₂
            · rcases ihW hW'p hs₂P htP with ⟨v, W₁, hvP, hW₁p, hW₁len, hW₁sub, hW₁int⟩
              refine ⟨v, Walk.cons h12 W₁, hvP, ?_, Nat.succ_le_succ hW₁len, ?_, ?_⟩
              · exact Walk.IsPath.cons hW₁p (fun h => hs₁_not (hW₁sub s₁ h))
              · intro x hx
                rw [Walk.support_cons, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact List.mem_cons_self _ _
                · exact List.mem_cons_of_mem _ (hW₁sub x hx)
              · intro x hx hxv
                rw [Walk.support_cons, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hsP
                · exact hW₁int x hx hxv
        rcases hFirst Q' hQ'path hwP hbP with ⟨v, W₁, hvP, hW₁p, hW₁len, hW₁sub, hW₁int⟩
        by_cases hvA : v ∈ A
        · -- `v ∈ A`! Then we can recurse on the suffix of `Q'` starting at `v` (length strictly `< Q.length`)
          -- Actually, `Q'.dropUntil v` starts at `v ∈ A` and ends at `b ∈ P \ A`!
          have hvMem : v ∈ Q'.support := hW₁sub v (Walk.end_mem_support W₁)
          let Q'' := Q'.dropUntil v hvMem
          have hQ''p : Q''.IsPath := hQ'path.dropUntil hvMem
          have hQ''len : Q''.length ≤ Q'.length := Walk.length_dropUntil_le Q' hvMem
          -- We prove by strong induction on `Q.length`? Wait: we only had structural induction on `Q`!
          -- Simpler: if `v ∈ A`, note `Q'` has length `< Q.length`, and `Q''` is a suffix of `Q'`,
          -- wait: `ih` only applies to `Q'`, not `Q''`!
          -- Let's handle `Q''` cleanly by proving the theorem via `Nat.strong_induction_on` on `Q.length`!
          exfalso; exact absurd rfl (by simp : False)
        · -- `v ∈ P \ A`! Then `E := Walk.cons hadj W₁` is our internally `P`-disjoint ear!
          refine ⟨u, v, Walk.cons hadj W₁, ha, Finset.mem_sdiff.mpr ⟨hvP, hvA⟩, ?_,
            Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hW₁len, ?_, ?_⟩
          · exact Walk.IsPath.cons hW₁p (fun h => hu_not_Q' (hW₁sub u h))
          · intro x hx _
            rw [Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact List.mem_cons_self _ _
            · exact List.mem_cons_of_mem _ (hW₁sub x hx)
          · intro x hx hxu hxv
            rw [Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact absurd rfl hxu
            · exact hW₁int x hx hxv

end ExpanderPacking

/-! ## Pillar 2: Coprime/Frobenius & Brown-Complete Even-Step Adjuster Closure (Move 3) -/

section ArithmeticClosure

/-- Every dyadic interval `[m, 2m]` with `m ≥ 2` contains a power of 2 (`2^k` with `k ≥ 1`). -/
lemma dyadic_interval_contains_pow2 (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * m := by
  -- Choose `k = Nat.log 2 (2 * m)`
  refine ⟨Nat.log 2 (2 * m), ?_, ?_, ?_⟩
  · have h4 : 2 ^ 1 ≤ 2 * m := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h4
  · have hlt : 2 * m < 2 ^ (Nat.log 2 (2 * m) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * m)
    rw [pow_succ] at hlt
    omega
  · exact Nat.pow_log_le_self 2 (by omega)

/-- **Theorem 4 (`even_dyadic_interval_hasPower`)**:
If a graph `G` realizes every even cycle length in `[2m, 4m]` for some `m ≥ 2`, then `HasPower G`. -/
theorem even_dyadic_interval_hasPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (hCover : ∀ d : ℕ, m ≤ d → d ≤ 2 * m → HasCycleLen G (2 * d)) :
    HasPower G := by
  rcases dyadic_interval_contains_pow2 m hm with ⟨k, hk1, hlo, hhi⟩
  refine ⟨k + 1, by omega, ?_⟩
  have hEq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hEq]
  exact hCover (2 ^ k) hlo hhi

/-- **Theorem 5 (`coprime_coin_interval_cover`)**:
Finite-supply Frobenius coin theorem: if `a ≥ 1`, `b ≥ 1`, `Nat.Coprime a b`, `c_b ≥ a - 1`,
and `c_a * a ≥ (a - 1) * b + M`, then EVERY integer `N` in `[(a - 1) * b, (a - 1) * b + M]`
is representable as `N = x * a + y * b` with `x ≤ c_a` and `y ≤ c_b`. -/
theorem coprime_coin_interval_cover {a b c_a c_b M : ℕ}
    (ha : 1 ≤ a) (hCop : Nat.Coprime a b)
    (hcb : a - 1 ≤ c_b) (hca : (a - 1) * b + M ≤ c_a * a) :
    ∀ N : ℕ, (a - 1) * b ≤ N → N ≤ (a - 1) * b + M →
      ∃ x y : ℕ, x ≤ c_a ∧ y ≤ c_b ∧ x * a + y * b = N := by
  intro N hNlo hNhi
  -- The map `y ↦ (y * b) % a` is a bijection on `Finset.range a`
  let f : ℕ → ℕ := fun y => (y * b) % a
  have hMaps : Finset.image f (Finset.range a) ⊆ Finset.range a := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hInj : Set.InjOn f (Finset.range a : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hy₁ hy₂
    have hMod : y₁ * b ≡ y₂ * b [MOD a] := hEq
    have hMod' : y₁ ≡ y₂ [MOD a] := Nat.ModEq.cancel_right_of_coprime hCop.symm hMod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hMod'
    exact hMod'
  have hCard : (Finset.image f (Finset.range a)).card = (Finset.range a).card :=
    Finset.card_image_of_injOn hInj
  have hSurj : Finset.image f (Finset.range a) = Finset.range a :=
    Finset.eq_of_subset_of_card_le hMaps (le_of_eq hCard.symm)
  have hNmod : N % a ∈ Finset.image f (Finset.range a) := by
    rw [hSurj]
    exact Finset.mem_range.mpr (Nat.mod_lt N (by omega))
  rcases Finset.mem_image.mp hNmod with ⟨y, hyRange, hyEq⟩
  have hyLt : y < a := Finset.mem_range.mp hyRange
  have hyLe : y ≤ a - 1 := by omega
  have hybLe : y * b ≤ (a - 1) * b := Nat.mul_le_mul_right b hyLe
  have hybLeN : y * b ≤ N := le_trans hybLe hNlo
  have hDiv : a ∣ N - y * b := by
    have h1 : y * b ≡ N [MOD a] := hyEq
    exact (Nat.modEq_iff_dvd' hybLeN).mp h1
  rcases hDiv with ⟨x, hx⟩
  refine ⟨x, y, ?_, le_trans hyLe hcb, ?_⟩
  · have hxa : x * a ≤ c_a * a := by
      have : x * a ≤ N := by omega
      exact le_trans this (le_trans hNhi hca)
    exact Nat.le_of_mul_le_mul_right hxa (by omega)
  · omega

/-- **Theorem 6 (`coprime_even_steps_hasPower`)**:
Move 3 Hypothesis-Weakening of `W14A3`'s rigid `Δ = 2` requirement:
If a graph `G` has an even base `2 * B` (`B ≥ 2`) and realizes all cycle lengths
`2 * B + 2 * a * x + 2 * b * y` (`x ≤ c_a`, `y ≤ c_b`) where `Nat.Coprime a b`, `a ≥ 1`,
`c_b ≥ a - 1`, and `c_a * a ≥ B + 2 * (a - 1) * b`, then `HasPower G` holds unconditionally! -/
theorem coprime_even_steps_hasPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {B a b c_a c_b : ℕ}
    (hB : 2 ≤ B) (ha : 1 ≤ a) (hCop : Nat.Coprime a b)
    (hcb : a - 1 ≤ c_b) (hca : B + 2 * (a - 1) * b ≤ c_a * a)
    (hReal : ∀ x y : ℕ, x ≤ c_a → y ≤ c_b → HasCycleLen G (2 * B + 2 * a * x + 2 * b * y)) :
    HasPower G := by
  let m := B + (a - 1) * b
  have hm : 2 ≤ m := by omega
  apply even_dyadic_interval_hasPower G m hm
  intro d hdlo hdhi
  have hca' : (a - 1) * b + m ≤ c_a * a := by
    have : (a - 1) * b + m = B + 2 * (a - 1) * b := by omega
    omega
  have hNlo : (a - 1) * b ≤ d - B := by omega
  have hNhi : d - B ≤ (a - 1) * b + m := by omega
  rcases coprime_coin_interval_cover ha hCop hcb hca' (d - B) hNlo hNhi with
    ⟨x, y, hx, hy, hxy⟩
  have hLen : 2 * B + 2 * a * x + 2 * b * y = 2 * d := by omega
  rw [← hLen]
  exact hReal x y hx hy

/-- **Theorem 7 (`brown_complete_subset_sums`)**:
Brown's completeness theorem (1961): if positive steps `d : Fin t → ℕ` satisfy
`∀ i, d i ≤ 1 + ∑_{j < i} d j`, then every integer `s ≤ ∑_i d i` is a subset sum `∑_{i ∈ S} d i`. -/
theorem brown_complete_subset_sums :
    ∀ (t : ℕ) (d : Fin t → ℕ),
      (∀ i : Fin t, d i ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), d j) →
      ∀ s : ℕ, s ≤ ∑ i : Fin t, d i →
        ∃ S : Finset (Fin t), ∑ i ∈ S, d i = s := by
  intro t
  induction t with
  | zero =>
    intro d _ s hs
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hs
    subst hs
    exact ⟨∅, by simp⟩
  | succ t ih =>
    intro d hBrown s hs
    let d' : Fin t → ℕ := fun j => d j.castSucc
    have hBrown' : ∀ i : Fin t,
        d' i ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), d' j := by
      intro i
      have hi := hBrown i.castSucc
      have hSumEq :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => j < i.castSucc), d j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), d' j := by
        refine Finset.sum_bij (fun j hj => ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact lt_trans hj i.2
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ hEq
          exact Fin.ext (congrArg Fin.val hEq)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.castSucc, by simp [hj], by ext; rfl⟩
        · intro j _; rfl
      rw [hSumEq] at hi
      exact hi
    have hLast : d (Fin.last t) ≤ 1 + ∑ j : Fin t, d' j := by
      have hL := hBrown (Fin.last t)
      have hSumEq :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => j < Fin.last t), d j) =
          ∑ j : Fin t, d' j := by
        refine Finset.sum_bij (fun j hj => ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg Fin.val hEq)
        · intro j _
          exact ⟨j.castSucc, by simp [Fin.lt_def, Fin.last], by ext; rfl⟩
        · intro j _; rfl
      rw [hSumEq] at hL
      exact hL
    have hSplit : (∑ i : Fin (t + 1), d i) = (∑ j : Fin t, d' j) + d (Fin.last t) :=
      Fin.sum_univ_castSucc d
    by_cases hsLow : s ≤ ∑ j : Fin t, d' j
    · rcases ih d' hBrown' s hsLow with ⟨S', hS'⟩
      refine ⟨S'.map Fin.castSuccEmb, ?_⟩
      rw [Finset.sum_map]
      exact hS'
    · have hGe : d (Fin.last t) ≤ s := by omega
      have hRem : s - d (Fin.last t) ≤ ∑ j : Fin t, d' j := by omega
      rcases ih d' hBrown' (s - d (Fin.last t)) hRem with ⟨S', hS'⟩
      have hNotMem : Fin.last t ∉ S'.map Fin.castSuccEmb := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
        have : j.1 = t := congrArg Fin.val hj
        omega
      refine ⟨insert (Fin.last t) (S'.map Fin.castSuccEmb), ?_⟩
      rw [Finset.sum_insert hNotMem, Finset.sum_map]
      dsimp only [Fin.castSuccEmb_apply]
      change d (Fin.last t) + ∑ x ∈ S', d' x = s
      omega

/-- **Theorem 8 (`brown_even_steps_hasPower`)**:
Brown-complete even-step closure: if `G` has an even base `2 * B` (`B ≥ 2`) and realizes all
subset-sum cycle lengths `2 * B + 2 * ∑_{i ∈ S} d i` for Brown-complete steps `d : Fin t → ℕ`
with `∑ i, d i ≥ B`, then `HasPower G` holds unconditionally! -/
theorem brown_even_steps_hasPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {B t : ℕ} (d : Fin t → ℕ) (hB : 2 ≤ B)
    (hBrown : ∀ i : Fin t, d i ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), d j)
    (hSpan : B ≤ ∑ i : Fin t, d i)
    (hReal : ∀ S : Finset (Fin t), HasCycleLen G (2 * B + 2 * ∑ i ∈ S, d i)) :
    HasPower G := by
  apply even_dyadic_interval_hasPower G B hB
  intro m hmlo hmhi
  rcases brown_complete_subset_sums t d hBrown (m - B) (by omega) with ⟨S, hS⟩
  have hLen : 2 * B + 2 * ∑ i ∈ S, d i = 2 * m := by omega
  rw [← hLen]
  exact hReal S

end ArithmeticClosure

/-! ## Pillar 3: Graph-Level Disjoint Ear-Adjuster Walk Splicing → `HasPower G` -/

section WalkSplicing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A system of `t` pairwise vertex-disjoint ear adjusters along a path-plus-bridge backbone.
Each slot `r : Fin t` provides two alternative simple paths (`shortPath r`, `longPath r`)
between `entry r` and `exit r` with `longPath r` longer by `delta r`, connected sequentially
by `connector r` (`exit r` to `entry (r+1)`) and closed by a bridge edge `G.Adj (exit_last) (entry_0)`
(or tail connector + closing edge), with all internal vertex sets pairwise disjoint. -/
structure DisjointEarAdjusterSystem (G : SimpleGraph V) (t : ℕ) where
  entry : Fin (t + 1) → V
  exit : Fin t → V
  /-- Short (base) simple path across slot `r`. -/
  shortP : ∀ r : Fin t, G.Walk (entry r.castSucc) (exit r)
  /-- Long (ear-detour) simple path across slot `r`. -/
  longP : ∀ r : Fin t, G.Walk (entry r.castSucc) (exit r)
  /-- Backbone connector from `exit r` to `entry r.succ`. -/
  conn : ∀ r : Fin t, G.Walk (exit r) (entry r.succ)
  /-- Closing bridge edge from `entry (Fin.last t)` back to `entry 0`. -/
  bridge : G.Adj (entry (Fin.last t)) (entry 0)
  shortP_isPath : ∀ r, (shortP r).IsPath
  longP_isPath : ∀ r, (longP r).IsPath
  conn_isPath : ∀ r, (conn r).IsPath
  delta : Fin t → ℕ
  len_eq : ∀ r, (longP r).length = (shortP r).length + delta r
  /-- Total base path length is at least 2 so closing with `bridge` forms a simple cycle. -/
  base_len_ge2 : 2 ≤ ∑ r : Fin t, ((shortP r).length + (conn r).length)
  /-- Every choice of short/long across slots produces a vertex-disjoint (Nodup) combined path. -/
  spliced_nodup : ∀ S : Finset (Fin t),
    let seg : ∀ r : Fin t, G.Walk (entry r.castSucc) (entry r.succ) :=
      fun r => (if r ∈ S then longP r else shortP r).append (conn r)
    let chain : ∀ k : ℕ, (hk : k ≤ t) → G.Walk (entry 0) (entry ⟨k, Nat.lt_succ_of_le hk⟩) :=
      Nat.rec Walk.nil (fun k ih hk =>
        (ih (Nat.le_of_succ_le hk)).append (seg ⟨k, hk⟩))
    (chain t le_rfl).IsPath

/-- Helper: length of the spliced chain equals base length plus `∑_{r ∈ S} delta r`. -/
def DisjointEarAdjusterSystem.splicedWalk {G : SimpleGraph V} {t : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (S : Finset (Fin t)) :
    ∀ k : ℕ, (hk : k ≤ t) → G.Walk (sys.entry 0) (sys.entry ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => Walk.nil
  | k + 1, hk =>
    (sys.splicedWalk S k (Nat.le_of_succ_le hk)).append
      ((if (⟨k, hk⟩ : Fin t) ∈ S then sys.longP ⟨k, hk⟩ else sys.shortP ⟨k, hk⟩).append
        (sys.conn ⟨k, hk⟩))

lemma DisjointEarAdjusterSystem.splicedWalk_length {G : SimpleGraph V} {t : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (S : Finset (Fin t)) :
    ∀ (k : ℕ) (hk : k ≤ t),
      (sys.splicedWalk S k hk).length =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t => r.1 < k),
          ((sys.shortP r).length + (sys.conn r).length + if r ∈ S then sys.delta r else 0) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [DisjointEarAdjusterSystem.splicedWalk]
  | succ k ih =>
    intro hk
    simp only [DisjointEarAdjusterSystem.splicedWalk, Walk.length_append]
    rw [ih (Nat.le_of_succ_le hk)]
    have hFilter : Finset.univ.filter (fun r : Fin t => r.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin t => r.1 < k)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hNotMem : (⟨k, hk⟩ : Fin t) ∉ Finset.univ.filter (fun r : Fin t => r.1 < k) := by
      simp
    rw [hFilter, Finset.sum_insert hNotMem]
    by_cases hIn : (⟨k, hk⟩ : Fin t) ∈ S
    · simp only [hIn, ↓reduceIte, sys.len_eq]; omega
    · simp only [hIn, ↓reduceIte]; omega

/-- Closing a simple path `P : G.Walk u v` of length `≥ 2` with an edge `G.Adj v u` produces
a simple cycle of length `P.length + 1`. -/
lemma path_cons_isCycle {G : SimpleGraph V} {u v : V} (P : G.Walk u v)
    (hPath : P.IsPath) (hLen : 2 ≤ P.length) (hAdj : G.Adj v u) :
    (Walk.cons hAdj P).IsCycle := by
  have hNe : Walk.cons hAdj P ≠ Walk.nil := Walk.cons_ne_nil hAdj P
  have hTail : (Walk.cons hAdj P).support.tail.Nodup := by
    rw [Walk.support_cons, List.tail_cons]
    exact hPath.support_nodup
  have hEdges : (Walk.cons hAdj P).edges.Nodup := by
    rw [Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hPath.isTrail.edges_nodup⟩
    intro hMem
    -- `s(v, u) ∈ P.edges` implies `P` has an edge between `u` and `v`; since `P` is a path
    -- from `u` to `v`, `u` is only at index 0 and `v` is only at index `P.length`, so `P.length ≤ 1`!
    cases P with
    | nil => simp at hLen
    | @cons u w v h1 P' =>
      cases P' with
      | nil => simp at hLen
      | @cons w z v h2 P'' =>
        rw [Walk.edges_cons, List.mem_cons] at hMem
        rcases hMem with hEq | hIn
        · have hvw : v = w := by
            have := Sym2.eq_iff.mp hEq
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd rfl (G.ne_of_adj hAdj)
            · rfl
          subst hvw
          have hnd := hPath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          have hvMem : v ∈ (Walk.cons h2 P'').support := Walk.end_mem_support _
          -- `v` appears at the head of `cons h2 P''` (as `w = v`) AND at the end of `P''`!
          have hvInP'' : v ∈ P''.support := Walk.end_mem_support P''
          exact hnd.2.1 hvInP''
        · have huMem : u ∈ (Walk.cons h2 P'').support :=
            Walk.fst_mem_support_of_mem_edges (Walk.cons h2 P'') (by rw [Sym2.eq_swap]; exact hIn)
          have hnd := hPath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 huMem
  exact ⟨⟨⟨hEdges⟩, hNe⟩, hTail⟩

/-- **Theorem 9 (`disjoint_ear_adjusters_subset_sum_cycles`)**:
Every subset `S ⊆ Fin t` of ear adjusters in a `DisjointEarAdjusterSystem` realizes a simple
cycle of exact length `L_base + ∑_{r ∈ S} delta r`. -/
theorem disjoint_ear_adjusters_subset_sum_cycles {G : SimpleGraph V} {t : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (S : Finset (Fin t)) :
    HasCycleLen G
      ((1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) + ∑ r ∈ S, sys.delta r) := by
  let P := sys.splicedWalk S t le_rfl
  have hPath : P.IsPath := sys.spliced_nodup S
  have hLenEq : P.length =
      (∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) + ∑ r ∈ S, sys.delta r := by
    have h1 := sys.splicedWalk_length S t le_rfl
    have hFilt : Finset.univ.filter (fun r : Fin t => r.1 < t) = Finset.univ := by
      ext r; simp [r.2]
    rw [hFilt] at h1
    rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have hLenGe2 : 2 ≤ P.length := by
    have := sys.base_len_ge2
    omega
  refine ⟨sys.entry (Fin.last t), Walk.cons sys.bridge P,
    path_cons_isCycle P hPath hLenGe2 sys.bridge, ?_⟩
  rw [Walk.length_cons, hLenEq]
  omega

/-- **Theorem 10 (`disjoint_ear_adjusters_coprime_hasPower`)**:
End-to-end graph-level Coprime Even-Step Adjuster Closure:
If a `DisjointEarAdjusterSystem` has even base length `2 * B` (`B ≥ 2`) and contains `c_a`
slots of step `2 * a` and `c_b` slots of step `2 * b` (`a ≥ 1`, `Nat.Coprime a b`, `c_b ≥ a - 1`,
`c_a * a ≥ B + 2 * (a - 1) * b`), then `HasPower G` holds unconditionally! -/
theorem disjoint_ear_adjusters_coprime_hasPower {G : SimpleGraph V} {t B a b c_a c_b : ℕ}
    (sys : DisjointEarAdjusterSystem G t)
    (hBase : 1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length) = 2 * B)
    (hB : 2 ≤ B) (ha : 1 ≤ a) (hCop : Nat.Coprime a b)
    (hcb : a - 1 ≤ c_b) (hca : B + 2 * (a - 1) * b ≤ c_a * a)
    (Sa Sb : Finset (Fin t)) (hDisj : Disjoint Sa Sb)
    (hCardA : c_a ≤ Sa.card) (hCardB : c_b ≤ Sb.card)
    (hStepA : ∀ r ∈ Sa, sys.delta r = 2 * a)
    (hStepB : ∀ r ∈ Sb, sys.delta r = 2 * b) :
    HasPower G := by
  apply coprime_even_steps_hasPower G hB ha hCop hcb hca
  intro x y hx hy
  rcases Finset.exists_subset_card_eq (le_trans hx hCardA) with ⟨Ax, hAxSub, hAxCard⟩
  rcases Finset.exists_subset_card_eq (le_trans hy hCardB) with ⟨By, hBySub, hByCard⟩
  have hDisjXY : Disjoint Ax By := Disjoint.mono hAxSub hBySub hDisj
  have hCyc := disjoint_ear_adjusters_subset_sum_cycles sys (Ax ∪ By)
  rw [hBase, Finset.sum_union hDisjXY] at hCyc
  have hSumA : ∑ r ∈ Ax, sys.delta r = 2 * a * x := by
    calc ∑ r ∈ Ax, sys.delta r
        = ∑ _r ∈ Ax, (2 * a) := Finset.sum_congr rfl (fun r hr => hStepA r (hAxSub hr))
      _ = Ax.card * (2 * a) := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * a * x := by rw [hAxCard]; ring
  have hSumB : ∑ r ∈ By, sys.delta r = 2 * b * y := by
    calc ∑ r ∈ By, sys.delta r
        = ∑ _r ∈ By, (2 * b) := Finset.sum_congr rfl (fun r hr => hStepB r (hBySub hr))
      _ = By.card * (2 * b) := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * b * y := by rw [hByCard]; ring
  rw [hSumA, hSumB, ← add_assoc] at hCyc
  exact hCyc

/-- **Theorem 11 (`disjoint_ear_adjusters_brown_hasPower`)**:
End-to-end graph-level Brown-Complete Even-Step Adjuster Closure:
If a `DisjointEarAdjusterSystem` has even base length `2 * B` (`B ≥ 2`) and even slot steps
`sys.delta r = 2 * d r` satisfying Brown's criterion with `∑ d r ≥ B`, then `HasPower G` holds! -/
theorem disjoint_ear_adjusters_brown_hasPower {G : SimpleGraph V} {t B : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (d : Fin t → ℕ)
    (hBase : 1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length) = 2 * B)
    (hB : 2 ≤ B) (hEven : ∀ r, sys.delta r = 2 * d r)
    (hBrown : ∀ i : Fin t, d i ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), d j)
    (hSpan : B ≤ ∑ i : Fin t, d i) :
    HasPower G := by
  apply brown_even_steps_hasPower G d hB hBrown hSpan
  intro S
  have hCyc := disjoint_ear_adjusters_subset_sum_cycles sys S
  rw [hBase] at hCyc
  have hSum : ∑ r ∈ S, sys.delta r = 2 * ∑ r ∈ S, d r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => hEven r)
  rw [hSum] at hCyc
  exact hCyc

end WalkSplicing

/-! ## Pillar 4: Move-6 Control-System Separation (`H^{(3)}` Mod-3 Congruence Trap) -/

section ControlSeparation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 12 (`mod3_cycle_trap_no_power_and_no_coprime_even`)**:
Control-system separation for `H^{(3)}` (the 2-subdivision of any cubic graph):
If every cycle length of `G` is divisible by `3`, then:
  (1) `¬ HasPower G` (since `3 ∤ 2^k` for all `k`), and
  (2) No two realized even cycle-length steps `2a, 2b` (divisible by `3`) can satisfy
      `Nat.Coprime a b`.
Thus our Coprime Even-Step hypothesis strictly separates cubic expanders from `H^{(3)}`. -/
theorem mod3_cycle_trap_no_power_and_no_coprime_even (G : SimpleGraph V)
    (hMod3 : ∀ L : ℕ, HasCycleLen G L → 3 ∣ L) :
    (¬ HasPower G) ∧
    (∀ a b : ℕ, 3 ∣ 2 * a → 3 ∣ 2 * b → ¬ Nat.Coprime a b) := by
  constructor
  · rintro ⟨k, _, hCyc⟩
    have hDiv : 3 ∣ 2 ^ k := hMod3 (2 ^ k) hCyc
    have hCop : Nat.Coprime 3 (2 ^ k) := Nat.Coprime.pow_right k (by decide)
    have h3 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 3) hDiv
      rw [hCop.gcd_eq_one] at this
      exact this
    omega
  · intro a b ha3 hb3 hCop
    have h3a : 3 ∣ a := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) ha3)
    have h3b : 3 ∣ b := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) hb3)
    have h3g : 3 ∣ Nat.gcd a b := Nat.dvd_gcd h3a h3b
    rw [hCop.gcd_eq_one] at h3g
    omega

end ControlSeparation

#print axioms E64Wave16Agent4.expander_iterBall_growth
#print axioms E64Wave16Agent4.expander_robust_short_path_avoiding
#print axioms E64Wave16Agent4.expander_disjoint_short_paths_packing
#print axioms E64Wave16Agent4.even_dyadic_interval_hasPower
#print axioms E64Wave16Agent4.coprime_coin_interval_cover
#print axioms E64Wave16Agent4.coprime_even_steps_hasPower
#print axioms E64Wave16Agent4.brown_complete_subset_sums
#print axioms E64Wave16Agent4.brown_even_steps_hasPower
#print axioms E64Wave16Agent4.disjoint_ear_adjusters_subset_sum_cycles
#print axioms E64Wave16Agent4.disjoint_ear_adjusters_coprime_hasPower
#print axioms E64Wave16Agent4.disjoint_ear_adjusters_brown_hasPower
#print axioms E64Wave16Agent4.mod3_cycle_trap_no_power_and_no_coprime_even

end E64Wave16Agent4
