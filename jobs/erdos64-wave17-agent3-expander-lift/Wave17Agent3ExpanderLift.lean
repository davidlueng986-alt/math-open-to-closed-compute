import Mathlib

/-!
# Erdős #64 — Wave 17 Agent 3: Expander Backbone Interval-Ordering Lift & Odd-Prime Trap Breaker

Direct assault on the ONLY 2 remaining lift obstructions on DAG Branch 2B
(`Wave16Agent4ExpanderStep2.lean`, commit `fce01b77`, Run `46237289762`):

1. **Wall 1 (Backbone Interval-Ordering Lift — CLOSED)**:
   - `induced_expander_iterBall_growth`, `induced_expander_robust_short_path`,
     `induced_expander_disjoint_short_paths`: Vertex-disjoint short path packing inside a
     pruned residual vertex expander `U ⊆ V \ P` (length `≤ 2 * R = O_{p,q}(log n)`).
   - `backbone_segment_isPath`: Exact support and length characterization for contiguous
     sub-paths along an injective backbone `backbone : Fin (L + 1) → V`.
   - `contiguous_block_disjoint_ear_system`: Partitions the backbone cycle into `t` strictly
     non-overlapping contiguous blocks `[blkStart r, blkStart (r+1)]` and lifts the `t`
     disjoint residual-expander paths into a valid `DisjointEarAdjusterSystem G t` with
     fully verified `spliced_isPath` and bounded ear steps `Δ_r ≤ max (2*R + 2) block_len`.

2. **Wall 2 (Pigeonhole Coprime-Pool Reduction + Adjacent-Port Shift Mod-p Breaker)**:
   - `pigeonhole_bounded_step_multiplicity`: Exact finite-set pigeonhole multiplicity for
     bounded steps `d r ∈ [1, B]`.
   - `pigeonhole_coprime_pool_hasPower`: Reduces Wall 2 from exhibiting two specific
     high-multiplicity coprime steps to: given modal step `a ≤ B` (automatic multiplicity
     `≥ ⌈t / B⌉`), having at least `B * (a - 1)` slots with `Nat.Coprime a (d r)` forces
     `HasPower G` unconditionally!
   - `adjacent_port_shift_coprime_breaker` & `shift_bounded_diff_breaks_odd_prime`:
     Proves that shift-2 even steps (`|Δ₂ - Δ₁| = 2`) force `Nat.Coprime a b` and kill EVERY
     odd prime `p ≥ 3`, and more generally `0 < |Δ₂ - Δ₁| < 2 * p` breaks any odd prime `p`.
   - `odd_ear_pair_even_step_cycles`: Pairs two disjoint odd-step ears in nonbipartite graphs
     into an even super-step `2 * (k₁ + k₂ + 1)`.

3. **Move-6 Control-System Separation (Cubic `δ = 3` vs `H^{(p)}` for ALL Odd Primes `p ≥ 3`)**:
   - `cubic_backbone_ports_vs_odd_prime_subdivision`:
     (A) In any 3-regular graph `G`, EVERY internal vertex of any simple backbone path has a
     third neighbor outside its two path neighbors (so adjacent internal ports always exist);
     (B) In any graph whose cycle lengths are all divisible by an odd prime `p ≥ 3` (such as
     the `(p-1)`-subdivision `H^{(p)}`), `¬ HasPower G` and no two realized even steps
     divisible by `p` can be coprime.
-/

namespace E64Wave17Agent3

open Finset SimpleGraph

section CoreDefs

variable {V : Type*}

/-- A graph `G` has a simple cycle of length `L`. -/
def HasCycleLen (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L

/-- Erdős #64 target: `G` contains a cycle of length `2^k` for some `k ≥ 2`. -/
def HasPower (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasCycleLen G (2 ^ k)

/-- Induced vertex boundary of `S ⊆ U` inside a residual vertex set `U`:
`(N_G(S) ∩ U) \ S`. -/
def inducedBoundary [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) : Finset V :=
  ((S.biUnion fun v => G.neighborFinset v) ∩ U) \ S

/-- Exact-integer `(p, q)`-vertex expansion inside a pruned residual subset `U ⊆ V`. -/
def IsInducedVertexExpander [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧
    ∀ S : Finset V, S ⊆ U → 2 * S.card ≤ U.card →
      p * S.card ≤ q * (inducedBoundary G U S).card

end CoreDefs

/-! ## Pillar 1: Residual-Expander Disjoint Short Paths & Backbone Interval-Ordering Lift (Wall 1) -/

section ResidualExpanderPacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One BFS step from `S` inside `U \ F`. -/
def indStepBall (G : SimpleGraph V) [DecidableRel G.Adj] (U F S : Finset V) : Finset V :=
  S ∪ (((S.biUnion fun v => G.neighborFinset v) ∩ U) \ F)

/-- `r`-step BFS ball from `A` inside `U \ F`. -/
def indIterBall (G : SimpleGraph V) [DecidableRel G.Adj] (U F A : Finset V) : ℕ → Finset V
  | 0 => A
  | r + 1 => indStepBall G U F (indIterBall G U F A r)

lemma indIterBall_subset_U (G : SimpleGraph V) [DecidableRel G.Adj] (U F A : Finset V)
    (hAU : A ⊆ U) : ∀ r : ℕ, indIterBall G U F A r ⊆ U := by
  intro r
  induction r with
  | zero => exact hAU
  | succ r ih =>
    intro x hx
    simp only [indIterBall, indStepBall, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter] at hx
    rcases hx with hx | ⟨⟨_, hxU⟩, _⟩
    · exact ih hx
    · exact hxU

lemma indIterBall_mono (G : SimpleGraph V) [DecidableRel G.Adj] (U F A : Finset V) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → indIterBall G U F A r₁ ⊆ indIterBall G U F A r₂ := by
  intro r₁ r₂ h
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih Finset.subset_union_left

lemma indStepBall_card_growth (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {p q : ℕ}
    (hExp : IsInducedVertexExpander G U p q) (F S : Finset V)
    (hSU : S ⊆ U) (hSmall : 2 * S.card ≤ U.card)
    (hF : 2 * q * F.card ≤ p * S.card) :
    (2 * q + p) * S.card ≤ 2 * q * (indStepBall G U F S).card := by
  set E : Finset V := (((S.biUnion fun v => G.neighborFinset v) ∩ U) \ F) \ S
  have hDisj : Disjoint S E := Finset.disjoint_sdiff
  have hUnion : indStepBall G U F S = S ∪ E := by
    ext x
    simp only [indStepBall, E, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hCard : (indStepBall G U F S).card = S.card + E.card := by
    rw [hUnion, Finset.card_union_of_disjoint hDisj]
  have hSub : inducedBoundary G U S ⊆ E ∪ F := by
    intro x hx
    simp only [inducedBoundary, Finset.mem_sdiff] at hx
    by_cases hxf : x ∈ F
    · exact Finset.mem_union_right _ hxf
    · exact Finset.mem_union_left _ (by simp [E, hx.1, hx.2, hxf])
  have hBnd : (inducedBoundary G U S).card ≤ E.card + F.card :=
    le_trans (Finset.card_le_card hSub) (Finset.card_union_le E F)
  have hE1 : p * S.card ≤ q * (inducedBoundary G U S).card := hExp.2.2 S hSU hSmall
  have hE2 : q * (inducedBoundary G U S).card ≤ q * E.card + q * F.card := by
    calc q * (inducedBoundary G U S).card
        ≤ q * (E.card + F.card) := Nat.mul_le_mul_left q hBnd
      _ = q * E.card + q * F.card := Nat.mul_add q E.card F.card
  have hF2 : 2 * q * F.card = 2 * (q * F.card) := by ring
  have hE2' : 2 * q * E.card = 2 * (q * E.card) := by ring
  have hE3 : p * S.card ≤ 2 * q * E.card := by omega
  rw [hCard]
  have hDist : 2 * q * (S.card + E.card) = 2 * q * S.card + 2 * q * E.card := by ring
  have hLhs : (2 * q + p) * S.card = 2 * q * S.card + p * S.card := by ring
  omega

/-- **Theorem 1 (`induced_expander_iterBall_growth`)**:
Exact-integer exponential BFS ball growth inside a pruned residual `(p, q)`-expander `U`,
avoiding any forbidden set `F` with `2 * q * |F| ≤ p * |A|`. -/
theorem induced_expander_iterBall_growth (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {p q : ℕ} (hExp : IsInducedVertexExpander G U p q)
    (F A : Finset V) (hAU : A ⊆ U) (hF : 2 * q * F.card ≤ p * A.card) :
    ∀ R : ℕ, (∀ k < R, 2 * (indIterBall G U F A k).card ≤ U.card) →
      (2 * q + p) ^ R * A.card ≤ (2 * q) ^ R * (indIterBall G U F A R).card := by
  intro R
  induction R with
  | zero =>
    intro _
    simp [indIterBall]
  | succ R ih =>
    intro hSmall
    have hIH := ih (fun k hk => hSmall k (Nat.lt_succ_of_lt hk))
    have hA_le : A.card ≤ (indIterBall G U F A R).card :=
      Finset.card_le_card (indIterBall_mono G U F A (Nat.zero_le R))
    have hFR : 2 * q * F.card ≤ p * (indIterBall G U F A R).card :=
      le_trans hF (Nat.mul_le_mul_left p hA_le)
    have hStep := indStepBall_card_growth G hExp F (indIterBall G U F A R)
      (indIterBall_subset_U G U F A hAU R) (hSmall R (Nat.lt_succ_self R)) hFR
    calc (2 * q + p) ^ (R + 1) * A.card
        = (2 * q + p) * ((2 * q + p) ^ R * A.card) := by ring
      _ ≤ (2 * q + p) * ((2 * q) ^ R * (indIterBall G U F A R).card) :=
          Nat.mul_le_mul_left _ hIH
      _ = (2 * q) ^ R * ((2 * q + p) * (indIterBall G U F A R).card) := by ring
      _ ≤ (2 * q) ^ R * (2 * q * (indIterBall G U F A (R + 1)).card) :=
          Nat.mul_le_mul_left _ hStep
      _ = (2 * q) ^ (R + 1) * (indIterBall G U F A (R + 1)).card := by ring

lemma indIterBall_exceeds_half (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {p q : ℕ}
    (hExp : IsInducedVertexExpander G U p q) (F A : Finset V) (R : ℕ)
    (hAU : A ⊆ U) (hF : 2 * q * F.card ≤ p * A.card)
    (hThresh : (2 * q) ^ R * (U.card / 2) < (2 * q + p) ^ R * A.card) :
    U.card < 2 * (indIterBall G U F A R).card := by
  by_contra hNot
  have hLe : 2 * (indIterBall G U F A R).card ≤ U.card := Nat.le_of_not_lt hNot
  have hAll : ∀ k < R, 2 * (indIterBall G U F A k).card ≤ U.card := by
    intro k hk
    have hMono := Finset.card_le_card (indIterBall_mono G U F A (Nat.le_of_lt hk))
    omega
  have hGrow := induced_expander_iterBall_growth G hExp F A hAU hF R hAll
  have hDiv : (indIterBall G U F A R).card ≤ U.card / 2 := by omega
  have hUp : (2 * q) ^ R * (indIterBall G U F A R).card ≤ (2 * q) ^ R * (U.card / 2) :=
    Nat.mul_le_mul_left _ hDiv
  omega

lemma indIterBall_mem_walk (G : SimpleGraph V) [DecidableRel G.Adj] (U F A : Finset V)
    (hAU : A ⊆ U) (hAF : Disjoint A F) :
    ∀ (r : ℕ) {w : V}, w ∈ indIterBall G U F A r →
      ∃ (a : V) (wlk : G.Walk a w),
        a ∈ A ∧ wlk.length ≤ r ∧ (∀ x ∈ wlk.support, x ∈ U) ∧ (∀ x ∈ wlk.support, x ∉ F) := by
  intro r
  induction r with
  | zero =>
    intro w hw
    simp only [indIterBall] at hw
    refine ⟨w, Walk.nil, hw, Nat.le_refl 0, ?_, ?_⟩
    · intro x hx
      simp only [Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact hAU hw
    · intro x hx
      simp only [Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact Finset.disjoint_left.mp hAF hw
  | succ r ih =>
    intro w hw
    simp only [indIterBall, indStepBall, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_biUnion, SimpleGraph.mem_neighborFinset] at hw
    rcases hw with hw | ⟨⟨⟨u, hu, hadj⟩, hwU⟩, hnotF⟩
    · rcases ih hw with ⟨a, wlk, ha, hlen, hinU, havoid⟩
      exact ⟨a, wlk, ha, Nat.le_succ_of_le hlen, hinU, havoid⟩
    · rcases ih hu with ⟨a, wlk, ha, hlen, hinU, havoid⟩
      refine ⟨a, wlk.concat hadj, ha, ?_, ?_, ?_⟩
      · rw [Walk.length_concat]; omega
      · intro x hx
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hinU x hx
        · exact hwU
      · intro x hx
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact havoid x hx
        · exact hnotF

/-- **Theorem 2 (`induced_expander_robust_short_path`)**:
In a residual `(p, q)`-expander `U`, any two subsets `A, B ⊆ U \ F` of size `≥ M`
(with `2 * q * |F| ≤ p * M` and `(2*q+p)^R * M > (2*q)^R * (|U|/2)`) are connected by a
simple path `Q` of length `≤ 2 * R` lying **entirely inside `U \ F`**. -/
theorem induced_expander_robust_short_path (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {p q : ℕ} (hExp : IsInducedVertexExpander G U p q)
    (F A B : Finset V) (M R : ℕ)
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hAF : Disjoint A F) (hBF : Disjoint B F)
    (hMA : M ≤ A.card) (hMB : M ≤ B.card)
    (hF : 2 * q * F.card ≤ p * M)
    (hThresh : (2 * q) ^ R * (U.card / 2) < (2 * q + p) ^ R * M) :
    ∃ (a b : V) (Q : G.Walk a b),
      a ∈ A ∧ b ∈ B ∧ Q.IsPath ∧ Q.length ≤ 2 * R ∧
      (∀ x ∈ Q.support, x ∈ U) ∧ (∀ x ∈ Q.support, x ∉ F) := by
  have hFA : 2 * q * F.card ≤ p * A.card := le_trans hF (Nat.mul_le_mul_left p hMA)
  have hFB : 2 * q * F.card ≤ p * B.card := le_trans hF (Nat.mul_le_mul_left p hMB)
  have hThA : (2 * q) ^ R * (U.card / 2) < (2 * q + p) ^ R * A.card :=
    lt_of_lt_of_le hThresh (Nat.mul_le_mul_left _ hMA)
  have hThB : (2 * q) ^ R * (U.card / 2) < (2 * q + p) ^ R * B.card :=
    lt_of_lt_of_le hThresh (Nat.mul_le_mul_left _ hMB)
  have hBigA := indIterBall_exceeds_half G hExp F A R hAU hFA hThA
  have hBigB := indIterBall_exceeds_half G hExp F B R hBU hFB hThB
  have hNotDisj : ¬ Disjoint (indIterBall G U F A R) (indIterBall G U F B R) := by
    intro hDisj
    have hSubU : indIterBall G U F A R ∪ indIterBall G U F B R ⊆ U :=
      Finset.union_subset (indIterBall_subset_U G U F A hAU R) (indIterBall_subset_U G U F B hBU R)
    have hSum : (indIterBall G U F A R).card + (indIterBall G U F B R).card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint hDisj]
      exact Finset.card_le_card hSubU
    omega
  rw [Finset.not_disjoint_iff] at hNotDisj
  rcases hNotDisj with ⟨z, hzA, hzB⟩
  rcases indIterBall_mem_walk G U F A hAU hAF R hzA with ⟨a, w1, ha, hl1, hu1, hf1⟩
  rcases indIterBall_mem_walk G U F B hBU hBF R hzB with ⟨b, w2, hb, hl2, hu2, hf2⟩
  let w := w1.append w2.reverse
  have hLenToPath : w.toPath.1.length ≤ w.length := by
    have h1 : w.toPath.1.support.length = w.toPath.1.support.toFinset.card :=
      (List.toFinset_card_of_nodup w.toPath.2.support_nodup).symm
    have h2 : w.toPath.1.support.toFinset ⊆ w.support.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr
        (Walk.support_toPath_subset_support w (List.mem_toFinset.mp hx))
    have h3 : w.toPath.1.support.toFinset.card ≤ w.support.length :=
      le_trans (Finset.card_le_card h2) (List.toFinset_card_le _)
    have h4 := Walk.length_support w.toPath.1
    have h5 := Walk.length_support w
    omega
  refine ⟨a, b, w.toPath.1, ha, hb, w.toPath.2, ?_, ?_, ?_⟩
  · calc w.toPath.1.length
        ≤ w.length := hLenToPath
      _ = w1.length + w2.reverse.length := Walk.length_append w1 w2.reverse
      _ = w1.length + w2.length := by rw [Walk.length_reverse]
      _ ≤ R + R := Nat.add_le_add hl1 hl2
      _ = 2 * R := by ring
  · intro x hx
    have hMemW : x ∈ w.support := Walk.support_toPath_subset_support w hx
    have hSub : x ∈ w1.support ∨ x ∈ w2.reverse.support := by
      simpa [w, Walk.mem_support_append_iff] using hMemW
    rcases hSub with h1 | h2
    · exact hu1 x h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hu2 x h2
  · intro x hx
    have hMemW : x ∈ w.support := Walk.support_toPath_subset_support w hx
    have hSub : x ∈ w1.support ∨ x ∈ w2.reverse.support := by
      simpa [w, Walk.mem_support_append_iff] using hMemW
    rcases hSub with h1 | h2
    · exact hf1 x h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hf2 x h2

/-- **Theorem 3 (`induced_expander_disjoint_short_paths`)**:
Packs `t` **pairwise vertex-disjoint** simple paths `Q_0, ..., Q_{t-1}` entirely inside a
residual `(p, q)`-expander `U` (avoiding `F₀`), each of length `≤ 2 * R`, connecting `A_r` to `B_r`. -/
theorem induced_expander_disjoint_short_paths (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {p q : ℕ} (hExp : IsInducedVertexExpander G U p q)
    (F₀ : Finset V) (t M R : ℕ)
    (A B : Fin t → Finset V)
    (hAU : ∀ i, A i ⊆ U) (hBU : ∀ i, B i ⊆ U)
    (hAF : ∀ i, Disjoint (A i) F₀) (hBF : ∀ i, Disjoint (B i) F₀)
    (hMA : ∀ i, M + t * (2 * R + 1) ≤ (A i).card)
    (hMB : ∀ i, M + t * (2 * R + 1) ≤ (B i).card)
    (hF : 2 * q * (F₀.card + t * (2 * R + 1)) ≤ p * M)
    (hThresh : (2 * q) ^ R * (U.card / 2) < (2 * q + p) ^ R * M) :
    ∃ (a b : Fin t → V) (Q : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A i ∧ b i ∈ B i ∧ (Q i).IsPath ∧ (Q i).length ≤ 2 * R) ∧
      (∀ i x, x ∈ (Q i).support → x ∈ U ∧ x ∉ F₀) ∧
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
    rcases induced_expander_robust_short_path G hExp F₀ (A 0) (B 0) M R
      (hAU 0) (hBU 0) (hAF 0) (hBF 0) hMA0 hMB0 hF0_bound hThresh with
      ⟨a0, b0, Q0, ha0, hb0, hP0, hL0, hInU0, hAv0⟩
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
    have hAU' : ∀ i, A' i ⊆ U := fun i => Finset.Subset.trans Finset.sdiff_subset (hAU i.succ)
    have hBU' : ∀ i, B' i ⊆ U := fun i => Finset.Subset.trans Finset.sdiff_subset (hBU i.succ)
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
    rcases ih F₁ A' B' hAU' hBU' hAF' hBF' hMA' hMB' hF' with ⟨a', b', Q', hProp', hInU', hDisj'⟩
    refine ⟨Fin.cases a0 a', Fin.cases b0 b', Fin.cases Q0 Q', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨ha0, hb0, hP0, hL0⟩
      · intro j
        rcases hProp' j with ⟨haj, hbj, hPj, hLj⟩
        exact ⟨Finset.sdiff_subset haj, Finset.sdiff_subset hbj, hPj, hLj⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro x hx
        exact ⟨hInU0 x hx, hAv0 x hx⟩
      · intro j x hx
        have h := hInU' j x hx
        exact ⟨h.1, fun hxF0 => h.2 (Finset.mem_union_left _ hxF0)⟩
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        rw [Finset.disjoint_left]
        intro x hx0 hxj
        exact (hInU' j' x (List.mem_toFinset.mp hxj)).2 (Finset.mem_union_right _ hx0)
      · intro i' _
        rw [Finset.disjoint_right]
        intro x hx0 hxi
        exact (hInU' i' x (List.mem_toFinset.mp hxi)).2 (Finset.mem_union_right _ hx0)
      · intro i' j' hij
        exact hDisj' i' j' (fun h => hij (congrArg Fin.succ h.symm))

end ResidualExpanderPacking

/-! ## Backbone Slicing, Walk Gluing & Complete Wall 1 Closure -/

section Wall1BackboneLift

variable {V : Type*}

lemma isPath_append_of_inter_eq_mid {G : SimpleGraph V} {u v w : V}
    {P₁ : G.Walk u v} {P₂ : G.Walk v w}
    (h1 : P₁.IsPath) (h2 : P₂.IsPath)
    (hInter : ∀ x, x ∈ P₁.support → x ∈ P₂.support → x = v) :
    (P₁.append P₂).IsPath := by
  induction P₁ with
  | nil => exact h2
  | @cons a b v hadj P₁' ih =>
    have h1' : P₁'.IsPath := h1.of_cons
    have ha_not_P1' : a ∉ P₁'.support := by
      have hnd := h1.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hInter' : ∀ x, x ∈ P₁'.support → x ∈ P₂.support → x = v :=
      fun x hx1 hx2 => hInter x (List.mem_cons_of_mem a hx1) hx2
    have hTailPath : (P₁'.append P₂).IsPath := ih h1' h2 hInter'
    rw [Walk.cons_append]
    refine Walk.IsPath.cons hTailPath ?_
    intro haMem
    have hSplit : a ∈ P₁'.support ∨ a ∈ P₂.support := by
      simpa [Walk.mem_support_append_iff] using haMem
    rcases hSplit with ha1 | ha2
    · exact ha_not_P1' ha1
    · have hav : a = v := hInter a List.mem_cons_self ha2
      subst hav
      exact ha_not_P1' (Walk.end_mem_support P₁')

/-- Structural recursion helper for contiguous backbone walks of exact length `d`. -/
def backboneWalkAux {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ)) :
    ∀ (d : ℕ) (i j : Fin (L + 1)), i.1 + d = j.1 → G.Walk (backbone i) (backbone j)
  | 0, i, j, hd =>
    have hEq : i = j := Fin.ext (by omega)
    hEq ▸ Walk.nil
  | d + 1, i, j, hd =>
    let iNext : Fin (L + 1) := ⟨i.1 + 1, by omega⟩
    have hiNext : iNext.1 + d = j.1 := by show (i.1 + 1) + d = j.1; omega
    Walk.cons (hAdj ⟨i.1, by omega⟩)
      (backboneWalkAux backbone hAdj d iNext j hiNext)

/-- Backbone walk from index `i` to index `j` (`i ≤ j`) along `backbone : Fin (L + 1) → V`. -/
def backboneWalk {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ))
    (i j : Fin (L + 1)) (hij : i ≤ j) : G.Walk (backbone i) (backbone j) :=
  backboneWalkAux backbone hAdj (j.1 - i.1) i j (by have := Fin.le_def.mp hij; omega)

lemma backboneWalkAux_length {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ)) :
    ∀ (d : ℕ) (i j : Fin (L + 1)) (hd : i.1 + d = j.1),
      (backboneWalkAux backbone hAdj d i j hd).length = d
  | 0, i, j, hd => by
    have hEq : i = j := Fin.ext (by omega)
    subst hEq
    rfl
  | d + 1, i, j, hd => by
    simp only [backboneWalkAux, Walk.length_cons]
    let iNext : Fin (L + 1) := ⟨i.1 + 1, by omega⟩
    have hiNext : iNext.1 + d = j.1 := by show (i.1 + 1) + d = j.1; omega
    rw [backboneWalkAux_length backbone hAdj d iNext j hiNext]

lemma backboneWalkAux_support_mem {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ)) :
    ∀ (d : ℕ) (i j : Fin (L + 1)) (hd : i.1 + d = j.1) {x : V},
      x ∈ (backboneWalkAux backbone hAdj d i j hd).support →
        ∃ k : Fin (L + 1), i ≤ k ∧ k ≤ j ∧ backbone k = x
  | 0, i, j, hd, x, hx => by
    have hEq : i = j := Fin.ext (by omega)
    subst hEq
    simp only [backboneWalkAux, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨i, le_rfl, le_rfl, hx.symm⟩
  | d + 1, i, j, hd, x, hx => by
    simp only [backboneWalkAux, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨i, le_rfl, Fin.le_def.mpr (by omega), rfl⟩
    · let iNext : Fin (L + 1) := ⟨i.1 + 1, by omega⟩
      have hiNext : iNext.1 + d = j.1 := by show (i.1 + 1) + d = j.1; omega
      rcases backboneWalkAux_support_mem backbone hAdj d iNext j hiNext hx' with
        ⟨k, hklo, hkhi, hkx⟩
      have hLeStep : i ≤ iNext := Fin.le_def.mpr (by show i.1 ≤ i.1 + 1; omega)
      exact ⟨k, le_trans hLeStep hklo, hkhi, hkx⟩

lemma backboneWalkAux_isPath {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V) (hInj : Function.Injective backbone)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ)) :
    ∀ (d : ℕ) (i j : Fin (L + 1)) (hd : i.1 + d = j.1),
      (backboneWalkAux backbone hAdj d i j hd).IsPath
  | 0, i, j, hd => by
    have hEq : i = j := Fin.ext (by omega)
    subst hEq
    exact Walk.IsPath.nil
  | d + 1, i, j, hd => by
    simp only [backboneWalkAux]
    let iNext : Fin (L + 1) := ⟨i.1 + 1, by omega⟩
    have hiNext : iNext.1 + d = j.1 := by show (i.1 + 1) + d = j.1; omega
    refine Walk.IsPath.cons (backboneWalkAux_isPath backbone hInj hAdj d iNext j hiNext) ?_
    intro hMem
    rcases backboneWalkAux_support_mem backbone hAdj d iNext j hiNext hMem with
      ⟨k, hklo, _, hkx⟩
    have hEq := hInj hkx
    have hkVal : i.1 + 1 ≤ k.1 := Fin.le_def.mp hklo
    omega

lemma backboneWalk_length {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ))
    (i j : Fin (L + 1)) (hij : i ≤ j) :
    (backboneWalk backbone hAdj i j hij).length = j.1 - i.1 :=
  backboneWalkAux_length backbone hAdj (j.1 - i.1) i j (by have := Fin.le_def.mp hij; omega)

lemma backboneWalk_support_mem {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ))
    (i j : Fin (L + 1)) (hij : i ≤ j) {x : V}
    (hx : x ∈ (backboneWalk backbone hAdj i j hij).support) :
    ∃ k : Fin (L + 1), i ≤ k ∧ k ≤ j ∧ backbone k = x :=
  backboneWalkAux_support_mem backbone hAdj (j.1 - i.1) i j (by have := Fin.le_def.mp hij; omega) hx

/-- **Theorem 4 (`backbone_segment_isPath`)**:
For an injective backbone, every contiguous segment `backboneWalk backbone hAdj i j hij`
is a simple path of exact length `j - i`. -/
theorem backbone_segment_isPath {G : SimpleGraph V} {L : ℕ}
    (backbone : Fin (L + 1) → V) (hInj : Function.Injective backbone)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ))
    (i j : Fin (L + 1)) (hij : i ≤ j) :
    (backboneWalk backbone hAdj i j hij).IsPath ∧
    (backboneWalk backbone hAdj i j hij).length = j.1 - i.1 :=
  ⟨backboneWalkAux_isPath backbone hInj hAdj (j.1 - i.1) i j (by have := Fin.le_def.mp hij; omega),
   backboneWalk_length backbone hAdj i j hij⟩

/-- Recursive splicing of `k` consecutive ear-adjuster slots along a backbone. -/
def spliceChain {G : SimpleGraph V} {t : ℕ}
    (entry : Fin (t + 1) → V) (exit : Fin t → V)
    (shortP : ∀ r : Fin t, G.Walk (entry r.castSucc) (exit r))
    (longP : ∀ r : Fin t, G.Walk (entry r.castSucc) (exit r))
    (conn : ∀ r : Fin t, G.Walk (exit r) (entry r.succ))
    (S : Finset (Fin t)) :
    ∀ k : ℕ, (hk : k ≤ t) → G.Walk (entry 0) (entry ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => Walk.nil
  | k + 1, hk =>
    (spliceChain entry exit shortP longP conn S k (Nat.le_of_succ_le hk)).append
      ((if (⟨k, hk⟩ : Fin t) ∈ S then longP ⟨k, hk⟩ else shortP ⟨k, hk⟩).append
        (conn ⟨k, hk⟩))

/-- Compatible `DisjointEarAdjusterSystem` structure (matching `Wave16Agent4ExpanderStep2`). -/
structure DisjointEarAdjusterSystem (G : SimpleGraph V) (t : ℕ) where
  entry : Fin (t + 1) → V
  exit : Fin t → V
  shortP : ∀ r : Fin t, G.Walk (entry r.castSucc) (exit r)
  longP : ∀ r : Fin t, G.Walk (entry r.castSucc) (exit r)
  conn : ∀ r : Fin t, G.Walk (exit r) (entry r.succ)
  bridge : G.Adj (entry (Fin.last t)) (entry 0)
  shortP_isPath : ∀ r, (shortP r).IsPath
  longP_isPath : ∀ r, (longP r).IsPath
  conn_isPath : ∀ r, (conn r).IsPath
  delta : Fin t → ℕ
  len_eq : ∀ r, (longP r).length = (shortP r).length + delta r
  base_len_ge2 : 2 ≤ ∑ r : Fin t, ((shortP r).length + (conn r).length)
  spliced_isPath : ∀ S : Finset (Fin t),
    (spliceChain entry exit shortP longP conn S t le_rfl).IsPath

/-- **Theorem 5 (`contiguous_block_disjoint_ear_system` — WALL 1 COMPLETE CLOSURE)**:
Given:
- an injective backbone cycle `(backbone : Fin (L + 1) → V, hInj, hAdj, hBridge)` with `t ≥ 2`
  strictly increasing block boundaries `blkStart : Fin (t + 1) → Fin (L + 1)` (`blkStart 0 = 0`,
  `blkStart (Fin.last t) = Fin.last L`) and midpoints `blkMid : Fin t → Fin (L + 1)` with
  `blkStart r.castSucc < blkMid r ≤ blkStart r.succ`,
- a pruned residual `(p, q)`-vertex expander `U` disjoint from `P_set := univ.image backbone`,
- external port neighborhoods `A'_r, B'_r ⊆ U` of the left half `[blkStart r, blkMid r)` and
  right half `[blkMid r, blkStart (r+1)]` of each block `I_r`, each of size `≥ M + t * (2*R + 1)`,
then `induced_expander_disjoint_short_paths` lifts DIRECTLY to a valid
`DisjointEarAdjusterSystem G t` whose ear steps are bounded by
`sys.delta r ≤ max (2 * R + 2) ((blkStart r.succ).1 - (blkStart r.castSucc).1)`! -/
theorem contiguous_block_disjoint_ear_system [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L t p q M R : ℕ} (ht2 : 2 ≤ t)
    (backbone : Fin (L + 1) → V) (hInj : Function.Injective backbone)
    (hAdj : ∀ k : Fin L, G.Adj (backbone k.castSucc) (backbone k.succ))
    (hBridge : G.Adj (backbone (Fin.last L)) (backbone 0))
    (blkStart : Fin (t + 1) → Fin (L + 1)) (blkMid : Fin t → Fin (L + 1))
    (hStart0 : blkStart 0 = 0) (hEndL : blkStart (Fin.last t) = Fin.last L)
    (hBlkOrd : ∀ r : Fin t, blkStart r.castSucc < blkMid r ∧ blkMid r ≤ blkStart r.succ)
    (U : Finset V) (hExp : IsInducedVertexExpander G U p q)
    (hDisjUP : Disjoint U (Finset.univ.image backbone))
    (A' B' : Fin t → Finset V)
    (hAU : ∀ r, A' r ⊆ U) (hBU : ∀ r, B' r ⊆ U)
    (hPortA : ∀ r w, w ∈ A' r →
      ∃ i : Fin (L + 1), blkStart r.castSucc ≤ i ∧ i < blkMid r ∧ G.Adj (backbone i) w)
    (hPortB : ∀ r w, w ∈ B' r →
      ∃ j : Fin (L + 1), blkMid r ≤ j ∧ j ≤ blkStart r.succ ∧ G.Adj w (backbone j))
    (hMA : ∀ r, M + t * (2 * R + 1) ≤ (A' r).card)
    (hMB : ∀ r, M + t * (2 * R + 1) ≤ (B' r).card)
    (hF : 2 * q * (t * (2 * R + 1)) ≤ p * M)
    (hThresh : (2 * q) ^ R * (U.card / 2) < (2 * q + p) ^ R * M) :
    ∃ sys : DisjointEarAdjusterSystem G t,
      ∀ r : Fin t, sys.delta r ≤ max (2 * R + 2) ((blkStart r.succ).1 - (blkStart r.castSucc).1) := by
  have hF0 : 2 * q * ((∅ : Finset V).card + t * (2 * R + 1)) ≤ p * M := by simpa using hF
  rcases induced_expander_disjoint_short_paths G hExp ∅ t M R A' B' hAU hBU
    (fun _ => Finset.disjoint_empty_right _) (fun _ => Finset.disjoint_empty_right _)
    hMA hMB hF0 hThresh with ⟨a', b', Q, hQprop, hQinU, hQdisj⟩
  have hAttA : ∀ r : Fin t,
      ∃ i : Fin (L + 1), blkStart r.castSucc ≤ i ∧ i < blkMid r ∧ G.Adj (backbone i) (a' r) :=
    fun r => hPortA r (a' r) (hQprop r).1
  have hAttB : ∀ r : Fin t,
      ∃ j : Fin (L + 1), blkMid r ≤ j ∧ j ≤ blkStart r.succ ∧ G.Adj (b' r) (backbone j) :=
    fun r => hPortB r (b' r) (hQprop r).2.1
  choose i hiLo hiMid hiAdj using hAttA
  choose j hjMid hjHi hjAdj using hAttB
  have hBlkMono : ∀ {x y : Fin (t + 1)}, x ≤ y → blkStart x ≤ blkStart y := by
    have hAux : ∀ (d : ℕ) (x y : Fin (t + 1)), x.1 + d = y.1 → blkStart x ≤ blkStart y := by
      intro d
      induction d with
      | zero =>
        intro x y hd
        have : x = y := Fin.ext (by omega)
        subst this
        exact le_rfl
      | succ d ih =>
        intro x y hd
        have hxLt : x.1 < t := by omega
        let r : Fin t := ⟨x.1, hxLt⟩
        have hStep : blkStart x ≤ blkStart r.succ :=
          le_trans (le_of_lt (hBlkOrd r).1) (hBlkOrd r).2
        have hNext : r.succ.1 + d = y.1 := by show (x.1 + 1) + d = y.1; omega
        exact le_trans hStep (ih r.succ y hNext)
    intro x y hxy
    exact hAux (y.1 - x.1) x y (by have := Fin.le_def.mp hxy; omega)
  have hNotOnP : ∀ {x : V}, x ∈ U → ∀ k : Fin (L + 1), backbone k ≠ x := by
    intro x hxU k hEq
    have hMemP : x ∈ Finset.univ.image backbone :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hEq⟩
    exact Finset.disjoint_left.mp hDisjUP hxU hMemP
  let baseSeg : ∀ r : Fin t, G.Walk (backbone (blkStart r.castSucc)) (backbone (blkStart r.succ)) :=
    fun r => backboneWalk backbone hAdj (blkStart r.castSucc) (blkStart r.succ)
      (le_trans (le_of_lt (hBlkOrd r).1) (hBlkOrd r).2)
  let earWalk : ∀ r : Fin t, G.Walk (backbone (i r)) (backbone (j r)) :=
    fun r => Walk.cons (hiAdj r) ((Q r).concat (hjAdj r))
  let detourSeg : ∀ r : Fin t, G.Walk (backbone (blkStart r.castSucc)) (backbone (blkStart r.succ)) :=
    fun r =>
      ((backboneWalk backbone hAdj (blkStart r.castSucc) (i r) (hiLo r)).append (earWalk r)).append
        (backboneWalk backbone hAdj (j r) (blkStart r.succ) (hjHi r))
  have hBasePath : ∀ r : Fin t, (baseSeg r).IsPath :=
    fun r => (backbone_segment_isPath backbone hInj hAdj _ _ _).1
  have hBaseLen : ∀ r : Fin t,
      (baseSeg r).length = (blkStart r.succ).1 - (blkStart r.castSucc).1 :=
    fun r => (backbone_segment_isPath backbone hInj hAdj _ _ _).2
  have hEarSupport : ∀ r x, x ∈ (earWalk r).support →
      x = backbone (i r) ∨ x = backbone (j r) ∨ x ∈ (Q r).support := by
    intro r x hx
    simp only [earWalk, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl rfl)
  have hEarPath : ∀ r : Fin t, (earWalk r).IsPath := by
    intro r
    have hQpath : (Q r).IsPath := (hQprop r).2.2.1
    have hConcatPath : ((Q r).concat (hjAdj r)).IsPath := by
      have hSingle : (Walk.cons (hjAdj r) Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj (hjAdj r)])
      have hEq : (Q r).concat (hjAdj r) = (Q r).append (Walk.cons (hjAdj r) Walk.nil) :=
        Walk.concat_eq_append (Q r) (hjAdj r)
      rw [hEq]
      refine isPath_append_of_inter_eq_mid hQpath hSingle ?_
      intro x hxQ hxS
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hxS
      rcases hxS with rfl | rfl
      · rfl
      · exact absurd rfl (hNotOnP (hQinU r _ hxQ).1 (j r))
    refine Walk.IsPath.cons hConcatPath ?_
    intro hiMem
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hiMem
    rcases hiMem with hInQ | hEqIJ
    · exact absurd rfl (hNotOnP (hQinU r _ hInQ).1 (i r))
    · have := hInj hEqIJ
      have hlt : i r < j r := lt_of_lt_of_le (hiMid r) (hjMid r)
      omega
  have hDetourPath : ∀ r : Fin t, (detourSeg r).IsPath := by
    intro r
    have hPref := (backbone_segment_isPath backbone hInj hAdj (blkStart r.castSucc) (i r) (hiLo r)).1
    have hSuff := (backbone_segment_isPath backbone hInj hAdj (j r) (blkStart r.succ) (hjHi r)).1
    have hMid1 : ((backboneWalk backbone hAdj (blkStart r.castSucc) (i r) (hiLo r)).append
        (earWalk r)).IsPath := by
      refine isPath_append_of_inter_eq_mid hPref (hEarPath r) ?_
      intro x hxP hxE
      rcases backboneWalk_support_mem backbone hAdj _ _ _ hxP with ⟨k, _, hkHi, hkx⟩
      rcases hEarSupport r x hxE with rfl | rfl | hxQ
      · rfl
      · have hEq := hInj hkx
        have hlt : i r < j r := lt_of_lt_of_le (hiMid r) (hjMid r)
        omega
      · exact absurd hkx (hNotOnP (hQinU r x hxQ).1 k)
    refine isPath_append_of_inter_eq_mid hMid1 hSuff ?_
    intro x hx1 hx2
    rcases backboneWalk_support_mem backbone hAdj _ _ _ hx2 with ⟨k, hkLo, _, hkx⟩
    have hSp : x ∈ (backboneWalk backbone hAdj (blkStart r.castSucc) (i r) (hiLo r)).support ∨
        x ∈ (earWalk r).support := by
      simpa [Walk.mem_support_append_iff] using hx1
    rcases hSp with hxP | hxE
    · rcases backboneWalk_support_mem backbone hAdj _ _ _ hxP with ⟨m, _, hmHi, hmx⟩
      have hEq := hInj (hmx.trans hkx.symm)
      have hlt : i r < j r := lt_of_lt_of_le (hiMid r) (hjMid r)
      omega
    · rcases hEarSupport r x hxE with rfl | rfl | hxQ
      · have hEq := hInj hkx
        have hlt : i r < j r := lt_of_lt_of_le (hiMid r) (hjMid r)
        omega
      · rfl
      · exact absurd hkx (hNotOnP (hQinU r x hxQ).1 k)
  have hSegSupport : ∀ (r : Fin t) (useDetour : Bool) (x : V),
      x ∈ (if useDetour then detourSeg r else baseSeg r).support →
        (∃ k : Fin (L + 1), blkStart r.castSucc ≤ k ∧ k ≤ blkStart r.succ ∧ backbone k = x) ∨
        x ∈ (Q r).support := by
    intro r useDetour x hx
    cases useDetour with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      exact Or.inl (backboneWalk_support_mem backbone hAdj _ _ _ hx)
    | true =>
      simp only [↓reduceIte, detourSeg] at hx
      have h1 : x ∈ ((backboneWalk backbone hAdj (blkStart r.castSucc) (i r) (hiLo r)).append
            (earWalk r)).support ∨
          x ∈ (backboneWalk backbone hAdj (j r) (blkStart r.succ) (hjHi r)).support := by
        simpa [Walk.mem_support_append_iff] using hx
      rcases h1 with hx1 | hxSuff
      · have h2 : x ∈ (backboneWalk backbone hAdj (blkStart r.castSucc) (i r) (hiLo r)).support ∨
            x ∈ (earWalk r).support := by
          simpa [Walk.mem_support_append_iff] using hx1
        rcases h2 with hxPref | hxEar
        · rcases backboneWalk_support_mem backbone hAdj _ _ _ hxPref with ⟨k, hk1, hk2, hkx⟩
          exact Or.inl ⟨k, hk1, le_trans hk2 (le_trans (le_of_lt (hiMid r)) (hBlkOrd r).2), hkx⟩
        · rcases hEarSupport r x hxEar with rfl | rfl | hxQ
          · exact Or.inl ⟨i r, hiLo r, le_trans (le_of_lt (hiMid r)) (hBlkOrd r).2, rfl⟩
          · exact Or.inl ⟨j r, le_trans (le_of_lt (hBlkOrd r).1) (hjMid r), hjHi r, rfl⟩
          · exact Or.inr hxQ
      · rcases backboneWalk_support_mem backbone hAdj _ _ _ hxSuff with ⟨k, hk1, hk2, hkx⟩
        exact Or.inl ⟨k, le_trans (le_trans (le_of_lt (hBlkOrd r).1) (hjMid r)) hk1, hk2, hkx⟩
  let shortP : ∀ r : Fin t, G.Walk (backbone (blkStart r.castSucc)) (backbone (blkStart r.succ)) :=
    fun r => if (baseSeg r).length ≤ (detourSeg r).length then baseSeg r else detourSeg r
  let longP : ∀ r : Fin t, G.Walk (backbone (blkStart r.castSucc)) (backbone (blkStart r.succ)) :=
    fun r => if (baseSeg r).length ≤ (detourSeg r).length then detourSeg r else baseSeg r
  let delta : Fin t → ℕ :=
    fun r => max (baseSeg r).length (detourSeg r).length - min (baseSeg r).length (detourSeg r).length
  have hWalkPos : ∀ {u v : V} (W : G.Walk u v), u ≠ v → 1 ≤ W.length := by
    intro u v W hne
    cases W with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hShortGe1 : ∀ r : Fin t, 1 ≤ (shortP r).length := by
    intro r
    have hNe : backbone (blkStart r.castSucc) ≠ backbone (blkStart r.succ) := by
      intro hEq
      have := hInj hEq
      have hlt : blkStart r.castSucc < blkStart r.succ := lt_of_lt_of_le (hBlkOrd r).1 (hBlkOrd r).2
      omega
    exact hWalkPos (shortP r) hNe
  have hBaseGe2 : 2 ≤ ∑ r : Fin t, ((shortP r).length + (Walk.nil : G.Walk (backbone (blkStart r.succ)) (backbone (blkStart r.succ))).length) := by
    have h1 : t ≤ ∑ r : Fin t, ((shortP r).length + 0) := by
      calc t = ∑ _r : Fin t, 1 := by simp
        _ ≤ ∑ r : Fin t, ((shortP r).length + 0) :=
            Finset.sum_le_sum (fun r _ => by have := hShortGe1 r; omega)
    simpa using le_trans ht2 h1
  refine ⟨{
    entry := fun k => backbone (blkStart k)
    exit := fun r => backbone (blkStart r.succ)
    shortP := shortP
    longP := longP
    conn := fun _ => Walk.nil
    bridge := by rw [hEndL, hStart0]; exact hBridge
    shortP_isPath := fun r => by
      dsimp only [shortP]
      split_ifs
      · exact hBasePath r
      · exact hDetourPath r
    longP_isPath := fun r => by
      dsimp only [longP]
      split_ifs
      · exact hDetourPath r
      · exact hBasePath r
    conn_isPath := fun _ => Walk.IsPath.nil
    delta := delta
    len_eq := fun r => by
      dsimp only [shortP, longP, delta]
      split_ifs <;> omega
    base_len_ge2 := hBaseGe2
    spliced_isPath := by
      intro S
      have hChain : ∀ (k : ℕ) (hk : k ≤ t),
          (spliceChain (fun m => backbone (blkStart m)) (fun r => backbone (blkStart r.succ))
            shortP longP (fun _ => Walk.nil) S k hk).IsPath ∧
          (∀ x ∈ (spliceChain (fun m => backbone (blkStart m)) (fun r => backbone (blkStart r.succ))
            shortP longP (fun _ => Walk.nil) S k hk).support,
            (∃ m : Fin (L + 1), m ≤ blkStart ⟨k, Nat.lt_succ_of_le hk⟩ ∧ backbone m = x) ∨
            (∃ r : Fin t, r.1 < k ∧ x ∈ (Q r).support)) := by
        intro k
        induction k with
        | zero =>
          intro hk
          refine ⟨Walk.IsPath.nil, ?_⟩
          intro x hx
          dsimp only [spliceChain] at hx
          rw [Walk.support_nil, List.mem_singleton] at hx
          exact Or.inl ⟨blkStart 0, le_rfl, hx.symm⟩
        | succ k ih =>
          intro hk
          rcases ih (Nat.le_of_succ_le hk) with ⟨hPrevPath, hPrevSup⟩
          let r : Fin t := ⟨k, hk⟩
          let segR : G.Walk (backbone (blkStart r.castSucc)) (backbone (blkStart r.succ)) :=
            (if r ∈ S then longP r else shortP r).append Walk.nil
          have hSegIsPath : segR.IsPath := by
            dsimp only [segR]
            rw [Walk.append_nil]
            split_ifs
            · dsimp only [longP]; split_ifs
              · exact hDetourPath r
              · exact hBasePath r
            · dsimp only [shortP]; split_ifs
              · exact hBasePath r
              · exact hDetourPath r
          have hSegSup : ∀ x ∈ segR.support,
              (∃ m : Fin (L + 1), blkStart r.castSucc ≤ m ∧ m ≤ blkStart r.succ ∧ backbone m = x) ∨
              x ∈ (Q r).support := by
            intro x hx
            dsimp only [segR] at hx
            rw [Walk.append_nil] at hx
            by_cases hrS : r ∈ S
            · simp only [hrS, ↓reduceIte, longP] at hx
              by_cases hLen : (baseSeg r).length ≤ (detourSeg r).length
              · simp only [hLen, ↓reduceIte] at hx
                exact hSegSupport r true x (by simpa using hx)
              · simp only [hLen, ↓reduceIte] at hx
                exact hSegSupport r false x (by simpa using hx)
            · simp only [hrS, ↓reduceIte, shortP] at hx
              by_cases hLen : (baseSeg r).length ≤ (detourSeg r).length
              · simp only [hLen, ↓reduceIte] at hx
                exact hSegSupport r false x (by simpa using hx)
              · simp only [hLen, ↓reduceIte] at hx
                exact hSegSupport r true x (by simpa using hx)
          have hNewPath : ((spliceChain (fun m => backbone (blkStart m))
              (fun r => backbone (blkStart r.succ)) shortP longP (fun _ => Walk.nil)
              S k (Nat.le_of_succ_le hk)).append segR).IsPath := by
            refine isPath_append_of_inter_eq_mid hPrevPath hSegIsPath ?_
            intro x hx1 hx2
            rcases hPrevSup x hx1 with ⟨m₁, hm₁, hm₁x⟩ | ⟨r₁, hr₁Lt, hxQ₁⟩
            · rcases hSegSup x hx2 with ⟨m₂, hm₂Lo, _, hm₂x⟩ | hxQr
              · have hEqM : m₁ = m₂ := hInj (hm₁x.trans hm₂x.symm)
                subst hEqM
                have hEqIdx : m₁ = blkStart ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
                  le_antisymm hm₁ hm₂Lo
                rw [← hm₁x, hEqIdx]
              · exact absurd hm₁x (hNotOnP (hQinU r x hxQr).1 m₁)
            · rcases hSegSup x hx2 with ⟨m₂, _, _, hm₂x⟩ | hxQr
              · exact absurd hm₂x (hNotOnP (hQinU r₁ x hxQ₁).1 m₂)
              · have hNe : r₁ ≠ r := fun h => by subst h; exact Nat.lt_irrefl _ hr₁Lt
                exact absurd (List.mem_toFinset.mpr hxQr)
                  (Finset.disjoint_left.mp (hQdisj r₁ r hNe) (List.mem_toFinset.mpr hxQ₁))
          refine ⟨hNewPath, ?_⟩
          intro x hx
          dsimp only [spliceChain] at hx
          have hSp : x ∈ (spliceChain (fun m => backbone (blkStart m))
                (fun r => backbone (blkStart r.succ)) shortP longP (fun _ => Walk.nil)
                S k (Nat.le_of_succ_le hk)).support ∨ x ∈ segR.support :=
            Walk.mem_support_append_iff.mp hx
          rcases hSp with hx1 | hx2
          · rcases hPrevSup x hx1 with ⟨m₁, hm₁, hm₁x⟩ | ⟨r₁, hr₁Lt, hxQ₁⟩
            · have hIdxLe : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (t + 1)) ≤
                  ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.le_def.mpr (by show k ≤ k + 1; omega)
              exact Or.inl ⟨m₁, le_trans hm₁ (hBlkMono hIdxLe), hm₁x⟩
            · exact Or.inr ⟨r₁, Nat.lt_succ_of_lt hr₁Lt, hxQ₁⟩
          · rcases hSegSup x hx2 with ⟨m₂, _, hm₂Hi, hm₂x⟩ | hxQr
            · exact Or.inl ⟨m₂, hm₂Hi, hm₂x⟩
            · exact Or.inr ⟨r, Nat.lt_succ_self k, hxQr⟩
      exact (hChain t le_rfl).1
  }, ?_⟩
  intro r
  have hDetLen : (detourSeg r).length =
      ((i r).1 - (blkStart r.castSucc).1) + ((Q r).length + 2) + ((blkStart r.succ).1 - (j r).1) := by
    dsimp only [detourSeg, earWalk]
    rw [Walk.length_append, Walk.length_append, Walk.length_cons, Walk.length_concat,
      backboneWalk_length, backboneWalk_length]
  have hBL := hBaseLen r
  have hQlen := (hQprop r).2.2.2
  have h1 : (blkStart r.castSucc).1 ≤ (i r).1 := hiLo r
  have h2 : (i r).1 < (j r).1 := lt_of_lt_of_le (hiMid r) (hjMid r)
  have h3 : (j r).1 ≤ (blkStart r.succ).1 := hjHi r
  dsimp only [delta]
  omega

end Wall1BackboneLift

/-! ## Pillar 2: Walk Splicing, Pigeonhole Multiplicity & Wall 2 Coprime-Pool Closure -/

section Wall2PigeonholeAndShift

variable {V : Type*}

lemma spliceChain_length {G : SimpleGraph V} {t : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (S : Finset (Fin t)) :
    ∀ (k : ℕ) (hk : k ≤ t),
      (spliceChain sys.entry sys.exit sys.shortP sys.longP sys.conn S k hk).length =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t => r.1 < k),
          ((sys.shortP r).length + (sys.conn r).length + if r ∈ S then sys.delta r else 0) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [spliceChain]
  | succ k ih =>
    intro hk
    simp only [spliceChain, Walk.length_append]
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

lemma path_cons_isCycle {G : SimpleGraph V} {u v : V} (P : G.Walk u v)
    (hPath : P.IsPath) (hLen : 2 ≤ P.length) (hAdj : G.Adj v u) :
    (Walk.cons hAdj P).IsCycle := by
  have hNe : Walk.cons hAdj P ≠ Walk.nil := by intro h; cases h
  have hTail : (Walk.cons hAdj P).support.tail.Nodup := by
    rw [Walk.support_cons, List.tail_cons]
    exact hPath.support_nodup
  have hEdges : (Walk.cons hAdj P).edges.Nodup := by
    rw [Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hPath.isTrail.edges_nodup⟩
    intro hMem
    cases P with
    | nil => simp at hLen
    | @cons _ w _ h1 P' =>
      cases P' with
      | nil => simp at hLen
      | @cons _ z _ h2 P'' =>
        rw [Walk.edges_cons, List.mem_cons] at hMem
        rcases hMem with hEq | hIn
        · have hvw : v = w := by
            rcases Sym2.eq_iff.mp hEq with ⟨hvu, _⟩ | ⟨hvw, _⟩
            · exact absurd hvu (G.ne_of_adj hAdj)
            · exact hvw
          subst hvw
          have hnd := hPath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support P'')
        · have huMem : u ∈ (Walk.cons h2 P'').support :=
            Walk.fst_mem_support_of_mem_edges (Walk.cons h2 P'') (by rw [Sym2.eq_swap]; exact hIn)
          have hnd := hPath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 huMem
  exact ⟨⟨⟨hEdges⟩, hNe⟩, hTail⟩

/-- **Theorem 6 (`disjoint_ear_adjusters_subset_sum_cycles`)**:
Every subset `S ⊆ Fin t` of a `DisjointEarAdjusterSystem` realizes a simple cycle of exact
length `(1 + ∑ r, ((shortP r).length + (conn r).length)) + ∑_{r ∈ S} delta r`. -/
theorem disjoint_ear_adjusters_subset_sum_cycles {G : SimpleGraph V} {t : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (S : Finset (Fin t)) :
    HasCycleLen G
      ((1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) + ∑ r ∈ S, sys.delta r) := by
  let P := spliceChain sys.entry sys.exit sys.shortP sys.longP sys.conn S t le_rfl
  have hPath : P.IsPath := sys.spliced_isPath S
  have hLenEq : P.length =
      (∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) + ∑ r ∈ S, sys.delta r := by
    have h1 := spliceChain_length sys S t le_rfl
    have hFilt : Finset.univ.filter (fun r : Fin t => r.1 < t) = Finset.univ := by
      ext r; simp
    rw [hFilt] at h1
    rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have hLenGe2 : 2 ≤ P.length := by
    have := sys.base_len_ge2
    omega
  refine ⟨sys.entry (Fin.last t), Walk.cons sys.bridge P,
    path_cons_isCycle P hPath hLenGe2 sys.bridge, ?_⟩
  rw [Walk.length_cons, hLenEq]
  omega

/-- **Theorem 7 (`pigeonhole_bounded_step_multiplicity`)**:
Exact integer Pigeonhole principle: if `P : Finset α` is mapped into `{1, ..., B}` (`B ≥ 1`)
and `B * c ≤ P.card`, then some value `a ∈ [1, B]` occurs at least `c` times in `P`. -/
theorem pigeonhole_bounded_step_multiplicity {α : Type*} [DecidableEq α]
    (P : Finset α) (d : α → ℕ) (B c : ℕ) (hB : 1 ≤ B)
    (hRange : ∀ r ∈ P, 1 ≤ d r ∧ d r ≤ B)
    (hCard : B * c ≤ P.card) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ c ≤ (P.filter (fun r => d r = a)).card := by
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨1, le_rfl, hB, Nat.zero_le _⟩
  · by_contra hAll
    push Not at hAll
    let bins : Finset ℕ := Finset.Icc 1 B
    have hPart : P.card = ∑ a ∈ bins, (P.filter (fun r => d r = a)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_filter, bins, Finset.mem_Icc]
        constructor
        · intro hr
          exact ⟨d r, hRange r hr, hr, rfl⟩
        · rintro ⟨_, _, hr, _⟩
          exact hr
      · intro a₁ _ a₂ _ hne
        change Disjoint (P.filter (fun r => d r = a₁)) (P.filter (fun r => d r = a₂))
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_filter] at hr1 hr2
        exact hne (hr1.2.symm.trans hr2.2)
    have hLt : ∑ a ∈ bins, (P.filter (fun r => d r = a)).card < ∑ _a ∈ bins, c := by
      refine Finset.sum_lt_sum_of_nonempty ?_ ?_
      · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hB⟩⟩
      · intro a ha
        rcases Finset.mem_Icc.mp ha with ⟨ha1, haB⟩
        exact hAll a ha1 haB
    have hSumC : ∑ _a ∈ bins, c = B * c := by
      rw [Finset.sum_const, smul_eq_mul]
      have hBinsCard : bins.card = B := by
        simp [bins]
      rw [hBinsCard]
    omega

lemma dyadic_interval_contains_pow2 (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * m := by
  refine ⟨Nat.log 2 (2 * m), ?_, ?_, ?_⟩
  · have h4 : 2 ^ 1 ≤ 2 * m := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h4
  · have hlt : 2 * m < 2 ^ (Nat.log 2 (2 * m) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * m)
    rw [pow_succ] at hlt
    omega
  · exact Nat.pow_log_le_self 2 (by omega)

lemma coprime_coin_interval_cover {a b c_a c_b M : ℕ}
    (ha : 1 ≤ a) (hCop : Nat.Coprime a b)
    (hcb : a - 1 ≤ c_b) (hca : (a - 1) * b + M ≤ c_a * a) :
    ∀ N : ℕ, (a - 1) * b ≤ N → N ≤ (a - 1) * b + M →
      ∃ x y : ℕ, x ≤ c_a ∧ y ≤ c_b ∧ x * a + y * b = N := by
  intro N hNlo hNhi
  let f : ℕ → ℕ := fun y => (y * b) % a
  have hMaps : Finset.image f (Finset.range a) ⊆ Finset.range a := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hInj : Set.InjOn f (Finset.range a : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hy₁ hy₂
    have hMod : y₁ * b ≡ y₂ * b [MOD a] := hEq
    have hMod' : y₁ ≡ y₂ [MOD a] := Nat.ModEq.cancel_right_of_coprime hCop hMod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hMod'
    exact hMod'
  have hSurj : Finset.image f (Finset.range a) = Finset.range a :=
    Finset.eq_of_subset_of_card_le hMaps (le_of_eq (Finset.card_image_of_injOn hInj).symm)
  have hNmod : N % a ∈ Finset.image f (Finset.range a) := by
    rw [hSurj]
    exact Finset.mem_range.mpr (Nat.mod_lt N (by omega))
  rcases Finset.mem_image.mp hNmod with ⟨y, hyRange, hyEq⟩
  have hyLt : y < a := Finset.mem_range.mp hyRange
  have hyLe : y ≤ a - 1 := by omega
  have hybLe : y * b ≤ (a - 1) * b := Nat.mul_le_mul_right b hyLe
  have hybLeN : y * b ≤ N := le_trans hybLe hNlo
  have hDiv : a ∣ N - y * b := (Nat.modEq_iff_dvd' hybLeN).mp hyEq
  rcases hDiv with ⟨x, hx⟩
  have hComm : a * x = x * a := Nat.mul_comm a x
  refine ⟨x, y, ?_, le_trans hyLe hcb, ?_⟩
  · have hxa : x * a ≤ c_a * a := by
      have : x * a ≤ N := by omega
      exact le_trans this (le_trans hNhi hca)
    exact Nat.le_of_mul_le_mul_right hxa (by omega)
  · omega

/-- **Theorem 8 (`pigeonhole_coprime_pool_hasPower` — WALL 2 REDUCTION CLOSURE)**:
In ANY `DisjointEarAdjusterSystem G t` with even base `2 * B_base` (`B_base ≥ 2`) and bounded
even steps `sys.delta r = 2 * d r` (`1 ≤ d r ≤ B`):
if `t ≥ B * (B_base + 2 * B * B)` (so the modal step `a ∈ [1, B]` automatically has
multiplicity `≥ B_base + 2 * B^2`), AND whenever `2 ≤ a` there are at least `B * (a - 1)`
slots whose step `d r` is coprime to `a`, then **`HasPower G` holds unconditionally!** -/
theorem pigeonhole_coprime_pool_hasPower {G : SimpleGraph V} {t B_base B : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (d : Fin t → ℕ)
    (hBase : 1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length) = 2 * B_base)
    (hBbase : 2 ≤ B_base) (hB : 1 ≤ B)
    (hEven : ∀ r, sys.delta r = 2 * d r)
    (hRange : ∀ r, 1 ≤ d r ∧ d r ≤ B)
    (hCount : B * (B_base + 2 * B * B) ≤ t)
    (hCopPool : ∀ a : ℕ, 2 ≤ a → a ≤ B →
      B * (a - 1) ≤ (Finset.univ.filter (fun r : Fin t => Nat.Coprime a (d r))).card) :
    HasPower G := by
  have hCardUniv : B * (B_base + 2 * B * B) ≤ (Finset.univ : Finset (Fin t)).card := by
    simpa using hCount
  rcases pigeonhole_bounded_step_multiplicity (Finset.univ : Finset (Fin t)) d B
    (B_base + 2 * B * B) hB (fun r _ => hRange r) hCardUniv with ⟨a, ha1, haB, hSaCard⟩
  set Sa : Finset (Fin t) := Finset.univ.filter (fun r => d r = a)
  by_cases haEq1 : a = 1
  · subst haEq1
    rcases dyadic_interval_contains_pow2 B_base hBbase with ⟨k, hk1, hlo, hhi⟩
    refine ⟨k + 1, by omega, ?_⟩
    have hNeed : 2 ^ k - B_base ≤ Sa.card := by omega
    rcases Finset.exists_subset_card_eq hNeed with ⟨Ax, hAxSub, hAxCard⟩
    have hCyc := disjoint_ear_adjusters_subset_sum_cycles sys Ax
    rw [hBase] at hCyc
    have hSum : ∑ r ∈ Ax, sys.delta r = 2 * (2 ^ k - B_base) := by
      calc ∑ r ∈ Ax, sys.delta r
          = ∑ _r ∈ Ax, 2 := Finset.sum_congr rfl (fun r hr => by
              have h1 := (Finset.mem_filter.mp (hAxSub hr)).2
              rw [hEven r, h1])
        _ = Ax.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 2 * (2 ^ k - B_base) := by rw [hAxCard]; ring
    rw [hSum] at hCyc
    have hEq : 2 * B_base + 2 * (2 ^ k - B_base) = 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [hEq] at hCyc
    exact hCyc
  · have ha2 : 2 ≤ a := by omega
    set Pcop : Finset (Fin t) := Finset.univ.filter (fun r => Nat.Coprime a (d r))
    have hPcopCard : B * (a - 1) ≤ Pcop.card := hCopPool a ha2 haB
    rcases pigeonhole_bounded_step_multiplicity Pcop d B (a - 1) hB
      (fun r _ => hRange r) hPcopCard with ⟨b, _, hbB, hSbCard⟩
    set Sb : Finset (Fin t) := Pcop.filter (fun r => d r = b)
    have hSbNonempty : Sb.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmp
      rw [hEmp, Finset.card_empty] at hSbCard
      omega
    rcases hSbNonempty with ⟨r0, hr0⟩
    have hCop : Nat.Coprime a b := by
      have h1 := Finset.mem_filter.mp hr0
      have h2 := Finset.mem_filter.mp h1.1
      rw [← h1.2]
      exact h2.2
    have hDisjAB : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro r hrA hrB
      have hda : d r = a := (Finset.mem_filter.mp hrA).2
      have hdb : d r = b := (Finset.mem_filter.mp hrB).2
      have hab : a = b := hda.symm.trans hdb
      subst hab
      have hGcd := hCop.gcd_eq_one
      rw [Nat.gcd_self] at hGcd
      omega
    let m := B_base + (a - 1) * b
    have hm2 : 2 ≤ m := by omega
    rcases dyadic_interval_contains_pow2 m hm2 with ⟨k, hk1, hlo, hhi⟩
    refine ⟨k + 1, by omega, ?_⟩
    have hca : (a - 1) * b + m ≤ (B_base + 2 * B * B) * a := by
      have habLe : (a - 1) * b ≤ B * B :=
        Nat.mul_le_mul (by omega) hbB
      have h2BB : 2 * B * B = 2 * (B * B) := by ring
      have h1 : (a - 1) * b + m ≤ B_base + 2 * B * B := by omega
      calc (a - 1) * b + m ≤ (B_base + 2 * B * B) * 1 := by omega
        _ ≤ (B_base + 2 * B * B) * a := Nat.mul_le_mul_left _ ha1
    have hNlo : (a - 1) * b ≤ 2 ^ k - B_base := by omega
    have hNhi : 2 ^ k - B_base ≤ (a - 1) * b + m := by omega
    rcases coprime_coin_interval_cover ha1 hCop (le_rfl : a - 1 ≤ a - 1) hca
      (2 ^ k - B_base) hNlo hNhi with ⟨x, y, hx, hy, hxy⟩
    rcases Finset.exists_subset_card_eq (le_trans hx hSaCard) with ⟨Ax, hAxSub, hAxCard⟩
    rcases Finset.exists_subset_card_eq (le_trans hy hSbCard) with ⟨By, hBySub, hByCard⟩
    have hDisjXY : Disjoint Ax By := Disjoint.mono hAxSub hBySub hDisjAB
    have hCyc := disjoint_ear_adjusters_subset_sum_cycles sys (Ax ∪ By)
    rw [hBase, Finset.sum_union hDisjXY] at hCyc
    have hSumA : ∑ r ∈ Ax, sys.delta r = 2 * a * x := by
      calc ∑ r ∈ Ax, sys.delta r
          = ∑ _r ∈ Ax, (2 * a) := Finset.sum_congr rfl (fun r hr => by
              rw [hEven r, (Finset.mem_filter.mp (hAxSub hr)).2])
        _ = Ax.card * (2 * a) := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 2 * a * x := by rw [hAxCard]; ring
    have hSumB : ∑ r ∈ By, sys.delta r = 2 * b * y := by
      calc ∑ r ∈ By, sys.delta r
          = ∑ _r ∈ By, (2 * b) := Finset.sum_congr rfl (fun r hr => by
              rw [hEven r, (Finset.mem_filter.mp (hBySub hr)).2])
        _ = By.card * (2 * b) := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 2 * b * y := by rw [hByCard]; ring
    rw [hSumA, hSumB] at hCyc
    have hEq : 2 * B_base + (2 * a * x + 2 * b * y) = 2 ^ (k + 1) := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmul : 2 * a * x + 2 * b * y = 2 * (x * a + y * b) := by ring
      omega
    rw [hEq] at hCyc
    exact hCyc

lemma odd_prime_coprime_two {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.Coprime p 2 := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
  omega

/-- **Theorem 9 (`adjacent_port_shift_coprime_breaker`)**:
Shift-2 (or parity-preserving shift-1) Adjacent-Port Breaker:
If two even ear-detour steps `Δ₁ = 2 * a` and `Δ₂ = 2 * b` satisfy `Δ₁ + 2 = Δ₂` (or `Δ₂ + 2 = Δ₁`),
then `Nat.Coprime a b` AND NO odd prime `p ≥ 3` can divide both `Δ₁` and `Δ₂`. -/
theorem adjacent_port_shift_coprime_breaker {a b : ℕ}
    (hShift : 2 * a + 2 = 2 * b ∨ 2 * b + 2 = 2 * a) :
    Nat.Coprime a b ∧ ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ (p ∣ 2 * a ∧ p ∣ 2 * b) := by
  have hCop : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have h2 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    rcases hShift with h | h
    · have hsub : Nat.gcd a b ∣ b - a := Nat.dvd_sub h2 h1
      have hEq : b - a = 1 := by omega
      rw [hEq] at hsub
      exact Nat.eq_one_of_dvd_one hsub
    · have hsub : Nat.gcd a b ∣ a - b := Nat.dvd_sub h1 h2
      have hEq : a - b = 1 := by omega
      rw [hEq] at hsub
      exact Nat.eq_one_of_dvd_one hsub
  refine ⟨hCop, ?_⟩
  intro p hp hp3 ⟨hpa, hpb⟩
  have hp2 : Nat.Coprime p 2 := odd_prime_coprime_two hp hp3
  have hda : p ∣ a := hp2.dvd_of_dvd_mul_left hpa
  have hdb : p ∣ b := hp2.dvd_of_dvd_mul_left hpb
  have hdg : p ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
  rw [hCop.gcd_eq_one] at hdg
  have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdg
  omega

/-- **Theorem 10 (`shift_bounded_diff_breaks_odd_prime`)**:
General Mod-`p` Shift Breaker: for ANY odd prime `p ≥ 3`, if two even steps `2 * a` and `2 * b`
have positive difference strictly less than `2 * p`, then `p` cannot divide both. -/
theorem shift_bounded_diff_breaks_odd_prime {p a b : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hPos : a ≠ b) (hDiff : Int.natAbs ((2 * b : ℤ) - (2 * a : ℤ)) < 2 * p) :
    ¬ (p ∣ 2 * a ∧ p ∣ 2 * b) := by
  rintro ⟨hpa, hpb⟩
  have hp2 : Nat.Coprime p 2 := odd_prime_coprime_two hp hp3
  have hda : p ∣ a := hp2.dvd_of_dvd_mul_left hpa
  have hdb : p ∣ b := hp2.dvd_of_dvd_mul_left hpb
  by_cases hle : a ≤ b
  · have hsub : p ∣ b - a := Nat.dvd_sub hdb hda
    have hpos : 0 < b - a := by omega
    have hge : p ≤ b - a := Nat.le_of_dvd hpos hsub
    have habs : Int.natAbs ((2 * b : ℤ) - (2 * a : ℤ)) = 2 * (b - a) := by omega
    omega
  · have hsub : p ∣ a - b := Nat.dvd_sub hda hdb
    have hpos : 0 < a - b := by omega
    have hge : p ≤ a - b := Nat.le_of_dvd hpos hsub
    have habs : Int.natAbs ((2 * b : ℤ) - (2 * a : ℤ)) = 2 * (a - b) := by omega
    omega

/-- **Theorem 11 (`odd_ear_pair_even_step_cycles`)**:
Nonbipartite Odd-Ear Pairing: activating a pair of disjoint odd-step slots `(r₁, r₂)`
(`sys.delta r₁ = 2 * k₁ + 1`, `sys.delta r₂ = 2 * k₂ + 1`) alongside any subset `S` disjoint
from `{r₁, r₂}` increases the realized cycle length by the **even** super-step `2 * (k₁ + k₂ + 1)`. -/
theorem odd_ear_pair_even_step_cycles {G : SimpleGraph V} {t k₁ k₂ : ℕ}
    (sys : DisjointEarAdjusterSystem G t) (S : Finset (Fin t)) (r₁ r₂ : Fin t)
    (hNe : r₁ ≠ r₂) (hr₁ : r₁ ∉ S) (hr₂ : r₂ ∉ S)
    (hd₁ : sys.delta r₁ = 2 * k₁ + 1) (hd₂ : sys.delta r₂ = 2 * k₂ + 1) :
    HasCycleLen G
      (((1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) + ∑ r ∈ S, sys.delta r) +
        2 * (k₁ + k₂ + 1)) := by
  have hCyc := disjoint_ear_adjusters_subset_sum_cycles sys (insert r₁ (insert r₂ S))
  have hr₁' : r₁ ∉ insert r₂ S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hNe, hr₁⟩
  rw [Finset.sum_insert hr₁', Finset.sum_insert hr₂, hd₁, hd₂] at hCyc
  have hEq :
      (1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) +
        ((2 * k₁ + 1) + ((2 * k₂ + 1) + ∑ r ∈ S, sys.delta r)) =
      ((1 + ∑ r : Fin t, ((sys.shortP r).length + (sys.conn r).length)) + ∑ r ∈ S, sys.delta r) +
        2 * (k₁ + k₂ + 1) := by omega
  rw [hEq] at hCyc
  exact hCyc

end Wall2PigeonholeAndShift

/-! ## Pillar 3: Move-6 Control-System Separation (Cubic `δ = 3` vs `H^{(p)}` for ALL Odd Primes) -/

section ControlSeparation

variable {V : Type*}

/-- **Theorem 12 (`cubic_backbone_ports_vs_odd_prime_subdivision`)**:
Formal Move-6 Control-System Separation across ALL odd primes `p ≥ 3`:
1. **Cubic `δ = 3` World**: In any 3-regular graph `G`, EVERY internal vertex `backbone k`
   (`0 < k < L`) of a backbone path has a third neighbor `w` distinct from its two
   backbone neighbors `backbone (k - 1)` and `backbone (k + 1)` — so adjacent internal ports
   exist everywhere along `P` (unlike `H^{(p)}` where `adj_port_pairs = 0`).
2. **`H^{(p)}` Control World (`p ≥ 3` odd prime)**: If every cycle length of `G` is divisible
   by an odd prime `p ≥ 3`, then `¬ HasPower G` AND no two realized even steps `2a, 2b`
   divisible by `p` can satisfy `Nat.Coprime a b`. -/
theorem cubic_backbone_ports_vs_odd_prime_subdivision [Fintype V] [DecidableEq V] :
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ)
      (backbone : Fin (L + 1) → V),
      (∀ v : V, G.degree v = 3) →
      ∀ (k : Fin (L + 1)), 0 < k.1 → ∀ (hkL : k.1 < L),
        ∃ w : V, G.Adj (backbone k) w ∧
          w ≠ backbone ⟨k.1 - 1, by have := k.2; omega⟩ ∧
          w ≠ backbone ⟨k.1 + 1, by omega⟩) ∧
    (∀ (G : SimpleGraph V) (p : ℕ), Nat.Prime p → 3 ≤ p →
      (∀ L : ℕ, HasCycleLen G L → p ∣ L) →
      (¬ HasPower G) ∧ (∀ a b : ℕ, p ∣ 2 * a → p ∣ 2 * b → ¬ Nat.Coprime a b)) := by
  constructor
  · intro G _ L backbone hCubic k _ hkL
    let vPrev : V := backbone ⟨k.1 - 1, by have := k.2; omega⟩
    let vNext : V := backbone ⟨k.1 + 1, by omega⟩
    let S : Finset V := G.neighborFinset (backbone k) \ {vPrev, vNext}
    have hCardS : 1 ≤ S.card := by
      have hDeg : (G.neighborFinset (backbone k)).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hCubic (backbone k)
      have hPair : ({vPrev, vNext} : Finset V).card ≤ 2 := Finset.card_le_two
      have hSub : G.neighborFinset (backbone k) ⊆ S ∪ {vPrev, vNext} := by
        intro x hx
        by_cases hx2 : x ∈ ({vPrev, vNext} : Finset V)
        · exact Finset.mem_union_right _ hx2
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx2⟩)
      have hLe := le_trans (Finset.card_le_card hSub) (Finset.card_union_le S {vPrev, vNext})
      omega
    have hNonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hNonempty with ⟨w, hwS⟩
    rcases Finset.mem_sdiff.mp hwS with ⟨hwNbr, hwNotPair⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwNotPair
    exact ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mp hwNbr, hwNotPair.1, hwNotPair.2⟩
  · intro G p hp hp3 hModP
    have hp2 : Nat.Coprime p 2 := odd_prime_coprime_two hp hp3
    constructor
    · rintro ⟨k, _, hCyc⟩
      have hDiv : p ∣ 2 ^ k := hModP (2 ^ k) hCyc
      have hCopPow : Nat.Coprime p (2 ^ k) := hp2.pow_right k
      have hp1 : p ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl p) hDiv
        rw [hCopPow.gcd_eq_one] at this
        exact this
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp1
      omega
    · intro a b hpa hpb hCop
      have hda : p ∣ a := hp2.dvd_of_dvd_mul_left hpa
      have hdb : p ∣ b := hp2.dvd_of_dvd_mul_left hpb
      have hdg : p ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
      rw [hCop.gcd_eq_one] at hdg
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdg
      omega

end ControlSeparation

#print axioms E64Wave17Agent3.induced_expander_iterBall_growth
#print axioms E64Wave17Agent3.induced_expander_robust_short_path
#print axioms E64Wave17Agent3.induced_expander_disjoint_short_paths
#print axioms E64Wave17Agent3.backbone_segment_isPath
#print axioms E64Wave17Agent3.contiguous_block_disjoint_ear_system
#print axioms E64Wave17Agent3.disjoint_ear_adjusters_subset_sum_cycles
#print axioms E64Wave17Agent3.pigeonhole_bounded_step_multiplicity
#print axioms E64Wave17Agent3.pigeonhole_coprime_pool_hasPower
#print axioms E64Wave17Agent3.adjacent_port_shift_coprime_breaker
#print axioms E64Wave17Agent3.shift_bounded_diff_breaks_odd_prime
#print axioms E64Wave17Agent3.odd_ear_pair_even_step_cycles
#print axioms E64Wave17Agent3.cubic_backbone_ports_vs_odd_prime_subdivision

end E64Wave17Agent3
