import Mathlib

open scoped BigOperators
open Finset

namespace E64Wave12Agent3

/-!
# Wave 12 Agent 3: Unbounded-n Expander Closure Architecture for Erdős Problem #64

This module formalizes the uniform expander side (`h(S) ≥ c > 0`) and sparse-cut
bridge of Target II-A for **arbitrary unbounded `n = Fintype.card V → ∞`** on
finite simple cubic (`d = 3`) and `d`-regular graphs, with zero custom axioms,
zero `sorry`, and zero `native_decide`.
-/

/-- Erdős–Gyárfás property: existence of a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPower {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v) (k : ℕ), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k

section ExpanderBallGrowth

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered edge boundary count `e(S, V \ S)` of a vertex set `S`. -/
noncomputable def edgeCut (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, by classical exact if G.Adj u v then 1 else 0

/-- One-step closed neighborhood (1-ball) `B_1(S) = S ∪ N(S)`. -/
noncomputable def ball1 (G : SimpleGraph V) (S : Finset V) : Finset V :=
  by classical exact S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

/-- `r`-step closed ball `B_r(S)` defined inductively. -/
noncomputable def ball (G : SimpleGraph V) : ℕ → Finset V → Finset V
  | 0, S => S
  | r + 1, S => ball1 G (ball G r S)

/-- Uniform `c`-edge-expander predicate: `e(S, V \ S) ≥ c |S|` for all `1 ≤ |S| ≤ n/2`. -/
def IsEdgeExpander (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → 2 * S.card ≤ Fintype.card V →
    c * (S.card : ℝ) ≤ (edgeCut G S : ℝ)

lemma subset_ball1 (G : SimpleGraph V) (S : Finset V) : S ⊆ ball1 G S := by
  classical
  intro x hx
  simp [ball1, hx]

lemma ball_mono_step (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    ball G r S ⊆ ball G (r + 1) S :=
  subset_ball1 G (ball G r S)

lemma ball_mono (G : SimpleGraph V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (S : Finset V) :
    ball G r₁ S ⊆ ball G r₂ S := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (ball_mono_step G _ S)

lemma ball_nonempty (G : SimpleGraph V) (r : ℕ) {S : Finset V} (hS : S.Nonempty) :
    (ball G r S).Nonempty :=
  hS.mono (ball_mono G (Nat.zero_le r) S)

omit [Fintype V] in
/-- `w.toPath` has length at most `w.length` (elementary proof via `toFinset` cardinality). -/
lemma walk_toPath_length_le {G : SimpleGraph V} {a b : V} (w : G.Walk a b) :
    w.toPath.1.length ≤ w.length := by
  have hnodup : w.toPath.1.support.Nodup := w.toPath.2.support_nodup
  have hsub : w.toPath.1.support.toFinset ⊆ w.support.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact SimpleGraph.Walk.support_toPath_subset_support w hx
  have h1 : w.toPath.1.support.length = w.toPath.1.support.toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  have h2 : w.toPath.1.support.toFinset.card ≤ w.support.toFinset.card :=
    Finset.card_le_card hsub
  have h3 : w.support.toFinset.card ≤ w.support.length := List.toFinset_card_le _
  have hlen1 : w.toPath.1.support.length = w.toPath.1.length + 1 :=
    SimpleGraph.Walk.length_support _
  have hlen2 : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support _
  omega

/-- Boundary edge count is at most `d * |B_1(S) \ S|` when `Δ(G) ≤ d`. -/
lemma edgeCut_le_deg_mul_shell (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdeg : ∀ v : V, G.degree v ≤ d) (S : Finset V) :
    edgeCut G S ≤ d * (ball1 G S \ S).card := by
  classical
  have hcut : edgeCut G S = ∑ v ∈ Sᶜ, ∑ u ∈ S, if G.Adj u v then 1 else 0 := by
    unfold edgeCut
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp
  rw [hcut]
  have hsub :
      ∑ v ∈ Sᶜ, (∑ u ∈ S, if G.Adj u v then 1 else 0) =
      ∑ v ∈ ball1 G S \ S, (∑ u ∈ S, if G.Adj u v then 1 else 0) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_compl] at hv ⊢
      exact hv.2
    · intro v hvSc hvNot
      apply Finset.sum_eq_zero
      intro u huS
      by_cases hadj : G.Adj u v
      · exfalso
        apply hvNot
        simp only [Finset.mem_sdiff, ball1, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨Or.inr ⟨u, huS, hadj⟩, Finset.mem_compl.mp hvSc⟩
      · simp [hadj]
  rw [hsub]
  calc
    ∑ v ∈ ball1 G S \ S, (∑ u ∈ S, if G.Adj u v then 1 else 0)
        ≤ ∑ v ∈ ball1 G S \ S, d := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 : (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤
              (Finset.univ.filter (fun u => G.Adj v u)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
            refine Finset.card_le_card ?_
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hu.2.symm
          have h2 : (Finset.univ.filter (fun u => G.Adj v u)).card = G.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1
            ext u
            simp [SimpleGraph.mem_neighborFinset]
          have h3 := hdeg v
          omega
    _ = d * (ball1 G S \ S).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- One-step ball growth in a `c`-edge-expander with max degree `≤ d`. -/
theorem expander_ball1_growth (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c)
    (S : Finset V) (hS : S.Nonempty) (hHalf : 2 * S.card ≤ Fintype.card V) :
    ((d : ℝ) + c) * (S.card : ℝ) ≤ (d : ℝ) * ((ball1 G S).card : ℝ) := by
  have hcut_lo : c * (S.card : ℝ) ≤ (edgeCut G S : ℝ) := hexp S hS hHalf
  have hcut_hi_nat : edgeCut G S ≤ d * (ball1 G S \ S).card :=
    edgeCut_le_deg_mul_shell G d hdeg S
  have hcut_hi : (edgeCut G S : ℝ) ≤ (d : ℝ) * ((ball1 G S \ S).card : ℝ) := by
    exact_mod_cast hcut_hi_nat
  have hsdiff_nat : (ball1 G S \ S).card + S.card = (ball1 G S).card :=
    Finset.card_sdiff_add_card_eq_card (subset_ball1 G S)
  have hsdiff : ((ball1 G S \ S).card : ℝ) + (S.card : ℝ) = ((ball1 G S).card : ℝ) := by
    exact_mod_cast hsdiff_nat
  nlinarith

/-- Iterated exponential ball growth in a `c`-edge-expander (arbitrary unbounded `n`). -/
theorem expander_ball_growth_iter (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (S : Finset V) (hS : S.Nonempty) :
    ∀ r : ℕ, (∀ j < r, 2 * (ball G j S).card ≤ Fintype.card V) →
      ((d : ℝ) + c) ^ r * (S.card : ℝ) ≤ (d : ℝ) ^ r * ((ball G r S).card : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [ball]
  | succ r ih =>
    intro hHalf
    have hprev : ((d : ℝ) + c) ^ r * (S.card : ℝ) ≤ (d : ℝ) ^ r * ((ball G r S).card : ℝ) :=
      ih (fun j hj => hHalf j (Nat.lt_succ_of_lt hj))
    have hstep : ((d : ℝ) + c) * ((ball G r S).card : ℝ) ≤
        (d : ℝ) * ((ball1 G (ball G r S)).card : ℝ) :=
      expander_ball1_growth G d c hdeg hexp (ball G r S) (ball_nonempty G r hS)
        (hHalf r (Nat.lt_succ_self r))
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ r := by positivity
    have hdc_nonneg : (0 : ℝ) ≤ (d : ℝ) + c := by positivity
    calc
      ((d : ℝ) + c) ^ (r + 1) * (S.card : ℝ)
          = ((d : ℝ) + c) * (((d : ℝ) + c) ^ r * (S.card : ℝ)) := by ring
      _ ≤ ((d : ℝ) + c) * ((d : ℝ) ^ r * ((ball G r S).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprev hdc_nonneg
      _ = (d : ℝ) ^ r * (((d : ℝ) + c) * ((ball G r S).card : ℝ)) := by ring
      _ ≤ (d : ℝ) ^ r * ((d : ℝ) * ((ball1 G (ball G r S)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep hd_nonneg
      _ = (d : ℝ) ^ (r + 1) * ((ball G (r + 1) S).card : ℝ) := by
          simp only [ball]; ring

/-- Threshold crossing: once `2 (d+c)^r |S| > d^r n`, the `r`-ball strictly exceeds `n/2`. -/
theorem expander_ball_exceeds_half (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (S : Finset V) (hS : S.Nonempty) (r : ℕ)
    (hThresh : (d : ℝ) ^ r * (Fintype.card V : ℝ) < 2 * ((d : ℝ) + c) ^ r * (S.card : ℝ)) :
    Fintype.card V < 2 * (ball G r S).card := by
  by_contra hLe
  push Not at hLe
  have hAll : ∀ j < r, 2 * (ball G j S).card ≤ Fintype.card V := by
    intro j hj
    have hcard : (ball G j S).card ≤ (ball G r S).card :=
      Finset.card_le_card (ball_mono G (Nat.le_of_lt hj) S)
    omega
  have hGrow := expander_ball_growth_iter G d c hc hdeg hexp S hS r hAll
  have hLeR : (2 : ℝ) * ((ball G r S).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hLe
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ r := by positivity
  have hMul : (d : ℝ) ^ r * (2 * ((ball G r S).card : ℝ)) ≤ (d : ℝ) ^ r * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_left hLeR hd_nonneg
  linarith

/-- Every vertex in `B_r(S)` is reachable from `S` by a walk of length `≤ r`. -/
lemma ball_mem_exists_walk (G : SimpleGraph V) (S : Finset V) :
    ∀ r : ℕ, ∀ v ∈ ball G r S, ∃ a ∈ S, ∃ w : G.Walk a v, w.length ≤ r := by
  intro r
  induction r with
  | zero =>
    intro v hv
    exact ⟨v, hv, SimpleGraph.Walk.nil, le_rfl⟩
  | succ r ih =>
    intro v hv
    classical
    simp only [ball, ball1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with hv | ⟨u, hu, hadj⟩
    · rcases ih v hv with ⟨a, ha, w, hw⟩
      exact ⟨a, ha, w, Nat.le_succ_of_le hw⟩
    · rcases ih u hu with ⟨a, ha, w, hw⟩
      refine ⟨a, ha, w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      omega

/-- Every vertex in `B_r(S)` is reachable from `S` by a **simple path** of length `≤ r`. -/
lemma ball_mem_exists_path (G : SimpleGraph V) (S : Finset V) (r : ℕ) {v : V}
    (hv : v ∈ ball G r S) :
    ∃ a ∈ S, ∃ p : G.Walk a v, p.IsPath ∧ p.length ≤ r := by
  rcases ball_mem_exists_walk G S r v hv with ⟨a, ha, w, hw⟩
  refine ⟨a, ha, w.toPath, w.toPath.2, ?_⟩
  exact (walk_toPath_length_le w).trans hw

/-- Short Expander Path Connector: any two sets `A, B` crossing the half-volume threshold
are joined by a simple path of length `≤ rA + rB`. -/
theorem expander_short_path_between_sets (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c)
    (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty) (rA rB : ℕ)
    (hTA : (d : ℝ) ^ rA * (Fintype.card V : ℝ) < 2 * ((d : ℝ) + c) ^ rA * (A.card : ℝ))
    (hTB : (d : ℝ) ^ rB * (Fintype.card V : ℝ) < 2 * ((d : ℝ) + c) ^ rB * (B.card : ℝ)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ p.length ≤ rA + rB := by
  have hgtA := expander_ball_exceeds_half G d c hc hdeg hexp A hA rA hTA
  have hgtB := expander_ball_exceeds_half G d c hc hdeg hexp B hB rB hTB
  have hInter : (ball G rA A ∩ ball G rB B).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hdisj : Disjoint (ball G rA A) (ball G rB B) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hEmpty
    have hsum : (ball G rA A).card + (ball G rB B).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    omega
  rcases hInter with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  rcases ball_mem_exists_walk G A rA x hx.1 with ⟨a, ha, wA, hwA⟩
  rcases ball_mem_exists_walk G B rB x hx.2 with ⟨b, hb, wB, hwB⟩
  let w : G.Walk a b := wA.append wB.reverse
  refine ⟨a, ha, b, hb, w.toPath, w.toPath.2, ?_⟩
  have hlen : w.length ≤ rA + rB := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  exact (walk_toPath_length_le w).trans hlen

/-- Explicit `O(log n)` diameter bound for every uniform `c`-expander (unbounded `n`). -/
theorem expander_diameter_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (r : ℕ)
    (hThresh : (d : ℝ) ^ r * (Fintype.card V : ℝ) < 2 * ((d : ℝ) + c) ^ r)
    (u v : V) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ 2 * r := by
  have hT : (d : ℝ) ^ r * (Fintype.card V : ℝ) <
      2 * ((d : ℝ) + c) ^ r * (({u} : Finset V).card : ℝ) := by
    simpa using hThresh
  have hT' : (d : ℝ) ^ r * (Fintype.card V : ℝ) <
      2 * ((d : ℝ) + c) ^ r * (({v} : Finset V).card : ℝ) := by
    simpa using hThresh
  rcases expander_short_path_between_sets G d c hc hdeg hexp {u} {v}
    (Finset.singleton_nonempty u) (Finset.singleton_nonempty v) r r hT hT' with
    ⟨a, ha, b, hb, p, hp, hlen⟩
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact ⟨p, hp, by omega⟩

end ExpanderBallGrowth

section RobustExpanderConnector

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-step closed neighborhood in `G - W` (avoiding a forbidden vertex set `W`). -/
noncomputable def ball1Avoid (G : SimpleGraph V) (W S : Finset V) : Finset V :=
  by classical exact S ∪ (Wᶜ).filter (fun v => ∃ u ∈ S, G.Adj u v)

/-- `r`-step closed ball in `G - W`. -/
noncomputable def ballAvoid (G : SimpleGraph V) (W : Finset V) : ℕ → Finset V → Finset V
  | 0, S => S
  | r + 1, S => ball1Avoid G W (ballAvoid G W r S)

lemma subset_ball1Avoid (G : SimpleGraph V) (W S : Finset V) : S ⊆ ball1Avoid G W S := by
  classical
  intro x hx
  simp [ball1Avoid, hx]

lemma ball1Avoid_disjoint (G : SimpleGraph V) (W S : Finset V) (hSW : Disjoint S W) :
    Disjoint (ball1Avoid G W S) W := by
  classical
  rw [Finset.disjoint_left] at hSW ⊢
  intro x hx
  simp only [ball1Avoid, Finset.mem_union, Finset.mem_filter, Finset.mem_compl] at hx
  rcases hx with hxS | ⟨hxW, _⟩
  · exact hSW hxS
  · exact hxW

lemma ballAvoid_disjoint (G : SimpleGraph V) (W S : Finset V) (hSW : Disjoint S W) :
    ∀ r : ℕ, Disjoint (ballAvoid G W r S) W := by
  intro r
  induction r with
  | zero => exact hSW
  | succ r ih => exact ball1Avoid_disjoint G W _ ih

lemma ballAvoid_mono_step (G : SimpleGraph V) (W : Finset V) (r : ℕ) (S : Finset V) :
    ballAvoid G W r S ⊆ ballAvoid G W (r + 1) S :=
  subset_ball1Avoid G W (ballAvoid G W r S)

lemma ballAvoid_mono (G : SimpleGraph V) (W : Finset V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (S : Finset V) :
    ballAvoid G W r₁ S ⊆ ballAvoid G W r₂ S := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (ballAvoid_mono_step G W _ S)

lemma ballAvoid_nonempty (G : SimpleGraph V) (W : Finset V) (r : ℕ) {S : Finset V}
    (hS : S.Nonempty) : (ballAvoid G W r S).Nonempty :=
  hS.mono (ballAvoid_mono G W (Nat.zero_le r) S)

/-- Robust one-step ball growth in `G - W` whenever `2d|W| ≤ c|S|`. -/
theorem expander_robust_ball1_growth (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (W S : Finset V)
    (hS : S.Nonempty) (hHalf : 2 * S.card ≤ Fintype.card V)
    (hSW : Disjoint S W)
    (hW : 2 * (d : ℝ) * (W.card : ℝ) ≤ c * (S.card : ℝ)) :
    (2 * (d : ℝ) + c) * (S.card : ℝ) ≤ (2 * (d : ℝ)) * ((ball1Avoid G W S).card : ℝ) := by
  classical
  have hcut_lo : c * (S.card : ℝ) ≤ (edgeCut G S : ℝ) := hexp S hS hHalf
  have hcut_split : edgeCut G S ≤ d * W.card + d * (ball1Avoid G W S \ S).card := by
    have hcomm : edgeCut G S = ∑ v ∈ Sᶜ, ∑ u ∈ S, if G.Adj u v then 1 else 0 := by
      unfold edgeCut
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp
    rw [hcomm]
    have hsub : Sᶜ ⊆ W ∪ (Sᶜ \ W) := by
      intro v hv
      by_cases hvW : v ∈ W
      · exact Finset.mem_union_left _ hvW
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvW⟩)
    have hdisjW : Disjoint W (Sᶜ \ W) := by
      rw [Finset.disjoint_left]
      intro v hvW hvDiff
      exact (Finset.mem_sdiff.mp hvDiff).2 hvW
    have hle_union :
        ∑ v ∈ Sᶜ, (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤
        ∑ v ∈ W, (∑ u ∈ S, if G.Adj u v then 1 else 0) +
        ∑ v ∈ Sᶜ \ W, (∑ u ∈ S, if G.Adj u v then 1 else 0) := by
      calc
        ∑ v ∈ Sᶜ, (∑ u ∈ S, if G.Adj u v then 1 else 0)
            ≤ ∑ v ∈ W ∪ (Sᶜ \ W), (∑ u ∈ S, if G.Adj u v then 1 else 0) :=
              Finset.sum_le_sum_of_subset hsub
        _ = _ := Finset.sum_union hdisjW
    have hdeg_bound : ∀ v : V, (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤ d := by
      intro v
      have h1 : (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤
          (Finset.univ.filter (fun u => G.Adj v u)).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_le_card ?_
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2.symm
      have h2 : (Finset.univ.filter (fun u => G.Adj v u)).card = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      have h3 := hdeg v
      omega
    have hW_part : ∑ v ∈ W, (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤ d * W.card := by
      calc
        ∑ v ∈ W, (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤ ∑ _v ∈ W, d :=
          Finset.sum_le_sum fun v _ => hdeg_bound v
        _ = d * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hRest_eq :
        ∑ v ∈ Sᶜ \ W, (∑ u ∈ S, if G.Adj u v then 1 else 0) =
        ∑ v ∈ ball1Avoid G W S \ S, (∑ u ∈ S, if G.Adj u v then 1 else 0) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_compl] at hv ⊢
        refine ⟨hv.2, ?_⟩
        exact Finset.disjoint_left.mp (ball1Avoid_disjoint G W S hSW) hv.1
      · intro v hv hvNot
        apply Finset.sum_eq_zero
        intro u huS
        by_cases hadj : G.Adj u v
        · exfalso
          apply hvNot
          simp only [Finset.mem_sdiff, Finset.mem_compl] at hv
          simp only [Finset.mem_sdiff, ball1Avoid, Finset.mem_union, Finset.mem_filter,
            Finset.mem_compl]
          exact ⟨Or.inr ⟨hv.2, ⟨u, huS, hadj⟩⟩, hv.1⟩
        · simp [hadj]
    have hRest_part :
        ∑ v ∈ Sᶜ \ W, (∑ u ∈ S, if G.Adj u v then 1 else 0) ≤
        d * (ball1Avoid G W S \ S).card := by
      rw [hRest_eq]
      calc
        ∑ v ∈ ball1Avoid G W S \ S, (∑ u ∈ S, if G.Adj u v then 1 else 0)
            ≤ ∑ _v ∈ ball1Avoid G W S \ S, d := Finset.sum_le_sum fun v _ => hdeg_bound v
        _ = d * (ball1Avoid G W S \ S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hcut_hi :
      (edgeCut G S : ℝ) ≤ (d : ℝ) * (W.card : ℝ) + (d : ℝ) * ((ball1Avoid G W S \ S).card : ℝ) := by
    exact_mod_cast hcut_split
  have hsdiff_nat : (ball1Avoid G W S \ S).card + S.card = (ball1Avoid G W S).card :=
    Finset.card_sdiff_add_card_eq_card (subset_ball1Avoid G W S)
  have hsdiff :
      ((ball1Avoid G W S \ S).card : ℝ) + (S.card : ℝ) = ((ball1Avoid G W S).card : ℝ) := by
    exact_mod_cast hsdiff_nat
  nlinarith

/-- Iterated robust ball growth in `G - W`. -/
theorem expander_robust_ball_growth_iter (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (W S : Finset V)
    (hS : S.Nonempty) (hSW : Disjoint S W)
    (hW : 2 * (d : ℝ) * (W.card : ℝ) ≤ c * (S.card : ℝ)) :
    ∀ r : ℕ, (∀ j < r, 2 * (ballAvoid G W j S).card ≤ Fintype.card V) →
      (2 * (d : ℝ) + c) ^ r * (S.card : ℝ) ≤
        (2 * (d : ℝ)) ^ r * ((ballAvoid G W r S).card : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [ballAvoid]
  | succ r ih =>
    intro hHalf
    have hprev := ih (fun j hj => hHalf j (Nat.lt_succ_of_lt hj))
    have hmono : (S.card : ℝ) ≤ ((ballAvoid G W r S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (ballAvoid_mono G W (Nat.zero_le r) S)
    have hWr : 2 * (d : ℝ) * (W.card : ℝ) ≤ c * ((ballAvoid G W r S).card : ℝ) :=
      hW.trans (mul_le_mul_of_nonneg_left hmono hc)
    have hstep := expander_robust_ball1_growth G d c hdeg hexp W (ballAvoid G W r S)
      (ballAvoid_nonempty G W r hS) (hHalf r (Nat.lt_succ_self r))
      (ballAvoid_disjoint G W S hSW r) hWr
    have h2d_nonneg : (0 : ℝ) ≤ (2 * (d : ℝ)) ^ r := by positivity
    have h2dc_nonneg : (0 : ℝ) ≤ 2 * (d : ℝ) + c := by positivity
    calc
      (2 * (d : ℝ) + c) ^ (r + 1) * (S.card : ℝ)
          = (2 * (d : ℝ) + c) * ((2 * (d : ℝ) + c) ^ r * (S.card : ℝ)) := by ring
      _ ≤ (2 * (d : ℝ) + c) * ((2 * (d : ℝ)) ^ r * ((ballAvoid G W r S).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprev h2dc_nonneg
      _ = (2 * (d : ℝ)) ^ r * ((2 * (d : ℝ) + c) * ((ballAvoid G W r S).card : ℝ)) := by ring
      _ ≤ (2 * (d : ℝ)) ^ r * ((2 * (d : ℝ)) * ((ball1Avoid G W (ballAvoid G W r S)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep h2d_nonneg
      _ = (2 * (d : ℝ)) ^ (r + 1) * ((ballAvoid G W (r + 1) S).card : ℝ) := by
          simp only [ballAvoid]; ring

/-- Every vertex in `ballAvoid G W r S` is reachable from `S` by a walk of length `≤ r`
whose support is completely disjoint from `W`. -/
lemma ballAvoid_mem_exists_walk (G : SimpleGraph V) (W S : Finset V) (hSW : Disjoint S W) :
    ∀ r : ℕ, ∀ v ∈ ballAvoid G W r S,
      ∃ a ∈ S, ∃ w : G.Walk a v, w.length ≤ r ∧ ∀ x ∈ w.support, x ∉ W := by
  intro r
  induction r with
  | zero =>
    intro v hv
    refine ⟨v, hv, SimpleGraph.Walk.nil, le_rfl, ?_⟩
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact Finset.disjoint_left.mp hSW hv
  | succ r ih =>
    intro v hv
    classical
    simp only [ballAvoid, ball1Avoid, Finset.mem_union, Finset.mem_filter,
      Finset.mem_compl] at hv
    rcases hv with hv | ⟨hvW, ⟨u, hu, hadj⟩⟩
    · rcases ih v hv with ⟨a, ha, w, hw, hdisj⟩
      exact ⟨a, ha, w, Nat.le_succ_of_le hw, hdisj⟩
    · rcases ih u hu with ⟨a, ha, w, hw, hdisj⟩
      refine ⟨a, ha, w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil]
        omega
      · intro x hx
        rw [SimpleGraph.Walk.mem_support_append_iff] at hx
        rcases hx with hx | hx
        · exact hdisj x hx
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hxu | hxv
          · rw [hxu]; exact hdisj u (SimpleGraph.Walk.end_mem_support w)
          · rw [hxv]; exact hvW

/-- Robust Expander Path Connector avoiding a forbidden vertex set `W` (unbounded `n`). -/
theorem expander_robust_short_path_avoiding (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ v : V, G.degree v ≤ d)
    (hexp : IsEdgeExpander G c) (W A B : Finset V)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAW : Disjoint A W) (hBW : Disjoint B W)
    (hWA : 2 * (d : ℝ) * (W.card : ℝ) ≤ c * (A.card : ℝ))
    (hWB : 2 * (d : ℝ) * (W.card : ℝ) ≤ c * (B.card : ℝ))
    (rA rB : ℕ)
    (hTA : (2 * (d : ℝ)) ^ rA * (Fintype.card V : ℝ) <
      2 * (2 * (d : ℝ) + c) ^ rA * (A.card : ℝ))
    (hTB : (2 * (d : ℝ)) ^ rB * (Fintype.card V : ℝ) <
      2 * (2 * (d : ℝ) + c) ^ rB * (B.card : ℝ)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b,
      p.IsPath ∧ p.length ≤ rA + rB ∧ ∀ x ∈ p.support, x ∉ W := by
  have hgt : ∀ (S : Finset V) (hS : S.Nonempty) (hSW : Disjoint S W)
      (hWS : 2 * (d : ℝ) * (W.card : ℝ) ≤ c * (S.card : ℝ)) (r : ℕ)
      (hT : (2 * (d : ℝ)) ^ r * (Fintype.card V : ℝ) <
        2 * (2 * (d : ℝ) + c) ^ r * (S.card : ℝ)),
      Fintype.card V < 2 * (ballAvoid G W r S).card := by
    intro S hS hSW hWS r hT
    by_contra hLe
    push Not at hLe
    have hAll : ∀ j < r, 2 * (ballAvoid G W j S).card ≤ Fintype.card V := by
      intro j hj
      have hcard := Finset.card_le_card (ballAvoid_mono G W (Nat.le_of_lt hj) S)
      omega
    have hGrow := expander_robust_ball_growth_iter G d c hc hdeg hexp W S hS hSW hWS r hAll
    have hLeR : (2 : ℝ) * ((ballAvoid G W r S).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hLe
    have h2d_nonneg : (0 : ℝ) ≤ (2 * (d : ℝ)) ^ r := by positivity
    have hMul := mul_le_mul_of_nonneg_left hLeR h2d_nonneg
    linarith
  have hgtA := hgt A hA hAW hWA rA hTA
  have hgtB := hgt B hB hBW hWB rB hTB
  have hInter : (ballAvoid G W rA A ∩ ballAvoid G W rB B).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hdisj : Disjoint (ballAvoid G W rA A) (ballAvoid G W rB B) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hEmpty
    have hsum : (ballAvoid G W rA A).card + (ballAvoid G W rB B).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    omega
  rcases hInter with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  rcases ballAvoid_mem_exists_walk G W A hAW rA x hx.1 with ⟨a, ha, wA, hwA, hdisjA⟩
  rcases ballAvoid_mem_exists_walk G W B hBW rB x hx.2 with ⟨b, hb, wB, hwB, hdisjB⟩
  let w : G.Walk a b := wA.append wB.reverse
  refine ⟨a, ha, b, hb, w.toPath, w.toPath.2, ?_, ?_⟩
  · have hlen : w.length ≤ rA + rB := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      omega
    exact (walk_toPath_length_le w).trans hlen
  · intro y hy
    have hyw : y ∈ w.support := SimpleGraph.Walk.support_toPath_subset_support w hy
    rw [SimpleGraph.Walk.mem_support_append_iff] at hyw
    rcases hyw with hyA | hyB
    · exact hdisjA y hyA
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hyB
      exact hdisjB y hyB

end RobustExpanderConnector

section AdjusterDyadicEngine

/-- Every interval `[L, 2L - 2]` with `L ≥ 3` contains a power of 2 (`2^k`, `k ≥ 2`). -/
theorem exists_pow2_in_interval (L : ℕ) (hL : 3 ≤ L) :
    ∃ k : ℕ, 2 ≤ k ∧ L ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * L - 2 := by
  have hEx : ∃ k : ℕ, L ≤ 2 ^ k := ⟨L, Nat.le_of_lt Nat.lt_two_pow_self⟩
  let k := Nat.find hEx
  have hk_ge : L ≤ 2 ^ k := Nat.find_spec hEx
  have hk_pos : 2 ≤ k := by
    by_contra hklt
    have hk_le1 : k ≤ 1 := by omega
    have hpow : 2 ^ k ≤ 2 := by
      interval_cases k <;> norm_num
    omega
  have hk_prev : 2 ^ (k - 1) < L := by
    have hlt : k - 1 < k := by omega
    have hnot := Nat.find_min hEx hlt
    omega
  have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ']
  refine ⟨k, hk_pos, hk_ge, ?_⟩
  omega

/-- Every even integer `L ≥ 4` has a power of 2 (`2^k`, `k ≥ 2`) in `[L, 2L - 2]`
with even offset `2^k - L`. -/
theorem exists_pow2_in_even_interval (L : ℕ) (hL : 4 ≤ L) (hEven : Even L) :
    ∃ k : ℕ, 2 ≤ k ∧ L ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * L - 2 ∧ Even (2 ^ k - L) := by
  rcases exists_pow2_in_interval L (by omega) with ⟨k, hk, hlo, hhi⟩
  refine ⟨k, hk, hlo, hhi, ?_⟩
  rcases hEven with ⟨m, hm⟩
  have hpow_even : Even (2 ^ k) := by
    refine ⟨2 ^ (k - 1), ?_⟩
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ']
    omega
  rcases hpow_even with ⟨p, hp⟩
  refine ⟨p - m, ?_⟩
  omega

/-- Brown's Completeness Criterion (unit-step): if `Δ` satisfies `Δ[i] ≤ 1 + sum(Δ.take i)`
for all `i`, then every integer `s ≤ Δ.sum` is a subset sum of `Δ`. -/
theorem brown_subset_sum_complete :
    ∀ (Δ : List ℕ),
      (∀ i (hi : i < Δ.length), Δ[i] ≤ 1 + (Δ.take i).sum) →
      ∀ s ≤ Δ.sum, ∃ mask : List Bool,
        mask.length = Δ.length ∧
        (List.zipWith (fun b x => if b then x else 0) mask Δ).sum = s := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro _ s hs
    simp only [List.sum_nil, Nat.le_zero] at hs
    subst hs
    exact ⟨[], rfl, rfl⟩
  | append_singleton xs a ih =>
    intro hBrown s hs
    have hxs : ∀ i (hi : i < xs.length), xs[i] ≤ 1 + (xs.take i).sum := by
      intro i hi
      have hi' : i < (xs ++ [a]).length := by simp; omega
      have hspec := hBrown i hi'
      have hget : (xs ++ [a])[i]'hi' = xs[i]'hi := List.getElem_append_left hi
      have htake : (xs ++ [a]).take i = xs.take i := by
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      simpa only [hget, htake] using hspec
    have ha : a ≤ 1 + xs.sum := by
      have hi' : xs.length < (xs ++ [a]).length := by simp
      have hspec := hBrown xs.length hi'
      have hget : (xs ++ [a])[xs.length]'hi' = a := by simp
      have htake : (xs ++ [a]).take xs.length = xs := by simp
      simpa only [hget, htake] using hspec
    have hsum : (xs ++ [a]).sum = xs.sum + a := by simp
    by_cases hle : s ≤ xs.sum
    · rcases ih hxs s hle with ⟨mask, hlen, hval⟩
      refine ⟨mask ++ [false], by simp [hlen], ?_⟩
      rw [List.zipWith_append (by simp [hlen])]
      simp [hval]
    · have hs_sub : s - a ≤ xs.sum := by omega
      have ha_le_s : a ≤ s := by omega
      rcases ih hxs (s - a) hs_sub with ⟨mask, hlen, hval⟩
      refine ⟨mask ++ [true], by simp [hlen], ?_⟩
      rw [List.zipWith_append (by simp [hlen])]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, ite_true, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, hval]
      omega

lemma list_map_two_mul_sum (d : List ℕ) : (d.map (2 * ·)).sum = 2 * d.sum := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Brown's Completeness Criterion (even-step): if `Δ = d.map (2 * ·)` where `d` satisfies
Brown's unit condition, then every even integer `2m ≤ Δ.sum` is a subset sum of `Δ`. -/
theorem brown_even_subset_sum_complete (d : List ℕ)
    (hBrown : ∀ i (hi : i < d.length), d[i] ≤ 1 + (d.take i).sum)
    (s : ℕ) (hs : s ≤ (d.map (2 * ·)).sum) (hEven : Even s) :
    ∃ mask : List Bool,
      mask.length = d.length ∧
      (List.zipWith (fun b x => if b then x else 0) mask (d.map (2 * ·))).sum = s := by
  rcases hEven with ⟨m, hm⟩
  have hsum_map := list_map_two_mul_sum d
  have hm_le : m ≤ d.sum := by omega
  rcases brown_subset_sum_complete d hBrown m hm_le with ⟨mask, hlen, hval⟩
  refine ⟨mask, hlen, ?_⟩
  have hzip :
      (List.zipWith (fun b x => if b then x else 0) mask (d.map (2 * ·))).sum =
      2 * (List.zipWith (fun b x => if b then x else 0) mask d).sum := by
    clear hBrown hs hval hm hm_le hsum_map
    induction mask generalizing d with
    | nil => simp
    | cons b bs ih =>
      cases d with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        rw [ih xs hlen]
        cases b
        · simp
        · simp; omega
  rw [hzip, hval]
  omega

/-- Master Adjuster-Necklace Theorem (unit-step): if a graph `G` realizes a simple cycle
of length `L0 + sum(mask · Δ)` for every `mask` of length `Δ.length`, where `Δ` satisfies
Brown's completeness condition, `3 ≤ L0`, and `L0 - 2 ≤ Δ.sum`, then `HasPower G`. -/
theorem hasPower_of_complete_adjuster_necklace {V : Type*} (G : SimpleGraph V)
    (L0 : ℕ) (Δ : List ℕ)
    (hL0 : 3 ≤ L0)
    (hBrown : ∀ i (hi : i < Δ.length), Δ[i] ≤ 1 + (Δ.take i).sum)
    (hSpan : L0 - 2 ≤ Δ.sum)
    (hRealize : ∀ mask : List Bool, mask.length = Δ.length →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
        p.length = L0 + (List.zipWith (fun b x => if b then x else 0) mask Δ).sum) :
    HasPower G := by
  rcases exists_pow2_in_interval L0 hL0 with ⟨k, hk, hlo, hhi⟩
  have hTarget : 2 ^ k - L0 ≤ Δ.sum := by omega
  rcases brown_subset_sum_complete Δ hBrown (2 ^ k - L0) hTarget with ⟨mask, hlen, hval⟩
  rcases hRealize mask hlen with ⟨v, p, hcyc, hplen⟩
  refine ⟨v, p, k, hk, hcyc, ?_⟩
  omega

/-- Master Adjuster-Necklace Theorem (even-step): if `L0 ≥ 4` is even, `d` satisfies Brown's
condition, `L0 - 2 ≤ 2 * d.sum`, and every even subset-sum is realized as a simple cycle,
then `HasPower G`. -/
theorem hasPower_of_even_adjuster_necklace {V : Type*} (G : SimpleGraph V)
    (L0 : ℕ) (d : List ℕ)
    (hL0 : 4 ≤ L0) (hEven : Even L0)
    (hBrown : ∀ i (hi : i < d.length), d[i] ≤ 1 + (d.take i).sum)
    (hSpan : L0 - 2 ≤ 2 * d.sum)
    (hRealize : ∀ mask : List Bool, mask.length = d.length →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
        p.length = L0 +
          (List.zipWith (fun b x => if b then x else 0) mask (d.map (2 * ·))).sum) :
    HasPower G := by
  rcases exists_pow2_in_even_interval L0 hL0 hEven with ⟨k, hk, hlo, hhi, hdiffEven⟩
  have hsum_map := list_map_two_mul_sum d
  have hTarget : 2 ^ k - L0 ≤ (d.map (2 * ·)).sum := by omega
  rcases brown_even_subset_sum_complete d hBrown (2 ^ k - L0) hTarget hdiffEven with
    ⟨mask, hlen, hval⟩
  rcases hRealize mask hlen with ⟨v, p, hcyc, hplen⟩
  refine ⟨v, p, k, hk, hcyc, ?_⟩
  omega

/-- Dyadic-Shift Adjuster Corollary: `s` adjusters with doubling shifts `2, 4, 8, ..., 2^s`
force `HasPower G` whenever `4 ≤ L0 ≤ 2^(s+1)` is even (`s = O(log L0) = O(log log n)`). -/
theorem hasPower_of_dyadic_adjuster_necklace {V : Type*} (G : SimpleGraph V)
    (L0 s : ℕ) (hL0 : 4 ≤ L0) (hEven : Even L0) (hSpan : L0 ≤ 2 ^ (s + 1))
    (hRealize : ∀ mask : List Bool, mask.length = s →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
        p.length = L0 +
          (List.zipWith (fun b x => if b then x else 0) mask
            ((List.range s).map (fun i => 2 * 2 ^ i))).sum) :
    HasPower G := by
  let d : List ℕ := (List.range s).map (fun i => 2 ^ i)
  have hpow_sum : ∀ m : ℕ, ((List.range m).map (fun i => 2 ^ i)).sum + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [pow_succ']
      omega
  have hBrown : ∀ i (hi : i < d.length), d[i] ≤ 1 + (d.take i).sum := by
    intro i hi
    have hi_s : i < s := by simpa [d] using hi
    have hget : d[i]'hi = 2 ^ i := by simp [d]
    have htake : d.take i = (List.range i).map (fun j => 2 ^ j) := by
      simp only [d, ← List.map_take, List.take_range]
      rw [Nat.min_eq_left (Nat.le_of_lt hi_s)]
    rw [hget, htake]
    have hs := hpow_sum i
    omega
  have hd_sum : 2 * d.sum = 2 ^ (s + 1) - 2 := by
    have hs : d.sum + 1 = 2 ^ s := hpow_sum s
    rw [pow_succ']
    omega
  have hmap : d.map (2 * ·) = (List.range s).map (fun i => 2 * 2 ^ i) := by
    simp [d, List.map_map, Function.comp_def]
  apply hasPower_of_even_adjuster_necklace G L0 d hL0 hEven hBrown (by omega)
  intro mask hlen
  have hlen' : mask.length = s := by simpa [d] using hlen
  rw [hmap]
  exact hRealize mask hlen'

end AdjusterDyadicEngine

section ExpanderBFSPeakCollision

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- BFS distance layer `L_r(v0)` defined inductively from `ball`. -/
noncomputable def bfsLayer (G : SimpleGraph V) (v0 : V) : ℕ → Finset V
  | 0 => {v0}
  | r + 1 => ball G (r + 1) {v0} \ ball G r {v0}

lemma ball1_card_le_mul_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdeg : ∀ v : V, G.degree v ≤ d) (S : Finset V) :
    (ball1 G S).card ≤ (d + 1) * S.card := by
  classical
  have hcut : (ball1 G S \ S).card ≤ d * S.card := by
    have hsub : ball1 G S \ S ⊆ S.biUnion (fun u => G.neighborFinset u) := by
      intro v hv
      simp only [Finset.mem_sdiff, ball1, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      rcases hv.1 with hvS | ⟨u, huS, hadj⟩
      · exact absurd hvS hv.2
      · exact Finset.mem_biUnion.mpr ⟨u, huS, (SimpleGraph.mem_neighborFinset G u v).mpr hadj⟩
    calc
      (ball1 G S \ S).card ≤ (S.biUnion (fun u => G.neighborFinset u)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S, d := Finset.sum_le_sum fun u _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsdiff := Finset.card_sdiff_add_card_eq_card (subset_ball1 G S)
  rw [Nat.add_mul, one_mul]
  omega

/-- Elementary Bernoulli inequality `1 + r * x ≤ (1 + x) ^ r` for `0 ≤ x`. -/
lemma bernoulli_ineq (x : ℝ) (hx : 0 ≤ x) : ∀ r : ℕ, 1 + (r : ℝ) * x ≤ (1 + x) ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 + (r : ℝ) * x) * (1 + x) ≤ (1 + x) ^ r * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (r : ℝ) * x * x := by positivity
    nlinarith

/-- Linear-Size BFS Peak Layer & `Ω(n)` Collision Excess in Cubic Expanders (unbounded `n`):
For every cubic `c`-expander (`c > 0`, `n ≥ 2`) and every root `v0 : V`, there exists a
peak layer `r*` (`1 ≤ r* ≤ n`) with `|L_{r*+1}| ≤ |L_{r*}|` and
`c * n < 24 * (2 * |L_{r*}| - |L_{r*+1}|)` (linear in `n`!). -/
theorem cubic_expander_linear_bfs_peak_collision (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (hc : 0 < c) (hdeg : ∀ v : V, G.degree v ≤ 3)
    (hexp : IsEdgeExpander G c) (hn : 2 ≤ Fintype.card V) (v0 : V) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card V ∧
      (bfsLayer G v0 (r + 1)).card ≤ (bfsLayer G v0 r).card ∧
      c * (Fintype.card V : ℝ) <
        24 * ((2 * (bfsLayer G v0 r).card - (bfsLayer G v0 (r + 1)).card : ℕ) : ℝ) := by
  have hex : ∃ r : ℕ, Fintype.card V < 2 * (ball G r {v0}).card := by
    obtain ⟨r, hr⟩ := exists_nat_gt (3 * (Fintype.card V : ℝ) / c)
    refine ⟨r, expander_ball_exceeds_half G 3 c (le_of_lt hc) hdeg hexp {v0}
      (Finset.singleton_nonempty v0) r ?_⟩
    have hbern := bernoulli_ineq (c / 3) (by positivity) r
    have h1 : 1 + c / 3 = ((3 : ℝ) + c) / 3 := by ring
    rw [h1, div_pow] at hbern
    have hrc : 3 * (Fintype.card V : ℝ) < (r : ℝ) * c := (div_lt_iff₀ hc).mp hr
    have hgt : (Fintype.card V : ℝ) < ((3 : ℝ) + c) ^ r / (3 : ℝ) ^ r := by linarith
    have h3r : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    have hmul : (Fintype.card V : ℝ) * (3 : ℝ) ^ r < ((3 : ℝ) + c) ^ r :=
      (lt_div_iff₀ h3r).mp hgt
    have hcard1 : (({v0} : Finset V).card : ℝ) = 1 := by simp
    rw [hcard1]
    have hpos : (0 : ℝ) < ((3 : ℝ) + c) ^ r := by positivity
    norm_num
    nlinarith
  let r0 := Nat.find hex
  have hr0_gt : Fintype.card V < 2 * (ball G r0 {v0}).card := Nat.find_spec hex
  have hr0_pos : 1 ≤ r0 := by
    by_contra h0
    have hr0_eq : r0 = 0 := by omega
    rw [hr0_eq] at hr0_gt
    simp only [ball, Finset.card_singleton] at hr0_gt
    omega
  have hr0_prev_le : 2 * (ball G (r0 - 1) {v0}).card ≤ Fintype.card V := by
    have hlt : r0 - 1 < r0 := by omega
    have hnot := Nat.find_min hex hlt
    omega
  have hr0_eq : r0 = (r0 - 1) + 1 := by omega
  have hgrow := expander_ball1_growth G 3 c hdeg hexp (ball G (r0 - 1) {v0})
    (ball_nonempty G (r0 - 1) (Finset.singleton_nonempty v0)) hr0_prev_le
  have hup := ball1_card_le_mul_succ G 3 hdeg (ball G (r0 - 1) {v0})
  have hball_eq : ball G r0 {v0} = ball1 G (ball G (r0 - 1) {v0}) := by
    rw [hr0_eq]; rfl
  have hlayer_eq : bfsLayer G v0 r0 = ball1 G (ball G (r0 - 1) {v0}) \ ball G (r0 - 1) {v0} := by
    rw [hr0_eq]; rfl
  have hsdiff_nat : (bfsLayer G v0 r0).card + (ball G (r0 - 1) {v0}).card =
      (ball1 G (ball G (r0 - 1) {v0})).card := by
    rw [hlayer_eq]
    exact Finset.card_sdiff_add_card_eq_card (subset_ball1 G _)
  have hsdiff : ((bfsLayer G v0 r0).card : ℝ) + ((ball G (r0 - 1) {v0}).card : ℝ) =
      ((ball1 G (ball G (r0 - 1) {v0})).card : ℝ) := by
    exact_mod_cast hsdiff_nat
  have hgt_n : (Fintype.card V : ℝ) < 8 * ((ball G (r0 - 1) {v0}).card : ℝ) := by
    rw [hball_eq] at hr0_gt
    have h8 : Fintype.card V < 8 * (ball G (r0 - 1) {v0}).card := by omega
    exact_mod_cast h8
  have hLr0_step : c * ((ball G (r0 - 1) {v0}).card : ℝ) ≤ 3 * ((bfsLayer G v0 r0).card : ℝ) := by
    norm_num at hgrow
    linarith
  have hLr0_mul : c * (Fintype.card V : ℝ) < c * (8 * ((ball G (r0 - 1) {v0}).card : ℝ)) :=
    mul_lt_mul_of_pos_left hgt_n hc
  have hLr0 : c * (Fintype.card V : ℝ) < 24 * ((bfsLayer G v0 r0).card : ℝ) := by
    linarith
  have hstrict : ∀ j < r0, (ball G j {v0}).card < (ball G (j + 1) {v0}).card := by
    intro j hj
    have hj_le : 2 * (ball G j {v0}).card ≤ Fintype.card V := by
      have hnot := Nat.find_min hex hj
      omega
    have hgj := expander_ball1_growth G 3 c hdeg hexp (ball G j {v0})
      (ball_nonempty G j (Finset.singleton_nonempty v0)) hj_le
    have hpos_card : (0 : ℝ) < ((ball G j {v0}).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos (ball_nonempty G j (Finset.singleton_nonempty v0))
    have hlt_r : ((ball G j {v0}).card : ℝ) < ((ball G (j + 1) {v0}).card : ℝ) := by
      simp only [ball]
      norm_num at hgj
      nlinarith
    exact_mod_cast hlt_r
  have hcard_ge : ∀ j ≤ r0, j + 1 ≤ (ball G j {v0}).card := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [ball]
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hstrict j (Nat.lt_of_succ_le hj)
      omega
  have hr0_le_n : r0 ≤ Fintype.card V := by
    have h1 := hcard_ge r0 le_rfl
    have h2 : (ball G r0 {v0}).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  let S_idx : Finset ℕ := Finset.Icc 1 (Fintype.card V)
  have hS_ne : S_idx.Nonempty := ⟨r0, Finset.mem_Icc.mpr ⟨hr0_pos, hr0_le_n⟩⟩
  obtain ⟨rStar, hrStar_mem, hrStar_max⟩ :=
    Finset.exists_max_image S_idx (fun r => (bfsLayer G v0 r).card) hS_ne
  have hrStar_bounds := Finset.mem_Icc.mp hrStar_mem
  have hrStar_ge_r0 : (bfsLayer G v0 r0).card ≤ (bfsLayer G v0 rStar).card :=
    hrStar_max r0 (Finset.mem_Icc.mpr ⟨hr0_pos, hr0_le_n⟩)
  have hpeak : (bfsLayer G v0 (rStar + 1)).card ≤ (bfsLayer G v0 rStar).card := by
    by_cases hlt : rStar < Fintype.card V
    · exact hrStar_max (rStar + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · have heq_n : rStar = Fintype.card V := by omega
      have hzero : (bfsLayer G v0 (Fintype.card V + 1)).card = 0 := by
        by_contra hne
        have hall : ∀ k ≤ Fintype.card V, (ball G k {v0}).card < (ball G (k + 1) {v0}).card := by
          intro k hk
          by_contra hnot
          have heq_ball : ball G k {v0} = ball G (k + 1) {v0} :=
            Finset.eq_of_subset_of_card_le (ball_mono_step G k {v0}) (by omega)
          have hstab : ∀ m : ℕ, ball G (k + m) {v0} = ball G k {v0} := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              have hstep : ball G (k + (m + 1)) {v0} = ball1 G (ball G (k + m) {v0}) := rfl
              rw [hstep, ihm]
              exact heq_ball.symm
          have h1 : ball G (Fintype.card V + 1) {v0} = ball G k {v0} := by
            have := hstab (Fintype.card V + 1 - k)
            rwa [Nat.add_sub_cancel' (by omega)] at this
          have h2 : ball G (Fintype.card V) {v0} = ball G k {v0} := by
            have := hstab (Fintype.card V - k)
            rwa [Nat.add_sub_cancel' hk] at this
          apply hne
          simp [bfsLayer, h1, h2]
        have hgrow_n : ∀ k ≤ Fintype.card V + 1, k + 1 ≤ (ball G k {v0}).card := by
          intro k
          induction k with
          | zero => intro _; simp [ball]
          | succ k ih =>
            intro hk
            have h1 := ih (Nat.le_of_succ_le hk)
            have h2 := hall k (Nat.le_of_succ_le_succ hk)
            omega
        have hbad := hgrow_n (Fintype.card V + 1) le_rfl
        have hle_univ : (ball G (Fintype.card V + 1) {v0}).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        omega
      rw [heq_n, hzero]
      exact Nat.zero_le _
  refine ⟨rStar, hrStar_bounds.1, hrStar_bounds.2, hpeak, ?_⟩
  have hex_ge : (bfsLayer G v0 r0).card ≤
      2 * (bfsLayer G v0 rStar).card - (bfsLayer G v0 (rStar + 1)).card := by
    omega
  have hex_ge_R : ((bfsLayer G v0 r0).card : ℝ) ≤
      ((2 * (bfsLayer G v0 rStar).card - (bfsLayer G v0 (rStar + 1)).card : ℕ) : ℝ) := by
    exact_mod_cast hex_ge
  linarith

end ExpanderBFSPeakCollision

section SparseCutDichotomy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact internal degree sum identity for any subset `S` in a `d`-regular graph:
`∑_{v ∈ S} deg_{G[S]}(v) + e(S, V \ S) = d |S|`. -/
theorem sparse_cut_induced_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hreg : ∀ v : V, G.degree v = d) (S : Finset V) :
    (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + edgeCut G S = d * S.card := by
  classical
  have h1 : ∀ u ∈ S,
      (G.neighborFinset u ∩ S).card + (∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0) = d := by
    intro u _
    have hcomp : (∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0) = (G.neighborFinset u ∩ Sᶜ).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hcomp]
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ Sᶜ) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ Sᶜ) = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    rw [hunion, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hcut_eq : edgeCut G S = ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 := by
    unfold edgeCut
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp
  rw [hcut_eq, ← Finset.sum_add_distrib]
  calc
    ∑ u ∈ S, ((G.neighborFinset u ∩ S).card + ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0)
        = ∑ _u ∈ S, d := Finset.sum_congr rfl h1
    _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Unified Unbounded-`n` Cubic Dichotomy: Every finite cubic graph `G` (`n ≥ 2`)
either has a sparse cut `S` (`1 ≤ |S| ≤ n/2`, `e(S, V \ S) < c |S|`) whose induced
subgraph has average degree `> 3 - c`, OR `G` is a uniform `c`-expander possessing
(i) `O(log n)` diameter, (ii) the robust forbidden-set short path connector, and
(iii) linear `Ω(n)` BFS peak-layer collision excess from every root vertex. -/
theorem cubic_unbounded_n_expander_or_sparse_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (hc : 0 < c) (hreg : ∀ v : V, G.degree v = 3) (hn : 2 ≤ Fintype.card V) :
    (∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ Fintype.card V ∧
      (edgeCut G S : ℝ) < c * (S.card : ℝ) ∧
      (3 - c) * (S.card : ℝ) < ((∑ u ∈ S, (G.neighborFinset u ∩ S).card : ℕ) : ℝ)) ∨
    (IsEdgeExpander G c ∧
      (∀ r : ℕ, (3 : ℝ) ^ r * (Fintype.card V : ℝ) < 2 * ((3 : ℝ) + c) ^ r →
        ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ 2 * r) ∧
      (∀ v0 : V, ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card V ∧
        (bfsLayer G v0 (r + 1)).card ≤ (bfsLayer G v0 r).card ∧
        c * (Fintype.card V : ℝ) <
          24 * ((2 * (bfsLayer G v0 r).card - (bfsLayer G v0 (r + 1)).card : ℕ) : ℝ))) := by
  by_cases hexp : IsEdgeExpander G c
  · right
    have hdeg : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
    refine ⟨hexp, ?_, ?_⟩
    · intro r hT u v
      exact expander_diameter_le G 3 c (le_of_lt hc) hdeg hexp r hT u v
    · intro v0
      exact cubic_expander_linear_bfs_peak_collision G c hc hdeg hexp hn v0
  · left
    unfold IsEdgeExpander at hexp
    push Not at hexp
    rcases hexp with ⟨S, hS, hHalf, hCut⟩
    refine ⟨S, hS, hHalf, hCut, ?_⟩
    have hid_nat := sparse_cut_induced_degree_sum G 3 hreg S
    have hid : ((∑ u ∈ S, (G.neighborFinset u ∩ S).card : ℕ) : ℝ) + (edgeCut G S : ℝ) =
        3 * (S.card : ℝ) := by
      exact_mod_cast hid_nat
    linarith

end SparseCutDichotomy

#print axioms expander_ball1_growth
#print axioms expander_ball_growth_iter
#print axioms expander_ball_exceeds_half
#print axioms expander_short_path_between_sets
#print axioms expander_diameter_le
#print axioms expander_robust_ball1_growth
#print axioms expander_robust_ball_growth_iter
#print axioms expander_robust_short_path_avoiding
#print axioms exists_pow2_in_interval
#print axioms exists_pow2_in_even_interval
#print axioms brown_subset_sum_complete
#print axioms brown_even_subset_sum_complete
#print axioms hasPower_of_complete_adjuster_necklace
#print axioms hasPower_of_even_adjuster_necklace
#print axioms hasPower_of_dyadic_adjuster_necklace
#print axioms cubic_expander_linear_bfs_peak_collision
#print axioms sparse_cut_induced_degree_sum
#print axioms cubic_unbounded_n_expander_or_sparse_cut

end E64Wave12Agent3
