import Mathlib

/-!
# Wave 6: All-`M` 2-Adic Structural Closures for Subcase 1

This file formalizes four unconditional all-`M` (`M ≥ 1`) theorems restricting Subcase 1
(`E_H(β) = 0, E_P(β) = 0, O_P(β) ≤ -2`) of the Height-4 Eq. (83) ODE
  `4x (P^2)' + 8 P^2 - 8 P + 3 - λ x = 3 H^2`
with `P(0) = P'(0) = H(0) = 1`, `deg P = deg H = M`, and `v_2(λ) = 2`:

1. **Theorem C1 (`theorem_C1_subcase1_beta_ge_neg_half`)**: `-1/2 ≤ β` unconditionally.
2. **Theorem C2 (`theorem_C2_subcase1_beta_ge_neg_quarter`)**: Whenever `O_P(β) ≥ -2`
   (in particular `O_P(β) = -2`), `-1/4 ≤ β` unconditionally.
3. **Theorem C3a (`theorem_C3a_subcase1_strict_OP_val_bound`)**: Whenever `O_P(β) < -2`,
   every active odd index `j` of `P` at `α = β` satisfies `0 ≤ 3 + v_2(j + 1) + 2 O_P(β)`
   and in particular `j % 4 = 3` (i.e. `U = 0` in the `𝔽₂`-residue split).
4. **Theorem C3b (`theorem_C3b_subcase1_strict_OP_even_pos`)**: Whenever `O_P(β) < -2`,
   every even index `k ≥ 2` of `P` satisfies `v_2(p_k) + k β > 0` (i.e. `E_P^+(β) > 0`, `A_bar = 1`).
-/

namespace JC2.Wave6Subcase1

open Finset

structure TwoAdicVal (K : Type*) [CommRing K] where
  v : K → WithTop ℝ
  v_zero : v 0 = ⊤
  v_eq_top_iff : ∀ a, v a = ⊤ ↔ a = 0
  v_mul : ∀ a b, v (a * b) = v a + v b
  v_add_min : ∀ a b, min (v a) (v b) ≤ v (a + b)
  v_neg : ∀ a, v (-a) = v a
  v_natCast : ∀ n : ℕ, n ≠ 0 → v (n : K) = ((n.factorization 2 : ℕ) : ℝ)

lemma fac2_odd (k : ℕ) : (2 * k + 1).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma fac2_two : (2 : ℕ).factorization 2 = 1 := by
  simpa using Nat.Prime.factorization_self Nat.prime_two

lemma fac2_two_mul (n : ℕ) (hn : n ≠ 0) : (2 * n).factorization 2 = 1 + n.factorization 2 := by
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, fac2_two]

lemma fac2_four_mul (n : ℕ) (hn : n ≠ 0) : (4 * n).factorization 2 = 2 + n.factorization 2 := by
  have h : 4 * n = 2 * (2 * n) := by omega
  rw [h, fac2_two_mul (2 * n) (by omega), fac2_two_mul n hn]; omega

lemma fac2_eight_mul (n : ℕ) (hn : n ≠ 0) : (8 * n).factorization 2 = 3 + n.factorization 2 := by
  have h : 8 * n = 2 * (4 * n) := by omega
  rw [h, fac2_two_mul (4 * n) (by omega), fac2_four_mul n hn]; omega

namespace TwoAdicVal

variable {K : Type*} [CommRing K] (V : TwoAdicVal K)

lemma v_ne_top_iff (a : K) : V.v a ≠ ⊤ ↔ a ≠ 0 := by
  rw [ne_eq, V.v_eq_top_iff]

lemma v_one : V.v 1 = ((0 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 1 (by decide)
  simpa using h

lemma one_ne_zero (V : TwoAdicVal K) : (1 : K) ≠ 0 := by
  intro h
  have h1 := congrArg V.v h
  rw [V.v_one, V.v_zero] at h1
  exact WithTop.coe_ne_top h1

lemma v_two : V.v (2 : K) = ((1 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 2 (by decide)
  simpa [fac2_two] using h

lemma v_three : V.v (3 : K) = ((0 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 3 (by decide)
  have hf : (3 : ℕ).factorization 2 = 0 := fac2_odd 1
  simpa [hf] using h

lemma v_six : V.v (6 : K) = ((1 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 6 (by decide)
  have hf : (6 : ℕ).factorization 2 = 1 := by
    have : (6 : ℕ) = 2 * 3 := by decide
    rw [this, fac2_two_mul 3 (by decide), fac2_odd 1]
  simpa [hf] using h

lemma v_eight : V.v (8 : K) = ((3 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 8 (by decide)
  have hf : (8 : ℕ).factorization 2 = 3 := by
    have : (8 : ℕ) = 8 * 1 := by decide
    rw [this, fac2_eight_mul 1 (by decide)]; simp
  simpa [hf] using h

lemma v_sixteen : V.v (16 : K) = ((4 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 16 (by decide)
  have hf : (16 : ℕ).factorization 2 = 4 := by
    have : (16 : ℕ) = 8 * 2 := by decide
    rw [this, fac2_eight_mul 2 (by decide), fac2_two]
  simpa [hf] using h

lemma v_sub_min (a b : K) : min (V.v a) (V.v b) ≤ V.v (a - b) := by
  rw [sub_eq_add_neg, ← V.v_neg b]
  exact V.v_add_min a (-b)

lemma v_add_eq_left {a b : K} (h : V.v a < V.v b) : V.v (a + b) = V.v a := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have h1 : V.v a = V.v ((a + b) - b) := by congr 1; ring
    have h2 : min (V.v (a + b)) (V.v b) ≤ V.v a := by
      rw [h1]; exact V.v_sub_min (a + b) b
    have h3 : V.v a < min (V.v (a + b)) (V.v b) := lt_min hlt h
    exact not_le_of_gt h3 h2
  · exact le_trans (le_min le_rfl (le_of_lt h)) (V.v_add_min a b)

lemma v_add_eq_right {a b : K} (h : V.v b < V.v a) : V.v (a + b) = V.v b := by
  rw [add_comm]; exact V.v_add_eq_left h

lemma v_sub_eq_right {a b : K} (h : V.v b < V.v a) : V.v (a - b) = V.v b := by
  rw [sub_eq_add_neg, ← V.v_neg b]
  exact V.v_add_eq_right (by rwa [V.v_neg])

lemma v_sum_ge {ι : Type*} (s : Finset ι) (f : ι → K) (c : WithTop ℝ)
    (h : ∀ i ∈ s, c ≤ V.v (f i)) : c ≤ V.v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [V.v_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : c ≤ V.v (f a) := h a (Finset.mem_insert_self a s)
    have h2 : c ≤ V.v (∑ i ∈ s, f i) := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact le_trans (le_min h1 h2) (V.v_add_min _ _)

lemma v_sum_gt {ι : Type*} (s : Finset ι) (f : ι → K) (c : ℝ)
    (h : ∀ i ∈ s, (c : WithTop ℝ) < V.v (f i)) : (c : WithTop ℝ) < V.v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [V.v_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : (c : WithTop ℝ) < V.v (f a) := h a (Finset.mem_insert_self a s)
    have h2 : (c : WithTop ℝ) < V.v (∑ i ∈ s, f i) := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact lt_of_lt_of_le (lt_min h1 h2) (V.v_add_min _ _)

noncomputable def vr (a : K) : ℝ :=
  (V.v a).untopD 0

lemma coe_vr {a : K} (ha : a ≠ 0) : (V.vr a : WithTop ℝ) = V.v a := by
  unfold vr
  have hnt : V.v a ≠ ⊤ := (V.v_ne_top_iff a).2 ha
  cases hv : V.v a with
  | top => exact absurd hv hnt
  | coe r => rfl

end TwoAdicVal

def conv {K : Type*} [CommRing K] (f g : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

structure Height4Sol (K : Type*) [CommRing K] (V : TwoAdicVal K) (M : ℕ) where
  p : ℕ → K
  h : ℕ → K
  lam : K
  hM_pos : 1 ≤ M
  p_zero_gt : ∀ k > M, p k = 0
  h_zero_gt : ∀ k > M, h k = 0
  p0 : p 0 = 1
  p1 : p 1 = 1
  h0 : h 0 = 1
  pM_ne : p M ≠ 0
  hM_ne : h M ≠ 0
  v_lam : V.v lam = ((2 : ℝ) : WithTop ℝ)
  ode_coeff : ∀ n : ℕ,
    (4 * (n + 2) : K) * conv p p n - (8 : K) * p n
      + (if n = 0 then (3 : K) else 0)
      - (if n = 1 then lam else 0)
    = (3 : K) * conv h h n

namespace Height4Sol

open Classical

variable {K : Type*} [CommRing K] {V : TwoAdicVal K} {M : ℕ} (S : Height4Sol K V M)

lemma h1_eq : (16 : K) - S.lam = (6 : K) * S.h 1 := by
  have h1 := S.ode_coeff 1
  simp only [conv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, S.p0, S.p1, S.h0, one_mul, mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1
  linear_combination h1

lemma v_h1 : V.v (S.h 1) = ((1 : ℝ) : WithTop ℝ) := by
  have heq := S.h1_eq
  have hv_lhs : V.v ((16 : K) - S.lam) = ((2 : ℝ) : WithTop ℝ) := by
    rw [V.v_sub_eq_right]
    · exact S.v_lam
    · rw [S.v_lam, V.v_sixteen]
      exact WithTop.coe_lt_coe.mpr (by norm_num)
  rw [heq, V.v_mul, V.v_six] at hv_lhs
  cases hv : V.v (S.h 1) with
  | top => rw [hv, WithTop.add_top] at hv_lhs; exact absurd hv_lhs WithTop.top_ne_coe
  | coe r =>
    rw [hv, ← WithTop.coe_add] at hv_lhs
    have hr : (1 : ℝ) + r = 2 := WithTop.coe_eq_coe.mp hv_lhs
    exact WithTop.coe_eq_coe.mpr (by linarith)

lemma h1_ne : S.h 1 ≠ 0 := by
  rw [← V.v_ne_top_iff, S.v_h1]
  exact WithTop.coe_ne_top

noncomputable def suppEvenP : Finset ℕ := (range (M + 1)).filter (fun k => Even k ∧ S.p k ≠ 0)
noncomputable def suppOddP : Finset ℕ := (range (M + 1)).filter (fun k => Odd k ∧ S.p k ≠ 0)
noncomputable def suppEvenH : Finset ℕ := (range (M + 1)).filter (fun k => Even k ∧ S.h k ≠ 0)
noncomputable def suppOddH : Finset ℕ := (range (M + 1)).filter (fun k => Odd k ∧ S.h k ≠ 0)

lemma suppEvenP_nonempty : S.suppEvenP.Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩, by rw [S.p0]; exact V.one_ne_zero⟩⟩

lemma suppOddP_nonempty : S.suppOddP.Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := S.hM_pos; omega), ⟨0, rfl⟩, by rw [S.p1]; exact V.one_ne_zero⟩⟩

lemma suppEvenH_nonempty : S.suppEvenH.Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩, by rw [S.h0]; exact V.one_ne_zero⟩⟩

lemma suppOddH_nonempty : S.suppOddH.Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := S.hM_pos; omega), ⟨0, rfl⟩, S.h1_ne⟩⟩

noncomputable def E_P (α : ℝ) : ℝ := S.suppEvenP.inf' S.suppEvenP_nonempty (fun k => V.vr (S.p k) + (k : ℝ) * α)
noncomputable def O_P (α : ℝ) : ℝ := S.suppOddP.inf' S.suppOddP_nonempty (fun k => V.vr (S.p k) + (k : ℝ) * α)
noncomputable def E_H (α : ℝ) : ℝ := S.suppEvenH.inf' S.suppEvenH_nonempty (fun k => V.vr (S.h k) + (k : ℝ) * α)
noncomputable def O_H (α : ℝ) : ℝ := S.suppOddH.inf' S.suppOddH_nonempty (fun k => V.vr (S.h k) + (k : ℝ) * α)

lemma E_P_le (α : ℝ) {k : ℕ} (hk : Even k) :
    ((S.E_P α : ℝ) : WithTop ℝ) ≤ V.v (S.p k) + ((k : ℝ) * α : ℝ) := by
  by_cases hp : S.p k = 0
  · simp [hp, V.v_zero]
  · have hkM : k ≤ M := by by_contra hgt; push Not at hgt; exact hp (S.p_zero_gt k hgt)
    have hmem : k ∈ S.suppEvenP := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hp⟩
    rw [← V.coe_vr hp, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma O_P_le (α : ℝ) {k : ℕ} (hk : Odd k) :
    ((S.O_P α : ℝ) : WithTop ℝ) ≤ V.v (S.p k) + ((k : ℝ) * α : ℝ) := by
  by_cases hp : S.p k = 0
  · simp [hp, V.v_zero]
  · have hkM : k ≤ M := by by_contra hgt; push Not at hgt; exact hp (S.p_zero_gt k hgt)
    have hmem : k ∈ S.suppOddP := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hp⟩
    rw [← V.coe_vr hp, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma E_H_le (α : ℝ) {k : ℕ} (hk : Even k) :
    ((S.E_H α : ℝ) : WithTop ℝ) ≤ V.v (S.h k) + ((k : ℝ) * α : ℝ) := by
  by_cases hh : S.h k = 0
  · simp [hh, V.v_zero]
  · have hkM : k ≤ M := by by_contra hgt; push Not at hgt; exact hh (S.h_zero_gt k hgt)
    have hmem : k ∈ S.suppEvenH := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hh⟩
    rw [← V.coe_vr hh, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma O_H_le (α : ℝ) {k : ℕ} (hk : Odd k) :
    ((S.O_H α : ℝ) : WithTop ℝ) ≤ V.v (S.h k) + ((k : ℝ) * α : ℝ) := by
  by_cases hh : S.h k = 0
  · simp [hh, V.v_zero]
  · have hkM : k ≤ M := by by_contra hgt; push Not at hgt; exact hh (S.h_zero_gt k hgt)
    have hmem : k ∈ S.suppOddH := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hh⟩
    rw [← V.coe_vr hh, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma exists_min_index {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ) :
    ∃ k₀ ∈ s, f k₀ = s.inf' hs f ∧ ∀ k ∈ s, f k = s.inf' hs f → k₀ ≤ k := by
  set m := s.inf' hs f
  set T := s.filter (fun k => f k = m)
  have hT : T.Nonempty := by
    obtain ⟨k, hk, hfk⟩ := Finset.exists_mem_eq_inf' hs f
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hfk.symm⟩⟩
  refine ⟨T.min' hT, (Finset.mem_filter.mp (Finset.min'_mem T hT)).1,
    (Finset.mem_filter.mp (Finset.min'_mem T hT)).2, fun k hk hfk =>
      Finset.min'_le T k (Finset.mem_filter.mpr ⟨hk, hfk⟩)⟩

lemma conv_odd_eq_two_mul (f : ℕ → K) (n : ℕ) (hodd : Odd n) :
    conv f f n = (2 : K) * ∑ i ∈ (range (n + 1)).filter Even, f i * f (n - i) := by
  unfold conv
  have hpart : range (n + 1) = (range (n + 1)).filter Even ∪ (range (n + 1)).filter Odd := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk; rcases Nat.even_or_odd k with he | ho
      · exact Or.inl ⟨hk, he⟩
      · exact Or.inr ⟨hk, ho⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint ((range (n + 1)).filter Even) ((range (n + 1)).filter Odd) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
  have hbij : ∑ i ∈ (range (n + 1)).filter Odd, f i * f (n - i)
      = ∑ i ∈ (range (n + 1)).filter Even, f i * f (n - i) := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hi.2
      exact ⟨by omega, ⟨r - s, by omega⟩⟩
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hj.2
      exact ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r - s, by omega⟩⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [show n - (n - i) = i by omega, mul_comm]
  conv_lhs => rw [hpart, Finset.sum_union hdisj, hbij]
  ring

lemma v_conv_odd_ge (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ k, Even k → (E : WithTop ℝ) ≤ V.v (f k) + ((k : ℝ) * α : ℝ))
    (hO : ∀ k, Odd k → (O : WithTop ℝ) ≤ V.v (f k) + ((k : ℝ) * α : ℝ))
    (n : ℕ) (hodd : Odd n) :
    ((1 + E + O : ℝ) : WithTop ℝ) ≤ V.v (conv f f n) + ((n : ℝ) * α : ℝ) := by
  rw [conv_odd_eq_two_mul f n hodd, V.v_mul, V.v_two]
  have hsum : ((E + O - (n : ℝ) * α : ℝ) : WithTop ℝ) ≤
      V.v (∑ i ∈ (range (n + 1)).filter Even, f i * f (n - i)) := by
    apply V.v_sum_ge
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hni_odd : Odd (n - i) := by obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hi.2; exact ⟨r - s, by omega⟩
    have h1 := hE i hi.2
    have h2 := hO (n - i) hni_odd
    rw [V.v_mul]
    cases hv1 : V.v (f i) with
    | top => simp
    | coe x =>
      cases hv2 : V.v (f (n - i)) with
      | top => simp
      | coe y =>
        rw [hv1, ← WithTop.coe_add] at h1; rw [hv2, ← WithTop.coe_add] at h2
        have hx := WithTop.coe_le_coe.mp h1; have hy := WithTop.coe_le_coe.mp h2
        have hcast : ((n - i : ℕ) : ℝ) + (i : ℝ) = (n : ℝ) := by exact_mod_cast (show n - i + i = n by omega)
        have hmul : ((n - i : ℕ) : ℝ) * α + (i : ℝ) * α = (n : ℝ) * α := by rw [← add_mul, hcast]
        rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by linarith)
  cases hvs : V.v (∑ i ∈ (range (n + 1)).filter Even, f i * f (n - i)) with
  | top => simp
  | coe z =>
    rw [hvs] at hsum; rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hsum])

lemma conv_double_split (f : ℕ → K) (k : ℕ) :
    conv f f (2 * k) = f k * f k + (2 : K) * ∑ i ∈ range k, f i * f (2 * k - i) := by
  unfold conv
  have hk_mem : k ∈ range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hk_mem, show 2 * k - k = k by omega]
  have hpart : (range (2 * k + 1)).erase k = range k ∪ Finset.Ico (k + 1) (2 * k + 1) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (range k) (Finset.Ico (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  have hbij : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), f i * f (2 * k - i)
      = ∑ i ∈ range k, f i * f (2 * k - i) := by
    refine Finset.sum_bij (fun i _ => 2 * k - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨2 * k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi
      rw [show 2 * k - (2 * k - i) = i by omega, mul_comm]
  conv_lhs => rw [hpart, Finset.sum_union hdisj, hbij]
  ring

lemma v_cross_sum_ge (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ j, Even j → (E : WithTop ℝ) ≤ V.v (f j) + ((j : ℝ) * α : ℝ))
    (hO : ∀ j, Odd j → (O : WithTop ℝ) ≤ V.v (f j) + ((j : ℝ) * α : ℝ))
    (k : ℕ) :
    ((min (2 * E) (2 * O) : ℝ) : WithTop ℝ) ≤
      V.v (∑ i ∈ range k, f i * f (2 * k - i)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
  have hsum : ((min (2 * E) (2 * O) - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) ≤
      V.v (∑ i ∈ range k, f i * f (2 * k - i)) := by
    apply V.v_sum_ge
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    rw [V.v_mul]
    rcases Nat.even_or_odd i with he | ho
    · have h2 : Even (2 * k - i) := by obtain ⟨r, hr⟩ := he; exact ⟨k - r, by omega⟩
      have ha := hE i he; have hb := hE (2 * k - i) h2
      cases hv1 : V.v (f i) with
      | top => simp
      | coe x =>
        cases hv2 : V.v (f (2 * k - i)) with
        | top => simp
        | coe y =>
          rw [hv1, ← WithTop.coe_add] at ha; rw [hv2, ← WithTop.coe_add] at hb
          have hx := WithTop.coe_le_coe.mp ha; have hy := WithTop.coe_le_coe.mp hb
          have hcast : (i : ℝ) + ((2 * k - i : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show i + (2 * k - i) = 2 * k by omega)
          have hmul : (i : ℝ) * α + ((2 * k - i : ℕ) : ℝ) * α = ((2 * k : ℕ) : ℝ) * α := by rw [← add_mul, hcast]
          rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by linarith [min_le_left (2 * E) (2 * O)])
    · have h2 : Odd (2 * k - i) := by obtain ⟨r, hr⟩ := ho; exact ⟨k - r - 1, by omega⟩
      have ha := hO i ho; have hb := hO (2 * k - i) h2
      cases hv1 : V.v (f i) with
      | top => simp
      | coe x =>
        cases hv2 : V.v (f (2 * k - i)) with
        | top => simp
        | coe y =>
          rw [hv1, ← WithTop.coe_add] at ha; rw [hv2, ← WithTop.coe_add] at hb
          have hx := WithTop.coe_le_coe.mp ha; have hy := WithTop.coe_le_coe.mp hb
          have hcast : (i : ℝ) + ((2 * k - i : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast (show i + (2 * k - i) = 2 * k by omega)
          have hmul : (i : ℝ) * α + ((2 * k - i : ℕ) : ℝ) * α = ((2 * k : ℕ) : ℝ) * α := by rw [← add_mul, hcast]
          rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by linarith [min_le_right (2 * E) (2 * O)])
  cases hv : V.v (∑ i ∈ range k, f i * f (2 * k - i)) with
  | top => simp
  | coe z =>
    rw [hv] at hsum; rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hsum])

lemma v_conv_double_odd_exact (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ i, Even i → (E : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (hO : ∀ i, Odd i → (O : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (j : ℕ) (hfj : f j ≠ 0) (hatt : V.vr (f j) + (j : ℝ) * α = O)
    (hdom : 2 * O < 1 + 2 * E) :
    V.v (conv f f (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ) = ((2 * O : ℝ) : WithTop ℝ) := by
  rw [conv_double_split f j]
  have hdiag : V.v (f j * f j) = ((2 * O - ((2 * j : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, ← V.coe_vr hfj, ← WithTop.coe_add]; congr 1; push_cast; linarith
  have hcross := v_cross_sum_ge f E O α hE hO j
  have hlt : V.v (f j * f j) < V.v ((2 : K) * ∑ i ∈ range j, f i * f (2 * j - i)) := by
    rw [hdiag, V.v_mul, V.v_two]
    cases hv : V.v (∑ i ∈ range j, f i * f (2 * j - i)) with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hcross
      have hz := WithTop.coe_le_coe.mp hcross
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by
        rcases min_cases (2 * E) (2 * O) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hz; linarith
        · rw [h] at hz; linarith)
  rw [V.v_add_eq_left hlt, hdiag, ← WithTop.coe_add]; congr 1; ring

lemma v_conv_double_odd_ge (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ i, Even i → (E : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (hO : ∀ i, Odd i → (O : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (j : ℕ) (hj : Odd j) :
    ((min (2 * O) (1 + 2 * E) : ℝ) : WithTop ℝ) ≤
      V.v (conv f f (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
  rw [conv_double_split f j]
  have hdiag : ((2 * O : ℝ) : WithTop ℝ) ≤ V.v (f j * f j) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul]; have ha := hO j hj
    cases hv : V.v (f j) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at ha; rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by push_cast; linarith [WithTop.coe_le_coe.mp ha])
  have hcross := v_cross_sum_ge f E O α hE hO j
  have h2cross : ((min (1 + 2 * E) (1 + 2 * O) : ℝ) : WithTop ℝ) ≤
      V.v ((2 : K) * ∑ i ∈ range j, f i * f (2 * j - i)) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul, V.v_two]
    cases hv : V.v (∑ i ∈ range j, f i * f (2 * j - i)) with
    | top => simp
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hcross; have hz := WithTop.coe_le_coe.mp hcross
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by
        rcases min_cases (2 * E) (2 * O) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hz; linarith [min_le_left (1 + 2 * E) (1 + 2 * O)]
        · rw [h] at hz; linarith [min_le_right (1 + 2 * E) (1 + 2 * O)])
  have h1 : ((min (2 * O) (1 + 2 * E) - ((2 * j : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) ≤ V.v (f j * f j) := by
    cases hv : V.v (f j * f j) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at hdiag
      exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hdiag, min_le_left (2 * O) (1 + 2 * E)])
  have h2 : ((min (2 * O) (1 + 2 * E) - ((2 * j : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) ≤
      V.v ((2 : K) * ∑ i ∈ range j, f i * f (2 * j - i)) := by
    cases hv : V.v ((2 : K) * ∑ i ∈ range j, f i * f (2 * j - i)) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at h2cross; have hx := WithTop.coe_le_coe.mp h2cross
      exact WithTop.coe_le_coe.mpr (by
        rcases min_cases (1 + 2 * E) (1 + 2 * O) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hx; linarith [min_le_right (2 * O) (1 + 2 * E)]
        · rw [h] at hx; linarith [min_le_left (2 * O) (1 + 2 * E)])
  have hadd := le_trans (le_min h1 h2) (V.v_add_min _ _)
  cases hv : V.v (f j * f j + (2 : K) * ∑ i ∈ range j, f i * f (2 * j - i)) with
  | top => simp
  | coe x =>
    rw [hv] at hadd; rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hadd])

/-! ### Wave 6 Main Theorems (C1, C2, C3a, C3b) -/

lemma v_h2_of_subcase1_neg_beta (β : ℝ) (hβ_neg : β < 0) (hEP_β : S.E_P β = 0) :
    V.v (S.h 2) = ((1 : ℝ) : WithTop ℝ) := by
  have hn2 := S.ode_coeff 2
  simp only [conv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide, S.p0, S.p1, S.h0, one_mul, mul_one,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero, sub_zero] at hn2
  have h6h2_eq : (6 : K) * S.h 2 = (24 : K) * S.p 2 + (16 : K) - (3 : K) * (S.h 1 * S.h 1) := by
    linear_combination -hn2
  have hv_h1sq : V.v ((3 : K) * (S.h 1 * S.h 1)) = ((2 : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, V.v_three, V.v_mul, S.v_h1, ← WithTop.coe_add, ← WithTop.coe_add]; norm_num
  have hv_24 : V.v (24 : K) = ((3 : ℝ) : WithTop ℝ) := by
    have h := V.v_natCast 24 (by decide)
    have hf : (24 : ℕ).factorization 2 = 3 := by
      have : (24 : ℕ) = 8 * 3 := by decide
      rw [this, fac2_eight_mul 3 (by decide), fac2_odd 1]
    simpa [hf] using h
  have hv_24p2 : ((2 : ℝ) : WithTop ℝ) < V.v ((24 : K) * S.p 2) := by
    rw [V.v_mul, hv_24]
    have hp2 := S.E_P_le β (⟨1, rfl⟩ : Even 2)
    rw [hEP_β] at hp2
    cases hv : V.v (S.p 2) with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe x =>
      rw [hv, ← WithTop.coe_add] at hp2
      have hx : (0 : ℝ) ≤ x + (2 : ℕ) * β := WithTop.coe_le_coe.mp hp2
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by push_cast at hx; linarith)
  have hv_sum : ((2 : ℝ) : WithTop ℝ) < V.v ((24 : K) * S.p 2 + (16 : K)) :=
    lt_of_lt_of_le (lt_min hv_24p2 (by rw [V.v_sixteen]; exact WithTop.coe_lt_coe.mpr (by norm_num)))
      (V.v_add_min _ _)
  have hv_6h2 : V.v ((6 : K) * S.h 2) = ((2 : ℝ) : WithTop ℝ) := by
    rw [h6h2_eq, V.v_sub_eq_right (by rw [hv_h1sq]; exact hv_sum), hv_h1sq]
  rw [V.v_mul, V.v_six] at hv_6h2
  cases hv : V.v (S.h 2) with
  | top => rw [hv, WithTop.add_top] at hv_6h2; exact absurd hv_6h2 WithTop.top_ne_coe
  | coe x =>
    rw [hv, ← WithTop.coe_add] at hv_6h2
    have hx : (1 : ℝ) + x = 2 := WithTop.coe_eq_coe.mp hv_6h2
    exact WithTop.coe_eq_coe.mpr (by linarith)

/-- **Theorem C1 (all `M ≥ 1`)**: In Subcase 1 (`E_H(β) = E_P(β) = 0`), `-1/2 ≤ β`. -/
theorem theorem_C1_subcase1_beta_ge_neg_half (β : ℝ)
    (hEH_β : S.E_H β = 0)
    (hEP_β : S.E_P β = 0) : -1 / 2 ≤ β := by
  by_cases hneg : β < 0
  · have hv2 := S.v_h2_of_subcase1_neg_beta β hneg hEP_β
    have hle := S.E_H_le β (⟨1, rfl⟩ : Even 2)
    rw [hEH_β, hv2, ← WithTop.coe_add] at hle
    have := WithTop.coe_le_coe.mp hle
    norm_num at this; linarith
  · linarith

/-- **Theorem C2 (all `M ≥ 1`)**: In Subcase 1 with `O_P(β) ≥ -2`, `-1/4 ≤ β`. -/
theorem theorem_C2_subcase1_beta_ge_neg_quarter (β : ℝ)
    (hEH_β : S.E_H β = 0)
    (hOH_β : 0 ≤ S.O_H β)
    (hEP_β : S.E_P β = 0)
    (hOP_β : -2 ≤ S.O_P β) : -1 / 4 ≤ β := by
  by_cases hneg : β < 0
  · have hv2 := S.v_h2_of_subcase1_neg_beta β hneg hEP_β
    have hn4 := S.ode_coeff 4
    simp only [conv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, show (4 : ℕ) - 1 = 3 by decide, show (4 : ℕ) - 2 = 2 by decide,
      show (4 : ℕ) - 3 = 1 by decide, S.p0, S.p1, S.h0, one_mul, mul_one,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero, sub_zero] at hn4
    have h6h4_eq : (6 : K) * S.h 4 =
        ((40 : K) * S.p 4 + (48 : K) * S.p 3 + (24 : K) * (S.p 2 * S.p 2) - (6 : K) * (S.h 1 * S.h 3))
        - (3 : K) * (S.h 2 * S.h 2) := by
      linear_combination -hn4
    have hv_h2sq : V.v ((3 : K) * (S.h 2 * S.h 2)) = ((2 : ℝ) : WithTop ℝ) := by
      rw [V.v_mul, V.v_three, V.v_mul, hv2, ← WithTop.coe_add, ← WithTop.coe_add]; norm_num
    have hv_40 : V.v (40 : K) = ((3 : ℝ) : WithTop ℝ) := by
      have h := V.v_natCast 40 (by decide)
      have hf : (40 : ℕ).factorization 2 = 3 := by
        have : (40 : ℕ) = 8 * 5 := by decide
        rw [this, fac2_eight_mul 5 (by decide), fac2_odd 2]
      simpa [hf] using h
    have hv_48 : V.v (48 : K) = ((4 : ℝ) : WithTop ℝ) := by
      have h := V.v_natCast 48 (by decide)
      have hf : (48 : ℕ).factorization 2 = 4 := by
        have : (48 : ℕ) = 8 * 6 := by decide
        have h6 : (6 : ℕ) = 2 * 3 := by decide
        rw [this, fac2_eight_mul 6 (by decide), h6, fac2_two_mul 3 (by decide), fac2_odd 1]
      simpa [hf] using h
    have hv_24 : V.v (24 : K) = ((3 : ℝ) : WithTop ℝ) := by
      have h := V.v_natCast 24 (by decide)
      have hf : (24 : ℕ).factorization 2 = 3 := by
        have : (24 : ℕ) = 8 * 3 := by decide
        rw [this, fac2_eight_mul 3 (by decide), fac2_odd 1]
      simpa [hf] using h
    have ht1 : ((2 : ℝ) : WithTop ℝ) < V.v ((40 : K) * S.p 4) := by
      rw [V.v_mul, hv_40]
      have hp4 := S.E_P_le β (⟨2, rfl⟩ : Even 4)
      rw [hEP_β] at hp4
      cases hv : V.v (S.p 4) with
      | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
      | coe x =>
        rw [hv, ← WithTop.coe_add] at hp4
        have hx : (0 : ℝ) ≤ x + (4 : ℕ) * β := WithTop.coe_le_coe.mp hp4
        rw [← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by push_cast at hx; linarith)
    have ht2 : ((2 : ℝ) : WithTop ℝ) < V.v ((48 : K) * S.p 3) := by
      rw [V.v_mul, hv_48]
      have hp3 := S.O_P_le β (⟨1, rfl⟩ : Odd 3)
      cases hv : V.v (S.p 3) with
      | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
      | coe x =>
        rw [hv, ← WithTop.coe_add] at hp3
        have hx : S.O_P β ≤ x + (3 : ℕ) * β := WithTop.coe_le_coe.mp hp3
        rw [← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by push_cast at hx; linarith)
    have ht3 : ((2 : ℝ) : WithTop ℝ) < V.v ((24 : K) * (S.p 2 * S.p 2)) := by
      rw [V.v_mul (24 : K), hv_24, V.v_mul]
      have hp2 := S.E_P_le β (⟨1, rfl⟩ : Even 2)
      rw [hEP_β] at hp2
      cases hv : V.v (S.p 2) with
      | top => rw [WithTop.top_add, WithTop.add_top]; exact WithTop.coe_lt_top _
      | coe x =>
        rw [hv, ← WithTop.coe_add] at hp2
        have hx : (0 : ℝ) ≤ x + (2 : ℕ) * β := WithTop.coe_le_coe.mp hp2
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by push_cast at hx; linarith)
    have ht4 : ((2 : ℝ) : WithTop ℝ) < V.v ((6 : K) * (S.h 1 * S.h 3)) := by
      rw [V.v_mul (6 : K), V.v_six, V.v_mul, S.v_h1]
      have hh3 := S.O_H_le β (⟨1, rfl⟩ : Odd 3)
      cases hv : V.v (S.h 3) with
      | top => rw [WithTop.add_top, WithTop.add_top]; exact WithTop.coe_lt_top _
      | coe x =>
        rw [hv, ← WithTop.coe_add] at hh3
        have hx : S.O_H β ≤ x + (3 : ℕ) * β := WithTop.coe_le_coe.mp hh3
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by push_cast at hx; linarith)
    have hcomb : ((2 : ℝ) : WithTop ℝ) <
        V.v ((40 : K) * S.p 4 + (48 : K) * S.p 3 + (24 : K) * (S.p 2 * S.p 2) - (6 : K) * (S.h 1 * S.h 3)) := by
      have h12 := lt_of_lt_of_le (lt_min ht1 ht2) (V.v_add_min _ _)
      have h123 := lt_of_lt_of_le (lt_min h12 ht3) (V.v_add_min _ _)
      exact lt_of_lt_of_le (lt_min h123 ht4) (V.v_sub_min _ _)
    have hv_6h4 : V.v ((6 : K) * S.h 4) = ((2 : ℝ) : WithTop ℝ) := by
      rw [h6h4_eq, V.v_sub_eq_right (by rw [hv_h2sq]; exact hcomb), hv_h2sq]
    rw [V.v_mul, V.v_six] at hv_6h4
    have hv4 : V.v (S.h 4) = ((1 : ℝ) : WithTop ℝ) := by
      cases hv : V.v (S.h 4) with
      | top => rw [hv, WithTop.add_top] at hv_6h4; exact absurd hv_6h4 WithTop.top_ne_coe
      | coe x =>
        rw [hv, ← WithTop.coe_add] at hv_6h4
        have hx : (1 : ℝ) + x = 2 := WithTop.coe_eq_coe.mp hv_6h4
        exact WithTop.coe_eq_coe.mpr (by linarith)
    have hle := S.E_H_le β (⟨2, rfl⟩ : Even 4)
    rw [hEH_β, hv4, ← WithTop.coe_add] at hle
    have := WithTop.coe_le_coe.mp hle
    norm_num at this; linarith
  · linarith

/-- **Theorem C3a (all `M ≥ 1`)**: In Subcase 1 with `O_P(β) < -2`, every active odd index `j`
of `P` at `α = β` satisfies `0 ≤ 3 + v_2(j + 1) + 2 O_P(β)` and `j % 4 = 3`. -/
theorem theorem_C3a_subcase1_strict_OP_val_bound (β : ℝ)
    (hEH_β : S.E_H β = 0)
    (hOH_β : 0 ≤ S.O_H β)
    (hEP_β : S.E_P β = 0)
    (hOP_lt : S.O_P β < -2)
    {j : ℕ} (hj_odd : Odd j) (hpj : S.p j ≠ 0)
    (hatt : V.vr (S.p j) + (j : ℝ) * β = S.O_P β) :
    0 ≤ 3 + ((j + 1).factorization 2 : ℝ) + 2 * S.O_P β ∧ j % 4 = 3 := by
  have h2j_ne0 : 2 * j ≠ 0 := by obtain ⟨r, hr⟩ := hj_odd; omega
  have h2j_ne1 : 2 * j ≠ 1 := by omega
  have hv_coeff : V.v ((4 * (((2 * j : ℕ) : K) + 2) : K)) =
      (((3 + (j + 1).factorization 2 : ℕ) : ℝ) : WithTop ℝ) := by
    have hc : (4 * (((2 * j : ℕ) : K) + 2) : K) = ((8 * (j + 1) : ℕ) : K) := by push_cast; ring
    rw [hc, V.v_natCast (8 * (j + 1)) (by omega), fac2_eight_mul (j + 1) (by omega)]
  have hconv_p : V.v (conv S.p S.p (2 * j)) + (((2 * j : ℕ) : ℝ) * β : ℝ) =
      ((2 * S.O_P β : ℝ) : WithTop ℝ) :=
    v_conv_double_odd_exact S.p (S.E_P β) (S.O_P β) β
      (fun i hi => S.E_P_le β hi) (fun i hi => S.O_P_le β hi) j hpj hatt (by linarith)
  have hLHS_main : V.v ((4 * (((2 * j : ℕ) : K) + 2) : K) * conv S.p S.p (2 * j)) + (((2 * j : ℕ) : ℝ) * β : ℝ) =
      ((3 + ((j + 1).factorization 2 : ℝ) + 2 * S.O_P β : ℝ) : WithTop ℝ) := by
    rw [V.v_mul (4 * (((2 * j : ℕ) : K) + 2) : K), hv_coeff]
    cases hv : V.v (conv S.p S.p (2 * j)) with
    | top => rw [hv, WithTop.top_add] at hconv_p; exact absurd hconv_p WithTop.top_ne_coe
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hconv_p
      have hz := WithTop.coe_eq_coe.mp hconv_p
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_eq_coe.mpr (by push_cast at hz ⊢; linarith)
  have hbound : 0 ≤ 3 + ((j + 1).factorization 2 : ℝ) + 2 * S.O_P β := by
    by_contra hneg; push Not at hneg
    have h8p : ((0 : ℝ) : WithTop ℝ) ≤ V.v ((8 : K) * S.p (2 * j)) + (((2 * j : ℕ) : ℝ) * β : ℝ) := by
      rw [V.v_mul, V.v_eight]
      have hep := S.E_P_le β (⟨j, by omega⟩ : Even (2 * j))
      rw [hEP_β] at hep
      cases hv : V.v (S.p (2 * j)) with
      | top => simp
      | coe z =>
        rw [hv, ← WithTop.coe_add] at hep
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hep])
    have hrhs : ((0 : ℝ) : WithTop ℝ) ≤ V.v ((3 : K) * conv S.h S.h (2 * j)) + (((2 * j : ℕ) : ℝ) * β : ℝ) := by
      rw [V.v_mul, V.v_three, WithTop.coe_zero, zero_add]
      have hge := v_conv_double_odd_ge S.h (S.E_H β) (S.O_H β) β
        (fun i hi => S.E_H_le β hi) (fun i hi => S.O_H_le β hi) j hj_odd
      have hmin0 : (0 : ℝ) ≤ min (2 * S.O_H β) (1 + 2 * S.E_H β) := le_min (by linarith) (by linarith)
      exact le_trans (WithTop.coe_le_coe.mpr hmin0) hge
    have heq := S.ode_coeff (2 * j)
    simp only [h2j_ne0, h2j_ne1, ↓reduceIte, add_zero, sub_zero] at heq
    have hrearr : (4 * (((2 * j : ℕ) : K) + 2) : K) * conv S.p S.p (2 * j) =
        (3 : K) * conv S.h S.h (2 * j) + (8 : K) * S.p (2 * j) := by linear_combination heq
    have hge_all : ∀ a : K, ((0 : ℝ) : WithTop ℝ) ≤ V.v a + (((2 * j : ℕ) : ℝ) * β : ℝ) →
        ((-(((2 * j : ℕ) : ℝ) * β) : ℝ) : WithTop ℝ) ≤ V.v a := by
      intro a ha
      cases hv : V.v a with
      | top => exact le_top
      | coe x =>
        rw [hv, ← WithTop.coe_add] at ha
        exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp ha])
    have hcomb : ((-(((2 * j : ℕ) : ℝ) * β) : ℝ) : WithTop ℝ) ≤
        V.v ((4 * (((2 * j : ℕ) : K) + 2) : K) * conv S.p S.p (2 * j)) := by
      rw [hrearr]
      exact le_trans (le_min (hge_all _ hrhs) (hge_all _ h8p)) (V.v_add_min _ _)
    cases hv : V.v ((4 * (((2 * j : ℕ) : K) + 2) : K) * conv S.p S.p (2 * j)) with
    | top => rw [hv, WithTop.top_add] at hLHS_main; exact absurd hLHS_main WithTop.top_ne_coe
    | coe x =>
      rw [hv] at hcomb
      rw [hv, ← WithTop.coe_add] at hLHS_main
      linarith [WithTop.coe_le_coe.mp hcomb, WithTop.coe_eq_coe.mp hLHS_main]
  refine ⟨hbound, ?_⟩
  have hfac_gt1 : 1 < (j + 1).factorization 2 := by
    have : (1 : ℝ) < ((j + 1).factorization 2 : ℝ) := by linarith
    exact_mod_cast this
  have h4dvd : 4 ∣ j + 1 := by
    have h := dvd_trans (pow_dvd_pow 2 (show 2 ≤ (j + 1).factorization 2 by omega))
      (Nat.ordProj_dvd (j + 1) 2)
    simpa using h
  omega

/-- **Theorem C3b (all `M ≥ 1`)**: In Subcase 1 with `O_P(β) < -2`, every even index `k ≥ 2`
of `P` satisfies `v_2(p_k) + k β > 0` (i.e. `E_P^+(β) > 0`, `A_bar = 1`). -/
theorem theorem_C3b_subcase1_strict_OP_even_pos (β : ℝ)
    (hEH_β : S.E_H β = 0)
    (hOH_β : 0 ≤ S.O_H β)
    (hEP_β : S.E_P β = 0)
    (hOP_lt : S.O_P β < -2) :
    ∀ k : ℕ, Even k → 2 ≤ k → ((0 : ℝ) : WithTop ℝ) < V.v (S.p k) + ((k : ℝ) * β : ℝ) := by
  intro k hk_even hk_ge2
  by_contra hnot
  push Not at hnot
  have hle_ep := S.E_P_le β hk_even
  rw [hEP_β] at hle_ep
  have heq0 : V.v (S.p k) + ((k : ℝ) * β : ℝ) = ((0 : ℝ) : WithTop ℝ) := le_antisymm hnot hle_ep
  have hpk_ne : S.p k ≠ 0 := by
    intro hp0; rw [hp0, V.v_zero, WithTop.top_add] at heq0; exact WithTop.top_ne_coe heq0
  have hk_mem : k ∈ S.suppEvenP.erase 0 := by
    have hkM : k ≤ M := by by_contra hgt; push Not at hgt; exact hpk_ne (S.p_zero_gt k hgt)
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_even, hpk_ne⟩⟩
  set sE' := S.suppEvenP.erase 0
  have hsE' : sE'.Nonempty := ⟨k, hk_mem⟩
  have hinf_eq : sE'.inf' hsE' (fun i => V.vr (S.p i) + (i : ℝ) * β) = 0 := by
    apply le_antisymm
    · calc sE'.inf' hsE' (fun i => V.vr (S.p i) + (i : ℝ) * β)
          ≤ V.vr (S.p k) + (k : ℝ) * β := Finset.inf'_le _ hk_mem
        _ = 0 := by
          rw [← V.coe_vr hpk_ne, ← WithTop.coe_add] at heq0
          exact WithTop.coe_eq_coe.mp heq0
    · rw [Finset.le_inf'_iff]
      intro i hi
      have hi_mem := Finset.mem_of_mem_erase hi
      calc (0 : ℝ) = S.E_P β := hEP_β.symm
        _ ≤ V.vr (S.p i) + (i : ℝ) * β := Finset.inf'_le _ hi_mem
  obtain ⟨i₀, hi₀_mem, hi₀_eq, hi₀_min⟩ := exists_min_index hsE' (fun i => V.vr (S.p i) + (i : ℝ) * β)
  obtain ⟨j₀, hj₀_mem, hj₀_eq, hj₀_min⟩ := exists_min_index S.suppOddP_nonempty (fun j => V.vr (S.p j) + (j : ℝ) * β)
  have hi₀_ne0 : i₀ ≠ 0 := (Finset.mem_erase.mp hi₀_mem).1
  have hi₀_info := Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₀_mem)
  have hj₀_info := Finset.mem_filter.mp hj₀_mem
  set n := i₀ + j₀
  have hodd_n : Odd n := Even.add_odd hi₀_info.2.1 hj₀_info.2.1
  have hne0 : n ≠ 0 := by obtain ⟨r, hr⟩ := hi₀_info.2.1; obtain ⟨s, hs⟩ := hj₀_info.2.1; omega
  have hne1 : n ≠ 1 := by obtain ⟨r, hr⟩ := hi₀_info.2.1; obtain ⟨s, hs⟩ := hj₀_info.2.1; omega
  have heq := S.ode_coeff n
  simp only [hne0, hne1, ↓reduceIte, add_zero, sub_zero] at heq
  rw [conv_odd_eq_two_mul S.p n hodd_n] at heq
  have h0_in : 0 ∈ (range (n + 1)).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ h0_in, Nat.sub_zero, S.p0, one_mul] at heq
  have hrearr : ((8 * (n + 1) : ℕ) : K) * S.p n
      + ((8 * (n + 2) : ℕ) : K) * (∑ i ∈ ((range (n + 1)).filter Even).erase 0, S.p i * S.p (n - i))
      = (3 : K) * conv S.h S.h n := by
    push_cast; linear_combination heq
  have hterm1 : ((3 + S.O_P β : ℝ) : WithTop ℝ) <
      V.v (((8 * (n + 1) : ℕ) : K) * S.p n) + ((n : ℝ) * β : ℝ) := by
    rw [V.v_mul, V.v_natCast (8 * (n + 1)) (by omega), fac2_eight_mul (n + 1) (by omega)]
    obtain ⟨r, hr⟩ := hodd_n
    have hn1_even : n + 1 = 2 * (r + 1) := by omega
    have hfac1 : 1 ≤ (n + 1).factorization 2 := by
      rw [hn1_even, fac2_two_mul (r + 1) (by omega)]; omega
    have hop := S.O_P_le β ⟨r, hr⟩
    cases hv : V.v (S.p n) with
    | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe x =>
      rw [hv, ← WithTop.coe_add] at hop
      have hx := WithTop.coe_le_coe.mp hop
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      have h4 : (4 : ℝ) ≤ ((3 + (n + 1).factorization 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 4 ≤ 3 + (n + 1).factorization 2 by omega)
      exact WithTop.coe_lt_coe.mpr (by linarith)
  have hi₀_in : i₀ ∈ ((range (n + 1)).filter Even).erase 0 :=
    Finset.mem_erase.mpr ⟨hi₀_ne0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi₀_info.2.1⟩⟩
  have hsum_val : V.v (∑ i ∈ ((range (n + 1)).filter Even).erase 0, S.p i * S.p (n - i))
      = ((S.O_P β - (n : ℝ) * β : ℝ) : WithTop ℝ) := by
    rw [← Finset.add_sum_erase _ _ hi₀_in]
    have hmain : V.v (S.p i₀ * S.p (n - i₀)) = ((S.O_P β - (n : ℝ) * β : ℝ) : WithTop ℝ) := by
      rw [show n - i₀ = j₀ by omega, V.v_mul, ← V.coe_vr hi₀_info.2.2, ← V.coe_vr hj₀_info.2.2, ← WithTop.coe_add]
      congr 1
      have hcast : (i₀ : ℝ) + (j₀ : ℝ) = (n : ℝ) := by exact_mod_cast rfl
      have hmul : (i₀ : ℝ) * β + (j₀ : ℝ) * β = (n : ℝ) * β := by rw [← add_mul, hcast]
      have hi0' : V.vr (S.p i₀) + (i₀ : ℝ) * β = 0 := by rw [hi₀_eq, hinf_eq]
      have hj0' : V.vr (S.p j₀) + (j₀ : ℝ) * β = S.O_P β := hj₀_eq
      linarith
    have hrest : ((S.O_P β - (n : ℝ) * β : ℝ) : WithTop ℝ) <
        V.v (∑ i ∈ (((range (n + 1)).filter Even).erase 0).erase i₀, S.p i * S.p (n - i)) := by
      apply V.v_sum_gt
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hi
      by_cases hpi : S.p i = 0
      · rw [hpi, zero_mul, V.v_zero]; exact WithTop.coe_lt_top _
      by_cases hpj : S.p (n - i) = 0
      · rw [hpj, mul_zero, V.v_zero]; exact WithTop.coe_lt_top _
      have hiM : i ≤ M := by by_contra h; push Not at h; exact hpi (S.p_zero_gt i h)
      have hjM : n - i ≤ M := by by_contra h; push Not at h; exact hpj (S.p_zero_gt (n - i) h)
      have hj_odd : Odd (n - i) := by
        obtain ⟨r, hr⟩ := hodd_n; obtain ⟨s, hs⟩ := hi.2.2.2; exact ⟨r - s, by omega⟩
      have hi_sE' : i ∈ sE' := Finset.mem_erase.mpr ⟨hi.2.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi.2.2.2, hpi⟩⟩
      have hj_sO : n - i ∈ S.suppOddP := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_odd, hpj⟩
      have hge_i : 0 ≤ V.vr (S.p i) + (i : ℝ) * β := by rw [← hinf_eq]; exact Finset.inf'_le _ hi_sE'
      have hge_j : S.O_P β ≤ V.vr (S.p (n - i)) + ((n - i : ℕ) : ℝ) * β := Finset.inf'_le _ hj_sO
      have hstrict : 0 < V.vr (S.p i) + (i : ℝ) * β ∨ S.O_P β < V.vr (S.p (n - i)) + ((n - i : ℕ) : ℝ) * β := by
        by_cases hlt : i < i₀
        · left; exact lt_of_le_of_ne hge_i (fun h => by have := hi₀_min i hi_sE' (by rw [hinf_eq]; exact h.symm); omega)
        · right
          have hjlt : n - i < j₀ := by omega
          exact lt_of_le_of_ne hge_j (fun h => by have := hj₀_min (n - i) hj_sO h.symm; omega)
      rw [V.v_mul, ← V.coe_vr hpi, ← V.coe_vr hpj, ← WithTop.coe_add]
      have hcast : (i : ℝ) + ((n - i : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show i + (n - i) = n by omega)
      have hmul : (i : ℝ) * β + ((n - i : ℕ) : ℝ) * β = (n : ℝ) * β := by rw [← add_mul, hcast]
      exact WithTop.coe_lt_coe.mpr (by rcases hstrict with h | h <;> linarith)
    rw [V.v_add_eq_left (by rw [hmain]; exact hrest), hmain]
  have hterm2 : V.v (((8 * (n + 2) : ℕ) : K) * (∑ i ∈ ((range (n + 1)).filter Even).erase 0, S.p i * S.p (n - i))) + ((n : ℝ) * β : ℝ)
      = ((3 + S.O_P β : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, V.v_natCast (8 * (n + 2)) (by omega), fac2_eight_mul (n + 2) (by omega), hsum_val]
    obtain ⟨r, hr⟩ := hodd_n
    rw [show n + 2 = 2 * (r + 1) + 1 by omega, fac2_odd]
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_eq_coe.mpr (by push_cast; ring)
  have hlt12 : V.v (((8 * (n + 2) : ℕ) : K) * (∑ i ∈ ((range (n + 1)).filter Even).erase 0, S.p i * S.p (n - i))) <
      V.v (((8 * (n + 1) : ℕ) : K) * S.p n) := by
    cases hv2 : V.v (((8 * (n + 2) : ℕ) : K) * (∑ i ∈ ((range (n + 1)).filter Even).erase 0, S.p i * S.p (n - i))) with
    | top => rw [hv2, WithTop.top_add] at hterm2; exact absurd hterm2 WithTop.top_ne_coe
    | coe x =>
      rw [hv2, ← WithTop.coe_add] at hterm2
      have hx := WithTop.coe_eq_coe.mp hterm2
      cases hv1 : V.v (((8 * (n + 1) : ℕ) : K) * S.p n) with
      | top => exact WithTop.coe_lt_top _
      | coe y =>
        rw [hv1, ← WithTop.coe_add] at hterm1
        exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp hterm1])
  have hrhs_exact : V.v ((3 : K) * conv S.h S.h n) + ((n : ℝ) * β : ℝ) = ((3 + S.O_P β : ℝ) : WithTop ℝ) := by
    rw [← hrearr, V.v_add_eq_right hlt12, hterm2]
  have hrhs_ge : ((1 : ℝ) : WithTop ℝ) ≤ V.v ((3 : K) * conv S.h S.h n) + ((n : ℝ) * β : ℝ) := by
    rw [V.v_mul, V.v_three, WithTop.coe_zero, zero_add]
    have hcv := v_conv_odd_ge S.h (S.E_H β) (S.O_H β) β
      (fun i hi => S.E_H_le β hi) (fun i hi => S.O_H_le β hi) n hodd_n
    exact le_trans (WithTop.coe_le_coe.mpr (by linarith)) hcv
  rw [hrhs_exact] at hrhs_ge
  linarith [WithTop.coe_le_coe.mp hrhs_ge]

end Height4Sol

end JC2.Wave6Subcase1

#print axioms JC2.Wave6Subcase1.Height4Sol.theorem_C1_subcase1_beta_ge_neg_half
#print axioms JC2.Wave6Subcase1.Height4Sol.theorem_C2_subcase1_beta_ge_neg_quarter
#print axioms JC2.Wave6Subcase1.Height4Sol.theorem_C3a_subcase1_strict_OP_val_bound
#print axioms JC2.Wave6Subcase1.Height4Sol.theorem_C3b_subcase1_strict_OP_even_pos
