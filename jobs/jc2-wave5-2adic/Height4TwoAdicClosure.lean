import Mathlib

/-!
# Wave 5: 2-Adic Closure of Subcase 2 (and Theorems A & B) for All Odd `M = 2d - 1`

This file formalizes the unconditional 2-adic valuation obstructions for polynomial solutions
`(P, H, λ)` of the Height-4 Eq. (83) ODE
  `4x (P^2)' + 8 P^2 - 8 P + 3 - λ x = 3 H^2`
with `P(0) = P'(0) = H(0) = 1`, `deg P = deg H = M`, and `v_2(λ) = 2`:

1. **Theorem A (`theorem_A_no_integral_solution`)**: For all `M ≥ 1`, no solution with
   `v_2(λ) = 2` has `v_2(p_k) ≥ 0` for all `k ≤ M`.
2. **Theorem B, Part 1 (`theorem_B_part1_no_beta_neg_one`)**: For all `M ≥ 1`, `β = -1`
   (i.e. `v_2(h_k) ≥ k` for all `k ≥ 1`) is impossible.
3. **Subcase 2 & Theorem B, Part 2 (`theorem_subcase2_impossible_odd` &
   `theorem_B_part2_no_beta_zero_EP_neg32_odd`)**: For all **odd** `M = 2d - 1 ≥ 1`,
   there is no solution with `v_2(λ) = 2` and `β ∈ ℝ` such that `E_H(β) = 0`, `E_P(β) = -3/2`,
   `O_P(β) ≥ 0`, and `O_H(β) = 1/2 + O_P(β)` (which closes BOTH Subcase 2 and Theorem B Part 2).
-/

namespace JC2.Wave5TwoAdic

open Finset

/-- A 2-adic valuation on a commutative ring `K` taking values in `WithTop ℝ`,
normalized by `v(n) = (n.factorization 2 : ℝ)` for positive integers `n`. -/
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

lemma v_four : V.v (4 : K) = ((2 : ℝ) : WithTop ℝ) := by
  have h := V.v_natCast 4 (by decide)
  have hf : (4 : ℕ).factorization 2 = 2 := by
    have : (4 : ℕ) = 4 * 1 := by decide
    rw [this, fac2_four_mul 1 (by decide)]; simp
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

lemma v_sub_eq_left {a b : K} (h : V.v a < V.v b) : V.v (a - b) = V.v a := by
  rw [sub_eq_add_neg]
  exact V.v_add_eq_left (by rwa [V.v_neg])

lemma v_sub_eq_right {a b : K} (h : V.v b < V.v a) : V.v (a - b) = V.v b := by
  rw [sub_eq_add_neg, ← V.v_neg b]
  exact V.v_add_eq_right (by rwa [V.v_neg])

lemma v_sum_ge {ι : Type*} (s : Finset ι) (f : ι → K) (c : WithTop ℝ)
    (h : ∀ i ∈ s, c ≤ V.v (f i)) : c ≤ V.v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [V.v_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : c ≤ V.v (f a) := h a (Finset.mem_insert_self a s)
    have h2 : c ≤ V.v (∑ i ∈ s, f i) := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact le_trans (le_min h1 h2) (V.v_add_min _ _)

lemma v_sum_gt {ι : Type*} (s : Finset ι) (f : ι → K) (c : ℝ)
    (h : ∀ i ∈ s, (c : WithTop ℝ) < V.v (f i)) : (c : WithTop ℝ) < V.v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [V.v_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : (c : WithTop ℝ) < V.v (f a) := h a (Finset.mem_insert_self a s)
    have h2 : (c : WithTop ℝ) < V.v (∑ i ∈ s, f i) := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact lt_of_lt_of_le (lt_min h1 h2) (V.v_add_min _ _)

/-- Extract the finite real value of `V.v a` when `a ≠ 0` (0 when `a = 0`). -/
noncomputable def vr (a : K) : ℝ :=
  (V.v a).untopD 0

lemma coe_vr {a : K} (ha : a ≠ 0) : (V.vr a : WithTop ℝ) = V.v a := by
  unfold vr
  have hnt : V.v a ≠ ⊤ := (V.v_ne_top_iff a).2 ha
  cases hv : V.v a with
  | top => exact absurd hv hnt
  | coe r => rfl

lemma v_four_mul_add_two (n : ℕ) :
    V.v ((4 * (n + 2) : ℕ) : K) = (((2 + (n + 2).factorization 2 : ℕ) : ℝ) : WithTop ℝ) := by
  rw [V.v_natCast (4 * (n + 2)) (by omega), fac2_four_mul (n + 2) (by omega)]

end TwoAdicVal

/-- Convolution coefficient `∑_{i+j=n} f(i) * g(j)` over `i ∈ {0, ..., n}`. -/
def conv {K : Type*} [CommRing K] (f g : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

/-- A degree-`M` solution `(P, H, λ)` to the Height-4 Eq. (83) ODE
`4x (P^2)' + 8 P^2 - 8 P + 3 - λ x = 3 H^2` with `P(0)=P'(0)=H(0)=1`, `v_2(λ)=2`. -/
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

/-- At `n = 1`, `16 - λ = 6 h_1`, hence `v_2(h_1) = 1`. -/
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
  | top =>
    rw [hv] at hv_lhs
    exact absurd hv_lhs (by simp)
  | coe r =>
    rw [hv, ← WithTop.coe_add] at hv_lhs
    have hr : (1 : ℝ) + r = 2 := WithTop.coe_eq_coe.mp hv_lhs
    have : r = 1 := by linarith
    rw [this]

lemma h1_ne : S.h 1 ≠ 0 := by
  rw [← V.v_ne_top_iff, S.v_h1]
  exact WithTop.coe_ne_top

/-- Top-degree equation at `n = 2 * M`: `8(M + 1) p_M^2 = 3 h_M^2`. -/
lemma conv_top (f : ℕ → K) (hf : ∀ k > M, f k = 0) :
    conv f f (2 * M) = f M * f M := by
  unfold conv
  rw [Finset.sum_eq_single M]
  · simp [show 2 * M - M = M by omega]
  · intro i hi _
    have hle : i ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hgt : i > M
    · simp [hf i hgt]
    · have hgt2 : 2 * M - i > M := by omega
      simp [hf (2 * M - i) hgt2]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma top_degree_eq :
    ((8 * (M + 1) : ℕ) : K) * (S.p M * S.p M) = (3 : K) * (S.h M * S.h M) := by
  have h2M := S.ode_coeff (2 * M)
  have hp2M : S.p (2 * M) = 0 := S.p_zero_gt (2 * M) (by have := S.hM_pos; omega)
  rw [conv_top S.p S.p_zero_gt, conv_top S.h S.h_zero_gt, hp2M] at h2M
  have hne0 : 2 * M ≠ 0 := by have := S.hM_pos; omega
  have hne1 : 2 * M ≠ 1 := by have := S.hM_pos; omega
  simp only [hne0, hne1, ↓reduceIte, mul_zero, sub_zero, add_zero] at h2M
  have hcoeff : ((4 * (((2 * M : ℕ) : K) + 2) : K)) = ((8 * (M + 1) : ℕ) : K) := by push_cast; ring
  rw [← hcoeff]
  exact h2M

/-- Odd-`M` top-degree jump: `v_2(h_M) - v_2(p_M) = (3 + v_2(M+1)) / 2 ≥ 2`. -/
lemma top_degree_val_diff :
    V.vr (S.h M) - V.vr (S.p M) = (3 + ((M + 1).factorization 2 : ℝ)) / 2 := by
  have heq := congrArg V.v S.top_degree_eq
  rw [V.v_mul, V.v_mul, V.v_mul, V.v_mul, V.v_three,
      V.v_natCast (8 * (M + 1)) (by omega),
      fac2_eight_mul (M + 1) (by omega),
      ← V.coe_vr S.pM_ne, ← V.coe_vr S.hM_ne] at heq
  rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add] at heq
  have hreal := WithTop.coe_eq_coe.mp heq
  push_cast at hreal
  linarith

lemma top_degree_val_diff_odd (hodd : Odd M) :
    2 ≤ V.vr (S.h M) - V.vr (S.p M) := by
  rw [S.top_degree_val_diff]
  obtain ⟨r, hr⟩ := hodd
  have hM1 : M + 1 = 2 * (r + 1) := by omega
  have hge1 : 1 ≤ (M + 1).factorization 2 := by
    rw [hM1, fac2_two_mul (r + 1) (by omega)]; omega
  have hge1R : (1 : ℝ) ≤ ((M + 1).factorization 2 : ℝ) := by exact_mod_cast hge1
  linarith

/-! ### Part 1: Theorem A (No 2-adically integral solution at `v_2(λ) = 2`) -/

lemma conv_pair_split (f : ℕ → K) (n : ℕ) (hn : 1 ≤ n) :
    conv f f n = (2 : K) * f 0 * f n
      + (2 : K) * (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), f i * f (n - i))
      + (if Even n then f (n / 2) * f (n / 2) else 0) := by
  unfold conv
  have h0 : 0 ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
  have hn_mem : n ∈ (range (n + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hn_mem]
  simp only [Nat.sub_zero, Nat.sub_self]
  have hrem : ((range (n + 1)).erase 0).erase n = Finset.Ico 1 n := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hrem]
  set m := (n + 1) / 2
  have hsplit : Finset.Ico 1 n =
      Finset.Ico 1 m ∪ Finset.Ico m n := by
    ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 m) (Finset.Ico m n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  by_cases heven : Even n
  · obtain ⟨r, hr⟩ := heven
    have hm : m = r := by omega
    have hr_mem : r ∈ Finset.Ico m n := by simp only [Finset.mem_Ico]; omega
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hupper : (Finset.Ico m n).erase r = Finset.Ico (r + 1) n := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [hupper]
    have hbij : ∑ i ∈ Finset.Ico (r + 1) n, f i * f (n - i)
        = ∑ i ∈ Finset.Ico 1 m, f i * f (n - i) := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro j hj; refine ⟨n - j, ?_, ?_⟩
        · simp only [Finset.mem_Ico] at hj ⊢; omega
        · simp only [Finset.mem_Ico] at hj; omega
      · intro i hi; simp only [Finset.mem_Ico] at hi
        rw [show n - (n - i) = i by omega, mul_comm]
    rw [hbij]
    have hev' : Even n := ⟨r, hr⟩
    simp only [hev', ↓reduceIte]
    have hn2 : n / 2 = r := by omega
    rw [hn2, show n - r = r by omega]
    ring
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
    have hm : m = r + 1 := by omega
    have hbij : ∑ i ∈ Finset.Ico m n, f i * f (n - i)
        = ∑ i ∈ Finset.Ico 1 m, f i * f (n - i) := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro j hj; refine ⟨n - j, ?_, ?_⟩
        · simp only [Finset.mem_Ico] at hj ⊢; omega
        · simp only [Finset.mem_Ico] at hj; omega
      · intro i hi; simp only [Finset.mem_Ico] at hi
        rw [show n - (n - i) = i by omega, mul_comm]
    rw [hbij]
    simp only [heven, ↓reduceIte]
    ring

lemma coe_add_le_add {a b : ℝ} {x y : WithTop ℝ} (ha : (a : WithTop ℝ) ≤ x)
    (hb : (b : WithTop ℝ) ≤ y) : ((a + b : ℝ) : WithTop ℝ) ≤ x + y := by
  rw [WithTop.coe_add]
  exact add_le_add ha hb

lemma v_lhs_ge_three_of_integral (hint : ∀ k, ((0 : ℝ) : WithTop ℝ) ≤ V.v (S.p k))
    (n : ℕ) (hn : 2 ≤ n) :
    ((3 : ℝ) : WithTop ℝ) ≤ V.v ((4 * (n + 2) : K) * conv S.p S.p n - (8 : K) * S.p n) := by
  have h1 : ((3 : ℝ) : WithTop ℝ) ≤ V.v ((8 : K) * S.p n) := by
    rw [V.v_mul, V.v_eight]
    simpa using coe_add_le_add (le_refl ((3 : ℝ) : WithTop ℝ)) (hint n)
  have h2 : ((3 : ℝ) : WithTop ℝ) ≤ V.v ((4 * (n + 2) : K) * conv S.p S.p n) := by
    rw [conv_pair_split S.p n (by omega), mul_add, mul_add]
    have hcoeff_ge2 : ((2 : ℝ) : WithTop ℝ) ≤ V.v ((4 * (n + 2) : K)) := by
      have hc : (4 * (n + 2) : K) = ((4 * (n + 2) : ℕ) : K) := by push_cast; ring
      rw [hc, V.v_four_mul_add_two]
      exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 ≤ 2 + (n + 2).factorization 2 by omega))
    have ht1 : ((3 : ℝ) : WithTop ℝ) ≤ V.v ((4 * (n + 2) : K) * ((2 : K) * S.p 0 * S.p n)) := by
      rw [V.v_mul (4 * (n + 2) : K), V.v_mul ((2 : K) * S.p 0), V.v_mul (2 : K), V.v_two, S.p0, V.v_one]
      have h10 : ((1 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ) + ((0 : ℝ) : WithTop ℝ) + V.v (S.p n) := by
        have := coe_add_le_add (le_refl ((1 : ℝ) : WithTop ℝ)) (hint n)
        simpa [← WithTop.coe_add] using this
      have h3 := coe_add_le_add hcoeff_ge2 h10
      rwa [show (2 : ℝ) + 1 = 3 by norm_num] at h3
    have ht2 : ((3 : ℝ) : WithTop ℝ) ≤
        V.v ((4 * (n + 2) : K) * ((2 : K) * ∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.p i * S.p (n - i))) := by
      rw [V.v_mul (4 * (n + 2) : K), V.v_mul (2 : K), V.v_two]
      have hsum : ((0 : ℝ) : WithTop ℝ) ≤ V.v (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.p i * S.p (n - i)) := by
        apply V.v_sum_ge
        intro i _
        rw [V.v_mul]
        simpa using coe_add_le_add (hint i) (hint (n - i))
      have h10 : ((1 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ) + V.v (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.p i * S.p (n - i)) := by
        simpa using coe_add_le_add (le_refl ((1 : ℝ) : WithTop ℝ)) hsum
      have h3 := coe_add_le_add hcoeff_ge2 h10
      rwa [show (2 : ℝ) + 1 = 3 by norm_num] at h3
    have ht3 : ((3 : ℝ) : WithTop ℝ) ≤
        V.v ((4 * (n + 2) : K) * (if Even n then S.p (n / 2) * S.p (n / 2) else 0)) := by
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        rw [V.v_mul (4 * (n + 2) : K), V.v_mul (S.p (n / 2))]
        obtain ⟨r, hr⟩ := hev
        have hc : (4 * (n + 2) : K) = ((4 * (n + 2) : ℕ) : K) := by push_cast; ring
        rw [hc, V.v_four_mul_add_two]
        have hn2 : n + 2 = 2 * (r + 1) := by omega
        have hge1 : 1 ≤ (n + 2).factorization 2 := by
          rw [hn2, fac2_two_mul (r + 1) (by omega)]; omega
        have h3 : ((3 : ℝ) : WithTop ℝ) ≤ (((2 + (n + 2).factorization 2 : ℕ) : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr (by exact_mod_cast (show 3 ≤ 2 + (n + 2).factorization 2 by omega))
        have hpp : ((0 : ℝ) : WithTop ℝ) ≤ V.v (S.p (n / 2)) + V.v (S.p (n / 2)) := by
          simpa using coe_add_le_add (hint (n / 2)) (hint (n / 2))
        simpa using coe_add_le_add h3 hpp
      · simp only [hev, ↓reduceIte, mul_zero, V.v_zero]
        exact le_top
    exact le_trans (le_min (le_trans (le_min ht1 ht2) (V.v_add_min _ _)) ht3) (V.v_add_min _ _)
  exact le_trans (le_min h2 h1) (V.v_sub_min _ _)

/-- **Theorem A (all `M ≥ 1`)**: No solution with `v_2(λ) = 2` has `v_2(p_k) ≥ 0` for all `k`. -/
theorem theorem_A_no_integral_solution (hint : ∀ k, ((0 : ℝ) : WithTop ℝ) ≤ V.v (S.p k)) : False := by
  have hclaim : ∀ n : ℕ, 1 ≤ n →
      ((∃ r : ℕ, n = 2 ^ r) → V.v (S.h n) = ((1 : ℝ) : WithTop ℝ)) ∧
      ((¬ ∃ r : ℕ, n = 2 ^ r) → ((2 : ℝ) : WithTop ℝ) ≤ V.v (S.h n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        refine ⟨fun _ => S.v_h1, fun hnot => absurd ⟨0, rfl⟩ hnot⟩
      · have hn2 : 2 ≤ n := by omega
        have heq := S.ode_coeff n
        have hne0 : n ≠ 0 := by omega
        simp only [hne0, hn1, ↓reduceIte, add_zero, sub_zero] at heq
        rw [conv_pair_split S.h n hn, S.h0] at heq
        have h6hn : (6 : K) * S.h n =
            ((4 * (n + 2) : K) * conv S.p S.p n - (8 : K) * S.p n)
            - (6 : K) * (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.h i * S.h (n - i))
            - (3 : K) * (if Even n then S.h (n / 2) * S.h (n / 2) else 0) := by
          linear_combination -heq
        have hlhs : ((3 : ℝ) : WithTop ℝ) ≤ V.v ((4 * (n + 2) : K) * conv S.p S.p n - (8 : K) * S.p n) :=
          S.v_lhs_ge_three_of_integral hint n hn2
        have hih_ge1 : ∀ k, 1 ≤ k → k < n → ((1 : ℝ) : WithTop ℝ) ≤ V.v (S.h k) := by
          intro k hk1 hkn
          have hck := ih k hkn hk1
          by_cases hp : ∃ r, k = 2 ^ r
          · rw [hck.1 hp]
          · exact le_trans (WithTop.coe_le_coe.mpr (by norm_num)) (hck.2 hp)
        have hpair : ((3 : ℝ) : WithTop ℝ) ≤
            V.v ((6 : K) * (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.h i * S.h (n - i))) := by
          rw [V.v_mul, V.v_six]
          have hsum : ((2 : ℝ) : WithTop ℝ) ≤ V.v (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.h i * S.h (n - i)) := by
            apply V.v_sum_ge
            intro i hi
            simp only [Finset.mem_Ico] at hi
            rw [V.v_mul]
            have h2 := coe_add_le_add (hih_ge1 i hi.1 (by omega)) (hih_ge1 (n - i) (by omega) (by omega))
            rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h2
          have h3 := coe_add_le_add (le_refl ((1 : ℝ) : WithTop ℝ)) hsum
          rwa [show (1 : ℝ) + 2 = 3 by norm_num] at h3
        have hdiff_ge3 : ((3 : ℝ) : WithTop ℝ) ≤
            V.v (((4 * (n + 2) : K) * conv S.p S.p n - (8 : K) * S.p n)
              - (6 : K) * (∑ i ∈ Finset.Ico 1 ((n + 1) / 2), S.h i * S.h (n - i))) :=
          le_trans (le_min hlhs hpair) (V.v_sub_min _ _)
        constructor
        · rintro ⟨r, hr⟩
          have hr1 : 1 ≤ r := by
            rcases r with _ | r
            · simp at hr; omega
            · omega
          have h2r : 2 ^ r = 2 ^ (r - 1) * 2 := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          have hev : Even n := ⟨2 ^ (r - 1), by omega⟩
          have hn2_eq : n / 2 = 2 ^ (r - 1) := by omega
          have hv_half : V.v (S.h (n / 2)) = ((1 : ℝ) : WithTop ℝ) :=
            (ih (n / 2) (by omega) (by omega)).1 ⟨r - 1, hn2_eq⟩
          have hv_mid : V.v ((3 : K) * (if Even n then S.h (n / 2) * S.h (n / 2) else 0)) = ((2 : ℝ) : WithTop ℝ) := by
            simp only [hev, ↓reduceIte]
            rw [V.v_mul, V.v_three, V.v_mul, hv_half, ← WithTop.coe_add, ← WithTop.coe_add]
            norm_num
          have hv_6hn : V.v ((6 : K) * S.h n) = ((2 : ℝ) : WithTop ℝ) := by
            rw [h6hn, V.v_sub_eq_right]
            · exact hv_mid
            · rw [hv_mid]
              exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hdiff_ge3
          rw [V.v_mul, V.v_six] at hv_6hn
          cases hv : V.v (S.h n) with
          | top => rw [hv] at hv_6hn; exact absurd hv_6hn (by simp)
          | coe x =>
            rw [hv, ← WithTop.coe_add] at hv_6hn
            have hx : (1 : ℝ) + x = 2 := WithTop.coe_eq_coe.mp hv_6hn
            have : x = 1 := by linarith
            rw [this]
        · intro hnotpow
          have hv_mid : ((3 : ℝ) : WithTop ℝ) ≤
              V.v ((3 : K) * (if Even n then S.h (n / 2) * S.h (n / 2) else 0)) := by
            by_cases hev : Even n
            · simp only [hev, ↓reduceIte]
              rw [V.v_mul, V.v_three, V.v_mul]
              have hnot_half : ¬ ∃ r, n / 2 = 2 ^ r := by
                rintro ⟨r, hr⟩
                apply hnotpow
                refine ⟨r + 1, ?_⟩
                obtain ⟨k, hk⟩ := hev
                have : n / 2 = k := by omega
                rw [pow_succ]; omega
              have hge2 : ((2 : ℝ) : WithTop ℝ) ≤ V.v (S.h (n / 2)) :=
                (ih (n / 2) (by omega) (by omega)).2 hnot_half
              have h4 : ((4 : ℝ) : WithTop ℝ) ≤ V.v (S.h (n / 2)) + V.v (S.h (n / 2)) := by
                have h := coe_add_le_add hge2 hge2
                rwa [show (2 : ℝ) + 2 = 4 by norm_num] at h
              have h34 : ((3 : ℝ) : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ) + ((4 : ℝ) : WithTop ℝ) := by
                rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by norm_num)
              exact le_trans h34 (add_le_add (le_refl _) h4)
            · simp only [hev, ↓reduceIte, mul_zero, V.v_zero]; exact le_top
          have hv_6hn : ((3 : ℝ) : WithTop ℝ) ≤ V.v ((6 : K) * S.h n) := by
            rw [h6hn]
            exact le_trans (le_min hdiff_ge3 hv_mid) (V.v_sub_min _ _)
          rw [V.v_mul, V.v_six] at hv_6hn
          cases hv : V.v (S.h n) with
          | top => exact le_top
          | coe x =>
            rw [hv, ← WithTop.coe_add] at hv_6hn
            have hx : (3 : ℝ) ≤ 1 + x := WithTop.coe_le_coe.mp hv_6hn
            exact WithTop.coe_le_coe.mpr (by linarith)
  have hgt : 2 ^ (M + 1) > M := lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
  have hval := (hclaim (2 ^ (M + 1)) (Nat.one_le_pow _ _ (by decide))).1 ⟨M + 1, rfl⟩
  rw [S.h_zero_gt (2 ^ (M + 1)) hgt, V.v_zero] at hval
  exact WithTop.top_ne_coe hval

/-! ### Part 2: Parity-Split Gauss Valuations `E_P, O_P, E_H, O_H` -/

noncomputable def suppEvenP : Finset ℕ :=
  (range (M + 1)).filter (fun k => Even k ∧ S.p k ≠ 0)

noncomputable def suppOddP : Finset ℕ :=
  (range (M + 1)).filter (fun k => Odd k ∧ S.p k ≠ 0)

noncomputable def suppEvenH : Finset ℕ :=
  (range (M + 1)).filter (fun k => Even k ∧ S.h k ≠ 0)

noncomputable def suppOddH : Finset ℕ :=
  (range (M + 1)).filter (fun k => Odd k ∧ S.h k ≠ 0)

lemma suppEvenP_nonempty : S.suppEvenP.Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩, by rw [S.p0]; exact V.one_ne_zero⟩⟩

lemma suppOddP_nonempty : S.suppOddP.Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := S.hM_pos; omega), ⟨0, rfl⟩, by rw [S.p1]; exact V.one_ne_zero⟩⟩

lemma suppEvenH_nonempty : S.suppEvenH.Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩, by rw [S.h0]; exact V.one_ne_zero⟩⟩

lemma suppOddH_nonempty : S.suppOddH.Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := S.hM_pos; omega), ⟨0, rfl⟩, S.h1_ne⟩⟩

noncomputable def E_P (α : ℝ) : ℝ :=
  S.suppEvenP.inf' S.suppEvenP_nonempty (fun k => V.vr (S.p k) + (k : ℝ) * α)

noncomputable def O_P (α : ℝ) : ℝ :=
  S.suppOddP.inf' S.suppOddP_nonempty (fun k => V.vr (S.p k) + (k : ℝ) * α)

noncomputable def E_H (α : ℝ) : ℝ :=
  S.suppEvenH.inf' S.suppEvenH_nonempty (fun k => V.vr (S.h k) + (k : ℝ) * α)

noncomputable def O_H (α : ℝ) : ℝ :=
  S.suppOddH.inf' S.suppOddH_nonempty (fun k => V.vr (S.h k) + (k : ℝ) * α)

lemma E_P_le (α : ℝ) {k : ℕ} (hk : Even k) :
    ((S.E_P α : ℝ) : WithTop ℝ) ≤ V.v (S.p k) + ((k : ℝ) * α : ℝ) := by
  by_cases hp : S.p k = 0
  · simp [hp, V.v_zero]
  · have hkM : k ≤ M := by
      by_contra hgt; push Not at hgt; exact hp (S.p_zero_gt k hgt)
    have hmem : k ∈ S.suppEvenP :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hp⟩
    rw [← V.coe_vr hp, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma O_P_le (α : ℝ) {k : ℕ} (hk : Odd k) :
    ((S.O_P α : ℝ) : WithTop ℝ) ≤ V.v (S.p k) + ((k : ℝ) * α : ℝ) := by
  by_cases hp : S.p k = 0
  · simp [hp, V.v_zero]
  · have hkM : k ≤ M := by
      by_contra hgt; push Not at hgt; exact hp (S.p_zero_gt k hgt)
    have hmem : k ∈ S.suppOddP :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hp⟩
    rw [← V.coe_vr hp, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma E_H_le (α : ℝ) {k : ℕ} (hk : Even k) :
    ((S.E_H α : ℝ) : WithTop ℝ) ≤ V.v (S.h k) + ((k : ℝ) * α : ℝ) := by
  by_cases hh : S.h k = 0
  · simp [hh, V.v_zero]
  · have hkM : k ≤ M := by
      by_contra hgt; push Not at hgt; exact hh (S.h_zero_gt k hgt)
    have hmem : k ∈ S.suppEvenH :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hh⟩
    rw [← V.coe_vr hh, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma O_H_le (α : ℝ) {k : ℕ} (hk : Odd k) :
    ((S.O_H α : ℝ) : WithTop ℝ) ≤ V.v (S.h k) + ((k : ℝ) * α : ℝ) := by
  by_cases hh : S.h k = 0
  · simp [hh, V.v_zero]
  · have hkM : k ≤ M := by
      by_contra hgt; push Not at hgt; exact hh (S.h_zero_gt k hgt)
    have hmem : k ∈ S.suppOddH :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hh⟩
    rw [← V.coe_vr hh, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hmem)

lemma vr_p0 : V.vr (S.p 0) = 0 := by
  have h := V.coe_vr (show S.p 0 ≠ 0 by rw [S.p0]; exact V.one_ne_zero)
  have h1 : V.v (S.p 0) = ((0 : ℝ) : WithTop ℝ) := by rw [S.p0, V.v_one]
  rw [h1] at h
  exact WithTop.coe_eq_coe.mp h

lemma vr_p1 : V.vr (S.p 1) = 0 := by
  have h := V.coe_vr (show S.p 1 ≠ 0 by rw [S.p1]; exact V.one_ne_zero)
  have h1 : V.v (S.p 1) = ((0 : ℝ) : WithTop ℝ) := by rw [S.p1, V.v_one]
  rw [h1] at h
  exact WithTop.coe_eq_coe.mp h

lemma O_P_le_alpha (α : ℝ) : S.O_P α ≤ α := by
  have hmem : 1 ∈ S.suppOddP :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := S.hM_pos; omega), ⟨0, rfl⟩,
      by rw [S.p1]; exact V.one_ne_zero⟩
  calc S.O_P α ≤ V.vr (S.p 1) + (1 : ℕ) * α := Finset.inf'_le _ hmem
    _ = α := by simp [S.vr_p1]

lemma exists_min_index {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ) :
    ∃ k₀ ∈ s, f k₀ = s.inf' hs f ∧ ∀ k ∈ s, f k = s.inf' hs f → k₀ ≤ k := by
  set m := s.inf' hs f
  set T := s.filter (fun k => f k = m)
  have hT : T.Nonempty := by
    obtain ⟨k, hk, hfk⟩ := Finset.exists_mem_eq_inf' hs f
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hfk.symm⟩⟩
  refine ⟨T.min' hT, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).1
  · exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  · intro k hk hfk
    exact Finset.min'_le T k (Finset.mem_filter.mpr ⟨hk, hfk⟩)

lemma inf'_affine_lipschitz {s : Finset ℕ} (hs : s.Nonempty) (c : ℕ → ℝ)
    (hle : ∀ k ∈ s, k ≤ M) (α α' : ℝ) :
    |s.inf' hs (fun k => c k + (k : ℝ) * α) - s.inf' hs (fun k => c k + (k : ℝ) * α')|
      ≤ (M : ℝ) * |α - α'| := by
  have h1 : ∀ a b : ℝ, s.inf' hs (fun k => c k + (k : ℝ) * a)
      ≤ s.inf' hs (fun k => c k + (k : ℝ) * b) + (M : ℝ) * |a - b| := by
    intro a b
    obtain ⟨k, hk, hkb⟩ := Finset.exists_mem_eq_inf' hs (fun k => c k + (k : ℝ) * b)
    have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle k hk
    have hstep : s.inf' hs (fun j => c j + (j : ℝ) * a) ≤ c k + (k : ℝ) * a :=
      Finset.inf'_le _ hk
    have hdiff : (k : ℝ) * a - (k : ℝ) * b ≤ (M : ℝ) * |a - b| := by
      have : (k : ℝ) * a - (k : ℝ) * b = (k : ℝ) * (a - b) := by ring
      rw [this]
      calc (k : ℝ) * (a - b) ≤ (k : ℝ) * |a - b| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg k)
        _ ≤ (M : ℝ) * |a - b| := mul_le_mul_of_nonneg_right hkM (abs_nonneg _)
    linarith
  rw [abs_le]
  constructor
  · have := h1 α' α; rw [abs_sub_comm] at this; linarith
  · have := h1 α α'; linarith

lemma E_P_lipschitz (α α' : ℝ) : |S.E_P α - S.E_P α'| ≤ (M : ℝ) * |α - α'| :=
  inf'_affine_lipschitz S.suppEvenP_nonempty (fun k => V.vr (S.p k))
    (fun _ hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) α α'

lemma O_P_lipschitz (α α' : ℝ) : |S.O_P α - S.O_P α'| ≤ (M : ℝ) * |α - α'| :=
  inf'_affine_lipschitz S.suppOddP_nonempty (fun k => V.vr (S.p k))
    (fun _ hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) α α'

lemma E_H_lipschitz (α α' : ℝ) : |S.E_H α - S.E_H α'| ≤ (M : ℝ) * |α - α'| :=
  inf'_affine_lipschitz S.suppEvenH_nonempty (fun k => V.vr (S.h k))
    (fun _ hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) α α'

lemma O_H_lipschitz (α α' : ℝ) : |S.O_H α - S.O_H α'| ≤ (M : ℝ) * |α - α'| :=
  inf'_affine_lipschitz S.suppOddH_nonempty (fun k => V.vr (S.h k))
    (fun _ hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) α α'

/-! ### Part 3: Parity-Split Ultrametric Lemmas -/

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
    · intro i1 hi1 i2 hi2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hj.2
      exact ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r - s, by omega⟩⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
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
    have hni_odd : Odd (n - i) := by
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hi.2; exact ⟨r - s, by omega⟩
    have h1 := hE i hi.2
    have h2 := hO (n - i) hni_odd
    rw [V.v_mul]
    cases hv1 : V.v (f i) with
    | top => simp
    | coe x =>
      cases hv2 : V.v (f (n - i)) with
      | top => simp
      | coe y =>
        rw [hv1, ← WithTop.coe_add] at h1
        rw [hv2, ← WithTop.coe_add] at h2
        have hx : E ≤ x + (i : ℝ) * α := WithTop.coe_le_coe.mp h1
        have hy : O ≤ y + ((n - i : ℕ) : ℝ) * α := WithTop.coe_le_coe.mp h2
        have hcast : ((n - i : ℕ) : ℝ) + (i : ℝ) = (n : ℝ) := by
          exact_mod_cast (show n - i + i = n by omega)
        have hmul : ((n - i : ℕ) : ℝ) * α + (i : ℝ) * α = (n : ℝ) * α := by
          rw [← add_mul, hcast]
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by linarith)
  cases hvs : V.v (∑ i ∈ (range (n + 1)).filter Even, f i * f (n - i)) with
  | top => simp
  | coe z =>
    rw [hvs] at hsum
    have hz : E + O - (n : ℝ) * α ≤ z := WithTop.coe_le_coe.mp hsum
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith)

lemma v_conv_odd_exact (f : ℕ → K) (sE sO : Finset ℕ) (hsE : sE.Nonempty) (hsO : sO.Nonempty)
    (hE_def : ∀ k, k ∈ sE ↔ k ≤ M ∧ Even k ∧ f k ≠ 0)
    (hO_def : ∀ k, k ∈ sO ↔ k ≤ M ∧ Odd k ∧ f k ≠ 0)
    (hf_gt : ∀ k > M, f k = 0) (α : ℝ) :
    ∃ n : ℕ, Odd n ∧
      V.v (conv f f n) + ((n : ℝ) * α : ℝ) =
        ((1 + sE.inf' hsE (fun k => V.vr (f k) + (k : ℝ) * α)
            + sO.inf' hsO (fun k => V.vr (f k) + (k : ℝ) * α) : ℝ) : WithTop ℝ) := by
  set E := sE.inf' hsE (fun k => V.vr (f k) + (k : ℝ) * α)
  set O := sO.inf' hsO (fun k => V.vr (f k) + (k : ℝ) * α)
  obtain ⟨i₀, hi₀_mem, hi₀_eq, hi₀_min⟩ := exists_min_index hsE (fun k => V.vr (f k) + (k : ℝ) * α)
  obtain ⟨j₀, hj₀_mem, hj₀_eq, hj₀_min⟩ := exists_min_index hsO (fun k => V.vr (f k) + (k : ℝ) * α)
  have hi₀ := (hE_def i₀).mp hi₀_mem
  have hj₀ := (hO_def j₀).mp hj₀_mem
  set n := i₀ + j₀
  have hodd : Odd n := Even.add_odd hi₀.2.1 hj₀.2.1
  refine ⟨n, hodd, ?_⟩
  rw [conv_odd_eq_two_mul f n hodd, V.v_mul, V.v_two]
  have hi₀_in : i₀ ∈ (range (n + 1)).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi₀.2.1⟩
  rw [← Finset.add_sum_erase _ _ hi₀_in]
  have hmain : V.v (f i₀ * f (n - i₀)) = ((E + O - (n : ℝ) * α : ℝ) : WithTop ℝ) := by
    rw [show n - i₀ = j₀ by omega, V.v_mul, ← V.coe_vr hi₀.2.2, ← V.coe_vr hj₀.2.2, ← WithTop.coe_add]
    congr 1
    have hcast : (i₀ : ℝ) + (j₀ : ℝ) = (n : ℝ) := by exact_mod_cast rfl
    have hmul : (i₀ : ℝ) * α + (j₀ : ℝ) * α = (n : ℝ) * α := by rw [← add_mul, hcast]
    linarith
  have hrest : ((E + O - (n : ℝ) * α : ℝ) : WithTop ℝ) <
      V.v (∑ i ∈ ((range (n + 1)).filter Even).erase i₀, f i * f (n - i)) := by
    apply V.v_sum_gt
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hi
    by_cases hfi : f i = 0
    · rw [hfi, zero_mul, V.v_zero]; exact WithTop.coe_lt_top _
    by_cases hfj : f (n - i) = 0
    · rw [hfj, mul_zero, V.v_zero]; exact WithTop.coe_lt_top _
    have hiM : i ≤ M := by by_contra h; push Not at h; exact hfi (hf_gt i h)
    have hjM : n - i ≤ M := by by_contra h; push Not at h; exact hfj (hf_gt (n - i) h)
    have hj_odd : Odd (n - i) := by
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hi.2.2; exact ⟨r - s, by omega⟩
    have hi_sE : i ∈ sE := (hE_def i).mpr ⟨hiM, hi.2.2, hfi⟩
    have hj_sO : n - i ∈ sO := (hO_def (n - i)).mpr ⟨hjM, hj_odd, hfj⟩
    have hge_i : E ≤ V.vr (f i) + (i : ℝ) * α := Finset.inf'_le _ hi_sE
    have hge_j : O ≤ V.vr (f (n - i)) + ((n - i : ℕ) : ℝ) * α := Finset.inf'_le _ hj_sO
    have hstrict : E < V.vr (f i) + (i : ℝ) * α ∨ O < V.vr (f (n - i)) + ((n - i : ℕ) : ℝ) * α := by
      by_cases hlt : i < i₀
      · left; exact lt_of_le_of_ne hge_i (fun heq => by have := hi₀_min i hi_sE heq.symm; omega)
      · right
        have hjlt : n - i < j₀ := by omega
        exact lt_of_le_of_ne hge_j (fun heq => by have := hj₀_min (n - i) hj_sO heq.symm; omega)
    rw [V.v_mul, ← V.coe_vr hfi, ← V.coe_vr hfj, ← WithTop.coe_add]
    have hcast : (i : ℝ) + ((n - i : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (show i + (n - i) = n by omega)
    have hmul : (i : ℝ) * α + ((n - i : ℕ) : ℝ) * α = (n : ℝ) * α := by rw [← add_mul, hcast]
    exact WithTop.coe_lt_coe.mpr (by rcases hstrict with h | h <;> linarith)
  rw [V.v_add_eq_left (by rw [hmain]; exact hrest), hmain]
  rw [← WithTop.coe_add, ← WithTop.coe_add]
  congr 1; ring

lemma odd_conservation {α : ℝ} (hEP : S.E_P α < 0) (hlam : 3 + S.E_P α + S.O_P α < 2 + α) :
    (S.E_H α - S.E_P α) + (S.O_H α - S.O_P α) = 2 := by
  have hodd_le : ∀ n : ℕ, Odd n →
      V.v ((4 * (n + 2) : K) * conv S.p S.p n) + ((n : ℝ) * α : ℝ)
        ≥ ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) := by
    intro n hodd
    have hc : (4 * (n + 2) : K) = ((4 * (n + 2) : ℕ) : K) := by push_cast; ring
    have hvn : V.v ((4 * (n + 2) : K)) = ((2 : ℝ) : WithTop ℝ) := by
      rw [hc, V.v_four_mul_add_two]
      obtain ⟨r, hr⟩ := hodd
      rw [show n + 2 = 2 * (r + 1) + 1 by omega, fac2_odd]; norm_num
    rw [V.v_mul (4 * (n + 2) : K), hvn]
    have hcv := v_conv_odd_ge S.p (S.E_P α) (S.O_P α) α
      (fun k hk => S.E_P_le α hk) (fun k hk => S.O_P_le α hk) n hodd
    cases hvc : V.v (conv S.p S.p n) with
    | top => simp
    | coe z =>
      rw [hvc, ← WithTop.coe_add] at hcv
      have hz : 1 + S.E_P α + S.O_P α ≤ z + (n : ℝ) * α := WithTop.coe_le_coe.mp hcv
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)
  have hodd_rhs_le : ∀ n : ℕ, Odd n →
      V.v ((3 : K) * conv S.h S.h n) + ((n : ℝ) * α : ℝ)
        ≥ ((1 + S.E_H α + S.O_H α : ℝ) : WithTop ℝ) := by
    intro n hodd
    rw [V.v_mul, V.v_three]
    have hcv := v_conv_odd_ge S.h (S.E_H α) (S.O_H α) α
      (fun k hk => S.E_H_le α hk) (fun k hk => S.O_H_le α hk) n hodd
    simpa [zero_add] using hcv
  have hsmall : ∀ n : ℕ, Odd n →
      ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) <
        V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) + ((n : ℝ) * α : ℝ) := by
    intro n hodd
    have h8p : ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) <
        V.v ((8 : K) * S.p n) + ((n : ℝ) * α : ℝ) := by
      rw [V.v_mul, V.v_eight]
      have hop := S.O_P_le α hodd
      cases hvp : V.v (S.p n) with
      | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe z =>
        rw [hvp, ← WithTop.coe_add] at hop
        have hz : S.O_P α ≤ z + (n : ℝ) * α := WithTop.coe_le_coe.mp hop
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by linarith)
    have hlt_lam : ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) <
        V.v (if n = 1 then S.lam else 0) + ((n : ℝ) * α : ℝ) := by
      by_cases hn1 : n = 1
      · subst hn1
        simp only [↓reduceIte, S.v_lam, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by simp; linarith)
      · simp only [hn1, ↓reduceIte, V.v_zero, WithTop.top_add]; exact WithTop.coe_lt_top _
    have hmin := V.v_add_min ((8 : K) * S.p n) (if n = 1 then S.lam else 0)
    have hlt_min : ((3 + S.E_P α + S.O_P α - (n : ℝ) * α : ℝ) : WithTop ℝ) <
        V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) := by
      have h1 : ((3 + S.E_P α + S.O_P α - (n : ℝ) * α : ℝ) : WithTop ℝ) < V.v ((8 : K) * S.p n) := by
        cases hv : V.v ((8 : K) * S.p n) with
        | top => exact WithTop.coe_lt_top _
        | coe x =>
          rw [hv, ← WithTop.coe_add] at h8p
          exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp h8p])
      have h2 : ((3 + S.E_P α + S.O_P α - (n : ℝ) * α : ℝ) : WithTop ℝ) <
          V.v (if n = 1 then S.lam else 0) := by
        cases hv : V.v (if n = 1 then S.lam else 0) with
        | top => exact WithTop.coe_lt_top _
        | coe x =>
          rw [hv, ← WithTop.coe_add] at hlt_lam
          exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp hlt_lam])
      exact lt_of_lt_of_le (lt_min h1 h2) hmin
    cases hv : V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) with
    | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe x =>
      rw [hv] at hlt_min
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp hlt_min])
  have hle1 : 1 + S.E_H α + S.O_H α ≤ 3 + S.E_P α + S.O_P α := by
    obtain ⟨n, hodd, hval⟩ := v_conv_odd_exact S.p S.suppEvenP S.suppOddP
      S.suppEvenP_nonempty S.suppOddP_nonempty
      (fun k => by simp [suppEvenP])
      (fun k => by simp [suppOddP])
      S.p_zero_gt α
    have hne0 : n ≠ 0 := by obtain ⟨r, hr⟩ := hodd; omega
    have heq := S.ode_coeff n
    simp only [hne0, ↓reduceIte, add_zero] at heq
    have heq' : (4 * (n + 2) : K) * conv S.p S.p n - ((8 : K) * S.p n + (if n = 1 then S.lam else 0))
        = (3 : K) * conv S.h S.h n := by linear_combination heq
    have hc : (4 * (n + 2) : K) = ((4 * (n + 2) : ℕ) : K) := by push_cast; ring
    have hvn : V.v ((4 * (n + 2) : K)) = ((2 : ℝ) : WithTop ℝ) := by
      rw [hc, V.v_four_mul_add_two]
      obtain ⟨r, hr⟩ := hodd
      rw [show n + 2 = 2 * (r + 1) + 1 by omega, fac2_odd]; norm_num
    have hlhs_exact : V.v ((4 * (n + 2) : K) * conv S.p S.p n) + ((n : ℝ) * α : ℝ)
        = ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) := by
      rw [V.v_mul (4 * (n + 2) : K), hvn]
      cases hvc : V.v (conv S.p S.p n) with
      | top => rw [hvc, WithTop.top_add] at hval; exact absurd hval WithTop.top_ne_coe
      | coe z =>
        rw [hvc, ← WithTop.coe_add] at hval
        have hz : z + (n : ℝ) * α = 1 + S.E_P α + S.O_P α := WithTop.coe_eq_coe.mp hval
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_eq_coe.mpr (by linarith)
    have hsm := hsmall n hodd
    have hlt_sub : V.v ((4 * (n + 2) : K) * conv S.p S.p n) <
        V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) := by
      cases hv1 : V.v ((4 * (n + 2) : K) * conv S.p S.p n) with
      | top => rw [hv1, WithTop.top_add] at hlhs_exact; exact absurd hlhs_exact WithTop.top_ne_coe
      | coe x =>
        rw [hv1, ← WithTop.coe_add] at hlhs_exact
        have hx := WithTop.coe_eq_coe.mp hlhs_exact
        cases hv2 : V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) with
        | top => simp
        | coe y =>
          rw [hv2, ← WithTop.coe_add] at hsm
          exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp hsm])
    have hrhs_exact : V.v ((3 : K) * conv S.h S.h n) + ((n : ℝ) * α : ℝ)
        = ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) := by
      rw [← heq', V.v_sub_eq_left hlt_sub, hlhs_exact]
    have hge := hodd_rhs_le n hodd
    rw [hrhs_exact] at hge
    exact WithTop.coe_le_coe.mp hge
  have hle2 : 3 + S.E_P α + S.O_P α ≤ 1 + S.E_H α + S.O_H α := by
    obtain ⟨n, hodd, hval⟩ := v_conv_odd_exact S.h S.suppEvenH S.suppOddH
      S.suppEvenH_nonempty S.suppOddH_nonempty
      (fun k => by simp [suppEvenH])
      (fun k => by simp [suppOddH])
      S.h_zero_gt α
    have hne0 : n ≠ 0 := by obtain ⟨r, hr⟩ := hodd; omega
    have heq := S.ode_coeff n
    simp only [hne0, ↓reduceIte, add_zero] at heq
    have heq' : (4 * (n + 2) : K) * conv S.p S.p n - ((8 : K) * S.p n + (if n = 1 then S.lam else 0))
        = (3 : K) * conv S.h S.h n := by linear_combination heq
    have hrhs_exact : V.v ((3 : K) * conv S.h S.h n) + ((n : ℝ) * α : ℝ)
        = ((1 + S.E_H α + S.O_H α : ℝ) : WithTop ℝ) := by
      rw [V.v_mul, V.v_three, WithTop.coe_zero, zero_add]; exact hval
    have hge1 := hodd_le n hodd
    have hge2 := le_of_lt (hsmall n hodd)
    have hge_sub : ((3 + S.E_P α + S.O_P α : ℝ) : WithTop ℝ) ≤
        V.v ((3 : K) * conv S.h S.h n) + ((n : ℝ) * α : ℝ) := by
      rw [← heq']
      have h1 : ((3 + S.E_P α + S.O_P α - (n : ℝ) * α : ℝ) : WithTop ℝ) ≤
          V.v ((4 * (n + 2) : K) * conv S.p S.p n) := by
        cases hv : V.v ((4 * (n + 2) : K) * conv S.p S.p n) with
        | top => simp
        | coe x =>
          rw [hv, ← WithTop.coe_add] at hge1
          exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hge1])
      have h2 : ((3 + S.E_P α + S.O_P α - (n : ℝ) * α : ℝ) : WithTop ℝ) ≤
          V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) := by
        cases hv : V.v ((8 : K) * S.p n + (if n = 1 then S.lam else 0)) with
        | top => simp
        | coe x =>
          rw [hv, ← WithTop.coe_add] at hge2
          exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hge2])
      have hsub := le_trans (le_min h1 h2) (V.v_sub_min _ _)
      cases hv : V.v ((4 * (n + 2) : K) * conv S.p S.p n - ((8 : K) * S.p n + (if n = 1 then S.lam else 0))) with
      | top => simp
      | coe x =>
        rw [hv] at hsub
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hsub])
    rw [hrhs_exact] at hge_sub
    exact WithTop.coe_le_coe.mp hge_sub
  linarith

lemma conv_double_split (f : ℕ → K) (k : ℕ) :
    conv f f (2 * k) = f k * f k + (2 : K) * ∑ i ∈ range k, f i * f (2 * k - i) := by
  unfold conv
  have hk_mem : k ∈ range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hk_mem, show 2 * k - k = k by omega]
  have hpart : (range (2 * k + 1)).erase k = range k ∪ Finset.Ico (k + 1) (2 * k + 1) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (range k) (Finset.Ico (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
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
          have hcast : (i : ℝ) + ((2 * k - i : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
            exact_mod_cast (show i + (2 * k - i) = 2 * k by omega)
          have hmul : (i : ℝ) * α + ((2 * k - i : ℕ) : ℝ) * α = ((2 * k : ℕ) : ℝ) * α := by
            rw [← add_mul, hcast]
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.mpr (by linarith [min_le_left (2 * E) (2 * O)])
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
          have hcast : (i : ℝ) + ((2 * k - i : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
            exact_mod_cast (show i + (2 * k - i) = 2 * k by omega)
          have hmul : (i : ℝ) * α + ((2 * k - i : ℕ) : ℝ) * α = ((2 * k : ℕ) : ℝ) * α := by
            rw [← add_mul, hcast]
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.mpr (by linarith [min_le_right (2 * E) (2 * O)])
  cases hv : V.v (∑ i ∈ range k, f i * f (2 * k - i)) with
  | top => simp
  | coe z =>
    rw [hv] at hsum
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hsum])

lemma v_conv_double_even_ge (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ j, Even j → (E : WithTop ℝ) ≤ V.v (f j) + ((j : ℝ) * α : ℝ))
    (hO : ∀ j, Odd j → (O : WithTop ℝ) ≤ V.v (f j) + ((j : ℝ) * α : ℝ))
    (k : ℕ) (hk : Even k) :
    ((min (2 * E) (1 + 2 * O) : ℝ) : WithTop ℝ) ≤
      V.v (conv f f (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
  rw [conv_double_split f k]
  have hdiag : ((2 * E : ℝ) : WithTop ℝ) ≤ V.v (f k * f k) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul]
    have ha := hE k hk
    cases hv : V.v (f k) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at ha
      have hx := WithTop.coe_le_coe.mp ha
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by push_cast; linarith)
  have hcross := v_cross_sum_ge f E O α hE hO k
  have h2cross : ((min (1 + 2 * E) (1 + 2 * O) : ℝ) : WithTop ℝ) ≤
      V.v ((2 : K) * ∑ i ∈ range k, f i * f (2 * k - i)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul, V.v_two]
    cases hv : V.v (∑ i ∈ range k, f i * f (2 * k - i)) with
    | top => simp
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hcross
      have hz := WithTop.coe_le_coe.mp hcross
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by
        rcases min_cases (2 * E) (2 * O) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hz; linarith [min_le_left (1 + 2 * E) (1 + 2 * O)]
        · rw [h] at hz; linarith [min_le_right (1 + 2 * E) (1 + 2 * O)])
  have h1 : ((min (2 * E) (1 + 2 * O) - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) ≤ V.v (f k * f k) := by
    cases hv : V.v (f k * f k) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at hdiag
      exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hdiag, min_le_left (2 * E) (1 + 2 * O)])
  have h2 : ((min (2 * E) (1 + 2 * O) - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) ≤
      V.v ((2 : K) * ∑ i ∈ range k, f i * f (2 * k - i)) := by
    cases hv : V.v ((2 : K) * ∑ i ∈ range k, f i * f (2 * k - i)) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at h2cross
      have hx := WithTop.coe_le_coe.mp h2cross
      exact WithTop.coe_le_coe.mpr (by
        rcases min_cases (1 + 2 * E) (1 + 2 * O) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hx; linarith [min_le_left (2 * E) (1 + 2 * O)]
        · rw [h] at hx; linarith [min_le_right (2 * E) (1 + 2 * O)])
  have hadd := le_trans (le_min h1 h2) (V.v_add_min _ _)
  cases hv : V.v (f k * f k + (2 : K) * ∑ i ∈ range k, f i * f (2 * k - i)) with
  | top => simp
  | coe x =>
    rw [hv] at hadd; rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hadd])

lemma v_conv_double_even_exact (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ j, Even j → (E : WithTop ℝ) ≤ V.v (f j) + ((j : ℝ) * α : ℝ))
    (hO : ∀ j, Odd j → (O : WithTop ℝ) ≤ V.v (f j) + ((j : ℝ) * α : ℝ))
    (k : ℕ) (hfk : f k ≠ 0) (hatt : V.vr (f k) + (k : ℝ) * α = E)
    (hdom : 2 * E < 1 + 2 * O) :
    V.v (conv f f (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ) = ((2 * E : ℝ) : WithTop ℝ) := by
  rw [conv_double_split f k]
  have hdiag : V.v (f k * f k) = ((2 * E - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, ← V.coe_vr hfk, ← WithTop.coe_add]
    congr 1; push_cast; linarith
  have hcross := v_cross_sum_ge f E O α hE hO k
  have hlt : V.v (f k * f k) < V.v ((2 : K) * ∑ i ∈ range k, f i * f (2 * k - i)) := by
    rw [hdiag, V.v_mul, V.v_two]
    cases hv : V.v (∑ i ∈ range k, f i * f (2 * k - i)) with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hcross
      have hz := WithTop.coe_le_coe.mp hcross
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by
        rcases min_cases (2 * E) (2 * O) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hz; linarith
        · rw [h] at hz; linarith)
  rw [V.v_add_eq_left hlt, hdiag, ← WithTop.coe_add]
  congr 1; ring

lemma v_conv_double_odd_exact (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ i, Even i → (E : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (hO : ∀ i, Odd i → (O : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (j : ℕ) (hfj : f j ≠ 0) (hatt : V.vr (f j) + (j : ℝ) * α = O)
    (hdom : 2 * O < 1 + 2 * E) :
    V.v (conv f f (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ) = ((2 * O : ℝ) : WithTop ℝ) := by
  rw [conv_double_split f j]
  have hdiag : V.v (f j * f j) = ((2 * O - ((2 * j : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, ← V.coe_vr hfj, ← WithTop.coe_add]
    congr 1; push_cast; linarith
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
  rw [V.v_add_eq_left hlt, hdiag, ← WithTop.coe_add]
  congr 1; ring

lemma v_conv_double_odd_ge (f : ℕ → K) (E O α : ℝ)
    (hE : ∀ i, Even i → (E : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (hO : ∀ i, Odd i → (O : WithTop ℝ) ≤ V.v (f i) + ((i : ℝ) * α : ℝ))
    (j : ℕ) (hj : Odd j) :
    ((min (2 * O) (1 + 2 * E) : ℝ) : WithTop ℝ) ≤
      V.v (conv f f (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
  rw [conv_double_split f j]
  have hdiag : ((2 * O : ℝ) : WithTop ℝ) ≤ V.v (f j * f j) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul]
    have ha := hO j hj
    cases hv : V.v (f j) with
    | top => simp
    | coe x =>
      rw [hv, ← WithTop.coe_add] at ha
      have hx := WithTop.coe_le_coe.mp ha
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by push_cast; linarith)
  have hcross := v_cross_sum_ge f E O α hE hO j
  have h2cross : ((min (1 + 2 * E) (1 + 2 * O) : ℝ) : WithTop ℝ) ≤
      V.v ((2 : K) * ∑ i ∈ range j, f i * f (2 * j - i)) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul, V.v_two]
    cases hv : V.v (∑ i ∈ range j, f i * f (2 * j - i)) with
    | top => simp
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hcross
      have hz := WithTop.coe_le_coe.mp hcross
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
      rw [hv, ← WithTop.coe_add] at h2cross
      have hx := WithTop.coe_le_coe.mp h2cross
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

lemma deg0_mod4_lock (α : ℝ)
    (_hEP_neg : S.E_P α < 0)
    (hconst : min (3 + 2 * S.E_P α) (2 * S.E_H α) < 0)
    (hOP : min (3 + 2 * S.E_P α) (2 * S.E_H α) < 4 + 2 * S.O_P α)
    (hOH : min (3 + 2 * S.E_P α) (2 * S.E_H α) < 1 + 2 * S.O_H α) :
    2 * S.E_H α = 3 + 2 * S.E_P α := by
  have hlin : min (3 + 2 * S.E_P α) (2 * S.E_H α) < 3 + S.E_P α := by
    linarith [min_le_left (3 + 2 * S.E_P α) (2 * S.E_H α)]
  have hv_coeff_even : ∀ k : ℕ, Even k → V.v ((4 * (((2 * k : ℕ) : K) + 2) : K)) = ((3 : ℝ) : WithTop ℝ) := by
    intro k hk
    obtain ⟨r, hr⟩ := hk
    have hc : (4 * (((2 * k : ℕ) : K) + 2) : K) = ((8 * (2 * r + 1) : ℕ) : K) := by
      rw [hr]; push_cast; ring
    rw [hc, V.v_natCast (8 * (2 * r + 1)) (by omega),
        fac2_eight_mul (2 * r + 1) (by omega), fac2_odd]; norm_num
  have h1 : 2 * S.E_H α ≤ 3 + 2 * S.E_P α := by
    by_contra hlt; push Not at hlt
    have hmin_eq : min (3 + 2 * S.E_P α) (2 * S.E_H α) = 3 + 2 * S.E_P α := min_eq_left (le_of_lt hlt)
    rw [hmin_eq] at hconst hOP hOH hlin
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' S.suppEvenP_nonempty
      (fun k => V.vr (S.p k) + (k : ℝ) * α)
    have hk_info := Finset.mem_filter.mp hk_mem
    have hpk_ne : S.p k ≠ 0 := hk_info.2.2
    have hk_even : Even k := hk_info.2.1
    have hLHS_main : V.v ((4 * (((2 * k : ℕ) : K) + 2) : K) * conv S.p S.p (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ)
        = ((3 + 2 * S.E_P α : ℝ) : WithTop ℝ) := by
      rw [V.v_mul (4 * (((2 * k : ℕ) : K) + 2) : K), hv_coeff_even k hk_even]
      have hex := v_conv_double_even_exact S.p (S.E_P α) (S.O_P α) α
        (fun j hj => S.E_P_le α hj) (fun j hj => S.O_P_le α hj)
        k hpk_ne hk_eq.symm (by linarith)
      cases hv : V.v (conv S.p S.p (2 * k)) with
      | top => rw [hv, WithTop.top_add] at hex; exact absurd hex WithTop.top_ne_coe
      | coe z =>
        rw [hv, ← WithTop.coe_add] at hex
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_eq_coe.mpr (by linarith [WithTop.coe_eq_coe.mp hex])
    have heq := S.ode_coeff (2 * k)
    have hne1 : 2 * k ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, sub_zero] at heq
    have h8p : ((3 + 2 * S.E_P α : ℝ) : WithTop ℝ) <
        V.v ((8 : K) * S.p (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
      rw [V.v_mul, V.v_eight]
      have hep := S.E_P_le α (⟨k, by omega⟩ : Even (2 * k))
      cases hv : V.v (S.p (2 * k)) with
      | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe z =>
        rw [hv, ← WithTop.coe_add] at hep
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_le_coe.mp hep])
    have hc3 : ((3 + 2 * S.E_P α : ℝ) : WithTop ℝ) <
        V.v (if 2 * k = 0 then (3 : K) else 0) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
      by_cases hk0 : 2 * k = 0
      · simp only [hk0, ↓reduceIte, V.v_three]; simp; exact WithTop.coe_lt_coe.mpr hconst
      · simp only [hk0, ↓reduceIte, V.v_zero, WithTop.top_add]; exact WithTop.coe_lt_top _
    have hrhs : ((3 + 2 * S.E_P α : ℝ) : WithTop ℝ) <
        V.v ((3 : K) * conv S.h S.h (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
      rw [V.v_mul, V.v_three, WithTop.coe_zero, zero_add]
      have hge := v_conv_double_even_ge S.h (S.E_H α) (S.O_H α) α
        (fun j hj => S.E_H_le α hj) (fun j hj => S.O_H_le α hj) k hk_even
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_min hlt hOH)) hge
    have hrearr : (4 * (((2 * k : ℕ) : K) + 2) : K) * conv S.p S.p (2 * k) =
        (3 : K) * conv S.h S.h (2 * k) + (8 : K) * S.p (2 * k)
        - (if 2 * k = 0 then (3 : K) else 0) := by linear_combination heq
    have hlt_all : ∀ a : K, ((3 + 2 * S.E_P α : ℝ) : WithTop ℝ) < V.v a + (((2 * k : ℕ) : ℝ) * α : ℝ) →
        ((3 + 2 * S.E_P α - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) < V.v a := by
      intro a ha
      cases hv : V.v a with
      | top => exact WithTop.coe_lt_top _
      | coe x =>
        rw [hv, ← WithTop.coe_add] at ha
        exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp ha])
    have ha1 := hlt_all _ hrhs
    have ha2 := hlt_all _ h8p
    have ha3 := hlt_all _ hc3
    have hcomb : ((3 + 2 * S.E_P α - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) <
        V.v ((4 * (((2 * k : ℕ) : K) + 2) : K) * conv S.p S.p (2 * k)) := by
      rw [hrearr]
      have h12 := lt_of_lt_of_le (lt_min ha1 ha2) (V.v_add_min _ _)
      exact lt_of_lt_of_le (lt_min h12 ha3) (V.v_sub_min _ _)
    cases hv : V.v ((4 * (((2 * k : ℕ) : K) + 2) : K) * conv S.p S.p (2 * k)) with
    | top => rw [hv, WithTop.top_add] at hLHS_main; exact absurd hLHS_main WithTop.top_ne_coe
    | coe x =>
      rw [hv] at hcomb
      rw [hv, ← WithTop.coe_add] at hLHS_main
      linarith [WithTop.coe_lt_coe.mp hcomb, WithTop.coe_eq_coe.mp hLHS_main]
  have h2 : 3 + 2 * S.E_P α ≤ 2 * S.E_H α := by
    by_contra hlt; push Not at hlt
    have hmin_eq : min (3 + 2 * S.E_P α) (2 * S.E_H α) = 2 * S.E_H α := min_eq_right (le_of_lt hlt)
    rw [hmin_eq] at hconst hOP hOH hlin
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' S.suppEvenH_nonempty
      (fun k => V.vr (S.h k) + (k : ℝ) * α)
    have hk_info := Finset.mem_filter.mp hk_mem
    have hhk_ne : S.h k ≠ 0 := hk_info.2.2
    have hk_even : Even k := hk_info.2.1
    have hRHS_main : V.v ((3 : K) * conv S.h S.h (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ)
        = ((2 * S.E_H α : ℝ) : WithTop ℝ) := by
      rw [V.v_mul, V.v_three, WithTop.coe_zero, zero_add]
      exact v_conv_double_even_exact S.h (S.E_H α) (S.O_H α) α
        (fun j hj => S.E_H_le α hj) (fun j hj => S.O_H_le α hj)
        k hhk_ne hk_eq.symm hOH
    have heq := S.ode_coeff (2 * k)
    have hne1 : 2 * k ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, sub_zero] at heq
    have hLHS_gt : ((2 * S.E_H α : ℝ) : WithTop ℝ) <
        V.v ((4 * (((2 * k : ℕ) : K) + 2) : K) * conv S.p S.p (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
      rw [V.v_mul (4 * (((2 * k : ℕ) : K) + 2) : K), hv_coeff_even k hk_even]
      have hge := v_conv_double_even_ge S.p (S.E_P α) (S.O_P α) α
        (fun j hj => S.E_P_le α hj) (fun j hj => S.O_P_le α hj) k hk_even
      cases hv : V.v (conv S.p S.p (2 * k)) with
      | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe z =>
        rw [hv, ← WithTop.coe_add] at hge
        have hz := WithTop.coe_le_coe.mp hge
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by
          rcases min_cases (2 * S.E_P α) (1 + 2 * S.O_P α) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h] at hz; linarith
          · rw [h] at hz; linarith)
    have h8p : ((2 * S.E_H α : ℝ) : WithTop ℝ) <
        V.v ((8 : K) * S.p (2 * k)) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
      rw [V.v_mul, V.v_eight]
      have hep := S.E_P_le α (⟨k, by omega⟩ : Even (2 * k))
      cases hv : V.v (S.p (2 * k)) with
      | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe z =>
        rw [hv, ← WithTop.coe_add] at hep
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_le_coe.mp hep])
    have hc3 : ((2 * S.E_H α : ℝ) : WithTop ℝ) <
        V.v (if 2 * k = 0 then (3 : K) else 0) + (((2 * k : ℕ) : ℝ) * α : ℝ) := by
      by_cases hk0 : 2 * k = 0
      · simp only [hk0, ↓reduceIte, V.v_three]; simp; exact WithTop.coe_lt_coe.mpr hconst
      · simp only [hk0, ↓reduceIte, V.v_zero, WithTop.top_add]; exact WithTop.coe_lt_top _
    have hlt_all : ∀ a : K, ((2 * S.E_H α : ℝ) : WithTop ℝ) < V.v a + (((2 * k : ℕ) : ℝ) * α : ℝ) →
        ((2 * S.E_H α - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) < V.v a := by
      intro a ha
      cases hv : V.v a with
      | top => exact WithTop.coe_lt_top _
      | coe x =>
        rw [hv, ← WithTop.coe_add] at ha
        exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp ha])
    have ha1 := hlt_all _ hLHS_gt
    have ha2 := hlt_all _ h8p
    have ha3 := hlt_all _ hc3
    have hcomb : ((2 * S.E_H α - ((2 * k : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) <
        V.v ((3 : K) * conv S.h S.h (2 * k)) := by
      rw [← heq]
      have h12 := lt_of_lt_of_le (lt_min ha1 ha2) (V.v_sub_min _ _)
      exact lt_of_lt_of_le (lt_min h12 ha3) (V.v_add_min _ _)
    cases hv : V.v ((3 : K) * conv S.h S.h (2 * k)) with
    | top => rw [hv, WithTop.top_add] at hRHS_main; exact absurd hRHS_main WithTop.top_ne_coe
    | coe x =>
      rw [hv] at hcomb
      rw [hv, ← WithTop.coe_add] at hRHS_main
      linarith [WithTop.coe_lt_coe.mp hcomb, WithTop.coe_eq_coe.mp hRHS_main]
  linarith

lemma deg2_mod4_gap_forcing (α : ℝ)
    (hEP : S.E_P α < -1)
    (hdE : S.E_H α - S.E_P α = 3 / 2)
    (hdO : S.O_H α - S.O_P α = 1 / 2) :
    S.E_P α + 3 / 2 ≤ S.O_P α := by
  by_contra hlt; push Not at hlt
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' S.suppOddH_nonempty
    (fun j => V.vr (S.h j) + (j : ℝ) * α)
  have hj_info := Finset.mem_filter.mp hj_mem
  have hhj_ne : S.h j ≠ 0 := hj_info.2.2
  have hj_odd : Odd j := hj_info.2.1
  have h2j_ne0 : 2 * j ≠ 0 := by obtain ⟨r, hr⟩ := hj_odd; omega
  have h2j_ne1 : 2 * j ≠ 1 := by omega
  have hRHS_main : V.v ((3 : K) * conv S.h S.h (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ)
      = ((1 + 2 * S.O_P α : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, V.v_three, WithTop.coe_zero, zero_add]
    have hex := v_conv_double_odd_exact S.h (S.E_H α) (S.O_H α) α
      (fun i hi => S.E_H_le α hi) (fun i hi => S.O_H_le α hi)
      j hhj_ne hj_eq.symm (by linarith)
    rw [hex]; congr 1; linarith
  have hv_coeff_odd : ((4 : ℝ) : WithTop ℝ) ≤ V.v ((4 * (((2 * j : ℕ) : K) + 2) : K)) := by
    obtain ⟨r, hr⟩ := hj_odd
    have hc : (4 * (((2 * j : ℕ) : K) + 2) : K) = ((4 * (2 * j + 2) : ℕ) : K) := by push_cast; ring
    rw [hc, V.v_four_mul_add_two]
    have h4mul : 2 * j + 2 = 4 * (r + 1) := by omega
    rw [h4mul, fac2_four_mul (r + 1) (by omega)]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4 ≤ 2 + (2 + (r + 1).factorization 2) by omega))
  have hLHS_gt : ((1 + 2 * S.O_P α : ℝ) : WithTop ℝ) <
      V.v ((4 * (((2 * j : ℕ) : K) + 2) : K) * conv S.p S.p (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul (4 * (((2 * j : ℕ) : K) + 2) : K)]
    have hge := v_conv_double_odd_ge S.p (S.E_P α) (S.O_P α) α
      (fun i hi => S.E_P_le α hi) (fun i hi => S.O_P_le α hi) j hj_odd
    cases hv1 : V.v ((4 * (((2 * j : ℕ) : K) + 2) : K)) with
    | top => rw [WithTop.top_add, WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe c =>
      rw [hv1] at hv_coeff_odd
      have hc4 : (4 : ℝ) ≤ c := WithTop.coe_le_coe.mp hv_coeff_odd
      cases hv2 : V.v (conv S.p S.p (2 * j)) with
      | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe z =>
        rw [hv2, ← WithTop.coe_add] at hge
        have hz := WithTop.coe_le_coe.mp hge
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by
          rcases min_cases (2 * S.O_P α) (1 + 2 * S.E_P α) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h] at hz; linarith
          · rw [h] at hz; linarith)
  have h8p : ((1 + 2 * S.O_P α : ℝ) : WithTop ℝ) <
      V.v ((8 : K) * S.p (2 * j)) + (((2 * j : ℕ) : ℝ) * α : ℝ) := by
    rw [V.v_mul, V.v_eight]
    have hep := S.E_P_le α (⟨j, by omega⟩ : Even (2 * j))
    cases hv : V.v (S.p (2 * j)) with
    | top => rw [WithTop.add_top, WithTop.top_add]; exact WithTop.coe_lt_top _
    | coe z =>
      rw [hv, ← WithTop.coe_add] at hep
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_le_coe.mp hep])
  have heq := S.ode_coeff (2 * j)
  simp only [h2j_ne0, h2j_ne1, ↓reduceIte, add_zero, sub_zero] at heq
  have hlt_all : ∀ a : K, ((1 + 2 * S.O_P α : ℝ) : WithTop ℝ) < V.v a + (((2 * j : ℕ) : ℝ) * α : ℝ) →
      ((1 + 2 * S.O_P α - ((2 * j : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) < V.v a := by
    intro a ha
    cases hv : V.v a with
    | top => exact WithTop.coe_lt_top _
    | coe x =>
      rw [hv, ← WithTop.coe_add] at ha
      exact WithTop.coe_lt_coe.mpr (by linarith [WithTop.coe_lt_coe.mp ha])
  have hcomb : ((1 + 2 * S.O_P α - ((2 * j : ℕ) : ℝ) * α : ℝ) : WithTop ℝ) <
      V.v ((3 : K) * conv S.h S.h (2 * j)) := by
    rw [← heq]
    exact lt_of_lt_of_le (lt_min (hlt_all _ hLHS_gt) (hlt_all _ h8p)) (V.v_sub_min _ _)
  cases hv : V.v ((3 : K) * conv S.h S.h (2 * j)) with
  | top => rw [hv, WithTop.top_add] at hRHS_main; exact absurd hRHS_main WithTop.top_ne_coe
  | coe x =>
    rw [hv] at hcomb
    rw [hv, ← WithTop.coe_add] at hRHS_main
    linarith [WithTop.coe_lt_coe.mp hcomb, WithTop.coe_eq_coe.mp hRHS_main]

/-! ### Part 4: Theorem B Part 1 (`β = -1` Impossible for All `M ≥ 1`) -/

theorem theorem_B_part1_no_beta_neg_one
    (hbeta : ∀ k : ℕ, 1 ≤ k → ((k : ℝ) : WithTop ℝ) ≤ V.v (S.h k)) : False := by
  have hEH : S.E_H (-1) = 0 := by
    apply le_antisymm
    · have h0 : 0 ∈ S.suppEvenH := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨0, rfl⟩, by rw [S.h0]; exact V.one_ne_zero⟩
      have hvr0 : V.vr (S.h 0) = 0 := by
        have h := V.coe_vr (show S.h 0 ≠ 0 by rw [S.h0]; exact V.one_ne_zero)
        have h1 : V.v (S.h 0) = ((0 : ℝ) : WithTop ℝ) := by rw [S.h0, V.v_one]
        rw [h1] at h; exact WithTop.coe_eq_coe.mp h
      calc S.E_H (-1) ≤ V.vr (S.h 0) + (0 : ℕ) * (-1 : ℝ) := Finset.inf'_le _ h0
        _ = 0 := by simp [hvr0]
    · rw [E_H, Finset.le_inf'_iff]
      intro k hk
      have hk_ne : S.h k ≠ 0 := (Finset.mem_filter.mp hk).2.2
      by_cases hk0 : k = 0
      · subst hk0
        have hvr0 : V.vr (S.h 0) = 0 := by
          have h := V.coe_vr hk_ne
          have h1 : V.v (S.h 0) = ((0 : ℝ) : WithTop ℝ) := by rw [S.h0, V.v_one]
          rw [h1] at h; exact WithTop.coe_eq_coe.mp h
        simp [hvr0]
      · have hb := hbeta k (by omega)
        rw [← V.coe_vr hk_ne] at hb
        have : (k : ℝ) ≤ V.vr (S.h k) := WithTop.coe_le_coe.mp hb
        linarith
  have hOH : S.O_H (-1) = 0 := by
    apply le_antisymm
    · have h1 : 1 ∈ S.suppOddH := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := S.hM_pos; omega), ⟨0, rfl⟩, S.h1_ne⟩
      have hvr1 : V.vr (S.h 1) = 1 := by
        have h := V.coe_vr S.h1_ne; rw [S.v_h1] at h; exact WithTop.coe_eq_coe.mp h
      calc S.O_H (-1) ≤ V.vr (S.h 1) + (1 : ℕ) * (-1 : ℝ) := Finset.inf'_le _ h1
        _ = 0 := by simp [hvr1]
    · rw [O_H, Finset.le_inf'_iff]
      intro k hk
      have hk_info := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := by obtain ⟨r, hr⟩ := hk_info.2.1; omega
      have hb := hbeta k hk1
      rw [← V.coe_vr hk_info.2.2] at hb
      have : (k : ℝ) ≤ V.vr (S.h k) := WithTop.coe_le_coe.mp hb
      linarith
  have hn2 := S.ode_coeff 2
  simp only [conv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide, S.p0, S.p1, S.h0, one_mul, mul_one,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero, sub_zero] at hn2
  have hp2_eq : (24 : K) * S.p 2 = (3 : K) * (S.h 1 * S.h 1) + (6 : K) * S.h 2 - (16 : K) := by
    linear_combination hn2
  have hv_h1sq : V.v ((3 : K) * (S.h 1 * S.h 1)) = ((2 : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, V.v_three, V.v_mul, S.v_h1, ← WithTop.coe_add, ← WithTop.coe_add]; norm_num
  have hv_6h2 : ((2 : ℝ) : WithTop ℝ) < V.v ((6 : K) * S.h 2) := by
    rw [V.v_mul, V.v_six]
    have hb2 := hbeta 2 (by decide)
    cases hv : V.v (S.h 2) with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe x =>
      rw [hv] at hb2
      have hx : (2 : ℝ) ≤ x := by simpa using WithTop.coe_le_coe.mp hb2
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by linarith)
  have hv_24p2 : V.v ((24 : K) * S.p 2) = ((2 : ℝ) : WithTop ℝ) := by
    rw [hp2_eq]
    have h12 : V.v ((3 : K) * (S.h 1 * S.h 1) + (6 : K) * S.h 2) = ((2 : ℝ) : WithTop ℝ) := by
      rw [V.v_add_eq_left (by rw [hv_h1sq]; exact hv_6h2), hv_h1sq]
    rw [V.v_sub_eq_left (by rw [h12, V.v_sixteen]; exact WithTop.coe_lt_coe.mpr (by norm_num)), h12]
  have hv_24 : V.v (24 : K) = ((3 : ℝ) : WithTop ℝ) := by
    have h := V.v_natCast 24 (by decide)
    have hf : (24 : ℕ).factorization 2 = 3 := by
      have : (24 : ℕ) = 8 * 3 := by decide
      rw [this, fac2_eight_mul 3 (by decide), fac2_odd 1]
    simpa [hf] using h
  have hv_p2 : V.v (S.p 2) = ((-1 : ℝ) : WithTop ℝ) := by
    rw [V.v_mul, hv_24] at hv_24p2
    cases hv : V.v (S.p 2) with
    | top => rw [hv] at hv_24p2; exact absurd hv_24p2 (by simp)
    | coe x =>
      rw [hv, ← WithTop.coe_add] at hv_24p2
      have : (3 : ℝ) + x = 2 := WithTop.coe_eq_coe.mp hv_24p2
      rw [show x = -1 by linarith]
  have hEP_le : S.E_P (-1) ≤ -3 := by
    have hle := S.E_P_le (-1) (⟨1, rfl⟩ : Even 2)
    rw [hv_p2, ← WithTop.coe_add] at hle
    have := WithTop.coe_le_coe.mp hle
    norm_num at this; linarith
  have hOP_le : 4 + 2 * S.O_P (-1) ≤ 3 + 2 * S.E_P (-1) := by
    by_contra hgt; push Not at hgt
    have hlock := S.deg0_mod4_lock (-1) (by linarith)
      (by rw [hEH, min_eq_left (by linarith)]; linarith)
      (by rw [hEH, min_eq_left (by linarith)]; exact hgt)
      (by rw [hEH, hOH, min_eq_left (by linarith)]; linarith)
    linarith
  have hcons := S.odd_conservation (α := -1) (by linarith) (by linarith)
  linarith

/-! ### Part 5: Main New Result — All-Odd-`M` Closure of Subcase 2 & Theorem B Part 2 -/

theorem theorem_subcase2_unified_odd (hodd : Odd M) (β : ℝ)
    (hEH_β : S.E_H β = 0)
    (hEP_β : S.E_P β = -3 / 2)
    (hOP_β : 0 ≤ S.O_P β)
    (hOH_β : S.O_H β = 1 / 2 + S.O_P β) : False := by
  have hEP_lt : ∀ α < β, S.E_P α < -3 / 2 := by
    intro α hα
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf' S.suppEvenP_nonempty
      (fun k => V.vr (S.p k) + (k : ℝ) * β)
    have hk₀_even : Even k₀ := (Finset.mem_filter.mp hk₀_mem).2.1
    have hk₀_ge2 : (2 : ℝ) ≤ (k₀ : ℝ) := by
      by_cases h0 : k₀ = 0
      · subst h0
        have : S.E_P β = 0 := by rw [E_P, hk₀_eq]; simp [S.vr_p0]
        linarith
      · obtain ⟨r, hr⟩ := hk₀_even
        exact_mod_cast (show 2 ≤ k₀ by omega)
    have hle : S.E_P α ≤ V.vr (S.p k₀) + (k₀ : ℝ) * α := Finset.inf'_le _ hk₀_mem
    have heq : V.vr (S.p k₀) + (k₀ : ℝ) * β = -3 / 2 := by rw [← hk₀_eq]; exact hEP_β
    nlinarith
  have hcons : ∀ α < β, (S.E_H α - S.E_P α) + (S.O_H α - S.O_P α) = 2 := by
    intro α hα
    have hep := hEP_lt α hα
    have hop := S.O_P_le_alpha α
    exact S.odd_conservation (by linarith) (by linarith)
  have hlock_all : ∀ α ≤ β, S.E_H α - S.E_P α = 3 / 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨α₁, hα₁_le, hα₁_ne⟩ := hnot
    set U : Set ℝ := {t : ℝ | t ≤ β ∧ S.E_H t - S.E_P t ≠ 3 / 2}
    have hU_ne : U.Nonempty := ⟨α₁, hα₁_le, hα₁_ne⟩
    have hU_bdd : BddAbove U := ⟨β, fun t ht => ht.1⟩
    set α₀ := sSup U
    have hα₀_le : α₀ ≤ β := csSup_le hU_ne (fun t ht => ht.1)
    have hdE_α₀ : S.E_H α₀ - S.E_P α₀ = 3 / 2 := by
      by_cases hα₀_eq : α₀ = β
      · rw [hα₀_eq, hEH_β, hEP_β]; norm_num
      · have hα₀_lt : α₀ < β := lt_of_le_of_ne hα₀_le hα₀_eq
        by_contra hne
        set gap := |(S.E_H α₀ - S.E_P α₀) - 3 / 2|
        have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
        set t := min β (α₀ + gap / (4 * ((M : ℝ) + 1)))
        have ht_gt : α₀ < t := by
          apply lt_min hα₀_lt
          have hden : (0 : ℝ) < 4 * ((M : ℝ) + 1) := by positivity
          linarith [div_pos hgap_pos hden]
        have ht_le : t ≤ β := min_le_left _ _
        have ht_notU : t ∉ U := fun htU => not_le_of_gt ht_gt (le_csSup hU_bdd htU)
        have ht_eq : S.E_H t - S.E_P t = 3 / 2 := by
          by_contra hne_t; exact ht_notU ⟨ht_le, hne_t⟩
        have hlip1 := S.E_H_lipschitz α₀ t
        have hlip2 := S.E_P_lipschitz α₀ t
        have hdist : |α₀ - t| ≤ gap / (4 * ((M : ℝ) + 1)) := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_gt)]
          linarith [min_le_right β (α₀ + gap / (4 * ((M : ℝ) + 1)))]
        have hbound : gap ≤ 2 * (M : ℝ) * |α₀ - t| := by
          have : (S.E_H α₀ - S.E_P α₀) - 3 / 2 = (S.E_H α₀ - S.E_H t) - (S.E_P α₀ - S.E_P t) := by linarith
          calc gap = |(S.E_H α₀ - S.E_P α₀) - 3 / 2| := rfl
            _ = |(S.E_H α₀ - S.E_H t) - (S.E_P α₀ - S.E_P t)| := by rw [this]
            _ ≤ |S.E_H α₀ - S.E_H t| + |S.E_P α₀ - S.E_P t| := abs_sub _ _
            _ ≤ (M : ℝ) * |α₀ - t| + (M : ℝ) * |α₀ - t| := add_le_add hlip1 hlip2
            _ = 2 * (M : ℝ) * |α₀ - t| := by ring
        have hprod : 2 * (M : ℝ) * (gap / (4 * ((M : ℝ) + 1))) < gap := by
          have hden : (0 : ℝ) < 4 * ((M : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith
        have : 2 * (M : ℝ) * |α₀ - t| ≤ 2 * (M : ℝ) * (gap / (4 * ((M : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
        linarith
    have hgap_α₀ : S.E_P α₀ + 3 / 2 ≤ S.O_P α₀ ∧ S.O_H α₀ = 1 / 2 + S.O_P α₀ := by
      by_cases hα₀_eq : α₀ = β
      · rw [hα₀_eq, hEP_β, hOH_β]; exact ⟨by linarith, rfl⟩
      · have hα₀_lt : α₀ < β := lt_of_le_of_ne hα₀_le hα₀_eq
        have hco := hcons α₀ hα₀_lt
        have hdO : S.O_H α₀ - S.O_P α₀ = 1 / 2 := by linarith
        have hEP_α₀ := hEP_lt α₀ hα₀_lt
        exact ⟨S.deg2_mod4_gap_forcing α₀ (by linarith) hdE_α₀ hdO, by linarith⟩
    set δ : ℝ := 1 / (4 * ((M : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hno_below : ∀ t, α₀ - δ < t → t ≤ β → t ∉ U := by
      intro t ht_gt ht_le htU
      by_cases ht_ge : α₀ ≤ t
      · by_cases ht_eq : t = α₀
        · exact htU.2 (by rw [ht_eq]; exact hdE_α₀)
        · exact not_le_of_gt (lt_of_le_of_ne ht_ge (Ne.symm ht_eq)) (le_csSup hU_bdd htU)
      · push Not at ht_ge
        have ht_lt_β : t < β := lt_of_lt_of_le ht_ge hα₀_le
        have hEP_t : S.E_P t < -3 / 2 := hEP_lt t ht_lt_β
        have hdist : |t - α₀| < δ := by
          rw [abs_of_neg (sub_neg.mpr ht_ge)]; linarith
        have hM_bound : (M : ℝ) * |t - α₀| < 1 / 4 := by
          have hM_lt : (M : ℝ) * δ < 1 / 4 := by
            have hden : (0 : ℝ) < 4 * ((M : ℝ) + 1) := by positivity
            have : (M : ℝ) * (1 / (4 * ((M : ℝ) + 1))) = (M : ℝ) / (4 * ((M : ℝ) + 1)) := by ring
            rw [this, div_lt_iff₀ hden]; linarith
          calc (M : ℝ) * |t - α₀| ≤ (M : ℝ) * δ :=
                mul_le_mul_of_nonneg_left (le_of_lt hdist) (Nat.cast_nonneg M)
            _ < 1 / 4 := hM_lt
        have h1 := lt_of_le_of_lt (S.E_P_lipschitz t α₀) hM_bound
        have h2 := lt_of_le_of_lt (S.O_P_lipschitz t α₀) hM_bound
        have h3 := lt_of_le_of_lt (S.E_H_lipschitz t α₀) hM_bound
        have h4 := lt_of_le_of_lt (S.O_H_lipschitz t α₀) hM_bound
        rw [abs_lt] at h1 h2 h3 h4
        have hlock := S.deg0_mod4_lock t (by linarith)
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        exact htU.2 (by linarith)
    have hub : α₀ ≤ α₀ - δ := by
      apply csSup_le hU_ne
      intro t htU
      by_contra hgt; push Not at hgt
      exact hno_below t hgt htU.1 htU
    linarith
  have hdO_all : ∀ α < β, S.O_H α - S.O_P α = 1 / 2 := by
    intro α hα
    have h1 := hcons α hα
    have h2 := hlock_all α (le_of_lt hα)
    linarith
  have hM_oddP : M ∈ S.suppOddP :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd, S.pM_ne⟩
  have hM_oddH : M ∈ S.suppOddH :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd, S.hM_ne⟩
  set B_P : ℝ := S.suppOddP.sup' S.suppOddP_nonempty (fun k => |V.vr (S.p k) - V.vr (S.p M)|)
  set B_H : ℝ := S.suppOddH.sup' S.suppOddH_nonempty (fun k => |V.vr (S.h k) - V.vr (S.h M)|)
  set α_neg : ℝ := min (β - 1) (-(B_P + B_H + 1))
  have hα_neg_lt : α_neg < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hα_neg_le : α_neg ≤ -(B_P + B_H + 1) := min_le_right _ _
  have hB_P_nn : 0 ≤ B_P := le_trans (abs_nonneg _) (Finset.le_sup' (f := fun k => |V.vr (S.p k) - V.vr (S.p M)|) hM_oddP)
  have hB_H_nn : 0 ≤ B_H := le_trans (abs_nonneg _) (Finset.le_sup' (f := fun k => |V.vr (S.h k) - V.vr (S.h M)|) hM_oddH)
  have hOP_neg : S.O_P α_neg = V.vr (S.p M) + (M : ℝ) * α_neg := by
    apply le_antisymm
    · exact Finset.inf'_le _ hM_oddP
    · rw [O_P, Finset.le_inf'_iff]
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      by_cases heq : k = M
      · rw [heq]
      · have hk_lt : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show k + 1 ≤ M by omega)
        have hbd : |V.vr (S.p k) - V.vr (S.p M)| ≤ B_P := Finset.le_sup' (f := fun k => |V.vr (S.p k) - V.vr (S.p M)|) hk
        have hdiff : V.vr (S.p M) - V.vr (S.p k) ≤ B_P := by
          rw [abs_sub_comm] at hbd; exact le_trans (le_abs_self _) hbd
        nlinarith
  have hOH_neg : S.O_H α_neg = V.vr (S.h M) + (M : ℝ) * α_neg := by
    apply le_antisymm
    · exact Finset.inf'_le _ hM_oddH
    · rw [O_H, Finset.le_inf'_iff]
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      by_cases heq : k = M
      · rw [heq]
      · have hk_lt : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show k + 1 ≤ M by omega)
        have hbd : |V.vr (S.h k) - V.vr (S.h M)| ≤ B_H := Finset.le_sup' (f := fun k => |V.vr (S.h k) - V.vr (S.h M)|) hk
        have hdiff : V.vr (S.h M) - V.vr (S.h k) ≤ B_H := by
          rw [abs_sub_comm] at hbd; exact le_trans (le_abs_self _) hbd
        nlinarith
  have hjump := S.top_degree_val_diff_odd hodd
  have hcontra := hdO_all α_neg hα_neg_lt
  linarith

/-- **Subcase 2 Closure (all odd `M = 2d - 1 ≥ 1`)**. -/
theorem theorem_subcase2_impossible_odd (hodd : Odd M) (β : ℝ)
    (_hβ_pos : 0 < β)
    (hEH_β : S.E_H β = 0)
    (hEP_β : S.E_P β = -3 / 2)
    (hOP_β : 0 < S.O_P β)
    (hOH_β : S.O_H β = 1 / 2 + S.O_P β) : False :=
  S.theorem_subcase2_unified_odd hodd β hEH_β hEP_β (le_of_lt hOP_β) hOH_β

/-- **Theorem B, Part 2 (all odd `M = 2d - 1 ≥ 1`)**:
`β = 0` with `E_H(0) = 0`, `O_H(0) ≥ 0`, `E_P(0) = -3/2` is impossible. -/
theorem theorem_B_part2_no_beta_zero_EP_neg32_odd (hodd : Odd M)
    (hEH_0 : S.E_H 0 = 0)
    (_hOH_0 : 0 ≤ S.O_H 0)
    (hEP_0 : S.E_P 0 = -3 / 2) : False := by
  have hOP_le0 : S.O_P 0 ≤ 0 := S.O_P_le_alpha 0
  have hcons := S.odd_conservation (α := 0) (by linarith) (by linarith)
  have hdO : S.O_H 0 - S.O_P 0 = 1 / 2 := by linarith
  have hOP_ge0 : 0 ≤ S.O_P 0 := by
    by_contra hlt; push Not at hlt
    have hgap := S.deg2_mod4_gap_forcing 0 (by linarith) (by linarith) hdO
    linarith
  exact S.theorem_subcase2_unified_odd hodd 0 hEH_0 hEP_0 hOP_ge0 (by linarith)

end Height4Sol

end JC2.Wave5TwoAdic

#print axioms JC2.Wave5TwoAdic.Height4Sol.theorem_A_no_integral_solution
#print axioms JC2.Wave5TwoAdic.Height4Sol.theorem_B_part1_no_beta_neg_one
#print axioms JC2.Wave5TwoAdic.Height4Sol.theorem_subcase2_unified_odd
#print axioms JC2.Wave5TwoAdic.Height4Sol.theorem_subcase2_impossible_odd
#print axioms JC2.Wave5TwoAdic.Height4Sol.theorem_B_part2_no_beta_zero_EP_neg32_odd
