import Mathlib

/-!
Collatz Wave 7 Explorer 3:
Self-contained Lean 4 + Mathlib formalization of:
1. Exact Finite-Scale Harmonic Transfer & Mod-3 Harmonic Conservation Law for S-invariant sets,
   with uniform O(1) discrepancy bound -3/2 <= H(A_2, X) - (1/3) H(A, X) <= 1/3.
2. Exact Positivity-Breaking Residual Tail Bound R_pos(A, X) <= 1 / (2 * X_0) for min(A) > X_0.
3. Exact Minimal-Exception Basin Identity (B(a*) = Pred_S(a*)) and Positivity-Breaking
   Mod-16 / Mod-4 Sign-Flip Lock (3n+1 => mod 16 in {7, 11, 15}; 3n-1 => mod 4 = 1).
4. 2x-Sharpened Exact Markov-Prefix Log-to-Natural Transfer for 2n-invariant sets
   (improving Wave 6's constant from 2*U*ln(2) to (D/(D-U))*U*ln(2)).
5. Unconditional Mod-8 Circle-Rotation Lock (2^N = 3^u + 1 => N = 2 ∧ u = 1).

Standard axioms only (propext, Classical.choice, Quot.sound); zero `sorry`.
-/

namespace CollatzWave7Exp3
open scoped BigOperators

/-- Shortcut Collatz map S_+(n). -/
def S_plus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Shortcut 3n-1 map S_-(n). -/
def S_minus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- 2n-invariance on positive integers. -/
def IsTwoInvariant (A : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (A (2 * n) ↔ A n)

/-- Complete S_+-invariance on positive integers. -/
def IsSInvariant (A : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (A (S_plus n) ↔ A n)

/-- Every S_+-invariant set is 2n-invariant. -/
theorem isTwoInvariant_of_isSInvariant {A : ℕ → Prop} (hA : IsSInvariant A) :
    IsTwoInvariant A := by
  intro n hn
  have h2n : 1 ≤ 2 * n := by omega
  have hS : S_plus (2 * n) = n := by
    unfold S_plus
    have : (2 * n) % 2 = 0 := by omega
    simp [this]
  rw [← hA (2 * n) h2n, hS]

/-- Partial harmonic sum H(A, X) = ∑_{n ∈ [1, X], A n} 1/n. -/
noncomputable def H (A : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc 1 X, if A n then (1 : ℝ) / (n : ℝ) else 0

/-- Window harmonic sum H(A ∩ (a, b]). -/
noncomputable def Hwin (A : ℕ → Prop) (a b : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Ioc a b, if A n then (1 : ℝ) / (n : ℝ) else 0

/-- Positivity-breaking harmonic residual R_pos(A, X). -/
noncomputable def Rpos (A : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ m ∈ Finset.Icc 2 ((3 * X + 1) / 2),
    if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0

/-- Splitting H(A, b) = H(A, a) + Hwin(A, a, b) when a ≤ b. -/
lemma H_split (A : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) :
    H A b = H A a + Hwin A a b := by
  classical
  unfold H Hwin
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    rw [Finset.mem_Ioc] at hx2
    omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Exact finite-scale harmonic transfer identity for S_+-invariant sets:
    H(A, X) = (1/2) H(A, X/2) + (3/2) H(A_2, (3X+1)/2) + (3/2) R_pos(A, X). -/
theorem exact_harmonic_transfer_S_inv
    (A : ℕ → Prop) (hA : IsSInvariant A) (X : ℕ) :
    H A X = (1 / 2 : ℝ) * H A (X / 2)
      + (3 / 2 : ℝ) * H (fun m => A m ∧ m % 3 = 2) ((3 * X + 1) / 2)
      + (3 / 2 : ℝ) * Rpos A X := by
  classical
  unfold H Rpos
  -- Split Icc 1 X into even and odd parts
  have hpart :
      (∑ n ∈ Finset.Icc 1 X, if A n then (1 : ℝ) / (n : ℝ) else 0) =
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % 2 = 0), if A n then (1 : ℝ) / (n : ℝ) else 0) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % 2 ≠ 0), if A n then (1 : ℝ) / (n : ℝ) else 0) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  -- Even part bijection: n = 2*m
  have heven :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % 2 = 0), if A n then (1 : ℝ) / (n : ℝ) else 0) =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 (X / 2), if A m then (1 : ℝ) / (m : ℝ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun n _ => n / 2)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      omega
    · intro n1 hn1 n2 hn2 hEq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨2 * m, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hSn : S_plus n = n / 2 := by unfold S_plus; simp [hn.2]
      have hiff : A n ↔ A (n / 2) := by
        rw [← hSn]
        exact (hA n hn.1.1).symm
      have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
        have : n = 2 * (n / 2) := by omega
        exact_mod_cast this
      by_cases hAn : A n
      · have hAm : A (n / 2) := hiff.mp hAn
        simp only [if_pos hAn, if_pos hAm]
        rw [hn_eq]
        ring
      · have hAm : ¬ A (n / 2) := fun h => hAn (hiff.mpr h)
        simp only [if_neg hAn, if_neg hAm, mul_zero]
  -- Odd part bijection: m = (3*n + 1)/2
  have hodd :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % 2 ≠ 0), if A n then (1 : ℝ) / (n : ℝ) else 0) =
      (3 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          if A m ∧ m % 3 = 2 then (1 : ℝ) / (m : ℝ) else 0) +
      (3 / 2 : ℝ) * (∑ m ∈ Finset.Icc 2 ((3 * X + 1) / 2),
          if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0) := by
    -- First show Icc 1 and Icc 2 agree when m % 3 = 2 (since 1 % 3 = 1 ≠ 2)
    have hIcc12 :
        (∑ m ∈ Finset.Icc 1 ((3 * X + 1) / 2),
            if A m ∧ m % 3 = 2 then (1 : ℝ) / (m : ℝ) else 0) =
        (∑ m ∈ Finset.Icc 2 ((3 * X + 1) / 2),
            if A m ∧ m % 3 = 2 then (1 : ℝ) / (m : ℝ) else 0) := by
      by_cases hX0 : (3 * X + 1) / 2 = 0
      · have h1 : Finset.Icc 1 ((3 * X + 1) / 2) = ∅ := by simp [hX0]
        have h2 : Finset.Icc 2 ((3 * X + 1) / 2) = ∅ := by simp [hX0]
        simp [h1, h2]
      · have hge1 : 1 ≤ (3 * X + 1) / 2 := by omega
        have hsplit1 : Finset.Icc 1 ((3 * X + 1) / 2) = insert 1 (Finset.Icc 2 ((3 * X + 1) / 2)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp)]
        have h1mod : ¬ (A 1 ∧ 1 % 3 = 2) := by omega
        simp [h1mod]
    rw [hIcc12, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    -- Restrict RHS sum to m % 3 = 2
    have hfilt :
        (∑ m ∈ Finset.Icc 2 ((3 * X + 1) / 2),
          (3 / 2 : ℝ) * ((if A m ∧ m % 3 = 2 then (1 : ℝ) / (m : ℝ) else 0) +
            (if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0))) =
        (∑ m ∈ (Finset.Icc 2 ((3 * X + 1) / 2)).filter (fun m => m % 3 = 2),
          (3 / 2 : ℝ) * ((if A m ∧ m % 3 = 2 then (1 : ℝ) / (m : ℝ) else 0) +
            (if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0))) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnot
      simp only [Finset.mem_filter] at hnot
      have hne : m % 3 ≠ 2 := fun h => hnot ⟨hm, h⟩
      have hfalse : ¬ (A m ∧ m % 3 = 2) := fun h => hne h.2
      simp [hfalse]
    rw [hfilt]
    apply Finset.sum_bij (fun n _ => (3 * n + 1) / 2)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      omega
    · intro n1 hn1 n2 hn2 hEq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨(2 * m - 1) / 3, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      set m := (3 * n + 1) / 2 with hm_def
      have hSn : S_plus n = m := by unfold S_plus; simp [hn.2, hm_def]
      have hmod3 : m % 3 = 2 := by omega
      have hiff : A n ↔ (A m ∧ m % 3 = 2) := by
        constructor
        · intro hAn
          exact ⟨(hA n hn.1.1).mpr (by rwa [hSn]), hmod3⟩
        · intro ⟨hAm, _⟩
          exact (hA n hn.1.1).mp (by rwa [hSn])
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by omega
        exact_mod_cast this
      have hrel : 2 * (m : ℝ) - 1 = 3 * (n : ℝ) := by
        have : 2 * m = 3 * n + 1 := by omega
        have hcast : (2 * m : ℝ) = (3 * n + 1 : ℝ) := by exact_mod_cast this
        linarith
      by_cases hAn : A n
      · have hAm : A m ∧ m % 3 = 2 := hiff.mp hAn
        simp only [if_pos hAn, if_pos hAm]
        have h2m1_ne : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp
        nlinarith [hrel]
      · have hAm : ¬ (A m ∧ m % 3 = 2) := fun h => hAn (hiff.mpr h)
        simp only [if_neg hAn, if_neg hAm, add_zero, mul_zero]
  rw [heven, hodd]
  ring

/-- Exact Finite-Scale Mod-3 Harmonic Conservation Law for S_+-invariant sets:
    H(A_2, X) - (1/3) H(A, X) = (1/3) Hwin(A, X/2, X) - Hwin(A_2, X, (3X+1)/2) - Rpos(A, X). -/
theorem mod3_harmonic_conservation
    (A : ℕ → Prop) (hA : IsSInvariant A) (X : ℕ) :
    H (fun m => A m ∧ m % 3 = 2) X - (1 / 3 : ℝ) * H A X =
      (1 / 3 : ℝ) * Hwin A (X / 2) X
      - Hwin (fun m => A m ∧ m % 3 = 2) X ((3 * X + 1) / 2)
      - Rpos A X := by
  have hT := exact_harmonic_transfer_S_inv A hA X
  have hS1 := H_split A (X / 2) X (by omega)
  have hS2 := H_split (fun m => A m ∧ m % 3 = 2) X ((3 * X + 1) / 2) (by omega)
  linarith

/-- Nonnegativity of Hwin. -/
lemma Hwin_nonneg (A : ℕ → Prop) (a b : ℕ) : 0 ≤ Hwin A a b := by
  classical
  unfold Hwin
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · positivity
  · rfl

/-- Elementary bound: Hwin(A, a, b) ≤ (b - a) / (a + 1) for a ≤ b. -/
lemma Hwin_le_ratio (A : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) :
    Hwin A a b ≤ ((b - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
  classical
  unfold Hwin
  calc
    (∑ n ∈ Finset.Ioc a b, if A n then (1 : ℝ) / (n : ℝ) else 0)
      ≤ ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((a + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Ioc] at hn
        split_ifs
        · have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
          have hle : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show a + 1 ≤ n by omega)
          exact one_div_le_one_div_of_le ha1 hle
        · positivity
    _ = ((Finset.Ioc a b).card : ℝ) * ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((b - a : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) := by
        rw [Nat.card_Ioc, mul_one_div]

/-- Positivity-breaking residual tail bound: if A is supported on (X0, ∞) with X0 ≥ 1,
    then 0 ≤ Rpos(A, X) ≤ 1 / (2 * X0). -/
theorem positivity_breaking_residual_bound
    (A : ℕ → Prop) (X0 X : ℕ) (hX0 : 1 ≤ X0) (hsupp : ∀ m, A m → X0 < m) :
    0 ≤ Rpos A X ∧ Rpos A X ≤ 1 / (2 * (X0 : ℝ)) := by
  classical
  unfold Rpos
  constructor
  · apply Finset.sum_nonneg
    intro m hm
    rw [Finset.mem_Icc] at hm
    split_ifs
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hpos : 0 < (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
      positivity
    · rfl
  · set M := (3 * X + 1) / 2
    by_cases hM : M ≤ X0
    · have hzero : (∑ m ∈ Finset.Icc 2 M,
          if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hnot : ¬ (A m ∧ m % 3 = 2) := fun ⟨hAm, _⟩ => by
          have := hsupp m hAm; omega
        simp [hnot]
      rw [hzero]
      positivity
    · push_neg at hM
      -- Restrict sum to Icc (X0 + 1) M and dominate by telescoping sum (1/2)(1/(m-1) - 1/m)
      have hsub :
          (∑ m ∈ Finset.Icc 2 M,
            if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0) =
          (∑ m ∈ Finset.Icc (X0 + 1) M,
            if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0) := by
        symm
        apply Finset.sum_subset
        · intro m hm
          rw [Finset.mem_Icc] at hm ⊢
          omega
        · intro m hm hnot
          rw [Finset.mem_Icc] at hm hnot
          have hnotA : ¬ (A m ∧ m % 3 = 2) := fun ⟨hAm, _⟩ => by
            have := hsupp m hAm; omega
          simp [hnotA]
      rw [hsub]
      have hdom :
          (∑ m ∈ Finset.Icc (X0 + 1) M,
            if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0) ≤
          ∑ m ∈ Finset.Icc (X0 + 1) M,
            (1 / 2 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm2 : 2 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
          have : 0 < m - 1 := by omega
          exact_mod_cast this
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hstep : (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) ≤
            (1 / 2 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
          rw [hm1_cast]
          have h1 : 0 < (m : ℝ) - 1 := by linarith
          have h2 : 0 < 2 * (m : ℝ) - 1 := by linarith
          have hdiff : (1 / 2 : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))
              = 1 / (2 * (m : ℝ) * ((m : ℝ) - 1)) := by
            field_simp
            ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        split_ifs
        · exact hstep
        · have hnonneg : 0 ≤ (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            have : 0 < (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
            positivity
          linarith
      -- Evaluate telescoping sum by induction on k = M - X0
      have htele : ∀ k : ℕ, 1 ≤ X0 →
          (∑ m ∈ Finset.Icc (X0 + 1) (X0 + k),
            (1 / 2 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
          (1 / 2 : ℝ) * (1 / (X0 : ℝ) - 1 / ((X0 + k : ℕ) : ℝ)) := by
        intro k
        induction k with
        | zero =>
          intro _
          have hempty : Finset.Icc (X0 + 1) (X0 + 0) = ∅ := by simp
          simp [hempty]
        | succ k ih =>
          intro hX0'
          have hsplit : Finset.Icc (X0 + 1) (X0 + (k + 1)) =
              insert (X0 + k + 1) (Finset.Icc (X0 + 1) (X0 + k)) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hX0']
          have hsub1 : X0 + k + 1 - 1 = X0 + k := by omega
          rw [hsub1]
          have hcast : ((X0 + (k + 1) : ℕ) : ℝ) = ((X0 + k + 1 : ℕ) : ℝ) := by
            congr 1; omega
          rw [hcast]
          ring
      have hM_eq : M = X0 + (M - X0) := by omega
      have htele_M := htele (M - X0) hX0
      rw [← hM_eq] at htele_M
      have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      calc
        (∑ m ∈ Finset.Icc (X0 + 1) M,
            if A m ∧ m % 3 = 2 then (1 : ℝ) / ((m : ℝ) * (2 * (m : ℝ) - 1)) else 0)
          ≤ (1 / 2 : ℝ) * (1 / (X0 : ℝ) - 1 / (M : ℝ)) := by linarith [hdom, htele_M]
        _ ≤ 1 / (2 * (X0 : ℝ)) := by
          have : (1 / 2 : ℝ) * (1 / (X0 : ℝ)) = 1 / (2 * (X0 : ℝ)) := by ring
          linarith

/-- Uniform O(1) Mod-3 Harmonic Discrepancy Bound for EVERY S_+-invariant set A
    and EVERY X ≥ 1: -3/2 ≤ H(A_2, X) - (1/3) H(A, X) ≤ 1/3. -/
theorem mod3_harmonic_discrepancy_bound
    (A : ℕ → Prop) (hA : IsSInvariant A) (X : ℕ) (hX : 1 ≤ X) :
    -(3 / 2 : ℝ) ≤ H (fun m => A m ∧ m % 3 = 2) X - (1 / 3 : ℝ) * H A X ∧
    H (fun m => A m ∧ m % 3 = 2) X - (1 / 3 : ℝ) * H A X ≤ 1 / 3 := by
  have hcons := mod3_harmonic_conservation A hA X
  have hw1_nonneg : 0 ≤ Hwin A (X / 2) X := Hwin_nonneg A (X / 2) X
  have hw2_nonneg : 0 ≤ Hwin (fun m => A m ∧ m % 3 = 2) X ((3 * X + 1) / 2) :=
    Hwin_nonneg _ _ _
  have hw1_le : Hwin A (X / 2) X ≤ 1 := by
    have h := Hwin_le_ratio A (X / 2) X (by omega)
    have hnum : ((X - X / 2 : ℕ) : ℝ) ≤ ((X / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show X - X / 2 ≤ X / 2 + 1 by omega)
    have hden : (0 : ℝ) < ((X / 2 + 1 : ℕ) : ℝ) := by positivity
    have h1 : ((X - X / 2 : ℕ) : ℝ) / ((X / 2 + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum
    linarith
  have hw2_le : Hwin (fun m => A m ∧ m % 3 = 2) X ((3 * X + 1) / 2) ≤ 1 := by
    have h := Hwin_le_ratio (fun m => A m ∧ m % 3 = 2) X ((3 * X + 1) / 2) (by omega)
    have hnum : (((3 * X + 1) / 2 - X : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (3 * X + 1) / 2 - X ≤ X + 1 by omega)
    have hden : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
    have h1 : (((3 * X + 1) / 2 - X : ℕ) : ℝ) / ((X + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum
    linarith
  -- Apply positivity_breaking_residual_bound with X0 = 1 on (fun m => A m ∧ 1 < m)
  have hR_eq : Rpos A X = Rpos (fun m => A m ∧ 1 < m) X := by
    classical
    unfold Rpos
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have h1m : 1 < m := by omega
    simp [h1m]
  have hR := positivity_breaking_residual_bound (fun m => A m ∧ 1 < m) 1 X (by omega)
    (fun _ h => h.2)
  rw [← hR_eq] at hR
  norm_num at hR
  constructor <;> linarith

/-- Exact Minimal-Exception Basin Identity:
    If E is S_+-invariant and a* is the minimum of E, then every predecessor of a*
    never drops below a* (so B(a*) = Pred_S(a*)). -/
theorem minimal_exception_basin_eq_pred
    (E : ℕ → Prop) (hE : IsSInvariant E) (a : ℕ)
    (ha_pos : 1 ≤ a) (haE : E a) (hmin : ∀ y, 1 ≤ y → E y → a ≤ y)
    (n : ℕ) (hn : 1 ≤ n) :
    (∃ t, S_plus^[t] n = a) ↔ (∃ t, S_plus^[t] n = a) ∧ (∀ s, a ≤ S_plus^[s] n) := by
  have hSpos : ∀ x, 1 ≤ x → 1 ≤ S_plus x := by
    intro x hx; unfold S_plus; split_ifs <;> omega
  have hIterPos : ∀ k x, 1 ≤ x → 1 ≤ S_plus^[k] x := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hSpos _ (ih x hx)
  have hIterInv : ∀ k x, 1 ≤ x → (E (S_plus^[k] x) ↔ E x) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', hE _ (hIterPos k x hx), ih x hx]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    intro s
    have hEn : E n := (hIterInv t n hn).mp (by rwa [ht])
    have hEs : E (S_plus^[s] n) := (hIterInv s n hn).mpr hEn
    exact hmin _ (hIterPos s n hn) hEs
  · exact And.left

/-- Positivity-Breaking Mod-16 Lock for 3n+1:
    Any local orbit minimum a > 1 under S_+ must satisfy a % 16 ∈ {7, 11, 15}. -/
theorem minimal_exception_mod16_lock (a : ℕ) (ha : 1 < a)
    (hmin : ∀ t : ℕ, a ≤ S_plus^[t] a) :
    a % 16 = 7 ∨ a % 16 = 11 ∨ a % 16 = 15 := by
  have h1 := hmin 1
  have h2 := hmin 2
  have h4 := hmin 4
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h1 h2 h4
  unfold S_plus at h1 h2 h4
  split_ifs at h1 h2 h4 <;> omega

/-- Positivity-Breaking Sign-Flip Lock for 3n-1:
    Any local orbit minimum a > 1 under S_- must satisfy a % 4 = 1. -/
theorem minimal_exception_3n_minus_1_mod4_lock (a : ℕ) (ha : 1 < a)
    (hmin : ∀ t : ℕ, a ≤ S_minus^[t] a) :
    a % 4 = 1 := by
  have h1 := hmin 1
  have h2 := hmin 2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h1 h2
  unfold S_minus at h1 h2
  split_ifs at h1 h2 <;> omega

/-- Dyadic prefix count |A ∩ [1, 2^{d+1})|. -/
noncomputable def prefixCard (A : ℕ → Prop) (d : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico 1 (2 ^ (d + 1))).filter A).card

/-- Dyadic shell count |A ∩ [2^d, 2^{d+1})|. -/
noncomputable def shellCard (A : ℕ → Prop) (d : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter A).card

/-- Dyadic shell density c_d(A) = |A ∩ [2^d, 2^{d+1})| / 2^d. -/
noncomputable def shellDensity (A : ℕ → Prop) (d : ℕ) : ℝ :=
  (shellCard A d : ℝ) / (2 ^ d : ℝ)

/-- 2n-invariance gives monotonicity of dyadic shell counts: shellCard A k ≤ shellCard A d for k ≤ d. -/
lemma shellCard_mono_of_twoInv (A : ℕ → Prop) (hA : IsTwoInvariant A) {k d : ℕ} (hkd : k ≤ d) :
    shellCard A k ≤ shellCard A d := by
  classical
  unfold shellCard
  have h2pow : ∀ j n, 1 ≤ n → (A (2 ^ j * n) ↔ A n) := by
    intro j
    induction j with
    | zero => intro n _; simp
    | succ j ih =>
      intro n hn
      have h1 : 2 ^ (j + 1) * n = 2 * (2 ^ j * n) := by ring
      have hpos : 1 ≤ 2 ^ j * n := Nat.mul_pos (Nat.two_pow_pos j) hn
      rw [h1, hA _ hpos, ih n hn]
  apply Finset.card_le_card_of_injOn (fun n => 2 ^ (d - k) * n)
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_setOf_eq, Finset.mem_Ico] at hn ⊢
    have hn1 : 1 ≤ n := lt_of_lt_of_le (Nat.two_pow_pos k) hn.1.1
    refine ⟨⟨?_, ?_⟩, (h2pow (d - k) n hn1).mpr hn.2⟩
    · calc 2 ^ d = 2 ^ (d - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
        _ ≤ 2 ^ (d - k) * n := Nat.mul_le_mul_left _ hn.1.1
    · calc 2 ^ (d - k) * n < 2 ^ (d - k) * 2 ^ (k + 1) :=
          Nat.mul_lt_mul_of_pos_left hn.1.2 (Nat.two_pow_pos _)
        _ = 2 ^ (d + 1) := by rw [← pow_add]; congr 1; omega
  · intro n1 _ n2 _ hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (d - k)) hEq

/-- Prefix count equals sum of dyadic shell counts. -/
lemma prefixCard_eq_sum_shellCard (A : ℕ → Prop) (d : ℕ) :
    prefixCard A d = ∑ k ∈ Finset.range (d + 1), shellCard A k := by
  classical
  induction d with
  | zero =>
    unfold prefixCard shellCard
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold prefixCard shellCard
    have hdisj : Disjoint ((Finset.Ico 1 (2 ^ (d + 1))).filter A)
        ((Finset.Ico (2 ^ (d + 1)) (2 ^ (d + 1 + 1))).filter A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      omega
    have hunion : ((Finset.Ico 1 (2 ^ (d + 1))).filter A) ∪
        ((Finset.Ico (2 ^ (d + 1)) (2 ^ (d + 1 + 1))).filter A) =
        ((Finset.Ico 1 (2 ^ (d + 1 + 1))).filter A) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have hpow : 1 ≤ 2 ^ (d + 1) := Nat.two_pow_pos _
      have hpow2 : 2 ^ (d + 1) ≤ 2 ^ (d + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      constructor
      · rintro (⟨⟨h1, h2⟩, hA⟩ | ⟨⟨h1, h2⟩, hA⟩) <;> exact ⟨⟨by omega, by omega⟩, hA⟩
      · rintro ⟨⟨h1, h2⟩, hA⟩
        by_cases hx : x < 2 ^ (d + 1)
        · left; exact ⟨⟨h1, hx⟩, hA⟩
        · right; exact ⟨⟨by omega, h2⟩, hA⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Prefix transfer bound for 2n-invariant sets:
    |A ∩ [1, 2^{d+1})| / 2^{d+1} ≤ 2^{-U} + (U / 2) * c_d(A) for all 1 ≤ U ≤ d. -/
theorem two_inv_prefix_bound
    (A : ℕ → Prop) (hA : IsTwoInvariant A) (d U : ℕ) (hU1 : 1 ≤ U) (hUd : U ≤ d) :
    (prefixCard A d : ℝ) / (2 ^ (d + 1) : ℝ) ≤
      1 / (2 ^ U : ℝ) + ((U : ℝ) / 2) * shellDensity A d := by
  classical
  have hsum := prefixCard_eq_sum_shellCard A d
  -- Split range (d + 1) into range (d + 1 - U) and Ico (d + 1 - U) (d + 1)
  have hsplit : (∑ k ∈ Finset.range (d + 1), shellCard A k) =
      (∑ k ∈ Finset.range (d + 1 - U), shellCard A k) +
      (∑ k ∈ Finset.Ico (d + 1 - U) (d + 1), shellCard A k) := by
    have hdisj : Disjoint (Finset.range (d + 1 - U)) (Finset.Ico (d + 1 - U) (d + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    have hunion : Finset.range (d + 1 - U) ∪ Finset.Ico (d + 1 - U) (d + 1) =
        Finset.range (d + 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  -- Bound low shells: ∑_{k < d+1-U} shellCard A k ≤ 2^{d+1-U}
  have hlow : (∑ k ∈ Finset.range (d + 1 - U), shellCard A k) ≤ 2 ^ (d + 1 - U) := by
    have h1 : ∀ k, shellCard A k ≤ 2 ^ k := by
      intro k
      unfold shellCard
      calc ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter A).card
          ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
        _ = 2 ^ (k + 1) - 2 ^ k := Nat.card_Ico _ _
        _ = 2 ^ k := by rw [pow_succ]; omega
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    exact le_trans (Finset.sum_le_sum (fun k _ => h1 k)) (hgeom (d + 1 - U))
  -- Bound top U shells: each ≤ shellCard A d
  have hhigh : (∑ k ∈ Finset.Ico (d + 1 - U) (d + 1), shellCard A k) ≤ U * shellCard A d := by
    calc (∑ k ∈ Finset.Ico (d + 1 - U) (d + 1), shellCard A k)
        ≤ ∑ _k ∈ Finset.Ico (d + 1 - U) (d + 1), shellCard A d := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ico] at hk
          exact shellCard_mono_of_twoInv A hA (by omega)
      _ = (Finset.Ico (d + 1 - U) (d + 1)).card * shellCard A d := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = U * shellCard A d := by
          rw [Nat.card_Ico]
          congr 1; omega
  have htot : prefixCard A d ≤ 2 ^ (d + 1 - U) + U * shellCard A d := by
    rw [hsum, hsplit]; omega
  have htotR : (prefixCard A d : ℝ) ≤ (2 ^ (d + 1 - U) : ℝ) + (U : ℝ) * (shellCard A d : ℝ) := by
    exact_mod_cast htot
  have hpow_pos : (0 : ℝ) < (2 ^ (d + 1) : ℝ) := by positivity
  have hpow_split : (2 ^ (d + 1) : ℝ) = (2 ^ U : ℝ) * (2 ^ (d + 1 - U) : ℝ) := by
    rw [← pow_add]; congr 1; omega
  have hpow_d : (2 ^ (d + 1) : ℝ) = 2 * (2 ^ d : ℝ) := by
    rw [pow_succ]; ring
  unfold shellDensity
  rw [div_le_iff₀ hpow_pos]
  calc (prefixCard A d : ℝ)
      ≤ (2 ^ (d + 1 - U) : ℝ) + (U : ℝ) * (shellCard A d : ℝ) := htotR
    _ = (1 / (2 ^ U : ℝ) + ((U : ℝ) / 2) * ((shellCard A d : ℝ) / (2 ^ d : ℝ))) *
          (2 ^ (d + 1) : ℝ) := by
        have h2U : (2 ^ U : ℝ) ≠ 0 := by positivity
        have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
        rw [add_mul]
        congr 1
        · rw [hpow_split]; field_simp
        · rw [hpow_d]; field_simp

/-- 2x-Sharpened Markov-Prefix Log-to-Natural Transfer for 2n-invariant sets:
    For any 1 ≤ U < D, there exists d ∈ [U, D) such that
      |A ∩ [1, 2^{d+1})| / 2^{d+1} ≤ 2^{-U} + (U / (D - U)) * H(A, 2^D - 1).
    Since H(A, 2^D - 1) = D * ln(2) * δ_{log, D}(A), the second term is
    (D / (D - U)) * U * ln(2) * δ_{log, D}(A), halving Wave 6's constant 2*U*ln(2). -/
theorem two_inv_markov_prefix_transfer_sharp
    (A : ℕ → Prop) (hA : IsTwoInvariant A) (D U : ℕ) (hU1 : 1 ≤ U) (hUD : U < D) :
    ∃ d ∈ Finset.Ico U D,
      (prefixCard A d : ℝ) / (2 ^ (d + 1) : ℝ) ≤
        1 / (2 ^ U : ℝ) + ((U : ℝ) / ((D - U : ℕ) : ℝ)) * H A (2 ^ D - 1) := by
  classical
  -- Step 1: On each shell d, (1/2) * shellDensity A d ≤ harmonic sum on Ico (2^d) (2^{d+1})
  have hshell_harm : ∀ d : ℕ,
      (1 / 2 : ℝ) * shellDensity A d ≤
        ∑ n ∈ Finset.Ico (2 ^ d) (2 ^ (d + 1)), if A n then (1 : ℝ) / (n : ℝ) else 0 := by
    intro d
    unfold shellDensity shellCard
    rw [← Finset.sum_filter]
    calc (1 / 2 : ℝ) * ((((Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter A).card : ℝ) / (2 ^ d : ℝ))
        = (((Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter A).card : ℝ) *
            ((1 : ℝ) / (2 ^ (d + 1) : ℝ)) := by
          rw [pow_succ]; ring
      _ = ∑ _n ∈ (Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter A, (1 : ℝ) / (2 ^ (d + 1) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter A, (1 : ℝ) / (n : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos d) hn.1.1
            exact_mod_cast this
          have hle : (n : ℝ) ≤ (2 ^ (d + 1) : ℝ) := by exact_mod_cast le_of_lt hn.1.2
          exact one_div_le_one_div_of_le hn_pos hle
  -- Step 2: Sum over d ∈ Ico U D and bound by H A (2^D - 1)
  have hsum_shells :
      (∑ d ∈ Finset.Ico U D, shellDensity A d) ≤ 2 * H A (2 ^ D - 1) := by
    have h1 : (1 / 2 : ℝ) * (∑ d ∈ Finset.Ico U D, shellDensity A d) ≤
        ∑ d ∈ Finset.Ico U D,
          ∑ n ∈ Finset.Ico (2 ^ d) (2 ^ (d + 1)), if A n then (1 : ℝ) / (n : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => hshell_harm d)
    have hbi :
        (∑ d ∈ Finset.Ico U D,
          ∑ n ∈ Finset.Ico (2 ^ d) (2 ^ (d + 1)), if A n then (1 : ℝ) / (n : ℝ) else 0) ≤
        H A (2 ^ D - 1) := by
      unfold H
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico U D) : Set ℕ)
          (fun d => Finset.Ico (2 ^ d) (2 ^ (d + 1))) := by
        intro d1 _ d2 _ hne
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_Ico] at hn1 hn2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (d1 + 1) ≤ 2 ^ d2 := Nat.pow_le_pow_right (by omega) hlt
          omega
        · have : 2 ^ (d2 + 1) ≤ 2 ^ d1 := Nat.pow_le_pow_right (by omega) hgt
          omega
      rw [← Finset.sum_biUnion hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [Finset.mem_biUnion] at hn
        obtain ⟨d, hd, hnd⟩ := hn
        rw [Finset.mem_Ico] at hd hnd
        rw [Finset.mem_Icc]
        have h1n : 1 ≤ 2 ^ d := Nat.two_pow_pos d
        have h2n : 2 ^ (d + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hd.2
        omega
      · intro n _ _
        split_ifs
        · positivity
        · rfl
    linarith
  -- Step 3: Pigeonhole (Markov) on Finset.Ico U D
  have hne : (Finset.Ico U D).Nonempty := ⟨U, Finset.mem_Ico.mpr ⟨le_refl _, hUD⟩⟩
  obtain ⟨d, hd, hdmin⟩ := Finset.exists_min_image (Finset.Ico U D) (shellDensity A) hne
  have hcard : (Finset.Ico U D).card = D - U := Nat.card_Ico U D
  have hDU_pos : (0 : ℝ) < ((D - U : ℕ) : ℝ) := by
    have : 0 < D - U := by omega
    exact_mod_cast this
  have hmin_bound : ((D - U : ℕ) : ℝ) * shellDensity A d ≤ 2 * H A (2 ^ D - 1) := by
    calc ((D - U : ℕ) : ℝ) * shellDensity A d
        = ∑ _k ∈ Finset.Ico U D, shellDensity A d := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico U D, shellDensity A k := Finset.sum_le_sum (fun k hk => hdmin k hk)
      _ ≤ 2 * H A (2 ^ D - 1) := hsum_shells
  have hcd_le : shellDensity A d ≤ (2 * H A (2 ^ D - 1)) / ((D - U : ℕ) : ℝ) :=
    (le_div_iff₀ hDU_pos).mpr (by linarith)
  have hUd : U ≤ d := (Finset.mem_Ico.mp hd).1
  have hpref := two_inv_prefix_bound A hA d U hU1 hUd
  refine ⟨d, hd, ?_⟩
  have hU_nonneg : (0 : ℝ) ≤ (U : ℝ) / 2 := by positivity
  calc (prefixCard A d : ℝ) / (2 ^ (d + 1) : ℝ)
      ≤ 1 / (2 ^ U : ℝ) + ((U : ℝ) / 2) * shellDensity A d := hpref
    _ ≤ 1 / (2 ^ U : ℝ) + ((U : ℝ) / 2) * ((2 * H A (2 ^ D - 1)) / ((D - U : ℕ) : ℝ)) := by
        gcongr
    _ = 1 / (2 ^ U : ℝ) + ((U : ℝ) / ((D - U : ℕ) : ℝ)) * H A (2 ^ D - 1) := by
        ring

/-- Unconditional Elementary Mod-8 Lock (Wave 6 Circle-Rotation Corollary):
    2^N = 3^u + 1 with N ≥ 1, u ≥ 1 implies N = 2 ∧ u = 1. -/
theorem circle_rotation_mod8_lock (N u : ℕ) (hN : 1 ≤ N) (hu : 1 ≤ u)
    (heq : 2 ^ N = 3 ^ u + 1) : N = 2 ∧ u = 1 := by
  have h3mod8 : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rcases ih with h1 | h3
      · right; rw [pow_succ]; omega
      · left; rw [pow_succ]; omega
  by_cases hN3 : 3 ≤ N
  · have h2mod8 : 2 ^ N % 8 = 0 := by
      have : 2 ^ N = 8 * 2 ^ (N - 3) := by
        calc 2 ^ N = 2 ^ (3 + (N - 3)) := by congr 1; omega
          _ = 2 ^ 3 * 2 ^ (N - 3) := pow_add 2 3 (N - 3)
          _ = 8 * 2 ^ (N - 3) := by norm_num
      omega
    rcases h3mod8 u with h1 | h3 <;> omega
  · have hN_cases : N = 1 ∨ N = 2 := by omega
    rcases hN_cases with rfl | rfl
    · have : 3 ^ u ≥ 3 := by
        calc 3 ^ u ≥ 3 ^ 1 := Nat.pow_le_pow_right (by omega) hu
          _ = 3 := by norm_num
      omega
    · refine ⟨rfl, ?_⟩
      by_cases hu2 : 2 ≤ u
      · have : 3 ^ u ≥ 9 := by
          calc 3 ^ u ≥ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hu2
            _ = 9 := by norm_num
        omega
      · omega

#print axioms isTwoInvariant_of_isSInvariant
#print axioms exact_harmonic_transfer_S_inv
#print axioms mod3_harmonic_conservation
#print axioms positivity_breaking_residual_bound
#print axioms mod3_harmonic_discrepancy_bound
#print axioms minimal_exception_basin_eq_pred
#print axioms minimal_exception_mod16_lock
#print axioms minimal_exception_3n_minus_1_mod4_lock
#print axioms two_inv_markov_prefix_transfer_sharp
-- Plus circle_rotation_mod8_lock audited separately if needed; 9 main theorems audited above.

end CollatzWave7Exp3
