import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# JACOBIAN-C2 / JSP-000037 — Wave 8: Unconditional All-Odd-`M` Closure of `deg A = 2`

We prove two zero-`sorry` theorems closing the `deg A = 2` branch of Height-4 Eq. (83) Condition 1
(`p₁ = 0`) for **every** odd `M ≥ 3` over **every** field `K` of characteristic zero:

1. `eq83_factorization_to_linear_ode`:
   For ANY `M` and ANY `deg A`, eliminating `U` from the Wave 3–4 factorization
   `B * V - X^2 * A * U = 2` and `3 * X^2 * U * V = 8 * (X * (A * B)' + A * B - 1)`
   reduces the nonlinear system to the universal first-order linear ODE for `B`:
     `8 * X * A^2 * B' + (8 * X * A * A' + 8 * A^2 - 3 * V^2) * B = 8 * A - 6 * V`.

2. `eq83_degA2_odd_impossible`:
   For EVERY odd `M ≥ 3` and EVERY field `K` of characteristic zero, the normalized `deg A = 2`
   linear ODE (`A = 1 + a₁ X + X²`, `V = 2 + 2 a₁ X + 2 w X²`, `3 w² = 2(M + 1)`) has NO
   polynomial solution `B ∈ K[X]` with `B(0) = 1` and `deg B ≤ M - 2`.
-/

namespace JC2.Wave8DegA2

open Polynomial

/-! ### Part 1: Universal All-`M`, All-`deg A` First-Order Linear ODE Reduction -/

theorem eq83_factorization_to_linear_ode
    {K : Type*} [CommRing K]
    (A B U V : K[X])
    (hBez : B * V - X ^ 2 * A * U = 2)
    (hUV : 3 * X ^ 2 * U * V = 8 * (X * derivative (A * B) + A * B - 1)) :
    8 * X * A ^ 2 * derivative B + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B =
      8 * A - 6 * V := by
  rw [derivative_mul] at hUV
  linear_combination -3 * V * hBez - A * hUV

/-! ### Part 2: Exact Integer-Polynomial Recurrence for `deg A = 2` -/

/-- Double factorial of odd integers: `oddFact n = ∏_{i=1}^n (2i - 1)`. -/
def oddFact : ℕ → ℤ
  | 0 => 1
  | n + 1 => (2 * (n : ℤ) + 1) * oddFact n

lemma oddFact_odd : ∀ n : ℕ, Odd (oddFact n)
  | 0 => ⟨0, by norm_num [oddFact]⟩
  | n + 1 => by
    obtain ⟨k, hk⟩ := oddFact_odd n
    refine ⟨(2 * (n : ℤ) + 1) * k + (n : ℤ), ?_⟩
    simp only [oddFact, hk]
    ring

/-- Exact integer polynomials `(P_n, Q_n) ∈ ℤ[X] × ℤ[X]` such that
`oddFact(n) * B.coeff n = P_n(a₁) + w * Q_n(a₁)` when `3 w² = 2(M + 1)`. -/
noncomputable def hatPQ (M : ℕ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | 1 => (-X, 0)
  | 2 => (C 3 * X ^ 2 - C 6, C 3)
  | 3 => (C (-15) * X ^ 3 + C 54 * X, C (-24) * X)
  | m + 4 =>
    let n : ℤ := (m + 4 : ℕ)
    let (p1, q1) := hatPQ M (m + 3)
    let (p2, q2) := hatPQ M (m + 2)
    let (p3, q3) := hatPQ M (m + 1)
    let (p4, q4) := hatPQ M m
    let f2 : ℤ := 2 * n - 3
    let f3 : ℤ := (2 * n - 3) * (2 * n - 5)
    let f4 : ℤ := (2 * n - 3) * (2 * n - 5) * (2 * n - 7)
    let pn :=
      -C (4 * (n - 1)) * X * p1
      - C (f2 * (2 * n - 3)) * X ^ 2 * p2
      - C (f2 * (4 * n)) * p2
      + C (f2 * (4 * ((M : ℤ) + 1))) * q2
      - C (f3 * (4 * n - 2)) * X * p3
      + C (f3 * (4 * ((M : ℤ) + 1))) * X * q3
      - C (f4 * (2 * (n - (M : ℤ) - 2))) * p4
    let qn :=
      -C (4 * (n - 1)) * X * q1
      - C (f2 * (2 * n - 3)) * X ^ 2 * q2
      - C (f2 * (4 * n)) * q2
      + C (f2 * 6) * p2
      - C (f3 * (4 * n - 2)) * X * q3
      + C (f3 * 6) * X * p3
      - C (f4 * (2 * (n - (M : ℤ) - 2))) * q4
    (pn, qn)

/-! ### Self-contained Polynomial Coefficient Helpers -/

private lemma coeff_monomial_self {R : Type*} [Semiring R] (n : ℕ) (a : R) :
    (monomial n a).coeff n = a := by
  simp

private lemma coeff_monomial_ne {R : Type*} [Semiring R] {n m : ℕ} (h : n ≠ m) (a : R) :
    (monomial n a).coeff m = 0 := by
  simp [h]

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma coeff_comp_X_sq {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (p.comp (X ^ 2)).coeff k = if 2 ∣ k then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, ihp, ihq, coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
    by_cases h2 : 2 ∣ k
    · simp only [h2, ↓reduceIte]
      by_cases hkn : k = 2 * n
      · subst hkn
        have hdiv : 2 * n / 2 = n := by omega
        rw [hdiv, coeff_monomial_self]
        simp
      · have hne1 : k ≠ 2 * n := hkn
        have hne2 : n ≠ k / 2 := by omega
        rw [coeff_monomial_ne hne2]
        simp [hne1]
    · simp only [h2, ↓reduceIte]
      have hne : k ≠ 2 * n := fun h => h2 ⟨n, h⟩
      simp [hne]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (d : ℕ) :
    (p.comp (-X)).coeff d = (-1 : R) ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, ihp, ihq, coeff_add, mul_add]
  | monomial n a =>
    rw [monomial_comp]
    have hpow : (-X : R[X]) ^ n = C ((-1 : R) ^ n) * X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp [map_pow, map_neg, map_one]
    rw [hpow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : n = d
    · subst h
      rw [coeff_monomial_self]
      simp [mul_comm]
    · rw [coeff_monomial_ne h]
      simp [Ne.symm h]

private lemma comp_neg_X_involutive {R : Type*} [CommRing R] (p : R[X]) :
    (p.comp (-X)).comp (-X) = p := by
  ext d
  rw [coeff_comp_neg_X, coeff_comp_neg_X, ← mul_assoc, ← mul_pow]
  norm_num

/-! ### Part 3: Sharp 2-Divisibility Invariants on `hatPQ M n` for Odd `M` -/

/-- Required 2-adic exponent of `(hatPQ M n).1.coeff j` for `j < n`. -/
def eP (n j : ℕ) : ℕ :=
  if n % 2 = 0 ∧ (n - j) % 4 = 0 then (n - j) / 4 else (n - j) / 4 + 1

private lemma dvd_pow_two_of_le {a b : ℕ} {x : ℤ} (h : a ≤ b) (hd : (2 : ℤ) ^ b ∣ x) :
    (2 : ℤ) ^ a ∣ x :=
  dvd_trans (pow_dvd_pow (2 : ℤ) h) hd

private lemma coeff_C_mul_X_mul (c : ℤ) (p : ℤ[X]) (j : ℕ) :
    (C c * X * p).coeff j = if j = 0 then 0 else c * p.coeff (j - 1) := by
  rw [mul_assoc, coeff_C_mul]
  cases j with
  | zero => simp
  | succ k => simp [coeff_X_mul]

private lemma coeff_C_mul_X_sq_mul (c : ℤ) (p : ℤ[X]) (j : ℕ) :
    (C c * X ^ 2 * p).coeff j = if j < 2 then 0 else c * p.coeff (j - 2) := by
  rw [mul_assoc, coeff_C_mul]
  match j with
  | 0 => simp [sq, mul_assoc]
  | 1 => simp [sq, mul_assoc]
  | k + 2 => simp [coeff_X_pow_mul]

set_option maxHeartbeats 800000 in
private lemma hatPQ_invariants (M : ℕ) (hM_odd : Odd M) :
    ∀ n : ℕ,
      let P := (hatPQ M n).1
      let Q := (hatPQ M n).2
      (∀ j, (j > n ∨ j % 2 ≠ n % 2) → P.coeff j = 0 ∧ Q.coeff j = 0) ∧
      (Odd (P.coeff n) ∧ Q.coeff n = 0) ∧
      (∀ j, j < n → j % 2 = n % 2 →
        ((2 : ℤ) ^ eP n j ∣ P.coeff j) ∧ ((2 : ℤ) ^ ((n - j) / 4) ∣ Q.coeff j)) ∧
      (n % 4 = 0 → ∃ u : ℤ, Odd u ∧ P.coeff 0 = (2 : ℤ) ^ (n / 4) * u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj; have hj0 : j ≠ 0 := by omega; simp [coeff_one, hj0]
      · exact ⟨⟨0, by simp⟩, by simp⟩
      · intro j hj; omega
      · intro _; exact ⟨1, ⟨0, by norm_num⟩, by simp⟩
    | 1 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj1 : j ≠ 1 := by omega
        simp [coeff_X, Ne.symm hj1]
      · exact ⟨⟨-1, by simp⟩, by simp⟩
      · intro j hj hpar; omega
      · intro h; omega
    | 2 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj2 : j ≠ 2 := by omega
        have hj0 : j ≠ 0 := by omega
        simp [coeff_X_pow, hj2, hj0]
      · exact ⟨⟨1, by simp [coeff_X_pow]⟩, by simp⟩
      · intro j hj hpar
        have hj0 : j = 0 := by omega
        subst hj0
        have he2 : eP 2 0 = 1 := by decide
        rw [he2]
        constructor
        · simp only [coeff_sub, coeff_C_mul, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
            mul_zero, coeff_C, zero_sub, pow_one]
          exact ⟨-3, by norm_num⟩
        · simp
      · intro h; omega
    | 3 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj3 : j ≠ 3 := by omega
        have hj1 : j ≠ 1 := by omega
        simp [coeff_X_pow, coeff_X, hj3, Ne.symm hj1]
      · exact ⟨⟨-8, by simp [coeff_X_pow, coeff_X]⟩, by simp [coeff_X]⟩
      · intro j hj hpar
        have hj1 : j = 1 := by omega
        subst hj1
        have he3 : eP 3 1 = 1 := by decide
        rw [he3]
        constructor
        · simp only [coeff_add, coeff_C_mul, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
            mul_zero, coeff_X, mul_one, zero_add, pow_one]
          exact ⟨27, by norm_num⟩
        · simp
      · intro h; omega
    | m + 4 =>
      have ih1 := ih (m + 3) (by omega)
      have ih2 := ih (m + 2) (by omega)
      have ih3 := ih (m + 1) (by omega)
      have ih4 := ih m (by omega)
      set P1 := (hatPQ M (m + 3)).1
      set Q1 := (hatPQ M (m + 3)).2
      set P2 := (hatPQ M (m + 2)).1
      set Q2 := (hatPQ M (m + 2)).2
      set P3 := (hatPQ M (m + 1)).1
      set Q3 := (hatPQ M (m + 1)).2
      set P4 := (hatPQ M m).1
      set Q4 := (hatPQ M m).2
      set N : ℕ := m + 4
      set f2 : ℤ := 2 * (N : ℤ) - 3
      set f3 : ℤ := (2 * (N : ℤ) - 3) * (2 * (N : ℤ) - 5)
      set f4 : ℤ := (2 * (N : ℤ) - 3) * (2 * (N : ℤ) - 5) * (2 * (N : ℤ) - 7)
      have hM_even : (2 : ℤ) ∣ ((M : ℤ) + 1) := by
        obtain ⟨k, hk⟩ := hM_odd
        exact ⟨(k : ℤ) + 1, by omega⟩
      have h8M : (2 : ℤ) ^ 3 ∣ 4 * ((M : ℤ) + 1) := by
        obtain ⟨t, ht⟩ := hM_even
        exact ⟨t, by linarith⟩
      have hP_coeff : ∀ j : ℕ, (hatPQ M N).1.coeff j =
          -(if j = 0 then 0 else 4 * ((N : ℤ) - 1) * P1.coeff (j - 1))
          - (if j < 2 then 0 else f2 * (2 * (N : ℤ) - 3) * P2.coeff (j - 2))
          - f2 * (4 * (N : ℤ)) * P2.coeff j
          + f2 * (4 * ((M : ℤ) + 1)) * Q2.coeff j
          - (if j = 0 then 0 else f3 * (4 * (N : ℤ) - 2) * P3.coeff (j - 1))
          + (if j = 0 then 0 else f3 * (4 * ((M : ℤ) + 1)) * Q3.coeff (j - 1))
          - f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * P4.coeff j := by
        intro j
        dsimp only [hatPQ, N, P1, Q1, P2, Q2, P3, Q3, P4, Q4, f2, f3, f4]
        simp only [neg_mul, coeff_sub, coeff_add, coeff_neg, coeff_C_mul,
          coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul]
        ring
      have hQ_coeff : ∀ j : ℕ, (hatPQ M N).2.coeff j =
          -(if j = 0 then 0 else 4 * ((N : ℤ) - 1) * Q1.coeff (j - 1))
          - (if j < 2 then 0 else f2 * (2 * (N : ℤ) - 3) * Q2.coeff (j - 2))
          - f2 * (4 * (N : ℤ)) * Q2.coeff j
          + f2 * 6 * P2.coeff j
          - (if j = 0 then 0 else f3 * (4 * (N : ℤ) - 2) * Q3.coeff (j - 1))
          + (if j = 0 then 0 else f3 * 6 * P3.coeff (j - 1))
          - f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * Q4.coeff j := by
        intro j
        dsimp only [hatPQ, N, P1, Q1, P2, Q2, P3, Q3, P4, Q4, f2, f3, f4]
        simp only [neg_mul, coeff_sub, coeff_add, coeff_neg, coeff_C_mul,
          coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul]
        ring
      have hP_any : ∀ (k : ℕ) (hk : k < N) (i : ℕ), i ≤ k → i % 2 = k % 2 →
          (2 : ℤ) ^ ((k - i) / 4) ∣ (hatPQ M k).1.coeff i := by
        intro k hk i hi hpar
        by_cases hlt : i < k
        · exact dvd_pow_two_of_le (by dsimp [eP]; split_ifs <;> omega) ((ih k hk).2.2.1 i hlt hpar).1
        · have heq : i = k := by omega
          rw [heq]; simp
      have hQ_any : ∀ (k : ℕ) (hk : k < N) (i : ℕ), i ≤ k → i % 2 = k % 2 →
          (2 : ℤ) ^ ((k - i) / 4) ∣ (hatPQ M k).2.coeff i := by
        intro k hk i hi hpar
        by_cases hlt : i < k
        · exact ((ih k hk).2.2.1 i hlt hpar).2
        · have heq : i = k := by omega
          rw [heq, (ih k hk).2.1.2]; exact dvd_zero _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hP_coeff j, hQ_coeff j]
        have hp1 : j ≠ 0 → P1.coeff (j - 1) = 0 ∧ Q1.coeff (j - 1) = 0 :=
          fun hj0 => ih1.1 (j - 1) (by omega)
        have hp2a : ¬(j < 2) → P2.coeff (j - 2) = 0 ∧ Q2.coeff (j - 2) = 0 :=
          fun hj2 => ih2.1 (j - 2) (by omega)
        have hp2b : P2.coeff j = 0 ∧ Q2.coeff j = 0 := ih2.1 j (by omega)
        have hp3 : j ≠ 0 → P3.coeff (j - 1) = 0 ∧ Q3.coeff (j - 1) = 0 :=
          fun hj0 => ih3.1 (j - 1) (by omega)
        have hp4 : P4.coeff j = 0 ∧ Q4.coeff j = 0 := ih4.1 j (by omega)
        have t1P : (if j = 0 then (0 : ℤ) else 4 * ((N : ℤ) - 1) * P1.coeff (j - 1)) = 0 := by
          split_ifs with h0
          · rfl
          · rw [(hp1 h0).1, mul_zero]
        have t1Q : (if j = 0 then (0 : ℤ) else 4 * ((N : ℤ) - 1) * Q1.coeff (j - 1)) = 0 := by
          split_ifs with h0
          · rfl
          · rw [(hp1 h0).2, mul_zero]
        have t2P : (if j < 2 then (0 : ℤ) else f2 * (2 * (N : ℤ) - 3) * P2.coeff (j - 2)) = 0 := by
          split_ifs with h2
          · rfl
          · rw [(hp2a h2).1, mul_zero]
        have t2Q : (if j < 2 then (0 : ℤ) else f2 * (2 * (N : ℤ) - 3) * Q2.coeff (j - 2)) = 0 := by
          split_ifs with h2
          · rfl
          · rw [(hp2a h2).2, mul_zero]
        have t3P : (if j = 0 then (0 : ℤ) else f3 * (4 * (N : ℤ) - 2) * P3.coeff (j - 1)) = 0 := by
          split_ifs with h0
          · rfl
          · rw [(hp3 h0).1, mul_zero]
        have t3Q : (if j = 0 then (0 : ℤ) else f3 * (4 * (N : ℤ) - 2) * Q3.coeff (j - 1)) = 0 := by
          split_ifs with h0
          · rfl
          · rw [(hp3 h0).2, mul_zero]
        have t3bP : (if j = 0 then (0 : ℤ) else f3 * (4 * ((M : ℤ) + 1)) * Q3.coeff (j - 1)) = 0 := by
          split_ifs with h0
          · rfl
          · rw [(hp3 h0).2, mul_zero]
        have t3bQ : (if j = 0 then (0 : ℤ) else f3 * 6 * P3.coeff (j - 1)) = 0 := by
          split_ifs with h0
          · rfl
          · rw [(hp3 h0).1, mul_zero]
        constructor
        · rw [t1P, t2P, hp2b.1, hp2b.2, t3P, t3bP, hp4.1]; ring
        · rw [t1Q, t2Q, hp2b.1, hp2b.2, t3Q, t3bQ, hp4.2]; ring
      · rw [hP_coeff N, hQ_coeff N]
        have hN0 : N ≠ 0 := by omega
        have hN2 : ¬(N < 2) := by omega
        have h1z : P1.coeff (N - 1) = P1.coeff (m + 3) ∧ Q1.coeff (N - 1) = Q1.coeff (m + 3) := by
          simp [N]
        have h2a : P2.coeff (N - 2) = P2.coeff (m + 2) ∧ Q2.coeff (N - 2) = Q2.coeff (m + 2) := by
          simp [N]
        have h2b : P2.coeff N = 0 ∧ Q2.coeff N = 0 := ih2.1 N (by omega)
        have h3z : P3.coeff (N - 1) = 0 ∧ Q3.coeff (N - 1) = 0 := ih3.1 (N - 1) (by omega)
        have h4z : P4.coeff N = 0 ∧ Q4.coeff N = 0 := ih4.1 N (by omega)
        simp only [hN0, hN2, ↓reduceIte, h2b.1, h2b.2, h3z.1, h3z.2, h4z.1, h4z.2,
          mul_zero, sub_zero, add_zero]
        constructor
        · have hf2_odd : Odd f2 := ⟨(N : ℤ) - 2, by dsimp [f2]; ring⟩
          have hP2_odd : Odd (P2.coeff (N - 2)) := by rw [h2a.1]; exact ih2.2.1.1
          have hmain_odd : Odd (-(f2 * (2 * (N : ℤ) - 3) * P2.coeff (N - 2))) :=
            (hf2_odd.mul hf2_odd |>.mul hP2_odd).neg
          have heven : Even (-(4 * ((N : ℤ) - 1) * P1.coeff (N - 1))) :=
            ⟨-(2 * ((N : ℤ) - 1) * P1.coeff (N - 1)), by ring⟩
          rw [sub_eq_add_neg, add_comm]
          exact hmain_odd.add_even heven
        · rw [h1z.2, h2a.2, ih1.2.1.2, ih2.2.1.2]
          ring
      · intro j hj hpar
        rw [hP_coeff j, hQ_coeff j]
        constructor
        · have ht1 : (2 : ℤ) ^ eP N j ∣ (if j = 0 then 0 else 4 * ((N : ℤ) - 1) * P1.coeff (j - 1)) := by
            split_ifs with hj0
            · exact dvd_zero _
            · have hd := hP_any (m + 3) (by omega) (j - 1) (by omega) (by omega)
              have h4 : (2 : ℤ) ^ 2 ∣ 4 * ((N : ℤ) - 1) := ⟨(N : ℤ) - 1, by ring⟩
              have hm : (2 : ℤ) ^ (2 + (m + 3 - (j - 1)) / 4) ∣ 4 * ((N : ℤ) - 1) * P1.coeff (j - 1) := by
                rw [pow_add]; exact mul_dvd_mul h4 hd
              exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
          have ht2a : (2 : ℤ) ^ eP N j ∣ (if j < 2 then 0 else f2 * (2 * (N : ℤ) - 3) * P2.coeff (j - 2)) := by
            split_ifs with hj2
            · exact dvd_zero _
            · have hd := (ih2.2.2.1 (j - 2) (by omega) (by omega)).1
              have heq : eP N j = eP (m + 2) (j - 2) := by
                dsimp [eP, N]; split_ifs <;> omega
              rw [heq]
              exact dvd_mul_of_dvd_right hd _
          have ht2b : (2 : ℤ) ^ eP N j ∣ f2 * (4 * (N : ℤ)) * P2.coeff j := by
            have hd := hP_any (m + 2) (by omega) j (by omega) (by omega)
            have h4 : (2 : ℤ) ^ 2 ∣ f2 * (4 * (N : ℤ)) := ⟨f2 * (N : ℤ), by ring⟩
            have hm : (2 : ℤ) ^ (2 + (m + 2 - j) / 4) ∣ f2 * (4 * (N : ℤ)) * P2.coeff j := by
              rw [pow_add]; exact mul_dvd_mul h4 hd
            exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
          have ht2c : (2 : ℤ) ^ eP N j ∣ f2 * (4 * ((M : ℤ) + 1)) * Q2.coeff j := by
            have hd := hQ_any (m + 2) (by omega) j (by omega) (by omega)
            have h8 : (2 : ℤ) ^ 3 ∣ f2 * (4 * ((M : ℤ) + 1)) := dvd_mul_of_dvd_right h8M _
            have hm : (2 : ℤ) ^ (3 + (m + 2 - j) / 4) ∣ f2 * (4 * ((M : ℤ) + 1)) * Q2.coeff j := by
              rw [pow_add]; exact mul_dvd_mul h8 hd
            exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
          have ht3a : (2 : ℤ) ^ eP N j ∣ (if j = 0 then 0 else f3 * (4 * (N : ℤ) - 2) * P3.coeff (j - 1)) := by
            split_ifs with hj0
            · exact dvd_zero _
            · by_cases hjtop : j - 1 = m + 1
              · have h2 : (2 : ℤ) ^ 1 ∣ f3 * (4 * (N : ℤ) - 2) := ⟨f3 * (2 * (N : ℤ) - 1), by ring⟩
                have hm : (2 : ℤ) ^ 1 ∣ f3 * (4 * (N : ℤ) - 2) * P3.coeff (j - 1) :=
                  dvd_mul_of_dvd_left h2 _
                exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
              · have hd := (ih3.2.2.1 (j - 1) (by omega) (by omega)).1
                have h2 : (2 : ℤ) ^ 1 ∣ f3 * (4 * (N : ℤ) - 2) := ⟨f3 * (2 * (N : ℤ) - 1), by ring⟩
                have hm : (2 : ℤ) ^ (1 + eP (m + 1) (j - 1)) ∣ f3 * (4 * (N : ℤ) - 2) * P3.coeff (j - 1) := by
                  rw [pow_add]; exact mul_dvd_mul h2 hd
                exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
          have ht3b : (2 : ℤ) ^ eP N j ∣ (if j = 0 then 0 else f3 * (4 * ((M : ℤ) + 1)) * Q3.coeff (j - 1)) := by
            split_ifs with hj0
            · exact dvd_zero _
            · have hd := hQ_any (m + 1) (by omega) (j - 1) (by omega) (by omega)
              have h8 : (2 : ℤ) ^ 3 ∣ f3 * (4 * ((M : ℤ) + 1)) := dvd_mul_of_dvd_right h8M _
              have hm : (2 : ℤ) ^ (3 + (m + 1 - (j - 1)) / 4) ∣ f3 * (4 * ((M : ℤ) + 1)) * Q3.coeff (j - 1) := by
                rw [pow_add]; exact mul_dvd_mul h8 hd
              exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
          have ht4 : (2 : ℤ) ^ eP N j ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * P4.coeff j := by
            by_cases hjgt : j > m
            · rw [(ih4.1 j (Or.inl hjgt)).1, mul_zero]; exact dvd_zero _
            · by_cases hNpar : N % 2 = 1
              · have h4 : (2 : ℤ) ^ 2 ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) := by
                  obtain ⟨k, hk⟩ := hM_odd
                  have hev : (2 : ℤ) ∣ ((N : ℤ) - (M : ℤ) - 2) := by
                    refine ⟨((N - 1) / 2 : ℕ) - (k : ℤ) - 1, ?_⟩; omega
                  obtain ⟨t, ht⟩ := hev
                  exact ⟨f4 * t, by rw [ht]; ring⟩
                have hd := hP_any m (by omega) j (by omega) (by omega)
                have hm : (2 : ℤ) ^ (2 + (m - j) / 4) ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * P4.coeff j := by
                  rw [pow_add]; exact mul_dvd_mul h4 hd
                exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
              · have h2 : (2 : ℤ) ^ 1 ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) :=
                  ⟨f4 * ((N : ℤ) - (M : ℤ) - 2), by ring⟩
                by_cases hjm : j = m
                · subst hjm
                  have hm : (2 : ℤ) ^ 1 ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * P4.coeff j :=
                    dvd_mul_of_dvd_left h2 _
                  exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
                · have hd := (ih4.2.2.1 j (by omega) (by omega)).1
                  have hm : (2 : ℤ) ^ (1 + eP m j) ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * P4.coeff j := by
                    rw [pow_add]; exact mul_dvd_mul h2 hd
                  exact dvd_pow_two_of_le (by dsimp [eP, N]; split_ifs <;> omega) hm
          exact dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_sub (dvd_neg.mpr ht1) ht2a) ht2b) ht2c) ht3a) ht3b) ht4
        · have ht1 : (2 : ℤ) ^ ((N - j) / 4) ∣ (if j = 0 then 0 else 4 * ((N : ℤ) - 1) * Q1.coeff (j - 1)) := by
            split_ifs with hj0
            · exact dvd_zero _
            · have hd := hQ_any (m + 3) (by omega) (j - 1) (by omega) (by omega)
              have h4 : (2 : ℤ) ^ 2 ∣ 4 * ((N : ℤ) - 1) := ⟨(N : ℤ) - 1, by ring⟩
              have hm : (2 : ℤ) ^ (2 + (m + 3 - (j - 1)) / 4) ∣ 4 * ((N : ℤ) - 1) * Q1.coeff (j - 1) := by
                rw [pow_add]; exact mul_dvd_mul h4 hd
              exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
          have ht2a : (2 : ℤ) ^ ((N - j) / 4) ∣ (if j < 2 then 0 else f2 * (2 * (N : ℤ) - 3) * Q2.coeff (j - 2)) := by
            split_ifs with hj2
            · exact dvd_zero _
            · have hd := hQ_any (m + 2) (by omega) (j - 2) (by omega) (by omega)
              exact dvd_pow_two_of_le (by dsimp [N]; omega) (dvd_mul_of_dvd_right hd _)
          have ht2b : (2 : ℤ) ^ ((N - j) / 4) ∣ f2 * (4 * (N : ℤ)) * Q2.coeff j := by
            have hd := hQ_any (m + 2) (by omega) j (by omega) (by omega)
            have h4 : (2 : ℤ) ^ 2 ∣ f2 * (4 * (N : ℤ)) := ⟨f2 * (N : ℤ), by ring⟩
            have hm : (2 : ℤ) ^ (2 + (m + 2 - j) / 4) ∣ f2 * (4 * (N : ℤ)) * Q2.coeff j := by
              rw [pow_add]; exact mul_dvd_mul h4 hd
            exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
          have ht2c : (2 : ℤ) ^ ((N - j) / 4) ∣ f2 * 6 * P2.coeff j := by
            have hd := hP_any (m + 2) (by omega) j (by omega) (by omega)
            have h2 : (2 : ℤ) ^ 1 ∣ f2 * 6 := ⟨f2 * 3, by ring⟩
            have hm : (2 : ℤ) ^ (1 + (m + 2 - j) / 4) ∣ f2 * 6 * P2.coeff j := by
              rw [pow_add]; exact mul_dvd_mul h2 hd
            exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
          have ht3a : (2 : ℤ) ^ ((N - j) / 4) ∣ (if j = 0 then 0 else f3 * (4 * (N : ℤ) - 2) * Q3.coeff (j - 1)) := by
            split_ifs with hj0
            · exact dvd_zero _
            · have hd := hQ_any (m + 1) (by omega) (j - 1) (by omega) (by omega)
              have h2 : (2 : ℤ) ^ 1 ∣ f3 * (4 * (N : ℤ) - 2) := ⟨f3 * (2 * (N : ℤ) - 1), by ring⟩
              have hm : (2 : ℤ) ^ (1 + (m + 1 - (j - 1)) / 4) ∣ f3 * (4 * (N : ℤ) - 2) * Q3.coeff (j - 1) := by
                rw [pow_add]; exact mul_dvd_mul h2 hd
              exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
          have ht3b : (2 : ℤ) ^ ((N - j) / 4) ∣ (if j = 0 then 0 else f3 * 6 * P3.coeff (j - 1)) := by
            split_ifs with hj0
            · exact dvd_zero _
            · have hd := hP_any (m + 1) (by omega) (j - 1) (by omega) (by omega)
              have h2 : (2 : ℤ) ^ 1 ∣ f3 * 6 := ⟨f3 * 3, by ring⟩
              have hm : (2 : ℤ) ^ (1 + (m + 1 - (j - 1)) / 4) ∣ f3 * 6 * P3.coeff (j - 1) := by
                rw [pow_add]; exact mul_dvd_mul h2 hd
              exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
          have ht4 : (2 : ℤ) ^ ((N - j) / 4) ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * Q4.coeff j := by
            by_cases hjgt : j > m
            · rw [(ih4.1 j (Or.inl hjgt)).2, mul_zero]; exact dvd_zero _
            · have hd := hQ_any m (by omega) j (by omega) (by omega)
              have h2 : (2 : ℤ) ^ 1 ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) :=
                ⟨f4 * ((N : ℤ) - (M : ℤ) - 2), by ring⟩
              have hm : (2 : ℤ) ^ (1 + (m - j) / 4) ∣ f4 * (2 * ((N : ℤ) - (M : ℤ) - 2)) * Q4.coeff j := by
                rw [pow_add]; exact mul_dvd_mul h2 hd
              exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
          exact dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_sub (dvd_neg.mpr ht1) ht2a) ht2b) ht2c) ht3a) ht3b) ht4
      · intro hN4
        rw [hP_coeff 0]
        simp only [↓reduceIte, zero_lt_two, neg_zero, sub_zero, add_zero, zero_sub]
        have hm4 : m % 4 = 0 := by omega
        obtain ⟨u4, hu4_odd, hu4_eq⟩ := ih4.2.2.2 hm4
        have hNdiv : N / 4 = m / 4 + 1 := by dsimp [N]; omega
        have hf4_odd : Odd f4 := by
          have o1 : Odd (2 * (N : ℤ) - 3) := ⟨(N : ℤ) - 2, by ring⟩
          have o2 : Odd (2 * (N : ℤ) - 5) := ⟨(N : ℤ) - 3, by ring⟩
          have o3 : Odd (2 * (N : ℤ) - 7) := ⟨(N : ℤ) - 4, by ring⟩
          exact (o1.mul o2).mul o3
        have hNM_odd : Odd ((N : ℤ) - (M : ℤ) - 2) := by
          obtain ⟨k, hk⟩ := hM_odd
          refine ⟨(N / 2 : ℕ) - (k : ℤ) - 2, ?_⟩
          omega
        have h2b_dvd : (2 : ℤ) ^ (N / 4 + 1) ∣ f2 * (4 * (N : ℤ)) * P2.coeff 0 := by
          have hd := hP_any (m + 2) (by omega) 0 (by omega) (by omega)
          have h4 : (2 : ℤ) ^ 2 ∣ f2 * (4 * (N : ℤ)) := ⟨f2 * (N : ℤ), by ring⟩
          have hm : (2 : ℤ) ^ (2 + (m + 2 - 0) / 4) ∣ f2 * (4 * (N : ℤ)) * P2.coeff 0 := by
            rw [pow_add]; exact mul_dvd_mul h4 hd
          exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
        have h2c_dvd : (2 : ℤ) ^ (N / 4 + 1) ∣ f2 * (4 * ((M : ℤ) + 1)) * Q2.coeff 0 := by
          have hd := hQ_any (m + 2) (by omega) 0 (by omega) (by omega)
          have h8 : (2 : ℤ) ^ 3 ∣ f2 * (4 * ((M : ℤ) + 1)) := dvd_mul_of_dvd_right h8M _
          have hm : (2 : ℤ) ^ (3 + (m + 2 - 0) / 4) ∣ f2 * (4 * ((M : ℤ) + 1)) * Q2.coeff 0 := by
            rw [pow_add]; exact mul_dvd_mul h8 hd
          exact dvd_pow_two_of_le (by dsimp [N]; omega) hm
        obtain ⟨c2b, hc2b⟩ := h2b_dvd
        obtain ⟨c2c, hc2c⟩ := h2c_dvd
        refine ⟨2 * (c2c - c2b) - f4 * ((N : ℤ) - (M : ℤ) - 2) * u4, ?_, ?_⟩
        · have hodd_main : Odd (-(f4 * ((N : ℤ) - (M : ℤ) - 2) * u4)) :=
            ((hf4_odd.mul hNM_odd).mul hu4_odd).neg
          have hev : Even (2 * (c2c - c2b)) := ⟨c2c - c2b, by ring⟩
          rw [sub_eq_add_neg, add_comm]
          exact hodd_main.add_even hev
        · rw [hc2b, hc2c, hu4_eq, hNdiv]
          ring

/-! ### Part 4: Elementary Mod-2 Coprimality Contradiction Over Any Char-0 Field -/

private lemma extract_pow_two_poly (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ (e : ℕ) (p' : ℤ[X]), p = C ((2 : ℤ) ^ e) * p' ∧ ¬ (C (2 : ℤ) ∣ p') := by
  have hex : ∃ k : ℕ, ¬ (C ((2 : ℤ) ^ (k + 1)) ∣ p) := by
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    use p.leadingCoeff.natAbs
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hcoeff : p.leadingCoeff = (2 : ℤ) ^ (p.leadingCoeff.natAbs + 1) * q.coeff p.natDegree := by
      have h1 := congrArg (fun r : ℤ[X] => r.coeff p.natDegree) hq
      rw [coeff_C_mul] at h1
      exact h1
    have habs : (2 : ℕ) ^ (p.leadingCoeff.natAbs + 1) ∣ p.leadingCoeff.natAbs := by
      have h1 : ((2 : ℤ) ^ (p.leadingCoeff.natAbs + 1)) ∣ p.leadingCoeff := ⟨q.coeff p.natDegree, hcoeff⟩
      exact Int.natCast_dvd_natCast.mp (by simpa using dvd_trans h1 (Int.dvd_natAbs.mpr dvd_rfl))
    have hpos : 0 < p.leadingCoeff.natAbs := Int.natAbs_pos.mpr hlc
    have hle : 2 ^ (p.leadingCoeff.natAbs + 1) ≤ p.leadingCoeff.natAbs := Nat.le_of_dvd hpos habs
    have hgt : p.leadingCoeff.natAbs < 2 ^ (p.leadingCoeff.natAbs + 1) :=
      lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    omega
  classical
  let e := Nat.find hex
  have he_not : ¬ (C ((2 : ℤ) ^ (e + 1)) ∣ p) := Nat.find_spec hex
  have he_dvd : C ((2 : ℤ) ^ e) ∣ p := by
    cases h : e with
    | zero => simp
    | succ k =>
      by_contra hnot
      exact Nat.find_min hex (show k < e by omega) hnot
  obtain ⟨p', hp'⟩ := he_dvd
  refine ⟨e, p', hp', ?_⟩
  intro h2
  obtain ⟨q, hq⟩ := h2
  apply he_not
  refine ⟨q, ?_⟩
  rw [hp', hq, ← mul_assoc, ← map_mul, pow_succ]

private lemma map_mod2_ne_zero_of_not_dvd_two {p : ℤ[X]} (h : ¬ (C (2 : ℤ) ∣ p)) :
    p.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
  intro h0
  apply h
  refine ⟨∑ i ∈ p.support, monomial i (p.coeff i / 2), ?_⟩
  ext j
  rw [coeff_C_mul, coeff_finset_sum]
  have hcj : ((p.coeff j : ℤ) : ZMod 2) = 0 := by
    have := congrArg (fun r : (ZMod 2)[X] => r.coeff j) h0
    simpa [coeff_map] using this
  have h2dvd : (2 : ℤ) ∣ p.coeff j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcj
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · rw [coeff_monomial_self]
      exact (Int.mul_ediv_cancel' h2dvd).symm
    · intro b _ hbj; exact coeff_monomial_ne hbj _
    · intro hnot; exact absurd hj hnot
  · have hpj : p.coeff j = 0 := notMem_support_iff.mp hj
    rw [hpj, Finset.sum_eq_zero]
    · ring
    · intro b hb
      have hbj : b ≠ j := fun heq => hj (heq ▸ hb)
      exact coeff_monomial_ne hbj _

private lemma clear_denoms_rat_poly (q : ℚ[X]) :
    ∃ (c : ℕ) (p : ℤ[X]), 0 < c ∧ p.map (Int.castRingHom ℚ) = C (c : ℚ) * q := by
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (q.coeff i).pos)
  refine ⟨D, ∑ i ∈ q.support, monomial i ((q.coeff i).num * (D / (q.coeff i).den : ℕ)), hD_pos, ?_⟩
  ext j
  rw [coeff_map, coeff_C_mul, coeff_finset_sum]
  by_cases hj : j ∈ q.support
  · rw [Finset.sum_eq_single j]
    · rw [coeff_monomial_self]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      set r : ℚ := q.coeff j
      have hdvd : r.den ∣ D := Finset.dvd_prod_of_mem _ hj
      have hD_eq : (D : ℚ) = (r.den : ℚ) * ((D / r.den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hmul : (r.den : ℚ) * r = (r.num : ℚ) := by
        calc (r.den : ℚ) * r
            = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [Rat.num_div_den]
          _ = (r.num : ℚ) := by field_simp [hden_ne]
      calc (r.num : ℚ) * ((D / r.den : ℕ) : ℚ)
          = ((r.den : ℚ) * r) * ((D / r.den : ℕ) : ℚ) := by rw [hmul]
        _ = ((r.den : ℚ) * ((D / r.den : ℕ) : ℚ)) * r := by ring
        _ = (D : ℚ) * r := by rw [← hD_eq]
    · intro b _ hbj; exact coeff_monomial_ne hbj _
    · intro hnot; exact absurd hj hnot
  · have hqj : q.coeff j = 0 := notMem_support_iff.mp hj
    rw [hqj, mul_zero, Finset.sum_eq_zero]
    · simp
    · intro b hb
      have hbj : b ≠ j := fun heq => hj (heq ▸ hb)
      exact coeff_monomial_ne hbj _

private lemma zmod2_cast_odd_int {z : ℤ} (hz : Odd z) : ((z : ℤ) : ZMod 2) = 1 := by
  obtain ⟨t, ht⟩ := hz
  have h2z : (2 : ZMod 2) = 0 := by decide
  rw [ht]; push_cast; rw [h2z, zero_mul, zero_add]

private lemma zmod2_cast_odd_nat {n : ℕ} (hn : Odd n) : ((n : ℤ) : ZMod 2) = 1 := by
  obtain ⟨t, ht⟩ := hn
  have h2z : (2 : ZMod 2) = 0 := by decide
  rw [ht]; push_cast; rw [h2z, zero_mul, zero_add]

private lemma no_common_root_of_mod2_monomial_and_unit_const
    {K : Type*} [Field K] [CharZero K]
    (F G : ℤ[X]) (m : ℕ) (hm : 1 ≤ m)
    (hF_deg : F.natDegree = m)
    (hF_lead : Odd (F.coeff m))
    (hF_low : ∀ i < m, Even (F.coeff i))
    (hG_const : Odd (G.coeff 0))
    (u : K) (hFu : eval₂ (Int.castRingHom K) u F = 0) (hGu : eval₂ (Int.castRingHom K) u G = 0) :
    False := by
  let Fq : ℚ[X] := F.map (Int.castRingHom ℚ)
  let Gq : ℚ[X] := G.map (Int.castRingHom ℚ)
  let d : ℚ[X] := EuclideanDomain.gcd Fq Gq
  have hF_ne : F ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hF_lead; obtain ⟨k, hk⟩ := hF_lead; omega
  have hFq_ne : Fq ≠ 0 := by
    intro h0
    have := congrArg (fun r : ℚ[X] => r.coeff m) h0
    simp only [Fq, coeff_map, coeff_zero, eq_intCast, Int.cast_eq_zero] at this
    obtain ⟨k, hk⟩ := hF_lead; omega
  have hd_ne : d ≠ 0 := by
    intro h0
    have := EuclideanDomain.gcd_dvd_left Fq Gq
    rw [show EuclideanDomain.gcd Fq Gq = d from rfl, h0, zero_dvd_iff] at this
    exact hFq_ne this
  by_cases hd0 : d.natDegree = 0
  · have hbez := EuclideanDomain.gcd_eq_gcd_ab Fq Gq
    have hdc : d = C (d.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hdc0 : d.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hdc; exact hd_ne hdc
    have hev := congrArg (eval₂ (Rat.castHom K) u) hbez
    have hmapF : eval₂ (Rat.castHom K) u Fq = 0 := by
      rw [show Fq = F.map (Int.castRingHom ℚ) from rfl, eval₂_map]
      convert hFu; ext; simp
    have hmapG : eval₂ (Rat.castHom K) u Gq = 0 := by
      rw [show Gq = G.map (Int.castRingHom ℚ) from rfl, eval₂_map]
      convert hGu; ext; simp
    rw [show EuclideanDomain.gcd Fq Gq = d from rfl, hdc, eval₂_C,
        eval₂_add, eval₂_mul, eval₂_mul, hmapF, hmapG, zero_mul, zero_mul, add_zero] at hev
    exact hdc0 ((map_eq_zero_iff (Rat.castHom K) (Rat.castHom K).injective).mp hev)
  · have hd_pos : 1 ≤ d.natDegree := by omega
    obtain ⟨Q1, hQ1⟩ := EuclideanDomain.gcd_dvd_left Fq Gq
    obtain ⟨Q2, hQ2⟩ := EuclideanDomain.gcd_dvd_right Fq Gq
    obtain ⟨cd, D, hcd_pos, hD⟩ := clear_denoms_rat_poly d
    obtain ⟨c1, A1, hc1_pos, hA1⟩ := clear_denoms_rat_poly Q1
    obtain ⟨c2, A2, hc2_pos, hA2⟩ := clear_denoms_rat_poly Q2
    have hDF : C ((cd * c1 : ℕ) : ℤ) * F = D * A1 := by
      apply map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hD, hA1]
      have hFq : F.map (Int.castRingHom ℚ) = d * Q1 := hQ1
      rw [hFq]
      simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
      ring
    have hDG : C ((cd * c2 : ℕ) : ℤ) * G = D * A2 := by
      apply map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hD, hA2]
      have hGq : G.map (Int.castRingHom ℚ) = d * Q2 := hQ2
      rw [hGq]
      simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
      ring
    have hD_ne : D ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hD
      have hcd_ne : (C (cd : ℚ) : ℚ[X]) ≠ 0 := by
        rw [ne_eq, C_eq_zero]; exact Nat.cast_ne_zero.mpr (by omega)
      exact hd_ne ((mul_eq_zero.mp hD.symm).resolve_left hcd_ne)
    have hA1_ne : A1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDF
      have hc_ne : C ((cd * c1 : ℕ) : ℤ) ≠ 0 := by
        rw [ne_eq, C_eq_zero]; exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
      exact hF_ne ((mul_eq_zero.mp hDF).resolve_left hc_ne)
    have hG_ne : G ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hG_const; obtain ⟨k, hk⟩ := hG_const; omega
    have hA2_ne : A2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDG
      have hc_ne : C ((cd * c2 : ℕ) : ℤ) ≠ 0 := by
        rw [ne_eq, C_eq_zero]; exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
      exact hG_ne ((mul_eq_zero.mp hDG).resolve_left hc_ne)
    obtain ⟨ed, D', hD'_eq, hD'_ndvd⟩ := extract_pow_two_poly D hD_ne
    obtain ⟨e1, A1', hA1'_eq, hA1'_ndvd⟩ := extract_pow_two_poly A1 hA1_ne
    obtain ⟨e2, A2', hA2'_eq, hA2'_ndvd⟩ := extract_pow_two_poly A2 hA2_ne
    have hfac_nat : ∀ n : ℕ, 0 < n → ∃ (e : ℕ) (o : ℕ), Odd o ∧ n = 2 ^ e * o := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hev : 2 ∣ n
        · obtain ⟨k, rfl⟩ := hev
          obtain ⟨e, o, ho, hk⟩ := ih k (by omega) (by omega)
          exact ⟨e + 1, o, ho, by rw [pow_succ, hk]; ring⟩
        · exact ⟨0, n, Nat.odd_iff.mpr (by omega), by simp⟩
    obtain ⟨k1, o1, ho1, hcc1⟩ := hfac_nat (cd * c1) (Nat.mul_pos hcd_pos hc1_pos)
    obtain ⟨k2, o2, ho2, hcc2⟩ := hfac_nat (cd * c2) (Nat.mul_pos hcd_pos hc2_pos)
    have hDF' : C ((2 : ℤ) ^ k1) * (C (o1 : ℤ) * F) = C ((2 : ℤ) ^ (ed + e1)) * (D' * A1') := by
      have h1 : C ((cd * c1 : ℕ) : ℤ) = C ((2 : ℤ) ^ k1) * C (o1 : ℤ) := by
        rw [hcc1]; push_cast; rw [map_mul]
      rw [← mul_assoc, ← h1, hDF, hD'_eq, hA1'_eq, pow_add, map_mul]
      ring
    have hDG' : C ((2 : ℤ) ^ k2) * (C (o2 : ℤ) * G) = C ((2 : ℤ) ^ (ed + e2)) * (D' * A2') := by
      have h1 : C ((cd * c2 : ℕ) : ℤ) = C ((2 : ℤ) ^ k2) * C (o2 : ℤ) := by
        rw [hcc2]; push_cast; rw [map_mul]
      rw [← mul_assoc, ← h1, hDG, hD'_eq, hA2'_eq, pow_add, map_mul]
      ring
    let φ := Int.castRingHom (ZMod 2)
    have hF2 : F.map φ = X ^ m := by
      ext i
      rw [coeff_map, coeff_X_pow]
      by_cases hi : i = m
      · subst hi; simp only [↓reduceIte]; exact zmod2_cast_odd_int hF_lead
      · simp only [hi, ↓reduceIte]
        by_cases hlt : i < m
        · obtain ⟨t, ht⟩ := hF_low i hlt
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨t, by omega⟩
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hG2_0 : (G.map φ).coeff 0 = 1 := by
      rw [coeff_map]; exact zmod2_cast_odd_int hG_const
    have hD2_ne : D'.map φ ≠ 0 := map_mod2_ne_zero_of_not_dvd_two hD'_ndvd
    have hA12_ne : A1'.map φ ≠ 0 := map_mod2_ne_zero_of_not_dvd_two hA1'_ndvd
    have hA22_ne : A2'.map φ ≠ 0 := map_mod2_ne_zero_of_not_dvd_two hA2'_ndvd
    have cancel_pow2 : ∀ (a b : ℕ) (P R : ℤ[X]),
        C ((2 : ℤ) ^ a) * P = C ((2 : ℤ) ^ b) * R →
        P.map φ ≠ 0 → R.map φ ≠ 0 → a = b ∧ P = R := by
      intro a b P R heq hP2 hR2
      have hpow_ne : ∀ k : ℕ, (C ((2 : ℤ) ^ k) : ℤ[X]) ≠ 0 := fun k => by simp
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have hba : b = a + (b - a) := by omega
        rw [hba, pow_add, map_mul, mul_assoc] at heq
        have hPeq := mul_left_cancel₀ (hpow_ne a) heq
        have hmap := congrArg (Polynomial.map φ) hPeq
        have h0 : φ ((2 : ℤ) ^ (b - a)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_pow_self 2 (by omega))
        rw [Polynomial.map_mul, Polynomial.map_C, h0, map_zero, zero_mul] at hmap
        exact hP2 hmap
      · exact ⟨rfl, mul_left_cancel₀ (hpow_ne a) heq⟩
      · exfalso
        have hab : a = b + (a - b) := by omega
        rw [hab, pow_add, map_mul, mul_assoc] at heq
        have hReq := mul_left_cancel₀ (hpow_ne b) heq
        have hmap := congrArg (Polynomial.map φ) hReq
        have h0 : φ ((2 : ℤ) ^ (a - b)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_pow_self 2 (by omega))
        rw [Polynomial.map_mul, Polynomial.map_C, h0, map_zero, zero_mul] at hmap
        exact hR2 hmap.symm
    have ho1_mod2 : φ (o1 : ℤ) = 1 := zmod2_cast_odd_nat ho1
    have ho2_mod2 : φ (o2 : ℤ) = 1 := zmod2_cast_odd_nat ho2
    have h1_res := cancel_pow2 k1 (ed + e1) (C (o1 : ℤ) * F) (D' * A1') hDF'
      (by rw [Polynomial.map_mul, Polynomial.map_C, ho1_mod2, map_one, one_mul, hF2]; exact pow_ne_zero m X_ne_zero)
      (by rw [Polynomial.map_mul]; exact mul_ne_zero hD2_ne hA12_ne)
    have h2_res := cancel_pow2 k2 (ed + e2) (C (o2 : ℤ) * G) (D' * A2') hDG'
      (by rw [Polynomial.map_mul, Polynomial.map_C, ho2_mod2, map_one, one_mul]; intro h0; rw [h0, coeff_zero] at hG2_0; exact zero_ne_one hG2_0)
      (by rw [Polynomial.map_mul]; exact mul_ne_zero hD2_ne hA22_ne)
    have hF_mod2_eq : X ^ m = D'.map φ * A1'.map φ := by
      have hm := congrArg (Polynomial.map φ) h1_res.2
      rw [Polynomial.map_mul, Polynomial.map_C, ho1_mod2, map_one, one_mul, hF2, Polynomial.map_mul] at hm
      exact hm
    have hG_mod2_eq : G.map φ = D'.map φ * A2'.map φ := by
      have hm := congrArg (Polynomial.map φ) h2_res.2
      rw [Polynomial.map_mul, Polynomial.map_C, ho2_mod2, map_one, one_mul, Polynomial.map_mul] at hm
      exact hm
    have hD'_deg : D'.natDegree = d.natDegree := by
      have h1 : D.natDegree = d.natDegree := by
        have hmap := congrArg natDegree hD
        rw [natDegree_map_eq_of_injective Int.cast_injective,
            natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega))] at hmap
        exact hmap
      rw [← h1, hD'_eq, natDegree_C_mul (pow_ne_zero ed (by norm_num))]
    have hD'_lead_odd : Odd D'.leadingCoeff := by
      have hlc := congrArg leadingCoeff h1_res.2
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul] at hlc
      have hFlc_odd : Odd ((o1 : ℤ) * F.leadingCoeff) := by
        have h1 : Odd (o1 : ℤ) := by obtain ⟨t, ht⟩ := ho1; exact ⟨t, by omega⟩
        have h2 : Odd F.leadingCoeff := by rw [leadingCoeff, hF_deg]; exact hF_lead
        exact h1.mul h2
      rw [hlc] at hFlc_odd
      by_contra hnot
      rw [Int.not_odd_iff_even] at hnot
      exact (Int.not_odd_iff_even.mpr (hnot.mul_right _)) hFlc_odd
    have hD2_deg : 1 ≤ (D'.map φ).natDegree := by
      apply le_trans hd_pos
      rw [← hD'_deg]
      apply le_natDegree_of_ne_zero
      rw [coeff_map, ← leadingCoeff]
      dsimp only [φ]
      rw [eq_intCast, zmod2_cast_odd_int hD'_lead_odd]
      exact one_ne_zero
    have hD2_const0 : (D'.map φ).coeff 0 = 0 := by
      by_contra hne0
      have hnotX : ¬ (X ∣ D'.map φ) := by
        intro ⟨R, hR⟩
        have h0 := congrArg (fun r : (ZMod 2)[X] => r.coeff 0) hR
        rw [mul_coeff_zero, coeff_X_zero, zero_mul] at h0
        exact hne0 h0
      have hcopXm : IsCoprime (D'.map φ) (X ^ m) :=
        (Polynomial.prime_X.irreducible.coprime_iff_not_dvd.mpr hnotX).symm.pow_right
      have hunit : IsUnit (D'.map φ) := by
        obtain ⟨a, b, hab⟩ := hcopXm
        refine isUnit_of_dvd_one ⟨a + b * A1'.map φ, ?_⟩
        linear_combination -hab + b * hF_mod2_eq
      have hdeg0 : (D'.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
      omega
    have hG0 := congrArg (fun r : (ZMod 2)[X] => r.coeff 0) hG_mod2_eq
    rw [mul_coeff_zero, hD2_const0, zero_mul, hG2_0] at hG0
    exact one_ne_zero hG0

/-! ### Part 5: Rescaled Norm Polynomials for `b_M` (Odd) and `b_{4k}` (Multiple of 4) -/

private lemma rescale_even_poly_root
    {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (H : ℤ[X])
    (hH_even : ∀ k, k % 2 = 1 → H.coeff k = 0)
    (hH_hi : ∀ k > 2 * m, H.coeff k = 0)
    (hH_dvd : ∀ r ≤ m, (2 : ℤ) ^ (m - r) ∣ H.coeff (2 * r))
    (a1 : K) (hH_root : eval₂ (Int.castRingHom K) (a1 ^ 2) H = 0) :
    let F : ℤ[X] := ∑ r ∈ Finset.range (m + 1), monomial r (H.coeff (2 * r) / (2 : ℤ) ^ (m - r))
    eval₂ (Int.castRingHom K) (a1 ^ 4 / 2) F = 0 := by
  intro F
  let Hhalf : ℤ[X] := ∑ r ∈ Finset.range (m + 1), monomial r (H.coeff (2 * r))
  have hH_comp : H = Hhalf.comp (X ^ 2) := by
    ext k
    rw [coeff_comp_X_sq]
    by_cases h2 : 2 ∣ k
    · simp only [h2, ↓reduceIte]
      rw [coeff_finset_sum]
      by_cases hle : k ≤ 2 * m
      · rw [Finset.sum_eq_single (k / 2)]
        · rw [coeff_monomial_self, Nat.mul_div_cancel' h2]
        · intro b _ hbk; exact coeff_monomial_ne hbk _
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [hH_hi k (by omega), Finset.sum_eq_zero]
        intro b hb; have := Finset.mem_range.mp hb
        exact coeff_monomial_ne (by omega) _
    · simp only [h2, ↓reduceIte]; exact hH_even k (by omega)
  have hF_scale : C ((2 : ℤ) ^ m) * F = Hhalf.comp (C 2 * X) := by
    ext r
    rw [coeff_C_mul]
    simp only [F, Hhalf, sum_comp, monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul]
    rw [coeff_finset_sum, coeff_finset_sum]
    by_cases hr : r ≤ m
    · rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
      · rw [coeff_monomial_self, coeff_C_mul, coeff_X_pow]
        simp only [↓reduceIte, mul_one]
        have hmr : (2 : ℤ) ^ m = (2 : ℤ) ^ r * (2 : ℤ) ^ (m - r) := by
          rw [← pow_add]; congr 1; omega
        rw [hmr, mul_assoc, Int.mul_ediv_cancel' (hH_dvd r hr)]
        ring
      · intro b _ hbr; rw [coeff_C_mul, coeff_X_pow]; simp [Ne.symm hbr]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro b _ hbr; exact coeff_monomial_ne hbr _
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero]
      · intro b hb; have := Finset.mem_range.mp hb
        rw [coeff_C_mul, coeff_X_pow]; simp [show r ≠ b by omega]
      · intro b hb; have := Finset.mem_range.mp hb
        exact coeff_monomial_ne (by omega) _
  have hev := congrArg (eval₂ (Int.castRingHom K) (a1 ^ 4 / 2)) hF_scale
  rw [eval₂_mul, eval₂_C, eval₂_comp] at hev
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have h2u : eval₂ (Int.castRingHom K) (a1 ^ 4 / 2) (C (2 : ℤ) * X) = (a1 ^ 2) ^ 2 := by
    rw [eval₂_mul, eval₂_C, eval₂_X]
    simp only [eq_intCast, Int.cast_ofNat]
    field_simp [h2ne]
  rw [h2u] at hev
  have hHhalf_root : eval₂ (Int.castRingHom K) ((a1 ^ 2) ^ 2) Hhalf = 0 := by
    rw [hH_comp, eval₂_comp] at hH_root
    simpa [eval₂_pow, eval₂_X] using hH_root
  rw [hHhalf_root] at hev
  have h2pow_ne : (Int.castRingHom K) ((2 : ℤ) ^ m) ≠ 0 := by
    simp [pow_ne_zero m h2ne]
  exact (mul_eq_zero.mp hev).resolve_left h2pow_ne

private lemma odd_poly_norm_root
    {K : Type*} [Field K] [CharZero K]
    (M m : ℕ) (hM_odd : Odd M) (hm_odd : Odd m) (hm_ge : 1 ≤ m)
    (P Q : ℤ[X])
    (hpar : ∀ j, (j > m ∨ j % 2 ≠ m % 2) → P.coeff j = 0 ∧ Q.coeff j = 0)
    (hlead : Odd (P.coeff m) ∧ Q.coeff m = 0)
    (hdvd : ∀ j, j < m → j % 2 = m % 2 →
      ((2 : ℤ) ^ ((m - j) / 4 + 1) ∣ P.coeff j) ∧ ((2 : ℤ) ^ ((m - j) / 4) ∣ Q.coeff j))
    (a1 w : K) (hw : 3 * w ^ 2 = 2 * ((M : K) + 1))
    (hroot : eval₂ (Int.castRingHom K) a1 P + w * eval₂ (Int.castRingHom K) a1 Q = 0) :
    ∃ F : ℤ[X],
      F.natDegree = m ∧ Odd (F.coeff m) ∧ (∀ i < m, Even (F.coeff i)) ∧
      eval₂ (Int.castRingHom K) (a1 ^ 4 / 2) F = 0 := by
  let N0 : ℤ[X] := C 3 * P ^ 2 - C (2 * ((M : ℤ) + 1)) * Q ^ 2
  have hN0_root : eval₂ (Int.castRingHom K) a1 N0 = 0 := by
    dsimp only [N0]
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow]
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hP_eq : eval₂ (Int.castRingHom K) a1 P = -(w * eval₂ (Int.castRingHom K) a1 Q) :=
      eq_neg_of_add_eq_zero_left hroot
    rw [hP_eq]
    linear_combination (eval₂ (Int.castRingHom K) a1 Q) ^ 2 * hw
  have hM4 : (2 : ℤ) ^ 2 ∣ 2 * ((M : ℤ) + 1) := by
    obtain ⟨t, ht⟩ := hM_odd; exact ⟨(t : ℤ) + 1, by omega⟩
  have hN0_coeff : ∀ k : ℕ, N0.coeff k =
      3 * (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * P.coeff x.2) -
      2 * ((M : ℤ) + 1) * (∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * Q.coeff x.2) := by
    intro k
    dsimp only [N0]
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, sq, sq, coeff_mul, coeff_mul]
  have hN0_coeff_2m : Odd (N0.coeff (2 * m)) := by
    rw [hN0_coeff (2 * m)]
    have hP2 : ∑ x ∈ Finset.antidiagonal (2 * m), P.coeff x.1 * P.coeff x.2 = P.coeff m ^ 2 := by
      rw [Finset.sum_eq_single (m, m)]
      · ring
      · intro ⟨i, j⟩ hij hne
        have hij' : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
        by_cases hi : i > m
        · rw [(hpar i (Or.inl hi)).1, zero_mul]
        · have hj : j > m := by
            by_contra hle
            have him : i = m := by omega
            have hjm : j = m := by omega
            exact hne (Prod.ext him hjm)
          rw [(hpar j (Or.inl hj)).1, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    have hQ2 : ∑ x ∈ Finset.antidiagonal (2 * m), Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [(hpar i (Or.inl hi)).2, zero_mul]
      · by_cases hj : j > m
        · rw [(hpar j (Or.inl hj)).2, mul_zero]
        · rw [show i = m by omega, hlead.2, zero_mul]
    rw [hP2, hQ2, mul_zero, sub_zero]
    have h3odd : Odd (3 : ℤ) := ⟨1, by norm_num⟩
    exact h3odd.mul hlead.1.pow
  have hN0_coeff_dvd : ∀ d < m, (2 : ℤ) ^ ((m - d) / 2 + 1) ∣ N0.coeff (2 * d) := by
    intro d hd
    rw [hN0_coeff (2 * d)]
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * d := Finset.mem_antidiagonal.mp hij
      by_cases hi_bad : i > m ∨ i % 2 ≠ m % 2
      · rw [(hpar i hi_bad).1, zero_mul]; exact dvd_zero _
      · by_cases hj_bad : j > m ∨ j % 2 ≠ m % 2
        · rw [(hpar j hj_bad).1, mul_zero]; exact dvd_zero _
        · push Not at hi_bad hj_bad
          by_cases him : i = m
          · exact dvd_pow_two_of_le (by omega) (dvd_mul_of_dvd_right (hdvd j (by omega) hj_bad.2).1 _)
          · by_cases hjm : j = m
            · exact dvd_pow_two_of_le (by omega) (dvd_mul_of_dvd_left (hdvd i (by omega) hi_bad.2).1 _)
            · have hmul : (2 : ℤ) ^ (((m - i) / 4 + 1) + ((m - j) / 4 + 1)) ∣ P.coeff i * P.coeff j := by
                rw [pow_add]; exact mul_dvd_mul (hdvd i (by omega) hi_bad.2).1 (hdvd j (by omega) hj_bad.2).1
              exact dvd_pow_two_of_le (by omega) hmul
    · rw [Finset.mul_sum]
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * d := Finset.mem_antidiagonal.mp hij
      by_cases hi_bad : i > m ∨ i % 2 ≠ m % 2
      · rw [(hpar i hi_bad).2, zero_mul, mul_zero]; exact dvd_zero _
      · by_cases hj_bad : j > m ∨ j % 2 ≠ m % 2
        · rw [(hpar j hj_bad).2, mul_zero, mul_zero]; exact dvd_zero _
        · push Not at hi_bad hj_bad
          by_cases him : i = m
          · rw [him, hlead.2, zero_mul, mul_zero]; exact dvd_zero _
          · by_cases hjm : j = m
            · rw [hjm, hlead.2, mul_zero, mul_zero]; exact dvd_zero _
            · have hmul : (2 : ℤ) ^ (2 + (m - i) / 4 + (m - j) / 4) ∣
                  2 * ((M : ℤ) + 1) * (Q.coeff i * Q.coeff j) := by
                rw [add_assoc, pow_add, pow_add]
                exact mul_dvd_mul hM4 (mul_dvd_mul (hdvd i (by omega) hi_bad.2).2 (hdvd j (by omega) hj_bad.2).2)
              exact dvd_pow_two_of_le (by omega) hmul
  let PF : ℤ[X] := ∑ d ∈ Finset.range (m + 1), monomial d (N0.coeff (2 * d))
  have hN0_even : ∀ k, k % 2 = 1 → N0.coeff k = 0 := by
    intro k hk
    rw [hN0_coeff k]
    have hz1 : ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * P.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i % 2 ≠ m % 2
      · rw [(hpar i (Or.inr hi)).1, zero_mul]
      · rw [(hpar j (Or.inr (by omega))).1, mul_zero]
    have hz2 : ∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i % 2 ≠ m % 2
      · rw [(hpar i (Or.inr hi)).2, zero_mul]
      · rw [(hpar j (Or.inr (by omega))).2, mul_zero]
    rw [hz1, hz2]; ring
  have hN0_hi : ∀ k > 2 * m, N0.coeff k = 0 := by
    intro k hk
    rw [hN0_coeff k]
    have hz1 : ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * P.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [(hpar i (Or.inl hi)).1, zero_mul]
      · rw [(hpar j (Or.inl (by omega))).1, mul_zero]
    have hz2 : ∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [(hpar i (Or.inl hi)).2, zero_mul]
      · rw [(hpar j (Or.inl (by omega))).2, mul_zero]
    rw [hz1, hz2]; ring
  have hPF_root : eval₂ (Int.castRingHom K) (a1 ^ 2) PF = 0 := by
    have hcomp : N0 = PF.comp (X ^ 2) := by
      ext k
      rw [coeff_comp_X_sq]
      by_cases h2 : 2 ∣ k
      · simp only [h2, ↓reduceIte]
        rw [coeff_finset_sum]
        by_cases hle : k ≤ 2 * m
        · rw [Finset.sum_eq_single (k / 2)]
          · rw [coeff_monomial_self, Nat.mul_div_cancel' h2]
          · intro b _ hbk; exact coeff_monomial_ne hbk _
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [hN0_hi k (by omega), Finset.sum_eq_zero]
          intro b hb; have := Finset.mem_range.mp hb
          exact coeff_monomial_ne (by omega) _
      · simp only [h2, ↓reduceIte]; exact hN0_even k (by omega)
    rw [← hN0_root, hcomp, eval₂_comp]
    simp [eval₂_pow, eval₂_X]
  let HF : ℤ[X] := PF * PF.comp (-X)
  have hHF_root : eval₂ (Int.castRingHom K) (a1 ^ 2) HF = 0 := by
    simp [HF, eval₂_mul, hPF_root]
  have hPF_coeff : ∀ d, PF.coeff d = if d ≤ m then N0.coeff (2 * d) else 0 := by
    intro d
    dsimp only [PF]; rw [coeff_finset_sum]
    by_cases hd : d ≤ m
    · simp only [hd, ↓reduceIte]
      rw [Finset.sum_eq_single d]
      · exact coeff_monomial_self _ _
      · intro b _ hbd; exact coeff_monomial_ne hbd _
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hd, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro b hb; have := Finset.mem_range.mp hb
      exact coeff_monomial_ne (by omega) _
  have hHF_coeff_2m : Odd (HF.coeff (2 * m)) := by
    simp only [HF, coeff_mul]
    rw [Finset.sum_eq_single (m, m)]
    · rw [coeff_comp_neg_X, hPF_coeff m]
      simp only [le_rfl, ↓reduceIte]
      have hneg1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
      exact hN0_coeff_2m.mul (hneg1.pow.mul hN0_coeff_2m)
    · intro ⟨i, j⟩ hij hne
      have hij' : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [hPF_coeff i]; simp [show ¬(i ≤ m) by omega]
      · have hj : j > m := by
          by_contra hle
          have him : i = m := by omega
          have hjm : j = m := by omega
          exact hne (Prod.ext him hjm)
        rw [coeff_comp_neg_X, hPF_coeff j]; simp [show ¬(j ≤ m) by omega]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  have hHF_dvd : ∀ r < m, (2 : ℤ) ^ (m - r + 1) ∣ HF.coeff (2 * r) := by
    intro r hr
    simp only [HF, coeff_mul]
    apply Finset.dvd_sum
    intro ⟨i, j⟩ hij
    have hij' : i + j = 2 * r := Finset.mem_antidiagonal.mp hij
    rw [coeff_comp_neg_X, hPF_coeff i, hPF_coeff j]
    by_cases hi : i ≤ m
    · by_cases hj : j ≤ m
      · simp only [hi, hj, ↓reduceIte]
        by_cases him : i = m
        · exact dvd_pow_two_of_le (by omega)
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hN0_coeff_dvd j (by omega)) _) _)
        · by_cases hjm : j = m
          · exact dvd_pow_two_of_le (by omega) (dvd_mul_of_dvd_left (hN0_coeff_dvd i (by omega)) _)
          · have hmul : (2 : ℤ) ^ (((m - i) / 2 + 1) + ((m - j) / 2 + 1)) ∣
                N0.coeff (2 * i) * ((-1 : ℤ) ^ j * N0.coeff (2 * j)) := by
              rw [pow_add]
              exact mul_dvd_mul (hN0_coeff_dvd i (by omega)) (dvd_mul_of_dvd_right (hN0_coeff_dvd j (by omega)) _)
            exact dvd_pow_two_of_le (by omega) hmul
      · simp only [hj, ↓reduceIte, mul_zero]; exact dvd_zero _
    · simp only [hi, ↓reduceIte, zero_mul]; exact dvd_zero _
  have hHF_even : ∀ k, k % 2 = 1 → HF.coeff k = 0 := by
    intro k hk
    have hsym : HF.comp (-X) = HF := by
      dsimp only [HF]
      rw [mul_comp, comp_neg_X_involutive, mul_comm]
    have hc := congrArg (fun r : ℤ[X] => r.coeff k) hsym
    rw [coeff_comp_neg_X] at hc
    obtain ⟨t, ht⟩ : Odd k := Nat.odd_iff.mpr hk
    have hpow : (-1 : ℤ) ^ k = -1 := by rw [ht, pow_add, pow_mul]; norm_num
    rw [hpow] at hc; omega
  have hHF_hi : ∀ k > 2 * m, HF.coeff k = 0 := by
    intro k hk
    simp only [HF, coeff_mul]
    apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
    have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
    rw [coeff_comp_neg_X, hPF_coeff i, hPF_coeff j]
    by_cases hi : i ≤ m
    · have hj : ¬(j ≤ m) := by omega
      simp only [hi, hj, ↓reduceIte, mul_zero]
    · simp only [hi, ↓reduceIte, zero_mul]
  let F : ℤ[X] := ∑ r ∈ Finset.range (m + 1), monomial r (HF.coeff (2 * r) / (2 : ℤ) ^ (m - r))
  have hF_coeff : ∀ r, F.coeff r = if r ≤ m then HF.coeff (2 * r) / (2 : ℤ) ^ (m - r) else 0 := by
    intro r
    dsimp only [F]; rw [coeff_finset_sum]
    by_cases hr : r ≤ m
    · simp only [hr, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · exact coeff_monomial_self _ _
      · intro b _ hbr; exact coeff_monomial_ne hbr _
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hr, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro b hb; have := Finset.mem_range.mp hb
      exact coeff_monomial_ne (by omega) _
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun r hr => by rw [hF_coeff]; simp [show ¬(r ≤ m) by omega])
    · apply le_natDegree_of_ne_zero
      rw [hF_coeff m]
      simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Int.ediv_one]
      intro h0; rw [h0] at hHF_coeff_2m; obtain ⟨t, ht⟩ := hHF_coeff_2m; omega
  · rw [hF_coeff m]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Int.ediv_one]
    exact hHF_coeff_2m
  · intro i hi
    rw [hF_coeff i]
    simp only [show i ≤ m by omega, ↓reduceIte]
    obtain ⟨t, ht⟩ := hHF_dvd i hi
    have hdiv : HF.coeff (2 * i) / (2 : ℤ) ^ (m - i) = 2 * t := by
      rw [ht, pow_succ, mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    exact ⟨t, by linarith⟩
  · exact rescale_even_poly_root m HF hHF_even hHF_hi (fun r hr => by
      by_cases hlt : r < m
      · exact dvd_pow_two_of_le (by omega) (hHF_dvd r hlt)
      · have heq : r = m := by omega
        subst heq; simp) a1 hHF_root

/-- Build `G_tilde(U)` from `(P, Q)` of degree `4k` with `Odd (G_tilde.coeff 0)`. -/
private lemma mul4_poly_norm_root
    {K : Type*} [Field K] [CharZero K]
    (M k : ℕ) (hM_odd : Odd M)
    (P Q : ℤ[X])
    (hpar : ∀ j, (j > 4 * k ∨ j % 2 ≠ 0) → P.coeff j = 0 ∧ Q.coeff j = 0)
    (hdvdP : ∀ j < 4 * k, j % 2 = 0 → (2 : ℤ) ^ eP (4 * k) j ∣ P.coeff j)
    (hdvdQ : ∀ j ≤ 4 * k, j % 2 = 0 → (2 : ℤ) ^ ((4 * k - j) / 4) ∣ Q.coeff j)
    (hconst : ∃ u : ℤ, Odd u ∧ P.coeff 0 = (2 : ℤ) ^ k * u)
    (a1 w : K) (hw : 3 * w ^ 2 = 2 * ((M : K) + 1))
    (hroot : eval₂ (Int.castRingHom K) a1 P + w * eval₂ (Int.castRingHom K) a1 Q = 0) :
    ∃ G : ℤ[X], Odd (G.coeff 0) ∧ eval₂ (Int.castRingHom K) (a1 ^ 4 / 2) G = 0 := by
  let N0 : ℤ[X] := C 3 * P ^ 2 - C (2 * ((M : ℤ) + 1)) * Q ^ 2
  have hN0_root : eval₂ (Int.castRingHom K) a1 N0 = 0 := by
    dsimp only [N0]
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow]
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hP_eq : eval₂ (Int.castRingHom K) a1 P = -(w * eval₂ (Int.castRingHom K) a1 Q) :=
      eq_neg_of_add_eq_zero_left hroot
    rw [hP_eq]
    linear_combination (eval₂ (Int.castRingHom K) a1 Q) ^ 2 * hw
  have hM4 : (2 : ℤ) ^ 2 ∣ 2 * ((M : ℤ) + 1) := by
    obtain ⟨t, ht⟩ := hM_odd; exact ⟨(t : ℤ) + 1, by omega⟩
  have hN0_coeff : ∀ n : ℕ, N0.coeff n =
      3 * (∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * P.coeff x.2) -
      2 * ((M : ℤ) + 1) * (∑ x ∈ Finset.antidiagonal n, Q.coeff x.1 * Q.coeff x.2) := by
    intro n
    dsimp only [N0]
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, sq, sq, coeff_mul, coeff_mul]
  have hN0_const : ∃ v : ℤ, Odd v ∧ N0.coeff 0 = (2 : ℤ) ^ (2 * k) * v := by
    obtain ⟨u, hu_odd, hu_eq⟩ := hconst
    have hq0 : (2 : ℤ) ^ k ∣ Q.coeff 0 := by
      simpa using hdvdQ 0 (by omega) rfl
    obtain ⟨q0, hq0_eq⟩ := hq0
    obtain ⟨m4, hm4⟩ := hM4
    have hP20 : (P ^ 2).coeff 0 = P.coeff 0 ^ 2 := by simp [sq, mul_coeff_zero]
    have hQ20 : (Q ^ 2).coeff 0 = Q.coeff 0 ^ 2 := by simp [sq, mul_coeff_zero]
    dsimp only [N0]
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, hP20, hQ20]
    refine ⟨3 * u ^ 2 - 4 * m4 * q0 ^ 2, ?_, ?_⟩
    · have h3odd : Odd (3 : ℤ) := ⟨1, by norm_num⟩
      have h3u : Odd (3 * u ^ 2) := h3odd.mul hu_odd.pow
      have hev : Even (-(4 * m4 * q0 ^ 2)) := ⟨-(2 * m4 * q0 ^ 2), by ring⟩
      rw [sub_eq_add_neg]; exact h3u.add_even hev
    · rw [hu_eq, hq0_eq, hm4]
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
  have hP_ceil : ∀ j ≤ 4 * k, j % 2 = 0 → (2 : ℤ) ^ ((4 * k - j + 2) / 4) ∣ P.coeff j := by
    intro j hj hparj
    by_cases hlt : j < 4 * k
    · exact dvd_pow_two_of_le (by dsimp [eP]; split_ifs <;> omega) (hdvdP j hlt hparj)
    · have heq : j = 4 * k := by omega
      subst heq; simp
  have hN0_dvd : ∀ d ≤ 4 * k, (2 : ℤ) ^ ((4 * k - d + 1) / 2) ∣ N0.coeff (2 * d) := by
    intro d hd
    rw [hN0_coeff (2 * d)]
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * d := Finset.mem_antidiagonal.mp hij
      by_cases hi_bad : i > 4 * k ∨ i % 2 ≠ 0
      · rw [(hpar i hi_bad).1, zero_mul]; exact dvd_zero _
      · by_cases hj_bad : j > 4 * k ∨ j % 2 ≠ 0
        · rw [(hpar j hj_bad).1, mul_zero]; exact dvd_zero _
        · push Not at hi_bad hj_bad
          have hmul : (2 : ℤ) ^ ((4 * k - i + 2) / 4 + (4 * k - j + 2) / 4) ∣ P.coeff i * P.coeff j := by
            rw [pow_add]; exact mul_dvd_mul (hP_ceil i hi_bad.1 hi_bad.2) (hP_ceil j hj_bad.1 hj_bad.2)
          exact dvd_pow_two_of_le (by omega) hmul
    · rw [Finset.mul_sum]
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * d := Finset.mem_antidiagonal.mp hij
      by_cases hi_bad : i > 4 * k ∨ i % 2 ≠ 0
      · rw [(hpar i hi_bad).2, zero_mul, mul_zero]; exact dvd_zero _
      · by_cases hj_bad : j > 4 * k ∨ j % 2 ≠ 0
        · rw [(hpar j hj_bad).2, mul_zero, mul_zero]; exact dvd_zero _
        · push Not at hi_bad hj_bad
          have hmul : (2 : ℤ) ^ (2 + (4 * k - i) / 4 + (4 * k - j) / 4) ∣
              2 * ((M : ℤ) + 1) * (Q.coeff i * Q.coeff j) := by
            rw [add_assoc, pow_add, pow_add]
            exact mul_dvd_mul hM4 (mul_dvd_mul (hdvdQ i hi_bad.1 hi_bad.2) (hdvdQ j hj_bad.1 hj_bad.2))
          exact dvd_pow_two_of_le (by omega) hmul
  let PG : ℤ[X] := ∑ d ∈ Finset.range (4 * k + 1), monomial d (N0.coeff (2 * d))
  have hN0_even : ∀ n, n % 2 = 1 → N0.coeff n = 0 := by
    intro n hn
    rw [hN0_coeff n]
    have hz1 : ∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * P.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
      by_cases hi : i % 2 ≠ 0
      · rw [(hpar i (Or.inr hi)).1, zero_mul]
      · rw [(hpar j (Or.inr (by omega))).1, mul_zero]
    have hz2 : ∑ x ∈ Finset.antidiagonal n, Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
      by_cases hi : i % 2 ≠ 0
      · rw [(hpar i (Or.inr hi)).2, zero_mul]
      · rw [(hpar j (Or.inr (by omega))).2, mul_zero]
    rw [hz1, hz2]; ring
  have hN0_hi : ∀ n > 2 * (4 * k), N0.coeff n = 0 := by
    intro n hn
    rw [hN0_coeff n]
    have hz1 : ∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * P.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > 4 * k
      · rw [(hpar i (Or.inl hi)).1, zero_mul]
      · rw [(hpar j (Or.inl (by omega))).1, mul_zero]
    have hz2 : ∑ x ∈ Finset.antidiagonal n, Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > 4 * k
      · rw [(hpar i (Or.inl hi)).2, zero_mul]
      · rw [(hpar j (Or.inl (by omega))).2, mul_zero]
    rw [hz1, hz2]; ring
  have hPG_root : eval₂ (Int.castRingHom K) (a1 ^ 2) PG = 0 := by
    have hcomp : N0 = PG.comp (X ^ 2) := by
      ext n
      rw [coeff_comp_X_sq]
      by_cases h2 : 2 ∣ n
      · simp only [h2, ↓reduceIte]
        rw [coeff_finset_sum]
        by_cases hle : n ≤ 2 * (4 * k)
        · rw [Finset.sum_eq_single (n / 2)]
          · rw [coeff_monomial_self, Nat.mul_div_cancel' h2]
          · intro b _ hbn; exact coeff_monomial_ne hbn _
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [hN0_hi n (by omega), Finset.sum_eq_zero]
          intro b hb; have := Finset.mem_range.mp hb
          exact coeff_monomial_ne (by omega) _
      · simp only [h2, ↓reduceIte]; exact hN0_even n (by omega)
    rw [← hN0_root, hcomp, eval₂_comp]
    simp [eval₂_pow, eval₂_X]
  let HG : ℤ[X] := PG * PG.comp (-X)
  have hHG_root : eval₂ (Int.castRingHom K) (a1 ^ 2) HG = 0 := by
    simp [HG, eval₂_mul, hPG_root]
  have hPG_coeff : ∀ d, PG.coeff d = if d ≤ 4 * k then N0.coeff (2 * d) else 0 := by
    intro d
    dsimp only [PG]; rw [coeff_finset_sum]
    by_cases hd : d ≤ 4 * k
    · simp only [hd, ↓reduceIte]
      rw [Finset.sum_eq_single d]
      · exact coeff_monomial_self _ _
      · intro b _ hbd; exact coeff_monomial_ne hbd _
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hd, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro b hb; have := Finset.mem_range.mp hb
      exact coeff_monomial_ne (by omega) _
  have hHG_dvd : ∀ r ≤ 4 * k, (2 : ℤ) ^ (4 * k - r) ∣ HG.coeff (2 * r) := by
    intro r hr
    simp only [HG, coeff_mul]
    apply Finset.dvd_sum
    intro ⟨i, j⟩ hij
    have hij' : i + j = 2 * r := Finset.mem_antidiagonal.mp hij
    rw [coeff_comp_neg_X, hPG_coeff i, hPG_coeff j]
    by_cases hi : i ≤ 4 * k
    · by_cases hj : j ≤ 4 * k
      · simp only [hi, hj, ↓reduceIte]
        have hmul : (2 : ℤ) ^ ((4 * k - i + 1) / 2 + (4 * k - j + 1) / 2) ∣
            N0.coeff (2 * i) * ((-1 : ℤ) ^ j * N0.coeff (2 * j)) := by
          rw [pow_add]
          exact mul_dvd_mul (hN0_dvd i hi) (dvd_mul_of_dvd_right (hN0_dvd j hj) _)
        exact dvd_pow_two_of_le (by omega) hmul
      · simp only [hj, ↓reduceIte, mul_zero]; exact dvd_zero _
    · simp only [hi, ↓reduceIte, zero_mul]; exact dvd_zero _
  have hHG_even : ∀ n, n % 2 = 1 → HG.coeff n = 0 := by
    intro n hn
    have hsym : HG.comp (-X) = HG := by
      dsimp only [HG]
      rw [mul_comp, comp_neg_X_involutive, mul_comm]
    have hc := congrArg (fun r : ℤ[X] => r.coeff n) hsym
    rw [coeff_comp_neg_X] at hc
    obtain ⟨t, ht⟩ : Odd n := Nat.odd_iff.mpr hn
    have hpow : (-1 : ℤ) ^ n = -1 := by rw [ht, pow_add, pow_mul]; norm_num
    rw [hpow] at hc; omega
  have hHG_hi : ∀ n > 2 * (4 * k), HG.coeff n = 0 := by
    intro n hn
    simp only [HG, coeff_mul]
    apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
    have hij' : i + j = n := Finset.mem_antidiagonal.mp hij
    rw [coeff_comp_neg_X, hPG_coeff i, hPG_coeff j]
    by_cases hi : i ≤ 4 * k
    · have hj : ¬(j ≤ 4 * k) := by omega
      simp only [hi, hj, ↓reduceIte, mul_zero]
    · simp only [hi, ↓reduceIte, zero_mul]
  let G : ℤ[X] := ∑ r ∈ Finset.range (4 * k + 1), monomial r (HG.coeff (2 * r) / (2 : ℤ) ^ (4 * k - r))
  refine ⟨G, ?_, rescale_even_poly_root (4 * k) HG hHG_even hHG_hi hHG_dvd a1 hHG_root⟩
  have hG0 : G.coeff 0 = HG.coeff 0 / (2 : ℤ) ^ (4 * k) := by
    dsimp only [G]; rw [coeff_finset_sum]
    rw [Finset.sum_eq_single 0]
    · rw [coeff_monomial_self]; simp
    · intro b _ hb0; exact coeff_monomial_ne hb0 _
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hHG0 : HG.coeff 0 = N0.coeff 0 ^ 2 := by
    simp only [HG, mul_coeff_zero, coeff_comp_neg_X, hPG_coeff 0, Nat.zero_le, ↓reduceIte,
      pow_zero, one_mul, mul_zero, sq]
  obtain ⟨v, hv_odd, hv_eq⟩ := hN0_const
  rw [hG0, hHG0, hv_eq]
  have hsq : ((2 : ℤ) ^ (2 * k) * v) ^ 2 = (2 : ℤ) ^ (4 * k) * v ^ 2 := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [hsq, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
  exact hv_odd.pow

/-! ### Part 6: ODE Coefficient Extraction & Main Theorem -/

private lemma hatPQ_eval_succ4
    {K : Type*} [Field K]
    (M m : ℕ) (a1 : K) :
    let N : K := ((m + 4 : ℕ) : K)
    let P1 := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 3)).1
    let Q1 := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 3)).2
    let P2 := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 2)).1
    let Q2 := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 2)).2
    let P3 := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 1)).1
    let Q3 := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 1)).2
    let P4 := eval₂ (Int.castRingHom K) a1 (hatPQ M m).1
    let Q4 := eval₂ (Int.castRingHom K) a1 (hatPQ M m).2
    let f2 := 2 * N - 3
    let f3 := (2 * N - 3) * (2 * N - 5)
    let f4 := (2 * N - 3) * (2 * N - 5) * (2 * N - 7)
    eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 4)).1 =
      -(4 * (N - 1)) * a1 * P1
      - f2 * (2 * N - 3) * a1 ^ 2 * P2
      - f2 * (4 * N) * P2
      + f2 * (4 * ((M : K) + 1)) * Q2
      - f3 * (4 * N - 2) * a1 * P3
      + f3 * (4 * ((M : K) + 1)) * a1 * Q3
      - f4 * (2 * (N - (M : K) - 2)) * P4 ∧
    eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 4)).2 =
      -(4 * (N - 1)) * a1 * Q1
      - f2 * (2 * N - 3) * a1 ^ 2 * Q2
      - f2 * (4 * N) * Q2
      + f2 * 6 * P2
      - f3 * (4 * N - 2) * a1 * Q3
      + f3 * 6 * a1 * P3
      - f4 * (2 * (N - (M : K) - 2)) * Q4 := by
  dsimp only [hatPQ]
  constructor <;> (
    simp only [eval₂_sub, eval₂_add, eval₂_neg, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    simp only [eq_intCast, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one])

private lemma ode_coeff_formula
    {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (a1 w : K) (hw : 3 * w ^ 2 = 2 * ((M : K) + 1))
    (B : K[X]) (hB0 : B.coeff 0 = 1)
    (hode :
      let A : K[X] := 1 + C a1 * X + X ^ 2
      let V : K[X] := 2 + C (2 * a1) * X + C (2 * w) * X ^ 2
      8 * X * A ^ 2 * derivative B + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B =
        8 * A - 6 * V) :
    ∀ n : ℕ,
      ((oddFact n : ℤ) : K) * B.coeff n =
        eval₂ (Int.castRingHom K) a1 (hatPQ M n).1 +
          w * eval₂ (Int.castRingHom K) a1 (hatPQ M n).2 := by
  dsimp only at hode
  set A : K[X] := 1 + C a1 * X + X ^ 2
  set V : K[X] := 2 + C (2 * a1) * X + C (2 * w) * X ^ 2
  have hdA : derivative A = C a1 + 2 * X := by
    dsimp only [A]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow, zero_mul, zero_add, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have h1 : 8 * X * A ^ 2 =
      C 8 * X + C (16 * a1) * X ^ 2 + C (8 * a1 ^ 2 + 16) * X ^ 3 +
      C (16 * a1) * X ^ 4 + C 8 * X ^ 5 := by
    dsimp only [A]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have h2 : 8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2 =
      C (-4) + C (4 * a1 ^ 2 + 32 - 24 * w) * X ^ 2 +
      C (40 * a1 - 24 * a1 * w) * X ^ 3 + C (24 - 8 * ((M : K) + 1)) * X ^ 4 := by
    rw [hdA]
    dsimp only [A, V]
    have hwC : C (3 * w ^ 2) = C (2 * ((M : K) + 1)) := congrArg C hw
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one] at hwC ⊢
    linear_combination -4 * X ^ 4 * hwC
  have h3 : 8 * A - 6 * V = C (-4) + C (-4 * a1) * X + C (8 - 12 * w) * X ^ 2 := by
    dsimp only [A, V]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    ring
  rw [h1, h2, h3] at hode
  have hcB : ∀ (c : K) (k n : ℕ),
      (C c * X ^ k * B).coeff n = if n < k then 0 else c * B.coeff (n - k) := by
    intro c k n
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h : n < k
    · simp only [h, show ¬(k ≤ n) by omega, ↓reduceIte, mul_zero]
    · simp only [h, show k ≤ n by omega, ↓reduceIte]
  have hcdB : ∀ (c : K) (k n : ℕ), 1 ≤ k →
      (C c * X ^ k * derivative B).coeff n =
        if n < k then 0 else c * ((n - k + 1 : ℕ) : K) * B.coeff (n - k + 1) := by
    intro c k n hk
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h : n < k
    · simp only [h, show ¬(k ≤ n) by omega, ↓reduceIte, mul_zero]
    · simp only [h, show k ≤ n by omega, ↓reduceIte, coeff_derivative]
      push_cast; ring
  have hrec_all : ∀ n : ℕ,
      (if n < 1 then 0 else 8 * (n : K) * B.coeff n) +
      (if n < 2 then 0 else 16 * a1 * ((n - 1 : ℕ) : K) * B.coeff (n - 1)) +
      (if n < 3 then 0 else (8 * a1 ^ 2 + 16) * ((n - 2 : ℕ) : K) * B.coeff (n - 2)) +
      (if n < 4 then 0 else 16 * a1 * ((n - 3 : ℕ) : K) * B.coeff (n - 3)) +
      (if n < 5 then 0 else 8 * ((n - 4 : ℕ) : K) * B.coeff (n - 4)) +
      (-4 * B.coeff n) +
      (if n < 2 then 0 else (4 * a1 ^ 2 + 32 - 24 * w) * B.coeff (n - 2)) +
      (if n < 3 then 0 else (40 * a1 - 24 * a1 * w) * B.coeff (n - 3)) +
      (if n < 4 then 0 else (24 - 8 * ((M : K) + 1)) * B.coeff (n - 4)) =
      (if n = 0 then (-4 : K) else 0) +
      (if n = 1 then (-4 * a1) else 0) +
      (if n = 2 then (8 - 12 * w) else 0) := by
    intro n
    have h := congrArg (fun p : K[X] => p.coeff n) hode
    simp only [add_mul, coeff_add] at h
    have hx1 : (C (8 : K) * X * derivative B).coeff n = if n < 1 then 0 else 8 * (n : K) * B.coeff n := by
      have := hcdB 8 1 n (by omega)
      simp only [pow_one] at this
      rw [this]; split_ifs with hlt; · rfl
      · congr 2; · exact_mod_cast (by omega : n - 1 + 1 = n)
        · omega
    have hx2 : (C (16 * a1) * X ^ 2 * derivative B).coeff n =
        if n < 2 then 0 else 16 * a1 * ((n - 1 : ℕ) : K) * B.coeff (n - 1) := by
      rw [hcdB _ 2 n (by omega)]; split_ifs with hlt; · rfl
      · congr 2; · exact_mod_cast (by omega : n - 2 + 1 = n - 1)
        · omega
    have hx3 : (C (8 * a1 ^ 2 + 16) * X ^ 3 * derivative B).coeff n =
        if n < 3 then 0 else (8 * a1 ^ 2 + 16) * ((n - 2 : ℕ) : K) * B.coeff (n - 2) := by
      rw [hcdB _ 3 n (by omega)]; split_ifs with hlt; · rfl
      · congr 2; · exact_mod_cast (by omega : n - 3 + 1 = n - 2)
        · omega
    have hx4 : (C (16 * a1) * X ^ 4 * derivative B).coeff n =
        if n < 4 then 0 else 16 * a1 * ((n - 3 : ℕ) : K) * B.coeff (n - 3) := by
      rw [hcdB _ 4 n (by omega)]; split_ifs with hlt; · rfl
      · congr 2; · exact_mod_cast (by omega : n - 4 + 1 = n - 3)
        · omega
    have hx5 : (C (8 : K) * X ^ 5 * derivative B).coeff n =
        if n < 5 then 0 else 8 * ((n - 4 : ℕ) : K) * B.coeff (n - 4) := by
      rw [hcdB _ 5 n (by omega)]; split_ifs with hlt; · rfl
      · congr 2; · exact_mod_cast (by omega : n - 5 + 1 = n - 4)
        · omega
    have hb0 : (C (-4 : K) * B).coeff n = -4 * B.coeff n := by rw [coeff_C_mul]
    have hb2 := hcB (4 * a1 ^ 2 + 32 - 24 * w) 2 n
    have hb3 := hcB (40 * a1 - 24 * a1 * w) 3 n
    have hb4 := hcB (24 - 8 * ((M : K) + 1)) 4 n
    have hr0 : (C (-4 : K)).coeff n = if n = 0 then -4 else 0 := by rw [coeff_C]
    have hr1 : (C (-4 * a1) * X).coeff n = if n = 1 then -4 * a1 else 0 := by
      simpa [pow_one] using coeff_C_mul_X_pow (-4 * a1) 1 n
    have hr2 : (C (8 - 12 * w) * X ^ 2).coeff n = if n = 2 then 8 - 12 * w else 0 :=
      coeff_C_mul_X_pow (8 - 12 * w) 2 n
    rw [hx1, hx2, hx3, hx4, hx5, hb0, hb2, hb3, hb4, hr0, hr1, hr2] at h
    linear_combination h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [oddFact, hatPQ, hB0]
    | 1 =>
      have h1 := hrec_all 1
      simp only [Nat.not_lt_of_ge (by omega : 1 ≤ 1), Nat.reduceLT, ↓reduceIte,
        mul_one, add_zero, zero_add, Nat.cast_one, OfNat.one_ne_ofNat, Nat.one_ne_zero] at h1
      simp only [oddFact, hatPQ, eval₂_neg, eval₂_X, eval₂_zero, mul_zero, add_zero,
        Nat.cast_zero, zero_add, one_mul, Int.cast_one]
      linear_combination (1 / 4 : K) * h1
    | 2 =>
      have hB1 : B.coeff 1 = -a1 := by
        have := ih 1 (by omega)
        simpa [oddFact, hatPQ] using this
      have h2 := hrec_all 2
      simp only [show ¬(2 < 1) by omega, show ¬(2 < 2) by omega, show 2 < 3 by omega,
        show 2 < 4 by omega, show 2 < 5 by omega, ↓reduceIte,
        show (2 : ℕ) - 1 = 1 by omega, show (2 : ℕ) - 2 = 0 by omega,
        hB0, hB1, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        Nat.cast_ofNat, Nat.cast_one, add_zero, zero_add] at h2
      simp [oddFact, hatPQ]
      linear_combination (1 / 4 : K) * h2
    | 3 =>
      have hB1 : B.coeff 1 = -a1 := by simpa [oddFact, hatPQ] using ih 1 (by omega)
      have hB2 : 3 * B.coeff 2 = 3 * a1 ^ 2 - 6 + 3 * w := by
        have := ih 2 (by omega)
        simp [oddFact, hatPQ] at this
        linear_combination this
      have h3 := hrec_all 3
      simp only [show ¬(3 < 1) by omega, show ¬(3 < 2) by omega, show ¬(3 < 3) by omega,
        show 3 < 4 by omega, show 3 < 5 by omega, ↓reduceIte,
        show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega, show (3 : ℕ) - 3 = 0 by omega,
        hB0, hB1, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        Nat.cast_ofNat, Nat.cast_one, add_zero] at h3
      simp [oddFact, hatPQ]
      linear_combination (3 / 4 : K) * h3 - 8 * a1 * hB2
    | m + 4 =>
      set N : ℕ := m + 4
      have hN := hrec_all N
      simp only [show ¬(N < 1) by omega, show ¬(N < 2) by omega, show ¬(N < 3) by omega,
        show ¬(N < 4) by omega, show N ≠ 0 by omega, show N ≠ 1 by omega, show N ≠ 2 by omega,
        ↓reduceIte, add_zero] at hN
      have h5term : (if N < 5 then (0 : K) else 8 * ((N - 4 : ℕ) : K) * B.coeff (N - 4)) =
          8 * ((N - 4 : ℕ) : K) * B.coeff (N - 4) := by
        split_ifs with hlt
        · have hm0 : m = 0 := by omega
          simp [N, hm0]
        · rfl
      rw [h5term] at hN
      have ih1 := ih (m + 3) (by omega)
      have ih2 := ih (m + 2) (by omega)
      have ih3 := ih (m + 1) (by omega)
      have ih4 := ih m (by omega)
      have hN1 : N - 1 = m + 3 := by omega
      have hN2 : N - 2 = m + 2 := by omega
      have hN3 : N - 3 = m + 1 := by omega
      have hN4 : N - 4 = m := by omega
      rw [hN1, hN2, hN3, hN4] at hN
      have hof4 : oddFact N = (2 * (N : ℤ) - 1) * oddFact (m + 3) := by
        dsimp only [N, oddFact]; push_cast; ring
      have hof3 : oddFact (m + 3) = (2 * (N : ℤ) - 3) * oddFact (m + 2) := by
        dsimp only [N, oddFact]; push_cast; ring
      have hof2 : oddFact (m + 2) = (2 * (N : ℤ) - 5) * oddFact (m + 1) := by
        dsimp only [N, oddFact]; push_cast; ring
      have hof1 : oddFact (m + 1) = (2 * (N : ℤ) - 7) * oddFact m := by
        dsimp only [N, oddFact]; push_cast; ring
      have hof4K : ((oddFact N : ℤ) : K) = (2 * (N : K) - 1) * ((oddFact (m + 3) : ℤ) : K) := by
        exact_mod_cast hof4
      have hof3K : ((oddFact (m + 3) : ℤ) : K) = (2 * (N : K) - 3) * ((oddFact (m + 2) : ℤ) : K) := by
        exact_mod_cast hof3
      have hof2K : ((oddFact (m + 2) : ℤ) : K) = (2 * (N : K) - 5) * ((oddFact (m + 1) : ℤ) : K) := by
        exact_mod_cast hof2
      have hof1K : ((oddFact (m + 1) : ℤ) : K) = (2 * (N : K) - 7) * ((oddFact m : ℤ) : K) := by
        exact_mod_cast hof1
      have hev4 := hatPQ_eval_succ4 M m a1
      dsimp only at hev4
      have hPN : eval₂ (Int.castRingHom K) a1 (hatPQ M N).1 =
          eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 4)).1 := rfl
      have hQN : eval₂ (Int.castRingHom K) a1 (hatPQ M N).2 =
          eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 4)).2 := rfl
      rw [hPN, hQN, hev4.1, hev4.2]
      have hm4K : ((m + 4 : ℕ) : K) = (N : K) := rfl
      have hm3 : ((m + 3 : ℕ) : K) = (N : K) - 1 := by dsimp only [N]; push_cast; ring
      have hm2 : ((m + 2 : ℕ) : K) = (N : K) - 2 := by dsimp only [N]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : K) = (N : K) - 3 := by dsimp only [N]; push_cast; ring
      have hm0 : (m : K) = (N : K) - 4 := by dsimp only [N]; push_cast; ring
      rw [hm3, hm2, hm1, hm0] at hN
      set P1K := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 3)).1
      set Q1K := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 3)).2
      set P2K := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 2)).1
      set Q2K := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 2)).2
      set P3K := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 1)).1
      set Q3K := eval₂ (Int.castRingHom K) a1 (hatPQ M (m + 1)).2
      set P4K := eval₂ (Int.castRingHom K) a1 (hatPQ M m).1
      set Q4K := eval₂ (Int.castRingHom K) a1 (hatPQ M m).2
      have hN' : ((oddFact (m + 3) : ℤ) : K) * (
          4 * (2 * (N : K) - 1) * B.coeff N +
          16 * a1 * ((N : K) - 1) * B.coeff (m + 3) +
          (4 * (2 * (N : K) - 3) * a1 ^ 2 + 16 * (N : K) - 24 * w) * B.coeff (m + 2) +
          (16 * (N : K) - 8 - 24 * w) * a1 * B.coeff (m + 1) +
          8 * ((N : K) - (M : K) - 2) * B.coeff m) = 0 := by
        linear_combination ((oddFact (m + 3) : ℤ) : K) * hN
      rw [hof4K]
      linear_combination
        (1 / 4 : K) * hN'
        - 4 * ((N : K) - 1) * a1 * ih1
        - ((2 * (N : K) - 3) * a1 ^ 2 + 4 * (N : K) - 6 * w) * (2 * (N : K) - 3) * ih2
        - ((2 * (N : K) - 3) * a1 ^ 2 + 4 * (N : K) - 6 * w) * B.coeff (m + 2) * hof3K
        - (4 * (N : K) - 2 - 6 * w) * a1 * (2 * (N : K) - 3) * (2 * (N : K) - 5) * ih3
        - (4 * (N : K) - 2 - 6 * w) * a1 * B.coeff (m + 1) * (hof3K + (2 * (N : K) - 3) * hof2K)
        - 2 * ((N : K) - (M : K) - 2) * (2 * (N : K) - 3) * (2 * (N : K) - 5) * (2 * (N : K) - 7) * ih4
        - 2 * ((N : K) - (M : K) - 2) * B.coeff m *
            (hof3K + (2 * (N : K) - 3) * hof2K + (2 * (N : K) - 3) * (2 * (N : K) - 5) * hof1K)
        + 2 * (2 * (N : K) - 3) * Q2K * hw
        + 2 * (2 * (N : K) - 3) * (2 * (N : K) - 5) * a1 * Q3K * hw

/-! ### Main Theorem: Unconditional All-Odd-`M` Closure of `deg A = 2` -/

theorem eq83_degA2_odd_impossible
    {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM_odd : Odd M) (hM_ge : 3 ≤ M)
    (a1 w : K) (hw : 3 * w ^ 2 = 2 * ((M : K) + 1))
    (B : K[X]) (hB0 : B.coeff 0 = 1) (hBdeg : B.natDegree ≤ M - 2) :
    let A : K[X] := 1 + C a1 * X + X ^ 2
    let V : K[X] := 2 + C (2 * a1) * X + C (2 * w) * X ^ 2
    8 * X * A ^ 2 * derivative B + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B ≠
      8 * A - 6 * V := by
  intro A V hode
  have hrec := ode_coeff_formula M a1 w hw B hB0 hode
  have hBM : B.coeff M = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hrootM : eval₂ (Int.castRingHom K) a1 (hatPQ M M).1 +
      w * eval₂ (Int.castRingHom K) a1 (hatPQ M M).2 = 0 := by
    have := hrec M; rw [hBM, mul_zero] at this; exact this.symm
  have hinvM := hatPQ_invariants M hM_odd M
  obtain ⟨F, hF_deg, hF_lead, hF_low, hF_root⟩ :=
    odd_poly_norm_root M M hM_odd hM_odd (by omega) (hatPQ M M).1 (hatPQ M M).2
      hinvM.1 hinvM.2.1
      (fun j hj hpar => by
        have h := hinvM.2.2.1 j hj hpar
        have hMmod : M % 2 = 1 := Nat.odd_iff.mp hM_odd
        have heP : eP M j = (M - j) / 4 + 1 := by simp [eP, hMmod]
        rw [heP] at h; exact h)
      a1 w hw hrootM
  have hchoose : ∃ k : ℕ, 4 * k > M - 2 ∧ (4 * k = M - 1 ∨ 4 * k = M + 1) := by
    obtain ⟨t, ht⟩ := hM_odd
    by_cases ht2 : t % 2 = 0
    · exact ⟨t / 2, by omega, Or.inl (by omega)⟩
    · exact ⟨(t + 1) / 2, by omega, Or.inr (by omega)⟩
  obtain ⟨k, hk_gt, hk_eq⟩ := hchoose
  have hB4k : B.coeff (4 * k) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hroot4k : eval₂ (Int.castRingHom K) a1 (hatPQ M (4 * k)).1 +
      w * eval₂ (Int.castRingHom K) a1 (hatPQ M (4 * k)).2 = 0 := by
    have := hrec (4 * k); rw [hB4k, mul_zero] at this; exact this.symm
  have hinv4k := hatPQ_invariants M hM_odd (4 * k)
  obtain ⟨G, hG_const, hG_root⟩ :=
    mul4_poly_norm_root M k hM_odd (hatPQ M (4 * k)).1 (hatPQ M (4 * k)).2
      (fun j hj => hinv4k.1 j (by omega))
      (fun j hj hpar => (hinv4k.2.2.1 j hj (by omega)).1)
      (fun j hj hpar => by
        by_cases hlt : j < 4 * k
        · exact (hinv4k.2.2.1 j hlt (by omega)).2
        · have heq : j = 4 * k := by omega
          subst heq; simp [hinv4k.2.1.2])
      (by simpa [Nat.mul_div_right k (by norm_num : 0 < 4)] using hinv4k.2.2.2 (by omega))
      a1 w hw hroot4k
  exact no_common_root_of_mod2_monomial_and_unit_const F G M (by omega)
    hF_deg hF_lead hF_low hG_const (a1 ^ 4 / 2) hF_root hG_root

end JC2.Wave8DegA2

#print axioms JC2.Wave8DegA2.eq83_factorization_to_linear_ode
#print axioms JC2.Wave8DegA2.eq83_degA2_odd_impossible
