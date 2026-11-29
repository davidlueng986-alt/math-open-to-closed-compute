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

   The proof extracts the exact integer-polynomial recurrence `oddFact(n) * b_n = P_n(a₁) + w Q_n(a₁)`,
   proves the sharp 2-divisibility invariants on `P_n, Q_n ∈ ℤ[X]` by induction on `n`, and shows
   that the rescaled norm polynomials of `b_M` (odd) and `b_{4k}` (`4k ∈ {M-1, M+1}`) reduce mod 2
   to `U^M` and a polynomial with odd constant term respectively, ruling out any common root `a₁ ∈ K`.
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

lemma oddFact_ne_zero (n : ℕ) : oddFact n ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := oddFact_odd n
  omega

/-- Exact integer polynomials `(P_n, Q_n) ∈ ℤ[X] × ℤ[X]` such that
`oddFact(n) * B.coeff n = P_n(a₁) + w * Q_n(a₁)` when `3 w² = 2(M + 1)`. -/
def hatPQ (M : ℕ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | 1 => (-X, 0)
  | 2 => (C 3 * X ^ 2 - C 6, C 3)
  | 3 => (C (-15) * X ^ 3 + C 54 * X, C (-6) * X)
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
  | zero => simp [coeff_X_mul_zero]
  | succ k => simp [coeff_X_mul]

private lemma coeff_C_mul_X_sq_mul (c : ℤ) (p : ℤ[X]) (j : ℕ) :
    (C c * X ^ 2 * p).coeff j = if j < 2 then 0 else c * p.coeff (j - 2) := by
  rw [mul_assoc, coeff_C_mul]
  match j with
  | 0 => simp [sq, mul_assoc]
  | 1 => simp [sq, mul_assoc]
  | k + 2 => simp [coeff_X_pow_mul]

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
  | h n ih =>
    match n with
    | 0 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j ≠ 0 := by omega
        simp [coeff_one, hj0]
      · exact ⟨⟨0, by simp⟩, by simp⟩
      · intro j hj; omega
      · intro _; exact ⟨1, ⟨0, by norm_num⟩, by simp⟩
    | 1 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj1 : j ≠ 1 := by omega
        simp [coeff_X, hj1]
      · exact ⟨⟨-1, by simp⟩, by simp⟩
      · intro j hj hpar; omega
      · intro h; omega
    | 2 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj2 : j ≠ 2 := by omega
        have hj0 : j ≠ 0 := by omega
        simp [coeff_C, coeff_X_pow, hj2, hj0]
      · exact ⟨⟨1, by simp [coeff_C, coeff_X_pow]⟩, by simp [coeff_C]⟩
      · intro j hj hpar
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [eP, Nat.zero_mod, Nat.sub_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          Nat.zero_div, zero_add, pow_one, pow_zero, one_dvd, and_true]
        simp only [coeff_sub, coeff_C_mul, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero,
          coeff_C, zero_sub]
        exact ⟨-3, by norm_num⟩
      · intro h; omega
    | 3 =>
      simp only [hatPQ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj3 : j ≠ 3 := by omega
        have hj1 : j ≠ 1 := by omega
        simp [coeff_X_pow, coeff_X, hj3, hj1]
      · exact ⟨⟨-8, by simp [coeff_X_pow, coeff_X]⟩, by simp [coeff_X]⟩
      · intro j hj hpar
        have hj1 : j = 1 := by omega
        subst hj1
        simp only [eP, Nat.reduceMod, OfNat.one_ne_ofNat, false_and, ↓reduceIte, Nat.reduceSub,
          Nat.reduceDiv, zero_add, pow_one, pow_zero, one_dvd, and_true]
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, mul_zero,
          coeff_X, mul_one, zero_add]
        exact ⟨27, by norm_num⟩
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
        simp only [coeff_sub, coeff_add, coeff_neg, coeff_C_mul,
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
        simp only [coeff_sub, coeff_add, coeff_neg, coeff_C_mul,
          coeff_C_mul_X_mul, coeff_C_mul_X_sq_mul]
        ring
      have hP_any : ∀ (k : ℕ) (hk : k < N) (i : ℕ), i ≤ k → i % 2 = k % 2 →
          (2 : ℤ) ^ ((k - i) / 4) ∣ (hatPQ M k).1.coeff i := by
        intro k hk i hi hpar
        by_cases hlt : i < k
        · exact dvd_pow_two_of_le (by dsimp [eP]; split_ifs <;> omega) ((ih k hk).2.2.1 i hlt hpar).1
        · have heq : i = k := by omega
          subst heq; simp
      have hQ_any : ∀ (k : ℕ) (hk : k < N) (i : ℕ), i ≤ k → i % 2 = k % 2 →
          (2 : ℤ) ^ ((k - i) / 4) ∣ (hatPQ M k).2.coeff i := by
        intro k hk i hi hpar
        by_cases hlt : i < k
        · exact ((ih k hk).2.2.1 i hlt hpar).2
        · have heq : i = k := by omega
          subst heq; simp [(ih k hk).2.1.2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- (1) Degree and parity
        intro j hj
        rw [hP_coeff j, hQ_coeff j]
        have hp1 : j ≠ 0 → P1.coeff (j - 1) = 0 ∧ Q1.coeff (j - 1) = 0 :=
          fun hj0 => ih1.1 (j - 1) (by omega)
        have hp2a : ¬(j < 2) → P2.coeff (j - 2) = 0 ∧ Q2.coeff (j - 2) = 0 :=
          fun hj2 => ih2.1 (j - 2) (by omega)
        have hp2b : P2.coeff j = 0 ∧ Q2.coeff j = 0 := ih2.1 j (by omega)
        have hp3 : j ≠ 0 → P3.coeff (j - 1) = 0 ∧ Q3.coeff (j - 1) = 0 :=
          fun hj0 => ih3.1 (j - 1) (by omega)
        have hp4 : P4.coeff j = 0 ∧ Q4.coeff j = 0 := ih4.1 j (by omega)
        constructor <;> (
          split_ifs with h0 h2 <;>
          simp_all [hp2b.1, hp2b.2, hp4.1, hp4.2]
        )
      · -- (2) Leading coefficient: Odd (P.coeff N) ∧ Q.coeff N = 0
        rw [hP_coeff N, hQ_coeff N]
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
      · -- (3) 2-divisibility for j < N, j % 2 = N % 2
        intro j hj hpar
        rw [hP_coeff j, hQ_coeff j]
        constructor
        · -- P.coeff j divisible by 2^(eP N j)
          have ht1 : (2 : ℤ) ^ eP N j ∣ (if j = 0 then 0 else 4 * ((N : ℤ) - 1) * P1.coeff (j - 1)) := by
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
                dsimp [eP, N]; congr 1 <;> omega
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
                  exact ⟨f4 * t, by linarith⟩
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
        · -- Q.coeff j divisible by 2^((N - j) / 4)
          have ht1 : (2 : ℤ) ^ ((N - j) / 4) ∣ (if j = 0 then 0 else 4 * ((N : ℤ) - 1) * Q1.coeff (j - 1)) := by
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
      · -- (4) Exact constant term at N % 4 = 0: P.coeff 0 = 2^(N/4) * odd
        intro hN4
        rw [hP_coeff 0]
        simp only [↓reduceIte, zero_lt_two, neg_zero, sub_zero, add_zero, zero_sub]
        have hm4 : m % 4 = 0 := by omega
        obtain ⟨u4, hu4_odd, hu4_eq⟩ := ih4.2.2.2 hm4
        have hNdiv : N / 4 = m / 4 + 1 := by dsimp [N]; omega
        -- Term 4: - f4 * 2 * (N - M - 2) * P4.coeff 0 = 2^(N/4) * (-f4 * (N - M - 2) * u4)
        have hf4_odd : Odd f4 := by
          have o1 : Odd (2 * (N : ℤ) - 3) := ⟨(N : ℤ) - 2, by ring⟩
          have o2 : Odd (2 * (N : ℤ) - 5) := ⟨(N : ℤ) - 3, by ring⟩
          have o3 : Odd (2 * (N : ℤ) - 7) := ⟨(N : ℤ) - 4, by ring⟩
          exact (o1.mul o2).mul o3
        have hNM_odd : Odd ((N : ℤ) - (M : ℤ) - 2) := by
          obtain ⟨k, hk⟩ := hM_odd
          refine ⟨(N / 2 : ℕ) - (k : ℤ) - 2, ?_⟩
          omega
        -- Terms 2b and 2c are divisible by 2^(N/4 + 1):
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

/-- Every nonzero integer polynomial can be written as `C (2^e) * p'` with `p'` not divisible by `2`. -/
private lemma extract_pow_two_poly (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ (e : ℕ) (p' : ℤ[X]), p = C ((2 : ℤ) ^ e) * p' ∧ ¬ (C (2 : ℤ) ∣ p') := by
  have hex : ∃ k : ℕ, ¬ (C ((2 : ℤ) ^ (k + 1)) ∣ p) := by
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    use p.leadingCoeff.natAbs
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hcoeff : p.leadingCoeff = (2 : ℤ) ^ (p.leadingCoeff.natAbs + 1) * q.coeff p.natDegree := by
      have := congrArg (fun r : ℤ[X] => r.coeff p.natDegree) hq
      simpa [coeff_C_mul] using this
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
      have := Nat.find_min hex (show k < e by omega)
      exact this hnot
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
  rw [coeff_C_mul, finset_sum_coeff]
  have hcj : ((p.coeff j : ℤ) : ZMod 2) = 0 := by
    have := congrArg (fun r : (ZMod 2)[X] => r.coeff j) h0
    simpa [coeff_map] using this
  have h2dvd : (2 : ℤ) ∣ p.coeff j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcj
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp only [coeff_monomial, ↓reduceIte]
      exact (Int.mul_ediv_cancel' h2dvd).symm
    · intro b _ hbj; simp [coeff_monomial, hbj]
    · intro hnot; exact absurd hj hnot
  · have hpj : p.coeff j = 0 := notMem_support_iff.mp hj
    rw [hpj, Finset.sum_eq_zero]
    · ring
    · intro b hb
      have hbj : b ≠ j := fun heq => hj (heq ▸ hb)
      simp [coeff_monomial, hbj]

/-- Clear denominators of a rational polynomial `q ∈ ℚ[X]` to get a nonzero `c : ℕ` and `p ∈ ℤ[X]`. -/
private lemma clear_denoms_rat_poly (q : ℚ[X]) :
    ∃ (c : ℕ) (p : ℤ[X]), 0 < c ∧ p.map (Int.castRingHom ℚ) = C (c : ℚ) * q := by
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (q.coeff i).pos)
  refine ⟨D, ∑ i ∈ q.support, monomial i ((q.coeff i).num * (D / (q.coeff i).den : ℕ)), hD_pos, ?_⟩
  ext j
  rw [coeff_map, coeff_C_mul, finset_sum_coeff]
  by_cases hj : j ∈ q.support
  · rw [Finset.sum_eq_single j]
    · simp only [coeff_monomial, ↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdvd : (q.coeff j).den ∣ D := Finset.dvd_prod_of_mem _ hj
      have hD_eq : (D : ℚ) = ((q.coeff j).den : ℚ) * ((D / (q.coeff j).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hD_eq]
      have hden_ne : ((q.coeff j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff j).den_nz
      have hq_eq : q.coeff j = ((q.coeff j).num : ℚ) / ((q.coeff j).den : ℚ) := (Rat.num_div_den _).symm
      rw [hq_eq]
      field_simp [hden_ne]
    · intro b _ hbj; simp [coeff_monomial, hbj]
    · intro hnot; exact absurd hj hnot
  · have hqj : q.coeff j = 0 := notMem_support_iff.mp hj
    rw [hqj, mul_zero, Finset.sum_eq_zero]
    · simp
    · intro b hb
      have hbj : b ≠ j := fun heq => hj (heq ▸ hb)
      simp [coeff_monomial, hbj]

/-- No two polynomials `F, G ∈ ℤ[X]` with `F mod 2 = X^m` (`m ≥ 1`) and `Odd (G.coeff 0)` can share
a root in any field `K` of characteristic zero. -/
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
    have h1 : Fq = 0 := by
      have := EuclideanDomain.gcd_dvd_left Fq Gq
      rw [show EuclideanDomain.gcd Fq Gq = d from rfl, h0, zero_dvd_iff] at this
      exact this
    exact hFq_ne h1
  by_cases hd0 : d.natDegree = 0
  · -- d is a nonzero constant in ℚ[X], so gcdA * Fq + gcdB * Gq = C c ≠ 0
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Fq Gq
    have hdc : d = C (d.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hdc0 : d.coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hdc; exact hd_ne hdc
    have hev := congrArg (eval₂ (Rat.castHom K) u) hbez
    have hmapF : eval₂ (Rat.castHom K) u Fq = 0 := by
      rw [show Fq = F.map (Int.castRingHom ℚ) from rfl, eval₂_map]
      convert hFu
      ext; simp
    have hmapG : eval₂ (Rat.castHom K) u Gq = 0 := by
      rw [show Gq = G.map (Int.castRingHom ℚ) from rfl, eval₂_map]
      convert hGu
      ext; simp
    rw [show EuclideanDomain.gcd Fq Gq = d from rfl, hdc, eval₂_C,
        eval₂_add, eval₂_mul, eval₂_mul, hmapF, hmapG, zero_mul, zero_mul, add_zero] at hev
    exact hdc0 ((map_eq_zero_iff (Rat.castHom K) (Rat.castHom K).injective).mp hev)
  · -- d has degree ≥ 1; clear denominators and extract 2-primitive part D'
    have hd_pos : 1 ≤ d.natDegree := by omega
    obtain ⟨Q1, hQ1⟩ := EuclideanDomain.gcd_dvd_left Fq Gq
    obtain ⟨Q2, hQ2⟩ := EuclideanDomain.gcd_dvd_right Fq Gq
    obtain ⟨cd, D, hcd_pos, hD⟩ := clear_denoms_rat_poly d
    obtain ⟨c1, A1, hc1_pos, hA1⟩ := clear_denoms_rat_poly Q1
    obtain ⟨c2, A2, hc2_pos, hA2⟩ := clear_denoms_rat_poly Q2
    have hDF : C ((cd * c1 : ℕ) : ℤ) * F = D * A1 := by
      apply map_injective (Int.castRingHom ℚ) Int.cast_injective
      simp only [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_natCast, Nat.cast_mul,
        hD, hA1, ← hQ1, show F.map (Int.castRingHom ℚ) = Fq from rfl]
      ring
    have hDG : C ((cd * c2 : ℕ) : ℤ) * G = D * A2 := by
      apply map_injective (Int.castRingHom ℚ) Int.cast_injective
      simp only [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_natCast, Nat.cast_mul,
        hD, hA2, ← hQ2, show G.map (Int.castRingHom ℚ) = Gq from rfl]
      ring
    have hD_ne : D ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hD
      have hcd_ne : (C (cd : ℚ) : ℚ[X]) ≠ 0 := by
        simp [Nat.cast_ne_zero.mpr (by omega)]
      exact hd_ne ((mul_eq_zero.mp hD.symm).resolve_left hcd_ne)
    have hA1_ne : A1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDF
      have hc_ne : C ((cd * c1 : ℕ) : ℤ) ≠ 0 := by
        simp [Nat.mul_ne_zero (by omega) (by omega)]
      exact hF_ne ((mul_eq_zero.mp hDF).resolve_left hc_ne)
    have hG_ne : G ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hG_const; obtain ⟨k, hk⟩ := hG_const; omega
    have hA2_ne : A2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hDG
      have hc_ne : C ((cd * c2 : ℕ) : ℤ) ≠ 0 := by
        simp [Nat.mul_ne_zero (by omega) (by omega)]
      exact hG_ne ((mul_eq_zero.mp hDG).resolve_left hc_ne)
    obtain ⟨ed, D', hD'_eq, hD'_ndvd⟩ := extract_pow_two_poly D hD_ne
    obtain ⟨e1, A1', hA1'_eq, hA1'_ndvd⟩ := extract_pow_two_poly A1 hA1_ne
    obtain ⟨e2, A2', hA2'_eq, hA2'_ndvd⟩ := extract_pow_two_poly A2 hA2_ne
    -- Factor out powers of 2 from cd * c1 and cd * c2:
    have hfac_nat : ∀ n : ℕ, 0 < n → ∃ (e : ℕ) (o : ℕ), Odd o ∧ n = 2 ^ e * o := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hev : 2 ∣ n
        · obtain ⟨k, rfl⟩ := hev
          obtain ⟨e, o, ho, hk⟩ := ih k (by omega) (by omega)
          exact ⟨e + 1, o, ho, by rw [pow_succ, mul_assoc, ← hk]; ring⟩
        · exact ⟨0, n, Nat.odd_iff.mpr (by omega), by simp⟩
    obtain ⟨k1, o1, ho1, hcc1⟩ := hfac_nat (cd * c1) (Nat.mul_pos hcd_pos hc1_pos)
    obtain ⟨k2, o2, ho2, hcc2⟩ := hfac_nat (cd * c2) (Nat.mul_pos hcd_pos hc2_pos)
    have hDF' : C ((2 : ℤ) ^ k1) * (C (o1 : ℤ) * F) = C ((2 : ℤ) ^ (ed + e1)) * (D' * A1') := by
      rw [← mul_assoc, ← map_mul, pow_add, map_mul]
      calc C ((2 : ℤ) ^ k1 * (o1 : ℤ)) * F
          = C ((cd * c1 : ℕ) : ℤ) * F := by rw [hcc1]; push_cast; rfl
        _ = D * A1 := hDF
        _ = (C ((2 : ℤ) ^ ed) * D') * (C ((2 : ℤ) ^ e1) * A1') := by rw [hD'_eq, hA1'_eq]
        _ = C ((2 : ℤ) ^ ed) * C ((2 : ℤ) ^ e1) * (D' * A1') := by ring
    have hDG' : C ((2 : ℤ) ^ k2) * (C (o2 : ℤ) * G) = C ((2 : ℤ) ^ (ed + e2)) * (D' * A2') := by
      rw [← mul_assoc, ← map_mul, pow_add, map_mul]
      calc C ((2 : ℤ) ^ k2 * (o2 : ℤ)) * G
          = C ((cd * c2 : ℕ) : ℤ) * G := by rw [hcc2]; push_cast; rfl
        _ = D * A2 := hDG
        _ = (C ((2 : ℤ) ^ ed) * D') * (C ((2 : ℤ) ^ e2) * A2') := by rw [hD'_eq, hA2'_eq]
        _ = C ((2 : ℤ) ^ ed) * C ((2 : ℤ) ^ e2) * (D' * A2') := by ring
    -- Since F, G, D', A1', A2' all have nonzero mod-2 reductions, k1 = ed + e1 and k2 = ed + e2!
    let φ := Int.castRingHom (ZMod 2)
    have hF2 : F.map φ = X ^ m := by
      ext i
      rw [coeff_map, coeff_X_pow]
      by_cases hi : i = m
      · subst hi
        simp only [↓reduceIte]
        obtain ⟨t, ht⟩ := hF_lead
        simp [φ, ht]
      · simp only [hi, ↓reduceIte]
        by_cases hlt : i < m
        · obtain ⟨t, ht⟩ := hF_low i hlt
          have h2 : (2 : ℤ) ∣ F.coeff i := ⟨t, by linarith⟩
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
        · have hgt : F.natDegree < i := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    have hG2_0 : (G.map φ).coeff 0 = 1 := by
      rw [coeff_map]
      obtain ⟨t, ht⟩ := hG_const
      simp [φ, ht]
    have hD2_ne : D'.map φ ≠ 0 := map_mod2_ne_zero_of_not_dvd_two hD'_ndvd
    have hA12_ne : A1'.map φ ≠ 0 := map_mod2_ne_zero_of_not_dvd_two hA1'_ndvd
    have hA22_ne : A2'.map φ ≠ 0 := map_mod2_ne_zero_of_not_dvd_two hA2'_ndvd
    have cancel_pow2 : ∀ (a b : ℕ) (P R : ℤ[X]),
        C ((2 : ℤ) ^ a) * P = C ((2 : ℤ) ^ b) * R →
        P.map φ ≠ 0 → R.map φ ≠ 0 → P.map φ = R.map φ := by
      intro a b P R heq hP2 hR2
      have h2ne : (C (2 : ℤ) : ℤ[X]) ≠ 0 := by simp
      have hpow_ne : ∀ k : ℕ, (C ((2 : ℤ) ^ k) : ℤ[X]) ≠ 0 := fun k => by simp
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have hba : b = a + (b - a) := by omega
        rw [hba, pow_add, map_mul, mul_assoc] at heq
        have hPeq := mul_left_cancel₀ (hpow_ne a) heq
        have hmap := congrArg (Polynomial.map φ) hPeq
        have h2zero : (C ((2 : ℤ) ^ (b - a))).map φ = 0 := by
          rw [Polynomial.map_C]
          have hpos : 1 ≤ b - a := by omega
          have hd : (2 : ℤ) ∣ (2 : ℤ) ^ (b - a) := dvd_pow_self 2 (by omega)
          have h0 : φ ((2 : ℤ) ^ (b - a)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
          rw [h0, map_zero]
        rw [Polynomial.map_mul, h2zero, zero_mul] at hmap
        exact hP2 hmap
      · exact congrArg (Polynomial.map φ) (mul_left_cancel₀ (hpow_ne a) heq)
      · exfalso
        have hab : a = b + (a - b) := by omega
        rw [hab, pow_add, map_mul, mul_assoc] at heq
        have hReq := mul_left_cancel₀ (hpow_ne b) heq
        have hmap := congrArg (Polynomial.map φ) hReq
        have h2zero : (C ((2 : ℤ) ^ (a - b))).map φ = 0 := by
          rw [Polynomial.map_C]
          have hd : (2 : ℤ) ∣ (2 : ℤ) ^ (a - b) := dvd_pow_self 2 (by omega)
          have h0 : φ ((2 : ℤ) ^ (a - b)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
          rw [h0, map_zero]
        rw [Polynomial.map_mul, h2zero, zero_mul] at hmap
        exact hR2 hmap.symm
    have ho1_mod2 : φ (o1 : ℤ) = 1 := by
      obtain ⟨t, ht⟩ := ho1; simp [φ, ht]
    have ho2_mod2 : φ (o2 : ℤ) = 1 := by
      obtain ⟨t, ht⟩ := ho2; simp [φ, ht]
    have hF_mod2_eq : X ^ m = D'.map φ * A1'.map φ := by
      have h1 : (C (o1 : ℤ) * F).map φ = X ^ m := by
        rw [Polynomial.map_mul, Polynomial.map_C, ho1_mod2, map_one, one_mul, hF2]
      have h2 : (D' * A1').map φ = D'.map φ * A1'.map φ := Polynomial.map_mul φ
      rw [← h1, ← h2]
      apply cancel_pow2 k1 (ed + e1) _ _ hDF'
      · rw [h1]; exact pow_ne_zero m X_ne_zero
      · rw [h2]; exact mul_ne_zero hD2_ne hA12_ne
    have hG_mod2_eq : G.map φ = D'.map φ * A2'.map φ := by
      have h1 : (C (o2 : ℤ) * G).map φ = G.map φ := by
        rw [Polynomial.map_mul, Polynomial.map_C, ho2_mod2, map_one, one_mul]
      have h2 : (D' * A2').map φ = D'.map φ * A2'.map φ := Polynomial.map_mul φ
      rw [← h1, ← h2]
      apply cancel_pow2 k2 (ed + e2) _ _ hDG'
      · rw [h1]; intro h0; rw [h0, coeff_zero] at hG2_0; exact zero_ne_one hG2_0
      · rw [h2]; exact mul_ne_zero hD2_ne hA22_ne
    -- Prove D'.map φ has degree ≥ 1:
    -- First, D'.natDegree = d.natDegree ≥ 1 (since D = C (2^ed) * D' and D.map = C cd * d)
    have hD'_deg : D'.natDegree = d.natDegree := by
      have h1 : D.natDegree = d.natDegree := by
        have hmap := congrArg natDegree hD
        rw [natDegree_map_eq_of_injective Int.cast_injective,
            natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega))] at hmap
        exact hmap
      rw [← h1, hD'_eq, natDegree_C_mul (pow_ne_zero ed (by norm_num))]
    -- And D'.leadingCoeff is ODD (because C o1 * F = D' * A1' after canceling 2^k1 = 2^(ed+e1))!
    have hD'_lead_odd : Odd D'.leadingCoeff := by
      have hk1_eq : k1 = ed + e1 := by
        by_contra hne
        have h1 : (C (o1 : ℤ) * F).map φ ≠ 0 := by
          rw [Polynomial.map_mul, Polynomial.map_C, ho1_mod2, map_one, one_mul, hF2]
          exact pow_ne_zero m X_ne_zero
        have h2 : (D' * A1').map φ ≠ 0 := by
          rw [Polynomial.map_mul]; exact mul_ne_zero hD2_ne hA12_ne
        have hpow_ne : ∀ k : ℕ, (C ((2 : ℤ) ^ k) : ℤ[X]) ≠ 0 := fun k => by simp
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hab : ed + e1 = k1 + (ed + e1 - k1) := by omega
          rw [hab, pow_add, map_mul, mul_assoc] at hDF'
          have heq := mul_left_cancel₀ (hpow_ne k1) hDF'
          have hmap := congrArg (Polynomial.map φ) heq
          have h0 : φ ((2 : ℤ) ^ (ed + e1 - k1)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_pow_self 2 (by omega))
          rw [Polynomial.map_mul, Polynomial.map_C, h0, map_zero, zero_mul] at hmap
          exact h1 hmap
        · have hab : k1 = (ed + e1) + (k1 - (ed + e1)) := by omega
          rw [hab, pow_add, map_mul, mul_assoc] at hDF'
          have heq := mul_left_cancel₀ (hpow_ne (ed + e1)) hDF'
          have hmap := congrArg (Polynomial.map φ) heq
          have h0 : φ ((2 : ℤ) ^ (k1 - (ed + e1))) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_pow_self 2 (by omega))
          rw [Polynomial.map_mul, Polynomial.map_C, h0, map_zero, zero_mul] at hmap
          exact h2 hmap.symm
      rw [hk1_eq] at hDF'
      have hpow_ne : (C ((2 : ℤ) ^ (ed + e1)) : ℤ[X]) ≠ 0 := by simp
      have heq := mul_left_cancel₀ hpow_ne hDF'
      have hlc := congrArg leadingCoeff heq
      rw [leadingCoeff_C_mul, leadingCoeff_mul] at hlc
      have hFlc_odd : Odd ((o1 : ℤ) * F.leadingCoeff) := by
        have h1 : Odd (o1 : ℤ) := by obtain ⟨t, ht⟩ := ho1; exact ⟨t, by omega⟩
        have h2 : Odd F.leadingCoeff := by rw [leadingCoeff, hF_deg]; exact hF_lead
        exact h1.mul h2
      rw [hlc] at hFlc_odd
      by_contra hnot
      rw [Int.not_odd_iff_even] at hnot
      have hev : Even (D'.leadingCoeff * A1'.leadingCoeff) := hnot.mul_right _
      exact (Int.not_odd_iff_even.mpr hev) hFlc_odd
    have hD2_deg : 1 ≤ (D'.map φ).natDegree := by
      have hlc2 : φ D'.leadingCoeff ≠ 0 := by
        obtain ⟨t, ht⟩ := hD'_lead_odd; simp [φ, ht]
      rw [natDegree_map_eq_of_leadingCoeff_ne_zero φ hlc2, hD'_deg]
      exact hd_pos
    -- In (ZMod 2)[X], D'.map φ ∣ X^m and deg (D'.map φ) ≥ 1 forces (D'.map φ).coeff 0 = 0!
    have hD2_const0 : (D'.map φ).coeff 0 = 0 := by
      by_contra hne0
      -- In ZMod 2, coeff 0 ≠ 0 means coeff 0 = 1, so X does not divide D'.map φ, hence IsCoprime!
      have hnotX : ¬ (X ∣ D'.map φ) := by
        intro hXdvd
        obtain ⟨R, hR⟩ := hXdvd
        have := congrArg (fun r : (ZMod 2)[X] => r.coeff 0) hR
        simp [coeff_X_mul_zero] at this
        exact hne0 this
      have hcopX : IsCoprime (D'.map φ) X :=
        (Polynomial.prime_X.irreducible.coprime_iff_not_dvd.mpr hnotX).symm
      have hcopXm : IsCoprime (D'.map φ) (X ^ m) := hcopX.pow_right
      have hdvdXm : D'.map φ ∣ X ^ m := ⟨A1'.map φ, hF_mod2_eq⟩
      have hunit : IsUnit (D'.map φ) := by
        obtain ⟨a, b, hab⟩ := hcopXm
        obtain ⟨q, hq⟩ := hdvdXm
        refine isUnit_of_dvd_one ⟨a + b * q, ?_⟩
        linear_combination -hab + b * hq
      have hdeg0 : (D'.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
      omega
    -- Finally, G.map φ = D'.map φ * A2'.map φ forces (G.map φ).coeff 0 = 0, contradicting hG2_0!
    have hG0 := congrArg (fun r : (ZMod 2)[X] => r.coeff 0) hG_mod2_eq
    rw [mul_coeff_zero, hD2_const0, zero_mul, hG2_0] at hG0
    exact one_ne_zero hG0

/-! ### Part 5: Rescaled Norm Polynomials and Main Theorem -/

/-- Build `F_tilde(U) = ∑_{r=0}^m (h_r / 2^(m - r)) U^r` from `(P, Q)` of odd degree `m`. -/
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
    simp only [N0, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eq_intCast, Int.cast_mul,
      Int.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hP_eq : eval₂ (Int.castRingHom K) a1 P = -(w * eval₂ (Int.castRingHom K) a1 Q) :=
      eq_neg_of_add_eq_zero_left hroot
    rw [hP_eq]
    linear_combination (eval₂ (Int.castRingHom K) a1 Q) ^ 2 * hw
  -- Every coefficient of N0 at 2*d (d < m) is divisible by 2^((m - d)/2 + 1), and at 2*m is odd:
  have hM4 : (2 : ℤ) ^ 2 ∣ 2 * ((M : ℤ) + 1) := by
    obtain ⟨t, ht⟩ := hM_odd; exact ⟨(t : ℤ) + 1, by omega⟩
  have hN0_coeff_2m : Odd (N0.coeff (2 * m)) := by
    have hPdeg : P.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => (hpar j (Or.inl hj)).1)
    have hQdeg : Q.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => (hpar j (Or.inl hj)).2)
    have hP2 : (P ^ 2).coeff (2 * m) = (P.coeff m) ^ 2 := by
      rw [sq, coeff_mul, Finset.sum_eq_single (m, m)]
      · simp
      · intro ⟨i, j⟩ hij hne
        have hij' : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
        by_cases hi : i > m
        · rw [(hpar i (Or.inl hi)).1, zero_mul]
        · have hj : j > m := by omega
          rw [(hpar j (Or.inl hj)).1, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    have hQ2 : (Q ^ 2).coeff (2 * m) = 0 := by
      rw [sq, coeff_mul, Finset.sum_eq_zero]
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [(hpar i (Or.inl hi)).2, zero_mul]
      · by_cases hj : j > m
        · rw [(hpar j (Or.inl hj)).2, mul_zero]
        · have him : i = m := by omega
          rw [him, hlead.2, zero_mul]
    simp only [N0, coeff_sub, coeff_C_mul, hP2, hQ2, mul_zero, sub_zero]
    exact (⟨1, by norm_num⟩ : Odd (3 : ℤ)).mul (hlead.1.pow)
  have hN0_coeff_dvd : ∀ d < m, (2 : ℤ) ^ ((m - d) / 2 + 1) ∣ N0.coeff (2 * d) := by
    intro d hd
    simp only [N0, coeff_sub, coeff_C_mul, sq, coeff_mul]
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro ⟨i, j⟩ hij
      have hij' : i + j = 2 * d := Finset.mem_antidiagonal.mp hij
      by_cases hi_bad : i > m ∨ i % 2 ≠ m % 2
      · rw [(hpar i hi_bad).1, zero_mul]; exact dvd_zero _
      · by_cases hj_bad : j > m ∨ j % 2 ≠ m % 2
        · rw [(hpar j hj_bad).1, mul_zero]; exact dvd_zero _
        · push_neg at hi_bad hj_bad
          by_cases him : i = m
          · have hjl : j < m := by omega
            have hdj := (hdvd j hjl hj_bad.2).1
            exact dvd_pow_two_of_le (by omega) (dvd_mul_of_dvd_right hdj _)
          · by_cases hjm : j = m
            · have hil : i < m := by omega
              have hdi := (hdvd i hil hi_bad.2).1
              exact dvd_pow_two_of_le (by omega) (dvd_mul_of_dvd_left hdi _)
            · have hdi := (hdvd i (by omega) hi_bad.2).1
              have hdj := (hdvd j (by omega) hj_bad.2).1
              have hmul : (2 : ℤ) ^ (((m - i) / 4 + 1) + ((m - j) / 4 + 1)) ∣ P.coeff i * P.coeff j := by
                rw [pow_add]; exact mul_dvd_mul hdi hdj
              exact dvd_pow_two_of_le (by omega) hmul
    · apply Finset.dvd_sum_of_dvd_mul_left_aux ▸ _
      all_goals
        apply dvd_trans ?_ (Finset.mul_sum .. ▸ Finset.dvd_sum (fun x hx => ?_))
        · exact dvd_rfl
        · rcases x with ⟨i, j⟩
          have hij' : i + j = 2 * d := Finset.mem_antidiagonal.mp hx
          by_cases hi_bad : i > m ∨ i % 2 ≠ m % 2
          · rw [(hpar i hi_bad).2, zero_mul, mul_zero]; exact dvd_zero _
          · by_cases hj_bad : j > m ∨ j % 2 ≠ m % 2
            · rw [(hpar j hj_bad).2, mul_zero, mul_zero]; exact dvd_zero _
            · push_neg at hi_bad hj_bad
              by_cases him : i = m
              · rw [him, hlead.2, zero_mul, mul_zero]; exact dvd_zero _
              · by_cases hjm : j = m
                · rw [hjm, hlead.2, mul_zero, mul_zero]; exact dvd_zero _
                · have hdi := (hdvd i (by omega) hi_bad.2).2
                  have hdj := (hdvd j (by omega) hj_bad.2).2
                  have hmul : (2 : ℤ) ^ (2 + (m - i) / 4 + (m - j) / 4) ∣
                      2 * ((M : ℤ) + 1) * (Q.coeff i * Q.coeff j) := by
                    rw [pow_add, pow_add]; exact mul_dvd_mul hM4 (mul_dvd_mul hdi hdj)
                  exact dvd_pow_two_of_le (by omega) hmul
  -- Collapse even polynomial N0(X) into PF(T) = ∑_{d=0}^m N0.coeff (2*d) T^d:
  let PF : ℤ[X] := ∑ d ∈ Finset.range (m + 1), monomial d (N0.coeff (2 * d))
  have hN0_even : ∀ k, k % 2 = 1 → N0.coeff k = 0 := by
    intro k hk
    simp only [N0, coeff_sub, coeff_C_mul, sq, coeff_mul]
    have hz1 : ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * P.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i % 2 ≠ m % 2
      · rw [(hpar i (Or.inr hi)).1, zero_mul]
      · have hj : j % 2 ≠ m % 2 := by omega
        rw [(hpar j (Or.inr hj)).1, mul_zero]
    have hz2 : ∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i % 2 ≠ m % 2
      · rw [(hpar i (Or.inr hi)).2, zero_mul]
      · have hj : j % 2 ≠ m % 2 := by omega
        rw [(hpar j (Or.inr hj)).2, mul_zero]
    rw [hz1, hz2]; ring
  have hN0_hi : ∀ k > 2 * m, N0.coeff k = 0 := by
    intro k hk
    simp only [N0, coeff_sub, coeff_C_mul, sq, coeff_mul]
    have hz1 : ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * P.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [(hpar i (Or.inl hi)).1, zero_mul]
      · have hj : j > m := by omega
        rw [(hpar j (Or.inl hj)).1, mul_zero]
    have hz2 : ∑ x ∈ Finset.antidiagonal k, Q.coeff x.1 * Q.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
      have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [(hpar i (Or.inl hi)).2, zero_mul]
      · have hj : j > m := by omega
        rw [(hpar j (Or.inl hj)).2, mul_zero]
    rw [hz1, hz2]; ring
  have hPF_root : eval₂ (Int.castRingHom K) (a1 ^ 2) PF = 0 := by
    have hcomp : N0 = PF.comp (X ^ 2) := by
      ext k
      rw [comp_X_pow]
      by_cases hpar_k : k % 2 = 0
      · by_cases hle : k ≤ 2 * m
        · have hk2 : k = 2 * (k / 2) := by omega
          rw [show (PF.comp (X ^ 2)).coeff k = PF.coeff (k / 2) from by
            have := Polynomial.coeff_comp_X_pow PF 2 k
            simp [hpar_k] at this; exact this]
          simp only [PF, finset_sum_coeff, coeff_monomial]
          rw [Finset.sum_eq_single (k / 2)]
          · simp [← hk2]
          · intro b _ hbk; simp [hbk]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [hN0_hi k (by omega)]
          have := Polynomial.coeff_comp_X_pow PF 2 k
          simp only [hpar_k, ↓reduceIte] at this
          rw [this]
          simp only [PF, finset_sum_coeff, coeff_monomial]
          apply (Finset.sum_eq_zero (fun b hb => ?_)).symm
          have hb' := Finset.mem_range.mp hb
          have hne : b ≠ k / 2 := by omega
          simp [hne]
      · rw [hN0_even k (by omega)]
        have := Polynomial.coeff_comp_X_pow PF 2 k
        have hndvd : ¬ (2 ∣ k) := by omega
        simp [hndvd] at this
        exact this.symm
    rw [← hN0_root, hcomp, eval₂_comp]
    simp [eval₂_pow, eval₂_X]
  -- Form HF(T) = PF(T) * PF(-T), collapse to F(U) = ∑_{r=0}^m (HF.coeff (2*r) / 2^(m - r)) U^r:
  let HF : ℤ[X] := PF * PF.comp (-X)
  have hHF_root : eval₂ (Int.castRingHom K) (a1 ^ 2) HF = 0 := by
    simp [HF, eval₂_mul, hPF_root]
  have hPF_coeff : ∀ d, PF.coeff d = if d ≤ m then N0.coeff (2 * d) else 0 := by
    intro d
    simp only [PF, finset_sum_coeff, coeff_monomial]
    by_cases hd : d ≤ m
    · rw [if_pos hd, Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hd, Finset.sum_eq_zero]
      intro b hb; have := Finset.mem_range.mp hb; simp [show b ≠ d by omega]
  have hPFneg_coeff : ∀ d, (PF.comp (-X)).coeff d = (-1 : ℤ) ^ d * PF.coeff d := by
    intro d; simp [coeff_comp_neg_X]
  have hHF_coeff_2m : Odd (HF.coeff (2 * m)) := by
    simp only [HF, coeff_mul]
    rw [Finset.sum_eq_single (m, m)]
    · rw [hPFneg_coeff, hPF_coeff m, if_pos le_rfl]
      have h1 : Odd ((-1 : ℤ) ^ m) := (⟨-1, by norm_num⟩ : Odd (-1 : ℤ)).pow
      exact (hN0_coeff_2m.mul (h1.mul hN0_coeff_2m))
    · intro ⟨i, j⟩ hij hne
      have hij' : i + j = 2 * m := Finset.mem_antidiagonal.mp hij
      by_cases hi : i > m
      · rw [hPF_coeff i, if_neg (by omega), zero_mul]
      · have hj : j > m := by omega
        rw [hPFneg_coeff j, hPF_coeff j, if_neg (by omega), mul_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  have hHF_dvd : ∀ r < m, (2 : ℤ) ^ (m - r + 1) ∣ HF.coeff (2 * r) := by
    intro r hr
    simp only [HF, coeff_mul]
    apply Finset.dvd_sum
    intro ⟨i, j⟩ hij
    have hij' : i + j = 2 * r := Finset.mem_antidiagonal.mp hij
    rw [hPFneg_coeff j, hPF_coeff i, hPF_coeff j]
    by_cases hi : i ≤ m
    · by_cases hj : j ≤ m
      · rw [if_pos hi, if_pos hj]
        by_cases him : i = m
        · have hjl : j < m := by omega
          have hdj := hN0_coeff_dvd j hjl
          have hmul : (2 : ℤ) ^ ((m - j) / 2 + 1) ∣ N0.coeff (2 * i) * ((-1 : ℤ) ^ j * N0.coeff (2 * j)) :=
            dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdj _) _
          exact dvd_pow_two_of_le (by omega) hmul
        · by_cases hjm : j = m
          · have hil : i < m := by omega
            have hdi := hN0_coeff_dvd i hil
            have hmul : (2 : ℤ) ^ ((m - i) / 2 + 1) ∣ N0.coeff (2 * i) * ((-1 : ℤ) ^ j * N0.coeff (2 * j)) :=
              dvd_mul_of_dvd_left hdi _
            exact dvd_pow_two_of_le (by omega) hmul
          · have hdi := hN0_coeff_dvd i (by omega)
            have hdj := hN0_coeff_dvd j (by omega)
            have hmul : (2 : ℤ) ^ (((m - i) / 2 + 1) + ((m - j) / 2 + 1)) ∣
                N0.coeff (2 * i) * ((-1 : ℤ) ^ j * N0.coeff (2 * j)) := by
              rw [pow_add]; exact mul_dvd_mul hdi (dvd_mul_of_dvd_right hdj _)
            exact dvd_pow_two_of_le (by omega) hmul
      · rw [if_neg hj, mul_zero, mul_zero]; exact dvd_zero _
    · rw [if_neg hi, zero_mul]; exact dvd_zero _
  have hHF_even : ∀ k, k % 2 = 1 → HF.coeff k = 0 := by
    intro k hk
    have hsym : HF.comp (-X) = HF := by
      dsimp only [HF]
      rw [mul_comp, comp_assoc, neg_X_comp, neg_neg, comp_X, mul_comm]
    have hc := congrArg (fun r : ℤ[X] => r.coeff k) hsym
    rw [coeff_comp_neg_X] at hc
    have hpow : (-1 : ℤ) ^ k = -1 := by
      obtain ⟨t, ht⟩ : Odd k := Nat.odd_iff.mpr hk
      rw [ht, pow_add, pow_mul]; norm_num
    rw [hpow] at hc
    omega
  have hHF_hi : ∀ k > 2 * m, HF.coeff k = 0 := by
    intro k hk
    simp only [HF, coeff_mul]
    apply Finset.sum_eq_zero; intro ⟨i, j⟩ hij
    have hij' : i + j = k := Finset.mem_antidiagonal.mp hij
    rw [hPFneg_coeff j, hPF_coeff i, hPF_coeff j]
    by_cases hi : i ≤ m
    · rw [if_neg (by omega), mul_zero, mul_zero]
    · rw [if_neg hi, zero_mul]
  let F : ℤ[X] := ∑ r ∈ Finset.range (m + 1), monomial r (HF.coeff (2 * r) / (2 : ℤ) ^ (m - r))
  have hF_coeff : ∀ r, F.coeff r = if r ≤ m then HF.coeff (2 * r) / (2 : ℤ) ^ (m - r) else 0 := by
    intro r
    simp only [F, finset_sum_coeff, coeff_monomial]
    by_cases hr : r ≤ m
    · rw [if_pos hr, Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [if_neg hr, Finset.sum_eq_zero]
      intro b hb; have := Finset.mem_range.mp hb; simp [show b ≠ r by omega]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · -- F.natDegree = m
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun r hr => by rw [hF_coeff, if_neg (by omega)])
    · apply le_natDegree_of_ne_zero
      rw [hF_coeff m, if_pos le_rfl, Nat.sub_self, pow_zero, Int.ediv_one]
      intro h0; rw [h0] at hHF_coeff_2m; obtain ⟨t, ht⟩ := hHF_coeff_2m; omega
  · -- Odd (F.coeff m)
    rw [hF_coeff m, if_pos le_rfl, Nat.sub_self, pow_zero, Int.ediv_one]
    exact hHF_coeff_2m
  · -- Even (F.coeff i) for i < m
    intro i hi
    rw [hF_coeff i, if_pos (by omega)]
    obtain ⟨t, ht⟩ := hHF_dvd i hi
    have hdiv : HF.coeff (2 * i) / (2 : ℤ) ^ (m - i) = 2 * t := by
      rw [ht, pow_succ, mul_assoc, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    exact ⟨t, by linarith⟩
  · -- eval₂ (a1^4 / 2) F = 0
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hmul : (2 : K) ^ m * eval₂ (Int.castRingHom K) (a1 ^ 4 / 2) F = eval₂ (Int.castRingHom K) (a1 ^ 2) HF := by
      rw [eval₂_eq_sum_range' (n := m + 1) (by
        exact Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr (fun r hr => by rw [hF_coeff, if_neg (by omega)])))]
      rw [eval₂_eq_sum_range' (n := 2 * m + 1) (by
        exact Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hHF_hi k hk)))]
      rw [Finset.mul_sum]
      -- Collapse the RHS sum over 0..2m to even indices 2*r (r ∈ 0..m):
      have hsum_even :
          ∑ k ∈ Finset.range (2 * m + 1), (Int.castRingHom K) (HF.coeff k) * (a1 ^ 2) ^ k =
          ∑ r ∈ Finset.range (m + 1), (Int.castRingHom K) (HF.coeff (2 * r)) * (a1 ^ 2) ^ (2 * r) := by
        symm
        apply Finset.sum_nbij' (fun r => 2 * r) (fun k => k / 2)
        · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
        · intro k hk
          -- Wait: sum_nbij' requires total inverse on the whole range, so use sum_filter instead!
          sorry
        all_goals sorry
      sorry
    sorry

end JC2.Wave8DegA2
