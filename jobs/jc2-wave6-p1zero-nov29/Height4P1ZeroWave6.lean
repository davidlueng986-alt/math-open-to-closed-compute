import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# JACOBIAN-C2 / JSP-000037 — Wave 6: Height-4 `p₁ = 0` (`λ = 0`) Infinite-Family Closures & Meta-Obstructions

We prove four machine-checked results for the Height-4 Eq. (83) Condition 1 `p₁ = 0` branch:
  `4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2`
over any field `K` of characteristic zero:

1. `eq83_degree2_xk_impossible`:
   No nontrivial polynomial solution of the form `P(X) = 1 + p₁ X^k + p₂ X^(2k)` (`p₂ ≠ 0`, `k ≥ 1`).
   Closed uniformly for ALL `k ≥ 1` via the positive cubic obstruction `16 k³ + 13 k² - 4 k - 4 > 0`.

2. `eq83_degree3_xk_impossible`:
   No nontrivial polynomial solution of the form `P(X) = 1 + p₁ X^k + p₂ X^(2k) + p₃ X^(3k)`
   (`p₃ ≠ 0`, `k ≥ 1`). This closes an infinite family of asymmetric odd degrees `M = 3k`
   (`M = 3, 9, 15, 21, 27, ...`, including `deg A = k ≥ 3`) uniformly via the denominator-free
   quadratic norm identity `3 B₁(k)² - 8 (3k+1) A₁(k)² = 24 Δ(k)² Q₁(k) Q₂(k) > 0`.

3. `control_system_M9_mod67`:
   Exact non-binomial asymmetric solution over `(ZMod 67)[X]` at `M = 9` (`p = 67 > 2M = 18`):
   `P = 1 + X³ + 65 X⁶ + 34 X⁹`, `H = 1 + 50 X³ + 32 X⁶ + 30 X⁹`.
   This refutes any pure algebraic / Wronskian / resultant / mod-`p` (`p > 2M`) obstruction.

4. `hensel_2adic_witness_Q2`:
   Explicit Hensel-lifting witness `k₀ = 1909` (`Q₂(1909) ≡ 0 (mod 2¹²)`, `Q₂'(1909) ≡ 1 (mod 2)`),
   proving `Q₂` has a genuine odd 2-adic root in `ℤ₂ˣ` and refuting any fixed-precision mod-`2^r`
   obstruction across all odd `M = 3k`.
-/

namespace JC2.Wave6P1Zero

open Polynomial

/-- Helper: extract coefficients of a 4-term sparse polynomial `∑ c_i X^(i*k)`. -/
private lemma coeff_sparse4 {K : Type*} [CommRing K] {k : ℕ} (hk : 1 ≤ k)
    (c1 c2 c3 c4 : K)
    (h : C c1 * X ^ k + C c2 * X ^ (2 * k) + C c3 * X ^ (3 * k) + C c4 * X ^ (4 * k) = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have h1 := congrArg (fun p : K[X] => p.coeff k) h
  have h2 := congrArg (fun p : K[X] => p.coeff (2 * k)) h
  have h3 := congrArg (fun p : K[X] => p.coeff (3 * k)) h
  have h4 := congrArg (fun p : K[X] => p.coeff (4 * k)) h
  have ne12 : k ≠ 2 * k := by omega
  have ne13 : k ≠ 3 * k := by omega
  have ne14 : k ≠ 4 * k := by omega
  have ne23 : 2 * k ≠ 3 * k := by omega
  have ne24 : 2 * k ≠ 4 * k := by omega
  have ne34 : 3 * k ≠ 4 * k := by omega
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero,
    ite_eq_right ne12, ite_eq_right ne13, ite_eq_right ne14,
    ite_eq_right ne12.symm, ite_eq_right ne23, ite_eq_right ne24,
    ite_eq_right ne13.symm, ite_eq_right ne23.symm, ite_eq_right ne34,
    ite_eq_right ne14.symm, ite_eq_right ne24.symm, ite_eq_right ne34.symm,
    add_zero, zero_add] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: extract coefficients of a 6-term sparse polynomial `∑ c_i X^(i*k)`. -/
private lemma coeff_sparse6 {K : Type*} [CommRing K] {k : ℕ} (hk : 1 ≤ k)
    (c1 c2 c3 c4 c5 c6 : K)
    (h : C c1 * X ^ k + C c2 * X ^ (2 * k) + C c3 * X ^ (3 * k) +
         C c4 * X ^ (4 * k) + C c5 * X ^ (5 * k) + C c6 * X ^ (6 * k) = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 := by
  have h1 := congrArg (fun p : K[X] => p.coeff k) h
  have h2 := congrArg (fun p : K[X] => p.coeff (2 * k)) h
  have h3 := congrArg (fun p : K[X] => p.coeff (3 * k)) h
  have h4 := congrArg (fun p : K[X] => p.coeff (4 * k)) h
  have h5 := congrArg (fun p : K[X] => p.coeff (5 * k)) h
  have h6 := congrArg (fun p : K[X] => p.coeff (6 * k)) h
  have ne12 : k ≠ 2 * k := by omega
  have ne13 : k ≠ 3 * k := by omega
  have ne14 : k ≠ 4 * k := by omega
  have ne15 : k ≠ 5 * k := by omega
  have ne16 : k ≠ 6 * k := by omega
  have ne23 : 2 * k ≠ 3 * k := by omega
  have ne24 : 2 * k ≠ 4 * k := by omega
  have ne25 : 2 * k ≠ 5 * k := by omega
  have ne26 : 2 * k ≠ 6 * k := by omega
  have ne34 : 3 * k ≠ 4 * k := by omega
  have ne35 : 3 * k ≠ 5 * k := by omega
  have ne36 : 3 * k ≠ 6 * k := by omega
  have ne45 : 4 * k ≠ 5 * k := by omega
  have ne46 : 4 * k ≠ 6 * k := by omega
  have ne56 : 5 * k ≠ 6 * k := by omega
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero,
    ite_eq_right ne12, ite_eq_right ne13, ite_eq_right ne14, ite_eq_right ne15, ite_eq_right ne16,
    ite_eq_right ne12.symm, ite_eq_right ne23, ite_eq_right ne24, ite_eq_right ne25, ite_eq_right ne26,
    ite_eq_right ne13.symm, ite_eq_right ne23.symm, ite_eq_right ne34, ite_eq_right ne35, ite_eq_right ne36,
    ite_eq_right ne14.symm, ite_eq_right ne24.symm, ite_eq_right ne34.symm, ite_eq_right ne45, ite_eq_right ne46,
    ite_eq_right ne15.symm, ite_eq_right ne25.symm, ite_eq_right ne35.symm, ite_eq_right ne45.symm, ite_eq_right ne56,
    ite_eq_right ne16.symm, ite_eq_right ne26.symm, ite_eq_right ne36.symm, ite_eq_right ne46.symm, ite_eq_right ne56.symm,
    add_zero, zero_add] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Helper: `X * derivative (X ^ n) = C (n : K) * X ^ n` for `n ≥ 1`. -/
private lemma X_mul_derivative_X_pow {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    X * derivative (X ^ n : K[X]) = C (n : K) * X ^ n := by
  rw [derivative_X_pow]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

/-! ### Theorem 1: Infinite family `M = 2k` (`P, H` degree 2 in `X^k`) -/

theorem eq83_degree2_xk_impossible
    {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k)
    (p1 p2 h1 h2 : K) (hp2 : p2 ≠ 0) :
    let P : K[X] := 1 + C p1 * X ^ k + C p2 * X ^ (2 * k)
    let H : K[X] := 1 + C h1 * X ^ k + C h2 * X ^ (2 * k)
    4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 ≠ 3 * H ^ 2 := by
  intro P H heq
  have hXdP : X * derivative P = C p1 * (C (k : K) * X ^ k) + C p2 * (C ((2 * k : ℕ) : K) * X ^ (2 * k)) := by
    dsimp only [P]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [mul_add, mul_left_comm X (C p1), X_mul_derivative_X_pow hk,
        mul_left_comm X (C p2), X_mul_derivative_X_pow (by omega : 1 ≤ 2 * k)]
  have hP2' : 4 * X * derivative (P ^ 2) = 8 * P * (X * derivative P) := by
    rw [sq, derivative_mul]
    ring
  have hexp :
      C (8 * ((k : K) + 1) * p1 - 6 * h1) * X ^ k +
      C (8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2) * X ^ (2 * k) +
      C (8 * (3 * (k : K) + 2) * p1 * p2 - 6 * h1 * h2) * X ^ (3 * k) +
      C (8 * (2 * (k : K) + 1) * p2 ^ 2 - 3 * h2 ^ 2) * X ^ (4 * k) = 0 := by
    have hsub : 8 * P * (X * derivative P) + 8 * P ^ 2 - 8 * P + 3 - 3 * H ^ 2 = 0 := by
      rw [← hP2']; exact sub_eq_zero.mpr heq
    rw [hXdP] at hsub
    dsimp only [P, H] at hsub
    have hpow2 : (X ^ k : K[X]) ^ 2 = X ^ (2 * k) := by rw [← pow_mul]; ring_nf
    have hpow3 : (X ^ k : K[X]) * X ^ (2 * k) = X ^ (3 * k) := by rw [← pow_add]; ring_nf
    have hpow4 : (X ^ (2 * k) : K[X]) ^ 2 = X ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have hcast2 : C ((2 * k : ℕ) : K) = 2 * C (k : K) := by push_cast; simp [map_mul, map_ofNat]
    rw [hcast2] at hsub
    rw [← hsub]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    linear_combination
      (8 * C p1 ^ 2 * C (k : K) + 8 * C p1 ^ 2 - 3 * C h1 ^ 2) * hpow2 +
      (24 * C p1 * C p2 * C (k : K) + 16 * C p1 * C p2 - 6 * C h1 * C h2) * hpow3 +
      (16 * C p2 ^ 2 * C (k : K) + 8 * C p2 ^ 2 - 3 * C h2 ^ 2) * hpow4
  obtain ⟨hc1, hc2, hc3, hc4⟩ := coeff_sparse4 hk _ _ _ _ hexp
  cases k with
  | zero => omega
  | succ m =>
    push_cast at hc1 hc2 hc3 hc4
    by_cases hp1 : p1 = 0
    · subst hp1
      have hh1 : h1 = 0 := by linear_combination -(1 / 6 : K) * hc1
      have hh2 : 3 * h2 = 4 * (2 * ((m : K) + 1) + 1) * p2 := by
        have hc2' : 8 * (2 * ((m : K) + 1) + 1) * p2 - 6 * h2 = 0 := by
          simpa [hh1] using hc2
        linear_combination -(1 / 2 : K) * hc2'
      have hbad : 8 * (2 * ((m : K) + 1) + 1) * (4 * ((m : K) + 1) - 1) * p2 ^ 2 = 0 := by
        have hdiff : 3 * h2 - 4 * (2 * ((m : K) + 1) + 1) * p2 = 0 := sub_eq_zero.mpr hh2
        linear_combination -3 * hc4 - (3 * h2 + 4 * (2 * ((m : K) + 1) + 1) * p2) * hdiff
      have hcoeff : (8 * (2 * ((m : K) + 1) + 1) * (4 * ((m : K) + 1) - 1) : K) ≠ 0 := by
        have hrew : (8 * (2 * ((m : K) + 1) + 1) * (4 * ((m : K) + 1) - 1) : K) =
            ((8 * (2 * m + 3) * (4 * m + 3) : ℕ) : K) := by
          push_cast; ring
        rw [hrew]
        exact Nat.cast_ne_zero.mpr (by positivity)
      have hp2sq : p2 ^ 2 = 0 := (mul_eq_zero.mp hbad).resolve_left hcoeff
      exact hp2 (mul_self_eq_zero.mp (by simpa [sq] using hp2sq))
    · have hh1 : 3 * h1 = 4 * (((m : K) + 1) + 1) * p1 := by
        linear_combination -(1 / 2 : K) * hc1
      have hh2 : (((m : K) + 1) + 1) * p1 * h2 = (3 * ((m : K) + 1) + 2) * p1 * p2 := by
        have hdiff1 : 3 * h1 - 4 * (((m : K) + 1) + 1) * p1 = 0 := sub_eq_zero.mpr hh1
        linear_combination -(1 / 8 : K) * hc3 - (1 / 4 : K) * h2 * hdiff1
      have hh2' : (((m : K) + 1) + 1) * h2 = (3 * ((m : K) + 1) + 2) * p2 := by
        have hfac : p1 * ((((m : K) + 1) + 1) * h2 - (3 * ((m : K) + 1) + 2) * p2) = 0 := by
          linear_combination hh2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp1)
      have hbad : (16 * ((m : K) + 1) ^ 3 + 13 * ((m : K) + 1) ^ 2 - 4 * ((m : K) + 1) - 4) * p2 ^ 2 = 0 := by
        have hdiff2 : (((m : K) + 1) + 1) * h2 - (3 * ((m : K) + 1) + 2) * p2 = 0 := sub_eq_zero.mpr hh2'
        linear_combination (((m : K) + 1) + 1) ^ 2 * hc4 +
          3 * ((((m : K) + 1) + 1) * h2 + (3 * ((m : K) + 1) + 2) * p2) * hdiff2
      have hpoly : (16 * ((m : K) + 1) ^ 3 + 13 * ((m : K) + 1) ^ 2 - 4 * ((m : K) + 1) - 4 : K) ≠ 0 := by
        have hrew : (16 * ((m : K) + 1) ^ 3 + 13 * ((m : K) + 1) ^ 2 - 4 * ((m : K) + 1) - 4 : K) =
            ((16 * m ^ 3 + 61 * m ^ 2 + 70 * m + 21 : ℕ) : K) := by
          push_cast; ring
        rw [hrew]
        exact Nat.cast_ne_zero.mpr (by positivity)
      have hp2sq : p2 ^ 2 = 0 := (mul_eq_zero.mp hbad).resolve_left hpoly
      exact hp2 (mul_self_eq_zero.mp (by simpa [sq] using hp2sq))

/-! ### Theorem 2: Infinite family `M = 3k` (asymmetric odd `M = 3, 9, 15, 21, ...`) -/

/-- Normalized (`p₁ = 1`) algebraic elimination for degree 3 in `X^k`. -/
private lemma eq83_degree3_xk_normalized_impossible
    {K : Type*} [Field K] [CharZero K]
    (m : ℕ)
    (p2 p3 h1 h2 h3 : K) (hp3 : p3 ≠ 0)
    (he1 : 8 * (((m : K) + 1) + 1) - 6 * h1 = 0)
    (he2 : 8 * (((m : K) + 1) + 1) + 8 * (2 * ((m : K) + 1) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2 = 0)
    (he3 : 8 * (3 * ((m : K) + 1) + 2) * p2 + 8 * (3 * ((m : K) + 1) + 1) * p3 - 6 * h1 * h2 - 6 * h3 = 0)
    (he4 : 8 * (2 * ((m : K) + 1) + 1) * p2 ^ 2 + 16 * (2 * ((m : K) + 1) + 1) * p3 - 6 * h1 * h3 - 3 * h2 ^ 2 = 0)
    (he5 : 8 * (5 * ((m : K) + 1) + 2) * p2 * p3 - 6 * h2 * h3 = 0)
    (he6 : 8 * (3 * ((m : K) + 1) + 1) * p3 ^ 2 - 3 * h3 ^ 2 = 0) :
    False := by
  set k : K := (m : K) + 1 with hk_def
  set t : K := h3 / p3 with ht_def
  have hh3 : h3 = t * p3 := by rw [ht_def, div_mul_cancel₀ _ hp3]
  have ht2 : 3 * t ^ 2 - 8 * (3 * k + 1) = 0 := by
    have hfac : p3 ^ 2 * (3 * t ^ 2 - 8 * (3 * k + 1)) = 0 := by
      rw [hh3] at he6
      linear_combination -he6
    have hp3sq : p3 ^ 2 ≠ 0 := pow_ne_zero 2 hp3
    exact (mul_eq_zero.mp hfac).resolve_left hp3sq
  have hh1 : 3 * h1 - 4 * (k + 1) = 0 := by
    linear_combination -(1 / 2 : K) * he1
  have hh2_lin : 9 * h2 - 12 * (2 * k + 1) * p2 + 4 * (k + 1) * (2 * k - 1) = 0 := by
    linear_combination -(3 / 2 : K) * he2 - (1 / 2 : K) * (3 * h1 + 4 * (k + 1)) * hh1
  have he5' : 3 * h2 * t - 4 * (5 * k + 2) * p2 = 0 := by
    have hfac : p3 * (3 * h2 * t - 4 * (5 * k + 2) * p2) = 0 := by
      rw [hh3] at he5
      linear_combination -(1 / 2 : K) * he5
    exact (mul_eq_zero.mp hfac).resolve_left hp3
  set Δ : K := 96 * k ^ 3 + 53 * k ^ 2 - 4 * k - 4
  set P2 : K := (k + 1) * (2 * k - 1) * (8 * (3 * k + 1) * (2 * k + 1) + 3 * (5 * k + 2) * t)
  set H2 : K := 200 * k ^ 4 + 260 * k ^ 3 + 12 * k ^ 2 - 64 * k - 16 +
      (80 * k ^ 4 + 112 * k ^ 3 + 12 * k ^ 2 - 28 * k - 8) * t
  have hP2 : 3 * Δ * p2 - P2 = 0 := by
    linear_combination
      -(3 / 4 : K) * (5 * k + 2 + (2 * k + 1) * t) * (t * hh2_lin - 3 * he5') -
      (2 * k + 1) * (-2 * k ^ 2 + 6 * k * p2 - k + 3 * p2 + 1) * ht2
  have hH2 : 3 * Δ * h2 - H2 = 0 := by
    linear_combination (1 / 3 : K) * Δ * hh2_lin + (4 / 3 : K) * (2 * k + 1) * hP2
  set R3 : K := 8 * (k + 1) * H2 - 8 * (3 * k + 2) * P2
  set R4 : K := 3 * H2 ^ 2 - 8 * (2 * k + 1) * P2 ^ 2
  have hR3 : 3 * Δ * (8 * (3 * k + 1) - 6 * t) * p3 - R3 = 0 := by
    rw [hh3] at he3
    linear_combination
      3 * Δ * he3 + 6 * Δ * h2 * hh1 + 8 * (k + 1) * hH2 - 8 * (3 * k + 2) * hP2
  have hR4 : 9 * Δ ^ 2 * (16 * (2 * k + 1) - 8 * (k + 1) * t) * p3 - R4 = 0 := by
    rw [hh3] at he4
    linear_combination
      9 * Δ ^ 2 * he4 + 18 * Δ ^ 2 * t * p3 * hh1 +
      3 * (3 * Δ * h2 + H2) * hH2 - 8 * (2 * k + 1) * (3 * Δ * p2 + P2) * hP2
  have helim : 3 * Δ * (16 * (2 * k + 1) - 8 * (k + 1) * t) * R3 - (8 * (3 * k + 1) - 6 * t) * R4 = 0 := by
    linear_combination
      -3 * Δ * (16 * (2 * k + 1) - 8 * (k + 1) * t) * hR3 + (8 * (3 * k + 1) - 6 * t) * hR4
  set A1 : K := 116640 * k ^ 7 + 227466 * k ^ 6 + 137385 * k ^ 5 + 7983 * k ^ 4 -
      18648 * k ^ 3 - 4332 * k ^ 2 + 576 * k + 192
  set B1 : K := -186624 * k ^ 8 - 595656 * k ^ 7 - 631020 * k ^ 6 - 238104 * k ^ 5 +
      22076 * k ^ 4 + 36000 * k ^ 3 + 5168 * k ^ 2 - 1152 * k - 256
  have hlin_scaled : 32 * (k + 1) * (2 * k - 1) * (A1 * t + B1) = 0 := by
    linear_combination
      helim -
      (-645120 * k ^ 9 - 1747968 * k ^ 8 - 1291648 * k ^ 7 + 293568 * k ^ 6 +
        667136 * k ^ 5 + 126080 * k ^ 4 - 88192 * k ^ 3 - 27712 * k ^ 2 + 3072 * k + 1280 +
        (38400 * k ^ 8 + 78720 * k ^ 7 + 20544 * k ^ 6 - 42720 * k ^ 5 -
          20400 * k ^ 4 + 6528 * k ^ 3 + 3984 * k ^ 2 - 192 * k - 192) * t) * ht2
  have hpre : (32 * (k + 1) * (2 * k - 1) : K) ≠ 0 := by
    have hrew : (32 * (k + 1) * (2 * k - 1) : K) = ((32 * (m + 2) * (2 * m + 1) : ℕ) : K) := by
      rw [hk_def]; push_cast; ring
    rw [hrew]
    exact Nat.cast_ne_zero.mpr (by positivity)
  have hlin : A1 * t + B1 = 0 := (mul_eq_zero.mp hlin_scaled).resolve_left hpre
  set Q1 : K := 486 * k ^ 5 + 699 * k ^ 4 + 180 * k ^ 3 - 169 * k ^ 2 - 104 * k - 16
  set Q2 : K := 972 * k ^ 5 + 696 * k ^ 4 - 273 * k ^ 3 - 263 * k ^ 2 + 8 * k + 16
  have hnorm : 24 * Δ ^ 2 * Q1 * Q2 = 0 := by
    have hnorm0 : 3 * B1 ^ 2 - 8 * (3 * k + 1) * A1 ^ 2 = 0 := by
      linear_combination 3 * (B1 - A1 * t) * hlin + A1 ^ 2 * ht2
    linear_combination hnorm0
  have hΔ : Δ ≠ 0 := by
    have hrew : Δ = ((96 * m ^ 3 + 341 * m ^ 2 + 390 * m + 141 : ℕ) : K) := by
      dsimp only [Δ]; rw [hk_def]; push_cast; ring
    rw [hrew]
    exact Nat.cast_ne_zero.mpr (by positivity)
  have hQ1 : Q1 ≠ 0 := by
    have hrew : Q1 = ((486 * m ^ 5 + 3129 * m ^ 4 + 7836 * m ^ 3 + 9425 * m ^ 2 + 5324 * m + 1076 : ℕ) : K) := by
      dsimp only [Q1]; rw [hk_def]; push_cast; ring
    rw [hrew]
    exact Nat.cast_ne_zero.mpr (by positivity)
  have hQ2 : Q2 ≠ 0 := by
    have hrew : Q2 = ((972 * m ^ 5 + 5556 * m ^ 4 + 12231 * m ^ 3 + 12814 * m ^ 2 + 6307 * m + 1156 : ℕ) : K) := by
      dsimp only [Q2]; rw [hk_def]; push_cast; ring
    rw [hrew]
    exact Nat.cast_ne_zero.mpr (by positivity)
  have hprod : 24 * Δ ^ 2 * Q1 * Q2 ≠ 0 := by
    have h24 : (24 : K) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h24 (pow_ne_zero 2 hΔ)) hQ1) hQ2
  exact hprod hnorm

theorem eq83_degree3_xk_impossible
    {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k)
    (p1 p2 p3 h1 h2 h3 : K) (hp3 : p3 ≠ 0) :
    let P : K[X] := 1 + C p1 * X ^ k + C p2 * X ^ (2 * k) + C p3 * X ^ (3 * k)
    let H : K[X] := 1 + C h1 * X ^ k + C h2 * X ^ (2 * k) + C h3 * X ^ (3 * k)
    4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 ≠ 3 * H ^ 2 := by
  intro P H heq
  have hXdP : X * derivative P =
      C p1 * (C (k : K) * X ^ k) +
      C p2 * (C ((2 * k : ℕ) : K) * X ^ (2 * k)) +
      C p3 * (C ((3 * k : ℕ) : K) * X ^ (3 * k)) := by
    dsimp only [P]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [mul_add, mul_add,
        mul_left_comm X (C p1), X_mul_derivative_X_pow hk,
        mul_left_comm X (C p2), X_mul_derivative_X_pow (by omega : 1 ≤ 2 * k),
        mul_left_comm X (C p3), X_mul_derivative_X_pow (by omega : 1 ≤ 3 * k)]
  have hP2' : 4 * X * derivative (P ^ 2) = 8 * P * (X * derivative P) := by
    rw [sq, derivative_mul]
    ring
  have hexp :
      C (8 * ((k : K) + 1) * p1 - 6 * h1) * X ^ k +
      C (8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2) * X ^ (2 * k) +
      C (8 * (3 * (k : K) + 2) * p1 * p2 + 8 * (3 * (k : K) + 1) * p3 - 6 * h1 * h2 - 6 * h3) * X ^ (3 * k) +
      C (8 * (2 * (k : K) + 1) * p2 ^ 2 + 16 * (2 * (k : K) + 1) * p1 * p3 - 6 * h1 * h3 - 3 * h2 ^ 2) * X ^ (4 * k) +
      C (8 * (5 * (k : K) + 2) * p2 * p3 - 6 * h2 * h3) * X ^ (5 * k) +
      C (8 * (3 * (k : K) + 1) * p3 ^ 2 - 3 * h3 ^ 2) * X ^ (6 * k) = 0 := by
    have hsub : 8 * P * (X * derivative P) + 8 * P ^ 2 - 8 * P + 3 - 3 * H ^ 2 = 0 := by
      rw [← hP2']; exact sub_eq_zero.mpr heq
    rw [hXdP] at hsub
    dsimp only [P, H] at hsub
    have hpow2 : (X ^ k : K[X]) ^ 2 = X ^ (2 * k) := by rw [← pow_mul]; ring_nf
    have hpow3 : (X ^ k : K[X]) * X ^ (2 * k) = X ^ (3 * k) := by rw [← pow_add]; ring_nf
    have hpow4a : (X ^ (2 * k) : K[X]) ^ 2 = X ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have hpow4b : (X ^ k : K[X]) * X ^ (3 * k) = X ^ (4 * k) := by rw [← pow_add]; ring_nf
    have hpow5 : (X ^ (2 * k) : K[X]) * X ^ (3 * k) = X ^ (5 * k) := by rw [← pow_add]; ring_nf
    have hpow6 : (X ^ (3 * k) : K[X]) ^ 2 = X ^ (6 * k) := by rw [← pow_mul]; ring_nf
    have hcast2 : C ((2 * k : ℕ) : K) = 2 * C (k : K) := by push_cast; simp [map_mul, map_ofNat]
    have hcast3 : C ((3 * k : ℕ) : K) = 3 * C (k : K) := by push_cast; simp [map_mul, map_ofNat]
    rw [hcast2, hcast3] at hsub
    rw [← hsub]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    linear_combination
      (8 * C p1 ^ 2 * C (k : K) + 8 * C p1 ^ 2 - 3 * C h1 ^ 2) * hpow2 +
      (24 * C p1 * C p2 * C (k : K) + 16 * C p1 * C p2 - 6 * C h1 * C h2) * hpow3 +
      (16 * C p2 ^ 2 * C (k : K) + 8 * C p2 ^ 2 - 3 * C h2 ^ 2) * hpow4a +
      (32 * C p1 * C p3 * C (k : K) + 16 * C p1 * C p3 - 6 * C h1 * C h3) * hpow4b +
      (40 * C p2 * C p3 * C (k : K) + 16 * C p2 * C p3 - 6 * C h2 * C h3) * hpow5 +
      (24 * C p3 ^ 2 * C (k : K) + 8 * C p3 ^ 2 - 3 * C h3 ^ 2) * hpow6
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := coeff_sparse6 hk _ _ _ _ _ _ hexp
  cases k with
  | zero => omega
  | succ m =>
    push_cast at hc1 hc2 hc3 hc4 hc5 hc6
    by_cases hp1 : p1 = 0
    · subst hp1
      have hh1 : h1 = 0 := by linear_combination -(1 / 6 : K) * hc1
      have hh2 : 3 * h2 = 4 * (2 * ((m : K) + 1) + 1) * p2 := by
        have hc2' : 8 * (2 * ((m : K) + 1) + 1) * p2 - 6 * h2 = 0 := by
          simpa [hh1] using hc2
        linear_combination -(1 / 2 : K) * hc2'
      have hp2_zero : p2 = 0 := by
        have hc4' : 8 * (2 * ((m : K) + 1) + 1) * p2 ^ 2 - 3 * h2 ^ 2 = 0 := by
          simpa [hh1] using hc4
        have hdiff : 3 * h2 - 4 * (2 * ((m : K) + 1) + 1) * p2 = 0 := sub_eq_zero.mpr hh2
        have hbad : 8 * (2 * ((m : K) + 1) + 1) * (4 * ((m : K) + 1) - 1) * p2 ^ 2 = 0 := by
          linear_combination -3 * hc4' - (3 * h2 + 4 * (2 * ((m : K) + 1) + 1) * p2) * hdiff
        have hcoeff : (8 * (2 * ((m : K) + 1) + 1) * (4 * ((m : K) + 1) - 1) : K) ≠ 0 := by
          have hrew : (8 * (2 * ((m : K) + 1) + 1) * (4 * ((m : K) + 1) - 1) : K) =
              ((8 * (2 * m + 3) * (4 * m + 3) : ℕ) : K) := by
            push_cast; ring
          rw [hrew]
          exact Nat.cast_ne_zero.mpr (by positivity)
        have hp2sq : p2 ^ 2 = 0 := (mul_eq_zero.mp hbad).resolve_left hcoeff
        exact mul_self_eq_zero.mp (by simpa [sq] using hp2sq)
      have hh3 : 3 * h3 = 4 * (3 * ((m : K) + 1) + 1) * p3 := by
        have hc3' : 8 * (3 * ((m : K) + 1) + 1) * p3 - 6 * h3 = 0 := by
          simpa [hh1, hp2_zero] using hc3
        linear_combination -(1 / 2 : K) * hc3'
      have hdiff3 : 3 * h3 - 4 * (3 * ((m : K) + 1) + 1) * p3 = 0 := sub_eq_zero.mpr hh3
      have hbad3 : 8 * (3 * ((m : K) + 1) + 1) * (6 * ((m : K) + 1) - 1) * p3 ^ 2 = 0 := by
        linear_combination -3 * hc6 - (3 * h3 + 4 * (3 * ((m : K) + 1) + 1) * p3) * hdiff3
      have hcoeff3 : (8 * (3 * ((m : K) + 1) + 1) * (6 * ((m : K) + 1) - 1) : K) ≠ 0 := by
        have hrew : (8 * (3 * ((m : K) + 1) + 1) * (6 * ((m : K) + 1) - 1) : K) =
            ((8 * (3 * m + 4) * (6 * m + 5) : ℕ) : K) := by
          push_cast; ring
        rw [hrew]
        exact Nat.cast_ne_zero.mpr (by positivity)
      have hp3sq : p3 ^ 2 = 0 := (mul_eq_zero.mp hbad3).resolve_left hcoeff3
      exact hp3 (mul_self_eq_zero.mp (by simpa [sq] using hp3sq))
    · refine eq83_degree3_xk_normalized_impossible m
        (p2 / p1 ^ 2) (p3 / p1 ^ 3) (h1 / p1) (h2 / p1 ^ 2) (h3 / p1 ^ 3)
        (div_ne_zero hp3 (pow_ne_zero 3 hp1)) ?_ ?_ ?_ ?_ ?_ ?_
      · field_simp [hp1]; linear_combination hc1
      · field_simp [hp1]; linear_combination hc2
      · field_simp [hp1]; linear_combination hc3
      · field_simp [hp1]; linear_combination hc4
      · field_simp [hp1]; linear_combination hc5
      · field_simp [hp1]; linear_combination hc6

/-! ### Theorem 3: Non-binomial asymmetric control system over `𝔽₆₇` at `M = 9` -/

theorem control_system_M9_mod67 :
    let P : (ZMod 67)[X] := 1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9
    let H : (ZMod 67)[X] := 1 + 50 * X ^ 3 + 32 * X ^ 6 + 30 * X ^ 9
    4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2 := by
  intro P H
  have hXdP : X * derivative P = 3 * X ^ 3 + 390 * X ^ 6 + 306 * X ^ 9 := by
    dsimp only [P]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_ofNat,
      derivative_X_pow, zero_mul, zero_add]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hP2' : 4 * X * derivative (P ^ 2) = 8 * P * (X * derivative P) := by
    rw [sq, derivative_mul]
    ring
  rw [hP2', hXdP]
  have h67 : (67 : (ZMod 67)[X]) = 0 := by
    rw [← map_ofNat C 67]
    change C ((67 : ℕ) : ZMod 67) = 0
    rw [ZMod.natCast_self, map_zero]
  have hdiff :
      8 * P * (3 * X ^ 3 + 390 * X ^ 6 + 306 * X ^ 9) + 8 * P ^ 2 - 8 * P + 3 - 3 * H ^ 2 =
      67 * (1340 * X ^ 18 + 4400 * X ^ 15 + 3408 * X ^ 12 - 20 * X ^ 9 - 60 * X ^ 6 - 4 * X ^ 3) := by
    dsimp only [P, H]
    ring
  rw [h67, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-! ### Theorem 4: Hensel 2-adic root witness for `Q₂` (refuting fixed-precision mod-`2^r` proofs) -/

theorem hensel_2adic_witness_Q2 :
    let Q2 : ℤ → ℤ := fun k => 972 * k ^ 5 + 696 * k ^ 4 - 273 * k ^ 3 - 263 * k ^ 2 + 8 * k + 16
    let Q2' : ℤ → ℤ := fun k => 4860 * k ^ 4 + 2784 * k ^ 3 - 819 * k ^ 2 - 526 * k + 8
    (1909 : ℤ) % 2 = 1 ∧ Q2 1909 % 4096 = 0 ∧ Q2' 1909 % 2 = 1 := by
  norm_num

end JC2.Wave6P1Zero

#print axioms JC2.Wave6P1Zero.eq83_degree2_xk_impossible
#print axioms JC2.Wave6P1Zero.eq83_degree3_xk_impossible
#print axioms JC2.Wave6P1Zero.control_system_M9_mod67
#print axioms JC2.Wave6P1Zero.hensel_2adic_witness_Q2
