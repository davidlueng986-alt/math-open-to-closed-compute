import Mathlib

/-!
# Wave 6: Asymmetric Infinite-Family Closures (`M = 2k`, `M = 3k`) and Meta-Obstructions for Height-4 Eq. (83) (`p_1 = 0`)

This file formalizes the Wave 6 breakthroughs on Height-4 Eq. (83) Condition 1:
  `4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2`
over a field `K` of characteristic `0`, targeting the asymmetric `deg A >= 2`, odd `M >= 9` wall:

1. `eq83_degree2_xk_impossible`: For all `k ≥ 1` (all `M = 2k`), there is no char-0 solution
   `P = 1 + p1 * X^k + p2 * X^(2k)`, `H = 1 + h1 * X^k + h2 * X^(2k)` with `p2 ≠ 0`.
   Obstruction: `16k^3 + 13k^2 - 4k - 4 > 0`.
2. `eq83_degree3_xk_impossible`: For all `k ≥ 1` (covering the infinite asymmetric odd-`M` family
   `M = 3k = 9, 15, 21, 27, ...`, where `deg A = k` is asymmetric), there is no char-0 solution
   `P = 1 + p1 * X^k + p2 * X^(2k) + p3 * X^(3k)`, `H = 1 + h1 * X^k + h2 * X^(2k) + h3 * X^(3k)`
   with `p3 ≠ 0`.
   Obstruction: `Norm(k) ∝ (96k^3 + 53k^2 - 4k - 4)^2 * Q1(k) * Q2(k) > 0` for all `k ≥ 1`.
3. `control_system_M9_mod67`: Over `ZMod 67` (`p = 67 > 2M = 18`), the explicit asymmetric odd-degree
   pair `P = 1 + X^3 + 65*X^6 + 34*X^9`, `H = 1 + 50*X^3 + 32*X^6 + 30*X^9` satisfies Eq. (83)
   identically — proving no pure algebraic / mod-`p` (`p > 2M`) obstruction can close odd `M ≥ 9`.
4. `hensel_2adic_witness_Q2`: Verifies `Q2(1) % 2 = 0`, `Q2'(1) % 2 = 1`, and `Q2(1909) % 4096 = 0`,
   showing by Hensel's Lemma that `Q2(k)` has an odd 2-adic root `k_0 ∈ ℤ_2^×`, refuting any
   fixed-precision mod-`2^r` obstruction across all odd `M = 3k`.
-/

namespace JC2.Wave6P1Zero

open Polynomial

/-- Helper: `derivative (P ^ 2) = 2 * P * derivative P`. -/
lemma derivative_sq {R : Type*} [CommRing R] (P : R[X]) :
    derivative (P ^ 2) = 2 * P * derivative P := by
  rw [sq, derivative_mul]
  ring

/-- Helper: `X * derivative (X ^ n) = n * X ^ n` for all `n : ℕ`. -/
lemma X_mul_derivative_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    X * derivative (X ^ n : R[X]) = (n : R[X]) * X ^ n := by
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [derivative_X_pow, Nat.add_sub_cancel, map_natCast]
    calc
      X * ((↑(m + 1) : R[X]) * X ^ m) = (↑(m + 1) : R[X]) * (X * X ^ m) := by ring
      _ = (↑(m + 1) : R[X]) * X ^ (m + 1) := by rw [← pow_succ']

/-- Helper: `X * derivative (C a * X ^ n) = C a * (n * X ^ n)`. -/
lemma X_mul_derivative_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    X * derivative (C a * X ^ n) = C a * ((n : R[X]) * X ^ n) := by
  rw [derivative_C_mul]
  calc
    X * (C a * derivative (X ^ n)) = C a * (X * derivative (X ^ n)) := by ring
    _ = C a * ((n : R[X]) * X ^ n) := by rw [X_mul_derivative_X_pow]

/-- Positivity of `16k^3 + 13k^2 - 4k - 4` for `k ≥ 1` (in `ℤ`). -/
lemma deg2_obstruction_pos (k : ℕ) (hk : 1 ≤ k) :
    (0 : ℤ) < 16 * (k : ℤ) ^ 3 + 13 * (k : ℤ) ^ 2 - 4 * (k : ℤ) - 4 := by
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  nlinarith [sq_nonneg ((k : ℤ) - 1)]

/-- **Theorem W6-A (`M = 2k` Infinite-Family Closure)**:
For every `k ≥ 1`, over any field `K` of characteristic `0`, there is no solution
`P = 1 + p1 * X^k + p2 * X^(2k)`, `H = 1 + h1 * X^k + h2 * X^(2k)` with `p2 ≠ 0`
to `4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2`. -/
theorem eq83_degree2_xk_impossible {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k) (p1 p2 h1 h2 : K) (hp2 : p2 ≠ 0)
    (heq :
      let P : K[X] := 1 + C p1 * X ^ k + C p2 * X ^ (2 * k)
      let H : K[X] := 1 + C h1 * X ^ k + C h2 * X ^ (2 * k)
      4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2) :
    False := by
  dsimp only at heq
  set P : K[X] := 1 + C p1 * X ^ k + C p2 * X ^ (2 * k)
  set H : K[X] := 1 + C h1 * X ^ k + C h2 * X ^ (2 * k)
  have hXdP : X * derivative P =
      C p1 * ((k : K[X]) * X ^ k) + C p2 * (((2 * k : ℕ) : K[X]) * X ^ (2 * k)) := by
    dsimp only [P]
    rw [derivative_add, derivative_add, derivative_one, zero_add, mul_add,
      X_mul_derivative_C_mul_X_pow, X_mul_derivative_C_mul_X_pow]
  -- Expand heq into a polynomial in X^k
  have hexp :
      C (8 * ((k : K) + 1) * p1 - 6 * h1) * X ^ k
      + C (8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2) * X ^ (2 * k)
      + C (8 * (3 * (k : K) + 2) * p1 * p2 - 6 * h1 * h2) * X ^ (3 * k)
      + C (8 * (2 * (k : K) + 1) * p2 ^ 2 - 3 * h2 ^ 2) * X ^ (4 * k) = 0 := by
    have hsub : 8 * P * (X * derivative P) + 8 * P ^ 2 - 8 * P + 3 - 3 * H ^ 2 = 0 := by
      rw [derivative_sq] at heq
      linear_combination heq
    rw [hXdP] at hsub
    dsimp only [P, H] at hsub
    have hpow2 : (X ^ k : K[X]) ^ 2 = X ^ (2 * k) := by rw [← pow_mul]; ring_nf
    have hpow3 : (X ^ k : K[X]) * X ^ (2 * k) = X ^ (3 * k) := by rw [← pow_add]; ring_nf
    have hpow4 : (X ^ (2 * k) : K[X]) ^ 2 = X ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have hCnat : ∀ n : ℕ, (n : K[X]) = C (n : K) := fun n => (map_natCast C n).symm
    have hCofNat : ∀ n : ℕ, (OfNat.ofNat n : K[X]) = C (OfNat.ofNat n : K) :=
      fun n => (map_ofNat C n).symm
    have h1 :
        C (8 * ((k : K) + 1) * p1 - 6 * h1) * X ^ k
        + C (8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2) * X ^ (2 * k)
        + C (8 * (3 * (k : K) + 2) * p1 * p2 - 6 * h1 * h2) * X ^ (3 * k)
        + C (8 * (2 * (k : K) + 1) * p2 ^ 2 - 3 * h2 ^ 2) * X ^ (4 * k)
        = 8 * (1 + C p1 * X ^ k + C p2 * X ^ (2 * k))
            * (C p1 * ((k : K[X]) * X ^ k) + C p2 * (((2 * k : ℕ) : K[X]) * X ^ (2 * k)))
          + 8 * (1 + C p1 * X ^ k + C p2 * X ^ (2 * k)) ^ 2
          - 8 * (1 + C p1 * X ^ k + C p2 * X ^ (2 * k))
          + 3 - 3 * (1 + C h1 * X ^ k + C h2 * X ^ (2 * k)) ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_one, map_ofNat, Nat.cast_mul,
        Nat.cast_ofNat]
      linear_combination
        -(8 * C p1 ^ 2 * (k : K[X]) + 8 * C p1 ^ 2 - 3 * C h1 ^ 2) * hpow2
        -(24 * C p1 * C p2 * (k : K[X]) + 16 * C p1 * C p2 - 6 * C h1 * C h2) * hpow3
        -(16 * C p2 ^ 2 * (k : K[X]) + 8 * C p2 ^ 2 - 3 * C h2 ^ 2) * hpow4
    rw [h1, hsub]
  -- Extract coefficients at k, 2k, 3k, 4k
  have hc1 : 8 * ((k : K) + 1) * p1 - 6 * h1 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff k) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h2 : k ≠ 2 * k := by omega
    have h3 : k ≠ 3 * k := by omega
    have h4 : k ≠ 4 * k := by omega
    simp only [ite_true, h2, h3, h4, ite_false, add_zero] at h
    exact h
  have hc2 : 8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (2 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 2 * k ≠ k := by omega
    have h3 : 2 * k ≠ 3 * k := by omega
    have h4 : 2 * k ≠ 4 * k := by omega
    simp only [ite_true, h1', h3, h4, ite_false, zero_add, add_zero] at h
    exact h
  have hc3 : 8 * (3 * (k : K) + 2) * p1 * p2 - 6 * h1 * h2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (3 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 3 * k ≠ k := by omega
    have h2' : 3 * k ≠ 2 * k := by omega
    have h4 : 3 * k ≠ 4 * k := by omega
    simp only [ite_true, h1', h2', h4, ite_false, zero_add, add_zero] at h
    exact h
  have hc4 : 8 * (2 * (k : K) + 1) * p2 ^ 2 - 3 * h2 ^ 2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (4 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 4 * k ≠ k := by omega
    have h2' : 4 * k ≠ 2 * k := by omega
    have h3' : 4 * k ≠ 3 * k := by omega
    simp only [ite_true, h1', h2', h3', ite_false, zero_add] at h
    exact h
  by_cases hp1 : p1 = 0
  · -- Degenerate case p1 = 0: h1 = 0, 6 h2 = 8(2k+1)p2, 3 h2^2 = 8(2k+1)p2^2 => (4k-1)(2k+1)p2^2 = 0
    subst hp1
    have hh1 : h1 = 0 := by
      have : (6 : K) * h1 = 0 := by linear_combination -hc1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hh2 : 3 * h2 = 4 * (2 * (k : K) + 1) * p2 := by
      rw [hh1] at hc2
      linear_combination -(1 / 2 : K) * hc2
    have hbad : (2 * (k : K) + 1) * (4 * (k : K) - 1) * p2 ^ 2 = 0 := by
      have hsq : (3 * h2) ^ 2 = (4 * (2 * (k : K) + 1) * p2) ^ 2 := congrArg (· ^ 2) hh2
      linear_combination (1 / 8 : K) * hsq + (3 / 8 : K) * hc4
    have hpos1 : (0 : ℤ) < 2 * (k : ℤ) + 1 := by omega
    have hpos2 : (0 : ℤ) < 4 * (k : ℤ) - 1 := by omega
    have hne1 : (2 * (k : K) + 1) ≠ 0 := by exact_mod_cast (ne_of_gt hpos1)
    have hne2 : (4 * (k : K) - 1) ≠ 0 := by exact_mod_cast (ne_of_gt hpos2)
    have hp2sq : p2 ^ 2 = 0 :=
      (mul_eq_zero.mp hbad).resolve_left (mul_ne_zero hne1 hne2)
    exact hp2 (pow_eq_zero hp2sq)
  · -- Non-degenerate case p1 ≠ 0: 3 h1 = 4(k+1)p1, so (k+1) h2 = (3k+2) p2, plug into hc4
    have hh1 : 3 * h1 = 4 * ((k : K) + 1) * p1 := by linear_combination -(1 / 2 : K) * hc1
    have hh2_fac : p1 * (8 * ((k : K) + 1) * h2 - 8 * (3 * (k : K) + 2) * p2) = 0 := by
      linear_combination -hc3 - 2 * h2 * hh1
    have hh2 : ((k : K) + 1) * h2 = (3 * (k : K) + 2) * p2 := by
      have h0 := (mul_eq_zero.mp hh2_fac).resolve_left hp1
      linear_combination (1 / 8 : K) * h0
    have hobs :
        (16 * (k : K) ^ 3 + 13 * (k : K) ^ 2 - 4 * (k : K) - 4) * p2 ^ 2 = 0 := by
      have hsq : (((k : K) + 1) * h2) ^ 2 = ((3 * (k : K) + 2) * p2) ^ 2 := congrArg (· ^ 2) hh2
      linear_combination ((k : K) + 1) ^ 2 * hc4 + 3 * hsq
    have hne : (16 * (k : K) ^ 3 + 13 * (k : K) ^ 2 - 4 * (k : K) - 4) ≠ 0 := by
      exact_mod_cast (ne_of_gt (deg2_obstruction_pos k hk))
    have hp2sq : p2 ^ 2 = 0 := (mul_eq_zero.mp hobs).resolve_left hne
    exact hp2 (pow_eq_zero hp2sq)

/-!
## Theorem W6-B: All-`k` Closure of the Asymmetric Degree-3-in-`X^k` Family (`M = 3k = 9, 15, 21, ...`)
-/

/-- The three obstruction polynomials for `M = 3k` (`d = 3`). -/
def delta3 (k : ℤ) : ℤ := 96 * k ^ 3 + 53 * k ^ 2 - 4 * k - 4
def Q1 (k : ℤ) : ℤ := 486 * k ^ 5 + 699 * k ^ 4 + 180 * k ^ 3 - 169 * k ^ 2 - 104 * k - 16
def Q2 (k : ℤ) : ℤ := 972 * k ^ 5 + 696 * k ^ 4 - 273 * k ^ 3 - 263 * k ^ 2 + 8 * k + 16

lemma delta3_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℤ) < delta3 (k : ℤ) := by
  unfold delta3
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  nlinarith [sq_nonneg ((k : ℤ) - 1)]

lemma Q1_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℤ) < Q1 (k : ℤ) := by
  unfold Q1
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have h2 : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
  have h3 : (1 : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith
  have h4 : (1 : ℤ) ≤ (k : ℤ) ^ 4 := by nlinarith
  have h5 : (k : ℤ) ^ 2 ≤ (k : ℤ) ^ 5 := by nlinarith
  have h5a : (k : ℤ) ≤ (k : ℤ) ^ 5 := by nlinarith
  nlinarith

lemma Q2_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℤ) < Q2 (k : ℤ) := by
  unfold Q2
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have h2 : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
  have h3 : (1 : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith
  have h4 : (1 : ℤ) ≤ (k : ℤ) ^ 4 := by nlinarith
  have h35 : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 5 := by nlinarith
  have h25 : (k : ℤ) ^ 2 ≤ (k : ℤ) ^ 5 := by nlinarith
  nlinarith

/-- Pure algebraic core of Theorem W6-B (normalized `p1 = 1` system over any `CharZero` field). -/
lemma eq83_degree3_xk_normalized_impossible {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k) (p2 p3 h1 h2 h3 : K) (hp3 : p3 ≠ 0)
    (he1 : 8 * ((k : K) + 1) - 6 * h1 = 0)
    (he2 : 8 * ((k : K) + 1) + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2 = 0)
    (he3 : 8 * (3 * (k : K) + 2) * p2 + 8 * (3 * (k : K) + 1) * p3 - 6 * h1 * h2 - 6 * h3 = 0)
    (he4 : 8 * (2 * (k : K) + 1) * p2 ^ 2 + 16 * (2 * (k : K) + 1) * p3 - 6 * h1 * h3 - 3 * h2 ^ 2 = 0)
    (he5 : 8 * (5 * (k : K) + 2) * p2 * p3 - 6 * h2 * h3 = 0)
    (he6 : 8 * (3 * (k : K) + 1) * p3 ^ 2 - 3 * h3 ^ 2 = 0) :
    False := by
  set t : K := h3 / p3
  have hh3 : h3 = t * p3 := (div_mul_cancel₀ h3 hp3).symm
  have ht2 : 3 * t ^ 2 - 8 * (3 * (k : K) + 1) = 0 := by
    have hmul : p3 ^ 2 * (3 * t ^ 2 - 8 * (3 * (k : K) + 1)) = 0 := by
      rw [hh3] at he6
      linear_combination -he6
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hp3)
  have hh1 : 3 * h1 = 4 * ((k : K) + 1) := by linear_combination -(1 / 2 : K) * he1
  have hh2_lin : 9 * h2 = 12 * (2 * (k : K) + 1) * p2 - 4 * ((k : K) + 1) * (2 * (k : K) - 1) := by
    have hsq : (3 * h1) ^ 2 = (4 * ((k : K) + 1)) ^ 2 := congrArg (· ^ 2) hh1
    linear_combination -(3 / 2 : K) * he2 - (1 / 2 : K) * hsq
  have he5' : 3 * h2 * t = 4 * (5 * (k : K) + 2) * p2 := by
    have hmul : p3 * (3 * h2 * t - 4 * (5 * (k : K) + 2) * p2) = 0 := by
      rw [hh3] at he5
      linear_combination -(1 / 2 : K) * he5
    have h0 := (mul_eq_zero.mp hmul).resolve_left hp3
    linear_combination h0
  set Δ : K := 96 * (k : K) ^ 3 + 53 * (k : K) ^ 2 - 4 * (k : K) - 4
  set P2 : K := ((k : K) + 1) * (2 * (k : K) - 1) * (8 * (3 * (k : K) + 1) * (2 * (k : K) + 1) + 3 * (5 * (k : K) + 2) * t)
  set H2 : K := 4 * ((k : K) + 1) * (2 * (k : K) - 1) * (5 * (k : K) + 2) * ((2 * (k : K) + 1) * t + (5 * (k : K) + 2))
  have hP2 : 3 * Δ * p2 = P2 := by
    have hlin : 3 * ((2 * (k : K) + 1) * t - (5 * (k : K) + 2)) * p2 = ((k : K) + 1) * (2 * (k : K) - 1) * t := by
      linear_combination (1 / 4 : K) * (t * hh2_lin - 3 * he5')
    linear_combination
      3 * ((2 * (k : K) + 1) * t + (5 * (k : K) + 2)) * hlin
      - (3 * (2 * (k : K) + 1) ^ 2 * p2 - ((k : K) + 1) * (2 * (k : K) - 1) * (2 * (k : K) + 1)) * ht2
  have hH2 : 3 * Δ * h2 = H2 := by
    linear_combination (1 / 3 : K) * (Δ * hh2_lin + 4 * (2 * (k : K) + 1) * hP2)
  set R3 : K := 8 * ((k : K) + 1) * H2 - 8 * (3 * (k : K) + 2) * P2
  set R4 : K := 3 * H2 ^ 2 - 8 * (2 * (k : K) + 1) * P2 ^ 2
  have hR3 : 3 * Δ * (8 * (3 * (k : K) + 1) - 6 * t) * p3 = R3 := by
    rw [hh3] at he3
    linear_combination
      3 * Δ * he3 + 2 * Δ * h2 * hh1 + 8 * ((k : K) + 1) * hH2 - 8 * (3 * (k : K) + 2) * hP2
  have hR4 : 9 * Δ ^ 2 * (16 * (2 * (k : K) + 1) - 8 * ((k : K) + 1) * t) * p3 = R4 := by
    rw [hh3] at he4
    linear_combination
      9 * Δ ^ 2 * he4 + 6 * Δ ^ 2 * t * p3 * hh1
      + (3 * Δ * h2 + H2) * hH2 - 8 * (2 * (k : K) + 1) * (3 * Δ * p2 + P2) * hP2
  have helim : 3 * Δ * (16 * (2 * (k : K) + 1) - 8 * ((k : K) + 1) * t) * R3 - (8 * (3 * (k : K) + 1) - 6 * t) * R4 = 0 := by
    linear_combination
      -3 * Δ * (16 * (2 * (k : K) + 1) - 8 * ((k : K) + 1) * t) * hR3
      + (8 * (3 * (k : K) + 1) - 6 * t) * hR4
  set A0 : K := 3 * (38880 * (k : K) ^ 7 + 75822 * (k : K) ^ 6 + 45795 * (k : K) ^ 5 + 2661 * (k : K) ^ 4
      - 6216 * (k : K) ^ 3 - 1444 * (k : K) ^ 2 + 192 * (k : K) + 64)
  set B0 : K := -4 * (46656 * (k : K) ^ 8 + 148914 * (k : K) ^ 7 + 157755 * (k : K) ^ 6 + 59526 * (k : K) ^ 5
      - 5519 * (k : K) ^ 4 - 9000 * (k : K) ^ 3 - 1292 * (k : K) ^ 2 + 288 * (k : K) + 64)
  set q0 : K :=
    -645120 * (k : K) ^ 9 - 1747968 * (k : K) ^ 8 - 1291648 * (k : K) ^ 7 + 293568 * (k : K) ^ 6
    + 667136 * (k : K) ^ 5 + 126080 * (k : K) ^ 4 - 88192 * (k : K) ^ 3 - 27712 * (k : K) ^ 2
    + 3072 * (k : K) + 1280
    + t * (38400 * (k : K) ^ 8 + 78720 * (k : K) ^ 7 + 20544 * (k : K) ^ 6 - 42720 * (k : K) ^ 5
      - 20400 * (k : K) ^ 4 + 6528 * (k : K) ^ 3 + 3984 * (k : K) ^ 2 - 192 * (k : K) - 192)
  have hlin_t : 32 * ((k : K) + 1) * (2 * (k : K) - 1) * (A0 * t + B0) = 0 := by
    linear_combination helim - q0 * ht2
  have hk1_ne : ((k : K) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < (k : ℤ) + 1 by omega).ne'
  have hk21_ne : (2 * (k : K) - 1) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < 2 * (k : ℤ) - 1 by omega).ne'
  have h32_ne : (32 : K) * ((k : K) + 1) * (2 * (k : K) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hk1_ne) hk21_ne
  have hAB : A0 * t + B0 = 0 := (mul_eq_zero.mp hlin_t).resolve_left h32_ne
  have hnorm_zero : 3 * B0 ^ 2 - 8 * (3 * (k : K) + 1) * A0 ^ 2 = 0 := by
    linear_combination (3 * B0 - 3 * A0 * t) * hAB + A0 ^ 2 * ht2
  have hnorm_fac :
      3 * B0 ^ 2 - 8 * (3 * (k : K) + 1) * A0 ^ 2
        = 24 * ((delta3 (k : ℤ) : K) ^ 2 * (Q1 (k : ℤ) : K) * (Q2 (k : ℤ) : K)) := by
    dsimp only [A0, B0, delta3, Q1, Q2]
    push_cast
    ring
  rw [hnorm_fac] at hnorm_zero
  have hd_ne : (delta3 (k : ℤ) : K) ≠ 0 := by exact_mod_cast (ne_of_gt (delta3_pos k hk))
  have hq1_ne : (Q1 (k : ℤ) : K) ≠ 0 := by exact_mod_cast (ne_of_gt (Q1_pos k hk))
  have hq2_ne : (Q2 (k : ℤ) : K) ≠ 0 := by exact_mod_cast (ne_of_gt (Q2_pos k hk))
  have hprod_ne : (24 : K) * ((delta3 (k : ℤ) : K) ^ 2 * (Q1 (k : ℤ) : K) * (Q2 (k : ℤ) : K)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_ne) hq1_ne) hq2_ne)
  exact hprod_ne hnorm_zero

/-- **Theorem W6-B (`M = 3k` Infinite-Family Closure, covering odd `M = 9, 15, 21, 27, ...`)**:
For every `k ≥ 1`, over any field `K` of characteristic `0`, there is no solution
`P = 1 + p1 * X^k + p2 * X^(2k) + p3 * X^(3k)`, `H = 1 + h1 * X^k + h2 * X^(2k) + h3 * X^(3k)`
with `p3 ≠ 0` to `4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2`. -/
theorem eq83_degree3_xk_impossible {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k) (p1 p2 p3 h1 h2 h3 : K) (hp3 : p3 ≠ 0)
    (heq :
      let P : K[X] := 1 + C p1 * X ^ k + C p2 * X ^ (2 * k) + C p3 * X ^ (3 * k)
      let H : K[X] := 1 + C h1 * X ^ k + C h2 * X ^ (2 * k) + C h3 * X ^ (3 * k)
      4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2) :
    False := by
  dsimp only at heq
  set P : K[X] := 1 + C p1 * X ^ k + C p2 * X ^ (2 * k) + C p3 * X ^ (3 * k)
  set H : K[X] := 1 + C h1 * X ^ k + C h2 * X ^ (2 * k) + C h3 * X ^ (3 * k)
  have hXdP : X * derivative P =
      C p1 * ((k : K[X]) * X ^ k)
      + C p2 * (((2 * k : ℕ) : K[X]) * X ^ (2 * k))
      + C p3 * (((3 * k : ℕ) : K[X]) * X ^ (3 * k)) := by
    dsimp only [P]
    rw [derivative_add, derivative_add, derivative_add, derivative_one, zero_add,
      mul_add, mul_add,
      X_mul_derivative_C_mul_X_pow, X_mul_derivative_C_mul_X_pow, X_mul_derivative_C_mul_X_pow]
  have hexp :
      C (8 * ((k : K) + 1) * p1 - 6 * h1) * X ^ k
      + C (8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2) * X ^ (2 * k)
      + C (8 * (3 * (k : K) + 2) * p1 * p2 + 8 * (3 * (k : K) + 1) * p3 - 6 * h1 * h2 - 6 * h3) * X ^ (3 * k)
      + C (8 * (2 * (k : K) + 1) * p2 ^ 2 + 16 * (2 * (k : K) + 1) * p1 * p3 - 6 * h1 * h3 - 3 * h2 ^ 2) * X ^ (4 * k)
      + C (8 * (5 * (k : K) + 2) * p2 * p3 - 6 * h2 * h3) * X ^ (5 * k)
      + C (8 * (3 * (k : K) + 1) * p3 ^ 2 - 3 * h3 ^ 2) * X ^ (6 * k) = 0 := by
    have hsub : 8 * P * (X * derivative P) + 8 * P ^ 2 - 8 * P + 3 - 3 * H ^ 2 = 0 := by
      rw [derivative_sq] at heq
      linear_combination heq
    rw [hXdP] at hsub
    dsimp only [P, H] at hsub
    have hpow2 : (X ^ k : K[X]) ^ 2 = X ^ (2 * k) := by rw [← pow_mul]; ring_nf
    have hpow3 : (X ^ k : K[X]) * X ^ (2 * k) = X ^ (3 * k) := by rw [← pow_add]; ring_nf
    have hpow4a : (X ^ (2 * k) : K[X]) ^ 2 = X ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have hpow4b : (X ^ k : K[X]) * X ^ (3 * k) = X ^ (4 * k) := by rw [← pow_add]; ring_nf
    have hpow5 : (X ^ (2 * k) : K[X]) * X ^ (3 * k) = X ^ (5 * k) := by rw [← pow_add]; ring_nf
    have hpow6 : (X ^ (3 * k) : K[X]) ^ 2 = X ^ (6 * k) := by rw [← pow_mul]; ring_nf
    have h1 :
        C (8 * ((k : K) + 1) * p1 - 6 * h1) * X ^ k
        + C (8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2) * X ^ (2 * k)
        + C (8 * (3 * (k : K) + 2) * p1 * p2 + 8 * (3 * (k : K) + 1) * p3 - 6 * h1 * h2 - 6 * h3) * X ^ (3 * k)
        + C (8 * (2 * (k : K) + 1) * p2 ^ 2 + 16 * (2 * (k : K) + 1) * p1 * p3 - 6 * h1 * h3 - 3 * h2 ^ 2) * X ^ (4 * k)
        + C (8 * (5 * (k : K) + 2) * p2 * p3 - 6 * h2 * h3) * X ^ (5 * k)
        + C (8 * (3 * (k : K) + 1) * p3 ^ 2 - 3 * h3 ^ 2) * X ^ (6 * k)
        = 8 * (1 + C p1 * X ^ k + C p2 * X ^ (2 * k) + C p3 * X ^ (3 * k))
            * (C p1 * ((k : K[X]) * X ^ k)
              + C p2 * (((2 * k : ℕ) : K[X]) * X ^ (2 * k))
              + C p3 * (((3 * k : ℕ) : K[X]) * X ^ (3 * k)))
          + 8 * (1 + C p1 * X ^ k + C p2 * X ^ (2 * k) + C p3 * X ^ (3 * k)) ^ 2
          - 8 * (1 + C p1 * X ^ k + C p2 * X ^ (2 * k) + C p3 * X ^ (3 * k))
          + 3 - 3 * (1 + C h1 * X ^ k + C h2 * X ^ (2 * k) + C h3 * X ^ (3 * k)) ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_one, map_ofNat, Nat.cast_mul,
        Nat.cast_ofNat]
      linear_combination
        -(8 * C p1 ^ 2 * (k : K[X]) + 8 * C p1 ^ 2 - 3 * C h1 ^ 2) * hpow2
        -(24 * C p1 * C p2 * (k : K[X]) + 16 * C p1 * C p2 - 6 * C h1 * C h2) * hpow3
        -(16 * C p2 ^ 2 * (k : K[X]) + 8 * C p2 ^ 2 - 3 * C h2 ^ 2) * hpow4a
        -(32 * C p1 * C p3 * (k : K[X]) + 16 * C p1 * C p3 - 6 * C h1 * C h3) * hpow4b
        -(40 * C p2 * C p3 * (k : K[X]) + 16 * C p2 * C p3 - 6 * C h2 * C h3) * hpow5
        -(24 * C p3 ^ 2 * (k : K[X]) + 8 * C p3 ^ 2 - 3 * C h3 ^ 2) * hpow6
    rw [h1, hsub]
  -- Extract coefficients at k, 2k, 3k, 4k, 5k, 6k
  have hc1 : 8 * ((k : K) + 1) * p1 - 6 * h1 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff k) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h2 : k ≠ 2 * k := by omega
    have h3 : k ≠ 3 * k := by omega
    have h4 : k ≠ 4 * k := by omega
    have h5 : k ≠ 5 * k := by omega
    have h6 : k ≠ 6 * k := by omega
    simp only [ite_true, h2, h3, h4, h5, h6, ite_false, add_zero] at h
    exact h
  have hc2 : 8 * ((k : K) + 1) * p1 ^ 2 + 8 * (2 * (k : K) + 1) * p2 - 3 * h1 ^ 2 - 6 * h2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (2 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 2 * k ≠ k := by omega
    have h3 : 2 * k ≠ 3 * k := by omega
    have h4 : 2 * k ≠ 4 * k := by omega
    have h5 : 2 * k ≠ 5 * k := by omega
    have h6 : 2 * k ≠ 6 * k := by omega
    simp only [ite_true, h1', h3, h4, h5, h6, ite_false, zero_add, add_zero] at h
    exact h
  have hc3 : 8 * (3 * (k : K) + 2) * p1 * p2 + 8 * (3 * (k : K) + 1) * p3 - 6 * h1 * h2 - 6 * h3 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (3 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 3 * k ≠ k := by omega
    have h2' : 3 * k ≠ 2 * k := by omega
    have h4 : 3 * k ≠ 4 * k := by omega
    have h5 : 3 * k ≠ 5 * k := by omega
    have h6 : 3 * k ≠ 6 * k := by omega
    simp only [ite_true, h1', h2', h4, h5, h6, ite_false, zero_add, add_zero] at h
    exact h
  have hc4 : 8 * (2 * (k : K) + 1) * p2 ^ 2 + 16 * (2 * (k : K) + 1) * p1 * p3 - 6 * h1 * h3 - 3 * h2 ^ 2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (4 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 4 * k ≠ k := by omega
    have h2' : 4 * k ≠ 2 * k := by omega
    have h3' : 4 * k ≠ 3 * k := by omega
    have h5 : 4 * k ≠ 5 * k := by omega
    have h6 : 4 * k ≠ 6 * k := by omega
    simp only [ite_true, h1', h2', h3', h5, h6, ite_false, zero_add, add_zero] at h
    exact h
  have hc5 : 8 * (5 * (k : K) + 2) * p2 * p3 - 6 * h2 * h3 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (5 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 5 * k ≠ k := by omega
    have h2' : 5 * k ≠ 2 * k := by omega
    have h3' : 5 * k ≠ 3 * k := by omega
    have h4' : 5 * k ≠ 4 * k := by omega
    have h6 : 5 * k ≠ 6 * k := by omega
    simp only [ite_true, h1', h2', h3', h4', h6, ite_false, zero_add, add_zero] at h
    exact h
  have hc6 : 8 * (3 * (k : K) + 1) * p3 ^ 2 - 3 * h3 ^ 2 = 0 := by
    have h := congrArg (fun f : K[X] => f.coeff (6 * k)) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_zero] at h
    have h1' : 6 * k ≠ k := by omega
    have h2' : 6 * k ≠ 2 * k := by omega
    have h3' : 6 * k ≠ 3 * k := by omega
    have h4' : 6 * k ≠ 4 * k := by omega
    have h5' : 6 * k ≠ 5 * k := by omega
    simp only [ite_true, h1', h2', h3', h4', h5', ite_false, zero_add] at h
    exact h
  by_cases hp1 : p1 = 0
  · -- Degenerate case p1 = 0: forces h1 = 0, then p2 = h2 = 0, then (6k-1)(3k+1)p3^2 = 0
    subst hp1
    have hh1 : h1 = 0 := by
      have : (6 : K) * h1 = 0 := by linear_combination -hc1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hh1] at hc2 hc3 hc4
    have hh2 : 3 * h2 = 4 * (2 * (k : K) + 1) * p2 := by linear_combination -(1 / 2 : K) * hc2
    have hp2_zero : p2 = 0 := by
      have hbad : (2 * (k : K) + 1) * (4 * (k : K) - 1) * p2 ^ 2 = 0 := by
        have hsq : (3 * h2) ^ 2 = (4 * (2 * (k : K) + 1) * p2) ^ 2 := congrArg (· ^ 2) hh2
        linear_combination (1 / 8 : K) * hsq + (3 / 8 : K) * hc4
      have hne1 : (2 * (k : K) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < 2 * (k : ℤ) + 1 by omega).ne'
      have hne2 : (4 * (k : K) - 1) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < 4 * (k : ℤ) - 1 by omega).ne'
      exact pow_eq_zero ((mul_eq_zero.mp hbad).resolve_left (mul_ne_zero hne1 hne2))
    have hh3 : 3 * h3 = 4 * (3 * (k : K) + 1) * p3 := by linear_combination -(1 / 2 : K) * hc3
    have hbad3 : (3 * (k : K) + 1) * (6 * (k : K) - 1) * p3 ^ 2 = 0 := by
      have hsq : (3 * h3) ^ 2 = (4 * (3 * (k : K) + 1) * p3) ^ 2 := congrArg (· ^ 2) hh3
      linear_combination (1 / 8 : K) * hsq + (3 / 8 : K) * hc6
    have hne1 : (3 * (k : K) + 1) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < 3 * (k : ℤ) + 1 by omega).ne'
    have hne2 : (6 * (k : K) - 1) ≠ 0 := by exact_mod_cast (show (0 : ℤ) < 6 * (k : ℤ) - 1 by omega).ne'
    exact hp3 (pow_eq_zero ((mul_eq_zero.mp hbad3).resolve_left (mul_ne_zero hne1 hne2)))
  · -- Non-degenerate case p1 ≠ 0: rescale by p1 to normalize p1 = 1!
    have hp1_2 : p1 ^ 2 ≠ 0 := pow_ne_zero 2 hp1
    have hp1_3 : p1 ^ 3 ≠ 0 := pow_ne_zero 3 hp1
    have hp1_4 : p1 ^ 4 ≠ 0 := pow_ne_zero 4 hp1
    have hp1_5 : p1 ^ 5 ≠ 0 := pow_ne_zero 5 hp1
    have hp1_6 : p1 ^ 6 ≠ 0 := pow_ne_zero 6 hp1
    refine eq83_degree3_xk_normalized_impossible k hk
      (p2 / p1 ^ 2) (p3 / p1 ^ 3) (h1 / p1) (h2 / p1 ^ 2) (h3 / p1 ^ 3)
      (div_ne_zero hp3 hp1_3) ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp [hp1]; linear_combination hc1
    · field_simp [hp1]; linear_combination hc2
    · field_simp [hp1]; linear_combination hc3
    · field_simp [hp1]; linear_combination hc4
    · field_simp [hp1]; linear_combination hc5
    · field_simp [hp1]; linear_combination hc6

/-!
## Meta-Obstructions: Exact `M = 9 (mod 67)` Solution & Hensel 2-Adic Root Witness
-/

/-- **Meta-Obstruction 1 (`M = 9 (mod 67)` Non-Binomial Asymmetric Solution)**:
Over `ZMod 67` (`p = 67 > 2M = 18`), `P = 1 + X^3 + 65*X^6 + 34*X^9` and
`H = 1 + 50*X^3 + 32*X^6 + 30*X^9` satisfy Eq. (83) identically.
Hence no purely algebraic / mod-`p` (`p > 2M`) argument can close odd `M ≥ 9`. -/
theorem control_system_M9_mod67 :
    let P : (ZMod 67)[X] := 1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9
    let H : (ZMod 67)[X] := 1 + 50 * X ^ 3 + 32 * X ^ 6 + 30 * X ^ 9
    4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2 := by
  intro P H
  have hXdP : X * derivative P = 3 * X ^ 3 + 390 * X ^ 6 + 306 * X ^ 9 := by
    dsimp only [P]
    rw [derivative_add, derivative_add, derivative_add, derivative_one, zero_add,
      mul_add, mul_add]
    have h3 : X * derivative (X ^ 3 : (ZMod 67)[X]) = 3 * X ^ 3 := by
      simpa using (X_mul_derivative_X_pow (R := ZMod 67) 3)
    have h6 : X * derivative ((65 : (ZMod 67)[X]) * X ^ 6) = 390 * X ^ 6 := by
      have hc : (65 : (ZMod 67)[X]) = C (65 : ZMod 67) := (map_ofNat C 65).symm
      rw [hc, X_mul_derivative_C_mul_X_pow]
      simp only [map_ofNat, Nat.cast_ofNat]
      ring
    have h9 : X * derivative ((34 : (ZMod 67)[X]) * X ^ 9) = 306 * X ^ 9 := by
      have hc : (34 : (ZMod 67)[X]) = C (34 : ZMod 67) := (map_ofNat C 34).symm
      rw [hc, X_mul_derivative_C_mul_X_pow]
      simp only [map_ofNat, Nat.cast_ofNat]
      ring
    rw [h3, h6, h9]
  rw [derivative_sq]
  have h1 : 4 * X * (2 * P * derivative P) = 8 * P * (X * derivative P) := by ring
  rw [h1, hXdP]
  dsimp only [P, H]
  apply Polynomial.ext
  intro n
  have h67 : (67 : (ZMod 67)[X]) = 0 := by
    exact_mod_cast (ZMod.natCast_self 67)
  have hdiff :
      8 * (1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9) * (3 * X ^ 3 + 390 * X ^ 6 + 306 * X ^ 9)
      + 8 * (1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9) ^ 2
      - 8 * (1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9) + 3
      - 3 * (1 + 50 * X ^ 3 + 32 * X ^ 6 + 30 * X ^ 9) ^ 2
      = 67 * (-4 * X ^ 3 + 178 * X ^ 6 + 1502 * X ^ 9 + 5584 * X ^ 12 + 7848 * X ^ 15 + 1332 * X ^ 18) := by
    ring
  have hzero :
      8 * (1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9) * (3 * X ^ 3 + 390 * X ^ 6 + 306 * X ^ 9)
      + 8 * (1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9) ^ 2
      - 8 * (1 + X ^ 3 + 65 * X ^ 6 + 34 * X ^ 9) + 3
      - 3 * (1 + 50 * X ^ 3 + 32 * X ^ 6 + 30 * X ^ 9) ^ 2 = 0 := by
    rw [hdiff, h67, zero_mul]
  exact congrArg (fun f : (ZMod 67)[X] => f.coeff n) (sub_eq_zero.mp hzero)

/-- **Meta-Obstruction 2 (Hensel 2-Adic Root Witness for `Q2`)**:
`Q2(1) ≡ 0 (mod 2)`, `Q2'(1) ≡ 1 (mod 2)`, and `Q2(1909) ≡ 0 (mod 4096)`.
By Hensel's Lemma, `Q2` has an odd 2-adic root `k_0 ∈ ℤ_2^×`, refuting any fixed-precision
mod-`2^r` obstruction across all odd `M = 3k`. -/
theorem hensel_2adic_witness_Q2 :
    Q2 1 % 2 = 0 ∧
    (4860 * (1 : ℤ) ^ 4 + 2784 * (1 : ℤ) ^ 3 - 819 * (1 : ℤ) ^ 2 - 526 * (1 : ℤ) + 8) % 2 = 1 ∧
    Q2 1909 % 4096 = 0 := by
  decide

#print axioms eq83_degree2_xk_impossible
#print axioms eq83_degree3_xk_impossible
#print axioms control_system_M9_mod67
#print axioms hensel_2adic_witness_Q2

end JC2.Wave6P1Zero
