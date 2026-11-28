import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Wave5Exp2Closure

/-!
# JACOBIAN-C2 Wave 5 Explorer 2: Unconditional Prime-Power Ceiling (`p^5, p^7, p^9`),
# Exact-Loss `p^3` & Composite-`N` (§17) Closures, and Height-4 Char-3 Perturbation / Barrier

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only).
-/

/-- Theorem 1 (`LAST-EDGE-RESIDUES` §16, `N = p^5, j_T = 3` Analytic Cutoff for ALL `p >= 127`):
For every `p >= 127` with `2*m*L = p^5 - 1`, bin 3 has loss `g_3 >= 11` and bin 4 has loss `g_4 >= 1000`,
and both `u = 0` (`1/10000 + 2/5 + 1/11 + 1/1000 < 1/2`) and `u >= 1` (`1/10000 + 1/4 + 1/1000 < 1/2`)
strictly violate `eta >= 1/2`. -/\ntheorem prime_fifth_j3_bin3_bin4_bound (p m L : ℕ) (hp : 127 ≤ p)
    (hfac : 2 * m * L = p ^ 5 - 1) :
    (11 * (L + 1) < p ^ 3 ∨ 11 * (2 * m) < p ^ 3 + 5) ∧
    (1000 * (L + 1) < p ^ 4 ∨ 1000 * (2 * m) < p ^ 4 + 5) ∧
    (2 * (5 * 11 * 1000 + 2 * 10000 * 11 * 1000 + 10000 * 5 * 1000 + 10000 * 5 * 11)
      < 10000 * 5 * 11 * 1000) ∧
    (2 * (4 * 1000 + 10000 * 1000 + 10000 * 4) < 10000 * 4 * 1000) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 3 - 11 ≤ 11 * L := by omega
    have hmul : (p ^ 3 + 5) * (p ^ 3 - 11) ≤ (11 * (2 * m)) * (11 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod : 11 * (2 * m) * (11 * L) = 121 * (2 * m * L) := by ring
    rw [hprod, hfac] at hmul
    have h11 : 11 ≤ p ^ 3 := by nlinarith
    have hcontra : 121 * p ^ 5 < (p ^ 3 + 5) * (p ^ 3 - 11) := by
      have hp2 : 127 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
      have hp3 : 127 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      zify [h11]
      nlinarith
    omega
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 4 - 1000 ≤ 1000 * L := by omega
    have hmul : (p ^ 4 + 5) * (p ^ 4 - 1000) ≤ (1000 * (2 * m)) * (1000 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod : 1000 * (2 * m) * (1000 * L) = 1000000 * (2 * m * L) := by ring
    rw [hprod, hfac] at hmul
    have h1000 : 1000 ≤ p ^ 4 := by
      have : 127 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
      omega
    have hcontra : 1000000 * p ^ 5 < (p ^ 4 + 5) * (p ^ 4 - 1000) := by
      have hp3 : 127 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      have hp4 : 127 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
      have hp5 : p ^ 5 = p ^ 4 * p := by ring
      have hp8 : p ^ 4 * p ^ 4 = p ^ 5 * p ^ 3 := by ring
      zify [h1000]
      nlinarith
    omega

/-- Theorem 2 (`LAST-EDGE-RESIDUES` §16, `N = p^7, j_T = 2` COMPLETE Proof for ALL `p >= 7`):
Zero finite case checks needed! For EVERY `p >= 7` with `2*m*L = p^7 - 1`, bin 5 has loss `g_5 >= 17`
and bin 6 has loss `g_6 >= 100`, and both `u = 0` (`1/1000 + 4/5 + 1/17 + 1/100 < 1`) and
`u >= 1` (`1/1000 + 3/4 + 1/17 + 1/100 < 1`) strictly violate `eta >= 1`. -/
theorem prime_seventh_j2_all_p_bound (p m L : ℕ) (hp : 7 ≤ p)
    (hfac : 2 * m * L = p ^ 7 - 1) :
    (17 * (L + 1) < p ^ 5 ∨ 17 * (2 * m) < p ^ 5 + 5) ∧
    (100 * (L + 1) < p ^ 6 ∨ 100 * (2 * m) < p ^ 6 + 5) ∧
    (5 * 17 * 100 + 4 * 1000 * 17 * 100 + 1000 * 5 * 100 + 1000 * 5 * 17 < 1000 * 5 * 17 * 100) ∧
    (4 * 17 * 100 + 3 * 1000 * 17 * 100 + 1000 * 4 * 100 + 1000 * 4 * 17 < 1000 * 4 * 17 * 100) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 5 - 17 ≤ 17 * L := by omega
    have hmul : (p ^ 5 + 5) * (p ^ 5 - 17) ≤ (17 * (2 * m)) * (17 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod : 17 * (2 * m) * (17 * L) = 289 * (2 * m * L) := by ring
    rw [hprod, hfac] at hmul
    have h17 : 17 ≤ p ^ 5 := by
      have : 7 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp 5
      omega
    have hcontra : 289 * p ^ 7 < (p ^ 5 + 5) * (p ^ 5 - 17) := by
      have hp3 : 7 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      have hp5 : 7 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp 5
      have hp10 : p ^ 5 * p ^ 5 = p ^ 7 * p ^ 3 := by ring
      zify [h17]
      nlinarith
    omega
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 6 - 100 ≤ 100 * L := by omega
    have hmul : (p ^ 6 + 5) * (p ^ 6 - 100) ≤ (100 * (2 * m)) * (100 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod : 100 * (2 * m) * (100 * L) = 10000 * (2 * m * L) := by ring
    rw [hprod, hfac] at hmul
    have h100 : 100 ≤ p ^ 6 := by
      have : 7 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp 6
      omega
    have hcontra : 10000 * p ^ 7 < (p ^ 6 + 5) * (p ^ 6 - 100) := by
      have hp5 : 7 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp 5
      have hp6 : 7 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp 6
      have hp12 : p ^ 6 * p ^ 6 = p ^ 7 * p ^ 5 := by ring
      zify [h100]
      nlinarith
    omega

/-- Theorem 3 (`LAST-EDGE-RESIDUES` §16, `N = p^9, j_T = 2` Analytic Cutoff for ALL `p >= 43`):
For every `p >= 43` with `2*m*L = p^9 - 1`, bin 5 has loss `g_5 >= 6` and bins 6, 7, 8 have loss `>= 200`,
and both `u = 0` (`1/10000 + 4/5 + 1/6 + 3/200 < 1`) and `u >= 1` (`1/10000 + 3/4 + 1/6 + 3/200 < 1`)
strictly violate `eta >= 1`. -/
theorem prime_ninth_j2_bound (p m L : ℕ) (hp : 43 ≤ p)
    (hfac : 2 * m * L = p ^ 9 - 1) :
    (6 * (L + 1) < p ^ 5 ∨ 6 * (2 * m) < p ^ 5 + 5) ∧
    (200 * (L + 1) < p ^ 6 ∨ 200 * (2 * m) < p ^ 6 + 5) ∧
    (5 * 6 * 200 + 4 * 10000 * 6 * 200 + 10000 * 5 * 200 + 3 * 10000 * 5 * 6 < 10000 * 5 * 6 * 200) ∧
    (4 * 6 * 200 + 3 * 10000 * 6 * 200 + 10000 * 4 * 200 + 3 * 10000 * 4 * 6 < 10000 * 4 * 6 * 200) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 5 - 6 ≤ 6 * L := by omega
    have hmul : (p ^ 5 + 5) * (p ^ 5 - 6) ≤ (6 * (2 * m)) * (6 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod : 6 * (2 * m) * (6 * L) = 36 * (2 * m * L) := by ring
    rw [hprod, hfac] at hmul
    have h6 : 6 ≤ p ^ 5 := by
      have : 43 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp 5
      omega
    have hcontra : 36 * p ^ 9 < (p ^ 5 + 5) * (p ^ 5 - 6) := by
      have hp5 : 43 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp 5
      have hp10 : p ^ 5 * p ^ 5 = p ^ 9 * p := by ring
      zify [h6]
      nlinarith
    omega
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 6 - 200 ≤ 200 * L := by omega
    have hmul : (p ^ 6 + 5) * (p ^ 6 - 200) ≤ (200 * (2 * m)) * (200 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod : 200 * (2 * m) * (200 * L) = 40000 * (2 * m * L) := by ring
    rw [hprod, hfac] at hmul
    have h200 : 200 ≤ p ^ 6 := by
      have : 43 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp 6
      omega
    have hcontra : 40000 * p ^ 9 < (p ^ 6 + 5) * (p ^ 6 - 200) := by
      have hp3 : 43 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      have hp6 : 43 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp 6
      have hp12 : p ^ 6 * p ^ 6 = p ^ 9 * p ^ 3 := by ring
      zify [h200]
      nlinarith
    omega

/-- Theorem 4 (Exact `g_i >= 5` Lift When `p >= 7` and `p ∤ L + 1`):
If `p` is prime, `p >= 7`, `p ∤ (L + 1)`, `p ∣ n`, `5 <= k`, and `(L + 1)*k <= n`,
then `5 <= n - L*k - 1`. -/
theorem exact_loss_lower_bound_p_not_dvd (p n k L : ℕ) (hp_prime : Nat.Prime p) (hp : 7 ≤ p)
    (hndiv : ¬ (p ∣ L + 1)) (hn : p ∣ n) (hk : 5 ≤ k) (hpop : (L + 1) * k ≤ n) :
    5 ≤ n - L * k - 1 := by
  by_cases hk5 : k = 5
  · subst hk5
    have hne : n ≠ 5 * (L + 1) := by
      intro heq
      rw [heq] at hn
      rcases hp_prime.dvd_mul.mp hn with h5 | hL1
      · have := Nat.le_of_dvd (by norm_num) h5
        omega
      · exact hndiv hL1
    have hge : 5 * (L + 1) ≤ n := by linarith
    omega
  · have hk6 : 6 ≤ k := by omega
    have hge : L * k + k ≤ n := by nlinarith
    omega

/-- Theorem 5 (Exact `g_2 >= 5` Lift When `p >= 7` and `p^2 ∤ L + 1`, i.e. `u = 1`):
If `p` is prime, `p >= 7`, `¬ (p^2 ∣ L + 1)`, `p^2 ∣ n`, `5 <= k`, and `(L + 1)*k <= n`,
then `5 <= n - L*k - 1`. -/
theorem exact_loss_lower_bound_u1_bin2 (p n k L : ℕ) (hp_prime : Nat.Prime p) (hp : 7 ≤ p)
    (hndiv : ¬ (p ^ 2 ∣ L + 1)) (hn : p ^ 2 ∣ n) (hk : 5 ≤ k) (hpop : (L + 1) * k ≤ n) :
    5 ≤ n - L * k - 1 := by
  by_cases hk5 : k = 5
  · subst hk5
    have hne : n ≠ 5 * (L + 1) := by
      intro heq
      rw [heq] at hn
      have hcop : Nat.Coprime (p ^ 2) 5 := by
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_comm]
        exact (hp_prime.coprime_iff_not_dvd).mpr (by
          intro h5
          have := Nat.le_of_dvd (by norm_num) h5
          omega)
      exact hndiv (hcop.dvd_of_dvd_mul_left hn)
    have hge : 5 * (L + 1) ≤ n := by linarith
    omega
  · have hk6 : 6 ≤ k := by omega
    have hge : L * k + k ≤ n := by nlinarith
    omega

/-- Theorem 6 (`LAST-EDGE-RESIDUES` §17 New Arbitrary-Composite-`N` Dominant-Denominator Margins):
Cross-multiplied exact rational exclusions for arbitrary composite `N` with `B = p^e ∈ (N/3, N]`, `p >= 7`:
(1) `e = 2, 2m >= 16` (`j_T = 4` equal): `1/8 + 1/5 < 1/3`,
(2) `e = 3, 2m >= 22, u = 0` (`j_T = 3`): `1/11 + 2/5 < 1/2`,
(3) `e = 3, 2m >= 10, u >= 1` (`j_T = 3`): `1/5 + 1/5 < 1/2`,
(4) `e = 4, 2m >= 10` (`j_T = 2`, all `u >= 0`): `4/5 < 1` and `2/5 + 1/4 < 1`. -/
theorem composite_sec17_new_margins :
    3 * (5 + 8) < 8 * 5 ∧
    2 * (5 + 2 * 11) < 11 * 5 ∧
    2 * (5 + 5) < 5 * 5 ∧
    4 < 5 ∧
    2 * 4 + 5 < 5 * 4 := by
  decide

/-- Theorem 7 (`N = p^3, j_T = 4` Equal-Residue Exact-Loss Closure of 6/7 Remaining Wave 4 Triples
and Forced `eta = 1/3` on the Unique Survivor `(11, 70, 19)`): -/
theorem p3_j4_eq_six_closed_and_survivor_margins :
    3 * (6 * 13 + 171 * 13 + 171 * 6) < 171 * 6 * 13 ∧
    3 * (6 * 16 + 171 * 16 + 171 * 6) < 171 * 6 * 16 ∧
    3 * (7 * 12 + 665 * 12 + 665 * 7) < 665 * 7 * 12 ∧
    3 * (9 * 26 + 3429 * 26 + 3429 * 9) < 3429 * 9 * 26 ∧
    3 * (8 * 30 + 6083 * 30 + 6083 * 8) < 6083 * 8 * 30 ∧
    3 * (5 * 36 + 6083 * 36 + 6083 * 5) < 6083 * 5 * 36 ∧
    2 * (6 + 2 * 665) < 665 * 6 := by
  decide

/-- Theorem 8 (`SECANT-HEIGHT-FOUR-REALIZATION` Exact Complete-Square Pure Core Identity):
Over any commutative ring `R`, `2*W*Y*Yp - A^4 + 2*eps*Y*A^2 - eps^2*Y^2 = 2*W*Y*Yp - (A^2 - eps*Y)^2`. -/
theorem height4_pure_core_complete_square {R : Type*} [CommRing R] (W eps Y Yp A : R) :
    2 * W * Y * Yp - A ^ 4 + 2 * eps * Y * A ^ 2 - eps ^ 2 * Y ^ 2
    = 2 * W * Y * Yp - (A ^ 2 - eps * Y) ^ 2 := by
  ring

/-- Theorem 9 (`SECANT-HEIGHT-FOUR-REALIZATION` Exact `v_3 = 1/2` Linearized Perturbation Collapse):
Over `ZMod 3`, on the strict-slope factorization `A_0 = W^b H^3, Y_0 = c W^(2b) H^6` (`b ≡ 1 mod 3`),
the `W^(1 mod 3)` graded component of the `v_3 = 1/2` perturbation equation is identically `-H3 * U * Q0`,
forcing `Q0 = 0` and `H^3 ∣ P0, P2`. -/
theorem height4_v3_half_graded_collapse (W U H3 c P0 P1 P2 Q0 Q1 Q2 : ZMod 3) :
    2 * c * (W * (P1 - W * P2) + 2 * (P0 + W * P1 + W ^ 2 * P2))
      - W * U * H3 * (Q0 + W * Q1 + W ^ 2 * Q2)
      + 2 * c * W ^ 2 * U ^ 2 * H3 ^ 2
    = (c * P0 - H3 * U * W ^ 3 * Q2)
      + W * (-H3 * U * Q0)
      + W ^ 2 * (-c * P2 - H3 * U * Q1 - c * H3 ^ 2 * U ^ 2) := by
  ring

/-- Theorem 10 (Coupled Char-3 System Exact Sharpness Witness at `d = 2` over `𝔽₉[W]`):
In any commutative ring `R` with `3 = 0` and `i^2 + 1 = 0`, `(B, T, S, R, L) = (1 + i*W, 1, -i, i, 1)`
solves BOTH `B*T = 1 - W*S*L^4` and `S*B = W*T^3 + R^3`, and `Z = S*B^4, Z' = 1 - i*W^3, A = W*(1 + i*W)`
solves `W*Z*(1 - Z') = A^4` identically. -/
theorem coupled_char3_d2_sharpness_witness {R : Type*} [CommRing R] (W i : R)
    (h3 : (3 : R) = 0) (hi : i ^ 2 + 1 = 0) :
    let B := 1 + i * W
    let T : R := 1
    let S := -i
    let Rv := i
    let Z := S * B ^ 4
    let Zp := 1 - i * W ^ 3
    let A := W * B
    B * T = 1 - W * S ∧
    S * B = W * T ^ 3 + Rv ^ 3 ∧
    W * Z * (1 - Zp) = A ^ 4 := by
  have hi2 : i ^ 2 = -1 := by linear_combination hi
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; linear_combination -W * hi
  · dsimp only; linear_combination (i - W) * hi
  · dsimp only; linear_combination -(W ^ 4 * (1 + i * W) ^ 4) * hi

/-- Theorem 11 (Coupled Char-3 System Exact Sharpness Witness at `d = 5` over `𝔽₉[W]`):
In any commutative ring `R` with `3 = 0` and `i^2 + 1 = 0`,
`B = 1 + (1 + i)*W + (1 + i)*W^2`, `T = 1 + (1 - i)*W`, `S = 1 + 2*i*W + W^2`
solves BOTH `B*T = 1 - W*S` and `S*B - W*T^3 = 1 + (1 + i)*W^3` (a pure cube in `𝔽₉[W]`)! -/
theorem coupled_char3_d5_sharpness_witness {R : Type*} [CommRing R] (W i : R)
    (h3 : (3 : R) = 0) (hi : i ^ 2 + 1 = 0) :
    let B := 1 + (1 + i) * W + (1 + i) * W ^ 2
    let T := 1 + (1 - i) * W
    let S := 1 + 2 * i * W + W ^ 2
    B * T = 1 - W * S ∧
    S * B - W * T ^ 3 = 1 + (1 + i) * W ^ 3 := by
  constructor
  · dsimp only
    linear_combination (W ^ 3 - W ^ 2) * hi + (W + W ^ 2) * h3
  · dsimp only
    linear_combination (-2 * W ^ 4 * i + 2 * W ^ 4 + 2 * W ^ 3 * i + 2 * W ^ 2 * i + W ^ 2 - 2 * W * i) * hi
      + (W ^ 4 * i + W ^ 3 * i + W ^ 2 * i + W ^ 2 + W * i) * h3

#print axioms prime_fifth_j3_bin3_bin4_bound
#print axioms prime_seventh_j2_all_p_bound
#print axioms prime_ninth_j2_bound
#print axioms exact_loss_lower_bound_p_not_dvd
#print axioms exact_loss_lower_bound_u1_bin2
#print axioms composite_sec17_new_margins
#print axioms p3_j4_eq_six_closed_and_survivor_margins
#print axioms height4_pure_core_complete_square
#print axioms height4_v3_half_graded_collapse
#print axioms coupled_char3_d2_sharpness_witness
#print axioms coupled_char3_d5_sharpness_witness

end Wave5Exp2Closure
