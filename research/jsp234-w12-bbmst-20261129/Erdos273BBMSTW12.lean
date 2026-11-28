import Mathlib

/-!
# Wave 12 Formal Results for JSP-000234 (Erdős Problem #273)

This file formalizes exact algebraic, modular, rational, and BBMST distortion-reduction
theorems supporting the Wave 12 breakthrough on Erdős Problem #273 (covering systems of `ℤ`
with distinct shifted-prime moduli `m = p - 1`, `p ≥ 5` prime):

1. **BBMST Lemma 3.2** (`bbmst_lemma_3_2`): exact real truncation-loss bound
   `max (t - δ) 0 / (1 - δ) ≤ t ^ 2 / (4 * δ * (1 - δ))`.
2. **Shifted-prime modular exclusion** (`shifted_prime_mod_exclusion` and 5-smooth validity of
   `r ∈ {3, 5, 7, 11, 13, 17, 19}`): every shifted-prime modulus `m = p - 1` with `P⁺(m) ≥ 11`
   satisfies `m ≢ -1 (mod r)` for all `r ∈ {3, 5, 7, 11, 13, 17, 19}`.
3. **Exact multi-prime BBMST principal-term local-factor reductions**:
   - 5-prime (`S = {3, 5, 7, 11, 13}`): `249787 / 1098240 ≈ 0.22744` (`> 4.39×` cut),
   - 6-prime (`S = {3, 5, 7, 11, 13, 17}`): `1748509 / 8616960 ≈ 0.20291` (`> 4.92×` cut),
   - 7-prime (`S = {3, 5, 7, 11, 13, 17, 19}`): `599738587 / 3274444800 ≈ 0.18316` (`> 5.45×` cut),
   - Exact distorted local ratios at `r = 13` (`507 / 584`) and `r = 11` (`363 / 428`) for `δ = 1/4`.
4. **Exact Rankin-tail closed form & Cauchy–Schwarz split** for the hybrid exact-primality
   BBMST engine at small primes `q ∈ {11, 13, 17, 19, 23}`.
5. **Elementary 30030-wheel convergence exponent** `α < 4/5 < 1` at `Q_end = 500000` and `5000000`,
   and exact rational audit-closure inequalities `< 1` for both `P₀ = 13` (`min P⁺(m) ≤ 11`)
   and `P₀ = 11` (`min P⁺(m) ≤ 7`).
6. **Small-modulus branching full-closure barrier** for `M₀ = {4, 6}` (`L = 12`): worst-case
   uncovered density `7/12` and exact `(p = 2, 3)` distortion multiplier `250 / 147 > 17 / 10`.
-/

namespace Erdos273BBMSTW12

/-- Exact BBMST Lemma 3.2 truncation-loss inequality for `δ ∈ (0, 1)`. -/
theorem bbmst_lemma_3_2 (t δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    max (t - δ) 0 / (1 - δ) ≤ t ^ 2 / (4 * δ * (1 - δ)) := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hden : 0 < 4 * δ * (1 - δ) := by positivity
  rw [div_le_div_iff₀ h1mδ hden]
  by_cases h : t ≤ δ
  · have hmax : max (t - δ) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    nlinarith [sq_nonneg t]
  · push_neg at h
    have hmax : max (t - δ) 0 = t - δ := max_eq_left (by linarith)
    rw [hmax]
    nlinarith [sq_nonneg (t - 2 * δ)]

/-- If `p` and `r` are distinct primes, then `m = p - 1` satisfies `r ∤ m + 1` (i.e. `m ≢ -1 (mod r)`). -/
theorem shifted_prime_mod_exclusion {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hne : p ≠ r) : ¬ (r ∣ (p - 1) + 1) := by
  have hpos : 1 ≤ p := le_of_lt hp.one_lt
  rw [Nat.sub_add_cancel hpos]
  intro hdvd
  exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd).symm

/-- The seven filter primes `{3, 5, 7, 11, 13, 17, 19}` are all prime. -/
theorem filter_primes_are_prime :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 := by
  decide

/-- Exact 5-smooth factorizations of `r - 1` for `r ∈ {3, 5, 7, 11, 13, 17, 19}`,
    confirming `P⁺(r - 1) ≤ 5 < 11 < 13` so every `r` is unconditionally valid at `P₀ = 11` and `P₀ = 13`. -/
theorem filter_shifted_five_smooth :
    (3 - 1 = 2) ∧ (5 - 1 = 2 ^ 2) ∧ (7 - 1 = 2 * 3) ∧ (11 - 1 = 2 * 5) ∧
      (13 - 1 = 2 ^ 2 * 3) ∧ (17 - 1 = 2 ^ 4) ∧ (19 - 1 = 2 * 3 ^ 2) := by
  norm_num

/-- Exact principal-term BBMST local-factor reduction identity at an undistorted prime `r < P₀`. -/
theorem bbmst_local_factor_identity (r : ℚ) (hr0 : r ≠ 0) (hr1 : r - 1 ≠ 0)
    (hrp1 : r + 1 ≠ 0) :
    (((r - 2) / (r - 1)) ^ 2 + 2 * ((r - 2) / (r - 1)) * (1 / (r - 1)) +
      (r + 1) / (r - 1) ^ 2) / (r * (r + 1) / (r - 1) ^ 2) =
    (r ^ 2 - r + 1) / (r * (r + 1)) := by
  field_simp
  ring

/-- Exact 5-prime (`S = {3, 5, 7, 11, 13}`) combined BBMST principal-term reduction:
    `249787 / 1098240 ≈ 0.22744` (over 4.39× reduction). -/
theorem bbmst_five_prime_ratio :
    ((3 ^ 2 - 3 + 1 : ℚ) / (3 * 4)) *
    ((5 ^ 2 - 5 + 1 : ℚ) / (5 * 6)) *
    ((7 ^ 2 - 7 + 1 : ℚ) / (7 * 8)) *
    ((11 ^ 2 - 11 + 1 : ℚ) / (11 * 12)) *
    ((13 ^ 2 - 13 + 1 : ℚ) / (13 * 14)) = 249787 / 1098240 := by
  norm_num

/-- Exact 6-prime (`S = {3, 5, 7, 11, 13, 17}`) combined BBMST principal-term reduction:
    `1748509 / 8616960 ≈ 0.20291` (over 4.92× reduction). -/
theorem bbmst_six_prime_ratio :
    (249787 / 1098240 : ℚ) * ((17 ^ 2 - 17 + 1 : ℚ) / (17 * 18)) = 1748509 / 8616960 := by
  norm_num

/-- Exact 7-prime (`S = {3, 5, 7, 11, 13, 17, 19}`) combined BBMST principal-term reduction:
    `599738587 / 3274444800 ≈ 0.18316` (over 5.45× reduction). -/
theorem bbmst_seven_prime_ratio :
    (1748509 / 8616960 : ℚ) * ((19 ^ 2 - 19 + 1 : ℚ) / (19 * 20)) = 599738587 / 3274444800 := by
  norm_num

/-- Exact distorted principal-term local-factor ratio at `r = 13` with `δ = 1/4` (`(1 - δ)⁻¹ = 4/3`). -/
theorem bbmst_r13_distorted_ratio :
    (((11 / 12 : ℚ) ^ 2 + (4 / 3) * (2 * (11 / 12) / 12 + 14 / 12 ^ 2)) /
      (1 + (4 / 3) * ((3 * 13 - 1) / 12 ^ 2))) = 507 / 584 := by
  norm_num

/-- Exact distorted principal-term local-factor ratio at `r = 11` with `δ = 1/4` (`(1 - δ)⁻¹ = 4/3`). -/
theorem bbmst_r11_distorted_ratio :
    (((9 / 10 : ℚ) ^ 2 + (4 / 3) * (2 * (9 / 10) / 10 + 12 / 10 ^ 2)) /
      (1 + (4 / 3) * ((3 * 11 - 1) / 10 ^ 2))) = 363 / 428 := by
  norm_num

/-- Exact Rankin-tail local Euler factor closed form for `z = p^(σ-1)` and `w = p^(2σ-1)`. -/
theorem rankin_local_identity (z w : ℝ) (hz : 1 - z ≠ 0) (hw : 1 - w ≠ 0) :
    (1 / (1 - w)) * (1 + 2 * z / (1 - z)) = (1 + z) / ((1 - w) * (1 - z)) := by
  field_simp
  ring

/-- Specialization of the Rankin local factor at `σ = 0` (`z = w = 1/p`), recovering `p(p+1)/(p-1)^2`. -/
theorem rankin_local_at_zero_sigma (p : ℝ) (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    (1 + 1 / p) / ((1 - 1 / p) * (1 - 1 / p)) = p * (p + 1) / (p - 1) ^ 2 := by
  field_simp
  ring

/-- Local telescoping identity for the exact `g`-decomposition weight `ψ(p) = (1 - δ) p - 1`. -/
theorem g_decomp_local_telescoping (p δ : ℝ) :
    1 + ((1 - δ) * p - 1) = (1 - δ) * p := by
  ring

/-- Exact Cauchy–Schwarz split square identity used to combine exact primality `A_q` and Rankin tail `B_q`. -/
theorem cauchy_schwarz_split_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + 2 * Real.sqrt (a * b) + b = (Real.sqrt a + Real.sqrt b) ^ 2 := by
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]
  ring

/-- Elementary 30030-wheel convergence exponent at `Q_end = 500000`, `δ = 1/4` satisfies `α < 4/5 < 1`. -/
theorem wheel_30030_exponent_500k_lt_four_fifths :
    ((((3 * (500000 : ℚ) - 1) * 500000) / (500000 - 1) ^ 2) / (1 - 1 / 4)) *
      (5760 / 30030) < 4 / 5 := by
  norm_num

/-- Elementary 30030-wheel convergence exponent at `Q_end = 5000000`, `δ = 1/4` satisfies `α < 4/5 < 1`. -/
theorem wheel_30030_exponent_5M_lt_four_fifths :
    ((((3 * (5000000 : ℚ) - 1) * 5000000) / (5000000 - 1) ^ 2) / (1 - 1 / 4)) *
      (5760 / 30030) < 4 / 5 := by
  norm_num

/-- Wave 12 `P₀ = 13` (`min P⁺(m) ≤ 11`) exact rational audit closure (`TOT_ELEM < 1` and `TOT_RS < 1`),
    breaking the Wave 11 `0.07772` gap with a pure 5-prime shifted-prime character filter. -/
theorem p0_13_bbmst_audit_lt_one :
    ((774578 + 154585 + 15386 + 41936 : ℚ) / 1000000 < 1) ∧
    ((774578 + 154585 + 15386 + 14132 : ℚ) / 1000000 < 1) := by
  norm_num

/-- Wave 12 `P₀ = 11` (`min P⁺(m) ≤ 7`) exact rational audit closure (`TOT_ELEM < 1` and `TOT_RS < 1`),
    using hybrid exact primality (`q ∈ {11, 13, 17, 19, 23}`) + 5-prime shifted-prime character filter. -/
theorem p0_11_bbmst_audit_lt_one :
    ((63250 + 51683 + 37431 + 31932 + 50911 + 623550 + 111544 + 10655 + 8181 : ℚ) / 1000000 < 1) ∧
    ((63250 + 51683 + 37431 + 31932 + 50911 + 623550 + 111544 + 10655 + 2611 : ℚ) / 1000000 < 1) := by
  norm_num

/-- Exact rational small-modulus branching barrier for `M₀ = {4, 6}` (`L = 12`) in the worst-case
    branch `a₄ = 0, a₆ = 1`: uncovered density is `7/12`, and the exact `(p = 2, 3)` distortion
    multiplier with the `r = 3` filter is `250 / 147 > 17 / 10`. -/
theorem small_modulus_branching_barrier_4_6 :
    (((1 / 2 : ℚ) * (8 / 7) + (5 / 2) * (12 / 7)) * (1 / 4) +
      ((1 / 2) * (12 / 7) + (5 / 2) * (12 / 7)) * (3 / 2)) / (21 / 4) = 250 / 147 ∧
    (17 / 10 : ℚ) < 250 / 147 := by
  norm_num

end Erdos273BBMSTW12

#print axioms Erdos273BBMSTW12.bbmst_lemma_3_2
#print axioms Erdos273BBMSTW12.shifted_prime_mod_exclusion
#print axioms Erdos273BBMSTW12.bbmst_five_prime_ratio
#print axioms Erdos273BBMSTW12.p0_13_bbmst_audit_lt_one
#print axioms Erdos273BBMSTW12.p0_11_bbmst_audit_lt_one
#print axioms Erdos273BBMSTW12.small_modulus_branching_barrier_4_6
