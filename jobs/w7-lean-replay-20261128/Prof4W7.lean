import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Wave 7 — Strict Profile IV of `JACOBIAN-C2` (Degree-135 `(90, 135)` Boundary)

This file formalizes the core algebraic theorems of Wave 7 attacking Strict Profile IV
(`{(1,2,9,1), (1,4,3,1)}`: large `(18, 27, 15)` curve with `e = 2` + small `(6, 9, 5)` curve
with `e = 4`, budget `2 * n23 + deg gcd(p_L', q_L') = 6`, `n23 ∈ {0, 1}`):

1. **Universal General-`k` Polynomial Norm Bound** (`common_derivative_divisor_degree_le`):
   For any `CharZero` field `K`, `k ≥ 1`, and `(6k, 9k, 5k)` curve `q² = p³ + α p + β + S`
   (`α ≠ 0`), any common divisor `g` of `p'` and `q'` satisfies `2 * g.natDegree ≤ 5 * k - 2`.
   In particular: `deg g ≤ 1` (`k = 1`), `deg g ≤ 4` (`k = 2`), and `deg g ≤ 6` (`k = 3`).
2. **Exact Wronskian Differential Identity** (`wronskian_diff_identity`,
   `scaled_wronskian_diff_identity`):
   Eliminates `(p, q, g)` from `p' = g A`, `2 q' = g C`, `p C - 3 q A = r`, `C² - 9 p A² = H`
   to yield `2 H C' - C H' = 18 A (A' r - A r')`, and its `h`-normalized (`α`-free) form.
3. **Elimination of `deg g = 6` (`n23 = 0`) Cases**:
   - `deg6_case_a0_b0_impossible`: `a = 0, b = 0` forces `[z²]B = 0`.
   - `deg6_case_a1_b0_impossible`: `a = 1, b = 0` forces `250 dt + 39 η - 1500 = 0`, hence `[z²]B = 0`.
   - `deg6_case_a0_b1_impossible`: `a = 0, b = 1` yields coprime `r₁(η), r₂(η)` via an explicit
     integer Bézout certificate.
   - `deg6_case_b_quarter_impossible`: `a = 1, b = 1/4` yields coprime `q(η), s(η)` via an
     explicit integer Bézout certificate.
   (The companion exact SymPy script `verify_prof4_w7.py` completes the remaining general
   `a = 1, b ≠ 0` resultant elimination over `ℤ[b, dt, η]`, closing the entire `deg g = 6` branch.)
4. **Triangular Determinant & Budget Reduction** (`deg4_triangular_det`,
   `strict_profile_IV_reduced_to_deg4`):
   Verifies `det(m) = 4 (9 - m)` for `deg g = 4` (`m = 1..13`, unique singular step `m = 9`) and
   reduces Strict Profile IV from 2 remaining branches (`deg g ∈ {4, 6}`) to the single remaining
   branch `n23 = 1, deg g = 4`.
-/

namespace JACOBIAN_C2.Prof4W7

open Polynomial

/-! ## Section 1: Universal General-`k` Polynomial Norm Bound -/

private lemma natDegree_derivative_eq_of_pos {K : Type*} [Field K] [CharZero K]
    (p : K[X]) (hpos : 1 ≤ p.natDegree) :
    (derivative p).natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hpos
  have hcoeff : (derivative p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hpos
    have hcast_eq : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
      have : ((p.natDegree - 1 + 1 : ℕ) : K) = (p.natDegree : K) := by rw [hsub]
      simpa [Nat.cast_add] using this
    rw [hsub, hcast_eq]
    have hcast : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    exact mul_ne_zero hlc hcast
  exact le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero hcoeff)

private lemma derivative_ne_zero_of_pos {K : Type*} [Field K] [CharZero K]
    (p : K[X]) (hpos : 1 ≤ p.natDegree) :
    derivative p ≠ 0 := by
  intro h
  have hcoeff : (derivative p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hpos
    have hcast_eq : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
      have : ((p.natDegree - 1 + 1 : ℕ) : K) = (p.natDegree : K) := by rw [hsub]
      simpa [Nat.cast_add] using this
    rw [hsub, hcast_eq]
    have hp0 : p ≠ 0 := by intro hp; simp [hp] at hpos
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr (by omega))
  simp [h] at hcoeff

/-- Exact polynomial identity for `q^2 * F`, where `R = 2 p q' - 3 q p'` and
`F = 4 α (4 q'² - 9 p p'²) + 3 R²`. -/
theorem norm_poly_identity {K : Type*} [Field K] [CharZero K]
    (p q S : K[X]) (α β : K)
    (hcurve : q ^ 2 = p ^ 3 + C α * p + C β + S) :
    let R := 2 * p * derivative q - 3 * q * derivative p
    let F := C (4 * α) * (4 * derivative q ^ 2 - 9 * p * derivative p ^ 2) + 3 * R ^ 2
    q ^ 2 * F =
      C (12 * α) * p ^ 2 * derivative p * derivative S
        + 3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2
        + C (4 * α ^ 3) * derivative p ^ 2
        + C (8 * α ^ 2) * derivative p * derivative S
        + C (4 * α) * derivative S ^ 2 := by
  intro R F
  have hderiv : 2 * q * derivative q = (3 * p ^ 2 + C α) * derivative p + derivative S := by
    have h := congrArg derivative hcurve
    simp only [derivative_pow, derivative_add, derivative_mul, derivative_C,
      Nat.cast_ofNat, zero_mul, zero_add, add_zero] at h
    linear_combination h
  have h2qR : 2 * q * R = 2 * p * (2 * q * derivative q) - 6 * q ^ 2 * derivative p := by
    dsimp [R]; ring
  have h4q2F :
      4 * (q ^ 2 * F) =
        C (4 * α) * (4 * (2 * q * derivative q) ^ 2 - 36 * p * q ^ 2 * derivative p ^ 2)
          + 3 * (2 * q * R) ^ 2 := by
    dsimp [F, R]; ring
  have h4eq :
      4 * (q ^ 2 * F) =
        4 * (C (12 * α) * p ^ 2 * derivative p * derivative S
          + 3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2
          + C (4 * α ^ 3) * derivative p ^ 2
          + C (8 * α ^ 2) * derivative p * derivative S
          + C (4 * α) * derivative S ^ 2) := by
    rw [h4q2F, h2qR, hderiv, hcurve]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have h4ne : (4 : K[X]) ≠ 0 := by
    change ((4 : K) : K[X]) ≠ 0
    exact C_ne_zero.mpr (by norm_num)
  exact mul_left_cancel₀ h4ne h4eq

/-- Universal general-`k` polynomial norm bound for `(6k, 9k, 5k)` curves (`k ≥ 1`, `α ≠ 0`):
any common divisor `g` of `p'` and `q'` satisfies `2 * g.natDegree ≤ 5 * k - 2`. -/
theorem common_derivative_divisor_degree_le {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (hk : 1 ≤ k) (p q S g : K[X]) (α β : K)
    (hp : p.natDegree = 6 * k)
    (hq : q.natDegree = 9 * k)
    (hS : S.natDegree = 5 * k)
    (hcurve : q ^ 2 = p ^ 3 + C α * p + C β + S)
    (hα : α ≠ 0)
    (hgp : g ∣ derivative p)
    (hgq : g ∣ derivative q) :
    2 * g.natDegree ≤ 5 * k - 2 := by
  let R := 2 * p * derivative q - 3 * q * derivative p
  let F := C (4 * α) * (4 * derivative q ^ 2 - 9 * p * derivative p ^ 2) + 3 * R ^ 2
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp; omega
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq; omega
  have hS0 : S ≠ 0 := by intro h; simp [h] at hS; omega
  have hdp0 : derivative p ≠ 0 := derivative_ne_zero_of_pos p (by omega)
  have hdS0 : derivative S ≠ 0 := derivative_ne_zero_of_pos S (by omega)
  have hdp_deg : (derivative p).natDegree = 6 * k - 1 := by
    rw [natDegree_derivative_eq_of_pos p (by omega), hp]
  have hdS_deg : (derivative S).natDegree = 5 * k - 1 := by
    rw [natDegree_derivative_eq_of_pos S (by omega), hS]
  have h12α : (12 * α : K) ≠ 0 := mul_ne_zero (by norm_num) hα
  let T1 := C (12 * α) * p ^ 2 * derivative p * derivative S
  let Trest :=
    3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2
      + C (4 * α ^ 3) * derivative p ^ 2
      + C (8 * α ^ 2) * derivative p * derivative S
      + C (4 * α) * derivative S ^ 2
  have hT1_deg : T1.natDegree = 23 * k - 2 := by
    dsimp [T1]
    have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
    have hcp : C (12 * α) * p ^ 2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr h12α) hp2
    have hcpdp : C (12 * α) * p ^ 2 * derivative p ≠ 0 := mul_ne_zero hcp hdp0
    rw [natDegree_mul hcpdp hdS0, natDegree_mul hcp hdp0, natDegree_C_mul h12α,
      natDegree_pow, hp, hdp_deg, hdS_deg]
    omega
  have hTrest_lt : Trest.natDegree < T1.natDegree := by
    rw [hT1_deg]
    dsimp [Trest]
    have hSB : (S + C β).natDegree ≤ 5 * k := by
      calc (S + C β).natDegree ≤ max S.natDegree (C β).natDegree := natDegree_add_le S (C β)
        _ ≤ 5 * k := by simp [hS]
    have htermA : (3 * (S + C β) * derivative p).natDegree ≤ 11 * k - 1 := by
      calc (3 * (S + C β) * derivative p).natDegree
          ≤ (3 * (S + C β)).natDegree + (derivative p).natDegree := natDegree_mul_le
        _ ≤ (3 : K[X]).natDegree + (S + C β).natDegree + (derivative p).natDegree := by
            gcongr; exact natDegree_mul_le
        _ ≤ 0 + 5 * k + (6 * k - 1) := by
            have h3 : (3 : K[X]).natDegree = 0 := natDegree_ofNat 3
            omega
        _ = 11 * k - 1 := by omega
    have htermB : (p * derivative S).natDegree ≤ 11 * k - 1 := by
      calc (p * derivative S).natDegree
          ≤ p.natDegree + (derivative S).natDegree := natDegree_mul_le
        _ = 6 * k + (5 * k - 1) := by rw [hp, hdS_deg]
        _ = 11 * k - 1 := by omega
    have hsub : (3 * (S + C β) * derivative p - p * derivative S).natDegree ≤ 11 * k - 1 :=
      le_trans (natDegree_sub_le _ _) (max_le htermA htermB)
    have hA : (3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2).natDegree ≤ 22 * k - 2 := by
      calc (3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2).natDegree
          ≤ (3 : K[X]).natDegree + ((3 * (S + C β) * derivative p - p * derivative S) ^ 2).natDegree :=
            natDegree_mul_le
        _ ≤ 0 + 2 * (3 * (S + C β) * derivative p - p * derivative S).natDegree := by
            have h3 : (3 : K[X]).natDegree = 0 := natDegree_ofNat 3
            rw [h3]; gcongr; exact natDegree_pow_le
        _ ≤ 22 * k - 2 := by omega
    have hB : (C (4 * α ^ 3) * derivative p ^ 2).natDegree ≤ 22 * k - 2 := by
      calc (C (4 * α ^ 3) * derivative p ^ 2).natDegree
          ≤ (C (4 * α ^ 3)).natDegree + (derivative p ^ 2).natDegree := natDegree_mul_le
        _ ≤ 0 + 2 * (derivative p).natDegree := by
            rw [natDegree_C]; gcongr; exact natDegree_pow_le
        _ ≤ 22 * k - 2 := by rw [hdp_deg]; omega
    have hC : (C (8 * α ^ 2) * derivative p * derivative S).natDegree ≤ 22 * k - 2 := by
      calc (C (8 * α ^ 2) * derivative p * derivative S).natDegree
          ≤ (C (8 * α ^ 2) * derivative p).natDegree + (derivative S).natDegree := natDegree_mul_le
        _ ≤ ((C (8 * α ^ 2)).natDegree + (derivative p).natDegree) + (derivative S).natDegree := by
            gcongr; exact natDegree_mul_le
        _ ≤ 22 * k - 2 := by rw [natDegree_C, hdp_deg, hdS_deg]; omega
    have hD : (C (4 * α) * derivative S ^ 2).natDegree ≤ 22 * k - 2 := by
      calc (C (4 * α) * derivative S ^ 2).natDegree
          ≤ (C (4 * α)).natDegree + (derivative S ^ 2).natDegree := natDegree_mul_le
        _ ≤ 0 + 2 * (derivative S).natDegree := by
            rw [natDegree_C]; gcongr; exact natDegree_pow_le
        _ ≤ 22 * k - 2 := by rw [hdS_deg]; omega
    have hsum1 :
        (3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2
          + C (4 * α ^ 3) * derivative p ^ 2).natDegree ≤ 22 * k - 2 :=
      le_trans (natDegree_add_le _ _) (max_le hA hB)
    have hsum2 :
        (3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2
          + C (4 * α ^ 3) * derivative p ^ 2
          + C (8 * α ^ 2) * derivative p * derivative S).natDegree ≤ 22 * k - 2 :=
      le_trans (natDegree_add_le _ _) (max_le hsum1 hC)
    have hsum3 :
        (3 * (3 * (S + C β) * derivative p - p * derivative S) ^ 2
          + C (4 * α ^ 3) * derivative p ^ 2
          + C (8 * α ^ 2) * derivative p * derivative S
          + C (4 * α) * derivative S ^ 2).natDegree ≤ 22 * k - 2 :=
      le_trans (natDegree_add_le _ _) (max_le hsum2 hD)
    omega
  have hq2F_eq : q ^ 2 * F = T1 + Trest := by
    have hid := norm_poly_identity p q S α β hcurve
    dsimp only [R, F, T1, Trest] at hid ⊢
    linear_combination hid
  have hq2F_deg : (q ^ 2 * F).natDegree = 23 * k - 2 := by
    rw [hq2F_eq, natDegree_add_eq_left_of_natDegree_lt hTrest_lt, hT1_deg]
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, mul_zero, natDegree_zero] at hq2F_deg
    omega
  have hF_deg : F.natDegree = 5 * k - 2 := by
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hmul := natDegree_mul hq2_ne hF0
    rw [natDegree_pow, hq] at hmul
    omega
  have hgR : g ∣ R := by
    dsimp [R]
    exact dvd_sub (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_right hgp _)
  have hg2F : g ^ 2 ∣ F := by
    dsimp [F]
    have h1 : g ^ 2 ∣ derivative q ^ 2 := pow_dvd_pow_of_dvd hgq 2
    have h2 : g ^ 2 ∣ derivative p ^ 2 := pow_dvd_pow_of_dvd hgp 2
    have h3 : g ^ 2 ∣ R ^ 2 := pow_dvd_pow_of_dvd hgR 2
    exact dvd_add
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)) _)
      (dvd_mul_of_dvd_right h3 _)
  have hdeg_le : (g ^ 2).natDegree ≤ 5 * k - 2 := by
    rw [← hF_deg]
    exact natDegree_le_of_dvd hg2F hF0
  by_cases hg0 : g = 0
  · subst hg0; simp; omega
  · rw [natDegree_pow] at hdeg_le
    exact hdeg_le

theorem common_derivative_divisor_degree_le_k1 {K : Type*} [Field K] [CharZero K]
    (p q S g : K[X]) (α β : K)
    (hp : p.natDegree = 6) (hq : q.natDegree = 9) (hS : S.natDegree = 5)
    (hcurve : q ^ 2 = p ^ 3 + C α * p + C β + S) (hα : α ≠ 0)
    (hgp : g ∣ derivative p) (hgq : g ∣ derivative q) :
    g.natDegree ≤ 1 := by
  have h := common_derivative_divisor_degree_le 1 (by omega) p q S g α β hp hq hS hcurve hα hgp hgq
  omega

theorem common_derivative_divisor_degree_le_k2 {K : Type*} [Field K] [CharZero K]
    (p q S g : K[X]) (α β : K)
    (hp : p.natDegree = 12) (hq : q.natDegree = 18) (hS : S.natDegree = 10)
    (hcurve : q ^ 2 = p ^ 3 + C α * p + C β + S) (hα : α ≠ 0)
    (hgp : g ∣ derivative p) (hgq : g ∣ derivative q) :
    g.natDegree ≤ 4 := by
  have h := common_derivative_divisor_degree_le 2 (by omega) p q S g α β hp hq hS hcurve hα hgp hgq
  omega

theorem common_derivative_divisor_degree_le_k3 {K : Type*} [Field K] [CharZero K]
    (p q S g : K[X]) (α β : K)
    (hp : p.natDegree = 18) (hq : q.natDegree = 27) (hS : S.natDegree = 15)
    (hcurve : q ^ 2 = p ^ 3 + C α * p + C β + S) (hα : α ≠ 0)
    (hgp : g ∣ derivative p) (hgq : g ∣ derivative q) :
    g.natDegree ≤ 6 := by
  have h := common_derivative_divisor_degree_le 3 (by omega) p q S g α β hp hq hS hcurve hα hgp hgq
  omega

/-! ## Section 2: Exact Wronskian Differential Identity & `h`-Normalization -/

/-- Exact polynomial Wronskian differential identity:
given `p' = g A`, `2 q' = g C`, `p C - 3 q A = r`, and `C² - 9 p A² = H`,
we have `2 H C' - C H' = 18 A (A' r - A r')`. -/
theorem wronskian_diff_identity {K : Type*} [Field K] [CharZero K]
    (p q g A Cpoly r H : K[X])
    (hp' : derivative p = g * A)
    (hq' : 2 * derivative q = g * Cpoly)
    (hr : p * Cpoly - 3 * q * A = r)
    (hH : Cpoly ^ 2 - 9 * p * A ^ 2 = H) :
    2 * H * derivative Cpoly - Cpoly * derivative H =
      18 * A * (derivative A * r - A * derivative r) := by
  have hH' : derivative H = 2 * Cpoly * derivative Cpoly - 9 * g * A ^ 3 - 18 * p * A * derivative A := by
    have h := congrArg derivative hH
    simp only [derivative_sub, derivative_pow, derivative_mul, derivative_ofNat,
      Nat.cast_ofNat, zero_mul, zero_add] at h
    rw [hp'] at h
    linear_combination -h
  have h2r' : 2 * derivative r = 2 * p * derivative Cpoly - 6 * q * derivative A - g * A * Cpoly := by
    have h := congrArg derivative hr
    simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add] at h
    have h2 := congrArg (fun x => 2 * x) h
    linear_combination -h2 + 2 * Cpoly * hp' - 3 * A * hq'
  have h2eq :
      2 * (2 * H * derivative Cpoly - Cpoly * derivative H) =
        2 * (18 * A * (derivative A * r - A * derivative r)) := by
    linear_combination
      4 * derivative Cpoly * (-hH) - 2 * Cpoly * hH'
        - 36 * A * derivative A * (-hr) + 18 * A ^ 2 * h2r'
  have h2ne : (2 : K[X]) ≠ 0 := by
    change ((2 : K) : K[X]) ≠ 0
    exact C_ne_zero.mpr (by norm_num)
  exact mul_left_cancel₀ h2ne h2eq

/-- `h`-normalized (`α`-free) form of the coupled system:
setting `gt = h⁻¹ g`, `At = (h/18) A`, `Ct = (h/54) C`, `Ht = (h/27) H` eliminates `h` from
both `p' = 18 gt At` and the Wronskian differential equation `2 Ht Ct' - Ct Ht' = 4 At (At' r - At r')`. -/
theorem scaled_wronskian_diff_identity {K : Type*} [Field K] [CharZero K]
    (h : K) (hh : h ≠ 0)
    (p q g A Cpoly r H : K[X])
    (hp' : derivative p = g * A)
    (hq' : 2 * derivative q = g * Cpoly)
    (hr : p * Cpoly - 3 * q * A = r)
    (hH : Cpoly ^ 2 - 9 * p * A ^ 2 = H) :
    let gt := C (h⁻¹) * g
    let At := C (h / 18) * A
    let Ct := C (h / 54) * Cpoly
    let Ht := C (h / 27) * H
    derivative p = 18 * gt * At ∧
      Ct ^ 2 - p * At ^ 2 = C (h / 108) * Ht ∧
      2 * Ht * derivative Ct - Ct * derivative Ht =
        4 * At * (derivative At * r - At * derivative r) := by
  intro gt At Ct Ht
  have hwr := wronskian_diff_identity p q g A Cpoly r H hp' hq' hr hH
  refine ⟨?_, ?_, ?_⟩
  · dsimp [gt, At]
    rw [hp']
    have hc : (18 : K[X]) * C (h⁻¹) * C (h / 18) = 1 := by
      rw [show (18 : K[X]) = C (18 : K) by simp, ← C_mul, ← C_mul]
      have : (18 : K) * h⁻¹ * (h / 18) = 1 := by field_simp
      rw [this, map_one]
    calc g * A = (18 * C h⁻¹ * C (h / 18)) * (g * A) := by rw [hc, one_mul]
      _ = 18 * (C h⁻¹ * g) * (C (h / 18) * A) := by ring
  · dsimp [At, Ct, Ht]
    have h1 : C (h / 54) ^ 2 = C (h ^ 2 / 2916) := by
      rw [← map_pow]; congr 1; ring
    have h2 : C (h / 18) ^ 2 = C (9 * (h ^ 2 / 2916)) := by
      rw [← map_pow]; congr 1; ring
    have h3 : C (h / 108) * C (h / 27) = C (h ^ 2 / 2916) := by
      rw [← C_mul]; congr 1; ring
    calc (C (h / 54) * Cpoly) ^ 2 - p * (C (h / 18) * A) ^ 2
        = C (h / 54) ^ 2 * Cpoly ^ 2 - C (h / 18) ^ 2 * p * A ^ 2 := by ring
      _ = C (h ^ 2 / 2916) * (Cpoly ^ 2 - 9 * p * A ^ 2) := by
          rw [h1, h2, map_mul, map_ofNat]; ring
      _ = C (h / 108) * (C (h / 27) * H) := by
          rw [hH, ← h3]; ring
  · dsimp [At, Ct, Ht]
    simp only [derivative_C_mul]
    have h1 : C (h / 27) * C (h / 54) = C (h ^ 2 / 1458) := by
      rw [← C_mul]; congr 1; ring
    have h2 : C (h / 18) * C (h / 18) = C (9 * (h ^ 2 / 1458) / 2) := by
      rw [← C_mul]; congr 1; ring
    calc 2 * (C (h / 27) * H) * (C (h / 54) * derivative Cpoly)
          - (C (h / 54) * Cpoly) * (C (h / 27) * derivative H)
        = C (h / 27) * C (h / 54) * (2 * H * derivative Cpoly - Cpoly * derivative H) := by ring
      _ = C (h ^ 2 / 1458) * (18 * A * (derivative A * r - A * derivative r)) := by
          rw [h1, hwr]
      _ = 4 * (C (h / 18) * A) * (C (h / 18) * derivative A * r - C (h / 18) * A * derivative r) := by
          have hc : C (h ^ 2 / 1458) * (18 : K[X]) = 4 * C (h / 18) * C (h / 18) := by
            rw [show (18 : K[X]) = C (18 : K) by simp, show (4 : K[X]) = C (4 : K) by simp,
              ← C_mul, ← C_mul, ← C_mul]
            congr 1; ring
          linear_combination (A * (derivative A * r - A * derivative r)) * hc

/-! ## Section 3: Elimination of `deg g = 6` (`n23 = 0`) Cases -/

/-- Case 1 (`a = 0, b = 0`): the cubic-phase formula forces `[z²]B = 0`, contradicting
nonzero terminal residue. -/
theorem deg6_case_a0_b0_impossible {K : Type*} [Field K] [CharZero K]
    (a b h d e : K) (ha : a = 0) (hb : b = 0)
    (hb2 : -(6 * a ^ 7 * h + 27 * a ^ 5 * b * h - a ^ 4 * d + 6 * a ^ 3 * b ^ 2 * h
      - 3 * a ^ 2 * b * d - 30 * a * b ^ 3 * h + 3 * a * e + 3 * b ^ 2 * d) / 18 ≠ 0) :
    False := by
  subst ha; subst hb
  apply hb2
  ring

/-- Case 3 (`a = 1, b = 0`, covering all `a ≠ 0, b = 0` by `u`-scaling):
the `m = 12, 13, 14` Wronskian elimination equations together with `η ≠ 0` force
`250 dt + 39 η - 1500 = 0`, which forces `[z²]B = 0`, contradicting nonzero terminal residue. -/
theorem deg6_case_a1_b0_impossible {K : Type*} [Field K] [CharZero K]
    (A2 dt et_g η : K) (hη : η ≠ 0)
    (het : et_g = -3 * dt * η / 4 + dt / 3 - 117 * η ^ 2 / 1000 + 9 * η / 2 - 2)
    (hf12 : 100000 * A2 + 7875 * dt ^ 2 * η - 711750 * dt * η ^ 2 - 1069500 * dt * η
      - 215982 * η ^ 3 + 3814200 * η ^ 2 + 6133500 * η = 0)
    (hf13 : 1900000 * A2 + 149625 * dt ^ 2 * η - 15145500 * dt * η ^ 2 - 20695500 * dt * η
      - 4356729 * η ^ 3 + 82144800 * η ^ 2 + 118786500 * η = 0)
    (hf14 : 11900000 * A2 + 937125 * dt ^ 2 * η - 106949250 * dt * η ^ 2 - 132520500 * dt * η
      - 29173014 * η ^ 3 + 586576800 * η ^ 2 + 761386500 * η = 0)
    (hb2 : -(6 - dt + 3 * et_g) / 18 ≠ 0) :
    False := by
  have hg1 : -3 * η * (2163 * η + 500) * (250 * dt + 39 * η - 1500) = 0 := by
    linear_combination hf13 - 19 * hf12
  have hg2 : -12 * η * (7417 * η + 1750) * (250 * dt + 39 * η - 1500) = 0 := by
    linear_combination hf14 - 119 * hf12
  have hlin : 250 * dt + 39 * η - 1500 = 0 := by
    have hcomb : -76750 * (250 * dt + 39 * η - 1500) * (-3 * η) = 0 := by
      have h1 : (7417 * η + 1750) * (-3 * η * (2163 * η + 500) * (250 * dt + 39 * η - 1500)) = 0 := by
        rw [hg1, mul_zero]
      have h2 : (2163 * η + 500) * (-12 * η * (7417 * η + 1750) * (250 * dt + 39 * η - 1500)) = 0 := by
        rw [hg2, mul_zero]
      -- Directly combine hg1 and hg2 without multiplying by linear factors:
      have hlin1 : (2163 * η + 500) * (250 * dt + 39 * η - 1500) = 0 := by
        have h3η : (-3 : K) * η ≠ 0 := mul_ne_zero (by norm_num) hη
        exact mul_left_cancel₀ h3η (by linear_combination hg1)
      have hlin2 : (7417 * η + 1750) * (250 * dt + 39 * η - 1500) = 0 := by
        have h12η : (-12 : K) * η ≠ 0 := mul_ne_zero (by norm_num) hη
        exact mul_left_cancel₀ h12η (by linear_combination hg2)
      have hbez : (-76750 : K) * (250 * dt + 39 * η - 1500) = 0 := by
        linear_combination 7417 * hlin1 - 2163 * hlin2
      linear_combination (-3 * η) * hbez
    have hcoef : (-76750 : K) * (-3 * η) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hη)
    exact mul_left_cancel₀ hcoef (by linear_combination hcomb)
  apply hb2
  rw [het]
  linear_combination (η / 2000) * hlin

/-- Case 2 (`a = 0, b = 1`, covering all `a = 0, b ≠ 0` over an algebraically closed field):
the `m = 13, 14, 15` eliminated equations in `(dt, η)` with `η ≠ 0` have no solution,
proved via an explicit integer Bézout certificate. -/
theorem deg6_case_a0_b1_impossible {K : Type*} [Field K] [CharZero K]
    (dt η : K) (hη : η ≠ 0)
    (hp13 : 28380 * dt * η + 1053 * η ^ 2 - 32000 = 0)
    (hp14 : 1442250 * dt * η ^ 2 - 11200000 * dt + 224991 * η ^ 3 - 7656000 * η = 0)
    (hp15 : 421875 * dt ^ 3 * η - 2084625 * dt ^ 2 * η ^ 2 + 1544400 * dt * η ^ 3
      - 83150000 * dt * η + 369603 * η ^ 4 + 9711000 * η ^ 2 + 160000000 = 0) :
    False := by
  have hr1 : 486655533 * η ^ 4 - 15933168000 * η ^ 2 - 35840000000 = 0 := by
    have h10 : -10 * (486655533 * η ^ 4 - 15933168000 * η ^ 2 - 35840000000) = 0 := by
      linear_combination (1442250 * η ^ 2 - 11200000) * hp13 - 28380 * η * hp14
    exact mul_left_cancel₀ (show (-10 : K) ≠ 0 by norm_num) (by linear_combination h10)
  have hdt : 28380 * η * dt = -(1053 * η ^ 2 - 32000) := by
    linear_combination hp13
  have hr2 :
      6286621594188897 * η ^ 6 + 298960577832384000 * η ^ 4
        + 1290890352640000000 * η ^ 2 + 12288000000000000 = 0 := by
    have h1125 :
        1125 * η * (6286621594188897 * η ^ 6 + 298960577832384000 * η ^ 4
          + 1290890352640000000 * η ^ 2 + 12288000000000000) = 0 := by
      have hmul : (28380 * η) ^ 3 *
          (421875 * dt ^ 3 * η - 2084625 * dt ^ 2 * η ^ 2 + 1544400 * dt * η ^ 3
            - 83150000 * dt * η + 369603 * η ^ 4 + 9711000 * η ^ 2 + 160000000) = 0 := by
        rw [hp15, mul_zero]
      have hsub :
          421875 * (28380 * η * dt) ^ 3 * η
            - 2084625 * (28380 * η) * (28380 * η * dt) ^ 2 * η ^ 2
            + 1544400 * (28380 * η) ^ 2 * (28380 * η * dt) * η ^ 3
            - 83150000 * (28380 * η) ^ 2 * (28380 * η * dt) * η
            + (28380 * η) ^ 3 * (369603 * η ^ 4 + 9711000 * η ^ 2 + 160000000) = 0 := by
        linear_combination hmul
      rw [hdt] at hsub
      linear_combination hsub
    have hc : (1125 : K) * η ≠ 0 := mul_ne_zero (by norm_num) hη
    exact mul_left_cancel₀ hc (by linear_combination h1125)
  have hbez : (394243832393922131128428433153182924800000000000000 : K) = 0 := by
    linear_combination
      (-95885898208612647826383031705279924257 * η ^ 4
        - 4364801698665418166822406637534470144000 * η ^ 2
        - 11088604601384308388749203509432320000000) * hr1
      + (7422651769438441671728542158573 * η ^ 2
        - 258118206355101035509685923248000) * hr2
  norm_num at hbez

/-- Case 4b (`a = 1, b = 1/4`, double root `r(u) = (u + 1/2)²`):
the `m = 13, 14, 15` primitive equations in `(dt, η)` have no solution,
proved via an explicit integer Bézout certificate (no case split on `206 η - 65 = 0` required). -/
theorem deg6_case_b_quarter_impossible {K : Type*} [Field K] [CharZero K]
    (dt η : K)
    (hp13 : dt * (103000 * η - 32500) + 16068 * η ^ 2 - 925375 * η + 270000 = 0)
    (hp14 : dt * (28866750 * η - 8667500) + 4503213 * η ^ 2 - 259266125 * η + 71825625 = 0)
    (hp15 : 7875000 * dt ^ 3 + dt ^ 2 * (-38913000 * η - 212625000)
      + dt * (28828800 * η ^ 2 + 4464634000 * η + 866531250)
      + 6899256 * η ^ 3 + 327756000 * η ^ 2 - 36942631875 * η + 2903737500 = 0) :
    False := by
  have hq : 858299 * η ^ 2 + 7582500 * η + 4713750 = 0 := by
    have h1250 : -1250 * (858299 * η ^ 2 + 7582500 * η + 4713750) = 0 := by
      linear_combination (28866750 * η - 8667500) * hp13 - (103000 * η - 32500) * hp14
    exact mul_left_cancel₀ (show (-1250 : K) ≠ 0 by norm_num) (by linear_combination h1250)
  have hdt : (103000 * η - 32500) * dt = -(16068 * η ^ 2 - 925375 * η + 270000) := by
    linear_combination hp13
  have hs :
      12457784138095296 * η ^ 6 - 35398950430268880 * η ^ 5 + 147035874748392500 * η ^ 4
        + 206675553594528125 * η ^ 3 - 35090502910937500 * η ^ 2
        - 61671843492187500 * η + 15635292187500000 = 0 := by
    have h125000 :
        125000 * (12457784138095296 * η ^ 6 - 35398950430268880 * η ^ 5
          + 147035874748392500 * η ^ 4 + 206675553594528125 * η ^ 3
          - 35090502910937500 * η ^ 2 - 61671843492187500 * η + 15635292187500000) = 0 := by
      have hmul : (103000 * η - 32500) ^ 3 *
          (7875000 * dt ^ 3 + dt ^ 2 * (-38913000 * η - 212625000)
            + dt * (28828800 * η ^ 2 + 4464634000 * η + 866531250)
            + 6899256 * η ^ 3 + 327756000 * η ^ 2 - 36942631875 * η + 2903737500) = 0 := by
        rw [hp15, mul_zero]
      have hsub :
          7875000 * ((103000 * η - 32500) * dt) ^ 3
            + (103000 * η - 32500) * ((103000 * η - 32500) * dt) ^ 2 * (-38913000 * η - 212625000)
            + (103000 * η - 32500) ^ 2 * ((103000 * η - 32500) * dt)
                * (28828800 * η ^ 2 + 4464634000 * η + 866531250)
            + (103000 * η - 32500) ^ 3
                * (6899256 * η ^ 3 + 327756000 * η ^ 2 - 36942631875 * η + 2903737500) = 0 := by
        linear_combination hmul
      rw [hdt] at hsub
      linear_combination hsub
    exact mul_left_cancel₀ (show (125000 : K) ≠ 0 by norm_num) (by linear_combination h125000)
  have hbez : (591545827279440182754502717361042194447332612304687500 : K) = 0 := by
    linear_combination
      (-79293882330703545784548830694196233281550863424 * η ^ 5
        + 278671322331652906669120987986403490160433131120 * η ^ 4
        - 1123390270505045736830640573864000335943381489500 * η ^ 3
        - 559699829084263823734089886284965983552527134375 * η ^ 2
        + 601251875520258093005196975650846626797925937500 * η
        - 22397911470713452476814385127651666698542968750) * hq
      + (5463079080206800823546673782052750881 * η
        + 44586565707537451120440503456789667900) * hs
  norm_num at hbez

/-! ## Section 4: `deg g = 4` Triangular Determinant & Budget Reduction -/

/-- Exact 2×2 triangular determinant for `(A_{13-m}, C_{22-m})` in `deg g = 4` (and identically
for `(A_{11-m}, C_{20-m})` in `deg g = 6`): `det(m) = 4 (9 - m)`, with unique singular step `m = 9`. -/
theorem deg4_triangular_det (m : ℚ) (hm : m ≠ 18) :
    (-(18 / (18 - m) + 2)) * (36 - 2 * m) - 2 * (-4 * (18 - m)) = 4 * (9 - m) := by
  have hsub : 18 - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  field_simp [hsub]
  ring

/-- Strict Profile IV budget reduction: combining Wave 6 (`2 * n23 + d = 6`, `n23 ≤ 1`) with the
Wave 7 elimination of `d = 6` (`n23 = 0`) leaves `n23 = 1 ∧ d = 4` as the unique surviving branch. -/
theorem strict_profile_IV_reduced_to_deg4 (n23 d : ℕ)
    (hbudget : 2 * n23 + d = 6) (hn : n23 ≤ 1) (hd6 : d ≠ 6) :
    n23 = 1 ∧ d = 4 := by
  omega

end JACOBIAN_C2.Prof4W7

#print axioms JACOBIAN_C2.Prof4W7.norm_poly_identity
#print axioms JACOBIAN_C2.Prof4W7.common_derivative_divisor_degree_le
#print axioms JACOBIAN_C2.Prof4W7.common_derivative_divisor_degree_le_k1
#print axioms JACOBIAN_C2.Prof4W7.common_derivative_divisor_degree_le_k2
#print axioms JACOBIAN_C2.Prof4W7.common_derivative_divisor_degree_le_k3
#print axioms JACOBIAN_C2.Prof4W7.wronskian_diff_identity
#print axioms JACOBIAN_C2.Prof4W7.scaled_wronskian_diff_identity
#print axioms JACOBIAN_C2.Prof4W7.deg6_case_a0_b0_impossible
#print axioms JACOBIAN_C2.Prof4W7.deg6_case_a1_b0_impossible
#print axioms JACOBIAN_C2.Prof4W7.deg6_case_a0_b1_impossible
#print axioms JACOBIAN_C2.Prof4W7.deg6_case_b_quarter_impossible
#print axioms JACOBIAN_C2.Prof4W7.deg4_triangular_det
#print axioms JACOBIAN_C2.Prof4W7.strict_profile_IV_reduced_to_deg4
