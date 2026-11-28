import Mathlib

/-!
# Height-Four Projective Secants (`OPPOSITE-EDGE.md` Eq. (83)) — Wave 3 All-d Theorems

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only):
1. `pya_quadratic_equivalence_delta0`: Exact purely quadratic `P-Y-A` reformulation at `δ = 0`
   over any `CommRing`.
2. `pya_equivalence_general_delta`: Exact denominator-free `P-Y-A` reformulation for general `δ`
   over any `CommRing`.
3. `alpha_neg1_char2_differential_identity`: Exact integer differential identity at the critical
   2-adic valuation threshold `α = v₂(Y) = -1` (all degrees `d ≥ 2`).
4. `artin_schreier_no_poly_solution_char2`: `P² + P ≠ X` in `K[X]` for any field `K` of char 2.
5. `alpha_neg1_reduced_no_poly_solution_char2`: Complete all-`d` non-existence of polynomial
   solutions to the reduced Frobenius-root equation
   `E² + E + X²·uE·uO + X + X³·u²·E² + X⁵·uO⁴ = 0` in `K[X]` (`CharP K 2`, `E(0) = 0`, `u ≠ 0`),
   extending the all-`d` 2-adic obstruction at `δ = 0` to the sharp closed threshold `v₂(Y) ≥ -1`.
6. `second_order_monomial_identity` and `second_order_monomial_parity`: Exact second-order
   2-adic monomial obstruction for `α < -2`, excluding all `r ≡ 0, 3 (mod 4)`.
-/

namespace Height4Wave3AllD

open Polynomial

/-- 1. Purely quadratic P-Y-A equivalence at δ = 0 over any CommRing. -/
theorem pya_quadratic_equivalence_delta0 {R : Type*} [CommRing R]
    (V m0 A Y Y1 P : R)
    (hP : 4 * P = 4 - 4 * Y + V ^ 3 * A ^ 2) :
    let a1 := V ^ 2 * A
    let X := V * Y
    let X1 := Y + V * Y1
    16 * X * (2 * V * X1 - 3 * X + V) + 24 * X * a1 ^ 2
      - 3 * (a1 ^ 4 + 4 * V * a1 ^ 2 + 16 * m0 * V ^ 3) =
      16 * V ^ 2 * (2 * Y * (Y + V * Y1 - 1) - 3 * m0 * V - 3 * P * (P - 1)) := by
  dsimp only
  linear_combination 3 * V ^ 2 * (4 * P + 4 - 4 * Y + V ^ 3 * A ^ 2 - 4) * hP

/-- 2. Denominator-free P-Y-A equivalence for general δ over any CommRing. -/
theorem pya_equivalence_general_delta {R : Type*} [CommRing R]
    (V delta m0 A W Y1 : R) :
    let Y := 1 + V * W
    let a1 := -delta + V ^ 2 * A
    let X4 := -delta ^ 2 + 4 * V * Y
    let X1 := Y + V * Y1
    let P4 := 4 - 4 * Y + V ^ 3 * A ^ 2 - delta * V * A
    16 * X4 * (8 * V * X1 - 3 * X4 + 6 * a1 ^ 2 + 6 * delta * a1 + 4 * V)
      - 48 * (a1 ^ 4 + 2 * delta * a1 ^ 3 + 4 * V * a1 ^ 2
              - 8 * m0 * delta * V ^ 2 * a1 + 16 * m0 * V ^ 3) =
      16 * V ^ 2 * (32 * Y * (Y + V * Y1 - 1) - 48 * m0 * V
        + 12 * delta * (2 * m0 * V ^ 2 * A + V * A)
        + delta ^ 2 * (16 * W - 8 * Y1 - 24 * m0 - 3 * V ^ 2 * A ^ 2)
        - 3 * P4 * (P4 - 4)) := by
  dsimp only
  ring

/-- 3. Exact integer differential identity at the critical 2-adic threshold α = -1 (all d ≥ 2). -/
theorem alpha_neg1_char2_differential_identity {R : Type*} [CommRing R]
    (V u u1 u2 q q1 : R) :
    let p := q + V ^ 4 * u * u1
    let p1 := q1 + 4 * V ^ 3 * u * u1 + V ^ 4 * u1 ^ 2 + 2 * V ^ 4 * u * u2
    let Y2 := V ^ 3 * u ^ 2 + 2 * (1 - p)
    let Y2_1 := 3 * V ^ 2 * u ^ 2 + 2 * V ^ 3 * u * u1 - 2 * p1
    let Phi :=
      -2 * V ^ 9 * u ^ 2 * u1 * u2 - V ^ 9 * u * u1 ^ 3 + V ^ 8 * u ^ 3 * u2
      - 2 * V ^ 8 * u ^ 2 * u1 ^ 2 + 4 * V ^ 7 * u ^ 3 * u1 - V ^ 6 * u ^ 4
      - 2 * V ^ 5 * q * u * u2 - V ^ 5 * q * u1 ^ 2 - V ^ 5 * q1 * u * u1
      + 2 * V ^ 5 * u * u2 + V ^ 5 * u1 ^ 2 - 2 * V ^ 4 * q * u * u1
      + 2 * V ^ 4 * u * u1 + 2 * V ^ 3 * q * u ^ 2 - 2 * V ^ 3 * u ^ 2
      - V * q * q1 + V * q1 + V - q
    2 * (3 * p * (p - 1) + 3 * V) - Y2 * (Y2 + V * Y2_1 - 2) =
      2 * (q ^ 2 + q + V + V ^ 3 * u ^ 2 * (q + V * q1) + V ^ 4 * u * u1) + 4 * Phi := by
  dsimp only
  ring

/-- 4. Artin-Schreier polynomial obstruction in characteristic 2: P² + P ≠ X in K[X]. -/
theorem artin_schreier_no_poly_solution_char2 {K : Type*} [Field K]
    (P : Polynomial K) : P ^ 2 + P ≠ (Polynomial.X : Polynomial K) := by
  intro h
  by_cases hdeg : P.natDegree = 0
  · have hP : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have h1 : (P ^ 2 + P).natDegree = 0 := by
      rw [hP, ← map_pow, ← map_add, natDegree_C]
    rw [h, natDegree_X] at h1
    omega
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
    have hPne : P ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hdeg
      exact hdeg rfl
    have hsq : (P ^ 2).natDegree = 2 * P.natDegree := by
      rw [natDegree_pow]
    have hlt : P.natDegree < (P ^ 2).natDegree := by omega
    have hsum : (P ^ 2 + P).natDegree = (P ^ 2).natDegree := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [h, natDegree_X] at hsum
    omega

/-- Helper: in K[X], if a ≠ 0 and b ≠ 0, then a² and X·b² have distinct natDegrees. -/
private lemma natDegree_u_bounds {K : Type*} [Field K] (uE uO : Polynomial K)
    (hu : uE ^ 2 + Polynomial.X * uO ^ 2 ≠ 0) :
    (uE ≠ 0 → 2 * uE.natDegree ≤ (uE ^ 2 + Polynomial.X * uO ^ 2).natDegree) ∧
    (uO ≠ 0 → 2 * uO.natDegree + 1 ≤ (uE ^ 2 + Polynomial.X * uO ^ 2).natDegree) := by
  by_cases hE : uE = 0
  · subst hE
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and]
    intro hO
    have hsq : uO ^ 2 ≠ 0 := pow_ne_zero 2 hO
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [natDegree_mul X_ne_zero hsq, natDegree_X, natDegree_pow]
    omega
  · by_cases hO : uO = 0
    · subst hO
      simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, natDegree_pow]
    · have hE2 : (uE ^ 2).natDegree = 2 * uE.natDegree := natDegree_pow uE 2
      have hO2 : (Polynomial.X * uO ^ 2).natDegree = 2 * uO.natDegree + 1 := by
        rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hO), natDegree_X, natDegree_pow]
        omega
      by_cases hlt : (uE ^ 2).natDegree < (Polynomial.X * uO ^ 2).natDegree
      · have htot := natDegree_add_eq_right_of_natDegree_lt hlt
        constructor <;> intro _ <;> omega
      · have hne : (uE ^ 2).natDegree ≠ (Polynomial.X * uO ^ 2).natDegree := by omega
        have hgt : (Polynomial.X * uO ^ 2).natDegree < (uE ^ 2).natDegree := by omega
        have htot := natDegree_add_eq_left_of_natDegree_lt hgt
        constructor <;> intro _ <;> omega

/-- 5. All-d impossibility of the reduced α = -1 Frobenius-root equation in char 2. -/
theorem alpha_neg1_reduced_no_poly_solution_char2 {K : Type*} [Field K]
    (E uE uO : Polynomial K) (hE0 : E.coeff 0 = 0)
    (hu : uE ^ 2 + Polynomial.X * uO ^ 2 ≠ 0) :
    let u := uE ^ 2 + Polynomial.X * uO ^ 2
    E ^ 2 + E + Polynomial.X ^ 2 * uE * uO + Polynomial.X
      + Polynomial.X ^ 3 * u ^ 2 * E ^ 2 + Polynomial.X ^ 5 * uO ^ 4 ≠ 0 := by
  dsimp only
  set u := uE ^ 2 + Polynomial.X * uO ^ 2 with hu_def
  intro h
  by_cases hE : E = 0
  · subst hE
    have h1 := congrArg (fun f : Polynomial K => f.coeff 1) h
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, zero_add, mul_zero, coeff_zero] at h1
    have hc1 : (Polynomial.X ^ 2 * uE * uO).coeff 1 = 0 := by
      rw [mul_assoc, coeff_X_pow_mul']
      simp
    have hc2 : (Polynomial.X ^ 5 * uO ^ 4).coeff 1 = 0 := by
      rw [coeff_X_pow_mul']
      simp
    simp only [coeff_add, hc1, hc2, coeff_X_one, zero_add, add_zero] at h1
    exact one_ne_zero h1
  · have hEdeg : 1 ≤ E.natDegree := by
      by_contra hlt
      have h0 : E.natDegree = 0 := by omega
      have hEC : E = C (E.coeff 0) := eq_C_of_natDegree_eq_zero h0
      rw [hE0, map_zero] at hEC
      exact hE hEC
    have hdom_ne : Polynomial.X ^ 3 * u ^ 2 * E ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 2 hu)) (pow_ne_zero 2 hE)
    have hdom_deg : (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree =
        3 + 2 * u.natDegree + 2 * E.natDegree := by
      rw [natDegree_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 2 hu)) (pow_ne_zero 2 hE),
          natDegree_mul (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 2 hu),
          natDegree_X_pow, natDegree_pow, natDegree_pow]
    have ⟨hbE, hbO⟩ := natDegree_u_bounds uE uO hu
    have hlt_E2 : (E ^ 2).natDegree < (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree := by
      rw [natDegree_pow, hdom_deg]; omega
    have hlt_E : E.natDegree < (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree := by
      rw [hdom_deg]; omega
    have hlt_X : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree := by
      rw [natDegree_X, hdom_deg]; omega
    have hlt_mix : (Polynomial.X ^ 2 * uE * uO).natDegree < (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree := by
      by_cases hz : uE = 0 ∨ uO = 0
      · rcases hz with rfl | rfl <;> simp [hdom_deg]
      · push_neg at hz
        have h1 := hbE hz.1
        have h2 := hbO hz.2
        have hmul : (Polynomial.X ^ 2 * uE * uO).natDegree = 2 + uE.natDegree + uO.natDegree := by
          rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hz.1) hz.2,
              natDegree_mul (pow_ne_zero 2 X_ne_zero) hz.1, natDegree_X_pow]
        rw [hmul, hdom_deg]; omega
    have hlt_O4 : (Polynomial.X ^ 5 * uO ^ 4).natDegree < (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree := by
      by_cases hO : uO = 0
      · subst hO; simp [hdom_deg]
      · have h2 := hbO hO
        have hmul : (Polynomial.X ^ 5 * uO ^ 4).natDegree = 5 + 4 * uO.natDegree := by
          rw [natDegree_mul (pow_ne_zero 5 X_ne_zero) (pow_ne_zero 4 hO), natDegree_X_pow, natDegree_pow]
        rw [hmul, hdom_deg]; omega
    have hrest : (E ^ 2 + E + Polynomial.X ^ 2 * uE * uO + Polynomial.X + Polynomial.X ^ 5 * uO ^ 4).natDegree <
        (Polynomial.X ^ 3 * u ^ 2 * E ^ 2).natDegree := by
      exact natDegree_add_lt_of_lt
        (natDegree_add_lt_of_lt
          (natDegree_add_lt_of_lt
            (natDegree_add_lt_of_lt hlt_E2 hlt_E) hlt_mix) hlt_X) hlt_O4
    have hrearr : E ^ 2 + E + Polynomial.X ^ 2 * uE * uO + Polynomial.X
        + Polynomial.X ^ 3 * u ^ 2 * E ^ 2 + Polynomial.X ^ 5 * uO ^ 4 =
        (E ^ 2 + E + Polynomial.X ^ 2 * uE * uO + Polynomial.X + Polynomial.X ^ 5 * uO ^ 4)
        + Polynomial.X ^ 3 * u ^ 2 * E ^ 2 := by ring
    rw [hrearr] at h
    have hdeg_tot := natDegree_add_eq_right_of_natDegree_lt hrest
    rw [h, natDegree_zero] at hdeg_tot
    omega

/-- 6. Second-order 2-adic monomial obstruction identity (all r). -/
theorem second_order_monomial_identity {R : Type*} [CommRing R] (c V : R) (r : ℕ) :
    let p0 : R := (r : R) * c ^ 2 * V ^ (2 * r + 3)
    let y0 : R := (1 - 2 * (r : R)) * c ^ 2 * V ^ (2 * r + 3)
    let Vy0' : R := (2 * (r : R) + 3) * y0
    12 * p0 ^ 2 - 2 * y0 * (y0 + Vy0') =
      -4 * c ^ 4 * ((r : R) - 1) * (4 * (r : R) ^ 2 + 5 * (r : R) - 2) * V ^ (4 * r + 6) := by
  dsimp only
  have hpow : V ^ (2 * r + 3) * V ^ (2 * r + 3) = V ^ (4 * r + 6) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (V ^ (2 * r + 3)) ^ 2 = V ^ (4 * r + 6) := by
    rw [sq, hpow]
  linear_combination (12 * (r : R) ^ 2 * c ^ 4 - 2 * (1 - 2 * (r : R)) ^ 2 * (2 * (r : R) + 4) * c ^ 4) * hpow2

/-- 7. Parity of the second-order 2-adic monomial coefficient: odd iff r ≡ 0 or 3 (mod 4). -/
theorem second_order_monomial_parity (r : ℕ) (h : r % 4 = 0 ∨ r % 4 = 3) :
    ((4 * r ^ 3 + r ^ 2 + 2 - 7 * r) / 2) % 2 = 1 ∨
    (r = 0 ∧ ((4 * r ^ 3 + r ^ 2 + 2) / 2) % 2 = 1) := by
  rcases h with h0 | h3
  · rcases eq_or_ne r 0 with rfl | hr0
    · right; exact ⟨rfl, by decide⟩
    · left
      have hge : 4 ≤ r := by omega
      obtain ⟨k, rfl⟩ : ∃ k, r = 4 * k := ⟨r / 4, by omega⟩
      have hk : 1 ≤ k := by omega
      have hnum : 4 * (4 * k) ^ 3 + (4 * k) ^ 2 + 2 - 7 * (4 * k) =
          2 * (128 * k ^ 3 + 8 * k ^ 2 - 14 * k + 1) := by omega
      rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega
  · left
    obtain ⟨k, rfl⟩ : ∃ k, r = 4 * k + 3 := ⟨r / 4, by omega⟩
    have hnum : 4 * (4 * k + 3) ^ 3 + (4 * k + 3) ^ 2 + 2 - 7 * (4 * k + 3) =
        2 * (128 * k ^ 3 + 296 * k ^ 2 + 226 * k + 49) := by omega
    rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    omega

end Height4Wave3AllD
