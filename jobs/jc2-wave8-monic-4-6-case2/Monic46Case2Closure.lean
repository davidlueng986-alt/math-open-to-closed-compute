import Mathlib

/-!
# Monic Non-Coprime (4, 6) Case II Closure in A₁(k) (char k = 0)

This file gives a completely elementary, self-contained, zero-`sorry` proof in Lean 4.36.0
that for any field `k` of characteristic 0, there exist NO polynomials `u, w, V ∈ k[X]`
and constant `c₂ ∈ k` such that the monic fourth-order differential operator
  `P = (∂² + u)² + w ∂ + V`
and its even fractional-power partner
  `Q = (P^{3/2})_+ + c₂ (P^{1/2})_+`
satisfy `[Q, P] = 1` in the Weyl algebra `A₁(k) = k[X][∂]`.

Zero external theorems (no Malgrange–Miwa, no Painlevé analysis) are used.
-/

set_option linter.unusedSimpArgs false

open Polynomial

namespace Monic46Case2

section Helpers

variable {k : Type*} [Field k] [CharZero k]

/-- Shorthand for iterated polynomial derivatives. -/
def dN : ℕ → k[X] → k[X]
  | 0, p => p
  | n + 1, p => (dN n p).derivative

abbrev d1 (p : k[X]) : k[X] := p.derivative
abbrev d2 (p : k[X]) : k[X] := p.derivative.derivative
abbrev d3 (p : k[X]) : k[X] := (d2 p).derivative
abbrev d4 (p : k[X]) : k[X] := (d3 p).derivative
abbrev d5 (p : k[X]) : k[X] := (d4 p).derivative
abbrev d6 (p : k[X]) : k[X] := (d5 p).derivative

@[simp] lemma dN_zero (p : k[X]) : dN 0 p = p := rfl
@[simp] lemma dN_one (p : k[X]) : dN 1 p = d1 p := rfl
@[simp] lemma dN_two (p : k[X]) : dN 2 p = d2 p := rfl
@[simp] lemma dN_three (p : k[X]) : dN 3 p = d3 p := rfl
@[simp] lemma dN_four (p : k[X]) : dN 4 p = d4 p := rfl
@[simp] lemma dN_five (p : k[X]) : dN 5 p = d5 p := rfl
@[simp] lemma dN_six (p : k[X]) : dN 6 p = d6 p := rfl

lemma d1_two : derivative (2 : k[X]) = 0 := by rw [← map_ofNat C 2, derivative_C]
lemma d1_three : derivative (3 : k[X]) = 0 := by rw [← map_ofNat C 3, derivative_C]
lemma d1_four : derivative (4 : k[X]) = 0 := by rw [← map_ofNat C 4, derivative_C]
lemma d1_five : derivative (5 : k[X]) = 0 := by rw [← map_ofNat C 5, derivative_C]
lemma d1_six : derivative (6 : k[X]) = 0 := by rw [← map_ofNat C 6, derivative_C]
lemma d1_seven : derivative (7 : k[X]) = 0 := by rw [← map_ofNat C 7, derivative_C]

lemma d1_pow_two (p : k[X]) : d1 (p ^ 2) = 2 * p * d1 p := by
  rw [pow_two, derivative_mul]; ring

lemma d1_pow_three (p : k[X]) : d1 (p ^ 3) = 3 * p ^ 2 * d1 p := by
  rw [show p ^ 3 = p * p ^ 2 by ring, derivative_mul, d1_pow_two]; ring

lemma d1_C_mul (c : k) (p : k[X]) : d1 (C c * p) = C c * d1 p := by
  rw [derivative_mul, derivative_C, zero_mul, zero_add]

lemma C_eight_eq : (8 : k[X]) = C (8 : k) := by simp

lemma eq_of_eight_mul_eq {a b : k[X]} (h : (8 : k[X]) * a = (8 : k[X]) * b) : a = b := by
  rw [C_eight_eq] at h
  exact mul_left_cancel₀ (by simp) h

lemma eight_mul_C_inv2 : (8 : k[X]) * C ((2 : k)⁻¹) = 4 := by
  rw [C_eight_eq, ← C_mul, show (8 : k) * (2 : k)⁻¹ = 4 by norm_num]; simp

lemma eight_mul_C_inv4 : (8 : k[X]) * C ((4 : k)⁻¹) = 2 := by
  rw [C_eight_eq, ← C_mul, show (8 : k) * (4 : k)⁻¹ = 2 by norm_num]; simp

lemma eight_mul_C_inv8 : (8 : k[X]) * C ((8 : k)⁻¹) = 1 := by
  rw [C_eight_eq, ← C_mul, show (8 : k) * (8 : k)⁻¹ = 1 by norm_num]; simp

/-- Every polynomial over a field of characteristic 0 has a polynomial antiderivative. -/
lemma exists_antideriv (w : k[X]) : ∃ W : k[X], d1 W = w := by
  refine Polynomial.induction_on' w ?_ ?_
  · intro p q ⟨Wp, hWp⟩ ⟨Wq, hWq⟩
    exact ⟨Wp + Wq, by simp [d1, hWp, hWq]⟩
  · intro n a
    refine ⟨monomial (n + 1) (a / ((n + 1 : ℕ) : k)), ?_⟩
    rw [d1, derivative_monomial, Nat.add_sub_cancel]
    congr 1
    exact div_mul_cancel₀ a (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- Over characteristic 0, a polynomial with zero derivative is constant. -/
lemma eq_C_of_d1_eq_zero {p : k[X]} (h : d1 p = 0) : ∃ c : k, p = C c := by
  by_cases hdeg : p.natDegree = 0
  · exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  · exfalso
    have hpos : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
    have hp0 : p ≠ 0 := by intro hp; simp [hp] at hdeg
    have hc := congr_arg (fun q => q.coeff (p.natDegree - 1)) h
    rw [d1, coeff_derivative, coeff_zero] at hc
    rw [Nat.sub_add_cancel hpos, coeff_natDegree] at hc
    have hne : p.leadingCoeff * ((p.natDegree : ℕ) : k) ≠ 0 :=
      mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr hdeg)
    exact hne (by simpa [Nat.sub_add_cancel hpos] using hc)

lemma natDegree_d1_le (p : k[X]) : (d1 p).natDegree ≤ p.natDegree - 1 :=
  natDegree_derivative_le p

lemma natDegree_d1_eq {p : k[X]} (hp : 1 ≤ p.natDegree) :
    (d1 p).natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  apply le_antisymm (natDegree_d1_le p)
  apply le_natDegree_of_ne_zero
  rw [d1, coeff_derivative, Nat.sub_add_cancel hp, coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr (by omega))

lemma leadingCoeff_d1_eq {p : k[X]} (hp : 1 ≤ p.natDegree) :
    (d1 p).leadingCoeff = p.leadingCoeff * (p.natDegree : k) := by
  rw [← coeff_natDegree, natDegree_d1_eq hp, d1, coeff_derivative, Nat.sub_add_cancel hp,
    coeff_natDegree]

lemma d1_ne_zero_of_one_le {p : k[X]} (hp : 1 ≤ p.natDegree) : d1 p ≠ 0 := by
  intro h
  have ⟨c, hc⟩ := eq_C_of_d1_eq_zero h
  rw [hc, natDegree_C] at hp
  omega

lemma coeff_d1_eq (p : k[X]) (n : ℕ) :
    (d1 p).coeff n = p.coeff (n + 1) * ((n + 1 : ℕ) : k) :=
  coeff_derivative p n

lemma natDegree_d2_le (p : k[X]) : (d2 p).natDegree ≤ p.natDegree - 2 := by
  calc (d2 p).natDegree ≤ (d1 p).natDegree - 1 := natDegree_d1_le _
    _ ≤ (p.natDegree - 1) - 1 := Nat.sub_le_sub_right (natDegree_d1_le p) 1
    _ = p.natDegree - 2 := by omega

lemma natDegree_d3_le (p : k[X]) : (d3 p).natDegree ≤ p.natDegree - 3 := by
  calc (d3 p).natDegree ≤ (d2 p).natDegree - 1 := natDegree_d1_le _
    _ ≤ (p.natDegree - 2) - 1 := Nat.sub_le_sub_right (natDegree_d2_le p) 1
    _ = p.natDegree - 3 := by omega

lemma natDegree_d4_le (p : k[X]) : (d4 p).natDegree ≤ p.natDegree - 4 := by
  calc (d4 p).natDegree ≤ (d3 p).natDegree - 1 := natDegree_d1_le _
    _ ≤ (p.natDegree - 3) - 1 := Nat.sub_le_sub_right (natDegree_d3_le p) 1
    _ = p.natDegree - 4 := by omega

lemma natDegree_d5_le (p : k[X]) : (d5 p).natDegree ≤ p.natDegree - 5 := by
  calc (d5 p).natDegree ≤ (d4 p).natDegree - 1 := natDegree_d1_le _
    _ ≤ (p.natDegree - 4) - 1 := Nat.sub_le_sub_right (natDegree_d4_le p) 1
    _ = p.natDegree - 5 := by omega

lemma natDegree_C_mul_le (c : k) (p : k[X]) : (C c * p).natDegree ≤ p.natDegree := by
  calc (C c * p).natDegree ≤ (C c).natDegree + p.natDegree := natDegree_mul_le
    _ = p.natDegree := by simp

lemma coeff_mul_add_eq (p q : k[X]) :
    (p * q).coeff (p.natDegree + q.natDegree) = p.leadingCoeff * q.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [← natDegree_mul hp hq, coeff_natDegree, leadingCoeff_mul]

lemma two_mul_C_mul (c : k) (p : k[X]) : (2 : k[X]) * C c * p = C (2 * c) * p := by
  rw [map_mul, map_ofNat]

lemma three_mul_mul (p q : k[X]) : (3 : k[X]) * p * q = C (3 : k) * (p * q) := by
  rw [map_ofNat, mul_assoc]

lemma inv4_three_mul (p q : k[X]) :
    C ((4 : k)⁻¹) * (3 * p * q) = C ((3 / 4 : k)) * (p * q) := by
  have h3 : (3 : k[X]) = C (3 : k) := by rw [map_ofNat]
  rw [h3, ← mul_assoc, ← mul_assoc, ← C_mul, show (4 : k)⁻¹ * 3 = 3 / 4 by ring]

lemma inv2_C_mul (c : k) (p : k[X]) :
    C ((2 : k)⁻¹) * C c * p = C ((2 : k)⁻¹ * c) * p := by
  rw [map_mul]

/-- Key degree bound for `2 * u * f'' + u' * f'`. -/
lemma natDegree_u_op_le (u f : k[X]) :
    (2 * u * d2 f + d1 u * d1 f).natDegree ≤ u.natDegree + f.natDegree - 2 := by
  refine natDegree_add_le_of_degree_le ?_ ?_
  · apply degree_le_of_natDegree_le
    by_cases hf : 2 ≤ f.natDegree
    · rw [show (2 : k[X]) * u * d2 f = C (2 : k) * (u * d2 f) by rw [map_ofNat, mul_assoc]]
      calc (C (2 : k) * (u * d2 f)).natDegree ≤ (u * d2 f).natDegree := natDegree_C_mul_le _ _
        _ ≤ u.natDegree + (d2 f).natDegree := natDegree_mul_le
        _ ≤ u.natDegree + (f.natDegree - 2) := by gcongr; exact natDegree_d2_le f
        _ = u.natDegree + f.natDegree - 2 := by omega
    · have h0 : d2 f = 0 := by
        have hle : f.natDegree ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · rw [eq_C_of_natDegree_eq_zero h0]; simp [d2, d1]
        · have h1d : (d1 f).natDegree = 0 := by rw [natDegree_d1_eq (by omega)]; omega
          rw [d2, eq_C_of_natDegree_eq_zero h1d, derivative_C]
      simp [h0]
  · apply degree_le_of_natDegree_le
    by_cases hu : u.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hu]; simp [d1]
    · by_cases hf : f.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hf]; simp [d1]
      · calc (d1 u * d1 f).natDegree
            ≤ (d1 u).natDegree + (d1 f).natDegree := natDegree_mul_le
          _ ≤ (u.natDegree - 1) + (f.natDegree - 1) := by gcongr <;> exact natDegree_d1_le _
          _ = u.natDegree + f.natDegree - 2 := by omega

lemma natDegree_u_op_deriv_le (u f : k[X]) :
    (d1 (2 * u * d2 f + d1 u * d1 f)).natDegree ≤ u.natDegree + f.natDegree - 3 := by
  calc (d1 (2 * u * d2 f + d1 u * d1 f)).natDegree
      ≤ (2 * u * d2 f + d1 u * d1 f).natDegree - 1 := natDegree_d1_le _
    _ ≤ (u.natDegree + f.natDegree - 2) - 1 := Nat.sub_le_sub_right (natDegree_u_op_le u f) 1
    _ = u.natDegree + f.natDegree - 3 := by omega

lemma coeff_u_op_top (u f : k[X]) (hf : 1 ≤ f.natDegree) (hsum : 2 ≤ u.natDegree + f.natDegree) :
    (2 * u * d2 f + d1 u * d1 f).coeff (u.natDegree + f.natDegree - 2) =
      u.leadingCoeff * f.leadingCoeff *
        ((f.natDegree : k) * (2 * (f.natDegree : k) + (u.natDegree : k) - 2)) := by
  rw [coeff_add]
  have h1 : (2 * u * d2 f).coeff (u.natDegree + f.natDegree - 2) =
      2 * u.leadingCoeff * f.leadingCoeff * ((f.natDegree : k) * ((f.natDegree : k) - 1)) := by
    by_cases hf2 : 2 ≤ f.natDegree
    · have hd2_deg : (d2 f).natDegree = f.natDegree - 2 := by
        rw [d2, natDegree_d1_eq (by rw [natDegree_d1_eq hf]; omega), natDegree_d1_eq hf]; omega
      have hd2_lc : (d2 f).leadingCoeff =
          f.leadingCoeff * (f.natDegree : k) * ((f.natDegree : k) - 1) := by
        rw [d2, leadingCoeff_d1_eq (by rw [natDegree_d1_eq hf]; omega),
          leadingCoeff_d1_eq hf, natDegree_d1_eq hf]
        rw [Nat.cast_sub hf, Nat.cast_one]; ring
      have hidx : u.natDegree + f.natDegree - 2 = u.natDegree + (d2 f).natDegree := by omega
      rw [show (2 : k[X]) * u * d2 f = C (2 : k) * (u * d2 f) by rw [map_ofNat, mul_assoc],
        coeff_C_mul, hidx, coeff_mul_add_eq, hd2_lc]
      ring
    · have hf1 : f.natDegree = 1 := by omega
      have h0 : d2 f = 0 := by
        have h1d : (d1 f).natDegree = 0 := by rw [natDegree_d1_eq hf]; omega
        rw [d2, eq_C_of_natDegree_eq_zero h1d, derivative_C]
      simp [h0, hf1]
  have h2 : (d1 u * d1 f).coeff (u.natDegree + f.natDegree - 2) =
      u.leadingCoeff * f.leadingCoeff * ((u.natDegree : k) * (f.natDegree : k)) := by
    by_cases hu1 : 1 ≤ u.natDegree
    · have hidx : u.natDegree + f.natDegree - 2 = (d1 u).natDegree + (d1 f).natDegree := by
        rw [natDegree_d1_eq hu1, natDegree_d1_eq hf]; omega
      rw [hidx, coeff_mul_add_eq, leadingCoeff_d1_eq hu1, leadingCoeff_d1_eq hf]
      ring
    · have hu0 : u.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hu0]
      simp [d1, hu0]
  rw [h1, h2]; ring

lemma coeff_u_op_deriv_top (u f : k[X]) (hf : 1 ≤ f.natDegree)
    (hsum : 3 ≤ u.natDegree + f.natDegree) :
    (d1 (2 * u * d2 f + d1 u * d1 f)).coeff (u.natDegree + f.natDegree - 3) =
      u.leadingCoeff * f.leadingCoeff *
        ((f.natDegree : k) * (2 * (f.natDegree : k) + (u.natDegree : k) - 2) *
         ((u.natDegree : k) + (f.natDegree : k) - 2)) := by
  rw [coeff_d1_eq]
  have hidx : u.natDegree + f.natDegree - 3 + 1 = u.natDegree + f.natDegree - 2 := by omega
  rw [hidx, coeff_u_op_top u f hf (by omega)]
  have hcast : ((u.natDegree + f.natDegree - 2 : ℕ) : k) =
      (u.natDegree : k) + (f.natDegree : k) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]; norm_num
  rw [hcast]; ring

end Helpers

/-! ## Section 1: Explicit Weyl Algebra A₁(k) Operators P and Q -/

section WeylOperators

variable {k : Type*} [Field k] [CharZero k]

/-- Exact differential operator multiplication in `A₁(k) = k[X][∂]` for operators of orders `≤ dA, dB`. -/
def pdoMul (A B : ℕ → k[X]) (dA dB : ℕ) (n : ℕ) : k[X] :=
  ∑ i ∈ Finset.range (dA + 1), ∑ j ∈ Finset.range (dB + 1),
    if n ≤ i + j ∧ i + j ≤ n + i then
      (Nat.choose i (i + j - n) : k[X]) * A i * dN (i + j - n) (B j)
    else 0

/-- Exact commutator `[A, B] = A B - B A` in `A₁(k)`. -/
def pdoComm (A B : ℕ → k[X]) (dA dB : ℕ) (n : ℕ) : k[X] :=
  pdoMul A B dA dB n - pdoMul B A dB dA n

/-- Monic fourth-order operator `P = (∂² + u)² + w ∂ + V`. -/
def P_46 (u w V : k[X]) : ℕ → k[X]
  | 4 => 1
  | 2 => 2 * u
  | 1 => w + 2 * d1 u
  | 0 => V + u ^ 2 + d2 u
  | _ => 0

/-- Even fractional-power partner `Q = (P^{3/2})_+ + c₂ (P^{1/2})_+`. -/
def Q_46 (u w V : k[X]) (c2 : k) : ℕ → k[X]
  | 6 => 1
  | 4 => 3 * u
  | 3 => C ((2 : k)⁻¹) * (3 * w) + 6 * d1 u
  | 2 => C c2 + C ((2 : k)⁻¹) * (3 * V) + 3 * u ^ 2 + 7 * d2 u + C ((2 : k)⁻¹) * (3 * d1 w)
  | 1 => C ((2 : k)⁻¹) * (3 * u * w) + 6 * u * d1 u + C ((2 : k)⁻¹) * (3 * d1 V) +
         4 * d3 u + C ((4 : k)⁻¹) * (5 * d2 w)
  | 0 => C c2 * u + C ((2 : k)⁻¹) * (3 * V * u) + u ^ 3 + 3 * u * d2 u +
         C ((8 : k)⁻¹) * (3 * w ^ 2) + C ((4 : k)⁻¹) * (3 * w * d1 u) +
         C ((4 : k)⁻¹) * (5 * d2 V) + 2 * (d1 u) ^ 2 + d4 u
  | _ => 0

/-- Decoupled polynomials `J₂`, `I₂`, `E_D`, `MDI_LHS`, `I₀`, and `I₁`. -/
def J2_poly (u W : k[X]) (c2 : k) : k[X] :=
  2 * C c2 * W - C ((4 : k)⁻¹) * W ^ 3 - 2 * u * d2 W - d1 u * d1 W - C ((2 : k)⁻¹) * d4 W

def I2_poly (u W D : k[X]) (c2 : k) : k[X] :=
  d1 (J2_poly u W c2) + 3 * D * d1 W

def ED_poly (u D : k[X]) (c2 : k) : k[X] :=
  2 * C c2 * D + C ((2 : k)⁻¹) * (3 * D ^ 2) - 2 * u * d2 D - d1 u * d1 D - C ((2 : k)⁻¹) * d4 D

def MDI_LHS (u W D : k[X]) (c2 : k) : k[X] :=
  d1 (ED_poly u D c2) - C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 D)

def I0_poly (W D : k[X]) : k[X] :=
  C ((2 : k)⁻¹) * (d1 D * d2 W - d2 D * d1 W)

def I1_poly (u W R : k[X]) (c2 : k) : k[X] :=
  2 * C c2 * R + C ((2 : k)⁻¹) * (3 * R ^ 2) - 2 * u * d2 R - d1 u * d1 R -
    C ((2 : k)⁻¹) * (3 * u * (d1 W) ^ 2) - C ((2 : k)⁻¹) * d4 R -
    C ((4 : k)⁻¹) * (5 * d1 W * d3 W) - C ((8 : k)⁻¹) * (5 * (d2 W) ^ 2)

set_option maxHeartbeats 800000 in
/-- Exact identity 1: `[Q, P]_2 = (I₂)'`. -/
theorem comm_Q_P_2_eq (u W D : k[X]) (c2 : k) :
    pdoComm (Q_46 u (d1 W) (D - C ((4 : k)⁻¹) * W ^ 2 + C ((2 : k)⁻¹) * d2 W) c2)
            (P_46 u (d1 W) (D - C ((4 : k)⁻¹) * W ^ 2 + C ((2 : k)⁻¹) * d2 W)) 6 4 2 =
      d1 (I2_poly u W D c2) := by
  apply eq_of_eight_mul_eq
  simp only [pdoComm, pdoMul, Q_46, P_46, I2_poly, J2_poly,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    dN_zero, dN_one, dN_two, dN_three, dN_four, dN_five, dN_six,
    d1, d2, d3, d4, d5, d6,
    derivative_add, derivative_sub, derivative_mul, derivative_neg, derivative_C,
    derivative_one, derivative_zero, d1_two, d1_three, d1_four, d1_five, d1_six, d1_seven,
    d1_pow_two, d1_pow_three, d1_C_mul,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, mul_one, neg_mul, mul_neg, neg_add, neg_sub, neg_zero,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4, eight_mul_C_inv8]
  ring

set_option maxHeartbeats 1200000 in
/-- Exact identity 2 (Master Differential Identity):
    `[Q, P]_1 - (1/2) [Q, P]_2' = MDI_LHS - (1/2) W I₂ + (1/2) I₂''`. -/
theorem comm_Q_P_1_red_eq (u W D : k[X]) (c2 : k) :
    let V := D - C ((4 : k)⁻¹) * W ^ 2 + C ((2 : k)⁻¹) * d2 W
    pdoComm (Q_46 u (d1 W) V c2) (P_46 u (d1 W) V) 6 4 1 -
        C ((2 : k)⁻¹) * d1 (pdoComm (Q_46 u (d1 W) V c2) (P_46 u (d1 W) V) 6 4 2) =
      MDI_LHS u W D c2 - C ((2 : k)⁻¹) * W * I2_poly u W D c2 +
        C ((2 : k)⁻¹) * d2 (I2_poly u W D c2) := by
  intro V
  apply eq_of_eight_mul_eq
  simp only [V, pdoComm, pdoMul, Q_46, P_46, MDI_LHS, ED_poly, I2_poly, J2_poly,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    dN_zero, dN_one, dN_two, dN_three, dN_four, dN_five, dN_six,
    d1, d2, d3, d4, d5, d6,
    derivative_add, derivative_sub, derivative_mul, derivative_neg, derivative_C,
    derivative_one, derivative_zero, d1_two, d1_three, d1_four, d1_five, d1_six, d1_seven,
    d1_pow_two, d1_pow_three, d1_C_mul,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, mul_one, neg_mul, mul_neg, neg_add, neg_sub, neg_zero,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4, eight_mul_C_inv8]
  ring

set_option maxHeartbeats 1200000 in
/-- Exact identity 3: `[Q, P]_0 - (1/2)[Q, P]_1' + (1/4)[Q, P]_2'' = (I₀)' - (1/2) u' I₂`. -/
theorem comm_Q_P_0_red_eq (u W D : k[X]) (c2 : k) :
    let V := D - C ((4 : k)⁻¹) * W ^ 2 + C ((2 : k)⁻¹) * d2 W
    pdoComm (Q_46 u (d1 W) V c2) (P_46 u (d1 W) V) 6 4 0 -
        C ((2 : k)⁻¹) * d1 (pdoComm (Q_46 u (d1 W) V c2) (P_46 u (d1 W) V) 6 4 1) +
        C ((4 : k)⁻¹) * d2 (pdoComm (Q_46 u (d1 W) V c2) (P_46 u (d1 W) V) 6 4 2) =
      d1 (I0_poly W D) - C ((2 : k)⁻¹) * d1 u * I2_poly u W D c2 := by
  intro V
  apply eq_of_eight_mul_eq
  simp only [V, pdoComm, pdoMul, Q_46, P_46, I0_poly, I2_poly, J2_poly,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    dN_zero, dN_one, dN_two, dN_three, dN_four, dN_five, dN_six,
    d1, d2, d3, d4, d5, d6,
    derivative_add, derivative_sub, derivative_mul, derivative_neg, derivative_C,
    derivative_one, derivative_zero, d1_two, d1_three, d1_four, d1_five, d1_six, d1_seven,
    d1_pow_two, d1_pow_three, d1_C_mul,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, mul_one, neg_mul, mul_neg, neg_add, neg_sub, neg_zero,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4, eight_mul_C_inv8]
  ring

/-- Exact identity 4: third first integral `I₁' = MDI_LHS - (1/2) W I₂` when `D = (1/4) W² + R`. -/
theorem d1_I1_eq (u W R : k[X]) (c2 : k) :
    d1 (I1_poly u W R c2) =
      MDI_LHS u W (C ((4 : k)⁻¹) * W ^ 2 + R) c2 -
        C ((2 : k)⁻¹) * W * I2_poly u W (C ((4 : k)⁻¹) * W ^ 2 + R) c2 := by
  apply eq_of_eight_mul_eq
  simp only [I1_poly, MDI_LHS, ED_poly, I2_poly, J2_poly,
    d1, d2, d3, d4, d5, d6,
    derivative_add, derivative_sub, derivative_mul, derivative_neg, derivative_C,
    derivative_one, derivative_zero, d1_two, d1_three, d1_four, d1_five, d1_six, d1_seven,
    d1_pow_two, d1_pow_three, d1_C_mul,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, mul_one, neg_mul, mul_neg, neg_add, neg_sub, neg_zero,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4, eight_mul_C_inv8]
  ring

end WeylOperators

/-! ## Section 2: Degree-Balance Analysis & Indicial Quadratic Kill -/

section DegreeBalance

variable {k : Type*} [Field k] [CharZero k]

/-- Core system satisfied by `(u, W, D, R)` with `D = (1/4) W² + R`. -/
structure Case2System (u W D R : k[X]) (c2 K1 K2 K3 : k) : Prop where
  hDR : D = C ((4 : k)⁻¹) * W ^ 2 + R
  hI2 : I2_poly u W D c2 = C K1
  hMDI : MDI_LHS u W D c2 = C ((2 : k)⁻¹) * C K1 * W
  hI1 : I1_poly u W R c2 = C K2
  hI0 : I0_poly W D = X + C ((2 : k)⁻¹) * C K1 * u + C K3

/-- Non-degeneracy: `deg W ≥ 1` and `deg D ≥ 1`. -/
lemma deg_W_ge_one {u W D R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D R c2 K1 K2 K3) : 1 ≤ W.natDegree := by
  by_contra h
  have hW0 : W.natDegree = 0 := by omega
  have hWd : d1 W = 0 := by rw [eq_C_of_natDegree_eq_zero hW0]; simp [d1]
  have hW2 : d2 W = 0 := by simp [d2, hWd]
  have hW3 : d3 W = 0 := by simp [d3, hW2]
  have hW4 : d4 W = 0 := by simp [d4, hW3]
  have hW5 : d5 W = 0 := by simp [d5, hW4]
  have hK1 : K1 = 0 := by
    have h0 := S.hI2
    simp only [I2_poly, J2_poly, d1, d2, d3, d4, d5,
      derivative_add, derivative_sub, derivative_mul, derivative_C,
      d1_two, d1_three, d1_pow_three, d1_C_mul] at h0
    have hzero : (0 : k[X]) = C K1 := by
      simpa [d1, d2, d3, d4, d5, hWd, hW2, hW3, hW4, hW5] using h0
    exact (C_eq_zero.mp hzero.symm)
  have hI0z : I0_poly W D = 0 := by simp [I0_poly, hWd, hW2]
  have hX := S.hI0
  rw [hI0z, hK1, map_zero, mul_zero, zero_mul, add_zero] at hX
  have hdeg := congr_arg natDegree hX
  rw [natDegree_zero, natDegree_X_add_C] at hdeg
  omega

lemma deg_D_ge_one {u W D R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D R c2 K1 K2 K3) : 1 ≤ D.natDegree := by
  have hm := deg_W_ge_one S
  have hWne : W ≠ 0 := by intro h; simp [h] at hm
  by_contra h
  have hD0 : D.natDegree = 0 := by omega
  have hDd : d1 D = 0 := by rw [eq_C_of_natDegree_eq_zero hD0]; simp [d1]
  have hD2 : d2 D = 0 := by simp [d2, hDd]
  have hD3 : d3 D = 0 := by simp [d3, hD2]
  have hD4 : d4 D = 0 := by simp [d4, hD3]
  have hD5 : d5 D = 0 := by simp [d5, hD4]
  have hK1 : K1 = 0 := by
    have h0 := S.hMDI
    simp only [MDI_LHS, ED_poly, d1, d2, d3, d4, d5,
      derivative_add, derivative_sub, derivative_mul, derivative_C,
      d1_two, d1_three, d1_pow_two, d1_C_mul] at h0
    have hzero : (0 : k[X]) = C ((2 : k)⁻¹) * C K1 * W := by
      simpa [d1, d2, d3, d4, d5, hDd, hD2, hD3, hD4, hD5] using h0
    have h1 : C ((2 : k)⁻¹) * C K1 = 0 :=
      (mul_eq_zero.mp hzero.symm).resolve_right hWne
    have h2 : C K1 = 0 := (mul_eq_zero.mp h1).resolve_left (by simp)
    exact C_eq_zero.mp h2
  have hI0z : I0_poly W D = 0 := by simp [I0_poly, hDd, hD2]
  have hX := S.hI0
  rw [hI0z, hK1, map_zero, mul_zero, zero_mul, add_zero] at hX
  have hdeg := congr_arg natDegree hX
  rw [natDegree_zero, natDegree_X_add_C] at hdeg
  omega

/-- Rewriting `I₂` in terms of `R` (where `D = (1/4) W² + R`): the `W² W'` terms cancel! -/
lemma I2_in_R {u W D R : k[X]} {c2 : k} (hDR : D = C ((4 : k)⁻¹) * W ^ 2 + R) :
    I2_poly u W D c2 =
      2 * C c2 * d1 W + 3 * R * d1 W - d1 (2 * u * d2 W + d1 u * d1 W) -
        C ((2 : k)⁻¹) * d5 W := by
  rw [hDR]
  apply eq_of_eight_mul_eq
  simp only [I2_poly, J2_poly, d1, d2, d3, d4, d5,
    derivative_add, derivative_sub, derivative_mul, derivative_C,
    d1_two, d1_three, d1_pow_three,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4]
  ring

/-- Rewriting `I₀` in terms of `R` (where `D = (1/4) W² + R`). -/
lemma I0_in_R {W D R : k[X]} (hDR : D = C ((4 : k)⁻¹) * W ^ 2 + R) :
    I0_poly W D = C ((2 : k)⁻¹) * (d1 R * d2 W - d2 R * d1 W) - C ((4 : k)⁻¹) * (d1 W) ^ 3 := by
  rw [hDR]
  apply eq_of_eight_mul_eq
  simp only [I0_poly, d1, d2,
    derivative_add, derivative_sub, derivative_mul, derivative_C,
    d1_two, d1_three, d1_pow_two,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4]
  ring

/-- Bound on `deg R` from `I₂ = C K₁`: `R.natDegree ≤ u.natDegree - 2`. -/
lemma deg_R_le {u W D R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D R c2 K1 K2 K3) :
    R.natDegree ≤ u.natDegree - 2 := by
  have hm := deg_W_ge_one S
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_one_le hm
  by_cases hR0 : R = 0
  · simp [hR0]
  · have hEq : 3 * R * d1 W =
        C K1 - 2 * C c2 * d1 W + d1 (2 * u * d2 W + d1 u * d1 W) + C ((2 : k)⁻¹) * d5 W := by
      have hI := S.hI2
      rw [I2_in_R S.hDR] at hI
      linear_combination hI
    have hLHS : (3 * R * d1 W).natDegree = R.natDegree + (W.natDegree - 1) := by
      rw [three_mul_mul, natDegree_C_mul (by norm_num), natDegree_mul hR0 hW1, natDegree_d1_eq hm]
    have hRHS : (C K1 - 2 * C c2 * d1 W + d1 (2 * u * d2 W + d1 u * d1 W) +
        C ((2 : k)⁻¹) * d5 W).natDegree ≤ max (W.natDegree - 1) (u.natDegree + W.natDegree - 3) := by
      refine natDegree_add_le_of_degree_le ?_ ?_
      · refine natDegree_add_le_of_degree_le ?_ ?_
        · refine natDegree_sub_le_of_degree_le ?_ ?_
          · apply degree_le_of_natDegree_le; simp
          · apply degree_le_of_natDegree_le
            rw [two_mul_C_mul]
            calc (C (2 * c2) * d1 W).natDegree ≤ (d1 W).natDegree := natDegree_C_mul_le _ _
              _ ≤ W.natDegree - 1 := natDegree_d1_le _
              _ ≤ max (W.natDegree - 1) (u.natDegree + W.natDegree - 3) := le_max_left _ _
        · apply degree_le_of_natDegree_le
          exact le_trans (natDegree_u_op_deriv_le u W) (le_max_right _ _)
      · apply degree_le_of_natDegree_le
        calc (C ((2 : k)⁻¹) * d5 W).natDegree ≤ (d5 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ W.natDegree - 5 := natDegree_d5_le W
          _ ≤ W.natDegree - 1 := by omega
          _ ≤ max (W.natDegree - 1) (u.natDegree + W.natDegree - 3) := le_max_left _ _
    rw [hEq] at hLHS
    omega

/-- Case A (`u = 0` or `u.natDegree < 2 * W.natDegree + 2`) is impossible. -/
lemma not_case_A {u W D R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D R c2 K1 K2 K3)
    (hA : u = 0 ∨ u.natDegree < 2 * W.natDegree + 2) : False := by
  have hm := deg_W_ge_one S
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_one_le hm
  have hRle := deg_R_le S
  have kill_u0 : u = 0 → False := by
    intro hu0
    have hRdeg : R.natDegree = 0 := by rw [hu0, natDegree_zero] at hRle; omega
    have hRd1 : d1 R = 0 := by rw [eq_C_of_natDegree_eq_zero hRdeg]; simp [d1]
    have hRd2 : d2 R = 0 := by simp [d2, hRd1]
    have h0 := S.hI0
    rw [I0_in_R S.hDR, hRd1, hRd2, hu0] at h0
    simp only [zero_mul, sub_zero, mul_zero, add_zero, zero_sub] at h0
    have hdeg := congr_arg natDegree h0
    rw [natDegree_neg, natDegree_C_mul (by norm_num), natDegree_pow, natDegree_d1_eq hm,
      natDegree_X_add_C] at hdeg
    omega
  rcases hA with hu0 | hlt
  · exact kill_u0 hu0
  · by_cases hu0 : u = 0
    · exact kill_u0 hu0
    · by_cases htriv : u.natDegree = 0 ∧ W.natDegree = 1
      · have hRdeg : R.natDegree = 0 := by omega
        have hRd1 : d1 R = 0 := by rw [eq_C_of_natDegree_eq_zero hRdeg]; simp [d1]
        have hRd2 : d2 R = 0 := by simp [d2, hRd1]
        have hWd1deg : (d1 W).natDegree = 0 := by rw [natDegree_d1_eq hm]; omega
        have hcu : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero htriv.1
        have h0 := S.hI0
        rw [I0_in_R S.hDR, hRd1, hRd2] at h0
        simp only [zero_mul, sub_zero, mul_zero, zero_sub] at h0
        have hLHSdeg : (-(C ((4 : k)⁻¹) * (d1 W) ^ 3)).natDegree = 0 := by
          rw [natDegree_neg, natDegree_C_mul (by norm_num), natDegree_pow, hWd1deg]; simp
        have hRHS : X + C ((2 : k)⁻¹) * C K1 * u + C K3 =
            X + C ((2 : k)⁻¹ * K1 * u.coeff 0 + K3) := by
          rw [hcu, show C ((2 : k)⁻¹) * C K1 * C (u.coeff 0) = C ((2 : k)⁻¹ * K1 * u.coeff 0) by
            simp [map_mul], add_assoc, ← map_add]
        rw [hRHS] at h0
        have hdeg := congr_arg natDegree h0
        rw [hLHSdeg, natDegree_X_add_C] at hdeg
        omega
      · set N := u.natDegree + 2 * W.natDegree - 2
        have hN_pos : 1 ≤ N := by omega
        have hcoeff := congr_arg (fun p => p.coeff N) S.hI1
        have hCK2 : (C K2 : k[X]).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
        rw [hCK2] at hcoeff
        have h1 : (2 * C c2 * R).natDegree < N := by
          rw [two_mul_C_mul]
          calc (C (2 * c2) * R).natDegree ≤ R.natDegree := natDegree_C_mul_le _ _
            _ ≤ u.natDegree - 2 := hRle
            _ < N := by omega
        have h2 : (C ((2 : k)⁻¹) * (3 * R ^ 2)).natDegree < N := by
          rw [show C ((2 : k)⁻¹) * (3 * R ^ 2) = C ((2 : k)⁻¹ * 3) * R ^ 2 by
            rw [map_mul, map_ofNat, mul_assoc]]
          calc (C ((2 : k)⁻¹ * 3) * R ^ 2).natDegree ≤ (R ^ 2).natDegree := natDegree_C_mul_le _ _
            _ = 2 * R.natDegree := natDegree_pow
            _ ≤ 2 * (u.natDegree - 2) := by omega
            _ < N := by omega
        have h3 : (2 * u * d2 R).natDegree < N := by
          by_cases hR2 : 2 ≤ R.natDegree
          · rw [show (2 : k[X]) * u * d2 R = C (2 : k) * (u * d2 R) by rw [map_ofNat, mul_assoc]]
            calc (C (2 : k) * (u * d2 R)).natDegree ≤ (u * d2 R).natDegree := natDegree_C_mul_le _ _
              _ ≤ u.natDegree + (d2 R).natDegree := natDegree_mul_le
              _ ≤ u.natDegree + (R.natDegree - 2) := by gcongr; exact natDegree_d2_le R
              _ < N := by omega
          · have h0 : d2 R = 0 := by
              have hle : R.natDegree ≤ 1 := by omega
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
              · rw [eq_C_of_natDegree_eq_zero h0]; simp [d2, d1]
              · have h1d : (d1 R).natDegree = 0 := by rw [natDegree_d1_eq (by omega)]; omega
                rw [d2, eq_C_of_natDegree_eq_zero h1d, derivative_C]
            simp [h0]; omega
        have h4 : (d1 u * d1 R).natDegree < N := by
          by_cases hR1 : 1 ≤ R.natDegree
          · calc (d1 u * d1 R).natDegree ≤ (d1 u).natDegree + (d1 R).natDegree := natDegree_mul_le
              _ ≤ (u.natDegree - 1) + (R.natDegree - 1) := by gcongr <;> exact natDegree_d1_le _
              _ < N := by omega
          · have h0 : d1 R = 0 := by rw [eq_C_of_natDegree_eq_zero (by omega)]; simp [d1]
            simp [h0]; omega
        have h5 : (C ((2 : k)⁻¹) * d4 R).natDegree < N := by
          calc (C ((2 : k)⁻¹) * d4 R).natDegree ≤ (d4 R).natDegree := natDegree_C_mul_le _ _
            _ ≤ R.natDegree - 4 := natDegree_d4_le R
            _ < N := by omega
        have h6 : (C ((4 : k)⁻¹) * (5 * d1 W * d3 W)).natDegree < N := by
          by_cases hW3 : 3 ≤ W.natDegree
          · rw [show C ((4 : k)⁻¹) * (5 * d1 W * d3 W) = C ((4 : k)⁻¹ * 5) * (d1 W * d3 W) by
              rw [map_mul, map_ofNat, mul_assoc, mul_assoc]]
            calc (C ((4 : k)⁻¹ * 5) * (d1 W * d3 W)).natDegree
                ≤ (d1 W * d3 W).natDegree := natDegree_C_mul_le _ _
              _ ≤ (d1 W).natDegree + (d3 W).natDegree := natDegree_mul_le
              _ ≤ (W.natDegree - 1) + (W.natDegree - 3) := by
                  gcongr; exact natDegree_d1_le _; exact natDegree_d3_le W
              _ < N := by omega
          · have h0 : d3 W = 0 := by
              have h2le : (d2 W).natDegree = 0 := by have := natDegree_d2_le W; omega
              rw [d3, eq_C_of_natDegree_eq_zero h2le, derivative_C]
            simp [h0]; omega
        have h7 : (C ((8 : k)⁻¹) * (5 * (d2 W) ^ 2)).natDegree < N := by
          by_cases hW2 : 2 ≤ W.natDegree
          · rw [show C ((8 : k)⁻¹) * (5 * (d2 W) ^ 2) = C ((8 : k)⁻¹ * 5) * (d2 W) ^ 2 by
              rw [map_mul, map_ofNat, mul_assoc]]
            calc (C ((8 : k)⁻¹ * 5) * (d2 W) ^ 2).natDegree
                ≤ ((d2 W) ^ 2).natDegree := natDegree_C_mul_le _ _
              _ = 2 * (d2 W).natDegree := natDegree_pow
              _ ≤ 2 * (W.natDegree - 2) := by have := natDegree_d2_le W; omega
              _ < N := by omega
          · have h0 : d2 W = 0 := by
              have h1d : (d1 W).natDegree = 0 := by rw [natDegree_d1_eq hm]; omega
              rw [d2, eq_C_of_natDegree_eq_zero h1d, derivative_C]
            simp [h0]; omega
        simp only [I1_poly, coeff_sub, coeff_add,
          coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt h2,
          coeff_eq_zero_of_natDegree_lt h3, coeff_eq_zero_of_natDegree_lt h4,
          coeff_eq_zero_of_natDegree_lt h5, coeff_eq_zero_of_natDegree_lt h6,
          coeff_eq_zero_of_natDegree_lt h7,
          add_zero, sub_zero, zero_sub, neg_eq_zero] at hcoeff
        have hdom_eq : C ((2 : k)⁻¹) * (3 * u * (d1 W) ^ 2) =
            C ((2 : k)⁻¹ * 3) * (u * (d1 W) ^ 2) := by
          rw [map_mul, map_ofNat, mul_assoc, mul_assoc]
        have hdom_deg : (C ((2 : k)⁻¹) * (3 * u * (d1 W) ^ 2)).natDegree = N := by
          rw [hdom_eq, natDegree_C_mul (by norm_num), natDegree_mul hu0 (pow_ne_zero 2 hW1),
            natDegree_pow, natDegree_d1_eq hm]
          omega
        have hdom_ne : C ((2 : k)⁻¹) * (3 * u * (d1 W) ^ 2) ≠ 0 := by
          rw [hdom_eq]
          exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (mul_ne_zero hu0 (pow_ne_zero 2 hW1))
        rw [← hdom_deg, coeff_natDegree] at hcoeff
        exact leadingCoeff_ne_zero.mpr hdom_ne hcoeff

/-- Expanded form of `I₂` isolating the 3 competing terms. -/
lemma I2_expanded (u W D : k[X]) (c2 : k) :
    I2_poly u W D c2 =
      2 * C c2 * d1 W - C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 W) -
        d1 (2 * u * d2 W + d1 u * d1 W) - C ((2 : k)⁻¹) * d5 W + 3 * D * d1 W := by
  apply eq_of_eight_mul_eq
  simp only [I2_poly, J2_poly, d1, d2, d3, d4, d5,
    derivative_add, derivative_sub, derivative_mul, derivative_C,
    d1_two, d1_three, d1_pow_three,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4]
  ring

/-- Expanded form of `MDI_LHS` isolating the 3 competing terms. -/
lemma MDI_expanded (u W D : k[X]) (c2 : k) :
    MDI_LHS u W D c2 =
      2 * C c2 * d1 D + 3 * D * d1 D - d1 (2 * u * d2 D + d1 u * d1 D) -
        C ((2 : k)⁻¹) * d5 D - C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 D) := by
  apply eq_of_eight_mul_eq
  simp only [MDI_LHS, ED_poly, d1, d2, d3, d4, d5,
    derivative_add, derivative_sub, derivative_mul, derivative_C,
    d1_two, d1_three, d1_pow_two,
    mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul, add_zero, zero_add,
    ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4]
  ring

/-- Main degree-pinning theorem: EVERY valid `(u, W, D, R)` forces `D.natDegree = W.natDegree`. -/
theorem deg_D_eq_deg_W {u W D R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D R c2 K1 K2 K3) :
    D.natDegree = W.natDegree := by
  have hm := deg_W_ge_one S
  have hd := deg_D_ge_one S
  have hW0 : W ≠ 0 := by intro h; simp [h] at hm
  have hD0 : D ≠ 0 := by intro h; simp [h] at hd
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_one_le hm
  have hD1 : d1 D ≠ 0 := d1_ne_zero_of_one_le hd
  have hu0 : u ≠ 0 := fun h => not_case_A S (Or.inl h)
  have ha_ge : 2 * W.natDegree + 2 ≤ u.natDegree := by
    by_contra hlt
    exact not_case_A S (Or.inr (by omega))
  set m := W.natDegree
  set d := D.natDegree
  set a := u.natDegree
  have hU_ne : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu0
  have hW_ne : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0
  have hD_ne : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD0
  -- Step 1: Rule out d > a - 2
  have hd_le_a2 : d ≤ a - 2 := by
    by_contra hgt
    have hgt' : a - 2 < d := by omega
    set N := d + m - 1
    have hcoeff := congr_arg (fun p => p.coeff N) S.hI2
    rw [I2_expanded] at hcoeff
    have hCK1 : (C K1 : k[X]).coeff N = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
    have ht1 : (2 * C c2 * d1 W).natDegree < N := by
      rw [two_mul_C_mul]
      calc (C (2 * c2) * d1 W).natDegree ≤ (d1 W).natDegree := natDegree_C_mul_le _ _
        _ ≤ m - 1 := natDegree_d1_le W
        _ < N := by omega
    have ht2 : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 W)).natDegree < N := by
      rw [inv4_three_mul]
      calc (C (3 / 4 : k) * (W ^ 2 * d1 W)).natDegree ≤ (W ^ 2 * d1 W).natDegree := natDegree_C_mul_le _ _
        _ ≤ (W ^ 2).natDegree + (d1 W).natDegree := natDegree_mul_le
        _ ≤ 2 * m + (m - 1) := by rw [natDegree_pow]; have := natDegree_d1_le W; omega
        _ < N := by omega
    have ht3 : (d1 (2 * u * d2 W + d1 u * d1 W)).natDegree < N := by
      calc (d1 (2 * u * d2 W + d1 u * d1 W)).natDegree ≤ a + m - 3 := natDegree_u_op_deriv_le u W
        _ < N := by omega
    have ht4 : (C ((2 : k)⁻¹) * d5 W).natDegree < N := by
      calc (C ((2 : k)⁻¹) * d5 W).natDegree ≤ (d5 W).natDegree := natDegree_C_mul_le _ _
        _ ≤ m - 5 := natDegree_d5_le W
        _ < N := by omega
    rw [hCK1] at hcoeff
    simp only [coeff_add, coeff_sub,
      coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht2,
      coeff_eq_zero_of_natDegree_lt ht3, coeff_eq_zero_of_natDegree_lt ht4,
      sub_zero, zero_add] at hcoeff
    have hdom_deg : (3 * D * d1 W).natDegree = N := by
      rw [three_mul_mul, natDegree_C_mul (by norm_num), natDegree_mul hD0 hW1, natDegree_d1_eq hm]
      omega
    have hdom_ne : (3 : k[X]) * D * d1 W ≠ 0 := by
      rw [three_mul_mul]
      exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (mul_ne_zero hD0 hW1)
    rw [← hdom_deg, coeff_natDegree] at hcoeff
    exact leadingCoeff_ne_zero.mpr hdom_ne hcoeff
  -- Step 2: Rule out Case B (a > 2m + 2)
  have ha_eq : a = 2 * m + 2 := by
    by_contra hne
    have ha_gt : 2 * m + 2 < a := by omega
    have hd_eq : d = a - 2 := by
      by_contra hdne
      have hd_lt : d < a - 2 := by omega
      set N := a + m - 3
      have hcoeff := congr_arg (fun p => p.coeff N) S.hI2
      rw [I2_expanded] at hcoeff
      have hCK1 : (C K1 : k[X]).coeff N = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
      have ht1 : (2 * C c2 * d1 W).natDegree < N := by
        rw [two_mul_C_mul]
        calc (C (2 * c2) * d1 W).natDegree ≤ (d1 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ m - 1 := natDegree_d1_le W
          _ < N := by omega
      have ht2 : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 W)).natDegree < N := by
        rw [inv4_three_mul]
        calc (C (3 / 4 : k) * (W ^ 2 * d1 W)).natDegree ≤ (W ^ 2 * d1 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ (W ^ 2).natDegree + (d1 W).natDegree := natDegree_mul_le
          _ ≤ 2 * m + (m - 1) := by rw [natDegree_pow]; have := natDegree_d1_le W; omega
          _ < N := by omega
      have ht4 : (C ((2 : k)⁻¹) * d5 W).natDegree < N := by
        calc (C ((2 : k)⁻¹) * d5 W).natDegree ≤ (d5 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ m - 5 := natDegree_d5_le W
          _ < N := by omega
      have ht5 : (3 * D * d1 W).natDegree < N := by
        rw [three_mul_mul]
        calc (C (3 : k) * (D * d1 W)).natDegree ≤ (D * d1 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ d + (d1 W).natDegree := natDegree_mul_le
          _ ≤ d + (m - 1) := by gcongr; exact natDegree_d1_le W
          _ < N := by omega
      rw [hCK1] at hcoeff
      simp only [coeff_add, coeff_sub,
        coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht2,
        coeff_eq_zero_of_natDegree_lt ht4, coeff_eq_zero_of_natDegree_lt ht5,
        zero_sub, sub_zero, add_zero, neg_eq_zero] at hcoeff
      rw [coeff_u_op_deriv_top u W hm (by omega)] at hcoeff
      have hf1 : ((m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf2 : (2 * (m : k) + (a : k) - 2) ≠ 0 := by
        have : (2 * (m : k) + (a : k) - 2) = ((2 * m + a - 2 : ℕ) : k) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      have hf3 : ((a : k) + (m : k) - 2) ≠ 0 := by
        have : ((a : k) + (m : k) - 2) = ((a + m - 2 : ℕ) : k) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]; norm_num
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero hU_ne hW_ne) (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hcoeff
    -- Now d = a - 2 > 2m: compare I₂ and MDI!
    have hEq1 : 3 * D.leadingCoeff = u.leadingCoeff * ((2 * (m : k) + (d : k)) * ((d : k) + (m : k))) := by
      set N1 := a + m - 3
      have hcoeff := congr_arg (fun p => p.coeff N1) S.hI2
      rw [I2_expanded] at hcoeff
      have hCK1 : (C K1 : k[X]).coeff N1 = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
      have ht1 : (2 * C c2 * d1 W).natDegree < N1 := by
        rw [two_mul_C_mul]
        calc (C (2 * c2) * d1 W).natDegree ≤ (d1 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ m - 1 := natDegree_d1_le W
          _ < N1 := by omega
      have ht2 : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 W)).natDegree < N1 := by
        rw [inv4_three_mul]
        calc (C (3 / 4 : k) * (W ^ 2 * d1 W)).natDegree ≤ (W ^ 2 * d1 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ (W ^ 2).natDegree + (d1 W).natDegree := natDegree_mul_le
          _ ≤ 2 * m + (m - 1) := by rw [natDegree_pow]; have := natDegree_d1_le W; omega
          _ < N1 := by omega
      have ht4 : (C ((2 : k)⁻¹) * d5 W).natDegree < N1 := by
        calc (C ((2 : k)⁻¹) * d5 W).natDegree ≤ (d5 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ m - 5 := natDegree_d5_le W
          _ < N1 := by omega
      rw [hCK1] at hcoeff
      simp only [coeff_add, coeff_sub,
        coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht2,
        coeff_eq_zero_of_natDegree_lt ht4, zero_sub, sub_zero] at hcoeff
      rw [coeff_u_op_deriv_top u W hm (by omega)] at hcoeff
      have h3DW : (3 * D * d1 W).coeff N1 = 3 * D.leadingCoeff * (W.leadingCoeff * (m : k)) := by
        have hidx : N1 = d + (d1 W).natDegree := by rw [natDegree_d1_eq hm]; omega
        rw [three_mul_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_d1_eq hm]
        ring
      rw [h3DW] at hcoeff
      have ha_cast : (a : k) = (d : k) + 2 := by
        rw [show a = d + 2 by omega, Nat.cast_add]; norm_num
      rw [ha_cast] at hcoeff
      have hWm_ne : W.leadingCoeff * (m : k) ≠ 0 := mul_ne_zero hW_ne (Nat.cast_ne_zero.mpr (by omega))
      apply mul_right_cancel₀ hWm_ne
      linear_combination hcoeff
    have hEq2 : 3 * D.leadingCoeff = u.leadingCoeff * (6 * (d : k) ^ 2) := by
      set N2 := a + d - 3
      have hcoeff := congr_arg (fun p => p.coeff N2) S.hMDI
      rw [MDI_expanded] at hcoeff
      have hRHS : (C ((2 : k)⁻¹) * C K1 * W).natDegree < N2 := by
        rw [inv2_C_mul]
        calc (C ((2 : k)⁻¹ * K1) * W).natDegree ≤ m := natDegree_C_mul_le _ _
          _ < N2 := by omega
      have ht1 : (2 * C c2 * d1 D).natDegree < N2 := by
        rw [two_mul_C_mul]
        calc (C (2 * c2) * d1 D).natDegree ≤ (d1 D).natDegree := natDegree_C_mul_le _ _
          _ ≤ d - 1 := natDegree_d1_le D
          _ < N2 := by omega
      have ht4 : (C ((2 : k)⁻¹) * d5 D).natDegree < N2 := by
        calc (C ((2 : k)⁻¹) * d5 D).natDegree ≤ (d5 D).natDegree := natDegree_C_mul_le _ _
          _ ≤ d - 5 := natDegree_d5_le D
          _ < N2 := by omega
      have ht5 : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 D)).natDegree < N2 := by
        rw [inv4_three_mul]
        calc (C (3 / 4 : k) * (W ^ 2 * d1 D)).natDegree ≤ (W ^ 2 * d1 D).natDegree := natDegree_C_mul_le _ _
          _ ≤ (W ^ 2).natDegree + (d1 D).natDegree := natDegree_mul_le
          _ ≤ 2 * m + (d - 1) := by rw [natDegree_pow]; have := natDegree_d1_le D; omega
          _ < N2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hRHS] at hcoeff
      simp only [coeff_add, coeff_sub,
        coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht4,
        coeff_eq_zero_of_natDegree_lt ht5, zero_add, sub_zero] at hcoeff
      rw [coeff_u_op_deriv_top u D hd (by omega)] at hcoeff
      have h3DD : (3 * D * d1 D).coeff N2 = 3 * D.leadingCoeff * (D.leadingCoeff * (d : k)) := by
        have hidx : N2 = d + (d1 D).natDegree := by rw [natDegree_d1_eq hd]; omega
        rw [three_mul_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_d1_eq hd]
        ring
      rw [h3DD] at hcoeff
      have ha_cast : (a : k) = (d : k) + 2 := by
        rw [show a = d + 2 by omega, Nat.cast_add]; norm_num
      rw [ha_cast] at hcoeff
      have hDd_ne : D.leadingCoeff * (d : k) ≠ 0 := mul_ne_zero hD_ne (Nat.cast_ne_zero.mpr (by omega))
      apply mul_right_cancel₀ hDd_ne
      linear_combination hcoeff
    have hdiff : u.leadingCoeff * (((d : k) - (m : k)) * (5 * (d : k) + 2 * (m : k))) = 0 := by
      linear_combination hEq2.symm - hEq1.symm
    have hdm_ne : ((d : k) - (m : k)) ≠ 0 := by
      rw [← Nat.cast_sub (by omega : m ≤ d)]; exact Nat.cast_ne_zero.mpr (by omega)
    have h5d_ne : (5 * (d : k) + 2 * (m : k)) ≠ 0 := by
      rw [show (5 * (d : k) + 2 * (m : k)) = ((5 * d + 2 * m : ℕ) : k) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hU_ne (mul_ne_zero hdm_ne h5d_ne) hdiff
  -- Step 3: Rule out Case D (d = 2m)
  have hd_lt_2m : d < 2 * m := by
    by_contra hge
    have hd_eq : d = 2 * m := by omega
    have hEq1 : 3 * D.leadingCoeff =
        (3 / 4 : k) * W.leadingCoeff ^ 2 + 12 * (m : k) ^ 2 * u.leadingCoeff := by
      set N1 := 3 * m - 1
      have hcoeff := congr_arg (fun p => p.coeff N1) S.hI2
      rw [I2_expanded] at hcoeff
      have hCK1 : (C K1 : k[X]).coeff N1 = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
      have ht1 : (2 * C c2 * d1 W).natDegree < N1 := by
        rw [two_mul_C_mul]
        calc (C (2 * c2) * d1 W).natDegree ≤ (d1 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ m - 1 := natDegree_d1_le W
          _ < N1 := by omega
      have ht4 : (C ((2 : k)⁻¹) * d5 W).natDegree < N1 := by
        calc (C ((2 : k)⁻¹) * d5 W).natDegree ≤ (d5 W).natDegree := natDegree_C_mul_le _ _
          _ ≤ m - 5 := natDegree_d5_le W
          _ < N1 := by omega
      rw [hCK1] at hcoeff
      simp only [coeff_add, coeff_sub,
        coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht4,
        zero_sub, sub_zero] at hcoeff
      have hN1_u : N1 = a + m - 3 := by omega
      have hu_c : (d1 (2 * u * d2 W + d1 u * d1 W)).coeff N1 =
          u.leadingCoeff * W.leadingCoeff * ((m : k) * (2 * (m : k) + (a : k) - 2) * ((a : k) + (m : k) - 2)) := by
        rw [hN1_u]; exact coeff_u_op_deriv_top u W hm (by omega)
      have hW3_c : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 W)).coeff N1 =
          (3 / 4 : k) * W.leadingCoeff ^ 2 * (W.leadingCoeff * (m : k)) := by
        have hidx : N1 = (W ^ 2).natDegree + (d1 W).natDegree := by
          rw [natDegree_pow, natDegree_d1_eq hm]; omega
        rw [inv4_three_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_pow, leadingCoeff_d1_eq hm]
        ring
      have h3DW : (3 * D * d1 W).coeff N1 = 3 * D.leadingCoeff * (W.leadingCoeff * (m : k)) := by
        have hidx : N1 = d + (d1 W).natDegree := by rw [natDegree_d1_eq hm]; omega
        rw [three_mul_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_d1_eq hm]
        ring
      rw [hu_c, hW3_c, h3DW] at hcoeff
      have ha_cast : (a : k) = 2 * (m : k) + 2 := by rw [ha_eq]; push_cast; ring
      rw [ha_cast] at hcoeff
      have hWm_ne : W.leadingCoeff * (m : k) ≠ 0 := mul_ne_zero hW_ne (Nat.cast_ne_zero.mpr (by omega))
      apply mul_right_cancel₀ hWm_ne
      linear_combination hcoeff
    have hEq2 : 3 * D.leadingCoeff =
        (3 / 4 : k) * W.leadingCoeff ^ 2 + 24 * (m : k) ^ 2 * u.leadingCoeff := by
      set N2 := 4 * m - 1
      have hcoeff := congr_arg (fun p => p.coeff N2) S.hMDI
      rw [MDI_expanded] at hcoeff
      have hRHS : (C ((2 : k)⁻¹) * C K1 * W).natDegree < N2 := by
        rw [inv2_C_mul]
        calc (C ((2 : k)⁻¹ * K1) * W).natDegree ≤ m := natDegree_C_mul_le _ _
          _ < N2 := by omega
      have ht1 : (2 * C c2 * d1 D).natDegree < N2 := by
        rw [two_mul_C_mul]
        calc (C (2 * c2) * d1 D).natDegree ≤ (d1 D).natDegree := natDegree_C_mul_le _ _
          _ ≤ d - 1 := natDegree_d1_le D
          _ < N2 := by omega
      have ht4 : (C ((2 : k)⁻¹) * d5 D).natDegree < N2 := by
        calc (C ((2 : k)⁻¹) * d5 D).natDegree ≤ (d5 D).natDegree := natDegree_C_mul_le _ _
          _ ≤ d - 5 := natDegree_d5_le D
          _ < N2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hRHS] at hcoeff
      simp only [coeff_add, coeff_sub,
        coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht4,
        zero_add, sub_zero] at hcoeff
      have hN2_u : N2 = a + d - 3 := by omega
      have hu_c : (d1 (2 * u * d2 D + d1 u * d1 D)).coeff N2 =
          u.leadingCoeff * D.leadingCoeff * ((d : k) * (2 * (d : k) + (a : k) - 2) * ((a : k) + (d : k) - 2)) := by
        rw [hN2_u]; exact coeff_u_op_deriv_top u D hd (by omega)
      have hW2D_c : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 D)).coeff N2 =
          (3 / 4 : k) * W.leadingCoeff ^ 2 * (D.leadingCoeff * (d : k)) := by
        have hidx : N2 = (W ^ 2).natDegree + (d1 D).natDegree := by
          rw [natDegree_pow, natDegree_d1_eq hd]; omega
        rw [inv4_three_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_pow, leadingCoeff_d1_eq hd]
        ring
      have h3DD : (3 * D * d1 D).coeff N2 = 3 * D.leadingCoeff * (D.leadingCoeff * (d : k)) := by
        have hidx : N2 = d + (d1 D).natDegree := by rw [natDegree_d1_eq hd]; omega
        rw [three_mul_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_d1_eq hd]
        ring
      rw [hu_c, hW2D_c, h3DD] at hcoeff
      have ha_cast : (a : k) = 2 * (m : k) + 2 := by rw [ha_eq]; push_cast; ring
      have hd_cast : (d : k) = 2 * (m : k) := by rw [hd_eq]; push_cast; ring
      rw [ha_cast, hd_cast] at hcoeff
      have hDd_ne : D.leadingCoeff * (2 * (m : k)) ≠ 0 := by
        rw [← hd_cast]; exact mul_ne_zero hD_ne (Nat.cast_ne_zero.mpr (by omega))
      apply mul_right_cancel₀ hDd_ne
      linear_combination hcoeff
    have h12 : (12 : k) * (m : k) ^ 2 * u.leadingCoeff = 0 := by
      linear_combination hEq2.symm - hEq1.symm
    have hne12 : (12 : k) * (m : k) ^ 2 * u.leadingCoeff ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))) hU_ne
    exact hne12 h12
  -- Step 4: Unique surviving regime (Case C): a = 2m + 2, 1 ≤ d < 2m!
  have hW_sq : W.leadingCoeff ^ 2 = -16 * (m : k) ^ 2 * u.leadingCoeff := by
    set N1 := 3 * m - 1
    have hcoeff := congr_arg (fun p => p.coeff N1) S.hI2
    rw [I2_expanded] at hcoeff
    have hCK1 : (C K1 : k[X]).coeff N1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
    have ht1 : (2 * C c2 * d1 W).natDegree < N1 := by
      rw [two_mul_C_mul]
      calc (C (2 * c2) * d1 W).natDegree ≤ (d1 W).natDegree := natDegree_C_mul_le _ _
        _ ≤ m - 1 := natDegree_d1_le W
        _ < N1 := by omega
    have ht4 : (C ((2 : k)⁻¹) * d5 W).natDegree < N1 := by
      calc (C ((2 : k)⁻¹) * d5 W).natDegree ≤ (d5 W).natDegree := natDegree_C_mul_le _ _
        _ ≤ m - 5 := natDegree_d5_le W
        _ < N1 := by omega
    have ht5 : (3 * D * d1 W).natDegree < N1 := by
      rw [three_mul_mul]
      calc (C (3 : k) * (D * d1 W)).natDegree ≤ (D * d1 W).natDegree := natDegree_C_mul_le _ _
        _ ≤ d + (d1 W).natDegree := natDegree_mul_le
        _ ≤ d + (m - 1) := by gcongr; exact natDegree_d1_le W
        _ < N1 := by omega
    rw [hCK1] at hcoeff
    simp only [coeff_add, coeff_sub,
      coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht4,
      coeff_eq_zero_of_natDegree_lt ht5, zero_sub, sub_zero, add_zero] at hcoeff
    have hN1_u : N1 = a + m - 3 := by omega
    have hu_c : (d1 (2 * u * d2 W + d1 u * d1 W)).coeff N1 =
        u.leadingCoeff * W.leadingCoeff * ((m : k) * (2 * (m : k) + (a : k) - 2) * ((a : k) + (m : k) - 2)) := by
      rw [hN1_u]; exact coeff_u_op_deriv_top u W hm (by omega)
    have hW3_c : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 W)).coeff N1 =
        (3 / 4 : k) * W.leadingCoeff ^ 2 * (W.leadingCoeff * (m : k)) := by
      have hidx : N1 = (W ^ 2).natDegree + (d1 W).natDegree := by
        rw [natDegree_pow, natDegree_d1_eq hm]; omega
      rw [inv4_three_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_pow, leadingCoeff_d1_eq hm]
      ring
    rw [hu_c, hW3_c] at hcoeff
    have ha_cast : (a : k) = 2 * (m : k) + 2 := by rw [ha_eq]; push_cast; ring
    rw [ha_cast] at hcoeff
    have hWm_ne : (3 / 4 : k) * (W.leadingCoeff * (m : k)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero hW_ne (Nat.cast_ne_zero.mpr (by omega)))
    apply mul_left_cancel₀ hWm_ne
    linear_combination -hcoeff
  -- Step 5: Indicial quadratic in MDI at N₂ = 2m + d - 1:
  --   -2 * d * U * D₀ * (d - m) * (d + 4m) = 0  ==>  d = m!
  set N2 := 2 * m + d - 1
  have hcoeff := congr_arg (fun p => p.coeff N2) S.hMDI
  rw [MDI_expanded] at hcoeff
  have hRHS : (C ((2 : k)⁻¹) * C K1 * W).natDegree < N2 := by
    rw [inv2_C_mul]
    calc (C ((2 : k)⁻¹ * K1) * W).natDegree ≤ m := natDegree_C_mul_le _ _
      _ < N2 := by omega
  have ht1 : (2 * C c2 * d1 D).natDegree < N2 := by
    rw [two_mul_C_mul]
    calc (C (2 * c2) * d1 D).natDegree ≤ (d1 D).natDegree := natDegree_C_mul_le _ _
      _ ≤ d - 1 := natDegree_d1_le D
      _ < N2 := by omega
  have ht2 : (3 * D * d1 D).natDegree < N2 := by
    rw [three_mul_mul]
    calc (C (3 : k) * (D * d1 D)).natDegree ≤ (D * d1 D).natDegree := natDegree_C_mul_le _ _
      _ ≤ d + (d1 D).natDegree := natDegree_mul_le
      _ ≤ d + (d - 1) := by gcongr; exact natDegree_d1_le D
      _ < N2 := by omega
  have ht4 : (C ((2 : k)⁻¹) * d5 D).natDegree < N2 := by
    calc (C ((2 : k)⁻¹) * d5 D).natDegree ≤ (d5 D).natDegree := natDegree_C_mul_le _ _
      _ ≤ d - 5 := natDegree_d5_le D
      _ < N2 := by omega
  rw [coeff_eq_zero_of_natDegree_lt hRHS] at hcoeff
  simp only [coeff_add, coeff_sub,
    coeff_eq_zero_of_natDegree_lt ht1, coeff_eq_zero_of_natDegree_lt ht2,
    coeff_eq_zero_of_natDegree_lt ht4, zero_add, zero_sub, sub_zero] at hcoeff
  have hN2_u : N2 = a + d - 3 := by omega
  have hu_c : (d1 (2 * u * d2 D + d1 u * d1 D)).coeff N2 =
      u.leadingCoeff * D.leadingCoeff * ((d : k) * (2 * (d : k) + (a : k) - 2) * ((a : k) + (d : k) - 2)) := by
    rw [hN2_u]; exact coeff_u_op_deriv_top u D hd (by omega)
  have hW2D_c : (C ((4 : k)⁻¹) * (3 * W ^ 2 * d1 D)).coeff N2 =
      (3 / 4 : k) * W.leadingCoeff ^ 2 * (D.leadingCoeff * (d : k)) := by
    have hidx : N2 = (W ^ 2).natDegree + (d1 D).natDegree := by
      rw [natDegree_pow, natDegree_d1_eq hd]; omega
    rw [inv4_three_mul, coeff_C_mul, hidx, coeff_mul_add_eq, leadingCoeff_pow, leadingCoeff_d1_eq hd]
    ring
  rw [hu_c, hW2D_c, hW_sq] at hcoeff
  have ha_cast : (a : k) = 2 * (m : k) + 2 := by rw [ha_eq]; push_cast; ring
  rw [ha_cast] at hcoeff
  have hind : (-2 : k) * (d : k) * u.leadingCoeff * D.leadingCoeff *
      ((d : k) - (m : k)) * ((d : k) + 4 * (m : k)) = 0 := by
    linear_combination hcoeff
  have hpref_ne : (-2 : k) * (d : k) * u.leadingCoeff * D.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))) hU_ne) hD_ne
  have h4m_ne : ((d : k) + 4 * (m : k)) ≠ 0 := by
    rw [show ((d : k) + 4 * (m : k)) = ((d + 4 * m : ℕ) : k) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdm : (d : k) - (m : k) = 0 := by
    have h1 := (mul_eq_zero.mp hind).resolve_right h4m_ne
    exact (mul_eq_zero.mp h1).resolve_left hpref_ne
  exact Nat.cast_injective (sub_eq_zero.mp hdm)

/-- **MAIN THEOREM (Monic Non-Coprime (4, 6) Case II Closure in A₁(k))**:
    Over any field `k` of characteristic 0, there exist NO polynomials `u, w, V ∈ k[X]` and
    scalar `c₂ ∈ k` such that `P = (∂² + u)² + w ∂ + V` and `Q = (P^{3/2})_+ + c₂ (P^{1/2})_+`
    satisfy `[Q, P] = 1` in the Weyl algebra `A₁(k)`. -/
theorem no_monic_4_6_case2 (u w V : k[X]) (c2 : k)
    (h2 : pdoComm (Q_46 u w V c2) (P_46 u w V) 6 4 2 = 0)
    (h1 : pdoComm (Q_46 u w V c2) (P_46 u w V) 6 4 1 = 0)
    (h0 : pdoComm (Q_46 u w V c2) (P_46 u w V) 6 4 0 = 1) :
    False := by
  obtain ⟨W0, hW0⟩ := exists_antideriv w
  have build_sys : ∀ α : k, ∃ K1 K2 K3 : k,
      Case2System u (W0 + C α)
        (V + C ((4 : k)⁻¹) * (W0 + C α) ^ 2 - C ((2 : k)⁻¹) * d2 (W0 + C α))
        (V - C ((2 : k)⁻¹) * d2 (W0 + C α)) c2 K1 K2 K3 := by
    intro α
    set W := W0 + C α
    have hWd : d1 W = w := by simp [W, d1, hW0]
    set R := V - C ((2 : k)⁻¹) * d2 W
    set D := V + C ((4 : k)⁻¹) * W ^ 2 - C ((2 : k)⁻¹) * d2 W
    have hDR : D = C ((4 : k)⁻¹) * W ^ 2 + R := by simp only [D, R]; ring
    have hV : D - C ((4 : k)⁻¹) * W ^ 2 + C ((2 : k)⁻¹) * d2 W = V := by
      simp only [D]; ring
    have hI2_d : d1 (I2_poly u W D c2) = 0 := by
      rw [← comm_Q_P_2_eq u W D c2, hWd, hV, h2]
    obtain ⟨K1, hK1⟩ := eq_C_of_d1_eq_zero hI2_d
    have hMDI : MDI_LHS u W D c2 = C ((2 : k)⁻¹) * C K1 * W := by
      have hc1 := comm_Q_P_1_red_eq u W D c2
      dsimp only at hc1
      rw [hWd, hV, h1, h2, hK1] at hc1
      simp only [d1, d2, derivative_zero, derivative_C, mul_zero, sub_zero, add_zero] at hc1
      linear_combination -hc1
    have hI1_d : d1 (I1_poly u W R c2) = 0 := by
      rw [d1_I1_eq u W R c2, ← hDR, hMDI, hK1]; ring
    obtain ⟨K2, hK2⟩ := eq_C_of_d1_eq_zero hI1_d
    have hI0_d : d1 (I0_poly W D - X - C ((2 : k)⁻¹) * C K1 * u) = 0 := by
      have hc0 := comm_Q_P_0_red_eq u W D c2
      dsimp only at hc0
      rw [hWd, hV, h0, h1, h2, hK1] at hc0
      simp only [d1, d2, derivative_zero, mul_zero, sub_zero, add_zero,
        derivative_sub, derivative_X, derivative_mul, derivative_C, zero_mul] at hc0 ⊢
      linear_combination -hc0
    obtain ⟨K3, hK3⟩ := eq_C_of_d1_eq_zero hI0_d
    have hI0 : I0_poly W D = X + C ((2 : k)⁻¹) * C K1 * u + C K3 := by
      linear_combination hK3
    exact ⟨K1, K2, K3, ⟨hDR, hK1, hMDI, hK2, hI0⟩⟩
  obtain ⟨K1, K2, K3, S0⟩ := build_sys 0
  simp only [map_zero, add_zero] at S0
  set D0 := V + C ((4 : k)⁻¹) * W0 ^ 2 - C ((2 : k)⁻¹) * d2 W0
  have hm : 1 ≤ W0.natDegree := deg_W_ge_one S0
  have hD0_deg : D0.natDegree = W0.natDegree := deg_D_eq_deg_W S0
  have hW0_ne : W0 ≠ 0 := by intro h; simp [h] at hm
  have hW0_lc : W0.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0_ne
  set α : k := -2 * D0.leadingCoeff / W0.leadingCoeff
  obtain ⟨K1', K2', K3', S1⟩ := build_sys α
  set W1 := W0 + C α
  set D1 := V + C ((4 : k)⁻¹) * W1 ^ 2 - C ((2 : k)⁻¹) * d2 W1
  have hW1_deg : W1.natDegree = W0.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega)]
  have hD1_eq : D1 = D0 + C ((2 : k)⁻¹ * α) * W0 + C ((4 : k)⁻¹ * α ^ 2) := by
    have hd2_eq : d2 W1 = d2 W0 := by simp [W1, d2, d1]
    simp only [D1, D0, W1, hd2_eq]
    apply eq_of_eight_mul_eq
    simp only [map_mul, map_pow, mul_add, add_mul, mul_sub, sub_mul,
      ← mul_assoc, eight_mul_C_inv2, eight_mul_C_inv4]
    ring
  have hD1_lt : D1.natDegree < W0.natDegree := by
    have hle : D1.natDegree ≤ W0.natDegree := by
      rw [hD1_eq]
      have h1 : (D0 + C ((2 : k)⁻¹ * α) * W0).natDegree ≤ W0.natDegree :=
        le_trans (natDegree_add_le _ _) (max_le (by omega) (natDegree_C_mul_le _ _))
      exact le_trans (natDegree_add_le _ _) (max_le h1 (by simp))
    have hcoeff0 : D1.coeff W0.natDegree = 0 := by
      rw [hD1_eq, coeff_add, coeff_add, coeff_C_mul,
        show (C ((4 : k)⁻¹ * α ^ 2) : k[X]).coeff W0.natDegree = 0 from
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega),
        add_zero, ← hD0_deg, coeff_natDegree, hD0_deg, coeff_natDegree]
      simp only [α]
      field_simp [hW0_lc]
      ring
    by_contra hge
    have heq : D1.natDegree = W0.natDegree := by omega
    rw [← heq, coeff_natDegree] at hcoeff0
    have hD1_ne : D1 ≠ 0 := by intro h; simp [h] at heq; omega
    exact leadingCoeff_ne_zero.mpr hD1_ne hcoeff0
  have hD1_deg := deg_D_eq_deg_W S1
  omega

end DegreeBalance

end Monic46Case2

#print axioms Monic46Case2.no_monic_4_6_case2
