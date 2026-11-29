import Mathlib

/-!
# Wave 8: Elementary Polynomial-Ring Closure of Monic Non-Coprime (4, 6) Case II in A₁(k)

Unconditional, self-contained formalization in Lean 4.36.0 (zero `sorry`, zero warnings,
standard axioms only) of the non-existence of monic non-coprime `(4, 6)` Case II Dixmier
pairs `[Q, P] = 1` in the first Weyl algebra `A₁(k) = k[x][∂_x]` over any field `k` of
characteristic 0:

  P = (∂² + u)² + w ∂ + V,
  Q = (P^{3/2})_+ + c₂ (P^{1/2})_+.

To eliminate all rational denominators in the Weyl-algebra commutator, we work with
`Q8_46 := 8 · Q`, whose coefficients are integer polynomials in `(u, w, V, c₂)` and their
derivatives, and prove directly from the explicit Weyl-algebra commutator `pdoComm` that
`[Q8_46, P_46] = 8` (and hence `[Q_46, P_46] = 1`) has no solution `u, w, V ∈ k[X]`, `c₂ ∈ k`.
-/

open Polynomial

noncomputable section

namespace Monic46Case2

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [CharZero k]

/-! ## Section 1: Derivative Shorthands, Numeral Constants & Basic Lemmas -/

def d1 (p : k[X]) : k[X] := derivative p
def d2 (p : k[X]) : k[X] := d1 (d1 p)
def d3 (p : k[X]) : k[X] := d1 (d2 p)
def d4 (p : k[X]) : k[X] := d1 (d3 p)
def d5 (p : k[X]) : k[X] := d1 (d4 p)

def dN : ℕ → k[X] → k[X]
  | 0, p => p
  | n + 1, p => d1 (dN n p)

lemma C_2 : C (2 : k) = 2 := map_ofNat C 2
lemma C_3 : C (3 : k) = 3 := map_ofNat C 3
lemma C_4 : C (4 : k) = 4 := map_ofNat C 4
lemma C_5 : C (5 : k) = 5 := map_ofNat C 5
lemma C_6 : C (6 : k) = 6 := map_ofNat C 6
lemma C_8 : C (8 : k) = 8 := map_ofNat C 8
lemma C_10 : C (10 : k) = 10 := map_ofNat C 10
lemma C_12 : C (12 : k) = 12 := map_ofNat C 12
lemma C_15 : C (15 : k) = 15 := map_ofNat C 15
lemma C_16 : C (16 : k) = 16 := map_ofNat C 16
lemma C_18 : C (18 : k) = 18 := map_ofNat C 18
lemma C_24 : C (24 : k) = 24 := map_ofNat C 24
lemma C_32 : C (32 : k) = 32 := map_ofNat C 32
lemma C_48 : C (48 : k) = 48 := map_ofNat C 48
lemma C_56 : C (56 : k) = 56 := map_ofNat C 56

lemma d1_zero : d1 (0 : k[X]) = 0 := derivative_zero
lemma d1_one : d1 (1 : k[X]) = 0 := derivative_one
lemma d1_C (c : k) : d1 (C c) = 0 := derivative_C
lemma d1_X : d1 (X : k[X]) = 1 := derivative_X
lemma d1_add (p q : k[X]) : d1 (p + q) = d1 p + d1 q := derivative_add
lemma d1_sub (p q : k[X]) : d1 (p - q) = d1 p - d1 q := derivative_sub
lemma d1_neg (p : k[X]) : d1 (-p) = -d1 p := derivative_neg p
lemma d1_mul (p q : k[X]) : d1 (p * q) = d1 p * q + p * d1 q := derivative_mul
lemma d1_pow (p : k[X]) (n : ℕ) : d1 (p ^ n) = (n : k[X]) * p ^ (n - 1) * d1 p := by
  simp [d1, derivative_pow]
lemma d1_sq (p : k[X]) : d1 (p ^ 2) = 2 * p * d1 p := by rw [d1_pow]; norm_num
lemma d1_cube (p : k[X]) : d1 (p ^ 3) = 3 * p ^ 2 * d1 p := by rw [d1_pow]; norm_num

lemma d1_2 : d1 (2 : k[X]) = 0 := by rw [← C_2]; exact derivative_C
lemma d1_3 : d1 (3 : k[X]) = 0 := by rw [← C_3]; exact derivative_C
lemma d1_4 : d1 (4 : k[X]) = 0 := by rw [← C_4]; exact derivative_C
lemma d1_5 : d1 (5 : k[X]) = 0 := by rw [← C_5]; exact derivative_C
lemma d1_6 : d1 (6 : k[X]) = 0 := by rw [← C_6]; exact derivative_C
lemma d1_8 : d1 (8 : k[X]) = 0 := by rw [← C_8]; exact derivative_C
lemma d1_10 : d1 (10 : k[X]) = 0 := by rw [← C_10]; exact derivative_C
lemma d1_12 : d1 (12 : k[X]) = 0 := by rw [← C_12]; exact derivative_C
lemma d1_15 : d1 (15 : k[X]) = 0 := by rw [← C_15]; exact derivative_C
lemma d1_16 : d1 (16 : k[X]) = 0 := by rw [← C_16]; exact derivative_C
lemma d1_18 : d1 (18 : k[X]) = 0 := by rw [← C_18]; exact derivative_C
lemma d1_24 : d1 (24 : k[X]) = 0 := by rw [← C_24]; exact derivative_C
lemma d1_32 : d1 (32 : k[X]) = 0 := by rw [← C_32]; exact derivative_C
lemma d1_48 : d1 (48 : k[X]) = 0 := by rw [← C_48]; exact derivative_C
lemma d1_56 : d1 (56 : k[X]) = 0 := by rw [← C_56]; exact derivative_C

lemma d1_add_C (p : k[X]) (c : k) : d1 (p + C c) = d1 p := by
  rw [d1_add, d1_C, add_zero]

lemma d2_add_C (p : k[X]) (c : k) : d2 (p + C c) = d2 p := by
  simp [d2, d1_add_C]

lemma d3_add_C (p : k[X]) (c : k) : d3 (p + C c) = d3 p := by
  simp [d3, d2_add_C]

lemma d4_add_C (p : k[X]) (c : k) : d4 (p + C c) = d4 p := by
  simp [d4, d3_add_C]

lemma d5_add_C (p : k[X]) (c : k) : d5 (p + C c) = d5 p := by
  simp [d5, d4_add_C]

/-! ## Section 2: Antiderivatives, Degree, and Leading Coefficient Lemmas -/

lemma ne_zero_of_natDegree_pos {p : k[X]} (hp : 1 ≤ p.natDegree) : p ≠ 0 := by
  intro h; rw [h, natDegree_zero] at hp; omega

lemma exists_antideriv (p : k[X]) : ∃ P : k[X], d1 P = p := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i / ((i + 1 : ℕ) : k)) * X ^ (i + 1), ?_⟩
  rw [d1, map_sum]
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      derivative (C (p.coeff i / ((i + 1 : ℕ) : k)) * X ^ (i + 1)) = C (p.coeff i) * X ^ i := by
    intro i _
    have hne : ((i + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [derivative_C_mul, derivative_X_pow]
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hne, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterm]
  exact (as_sum_range_C_mul_X_pow p).symm

lemma natDegree_d1_le (p : k[X]) : (d1 p).natDegree ≤ p.natDegree - 1 :=
  natDegree_derivative_le p

lemma natDegree_d2_le (p : k[X]) : (d2 p).natDegree ≤ p.natDegree - 2 := by
  have h1 := natDegree_d1_le (d1 p)
  have h2 := natDegree_d1_le p
  change (d1 (d1 p)).natDegree ≤ p.natDegree - 2
  omega

lemma natDegree_d3_le (p : k[X]) : (d3 p).natDegree ≤ p.natDegree - 3 := by
  have h1 := natDegree_d1_le (d2 p)
  have h2 := natDegree_d2_le p
  change (d1 (d2 p)).natDegree ≤ p.natDegree - 3
  omega

lemma natDegree_d4_le (p : k[X]) : (d4 p).natDegree ≤ p.natDegree - 4 := by
  have h1 := natDegree_d1_le (d3 p)
  have h2 := natDegree_d3_le p
  change (d1 (d3 p)).natDegree ≤ p.natDegree - 4
  omega

lemma natDegree_d5_le (p : k[X]) : (d5 p).natDegree ≤ p.natDegree - 5 := by
  have h1 := natDegree_d1_le (d4 p)
  have h2 := natDegree_d4_le p
  change (d1 (d4 p)).natDegree ≤ p.natDegree - 5
  omega

lemma coeff_d1_top (p : k[X]) (hp : 1 ≤ p.natDegree) :
    (d1 p).coeff (p.natDegree - 1) = (p.natDegree : k) * p.leadingCoeff := by
  rw [d1, coeff_derivative, Nat.sub_add_cancel hp, leadingCoeff]
  rw [Nat.cast_sub hp, Nat.cast_one]
  ring

lemma d1_ne_zero_of_natDegree_pos {p : k[X]} (hp : 1 ≤ p.natDegree) : d1 p ≠ 0 := by
  intro h
  have hc := coeff_d1_top p hp
  rw [h, coeff_zero] at hc
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_pos hp
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hn0 : (p.natDegree : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hn0 hlc hc.symm

lemma natDegree_d1_eq {p : k[X]} (hp : 1 ≤ p.natDegree) :
    (d1 p).natDegree = p.natDegree - 1 := by
  apply le_antisymm (natDegree_d1_le p)
  apply le_natDegree_of_ne_zero
  rw [coeff_d1_top p hp]
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_pos hp
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hp0)

lemma leadingCoeff_d1_eq {p : k[X]} (hp : 1 ≤ p.natDegree) :
    (d1 p).leadingCoeff = (p.natDegree : k) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_d1_eq hp, coeff_d1_top p hp]

lemma natDegree_d2_eq {p : k[X]} (hp : 2 ≤ p.natDegree) :
    (d2 p).natDegree = p.natDegree - 2 := by
  have h1 : (d1 p).natDegree = p.natDegree - 1 := natDegree_d1_eq (by omega)
  have h2 : 1 ≤ (d1 p).natDegree := by omega
  change (d1 (d1 p)).natDegree = p.natDegree - 2
  rw [natDegree_d1_eq h2, h1]
  omega

lemma leadingCoeff_d2_eq {p : k[X]} (hp : 2 ≤ p.natDegree) :
    (d2 p).leadingCoeff = ((p.natDegree - 1 : ℕ) : k) * (p.natDegree : k) * p.leadingCoeff := by
  have h1 : (d1 p).natDegree = p.natDegree - 1 := natDegree_d1_eq (by omega)
  have h2 : 1 ≤ (d1 p).natDegree := by omega
  change (d1 (d1 p)).leadingCoeff = _
  rw [leadingCoeff_d1_eq h2, h1, leadingCoeff_d1_eq (by omega)]
  ring

lemma eq_C_of_d1_eq_zero {p : k[X]} (h : d1 p = 0) : ∃ c : k, p = C c := by
  have hdeg : p.natDegree = 0 := by
    by_contra hne
    exact d1_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hne) h
  exact ⟨p.coeff 0, eq_C_of_natDegree_eq_zero hdeg⟩

lemma d1_eq_zero_of_natDegree_eq_zero (p : k[X]) (hp : p.natDegree = 0) : d1 p = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp, d1_C]

lemma d2_eq_zero_of_natDegree_le_one (p : k[X]) (hp : p.natDegree ≤ 1) : d2 p = 0 := by
  apply d1_eq_zero_of_natDegree_eq_zero
  have := natDegree_d1_le p
  omega

lemma d3_eq_zero_of_natDegree_le_two (p : k[X]) (hp : p.natDegree ≤ 2) : d3 p = 0 := by
  apply d1_eq_zero_of_natDegree_eq_zero
  have := natDegree_d2_le p
  omega

lemma d4_eq_zero_of_natDegree_le_three (p : k[X]) (hp : p.natDegree ≤ 3) : d4 p = 0 := by
  apply d1_eq_zero_of_natDegree_eq_zero
  have := natDegree_d3_le p
  omega

lemma d5_eq_zero_of_natDegree_le_four (p : k[X]) (hp : p.natDegree ≤ 4) : d5 p = 0 := by
  apply d1_eq_zero_of_natDegree_eq_zero
  have := natDegree_d4_le p
  omega

lemma natDegree_add_le_of_le {p q : k[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n :=
  (natDegree_add_le p q).trans (max_le hp hq)

lemma natDegree_sub_le_of_le {p q : k[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n :=
  (natDegree_sub_le p q).trans (max_le hp hq)

lemma natDegree_mul_le_of_le {p q : k[X]} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add hp hq)

lemma natDegree_2_mul_le (p : k[X]) : (2 * p).natDegree ≤ p.natDegree := by
  rw [← C_2]; exact natDegree_C_mul_le _ _

lemma natDegree_3_mul_le (p : k[X]) : (3 * p).natDegree ≤ p.natDegree := by
  rw [← C_3]; exact natDegree_C_mul_le _ _

lemma natDegree_4_mul_le (p : k[X]) : (4 * p).natDegree ≤ p.natDegree := by
  rw [← C_4]; exact natDegree_C_mul_le _ _

lemma natDegree_5_mul_le (p : k[X]) : (5 * p).natDegree ≤ p.natDegree := by
  rw [← C_5]; exact natDegree_C_mul_le _ _

lemma natDegree_6_mul_le (p : k[X]) : (6 * p).natDegree ≤ p.natDegree := by
  rw [← C_6]; exact natDegree_C_mul_le _ _

lemma natDegree_8_mul_le (p : k[X]) : (8 * p).natDegree ≤ p.natDegree := by
  rw [← C_8]; exact natDegree_C_mul_le _ _

lemma natDegree_10_mul_le (p : k[X]) : (10 * p).natDegree ≤ p.natDegree := by
  rw [← C_10]; exact natDegree_C_mul_le _ _

lemma natDegree_12_mul_le (p : k[X]) : (12 * p).natDegree ≤ p.natDegree := by
  rw [← C_12]; exact natDegree_C_mul_le _ _

lemma natDegree_16_mul_le (p : k[X]) : (16 * p).natDegree ≤ p.natDegree := by
  rw [← C_16]; exact natDegree_C_mul_le _ _

lemma natDegree_2_mul_eq (p : k[X]) : (2 * p).natDegree = p.natDegree := by
  rw [← C_2, natDegree_C_mul (by norm_num)]

lemma natDegree_12_mul_eq (p : k[X]) : (12 * p).natDegree = p.natDegree := by
  rw [← C_12, natDegree_C_mul (by norm_num)]

lemma coeff_2_mul (p : k[X]) (m : ℕ) : (2 * p).coeff m = 2 * p.coeff m := by
  rw [← C_2, coeff_C_mul]

lemma coeff_3_mul (p : k[X]) (m : ℕ) : (3 * p).coeff m = 3 * p.coeff m := by
  rw [← C_3, coeff_C_mul]

lemma coeff_4_mul (p : k[X]) (m : ℕ) : (4 * p).coeff m = 4 * p.coeff m := by
  rw [← C_4, coeff_C_mul]

lemma coeff_6_mul (p : k[X]) (m : ℕ) : (6 * p).coeff m = 6 * p.coeff m := by
  rw [← C_6, coeff_C_mul]

lemma coeff_8_mul (p : k[X]) (m : ℕ) : (8 * p).coeff m = 8 * p.coeff m := by
  rw [← C_8, coeff_C_mul]

lemma coeff_of_natDegree_lt {p : k[X]} {n : ℕ} (h : p.natDegree < n) : p.coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt h

lemma coeff_mul_top {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (p.natDegree + q.natDegree) = p.leadingCoeff * q.leadingCoeff := by
  rw [← natDegree_mul hp hq, ← leadingCoeff, leadingCoeff_mul]

lemma coeff_pow_top (p : k[X]) (m : ℕ) (_hp : p ≠ 0) :
    (p ^ m).coeff (m * p.natDegree) = p.leadingCoeff ^ m := by
  rw [← natDegree_pow p m, ← leadingCoeff, leadingCoeff_pow]

lemma coeff_d1_pow_top {p : k[X]} {r : ℕ} (hp : 1 ≤ p.natDegree) (hr : 1 ≤ r) :
    (d1 (p ^ r)).coeff (r * p.natDegree - 1) = (r : k) * (p.natDegree : k) * p.leadingCoeff ^ r := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_pos hp
  have hpos : 1 ≤ r * p.natDegree :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [d1, coeff_derivative, Nat.sub_add_cancel hpos, coeff_pow_top p r hp0]
  rw [Nat.cast_sub hpos, Nat.cast_one]
  push_cast; ring

/-! ## Section 3: Weyl Algebra A₁(k) Differential Operators & Exact Integer Identities -/

/-- A differential operator `∑ a_i ∂^i` in `A₁(k) = k[X][∂]` represented by its coefficient function. -/
abbrev PDO (k : Type*) [Field k] := ℕ → k[X]

/-- Exact Leibniz multiplication of differential operators of order ≤ N in `A₁(k)`. -/
def pdoMul (N : ℕ) (A B : PDO k) : PDO k := fun m =>
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    if m ≤ i + j ∧ i + j ≤ m + i then
      C ((Nat.choose i (i + j - m) : ℕ) : k) * A i * dN (i + j - m) (B j)
    else 0

/-- Exact commutator `[A, B] = A B - B A` in `A₁(k)`. -/
def pdoComm (N : ℕ) (A B : PDO k) : PDO k := fun m =>
  pdoMul N A B m - pdoMul N B A m

/-- Monic order-4 operator `P = (∂² + u)² + w ∂ + V`. -/
def P_46 (u w V : k[X]) : PDO k
  | 4 => 1
  | 2 => 2 * u
  | 1 => w + 2 * d1 u
  | 0 => V + u ^ 2 + d2 u
  | _ => 0

/-- Cleared-denominator order-6 operator `Q8 = 8 · ((P^{3/2})_+ + c₂ (P^{1/2})_+)`.
All coefficients are integer polynomials in `(u, w, V, c₂)` and their derivatives. -/
def Q8_46 (u w V : k[X]) (c2 : k) : PDO k
  | 6 => 8
  | 4 => 24 * u
  | 3 => 12 * w + 48 * d1 u
  | 2 => 8 * C c2 + 12 * V + 24 * u ^ 2 + 56 * d2 u + 12 * d1 w
  | 1 => 12 * u * w + 48 * u * d1 u + 12 * d1 V + 32 * d3 u + 10 * d2 w
  | 0 => 8 * C c2 * u + 12 * V * u + 8 * u ^ 3 + 24 * u * d2 u + 3 * w ^ 2 +
         6 * w * d1 u + 10 * d2 V + 16 * (d1 u) ^ 2 + 8 * d4 u
  | _ => 0

/-- The monic order-6 operator `Q = (P^{3/2})_+ + c₂ (P^{1/2})_+ = 8⁻¹ · Q8`. -/
def Q_46 (u w V : k[X]) (c2 : k) : PDO k := fun i =>
  C (8⁻¹ : k) * Q8_46 u w V c2 i

/-- `2 · P` expressed in the decoupled `(u, W, R)` variables (`w = W'`, `2 V = 2 R + W''`). -/
def P2_WR (u W R : k[X]) : PDO k
  | 4 => 2
  | 2 => 4 * u
  | 1 => 2 * d1 W + 4 * d1 u
  | 0 => 2 * R + d2 W + 2 * u ^ 2 + 2 * d2 u
  | _ => 0

/-- `Q8` expressed in the decoupled `(u, W, R)` variables (`w = W'`, `2 V = 2 R + W''`). -/
def Q8_WR (u W R : k[X]) (c2 : k) : PDO k
  | 6 => 8
  | 4 => 24 * u
  | 3 => 12 * d1 W + 48 * d1 u
  | 2 => 8 * C c2 + 12 * R + 24 * u ^ 2 + 18 * d2 W + 56 * d2 u
  | 1 => 12 * u * d1 W + 48 * u * d1 u + 12 * d1 R + 16 * d3 W + 32 * d3 u
  | 0 => 8 * C c2 * u + 12 * R * u + 8 * u ^ 3 + 6 * u * d2 W + 24 * u * d2 u +
         10 * d2 R + 3 * (d1 W) ^ 2 + 6 * d1 W * d1 u + 5 * d4 W + 16 * (d1 u) ^ 2 + 8 * d4 u
  | _ => 0

lemma pdoMul_scale_left (N : ℕ) (c : k) (A B : PDO k) (m : ℕ) :
    pdoMul N (fun i => C c * A i) B m = C c * pdoMul N A B m := by
  simp only [pdoMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma dN_C_mul (c : k) : ∀ n (p : k[X]), dN n (C c * p) = C c * dN n p
  | 0, _ => rfl
  | n + 1, p => by
      simp only [dN, dN_C_mul c n p, d1_mul, d1_C, zero_mul, zero_add]

lemma pdoMul_scale_right (N : ℕ) (c : k) (A B : PDO k) (m : ℕ) :
    pdoMul N A (fun i => C c * B i) m = C c * pdoMul N A B m := by
  simp only [pdoMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [dN_C_mul]; ring
  · ring

lemma pdoComm_scale_left (N : ℕ) (c : k) (A B : PDO k) (m : ℕ) :
    pdoComm N (fun i => C c * A i) B m = C c * pdoComm N A B m := by
  simp only [pdoComm, pdoMul_scale_left, pdoMul_scale_right]; ring

lemma pdoComm_scale_right (N : ℕ) (c : k) (A B : PDO k) (m : ℕ) :
    pdoComm N A (fun i => C c * B i) m = C c * pdoComm N A B m := by
  simp only [pdoComm, pdoMul_scale_left, pdoMul_scale_right]; ring

lemma P2_WR_eq (u W R : k[X]) (i : ℕ) :
    P2_WR u W R i = C (2 : k) * P_46 u (d1 W) (R + C (2⁻¹ : k) * d2 W) i := by
  have h2 : (2 : k[X]) * C (2⁻¹ : k) = 1 := by
    rw [← C_2, ← C_mul, mul_inv_cancel₀ (by norm_num), map_one]
  match i with
  | 0 => simp only [P2_WR, P_46, C_2]; linear_combination -(d2 W) * h2
  | 1 => simp only [P2_WR, P_46, C_2]; ring
  | 2 => simp only [P2_WR, P_46, C_2]; ring
  | 3 => simp only [P2_WR, P_46, mul_zero]
  | 4 => simp only [P2_WR, P_46, C_2, mul_one]
  | _ + 5 => simp only [P2_WR, P_46, mul_zero]

lemma Q8_WR_eq (u W R : k[X]) (c2 : k) (i : ℕ) :
    Q8_WR u W R c2 i = Q8_46 u (d1 W) (R + C (2⁻¹ : k) * d2 W) c2 i := by
  have h2 : (2 : k[X]) * C (2⁻¹ : k) = 1 := by
    rw [← C_2, ← C_mul, mul_inv_cancel₀ (by norm_num), map_one]
  match i with
  | 0 =>
      simp only [Q8_WR, Q8_46, d2, d1_add, d1_mul, d1_C, zero_mul, zero_add]
      change _ = 8 * C c2 * u + 12 * (R + C 2⁻¹ * d2 W) * u + 8 * u ^ 3 + 24 * u * d2 u +
        3 * d1 W ^ 2 + 6 * d1 W * d1 u + 10 * (d2 R + C 2⁻¹ * d4 W) + 16 * d1 u ^ 2 + 8 * d4 u
      simp only [d2]
      linear_combination -(6 * u * d1 (d1 W) + 5 * d4 W) * h2
  | 1 =>
      simp only [Q8_WR, Q8_46, d1_add, d1_mul, d1_C, zero_mul, zero_add]
      change _ = 12 * u * d1 W + 48 * u * d1 u + 12 * (d1 R + C 2⁻¹ * d3 W) + 32 * d3 u + 10 * d3 W
      linear_combination -(6 * d3 W) * h2
  | 2 =>
      simp only [Q8_WR, Q8_46]
      change _ = 8 * C c2 + 12 * (R + C 2⁻¹ * d2 W) + 24 * u ^ 2 + 56 * d2 u + 12 * d2 W
      linear_combination -(6 * d2 W) * h2
  | 3 => simp only [Q8_WR, Q8_46]
  | 4 => simp only [Q8_WR, Q8_46]
  | 5 => simp only [Q8_WR, Q8_46]
  | 6 => simp only [Q8_WR, Q8_46]
  | _ + 7 => simp only [Q8_WR, Q8_46]

/-! ### Integer-Coefficient First Integrals & Master Differential Identity -/

def J2_4 (u W : k[X]) (c2 : k) : k[X] :=
  8 * C c2 * W - W ^ 3 - 8 * u * d2 W - 4 * d1 u * d1 W - 2 * d4 W

def I2_4 (u W D4 : k[X]) (c2 : k) : k[X] :=
  d1 (J2_4 u W c2) + 3 * D4 * d1 W

def MDI_32 (u W D4 : k[X]) (c2 : k) : k[X] :=
  d1 (16 * C c2 * D4 + 3 * D4 ^ 2 - 16 * u * d2 D4 - 8 * d1 u * d1 D4 - 4 * d4 D4) -
  6 * W ^ 2 * d1 D4

def I1_8 (u W R : k[X]) (c2 : k) : k[X] :=
  16 * C c2 * R + 12 * R ^ 2 - 16 * u * d2 R - 8 * d1 u * d1 R -
  12 * u * (d1 W) ^ 2 - 4 * d4 R - 10 * d1 W * d3 W - 5 * (d2 W) ^ 2

def I0_8 (W D4 : k[X]) : k[X] :=
  d1 D4 * d2 W - d2 D4 * d1 W

lemma I2_4_in_R (u W R : k[X]) (c2 : k) :
    I2_4 u W (W ^ 2 + 4 * R) c2 =
      8 * C c2 * d1 W + 12 * R * d1 W - 4 * d1 (2 * u * d2 W + d1 u * d1 W) - 2 * d5 W := by
  simp only [I2_4, J2_4, d5, d4, d3, d2, d1_add, d1_sub, d1_mul, d1_C, d1_cube,
    d1_2, d1_4, d1_8, zero_mul, zero_add]
  ring

lemma I0_8_in_R (W R : k[X]) :
    I0_8 W (W ^ 2 + 4 * R) = 4 * (d1 R * d2 W - d2 R * d1 W) - 2 * (d1 W) ^ 3 := by
  simp only [I0_8, d2, d1_add, d1_mul, d1_sq, d1_2, d1_4, zero_mul, zero_add]
  ring

lemma d1_I1_8_eq (u W R : k[X]) (c2 : k) :
    4 * d1 (I1_8 u W R c2) =
      MDI_32 u W (W ^ 2 + 4 * R) c2 - 4 * W * I2_4 u W (W ^ 2 + 4 * R) c2 := by
  simp only [I1_8, MDI_32, I2_4, J2_4, d4, d3, d2, d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_cube,
    d1_2, d1_3, d1_4, d1_5, d1_8, d1_10, d1_12, d1_16, zero_mul, zero_add]
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
lemma comm_Q8_P2_2 (u W R : k[X]) (c2 : k) :
    pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) 2 = 4 * d1 (I2_4 u W (W ^ 2 + 4 * R) c2) := by
  simp only [pdoComm, pdoMul, Finset.sum_range_succ, Finset.sum_range_zero, P2_WR, Q8_WR]
  norm_num [Nat.choose]
  simp only [dN, I2_4, J2_4, d4, d3, d2, d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_cube,
    d1_2, d1_3, d1_4, d1_5, d1_6, d1_8, d1_10, d1_12, d1_16, d1_18, d1_24,
    d1_32, d1_48, d1_56, zero_mul, mul_zero, add_zero, zero_add, map_ofNat]
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
lemma comm_Q8_P2_1 (u W R : k[X]) (c2 : k) :
    2 * pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) 1 -
      d1 (pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) 2) =
    MDI_32 u W (W ^ 2 + 4 * R) c2 - 4 * W * I2_4 u W (W ^ 2 + 4 * R) c2 +
      4 * d2 (I2_4 u W (W ^ 2 + 4 * R) c2) := by
  simp only [pdoComm, pdoMul, Finset.sum_range_succ, Finset.sum_range_zero, P2_WR, Q8_WR]
  norm_num [Nat.choose]
  simp only [dN, MDI_32, I2_4, J2_4, d4, d3, d2, d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_cube,
    d1_2, d1_3, d1_4, d1_5, d1_6, d1_8, d1_10, d1_12, d1_15, d1_16, d1_18, d1_24,
    d1_32, d1_48, d1_56, zero_mul, mul_zero, add_zero, zero_add, map_ofNat]
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
lemma comm_Q8_P2_0 (u W R : k[X]) (c2 : k) :
    4 * pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) 0 -
      2 * d1 (pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) 1) +
      d2 (pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) 2) =
    8 * d1 (I0_8 W (W ^ 2 + 4 * R)) - 8 * d1 u * I2_4 u W (W ^ 2 + 4 * R) c2 := by
  simp only [pdoComm, pdoMul, Finset.sum_range_succ, Finset.sum_range_zero, P2_WR, Q8_WR]
  norm_num [Nat.choose]
  simp only [dN, I0_8, I2_4, J2_4, d4, d3, d2, d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_cube,
    d1_2, d1_3, d1_4, d1_5, d1_6, d1_8, d1_10, d1_12, d1_15, d1_16, d1_18, d1_24,
    d1_32, d1_48, d1_56, zero_mul, mul_zero, add_zero, zero_add, map_ofNat]
  ring

/-! ## Section 4: The Decoupled Polynomial System & Complete Degree-Balance Elimination -/

/-- The decoupled integer-coefficient polynomial system arising from `[Q8_46, P_46] = 8`. -/
structure Case2System (u W D4 R : k[X]) (c2 K1 K2 K3 : k) : Prop where
  hD4 : D4 = W ^ 2 + 4 * R
  hI2 : I2_4 u W D4 c2 = C K1
  hMDI : MDI_32 u W D4 c2 = 4 * C K1 * W
  hI1 : I1_8 u W R c2 = C K2
  hI0 : I0_8 W D4 = 8 * X + C K1 * u + C K3

lemma Case2System.shift {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) (α : k) :
    Case2System u (W + C α) ((W + C α) ^ 2 + 4 * R) R c2 K1 K2 K3 := by
  have hI2' : I2_4 u (W + C α) ((W + C α) ^ 2 + 4 * R) c2 = C K1 := by
    rw [I2_4_in_R, d1_add_C, d2_add_C, d5_add_C, ← I2_4_in_R, ← S.hD4, S.hI2]
  have hI1' : I1_8 u (W + C α) R c2 = C K2 := by
    simp only [I1_8, d1_add_C, d2_add_C, d3_add_C]
    exact S.hI1
  have hI0' : I0_8 (W + C α) ((W + C α) ^ 2 + 4 * R) = 8 * X + C K1 * u + C K3 := by
    rw [I0_8_in_R, d1_add_C, d2_add_C, ← I0_8_in_R, ← S.hD4, S.hI0]
  have hMDI' : MDI_32 u (W + C α) ((W + C α) ^ 2 + 4 * R) c2 = 4 * C K1 * (W + C α) := by
    have h0 := d1_I1_8_eq u (W + C α) R c2
    rw [hI1', d1_C, mul_zero, hI2'] at h0
    linear_combination -h0
  exact ⟨rfl, hI2', hMDI', hI1', hI0'⟩

lemma natDegree_8X_add_C (c : k) : (8 * (X : k[X]) + C c).natDegree = 1 := by
  apply le_antisymm
  · exact natDegree_add_le_of_le ((natDegree_8_mul_le X).trans (by simp)) (by simp)
  · apply le_natDegree_of_ne_zero
    rw [coeff_add, coeff_8_mul, coeff_X_one, coeff_C]
    norm_num

lemma deg_W_pos {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) : 1 ≤ W.natDegree := by
  by_contra h
  have hW0 : W.natDegree = 0 := by omega
  have hd1 : d1 W = 0 := d1_eq_zero_of_natDegree_eq_zero W hW0
  have hd2 : d2 W = 0 := d2_eq_zero_of_natDegree_le_one W (by omega)
  have hd5 : d5 W = 0 := d5_eq_zero_of_natDegree_le_four W (by omega)
  have hK1 : C K1 = 0 := by
    have h1 := S.hI2
    rw [S.hD4, I2_4_in_R, hd1, hd2, hd5] at h1
    simp only [mul_zero, add_zero, sub_zero, d1_zero] at h1
    exact h1.symm
  have h0 := S.hI0
  rw [I0_8, hd1, hd2, hK1] at h0
  simp only [mul_zero, sub_zero, zero_mul, add_zero] at h0
  have hdeg : (8 * (X : k[X]) + C K3).natDegree = 0 := by
    rw [← h0, natDegree_zero]
  rw [natDegree_8X_add_C] at hdeg
  omega

lemma deg_D4_pos {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) : 1 ≤ D4.natDegree := by
  by_contra h
  have hD0 : D4.natDegree = 0 := by omega
  have hd1 : d1 D4 = 0 := d1_eq_zero_of_natDegree_eq_zero D4 hD0
  have hd2 : d2 D4 = 0 := d2_eq_zero_of_natDegree_le_one D4 (by omega)
  have hd4 : d4 D4 = 0 := d4_eq_zero_of_natDegree_le_three D4 (by omega)
  have hWne : W ≠ 0 := ne_zero_of_natDegree_pos (deg_W_pos S)
  have hMDI0 : MDI_32 u W D4 c2 = 0 := by
    simp only [MDI_32, hd1, hd2, hd4, mul_zero, sub_zero, d1_add, d1_mul, d1_C,
      d1_sq, d1_3, d1_16, zero_mul, zero_add]
  have hK1W : 4 * C K1 * W = 0 := by rw [← S.hMDI, hMDI0]
  have h4ne : (4 : k[X]) ≠ 0 := by norm_num
  have hK1 : C K1 = 0 := by
    rcases mul_eq_zero.mp hK1W with h4K | hW0
    · rcases mul_eq_zero.mp h4K with h4 | hK
      · exact absurd h4 h4ne
      · exact hK
    · exact absurd hW0 hWne
  have h0 := S.hI0
  rw [I0_8, hd1, hd2, hK1] at h0
  simp only [zero_mul, sub_zero, add_zero] at h0
  have hdeg : (8 * (X : k[X]) + C K3).natDegree = 0 := by
    rw [← h0, natDegree_zero]
  rw [natDegree_8X_add_C] at hdeg
  omega

lemma R_deg_bound {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    R.natDegree ≤ u.natDegree - 2 := by
  by_cases hR0 : R = 0
  · subst hR0; simp
  have hm : 1 ≤ W.natDegree := deg_W_pos S
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_natDegree_pos hm
  have hEq : 12 * R * d1 W =
      C K1 - 8 * C c2 * d1 W + 4 * d1 (2 * u * d2 W + d1 u * d1 W) + 2 * d5 W := by
    have h := S.hI2
    rw [S.hD4, I2_4_in_R] at h
    linear_combination h
  have h12R : 12 * R ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h12 | hR
    · norm_num at h12
    · exact hR0 hR
  have hLHS : (12 * R * d1 W).natDegree = R.natDegree + (W.natDegree - 1) := by
    rw [natDegree_mul h12R hW1, natDegree_12_mul_eq R, natDegree_d1_eq hm]
  have hT1 : (C K1 - 8 * C c2 * d1 W).natDegree ≤ W.natDegree - 1 := by
    apply natDegree_sub_le_of_le (by simp)
    have h8c : (8 * C c2 * d1 W) = C (8 * c2) * d1 W := by rw [← C_8, ← C_mul]
    rw [h8c]
    exact (natDegree_C_mul_le _ _).trans (natDegree_d1_le W)
  have hT2 : (4 * d1 (2 * u * d2 W + d1 u * d1 W)).natDegree ≤ u.natDegree + W.natDegree - 3 := by
    have ha1 : (2 * u * d2 W).natDegree ≤ u.natDegree + W.natDegree - 2 := by
      by_cases hm2 : W.natDegree < 2
      · have : d2 W = 0 := d2_eq_zero_of_natDegree_le_one W (by omega)
        rw [this, mul_zero, natDegree_zero]; omega
      · have : (2 * u * d2 W).natDegree ≤ u.natDegree + (W.natDegree - 2) := by
          rw [mul_assoc]
          exact (natDegree_2_mul_le _).trans (natDegree_mul_le_of_le le_rfl (natDegree_d2_le W))
        omega
    have ha2 : (d1 u * d1 W).natDegree ≤ u.natDegree + W.natDegree - 2 := by
      by_cases ha0 : u.natDegree = 0
      · have : d1 u = 0 := d1_eq_zero_of_natDegree_eq_zero u ha0
        rw [this, zero_mul, natDegree_zero]; omega
      · have : (d1 u * d1 W).natDegree ≤ (u.natDegree - 1) + (W.natDegree - 1) :=
          natDegree_mul_le_of_le (natDegree_d1_le u) (natDegree_d1_le W)
        omega
    have hsum : (2 * u * d2 W + d1 u * d1 W).natDegree ≤ u.natDegree + W.natDegree - 2 :=
      natDegree_add_le_of_le ha1 ha2
    have hd := natDegree_d1_le (2 * u * d2 W + d1 u * d1 W)
    have h4 := natDegree_4_mul_le (d1 (2 * u * d2 W + d1 u * d1 W))
    omega
  have hT3 : (2 * d5 W).natDegree ≤ W.natDegree - 1 := by
    have h2 := natDegree_2_mul_le (d5 W)
    have h5 := natDegree_d5_le W
    omega
  have hRHS : (C K1 - 8 * C c2 * d1 W + 4 * d1 (2 * u * d2 W + d1 u * d1 W) + 2 * d5 W).natDegree ≤
      max (W.natDegree - 1) (u.natDegree + W.natDegree - 3) := by
    apply natDegree_add_le_of_le
    · apply natDegree_add_le_of_le
      · exact hT1.trans (le_max_left _ _)
      · exact hT2.trans (le_max_right _ _)
    · exact hT3.trans (le_max_left _ _)
  rw [← hEq, hLHS] at hRHS
  omega

lemma u_ne_zero {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) : u ≠ 0 := by
  intro hu
  have hm : 1 ≤ W.natDegree := deg_W_pos S
  have hR0 : R.natDegree = 0 := by
    have h := R_deg_bound S
    rw [hu, natDegree_zero] at h
    omega
  have hd1R : d1 R = 0 := d1_eq_zero_of_natDegree_eq_zero R hR0
  have hd2R : d2 R = 0 := d2_eq_zero_of_natDegree_le_one R (by omega)
  have h0 := S.hI0
  rw [S.hD4, I0_8_in_R, hd1R, hd2R, hu] at h0
  simp only [zero_mul, sub_zero, mul_zero, add_zero] at h0
  have hdegL : (-(2 * d1 W ^ 3)).natDegree = 3 * (W.natDegree - 1) := by
    rw [natDegree_neg, natDegree_2_mul_eq, natDegree_pow (d1 W) 3, natDegree_d1_eq hm]
  have h0' : -(2 * d1 W ^ 3) = 8 * X + C K3 := by linear_combination h0
  rw [h0', natDegree_8X_add_C] at hdegL
  omega

lemma not_u_deg_lt {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    ¬ (u.natDegree < 2 * W.natDegree + 2) := by
  intro hlt
  have hm : 1 ≤ W.natDegree := deg_W_pos S
  have hu0 : u ≠ 0 := u_ne_zero S
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_natDegree_pos hm
  have hRle : R.natDegree ≤ u.natDegree - 2 := R_deg_bound S
  by_cases htriv : u.natDegree = 0 ∧ W.natDegree = 1
  · rcases htriv with ⟨ha0, hm1⟩
    have hR0 : R.natDegree = 0 := by omega
    have hd1R : d1 R = 0 := d1_eq_zero_of_natDegree_eq_zero R hR0
    have hd2R : d2 R = 0 := d2_eq_zero_of_natDegree_le_one R (by omega)
    have hcu : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero ha0
    have h0 := S.hI0
    rw [S.hD4, I0_8_in_R, hd1R, hd2R, hcu] at h0
    simp only [zero_mul, sub_zero, mul_zero] at h0
    have h0' : -(2 * d1 W ^ 3) = 8 * X + C (K1 * u.coeff 0 + K3) := by
      rw [map_add, map_mul]; linear_combination h0
    have hdegL : (-(2 * d1 W ^ 3)).natDegree = 0 := by
      rw [natDegree_neg, natDegree_2_mul_eq, natDegree_pow (d1 W) 3, natDegree_d1_eq hm, hm1]
    rw [h0', natDegree_8X_add_C] at hdegL
    omega
  · have hLHS_deg : (12 * u * d1 W ^ 2).natDegree = u.natDegree + 2 * W.natDegree - 2 := by
      have h12u : 12 * u ≠ 0 := by
        intro h
        rcases mul_eq_zero.mp h with h12 | hu
        · norm_num at h12
        · exact hu0 hu
      rw [natDegree_mul h12u (pow_ne_zero 2 hW1), natDegree_12_mul_eq u,
          natDegree_pow (d1 W) 2, natDegree_d1_eq hm]
      omega
    have hEq : 12 * u * d1 W ^ 2 =
        16 * C c2 * R + 12 * R ^ 2 - 16 * u * d2 R - 8 * d1 u * d1 R -
        4 * d4 R - 10 * d1 W * d3 W - 5 * d2 W ^ 2 - C K2 := by
      have h := S.hI1
      unfold I1_8 at h
      linear_combination -h
    set M := u.natDegree + 2 * W.natDegree - 3
    have h1 : (16 * C c2 * R).natDegree ≤ M := by
      have h16 : (16 * C c2 * R) = C (16 * c2) * R := by rw [← C_16, ← C_mul]
      have : (16 * C c2 * R).natDegree ≤ R.natDegree := by rw [h16]; exact natDegree_C_mul_le _ _
      omega
    have h2 : (12 * R ^ 2).natDegree ≤ M := by
      have : (12 * R ^ 2).natDegree ≤ 2 * R.natDegree := by
        calc (12 * R ^ 2).natDegree ≤ (R ^ 2).natDegree := natDegree_12_mul_le _
          _ = 2 * R.natDegree := natDegree_pow R 2
      omega
    have h3 : (16 * u * d2 R).natDegree ≤ M := by
      by_cases ha4 : u.natDegree < 4
      · have : d2 R = 0 := d2_eq_zero_of_natDegree_le_one R (by omega)
        rw [this, mul_zero, natDegree_zero]; omega
      · have : (16 * u * d2 R).natDegree ≤ u.natDegree + (R.natDegree - 2) := by
          rw [mul_assoc]
          exact (natDegree_16_mul_le _).trans (natDegree_mul_le_of_le le_rfl (natDegree_d2_le R))
        omega
    have h4 : (8 * d1 u * d1 R).natDegree ≤ M := by
      by_cases ha3 : u.natDegree < 3
      · have : d1 R = 0 := d1_eq_zero_of_natDegree_eq_zero R (by omega)
        rw [this, mul_zero, natDegree_zero]; omega
      · have : (8 * d1 u * d1 R).natDegree ≤ (u.natDegree - 1) + (R.natDegree - 1) := by
          rw [mul_assoc]
          exact (natDegree_8_mul_le _).trans (natDegree_mul_le_of_le (natDegree_d1_le u) (natDegree_d1_le R))
        omega
    have h5 : (4 * d4 R).natDegree ≤ M := by
      have := (natDegree_4_mul_le (d4 R)).trans (natDegree_d4_le R)
      omega
    have h6 : (10 * d1 W * d3 W).natDegree ≤ M := by
      by_cases hm3 : W.natDegree < 3
      · have : d3 W = 0 := d3_eq_zero_of_natDegree_le_two W (by omega)
        rw [this, mul_zero, natDegree_zero]; omega
      · have : (10 * d1 W * d3 W).natDegree ≤ (W.natDegree - 1) + (W.natDegree - 3) := by
          rw [mul_assoc]
          exact (natDegree_10_mul_le _).trans (natDegree_mul_le_of_le (natDegree_d1_le W) (natDegree_d3_le W))
        omega
    have h7 : (5 * d2 W ^ 2).natDegree ≤ M := by
      by_cases hm2 : W.natDegree < 2
      · have : d2 W = 0 := d2_eq_zero_of_natDegree_le_one W (by omega)
        rw [this, zero_pow (by norm_num), mul_zero, natDegree_zero]; omega
      · have : (5 * d2 W ^ 2).natDegree ≤ 2 * (W.natDegree - 2) := by
          calc (5 * d2 W ^ 2).natDegree ≤ (d2 W ^ 2).natDegree := natDegree_5_mul_le _
            _ = 2 * (d2 W).natDegree := natDegree_pow (d2 W) 2
            _ ≤ 2 * (W.natDegree - 2) := Nat.mul_le_mul_left 2 (natDegree_d2_le W)
        omega
    have h8 : (C K2 : k[X]).natDegree ≤ M := by simp
    have hRHS_le : (16 * C c2 * R + 12 * R ^ 2 - 16 * u * d2 R - 8 * d1 u * d1 R -
        4 * d4 R - 10 * d1 W * d3 W - 5 * d2 W ^ 2 - C K2).natDegree ≤ M :=
      natDegree_sub_le_of_le
        (natDegree_sub_le_of_le
          (natDegree_sub_le_of_le
            (natDegree_sub_le_of_le
              (natDegree_sub_le_of_le
                (natDegree_sub_le_of_le
                  (natDegree_add_le_of_le h1 h2) h3) h4) h5) h6) h7) h8
    rw [← hEq, hLHS_deg] at hRHS_le
    omega

/-- Leading-coefficient helper for `d1 (2 * u * d2 p + d1 u * d1 p)` when `a ≥ 2, d ≥ 1`. -/
lemma coeff_u_op {u p : k[X]} (ha : 2 ≤ u.natDegree) (hd : 1 ≤ p.natDegree) :
    (d1 (2 * u * d2 p + d1 u * d1 p)).coeff (u.natDegree + p.natDegree - 3) =
      ((u.natDegree + p.natDegree - 2 : ℕ) : k) * (p.natDegree : k) *
      (2 * ((p.natDegree - 1 : ℕ) : k) + (u.natDegree : k)) * u.leadingCoeff * p.leadingCoeff := by
  set a := u.natDegree
  set d := p.natDegree
  have hu0 : u ≠ 0 := ne_zero_of_natDegree_pos (by omega)
  have hu1 : d1 u ≠ 0 := d1_ne_zero_of_natDegree_pos (by omega)
  have hp1 : d1 p ≠ 0 := d1_ne_zero_of_natDegree_pos hd
  rw [d1, coeff_derivative, show a + d - 3 + 1 = a + d - 2 by omega, coeff_add]
  have hcast : ((a + d - 3 : ℕ) : k) + 1 = ((a + d - 2 : ℕ) : k) := by
    have : (a + d - 3) + 1 = a + d - 2 := by omega
    rw [← this]; push_cast; ring
  have hc2 : (d1 u * d1 p).coeff (a + d - 2) =
      (a : k) * (d : k) * u.leadingCoeff * p.leadingCoeff := by
    have hdeg : (d1 u).natDegree + (d1 p).natDegree = a + d - 2 := by
      rw [natDegree_d1_eq (by omega), natDegree_d1_eq hd]; omega
    rw [← hdeg, coeff_mul_top hu1 hp1, leadingCoeff_d1_eq (by omega), leadingCoeff_d1_eq hd]
    ring
  have hc1 : (2 * u * d2 p).coeff (a + d - 2) =
      2 * (d : k) * ((d - 1 : ℕ) : k) * u.leadingCoeff * p.leadingCoeff := by
    by_cases hd2 : d = 1
    · have h0 : d2 p = 0 := d2_eq_zero_of_natDegree_le_one p (by omega)
      rw [h0, mul_zero, coeff_zero, hd2]
      simp
    · have hd2' : 2 ≤ d := by omega
      have hp2 : d2 p ≠ 0 := d1_ne_zero_of_natDegree_pos (by rw [natDegree_d1_eq hd]; omega)
      have hdeg : u.natDegree + (d2 p).natDegree = a + d - 2 := by
        rw [natDegree_d2_eq hd2']; omega
      rw [mul_assoc, coeff_2_mul, ← hdeg, coeff_mul_top hu0 hp2, leadingCoeff_d2_eq hd2']
      ring
  rw [hc1, hc2, hcast]
  ring

lemma not_u_deg_gt {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    ¬ (2 * W.natDegree + 2 < u.natDegree) := by
  intro hgt
  set m := W.natDegree
  set a := u.natDegree
  have hm : 1 ≤ m := deg_W_pos S
  have ha : 5 ≤ a := by omega
  have hu0 : u ≠ 0 := u_ne_zero S
  have hW0 : W ≠ 0 := ne_zero_of_natDegree_pos hm
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_natDegree_pos hm
  have hU : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu0
  have hWlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0
  -- Extract coeff (a + m - 3) from I2_4 = C K1 to pin D4.natDegree = a - 2 and D4.leadingCoeff.
  have hI2eq : 3 * D4 * d1 W =
      C K1 + d1 (W ^ 3 - 8 * C c2 * W + 2 * d4 W) + 4 * d1 (2 * u * d2 W + d1 u * d1 W) := by
    have h := S.hI2
    simp only [I2_4, J2_4] at h
    have hlin : d1 (8 * C c2 * W - W ^ 3 - 8 * u * d2 W - 4 * d1 u * d1 W - 2 * d4 W) =
        - d1 (W ^ 3 - 8 * C c2 * W + 2 * d4 W) - 4 * d1 (2 * u * d2 W + d1 u * d1 W) := by
      simp only [d1_add, d1_sub, d1_mul, d1_C, d1_cube, d1_2, d1_4, d1_8, zero_mul, zero_add]
      ring
    linear_combination h - hlin
  have hlow1 : (C K1 + d1 (W ^ 3 - 8 * C c2 * W + 2 * d4 W)).natDegree < a + m - 3 := by
    have hW3 : (W ^ 3).natDegree ≤ 3 * m := by rw [natDegree_pow W 3]
    have hcW : (8 * C c2 * W).natDegree ≤ 3 * m := by
      have h8c : 8 * C c2 * W = C (8 * c2) * W := by rw [← C_8, ← C_mul]
      have : (8 * C c2 * W).natDegree ≤ m := by rw [h8c]; exact natDegree_C_mul_le _ _
      omega
    have hd4W : (2 * d4 W).natDegree ≤ 3 * m := by
      have := (natDegree_2_mul_le (d4 W)).trans (natDegree_d4_le W); omega
    have hsum : (W ^ 3 - 8 * C c2 * W + 2 * d4 W).natDegree ≤ 3 * m :=
      natDegree_add_le_of_le (natDegree_sub_le_of_le hW3 hcW) hd4W
    have hd1s : (d1 (W ^ 3 - 8 * C c2 * W + 2 * d4 W)).natDegree ≤ 3 * m - 1 := by
      have := natDegree_d1_le (W ^ 3 - 8 * C c2 * W + 2 * d4 W); omega
    have hadd : (C K1 + d1 (W ^ 3 - 8 * C c2 * W + 2 * d4 W)).natDegree ≤ 3 * m - 1 :=
      natDegree_add_le_of_le (by simp) hd1s
    omega
  have hc_I2 : (3 * D4 * d1 W).coeff (a + m - 3) =
      4 * ((a + m - 2 : ℕ) : k) * (m : k) * (2 * ((m - 1 : ℕ) : k) + (a : k)) *
      u.leadingCoeff * W.leadingCoeff := by
    rw [hI2eq, coeff_add, coeff_of_natDegree_lt hlow1, zero_add, coeff_4_mul,
        coeff_u_op (by omega) hm]
    ring
  have hc_I2_ne : (3 * D4 * d1 W).coeff (a + m - 3) ≠ 0 := by
    rw [hc_I2]
    have h1 : (4 : k) ≠ 0 := by norm_num
    have h2 : ((a + m - 2 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4 : (2 * ((m - 1 : ℕ) : k) + (a : k)) ≠ 0 := by
      have : (2 * ((m - 1 : ℕ) : k) + (a : k)) = ((2 * (m - 1) + a : ℕ) : k) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) hU) hWlc
  have hD4_deg : D4.natDegree = a - 2 := by
    have hD4le : D4.natDegree ≤ a - 2 := by
      rw [S.hD4]
      apply natDegree_add_le_of_le
      · rw [natDegree_pow W 2]; omega
      · have := (natDegree_4_mul_le R).trans (R_deg_bound S); omega
    have hge : a + m - 3 ≤ (3 * D4 * d1 W).natDegree := le_natDegree_of_ne_zero hc_I2_ne
    have hle : (3 * D4 * d1 W).natDegree ≤ D4.natDegree + (m - 1) := by
      rw [mul_assoc]
      exact (natDegree_3_mul_le _).trans (natDegree_mul_le_of_le le_rfl (natDegree_d1_le W))
    omega
  set d := D4.natDegree
  have hd : 3 ≤ d := by omega
  have hD4ne : D4 ≠ 0 := ne_zero_of_natDegree_pos (by omega)
  have hD4lc : D4.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD4ne
  have hrel1 : 3 * D4.leadingCoeff =
      4 * ((d + m : ℕ) : k) * ((d + 2 * m : ℕ) : k) * u.leadingCoeff := by
    have hdeg : D4.natDegree + (d1 W).natDegree = a + m - 3 := by
      rw [natDegree_d1_eq hm]; change d + (m - 1) = a + m - 3; omega
    have hL : (3 * D4 * d1 W).coeff (a + m - 3) =
        3 * D4.leadingCoeff * (m : k) * W.leadingCoeff := by
      rw [mul_assoc, coeff_3_mul, ← hdeg, coeff_mul_top hD4ne hW1, leadingCoeff_d1_eq hm]
      ring
    rw [hL] at hc_I2
    have hmW : (m : k) * W.leadingCoeff ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hWlc
    have hcast1 : ((a + m - 2 : ℕ) : k) = ((d + m : ℕ) : k) := by
      congr 1; omega
    have hcast2 : (2 * ((m - 1 : ℕ) : k) + (a : k)) = ((d + 2 * m : ℕ) : k) := by
      have h1 : (2 * ((m - 1 : ℕ) : k) + (a : k)) = ((2 * (m - 1) + a : ℕ) : k) := by push_cast; ring
      rw [h1]; congr 1; omega
    rw [hcast1, hcast2] at hc_I2
    apply mul_right_cancel₀ hmW
    linear_combination hc_I2
  -- Now extract coeff (2*d - 1) from MDI_32 = 4 * C K1 * W.
  have hMDIeq : d1 (3 * D4 ^ 2) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) =
      4 * C K1 * W + 6 * W ^ 2 * d1 D4 - d1 (16 * C c2 * D4 - 4 * d4 D4) := by
    have h := S.hMDI
    unfold MDI_32 at h
    have hlin : d1 (16 * C c2 * D4 + 3 * D4 ^ 2 - 16 * u * d2 D4 - 8 * d1 u * d1 D4 - 4 * d4 D4) =
        d1 (3 * D4 ^ 2) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) + d1 (16 * C c2 * D4 - 4 * d4 D4) := by
      simp only [d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_2, d1_3, d1_4, d1_8, d1_16, zero_mul, zero_add]
      ring
    linear_combination h - hlin
  have hRHS_lt : (4 * C K1 * W + 6 * W ^ 2 * d1 D4 - d1 (16 * C c2 * D4 - 4 * d4 D4)).natDegree < 2 * d - 1 := by
    have h1 : (4 * C K1 * W).natDegree ≤ 2 * m + d - 1 := by
      have h4k : 4 * C K1 * W = C (4 * K1) * W := by rw [← C_4, ← C_mul]
      have : (4 * C K1 * W).natDegree ≤ m := by rw [h4k]; exact natDegree_C_mul_le _ _
      omega
    have h2 : (6 * W ^ 2 * d1 D4).natDegree ≤ 2 * m + d - 1 := by
      have : (6 * W ^ 2 * d1 D4).natDegree ≤ 2 * m + (d - 1) := by
        rw [mul_assoc]
        refine (natDegree_6_mul_le _).trans (natDegree_mul_le_of_le ?_ (natDegree_d1_le D4))
        rw [natDegree_pow W 2]
      omega
    have h3 : (d1 (16 * C c2 * D4 - 4 * d4 D4)).natDegree ≤ 2 * m + d - 1 := by
      have ha' : (16 * C c2 * D4).natDegree ≤ d := by
        have h16c : 16 * C c2 * D4 = C (16 * c2) * D4 := by rw [← C_16, ← C_mul]
        rw [h16c]; exact natDegree_C_mul_le _ _
      have hb' : (4 * d4 D4).natDegree ≤ d := by
        have := (natDegree_4_mul_le (d4 D4)).trans (natDegree_d4_le D4); omega
      have hs := natDegree_sub_le_of_le ha' hb'
      have hd1s := natDegree_d1_le (16 * C c2 * D4 - 4 * d4 D4)
      omega
    have htot : (4 * C K1 * W + 6 * W ^ 2 * d1 D4 - d1 (16 * C c2 * D4 - 4 * d4 D4)).natDegree ≤
        2 * m + d - 1 :=
      natDegree_sub_le_of_le (natDegree_add_le_of_le h1 h2) h3
    omega
  have hc_MDI : (d1 (3 * D4 ^ 2) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4)).coeff (2 * d - 1) = 0 := by
    rw [hMDIeq, coeff_of_natDegree_lt hRHS_lt]
  have hc_D4sq : (d1 (3 * D4 ^ 2)).coeff (2 * d - 1) = 6 * (d : k) * D4.leadingCoeff ^ 2 := by
    rw [d1_mul, d1_3, zero_mul, zero_add, coeff_3_mul, coeff_d1_pow_top (by omega) (by omega)]
    push_cast; ring
  have hc_uD4 : (8 * d1 (2 * u * d2 D4 + d1 u * d1 D4)).coeff (2 * d - 1) =
      48 * (d : k) ^ 3 * u.leadingCoeff * D4.leadingCoeff := by
    have hidx : 2 * d - 1 = a + d - 3 := by omega
    rw [coeff_8_mul, hidx, coeff_u_op (by omega) (by omega)]
    have ha_eq : (a : k) = (d : k) + 2 := by
      have : a = d + 2 := by omega
      rw [this]; push_cast; ring
    have hd_sub1 : ((d - 1 : ℕ) : k) = (d : k) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_eq : ((a + d - 2 : ℕ) : k) = 2 * (d : k) := by
      have : a + d - 2 = 2 * d := by omega
      rw [this]; push_cast; ring
    rw [hsum_eq, hd_sub1, ha_eq]
    ring
  rw [coeff_sub, hc_D4sq, hc_uD4] at hc_MDI
  have hrel2 : 3 * D4.leadingCoeff = 24 * (d : k) ^ 2 * u.leadingCoeff := by
    have hne : 2 * (d : k) * D4.leadingCoeff ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))) hD4lc
    apply mul_left_cancel₀ hne
    linear_combination hc_MDI
  -- Compare hrel1 and hrel2: 24 d^2 U = 4 (d + m)(d + 2m) U => (d - m)(5d + 2m) = 0!
  have hcontra : (4 : k) * ((d - m : ℕ) : k) * ((5 * d + 2 * m : ℕ) : k) * u.leadingCoeff = 0 := by
    have hsub : ((d - m : ℕ) : k) = (d : k) - (m : k) := Nat.cast_sub (by omega)
    rw [hsub]
    push_cast at hrel1 ⊢
    linear_combination hrel1 - hrel2
  have hne_all : (4 : k) * ((d - m : ℕ) : k) * ((5 * d + 2 * m : ℕ) : k) * u.leadingCoeff ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) hU
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact Nat.cast_ne_zero.mpr (by omega)
  exact hne_all hcontra

lemma u_deg_eq {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    u.natDegree = 2 * W.natDegree + 2 := by
  have h1 := not_u_deg_lt S
  have h2 := not_u_deg_gt S
  omega

lemma D4_deg_le_2m {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    D4.natDegree ≤ 2 * W.natDegree := by
  have ha := u_deg_eq S
  have hR := R_deg_bound S
  rw [S.hD4]
  apply natDegree_add_le_of_le
  · rw [natDegree_pow W 2]
  · have := natDegree_4_mul_le R
    omega

lemma not_D4_deg_eq_2m {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    D4.natDegree ≠ 2 * W.natDegree := by
  intro hd2m
  set m := W.natDegree
  have hm : 1 ≤ m := deg_W_pos S
  have ha : u.natDegree = 2 * m + 2 := u_deg_eq S
  have hu0 : u ≠ 0 := u_ne_zero S
  have hW0 : W ≠ 0 := ne_zero_of_natDegree_pos hm
  have hW1 : d1 W ≠ 0 := d1_ne_zero_of_natDegree_pos hm
  have hD4ne : D4 ≠ 0 := ne_zero_of_natDegree_pos (by omega)
  have hU : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu0
  have hWlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0
  have hD4lc : D4.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD4ne
  -- From I2_4 = C K1 at coeff (3*m - 1): D4_0 = W_0^2 + 16*m^2*U.
  have hI2eq : 3 * D4 * d1 W - d1 (W ^ 3) - 4 * d1 (2 * u * d2 W + d1 u * d1 W) =
      C K1 - d1 (8 * C c2 * W - 2 * d4 W) := by
    have h := S.hI2
    simp only [I2_4, J2_4] at h
    have hlin : d1 (8 * C c2 * W - W ^ 3 - 8 * u * d2 W - 4 * d1 u * d1 W - 2 * d4 W) =
        d1 (8 * C c2 * W - 2 * d4 W) - d1 (W ^ 3) - 4 * d1 (2 * u * d2 W + d1 u * d1 W) := by
      simp only [d1_add, d1_sub, d1_mul, d1_C, d1_cube, d1_2, d1_4, d1_8, zero_mul, zero_add]
      ring
    linear_combination h - hlin
  have hI2_low : (C K1 - d1 (8 * C c2 * W - 2 * d4 W)).natDegree < 3 * m - 1 := by
    have h1 : (8 * C c2 * W).natDegree ≤ m := by
      have h8c : 8 * C c2 * W = C (8 * c2) * W := by rw [← C_8, ← C_mul]
      rw [h8c]; exact natDegree_C_mul_le _ _
    have h2 : (2 * d4 W).natDegree ≤ m := by
      have := (natDegree_2_mul_le (d4 W)).trans (natDegree_d4_le W); omega
    have hsub := natDegree_sub_le_of_le h1 h2
    have hs : (d1 (8 * C c2 * W - 2 * d4 W)).natDegree ≤ m - 1 := by
      have := natDegree_d1_le (8 * C c2 * W - 2 * d4 W); omega
    have htot : (C K1 - d1 (8 * C c2 * W - 2 * d4 W)).natDegree ≤ m - 1 :=
      natDegree_sub_le_of_le (by simp) hs
    omega
  have hc_I2 : (3 * D4 * d1 W - d1 (W ^ 3) - 4 * d1 (2 * u * d2 W + d1 u * d1 W)).coeff (3 * m - 1) = 0 := by
    rw [hI2eq, coeff_of_natDegree_lt hI2_low]
  have hc1 : (3 * D4 * d1 W).coeff (3 * m - 1) = 3 * (m : k) * D4.leadingCoeff * W.leadingCoeff := by
    have hdeg : D4.natDegree + (d1 W).natDegree = 3 * m - 1 := by
      rw [hd2m, natDegree_d1_eq hm]; omega
    rw [mul_assoc, coeff_3_mul, ← hdeg, coeff_mul_top hD4ne hW1, leadingCoeff_d1_eq hm]
    ring
  have hc2 : (d1 (W ^ 3)).coeff (3 * m - 1) = 3 * (m : k) * W.leadingCoeff ^ 3 := by
    rw [coeff_d1_pow_top hm (by omega)]
    push_cast; ring
  have hc3 : (4 * d1 (2 * u * d2 W + d1 u * d1 W)).coeff (3 * m - 1) =
      48 * (m : k) ^ 3 * u.leadingCoeff * W.leadingCoeff := by
    have hidx : 3 * m - 1 = u.natDegree + W.natDegree - 3 := by omega
    rw [coeff_4_mul, hidx, coeff_u_op (by omega) hm, ha]
    have hm1 : ((m - 1 : ℕ) : k) = (m : k) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hsum : ((2 * m + 2 + m - 2 : ℕ) : k) = 3 * (m : k) := by
      have : 2 * m + 2 + m - 2 = 3 * m := by omega
      rw [this]; push_cast; ring
    rw [hsum, hm1]
    push_cast; ring
  rw [coeff_sub, coeff_sub, hc1, hc2, hc3] at hc_I2
  have hrel1 : D4.leadingCoeff = W.leadingCoeff ^ 2 + 16 * (m : k) ^ 2 * u.leadingCoeff := by
    have hne : 3 * (m : k) * W.leadingCoeff ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))) hWlc
    apply mul_left_cancel₀ hne
    linear_combination hc_I2
  -- From MDI_32 = 4 * C K1 * W at coeff (4*m - 1): D4_0 = W_0^2 + 32*m^2*U.
  have hMDIeq : d1 (3 * D4 ^ 2) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) - 6 * W ^ 2 * d1 D4 =
      4 * C K1 * W - d1 (16 * C c2 * D4 - 4 * d4 D4) := by
    have h := S.hMDI
    unfold MDI_32 at h
    have hlin : d1 (16 * C c2 * D4 + 3 * D4 ^ 2 - 16 * u * d2 D4 - 8 * d1 u * d1 D4 - 4 * d4 D4) =
        d1 (3 * D4 ^ 2) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) + d1 (16 * C c2 * D4 - 4 * d4 D4) := by
      simp only [d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_2, d1_3, d1_4, d1_8, d1_16, zero_mul, zero_add]
      ring
    linear_combination h - hlin
  have hMDI_low : (4 * C K1 * W - d1 (16 * C c2 * D4 - 4 * d4 D4)).natDegree < 4 * m - 1 := by
    have h1 : (4 * C K1 * W).natDegree ≤ 2 * m := by
      have h4k : 4 * C K1 * W = C (4 * K1) * W := by rw [← C_4, ← C_mul]
      have : (4 * C K1 * W).natDegree ≤ m := by rw [h4k]; exact natDegree_C_mul_le _ _
      omega
    have h2 : (16 * C c2 * D4).natDegree ≤ 2 * m := by
      have h16c : 16 * C c2 * D4 = C (16 * c2) * D4 := by rw [← C_16, ← C_mul]
      rw [h16c]; exact (natDegree_C_mul_le _ _).trans (by omega)
    have h3 : (4 * d4 D4).natDegree ≤ 2 * m := by
      have := (natDegree_4_mul_le (d4 D4)).trans (natDegree_d4_le D4); omega
    have h5 := natDegree_sub_le_of_le h2 h3
    have h4 : (d1 (16 * C c2 * D4 - 4 * d4 D4)).natDegree ≤ 2 * m := by
      have := natDegree_d1_le (16 * C c2 * D4 - 4 * d4 D4); omega
    have htot : (4 * C K1 * W - d1 (16 * C c2 * D4 - 4 * d4 D4)).natDegree ≤ 2 * m :=
      natDegree_sub_le_of_le h1 h4
    omega
  have hc_MDI : (d1 (3 * D4 ^ 2) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) -
      6 * W ^ 2 * d1 D4).coeff (4 * m - 1) = 0 := by
    rw [hMDIeq, coeff_of_natDegree_lt hMDI_low]
  have hm1 : (d1 (3 * D4 ^ 2)).coeff (4 * m - 1) = 12 * (m : k) * D4.leadingCoeff ^ 2 := by
    have hidx : 4 * m - 1 = 2 * D4.natDegree - 1 := by omega
    rw [d1_mul, d1_3, zero_mul, zero_add, coeff_3_mul, hidx,
        coeff_d1_pow_top (by omega) (by omega), hd2m]
    push_cast; ring
  have hm2 : (8 * d1 (2 * u * d2 D4 + d1 u * d1 D4)).coeff (4 * m - 1) =
      384 * (m : k) ^ 3 * u.leadingCoeff * D4.leadingCoeff := by
    have hidx : 4 * m - 1 = u.natDegree + D4.natDegree - 3 := by omega
    rw [coeff_8_mul, hidx, coeff_u_op (by omega) (by omega), ha, hd2m]
    have hsub1 : ((2 * m - 1 : ℕ) : k) = 2 * (m : k) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
    have hsum : ((2 * m + 2 + 2 * m - 2 : ℕ) : k) = 4 * (m : k) := by
      have : 2 * m + 2 + 2 * m - 2 = 4 * m := by omega
      rw [this]; push_cast; ring
    rw [hsum, hsub1]
    push_cast; ring
  have hm3 : (6 * W ^ 2 * d1 D4).coeff (4 * m - 1) =
      12 * (m : k) * W.leadingCoeff ^ 2 * D4.leadingCoeff := by
    have hD41 : d1 D4 ≠ 0 := d1_ne_zero_of_natDegree_pos (by omega)
    have hdeg : (W ^ 2).natDegree + (d1 D4).natDegree = 4 * m - 1 := by
      rw [natDegree_pow W 2, natDegree_d1_eq (by omega), hd2m]; omega
    rw [mul_assoc, coeff_6_mul, ← hdeg, coeff_mul_top (pow_ne_zero 2 hW0) hD41,
        leadingCoeff_pow, leadingCoeff_d1_eq (by omega), hd2m]
    push_cast; ring
  rw [coeff_sub, coeff_sub, hm1, hm2, hm3] at hc_MDI
  have hrel2 : D4.leadingCoeff = W.leadingCoeff ^ 2 + 32 * (m : k) ^ 2 * u.leadingCoeff := by
    have hne : 12 * (m : k) * D4.leadingCoeff ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))) hD4lc
    apply mul_left_cancel₀ hne
    linear_combination hc_MDI
  have hcontra : 16 * (m : k) ^ 2 * u.leadingCoeff = 0 := by linear_combination hrel2 - hrel1
  have hne : 16 * (m : k) ^ 2 * u.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))) hU
  exact hne hcontra

/-- **Indicial-Quadratic Theorem**: For any solution of the decoupled `(4, 6)` Case II system,
the degree of `D4 = W^2 + 4 R` MUST equal the degree of `W`. -/
theorem deg_D4_eq_deg_W {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) :
    D4.natDegree = W.natDegree := by
  set m := W.natDegree
  set d := D4.natDegree
  have hm : 1 ≤ m := deg_W_pos S
  have hd : 1 ≤ d := deg_D4_pos S
  have ha : u.natDegree = 2 * m + 2 := u_deg_eq S
  have hd_lt : d < 2 * m := lt_of_le_of_ne (D4_deg_le_2m S) (not_D4_deg_eq_2m S)
  have hu0 : u ≠ 0 := u_ne_zero S
  have hW0 : W ≠ 0 := ne_zero_of_natDegree_pos hm
  have hD4ne : D4 ≠ 0 := ne_zero_of_natDegree_pos (by omega)
  have hU : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu0
  have hWlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0
  have hD4lc : D4.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hD4ne
  -- Step 1: Extract coeff (3*m - 1) from I2_4 = C K1 => W_0^2 = -16*m^2*U.
  have hI2eq : d1 (W ^ 3) + 4 * d1 (2 * u * d2 W + d1 u * d1 W) =
      3 * D4 * d1 W - C K1 + d1 (8 * C c2 * W - 2 * d4 W) := by
    have h := S.hI2
    simp only [I2_4, J2_4] at h
    have hlin : d1 (8 * C c2 * W - W ^ 3 - 8 * u * d2 W - 4 * d1 u * d1 W - 2 * d4 W) =
        d1 (8 * C c2 * W - 2 * d4 W) - d1 (W ^ 3) - 4 * d1 (2 * u * d2 W + d1 u * d1 W) := by
      simp only [d1_add, d1_sub, d1_mul, d1_C, d1_cube, d1_2, d1_4, d1_8, zero_mul, zero_add]
      ring
    linear_combination -h + hlin
  have hI2_low : (3 * D4 * d1 W - C K1 + d1 (8 * C c2 * W - 2 * d4 W)).natDegree < 3 * m - 1 := by
    have h0 : (3 * D4 * d1 W).natDegree ≤ d + m - 1 := by
      have : (3 * D4 * d1 W).natDegree ≤ d + (m - 1) := by
        rw [mul_assoc]
        exact (natDegree_3_mul_le _).trans (natDegree_mul_le_of_le le_rfl (natDegree_d1_le W))
      omega
    have h1 : (8 * C c2 * W).natDegree ≤ m := by
      have h8c : 8 * C c2 * W = C (8 * c2) * W := by rw [← C_8, ← C_mul]
      rw [h8c]; exact natDegree_C_mul_le _ _
    have h2 : (2 * d4 W).natDegree ≤ m := by
      have := (natDegree_2_mul_le (d4 W)).trans (natDegree_d4_le W); omega
    have hsub := natDegree_sub_le_of_le h1 h2
    have hs : (d1 (8 * C c2 * W - 2 * d4 W)).natDegree ≤ d + m - 1 := by
      have := natDegree_d1_le (8 * C c2 * W - 2 * d4 W); omega
    have htot : (3 * D4 * d1 W - C K1 + d1 (8 * C c2 * W - 2 * d4 W)).natDegree ≤ d + m - 1 :=
      natDegree_add_le_of_le (natDegree_sub_le_of_le h0 (by simp)) hs
    omega
  have hc_I2 : (d1 (W ^ 3) + 4 * d1 (2 * u * d2 W + d1 u * d1 W)).coeff (3 * m - 1) = 0 := by
    rw [hI2eq, coeff_of_natDegree_lt hI2_low]
  have hcW3 : (d1 (W ^ 3)).coeff (3 * m - 1) = 3 * (m : k) * W.leadingCoeff ^ 3 := by
    rw [coeff_d1_pow_top hm (by omega)]
    push_cast; ring
  have hcuW : (4 * d1 (2 * u * d2 W + d1 u * d1 W)).coeff (3 * m - 1) =
      48 * (m : k) ^ 3 * u.leadingCoeff * W.leadingCoeff := by
    have hidx : 3 * m - 1 = u.natDegree + W.natDegree - 3 := by omega
    rw [coeff_4_mul, hidx, coeff_u_op (by omega) hm, ha]
    have hm1 : ((m - 1 : ℕ) : k) = (m : k) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hsum : ((2 * m + 2 + m - 2 : ℕ) : k) = 3 * (m : k) := by
      have : 2 * m + 2 + m - 2 = 3 * m := by omega
      rw [this]; push_cast; ring
    rw [hsum, hm1]
    push_cast; ring
  rw [coeff_add, hcW3, hcuW] at hc_I2
  have hWsq : W.leadingCoeff ^ 2 = -16 * (m : k) ^ 2 * u.leadingCoeff := by
    have hne : 3 * (m : k) * W.leadingCoeff ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))) hWlc
    apply mul_left_cancel₀ hne
    linear_combination hc_I2
  -- Step 2: Extract coeff (2*m + d - 1) from MDI_32 = 4 * C K1 * W => indicial quadratic!
  have hMDIeq : 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) + 6 * W ^ 2 * d1 D4 =
      d1 (3 * D4 ^ 2 + 16 * C c2 * D4 - 4 * d4 D4) - 4 * C K1 * W := by
    have h := S.hMDI
    unfold MDI_32 at h
    have hlin : d1 (16 * C c2 * D4 + 3 * D4 ^ 2 - 16 * u * d2 D4 - 8 * d1 u * d1 D4 - 4 * d4 D4) =
        d1 (3 * D4 ^ 2 + 16 * C c2 * D4 - 4 * d4 D4) - 8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) := by
      simp only [d1_add, d1_sub, d1_mul, d1_C, d1_sq, d1_2, d1_3, d1_4, d1_8, d1_16, zero_mul, zero_add]
      ring
    linear_combination -h + hlin
  have hMDI_low : (d1 (3 * D4 ^ 2 + 16 * C c2 * D4 - 4 * d4 D4) - 4 * C K1 * W).natDegree < 2 * m + d - 1 := by
    have h1 : (3 * D4 ^ 2).natDegree ≤ 2 * d := by
      calc (3 * D4 ^ 2).natDegree ≤ (D4 ^ 2).natDegree := natDegree_3_mul_le _
        _ = 2 * d := natDegree_pow D4 2
    have h2 : (16 * C c2 * D4).natDegree ≤ 2 * d := by
      have h16c : 16 * C c2 * D4 = C (16 * c2) * D4 := by rw [← C_16, ← C_mul]
      have : (16 * C c2 * D4).natDegree ≤ d := by rw [h16c]; exact natDegree_C_mul_le _ _
      omega
    have h3 : (4 * d4 D4).natDegree ≤ 2 * d := by
      have := (natDegree_4_mul_le (d4 D4)).trans (natDegree_d4_le D4); omega
    have hsum := natDegree_sub_le_of_le (natDegree_add_le_of_le h1 h2) h3
    have hd1s : (d1 (3 * D4 ^ 2 + 16 * C c2 * D4 - 4 * d4 D4)).natDegree ≤ max (2 * d - 1) m := by
      have := natDegree_d1_le (3 * D4 ^ 2 + 16 * C c2 * D4 - 4 * d4 D4); omega
    have h4 : (4 * C K1 * W).natDegree ≤ max (2 * d - 1) m := by
      have h4k : 4 * C K1 * W = C (4 * K1) * W := by rw [← C_4, ← C_mul]
      have : (4 * C K1 * W).natDegree ≤ m := by rw [h4k]; exact natDegree_C_mul_le _ _
      omega
    have htot : (d1 (3 * D4 ^ 2 + 16 * C c2 * D4 - 4 * d4 D4) - 4 * C K1 * W).natDegree ≤
        max (2 * d - 1) m :=
      natDegree_sub_le_of_le hd1s h4
    omega
  have hc_MDI : (8 * d1 (2 * u * d2 D4 + d1 u * d1 D4) + 6 * W ^ 2 * d1 D4).coeff (2 * m + d - 1) = 0 := by
    rw [hMDIeq, coeff_of_natDegree_lt hMDI_low]
  have hm1 : (8 * d1 (2 * u * d2 D4 + d1 u * d1 D4)).coeff (2 * m + d - 1) =
      8 * (2 * (m : k) + (d : k)) * (d : k) * (2 * (d : k) + 2 * (m : k)) *
      u.leadingCoeff * D4.leadingCoeff := by
    have hidx : 2 * m + d - 1 = u.natDegree + D4.natDegree - 3 := by omega
    rw [coeff_8_mul, hidx, coeff_u_op (by omega) hd, ha]
    have hd1 : ((d - 1 : ℕ) : k) = (d : k) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    have hsum : ((2 * m + 2 + d - 2 : ℕ) : k) = 2 * (m : k) + (d : k) := by
      have : 2 * m + 2 + d - 2 = 2 * m + d := by omega
      rw [this]; push_cast; ring
    rw [hsum, hd1]
    push_cast; ring
  have hm2 : (6 * W ^ 2 * d1 D4).coeff (2 * m + d - 1) =
      6 * (d : k) * W.leadingCoeff ^ 2 * D4.leadingCoeff := by
    have hD41 : d1 D4 ≠ 0 := d1_ne_zero_of_natDegree_pos hd
    have hdeg : (W ^ 2).natDegree + (d1 D4).natDegree = 2 * m + d - 1 := by
      rw [natDegree_pow W 2, natDegree_d1_eq hd]; omega
    rw [mul_assoc, coeff_6_mul, ← hdeg, coeff_mul_top (pow_ne_zero 2 hW0) hD41,
        leadingCoeff_pow, leadingCoeff_d1_eq hd]
    ring
  rw [coeff_add, hm1, hm2, hWsq] at hc_MDI
  -- Indicial quadratic: 16 * d * U * D4_0 * (d - m) * (d + 4*m) = 0!
  have hind : 16 * (d : k) * u.leadingCoeff * D4.leadingCoeff *
      ((d : k) - (m : k)) * ((d : k) + 4 * (m : k)) = 0 := by
    linear_combination hc_MDI
  have h16 : (16 : k) ≠ 0 := by norm_num
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd4m : (d : k) + 4 * (m : k) ≠ 0 := by
    have : (d : k) + 4 * (m : k) = ((d + 4 * m : ℕ) : k) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  have hpref : 16 * (d : k) * u.leadingCoeff * D4.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h16 hd_ne) hU) hD4lc
  have hdm : (d : k) - (m : k) = 0 := by
    rcases mul_eq_zero.mp hind with hleft | hr
    · rcases mul_eq_zero.mp hleft with hp | hsub
      · exact absurd hp hpref
      · exact hsub
    · exact absurd hr hd4m
  exact Nat.cast_injective (sub_eq_zero.mp hdm)

/-- **Constant-Shift Kill**: No solution of `Case2System` exists over any field `k` of char 0. -/
theorem no_case2_system {u W D4 R : k[X]} {c2 K1 K2 K3 : k}
    (S : Case2System u W D4 R c2 K1 K2 K3) : False := by
  set m := W.natDegree
  have hm : 1 ≤ m := deg_W_pos S
  have hdm : D4.natDegree = m := deg_D4_eq_deg_W S
  have hW0 : W ≠ 0 := ne_zero_of_natDegree_pos hm
  have hWlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW0
  -- Choose α = -D4_0 / (2 * W_0) to annihilate the degree-m term of D4' = (W + C α)^2 + 4 R.
  set α : k := -(D4.leadingCoeff) / (2 * W.leadingCoeff)
  have S' := S.shift α
  have hW'deg : (W + C α).natDegree = m :=
    natDegree_add_eq_left_of_natDegree_lt (by simp; omega)
  have hD4'eq : (W + C α) ^ 2 + 4 * R = D4 + C (2 * α) * W + C (α ^ 2) := by
    rw [S.hD4, map_mul, C_2, map_pow]; ring
  have hD4'coeff : ((W + C α) ^ 2 + 4 * R).coeff m = 0 := by
    rw [hD4'eq, coeff_add, coeff_add, coeff_C_mul, coeff_C]
    have hm0 : m ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hm0), add_zero]
    change D4.coeff m + (2 * α) * W.coeff m = 0
    have hcD : D4.coeff m = D4.leadingCoeff := by rw [← hdm, leadingCoeff]
    have hcW : W.coeff m = W.leadingCoeff := rfl
    rw [hcD, hcW]
    have h2W : 2 * W.leadingCoeff ≠ 0 := mul_ne_zero (by norm_num) hWlc
    have hα : 2 * α * W.leadingCoeff = -D4.leadingCoeff := by
      dsimp only [α]
      field_simp [h2W]
    linear_combination hα
  have hD4'deg : ((W + C α) ^ 2 + 4 * R).natDegree = m := by
    rw [deg_D4_eq_deg_W S', hW'deg]
  have hD4'ne : (W + C α) ^ 2 + 4 * R ≠ 0 :=
    ne_zero_of_natDegree_pos (by omega)
  have hlc_ne : ((W + C α) ^ 2 + 4 * R).coeff m ≠ 0 := by
    rw [← hD4'deg]
    exact leadingCoeff_ne_zero.mpr hD4'ne
  exact hlc_ne hD4'coeff

/-! ## Section 5: Main Theorems Directly from the Weyl-Algebra Commutator `[Q, P] = 1` -/

/-- **Main Theorem (Cleared-Denominator Form)**:
There do NOT exist `u, w, V ∈ k[X]` and `c₂ ∈ k` such that `[Q8_46 u w V c2, P_46 u w V] = 8`
in `A₁(k)`. -/
theorem no_monic_4_6_case2_cleared (u w V : k[X]) (c2 : k)
    (hcomm : ∀ j, pdoComm 6 (Q8_46 u w V c2) (P_46 u w V) j = if j = 0 then 8 else 0) :
    False := by
  obtain ⟨W, hW⟩ := exists_antideriv w
  set R : k[X] := V - C (2⁻¹ : k) * d2 W
  have hV : V = R + C (2⁻¹ : k) * d2 W := by dsimp only [R]; ring
  set D4 : k[X] := W ^ 2 + 4 * R
  have hcomm2 : ∀ j, pdoComm 6 (Q8_WR u W R c2) (P2_WR u W R) j = if j = 0 then 16 else 0 := by
    intro j
    have hP : P2_WR u W R = fun i => C (2 : k) * P_46 u w V i := by
      funext i; rw [P2_WR_eq, hW, ← hV]
    have hQ : Q8_WR u W R c2 = Q8_46 u w V c2 := by
      funext i; rw [Q8_WR_eq, hW, ← hV]
    rw [hQ, hP, pdoComm_scale_right, hcomm j]
    split_ifs
    · rw [C_2]; norm_num
    · rw [mul_zero]
  -- First integral I2_4 = C K1 from [Q8, P2]_2 = 0
  have hdI2 : d1 (I2_4 u W D4 c2) = 0 := by
    have h2 := comm_Q8_P2_2 u W R c2
    rw [hcomm2 2] at h2
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h2
    have h4 : (4 : k[X]) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h2.symm).resolve_left h4
  obtain ⟨K1, hI2⟩ := eq_C_of_d1_eq_zero hdI2
  -- Master Differential Identity MDI_32 = 4 * C K1 * W from [Q8, P2]_1 = 0
  have hMDI : MDI_32 u W D4 c2 = 4 * C K1 * W := by
    have h1 := comm_Q8_P2_1 u W R c2
    rw [hcomm2 1, hcomm2 2] at h1
    simp only [one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, d1_zero, sub_zero] at h1
    rw [show W ^ 2 + 4 * R = D4 from rfl, hI2, d2, d1_C, d1_zero, mul_zero, add_zero] at h1
    linear_combination -h1
  -- Second integral I1_8 = C K2 from 4 * d1 I1_8 = MDI_32 - 4 * W * I2_4 = 0
  have hdI1 : d1 (I1_8 u W R c2) = 0 := by
    have h := d1_I1_8_eq u W R c2
    rw [show W ^ 2 + 4 * R = D4 from rfl, hMDI, hI2] at h
    have h0 : 4 * d1 (I1_8 u W R c2) = 0 := by linear_combination h
    have h4 : (4 : k[X]) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h0).resolve_left h4
  obtain ⟨K2, hI1⟩ := eq_C_of_d1_eq_zero hdI1
  -- Third integral I0_8 = 8 * X + C K1 * u + C K3 from [Q8, P2]_0 = 16
  have hdI0 : d1 (I0_8 W D4 - (8 * X + C K1 * u)) = 0 := by
    have h0 := comm_Q8_P2_0 u W R c2
    rw [hcomm2 0, hcomm2 1, hcomm2 2] at h0
    simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, d1_zero, d2, mul_zero, sub_zero, add_zero] at h0
    rw [show W ^ 2 + 4 * R = D4 from rfl, hI2] at h0
    have hdiff : 8 * d1 (I0_8 W D4 - (8 * X + C K1 * u)) = 0 := by
      simp only [d1_sub, d1_add, d1_mul, d1_8, d1_X, d1_C, zero_mul, zero_add, mul_one]
      linear_combination -h0
    have h8 : (8 : k[X]) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hdiff).resolve_left h8
  obtain ⟨K3, hK3⟩ := eq_C_of_d1_eq_zero hdI0
  have hI0 : I0_8 W D4 = 8 * X + C K1 * u + C K3 := by linear_combination hK3
  exact no_case2_system ⟨rfl, hI2, hMDI, hI1, hI0⟩

/-- **Main Theorem (Monic Non-Coprime (4, 6) Case II in `A₁(k)`)**:
Over any field `k` of characteristic 0, there do NOT exist polynomials `u, w, V ∈ k[X]`
and a scalar `c₂ ∈ k` such that the monic order-4 and order-6 differential operators
`P = (∂² + u)² + w ∂ + V` and `Q = (P^{3/2})_+ + c₂ (P^{1/2})_+` satisfy `[Q, P] = 1`
in the first Weyl algebra `A₁(k)`. -/
theorem no_monic_4_6_case2 (u w V : k[X]) (c2 : k)
    (hcomm : ∀ j, pdoComm 6 (Q_46 u w V c2) (P_46 u w V) j = if j = 0 then 1 else 0) :
    False := by
  apply no_monic_4_6_case2_cleared u w V c2
  intro j
  have h8 : (C (8 : k)) * C (8⁻¹ : k) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hQ : Q8_46 u w V c2 = fun i => C (8 : k) * Q_46 u w V c2 i := by
    funext i
    simp only [Q_46, ← mul_assoc, h8, one_mul]
  rw [hQ, pdoComm_scale_left, hcomm j]
  split_ifs
  · rw [mul_one, C_8]
  · rw [mul_zero]

#print axioms no_monic_4_6_case2

end Monic46Case2
