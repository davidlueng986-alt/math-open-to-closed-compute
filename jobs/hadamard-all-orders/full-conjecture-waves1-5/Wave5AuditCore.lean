/-
Wave5AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true).
Core wall-reducing lemmas from Wave 5:
  1. Exact Second-Difference Linear Cancellation: (a + 2)*c - 2*(a + 1)*c + a*c = 0.
  2. Exact Odd-Preserving Greedy Subtraction: odd m minus even t <= m is odd.
  3. Exact Turyn 2x2 Real Morphism Spectral Isometry:
     E_1 E_1^T = 2*I_2, E_i E_i^T = 2*I_2, E_1 E_i^T + E_i E_1^T = 0,
     and (a*E_1 + b*E_i)(a*E_1 + b*E_i)^T = 2*(a^2 + b^2)*I_2.
-/

namespace Wave5AuditCore

/-! ### 1. Exact Second-Difference Linear Cancellation -/

theorem second_diff_linear_cancel (a c : Int) :
    (a + 2) * c - 2 * ((a + 1) * c) + a * c = 0 := by
  rw [Int.add_mul, Int.add_mul, Int.one_mul]
  omega

/-! ### 2. Exact Odd-Preserving Greedy Subtraction -/

theorem odd_sub_even_odd (m t : Nat) (hm : m % 2 = 1) (ht : t % 2 = 0) (hle : t ≤ m) :
    (m - t) % 2 = 1 := by
  omega

theorem odd_sub_even_odd_int (m t : Int) (hm : m % 2 = 1) (ht : t % 2 = 0) :
    (m - t) % 2 = 1 := by
  omega

/-! ### 3. Exact Turyn 2x2 Real Morphism Spectral Isometry -/

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq

def mat2Add (X Y : Mat2) : Mat2 :=
  ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩

def mat2Scale (s : Int) (X : Mat2) : Mat2 :=
  ⟨s * X.a11, s * X.a12, s * X.a21, s * X.a22⟩

def mat2Transpose (X : Mat2) : Mat2 :=
  ⟨X.a11, X.a21, X.a12, X.a22⟩

def mat2Mul (X Y : Mat2) : Mat2 :=
  ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩

def E1 : Mat2 := ⟨1, 1, 1, -1⟩
def Ei : Mat2 := ⟨1, -1, -1, -1⟩
def I2 : Mat2 := ⟨1, 0, 0, 1⟩
def Z2 : Mat2 := ⟨0, 0, 0, 0⟩

theorem turyn_2x2_morphism_isometry :
    mat2Mul E1 (mat2Transpose E1) = mat2Scale 2 I2 ∧
    mat2Mul Ei (mat2Transpose Ei) = mat2Scale 2 I2 ∧
    mat2Add (mat2Mul E1 (mat2Transpose Ei)) (mat2Mul Ei (mat2Transpose E1)) = Z2 := by
  decide

theorem turyn_2x2_general_norm_isometry (a b : Int) :
    let M := mat2Add (mat2Scale a E1) (mat2Scale b Ei)
    mat2Mul M (mat2Transpose M) = mat2Scale (2 * (a * a + b * b)) I2 := by
  dsimp only [mat2Add, mat2Scale, mat2Transpose, mat2Mul, E1, Ei, I2]
  have h1 : (a * 1 + b * 1) * (a * 1 + b * 1) + (a * 1 + b * (-1)) * (a * 1 + b * (-1)) =
      2 * (a * a + b * b) * 1 := by
    have ha : a * 1 + b * 1 = a + b := by omega
    have hb : a * 1 + b * (-1) = a - b := by omega
    rw [ha, hb, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    rw [hc]
    omega
  have h2 : (a * 1 + b * 1) * (a * 1 + b * (-1)) + (a * 1 + b * (-1)) * (a * (-1) + b * (-1)) =
      2 * (a * a + b * b) * 0 := by
    have ha : a * 1 + b * 1 = a + b := by omega
    have hb : a * 1 + b * (-1) = a - b := by omega
    have hc : a * (-1) + b * (-1) = -(a + b) := by omega
    rw [ha, hb, hc, Int.mul_neg, Int.mul_comm (a - b) (a + b), Int.mul_zero]
    omega
  have h3 : (a * 1 + b * (-1)) * (a * 1 + b * 1) + (a * (-1) + b * (-1)) * (a * 1 + b * (-1)) =
      2 * (a * a + b * b) * 0 := by
    have ha : a * 1 + b * 1 = a + b := by omega
    have hb : a * 1 + b * (-1) = a - b := by omega
    have hc : a * (-1) + b * (-1) = -(a + b) := by omega
    rw [ha, hb, hc, Int.neg_mul, Int.mul_comm (a - b) (a + b), Int.mul_zero]
    omega
  have h4 : (a * 1 + b * (-1)) * (a * 1 + b * (-1)) + (a * (-1) + b * (-1)) * (a * (-1) + b * (-1)) =
      2 * (a * a + b * b) * 1 := by
    have hb : a * 1 + b * (-1) = a - b := by omega
    have hc : a * (-1) + b * (-1) = -(a + b) := by omega
    rw [hb, hc, Int.neg_mul_neg, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : b * a = a * b := Int.mul_comm b a
    rw [hcomm]
    omega
  rw [h1, h2, h3, h4]

end Wave5AuditCore

#print axioms Wave5AuditCore.second_diff_linear_cancel
#print axioms Wave5AuditCore.odd_sub_even_odd
#print axioms Wave5AuditCore.odd_sub_even_odd_int
#print axioms Wave5AuditCore.turyn_2x2_morphism_isometry
#print axioms Wave5AuditCore.turyn_2x2_general_norm_isometry
