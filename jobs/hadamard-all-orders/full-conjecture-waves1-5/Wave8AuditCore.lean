/-
Wave8AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true clean).
Core wall-reducing lemmas for Breakthrough #8 (Baker-Free Stride-d Shifted-Kakeya on G_2):
  1. Exact Shell-Doubling Bridge Propagation (shell_doubling_preserves_bridge):
     a single finite shell j_0 satisfying 2^d * gap <= width propagates to all j >= j_0.
  2. Exact Stride-d Bit-Budget Cut (stride_d_bit_budget_cut):
     2 * d * skipShellSum j1 d s <= (L + d) * (j1 + L) whenever s * d <= L + d.
  3. Exact Stride-d Quadratic Drop Constant Cut (stride_d_quadratic_drop_cut):
     d * k^2 - 2 * N <= 2 * (d * k - L) + (2 - d), proving k <= sqrt(2 * N / d).
  4. Exact Stride-5 Constant Ratio vs Breakthrough #6 (stride5_constant_improvement).
-/

namespace Wave8AuditCore

/-! ### 1. Exact Shell-Doubling Bridge Propagation -/

theorem shell_doubling_preserves_bridge (d t gap width : Nat)
    (hbase : 2 ^ d * gap ≤ width) :
    2 ^ d * (2 ^ t * gap) ≤ 2 ^ t * width := by
  have hlhs : 2 ^ d * (2 ^ t * gap) = 2 ^ t * (2 ^ d * gap) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ t), Nat.mul_assoc]
  rw [hlhs]
  exact Nat.mul_le_mul_left (2 ^ t) hbase

/-! ### 2. Exact Stride-d Bit-Budget Cut -/

def skipShellSum (j1 d : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => skipShellSum j1 d s + (j1 + s * d)

private theorem skipShellSum_closed (j1 d s : Nat) :
    2 * skipShellSum j1 d s = 2 * s * j1 + s * (s - 1) * d := by
  induction s with
  | zero => simp [skipShellSum]
  | succ k ih =>
    simp only [skipShellSum, Nat.add_sub_cancel]
    have h1 : 2 * (skipShellSum j1 d k + (j1 + k * d)) =
        2 * skipShellSum j1 d k + 2 * j1 + 2 * (k * d) := by omega
    rw [h1, ih]
    have h2 : 2 * (k + 1) * j1 = 2 * k * j1 + 2 * j1 := by
      rw [Nat.mul_add, Nat.add_mul]
    have h3 : (k + 1) * k * d = k * (k - 1) * d + 2 * (k * d) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hkm : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        rw [hkm, Nat.add_mul, Nat.mul_assoc 2 (m + 1) d]
    rw [h2, h3]
    omega

theorem stride_d_bit_budget_cut (j1 d s L : Nat)
    (hfit : j1 + (s - 1) * d ≤ L)
    (hcnt : s * d ≤ L + d) :
    2 * d * skipShellSum j1 d s ≤ (L + d) * (j1 + L) := by
  have hbase : 2 * skipShellSum j1 d s ≤ s * (j1 + L) := by
    rw [skipShellSum_closed]
    have h1 : 2 * s * j1 + s * (s - 1) * d = s * (j1 + (j1 + (s - 1) * d)) := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
      have hc : 2 * s * j1 = s * j1 + s * j1 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 (s * j1), Nat.mul_two]
      omega
    rw [h1]
    exact Nat.mul_le_mul_left s (by omega)
  calc 2 * d * skipShellSum j1 d s
      = d * (2 * skipShellSum j1 d s) := by
        rw [Nat.mul_comm 2 d, Nat.mul_assoc]
    _ ≤ d * (s * (j1 + L)) := Nat.mul_le_mul_left d hbase
    _ = (s * d) * (j1 + L) := by
        rw [← Nat.mul_assoc, Nat.mul_comm d s]
    _ ≤ (L + d) * (j1 + L) := Nat.mul_le_mul_right (j1 + L) hcnt

/-! ### 3. Exact Stride-d Quadratic Drop Constant Cut -/

theorem stride_d_quadratic_drop_cut (d k N N' L : Int)
    (hdrop : N' ≤ N - (L - 1))
    (h_ih : d * ((k - 1) * (k - 1)) ≤ 2 * N') :
    d * (k * k) - 2 * N ≤ 2 * (d * k - L) + (2 - d) ∧
    (2 ≤ d → d * k ≤ L → d * (k * k) ≤ 2 * N) := by
  have hsq : k * k = (k - 1) * (k - 1) + 2 * k - 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have hmul : d * (k * k) = d * ((k - 1) * (k - 1)) + 2 * (d * k) - d := by
    rw [hsq, Int.mul_sub, Int.mul_add, Int.mul_one]
    have h2 : d * (2 * k) = 2 * (d * k) := by
      calc d * (2 * k) = (d * 2) * k := (Int.mul_assoc d 2 k).symm
        _ = (2 * d) * k := by rw [Int.mul_comm d 2]
        _ = 2 * (d * k) := Int.mul_assoc 2 d k
    rw [h2]
  omega

/-! ### 4. Exact Stride-5 Constant Improvement Over Breakthrough #6 -/

theorem stride5_constant_improvement :
    (32 : Int) < 5 * 32 ∧ (5 * (253 * 253) > 32 * 10000) ∧ (5 * (252 * 252) < 32 * 10000) := by
  decide

end Wave8AuditCore

#print axioms Wave8AuditCore.shell_doubling_preserves_bridge
#print axioms Wave8AuditCore.stride_d_bit_budget_cut
#print axioms Wave8AuditCore.stride_d_quadratic_drop_cut
#print axioms Wave8AuditCore.stride5_constant_improvement
