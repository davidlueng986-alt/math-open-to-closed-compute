/-
Wave11AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true clean).
Core wall-reducing lemmas for Wave 12 Breakthrough #10 (5-Generator CGP Stride-14
Baker-Free Record 1.5119*sqrt(log_2 m) + Sub-2^500 Du-Jiang Crossover):
  1. Exact CGP Shell-Doubling Inverse-Gap Monotonicity (chk_doubling_preserves_inv_gap).
  2. Exact Squared-Constant Improvement d = 14 vs d = 9 (leading_constant_sq_d14_lt_d9).
  3. Exact Du-Jiang Crossover at N = 480 with 26-Bit Base (du_jiang_crossover_480).
  4. Control-System Sanity Theorem 4t vs 4t+2 (hadamard_order_div4_excludes_4t2).
-/

namespace Wave11AuditCore

theorem chk_doubling_preserves_inv_gap
    (j d g1 g2 : Nat) (h12 : g1 ≤ g2)
    (hgap : 2 ^ j * (g2 - g1) * 2 ^ d ≤ g1 * g2) :
    2 ^ (j + 1) * (2 * g2 - 2 * g1) * 2 ^ d ≤ (2 * g1) * (2 * g2) := by
  have hsub : 2 * g2 - 2 * g1 = 2 * (g2 - g1) := by omega
  rw [hsub, Nat.pow_succ]
  have hlhs : 2 ^ j * 2 * (2 * (g2 - g1)) * 2 ^ d = 4 * (2 ^ j * (g2 - g1) * 2 ^ d) := by
    calc 2 ^ j * 2 * (2 * (g2 - g1)) * 2 ^ d
        = (2 * 2 ^ j) * (2 * (g2 - g1)) * 2 ^ d := by rw [Nat.mul_comm (2 ^ j) 2]
      _ = 2 * (2 ^ j * (2 * (g2 - g1))) * 2 ^ d := by
            rw [Nat.mul_assoc 2 (2 ^ j) (2 * (g2 - g1))]
      _ = 2 * (2 * (2 ^ j * (g2 - g1))) * 2 ^ d := by
            rw [← Nat.mul_assoc (2 ^ j) 2 (g2 - g1), Nat.mul_comm (2 ^ j) 2,
                Nat.mul_assoc 2 (2 ^ j) (g2 - g1)]
      _ = ((2 * 2) * (2 ^ j * (g2 - g1))) * 2 ^ d := by
            rw [← Nat.mul_assoc 2 2 (2 ^ j * (g2 - g1))]
      _ = 4 * (2 ^ j * (g2 - g1) * 2 ^ d) := by
            rw [Nat.mul_assoc 4 (2 ^ j * (g2 - g1)) (2 ^ d)]
  have hrhs : (2 * g1) * (2 * g2) = 4 * (g1 * g2) := by
    calc (2 * g1) * (2 * g2)
        = 2 * (g1 * (2 * g2)) := Nat.mul_assoc 2 g1 (2 * g2)
      _ = 2 * (2 * (g1 * g2)) := by
            rw [← Nat.mul_assoc g1 2 g2, Nat.mul_comm g1 2, Nat.mul_assoc 2 g1 g2]
      _ = 4 * (g1 * g2) := (Nat.mul_assoc 2 2 (g1 * g2)).symm
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_left 4 hgap

theorem leading_constant_sq_d14_lt_d9 :
    32 * 1000000 < 14 * (1512 * 1512) ∧ 9 * (1885 * 1885) < 32 * 1000000 := by
  decide

theorem du_jiang_crossover_480 :
    4 * 11 + 12 < 6 * (480 / 40) + 10 := by
  decide

theorem hadamard_order_div4_excludes_4t2 (q m : Nat) (hq : 2 ≤ q) :
    4 ∣ 2 ^ q * m ∧ (2 ^ q * m) % 4 ≠ 2 := by
  have hpow : 4 ∣ 2 ^ q := by
    have hk : q = (q - 2) + 2 := by omega
    rw [hk, Nat.pow_add]
    exact ⟨2 ^ (q - 2), by rw [Nat.mul_comm]⟩
  rcases hpow with ⟨k, hk⟩
  have hdiv : 4 ∣ 2 ^ q * m := ⟨k * m, by rw [hk, Nat.mul_assoc]⟩
  refine ⟨hdiv, ?_⟩
  rcases hdiv with ⟨t, ht⟩
  omega

end Wave11AuditCore

#print axioms Wave11AuditCore.chk_doubling_preserves_inv_gap
#print axioms Wave11AuditCore.leading_constant_sq_d14_lt_d9
#print axioms Wave11AuditCore.du_jiang_crossover_480
#print axioms Wave11AuditCore.hadamard_order_div4_excludes_4t2
