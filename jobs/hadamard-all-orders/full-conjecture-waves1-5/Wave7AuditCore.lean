/-
Wave7AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true clean).
Core wall-reducing lemmas for Breakthrough #7 (q(m) = O(sqrt(log m / log log m))):
  1. Exact Shifted-Interval Sumset Gap Bridging Lemma (shifted_interval_gap_bridge).
  2. Exact Shell-Skipping Bit-Budget Bound (shell_skip_sum_closed_form, shell_skip_budget_bound).
  3. Exact Hurwitz-Radon Linear-in-k Lower Bound (hurwitz_radon_linear_lower_bound).
-/

namespace Wave7AuditCore

/-! ### 1. Exact Shifted-Interval Sumset Gap Bridging Lemma -/

theorem shifted_interval_gap_bridge (A B : Int → Prop) (a0 a1 b0 b1 d1 d2 : Int)
    (hA_top : A a1)
    (hA_cov : ∀ y : Int, a0 ≤ y → y ≤ a1 → ∃ a : Int, A a ∧ a ≤ y ∧ y - a ≤ d1)
    (hB_cov : ∀ z : Int, b0 ≤ z → z ≤ b1 → ∃ b : Int, B b ∧ b ≤ z ∧ z - b ≤ d2)
    (hbridge : d1 ≤ b1 - b0) :
    ∀ x : Int, a0 + b0 ≤ x → x ≤ a1 + b1 →
      ∃ a b : Int, A a ∧ B b ∧ a + b ≤ x ∧ x - (a + b) ≤ d2 := by
  intro x hlo hhi
  have hdec : x - b0 ≤ a1 ∨ a1 < x - b0 := by omega
  rcases hdec with hle | hgt
  · rcases hA_cov (x - b0) (by omega) hle with ⟨a, hAa, ha_le, ha_gap⟩
    rcases hB_cov (x - a) (by omega) (by omega) with ⟨b, hBb, hb_le, hb_gap⟩
    exact ⟨a, b, hAa, hBb, by omega, by omega⟩
  · rcases hB_cov (x - a1) (by omega) (by omega) with ⟨b, hBb, hb_le, hb_gap⟩
    exact ⟨a1, b, hA_top, hBb, by omega, by omega⟩

/-! ### 2. Exact Shell-Skipping Bit-Budget Bound -/

def skipShellSum (j1 step : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => skipShellSum j1 step s + (j1 + s * step)

theorem shell_skip_sum_closed_form (j1 step s : Nat) :
    2 * skipShellSum j1 step s = 2 * s * j1 + s * (s - 1) * step := by
  induction s with
  | zero =>
    simp [skipShellSum]
  | succ k ih =>
    simp only [skipShellSum, Nat.add_sub_cancel]
    have h1 : 2 * (skipShellSum j1 step k + (j1 + k * step)) =
        2 * skipShellSum j1 step k + 2 * j1 + 2 * (k * step) := by
      omega
    rw [h1, ih]
    have h2 : 2 * (k + 1) * j1 = 2 * k * j1 + 2 * j1 := by
      rw [Nat.mul_add, Nat.add_mul]
    have h3 : (k + 1) * k * step = k * (k - 1) * step + 2 * (k * step) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hkm : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        rw [hkm, Nat.add_mul, Nat.mul_assoc 2 (m + 1) step]
    rw [h2, h3]
    omega

theorem shell_skip_budget_bound (j1 step s L : Nat)
    (hfit : j1 + (s - 1) * step ≤ L) :
    2 * skipShellSum j1 step s ≤ s * (j1 + L) := by
  rw [shell_skip_sum_closed_form]
  have h1 : 2 * s * j1 + s * (s - 1) * step = s * (j1 + (j1 + (s - 1) * step)) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
    have hc : 2 * s * j1 = s * j1 + s * j1 := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 (s * j1), Nat.mul_two]
    omega
  rw [h1]
  exact Nat.mul_le_mul_left s (by omega)

/-! ### 3. Exact Hurwitz-Radon Linear-in-k Lower Bound -/

theorem hurwitz_radon_linear_lower_bound (k q : Int)
    (hhr : 4 * k + 1 ≤ 2 * q + 2) :
    2 * k ≤ q + 1 := by
  omega

end Wave7AuditCore

#print axioms Wave7AuditCore.shifted_interval_gap_bridge
#print axioms Wave7AuditCore.shell_skip_sum_closed_form
#print axioms Wave7AuditCore.shell_skip_budget_bound
#print axioms Wave7AuditCore.hurwitz_radon_linear_lower_bound
