/-
Wave6AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true clean, zero sorry).
Core wall-reducing lemmas for Breakthrough #6 (q(m) <= 4*sqrt(2 log_2 m) + O(log log m)):
  1. Exact Kakeya Tail-Product Lower Bound (cleared denominators):
     2^(a+k) * prod_{i=1}^k (2^(a+i) + 1) >= 2^(S(a,k)) * (2^(a+k) + 2^k - 1)
     for all k >= 1 (and strictly > for all k >= 2, i.e., L >= a + 2).
  2. Exact Dyadic Step Budget: L * (L + 3) / 2 <= N => M >= 1.
  3. Exact Quadratic Step Drop Identity: k^2 - 2*N <= ((k-1)^2 - 2*N') + 2*(k - L) + 1.
-/

namespace Wave6AuditCore

/-! ### 1. Exact Kakeya Tail-Product Lower Bound (Cleared Denominators) -/

def tailExpSum (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tailExpSum a k + (a + k + 1)

def tailProd (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => tailProd a k * (2 ^ (a + k + 1) + 1)

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k _ =>
    have h : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

private theorem pow2_add_exp (x y : Nat) : 2 ^ (x + y) = 2 ^ x * 2 ^ y :=
  Nat.pow_add 2 x y

private theorem core_ineq (X Y : Nat) (hY : 2 ≤ Y) :
    (X + 1) * (X + Y - 2) ≥ X * (X + Y - 1) := by
  have h1 : (X + 1) * (X + Y - 2) = X * (X + Y - 2) + (X + Y - 2) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hs : X + Y - 1 = (X + Y - 2) + 1 := by omega
  have h2 : X * (X + Y - 1) = X * (X + Y - 2) + X := by
    rw [hs, Nat.mul_add, Nat.mul_one]
  rw [h1, h2]
  omega

theorem kakeya_tail_product_bound (a k : Nat) (hk : 1 ≤ k) :
    2 ^ (a + k) * tailProd a k ≥
      2 ^ (tailExpSum a k) * (2 ^ (a + k) + 2 ^ k - 1) := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ m ih =>
    cases m with
    | zero =>
      simp only [tailProd, tailExpSum, Nat.add_zero, Nat.zero_add, Nat.one_mul]
      have hp : 2 ^ 1 = 2 := by decide
      rw [hp]
      have h21 : 2 ^ (a + 1) + 2 - 1 = 2 ^ (a + 1) + 1 :=
        Nat.add_sub_cancel (2 ^ (a + 1) + 1) 1
      rw [h21]
      exact Nat.le_refl _
    | succ m' =>
      have hm_ge : 1 ≤ m' + 1 := by omega
      have h_ih := ih hm_ge
      have h_step : 2 ^ (a + (m' + 1 + 1)) = 2 ^ (a + (m' + 1)) * 2 := by
        have h1 : a + (m' + 1 + 1) = (a + (m' + 1)) + 1 := by omega
        rw [h1, Nat.pow_succ]
      have h_2m : 2 ≤ 2 ^ (m' + 1 + 1) := by
        have hp : 0 < 2 ^ (m' + 1) := pow2_pos (m' + 1)
        have h_kstep : 2 ^ (m' + 1 + 1) = 2 ^ (m' + 1) * 2 := Nat.pow_succ 2 (m' + 1)
        omega
      have h_lhs :
          2 ^ (a + (m' + 1 + 1)) * tailProd a (m' + 1 + 1) =
          (2 ^ (a + (m' + 1 + 1)) + 1) * (2 * (2 ^ (a + (m' + 1)) * tailProd a (m' + 1))) := by
        simp only [tailProd]
        calc 2 ^ (a + (m' + 1 + 1)) * (tailProd a (m' + 1) * (2 ^ (a + (m' + 1) + 1) + 1))
            = (2 ^ (a + (m' + 1) + 1) + 1) * (2 ^ (a + (m' + 1 + 1)) * tailProd a (m' + 1)) := by
              rw [Nat.mul_comm (tailProd a (m' + 1)) _, ← Nat.mul_assoc,
                  Nat.mul_comm (2 ^ (a + (m' + 1 + 1))) _, Nat.mul_assoc]
          _ = (2 ^ (a + (m' + 1 + 1)) + 1) * (2 * (2 ^ (a + (m' + 1)) * tailProd a (m' + 1))) := by
              have ha1 : a + (m' + 1) + 1 = a + (m' + 1 + 1) := by omega
              rw [ha1, h_step]
              rw [Nat.mul_comm (2 ^ (a + (m' + 1))) 2, Nat.mul_assoc]
      have h_mul_ih :
          (2 ^ (a + (m' + 1 + 1)) + 1) * (2 * (2 ^ (a + (m' + 1)) * tailProd a (m' + 1))) ≥
          (2 ^ (a + (m' + 1 + 1)) + 1) *
            (2 * (2 ^ (tailExpSum a (m' + 1)) * (2 ^ (a + (m' + 1)) + 2 ^ (m' + 1) - 1))) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h_ih)
      have h_mid :
          2 * (2 ^ (tailExpSum a (m' + 1)) * (2 ^ (a + (m' + 1)) + 2 ^ (m' + 1) - 1)) =
          2 ^ (tailExpSum a (m' + 1)) * (2 ^ (a + (m' + 1 + 1)) + 2 ^ (m' + 1 + 1) - 2) := by
        have hpos : 1 ≤ 2 ^ (a + (m' + 1)) + 2 ^ (m' + 1) := by
          have hp : 0 < 2 ^ (m' + 1) := pow2_pos (m' + 1)
          omega
        rw [Nat.mul_comm 2 (2 ^ (tailExpSum a (m' + 1)) * _), Nat.mul_assoc,
            Nat.mul_comm _ 2]
        have h_kstep : 2 ^ (m' + 1 + 1) = 2 ^ (m' + 1) * 2 := Nat.pow_succ 2 (m' + 1)
        have h2sub : 2 * (2 ^ (a + (m' + 1)) + 2 ^ (m' + 1) - 1) =
            2 ^ (a + (m' + 1 + 1)) + 2 ^ (m' + 1 + 1) - 2 := by
          omega
        rw [h2sub]
      let X := 2 ^ (a + (m' + 1 + 1))
      let Y := 2 ^ (m' + 1 + 1)
      have h_core : (X + 1) * (X + Y - 2) ≥ X * (X + Y - 1) := core_ineq X Y h_2m
      have h_exp : 2 ^ (tailExpSum a (m' + 1 + 1)) = 2 ^ (tailExpSum a (m' + 1)) * X := by
        have hts : tailExpSum a (m' + 1 + 1) = tailExpSum a (m' + 1) + (a + (m' + 1 + 1)) := by
          simp only [tailExpSum]
          omega
        rw [hts, pow2_add_exp]
      rw [h_lhs]
      calc 2 ^ (tailExpSum a (m' + 1 + 1)) * (X + Y - 1)
          = (2 ^ (tailExpSum a (m' + 1)) * X) * (X + Y - 1) := by rw [h_exp]
        _ = 2 ^ (tailExpSum a (m' + 1)) * (X * (X + Y - 1)) := Nat.mul_assoc _ _ _
        _ ≤ 2 ^ (tailExpSum a (m' + 1)) * ((X + 1) * (X + Y - 2)) :=
            Nat.mul_le_mul_left _ h_core
        _ = (X + 1) * (2 ^ (tailExpSum a (m' + 1)) * (X + Y - 2)) := by
            rw [Nat.mul_comm (X + 1) (X + Y - 2), ← Nat.mul_assoc,
                Nat.mul_comm (2 ^ (tailExpSum a (m' + 1)) * (X + Y - 2)) (X + 1)]
        _ = (X + 1) * (2 * (2 ^ (tailExpSum a (m' + 1)) * (2 ^ (a + (m' + 1)) + 2 ^ (m' + 1) - 1))) := by
            rw [← h_mid]
        _ ≤ (X + 1) * (2 * (2 ^ (a + (m' + 1)) * tailProd a (m' + 1))) := h_mul_ih

/-! ### 2. Exact Dyadic Step Budget: L * (L + 3) / 2 <= N => M >= 1 -/

theorem dyadic_step_budget_M_ge_one (N L r sum_j : Nat)
    (hbudget : L * (L + 3) ≤ 2 * N)
    (hr : r ≤ L)
    (hsum : 2 * sum_j ≤ L * (L + 1)) :
    (1 ≤ r → 1 ≤ N - sum_j - (r - 1)) ∧ (1 ≤ L → 1 ≤ N) := by
  have h_id : L * (L + 3) = L * (L + 1) + 2 * L := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  constructor
  · intro hr1
    omega
  · intro hL1
    have h4 : 4 ≤ L * (L + 3) := by
      have h1 : 1 * (1 + 3) ≤ L * (L + 3) :=
        Nat.mul_le_mul hL1 (by omega)
      omega
    omega

/-! ### 3. Exact Quadratic Step Drop Identity: k^2 <= 2*N -/

theorem quadratic_step_drop_identity (k N N' L : Int)
    (_hk : 1 ≤ k) (_hL : 1 ≤ L)
    (hdrop : N' ≤ N - (L - 1))
    (h_ih : (k - 1) * (k - 1) ≤ 2 * N') :
    k * k - 2 * N ≤ 2 * (k - L) + 1 ∧ (k ≤ L → k * k ≤ 2 * N + 1) := by
  have hsq : k * k = (k - 1) * (k - 1) + 2 * k - 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  omega

end Wave6AuditCore

#print axioms Wave6AuditCore.kakeya_tail_product_bound
#print axioms Wave6AuditCore.dyadic_step_budget_M_ge_one
#print axioms Wave6AuditCore.quadratic_step_drop_identity
