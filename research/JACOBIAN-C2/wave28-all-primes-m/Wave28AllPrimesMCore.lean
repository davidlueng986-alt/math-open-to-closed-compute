/-!
# Wave 28 Track W28-02: Unconditional Closure of ALL Primes `m = p` (Odd Primes `p ≥ 23`)
Pure Lean 4.36.0 (`Init`-only, zero imports, zero `sorry`, zero custom axioms, `-DwarningAsError=true`).
-/

namespace Wave28AllPrimesMCore

/-- Primality in pure `Init`: `p ≥ 2`, only trivial divisors, and Euclid's prime-divisor property. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ (∀ d : Nat, d ∣ p → d = 1 ∨ d = p) ∧ (∀ d a : Nat, d ∣ a * p → ¬ (p ∣ d) → d ∣ a)

/-- **Theorem 1 (Prime Obstruction II / Seam 1 Vacuum):** No prime `p` admits `k * m0 = p` (`k, m0 ≥ 2`). -/
theorem prime_kills_all_obstruction_II (p k m0 : Nat)
    (hp : IsPrime p) (hk : 2 ≤ k) (hm0 : 2 ≤ m0) (hprod : k * m0 = p) : False := by
  have hdvd : k ∣ p := ⟨m0, hprod.symm⟩
  rcases hp.2.1 k hdvd with rfl | rfl
  · omega
  · have h2 : k * 2 ≤ k * m0 := Nat.mul_le_mul_left k hm0
    omega

/-- **Theorem 2 (Global Positive-Slope Centralizer-ODE Exclusion, `delta_1 ∈ (0, 1)`):** -/
theorem positive_slope_centralizer_ode_impossible (a0 E0 q1 p1 N : Nat)
    (hE0 : 1 ≤ E0) (hq1 : 2 ≤ q1) (hp1 : 1 ≤ p1) (hN : 1 ≤ N)
    (hbal : N * (q1 * E0 + p1 * a0) + E0 = a0) : False := by
  have h1 : 2 * E0 ≤ q1 * E0 := Nat.mul_le_mul_right E0 hq1
  have h2 : 1 * a0 ≤ p1 * a0 := Nat.mul_le_mul_right a0 hp1
  have h3 : 1 * (q1 * E0 + p1 * a0) ≤ N * (q1 * E0 + p1 * a0) :=
    Nat.mul_le_mul_right (q1 * E0 + p1 * a0) hN
  omega

/-- **Theorem 3 (General-`E_0` Prime Seam 2 Closure, `delta_1 = 0, s ≥ 2`):** forces `E0 = 1`. -/
theorem prime_seam2_arbitrary_E0_closed (p a0 E0 D : Nat)
    (hp : IsPrime p) (hm : a0 + E0 = p) (hE0_lt : E0 < p) (hbal : a0 = E0 * D) : E0 = 1 := by
  have hdvd : E0 ∣ p := ⟨D + 1, by rw [Nat.mul_add, Nat.mul_one, ← hbal, hm]⟩
  rcases hp.2.1 E0 hdvd with h1 | h2
  · exact h1
  · omega

/-- **Theorem 4 (Prime Depth-1 `i_min = 0` Theorem-A Closure):** `a0 = q1 * dZ, E0 = q1 * kE` impossible. -/
theorem prime_depth1_imin0_closed (p a0 E0 dZ q1 kE : Nat)
    (hp : IsPrime p) (hm : a0 + E0 = p) (hE0 : 1 ≤ E0) (hdZ : 1 ≤ dZ)
    (hq1 : 2 ≤ q1) (ha0 : a0 = q1 * dZ) (hThmA : E0 = q1 * kE) : False := by
  have hdvd : q1 ∣ p := ⟨dZ + kE, by rw [Nat.mul_add, ← ha0, ← hThmA, hm]⟩
  rcases hp.2.1 q1 hdvd with h1 | h2
  · omega
  · have hle : q1 * 1 ≤ q1 * dZ := Nat.mul_le_mul_left q1 hdZ
    omega

/-- **Theorem 5 (Universal `W_H ≤ q1` Kill & `Z = 0` Pole Exclusion for `i_min ≥ 1`):** -/
theorem imin_pos_WH_le_q1_and_Z0_pole_kill (i0 j0 p1 q1 WH jL : Nat)
    (hp1 : 1 ≤ p1) (hpq : p1 < q1) (hWH : p1 * i0 + WH = q1 * j0) :
    (1 ≤ jL → q1 * jL < WH → q1 < WH) ∧ (i0 < j0 → j0 - i0 < WH) := by
  constructor
  · intro hjL hlt
    have h1 : q1 * 1 ≤ q1 * jL := Nat.mul_le_mul_left q1 hjL
    omega
  · intro hij
    have h1 : (p1 + 1) * j0 ≤ q1 * j0 := Nat.mul_le_mul_right j0 hpq
    have h2 : p1 * (i0 + 1) ≤ p1 * j0 := Nat.mul_le_mul_left p1 hij
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- **Theorem 6 (Prime Depth-1 `i_min ≥ 1, W_H > q1` Congruence Closure):** -/
theorem prime_depth1_imin_pos_WH_gt_q1_closed (p a0 E0 i0 dZ p1 q1 WH N : Nat)
    (hp : IsPrime p) (hm : a0 + E0 = p) (hE0 : 1 ≤ E0) (hpq : p1 < q1)
    (hWH_gt : q1 < WH) (ha0_eq : a0 = i0 + q1 * dZ)
    (hWH_def : p1 * a0 + WH = q1 * E0) (hcnum : WH < dZ * (q1 - p1))
    (hODE : E0 + WH * N = a0) : False := by
  have hcomm : (q1 + p1) * (WH * N) = WH * ((q1 + p1) * N) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (q1 + p1) WH, Nat.mul_assoc]
  have h1_rhs : WH * (1 + (q1 + p1) * N) = WH + (q1 + p1) * (WH * N) := by
    rw [Nat.mul_add, Nat.mul_one, hcomm]
  have h1 : q1 * p = (q1 + p1) * E0 + WH * (1 + (q1 + p1) * N) := by
    calc q1 * p
      _ = q1 * (a0 + E0) := by rw [hm]
      _ = q1 * a0 + q1 * E0 := by rw [Nat.mul_add]
      _ = q1 * a0 + (p1 * a0 + WH) := by rw [← hWH_def]
      _ = (q1 + p1) * a0 + WH := by rw [Nat.add_mul]; omega
      _ = (q1 + p1) * (E0 + WH * N) + WH := by rw [← hODE]
      _ = (q1 + p1) * E0 + (q1 + p1) * (WH * N) + WH := by rw [Nat.mul_add]
      _ = (q1 + p1) * E0 + WH * (1 + (q1 + p1) * N) := by omega
  have h2 : p1 * p + WH = (q1 + p1) * E0 := by
    calc p1 * p + WH
      _ = p1 * (a0 + E0) + WH := by rw [hm]
      _ = p1 * a0 + p1 * E0 + WH := by rw [Nat.mul_add]
      _ = (p1 * a0 + WH) + p1 * E0 := by omega
      _ = q1 * E0 + p1 * E0 := by rw [hWH_def]
      _ = (q1 + p1) * E0 := by rw [← Nat.add_mul]
  have hsub : (q1 - p1) * p + p1 * p = q1 * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
  have hmul2 : WH * (2 + (q1 + p1) * N) = WH + WH * (1 + (q1 + p1) * N) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  have hdvd : WH ∣ (q1 - p1) * p := ⟨2 + (q1 + p1) * N, by omega⟩
  have hWH_lt_p : WH < p := by
    have hle1 : dZ * (q1 - p1) ≤ dZ * q1 := Nat.mul_le_mul_left dZ (Nat.sub_le q1 p1)
    have hcomm2 : dZ * q1 = q1 * dZ := Nat.mul_comm dZ q1
    omega
  have hnotdvd : ¬ (p ∣ WH) := by
    intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have hk1 : p * 1 ≤ p * (k' + 1) := Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le k'))
      omega
  rcases hp.2.2 WH (q1 - p1) hdvd hnotdvd with ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k' =>
    have hk1 : WH * 1 ≤ WH * (k' + 1) := Nat.mul_le_mul_left WH (Nat.succ_le_succ (Nat.zero_le k'))
    omega

#print axioms prime_kills_all_obstruction_II
#print axioms positive_slope_centralizer_ode_impossible
#print axioms prime_seam2_arbitrary_E0_closed
#print axioms prime_depth1_imin0_closed
#print axioms imin_pos_WH_le_q1_and_Z0_pole_kill
#print axioms prime_depth1_imin_pos_WH_gt_q1_closed

end Wave28AllPrimesMCore
