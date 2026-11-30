/-!
# CollatzWave23.ThreeAxiomMixing

Wave 23-6 Centralized Lean 4 Core Formalization (Zero `sorry`, Zero Mathlib, Standard Axioms Only).
-/

namespace CollatzWave23.ThreeAxiomMixing

private theorem dvd_of_add_eq {g a b c : Nat} (ha : g ∣ a) (hb : g ∣ b) (h : a + c = b) :
    g ∣ c := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨kb - ka, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem dvd_mul_left_of_dvd {g a : Nat} (c : Nat) (h : g ∣ a) : g ∣ c * a := by
  rcases h with ⟨k, rfl⟩
  exact ⟨c * k, by rw [Nat.mul_left_comm]⟩

private theorem eq_one_of_dvd_one {g : Nat} (h : g ∣ 1) : g = 1 := by
  rcases h with ⟨k, hk⟩
  cases g with
  | zero => simp at hk
  | succ g' =>
    cases g' with
    | zero => rfl
    | succ g'' =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [Nat.mul_succ, Nat.succ_mul] at hk
        omega

private theorem one_le_pow_pos (b k : Nat) (hb : b ≥ 1) : b ^ k ≥ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih hb
    omega

theorem gcd_consecutive_dvd_d (x_i x_next a d : Nat)
    (hstep : 2 ^ a * x_next = 3 * x_i + d) :
    Nat.gcd x_i x_next ∣ d := by
  have h1 : Nat.gcd x_i x_next ∣ x_i := Nat.gcd_dvd_left x_i x_next
  have h2 : Nat.gcd x_i x_next ∣ x_next := Nat.gcd_dvd_right x_i x_next
  have h3x : Nat.gcd x_i x_next ∣ 3 * x_i := dvd_mul_left_of_dvd 3 h1
  have h2x : Nat.gcd x_i x_next ∣ 2 ^ a * x_next := dvd_mul_left_of_dvd (2 ^ a) h2
  exact dvd_of_add_eq h3x h2x hstep.symm

theorem gcd_consecutive_eq_one_of_d_eq_one (x_i x_next a : Nat)
    (hstep : 2 ^ a * x_next = 3 * x_i + 1) :
    Nat.gcd x_i x_next = 1 :=
  eq_one_of_dvd_one (gcd_consecutive_dvd_d x_i x_next a 1 hstep)

theorem dvd_of_dvd_two_mul {p x : Nat} (hp2 : p % 2 = 1) (h : p ∣ 2 * x) : p ∣ x := by
  rcases h with ⟨k, hk⟩
  have hk_even : k % 2 = 0 := by
    have hmod : (p * k) % 2 = 0 := by omega
    rw [Nat.mul_mod, hp2] at hmod
    omega
  refine ⟨k / 2, ?_⟩
  have hk2 : k = 2 * (k / 2) := by omega
  have hpk : p * k = p * (2 * (k / 2)) := congrArg (p * ·) hk2
  have : 2 * x = 2 * (p * (k / 2)) := by
    calc
      2 * x = p * k := hk
      _ = p * (2 * (k / 2)) := hpk
      _ = (p * 2) * (k / 2) := by rw [← Nat.mul_assoc]
      _ = (2 * p) * (k / 2) := by rw [Nat.mul_comm p 2]
      _ = 2 * (p * (k / 2)) := by rw [Nat.mul_assoc]
  omega

theorem dvd_of_dvd_pow2_mul {p a x : Nat} (hp2 : p % 2 = 1) (h : p ∣ 2 ^ a * x) : p ∣ x := by
  induction a generalizing x with
  | zero => simpa using h
  | succ a ih =>
    have hrewrite : 2 ^ (a + 1) * x = 2 * (2 ^ a * x) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [hrewrite] at h
    exact ih (dvd_of_dvd_two_mul hp2 h)

theorem dvd_of_dvd_three_mul {p x : Nat} (hp3 : p % 3 ≠ 0) (h : p ∣ 3 * x) : p ∣ x := by
  rcases h with ⟨k, hk⟩
  have hk_mod : k % 3 = 0 := by
    have hmod : (p * k) % 3 = 0 := by omega
    rw [Nat.mul_mod] at hmod
    have hp_cases : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hp_cases with h1 | h2
    · rw [h1] at hmod; omega
    · rw [h2] at hmod; omega
  refine ⟨k / 3, ?_⟩
  have hk3 : k = 3 * (k / 3) := by omega
  have hpk : p * k = p * (3 * (k / 3)) := congrArg (p * ·) hk3
  have : 3 * x = 3 * (p * (k / 3)) := by
    calc
      3 * x = p * k := hk
      _ = p * (3 * (k / 3)) := hpk
      _ = (p * 3) * (k / 3) := by rw [← Nat.mul_assoc]
      _ = (3 * p) * (k / 3) := by rw [Nat.mul_comm p 3]
      _ = 3 * (p * (k / 3)) := by rw [Nat.mul_assoc]
  omega

private theorem mod_eq_of_dvd_sub {p u v : Nat} (huv : u ≤ v) (h : p ∣ v - u) :
    u % p = v % p := by
  rcases h with ⟨k, hk⟩
  have hv : v = u + p * k := by omega
  rw [hv, Nat.add_mul_mod_self_left]

private theorem dvd_sub_of_mod_eq {p u v : Nat} (huv : u ≤ v) (h : u % p = v % p) :
    p ∣ v - u := by
  refine ⟨v / p - u / p, ?_⟩
  have hu := Nat.div_add_mod u p
  have hv := Nat.div_add_mod v p
  rw [Nat.mul_sub_left_distrib]
  omega

theorem psi_dp_well_defined {p a d x1 x2 y1 y2 : Nat}
    (hp2 : p % 2 = 1)
    (h1 : (2 ^ a * y1) % p = (3 * x1 + d) % p)
    (h2 : (2 ^ a * y2) % p = (3 * x2 + d) % p)
    (hx : x1 % p = x2 % p) :
    y1 % p = y2 % p := by
  have hrhs : (3 * x1 + d) % p = (3 * x2 + d) % p := by
    rw [Nat.add_mod, Nat.mul_mod, hx, ← Nat.mul_mod, ← Nat.add_mod]
  have hy_mod : (2 ^ a * y1) % p = (2 ^ a * y2) % p := by rw [h1, hrhs, ← h2]
  by_cases hle : y1 ≤ y2
  · have hmul_le : 2 ^ a * y1 ≤ 2 ^ a * y2 := Nat.mul_le_mul_left (2 ^ a) hle
    have hdvd : p ∣ 2 ^ a * y2 - 2 ^ a * y1 := dvd_sub_of_mod_eq hmul_le hy_mod
    rw [← Nat.mul_sub_left_distrib] at hdvd
    exact mod_eq_of_dvd_sub hle (dvd_of_dvd_pow2_mul hp2 hdvd)
  · have hle2 : y2 ≤ y1 := by omega
    have hmul_le : 2 ^ a * y2 ≤ 2 ^ a * y1 := Nat.mul_le_mul_left (2 ^ a) hle2
    have hdvd : p ∣ 2 ^ a * y1 - 2 ^ a * y2 := dvd_sub_of_mod_eq hmul_le hy_mod.symm
    rw [← Nat.mul_sub_left_distrib] at hdvd
    exact (mod_eq_of_dvd_sub hle2 (dvd_of_dvd_pow2_mul hp2 hdvd)).symm

theorem psi_dp_injective {p a d x1 x2 y1 y2 : Nat}
    (hp3 : p % 3 ≠ 0)
    (h1 : (2 ^ a * y1) % p = (3 * x1 + d) % p)
    (h2 : (2 ^ a * y2) % p = (3 * x2 + d) % p)
    (hy : y1 % p = y2 % p) :
    x1 % p = x2 % p := by
  have hlhs : (2 ^ a * y1) % p = (2 ^ a * y2) % p := by
    rw [Nat.mul_mod, hy, ← Nat.mul_mod]
  have hsum : (3 * x1 + d) % p = (3 * x2 + d) % p := by rw [← h1, hlhs, h2]
  by_cases hle : x1 ≤ x2
  · have hmul_le : 3 * x1 + d ≤ 3 * x2 + d := by omega
    have hdvd : p ∣ (3 * x2 + d) - (3 * x1 + d) := dvd_sub_of_mod_eq hmul_le hsum
    have hsub : (3 * x2 + d) - (3 * x1 + d) = 3 * (x2 - x1) := by omega
    rw [hsub] at hdvd
    exact mod_eq_of_dvd_sub hle (dvd_of_dvd_three_mul hp3 hdvd)
  · have hle2 : x2 ≤ x1 := by omega
    have hmul_le : 3 * x2 + d ≤ 3 * x1 + d := by omega
    have hdvd : p ∣ (3 * x1 + d) - (3 * x2 + d) := dvd_sub_of_mod_eq hmul_le hsum.symm
    have hsub : (3 * x1 + d) - (3 * x2 + d) = 3 * (x1 - x2) := by omega
    rw [hsub] at hdvd
    exact (mod_eq_of_dvd_sub hle2 (dvd_of_dvd_three_mul hp3 hdvd)).symm

theorem sticky_self_loop_iff_dvd_d {p a d x x' : Nat}
    (hp2 : p % 2 = 1)
    (hstep : (2 ^ a * x') % p = (3 * x + d) % p)
    (hx : p ∣ x) :
    p ∣ x' ↔ p ∣ d := by
  have hx0 : x % p = 0 := Nat.mod_eq_zero_of_dvd hx
  have h3x : (3 * x + d) % p = d % p := by
    rw [Nat.add_mod, Nat.mul_mod, hx0]
    simp
  rw [h3x] at hstep
  constructor
  · intro hx'
    have hx'0 : x' % p = 0 := Nat.mod_eq_zero_of_dvd hx'
    have h0 : (2 ^ a * x') % p = 0 := by
      rw [Nat.mul_mod, hx'0]
      simp
    have hd0 : d % p = 0 := by rw [← hstep, h0]
    exact Nat.dvd_of_mod_eq_zero hd0
  · intro hd
    have hd0 : d % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have h0 : (2 ^ a * x') % p = 0 := by rw [hstep, hd0]
    exact dvd_of_dvd_pow2_mul hp2 (Nat.dvd_of_mod_eq_zero h0)

theorem prime_ideal_ejection {p a d x x' : Nat}
    (hp2 : p % 2 = 1)
    (hstep : (2 ^ a * x') % p = (3 * x + d) % p)
    (hndvd : ¬ p ∣ d)
    (hx : p ∣ x) :
    ¬ p ∣ x' := by
  intro hx'
  exact hndvd ((sticky_self_loop_iff_dvd_d hp2 hstep hx).mp hx')

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_le_pow2 (n k : Nat) : choose n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have hp : 2 ^ (n + 1) ≥ 1 := one_le_pow_pos 2 (n + 1) (by decide)
      simp [choose]
      exact hp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      simp only [choose]
      omega

theorem sub_unity_above_double (k L : Nat) (hk : k ≥ 2) (hL : L ≥ 1)
    (hgap : 2 ^ L ≥ 2 * 3 ^ k) :
    choose (L - 1) (k - 1) < k * (2 ^ L - 3 ^ k) := by
  have hbin : choose (L - 1) (k - 1) ≤ 2 ^ (L - 1) := choose_le_pow2 (L - 1) (k - 1)
  have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  have hpos : 2 ^ (L - 1) ≥ 1 := one_le_pow_pos 2 (L - 1) (by decide)
  have hD : 2 ^ L - 3 ^ k ≥ 2 ^ (L - 1) := by omega
  have hmul : k * (2 ^ L - 3 ^ k) ≥ 2 * 2 ^ (L - 1) := Nat.mul_le_mul hk hD
  omega

theorem sub_unity_quotient_lt (N k D : Nat) (hsub : N < k * D) :
    N / k < D :=
  Nat.div_lt_of_lt_mul hsub

theorem sub_unity_critical_max_5_8 : choose 7 4 < 5 * (2 ^ 8 - 3 ^ 5) := by decide
theorem sub_unity_critical_2_4 : choose 3 1 < 2 * (2 ^ 4 - 3 ^ 2) := by decide
theorem sub_unity_critical_3_5 : choose 4 2 < 3 * (2 ^ 5 - 3 ^ 3) := by decide
theorem sub_unity_critical_4_7 : choose 6 3 < 4 * (2 ^ 7 - 3 ^ 4) := by decide
theorem sub_unity_critical_7_12 : choose 11 6 < 7 * (2 ^ 12 - 3 ^ 7) := by decide
theorem sub_unity_critical_8_13 : choose 12 7 < 8 * (2 ^ 13 - 3 ^ 8) := by decide

end CollatzWave23.ThreeAxiomMixing
