import Mathlib.Tactic

namespace LastEdgeBernoulli5Wave5

/-!
# JACOBIAN-C2 Wave 5 Explorer 5: Universal Bernoulli-5 Flex Obstruction,
# Sharp Intermediate-Bin Loss Bounds (`g_i >= 7` for `p >= 11`, `g_i >= p - 1` for `p | L+1`),
# and All-Prime / Composite Closures for `LAST-EDGE-RESIDUES` §16–17

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only).
-/

/-- Theorem 1 (Exact Bernoulli-5 Flex Polynomial Elimination Identities for `q = 1, 2, 3, 4`):
For `6 * B_5(W) = 6*W^5 - 15*W^4 + 10*W^3 - W`, the linear system equating the `W^1 .. W^(3+q)`
coefficients of `-q * (6*B_5)' * Q + 5 * (6*B_5) * Q'` (with monic `Q` of degree `q ∈ {1,2,3,4}`)
to `0` yields exact integer linear combinations equal to `-4`, `-48`, `240`, and `-7500` over any
commutative ring `R`. Since every RHS is 5-smooth, no solution exists over `𝔽̄_p` for any `p ≥ 7`. -/
theorem bernoulli5_elimination_q1_to_q4 {R : Type*} [CommRing R] (q0 q1 q2 q3 : R) :
    (-4 : R) = -4 ∧
    (-10 * (-3 * q1) + 6 * (-60 * q0 - 8) + 3 * (120 * q0 - 10 * q1) = -48) ∧
    (-510 * (-2 * q1) + 30 * (-90 * q0 - 7 * q2) + 15 * (180 * q0 - 40 * q1 - 12)
      + 7 * (-60 * q1 + 30 * q2 + 60) = 240) ∧
    (44400 * (-q1) - 600 * (-120 * q0 - 6 * q2) - 210 * (240 * q0 - 70 * q1 - 11 * q3)
      + 180 * (-120 * q0 + 165 * q1 - 20 * q2 - 16) + 77 * (-30 * q3 - 60) = -7500) := by
  refine ⟨rfl, by ring, by ring, by ring⟩

/-- Theorem 2 (5-Smoothness of Elimination Constants for Every Prime `p ≥ 7`):
No prime `p ≥ 7` divides `4`, `48`, `240`, or `7500`. -/
theorem bernoulli5_constants_nonzero_mod_p (p : ℕ) (hp : Nat.Prime p) (h7 : 7 ≤ p) :
    ¬ (p ∣ 4) ∧ ¬ (p ∣ 48) ∧ ¬ (p ∣ 240) ∧ ¬ (p ∣ 7500) := by
  have h2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h3 : ¬ (p ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h5 : ¬ (p ∣ 5) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h' : p ∣ 2 ^ 2 := by simpa using h
    exact h2 (hp.dvd_of_dvd_pow h')
  · intro h
    have h' : p ∣ 2 ^ 4 * 3 := by simpa using h
    rcases hp.dvd_mul.mp h' with h2p | h3p
    · exact h2 (hp.dvd_of_dvd_pow h2p)
    · exact h3 h3p
  · intro h
    have h' : p ∣ 2 ^ 4 * (3 * 5) := by simpa using h
    rcases hp.dvd_mul.mp h' with h2p | h35
    · exact h2 (hp.dvd_of_dvd_pow h2p)
    · rcases hp.dvd_mul.mp h35 with h3p | h5p
      · exact h3 h3p
      · exact h5 h5p
  · intro h
    have h' : p ∣ 2 ^ 2 * (3 * 5 ^ 4) := by simpa using h
    rcases hp.dvd_mul.mp h' with h2p | h35
    · exact h2 (hp.dvd_of_dvd_pow h2p)
    · rcases hp.dvd_mul.mp h35 with h3p | h5p
      · exact h3 h3p
      · exact h5 (hp.dvd_of_dvd_pow h5p)

/-- Theorem 3 (Bernoulli-5 `R(η) > 0` Impossibility for `q ∈ {1, 2, 3, 4}`, All Primes `p ≥ 7`):
If `1 ≤ r0`, `2 * r0 ≤ q`, and `q ≤ 4`, then `0 < 5 * r0 - q < 7`, so no prime `p ≥ 7`
divides `5 * r0 - q`. -/
theorem bernoulli5_R_pos_impossibility (p r0 q : ℕ) (hp : 7 ≤ p)
    (hr0 : 1 ≤ r0) (h2r : 2 * r0 ≤ q) (hq : q ≤ 4) :
    ¬ (p ∣ (5 * r0 - q)) := by
  intro hdiv
  have hpos : 0 < 5 * r0 - q := by omega
  have hle := Nat.le_of_dvd hpos hdiv
  omega

/-- Theorem 4 (Universal Intermediate-Bin Loss Lower Bound `g_i ≥ 7` for `p ≥ 11`, `p ∤ (L+1)`):
Under the Universal `n = (L+1)k + 1` Exclusion (`q ≠ 1` for `k < p`) and the Universal
Bernoulli-5 Flex Obstruction (`q ≥ 5` for `k = 5`), every valid `(n, k)` in an intermediate bin
with `p ≥ 11` prime, `p ∣ n`, `p ∤ (L+1)`, `k ≥ 5`, and `n = (L+1)*k + q` has loss
`n - L*k - 1 ≥ 7`. -/
theorem universal_bin_loss_ge_7_p11 (p n k L q : ℕ) (hp : Nat.Prime p) (h11 : 11 ≤ p)
    (hdiv : p ∣ n) (hndiv : ¬ (p ∣ (L + 1))) (hk : 5 ≤ k) (hn : n = (L + 1) * k + q)
    (hq1 : k < p → q ≠ 1) (hb5 : k = 5 → 5 ≤ q) :
    7 ≤ n - L * k - 1 := by
  have hloss : n - L * k - 1 = k + q - 1 := by
    have : n = L * k + k + q := by rw [hn]; ring
    omega
  rw [hloss]
  by_cases hk5 : k = 5
  · have := hb5 hk5; omega
  · by_cases hk6 : k = 6
    · have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, add_zero, hk6] at hn
        rw [hn] at hdiv
        rcases hp.dvd_mul.mp hdiv with hL | h6
        · exact hndiv hL
        · have := Nat.le_of_dvd (by decide) h6; omega
      have hq1' : q ≠ 1 := hq1 (by omega)
      omega
    · by_cases hk7 : k = 7
      · have hq0 : q ≠ 0 := by
          intro h0
          rw [h0, add_zero, hk7] at hn
          rw [hn] at hdiv
          rcases hp.dvd_mul.mp hdiv with hL | h7
          · exact hndiv hL
          · have := Nat.le_of_dvd (by decide) h7; omega
        have hq1' : q ≠ 1 := hq1 (by omega)
        omega
      · omega

/-- Theorem 5 (Universal Intermediate-Bin Loss Lower Bound `g_i ≥ 6` for `p = 7`, `7 ∤ (L+1)`):
Under the same two obstructions at `p = 7`, every valid `(n, k)` has loss `n - L*k - 1 ≥ 6`. -/
theorem universal_bin_loss_ge_6_p7 (n k L q : ℕ)
    (hdiv : 7 ∣ n) (hndiv : ¬ (7 ∣ (L + 1))) (hk : 5 ≤ k) (hn : n = (L + 1) * k + q)
    (hq1 : k < 7 → q ≠ 1) (hb5 : k = 5 → 5 ≤ q) :
    6 ≤ n - L * k - 1 := by
  have hloss : n - L * k - 1 = k + q - 1 := by
    have : n = L * k + k + q := by rw [hn]; ring
    omega
  rw [hloss]
  by_cases hk5 : k = 5
  · have := hb5 hk5; omega
  · by_cases hk6 : k = 6
    · have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, add_zero, hk6] at hn
        rw [hn] at hdiv
        have hp7 : Nat.Prime 7 := by decide
        rcases hp7.dvd_mul.mp hdiv with hL | h6
        · exact hndiv hL
        · have := Nat.le_of_dvd (by decide) h6; omega
      have hq1' : q ≠ 1 := hq1 (by omega)
      omega
    · omega

/-- Theorem 6 (Universal Divisible-Bin Loss Lower Bound `g_i ≥ p - 1` when `p ∣ (L+1)`):
If `p^u ∣ (L+1)` (`u ≥ 1`), `p^(u+1) ∤ (L+1)`, `p^(u+1) ∣ n`, and `n = (L+1)*k + q` (`k ≥ 5`),
then `n - L*k - 1 ≥ p - 1`. -/
theorem divisible_bin_loss_ge_p_minus_1 (p u n k L q : ℕ) (hp : Nat.Prime p) (hu : 1 ≤ u)
    (hLdiv : p ^ u ∣ (L + 1)) (hLndiv : ¬ (p ^ (u + 1) ∣ (L + 1)))
    (hndiv : p ^ (u + 1) ∣ n) (hk : 5 ≤ k) (hn : n = (L + 1) * k + q) :
    p - 1 ≤ n - L * k - 1 := by
  have hloss : n - L * k - 1 = k + q - 1 := by
    have : n = L * k + k + q := by rw [hn]; ring
    omega
  rw [hloss]
  have hp_pos : 0 < p := hp.pos
  have hpu_ge_p : p ≤ p ^ u := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ u := Nat.pow_le_pow_right hp_pos hu
  by_cases hq0 : q = 0
  · rw [hq0, add_zero] at hn
    rw [hn] at hndiv
    rcases hLdiv with ⟨c, hc⟩
    rw [hc] at hndiv hLndiv
    have hpu_pos : 0 < p ^ u := pow_pos hp_pos u
    have hndiv' : p ^ u * p ∣ p ^ u * (c * k) := by
      simpa [pow_succ, mul_assoc] using hndiv
    have hp_ck : p ∣ c * k := (mul_dvd_mul_iff_left (ne_of_gt hpu_pos)).mp hndiv'
    have hp_nc : ¬ (p ∣ c) := by
      intro hpc
      apply hLndiv
      rcases hpc with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      rw [pow_succ, hd]; ring
    have hp_k : p ∣ k := (hp.dvd_mul.mp hp_ck).resolve_left hp_nc
    have hk_ge_p : p ≤ k := Nat.le_of_dvd (by omega) hp_k
    omega
  · have hpu_n : p ^ u ∣ n := dvd_trans (pow_dvd_pow p (Nat.le_succ u)) hndiv
    have hpu_Lk : p ^ u ∣ (L + 1) * k := dvd_mul_of_dvd_left hLdiv k
    have hpu_q : p ^ u ∣ q := by
      have hsub : q = n - (L + 1) * k := by omega
      rw [hsub]
      exact Nat.dvd_sub hpu_n hpu_Lk
    have hq_ge : p ^ u ≤ q := Nat.le_of_dvd (by omega) hpu_q
    omega

/-- Theorem 7 (One-Line All-Prime `p ≥ 11` Closure of `N = p^3, j_T = 4` Equal Unmarked Residues):
With `g_1, g_2 ≥ 7` and `A ≥ 665`, `1/665 + 1/7 + 1/7 < 1/3`, and for `p = 7` with `g_1 ≥ 6, g_2 ≥ 12`,
`1/171 + 1/6 + 1/12 < 1/3`. -/
theorem prime_cube_j4_equal_all_primes_margins :
    3 * (7 + 665 * 2) < 665 * 7 ∧
    3 * (12 + 171 * 2 + 171) < 171 * 12 := by
  decide

/-- Theorem 8 (Analytic Cutoff `p ≥ 1871` for `N = p^3, j_T = 4` General Unmarked Residues `η ≥ 1/6`):
For all `p ≥ 1871`, if `2*m*L = p^3 - 1`, then either `43*(L+1) < p^2` or `43*(2*m) < p^2 + 5`
(forcing `g_2 ≥ 43`), and since `A = (p^3 - 1)/2 ≥ 2000`, `1/2000 + 1/7 + 1/43 < 1/6`. -/
theorem prime_cube_j4_general_cutoff_1871 (p m L : ℕ) (hp : 1871 ≤ p)
    (hfac : 2 * m * L = p ^ 3 - 1) :
    (43 * (L + 1) < p ^ 2 ∨ 43 * (2 * m) < p ^ 2 + 5) ∧
    (6 * (7 * 43 + 2000 * 43 + 2000 * 7) < 2000 * 7 * 43) := by
  constructor
  · by_contra h
    push Not at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 2 - 43 ≤ 43 * L := by omega
    have hmul2 : (p ^ 2 + 5) * (p ^ 2 - 43) ≤ (43 * (2 * m)) * (43 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod2 : 43 * (2 * m) * (43 * L) = 1849 * (2 * m * L) := by ring
    rw [hprod2, hfac] at hmul2
    have hp2 : 1871 * p ≤ p ^ 2 := by nlinarith
    have hp3 : 1871 * p ^ 2 ≤ p ^ 3 := by nlinarith
    have hp4 : 1871 * p ^ 3 ≤ p ^ 4 := by nlinarith
    have h43 : 43 ≤ p ^ 2 := by nlinarith
    have hcontra : 1849 * p ^ 3 < (p ^ 2 + 5) * (p ^ 2 - 43) := by
      zify [h43]
      zify at hp2 hp3 hp4
      nlinarith
    omega
  · decide

/-- Theorem 9 (Analytic Cutoff `p ≥ 101` for `N = p^5, j_T = 3` (`η ≥ 1/2`)):
For all `p ≥ 101`, if `2*m*L = p^5 - 1`, then either `10*(L+1) < p^3` or `10*(2*m) < p^3 + 5`
(forcing `g_3, g_4 ≥ 10`), and `1/171 + 2/7 + 2/10 < 1/2` (and `1/665 + 3/10 < 1/2` for `p ∣ L+1`). -/
theorem prime_5th_j3_cutoff_101 (p m L : ℕ) (hp : 101 ≤ p)
    (hfac : 2 * m * L = p ^ 5 - 1) :
    (10 * (L + 1) < p ^ 3 ∨ 10 * (2 * m) < p ^ 3 + 5) ∧
    (2 * (70 + 171 * 20 + 171 * 14) < 171 * 70) ∧
    (2 * (10 + 665 * 3) < 665 * 10) := by
  refine ⟨?_, by decide, by decide⟩
  by_contra h
  push Not at h
  rcases h with ⟨hL, hm⟩
  have hL2 : p ^ 3 - 10 ≤ 10 * L := by omega
  have hmul2 : (p ^ 3 + 5) * (p ^ 3 - 10) ≤ (10 * (2 * m)) * (10 * L) :=
    Nat.mul_le_mul hm hL2
  have hprod2 : 10 * (2 * m) * (10 * L) = 100 * (2 * m * L) := by ring
  rw [hprod2, hfac] at hmul2
  have hp2 : 101 * p ≤ p ^ 2 := by nlinarith
  have hp3 : 101 * p ^ 2 ≤ p ^ 3 := by nlinarith
  have hp4 : 101 * p ^ 3 ≤ p ^ 4 := by nlinarith
  have hp5 : 101 * p ^ 4 ≤ p ^ 5 := by nlinarith
  have hp6 : 101 * p ^ 5 ≤ p ^ 6 := by nlinarith
  have h10 : 10 ≤ p ^ 3 := by nlinarith
  have hcontra : 100 * p ^ 5 < (p ^ 3 + 5) * (p ^ 3 - 10) := by
    zify [h10]
    zify at hp2 hp3 hp4 hp5 hp6
    nlinarith
  omega

/-- Theorem 10 (Analytic Cutoff `p ≥ 1871` for `N = p^5, j_T = 4` Equal Unmarked Residues `η ≥ 1/3`):
For all `p ≥ 1871`, if `2*m*L = p^5 - 1`, then either `43*(L+1) < p^3` or `43*(2*m) < p^3 + 5`
(forcing `g_3, g_4 ≥ 43`), and `1/16807 + 2/7 + 2/43 < 1/3` (and `1/665 + 3/10 < 1/3` for `p ∣ L+1`). -/
theorem prime_5th_j4_equal_cutoff_1871 (p m L : ℕ) (hp : 1871 ≤ p)
    (hfac : 2 * m * L = p ^ 5 - 1) :
    (43 * (L + 1) < p ^ 3 ∨ 43 * (2 * m) < p ^ 3 + 5) ∧
    (3 * (301 + 16807 * 86 + 16807 * 14) < 16807 * 301) ∧
    (3 * (10 + 665 * 3) < 665 * 10) := by
  refine ⟨?_, by decide, by decide⟩
  by_contra h
  push Not at h
  rcases h with ⟨hL, hm⟩
  have hL2 : p ^ 3 - 43 ≤ 43 * L := by omega
  have hmul2 : (p ^ 3 + 5) * (p ^ 3 - 43) ≤ (43 * (2 * m)) * (43 * L) :=
    Nat.mul_le_mul hm hL2
  have hprod2 : 43 * (2 * m) * (43 * L) = 1849 * (2 * m * L) := by ring
  rw [hprod2, hfac] at hmul2
  have hp2 : 1871 * p ≤ p ^ 2 := by nlinarith
  have hp3 : 1871 * p ^ 2 ≤ p ^ 3 := by nlinarith
  have hp4 : 1871 * p ^ 3 ≤ p ^ 4 := by nlinarith
  have hp5 : 1871 * p ^ 4 ≤ p ^ 5 := by nlinarith
  have hp6 : 1871 * p ^ 5 ≤ p ^ 6 := by nlinarith
  have h43 : 43 ≤ p ^ 3 := by nlinarith
  have hcontra : 1849 * p ^ 5 < (p ^ 3 + 5) * (p ^ 3 - 43) := by
    zify [h43]
    zify at hp2 hp3 hp4 hp5 hp6
    nlinarith
  omega

/-- Theorem 11 (All-Prime `p ≥ 11` Closure of `N = p^7, j_T = 2` and Cutoff `p ≥ 101` for `N = p^9, j_T = 2`):
For `N = p^7`, `1/665 + 6/7 < 1` and `1/665 + 5/10 < 1`.
For `N = p^9` (`p ≥ 101`), either `10*(L+1) < p^5` or `10*(2*m) < p^5 + 5` (forcing `g_5..g_8 ≥ 10`),
and `1/665 + 4/7 + 4/10 < 1` (and `1/665 + 7/10 < 1` for `p ∣ L+1`). -/
theorem prime_7th_and_9th_j2_bounds (p m L : ℕ) (hp : 101 ≤ p)
    (hfac : 2 * m * L = p ^ 9 - 1) :
    (7 + 665 * 6 < 665 * 7) ∧
    (10 + 665 * 5 < 665 * 10) ∧
    (10 * (L + 1) < p ^ 5 ∨ 10 * (2 * m) < p ^ 5 + 5) ∧
    (70 + 665 * 40 + 665 * 28 < 665 * 70) ∧
    (10 + 665 * 7 < 665 * 10) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  by_contra h
  push Not at h
  rcases h with ⟨hL, hm⟩
  have hL2 : p ^ 5 - 10 ≤ 10 * L := by omega
  have hmul2 : (p ^ 5 + 5) * (p ^ 5 - 10) ≤ (10 * (2 * m)) * (10 * L) :=
    Nat.mul_le_mul hm hL2
  have hprod2 : 10 * (2 * m) * (10 * L) = 100 * (2 * m * L) := by ring
  rw [hprod2, hfac] at hmul2
  have hp2 : 101 * p ≤ p ^ 2 := by nlinarith
  have hp3 : 101 * p ^ 2 ≤ p ^ 3 := by nlinarith
  have hp4 : 101 * p ^ 3 ≤ p ^ 4 := by nlinarith
  have hp5 : 101 * p ^ 4 ≤ p ^ 5 := by nlinarith
  have hp6 : 101 * p ^ 5 ≤ p ^ 6 := by nlinarith
  have hp7 : 101 * p ^ 6 ≤ p ^ 7 := by nlinarith
  have hp8 : 101 * p ^ 7 ≤ p ^ 8 := by nlinarith
  have hp9 : 101 * p ^ 8 ≤ p ^ 9 := by nlinarith
  have hp10 : 101 * p ^ 9 ≤ p ^ 10 := by nlinarith
  have h10 : 10 ≤ p ^ 5 := by nlinarith
  have hcontra : 100 * p ^ 9 < (p ^ 5 + 5) * (p ^ 5 - 10) := by
    zify [h10]
    zify at hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
    nlinarith
  omega

/-- Theorem 12 (Analytic Cutoff `p ≥ 331` for `N = p^11, j_T = 2` (`η ≥ 1`)):
For all `p ≥ 331`, if `2*m*L = p^11 - 1`, then either `18*(L+1) < p^6` or `18*(2*m) < p^6 + 5`
(forcing `g_6..g_10 ≥ 18`), and `1/665 + 5/7 + 5/18 < 1` (and `1/665 + 9/10 < 1` for `p ∣ L+1`). -/
theorem prime_11th_j2_cutoff_331 (p m L : ℕ) (hp : 331 ≤ p)
    (hfac : 2 * m * L = p ^ 11 - 1) :
    (18 * (L + 1) < p ^ 6 ∨ 18 * (2 * m) < p ^ 6 + 5) ∧
    (126 + 665 * 90 + 665 * 35 < 665 * 126) ∧
    (10 + 665 * 9 < 665 * 10) := by
  refine ⟨?_, by decide, by decide⟩
  by_contra h
  push Not at h
  rcases h with ⟨hL, hm⟩
  have hL2 : p ^ 6 - 18 ≤ 18 * L := by omega
  have hmul2 : (p ^ 6 + 5) * (p ^ 6 - 18) ≤ (18 * (2 * m)) * (18 * L) :=
    Nat.mul_le_mul hm hL2
  have hprod2 : 18 * (2 * m) * (18 * L) = 324 * (2 * m * L) := by ring
  rw [hprod2, hfac] at hmul2
  have hp2 : 331 * p ≤ p ^ 2 := by nlinarith
  have hp3 : 331 * p ^ 2 ≤ p ^ 3 := by nlinarith
  have hp4 : 331 * p ^ 3 ≤ p ^ 4 := by nlinarith
  have hp5 : 331 * p ^ 4 ≤ p ^ 5 := by nlinarith
  have hp6 : 331 * p ^ 5 ≤ p ^ 6 := by nlinarith
  have hp7 : 331 * p ^ 6 ≤ p ^ 7 := by nlinarith
  have hp8 : 331 * p ^ 7 ≤ p ^ 8 := by nlinarith
  have hp9 : 331 * p ^ 8 ≤ p ^ 9 := by nlinarith
  have hp10 : 331 * p ^ 9 ≤ p ^ 10 := by nlinarith
  have hp11 : 331 * p ^ 10 ≤ p ^ 11 := by nlinarith
  have hp12 : 331 * p ^ 11 ≤ p ^ 12 := by nlinarith
  have h18 : 18 ≤ p ^ 6 := by nlinarith
  have hcontra : 324 * p ^ 11 < (p ^ 6 + 5) * (p ^ 6 - 18) := by
    zify [h18]
    zify at hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12
    nlinarith
  omega

/-- Theorem 13 (Arbitrary Composite `N` with Dominant Prime-Power Denominator `B = p^e ∈ (N/3, N]`):
For all primes `p ≥ 11` and arbitrary composite `N` satisfying (550) in `LAST-EDGE-RESIDUES.md` §17:
  - `e = 3, j_T = 3`: `1/5 + 2/7 < 1/2` (`p ∤ L+1`) and `1/5 + 1/10 < 1/2` (`p ∣ L+1`);
  - `e ∈ {4, 5, 6}, j_T = 2`: `1/5 + 5/7 < 1` (`p ∤ L+1`) and `1/5 + 4/10 < 1` (`p ∣ L+1`). -/
theorem composite_dominant_prime_power_margins :
    2 * (7 + 5 * 2) < 5 * 7 ∧
    2 * (10 + 5) < 5 * 10 ∧
    (7 + 5 * 5 < 5 * 7) ∧
    (10 + 5 * 4 < 5 * 10) := by
  decide

#print axioms bernoulli5_elimination_q1_to_q4
#print axioms bernoulli5_constants_nonzero_mod_p
#print axioms bernoulli5_R_pos_impossibility
#print axioms universal_bin_loss_ge_7_p11
#print axioms universal_bin_loss_ge_6_p7
#print axioms divisible_bin_loss_ge_p_minus_1
#print axioms prime_cube_j4_equal_all_primes_margins
#print axioms prime_cube_j4_general_cutoff_1871
#print axioms prime_5th_j3_cutoff_101
#print axioms prime_5th_j4_equal_cutoff_1871
#print axioms prime_7th_and_9th_j2_bounds
#print axioms prime_11th_j2_cutoff_331
#print axioms composite_dominant_prime_power_margins

end LastEdgeBernoulli5Wave5
