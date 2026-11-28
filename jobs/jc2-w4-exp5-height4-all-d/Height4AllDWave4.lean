import Mathlib.Tactic

namespace Height4AllDWave4

/-!
# Wave 4 Explorer 5: All-$d$ Structural Obstructions for `SECANT-HEIGHT-FOUR-REALIZATION`
# and All-Prime Prime-Cube Bounds for `LAST-EDGE-RESIDUES` §16

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only).
-/

/-- Theorem 1 (Denominator-Free All-$\delta$ $3$-Adic Identity):
Over any commutative ring `R`, the integral-rescaled Height-4 ODE (`Y = 4*X`) equals
`2*V*Y*(Y' - 4)` minus `3` times a denominator-free integer polynomial in `(V, Y, a1, alpha, delta)`. -/
theorem all_delta_3adic_identity {R : Type*} [CommRing R] (V alpha delta a1 Y Yp : R) :
    Y * (2 * V * Yp - 3 * Y + 6 * a1 ^ 2 + 6 * delta * a1 + 4 * V)
      - 3 * (a1 ^ 4 + 2 * delta * a1 ^ 3 + 4 * V * a1 ^ 2
             - 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3)
    = 2 * V * Y * (Yp - 4)
      - 3 * ((a1 ^ 2 - Y) ^ 2 + 2 * delta * a1 * (a1 ^ 2 - Y)
             + 4 * V * (a1 ^ 2 - Y) - 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3) := by
  ring

/-- Theorem 2 (Denominator-Free Tilted $\delta = 1$ $3$-Adic Identity):
In the tilted $\delta = 1$ system of the Universal Finite-Prime Transfer Theorem,
`2*V*Y*Y'` equals `3` times a denominator-free integer polynomial. -/
theorem tilted_delta1_3adic_identity {R : Type*} [CommRing R] (V alpha a1 Y Yp : R) :
    Y * (2 * V * Yp - 3 * Y + 6 * a1 ^ 2 + 6 * a1)
      - 3 * (a1 ^ 4 + 2 * a1 ^ 3 - 8 * alpha * V ^ 2 * a1)
    = 2 * V * Y * Yp
      - 3 * ((a1 ^ 2 - Y) ^ 2 + 2 * a1 * (a1 ^ 2 - Y) - 8 * alpha * V ^ 2 * a1) := by
  ring

/-- Theorem 3 (Exact All-$\delta$ Weighted Scaling Invariance):
Substituting `V = mu^2 * U`, `Y = mu^2 * Yt`, `a1 = mu * a1t`, `delta = mu * deltat`,
`alpha * mu^2 = alphat` multiplies the Height-4 ODE by `mu^4`. -/
theorem all_delta_weighted_scaling {R : Type*} [CommRing R]
    (mu U alpha alphat deltat a1t Yt Ytp : R) (halpha : alpha * mu ^ 2 = alphat) :
    let V := mu ^ 2 * U
    let Y := mu ^ 2 * Yt
    let a1 := mu * a1t
    let delta := mu * deltat
    2 * V * Y * (Ytp - 4)
      - 3 * ((a1 ^ 2 - Y) ^ 2 + 2 * delta * a1 * (a1 ^ 2 - Y)
             + 4 * V * (a1 ^ 2 - Y) - 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3)
    = mu ^ 4 * (2 * U * Yt * (Ytp - 4)
      - 3 * ((a1t ^ 2 - Yt) ^ 2 + 2 * deltat * a1t * (a1t ^ 2 - Yt)
             + 4 * U * (a1t ^ 2 - Yt) - 8 * alphat * deltat * U ^ 2 * a1t + 16 * alphat * U ^ 3)) := by
  dsimp only
  rw [← halpha]
  ring

/-- Theorem 4 (Quantitative $3$-Adic Critical-Slope Lower Bound for $3 \nmid d$):
If `2 * ((d - 1/2) * s_star) + 1/2 >= 1` for `d >= 2`, then `s_star >= 1 / (4*d - 2)`. -/
theorem three_adic_slope_lower_bound (d : ℕ) (hd : 2 ≤ d) (s_star : ℚ)
    (hval : 2 * (((d : ℚ) - 1 / 2) * s_star) + 1 / 2 ≥ 1) :
    s_star ≥ 1 / (4 * (d : ℚ) - 2) := by
  have hd_pos : (0 : ℚ) < 4 * (d : ℚ) - 2 := by
    have : (2 : ℚ) ≤ d := Nat.cast_le.mpr hd
    linarith
  rw [ge_iff_le, div_le_iff₀ hd_pos]
  linarith

/-- Theorem 5 (All-$\delta$ $2$-Adic Bootstrap Identity):
Substituting `Y = a1^2 + 2*Z` and `Yp = 2*a1*a1p + 2*Zp` factors an exact `4` out of the
all-$\delta$ Height-4 ODE over any commutative ring `R`. -/
theorem all_delta_2adic_bootstrap_identity {R : Type*} [CommRing R]
    (V alpha delta a1 a1p Z Zp : R) :
    let Y := a1 ^ 2 + 2 * Z
    let Yp := 2 * a1 * a1p + 2 * Zp
    2 * V * Y * (Yp - 4)
      - 3 * ((a1 ^ 2 - Y) ^ 2 + 2 * delta * a1 * (a1 ^ 2 - Y)
             + 4 * V * (a1 ^ 2 - Y) - 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3)
    = 4 * (V * (a1 ^ 2 + 2 * Z) * (a1 * a1p + Zp - 2)
           - 3 * (Z ^ 2 - delta * a1 * Z - 2 * V * Z - 2 * alpha * delta * V ^ 2 * a1 + 4 * alpha * V ^ 3)) := by
  dsimp only
  ring

/-- Theorem 6 (Exact Mod-2 Reduction of the All-$\delta$ Bootstrap Quotient):
Over `ZMod 2`, the quotient polynomial in Theorem 5 reduces identically to
`V * a1^2 * (a1 * a1p + Zp) + Z^2 + delta * a1 * Z`. -/
theorem all_delta_2adic_mod2 (V alpha delta a1 a1p Z Zp : ZMod 2) :
    V * (a1 ^ 2 + 2 * Z) * (a1 * a1p + Zp - 2)
      - 3 * (Z ^ 2 - delta * a1 * Z - 2 * V * Z - 2 * alpha * delta * V ^ 2 * a1 + 4 * alpha * V ^ 3)
    = V * a1 ^ 2 * (a1 * a1p + Zp) + Z ^ 2 + delta * a1 * Z := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  simp only [h2, h3, h4, zero_mul, mul_zero, add_zero, sub_zero, one_mul]
  rw [sub_eq_add_neg, sub_eq_add_neg, hneg, hneg]
  ring

/-- Theorem 7 (Exact $2$-Adic Leading-Coefficient Shift Identity):
Setting `y = 1 + 2*z` in `(4*d - 3)*y^2 + 6*y - 3` gives `4*((4*d - 3)*z^2 + 4*d*z + d)`. -/
theorem two_adic_leading_shift_identity {R : Type*} [CommRing R] (d z : R) :
    (4 * d - 3) * (1 + 2 * z) ^ 2 + 6 * (1 + 2 * z) - 3
    = 4 * ((4 * d - 3) * z ^ 2 + 4 * d * z + d) := by
  ring

/-- Theorem 8 (Condition 1 Exact Reduction Identity):
Under `Y = 2*V*Q`, `Y' = 2*Q + 2*V*Q'`, `S = 2*V*R`, Condition 1 factors as `4*V^2` times
`2*Q^2 + 2*V*Q*Q' - 4*Q + 3 - 12*alpha*V - 3*R^2`. -/
theorem condition1_reduction_identity {R : Type*} [CommRing R] (V alpha Q Qp Rv : R) :
    let Y := 2 * V * Q
    let Yp := 2 * Q + 2 * V * Qp
    let S := 2 * V * Rv
    2 * V * Y * Yp - 8 * V * Y - 48 * alpha * V ^ 3 + 12 * V ^ 2 - 3 * S ^ 2
    = 4 * V ^ 2 * (2 * Q ^ 2 + 2 * V * Q * Qp - 4 * Q + 3 - 12 * alpha * V - 3 * Rv ^ 2) := by
  dsimp only
  ring

/-- Theorem 9 (Real-Root Sign Contradiction Identity for Condition 1 + Condition 2):
At any root `v0` of `W(v0) = 0`, substituting `T = 2 + v0^3 * B^2` into `4 - 16*alpha*v0 = T^2`
gives `v0 * (16*alpha + v0^2 * B^2 * (4 + v0^3 * B^2)) = 0`. -/
theorem real_root_sign_identity {R : Type*} [CommRing R] (alpha v0 B : R) :
    (2 + v0 ^ 3 * B ^ 2) ^ 2 - (4 - 16 * alpha * v0)
    = v0 * (16 * alpha + v0 ^ 2 * B ^ 2 * (4 + v0 ^ 3 * B ^ 2)) := by
  ring

/-- Theorem 10 (`LAST-EDGE-RESIDUES` §16 Prime-Cube `N = p^3`, `j_T = 4` Equal-Residue Cutoff):
For every `p >= 67`, if `2*m*L = p^3 - 1`, then either `8*(L + 1) < p^2` or `8*(2*m) < p^2 + 5`
(forcing bin-2 loss `g_2 >= 8`), and `1/171 + 1/5 + 1/8 < 1/3`. -/
theorem prime_cube_j4_equal_residue_bound (p m L : ℕ) (hp : 67 ≤ p)
    (hfac : 2 * m * L = p ^ 3 - 1) :
    (8 * (L + 1) < p ^ 2 ∨ 8 * (2 * m) < p ^ 2 + 5) ∧
    (3 * (5 * 8 + 171 * 8 + 171 * 5) < 171 * 5 * 8) := by
  constructor
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL1 : p ^ 2 ≤ 8 * L + 8 := by omega
    have hmul : (p ^ 2 + 5) * p ^ 2 ≤ (8 * (2 * m)) * (8 * L + 8) :=
      Nat.mul_le_mul hm hL1
    have hprod : 8 * (2 * m) * (8 * L + 8) = 64 * (2 * m * L) + 64 * (2 * m) := by ring
    rw [hprod, hfac] at hmul
    have hm_le : 2 * m ≤ p ^ 3 - 1 := by
      have hL_pos : 1 ≤ L := by
        by_contra h0
        have hL0 : L = 0 := by omega
        rw [hL0] at hfac
        have hp3 : 2 ≤ p ^ 3 := by nlinarith
        omega
      calc 2 * m = 2 * m * 1 := by ring
        _ ≤ 2 * m * L := Nat.mul_le_mul_left (2 * m) hL_pos
        _ = p ^ 3 - 1 := hfac
    -- Better: use 8*L >= p^2 - 8 directly!
    have hL2 : p ^ 2 - 8 ≤ 8 * L := by omega
    have hmul2 : (p ^ 2 + 5) * (p ^ 2 - 8) ≤ (8 * (2 * m)) * (8 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod2 : 8 * (2 * m) * (8 * L) = 64 * (2 * m * L) := by ring
    rw [hprod2, hfac] at hmul2
    have hsub : (p ^ 2 + 5) * (p ^ 2 - 8) + 8 * (p ^ 2 + 5) = (p ^ 2 + 5) * p ^ 2 := by
      have h8 : 8 ≤ p ^ 2 := by nlinarith
      zify [h8]
      ring
    have hcontra : 64 * p ^ 3 < (p ^ 2 + 5) * (p ^ 2 - 8) := by
      have h8 : 8 ≤ p ^ 2 := by nlinarith
      zify [h8]
      nlinarith
    omega
  · decide

/-- Theorem 11 (`LAST-EDGE-RESIDUES` §16 Prime-Cube `N = p^3`, `j_T = 4` Opposite-Residue Cutoff):
For every `p >= 443`, if `2*m*L = p^3 - 1`, then either `21*(L + 1) < p^2` or `21*(2*m) < p^2 + 5`
(forcing bin-2 loss `g_2 >= 21`), and `1/43469353 + 1/5 + 1/21 < 1/4`. -/
theorem prime_cube_j4_opposite_residue_bound (p m L : ℕ) (hp : 443 ≤ p)
    (hfac : 2 * m * L = p ^ 3 - 1) :
    (21 * (L + 1) < p ^ 2 ∨ 21 * (2 * m) < p ^ 2 + 5) ∧
    (4 * (5 * 21 + 43469353 * 21 + 43469353 * 5) < 43469353 * 5 * 21) := by
  constructor
  · by_contra h
    push_neg at h
    rcases h with ⟨hL, hm⟩
    have hL2 : p ^ 2 - 21 ≤ 21 * L := by omega
    have hmul2 : (p ^ 2 + 5) * (p ^ 2 - 21) ≤ (21 * (2 * m)) * (21 * L) :=
      Nat.mul_le_mul hm hL2
    have hprod2 : 21 * (2 * m) * (21 * L) = 441 * (2 * m * L) := by ring
    rw [hprod2, hfac] at hmul2
    have hcontra : 441 * p ^ 3 < (p ^ 2 + 5) * (p ^ 2 - 21) := by
      have h21 : 21 ≤ p ^ 2 := by nlinarith
      zify [h21]
      nlinarith
    omega
  · decide

/-- Theorem 12 (Explicit `p = 31991` Transfer Eligibility for `d = 2..15`):
`31991` is prime, `31991 > max(3, 2*d)`, and `31991 ∤ (4*d - 3)` for all `2 <= d <= 15`. -/
theorem prime_31991_eligible (d : ℕ) (hd1 : 2 ≤ d) (hd2 : d ≤ 15) :
    Nat.Prime 31991 ∧ 3 < 31991 ∧ 2 * d < 31991 ∧ ¬ (31991 ∣ (4 * d - 3)) := by
  refine ⟨by norm_num, by decide, by omega, ?_⟩
  intro hdiv
  have hpos : 0 < 4 * d - 3 := by omega
  have hle := Nat.le_of_dvd hpos hdiv
  omega

#print axioms all_delta_3adic_identity
#print axioms tilted_delta1_3adic_identity
#print axioms all_delta_weighted_scaling
#print axioms three_adic_slope_lower_bound
#print axioms all_delta_2adic_bootstrap_identity
#print axioms all_delta_2adic_mod2
#print axioms two_adic_leading_shift_identity
#print axioms condition1_reduction_identity
#print axioms real_root_sign_identity
#print axioms prime_cube_j4_equal_residue_bound
#print axioms prime_cube_j4_opposite_residue_bound
#print axioms prime_31991_eligible

end Height4AllDWave4
