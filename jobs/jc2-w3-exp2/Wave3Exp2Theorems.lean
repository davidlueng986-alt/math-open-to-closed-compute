import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Wave 3 Explorer 2 Machine-Checked Theorems (`JACOBIAN-C2`)

1. `last_edge_j5_bezout_coprime` & `last_edge_j5_quadratic_t_forces_denom`:
   Exact algebraic exclusion of quadratic `t = ρ + ρ⁻¹ ∉ ℚ` in
   `LAST-EDGE-RESIDUES.md` §4 Eq. (506) (`j_T = 5` uncanceled case).
2. `last_edge_j5_discriminant_identity`:
   Exact cleared-denominator factorization of the residue cubic discriminant:
   `Δ_res(t) = -144 (t - 2)(t + 2) Q₈(t)² / (D₂(t)⁴ D₄(t)³)`.
3. `h4_scaling_invariance`:
   Exact scaling invariance of the `SECANT-HEIGHT-FOUR-REALIZATION` ODE
   (`OPPOSITE-EDGE.md` Eq. (83)) under `(V, a₁, X, δ, α) ↦ (u²V, u a₁, u²X, u δ, u⁻²α)`,
   justifying `δ = 1` WLOG for `δ ≠ 0` and `α = 1` WLOG for `δ = 0`.
4. `h4_delta0_artin_schreier_identity`:
   Exact integer-coefficient ring identity showing that in the `δ = 0` slice,
   `(W + V³ Ã²)² + (W + V³ Ã²) + α V ≡ 0 (mod 2)` identically for all `d ≥ 2`.
-/

namespace JC2.Wave3Exp2

/-- Exact integer Bézout identity proving the two quartic factors in Lemma 1 are coprime. -/
theorem last_edge_j5_bezout_coprime {R : Type*} [CommRing R] (s : R) :
    (-362491686408443355 * s ^ 3 + 10693048494963639078 * s ^ 2
      - 99752819181767240938 * s + 303423986502771609583) *
    (79695 * s ^ 4 - 2959332 * s ^ 3 + 36857087 * s ^ 2 - 167773066 * s + 181027832) +
    (513989412833749545 * s ^ 3 - 15168210375786661752 * s ^ 2
      + 141518146296297756761 * s - 430458414713104895234) *
    (56205 * s ^ 4 - 2086398 * s ^ 3 + 25980142 * s ^ 2 - 118260593 * s + 127603012) =
    396195256705970158069248 := by
  ring

/-- Over any field of characteristic 0, quadratic `t` with `τ₀(t), e₂(t), e₃(t) ∈ ℚ`
forces `7s = 19`, `p = -2`, and `7t² - 19t - 14 = 0` (contradicting `V(0) ≠ 0`). -/
theorem last_edge_j5_quadratic_t_forces_denom {K : Type*} [Field K] [CharZero K]
    (t s p : K)
    (hquad : t ^ 2 - s * t + p = 0)
    (htau0 : 3 * p - 14 * s + 44 = 0)
    (he2 : (7 * s - 19) *
      (79695 * s ^ 4 - 2959332 * s ^ 3 + 36857087 * s ^ 2 - 167773066 * s + 181027832) = 0)
    (he3 : (7 * s - 19) *
      (56205 * s ^ 4 - 2086398 * s ^ 3 + 25980142 * s ^ 2 - 118260593 * s + 127603012) = 0) :
    7 * s = 19 ∧ p = -2 ∧ 7 * t ^ 2 - 19 * t - 14 = 0 := by
  have hbez : (7 * s - 19) * (396195256705970158069248 : K) = 0 := by
    linear_combination
      (-362491686408443355 * s ^ 3 + 10693048494963639078 * s ^ 2
        - 99752819181767240938 * s + 303423986502771609583) * he2 +
      (513989412833749545 * s ^ 3 - 15168210375786661752 * s ^ 2
        + 141518146296297756761 * s - 430458414713104895234) * he3
  have hc : (396195256705970158069248 : K) ≠ 0 := by norm_num
  have hs0 : 7 * s - 19 = 0 := (mul_eq_zero.mp hbez).resolve_right hc
  have hs : 7 * s = 19 := sub_eq_zero.mp hs0
  have hp : p = -2 := by
    have h3 : 3 * (p + 2) = 0 := by linear_combination htau0 + 2 * hs0
    have h3ne : (3 : K) ≠ 0 := by norm_num
    have hp0 : p + 2 = 0 := (mul_eq_zero.mp h3).resolve_left h3ne
    linear_combination hp0
  have hD2 : 7 * t ^ 2 - 19 * t - 14 = 0 := by
    linear_combination 7 * hquad + t * hs0 - 7 * hp
  exact ⟨hs, hp, hD2⟩

/-- Cleared-denominator discriminant factorization of the residue cubic `P_res(τ; t)`. -/
theorem last_edge_j5_discriminant_identity {R : Type*} [CommRing R] (t : R) :
    let D2 := 7 * t ^ 2 - 19 * t - 14
    let D4 := 432 * t ^ 4 - 8208 * t ^ 3 + 47007 * t ^ 2 - 26524 * t - 339652
    let E1 := 31 * t ^ 2 - 79 * t - 86
    let N2 := 12 * (1647 * t ^ 6 - 35208 * t ^ 5 + 248079 * t ^ 4 - 422354 * t ^ 3
      - 1663020 * t ^ 2 + 3459944 * t + 4463808)
    let N3 := 36 * (t - 7) * (270 * t ^ 5 - 3834 * t ^ 4 + 12817 * t ^ 3
      + 27682 * t ^ 2 - 95988 * t - 122184)
    let Q8 := 351 * t ^ 8 - 18009 * t ^ 7 + 341397 * t ^ 6 - 2315479 * t ^ 5
      + 1296708 * t ^ 4 + 29433576 * t ^ 3 - 15848752 * t ^ 2 - 116241264 * t - 60705984
    E1 ^ 2 * N2 ^ 2 * D4 - 4 * N2 ^ 3 * D2 - 4 * E1 ^ 3 * N3 * D4 ^ 2
      - 27 * N3 ^ 2 * D2 ^ 2 * D4 + 18 * E1 * N2 * N3 * D2 * D4 =
    -144 * (t - 2) * (t + 2) * Q8 ^ 2 := by
  dsimp only
  ring

/-- Exact scaling invariance of the Height-Four ODE (`OPPOSITE-EDGE.md` Eq. (83))
preserving `μ₂ = 1`, justifying `δ = 1` WLOG for `δ ≠ 0` and `α = 1` WLOG for `δ = 0`. -/
theorem h4_scaling_invariance {R : Type*} [CommRing R]
    (V a1 X Xp delta alpha u alpha_s : R) (halpha : u ^ 2 * alpha_s = alpha) :
    (16 * (u ^ 2 * X) * (2 * (u ^ 2 * V) * Xp - 3 * (u ^ 2 * X) + (u ^ 2 * V))
      + 24 * (u ^ 2 * X) * ((u * a1) ^ 2 - (u * delta) * (u * a1))
      - 3 * ((u * a1) ^ 4 - 2 * (u * delta) * (u * a1) ^ 3 + 4 * (u ^ 2 * V) * (u * a1) ^ 2
        + 8 * alpha_s * (u * delta) * (u ^ 2 * V) ^ 2 * (u * a1)
        + 16 * alpha_s * (u ^ 2 * V) ^ 3)) =
    u ^ 4 * (16 * X * (2 * V * Xp - 3 * X + V) + 24 * X * (a1 ^ 2 - delta * a1)
      - 3 * (a1 ^ 4 - 2 * delta * a1 ^ 3 + 4 * V * a1 ^ 2
        + 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3)) := by
  linear_combination -(24 * u ^ 4 * V ^ 2 * delta * a1 + 48 * u ^ 4 * V ^ 3) * halpha

/-- Exact integer-coefficient Artin–Schreier identity for the `δ = 0` Height-Four ODE
(all `d ≥ 2`), showing `(W + V³ Ã²)² + (W + V³ Ã²) + α V ≡ 0 (mod 2)`. -/
theorem h4_delta0_artin_schreier_identity {R : Type*} [CommRing R]
    (V W Wp At alpha : R) :
    let Y := 1 + W
    let St := 4 * V ^ 3 * At ^ 2 - 4 * Y + 2
    let U := W + V ^ 3 * At ^ 2
    3 * St ^ 2 - (32 * Y * (Y + V * Wp) - 32 * Y - 48 * alpha * V + 12) =
    16 * (U ^ 2 + U + alpha * V
      + 2 * (-V * Wp - V * W * Wp + alpha * V - 2 * V ^ 3 * At ^ 2
        - 4 * V ^ 3 * At ^ 2 * W + V ^ 6 * At ^ 4)) := by
  dsimp only
  ring

#print axioms last_edge_j5_bezout_coprime
#print axioms last_edge_j5_quadratic_t_forces_denom
#print axioms last_edge_j5_discriminant_identity
#print axioms h4_scaling_invariance
#print axioms h4_delta0_artin_schreier_identity

end JC2.Wave3Exp2
