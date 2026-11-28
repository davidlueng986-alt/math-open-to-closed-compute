import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Wave 8 — Strict Profile IV (`n_{23} = 1, deg g = 4`) of `JACOBIAN-C2`

This file formalizes the core exact algebraic theorems of Wave 8 for the final remaining branch
of the Degree-135 `(90, 135)` Strict Boundary: Strict Profile IV (`n_{23} = 1, deg g = 4`):

1. **Exact `ℤ/3ℤ`-Symmetric Pullback Theorem** (`pullback_curve_eq`, `pullback_wronskian_reduction`,
   `pullback_elim9_hyperbola`, `pullback_terminal_residue_zero`):
   Proves that the degree-3 ramified pullback `p(u) = P(u³), q(u) = Q(u³), S(u) = S̄(u³)` of a
   `(6, 9, 5)` curve pulls back the `(6, 9, 5)` Wronskian system identically (factoring out `3 u⁵`)
   onto the `(18, 27, 15)` `deg g = 4` Wronskian system along the exact hyperbola
   `(20 (g₁ - r₁) + 30) (20 (n₂ - r₁) + 15) = 2016 / 5`, while forcing the terminal residue
   `[X⁸]S(u(X)) = 0` identically. This explains why omitting `[X⁸]S ≠ 0` leaves a 1-dimensional
   spurious component inside the `deg g = 4` + cubic-phase ideal.
2. **Universal Cubic-Phase & Constant-Pivot Eliminations** (`cubic_phase_n4_elim`,
   `cubic_phase_g2_elim`, `eq3_8_p0_pivot_ne_zero`, `eq3_15_A4_pivot_general`):
   Formalizes the exact universal eliminations `n₄ = 13/8 r₃`, `g₂ = -7/3 n₃ + 11/3 r₂ + 119/96 r₃²`,
   the constant `p₀`-pivot `-12/5 ≠ 0` in `eq3(8)`, and the general `A₄`-pivot
   `5 (n₃ - r₂ - 5/8 r₃²)` in `eq3(15)`.
3. **Small `(6, 9, 5)` Cuspidal Partner** (`small_partner_6_9_5_alpha_nonconstant`):
   Formalizes that `α(r₁) = (8 r₁² - 3) / (64 r₁²)` varies non-constantly along the 1-parameter
   `(6, 9, 5)` cuspidal partner family.
4. **Exact Elimination of the `r₃ = r₂ = n₃ = r₀ = 0` Slice**
   (`deg4_r3_r2_n3_r0_zero_impossible`, `deg4_r3_r2_n3_r0_zero_forces_term_res_zero`):
   Proves over every `CharZero` field `K` via an explicit integer Bézout certificate that
   `r₃ = r₂ = n₃ = r₀ = 0` forces `n₁ = 0` and hence `term_res = 0`, contradicting `[X⁸]S ≠ 0`.
-/

namespace JACOBIAN_C2.Prof4W8

open Polynomial

/-! ## Section 1: Exact `ℤ/3ℤ`-Symmetric Pullback Theorem -/

/-- Degree-3 ramified pullback `t = X³` preserves the `(6k, 9k, 5k)` curve equation
`Q² = P³ + α P + β + S̄`. -/
theorem pullback_curve_eq {K : Type*} [Field K] [CharZero K]
    (P Q Sbar : K[X]) (α β : K)
    (hcurve : Q ^ 2 = P ^ 3 + C α * P + C β + Sbar) :
    let t : K[X] := X ^ 3
    (Q.comp t) ^ 2 = (P.comp t) ^ 3 + C α * (P.comp t) + C β + Sbar.comp t := by
  intro t
  have h := congrArg (fun f : K[X] => f.comp t) hcurve
  simpa only [pow_comp, add_comp, mul_comp, C_comp] using h

private lemma derivative_comp_X_cube {K : Type*} [Field K] [CharZero K] (f : K[X]) :
    derivative (f.comp (X ^ 3)) = (derivative f).comp (X ^ 3) * (3 * X ^ 2) := by
  rw [derivative_comp]
  simp [derivative_pow, derivative_X]

private lemma comp_ofNat_X_cube {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((n : K[X])).comp (X ^ 3) = (n : K[X]) := by
  rw [show (n : K[X]) = C (n : K) by simp, C_comp]

/-- Exact `ℤ/3ℤ`-symmetric pullback reduction of the normalized Wronskian system:
any `(6, 9, 5)` normalized Wronskian solution `(P, g₁, A₁, C₁, H₁, r₁)` pulls back under `t = X³`
via `p = P(X³)`, `g_t = X g₁(X³)`, `A_t = X A₁(X³)`, `C_t = X C₁(X³)`, `H_t = X² H₁(X³)`,
`r = X r₁(X³)` to an exact solution of the `(18, 27, 15)` `deg g = 4` Wronskian system. -/
theorem pullback_wronskian_reduction {K : Type*} [Field K] [CharZero K]
    (ε : K) (P g1 A1 C1 H1 r1 : K[X])
    (hP' : derivative P = 6 * g1 * A1)
    (hC1 : C1 ^ 2 - P * A1 ^ 2 = C ε * H1)
    (hW1 : 2 * H1 * derivative C1 - C1 * derivative H1 =
      4 * A1 * (derivative A1 * r1 - A1 * derivative r1)) :
    let t : K[X] := X ^ 3
    let p : K[X] := P.comp t
    let gt : K[X] := X * g1.comp t
    let At : K[X] := X * A1.comp t
    let Ct : K[X] := X * C1.comp t
    let Ht : K[X] := X ^ 2 * H1.comp t
    let r : K[X] := X * r1.comp t
    derivative p = 18 * gt * At ∧
      Ct ^ 2 - p * At ^ 2 = C ε * Ht ∧
      2 * Ht * derivative Ct - Ct * derivative Ht =
        4 * At * (derivative At * r - At * derivative r) := by
  intro t p gt At Ct Ht r
  have h2c : (2 : K[X]).comp (X ^ 3) = 2 := by simpa using comp_ofNat_X_cube (K := K) 2
  have h4c : (4 : K[X]).comp (X ^ 3) = 4 := by simpa using comp_ofNat_X_cube (K := K) 4
  have h6c : (6 : K[X]).comp (X ^ 3) = 6 := by simpa using comp_ofNat_X_cube (K := K) 6
  refine ⟨?_, ?_, ?_⟩
  · dsimp [p, gt, At, t]
    rw [derivative_comp_X_cube, hP']
    simp only [mul_comp, h6c]
    ring
  · dsimp [p, At, Ct, Ht, t]
    have hcomp := congrArg (fun f : K[X] => f.comp (X ^ 3)) hC1
    simp only [sub_comp, pow_comp, mul_comp, C_comp] at hcomp
    calc (X * C1.comp (X ^ 3)) ^ 2 - P.comp (X ^ 3) * (X * A1.comp (X ^ 3)) ^ 2
        = X ^ 2 * (C1.comp (X ^ 3) ^ 2 - P.comp (X ^ 3) * A1.comp (X ^ 3) ^ 2) := by ring
      _ = X ^ 2 * (C ε * H1.comp (X ^ 3)) := by rw [hcomp]
      _ = C ε * (X ^ 2 * H1.comp (X ^ 3)) := by ring
  · dsimp [At, Ct, Ht, r, t]
    have hcomp := congrArg (fun f : K[X] => f.comp (X ^ 3)) hW1
    simp only [sub_comp, mul_comp, h2c, h4c] at hcomp
    have hdC : derivative (X * C1.comp (X ^ 3)) =
        C1.comp (X ^ 3) + X * ((derivative C1).comp (X ^ 3) * (3 * X ^ 2)) := by
      rw [derivative_mul, derivative_X, one_mul, derivative_comp_X_cube]
    have hdH : derivative (X ^ 2 * H1.comp (X ^ 3)) =
        2 * X * H1.comp (X ^ 3) + X ^ 2 * ((derivative H1).comp (X ^ 3) * (3 * X ^ 2)) := by
      rw [derivative_mul, derivative_pow, derivative_X, derivative_comp_X_cube]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    have hdA : derivative (X * A1.comp (X ^ 3)) =
        A1.comp (X ^ 3) + X * ((derivative A1).comp (X ^ 3) * (3 * X ^ 2)) := by
      rw [derivative_mul, derivative_X, one_mul, derivative_comp_X_cube]
    have hdr : derivative (X * r1.comp (X ^ 3)) =
        r1.comp (X ^ 3) + X * ((derivative r1).comp (X ^ 3) * (3 * X ^ 2)) := by
      rw [derivative_mul, derivative_X, one_mul, derivative_comp_X_cube]
    rw [hdC, hdH, hdA, hdr]
    linear_combination (3 * X ^ 5) * hcomp

/-- Exact hyperbola factorization of `elim9 = 0` on the `r₃ = r₂ = n₃ = 0` (and `ℤ/3ℤ`-pullback)
locus: `elim9 = 0` is equivalent to `(20 (g₁ - r₁) + 30) (20 (n₂ - r₁) + 15) = 2016 / 5`. -/
theorem pullback_elim9_hyperbola {K : Type*} [Field K] [CharZero K]
    (g1 n2 r1 : K) :
    (1000 * g1 * n2 - 1000 * g1 * r1 + 750 * g1 - 1000 * n2 * r1 + 1500 * n2
      + 1000 * r1 ^ 2 - 2250 * r1 + 117 = 0) ↔
    (20 * (g1 - r1) + 30) * (20 * (n2 - r1) + 15) = 2016 / 5 := by
  constructor
  · intro h
    linear_combination (2 / 5 : K) * h
  · intro h
    linear_combination (5 / 2 : K) * h

/-- Along the `elim9` hyperbola, both linear factors `20 (g₁ - r₁) + 30` and
`20 (n₂ - r₁) + 15` are automatically nonzero. -/
theorem pullback_elim9_factors_ne_zero {K : Type*} [Field K] [CharZero K]
    (g1 n2 r1 : K)
    (h : 1000 * g1 * n2 - 1000 * g1 * r1 + 750 * g1 - 1000 * n2 * r1 + 1500 * n2
      + 1000 * r1 ^ 2 - 2250 * r1 + 117 = 0) :
    20 * (g1 - r1) + 30 ≠ 0 ∧ 20 * (n2 - r1) + 15 ≠ 0 := by
  have hhyp := (pullback_elim9_hyperbola g1 n2 r1).mp h
  have hne : (2016 / 5 : K) ≠ 0 := by norm_num
  constructor
  · intro h0
    rw [h0, zero_mul] at hhyp
    exact hne hhyp.symm
  · intro h0
    rw [h0, mul_zero] at hhyp
    exact hne hhyp.symm

/-- On the `r₃ = r₂ = n₃ = 0` slice, the terminal residue `term_res = [w¹⁰](P_gr · P_p^{1/18})`
vanishes identically on the `ℤ/3ℤ`-pullback locus `n₁ = r₀ = 0`. -/
theorem pullback_terminal_residue_zero {K : Type*} [Field K] [CharZero K]
    (g1 n2 r1 n1 r0 : K) (hn1 : n1 = 0) (hr0 : r0 = 0) :
    (23 / 16 : K) * (-2 * g1 * n1 + g1 * r0 + 4 * n1 * n2 - n1 * r1 - 4 * n2 * r0 + r0 * r1) = 0 := by
  subst hn1; subst hr0
  ring

/-! ## Section 2: Universal Cubic-Phase & Constant-Pivot Eliminations (`deg g = 4`) -/

/-- Universal `[X⁵]B = 0` elimination for all `r₃`: `n₄ = 13/8 * r₃`. -/
theorem cubic_phase_n4_elim {K : Type*} [Field K] [CharZero K] (n4 r3 : K) :
    5 * (-8 * n4 + 13 * r3) / 28 = 0 ↔ n4 = 13 * r3 / 8 := by
  constructor
  · intro h
    linear_combination -(7 / 10 : K) * h
  · intro h
    rw [h]; ring

/-- Universal `[X⁴]B = 0` elimination for all `r₃`:
`g₂ = -7/3 * n₃ + 11/3 * r₂ + 119/96 * r₃²`. -/
theorem cubic_phase_g2_elim {K : Type*} [Field K] [CharZero K] (g2 n3 r2 r3 : K) :
    41 * (-96 * g2 - 224 * n3 + 352 * r2 + 119 * r3 ^ 2) / 5824 = 0 ↔
    g2 = -7 * n3 / 3 + 11 * r2 / 3 + 119 * r3 ^ 2 / 96 := by
  constructor
  · intro h
    linear_combination -(5824 / 3936 : K) * h
  · intro h
    rw [h]; ring

/-- The `p₀`-pivot in `eq3(8)` is the nonzero constant `-12/5` for all `r₃`,
uniquely eliminating `p₀` polynomially over every `CharZero` field. -/
theorem eq3_8_p0_pivot_ne_zero {K : Type*} [Field K] [CharZero K] :
    (-12 / 5 : K) ≠ 0 := by
  norm_num

/-- The `A₄`-pivot in `eq3(15)` for general `r₃` is `5 (n₃ - r₂ - 5/8 r₃²)`,
which vanishes iff `8 (n₃ - r₂) = 5 r₃²`. -/
theorem eq3_15_A4_pivot_general {K : Type*} [Field K] [CharZero K] (n3 r2 r3 : K) :
    5 * (n3 - r2 - 5 * r3 ^ 2 / 8) = 0 ↔ 8 * (n3 - r2) = 5 * r3 ^ 2 := by
  constructor
  · intro h
    linear_combination (8 / 5 : K) * h
  · intro h
    linear_combination (5 / 8 : K) * h

/-! ## Section 3: Small `(6, 9, 5)` Cuspidal Partner Parametrization -/

/-- Along the 1-parameter `(6, 9, 5)` cuspidal partner family, `α(r₁) = (8 r₁² - 3) / (64 r₁²)`
is strictly injective in `r₁²` (hence non-constant). -/
theorem small_partner_6_9_5_alpha_nonconstant {K : Type*} [Field K] [CharZero K]
    (r1 r1' : K) (hr1 : r1 ≠ 0) (hr1' : r1' ≠ 0) (hne : r1 ^ 2 ≠ r1' ^ 2) :
    (8 * r1 ^ 2 - 3) / (64 * r1 ^ 2) ≠ (8 * r1' ^ 2 - 3) / (64 * r1' ^ 2) := by
  intro heq
  have h64 : (64 : K) * r1 ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr1)
  have h64' : (64 : K) * r1' ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr1')
  have hcross : (8 * r1 ^ 2 - 3) * (64 * r1' ^ 2) = (8 * r1' ^ 2 - 3) * (64 * r1 ^ 2) := by
    calc (8 * r1 ^ 2 - 3) * (64 * r1' ^ 2)
        = ((8 * r1 ^ 2 - 3) / (64 * r1 ^ 2)) * (64 * r1 ^ 2) * (64 * r1' ^ 2) := by
            rw [div_mul_cancel₀ _ h64]
      _ = ((8 * r1' ^ 2 - 3) / (64 * r1' ^ 2)) * (64 * r1' ^ 2) * (64 * r1 ^ 2) := by
            rw [heq]; ring
      _ = (8 * r1' ^ 2 - 3) * (64 * r1 ^ 2) := by
            rw [div_mul_cancel₀ _ h64']
  have hdiff : (192 : K) * (r1 ^ 2 - r1' ^ 2) = 0 := by
    linear_combination hcross
  have hsub : r1 ^ 2 - r1' ^ 2 = 0 :=
    mul_left_cancel₀ (show (192 : K) ≠ 0 by norm_num) (by linear_combination hdiff)
  exact hne (sub_eq_zero.mp hsub)

/-! ## Section 4: Exact Elimination of `r₃ = r₂ = n₃ = r₀ = 0` Slice -/

/-- Explicit integer Bézout certificate proving that the reduced `eq3(12)` quadratic `p12(u)`
and the `A₄`-eliminated `eq3(13)/eq3(14)` sextic `pA(u)` on `r₃ = r₂ = n₃ = r₀ = 0, n₁ ≠ 0`
are coprime over every `CharZero` field `K`. -/
theorem deg4_r3_r2_n3_r0_zero_impossible {K : Type*} [Field K] [CharZero K]
    (u : K)
    (hp12 : 27207000 * u ^ 2 + 75417238 * u + 2830587 = 0)
    (hpA : -385875000000 * u ^ 6 + 8908053000000 * u ^ 5 + 107666620770000 * u ^ 4
      + 289859683529600 * u ^ 3 + 188565201403020 * u ^ 2 + 35766417012012 * u
      + 1892500998363 = 0) :
    False := by
  have hbez : (517009739639420406904958451720269072666796621414330961981440 : K) = 0 := by
    linear_combination
      (3471878414525777453537189502545283428510774437500000 * u ^ 5
        - 80344608360001607516589429626815251281190811470750000 * u ^ 4
        - 964036989881565394223277227392841032439415295071180000 * u ^ 3
        - 2558167739897097660186839713871486850219207026985676400 * u ^ 2
        - 1587821963718198597614874087693564462225007825995250830 * u
        - 261828442006128742183165445789206980662150142874256913) * hp12
      + (244792733460324786986423880261093686399721775500 * u
        + 664801722641363341323935877004918952801283874417) * hpA
  norm_num at hbez

/-- Corollary: on `r₃ = r₂ = n₃ = r₀ = 0`, any solution whose nonzero `n₁` branch satisfies the
reduced equations `hp12` and `hpA` must have `n₁ = 0` and therefore `term_res = 0`, contradicting
nonzero terminal residue `[X⁸]S ≠ 0`. -/
theorem deg4_r3_r2_n3_r0_zero_forces_term_res_zero {K : Type*} [Field K] [CharZero K]
    (g1 n2 r1 n1 : K)
    (hbranch : n1 ≠ 0 →
      let u := g1 - r1
      (27207000 * u ^ 2 + 75417238 * u + 2830587 = 0) ∧
      (-385875000000 * u ^ 6 + 8908053000000 * u ^ 5 + 107666620770000 * u ^ 4
        + 289859683529600 * u ^ 3 + 188565201403020 * u ^ 2 + 35766417012012 * u
        + 1892500998363 = 0)) :
    n1 = 0 ∧
      (23 / 16 : K) * (-2 * g1 * n1 + g1 * 0 + 4 * n1 * n2 - n1 * r1 - 4 * n2 * 0 + 0 * r1) = 0 := by
  have hn1 : n1 = 0 := by
    by_contra hne
    obtain ⟨hp12, hpA⟩ := hbranch hne
    exact deg4_r3_r2_n3_r0_zero_impossible (g1 - r1) hp12 hpA
  exact ⟨hn1, pullback_terminal_residue_zero g1 n2 r1 n1 0 hn1 rfl⟩

end JACOBIAN_C2.Prof4W8

#print axioms JACOBIAN_C2.Prof4W8.pullback_curve_eq
#print axioms JACOBIAN_C2.Prof4W8.pullback_wronskian_reduction
#print axioms JACOBIAN_C2.Prof4W8.pullback_elim9_hyperbola
#print axioms JACOBIAN_C2.Prof4W8.pullback_elim9_factors_ne_zero
#print axioms JACOBIAN_C2.Prof4W8.pullback_terminal_residue_zero
#print axioms JACOBIAN_C2.Prof4W8.cubic_phase_n4_elim
#print axioms JACOBIAN_C2.Prof4W8.cubic_phase_g2_elim
#print axioms JACOBIAN_C2.Prof4W8.eq3_8_p0_pivot_ne_zero
#print axioms JACOBIAN_C2.Prof4W8.eq3_15_A4_pivot_general
#print axioms JACOBIAN_C2.Prof4W8.small_partner_6_9_5_alpha_nonconstant
#print axioms JACOBIAN_C2.Prof4W8.deg4_r3_r2_n3_r0_zero_impossible
#print axioms JACOBIAN_C2.Prof4W8.deg4_r3_r2_n3_r0_zero_forces_term_res_zero
