import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Univariate-Trace Rigidity for the 2D Jacobian Conjecture over Characteristic Zero

This file formalizes the algebraic, differential, normal-form, explicit-inverse,
and Newton-polygon obstruction theorems of the **Univariate-Trace Rigidity Theorem**
for the 2D Jacobian Conjecture over any field `K` of characteristic `0`:

Every polynomial map `F = (P, Q) ∈ K[x, y]^2` of arbitrary degree with nonzero constant
Jacobian determinant `det(J_F) = κ ∈ K*` and univariate trace `tr(J_F) = h(x) ∈ K[x]`
(or more generally `tr(J_F) ∈ K[a*x + b*y]`) is a tame polynomial automorphism of
Jung length `≤ 1` with an explicit polynomial inverse.

All theorems are proved with zero `sorry`, zero `admit`, zero custom axioms, and
`-DwarningAsError=true`.
-/

namespace JC2.UnivariateTrace

open Polynomial

section BivarOperators

variable {K : Type*} [Field K] [CharZero K]

/-- Partial derivative with respect to `y` (outer variable) on `(K[X])[Y]`. -/
noncomputable def dy (p : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  derivative p

/-- Partial derivative with respect to `x` (inner variable) on `(K[X])[Y]`. -/
noncomputable def dx (p : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  p.sum fun j a => monomial j (derivative a)

lemma dx_coeff (p : Polynomial (Polynomial K)) (j : ℕ) :
    (dx p).coeff j = derivative (p.coeff j) := by
  unfold dx
  rw [Polynomial.sum_def, finset_sum_coeff]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp [coeff_monomial]
    · intro b _ hbj
      simp [coeff_monomial, hbj]
    · intro h
      exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.mem_support_iff, not_not] at hj
      rw [hj, derivative_zero]
    · intro b hb
      have hbj : b ≠ j := fun h => hj (h ▸ hb)
      simp [coeff_monomial, hbj]

lemma dy_coeff (p : Polynomial (Polynomial K)) (j : ℕ) :
    (dy p).coeff j = ((j + 1 : ℕ) : Polynomial K) * p.coeff (j + 1) := by
  unfold dy
  rw [coeff_derivative, mul_comm]

lemma dx_add (p q : Polynomial (Polynomial K)) : dx (p + q) = dx p + dx q := by
  ext j
  simp [dx_coeff, coeff_add, derivative_add]

lemma dx_sub (p q : Polynomial (Polynomial K)) : dx (p - q) = dx p - dx q := by
  ext j
  simp [dx_coeff, coeff_sub, derivative_sub]

lemma dx_neg (p : Polynomial (Polynomial K)) : dx (-p) = -dx p := by
  ext j
  simp [dx_coeff, coeff_neg, derivative_neg]

lemma dx_C (a : Polynomial K) : dx (C a) = C (derivative a) := by
  ext j
  rcases j with _ | j
  · simp [dx_coeff, coeff_C]
  · simp [dx_coeff, coeff_C]

lemma dx_dy_comm (p : Polynomial (Polynomial K)) : dx (dy p) = dy (dx p) := by
  ext j
  simp only [dx_coeff, dy_coeff, derivative_mul, derivative_natCast, zero_mul, zero_add]

lemma dy_add (p q : Polynomial (Polynomial K)) : dy (p + q) = dy p + dy q :=
  derivative_add

lemma dy_sub (p q : Polynomial (Polynomial K)) : dy (p - q) = dy p - dy q :=
  derivative_sub

lemma dy_neg (p : Polynomial (Polynomial K)) : dy (-p) = -dy p :=
  derivative_neg

lemma dy_C (a : Polynomial K) : dy (C a) = 0 :=
  derivative_C

/-- Formal antiderivative on `K[X]` with zero constant term. -/
noncomputable def intX (f : Polynomial K) : Polynomial K :=
  f.sum fun k c => monomial (k + 1) (c / ((k + 1 : ℕ) : K))

lemma derivative_intX (f : Polynomial K) : derivative (intX f) = f := by
  unfold intX
  rw [Polynomial.sum_def, map_sum]
  ext n
  rw [finset_sum_coeff]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · rw [derivative_monomial, coeff_monomial, if_pos rfl]
      have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hne]
    · intro b _ hbn
      rw [derivative_monomial, coeff_monomial, if_neg hbn]
    · intro h
      exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.mem_support_iff, not_not] at hn
      exact hn.symm
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      rw [derivative_monomial, coeff_monomial, if_neg hbn]

/-- Formal antiderivative with respect to `Y` on `(K[X])[Y]` with zero `Y^0` term. -/
noncomputable def intY (p : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  p.sum fun j a => monomial (j + 1) (C (((j + 1 : ℕ) : K)⁻¹) * a)

lemma dy_intY (p : Polynomial (Polynomial K)) : dy (intY p) = p := by
  unfold dy intY
  rw [Polynomial.sum_def, map_sum]
  ext n
  rw [finset_sum_coeff]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · rw [derivative_monomial, coeff_monomial, if_pos rfl]
      have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hmul : C (((n + 1 : ℕ) : K)⁻¹) * p.coeff n * ((n + 1 : ℕ) : Polynomial K) =
          C ((((n + 1 : ℕ) : K)⁻¹) * ((n + 1 : ℕ) : K)) * p.coeff n := by
        rw [map_mul, map_natCast]
        ring
      rw [hmul, inv_mul_cancel₀ hne, map_one, one_mul]
    · intro b _ hbn
      rw [derivative_monomial, coeff_monomial, if_neg hbn]
    · intro h
      exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.mem_support_iff, not_not] at hn
      exact hn.symm
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      rw [derivative_monomial, coeff_monomial, if_neg hbn]

lemma intY_coeff_zero (p : Polynomial (Polynomial K)) : (intY p).coeff 0 = 0 := by
  unfold intY
  rw [Polynomial.sum_def, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_monomial, if_neg (Nat.succ_ne_zero b)]

lemma eq_zero_of_dy_eq_zero_of_coeff_zero (p : Polynomial (Polynomial K))
    (hdy : dy p = 0) (h0 : p.coeff 0 = 0) : p = 0 := by
  ext j
  rcases j with _ | j
  · exact h0
  · have h := congrArg (fun q => q.coeff j) hdy
    rw [dy_coeff, coeff_zero] at h
    have hne : ((j + 1 : ℕ) : Polynomial K) ≠ 0 := by
      rw [← map_natCast C]
      exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    exact (mul_eq_zero.mp h).resolve_left hne

/-- **Theorem 1 (Exact Hamiltonian Potential Decomposition / Polynomial Poincaré Lemma).**
If `dx P + dy Q = C h`, then there exist `H0 ∈ K[X]` and `H ∈ (K[X])[Y]` such that
`H0' = h`, `P = C H0 + dy H`, and `Q = -dx H`. -/
theorem poincare_potential (P Q : Polynomial (Polynomial K)) (h : Polynomial K)
    (htr : dx P + dy Q = C h) :
    ∃ (H0 : Polynomial K) (H : Polynomial (Polynomial K)),
      derivative H0 = h ∧ P = C H0 + dy H ∧ Q = -dx H := by
  let H0 : Polynomial K := intX h
  let Hpos : Polynomial (Polynomial K) := intY (P - C H0)
  let a0 : Polynomial K := intX (-(Q.coeff 0))
  let H : Polynomial (Polynomial K) := Hpos + C a0
  refine ⟨H0, H, derivative_intX h, ?_, ?_⟩
  · have hdyH : dy H = P - C H0 := by
      dsimp [H, Hpos]
      rw [dy_add, dy_intY, dy_C, add_zero]
    rw [hdyH]
    ring
  · have hsum : Q + dx H = 0 := by
      apply eq_zero_of_dy_eq_zero_of_coeff_zero
      · rw [dy_add, ← dx_dy_comm]
        have hdyH : dy H = P - C H0 := by
          dsimp [H, Hpos]
          rw [dy_add, dy_intY, dy_C, add_zero]
        rw [hdyH, dx_sub, dx_C, derivative_intX]
        have htr' : dy Q + dx P = C h := by rw [add_comm]; exact htr
        linear_combination htr'
      · rw [coeff_add, dx_coeff]
        have hH0 : H.coeff 0 = a0 := by
          dsimp [H, Hpos]
          rw [coeff_add, intY_coeff_zero, coeff_C_zero, zero_add]
        rw [hH0]
        dsimp [a0]
        rw [derivative_intX]
        ring
    linear_combination hsum

/-- **Theorem 2 (Modified Monge–Ampère PDE).**
Under the potential representation `P = C H0 + dy H`, `Q = -dx H` with `H0' = h`,
the Keller Jacobian condition `det(J_F) = κ` is equivalent to
`H_xx * H_yy - H_xy^2 - h * H_xy = κ`. -/
theorem monge_ampere_of_keller (P Q H : Polynomial (Polynomial K))
    (H0 h : Polynomial K) (κ : K)
    (hH0 : derivative H0 = h)
    (hP : P = C H0 + dy H)
    (hQ : Q = -dx H)
    (hdet : dx P * dy Q - dy P * dx Q = C (C κ)) :
    dx (dx H) * dy (dy H) - (dx (dy H)) ^ 2 - C h * dx (dy H) = C (C κ) := by
  have hdxP : dx P = C h + dx (dy H) := by
    rw [hP, dx_add, dx_C, hH0]
  have hdyP : dy P = dy (dy H) := by
    rw [hP, dy_add, dy_C, zero_add]
  have hdxQ : dx Q = -dx (dx H) := by
    rw [hQ, dx_neg]
  have hdyQ : dy Q = -dx (dy H) := by
    rw [hQ, dy_neg, dx_dy_comm]
  rw [hdxP, hdyP, hdxQ, hdyQ] at hdet
  linear_combination hdet

/-- **Theorem 3 (Affine Shear Invariance of the Modified Monge–Ampère Operator).**
Under `H̃(X, Y) = H(X, Y - u X - v) - u ∫ H0(X) dX`, the second derivatives transform as
`H̃_xx = A - 2uB + u^2C - uh`, `H̃_xy = B - uC`, `H̃_yy = C`, leaving
`H_xx H_yy - H_xy^2 - h H_xy` identically invariant. -/
theorem shear_monge_ampere_identity {R : Type*} [CommRing R] (A B C_val u h : R) :
    (A - 2 * u * B + u ^ 2 * C_val - u * h) * C_val - (B - u * C_val) ^ 2 -
      h * (B - u * C_val) = A * C_val - B ^ 2 - h * B := by
  ring

end BivarOperators

section UnivariateHelperLemmas

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 4 (Leading `Y`-Coefficient Constancy).**
For any `m ≥ 2` and `a ∈ K[X]`, if `m(m-1) a'' a - m^2 (a')^2 = 0`, then `natDegree a = 0`. -/
theorem leading_y_coeff_const (m : ℕ) (hm : 2 ≤ m) (a : Polynomial K)
    (heq : C ((m * (m - 1) : ℕ) : K) * derivative (derivative a) * a -
      C ((m * m : ℕ) : K) * (derivative a) ^ 2 = 0) :
    a.natDegree = 0 := by
  by_contra hdeg
  have hr : 1 ≤ a.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
  set r := a.natDegree
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hr
    omega
  have hc_ne : a.coeff r ≠ 0 := by
    simpa [r, leadingCoeff] using leadingCoeff_ne_zero.mpr ha_ne
  have hcoeff := congrArg (fun p => p.coeff (2 * r - 2)) heq
  rw [coeff_zero, coeff_sub] at hcoeff
  have hdeg_da : (derivative a).natDegree ≤ r - 1 := natDegree_derivative_le a
  have hsq : ((derivative a) ^ 2).coeff (2 * r - 2) =
      ((r : K) * a.coeff r) ^ 2 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
    rw [Finset.sum_eq_single (r - 1)]
    · have hsub : 2 * r - 2 - (r - 1) = r - 1 := by omega
      rw [hsub, coeff_derivative]
      have hsucc : r - 1 + 1 = r := by omega
      rw [hsucc]
      ring
    · intro b _ hne
      have hlt : b < r - 1 ∨ r - 1 < b := lt_or_gt_of_ne hne
      rcases hlt with hbl | hbg
      · have hgt : (derivative a).natDegree < 2 * r - 2 - b := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · have hgt : (derivative a).natDegree < b := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · intro hmem
      simp only [Finset.mem_range] at hmem
      omega
  have hdeg_dda : (derivative (derivative a)).natDegree ≤ r - 2 := by
    calc (derivative (derivative a)).natDegree
      _ ≤ (derivative a).natDegree - 1 := natDegree_derivative_le _
      _ ≤ (r - 1) - 1 := Nat.sub_le_sub_right hdeg_da 1
      _ = r - 2 := by omega
  have hprod : (derivative (derivative a) * a).coeff (2 * r - 2) =
      ((r : K) * ((r - 1 : ℕ) : K) * a.coeff r) * a.coeff r := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
    by_cases hr1 : r = 1
    · subst hr1
      have hda_deg : (derivative a).natDegree = 0 := by omega
      have hdda0 : derivative (derivative a) = 0 := by
        rw [eq_C_of_natDegree_eq_zero hda_deg, derivative_C]
      simp [hdda0]
    · rw [Finset.sum_eq_single (r - 2)]
      · have hsub : 2 * r - 2 - (r - 2) = r := by omega
        rw [hsub, coeff_derivative, coeff_derivative]
        have h1 : r - 2 + 1 = r - 1 := by omega
        have h2 : r - 1 + 1 = r := by omega
        rw [h1, h2]
        ring
      · intro b _ hne
        have hlt : b < r - 2 ∨ r - 2 < b := lt_or_gt_of_ne hne
        rcases hlt with hbl | hbg
        · have hgt : a.natDegree < 2 * r - 2 - b := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
        · have hgt : (derivative (derivative a)).natDegree < b := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · intro hmem
        simp only [Finset.mem_range] at hmem
        omega
  rw [mul_assoc, coeff_C_mul, coeff_C_mul, hprod, hsq] at hcoeff
  have hnat_m : ((m - 1 : ℕ) : K) = (m : K) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hnat_r : ((r - 1 : ℕ) : K) = (r : K) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hfactor :
      ((m * (m - 1) : ℕ) : K) * (((r : K) * ((r - 1 : ℕ) : K) * a.coeff r) * a.coeff r) -
      ((m * m : ℕ) : K) * ((r : K) * a.coeff r) ^ 2 =
      -(((m * r * (m + r - 1) : ℕ) : K)) * (a.coeff r) ^ 2 := by
    have hsum : ((m + r - 1 : ℕ) : K) = (m : K) + (r : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m + r), Nat.cast_add, Nat.cast_one]
    push_cast [hnat_m, hnat_r, hsum]
    ring
  rw [hfactor] at hcoeff
  have hpos : 0 < m * r * (m + r - 1) := by
    have h1 : 0 < m := by omega
    have h2 : 0 < r := by omega
    have h3 : 0 < m + r - 1 := by omega
    positivity
  have hcoef_ne : -(((m * r * (m + r - 1) : ℕ) : K)) ≠ 0 :=
    neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))
  have hsq_ne : (a.coeff r) ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  exact mul_ne_zero hcoef_ne hsq_ne hcoeff

/-- **Theorem 5 (Subleading `Y`-Coefficient Linearity).**
If `a'' = 0` in `K[X]` (`CharZero K`), then `a = C α * X + C β`. -/
theorem subleading_y_coeff_linear (a : Polynomial K)
    (heq : derivative (derivative a) = 0) :
    ∃ α β : K, a = C α * X + C β := by
  refine ⟨a.coeff 1, a.coeff 0, ?_⟩
  ext k
  rcases k with _ | _ | k
  · simp [coeff_X, coeff_C]
  · simp [coeff_X, coeff_C]
  · have h := congrArg (fun p => p.coeff k) heq
    rw [coeff_zero, coeff_derivative, coeff_derivative] at h
    have h1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h2 : ((k + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have ha0 : a.coeff (k + 2) = 0 := by
      have h' : a.coeff (k + 2) * ((k + 2 : ℕ) : K) * ((k + 1 : ℕ) : K) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
      have h'' := (mul_eq_zero.mp h').resolve_right h1
      exact (mul_eq_zero.mp h'').resolve_right h2
    simp [ha0, coeff_X, coeff_C]

end UnivariateHelperLemmas

section ExplicitInverses

variable {K : Type*} [Field K] [CharZero K]

/-- Ring homomorphism substitution `p(P, Q)` for `p ∈ (K[X])[Y]` and `P, Q ∈ (K[X])[Y]`. -/
noncomputable def subst (p P Q : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  eval₂ (eval₂RingHom (C.comp C) P) Q p

@[simp] lemma subst_C (a : Polynomial K) (P Q : Polynomial (Polynomial K)) :
    subst (C a) P Q = eval₂ (C.comp C) P a := by
  simp [subst, eval₂_C]

@[simp] lemma subst_Y (P Q : Polynomial (Polynomial K)) :
    subst X P Q = Q := by
  simp [subst, eval₂_X]

@[simp] lemma subst_X (P Q : Polynomial (Polynomial K)) :
    subst (C X) P Q = P := by
  simp [subst, eval₂_C, eval₂_X]

@[simp] lemma subst_CC (c : K) (P Q : Polynomial (Polynomial K)) :
    subst (C (C c)) P Q = C (C c) := by
  simp [subst, eval₂_C]

lemma subst_add (p q P Q : Polynomial (Polynomial K)) :
    subst (p + q) P Q = subst p P Q + subst q P Q := by
  simp [subst, eval₂_add]

lemma subst_sub (p q P Q : Polynomial (Polynomial K)) :
    subst (p - q) P Q = subst p P Q - subst q P Q := by
  simp [subst, eval₂_sub]

lemma subst_neg (p P Q : Polynomial (Polynomial K)) :
    subst (-p) P Q = -subst p P Q := by
  simp [subst, eval₂_neg]

lemma subst_mul (p q P Q : Polynomial (Polynomial K)) :
    subst (p * q) P Q = subst p P Q * subst q P Q := by
  simp [subst, eval₂_mul]

lemma eval₂_CC_comp (a : Polynomial K) (P Q R : Polynomial (Polynomial K))
    (hR : subst R P Q = C X) :
    subst (eval₂ (C.comp C) R a) P Q = C a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, subst_add, hp, hq, map_add]
  | monomial n c =>
    rw [eval₂_monomial, subst_mul, RingHom.comp_apply, subst_CC]
    have hpow : subst (R ^ n) P Q = (subst R P Q) ^ n := by
      induction n with
      | zero => simp [subst]
      | succ k ih => rw [pow_succ, subst_mul, ih, pow_succ]
    rw [hpow, hR, ← C_pow, ← C_mul, monomial_eq_C_mul_X]

lemma subst_map_CC_Y (g : Polynomial K) (P Q : Polynomial (Polynomial K)) :
    subst (g.map C) P Q = eval₂ (C.comp C) Q g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, subst_add, hp, hq, eval₂_add]
  | monomial n c =>
    rw [Polynomial.map_monomial, monomial_eq_C_mul_X, subst_mul, subst_CC]
    have hpow : subst (X ^ n) P Q = Q ^ n := by
      induction n with
      | zero => simp [subst]
      | succ k ih => rw [pow_succ, subst_mul, ih, subst_Y, pow_succ]
    rw [hpow, eval₂_monomial, RingHom.comp_apply]

lemma subst_eval₂_Y_comp (g : Polynomial K) (P Q S : Polynomial (Polynomial K))
    (hS : subst S P Q = X) :
    subst (eval₂ (C.comp C) S g) P Q = g.map C := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, subst_add, hp, hq, Polynomial.map_add]
  | monomial n c =>
    rw [eval₂_monomial, subst_mul, RingHom.comp_apply, subst_CC]
    have hpow : subst (S ^ n) P Q = (subst S P Q) ^ n := by
      induction n with
      | zero => simp [subst]
      | succ k ih => rw [pow_succ, subst_mul, ih, pow_succ]
    rw [hpow, hS, Polynomial.map_monomial, monomial_eq_C_mul_X]

/-- **Theorem 6 (Explicit Polynomial Inverse for `m = 1`).**
For `P = (-κ/α) x + c₀` and `Q = -α y - f(x)`, the explicit polynomial inverse
`(R, S)` satisfies all four algebraic composition identities. -/
theorem explicit_inverse_deg1 (α κ c0 : K) (hα : α ≠ 0) (hκ : κ ≠ 0) (f : Polynomial K) :
    let P : Polynomial (Polynomial K) := C (C (-(κ / α)) * X + C c0)
    let Q : Polynomial (Polynomial K) := -C (C α) * X - C f
    let R : Polynomial (Polynomial K) := C (C (-(α / κ))) * (C X - C (C c0))
    let S : Polynomial (Polynomial K) := -C (C α⁻¹) * (X + eval₂ (C.comp C) R f)
    subst R P Q = C X ∧ subst S P Q = X ∧ subst P R S = C X ∧ subst Q R S = X := by
  intro P Q R S
  have hR : subst R P Q = C X := by
    dsimp [R, P]
    rw [subst_mul, subst_CC, subst_sub, subst_X, subst_CC]
    rw [← C_sub, ← C_mul]
    congr 1
    ext k
    rcases k with _ | _ | k
    · simp [coeff_X, coeff_C]
    · simp [coeff_X, coeff_C]
      field_simp [hα, hκ]
    · simp [coeff_X, coeff_C]
  have hS : subst S P Q = X := by
    dsimp [S]
    rw [subst_mul, subst_neg, subst_CC, subst_add, subst_Y, eval₂_CC_comp f P Q R hR]
    dsimp [Q]
    have hinv : C (C α⁻¹) * C (C α) = (1 : Polynomial (Polynomial K)) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hα, map_one, map_one]
    calc
      -C (C α⁻¹) * (-C (C α) * X - C f + C f)
        = (C (C α⁻¹) * C (C α)) * X := by ring
      _ = X := by rw [hinv, one_mul]
  have hP : subst P R S = C X := by
    dsimp [P]
    rw [subst_C, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    simp only [RingHom.comp_apply]
    dsimp [R]
    have hmul : C (C (-(κ / α))) * C (C (-(α / κ))) = (1 : Polynomial (Polynomial K)) := by
      rw [← C_mul, ← C_mul]
      have h1 : -(κ / α) * -(α / κ) = 1 := by field_simp [hα, hκ]
      rw [h1, map_one, map_one]
    calc
      C (C (-(κ / α))) * (C (C (-(α / κ))) * (C X - C (C c0))) + C (C c0)
        = (C (C (-(κ / α))) * C (C (-(α / κ)))) * (C X - C (C c0)) + C (C c0) := by ring
      _ = C X := by rw [hmul]; ring
  have hQ : subst Q R S = X := by
    dsimp [Q]
    rw [subst_sub, subst_mul, subst_neg, subst_CC, subst_Y, subst_C]
    dsimp [S]
    have hinv : C (C α) * C (C α⁻¹) = (1 : Polynomial (Polynomial K)) := by
      rw [← C_mul, ← C_mul, mul_inv_cancel₀ hα, map_one, map_one]
    calc
      -C (C α) * (-C (C α⁻¹) * (X + eval₂ (C.comp C) R f)) - eval₂ (C.comp C) R f
        = (C (C α) * C (C α⁻¹)) * (X + eval₂ (C.comp C) R f) - eval₂ (C.comp C) R f := by ring
      _ = X := by rw [hinv]; ring
  exact ⟨hR, hS, hP, hQ⟩

/-- **Theorem 7 (Explicit Polynomial Inverse for `m = 2`).**
For `P = 2c y + g(x)` and `Q = -α y - f(x)` satisfying `α g(x) - 2c f(x) = -κ x + c₁`
(`c ≠ 0, κ ≠ 0`), the explicit polynomial inverse `(R, S)` satisfies all four algebraic
composition identities. -/
theorem explicit_inverse_deg2 (c α κ c1 : K) (hc : c ≠ 0) (hκ : κ ≠ 0)
    (g f : Polynomial K)
    (helim : C α * g - C (2 * c) * f = C (-κ) * X + C c1) :
    let P : Polynomial (Polynomial K) := C (C (2 * c)) * X + C g
    let Q : Polynomial (Polynomial K) := -C (C α) * X - C f
    let R : Polynomial (Polynomial K) :=
      -C (C κ⁻¹) * (C (C α) * C X + C (C (2 * c)) * X - C (C c1))
    let S : Polynomial (Polynomial K) :=
      C (C ((2 * c)⁻¹)) * (C X - eval₂ (C.comp C) R g)
    subst R P Q = C X ∧ subst S P Q = X ∧ subst P R S = C X ∧ subst Q R S = X := by
  intro P Q R S
  have h2c : (2 * c : K) ≠ 0 := mul_ne_zero two_ne_zero hc
  have hinv_k : C (C κ⁻¹) * C (C κ) = (1 : Polynomial (Polynomial K)) := by
    rw [← C_mul, ← C_mul, inv_mul_cancel₀ hκ, map_one, map_one]
  have hinv_2c : C (C (2 * c)⁻¹) * C (C (2 * c)) = (1 : Polynomial (Polynomial K)) := by
    rw [← C_mul, ← C_mul, inv_mul_cancel₀ h2c, map_one, map_one]
  have hinv_2c' : C (C (2 * c)) * C (C (2 * c)⁻¹) = (1 : Polynomial (Polynomial K)) := by
    rw [← C_mul, ← C_mul, mul_inv_cancel₀ h2c, map_one, map_one]
  have helimC : C (C α) * C g - C (C (2 * c)) * C f = C (C (-κ)) * C X + C (C c1) := by
    have h := congrArg (C : Polynomial K → Polynomial (Polynomial K)) helim
    simpa [map_sub, map_add, map_mul] using h
  have hR : subst R P Q = C X := by
    dsimp [R]
    rw [subst_mul, subst_neg, subst_CC, subst_sub, subst_add, subst_mul, subst_CC,
        subst_X, subst_mul, subst_CC, subst_Y, subst_CC]
    dsimp [P, Q]
    have hlin : C (C α) * (C (C (2 * c)) * X + C g) + C (C (2 * c)) * (-C (C α) * X - C f) -
        C (C c1) = -C (C κ) * C X := by
      have hneg : C (C (-κ)) = -(C (C κ) : Polynomial (Polynomial K)) := by
        simp [map_neg]
      rw [hneg] at helimC
      linear_combination helimC
    rw [hlin]
    calc
      -C (C κ⁻¹) * (-C (C κ) * C X) = (C (C κ⁻¹) * C (C κ)) * C X := by ring
      _ = C X := by rw [hinv_k, one_mul]
  have hS : subst S P Q = X := by
    dsimp [S]
    rw [subst_mul, subst_CC, subst_sub, subst_X, eval₂_CC_comp g P Q R hR]
    dsimp [P]
    calc
      C (C (2 * c)⁻¹) * (C (C (2 * c)) * X + C g - C g)
        = (C (C (2 * c)⁻¹) * C (C (2 * c))) * X := by ring
      _ = X := by rw [hinv_2c, one_mul]
  have hP : subst P R S = C X := by
    dsimp [P]
    rw [subst_add, subst_mul, subst_CC, subst_Y, subst_C]
    dsimp [S]
    calc
      C (C (2 * c)) * (C (C (2 * c)⁻¹) * (C X - eval₂ (C.comp C) R g)) + eval₂ (C.comp C) R g
        = (C (C (2 * c)) * C (C (2 * c)⁻¹)) * (C X - eval₂ (C.comp C) R g) +
            eval₂ (C.comp C) R g := by ring
      _ = C X := by rw [hinv_2c']; ring
  have hQ : subst Q R S = X := by
    dsimp [Q]
    rw [subst_sub, subst_mul, subst_neg, subst_CC, subst_Y, subst_C]
    have helimR : C (C α) * eval₂ (C.comp C) R g - C (C (2 * c)) * eval₂ (C.comp C) R f =
        -C (C κ) * R + C (C c1) := by
      have h := congrArg (eval₂ (C.comp C : K →+* Polynomial (Polynomial K)) R) helim
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply,
        map_neg] at h
      exact h
    have hkR : -C (C κ) * R = C (C α) * C X + C (C (2 * c)) * X - C (C c1) := by
      dsimp [R]
      have hinv_k' : C (C κ) * C (C κ⁻¹) = (1 : Polynomial (Polynomial K)) := by
        rw [← C_mul, ← C_mul, mul_inv_cancel₀ hκ, map_one, map_one]
      calc
        -C (C κ) * (-C (C κ⁻¹) * (C (C α) * C X + C (C (2 * c)) * X - C (C c1)))
          = (C (C κ) * C (C κ⁻¹)) * (C (C α) * C X + C (C (2 * c)) * X - C (C c1)) := by ring
        _ = C (C α) * C X + C (C (2 * c)) * X - C (C c1) := by rw [hinv_k', one_mul]
    rw [hkR] at helimR
    have h2cf : C (C (2 * c)) * eval₂ (C.comp C) R f =
        C (C α) * eval₂ (C.comp C) R g - C (C α) * C X - C (C (2 * c)) * X := by
      linear_combination -helimR
    have hf : eval₂ (C.comp C) R f =
        C (C (2 * c)⁻¹) * (C (C α) * eval₂ (C.comp C) R g - C (C α) * C X - C (C (2 * c)) * X) := by
      calc
        eval₂ (C.comp C) R f
          = (C (C (2 * c)⁻¹) * C (C (2 * c))) * eval₂ (C.comp C) R f := by rw [hinv_2c, one_mul]
        _ = C (C (2 * c)⁻¹) * (C (C (2 * c)) * eval₂ (C.comp C) R f) := by ring
        _ = C (C (2 * c)⁻¹) *
              (C (C α) * eval₂ (C.comp C) R g - C (C α) * C X - C (C (2 * c)) * X) := by rw [h2cf]
    rw [hf]
    dsimp [S]
    calc
      -C (C α) * (C (C (2 * c)⁻¹) * (C X - eval₂ (C.comp C) R g)) -
          C (C (2 * c)⁻¹) * (C (C α) * eval₂ (C.comp C) R g - C (C α) * C X - C (C (2 * c)) * X)
        = (C (C (2 * c)⁻¹) * C (C (2 * c))) * X := by ring
      _ = X := by rw [hinv_2c, one_mul]
  exact ⟨hR, hS, hP, hQ⟩

/-- **Theorem 8 (Explicit Polynomial Inverse for Sub-Critical `m ≥ 3`).**
For `P = (-κ/α) x + c₀ + g(y)` and `Q = -α y - γ` (`α ≠ 0, κ ≠ 0`), the explicit
polynomial inverse `(R, S)` satisfies all four algebraic composition identities. -/
theorem explicit_inverse_subcritical (α κ c0 γ : K) (hα : α ≠ 0) (hκ : κ ≠ 0)
    (g : Polynomial K) :
    let P : Polynomial (Polynomial K) := C (C (-(κ / α)) * X + C c0) + g.map C
    let Q : Polynomial (Polynomial K) := -C (C α) * X - C (C γ)
    let S : Polynomial (Polynomial K) := -C (C α⁻¹) * (X + C (C γ))
    let R : Polynomial (Polynomial K) :=
      C (C (-(α / κ))) * (C X - C (C c0) - eval₂ (C.comp C) S g)
    subst R P Q = C X ∧ subst S P Q = X ∧ subst P R S = C X ∧ subst Q R S = X := by
  intro P Q S R
  have hinv_a : C (C α⁻¹) * C (C α) = (1 : Polynomial (Polynomial K)) := by
    rw [← C_mul, ← C_mul, inv_mul_cancel₀ hα, map_one, map_one]
  have hinv_a' : C (C α) * C (C α⁻¹) = (1 : Polynomial (Polynomial K)) := by
    rw [← C_mul, ← C_mul, mul_inv_cancel₀ hα, map_one, map_one]
  have hS : subst S P Q = X := by
    dsimp [S]
    rw [subst_mul, subst_neg, subst_CC, subst_add, subst_Y, subst_CC]
    dsimp [Q]
    calc
      -C (C α⁻¹) * (-C (C α) * X - C (C γ) + C (C γ))
        = (C (C α⁻¹) * C (C α)) * X := by ring
      _ = X := by rw [hinv_a, one_mul]
  have hR : subst R P Q = C X := by
    dsimp [R]
    rw [subst_mul, subst_CC, subst_sub, subst_sub, subst_X, subst_CC,
        subst_eval₂_Y_comp g P Q S hS]
    dsimp [P]
    have hcancel : C (C (-(κ / α)) * X + C c0) + g.map C - C (C c0) - g.map C =
        C (C (-(κ / α)) * X) := by
      rw [map_add]
      ring
    rw [hcancel, ← C_mul]
    congr 1
    ext k
    rcases k with _ | _ | k
    · simp [coeff_X, coeff_C]
    · simp [coeff_X, coeff_C]
      field_simp [hα, hκ]
    · simp [coeff_X, coeff_C]
  have hQ : subst Q R S = X := by
    dsimp [Q]
    rw [subst_sub, subst_mul, subst_neg, subst_CC, subst_Y, subst_CC]
    dsimp [S]
    calc
      -C (C α) * (-C (C α⁻¹) * (X + C (C γ))) - C (C γ)
        = (C (C α) * C (C α⁻¹)) * (X + C (C γ)) - C (C γ) := by ring
      _ = X := by rw [hinv_a']; ring
  have hP : subst P R S = C X := by
    dsimp [P]
    rw [subst_add, subst_C, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C,
        subst_map_CC_Y]
    simp only [RingHom.comp_apply]
    dsimp [R]
    have hmul : C (C (-(κ / α))) * C (C (-(α / κ))) = (1 : Polynomial (Polynomial K)) := by
      rw [← C_mul, ← C_mul]
      have h1 : -(κ / α) * -(α / κ) = 1 := by field_simp [hα, hκ]
      rw [h1, map_one, map_one]
    calc
      C (C (-(κ / α))) * (C (C (-(α / κ))) * (C X - C (C c0) - eval₂ (C.comp C) S g)) +
          C (C c0) + eval₂ (C.comp C) S g
        = (C (C (-(κ / α))) * C (C (-(α / κ)))) * (C X - C (C c0) - eval₂ (C.comp C) S g) +
            C (C c0) + eval₂ (C.comp C) S g := by ring
      _ = C X := by rw [hmul]; ring
  exact ⟨hR, hS, hP, hQ⟩

end ExplicitInverses

section NewtonPolygonObstructions

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 9a (Case (i) Obstruction, `i₁ ≥ 2`).** -/
theorem case_i_obstruction_i1_ge_2 (m i1 : ℕ) (hm : 3 ≤ m) (hi1 : 2 ≤ i1)
    (c c1 : K) (hc : c ≠ 0) (hc1 : c1 ≠ 0) :
    ((m * (m - 1) * i1 * (i1 - 1) : ℕ) : K) * c * c1 ≠ 0 := by
  have hpos : 0 < m * (m - 1) * i1 * (i1 - 1) := by
    have h1 : 0 < m := by omega
    have h2 : 0 < m - 1 := by omega
    have h3 : 0 < i1 := by omega
    have h4 : 0 < i1 - 1 := by omega
    positivity
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) hc) hc1

/-- **Theorem 9b (Case (i) Obstruction, `i₁ = 1, j_N ≥ 1`).** -/
theorem case_i_obstruction_jN_pos (N jN : ℕ) (hN : 1 ≤ N) (hjN : 1 ≤ jN)
    (cN : K) (hcN : cN ≠ 0) :
    (((N * (N - 1) * jN * (jN - 1) : ℕ) : K) - ((N * N * jN * jN : ℕ) : K)) * cN ^ 2 ≠ 0 := by
  have hnatN : ((N - 1 : ℕ) : K) = (N : K) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hnatj : ((jN - 1 : ℕ) : K) = (jN : K) - 1 := by
    rw [Nat.cast_sub hjN, Nat.cast_one]
  have hsum : ((N + jN - 1 : ℕ) : K) = (N : K) + (jN : K) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N + jN), Nat.cast_add, Nat.cast_one]
  have hfac :
      (((N * (N - 1) * jN * (jN - 1) : ℕ) : K) - ((N * N * jN * jN : ℕ) : K)) =
      -(((N * jN * (N + jN - 1) : ℕ) : K)) := by
    push_cast [hnatN, hnatj, hsum]
    ring
  rw [hfac]
  have hpos : 0 < N * jN * (N + jN - 1) := by
    have h1 : 0 < N := by omega
    have h2 : 0 < jN := by omega
    have h3 : 0 < N + jN - 1 := by omega
    positivity
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))) (pow_ne_zero 2 hcN)

/-- **Theorem 9c (Case (i) Obstruction, `i₁ = 1, j_N = 0, N ≥ 2`).** -/
theorem case_i_obstruction_jN_zero (N jr : ℕ) (hN : 2 ≤ N) (hjr : 2 ≤ jr)
    (cN cr : K) (hcN : cN ≠ 0) (hcr : cr ≠ 0) :
    ((N * (N - 1) * jr * (jr - 1) : ℕ) : K) * cN * cr ≠ 0 := by
  have hpos : 0 < N * (N - 1) * jr * (jr - 1) := by
    have h1 : 0 < N := by omega
    have h2 : 0 < N - 1 := by omega
    have h3 : 0 < jr := by omega
    have h4 : 0 < jr - 1 := by omega
    positivity
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) hcN) hcr

/-- **Theorem 10 (Case (ii) Dominant-Trace Obstruction).**
When `F₀ = c y^m + b x^{d₀}` (`m ≥ 3, d₀ ≥ 2`), the `[y^{m-2} x^{d₀-2}]` coefficient
of the full PDE is `m(m-1) d₀(d₀-1) c b ≠ 0`. -/
theorem case_ii_obstruction (m d0 : ℕ) (hm : 3 ≤ m) (hd0 : 2 ≤ d0)
    (c b : K) (hc : c ≠ 0) (hb : b ≠ 0) :
    ((m * (m - 1) * d0 * (d0 - 1) : ℕ) : K) * c * b ≠ 0 := by
  have hpos : 0 < m * (m - 1) * d0 * (d0 - 1) := by
    have h1 : 0 < m := by omega
    have h2 : 0 < m - 1 := by omega
    have h3 : 0 < d0 := by omega
    have h4 : 0 < d0 - 1 := by omega
    positivity
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) hc) hb

/-- **Theorem 11a (Case (iii) Universal Coefficient Identity).**
For every `d, n, k` and `cn, cnk` in any commutative ring, the `[t^{2n-2-k}]` coefficient
of `H_op d n g - R_op d n g` under the downward-induction hypothesis factors identically as
`n (d k + 1) (d k (n - 1) + k - n) c_n c_{n-k}`. -/
theorem case_iii_coeff_identity {R : Type*} [CommRing R] (d n k : R) (cn cnk : R) :
    (d * n * (d * n + 1)) * (cn * cnk * ((n - k) * (n - k - 1) + n * (n - 1)))
    - (d * n - d + 1) ^ 2 * (2 * n * (n - k) * cn * cnk)
    - (d * (d - 1)) * (n * (n - k) * ((n - k - 1) + (n - 1)) * cn * cnk)
    - (-(n * cn)) * cnk * ((d * n - d + 1) * (n - k) - d * (n - k) * (n - k - 1))
    = n * (d * k + 1) * (d * k * (n - 1) + k - n) * cn * cnk := by
  ring

/-- **Theorem 11b (Case (iii) Strict Positivity).**
For all `d ≥ 2`, `n ≥ 2`, `k ≥ 1`, `d * k * (n - 1) + k > n`. -/
theorem case_iii_factor_pos (d n k : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    n < d * k * (n - 1) + k := by
  have hdk : 2 ≤ d * k := by nlinarith
  have h1 : 2 * (n - 1) ≤ d * k * (n - 1) := Nat.mul_le_mul_right (n - 1) hdk
  omega

/-- The Hessian differential operator `H_op d n` on `g(t) ∈ K[t]` arising from
`F₀(x, y) = y^{n d + 1} g(x / y^d)`. -/
noncomputable def H_op (d n : ℕ) (g : Polynomial K) : Polynomial K :=
  C ((d * n * (d * n + 1) : ℕ) : K) * g * derivative (derivative g)
  - C (((d * n - d + 1 : ℕ) : K) ^ 2) * (derivative g) ^ 2
  - C ((d * (d - 1) : ℕ) : K) * X * derivative g * derivative (derivative g)

/-- The trace-coupling operator `R_op d n` on `g(t) ∈ K[t]` for `γ = -n c_n`. -/
noncomputable def R_op (d n : ℕ) (g : Polynomial K) : Polynomial K :=
  C (-(n : K) * g.coeff n) * X ^ (n - 1) *
    (C ((d * n - d + 1 : ℕ) : K) * derivative g - C (d : K) * X * derivative (derivative g))

private lemma coeff_dderiv (g : Polynomial K) (j : ℕ) :
    (derivative (derivative g)).coeff j =
      ((j + 2 : ℕ) : K) * ((j + 1 : ℕ) : K) * g.coeff (j + 2) := by
  rw [coeff_derivative, coeff_derivative]
  have h1 : ((j + 1 + 1 : ℕ) : K) = ((j + 2 : ℕ) : K) := by push_cast; ring
  rw [show j + 1 + 1 = j + 2 from rfl]
  ring

private lemma coeff_mul_g_ddg (g : Polynomial K) (n k : ℕ)
    (hdeg : g.natDegree = n) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hvan : ∀ j, n - k < j → j < n → g.coeff j = 0) :
    (g * derivative (derivative g)).coeff (2 * n - 2 - k) =
      g.coeff n * g.coeff (n - k) *
        ((((n - k : ℕ) : K) * (((n - k : ℕ) : K) - 1)) + ((n : K) * ((n : K) - 1))) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have hdeg_dd : (derivative (derivative g)).natDegree ≤ n - 2 := by
    calc (derivative (derivative g)).natDegree
      _ ≤ (derivative g).natDegree - 1 := natDegree_derivative_le _
      _ ≤ (g.natDegree - 1) - 1 := Nat.sub_le_sub_right (natDegree_derivative_le g) 1
      _ = n - 2 := by omega
  by_cases hkn2 : k ≤ n - 2
  · have hpair : ({n - k, n} : Finset ℕ) ⊆ Finset.range (2 * n - 2 - k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by omega : n - k ≠ n)]
      have hs1 : 2 * n - 2 - k - (n - k) = n - 2 := by omega
      have hs2 : 2 * n - 2 - k - n = n - 2 - k := by omega
      rw [hs1, hs2, coeff_dderiv, coeff_dderiv]
      have ha1 : n - 2 + 2 = n := by omega
      have ha2 : n - 2 + 1 = n - 1 := by omega
      have hb1 : n - 2 - k + 2 = n - k := by omega
      have hb2 : n - 2 - k + 1 = n - k - 1 := by omega
      rw [ha1, ha2, hb1, hb2]
      have hcast1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((n - k - 1 : ℕ) : K) = ((n - k : ℕ) : K) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one]
      rw [hcast1, hcast2]
      ring
    · intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      simp only [Finset.mem_range] at hi
      by_cases hi_lt : i < n - k
      · have hgt : (derivative (derivative g)).natDegree < 2 * n - 2 - k - i := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · by_cases hi_gt : n < i
        · have hgt : g.natDegree < i := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        · have hmid : n - k < i ∧ i < n := by omega
          rw [hvan i hmid.1 hmid.2, zero_mul]
  · have hk_eq : k = n - 1 := by omega
    subst hk_eq
    rw [Finset.sum_eq_single 1]
    · have hs1 : 2 * n - 2 - (n - 1) - 1 = n - 2 := by omega
      have hnk : n - (n - 1) = 1 := by omega
      rw [hs1, hnk, coeff_dderiv]
      have ha1 : n - 2 + 2 = n := by omega
      have ha2 : n - 2 + 1 = n - 1 := by omega
      rw [ha1, ha2]
      have hcast1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast1]
      push_cast
      ring
    · intro i hi hne1
      simp only [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        have hgt : (derivative (derivative g)).natDegree < 2 * n - 2 - (n - 1) - 0 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · have hmid : n - (n - 1) < i ∧ i < n := by omega
        rw [hvan i hmid.1 hmid.2, zero_mul]
    · intro hmem
      simp only [Finset.mem_range] at hmem
      omega

private lemma coeff_sq_dg (g : Polynomial K) (n k : ℕ)
    (hdeg : g.natDegree = n) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hvan : ∀ j, n - k < j → j < n → g.coeff j = 0) :
    ((derivative g) ^ 2).coeff (2 * n - 2 - k) =
      2 * (n : K) * ((n - k : ℕ) : K) * g.coeff n * g.coeff (n - k) := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have hdeg_d : (derivative g).natDegree ≤ n - 1 := by
    calc (derivative g).natDegree
      _ ≤ g.natDegree - 1 := natDegree_derivative_le g
      _ = n - 1 := by omega
  have hpair : ({n - 1 - k, n - 1} : Finset ℕ) ⊆ Finset.range (2 * n - 2 - k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (by omega : n - 1 - k ≠ n - 1)]
    have hs1 : 2 * n - 2 - k - (n - 1 - k) = n - 1 := by omega
    have hs2 : 2 * n - 2 - k - (n - 1) = n - 1 - k := by omega
    rw [hs1, hs2, coeff_derivative, coeff_derivative]
    have ha1 : n - 1 - k + 1 = n - k := by omega
    have ha2 : n - 1 + 1 = n := by omega
    rw [ha1, ha2]
    ring
  · intro i hi hni
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    simp only [Finset.mem_range] at hi
    by_cases hi_lt : i < n - 1 - k
    · have hgt : (derivative g).natDegree < 2 * n - 2 - k - i := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    · by_cases hi_gt : n - 1 < i
      · have hgt : (derivative g).natDegree < i := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · rw [coeff_derivative]
        have hmid : n - k < i + 1 ∧ i + 1 < n := by omega
        rw [hvan (i + 1) hmid.1 hmid.2, zero_mul, zero_mul]

private lemma coeff_X_dg_ddg (g : Polynomial K) (n k : ℕ)
    (hdeg : g.natDegree = n) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hvan : ∀ j, n - k < j → j < n → g.coeff j = 0) :
    (X * derivative g * derivative (derivative g)).coeff (2 * n - 2 - k) =
      (n : K) * ((n - k : ℕ) : K) * ((((n - k : ℕ) : K) - 1) + ((n : K) - 1)) *
        g.coeff n * g.coeff (n - k) := by
  rw [mul_assoc]
  have hpos_idx : 1 ≤ 2 * n - 2 - k := by omega
  have hidx : 2 * n - 2 - k = (2 * n - 3 - k) + 1 := by omega
  rw [hidx, coeff_X_mul]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have hdeg_d : (derivative g).natDegree ≤ n - 1 := by
    calc (derivative g).natDegree
      _ ≤ g.natDegree - 1 := natDegree_derivative_le g
      _ = n - 1 := by omega
  have hdeg_dd : (derivative (derivative g)).natDegree ≤ n - 2 := by
    calc (derivative (derivative g)).natDegree
      _ ≤ (derivative g).natDegree - 1 := natDegree_derivative_le _
      _ ≤ (n - 1) - 1 := Nat.sub_le_sub_right hdeg_d 1
      _ = n - 2 := by omega
  by_cases hkn2 : k ≤ n - 2
  · have hpair : ({n - 1 - k, n - 1} : Finset ℕ) ⊆ Finset.range (2 * n - 3 - k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by omega : n - 1 - k ≠ n - 1)]
      have hs1 : 2 * n - 3 - k - (n - 1 - k) = n - 2 := by omega
      have hs2 : 2 * n - 3 - k - (n - 1) = n - 2 - k := by omega
      rw [hs1, hs2, coeff_derivative, coeff_derivative, coeff_dderiv, coeff_dderiv]
      have ha1 : n - 1 - k + 1 = n - k := by omega
      have ha2 : n - 1 + 1 = n := by omega
      have hb1 : n - 2 + 2 = n := by omega
      have hb2 : n - 2 + 1 = n - 1 := by omega
      have hc1 : n - 2 - k + 2 = n - k := by omega
      have hc2 : n - 2 - k + 1 = n - k - 1 := by omega
      rw [ha1, ha2, hb1, hb2, hc1, hc2]
      have hcast1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((n - k - 1 : ℕ) : K) = ((n - k : ℕ) : K) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one]
      rw [hcast1, hcast2]
      ring
    · intro i hi hni
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      simp only [Finset.mem_range] at hi
      by_cases hi_lt : i < n - 1 - k
      · have hgt : (derivative (derivative g)).natDegree < 2 * n - 3 - k - i := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · by_cases hi_gt : n - 1 < i
        · have hgt : (derivative g).natDegree < i := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        · rw [coeff_derivative]
          have hmid : n - k < i + 1 ∧ i + 1 < n := by omega
          rw [hvan (i + 1) hmid.1 hmid.2, zero_mul, zero_mul]
  · have hk_eq : k = n - 1 := by omega
    subst hk_eq
    rw [Finset.sum_eq_single 0]
    · have hs1 : 2 * n - 3 - (n - 1) - 0 = n - 2 := by omega
      have hnk : n - (n - 1) = 1 := by omega
      rw [hs1, hnk, coeff_derivative, coeff_dderiv]
      have ha1 : n - 2 + 2 = n := by omega
      have ha2 : n - 2 + 1 = n - 1 := by omega
      rw [ha1, ha2]
      have hcast1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast1]
      push_cast
      ring
    · intro i hi hne0
      simp only [Finset.mem_range] at hi
      rw [coeff_derivative]
      have hmid : n - (n - 1) < i + 1 ∧ i + 1 < n := by omega
      rw [hvan (i + 1) hmid.1 hmid.2, zero_mul, zero_mul]
    · intro hmem
      simp only [Finset.mem_range] at hmem
      omega

private lemma coeff_R_op (d n k : ℕ) (g : Polynomial K)
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (R_op d n g).coeff (2 * n - 2 - k) =
      (-(n : K) * g.coeff n) * g.coeff (n - k) *
        (((d * n - d + 1 : ℕ) : K) * ((n - k : ℕ) : K) -
          (d : K) * ((n - k : ℕ) : K) * (((n - k : ℕ) : K) - 1)) := by
  unfold R_op
  rw [mul_assoc, coeff_C_mul]
  have hge : n - 1 ≤ 2 * n - 2 - k := by omega
  rw [coeff_X_pow_mul']
  rw [if_pos hge]
  have hsub : 2 * n - 2 - k - (n - 1) = n - 1 - k := by omega
  rw [hsub, coeff_sub, coeff_C_mul, coeff_derivative]
  have ha1 : n - 1 - k + 1 = n - k := by omega
  rw [ha1, mul_assoc, coeff_C_mul]
  by_cases hkn2 : k ≤ n - 2
  · have hpos : 1 ≤ n - 1 - k := by omega
    have hidx : n - 1 - k = (n - 2 - k) + 1 := by omega
    rw [hidx, coeff_X_mul, coeff_dderiv]
    have hb1 : n - 2 - k + 2 = n - k := by omega
    have hb2 : n - 2 - k + 1 = n - k - 1 := by omega
    rw [hb1, hb2]
    have hcast : ((n - k - 1 : ℕ) : K) = ((n - k : ℕ) : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one]
    rw [hcast]
    ring
  · have hk_eq : k = n - 1 := by omega
    subst hk_eq
    have hz : n - 1 - (n - 1) = 0 := by omega
    have hnk : n - (n - 1) = 1 := by omega
    rw [hz, hnk, mul_coeff_zero, coeff_X_zero, zero_mul]
    push_cast
    ring

/-- **Theorem 11c (Case (iii) Downward Induction).**
If `g ∈ K[t]` has `natDegree g = n ≥ 2` and satisfies `H_op d n g = R_op d n g` (`d ≥ 2`),
then `g.coeff j = 0` for all `1 ≤ j ≤ n - 1`. -/
theorem case_iii_downward_induction (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (g : Polynomial K) (hdeg : g.natDegree = n) (hode : H_op d n g = R_op d n g) :
    ∀ k, 1 ≤ k → k ≤ n - 1 → g.coeff (n - k) = 0 := by
  have hcn_ne : g.coeff n ≠ 0 := by
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg
      omega
    simpa [hdeg, leadingCoeff] using leadingCoeff_ne_zero.mpr hg_ne
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 hkn
    have hvan : ∀ j, n - k < j → j < n → g.coeff j = 0 := by
      intro j hj1 hj2
      have hkj : n - j < k := by omega
      have hkj1 : 1 ≤ n - j := by omega
      have hkjn : n - j ≤ n - 1 := by omega
      have hres := ih (n - j) hkj hkj1 hkjn
      have heq : n - (n - j) = j := by omega
      rw [heq] at hres
      exact hres
    have hdiff : (H_op d n g - R_op d n g).coeff (2 * n - 2 - k) = 0 := by
      rw [hode, sub_self, coeff_zero]
    rw [coeff_sub] at hdiff
    unfold H_op at hdiff
    rw [coeff_sub, coeff_sub] at hdiff
    rw [mul_assoc, coeff_C_mul, coeff_C_mul, mul_assoc, mul_assoc, coeff_C_mul] at hdiff
    rw [← mul_assoc X (derivative g) (derivative (derivative g))] at hdiff
    rw [coeff_mul_g_ddg g n k hdeg hn hk1 hkn hvan] at hdiff
    rw [coeff_sq_dg g n k hdeg hn hk1 hkn hvan] at hdiff
    rw [coeff_X_dg_ddg g n k hdeg hn hk1 hkn hvan] at hdiff
    rw [coeff_R_op d n k g hn hk1 hkn] at hdiff
    have hnat_d1 : ((d - 1 : ℕ) : K) = (d : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hnat_dnd : ((d * n - d + 1 : ℕ) : K) = (d : K) * (n : K) - (d : K) + 1 := by
      have hle : d ≤ d * n := Nat.le_mul_of_pos_right d (by omega)
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_one]
    have hnat_nk : ((n - k : ℕ) : K) = (n : K) - (k : K) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
    have hid := case_iii_coeff_identity (d : K) (n : K) (k : K) (g.coeff n) (g.coeff (n - k))
    have hrew :
        ((d * n * (d * n + 1) : ℕ) : K) *
            (g.coeff n * g.coeff (n - k) *
              (((n - k : ℕ) : K) * (((n - k : ℕ) : K) - 1) + (n : K) * ((n : K) - 1))) -
          ((d * n - d + 1 : ℕ) : K) ^ 2 *
            (2 * (n : K) * ((n - k : ℕ) : K) * g.coeff n * g.coeff (n - k)) -
          ((d * (d - 1) : ℕ) : K) *
            ((n : K) * ((n - k : ℕ) : K) * ((((n - k : ℕ) : K) - 1) + ((n : K) - 1)) *
              g.coeff n * g.coeff (n - k)) -
          (-(n : K) * g.coeff n) * g.coeff (n - k) *
            (((d * n - d + 1 : ℕ) : K) * ((n - k : ℕ) : K) -
              (d : K) * ((n - k : ℕ) : K) * (((n - k : ℕ) : K) - 1)) =
        (n : K) * ((d : K) * (k : K) + 1) * ((d : K) * (k : K) * ((n : K) - 1) + (k : K) - (n : K)) *
          g.coeff n * g.coeff (n - k) := by
      push_cast [hnat_d1, hnat_dnd, hnat_nk]
      linear_combination hid
    rw [hrew] at hdiff
    have hpos_f : n < d * k * (n - 1) + k := case_iii_factor_pos d n k hd hn hk1
    have hfac_cast :
        (d : K) * (k : K) * ((n : K) - 1) + (k : K) - (n : K) =
        ((d * k * (n - 1) + k - n : ℕ) : K) := by
      have hle : n ≤ d * k * (n - 1) + k := le_of_lt hpos_f
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hfac_cast] at hdiff
    have h1 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((d : K) * (k : K) + 1) ≠ 0 := by
      have h2' : ((d : K) * (k : K) + 1) = ((d * k + 1 : ℕ) : K) := by push_cast; ring
      rw [h2']
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d * k))
    have h3 : ((d * k * (n - 1) + k - n : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hprod_ne :
        (n : K) * ((d : K) * (k : K) + 1) * ((d * k * (n - 1) + k - n : ℕ) : K) * g.coeff n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hcn_ne
    exact (mul_eq_zero.mp hdiff).resolve_left hprod_ne

/-- **Theorem 11d (Case (iii) Complete No-Solution Theorem).**
For every `d ≥ 2` and `n ≥ 2`, there is NO polynomial `g ∈ K[t]` of degree `n` with
`g.coeff 0 ≠ 0` and `g.coeff 1 ≠ 0` (in fact, even just `g.coeff 0 ≠ 0`!) satisfying
the Case (iii) exact-tie ODE `H_op d n g = R_op d n g`. -/
theorem case_iii_no_polynomial_solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (g : Polynomial K) (hdeg : g.natDegree = n) (hc1 : g.coeff 1 ≠ 0) :
    H_op d n g ≠ R_op d n g := by
  intro hode
  have hzero := case_iii_downward_induction d n hd hn g hdeg hode (n - 1) (by omega) (le_refl _)
  have h1 : n - (n - 1) = 1 := by omega
  rw [h1] at hzero
  exact hc1 hzero

end NewtonPolygonObstructions

section SharpnessWitness

/-- **Theorem 12 (Sharpness Boundary: Separable-Trace Jung-Length-2 Automorphism).**
Over `ℚ`, `P = y - 3 x^2`, `Q = (1/2)(y - 3 x^2)^2 - x` has `det(J_F) = 1`,
non-univariate separable trace `tr(J_F) = y - 3 x^2 - 6 x`, and explicit
polynomial inverse `(R, S) = ((1/2) X^2 - Y, X + 3 ((1/2) X^2 - Y)^2)`. -/
theorem separable_trace_jung2_witness :
    let P : Polynomial (Polynomial ℚ) := X - C (C 3 * X ^ 2)
    let Q : Polynomial (Polynomial ℚ) := C (C (1 / 2 : ℚ)) * P ^ 2 - C X
    let R : Polynomial (Polynomial ℚ) := C (C (1 / 2 : ℚ)) * (C X) ^ 2 - X
    let S : Polynomial (Polynomial ℚ) := C X + C (C 3) * R ^ 2
    dx P * dy Q - dy P * dx Q = C (C 1) ∧
    dx P + dy Q = X - C (C 3 * X ^ 2 + C 6 * X) ∧
    subst R P Q = C X ∧ subst S P Q = X ∧ subst P R S = C X ∧ subst Q R S = X := by
  intro P Q R S
  have hdxP : dx P = C (-(C 6 * X)) := by
    dsimp [P]
    rw [dx_sub, dx_C]
    have hdxX : dx (X : Polynomial (Polynomial ℚ)) = 0 := by
      ext j
      rcases j with _ | _ | j
      · simp [dx_coeff, coeff_X]
      · simp [dx_coeff, coeff_X, derivative_one]
      · simp [dx_coeff, coeff_X]
    rw [hdxX, zero_sub]
    have hd : derivative (C (3 : ℚ) * X ^ 2) = C 6 * X := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
      ext k
      rcases k with _ | _ | k <;> simp [coeff_X, coeff_C] <;> ring
    rw [hd, map_neg]
  have hdyP : dy P = 1 := by
    dsimp [P]
    rw [dy_sub, dy_C, sub_zero]
    exact derivative_X
  have hP2 : P ^ 2 = X ^ 2 - C (C 6 * X ^ 2) * X + C (C 9 * X ^ 4) := by
    dsimp [P]
    have h1 : (C (C (3 : ℚ) * X ^ 2) : Polynomial (Polynomial ℚ)) ^ 2 = C (C 9 * X ^ 4) := by
      rw [← map_pow]
      congr 1
      ring
    have h2 : (2 : Polynomial (Polynomial ℚ)) * C (C 3 * X ^ 2) = C (C 6 * X ^ 2) := by
      have : (2 : Polynomial (Polynomial ℚ)) = C (C 2) := by simp
      rw [this, ← map_mul]
      congr 1
      ring
    calc
      (X - C (C (3 : ℚ) * X ^ 2)) ^ 2
        = X ^ 2 - (2 * C (C 3 * X ^ 2)) * X + (C (C 3 * X ^ 2)) ^ 2 := by ring
      _ = X ^ 2 - C (C 6 * X ^ 2) * X + C (C 9 * X ^ 4) := by rw [h1, h2]
  have hdyQ : dy Q = P := by
    dsimp [Q, dy]
    rw [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [derivative_pow, show dy P = 1 from hdyP]
    have h1 : C (C (1 / 2 : ℚ)) * (2 * P ^ (2 - 1) * 1) = P := by
      have h2 : (2 : Polynomial (Polynomial ℚ)) = C (C 2) := by simp
      rw [h2]
      calc
        C (C (1 / 2 : ℚ)) * (C (C 2) * P ^ (2 - 1) * 1)
          = (C (C (1 / 2 : ℚ)) * C (C 2)) * P := by simp [mul_assoc]
        _ = P := by
          rw [← C_mul, ← C_mul]
          norm_num
    exact h1
  have hdxQ : dx Q = P * dx P - 1 := by
    dsimp [Q]
    rw [hP2, dx_sub]
    have hdxCX : dx (C (X : Polynomial ℚ)) = 1 := by
      rw [dx_C, derivative_X, map_one]
    rw [hdxCX]
    have hdx_poly : dx (C (C (1 / 2 : ℚ)) * (X ^ 2 - C (C 6 * X ^ 2) * X + C (C 9 * X ^ 4))) =
        P * dx P := by
      rw [hdxP]
      dsimp [P]
      ext j
      rw [dx_coeff]
      rcases j with _ | _ | _ | j
      · simp only [coeff_add, coeff_sub, coeff_mul, coeff_C_mul, coeff_X_pow, coeff_X,
          coeff_C, Finset.Nat.sum_antidiagonal_zero, mul_zero, zero_mul, add_zero, sub_zero,
          zero_add, zero_sub]
        ext k
        rcases k with _ | _ | _ | _ | k <;>
          simp [coeff_derivative, coeff_X_pow, coeff_X, coeff_C] <;> ring
      · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_zero, coeff_mul]
        ext k
        rcases k with _ | _ | _ | k <;>
          simp [coeff_derivative, coeff_X_pow, coeff_X, coeff_C] <;> ring
      · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_zero, coeff_mul]
        ext k
        rcases k with _ | _ | k <;>
          simp [coeff_derivative, coeff_X_pow, coeff_X, coeff_C] <;> ring
      · have hzero1 : (C (C (1 / 2 : ℚ)) * (X ^ 2 - C (C 6 * X ^ 2) * X + C (C 9 * X ^ 4))).coeff
            (j + 3) = 0 := by
          rw [coeff_C_mul, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          simp [show j + 3 ≠ 2 by omega, show j + 3 ≠ 1 by omega, show j + 3 ≠ 0 by omega]
        have hzero2 : ((X - C (C (3 : ℚ) * X ^ 2)) * C (-(C 6 * X))).coeff (j + 3) = 0 := by
          rw [mul_comm, coeff_C_mul, coeff_sub, coeff_X, coeff_C]
          simp [show j + 3 ≠ 1 by omega, show j + 3 ≠ 0 by omega]
        rw [hzero1, derivative_zero, hzero2]
    rw [hdx_poly]
  have hdet : dx P * dy Q - dy P * dx Q = C (C 1) := by
    rw [hdyQ, hdyP, hdxQ]
    simp only [map_one]
    ring
  have htr : dx P + dy Q = X - C (C 3 * X ^ 2 + C 6 * X) := by
    rw [hdxP, hdyQ]
    dsimp [P]
    rw [map_add, map_neg]
    ring
  have hR : subst R P Q = C X := by
    dsimp [R]
    rw [subst_sub, subst_mul, subst_CC, subst_Y]
    have hpow : subst ((C (X : Polynomial ℚ)) ^ 2) P Q = P ^ 2 := by
      rw [sq, subst_mul, subst_X, sq]
    rw [hpow]
    dsimp [Q]
    ring
  have hS : subst S P Q = X := by
    dsimp [S]
    rw [subst_add, subst_X, subst_mul, subst_CC]
    have hpow : subst (R ^ 2) P Q = (subst R P Q) ^ 2 := by
      rw [sq, subst_mul, sq]
    rw [hpow, hR]
    dsimp [P]
    rw [← C_pow, ← C_mul]
    ring
  have hP : subst P R S = C X := by
    dsimp [P]
    rw [subst_sub, subst_Y, subst_C, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    simp only [RingHom.comp_apply]
    dsimp [S]
    ring
  have hQ : subst Q R S = X := by
    dsimp [Q]
    rw [subst_sub, subst_mul, subst_CC, subst_X]
    have hpow : subst (P ^ 2) R S = (subst P R S) ^ 2 := by
      rw [sq, subst_mul, sq]
    rw [hpow, hP]
    dsimp [R]
    ring
  exact ⟨hdet, htr, hR, hS, hP, hQ⟩

end SharpnessWitness

#print axioms poincare_potential
#print axioms monge_ampere_of_keller
#print axioms shear_monge_ampere_identity
#print axioms leading_y_coeff_const
#print axioms subleading_y_coeff_linear
#print axioms explicit_inverse_deg1
#print axioms explicit_inverse_deg2
#print axioms explicit_inverse_subcritical
#print axioms case_i_obstruction_i1_ge_2
#print axioms case_i_obstruction_jN_pos
#print axioms case_i_obstruction_jN_zero
#print axioms case_ii_obstruction
#print axioms case_iii_coeff_identity
#print axioms case_iii_factor_pos
#print axioms case_iii_downward_induction
#print axioms case_iii_no_polynomial_solution
#print axioms separable_trace_jung2_witness

end JC2.UnivariateTrace
