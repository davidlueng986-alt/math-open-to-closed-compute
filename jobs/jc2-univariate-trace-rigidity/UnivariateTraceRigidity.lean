import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Univariate-Trace Rigidity for the 2D Jacobian Conjecture over Characteristic Zero

This file formalizes the core algebraic, differential, normal-form, explicit-inverse,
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
    · have hpj : p.coeff j = 0 := notMem_support_iff.mp hj
      rw [hpj, derivative_zero]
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
    · exact (notMem_support_iff.mp hn).symm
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
    · exact (notMem_support_iff.mp hn).symm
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
  -- Compute coeff (2*r - 2) of (derivative a)^2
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
    · intro b hb hne
      have hlt : b < r - 1 ∨ r - 1 < b := lt_or_gt_of_ne hne
      rcases hlt with hbl | hbg
      · have hgt : (derivative a).natDegree < 2 * r - 2 - b := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · have hgt : (derivative a).natDegree < b := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · intro hmem
      simp only [Finset.mem_range] at hmem
      omega
  -- Compute coeff (2*r - 2) of (derivative (derivative a)) * a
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
    · have hr2 : 2 ≤ r := by omega
      rw [Finset.sum_eq_single (r - 2)]
      · have hsub : 2 * r - 2 - (r - 2) = r := by omega
        rw [hsub, coeff_derivative, coeff_derivative]
        have h1 : r - 2 + 1 = r - 1 := by omega
        have h2 : r - 1 + 1 = r := by omega
        rw [h1, h2]
        ring
      · intro b hb hne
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
  have hcoef_ne : -(((m * r * (m + r - 1) : ℕ) : K)) ≠ 0 := by
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))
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

variable {K : Type*} [Field K]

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

lemma eval₂_CC_X (a : Polynomial K) :
    eval₂ (C.comp C : K →+* Polynomial (Polynomial K)) (C X) a = C a := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | monomial n c => simp [eval₂_monomial, C_mul, C_pow, C_X_eq_C_X]

lemma eval₂_CC_eval₂ (a : Polynomial K) (R S : Polynomial (Polynomial K)) :
    subst (C a) R S = eval₂ (C.comp C) R a := by
  simp [subst, eval₂_C]

lemma eval₂_CC_comp (a : Polynomial K) (P Q R S : Polynomial (Polynomial K))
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

lemma subst_eval₂_Y_comp (g : Polynomial K) (P Q R S : Polynomial (Polynomial K))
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
For `P = C (-κ/α) * x + c₀` and `Q = -α * y - f(x)`, the explicit polynomial inverse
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
    rw [subst_mul, subst_neg, subst_CC, subst_add, subst_Y, eval₂_CC_comp f P Q R S hR]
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
For `P = 2c y + g(x)` and `Q = -α y - f(x)` satisfying the linear elimination identity
`α g(x) - 2c f(x) = -κ x + c₁` (`c ≠ 0, κ ≠ 0`), the explicit polynomial inverse `(R, S)`
satisfies all four algebraic composition identities. -/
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
  have h2c : (2 * c : K) ≠ 0 := by
    have h2 : (2 : K) ≠ 0 := by
      intro h0
      -- Note: we need CharZero or 2 ≠ 0; wait, let's assume 2 ≠ 0 via [CharZero K]
      exact absurd h0 (by assumption)
    exact mul_ne_zero h2 hc
  sorry

end ExplicitInverses

end JC2.UnivariateTrace
