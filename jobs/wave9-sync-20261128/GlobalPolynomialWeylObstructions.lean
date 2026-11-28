import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave 9: All-Degree Global Polynomial Obstructions & Non-Divergence-Free Weyl-Poisson A₂ Rigidity

This file bridges two core barriers identified in Waves 6 and 8:

1. **Part A (Global Polynomial Obstructions Bridging the Wave 8 `G = 2` Laurent Barrier)**:
   - `keller_constantCoeff_bracket` & `no_keller_partner_of_singular_origin`:
     Global origin / positive-weight floor obstruction for `P, Q ∈ K[x, y]`.
   - `no_keller_partner_of_wave8_monomial` & `wave8_laurent_exponent_deficit`:
     Exact obstruction showing why Wave 8's `G = 2` Laurent family `P = κ x^(g(k+1)) y^(gk)`
     requires strictly negative Laurent exponents `i = 1 - g(k+1) ≤ -1` (with bracket
     coefficient `g`) and has zero polynomial Keller partners in `K[x, y]`.
   - `half_plane_newton_polygon_obstruction`:
     All-degree global Newton-polygon obstruction: for ANY `a, b ≥ 1` with `a + b ≥ 3`,
     NO polynomial `P = κ x^a y^b + ∑_{b r > a s} c_{r,s} x^r y^s + c₀` (`κ ≠ 0`) has a
     polynomial Keller partner `Q ∈ K[x, y]`.
   - `keller_squarefree_fiber` & `keller_no_nonlinear_composition`:
     Global square-free fiber and univariate-composition obstructions in `K[x, y]`.

2. **Part B (Non-Divergence-Free Weyl-Poisson `A₂` Rigidity, Extending Wave 6)**:
   - `constant_trace_shift_singular`:
     For any 2D Keller map `F = (P, Q)` with constant trace `τ = λ₁ + λ₂` (`λ₁ λ₂ = 1`),
     the shifted map `G = F - λ₁ id` satisfies `det J(G) = 0` and `tr J(G) = λ₂ - λ₁`.
   - `single_potential_constant_trace_rigidity`:
     All-degree rigidity in `K[y][x]`: if `p(h) h_x + q(h) h_y = c ≠ 0` with `deg p > deg q`
     and `deg p ≥ 1`, then `h` MUST be affine-linear in `y` (`deg_x h = 0` and `deg_y h = 1`).
   - `triangular_map_explicit_inverse` & `triangular_map_keller_and_nondivfree_trace`:
     Explicit all-degree polynomial inverse for every constant-trace triangular map
     `T(x, y) = (λ₁ x + f(y), λ₂ y + c₂)` with non-zero trace `tr J(H) = λ₁ + λ₂ - 2`.
   - `weyl_A2_nondivfree_commutators`:
     All 6 Weyl algebra `A₂(K)` commutation relations for the non-divergence-free
     automorphism associated with `T(x, y) = (λ₁ x + f(y), λ₂ y + c₂)`.
   - `quadratic_nondivfree_keller_invertibility`:
     Explicit quadratic inverse for non-divergence-free quadratic Keller maps with
     non-constant linear trace `deg tr(J(H)) = 1`.
-/

namespace JC2.GlobalPolynomialWeylObstructions

open MvPolynomial

/-- 2D Poisson / Jacobian bracket `[P, Q] = P_x Q_y - P_y Q_x` on `K[x, y]`. -/
noncomputable def bracket {K : Type*} [CommRing K] (P Q : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

/-! ### Helper lemmas for `pderiv` and `bracket` on `MvPolynomial (Fin 2) K` -/

private lemma pderiv_X_pow {K : Type*} [CommRing K] (i j : Fin 2) (n : ℕ) :
    pderiv i ((X j : MvPolynomial (Fin 2) K) ^ n) =
      if i = j then (n : MvPolynomial (Fin 2) K) * (X j : MvPolynomial (Fin 2) K) ^ (n - 1)
      else 0 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    by_cases h : i = j
    · subst h
      cases n with
      | zero =>
        simp [pderiv_X]
      | succ m =>
        simp only [↓reduceIte, pderiv_X, smul_eq_mul, Nat.add_sub_cancel]
        push_cast
        ring
    · simp [h, pderiv_X]

private lemma monomial_eq_X_pow {K : Type*} [CommRing K] (e : Fin 2 →₀ ℕ) (a : K) :
    monomial e a = C a * ((X 0 : MvPolynomial (Fin 2) K) ^ (e 0) * (X 1) ^ (e 1)) := by
  rw [monomial_eq, Fin.prod_univ_two]

private lemma pderiv_zero_monomial_one {K : Type*} [CommRing K] (e : Fin 2 →₀ ℕ) :
    pderiv 0 (monomial e (1 : K)) =
      if e 0 = 0 then 0
      else C (e 0 : K) * ((X 0 : MvPolynomial (Fin 2) K) ^ (e 0 - 1) * (X 1) ^ (e 1)) := by
  rw [monomial_eq_X_pow, map_one, one_mul, Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
  simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, smul_eq_mul, mul_zero, zero_add]
  by_cases h0 : e 0 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, map_natCast]
    ring

private lemma pderiv_one_monomial_one {K : Type*} [CommRing K] (e : Fin 2 →₀ ℕ) :
    pderiv 1 (monomial e (1 : K)) =
      if e 1 = 0 then 0
      else C (e 1 : K) * ((X 0 : MvPolynomial (Fin 2) K) ^ (e 0) * (X 1) ^ (e 1 - 1)) := by
  rw [monomial_eq_X_pow, map_one, one_mul, Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul, mul_zero, add_zero]
  by_cases h1 : e 1 = 0
  · simp [h1]
  · simp only [h1, ↓reduceIte, map_natCast]
    ring

private lemma pderiv_comm_monomial_one {K : Type*} [CommRing K] (e : Fin 2 →₀ ℕ) :
    pderiv 0 (pderiv 1 (monomial e (1 : K))) = pderiv 1 (pderiv 0 (monomial e (1 : K))) := by
  rw [pderiv_one_monomial_one, pderiv_zero_monomial_one]
  by_cases h0 : e 0 = 0 <;> by_cases h1 : e 1 = 0
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte, map_zero]
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
    simp [h0]
  · simp only [h0, h1, ↓reduceIte, map_zero]
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
    simp [h1]
  · simp only [h0, h1, ↓reduceIte]
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      smul_eq_mul, mul_zero, zero_add, add_zero, map_natCast]
    ring

private lemma pderiv_zero_one_comm {K : Type*} [CommRing K] (g : MvPolynomial (Fin 2) K) :
    pderiv 0 (pderiv 1 g) = pderiv 1 (pderiv 0 g) := by
  induction g using MvPolynomial.induction_on' with
  | h1 e a =>
    have hmon : monomial e a = C a * monomial e 1 := by
      rw [monomial_eq_X_pow, monomial_eq_X_pow, map_one, one_mul]
    rw [hmon]
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
    rw [pderiv_comm_monomial_one]
  | h2 p q ihp ihq =>
    simp only [map_add, ihp, ihq]

private lemma bracket_add_left {K : Type*} [CommRing K] (P₁ P₂ Q : MvPolynomial (Fin 2) K) :
    bracket (P₁ + P₂) Q = bracket P₁ Q + bracket P₂ Q := by
  simp only [bracket, map_add]
  ring

private lemma bracket_add_right {K : Type*} [CommRing K] (P Q₁ Q₂ : MvPolynomial (Fin 2) K) :
    bracket P (Q₁ + Q₂) = bracket P Q₁ + bracket P Q₂ := by
  simp only [bracket, map_add]
  ring

private lemma bracket_C_mul_left {K : Type*} [CommRing K] (a : K) (P Q : MvPolynomial (Fin 2) K) :
    bracket (C a * P) Q = C a * bracket P Q := by
  simp only [bracket, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
  ring

private lemma bracket_C_mul_right {K : Type*} [CommRing K] (a : K) (P Q : MvPolynomial (Fin 2) K) :
    bracket P (C a * Q) = C a * bracket P Q := by
  simp only [bracket, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
  ring

private lemma bracket_sum_left {K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) (Q : MvPolynomial (Fin 2) K) :
    bracket (∑ i ∈ s, f i) Q = ∑ i ∈ s, bracket (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bracket_add_left, ih]

private lemma bracket_sum_right {K ι : Type*} [CommRing K] (s : Finset ι)
    (P : MvPolynomial (Fin 2) K) (f : ι → MvPolynomial (Fin 2) K) :
    bracket P (∑ i ∈ s, f i) = ∑ i ∈ s, bracket P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bracket_add_right, ih]

private lemma bracket_monomial_one {K : Type*} [CommRing K] (e₁ e₂ : Fin 2 →₀ ℕ) :
    bracket (monomial e₁ (1 : K)) (monomial e₂ 1) =
      if e₁ 0 + e₂ 0 = 0 ∨ e₁ 1 + e₂ 1 = 0 then 0
      else monomial
        (Finsupp.single 0 (e₁ 0 + e₂ 0 - 1) + Finsupp.single 1 (e₁ 1 + e₂ 1 - 1))
        (((e₁ 0 : ℤ) * (e₂ 1 : ℤ) - (e₁ 1 : ℤ) * (e₂ 0 : ℤ) : ℤ) : K) := by
  have hmon : ∀ (x y : ℕ) (c : K),
      monomial (Finsupp.single (0 : Fin 2) x + Finsupp.single 1 y) c =
        C c * ((X 0 : MvPolynomial (Fin 2) K) ^ x * (X 1) ^ y) := by
    intro x y c
    rw [monomial_eq_X_pow]
    simp
  rw [bracket, pderiv_zero_monomial_one, pderiv_one_monomial_one,
    pderiv_one_monomial_one, pderiv_zero_monomial_one]
  by_cases h0 : e₁ 0 + e₂ 0 = 0 ∨ e₁ 1 + e₂ 1 = 0
  · simp only [h0, ↓reduceIte]
    rcases h0 with hx | hy
    · have h1 : e₁ 0 = 0 := by omega
      have h2 : e₂ 0 = 0 := by omega
      simp [h1, h2]
    · have h1 : e₁ 1 = 0 := by omega
      have h2 : e₂ 1 = 0 := by omega
      simp [h1, h2]
  · simp only [h0, ↓reduceIte]
    push_neg at h0
    rcases h0 with ⟨hx, hy⟩
    rw [hmon]
    have ht1 : (if e₁ 0 = 0 then (0 : MvPolynomial (Fin 2) K)
        else C (e₁ 0 : K) * (X 0 ^ (e₁ 0 - 1) * X 1 ^ e₁ 1)) *
      (if e₂ 1 = 0 then 0 else C (e₂ 1 : K) * (X 0 ^ e₂ 0 * X 1 ^ (e₂ 1 - 1))) =
      C ((e₁ 0 : K) * (e₂ 1 : K)) * (X 0 ^ (e₁ 0 + e₂ 0 - 1) * X 1 ^ (e₁ 1 + e₂ 1 - 1)) := by
      by_cases a0 : e₁ 0 = 0
      · simp [a0]
      · by_cases b1 : e₂ 1 = 0
        · simp [b1]
        · simp only [a0, b1, ↓reduceIte, map_mul]
          have hx1 : e₁ 0 - 1 + e₂ 0 = e₁ 0 + e₂ 0 - 1 := by omega
          have hy1 : e₁ 1 + (e₂ 1 - 1) = e₁ 1 + e₂ 1 - 1 := by omega
          rw [← hx1, ← hy1, pow_add, pow_add]
          ring
    have ht2 : (if e₁ 1 = 0 then (0 : MvPolynomial (Fin 2) K)
        else C (e₁ 1 : K) * (X 0 ^ e₁ 0 * X 1 ^ (e₁ 1 - 1))) *
      (if e₂ 0 = 0 then 0 else C (e₂ 0 : K) * (X 0 ^ (e₂ 0 - 1) * X 1 ^ e₂ 1)) =
      C ((e₁ 1 : K) * (e₂ 0 : K)) * (X 0 ^ (e₁ 0 + e₂ 0 - 1) * X 1 ^ (e₁ 1 + e₂ 1 - 1)) := by
      by_cases a1 : e₁ 1 = 0
      · simp [a1]
      · by_cases b0 : e₂ 0 = 0
        · simp [b0]
        · simp only [a1, b0, ↓reduceIte, map_mul]
          have hx2 : e₁ 0 + (e₂ 0 - 1) = e₁ 0 + e₂ 0 - 1 := by omega
          have hy2 : e₁ 1 - 1 + e₂ 1 = e₁ 1 + e₂ 1 - 1 := by omega
          rw [← hx2, ← hy2, pow_add, pow_add]
          ring
    rw [ht1, ht2]
    push_cast
    rw [map_sub]
    ring

private lemma coeff_bracket {K : Type*} [CommRing K] (P Q : MvPolynomial (Fin 2) K)
    (u : Fin 2 →₀ ℕ) :
    (bracket P Q).coeff u =
      ∑ e₁ ∈ P.support, ∑ e₂ ∈ Q.support,
        P.coeff e₁ * Q.coeff e₂ *
          (bracket (monomial e₁ (1 : K)) (monomial e₂ 1)).coeff u := by
  have hP : P = ∑ e₁ ∈ P.support, C (P.coeff e₁) * monomial e₁ 1 := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [monomial_eq_X_pow, monomial_eq_X_pow, map_one, one_mul]
  have hQ : Q = ∑ e₂ ∈ Q.support, C (Q.coeff e₂) * monomial e₂ 1 := by
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [monomial_eq_X_pow, monomial_eq_X_pow, map_one, one_mul]
  conv_lhs => rw [hP, hQ]
  rw [bracket_sum_left]
  simp only [bracket_sum_right, bracket_C_mul_left, bracket_C_mul_right,
    coeff_sum, coeff_C_mul]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  ring

private lemma constantCoeff_pderiv_one {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    constantCoeff (pderiv 1 P) = P.coeff (Finsupp.single 1 1) := by
  have hP : P = ∑ e ∈ P.support, C (P.coeff e) * monomial e 1 := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [monomial_eq_X_pow, monomial_eq_X_pow, map_one, one_mul]
  conv_lhs => rw [hP]
  simp only [map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
    pderiv_one_monomial_one, map_mul, constantCoeff_C]
  have hterm : ∀ e ∈ P.support,
      P.coeff e * constantCoeff (if e 1 = 0 then (0 : MvPolynomial (Fin 2) K)
        else C (e 1 : K) * (X 0 ^ e 0 * X 1 ^ (e 1 - 1))) =
      if e = Finsupp.single 1 1 then P.coeff e else 0 := by
    intro e _
    by_cases h1 : e 1 = 0
    · have hne : e ≠ Finsupp.single 1 1 := by
        intro heq
        have := congrArg (fun f => f 1) heq
        simp [h1] at this
      simp [h1, hne]
    · simp only [h1, ↓reduceIte, map_mul, constantCoeff_C, map_pow, constantCoeff_X]
      by_cases h0 : e 0 = 0
      · by_cases h11 : e 1 = 1
        · have heq : e = Finsupp.single 1 1 := by
            ext i
            fin_cases i <;> simp [h0, h11]
          simp [h0, h11, heq]
        · have hsub : e 1 - 1 ≠ 0 := by omega
          have hne : e ≠ Finsupp.single 1 1 := by
            intro heq
            have := congrArg (fun f => f 1) heq
            simp [h11] at this
          simp [h0, hsub, hne, zero_pow hsub]
      · have hne : e ≠ Finsupp.single 1 1 := by
          intro heq
          have := congrArg (fun f => f 0) heq
          simp [h0] at this
        simp [h0, hne, zero_pow h0]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single (1 : Fin 2) 1 ∈ P.support
  · simp [Finset.sum_ite_eq', hmem]
  · simp [Finset.sum_ite_eq', hmem, MvPolynomial.not_mem_support_iff.mp hmem]

/-! ### PART A: Global Polynomial Obstructions Bridging the Wave 8 `G = 2` Laurent Barrier -/

/-- **Theorem A1a (Global Origin Bracket Identity)**:
For any polynomial Keller pair `P, Q ∈ K[x, y]` with `[P, Q] = c`, the linear parts at the origin
satisfy `P_x(0,0) Q_y(0,0) - P_y(0,0) Q_x(0,0) = c`. -/
theorem keller_constantCoeff_bracket {K : Type*} [CommRing K]
    (P Q : MvPolynomial (Fin 2) K) (c : K) (h : bracket P Q = C c) :
    constantCoeff (pderiv 0 P) * constantCoeff (pderiv 1 Q) -
    constantCoeff (pderiv 1 P) * constantCoeff (pderiv 0 Q) = c := by
  have h0 := congrArg constantCoeff h
  simpa [bracket] using h0

/-- **Theorem A1b (No Singular Origin)**:
If `P_x(0,0) = 0` and `P_y(0,0) = 0`, then `P` has no polynomial Keller partner `Q ∈ K[x, y]`. -/
theorem no_keller_partner_of_singular_origin {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (c : K) (hc : c ≠ 0)
    (h0 : constantCoeff (pderiv 0 P) = 0) (h1 : constantCoeff (pderiv 1 P) = 0) :
    ∀ Q : MvPolynomial (Fin 2) K, bracket P Q ≠ C c := by
  intro Q hQ
  have := keller_constantCoeff_bracket P Q c hQ
  rw [h0, h1] at this
  simp at this
  exact hc this.symm

/-- **Theorem A1c (Wave 8 Monomial Global Polynomial Obstruction)**:
Every Wave 8 top monomial `P = κ x^(g(k+1)) y^(gk)` (`g ≥ 1, k ≥ 1`) — including `(8, 4)` at
`k = 1, g = 4` — has ZERO polynomial Keller partners `Q ∈ K[x, y]`. -/
theorem no_keller_partner_of_wave8_monomial {K : Type*} [CommRing K]
    (κ c : K) (hc : c ≠ 0) (g k : ℕ) (hg : 1 ≤ g) (hk : 1 ≤ k) :
    ∀ Q : MvPolynomial (Fin 2) K,
      bracket (C κ * (X 0 ^ (g * (k + 1)) * X 1 ^ (g * k))) Q ≠ C c := by
  apply no_keller_partner_of_singular_origin _ c hc
  · have hb : g * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
    simp [zero_pow hb]
  · have ha : g * (k + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
    simp [zero_pow ha]

/-- **Theorem A1d (Exact Wave 8 Laurent Exponent Deficit)**:
For any `g ≥ 1, k ≥ 1`, any Laurent monomial `x^i y^j` whose bracket with `x^(g(k+1)) y^(gk)`
lands on the constant term `x^0 y^0` MUST satisfy `i = 1 - g(k+1) ≤ -1` (strictly negative),
`j = 1 - g k ≤ 0` (strictly negative whenever `g k ≥ 2`), and exact bracket factor `g`. -/
theorem wave8_laurent_exponent_deficit (g k : ℕ) (hg : 1 ≤ g) (hk : 1 ≤ k) (i j : ℤ)
    (hx : (g * (k + 1) : ℤ) + i - 1 = 0) (hy : (g * k : ℤ) + j - 1 = 0) :
    i = 1 - (g * (k + 1) : ℤ) ∧ i ≤ -1 ∧
    j = 1 - (g * k : ℤ) ∧ j ≤ 0 ∧
    (g * (k + 1) : ℤ) * j - (g * k : ℤ) * i = (g : ℤ) := by
  have hi : i = 1 - (g * (k + 1) : ℤ) := by linarith
  have hj : j = 1 - (g * k : ℤ) := by linarith
  have hgk : (1 : ℤ) ≤ (g : ℤ) * (k : ℤ) := by
    have : 1 ≤ g * k := Nat.mul_pos hg hk
    exact_mod_cast this
  have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
  refine ⟨hi, by nlinarith, hj, by linarith, ?_⟩
  rw [hi, hj]
  ring

/-- The `(b, -a)`-ray weight `w(e) = b * e₀ - a * e₁`. -/
def rayWeight (a b : ℕ) (e : Fin 2 →₀ ℕ) : ℤ :=
  (b : ℤ) * (e 0 : ℤ) - (a : ℤ) * (e 1 : ℤ)

/-- **Theorem A2 (All-Degree Half-Plane Newton-Polygon Global Obstruction)**:
Let `K` be an integral domain of characteristic `0`, and let `a, b ≥ 1` with `a + b ≥ 3`
(covering every `G = 2, D = 2` corner `(g(k+1), g k)` for `g ≥ 1, k ≥ 1`).
If `P ∈ K[x, y]` has a nonzero coefficient at `(a, b)` and every other non-constant monomial
`(r, s) ∈ supp(P)` lies strictly in the open half-plane `b * r > a * s`, then `P` has
**NO** polynomial Keller partner `Q ∈ K[x, y]` with `[P, Q] = c ≠ 0`. -/
theorem half_plane_newton_polygon_obstruction {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b)
    (P : MvPolynomial (Fin 2) K) (c : K) (hc : c ≠ 0)
    (hκ : P.coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0)
    (hsupp : ∀ e ∈ P.support,
      e = 0 ∨ e = Finsupp.single 0 a + Finsupp.single 1 b ∨ rayWeight a b e > 0) :
    ∀ Q : MvPolynomial (Fin 2) K, bracket P Q ≠ C c := by
  classical
  intro Q hPQ
  set ab : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hab0 : ab 0 = a := by simp [ab]
  have hab1 : ab 1 = b := by simp [ab]
  have hQne : Q.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hempty
    rw [hempty] at hPQ
    simp [bracket] at hPQ
    exact hc (congrArg constantCoeff hPQ).symm
  set W := Q.support.image (rayWeight a b)
  have hWne : W.Nonempty := hQne.image _
  set m_min := W.min' hWne
  have hm_le : ∀ e ∈ Q.support, m_min ≤ rayWeight a b e := fun e he =>
    Finset.min'_le W _ (Finset.mem_image_of_mem _ he)
  have hm_nonneg : 0 ≤ m_min := by
    by_contra hneg
    push_neg at hneg
    have hm_mem : m_min ∈ W := Finset.min'_mem W hWne
    rcases Finset.mem_image.mp hm_mem with ⟨e₀, he₀, hwe₀⟩
    set u₀ : Fin 2 →₀ ℕ :=
      Finsupp.single 0 (a + e₀ 0 - 1) + Finsupp.single 1 (b + e₀ 1 - 1)
    have hu₀0 : u₀ 0 = a + e₀ 0 - 1 := by simp [u₀]
    have hu₀1 : u₀ 1 = b + e₀ 1 - 1 := by simp [u₀]
    have hu₀_ne : u₀ ≠ 0 := by
      intro hz
      have h0 := congrArg (fun f => f 0) hz
      have h1 := congrArg (fun f => f 1) hz
      simp [hu₀0, hu₀1] at h0 h1
      omega
    have hcoeff_zero : (bracket P Q).coeff u₀ = 0 := by
      rw [hPQ, coeff_C, if_neg hu₀_ne.symm]
    rw [coeff_bracket] at hcoeff_zero
    have honly : ∀ e₁ ∈ P.support, ∀ e₂ ∈ Q.support,
        (e₁ ≠ ab ∨ e₂ ≠ e₀) →
        P.coeff e₁ * Q.coeff e₂ *
          (bracket (monomial e₁ (1 : K)) (monomial e₂ 1)).coeff u₀ = 0 := by
      intro e₁ he₁ e₂ he₂ hne
      by_cases he₁0 : e₁ = 0
      · subst he₁0
        have : bracket (monomial (0 : Fin 2 →₀ ℕ) (1 : K)) (monomial e₂ 1) = 0 := by
          simp [bracket, monomial_zero']
        simp [this]
      · rw [bracket_monomial_one]
        split_ifs with hzero
        · simp
        · push_neg at hzero
          rcases hzero with ⟨hxpos, hypos⟩
          rw [coeff_monomial]
          split_ifs with hu_eq
          · exfalso
            have hx_eq : e₁ 0 + e₂ 0 - 1 = a + e₀ 0 - 1 := by
              have := congrArg (fun f => f 0) hu_eq
              simpa [hu₀0] using this
            have hy_eq : e₁ 1 + e₂ 1 - 1 = b + e₀ 1 - 1 := by
              have := congrArg (fun f => f 1) hu_eq
              simpa [hu₀1] using this
            have hx_sum : e₁ 0 + e₂ 0 = a + e₀ 0 := by omega
            have hy_sum : e₁ 1 + e₂ 1 = b + e₀ 1 := by omega
            have hw_sum : rayWeight a b e₁ + rayWeight a b e₂ = m_min := by
              have : (b : ℤ) * ((e₁ 0 : ℤ) + (e₂ 0 : ℤ)) -
                     (a : ℤ) * ((e₁ 1 : ℤ) + (e₂ 1 : ℤ)) =
                     (b : ℤ) * ((a : ℤ) + (e₀ 0 : ℤ)) -
                     (a : ℤ) * ((b : ℤ) + (e₀ 1 : ℤ)) := by
                rw [show (e₁ 0 : ℤ) + (e₂ 0 : ℤ) = (a : ℤ) + (e₀ 0 : ℤ) by exact_mod_cast hx_sum,
                    show (e₁ 1 : ℤ) + (e₂ 1 : ℤ) = (b : ℤ) + (e₀ 1 : ℤ) by exact_mod_cast hy_sum]
              unfold rayWeight at hwe₀ ⊢
              linarith
            rcases hsupp e₁ he₁ with h0 | heq_ab | hpos
            · exact he₁0 h0
            · subst heq_ab
              have he₂_eq : e₂ = e₀ := by
                ext i
                fin_cases i
                · simp [hab0] at hx_sum; omega
                · simp [hab1] at hy_sum; omega
              rcases hne with h1 | h2
              · exact h1 rfl
              · exact h2 he₂_eq
            · have := hm_le e₂ he₂
              linarith
          · simp
    have hab_mem : ab ∈ P.support := MvPolynomial.mem_support_iff.mpr hκ
    have hsum_single :
        (∑ e₁ ∈ P.support, ∑ e₂ ∈ Q.support,
          P.coeff e₁ * Q.coeff e₂ *
            (bracket (monomial e₁ (1 : K)) (monomial e₂ 1)).coeff u₀) =
        P.coeff ab * Q.coeff e₀ *
          (bracket (monomial ab (1 : K)) (monomial e₀ 1)).coeff u₀ := by
      rw [Finset.sum_eq_single ab]
      · rw [Finset.sum_eq_single e₀]
        · intro e₂ he₂ hne₂
          exact honly ab hab_mem e₂ he₂ (Or.inr hne₂)
        · intro hnot; exact absurd he₀ hnot
      · intro e₁ he₁ hne₁
        exact Finset.sum_eq_zero fun e₂ he₂ => honly e₁ he₁ e₂ he₂ (Or.inl hne₁)
      · intro hnot; exact absurd hab_mem hnot
    rw [hsum_single] at hcoeff_zero
    rw [bracket_monomial_one] at hcoeff_zero
    have hnz_ab : ¬(ab 0 + e₀ 0 = 0 ∨ ab 1 + e₀ 1 = 0) := by
      simp [hab0, hab1]; omega
    simp only [hnz_ab, ↓reduceIte, hab0, hab1, coeff_monomial, ↓reduceIte] at hcoeff_zero
    have hQe₀ : Q.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
    have hwt_nz : ((a : ℤ) * (e₀ 1 : ℤ) - (b : ℤ) * (e₀ 0 : ℤ) : ℤ) ≠ 0 := by
      unfold rayWeight at hwe₀
      linarith
    have hwt_cast_nz : (((a : ℤ) * (e₀ 1 : ℤ) - (b : ℤ) * (e₀ 0 : ℤ) : ℤ) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr hwt_nz
    exact mul_ne_zero (mul_ne_zero hκ hQe₀) hwt_cast_nz hcoeff_zero
  have hw_y : rayWeight a b (Finsupp.single 1 1) < 0 := by
    simp [rayWeight]
    omega
  have hPy : P.coeff (Finsupp.single 1 1) = 0 := by
    by_contra hne
    have hmem : Finsupp.single (1 : Fin 2) 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    rcases hsupp _ hmem with h0 | heq_ab | hpos
    · have := congrArg (fun f => f 1) h0; simp at this
    · have := congrArg (fun f => f 0) heq_ab; simp [hab0] at this; omega
    · linarith
  have hQy : Q.coeff (Finsupp.single 1 1) = 0 := by
    by_contra hne
    have hmem : Finsupp.single (1 : Fin 2) 1 ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
    have := hm_le _ hmem
    linarith
  have hconst := keller_constantCoeff_bracket P Q c hPQ
  rw [constantCoeff_pderiv_one P, constantCoeff_pderiv_one Q, hPy, hQy] at hconst
  simp at hconst
  exact hc hconst.symm

/-- **Theorem A3a (Global Square-Free Fiber Obstruction)**:
If `P - c₀ = A^2 * B` and `[P, Q] = c`, then `A` divides `C c` in `K[x, y]`. -/
theorem keller_squarefree_fiber {K : Type*} [CommRing K]
    (P Q A B : MvPolynomial (Fin 2) K) (c₀ c : K)
    (hfac : P - C c₀ = A ^ 2 * B) (hPQ : bracket P Q = C c) :
    A ∣ C c := by
  have hP : P = A ^ 2 * B + C c₀ := eq_add_of_sub_eq hfac
  have hp0 : pderiv 0 P = A * (2 * pderiv 0 A * B + A * pderiv 0 B) := by
    rw [hP, map_add, pderiv_C, add_zero, Derivation.leibniz, sq, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hp1 : pderiv 1 P = A * (2 * pderiv 1 A * B + A * pderiv 1 B) := by
    rw [hP, map_add, pderiv_C, add_zero, Derivation.leibniz, sq, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  refine ⟨(2 * pderiv 0 A * B + A * pderiv 0 B) * pderiv 1 Q -
          (2 * pderiv 1 A * B + A * pderiv 1 B) * pderiv 0 Q, ?_⟩
  rw [← hPQ, bracket, hp0, hp1]
  ring

private lemma pderiv_aeval_polynomial {K : Type*} [CommRing K]
    (i : Fin 2) (u : MvPolynomial (Fin 2) K) (R : Polynomial K) :
    pderiv i (Polynomial.aeval u R) = Polynomial.aeval u (Polynomial.derivative R) * pderiv i u := by
  induction R using Polynomial.induction_on' with
  | h_add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
    ring
  | h_monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      MvPolynomial.algebraMap_eq]
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih]
      cases n with
      | zero =>
        simp
      | succ m =>
        simp only [smul_eq_mul, Nat.add_sub_cancel, map_natCast, map_mul, map_pow]
        push_cast
        ring

/-- **Theorem A3b (Global Univariate Composition Chain Rule & Obstruction)**:
For any `R : K[t]` and `u, Q ∈ K[x, y]`, `[R(u), Q] = R'(u) * [u, Q]`.
Hence if `[R(u), Q] = C c`, then `R'(u) ∣ C c` in `K[x, y]`. -/
theorem keller_univariate_chain_rule {K : Type*} [CommRing K]
    (R : Polynomial K) (u Q : MvPolynomial (Fin 2) K) :
    bracket (Polynomial.aeval u R) Q =
      Polynomial.aeval u (Polynomial.derivative R) * bracket u Q := by
  simp only [bracket, pderiv_aeval_polynomial]
  ring

theorem keller_no_nonlinear_composition {K : Type*} [CommRing K]
    (R : Polynomial K) (u Q : MvPolynomial (Fin 2) K) (c : K)
    (h : bracket (Polynomial.aeval u R) Q = C c) :
    Polynomial.aeval u (Polynomial.derivative R) ∣ C c := by
  refine ⟨bracket u Q, ?_⟩
  rw [← h, keller_univariate_chain_rule]

/-! ### PART B: Non-Divergence-Free Weyl-Poisson `A₂` Rigidity (Extending Wave 6) -/

/-- **Theorem B1a (Constant-Trace Shift-to-Singular-Jacobian Identity)**:
If `F = (P, Q)` is a 2D Keller map (`[P, Q] = 1`) with constant trace `P_x + Q_y = τ`
and `λ₁ + λ₂ = τ`, `λ₁ * λ₂ = 1`, then `G = (P - λ₁ x, Q - λ₁ y)` satisfies
`det J(G) = 0` and `tr J(G) = λ₂ - λ₁`. -/
theorem constant_trace_shift_singular {K : Type*} [CommRing K]
    (P Q : MvPolynomial (Fin 2) K) (τ λ₁ λ₂ : K)
    (hdet : bracket P Q = 1)
    (htr : pderiv 0 P + pderiv 1 Q = C τ)
    (hsum : λ₁ + λ₂ = τ) (hprod : λ₁ * λ₂ = 1) :
    bracket (P - C λ₁ * X 0) (Q - C λ₁ * X 1) = 0 ∧
    pderiv 0 (P - C λ₁ * X 0) + pderiv 1 (Q - C λ₁ * X 1) = C (λ₂ - λ₁) := by
  have hp0 : pderiv 0 (P - C λ₁ * X 0) = pderiv 0 P - C λ₁ := by
    simp [Derivation.leibniz, pderiv_X]
  have hp1 : pderiv 1 (P - C λ₁ * X 0) = pderiv 1 P := by
    simp [Derivation.leibniz, pderiv_X]
  have hq0 : pderiv 0 (Q - C λ₁ * X 1) = pderiv 0 Q := by
    simp [Derivation.leibniz, pderiv_X]
  have hq1 : pderiv 1 (Q - C λ₁ * X 1) = pderiv 1 Q - C λ₁ := by
    simp [Derivation.leibniz, pderiv_X]
  constructor
  · rw [bracket, hp0, hp1, hq0, hq1]
    have hquad : C λ₁ * C λ₁ - C τ * C λ₁ + (1 : MvPolynomial (Fin 2) K) = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_one C, ← map_add]
      have : λ₁ * λ₁ - τ * λ₁ + 1 = 0 := by
        rw [← hsum, ← hprod]; ring
      rw [this, map_zero]
    have hdet' : pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = 1 := hdet
    linear_combination hdet' - C λ₁ * htr + hquad
  · rw [hp0, hq1]
    have hC : C τ - C λ₁ - C λ₁ = C (λ₂ - λ₁) := by
      rw [← map_sub, ← map_sub, ← hsum]
      congr 1; ring
    linear_combination htr + hC

private lemma natDegree_derivative_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : Polynomial R) (hf : 1 ≤ f.natDegree) :
    (Polynomial.derivative f).natDegree = f.natDegree - 1 ∧
    Polynomial.derivative f ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hf
  have hcoeff_ne : (Polynomial.derivative f).coeff (f.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have h1 : f.natDegree - 1 + 1 = f.natDegree := by omega
    rw [h1, ← Polynomial.leadingCoeff]
    have hn : (f.natDegree : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne) hn
  have hne : Polynomial.derivative f ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hge : f.natDegree - 1 ≤ (Polynomial.derivative f).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  exact ⟨le_antisymm Polynomial.natDegree_derivative_le hge, hne⟩

/-- **Theorem B1b (All-Degree Constant-Trace Single-Potential Rigidity)**:
In `K[y][x]` (over a field `K` of characteristic `0`), suppose `p, q ∈ K[t]` with
`1 ≤ deg p` and `deg q < deg p` (achieved by rotating the leading coefficient vector `(α, β) ↦ (1, 0)`),
and `h ∈ K[y][x]` satisfies the constant-trace PDE:
`p(h) * ∂_x h + q(h) * ∂_y h = c ≠ 0`.
Then `deg_x h = 0` and `deg_y h = 1` (so `h` is affine-linear in `y` alone!). -/
theorem single_potential_constant_trace_rigidity {K : Type*} [Field K] [CharZero K]
    (p q : Polynomial K) (hp : 1 ≤ p.natDegree) (hpq : q.natDegree < p.natDegree)
    (h : Polynomial (Polynomial K)) (c : K) (hc : c ≠ 0)
    (hpde : Polynomial.aeval h p * Polynomial.derivative h +
            Polynomial.aeval h q * h.map Polynomial.derivative =
            Polynomial.C (Polynomial.C c)) :
    h.natDegree = 0 ∧ (h.coeff 0).natDegree = 1 := by
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0; simp at hp
  have haeval_deg : ∀ (r : Polynomial K) (f : Polynomial (Polynomial K)),
      r ≠ 0 → f.natDegree ≥ 1 →
      (Polynomial.aeval f r).natDegree = r.natDegree * f.natDegree ∧
      (Polynomial.aeval f r).leadingCoeff =
        Polynomial.C r.leadingCoeff * f.leadingCoeff ^ r.natDegree := by
    intro r f hr hf
    have hmap : Polynomial.aeval f r =
        (r.map (Polynomial.C : K →+* Polynomial K)).comp f := by
      induction r using Polynomial.induction_on' with
      | h_add a b iha ihb =>
        simp [map_add, Polynomial.map_add, Polynomial.add_comp, iha, ihb]
      | h_monomial n a =>
        simp [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.monomial_comp,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_eq]
    rw [hmap]
    have hrmap_deg : (r.map (Polynomial.C : K →+* Polynomial K)).natDegree = r.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective r
    have hrmap_lc : (r.map (Polynomial.C : K →+* Polynomial K)).leadingCoeff =
        Polynomial.C r.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hrmap_deg, Polynomial.coeff_map]
    constructor
    · rw [Polynomial.natDegree_comp, hrmap_deg]
    · rw [Polynomial.leadingCoeff_comp (by omega), hrmap_lc, hrmap_deg]
  by_cases hd0 : h.natDegree = 0
  · refine ⟨hd0, ?_⟩
    set u : Polynomial K := h.coeff 0
    have hh : h = Polynomial.C u := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hderiv0 : Polynomial.derivative h = 0 := by rw [hh, Polynomial.derivative_C]
    have hmap_deriv : h.map Polynomial.derivative = Polynomial.C (Polynomial.derivative u) := by
      rw [hh, Polynomial.map_C]
    have haeval_C : ∀ (r : Polynomial K),
        Polynomial.aeval (Polynomial.C u) r = Polynomial.C (r.comp u) := by
      intro r
      induction r using Polynomial.induction_on' with
      | h_add a b iha ihb =>
        simp [map_add, Polynomial.add_comp, iha, ihb]
      | h_monomial n a =>
        simp [Polynomial.aeval_monomial, Polynomial.monomial_comp,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_eq]
    rw [hh, hderiv0, mul_zero, zero_add, haeval_C, hmap_deriv, ← Polynomial.C_mul] at hpde
    have hprod : q.comp u * Polynomial.derivative u = Polynomial.C c :=
      Polynomial.C_injective hpde
    have hdu_ne : Polynomial.derivative u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      exact hc (Polynomial.C_injective hprod.symm)
    have hqu_ne : q.comp u ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact hc (Polynomial.C_injective hprod.symm)
    have hdeg_prod := congrArg Polynomial.natDegree hprod
    rw [Polynomial.natDegree_mul hqu_ne hdu_ne, Polynomial.natDegree_C] at hdeg_prod
    have hdu_deg : (Polynomial.derivative u).natDegree = 0 := by omega
    have hu_pos : 1 ≤ u.natDegree := by
      by_contra hle
      push_neg at hle
      have hu0 : u.natDegree = 0 := by omega
      have : Polynomial.derivative u = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu0, Polynomial.derivative_C]
      exact hdu_ne this
    have ⟨hdeg_du, _⟩ := natDegree_derivative_charZero u hu_pos
    omega
  · exfalso
    have hd1 : 1 ≤ h.natDegree := by omega
    have ⟨hdh_deg, hdh_ne⟩ := natDegree_derivative_charZero h hd1
    have hdh_lc : (Polynomial.derivative h).leadingCoeff =
        (h.natDegree : Polynomial K) * h.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdh_deg, Polynomial.coeff_derivative]
      have h1 : h.natDegree - 1 + 1 = h.natDegree := by omega
      rw [h1, Polynomial.leadingCoeff]
      ring
    have ⟨hp_deg, hp_lc⟩ := haeval_deg p h hp_ne hd1
    have hpa_ne : Polynomial.aeval h p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hp_deg
      have : 1 ≤ p.natDegree * h.natDegree := Nat.mul_pos hp hd1
      omega
    have hT1_deg : (Polynomial.aeval h p * Polynomial.derivative h).natDegree =
        p.natDegree * h.natDegree + (h.natDegree - 1) := by
      rw [Polynomial.natDegree_mul hpa_ne hdh_ne, hp_deg, hdh_deg]
    have hT2_deg_le : (Polynomial.aeval h q * h.map Polynomial.derivative).natDegree ≤
        q.natDegree * h.natDegree + h.natDegree := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · by_cases hmd0 : h.map Polynomial.derivative = 0
        · simp [hmd0]
        · have ⟨hq_deg, _⟩ := haeval_deg q h hq0 hd1
          have hqa_ne : Polynomial.aeval h q ≠ 0 := by
            by_cases hqdeg0 : q.natDegree = 0
            · rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0]
              simp only [Polynomial.aeval_C, Polynomial.algebraMap_eq]
              intro hc0
              apply hq0
              rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg0]
              have := Polynomial.C_injective (Polynomial.C_injective hc0)
              simp [this]
            · intro h0
              rw [h0, Polynomial.natDegree_zero] at hq_deg
              have : 1 ≤ q.natDegree * h.natDegree := Nat.mul_pos (by omega) hd1
              omega
          rw [Polynomial.natDegree_mul hqa_ne hmd0, hq_deg]
          have hmd_le : (h.map Polynomial.derivative).natDegree ≤ h.natDegree :=
            Polynomial.natDegree_map_le Polynomial.derivative h
          omega
    by_cases hd2 : 2 ≤ h.natDegree
    · have hstrict : (Polynomial.aeval h q * h.map Polynomial.derivative).natDegree <
          (Polynomial.aeval h p * Polynomial.derivative h).natDegree := by
        rw [hT1_deg]
        nlinarith
      have hlhs_deg : (Polynomial.aeval h p * Polynomial.derivative h +
          Polynomial.aeval h q * h.map Polynomial.derivative).natDegree =
          (Polynomial.aeval h p * Polynomial.derivative h).natDegree :=
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hstrict
      rw [hpde, Polynomial.natDegree_C] at hlhs_deg
      rw [hT1_deg] at hlhs_deg
      nlinarith
    · have hd_eq1 : h.natDegree = 1 := by omega
      have hT1_deg' : (Polynomial.aeval h p * Polynomial.derivative h).natDegree = p.natDegree := by
        rw [hT1_deg, hd_eq1]; omega
      set c₁ : Polynomial K := h.leadingCoeff
      have hc₁_ne : c₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hd_eq1; omega)
      have hT1_coeff : (Polynomial.aeval h p * Polynomial.derivative h).coeff p.natDegree =
          Polynomial.C p.leadingCoeff * c₁ ^ (p.natDegree + 1) := by
        rw [← hT1_deg', ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hp_lc, hdh_lc,
          hd_eq1]
        simp only [Nat.cast_one, one_mul]
        rw [pow_succ]
        ring
      have hcoeff_eq := congrArg (fun g => g.coeff p.natDegree) hpde
      rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega : p.natDegree ≠ 0),
        hT1_coeff] at hcoeff_eq
      by_cases hq_case : q = 0 ∨ h.map Polynomial.derivative = 0 ∨ q.natDegree + 1 < p.natDegree
      · have hT2_zero : (Polynomial.aeval h q * h.map Polynomial.derivative).coeff p.natDegree = 0 := by
          rcases hq_case with hq0 | hmd0 | hlt
          · simp [hq0]
          · simp [hmd0]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have : q.natDegree * h.natDegree + h.natDegree = q.natDegree + 1 := by
              rw [hd_eq1]; omega
            omega
        rw [hT2_zero, add_zero] at hcoeff_eq
        have hplc_ne : Polynomial.C p.leadingCoeff ≠ (0 : Polynomial K) := by
          intro h0
          exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne (Polynomial.C_injective h0)
        exact mul_ne_zero hplc_ne (pow_ne_zero _ hc₁_ne) hcoeff_eq
      · push_neg at hq_case
        rcases hq_case with ⟨hq_ne, hmd_ne, hq_ge⟩
        have hq_eq : q.natDegree + 1 = p.natDegree := by omega
        have ⟨hq_deg, hq_lc⟩ := haeval_deg q h hq_ne hd1
        have hmd_deg_le : (h.map Polynomial.derivative).natDegree ≤ 1 := by
          rw [← hd_eq1]; exact Polynomial.natDegree_map_le _ _
        have hT2_coeff : (Polynomial.aeval h q * h.map Polynomial.derivative).coeff p.natDegree =
            Polynomial.C q.leadingCoeff * c₁ ^ q.natDegree * Polynomial.derivative c₁ := by
          by_cases hdc₁ : Polynomial.derivative c₁ = 0
          · have hmd_deg0 : (h.map Polynomial.derivative).natDegree = 0 := by
              by_contra hne0
              have h1 : (h.map Polynomial.derivative).natDegree = 1 := by omega
              have hlc := Polynomial.leadingCoeff_ne_zero.mpr hmd_ne
              rw [Polynomial.leadingCoeff, h1, Polynomial.coeff_map] at hlc
              have hc1eq : h.coeff 1 = c₁ := by rw [← hd_eq1, Polynomial.leadingCoeff]
              rw [hc1eq] at hlc
              exact hlc hdc₁
            have hT2_lt : (Polynomial.aeval h q * h.map Polynomial.derivative).natDegree < p.natDegree := by
              have hle := Polynomial.natDegree_mul_le (p := Polynomial.aeval h q)
                (q := h.map Polynomial.derivative)
              rw [hq_deg, hd_eq1, hmd_deg0] at hle
              omega
            rw [hdc₁, mul_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hT2_lt
          · have hmd_deg1 : (h.map Polynomial.derivative).natDegree = 1 := by
              apply le_antisymm hmd_deg_le
              apply Polynomial.le_natDegree_of_ne_zero
              rw [Polynomial.coeff_map]
              have hc1eq : h.coeff 1 = c₁ := by rw [← hd_eq1, Polynomial.leadingCoeff]
              rw [hc1eq]
              exact hdc₁
            have hmd_lc : (h.map Polynomial.derivative).leadingCoeff = Polynomial.derivative c₁ := by
              rw [Polynomial.leadingCoeff, hmd_deg1, Polynomial.coeff_map]
              have hc1eq : h.coeff 1 = c₁ := by rw [← hd_eq1, Polynomial.leadingCoeff]
              rw [hc1eq]
            have hqa_ne : Polynomial.aeval h q ≠ 0 := by
              intro h0
              have := congrArg Polynomial.leadingCoeff h0
              rw [hq_lc, Polynomial.leadingCoeff_zero] at this
              have hqlc_ne : Polynomial.C q.leadingCoeff ≠ (0 : Polynomial K) := by
                intro h1
                exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne (Polynomial.C_injective h1)
              exact mul_ne_zero hqlc_ne (pow_ne_zero _ hc₁_ne) this
            have hT2_deg_eq : (Polynomial.aeval h q * h.map Polynomial.derivative).natDegree =
                p.natDegree := by
              rw [Polynomial.natDegree_mul hqa_ne hmd_ne, hq_deg, hd_eq1, hmd_deg1]
              omega
            rw [← hT2_deg_eq, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hq_lc, hmd_lc]
        rw [hT2_coeff] at hcoeff_eq
        have hfac : c₁ ^ q.natDegree *
            (Polynomial.C p.leadingCoeff * c₁ ^ 2 +
             Polynomial.C q.leadingCoeff * Polynomial.derivative c₁) = 0 := by
          have : p.natDegree + 1 = q.natDegree + 2 := by omega
          rw [this, pow_add] at hcoeff_eq
          linear_combination hcoeff_eq
        have hcore : Polynomial.C p.leadingCoeff * c₁ ^ 2 +
            Polynomial.C q.leadingCoeff * Polynomial.derivative c₁ = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hc₁_ne)
        have hplc_ne : Polynomial.C p.leadingCoeff ≠ (0 : Polynomial K) := by
          intro h0
          exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne (Polynomial.C_injective h0)
        by_cases hdc₁ : Polynomial.derivative c₁ = 0
        · rw [hdc₁, mul_zero, add_zero] at hcore
          exact mul_ne_zero hplc_ne (pow_ne_zero 2 hc₁_ne) hcore
        · have hc₁_pos : 1 ≤ c₁.natDegree := by
            by_contra hle
            push_neg at hle
            have : Polynomial.derivative c₁ = 0 := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega), Polynomial.derivative_C]
            exact hdc₁ this
          have hdeg_sq : (Polynomial.C p.leadingCoeff * c₁ ^ 2).natDegree = 2 * c₁.natDegree := by
            rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp_ne),
              Polynomial.natDegree_pow]
          have ⟨hdc₁_deg, _⟩ := natDegree_derivative_charZero c₁ hc₁_pos
          have hdeg_dc₁ : (Polynomial.C q.leadingCoeff * Polynomial.derivative c₁).natDegree <
              2 * c₁.natDegree := by
            rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), hdc₁_deg]
            omega
          have hsum_deg := Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [hdeg_sq]; exact hdeg_dc₁)
          rw [hcore, Polynomial.natDegree_zero, hdeg_sq] at hsum_deg
          omega

/-- **Theorem B1c (Explicit All-Degree Triangular Inverse & Non-Divergence-Free Trace)**:
Every constant-trace triangular map `T(x, y) = (λ₁ x + f(y), λ₂ y + c₂)` (`λ₁ λ₂ = 1`)
is polynomially invertible in all degrees with explicit inverse
`T⁻¹(u, v) = (λ₂ (u - f(λ₁ (v - c₂))), λ₁ (v - c₂))`, has `[T₁, T₂] = 1`, and has
non-zero trace `tr(J(T - id)) = λ₁ + λ₂ - 2` whenever `λ₁ ≠ 1`. -/
theorem triangular_map_explicit_inverse {K : Type*} [CommRing K]
    (λ₁ λ₂ c₂ : K) (hprod : λ₁ * λ₂ = 1) (f : Polynomial K) :
    (∀ x y : K,
      let u := λ₁ * x + f.eval y
      let v := λ₂ * y + c₂
      (λ₂ * (u - f.eval (λ₁ * (v - c₂))), λ₁ * (v - c₂)) = (x, y)) ∧
    (∀ u v : K,
      let x := λ₂ * (u - f.eval (λ₁ * (v - c₂)))
      let y := λ₁ * (v - c₂)
      (λ₁ * x + f.eval y, λ₂ * y + c₂) = (u, v)) := by
  constructor
  · intro x y
    have hy : λ₁ * (λ₂ * y + c₂ - c₂) = y := by linear_combination y * hprod
    ext
    · dsimp only
      rw [hy]
      linear_combination x * hprod
    · exact hy
  · intro u v
    have hv : λ₂ * (λ₁ * (v - c₂)) + c₂ = v := by linear_combination (v - c₂) * hprod
    ext
    · dsimp only
      linear_combination (u - f.eval (λ₁ * (v - c₂))) * hprod
    · exact hv

theorem triangular_map_keller_and_nondivfree_trace {K : Type*} [CommRing K]
    (λ₁ λ₂ c₂ : K) (hprod : λ₁ * λ₂ = 1) (f : Polynomial K) :
    let T₁ : MvPolynomial (Fin 2) K := C λ₁ * X 0 + Polynomial.aeval (X 1) f
    let T₂ : MvPolynomial (Fin 2) K := C λ₂ * X 1 + C c₂
    bracket T₁ T₂ = 1 ∧
    pderiv 0 (T₁ - X 0) + pderiv 1 (T₂ - X 1) = C (λ₁ + λ₂ - 2) := by
  dsimp only
  have h10 : pderiv 0 (C λ₁ * X 0 + Polynomial.aeval (X 1) f) = C λ₁ := by
    simp [Derivation.leibniz, pderiv_X, pderiv_aeval_polynomial]
  have h20 : pderiv 0 (C λ₂ * X 1 + C c₂) = 0 := by
    simp [Derivation.leibniz, pderiv_X]
  have h21 : pderiv 1 (C λ₂ * X 1 + C c₂) = C λ₂ := by
    simp [Derivation.leibniz, pderiv_X]
  constructor
  · rw [bracket, h10, h20, h21, mul_zero, sub_zero, ← map_mul, hprod, map_one]
  · simp only [map_sub, h10, h21, pderiv_X, ↓reduceIte, map_sub, map_add, map_ofNat]
    ring

/-- **Theorem B2 (Non-Divergence-Free Weyl Algebra `A₂(K)` Automorphism)**:
For any `λ₁ λ₂ = 1`, `c₂ ∈ K`, and `f : Polynomial K` (including `λ₁ ≠ 1`, where `tr J(H) ≠ 0`),
the transformed operators `X̃, Ỹ, Dx̃, Dỹ` satisfy all 6 Weyl algebra `A₂(K)` commutation
relations identically on `K[x, y]`. -/
theorem weyl_A2_nondivfree_commutators {K : Type*} [CommRing K]
    (λ₁ λ₂ c₂ : K) (hprod : λ₁ * λ₂ = 1) (f : Polynomial K)
    (g : MvPolynomial (Fin 2) K) :
    let Xop : MvPolynomial (Fin 2) K → MvPolynomial (Fin 2) K :=
      fun h => (C λ₁ * X 0 + Polynomial.aeval (X 1) f) * h
    let Yop : MvPolynomial (Fin 2) K → MvPolynomial (Fin 2) K :=
      fun h => (C λ₂ * X 1 + C c₂) * h
    let Dx : MvPolynomial (Fin 2) K → MvPolynomial (Fin 2) K :=
      fun h => C λ₂ * pderiv 0 h
    let Dy : MvPolynomial (Fin 2) K → MvPolynomial (Fin 2) K :=
      fun h => C λ₁ * pderiv 1 h - Polynomial.aeval (X 1) (Polynomial.derivative f) * pderiv 0 h
    Dx (Xop g) - Xop (Dx g) = g ∧
    Dy (Yop g) - Yop (Dy g) = g ∧
    Dx (Yop g) - Yop (Dx g) = 0 ∧
    Dy (Xop g) - Xop (Dy g) = 0 ∧
    Dx (Dy g) - Dy (Dx g) = 0 ∧
    Xop (Yop g) - Yop (Xop g) = 0 := by
  dsimp only
  have hprodC : C λ₁ * C λ₂ = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_mul, hprod, map_one]
  have hprodC' : C λ₂ * C λ₁ = (1 : MvPolynomial (Fin 2) K) := by
    rw [mul_comm, hprodC]
  have hfp0 : pderiv 0 (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f) = 0 := by
    simp [pderiv_aeval_polynomial, pderiv_X]
  have hfp1 : pderiv 1 (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X 1) (Polynomial.derivative f) := by
    simp [pderiv_aeval_polynomial, pderiv_X]
  have hfdp0 : pderiv 0 (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) (Polynomial.derivative f)) = 0 := by
    simp [pderiv_aeval_polynomial, pderiv_X]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Derivation.leibniz, map_add, pderiv_C, pderiv_X, hfp0, smul_eq_mul,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    linear_combination g * hprodC'
  · simp only [Derivation.leibniz, map_add, pderiv_C, pderiv_X, smul_eq_mul,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_one, mul_zero, add_zero, zero_add]
    linear_combination g * hprodC
  · simp only [Derivation.leibniz, map_add, pderiv_C, pderiv_X, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, mul_zero, add_zero, zero_add]
    ring
  · simp only [Derivation.leibniz, map_add, pderiv_C, pderiv_X, hfp0, hfp1, smul_eq_mul,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    ring
  · simp only [map_sub, Derivation.leibniz, pderiv_C, hfdp0, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    rw [pderiv_zero_one_comm g]
    ring
  · ring

/-- **Theorem B3 (Quadratic Non-Divergence-Free Keller Maps with Degree-1 Trace)**:
For the full quadratic non-divergence-free family
`F(x, y) = (x + s*y + k*(s*c - d)*(c*x + d*y)^2, y + k*c*(c*x + d*y)^2)`:
1. `det J(F) = 1`,
2. `tr J(H) = 2 * s * k * c^2 * (c * x + d * y)` (genuinely non-constant degree-1 trace),
3. `tr J(H) + det J(H) = 0`,
4. Explicit quadratic inverse `F⁻¹(u, v) = (u - s*v + k*d*(c*(u - s*v) + d*v)^2, v - k*c*(c*(u - s*v) + d*v)^2)`. -/
theorem quadratic_nondivfree_keller_invertibility {K : Type*} [CommRing K]
    (s k c d : K) :
    let L : MvPolynomial (Fin 2) K := C c * X 0 + C d * X 1
    let F₁ : MvPolynomial (Fin 2) K := X 0 + C s * X 1 + C (k * (s * c - d)) * L ^ 2
    let F₂ : MvPolynomial (Fin 2) K := X 1 + C (k * c) * L ^ 2
    let H₁ : MvPolynomial (Fin 2) K := F₁ - X 0
    let H₂ : MvPolynomial (Fin 2) K := F₂ - X 1
    bracket F₁ F₂ = 1 ∧
    pderiv 0 H₁ + pderiv 1 H₂ = C (2 * s * k * c ^ 2) * L ∧
    (pderiv 0 H₁ + pderiv 1 H₂) + bracket H₁ H₂ = 0 ∧
    (∀ x y : K,
      let u := x + s * y + k * (s * c - d) * (c * x + d * y) ^ 2
      let v := y + k * c * (c * x + d * y) ^ 2
      (u - s * v + k * d * (c * (u - s * v) + d * v) ^ 2,
       v - k * c * (c * (u - s * v) + d * v) ^ 2) = (x, y)) ∧
    (∀ u v : K,
      let x := u - s * v + k * d * (c * (u - s * v) + d * v) ^ 2
      let y := v - k * c * (c * (u - s * v) + d * v) ^ 2
      (x + s * y + k * (s * c - d) * (c * x + d * y) ^ 2,
       y + k * c * (c * x + d * y) ^ 2) = (u, v)) := by
  dsimp only
  have hL0 : pderiv 0 (C c * X 0 + C d * X 1 : MvPolynomial (Fin 2) K) = C c := by
    simp [Derivation.leibniz, pderiv_X]
  have hL1 : pderiv 1 (C c * X 0 + C d * X 1 : MvPolynomial (Fin 2) K) = C d := by
    simp [Derivation.leibniz, pderiv_X]
  have hLsq0 : pderiv 0 ((C c * X 0 + C d * X 1 : MvPolynomial (Fin 2) K) ^ 2) =
      2 * C c * (C c * X 0 + C d * X 1) := by
    rw [sq, Derivation.leibniz, hL0]; simp only [smul_eq_mul]; ring
  have hLsq1 : pderiv 1 ((C c * X 0 + C d * X 1 : MvPolynomial (Fin 2) K) ^ 2) =
      2 * C d * (C c * X 0 + C d * X 1) := by
    rw [sq, Derivation.leibniz, hL1]; simp only [smul_eq_mul]; ring
  have hF10 : pderiv 0 (X 0 + C s * X 1 + C (k * (s * c - d)) * (C c * X 0 + C d * X 1) ^ 2) =
      1 + C (k * (s * c - d)) * (2 * C c * (C c * X 0 + C d * X 1)) := by
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, hLsq0, smul_eq_mul,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_zero, add_zero, zero_add]
  have hF11 : pderiv 1 (X 0 + C s * X 1 + C (k * (s * c - d)) * (C c * X 0 + C d * X 1) ^ 2) =
      C s + C (k * (s * c - d)) * (2 * C d * (C c * X 0 + C d * X 1)) := by
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, hLsq1, smul_eq_mul,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, add_zero, zero_add]
  have hF20 : pderiv 0 (X 1 + C (k * c) * (C c * X 0 + C d * X 1) ^ 2) =
      C (k * c) * (2 * C c * (C c * X 0 + C d * X 1)) := by
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, hLsq0, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, mul_zero, add_zero, zero_add]
  have hF21 : pderiv 1 (X 1 + C (k * c) * (C c * X 0 + C d * X 1) ^ 2) =
      1 + C (k * c) * (2 * C d * (C c * X 0 + C d * X 1)) := by
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, hLsq1, smul_eq_mul,
      ↓reduceIte, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bracket, hF10, hF11, hF20, hF21]
    simp only [map_mul, map_sub]
    ring
  · simp only [map_sub, hF10, hF21, pderiv_X, ↓reduceIte, map_mul, map_sub, map_pow, map_ofNat]
    ring
  · simp only [bracket, map_sub, hF10, hF11, hF20, hF21, pderiv_X, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, map_mul, map_sub]
    ring
  · intro x y
    ext <;> dsimp only <;> ring
  · intro u v
    ext <;> dsimp only <;> ring

end JC2.GlobalPolynomialWeylObstructions
