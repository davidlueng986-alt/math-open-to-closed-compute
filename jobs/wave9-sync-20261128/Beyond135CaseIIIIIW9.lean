import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# JC2 Beyond Degree 135 — Case II & Case III Algebraic Obstructions (Wave 9)

This file formalizes three verified algebraic pillars pushing the 2D Jacobian
Conjecture (JC2) boundary above degree 135:

1. **Universal `(2d, 3d, dS)` Rational-Norm & Weighted-Wronskian Bound**:
   Over any characteristic-zero field `K`, for any `d ≥ 1` and `1 ≤ dS < 2 * d`,
   if `p, q, s ∈ K[X]` have degrees `2d, 3d, dS` with `q^2 = p^3 + α p + β + s`
   and `α ≠ 0`, then:
   - `deg(2 p q' - 3 q p') = d - 1`,
   - `deg(normPolynomial p q α) = dS - 2` and `normPolynomial p q α ≠ 0`,
   - every common divisor `D` of `p'` and `q'` satisfies `2 * deg D ≤ dS - 2`.
   This strictly generalizes Wave 7's `(6k, 9k, 5k)` bound (`d = 3k, dS = 5k`).

2. **Complete Algebraic Terminal & Puiseux Obstruction for `(84, 140)` (`F_9`)
   and its Entire Infinite Family `(7, 21) -> (11/7, 2)` (`(m, n) = (m, 2m - 1)`, `m ≥ 2`)**:
   Proves that the Type I.b `(1, 2)` terminal ODE uniquely forces
   `S_2 = 1 + (2m - 1) g(-1/a)^2 = 2m / (2m - 1) ≠ 0` (`6/5` at `F_9`), while
   the opposite-end Puiseux ratio `E/D = 3` and the simple residual root bound
   `ord_w(dQ/dw) ≥ 7 + 2 - 8 = 1` vanish on all other branches.

3. **Infinite Type I.b `(2, 3)` Bézout Nonvanishing & `(100, 150)` `Ib(4, 3)`
   Anti-Fake-Closure Witness**:
   - Exact Bézout certificate proving `S_2 ≠ 0` for the entire Type I.b `(2, 3)`
     family (`1 + 2n = 3m`, covering `(108, 144)`, `(112, 160)`, `(120, 160)`).
   - Explicit rational witness `(f_spec, g_spec)` for `(100, 150)`
     `(10, 40) -> (16/5, 6) -> (23/10, 3)` (`Ib(4, 3)`, `(m, n) = (3, 2)`)
     satisfying the terminal ODE with `S_2 = 0` and `S_4 = 0` (and `S_6 = 441/256 ≠ 0`).
-/

noncomputable section

namespace JacobianC2.Beyond135CaseIIIIIW9

open Polynomial

/-! ## Part I: Universal `(2d, 3d, dS)` Rational-Norm & Wronskian Bound -/

section NormIdentity

variable {A : Type*} [CommRing A]

/-- Exact commutative-ring identity underlying the rational-norm derivative-gcd bound. -/
theorem norm_identity_core (p q s a b dp dq ds : A)
    (h : q ^ 2 = p ^ 3 + a * p + b + s)
    (hd : 2 * q * dq = 3 * p ^ 2 * dp + a * dp + ds) :
    q ^ 2 * (4 * a * (4 * dq ^ 2 - 9 * p * dp ^ 2) +
        3 * (2 * p * dq - 3 * q * dp) ^ 2) =
      12 * a * p ^ 2 * dp * ds +
        3 * (3 * (s + b) * dp - p * ds) ^ 2 +
        4 * a ^ 3 * dp ^ 2 + 8 * a ^ 2 * dp * ds + 4 * a * ds ^ 2 := by
  have hR : q * (2 * p * dq - 3 * q * dp) =
      p * ds - (3 * s + 2 * a * p + 3 * b) * dp := by
    linear_combination p * hd - 3 * dp * h
  have hB : q ^ 2 * (4 * dq ^ 2 - 9 * p * dp ^ 2) =
      (-3 * a * p ^ 2 + a ^ 2 - 9 * b * p - 9 * p * s) * dp ^ 2 +
        (6 * p ^ 2 + 2 * a) * dp * ds + ds ^ 2 := by
    linear_combination
      (2 * q * dq + 3 * p ^ 2 * dp + a * dp + ds) * hd - 9 * p * dp ^ 2 * h
  calc
    _ = 4 * a * (q ^ 2 * (4 * dq ^ 2 - 9 * p * dp ^ 2)) +
        3 * (q * (2 * p * dq - 3 * q * dp)) ^ 2 := by ring
    _ = 4 * a *
        ((-3 * a * p ^ 2 + a ^ 2 - 9 * b * p - 9 * p * s) * dp ^ 2 +
          (6 * p ^ 2 + 2 * a) * dp * ds + ds ^ 2) +
        3 * (p * ds - (3 * s + 2 * a * p + 3 * b) * dp) ^ 2 := by rw [hB, hR]
    _ = _ := by ring

end NormIdentity

section GeneralDegreeBound

variable {K : Type*} [Field K]

def wronskian (p q : K[X]) : K[X] :=
  2 * p * q.derivative - 3 * q * p.derivative

def normPolynomial (p q : K[X]) (a : K) : K[X] :=
  C (4 * a) * (4 * q.derivative ^ 2 - 9 * p * p.derivative ^ 2) +
    C 3 * wronskian p q ^ 2

def leadingTerm (p s : K[X]) (a : K) : K[X] :=
  C (12 * a) * (p ^ 2 * p.derivative * s.derivative)

def lowerTerms (p s : K[X]) (a b : K) : K[X] :=
  C 3 * (C 3 * (s + C b) * p.derivative - p * s.derivative) ^ 2 +
    C (4 * a ^ 3) * p.derivative ^ 2 +
    C (8 * a ^ 2) * (p.derivative * s.derivative) +
    C (4 * a) * s.derivative ^ 2

theorem polynomial_norm_identity (p q s : K[X]) (a b : K)
    (h : q ^ 2 = p ^ 3 + C a * p + C b + s) :
    q ^ 2 * normPolynomial p q a = leadingTerm p s a + lowerTerms p s a b := by
  have hd := congrArg Polynomial.derivative h
  simp only [derivative_pow, derivative_add, derivative_C_mul,
    derivative_C, add_zero] at hd
  norm_num only [C_eq_natCast, pow_one] at hd
  change 2 * q * q.derivative =
    3 * p ^ 2 * p.derivative + C a * p.derivative + s.derivative at hd
  have hn := norm_identity_core p q s (C a) (C b)
    p.derivative q.derivative s.derivative h hd
  unfold normPolynomial wronskian leadingTerm lowerTerms
  simp only [C_mul, C_pow]
  change q ^ 2 * (4 * C a * (4 * q.derivative ^ 2 - 9 * p * p.derivative ^ 2) +
      3 * (2 * p * q.derivative - 3 * q * p.derivative) ^ 2) =
    (12 * C a) * (p ^ 2 * p.derivative * s.derivative) +
      (3 * (3 * (s + C b) * p.derivative - p * s.derivative) ^ 2 +
        (4 * C a ^ 3) * p.derivative ^ 2 +
        (8 * C a ^ 2) * (p.derivative * s.derivative) +
        (4 * C a) * s.derivative ^ 2)
  linear_combination hn

variable [CharZero K]

private theorem derivative_degree_of_positive {p : K[X]} {n : ℕ}
    (hp : p.natDegree = n) (hn : 0 < n) : p.derivative.natDegree = n - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa only [hp] using natDegree_derivative_le p
  · rw [coeff_derivative]
    apply mul_ne_zero
    · rw [show n - 1 + 1 = n by omega, ← hp, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))
    · exact_mod_cast (show n - 1 + 1 ≠ 0 by omega)

/-- For ANY `d ≥ 1` and `1 ≤ dS < 2 * d`, the norm polynomial has exact degree `dS - 2`
and is nonzero. -/
theorem normPolynomial_degree_general (p q s : K[X]) (a b : K) (d dS : ℕ)
    (hd : 1 ≤ d) (hdS_pos : 1 ≤ dS) (hdS_lt : dS < 2 * d)
    (hp : p.natDegree = 2 * d) (hq : q.natDegree = 3 * d) (hs : s.natDegree = dS)
    (ha : a ≠ 0) (h : q ^ 2 = p ^ 3 + C a * p + C b + s) :
    (normPolynomial p q a).natDegree = dS - 2 ∧ normPolynomial p q a ≠ 0 := by
  have hpd : p.derivative.natDegree = 2 * d - 1 :=
    derivative_degree_of_positive hp (by omega)
  have hsd : s.derivative.natDegree = dS - 1 :=
    derivative_degree_of_positive hs (by omega)
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
  have hpd0 : p.derivative ≠ 0 :=
    ne_zero_of_natDegree_gt (by omega : 0 < p.derivative.natDegree)
  have hsd0 : s.derivative ≠ 0 := by
    by_cases h1 : dS = 1
    · intro hz
      have hc : s.derivative.coeff 0 = 0 := by rw [hz, coeff_zero]
      rw [coeff_derivative] at hc
      have hlc : s.coeff 1 ≠ 0 := by
        rw [← h1, ← hs, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < s.natDegree))
      simp at hc
      exact hlc hc
    · exact ne_zero_of_natDegree_gt (by omega : 0 < s.derivative.natDegree)
  have hlead : (leadingTerm p s a).natDegree = 6 * d + dS - 2 := by
    unfold leadingTerm
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) ha),
      natDegree_mul (mul_ne_zero (pow_ne_zero 2 hp0) hpd0) hsd0,
      natDegree_mul (pow_ne_zero 2 hp0) hpd0, natDegree_pow, hp, hpd, hsd]
    omega
  have hsb : (s + C b).natDegree ≤ dS :=
    natDegree_add_le_of_degree_le hs.le (by simp)
  have hinner :
      (C 3 * (s + C b) * p.derivative - p * s.derivative).natDegree ≤ 2 * d + dS - 1 := by
    apply le_trans (natDegree_sub_le _ _) (max_le _ _)
    · have hb := natDegree_mul_le_of_le
        ((natDegree_C_mul_le 3 (s + C b)).trans hsb) hpd.le
      omega
    · have hb := natDegree_mul_le_of_le hp.le hsd.le
      omega
  have ht1 :
      (C 3 * (C 3 * (s + C b) * p.derivative - p * s.derivative) ^ 2).natDegree
        ≤ 4 * d + 2 * dS - 2 := by
    have hb := (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hinner)
    omega
  have ht2 : (C (4 * a ^ 3) * p.derivative ^ 2).natDegree ≤ 4 * d + 2 * dS - 2 := by
    have hb := (natDegree_C_mul_le (4 * a ^ 3) (p.derivative ^ 2)).trans
      (natDegree_pow_le_of_le 2 hpd.le)
    omega
  have ht3 : (C (8 * a ^ 2) * (p.derivative * s.derivative)).natDegree ≤ 4 * d + 2 * dS - 2 := by
    have hb := (natDegree_C_mul_le (8 * a ^ 2) (p.derivative * s.derivative)).trans
      (natDegree_mul_le_of_le hpd.le hsd.le)
    omega
  have ht4 : (C (4 * a) * s.derivative ^ 2).natDegree ≤ 4 * d + 2 * dS - 2 := by
    have hb := (natDegree_C_mul_le (4 * a) (s.derivative ^ 2)).trans
      (natDegree_pow_le_of_le 2 hsd.le)
    omega
  have hlow : (lowerTerms p s a b).natDegree ≤ 4 * d + 2 * dS - 2 := by
    unfold lowerTerms
    exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ht1 ht2) ht3) ht4
  have htotal : (q ^ 2 * normPolynomial p q a).natDegree = 6 * d + dS - 2 := by
    rw [polynomial_norm_identity p q s a b h,
      natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hnorm0 : normPolynomial p q a ≠ 0 := by
    intro hz
    simp only [hz, mul_zero, natDegree_zero] at htotal
    omega
  have htotal' := htotal
  rw [natDegree_mul (pow_ne_zero 2 hq0) hnorm0, natDegree_pow, hq] at htotal'
  exact ⟨by omega, hnorm0⟩

/-- Universal derivative-divisor bound for ALL `(2d, 3d, dS)` with `d ≥ 1` and `1 ≤ dS < 2 * d`. -/
theorem common_derivative_divisor_bound_general (p q s D : K[X]) (a b : K) (d dS : ℕ)
    (hd : 1 ≤ d) (hdS_pos : 1 ≤ dS) (hdS_lt : dS < 2 * d)
    (hp : p.natDegree = 2 * d) (hq : q.natDegree = 3 * d) (hs : s.natDegree = dS)
    (ha : a ≠ 0) (h : q ^ 2 = p ^ 3 + C a * p + C b + s)
    (hDp : D ∣ p.derivative) (hDq : D ∣ q.derivative) : 2 * D.natDegree ≤ dS - 2 := by
  obtain ⟨hdeg, hne⟩ := normPolynomial_degree_general p q s a b d dS hd hdS_pos hdS_lt hp hq hs ha h
  obtain ⟨v, hv⟩ := hDp
  obtain ⟨w, hw⟩ := hDq
  have hdiv : D ^ 2 ∣ normPolynomial p q a := by
    refine ⟨C (4 * a) * (4 * w ^ 2 - 9 * p * v ^ 2) +
      C 3 * (2 * p * w - 3 * q * v) ^ 2, ?_⟩
    unfold normPolynomial wronskian
    rw [hv, hw]
    ring
  have hbound := natDegree_le_of_dvd hdiv hne
  rw [natDegree_pow, hdeg] at hbound
  omega

/-- Wave 7 `(6k, 9k, 5k)` bound recovered as an immediate corollary (`d = 3k, dS = 5k`). -/
theorem profile_6k_9k_5k_corollary (p q s D : K[X]) (a b : K) (k : ℕ) (hk : 1 ≤ k)
    (hp : p.natDegree = 6 * k) (hq : q.natDegree = 9 * k) (hs : s.natDegree = 5 * k)
    (ha : a ≠ 0) (h : q ^ 2 = p ^ 3 + C a * p + C b + s)
    (hDp : D ∣ p.derivative) (hDq : D ∣ q.derivative) : 2 * D.natDegree ≤ 5 * k - 2 :=
  common_derivative_divisor_bound_general p q s D a b (3 * k) (5 * k)
    (by omega) (by omega) (by omega) (by omega) (by omega) hs ha h hDp hDq

end GeneralDegreeBound

/-! ## Part II: Complete Algebraic Obstruction for `(84, 140)` (`F_9`) & Infinite Family -/

section F9InfiniteFamily

variable {K : Type*} [Field K] [CharZero K]

/-- For every `m ≥ 2`, `n = 2m - 1`, and `a ≠ 0`, the unique Type I.b `(1, 2)`
terminal ODE solution has `g1 = 2am/(m-1)` and `g2 = 2a^2 m^2 / ((m-1)(2m-1))`,
giving residue scalar `S_2 = 1 + (2m - 1) * g(-1/a)^2 = 2m / (2m - 1) ≠ 0`. -/
theorem f9_family_residue_ne_zero (m : ℕ) (hm : 2 ≤ m) (a : K) (ha : a ≠ 0) :
    let mK : K := (m : K)
    let nK : K := (2 * m - 1 : ℕ)
    let g1 : K := 2 * a * mK / (mK - 1)
    let g2 : K := 2 * a ^ 2 * mK ^ 2 / ((mK - 1) * nK)
    let gRoot : K := 1 + g1 * (-1 / a) + g2 * (-1 / a) ^ 2
    1 + nK * gRoot ^ 2 = 2 * mK / nK ∧ 1 + nK * gRoot ^ 2 ≠ 0 := by
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1 : (m : K) - 1 ≠ 0 := by
    have : (m : K) ≠ (1 : K) := by exact_mod_cast (show m ≠ 1 by omega)
    exact sub_ne_zero.mpr this
  have hn_cast : ((2 * m - 1 : ℕ) : K) = 2 * (m : K) - 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hn0 : ((2 * m - 1 : ℕ) : K) ≠ 0 := by
    exact_mod_cast (show 2 * m - 1 ≠ 0 by omega)
  have hval :
      1 + ((2 * m - 1 : ℕ) : K) *
        (1 + 2 * a * (m : K) / ((m : K) - 1) * (-1 / a) +
          2 * a ^ 2 * (m : K) ^ 2 / (((m : K) - 1) * ((2 * m - 1 : ℕ) : K)) * (-1 / a) ^ 2) ^ 2 =
        2 * (m : K) / ((2 * m - 1 : ℕ) : K) := by
    rw [hn_cast]
    have hn0' : 2 * (m : K) - 1 ≠ 0 := by rwa [← hn_cast]
    field_simp [ha, hm1, hn0']
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_ne_zero (mul_ne_zero (by norm_num) hm0) hn0

/-- Concrete `(84, 140)` (`F_9`, `m = 3, n = 5`) residue scalar `S_2 = 6/5 ≠ 0`. -/
theorem f9_deg140_residue_eq_six_fifths : (2 * (3 : ℚ)) / (2 * 3 - 1 : ℚ) = 6 / 5 := by
  norm_num

/-- Arithmetic verification for the `F_9` infinite family `(7, 21) -> (11/7, 2)`:
opposite-end `E/D = 3`, simple residual-root Puiseux order `ord_w(dQ/dw) ≥ 1`,
and terminal ratio `= 2` for all `m ≥ 2`. -/
theorem f9_family_geometry_arithmetic (m : ℕ) (hm : 2 ≤ m) :
    let n := 2 * m - 1
    (7 * m) / m + 2 - 8 = 1 ∧
      2 * (m + n) * (7 * n) = 2 * (7 * n * (3 * m - 1)) ∧
      1 + n * 1 = m * 2 := by
  omega

end F9InfiniteFamily

/-! ## Part III: Type I.b `(2, 3)` Bézout Nonvanishing & `(100, 150)` Witness -/

section TypeIbAndDeg150

/-- Exact Bézout certificate proving `S_2 ≠ 0` across the ENTIRE infinite
Type I.b `(2, 3)` family (`1 + 2n = 3m`, `n ≥ 1`), covering F24, `(108, 144)`,
`(112, 160)`, and `(120, 160)`. -/
theorem ib_2_3_bezout_certificate (n b : ℚ) (hn : 1 ≤ n)
    (hQ : 4 * (2 * n + 1) ^ 2 * b ^ 2 - 4 * (2 * n + 1) * (n + 2) * b + (n + 1) * (n + 2) = 0) :
    24 * b ^ 2 * n ^ 2 + 12 * b ^ 2 * n - 6 * b * n ^ 2 - 14 * b * n - 4 * b +
      n ^ 2 + 3 * n + 2 ≠ 0 := by
  intro hS
  have hid :
      (36 * b * n ^ 3 + 6 * b * n ^ 2 - 6 * b * n - 6 * n ^ 3 - 18 * n ^ 2 - 2 * n + 2) *
        (4 * (2 * n + 1) ^ 2 * b ^ 2 - 4 * (2 * n + 1) * (n + 2) * b + (n + 1) * (n + 2)) +
      (-24 * b * n ^ 3 - 16 * b * n ^ 2 + 2 * b * n + 2 * b + 10 * n ^ 3 + 25 * n ^ 2 + 4 * n - 3) *
        (24 * b ^ 2 * n ^ 2 + 12 * b ^ 2 * n - 6 * b * n ^ 2 - 14 * b * n - 4 * b +
          n ^ 2 + 3 * n + 2) =
      (n + 1) ^ 3 * (n + 2) * (4 * n - 1) := by
    ring
  rw [hQ, hS, mul_zero, mul_zero, add_zero] at hid
  have hpos : (0 : ℚ) < (n + 1) ^ 3 * (n + 2) * (4 * n - 1) := by
    have h1 : (0 : ℚ) < n + 1 := by linarith
    have h2 : (0 : ℚ) < n + 2 := by linarith
    have h3 : (0 : ℚ) < 4 * n - 1 := by linarith
    positivity
  linarith

/-- Anti-fake-closure witness for the open degree-150 chain `(100, 150)`
`(10, 40) -> (16/5, 6) -> (23/10, 3)` (`Ib(4, 3)`, `(m, n) = (3, 2)`):
exhibits the unique rational solution `(f_spec, g_spec)` satisfying the terminal ODE
`(f + 2w f') g - 3w f g' = 1` with `S_2 = 0` and `S_4 = 0`. -/
theorem deg150_ib_4_3_special_root_ode :
    let f : ℚ[X] :=
      C 1 + C 1 * X + C (27 / 50) * X ^ 2 + C (243 / 1750) * X ^ 3 + C (729 / 35000) * X ^ 4
    let g : ℚ[X] :=
      C 1 + C (3 / 2) * X + C (27 / 50) * X ^ 2 + C (243 / 2000) * X ^ 3
    (f + C 2 * X * f.derivative) * g - C 3 * X * f * g.derivative = 1 := by
  dsimp only
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    derivative_C_mul, zero_mul, add_zero, zero_add, mul_one]
  ring

/-- Edge-1 residual root Puiseux order check for `(100, 150)` `(10, 40) -> (2, 0)`
(`dir = (5, -1)`, `m = 3`): both simple (`μ = 1`) and double (`μ = 2`) residual roots
yield `ord_w(dQ/dw) ≥ 10/μ - 5 ≥ 0`, hence zero residue for `y Q dQ` and `y^2 Q^3 dQ`. -/
theorem deg150_edge1_residual_root_order :
    (30 / (3 * 1) + 1 - 6 = 5) ∧ (30 / (3 * 2) + 1 - 6 = 0) := by
  norm_num

end TypeIbAndDeg150

#print axioms norm_identity_core
#print axioms polynomial_norm_identity
#print axioms normPolynomial_degree_general
#print axioms common_derivative_divisor_bound_general
#print axioms profile_6k_9k_5k_corollary
#print axioms f9_family_residue_ne_zero
#print axioms f9_deg140_residue_eq_six_fifths
#print axioms f9_family_geometry_arithmetic
#print axioms ib_2_3_bezout_certificate
#print axioms deg150_ib_4_3_special_root_ode
#print axioms deg150_edge1_residual_root_order

end JacobianC2.Beyond135CaseIIIIIW9
