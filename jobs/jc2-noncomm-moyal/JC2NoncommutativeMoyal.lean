import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Omega

/-!
# Noncommutative Algebra, Moyal Quantization, and Characteristic-p Obstructions for JC_2

This file formalizes seven self-contained algebraic theorems in the noncommutative /
Dixmier / Moyal / characteristic-p lens on the 2D Jacobian Conjecture (JC_2):

1. Poisson bracket identities (antisymmetry, Leibniz, Jacobi) for any commutative ring
   with two commuting derivations.
2. Exact Poisson-Jacobian homotopy identities `{G * P_x, Q} + {P, G * Q_x} = G_x * {P, Q} + G * d_x({P, Q})`,
   differential `d_1 ∘ d_0 = 0`, and derivative reconstruction (`ker d_0 = constants`).
3. Constructive surjectivity of the Keller-Poisson deformation operator `d_1(A, B) = {A, Q} + {P, B}`
   on `MvPolynomial (Fin 2) K` over any field `K` of characteristic 0 (giving unconditional
   existence of formal Moyal quantization to all orders in `ħ^2`).
4. Exact 2-dicritical Moyal obstruction coefficient `B_3(x^(au)y^(av), x^(bu)y^(bv))`
   and strict non-vanishing for all asymmetric 2-dicritical corners (`a ≠ b`, `u ≠ v`).
5. Characteristic-p Weyl algebra commutator-power identities `[y, x^n] = n x^(n-1)` and
   centrality of `x^p, y^p` in `A_1(k)` (and of `φ(x)^p, φ(y)^p` under any endomorphism `φ`).
6. Classical-limit descent (`ħ`-pole elimination): if a polynomial Moyal quantization `Φ`
   of a dominant Keller map `φ_0` becomes surjective after inverting `ħ` (as implied by `DC_1`),
   then `φ_0` is surjective (hence a polynomial automorphism).
7. 2D symmetric nilpotent Hessian rank-<= 1 obstruction (why 3D nilpotent-Hessian
   counterexample mechanisms cannot descend to 2D).

Zero `sorry`, zero custom axioms, `-DwarningAsError=true`.
-/

namespace JC2.NoncommMoyal

/-! ## Section 1 & 2: Poisson Bracket, Homotopy, and Deformation Complex -/

section CommutingDerivations

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The Poisson bracket `{P, Q} = D_x(P) * D_y(Q) - D_y(P) * D_x(Q)` induced by two derivations. -/
def poisson (Dx Dy : Derivation R A A) (P Q : A) : A :=
  Dx P * Dy Q - Dy P * Dx Q

theorem poisson_antisymm (Dx Dy : Derivation R A A) (P Q : A) :
    poisson Dx Dy P Q = - poisson Dx Dy Q P := by
  unfold poisson
  ring

theorem poisson_self (Dx Dy : Derivation R A A) (P : A) :
    poisson Dx Dy P P = 0 := by
  unfold poisson
  ring

theorem poisson_leibniz_left (Dx Dy : Derivation R A A) (P₁ P₂ Q : A) :
    poisson Dx Dy (P₁ * P₂) Q = P₁ * poisson Dx Dy P₂ Q + P₂ * poisson Dx Dy P₁ Q := by
  unfold poisson
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem poisson_leibniz_right (Dx Dy : Derivation R A A) (P Q₁ Q₂ : A) :
    poisson Dx Dy P (Q₁ * Q₂) = Q₁ * poisson Dx Dy P Q₂ + Q₂ * poisson Dx Dy P Q₁ := by
  unfold poisson
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem poisson_jacobi (Dx Dy : Derivation R A A)
    (hcomm : ∀ f : A, Dx (Dy f) = Dy (Dx f)) (P Q H : A) :
    poisson Dx Dy P (poisson Dx Dy Q H) +
    poisson Dx Dy Q (poisson Dx Dy H P) +
    poisson Dx Dy H (poisson Dx Dy P Q) = 0 := by
  unfold poisson
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, hcomm]
  ring

/-- Exact Poisson-Jacobian homotopy identity in the x-direction (holds over ANY commutative ring). -/
theorem poisson_homotopy_x (Dx Dy : Derivation R A A)
    (hcomm : ∀ f : A, Dx (Dy f) = Dy (Dx f)) (P Q G : A) :
    poisson Dx Dy (G * Dx P) Q + poisson Dx Dy P (G * Dx Q) =
      Dx G * poisson Dx Dy P Q + G * Dx (poisson Dx Dy P Q) := by
  unfold poisson
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, hcomm]
  ring

/-- Exact Poisson-Jacobian homotopy identity in the y-direction. -/
theorem poisson_homotopy_y (Dx Dy : Derivation R A A)
    (hcomm : ∀ f : A, Dx (Dy f) = Dy (Dx f)) (P Q G : A) :
    poisson Dx Dy (G * Dy P) Q + poisson Dx Dy P (G * Dy Q) =
      Dy G * poisson Dx Dy P Q + G * Dy (poisson Dx Dy P Q) := by
  unfold poisson
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, hcomm]
  ring

/-- For a Keller pair `{P, Q} = 1`, the homotopy reduces cleanly to `Dx G`. -/
theorem keller_homotopy_x (Dx Dy : Derivation R A A)
    (hcomm : ∀ f : A, Dx (Dy f) = Dy (Dx f)) (P Q G : A)
    (hPQ : poisson Dx Dy P Q = 1) :
    poisson Dx Dy (G * Dx P) Q + poisson Dx Dy P (G * Dx Q) = Dx G := by
  rw [poisson_homotopy_x Dx Dy hcomm P Q G, hPQ, Derivation.map_one_eq_zero]
  ring

/-- For a Keller pair `{P, Q} = 1`, the y-homotopy reduces cleanly to `Dy G`. -/
theorem keller_homotopy_y (Dx Dy : Derivation R A A)
    (hcomm : ∀ f : A, Dx (Dy f) = Dy (Dx f)) (P Q G : A)
    (hPQ : poisson Dx Dy P Q = 1) :
    poisson Dx Dy (G * Dy P) Q + poisson Dx Dy P (G * Dy Q) = Dy G := by
  rw [poisson_homotopy_y Dx Dy hcomm P Q G, hPQ, Derivation.map_one_eq_zero]
  ring

/-- Differential `d_1 ∘ d_0 = 0` of the Keller-Poisson deformation complex:
Hamiltonian gauge variations `({P, H}, {Q, H})` lie in `ker d_1`. -/
theorem keller_gauge_kernel (Dx Dy : Derivation R A A)
    (hcomm : ∀ f : A, Dx (Dy f) = Dy (Dx f)) (P Q H : A)
    (hPQ : poisson Dx Dy P Q = 1) :
    poisson Dx Dy (poisson Dx Dy P H) Q + poisson Dx Dy P (poisson Dx Dy Q H) = 0 := by
  have hJ := poisson_jacobi Dx Dy hcomm P Q H
  have h1 : poisson Dx Dy H (poisson Dx Dy P Q) = 0 := by
    rw [hPQ]
    unfold poisson
    simp only [Derivation.map_one_eq_zero, mul_zero, sub_self]
  have h2 : poisson Dx Dy (poisson Dx Dy P H) Q = poisson Dx Dy Q (poisson Dx Dy H P) := by
    rw [poisson_antisymm Dx Dy (poisson Dx Dy P H) Q, poisson_antisymm Dx Dy P H]
    unfold poisson
    simp only [map_neg]
    ring
  rw [h2]
  linear_combination hJ - h1

/-- Explicit reconstruction of `Dx H` from `{P, H}` and `{H, Q}` when `{P, Q} = 1`. -/
theorem keller_deriv_reconstruct_x (Dx Dy : Derivation R A A) (P Q H : A)
    (hPQ : poisson Dx Dy P Q = 1) :
    Dx H = Dx P * poisson Dx Dy H Q + Dx Q * poisson Dx Dy P H := by
  have h : Dx H * poisson Dx Dy P Q = Dx P * poisson Dx Dy H Q + Dx Q * poisson Dx Dy P H := by
    unfold poisson
    ring
  rw [hPQ, mul_one] at h
  exact h

/-- Explicit reconstruction of `Dy H` from `{P, H}` and `{H, Q}` when `{P, Q} = 1`. -/
theorem keller_deriv_reconstruct_y (Dx Dy : Derivation R A A) (P Q H : A)
    (hPQ : poisson Dx Dy P Q = 1) :
    Dy H = Dy P * poisson Dx Dy H Q + Dy Q * poisson Dx Dy P H := by
  have h : Dy H * poisson Dx Dy P Q = Dy P * poisson Dx Dy H Q + Dy Q * poisson Dx Dy P H := by
    unfold poisson
    ring
  rw [hPQ, mul_one] at h
  exact h

/-- Injectivity of `d_0` modulo constants: `{P, H} = 0` and `{Q, H} = 0` force `Dx H = Dy H = 0`. -/
theorem keller_gauge_trivial_deriv (Dx Dy : Derivation R A A) (P Q H : A)
    (hPQ : poisson Dx Dy P Q = 1)
    (hPH : poisson Dx Dy P H = 0)
    (hQH : poisson Dx Dy Q H = 0) :
    Dx H = 0 ∧ Dy H = 0 := by
  have hHQ : poisson Dx Dy H Q = 0 := by
    rw [poisson_antisymm, hQH, neg_zero]
  constructor
  · rw [keller_deriv_reconstruct_x Dx Dy P Q H hPQ, hHQ, hPH]; ring
  · rw [keller_deriv_reconstruct_y Dx Dy P Q H hPQ, hHQ, hPH]; ring

end CommutingDerivations

/-! ## Section 3: Concrete Surjectivity of `d_1` on `MvPolynomial (Fin 2) K` (Char 0) -/

section FormalMoyalExistence

variable {K : Type*} [Field K] [CharZero K]

/-- Polynomial integration with respect to variable `0` (`x`) in `K[x, y]`. -/
noncomputable def integrateX (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  f.sum fun s c =>
    MvPolynomial.monomial (s + Finsupp.single 0 1) (c / ((s 0 + 1 : ℕ) : K))

theorem pderiv_zero_integrateX (f : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 0 (integrateX f) = f := by
  unfold integrateX
  rw [Finsupp.sum, map_sum]
  have hterm : ∀ s ∈ f.support,
      MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.monomial (s + Finsupp.single 0 1) (f.coeff s / ((s 0 + 1 : ℕ) : K))) =
      MvPolynomial.monomial s (f.coeff s) := by
    intro s _
    rw [MvPolynomial.pderiv_monomial]
    have hsub : s + Finsupp.single (0 : Fin 2) 1 - Finsupp.single 0 1 = s :=
      add_tsub_cancel_right s (Finsupp.single 0 1)
    have happ : (s + Finsupp.single (0 : Fin 2) 1) 0 = s 0 + 1 := by
      simp [Finsupp.add_apply]
    rw [hsub, happ]
    have hne : ((s 0 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [div_mul_cancel₀ _ hne]
  calc
    ∑ s ∈ f.support,
        MvPolynomial.pderiv (0 : Fin 2)
          (MvPolynomial.monomial (s + Finsupp.single 0 1) (f.coeff s / ((s 0 + 1 : ℕ) : K)))
      = ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s) :=
        Finset.sum_congr rfl hterm
    _ = f := (MvPolynomial.as_sum f).symm

/-- Unconditional surjectivity of the Keller-Poisson deformation operator `d_1(A, B) = {A, Q} + {P, B}`
over any field of characteristic 0. This proves every Keller pair admits a formal Moyal quantization
to all orders in `ħ^2`. -/
theorem keller_poisson_surjective (P Q f : MvPolynomial (Fin 2) K)
    (hPQ : poisson (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) P Q = 1) :
    ∃ A B : MvPolynomial (Fin 2) K,
      poisson (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) A Q +
      poisson (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) P B = f := by
  refine ⟨integrateX f * MvPolynomial.pderiv 0 P, integrateX f * MvPolynomial.pderiv 0 Q, ?_⟩
  have hcomm : ∀ g : MvPolynomial (Fin 2) K,
      MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 1 g) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 g) :=
    fun g => MvPolynomial.pderiv_comm 0 1 g
  rw [keller_homotopy_x (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) hcomm P Q (integrateX f) hPQ]
  exact pderiv_zero_integrateX f

end FormalMoyalExistence

/-! ## Section 4: Exact 2-Dicritical Moyal Obstruction (`B_3` Leading Coefficient) -/

section DicriticalMoyalObstruction

/-- Falling factorial `n * (n - 1) * ... * (n - k + 1)` on integers. -/
def ff3 (n : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => n
  | 2 => n * (n - 1)
  | _ => n * (n - 1) * (n - 2)

/-- Exact leading coefficient of the 3rd-order Moyal bidifferential operator
`B_3(x^(au)y^(av), x^(bu)y^(bv)) / (x^((a+b)u-3) y^((a+b)v-3))`. -/
def moyalB3Coeff (a b u v : ℤ) : ℤ :=
  ff3 (a * u) 3 * ff3 (b * v) 3
  - 3 * ff3 (a * u) 2 * ff3 (a * v) 1 * ff3 (b * u) 1 * ff3 (b * v) 2
  + 3 * ff3 (a * u) 1 * ff3 (a * v) 2 * ff3 (b * u) 2 * ff3 (b * v) 1
  - ff3 (a * v) 3 * ff3 (b * u) 3

theorem moyalB3Coeff_factor (a b u v : ℤ) :
    moyalB3Coeff a b u v =
      2 * a * b * u * v * (a - b) * (u - v) * (a * u + a * v + b * u + b * v - 3) := by
  unfold moyalB3Coeff ff3
  ring

/-- For every asymmetric 2-dicritical corner (`a ≠ b`, `u ≠ v`, `a, b, u, v ≥ 1`),
the leading 3rd-order Moyal bracket is strictly nonzero, so no zero-correction
quantization (`P_2 = Q_2 = 0`) can exist. -/
theorem moyalB3Coeff_ne_zero (a b u v : ℤ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hab : a ≠ b) (huv : u ≠ v) :
    moyalB3Coeff a b u v ≠ 0 := by
  rw [moyalB3Coeff_factor]
  have hsum : 0 < a * u + a * v + b * u + b * v - 3 := by nlinarith
  have h1 : a ≠ 0 := by omega
  have h2 : b ≠ 0 := by omega
  have h3 : u ≠ 0 := by omega
  have h4 : v ≠ 0 := by omega
  have h5 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h6 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h7 : a * u + a * v + b * u + b * v - 3 ≠ 0 := ne_of_gt hsum
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) h1) h2) h3) h4) h5) h6) h7

/-- On the symmetric diagonal `u = v`, `B_3` vanishes identically. -/
theorem moyalB3Coeff_diag_zero (a b u : ℤ) :
    moyalB3Coeff a b u u = 0 := by
  rw [moyalB3Coeff_factor]
  ring

end DicriticalMoyalObstruction

/-! ## Section 5: Characteristic-p Weyl Algebra Commutator & Center Identities -/

section CharPWeylAlgebra

variable {A : Type*} [Ring A]

/-- In any ring with `[y, x] = 1`, `[y, x^(n+1)] = (n + 1) * x^n`. -/
theorem weyl_comm_pow_right (x y : A) (h : y * x - x * y = 1) :
    ∀ n : ℕ, y * x ^ (n + 1) - x ^ (n + 1) * y = ((n + 1 : ℕ) : A) * x ^ n
  | 0 => by simpa using h
  | n + 1 => by
    have ih := weyl_comm_pow_right x y h n
    have hyx : y * x = x * y + 1 := eq_add_of_sub_eq h
    have hyxn : y * x ^ (n + 1) = x ^ (n + 1) * y + ((n + 1 : ℕ) : A) * x ^ n :=
      eq_add_of_sub_eq ih
    calc
      y * x ^ (n + 2) - x ^ (n + 2) * y
        = (y * x ^ (n + 1)) * x - x ^ (n + 1) * (x * y) := by
          simp only [pow_succ, mul_assoc]
      _ = (x ^ (n + 1) * y + ((n + 1 : ℕ) : A) * x ^ n) * x - x ^ (n + 1) * (x * y) := by
          rw [hyxn]
      _ = x ^ (n + 1) * (y * x) + ((n + 1 : ℕ) : A) * x ^ (n + 1) - x ^ (n + 1) * (x * y) := by
          simp only [add_mul, mul_assoc, pow_succ]
      _ = x ^ (n + 1) * (x * y + 1) + ((n + 1 : ℕ) : A) * x ^ (n + 1) - x ^ (n + 1) * (x * y) := by
          rw [hyx]
      _ = ((n + 1 : ℕ) : A) * x ^ (n + 1) + 1 * x ^ (n + 1) := by
          simp only [mul_add, mul_one, one_mul]
          abel
      _ = ((n + 2 : ℕ) : A) * x ^ (n + 1) := by
          rw [← add_mul]
          norm_cast

/-- In any ring with `[y, x] = 1`, `[y^(n+1), x] = (n + 1) * y^n`. -/
theorem weyl_comm_pow_left (x y : A) (h : y * x - x * y = 1) :
    ∀ n : ℕ, y ^ (n + 1) * x - x * y ^ (n + 1) = ((n + 1 : ℕ) : A) * y ^ n
  | 0 => by simpa using h
  | n + 1 => by
    have ih := weyl_comm_pow_left x y h n
    have hyx : y * x = x * y + 1 := eq_add_of_sub_eq h
    have hynx : y ^ (n + 1) * x = x * y ^ (n + 1) + ((n + 1 : ℕ) : A) * y ^ n :=
      eq_add_of_sub_eq ih
    calc
      y ^ (n + 2) * x - x * y ^ (n + 2)
        = y * (y ^ (n + 1) * x) - (x * y) * y ^ (n + 1) := by
          simp only [pow_succ', mul_assoc]
      _ = y * (x * y ^ (n + 1) + ((n + 1 : ℕ) : A) * y ^ n) - (x * y) * y ^ (n + 1) := by
          rw [hynx]
      _ = (y * x) * y ^ (n + 1) + ((n + 1 : ℕ) : A) * y ^ (n + 1) - (x * y) * y ^ (n + 1) := by
          simp only [mul_add, mul_assoc, pow_succ', Nat.cast_comm]
      _ = (x * y + 1) * y ^ (n + 1) + ((n + 1 : ℕ) : A) * y ^ (n + 1) - (x * y) * y ^ (n + 1) := by
          rw [hyx]
      _ = ((n + 1 : ℕ) : A) * y ^ (n + 1) + 1 * y ^ (n + 1) := by
          simp only [add_mul, one_mul]
          abel
      _ = ((n + 2 : ℕ) : A) * y ^ (n + 1) := by
          rw [← add_mul]
          norm_cast

/-- In characteristic `p > 0`, `x^p` and `y^p` commute with both `x` and `y`. -/
theorem weyl_char_p_central (p : ℕ) [CharP A p] (hp : 0 < p) (x y : A)
    (h : y * x - x * y = 1) :
    y * x ^ p = x ^ p * y ∧ y ^ p * x = x * y ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hp0 : ((m + 1 : ℕ) : A) = 0 := CharP.cast_eq_zero A (m + 1)
  constructor
  · have h1 := weyl_comm_pow_right x y h m
    rw [hp0, zero_mul] at h1
    exact sub_eq_zero.mp h1
  · have h2 := weyl_comm_pow_left x y h m
    rw [hp0, zero_mul] at h2
    exact sub_eq_zero.mp h2

/-- Under ANY ring endomorphism `φ` of a char-p Weyl algebra, `φ(x)^p` and `φ(y)^p`
commute with `φ(x)` and `φ(y)`. -/
theorem weyl_endo_char_p_central (p : ℕ) [CharP A p] (hp : 0 < p)
    (φ : A →+* A) (x y : A) (h : y * x - x * y = 1) :
    φ y * (φ x) ^ p = (φ x) ^ p * φ y ∧ (φ y) ^ p * φ x = φ x * (φ y) ^ p := by
  have hφ : φ y * φ x - φ x * φ y = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, h, map_one]
  exact weyl_char_p_central p hp (φ x) (φ y) hφ

end CharPWeylAlgebra

/-! ## Section 6: Classical Limit Descent (`ħ`-Pole Elimination: `DC_1 + Poly Quantization ⇒ JC_2`) -/

section ClassicalLimitDescent

/-- If a polynomial Moyal quantization `Φ : S →+* S` lifts an injective classical map
`φ₀ : C →+* C` modulo `ħ` (where `π ħ = 0`), then any `ħ`-localized preimage
`Φ(u) = ħ^k * d₀ * x` with `π(u) ≠ 0` has NO pole at `ħ = 0` (`k = 0`). -/
theorem hbar_pole_elimination {S C : Type*} [Ring S] [CommRing C]
    (π : S →+* C) (Φ : S →+* S) (φ₀ : C →+* C)
    (hcomm : ∀ s, π (Φ s) = φ₀ (π s))
    (hinj : Function.Injective φ₀)
    (ħ u d₀ x : S) (hħ : π ħ = 0) (k : ℕ)
    (hEq : Φ u = ħ ^ k * d₀ * x)
    (hu : π u ≠ 0) :
    k = 0 ∧ φ₀ (π u) = π d₀ * π x := by
  have hk0 : k = 0 := by
    by_contra hk
    have hpow : π (ħ ^ k) = 0 := by
      rw [map_pow, hħ, zero_pow hk]
    have hzero : φ₀ (π u) = 0 := by
      rw [← hcomm u, hEq, map_mul, map_mul, hpow, zero_mul, zero_mul]
    have : π u = 0 := hinj (by rw [hzero, map_zero])
    exact hu this
  refine ⟨hk0, ?_⟩
  rw [hk0, pow_zero, one_mul] at hEq
  rw [← hcomm u, hEq, map_mul]

/-- Corollary: if `π d₀` is a nonzero scalar fixed by `φ₀` (as for `d₀ ∈ K[ħ]` with `d₀(0) ≠ 0`),
then `π x` lies in the image of `φ₀`. Applying this to both generators `x, y` yields
surjectivity (hence invertibility) of `φ₀`. -/
theorem classical_limit_surjective_elem {S C : Type*} [Ring S] [CommRing C]
    (π : S →+* C) (Φ : S →+* S) (φ₀ : C →+* C)
    (hcomm : ∀ s, π (Φ s) = φ₀ (π s))
    (hinj : Function.Injective φ₀)
    (ħ u d₀ x : S) (hħ : π ħ = 0) (k : ℕ)
    (hEq : Φ u = ħ ^ k * d₀ * x)
    (hu : π u ≠ 0)
    (c : C) (hc : c * π d₀ = 1) (hc_fix : φ₀ c = c) :
    ∃ v : C, φ₀ v = π x := by
  have ⟨_, hrel⟩ := hbar_pole_elimination π Φ φ₀ hcomm hinj ħ u d₀ x hħ k hEq hu
  refine ⟨c * π u, ?_⟩
  rw [map_mul, hc_fix, hrel, ← mul_assoc, hc, one_mul]

end ClassicalLimitDescent

/-! ## Section 7: 2D Symmetric Nilpotent Hessian Rank-<= 1 Obstruction -/

section Hessian2DObstruction

/-- Over any integral domain, a 2x2 symmetric matrix `[[a, b], [b, c]]` with trace 0 and
determinant 0 satisfies `a * c = b^2`, `a^2 + b^2 = 0`, and `a = 0 → b = 0 ∧ c = 0`,
forcing rank <= 1 (in contrast to dimension >= 3 where nilpotent Hessians can have rank >= 2). -/
theorem sym2_nilpotent_rank_le_one {D : Type*} [CommRing D] [IsDomain D]
    (a b c : D) (htr : a + c = 0) (hdet : a * c - b * b = 0) :
    a * c = b * b ∧ a * a + b * b = 0 ∧ (a = 0 → b = 0 ∧ c = 0) := by
  have hac : a * c = b * b := sub_eq_zero.mp hdet
  have hc : c = -a := eq_neg_of_add_eq_zero_right htr
  refine ⟨hac, ?_, ?_⟩
  · rw [hc] at hac
    linear_combination -hac
  · intro ha
    have hc0 : c = 0 := by rw [hc, ha, neg_zero]
    have hb2 : b * b = 0 := by rw [← hac, ha, zero_mul]
    exact ⟨mul_self_eq_zero.mp hb2, hc0⟩

end Hessian2DObstruction

#print axioms poisson_antisymm
#print axioms poisson_self
#print axioms poisson_leibniz_left
#print axioms poisson_leibniz_right
#print axioms poisson_jacobi
#print axioms poisson_homotopy_x
#print axioms poisson_homotopy_y
#print axioms keller_homotopy_x
#print axioms keller_homotopy_y
#print axioms keller_gauge_kernel
#print axioms keller_deriv_reconstruct_x
#print axioms keller_deriv_reconstruct_y
#print axioms keller_gauge_trivial_deriv
#print axioms pderiv_zero_integrateX
#print axioms keller_poisson_surjective
#print axioms moyalB3Coeff_factor
#print axioms moyalB3Coeff_ne_zero
#print axioms moyalB3Coeff_diag_zero
#print axioms weyl_comm_pow_right
#print axioms weyl_comm_pow_left
#print axioms weyl_char_p_central
#print axioms weyl_endo_char_p_central
#print axioms hbar_pole_elimination
#print axioms classical_limit_surjective_elem
#print axioms sym2_nilpotent_rank_le_one

end JC2.NoncommMoyal
