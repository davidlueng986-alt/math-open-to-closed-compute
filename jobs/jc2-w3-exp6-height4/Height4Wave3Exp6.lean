import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Wave 3 Explorer 6: All-d Theorems for `SECANT-HEIGHT-FOUR-REALIZATION`

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only):
1. `u_formulation_identity_delta0`: Exact `U = 4*X - a1^2` reformulation of Eq. (83) for `δ = 0`.
2. `scale_invariance_identity`: Exact weighted scale invariance under
   `V = π₁*W`, `a1 = π_A*A`, `U = 4*π₁*Ut`, `π_A^2 = 2*π₁` (eliminating `π₁` identically).
3. `eps_formulation_identity`: Exact `ε = Ut - W` identity for the mod-2 and higher-order analysis.
4. `general_delta_u_identity`: Exact general-`δ` `U`-formulation in `(b1, U, δ, m0)` with `b1 = a1 + δ`.
5. `complete_square_3m_identity`: Exact Complete-Square identity isolating `32*V*X*(X' - 1)` from
   `3*(...)`, yielding `[V^(3m)](16*m*X^2 - S^2) = 0` for all `3m > 2d + 1`, all `δ`.
6. `two_adic_valuation_ineq`: Universal all-`λ` 2-adic valuation inequality
   `B ≥ min (1 + 2*A) (2 + λ)` from the four RHS valuation bounds.
7. `sharpened_2adic_bound`: For all `d ≥ 2`, `k ≥ 1`, `λ ≥ 1/(2d - 1)`,
   `(1 + λ)/2 - 2*k*λ ≤ 1/2 - (4*k - 1)/(2*(2*d - 1)) < 1/2`.
8. `mod2_rigidity_polynomial_core`: Over any field `K` of characteristic 2, the reduced mod-2
   polynomial system at the critical slope `λ_*` has only the trivial solution `H = 0, Q = 0, u = 0`.
-/

namespace Height4Wave3Exp6

theorem u_formulation_identity_delta0 {R : Type*} [CommRing R]
    (V a1 a1' X X' U U' m0 u2 : R)
    (hY : 4 * X = a1 ^ 2 + U)
    (hY' : 4 * X' = 2 * a1 * a1' + U')
    (hu2 : 12 * m0 = u2) :
    16 * X * (4 * V * X' - 6 * X + 3 * a1 ^ 2 + 2 * V)
      - 6 * (a1 ^ 4 + 4 * V * a1 ^ 2 + 16 * m0 * V ^ 3) =
    2 * (2 * V * a1 ^ 2 * U' + 2 * V * U * U' + 4 * V * a1 ^ 3 * a1'
         + 4 * V * U * a1 * a1' - 8 * V * a1 ^ 2 + 4 * V * U
         - 4 * u2 * V ^ 3 - 3 * U ^ 2) := by
  linear_combination
    (4 * V * (a1 ^ 2 + U)) * hY'
    + (16 * V * X' - 24 * X - 6 * (a1 ^ 2 + U) + 12 * a1 ^ 2 + 8 * V) * hY
    - (8 * V ^ 3) * hu2

theorem scale_invariance_identity {R : Type*} [CommRing R]
    (W pi1 piA A A' Ut Ut' u2t V a1 a1' U U' u2 : R)
    (hpi : piA ^ 2 = 2 * pi1)
    (hV : V = pi1 * W)
    (ha1 : a1 = piA * A)
    (ha1' : pi1 * a1' = piA * A')
    (hU : U = 4 * pi1 * Ut)
    (hU' : U' = 4 * Ut')
    (hu2 : pi1 * u2 = 4 * u2t) :
    pi1 * (3 * U ^ 2 - 2 * V * a1 ^ 2 * U' - 2 * V * U * U'
           - 4 * V * a1 ^ 3 * a1' - 4 * V * U * a1 * a1'
           + 8 * V * a1 ^ 2 - 4 * V * U + 4 * u2 * V ^ 3) =
    16 * pi1 ^ 3 * (3 * Ut ^ 2 - W * Ut + u2t * W ^ 3
                    - W * A ^ 2 * (Ut' + A * A' - 1)
                    - 2 * W * Ut * (Ut' + A * A')) := by
  subst hV ha1 hU hU'
  have h1 : pi1 * (4 * (pi1 * W) * (piA * A) ^ 3 * a1') =
      4 * pi1 * W * piA ^ 3 * A ^ 3 * (pi1 * a1') := by ring
  have h2 : pi1 * (4 * (pi1 * W) * (4 * pi1 * Ut) * (piA * A) * a1') =
      16 * pi1 ^ 2 * W * Ut * piA * A * (pi1 * a1') := by ring
  have h3 : pi1 * (4 * u2 * (pi1 * W) ^ 3) =
      4 * pi1 ^ 3 * W ^ 3 * (pi1 * u2) := by ring
  linear_combination
    (-4 * pi1 * W * piA ^ 3 * A ^ 3 - 16 * pi1 ^ 2 * W * Ut * piA * A) * ha1'
    + (4 * pi1 ^ 3 * W ^ 3) * hu2
    + (-8 * pi1 ^ 2 * W * A ^ 2 * Ut' - 4 * pi1 * W * A ^ 3 * A' * (piA ^ 2 + 2 * pi1)
       - 16 * pi1 ^ 2 * W * Ut * A * A' + 8 * pi1 ^ 2 * W * A ^ 2) * hpi

theorem eps_formulation_identity {R : Type*} [CommRing R]
    (W A A' eps eps' u2t : R) :
    3 * (W + eps) ^ 2 - W * (W + eps) + u2t * W ^ 3
      - W * A ^ 2 * ((1 + eps') + A * A' - 1)
      - 2 * W * (W + eps) * ((1 + eps') + A * A') =
    3 * eps ^ 2 + 3 * W * eps + u2t * W ^ 3
      - 2 * W ^ 2 * eps' - 2 * W * eps * eps'
      - W * (A ^ 2 + 2 * W + 2 * eps) * (A * A') - W * A ^ 2 * eps' := by
  ring

theorem general_delta_u_identity {R : Type*} [CommRing R]
    (V delta m0 a1 b1 b1' X X' U U' : R)
    (ha1 : a1 = b1 - delta)
    (hY : 4 * X = b1 ^ 2 - delta * b1 - delta ^ 2 + U)
    (hY' : 4 * X' = 2 * b1 * b1' - delta * b1' + U') :
    16 * X * (4 * V * X' - 6 * X + 3 * a1 ^ 2 + 3 * delta * a1 + 2 * V)
      - 6 * (a1 ^ 4 + 2 * delta * a1 ^ 3 + 4 * V * a1 ^ 2
             - 8 * m0 * delta * V ^ 2 * a1 + 16 * m0 * V ^ 3) =
    2 * ((-48 * V ^ 3 * m0 + 4 * V * U * b1 * b1' + 2 * V * U * U' + 4 * V * U
          + 4 * V * b1 ^ 3 * b1' + 2 * V * b1 ^ 2 * U' - 8 * V * b1 ^ 2 - 3 * U ^ 2)
         + delta * (2 * V * (12 * V * m0 * b1 - U * b1' - 3 * b1 ^ 2 * b1' - b1 * U' + 10 * b1))
         + delta ^ 2 * (-24 * V ^ 2 * m0 - 2 * V * b1 * b1' - 2 * V * U' - 16 * V + 6 * U + 3 * b1 ^ 2)
         + delta ^ 3 * (2 * (V * b1' - 3 * b1))) := by
  subst ha1
  linear_combination
    (4 * V * (b1 ^ 2 - delta * b1 - delta ^ 2 + U)) * hY'
    + (16 * V * X' - 24 * X - 6 * (b1 ^ 2 - delta * b1 - delta ^ 2 + U)
       + 12 * (b1 - delta) ^ 2 + 12 * delta * (b1 - delta) + 8 * V) * hY

theorem complete_square_3m_identity {R : Type*} [CommRing R]
    (V delta m0 a1 X X' S : R)
    (hS : 2 * S = 2 * a1 ^ 2 + 2 * delta * a1 - 8 * X + 4 * V - delta ^ 2) :
    4 * (16 * X * (4 * V * X' - 6 * X + 3 * a1 ^ 2 + 3 * delta * a1 + 2 * V)
         - 6 * (a1 ^ 4 + 2 * delta * a1 ^ 3 + 4 * V * a1 ^ 2
                - 8 * m0 * delta * V ^ 2 * a1 + 16 * m0 * V ^ 3)) =
    8 * (32 * V * X * (X' - 1))
      - 3 * (8 * S ^ 2 - 32 * delta ^ 2 * X
             - 8 * (8 * m0 * delta * V ^ 2 + 4 * delta * V - delta ^ 3) * a1
             + 128 * m0 * V ^ 3 - 32 * V ^ 2 + 16 * delta ^ 2 * V - 2 * delta ^ 4) := by
  linear_combination
    (6 * (2 * S + (2 * a1 ^ 2 + 2 * delta * a1 - 8 * X + 4 * V - delta ^ 2))) * hS

theorem two_adic_valuation_ineq (A B lam : ℚ)
    (h : min (1 + 2 * A + B) (min (2 + 4 * A) (min (3 + lam + 2 * A) (2 + lam + B))) ≤ 2 * B) :
    min (1 + 2 * A) (2 + lam) ≤ B := by
  rcases min_le_iff.mp h with h1 | h2
  · exact min_le_of_left_le (by linarith)
  · rcases min_le_iff.mp h2 with h21 | h22
    · exact min_le_of_left_le (by linarith)
    · rcases min_le_iff.mp h22 with h31 | h32
      · by_cases hcmp : 1 + 2 * A ≤ 2 + lam
        · exact min_le_of_left_le (by linarith)
        · exact min_le_of_right_le (by linarith)
      · exact min_le_of_right_le (by linarith)

theorem sharpened_2adic_bound (d k : ℤ) (lam : ℚ)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hlam : (1 : ℚ) / (2 * (d : ℚ) - 1) ≤ lam) :
    (1 + lam) / 2 - 2 * (k : ℚ) * lam ≤ (1 : ℚ) / 2 - (4 * (k : ℚ) - 1) / (2 * (2 * (d : ℚ) - 1))
    ∧ (1 : ℚ) / 2 - (4 * (k : ℚ) - 1) / (2 * (2 * (d : ℚ) - 1)) < (1 : ℚ) / 2 := by
  have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hkq : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hden : (0 : ℚ) < 2 * (d : ℚ) - 1 := by linarith
  have h4k : (0 : ℚ) < 4 * (k : ℚ) - 1 := by linarith
  constructor
  · have hmul : (4 * (k : ℚ) - 1) * ((1 : ℚ) / (2 * (d : ℚ) - 1)) ≤ (4 * (k : ℚ) - 1) * lam :=
      mul_le_mul_of_nonneg_left hlam (le_of_lt h4k)
    have hdiv : (4 * (k : ℚ) - 1) / (2 * (2 * (d : ℚ) - 1)) =
        ((4 * (k : ℚ) - 1) * ((1 : ℚ) / (2 * (d : ℚ) - 1))) / 2 := by ring
    linarith
  · have hpos : (0 : ℚ) < (4 * (k : ℚ) - 1) / (2 * (2 * (d : ℚ) - 1)) :=
      div_pos h4k (by linarith)
    linarith

open Polynomial in
theorem mod2_rigidity_polynomial_core {K : Type*} [Field K] [CharP K 2]
    (P Q H : K[X]) (u : K)
    (hQ0 : Q.eval 0 = 0) (hH0 : H.eval 0 = 0)
    (h1 : H ^ 2 + H = P ^ 2 * Q ^ 2)
    (h2 : X * Q ^ 2 + C u * X = (P ^ 2 + X * Q ^ 2) * (H + P * Q)) :
    H = 0 ∧ Q = 0 ∧ u = 0 := by
  have htwoK : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have htwo : (2 : K[X]) = 0 := by
    rw [show (2 : K[X]) = C (2 : K) from by simp, htwoK, map_zero]
  set R : K[X] := H + P * Q
  have hR2 : R ^ 2 = H := by
    have hsq : R ^ 2 = H ^ 2 + P ^ 2 * Q ^ 2 := by
      dsimp [R]
      linear_combination (H * (P * Q)) * htwo
    linear_combination hsq - h1 + H * htwo
  have hPQ : P * Q = R ^ 2 + R := by
    dsimp [R]
    linear_combination -hR2 + H * htwo
  have hR_zero : R = 0 := by
    by_contra hRne
    have hnot_PQ : P * Q ≠ 0 := by
      intro hPQ0
      have hRR : R * (R + 1) = 0 := by linear_combination -hPQ + hPQ0
      rcases mul_eq_zero.mp hRR with h0 | h1'
      · exact hRne h0
      · have hR1 : R = 1 := by linear_combination h1' + (1 : K[X]) * htwo
        have hH1 : H = 1 := by rw [← hR2, hR1, one_pow]
        have hev : (1 : K) = 0 := by
          simpa [hH1] using hH0
        exact one_ne_zero hev
    have hQne : Q ≠ 0 := right_ne_zero_of_mul hnot_PQ
    have hPne : P ≠ 0 := left_ne_zero_of_mul hnot_PQ
    have hQdeg : 1 ≤ Q.natDegree := by
      by_contra hlt
      have hQ0deg : Q.natDegree = 0 := by omega
      have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQ0deg
      have hc0 : Q.coeff 0 = 0 := by simpa [hQC] using hQ0
      exact hQne (by simp [hQC, hc0])
    have hQ2ne : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQne
    have hXQ2ne : X * Q ^ 2 ≠ 0 := mul_ne_zero X_ne_zero hQ2ne
    have hP2ne : P ^ 2 ≠ 0 := pow_ne_zero 2 hPne
    have hdeg_XQ2 : (X * Q ^ 2).natDegree = 1 + 2 * Q.natDegree := by
      rw [natDegree_mul X_ne_zero hQ2ne, natDegree_X, natDegree_pow]
    have hdeg_P2 : (P ^ 2).natDegree = 2 * P.natDegree := natDegree_pow P 2
    have hdeg_LHS : (X * Q ^ 2 + C u * X).natDegree = 1 + 2 * Q.natDegree := by
      have hlt : (C u * X).natDegree < (X * Q ^ 2).natDegree := by
        have hle : (C u * X).natDegree ≤ 1 := by
          calc (C u * X).natDegree ≤ (C u).natDegree + X.natDegree := natDegree_mul_le
            _ = 1 := by simp
        omega
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdeg_XQ2]
    have hne_sum : P ^ 2 + X * Q ^ 2 ≠ 0 := by
      intro hzero
      have heq : P ^ 2 = X * Q ^ 2 := by linear_combination hzero + (X * Q ^ 2) * htwo
      have hdegeq := congr_arg natDegree heq
      rw [hdeg_P2, hdeg_XQ2] at hdegeq
      omega
    have hdeg_sum : 1 + 2 * Q.natDegree ≤ (P ^ 2 + X * Q ^ 2).natDegree := by
      by_cases hcmp : (P ^ 2).natDegree < (X * Q ^ 2).natDegree
      · rw [natDegree_add_eq_right_of_natDegree_lt hcmp, hdeg_XQ2]
      · have hgt : (X * Q ^ 2).natDegree < (P ^ 2).natDegree := by
          rw [hdeg_P2, hdeg_XQ2] at hcmp ⊢
          omega
        rw [natDegree_add_eq_left_of_natDegree_lt hgt]
        omega
    have hdeg_RHS : (P ^ 2 + X * Q ^ 2).natDegree + R.natDegree = 1 + 2 * Q.natDegree := by
      rw [← natDegree_mul hne_sum hRne, ← h2, hdeg_LHS]
    have hRdeg0 : R.natDegree = 0 := by omega
    have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hRdeg0
    have hPQdeg0 : (P * Q).natDegree = 0 := by
      rw [hPQ, hRC]
      rw [show C (R.coeff 0) ^ 2 + C (R.coeff 0) = C (R.coeff 0 ^ 2 + R.coeff 0) from by simp]
      exact natDegree_C _
    have hPQdeg_ge : 1 ≤ (P * Q).natDegree := by
      rw [natDegree_mul hPne hQne]
      omega
    omega
  have hH_zero : H = 0 := by rw [← hR2, hR_zero, zero_pow (by decide)]
  have hLHS_zero : X * (Q ^ 2 + C u) = 0 := by
    have h2' : X * Q ^ 2 + C u * X = 0 := by rw [h2, hR_zero, mul_zero]
    linear_combination h2'
  have hQu_zero : Q ^ 2 + C u = 0 :=
    (mul_eq_zero.mp hLHS_zero).resolve_left X_ne_zero
  have hu_zero : u = 0 := by
    have hev := congr_arg (eval 0) hQu_zero
    simpa [hQ0] using hev
  have hQ_zero : Q = 0 := by
    have hQ2z : Q ^ 2 = 0 := by simpa [hu_zero] using hQu_zero
    exact pow_eq_zero hQ2z
  exact ⟨hH_zero, hQ_zero, hu_zero⟩

end Height4Wave3Exp6
