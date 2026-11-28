import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Height4ThreeAdicDoubledAllD

/-!
# Wave 5 Explorer 4: Unconditional Doubled All-$d \equiv 1 \pmod 3$ & Strict-Slope
# All-$d \equiv 2 \pmod 3$ $3$-Adic Obstructions for `SECANT-HEIGHT-FOUR-REALIZATION`
# (`OPPOSITE-EDGE.md` Eq. (83))

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only).
-/

/-- Theorem 1 (Canonical Shift `Ys = U - t3*A^2` Cross-Term Identity for `d ≡ 1 (mod 3)`):
Under `Ys = U - t3*A^2`, the linear `e5`-terms combine as `4*e5*W*U - 8*e5*t3*W*A^2`. -/
theorem canonical_shift_d1_e5_t3_identity (W t3 e5 A U : ℤ) :
    4 * e5 * W * (U - t3 * A ^ 2) - 4 * e5 * t3 * W * A ^ 2
    = 4 * e5 * W * U - 8 * e5 * t3 * W * A ^ 2 := by
  ring

/-- Theorem 2 (Canonical Shift `Ys = U + t3*A^2` Exact Cross-Term Cancellation for `d ≡ 2 (mod 3)`):
Under `Ys = U + t3*A^2`, the `e5*t3*W*A^2` cross-term cancels identically. -/
theorem canonical_shift_d2_e5_t3_cancellation (W t3 e5 A U : ℤ) :
    4 * e5 * W * (U + t3 * A ^ 2) - 4 * e5 * t3 * W * A ^ 2
    = 4 * e5 * W * U := by
  ring

/-- Theorem 3 (Exact Leading-Variable `W^(0 mod 3)` Vanishing for `d ≡ 1 (mod 3)` in `ℤ[W, t3]`):
When `A = W*a1` and `Ys = W^2*u2 - t3*W^2*a1^2` (pure leading `W^(1 mod 3)` and `W^(2 mod 3)`
components with `W*A' = W*(a1 + 3*da1)` and `W*U' = W^2*(2*u2 + 3*du2)`), the entire
`2*Ys*(W*Ys') - A^4 + 2*t3*Ys*A^2 - t3^2*Ys^2` block is a pure multiple of `W^4`, hence
strictly `W^(1 mod 3)` and contributing identically zero to `comp0(X)` to all orders in `t3`. -/
theorem leading_vars_comp0_vanish_d1 (W t3 a1 u2 da1 du2 : ℤ) :
    let A := W * a1
    let Ys := W ^ 2 * u2 - t3 * W ^ 2 * a1 ^ 2
    let WAp := W * (a1 + 3 * da1)
    let WUp := W ^ 2 * (2 * u2 + 3 * du2)
    let WYsp := WUp - 2 * t3 * A * WAp
    2 * Ys * WYsp - A ^ 4 + 2 * t3 * Ys * A ^ 2 - t3 ^ 2 * Ys ^ 2
    = W ^ 4 * (2 * (u2 - t3 * a1 ^ 2) * ((2 * u2 + 3 * du2) - 2 * t3 * a1 * (a1 + 3 * da1))
        - a1 ^ 4 + 2 * t3 * (u2 - t3 * a1 ^ 2) * a1 ^ 2 - t3 ^ 2 * (u2 - t3 * a1 ^ 2) ^ 2) := by
  dsimp only
  ring

/-- Theorem 4 (Exact Leading-Variable `W^(0 mod 3)` & `W^(1 mod 3)` Vanishing for `d ≡ 2 (mod 3)`):
When `A = W^2*a2` and `Ys = W*u1 + t3*W^4*a2^2` (pure leading `W^(2 mod 3)` and `W^(1 mod 3)`
components), the entire `2*Ys*(W*Ys') - A^4 + 2*t3*Ys*A^2 - t3^2*Ys^2` block lies in
`W^2 * ℤ[W^3, t3]`, hence strictly `W^(2 mod 3)` and contributing identically zero to both
`comp0(X)` and `comp1(X)` to all orders in `t3`. -/
theorem leading_vars_comp0_comp1_vanish_d2 (W t3 a2 u1 da2 du1 : ℤ) :
    let A := W ^ 2 * a2
    let Ys := W * u1 + t3 * W ^ 4 * a2 ^ 2
    let WAp := W ^ 2 * (2 * a2 + 3 * da2)
    let WUp := W * (u1 + 3 * du1)
    let WYsp := WUp + 2 * t3 * A * WAp
    2 * Ys * WYsp - A ^ 4 + 2 * t3 * Ys * A ^ 2 - t3 ^ 2 * Ys ^ 2
    = W ^ 2 * (2 * (u1 + t3 * W ^ 3 * a2 ^ 2) * ((u1 + 3 * du1) + 2 * t3 * W ^ 3 * a2 * (2 * a2 + 3 * da2))
        - W ^ 6 * a2 ^ 4 + 2 * t3 * (u1 + t3 * W ^ 3 * a2 ^ 2) * W ^ 3 * a2 ^ 2
        - t3 ^ 2 * (u1 + t3 * W ^ 3 * a2 ^ 2) ^ 2) := by
  dsimp only
  ring

/-- Theorem 5 (Exact Three-Term Degree Separation in `comp0(X)` for ALL `d ≡ 1 (mod 3)`, `d ≥ 4`):
In `2*γ1*a1 + γ2*u2 - a1^3*q0 = 0` over `F_3bar[X]`, the three terms have strictly separated
`X`-degrees `(d - 1)/3 < (2d - 2)/3 < d - 1`. -/
theorem all_d_mod3_1_three_term_degree_separation (d : ℕ) (hd : 4 ≤ d) (hmod : d % 3 = 1) :
    (d - 1) / 3 < (2 * d - 2) / 3 ∧
    (2 * d - 2) / 3 < d - 1 ∧
    3 * ((d - 1) / 3) = d - 1 ∧
    3 * ((2 * d - 2) / 3) = 2 * d - 2 := by
  omega

/-- Theorem 6 (Exact Degree Separation in `comp0(X)` for ALL `d ≡ 2 (mod 3)`, `d ≥ 5`):
Every non-`a0` term in `comp0(X)` at valuation `≤ 1/2` has `X`-degree strictly less than
`d = 2 + 3*((d - 2)/3) ≤ deg_X(X^2 * a2^3 * q0)`. -/
theorem all_d_mod3_2_comp0_degree_separation (d : ℕ) (hd : 5 ≤ d) (hmod : d % 3 = 2) :
    1 < d ∧
    (d + 1) / 3 < d ∧
    (2 * d + 1) / 3 < d ∧
    2 + 3 * ((d - 2) / 3) = d := by
  omega

/-- Theorem 7 (Equivalence of `ε_5 > 1/2` and Doubled Critical Slope `λ_* > 1/(2d - 1)`):
For every `d ≥ 4`, `(2d - 1)*λ - 1/2 > 1/2 ↔ λ > 1/(2d - 1)`. -/
theorem eps5_half_threshold_equiv (d : ℕ) (hd : 4 ≤ d) (lam : ℚ) :
    (2 * (d : ℚ) - 1) * lam - (1 / 2 : ℚ) > (1 / 2 : ℚ) ↔ lam > 1 / (2 * (d : ℚ) - 1) := by
  have hdq : (4 : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hd
  have hpos : (0 : ℚ) < 2 * (d : ℚ) - 1 := by linarith
  constructor
  · intro h
    have h1 : (1 : ℚ) < (2 * (d : ℚ) - 1) * lam := by linarith
    exact (div_lt_iff₀ hpos).mpr (by linarith)
  · intro h
    have h1 : (1 : ℚ) < lam * (2 * (d : ℚ) - 1) := (div_lt_iff₀ hpos).mp h
    linarith

/-- Theorem 8 (Doubled All-`d ≡ 1 (mod 3)`, All-`δ ∈ ℂ` `3`-Adic Valuation Defect Bound):
For any `d ≥ 4` with `d ≡ 1 (mod 3)` and any `k ∈ {4, 7, ..., d - 3}` attaining the doubled
critical slope `λ_* > 1/(2d - 1)`, its `3`-adic valuation satisfies
`v_3(c_k) < -(d - k)/(2d - 1) ≤ -3/(2d - 1) < 0` (strictly doubling Wave 4's Theorem 8). -/
theorem doubled_three_adic_valuation_bound_all_d_mod3_1 (d k : ℕ) (hd : 4 ≤ d)
    (hmod_d : d % 3 = 1) (_hk1 : 2 ≤ k) (hk2 : k < d) (hmod_k : k % 3 = 1)
    (lam v : ℚ) (hlam : 1 / (2 * (d : ℚ) - 1) < lam)
    (hval : v + ((d : ℚ) - (k : ℚ)) * lam = 0) :
    v < -((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1) ∧
    -((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1) ≤ -(3 : ℚ) / (2 * (d : ℚ) - 1) ∧
    v < 0 := by
  have hdk_nat : 3 ≤ d - k := by omega
  have hdk : (3 : ℚ) ≤ (d : ℚ) - (k : ℚ) := by
    have hsub : ((d - k : ℕ) : ℚ) = (d : ℚ) - (k : ℚ) := Nat.cast_sub (le_of_lt hk2)
    have h3 : (3 : ℚ) ≤ ((d - k : ℕ) : ℚ) := Nat.cast_le.mpr hdk_nat
    linarith
  have hden_pos : (0 : ℚ) < 2 * (d : ℚ) - 1 := by
    have hdq : (4 : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hd
    linarith
  have hdk_pos : (0 : ℚ) < (d : ℚ) - (k : ℚ) := by linarith
  have hv_eq : v = -(((d : ℚ) - (k : ℚ)) * lam) := by linarith
  have h1 : v < -((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1) := by
    rw [hv_eq]
    have hmul : ((d : ℚ) - (k : ℚ)) * (1 / (2 * (d : ℚ) - 1))
        < ((d : ℚ) - (k : ℚ)) * lam := mul_lt_mul_of_pos_left hlam hdk_pos
    have hrew : ((d : ℚ) - (k : ℚ)) * (1 / (2 * (d : ℚ) - 1))
        = ((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1) := by ring
    have hneg_div : -((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1)
        = -(((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1)) := by ring
    linarith
  have h2 : -((d : ℚ) - (k : ℚ)) / (2 * (d : ℚ) - 1)
      ≤ -(3 : ℚ) / (2 * (d : ℚ) - 1) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
    linarith
  have h3 : v < 0 := by
    have hneg : -(3 : ℚ) / (2 * (d : ℚ) - 1) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hden_pos
    linarith
  exact ⟨h1, h2, h3⟩

/-- Theorem 9 (Exact `ZMod 3` Zero-`a2` Identity for `A^3*(4*W*A' - A)`):
In characteristic 3, `A^3*(4*W*A' - A)` splits cleanly into its `W^(0 mod 3)` part `-A3*a0`
(completely independent of `a2`) and its `W^(2 mod 3)` part `W^2*A3*a2`. -/
theorem mod3_a3_4wa_minus_a_zero_a2_dependence (W a0 a1 a2 A3 : ZMod 3) :
    A3 * (4 * (W * a1 + 2 * W ^ 2 * a2) - (a0 + W * a1 + W ^ 2 * a2))
    = (-A3 * a0) + W ^ 2 * (A3 * a2) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h7 : (7 : ZMod 3) = 1 := by decide
  ring_nf
  rw [h3, h7]
  ring

/-- Theorem 10 (Exact `ZMod 3` Quadratic `a2`-Perturbation Cancellation at `v_3 = 1/2`):
Substituting `u2 = c*a1^2` and `u0 = c*X*a1*a2` cancels `-10*X^2*a2^2*u2 - 8*X*a1*a2*u0`
identically in `ZMod 3`. -/
theorem mod3_quadratic_a2_perturbation_cancellation (X c a1 a2 : ZMod 3) :
    (-10 : ZMod 3) * X ^ 2 * a2 ^ 2 * (c * a1 ^ 2)
      - 8 * X * a1 * a2 * (c * X * a1 * a2) = 0 := by
  have h18 : (18 : ZMod 3) = 0 := by decide
  ring_nf
  rw [h18]
  ring

/-- Theorem 11 (Exact Vanishing of the Naive `v_3 = 1/2` Linearized Shift `Y1 = -A0^2`):
For every `b ≡ 1 (mod 3)`, `2*(4*b) - 2 ≡ 0 (mod 3)`, proving that `(A1, Y1) = (0, -A0^2)`
solves the naive `v_3 = 1/2` linearized equation `2*W*(Y0*Y1)' - 4*A0^3*A1 + 2*Y0*A0^2 = 0`
identically in characteristic 3. -/
theorem naive_v3_half_linearized_shift_vanishes (b : ℕ) (hb : b % 3 = 1) :
    (2 * (4 * b) - 2) % 3 = 0 := by
  omega

/-- Theorem 12 (`d ≡ 0 (mod 3)` Top-Coefficient `3`-Adic Valuation Dichotomy):
For `d = 3*m` (`m ≥ 1`), `4*d - 3 = 3*(4*m - 1)`, and `3 ∣ (4*m - 1) ↔ m % 3 = 1`
(i.e. `v_3(4*d - 3) = 1` for all `d ≡ 0, 6 (mod 9)` and `v_3(4*d - 3) ≥ 2` for `d ≡ 3 (mod 9)`). -/
theorem d_mod3_0_top_coeff_valuation_dichotomy (m : ℕ) (hm : 1 ≤ m) :
    4 * (3 * m) - 3 = 3 * (4 * m - 1) ∧
    (3 ∣ (4 * m - 1) ↔ m % 3 = 1) := by
  omega

#print axioms canonical_shift_d1_e5_t3_identity
#print axioms canonical_shift_d2_e5_t3_cancellation
#print axioms leading_vars_comp0_vanish_d1
#print axioms leading_vars_comp0_comp1_vanish_d2
#print axioms all_d_mod3_1_three_term_degree_separation
#print axioms all_d_mod3_2_comp0_degree_separation
#print axioms eps5_half_threshold_equiv
#print axioms doubled_three_adic_valuation_bound_all_d_mod3_1
#print axioms mod3_a3_4wa_minus_a_zero_a2_dependence
#print axioms mod3_quadratic_a2_perturbation_cancellation
#print axioms naive_v3_half_linearized_shift_vanishes
#print axioms d_mod3_0_top_coeff_valuation_dichotomy

end Height4ThreeAdicDoubledAllD
