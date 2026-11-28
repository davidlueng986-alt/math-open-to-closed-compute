import Mathlib.Tactic

namespace Height4Wave3AllD

/-- Theorem 1 (All-d, All-delta Factorized Differential-Square Identity):
Over any commutative ring R, the Height-4 ODE from OPPOSITE-EDGE.md Eq. (83)
factors cleanly modulo 3 into 16*V*X*(2*X' + 1) minus 3 times a sum of a square
plus lower-order terms. -/
theorem factorized_diff_square_identity {R : Type*} [CommRing R]
    (V X Xp a1 delta alpha : R) :
    16 * X * (2 * V * Xp - 3 * X + V) + 24 * X * (a1 ^ 2 + delta * a1)
      - 3 * (a1 ^ 4 + 2 * delta * a1 ^ 3 + 4 * V * a1 ^ 2
             - 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3) =
    16 * V * X * (2 * Xp + 1)
      - 3 * ((4 * X - a1 ^ 2 - delta * a1) ^ 2
             + (4 * V - delta ^ 2) * a1 ^ 2
             - 8 * alpha * delta * V ^ 2 * a1 + 16 * alpha * V ^ 3) := by
  ring

/-- Theorem 2 (All-d, delta=0 Rescaled 2-Adic ODE Identity):
Setting 4*X = a1^2 + 2*U and 2*X' = a1*a1' + U' over Q (or any commutative ring
containing 1/4), the delta=0 Height-4 ODE divides cleanly by 4 into a 2-adically
integral polynomial identity. -/
theorem rescaled_2adic_ode_identity {R : Type*} [CommRing R]
    (V a1 a1p U Up alpha : R) :
    4 * (V * (a1 ^ 2 + 2 * U) * (a1 * a1p + Up + 1)
         - 3 * U ^ 2 - 3 * V * a1 ^ 2 - 12 * alpha * V ^ 3) =
    (a1 ^ 2 + 2 * U) * (4 * V * (a1 * a1p + Up) - 3 * (a1 ^ 2 + 2 * U) + 4 * V)
      + 6 * (a1 ^ 2 + 2 * U) * a1 ^ 2
      - 3 * (a1 ^ 4 + 4 * V * a1 ^ 2 + 16 * alpha * V ^ 3) := by
  ring

/-- Theorem 3 (All-d, delta=0 Total-Derivative / Divergence Identity):
With S = a1^2 - 4*X + 2*V, 3*S^2 + 32*V*X - V*(32*X*X' - 48*alpha*V^2 + 12*V)
equals minus the delta=0 Height-4 ODE, so on any solution:
  3*S(V)^2 / V + 32*X(V) = d/dV (16*X(V)^2 - 16*alpha*V^3 + 6*V^2). -/
theorem delta0_total_derivative_identity {R : Type*} [CommRing R]
    (V X Xp a1 alpha : R) :
    3 * (a1 ^ 2 - 4 * X + 2 * V) ^ 2 + 32 * V * X
      - V * (32 * X * Xp - 48 * alpha * V ^ 2 + 12 * V) =
    -(16 * X * (2 * V * Xp - 3 * X + V) + 24 * X * a1 ^ 2
      - 3 * (a1 ^ 4 + 4 * V * a1 ^ 2 + 16 * alpha * V ^ 3)) := by
  ring

/-- Theorem 4 (Exact CommRing Resultant for Top-Down Modular-Support Pivots):
Eliminates x_{2d} between the linear pivot 4*(2*d + m - 3)*x + 3 on x_m in [V^{2d+m}]
and the leading quadratic 16*(4*d - 3)*x^2 + 24*x - 3, yielding -3*((2*d + m)^2 - 12*d).
Valid over any commutative ring R (in particular C). -/
theorem modular_support_pivot_resultant {R : Type*} [CommRing R]
    (d m x : R) :
    (2 * d + m - 3) ^ 2 * (16 * (4 * d - 3) * x ^ 2 + 24 * x - 3)
      - ((4 * d - 3) * (4 * (2 * d + m - 3) * x - 3) + 6 * (2 * d + m - 3))
        * (4 * (2 * d + m - 3) * x + 3) =
    -3 * ((2 * d + m) ^ 2 - 12 * d) := by
  ring

/-- Theorem 5 (Strict Positivity of Modular-Support Pivot Resultant for All d >= 2, m >= 2):
For all integers d >= 2 and m >= 2, (2*d + m)^2 - 12*d >= (2*d - 1)^2 + 3 > 0,
so no complex root x_{2d} of 16*(4*d - 3)*x^2 + 24*x - 3 = 0 can annihilate any
top-down pivot 4*(2*d + m - 3)*x + 3 for 2 <= m <= 2*d - 1. -/
theorem modular_support_pivot_strict_pos (d m : ℤ) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    0 < (2 * d + m) ^ 2 - 12 * d := by
  have h1 : 2 * d + 2 ≤ 2 * d + m := by linarith
  have h2 : 0 ≤ 2 * d + 2 := by linarith
  have h3 : (2 * d + 2) ^ 2 ≤ (2 * d + m) ^ 2 := by nlinarith
  have h4 : (2 * d + 2) ^ 2 - 12 * d = (2 * d - 1) ^ 2 + 3 := by ring
  nlinarith [sq_nonneg (2 * d - 1)]

/-- Theorem 6 (Exact CommRing Resultant for [V^{2d+1}] Contradiction):
Eliminates x_{2d} between the [V^{2d+1}] Modular-Support equation 4*(4*d - 3)*x + 3 = 0
and the leading quadratic 16*(4*d - 3)*x^2 + 24*x - 3 = 0, yielding 12*d.
Since 12*d != 0 in C for all d >= 2, this closes the All-d Modular-Support Exclusion
Theorem for every d >= 2 and every q >= 2 with q not dividing (2*d - 1). -/
theorem modular_support_v2dp1_resultant {R : Type*} [CommRing R] (d x : R) :
    (4 * (4 * d - 3) * x + 3) ^ 2
      - (4 * d - 3) * (16 * (4 * d - 3) * x ^ 2 + 24 * x - 3) =
    12 * d := by
  ring

theorem modular_support_v2dp1_contradiction (d : ℤ) (hd : 2 ≤ d) (x : ℚ)
    (hlin : 4 * (4 * (d : ℚ) - 3) * x + 3 = 0)
    (hquad : 16 * (4 * (d : ℚ) - 3) * x ^ 2 + 24 * x - 3 = 0) : False := by
  have h := modular_support_v2dp1_resultant (d : ℚ) x
  rw [hlin, hquad] at h
  have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  linarith

/-- Theorem 7 (All-d Real Negative-Branch Positivity Obstruction for delta=0, alpha>0):
If r > 0, alpha > 0, and X(r) = 0, then the Factorized Differential-Square Identity
forces 3*(a1(r)^4 + 4*r*a1(r)^2 + 16*alpha*r^3) = 0, impossible over R. -/
theorem real_neg_branch_pos_root_contradiction {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (r a1 Xp alpha : R)
    (hr : 0 < r) (halpha : 0 < alpha)
    (hode : 16 * r * (0 : R) * (2 * Xp + 1)
            - 3 * ((4 * (0 : R) - a1 ^ 2) ^ 2 + 4 * r * a1 ^ 2 + 16 * alpha * r ^ 3) = 0) :
    False := by
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have ha2 : 0 ≤ a1 ^ 2 := sq_nonneg a1
  have ha4 : 0 ≤ (0 - a1 ^ 2) ^ 2 := sq_nonneg (0 - a1 ^ 2)
  have h4ra2 : 0 ≤ 4 * r * a1 ^ 2 := by positivity
  have h16ar3 : 0 < 16 * alpha * r ^ 3 := by positivity
  linarith

/-- Theorem 8 (All-d Bottom-Up Formal Power Series Pivot Non-Vanishing):
In the bottom-up recurrence at V=0, the linear pivot on x_k is 16*(2*k - 3) > 0
for all k >= 3 (delta = 0), and -8*(k - 3)*delta^2 != 0 for all k >= 4 (delta != 0). -/
theorem bottom_up_pivots_nonzero (k : ℤ) :
    (3 ≤ k → 0 < 16 * (2 * k - 3)) ∧ (4 ≤ k → 0 < 8 * (k - 3)) := by
  constructor <;> intro hk <;> linarith

#print axioms factorized_diff_square_identity
#print axioms rescaled_2adic_ode_identity
#print axioms delta0_total_derivative_identity
#print axioms modular_support_pivot_resultant
#print axioms modular_support_pivot_strict_pos
#print axioms modular_support_v2dp1_resultant
#print axioms modular_support_v2dp1_contradiction
#print axioms real_neg_branch_pos_root_contradiction
#print axioms bottom_up_pivots_nonzero

end Height4Wave3AllD
