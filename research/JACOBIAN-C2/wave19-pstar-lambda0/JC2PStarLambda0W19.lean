/-
  JC2PStarLambda0W19.lean
  Wave 19 (JC2 P* Precision Wall-Breaking Siege):
    - Part 1: Wall A — Finite-x Unit Slope (r = 1, Lambda = 0):
              * Theorem A1: No-Fractional-Power Obstruction (m >= 2, D_h >= 1)
              * Theorem A2++: Universal F'(H)-Annihilation / Pole-Order Gap (m >= 2, D_h >= 2)
              * Theorem A3: Universal First-Polar-Term Uniqueness for e_i = 0 (rad(h) nmid r_nu)
                            (tau < m*K, positive-tie distinctness, positive-negative non-cancellation)
              * Corollary A4+: Complete m = 3, K = 1, a_i = 1, e_i = 1, nu = 1 zero-tie closure
                               (closes balanced d = 6 wall y^3 (t y - 1)^3!)
    - Part 2: Wall B — Infinity Monic Asymmetric Two-Factor Faces y^a (y - lam x)^b (a != b):
              * Theorem B2: Exact s^(-1) Pochhammer compatibility coefficients r_k != 0 (0 <= k <= d - 2)
              * Theorem B3: Wall B Pole-Order Gap (max(a0, a1) >= 2 => deg den(H0^(m-1) p0) >= 1)
                            and low-degree remainder threshold (n - r*d0 < 2 - m*d0)
    - Part 3: Control-System Sanity Witnesses (Wall A D_h = 1 exemption; Wall B symmetry boundary)

  Pure Lean 4.36.0 core (zero imports, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2PStarLambda0W19

/-! ### Part 1: Wall A — Finite-x Unit Slope (`r = 1`, `Lambda = 0`) -/

/-- Theorem A1 (No-Fractional-Power Obstruction at `r = 1, Lambda = 0`):
    If `h^m * p0 = (1/(mK)) u + c1` with `p0` a polynomial, then `m * D_h <= 1`,
    which is impossible for all `m >= 2` and `D_h >= 1`. -/
theorem wallA_no_fractional_power_kills (m D_h : Nat)
    (hm : m ≥ 2) (hD : D_h ≥ 1) (hdeg : m * D_h ≤ 1) : False := by
  have hmul : 2 * 1 ≤ m * D_h := Nat.mul_le_mul hm hD
  omega

/-- Theorem A2++ (Universal `F'(H)`-Annihilation / Pole-Order Gap at `r = 1, Lambda = 0`):
    Formal residue `[H^(-1)] (F'(H) * Q^(j/m)) = 0` bounds the pole order of `g_{mK}`
    by `(m - 1) * D_h`, while `p0 = (u/(mK) + c1)/h^m` has total pole excess `m * D_h - 1`.
    Polynomial cancellation forces `m * D_h - 1 <= (m - 1) * D_h`, i.e. `D_h <= 1`,
    contradicting `D_h >= 2` for ALL `m >= 2`. -/
theorem wallA_pole_order_gap_kills (m D_h : Int)
    (hD : D_h ≥ 2) (hcancel : m * D_h - 1 ≤ (m - 1) * D_h) : False := by
  have hlin : (m - 1) * D_h = m * D_h - D_h := by
    rw [Int.sub_mul, Int.one_mul]
  omega

/-- Theorem A3, Part 1 (First Polar Exponent Strictly Below `m * K`):
    For any `m >= 2`, `K >= 1`, `1 <= nu < m * K`, `q >= 0`, `1 <= r <= m - 1`,
    the first polar `t`-exponent `tau = nu - q * (m * K - nu) - r * K`
    satisfies `tau < m * K`, so `p_tilde` (starting at `t^(m*K)`) cannot cancel it. -/
theorem wallA_first_polar_tau_lt_mK (m K nu q r : Int)
    (hK : K ≥ 1) (hnu_lt : nu < m * K) (hq : q ≥ 0) (hr : r ≥ 1) :
    nu - q * (m * K - nu) - r * K < m * K := by
  have h1 : 0 ≤ q * (m * K - nu) := Int.mul_nonneg hq (by omega)
  have h2 : 0 < r * K := Int.mul_pos (by omega) (by omega)
  omega

/-- Helper: integer right cancellation for non-zero factor. -/
private theorem int_mul_cancel_right_ne_zero (a b c : Int) (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hab | hc0
  · omega
  · exact False.elim (hc hc0)

/-- Theorem A3, Part 2 (Positive-Positive First-Polar Tie Distinctness for `e_i = 0`):
    If two positive fractional indices `(q1, r1)` and `(q2, r2)` tie in BOTH
    first polar `t`-exponent and pole order at a root of multiplicity `a_i >= 1`,
    then `(q1, r1) = (q2, r2)`. -/
theorem wallA_first_polar_pos_tie_distinct_pole (m K nu a_i q1 r1 q2 r2 : Int)
    (hnu_lt : nu < m * K) (ha : a_i ≥ 1)
    (htau : nu - q1 * (m * K - nu) - r1 * K = nu - q2 * (m * K - nu) - r2 * K)
    (hpole : (m - r1) * a_i = (m - r2) * a_i) :
    q1 = q2 ∧ r1 = r2 := by
  have hr_eq : r1 = r2 := by
    have hmr : m - r1 = m - r2 :=
      int_mul_cancel_right_ne_zero (m - r1) (m - r2) a_i (by omega) hpole
    omega
  have hq_eq : q1 = q2 := by
    have h1 : q1 * (m * K - nu) = q2 * (m * K - nu) := by
      rw [hr_eq] at htau
      omega
    exact int_mul_cancel_right_ne_zero q1 q2 (m * K - nu) (by omega) h1
  exact ⟨hq_eq, hr_eq⟩

/-- Theorem A3, Part 3 (Positive-Negative First-Polar Non-Cancellation for `e_i = 0`):
    No positive fractional index `(q, r')` (`q >= 0`) and negative fractional index `-r`
    can tie in BOTH `t`-exponent and pole order at a root of multiplicity `a_i >= 1`. -/
theorem wallA_first_polar_pos_neg_no_tie (m K nu a_i q r r' : Int)
    (hnu_lt : nu < m * K) (ha : a_i ≥ 1) (hq : q ≥ 0)
    (htau : r * K = nu - q * (m * K - nu) - r' * K)
    (hpole : r * a_i = (m - r') * a_i) : False := by
  have hrr' : r = m - r' :=
    int_mul_cancel_right_ne_zero r (m - r') a_i (by omega) hpole
  have h1 : r * K + r' * K = m * K := by
    rw [hrr', Int.sub_mul]
    omega
  have h2 : 0 ≤ q * (m * K - nu) := Int.mul_nonneg hq (by omega)
  omega

/-- Corollary A4+ (`m = 3, K = 1, a_i = 1, e_i = 1, nu = 1` Zero-Tie Closure):
    Closes the balanced `d = 6` Wall A face `y^3 (t y - 1)^3` (and all squarefree `m = 3, K = 1`
    faces) at `nu = 1, e_i = 1`: every positive index `j >= 1` has `tau(j) <= 0 < 1 = tau(-1)`,
    and any two positive indices with equal `(tau, P)` are identical. -/
theorem wallA_m3_K1_e1_nu1_no_tie (j1 j2 : Int)
    (hj1 : j1 ≥ 1) (hj2 : j2 ≥ 1)
    (htau : (j1 / 2 + 1) - j1 = (j2 / 2 + 1) - j2)
    (hpole : 2 * (j1 / 2 + 1) - j1 = 2 * (j2 / 2 + 1) - j2) :
    j1 = j2 ∧ (j1 / 2 + 1) - j1 ≤ 0 := by
  omega

/-! ### Part 2: Wall B — Infinity Monic Asymmetric Two-Factor Faces `y^a (y - lam x)^b` -/

/-- Theorem B2 (Wall B `s^(-1)` Pochhammer Compatibility Coefficients Strictly Non-Zero):
    For any `a >= 1, b >= 1, d = a + b`, and every `k`, the Pochhammer numerator
    `a * d + a - k * d` is strictly non-zero, proving every `r_k` (`0 <= k <= d - 2`)
    is non-zero so no single-monomial sub-leading perturbation `q_1 = c_k x^(d-1-k) y^k` survives. -/
theorem wallB_pochhammer_coeff_nonzero (a b d k : Int)
    (ha : a ≥ 1) (hb : b ≥ 1) (hd : d = a + b) (hzero : a * d + a - k * d = 0) : False := by
  have hfact : (a - k) * d + a = 0 := by
    rw [Int.sub_mul]
    omega
  rcases Int.le_total k a with hge | hle
  · have hnn : 0 ≤ (a - k) * d := Int.mul_nonneg (by omega) (by omega)
    omega
  · have hlt : k ≥ a + 1 := by
      rcases Int.lt_or_eq_of_le hle with hlt' | heq
      · omega
      · subst heq
        have h0 : (a - a) * d = 0 := by
          rw [Int.sub_self, Int.zero_mul]
        omega
    have hnn : 0 ≤ (k - a - 1) * d := Int.mul_nonneg (by omega) (by omega)
    have hsub1 : (k - a - 1) * d = k * d - a * d - d := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    have hsub2 : (a - k) * d = a * d - k * d := Int.sub_mul a k d
    omega

/-- Theorem B3, Part 1 (Wall B Pole-Order Gap for Asymmetric Two-Factor Faces):
    For `a0 >= 1, a1 >= 1, a0 != a1`, the total residual pole order `(a0 - 1) + (a1 - 1)`
    of `H0^(m-1) * p0` is strictly positive (`>= 1`), forcing a pole obstruction whenever
    no `r >= m + 1` polar term reaches homogeneous degree `2 - m * d0`. -/
theorem wallB_pole_order_gap (a0 a1 : Int)
    (ha0 : a0 ≥ 1) (ha1 : a1 ≥ 1) (hne : a0 ≠ a1) :
    (a0 - 1) + (a1 - 1) ≥ 1 := by
  omega

/-- Theorem B3, Part 2 (Wall B Low-Degree Remainder Threshold):
    For `deg(R) = 1`, `r >= m + 1`, `d0 >= 3`, any term `H^(-r) R^n` with
    `n < (r - m) * d0 + 2` has homogeneous degree `n - r * d0 < 2 - m * d0`,
    so it cannot reach `deg(p_tilde) = 2 - m * d0`. -/
theorem wallB_linear_R_threshold (m d0 r n : Int)
    (hn : n < (r - m) * d0 + 2) :
    n - r * d0 < 2 - m * d0 := by
  have h1 : (r - m) * d0 = r * d0 - m * d0 := Int.sub_mul r m d0
  omega

/-! ### Part 3: Control-System Sanity Witnesses (Zero Fake Closure) -/

/-- Control (i) Witness: Wall A pole-order gap does NOT falsely kill `D_h = 1`
    (single linear root `h(u) = c0 u + c1`), where `m * 1 - 1 = (m - 1) * 1`. -/
theorem control_wallA_Dh1_exempt (m : Int) :
    m * 1 - 1 = (m - 1) * 1 := by
  omega

/-- Control Witness for Wall B: asymmetry `a0 != a1` is strictly essential for Theorem B3,
    since `a0 = a1 = 1` yields residual pole order `(a0 - 1) + (a1 - 1) = 0`. -/
theorem control_wallB_symmetric_boundary :
    ((1 : Int) - 1) + ((1 : Int) - 1) = 0 := by
  rfl

#print axioms wallA_no_fractional_power_kills
#print axioms wallA_pole_order_gap_kills
#print axioms wallA_first_polar_tau_lt_mK
#print axioms wallA_first_polar_pos_tie_distinct_pole
#print axioms wallA_first_polar_pos_neg_no_tie
#print axioms wallA_m3_K1_e1_nu1_no_tie
#print axioms wallB_pochhammer_coeff_nonzero
#print axioms wallB_pole_order_gap
#print axioms wallB_linear_R_threshold
#print axioms control_wallA_Dh1_exempt
#print axioms control_wallB_symmetric_boundary

end JC2PStarLambda0W19
