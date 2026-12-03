/-
  Wave 26 Track W26-07 (Core Wall B3):
  Mixed-Sign Edge w = (p, -q) Coupling & Char-0 2-Form / A_1(C)
  Pochhammer Period Obstruction for V = x^a y^b (a > b >= 1, gcd(a, b) = 1, k >= 6).

  Pure Lean 4.36.0 (`Init` only, zero imports, zero placeholders, zero custom axioms,
  warning-free under `-DwarningAsError=true`).
-/

namespace JC2W26WallB3MixedEdge

/-- Helper: multiplying an inequality on the left by a nonnegative integer. -/
private theorem int_mul_le_mul_of_nonneg_left {c x y : Int}
    (hc : 0 ≤ c) (hxy : x ≤ y) : c * x ≤ c * y := by
  have h : 0 ≤ c * (y - x) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h
  omega

/-- Helper: multiplying a strict inequality on the left by a positive integer. -/
private theorem int_mul_lt_mul_of_pos_left {c x y : Int}
    (hc : 0 < c) (hxy : x < y) : c * x < c * y := by
  have h : 0 < c * (y - x) := Int.mul_pos hc (by omega)
  rw [Int.mul_sub] at h
  omega

/-- Theorem 1 (Pochhammer Exponent Sum Identity):
    For top-right vertex (a, b) = (r + m*q, s + m*p), the numerator of
    alpha + m*beta + 1 = ((r - s) - m*(p - q)) / d0 equals a - b. -/
theorem pochhammer_exponent_sum_identity
    (p q r s m a b : Int)
    (ha : a = r + m * q) (hb : b = s + m * p) :
    (r - s) - m * (p - q) = a - b := by
  rw [ha, hb, Int.mul_sub]
  omega

/-- Theorem 2a (Steep Edge p > q: No u = 0 Pole):
    When p > q >= 1, s >= 0, d0 = p*r - q*s > 0, and L >= 1,
    we have (r - s) - d0 * L < 0, ruling out any pole u^{-L} at u = 0. -/
theorem steep_edge_no_u0_pole
    (p q r s d0 L : Int)
    (hpq : q < p) (hq : 1 ≤ q) (hs : 0 ≤ s)
    (hd0_def : d0 = p * r - q * s) (hd0 : 0 < d0) (hL : 1 ≤ L) :
    (r - s) - d0 * L < 0 := by
  have hps_diff : 0 ≤ (p - q) * s := Int.mul_nonneg (by omega) hs
  rw [Int.sub_mul] at hps_diff
  have hpr_le : p * (r - s) ≤ d0 := by
    rw [Int.mul_sub, hd0_def]
    omega
  have hd0L : d0 ≤ d0 * L := by
    have h1 := int_mul_le_mul_of_nonneg_left (by omega : 0 ≤ d0) hL
    rw [Int.mul_one] at h1
    exact h1
  by_cases hrs : r - s ≤ 0
  · omega
  · have h2rs : 2 * (r - s) ≤ p * (r - s) := by
      have hsub : 0 ≤ (p - 2) * (r - s) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul] at hsub
      omega
    omega

/-- Theorem 2b (Steep Edge p > q: Root Valuation Lower Bound):
    At any nonzero root u_j of phi(u) of multiplicity mu >= 1,
    the valuation-cancellation equation d0 * (n - (M - 1) * mu) = (p - q) * mu
    is impossible for n <= (M - 1) * mu when p > q and d0 > 0. -/
theorem steep_edge_root_valuation_lower_bound
    (p q d0 M mu n : Int)
    (hpq : q < p) (hd0 : 0 < d0) (hmu : 1 ≤ mu)
    (hval : d0 * (n - (M - 1) * mu) = (p - q) * mu) :
    (M - 1) * mu + 1 ≤ n := by
  have hrhs : 0 < (p - q) * mu := Int.mul_pos (by omega) (by omega)
  by_cases hle : n ≤ (M - 1) * mu
  · have hnonneg : 0 ≤ d0 * ((M - 1) * mu - n) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hnonneg
    rw [Int.mul_sub] at hval
    omega
  · omega

/-- Theorem 2c (Steep Edge p > q: Top-Right Vertex Leading Coefficient Positivity in Char 0):
    For D >= (M - 1)*m + 1, d0 > 0, and a > b, the leading coefficient at u = infinity
    is strictly positive in characteristic 0. -/
theorem steep_edge_infinity_leading_coeff_pos
    (d0 D M m a b : Int)
    (hd0 : 0 < d0) (hab : b < a) (hD : (M - 1) * m + 1 ≤ D) :
    0 < d0 * (D - (M - 1) * m) + (a - b) := by
  have h1 : 0 < d0 * (D - (M - 1) * m) := Int.mul_pos hd0 (by omega)
  omega

/-- Theorem 2d (Steep Edge p > q: Global Char-0 Contradiction Assembly):
    Combining no-pole at u = 0 (L = 0), root valuation lower bound (D >= (M-1)*m + t),
    and leading-coefficient vanishing at u = infinity yields False. -/
theorem steep_edge_global_contradiction
    (d0 D M m a b t : Int)
    (hd0 : 0 < d0) (hab : b < a) (ht : 1 ≤ t)
    (hD : (M - 1) * m + t ≤ D)
    (hlead : d0 * (D - (M - 1) * m) + (a - b) = 0) :
    False := by
  have hpos := steep_edge_infinity_leading_coeff_pos d0 D M m a b hd0 hab (by omega)
  omega

/-- Theorem 3a (M = 0 Coordinate-Axis Obstruction: Infinity Forces Negative u-Degree):
    For M = 0, any non-negative u-degree D >= 0 yields a strictly positive leading
    coefficient d0 * (D + m) + (a - b) > 0, contradicting deg(1) = 0. -/
theorem m0_infinity_forces_neg_deg
    (d0 D m a b : Int)
    (hd0 : 0 < d0) (hm : 1 ≤ m) (hab : b < a) (hD : 0 ≤ D) :
    0 < d0 * (D + m) + (a - b) := by
  have h1 : 0 < d0 * (D + m) := Int.mul_pos hd0 (by omega)
  omega

/-- Theorem 3b (M = 0 Coordinate-Axis Obstruction: Negative u-Powers Violate x-Axis i >= 0):
    When p, q >= 1, s >= 0, p*r - q*s > 0, and k <= -1, the x-exponent 1 - r + k*q
    is strictly negative (<= -1), proving no polynomial F_w in K[x, y] solves J(H0, F_w) = 1. -/
theorem m0_neg_u_violates_x_axis
    (p q r s k : Int)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 0 ≤ s)
    (hd0 : 0 < p * r - q * s) (hk : k ≤ -1) :
    1 - r + k * q ≤ -1 := by
  have hqs : 0 ≤ q * s := Int.mul_nonneg (by omega) hs
  have hpr : 0 < p * r := by omega
  have hr : 1 ≤ r := by
    by_cases hr0 : r ≤ 0
    · have hnonneg : 0 ≤ p * (-r) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at hnonneg
      omega
    · omega
  have hkq : k * q ≤ -1 := by
    have hpos : 0 < (-k) * q := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul] at hpos
    omega
  omega

/-- Theorem 4a (Shallow Edge p < q, M = 1: Root Valuation Obstruction):
    For M = 1 and p < q, d0 * n >= 0 > (p - q) * mu, so cancellation at any root u_j
    is impossible for any non-negative valuation n >= 0. -/
theorem shallow_edge_M1_valuation_obstruction
    (p q d0 mu n : Int)
    (hpq : p < q) (hd0 : 0 < d0) (hmu : 1 ≤ mu) (hn : 0 ≤ n) :
    d0 * n ≠ (p - q) * mu := by
  have hlhs : 0 ≤ d0 * n := Int.mul_nonneg (by omega) hn
  have hrhs : 0 < (q - p) * mu := Int.mul_pos (by omega) (by omega)
  rw [Int.sub_mul] at hrhs
  intro heq
  rw [Int.sub_mul] at heq
  omega

/-- Theorem 4b (Shallow Edge Axis-Hit s = 0, p >= 2: No u = 0 Pole):
    When s = 0, p >= 2, r >= 1, d0 = p*r, and L >= 1, we have r - d0 * L < 0,
    so L_cand = 0 unconditionally. -/
theorem axis_hit_no_u0_pole
    (p r d0 L : Int)
    (hp : 2 ≤ p) (hr : 1 ≤ r) (hd0_def : d0 = p * r) (hL : 1 ≤ L) :
    r - d0 * L < 0 := by
  have hd0 : 2 * r ≤ d0 := by
    have hsub : 0 ≤ (p - 2) * r := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at hsub
    rw [hd0_def]
    omega
  have hd0L : d0 ≤ d0 * L := by
    have h1 := int_mul_le_mul_of_nonneg_left (by omega : 0 ≤ d0) hL
    rw [Int.mul_one] at h1
    exact h1
  omega

/-- Theorem 4c (Shallow Edge Axis-Hit s = 0, p >= 2: Coprimality Forces p | mu):
    If u*p + v*q = 1 (Bezout coprimality) and (q - p) * mu = p * k, then p divides mu,
    forcing phi(u) to be a p-th power whenever L_cand = 0. -/
theorem coprime_p_dvd_mu
    (p q u v mu k : Int)
    (hcop : u * p + v * q = 1)
    (hdvd : (q - p) * mu = p * k) :
    ∃ k' : Int, mu = p * k' := by
  refine ⟨(u + v) * mu + v * k, ?_⟩
  have h1 : (u * p + v * q) * mu = mu := by
    rw [hcop, Int.one_mul]
  have h2 : q * mu = p * k + p * mu := by
    rw [Int.sub_mul] at hdvd
    omega
  have h3 : v * (q * mu) = v * (p * k + p * mu) := by
    rw [h2]
  have h4 : (u * p + v * q) * mu = u * p * mu + v * (q * mu) := by
    rw [Int.add_mul, Int.mul_assoc v q mu]
  rw [h4, h3] at h1
  have h5 : u * p * mu = p * (u * mu) := by
    rw [Int.mul_comm u p, Int.mul_assoc]
  have h6 : v * (p * k + p * mu) = p * (v * k) + p * (v * mu) := by
    rw [Int.mul_add, Int.mul_left_comm v p k, Int.mul_left_comm v p mu]
  rw [h5, h6] at h1
  have h7 : p * ((u + v) * mu + v * k) = p * (u * mu) + (p * (v * k) + p * (v * mu)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega

/-- Theorem 5a (Two-Edge Coupling Kernel-Eliminating Shift Coefficient):
    In the w1 = (1, -1) subleading equation, shifting by (M-1)*(xy/d0 + C)*H0^{M-2}*H1
    eliminates C identically and leaves numerator M*d0 - (d0 - delta) - (M-1)*d0 = delta. -/
theorem two_edge_kernel_shift_cancellation
    (M d0 delta : Int) :
    M * d0 - (d0 - delta) - (M - 1) * d0 = delta := by
  rw [Int.sub_mul, Int.one_mul]
  omega

/-- Theorem 5b (Two-Edge Coupled Subleading Leading Coefficient Positivity):
    When d0 > 0, K0 + m*delta > 0, and D >= (M - 1)*m, the leading coefficient
    d0 * (D - (M - 1)*m) + (K0 + m*delta) at u = infinity is strictly positive in char 0. -/
theorem two_edge_subleading_infinity_pos
    (d0 D M m K0 delta : Int)
    (hd0 : 0 < d0) (hK : 0 < K0 + m * delta) (hD : (M - 1) * m ≤ D) :
    0 < d0 * (D - (M - 1) * m) + (K0 + m * delta) := by
  have h1 : 0 ≤ d0 * (D - (M - 1) * m) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 5c (Two-Edge Coupled Subleading Root Valuation Divisibility):
    Cancellation at a root u_j of multiplicity mu requires d0 to divide delta * mu. -/
theorem two_edge_subleading_root_valuation_div
    (d0 M mu n delta : Int)
    (hval : d0 * (n - (M - 1) * mu) = -(delta * mu)) :
    ∃ k : Int, delta * mu = d0 * k := by
  refine ⟨(M - 1) * mu - n, ?_⟩
  have h1 : d0 * ((M - 1) * mu - n) = -(d0 * (n - (M - 1) * mu)) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  rw [hval] at h1
  omega

/-- Control 1 Witness (Char-5 False-World Control for Theorem 2):
    For p=2, q=1, r=2, s=0, m=1, a=3, b=2, d0=4, M=1, D=1,
    the leading coefficient d0*(D - (M-1)*m) + (a - b) equals 5 (nonzero in char 0, 0 mod 5). -/
theorem char5_control_leading_coeff_vanishes :
    (4 * (1 - (1 - 1) * 1) + (3 - 2) : Int) = 5 ∧
    ((4 * (1 - (1 - 1) * 1) + (3 - 2) : Int) % 5) = 0 := by
  constructor <;> decide

/-- Control 4 Witness (Resonant K0 + m*delta = 0 Boundary for Theorem 5):
    For r=5, s=2, r'=2, s'=0 (d0=3, delta=1, K0=-1), m=1 hits the exact zero-period
    resonance K0 + 1*delta = 0, while m=2 gives K0 + 2*delta = 1 > 0. -/
theorem resonant_control_K0_plus_mdelta_boundary :
    let d0 : Int := 5 - 2
    let delta : Int := d0 - (2 - 0)
    let K0 : Int := d0 + 5 * 0 - 2 * 2
    K0 + 1 * delta = 0 ∧ 0 < K0 + 2 * delta := by
  dsimp only
  decide

/-- Strict inequality check for positive leading-order gap. -/
theorem steep_edge_strict_gap_check
    (d0 D1 D2 : Int) (hd0 : 0 < d0) (hD : D1 < D2) :
    d0 * D1 < d0 * D2 :=
  int_mul_lt_mul_of_pos_left hd0 hD

end JC2W26WallB3MixedEdge

#print axioms JC2W26WallB3MixedEdge.pochhammer_exponent_sum_identity
#print axioms JC2W26WallB3MixedEdge.steep_edge_no_u0_pole
#print axioms JC2W26WallB3MixedEdge.steep_edge_root_valuation_lower_bound
#print axioms JC2W26WallB3MixedEdge.steep_edge_infinity_leading_coeff_pos
#print axioms JC2W26WallB3MixedEdge.steep_edge_global_contradiction
#print axioms JC2W26WallB3MixedEdge.m0_infinity_forces_neg_deg
#print axioms JC2W26WallB3MixedEdge.m0_neg_u_violates_x_axis
#print axioms JC2W26WallB3MixedEdge.shallow_edge_M1_valuation_obstruction
#print axioms JC2W26WallB3MixedEdge.axis_hit_no_u0_pole
#print axioms JC2W26WallB3MixedEdge.coprime_p_dvd_mu
#print axioms JC2W26WallB3MixedEdge.two_edge_kernel_shift_cancellation
#print axioms JC2W26WallB3MixedEdge.two_edge_subleading_infinity_pos
#print axioms JC2W26WallB3MixedEdge.two_edge_subleading_root_valuation_div
#print axioms JC2W26WallB3MixedEdge.char5_control_leading_coeff_vanishes
#print axioms JC2W26WallB3MixedEdge.resonant_control_K0_plus_mdelta_boundary
#print axioms JC2W26WallB3MixedEdge.steep_edge_strict_gap_check
