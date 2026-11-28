import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Wave 7 Lean 4.36.0 formalization for the 2D Jacobian Conjecture (`JACOBIAN-C2`)
Projective Secants frontier:
1. Horizontal `(1, 0)`-Poisson commutation: exact degree-ratio identity `d * rQ = dQ * r`,
   shared-root obstruction for `L_{Q,x}`, and exact factorization of the horizontal `N` sandwich.
2. Sole surviving consecutive multiplicity family `(p1, p2) = (k + 1, k)`:
   exact collapse to `1 | N | gcd(g, g')`, horizontal closure for `gcd(g, g') <= 2`,
   joint closure for `gcd(g, g') = 1`, exact four-way classification by `G = gcd(g, g')`,
   and the non-corner-aligned gap lower bound `d - r >= g + 3`.
3. Regime 3 endpoints (`L_x`-vanishing bounded transverse escapes):
   Endpoint 1 (`Y_A = y_*, Y_B = b_0 != y_*, t_i/s_i -> 0`) monomial-dominated radial-integral
   contradiction and monotonicity exponents; Endpoint 2 (`Y_A = Y_B = y_* != b_0, t_i/s_i -> 1`)
   same-sheet exclusion, monomial ratio unity, different-root prefix divisibility obstruction
   `r * e_x <= d`, and sub-polynomial `c_{1-d}` contradiction.
-/

namespace JC2.ProjectiveSecants.ConsecutiveRegime3

/-- From `[L_x(y) x^d, L_{Q,x}(y) x^{d_Q}] = 0`, vanishing of the leading `y`-coefficient
`(d * r_Q - d_Q * r) * l * l_Q = 0` forces `d * r_Q = d_Q * r`. -/
theorem horizontal_poisson_degree_ratio (d r dQ rQ l lQ : ℤ)
    (hl : l ≠ 0) (hlQ : lQ ≠ 0)
    (hlead : (d * rQ - dQ * r) * l * lQ = 0) :
    d * rQ = dQ * r := by
  have h1 : (d * rQ - dQ * r) * l = 0 := (mul_eq_zero.mp hlead).resolve_right hlQ
  have h2 : d * rQ - dQ * r = 0 := (mul_eq_zero.mp h1).resolve_right hl
  exact sub_eq_zero.mp h2

/-- If `L_x(y) = l * (y - y_*)^r` and `L_{Q,x}(y)` has a root `y_1` of multiplicity `mu >= 1`
with nonzero cofactor `H0`, vanishing of the `(y - y_1)^(mu - 1)` term of
`d * L_x * L_{Q,x}' - d_Q * L_x' * L_{Q,x}` forces `y_1 = y_*`. -/
theorem horizontal_shared_root_obstruction {K : Type*} [Field K]
    (d mu l H0 y1 ystar : K) (r : ℕ)
    (hd : d ≠ 0) (hmu : mu ≠ 0) (hl : l ≠ 0) (hH0 : H0 ≠ 0)
    (hres : d * mu * l * H0 * (y1 - ystar) ^ r = 0) :
    y1 = ystar := by
  have hcoeff : d * mu * l * H0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd hmu) hl) hH0
  have hpow : (y1 - ystar) ^ r = 0 := (mul_eq_zero.mp hres).resolve_left hcoeff
  have hsub : y1 - ystar = 0 := by
    by_contra hne
    exact pow_ne_zero r hne hpow
  exact sub_eq_zero.mp hsub

/-- From `d * r_Q = d_Q * r` with `d = g_x * d'`, `r = g_x * r'`, `gcd(d', r') = 1`,
we have `d' ∣ d_Q`. -/
theorem horizontal_d_prime_dvd_dQ (g_x d' r' d r dQ rQ : ℕ)
    (hg : 0 < g_x) (hd : d = g_x * d') (hr : r = g_x * r')
    (hcop : Nat.gcd d' r' = 1) (hratio : d * rQ = dQ * r) :
    d' ∣ dQ := by
  have hmul : g_x * (d' * rQ) = g_x * (r' * dQ) := by
    calc
      g_x * (d' * rQ) = (g_x * d') * rQ := by ring
      _ = d * rQ := by rw [← hd]
      _ = dQ * r := hratio
      _ = dQ * (g_x * r') := by rw [hr]
      _ = g_x * (r' * dQ) := by ring
  have hcancel : d' * rQ = r' * dQ := Nat.eq_of_mul_eq_mul_left hg hmul
  have hdvd : d' ∣ r' * dQ := ⟨rQ, hcancel.symm⟩
  have hcop' : Nat.Coprime d' r' := hcop
  exact hcop'.dvd_of_dvd_mul_left hdvd

/-- Exact factorization of the general horizontal upper sandwich:
when `d = g_x * d'`, `r = g_x * r'`, `d_Q = q * d'`, `e_x ∣ gcd(d, d_Q)`, and
`d * N = (d - r) * e_x`, we have `N ∣ (d' - r') * gcd(g_x, q)`. -/
theorem general_horizontal_N_upper_exact (g_x d' r' q d r dQ e_x N : ℕ)
    (hg : 0 < g_x) (hd' : 0 < d') (hd : d = g_x * d') (hr : r = g_x * r') (hdQ : dQ = q * d')
    (he : e_x ∣ Nat.gcd d dQ) (hN : d * N = (d - r) * e_x) :
    N ∣ (d' - r') * Nat.gcd g_x q := by
  have hgcd : Nat.gcd d dQ = Nat.gcd g_x q * d' := by
    rw [hd, hdQ, Nat.gcd_mul_right]
  rw [hgcd] at he
  obtain ⟨t, ht⟩ := he
  have hsub : d - r = g_x * (d' - r') := by
    rw [hd, hr]
    exact (Nat.mul_sub_left_distrib g_x d' r').symm
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.mul_pos hg hd'
  have hmul : d * (N * t) = d * ((d' - r') * Nat.gcd g_x q) := by
    calc
      d * (N * t) = (d * N) * t := by ring
      _ = ((d - r) * e_x) * t := by rw [hN]
      _ = (d - r) * (e_x * t) := by ring
      _ = (g_x * (d' - r')) * (Nat.gcd g_x q * d') := by rw [hsub, ← ht]
      _ = (g_x * d') * ((d' - r') * Nat.gcd g_x q) := by ring
      _ = d * ((d' - r') * Nat.gcd g_x q) := by rw [← hd]
  exact ⟨t, (Nat.eq_of_mul_eq_mul_left hdpos hmul).symm⟩

/-- For the sole surviving consecutive family `(p1, p2) = (k + 1, k)` in the corner-aligned
case (`m = g * (2k + 1)`, `n = g' * (2k + 1)`, `d = g * (k + 1)`, `r = g * k`,
`dQ = g' * (k + 1)`), both `gcd(m, n)` and `(d - r) * gcd(d, dQ)` factor cleanly
through `G = gcd(g, g')`. -/
theorem consecutive_gcd_identities (k g g' m n d r dQ : ℕ)
    (hm : m = g * (2 * k + 1)) (hn : n = g' * (2 * k + 1))
    (hd : d = g * (k + 1)) (hr : r = g * k) (hdQ : dQ = g' * (k + 1)) :
    Nat.gcd m n = Nat.gcd g g' * (2 * k + 1) ∧
    Nat.gcd d dQ = Nat.gcd g g' * (k + 1) ∧
    (d - r) * Nat.gcd d dQ = Nat.gcd g g' * d := by
  have hmn : Nat.gcd m n = Nat.gcd g g' * (2 * k + 1) := by
    rw [hm, hn, Nat.gcd_mul_right]
  have hddQ : Nat.gcd d dQ = Nat.gcd g g' * (k + 1) := by
    rw [hd, hdQ, Nat.gcd_mul_right]
  have hsub : d - r = g := by
    rw [hd, hr]
    have h : g * (k + 1) - g * k = g * ((k + 1) - k) := (Nat.mul_sub_left_distrib g (k + 1) k).symm
    rw [h]
    simp
  have hprod : (d - r) * Nat.gcd d dQ = Nat.gcd g g' * d := by
    rw [hsub, hddQ, hd]
    ring
  exact ⟨hmn, hddQ, hprod⟩

/-- For corner-aligned `(k + 1, k)`, the horizontal multiplicity `N` divides `gcd(g, g')`. -/
theorem consecutive_N_dvd_gcd_g (k g g' d r dQ e_x N : ℕ)
    (hg : 0 < g) (hd : d = g * (k + 1)) (hr : r = g * k) (hdQ : dQ = g' * (k + 1))
    (he : e_x ∣ Nat.gcd d dQ) (hN : d * N = (d - r) * e_x) :
    N ∣ Nat.gcd g g' := by
  have h := general_horizontal_N_upper_exact g (k + 1) k g' d r dQ e_x N
    hg (Nat.succ_pos k) hd hr hdQ he hN
  simpa using h

/-- Horizontal closure for consecutive `(k + 1, k)`: whenever `gcd(g, g') <= 2`,
we have `N <= 2` unconditionally for all `k >= 1`. -/
theorem consecutive_horizontal_closure_of_gcd_le_two (k g g' d r dQ e_x N : ℕ)
    (hg : 0 < g) (hd : d = g * (k + 1)) (hr : r = g * k) (hdQ : dQ = g' * (k + 1))
    (he : e_x ∣ Nat.gcd d dQ) (hN : d * N = (d - r) * e_x)
    (hG : Nat.gcd g g' ≤ 2) :
    N ≤ 2 := by
  have hGpos : 0 < Nat.gcd g g' := Nat.gcd_pos_of_pos_left g' hg
  have hdvd : N ∣ Nat.gcd g g' := consecutive_N_dvd_gcd_g k g g' d r dQ e_x N hg hd hr hdQ he hN
  have hle : N ≤ Nat.gcd g g' := Nat.le_of_dvd hGpos hdvd
  omega

/-- Prefix parity closure for consecutive `(k + 1, k)`: whenever `gcd(g, g')` is odd,
`e` is odd (closing `SECANT-PREFIX` unconditionally). -/
theorem consecutive_prefix_odd_of_gcd_odd (k g g' m n e : ℕ)
    (hm : m = g * (2 * k + 1)) (hn : n = g' * (2 * k + 1))
    (hodd : Nat.gcd g g' % 2 = 1) (hem : e ∣ m) (hen : e ∣ n) :
    e % 2 = 1 := by
  have hmn : Nat.gcd m n = Nat.gcd g g' * (2 * k + 1) := by
    rw [hm, hn, Nat.gcd_mul_right]
  have hmn_odd : Nat.gcd m n % 2 = 1 := by
    rw [hmn]
    have hG : Nat.gcd g g' = 2 * (Nat.gcd g g' / 2) + 1 := by omega
    rw [hG]
    have hexp : (2 * (Nat.gcd g g' / 2) + 1) * (2 * k + 1) =
        2 * ((Nat.gcd g g' / 2) * (2 * k + 1) + k) + 1 := by ring
    rw [hexp]
    omega
  obtain ⟨q, hq⟩ := Nat.dvd_gcd hem hen
  by_contra he
  have he0 : e % 2 = 0 := by omega
  obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero he0
  have hmul : Nat.gcd m n = 2 * (s * q) := by
    rw [hq, hs, Nat.mul_assoc]
  omega

/-- Joint closure for consecutive `(k + 1, k)` when `gcd(g, g') = 1`:
BOTH `SECANT-PREFIX` (`e` odd) AND bounded non-vanishing-`L_x` horizontal escapes (`N <= 2`)
are simultaneously excluded. -/
theorem consecutive_joint_closure_of_gcd_eq_one (k g g' m n d r dQ e e_x N : ℕ)
    (hg : 0 < g) (hm : m = g * (2 * k + 1)) (hn : n = g' * (2 * k + 1))
    (hd : d = g * (k + 1)) (hr : r = g * k) (hdQ : dQ = g' * (k + 1))
    (hG : Nat.gcd g g' = 1) (hem : e ∣ m) (hen : e ∣ n)
    (he_x : e_x ∣ Nat.gcd d dQ) (hN : d * N = (d - r) * e_x) :
    e % 2 = 1 ∧ N ≤ 2 := by
  refine ⟨?_, ?_⟩
  · exact consecutive_prefix_odd_of_gcd_odd k g g' m n e hm hn (by omega) hem hen
  · exact consecutive_horizontal_closure_of_gcd_le_two k g g' d r dQ e_x N hg hd hr hdQ he_x hN (by omega)

/-- Exact four-way classification of corner-aligned `(k + 1, k)` by `G = gcd(g, g')`:
- `G = 1`: prefix parity closed and horizontal `N <= 2` closed;
- `G = 2`: prefix parity open (`gcd(m, n)` even) and horizontal `N <= 2` closed;
- `G >= 3` odd: prefix parity closed and horizontal bound exceeds `2d`;
- `G >= 4` even: both open. -/
theorem consecutive_four_way_classification (k g g' m n d r dQ : ℕ)
    (hg : 0 < g) (hm : m = g * (2 * k + 1)) (hn : n = g' * (2 * k + 1))
    (hd : d = g * (k + 1)) (hr : r = g * k) (hdQ : dQ = g' * (k + 1)) :
    (Nat.gcd g g' = 1 ∧ Nat.gcd m n % 2 = 1 ∧ (d - r) * Nat.gcd d dQ ≤ 2 * d) ∨
    (Nat.gcd g g' = 2 ∧ Nat.gcd m n % 2 = 0 ∧ (d - r) * Nat.gcd d dQ ≤ 2 * d) ∨
    (3 ≤ Nat.gcd g g' ∧ Nat.gcd g g' % 2 = 1 ∧
      Nat.gcd m n % 2 = 1 ∧ 2 * d < (d - r) * Nat.gcd d dQ) ∨
    (4 ≤ Nat.gcd g g' ∧ Nat.gcd g g' % 2 = 0 ∧
      Nat.gcd m n % 2 = 0 ∧ 2 * d < (d - r) * Nat.gcd d dQ) := by
  obtain ⟨hmn, _, hprod⟩ := consecutive_gcd_identities k g g' m n d r dQ hm hn hd hr hdQ
  have hGpos : 0 < Nat.gcd g g' := Nat.gcd_pos_of_pos_left g' hg
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.mul_pos hg (Nat.succ_pos k)
  have hparity : Nat.gcd m n % 2 = Nat.gcd g g' % 2 := by
    rw [hmn]
    have hdiv : Nat.gcd g g' = 2 * (Nat.gcd g g' / 2) + Nat.gcd g g' % 2 :=
      (Nat.div_add_mod (Nat.gcd g g') 2).symm
    rcases Nat.mod_two_eq_zero_or_one (Nat.gcd g g') with h0 | h1
    · rw [h0] at hdiv ⊢
      rw [hdiv]
      have hexp : (2 * (Nat.gcd g g' / 2) + 0) * (2 * k + 1) =
          2 * ((Nat.gcd g g' / 2) * (2 * k + 1)) := by ring
      rw [hexp]
      omega
    · rw [h1] at hdiv ⊢
      rw [hdiv]
      have hexp : (2 * (Nat.gcd g g' / 2) + 1) * (2 * k + 1) =
          2 * ((Nat.gcd g g' / 2) * (2 * k + 1) + k) + 1 := by ring
      rw [hexp]
      omega
  by_cases h1 : Nat.gcd g g' = 1
  · left
    refine ⟨h1, by omega, ?_⟩
    rw [hprod, h1]
    omega
  · by_cases h2 : Nat.gcd g g' = 2
    · right; left
      refine ⟨h2, by omega, ?_⟩
      rw [hprod, h2]
    · have hge3 : 3 ≤ Nat.gcd g g' := by omega
      have hgt2d : 2 * d < (d - r) * Nat.gcd d dQ := by
        rw [hprod]
        have h3d : 3 * d ≤ Nat.gcd g g' * d := Nat.mul_le_mul_right d hge3
        omega
      rcases Nat.mod_two_eq_zero_or_one (Nat.gcd g g') with heven | hodd
      · right; right; right
        exact ⟨by omega, heven, by omega, hgt2d⟩
      · right; right; left
        exact ⟨hge3, hodd, by omega, hgt2d⟩

/-- Non-corner-aligned gap lower bound for consecutive `(k + 1, k)`:
if `d > r1 = g * (k + 1)` and `d + r <= m - 1` (since `P_m = kappa * x^{r1} y^{r2}` has
no term of `x`-degree `d`), then `d - r >= g + 3`. -/
theorem non_corner_aligned_gap_lower_bound (k g r1 r2 m d r : ℕ)
    (hr1 : r1 = g * (k + 1)) (hr2 : r2 = g * k) (hm : m = r1 + r2)
    (hd : r1 < d) (htot : d + r ≤ m - 1) :
    g + 3 ≤ d - r := by
  have hdiff : r1 - r2 = g := by
    rw [hr1, hr2]
    have h : g * (k + 1) - g * k = g * ((k + 1) - k) := (Nat.mul_sub_left_distrib g (k + 1) k).symm
    rw [h]
    simp
  omega

/-- Regime 3 Endpoint 1 (`Y_A = y_*, Y_B = b_0 != y_*, t_i/s_i -> 0`) terminal contradiction:
radial integration in the monomial-dominated region sends `c_{1-d}(A) -> 0` while
`c_{1-d}(b_0) = alpha_B * (b_0 - y_*) / denom != 0`. -/
theorem endpoint1_c1md_limit_contradiction {K : Type*} [Field K]
    (alphaB b0 ystar denom cA : K)
    (halpha : alphaB ≠ 0) (hb : b0 ≠ ystar) (hdenom : denom ≠ 0)
    (hcA : cA = 0) (heq : alphaB * (b0 - ystar) / denom - cA = 0) :
    False := by
  rw [hcA, sub_zero] at heq
  have hnum : alphaB * (b0 - ystar) = 0 := (div_eq_zero_iff.mp heq).resolve_right hdenom
  exact mul_ne_zero halpha (sub_ne_zero.mpr hb) hnum

/-- Regime 3 Endpoint 1 radial monotonicity and integrability exponents:
for `1 <= r < d` and `j <= d`, `0 < d - r` (integrability of `|theta|^{-r/d}`) and
`r * j <= d * r` (non-positivity of the perturbation exponent `-r * j / d`). -/
theorem endpoint1_radial_monotone_exponent (d r j : ℕ)
    (hr : r < d) (hj : j ≤ d) :
    0 < d - r ∧ r * j ≤ d * r := by
  refine ⟨by omega, ?_⟩
  calc
    r * j ≤ r * d := Nat.mul_le_mul_left r hj
    _ = d * r := by ring

/-- Regime 3 Endpoint 2 (`Y_A = Y_B = y_* != b_0, t_i/s_i -> 1`) same-sheet exclusion:
straight-segment integration of `1 / P_x` forces `(Y_B - Y_A) * factor = 0` with `factor != 0`,
hence `Y_B = Y_A`, and since `a != 0` this forces `s = t`. -/
theorem endpoint2_same_sheet_forces_equal_coords {K : Type*} [Field K]
    (a b s t YA YB factor : K)
    (ha : a ≠ 0) (hfac : factor ≠ 0)
    (hYA : YA = a * s + b) (hYB : YB = a * t + b)
    (hint : (YB - YA) * factor = 0) :
    s = t := by
  have hY : YB - YA = 0 := (mul_eq_zero.mp hint).resolve_right hfac
  have hprod : a * (t - s) = 0 := by
    linear_combination hY - hYB + hYA
  have hts : t - s = 0 := (mul_eq_zero.mp hprod).resolve_left ha
  exact (sub_eq_zero.mp hts).symm

/-- Regime 3 Endpoint 2 monomial-dominated ratio:
at the limit `t = s != 0` with `l != 0`, matching `l * dA^r * s^d = l * dB^r * t^d`
forces `dB^r = dA^r` (and for `r = 1`, directly `dB = dA`). -/
theorem endpoint2_monomial_ratio_unity {K : Type*} [Field K]
    (l dA dB s t : K) (d r : ℕ)
    (hl : l ≠ 0) (hs : s ≠ 0) (hts : t = s)
    (heq : l * dA ^ r * s ^ d = l * dB ^ r * t ^ d) :
    dB ^ r = dA ^ r := by
  rw [hts] at heq
  have h : (l * s ^ d) * (dB ^ r - dA ^ r) = 0 := by
    linear_combination -heq
  have hfac : l * s ^ d ≠ 0 := mul_ne_zero hl (pow_ne_zero d hs)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfac)

/-- Regime 3 Endpoint 2 different-root (`omega = exp(2*pi*i*m/r) != 1`) prefix divisibility
obstruction: whenever `r * e_x <= d`, no `1 <= m < r` satisfies `d ∣ m * e_x`. -/
theorem endpoint2_diff_root_prefix_obstruction (d r ex m : ℕ)
    (hex : 0 < ex) (hm1 : 1 ≤ m) (hmr : m < r) (hbound : r * ex ≤ d) :
    ¬ (d ∣ m * ex) := by
  intro hdvd
  have hmpos : 0 < m * ex := Nat.mul_pos (by omega) hex
  have hle : d ≤ m * ex := Nat.le_of_dvd hmpos hdvd
  have h1 : (m + 1) * ex ≤ r * ex := Nat.mul_le_mul_right ex (by omega)
  have h2 : m * ex + ex ≤ d := by
    calc
      m * ex + ex = (m + 1) * ex := by ring
      _ ≤ r * ex := h1
      _ ≤ d := hbound
  omega

/-- Regime 3 Endpoint 2 different-root `c_{1-d}` contradiction:
if `alphaA * dA * (omega - 1) / denom = 0` with `alphaA, dA, denom != 0`, then `omega = 1`. -/
theorem endpoint2_diff_root_c1md_contradiction {K : Type*} [Field K]
    (alphaA dA omega denom : K)
    (halpha : alphaA ≠ 0) (hdA : dA ≠ 0) (hdenom : denom ≠ 0)
    (heq : alphaA * dA * (omega - 1) / denom = 0) :
    omega = 1 := by
  have hnum : alphaA * dA * (omega - 1) = 0 := (div_eq_zero_iff.mp heq).resolve_right hdenom
  have hsub : omega - 1 = 0 := (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero halpha hdA)
  exact sub_eq_zero.mp hsub

#print axioms horizontal_poisson_degree_ratio
#print axioms horizontal_shared_root_obstruction
#print axioms horizontal_d_prime_dvd_dQ
#print axioms general_horizontal_N_upper_exact
#print axioms consecutive_gcd_identities
#print axioms consecutive_N_dvd_gcd_g
#print axioms consecutive_horizontal_closure_of_gcd_le_two
#print axioms consecutive_prefix_odd_of_gcd_odd
#print axioms consecutive_joint_closure_of_gcd_eq_one
#print axioms consecutive_four_way_classification
#print axioms non_corner_aligned_gap_lower_bound
#print axioms endpoint1_c1md_limit_contradiction
#print axioms endpoint1_radial_monotone_exponent
#print axioms endpoint2_same_sheet_forces_equal_coords
#print axioms endpoint2_monomial_ratio_unity
#print axioms endpoint2_diff_root_prefix_obstruction
#print axioms endpoint2_diff_root_c1md_contradiction

end JC2.ProjectiveSecants.ConsecutiveRegime3
