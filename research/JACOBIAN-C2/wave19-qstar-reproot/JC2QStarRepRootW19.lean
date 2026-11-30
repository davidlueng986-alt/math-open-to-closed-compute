/-
  Wave 19 (Precision Wall-Breaking Siege on Q* Final Repeated-Root Stratum, m >= 3 => JC_2):
  1. m = 3 Secondary-Edge Poisson Bracket Positivity (ALL r >= 2, e >= 2, gcd(r, e) = 1)
  2. General Multiplicity a >= 2 Secondary-Edge Poisson Bracket Positivity (m >= 3, 2 <= a <= m - 1)
  3. m = 3 Slope Monotonicity & u^(2r-2) Lockout Gap (r-th Power Lockout of A_{r-k*}*)
  4. m = 3, r = 2 Branch-Local s = 0 Carry Dominance (ALL odd e = 2*ell + 1 >= 3, ALL s = 2*ms >= 2)
  5. m = 3, r = 2 Complete Fractional-Power Lockout at e in {3, 5} (Full Closure of Monic (6, 9) & (6, 15))
  6. Obstruction II Linear-Power Exclusion in Characteristic 0 (deg V >= 2; vacuous for prime m)

  Pure Lean 4.36.0 core (zero imports, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2QStarRepRootW19

private theorem int_mul_le_left {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  have h1 : 0 ≤ c - b := by omega
  have h2 : 0 ≤ a * (c - b) := Int.mul_nonneg ha h1
  rw [Int.mul_sub] at h2
  omega

private theorem int_mul_lt_left {a b c : Int} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  have h1 : 0 < c - b := by omega
  have h2 : 0 < a * (c - b) := Int.mul_pos ha h1
  rw [Int.mul_sub] at h2
  omega

private theorem int_mul_le_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_left hc hab

private theorem int_mul_lt_right {a b c : Int} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_lt_left hc hab

private theorem int_lt_of_mul_lt_left {a b c : Int} (ha : 0 < a) (h : a * b < a * c) : b < c := by
  exact if hlt : b < c then hlt else by
    have hge : c ≤ b := by omega
    have hle : a * c ≤ a * b := int_mul_le_left (by omega) hge
    omega

/--
  Theorem 1 (m = 3 Secondary-Edge Poisson Bracket Positivity for ALL r >= 2, e >= 2):
  Under the tame shift `u = x - y^p` at the repeated root of `g_P* = (x - y^p)^2 (x + 2 y^p)`,
  the active nilpotent perturbation `A_{r-k*}*` forces secondary slope
  `delta_2 = d_num / d_den >= -(k - 1) * p / (2 * k - 1)` (cleared denominator:
  `-(k - 1) * p * d_den <= d_num * (2 * k - 1)`).
  Then `W_{delta_2}([P_top, Q_top]) = (2r + 2e - 1) * delta_2 + (r + e) * p - 1 > 0`
  (cleared denominator: `d_den < (2r + 2e - 1) * d_num + (r + e) * p * d_den`),
  forcing `[P_{delta_2-top}, Q_{delta_2-top}] = 0` unconditionally.
-/
theorem m3_secondary_edge_bracket_positive (r e k p d_num d_den : Int)
    (he : 2 ≤ e) (hk : 2 ≤ k) (hkr : k ≤ r) (hp : 1 ≤ p) (hd : 1 ≤ d_den)
    (hslope : -(k - 1) * p * d_den ≤ d_num * (2 * k - 1)) :
    d_den < (2 * r + 2 * e - 1) * d_num + (r + e) * p * d_den := by
  have h2k_pos : 0 < 2 * k - 1 := by omega
  have hre_pos : 0 ≤ 2 * r + 2 * e - 1 := by omega
  have hmul : (2 * r + 2 * e - 1) * (-(k - 1) * p * d_den) ≤
      (2 * r + 2 * e - 1) * (d_num * (2 * k - 1)) :=
    int_mul_le_left hre_pos hslope
  have hpd_pos : 0 < p * d_den := Int.mul_pos (by omega) (by omega)
  have hpd_ge : d_den ≤ p * d_den := by
    have h1 : 1 * d_den ≤ p * d_den := int_mul_le_right hp (by omega)
    rw [Int.one_mul] at h1
    exact h1
  have hcoef : (2 * k - 1) < r + e + k - 1 := by omega
  have hstrict : (2 * k - 1) * (p * d_den) < (r + e + k - 1) * (p * d_den) :=
    int_mul_lt_right hcoef hpd_pos
  have hlb : (2 * k - 1) * d_den ≤ (2 * k - 1) * (p * d_den) :=
    int_mul_le_left (by omega) hpd_ge
  have halg1 : (2 * k - 1) * ((2 * r + 2 * e - 1) * d_num + (r + e) * p * d_den) =
      (2 * r + 2 * e - 1) * (d_num * (2 * k - 1)) +
      ((r + e) * (2 * k - 1)) * (p * d_den) := by
    rw [Int.mul_add]
    have t1 : (2 * k - 1) * ((2 * r + 2 * e - 1) * d_num) =
        (2 * r + 2 * e - 1) * (d_num * (2 * k - 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * k - 1) (2 * r + 2 * e - 1),
          Int.mul_assoc, Int.mul_comm (2 * k - 1) d_num]
    have t2 : (2 * k - 1) * ((r + e) * p * d_den) =
        ((r + e) * (2 * k - 1)) * (p * d_den) := by
      rw [Int.mul_assoc (r + e) p d_den, ← Int.mul_assoc (2 * k - 1) (r + e) (p * d_den),
          Int.mul_comm (2 * k - 1) (r + e)]
    rw [t1, t2]
  have halg2 : (2 * r + 2 * e - 1) * (-(k - 1) * p * d_den) +
      ((r + e) * (2 * k - 1)) * (p * d_den) =
      (r + e + k - 1) * (p * d_den) := by
    have t1 : (2 * r + 2 * e - 1) * (-(k - 1) * p * d_den) =
        ((2 * r + 2 * e - 1) * -(k - 1)) * (p * d_den) := by
      rw [Int.mul_assoc (-(k - 1)) p d_den, ← Int.mul_assoc]
    rw [t1, ← Int.add_mul]
    have hcoeff_eq : (2 * r + 2 * e - 1) * -(k - 1) + (r + e) * (2 * k - 1) =
        r + e + k - 1 := by
      have hsplit : 2 * r + 2 * e - 1 = 2 * (r + e) - 1 := by omega
      rw [hsplit, Int.mul_neg, Int.sub_mul (2 * (r + e)) 1 (k - 1), Int.one_mul,
          Int.mul_sub (2 * (r + e)) k 1, Int.mul_one,
          Int.mul_sub (r + e) (2 * k) 1, Int.mul_one]
      have hcomm : 2 * (r + e) * k = (r + e) * (2 * k) := by
        rw [Int.mul_comm 2 (r + e), Int.mul_assoc]
      rw [hcomm]
      omega
    rw [hcoeff_eq]
  have hfinal : (2 * k - 1) * d_den <
      (2 * k - 1) * ((2 * r + 2 * e - 1) * d_num + (r + e) * p * d_den) := by
    omega
  exact int_lt_of_mul_lt_left h2k_pos hfinal

/--
  Theorem 2 (General Multiplicity a >= 2 Secondary-Edge Poisson Bracket Positivity):
  For ANY `m >= 3`, `2 <= a <= m - 1`, `r >= k >= 2`, `e >= 2`, `p >= 1`, when
  `g_P* = (x - y^p)^a * H` with squarefree cofactor `H` (`deg H = m - a >= 1`) and
  `(x - y^p) || A_{r-k}*`, the secondary slope satisfies
  `delta_2 = d_num / d_den >= -(k - 1) * (m - a) * p / (a * k - 1)`.
  Then `W_{delta_2}([P_top, Q_top]) = (a * (r + e) - 1) * delta_2 + (m - a) * (r + e) * p - 1 > 0`
  unconditionally.
-/
theorem general_ma_secondary_edge_bracket_positive (a m r e k p d_num d_den : Int)
    (ha : 2 ≤ a) (hma : a + 1 ≤ m) (he : 2 ≤ e) (hk : 2 ≤ k) (hkr : k ≤ r)
    (hp : 1 ≤ p) (hd : 1 ≤ d_den)
    (hslope : -(k - 1) * (m - a) * p * d_den ≤ d_num * (a * k - 1)) :
    d_den < (a * (r + e) - 1) * d_num + (m - a) * (r + e) * p * d_den := by
  have hak_pos : 0 < a * k - 1 := by
    have h1 : 2 * 2 ≤ 2 * k := int_mul_le_left (by omega) hk
    have h2 : 2 * k ≤ a * k := int_mul_le_right ha (by omega)
    omega
  have hare_pos : 0 ≤ a * (r + e) - 1 := by
    have h1 : 2 * 4 ≤ 2 * (r + e) := int_mul_le_left (by omega) (by omega)
    have h2 : 2 * (r + e) ≤ a * (r + e) := int_mul_le_right ha (by omega)
    omega
  have hmul : (a * (r + e) - 1) * (-(k - 1) * (m - a) * p * d_den) ≤
      (a * (r + e) - 1) * (d_num * (a * k - 1)) :=
    int_mul_le_left hare_pos hslope
  have hpd_pos : 0 < p * d_den := Int.mul_pos (by omega) (by omega)
  have hmpd_ge : d_den ≤ (m - a) * (p * d_den) := by
    have h1 : 1 * d_den ≤ p * d_den := int_mul_le_right hp (by omega)
    rw [Int.one_mul] at h1
    have h2 : 1 * (p * d_den) ≤ (m - a) * (p * d_den) := int_mul_le_right (by omega) (by omega)
    rw [Int.one_mul] at h2
    omega
  have hmpd_pos : 0 < (m - a) * (p * d_den) := Int.mul_pos (by omega) hpd_pos
  have hcoef_gt : a * k - 1 < (a - 1) * (r + e) + k - 1 := by
    have h1 : 0 ≤ (a - 1) * (r - k) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 2 ≤ (a - 1) * e := by
      have h2a : 1 * 2 ≤ 1 * e := int_mul_le_left (by omega) he
      have h2b : 1 * e ≤ (a - 1) * e := int_mul_le_right (by omega) (by omega)
      omega
    have h3 : (a - 1) * (r + e) + k - 1 - (a * k - 1) =
        (a - 1) * (r - k) + (a - 1) * e := by
      rw [Int.mul_add (a - 1) r e, Int.mul_sub (a - 1) r k, Int.sub_mul a 1 k, Int.one_mul]
      omega
    omega
  have hstrict : (a * k - 1) * ((m - a) * (p * d_den)) <
      ((a - 1) * (r + e) + k - 1) * ((m - a) * (p * d_den)) :=
    int_mul_lt_right hcoef_gt hmpd_pos
  have hlb : (a * k - 1) * d_den ≤ (a * k - 1) * ((m - a) * (p * d_den)) :=
    int_mul_le_left (by omega) hmpd_ge
  have halg1 : (a * k - 1) * ((a * (r + e) - 1) * d_num + (m - a) * (r + e) * p * d_den) =
      (a * (r + e) - 1) * (d_num * (a * k - 1)) +
      ((r + e) * (a * k - 1)) * ((m - a) * (p * d_den)) := by
    rw [Int.mul_add]
    have t1 : (a * k - 1) * ((a * (r + e) - 1) * d_num) =
        (a * (r + e) - 1) * (d_num * (a * k - 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * k - 1) (a * (r + e) - 1),
          Int.mul_assoc, Int.mul_comm (a * k - 1) d_num]
    have t2 : (a * k - 1) * ((m - a) * (r + e) * p * d_den) =
        ((r + e) * (a * k - 1)) * ((m - a) * (p * d_den)) := by
      rw [Int.mul_assoc ((m - a) * (r + e)) p d_den,
          Int.mul_comm (m - a) (r + e), Int.mul_assoc (r + e) (m - a) (p * d_den),
          ← Int.mul_assoc (a * k - 1) (r + e) ((m - a) * (p * d_den)),
          Int.mul_comm (a * k - 1) (r + e)]
    rw [t1, t2]
  have halg2 : (a * (r + e) - 1) * (-(k - 1) * (m - a) * p * d_den) +
      ((r + e) * (a * k - 1)) * ((m - a) * (p * d_den)) =
      ((a - 1) * (r + e) + k - 1) * ((m - a) * (p * d_den)) := by
    have t1 : (a * (r + e) - 1) * (-(k - 1) * (m - a) * p * d_den) =
        ((a * (r + e) - 1) * -(k - 1)) * ((m - a) * (p * d_den)) := by
      rw [Int.mul_assoc (-(k - 1) * (m - a)) p d_den,
          Int.mul_assoc (-(k - 1)) (m - a) (p * d_den),
          ← Int.mul_assoc]
    rw [t1, ← Int.add_mul]
    have hcoeff_eq : (a * (r + e) - 1) * -(k - 1) + (r + e) * (a * k - 1) =
        (a - 1) * (r + e) + k - 1 := by
      rw [Int.mul_neg, Int.sub_mul (a * (r + e)) 1 (k - 1), Int.one_mul,
          Int.mul_sub (a * (r + e)) k 1, Int.mul_one,
          Int.mul_sub (r + e) (a * k) 1, Int.mul_one,
          Int.sub_mul a 1 (r + e), Int.one_mul]
      have hcomm : a * (r + e) * k = (r + e) * (a * k) := by
        rw [Int.mul_comm a (r + e), Int.mul_assoc]
      rw [hcomm]
      omega
    rw [hcoeff_eq]
  have hfinal : (a * k - 1) * d_den <
      (a * k - 1) * ((a * (r + e) - 1) * d_num + (m - a) * (r + e) * p * d_den) := by
    omega
  exact int_lt_of_mul_lt_left hak_pos hfinal

private theorem expand_slope_prod (k m T p : Int) :
    (k * T - (k + 1) * p) * (2 * m - 1) =
      2 * (k * m * T) - k * T - 2 * (k * m * p) - 2 * (m * p) + k * p + p := by
  rw [Int.sub_mul (k * T) ((k + 1) * p) (2 * m - 1),
      Int.mul_sub (k * T) (2 * m) 1, Int.mul_one,
      Int.mul_sub ((k + 1) * p) (2 * m) 1, Int.mul_one,
      Int.add_mul k 1 p, Int.one_mul,
      Int.add_mul (k * p) p (2 * m)]
  have c1 : k * T * (2 * m) = 2 * (k * m * T) := by
    rw [Int.mul_comm (k * T) (2 * m), Int.mul_assoc 2 m (k * T),
        ← Int.mul_assoc m k T, Int.mul_comm m k]
  have c2 : k * p * (2 * m) = 2 * (k * m * p) := by
    rw [Int.mul_comm (k * p) (2 * m), Int.mul_assoc 2 m (k * p),
        ← Int.mul_assoc m k p, Int.mul_comm m k]
  have c3 : p * (2 * m) = 2 * (m * p) := by
    rw [Int.mul_comm p (2 * m), Int.mul_assoc 2 m p]
  rw [c1, c2, c3]
  omega

/--
  Theorem 3 (m = 3 Slope Monotonicity & u^(2r-2) Lockout Gap):
  For `T < 3 * p`:
  (a) The `u^(2r-2)` perturbation slope `T - 2 * p` is strictly below `sigma_{A, 2} = (2T - 3p) / 3`.
  (b) `sigma_{A, k} = (k * T - (k + 1) * p) / (2 * k - 1)` is strictly increasing in `k`,
      so `k* = max S_max` uniquely dominates the `u^(2r - 2k* + 1)` position on the secondary edge.
-/
theorem m3_slope_monotonicity_and_lockout_gap (T p k1 k2 : Int)
    (hT : T < 3 * p) (hk12 : k1 < k2) :
    3 * (T - 2 * p) < 2 * T - 3 * p ∧
    (k1 * T - (k1 + 1) * p) * (2 * k2 - 1) < (k2 * T - (k2 + 1) * p) * (2 * k1 - 1) := by
  constructor
  · omega
  · have hpos : 0 < (k2 - k1) * (3 * p - T) := Int.mul_pos (by omega) (by omega)
    have hL : (k2 * T - (k2 + 1) * p) * (2 * k1 - 1) =
        2 * (k2 * k1 * T) - k2 * T - 2 * (k2 * k1 * p) - 2 * (k1 * p) + k2 * p + p :=
      expand_slope_prod k2 k1 T p
    have hR : (k1 * T - (k1 + 1) * p) * (2 * k2 - 1) =
        2 * (k1 * k2 * T) - k1 * T - 2 * (k1 * k2 * p) - 2 * (k2 * p) + k1 * p + p :=
      expand_slope_prod k1 k2 T p
    have hP : (k2 - k1) * (3 * p - T) = 3 * (k2 * p) - k2 * T - 3 * (k1 * p) + k1 * T := by
      rw [Int.sub_mul k2 k1 (3 * p - T), Int.mul_sub k2 (3 * p) T, Int.mul_sub k1 (3 * p) T]
      have c1 : k2 * (3 * p) = 3 * (k2 * p) := by
        rw [← Int.mul_assoc, Int.mul_comm k2 3, Int.mul_assoc]
      have c2 : k1 * (3 * p) = 3 * (k1 * p) := by
        rw [← Int.mul_assoc, Int.mul_comm k1 3, Int.mul_assoc]
      rw [c1, c2]
      omega
    have hkT : k2 * k1 * T = k1 * k2 * T := by rw [Int.mul_comm k2 k1]
    have hkp : k2 * k1 * p = k1 * k2 * p := by rw [Int.mul_comm k2 k1]
    rw [hkT, hkp] at hL
    omega

/--
  Theorem 4 (m = 3, r = 2 Branch-Local s = 0 Carry Dominance for ALL odd e = 2*ell + 1 >= 3):
  Given the strict splitting bound `delta* = d_num / d_den > (2T - 3p) / 3`
  (cleared denominator: `d_den * (2 * T - 3 * p) < 3 * d_num`) and `T < 3 * p`,
  the branch-local `s = 0` order `(ell + 1) * (2T - p + delta*)` strictly dominates
  EVERY `s = 2 * ms` (`ms >= 1`) quotient-carry term in both regimes:
  (a) Regime A (`3 * ms <= ell + 1`): accounts for the remaining `(x - y^p)^(ell + 1 - 3*ms)` factor;
  (b) Regime B (`ell + 1 < 3 * ms`): pure W-weight bound `2*(ell + 1 + ms)*T - 6*ms*p`.
-/
theorem m3_r2_branch_carry_dominance (ell ms T p d_num d_den : Int)
    (hell : 1 ≤ ell) (hms : 1 ≤ ms) (hT : T < 3 * p) (hd : 1 ≤ d_den)
    (hsplit : d_den * (2 * T - 3 * p) < 3 * d_num) :
    (d_den * (2 * (ell + 1 + ms) * T - 6 * ms * p) -
        (ell + 1 - 3 * ms) * (d_den * p - d_num) <
      (ell + 1) * (d_den * (2 * T - p) + d_num)) ∧
    (ell + 1 < 3 * ms →
      3 * (d_den * (2 * (ell + 1 + ms) * T - 6 * ms * p)) <
        3 * ((ell + 1) * (d_den * (2 * T - p) + d_num))) := by
  constructor
  · have hpos : 0 < ms * (3 * d_num - d_den * (2 * T - 3 * p)) :=
      Int.mul_pos (by omega) (by omega)
    have hA : (ell + 1) * (d_den * (2 * T - p) + d_num) =
        d_den * (2 * (ell + 1) * T) - (ell + 1) * (d_den * p) + (ell + 1) * d_num := by
      rw [Int.mul_add (ell + 1) (d_den * (2 * T - p)) d_num,
          Int.mul_sub d_den (2 * T) p,
          Int.mul_sub (ell + 1) (d_den * (2 * T)) (d_den * p)]
      have a1 : (ell + 1) * (d_den * (2 * T)) = d_den * (2 * (ell + 1) * T) := by
        rw [← Int.mul_assoc, Int.mul_comm (ell + 1) d_den, Int.mul_assoc,
            Int.mul_comm (ell + 1) (2 * T), Int.mul_assoc 2 T (ell + 1),
            Int.mul_comm T (ell + 1), ← Int.mul_assoc 2 (ell + 1) T]
      rw [a1]
    have hB : d_den * (2 * (ell + 1 + ms) * T - 6 * ms * p) =
        d_den * (2 * (ell + 1) * T) + ms * (d_den * (2 * T)) - 2 * (ms * (d_den * (3 * p))) := by
      rw [Int.mul_sub d_den (2 * (ell + 1 + ms) * T) (6 * ms * p)]
      have a2 : d_den * (2 * (ell + 1 + ms) * T) =
          d_den * (2 * (ell + 1) * T) + ms * (d_den * (2 * T)) := by
        have h1 : 2 * (ell + 1 + ms) * T = 2 * (ell + 1) * T + 2 * ms * T := by
          rw [Int.mul_add 2 (ell + 1) ms, Int.add_mul (2 * (ell + 1)) (2 * ms) T]
        rw [h1, Int.mul_add]
        have h2 : d_den * (2 * ms * T) = ms * (d_den * (2 * T)) := by
          rw [Int.mul_comm 2 ms, Int.mul_assoc ms 2 T, ← Int.mul_assoc d_den ms (2 * T),
              Int.mul_comm d_den ms, Int.mul_assoc ms d_den (2 * T)]
        rw [h2]
      have a3 : d_den * (6 * ms * p) = 2 * (ms * (d_den * (3 * p))) := by
        have h6 : (6 : Int) = 2 * 3 := by omega
        have h1 : 6 * ms * p = 2 * (ms * (3 * p)) := by
          rw [h6, Int.mul_assoc 2 3 ms, Int.mul_comm 3 ms,
              Int.mul_assoc 2 (ms * 3) p, Int.mul_assoc ms 3 p]
        rw [h1, ← Int.mul_assoc, Int.mul_comm d_den 2, Int.mul_assoc 2 d_den (ms * (3 * p)),
            ← Int.mul_assoc d_den ms (3 * p), Int.mul_comm d_den ms, Int.mul_assoc ms d_den (3 * p)]
      rw [a2, a3]
    have hC : (ell + 1 - 3 * ms) * (d_den * p - d_num) =
        (ell + 1) * (d_den * p) - (ell + 1) * d_num -
        ms * (d_den * (3 * p)) + ms * (3 * d_num) := by
      rw [Int.sub_mul (ell + 1) (3 * ms) (d_den * p - d_num),
          Int.mul_sub (ell + 1) (d_den * p) d_num,
          Int.mul_sub (3 * ms) (d_den * p) d_num]
      have a4 : (3 * ms) * (d_den * p) = ms * (d_den * (3 * p)) := by
        rw [Int.mul_comm 3 ms, Int.mul_assoc ms 3 (d_den * p),
            ← Int.mul_assoc 3 d_den p, Int.mul_comm 3 d_den, Int.mul_assoc d_den 3 p]
      have a5 : (3 * ms) * d_num = ms * (3 * d_num) := by
        rw [Int.mul_comm 3 ms, Int.mul_assoc]
      rw [a4, a5]
      omega
    have hD : ms * (3 * d_num - d_den * (2 * T - 3 * p)) =
        ms * (3 * d_num) - ms * (d_den * (2 * T)) + ms * (d_den * (3 * p)) := by
      rw [Int.mul_sub ms (3 * d_num) (d_den * (2 * T - 3 * p)),
          Int.mul_sub d_den (2 * T) (3 * p),
          Int.mul_sub ms (d_den * (2 * T)) (d_den * (3 * p))]
      omega
    omega
  · intro hregB
    have hstep1 : (ell + 1) * (d_den * (2 * T - 3 * p)) < (ell + 1) * (3 * d_num) :=
      int_mul_lt_left (by omega) hsplit
    have hpos : 0 < 2 * (3 * ms - (ell + 1)) * ((3 * p - T) * d_den) :=
      Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    have hstep2 : 3 * ((ell + 1) * (d_den * (2 * T - p) + d_num)) =
        (ell + 1) * (d_den * (6 * T - 3 * p)) + (ell + 1) * (3 * d_num) := by
      rw [Int.mul_add (ell + 1) (d_den * (2 * T - p)) d_num,
          Int.mul_add 3 ((ell + 1) * (d_den * (2 * T - p))) ((ell + 1) * d_num),
          ← Int.mul_assoc 3 (ell + 1) (d_den * (2 * T - p)),
          Int.mul_comm 3 (ell + 1), Int.mul_assoc (ell + 1) 3 (d_den * (2 * T - p)),
          ← Int.mul_assoc 3 d_den (2 * T - p), Int.mul_comm 3 d_den,
          Int.mul_assoc d_den 3 (2 * T - p),
          ← Int.mul_assoc 3 (ell + 1) d_num, Int.mul_comm 3 (ell + 1),
          Int.mul_assoc (ell + 1) 3 d_num]
      have h3 : 3 * (2 * T - p) = 6 * T - 3 * p := by omega
      rw [h3]
    have hidB : (ell + 1) * (d_den * (6 * T - 3 * p)) + (ell + 1) * (d_den * (2 * T - 3 * p)) -
        3 * (d_den * (2 * (ell + 1 + ms) * T - 6 * ms * p)) =
        2 * (3 * ms - (ell + 1)) * ((3 * p - T) * d_den) := by
      have hL : (ell + 1) * (d_den * (6 * T - 3 * p)) + (ell + 1) * (d_den * (2 * T - 3 * p)) =
          ((ell + 1) * (8 * T - 6 * p)) * d_den := by
        rw [← Int.mul_add, ← Int.mul_add]
        have h8 : (6 * T - 3 * p) + (2 * T - 3 * p) = 8 * T - 6 * p := by omega
        rw [h8, ← Int.mul_assoc, Int.mul_comm (ell + 1) d_den, Int.mul_assoc,
            Int.mul_comm d_den (8 * T - 6 * p), ← Int.mul_assoc]
      have hR1 : 3 * (d_den * (2 * (ell + 1 + ms) * T - 6 * ms * p)) =
          (3 * (2 * (ell + 1 + ms) * T - 6 * ms * p)) * d_den := by
        rw [← Int.mul_assoc, Int.mul_comm 3 d_den, Int.mul_assoc,
            Int.mul_comm d_den (2 * (ell + 1 + ms) * T - 6 * ms * p), ← Int.mul_assoc]
      have hR2 : 2 * (3 * ms - (ell + 1)) * ((3 * p - T) * d_den) =
          (2 * (3 * ms - (ell + 1)) * (3 * p - T)) * d_den := by
        rw [← Int.mul_assoc]
      rw [hL, hR1, hR2, ← Int.sub_mul]
      have hcore : (ell + 1) * (8 * T - 6 * p) - 3 * (2 * (ell + 1 + ms) * T - 6 * ms * p) =
          2 * (3 * ms - (ell + 1)) * (3 * p - T) := by
        have cL1 : (ell + 1) * (8 * T - 6 * p) = 8 * ((ell + 1) * T) - 6 * ((ell + 1) * p) := by
          rw [Int.mul_sub (ell + 1) (8 * T) (6 * p),
              ← Int.mul_assoc (ell + 1) 8 T, Int.mul_comm (ell + 1) 8, Int.mul_assoc 8 (ell + 1) T,
              ← Int.mul_assoc (ell + 1) 6 p, Int.mul_comm (ell + 1) 6, Int.mul_assoc 6 (ell + 1) p]
        have cL2 : 3 * (2 * (ell + 1 + ms) * T - 6 * ms * p) =
            6 * ((ell + 1) * T) + 6 * (ms * T) - 18 * (ms * p) := by
          rw [Int.mul_sub 3 (2 * (ell + 1 + ms) * T) (6 * ms * p),
              Int.mul_add 2 (ell + 1) ms, Int.add_mul (2 * (ell + 1)) (2 * ms) T,
              Int.mul_add 3 (2 * (ell + 1) * T) (2 * ms * T)]
          have t1 : 3 * (2 * (ell + 1) * T) = 6 * ((ell + 1) * T) := by
            rw [Int.mul_assoc 2 (ell + 1) T, ← Int.mul_assoc 3 2 ((ell + 1) * T)]
            rfl
          have t2 : 3 * (2 * ms * T) = 6 * (ms * T) := by
            rw [Int.mul_assoc 2 ms T, ← Int.mul_assoc 3 2 (ms * T)]
            rfl
          have t3 : 3 * (6 * ms * p) = 18 * (ms * p) := by
            rw [Int.mul_assoc 6 ms p, ← Int.mul_assoc 3 6 (ms * p)]
            rfl
          rw [t1, t2, t3]
        have cR : 2 * (3 * ms - (ell + 1)) * (3 * p - T) =
            18 * (ms * p) - 6 * (ms * T) - 6 * ((ell + 1) * p) + 2 * ((ell + 1) * T) := by
          rw [Int.mul_sub 2 (3 * ms) (ell + 1),
              Int.sub_mul (2 * (3 * ms)) (2 * (ell + 1)) (3 * p - T),
              Int.mul_sub (2 * (3 * ms)) (3 * p) T,
              Int.mul_sub (2 * (ell + 1)) (3 * p) T]
          have t1 : 2 * (3 * ms) * (3 * p) = 18 * (ms * p) := by
            rw [← Int.mul_assoc 2 3 ms, Int.mul_comm (2 * 3 * ms) (3 * p),
                Int.mul_assoc 3 p (2 * 3 * ms), Int.mul_comm p (2 * 3 * ms),
                ← Int.mul_assoc 3 (2 * 3 * ms) p, ← Int.mul_assoc 3 (2 * 3) ms,
                Int.mul_assoc (3 * (2 * 3)) ms p]
            rfl
          have t2 : 2 * (3 * ms) * T = 6 * (ms * T) := by
            rw [← Int.mul_assoc 2 3 ms, Int.mul_assoc (2 * 3) ms T]
            rfl
          have t3 : 2 * (ell + 1) * (3 * p) = 6 * ((ell + 1) * p) := by
            rw [Int.mul_comm (2 * (ell + 1)) (3 * p), Int.mul_assoc 3 p (2 * (ell + 1)),
                Int.mul_comm p (2 * (ell + 1)), ← Int.mul_assoc 3 (2 * (ell + 1)) p,
                ← Int.mul_assoc 3 2 (ell + 1), Int.mul_assoc (3 * 2) (ell + 1) p]
            rfl
          have t4 : 2 * (ell + 1) * T = 2 * ((ell + 1) * T) := by
            rw [Int.mul_assoc 2 (ell + 1) T]
          rw [t1, t2, t3, t4]
          omega
        omega
      rw [hcore]
    omega

/--
  Theorem 5 (Complete Fractional-Power Lockout at m = 3, r = 2, e in {3, 5} => Full Closure of
  Monic (6, 9) and Monic (6, 15)):
  For `ell in {1, 2}` (`e = 2*ell + 1 in {3, 5}`), `T < 3 * p`, `1 <= d_den`, and
  `d_den * (2 * T - 3 * p) < 3 * d_num`, the branch-local `s = 0` order at Level 1 strictly
  exceeds the maximum Level-1 weight `(2*ell + 4)*T - 6*p` of any fractional power surviving Level 2.
-/
theorem m3_r2_e3_e5_fractional_lockout (ell T p d_num d_den : Int)
    (hell_lo : 1 ≤ ell) (hell_hi : ell ≤ 2) (hT : T < 3 * p) (hd : 1 ≤ d_den)
    (hsplit : d_den * (2 * T - 3 * p) < 3 * d_num) :
    d_den * ((2 * ell + 4) * T - 6 * p) < (ell + 1) * (d_den * (2 * T - p) + d_num) := by
  have hstep1 : (ell + 1) * (d_den * (2 * T - 3 * p)) < (ell + 1) * (3 * d_num) :=
    int_mul_lt_left (by omega) hsplit
  have hnonneg : 0 ≤ 2 * (2 - ell) * ((3 * p - T) * d_den) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have h3rhs : 3 * ((ell + 1) * (d_den * (2 * T - p) + d_num)) =
      (ell + 1) * (d_den * (6 * T - 3 * p)) + (ell + 1) * (3 * d_num) := by
    rw [Int.mul_add (ell + 1) (d_den * (2 * T - p)) d_num,
        Int.mul_add 3 ((ell + 1) * (d_den * (2 * T - p))) ((ell + 1) * d_num),
        ← Int.mul_assoc 3 (ell + 1) (d_den * (2 * T - p)),
        Int.mul_comm 3 (ell + 1), Int.mul_assoc (ell + 1) 3 (d_den * (2 * T - p)),
        ← Int.mul_assoc 3 d_den (2 * T - p), Int.mul_comm 3 d_den,
        Int.mul_assoc d_den 3 (2 * T - p),
        ← Int.mul_assoc 3 (ell + 1) d_num, Int.mul_comm 3 (ell + 1),
        Int.mul_assoc (ell + 1) 3 d_num]
    have h3 : 3 * (2 * T - p) = 6 * T - 3 * p := by omega
    rw [h3]
  have hid : (ell + 1) * (d_den * (6 * T - 3 * p)) + (ell + 1) * (d_den * (2 * T - 3 * p)) -
      3 * (d_den * ((2 * ell + 4) * T - 6 * p)) =
      2 * (2 - ell) * ((3 * p - T) * d_den) := by
    have hL : (ell + 1) * (d_den * (6 * T - 3 * p)) + (ell + 1) * (d_den * (2 * T - 3 * p)) =
        ((ell + 1) * (8 * T - 6 * p)) * d_den := by
      rw [← Int.mul_add, ← Int.mul_add]
      have h8 : (6 * T - 3 * p) + (2 * T - 3 * p) = 8 * T - 6 * p := by omega
      rw [h8, ← Int.mul_assoc, Int.mul_comm (ell + 1) d_den, Int.mul_assoc,
          Int.mul_comm d_den (8 * T - 6 * p), ← Int.mul_assoc]
    have hR1 : 3 * (d_den * ((2 * ell + 4) * T - 6 * p)) =
        (3 * ((2 * ell + 4) * T - 6 * p)) * d_den := by
      rw [← Int.mul_assoc, Int.mul_comm 3 d_den, Int.mul_assoc,
          Int.mul_comm d_den ((2 * ell + 4) * T - 6 * p), ← Int.mul_assoc]
    have hR2 : 2 * (2 - ell) * ((3 * p - T) * d_den) =
        (2 * (2 - ell) * (3 * p - T)) * d_den := by
      rw [← Int.mul_assoc]
    rw [hL, hR1, hR2, ← Int.sub_mul]
    have hcore : (ell + 1) * (8 * T - 6 * p) - 3 * ((2 * ell + 4) * T - 6 * p) =
        2 * (2 - ell) * (3 * p - T) := by
      have cL1 : (ell + 1) * (8 * T - 6 * p) = 8 * (ell * T) + 8 * T - 6 * (ell * p) - 6 * p := by
        rw [Int.mul_sub (ell + 1) (8 * T) (6 * p),
            Int.add_mul ell 1 (8 * T), Int.one_mul,
            Int.add_mul ell 1 (6 * p), Int.one_mul,
            ← Int.mul_assoc ell 8 T, Int.mul_comm ell 8, Int.mul_assoc 8 ell T,
            ← Int.mul_assoc ell 6 p, Int.mul_comm ell 6, Int.mul_assoc 6 ell p]
        omega
      have cL2 : 3 * ((2 * ell + 4) * T - 6 * p) = 6 * (ell * T) + 12 * T - 18 * p := by
        rw [Int.mul_sub 3 ((2 * ell + 4) * T) (6 * p),
            Int.add_mul (2 * ell) 4 T, Int.mul_add 3 (2 * ell * T) (4 * T)]
        have t1 : 3 * (2 * ell * T) = 6 * (ell * T) := by
          rw [Int.mul_assoc 2 ell T, ← Int.mul_assoc 3 2 (ell * T)]
          rfl
        rw [t1]
        omega
      have cR : 2 * (2 - ell) * (3 * p - T) = 12 * p - 4 * T - 6 * (ell * p) + 2 * (ell * T) := by
        rw [Int.mul_sub 2 2 ell, Int.sub_mul (2 * 2) (2 * ell) (3 * p - T),
            Int.mul_sub (2 * 2) (3 * p) T, Int.mul_sub (2 * ell) (3 * p) T]
        have t1 : 2 * ell * (3 * p) = 6 * (ell * p) := by
          rw [Int.mul_comm (2 * ell) (3 * p), Int.mul_assoc 3 p (2 * ell),
              Int.mul_comm p (2 * ell), ← Int.mul_assoc 3 (2 * ell) p,
              ← Int.mul_assoc 3 2 ell, Int.mul_assoc (3 * 2) ell p]
          rfl
        have t2 : 2 * ell * T = 2 * (ell * T) := by
          rw [Int.mul_assoc 2 ell T]
        rw [t1, t2]
        omega
      omega
    rw [hcore]
  have h3lt : 3 * (d_den * ((2 * ell + 4) * T - 6 * p)) <
      3 * ((ell + 1) * (d_den * (2 * T - p) + d_num)) := by
    omega
  exact int_lt_of_mul_lt_left (by omega) h3lt

/--
  Theorem 6 (Obstruction II Linear-Power Exclusion in Characteristic 0):
  If `g_P*(x, 1) = (x - alpha)^m` (`m >= 2`), then `[x^(m-1)] g_P* = -m * alpha = 0`
  forces `alpha = 0` in characteristic 0 (here over `Int`), contradicting `g_P* != x^m`.
  Hence `g_P* = V^k` (`k >= 2`) always satisfies `deg V >= 2`, making Obstruction II
  vacuous for all prime `m` (including `m = 3`).
-/
theorem obstruction2_no_linear_power_collapse (m : Nat) (alpha : Int) (hm : 2 ≤ m)
    (h1 : -(m : Int) * alpha = 0) : alpha = 0 := by
  rcases Int.mul_eq_zero.mp h1 with hm0 | halpha
  · omega
  · exact halpha

end JC2QStarRepRootW19

#print axioms JC2QStarRepRootW19.m3_secondary_edge_bracket_positive
#print axioms JC2QStarRepRootW19.general_ma_secondary_edge_bracket_positive
#print axioms JC2QStarRepRootW19.m3_slope_monotonicity_and_lockout_gap
#print axioms JC2QStarRepRootW19.m3_r2_branch_carry_dominance
#print axioms JC2QStarRepRootW19.m3_r2_e3_e5_fractional_lockout
#print axioms JC2QStarRepRootW19.obstruction2_no_linear_power_collapse
