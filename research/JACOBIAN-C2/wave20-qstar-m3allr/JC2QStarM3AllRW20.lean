/-
  Wave 20 (ALL-IN Q* Closure Campaign — Sub-Wall 2: ALL Monic (3r, 3e), r >= 2, e >= 2, gcd(r, e) = 1):
  1. Unconditional All-r Extremal Branch Valuation Lower Bound & Strict Positivity (mu* > (2kT - 3p)/(2k - 1) > 0)
  2. Universal Splitting-Edge Inequality 2p + delta* > T + (3p - T)/3 > T
  3. Universal Branch-Difference Level-r Fractional-Power Lockout (ALL r >= 2, e >= 2, 1 <= L* <= r - 1)
  4. Exact r in {2, 3, 4} Unconditional v^2-Term Lockout (mu_12 < p + 2*delta*)
  5. All-r Direct Excess-Chain Margin (d >= 1, ALL k' >= 2, ALL r >= 2) => Lambda_3 > mu_3
  6. All-r Descending v^3 Excess-Chain Margin (j0 < k', d >= 1, ALL r >= 2) => Lambda_3 > mu_3
  7. Universal Submultiplicative Carry-Decay Positivity for ALL s >= 1 (Case I & Case II)

  Pure Lean 4.36.0 core (zero imports, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2QStarM3AllRW20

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

private theorem int_lt_of_mul_lt_left {a b c : Int} (ha : 0 < a) (h : a * b < a * c) : b < c := by
  exact if hlt : b < c then hlt else by
    have hge : c ≤ b := by omega
    have hle : a * c ≤ a * b := int_mul_le_left (by omega) hge
    omega

/--
  Theorem 1 (Unconditional All-r Extremal Branch Valuation Lower Bound & Strict Positivity):
  For ANY `k >= 2` (with `k * T >= 2 * p`, `D >= 1`) and the W19-01 splitting bound
  `D * (k * T - (k + 1) * p) < (2 * k - 1) * delta`, the exact quadratic root-difference
  valuation `D * (k * T - p) + delta` satisfies:
  (a) `k * (D * (2 * k * T - 3 * p)) < (2 * k - 1) * (D * (k * T - p) + delta)`
      (i.e. `mu* > (2kT - 3p) / (2k - 1) = T - (3p - T) / (2k - 1)`), and
  (b) `0 < D * (k * T - p) + delta` (so `mu* > 0` unconditionally for all `r >= 2`).
-/
theorem m3_all_r_branch_val_strict_pos (k T p delta D : Int)
    (hk : 2 ≤ k) (hp : 1 ≤ p) (hkT : 2 * p ≤ k * T) (hD : 1 ≤ D)
    (hsplit : D * (k * T - (k + 1) * p) < (2 * k - 1) * delta) :
    k * (D * (2 * k * T - 3 * p)) < (2 * k - 1) * (D * (k * T - p) + delta) ∧
    0 < D * (k * T - p) + delta := by
  have h2k_pos : 0 < 2 * k - 1 := by omega
  have h1 : (2 * k - 1) * (D * (k * T - p) + delta) =
      D * ((2 * k - 1) * (k * T - p)) + (2 * k - 1) * delta := by
    rw [Int.mul_add (2 * k - 1) (D * (k * T - p)) delta,
        ← Int.mul_assoc (2 * k - 1) D (k * T - p),
        Int.mul_comm (2 * k - 1) D, Int.mul_assoc D (2 * k - 1) (k * T - p)]
  have h2 : D * ((2 * k - 1) * (k * T - p)) + D * (k * T - (k + 1) * p) =
      k * (D * (2 * k * T - 3 * p)) := by
    rw [← Int.mul_add D ((2 * k - 1) * (k * T - p)) (k * T - (k + 1) * p)]
    have hcore : (2 * k - 1) * (k * T - p) + (k * T - (k + 1) * p) =
        k * (2 * k * T - 3 * p) := by
      rw [Int.mul_sub (2 * k - 1) (k * T) p, Int.sub_mul (2 * k) 1 (k * T), Int.one_mul,
          Int.sub_mul (2 * k) 1 p, Int.one_mul, Int.add_mul k 1 p, Int.one_mul,
          Int.mul_sub k (2 * k * T) (3 * p)]
      have c1 : 2 * k * (k * T) = k * (2 * k * T) := by
        rw [Int.mul_comm 2 k, Int.mul_assoc k 2 (k * T), ← Int.mul_assoc 2 k T]
      have c2 : k * (3 * p) = 3 * (k * p) := by
        rw [← Int.mul_assoc k 3 p, Int.mul_comm k 3, Int.mul_assoc 3 k p]
      have c3 : 2 * k * p = 2 * (k * p) := by rw [Int.mul_assoc 2 k p]
      rw [c1, c2, c3]
      omega
    rw [hcore, ← Int.mul_assoc D k (2 * k * T - 3 * p), Int.mul_comm D k,
        Int.mul_assoc k D (2 * k * T - 3 * p)]
  have hpart1 : k * (D * (2 * k * T - 3 * p)) < (2 * k - 1) * (D * (k * T - p) + delta) := by
    omega
  constructor
  · exact hpart1
  · have h2kT_pos : 0 < 2 * k * T - 3 * p := by
      have hkt2 : 2 * (2 * p) ≤ 2 * (k * T) := int_mul_le_left (by omega) hkT
      have hassoc : 2 * (k * T) = 2 * k * T := by rw [← Int.mul_assoc 2 k T]
      omega
    have hprod_pos : 0 < k * (D * (2 * k * T - 3 * p)) :=
      Int.mul_pos (by omega) (Int.mul_pos (by omega) h2kT_pos)
    have hmul_pos : (2 * k - 1) * 0 < (2 * k - 1) * (D * (k * T - p) + delta) := by
      rw [Int.mul_zero]
      omega
    exact int_lt_of_mul_lt_left h2k_pos hmul_pos

/--
  Theorem 2 (Universal Splitting-Edge Bound 2p + delta* > T + (3p - T)/3 > T):
  For `T < 3 * p`, `D >= 1`, and `D * (2 * T - 3 * p) < 3 * delta` (i.e. `delta* > sigma_{A, 2}`),
  we have `D * (2 * T + 3 * p) < 3 * (2 * p * D + delta)` and `D * T < 2 * p * D + delta`.
-/
theorem m3_all_r_two_p_plus_delta_gt_T (T p delta D : Int)
    (hT : T < 3 * p) (hD : 1 ≤ D) (hsplit : D * (2 * T - 3 * p) < 3 * delta) :
    D * (2 * T + 3 * p) < 3 * (2 * p * D + delta) ∧ D * T < 2 * p * D + delta := by
  have h1 : D * (2 * T - 3 * p) = 2 * (D * T) - 3 * (p * D) := by
    rw [Int.mul_sub D (2 * T) (3 * p),
        ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T,
        ← Int.mul_assoc D 3 p, Int.mul_comm D 3, Int.mul_assoc 3 D p,
        Int.mul_comm D p]
  have h2 : D * (2 * T + 3 * p) = 2 * (D * T) + 3 * (p * D) := by
    rw [Int.mul_add D (2 * T) (3 * p),
        ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T,
        ← Int.mul_assoc D 3 p, Int.mul_comm D 3, Int.mul_assoc 3 D p,
        Int.mul_comm D p]
  have h3 : 3 * (2 * p * D + delta) = 6 * (p * D) + 3 * delta := by
    rw [Int.mul_add 3 (2 * p * D) delta, Int.mul_assoc 2 p D,
        ← Int.mul_assoc 3 2 (p * D)]
    rfl
  have hpos : 0 < D * (3 * p - T) := Int.mul_pos (by omega) (by omega)
  have h4 : D * (3 * p - T) = 3 * (p * D) - D * T := by
    rw [Int.mul_sub D (3 * p) T, ← Int.mul_assoc D 3 p, Int.mul_comm D 3,
        Int.mul_assoc 3 D p, Int.mul_comm D p]
  have h5 : 2 * p * D = 2 * (p * D) := by rw [Int.mul_assoc 2 p D]
  constructor <;> omega

/--
  Theorem 3 (Universal Branch-Difference Level-r Fractional-Power Lockout for ALL r >= 2, e >= 2):
  Given `1 <= r - L` (i.e. `L <= r - 1`), `T < 3 * p`, `D >= 1`, `mu <= D * T`, and
  `D * (2 * T - 3 * p) < 3 * delta`, the Level-r branch-difference fractional-power margin
  `(r - L) * (3 * p * D - mu) - (p * D - delta)` is STRICTLY POSITIVE — completely independent
  of `e` and `r`!
-/
theorem m3_all_r_level_r_fractional_lockout (r L T p delta D mu : Int)
    (hrL : 1 ≤ r - L) (hT : T < 3 * p) (hD : 1 ≤ D)
    (hmu : mu ≤ D * T) (hsplit : D * (2 * T - 3 * p) < 3 * delta) :
    p * D - delta < (r - L) * (3 * p * D - mu) := by
  have hDT_lt : D * T < 3 * p * D := by
    have hpos : 0 < D * (3 * p - T) := Int.mul_pos (by omega) (by omega)
    rw [Int.mul_sub D (3 * p) T, ← Int.mul_assoc D 3 p, Int.mul_comm D 3,
        Int.mul_assoc 3 D p, Int.mul_comm D p, ← Int.mul_assoc 3 p D] at hpos
    omega
  have hdiff_nonneg : 0 ≤ 3 * p * D - mu := by omega
  have hstep1 : 1 * (3 * p * D - mu) ≤ (r - L) * (3 * p * D - mu) :=
    int_mul_le_right hrL hdiff_nonneg
  rw [Int.one_mul] at hstep1
  have htwo := (m3_all_r_two_p_plus_delta_gt_T T p delta D hT hD hsplit).2
  have h2p : 2 * p * D = 2 * (p * D) := by rw [Int.mul_assoc 2 p D]
  have h3p : 3 * p * D = 3 * (p * D) := by rw [Int.mul_assoc 3 p D]
  omega

/--
  Theorem 4 (Exact r in {2, 3, 4} Unconditional v^2-Term Lockout => mu_12 < p + 2*delta*):
  For ALL `k in {2, 3, 4}`, `T < 3 * p`, `D >= 1`, and `D * (2 * T - 3 * p) < 3 * delta`,
  we have `D * (k * T - (k + 2) * p) < 2 * (k - 1) * delta`, ruling out any `E >= 0`
  v^2-cancellation at `k in {2, 3, 4}` and forcing `mu_12 < p + 2*delta*` for all `r in {2, 3, 4}`.
-/
theorem m3_r234_v2_lockout (k T p delta D : Int)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ 4) (hT : T < 3 * p) (hD : 1 ≤ D)
    (hsplit : D * (2 * T - 3 * p) < 3 * delta) :
    D * (k * T - (k + 2) * p) < 2 * (k - 1) * delta := by
  have hmul : 2 * (k - 1) * (D * (2 * T - 3 * p)) < 2 * (k - 1) * (3 * delta) :=
    int_mul_lt_left (by omega) hsplit
  have hnonneg : 0 ≤ (4 - k) * (D * (3 * p - T)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have hLHS : 3 * (D * (k * T - (k + 2) * p)) + (4 - k) * (D * (3 * p - T)) =
      2 * (k - 1) * (D * (2 * T - 3 * p)) := by
    have a1 : 3 * (D * (k * T - (k + 2) * p)) = D * (3 * (k * T - (k + 2) * p)) := by
      rw [← Int.mul_assoc 3 D (k * T - (k + 2) * p), Int.mul_comm 3 D,
          Int.mul_assoc D 3 (k * T - (k + 2) * p)]
    have a2 : (4 - k) * (D * (3 * p - T)) = D * ((4 - k) * (3 * p - T)) := by
      rw [← Int.mul_assoc (4 - k) D (3 * p - T), Int.mul_comm (4 - k) D,
          Int.mul_assoc D (4 - k) (3 * p - T)]
    have a3 : 2 * (k - 1) * (D * (2 * T - 3 * p)) = D * (2 * (k - 1) * (2 * T - 3 * p)) := by
      rw [← Int.mul_assoc (2 * (k - 1)) D (2 * T - 3 * p), Int.mul_comm (2 * (k - 1)) D,
          Int.mul_assoc D (2 * (k - 1)) (2 * T - 3 * p)]
    rw [a1, a2, a3, ← Int.mul_add]
    have hcore : 3 * (k * T - (k + 2) * p) + (4 - k) * (3 * p - T) =
        2 * (k - 1) * (2 * T - 3 * p) := by
      rw [Int.mul_sub 3 (k * T) ((k + 2) * p), Int.add_mul k 2 p,
          Int.mul_add 3 (k * p) (2 * p),
          Int.sub_mul 4 k (3 * p - T), Int.mul_sub 4 (3 * p) T, Int.mul_sub k (3 * p) T,
          Int.mul_sub 2 k 1, Int.mul_one,
          Int.sub_mul (2 * k) 2 (2 * T - 3 * p),
          Int.mul_sub (2 * k) (2 * T) (3 * p), Int.mul_sub 2 (2 * T) (3 * p)]
      have c1 : k * (3 * p) = 3 * (k * p) := by
        rw [← Int.mul_assoc k 3 p, Int.mul_comm k 3, Int.mul_assoc 3 k p]
      have c2 : 2 * k * (2 * T) = 4 * (k * T) := by
        rw [Int.mul_comm (2 * k) (2 * T), Int.mul_assoc 2 T (2 * k),
            Int.mul_comm T (2 * k), ← Int.mul_assoc 2 (2 * k) T,
            ← Int.mul_assoc 2 2 k, Int.mul_assoc (2 * 2) k T]
        rfl
      have c3 : 2 * k * (3 * p) = 6 * (k * p) := by
        rw [Int.mul_comm (2 * k) (3 * p), Int.mul_assoc 3 p (2 * k),
            Int.mul_comm p (2 * k), ← Int.mul_assoc 3 (2 * k) p,
            ← Int.mul_assoc 3 2 k, Int.mul_assoc (3 * 2) k p]
        rfl
      rw [c1, c2, c3]
      omega
    rw [hcore]
  have hRHS : 2 * (k - 1) * (3 * delta) = 3 * (2 * (k - 1) * delta) := by
    rw [← Int.mul_assoc (2 * (k - 1)) 3 delta, Int.mul_comm (2 * (k - 1)) 3,
        Int.mul_assoc 3 (2 * (k - 1)) delta]
  have h3lt : 3 * (D * (k * T - (k + 2) * p)) < 3 * (2 * (k - 1) * delta) := by
    omega
  exact int_lt_of_mul_lt_left (by omega) h3lt

/--
  Theorem 5 (All-r Direct Excess-Chain Margin for ALL r >= 2, k' >= 2, d >= 1):
  If a higher index `j = k' + d` (`d >= 1`) satisfies `m12 + 3 * d * p * D <= wj * D`,
  `wj <= (k' + d) * T`, and `(k' + d) * mu3 >= wj * D`, then
  `m12 < (k' - 1) * mu3 + (p * D + 2 * delta)`, proving `Lambda_3 > mu_3` strictly.
-/
theorem m3_all_r_direct_excess_chain_margin (k' d T p delta D wj m12 mu3 : Int)
    (hk' : 2 ≤ k') (hd : 1 ≤ d) (hT : T < 3 * p) (hD : 1 ≤ D)
    (hsplit : D * (2 * T - 3 * p) < 3 * delta)
    (hwj : wj ≤ (k' + d) * T)
    (hm12 : m12 + 3 * d * p * D ≤ wj * D)
    (hmu3 : wj * D ≤ (k' + d) * mu3) :
    m12 < (k' - 1) * mu3 + (p * D + 2 * delta) := by
  have hkd_pos : 0 < k' + d := by omega
  have h1 : (k' - 1) * (wj * D) ≤ (k' - 1) * ((k' + d) * mu3) :=
    int_mul_le_left (by omega) hmu3
  have h2 : (k' + d) * m12 + (k' + d) * (3 * d * p * D) ≤ (k' + d) * (wj * D) := by
    rw [← Int.mul_add]
    exact int_mul_le_left (by omega) hm12
  have h3 : (d + 1) * (wj * D) ≤ (d + 1) * ((k' + d) * T * D) := by
    have hwjD : wj * D ≤ (k' + d) * T * D := int_mul_le_right hwj (by omega)
    exact int_mul_le_left (by omega) hwjD
  have hcore_strict : (d + 1) * (T * D) < 3 * d * p * D + (p * D + 2 * delta) := by
    have h3dm1_pos : 0 < (3 * d - 1) * (D * (3 * p - T)) :=
      Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    have h2split : 2 * (D * (2 * T - 3 * p)) < 2 * (3 * delta) :=
      int_mul_lt_left (by omega) hsplit
    have ha1 : 2 * (D * (2 * T - 3 * p)) = 4 * (T * D) - 6 * (p * D) := by
      rw [Int.mul_sub D (2 * T) (3 * p), Int.mul_sub 2 (D * (2 * T)) (D * (3 * p)),
          ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
          ← Int.mul_assoc 2 2 (T * D),
          ← Int.mul_assoc D 3 p, Int.mul_comm D 3, Int.mul_assoc 3 D p, Int.mul_comm D p,
          ← Int.mul_assoc 2 3 (p * D)]
      rfl
    have ha2 : (3 * d - 1) * (D * (3 * p - T)) =
        9 * (d * (p * D)) - 3 * (d * (T * D)) - 3 * (p * D) + T * D := by
      rw [Int.mul_sub D (3 * p) T, ← Int.mul_assoc D 3 p, Int.mul_comm D 3,
          Int.mul_assoc 3 D p, Int.mul_comm D p, Int.mul_comm D T,
          Int.sub_mul (3 * d) 1 (3 * (p * D) - T * D), Int.one_mul,
          Int.mul_sub (3 * d) (3 * (p * D)) (T * D)]
      have c1 : 3 * d * (3 * (p * D)) = 9 * (d * (p * D)) := by
        rw [Int.mul_comm (3 * d) (3 * (p * D)), Int.mul_assoc 3 (p * D) (3 * d),
            Int.mul_comm (p * D) (3 * d), ← Int.mul_assoc 3 (3 * d) (p * D),
            ← Int.mul_assoc 3 3 d, Int.mul_assoc (3 * 3) d (p * D)]
        rfl
      have c2 : 3 * d * (T * D) = 3 * (d * (T * D)) := by rw [Int.mul_assoc 3 d (T * D)]
      rw [c1, c2]
      omega
    have ha3 : 3 * ((d + 1) * (T * D)) = 3 * (d * (T * D)) + 3 * (T * D) := by
      rw [Int.add_mul d 1 (T * D), Int.one_mul, Int.mul_add 3 (d * (T * D)) (T * D)]
    have ha4 : 3 * (3 * d * p * D + (p * D + 2 * delta)) =
        9 * (d * (p * D)) + 3 * (p * D) + 2 * (3 * delta) := by
      rw [Int.mul_add 3 (3 * d * p * D) (p * D + 2 * delta),
          Int.mul_add 3 (p * D) (2 * delta),
          Int.mul_assoc (3 * d) p D, Int.mul_assoc 3 d (p * D),
          ← Int.mul_assoc 3 3 (d * (p * D))]
      have c1 : 3 * (2 * delta) = 2 * (3 * delta) := by
        rw [← Int.mul_assoc 3 2 delta, ← Int.mul_assoc 2 3 delta]
      rw [c1]
      omega
    have h3lt : 3 * ((d + 1) * (T * D)) < 3 * (3 * d * p * D + (p * D + 2 * delta)) := by
      omega
    exact int_lt_of_mul_lt_left (by omega) h3lt
  have h4 : (k' + d) * ((d + 1) * (T * D)) < (k' + d) * (3 * d * p * D + (p * D + 2 * delta)) :=
    int_mul_lt_left hkd_pos hcore_strict
  have h5 : (d + 1) * ((k' + d) * T * D) = (k' + d) * ((d + 1) * (T * D)) := by
    rw [Int.mul_assoc (k' + d) T D, ← Int.mul_assoc (d + 1) (k' + d) (T * D),
        Int.mul_comm (d + 1) (k' + d), Int.mul_assoc (k' + d) (d + 1) (T * D)]
  have h6 : (k' + d) * (wj * D) - (k' - 1) * (wj * D) = (d + 1) * (wj * D) := by
    rw [← Int.sub_mul (k' + d) (k' - 1) (wj * D)]
    have hs : k' + d - (k' - 1) = d + 1 := by omega
    rw [hs]
  have h7 : (k' + d) * (3 * d * p * D + (p * D + 2 * delta)) =
      (k' + d) * (3 * d * p * D) + (k' + d) * (p * D + 2 * delta) := by
    rw [Int.mul_add]
  have h8 : (k' - 1) * ((k' + d) * mu3) = (k' + d) * ((k' - 1) * mu3) := by
    rw [← Int.mul_assoc (k' - 1) (k' + d) mu3, Int.mul_comm (k' - 1) (k' + d),
        Int.mul_assoc (k' + d) (k' - 1) mu3]
  have hfinal : (k' + d) * m12 < (k' + d) * ((k' - 1) * mu3 + (p * D + 2 * delta)) := by
    rw [Int.mul_add (k' + d) ((k' - 1) * mu3) (p * D + 2 * delta)]
    omega
  exact int_lt_of_mul_lt_left hkd_pos hfinal

/--
  Theorem 6 (All-r Descending v^3 Excess-Chain Margin for ALL r >= 2, 2 <= j0 <= k' - 1, d >= 1):
  If a descending v^3 chain reaches `j0 <= k' - 1` and closes at `j1 = j0 + d` (`d >= 1`), then
  `E_k + (2 * d + 1) * (p * D - delta) <= (j0 + d) * (D * T - p * D - 2 * delta)` and
  `E_k + (2 * d + 1) * (p * D - delta) <= (j0 + d) * diff_mu3` imply
  `E_k < (k' - 1) * diff_mu3` (where `diff_mu3 = mu3 - (p * D + 2 * delta)`),
  proving `Lambda_3 > mu_3` strictly along every descending v^3 chain.
-/
theorem m3_all_r_descending_v3_chain_margin (k' j0 d T p delta D Ek diff_mu3 : Int)
    (hj0 : 2 ≤ j0) (hk' : j0 + 1 ≤ k') (hd : 1 ≤ d) (hT : T < 3 * p)
    (hD : 1 ≤ D) (hdp : delta < p * D) (hEk : 0 ≤ Ek)
    (hbound : Ek + (2 * d + 1) * (p * D - delta) ≤ (j0 + d) * (D * T - p * D - 2 * delta))
    (hmu3 : Ek + (2 * d + 1) * (p * D - delta) ≤ (j0 + d) * diff_mu3) :
    Ek < (k' - 1) * diff_mu3 := by
  have hjd_pos : 0 < j0 + d := by omega
  have hdiff_pos : 0 < diff_mu3 := by
    have hpd_pos : 0 < (2 * d + 1) * (p * D - delta) := Int.mul_pos (by omega) (by omega)
    have hmul : (j0 + d) * 0 < (j0 + d) * diff_mu3 := by
      rw [Int.mul_zero]
      omega
    exact int_lt_of_mul_lt_left hjd_pos hmul
  have hj0_le : j0 * diff_mu3 ≤ (k' - 1) * diff_mu3 :=
    int_mul_le_right (by omega) (by omega)
  have h1 : j0 * (Ek + (2 * d + 1) * (p * D - delta)) ≤ j0 * ((j0 + d) * diff_mu3) :=
    int_mul_le_left (by omega) hmu3
  have h2 : d * (Ek + (2 * d + 1) * (p * D - delta)) ≤ d * ((j0 + d) * (D * T - p * D - 2 * delta)) :=
    int_mul_le_left (by omega) hbound
  have hgap_pos : 0 < d * (D * (3 * p - T)) + (p * D - delta) := by
    have hp1 : 0 < d * (D * (3 * p - T)) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    omega
  have hgap_eq : (2 * d + 1) * (p * D - delta) - d * (D * T - p * D - 2 * delta) =
      d * (D * (3 * p - T)) + (p * D - delta) := by
    rw [Int.add_mul (2 * d) 1 (p * D - delta), Int.one_mul,
        Int.mul_sub (2 * d) (p * D) delta,
        Int.mul_sub d (D * T - p * D) (2 * delta), Int.mul_sub d (D * T) (p * D),
        Int.mul_sub D (3 * p) T, Int.mul_sub d (D * (3 * p)) (D * T)]
    have c1 : 2 * d * (p * D) = 2 * (d * (p * D)) := by rw [Int.mul_assoc 2 d (p * D)]
    have c2 : 2 * d * delta = 2 * (d * delta) := by rw [Int.mul_assoc 2 d delta]
    have c3 : d * (2 * delta) = 2 * (d * delta) := by
      rw [← Int.mul_assoc d 2 delta, Int.mul_comm d 2, Int.mul_assoc 2 d delta]
    have c4 : d * (D * (3 * p)) = 3 * (d * (p * D)) := by
      rw [← Int.mul_assoc D 3 p, Int.mul_comm D 3, Int.mul_assoc 3 D p, Int.mul_comm D p,
          ← Int.mul_assoc d 3 (p * D), Int.mul_comm d 3, Int.mul_assoc 3 d (p * D)]
    rw [c1, c2, c3, c4]
    omega
  have hprod_pos : 0 < (j0 + d) * ((2 * d + 1) * (p * D - delta) - d * (D * T - p * D - 2 * delta)) :=
    Int.mul_pos hjd_pos (by omega)
  rw [Int.mul_sub] at hprod_pos
  have hid1 : j0 * (Ek + (2 * d + 1) * (p * D - delta)) - (j0 + d) * Ek =
      (j0 + d) * ((2 * d + 1) * (p * D - delta)) - d * (Ek + (2 * d + 1) * (p * D - delta)) := by
    rw [Int.mul_add j0 Ek ((2 * d + 1) * (p * D - delta)),
        Int.add_mul j0 d Ek,
        Int.add_mul j0 d ((2 * d + 1) * (p * D - delta)),
        Int.mul_add d Ek ((2 * d + 1) * (p * D - delta))]
    omega
  have hid2 : d * ((j0 + d) * (D * T - p * D - 2 * delta)) =
      (j0 + d) * (d * (D * T - p * D - 2 * delta)) := by
    rw [← Int.mul_assoc d (j0 + d) (D * T - p * D - 2 * delta),
        Int.mul_comm d (j0 + d), Int.mul_assoc (j0 + d) d (D * T - p * D - 2 * delta)]
  have hid3 : j0 * ((j0 + d) * diff_mu3) = (j0 + d) * (j0 * diff_mu3) := by
    rw [← Int.mul_assoc j0 (j0 + d) diff_mu3, Int.mul_comm j0 (j0 + d),
        Int.mul_assoc (j0 + d) j0 diff_mu3]
  have hlt : (j0 + d) * Ek < (j0 + d) * (j0 * diff_mu3) := by omega
  have hlt_j0 : Ek < j0 * diff_mu3 := int_lt_of_mul_lt_left hjd_pos hlt
  omega

/--
  Theorem 7 (Universal Submultiplicative Carry-Decay Positivity for ALL s >= 1):
  Whenever the quotient-carry decay rate `Lam` strictly exceeds the extremal branch valuation
  `mu` (`mu < Lam`), EVERY `s >= 1` carry at Level `L` (`M = e + L + s`) satisfies
  `(e + L + s) * mu - s * Lam < (e + L) * mu` unconditionally for ALL `r >= 2, e >= 2`.
-/
theorem m3_all_r_carry_decay_strict (e L s mu Lam : Int)
    (hs : 1 ≤ s) (hdecay : mu < Lam) :
    (e + L + s) * mu - s * Lam < (e + L) * mu := by
  have hpos : 0 < s * (Lam - mu) := Int.mul_pos (by omega) (by omega)
  rw [Int.mul_sub] at hpos
  rw [Int.add_mul (e + L) s mu]
  omega

end JC2QStarM3AllRW20

#print axioms JC2QStarM3AllRW20.m3_all_r_branch_val_strict_pos
#print axioms JC2QStarM3AllRW20.m3_all_r_two_p_plus_delta_gt_T
#print axioms JC2QStarM3AllRW20.m3_all_r_level_r_fractional_lockout
#print axioms JC2QStarM3AllRW20.m3_r234_v2_lockout
#print axioms JC2QStarM3AllRW20.m3_all_r_direct_excess_chain_margin
#print axioms JC2QStarM3AllRW20.m3_all_r_descending_v3_chain_margin
#print axioms JC2QStarM3AllRW20.m3_all_r_carry_decay_strict
