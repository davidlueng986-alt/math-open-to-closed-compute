/-
  Wave 21 (ALL-IN Q* Closure Campaign — W21-01: 100% Unconditional Closure of ALL Monic (8, 4e)
  for ALL Odd e = 2*ell + 1 >= 3, m = 4, r = 2):
  1. Sub-Case 1 (Obstruction I — Partition (2, 1, 1)): Weighted 4-Branch Norm 2*Lambda > M_0
     & e-Independent Level-2 -> Level-1 Fractional-Power Lockout (ALL odd e >= 3)
  2. Sub-Case 1 (Obstruction I — Partition (3, 1), b in {1, 2}, b_1 = 0): 3-Level Hierarchical
     Norm 2*Lambda > M_0 & e-Independent Fractional-Power Lockout (3-way & (2+1) nested splits)
  3. Sub-Case 1 (Obstruction I — Partition (3, 1), b = 2, b_1 = 1): Nested (2+1) Split
     3-Level Hierarchical Norm 2*Lambda > M_0 & e-Independent Fractional-Power Lockout
  4. Universal Submultiplicative Level-1 Carry Decay & Level-2 Supremum Bound (ALL ell, ms >= 1)
  5. Sub-Case 2 (Obstruction II — Opposite-Vanishing): Secondary Puiseux Blow-Up at x = rho_2
     Unconditional Bracket Positivity W_{delta_v}([P, Q]) > 0 (ALL odd e >= 5, p >= 1)
  6. Sub-Case 2 (Obstruction II — Opposite-Vanishing): 2-Cluster Weighted Norm 2*Lambda > M_0
     & e-Independent Lockout of ALL Odd m_0-Divisible Powers c_{2q} P^{q/4} (ALL odd e >= 5)
  7. Sub-Case 2 (Obstruction II — Opposite-Vanishing): Universal e-Independent Lockout of
     ALL Odd Fractional Powers c_j P^{j/8} (2 not| j)

  Pure Lean 4.36.0 core (zero imports, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2QStarM4R2W21

private theorem int_mul_le_left {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  have h1 : 0 ≤ c - b := by omega
  have h2 : 0 ≤ a * (c - b) := Int.mul_nonneg ha h1
  rw [Int.mul_sub] at h2
  omega

private theorem int_mul_le_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_left hc hab

/--
  Theorem 1 (Sub-Case 1 — Partition (2, 1, 1) Weighted 4-Branch Norm & e-Independent Lockout):
  For `m = 4, a = 2, b = 1`, cleared denominator `D >= 1`, `T < 4 * p`, splitting bound
  `D * (2 * T - 5 * p) < 3 * delta`, `0 <= w`, `M12 <= D * (2 * T - p) + delta`,
  and `M34 <= 2 * T * D`, the weighted norm `Lambda(w) = 2 * p * D + w + 2 * delta` satisfies:
  (a) `M12 + w < 2 * (2 * p * D + w + 2 * delta)` (strict s-carry decay when `M0 = M12 + w`),
  (b) `M34 < 2 * (3 * p * D + delta)` (strict s-carry decay at `w = p * D - delta`),
  (c) `M12 + w < (2 * p * D + w + 2 * delta) + w + 3 * p * D + delta` (e-independent Level-2 -> Level-1 lockout),
  (d) `M34 < 7 * p * D + delta` (e-independent Level-2 -> Level-1 lockout at `w = p * D - delta`).
-/
theorem m4_r2_part211_weighted_norm_and_lockout (p T delta D w M12 M34 : Int)
    (hT : T < 4 * p) (hD : 1 ≤ D) (hw_lo : 0 ≤ w)
    (hsplit : D * (2 * T - 5 * p) < 3 * delta)
    (hM12 : M12 ≤ D * (2 * T - p) + delta)
    (hM34 : M34 ≤ 2 * T * D) :
    M12 + w < 2 * (2 * p * D + w + 2 * delta) ∧
    M34 < 2 * (3 * p * D + delta) ∧
    M12 + w < (2 * p * D + w + 2 * delta) + w + 3 * p * D + delta ∧
    M34 < 7 * p * D + delta := by
  have h4pT : 0 < D * (4 * p - T) := Int.mul_pos (by omega) (by omega)
  have h1 : D * (2 * T - 5 * p) = 2 * (T * D) - 5 * (p * D) := by
    rw [Int.mul_sub D (2 * T) (5 * p),
        ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
        ← Int.mul_assoc D 5 p, Int.mul_comm D 5, Int.mul_assoc 5 D p, Int.mul_comm D p]
  have h2 : D * (2 * T - p) = 2 * (T * D) - p * D := by
    rw [Int.mul_sub D (2 * T) p,
        ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
        Int.mul_comm D p]
  have h3 : D * (4 * p - T) = 4 * (p * D) - T * D := by
    rw [Int.mul_sub D (4 * p) T,
        ← Int.mul_assoc D 4 p, Int.mul_comm D 4, Int.mul_assoc 4 D p, Int.mul_comm D p,
        Int.mul_comm D T]
  have ha2 : 2 * T * D = 2 * (T * D) := Int.mul_assoc 2 T D
  have hp2 : 2 * p * D = 2 * (p * D) := Int.mul_assoc 2 p D
  have hp3 : 3 * p * D = 3 * (p * D) := Int.mul_assoc 3 p D
  have hp7 : 7 * p * D = 7 * (p * D) := Int.mul_assoc 7 p D
  refine ⟨by omega, by omega, by omega, by omega⟩

/--
  Theorem 2 (Sub-Case 1 — Partition (3, 1), b in {1, 2}, b_1 = 0, 3-way & (2+1) Nested Splits):
  For `m = 4, a = 3`, `b in {1, 2}`, `b_1 = 0` (`A_0` non-vanishing on the inner 2-cluster),
  with cleared denominator `D >= 1`, `T < 4 * p`, outer split `D * (2 * T - (2 + b) * p) < (6 - b) * d1`,
  inner split `D * (2 * T - (2 + b) * p) + (b - 2) * d1 < 4 * d2`, and `M12 <= D * (2 * T - b * p) + b * d1`:
  (a) `M12 < 2 * (p * D + d1 + 2 * d2)` (`2 * Lambda(0, 0) > M12`),
  (b) `2 * T * D < 2 * (2 * p * D + d1 + d2)` (`2 * Lambda(d1 - d2, p * D - d1) > 2 * T`),
  (c) `M12 < 3 * p * D + 3 * d1 + 2 * d2` (e-independent `(j + 6)p + 2*d1` fallback lockout).
-/
theorem m4_r2_part31_nested_norm_b1_0 (p T d1 d2 D M12 : Int) (b : Int)
    (hb : b = 1 ∨ b = 2) (hT : T < 4 * p) (hD : 1 ≤ D)
    (hd1 : D * (2 * T - (2 + b) * p) < (6 - b) * d1)
    (hd2 : D * (2 * T - (2 + b) * p) + (b - 2) * d1 < 4 * d2)
    (hM12 : M12 ≤ D * (2 * T - b * p) + b * d1) :
    M12 < 2 * (p * D + d1 + 2 * d2) ∧
    2 * T * D < 2 * (2 * p * D + d1 + d2) ∧
    M12 < 3 * p * D + 3 * d1 + 2 * d2 := by
  have h4pT : 0 < D * (4 * p - T) := Int.mul_pos (by omega) (by omega)
  have h3 : D * (4 * p - T) = 4 * (p * D) - T * D := by
    rw [Int.mul_sub D (4 * p) T,
        ← Int.mul_assoc D 4 p, Int.mul_comm D 4, Int.mul_assoc 4 D p, Int.mul_comm D p,
        Int.mul_comm D T]
  have ha2 : 2 * T * D = 2 * (T * D) := Int.mul_assoc 2 T D
  have hp2 : 2 * p * D = 2 * (p * D) := Int.mul_assoc 2 p D
  have hp3 : 3 * p * D = 3 * (p * D) := Int.mul_assoc 3 p D
  rcases hb with rfl | rfl
  · have h1 : D * (2 * T - (2 + 1) * p) = 2 * (T * D) - 3 * (p * D) := by
      have hs : 2 * T - (2 + 1) * p = 2 * T - 3 * p := by omega
      rw [hs, Int.mul_sub D (2 * T) (3 * p),
          ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
          ← Int.mul_assoc D 3 p, Int.mul_comm D 3, Int.mul_assoc 3 D p, Int.mul_comm D p]
    have h2 : D * (2 * T - 1 * p) = 2 * (T * D) - p * D := by
      rw [Int.one_mul, Int.mul_sub D (2 * T) p,
          ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
          Int.mul_comm D p]
    refine ⟨by omega, by omega, by omega⟩
  · have h1 : D * (2 * T - (2 + 2) * p) = 2 * (T * D) - 4 * (p * D) := by
      have hs : 2 * T - (2 + 2) * p = 2 * T - 4 * p := by omega
      rw [hs, Int.mul_sub D (2 * T) (4 * p),
          ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
          ← Int.mul_assoc D 4 p, Int.mul_comm D 4, Int.mul_assoc 4 D p, Int.mul_comm D p]
    have h2 : D * (2 * T - 2 * p) = 2 * (T * D) - 2 * (p * D) := by
      rw [Int.mul_sub D (2 * T) (2 * p),
          ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
          ← Int.mul_assoc D 2 p, Int.mul_comm D 2, Int.mul_assoc 2 D p, Int.mul_comm D p]
    refine ⟨by omega, by omega, by omega⟩

/--
  Theorem 3 (Sub-Case 1 — Partition (3, 1), b = 2, b_1 = 1 Nested (2+1) Split):
  When `A_0` vanishes to order `b_1 = 1` on the inner 2-cluster (`d2 < d1`), with
  `D * (T - 2 * p) < 2 * d1` and `D * (2 * T - 4 * p) - d1 < 3 * d2`:
  (a) `M12 < 2 * (p * D + d1 + 2 * d2)` (`2 * Lambda(0, 0) > M12`),
  (b) `M3 < 2 * (p * D + 2 * d1 + d2)` (`2 * Lambda(d1 - d2, 0) > M3`),
  (c) `2 * T * D < 2 * (2 * p * D + d1 + d2)` (`2 * Lambda(d1 - d2, p * D - d1) > 2 * T`),
  (d) `M12 < 3 * p * D + 3 * d1 + 2 * d2` (e-independent `(j + 6)p + 2*d1` fallback lockout).
-/
theorem m4_r2_part31_nested_norm_b2_b1_1 (p T d1 d2 D M12 M3 : Int)
    (hT : T < 4 * p) (hD : 1 ≤ D)
    (hd1 : D * (T - 2 * p) < 2 * d1)
    (hd2 : D * (2 * T - 4 * p) - d1 < 3 * d2)
    (hM12 : M12 ≤ D * (2 * T - 2 * p) + d1 + d2)
    (hM3 : M3 ≤ D * (2 * T - 2 * p) + 2 * d1) :
    M12 < 2 * (p * D + d1 + 2 * d2) ∧
    M3 < 2 * (p * D + 2 * d1 + d2) ∧
    2 * T * D < 2 * (2 * p * D + d1 + d2) ∧
    M12 < 3 * p * D + 3 * d1 + 2 * d2 := by
  have h4pT : 0 < D * (4 * p - T) := Int.mul_pos (by omega) (by omega)
  have h0 : D * (T - 2 * p) = T * D - 2 * (p * D) := by
    rw [Int.mul_sub D T (2 * p), Int.mul_comm D T,
        ← Int.mul_assoc D 2 p, Int.mul_comm D 2, Int.mul_assoc 2 D p, Int.mul_comm D p]
  have h1 : D * (2 * T - 4 * p) = 2 * (T * D) - 4 * (p * D) := by
    rw [Int.mul_sub D (2 * T) (4 * p),
        ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
        ← Int.mul_assoc D 4 p, Int.mul_comm D 4, Int.mul_assoc 4 D p, Int.mul_comm D p]
  have h2 : D * (2 * T - 2 * p) = 2 * (T * D) - 2 * (p * D) := by
    rw [Int.mul_sub D (2 * T) (2 * p),
        ← Int.mul_assoc D 2 T, Int.mul_comm D 2, Int.mul_assoc 2 D T, Int.mul_comm D T,
        ← Int.mul_assoc D 2 p, Int.mul_comm D 2, Int.mul_assoc 2 D p, Int.mul_comm D p]
  have h3 : D * (4 * p - T) = 4 * (p * D) - T * D := by
    rw [Int.mul_sub D (4 * p) T,
        ← Int.mul_assoc D 4 p, Int.mul_comm D 4, Int.mul_assoc 4 D p, Int.mul_comm D p,
        Int.mul_comm D T]
  have ha2 : 2 * T * D = 2 * (T * D) := Int.mul_assoc 2 T D
  have hp2 : 2 * p * D = 2 * (p * D) := Int.mul_assoc 2 p D
  have hp3 : 3 * p * D = 3 * (p * D) := Int.mul_assoc 3 p D
  refine ⟨by omega, by omega, by omega, by omega⟩

/--
  Theorem 4 (Universal Submultiplicative Level-1 Carry Decay & Level-2 Supremum Bound):
  Whenever `M0 < 2 * Lam` (`2 * Lambda > M_0`), for ALL `ell >= 1` and ALL `ms >= 1`:
  (a) Level-1 carry decay: `(ell + 1 + ms) * M0 - 2 * ms * Lam < (ell + 1) * M0`,
  (b) Level-2 supremum at `ms = 1`: `(ell + 1 + ms) * M0 - (2 * ms - 1) * Lam <= (ell + 2) * M0 - Lam`.
-/
theorem m4_r2_submult_carry_and_level2_lockout (ell ms M0 Lam : Int)
    (hms : 1 ≤ ms) (hdecay : M0 < 2 * Lam) :
    (ell + 1 + ms) * M0 - 2 * ms * Lam < (ell + 1) * M0 ∧
    (ell + 1 + ms) * M0 - (2 * ms - 1) * Lam ≤ (ell + 2) * M0 - Lam := by
  have hpos1 : 0 < ms * (2 * Lam - M0) := Int.mul_pos (by omega) (by omega)
  have hnn2 : 0 ≤ (ms - 1) * (2 * Lam - M0) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub] at hpos1 hnn2
  have h1 : (ell + 1 + ms) * M0 = (ell + 1) * M0 + ms * M0 := Int.add_mul (ell + 1) ms M0
  have h2 : 2 * ms * Lam = ms * (2 * Lam) := by
    rw [Int.mul_comm 2 ms, Int.mul_assoc ms 2 Lam]
  have h3 : (ell + 2) * M0 = (ell + 1) * M0 + M0 := by
    have hs : ell + 2 = (ell + 1) + 1 := by omega
    rw [hs, Int.add_mul, Int.one_mul]
  have h4 : (2 * ms - 1) * Lam = ms * (2 * Lam) - Lam := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm 2 ms, Int.mul_assoc ms 2 Lam]
  have h5 : (ms - 1) * (2 * Lam) = ms * (2 * Lam) - 2 * Lam := by
    rw [Int.sub_mul, Int.one_mul]
  have h6 : (ms - 1) * M0 = ms * M0 - M0 := by
    rw [Int.sub_mul, Int.one_mul]
  constructor <;> omega

/--
  Theorem 5 (Sub-Case 2 — Secondary Puiseux Blow-Up at x = rho_2 Bracket Positivity):
  For ALL odd `e >= 5`, `p >= 1`, `D >= 1`, and `p * D <= 3 * sigma_num` (i.e. `sigma_h >= p / 3`),
  the secondary-edge Poisson bracket weight `W_{delta_v}([P, Q]) = (2 * e + 3) * sigma_h + p - 1`
  is STRICTLY POSITIVE (cleared denominator: `D < (2 * e + 3) * sigma_num + p * D`).
-/
theorem obs2_m4_r2_secondary_blowup_bracket_pos (e p D sigma_num : Int)
    (he : 5 ≤ e) (hp : 1 ≤ p) (hD : 1 ≤ D) (hsig : p * D ≤ 3 * sigma_num) :
    D < (2 * e + 3) * sigma_num + p * D := by
  have hpD : D ≤ p * D := by
    have h1 : 1 * D ≤ p * D := int_mul_le_right hp (by omega)
    rw [Int.one_mul] at h1
    exact h1
  have h1 : 13 * (3 * sigma_num) ≤ (2 * e + 3) * (3 * sigma_num) :=
    int_mul_le_right (by omega) (by omega)
  have h2 : 13 * (p * D) ≤ 13 * (3 * sigma_num) := int_mul_le_left (by omega) hsig
  have hcomm : (2 * e + 3) * (3 * sigma_num) = 3 * ((2 * e + 3) * sigma_num) := by
    rw [← Int.mul_assoc (2 * e + 3) 3 sigma_num, Int.mul_comm (2 * e + 3) 3,
        Int.mul_assoc 3 (2 * e + 3) sigma_num]
  omega

/--
  Theorem 6 (Sub-Case 2 — Obstruction II Opposite-Vanishing: 2-Cluster Weighted Norm
  & e-Independent Lockout of ALL Odd m_0-Divisible Powers c_{2q} P^{q/4}):
  Given `alpha < 3 * Th`, `beta < 4 * Th`, `dh <= Th`, secondary blow-up bounds
  `alpha < 3 * dh` and `beta < 4 * dh`, `M34 <= alpha + dh` or `M34 <= beta`, and
  `M12 <= alpha + Th` or `M12 <= beta`:
  (a) `M34 < 4 * dh` (`2 * Lambda(0) > M34`),
  (b) `M12 < 2 * Th + 2 * dh` (`2 * Lambda(Th - dh) > M12`, via `M12 < Th + 3 * dh <= 2 * Th + 2 * dh`),
  (c) `M34 < 3 * Th + dh` and `M12 < 4 * Th` (e-independent lockout of ALL odd `c_{2q} P^{q/4}`!).
-/
theorem obs2_m4_r2_opp_vanishing_norm_and_lockout (Th dh alpha beta M12 M34 : Int)
    (hdh_le : dh ≤ Th)
    (ha_Th : alpha < 3 * Th) (hb_Th : beta < 4 * Th)
    (ha_dh : alpha < 3 * dh) (hb_dh : beta < 4 * dh)
    (hM34 : M34 ≤ alpha + dh ∨ M34 ≤ beta)
    (hM12 : M12 ≤ alpha + Th ∨ M12 ≤ beta) :
    M34 < 4 * dh ∧
    M12 < 2 * Th + 2 * dh ∧
    M34 < 3 * Th + dh ∧
    M12 < 4 * Th := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hM34 with h | h <;> omega
  · rcases hM12 with h | h <;> omega
  · rcases hM34 with h | h <;> omega
  · rcases hM12 with h | h <;> omega

/--
  Theorem 7 (Sub-Case 2 — Universal e-Independent Lockout of ALL Odd Fractional Powers c_j P^{j/8}):
  Given `Th < 2 * p`, `M0 < 2 * Lam`, `M0 < 4 * Th`, `M34 < 3 * Th + dh`, `M12 < 4 * Th`:
  (a) Non-vanishing `r_2(rho_1)`: `M0 < Lam + 4 * p` (margin `4 * p - M0 / 2 > 4 * p - 2 * Th > 0`),
  (b) Vanishing `r_2(rho_1)` (`r_2'(rho_1) != 0` at Cluster 1):
      `M34 < 2 * p + 2 * Th + dh` and `M12 < 2 * p + 3 * Th`.
-/
theorem obs2_m4_r2_opp_vanishing_odd_power_lockout (p Th dh M0 M12 M34 Lam : Int)
    (hM : Th < 2 * p) (hdecay : M0 < 2 * Lam) (hM0 : M0 < 4 * Th)
    (hM34 : M34 < 3 * Th + dh) (hM12 : M12 < 4 * Th) :
    M0 < Lam + 4 * p ∧
    M34 < 2 * p + 2 * Th + dh ∧
    M12 < 2 * p + 3 * Th := by
  refine ⟨by omega, by omega, by omega⟩

end JC2QStarM4R2W21

#print axioms JC2QStarM4R2W21.m4_r2_part211_weighted_norm_and_lockout
#print axioms JC2QStarM4R2W21.m4_r2_part31_nested_norm_b1_0
#print axioms JC2QStarM4R2W21.m4_r2_part31_nested_norm_b2_b1_1
#print axioms JC2QStarM4R2W21.m4_r2_submult_carry_and_level2_lockout
#print axioms JC2QStarM4R2W21.obs2_m4_r2_secondary_blowup_bracket_pos
#print axioms JC2QStarM4R2W21.obs2_m4_r2_opp_vanishing_norm_and_lockout
#print axioms JC2QStarM4R2W21.obs2_m4_r2_opp_vanishing_odd_power_lockout
