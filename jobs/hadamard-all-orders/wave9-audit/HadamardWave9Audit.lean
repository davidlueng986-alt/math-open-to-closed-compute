/-!
# Hadamard Conjecture (JSP-000013) — Wave 9 Machine-Checked Audit

Pure Lean 4.36.0 core formalization (`-DwarningAsError=true`, complete proofs, standard/empty
axioms only, zero Mathlib imports) of the 4 exact theorem families proved in Wave 12:
1. Singer `r = 7`, `(3, 24, 24, 24)` `O_{Q(sqrt(-7))}` Norm Obstruction:
   For all integers `a, b`, `a^2 + 7*b^2 ≠ 560` (`4 * 140`), `a^2 + 7*b^2 ≠ 1120` (`4 * 280`),
   and `a^2 + 7*b^2 ≠ 1456` (`4 * 364`), proved via mod-25 descent (`v_5 = 1`) and mod-169 descent (`v_13 = 1`).
2. Mod-`p` to `Z` Collapse Theorem for 4-Circulant Self-Dual `{±1}`-Codes:
   For any `P : Int` and `p ≥ 1`, if `4 * p ∣ P` and `-4 * p < P < 4 * p`, then `P = 0`
   (plus the `4t + 2` separation: if `P % 4 = 2`, then `P ≠ 0`).
3. 4-Point Quadruple-Profile Universal Feasibility:
   For any `m ≥ 2`, the Hall-set integer distribution (`1` entry of `m - 2`, `2*m - 1` entries of `+1`,
   `2*m - 3` entries of `-1`, total `4*m - 3` entries) satisfies exact sum `m` and exact sum of squares `m^2`.
4. Uniform Bordered `BH(2t, 4)` Obstructions:
   (a) For `b ≥ 4`, `t ≥ 3`, `b ≤ t`, and `v = 2*t - b`, `2*t - b*v < 0`;
   (b) For `b = 2` and odd `t`, `(2*t - 2) % 4 = 0` while `(2*t) % 4 = 2 ≠ 0`.
-/

namespace HadamardWave9Audit

/-! ### Part 1: Singer `r = 7`, `(3, 24, 24, 24)` `O_{Q(sqrt(-7))}` Norm Obstruction -/

private theorem sq_mod_decomp_5 (z : Int) :
    ∃ k : Int, z * z = 5 * k + (z % 5) * (z % 5) := by
  have hq : z = 5 * (z / 5) + z % 5 := by omega
  refine ⟨5 * ((z / 5) * (z / 5)) + 2 * ((z / 5) * (z % 5)), ?_⟩
  conv => lhs; rw [hq]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : (5 * (z / 5)) * (5 * (z / 5)) = 5 * (5 * ((z / 5) * (z / 5))) := by
    rw [Int.mul_assoc 5 (z / 5) (5 * (z / 5)), Int.mul_left_comm (z / 5) 5 (z / 5)]
  have h2 : (5 * (z / 5)) * (z % 5) = 5 * ((z / 5) * (z % 5)) := Int.mul_assoc 5 (z / 5) (z % 5)
  have h3 : (z % 5) * (5 * (z / 5)) = 5 * ((z / 5) * (z % 5)) := by
    rw [Int.mul_comm (z % 5) (5 * (z / 5)), Int.mul_assoc]
  rw [h1, h2, h3, Int.mul_add]
  have h4 : 5 * (2 * ((z / 5) * (z % 5))) = 2 * (5 * ((z / 5) * (z % 5))) :=
    Int.mul_left_comm 5 2 ((z / 5) * (z % 5))
  rw [h4]
  omega

private theorem sq_mod_decomp_13 (z : Int) :
    ∃ k : Int, z * z = 13 * k + (z % 13) * (z % 13) := by
  have hq : z = 13 * (z / 13) + z % 13 := by omega
  refine ⟨13 * ((z / 13) * (z / 13)) + 2 * ((z / 13) * (z % 13)), ?_⟩
  conv => lhs; rw [hq]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : (13 * (z / 13)) * (13 * (z / 13)) = 13 * (13 * ((z / 13) * (z / 13))) := by
    rw [Int.mul_assoc 13 (z / 13) (13 * (z / 13)), Int.mul_left_comm (z / 13) 13 (z / 13)]
  have h2 : (13 * (z / 13)) * (z % 13) = 13 * ((z / 13) * (z % 13)) := Int.mul_assoc 13 (z / 13) (z % 13)
  have h3 : (z % 13) * (13 * (z / 13)) = 13 * ((z / 13) * (z % 13)) := by
    rw [Int.mul_comm (z % 13) (13 * (z / 13)), Int.mul_assoc]
  rw [h1, h2, h3, Int.mul_add]
  have h4 : 13 * (2 * ((z / 13) * (z % 13))) = 2 * (13 * ((z / 13) * (z % 13))) :=
    Int.mul_left_comm 13 2 ((z / 13) * (z % 13))
  rw [h4]
  omega

private theorem mul_const_sq (c u : Int) : (c * u) * (c * u) = (c * c) * (u * u) := by
  calc (c * u) * (c * u)
      = c * (u * (c * u)) := Int.mul_assoc c u (c * u)
    _ = c * (c * (u * u)) := by rw [Int.mul_left_comm u c u]
    _ = (c * c) * (u * u) := (Int.mul_assoc c c (u * u)).symm

/-- Theorem 1a: Mod-5 to mod-25 descent for `a^2 + 7*b^2`:
since `-7` is a quadratic non-residue mod `5`, `5 ∣ (a^2 + 7*b^2)` forces `5 ∣ a`, `5 ∣ b`,
and hence `25 ∣ (a^2 + 7*b^2)`. -/
theorem norm_q_sqrt_neg7_mod5_div25 (a b : Int)
    (h5 : (a * a + 7 * (b * b)) % 5 = 0) :
    a % 5 = 0 ∧ b % 5 = 0 ∧ (a * a + 7 * (b * b)) % 25 = 0 := by
  rcases sq_mod_decomp_5 a with ⟨ka, hka⟩
  rcases sq_mod_decomp_5 b with ⟨kb, hkb⟩
  have hrem : ((a % 5) * (a % 5) + 7 * ((b % 5) * (b % 5))) % 5 = 0 := by
    rw [hka, hkb] at h5
    omega
  have ha_cases : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb_cases : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hab0 : a % 5 = 0 ∧ b % 5 = 0 := by
    rcases ha_cases with ha | ha | ha | ha | ha <;>
    rcases hb_cases with hb | hb | hb | hb | hb <;>
    (rw [ha, hb] at hrem; omega)
  have ha5 : a = 5 * (a / 5) := by omega
  have hb5 : b = 5 * (b / 5) := by omega
  have hasq : a * a = 25 * ((a / 5) * (a / 5)) := by
    conv => lhs; rw [ha5]
    exact mul_const_sq 5 (a / 5)
  have hbsq : b * b = 25 * ((b / 5) * (b / 5)) := by
    conv => lhs; rw [hb5]
    exact mul_const_sq 5 (b / 5)
  refine ⟨hab0.1, hab0.2, ?_⟩
  rw [hasq, hbsq]
  omega

/-- Theorem 1b: For all integers `a, b`, `a^2 + 7*b^2 ≠ 560` (`4 * 140`, since `v_5(560) = 1`). -/
theorem singer_r7_norm_obstruction_560 (a b : Int) :
    a * a + 7 * (b * b) ≠ 560 := by
  intro h
  have h5 : (a * a + 7 * (b * b)) % 5 = 0 := by omega
  have h25 := (norm_q_sqrt_neg7_mod5_div25 a b h5).2.2
  omega

/-- Theorem 1c: For all integers `a, b`, `a^2 + 7*b^2 ≠ 1120` (`4 * 280`, since `v_5(1120) = 1`). -/
theorem singer_r7_norm_obstruction_1120 (a b : Int) :
    a * a + 7 * (b * b) ≠ 1120 := by
  intro h
  have h5 : (a * a + 7 * (b * b)) % 5 = 0 := by omega
  have h25 := (norm_q_sqrt_neg7_mod5_div25 a b h5).2.2
  omega

/-- Theorem 1d: Mod-13 to mod-169 descent for `a^2 + 7*b^2`:
since `-7` is a quadratic non-residue mod `13`, `13 ∣ (a^2 + 7*b^2)` forces `13 ∣ a`, `13 ∣ b`,
and hence `169 ∣ (a^2 + 7*b^2)`. -/
theorem norm_q_sqrt_neg7_mod13_div169 (a b : Int)
    (h13 : (a * a + 7 * (b * b)) % 13 = 0) :
    a % 13 = 0 ∧ b % 13 = 0 ∧ (a * a + 7 * (b * b)) % 169 = 0 := by
  rcases sq_mod_decomp_13 a with ⟨ka, hka⟩
  rcases sq_mod_decomp_13 b with ⟨kb, hkb⟩
  have hrem : ((a % 13) * (a % 13) + 7 * ((b % 13) * (b % 13))) % 13 = 0 := by
    rw [hka, hkb] at h13
    omega
  have ha_sq :
      (a % 13 = 0 ∧ ((a % 13) * (a % 13)) % 13 = 0) ∨
      ((a % 13) * (a % 13)) % 13 = 1 ∨
      ((a % 13) * (a % 13)) % 13 = 3 ∨
      ((a % 13) * (a % 13)) % 13 = 4 ∨
      ((a % 13) * (a % 13)) % 13 = 9 ∨
      ((a % 13) * (a % 13)) % 13 = 10 ∨
      ((a % 13) * (a % 13)) % 13 = 12 := by
    have hc :
        a % 13 = 0 ∨ a % 13 = 1 ∨ a % 13 = 2 ∨ a % 13 = 3 ∨ a % 13 = 4 ∨
        a % 13 = 5 ∨ a % 13 = 6 ∨ a % 13 = 7 ∨ a % 13 = 8 ∨ a % 13 = 9 ∨
        a % 13 = 10 ∨ a % 13 = 11 ∨ a % 13 = 12 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; omega)
  have hb_sq :
      (b % 13 = 0 ∧ (7 * ((b % 13) * (b % 13))) % 13 = 0) ∨
      (7 * ((b % 13) * (b % 13))) % 13 = 2 ∨
      (7 * ((b % 13) * (b % 13))) % 13 = 5 ∨
      (7 * ((b % 13) * (b % 13))) % 13 = 6 ∨
      (7 * ((b % 13) * (b % 13))) % 13 = 7 ∨
      (7 * ((b % 13) * (b % 13))) % 13 = 8 ∨
      (7 * ((b % 13) * (b % 13))) % 13 = 11 := by
    have hc :
        b % 13 = 0 ∨ b % 13 = 1 ∨ b % 13 = 2 ∨ b % 13 = 3 ∨ b % 13 = 4 ∨
        b % 13 = 5 ∨ b % 13 = 6 ∨ b % 13 = 7 ∨ b % 13 = 8 ∨ b % 13 = 9 ∨
        b % 13 = 10 ∨ b % 13 = 11 ∨ b % 13 = 12 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; omega)
  have hab0 : a % 13 = 0 ∧ b % 13 = 0 := by omega
  have ha13 : a = 13 * (a / 13) := by omega
  have hb13 : b = 13 * (b / 13) := by omega
  have hasq : a * a = 169 * ((a / 13) * (a / 13)) := by
    conv => lhs; rw [ha13]
    exact mul_const_sq 13 (a / 13)
  have hbsq : b * b = 169 * ((b / 13) * (b / 13)) := by
    conv => lhs; rw [hb13]
    exact mul_const_sq 13 (b / 13)
  refine ⟨hab0.1, hab0.2, ?_⟩
  rw [hasq, hbsq]
  omega

/-- Theorem 1e: For all integers `a, b`, `a^2 + 7*b^2 ≠ 1456` (`4 * 364`, since `v_13(1456) = 1`). -/
theorem singer_r7_norm_obstruction_1456 (a b : Int) :
    a * a + 7 * (b * b) ≠ 1456 := by
  intro h
  have h13 : (a * a + 7 * (b * b)) % 13 = 0 := by omega
  have h169 := (norm_q_sqrt_neg7_mod13_div169 a b h13).2.2
  omega

/-- Theorem 1f: Combined Singer `r = 7`, `(3, 24, 24, 24)` `O_{Q(sqrt(-7))}` norm obstruction
ruling out all three targets `560 = 4*140`, `1120 = 4*280`, and `1456 = 4*364`. -/
theorem singer_r7_all_three_norm_obstructions (a b : Int) :
    a * a + 7 * (b * b) ≠ 560 ∧
    a * a + 7 * (b * b) ≠ 1120 ∧
    a * a + 7 * (b * b) ≠ 1456 :=
  ⟨singer_r7_norm_obstruction_560 a b,
   singer_r7_norm_obstruction_1120 a b,
   singer_r7_norm_obstruction_1456 a b⟩

/-! ### Part 2: Mod-`p` to `Z` Collapse Theorem for 4-Circulant Self-Dual `{±1}`-Codes -/

/-- Theorem 2a: For any integer `P` and `p ≥ 1`, if `4 * p ∣ P` and `-4 * p < P < 4 * p`,
then `P = 0`. -/
theorem mod_p_to_z_collapse_4circulant (P p : Int)
    (hp : p ≥ 1)
    (hdiv : ∃ k : Int, P = (4 * p) * k)
    (hlo : -(4 * p) < P)
    (hhi : P < 4 * p) :
    P = 0 := by
  rcases hdiv with ⟨k, hk⟩
  have hk_le : k ≤ 0 := by
    by_cases h : k ≤ 0
    · exact h
    · have hprod : (4 * p) * (k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub, Int.mul_one] at hprod
      omega
  have hk_ge : k ≥ 0 := by
    by_cases h : k ≥ 0
    · exact h
    · have hprod : (4 * p) * (-1 - k) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one] at hprod
      omega
  have hk0 : k = 0 := by omega
  rw [hk0, Int.mul_zero] at hk
  exact hk

/-- Theorem 2b: Exact `4t + 2` control separation — if `P % 4 = 2`, then `P ≠ 0`. -/
theorem control_4t_plus_2_paf_nonzero (P : Int) (h : P % 4 = 2) : P ≠ 0 := by
  omega

/-! ### Part 3: 4-Point Quadruple-Profile Universal Feasibility -/

/-- Theorem 3: For any integer `m ≥ 2`, the Hall-set quadruple profile (`1` entry of `m - 2`,
`2*m - 1` entries of `+1`, `2*m - 3` entries of `-1`, total `4*m - 3` entries) has exact sum `m`
and exact sum of squares `m^2`. -/
theorem quadruple_profile_universal_feasibility (m : Int) (hm : m ≥ 2) :
    (2 * m - 1 ≥ 1) ∧
    (2 * m - 3 ≥ 1) ∧
    (1 + (2 * m - 1) + (2 * m - 3) = 4 * m - 3) ∧
    ((m - 2) + (2 * m - 1) * 1 + (2 * m - 3) * (-1) = m) ∧
    ((m - 2) * (m - 2) + (2 * m - 1) * (1 * 1) + (2 * m - 3) * ((-1) * (-1)) = m * m) := by
  have hsq : (m - 2) * (m - 2) = m * m - 4 * m + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : m * 2 = 2 * m := Int.mul_comm m 2
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [hsq]
  omega

/-! ### Part 4: Uniform Bordered `BH(2t, 4)` Obstructions -/

/-- Theorem 4a: For `b ≥ 4`, `t ≥ 3`, `b ≤ t`, and `v = 2 * t - b`,
the core energy satisfies `2 * t - b * v < 0` strictly. -/
theorem uniform_bordered_bh_b_ge_4_negative_energy (b t v : Int)
    (hb : b ≥ 4) (ht : t ≥ 3) (hbt : b ≤ t) (hv : v = 2 * t - b) :
    2 * t - b * v < 0 := by
  have hprod : (b - 4) * v ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul] at hprod
  omega

/-- Theorem 4b: For `b = 2` and odd `t`, `(2 * t - 2) % 4 = 0`, whereas
odd-length row parity has `(2 * t) % 4 = 2 ≠ 0`, ruling out `b = 2` for all odd `t`. -/
theorem uniform_bordered_bh_b2_odd_t_parity_obstruction (t : Int) (hodd : t % 2 = 1) :
    (2 * t - 2) % 4 = 0 ∧ (2 * t) % 4 = 2 ∧ (2 * t) % 4 ≠ (2 * t - 2) % 4 := by
  omega

#print axioms norm_q_sqrt_neg7_mod5_div25
#print axioms singer_r7_norm_obstruction_560
#print axioms singer_r7_norm_obstruction_1120
#print axioms norm_q_sqrt_neg7_mod13_div169
#print axioms singer_r7_norm_obstruction_1456
#print axioms singer_r7_all_three_norm_obstructions
#print axioms mod_p_to_z_collapse_4circulant
#print axioms control_4t_plus_2_paf_nonzero
#print axioms quadruple_profile_universal_feasibility
#print axioms uniform_bordered_bh_b_ge_4_negative_energy
#print axioms uniform_bordered_bh_b2_odd_t_parity_obstruction

end HadamardWave9Audit
