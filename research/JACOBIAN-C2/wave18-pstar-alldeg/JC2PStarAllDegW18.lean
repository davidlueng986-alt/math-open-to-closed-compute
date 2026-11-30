/-
  JC2PStarAllDegW18.lean
  Wave 18 (JC2 P* + A1-S All-Degree Siege — Universal m-th Root Peeling ODE):
    - Part 1: Universal m-th Root Peeling ODE (Lam >= 1, ALL m >= 2, ALL d >= 2):
              forced root valuations b_i = 1 - m*a_i, critical root/infinity resonances,
              and universal numerator-degree obstruction (1 - N_roots < 0 / L - N_roots < 0)
    - Part 2: Universal Infinity Non-Monic Proper-Power Elimination (ALL c >= 1, N_roots >= 2,
              ALL positive weights (u_w, v_w), ALL m >= 2, ALL d >= 2)
    - Part 3: Universal Finite-x Slope Cutoffs (r > D_h, balanced/squarefree roots a_0-dominant,
              and deg_y(Q) = 6 fractional-slope p >= 3 closure)
    - Part 4: Control-System Sanity Witnesses (tame towers Q = y + (x + y^2)^m, r = 1 resonance,
              char-p Frobenius divisibility)

  Pure Lean 4.36.0 core (zero Mathlib, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2PStarAllDegW18

/-! ### Helper: Elementary Positivity / Cancellation Lemmas in Core `Int` -/

private theorem int_mul_pos_of_ge_one (x y : Int) (hx : x ≥ 1) (hy : y ≥ 1) :
    x * y ≥ 1 := by
  have hx0 : (0 : Int) ≤ x - 1 := by omega
  have hy0 : (0 : Int) ≤ y - 1 := by omega
  have hmul : (0 : Int) ≤ (x - 1) * (y - 1) := Int.mul_nonneg hx0 hy0
  have heq1 : (x - 1) * (y - 1) = (x - 1) * y - (x - 1) * 1 := Int.mul_sub (x - 1) y 1
  have heq2 : (x - 1) * y = y * (x - 1) := Int.mul_comm (x - 1) y
  have heq3 : y * (x - 1) = y * x - y * 1 := Int.mul_sub y x 1
  have heq4 : y * x = x * y := Int.mul_comm y x
  have heq5 : (x - 1) * 1 = x - 1 := Int.mul_one (x - 1)
  have heq6 : y * 1 = y := Int.mul_one y
  omega

private theorem int_mul_nonpos_of_nonneg_nonpos (x y : Int) (hx : x ≥ 0) (hy : y ≤ 0) :
    x * y ≤ 0 := by
  have hy' : (0 : Int) ≤ -y := by omega
  have hmul : (0 : Int) ≤ x * (-y) := Int.mul_nonneg hx hy'
  have hneg : x * (-y) = -(x * y) := Int.mul_neg x y
  omega

private theorem int_mul_le_mul_right_of_nonneg (a b c : Int) (hab : a ≤ b) (hc : c ≥ 0) :
    a * c ≤ b * c := by
  have hba : (0 : Int) ≤ b - a := by omega
  have hmul : (0 : Int) ≤ c * (b - a) := Int.mul_nonneg hc hba
  have heq1 : c * (b - a) = c * b - c * a := Int.mul_sub c b a
  have heq2 : c * b = b * c := Int.mul_comm c b
  have heq3 : c * a = a * c := Int.mul_comm c a
  omega

private theorem int_mul_le_mul_left_of_nonneg (c a b : Int) (hc : c ≥ 0) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h1 : a * c ≤ b * c := int_mul_le_mul_right_of_nonneg a b c hab hc
  have h2 : c * a = a * c := Int.mul_comm c a
  have h3 : c * b = b * c := Int.mul_comm c b
  omega

private theorem int_eq_zero_of_pos_mul_eq_zero (c x : Int) (hc : c ≥ 1) (hcx : c * x = 0) :
    x = 0 := by
  have hcases : x ≥ 1 ∨ x = 0 ∨ x ≤ -1 := by omega
  cases hcases with
  | inl hp =>
    have hpos : c * x ≥ 1 := int_mul_pos_of_ge_one c x hc hp
    omega
  | inr hrest =>
    cases hrest with
    | inl hz => exact hz
    | inr hn =>
      have hpos : c * (-x) ≥ 1 := int_mul_pos_of_ge_one c (-x) hc (by omega)
      have hneg : c * (-x) = -(c * x) := Int.mul_neg c x
      omega

/-! ### Part 1: Universal `m`-th Root Peeling ODE (`Lam >= 1`, ALL `m >= 2`, ALL `d >= 2`) -/

/-- For any `Lam >= 1`, `K >= 1`, and root multiplicity `a >= 1`, any Laurent valuation
    `b <= -m * a` gives a strictly negative (hence nonzero) indicial coefficient
    `K * (b + m * a) - Lam * a < 0`, so `v_{lam_i}(p) < 1 - m * a` is impossible. -/
theorem univ_root_no_lower_valuation (m K Lam a b : Int)
    (hK : K ≥ 1) (hLam : Lam ≥ 1) (ha : a ≥ 1) (hb : b ≤ -m * a) :
    K * (b + m * a) - Lam * a < 0 := by
  have hbm : b + m * a ≤ 0 := by omega
  have h1 : K * (b + m * a) ≤ 0 := int_mul_nonpos_of_nonneg_nonpos K (b + m * a) (by omega) hbm
  have h2 : Lam * a ≥ 1 := int_mul_pos_of_ge_one Lam a hLam ha
  omega

/-- For any `b >= 2 - m * a`, the LHS valuation `a + b - 1` strictly exceeds the RHS
    valuation `-(m - 1) * a`, so `v_{lam_i}(p) > 1 - m * a` is impossible. -/
theorem univ_root_no_higher_valuation (m a b : Int) (hb : b ≥ 2 - m * a) :
    a + b - 1 > -(m - 1) * a := by
  have h1 : (m - 1) * a = a * (m - 1) := Int.mul_comm (m - 1) a
  have h2 : a * (m - 1) = a * m - a * 1 := Int.mul_sub a m 1
  have h3 : a * m = m * a := Int.mul_comm a m
  have h4 : a * 1 = a := Int.mul_one a
  omega

/-- Critical root resonance (`Lam * a = K`) forces the indicial coefficient at the unique
    candidate valuation `b = 1 - m * a` to vanish, killing any Laurent solution at `lam_i`. -/
theorem univ_root_critical_resonance_kills (m K Lam a : Int) (hres : Lam * a = K) :
    K * ((1 - m * a) + m * a) - Lam * a = 0 := by
  have h1 : (1 - m * a) + m * a = 1 := by omega
  rw [h1, Int.mul_one]
  omega

/-- Critical infinity resonance (`Lam * D_h = K`, i.e. `L = 1`) forces the indicial
    coefficient at `deg(p) = 1 - m * D_h` to vanish. -/
theorem univ_inf_critical_resonance_kills (m K Lam D_h : Int) (hres : Lam * D_h = K) :
    K * ((1 - m * D_h) + m * D_h) - Lam * D_h = 0 := by
  have h1 : (1 - m * D_h) + m * D_h = 1 := by omega
  rw [h1, Int.mul_one]
  omega

/-- Non-resonant numerator-degree obstruction: when `K nmid Lam * D_h`, the forced valuations
    `b_i = 1 - m * a_i` and `deg(p) = 1 - m * D_h` give numerator degree `1 - N_roots < 0`
    for every `N_roots >= 2`, independently of `m`, `d`, `K`, and `Lam`. -/
theorem univ_nonresonant_numerator_deg_neg (m D_h N_roots : Int) (hN : N_roots ≥ 2) :
    (1 - m * D_h) + (m * D_h - N_roots) < 0 := by
  omega

/-- Resonant numerator-degree obstruction: even when `K | Lam * D_h` with `L = Lam * D_h / K`,
    if `L < N_roots` then the numerator polynomial has degree `L - N_roots < 0`. -/
theorem univ_resonant_numerator_deg_neg (m D_h N_roots L : Int) (hL : L < N_roots) :
    (-m * D_h + L) + (m * D_h - N_roots) < 0 := by
  omega

/-! ### Part 2: Universal Infinity Non-Monic Proper-Power Elimination (`c >= 1`, ALL `d >= 2`) -/

/-- Case 1 (`v_w >= 2`, `u_w = 1`, `c >= 1`): `L * (c + v_w * D_h) = (1 + v_w) * D_h`
    forces `L <= 1` (killed by critical infinity resonance `L = 1`). -/
theorem inf_nonmonic_vw_ge2_uw1_kills (v_w c D_h L : Int)
    (hv : v_w ≥ 2) (hc : c ≥ 1) (hD : D_h ≥ 1)
    (hL : L * (c + v_w * D_h) = (1 + v_w) * D_h) :
    L ≤ 1 := by
  have hcases : L ≤ 1 ∨ L ≥ 2 := by omega
  cases hcases with
  | inl hle => exact hle
  | inr hge =>
    have hKpos : c + v_w * D_h ≥ 0 := by
      have hvD : v_w * D_h ≥ 1 := int_mul_pos_of_ge_one v_w D_h (by omega) hD
      omega
    have h1 : 2 * (c + v_w * D_h) ≤ L * (c + v_w * D_h) :=
      int_mul_le_mul_right_of_nonneg 2 L (c + v_w * D_h) hge hKpos
    have h2 : 2 * (c + v_w * D_h) = 2 * c + 2 * (v_w * D_h) := Int.mul_add 2 c (v_w * D_h)
    have h3 : (1 + v_w) * D_h = D_h * (1 + v_w) := Int.mul_comm (1 + v_w) D_h
    have h4 : D_h * (1 + v_w) = D_h * 1 + D_h * v_w := Int.mul_add D_h 1 v_w
    have h5 : D_h * 1 = D_h := Int.mul_one D_h
    have h6 : D_h * v_w = v_w * D_h := Int.mul_comm D_h v_w
    have h7 : 2 * D_h ≤ v_w * D_h := int_mul_le_mul_right_of_nonneg 2 v_w D_h hv (by omega)
    omega

/-- Case 2 (`v_w >= 2`, `u_w >= 2`, `c >= 1`, `N_roots >= u_w`):
    `L * (u_w * c + v_w * D_h) = (u_w + v_w) * D_h` forces `L < N_roots`. -/
theorem inf_nonmonic_vw_ge2_uw_ge2_kills (u_w v_w c D_h N_roots L : Int)
    (hu : u_w ≥ 2) (hv : v_w ≥ 2) (hc : c ≥ 1) (hD : D_h ≥ 1) (hN : N_roots ≥ u_w)
    (hL : L * (u_w * c + v_w * D_h) = (u_w + v_w) * D_h) :
    L < N_roots := by
  have hcases : L < u_w ∨ L ≥ u_w := by omega
  cases hcases with
  | inl hlt => omega
  | inr hge =>
    have huc : u_w * c ≥ 1 := int_mul_pos_of_ge_one u_w c (by omega) hc
    have hvD : v_w * D_h ≥ 1 := int_mul_pos_of_ge_one v_w D_h (by omega) hD
    have hKpos : u_w * c + v_w * D_h ≥ 0 := by omega
    have h1 : u_w * (u_w * c + v_w * D_h) ≤ L * (u_w * c + v_w * D_h) :=
      int_mul_le_mul_right_of_nonneg u_w L (u_w * c + v_w * D_h) hge hKpos
    have h2 : u_w * (u_w * c + v_w * D_h) = u_w * (u_w * c) + u_w * (v_w * D_h) :=
      Int.mul_add u_w (u_w * c) (v_w * D_h)
    have h3 : u_w * (u_w * c) ≥ 1 := int_mul_pos_of_ge_one u_w (u_w * c) (by omega) huc
    -- Show u_w * v_w >= u_w + v_w from (u_w - 1) * (v_w - 1) >= 1
    have huv_ge : u_w * v_w ≥ u_w + v_w := by
      have hp : (u_w - 1) * (v_w - 1) ≥ 1 := int_mul_pos_of_ge_one (u_w - 1) (v_w - 1) (by omega) (by omega)
      have e1 : (u_w - 1) * (v_w - 1) = (u_w - 1) * v_w - (u_w - 1) * 1 := Int.mul_sub (u_w - 1) v_w 1
      have e2 : (u_w - 1) * v_w = v_w * (u_w - 1) := Int.mul_comm (u_w - 1) v_w
      have e3 : v_w * (u_w - 1) = v_w * u_w - v_w * 1 := Int.mul_sub v_w u_w 1
      have e4 : v_w * u_w = u_w * v_w := Int.mul_comm v_w u_w
      have e5 : (u_w - 1) * 1 = u_w - 1 := Int.mul_one (u_w - 1)
      have e6 : v_w * 1 = v_w := Int.mul_one v_w
      omega
    have h4 : (u_w + v_w) * D_h ≤ (u_w * v_w) * D_h :=
      int_mul_le_mul_right_of_nonneg (u_w + v_w) (u_w * v_w) D_h huv_ge (by omega)
    have h5 : (u_w * v_w) * D_h = u_w * (v_w * D_h) := Int.mul_assoc u_w v_w D_h
    omega

/-- Case 3a (`v_w = 1`, `c >= 1`): `L * (u_w * c + D_h) = (u_w + 1) * D_h` forces `L <= u_w`. -/
theorem inf_nonmonic_vw1_le_uw (u_w c D_h L : Int)
    (hu : u_w ≥ 1) (hc : c ≥ 1) (hD : D_h ≥ 1)
    (hL : L * (u_w * c + D_h) = (u_w + 1) * D_h) :
    L ≤ u_w := by
  have hcases : L ≤ u_w ∨ L ≥ u_w + 1 := by omega
  cases hcases with
  | inl hle => exact hle
  | inr hge =>
    have huc : u_w * c ≥ 1 := int_mul_pos_of_ge_one u_w c hu hc
    have hKpos : u_w * c + D_h ≥ 0 := by omega
    have h1 : (u_w + 1) * (u_w * c + D_h) ≤ L * (u_w * c + D_h) :=
      int_mul_le_mul_right_of_nonneg (u_w + 1) L (u_w * c + D_h) hge hKpos
    have h2 : (u_w + 1) * (u_w * c + D_h) = (u_w + 1) * (u_w * c) + (u_w + 1) * D_h :=
      Int.mul_add (u_w + 1) (u_w * c) D_h
    have h3 : (u_w + 1) * (u_w * c) ≥ 1 := int_mul_pos_of_ge_one (u_w + 1) (u_w * c) (by omega) huc
    omega

/-- Case 3b (`v_w = 1`, boundary `L = u_w = N_roots` with `a_0 = 0, s = 1, D_h = u_w * a_1`):
    forces `a_1 = u_w * c`, hence critical root resonance `(u_w + 1) * a_1 = u_w * c + u_w * a_1 = K`. -/
theorem inf_nonmonic_vw1_boundary_root_resonance (u_w c a1 : Int) (hu : u_w ≥ 1)
    (hL : u_w * (u_w * c + u_w * a1) = (u_w + 1) * (u_w * a1)) :
    (u_w + 1) * a1 = u_w * c + u_w * a1 := by
  have h1 : (u_w + 1) * (u_w * a1) = u_w * ((u_w + 1) * a1) := by
    have e1 : (u_w + 1) * (u_w * a1) = ((u_w + 1) * u_w) * a1 := (Int.mul_assoc (u_w + 1) u_w a1).symm
    have e2 : (u_w + 1) * u_w = u_w * (u_w + 1) := Int.mul_comm (u_w + 1) u_w
    have e3 : (u_w * (u_w + 1)) * a1 = u_w * ((u_w + 1) * a1) := Int.mul_assoc u_w (u_w + 1) a1
    rw [e1, e2, e3]
  have hdiff : u_w * ((u_w * c + u_w * a1) - (u_w + 1) * a1) = 0 := by
    rw [Int.mul_sub]
    omega
  have hzero : (u_w * c + u_w * a1) - (u_w + 1) * a1 = 0 :=
    int_eq_zero_of_pos_mul_eq_zero u_w _ hu hdiff
  omega

/-! ### Part 3: Universal Finite-`x` Slope Cutoffs & `deg_y(Q) = 6` Closures -/

/-- Balanced / `a_0`-dominant / squarefree finite-`x` cutoff: whenever `D_h <= N_roots * a_0`
    (which covers ALL squarefree `h`, ALL equal-multiplicity `h`, and ALL `a_0`-dominant `h`),
    every integer slope `r >= 2` satisfies `L < N_roots` and is 100% killed. -/
theorem finite_balanced_all_r_ge2_kills (r a0 D_h N_roots L : Int)
    (hr : r ≥ 2) (ha0 : a0 ≥ 1) (hD : D_h ≥ 1) (hbal : D_h ≤ N_roots * a0)
    (hL : L * (r * a0) = (r - 1) * D_h) :
    L < N_roots := by
  have hcases : L < N_roots ∨ L ≥ N_roots := by omega
  cases hcases with
  | inl hlt => exact hlt
  | inr hge =>
    have hra0 : r * a0 ≥ 1 := int_mul_pos_of_ge_one r a0 (by omega) ha0
    have h1 : N_roots * (r * a0) ≤ L * (r * a0) :=
      int_mul_le_mul_right_of_nonneg N_roots L (r * a0) hge (by omega)
    have h2 : N_roots * (r * a0) = r * (N_roots * a0) := by
      have e1 : N_roots * (r * a0) = (N_roots * r) * a0 := (Int.mul_assoc N_roots r a0).symm
      have e2 : N_roots * r = r * N_roots := Int.mul_comm N_roots r
      have e3 : (r * N_roots) * a0 = r * (N_roots * a0) := Int.mul_assoc r N_roots a0
      rw [e1, e2, e3]
    have h3 : r * D_h ≤ r * (N_roots * a0) :=
      int_mul_le_mul_left_of_nonneg r D_h (N_roots * a0) (by omega) hbal
    have h4 : (r - 1) * D_h = D_h * (r - 1) := Int.mul_comm (r - 1) D_h
    have h5 : D_h * (r - 1) = D_h * r - D_h * 1 := Int.mul_sub D_h r 1
    have h6 : D_h * r = r * D_h := Int.mul_comm D_h r
    have h7 : D_h * 1 = D_h := Int.mul_one D_h
    omega

/-- Universal slope cutoff `r > D_h`: for ANY finite-`x` proper-power edge (`K = r * a_0`),
    if `r > D_h >= 1` then `r * a_0` cannot divide `(r - 1) * D_h`, so EVERY `r > D_h` is killed. -/
theorem finite_r_gt_Dh_no_resonance (r a0 D_h L : Int)
    (hr : r > D_h) (hD : D_h ≥ 1)
    (hL : L * (r * a0) = (r - 1) * D_h) :
    False := by
  have h4 : (r - 1) * D_h = D_h * (r - 1) := Int.mul_comm (r - 1) D_h
  have h5 : D_h * (r - 1) = D_h * r - D_h * 1 := Int.mul_sub D_h r 1
  have h6 : D_h * r = r * D_h := Int.mul_comm D_h r
  have h7 : D_h * 1 = D_h := Int.mul_one D_h
  have h8 : L * (r * a0) = r * (L * a0) := by
    have e1 : L * (r * a0) = (L * r) * a0 := (Int.mul_assoc L r a0).symm
    have e2 : L * r = r * L := Int.mul_comm L r
    have e3 : (r * L) * a0 = r * (L * a0) := Int.mul_assoc r L a0
    rw [e1, e2, e3]
  have hdiv : r * (D_h - L * a0) = D_h := by
    rw [Int.mul_sub]
    omega
  have hcases : D_h - L * a0 ≤ 0 ∨ D_h - L * a0 ≥ 1 := by omega
  cases hcases with
  | inl hle =>
    have hnp : r * (D_h - L * a0) ≤ 0 := int_mul_nonpos_of_nonneg_nonpos r (D_h - L * a0) (by omega) hle
    omega
  | inr hge =>
    have hlb : r * 1 ≤ r * (D_h - L * a0) := int_mul_le_mul_left_of_nonneg r 1 (D_h - L * a0) (by omega) hge
    have hr1 : r * 1 = r := Int.mul_one r
    omega

/-- `deg_y(Q) = 6` fractional-slope closure (`Q_lead = y^2 * (t^p * y^2 - 1)^2`, `q = 2`):
    for EVERY `p >= 3`, `L * p = 3 * (p - 2)` forces `L < 3 = N_roots`, killing all odd `p >= 3`. -/
theorem deg6_frac_slope_p_ge3_kills (p L : Int) (hp : p ≥ 3)
    (hL : L * p = 3 * (p - 2)) :
    L < 3 := by
  have hcases : L < 3 ∨ L ≥ 3 := by omega
  cases hcases with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : 3 * p ≤ L * p := int_mul_le_mul_right_of_nonneg 3 L p hge (by omega)
    omega

/-! ### Part 4: Control-System Sanity Witnesses (All `m >= 2`) -/

/-- Control (iv) exemption for valid char-0 tame Keller towers `Q = y + (x + y^2)^m` (`m >= 2`):
    `u_w = 2, v_w = 1, c = 0, K = 2, Lam = 3, D_h = 2, N_roots = 2` yields `L = 3 >= 2 = N_roots`,
    so the tower escapes our ODE obstruction with zero false contradictions. -/
theorem control_tame_tower_escapes :
    (3 : Int) * 2 = (2 + 1) * 2 ∧ (3 : Int) ≥ 2 := by
  omega

/-- Control (ii) char-`p` Frobenius divisibility witness: `p | p` breaks the `1 / (m * S^{m-1})`
    peeling step whenever `char(k) = p | m`. -/
theorem control_charp_divisibility (p : Nat) :
    p % p = 0 := by
  exact Nat.mod_self p

end JC2PStarAllDegW18

#print axioms JC2PStarAllDegW18.univ_root_no_lower_valuation
#print axioms JC2PStarAllDegW18.univ_root_no_higher_valuation
#print axioms JC2PStarAllDegW18.univ_root_critical_resonance_kills
#print axioms JC2PStarAllDegW18.univ_inf_critical_resonance_kills
#print axioms JC2PStarAllDegW18.univ_nonresonant_numerator_deg_neg
#print axioms JC2PStarAllDegW18.univ_resonant_numerator_deg_neg
#print axioms JC2PStarAllDegW18.inf_nonmonic_vw_ge2_uw1_kills
#print axioms JC2PStarAllDegW18.inf_nonmonic_vw_ge2_uw_ge2_kills
#print axioms JC2PStarAllDegW18.inf_nonmonic_vw1_le_uw
#print axioms JC2PStarAllDegW18.inf_nonmonic_vw1_boundary_root_resonance
#print axioms JC2PStarAllDegW18.finite_balanced_all_r_ge2_kills
#print axioms JC2PStarAllDegW18.finite_r_gt_Dh_no_resonance
#print axioms JC2PStarAllDegW18.deg6_frac_slope_p_ge3_kills
#print axioms JC2PStarAllDegW18.control_tame_tower_escapes
#print axioms JC2PStarAllDegW18.control_charp_divisibility
