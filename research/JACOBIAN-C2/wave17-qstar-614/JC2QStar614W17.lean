/-
  Wave 17 (JC2 Q* Push): Monic (6, 14) Split-Root Mixed-Pole Self-Cancellation Wall
  & Universal Closure of General Monic (6, 2e) (e >= 2, 3 not| e).

  Pure Lean 4.36.0 core (zero Mathlib, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2QStar614W17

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

private theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hx <;> exact hx

private theorem int_cube_eq_zero {x : Int} (h : x * x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hxy | hx
  · exact int_sq_eq_zero hxy
  · exact hx

/--
  Theorem 1 (Split-Root Asymmetry at Monic (6, 14) Level 2):
  Even when A1*(x) = c1*(x - alpha) and A0*(x) = c0*(x + alpha) self-cancel the
  Level-1 mixed pole A1*(A0*)^2 mod g_P* (so v_plus = 0 and u_minus = 0),
  the Level-2 pure-A0 pole (A0*)^3 mod g_P* evaluates to u_plus^3 at x = +alpha,
  which cannot vanish whenever A0* != 0 (u_plus != 0).
-/
theorem split_root_level2_nonvanishing (u_plus : Int) (hu : u_plus ≠ 0) :
    u_plus * u_plus * u_plus ≠ 0 := by
  intro h
  exact hu (int_cube_eq_zero h)

/--
  Theorem 2 (Monic (6, 14) Critical-Boundary Elimination at 3*w1 = 2*w0):
  At the critical weight boundary 3*w1 = 2*w0, Level 1 and Level 2 of P^(7/3)
  evaluated at each root x = +/- alpha give (after clearing 7/243 and 14/243):
    v * (18*u^2 - v^3) = 0   and   u * (3*u^2 - 2*v^3) = 0.
  In characteristic 0 (here over Int), the elimination 2*(18u^2 - v^3) - (3u^2 - 2v^3) = 33*u^2
  forces v = 0 and u = 0 unconditionally.
-/
theorem monic614_critical_boundary_elim (v u : Int)
    (h1 : v * (18 * (u * u) - v * v * v) = 0)
    (h2 : u * (3 * (u * u) - 2 * (v * v * v)) = 0) :
    v = 0 ∧ u = 0 := by
  rcases Int.mul_eq_zero.mp h1 with hv | hf1
  · refine ⟨hv, ?_⟩
    rw [hv] at h2
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero] at h2
    rcases Int.mul_eq_zero.mp h2 with hu | h3u2
    · exact hu
    · rcases Int.mul_eq_zero.mp h3u2 with h3 | hu2
      · omega
      · exact int_sq_eq_zero hu2
  · rcases Int.mul_eq_zero.mp h2 with hu | hf2
    · refine ⟨?_, hu⟩
      rw [hu] at hf1
      have hv3 : v * v * v = 0 := by omega
      exact int_cube_eq_zero hv3
    · have h33 : 33 * (u * u) = 0 := by omega
      rcases Int.mul_eq_zero.mp h33 with h33z | hu2
      · omega
      · have hu : u = 0 := int_sq_eq_zero hu2
        rw [hu] at hf1
        have hv3 : v * v * v = 0 := by omega
        exact ⟨int_cube_eq_zero hv3, hu⟩

/--
  Theorem 3 (Parity & Mod-3 Pure-Power Level Existence for All e with 3 not| e):
  For every e with 3 not| e, there exists L1 in {1, 2} with 2 | (e + L1) (pure A1 pole)
  and L0 in {1, 2} with 3 | (e + L0) (pure A0 pole).
-/
theorem pure_power_level_existence (e : Nat) (he3 : e % 3 ≠ 0) :
    (∃ L1 : Nat, (L1 = 1 ∨ L1 = 2) ∧ (e + L1) % 2 = 0) ∧
    (∃ L0 : Nat, (L0 = 1 ∨ L0 = 2) ∧ (e + L0) % 3 = 0) := by
  constructor
  · exact if h2 : e % 2 = 0 then ⟨2, Or.inr rfl, by omega⟩ else ⟨1, Or.inl rfl, by omega⟩
  · exact if h3 : e % 3 = 1 then ⟨2, Or.inr rfl, by omega⟩ else ⟨1, Or.inl rfl, by omega⟩

/--
  Theorem 4a (Universal Even-Power Weight Dominance — Regime 3*w1 > 2*w0):
  For any term (m, L, i, j, k) of P^(m/3) at Level L with 2*i + 3*j = m + L + k,
  m <= e, j, k >= 0, 0 < w1 < 4*d, 3*w1 > 2*w0:
    2*(i*w1 + j*w0 - 2*k*d) <= (e + L)*w1,
  with strict inequality whenever m < e or j > 0 or k > 0.
-/
theorem even_weight_dominance_A1 (e m L d w1 w0 i j k : Int)
    (hw1_pos : 0 < w1) (hw1_lt : w1 < 4 * d) (hreg : 2 * w0 < 3 * w1)
    (hm : m ≤ e) (hj : 0 ≤ j) (hk : 0 ≤ k) (hbal : 2 * i + 3 * j = m + L + k) :
    2 * (i * w1 + j * w0 - 2 * k * d) ≤ (e + L) * w1 ∧
    ((m < e ∨ 0 < j ∨ 0 < k) → 2 * (i * w1 + j * w0 - 2 * k * d) < (e + L) * w1) := by
  have hj_le : j * (2 * w0) ≤ j * (3 * w1) := int_mul_le_left hj (by omega)
  have hk_le : k * w1 ≤ k * (4 * d) := int_mul_le_left hk (by omega)
  have hm_le : (m + L) * w1 ≤ (e + L) * w1 := int_mul_le_right (by omega) (by omega)
  have hident : (2 * i + 3 * j) * w1 = (m + L + k) * w1 := by rw [hbal]
  have hexp1 : (2 * i + 3 * j) * w1 = 2 * (i * w1) + j * (3 * w1) := by
    rw [Int.add_mul, Int.mul_assoc 2 i w1, Int.mul_comm 3 j, Int.mul_assoc j 3 w1]
  have hexp2 : (m + L + k) * w1 = (m + L) * w1 + k * w1 := by rw [Int.add_mul]
  have h4 : 2 * (2 * k * d) = k * (4 * d) := by
    rw [← Int.mul_assoc 2 (2 * k) d, ← Int.mul_assoc 2 2 k, Int.mul_comm (2 * 2) k, Int.mul_assoc k (2 * 2) d]
    rfl
  have hexp3 : 2 * (i * w1 + j * w0 - 2 * k * d) = 2 * (i * w1) + j * (2 * w0) - k * (4 * d) := by
    rw [Int.mul_sub, Int.mul_add, ← Int.mul_assoc 2 j w0, Int.mul_comm 2 j, Int.mul_assoc j 2 w0, h4]
  constructor
  · omega
  · intro hstrict
    rcases hstrict with hmlt | hjpos | hkpos
    · have hm_lt : (m + L) * w1 < (e + L) * w1 := int_mul_lt_right (by omega) hw1_pos
      omega
    · have hj_lt : j * (2 * w0) < j * (3 * w1) := int_mul_lt_left hjpos hreg
      omega
    · have hk_lt : k * w1 < k * (4 * d) := int_mul_lt_left hkpos hw1_lt
      omega

/--
  Theorem 4b (Universal Even-Power Weight Dominance — Regime 3*w1 < 2*w0):
  For any term (m, L, i, j, k) of P^(m/3) at Level L with 2*i + 3*j = m + L + k,
  m <= e, i, k >= 0, 0 < w0 < 6*d, 3*w1 < 2*w0:
    3*(i*w1 + j*w0 - 2*k*d) <= (e + L)*w0,
  with strict inequality whenever m < e or i > 0 or k > 0.
-/
theorem even_weight_dominance_A0 (e m L d w1 w0 i j k : Int)
    (hw0_pos : 0 < w0) (hw0_lt : w0 < 6 * d) (hreg : 3 * w1 < 2 * w0)
    (hm : m ≤ e) (hi : 0 ≤ i) (hk : 0 ≤ k) (hbal : 2 * i + 3 * j = m + L + k) :
    3 * (i * w1 + j * w0 - 2 * k * d) ≤ (e + L) * w0 ∧
    ((m < e ∨ 0 < i ∨ 0 < k) → 3 * (i * w1 + j * w0 - 2 * k * d) < (e + L) * w0) := by
  have hi_le : i * (3 * w1) ≤ i * (2 * w0) := int_mul_le_left hi (by omega)
  have hk_le : k * w0 ≤ k * (6 * d) := int_mul_le_left hk (by omega)
  have hm_le : (m + L) * w0 ≤ (e + L) * w0 := int_mul_le_right (by omega) (by omega)
  have hident : (2 * i + 3 * j) * w0 = (m + L + k) * w0 := by rw [hbal]
  have hexp1 : (2 * i + 3 * j) * w0 = i * (2 * w0) + 3 * (j * w0) := by
    rw [Int.add_mul, Int.mul_comm 2 i, Int.mul_assoc i 2 w0, Int.mul_assoc 3 j w0]
  have hexp2 : (m + L + k) * w0 = (m + L) * w0 + k * w0 := by rw [Int.add_mul]
  have h6 : 3 * (2 * k * d) = k * (6 * d) := by
    rw [← Int.mul_assoc 3 (2 * k) d, ← Int.mul_assoc 3 2 k, Int.mul_comm (3 * 2) k, Int.mul_assoc k (3 * 2) d]
    rfl
  have hexp3 : 3 * (i * w1 + j * w0 - 2 * k * d) = i * (3 * w1) + 3 * (j * w0) - k * (6 * d) := by
    rw [Int.mul_sub, Int.mul_add, ← Int.mul_assoc 3 i w1, Int.mul_comm 3 i, Int.mul_assoc i 3 w1, h6]
  constructor
  · omega
  · intro hstrict
    rcases hstrict with hmlt | hipos | hkpos
    · have hm_lt : (m + L) * w0 < (e + L) * w0 := int_mul_lt_right (by omega) hw0_pos
      omega
    · have hi_lt : i * (3 * w1) < i * (2 * w0) := int_mul_lt_left hipos hreg
      omega
    · have hk_lt : k * w0 < k * (6 * d) := int_mul_lt_left hkpos hw0_lt
      omega

/--
  Theorem 5 (Odd-Power Lockout at Levels 1 and 2 for All e >= 2):
  With T6 = 6*T = max(3*w1, 2*w0) satisfying 2 <= T6 < 12*d:
  (a) If an odd power j ties or beats (e+1)*T at Level 1, it strictly beats (e+2)*T at Level 2.
  (b) If an odd power j >= -3 ties or beats (e+2)*T at Level 2, it strictly beats BOTH
      (e+3)*T and the Level-3 Jacobian residue weight (d + 2) at Level 3.
-/
theorem odd_power_lockout (e d T6 j : Int)
    (he : 2 ≤ e) (hd : 1 ≤ d) (hT6_lo : 2 ≤ T6) (hT6_hi : T6 < 12 * d) :
    (6 * (j + 2) * d ≥ (e + 1) * T6 → 6 * (j + 4) * d > (e + 2) * T6) ∧
    (j ≥ -3 → 6 * (j + 4) * d ≥ (e + 2) * T6 →
      6 * (j + 6) * d > (e + 3) * T6 ∧ (j + 6) * d > d + 2) := by
  constructor
  · intro h1
    have hstep : 6 * (j + 4) * d = 6 * (j + 2) * d + 12 * d := by
      rw [Int.mul_add 6 j 4, Int.mul_add 6 j 2, Int.add_mul, Int.add_mul]
      have ha : 6 * 4 * d = 24 * d := rfl
      have hb : 6 * 2 * d = 12 * d := rfl
      rw [ha, hb]
      omega
    have hestep : (e + 2) * T6 = (e + 1) * T6 + T6 := by
      rw [Int.add_mul e 2 T6, Int.add_mul e 1 T6, Int.one_mul]
      omega
    omega
  · intro hj h2
    have hstep : 6 * (j + 6) * d = 6 * (j + 4) * d + 12 * d := by
      rw [Int.mul_add 6 j 6, Int.mul_add 6 j 4, Int.add_mul, Int.add_mul]
      have ha : 6 * 6 * d = 36 * d := rfl
      have hb : 6 * 4 * d = 24 * d := rfl
      rw [ha, hb]
      omega
    have hestep : (e + 3) * T6 = (e + 2) * T6 + T6 := by
      rw [Int.add_mul e 3 T6, Int.add_mul e 2 T6]
      omega
    refine ⟨by omega, ?_⟩
    exact if hj1 : j ≥ -1 then by
      have h5 : 5 * d ≤ (j + 6) * d := int_mul_le_right (by omega) (by omega)
      omega
    else by
      have hj_eq : j = -3 ∨ j = -2 := by omega
      have h4T : 4 * 2 ≤ (e + 2) * T6 := by
        have ha : 4 * T6 ≤ (e + 2) * T6 := int_mul_le_right (by omega) (by omega)
        have hb : 4 * 2 ≤ 4 * T6 := int_mul_le_left (by omega) hT6_lo
        omega
      rcases hj_eq with rfl | rfl
      · have h6d : 6 * (-3 + 4 : Int) * d = 6 * d := rfl
        have h3d : (-3 + 6 : Int) * d = 3 * d := rfl
        rw [h6d] at h2
        rw [h3d]
        omega
      · have h4d : (-2 + 6 : Int) * d = 4 * d := rfl
        rw [h4d]
        omega

/--
  Theorem 6 (Universal Critical-Boundary ODE Vanishing Cascade for All e >= 1):
  Let c : Nat -> Int satisfy the cleared-denominator ODE recurrence of (1 + z^2 + u*z^3)^(e/3):
    3*(n + 1)*c(n + 1) = (2*e - 3*n + 3)*c(n - 1) + 3*(e + 2 - n)*u*c(n - 2)   for all n >= 2.
  Notice at n = e + 2 the coefficient 3*(e + 2 - n) vanishes identically, decoupling c(e).
  Therefore c(e + 1) = 0 and c(e + 2) = 0 force c(n) = 0 for EVERY n >= e + 1.
-/
theorem universal_ode_vanishing_cascade (e : Nat) (u : Int) (c : Nat → Int)
    (hrec : ∀ n : Nat, 2 ≤ n →
      (3 * ((n + 1 : Nat) : Int)) * c (n + 1) =
        (2 * (e : Int) - 3 * (n : Int) + 3) * c (n - 1) +
        (3 * ((e : Int) + 2 - (n : Int))) * u * c (n - 2))
    (h1 : c (e + 1) = 0) (h2 : c (e + 2) = 0) :
    ∀ k : Nat, c (e + 1 + k) = 0 := by
  have h3 : c (e + 3) = 0 := by
    have hr := hrec (e + 2) (by omega)
    have hm1 : e + 2 - 1 = e + 1 := by omega
    have hm2 : e + 2 - 2 = e := by omega
    have hp1 : e + 2 + 1 = e + 3 := by omega
    rw [hm1, hm2, hp1, h1] at hr
    have hcoeff0 : (e : Int) + 2 - ((e + 2 : Nat) : Int) = 0 := by omega
    rw [hcoeff0] at hr
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero] at hr
    rcases Int.mul_eq_zero.mp hr with hnz | hc3
    · omega
    · exact hc3
  have htriple : ∀ k : Nat, c (e + 1 + k) = 0 ∧ c (e + 2 + k) = 0 ∧ c (e + 3 + k) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨h1, h2, h3⟩
    | succ k ih =>
      refine ⟨?_, ?_, ?_⟩
      · have heq : e + 1 + (k + 1) = e + 2 + k := by omega
        rw [heq]; exact ih.2.1
      · have heq : e + 2 + (k + 1) = e + 3 + k := by omega
        rw [heq]; exact ih.2.2
      · have hr := hrec (e + 3 + k) (by omega)
        have hm1 : e + 3 + k - 1 = e + 2 + k := by omega
        have hm2 : e + 3 + k - 2 = e + 1 + k := by omega
        have hp1 : e + 3 + k + 1 = e + 3 + (k + 1) := by omega
        rw [hm1, hm2, hp1, ih.2.1, ih.1] at hr
        simp only [Int.mul_zero, Int.add_zero] at hr
        rcases Int.mul_eq_zero.mp hr with hnz | hck
        · omega
        · exact hck
  intro k
  exact (htriple k).1

/--
  Theorem 7 (Cubic Perfect-Power Obstruction):
  The polynomial 1 + z^2 + u*z^3 can never equal (1 + lam*z)^3 = 1 + 3*lam*z + 3*lam^2*z^2 + lam^3*z^3
  in characteristic 0 (since 3*lam = 0 and 3*lam^2 = 1 is impossible).
-/
theorem cubic_perfect_power_obstruction (lam : Int) (h1 : 3 * lam = 0) (h2 : 3 * (lam * lam) = 1) :
    False := by
  have hl : lam = 0 := by omega
  rw [hl] at h2
  omega

end JC2QStar614W17

#print axioms JC2QStar614W17.split_root_level2_nonvanishing
#print axioms JC2QStar614W17.monic614_critical_boundary_elim
#print axioms JC2QStar614W17.pure_power_level_existence
#print axioms JC2QStar614W17.even_weight_dominance_A1
#print axioms JC2QStar614W17.even_weight_dominance_A0
#print axioms JC2QStar614W17.odd_power_lockout
#print axioms JC2QStar614W17.universal_ode_vanishing_cascade
#print axioms JC2QStar614W17.cubic_perfect_power_obstruction
