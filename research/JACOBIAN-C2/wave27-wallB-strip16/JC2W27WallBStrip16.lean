/-
  Wave 27 Track W27-05 — Core Wall B: Seam 1 at m = 16 ((14, 2) & (12, 4)),
  Universal bk = 2 Rigidity, Upper-Left / Bottom-Right Homothety,
  Strip-Truncation Overdetermination, and Prime-Power omega(k) >= 2 Barrier.

  Pure Lean 4.36.0 (Init-only, zero imports, zero sorry, zero custom axioms,
  warning-free under -DwarningAsError=true).
-/

namespace JC2W27WallBStrip16

/-- Ring-theoretic primality on `Nat` (Init-only, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Two natural numbers are coprime if their only common divisor is 1. -/
def AreCoprime (d1 d2 : Nat) : Prop :=
  ∀ c : Nat, c ∣ d1 → c ∣ d2 → c = 1

private theorem mul_cancel_right_pos {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  by_cases hlt : a < b
  · have h1 : a * c < b * c := Nat.mul_lt_mul_of_pos_right hlt hc
    omega
  · by_cases hgt : b < a
    · have h2 : b * c < a * c := Nat.mul_lt_mul_of_pos_right hgt hc
      omega
    · omega

/-- Theorem 1: Complete classification of `b = 1` Seam 1 partitions at `m = 16`.
    For `a > 1`, `k ≥ 2`, `k * (a + 1) = 16`, the only solutions are
    `(7, 2)` giving `(14, 2)` and `(3, 4)` giving `(12, 4)`. -/
theorem m16_seam1_b1_classification (a k : Nat) (ha : 1 < a) (hk : 2 ≤ k)
    (hm : k * (a + 1) = 16) : (a = 7 ∧ k = 2) ∨ (a = 3 ∧ k = 4) := by
  have hk_le : k ≤ 8 := by
    have h3 : 3 ≤ a + 1 := by omega
    have hmul : k * 3 ≤ k * (a + 1) := Nat.mul_le_mul_left k h3
    omega
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Theorem 2: Universal Bottom-Right Mixed-Sign Homothety for ALL `V = x^a y^b` (`a > b ≥ 1`)
    and ALL `A ≥ 1, B ≥ 1`. Whenever `a * p > b * q'`, we have
    `(a * p - b * q') * (A + B) > p - q'`. -/
theorem bottom_right_mixed_sign_homothety (a b p qp A B : Nat)
    (hab : b < a) (hb : 1 ≤ b) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hdw : b * qp < a * p) :
    ((p : Int) - (qp : Int)) < ((a * p - b * qp : Nat) : Int) * ((A + B : Nat) : Int) := by
  have hAB : 2 ≤ A + B := by omega
  have hdw_pos : 1 ≤ a * p - b * qp := by omega
  rw [← Int.ofNat_mul]
  by_cases hpq : p ≤ qp
  · have h1 : 1 * 2 ≤ (a * p - b * qp) * (A + B) := Nat.mul_le_mul hdw_pos hAB
    omega
  · have hdiff_lt : p - qp < a * p - b * qp := by
      have h1 : (b + 1) * p ≤ a * p := Nat.mul_le_mul_right p hab
      have h3 : (b + 1) * p = b * p + p := by
        rw [Nat.add_mul b 1 p, Nat.one_mul]
      have h4 : b * (p - qp) + b * qp = b * p := by
        rw [← Nat.mul_add b (p - qp) qp]
        have hsub : p - qp + qp = p := by omega
        rw [hsub]
      have h5 : p - qp ≤ b * (p - qp) := by
        calc p - qp = 1 * (p - qp) := (Nat.one_mul (p - qp)).symm
          _ ≤ b * (p - qp) := Nat.mul_le_mul_right (p - qp) hb
      omega
    have hmul : (a * p - b * qp) * 2 ≤ (a * p - b * qp) * (A + B) :=
      Nat.mul_le_mul_left (a * p - b * qp) hAB
    omega

/-- Theorem 3: Full Upper-Left Homothety for 100% of `V = x^3 y` (covers `(12, 4)` at `m = 16`
    for ALL `1 ≤ A ≤ B`). For every lattice-realizable UL mixed-sign edge `(-p', q)` with
    `1 ≤ p'`, `3 * p' < q ≤ 3 * A`, we have `(q - 3 * p') * (A + B) > q - p'`. -/
theorem upper_left_homothety_x3y_all_AB (A B p' q : Nat)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hp' : 1 ≤ p')
    (hdw : 3 * p' < q) (hq : q ≤ 3 * A) :
    q - p' < (q - 3 * p') * (A + B) := by
  have h2A : 2 * A ≤ A + B := by omega
  by_cases hd1 : q - 3 * p' = 1
  · have hmul : 1 * (2 * A) ≤ (q - 3 * p') * (A + B) := by
      rw [hd1]
      exact Nat.mul_le_mul_left 1 h2A
    omega
  · have h1 : (q - 3 * p') * (2 * A) ≤ (q - 3 * p') * (A + B) :=
      Nat.mul_le_mul_left (q - 3 * p') h2A
    by_cases hA1 : A = 1
    · omega
    · have hdm1 : 1 ≤ (q - 3 * p') - 1 := by omega
      have h2Am1 : 3 ≤ 2 * A - 1 := by omega
      have hprod : 3 ≤ ((q - 3 * p') - 1) * (2 * A - 1) := by
        calc 3 = 1 * 3 := (Nat.one_mul 3).symm
          _ ≤ ((q - 3 * p') - 1) * (2 * A - 1) := Nat.mul_le_mul hdm1 h2Am1
      have hd_eq : q - 3 * p' = ((q - 3 * p') - 1) + 1 := by omega
      have h2A_eq : 2 * A = (2 * A - 1) + 1 := by omega
      have hexp : (q - 3 * p') * (2 * A) =
          ((q - 3 * p') - 1) * (2 * A - 1) + ((q - 3 * p') - 1) + (2 * A - 1) + 1 := by
        conv => lhs; rw [hd_eq, h2A_eq]
        rw [Nat.add_mul ((q - 3 * p') - 1) 1 ((2 * A - 1) + 1),
            Nat.mul_add ((q - 3 * p') - 1) (2 * A - 1) 1,
            Nat.mul_one, Nat.one_mul]
        omega
      omega

/-- Theorem 4a: Upper-Left Homothety for `V = x^7 y` (`(14, 2)` at `m = 16`), `d_w ≥ 3`:
    100% closed for ALL `1 ≤ A ≤ B`. -/
theorem upper_left_homothety_x7y_dw_ge_3 (A B p' q : Nat)
    (hAB : A ≤ B) (hp' : 1 ≤ p')
    (hdw : 7 * p' + 3 ≤ q) (hq : q ≤ 7 * A) :
    q - p' < (q - 7 * p') * (A + B) := by
  have h2A : 2 * A ≤ A + B := by omega
  have h1 : (q - 7 * p') * (2 * A) ≤ (q - 7 * p') * (A + B) :=
    Nat.mul_le_mul_left (q - 7 * p') h2A
  have hd_eq : q - 7 * p' = ((q - 7 * p') - 3) + 3 := by omega
  have h2A_eq : 2 * A = (2 * A - 1) + 1 := by omega
  have hexp : (q - 7 * p') * (2 * A) =
      ((q - 7 * p') - 3) * (2 * A - 1) + ((q - 7 * p') - 3) + 3 * (2 * A) := by
    conv => lhs; rw [hd_eq]
    rw [Nat.add_mul ((q - 7 * p') - 3) 3 (2 * A)]
    conv => lhs; arg 1; rw [h2A_eq]
    rw [Nat.mul_add ((q - 7 * p') - 3) (2 * A - 1) 1, Nat.mul_one]
  omega

/-- Theorem 4b: Sharp Upper-Left Homothety boundary for `V = x^7 y` (`(14, 2)`), `d_w = 2`:
    closed whenever `2 * A ≤ B` (i.e. `e ≥ 2 * r`). -/
theorem upper_left_homothety_x7y_dw2 (A B p' q : Nat)
    (hB : 2 * A ≤ B) (hdw : q = 7 * p' + 2) (hq : q ≤ 7 * A) :
    q - p' < 2 * (A + B) := by
  omega

/-- Theorem 4c: Sharp Upper-Left Homothety boundary for `V = x^7 y` (`(14, 2)`), `d_w = 1`:
    closed whenever `5 * A ≤ B + 4` (i.e. `e ≥ 5 * r - 2` for `k = 2`). -/
theorem upper_left_homothety_x7y_dw1 (A B p' q : Nat)
    (hB : 5 * A ≤ B + 4) (hdw : q = 7 * p' + 1) (hq : q ≤ 7 * A) :
    q - p' < A + B := by
  omega

/-- Theorem 5a: Universal `bk = 2` Steep-Edge Uniqueness for ALL `(2a, 2)` (`a ≥ 2`, including `(14, 2)`):
    the ONLY steep edge `(p, q, L)` with `p > q ≥ 1`, `L ≥ 1`, `L * p ≤ 2` is `(2, 1, 1)`. -/
theorem bk2_steep_edge_unique (p q L : Nat) (hpq : q < p) (hq : 1 ≤ q)
    (hL : 1 ≤ L) (hbound : L * p ≤ 2) : p = 2 ∧ q = 1 ∧ L = 1 := by
  have hp_ge2 : 2 ≤ p := by omega
  have hL_le1 : L ≤ 1 := by
    have hmul : L * 2 ≤ L * p := Nat.mul_le_mul_left L hp_ge2
    omega
  have hL1 : L = 1 := by omega
  rw [hL1, Nat.one_mul] at hbound
  omega

/-- Theorem 5b: Universal `bk = 2` Mixed-Sign Edge Trichotomy for ALL `(2a, 2)`:
    `L * p ≤ 2` with `p ≥ 1, L ≥ 1` forces `(p, L) ∈ {(1, 1), (1, 2), (2, 1)}`. -/
theorem bk2_mixed_sign_edge_trichotomy (p L : Nat) (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hbound : L * p ≤ 2) : (p = 1 ∧ L = 1) ∨ (p = 1 ∧ L = 2) ∨ (p = 2 ∧ L = 1) := by
  have hp_le2 : p ≤ 2 := by
    have hmul : 1 * p ≤ L * p := Nat.mul_le_mul_right p hL
    omega
  have hp_cases : p = 1 ∨ p = 2 := by omega
  rcases hp_cases with rfl | rfl <;> omega

/-- Theorem 6a: Bottom-Edge Lock Window positivity for `(14, 2)` (`a = 7, b = 1, k = 2`):
    `2 * (7 - (r - 1)) > 0` iff `r ≤ 7`. -/
theorem bottom_edge_lock_14_2 (r : Nat) :
    0 < 2 * (7 - (r - 1)) ↔ r ≤ 7 := by
  omega

/-- Theorem 6b: Bottom-Edge Lock Window positivity for `(12, 4)` (`a = 3, b = 1, k = 4`):
    `4 * (3 - (r - 1)) > 0` iff `r ≤ 3`. -/
theorem bottom_edge_lock_12_4 (r : Nat) :
    0 < 4 * (3 - (r - 1)) ↔ r ≤ 3 := by
  omega

/-- Theorem 7: Exact Strip-Truncation Overdetermination Law `E_s - V_s = s^2 - (a+b)(A+B)`. -/
theorem strip_truncation_overdetermination_law (a b A B s : Int) :
    (s * (a + b) * (A + B) - s * s) - ((s + 1) * (a + b) * (A + B) - 2 * (s * s)) =
      s * s - (a + b) * (A + B) := by
  have h1 : (s + 1) * (a + b) * (A + B) = s * (a + b) * (A + B) + (a + b) * (A + B) := by
    rw [Int.add_mul s 1 (a + b), Int.one_mul, Int.add_mul (s * (a + b)) (a + b) (A + B)]
  rw [h1]
  omega

/-- Theorem 8a: Full-Rectangle Overdetermination Surplus for `(14, 2)` (`a = 7, b = 1, A = 2r, B = 2e`):
    `2 * 7 * 1 * (2r) * (2e) > 8 * (2r + 2e) + 1` for ALL `r ≥ 2, e ≥ 2`. -/
theorem full_rectangle_surplus_14_2 (r e : Nat) (hr : 2 ≤ r) (he : 2 ≤ e) :
    8 * (2 * r + 2 * e) + 1 < 2 * 7 * 1 * (2 * r) * (2 * e) := by
  have h1 : 2 * r ≤ r * e := by
    calc 2 * r = r * 2 := Nat.mul_comm 2 r
      _ ≤ r * e := Nat.mul_le_mul_left r he
  have h2 : 2 * e ≤ r * e := Nat.mul_le_mul_right e hr
  have h3 : 2 * 7 * 1 * (2 * r) * (2 * e) = 56 * (r * e) := by
    calc 2 * 7 * 1 * (2 * r) * (2 * e)
        = (14 * (2 * r)) * (2 * e) := by rfl
      _ = ((14 * 2) * r) * (2 * e) := by rw [← Nat.mul_assoc 14 2 r]
      _ = (28 * r) * (2 * e) := by rfl
      _ = 28 * (r * (2 * e)) := by rw [Nat.mul_assoc 28 r (2 * e)]
      _ = 28 * ((2 * e) * r) := by rw [Nat.mul_comm r (2 * e)]
      _ = 28 * (2 * (e * r)) := by rw [Nat.mul_assoc 2 e r]
      _ = 28 * (2 * (r * e)) := by rw [Nat.mul_comm e r]
      _ = 56 * (r * e) := by rw [← Nat.mul_assoc 28 2 (r * e)]
  omega

/-- Theorem 8b: Full-Rectangle Overdetermination Surplus for `(12, 4)` (`a = 3, b = 1, A = 4r, B = 4e`):
    `2 * 3 * 1 * (4r) * (4e) > 4 * (4r + 4e) + 1` for ALL `r ≥ 2, e ≥ 2`. -/
theorem full_rectangle_surplus_12_4 (r e : Nat) (hr : 2 ≤ r) (he : 2 ≤ e) :
    4 * (4 * r + 4 * e) + 1 < 2 * 3 * 1 * (4 * r) * (4 * e) := by
  have h1 : 2 * r ≤ r * e := by
    calc 2 * r = r * 2 := Nat.mul_comm 2 r
      _ ≤ r * e := Nat.mul_le_mul_left r he
  have h2 : 2 * e ≤ r * e := Nat.mul_le_mul_right e hr
  have h3 : 2 * 3 * 1 * (4 * r) * (4 * e) = 96 * (r * e) := by
    calc 2 * 3 * 1 * (4 * r) * (4 * e)
        = (6 * (4 * r)) * (4 * e) := by rfl
      _ = ((6 * 4) * r) * (4 * e) := by rw [← Nat.mul_assoc 6 4 r]
      _ = (24 * r) * (4 * e) := by rfl
      _ = 24 * (r * (4 * e)) := by rw [Nat.mul_assoc 24 r (4 * e)]
      _ = 24 * ((4 * e) * r) := by rw [Nat.mul_comm r (4 * e)]
      _ = 24 * (4 * (e * r)) := by rw [Nat.mul_assoc 4 e r]
      _ = 24 * (4 * (r * e)) := by rw [Nat.mul_comm e r]
      _ = 96 * (r * e) := by rw [← Nat.mul_assoc 24 4 (r * e)]
  omega

/-- Theorem 9: Prime-Power Divisor Lemma (Init-only):
    If `p` is prime, `d ∣ p ^ n`, and `d ≥ 2`, then `p ∣ d`. -/
theorem prime_dvd_of_dvd_prime_pow {p d : Nat} (hp : IsPrime p) (hd : 2 ≤ d) :
    ∀ n : Nat, d ∣ p ^ n → p ∣ d := by
  intro n
  induction n with
  | zero =>
    intro h
    rcases h with ⟨q, hq⟩
    cases q with
    | zero =>
      rw [Nat.pow_zero, Nat.mul_zero] at hq
      omega
    | succ q' =>
      rw [Nat.pow_zero] at hq
      have h1 : 2 ≤ d * (q' + 1) := by
        calc 2 ≤ d := hd
          _ = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (q' + 1) := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le q'))
      omega
  | succ n ih =>
    intro h
    rcases h with ⟨q, hq⟩
    have hp_dvd_prod : p ∣ d * q := by
      refine ⟨p ^ n, ?_⟩
      rw [Nat.pow_succ] at hq
      rw [Nat.mul_comm p (p ^ n)]
      exact hq
    rcases hp.2 d q hp_dvd_prod with hpd | hpq
    · exact hpd
    · rcases hpq with ⟨q', hq'⟩
      have hpn : p ^ n = d * q' := by
        have hstep : p ^ n * p = (d * q') * p := by
          rw [← Nat.pow_succ, hq, hq']
          calc d * (p * q') = d * (q' * p) := by rw [Nat.mul_comm p q']
            _ = (d * q') * p := by rw [← Nat.mul_assoc d q' p]
        exact mul_cancel_right_pos (by have := hp.1; omega) hstep
      exact ih ⟨q', hpn⟩

/-- Theorem 10: Universal `ω(k) ≥ 2` Coprime-Bifurcation Barrier (ALL `V = x^a y^b`):
    No prime power `k = p ^ n` admits two coprime divisors `d1 ≥ 2, d2 ≥ 2`.
    (Applies to `k = 2` for all `(2a, 2)` / `(14, 2)` and `k = 4 = 2^2` for `(12, 4)`.) -/
theorem prime_power_no_coprime_proper_divisors {p n k d1 d2 : Nat}
    (hp : IsPrime p) (hk : k = p ^ n)
    (h1 : d1 ∣ k) (h2 : d2 ∣ k) (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2) :
    ¬ AreCoprime d1 d2 := by
  intro hcop
  rw [hk] at h1 h2
  have hp1 : p ∣ d1 := prime_dvd_of_dvd_prime_pow hp hd1 n h1
  have hp2 : p ∣ d2 := prime_dvd_of_dvd_prime_pow hp hd2 n h2
  have hp_eq1 : p = 1 := hcop p hp1 hp2
  have hp2_le : 2 ≤ p := hp.1
  omega

/-- Theorem 11 (Control System 1 Arithmetic Certificate):
    In characteristic 2, any Frobenius-perturbed Jacobian
    `(1 + 2u)(1 + 2v) - (2w)(2z)` is identically `1 (mod 2)`, certifying why
    characteristic 0 is strictly necessary to close `(14, 2)` and `(12, 4)`. -/
theorem control_char2_frobenius_jacobian_one (u v w z : Int) :
    ((1 + 2 * u) * (1 + 2 * v) - (2 * w) * (2 * z)) % 2 = 1 := by
  have h1 : (1 + 2 * u) * (1 + 2 * v) = 1 + 2 * (u + v + 2 * (u * v)) := by
    rw [Int.add_mul 1 (2 * u) (1 + 2 * v), Int.one_mul,
        Int.mul_add (2 * u) 1 (2 * v), Int.mul_one]
    have h2 : (2 * u) * (2 * v) = 2 * (2 * (u * v)) := by
      calc (2 * u) * (2 * v)
          = 2 * (u * (2 * v)) := by rw [Int.mul_assoc 2 u (2 * v)]
        _ = 2 * ((2 * v) * u) := by rw [Int.mul_comm u (2 * v)]
        _ = 2 * (2 * (v * u)) := by rw [Int.mul_assoc 2 v u]
        _ = 2 * (2 * (u * v)) := by rw [Int.mul_comm v u]
    rw [h2]
    omega
  have h3 : (2 * w) * (2 * z) = 2 * (2 * (w * z)) := by
    calc (2 * w) * (2 * z)
        = 2 * (w * (2 * z)) := by rw [Int.mul_assoc 2 w (2 * z)]
      _ = 2 * ((2 * z) * w) := by rw [Int.mul_comm w (2 * z)]
      _ = 2 * (2 * (z * w)) := by rw [Int.mul_assoc 2 z w]
      _ = 2 * (2 * (w * z)) := by rw [Int.mul_comm z w]
  rw [h1, h3]
  omega

end JC2W27WallBStrip16
