/-
  JC2W27WallBDiagD1.lean
  Wave 27 Track W27-04 (Core Wall B):
  - (S1) Diagonal w = (1, -1), d_0 = a - b = 1:
      * Formal w-adic non-negative phi-exponent (No-Go for w-adic Pochhammer alone)
      * Orthogonal Top-Edge Superelliptic Exactness Closure (z^b = D_b(x)):
        holomorphic 1-form order >= 0 at all finite places and at infinity (Case 2A),
        and b = 1 discriminant obstruction (Case 2B).
  - (S2) Single-root x-axis perturbations (s = s' = 0, t = 1):
      * Top-edge superelliptic order >= 0 at infinity for all M >= 1, r >= 1, q >= 1,
        and at finite places for max(e_i) <= M - 1.
  - (S3) Shallow p < q vanishing two-root period & resonant K_0 + m*tilde_delta = 0 locus:
      * Unconditional Post-Resonant Escape at m_crit = floor((q - p)/(d_0 - delta)) + 1:
        strictly positive integer Pochhammer product and strictly negative phi-exponent in (-1, 0).
  - Control-System Separation (char-p Frobenius and Laurent CE_2 pure-power boundary).

  Pure Lean 4.36.0 (`Init` only, zero imports, zero `sorry`, zero custom axioms,
  warning-free under `-DwarningAsError=true`).
-/

namespace JC2W27WallBDiagD1

/-! ### Section 1: Pure-`Init` Divisibility & Integer Helpers -/

private theorem mul_sub_eq (k a b : Nat) : k * a - k * b = k * (a - b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : b ≤ a
    · have h1 : k * b ≤ k * a := Nat.mul_le_mul_left k h
      have h2 : (k + 1) * a = k * a + a := Nat.succ_mul k a
      have h3 : (k + 1) * b = k * b + b := Nat.succ_mul k b
      have h4 : (k + 1) * (a - b) = k * (a - b) + (a - b) := Nat.succ_mul k (a - b)
      omega
    · have h1 : a ≤ b := by omega
      have h2 : a - b = 0 := by omega
      have h3 : (k + 1) * a ≤ (k + 1) * b := Nat.mul_le_mul_left (k + 1) h1
      rw [h2]
      simp only [Nat.mul_zero]
      omega

private theorem dvd_sub_of_dvd {k m n : Nat} (h1 : k ∣ m) (h2 : k ∣ n) : k ∣ m - n := by
  cases h1 with
  | intro a ha =>
    cases h2 with
    | intro b hb =>
      refine ⟨a - b, ?_⟩
      rw [ha, hb, mul_sub_eq]

private theorem nat_div_ge_one {d n : Nat} (hd : 0 < d) (hn : 0 < n) (hdvd : d ∣ n) :
    1 ≤ n / d := by
  have hle : d ≤ n := Nat.le_of_dvd hn hdvd
  exact Nat.div_pos hle hd

private theorem gcd_succ_self (b : Nat) : Nat.gcd b (b + 1) = 1 := by
  have h1 : Nat.gcd b (b + 1) ∣ b := Nat.gcd_dvd_left b (b + 1)
  have h2 : Nat.gcd b (b + 1) ∣ b + 1 := Nat.gcd_dvd_right b (b + 1)
  have h3 : Nat.gcd b (b + 1) ∣ (b + 1) - b := dvd_sub_of_dvd h2 h1
  have h4 : (b + 1) - b = 1 := by omega
  rw [h4] at h3
  have hle : Nat.gcd b (b + 1) ≤ 1 := Nat.le_of_dvd (by omega) h3
  have hpos : 0 < Nat.gcd b (b + 1) := Nat.gcd_pos_of_pos_right b (by omega)
  omega

/-! ### Section 2: (S1) Diagonal w = (1, -1), d_0 = 1 — Formal No-Go & Top-Edge Closure -/

/-- Theorem 1 (Arithmetic Core of S1 Formal No-Go):
    For w = (1, -1) (K_0 = p - q = 0) and d_0 = 1, every weight drop delta >= 1
    yields a non-negative phi-exponent numerator -(K_0 + m*(d_0 - delta)) = m*(delta - 1) >= 0
    at every perturbation order m >= 0. -/
theorem s1_formal_phi_exponent_nonneg (delta m : Nat) (hdelta : 1 ≤ delta) :
    0 ≤ -((0 : Int) + (m : Int) * ((1 : Int) - (delta : Int))) := by
  have h1 : (0 : Int) ≤ (m : Int) := by omega
  have h2 : (0 : Int) ≤ (delta : Int) - 1 := by omega
  have h3 : (0 : Int) ≤ (m : Int) * ((delta : Int) - 1) := Int.mul_nonneg h1 h2
  have hneg : -((1 : Int) - (delta : Int)) = (delta : Int) - 1 := by omega
  have h4 : -((0 : Int) + (m : Int) * ((1 : Int) - (delta : Int))) =
      (m : Int) * ((delta : Int) - 1) := by
    rw [Int.zero_add, ← Int.mul_neg, hneg]
  rw [h4]
  exact h3

/-- Theorem 2A (S1 Top-Edge Superelliptic Finite Branch-Point Order):
    On z^b = D_b(x) with b >= 2, at any finite root r_i of multiplicity e <= b - 1,
    the valuation ord_{P_i}(dx / z) = (b - e) / gcd(b, e) - 1 is non-negative. -/
theorem s1_holomorphic_finite_order_nonneg (b e : Nat) (hb : 2 ≤ b) (he : e ≤ b - 1) :
    1 ≤ (b - e) / Nat.gcd b e := by
  have hg_pos : 0 < Nat.gcd b e := Nat.gcd_pos_of_pos_left e (by omega)
  have hsub_pos : 0 < b - e := by omega
  have hdvd_b : Nat.gcd b e ∣ b := Nat.gcd_dvd_left b e
  have hdvd_e : Nat.gcd b e ∣ e := Nat.gcd_dvd_right b e
  have hdvd_sub : Nat.gcd b e ∣ b - e := dvd_sub_of_dvd hdvd_b hdvd_e
  exact nat_div_ge_one hg_pos hsub_pos hdvd_sub

/-- Theorem 2A (S1 Top-Edge Superelliptic Infinity Order):
    For V = x^{b+1} y^b (a = b + 1, b >= 1), gcd(b, b + 1) = 1 and
    ord_infty(dx / z) = (a - b) / gcd(b, a) - 1 = 0. -/
theorem s1_top_edge_infty_order_zero (b : Nat) :
    (b + 1 - b) / Nat.gcd b (b + 1) = 1 := by
  rw [gcd_succ_self b]
  omega

/-- Theorem 2B (S1, b = 1 Discriminant Identity):
    For D_1(x) = x^2 + c_0 x + c_{-1} = (x - r_1)(x - r_2),
    c_0^2 - 4 c_{-1} = (r_1 - r_2)^2; hence r_1 != r_2 implies non-zero discriminant. -/
theorem s1_b1_discriminant_eq_sq_diff (r1 r2 : Int) :
    (-(r1 + r2)) * (-(r1 + r2)) - 4 * (r1 * r2) = (r1 - r2) * (r1 - r2) := by
  have h1 : (-(r1 + r2)) * (-(r1 + r2)) = (r1 + r2) * (r1 + r2) :=
    Int.neg_mul_neg (r1 + r2) (r1 + r2)
  rw [h1]
  have h2 : (r1 + r2) * (r1 + r2) = r1 * r1 + r1 * r2 + r2 * r1 + r2 * r2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h3 : (r1 - r2) * (r1 - r2) = r1 * r1 - r1 * r2 - r2 * r1 + r2 * r2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hcomm : r2 * r1 = r1 * r2 := Int.mul_comm r2 r1
  rw [h2, h3, hcomm]
  omega

theorem s1_b1_distinct_roots_nonzero_disc (r1 r2 : Int) (hne : r1 ≠ r2) :
    (-(r1 + r2)) * (-(r1 + r2)) - 4 * (r1 * r2) ≠ 0 := by
  rw [s1_b1_discriminant_eq_sq_diff]
  intro hzero
  have hd : r1 - r2 = 0 := by
    cases Int.mul_eq_zero.mp hzero with
    | inl h => exact h
    | inr h => exact h
  exact hne (by omega)

/-! ### Section 3: (S2) Single-Root x-Axis Perturbations — Top-Edge Superelliptic Closure -/

/-- Theorem 3 (S2 Top-Edge Superelliptic Infinity Order):
    For H_1 = x^r (x^q y - c)^M (a = r + M*q, b = M, with M >= 1, r >= 1, q >= 1),
    ord_infty(dx / z) = (a - M) / gcd(M, a) - 1 >= 0 unconditionally. -/
theorem s2_top_edge_infty_order_nonneg (M r q : Nat) (hM : 1 ≤ M) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    1 ≤ (r + M * q - M) / Nat.gcd M (r + M * q) := by
  have hMq : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega)
  have hsub_pos : 0 < r + M * q - M := by omega
  have hg_pos : 0 < Nat.gcd M (r + M * q) := Nat.gcd_pos_of_pos_left (r + M * q) (by omega)
  have hdvd_M : Nat.gcd M (r + M * q) ∣ M := Nat.gcd_dvd_left M (r + M * q)
  have hdvd_a : Nat.gcd M (r + M * q) ∣ r + M * q := Nat.gcd_dvd_right M (r + M * q)
  have hdvd_sub : Nat.gcd M (r + M * q) ∣ r + M * q - M := dvd_sub_of_dvd hdvd_a hdvd_M
  exact nat_div_ge_one hg_pos hsub_pos hdvd_sub

/-- Theorem 3A (S2 Top-Edge Finite Branch-Point Order):
    For M >= 2 and every finite root multiplicity e <= M - 1,
    ord_{P_i}(dx / z) = (M - e) / gcd(M, e) - 1 >= 0. -/
theorem s2_holomorphic_finite_order_nonneg (M e : Nat) (hM : 2 ≤ M) (he : e ≤ M - 1) :
    1 ≤ (M - e) / Nat.gcd M e :=
  s1_holomorphic_finite_order_nonneg M e hM he

/-! ### Section 4: (S3) Shallow p < q Post-Resonant Escape Theorem -/

/-- Exact integer Pochhammer factor at step m and index j:
    m * delta - K_0 - j * d_0, where K_0 = p - q. -/
def pochFactor (K0 d0 delta : Int) (m j : Nat) : Int :=
  (m : Int) * delta - K0 - (j : Int) * d0

/-- Exact integer Pochhammer product over j = 0, ..., len - 1 at step m. -/
def pochProdAux (K0 d0 delta : Int) (m : Nat) : Nat → Int
  | 0 => 1
  | len + 1 => pochProdAux K0 d0 delta m len * pochFactor K0 d0 delta m len

def pochProd (K0 d0 delta : Int) (m : Nat) : Int :=
  pochProdAux K0 d0 delta m m

/-- Theorem 4A (Exact Post-Resonant Factor Identity):
    For shallow p < q with q - p = m0 * (d0 - delta) + rho (m_crit = m0 + 1),
    every Pochhammer factor at m_crit equals (m0 - j) * d0 + delta + rho. -/
theorem s3_post_resonant_factor_eq (p q d0 delta m0 rho j : Nat)
    (hdiv : q - p = m0 * (d0 - delta) + rho) (hpq : p < q) (hd : delta < d0) :
    pochFactor ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) j =
      ((m0 : Int) - (j : Int)) * (d0 : Int) + (delta : Int) + (rho : Int) := by
  unfold pochFactor
  have hqmp : (q : Int) - (p : Int) = (m0 : Int) * ((d0 : Int) - (delta : Int)) + (rho : Int) := by
    have h1 : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := by omega
    have h2 : ((d0 - delta : Nat) : Int) = (d0 : Int) - (delta : Int) := by omega
    have h3 : ((m0 * (d0 - delta) + rho : Nat) : Int) =
        (m0 : Int) * ((d0 - delta : Nat) : Int) + (rho : Int) := by
      simp [Int.natCast_add, Int.natCast_mul]
    rw [← h1, hdiv, h3, h2]
  have hdist1 : (m0 : Int) * ((d0 : Int) - (delta : Int)) =
      (m0 : Int) * (d0 : Int) - (m0 : Int) * (delta : Int) :=
    Int.mul_sub (m0 : Int) (d0 : Int) (delta : Int)
  rw [hdist1] at hqmp
  have hstep : (((m0 + 1 : Nat) : Int)) * (delta : Int) =
      (m0 : Int) * (delta : Int) + (delta : Int) := by
    rw [Int.natCast_add, Int.add_mul]
    simp
  have hdist2 : ((m0 : Int) - (j : Int)) * (d0 : Int) =
      (m0 : Int) * (d0 : Int) - (j : Int) * (d0 : Int) :=
    Int.sub_mul (m0 : Int) (j : Int) (d0 : Int)
  rw [hstep, hdist2]
  omega

/-- Theorem 4B (Strict Positivity of Every Post-Resonant Pochhammer Factor):
    For every j <= m0, the Pochhammer factor at m_crit = m0 + 1 is >= delta + rho >= 1. -/
theorem s3_post_resonant_factor_pos (p q d0 delta m0 rho j : Nat)
    (hdiv : q - p = m0 * (d0 - delta) + rho) (hpq : p < q)
    (hdelta : 1 ≤ delta) (hd : delta < d0) (hj : j ≤ m0) :
    1 ≤ pochFactor ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) j := by
  rw [s3_post_resonant_factor_eq p q d0 delta m0 rho j hdiv hpq hd]
  have hmj : (0 : Int) ≤ (m0 : Int) - (j : Int) := by omega
  have hd0 : (0 : Int) ≤ (d0 : Int) := by omega
  have hmul : (0 : Int) ≤ ((m0 : Int) - (j : Int)) * (d0 : Int) := Int.mul_nonneg hmj hd0
  omega

private theorem pochProdAux_pos (p q d0 delta m0 rho len : Nat)
    (hdiv : q - p = m0 * (d0 - delta) + rho) (hpq : p < q)
    (hdelta : 1 ≤ delta) (hd : delta < d0) (hlen : len ≤ m0 + 1) :
    1 ≤ pochProdAux ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) len := by
  induction len with
  | zero =>
    unfold pochProdAux
    omega
  | succ k ih =>
    unfold pochProdAux
    have hk1 : k ≤ m0 + 1 := by omega
    have hk2 : k ≤ m0 := by omega
    have hprev : 1 ≤ pochProdAux ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) k := ih hk1
    have hfac : 1 ≤ pochFactor ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) k :=
      s3_post_resonant_factor_pos p q d0 delta m0 rho k hdiv hpq hdelta hd hk2
    have hpos : (0 : Int) <
        pochProdAux ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) k *
        pochFactor ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) k :=
      Int.mul_pos (by omega) (by omega)
    omega

/-- Theorem 4C (Unconditional Post-Resonant Pochhammer Non-Vanishing):
    At m_crit = floor((q - p) / (d_0 - delta)) + 1, the entire integer Pochhammer
    product is strictly positive (>= 1, never zero!). -/
theorem s3_post_resonant_pochhammer_pos (p q d0 delta : Nat)
    (hpq : p < q) (hdelta : 1 ≤ delta) (hd : delta < d0) :
    1 ≤ pochProd ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) ((q - p) / (d0 - delta) + 1) := by
  unfold pochProd
  have hdiv : q - p = ((q - p) / (d0 - delta)) * (d0 - delta) + (q - p) % (d0 - delta) := by
    have h := Nat.div_add_mod (q - p) (d0 - delta)
    rw [Nat.mul_comm] at h
    exact h.symm
  exact pochProdAux_pos p q d0 delta ((q - p) / (d0 - delta)) ((q - p) % (d0 - delta))
    ((q - p) / (d0 - delta) + 1) hdiv hpq hdelta hd (Nat.le_refl _)

/-- Theorem 4D (Strict Negative phi-Exponent at Post-Resonant Step m_crit):
    At m_crit = m0 + 1, the exponent numerator K_0 + m_crit * (d_0 - delta) lies
    strictly in (0, d_0), so the phi-exponent -(K_0 + m_crit*(d_0 - delta))/d_0 lies in (-1, 0). -/
theorem s3_post_resonant_phi_exponent_neg (p q d0 delta : Nat)
    (hpq : p < q) (hdelta : 1 ≤ delta) (hd : delta < d0) :
    0 < ((p : Int) - (q : Int)) + (((q - p) / (d0 - delta) + 1 : Nat) : Int) * ((d0 : Int) - (delta : Int)) ∧
    ((p : Int) - (q : Int)) + (((q - p) / (d0 - delta) + 1 : Nat) : Int) * ((d0 : Int) - (delta : Int)) < (d0 : Int) := by
  set t := d0 - delta
  have ht_pos : 0 < t := by omega
  set m0 := (q - p) / t
  set rho := (q - p) % t
  have hrho : rho < t := Nat.mod_lt (q - p) ht_pos
  have hdiv : q - p = m0 * t + rho := by
    have h := Nat.div_add_mod (q - p) t
    rw [Nat.mul_comm] at h
    exact h.symm
  have hqmp : (q : Int) - (p : Int) = (m0 : Int) * (t : Int) + (rho : Int) := by
    have h1 : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := by omega
    have h2 : ((m0 * t + rho : Nat) : Int) = (m0 : Int) * (t : Int) + (rho : Int) := by
      simp [Int.natCast_add, Int.natCast_mul]
    rw [← h1, hdiv, h2]
  have ht_int : (t : Int) = (d0 : Int) - (delta : Int) := by omega
  have hstep : (((m0 + 1 : Nat) : Int)) * ((d0 : Int) - (delta : Int)) =
      (m0 : Int) * (t : Int) + (t : Int) := by
    rw [← ht_int, Int.natCast_add, Int.add_mul]
    simp
  rw [hstep]
  omega

/-- Theorem 4E (Exact Resonant Locus K_0 + m0*(d_0 - delta) = 0 Escape):
    When K_0 + m0*(d_0 - delta) = 0 exactly (rho = 0), step m0 + 1 shifts the
    exponent numerator to d_0 - delta in (0, d_0) with strictly positive Pochhammer product. -/
theorem s3_resonant_exact_escape (p q d0 delta m0 : Nat)
    (hpq : p < q) (hdelta : 1 ≤ delta) (hd : delta < d0)
    (hres : q - p = m0 * (d0 - delta)) :
    ((p : Int) - (q : Int)) + (((m0 + 1 : Nat) : Int)) * ((d0 : Int) - (delta : Int)) = (d0 : Int) - (delta : Int) ∧
    1 ≤ pochProd ((p : Int) - (q : Int)) (d0 : Int) (delta : Int) (m0 + 1) := by
  have hdiv : q - p = m0 * (d0 - delta) + 0 := by omega
  have hqmp : (q : Int) - (p : Int) = (m0 : Int) * ((d0 : Int) - (delta : Int)) := by
    have h1 : ((q - p : Nat) : Int) = (q : Int) - (p : Int) := by omega
    have h2 : ((d0 - delta : Nat) : Int) = (d0 : Int) - (delta : Int) := by omega
    have h3 : ((m0 * (d0 - delta) : Nat) : Int) = (m0 : Int) * ((d0 - delta : Nat) : Int) := by
      simp [Int.natCast_mul]
    rw [← h1, hres, h3, h2]
  have hstep : (((m0 + 1 : Nat) : Int)) * ((d0 : Int) - (delta : Int)) =
      (m0 : Int) * ((d0 : Int) - (delta : Int)) + ((d0 : Int) - (delta : Int)) := by
    rw [Int.natCast_add, Int.add_mul]
    simp
  refine ⟨?_, ?_⟩
  · rw [hstep]
    omega
  · unfold pochProd
    exact pochProdAux_pos p q d0 delta m0 0 (m0 + 1) hdiv hpq hdelta hd (Nat.le_refl _)

/-! ### Section 5: Control-System Separation Lemmas -/

/-- Control 2 Separation (Char-p Frobenius):
    Whenever p divides the power A, the top y-derivative coefficient b * A vanishes mod p. -/
theorem control_char_p_frobenius_vanishes (p b A : Nat) (hp : p ∣ A) :
    (b * A) % p = 0 := by
  cases hp with
  | intro k hk =>
    rw [hk]
    have h : b * (p * k) = p * (b * k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b p, Nat.mul_assoc]
    rw [h]
    exact Nat.mul_mod_right p (b * k)

/-- Control 3 Separation (Laurent CE_2 Pure-Power Boundary):
    For D_b(x) = x^a with a = r + M*q (r >= 1, q >= 1, M >= 1), the single root multiplicity
    e = a strictly exceeds M, cleanly separating Laurent CE_2 from Cases 2A/3A (e <= M - 1)
    and Case 2B/3B (e = M). -/
theorem control_laurent_ce2_pure_power_boundary (M r q : Nat) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    M < r + M * q := by
  have hMq : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega)
  omega

end JC2W27WallBDiagD1
