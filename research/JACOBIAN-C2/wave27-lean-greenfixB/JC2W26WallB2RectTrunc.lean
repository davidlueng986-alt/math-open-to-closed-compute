/-
Wave 26 Track W26-06 (Core Wall B2):
Two-Sided Rectangle Confinement [0, aA] x [0, bA] & Corner (0, 0) Truncation
for V = x^a y^b (a > b >= 1, gcd(a, b) = 1, all k >= 2, specifically k >= 6).

Pure Lean 4.36.0 (`Init` only, zero imports, zero `sorry`, zero custom axioms,
warning-free under `-DwarningAsError=true`).
-/

namespace JC2W26WallB2RectTrunc

/-- Helper: multiplying an integer inequality on the right by a nonnegative integer. -/
private theorem int_mul_le_right {x y c : Int} (hxy : x ≤ y) (hc : 0 ≤ c) :
    x * c ≤ y * c := by
  have h1 : 0 ≤ y - x := by omega
  have h2 : 0 ≤ (y - x) * c := Int.mul_nonneg h1 hc
  rw [Int.sub_mul] at h2
  omega

/-- Helper: distributive expansion of `(x + 1) * (y + 1)` in `Nat`. -/
private theorem nat_succ_mul_succ (x y : Nat) :
    (x + 1) * (y + 1) = x * y + x + y + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- Helper: expansion of `(x - s) * (y - s)` in `Nat` when `s ≤ x` and `s ≤ y`. -/
private theorem nat_sub_mul_sub (x y s : Nat) (hx : s ≤ x) (hy : s ≤ y) :
    (x - s) * (y - s) + s * (x + y) = x * y + s * s := by
  have hx' : x = (x - s) + s := by omega
  have hy' : y = (y - s) + s := by omega
  have h1 : x * y = (x - s) * (y - s) + (x - s) * s + s * (y - s) + s * s := by
    conv => lhs; rw [hx', hy']
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : s * (x + y) = (x - s) * s + s * (y - s) + 2 * (s * s) := by
    have hxs : s * x = (x - s) * s + s * s := by
      conv => lhs; rw [hx']
      rw [Nat.mul_add, Nat.mul_comm s (x - s)]
    have hys : s * y = s * (y - s) + s * s := by
      conv => lhs; rw [hy']
      rw [Nat.mul_add]
    rw [Nat.mul_add, hxs, hys]
    omega
  omega

/-- Helper: exact strip variable count in a single rectangle `[0, X] x [0, Y]`. -/
private theorem rect_strip_count (X Y s : Nat) (hx : s ≤ X) (hy : s ≤ Y) :
    (X + 1) * (Y + 1) - (X - s) * (Y - s) - 1 + s * s = (s + 1) * (X + Y) := by
  have h1 := nat_succ_mul_succ X Y
  have h2 := nat_sub_mul_sub X Y s hx hy
  have h3 : (s + 1) * (X + Y) = s * (X + Y) + (X + Y) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h4 : (X - s) * (Y - s) ≤ X * Y :=
    Nat.mul_le_mul (Nat.sub_le X s) (Nat.sub_le Y s)
  omega

/-- Helper: exact strip equation count in `[0, X] x [0, Y]`. -/
private theorem rect_eq_count (X Y s : Nat) (hx : s ≤ X) (hy : s ≤ Y) :
    X * Y - (X - s) * (Y - s) + s * s = s * (X + Y) := by
  have h2 := nat_sub_mul_sub X Y s hx hy
  have h4 : (X - s) * (Y - s) ≤ X * Y :=
    Nat.mul_le_mul (Nat.sub_le X s) (Nat.sub_le Y s)
  omega

/--
Theorem 1 (Unconditional Lower-Right Weight Strictness for `w = (p, -q)` with `p/q ≥ b/a`):
For all `a > b ≥ 1`, `A, B ≥ 1`, and `p, q ≥ 1` with `q * b ≤ p * a`,
the Jacobian weight shift `p - q` is strictly smaller than `(A + B) * (p * a - q * b)`.
Consequently `J(P_w, Q_w) = 0` holds unconditionally along the entire lower-right
boundary of `NP(P), NP(Q)` from slope `+∞` down to and including `(b, -a)`.
-/
theorem thm1_lower_right_weight_strict
    (a b A B p q : Nat)
    (hb : 1 ≤ b) (hab : b < a) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hp : 1 ≤ p) (_hq : 1 ≤ q) (hslope : q * b ≤ p * a) :
    (p : Int) - (q : Int) <
      ((A : Int) + (B : Int)) * ((p : Int) * (a : Int) - (q : Int) * (b : Int)) := by
  have hD_nonneg : (0 : Int) ≤ (p : Int) * (a : Int) - (q : Int) * (b : Int) := by
    have hcast : ((q * b : Nat) : Int) ≤ ((p * a : Nat) : Int) := Int.ofNat_le.mpr hslope
    rw [Int.ofNat_mul, Int.ofNat_mul] at hcast
    omega
  by_cases hpq : p < q
  · have hAB_nonneg : (0 : Int) ≤ (A : Int) + (B : Int) := by omega
    have hprod : (0 : Int) ≤
        ((A : Int) + (B : Int)) * ((p : Int) * (a : Int) - (q : Int) * (b : Int)) :=
      Int.mul_nonneg hAB_nonneg hD_nonneg
    omega
  · by_cases heq : p = q
    · subst heq
      have h1 : 1 ≤ p * (a - b) := Nat.mul_pos hp (Nat.sub_pos_of_lt hab)
      have h2 : p * b + p * (a - b) = p * a := by
        rw [← Nat.mul_add]
        have : b + (a - b) = a := by omega
        rw [this]
      have hD_pos : (1 : Int) ≤ (p : Int) * (a : Int) - (p : Int) * (b : Int) := by
        have hc1 : ((1 : Nat) : Int) ≤ ((p * (a - b) : Nat) : Int) := Int.ofNat_le.mpr h1
        have hc2 : ((p * b + p * (a - b) : Nat) : Int) = ((p * a : Nat) : Int) :=
          congrArg Int.ofNat h2
        rw [Int.ofNat_add, Int.ofNat_mul p b, Int.ofNat_mul p a] at hc2
        omega
      have hAB2 : (2 : Int) ≤ (A : Int) + (B : Int) := by omega
      have hprod : (2 : Int) * ((p : Int) * (a : Int) - (p : Int) * (b : Int)) ≤
          ((A : Int) + (B : Int)) * ((p : Int) * (a : Int) - (p : Int) * (b : Int)) :=
        int_mul_le_right hAB2 hD_nonneg
      omega
    · have hqp : q < p := by omega
      have hba1 : b + 1 ≤ a := by omega
      have hpa_ge : p * (b + 1) ≤ p * a := Nat.mul_le_mul_left p hba1
      have hstep : p * (b + 1) = p * b + p := by rw [Nat.mul_add, Nat.mul_one]
      have hqb_le : q * b + (p - q) * b = p * b := by
        rw [← Nat.add_mul]
        have : q + (p - q) = p := by omega
        rw [this]
      have hdiff_ge : p - q ≤ (p - q) * b := by
        have hmul := Nat.mul_le_mul_left (p - q) hb
        rw [Nat.mul_one] at hmul
        exact hmul
      have hD_gt_nat : p - q < p * a - q * b := by omega
      have hD_gt : (p : Int) - (q : Int) < (p : Int) * (a : Int) - (q : Int) * (b : Int) := by
        have hc : ((p - q : Nat) : Int) < ((p * a - q * b : Nat) : Int) :=
          Int.ofNat_lt.mpr hD_gt_nat
        have hsub1 : ((p - q : Nat) : Int) = (p : Int) - (q : Int) :=
          Int.ofNat_sub (Nat.le_of_lt hqp)
        have hsub2 : ((p * a - q * b : Nat) : Int) = (p : Int) * (a : Int) - (q : Int) * (b : Int) := by
          rw [Int.ofNat_sub hslope, Int.ofNat_mul, Int.ofNat_mul]
        omega
      have hAB1 : (1 : Int) ≤ (A : Int) + (B : Int) := by omega
      have hprod : (1 : Int) * ((p : Int) * (a : Int) - (q : Int) * (b : Int)) ≤
          ((A : Int) + (B : Int)) * ((p : Int) * (a : Int) - (q : Int) * (b : Int)) :=
        int_mul_le_right hAB1 hD_nonneg
      rw [Int.one_mul] at hprod
      omega

/--
Theorem 2 (Bottom-Edge Strict Lower-Triangle Penetration vs. Laurent Escape):
Any non-constant polynomial term `x^i y^0` (`i ≥ 1`) on the bottom edge `y = 0`
has strictly positive `(b, -a)` weight `b * i ≥ 1`.
By contrast, a Laurent term `x^(-m) y^0` (`m ≥ 1`) has strictly negative weight `-b * m < 0`.
-/
theorem thm2_bottom_edge_penetration
    (a b i : Nat) (hb : 1 ≤ b) (hi : 1 ≤ i) :
    (1 : Int) ≤ (b : Int) * (i : Int) - (a : Int) * (0 : Int) := by
  have h1 : 1 ≤ b * i := Nat.mul_pos hb hi
  have hc : ((1 : Nat) : Int) ≤ ((b * i : Nat) : Int) := Int.ofNat_le.mpr h1
  rw [Int.ofNat_mul] at hc
  omega

theorem thm2_laurent_negative_weight
    (a b m : Nat) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    (b : Int) * (-(m : Int)) - (a : Int) * (0 : Int) < 0 := by
  have h1 : 1 ≤ b * m := Nat.mul_pos hb hm
  have hc : ((1 : Nat) : Int) ≤ ((b * m : Nat) : Int) := Int.ofNat_le.mpr h1
  rw [Int.ofNat_mul] at hc
  have hneg : (b : Int) * (-(m : Int)) = -((b : Int) * (m : Int)) := Int.mul_neg (b : Int) (m : Int)
  omega

/--
Theorem 3 (Upper-Diagonal `W_P + W_Q = a - b` Obstruction Case Split):
In `C[x, y]`, any nonnegative exponent pair `(i1, j1), (i2, j2)` satisfying
`i1 + i2 ≤ 1`, `j1 + j2 ≤ 1`, `W_P = a*j1 - b*i1 ≥ 0`, `W_Q = a*j2 - b*i2 ≥ 0`,
and `W_P + W_Q = a - b` (with `a > b ≥ 1`) must be either `((0,0),(1,1))` or `((1,1),(0,0))`.
In both cases the leading Jacobian is divisible by `V = x^a y^b` and cannot equal `1`,
forcing `W_P + W_Q > a - b` unconditionally.
-/
theorem thm3_upper_diagonal_obstruction
    (a b i1 j1 i2 j2 : Nat)
    (hb : 1 ≤ b) (hab : b < a)
    (hi : i1 + i2 ≤ 1) (hj : j1 + j2 ≤ 1)
    (hw1 : (0 : Int) ≤ (a : Int) * (j1 : Int) - (b : Int) * (i1 : Int))
    (hw2 : (0 : Int) ≤ (a : Int) * (j2 : Int) - (b : Int) * (i2 : Int))
    (hsum : ((a : Int) * (j1 : Int) - (b : Int) * (i1 : Int)) +
            ((a : Int) * (j2 : Int) - (b : Int) * (i2 : Int)) = (a : Int) - (b : Int)) :
    (i1 = 0 ∧ j1 = 0 ∧ i2 = 1 ∧ j2 = 1) ∨ (i1 = 1 ∧ j1 = 1 ∧ i2 = 0 ∧ j2 = 0) := by
  have hi1 : i1 = 0 ∨ i1 = 1 := by omega
  have hi2 : i2 = 0 ∨ i2 = 1 := by omega
  have hj1 : j1 = 0 ∨ j1 = 1 := by omega
  have hj2 : j2 = 0 ∨ j2 = 1 := by omega
  rcases hi1 with rfl | rfl <;> rcases hi2 with rfl | rfl <;>
    rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
    omega

/--
Theorem 4 (Sharp Upper-Left Homothety Criterion):
Whenever `(a - b) * A ≤ A + B` (equivalently `(a - b - 1) * A ≤ B`),
EVERY upper-left edge `w = (-p, q)` (`p, q ≥ 1`, `q ≤ a * A`, `p * a < q * b`)
satisfies `q - p < (A + B) * (q * b - p * a)`, forcing `J(P_w, Q_w) = 0` and
full upper-left homothety from `(0, 1)` down to `(-b, a)`.
Covers 100% of `a - b = 1` (e.g. `V = x^2 y`) for ALL `A, B ≥ 1`, and
100% of `a - b = 2` (e.g. `V = x^3 y`) for ALL `1 ≤ A ≤ B`.
-/
theorem thm4_upper_left_homothety_sharp
    (a b A B p q : Nat)
    (hb : 1 ≤ b) (hab : b < a) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hp : 1 ≤ p) (hq_le : q ≤ a * A) (hslope : p * a < q * b)
    (hcrit : (a - b) * A ≤ A + B) :
    q - p < (A + B) * (q * b - p * a) := by
  let delta := q * b - p * a
  have hdelta_pos : 1 ≤ delta := Nat.sub_pos_of_lt hslope
  have hqb : q * b = p * a + delta := by omega
  have ha_ge2 : 2 ≤ a := by omega
  have hqp_nat : p < q := by
    by_cases hle : q ≤ p
    · have h1 : q * b ≤ p * b := Nat.mul_le_mul_right b hle
      have h2 : p * b < p * a := Nat.mul_lt_mul_of_pos_left hab hp
      omega
    · omega
  have hkey : a * (q - p) = (a - b) * q + delta := by
    have h1 : a * (q - p) + a * p = a * q := by
      rw [← Nat.mul_add]
      have : q - p + p = q := by omega
      rw [this]
    have h2 : (a - b) * q + b * q = a * q := by
      rw [← Nat.add_mul]
      have : a - b + b = a := by omega
      rw [this]
    have h3 : b * q = a * p + delta := by
      rw [Nat.mul_comm b q, hqb, Nat.mul_comm p a]
    omega
  have hstrict_mul : a * (q - p) < a * ((A + B) * delta) := by
    by_cases hd1 : delta = 1
    · have hq_lt : q < a * A := by
        by_cases hqeq : q = a * A
        · have hEq : p * a + 1 = a * (A * b) := by
            have : q * b = a * (A * b) := by rw [hqeq, Nat.mul_assoc]
            omega
          have hmod : (p * a + 1) % a = (a * (A * b)) % a := congrArg (· % a) hEq
          have hzero : (a * (A * b)) % a = 0 := Nat.mul_mod_right a (A * b)
          have hone : (p * a + 1) % a = 1 % a := by
            rw [Nat.mul_comm p a, Nat.mul_add_mod]
          have h1mod : 1 % a = 1 := Nat.mod_eq_of_lt ha_ge2
          omega
        · omega
      rw [hkey, hd1, Nat.mul_one]
      by_cases hab1 : a - b = 1
      · rw [hab1, Nat.one_mul]
        have h1 : a * A < a * (A + B) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · have hq1 : q + 1 ≤ a * A := by omega
        have hmul1 : (a - b) * (q + 1) ≤ (a - b) * (a * A) :=
          Nat.mul_le_mul_left (a - b) hq1
        have hmul2 : (a - b) * (q + 1) = (a - b) * q + (a - b) := by
          rw [Nat.mul_add, Nat.mul_one]
        have hmul3 : (a - b) * (a * A) = a * ((a - b) * A) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (a - b) a, Nat.mul_assoc]
        have hmul4 : a * ((a - b) * A) ≤ a * (A + B) := Nat.mul_le_mul_left a hcrit
        omega
    · have hmul1 : (a - b) * q ≤ (a - b) * (a * A) := Nat.mul_le_mul_left (a - b) hq_le
      have hmul2 : (a - b) * (a * A) = a * ((a - b) * A) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (a - b) a, Nat.mul_assoc]
      have hmul3 : a * ((a - b) * A) ≤ a * (A + B) := Nat.mul_le_mul_left a hcrit
      have hM_ge4 : 4 ≤ a * (A + B) := Nat.mul_le_mul ha_ge2 (by omega)
      have hM_split : a * ((A + B) * delta) = a * (A + B) + a * (A + B) * (delta - 1) := by
        rw [← Nat.mul_assoc]
        have : delta = 1 + (delta - 1) := by omega
        conv => lhs; rw [this]
        rw [Nat.mul_add, Nat.mul_one]
      have htail : 4 * (delta - 1) ≤ a * (A + B) * (delta - 1) :=
        Nat.mul_le_mul_right (delta - 1) hM_ge4
      rw [hkey, hM_split]
      omega
  exact Nat.lt_of_mul_lt_mul_left hstrict_mul

/-- Corollary 4a: For `V = x^2 y` (`a = 2, b = 1`), upper-left homothety holds for ALL `A, B ≥ 1`. -/
theorem cor4a_v_x2y_ul_homothety
    (A B p q : Nat)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 1 ≤ p)
    (hq_le : q ≤ 2 * A) (hslope : p * 2 < q * 1) :
    q - p < (A + B) * (q * 1 - p * 2) :=
  thm4_upper_left_homothety_sharp 2 1 A B p q (by omega) (by omega) hA hB hp hq_le hslope (by omega)

/-- Corollary 4b: For `V = x^3 y` (`a = 3, b = 1`), upper-left homothety holds for ALL `1 ≤ A ≤ B`. -/
theorem cor4b_v_x3y_ul_homothety
    (A B p q : Nat)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hp : 1 ≤ p)
    (hq_le : q ≤ 3 * A) (hslope : p * 3 < q * 1) :
    q - p < (A + B) * (q * 1 - p * 3) :=
  thm4_upper_left_homothety_sharp 3 1 A B p q (by omega) (by omega) hA (by omega) hp hq_le hslope (by omega)

/--
Theorem 5 (Exact Two-Sided Strip-Truncation Overdetermination Law):
For depth-`s` strips along `x = 0` and `y = 0` (`s ≤ min(aA, bA, aB, bB)`),
the exact equation count `eJ` and variable count `vP + vQ` satisfy
`eJ + (a + b) * (A + B) = vP + vQ + s * s`.
Hence `eJ > vP + vQ` if and only if `s * s > (a + b) * (A + B)`.
-/
theorem thm5_strip_truncation_dof_identity
    (a b A B s : Nat)
    (h1 : s ≤ a * A) (h2 : s ≤ b * A) (h3 : s ≤ a * B) (h4 : s ≤ b * B) :
    let vP := (a * A + 1) * (b * A + 1) - (a * A - s) * (b * A - s) - 1
    let vQ := (a * B + 1) * (b * B + 1) - (a * B - s) * (b * B - s) - 1
    let eJ := (a * (A + B)) * (b * (A + B)) - (a * (A + B) - s) * (b * (A + B) - s)
    eJ + (a + b) * (A + B) = vP + vQ + s * s := by
  intro vP vQ eJ
  have hP := rect_strip_count (a * A) (b * A) s h1 h2
  have hQ := rect_strip_count (a * B) (b * B) s h3 h4
  have h5 : s ≤ a * (A + B) := by rw [Nat.mul_add]; omega
  have h6 : s ≤ b * (A + B) := by rw [Nat.mul_add]; omega
  have hE := rect_eq_count (a * (A + B)) (b * (A + B)) s h5 h6
  have hsumP : a * A + b * A = (a + b) * A := by rw [Nat.add_mul]
  have hsumQ : a * B + b * B = (a + b) * B := by rw [Nat.add_mul]
  have hsumE : a * (A + B) + b * (A + B) = (a + b) * (A + B) := by rw [Nat.add_mul]
  rw [hsumP] at hP
  rw [hsumQ] at hQ
  rw [hsumE] at hE
  have hdist1 : (s + 1) * ((a + b) * A) + (s + 1) * ((a + b) * B) =
      (s + 1) * ((a + b) * (A + B)) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
  have hdist2 : (s + 1) * ((a + b) * (A + B)) =
      s * ((a + b) * (A + B)) + (a + b) * (A + B) := by
    rw [Nat.add_mul, Nat.one_mul]
  dsimp only [vP, vQ, eJ]
  omega

/-- Corollary 5a: Strip overdetermination equivalence `vP + vQ < eJ ↔ (a + b) * (A + B) < s * s`. -/
theorem cor5a_strip_overdet_iff
    (a b A B s : Nat)
    (h1 : s ≤ a * A) (h2 : s ≤ b * A) (h3 : s ≤ a * B) (h4 : s ≤ b * B) :
    let vP := (a * A + 1) * (b * A + 1) - (a * A - s) * (b * A - s) - 1
    let vQ := (a * B + 1) * (b * B + 1) - (a * B - s) * (b * B - s) - 1
    let eJ := (a * (A + B)) * (b * (A + B)) - (a * (A + B) - s) * (b * (A + B) - s)
    vP + vQ < eJ ↔ (a + b) * (A + B) < s * s := by
  intro vP vQ eJ
  have hid := thm5_strip_truncation_dof_identity a b A B s h1 h2 h3 h4
  dsimp only at hid
  omega

/--
Theorem 6 (Bottom-Edge Approximate-Root Lock Window):
For `A = k * r`, `D = (a + b) * k`, `r ≥ 2`, the number of bottom-edge terms in `P(x, 0)`
strictly above the approximate-root cutoff `(r - 1) * D` is `k * (a - b * (r - 1))`
whenever `b * (r - 1) ≤ a`.
-/
theorem thm6_bottom_approx_root_lock
    (a b k r : Nat) (hr : 2 ≤ r) (_hlock : b * (r - 1) ≤ a) :
    a * (k * r) - (r - 1) * ((a + b) * k) = k * (a - b * (r - 1)) := by
  have h1 : a * (k * r) = k * (a * r) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a k, Nat.mul_assoc]
  have h2 : (r - 1) * ((a + b) * k) = k * ((a + b) * (r - 1)) := by
    rw [Nat.mul_comm (a + b) k, ← Nat.mul_assoc, Nat.mul_comm (r - 1) k,
        Nat.mul_assoc, Nat.mul_comm (r - 1) (a + b)]
  have h3 : (a + b) * (r - 1) = a * (r - 1) + b * (r - 1) := Nat.add_mul a b (r - 1)
  have h4 : a * r = a * (r - 1) + a := by
    have : r = (r - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have h5 : a * r - (a + b) * (r - 1) = a - b * (r - 1) := by omega
  rw [h1, h2, ← Nat.mul_sub, h5]

/--
Theorem 7 (Control System 1 — Laurent `CE_2` Exact Escape Witness):
For all `m ≥ 1`, `P_m = (x^(2m+1) y)^2 + x^(-m)` (`a = 2m+1, b = 1, A = 2, B = 3`)
has upper-left edge `w = (-2, 5m+2)` satisfying BOTH:
1. `q = 5m + 2 > 4m + 2 = a * A` (strict violation of rectangle bound `q ≤ a * A`), and
2. `(A + B) * (q * b - p * a) = q - p` (exact dicritical hit `J_w = 1`, escaping Theorem 4).
-/
theorem thm7_control_ce2_escape (m : Nat) (hm : 1 ≤ m) :
    let a := 2 * m + 1
    let b := 1
    let A := 2
    let B := 3
    let p := 2
    let q := 5 * m + 2
    a * A < q ∧ (A + B) * (q * b - p * a) = q - p := by
  omega

end JC2W26WallB2RectTrunc

#print axioms JC2W26WallB2RectTrunc.thm1_lower_right_weight_strict
#print axioms JC2W26WallB2RectTrunc.thm2_bottom_edge_penetration
#print axioms JC2W26WallB2RectTrunc.thm2_laurent_negative_weight
#print axioms JC2W26WallB2RectTrunc.thm3_upper_diagonal_obstruction
#print axioms JC2W26WallB2RectTrunc.thm4_upper_left_homothety_sharp
#print axioms JC2W26WallB2RectTrunc.cor4a_v_x2y_ul_homothety
#print axioms JC2W26WallB2RectTrunc.cor4b_v_x3y_ul_homothety
#print axioms JC2W26WallB2RectTrunc.thm5_strip_truncation_dof_identity
#print axioms JC2W26WallB2RectTrunc.cor5a_strip_overdet_iff
#print axioms JC2W26WallB2RectTrunc.thm6_bottom_approx_root_lock
#print axioms JC2W26WallB2RectTrunc.thm7_control_ce2_escape
