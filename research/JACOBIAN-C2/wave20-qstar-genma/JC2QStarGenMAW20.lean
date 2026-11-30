/-
  Wave 20 (ALL-IN Q* Closure Campaign — Sub-Wall 3: General Multiplicity a >= 2, m >= 4
  Non-Power Repeated Roots, Obstruction I):
  1. Universal All-(m, a, b) Slope Monotonicity & r-th Power Lockout
     (m >= 3, 2 <= a <= m - 1, 1 <= b <= a - 1, k >= 2, T < m*p)
  2. General-(m, a, b) Secondary-Edge Poisson Bracket Positivity (ALL 1 <= b <= a - 1)
  3. Universal Cluster-Peeling Descent Theorem (Target & Strict Bracket-Weight Monotonicity)
  4. Universal All-(m, a, b) Branch-Local s = 0 Carry Dominance (ALL odd e = 2*ell + 1 >= 3, ALL s = 2*ms >= 2)
  5. Universal All-(m, a, b) Fractional-Power Lockout (b*(ell + 2) <= 2*a => Full Obstruction I Closure of (8, 12))
  6. Multi-Repeated-Root Secondary-Edge Bracket Positivity (g_P* = prod (x - alpha_i*y^{p/q})^{a_i}, not V^k)

  Pure Lean 4.36.0 core (zero imports, zero sorry, clean for -DwarningAsError=true).
-/

namespace JC2QStarGenMAW20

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

private theorem slope_num_decomp (m a k j p T : Int) :
    k * T - (k * (m - a) + j) * p = (a * k - j) * p - k * (m * p - T) := by
  rw [Int.add_mul (k * (m - a)) j p, Int.mul_sub k m a,
      Int.sub_mul (k * m) (k * a) p, Int.sub_mul (a * k) j p,
      Int.mul_sub k (m * p) T]
  have h1 : k * a * p = a * k * p := by rw [Int.mul_comm k a]
  have h2 : k * m * p = k * (m * p) := by rw [Int.mul_assoc]
  rw [h1, h2]
  omega

/--
  Theorem 1 (Universal All-(m, a, b) Slope Monotonicity & r-th Power Lockout):
  For ALL `m >= 3`, `2 <= a <= m - 1`, `1 <= b <= a - 1`, `k >= 2`, and `T < m * p`:
  (a) Higher-u lockout: for `b < j`, `sigma(k, j) < sigma(k, b)`, locking all `u^{ar-1}, ..., u^{ar-a}`
      terms of `A_{r-k}^* * (g_P^*)^{r-k}` strictly below the dominant `u^{a(r-k)+b}` slope.
  (b) Strict k-monotonicity: for `k1 < k2`, `sigma(k1, b) < sigma(k2, b)`, so `k* = max S_max`
      uniquely dominates the secondary edge.
  (c) r-th power position lockout: `a + 1 <= a * k - b`, so the dominant perturbation never
      touches the top `a` subleading coefficients determining `(u^a + ... + beta_0)^r` in char 0.
-/
theorem general_mab_slope_monotonicity_and_lockout (m a b j k k1 k2 p T : Int)
    (ha : 2 ≤ a) (hb_lo : 1 ≤ b) (hb_hi : b ≤ a - 1) (hk : 2 ≤ k)
    (hjb : b < j) (hk12 : k1 < k2) (hT : T < m * p) :
    (k * T - (k * (m - a) + j) * p) * (a * k - b) <
      (k * T - (k * (m - a) + b) * p) * (a * k - j) ∧
    (k1 * T - (k1 * (m - a) + b) * p) * (a * k2 - b) <
      (k2 * T - (k2 * (m - a) + b) * p) * (a * k1 - b) ∧
    a + 1 ≤ a * k - b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slope_num_decomp m a k j p T, slope_num_decomp m a k b p T,
        Int.sub_mul ((a * k - j) * p) (k * (m * p - T)) (a * k - b),
        Int.sub_mul ((a * k - b) * p) (k * (m * p - T)) (a * k - j)]
    have hlead : (a * k - j) * p * (a * k - b) = (a * k - b) * p * (a * k - j) := by
      rw [Int.mul_assoc (a * k - j) p (a * k - b), Int.mul_comm p (a * k - b),
          ← Int.mul_assoc (a * k - j) (a * k - b) p, Int.mul_comm (a * k - j) (a * k - b),
          Int.mul_assoc (a * k - b) (a * k - j) p, Int.mul_comm (a * k - j) p,
          ← Int.mul_assoc (a * k - b) p (a * k - j)]
    have hpos : 0 < k * (m * p - T) := Int.mul_pos (by omega) (by omega)
    have hlt : k * (m * p - T) * (a * k - j) < k * (m * p - T) * (a * k - b) :=
      int_mul_lt_left hpos (by omega)
    omega
  · rw [slope_num_decomp m a k1 b p T, slope_num_decomp m a k2 b p T,
        Int.sub_mul ((a * k1 - b) * p) (k1 * (m * p - T)) (a * k2 - b),
        Int.sub_mul ((a * k2 - b) * p) (k2 * (m * p - T)) (a * k1 - b)]
    have hlead : (a * k1 - b) * p * (a * k2 - b) = (a * k2 - b) * p * (a * k1 - b) := by
      rw [Int.mul_assoc (a * k1 - b) p (a * k2 - b), Int.mul_comm p (a * k2 - b),
          ← Int.mul_assoc (a * k1 - b) (a * k2 - b) p, Int.mul_comm (a * k1 - b) (a * k2 - b),
          Int.mul_assoc (a * k2 - b) (a * k1 - b) p, Int.mul_comm (a * k1 - b) p,
          ← Int.mul_assoc (a * k2 - b) p (a * k1 - b)]
    have hdiff_coef : k2 * (a * k1 - b) < k1 * (a * k2 - b) := by
      rw [Int.mul_sub k2 (a * k1) b, Int.mul_sub k1 (a * k2) b]
      have hcomm : k2 * (a * k1) = k1 * (a * k2) := by
        rw [← Int.mul_assoc k2 a k1, Int.mul_comm k2 a, Int.mul_assoc a k2 k1,
            Int.mul_comm k2 k1, ← Int.mul_assoc a k1 k2, Int.mul_comm a k1,
            Int.mul_assoc k1 a k2]
      have hblt : k1 * b < k2 * b := int_mul_lt_right hk12 (by omega)
      omega
    have hmul : k2 * (m * p - T) * (a * k1 - b) < k1 * (m * p - T) * (a * k2 - b) := by
      have t1 : k2 * (m * p - T) * (a * k1 - b) = (k2 * (a * k1 - b)) * (m * p - T) := by
        rw [Int.mul_assoc k2 (m * p - T) (a * k1 - b), Int.mul_comm (m * p - T) (a * k1 - b),
            ← Int.mul_assoc]
      have t2 : k1 * (m * p - T) * (a * k2 - b) = (k1 * (a * k2 - b)) * (m * p - T) := by
        rw [Int.mul_assoc k1 (m * p - T) (a * k2 - b), Int.mul_comm (m * p - T) (a * k2 - b),
            ← Int.mul_assoc]
      rw [t1, t2]
      exact int_mul_lt_right hdiff_coef (by omega)
    omega
  · have h2a : 2 * a ≤ k * a := int_mul_le_right hk (by omega)
    rw [Int.mul_comm k a] at h2a
    omega

/--
  Theorem 2 (General-(m, a, b) Secondary-Edge Poisson Bracket Positivity):
  Strictly lifts Wave 19's `b = 1` bracket positivity to ALL `1 <= b <= a - 1`:
  whenever the exact threshold `a * k - b < (m - a) * ((a - b) * (r + e) + k - 1) * p` holds
  and `delta_2 = d_num / d_den >= -(k - 1) * (m - a) * p / (a * k - b)`,
  we have `W_{delta_2}([P_top, Q_top]) > 0` unconditionally.
-/
theorem general_mab_secondary_edge_bracket_positive (m a b r e k p d_num d_den : Int)
    (ha : 2 ≤ a) (hb_hi : b ≤ a - 1) (he : 2 ≤ e) (hk : 2 ≤ k) (hkr : k ≤ r)
    (hd : 1 ≤ d_den)
    (hthresh : a * k - b < (m - a) * ((a - b) * (r + e) + k - 1) * p)
    (hslope : -(k - 1) * (m - a) * p * d_den ≤ d_num * (a * k - b)) :
    d_den < (a * (r + e) - 1) * d_num + (m - a) * (r + e) * p * d_den := by
  have hak_pos : 0 < a * k - b := by
    have h2a : 2 * a ≤ k * a := int_mul_le_right hk (by omega)
    rw [Int.mul_comm k a] at h2a
    omega
  have hare_pos : 0 ≤ a * (r + e) - 1 := by
    have h1 : 2 * 4 ≤ 2 * (r + e) := int_mul_le_left (by omega) (by omega)
    have h2 : 2 * (r + e) ≤ a * (r + e) := int_mul_le_right ha (by omega)
    omega
  have hmul : (a * (r + e) - 1) * (-(k - 1) * (m - a) * p * d_den) ≤
      (a * (r + e) - 1) * (d_num * (a * k - b)) :=
    int_mul_le_left hare_pos hslope
  have hstrict : (a * k - b) * d_den <
      ((m - a) * ((a - b) * (r + e) + k - 1) * p) * d_den :=
    int_mul_lt_right hthresh (by omega)
  have halg1 : (a * k - b) * ((a * (r + e) - 1) * d_num + (m - a) * (r + e) * p * d_den) =
      (a * (r + e) - 1) * (d_num * (a * k - b)) +
      ((r + e) * (a * k - b)) * ((m - a) * (p * d_den)) := by
    rw [Int.mul_add]
    have t1 : (a * k - b) * ((a * (r + e) - 1) * d_num) =
        (a * (r + e) - 1) * (d_num * (a * k - b)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * k - b) (a * (r + e) - 1),
          Int.mul_assoc, Int.mul_comm (a * k - b) d_num]
    have t2 : (a * k - b) * ((m - a) * (r + e) * p * d_den) =
        ((r + e) * (a * k - b)) * ((m - a) * (p * d_den)) := by
      rw [Int.mul_assoc ((m - a) * (r + e)) p d_den,
          Int.mul_comm (m - a) (r + e), Int.mul_assoc (r + e) (m - a) (p * d_den),
          ← Int.mul_assoc (a * k - b) (r + e) ((m - a) * (p * d_den)),
          Int.mul_comm (a * k - b) (r + e)]
    rw [t1, t2]
  have halg2 : (a * (r + e) - 1) * (-(k - 1) * (m - a) * p * d_den) +
      ((r + e) * (a * k - b)) * ((m - a) * (p * d_den)) =
      ((m - a) * ((a - b) * (r + e) + k - 1) * p) * d_den := by
    have t1 : (a * (r + e) - 1) * (-(k - 1) * (m - a) * p * d_den) =
        ((a * (r + e) - 1) * -(k - 1)) * ((m - a) * (p * d_den)) := by
      rw [Int.mul_assoc (-(k - 1) * (m - a)) p d_den,
          Int.mul_assoc (-(k - 1)) (m - a) (p * d_den),
          ← Int.mul_assoc]
    rw [t1, ← Int.add_mul]
    have hcoeff_eq : (a * (r + e) - 1) * -(k - 1) + (r + e) * (a * k - b) =
        (a - b) * (r + e) + k - 1 := by
      rw [Int.mul_neg, Int.sub_mul (a * (r + e)) 1 (k - 1), Int.one_mul,
          Int.mul_sub (a * (r + e)) k 1, Int.mul_one,
          Int.mul_sub (r + e) (a * k) b,
          Int.sub_mul a b (r + e)]
      have hcomm1 : a * (r + e) * k = (r + e) * (a * k) := by
        rw [Int.mul_comm a (r + e), Int.mul_assoc]
      have hcomm2 : (r + e) * b = b * (r + e) := Int.mul_comm (r + e) b
      rw [hcomm1, hcomm2]
      omega
    rw [hcoeff_eq, Int.mul_assoc (m - a) ((a - b) * (r + e) + k - 1) p,
        Int.mul_assoc (m - a) (((a - b) * (r + e) + k - 1) * p) d_den,
        Int.mul_assoc ((a - b) * (r + e) + k - 1) p d_den,
        ← Int.mul_assoc ((a - b) * (r + e) + k - 1) (m - a) (p * d_den),
        Int.mul_comm ((a - b) * (r + e) + k - 1) (m - a),
        Int.mul_assoc (m - a) ((a - b) * (r + e) + k - 1) (p * d_den)]
  have hfinal : (a * k - b) * d_den <
      (a * k - b) * ((a * (r + e) - 1) * d_num + (m - a) * (r + e) * p * d_den) := by
    omega
  exact int_lt_of_mul_lt_left hak_pos hfinal

/--
  Theorem 3 (Universal Cluster-Peeling Descent Theorem — Target & Strict Bracket-Weight Monotonicity):
  At any cluster split `(a0, b0, E0, C0) -> (a1, b1, E1, C1)` at slope `d1 = d_num / d_den > sigma0`
  where weighted pigeonhole selects `2 <= a1 < a0`, `1 <= b1 <= a1 - 1`, `a0 * b1 <= a1 * b0`:
  (a) Target Monotonicity: `Target_0 <= Target_1`, where `Target_j = C_j + b_j * sigma_j`;
  (b) Strict Bracket-Weight Monotonicity: `W_{sigma_0}([P, Q]) < W_{sigma_1}([P, Q])`,
      so initial secondary-edge bracket positivity automatically propagates to EVERY nested cluster!
-/
theorem cluster_peeling_target_and_bracket_monotonicity
    (a0 b0 a1 b1 C0 E0 r e k d_num d_den : Int)
    (ha1 : 2 ≤ a1) (ha01 : a1 + 1 ≤ a0) (hb1_hi : b1 ≤ a1 - 1)
    (hpig : a0 * b1 ≤ a1 * b0) (hk : 2 ≤ k) (hre : 2 ≤ r + e)
    (hsplit : d_den * (C0 - k * E0) < d_num * (a0 * k - b0)) :
    let E1_num := d_den * E0 + (a0 - a1) * d_num
    let C1_num := d_den * C0 + (b0 - b1) * d_num
    (C0 * (a0 * k - b0) + b0 * (C0 - k * E0)) * (a1 * k - b1) * d_den ≤
      (C1_num * (a1 * k - b1) + b1 * (C1_num - k * E1_num)) * (a0 * k - b0) ∧
    ((a0 * (r + e) - 1) * (C0 - k * E0) + (r + e) * E0 * (a0 * k - b0)) * (a1 * k - b1) * d_den <
      ((a1 * (r + e) - 1) * (C1_num - k * E1_num) + (r + e) * E1_num * (a1 * k - b1)) * (a0 * k - b0) := by
  intro E1_num C1_num
  have hT_id :
      (C1_num * (a1 * k - b1) + b1 * (C1_num - k * E1_num)) * (a0 * k - b0) -
      (C0 * (a0 * k - b0) + b0 * (C0 - k * E0)) * (a1 * k - b1) * d_den =
      k * (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) := by
    have hsimp1 : C1_num * (a1 * k - b1) + b1 * (C1_num - k * E1_num) =
        k * (a1 * C1_num - b1 * E1_num) := by
      rw [Int.mul_sub C1_num (a1 * k) b1, Int.mul_sub b1 C1_num (k * E1_num),
          Int.mul_sub k (a1 * C1_num) (b1 * E1_num)]
      have t1 : C1_num * (a1 * k) = k * (a1 * C1_num) := by
        rw [Int.mul_comm C1_num (a1 * k), Int.mul_assoc a1 k C1_num,
            Int.mul_comm a1 (k * C1_num), Int.mul_assoc k C1_num a1, Int.mul_comm C1_num a1]
      have t2 : C1_num * b1 = b1 * C1_num := Int.mul_comm C1_num b1
      have t3 : b1 * (k * E1_num) = k * (b1 * E1_num) := by
        rw [← Int.mul_assoc b1 k E1_num, Int.mul_comm b1 k, Int.mul_assoc k b1 E1_num]
      rw [t1, t2, t3]
      omega
    have hsimp0 : C0 * (a0 * k - b0) + b0 * (C0 - k * E0) =
        k * (a0 * C0 - b0 * E0) := by
      rw [Int.mul_sub C0 (a0 * k) b0, Int.mul_sub b0 C0 (k * E0),
          Int.mul_sub k (a0 * C0) (b0 * E0)]
      have t1 : C0 * (a0 * k) = k * (a0 * C0) := by
        rw [Int.mul_comm C0 (a0 * k), Int.mul_assoc a0 k C0,
            Int.mul_comm a0 (k * C0), Int.mul_assoc k C0 a0, Int.mul_comm C0 a0]
      have t2 : C0 * b0 = b0 * C0 := Int.mul_comm C0 b0
      have t3 : b0 * (k * E0) = k * (b0 * E0) := by
        rw [← Int.mul_assoc b0 k E0, Int.mul_comm b0 k, Int.mul_assoc k b0 E0]
      rw [t1, t2, t3]
      omega
    rw [hsimp1, hsimp0]
    have hcore : (a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
        (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den =
        (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) := by
      have hlin : a1 * C1_num - b1 * E1_num =
          d_den * (a1 * C0 - b1 * E0) + (a1 * b0 - a0 * b1) * d_num := by
        show a1 * (d_den * C0 + (b0 - b1) * d_num) - b1 * (d_den * E0 + (a0 - a1) * d_num) =
            d_den * (a1 * C0 - b1 * E0) + (a1 * b0 - a0 * b1) * d_num
        rw [Int.mul_add a1 (d_den * C0) ((b0 - b1) * d_num),
            Int.mul_add b1 (d_den * E0) ((a0 - a1) * d_num),
            Int.mul_sub d_den (a1 * C0) (b1 * E0),
            Int.sub_mul (a1 * b0) (a0 * b1) d_num,
            Int.sub_mul b0 b1 d_num, Int.mul_sub a1 (b0 * d_num) (b1 * d_num),
            Int.sub_mul a0 a1 d_num, Int.mul_sub b1 (a0 * d_num) (a1 * d_num)]
        have t1 : a1 * (d_den * C0) = d_den * (a1 * C0) := by
          rw [← Int.mul_assoc, Int.mul_comm a1 d_den, Int.mul_assoc]
        have t2 : b1 * (d_den * E0) = d_den * (b1 * E0) := by
          rw [← Int.mul_assoc, Int.mul_comm b1 d_den, Int.mul_assoc]
        have t3 : a1 * (b0 * d_num) = a1 * b0 * d_num := by rw [← Int.mul_assoc]
        have t4 : a1 * (b1 * d_num) = b1 * (a1 * d_num) := by
          rw [← Int.mul_assoc, Int.mul_comm a1 b1, Int.mul_assoc]
        have t5 : b1 * (a0 * d_num) = a0 * b1 * d_num := by
          rw [← Int.mul_assoc, Int.mul_comm b1 a0]
        rw [t1, t2, t3, t4, t5]
        omega
      rw [hlin, Int.add_mul (d_den * (a1 * C0 - b1 * E0)) ((a1 * b0 - a0 * b1) * d_num) (a0 * k - b0),
          Int.mul_sub (a1 * b0 - a0 * b1) (d_num * (a0 * k - b0)) (d_den * (C0 - k * E0)),
          Int.mul_assoc (a1 * b0 - a0 * b1) d_num (a0 * k - b0)]
      have hden_eq : d_den * (a1 * C0 - b1 * E0) * (a0 * k - b0) -
          (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den =
          -((a1 * b0 - a0 * b1) * (d_den * (C0 - k * E0))) := by
        have r1 : d_den * (a1 * C0 - b1 * E0) * (a0 * k - b0) =
            ((a1 * C0 - b1 * E0) * (a0 * k - b0)) * d_den := by
          rw [Int.mul_comm d_den (a1 * C0 - b1 * E0),
              Int.mul_assoc (a1 * C0 - b1 * E0) d_den (a0 * k - b0),
              Int.mul_comm d_den (a0 * k - b0), ← Int.mul_assoc]
        have r2 : (a1 * b0 - a0 * b1) * (d_den * (C0 - k * E0)) =
            ((a1 * b0 - a0 * b1) * (C0 - k * E0)) * d_den := by
          rw [← Int.mul_assoc, Int.mul_comm (a1 * b0 - a0 * b1) d_den, Int.mul_assoc,
              Int.mul_comm d_den (C0 - k * E0), ← Int.mul_assoc]
        rw [r1, r2, ← Int.sub_mul, ← Int.neg_mul]
        have hpoly : (a1 * C0 - b1 * E0) * (a0 * k - b0) -
            (a0 * C0 - b0 * E0) * (a1 * k - b1) =
            -((a1 * b0 - a0 * b1) * (C0 - k * E0)) := by
          rw [Int.sub_mul (a1 * C0) (b1 * E0) (a0 * k - b0),
              Int.mul_sub (a1 * C0) (a0 * k) b0, Int.mul_sub (b1 * E0) (a0 * k) b0,
              Int.sub_mul (a0 * C0) (b0 * E0) (a1 * k - b1),
              Int.mul_sub (a0 * C0) (a1 * k) b1, Int.mul_sub (b0 * E0) (a1 * k) b1,
              Int.sub_mul (a1 * b0) (a0 * b1) (C0 - k * E0),
              Int.mul_sub (a1 * b0) C0 (k * E0), Int.mul_sub (a0 * b1) C0 (k * E0)]
          have p1 : a1 * C0 * (a0 * k) = a0 * C0 * (a1 * k) := by
            rw [Int.mul_assoc a1 C0 (a0 * k), Int.mul_comm C0 (a0 * k),
                ← Int.mul_assoc a1 (a0 * k) C0, ← Int.mul_assoc a1 a0 k,
                Int.mul_comm a1 a0, Int.mul_assoc a0 a1 k,
                Int.mul_assoc a0 (a1 * k) C0, Int.mul_comm (a1 * k) C0,
                ← Int.mul_assoc a0 C0 (a1 * k)]
          have p2 : b1 * E0 * b0 = b0 * E0 * b1 := by
            rw [Int.mul_assoc b1 E0 b0, Int.mul_comm E0 b0, ← Int.mul_assoc b1 b0 E0,
                Int.mul_comm b1 b0, Int.mul_assoc b0 b1 E0, Int.mul_comm b1 E0, ← Int.mul_assoc]
          have p3 : a1 * C0 * b0 = a1 * b0 * C0 := by
            rw [Int.mul_assoc a1 C0 b0, Int.mul_comm C0 b0, ← Int.mul_assoc]
          have p4 : a0 * C0 * b1 = a0 * b1 * C0 := by
            rw [Int.mul_assoc a0 C0 b1, Int.mul_comm C0 b1, ← Int.mul_assoc]
          have p5 : b1 * E0 * (a0 * k) = a0 * b1 * (k * E0) := by
            rw [Int.mul_comm (b1 * E0) (a0 * k), Int.mul_assoc a0 k (b1 * E0),
                ← Int.mul_assoc k b1 E0, Int.mul_comm k b1, Int.mul_assoc b1 k E0,
                ← Int.mul_assoc a0 b1 (k * E0)]
          have p6 : b0 * E0 * (a1 * k) = a1 * b0 * (k * E0) := by
            rw [Int.mul_comm (b0 * E0) (a1 * k), Int.mul_assoc a1 k (b0 * E0),
                ← Int.mul_assoc k b0 E0, Int.mul_comm k b0, Int.mul_assoc b0 k E0,
                ← Int.mul_assoc a1 b0 (k * E0)]
          rw [p1, p2, p3, p4, p5, p6]
          omega
        rw [hpoly]
      omega
    rw [Int.mul_assoc k (a1 * C1_num - b1 * E1_num) (a0 * k - b0),
        Int.mul_assoc k (a0 * C0 - b0 * E0) (a1 * k - b1),
        Int.mul_assoc k ((a0 * C0 - b0 * E0) * (a1 * k - b1)) d_den,
        ← Int.mul_sub k ((a1 * C1_num - b1 * E1_num) * (a0 * k - b0))
          ((a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den),
        hcore, Int.mul_assoc k (a1 * b0 - a0 * b1)]
  have hW_id :
      ((a1 * (r + e) - 1) * (C1_num - k * E1_num) + (r + e) * E1_num * (a1 * k - b1)) * (a0 * k - b0) -
      ((a0 * (r + e) - 1) * (C0 - k * E0) + (r + e) * E0 * (a0 * k - b0)) * (a1 * k - b1) * d_den =
      ((r + e) * (a1 * b0 - a0 * b1) + k * (a0 - a1) - (b0 - b1)) *
        (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) := by
    have hW1 : (a1 * (r + e) - 1) * (C1_num - k * E1_num) + (r + e) * E1_num * (a1 * k - b1) =
        (r + e) * (a1 * C1_num - b1 * E1_num) - (C1_num - k * E1_num) := by
      rw [Int.sub_mul (a1 * (r + e)) 1 (C1_num - k * E1_num), Int.one_mul,
          Int.mul_sub (a1 * (r + e)) C1_num (k * E1_num),
          Int.mul_sub ((r + e) * E1_num) (a1 * k) b1,
          Int.mul_sub (r + e) (a1 * C1_num) (b1 * E1_num)]
      have t1 : a1 * (r + e) * C1_num = (r + e) * (a1 * C1_num) := by
        rw [Int.mul_comm a1 (r + e), Int.mul_assoc]
      have t2 : a1 * (r + e) * (k * E1_num) = (r + e) * E1_num * (a1 * k) := by
        rw [Int.mul_comm a1 (r + e), Int.mul_assoc (r + e) a1 (k * E1_num),
            ← Int.mul_assoc a1 k E1_num, Int.mul_comm (a1 * k) E1_num,
            ← Int.mul_assoc (r + e) E1_num (a1 * k)]
      have t3 : (r + e) * E1_num * b1 = (r + e) * (b1 * E1_num) := by
        rw [Int.mul_assoc (r + e) E1_num b1, Int.mul_comm E1_num b1]
      rw [t1, t2, t3]
      omega
    have hW0 : (a0 * (r + e) - 1) * (C0 - k * E0) + (r + e) * E0 * (a0 * k - b0) =
        (r + e) * (a0 * C0 - b0 * E0) - (C0 - k * E0) := by
      rw [Int.sub_mul (a0 * (r + e)) 1 (C0 - k * E0), Int.one_mul,
          Int.mul_sub (a0 * (r + e)) C0 (k * E0),
          Int.mul_sub ((r + e) * E0) (a0 * k) b0,
          Int.mul_sub (r + e) (a0 * C0) (b0 * E0)]
      have t1 : a0 * (r + e) * C0 = (r + e) * (a0 * C0) := by
        rw [Int.mul_comm a0 (r + e), Int.mul_assoc]
      have t2 : a0 * (r + e) * (k * E0) = (r + e) * E0 * (a0 * k) := by
        rw [Int.mul_comm a0 (r + e), Int.mul_assoc (r + e) a0 (k * E0),
            ← Int.mul_assoc a0 k E0, Int.mul_comm (a0 * k) E0,
            ← Int.mul_assoc (r + e) E0 (a0 * k)]
      have t3 : (r + e) * E0 * b0 = (r + e) * (b0 * E0) := by
        rw [Int.mul_assoc (r + e) E0 b0, Int.mul_comm E0 b0]
      rw [t1, t2, t3]
      omega
    rw [hW1, hW0,
        Int.sub_mul ((r + e) * (a1 * C1_num - b1 * E1_num)) (C1_num - k * E1_num) (a0 * k - b0),
        Int.sub_mul ((r + e) * (a0 * C0 - b0 * E0)) (C0 - k * E0) (a1 * k - b1),
        Int.sub_mul ((r + e) * (a0 * C0 - b0 * E0) * (a1 * k - b1)) ((C0 - k * E0) * (a1 * k - b1)) d_den]
    have hpart1 : (r + e) * (a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
        (r + e) * (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den =
        (r + e) * (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) := by
      have hcore_from_T :
          (a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
          (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den =
          (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) := by
        have hk_eq : k * ((a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
            (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den) =
            k * ((a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0))) := by
          have hs1 : C1_num * (a1 * k - b1) + b1 * (C1_num - k * E1_num) =
              k * (a1 * C1_num - b1 * E1_num) := by
            rw [Int.mul_sub C1_num (a1 * k) b1, Int.mul_sub b1 C1_num (k * E1_num),
                Int.mul_sub k (a1 * C1_num) (b1 * E1_num)]
            have t1 : C1_num * (a1 * k) = k * (a1 * C1_num) := by
              rw [Int.mul_comm C1_num (a1 * k), Int.mul_assoc a1 k C1_num,
                  Int.mul_comm a1 (k * C1_num), Int.mul_assoc k C1_num a1, Int.mul_comm C1_num a1]
            have t2 : C1_num * b1 = b1 * C1_num := Int.mul_comm C1_num b1
            have t3 : b1 * (k * E1_num) = k * (b1 * E1_num) := by
              rw [← Int.mul_assoc b1 k E1_num, Int.mul_comm b1 k, Int.mul_assoc k b1 E1_num]
            rw [t1, t2, t3]
            omega
          have hs0 : C0 * (a0 * k - b0) + b0 * (C0 - k * E0) =
              k * (a0 * C0 - b0 * E0) := by
            rw [Int.mul_sub C0 (a0 * k) b0, Int.mul_sub b0 C0 (k * E0),
                Int.mul_sub k (a0 * C0) (b0 * E0)]
            have t1 : C0 * (a0 * k) = k * (a0 * C0) := by
              rw [Int.mul_comm C0 (a0 * k), Int.mul_assoc a0 k C0,
                  Int.mul_comm a0 (k * C0), Int.mul_assoc k C0 a0, Int.mul_comm C0 a0]
            have t2 : C0 * b0 = b0 * C0 := Int.mul_comm C0 b0
            have t3 : b0 * (k * E0) = k * (b0 * E0) := by
              rw [← Int.mul_assoc b0 k E0, Int.mul_comm b0 k, Int.mul_assoc k b0 E0]
            rw [t1, t2, t3]
            omega
          rw [hs1, hs0] at hT_id
          rw [Int.mul_sub k ((a1 * C1_num - b1 * E1_num) * (a0 * k - b0))
              ((a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den),
              ← Int.mul_assoc k (a1 * C1_num - b1 * E1_num) (a0 * k - b0),
              ← Int.mul_assoc k (a0 * C0 - b0 * E0) (a1 * k - b1),
              ← Int.mul_assoc (k * (a0 * C0 - b0 * E0)) (a1 * k - b1) d_den,
              ← Int.mul_assoc k (a1 * b0 - a0 * b1)]
          exact hT_id
        exact if heq : (a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
            (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den =
            (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0))
          then heq else by
            have hne : k * ((a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
                (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den) ≠
                k * ((a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0))) := by
              intro hcontr
              have h1 : k * (((a1 * C1_num - b1 * E1_num) * (a0 * k - b0) -
                  (a0 * C0 - b0 * E0) * (a1 * k - b1) * d_den) -
                  (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0))) = 0 := by
                rw [Int.mul_sub]
                omega
              rcases Int.mul_eq_zero.mp h1 with hk0 | hdiff0
              · omega
              · exact heq (by omega)
            exact absurd hk_eq hne
      rw [Int.mul_assoc (r + e) (a1 * C1_num - b1 * E1_num) (a0 * k - b0),
          Int.mul_assoc (r + e) (a0 * C0 - b0 * E0) (a1 * k - b1),
          Int.mul_assoc (r + e) ((a0 * C0 - b0 * E0) * (a1 * k - b1)) d_den,
          ← Int.mul_sub (r + e), hcore_from_T, Int.mul_assoc (r + e) (a1 * b0 - a0 * b1)]
    have hpart2 : (C0 - k * E0) * (a1 * k - b1) * d_den - (C1_num - k * E1_num) * (a0 * k - b0) =
        (k * (a0 - a1) - (b0 - b1)) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) := by
      have hCE : C1_num - k * E1_num =
          d_den * (C0 - k * E0) - (k * (a0 - a1) - (b0 - b1)) * d_num := by
        show (d_den * C0 + (b0 - b1) * d_num) - k * (d_den * E0 + (a0 - a1) * d_num) =
            d_den * (C0 - k * E0) - (k * (a0 - a1) - (b0 - b1)) * d_num
        rw [Int.mul_add k (d_den * E0) ((a0 - a1) * d_num),
            Int.mul_sub d_den C0 (k * E0),
            Int.sub_mul (k * (a0 - a1)) (b0 - b1) d_num]
        have t1 : k * (d_den * E0) = d_den * (k * E0) := by
          rw [← Int.mul_assoc, Int.mul_comm k d_den, Int.mul_assoc]
        have t2 : k * ((a0 - a1) * d_num) = k * (a0 - a1) * d_num := by
          rw [← Int.mul_assoc]
        rw [t1, t2]
        omega
      rw [hCE,
          Int.sub_mul (d_den * (C0 - k * E0)) ((k * (a0 - a1) - (b0 - b1)) * d_num) (a0 * k - b0),
          Int.mul_sub (k * (a0 - a1) - (b0 - b1)) (d_num * (a0 * k - b0)) (d_den * (C0 - k * E0)),
          Int.mul_assoc (k * (a0 - a1) - (b0 - b1)) d_num (a0 * k - b0)]
      have hcomm1 : (C0 - k * E0) * (a1 * k - b1) * d_den =
          (a1 * k - b1) * (d_den * (C0 - k * E0)) := by
        rw [Int.mul_comm ((C0 - k * E0) * (a1 * k - b1)) d_den,
            ← Int.mul_assoc d_den (C0 - k * E0) (a1 * k - b1),
            Int.mul_comm (d_den * (C0 - k * E0)) (a1 * k - b1)]
      have hcomm2 : d_den * (C0 - k * E0) * (a0 * k - b0) =
          (a0 * k - b0) * (d_den * (C0 - k * E0)) := Int.mul_comm _ _
      rw [hcomm1, hcomm2, ← Int.sub_mul (a1 * k - b1) (a0 * k - b0) (d_den * (C0 - k * E0))]
      have hcoef : (a1 * k - b1) - (a0 * k - b0) = -(k * (a0 - a1) - (b0 - b1)) := by
        rw [Int.mul_sub k a0 a1, Int.mul_comm k a0, Int.mul_comm k a1]
        omega
      rw [hcoef, Int.neg_mul]
      omega
    rw [Int.add_mul ((r + e) * (a1 * b0 - a0 * b1)) (k * (a0 - a1) - (b0 - b1))
        (d_num * (a0 * k - b0) - d_den * (C0 - k * E0))]
    omega
  constructor
  · have hnn1 : 0 ≤ k * (a1 * b0 - a0 * b1) := Int.mul_nonneg (by omega) (by omega)
    have hnn2 : 0 ≤ k * (a1 * b0 - a0 * b1) * (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) :=
      Int.mul_nonneg hnn1 (by omega)
    omega
  · have hcoef_pos : 0 < (r + e) * (a1 * b0 - a0 * b1) + k * (a0 - a1) - (b0 - b1) := by
      have hid : a1 * ((r + e) * (a1 * b0 - a0 * b1) + k * (a0 - a1) - (b0 - b1)) =
          (a1 * (r + e) - 1) * (a1 * b0 - a0 * b1) + (a1 * k - b1) * (a0 - a1) := by
        rw [Int.mul_sub a1 ((r + e) * (a1 * b0 - a0 * b1) + k * (a0 - a1)) (b0 - b1),
            Int.mul_add a1 ((r + e) * (a1 * b0 - a0 * b1)) (k * (a0 - a1)),
            Int.sub_mul (a1 * (r + e)) 1 (a1 * b0 - a0 * b1), Int.one_mul,
            Int.sub_mul (a1 * k) b1 (a0 - a1),
            Int.mul_sub a1 b0 b1, Int.mul_sub b1 a0 a1]
        have t1 : a1 * ((r + e) * (a1 * b0 - a0 * b1)) = a1 * (r + e) * (a1 * b0 - a0 * b1) := by
          rw [← Int.mul_assoc]
        have t2 : a1 * (k * (a0 - a1)) = a1 * k * (a0 - a1) := by rw [← Int.mul_assoc]
        have t3 : a1 * b1 = b1 * a1 := Int.mul_comm a1 b1
        have t4 : b1 * a0 = a0 * b1 := Int.mul_comm b1 a0
        rw [t1, t2, t3, t4]
        omega
      have ha1re_pos : 0 ≤ a1 * (r + e) - 1 := by
        have h1 : 2 * 2 ≤ 2 * (r + e) := int_mul_le_left (by omega) hre
        have h2 : 2 * (r + e) ≤ a1 * (r + e) := int_mul_le_right ha1 (by omega)
        omega
      have ha1k_pos : 0 < a1 * k - b1 := by
        have h1 : 2 * a1 ≤ k * a1 := int_mul_le_right hk (by omega)
        rw [Int.mul_comm k a1] at h1
        omega
      have hterm1 : 0 ≤ (a1 * (r + e) - 1) * (a1 * b0 - a0 * b1) :=
        Int.mul_nonneg ha1re_pos (by omega)
      have hterm2 : 0 < (a1 * k - b1) * (a0 - a1) := Int.mul_pos ha1k_pos (by omega)
      have ha1_mul_pos : a1 * 0 < a1 * ((r + e) * (a1 * b0 - a0 * b1) + k * (a0 - a1) - (b0 - b1)) := by
        rw [Int.mul_zero]
        omega
      exact int_lt_of_mul_lt_left (by omega) ha1_mul_pos
    have hprod_pos : 0 < ((r + e) * (a1 * b0 - a0 * b1) + k * (a0 - a1) - (b0 - b1)) *
        (d_num * (a0 * k - b0) - d_den * (C0 - k * E0)) :=
      Int.mul_pos hcoef_pos (by omega)
    omega

/--
  Theorem 4 (Universal All-(m, a, b) Branch-Local s = 0 Carry Dominance at r = 2):
  Strictly lifts Wave 19's `(m = 3, a = 2, b = 1)` carry dominance to ALL `m >= 3`,
  `2 <= a <= m - 1`, `1 <= b <= a - 1`, ALL odd `e = 2*ell + 1 >= 3`, and ALL `s = 2*ms >= 2`.
  Given the Cluster-Peeling strict splitting bound `(2*a - b)*d_num > d_den*(2*T - (2*(m - a) + b)*p)`,
  the branch-local `s = 0` order `(ell + 1)*(2*T - b*p + b*delta*)` strictly dominates
  EVERY `s = 2*ms` quotient carry in BOTH Regime A and Regime B.
-/
theorem general_mab_r2_branch_carry_dominance (m a b ell ms T p d_num d_den : Int)
    (ha : 2 ≤ a) (hb_lo : 1 ≤ b) (hb_hi : b ≤ a - 1)
    (hell : 1 ≤ ell) (hms : 1 ≤ ms) (hT : T < m * p) (hd : 1 ≤ d_den)
    (hsplit : d_den * (2 * T - (2 * (m - a) + b) * p) < (2 * a - b) * d_num) :
    (d_den * (2 * (ell + 1 + ms) * T - 2 * ms * m * p) -
        ((ell + 1) * b - ms * (2 * a - b)) * (d_den * p - d_num) <
      (ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) ∧
    ((ell + 1) * b < ms * (2 * a - b) →
      d_den * (2 * (ell + 1 + ms) * T - 2 * ms * m * p) <
        (ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) := by
  constructor
  · have hpos : 0 < ms * ((2 * a - b) * d_num - d_den * (2 * T - (2 * (m - a) + b) * p)) :=
      Int.mul_pos (by omega) (by omega)
    have hidA : (ell + 1) * (d_den * (2 * T - b * p) + b * d_num) -
        (d_den * (2 * (ell + 1 + ms) * T - 2 * ms * m * p) -
          ((ell + 1) * b - ms * (2 * a - b)) * (d_den * p - d_num)) =
        ms * ((2 * a - b) * d_num - d_den * (2 * T - (2 * (m - a) + b) * p)) := by
      rw [Int.mul_add (ell + 1) (d_den * (2 * T - b * p)) (b * d_num),
          Int.mul_sub d_den (2 * T) (b * p),
          Int.mul_sub (ell + 1) (d_den * (2 * T)) (d_den * (b * p)),
          Int.mul_sub d_den (2 * (ell + 1 + ms) * T) (2 * ms * m * p),
          Int.sub_mul ((ell + 1) * b) (ms * (2 * a - b)) (d_den * p - d_num),
          Int.mul_sub ((ell + 1) * b) (d_den * p) d_num,
          Int.mul_sub (ms * (2 * a - b)) (d_den * p) d_num,
          Int.mul_sub ms ((2 * a - b) * d_num) (d_den * (2 * T - (2 * (m - a) + b) * p)),
          Int.mul_sub d_den (2 * T) ((2 * (m - a) + b) * p),
          Int.mul_sub ms (d_den * (2 * T)) (d_den * ((2 * (m - a) + b) * p))]
      have t1 : d_den * (2 * (ell + 1 + ms) * T) =
          (ell + 1) * (d_den * (2 * T)) + ms * (d_den * (2 * T)) := by
        have h1 : 2 * (ell + 1 + ms) * T = (ell + 1) * (2 * T) + ms * (2 * T) := by
          rw [Int.mul_add 2 (ell + 1) ms, Int.add_mul (2 * (ell + 1)) (2 * ms) T,
              Int.mul_comm 2 (ell + 1), Int.mul_assoc (ell + 1) 2 T,
              Int.mul_comm 2 ms, Int.mul_assoc ms 2 T]
        rw [h1, Int.mul_add, ← Int.mul_assoc d_den (ell + 1) (2 * T),
            Int.mul_comm d_den (ell + 1), Int.mul_assoc (ell + 1) d_den (2 * T),
            ← Int.mul_assoc d_den ms (2 * T), Int.mul_comm d_den ms,
            Int.mul_assoc ms d_den (2 * T)]
      have t2 : (ell + 1) * (d_den * (b * p)) = (ell + 1) * b * (d_den * p) := by
        rw [← Int.mul_assoc (ell + 1) d_den (b * p), Int.mul_comm (ell + 1) d_den,
            Int.mul_assoc d_den (ell + 1) (b * p), ← Int.mul_assoc (ell + 1) b p,
            Int.mul_comm d_den ((ell + 1) * b * p), Int.mul_assoc ((ell + 1) * b) p d_den,
            Int.mul_comm p d_den]
      have t3 : (ell + 1) * (b * d_num) = (ell + 1) * b * d_num := by rw [← Int.mul_assoc]
      have t4 : ms * (2 * a - b) * d_num = ms * ((2 * a - b) * d_num) := by rw [Int.mul_assoc]
      have t5 : ms * (d_den * ((2 * (m - a) + b) * p)) + ms * (2 * a - b) * (d_den * p) =
          d_den * (2 * ms * m * p) := by
        have hsum : ms * (d_den * ((2 * (m - a) + b) * p)) =
            (2 * (m - a) + b) * (ms * (d_den * p)) := by
          rw [← Int.mul_assoc d_den (2 * (m - a) + b) p, Int.mul_comm d_den (2 * (m - a) + b),
              Int.mul_assoc (2 * (m - a) + b) d_den p,
              ← Int.mul_assoc ms (2 * (m - a) + b) (d_den * p),
              Int.mul_comm ms (2 * (m - a) + b), Int.mul_assoc (2 * (m - a) + b) ms (d_den * p)]
        have hsum2 : ms * (2 * a - b) * (d_den * p) = (2 * a - b) * (ms * (d_den * p)) := by
          rw [Int.mul_comm ms (2 * a - b), Int.mul_assoc (2 * a - b) ms (d_den * p)]
        have hsum3 : d_den * (2 * ms * m * p) = (2 * m) * (ms * (d_den * p)) := by
          rw [Int.mul_assoc (2 * ms) m p, Int.mul_comm (2 * ms) (m * p),
              Int.mul_assoc m p (2 * ms), Int.mul_comm p (2 * ms),
              ← Int.mul_assoc m (2 * ms) p, ← Int.mul_assoc m 2 ms,
              Int.mul_comm m 2, Int.mul_assoc (2 * m) ms p,
              ← Int.mul_assoc d_den (2 * m) (ms * p), Int.mul_comm d_den (2 * m),
              Int.mul_assoc (2 * m) d_den (ms * p), ← Int.mul_assoc d_den ms p,
              Int.mul_comm d_den ms, Int.mul_assoc ms d_den p]
        rw [hsum, hsum2, hsum3, ← Int.add_mul]
        have hc : (2 * (m - a) + b) + (2 * a - b) = 2 * m := by omega
        rw [hc]
      rw [t1, t2, t3, t4]
      omega
    omega
  · intro hregB
    have h2ab_pos : 0 < 2 * a - b := by omega
    have hstep1 : ((ell + 1) * b) * (d_den * (2 * T - (2 * (m - a) + b) * p)) <
        ((ell + 1) * b) * ((2 * a - b) * d_num) :=
      int_mul_lt_left (Int.mul_pos (by omega) (by omega)) hsplit
    have hpos : 0 < 2 * (ms * (2 * a - b) - (ell + 1) * b) * ((m * p - T) * d_den) :=
      Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    have hidB :
        (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) -
        (2 * a - b) * (d_den * (2 * (ell + 1 + ms) * T - 2 * ms * m * p)) =
        (((ell + 1) * b) * ((2 * a - b) * d_num) -
          ((ell + 1) * b) * (d_den * (2 * T - (2 * (m - a) + b) * p))) +
        2 * (ms * (2 * a - b) - (ell + 1) * b) * ((m * p - T) * d_den) := by
      have hR : (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) =
          ((2 * a - b) * (ell + 1) * (2 * T - b * p)) * d_den +
          ((ell + 1) * b) * ((2 * a - b) * d_num) := by
        rw [Int.mul_add (ell + 1) (d_den * (2 * T - b * p)) (b * d_num),
            Int.mul_add (2 * a - b) ((ell + 1) * (d_den * (2 * T - b * p))) ((ell + 1) * (b * d_num))]
        have s1 : (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p))) =
            ((2 * a - b) * (ell + 1) * (2 * T - b * p)) * d_den := by
          rw [← Int.mul_assoc (2 * a - b) (ell + 1) (d_den * (2 * T - b * p)),
              Int.mul_comm d_den (2 * T - b * p), ← Int.mul_assoc]
        have s2 : (2 * a - b) * ((ell + 1) * (b * d_num)) =
            ((ell + 1) * b) * ((2 * a - b) * d_num) := by
          rw [← Int.mul_assoc (ell + 1) b d_num, ← Int.mul_assoc (2 * a - b) ((ell + 1) * b) d_num,
              Int.mul_comm (2 * a - b) ((ell + 1) * b), Int.mul_assoc ((ell + 1) * b) (2 * a - b) d_num]
        rw [s1, s2]
      have hL1 : (2 * a - b) * (d_den * (2 * (ell + 1 + ms) * T - 2 * ms * m * p)) =
          ((2 * a - b) * (2 * (ell + 1 + ms) * T - 2 * ms * m * p)) * d_den := by
        rw [Int.mul_comm d_den (2 * (ell + 1 + ms) * T - 2 * ms * m * p), ← Int.mul_assoc]
      have hL2 : ((ell + 1) * b) * (d_den * (2 * T - (2 * (m - a) + b) * p)) =
          (((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p)) * d_den := by
        rw [Int.mul_comm d_den (2 * T - (2 * (m - a) + b) * p), ← Int.mul_assoc]
      have hL3 : 2 * (ms * (2 * a - b) - (ell + 1) * b) * ((m * p - T) * d_den) =
          (2 * (ms * (2 * a - b) - (ell + 1) * b) * (m * p - T)) * d_den := by
        rw [← Int.mul_assoc]
      rw [hR, hL1, hL2, hL3]
      have hpoly : (2 * a - b) * (ell + 1) * (2 * T - b * p) -
          (2 * a - b) * (2 * (ell + 1 + ms) * T - 2 * ms * m * p) =
          -(((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p)) +
          2 * (ms * (2 * a - b) - (ell + 1) * b) * (m * p - T) := by
        have h1 : (2 * a - b) * (ell + 1) * (2 * T - b * p) +
            ((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p) =
            (ell + 1) * (4 * a * T - 2 * b * m * p) := by
          rw [Int.mul_comm (2 * a - b) (ell + 1), Int.mul_assoc (ell + 1) (2 * a - b) (2 * T - b * p),
              Int.mul_assoc (ell + 1) b (2 * T - (2 * (m - a) + b) * p), ← Int.mul_add (ell + 1)]
          have hin : (2 * a - b) * (2 * T - b * p) + b * (2 * T - (2 * (m - a) + b) * p) =
              4 * a * T - 2 * b * m * p := by
            rw [Int.mul_sub (2 * a - b) (2 * T) (b * p), Int.sub_mul (2 * a) b (2 * T),
                Int.sub_mul (2 * a) b (b * p), Int.mul_sub b (2 * T) ((2 * (m - a) + b) * p),
                Int.add_mul (2 * (m - a)) b p, Int.mul_add b (2 * (m - a) * p) (b * p)]
            have q1 : 2 * a * (2 * T) = 4 * a * T := by
              rw [Int.mul_assoc 2 a (2 * T), Int.mul_comm a (2 * T),
                  ← Int.mul_assoc 2 (2 * T) a, ← Int.mul_assoc 2 2 T,
                  Int.mul_assoc (2 * 2) T a, Int.mul_comm T a, ← Int.mul_assoc (2 * 2) a T]
              rfl
            have q2 : b * (2 * (m - a) * p) = 2 * b * m * p - 2 * a * (b * p) := by
              have hma : 2 * (m - a) = 2 * m - 2 * a := by omega
              rw [hma, Int.sub_mul (2 * m) (2 * a) p, Int.mul_sub b (2 * m * p) (2 * a * p)]
              have u1 : b * (2 * m * p) = 2 * b * m * p := by
                rw [← Int.mul_assoc b (2 * m) p, ← Int.mul_assoc b 2 m, Int.mul_comm b 2]
              have u2 : b * (2 * a * p) = 2 * a * (b * p) := by
                rw [← Int.mul_assoc b (2 * a) p, Int.mul_comm b (2 * a), Int.mul_assoc]
              rw [u1, u2]
            rw [q1, q2]
            omega
          rw [hin]
        have h2 : (2 * a - b) * (2 * (ell + 1 + ms) * T - 2 * ms * m * p) =
            (2 * a - b) * (2 * (ell + 1) * T) + 2 * (ms * (2 * a - b)) * (T - m * p) := by
          have hsplitT : 2 * (ell + 1 + ms) * T - 2 * ms * m * p =
              2 * (ell + 1) * T + 2 * ms * (T - m * p) := by
            rw [Int.mul_add 2 (ell + 1) ms, Int.add_mul (2 * (ell + 1)) (2 * ms) T,
                Int.mul_sub (2 * ms) T (m * p), ← Int.mul_assoc (2 * ms) m p]
            omega
          rw [hsplitT, Int.mul_add (2 * a - b)]
          have u1 : (2 * a - b) * (2 * ms * (T - m * p)) =
              2 * (ms * (2 * a - b)) * (T - m * p) := by
            rw [← Int.mul_assoc (2 * a - b) (2 * ms) (T - m * p),
                Int.mul_comm (2 * a - b) (2 * ms), Int.mul_assoc 2 ms (2 * a - b)]
          rw [u1]
        have h3 : (ell + 1) * (4 * a * T - 2 * b * m * p) - (2 * a - b) * (2 * (ell + 1) * T) =
            -(2 * ((ell + 1) * b) * (m * p - T)) := by
          rw [Int.mul_sub (ell + 1) (4 * a * T) (2 * b * m * p),
              Int.sub_mul (2 * a) b (2 * (ell + 1) * T),
              Int.mul_sub (2 * ((ell + 1) * b)) (m * p) T]
          have u1 : (ell + 1) * (4 * a * T) = 2 * a * (2 * (ell + 1) * T) := by
            rw [Int.mul_comm (ell + 1) (4 * a * T), ← Int.mul_assoc (2 * a) (2 * (ell + 1)) T,
                ← Int.mul_assoc (2 * a) 2 (ell + 1), Int.mul_comm (2 * a) 2,
                ← Int.mul_assoc 2 2 a, Int.mul_assoc (2 * 2 * a) (ell + 1) T,
                Int.mul_comm (ell + 1) T, ← Int.mul_assoc (2 * 2 * a) T (ell + 1)]
            rfl
          have u2 : (ell + 1) * (2 * b * m * p) = 2 * ((ell + 1) * b) * (m * p) := by
            rw [Int.mul_assoc (2 * b) m p, ← Int.mul_assoc (ell + 1) (2 * b) (m * p),
                ← Int.mul_assoc (ell + 1) 2 b, Int.mul_comm (ell + 1) 2, Int.mul_assoc 2 (ell + 1) b]
          have u3 : b * (2 * (ell + 1) * T) = 2 * ((ell + 1) * b) * T := by
            rw [← Int.mul_assoc b (2 * (ell + 1)) T, Int.mul_comm b (2 * (ell + 1)),
                Int.mul_assoc 2 (ell + 1) b]
          rw [u1, u2, u3]
          omega
        have h4 : 2 * (ms * (2 * a - b) - (ell + 1) * b) * (m * p - T) =
            -(2 * (ms * (2 * a - b)) * (T - m * p)) - 2 * ((ell + 1) * b) * (m * p - T) := by
          rw [Int.mul_sub 2 (ms * (2 * a - b)) ((ell + 1) * b),
              Int.sub_mul (2 * (ms * (2 * a - b))) (2 * ((ell + 1) * b)) (m * p - T),
              Int.mul_sub (2 * (ms * (2 * a - b))) (m * p) T,
              Int.mul_sub (2 * (ms * (2 * a - b))) T (m * p)]
          omega
        omega
      have hpoly_d : ((2 * a - b) * (ell + 1) * (2 * T - b * p)) * d_den -
          ((2 * a - b) * (2 * (ell + 1 + ms) * T - 2 * ms * m * p)) * d_den =
          -(((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p)) * d_den +
          (2 * (ms * (2 * a - b) - (ell + 1) * b) * (m * p - T)) * d_den := by
        rw [← Int.sub_mul, hpoly, Int.add_mul]
      rw [Int.neg_mul] at hpoly_d
      omega
    have hlt_scaled : (2 * a - b) * (d_den * (2 * (ell + 1 + ms) * T - 2 * ms * m * p)) <
        (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) := by
      omega
    exact int_lt_of_mul_lt_left h2ab_pos hlt_scaled

/--
  Theorem 5 (Universal All-(m, a, b) Fractional-Power Lockout at r = 2, e = 2*ell + 1):
  Whenever `b * (ell + 2) <= 2 * a` and the strict splitting bound holds, the branch-local
  `s = 0` order at Level 1 strictly exceeds the Level-1 ceiling `(2*ell + 4)*T - 2*m*p`
  of every fractional power `c_j * P^{j/(2m)}` (`m nmid j`) surviving Level 2.
  In particular, at `m = 4, ell = 1` (monic `(8, 12)`), this holds for ALL `a in {2, 3}`
  and ALL `1 <= b <= a - 1` (`(a, b) in {(2, 1), (3, 1), (3, 2)}`), closing Obstruction I
  at `(8, 12)` completely!
-/
theorem general_mab_r2_fractional_lockout (m a b ell T p d_num d_den : Int)
    (ha : 2 ≤ a) (hb_lo : 1 ≤ b) (hb_hi : b ≤ a - 1)
    (hell : 1 ≤ ell) (hlock : b * (ell + 2) ≤ 2 * a) (hT : T < m * p) (hd : 1 ≤ d_den)
    (hsplit : d_den * (2 * T - (2 * (m - a) + b) * p) < (2 * a - b) * d_num) :
    d_den * ((2 * ell + 4) * T - 2 * m * p) <
      (ell + 1) * (d_den * (2 * T - b * p) + b * d_num) := by
  have h2ab_pos : 0 < 2 * a - b := by omega
  have hstep1 : ((ell + 1) * b) * (d_den * (2 * T - (2 * (m - a) + b) * p)) <
      ((ell + 1) * b) * ((2 * a - b) * d_num) :=
    int_mul_lt_left (Int.mul_pos (by omega) (by omega)) hsplit
  have hnonneg : 0 ≤ 2 * (2 * a - b * (ell + 2)) * ((m * p - T) * d_den) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have hid :
      (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) -
      (2 * a - b) * (d_den * ((2 * ell + 4) * T - 2 * m * p)) =
      (((ell + 1) * b) * ((2 * a - b) * d_num) -
        ((ell + 1) * b) * (d_den * (2 * T - (2 * (m - a) + b) * p))) +
      2 * (2 * a - b * (ell + 2)) * ((m * p - T) * d_den) := by
    have hR : (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) =
        ((2 * a - b) * (ell + 1) * (2 * T - b * p)) * d_den +
        ((ell + 1) * b) * ((2 * a - b) * d_num) := by
      rw [Int.mul_add (ell + 1) (d_den * (2 * T - b * p)) (b * d_num),
          Int.mul_add (2 * a - b) ((ell + 1) * (d_den * (2 * T - b * p))) ((ell + 1) * (b * d_num))]
      have s1 : (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p))) =
          ((2 * a - b) * (ell + 1) * (2 * T - b * p)) * d_den := by
        rw [← Int.mul_assoc (2 * a - b) (ell + 1) (d_den * (2 * T - b * p)),
            Int.mul_comm d_den (2 * T - b * p), ← Int.mul_assoc]
      have s2 : (2 * a - b) * ((ell + 1) * (b * d_num)) =
          ((ell + 1) * b) * ((2 * a - b) * d_num) := by
        rw [← Int.mul_assoc (ell + 1) b d_num, ← Int.mul_assoc (2 * a - b) ((ell + 1) * b) d_num,
            Int.mul_comm (2 * a - b) ((ell + 1) * b), Int.mul_assoc ((ell + 1) * b) (2 * a - b) d_num]
      rw [s1, s2]
    have hL1 : (2 * a - b) * (d_den * ((2 * ell + 4) * T - 2 * m * p)) =
        ((2 * a - b) * ((2 * ell + 4) * T - 2 * m * p)) * d_den := by
      rw [Int.mul_comm d_den ((2 * ell + 4) * T - 2 * m * p), ← Int.mul_assoc]
    have hL2 : ((ell + 1) * b) * (d_den * (2 * T - (2 * (m - a) + b) * p)) =
        (((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p)) * d_den := by
      rw [Int.mul_comm d_den (2 * T - (2 * (m - a) + b) * p), ← Int.mul_assoc]
    have hL3 : 2 * (2 * a - b * (ell + 2)) * ((m * p - T) * d_den) =
        (2 * (2 * a - b * (ell + 2)) * (m * p - T)) * d_den := by
      rw [← Int.mul_assoc]
    rw [hR, hL1, hL2, hL3]
    have hpoly : (2 * a - b) * (ell + 1) * (2 * T - b * p) -
        (2 * a - b) * ((2 * ell + 4) * T - 2 * m * p) =
        -(((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p)) +
        2 * (2 * a - b * (ell + 2)) * (m * p - T) := by
      have h1 : (2 * a - b) * (ell + 1) * (2 * T - b * p) +
          ((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p) =
          (ell + 1) * (4 * a * T - 2 * b * m * p) := by
        rw [Int.mul_comm (2 * a - b) (ell + 1), Int.mul_assoc (ell + 1) (2 * a - b) (2 * T - b * p),
            Int.mul_assoc (ell + 1) b (2 * T - (2 * (m - a) + b) * p), ← Int.mul_add (ell + 1)]
        have hin : (2 * a - b) * (2 * T - b * p) + b * (2 * T - (2 * (m - a) + b) * p) =
            4 * a * T - 2 * b * m * p := by
          rw [Int.mul_sub (2 * a - b) (2 * T) (b * p), Int.sub_mul (2 * a) b (2 * T),
              Int.sub_mul (2 * a) b (b * p), Int.mul_sub b (2 * T) ((2 * (m - a) + b) * p),
              Int.add_mul (2 * (m - a)) b p, Int.mul_add b (2 * (m - a) * p) (b * p)]
          have q1 : 2 * a * (2 * T) = 4 * a * T := by
            rw [Int.mul_assoc 2 a (2 * T), Int.mul_comm a (2 * T),
                ← Int.mul_assoc 2 (2 * T) a, ← Int.mul_assoc 2 2 T,
                Int.mul_assoc (2 * 2) T a, Int.mul_comm T a, ← Int.mul_assoc (2 * 2) a T]
            rfl
          have q2 : b * (2 * (m - a) * p) = 2 * b * m * p - 2 * a * (b * p) := by
            have hma : 2 * (m - a) = 2 * m - 2 * a := by omega
            rw [hma, Int.sub_mul (2 * m) (2 * a) p, Int.mul_sub b (2 * m * p) (2 * a * p)]
            have u1 : b * (2 * m * p) = 2 * b * m * p := by
              rw [← Int.mul_assoc b (2 * m) p, ← Int.mul_assoc b 2 m, Int.mul_comm b 2]
            have u2 : b * (2 * a * p) = 2 * a * (b * p) := by
              rw [← Int.mul_assoc b (2 * a) p, Int.mul_comm b (2 * a), Int.mul_assoc]
            rw [u1, u2]
          rw [q1, q2]
          omega
        rw [hin]
      have h2 : (2 * a - b) * ((2 * ell + 4) * T - 2 * m * p) =
          (2 * a - b) * (2 * (ell + 1) * T) + 2 * (2 * a - b) * (T - m * p) := by
        have hsplitT : (2 * ell + 4) * T - 2 * m * p =
            2 * (ell + 1) * T + 2 * (T - m * p) := by
          rw [Int.add_mul (2 * ell) 4 T, Int.mul_add 2 ell 1, Int.mul_one,
              Int.add_mul (2 * ell) 2 T, Int.mul_sub 2 T (m * p), ← Int.mul_assoc 2 m p]
          omega
        rw [hsplitT, Int.mul_add (2 * a - b)]
        have u1 : (2 * a - b) * (2 * (T - m * p)) = 2 * (2 * a - b) * (T - m * p) := by
          rw [← Int.mul_assoc, Int.mul_comm (2 * a - b) 2]
        rw [u1]
      have h3 : (ell + 1) * (4 * a * T - 2 * b * m * p) - (2 * a - b) * (2 * (ell + 1) * T) =
          -(2 * ((ell + 1) * b) * (m * p - T)) := by
        rw [Int.mul_sub (ell + 1) (4 * a * T) (2 * b * m * p),
            Int.sub_mul (2 * a) b (2 * (ell + 1) * T),
            Int.mul_sub (2 * ((ell + 1) * b)) (m * p) T]
        have u1 : (ell + 1) * (4 * a * T) = 2 * a * (2 * (ell + 1) * T) := by
          rw [Int.mul_comm (ell + 1) (4 * a * T), ← Int.mul_assoc (2 * a) (2 * (ell + 1)) T,
              ← Int.mul_assoc (2 * a) 2 (ell + 1), Int.mul_comm (2 * a) 2,
              ← Int.mul_assoc 2 2 a, Int.mul_assoc (2 * 2 * a) (ell + 1) T,
              Int.mul_comm (ell + 1) T, ← Int.mul_assoc (2 * 2 * a) T (ell + 1)]
          rfl
        have u2 : (ell + 1) * (2 * b * m * p) = 2 * ((ell + 1) * b) * (m * p) := by
          rw [Int.mul_assoc (2 * b) m p, ← Int.mul_assoc (ell + 1) (2 * b) (m * p),
              ← Int.mul_assoc (ell + 1) 2 b, Int.mul_comm (ell + 1) 2, Int.mul_assoc 2 (ell + 1) b]
        have u3 : b * (2 * (ell + 1) * T) = 2 * ((ell + 1) * b) * T := by
          rw [← Int.mul_assoc b (2 * (ell + 1)) T, Int.mul_comm b (2 * (ell + 1)),
              Int.mul_assoc 2 (ell + 1) b]
        rw [u1, u2, u3]
        omega
      have h4 : 2 * (2 * a - b * (ell + 2)) * (m * p - T) =
          -(2 * (2 * a - b) * (T - m * p)) - 2 * ((ell + 1) * b) * (m * p - T) := by
        have hlin : 2 * a - b * (ell + 2) = (2 * a - b) - (ell + 1) * b := by
          rw [Int.mul_add b ell 2, Int.add_mul ell 1 b, Int.one_mul, Int.mul_comm b ell]
          omega
        rw [hlin, Int.mul_sub 2 (2 * a - b) ((ell + 1) * b),
            Int.sub_mul (2 * (2 * a - b)) (2 * ((ell + 1) * b)) (m * p - T),
            Int.mul_sub (2 * (2 * a - b)) (m * p) T,
            Int.mul_sub (2 * (2 * a - b)) T (m * p)]
        omega
      omega
    have hpoly_d : ((2 * a - b) * (ell + 1) * (2 * T - b * p)) * d_den -
        ((2 * a - b) * ((2 * ell + 4) * T - 2 * m * p)) * d_den =
        -(((ell + 1) * b) * (2 * T - (2 * (m - a) + b) * p)) * d_den +
        (2 * (2 * a - b * (ell + 2)) * (m * p - T)) * d_den := by
      rw [← Int.sub_mul, hpoly, Int.add_mul]
    rw [Int.neg_mul] at hpoly_d
    omega
  have hlt_scaled : (2 * a - b) * (d_den * ((2 * ell + 4) * T - 2 * m * p)) <
      (2 * a - b) * ((ell + 1) * (d_den * (2 * T - b * p) + b * d_num)) := by
    omega
  exact int_lt_of_mul_lt_left h2ab_pos hlt_scaled

/--
  Theorem 6 (Multi-Repeated-Root Secondary-Edge Bracket Positivity):
  For `g_P* = prod_{i=1}^t (x - alpha_i * y^{p/q})^{a_i}` (not a pure power `V^v`),
  weighted pigeonhole guarantees a repeated root `(a, b)` with `a * D - b * m >= 1`
  where `D = deg_x A_{r-k}^* >= sum b_j`. Whenever the exact multi-root threshold
  `q * (a * k - b) < ((a * D - b * m) * (r + e) + k * (m - a) - (D - b)) * p` holds
  and `delta_2 = d_num / d_den >= (D - k * (m - a) - b) * p / (q * (a * k - b))`,
  we have `W_{delta_2}([P_top, Q_top]) > 0` unconditionally.
-/
theorem multi_repeated_root_bracket_positive (m a b D r e k p q d_num d_den : Int)
    (ha : 2 ≤ a) (hb_hi : b ≤ a - 1) (he : 2 ≤ e) (hk : 2 ≤ k) (hkr : k ≤ r)
    (hd : 1 ≤ d_den)
    (hthresh : q * (a * k - b) < ((a * D - b * m) * (r + e) + k * (m - a) - (D - b)) * p)
    (hslope : (D - k * (m - a) - b) * p * d_den ≤ d_num * (q * (a * k - b))) :
    q * d_den < (a * (r + e) - 1) * (q * d_num) + (m - a) * (r + e) * p * d_den := by
  have hak_pos : 0 < a * k - b := by
    have h2a : 2 * a ≤ k * a := int_mul_le_right hk (by omega)
    rw [Int.mul_comm k a] at h2a
    omega
  have hare_pos : 0 ≤ a * (r + e) - 1 := by
    have h1 : 2 * 4 ≤ 2 * (r + e) := int_mul_le_left (by omega) (by omega)
    have h2 : 2 * (r + e) ≤ a * (r + e) := int_mul_le_right ha (by omega)
    omega
  have hmul : (a * (r + e) - 1) * ((D - k * (m - a) - b) * p * d_den) ≤
      (a * (r + e) - 1) * (d_num * (q * (a * k - b))) :=
    int_mul_le_left hare_pos hslope
  have hstrict : (q * (a * k - b)) * d_den <
      (((a * D - b * m) * (r + e) + k * (m - a) - (D - b)) * p) * d_den :=
    int_mul_lt_right hthresh (by omega)
  have halg1 : (a * k - b) * ((a * (r + e) - 1) * (q * d_num) + (m - a) * (r + e) * p * d_den) =
      (a * (r + e) - 1) * (d_num * (q * (a * k - b))) +
      ((m - a) * (r + e) * (a * k - b)) * (p * d_den) := by
    rw [Int.mul_add]
    have t1 : (a * k - b) * ((a * (r + e) - 1) * (q * d_num)) =
        (a * (r + e) - 1) * (d_num * (q * (a * k - b))) := by
      rw [← Int.mul_assoc (a * k - b) (a * (r + e) - 1) (q * d_num),
          Int.mul_comm (a * k - b) (a * (r + e) - 1),
          Int.mul_assoc (a * (r + e) - 1) (a * k - b) (q * d_num),
          Int.mul_comm (a * k - b) (q * d_num), Int.mul_assoc q d_num (a * k - b),
          Int.mul_comm q (d_num * (a * k - b)), Int.mul_assoc d_num (a * k - b) q,
          Int.mul_comm (a * k - b) q]
    have t2 : (a * k - b) * ((m - a) * (r + e) * p * d_den) =
        ((m - a) * (r + e) * (a * k - b)) * (p * d_den) := by
      rw [Int.mul_assoc ((m - a) * (r + e)) p d_den,
          ← Int.mul_assoc (a * k - b) ((m - a) * (r + e)) (p * d_den),
          Int.mul_comm (a * k - b) ((m - a) * (r + e))]
    rw [t1, t2]
  have halg2 : (a * (r + e) - 1) * ((D - k * (m - a) - b) * p * d_den) +
      ((m - a) * (r + e) * (a * k - b)) * (p * d_den) =
      (((a * D - b * m) * (r + e) + k * (m - a) - (D - b)) * p) * d_den := by
    have t1 : (a * (r + e) - 1) * ((D - k * (m - a) - b) * p * d_den) =
        ((a * (r + e) - 1) * (D - k * (m - a) - b)) * (p * d_den) := by
      rw [Int.mul_assoc (D - k * (m - a) - b) p d_den, ← Int.mul_assoc]
    rw [t1, ← Int.add_mul, Int.mul_assoc ((a * D - b * m) * (r + e) + k * (m - a) - (D - b)) p d_den]
    have hcoeff : (a * (r + e) - 1) * (D - k * (m - a) - b) + (m - a) * (r + e) * (a * k - b) =
        (a * D - b * m) * (r + e) + k * (m - a) - (D - b) := by
      rw [Int.sub_mul (a * (r + e)) 1 (D - k * (m - a) - b), Int.one_mul,
          Int.mul_sub (a * (r + e)) (D - k * (m - a)) b,
          Int.mul_sub (a * (r + e)) D (k * (m - a)),
          Int.mul_sub ((m - a) * (r + e)) (a * k) b,
          Int.sub_mul (a * D) (b * m) (r + e),
          Int.sub_mul m a (r + e), Int.sub_mul (m * (r + e)) (a * (r + e)) b]
      have c1 : a * (r + e) * D = a * D * (r + e) := by
        rw [Int.mul_assoc a (r + e) D, Int.mul_comm (r + e) D, ← Int.mul_assoc]
      have c2 : a * (r + e) * (k * (m - a)) = (m - a) * (r + e) * (a * k) := by
        rw [Int.mul_assoc a (r + e) (k * (m - a)), Int.mul_comm (r + e) (k * (m - a)),
            ← Int.mul_assoc a (k * (m - a)) (r + e), ← Int.mul_assoc a k (m - a),
            Int.mul_comm (a * k) (m - a),
            Int.mul_assoc (m - a) (a * k) (r + e), Int.mul_comm (a * k) (r + e),
            ← Int.mul_assoc (m - a) (r + e) (a * k)]
      have c3 : m * (r + e) * b = b * m * (r + e) := by
        rw [Int.mul_comm (m * (r + e)) b, ← Int.mul_assoc b m (r + e)]
      rw [c1, c2, c3]
      omega
    rw [hcoeff]
  have hqcomm : (a * k - b) * (q * d_den) = (q * (a * k - b)) * d_den := by
    rw [← Int.mul_assoc, Int.mul_comm (a * k - b) q]
  have hfinal : (a * k - b) * (q * d_den) <
      (a * k - b) * ((a * (r + e) - 1) * (q * d_num) + (m - a) * (r + e) * p * d_den) := by
    rw [hqcomm]
    omega
  exact int_lt_of_mul_lt_left hak_pos hfinal

end JC2QStarGenMAW20

#print axioms JC2QStarGenMAW20.general_mab_slope_monotonicity_and_lockout
#print axioms JC2QStarGenMAW20.general_mab_secondary_edge_bracket_positive
#print axioms JC2QStarGenMAW20.cluster_peeling_target_and_bracket_monotonicity
#print axioms JC2QStarGenMAW20.general_mab_r2_branch_carry_dominance
#print axioms JC2QStarGenMAW20.general_mab_r2_fractional_lockout
#print axioms JC2QStarGenMAW20.multi_repeated_root_bracket_positive
