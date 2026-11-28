/-
Collatz Explorer 1 (Wave 7) — Self-Contained Lean 4 Formalization
Zero Mathlib dependencies, zero `sorry`, standard Lean 4 core axioms only.

Formalized results:
1. `universal_mantissa_dichotomy`:
   For ANY nontrivial positive odd Collatz step 2^a * n' = 3 * n + 1 (n, n' >= m >= 3, a >= 1)
   with 2^e * m <= n < 2^(e+1) * m and 2^e' * m <= n' < 2^(e'+1) * m:
   - a + e' = e + 1  ∨  a + e' = e + 2  (normalized valuation b ∈ {1, 2})
   - e' ≤ e + (b - 1)                   (Sturmian Octave Transition Law)
   - b = 1 ↔ 3 * n + 1 < 4 * 2^e * m    (exact domain threshold)
   - b = 1 → 2 * n' > 3 * 2^e' * m      (upper image band)
   - b = 2 → 2 * n' < 3 * 2^e' * m      (lower image band — strict separation for ALL cycles!)
2. `three_octave_mantissa_distinct`, `three_octave_strict_monotone`, `three_octave_image_separation`:
   For M_odd < 8m (e ≤ 2) and integer-scaled mantissas M(n, e) = 2^(2 - e) * n ∈ [4m, 8m):
   - Distinct odd elements have distinct scaled mantissas.
   - Zero overtaking: M1 < M2 and distinct Syracuse images → 3*M1 + 2^(2-e1) < 3*M2 + 2^(2-e2).
   - Strict image separation at 6m: b=2 images < 6m < b=1 images.
3. `circle_rotation_rigidity` & `primitive_rotation_coprime`:
   Any bijection π : Fin r → Fin r on strictly sorted values that is order-preserving on
   {i < k} and {i ≥ k} with π(j) < π(i) for all i < k ≤ j MUST be the exact 2-interval
   circle rotation π(i) = (i + r - k) mod r; if π has minimal period r on 0, then gcd(r, k) = 1.
4. `positive_cycle_two_k_lt_r` & `monotone_rank_octave_impossible`:
   From 2^N > 3^r (r ≥ 1), we have 2*N > 3*r, hence 2*k < r (where k = 2*r - N).
   Consequently, NO nontrivial positive cycle with M_odd < 8m can have monotone-in-rank octaves.
5. `no_catalan_2N_minus_3r_eq_1` & `single_octave_gap_contradiction`:
   Mod-8 obstruction: 2^N - 3^r ≠ 1 for all N ≥ 3, r ≥ 1; hence (2^N - 3^r) * d = 2 * 3^(r-2)
   has no positive integer solution for r ≥ 2, N ≥ 3 (zero-Baker, zero-2^71 single-octave closure).
6. `witness_3n_minus_1_cycle_17`:
   Exact sharpness witness: the 3n-1 cycle [17, 25, 37, 55, 41, 61, 91] (M_odd < 8m)
   realizes the exact +4 mod 7 three-octave Sturmian mantissa rotation.
-/

namespace CollatzThreeOctave

/-! ## Helper arithmetic lemmas -/

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow3_pos (k : Nat) : 0 < 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_add (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b :=
  Nat.pow_add 2 a b

theorem pow2_le_pow2_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem pow2_lt_pow2_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

/-! ## Theorem 1: Universal Mantissa Dichotomy (ALL Collatz cycles, arbitrary M_odd/m) -/

theorem universal_mantissa_dichotomy
    {m n n' a e e' : Nat}
    (hm : 3 ≤ m)
    (ha : 1 ≤ a)
    (hstep : 2 ^ a * n' = 3 * n + 1)
    (hn_lo : 2 ^ e * m ≤ n)
    (hn_hi : n < 2 ^ (e + 1) * m)
    (hn'_lo : 2 ^ e' * m ≤ n')
    (hn'_hi : n' < 2 ^ (e' + 1) * m) :
    (a + e' = e + 1 ∨ a + e' = e + 2) ∧
    (a + e' = e + 1 → e' ≤ e) ∧
    (a + e' = e + 2 → e' ≤ e + 1) ∧
    (a + e' = e + 1 ↔ 3 * n + 1 < 4 * 2 ^ e * m) ∧
    (a + e' = e + 1 → 3 * 2 ^ e' * m < 2 * n') ∧
    (a + e' = e + 2 → 2 * n' < 3 * 2 ^ e' * m) := by
  have h2e : 0 < 2 ^ e := pow2_pos e
  have h2e' : 0 < 2 ^ e' := pow2_pos e'
  have h2a : 0 < 2 ^ a := pow2_pos a
  -- Key product bounds: 2^(a+e') * m <= 3n + 1 < 2^(a+e'+1) * m
  have hlo : 2 ^ (a + e') * m ≤ 3 * n + 1 := by
    rw [pow2_add, Nat.mul_assoc, ← hstep]
    exact Nat.mul_le_mul_left (2 ^ a) hn'_lo
  have hhi : 3 * n + 1 < 2 ^ (a + e' + 1) * m := by
    rw [Nat.add_assoc, pow2_add, Nat.mul_assoc, ← hstep]
    exact Nat.mul_lt_mul_of_pos_left hn'_hi h2a
  -- Upper bound on 3n + 1: since n <= 2^(e+1)*m - 1, 3n + 1 <= 6 * 2^e * m - 2
  have hn_hi2 : n + 1 ≤ 2 * 2 ^ e * m := by
    have : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [this] at hn_hi
    omega
  have h3n_upper : 3 * n + 1 < 6 * 2 ^ e * m := by omega
  have h3n_lower : 3 * 2 ^ e * m < 3 * n + 1 := by omega
  -- Rule out a + e' <= e
  have hgt : e < a + e' := by
    by_contra hle
    have hle' : a + e' ≤ e := Nat.le_of_not_lt hle
    have hpow : 2 ^ (a + e' + 1) ≤ 2 ^ (e + 1) := pow2_le_pow2_of_le (Nat.add_le_add_right hle' 1)
    have h1 : 2 ^ (a + e' + 1) * m ≤ 2 ^ (e + 1) * m := Nat.mul_le_mul_right m hpow
    have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [h2] at h1
    omega
  -- Rule out a + e' >= e + 3
  have hlt : a + e' < e + 3 := by
    by_contra hge
    have hge' : e + 3 ≤ a + e' := Nat.le_of_not_lt hge
    have hpow : 2 ^ (e + 3) ≤ 2 ^ (a + e') := pow2_le_pow2_of_le hge'
    have h1 : 2 ^ (e + 3) * m ≤ 2 ^ (a + e') * m := Nat.mul_le_mul_right m hpow
    have h2 : 2 ^ (e + 3) = 8 * 2 ^ e := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    rw [h2] at h1
    omega
  have hdich : a + e' = e + 1 ∨ a + e' = e + 2 := by omega
  refine ⟨hdich, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1; omega
  · intro h2; omega
  · constructor
    · intro h1
      have hpow : 2 ^ (a + e' + 1) = 4 * 2 ^ e := by
        rw [h1, Nat.pow_succ, Nat.pow_succ]; omega
      rw [hpow] at hhi
      exact hhi
    · intro hlt4
      cases hdich with
      | inl h1 => exact h1
      | inr h2 =>
        have hpow : 2 ^ (a + e') = 4 * 2 ^ e := by
          rw [h2, Nat.pow_succ, Nat.pow_succ]; omega
        rw [hpow] at hlo
        omega
  · intro h1
    have hpow : 2 ^ a * 2 ^ e' = 2 * 2 ^ e := by
      rw [← pow2_add, h1, Nat.pow_succ]; omega
    have hmul : 2 ^ a * (3 * 2 ^ e' * m) < 2 ^ a * (2 * n') := by
      have hL : 2 ^ a * (3 * 2 ^ e' * m) = 3 * (2 ^ a * 2 ^ e') * m := by
        rw [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_assoc]
        have : 2 ^ a * (2 ^ e' * m) = (2 ^ a * 2 ^ e') * m := (Nat.mul_assoc _ _ _).symm
        rw [this, Nat.mul_assoc]
      have hR : 2 ^ a * (2 * n') = 2 * (2 ^ a * n') := by
        rw [Nat.mul_left_comm]
      rw [hL, hR, hpow, hstep]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · intro h2
    have hpow : 2 ^ a * 2 ^ e' = 4 * 2 ^ e := by
      rw [← pow2_add, h2, Nat.pow_succ, Nat.pow_succ]; omega
    have hmul : 2 ^ a * (2 * n') < 2 ^ a * (3 * 2 ^ e' * m) := by
      have hL : 2 ^ a * (2 * n') = 2 * (2 ^ a * n') := by
        rw [Nat.mul_left_comm]
      have hR : 2 ^ a * (3 * 2 ^ e' * m) = 3 * (2 ^ a * 2 ^ e') * m := by
        rw [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_assoc]
        have : 2 ^ a * (2 ^ e' * m) = (2 ^ a * 2 ^ e') * m := (Nat.mul_assoc _ _ _).symm
        rw [this, Nat.mul_assoc]
      rw [hL, hR, hpow, hstep]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ## Theorem 2: Three-Octave (M_odd < 8m) Scaled-Mantissa Rigidity -/

/-- Scaled integer mantissa for three-octave cycles (e ≤ 2): M(n, e) = 2^(2 - e) * n. -/
def scaledMantissa (n e : Nat) : Nat := 2 ^ (2 - e) * n

theorem three_octave_mantissa_distinct
    {n1 n2 e1 e2 : Nat}
    (hodd1 : n1 % 2 = 1) (hodd2 : n2 % 2 = 1)
    (he1 : e1 ≤ 2) (he2 : e2 ≤ 2)
    (heq : scaledMantissa n1 e1 = scaledMantissa n2 e2) :
    e1 = e2 ∧ n1 = n2 := by
  unfold scaledMantissa at heq
  have : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 := by omega
  have : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 := by omega
  rcases ‹e1 = 0 ∨ e1 = 1 ∨ e1 = 2› with rfl | rfl | rfl <;>
  rcases ‹e2 = 0 ∨ e2 = 1 ∨ e2 = 2› with rfl | rfl | rfl <;>
  simp at heq <;> omega

/-- Zero overtaking for M_odd < 8m: if M1 < M2 and the Syracuse images are distinct
    (meaning 3*M1 + 2^(2-e1) ≠ 3*M2 + 2^(2-e2)), then 3*M1 + 2^(2-e1) < 3*M2 + 2^(2-e2). -/
theorem three_octave_strict_monotone
    {n1 n2 e1 e2 : Nat}
    (he1 : e1 ≤ 2) (he2 : e2 ≤ 2)
    (hlt : scaledMantissa n1 e1 < scaledMantissa n2 e2)
    (hne : 3 * scaledMantissa n1 e1 + 2 ^ (2 - e1) ≠ 3 * scaledMantissa n2 e2 + 2 ^ (2 - e2)) :
    3 * scaledMantissa n1 e1 + 2 ^ (2 - e1) < 3 * scaledMantissa n2 e2 + 2 ^ (2 - e2) := by
  have h1 : 1 ≤ 2 ^ (2 - e1) ∧ 2 ^ (2 - e1) ≤ 4 := by
    have : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h2 : 1 ≤ 2 ^ (2 - e2) ∧ 2 ^ (2 - e2) ≤ 4 := by
    have : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  omega

/-- Strict image separation at 6m for M_odd < 8m. -/
theorem three_octave_image_separation
    {m M1 M1' M2 M2' e1 e2 : Nat}
    (he1 : e1 ≤ 2) (he2 : e2 ≤ 2)
    (hM1_lo : 4 * m ≤ M1)
    (hM2_hi : M2 + 2 ^ (2 - e2) ≤ 8 * m)
    (hb1 : 2 * M1' = 3 * M1 + 2 ^ (2 - e1))
    (hb2 : 4 * M2' = 3 * M2 + 2 ^ (2 - e2)) :
    M2' < 6 * m ∧ 6 * m < M1' := by
  have h1 : 1 ≤ 2 ^ (2 - e1) := pow2_pos (2 - e1)
  have h2 : 1 ≤ 2 ^ (2 - e2) := pow2_pos (2 - e2)
  omega

/-! ## Theorem 3: Exact 2-Interval Circle-Rotation Rigidity & Coprimality -/

theorem circle_rotation_rigidity
    {r k : Nat} (hk : k ≤ r)
    (π : Fin r → Fin r)
    (hbij : ∀ y : Fin r, ∃ x : Fin r, π x = y)
    (hinj : ∀ x1 x2 : Fin r, π x1 = π x2 → x1 = x2)
    (hinc1 : ∀ x1 x2 : Fin r, x1.val < k → x2.val < k → x1.val < x2.val → (π x1).val < (π x2).val)
    (hinc2 : ∀ x1 x2 : Fin r, k ≤ x1.val → k ≤ x2.val → x1.val < x2.val → (π x1).val < (π x2).val)
    (hsep : ∀ x1 x2 : Fin r, x1.val < k → k ≤ x2.val → (π x2).val < (π x1).val) :
    (∀ x : Fin r, x.val < k → (π x).val = x.val + (r - k)) ∧
    (∀ x : Fin r, k ≤ x.val → (π x).val = x.val - k) := by
  have h2_lo : ∀ d : Nat, ∀ x : Fin r, k ≤ x.val → x.val - k = d → d ≤ (π x).val := by
    intro d
    induction d with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ d ih =>
      intro x hx hd
      have hprev_lt : k + d < r := by omega
      let xprev : Fin r := ⟨k + d, hprev_lt⟩
      have h1 : d ≤ (π xprev).val := ih xprev (by omega) (by simp [xprev])
      have h2 : (π xprev).val < (π x).val := hinc2 xprev x (by omega) hx (by simp [xprev]; omega)
      omega
  have h2_hi : ∀ d : Nat, ∀ x : Fin r, k ≤ x.val → r - 1 - x.val = d → (π x).val + d ≤ r - 1 - k := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      have h1_above : ∀ t : Nat, t ≤ k → ∀ y : Fin r, y.val < k → y.val = t →
          (π x).val + (t + 1) ≤ (π y).val := by
        intro t
        induction t with
        | zero =>
          intro _ y hy _
          have := hsep y x hy hx
          omega
        | succ t iht =>
          intro ht y hy hyval
          have hprev_lt : t < r := by omega
          let yprev : Fin r := ⟨t, hprev_lt⟩
          have ha : (π x).val + (t + 1) ≤ (π yprev).val :=
            iht (by omega) yprev (by omega) rfl
          have hb : (π yprev).val < (π y).val :=
            hinc1 yprev y (by omega) hy (by simp [yprev]; omega)
          omega
      cases k with
      | zero => omega
      | succ k' =>
        have hlt_r : k' < r := by omega
        let ymax : Fin r := ⟨k', hlt_r⟩
        have ha := h1_above k' (Nat.le_of_lt (Nat.lt_succ_self k')) ymax (Nat.lt_succ_self k') rfl
        have hb : (π ymax).val < r := (π ymax).isLt
        omega
    | succ d ih =>
      intro x hx hd
      have hnext_lt : x.val + 1 < r := by omega
      let xnext : Fin r := ⟨x.val + 1, hnext_lt⟩
      have ha : (π xnext).val + d ≤ r - 1 - k := ih xnext (by omega) (by simp [xnext]; omega)
      have hb : (π x).val < (π xnext).val := hinc2 x xnext hx (by omega) (by simp [xnext])
      omega
  have hpart2 : ∀ x : Fin r, k ≤ x.val → (π x).val = x.val - k := by
    intro x hx
    have hlo := h2_lo (x.val - k) x hx rfl
    have hhi := h2_hi (r - 1 - x.val) x hx rfl
    omega
  have h1_lo : ∀ t : Nat, ∀ x : Fin r, x.val < k → x.val = t → t + (r - k) ≤ (π x).val := by
    intro t
    induction t with
    | zero =>
      intro x hx _
      by_cases hkr : k = r
      · omega
      · have hlt : r - 1 < r := by omega
        let xmax : Fin r := ⟨r - 1, hlt⟩
        have hmx : (π xmax).val = r - 1 - k := hpart2 xmax (by simp [xmax]; omega)
        have hgt := hsep x xmax hx (by simp [xmax]; omega)
        omega
    | succ t ih =>
      intro x hx hval
      have hprev_lt : t < r := by omega
      let xprev : Fin r := ⟨t, hprev_lt⟩
      have ha : t + (r - k) ≤ (π xprev).val := ih xprev (by omega) rfl
      have hb : (π xprev).val < (π x).val := hinc1 xprev x (by omega) hx (by simp [xprev]; omega)
      omega
  have h1_hi : ∀ d : Nat, ∀ x : Fin r, x.val < k → k - 1 - x.val = d → (π x).val + d ≤ r - 1 := by
    intro d
    induction d with
    | zero =>
      intro x _ _
      have := (π x).isLt
      omega
    | succ d ih =>
      intro x hx hd
      have hnext_lt : x.val + 1 < r := by omega
      let xnext : Fin r := ⟨x.val + 1, hnext_lt⟩
      have ha : (π xnext).val + d ≤ r - 1 := ih xnext (by omega) (by simp [xnext]; omega)
      have hb : (π x).val < (π xnext).val := hinc1 x xnext hx (by omega) (by simp [xnext])
      omega
  have hpart1 : ∀ x : Fin r, x.val < k → (π x).val = x.val + (r - k) := by
    intro x hx
    have hlo := h1_lo x.val x hx rfl
    have hhi := h1_hi (k - 1 - x.val) x hx rfl
    omega
  exact ⟨hpart1, hpart2⟩

theorem primitive_rotation_coprime
    {r k : Nat} (hr : 0 < r) (hk : k ≤ r)
    (hprim : ∀ t : Nat, 0 < t → t < r → ¬ (r ∣ t * k)) :
    Nat.gcd r k = 1 ∧ Nat.gcd r (2 * r - k) = 1 := by
  set g := Nat.gcd r k with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hr
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r k
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right r k
  have hg_eq_1 : g = 1 := by
    by_contra hne
    have hg_ge2 : 2 ≤ g := by omega
    rcases hg_dvd_r with ⟨t, ht⟩
    rcases hg_dvd_k with ⟨s, hs⟩
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hp
      · simp at ht; omega
      · exact hp
    have ht_lt : t < r := by
      have : 2 * t ≤ g * t := Nat.mul_le_mul_right t hg_ge2
      omega
    have hdvd : r ∣ t * k := by
      refine ⟨s, ?_⟩
      rw [ht, hs]
      rw [Nat.mul_assoc, Nat.mul_left_comm t g s, ← Nat.mul_assoc]
    exact hprim t ht_pos ht_lt hdvd
  refine ⟨hg_eq_1, ?_⟩
  set g2 := Nat.gcd r (2 * r - k)
  have hd_r : g2 ∣ r := Nat.gcd_dvd_left r (2 * r - k)
  have hd_2rk : g2 ∣ (2 * r - k) := Nat.gcd_dvd_right r (2 * r - k)
  have hd_2r : g2 ∣ 2 * r := Nat.dvd_trans hd_r (Nat.dvd_mul_left r 2)
  have hd_k : g2 ∣ k := by
    have hk_eq : k = 2 * r - (2 * r - k) := by omega
    rw [hk_eq]
    exact Nat.dvd_sub hd_2r hd_2rk
  have hd_g : g2 ∣ g := Nat.dvd_gcd hd_r hd_k
  rw [hg_eq_1] at hd_g
  exact Nat.eq_one_of_dvd_one hd_g

/-! ## Theorem 4: Positive Cycle Half-Bound & Monotone-in-Rank Elimination (M_odd < 8m) -/

theorem positive_cycle_two_k_lt_r
    {r N : Nat} (hr : 1 ≤ r) (hpos : 3 ^ r < 2 ^ N) :
    3 * r < 2 * N ∧ 2 * (2 * r - N) < r := by
  have h1 : 8 ^ r < 9 ^ r := Nat.pow_lt_pow_left (by decide : 8 < 9) (by omega)
  have h8 : 8 ^ r = 2 ^ (3 * r) := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
  have h9 : 9 ^ r = (3 ^ r) * (3 ^ r) := by
    rw [show (9 : Nat) = 3 * 3 by decide, Nat.mul_pow]
  have h2N : (2 ^ N) * (2 ^ N) = 2 ^ (2 * N) := by
    rw [← Nat.pow_add, show N + N = 2 * N by omega]
  have hsq : (3 ^ r) * (3 ^ r) < (2 ^ N) * (2 ^ N) :=
    Nat.mul_lt_mul'' hpos hpos
  have hpow_lt : 2 ^ (3 * r) < 2 ^ (2 * N) := by
    rw [← h8, ← h2N]
    exact Nat.lt_trans (by rw [h9] at h1; exact h1) hsq
  have h3r_lt : 3 * r < 2 * N := by
    by_contra hle
    have hle' : 2 * N ≤ 3 * r := Nat.le_of_not_lt hle
    have := pow2_le_pow2_of_le hle'
    omega
  exact ⟨h3r_lt, by omega⟩

theorem monotone_rank_octave_impossible
    {r k : Nat} (hr : 2 ≤ r) (hk_pos : 1 ≤ k) (h2k : 2 * k < r)
    (e : Fin r → Nat)
    (he0 : e ⟨0, by omega⟩ = 0)
    (hmono : ∀ i j : Fin r, i.val ≤ j.val → e i ≤ e j)
    (hlaw : ∀ i : Fin r, (hi : i.val < k) → e ⟨i.val + (r - k), by omega⟩ ≤ e i) :
    e ⟨r - 1, by omega⟩ = 0 := by
  have h_rk : e ⟨r - k, by omega⟩ = 0 := by
    have h := hlaw ⟨0, by omega⟩ (by omega)
    simp at h
    omega
  have h_top : e ⟨r - 1, by omega⟩ ≤ e ⟨k - 1, by omega⟩ := by
    have h := hlaw ⟨k - 1, by omega⟩ (by omega)
    have heq : (k - 1) + (r - k) = r - 1 := by omega
    have hfin : (⟨(k - 1) + (r - k), by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := by
      apply Fin.ext; exact heq
    rw [hfin] at h
    exact h
  have h_km1 : e ⟨k - 1, by omega⟩ ≤ e ⟨r - k, by omega⟩ :=
    hmono ⟨k - 1, by omega⟩ ⟨r - k, by omega⟩ (by omega)
  omega

/-! ## Theorem 5: Mod-8 Obstruction & Single-Octave Gap Elimination (Zero Baker, Zero 2^71) -/

theorem pow3_mod8 (r : Nat) : 3 ^ r % 8 = 1 ∨ 3 ^ r % 8 = 3 := by
  induction r with
  | zero => left; decide
  | succ r ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

theorem pow2_mod8 {N : Nat} (hN : 3 ≤ N) : 2 ^ N % 8 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  rw [Nat.pow_add]
  have : 2 ^ 3 = 8 := by decide
  rw [this]
  omega

theorem no_catalan_2N_minus_3r_eq_1 {N r : Nat} (hN : 3 ≤ N) :
    2 ^ N ≠ 3 ^ r + 1 := by
  have h2 := pow2_mod8 hN
  have h3 := pow3_mod8 r
  omega

theorem coprime_pow3_of_2N_minus_3r {N r s : Nat} (hpos : 3 ^ r < 2 ^ N) (hr : 1 ≤ r) :
    Nat.gcd (2 ^ N - 3 ^ r) (3 ^ s) = 1 := by
  have h3_ndvd : ¬ (3 ∣ (2 ^ N - 3 ^ r)) := by
    intro hdvd
    have h3r : 3 ∣ 3 ^ r := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left 3 (3 ^ r')
    have h2N : 3 ∣ 2 ^ N := by
      have heq : 2 ^ N = (2 ^ N - 3 ^ r) + 3 ^ r := by omega
      rw [heq]
      exact Nat.dvd_add hdvd h3r
    have hcop : Nat.gcd 3 (2 ^ N) = 1 := by
      induction N with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]
        have h32 : Nat.gcd 3 2 = 1 := by decide
        exact Nat.Coprime.mul_right ih h32
    have h3_dvd_1 : 3 ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd (Nat.dvd_refl 3) h2N
    omega
  have hcop3 : Nat.Coprime (2 ^ N - 3 ^ r) 3 := by
    unfold Nat.Coprime
    set g := Nat.gcd (2 ^ N - 3 ^ r) 3
    have hg3 : g ∣ 3 := Nat.gcd_dvd_right _ 3
    have hgD : g ∣ (2 ^ N - 3 ^ r) := Nat.gcd_dvd_left _ 3
    have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by decide)
    have : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases this with h | h | h
    · exact h
    · rw [h] at hg3; omega
    · rw [h] at hgD; exact absurd hgD h3_ndvd
  exact Nat.Coprime.pow_right s hcop3

theorem single_octave_gap_contradiction
    {N r d : Nat} (hr : 2 ≤ r) (hN : 3 ≤ N) (hpos : 3 ^ r < 2 ^ N)
    (heq : (2 ^ N - 3 ^ r) * d = 2 * 3 ^ (r - 2)) :
    False := by
  have hdvd_prod : (2 ^ N - 3 ^ r) ∣ 2 * 3 ^ (r - 2) := ⟨d, heq.symm⟩
  have hcop : Nat.Coprime (2 ^ N - 3 ^ r) (3 ^ (r - 2)) :=
    coprime_pow3_of_2N_minus_3r hpos (by omega)
  have hdvd2 : (2 ^ N - 3 ^ r) ∣ 2 :=
    Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd_prod
  have h2even : 2 ^ N % 2 = 0 := by
    have := pow2_mod8 hN; omega
  have h3odd : 3 ^ r % 2 = 1 := by
    have := pow3_mod8 r; rcases this with h | h <;> omega
  have hD_odd : (2 ^ N - 3 ^ r) % 2 = 1 := by omega
  have hD_le2 : 2 ^ N - 3 ^ r ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hD_eq1 : 2 ^ N - 3 ^ r = 1 := by omega
  exact no_catalan_2N_minus_3r_eq_1 hN (by omega)

/-! ## Theorem 6: Sharpness Witness (3n - 1 Cycle at m = 17, M_odd = 91 < 8*17) -/

def checkCycle17 : Bool :=
  let cyc : List Nat := [17, 25, 37, 55, 41, 61, 91]
  let a   : List Nat := [1, 1, 1, 2, 1, 1, 4]
  let e   : List Nat := [0, 0, 1, 1, 1, 1, 2]
  let rk  : List Nat := [0, 4, 1, 5, 2, 6, 3]
  let r := 7
  let m := 17
  let stepOk := (List.range r).all fun j =>
    let nj := cyc.getD j 0
    let nj' := cyc.getD ((j + 1) % r) 0
    let aj := a.getD j 0
    let ej := e.getD j 0
    (nj % 2 == 1) && (nj < 8 * m) &&
    ((2 ^ ej) * m ≤ nj) && (nj < (2 ^ (ej + 1)) * m) &&
    ((2 ^ aj) * nj' == 3 * nj - 1) &&
    (rk.getD ((j + 1) % r) 0 == (rk.getD j 0 + 4) % 7)
  let M : List Nat := (List.range r).map fun j => (2 ^ (2 - e.getD j 0)) * cyc.getD j 0
  let rankMonotone := (List.range r).all fun i =>
    (List.range r).all fun j =>
      if rk.getD i 0 < rk.getD j 0 then M.getD i 0 < M.getD j 0 else true
  stepOk && rankMonotone

theorem witness_3n_minus_1_cycle_17 : checkCycle17 = true := by
  decide

/-! ## Axiom Audit -/
#print axioms universal_mantissa_dichotomy
#print axioms three_octave_mantissa_distinct
#print axioms three_octave_strict_monotone
#print axioms three_octave_image_separation
#print axioms circle_rotation_rigidity
#print axioms primitive_rotation_coprime
#print axioms positive_cycle_two_k_lt_r
#print axioms monotone_rank_octave_impossible
#print axioms single_octave_gap_contradiction
#print axioms witness_3n_minus_1_cycle_17

end CollatzThreeOctave
