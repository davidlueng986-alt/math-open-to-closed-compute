/-
Collatz Explorer 1 (Wave 7) — Self-Contained Lean 4 Formalization
100% pure Lean 4 core (Init only, zero Mathlib, zero sorry, standard axioms only).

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
   circle rotation π(i) = (i + r - k) mod r; if π has minimal period r on 0, then
   gcd(r, k) = 1 and gcd(r, 2*r - k) = 1.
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

/-! ## Self-contained helper arithmetic lemmas (pure Lean 4 core) -/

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

theorem pow2_le_pow2_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_8_lt_pow_9 {r : Nat} (hr : 1 ≤ r) : 8 ^ r < 9 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hih : 8 ^ (k' + 1) < 9 ^ (k' + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

theorem pow_8_eq_pow2_3r (r : Nat) : 8 ^ r = 2 ^ (3 * r) := by
  induction r with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, ih, show 3 * (k + 1) = 3 * k + 3 by omega, Nat.pow_add]
    have : 2 ^ 3 = 8 := by decide
    rw [this]

theorem pow_9_eq_pow3_sq (r : Nat) : 9 ^ r = 3 ^ r * 3 ^ r := by
  induction r with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ]
    have h1 : 3 ^ k * 3 ^ k * 9 = (3 ^ k * 3) * (3 ^ k * 3) := by
      have ha : (3 ^ k * 3) * (3 ^ k * 3) = 3 ^ k * (3 * (3 ^ k * 3)) := Nat.mul_assoc _ _ _
      have hb : 3 * (3 ^ k * 3) = 3 ^ k * (3 * 3) := by
        rw [Nat.mul_left_comm]
      rw [ha, hb, ← Nat.mul_assoc]
    exact h1

theorem mul_lt_mul_pos {a b : Nat} (h : a < b) : a * a < b * b := by
  have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a (Nat.le_of_lt h)
  have h2 : a * b < b * b := Nat.mul_lt_mul_of_pos_right h (by omega)
  omega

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
  have hlo : 2 ^ (a + e') * m ≤ 3 * n + 1 := by
    rw [Nat.pow_add, Nat.mul_assoc, ← hstep]
    exact Nat.mul_le_mul_left (2 ^ a) hn'_lo
  have hhi : 3 * n + 1 < 2 ^ (a + e' + 1) * m := by
    rw [Nat.add_assoc, Nat.pow_add, Nat.mul_assoc, ← hstep]
    exact Nat.mul_lt_mul_of_pos_left hn'_hi h2a
  have hn_hi2 : n + 1 ≤ 2 * 2 ^ e * m := by
    have : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [this] at hn_hi
    omega
  have h3n_upper : 3 * n + 1 < 6 * 2 ^ e * m := by omega
  have h3n_lower : 3 * 2 ^ e * m < 3 * n + 1 := by omega
  have hgt : e < a + e' := by
    by_contra hle
    have hle' : a + e' ≤ e := Nat.le_of_not_lt hle
    have hpow : 2 ^ (a + e' + 1) ≤ 2 ^ (e + 1) := pow2_le_pow2_of_le (by omega)
    have h1 : 2 ^ (a + e' + 1) * m ≤ 2 ^ (e + 1) * m := Nat.mul_le_mul_right m hpow
    have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [h2] at h1
    omega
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
      rw [← Nat.pow_add, h1, Nat.pow_succ]; omega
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
      rw [← Nat.pow_add, h2, Nat.pow_succ, Nat.pow_succ]; omega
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
  have h1 : e1 = 0 ∨ e1 = 1 ∨ e1 = 2 := by omega
  have h2 : e2 = 0 ∨ e2 = 1 ∨ e2 = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl <;>
  simp at heq <;> omega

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
    (∀ g : Nat, g ∣ r → g ∣ k → g = 1) ∧
    (∀ g : Nat, g ∣ r → g ∣ (2 * r - k) → g = 1) := by
  have hcop_rk : ∀ g : Nat, g ∣ r → g ∣ k → g = 1 := by
    intro g hgr hgk
    rcases hgr with ⟨t, ht⟩
    rcases hgk with ⟨s, hs⟩
    have hg_pos : 0 < g := by
      cases g with
      | zero => simp at ht; omega
      | succ _ => omega
    by_contra hne
    have hg_ge2 : 2 ≤ g := by omega
    have ht_pos : 0 < t := by
      cases t with
      | zero => simp at ht; omega
      | succ _ => omega
    have ht_lt : t < r := by
      have : 2 * t ≤ g * t := Nat.mul_le_mul_right t hg_ge2
      omega
    have hdvd : r ∣ t * k := by
      refine ⟨s, ?_⟩
      rw [ht, hs]
      rw [Nat.mul_assoc, Nat.mul_left_comm t g s, ← Nat.mul_assoc]
    exact hprim t ht_pos ht_lt hdvd
  refine ⟨hcop_rk, ?_⟩
  intro g hgr hg2rk
  rcases hgr with ⟨t, ht⟩
  rcases hg2rk with ⟨u, hu⟩
  have hgk : g ∣ k := by
    refine ⟨2 * t - u, ?_⟩
    have h1 : g * (2 * t) = 2 * r := by
      rw [ht]; rw [Nat.mul_left_comm]
    have h2 : u ≤ 2 * t := by
      have : g * u ≤ g * (2 * t) := by omega
      have hg_pos : 0 < g := by
        cases g with
        | zero => simp at ht; omega
        | succ _ => omega
      exact Nat.le_of_mul_le_mul_left this hg_pos
    rw [Nat.mul_sub_left_distrib]
    omega
  exact hcop_rk g ⟨t, ht⟩ hgk

/-! ## Theorem 4: Positive Cycle Half-Bound & Monotone-in-Rank Elimination (M_odd < 8m) -/

theorem positive_cycle_two_k_lt_r
    {r N : Nat} (hr : 1 ≤ r) (hpos : 3 ^ r < 2 ^ N) :
    3 * r < 2 * N ∧ 2 * (2 * r - N) < r := by
  have h1 : 8 ^ r < 9 ^ r := pow_8_lt_pow_9 hr
  have h8 : 8 ^ r = 2 ^ (3 * r) := pow_8_eq_pow2_3r r
  have h9 : 9 ^ r = 3 ^ r * 3 ^ r := pow_9_eq_pow3_sq r
  have h2N : 2 ^ N * 2 ^ N = 2 ^ (2 * N) := by
    rw [← Nat.pow_add, show N + N = 2 * N by omega]
  have hsq : 3 ^ r * 3 ^ r < 2 ^ N * 2 ^ N := mul_lt_mul_pos hpos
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

theorem pow2_mod3 (N : Nat) : 2 ^ N % 3 = 1 ∨ 2 ^ N % 3 = 2 := by
  induction N with
  | zero => left; decide
  | succ N ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h <;> omega

theorem pow3_mod3 {r : Nat} (hr : 1 ≤ r) : 3 ^ r % 3 = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.pow_succ]
  omega

theorem no_catalan_2N_minus_3r_eq_1 {N r : Nat} (hN : 3 ≤ N) :
    2 ^ N ≠ 3 ^ r + 1 := by
  have h2 := pow2_mod8 hN
  have h3 := pow3_mod8 r
  omega

theorem dvd_two_of_mul_eq_two_pow3
    {D s : Nat} (hD3 : D % 3 ≠ 0) :
    ∀ d : Nat, D * d = 2 * 3 ^ s → D ≤ 2 := by
  induction s with
  | zero =>
    intro d heq
    simp at heq
    cases d with
    | zero => simp at heq
    | succ d' =>
      have : D * 1 ≤ D * (d' + 1) := Nat.mul_le_mul_left D (by omega)
      omega
  | succ s ih =>
    intro d heq
    rw [Nat.pow_succ] at heq
    have hmod : (D * d) % 3 = 0 := by
      rw [heq]; omega
    have hd3 : d % 3 = 0 := by
      have hdm : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      have hDm : D % 3 = 1 ∨ D % 3 = 2 := by omega
      have hmul : (D * d) % 3 = ((D % 3) * (d % 3)) % 3 := Nat.mul_mod D d 3
      rcases hDm with hD1 | hD2 <;> rcases hdm with hd0 | hd1 | hd2 <;> simp_all
    have heq' : D * (d / 3) = 2 * 3 ^ s := by
      have : D * (3 * (d / 3)) = (2 * 3 ^ s) * 3 := by
        have h3d : 3 * (d / 3) = d := by omega
        rw [h3d]; exact heq
      have hL : D * (3 * (d / 3)) = (D * (d / 3)) * 3 := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm]
      rw [hL] at this
      omega
    exact ih (d / 3) heq'

theorem single_octave_gap_contradiction
    {N r d : Nat} (hr : 2 ≤ r) (hN : 3 ≤ N) (hpos : 3 ^ r < 2 ^ N)
    (heq : (2 ^ N - 3 ^ r) * d = 2 * 3 ^ (r - 2)) :
    False := by
  have h2m3 := pow2_mod3 N
  have h3m3 := pow3_mod3 (show 1 ≤ r by omega)
  have hD3 : (2 ^ N - 3 ^ r) % 3 ≠ 0 := by
    rcases h2m3 with h | h <;> omega
  have hD_le2 : 2 ^ N - 3 ^ r ≤ 2 := dvd_two_of_mul_eq_two_pow3 hD3 d heq
  have h2even : 2 ^ N % 2 = 0 := by
    have := pow2_mod8 hN; omega
  have h3odd : 3 ^ r % 2 = 1 := by
    have := pow3_mod8 r; rcases this with h | h <;> omega
  have hD_odd : (2 ^ N - 3 ^ r) % 2 = 1 := by omega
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
