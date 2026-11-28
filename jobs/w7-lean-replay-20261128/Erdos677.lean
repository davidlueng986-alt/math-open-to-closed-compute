/-
Erdős Problem #677 (JSP-000550): Disjoint Equal-LCM Consecutive-Integer Intervals
Formalized in pure Lean 4 (Init only, zero external dependencies, -DwarningAsError=true).

Statement:
  Let M(n, k) = lcm(n + 1, n + 2, ..., n + k).
  Erdős Problem #677 asks whether for all k ≥ 1 and all m ≥ n + k,
    M(n, k) ≠ M(m, k).

Verified unconditional theorems in this file:
  1. `erdos_677_k1`: Complete unconditional closure for k = 1.
  2. `erdos_677_k2`: Complete unconditional closure for k = 2.
  3. `gcd_lcm_distrib_right`: Lattice distributivity gcd(lcm(a, b), c) = lcm(gcd(a, c), gcd(b, c)).
  4. `prod_eq_R3_mul_lcm3`, `erdos_677_k3_diophantine_reduction`, `erdos_677_k3_no_solution_odd_n`:
     Exact k = 3 LCM-ratio theorem, Diophantine reduction, and unconditional closure for all odd n.
  5. `prod_eq_R4_mul_lcm4`, `erdos_677_k4_pell_reduction`, `erdos_677_k4_no_solution_mod3_2`:
     Exact k = 4 LCM-ratio theorem, Pell equation reduction (v^2 + 2 = 3u^2), and unconditional
     closure for all n ≡ 2 (mod 3).
  6. `prod_eq_R5_mul_lcm5`, `erdos_677_k5_diophantine_reduction`,
     `erdos_677_k5_envelope`, `erdos_677_k5_no_solution_mod12_7_11`:
     Exact k = 5 LCM-ratio classification mod 12 (R5(n) ∈ {2,4,6,8,12,24}), Diophantine
     reduction, exact algebraic search envelope P5(m) ≤ 12 * P5(n), and unconditional
     closure for the infinite residue classes n ≡ 7, 11 (mod 12) (1/6 of all natural numbers).
-/

namespace Erdos677

/-- `intervalLCM n k = lcm(n + 1, n + 2, ..., n + k)`. -/
def intervalLCM (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (intervalLCM n k) (n + k + 1)

/-- `intervalProd n k = (n + 1) * (n + 2) * ... * (n + k)`. -/
def intervalProd (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => intervalProd n k * (n + k + 1)

/-- Exact LCM-ratio factor for k = 3: `P3(n) = R3(n) * M(n, 3)`. -/
def R3 (n : Nat) : Nat :=
  if n % 2 = 0 then 1 else 2

/-- Exact LCM-ratio factor for k = 4: `P4(n) = R4(n) * M(n, 4)`. -/
def R4 (n : Nat) : Nat :=
  if n % 3 = 2 then 6 else 2

/-- Exact LCM-ratio factor for k = 5: `P5(n) = R5(n) * M(n, 5)`. -/
def R5 (n : Nat) : Nat :=
  (if n % 2 = 0 then 2 else if n % 4 = 1 then 4 else 8) *
  (if n % 3 = 0 then 1 else 3)

/-! ### Elementary GCD / LCM Helper Lemmas (Pure Init) -/

private theorem coprime_dvd_of_dvd_mul_left {a b c : Nat} (h : Nat.gcd a c = 1) (hd : c ∣ a * b) :
    c ∣ b := by
  have h1 : c ∣ Nat.gcd (a * b) (c * b) := Nat.dvd_gcd hd (Nat.dvd_mul_right c b)
  rw [Nat.gcd_mul_right, h, Nat.one_mul] at h1
  exact h1

private theorem coprime_mul_dvd_of_dvd_of_dvd {a b c : Nat} (h : Nat.gcd a b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul_left h hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

private theorem coprime_of_dvd {a b c d : Nat} (h : Nat.gcd a b = 1)
    (ha : c ∣ a) (hb : d ∣ b) : Nat.gcd c d = 1 := by
  have h1 : Nat.gcd c d ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left c d) ha) (Nat.dvd_trans (Nat.gcd_dvd_right c d) hb)
  rw [h] at h1
  exact Nat.dvd_one.mp h1

private theorem coprime_of_mul_gcd {g a' c' : Nat} (hg : 0 < g)
    (h : Nat.gcd (g * a') (g * c') = g) : Nat.gcd a' c' = 1 := by
  rw [Nat.gcd_mul_left] at h
  have h1 : g * Nat.gcd a' c' = g * 1 := by rw [Nat.mul_one]; exact h
  exact Nat.mul_left_cancel hg h1

private theorem coprime_gcd_mul_left_cancel {a b c : Nat} (h : Nat.gcd a c = 1) :
    Nat.gcd (a * b) c = Nat.gcd b c := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have hg : Nat.gcd a (Nat.gcd (a * b) c) = 1 :=
        coprime_of_dvd h (Nat.dvd_refl a) (Nat.gcd_dvd_right (a * b) c)
      exact coprime_dvd_of_dvd_mul_left hg (Nat.gcd_dvd_left (a * b) c)
    · exact Nat.gcd_dvd_right (a * b) c
  · apply Nat.dvd_gcd
    · exact Nat.dvd_trans (Nat.gcd_dvd_left b c) (Nat.dvd_mul_left b a)
    · exact Nat.gcd_dvd_right b c

private theorem coprime_gcd_mul_distrib {a b c : Nat} (h : Nat.gcd a b = 1) :
    Nat.gcd (a * b) c = Nat.gcd a c * Nat.gcd b c := by
  apply Nat.dvd_antisymm
  · cases Nat.eq_zero_or_pos c with
    | inl hc =>
      subst hc
      simp [Nat.gcd_zero_right]
      exact Nat.dvd_refl _
    | inr hc =>
      obtain ⟨ga, hga_eq⟩ : ∃ ga, ga = Nat.gcd a c := ⟨Nat.gcd a c, rfl⟩
      have hga_pos : 0 < ga := hga_eq ▸ Nat.gcd_pos_of_pos_right a hc
      rcases (hga_eq ▸ Nat.gcd_dvd_left a c) with ⟨a', ha'⟩
      rcases (hga_eq ▸ Nat.gcd_dvd_right a c) with ⟨c', hc'⟩
      have hcop_ac : Nat.gcd a' c' = 1 :=
        coprime_of_mul_gcd hga_pos (by rw [← ha', ← hc', ← hga_eq])
      have hcop_ga_b : Nat.gcd ga b = 1 :=
        coprime_of_dvd h ⟨a', ha'⟩ (Nat.dvd_refl b)
      have hgb : Nat.gcd b c = Nat.gcd b c' := by
        rw [hc', Nat.gcd_comm b (ga * c'), coprime_gcd_mul_left_cancel hcop_ga_b, Nat.gcd_comm]
      have hstep : Nat.gcd (a * b) c = ga * Nat.gcd b c' := by
        rw [ha', hc', Nat.mul_assoc, Nat.gcd_mul_left, coprime_gcd_mul_left_cancel hcop_ac]
      rw [hstep, hgb, hga_eq]
      exact Nat.dvd_refl _
  · have hcop_g : Nat.gcd (Nat.gcd a c) (Nat.gcd b c) = 1 :=
      coprime_of_dvd h (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left b c)
    exact coprime_mul_dvd_of_dvd_of_dvd hcop_g
      (Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a c) (Nat.dvd_mul_right a b))
        (Nat.gcd_dvd_right a c))
      (Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left b c) (Nat.dvd_mul_left b a))
        (Nat.gcd_dvd_right b c))

private theorem lcm_mul_left_eq (k a b : Nat) :
    Nat.lcm (k * a) (k * b) = k * Nat.lcm a b := by
  cases Nat.eq_zero_or_pos k with
  | inl hk =>
    subst hk
    simp [Nat.lcm_zero_left]
  | inr hk =>
    cases Nat.eq_zero_or_pos a with
    | inl ha =>
      subst ha
      simp [Nat.lcm_zero_left]
    | inr ha =>
      have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
      have h1 : k * Nat.gcd a b * Nat.lcm (k * a) (k * b) = k * a * (k * b) := by
        rw [← Nat.gcd_mul_left, Nat.gcd_mul_lcm]
      have h2 : k * Nat.gcd a b * (k * Nat.lcm a b) = k * a * (k * b) := by
        have hgl := Nat.gcd_mul_lcm a b
        calc
          k * Nat.gcd a b * (k * Nat.lcm a b)
              = k * k * (Nat.gcd a b * Nat.lcm a b) := by ac_rfl
          _ = k * k * (a * b) := by rw [hgl]
          _ = k * a * (k * b) := by ac_rfl
      exact Nat.mul_left_cancel (Nat.mul_pos hk hg_pos) (h1.trans h2.symm)

private theorem coprime_lcm_eq_mul {a b : Nat} (h : Nat.gcd a b = 1) :
    Nat.lcm a b = a * b := by
  have hgl := Nat.gcd_mul_lcm a b
  rw [h, Nat.one_mul] at hgl
  exact hgl

private theorem lcm_eq_left_of_dvd {a b : Nat} (h : b ∣ a) : Nat.lcm a b = a := by
  cases Nat.eq_zero_or_pos a with
  | inl ha => subst ha; simp [Nat.lcm_zero_left]
  | inr ha =>
    have hg : Nat.gcd a b = b := Nat.dvd_antisymm (Nat.gcd_dvd_right a b) (Nat.dvd_gcd h (Nat.dvd_refl b))
    have hgl := Nat.gcd_mul_lcm a b
    rw [hg] at hgl
    cases Nat.eq_zero_or_pos b with
    | inl hb =>
      subst hb
      rcases h with ⟨k, hk⟩
      simp at hk
      omega
    | inr hb =>
      have h1 : b * Nat.lcm a b = b * a := by rw [hgl, Nat.mul_comm]
      exact Nat.mul_left_cancel hb h1

/-- Lattice distributivity in `Nat`: `gcd(lcm(a, b), c) = lcm(gcd(a, c), gcd(b, c))`. -/
theorem gcd_lcm_distrib_right (a b c : Nat) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  cases Nat.eq_zero_or_pos a with
  | inl ha =>
    subst ha
    simp only [Nat.lcm_zero_left, Nat.gcd_zero_left]
    exact (lcm_eq_left_of_dvd (Nat.gcd_dvd_right b c)).symm
  | inr ha =>
  cases Nat.eq_zero_or_pos b with
  | inl hb =>
    subst hb
    simp only [Nat.lcm_zero_right, Nat.gcd_zero_left]
    rw [Nat.lcm_comm]
    exact (lcm_eq_left_of_dvd (Nat.gcd_dvd_right a c)).symm
  | inr hb =>
  cases Nat.eq_zero_or_pos c with
  | inl hc => subst hc; simp [Nat.gcd_zero_right]
  | inr hc =>
    obtain ⟨g, hg_eq⟩ : ∃ g, g = Nat.gcd a b := ⟨Nat.gcd a b, rfl⟩
    have hg_pos : 0 < g := hg_eq ▸ Nat.gcd_pos_of_pos_left b ha
    rcases (hg_eq ▸ Nat.gcd_dvd_left a b) with ⟨a', ha'⟩
    rcases (hg_eq ▸ Nat.gcd_dvd_right a b) with ⟨b', hb'⟩
    have hcop_ab : Nat.gcd a' b' = 1 :=
      coprime_of_mul_gcd hg_pos (by rw [← ha', ← hb', ← hg_eq])
    have hlcm_ab : Nat.lcm a b = g * (a' * b') := by
      rw [ha', hb', lcm_mul_left_eq, coprime_lcm_eq_mul hcop_ab]
    obtain ⟨g1, hg1_eq⟩ : ∃ g1, g1 = Nat.gcd g c := ⟨Nat.gcd g c, rfl⟩
    have hg1_pos : 0 < g1 := hg1_eq ▸ Nat.gcd_pos_of_pos_left c hg_pos
    rcases (hg1_eq ▸ Nat.gcd_dvd_left g c) with ⟨g', hg'⟩
    rcases (hg1_eq ▸ Nat.gcd_dvd_right g c) with ⟨c', hc'⟩
    have hcop_gc : Nat.gcd g' c' = 1 :=
      coprime_of_mul_gcd hg1_pos (by rw [← hg', ← hc', ← hg1_eq])
    have hlhs : Nat.gcd (Nat.lcm a b) c = g1 * (Nat.gcd a' c' * Nat.gcd b' c') := by
      rw [hlcm_ab, hg', hc', Nat.mul_assoc, Nat.gcd_mul_left,
          coprime_gcd_mul_left_cancel hcop_gc, coprime_gcd_mul_distrib hcop_ab]
    have hga : Nat.gcd a c = g1 * Nat.gcd a' c' := by
      rw [ha', hg', hc', Nat.mul_assoc, Nat.gcd_mul_left, coprime_gcd_mul_left_cancel hcop_gc]
    have hgb : Nat.gcd b c = g1 * Nat.gcd b' c' := by
      rw [hb', hg', hc', Nat.mul_assoc, Nat.gcd_mul_left, coprime_gcd_mul_left_cancel hcop_gc]
    have hcop_ac_bc : Nat.gcd (Nat.gcd a' c') (Nat.gcd b' c') = 1 :=
      coprime_of_dvd hcop_ab (Nat.gcd_dvd_left a' c') (Nat.gcd_dvd_left b' c')
    rw [hlhs, hga, hgb, lcm_mul_left_eq, coprime_lcm_eq_mul hcop_ac_bc]

private theorem gcd_add_right_const (a d : Nat) : Nat.gcd a (a + d) = Nat.gcd a d := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left a (a + d))
    rcases Nat.gcd_dvd_left a (a + d) with ⟨k1, hk1⟩
    rcases Nat.gcd_dvd_right a (a + d) with ⟨k2, hk2⟩
    refine ⟨k2 - k1, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left a d) (Nat.dvd_add (Nat.gcd_dvd_left a d) (Nat.gcd_dvd_right a d))

private theorem gcd_mod_const (a d : Nat) : Nat.gcd a d = Nat.gcd (a % d) d := by
  rw [Nat.gcd_comm, Nat.gcd_rec]

private theorem gcd_succ_self (n : Nat) : Nat.gcd (n + 1) (n + 2) = 1 := by
  have h : n + 2 = (n + 1) + 1 := by omega
  rw [h, gcd_add_right_const, Nat.gcd_one_right]

/-! ### Complete Unconditional Closure of k = 1 and k = 2 -/

theorem intervalLCM_one (n : Nat) : intervalLCM n 1 = n + 1 := by
  simp [intervalLCM, Nat.lcm_one_left]

theorem intervalLCM_two (n : Nat) : intervalLCM n 2 = (n + 1) * (n + 2) := by
  change Nat.lcm (intervalLCM n 1) (n + 2) = (n + 1) * (n + 2)
  rw [intervalLCM_one]
  exact coprime_lcm_eq_mul (gcd_succ_self n)

/-- Unconditional closure of Erdős #677 for k = 1. -/
theorem erdos_677_k1 (n m : Nat) (h : m ≥ n + 1) :
    intervalLCM n 1 ≠ intervalLCM m 1 := by
  rw [intervalLCM_one, intervalLCM_one]
  omega

/-- Unconditional closure of Erdős #677 for k = 2. -/
theorem erdos_677_k2 (n m : Nat) (h : m ≥ n + 2) :
    intervalLCM n 2 ≠ intervalLCM m 2 := by
  rw [intervalLCM_two, intervalLCM_two]
  intro heq
  have h1 : n + 1 < m + 1 := by omega
  have h2 : n + 2 < m + 2 := by omega
  have hlt : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  omega

/-! ### Exact LCM-Ratio Theorem and Reduction for k = 3 -/

private theorem gcd_lcm2_add3 (n : Nat) :
    Nat.gcd (intervalLCM n 2) (n + 3) = R3 n := by
  change Nat.gcd (Nat.lcm (intervalLCM n 1) (n + 2)) (n + 3) = R3 n
  rw [intervalLCM_one, gcd_lcm_distrib_right]
  have h1 : Nat.gcd (n + 1) (n + 3) = Nat.gcd ((n + 1) % 2) 2 := by
    have : n + 3 = (n + 1) + 2 := by omega
    rw [this, gcd_add_right_const, gcd_mod_const]
  have h2 : Nat.gcd (n + 2) (n + 3) = 1 := gcd_succ_self (n + 1)
  rw [h1, h2, Nat.lcm_one_right]
  unfold R3
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have : (n + 1) % 2 = 1 := by omega
    rw [h0, this]; decide
  · have : (n + 1) % 2 = 0 := by omega
    rw [h1, this]; decide

/-- Exact k = 3 product-to-LCM identity for all `n : Nat`. -/
theorem prod_eq_R3_mul_lcm3 (n : Nat) :
    intervalProd n 3 = R3 n * intervalLCM n 3 := by
  have hgl := Nat.gcd_mul_lcm (intervalLCM n 2) (n + 3)
  rw [gcd_lcm2_add3 n] at hgl
  change intervalProd n 2 * (n + 3) = R3 n * Nat.lcm (intervalLCM n 2) (n + 3)
  rw [hgl]
  simp [intervalProd, intervalLCM_two]

/-- Any disjoint solution to Erdős #677 at k = 3 must have `n` even, `m` odd,
    and satisfy `P3(m) = 2 * P3(n)`. -/
theorem erdos_677_k3_diophantine_reduction (n m : Nat) (h : m ≥ n + 3)
    (heq : intervalLCM n 3 = intervalLCM m 3) :
    n % 2 = 0 ∧ m % 2 = 1 ∧ intervalProd m 3 = 2 * intervalProd n 3 := by
  have hn := prod_eq_R3_mul_lcm3 n
  have hm := prod_eq_R3_mul_lcm3 m
  have hlt : intervalProd n 3 < intervalProd m 3 := by
    simp only [intervalProd, Nat.one_mul]
    have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    exact Nat.mul_lt_mul_of_lt_of_lt h12 (by omega)
  have hRlt : R3 n < R3 m := by
    rw [hn, hm, heq] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  unfold R3 at hRlt
  have hn0 : n % 2 = 0 := by
    by_cases hne : n % 2 = 0
    · exact hne
    · rw [if_neg hne] at hRlt
      split at hRlt <;> omega
  have hm1 : m % 2 = 1 := by
    by_cases hme : m % 2 = 0
    · rw [if_pos hn0, if_pos hme] at hRlt
      omega
    · omega
  refine ⟨hn0, hm1, ?_⟩
  rw [hm, hn, heq]
  unfold R3
  simp [hn0, hm1]

/-- Unconditional infinite-family closure for k = 3: no disjoint solution exists for any odd `n`. -/
theorem erdos_677_k3_no_solution_odd_n (n m : Nat) (hodd : n % 2 = 1) (h : m ≥ n + 3) :
    intervalLCM n 3 ≠ intervalLCM m 3 := by
  intro heq
  have ⟨hn0, _, _⟩ := erdos_677_k3_diophantine_reduction n m h heq
  omega

/-! ### Exact LCM-Ratio Theorem and Pell Reduction for k = 4 -/

private theorem gcd_lcm3_add4 (n : Nat) :
    R3 n * Nat.gcd (intervalLCM n 3) (n + 4) = R4 n := by
  change R3 n * Nat.gcd (Nat.lcm (Nat.lcm (intervalLCM n 1) (n + 2)) (n + 3)) (n + 4) = R4 n
  rw [intervalLCM_one, gcd_lcm_distrib_right, gcd_lcm_distrib_right]
  have h1 : Nat.gcd (n + 1) (n + 4) = Nat.gcd ((n + 1) % 3) 3 := by
    have : n + 4 = (n + 1) + 3 := by omega
    rw [this, gcd_add_right_const, gcd_mod_const]
  have h2 : Nat.gcd (n + 2) (n + 4) = Nat.gcd ((n + 2) % 2) 2 := by
    have : n + 4 = (n + 2) + 2 := by omega
    rw [this, gcd_add_right_const, gcd_mod_const]
  have h3 : Nat.gcd (n + 3) (n + 4) = 1 := gcd_succ_self (n + 2)
  rw [h1, h2, h3, Nat.lcm_one_right]
  unfold R3 R4
  have hmod2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod2 with h20 | h21 <;> rcases hmod3 with h30 | h31 | h32
  · have a : (n + 1) % 3 = 1 := by omega
    have b : (n + 2) % 2 = 0 := by omega
    rw [h20, h30, a, b]; decide
  · have a : (n + 1) % 3 = 2 := by omega
    have b : (n + 2) % 2 = 0 := by omega
    rw [h20, h31, a, b]; decide
  · have a : (n + 1) % 3 = 0 := by omega
    have b : (n + 2) % 2 = 0 := by omega
    rw [h20, h32, a, b]; decide
  · have a : (n + 1) % 3 = 1 := by omega
    have b : (n + 2) % 2 = 1 := by omega
    rw [h21, h30, a, b]; decide
  · have a : (n + 1) % 3 = 2 := by omega
    have b : (n + 2) % 2 = 1 := by omega
    rw [h21, h31, a, b]; decide
  · have a : (n + 1) % 3 = 0 := by omega
    have b : (n + 2) % 2 = 1 := by omega
    rw [h21, h32, a, b]; decide

/-- Exact k = 4 product-to-LCM identity for all `n : Nat`. -/
theorem prod_eq_R4_mul_lcm4 (n : Nat) :
    intervalProd n 4 = R4 n * intervalLCM n 4 := by
  have h3 := prod_eq_R3_mul_lcm3 n
  have hgl := Nat.gcd_mul_lcm (intervalLCM n 3) (n + 4)
  change intervalProd n 3 * (n + 4) = R4 n * Nat.lcm (intervalLCM n 3) (n + 4)
  rw [h3, Nat.mul_assoc, ← hgl, ← Nat.mul_assoc, gcd_lcm3_add4 n]

/-- Algebraic identity: `(n+1)(n+2)(n+3)(n+4) + 1 = (n^2 + 5n + 5)^2`. -/
theorem prod4_add_one (n : Nat) :
    intervalProd n 4 + 1 = (n * n + 5 * n + 5) * (n * n + 5 * n + 5) := by
  simp only [intervalProd, Nat.one_mul]
  have h1 : (n + 1) * (n + 4) = n * n + 5 * n + 4 := by
    simp [Nat.mul_add, Nat.add_mul]; omega
  have h2 : (n + 2) * (n + 3) = n * n + 5 * n + 6 := by
    simp [Nat.mul_add, Nat.add_mul]; omega
  have h3 : (n + 1) * (n + 2) * (n + 3) * (n + 4) =
      ((n + 1) * (n + 4)) * ((n + 2) * (n + 3)) := by
    ac_rfl
  rw [h3, h1, h2]
  have hquad : ∀ u : Nat, u * (u + 2) + 1 = (u + 1) * (u + 1) := by
    intro u; simp [Nat.mul_add, Nat.add_mul]; omega
  have h4 : n * n + 5 * n + 6 = (n * n + 5 * n + 4) + 2 := by omega
  have h5 : n * n + 5 * n + 5 = (n * n + 5 * n + 4) + 1 := by omega
  rw [h4, h5]
  exact hquad (n * n + 5 * n + 4)

/-- Any disjoint solution to Erdős #677 at k = 4 must satisfy `n % 3 ≠ 2`, `m % 3 = 2`,
    and the Pell equation `(m^2 + 5m + 5)^2 + 2 = 3 * (n^2 + 5n + 5)^2`. -/
theorem erdos_677_k4_pell_reduction (n m : Nat) (h : m ≥ n + 4)
    (heq : intervalLCM n 4 = intervalLCM m 4) :
    n % 3 ≠ 2 ∧ m % 3 = 2 ∧
    (m * m + 5 * m + 5) * (m * m + 5 * m + 5) + 2 =
      3 * ((n * n + 5 * n + 5) * (n * n + 5 * n + 5)) := by
  have hn := prod_eq_R4_mul_lcm4 n
  have hm := prod_eq_R4_mul_lcm4 m
  have hlt : intervalProd n 4 < intervalProd m 4 := by
    simp only [intervalProd, Nat.one_mul]
    have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have h123 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
      Nat.mul_lt_mul_of_lt_of_lt h12 (by omega)
    exact Nat.mul_lt_mul_of_lt_of_lt h123 (by omega)
  have hRlt : R4 n < R4 m := by
    rw [hn, hm, heq] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  unfold R4 at hRlt
  have hn_ne : n % 3 ≠ 2 := by
    intro h2
    rw [if_pos h2] at hRlt
    split at hRlt <;> omega
  have hm_eq : m % 3 = 2 := by
    by_cases hme : m % 3 = 2
    · exact hme
    · rw [if_neg hn_ne, if_neg hme] at hRlt
      omega
  have hprod : intervalProd m 4 = 3 * intervalProd n 4 := by
    rw [hm, hn, heq]
    unfold R4
    rw [if_pos hm_eq, if_neg hn_ne]
    omega
  have hpn := prod4_add_one n
  have hpm := prod4_add_one m
  refine ⟨hn_ne, hm_eq, ?_⟩
  omega

/-- Unconditional infinite-family closure for k = 4: no disjoint solution exists for `n ≡ 2 (mod 3)`. -/
theorem erdos_677_k4_no_solution_mod3_2 (n m : Nat) (hmod : n % 3 = 2) (h : m ≥ n + 4) :
    intervalLCM n 4 ≠ intervalLCM m 4 := by
  intro heq
  have ⟨hne, _, _⟩ := erdos_677_k4_pell_reduction n m h heq
  exact hne hmod

/-! ### Exact LCM-Ratio Classification and Infinite-Family Closure for k = 5 -/

private theorem gcd_lcm4_add5 (n : Nat) :
    R4 n * Nat.gcd (intervalLCM n 4) (n + 5) = R5 n := by
  change R4 n *
    Nat.gcd (Nat.lcm (Nat.lcm (Nat.lcm (intervalLCM n 1) (n + 2)) (n + 3)) (n + 4)) (n + 5) =
    R5 n
  rw [intervalLCM_one, gcd_lcm_distrib_right, gcd_lcm_distrib_right, gcd_lcm_distrib_right]
  have h1 : Nat.gcd (n + 1) (n + 5) = Nat.gcd ((n + 1) % 4) 4 := by
    have : n + 5 = (n + 1) + 4 := by omega
    rw [this, gcd_add_right_const, gcd_mod_const]
  have h2 : Nat.gcd (n + 2) (n + 5) = Nat.gcd ((n + 2) % 3) 3 := by
    have : n + 5 = (n + 2) + 3 := by omega
    rw [this, gcd_add_right_const, gcd_mod_const]
  have h3 : Nat.gcd (n + 3) (n + 5) = Nat.gcd ((n + 3) % 2) 2 := by
    have : n + 5 = (n + 3) + 2 := by omega
    rw [this, gcd_add_right_const, gcd_mod_const]
  have h4 : Nat.gcd (n + 4) (n + 5) = 1 := gcd_succ_self (n + 3)
  rw [h1, h2, h3, h4, Nat.lcm_one_right]
  unfold R4 R5
  have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod4 with h40 | h41 | h42 | h43 <;> rcases hmod3 with h30 | h31 | h32
  · have h20 : n % 2 = 0 := by omega
    have a : (n + 1) % 4 = 1 := by omega
    have b : (n + 2) % 3 = 2 := by omega
    have c : (n + 3) % 2 = 1 := by omega
    rw [h40, h20, h30, a, b, c]; decide
  · have h20 : n % 2 = 0 := by omega
    have a : (n + 1) % 4 = 1 := by omega
    have b : (n + 2) % 3 = 0 := by omega
    have c : (n + 3) % 2 = 1 := by omega
    rw [h40, h20, h31, a, b, c]; decide
  · have h20 : n % 2 = 0 := by omega
    have a : (n + 1) % 4 = 1 := by omega
    have b : (n + 2) % 3 = 1 := by omega
    have c : (n + 3) % 2 = 1 := by omega
    rw [h40, h20, h32, a, b, c]; decide
  · have h21 : n % 2 = 1 := by omega
    have a : (n + 1) % 4 = 2 := by omega
    have b : (n + 2) % 3 = 2 := by omega
    have c : (n + 3) % 2 = 0 := by omega
    rw [h41, h21, h30, a, b, c]; decide
  · have h21 : n % 2 = 1 := by omega
    have a : (n + 1) % 4 = 2 := by omega
    have b : (n + 2) % 3 = 0 := by omega
    have c : (n + 3) % 2 = 0 := by omega
    rw [h41, h21, h31, a, b, c]; decide
  · have h21 : n % 2 = 1 := by omega
    have a : (n + 1) % 4 = 2 := by omega
    have b : (n + 2) % 3 = 1 := by omega
    have c : (n + 3) % 2 = 0 := by omega
    rw [h41, h21, h32, a, b, c]; decide
  · have h20 : n % 2 = 0 := by omega
    have a : (n + 1) % 4 = 3 := by omega
    have b : (n + 2) % 3 = 2 := by omega
    have c : (n + 3) % 2 = 1 := by omega
    rw [h42, h20, h30, a, b, c]; decide
  · have h20 : n % 2 = 0 := by omega
    have a : (n + 1) % 4 = 3 := by omega
    have b : (n + 2) % 3 = 0 := by omega
    have c : (n + 3) % 2 = 1 := by omega
    rw [h42, h20, h31, a, b, c]; decide
  · have h20 : n % 2 = 0 := by omega
    have a : (n + 1) % 4 = 3 := by omega
    have b : (n + 2) % 3 = 1 := by omega
    have c : (n + 3) % 2 = 1 := by omega
    rw [h42, h20, h32, a, b, c]; decide
  · have h21 : n % 2 = 1 := by omega
    have a : (n + 1) % 4 = 0 := by omega
    have b : (n + 2) % 3 = 2 := by omega
    have c : (n + 3) % 2 = 0 := by omega
    rw [h43, h21, h30, a, b, c]; decide
  · have h21 : n % 2 = 1 := by omega
    have a : (n + 1) % 4 = 0 := by omega
    have b : (n + 2) % 3 = 0 := by omega
    have c : (n + 3) % 2 = 0 := by omega
    rw [h43, h21, h31, a, b, c]; decide
  · have h21 : n % 2 = 1 := by omega
    have a : (n + 1) % 4 = 0 := by omega
    have b : (n + 2) % 3 = 1 := by omega
    have c : (n + 3) % 2 = 0 := by omega
    rw [h43, h21, h32, a, b, c]; decide

/-- Exact k = 5 product-to-LCM identity for all `n : Nat`. -/
theorem prod_eq_R5_mul_lcm5 (n : Nat) :
    intervalProd n 5 = R5 n * intervalLCM n 5 := by
  have h4 := prod_eq_R4_mul_lcm4 n
  have hgl := Nat.gcd_mul_lcm (intervalLCM n 4) (n + 5)
  change intervalProd n 4 * (n + 5) = R5 n * Nat.lcm (intervalLCM n 4) (n + 5)
  rw [h4, Nat.mul_assoc, ← hgl, ← Nat.mul_assoc, gcd_lcm4_add5 n]

theorem R5_bounds (n : Nat) : 2 ≤ R5 n ∧ R5 n ≤ 24 := by
  unfold R5
  by_cases h2 : n % 2 = 0 <;> by_cases h4 : n % 4 = 1 <;> by_cases h3 : n % 3 = 0 <;> simp [h2, h4, h3]

/-- Any disjoint solution to Erdős #677 at k = 5 satisfies `R5(n) < R5(m)`,
    `R5(m) * P5(n) = R5(n) * P5(m)`, and the exact search-window envelope
    `P5(m) ≤ 12 * P5(n)`. -/
theorem erdos_677_k5_diophantine_reduction (n m : Nat) (h : m ≥ n + 5)
    (heq : intervalLCM n 5 = intervalLCM m 5) :
    R5 n < R5 m ∧
    R5 m * intervalProd n 5 = R5 n * intervalProd m 5 ∧
    intervalProd m 5 ≤ 12 * intervalProd n 5 := by
  have hn := prod_eq_R5_mul_lcm5 n
  have hm := prod_eq_R5_mul_lcm5 m
  have hlt : intervalProd n 5 < intervalProd m 5 := by
    simp only [intervalProd, Nat.one_mul]
    have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have h123 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
      Nat.mul_lt_mul_of_lt_of_lt h12 (by omega)
    have h1234 : (n + 1) * (n + 2) * (n + 3) * (n + 4) <
        (m + 1) * (m + 2) * (m + 3) * (m + 4) :=
      Nat.mul_lt_mul_of_lt_of_lt h123 (by omega)
    exact Nat.mul_lt_mul_of_lt_of_lt h1234 (by omega)
  have hRlt : R5 n < R5 m := by
    rw [hn, hm, heq] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hcross : R5 m * intervalProd n 5 = R5 n * intervalProd m 5 := by
    rw [hn, hm, heq]
    ac_rfl
  have ⟨hn_lo, _⟩ := R5_bounds n
  have ⟨_, hm_hi⟩ := R5_bounds m
  have henv : intervalProd m 5 ≤ 12 * intervalProd n 5 := by
    have h1 : 2 * intervalProd m 5 ≤ R5 n * intervalProd m 5 :=
      Nat.mul_le_mul_right (intervalProd m 5) hn_lo
    have h2 : R5 m * intervalProd n 5 ≤ 24 * intervalProd n 5 :=
      Nat.mul_le_mul_right (intervalProd n 5) hm_hi
    omega
  exact ⟨hRlt, hcross, henv⟩

/-- Unconditional infinite-family closure for k = 5:
    no disjoint equal-LCM interval exists for any `n ≡ 7 (mod 12)` or `n ≡ 11 (mod 12)`
    (closing 1/6 of all natural numbers unconditionally). -/
theorem erdos_677_k5_no_solution_mod12_7_11 (n m : Nat)
    (hmod : n % 12 = 7 ∨ n % 12 = 11) (h : m ≥ n + 5) :
    intervalLCM n 5 ≠ intervalLCM m 5 := by
  intro heq
  have ⟨hRlt, _, _⟩ := erdos_677_k5_diophantine_reduction n m h heq
  have ⟨_, hm_hi⟩ := R5_bounds m
  have hn24 : R5 n = 24 := by
    unfold R5
    rcases hmod with h7 | h11
    · have a : n % 2 = 1 := by omega
      have b : n % 4 = 3 := by omega
      have c : n % 3 = 1 := by omega
      rw [a, b, c]; decide
    · have a : n % 2 = 1 := by omega
      have b : n % 4 = 3 := by omega
      have c : n % 3 = 2 := by omega
      rw [a, b, c]; decide
  omega

end Erdos677

#print axioms Erdos677.erdos_677_k1
#print axioms Erdos677.erdos_677_k2
#print axioms Erdos677.prod_eq_R3_mul_lcm3
#print axioms Erdos677.erdos_677_k3_diophantine_reduction
#print axioms Erdos677.erdos_677_k3_no_solution_odd_n
#print axioms Erdos677.prod_eq_R4_mul_lcm4
#print axioms Erdos677.erdos_677_k4_pell_reduction
#print axioms Erdos677.erdos_677_k4_no_solution_mod3_2
#print axioms Erdos677.prod_eq_R5_mul_lcm5
#print axioms Erdos677.erdos_677_k5_diophantine_reduction
#print axioms Erdos677.erdos_677_k5_no_solution_mod12_7_11
