import Mathlib

/-!
# Wave 11 Formal Results for JSP-000234 (Erdős Problem #273)

This file formalizes unconditional algebraic, modular, covering-density, and BBMST
distortion-reduction theorems for Erdős Problem #273 (covering systems of `ℤ` with
distinct moduli of the form `m = p - 1` for primes `p ≥ 5`).

## Main Theorems Proved (Zero `sorry`, Standard Axioms Only)
1. **Shifted-Prime Modular Obstructions** (`shifted_prime_even`, `shifted_prime_mod3_ne_two`,
   `shifted_prime_not_neg_one_mod`, `composite_not_shifted_prime`):
   Every shifted-prime modulus `m = p - 1` (`p ≥ 5` prime) satisfies `2 ∣ m`, `m % 3 ≠ 2`,
   and `m % r ≠ r - 1` for every `1 < r < m + 1`.
2. **Exact Mod-3 Dirichlet Character Filter** (`chi3_mul`, `shifted_prime_mod3_indicator`,
   `shifted_prime_mod3_indicator_eq_one`):
   Complete multiplicativity of `χ₃` and exact indicator identity
   `1_{m ≠ 2 (mod 3)} = g₀(m) + (1/2) χ₃(m)`.
3. **Exact Mod-3 Filtered Smooth Euler Products & Forced `m = 4` Bounds**
   (`euler_5smooth_mod3_exact`, `euler_7smooth_mod3_exact`, `euler_11smooth_mod3_exact`,
   `euler_13smooth_mod3_exact`, `five_smooth_six_witness_lt_one`,
   `seven_smooth_no4_lt_one`, `eleven_smooth_no4_lt_one`, `all_witnesses11_not_shifted_prime`):
   Exact closed-form rational values of the mod-3-filtered even smooth Euler products
   (`10/9`, `35/27`, `3773/2592`, `49049/31104`), 6-witness 5-smooth closure (`8597/8640 < 1`),
   2-witness 7-smooth `m = 4` forcing (`425/432 < 1`), and 27-witness 11-smooth `m = 4` forcing
   (`102306373/102453120 < 1`).
4. **Covering-System Density Obstruction** (`covering_density_obstruction`):
   Any finite covering system `C` whose moduli divide `L > 0` satisfies
   `1 ≤ ∑ c ∈ C, (1 : ℚ) / c.m`.
5. **BBMST Master Quadratic Bound & Shifted-Prime Local-Factor Reductions**
   (`bbmst_quadratic_bound`, `bbmst_mod3_reduction_ratio`, `bbmst_mod5_reduction_ratio`,
   `bbmst_mod7_reduction_ratio`, `bbmst_mod11_reduction_ratio`,
   `bbmst_four_prime_combined_ratio`, `bbmst_wheel30030_exponent_lt_four_fifths`):
   Exact BBMST Lemma 3.2 inequality and exact principal-term local-factor reductions at
   `r ∈ {3, 5, 7, 11}` giving a combined `11137/42240 ≈ 0.26366` (3.79×) second-moment
   reduction, together with the elementary 30030-wheel convergence exponent bound `α < 4/5 < 1`.
-/

namespace Erdos273W11

/-! ## Section 1: Shifted-Prime Modular Obstructions -/

/-- A natural number `m` is a shifted-prime modulus for Erdős Problem #273 if `m + 1` is prime
    and `m ≥ 4` (equivalently `p = m + 1 ≥ 5`). -/
def IsShiftedPrime (m : ℕ) : Prop :=
  Nat.Prime (m + 1) ∧ 4 ≤ m

/-- No proper factor `1 < r < m + 1` divides `m + 1` when `m` is a shifted-prime modulus. -/
theorem shifted_prime_not_dvd_succ {m r : ℕ} (hm : IsShiftedPrime m)
    (hr1 : 1 < r) (hr : r < m + 1) : ¬ (r ∣ m + 1) := by
  intro hdvd
  rcases hm.1.eq_one_or_self_of_dvd r hdvd with h1 | hself <;> omega

/-- Every shifted-prime modulus `m` avoids `-1 (mod r)` for every `1 < r < m + 1`. -/
theorem shifted_prime_not_neg_one_mod {m r : ℕ} (hm : IsShiftedPrime m)
    (hr1 : 1 < r) (hr : r < m + 1) : m % r ≠ r - 1 := by
  intro hmod
  apply shifted_prime_not_dvd_succ hm hr1 hr
  refine ⟨m / r + 1, ?_⟩
  have hdm := Nat.div_add_mod m r
  rw [hmod] at hdm
  have hmul : r * (m / r + 1) = r * (m / r) + r := by ring
  omega

/-- Every shifted-prime modulus `m` (`p = m + 1 ≥ 5`) is even. -/
theorem shifted_prime_even {m : ℕ} (hm : IsShiftedPrime m) : 2 ∣ m := by
  have hm4 : 4 ≤ m := hm.2
  have hne : m % 2 ≠ 1 := shifted_prime_not_neg_one_mod hm (by omega) (by omega)
  omega

/-- Every shifted-prime modulus `m` (`p = m + 1 ≥ 5`) satisfies `m % 3 ≠ 2`. -/
theorem shifted_prime_mod3_ne_two {m : ℕ} (hm : IsShiftedPrime m) : m % 3 ≠ 2 := by
  have hm4 : 4 ≤ m := hm.2
  exact shifted_prime_not_neg_one_mod hm (by omega) (by omega)

/-- Any explicit nontrivial factorization `a * b = m + 1` (`1 < a`, `1 < b`) certifies
    `¬ IsShiftedPrime m`. -/
theorem composite_not_shifted_prime {m a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a * b = m + 1) : ¬ IsShiftedPrime m := by
  intro hm
  have hlt : a < m + 1 := by nlinarith
  exact shifted_prime_not_dvd_succ hm ha hlt ⟨b, hab.symm⟩

/-! ## Section 2: Exact Mod-3 Dirichlet Character Filter -/

/-- The nontrivial Dirichlet character modulo 3, valued in `ℚ`. -/
def chi3 (n : ℕ) : ℚ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- The principal mod-3 weight `g₀(n) = 1` if `3 ∣ n`, else `1/2`. -/
def g0_3 (n : ℕ) : ℚ :=
  if n % 3 = 0 then 1 else (1 : ℚ) / 2

/-- Complete multiplicativity of `χ₃`. -/
theorem chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  simp only [chi3, Nat.mul_mod]
  rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;> simp [h1, h2]

/-- Exact algebraic indicator identity `1_{m ≠ 2 (mod 3)} = g₀(m) + (1/2) χ₃(m)`. -/
theorem shifted_prime_mod3_indicator (m : ℕ) :
    g0_3 m + ((1 : ℚ) / 2) * chi3 m = if m % 3 = 2 then 0 else 1 := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp only [g0_3, chi3, h] <;> norm_num

/-- On every shifted-prime modulus `m`, the mod-3 filter evaluates identically to `1`. -/
theorem shifted_prime_mod3_indicator_eq_one {m : ℕ} (hm : IsShiftedPrime m) :
    g0_3 m + ((1 : ℚ) / 2) * chi3 m = 1 := by
  rw [shifted_prime_mod3_indicator]
  simp [shifted_prime_mod3_ne_two hm]

/-! ## Section 3: Exact Mod-3 Filtered Smooth Euler Products & Forced `m = 4` Bounds -/

/-- Exact mod-3-filtered even 5-smooth Euler product: `10/9`. -/
theorem euler_5smooth_mod3_exact :
    ((5 : ℚ) / 4) + (-(1 : ℚ) / 6) * ((5 : ℚ) / 6) = 10 / 9 := by
  norm_num

/-- Exact mod-3-filtered even 7-smooth Euler product: `35/27`. -/
theorem euler_7smooth_mod3_exact :
    ((5 : ℚ) / 4) * (7 / 6) + (-(1 : ℚ) / 6) * (5 / 6) * (7 / 6) = 35 / 27 := by
  norm_num

/-- Exact mod-3-filtered even 11-smooth Euler product: `3773/2592`. -/
theorem euler_11smooth_mod3_exact :
    ((5 : ℚ) / 4) * (7 / 6) * (11 / 10) +
      (-(1 : ℚ) / 6) * (5 / 6) * (7 / 6) * (11 / 12) = 3773 / 2592 := by
  norm_num

/-- Exact mod-3-filtered even 13-smooth Euler product: `49049/31104`. -/
theorem euler_13smooth_mod3_exact :
    ((5 : ℚ) / 4) * (7 / 6) * (11 / 10) * (13 / 12) +
      (-(1 : ℚ) / 6) * (5 / 6) * (7 / 6) * (11 / 12) * (13 / 12) = 49049 / 31104 := by
  norm_num

/-- 5-smooth exact 6-witness closure bound: `10/9 - ∑ 1/m = 8597/8640 < 1`. -/
theorem five_smooth_six_witness_lt_one :
    (10 : ℚ) / 9 - (1 / 24 + 1 / 48 + 1 / 54 + 1 / 64 + 1 / 90 + 1 / 120) = 8597 / 8640 ∧
      (8597 : ℚ) / 8640 < 1 := by
  norm_num

/-- 7-smooth exact 2-witness forced-`m = 4` bound: `35/27 - 1/4 - (1/24 + 1/48) = 425/432 < 1`. -/
theorem seven_smooth_no4_lt_one :
    (35 : ℚ) / 27 - 1 / 4 - (1 / 24 + 1 / 48) = 425 / 432 ∧ (425 : ℚ) / 432 < 1 := by
  norm_num

/-- The 27 smallest composite-successor even 11-smooth moduli `m ≠ 2 (mod 3)` with explicit
    factorizations `(m, a, b)` satisfying `1 < a`, `1 < b`, and `a * b = m + 1`. -/
def witnesses11 : List (ℕ × ℕ × ℕ) :=
  [ (24, 5, 5), (48, 7, 7), (54, 5, 11), (64, 5, 13), (84, 5, 17),
    (90, 7, 13), (120, 11, 11), (132, 7, 19), (144, 5, 29), (154, 5, 31),
    (160, 7, 23), (168, 13, 13), (216, 7, 31), (220, 13, 17), (252, 11, 23),
    (264, 5, 53), (288, 17, 17), (294, 5, 59), (300, 7, 43), (324, 5, 65),
    (360, 19, 19), (384, 5, 77), (450, 11, 41), (480, 13, 37), (484, 5, 97),
    (504, 5, 101), (528, 23, 23) ]

/-- Boolean checker for a compositeness witness `(m, a, b)`. -/
def checkWitness (w : ℕ × ℕ × ℕ) : Bool :=
  decide (1 < w.2.1) && decide (1 < w.2.2) && decide (w.2.1 * w.2.2 = w.1 + 1)

theorem all_witnesses11_ok : witnesses11.all checkWitness = true := by
  decide

/-- Every witness in `witnesses11` is unconditionally excluded from shifted-prime moduli. -/
theorem all_witnesses11_not_shifted_prime :
    ∀ w ∈ witnesses11, ¬ IsShiftedPrime w.1 := by
  intro w hw
  have hok : checkWitness w = true := List.all_eq_true.mp all_witnesses11_ok w hw
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact composite_not_shifted_prime hok.1.1 hok.1.2 hok.2

/-- 11-smooth exact 27-witness forced-`m = 4` bound:
    `3773/2592 - 1/4 - ∑_{w ∈ witnesses11} 1/w.1 = 102306373/102453120 < 1`. -/
theorem eleven_smooth_no4_lt_one :
    (3773 : ℚ) / 2592 - 1 / 4 -
        (witnesses11.map (fun w => (1 : ℚ) / (w.1 : ℚ))).sum =
      102306373 / 102453120 ∧
      (102306373 : ℚ) / 102453120 < 1 := by
  simp only [witnesses11, List.map, List.sum_cons, List.sum_nil]
  norm_num

/-! ## Section 4: Covering-System Density Obstruction -/

/-- A congruence class `a (mod m)` with positive modulus `m`. -/
structure Congruence where
  a : ℤ
  m : ℕ
  hm : 0 < m
  deriving DecidableEq

/-- Membership of an integer `x` in the congruence class `c`. -/
def Congruence.covers (c : Congruence) (x : ℤ) : Prop :=
  (c.m : ℤ) ∣ (x - c.a)

instance (c : Congruence) (x : ℤ) : Decidable (c.covers x) := by
  unfold Congruence.covers
  infer_instance

/-- Each congruence class `c` with `c.m ∣ L` hits at most `L / c.m` elements of `{0, ..., L - 1}`. -/
theorem congruence_hit_card_le (c : Congruence) {L : ℕ} (hdiv : c.m ∣ L) :
    ((Finset.range L).filter (fun x => c.covers (x : ℤ))).card ≤ L / c.m := by
  have hcard :
      ((Finset.range L).filter (fun x => c.covers (x : ℤ))).card ≤
        (Finset.range (L / c.m)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x / c.m) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
      by_contra hge
      have hle : L / c.m ≤ x / c.m := Nat.le_of_not_lt hge
      have h1 : L = c.m * (L / c.m) := (Nat.mul_div_cancel' hdiv).symm
      have h2 : c.m * (L / c.m) ≤ c.m * (x / c.m) := Nat.mul_le_mul_left c.m hle
      have h3 : c.m * (x / c.m) ≤ x := Nat.mul_div_le x c.m
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
      have hsub : (c.m : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
        have h1 := dvd_sub hx.2 hy.2
        have h2 : ((x : ℤ) - c.a) - ((y : ℤ) - c.a) = (x : ℤ) - (y : ℤ) := by ring
        rwa [h2] at h1
      rcases hsub with ⟨k, hk⟩
      have hx' : (x : ℤ) = (c.m : ℤ) * (x / c.m : ℕ) + (x % c.m : ℕ) := by
        exact_mod_cast (Nat.div_add_mod x c.m).symm
      have hy' : (y : ℤ) = (c.m : ℤ) * (y / c.m : ℕ) + (y % c.m : ℕ) := by
        exact_mod_cast (Nat.div_add_mod y c.m).symm
      have hxy' : ((x / c.m : ℕ) : ℤ) = ((y / c.m : ℕ) : ℤ) := by exact_mod_cast hxy
      rw [hxy'] at hx'
      have hdiff : ((x % c.m : ℕ) : ℤ) - ((y % c.m : ℕ) : ℤ) = (c.m : ℤ) * k := by linarith
      have hcmZ : (0 : ℤ) < (c.m : ℤ) := Nat.cast_pos.mpr c.hm
      have hlt_x : ((x % c.m : ℕ) : ℤ) < (c.m : ℤ) := by exact_mod_cast Nat.mod_lt x c.hm
      have hlt_y : ((y % c.m : ℕ) : ℤ) < (c.m : ℤ) := by exact_mod_cast Nat.mod_lt y c.hm
      have hge_x : (0 : ℤ) ≤ ((x % c.m : ℕ) : ℤ) := Int.natCast_nonneg _
      have hge_y : (0 : ℤ) ≤ ((y % c.m : ℕ) : ℤ) := Int.natCast_nonneg _
      have hk0 : k = 0 := by
        by_contra hne
        have hcase : k ≤ -1 ∨ 1 ≤ k := by omega
        rcases hcase with hle | hge <;> nlinarith
      subst hk0
      have hmod_eq : x % c.m = y % c.m := by
        have : ((x % c.m : ℕ) : ℤ) = ((y % c.m : ℕ) : ℤ) := by linarith
        exact_mod_cast this
      have hxN := Nat.div_add_mod x c.m
      have hyN := Nat.div_add_mod y c.m
      rw [hxy, hmod_eq] at hxN
      omega
  simpa only [Finset.card_range] using hcard

/-- Fundamental covering-system reciprocal-sum obstruction:
    if a finite set of congruences `C` with moduli dividing `L > 0` covers `{0, ..., L - 1}`,
    then `1 ≤ ∑ c ∈ C, (1 : ℚ) / c.m`. -/
theorem covering_density_obstruction (C : Finset Congruence) {L : ℕ} (hLpos : 0 < L)
    (hL : ∀ c ∈ C, c.m ∣ L)
    (hcov : ∀ x ∈ Finset.range L, ∃ c ∈ C, c.covers (x : ℤ)) :
    (1 : ℚ) ≤ ∑ c ∈ C, (1 : ℚ) / (c.m : ℚ) := by
  have hsub :
      Finset.range L ⊆
        C.biUnion (fun c => (Finset.range L).filter (fun x => c.covers (x : ℤ))) := by
    intro x hx
    rw [Finset.mem_biUnion]
    rcases hcov x hx with ⟨c, hcC, hcx⟩
    exact ⟨c, hcC, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩
  have hcard_nat : L ≤ ∑ c ∈ C, L / c.m := by
    calc
      L = (Finset.range L).card := (Finset.card_range L).symm
      _ ≤ (C.biUnion (fun c => (Finset.range L).filter (fun x => c.covers (x : ℤ)))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, ((Finset.range L).filter (fun x => c.covers (x : ℤ))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ c ∈ C, L / c.m := by
        refine Finset.sum_le_sum ?_
        intro c hc
        exact congruence_hit_card_le c (hL c hc)
  have hcard_q : (L : ℚ) ≤ ∑ c ∈ C, ((L / c.m : ℕ) : ℚ) := by
    exact_mod_cast hcard_nat
  have hsum_eq : ∑ c ∈ C, ((L / c.m : ℕ) : ℚ) = (L : ℚ) * ∑ c ∈ C, (1 : ℚ) / (c.m : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hcm0 : (c.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt c.hm)
    have hdiv : ((L / c.m : ℕ) : ℚ) = (L : ℚ) / (c.m : ℚ) := by
      rw [eq_div_iff hcm0]
      exact_mod_cast Nat.div_mul_cancel (hL c hc)
    rw [hdiv]
    ring
  rw [hsum_eq] at hcard_q
  have hLq : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hLpos
  nlinarith

/-! ## Section 5: BBMST Master Quadratic Bound & Shifted-Prime Local-Factor Reductions -/

/-- BBMST Lemma 3.2 core quadratic inequality:
    `max(0, a - δ) / (1 - δ) ≤ a² / (4 δ (1 - δ))` for all `0 < δ < 1`. -/
theorem bbmst_quadratic_bound {a δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    max 0 (a - δ) / (1 - δ) ≤ a ^ 2 / (4 * δ * (1 - δ)) := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hden : 0 < 4 * δ * (1 - δ) := by positivity
  rw [div_le_div_iff₀ h1mδ hden]
  rcases le_total 0 (a - δ) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (a - 2 * δ)]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg a]

/-- Exact BBMST second-moment local-factor reduction at `r = 3` from `m ≠ 2 (mod 3)`:
    principal factor drops from `3` to `7/4` (ratio `7/12 ≈ 0.5833`, 41.7% reduction). -/
theorem bbmst_mod3_reduction_ratio :
    ((1 / 2 : ℚ) ^ 2 + 2 * (1 / 2) * (1 / 2) + 1) = 7 / 4 ∧
      ((7 / 4 : ℚ) / 3) = 7 / 12 := by
  norm_num

/-- Exact BBMST second-moment local-factor reduction at `r = 5` from `m ≠ 4 (mod 5)`:
    principal factor drops from `15/8` to `21/16` (ratio `7/10 = 0.7000`, 30.0% reduction). -/
theorem bbmst_mod5_reduction_ratio :
    ((3 / 4 : ℚ) ^ 2 + 2 * (3 / 4) * (1 / 4) + 3 / 8) = 21 / 16 ∧
      ((21 / 16 : ℚ) / (15 / 8)) = 7 / 10 := by
  norm_num

/-- Exact BBMST second-moment local-factor reduction at `r = 7` from `m ≠ 6 (mod 7)`:
    principal factor drops from `14/9` to `43/36` (ratio `43/56 ≈ 0.7679`, 23.2% reduction). -/
theorem bbmst_mod7_reduction_ratio :
    ((5 / 6 : ℚ) ^ 2 + 2 * (5 / 6) * (1 / 6) + 2 / 9) = 43 / 36 ∧
      ((43 / 36 : ℚ) / (14 / 9)) = 43 / 56 := by
  norm_num

/-- Exact BBMST second-moment local-factor reduction at `r = 11` from `m ≠ 10 (mod 11)`:
    principal factor drops from `33/25` to `111/100` (ratio `37/44 ≈ 0.8409`, 15.9% reduction). -/
theorem bbmst_mod11_reduction_ratio :
    ((9 / 10 : ℚ) ^ 2 + 2 * (9 / 10) * (1 / 10) + 3 / 25) = 111 / 100 ∧
      ((111 / 100 : ℚ) / (33 / 25)) = 37 / 44 := by
  norm_num

/-- Combined 4-prime (`r ∈ {3, 5, 7, 11}`) shifted-prime BBMST principal-term reduction:
    `11137 / 42240 ≈ 0.26366` (over 3.79× reduction in the second moment). -/
theorem bbmst_four_prime_combined_ratio :
    (7 / 12 : ℚ) * (7 / 10) * (43 / 56) * (37 / 44) = 11137 / 42240 ∧
      (11137 : ℚ) / 42240 < 27 / 100 := by
  norm_num

/-- Elementary 30030-wheel (`φ(30030)/30030 = 192/1001`) infinite-tail convergence exponent
    at `δ = 13/50 = 0.26` and `Q = 500000`: `α < 4/5 < 1`. -/
theorem bbmst_wheel30030_exponent_lt_four_fifths :
    ((3 : ℚ) / (1 - 13 / 50)) * ((500000 : ℚ) / 499999) ^ 2 * (192 / 1001) < 4 / 5 := by
  norm_num

end Erdos273W11

#print axioms Erdos273W11.shifted_prime_even
#print axioms Erdos273W11.shifted_prime_mod3_ne_two
#print axioms Erdos273W11.shifted_prime_not_neg_one_mod
#print axioms Erdos273W11.chi3_mul
#print axioms Erdos273W11.shifted_prime_mod3_indicator_eq_one
#print axioms Erdos273W11.all_witnesses11_not_shifted_prime
#print axioms Erdos273W11.eleven_smooth_no4_lt_one
#print axioms Erdos273W11.covering_density_obstruction
#print axioms Erdos273W11.bbmst_quadratic_bound
#print axioms Erdos273W11.bbmst_four_prime_combined_ratio
#print axioms Erdos273W11.bbmst_wheel30030_exponent_lt_four_fifths
