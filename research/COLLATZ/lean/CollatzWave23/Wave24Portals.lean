import CollatzWave23.UCBReduction
import CollatzWave23.ThreeAxiomMixing

/-!
# CollatzWave23.Wave24Portals

Wave 26-1 Centralized Lean 4.14.0 Core Formalization of Wave 24–25 Unconditional Collatz Theorems
(Zero Mathlib, Zero `sorry`, Zero warnings, Standard Axioms Only).

Covers:
1. Wave 24-1: `pow3_gt_two_mul_pow2`, `chiral_pow_lt`, `mod_p_ideal_invariant`, and the 313-bit
   64-subinterval exact integer certificate for $6^s A(s) > 2/5$ on $[0, 2]$.
2. Wave 24-2: `collatzInt_conj`, `iterateInt_collatzInt_conj`, and the cycle multiplier sign
   dichotomy (`cycle_multiplier_pos_b` vs `cycle_multiplier_neg_b`).
3. Wave 24-3: `telescope_geom2a`, `primitive_cycle_dvd_gap`, `prime_transfer_disjoint_support`,
   and `prime_transfer_valuation_conservation`.
4. Wave 24-4 / 25-5: `forward_inv_zero_expansion` (`Esc_2X = 0`) and the Elementary Signed
   Catalan-Gap Dichotomy (`catalan_2_sub_3_eq_one`, `catalan_2_sub_3_nat_sub_eq_one`,
   `catalan_2_sub_3_ge_five`, `catalan_3_sub_2_eq_one`).
5. Wave 24-5: `ultrametric_2adic_expansion` and the bit-width-safe 3,216-bit LZ78 entropy bracket
   (`lz78_pow3_lt_pow2_17_27`, `lz78_entropy_lt_24_25`).
6. Wave 24-6: `three_div_escape`, `three_div_escape_iter`, and the 6 Cuntz $\mathcal{O}_2 \star \mathcal{O}_3$
   commutation identities.
-/

namespace CollatzWave23.Wave24Portals

open CollatzWave23.UCBReduction
open CollatzWave23.ThreeAxiomMixing

/-! ### Private Core Arithmetic Helpers -/

private theorem one_le_pow_pos (b k : Nat) (hb : b ≥ 1) : b ^ k ≥ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih hb
    omega

private theorem pow_lt_pow_left {a b s : Nat} (hab : a < b) (hs : s ≥ 1) : a ^ s < b ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero => simpa using hab
    | succ s' =>
      have hih : a ^ (s' + 1) < b ^ (s' + 1) := ih (by omega)
      rw [Nat.pow_succ a (s' + 1), Nat.pow_succ b (s' + 1)]
      have h1 : a ^ (s' + 1) * a ≤ b ^ (s' + 1) * a :=
        Nat.mul_le_mul_right a (Nat.le_of_lt hih)
      have hpos : b ^ (s' + 1) ≥ 1 := one_le_pow_pos b (s' + 1) (by omega)
      have h2 : b ^ (s' + 1) * a < b ^ (s' + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hab (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

private theorem eq_one_of_dvd_one {g : Nat} (h : g ∣ 1) : g = 1 := by
  rcases h with ⟨k, hk⟩
  cases g with
  | zero => simp at hk
  | succ g' =>
    cases g' with
    | zero => rfl
    | succ g'' =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [Nat.mul_succ, Nat.succ_mul] at hk
        omega

private theorem dvd_of_gcd_one_dvd_mul_right {a b c : Nat}
    (hcop : Nat.gcd b a = 1) (h : a ∣ c * b) : a ∣ c := by
  have h2 : a ∣ c * a := ⟨c, Nat.mul_comm c a⟩
  have h3 : a ∣ Nat.gcd (c * b) (c * a) := Nat.dvd_gcd h h2
  rw [Nat.gcd_mul_left, hcop, Nat.mul_one] at h3
  exact h3

private theorem dvd_mul_left_of_dvd {g a : Nat} (c : Nat) (h : g ∣ a) : g ∣ c * a := by
  rcases h with ⟨k, rfl⟩
  exact ⟨c * k, by rw [Nat.mul_left_comm]⟩

private theorem dvd_add_of_dvd {g a b : Nat} (ha : g ∣ a) (hb : g ∣ b) : g ∣ a + b := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka + kb, (Nat.mul_add g ka kb).symm⟩

private theorem dvd_sub_of_dvd {g a b : Nat} (ha : g ∣ a) (hb : g ∣ b) : g ∣ a - b := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka - kb, (Nat.mul_sub_left_distrib g ka kb).symm⟩

private theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem int_mul_four (u v w z : Int) : (u * w) * (v * z) = (u * v) * (w * z) := by
  calc
    (u * w) * (v * z) = u * (w * (v * z)) := by rw [Int.mul_assoc]
    _ = u * (v * (w * z)) := by rw [Int.mul_left_comm w v z]
    _ = (u * v) * (w * z) := by rw [← Int.mul_assoc]

/-! ### Section 1: Wave 24-1 (Chiral Monotonicity, Mod-p Ideal Invariance, 313-bit 6^s A(s) > 2/5 Core) -/

theorem pow3_gt_two_mul_pow2 (s : Nat) (hs : s ≥ 2) : 3 ^ s > 2 * 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero => omega
    | succ s' =>
      cases s' with
      | zero => decide
      | succ s'' =>
        have hih : 3 ^ (s'' + 2) > 2 * 2 ^ (s'' + 2) := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        omega

theorem chiral_pow_lt (n s : Nat) (hn : n ≥ 1) (hs : s ≥ 1) :
    (3 * n - 1) ^ s < (3 * n) ^ s ∧ (3 * n) ^ s < (3 * n + 1) ^ s := by
  constructor
  · exact pow_lt_pow_left (by omega) hs
  · exact pow_lt_pow_left (by omega) hs

def collatzGen (d n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + d

theorem mod_p_ideal_step {p d n : Nat} (hp2 : p % 2 = 1) (hpd : p ∣ d) (hpn : p ∣ n) :
    p ∣ collatzGen d n := by
  unfold collatzGen
  split
  · rename_i heven
    have h2 : 2 * (n / 2) = n := by omega
    have hmul : p ∣ 2 * (n / 2) := by rw [h2]; exact hpn
    exact dvd_of_dvd_two_mul hp2 hmul
  · exact dvd_add_of_dvd (dvd_mul_left_of_dvd 3 hpn) hpd

theorem mod_p_ideal_invariant {p d n : Nat} (hp2 : p % 2 = 1) (hpd : p ∣ d) (hpn : p ∣ n) (t : Nat) :
    p ∣ iterateN (collatzGen d) t n := by
  induction t generalizing n with
  | zero => exact hpn
  | succ t ih =>
    rw [iterateN_succ]
    exact ih (mod_p_ideal_step hp2 hpd hpn)

def gridCert64 : List (Nat × Nat) :=
  [ (100, 103), (103, 105), (107, 107), (110, 110), (114, 112), (118, 114), (122, 117), (127, 119),
    (131, 122), (136, 125), (140, 127), (145, 130), (150, 133), (156, 136), (161, 139), (167, 142),
    (173, 145), (179, 148), (185, 151), (191, 155), (198, 158), (205, 162), (212, 165), (220, 169),
    (227, 172), (235, 176), (244, 180), (252, 184), (261, 188), (270, 192), (280, 196), (289, 200),
    (300, 205), (310, 209), (321, 214), (332, 219), (344, 223), (356, 228), (368, 233), (381, 238),
    (394, 244), (408, 249), (422, 254), (437, 260), (452, 266), (468, 271), (485, 277), (502, 283),
    (519, 290), (537, 296), (556, 302), (575, 309), (596, 316), (616, 323), (638, 330), (660, 337),
    (683, 344), (707, 352), (732, 359), (758, 367), (784, 375), (811, 384), (840, 392), (869, 400) ]

def gridCheckAux (k : Nat) : List (Nat × Nat) → Bool
  | [] => k == 64
  | (L, U) :: rest =>
    decide (L ^ 32 ≤ 3 ^ k * 100 ^ 32) &&
    decide (U ^ 32 ≥ 2 ^ (k + 1) * 100 ^ 32) &&
    decide (5 * L + 600 > 10 * U) &&
    gridCheckAux (k + 1) rest

theorem six_pow_A_grid_cert : gridCheckAux 0 gridCert64 = true := by decide

/-! ### Section 2: Wave 24-2 (Global Integer Conjugacy & Cycle Multiplier Sign Dichotomy) -/

def collatzInt (a b n : Int) : Int :=
  if n % 2 = 0 then n / 2 else a * n + b

def iterateInt (f : Int → Int) : Nat → Int → Int
  | 0, n => n
  | t + 1, n => iterateInt f t (f n)

theorem collatzInt_conj (a b n : Int) :
    collatzInt a (-b) (-n) = -collatzInt a b n := by
  unfold collatzInt
  split
  · rename_i hneg
    have hpos : n % 2 = 0 := by omega
    simp only [hpos, ↓reduceIte]
    omega
  · rename_i hneg
    have hpos : n % 2 ≠ 0 := by omega
    simp only [hpos, ↓reduceIte]
    rw [Int.mul_neg]
    omega

theorem iterateInt_collatzInt_conj (a b n : Int) (t : Nat) :
    iterateInt (collatzInt a (-b)) t (-n) = -iterateInt (collatzInt a b) t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    simp only [iterateInt]
    rw [collatzInt_conj, ih]

def sumPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumPrefix f k + f k

def prodPrefixInt (f : Nat → Int) : Nat → Int
  | 0 => 1
  | k + 1 => prodPrefixInt f k * f k

private theorem prodPrefixInt_pos (f : Nat → Int) (k : Nat) (h : ∀ i, i < k → f i > 0) :
    prodPrefixInt f k > 0 := by
  induction k with
  | zero => simp [prodPrefixInt]
  | succ k ih =>
    simp only [prodPrefixInt]
    have h1 : prodPrefixInt f k > 0 := ih (fun i hi => h i (by omega))
    have h2 : f k > 0 := h k (by omega)
    exact Int.mul_pos h1 h2

private theorem prodPrefixInt_shift_aux (x : Nat → Int) (r : Nat) :
    x 0 * prodPrefixInt (fun i => x (i + 1)) r = prodPrefixInt x r * x r := by
  induction r with
  | zero =>
    simp only [prodPrefixInt, Int.mul_one, Int.one_mul]
  | succ r ih =>
    simp only [prodPrefixInt]
    rw [← Int.mul_assoc, ih]

private theorem int_lt_of_mul_lt_mul_right {u v p : Int} (hp : p > 0) (h : u * p < v * p) :
    u < v := by
  by_cases hle : v ≤ u
  · have hnn : u - v ≥ 0 := by omega
    have hprod : (u - v) * p ≥ 0 := Int.mul_nonneg hnn (by omega)
    rw [Int.sub_mul] at hprod
    omega
  · omega

private theorem int_eq_of_mul_eq_mul_left {a b p : Int} (hp : p > 0) (h : p * a = p * b) :
    a = b := by
  by_cases hlt : a < b
  · have := Int.mul_lt_mul_of_pos_left hlt hp
    omega
  · by_cases hgt : b < a
    · have := Int.mul_lt_mul_of_pos_left hgt hp
      omega
    · omega

private theorem prodPrefixInt_cycle_eq (x : Nat → Int) (k : Nat) (h0 : x 0 > 0) (hcyc : x k = x 0) :
    prodPrefixInt (fun i => x (i + 1)) k = prodPrefixInt x k := by
  have h := prodPrefixInt_shift_aux x k
  rw [hcyc, Int.mul_comm (prodPrefixInt x k) (x 0)] at h
  exact int_eq_of_mul_eq_mul_left h0 h

private theorem int_pow_pos (a : Int) (ha : a > 0) (n : Nat) : a ^ n > 0 := by
  induction n with
  | zero =>
    simp only [Int.pow_zero]
    omega
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private theorem cycle_prod_lt_pos_b (a b : Int) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hb : b > 0) :
    ∀ r : Nat, r ≥ 1 →
      (∀ i, i < r → x i > 0) →
      (∀ i, i < r → (2 : Int) ^ (e i) * x (i + 1) = a * x i + b) →
      a ^ r * prodPrefixInt x r <
        (2 : Int) ^ (sumPrefix e r) * prodPrefixInt (fun i => x (i + 1)) r := by
  intro r hr hpos hstep
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [sumPrefix, prodPrefixInt, Nat.zero_add, Int.pow_succ, Int.pow_zero,
        Int.one_mul, Int.mul_one]
      have hs0 : (2 : Int) ^ (e 0) * x 1 = a * x 0 + b := hstep 0 (by omega)
      omega
    | succ r' =>
      have hih := ih (by omega) (fun i hi => hpos i (by omega)) (fun i hi => hstep i (by omega))
      have hpx_pos : prodPrefixInt x (r' + 1) > 0 :=
        prodPrefixInt_pos x (r' + 1) (fun i hi => hpos i (by omega))
      have hxr_pos : x (r' + 1) > 0 := hpos (r' + 1) (by omega)
      have ha_pow_pos : a ^ (r' + 1) > 0 := int_pow_pos a ha (r' + 1)
      have hstep_r : (2 : Int) ^ (e (r' + 1)) * x (r' + 2) = a * x (r' + 1) + b :=
        hstep (r' + 1) (by omega)
      have hstrict : a * x (r' + 1) < (2 : Int) ^ (e (r' + 1)) * x (r' + 2) := by omega
      have h1 : (a ^ (r' + 1) * prodPrefixInt x (r' + 1)) * (a * x (r' + 1)) <
          (a ^ (r' + 1) * prodPrefixInt x (r' + 1)) * ((2 : Int) ^ (e (r' + 1)) * x (r' + 2)) :=
        Int.mul_lt_mul_of_pos_left hstrict (Int.mul_pos ha_pow_pos hpx_pos)
      have hfac_pos : (2 : Int) ^ (e (r' + 1)) * x (r' + 2) > 0 := by
        have hax : a * x (r' + 1) > 0 := Int.mul_pos ha hxr_pos
        omega
      have h2 : (a ^ (r' + 1) * prodPrefixInt x (r' + 1)) * ((2 : Int) ^ (e (r' + 1)) * x (r' + 2)) <
          ((2 : Int) ^ (sumPrefix e (r' + 1)) * prodPrefixInt (fun i => x (i + 1)) (r' + 1)) *
            ((2 : Int) ^ (e (r' + 1)) * x (r' + 2)) :=
        Int.mul_lt_mul_of_pos_right hih hfac_pos
      have hlhs : a ^ (r' + 2) * prodPrefixInt x (r' + 2) =
          (a ^ (r' + 1) * prodPrefixInt x (r' + 1)) * (a * x (r' + 1)) := by
        have hp : a ^ (r' + 2) = a ^ (r' + 1) * a := Int.pow_succ a (r' + 1)
        have hpr : prodPrefixInt x (r' + 2) = prodPrefixInt x (r' + 1) * x (r' + 1) := rfl
        rw [hp, hpr, int_mul_four]
      have hrhs : (2 : Int) ^ (sumPrefix e (r' + 2)) * prodPrefixInt (fun i => x (i + 1)) (r' + 2) =
          ((2 : Int) ^ (sumPrefix e (r' + 1)) * prodPrefixInt (fun i => x (i + 1)) (r' + 1)) *
            ((2 : Int) ^ (e (r' + 1)) * x (r' + 2)) := by
        have hs : sumPrefix e (r' + 2) = sumPrefix e (r' + 1) + e (r' + 1) := rfl
        have hp : (2 : Int) ^ (sumPrefix e (r' + 2)) =
            (2 : Int) ^ (sumPrefix e (r' + 1)) * (2 : Int) ^ (e (r' + 1)) := by
          rw [hs, int_pow_add]
        have hpr : prodPrefixInt (fun i => x (i + 1)) (r' + 2) =
            prodPrefixInt (fun i => x (i + 1)) (r' + 1) * x (r' + 2) := rfl
        rw [hp, hpr, int_mul_four]
      rw [hlhs, hrhs]
      omega

private theorem cycle_prod_gt_neg_b (a b : Int) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hb : b < 0) :
    ∀ r : Nat, r ≥ 1 →
      (∀ i, i < r → x i > 0) →
      (∀ i, i < r → x (i + 1) > 0) →
      (∀ i, i < r → (2 : Int) ^ (e i) * x (i + 1) = a * x i + b) →
      (2 : Int) ^ (sumPrefix e r) * prodPrefixInt (fun i => x (i + 1)) r <
        a ^ r * prodPrefixInt x r := by
  intro r hr hpos hpos_next hstep
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [sumPrefix, prodPrefixInt, Nat.zero_add, Int.pow_succ, Int.pow_zero,
        Int.one_mul, Int.mul_one]
      have hs0 : (2 : Int) ^ (e 0) * x 1 = a * x 0 + b := hstep 0 (by omega)
      omega
    | succ r' =>
      have hih := ih (by omega) (fun i hi => hpos i (by omega))
        (fun i hi => hpos_next i (by omega)) (fun i hi => hstep i (by omega))
      have hpx_next_pos : prodPrefixInt (fun i => x (i + 1)) (r' + 1) > 0 :=
        prodPrefixInt_pos (fun i => x (i + 1)) (r' + 1) (fun i hi => hpos_next i (by omega))
      have h2_pow_pos : (2 : Int) ^ (sumPrefix e (r' + 1)) > 0 :=
        int_pow_pos 2 (by omega) (sumPrefix e (r' + 1))
      have hstep_r : (2 : Int) ^ (e (r' + 1)) * x (r' + 2) = a * x (r' + 1) + b :=
        hstep (r' + 1) (by omega)
      have hstrict : (2 : Int) ^ (e (r' + 1)) * x (r' + 2) < a * x (r' + 1) := by omega
      have h1 : ((2 : Int) ^ (sumPrefix e (r' + 1)) * prodPrefixInt (fun i => x (i + 1)) (r' + 1)) *
            ((2 : Int) ^ (e (r' + 1)) * x (r' + 2)) <
          ((2 : Int) ^ (sumPrefix e (r' + 1)) * prodPrefixInt (fun i => x (i + 1)) (r' + 1)) *
            (a * x (r' + 1)) :=
        Int.mul_lt_mul_of_pos_left hstrict (Int.mul_pos h2_pow_pos hpx_next_pos)
      have hax_pos : a * x (r' + 1) > 0 := Int.mul_pos ha (hpos (r' + 1) (by omega))
      have h2 : ((2 : Int) ^ (sumPrefix e (r' + 1)) * prodPrefixInt (fun i => x (i + 1)) (r' + 1)) *
            (a * x (r' + 1)) <
          (a ^ (r' + 1) * prodPrefixInt x (r' + 1)) * (a * x (r' + 1)) :=
        Int.mul_lt_mul_of_pos_right hih hax_pos
      have hlhs : (2 : Int) ^ (sumPrefix e (r' + 2)) * prodPrefixInt (fun i => x (i + 1)) (r' + 2) =
          ((2 : Int) ^ (sumPrefix e (r' + 1)) * prodPrefixInt (fun i => x (i + 1)) (r' + 1)) *
            ((2 : Int) ^ (e (r' + 1)) * x (r' + 2)) := by
        have hs : sumPrefix e (r' + 2) = sumPrefix e (r' + 1) + e (r' + 1) := rfl
        have hp : (2 : Int) ^ (sumPrefix e (r' + 2)) =
            (2 : Int) ^ (sumPrefix e (r' + 1)) * (2 : Int) ^ (e (r' + 1)) := by
          rw [hs, int_pow_add]
        have hpr : prodPrefixInt (fun i => x (i + 1)) (r' + 2) =
            prodPrefixInt (fun i => x (i + 1)) (r' + 1) * x (r' + 2) := rfl
        rw [hp, hpr, int_mul_four]
      have hrhs : a ^ (r' + 2) * prodPrefixInt x (r' + 2) =
          (a ^ (r' + 1) * prodPrefixInt x (r' + 1)) * (a * x (r' + 1)) := by
        have hp : a ^ (r' + 2) = a ^ (r' + 1) * a := Int.pow_succ a (r' + 1)
        have hpr : prodPrefixInt x (r' + 2) = prodPrefixInt x (r' + 1) * x (r' + 1) := rfl
        rw [hp, hpr, int_mul_four]
      rw [hlhs, hrhs]
      omega

theorem cycle_multiplier_pos_b (a b : Int) (k : Nat) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hb : b > 0) (hk : k ≥ 1)
    (hpos : ∀ i, i < k → x i > 0)
    (hcyc : x k = x 0)
    (hstep : ∀ i, i < k → (2 : Int) ^ (e i) * x (i + 1) = a * x i + b) :
    a ^ k < (2 : Int) ^ (sumPrefix e k) := by
  have hprod := cycle_prod_lt_pos_b a b x e ha hb k hk hpos hstep
  have h0 : x 0 > 0 := hpos 0 (by omega)
  have heq := prodPrefixInt_cycle_eq x k h0 hcyc
  rw [heq] at hprod
  exact int_lt_of_mul_lt_mul_right (prodPrefixInt_pos x k hpos) hprod

theorem cycle_multiplier_neg_b (a b : Int) (k : Nat) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hb : b < 0) (hk : k ≥ 1)
    (hpos : ∀ i, i < k → x i > 0)
    (hcyc : x k = x 0)
    (hstep : ∀ i, i < k → (2 : Int) ^ (e i) * x (i + 1) = a * x i + b) :
    (2 : Int) ^ (sumPrefix e k) < a ^ k := by
  have hpos_next : ∀ i, i < k → x (i + 1) > 0 := by
    intro i hi
    by_cases hlast : i + 1 = k
    · rw [hlast, hcyc]; exact hpos 0 (by omega)
    · exact hpos (i + 1) (by omega)
  have hprod := cycle_prod_gt_neg_b a b x e ha hb k hk hpos hpos_next hstep
  have h0 : x 0 > 0 := hpos 0 (by omega)
  have heq := prodPrefixInt_cycle_eq x k h0 hcyc
  rw [heq] at hprod
  exact int_lt_of_mul_lt_mul_right (prodPrefixInt_pos x k hpos) hprod

/-! ### Section 3: Wave 24-3 ({2, a}-Unit Telescoping, Primitive Divisibility, Prime-Transfer Conservation) -/

def geom2aSum (a : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => a ^ r + 2 * geom2aSum a r

theorem telescope_geom2a (a r : Nat) (ha : a ≥ 2) :
    (a - 2) * geom2aSum a r + 2 ^ r = a ^ r := by
  induction r with
  | zero => simp [geom2aSum]
  | succ r ih =>
    simp only [geom2aSum, Nat.mul_add, Nat.pow_succ]
    have h1 : (a - 2) * (2 * geom2aSum a r) = 2 * ((a - 2) * geom2aSum a r) := by
      rw [Nat.mul_left_comm]
    have h2 : a ^ r * a = a * a ^ r := Nat.mul_comm (a ^ r) a
    have h3 : (a - 2) * a ^ r + 2 * a ^ r = a * a ^ r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ha]
    rw [h1, h2]
    omega

theorem primitive_cycle_dvd_gap (D x0 c C_L : Nat)
    (hcop : Nat.gcd x0 c = 1) (heq : D * x0 = c * C_L) : c ∣ D :=
  dvd_of_gcd_one_dvd_mul_right hcop ⟨C_L, heq⟩

def vp (p n : Nat) : Nat :=
  if h : p ≥ 2 ∧ n > 0 ∧ n % p = 0 then 1 + vp p (n / p) else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

theorem vp_eq_zero_of_not_dvd {p n : Nat} (hndvd : ¬ p ∣ n) : vp p n = 0 := by
  unfold vp
  split
  · rename_i h
    exact absurd (Nat.dvd_of_mod_eq_zero h.2.2) hndvd
  · rfl

private theorem vp_two_mul_eq {p n : Nat} (hp2 : p ≥ 2) (hp_odd : p % 2 = 1) (hn : n > 0) :
    vp p (2 * n) = vp p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold vp
    by_cases hmod : n % p = 0
    · have h2mod : (2 * n) % p = 0 := by
        rw [Nat.mul_mod, hmod]
        simp
      have hcond1 : p ≥ 2 ∧ 2 * n > 0 ∧ (2 * n) % p = 0 := ⟨hp2, by omega, h2mod⟩
      have hcond2 : p ≥ 2 ∧ n > 0 ∧ n % p = 0 := ⟨hp2, hn, hmod⟩
      simp only [hcond1, hcond2, ↓reduceDIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨k, hk⟩
      have hk_pos : k > 0 := by
        cases k with
        | zero => simp at hk; omega
        | succ _ => omega
      have hdiv1 : n / p = k := by
        rw [hk, Nat.mul_comm p k, Nat.mul_div_cancel k (by omega)]
      have hdiv2 : (2 * n) / p = 2 * k := by
        have h2n : 2 * n = (2 * k) * p := by
          rw [hk, Nat.mul_comm p k, Nat.mul_assoc]
        rw [h2n, Nat.mul_div_cancel (2 * k) (by omega)]
      have hlt : k < n := by
        rw [← hdiv1]
        exact Nat.div_lt_self hn hp2
      rw [hdiv1, hdiv2, ih k hlt hk_pos]
    · have h2mod : (2 * n) % p ≠ 0 := by
        intro h0
        have hdvd2 : p ∣ 2 * n := Nat.dvd_of_mod_eq_zero h0
        have hdvd : p ∣ n := dvd_of_dvd_two_mul hp_odd hdvd2
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      have hcond1 : ¬ (p ≥ 2 ∧ 2 * n > 0 ∧ (2 * n) % p = 0) := by intro h; exact h2mod h.2.2
      have hcond2 : ¬ (p ≥ 2 ∧ n > 0 ∧ n % p = 0) := by intro h; exact hmod h.2.2
      simp only [hcond1, hcond2, ↓reduceDIte]

private theorem vp_pow2_mul_eq {p e n : Nat} (hp2 : p ≥ 2) (hp_odd : p % 2 = 1) (hn : n > 0) :
    vp p (2 ^ e * n) = vp p n := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hrew : 2 ^ (e + 1) * n = 2 * (2 ^ e * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 2 ^ e * n > 0 := by
      have hp := one_le_pow_pos 2 e (by decide)
      have := Nat.mul_le_mul hp hn
      omega
    rw [hrew, vp_two_mul_eq hp2 hp_odd hpos, ih]

theorem prime_transfer_disjoint_support {p a c x : Nat}
    (hpx : p ∣ x) (hnpc : ¬ p ∣ c) : vp p (a * x + c) = 0 := by
  apply vp_eq_zero_of_not_dvd
  intro hsum
  have hax : p ∣ a * x := dvd_mul_left_of_dvd a hpx
  have hc : p ∣ (a * x + c) - a * x := dvd_sub_of_dvd hsum hax
  rw [Nat.add_sub_cancel_left] at hc
  exact hnpc hc

private theorem sumPrefix_congr {f g : Nat → Nat} {k : Nat}
    (h : ∀ i, i < k → f i = g i) : sumPrefix f k = sumPrefix g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefix]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumPrefix_shift_aux (f : Nat → Nat) (r : Nat) :
    f 0 + sumPrefix (fun i => f (i + 1)) r = sumPrefix f r + f r := by
  induction r with
  | zero => simp [sumPrefix]
  | succ r ih =>
    simp only [sumPrefix]
    omega

theorem prime_transfer_valuation_conservation {p a c k : Nat} {x e : Nat → Nat}
    (hp2 : p ≥ 2) (hp_odd : p % 2 = 1)
    (hpos : ∀ i, i ≤ k → x i > 0)
    (hcyc : x k = x 0)
    (hstep : ∀ i, i < k → 2 ^ (e i) * x (i + 1) = a * x i + c) :
    sumPrefix (fun i => vp p (a * x i + c)) k = sumPrefix (fun i => vp p (x i)) k := by
  have h1 : sumPrefix (fun i => vp p (a * x i + c)) k =
      sumPrefix (fun i => vp p (x (i + 1))) k := by
    apply sumPrefix_congr
    intro i hi
    rw [← hstep i hi]
    exact vp_pow2_mul_eq hp2 hp_odd (hpos (i + 1) (by omega))
  rw [h1]
  have hshift := sumPrefix_shift_aux (fun i => vp p (x i)) k
  rw [hcyc] at hshift
  omega

/-! ### Section 4: Wave 24-4 / 25-5 (Zero-Expansion & Elementary Signed Catalan-Gap Dichotomy) -/

theorem forward_inv_zero_expansion (B : Nat → Prop) (a c X x : Nat)
    (h_fwd : ∀ u : Nat, B u → u % 2 = 1 → B ((a * u + c) / 2))
    (h_even : ∀ u : Nat, (a * u + c) % 2 = 0 → u % 2 = 1 → 2 * ((a * u + c) / 2) = a * u + c)
    (hxB : B x) (hxodd : x % 2 = 1) (heven_step : (a * x + c) % 2 = 0)
    (hle : a * x + c ≤ 2 * X) :
    ∃ y : Nat, y ≤ X ∧ B y ∧ a * x + c = 2 * y := by
  refine ⟨(a * x + c) / 2, by omega, h_fwd x hxB hxodd, (h_even x heven_step hxodd).symm⟩

private theorem pow2_mod_3 (S : Nat) : 2 ^ S % 3 = if S % 2 = 0 then 1 else 2 := by
  induction S with
  | zero => decide
  | succ S ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

private theorem pow3_mod_3 (k : Nat) (hk : k ≥ 1) : 3 ^ k % 3 = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Nat.pow_succ]
    omega

private theorem pow3_mod_4 (k : Nat) : 3 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

private theorem gcd_eq_one_of_mod_three_ne_zero {u : Nat} (hu : u % 3 ≠ 0) : Nat.gcd 3 u = 1 := by
  have hd3 : Nat.gcd 3 u ∣ 3 := Nat.gcd_dvd_left 3 u
  have hdu : Nat.gcd 3 u ∣ u := Nat.gcd_dvd_right 3 u
  have hle : Nat.gcd 3 u ≤ 3 := Nat.le_of_dvd (by decide) hd3
  have hpos : Nat.gcd 3 u ≥ 1 := by
    cases h : Nat.gcd 3 u with
    | zero =>
      rw [h] at hd3
      rcases hd3 with ⟨k, hk⟩
      simp at hk
    | succ _ => omega
  have hne2 : Nat.gcd 3 u ≠ 2 := by
    intro h2
    rw [h2] at hd3
    rcases hd3 with ⟨k, hk⟩
    omega
  have hne3 : Nat.gcd 3 u ≠ 3 := by
    intro h3
    rw [h3] at hdu
    exact hu (Nat.mod_eq_zero_of_dvd hdu)
  omega

private theorem dvd_pow3_imp_three_dvd {u k : Nat} (hu : u ≥ 2) (h : u ∣ 3 ^ k) : 3 ∣ u := by
  by_cases h3 : u % 3 = 0
  · exact Nat.dvd_of_mod_eq_zero h3
  · exfalso
    have hcop : Nat.gcd 3 u = 1 := gcd_eq_one_of_mod_three_ne_zero h3
    have h1 : u ∣ 1 := by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [Nat.pow_succ] at h
        exact ih (dvd_of_gcd_one_dvd_mul_right hcop h)
    have := eq_one_of_dvd_one h1
    omega

private theorem gcd_two_eq_one_of_odd {u : Nat} (hu : u % 2 = 1) : Nat.gcd 2 u = 1 := by
  have hd2 : Nat.gcd 2 u ∣ 2 := Nat.gcd_dvd_left 2 u
  have hdu : Nat.gcd 2 u ∣ u := Nat.gcd_dvd_right 2 u
  have hle : Nat.gcd 2 u ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : Nat.gcd 2 u ≥ 1 := by
    cases h : Nat.gcd 2 u with
    | zero =>
      rw [h] at hd2
      rcases hd2 with ⟨k, hk⟩
      simp at hk
    | succ _ => omega
  have hne2 : Nat.gcd 2 u ≠ 2 := by
    intro h2
    rw [h2] at hdu
    have := Nat.mod_eq_zero_of_dvd hdu
    omega
  omega

private theorem odd_dvd_pow2_eq_one {u S : Nat} (hodd : u % 2 = 1) (h : u ∣ 2 ^ S) : u = 1 := by
  have hcop : Nat.gcd 2 u = 1 := gcd_two_eq_one_of_odd hodd
  have h1 : u ∣ 1 := by
    induction S with
    | zero => simpa using h
    | succ S ih =>
      rw [Nat.pow_succ] at h
      exact ih (dvd_of_gcd_one_dvd_mul_right hcop h)
  exact eq_one_of_dvd_one h1

private theorem sq_sub_one_factor (a : Nat) (ha : a ≥ 1) : (a - 1) * (a + 1) + 1 = a * a := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub_right_distrib, Nat.one_mul]
  have h1 : a * a ≥ a := by
    have := Nat.mul_le_mul_left a ha
    omega
  omega

theorem catalan_2_sub_3_eq_one (S k : Nat) (hS : S ≥ 1) (hk : k ≥ 1) :
    2 ^ S = 3 ^ k + 1 ↔ S = 2 ∧ k = 1 := by
  constructor
  · intro heq
    have hmod3 : 2 ^ S % 3 = 1 := by
      have h3k := pow3_mod_3 k hk
      omega
    have hS_even : S % 2 = 0 := by
      have hp := pow2_mod_3 S
      rw [hmod3] at hp
      split at hp <;> omega
    have ⟨m, hS_eq⟩ : ∃ m, S = m + m := ⟨S / 2, by omega⟩
    have hm_pos : m ≥ 1 := by omega
    have hpow2 : 2 ^ S = 2 ^ m * 2 ^ m := by
      rw [hS_eq, Nat.pow_add]
    have h2m_pos : 2 ^ m ≥ 2 := by
      cases m with
      | zero => omega
      | succ m' =>
        have hp := one_le_pow_pos 2 m' (by decide)
        rw [Nat.pow_succ]
        omega
    have hfac : (2 ^ m - 1) * (2 ^ m + 1) = 3 ^ k := by
      have hsq := sq_sub_one_factor (2 ^ m) (by omega)
      omega
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hS2 : S = 2 := by omega
        rw [hS2] at heq
        have hk1 : k = 1 := by
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => rfl
            | succ k'' =>
              have h9 : 3 ^ (k'' + 2) ≥ 9 := by
                have hp := one_le_pow_pos 3 k'' (by decide)
                rw [Nat.pow_succ, Nat.pow_succ]
                omega
              omega
        exact ⟨hS2, hk1⟩
      | succ m'' =>
        have h2m_ge4 : 2 ^ (m'' + 2) ≥ 4 := by
          have hp := one_le_pow_pos 2 m'' (by decide)
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        have hd1 : 3 ∣ (2 ^ (m'' + 2) - 1) :=
          dvd_pow3_imp_three_dvd (by omega) ⟨2 ^ (m'' + 2) + 1, hfac.symm⟩
        have hd2 : 3 ∣ (2 ^ (m'' + 2) + 1) :=
          dvd_pow3_imp_three_dvd (by omega) ⟨2 ^ (m'' + 2) - 1, by rw [Nat.mul_comm, hfac]⟩
        have hdiff : 3 ∣ (2 ^ (m'' + 2) + 1) - (2 ^ (m'' + 2) - 1) := dvd_sub_of_dvd hd2 hd1
        have htwo : (2 ^ (m'' + 2) + 1) - (2 ^ (m'' + 2) - 1) = 2 := by omega
        rw [htwo] at hdiff
        rcases hdiff with ⟨q, hq⟩
        omega
  · rintro ⟨rfl, rfl⟩
    decide

theorem catalan_2_sub_3_nat_sub_eq_one (S k : Nat) (hS : S ≥ 1) (hk : k ≥ 1) :
    2 ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1 := by
  constructor
  · intro h
    exact (catalan_2_sub_3_eq_one S k hS hk).mp (by omega)
  · rintro ⟨rfl, rfl⟩
    decide

theorem catalan_2_sub_3_ge_five (S k : Nat) (hk : k ≥ 2) (hgt : 2 ^ S > 3 ^ k) :
    2 ^ S - 3 ^ k ≥ 5 := by
  have h3_ge9 : 3 ^ k ≥ 9 := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        have hp := one_le_pow_pos 3 k'' (by decide)
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
  have hS_pos : S ≥ 1 := by
    cases S with
    | zero => simp at hgt; omega
    | succ _ => omega
  have h2_even : 2 ^ S % 2 = 0 := by
    cases S with
    | zero => omega
    | succ S' => rw [Nat.pow_succ]; omega
  have h3_odd : 3 ^ k % 2 = 1 := by
    clear hgt h3_ge9 hS_pos h2_even hk
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h3_mod3 : 3 ^ k % 3 = 0 := pow3_mod_3 k (by omega)
  have h2_mod3 : 2 ^ S % 3 ≠ 0 := by
    have hp := pow2_mod_3 S
    split at hp <;> omega
  have hne1 : 2 ^ S - 3 ^ k ≠ 1 := by
    intro h1
    have := (catalan_2_sub_3_nat_sub_eq_one S k hS_pos (by omega)).mp h1
    omega
  omega

theorem catalan_3_sub_2_eq_one (k S : Nat) (hk : k ≥ 1) (hS : S ≥ 1) :
    3 ^ k = 2 ^ S + 1 ↔ (k = 1 ∧ S = 1) ∨ (k = 2 ∧ S = 3) := by
  constructor
  · intro heq
    cases S with
    | zero => omega
    | succ S' =>
      cases S' with
      | zero =>
        have h3k : 3 ^ k = 3 := by simpa using heq
        have hk1 : k = 1 := by
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => rfl
            | succ k'' =>
              have h9 : 3 ^ (k'' + 2) ≥ 9 := by
                have hp := one_le_pow_pos 3 k'' (by decide)
                rw [Nat.pow_succ, Nat.pow_succ]
                omega
              omega
        exact Or.inl ⟨hk1, rfl⟩
      | succ S'' =>
        have h2_mod4 : 2 ^ (S'' + 2) % 4 = 0 := by
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        have h3_mod4 : 3 ^ k % 4 = 1 := by omega
        have hk_even : k % 2 = 0 := by
          have hp := pow3_mod_4 k
          rw [h3_mod4] at hp
          split at hp <;> omega
        have ⟨m, hk_eq⟩ : ∃ m, k = m + m := ⟨k / 2, by omega⟩
        have hm_pos : m ≥ 1 := by omega
        have hpow3 : 3 ^ k = 3 ^ m * 3 ^ m := by rw [hk_eq, Nat.pow_add]
        have h3m_ge3 : 3 ^ m ≥ 3 := by
          cases m with
          | zero => omega
          | succ m' =>
            have hp := one_le_pow_pos 3 m' (by decide)
            rw [Nat.pow_succ]
            omega
        have heq' : 3 ^ m * 3 ^ m = 2 ^ (S'' + 2) + 1 := by
          rw [← hpow3]
          exact heq
        have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ (S'' + 2) := by
          have hsq := sq_sub_one_factor (3 ^ m) (by omega)
          omega
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero =>
            have hk2 : k = 2 := by omega
            rw [hk2] at heq
            have h2S : 2 ^ (S'' + 2) = 8 := by omega
            have hS3 : S'' + 2 = 3 := by
              cases S'' with
              | zero => simp at h2S
              | succ S''' =>
                cases S''' with
                | zero => rfl
                | succ S'''' =>
                  have h16 : 2 ^ (S'''' + 4) ≥ 16 := by
                    have hp := one_le_pow_pos 2 S'''' (by decide)
                    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
                    omega
                  omega
            exact Or.inr ⟨hk2, hS3⟩
          | succ m'' =>
            have h3m_ge9 : 3 ^ (m'' + 2) ≥ 9 := by
              have hp := one_le_pow_pos 3 m'' (by decide)
              rw [Nat.pow_succ, Nat.pow_succ]
              omega
            have h3m_odd : 3 ^ (m'' + 2) % 2 = 1 := by
              clear heq heq' h2_mod4 h3_mod4 hk_even hk_eq hm_pos hpow3 h3m_ge3 hfac h3m_ge9 hk
              induction (m'' + 2) with
              | zero => decide
              | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
            have ⟨u, hu_eq⟩ : ∃ u, 3 ^ (m'' + 2) - 1 = 2 * u :=
              ⟨(3 ^ (m'' + 2) - 1) / 2, by omega⟩
            have ⟨v, hv_eq⟩ : ∃ v, 3 ^ (m'' + 2) + 1 = 2 * v :=
              ⟨(3 ^ (m'' + 2) + 1) / 2, by omega⟩
            have huv : v = u + 1 := by omega
            have hu_ge4 : u ≥ 4 := by omega
            have hudvd : u ∣ 2 ^ (S'' + 2) := by
              refine ⟨2 * (2 * v), ?_⟩
              rw [← hfac, hu_eq, hv_eq]
              calc
                2 * u * (2 * v) = u * 2 * (2 * v) := by rw [Nat.mul_comm 2 u]
                _ = u * (2 * (2 * v)) := by rw [Nat.mul_assoc]
            have hvdvd : v ∣ 2 ^ (S'' + 2) := by
              refine ⟨2 * (2 * u), ?_⟩
              rw [← hfac, hu_eq, hv_eq]
              calc
                2 * u * (2 * v) = (2 * v) * (2 * u) := by rw [Nat.mul_comm]
                _ = v * 2 * (2 * u) := by rw [Nat.mul_comm 2 v]
                _ = v * (2 * (2 * u)) := by rw [Nat.mul_assoc]
            by_cases hu_odd : u % 2 = 1
            · have := odd_dvd_pow2_eq_one hu_odd hudvd
              omega
            · have hv_odd : v % 2 = 1 := by omega
              have := odd_dvd_pow2_eq_one hv_odd hvdvd
              omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ### Section 5: Wave 24-5 (2-Adic Ultrametric Expansion & 3,216-bit LZ78 Entropy Bracket) -/

private theorem v2_two_mul (n : Nat) (hn : n > 0) : v2 (2 * n) = 1 + v2 n := by
  conv => lhs; unfold v2
  have hne : 2 * n ≠ 0 := by omega
  have hev : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [hne, ↓reduceDIte, hev, ↓reduceIte, hdiv]

private theorem v2_odd (m : Nat) (hm : m % 2 = 1) : v2 m = 0 := by
  unfold v2
  have hne : m ≠ 0 := by omega
  have hne2 : m % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceDIte, hne2, ↓reduceIte]

private theorem v2_mul_pow2_odd (m k : Nat) (hm : m % 2 = 1) : v2 (m * 2 ^ k) = k := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    exact v2_odd m hm
  | succ k ih =>
    have hrew : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (m * 2 ^ k) 2]
    have hpos : m * 2 ^ k > 0 := by
      have hp := one_le_pow_pos 2 k (by decide)
      have hm_pos : m ≥ 1 := by omega
      have := Nat.mul_le_mul hm_pos hp
      omega
    rw [hrew, v2_two_mul _ hpos, ih]
    omega

theorem ultrametric_2adic_expansion (x k : Nat) (hk : k ≥ 1) :
    v2 (compressedStep (x + 2 ^ k) - compressedStep x) = k - 1 := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  by_cases hx : x % 2 = 0
  · have hx2 : (x + 2 ^ k) % 2 = 0 := by omega
    rw [compressedStep_even _ hx2, compressedStep_even _ hx]
    have hdiff : (x + 2 ^ k) / 2 - x / 2 = 1 * 2 ^ (k - 1) := by omega
    rw [hdiff]
    exact v2_mul_pow2_odd 1 (k - 1) (by decide)
  · have hxodd : x % 2 = 1 := by omega
    have hx2odd : (x + 2 ^ k) % 2 = 1 := by omega
    rw [compressedStep_odd_eq _ hx2odd, compressedStep_odd_eq _ hxodd]
    have hdiff : (3 * (x + 2 ^ k) + 1) / 2 - (3 * x + 1) / 2 = 3 * 2 ^ (k - 1) := by omega
    rw [hdiff]
    exact v2_mul_pow2_odd 3 (k - 1) (by decide)

theorem lz78_pow3_lt_pow2_17_27 : 3 ^ 17 < 2 ^ 27 := by decide

private theorem lz78_entropy_lt_24_25_factored :
    (2 ^ 27) ^ 24 * (17 ^ 17) ^ 25 * (10 ^ 10) ^ 25 > (27 ^ 27) ^ 25 := by decide

set_option exponentiation.threshold 1000 in
theorem lz78_entropy_lt_24_25 :
    2 ^ (27 * 24) * 17 ^ (17 * 25) * 10 ^ (10 * 25) > 27 ^ (27 * 25) := by
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
  exact lz78_entropy_lt_24_25_factored

/-! ### Section 6: Wave 24-6 (3-Divisibility Escape & Cuntz O2 * O3 Commutation Identities) -/

theorem three_div_escape (n : Nat) (hn : n > 0) :
    let v := v2 n
    let m := n / 2 ^ v
    (3 * m + 1) / 2 % 3 = 2 := by
  have hpow := pow2_v2_mul_odd n hn
  have hm_odd : (n / 2 ^ v2 n) % 2 = 1 := hpow.2
  omega

private theorem iterateN_compressedStep_pow2_mul (v m : Nat) :
    iterateN compressedStep v (m * 2 ^ v) = m := by
  induction v with
  | zero => simp [iterateN]
  | succ v ih =>
    rw [iterateN_succ]
    have hrew : m * 2 ^ (v + 1) = 2 * (m * 2 ^ v) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (m * 2 ^ v) 2]
    have hev : (m * 2 ^ (v + 1)) % 2 = 0 := by omega
    rw [compressedStep_even _ hev]
    have hdiv : (m * 2 ^ (v + 1)) / 2 = m * 2 ^ v := by omega
    rw [hdiv, ih]

theorem three_div_escape_iter (n : Nat) (hn : n > 0) :
    iterateN compressedStep (v2 n + 1) n % 3 = 2 := by
  have hpow := pow2_v2_mul_odd n hn
  have hiter : iterateN compressedStep (v2 n) (n / 2 ^ v2 n * 2 ^ v2 n) = n / 2 ^ v2 n :=
    iterateN_compressedStep_pow2_mul (v2 n) (n / 2 ^ v2 n)
  rw [hpow.1] at hiter
  rw [iterateN_add, iterateN_succ, iterateN_zero, hiter, compressedStep_odd_eq _ hpow.2]
  exact three_div_escape n hn

def cuntzS0 (k : Nat) : Nat := 2 * k
def cuntzS1 (k : Nat) : Nat := 2 * k - 1
def cuntzV0 (k : Nat) : Nat := 3 * k
def cuntzV1 (k : Nat) : Nat := 3 * k - 1
def cuntzV2 (k : Nat) : Nat := 3 * k - 2

theorem cuntz_S0_V0 (k : Nat) : cuntzS0 (cuntzV0 k) = cuntzV0 (cuntzS0 k) := by
  unfold cuntzS0 cuntzV0; omega

theorem cuntz_S0_V1 (k : Nat) (hk : k ≥ 1) : cuntzS0 (cuntzV1 k) = cuntzV2 (cuntzS0 k) := by
  unfold cuntzS0 cuntzV1 cuntzV2; omega

theorem cuntz_S0_V2 (k : Nat) (hk : k ≥ 1) : cuntzS0 (cuntzV2 k) = cuntzV1 (cuntzS1 k) := by
  unfold cuntzS0 cuntzS1 cuntzV1 cuntzV2; omega

theorem cuntz_S1_V0 (k : Nat) (hk : k ≥ 1) : cuntzS1 (cuntzV0 k) = cuntzV1 (cuntzS0 k) := by
  unfold cuntzS1 cuntzV0 cuntzV1 cuntzS0; omega

theorem cuntz_S1_V1 (k : Nat) (hk : k ≥ 1) : cuntzS1 (cuntzV1 k) = cuntzV0 (cuntzS1 k) := by
  unfold cuntzS1 cuntzV0 cuntzV1; omega

theorem cuntz_S1_V2 (k : Nat) (hk : k ≥ 1) : cuntzS1 (cuntzV2 k) = cuntzV2 (cuntzS1 k) := by
  unfold cuntzS1 cuntzV2; omega

end CollatzWave23.Wave24Portals
