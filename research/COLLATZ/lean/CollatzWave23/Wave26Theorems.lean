import CollatzWave23.UCBReduction
import CollatzWave23.Wave24Portals

/-!
# CollatzWave23.Wave26Theorems

Wave 27-1 Centralized Lean 4.14.0 Core Formalization of Wave 26 Unconditional Collatz Theorems
(Zero Mathlib, Zero `sorry`, Zero warnings, Standard Axioms Only).

Covers all five Wave 26 sub-waves (34 new unconditional theorems):
1. Wave 26-2 (`P_Adelic-I` Collapsing):
   - Exact `{2,3}`-unit collapsing identities (`2^1-1=1`, `2^2-1=3`, `2^1-3=-1`, `2^2-3=1`).
   - Exact collapsed term-count bounds `T* ≤ min(L - k + 1, (L + 1) / 2)` and `T* ≤ k`.
   - Exact integer rational bracket for `log_2(8/5) ≈ 0.678072`: `40/59 < log_2(8/5) < 99/146`.
2. Wave 26-3 (`P_Adelic-U3*` Adelic-Carry & MSB Catastrophe):
   - Exact Syracuse adelic-carry identity `2^{A_k} x_k = a^k x_0 + c C_k` and positivity `C_k > 0`.
   - Tight-Corridor sign dichotomy (`c > 0 → 2^L > a^k`, `c < 0 → 2^L < a^k` for positive cycles).
   - Single-Step MSB-Overflow Catastrophe Theorem for odd `B ≥ 1`, `x_B^* = (2^{B+1} - 1) / 3`:
     `3 x_B^* + 1 = 2^{B+1}` (annihilates to `1` in `B + 1` halvings),
     `3 x_B^* - 1 = 2 (2^B - 1)` (pure Mersenne), and `x_B^* ≡ 1 (mod 4)` for odd `B ≥ 3`.
3. Wave 26-4 (Half I Rotational Hump Sieve & Universal Minimal-Deficit Cap):
   - Walk-Sandwich lower bound and Strict Forward Dual Ballot inequality from `x_max` (`2^{A_{max,r}} > a^r`).
   - Sharp tail-mass term bound `3^{S-w} 2^{w+d} ≤ 4^S` and aggregate `|R_r| ≤ (S_{t-1} + 1) 4^{S_{t-1}}`.
   - Universal Minimal-Deficit Cap algebraic lemma `(2 x_0 + 1)(2^{K+r} - 3^K) < r 3^K`.
4. Wave 26-5 (Half II Solenoid Critical Zero & Proper-Subshift Perron Gap):
   - Exact `111`-free Perron polynomial factorization and unique root `Λ_3(2) = 3` in `Λ^3 (4 - Λ) = 3^3`.
   - Exact `Ber(3/4)` critical moments (`P(k_j ≥ 8) = 2187/16384`, wave-minima density `9/64`).
   - Exact integer brackets for `H_2(3/4) < 1`, `4/5 < H_2(3/4) < 13/16`, and `00`-free deficit `> 0`.
5. Wave 26-6 (Portal U7 Base-6 CA):
   - Exact Base-`2a` zero-carry radius-1 multiplication, boundary, and bulk independence theorems (`-a ≤ c < a`).
   - Universal `Z_6` periodic-orbit saturation `gcd(|2^L - 3^k|, 6) = 1` for all `L, k ≥ 1`.
   - Exact Base-6 boundary Markov chain stationary distribution `(1/6, 1/3, 1/6, 1/3)` on `{1, 2, 4, 5}`,
     boundary-Markov identicality `P_{3,+1} = P_{3,+7}`, and quiescent vacua classification `{0, 5}`.
-/

namespace CollatzWave23.Wave26Theorems

open CollatzWave23.UCBReduction
open CollatzWave23.Wave24Portals

/-! ### Private Core Arithmetic Helpers -/

private theorem one_le_pow_pos (b k : Nat) (hb : b ≥ 1) : b ^ k ≥ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih hb
    omega

private theorem int_pow_pos (a : Int) (ha : a > 0) (n : Nat) : a ^ n > 0 := by
  induction n with
  | zero =>
    simp only [Int.pow_zero]
    omega
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem int_lt_of_mul_lt_mul_right {u v p : Int} (hp : p > 0) (h : u * p < v * p) :
    u < v := by
  by_cases hle : v ≤ u
  · have hnn : u - v ≥ 0 := by omega
    have hprod : (u - v) * p ≥ 0 := Int.mul_nonneg hnn (by omega)
    rw [Int.sub_mul] at hprod
    omega
  · omega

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

private theorem pow3_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_even (L : Nat) (hL : L ≥ 1) : 2 ^ L % 2 = 0 := by
  cases L with
  | zero => omega
  | succ L' =>
    rw [Nat.pow_succ]
    omega

private theorem nat_pow_le_pow_right {a b : Nat} (n : Nat) (hab : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem nat_pow_le_pow_exp {b m n : Nat} (hb : b ≥ 1) (hmn : m ≤ n) : b ^ m ≤ b ^ n := by
  have ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [hd, Nat.pow_add]
  have hd_pos : b ^ d ≥ 1 := one_le_pow_pos b d hb
  have hmul := Nat.mul_le_mul_left (b ^ m) hd_pos
  omega

private theorem pow2_double (w : Nat) : 2 ^ (w + w) = 4 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have h1 : (w + 1) + (w + 1) = (w + w) + 2 := by omega
    rw [h1, Nat.pow_add, ih, Nat.pow_succ]
    omega

private theorem int_natCast_pow (b n : Nat) : ((b : Int) ^ n) = ((b ^ n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    rfl

private theorem iterateN_collatzStep_pow2 (n : Nat) :
    iterateN collatzStep n (2 ^ n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateN_succ]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hev : 2 ^ (n + 1) % 2 = 0 := by omega
    rw [collatzStep_even _ hev]
    have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by omega
    rw [hdiv]
    exact ih

/-! ### Section 1: Wave 26-2 (`P_Adelic-I` Structured `{2,3}`-Unit Collapsing & `log_2(8/5)` Bracket) -/

theorem collapse_unit_ge2_l1 (u v : Nat) :
    -((3 : Int) ^ u * (2 : Int) ^ v) + (3 : Int) ^ u * (2 : Int) ^ (v + 1) =
      (3 : Int) ^ u * (2 : Int) ^ v := by
  rw [Int.pow_succ 2 v, ← Int.mul_assoc]
  omega

theorem collapse_unit_ge2_l2 (u v : Nat) :
    -((3 : Int) ^ u * (2 : Int) ^ v) + (3 : Int) ^ u * (2 : Int) ^ (v + 2) =
      (3 : Int) ^ (u + 1) * (2 : Int) ^ v := by
  have h1 : (3 : Int) ^ u * (2 : Int) ^ (v + 2) = ((3 : Int) ^ u * (2 : Int) ^ v) * 4 := by
    rw [Int.pow_succ 2 (v + 1), Int.pow_succ 2 v, ← Int.mul_assoc, ← Int.mul_assoc]
    omega
  have h2 : (3 : Int) ^ (u + 1) * (2 : Int) ^ v = ((3 : Int) ^ u * (2 : Int) ^ v) * 3 := by
    rw [Int.pow_succ 3 u, Int.mul_right_comm]
  rw [h1, h2]
  omega

theorem collapse_unit_eq1_l1 (u v : Nat) :
    -((3 : Int) ^ (u + 1) * (2 : Int) ^ v) + (3 : Int) ^ u * (2 : Int) ^ (v + 1) =
      -((3 : Int) ^ u * (2 : Int) ^ v) := by
  have h1 : (3 : Int) ^ (u + 1) * (2 : Int) ^ v = ((3 : Int) ^ u * (2 : Int) ^ v) * 3 := by
    rw [Int.pow_succ 3 u, Int.mul_right_comm]
  have h2 : (3 : Int) ^ u * (2 : Int) ^ (v + 1) = ((3 : Int) ^ u * (2 : Int) ^ v) * 2 := by
    rw [Int.pow_succ 2 v, ← Int.mul_assoc]
  rw [h1, h2]
  omega

theorem collapse_unit_eq1_l2 (u v : Nat) :
    -((3 : Int) ^ (u + 1) * (2 : Int) ^ v) + (3 : Int) ^ u * (2 : Int) ^ (v + 2) =
      (3 : Int) ^ u * (2 : Int) ^ v := by
  have h1 : (3 : Int) ^ (u + 1) * (2 : Int) ^ v = ((3 : Int) ^ u * (2 : Int) ^ v) * 3 := by
    rw [Int.pow_succ 3 u, Int.mul_right_comm]
  have h2 : (3 : Int) ^ u * (2 : Int) ^ (v + 2) = ((3 : Int) ^ u * (2 : Int) ^ v) * 4 := by
    rw [Int.pow_succ 2 (v + 1), Int.pow_succ 2 v, ← Int.mul_assoc, ← Int.mul_assoc]
    omega
  rw [h1, h2]
  omega

/-- Total odd steps $k = \sum k_j$ for a list of circuits `(k_j, l_j)`. -/
def circuitK : List (Nat × Nat) → Nat
  | [] => 0
  | (k_j, _) :: rest => k_j + circuitK rest

/-- Total halving steps $L = \sum (k_j + \ell_j)$ for a list of circuits `(k_j, l_j)`. -/
def circuitL : List (Nat × Nat) → Nat
  | [] => 0
  | (k_j, l_j) :: rest => (k_j + l_j) + circuitL rest

/-- Exact collapsed `{2,3}`-unit term count $T^*$ from Wave 26-2 Theorem 1. -/
def circuitTStar : List (Nat × Nat) → Nat
  | [] => 0
  | [(k_j, _)] => if k_j ≥ 2 then 2 else 1
  | (k_j, l_j) :: c :: rest =>
    (if k_j ≥ 2 ∧ l_j ≥ 3 then 2 else 1) + circuitTStar (c :: rest)

private theorem circuitK_le_circuitL (cs : List (Nat × Nat)) : circuitK cs ≤ circuitL cs := by
  induction cs with
  | nil => simp [circuitK, circuitL]
  | cons hd tl ih =>
    simp only [circuitK, circuitL]
    omega

theorem collapsed_term_count_le_min (cs : List (Nat × Nat))
    (hvalid : ∀ c ∈ cs, c.1 ≥ 1 ∧ c.2 ≥ 1) :
    circuitTStar cs ≤ circuitL cs - circuitK cs + 1 ∧ 2 * circuitTStar cs ≤ circuitL cs + 1 := by
  induction cs with
  | nil => simp [circuitTStar, circuitL, circuitK]
  | cons hd tl ih =>
    cases tl with
    | nil =>
      have hhd := hvalid hd (List.Mem.head [])
      simp only [circuitTStar, circuitL, circuitK, Nat.add_zero]
      split <;> omega
    | cons hd2 tl2 =>
      have hhd := hvalid hd (List.Mem.head _)
      have htl := ih (fun c hc => hvalid c (List.Mem.tail _ hc))
      have hge := circuitK_le_circuitL (hd2 :: tl2)
      have hT : circuitTStar (hd :: hd2 :: tl2) =
          (if hd.1 ≥ 2 ∧ hd.2 ≥ 3 then 2 else 1) + circuitTStar (hd2 :: tl2) := rfl
      have hL : circuitL (hd :: hd2 :: tl2) = (hd.1 + hd.2) + circuitL (hd2 :: tl2) := rfl
      have hK : circuitK (hd :: hd2 :: tl2) = hd.1 + circuitK (hd2 :: tl2) := rfl
      rw [hT, hL, hK]
      split <;> omega

theorem collapsed_term_count_le_k (cs : List (Nat × Nat))
    (hvalid : ∀ c ∈ cs, c.1 ≥ 1 ∧ c.2 ≥ 1) :
    circuitTStar cs ≤ circuitK cs := by
  induction cs with
  | nil => simp [circuitTStar, circuitK]
  | cons hd tl ih =>
    cases tl with
    | nil =>
      have hhd := hvalid hd (List.Mem.head [])
      simp only [circuitTStar, circuitK, Nat.add_zero]
      split <;> omega
    | cons hd2 tl2 =>
      have hhd := hvalid hd (List.Mem.head _)
      have htl := ih (fun c hc => hvalid c (List.Mem.tail _ hc))
      have hT : circuitTStar (hd :: hd2 :: tl2) =
          (if hd.1 ≥ 2 ∧ hd.2 ≥ 3 then 2 else 1) + circuitTStar (hd2 :: tl2) := rfl
      have hK : circuitK (hd :: hd2 :: tl2) = hd.1 + circuitK (hd2 :: tl2) := rfl
      rw [hT, hK]
      split <;> omega

/-- Exact integer rational bracket `40/59 < log_2(8/5) < 99/146` (`0.677966 < log_2(8/5) < 0.678082`),
    certifying the `0.678072` coefficient in Wave 26-2 Theorem 1 (`T* ≤ log_2(8/5) * k + 1`). -/
theorem log2_eight_fifths_bracket : 5 ^ 59 < 2 ^ 137 ∧ (2 ^ 113) ^ 3 < 5 ^ 146 := by decide

/-! ### Section 2: Wave 26-3 (`P_Adelic-U3*` Adelic-Carry Identity, Tight-Corridor Dichotomy & MSB Catastrophe) -/

/-- Partial Syracuse adelic-carry numerator $C_k = \sum_{j=0}^{k-1} a^{k-1-j} 2^{A_j}$. -/
def adelicCarry (a : Int) (e : Nat → Nat) : Nat → Int
  | 0 => 0
  | k + 1 => a * adelicCarry a e k + (2 : Int) ^ (sumPrefix e k)

theorem syracuse_adelic_carry_identity (a c : Int) (x : Nat → Int) (e : Nat → Nat) (k : Nat)
    (hstep : ∀ i, i < k → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    (2 : Int) ^ (sumPrefix e k) * x k = a ^ k * x 0 + c * adelicCarry a e k := by
  induction k with
  | zero =>
    simp [sumPrefix, adelicCarry, Int.pow_zero, Int.one_mul]
  | succ k ih =>
    have hih := ih (fun i hi => hstep i (by omega))
    have hs := hstep k (by omega)
    have hpow2 : (2 : Int) ^ (sumPrefix e (k + 1)) = (2 : Int) ^ (sumPrefix e k) * (2 : Int) ^ (e k) := by
      simp only [sumPrefix]
      exact int_pow_add 2 (sumPrefix e k) (e k)
    calc
      (2 : Int) ^ (sumPrefix e (k + 1)) * x (k + 1)
          = ((2 : Int) ^ (sumPrefix e k) * (2 : Int) ^ (e k)) * x (k + 1) := by rw [hpow2]
      _ = (2 : Int) ^ (sumPrefix e k) * ((2 : Int) ^ (e k) * x (k + 1)) := by rw [Int.mul_assoc]
      _ = (2 : Int) ^ (sumPrefix e k) * (a * x k + c) := by rw [hs]
      _ = (2 : Int) ^ (sumPrefix e k) * (a * x k) + (2 : Int) ^ (sumPrefix e k) * c := by
        rw [Int.mul_add]
      _ = a * ((2 : Int) ^ (sumPrefix e k) * x k) + c * (2 : Int) ^ (sumPrefix e k) := by
        rw [Int.mul_left_comm ((2 : Int) ^ (sumPrefix e k)) a (x k), Int.mul_comm ((2 : Int) ^ (sumPrefix e k)) c]
      _ = a * (a ^ k * x 0 + c * adelicCarry a e k) + c * (2 : Int) ^ (sumPrefix e k) := by
        rw [hih]
      _ = a * (a ^ k * x 0) + a * (c * adelicCarry a e k) + c * (2 : Int) ^ (sumPrefix e k) := by
        rw [Int.mul_add]
      _ = a ^ (k + 1) * x 0 + c * (a * adelicCarry a e k + (2 : Int) ^ (sumPrefix e k)) := by
        have hpa : a * (a ^ k * x 0) = a ^ (k + 1) * x 0 := by
          rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm a (a ^ k)]
        have hpc : a * (c * adelicCarry a e k) = c * (a * adelicCarry a e k) := by
          rw [Int.mul_left_comm]
        rw [hpa, hpc, Int.mul_add, Int.add_assoc]
      _ = a ^ (k + 1) * x 0 + c * adelicCarry a e (k + 1) := rfl

theorem adelicCarry_pos (a : Int) (e : Nat → Nat) (ha : a > 0) (k : Nat) (hk : k ≥ 1) :
    adelicCarry a e k > 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [adelicCarry, sumPrefix, Int.mul_zero, Int.zero_add, Int.pow_zero]
      omega
    | succ k' =>
      have hdef : adelicCarry a e (k' + 2) =
          a * adelicCarry a e (k' + 1) + (2 : Int) ^ (sumPrefix e (k' + 1)) := rfl
      rw [hdef]
      have hih : adelicCarry a e (k' + 1) > 0 := ih (by omega)
      have h1 : a * adelicCarry a e (k' + 1) > 0 := Int.mul_pos ha hih
      have h2 : (2 : Int) ^ (sumPrefix e (k' + 1)) > 0 := int_pow_pos 2 (by omega) _
      omega

theorem tight_corridor_pos_c (a c : Int) (k : Nat) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hc : c > 0) (hk : k ≥ 1) (hx0 : x 0 > 0) (hcyc : x k = x 0)
    (hstep : ∀ i, i < k → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    (2 : Int) ^ (sumPrefix e k) > a ^ k := by
  have hid := syracuse_adelic_carry_identity a c x e k hstep
  rw [hcyc] at hid
  have hC : adelicCarry a e k > 0 := adelicCarry_pos a e ha k hk
  have hcC : c * adelicCarry a e k > 0 := Int.mul_pos hc hC
  have hlt : a ^ k * x 0 < (2 : Int) ^ (sumPrefix e k) * x 0 := by omega
  exact int_lt_of_mul_lt_mul_right hx0 hlt

theorem tight_corridor_neg_c (a c : Int) (k : Nat) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hc : c < 0) (hk : k ≥ 1) (hx0 : x 0 > 0) (hcyc : x k = x 0)
    (hstep : ∀ i, i < k → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    (2 : Int) ^ (sumPrefix e k) < a ^ k := by
  have hid := syracuse_adelic_carry_identity a c x e k hstep
  rw [hcyc] at hid
  have hC : adelicCarry a e k > 0 := adelicCarry_pos a e ha k hk
  have hneg : (-c) * adelicCarry a e k > 0 := Int.mul_pos (by omega) hC
  rw [Int.neg_mul] at hneg
  have hlt : (2 : Int) ^ (sumPrefix e k) * x 0 < a ^ k * x 0 := by omega
  exact int_lt_of_mul_lt_mul_right hx0 hlt

/-- Unique MSB-overflow catastrophe seed $x_B^* = (2^{B+1} - 1)/3$ for odd $B \ge 1$. -/
def xStar (B : Nat) : Nat := (2 ^ (B + 1) - 1) / 3

theorem msb_catastrophe_plus_annihilates (B : Nat) (hodd : B % 2 = 1) :
    3 * xStar B + 1 = 2 ^ (B + 1) := by
  unfold xStar
  have hev : (B + 1) % 2 = 0 := by omega
  have hmod3 : 2 ^ (B + 1) % 3 = 1 := by
    rw [pow2_mod_3 (B + 1), if_pos hev]
  have hpos : 2 ^ (B + 1) ≥ 1 := one_le_pow_pos 2 (B + 1) (by decide)
  omega

theorem msb_catastrophe_annihilates_to_one (B : Nat) (hodd : B % 2 = 1) :
    iterateN collatzStep (B + 1) (3 * xStar B + 1) = 1 := by
  rw [msb_catastrophe_plus_annihilates B hodd]
  exact iterateN_collatzStep_pow2 (B + 1)

theorem msb_catastrophe_minus_mersenne (B : Nat) (hodd : B % 2 = 1) :
    3 * xStar B - 1 = 2 * (2 ^ B - 1) := by
  have hplus := msb_catastrophe_plus_annihilates B hodd
  have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 2 ^ B ≥ 1 := one_le_pow_pos 2 B (by decide)
  omega

theorem msb_catastrophe_mod_four (B : Nat) (hodd : B % 2 = 1) (hB : B ≥ 3) :
    xStar B % 4 = 1 := by
  have hplus := msb_catastrophe_plus_annihilates B hodd
  have hsplit : B + 1 = (B - 1) + 2 := by omega
  have hdiv4 : 2 ^ (B + 1) % 4 = 0 := by
    rw [hsplit, Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]
    omega
  omega

/-! ### Section 3: Wave 26-4 (Half I Rotational Hump Sieve & Universal Minimal-Deficit Cap) -/

theorem walk_sandwich_lower (a c : Int) (r : Nat) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hc : c > 0) (hr : r ≥ 1)
    (hstep : ∀ i, i < r → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    (2 : Int) ^ (sumPrefix e r) * x r > a ^ r * x 0 := by
  have hid := syracuse_adelic_carry_identity a c x e r hstep
  have hC : adelicCarry a e r > 0 := adelicCarry_pos a e ha r hr
  have hcC : c * adelicCarry a e r > 0 := Int.mul_pos hc hC
  omega

theorem forward_dual_ballot_from_xmax (a c : Int) (r : Nat) (x : Nat → Int) (e : Nat → Nat)
    (ha : a > 0) (hc : c > 0) (hr : r ≥ 1) (hx0 : x 0 > 0) (hmax : x r ≤ x 0)
    (hstep : ∀ i, i < r → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    (2 : Int) ^ (sumPrefix e r) > a ^ r := by
  have hlow := walk_sandwich_lower a c r x e ha hc hr hstep
  have h2pos : (2 : Int) ^ (sumPrefix e r) > 0 := int_pow_pos 2 (by omega) _
  have hdiff : (2 : Int) ^ (sumPrefix e r) * (x 0 - x r) ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub] at hdiff
  have hlt : a ^ r * x 0 < (2 : Int) ^ (sumPrefix e r) * x 0 := by omega
  exact int_lt_of_mul_lt_mul_right hx0 hlt

theorem hump_term_le_pow4 (S w d : Nat) (hw : w ≤ S) (hd : d ≤ w) :
    3 ^ (S - w) * 2 ^ (w + d) ≤ 4 ^ S := by
  have h1 : 3 ^ (S - w) ≤ 4 ^ (S - w) := nat_pow_le_pow_right (S - w) (by decide)
  have h2 : 2 ^ (w + d) ≤ 2 ^ (w + w) := nat_pow_le_pow_exp (by decide) (by omega)
  rw [pow2_double w] at h2
  have h3 : 3 ^ (S - w) * 2 ^ (w + d) ≤ 4 ^ (S - w) * 4 ^ w := Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add, Nat.sub_add_cancel hw] at h3
  exact h3

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

private theorem listSum_le_length_mul (B : Nat) (l : List Nat) (h : ∀ t ∈ l, t ≤ B) :
    listSum l ≤ l.length * B := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    have hx := h x (List.Mem.head xs)
    have hxs := ih (fun t ht => h t (List.Mem.tail x ht))
    simp only [listSum, List.length_cons, Nat.succ_mul]
    omega

theorem hump_tail_mass_bound (S : Nat) (terms : List Nat)
    (hlen : terms.length ≤ S + 1) (hterm : ∀ t ∈ terms, t ≤ 4 ^ S) :
    listSum terms ≤ (S + 1) * 4 ^ S := by
  have h1 := listSum_le_length_mul (4 ^ S) terms hterm
  have h2 := Nat.mul_le_mul_right (4 ^ S) hlen
  exact Nat.le_trans h1 h2

theorem universal_minimal_deficit_cap (K r x0 F : Nat) (hr : r ≥ 1)
    (hdef : 2 ^ (K + r) > 3 ^ K)
    (hF1 : (2 ^ (K + r) - 3 ^ K) * (x0 + 1) ≤ F)
    (hF2 : 2 * F < (r - 1) * 3 ^ K + 2 ^ (K + r)) :
    (2 * x0 + 1) * (2 ^ (K + r) - 3 ^ K) < r * 3 ^ K := by
  have hlhs : 2 * ((2 ^ (K + r) - 3 ^ K) * (x0 + 1)) =
      (2 * x0 + 1) * (2 ^ (K + r) - 3 ^ K) + (2 ^ (K + r) - 3 ^ K) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.one_mul,
      Nat.mul_comm (2 ^ (K + r) - 3 ^ K) x0, ← Nat.mul_assoc]
    omega
  have hr_mul : r * 3 ^ K = (r - 1) * 3 ^ K + 3 ^ K := by
    have hr1 : r = (r - 1) + 1 := by omega
    calc
      r * 3 ^ K = ((r - 1) + 1) * 3 ^ K := congrArg (· * 3 ^ K) hr1
      _ = (r - 1) * 3 ^ K + 3 ^ K := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Section 4: Wave 26-5 (Half II Solenoid Critical Zero & Proper-Subshift Perron Gap) -/

theorem perron_poly_1free_M2_factor (L : Int) :
    L ^ 3 - L ^ 2 - 3 * L - 9 = (L - 3) * (L ^ 2 + 2 * L + 3) := by
  have h3 : L ^ 3 = L * L * L := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h2 : L ^ 2 = L * L := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [h3, h2, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have hlll : L * (L * L) = L * L * L := by rw [Int.mul_assoc]
  have h2l : L * (2 * L) = 2 * (L * L) := by rw [Int.mul_left_comm]
  have h3l : 3 * (2 * L) = 6 * L := by omega
  rw [hlll, h2l, h3l]
  omega

theorem perron_poly_1free_M2_unique_root (L : Int) :
    L ^ 3 * (4 - L) = 3 ^ 3 ↔ L = 3 := by
  constructor
  · intro heq
    have h4 : L ^ 3 * (4 - L) = 4 * (L * L * L) - L * L * L * L := by
      have h3 : L ^ 3 = L * L * L := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [h3, Int.mul_sub, Int.mul_comm (L * L * L) 4]
    have hfac : (L - 3) * (L - 3) * ((L + 1) * (L + 1) + 2) =
        L * L * L * L - 4 * (L * L * L) + 27 := by
      have ha : (L - 3) * (L - 3) = L * L - 6 * L + 9 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have hb : (L + 1) * (L + 1) + 2 = L * L + 2 * L + 3 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      rw [ha, hb, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have p4 : L * L * (L * L) = L * L * L * L := by rw [← Int.mul_assoc]
      have p3a : L * L * (2 * L) = 2 * (L * L * L) := by
        rw [Int.mul_left_comm (L * L) 2 L]
      have p3b : 6 * L * (L * L) = 6 * (L * L * L) := by
        rw [Int.mul_assoc 6 L (L * L), ← Int.mul_assoc L L L]
      have p2b : 6 * L * (2 * L) = 12 * (L * L) := by
        calc
          6 * L * (2 * L) = 2 * (6 * L * L) := by rw [Int.mul_left_comm (6 * L) 2 L]
          _ = 2 * (6 * (L * L)) := by rw [Int.mul_assoc 6 L L]
          _ = (2 * 6) * (L * L) := by rw [← Int.mul_assoc 2 6 (L * L)]
          _ = 12 * (L * L) := rfl
      rw [p4, p3a, p3b, p2b]
      omega
    have hzero : (L - 3) * (L - 3) * ((L + 1) * (L + 1) + 2) = 0 := by
      have h27 : (3 : Int) ^ 3 = 27 := rfl
      omega
    have hquad_pos : (L + 1) * (L + 1) + 2 > 0 := by
      by_cases hsign : L + 1 ≥ 0
      · have := Int.mul_nonneg hsign hsign
        omega
      · have hneg : -(L + 1) > 0 := by omega
        have := Int.mul_pos hneg hneg
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
        omega
    by_cases hL : L = 3
    · exact hL
    · exfalso
      have hsq_pos : (L - 3) * (L - 3) > 0 := by
        by_cases hsign : L - 3 > 0
        · exact Int.mul_pos hsign hsign
        · have hneg : -(L - 3) > 0 := by omega
          have := Int.mul_pos hneg hneg
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
          exact this
      have hprod_pos := Int.mul_pos hsq_pos hquad_pos
      omega
  · rintro rfl
    decide

/-- Exact `Ber(3/4)` critical moment: `P(k_j ≥ 8) = (3/4)^7 = 2187/16384`. -/
theorem ber34_prob_k_ge_8 : 3 ^ 7 = 2187 ∧ 4 ^ 7 = 16384 := by decide

/-- Exact `Ber(3/4)` wave-minima density `(3/4)^2 (1/4) = 9/64` and per-odd-step density `3/16`. -/
theorem ber34_wave_minima_density :
    3 ^ 2 * 1 = 9 ∧ 4 ^ 2 * 4 = 64 ∧ 9 * 4 = 3 * 12 ∧ 64 * 3 = 16 * 12 := by decide

/-- Exact integer certificate for `H_2(3/4) = 2 - (3/4) log_2(3) < 1` (`⇔ 3^3 > 2^4`). -/
theorem h2_three_quarters_lt_one : 3 ^ 3 > 2 ^ 4 := by decide

/-- Exact integer bracket `4/5 < H_2(3/4) < 13/16` (`0.8000 < H_2(3/4) < 0.8125`). -/
theorem h2_three_quarters_tight_bracket : 3 ^ 5 < 2 ^ 8 ∧ 3 ^ 12 > 2 ^ 19 := by decide

/-- Exact integer certificate for the `00`-free deficit `5/2 - (3/2) log_2(3) > 0` at `ρ = 3/4`. -/
theorem subshift_00_free_deficit_pos : 3 ^ 3 < 2 ^ 5 := by decide

/-! ### Section 5: Wave 26-6 (Portal U7 Base-6 CA, Zero-Carry Radius-1, `gcd(2^L - 3^k, 6) = 1`, Stationary Chain) -/

theorem base2a_mul_zero_carry (a d_i d_prev : Nat) (hi : d_i < 2 * a) (hprev : d_prev < 2 * a) :
    a * (d_i % 2) + d_prev / 2 < 2 * a := by
  have hmod : d_i % 2 = 0 ∨ d_i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; omega
  · rw [h1]; omega

theorem base2a_odd_boundary_zero_carry (a : Nat) (c : Int)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1) (hbound : -(a : Int) ≤ c ∧ c < (a : Int)) :
    0 ≤ (a : Int) + c ∧ (a : Int) + c < 2 * (a : Int) ∧ ((a : Int) + c) % 2 = 0 := by
  omega

theorem base2a_odd_step_zero_carry_bulk (a : Nat) (c q d0 : Int)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1)
    (hbound : -(a : Int) ≤ c ∧ c < (a : Int))
    (hd0_odd : d0 % 2 = 1) :
    let B : Int := 2 * (a : Int)
    let x : Int := B * q + d0
    let m : Int := (a : Int) * q + d0 / 2
    let d0' : Int := ((a : Int) + c) / 2 + (a : Int) * (m % 2)
    ((a : Int) * x + c) / 2 = d0' + B * (m / 2) ∧ 0 ≤ d0' ∧ d0' < B := by
  dsimp only
  have hdiv_ac : 2 * (((a : Int) + c) / 2) = (a : Int) + c := by omega
  have hd0 : d0 = 2 * (d0 / 2) + 1 := by omega
  have hm : (a : Int) * q + d0 / 2 =
      2 * (((a : Int) * q + d0 / 2) / 2) + (((a : Int) * q + d0 / 2) % 2) := by
    omega
  have hstep1 : (a : Int) * (2 * (a : Int) * q + (2 * (d0 / 2) + 1)) + c =
      (a : Int) * (2 * ((a : Int) * q + d0 / 2)) + ((a : Int) + c) := by
    rw [Int.mul_add (a : Int), Int.mul_add (a : Int), Int.mul_one,
      Int.mul_add 2 ((a : Int) * q) (d0 / 2), Int.mul_add (a : Int),
      Int.mul_assoc 2 (a : Int) q]
    omega
  have hnum : (a : Int) * (2 * (a : Int) * q + d0) + c =
      2 * ((((a : Int) + c) / 2 + (a : Int) * (((a : Int) * q + d0 / 2) % 2)) +
        2 * (a : Int) * (((a : Int) * q + d0 / 2) / 2)) := by
    calc
      (a : Int) * (2 * (a : Int) * q + d0) + c
          = (a : Int) * (2 * (a : Int) * q + (2 * (d0 / 2) + 1)) + c := by rw [← hd0]
      _ = (a : Int) * (2 * ((a : Int) * q + d0 / 2)) + ((a : Int) + c) := hstep1
      _ = 2 * ((a : Int) * ((a : Int) * q + d0 / 2)) + 2 * (((a : Int) + c) / 2) := by
        rw [Int.mul_left_comm (a : Int) 2 ((a : Int) * q + d0 / 2)]
        conv => lhs; rhs; rw [← hdiv_ac]
      _ = 2 * (((a : Int) + c) / 2 + (a : Int) * ((a : Int) * q + d0 / 2)) := by
        rw [Int.mul_add]; omega
      _ = 2 * (((a : Int) + c) / 2 +
            (a : Int) * (2 * (((a : Int) * q + d0 / 2) / 2) + (((a : Int) * q + d0 / 2) % 2))) := by
        rw [← hm]
      _ = 2 * ((((a : Int) + c) / 2 + (a : Int) * (((a : Int) * q + d0 / 2) % 2)) +
            2 * (a : Int) * (((a : Int) * q + d0 / 2) / 2)) := by
        rw [Int.mul_add (a : Int), Int.mul_left_comm (a : Int) 2, ← Int.mul_assoc 2 (a : Int)]
        omega
  have hmod_m : ((a : Int) * q + d0 / 2) % 2 = 0 ∨ ((a : Int) * q + d0 / 2) % 2 = 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rcases hmod_m with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  · rcases hmod_m with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

theorem gcd_pow2_sub_pow3_six (L k : Nat) (hL : L ≥ 1) (hk : k ≥ 1) :
    Nat.gcd (Int.natAbs ((2 : Int) ^ L - (3 : Int) ^ k)) 6 = 1 := by
  have h2c : (2 : Int) ^ L = ((2 ^ L : Nat) : Int) := int_natCast_pow 2 L
  have h3c : (3 : Int) ^ k = ((3 ^ k : Nat) : Int) := int_natCast_pow 3 k
  have h2ev : 2 ^ L % 2 = 0 := pow2_even L hL
  have h3od : 3 ^ k % 2 = 1 := pow3_odd k
  have h2m3 : 2 ^ L % 3 ≠ 0 := by
    have hp := pow2_mod_3 L
    split at hp <;> omega
  have h3m3 : 3 ^ k % 3 = 0 := pow3_mod_3 k hk
  have hn_props : Int.natAbs ((2 : Int) ^ L - (3 : Int) ^ k) % 2 = 1 ∧
      Int.natAbs ((2 : Int) ^ L - (3 : Int) ^ k) % 3 ≠ 0 := by
    rw [h2c, h3c]
    by_cases hge : 2 ^ L ≥ 3 ^ k
    · have hval : Int.natAbs (((2 ^ L : Nat) : Int) - ((3 ^ k : Nat) : Int)) = 2 ^ L - 3 ^ k := by
        omega
      rw [hval]
      omega
    · have hval : Int.natAbs (((2 ^ L : Nat) : Int) - ((3 ^ k : Nat) : Int)) = 3 ^ k - 2 ^ L := by
        omega
      rw [hval]
      omega
  generalize Int.natAbs ((2 : Int) ^ L - (3 : Int) ^ k) = n at hn_props ⊢
  have hg6 : Nat.gcd n 6 ∣ 6 := Nat.gcd_dvd_right n 6
  have hgn : Nat.gcd n 6 ∣ n := Nat.gcd_dvd_left n 6
  have hgle : Nat.gcd n 6 ≤ 6 := Nat.le_of_dvd (by decide) hg6
  have hgpos : Nat.gcd n 6 ≥ 1 := by
    cases hg : Nat.gcd n 6 with
    | zero =>
      rw [hg] at hg6
      rcases hg6 with ⟨q, hq⟩
      simp at hq
    | succ _ => omega
  have hne2 : Nat.gcd n 6 ≠ 2 := by
    intro h2; rw [h2] at hgn; rcases hgn with ⟨q, hq⟩; omega
  have hne3 : Nat.gcd n 6 ≠ 3 := by
    intro h3; rw [h3] at hgn; rcases hgn with ⟨q, hq⟩; omega
  have hne4 : Nat.gcd n 6 ≠ 4 := by
    intro h4; rw [h4] at hg6; rcases hg6 with ⟨q, hq⟩; omega
  have hne5 : Nat.gcd n 6 ≠ 5 := by
    intro h5; rw [h5] at hg6; rcases hg6 with ⟨q, hq⟩; omega
  have hne6 : Nat.gcd n 6 ≠ 6 := by
    intro h6; rw [h6] at hgn; rcases hgn with ⟨q, hq⟩; omega
  omega

/-- Terras map `T_{a,c}(x)` on `Nat` for odd `a, c`. -/
def terrasNat (a c x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (a * x + c) / 2

/-- Exact 1-step Base-6 boundary transition count (`2 * P_{a,c}(j | i)`) over `x mod 12`. -/
def markovCount6 (a c i j : Nat) : Nat :=
  (if terrasNat a c i % 6 == j then 1 else 0) +
  (if terrasNat a c (i + 6) % 6 == j then 1 else 0)

/-- Exact stationary distribution `(1/6, 1/3, 1/6, 1/3)` (scaled by 6 to `(1, 2, 1, 2)`) of the
    Base-6 boundary Markov chain for `3n+1` on `{1, 2, 4, 5}`, with odd density `1/2`. -/
theorem base6_boundary_markov_stationary :
    (1 * markovCount6 3 1 1 1 + 2 * markovCount6 3 1 2 1 +
      1 * markovCount6 3 1 4 1 + 2 * markovCount6 3 1 5 1 = 2 * 1) ∧
    (1 * markovCount6 3 1 1 2 + 2 * markovCount6 3 1 2 2 +
      1 * markovCount6 3 1 4 2 + 2 * markovCount6 3 1 5 2 = 2 * 2) ∧
    (1 * markovCount6 3 1 1 4 + 2 * markovCount6 3 1 2 4 +
      1 * markovCount6 3 1 4 4 + 2 * markovCount6 3 1 5 4 = 2 * 1) ∧
    (1 * markovCount6 3 1 1 5 + 2 * markovCount6 3 1 2 5 +
      1 * markovCount6 3 1 4 5 + 2 * markovCount6 3 1 5 5 = 2 * 2) ∧
    (1 + 2 = 3 ∧ 1 + 2 + 1 + 2 = 6) := by decide

/-- Obstruction U7-C: Exact 1-step Base-6 boundary Markov matrix identicality `P_{3,+1} = P_{3,+7}`. -/
theorem base6_boundary_markov_p1_eq_p7 :
    ∀ i : Fin 6, ∀ j : Fin 6, markovCount6 3 1 i.val j.val = markovCount6 3 7 i.val j.val := by
  decide

/-- Obstruction U7-A: `0` and `5` are the unique homogeneous quiescent vacua of the Base-6 bulk CA. -/
theorem base6_quiescent_vacua :
    ∀ d : Fin 6,
      ((d.val / 2 + 3 * (d.val % 2) = d.val) ∧
       ((3 * (d.val % 2) + d.val / 2) / 2 + 3 * ((d.val + d.val / 2) % 2) = d.val)) ↔
      (d.val = 0 ∨ d.val = 5) := by
  decide

end CollatzWave23.Wave26Theorems
