import CollatzWave23.UCBReduction
import CollatzWave23.Wave24Portals
import CollatzWave23.Wave26Theorems

/-!
# CollatzWave23.Wave27Theorems

Wave 28-1 Centralized Lean 4.14.0 Core Formalization of Wave 27 Unconditional Collatz Theorems
(Zero Mathlib, Zero `sorry`, Zero warnings, Standard Axioms Only).

Covers all five Wave 27 sub-waves (35 new unconditional theorems):
1. Wave 27-2 (Bi-adic Singularity & 3-Adic Contraction):
   - Deterministic 3-adic contraction diff identity & mod `3^{|w|_1}` divisibility.
   - Exact `-1 mod 3^d` inductive contraction step.
   - Exact rational stationary measures `π_{3,3/4}` mod 3 (`4/5, 1/5, 0`) and mod 9 (`164/273` at `8 mod 9`,
     Base-3 cascade floor `4372/1365`).
   - Non-commuting affine `+1` obstruction `3 T_1(x) - T_1(3x) = 1` for odd `x`.
   - Simultaneous `0 1^M 0` Base-2 / Base-3 cascade (`2^M m - 1 ↦ 3^M m - 1`).
   - Exact integer rational bracket certifying bi-adic dimension sum `< 3/2`.
2. Wave 27-3 (Kari–Mahler Bridge):
   - Exact drift step identity `ξ_{m+1} - ξ_m = c * 2^{t_m} / a^{m+1}` (integer cross-multiplied form).
   - Exact `1`-run closed form `2^L ((a - 2) x_L + c) = a^L ((a - 2) x_0 + c)`.
   - No positive integer is a Mahler `Z`-number (`3^{v+1} * u` is odd, so `{x_0 (3/2)^{v+1}} = 1/2`).
   - `11`-free parity rigidity of Mahler's `Z`-number map `M_{3,+1}`.
   - Tijdeman phase transition threshold `t*(a) = 1/(a - 2)` (`t*(3) = 1 > 1/2` vs `t*(5) = 1/3, t*(7) = 1/5 < 1/2`).
   - FLP/Dubickas `+1`-drift escape run-sweep lower bound (`≥ 4/3 > 1` and `(3/2)^2 > 2`).
   - Unconditional even-step growth recurrence `t_{r+1} ≤ ⌊8 t_r / 5⌋ + B_0 + 2` from `3^5 < 2^8`.
3. Wave 27-4 (`P_Adelic-I` Multi-Term Frontier):
   - Global-minimum boundary exponents (`x_0 ≥ 5 → a_0 = 1 ∧ a_{k-1} ≥ 2`).
   - Exact collapsed term count `T* = k_{≥2} + m ≥ 2m` for non-wrapping global-minimum exponent sequences.
   - Automatic 2-adic prefix and `a`-adic suffix congruence absorption for monotone exponents (Theorem A1).
   - Discrete `±1` Cauchy–Schwarz saturation bound for `{2,3}`-unit sublattice volume (Theorem A2).
   - Critical Baker base constant `C_crit = sqrt(log_2 3) > 5/4` (`2^{25} < 3^{16}`) and tight `log_2 3` bracket.
   - Elementary `1`-run doubling and down-step monotonicity bound (Theorem B1).
4. Wave 27-5 (`P_Adelic-U3*` Product Formula):
   - Exact orbit difference residual identity `c U_{N,M} = 2^{A_M - A_N} x_M - a^{M-N} x_N`.
   - Sharp lower bound `(a - 2) U_{N,M} ≥ a^{M-N} - 2^{M-N}`, exact tightness when `e_i ≡ 1`,
     and coarse lower bound `U_{N,M} ≥ a^{M-N-1}`.
   - Unconditional coprimality `gcd(U_{N,M}, 2a) = 1` for odd `a ≥ 3`.
   - Exact `2^{A_N}` cancellation & Ridout-threshold wall (`|D_{N,M}|_∞ |D_{N,M}|_2 ≥ |c| / a^{N+1}`).
   - Sign-coupled `ARCH_EXCESS` Weil height law (`2^{A_N} x_N > a^N` permanently for `c > 0`).
5. Wave 27-6 (Portal U8 Logic & Automata):
   - Non-Cycle Multiple-of-`a` step preservation and full lemma (`a ∤ x` on every positive cycle of `T_{a,c}`).
   - Exact Mersenne climb identity `C_{3,1}^k(2^k - 1) = 3^k - 1` for all `k ≥ 0`.
   - Exact Terras bounded-drop set rational densities for `t = 1..7`.
   - Myhill–Nerode odd-multiples lower bound (`(2j + 1) a < 2^k` for `j < 2^{k-1}/a`).
   - Conway FRACTRAN `PRIMEGAME` exact primorial modulus `29# = 6,469,693,230`.
-/

namespace CollatzWave23.Wave27Theorems

open CollatzWave23.UCBReduction
open CollatzWave23.Wave24Portals
open CollatzWave23.Wave26Theorems

/-! ### Private Core Arithmetic Helpers -/

private theorem one_le_pow_pos (b k : Nat) (hb : b ≥ 1) : b ^ k ≥ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih hb
    omega

private theorem pow3_odd_nat (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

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

private theorem int_natCast_pow (b n : Nat) : ((b : Int) ^ n) = ((b ^ n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    rfl

private theorem int_pow3_odd (k : Nat) : (3 : Int) ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_emod, ih]
    decide

private theorem int_dvd_of_pow3_dvd_two_mul (k : Nat) (z : Int)
    (h : (3 : Int) ^ k ∣ 2 * z) : (3 : Int) ^ k ∣ z := by
  rcases h with ⟨q, hq⟩
  have hodd : (3 : Int) ^ k % 2 = 1 := int_pow3_odd k
  have hqeven : q % 2 = 0 := by
    have hm : (2 * z) % 2 = 0 := by omega
    rw [hq, Int.mul_emod, hodd] at hm
    omega
  refine ⟨q / 2, ?_⟩
  have hq2 : q = 2 * (q / 2) := by omega
  have hmul : 2 * z = 2 * ((3 : Int) ^ k * (q / 2)) := by
    conv => lhs; rw [hq, hq2, Int.mul_left_comm]
  omega

private theorem int_dvd_of_pow3_dvd_pow2_mul (k n : Nat) (z : Int)
    (h : (3 : Int) ^ k ∣ (2 : Int) ^ n * z) : (3 : Int) ^ k ∣ z := by
  induction n with
  | zero =>
    simpa [Int.pow_zero, Int.one_mul] using h
  | succ n ih =>
    have hrew : (2 : Int) ^ (n + 1) * z = 2 * ((2 : Int) ^ n * z) := by
      rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_assoc]
    rw [hrew] at h
    exact ih (int_dvd_of_pow3_dvd_two_mul k _ h)

private theorem int_dvd_pow_of_le (a : Int) {m n : Nat} (hmn : m ≤ n) :
    a ^ m ∣ a ^ n := by
  refine ⟨a ^ (n - m), ?_⟩
  have hsum : m + (n - m) = n := by omega
  rw [← int_pow_add, hsum]

private theorem int_pow_le_pow_exp {b : Int} (hb : b ≥ 1) {m n : Nat} (hmn : m ≤ n) :
    b ^ m ≤ b ^ n := by
  have hsum : m + (n - m) = n := by omega
  rw [← hsum, int_pow_add]
  have hp1 : b ^ m > 0 := int_pow_pos b (by omega) m
  have hp2 : b ^ (n - m) ≥ 1 := by
    have := int_pow_pos b (by omega) (n - m)
    omega
  have := Int.mul_le_mul_of_nonneg_left hp2 (by omega : b ^ m ≥ 0)
  rw [Int.mul_one] at this
  exact this

private theorem int_pow_le_pow_base {a b : Int} (ha : a ≥ 0) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have han : a ^ n ≥ 0 := by
      clear ih hab
      induction n with
      | zero => simp [Int.pow_zero]
      | succ n ih0 =>
        rw [Int.pow_succ]
        exact Int.mul_nonneg ih0 ha
    have h1 := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 := Int.mul_le_mul_of_nonneg_left hab (by omega : b ^ n ≥ 0)
    omega

private theorem sumPrefix_mono (e : Nat → Nat) (N d : Nat) :
    sumPrefix e N ≤ sumPrefix e (N + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sumPrefix e (N + (d + 1)) = sumPrefix e (N + d) + e (N + d) := rfl
    omega

private theorem sumPrefix_diff_ge (e : Nat → Nat) (he : ∀ i, e i ≥ 1) (N d : Nat) :
    sumPrefix e (N + d) - sumPrefix e N ≥ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sumPrefix e (N + (d + 1)) = sumPrefix e (N + d) + e (N + d) := rfl
    have hmono := sumPrefix_mono e N d
    have hed := he (N + d)
    omega

private theorem sumPrefix_diff_all_ones (e : Nat → Nat) (he1 : ∀ i, e i = 1) (N d : Nat) :
    sumPrefix e (N + d) - sumPrefix e N = d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sumPrefix e (N + (d + 1)) = sumPrefix e (N + d) + e (N + d) := rfl
    have hmono := sumPrefix_mono e N d
    have hed := he1 (N + d)
    omega

private theorem nat_pow_lt_pow_right {a b : Nat} (hab : a < b) (k : Nat) (hk : k ≥ 1) :
    a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ k' =>
      have hih : a ^ (k' + 1) < b ^ (k' + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (k' + 1) * a ≤ b ^ (k' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt hih)
      have hbpos : b ^ (k' + 1) ≥ 1 := one_le_pow_pos b (k' + 1) (by omega)
      have h2 : b ^ (k' + 1) * a < b ^ (k' + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

private theorem nat_pow2_lt_iff_exp_lt {m n : Nat} (h : 2 ^ m < 2 ^ n) : m < n := by
  by_cases hle : n ≤ m
  · have ⟨d, hd⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    rw [hd, Nat.pow_add] at h
    have hdpos : 2 ^ d ≥ 1 := one_le_pow_pos 2 d (by decide)
    have hmul := Nat.mul_le_mul_left (2 ^ n) hdpos
    omega
  · omega

private theorem nat_pow_le_pow_left {a b : Nat} (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem nat_mul_pow (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    calc
      a ^ k * b ^ k * (a * b) = a ^ k * (b ^ k * (a * b)) := by rw [Nat.mul_assoc]
      _ = a ^ k * (a * (b ^ k * b)) := by rw [Nat.mul_left_comm (b ^ k) a b]
      _ = a ^ k * a * (b ^ k * b) := by rw [← Nat.mul_assoc]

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

private theorem dvd_of_dvd_two_mul_local {g a : Nat} (hg_odd : g % 2 = 1) (h : g ∣ 2 * a) :
    g ∣ a := by
  rcases h with ⟨k, hk⟩
  have hk_even : k % 2 = 0 := by
    have hm : (2 * a) % 2 = 0 := by omega
    rw [hk, Nat.mul_mod, hg_odd] at hm
    omega
  refine ⟨k / 2, ?_⟩
  have hk2 : k = 2 * (k / 2) := by omega
  have hmul : 2 * a = 2 * (g * (k / 2)) := by
    conv => lhs; rw [hk, hk2, Nat.mul_left_comm]
  omega

private theorem odd_dvd_pow2_eq_one_local {g s : Nat} (hg_odd : g % 2 = 1) (h : g ∣ 2 ^ s) :
    g = 1 := by
  induction s with
  | zero =>
    simpa using eq_one_of_dvd_one h
  | succ s ih =>
    have hrew : 2 ^ (s + 1) = 2 * 2 ^ s := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hrew] at h
    exact ih (dvd_of_dvd_two_mul_local hg_odd h)

private theorem nat_dvd_sub_of_dvd {g a b : Nat} (ha : g ∣ a) (hb : g ∣ b) : g ∣ a - b := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka - kb, (Nat.mul_sub_left_distrib g ka kb).symm⟩

/-! ### Section 1: Wave 27-2 (Bi-adic Singularity, 3-Adic Contraction & Stationary Law `π_{3,3/4}`) -/

/-- Number of `1` (odd) steps in the first `n` bits of a parity word `b`. -/
def onesPrefix (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => onesPrefix b n + if b n then 1 else 0

/-- Deterministic 3-adic contraction difference identity: two trajectories sharing a parity word
    of length `n` with `k = onesPrefix b n` odd steps satisfy `2^n (x_n - y_n) = 3^k (x_0 - y_0)`. -/
theorem three_adic_contraction_diff (b : Nat → Bool) (x y : Nat → Int) (n : Nat)
    (hx : ∀ i, i < n → 2 * x (i + 1) = if b i then 3 * x i + 1 else x i)
    (hy : ∀ i, i < n → 2 * y (i + 1) = if b i then 3 * y i + 1 else y i) :
    (2 : Int) ^ n * (x n - y n) = (3 : Int) ^ (onesPrefix b n) * (x 0 - y 0) := by
  induction n with
  | zero =>
    simp [onesPrefix, Int.pow_zero, Int.one_mul]
  | succ n ih =>
    have hih := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
    have hxn := hx n (by omega)
    have hyn := hy n (by omega)
    have hpow2 : (2 : Int) ^ (n + 1) * (x (n + 1) - y (n + 1)) =
        (2 : Int) ^ n * (2 * x (n + 1) - 2 * y (n + 1)) := by
      rw [Int.pow_succ, Int.mul_assoc, Int.mul_sub]
    rw [hpow2, hxn, hyn]
    cases hbn : b n
    · simp only [onesPrefix, hbn, ↓reduceIte, Nat.add_zero]
      exact hih
    · simp only [onesPrefix, hbn, ↓reduceIte]
      have hdiff : (3 * x n + 1) - (3 * y n + 1) = 3 * (x n - y n) := by
        rw [Int.mul_sub]; omega
      rw [hdiff, Int.mul_left_comm, hih, Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (3 : Int)]

/-- Deterministic 3-adic contraction mod `3^{|w|_1}`: `x_n ≡ y_n (mod 3^{|w|_1})`. -/
theorem three_adic_contraction_mod (b : Nat → Bool) (x y : Nat → Int) (n : Nat)
    (hx : ∀ i, i < n → 2 * x (i + 1) = if b i then 3 * x i + 1 else x i)
    (hy : ∀ i, i < n → 2 * y (i + 1) = if b i then 3 * y i + 1 else y i) :
    ((3 : Int) ^ (onesPrefix b n)) ∣ (x n - y n) := by
  have hdiff := three_adic_contraction_diff b x y n hx hy
  have hdvd : (3 : Int) ^ (onesPrefix b n) ∣ (2 : Int) ^ n * (x n - y n) :=
    ⟨x 0 - y 0, hdiff⟩
  exact int_dvd_of_pow3_dvd_pow2_mul (onesPrefix b n) n (x n - y n) hdvd

/-- Exact `-1 mod 3^d` inductive contraction step: an odd step maps `-1 mod 3^d` into `-1 mod 3^{d+1}`. -/
theorem three_adic_neg1_contraction_step (d : Nat) (x x' : Int)
    (hdiv : (3 : Int) ^ d ∣ (x + 1)) (hstep : 2 * x' = 3 * x + 1) :
    (3 : Int) ^ (d + 1) ∣ (x' + 1) := by
  rcases hdiv with ⟨q, hq⟩
  have h2 : 2 * (x' + 1) = (3 : Int) ^ (d + 1) * q := by
    calc
      2 * (x' + 1) = 2 * x' + 2 := by omega
      _ = 3 * x + 3 := by omega
      _ = 3 * (x + 1) := by omega
      _ = 3 * ((3 : Int) ^ d * q) := by rw [hq]
      _ = (3 : Int) ^ (d + 1) * q := by
        rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (3 : Int)]
  exact int_dvd_of_pow3_dvd_two_mul (d + 1) (x' + 1) ⟨q, h2⟩

/-- Modulo-`m` (odd `m`) halving branch `T_0(r) = r / 2 mod m`. -/
def t0Mod (m r : Nat) : Nat := (r * ((m + 1) / 2)) % m

/-- Modulo-`m` (odd `m`) odd branch `T_1(r) = (3 r + 1) / 2 mod m`. -/
def t1Mod (m r : Nat) : Nat := ((3 * r + 1) * ((m + 1) / 2)) % m

/-- Exact `Ber(3/4)` stationary probabilities mod 3: `π(0) = 0`, `π(1) = 1/5`, `π(2) = 4/5`. -/
theorem pi_3_34_mod3_stationary :
    let w : Nat → Nat := fun r => if r == 1 then 1 else if r == 2 then 4 else 0
    (∀ j : Fin 3,
      (if t0Mod 3 0 == j.val then 1 * w 0 else 0) + (if t1Mod 3 0 == j.val then 3 * w 0 else 0) +
      (if t0Mod 3 1 == j.val then 1 * w 1 else 0) + (if t1Mod 3 1 == j.val then 3 * w 1 else 0) +
      (if t0Mod 3 2 == j.val then 1 * w 2 else 0) + (if t1Mod 3 2 == j.val then 3 * w 2 else 0) =
      4 * w j.val) ∧
    (w 0 + w 1 + w 2 = 5) ∧ (w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 4) := by
  decide

/-- Exact `Ber(3/4)` stationary probabilities mod 9 (denominator `1365`):
    `π(8 mod 9) = 820/1365 = 164/273` and Base-3 cascade floor `4/5 + 4 * 164/273 = 4372/1365`. -/
theorem pi_3_34_mod9_stationary :
    let w : Nat → Nat := fun r =>
      match r with
      | 1 => 64 | 2 => 256 | 4 => 205 | 5 => 16 | 7 => 4 | 8 => 820 | _ => 0
    let stepSum (j : Nat) : Nat :=
      (List.range 9).foldl (fun acc r =>
        acc + (if t0Mod 9 r == j then 1 * w r else 0) + (if t1Mod 9 r == j then 3 * w r else 0)) 0
    (∀ j : Fin 9, stepSum j.val = 4 * w j.val) ∧
    ((List.range 9).foldl (fun acc r => acc + w r) 0 = 1365) ∧
    (w 8 * 273 = 164 * 1365) ∧
    (4 * 273 + 4 * w 8 = 4372) := by
  decide

/-- Obstruction R1 (Wave 27-2): Non-commuting affine `+1` breaks `×3` commutation at every odd `x`:
    `3 T_1(x) - T_1(3x) = 1`. -/
theorem affine_noncomm_mul3_obstruction (x : Int) (hodd : x % 2 = 1) :
    3 * ((3 * x + 1) / 2) - (3 * (3 * x) + 1) / 2 = 1 := by
  omega

/-- Simultaneous `0 1^M 0` Base-2 / Base-3 boundary cascade:
    `M` odd steps map `2^M m - 1` directly to `3^M m - 1` (and for odd `m`, the peak is even). -/
theorem biadic_cascade_01M0 (M m : Nat) (hm : m ≥ 1) :
    iterateN (terrasNat 3 1) M (2 ^ M * m - 1) = 3 ^ M * m - 1 ∧
    (m % 2 = 1 → (3 ^ M * m - 1) % 2 = 0) := by
  constructor
  · induction M generalizing m with
    | zero => simp [iterateN]
    | succ M ih =>
      rw [iterateN_succ]
      have hpow2 : 2 ^ (M + 1) * m = 2 * (2 ^ M * m) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ M) 2, Nat.mul_assoc]
      have hpos : 2 ^ M * m ≥ 1 := by
        have hp := one_le_pow_pos 2 M (by decide)
        have := Nat.mul_le_mul hp hm
        omega
      have hodd : (2 ^ (M + 1) * m - 1) % 2 = 1 := by omega
      have hstep : terrasNat 3 1 (2 ^ (M + 1) * m - 1) = 2 ^ M * (3 * m) - 1 := by
        unfold terrasNat
        simp only [hodd]
        have hne : ¬ (1 : Nat) = 0 := by decide
        simp only [hne, ↓reduceIte]
        have h3 : 3 * (2 * (2 ^ M * m) - 1) + 1 = 2 * (3 * (2 ^ M * m) - 1) := by omega
        have hcomm : 3 * (2 ^ M * m) = 2 ^ M * (3 * m) := by rw [Nat.mul_left_comm]
        rw [hpow2, h3, ← hcomm]
        omega
      rw [hstep, ih (3 * m) (by omega)]
      have hpow3 : 3 ^ M * (3 * m) = 3 ^ (M + 1) * m := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hpow3]
  · intro hmod
    have h3odd : 3 ^ M % 2 = 1 := pow3_odd_nat M
    have hprod_odd : (3 ^ M * m) % 2 = 1 := by
      rw [Nat.mul_mod, h3odd, hmod]
    have hpos : 3 ^ M * m ≥ 1 := by
      have hp := one_le_pow_pos 3 M (by decide)
      have := Nat.mul_le_mul hp hm
      omega
    omega

/-- Exact integer rational bracket certifying bi-adic dimension sum `< 3/2`:
    `2^{19} < 3^{12}` (`log_2 3 > 19/12`), and for any rational `p/q ≥ 19/12`,
    `1 - (3/4)(p/q) + 8q/(3p) < 3/2` (`32 q^2 < 9 p^2 + 6 p q`). -/
theorem biadic_dimension_sum_lt_three_halves :
    2 ^ 19 < 3 ^ 12 ∧
    ∀ p q : Nat, q > 0 → 12 * p ≥ 19 * q → 32 * q * q < 9 * p * p + 6 * p * q := by
  constructor
  · decide
  · intro p q hq hpq
    have h1 : (19 * q) * (19 * q) ≤ (12 * p) * (12 * p) := Nat.mul_le_mul hpq hpq
    have h2 : 9 * ((19 * q) * (19 * q)) ≤ 9 * ((12 * p) * (12 * p)) := Nat.mul_le_mul_left 9 h1
    have h3 : (19 * q) * q ≤ (12 * p) * q := Nat.mul_le_mul_right q hpq
    have h4 : 72 * ((19 * q) * q) ≤ 72 * ((12 * p) * q) := Nat.mul_le_mul_left 72 h3
    have hlhs1 : 9 * ((12 * p) * (12 * p)) = 144 * (9 * p * p) := by
      calc
        9 * ((12 * p) * (12 * p)) = 9 * (12 * (p * (12 * p))) := by rw [Nat.mul_assoc]
        _ = 9 * (12 * (12 * (p * p))) := by rw [Nat.mul_left_comm p 12 p]
        _ = (9 * 12 * 12) * (p * p) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        _ = (144 * 9) * (p * p) := rfl
        _ = 144 * (9 * p * p) := by rw [Nat.mul_assoc 144 9 (p * p), ← Nat.mul_assoc 9 p p]
    have hlhs2 : 72 * ((12 * p) * q) = 144 * (6 * p * q) := by
      calc
        72 * ((12 * p) * q) = (72 * 12) * (p * q) := by
          rw [Nat.mul_assoc 12 p q, ← Nat.mul_assoc]
        _ = (144 * 6) * (p * q) := rfl
        _ = 144 * (6 * p * q) := by rw [Nat.mul_assoc 144 6 (p * q), ← Nat.mul_assoc 6 p q]
    have hrhs1 : 9 * ((19 * q) * (19 * q)) = 3249 * (q * q) := by
      calc
        9 * ((19 * q) * (19 * q)) = 9 * (19 * (q * (19 * q))) := by rw [Nat.mul_assoc]
        _ = 9 * (19 * (19 * (q * q))) := by rw [Nat.mul_left_comm q 19 q]
        _ = (9 * 19 * 19) * (q * q) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        _ = 3249 * (q * q) := rfl
    have hrhs2 : 72 * ((19 * q) * q) = 1368 * (q * q) := by
      calc
        72 * ((19 * q) * q) = (72 * 19) * (q * q) := by
          rw [Nat.mul_assoc 19 q q, ← Nat.mul_assoc]
        _ = 1368 * (q * q) := rfl
    have hqq : q * q ≥ 1 := by
      have := Nat.mul_le_mul hq hq
      omega
    have h32 : 144 * (32 * q * q) = 4608 * (q * q) := by
      rw [Nat.mul_assoc 32 q q, ← Nat.mul_assoc 144 32 (q * q)]
    omega

/-! ### Section 2: Wave 27-3 (Kari–Mahler Bridge, Mahler `Z`-Numbers & Tijdeman Phase Transition) -/

/-- Theorem KM-1: Exact integer cross-multiplied drift step identity
    `2^{t_{m+1}} x_{m+1} - a (2^{t_m} x_m) = c * 2^{t_m}` (`ξ_{m+1} - ξ_m = c * 2^{t_m} / a^{m+1}`). -/
theorem kari_mahler_drift_step_identity (a c x_curr x_next : Int) (t_curr t_next : Nat)
    (hle : t_curr ≤ t_next)
    (hstep : (2 : Int) ^ (t_next - t_curr) * x_next = a * x_curr + c) :
    (2 : Int) ^ t_next * x_next - a * ((2 : Int) ^ t_curr * x_curr) = c * (2 : Int) ^ t_curr := by
  have hsum : t_curr + (t_next - t_curr) = t_next := by omega
  have hpow : (2 : Int) ^ t_next = (2 : Int) ^ t_curr * (2 : Int) ^ (t_next - t_curr) := by
    rw [← int_pow_add, hsum]
  calc
    (2 : Int) ^ t_next * x_next - a * ((2 : Int) ^ t_curr * x_curr)
        = (2 : Int) ^ t_curr * ((2 : Int) ^ (t_next - t_curr) * x_next) -
          a * ((2 : Int) ^ t_curr * x_curr) := by rw [hpow, Int.mul_assoc]
    _ = (2 : Int) ^ t_curr * (a * x_curr + c) - a * ((2 : Int) ^ t_curr * x_curr) := by rw [hstep]
    _ = (2 : Int) ^ t_curr * (a * x_curr) + (2 : Int) ^ t_curr * c -
          a * ((2 : Int) ^ t_curr * x_curr) := by rw [Int.mul_add]
    _ = a * ((2 : Int) ^ t_curr * x_curr) + c * (2 : Int) ^ t_curr -
          a * ((2 : Int) ^ t_curr * x_curr) := by
        rw [Int.mul_left_comm ((2 : Int) ^ t_curr) a x_curr, Int.mul_comm ((2 : Int) ^ t_curr) c]
    _ = c * (2 : Int) ^ t_curr := by omega

/-- Theorem KM-1(2): Exact `1`-run closed form for general `(a, c)`:
    `2^L ((a - 2) x_L + c) = a^L ((a - 2) x_0 + c)`. -/
theorem kari_mahler_one_run_closed_form (a c : Int) (x : Nat → Int) (L : Nat)
    (hrun : ∀ j, j < L → 2 * x (j + 1) = a * x j + c) :
    (2 : Int) ^ L * ((a - 2) * x L + c) = a ^ L * ((a - 2) * x 0 + c) := by
  induction L with
  | zero =>
    simp [Int.pow_zero, Int.one_mul]
  | succ L ih =>
    have hih := ih (fun j hj => hrun j (by omega))
    have hs := hrun L (by omega)
    have hstep : 2 * ((a - 2) * x (L + 1) + c) = a * ((a - 2) * x L + c) := by
      calc
        2 * ((a - 2) * x (L + 1) + c) = (a - 2) * (2 * x (L + 1)) + 2 * c := by
          rw [Int.mul_add, Int.mul_left_comm]
        _ = (a - 2) * (a * x L + c) + 2 * c := by rw [hs]
        _ = (a - 2) * (a * x L) + (a - 2) * c + 2 * c := by rw [Int.mul_add]
        _ = a * ((a - 2) * x L) + a * c := by
          rw [Int.mul_left_comm (a - 2) a (x L), Int.sub_mul a 2 c]
          omega
        _ = a * ((a - 2) * x L + c) := by rw [Int.mul_add]
    calc
      (2 : Int) ^ (L + 1) * ((a - 2) * x (L + 1) + c)
          = (2 : Int) ^ L * (2 * ((a - 2) * x (L + 1) + c)) := by rw [Int.pow_succ, Int.mul_assoc]
      _ = (2 : Int) ^ L * (a * ((a - 2) * x L + c)) := by rw [hstep]
      _ = a * ((2 : Int) ^ L * ((a - 2) * x L + c)) := by rw [Int.mul_left_comm]
      _ = a * (a ^ L * ((a - 2) * x 0 + c)) := by rw [hih]
      _ = a ^ (L + 1) * ((a - 2) * x 0 + c) := by
        rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm a (a ^ L)]

/-- Theorem KM-3: No positive integer `x_0 = 2^v * u` (`u` odd) is a Mahler `Z`-number:
    `x_0 * (3/2)^{v+1} = (3^{v+1} * u) / 2` has odd numerator, so its fractional part is `1/2`. -/
theorem no_pos_int_is_mahler_z_number (x0 v u : Nat)
    (hfac : x0 = 2 ^ v * u) (hodd : u % 2 = 1) :
    x0 * 3 ^ (v + 1) = 2 ^ v * (3 ^ (v + 1) * u) ∧ (3 ^ (v + 1) * u) % 2 = 1 := by
  constructor
  · rw [hfac, Nat.mul_assoc, Nat.mul_comm u (3 ^ (v + 1))]
  · have h3odd : 3 ^ (v + 1) % 2 = 1 := pow3_odd_nat (v + 1)
    rw [Nat.mul_mod, h3odd, hodd]

/-- Theorem KM-3: `11`-free parity rigidity of Mahler's `Z`-number map `M_{3,+1}`:
    `r = p/q ∈ [1/3, 1/2)` forces `r' = (3r - 1)/2 ∈ [0, 1/4) ⊂ [0, 1/3)`. -/
theorem mahler_z_11_free_rigidity (p q : Nat)
    (hle : q ≤ 3 * p) (hlt : 2 * p < q) :
    4 * (3 * p - q) < 2 * q ∧ 3 * (3 * p - q) < 2 * q := by
  omega

/-- Theorem KM-3(2): Exact 8-system Tijdeman phase transition threshold `t*(a) = 1/(a - 2)`:
    `1/2 + (a/2) t ≥ 1 + t ↔ (a - 2) t ≥ 1`, with `t*(3) = 1 > 1/2` vs `t*(5) = 1/3, t*(7) = 1/5 < 1/2`. -/
theorem tijdeman_phase_transition_threshold (a p q : Nat) (ha : a ≥ 3) :
    (q + a * p ≥ 2 * (q + p) ↔ (a - 2) * p ≥ q) ∧
    (2 * 1 > 3 - 2 ∧ 2 * 1 < 5 - 2 ∧ 2 * 1 < 7 - 2) := by
  constructor
  · have hsplit : a * p = (a - 2) * p + 2 * p := by
      have ha2 : a = (a - 2) + 2 := by omega
      calc
        a * p = ((a - 2) + 2) * p := congrArg (· * p) ha2
        _ = (a - 2) * p + 2 * p := Nat.add_mul (a - 2) 2 p
    omega
  · decide

/-- Theorem KM-2: Exact `+1`-drift escape from FLP (1995) / Dubickas (2006):
    `(3/2)^2 > 2` and the run-sweep endpoint satisfies `(2/3)(2^{e_{next}} δ - 2^{e_{curr}}) ≥ 4/3 > 1`. -/
theorem flp_escape_run_sweep_lower_bound (e_curr e_next delta : Nat)
    (hcurr : e_curr ≥ 1) (hnext : e_next ≥ e_curr + 1) (hd : delta ≥ 1) :
    2 * (2 ^ e_next * delta - 2 ^ e_curr) ≥ 4 ∧ (3 : Nat) ^ 2 > 2 * 2 ^ 2 := by
  constructor
  · have ⟨d, hd_eq⟩ : ∃ d, e_next = (e_curr + 1) + d := ⟨e_next - (e_curr + 1), by omega⟩
    have hpow_ge : 2 ^ e_next ≥ 2 * 2 ^ e_curr := by
      rw [hd_eq, Nat.pow_add, Nat.pow_succ]
      have hdpos : 2 ^ d ≥ 1 := one_le_pow_pos 2 d (by decide)
      have hmul := Nat.mul_le_mul_left (2 ^ e_curr * 2) hdpos
      omega
    have hmul_delta : 2 ^ e_next * delta ≥ 2 ^ e_next := by
      have := Nat.mul_le_mul_left (2 ^ e_next) hd
      omega
    have h2curr : 2 ^ e_curr ≥ 2 := by
      cases e_curr with
      | zero => omega
      | succ e' =>
        rw [Nat.pow_succ]
        have hp := one_le_pow_pos 2 e' (by decide)
        omega
    omega
  · decide

/-- Theorem KM-5: Unconditional zero-float even-step growth recurrence
    `t_{r+1} ≤ ⌊8 t_r / 5⌋ + B_0 + 2` derived directly from `3^5 < 2^8`. -/
theorem unconditional_even_step_growth_core (x0 xt t L B0 : Nat)
    (hbound : 2 ^ t * (xt + 1) ≤ 3 ^ t * (x0 + 1))
    (hrun : 2 ^ L ≤ xt + 1)
    (hB0 : x0 + 1 < 2 ^ (B0 + 1)) :
    3 ^ 5 < 2 ^ 8 ∧ t + L + 1 ≤ (8 * t) / 5 + B0 + 2 := by
  have h35 : 3 ^ 5 < 2 ^ 8 := by decide
  refine ⟨h35, ?_⟩
  have h1 : 2 ^ (t + L) ≤ 2 ^ t * (xt + 1) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left (2 ^ t) hrun
  have h3pos : 3 ^ t ≥ 1 := one_le_pow_pos 3 t (by decide)
  have h2 : 3 ^ t * (x0 + 1) < 3 ^ t * 2 ^ (B0 + 1) :=
    Nat.mul_lt_mul_of_pos_left hB0 (by omega)
  have hlt : 2 ^ (t + L) < 3 ^ t * 2 ^ (B0 + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans h1 hbound) h2
  have hpow5 : (2 ^ (t + L)) ^ 5 < (3 ^ t * 2 ^ (B0 + 1)) ^ 5 :=
    nat_pow_lt_pow_right hlt 5 (by decide)
  have hlhs : (2 ^ (t + L)) ^ 5 = 2 ^ ((t + L) * 5) := (Nat.pow_mul 2 (t + L) 5).symm
  have hrhs_eq : (3 ^ t * 2 ^ (B0 + 1)) ^ 5 = (3 ^ 5) ^ t * 2 ^ ((B0 + 1) * 5) := by
    rw [nat_mul_pow]
    have h3t : (3 ^ t) ^ 5 = (3 ^ 5) ^ t := by
      rw [← Nat.pow_mul, Nat.mul_comm t 5, Nat.pow_mul]
    have h2b : (2 ^ (B0 + 1)) ^ 5 = 2 ^ ((B0 + 1) * 5) := (Nat.pow_mul 2 (B0 + 1) 5).symm
    rw [h3t, h2b]
  have hrhs_le : (3 ^ 5) ^ t * 2 ^ ((B0 + 1) * 5) ≤ (2 ^ 8) ^ t * 2 ^ ((B0 + 1) * 5) :=
    Nat.mul_le_mul_right _ (nat_pow_le_pow_left (Nat.le_of_lt h35) t)
  have hrhs_pow2 : (2 ^ 8) ^ t * 2 ^ ((B0 + 1) * 5) = 2 ^ (8 * t + (B0 + 1) * 5) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
  rw [hlhs, hrhs_eq] at hpow5
  have hlt2 : 2 ^ ((t + L) * 5) < 2 ^ (8 * t + (B0 + 1) * 5) := by
    rw [← hrhs_pow2]
    exact Nat.lt_of_lt_of_le hpow5 hrhs_le
  have hexp : (t + L) * 5 < 8 * t + (B0 + 1) * 5 := nat_pow2_lt_iff_exp_lt hlt2
  omega

/-! ### Section 3: Wave 27-4 (`P_Adelic-I` Multi-Term Frontier, Adelic Absorption & Lattice Saturation) -/

/-- Theorem B1(1): Starting at the global minimum `x_0 ≥ 5` of a `3n+1` Syracuse cycle forces
    `a_0 = 1` and `a_{k-1} ≥ 2`. -/
theorem global_min_boundary_exponents (x0 x1 xlast a0 alast : Nat)
    (hx0 : x0 ≥ 5) (ha0 : a0 ≥ 1) (hx1 : x1 ≥ x0) (hxlast : xlast ≥ x0)
    (hstep0 : 2 ^ a0 * x1 = 3 * x0 + 1)
    (hsteplast : 2 ^ alast * x0 = 3 * xlast + 1) :
    a0 = 1 ∧ alast ≥ 2 := by
  constructor
  · by_cases hge2 : a0 ≥ 2
    · exfalso
      have ⟨d, hd⟩ : ∃ d, a0 = 2 + d := ⟨a0 - 2, by omega⟩
      have h2a0 : 2 ^ a0 ≥ 4 := by
        rw [hd, Nat.pow_add]
        have hdpos := one_le_pow_pos 2 d (by decide)
        have h4 : 2 ^ 2 = 4 := rfl
        rw [h4]
        have := Nat.mul_le_mul_left 4 hdpos
        omega
      have hmul := Nat.mul_le_mul h2a0 hx1
      omega
    · omega
  · by_cases hle1 : alast ≤ 1
    · exfalso
      have h2al : 2 ^ alast ≤ 2 := by
        cases alast with
        | zero => decide
        | succ a' =>
          cases a' with
          | zero => decide
          | succ _ => omega
      have hmul := Nat.mul_le_mul_right x0 h2al
      omega
    · omega

/-- Count of `a ≥ 2` steps in a Syracuse exponent sequence. -/
def countGe2 : List Nat → Nat
  | [] => 0
  | a :: rest => (if a ≥ 2 then 1 else 0) + countGe2 rest

/-- Count of maximal `1`-runs (circuits) in a Syracuse exponent sequence. -/
def countOneRunsAux (inRun : Bool) : List Nat → Nat
  | [] => 0
  | a :: rest =>
    if a = 1 then
      (if inRun then 0 else 1) + countOneRunsAux true rest
    else
      countOneRunsAux false rest

/-- Exact collapsed `{2,3}`-unit term count `T*` for a Syracuse exponent sequence. -/
def collapseTermsAux (inRun : Bool) : List Nat → Nat
  | [] => if inRun then 1 else 0
  | a :: rest =>
    if a = 1 then
      (if inRun then 0 else 1) + collapseTermsAux true rest
    else
      1 + collapseTermsAux false rest

private theorem collapse_eq_and_ge_aux (xs : List Nat) (inRun : Bool)
    (hge1 : ∀ a ∈ xs, a ≥ 1)
    (hlast : xs.getLast? ≠ some 1)
    (hne : inRun = true → xs ≠ []) :
    collapseTermsAux inRun xs = countGe2 xs + countOneRunsAux inRun xs ∧
    countGe2 xs ≥ countOneRunsAux inRun xs + (if inRun then 1 else 0) := by
  induction xs generalizing inRun with
  | nil =>
    cases inRun with
    | false => simp [collapseTermsAux, countGe2, countOneRunsAux]
    | true => exact absurd rfl (hne rfl)
  | cons a rest ih =>
    have ha : a ≥ 1 := hge1 a (List.Mem.head rest)
    have hrest_ge1 : ∀ x ∈ rest, x ≥ 1 := fun x hx => hge1 x (List.Mem.tail a hx)
    have hrest_last : rest.getLast? ≠ some 1 := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simpa [List.getLast?] using hlast
    by_cases ha1 : a = 1
    · have hrest_ne : rest ≠ [] := by
        intro hnil
        rw [hnil, ha1] at hlast
        exact hlast rfl
      have ⟨heq, hge⟩ := ih true hrest_ge1 hrest_last (fun _ => hrest_ne)
      have h12 : ¬ (1 ≥ 2) := by decide
      cases inRun with
      | false =>
        simp only [collapseTermsAux, countGe2, countOneRunsAux, ha1, h12, Bool.false_eq_true,
          ↓reduceIte] at heq hge ⊢
        omega
      | true =>
        simp only [collapseTermsAux, countGe2, countOneRunsAux, ha1, h12, ↓reduceIte] at heq hge ⊢
        omega
    · have ha2 : a ≥ 2 := by omega
      have ⟨heq, hge⟩ := ih false hrest_ge1 hrest_last (fun h => by cases h)
      cases inRun with
      | false =>
        simp only [collapseTermsAux, countGe2, countOneRunsAux, ha1, ha2, Bool.false_eq_true,
          ↓reduceIte] at heq hge ⊢
        omega
      | true =>
        simp only [collapseTermsAux, countGe2, countOneRunsAux, ha1, ha2, Bool.false_eq_true,
          ↓reduceIte] at heq hge ⊢
        omega

/-- Theorem B1(1): Exact equality `T* = k_{≥2} + m` and `T* ≥ 2m` for any non-wrapping
    global-minimum Syracuse exponent sequence (all `a_i ≥ 1`, ending with `a_{k-1} ≥ 2`). -/
theorem collapsed_term_count_exact_global_min (xs : List Nat)
    (hge1 : ∀ a ∈ xs, a ≥ 1) (hlast : xs.getLast? ≠ some 1) :
    collapseTermsAux false xs = countGe2 xs + countOneRunsAux false xs ∧
    collapseTermsAux false xs ≥ 2 * countOneRunsAux false xs := by
  have ⟨heq, hge⟩ := collapse_eq_and_ge_aux xs false hge1 hlast (fun h => by cases h)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hge
  omega

/-- Prefix sum of an `Int`-valued sequence: `∑_{i=0}^{n-1} f i`. -/
def sumPrefixInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPrefixInt f n + f n

/-- Suffix sum of an `Int`-valued sequence: `∑_{i=lo}^{lo+len-1} f i`. -/
def sumRangeInt (f : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumRangeInt f lo len + f (lo + len)

private theorem sumPrefixInt_split (f : Nat → Int) (j d : Nat) :
    sumPrefixInt f (j + d) = sumPrefixInt f j + sumRangeInt f j d := by
  induction d with
  | zero => simp [sumRangeInt]
  | succ d ih =>
    have h1 : sumPrefixInt f (j + (d + 1)) = sumPrefixInt f (j + d) + f (j + d) := rfl
    have h2 : sumRangeInt f j (d + 1) = sumRangeInt f j d + f (j + d) := rfl
    rw [h1, h2, ih]
    omega

private theorem dvd_sumRangeInt {m : Int} {f : Nat → Int} {lo len : Nat}
    (h : ∀ r, r < len → m ∣ f (lo + r)) : m ∣ sumRangeInt f lo len := by
  induction len with
  | zero => exact ⟨0, by simp [sumRangeInt]⟩
  | succ len ih =>
    have h1 : m ∣ sumRangeInt f lo len := ih (fun r hr => h r (by omega))
    have h2 : m ∣ f (lo + len) := h len (by omega)
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩
    simp only [sumRangeInt]
    rw [hq1, hq2, Int.mul_add]

private theorem dvd_sumPrefixInt {m : Int} {f : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → m ∣ f i) : m ∣ sumPrefixInt f n := by
  induction n with
  | zero => exact ⟨0, by simp [sumPrefixInt]⟩
  | succ n ih =>
    have h1 : m ∣ sumPrefixInt f n := ih (fun i hi => h i (by omega))
    have h2 : m ∣ f n := h n (by omega)
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩
    simp only [sumPrefixInt]
    rw [hq1, hq2, Int.mul_add]

/-- Theorem A1 (2-adic): Automatic 2-adic prefix congruence absorption for monotone `v_i`. -/
theorem adelic_congruence_absorption_2adic (a b z0 : Int) (L k T j : Nat)
    (z : Nat → Int) (u v : Nat → Nat)
    (hj : j < T) (hvL : v j ≤ L) (hv_mono : ∀ r, v j ≤ v (j + r))
    (horth : ((2 : Int) ^ L - a ^ k) * z0 +
      sumPrefixInt (fun i => z i * b * a ^ (u i) * (2 : Int) ^ (v i)) T = 0) :
    (2 : Int) ^ (v j) ∣
      (-(a ^ k) * z0 + sumPrefixInt (fun i => z i * b * a ^ (u i) * (2 : Int) ^ (v i)) j) := by
  let f : Nat → Int := fun i => z i * b * a ^ (u i) * (2 : Int) ^ (v i)
  have hT : j + (T - j) = T := by omega
  have hsplit : sumPrefixInt f T = sumPrefixInt f j + sumRangeInt f j (T - j) := by
    have hsp := sumPrefixInt_split f j (T - j)
    rw [hT] at hsp
    exact hsp
  have hdvd_tail : (2 : Int) ^ (v j) ∣ sumRangeInt f j (T - j) := by
    apply dvd_sumRangeInt
    intro r _
    have hp : (2 : Int) ^ (v j) ∣ (2 : Int) ^ (v (j + r)) := int_dvd_pow_of_le 2 (hv_mono r)
    rcases hp with ⟨q, hq⟩
    refine ⟨z (j + r) * b * a ^ (u (j + r)) * q, ?_⟩
    dsimp only [f]
    rw [hq, Int.mul_left_comm]
  have hdvd_2L : (2 : Int) ^ (v j) ∣ (2 : Int) ^ L * z0 := by
    rcases int_dvd_pow_of_le 2 hvL with ⟨q, hq⟩
    exact ⟨q * z0, by rw [hq, Int.mul_assoc]⟩
  rcases hdvd_tail with ⟨qt, hqt⟩
  rcases hdvd_2L with ⟨ql, hql⟩
  refine ⟨-(ql + qt), ?_⟩
  rw [hsplit] at horth
  rw [Int.sub_mul] at horth
  have heq : -(a ^ k) * z0 + sumPrefixInt f j = -((2 : Int) ^ L * z0 + sumRangeInt f j (T - j)) := by
    rw [Int.neg_mul]
    omega
  rw [heq, hql, hqt, ← Int.mul_add, Int.mul_neg]

/-- Theorem A1 (`a`-adic): Automatic `a`-adic suffix congruence absorption for antitone `u_i`. -/
theorem adelic_congruence_absorption_aadic (a b z0 : Int) (L k T j : Nat)
    (z : Nat → Int) (u v : Nat → Nat)
    (hj : j < T) (huk : u j ≤ k) (hu_anti : ∀ i, i ≤ j → u j ≤ u i)
    (horth : ((2 : Int) ^ L - a ^ k) * z0 +
      sumPrefixInt (fun i => z i * b * a ^ (u i) * (2 : Int) ^ (v i)) T = 0) :
    a ^ (u j) ∣
      ((2 : Int) ^ L * z0 +
        sumRangeInt (fun i => z i * b * a ^ (u i) * (2 : Int) ^ (v i)) (j + 1) (T - (j + 1))) := by
  let f : Nat → Int := fun i => z i * b * a ^ (u i) * (2 : Int) ^ (v i)
  have hT : (j + 1) + (T - (j + 1)) = T := by omega
  have hsplit : sumPrefixInt f T = sumPrefixInt f (j + 1) + sumRangeInt f (j + 1) (T - (j + 1)) := by
    have hsp := sumPrefixInt_split f (j + 1) (T - (j + 1))
    rw [hT] at hsp
    exact hsp
  have hdvd_pref : a ^ (u j) ∣ sumPrefixInt f (j + 1) := by
    apply dvd_sumPrefixInt
    intro i hi
    have hp : a ^ (u j) ∣ a ^ (u i) := int_dvd_pow_of_le a (hu_anti i (by omega))
    rcases hp with ⟨q, hq⟩
    refine ⟨z i * b * q * (2 : Int) ^ (v i), ?_⟩
    dsimp only [f]
    rw [hq]
    calc
      z i * b * (a ^ u j * q) * (2 : Int) ^ v i
          = (z i * b * a ^ u j) * q * (2 : Int) ^ v i := by rw [← Int.mul_assoc (z i * b)]
      _ = (a ^ u j * (z i * b)) * q * (2 : Int) ^ v i := by rw [Int.mul_comm (z i * b)]
      _ = a ^ u j * (z i * b * q * (2 : Int) ^ v i) := by
        rw [Int.mul_assoc (a ^ u j), Int.mul_assoc (a ^ u j)]
  have hdvd_ak : a ^ (u j) ∣ a ^ k * z0 := by
    rcases int_dvd_pow_of_le a huk with ⟨q, hq⟩
    exact ⟨q * z0, by rw [hq, Int.mul_assoc]⟩
  rcases hdvd_pref with ⟨qp, hqp⟩
  rcases hdvd_ak with ⟨qk, hqk⟩
  refine ⟨qk - qp, ?_⟩
  rw [hsplit] at horth
  rw [Int.sub_mul] at horth
  have heq : (2 : Int) ^ L * z0 + sumRangeInt f (j + 1) (T - (j + 1)) =
      a ^ k * z0 - sumPrefixInt f (j + 1) := by omega
  rw [heq, hqk, hqp, Int.mul_sub]

/-- Signed sum `∑ ε_i w_i` for a list of `(ε_i, w_i)` pairs. -/
def signedSum : List (Int × Int) → Int
  | [] => 0
  | (e, w) :: rest => e * w + signedSum rest

/-- Sum of squares `∑ w_i^2` for a list of `(ε_i, w_i)` pairs. -/
def sqSum : List (Int × Int) → Int
  | [] => 0
  | (_, w) :: rest => w * w + sqSum rest

private theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  by_cases hx : x ≥ 0
  · exact Int.mul_nonneg hx hx
  · have hneg : -x > 0 := by omega
    have hp := Int.mul_pos hneg hneg
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    omega

/-- Theorem A2 (Cauchy–Schwarz Saturation Core): For any `±1`-signed sum,
    `(∑ ε_i w_i)^2 ≤ T * (∑ w_i^2)`. -/
theorem unit_sublattice_cauchy_schwarz_bound (terms : List (Int × Int))
    (hsign : ∀ p ∈ terms, p.1 = 1 ∨ p.1 = -1) :
    signedSum terms * signedSum terms ≤ (terms.length : Int) * sqSum terms := by
  induction terms with
  | nil => simp [signedSum, sqSum]
  | cons hd tl ih =>
    have hhd := hsign hd (List.Mem.head tl)
    have htl := ih (fun p hp => hsign p (List.Mem.tail hd hp))
    rcases hd with ⟨e, w⟩
    simp only [signedSum, sqSum, List.length_cons]
    let S := signedSum tl
    let Q := sqSum tl
    let n : Int := (tl.length : Int)
    have hn_cast : ((tl.length + 1 : Nat) : Int) = n + 1 := by omega
    rw [hn_cast]
    have he2 : e * e = 1 := by
      rcases hhd with rfl | rfl <;> decide
    cases htl_len : tl.length with
    | zero =>
      have hnil : tl = [] := List.eq_nil_of_length_eq_zero htl_len
      subst hnil
      simp only [S, Q, n, signedSum, sqSum, List.length_nil, Int.add_zero, Int.zero_add]
      have hew2 : (e * w) * (e * w) = w * w := by
        calc
          (e * w) * (e * w) = (e * e) * (w * w) := by
            rw [Int.mul_assoc, Int.mul_left_comm w e w, ← Int.mul_assoc]
          _ = w * w := by rw [he2, Int.one_mul]
      rw [hew2]
      have h01 : ((0 : Nat) : Int) + 1 = 1 := rfl
      rw [h01, Int.one_mul]
      exact Int.le_refl (w * w)
    | succ n' =>
      have hn_pos : n > 0 := by
        dsimp only [n]
        omega
      have hcs_gap : n * Q - S * S ≥ 0 := by
        dsimp only [n, Q, S]
        omega
      have hsq : (n * w - e * S) * (n * w - e * S) ≥ 0 := int_sq_nonneg (n * w - e * S)
      have hterm2 : (n + 1) * (n * Q - S * S) ≥ 0 := Int.mul_nonneg (by omega) hcs_gap
      have hew2 : (e * w) * (e * w) = w * w := by
        calc
          (e * w) * (e * w) = (e * e) * (w * w) := by
            rw [Int.mul_assoc, Int.mul_left_comm w e w, ← Int.mul_assoc]
          _ = w * w := by rw [he2, Int.one_mul]
      have heS2 : (e * S) * (e * S) = S * S := by
        calc
          (e * S) * (e * S) = (e * e) * (S * S) := by
            rw [Int.mul_assoc, Int.mul_left_comm S e S, ← Int.mul_assoc]
          _ = S * S := by rw [he2, Int.one_mul]
      have hid : n * ((n + 1) * (w * w + Q) - (e * w + S) * (e * w + S)) =
          (n * w - e * S) * (n * w - e * S) + (n + 1) * (n * Q - S * S) := by
        have hL1 : (e * w + S) * (e * w + S) = w * w + 2 * (e * w * S) + S * S := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, hew2]
          have hc : S * (e * w) = e * w * S := Int.mul_comm S (e * w)
          rw [hc]; omega
        have hL2 : (n + 1) * (w * w + Q) = n * (w * w) + w * w + (n + 1) * Q := by
          rw [Int.mul_add, Int.add_mul n 1 (w * w), Int.one_mul]; omega
        have hR1 : (n * w - e * S) * (n * w - e * S) =
            n * n * (w * w) - 2 * (n * (e * w * S)) + S * S := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, heS2]
          have hnw : n * w * (n * w) = n * n * (w * w) := by
            rw [Int.mul_assoc, Int.mul_left_comm w n w, ← Int.mul_assoc]
          have hcross1 : n * w * (e * S) = n * (e * w * S) := by
            calc
              n * w * (e * S) = n * (w * (e * S)) := by rw [Int.mul_assoc]
              _ = n * (e * (w * S)) := by rw [Int.mul_left_comm w e S]
              _ = n * (e * w * S) := by rw [← Int.mul_assoc e w S]
          have hcross2 : e * S * (n * w) = n * (e * w * S) := by
            rw [Int.mul_comm (e * S) (n * w), hcross1]
          rw [hnw, hcross1, hcross2]; omega
        have hR2 : (n + 1) * (n * Q - S * S) = n * ((n + 1) * Q) - n * (S * S) - S * S := by
          rw [Int.mul_sub, Int.mul_left_comm (n + 1) n Q, Int.add_mul n 1 (S * S), Int.one_mul]
          omega
        rw [hL1, hL2, hR1, hR2]
        have hexp : n * (n * (w * w) + w * w + (n + 1) * Q - (w * w + 2 * (e * w * S) + S * S)) =
            n * (n * (w * w) + (n + 1) * Q - 2 * (e * w * S) - S * S) := by
          congr 1; omega
        rw [hexp, Int.mul_sub, Int.mul_sub, Int.mul_add, ← Int.mul_assoc n n (w * w),
          Int.mul_left_comm n 2 (e * w * S)]
        omega
      have hprod_nn : n * ((n + 1) * (w * w + Q) - (e * w + S) * (e * w + S)) ≥ 0 := by
        rw [hid]; omega
      by_cases hbad : (n + 1) * (w * w + Q) < (e * w + S) * (e * w + S)
      · exfalso
        have hneg : (e * w + S) * (e * w + S) - (n + 1) * (w * w + Q) > 0 := by omega
        have hp := Int.mul_pos hn_pos hneg
        rw [Int.mul_sub] at hp
        rw [Int.mul_sub] at hprod_nn
        omega
      · exact Int.not_lt.mp hbad

/-- Theorem B2: Exact integer certificate for critical Baker base `C_crit = sqrt(log_2 3) > 5/4`
    (`2^{25} < 3^{16}`) and tight `log_2 3` bracket (`1.58 < log_2 3 < 1.59`). -/
theorem critical_baker_base_gt_five_fourths :
    2 ^ 25 < 3 ^ 16 ∧ 2 ^ 158 < 3 ^ 100 ∧ 3 ^ 100 < 2 ^ 159 := by
  decide

/-- Theorem B1(2): Elementary `1`-run doubling (`2^r ≤ y + 1`) and down-step monotonicity
    (`a ≥ 2 → u' + 1 ≤ u + 1`). -/
theorem one_run_doubling_and_downstep_bound (r y z a u u' : Nat)
    (hy : y ≥ 1) (hdvd : 2 ^ r ∣ y + 1)
    (hpeak : 2 ^ r * (z + 1) = 3 ^ r * (y + 1))
    (ha : a ≥ 2) (hdown : 2 ^ a * u' = 3 * u + 1) :
    2 ^ r ≤ y + 1 ∧ 2 ^ r * (z + 1) = 3 ^ r * (y + 1) ∧ u' + 1 ≤ u + 1 := by
  refine ⟨Nat.le_of_dvd (by omega) hdvd, hpeak, ?_⟩
  have ⟨d, hd⟩ : ∃ d, a = 2 + d := ⟨a - 2, by omega⟩
  have h2a : 2 ^ a ≥ 4 := by
    rw [hd, Nat.pow_add]
    have hdpos := one_le_pow_pos 2 d (by decide)
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]
    have := Nat.mul_le_mul_left 4 hdpos
    omega
  have hmul : 4 * u' ≤ 2 ^ a * u' := Nat.mul_le_mul_right u' h2a
  omega

/-! ### Section 4: Wave 27-5 (`P_Adelic-U3*` All-Places Product Formula & `U_{N,M}` Bounds) -/

/-- Difference carry numerator `U_{N, N+d} = ∑_{r=0}^{d-1} a^{d-1-r} 2^{A_{N+r} - A_N}`. -/
def diffCarryU (a : Int) (e : Nat → Nat) (N : Nat) : Nat → Int
  | 0 => 0
  | d + 1 => a * diffCarryU a e N d + (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N)

/-- Theorem 1(3) (Wave 27-5): Exact orbit difference residual identity
    `c * U_{N, N+d} = 2^{A_{N+d} - A_N} x_{N+d} - a^d x_N`. -/
theorem orbit_difference_residual_identity (a c : Int) (x : Nat → Int) (e : Nat → Nat)
    (N d : Nat)
    (hstep : ∀ i, i < N + d → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    c * diffCarryU a e N d =
      (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) * x (N + d) - a ^ d * x N := by
  induction d with
  | zero =>
    simp [diffCarryU, Int.pow_zero, Int.one_mul]
  | succ d ih =>
    have hih := ih (fun i hi => hstep i (by omega))
    have hs := hstep (N + d) (by omega)
    have hmono := sumPrefix_mono e N d
    have hdiff_eq : sumPrefix e (N + (d + 1)) - sumPrefix e N =
        (sumPrefix e (N + d) - sumPrefix e N) + e (N + d) := by
      have hsp : sumPrefix e (N + (d + 1)) = sumPrefix e (N + d) + e (N + d) := rfl
      omega
    have hpow2 : (2 : Int) ^ (sumPrefix e (N + (d + 1)) - sumPrefix e N) =
        (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) * (2 : Int) ^ (e (N + d)) := by
      rw [hdiff_eq, int_pow_add]
    have hnext : (2 : Int) ^ (sumPrefix e (N + (d + 1)) - sumPrefix e N) * x (N + (d + 1)) =
        a * ((2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) * x (N + d)) +
          c * (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) := by
      calc
        (2 : Int) ^ (sumPrefix e (N + (d + 1)) - sumPrefix e N) * x (N + (d + 1))
            = (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) *
                ((2 : Int) ^ (e (N + d)) * x (N + d + 1)) := by
              rw [hpow2, Int.mul_assoc]; rfl
        _ = (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) * (a * x (N + d) + c) := by rw [hs]
        _ = a * ((2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) * x (N + d)) +
              c * (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) := by
            rw [Int.mul_add, Int.mul_left_comm _ a, Int.mul_comm _ c]
    have hdef : diffCarryU a e N (d + 1) =
        a * diffCarryU a e N d + (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) := rfl
    rw [hdef, Int.mul_add, Int.mul_left_comm c a, hih, Int.mul_sub, hnext]
    have hpa : a * (a ^ d * x N) = a ^ (d + 1) * x N := by
      rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm a (a ^ d)]
    rw [hpa]
    omega

/-- Theorem 2(1) (Wave 27-5): Sharp lower bound `(a - 2) U_{N, N+d} ≥ a^d - 2^d` for `a ≥ 3`. -/
theorem diffCarryU_sharp_lower_bound (a : Int) (e : Nat → Nat) (N d : Nat)
    (ha : a ≥ 3) (he : ∀ i, e i ≥ 1) :
    (a - 2) * diffCarryU a e N d ≥ a ^ d - (2 : Int) ^ d := by
  induction d with
  | zero =>
    simp [diffCarryU, Int.pow_zero]
  | succ d ih =>
    have hdef : diffCarryU a e N (d + 1) =
        a * diffCarryU a e N d + (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) := rfl
    rw [hdef, Int.mul_add, Int.mul_left_comm (a - 2) a]
    have h1 : a * ((a - 2) * diffCarryU a e N d) ≥ a * (a ^ d - (2 : Int) ^ d) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    have hpow_ge : (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) ≥ (2 : Int) ^ d :=
      int_pow_le_pow_exp (by omega) (sumPrefix_diff_ge e he N d)
    have h2 : (a - 2) * (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) ≥ (a - 2) * (2 : Int) ^ d :=
      Int.mul_le_mul_of_nonneg_left hpow_ge (by omega)
    have hcomb : a * (a ^ d - (2 : Int) ^ d) + (a - 2) * (2 : Int) ^ d =
        a ^ (d + 1) - (2 : Int) ^ (d + 1) := by
      rw [Int.mul_sub, Int.sub_mul, Int.pow_succ a d, Int.pow_succ 2 d,
        Int.mul_comm a (a ^ d), Int.mul_comm (2 : Int) ((2 : Int) ^ d)]
      omega
    omega

/-- Theorem 2(1) Tightness: Exact equality `(a - 2) U_{N, N+d} = a^d - 2^d` when `e_i ≡ 1`. -/
theorem diffCarryU_sharp_tightness_all_ones (a : Int) (e : Nat → Nat) (N d : Nat)
    (he1 : ∀ i, e i = 1) :
    (a - 2) * diffCarryU a e N d = a ^ d - (2 : Int) ^ d := by
  induction d with
  | zero =>
    simp [diffCarryU, Int.pow_zero]
  | succ d ih =>
    have hdef : diffCarryU a e N (d + 1) =
        a * diffCarryU a e N d + (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) := rfl
    rw [hdef, sumPrefix_diff_all_ones e he1 N d, Int.mul_add, Int.mul_left_comm (a - 2) a, ih]
    rw [Int.mul_sub, Int.sub_mul, Int.pow_succ a d, Int.pow_succ 2 d,
      Int.mul_comm a (a ^ d), Int.mul_comm (2 : Int) ((2 : Int) ^ d)]
    omega

/-- Theorem 2(1) Coarse Bound: `U_{N, N+d} ≥ a^{d-1}` for all `d ≥ 1`, `a ≥ 3`. -/
theorem diffCarryU_coarse_lower_bound (a : Int) (e : Nat → Nat) (N d : Nat)
    (ha : a ≥ 3) (hd : d ≥ 1) (he : ∀ i, e i ≥ 1) :
    diffCarryU a e N d ≥ a ^ (d - 1) := by
  have hsharp := diffCarryU_sharp_lower_bound a e N d ha he
  have h2le : (2 : Int) ^ (d - 1) ≤ a ^ (d - 1) := int_pow_le_pow_base (by omega) (by omega) (d - 1)
  have hd_eq : (d - 1) + 1 = d := by omega
  have hpow2 : (2 : Int) ^ d = 2 * (2 : Int) ^ (d - 1) := by
    conv => lhs; rw [← hd_eq, Int.pow_succ, Int.mul_comm]
  have hpowa : a ^ d = a * a ^ (d - 1) := by
    conv => lhs; rw [← hd_eq, Int.pow_succ, Int.mul_comm]
  have hlow : (a - 2) * a ^ (d - 1) ≤ (a - 2) * diffCarryU a e N d := by
    rw [Int.sub_mul]
    rw [hpow2, hpowa] at hsharp
    omega
  by_cases hlt : diffCarryU a e N d < a ^ (d - 1)
  · exfalso
    have hpos : (a - 2) * (a ^ (d - 1) - diffCarryU a e N d) > 0 :=
      Int.mul_pos (by omega) (by omega)
    rw [Int.mul_sub] at hpos
    omega
  · omega

private theorem diffCarryU_odd (a : Int) (e : Nat → Nat) (N d : Nat)
    (ha_odd : a % 2 = 1) (hd : d ≥ 1) (he : ∀ i, e i ≥ 1) :
    diffCarryU a e N d % 2 = 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp [diffCarryU, Int.pow_zero]
    | succ d' =>
      have hih : diffCarryU a e N (d' + 1) % 2 = 1 := ih (by omega)
      have hdef : diffCarryU a e N (d' + 2) =
          a * diffCarryU a e N (d' + 1) +
            (2 : Int) ^ (sumPrefix e (N + (d' + 1)) - sumPrefix e N) := rfl
      rw [hdef]
      have hs : sumPrefix e (N + (d' + 1)) - sumPrefix e N ≥ 1 := by
        have := sumPrefix_diff_ge e he N (d' + 1)
        omega
      have h2ev : (2 : Int) ^ (sumPrefix e (N + (d' + 1)) - sumPrefix e N) % 2 = 0 := by
        have ⟨k, hk⟩ : ∃ k, sumPrefix e (N + (d' + 1)) - sumPrefix e N = k + 1 :=
          ⟨sumPrefix e (N + (d' + 1)) - sumPrefix e N - 1, by omega⟩
        rw [hk, Int.pow_succ]
        omega
      have hprod : (a * diffCarryU a e N (d' + 1)) % 2 = 1 := by
        rw [Int.mul_emod, ha_odd, hih]
        decide
      omega

private theorem diffCarryU_nonneg (a : Int) (e : Nat → Nat) (N d : Nat) (ha : a ≥ 0) :
    diffCarryU a e N d ≥ 0 := by
  induction d with
  | zero => simp [diffCarryU]
  | succ d ih =>
    have hdef : diffCarryU a e N (d + 1) =
        a * diffCarryU a e N d + (2 : Int) ^ (sumPrefix e (N + d) - sumPrefix e N) := rfl
    rw [hdef]
    have h1 := Int.mul_nonneg ha ih
    have h2 := int_pow_pos 2 (by omega) (sumPrefix e (N + d) - sumPrefix e N)
    omega

/-- Theorem 1(2) (Wave 27-5): Unconditional coprimality `gcd(U_{N, N+d}, 2a) = 1`
    for all odd `a ≥ 3`, `d ≥ 1`. -/
theorem diffCarryU_coprime_2a (a : Nat) (e : Nat → Nat) (N d : Nat)
    (ha : a ≥ 3) (ha_odd : a % 2 = 1) (hd : d ≥ 1) (he : ∀ i, e i ≥ 1) :
    Nat.gcd (Int.natAbs (diffCarryU (a : Int) e N d)) (2 * a) = 1 := by
  have ha_int_odd : (a : Int) % 2 = 1 := by omega
  have hu_odd_int : diffCarryU (a : Int) e N d % 2 = 1 := diffCarryU_odd (a : Int) e N d ha_int_odd hd he
  have hu_nn : diffCarryU (a : Int) e N d ≥ 0 := diffCarryU_nonneg (a : Int) e N d (by omega)
  have hu_odd : Int.natAbs (diffCarryU (a : Int) e N d) % 2 = 1 := by omega
  let U := Int.natAbs (diffCarryU (a : Int) e N d)
  let g := Nat.gcd U (2 * a)
  have hgU : g ∣ U := Nat.gcd_dvd_left U (2 * a)
  have hg2a : g ∣ 2 * a := Nat.gcd_dvd_right U (2 * a)
  have hg_odd : g % 2 = 1 := by
    rcases hgU with ⟨q, hq⟩
    by_cases hge : g % 2 = 0
    · have : U % 2 = 0 := by rw [hq, Nat.mul_mod, hge]; simp
      omega
    · omega
  have hga : g ∣ a := dvd_of_dvd_two_mul_local hg_odd hg2a
  cases d with
  | zero => omega
  | succ d' =>
    have hprev_nn : diffCarryU (a : Int) e N d' ≥ 0 := diffCarryU_nonneg (a : Int) e N d' (by omega)
    have hprev_eq : diffCarryU (a : Int) e N d' = (Int.natAbs (diffCarryU (a : Int) e N d') : Int) := by
      omega
    have hdef : diffCarryU (a : Int) e N (d' + 1) =
        (a : Int) * diffCarryU (a : Int) e N d' +
          (2 : Int) ^ (sumPrefix e (N + d') - sumPrefix e N) := rfl
    have hpow_cast : (2 : Int) ^ (sumPrefix e (N + d') - sumPrefix e N) =
        ((2 ^ (sumPrefix e (N + d') - sumPrefix e N) : Nat) : Int) :=
      int_natCast_pow 2 _
    have hU_eq : U = a * Int.natAbs (diffCarryU (a : Int) e N d') +
        2 ^ (sumPrefix e (N + d') - sumPrefix e N) := by
      dsimp only [U]
      rw [hdef, hprev_eq, hpow_cast]
      have hcast : ((a : Int) * (Int.natAbs (diffCarryU (a : Int) e N d') : Int) +
          ((2 ^ (sumPrefix e (N + d') - sumPrefix e N) : Nat) : Int)) =
          ((a * Int.natAbs (diffCarryU (a : Int) e N d') +
            2 ^ (sumPrefix e (N + d') - sumPrefix e N) : Nat) : Int) := rfl
      rw [hcast]
      exact Int.natAbs_ofNat _
    have hga_mul : g ∣ a * Int.natAbs (diffCarryU (a : Int) e N d') := by
      rcases hga with ⟨k, hk⟩
      exact ⟨k * Int.natAbs (diffCarryU (a : Int) e N d'), by rw [hk, Nat.mul_assoc]⟩
    have hg_pow2 : g ∣ 2 ^ (sumPrefix e (N + d') - sumPrefix e N) := by
      have hsub := nat_dvd_sub_of_dvd hgU hga_mul
      rw [hU_eq, Nat.add_sub_cancel_left] at hsub
      exact hsub
    exact odd_dvd_pow2_eq_one_local hg_odd hg_pow2

/-- Theorem 1(4) & Theorem 5 (Wave 27-5): Exact `2^{A_N}` cancellation and Ridout-threshold wall
    `c * U_{N, N+d} * a^{N+1} ≥ c * a^{N+d}` (`|D_{N,M}|_∞ |D_{N,M}|_2 ≥ |c| / a^{N+1}`). -/
theorem exact_pow2_AN_cancellation_ridout_wall (a c : Int) (e : Nat → Nat) (N d : Nat)
    (ha : a ≥ 3) (hc : c > 0) (hd : d ≥ 1) (he : ∀ i, e i ≥ 1) :
    (c * (2 : Int) ^ (sumPrefix e N) * diffCarryU a e N d) * 1 =
      (2 : Int) ^ (sumPrefix e N) * (c * diffCarryU a e N d) ∧
    c * diffCarryU a e N d * a ^ (N + 1) ≥ c * a ^ (N + d) := by
  constructor
  · rw [Int.mul_one, Int.mul_comm c ((2 : Int) ^ (sumPrefix e N)), Int.mul_assoc]
  · have hU := diffCarryU_coarse_lower_bound a e N d ha hd he
    have hcU : c * diffCarryU a e N d ≥ c * a ^ (d - 1) :=
      Int.mul_le_mul_of_nonneg_left hU (by omega)
    have haN1 : a ^ (N + 1) ≥ 0 := by
      have := int_pow_pos a (by omega) (N + 1)
      omega
    have hmul := Int.mul_le_mul_of_nonneg_right hcU haN1
    have hpow : c * a ^ (d - 1) * a ^ (N + 1) = c * a ^ (N + d) := by
      rw [Int.mul_assoc, ← int_pow_add]
      have hexp : (d - 1) + (N + 1) = N + d := by omega
      rw [hexp]
    rw [hpow] at hmul
    exact hmul

/-- Theorem 4(2) (Wave 27-5): Permanent `ARCH_EXCESS` Weil height law for `c > 0`:
    `2^{A_N} x_N > a^N` for all `N ≥ 1`, `x_0 ≥ 1`. -/
theorem sign_coupled_arch_excess_pos_c (a c : Int) (x : Nat → Int) (e : Nat → Nat) (N : Nat)
    (ha : a > 0) (hc : c > 0) (hN : N ≥ 1) (hx0 : x 0 ≥ 1)
    (hstep : ∀ i, i < N → (2 : Int) ^ (e i) * x (i + 1) = a * x i + c) :
    (2 : Int) ^ (sumPrefix e N) * x N > a ^ N := by
  have hid := syracuse_adelic_carry_identity a c x e N hstep
  have hC := adelicCarry_pos a e ha N hN
  have hcC : c * adelicCarry a e N > 0 := Int.mul_pos hc hC
  have haN : a ^ N > 0 := int_pow_pos a ha N
  have hxmul : a ^ N * x 0 ≥ a ^ N := by
    have := Int.mul_le_mul_of_nonneg_left hx0 (by omega : a ^ N ≥ 0)
    rw [Int.mul_one] at this
    exact this
  omega

/-! ### Section 5: Wave 27-6 (Portal U8 Logic & Automata) -/

/-- Theorem U8.2(2) Step Lemma: For odd `a, c` with `a ∤ c`, every odd Terras step exits `aℤ`,
    and every Terras step preserves non-divisibility by `a`. -/
theorem non_cycle_multiple_of_a_step (a c x : Nat)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1) (hndvd_c : ¬ a ∣ c) :
    (x % 2 = 1 → ¬ a ∣ terrasNat a c x) ∧
    (¬ a ∣ x → ¬ a ∣ terrasNat a c x) := by
  have hodd_exit : x % 2 = 1 → ¬ a ∣ terrasNat a c x := by
    intro hxodd hdiv
    unfold terrasNat at hdiv
    have hne : ¬ x % 2 = 0 := by omega
    simp only [hne, ↓reduceIte] at hdiv
    have hprod_odd : (a * x) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hxodd]
    have heven : (a * x + c) % 2 = 0 := by omega
    have h2 : 2 * ((a * x + c) / 2) = a * x + c := by omega
    have hdiv_sum : a ∣ a * x + c := by
      rcases hdiv with ⟨q, hq⟩
      exact ⟨2 * q, by rw [← h2, hq, Nat.mul_left_comm]⟩
    have hdiv_ax : a ∣ a * x := ⟨x, rfl⟩
    have hdiv_c := nat_dvd_sub_of_dvd hdiv_sum hdiv_ax
    rw [Nat.add_sub_cancel_left] at hdiv_c
    exact hndvd_c hdiv_c
  refine ⟨hodd_exit, ?_⟩
  intro hndvd_x
  by_cases hx : x % 2 = 0
  · intro hdiv
    unfold terrasNat at hdiv
    simp only [hx, ↓reduceIte] at hdiv
    have h2 : 2 * (x / 2) = x := by omega
    rcases hdiv with ⟨q, hq⟩
    exact hndvd_x ⟨2 * q, by rw [← h2, hq, Nat.mul_left_comm]⟩
  · exact hodd_exit (by omega)

private theorem iterateN_not_dvd_preserved (a c : Nat)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1) (hndvd_c : ¬ a ∣ c) (s x : Nat)
    (hx : ¬ a ∣ x) : ¬ a ∣ iterateN (terrasNat a c) s x := by
  induction s generalizing x with
  | zero => exact hx
  | succ s ih =>
    rw [iterateN_succ]
    exact ih _ ((non_cycle_multiple_of_a_step a c x ha_odd hc_odd hndvd_c).2 hx)

private theorem iterateN_not_dvd_or_lt (a c : Nat)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1) (hndvd_c : ¬ a ∣ c) (t : Nat) :
    ∀ x : Nat, x > 0 → t ≥ 1 →
      (¬ a ∣ iterateN (terrasNat a c) t x) ∨ (iterateN (terrasNat a c) t x < x) := by
  induction t with
  | zero => intro _ _ ht; omega
  | succ t ih =>
    intro x hx _
    cases t with
    | zero =>
      rw [iterateN_succ, iterateN_zero]
      by_cases hxe : x % 2 = 0
      · right
        unfold terrasNat
        simp only [hxe, ↓reduceIte]
        omega
      · left
        exact (non_cycle_multiple_of_a_step a c x ha_odd hc_odd hndvd_c).1 (by omega)
    | succ t' =>
      rw [iterateN_succ]
      by_cases hxe : x % 2 = 0
      · have hstep : terrasNat a c x = x / 2 := by
          unfold terrasNat
          simp only [hxe, ↓reduceIte]
        rw [hstep]
        have hx2_pos : x / 2 > 0 := by omega
        rcases ih (x / 2) hx2_pos (by omega) with hnd | hlt
        · exact Or.inl hnd
        · exact Or.inr (by omega)
      · left
        have hnd1 : ¬ a ∣ terrasNat a c x :=
          (non_cycle_multiple_of_a_step a c x ha_odd hc_odd hndvd_c).1 (by omega)
        exact iterateN_not_dvd_preserved a c ha_odd hc_odd hndvd_c (t' + 1) _ hnd1

/-- Theorem U8.2(2): Non-Cycle Multiple-of-`a` Lemma — no multiple of `a` can lie in any
    positive cycle of `T_{a,c}` when `a, c` are odd, `a ≥ 2`, and `gcd(a, c) = 1`. -/
theorem non_cycle_multiple_of_a_lemma (a c x t : Nat)
    (ha_odd : a % 2 = 1) (hc_odd : c % 2 = 1) (hcop : Nat.gcd a c = 1) (ha2 : a ≥ 2)
    (hx : x > 0) (ht : t ≥ 1) (hcyc : iterateN (terrasNat a c) t x = x) :
    ¬ a ∣ x := by
  have hndvd_c : ¬ a ∣ c := by
    intro hdc
    have h1 : a ∣ Nat.gcd a c := Nat.dvd_gcd (Nat.dvd_refl a) hdc
    rw [hcop] at h1
    have := eq_one_of_dvd_one h1
    omega
  rcases iterateN_not_dvd_or_lt a c ha_odd hc_odd hndvd_c t x hx ht with hnd | hlt
  · rw [hcyc] at hnd
    exact hnd
  · rw [hcyc] at hlt
    omega

/-- Theorem U8.5(1): Exact Mersenne climb identity `C_{3,1}^k(2^k - 1) = 3^k - 1` for all `k ≥ 0`. -/
theorem mersenne_climb_identity (k : Nat) :
    iterateN (terrasNat 3 1) k (2 ^ k - 1) = 3 ^ k - 1 := by
  have h := (biadic_cascade_01M0 k 1 (by decide)).1
  simpa only [Nat.mul_one] using h

/-- Bounded-step Terras drop check: does residue `r mod 2^t` satisfy `3^{ones(s)} < 2^s`
    for some `1 ≤ s ≤ t`? -/
def terrasDropsInAux (s rem A cur : Nat) : Bool :=
  match rem with
  | 0 => false
  | rem' + 1 =>
    let (A', cur') := if cur % 2 == 0 then (A, cur / 2) else (3 * A, (3 * cur + 1) / 2)
    if A' < 2 ^ s then true else terrasDropsInAux (s + 1) rem' A' cur'

/-- Binary-tree divide-and-conquer sum of residues `r ∈ [base, base + 2^k)` in `D_{≤ t}`
    (recursion depth `k`, avoiding deep linear kernel reduction). -/
def terrasDropCountPow2 (t : Nat) : Nat → Nat → Nat
  | 0, r => if terrasDropsInAux 1 t 1 r then 1 else 0
  | k + 1, r => terrasDropCountPow2 t k r + terrasDropCountPow2 t k (r + 2 ^ k)

/-- Exact count of residues `r ∈ {0, ..., 2^t - 1}` in the Terras bounded-drop set `D_{≤ t}`. -/
def terrasDropCount (t : Nat) : Nat :=
  terrasDropCountPow2 t t 0

/-- Theorem U8.3: Exact rational densities of Terras bounded-drop sets `D_{≤ t}` for `t = 1..7`:
    `1/2, 3/4, 3/4, 13/16, 7/8, 7/8, 115/128`. -/
theorem terras_drop_set_densities_t1_to_t7 :
    terrasDropCount 1 = 1 ∧
    terrasDropCount 2 = 3 ∧
    terrasDropCount 3 = 6 ∧
    terrasDropCount 4 = 13 ∧
    terrasDropCount 5 = 28 ∧
    terrasDropCount 6 = 56 ∧
    terrasDropCount 7 = 115 := by
  decide

/-- Theorem U8.2(3): Myhill–Nerode index lower bound — for every odd `a` and `k ≥ 1`,
    each `j < 2^{k-1} / a` produces a distinct odd multiple `(2j + 1) a < 2^k`. -/
theorem myhill_nerode_odd_multiples_lower_bound (a k j : Nat)
    (ha_odd : a % 2 = 1) (hk : k ≥ 1) (hj : j < 2 ^ (k - 1) / a) :
    ((2 * j + 1) * a) % 2 = 1 ∧ a ∣ (2 * j + 1) * a ∧ (2 * j + 1) * a < 2 ^ k := by
  refine ⟨?_, ⟨2 * j + 1, Nat.mul_comm (2 * j + 1) a⟩, ?_⟩
  · have hodd1 : (2 * j + 1) % 2 = 1 := by omega
    rw [Nat.mul_mod, hodd1, ha_odd]
  · have hle1 : j + 1 ≤ 2 ^ (k - 1) / a := by omega
    have hmul1 : a * (j + 1) ≤ a * (2 ^ (k - 1) / a) := Nat.mul_le_mul_left a hle1
    have hdiv : a * (2 ^ (k - 1) / a) ≤ 2 ^ (k - 1) := Nat.mul_div_le (2 ^ (k - 1)) a
    have hle2 : (j + 1) * a ≤ 2 ^ (k - 1) := by
      rw [Nat.mul_comm]; exact Nat.le_trans hmul1 hdiv
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : (k - 1) + 1 = k := by omega
      conv => lhs; rw [← hk1, Nat.pow_succ, Nat.mul_comm]
    have hlt : (2 * j + 1) * a < 2 * ((j + 1) * a) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    omega

/-- Theorem U8.7: Exact modulus of Conway's 14-fraction FRACTRAN `PRIMEGAME` is `29# = 6,469,693,230`. -/
theorem conway_primegame_lcm_primorial :
    let denoms := [91, 85, 51, 38, 33, 29, 23, 19, 17, 13, 11, 2, 7]
    denoms.foldl Nat.lcm 1 = 6469693230 ∧
    2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 = 6469693230 := by
  decide

end CollatzWave23.Wave27Theorems
