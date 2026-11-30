import CollatzWave23.UCBReduction

/-!
# CollatzWave23.WaveMinimaConj32

Wave 23-6 Centralized Lean 4 Core Formalization (Zero `sorry`, Zero Mathlib, Standard Axioms Only).
-/

namespace CollatzWave23.WaveMinimaConj32

open CollatzWave23.UCBReduction

private theorem dvd_of_add_eq {g a b c : Nat} (ha : g ∣ a) (hb : g ∣ b) (h : a + c = b) :
    g ∣ c := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨kb - ka, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem dvd_mul_left_of_dvd {g a : Nat} (c : Nat) (h : g ∣ a) : g ∣ c * a := by
  rcases h with ⟨k, rfl⟩
  exact ⟨c * k, by rw [Nat.mul_left_comm]⟩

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

private theorem one_le_pow_pos (b k : Nat) (hb : b ≥ 1) : b ^ k ≥ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih hb
    omega

theorem gcd_succ_self (n : Nat) : Nat.gcd (n + 1) n = 1 := by
  have h1 : Nat.gcd (n + 1) n ∣ n + 1 := Nat.gcd_dvd_left (n + 1) n
  have h2 : Nat.gcd (n + 1) n ∣ n := Nat.gcd_dvd_right (n + 1) n
  exact eq_one_of_dvd_one (dvd_of_add_eq h2 h1 (by omega))

theorem wave_min_identity_int (μ : Nat) (hodd : μ % 2 = 1) :
    2 * (compressedStep μ : Int) - 3 * (μ : Int) = 1 := by
  have hnat : 2 * compressedStep μ = 3 * μ + 1 := compressedStep_odd_mul_two μ hodd
  omega

theorem generalized_wave_identity (a b : Int) (seq : Nat → Int)
    (hstep : ∀ j : Nat, 2 * seq (j + 1) = a * seq j + b) :
    ∀ r : Nat,
      a ^ r * ((a - 2) * seq 0 + b) - b * (2 : Int) ^ r =
        (a - 2) * seq r * (2 : Int) ^ r := by
  intro r
  induction r with
  | zero =>
    simp only [Int.pow_zero, Int.one_mul, Int.mul_one]
    omega
  | succ r ih =>
    have hs : 2 * seq (r + 1) = a * seq r + b := hstep r
    have hpow_a : a ^ (r + 1) = a ^ r * a := Int.pow_succ a r
    have hpow_2 : (2 : Int) ^ (r + 1) = (2 : Int) ^ r * 2 := Int.pow_succ 2 r
    rw [hpow_a, hpow_2]
    have hrhs :
        (a - 2) * seq (r + 1) * ((2 : Int) ^ r * 2) =
          (a - 2) * (2 * seq (r + 1)) * (2 : Int) ^ r := by
      calc
        (a - 2) * seq (r + 1) * ((2 : Int) ^ r * 2)
            = (a - 2) * seq (r + 1) * (2 * (2 : Int) ^ r) := by rw [Int.mul_comm ((2 : Int) ^ r) 2]
        _ = ((a - 2) * seq (r + 1) * 2) * (2 : Int) ^ r := by rw [← Int.mul_assoc]
        _ = (a - 2) * (seq (r + 1) * 2) * (2 : Int) ^ r := by rw [Int.mul_assoc (a - 2)]
        _ = (a - 2) * (2 * seq (r + 1)) * (2 : Int) ^ r := by rw [Int.mul_comm (seq (r + 1)) 2]
    rw [hrhs, hs]
    have hexpand :
        (a - 2) * (a * seq r + b) * (2 : Int) ^ r =
          a * ((a - 2) * seq r * (2 : Int) ^ r) + (a - 2) * b * (2 : Int) ^ r := by
      rw [Int.mul_add, Int.add_mul]
      have hterm : (a - 2) * (a * seq r) * (2 : Int) ^ r = a * ((a - 2) * seq r * (2 : Int) ^ r) := by
        calc
          (a - 2) * (a * seq r) * (2 : Int) ^ r
              = ((a - 2) * a) * seq r * (2 : Int) ^ r := by rw [Int.mul_assoc (a - 2) a]
          _ = (a * (a - 2)) * seq r * (2 : Int) ^ r := by rw [Int.mul_comm (a - 2) a]
          _ = a * ((a - 2) * seq r) * (2 : Int) ^ r := by rw [Int.mul_assoc a (a - 2)]
          _ = a * ((a - 2) * seq r * (2 : Int) ^ r) := by rw [Int.mul_assoc a]
      rw [hterm]
    rw [hexpand, ← ih]
    have hmul_sub :
        a * (a ^ r * ((a - 2) * seq 0 + b) - b * (2 : Int) ^ r) =
          a * (a ^ r * ((a - 2) * seq 0 + b)) - a * (b * (2 : Int) ^ r) :=
      Int.mul_sub a _ _
    rw [hmul_sub]
    have h1 : a * (a ^ r * ((a - 2) * seq 0 + b)) = a ^ r * a * ((a - 2) * seq 0 + b) := by
      rw [← Int.mul_assoc a (a ^ r), Int.mul_comm a (a ^ r)]
    have h2 : (a - 2) * b * (2 : Int) ^ r = a * (b * (2 : Int) ^ r) - b * ((2 : Int) ^ r * 2) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc a b]
      have h2b : 2 * b * (2 : Int) ^ r = b * ((2 : Int) ^ r * 2) := by
        calc
          2 * b * (2 : Int) ^ r = (b * 2) * (2 : Int) ^ r := by rw [Int.mul_comm 2 b]
          _ = b * (2 * (2 : Int) ^ r) := by rw [Int.mul_assoc]
          _ = b * ((2 : Int) ^ r * 2) := by rw [Int.mul_comm 2 ((2 : Int) ^ r)]
      rw [h2b]
    rw [h1, h2]
    omega

theorem conj32_coprime (μ : Nat) (hodd : μ % 2 = 1) :
    Nat.gcd (3 * (μ + 1) / 2) (compressedStep μ) = 1 := by
  have hT : compressedStep μ = (3 * μ + 1) / 2 := compressedStep_odd_eq μ hodd
  have hsucc : 3 * (μ + 1) / 2 = compressedStep μ + 1 := by
    rw [hT]
    omega
  rw [hsucc]
  exact gcd_succ_self (compressedStep μ)

theorem gcd_mu_compressedStep (μ : Nat) (hodd : μ % 2 = 1) :
    Nat.gcd μ (compressedStep μ) = 1 := by
  have hT : 2 * compressedStep μ = 3 * μ + 1 := compressedStep_odd_mul_two μ hodd
  have h1 : Nat.gcd μ (compressedStep μ) ∣ μ := Nat.gcd_dvd_left μ (compressedStep μ)
  have h2 : Nat.gcd μ (compressedStep μ) ∣ compressedStep μ := Nat.gcd_dvd_right μ (compressedStep μ)
  have h3μ : Nat.gcd μ (compressedStep μ) ∣ 3 * μ := dvd_mul_left_of_dvd 3 h1
  have h2T : Nat.gcd μ (compressedStep μ) ∣ 2 * compressedStep μ := dvd_mul_left_of_dvd 2 h2
  exact eq_one_of_dvd_one (dvd_of_add_eq h3μ h2T (by omega))

theorem compressed_wave_peak (k q : Nat) (hq : q ≥ 1) :
    iterateN compressedStep k (2 ^ k * q - 1) = 3 ^ k * q - 1 := by
  induction k generalizing q with
  | zero =>
    simp [iterateN]
  | succ k ih =>
    rw [iterateN_succ]
    have hpow2_pos : 2 ^ k * q ≥ 1 := by
      have hp : 2 ^ k ≥ 1 := one_le_pow_pos 2 k (by decide)
      have := Nat.mul_le_mul hp hq
      omega
    have h2 : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hodd : (2 ^ (k + 1) * q - 1) % 2 = 1 := by omega
    rw [compressedStep_odd_eq _ hodd]
    have hstep : (3 * (2 ^ (k + 1) * q - 1) + 1) / 2 = 2 ^ k * (3 * q) - 1 := by
      have hmul : 2 ^ k * (3 * q) = 3 * (2 ^ k * q) := by
        rw [Nat.mul_comm 3 q, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k * q) 3]
      omega
    rw [hstep]
    have ih' := ih (3 * q) (by omega)
    rw [ih']
    have hpow3 : 3 ^ (k + 1) * q = 3 ^ k * (3 * q) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow3]

theorem wave_peak_coprime (r q : Nat) (hq : q ≥ 1) :
    Nat.gcd (3 ^ r * q) (iterateN compressedStep r (2 ^ r * q - 1)) = 1 := by
  rw [compressed_wave_peak r q hq]
  have hpos : 3 ^ r * q ≥ 1 := by
    have hp : 3 ^ r ≥ 1 := one_le_pow_pos 3 r (by decide)
    have := Nat.mul_le_mul hp hq
    omega
  have hsucc : 3 ^ r * q = (3 ^ r * q - 1) + 1 := by omega
  conv => lhs; rw [hsucc]
  exact gcd_succ_self (3 ^ r * q - 1)

def base3Weight (n : Nat) : Nat :=
  if h : n = 0 then 0
  else (if n % 3 = 0 then 0 else 1) + base3Weight (n / 3)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def base3DigitSum (n : Nat) : Nat :=
  if h : n = 0 then 0
  else (n % 3) + base3DigitSum (n / 3)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem base3Weight_pow3_mul_sub_one (k q : Nat) (hq : q ≥ 1) :
    base3Weight (3 ^ k * q - 1) ≥ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpk : 3 ^ k * q ≥ 1 := by
      have hp : 3 ^ k ≥ 1 := one_le_pow_pos 3 k (by decide)
      have := Nat.mul_le_mul hp hq
      omega
    have hpow : 3 ^ (k + 1) * q = 3 * (3 ^ k * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    have hne : 3 ^ (k + 1) * q - 1 ≠ 0 := by omega
    have hmod : (3 ^ (k + 1) * q - 1) % 3 = 2 := by omega
    have hdiv : (3 ^ (k + 1) * q - 1) / 3 = 3 ^ k * q - 1 := by omega
    unfold base3Weight
    simp only [hne, ↓reduceDIte, hmod, hdiv]
    have hif : (if (2 : Nat) = 0 then 0 else 1) = 1 := rfl
    rw [hif]
    omega

theorem base3DigitSum_pow3_mul_sub_one (k q : Nat) (hq : q ≥ 1) :
    base3DigitSum (3 ^ k * q - 1) ≥ 2 * k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpk : 3 ^ k * q ≥ 1 := by
      have hp : 3 ^ k ≥ 1 := one_le_pow_pos 3 k (by decide)
      have := Nat.mul_le_mul hp hq
      omega
    have hpow : 3 ^ (k + 1) * q = 3 * (3 ^ k * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    have hne : 3 ^ (k + 1) * q - 1 ≠ 0 := by omega
    have hmod : (3 ^ (k + 1) * q - 1) % 3 = 2 := by omega
    have hdiv : (3 ^ (k + 1) * q - 1) / 3 = 3 ^ k * q - 1 := by omega
    unfold base3DigitSum
    simp only [hne, ↓reduceDIte, hmod, hdiv]
    omega

theorem wave_peak_base3_weight_ge (k q : Nat) (hq : q ≥ 1) :
    base3Weight (iterateN compressedStep k (2 ^ k * q - 1)) ≥ k := by
  rw [compressed_wave_peak k q hq]
  exact base3Weight_pow3_mul_sub_one k q hq

end CollatzWave23.WaveMinimaConj32
