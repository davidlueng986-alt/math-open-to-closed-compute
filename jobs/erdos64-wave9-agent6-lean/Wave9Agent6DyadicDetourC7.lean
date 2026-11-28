import Mathlib

namespace E64Wave9Agent6

open SimpleGraph

/-!
# Wave 9 Agent #6: Unconditional Unbounded-n Theorems for Erdős–Gyárfás (ERDOS-64)

Three genuinely new, unconditional, unbounded-n pillars formalized in Lean 4.36.0
with zero unproved placeholders, zero kernel-bypassing tactics, and `-DwarningAsError=true`:

1. **Part A (Dyadic Intervals & Primitive-Root Modular AP Forcing)**
2. **Part B (Exact Complete 3-Obstruction Classification for C_7-Quotient 2^k-Rings)**
3. **Part C (Graph-Theoretic Simple-Cycle Realization on `SimpleGraph V`)**
-/

/-- Power-of-two predicate for Erdős–Gyárfás (`L = 2^k` with `k ≥ 2`, i.e. `L ∈ {4, 8, 16, ...}`). -/
def IsPow2CycleLen (L : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ L = 2 ^ k

/-- A simple graph `G` contains a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ IsPow2CycleLen p.length

/-! ## Part A: Dyadic Intervals & Primitive-Root Modular AP Forcing -/

/-- Theorem 1: Every dyadic interval `[A, 2A]` (`A ≥ 2`) contains a power of two `2^k` (`k ≥ 2`). -/
theorem exists_pow2_in_dyadic_interval (A : ℕ) (hA : 2 ≤ A) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * A := by
  induction A using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : n ≤ 4
    · exact ⟨2, le_rfl, h4, by omega⟩
    · have hhalf : 2 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨k, hk2, hlo, hhi⟩ := ih (n / 2) hlt hhalf
      by_cases hc1 : n ≤ 2 ^ k
      · exact ⟨k, hk2, hc1, by omega⟩
      · by_cases hc2 : n ≤ 2 * 2 ^ k
        · refine ⟨k + 1, by omega, ?_, ?_⟩
          · have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
          · have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
        · refine ⟨k + 2, by omega, ?_, ?_⟩
          · have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
            omega
          · have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
            omega

/-- Theorem 2: For every `A ≥ 3`, the strict dyadic interval `[A, 2A - 1]` contains `2^k` (`k ≥ 2`). -/
theorem exists_pow2_in_strict_dyadic_interval (A : ℕ) (hA : 3 ≤ A) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * A - 1 := by
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_dyadic_interval A (by omega)
  by_cases heq : 2 ^ k = 2 * A
  · have hpos : 3 ≤ k := by
      by_contra hlt
      have hk : k = 2 := by omega
      subst hk
      omega
    refine ⟨k - 1, by omega, ?_, ?_⟩
    · have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      omega
    · have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      omega
  · exact ⟨k, hk2, hlo, by omega⟩

/-- Theorem 3: Any step-1 arithmetic progression `{A + t : t ≤ m}` with `A ≥ 3` and `m ≥ A - 1`
contains a power of two `2^k` (`k ≥ 2`). -/
theorem ap_step1_dyadic_forcing (A m : ℕ) (hA : 3 ≤ A) (hm : A - 1 ≤ m) :
    ∃ t : ℕ, t ≤ m ∧ IsPow2CycleLen (A + t) := by
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_strict_dyadic_interval A hA
  refine ⟨2 ^ k - A, by omega, k, hk2, by omega⟩

/-- Theorem 4: Any even-start step-2 arithmetic progression `{A + 2t : t ≤ m}` with `A ≥ 4`,
`2 ∣ A`, and `2 * m ≥ A` contains a power of two `2^k` (`k ≥ 2`). -/
theorem ap_step2_dyadic_forcing (A m : ℕ) (hA : 4 ≤ A) (hEven : A % 2 = 0) (hm : A ≤ 2 * m) :
    ∃ t : ℕ, t ≤ m ∧ IsPow2CycleLen (A + 2 * t) := by
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_dyadic_interval A (by omega)
  have hpow_even : 2 ^ k % 2 = 0 := by
    cases k with
    | zero => omega
    | succ j => simp [pow_succ]
  refine ⟨(2 ^ k - A) / 2, by omega, k, hk2, by omega⟩

/-- Theorem 5: Powers of 2 modulo 3 never vanish and alternate between 1 and 2. -/
theorem pow2_mod3_nonzero (k : ℕ) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => left; decide
  | succ m ih =>
    have h : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rcases ih with h1 | h2
    · right; omega
    · left; omega

/-- Theorem 6: Any step-3 arithmetic progression `{A + 3t : t ≤ m}` with `A ≥ 2`, `3 ∤ A`,
and `3 * m ≥ 3 * A` unconditionally contains a power of two `2^k` (`k ≥ 2`). -/
theorem ap_step3_dyadic_forcing (A m : ℕ) (hA : 2 ≤ A) (hndiv : A % 3 ≠ 0) (hm : 3 * A ≤ 3 * m) :
    ∃ t : ℕ, t ≤ m ∧ IsPow2CycleLen (A + 3 * t) := by
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_dyadic_interval A hA
  have hmod := pow2_mod3_nonzero k
  have hnext : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  by_cases hmatch : 2 ^ k % 3 = A % 3
  · refine ⟨(2 ^ k - A) / 3, by omega, k, hk2, by omega⟩
  · have hmatch2 : 2 ^ (k + 1) % 3 = A % 3 := by omega
    refine ⟨(2 ^ (k + 1) - A) / 3, by omega, k + 1, by omega, by omega⟩

/-- Theorem 7: Powers of 2 modulo 5 never vanish (`ord_5(2) = 4`, primitive root). -/
theorem pow2_mod5_nonzero (k : ℕ) :
    2 ^ k % 5 = 1 ∨ 2 ^ k % 5 = 2 ∨ 2 ^ k % 5 = 3 ∨ 2 ^ k % 5 = 4 := by
  induction k with
  | zero => left; decide
  | succ m ih =>
    have h : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rcases ih with h1 | h2 | h3 | h4
    · right; left; omega
    · right; right; right; omega
    · left; omega
    · right; right; left; omega

/-- Theorem 8: Any step-5 arithmetic progression `{A + 5t : t ≤ m}` with `A ≥ 2`, `5 ∤ A`,
and `A + 5m ≥ 16A` unconditionally contains a power of two `2^k` (`k ≥ 2`). -/
theorem ap_step5_dyadic_forcing (A m : ℕ) (hA : 2 ≤ A) (hndiv : A % 5 ≠ 0) (hm : 15 * A ≤ 5 * m) :
    ∃ t : ℕ, t ≤ m ∧ IsPow2CycleLen (A + 5 * t) := by
  obtain ⟨k, hk2, hlo, hhi⟩ := exists_pow2_in_dyadic_interval A hA
  have hmod := pow2_mod5_nonzero k
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have h3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  by_cases hm0 : 2 ^ k % 5 = A % 5
  · exact ⟨(2 ^ k - A) / 5, by omega, k, hk2, by omega⟩
  · by_cases hm1 : 2 ^ (k + 1) % 5 = A % 5
    · exact ⟨(2 ^ (k + 1) - A) / 5, by omega, k + 1, by omega, by omega⟩
    · by_cases hm2 : 2 ^ (k + 2) % 5 = A % 5
      · exact ⟨(2 ^ (k + 2) - A) / 5, by omega, k + 2, by omega, by omega⟩
      · have hm3 : 2 ^ (k + 3) % 5 = A % 5 := by omega
        exact ⟨(2 ^ (k + 3) - A) / 5, by omega, k + 3, by omega, by omega⟩

/-! ## Part B: Exact Complete 3-Obstruction Classification for C_7-Quotient 2^k-Rings -/

/-- The exact 3 rigid obstruction profiles for a `C_7`-quotient `2^k`-ring (`k ≥ 2`). -/
def IsC7RigidObstruction (k n₁ n₂ n₃ : ℕ) : Prop :=
  (n₁ = 0 ∧ n₂ = 2 ^ k ∧ n₃ = 0)
  ∨ (k % 2 = 0 ∧ n₁ + 1 = 2 ^ k ∧ n₂ = 1 ∧ n₃ = 0)
  ∨ (k % 2 = 0 ∧ n₁ + 2 = 2 ^ k ∧ n₂ = 0 ∧ n₃ = 2)
  ∨ (k % 2 = 1 ∧ n₁ + 1 = 2 ^ k ∧ n₂ = 0 ∧ n₃ = 1)
  ∨ (k % 2 = 1 ∧ n₁ + 2 = 2 ^ k ∧ n₂ = 2 ∧ n₃ = 0)

/-- Auxiliary: Exact mod-5 residue of `2^k` by parity of `k`. -/
lemma pow2_mod5_by_parity (k : ℕ) :
    (k % 2 = 0 ∧ (2 ^ k % 5 = 1 ∨ 2 ^ k % 5 = 4)) ∨
    (k % 2 = 1 ∧ (2 ^ k % 5 = 2 ∨ 2 ^ k % 5 = 3)) := by
  induction k with
  | zero => left; exact ⟨rfl, Or.inl rfl⟩
  | succ m ih =>
    have h : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rcases ih with ⟨he, hr⟩ | ⟨ho, hr⟩
    · right; refine ⟨by omega, ?_⟩
      rcases hr with h1 | h4
      · left; omega
      · right; omega
    · left; refine ⟨by omega, ?_⟩
      rcases hr with h2 | h3
      · right; omega
      · left; omega

/-- Theorem 9: Obstruction I `(0, 2^k, 0)` can NEVER lift to ANY power of two (mod 3 obstruction). -/
theorem c7_ring_obstruction_I_impossible (k x₂ : ℕ) :
    ¬ IsPow2CycleLen (3 * 2 ^ k + 3 * x₂) := by
  rintro ⟨m, _, hm⟩
  have hmod := pow2_mod3_nonzero m
  omega

/-- Theorem 10: Obstructions II and III can NEVER lift to `2^(k+2) = 4 * 2^k` (mod 5 obstruction). -/
theorem c7_ring_obstruction_II_III_no_4r (k n₁ n₂ n₃ x₁ x₂ x₃ : ℕ)
    (_hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃)
    (hobs : (k % 2 = 0 ∧ n₁ + 1 = 2 ^ k ∧ n₂ = 1 ∧ n₃ = 0)
          ∨ (k % 2 = 0 ∧ n₁ + 2 = 2 ^ k ∧ n₂ = 0 ∧ n₃ = 2)
          ∨ (k % 2 = 1 ∧ n₁ + 1 = 2 ^ k ∧ n₂ = 0 ∧ n₃ = 1)
          ∨ (k % 2 = 1 ∧ n₁ + 2 = 2 ^ k ∧ n₂ = 2 ∧ n₃ = 0)) :
    5 * x₁ + 3 * x₂ + x₃ ≠ 2 * n₁ + n₂ := by
  have hp := pow2_mod5_by_parity k
  rcases hobs with ⟨he, hn1, hn2, hn3⟩ | ⟨he, hn1, hn2, hn3⟩ | ⟨ho, hn1, hn2, hn3⟩ | ⟨ho, hn1, hn2, hn3⟩ <;>
    rcases hp with ⟨hpe, hpr⟩ | ⟨hpo, hpr⟩ <;>
    rcases hpr with hr1 | hr2 <;>
    omega

/-- Theorem 11 (Case A): Constructive solution when `n₂ ≥ 3 * n₁` and `¬(n₁ = 0 ∧ n₃ = 0)`. -/
theorem c7_ring_caseA_solution (k n₁ n₂ n₃ : ℕ) (hk : 2 ≤ k)
    (hsum : n₁ + n₂ + n₃ = 2 ^ k) (hge : 3 * n₁ ≤ n₂)
    (hnotI : ¬(n₁ = 0 ∧ n₃ = 0)) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ n₁ ∧ x₂ ≤ n₂ ∧ x₃ ≤ n₃ ∧ 5 * x₁ + 3 * x₂ + x₃ = 2 * n₁ + n₂ := by
  have hmod3 := pow2_mod3_nonzero k
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  by_cases h0 : (n₂ - 3 * n₁) % 3 ≤ n₃
  · exact ⟨n₁, (n₂ - 3 * n₁) / 3, (n₂ - 3 * n₁) % 3, le_rfl, by omega, h0, by omega⟩
  · by_cases hn1_zero : n₁ = 0
    · exfalso; omega
    · by_cases h1 : (n₂ - 3 * n₁ + 5) % 3 ≤ n₃
      · exact ⟨n₁ - 1, (n₂ - 3 * n₁ + 5) / 3, (n₂ - 3 * n₁ + 5) % 3,
          by omega, by omega, h1, by omega⟩
      · have h2 : 2 ≤ n₁ := by omega
        exact ⟨n₁ - 2, (n₂ - 3 * n₁ + 10) / 3, 0, by omega, by omega, by omega, by omega⟩

/-- Theorem 12 (Case B): Constructive solution when `n₂ < 3 * n₁`, `n₁ < 2^k`, and not Obstruction II/III. -/
theorem c7_ring_caseB_solution (k n₁ n₂ n₃ : ℕ) (hk : 2 ≤ k)
    (hsum : n₁ + n₂ + n₃ = 2 ^ k) (hlt : n₂ < 3 * n₁) (hn1_lt : n₁ < 2 ^ k)
    (hnotObs : ¬ IsC7RigidObstruction k n₁ n₂ n₃) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ n₁ ∧ x₂ ≤ n₂ ∧ x₃ ≤ n₃ ∧ 5 * x₁ + 3 * x₂ + x₃ = 2 * n₁ + n₂ := by
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hp := pow2_mod5_by_parity k
  have hT_lt : 2 * n₁ + n₂ < 5 * n₁ := by omega
  simp only [IsC7RigidObstruction, not_or, not_and] at hnotObs
  obtain ⟨_, hno2, hno3, hno4, hno5⟩ := hnotObs
  have mk : ∀ x₂ x₃ : ℕ, x₂ ≤ n₂ → x₃ ≤ n₃ → 3 * x₂ + x₃ ≤ 2 * n₁ + n₂ →
      (2 * n₁ + n₂ - (3 * x₂ + x₃)) % 5 = 0 →
      ∃ x₁ x₂' x₃' : ℕ, x₁ ≤ n₁ ∧ x₂' ≤ n₂ ∧ x₃' ≤ n₃ ∧ 5 * x₁ + 3 * x₂' + x₃' = 2 * n₁ + n₂ := by
    intro x₂ x₃ hx2 hx3 hle hdiv
    exact ⟨(2 * n₁ + n₂ - (3 * x₂ + x₃)) / 5, x₂, x₃, by omega, hx2, hx3, by omega⟩
  set r5 := (2 * n₁ + n₂) % 5 with hr5_def
  by_cases h0 : r5 = 0
  · exact mk 0 0 (by omega) (by omega) (by omega) (by omega)
  by_cases h1 : r5 = 1
  · by_cases hx3 : 1 ≤ n₃
    · exact mk 0 1 (by omega) hx3 (by omega) (by omega)
    · by_cases hx2 : 2 ≤ n₂
      · exact mk 2 0 hx2 (by omega) (by omega) (by omega)
      · exfalso
        have hn2_eq : n₂ = 1 := by omega
        have hn3_eq : n₃ = 0 := by omega
        rcases hp with ⟨hpe, _⟩ | ⟨hpo, hpr⟩
        · exact hno2 hpe (by omega) hn2_eq hn3_eq
        · rcases hpr with hr | hr <;> omega
  by_cases h2 : r5 = 2
  · by_cases hx3 : 2 ≤ n₃
    · exact mk 0 2 (by omega) hx3 (by omega) (by omega)
    · by_cases hx21 : 2 ≤ n₂ ∧ 1 ≤ n₃
      · exact mk 2 1 hx21.1 hx21.2 (by omega) (by omega)
      · by_cases hx24 : 4 ≤ n₂
        · exact mk 4 0 hx24 (by omega) (by omega) (by omega)
        · exfalso
          by_cases hn3_0 : n₃ = 0
          · by_cases hn2_1 : n₂ = 1
            · rcases hp with ⟨hpe, _⟩ | ⟨hpo, hpr⟩
              · exact hno2 hpe (by omega) hn2_1 hn3_0
              · rcases hpr with hr | hr <;> omega
            · by_cases hn2_2 : n₂ = 2
              · rcases hp with ⟨hpe, hpr⟩ | ⟨hpo, _⟩
                · rcases hpr with hr | hr <;> omega
                · exact hno5 hpo (by omega) hn2_2 hn3_0
              · rcases hp with ⟨_, hpr⟩ | ⟨_, hpr⟩ <;> rcases hpr with hr | hr <;> omega
          · have hn3_1 : n₃ = 1 := by omega
            by_cases hn2_0 : n₂ = 0
            · rcases hp with ⟨hpe, hpr⟩ | ⟨hpo, _⟩
              · rcases hpr with hr | hr <;> omega
              · exact hno4 hpo (by omega) hn2_0 hn3_1
            · rcases hp with ⟨_, hpr⟩ | ⟨_, hpr⟩ <;> rcases hpr with hr | hr <;> omega
  by_cases h3 : r5 = 3
  · by_cases hx2 : 1 ≤ n₂
    · exact mk 1 0 hx2 (by omega) (by omega) (by omega)
    · by_cases hx3 : 3 ≤ n₃
      · exact mk 0 3 (by omega) hx3 (by omega) (by omega)
      · exfalso
        have hn2_0 : n₂ = 0 := by omega
        by_cases hn3_2 : n₃ = 2
        · rcases hp with ⟨hpe, _⟩ | ⟨hpo, hpr⟩
          · exact hno3 hpe (by omega) hn2_0 hn3_2
          · rcases hpr with hr | hr <;> omega
        · rcases hp with ⟨_, hpr⟩ | ⟨_, hpr⟩ <;> rcases hpr with hr | hr <;> omega
  · have h4 : r5 = 4 := by omega
    by_cases hx11 : 1 ≤ n₂ ∧ 1 ≤ n₃
    · exact mk 1 1 hx11.1 hx11.2 (by omega) (by omega)
    · by_cases hx23 : 3 ≤ n₂
      · exact mk 3 0 hx23 (by omega) (by omega) (by omega)
      · by_cases hx34 : 4 ≤ n₃
        · exact mk 0 4 (by omega) hx34 (by omega) (by omega)
        · exfalso
          by_cases hn2_0 : n₂ = 0
          · by_cases hn3_1 : n₃ = 1
            · rcases hp with ⟨hpe, hpr⟩ | ⟨hpo, _⟩
              · rcases hpr with hr | hr <;> omega
              · exact hno4 hpo (by omega) hn2_0 hn3_1
            · by_cases hn3_2 : n₃ = 2
              · rcases hp with ⟨hpe, _⟩ | ⟨hpo, hpr⟩
                · exact hno3 hpe (by omega) hn2_0 hn3_2
                · rcases hpr with hr | hr <;> omega
              · rcases hp with ⟨_, hpr⟩ | ⟨_, hpr⟩ <;> rcases hpr with hr | hr <;> omega
          · have hn3_0 : n₃ = 0 := by omega
            by_cases hn2_2 : n₂ = 2
            · rcases hp with ⟨hpe, hpr⟩ | ⟨hpo, _⟩
              · rcases hpr with hr | hr <;> omega
              · exact hno5 hpo (by omega) hn2_2 hn3_0
            · rcases hp with ⟨_, hpr⟩ | ⟨_, hpr⟩ <;> rcases hpr with hr | hr <;> omega

/-- Theorem 13 (MASTER ARITHMETIC THEOREM): For EVERY `k ≥ 2` and EVERY `(n₁, n₂, n₃)` with
`n₁ + n₂ + n₃ = 2^k` avoiding the exact 3 rigid obstruction profiles, there exist `xᵢ ≤ nᵢ`
whose lifted `C_7`-ring cycle length is `2^(k+1)` or `2^(k+2)`. -/
theorem c7_pow2_ring_exact_classification (k n₁ n₂ n₃ : ℕ) (hk : 2 ≤ k)
    (hsum : n₁ + n₂ + n₃ = 2 ^ k) (hnotObs : ¬ IsC7RigidObstruction k n₁ n₂ n₃) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ n₁ ∧ x₂ ≤ n₂ ∧ x₃ ≤ n₃ ∧
      IsPow2CycleLen ((2 * n₁ + 3 * n₂ + 4 * n₃) + 5 * x₁ + 3 * x₂ + x₃) := by
  by_cases hall1 : n₁ = 2 ^ k
  · refine ⟨0, 0, 0, by omega, by omega, by omega, k + 1, by omega, ?_⟩
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  · by_cases hcase : 3 * n₁ ≤ n₂
    · have hnotI : ¬(n₁ = 0 ∧ n₃ = 0) := by
        rintro ⟨rfl, rfl⟩
        exact hnotObs (Or.inl ⟨rfl, by omega, rfl⟩)
      obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, heq⟩ :=
        c7_ring_caseA_solution k n₁ n₂ n₃ hk hsum hcase hnotI
      refine ⟨x₁, x₂, x₃, hx1, hx2, hx3, k + 2, by omega, ?_⟩
      have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      omega
    · obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, heq⟩ :=
        c7_ring_caseB_solution k n₁ n₂ n₃ hk hsum (by omega) (by omega) hnotObs
      refine ⟨x₁, x₂, x₃, hx1, hx2, hx3, k + 2, by omega, ?_⟩
      have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      omega

/-- Theorem 14: Corollary — any `C_7`-quotient `2^k`-ring with `n₃ ≥ 3` ALWAYS lifts to a `2^m`-cycle. -/
theorem c7_ring_n3_ge_3_always_forces_pow2 (k n₁ n₂ n₃ : ℕ) (hk : 2 ≤ k)
    (hsum : n₁ + n₂ + n₃ = 2 ^ k) (hn3 : 3 ≤ n₃) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ n₁ ∧ x₂ ≤ n₂ ∧ x₃ ≤ n₃ ∧
      IsPow2CycleLen ((2 * n₁ + 3 * n₂ + 4 * n₃) + 5 * x₁ + 3 * x₂ + x₃) := by
  apply c7_pow2_ring_exact_classification k n₁ n₂ n₃ hk hsum
  unfold IsC7RigidObstruction
  omega

/-- Theorem 15: Corollary — any `C_7`-quotient `2^k`-ring with `n₂ ≥ 1` and `n₃ ≥ 1` ALWAYS lifts to a `2^m`-cycle. -/
theorem c7_ring_mixed_n2_n3_always_forces_pow2 (k n₁ n₂ n₃ : ℕ) (hk : 2 ≤ k)
    (hsum : n₁ + n₂ + n₃ = 2 ^ k) (hn2 : 1 ≤ n₂) (hn3 : 1 ≤ n₃) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ n₁ ∧ x₂ ≤ n₂ ∧ x₃ ≤ n₃ ∧
      IsPow2CycleLen ((2 * n₁ + 3 * n₂ + 4 * n₃) + 5 * x₁ + 3 * x₂ + x₃) := by
  apply c7_pow2_ring_exact_classification k n₁ n₂ n₃ hk hsum
  unfold IsC7RigidObstruction
  omega

/-! ## Part C: Graph-Theoretic Simple-Cycle Realization on `SimpleGraph V` -/

/-- Adjacency chain predicate for a list of intermediate vertices `rest` from `a` to `b`. -/
def ChainAdj {V : Type*} (G : SimpleGraph V) (a : V) : List V → V → Prop
  | [], b => G.Adj a b
  | c :: cs, b => G.Adj a c ∧ ChainAdj G c cs b

/-- Construct a `G.Walk a b` from an adjacency chain `ChainAdj G a rest b`. -/
def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V), ChainAdj G a rest b → G.Walk a b
  | _, [], _, h => Walk.cons h Walk.nil
  | _, c :: cs, b, h => Walk.cons h.1 (walkOfChain c cs b h.2)

lemma walkOfChain_edges_nil {V : Type*} {G : SimpleGraph V}
    (a b : V) (h : ChainAdj G a [] b) :
    (walkOfChain a [] b h).edges = [s(a, b)] := rfl

lemma walkOfChain_length {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b) :
    (walkOfChain a rest b h).length = rest.length + 1 := by
  induction rest generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp [walkOfChain, ih c h.2]

lemma walkOfChain_support {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b) :
    (walkOfChain a rest b h).support = a :: (rest ++ [b]) := by
  induction rest generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp [walkOfChain, ih c h.2]

lemma mem_edges_walkOfChain_endpoints {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b) (e : Sym2 V)
    (he : e ∈ (walkOfChain a rest b h).edges) :
    ∀ x ∈ e, x ∈ a :: (rest ++ [b]) := by
  induction rest generalizing a with
  | nil =>
    rw [walkOfChain_edges_nil, List.mem_singleton] at he
    subst he
    intro x hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | htail
    · intro x hx
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> simp
    · intro x hx
      exact List.mem_cons_of_mem a (ih c h.2 htail x hx)

lemma walkOfChain_edges_nodup_of_nodup {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (b : V) (h : ChainAdj G a rest b)
    (hnodup : (a :: rest).Nodup)
    (hb : b ∉ rest)
    (hge : a = b → 2 ≤ rest.length) :
    (walkOfChain a rest b h).edges.Nodup := by
  induction rest generalizing a with
  | nil =>
    rw [walkOfChain_edges_nil]
    exact List.nodup_singleton _
  | cons c cs ih =>
    simp only [walkOfChain, Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      -- `s(a, c)` cannot appear in `(walkOfChain c cs b h.2).edges`
      have ha_not_in_c_cs : a ∉ c :: cs := (List.nodup_cons.mp hnodup).1
      have ha_in_tail : a ∈ c :: (cs ++ [b]) :=
        mem_edges_walkOfChain_endpoints c cs b h.2 s(a, c) hmem a (Sym2.mem_mk_left a c)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha_in_tail
      have hab : a = b := by
        rcases ha_in_tail with rfl | hcs | rfl
        · exact absurd (List.mem_cons_self ..) ha_not_in_c_cs
        · exact absurd (List.mem_cons_of_mem c hcs) ha_not_in_c_cs
        · rfl
      -- Since `a = b`, `cs` has length ≥ 1, and `s(a, c)` must equal the LAST edge `s(last, a)`
      have hcs_ge1 : 1 ≤ cs.length := by
        have := hge hab
        simp only [List.length_cons] at this
        omega
      -- Every edge in `walkOfChain c cs a` containing `a` must be the final edge,
      -- because `a ∉ c :: cs`!
      have hlast : ∀ (u : V) (ds : List V) (hd : ChainAdj G u ds a),
          a ∉ u :: ds → s(a, c) ∈ (walkOfChain u ds a hd).edges →
          (ds = [] ∧ u = c) ∨ c ∈ ds := by
        intro u ds hd hau hme
        induction ds generalizing u with
        | nil =>
          rw [walkOfChain_edges_nil, List.mem_singleton] at hme
          have hc_in : c ∈ s(u, a) := by rw [← hme]; exact Sym2.mem_mk_right a c
          simp only [Sym2.mem_iff] at hc_in
          rcases hc_in with rfl | rfl
          · left; exact ⟨rfl, rfl⟩
          · exact absurd (List.mem_cons_self ..) ha_not_in_c_cs
        | cons d ds' ihd =>
          simp only [walkOfChain, Walk.edges_cons, List.mem_cons] at hme
          rcases hme with hfirst | hrest
          · have ha_in_ud : a ∈ s(u, d) := by rw [← hfirst]; exact Sym2.mem_mk_left a c
            simp only [Sym2.mem_iff] at ha_in_ud
            rcases ha_in_ud with rfl | rfl
            · exact absurd (List.mem_cons_self ..) hau
            · exact absurd (List.mem_cons_of_mem u (List.mem_cons_self ..)) hau
          · have hau' : a ∉ d :: ds' := fun h1 => hau (List.mem_cons_of_mem u h1)
            rcases ihd d hd.2 hau' hrest with ⟨rfl, rfl⟩ | hcin
            · right; exact List.mem_cons_self ..
            · right; exact List.mem_cons_of_mem d hcin
      subst hab
      rcases hlast c cs h.2 ha_not_in_c_cs hmem with ⟨rfl, _⟩ | hc_in_cs
      · simp at hcs_ge1
      · exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 hc_in_cs
    · apply ih c h.2 (List.nodup_cons.mp hnodup).2
      · intro hbc
        exact hb (List.mem_cons_of_mem c hbc)
      · intro hcb
        exfalso
        exact hb (hcb ▸ List.mem_cons_self ..)

/-- Theorem 16 (Cyclic List to `Walk.IsCycle` Builder): Any `Nodup` cyclic list `a :: rest` of length
`≥ 3` with `ChainAdj G a rest a` yields a genuine simple cycle `p : G.Walk a a` of length `rest.length + 1`. -/
theorem walkOfChain_isCycle {V : Type*} {G : SimpleGraph V}
    (a : V) (rest : List V) (h : ChainAdj G a rest a)
    (hlen : 2 ≤ rest.length) (hnodup : (a :: rest).Nodup) :
    (walkOfChain a rest a h).IsCycle ∧ (walkOfChain a rest a h).length = rest.length + 1 := by
  have ha_not_in : a ∉ rest := (List.nodup_cons.mp hnodup).1
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
  have hedges : (walkOfChain a rest a h).edges.Nodup :=
    walkOfChain_edges_nodup_of_nodup a rest a h hnodup ha_not_in (fun _ => hlen)
  have hne : walkOfChain a rest a h ≠ Walk.nil := by
    intro hnil
    have h0 := congrArg Walk.length hnil
    rw [walkOfChain_length] at h0
    simp at h0
  have htail : (walkOfChain a rest a h).support.tail.Nodup := by
    rw [walkOfChain_support, List.tail_cons]
    exact List.nodup_append.mpr ⟨hrest_nodup, List.nodup_singleton a, by
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxa
      subst hxa
      exact ha_not_in hx⟩
  exact ⟨⟨⟨⟨hedges⟩, hne⟩, htail⟩, walkOfChain_length a rest a h⟩

/-- Helper: Concatenating two adjacency chains `ChainAdj G a xs b` and `ChainAdj G b ys c`
gives `ChainAdj G a (xs ++ b :: ys) c`. -/
lemma chainAdj_append {V : Type*} {G : SimpleGraph V}
    (a b c : V) (xs ys : List V)
    (h1 : ChainAdj G a xs b) (h2 : ChainAdj G b ys c) :
    ChainAdj G a (xs ++ b :: ys) c := by
  induction xs generalizing a with
  | nil => exact ⟨h1, h2⟩
  | cons x xs' ih => exact ⟨h1.1, ih x h1.2⟩

/-- Helper: `List.range (e + 1)` decomposed as `0 :: ((List.range (e - 1)).map (· + 1) ++ [e])` for `e ≥ 1`. -/
lemma list_range_split (e : ℕ) (he : 1 ≤ e) :
    List.range (e + 1) = 0 :: ((List.range (e - 1)).map (· + 1) ++ [e]) := by
  cases e with
  | zero => omega
  | succ e' =>
    rw [Nat.add_sub_cancel, List.range_succ_eq_map, List.range_succ, List.map_append, List.map_singleton]

/-- A `C_7` block inside `G : SimpleGraph V` with distinguished entry/exit ports `pin ≠ pout`
of port distance `d ∈ {1, 2, 3}`. -/
structure C7Block {V : Type*} (G : SimpleGraph V) where
  verts : Fin 7 → V
  hinj : Function.Injective verts
  hadj : ∀ i : Fin 7, G.Adj (verts i) (verts ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩)
  pin : Fin 7
  pout : Fin 7
  hne : pin ≠ pout

/-- Distance class `1, 2, 3` on `C_7` between `pin` and `pout`. -/
def C7Block.distClass {V : Type*} {G : SimpleGraph V} (B : C7Block G) : ℕ :=
  let d := (B.pout.val + 7 - B.pin.val) % 7
  min d (7 - d)

lemma C7Block.distClass_range {V : Type*} {G : SimpleGraph V} (B : C7Block G) :
    B.distClass = 1 ∨ B.distClass = 2 ∨ B.distClass = 3 := by
  have h1 := B.pin.isLt
  have h2 := B.pout.isLt
  have hne : B.pin.val ≠ B.pout.val := fun h => B.hne (Fin.ext h)
  unfold C7Block.distClass
  dsimp only
  omega

/-- Forward arc of `steps` steps along a `C_7` block starting at `start`, returning the `steps - 1`
strictly interior vertices. -/
def c7FwdInterior {V : Type*} {G : SimpleGraph V} (B : C7Block G) (start : Fin 7) (steps : ℕ) : List V :=
  (List.range (steps - 1)).map fun j =>
    B.verts ⟨(start.val + j + 1) % 7, Nat.mod_lt _ (by omega)⟩

/-- Backward arc of `steps` steps along a `C_7` block starting at `start`, returning the `steps - 1`
strictly interior vertices. -/
def c7BwdInterior {V : Type*} {G : SimpleGraph V} (B : C7Block G) (start : Fin 7) (steps : ℕ) : List V :=
  (List.range (steps - 1)).map fun j =>
    B.verts ⟨(start.val + 7 * steps - (j + 1)) % 7, Nat.mod_lt _ (by omega)⟩

lemma c7FwdInterior_chainAdj {V : Type*} {G : SimpleGraph V} (B : C7Block G)
    (start : Fin 7) (steps : ℕ) (hsteps : 1 ≤ steps) :
    ChainAdj G (B.verts start) (c7FwdInterior B start steps)
      (B.verts ⟨(start.val + steps) % 7, Nat.mod_lt _ (by omega)⟩) := by
  induction steps generalizing start with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [c7FwdInterior, Nat.add_sub_cancel, List.range_zero, List.map_nil, ChainAdj]
      exact B.hadj start
    | succ m' =>
      have hlist : c7FwdInterior B start (m' + 2) =
          B.verts ⟨(start.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ ::
            c7FwdInterior B ⟨(start.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ (m' + 1) := by
        unfold c7FwdInterior
        have hsub : m' + 2 - 1 = m' + 1 := rfl
        have hsub2 : m' + 1 - 1 = m' := rfl
        rw [hsub, hsub2, List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons ?_ ?_
        · congr 1
        · apply List.map_congr_left
          intro j _
          dsimp; congr 1; apply Fin.ext; dsimp; omega
      rw [hlist]
      refine ⟨B.hadj start, ?_⟩
      have hnext := ih ⟨(start.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ (by omega)
      have heq : (⟨(((start.val + 1) % 7) + (m' + 1)) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
          ⟨(start.val + (m' + 2)) % 7, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; omega
      rwa [heq] at hnext

lemma c7BwdInterior_chainAdj {V : Type*} {G : SimpleGraph V} (B : C7Block G)
    (start : Fin 7) (steps : ℕ) (hsteps : 1 ≤ steps) :
    ChainAdj G (B.verts start) (c7BwdInterior B start steps)
      (B.verts ⟨(start.val + 7 * steps - steps) % 7, Nat.mod_lt _ (by omega)⟩) := by
  induction steps generalizing start with
  | zero => omega
  | succ m ih =>
    have hprev : ∀ i : Fin 7,
        G.Adj (B.verts i) (B.verts ⟨(i.val + 6) % 7, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h1 := B.hadj ⟨(i.val + 6) % 7, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨(((i.val + 6) % 7) + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by
        apply Fin.ext; dsimp; omega
      rw [heq] at h1
      exact h1.symm
    cases m with
    | zero =>
      simp only [c7BwdInterior, Nat.add_sub_cancel, List.range_zero, List.map_nil, ChainAdj]
      have h1 := hprev start
      have heq : (⟨(start.val + 6) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
          ⟨(start.val + 7 * 1 - 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
      rwa [heq] at h1
    | succ m' =>
      have hlist : c7BwdInterior B start (m' + 2) =
          B.verts ⟨(start.val + 6) % 7, Nat.mod_lt _ (by omega)⟩ ::
            c7BwdInterior B ⟨(start.val + 6) % 7, Nat.mod_lt _ (by omega)⟩ (m' + 1) := by
        unfold c7BwdInterior
        have hsub : m' + 2 - 1 = m' + 1 := rfl
        have hsub2 : m' + 1 - 1 = m' := rfl
        rw [hsub, hsub2, List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons ?_ ?_
        · congr 1; apply Fin.ext; dsimp; omega
        · apply List.map_congr_left
          intro j hj
          have hjlt : j < m' := List.mem_range.mp hj
          dsimp; congr 1; apply Fin.ext; dsimp; omega
      rw [hlist]
      refine ⟨hprev start, ?_⟩
      have hnext := ih ⟨(start.val + 6) % 7, Nat.mod_lt _ (by omega)⟩ (by omega)
      have heq : (⟨(((start.val + 6) % 7) + 7 * (m' + 1) - (m' + 1)) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
          ⟨(start.val + 7 * (m' + 2) - (m' + 2)) % 7, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; omega
      rwa [heq] at hnext

/-- Theorem 17 (`C_7` Arc Dichotomy): For any `C_7` block in `SimpleGraph V` with `pin ≠ pout`,
both the short arc (length `d`) and the long arc (length `7 - d`) exist as `Nodup` adjacency chains
lying strictly inside `Set.range B.verts`. -/
theorem c7_block_two_arcs {V : Type*} {G : SimpleGraph V} (B : C7Block G) :
    ∃ (shortInt longInt : List V),
      shortInt.length = B.distClass - 1 ∧
      longInt.length = (7 - B.distClass) - 1 ∧
      ChainAdj G (B.verts B.pin) shortInt (B.verts B.pout) ∧
      ChainAdj G (B.verts B.pin) longInt (B.verts B.pout) ∧
      (B.verts B.pin :: (shortInt ++ [B.verts B.pout])).Nodup ∧
      (B.verts B.pin :: (longInt ++ [B.verts B.pout])).Nodup ∧
      (∀ v ∈ B.verts B.pin :: (shortInt ++ [B.verts B.pout]), v ∈ Set.range B.verts) ∧
      (∀ v ∈ B.verts B.pin :: (longInt ++ [B.verts B.pout]), v ∈ Set.range B.verts) := by
  set d := (B.pout.val + 7 - B.pin.val) % 7 with hd_def
  have hd_pos : 1 ≤ d ∧ d ≤ 6 := by
    have h1 := B.pin.isLt; have h2 := B.pout.isLt
    have hne : B.pin.val ≠ B.pout.val := fun h => B.hne (Fin.ext h)
    omega
  have hfwd_end : (⟨(B.pin.val + d) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = B.pout := by
    apply Fin.ext; dsimp; have h1 := B.pin.isLt; have h2 := B.pout.isLt; omega
  have hbwd_end : (⟨(B.pin.val + 7 * (7 - d) - (7 - d)) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = B.pout := by
    have hmod : (B.pin.val + 7 * (7 - d) - (7 - d)) % 7 = (B.pin.val + d) % 7 := by omega
    have hfin : (⟨(B.pin.val + 7 * (7 - d) - (7 - d)) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) =
        ⟨(B.pin.val + d) % 7, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
    exact hfin.trans hfwd_end
  have hfwd_adj : ChainAdj G (B.verts B.pin) (c7FwdInterior B B.pin d) (B.verts B.pout) := by
    rw [← hfwd_end]; exact c7FwdInterior_chainAdj B B.pin d hd_pos.1
  have hbwd_adj : ChainAdj G (B.verts B.pin) (c7BwdInterior B B.pin (7 - d)) (B.verts B.pout) := by
    rw [← hbwd_end]; exact c7BwdInterior_chainAdj B B.pin (7 - d) (by omega)
  have hfwd_nodup : (B.verts B.pin :: (c7FwdInterior B B.pin d ++ [B.verts B.pout])).Nodup := by
    have hmap : B.verts B.pin :: (c7FwdInterior B B.pin d ++ [B.verts B.pout]) =
        (List.range (d + 1)).map (fun j => B.verts ⟨(B.pin.val + j) % 7, Nat.mod_lt _ (by omega)⟩) := by
      rw [list_range_split d hd_pos.1, List.map_cons, List.map_append, List.map_map, List.map_singleton]
      unfold c7FwdInterior
      refine congrArg₂ List.cons ?_ (congrArg₂ List.append ?_ ?_)
      · congr 1; apply Fin.ext; dsimp; have := B.pin.isLt; omega
      · apply List.map_congr_left; intro j _; dsimp; congr 1
      · rw [hfwd_end]
    rw [hmap]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
    have hxlt : x < d + 1 := List.mem_range.mp hx
    have hylt : y < d + 1 := List.mem_range.mp hy
    have hfin := B.hinj hxy
    have hval : (B.pin.val + x) % 7 = (B.pin.val + y) % 7 := congrArg Fin.val hfin
    omega
  have hbwd_nodup : (B.verts B.pin :: (c7BwdInterior B B.pin (7 - d) ++ [B.verts B.pout])).Nodup := by
    have hmap : B.verts B.pin :: (c7BwdInterior B B.pin (7 - d) ++ [B.verts B.pout]) =
        (List.range (7 - d + 1)).map (fun j =>
          B.verts ⟨(B.pin.val + 7 * (7 - d) - j) % 7, Nat.mod_lt _ (by omega)⟩) := by
      rw [list_range_split (7 - d) (by omega), List.map_cons, List.map_append, List.map_map, List.map_singleton]
      unfold c7BwdInterior
      refine congrArg₂ List.cons ?_ (congrArg₂ List.append ?_ ?_)
      · congr 1; apply Fin.ext; dsimp; have := B.pin.isLt; omega
      · apply List.map_congr_left; intro j _; rfl
      · rw [hbwd_end]
    rw [hmap]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
    have hxlt : x < 7 - d + 1 := List.mem_range.mp hx
    have hylt : y < 7 - d + 1 := List.mem_range.mp hy
    have hfin := B.hinj hxy
    have hval : (B.pin.val + 7 * (7 - d) - x) % 7 = (B.pin.val + 7 * (7 - d) - y) % 7 :=
      congrArg Fin.val hfin
    omega
  have hfwd_mem : ∀ v ∈ B.verts B.pin :: (c7FwdInterior B B.pin d ++ [B.verts B.pout]),
      v ∈ Set.range B.verts := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, c7FwdInterior, List.mem_map] at hv
    rcases hv with rfl | ⟨j, _, rfl⟩ | rfl
    · exact ⟨B.pin, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨B.pout, rfl⟩
  have hbwd_mem : ∀ v ∈ B.verts B.pin :: (c7BwdInterior B B.pin (7 - d) ++ [B.verts B.pout]),
      v ∈ Set.range B.verts := by
    intro v hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, c7BwdInterior, List.mem_map] at hv
    rcases hv with rfl | ⟨j, _, rfl⟩ | rfl
    · exact ⟨B.pin, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨B.pout, rfl⟩
  have hdc_eq : B.distClass = min d (7 - d) := rfl
  by_cases hle : d ≤ 3
  · have hdc : B.distClass = d := by rw [hdc_eq]; omega
    refine ⟨c7FwdInterior B B.pin d, c7BwdInterior B B.pin (7 - d), ?_, ?_,
      hfwd_adj, hbwd_adj, hfwd_nodup, hbwd_nodup, hfwd_mem, hbwd_mem⟩
    · simp [c7FwdInterior, hdc]
    · simp [c7BwdInterior, hdc]
  · have hdc : B.distClass = 7 - d := by rw [hdc_eq]; omega
    refine ⟨c7BwdInterior B B.pin (7 - d), c7FwdInterior B B.pin d, ?_, ?_,
      hbwd_adj, hfwd_adj, hbwd_nodup, hfwd_nodup, hbwd_mem, hfwd_mem⟩
    · simp [c7BwdInterior, hdc]
    · simp only [c7FwdInterior, List.length_map, List.length_range]; omega

/-- A ring of `r ≥ 2` pairwise vertex-disjoint `C_7` blocks connected cyclically by inter-block edges. -/
structure C7Ring {V : Type*} (G : SimpleGraph V) (r : ℕ) where
  hr : 2 ≤ r
  blocks : Fin r → C7Block G
  disjoint : ∀ i j : Fin r, i ≠ j → Disjoint (Set.range (blocks i).verts) (Set.range (blocks j).verts)
  bridges : ∀ i : Fin r,
    G.Adj ((blocks i).verts (blocks i).pout)
      ((blocks ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).verts
        (blocks ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩).pin)

/-- General ring-of-segments builder: given `r ≥ 2` pairwise disjoint vertex segments
`a_i :: int_i ++ [b_i]` with `ChainAdj G a_i int_i b_i` and cyclic bridge edges `G.Adj b_i a_{i+1}`,
concatenating them produces a genuine simple cycle (`p.IsCycle`) of length `∑ i, (int_i.length + 2)`. -/
theorem segment_ring_realizes_simple_cycle {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    (a b : Fin r → V) (seg : Fin r → List V)
    (hchain : ∀ i : Fin r, ChainAdj G (a i) (seg i) (b i))
    (hbridge : ∀ i : Fin r, G.Adj (b i) (a ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (hnodup_each : ∀ i : Fin r, (a i :: (seg i ++ [b i])).Nodup)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      ∀ v, v ∈ a i :: (seg i ++ [b i]) → v ∉ a j :: (seg j ++ [b j])) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = ∑ i : Fin r, (seg i).length + 2 * r := by
  -- Build concatenated interior list for indices `m, m+1, ..., r-1` ending at `a 0`
  have hbuild : ∀ (gap m : ℕ) (hm : m < r), r - 1 - m = gap →
      ∃ rest : List V,
        ChainAdj G (a ⟨m, hm⟩) rest (a ⟨0, by omega⟩) ∧
        rest.length + 1 = ∑ i : Fin r with m ≤ i.val, ((seg i).length + 2) ∧
        (a ⟨m, hm⟩ :: rest).Nodup ∧
        (∀ v ∈ a ⟨m, hm⟩ :: rest, ∃ i : Fin r, m ≤ i.val ∧ v ∈ a i :: (seg i ++ [b i])) := by
    intro gap
    induction gap with
    | zero =>
      intro m hm hgap
      have hmr : m = r - 1 := by omega
      refine ⟨seg ⟨m, hm⟩ ++ [b ⟨m, hm⟩], ?_, ?_, ?_, ?_⟩
      · have hwrap : (⟨(m + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ := by
          ext; dsimp
          have hm1 : m + 1 = r := by omega
          rw [hm1, Nat.mod_self]
        have hb := hbridge ⟨m, hm⟩
        rw [hwrap] at hb
        exact chainAdj_append (a ⟨m, hm⟩) (b ⟨m, hm⟩) (a ⟨0, by omega⟩) (seg ⟨m, hm⟩) [] (hchain ⟨m, hm⟩) hb
      · have hfilt : (Finset.univ.filter (fun i : Fin r => m ≤ i.val)) = {⟨m, hm⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        simp
      · exact hnodup_each ⟨m, hm⟩
      · intro v hv; exact ⟨⟨m, hm⟩, le_rfl, hv⟩
    | succ g ih =>
      intro m hm hgap
      have hm1 : m + 1 < r := by omega
      obtain ⟨rest', hch', hlen', hnd', hmem'⟩ := ih (m + 1) hm1 (by omega)
      refine ⟨seg ⟨m, hm⟩ ++ b ⟨m, hm⟩ :: a ⟨m + 1, hm1⟩ :: rest', ?_, ?_, ?_, ?_⟩
      · have hnext_eq : (⟨(m + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨m + 1, hm1⟩ := by
          ext; dsimp; rw [Nat.mod_eq_of_lt hm1]
        have hb := hbridge ⟨m, hm⟩
        rw [hnext_eq] at hb
        exact chainAdj_append (a ⟨m, hm⟩) (b ⟨m, hm⟩) (a ⟨0, by omega⟩)
          (seg ⟨m, hm⟩) (a ⟨m + 1, hm1⟩ :: rest') (hchain ⟨m, hm⟩) ⟨hb, hch'⟩
      · have hsplit : (Finset.univ.filter (fun i : Fin r => m ≤ i.val)) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin r => m + 1 ≤ i.val)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => m + 1 ≤ i.val) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem]
        simp only [List.length_append, List.length_cons] at hlen' ⊢
        omega
      · have hpart1 : (a ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ [b ⟨m, hm⟩])).Nodup := hnodup_each ⟨m, hm⟩
        have heq_list : a ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ b ⟨m, hm⟩ :: a ⟨m + 1, hm1⟩ :: rest') =
            (a ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ [b ⟨m, hm⟩])) ++ (a ⟨m + 1, hm1⟩ :: rest') := by
          simp [List.append_assoc]
        rw [heq_list]
        refine List.nodup_append.mpr ⟨hpart1, hnd', fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨j, hj, hxj⟩ := hmem' x hy
        have hne : (⟨m, hm⟩ : Fin r) ≠ j := by
          intro heq
          have : m = j.val := congrArg Fin.val heq
          omega
        exact hdisj ⟨m, hm⟩ j hne x hx hxj
      · intro v hv
        have heq_list : a ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ b ⟨m, hm⟩ :: a ⟨m + 1, hm1⟩ :: rest') =
            (a ⟨m, hm⟩ :: (seg ⟨m, hm⟩ ++ [b ⟨m, hm⟩])) ++ (a ⟨m + 1, hm1⟩ :: rest') := by
          simp [List.append_assoc]
        rw [heq_list, List.mem_append] at hv
        rcases hv with h1 | h2
        · exact ⟨⟨m, hm⟩, le_rfl, h1⟩
        · obtain ⟨j, hj, hvj⟩ := hmem' v h2
          exact ⟨j, by omega, hvj⟩
  obtain ⟨rest, hch, hlen, hnd, _⟩ := hbuild (r - 1) 0 (by omega) (by omega)
  have hsum_all : ∑ i : Fin r with 0 ≤ i.val, ((seg i).length + 2) =
      (∑ i : Fin r, (seg i).length) + 2 * r := by
    have hfilt : (Finset.univ.filter (fun i : Fin r => 0 ≤ i.val)) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.sum_add_distrib]
    simp [Finset.sum_const, mul_comm]
  have hlen2 : 2 ≤ rest.length := by
    rw [hsum_all] at hlen
    omega
  obtain ⟨hcyc, hwalklen⟩ := walkOfChain_isCycle (a ⟨0, by omega⟩) rest hch hlen2 hnd
  exact ⟨a ⟨0, by omega⟩, walkOfChain (a ⟨0, by omega⟩) rest (a ⟨0, by omega⟩) hch,
    hcyc, by omega⟩

/-- Theorem 18 (MASTER GRAPH-THEORETIC `C_7`-QUOTIENT THEOREM):
In ANY finite or infinite `SimpleGraph V`, if `G` contains a `2^k`-ring (`k ≥ 2`) of pairwise
vertex-disjoint `C_7` blocks whose port-distance counts `(n₁, n₂, n₃)` avoid the exact 3 rigid
obstruction profiles, then `G` unconditionally contains a simple cycle of length `2^(k+1)` or `2^(k+2)`. -/
theorem c7_good_pow2_ring_forces_pow2_cycle {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (R : C7Ring G (2 ^ k))
    (hnotObs : ¬ IsC7RigidObstruction k
      (Finset.univ.filter (fun i : Fin (2 ^ k) => (R.blocks i).distClass = 1)).card
      (Finset.univ.filter (fun i : Fin (2 ^ k) => (R.blocks i).distClass = 2)).card
      (Finset.univ.filter (fun i : Fin (2 ^ k) => (R.blocks i).distClass = 3)).card) :
    HasPow2Cycle G := by
  set S1 := Finset.univ.filter (fun i : Fin (2 ^ k) => (R.blocks i).distClass = 1)
  set S2 := Finset.univ.filter (fun i : Fin (2 ^ k) => (R.blocks i).distClass = 2)
  set S3 := Finset.univ.filter (fun i : Fin (2 ^ k) => (R.blocks i).distClass = 3)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [S1, S2, Finset.mem_filter] at hi1 hi2; omega
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro i hi1 hi3
    simp only [S1, S3, Finset.mem_filter] at hi1 hi3; omega
  have hdisj23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro i hi2 hi3
    simp only [S2, S3, Finset.mem_filter] at hi2 hi3; omega
  have hunion : S1 ∪ S2 ∪ S3 = Finset.univ := by
    ext i
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases (R.blocks i).distClass_range with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum_card : S1.card + S2.card + S3.card = 2 ^ k := by
    have hc : (S1 ∪ S2 ∪ S3).card = 2 ^ k := by rw [hunion]; simp
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12] at hc
    exact hc
  obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, hpow2⟩ :=
    c7_pow2_ring_exact_classification k S1.card S2.card S3.card hk hsum_card hnotObs
  -- Pick subsets `T1 ⊆ S1`, `T2 ⊆ S2`, `T3 ⊆ S3` of cardinalities `x₁, x₂, x₃` to take long arcs
  obtain ⟨T1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq hx1
  obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hx2
  obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq hx3
  -- Extract short/long arcs for each block via Classical.choose
  let arcs := fun i : Fin (2 ^ k) => c7_block_two_arcs (R.blocks i)
  let shortInt := fun i => (arcs i).choose
  let longInt := fun i => (arcs i).choose_spec.choose
  let useLong := fun i : Fin (2 ^ k) => i ∈ T1 ∨ i ∈ T2 ∨ i ∈ T3
  let seg := fun i : Fin (2 ^ k) =>
    if useLong i then longInt i else shortInt i
  have hreal := segment_ring_realizes_simple_cycle (G := G) R.hr
    (fun i => (R.blocks i).verts (R.blocks i).pin)
    (fun i => (R.blocks i).verts (R.blocks i).pout)
    seg
    (fun i => by
      dsimp only [seg]
      split_ifs
      · exact (arcs i).choose_spec.choose_spec.2.2.2.1
      · exact (arcs i).choose_spec.choose_spec.2.2.1)
    R.bridges
    (fun i => by
      dsimp only [seg]
      split_ifs
      · exact (arcs i).choose_spec.choose_spec.2.2.2.2.2.1
      · exact (arcs i).choose_spec.choose_spec.2.2.2.2.1)
    (fun i j hij v hvi hvj => by
      have hmem_i : v ∈ Set.range (R.blocks i).verts := by
        dsimp only [seg] at hvi
        split_ifs at hvi
        · exact (arcs i).choose_spec.choose_spec.2.2.2.2.2.2.2 v hvi
        · exact (arcs i).choose_spec.choose_spec.2.2.2.2.2.2.1 v hvi
      have hmem_j : v ∈ Set.range (R.blocks j).verts := by
        dsimp only [seg] at hvj
        split_ifs at hvj
        · exact (arcs j).choose_spec.choose_spec.2.2.2.2.2.2.2 v hvj
        · exact (arcs j).choose_spec.choose_spec.2.2.2.2.2.2.1 v hvj
      exact Set.disjoint_left.mp (R.disjoint i j hij) hmem_i hmem_j)
  obtain ⟨v, p, hcyc, hplen⟩ := hreal
  have hsh_len : ∀ i, (shortInt i).length = (R.blocks i).distClass - 1 :=
    fun i => (arcs i).choose_spec.choose_spec.1
  have hlg_len : ∀ i, (longInt i).length = (7 - (R.blocks i).distClass) - 1 :=
    fun i => (arcs i).choose_spec.choose_spec.2.1
  have hseg_sum : (∑ i : Fin (2 ^ k), (seg i).length) + 2 * 2 ^ k =
      (2 * S1.card + 3 * S2.card + 4 * S3.card) + 5 * x₁ + 3 * x₂ + x₃ := by
    have hsplit : ∑ i : Fin (2 ^ k), ((seg i).length + 2) =
        (∑ i ∈ S1, ((seg i).length + 2)) +
        (∑ i ∈ S2, ((seg i).length + 2)) +
        (∑ i ∈ S3, ((seg i).length + 2)) := by
      rw [← hunion,
          Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
          Finset.sum_union hdisj12]
    have hS1 : ∑ i ∈ S1, ((seg i).length + 2) = 2 * S1.card + 5 * x₁ := by
      have hterm : ∀ i ∈ S1, (seg i).length + 2 = 2 + (if i ∈ T1 then 5 else 0) := by
        intro i hi
        have hd1 : (R.blocks i).distClass = 1 := (Finset.mem_filter.mp hi).2
        have hnot2 : i ∉ T2 := fun h => Finset.disjoint_left.mp hdisj12 hi (hT2_sub h)
        have hnot3 : i ∉ T3 := fun h => Finset.disjoint_left.mp hdisj13 hi (hT3_sub h)
        have hsh : (shortInt i).length = 0 := by rw [hsh_len i, hd1]
        have hlg : (longInt i).length = 5 := by rw [hlg_len i, hd1]
        dsimp only [seg, useLong]
        by_cases ht : i ∈ T1 <;> simp [ht, hnot2, hnot3, hsh, hlg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT1_sub, Finset.sum_const, smul_eq_mul,
          hT1_card]
      ring
    have hS2 : ∑ i ∈ S2, ((seg i).length + 2) = 3 * S2.card + 3 * x₂ := by
      have hterm : ∀ i ∈ S2, (seg i).length + 2 = 3 + (if i ∈ T2 then 3 else 0) := by
        intro i hi
        have hd2 : (R.blocks i).distClass = 2 := (Finset.mem_filter.mp hi).2
        have hnot1 : i ∉ T1 := fun h => Finset.disjoint_right.mp hdisj12 hi (hT1_sub h)
        have hnot3 : i ∉ T3 := fun h => Finset.disjoint_left.mp hdisj23 hi (hT3_sub h)
        have hsh : (shortInt i).length = 1 := by rw [hsh_len i, hd2]
        have hlg : (longInt i).length = 4 := by rw [hlg_len i, hd2]
        dsimp only [seg, useLong]
        by_cases ht : i ∈ T2 <;> simp [ht, hnot1, hnot3, hsh, hlg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT2_sub, Finset.sum_const, smul_eq_mul,
          hT2_card]
      ring
    have hS3 : ∑ i ∈ S3, ((seg i).length + 2) = 4 * S3.card + x₃ := by
      have hterm : ∀ i ∈ S3, (seg i).length + 2 = 4 + (if i ∈ T3 then 1 else 0) := by
        intro i hi
        have hd3 : (R.blocks i).distClass = 3 := (Finset.mem_filter.mp hi).2
        have hnot1 : i ∉ T1 := fun h => Finset.disjoint_right.mp hdisj13 hi (hT1_sub h)
        have hnot2 : i ∉ T2 := fun h => Finset.disjoint_right.mp hdisj23 hi (hT2_sub h)
        have hsh : (shortInt i).length = 2 := by rw [hsh_len i, hd3]
        have hlg : (longInt i).length = 3 := by rw [hlg_len i, hd3]
        dsimp only [seg, useLong]
        by_cases ht : i ∈ T3 <;> simp [ht, hnot1, hnot2, hsh, hlg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT3_sub, Finset.sum_const, smul_eq_mul,
          hT3_card]
      ring
    have htotal : (∑ i : Fin (2 ^ k), (seg i).length) + 2 * 2 ^ k =
        ∑ i : Fin (2 ^ k), ((seg i).length + 2) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const, mul_comm]
    rw [htotal, hsplit, hS1, hS2, hS3]
    omega
  exact ⟨v, p, hcyc, by rw [hplen, hseg_sum]; exact hpow2⟩

/-- An independent ear-detour system on a cycle of `m ≥ 2` segments in `SimpleGraph V`:
each segment `i : Fin m` has a base arc `baseInt i` and an alternative detour arc `detourInt i`
of length `(baseInt i).length + δ`, pairwise vertex-disjoint across segments. -/
structure IndependentDetourSystem {V : Type*} (G : SimpleGraph V) (m δ : ℕ) where
  hm : 2 ≤ m
  a : Fin m → V
  b : Fin m → V
  baseInt : Fin m → List V
  detourInt : Fin m → List V
  hbase_adj : ∀ i, ChainAdj G (a i) (baseInt i) (b i)
  hdet_adj : ∀ i, ChainAdj G (a i) (detourInt i) (b i)
  hbridge : ∀ i : Fin m, G.Adj (b i) (a ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
  hbase_nodup : ∀ i, (a i :: (baseInt i ++ [b i])).Nodup
  hdet_nodup : ∀ i, (a i :: (detourInt i ++ [b i])).Nodup
  hdelta : ∀ i, (detourInt i).length = (baseInt i).length + δ
  hdisj : ∀ i j : Fin m, i ≠ j →
    ∀ v, (v ∈ a i :: (baseInt i ++ [b i]) ∨ v ∈ a i :: (detourInt i ++ [b i])) →
         ¬(v ∈ a j :: (baseInt j ++ [b j]) ∨ v ∈ a j :: (detourInt j ++ [b j]))

/-- Base cycle length of an `IndependentDetourSystem`. -/
def IndependentDetourSystem.baseLen {V : Type*} {G : SimpleGraph V} {m δ : ℕ}
    (D : IndependentDetourSystem G m δ) : ℕ :=
  (∑ i : Fin m, (D.baseInt i).length) + 2 * m

/-- Theorem 19 (Independent Ear-Detour Realization): For ANY `t ≤ m`, an `IndependentDetourSystem`
in `SimpleGraph V` realizes a genuine simple cycle (`p.IsCycle`) of length `D.baseLen + δ * t`. -/
theorem independent_detour_realizes_ap {V : Type*} {G : SimpleGraph V} {m δ : ℕ}
    (D : IndependentDetourSystem G m δ) (t : ℕ) (ht : t ≤ m) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = D.baseLen + δ * t := by
  have hcard : t ≤ (Finset.univ : Finset (Fin m)).card := by simpa using ht
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard
  let seg := fun i : Fin m => if i ∈ S then D.detourInt i else D.baseInt i
  have hreal := segment_ring_realizes_simple_cycle (G := G) D.hm D.a D.b seg
    (fun i => by dsimp only [seg]; split_ifs; exact D.hdet_adj i; exact D.hbase_adj i)
    D.hbridge
    (fun i => by dsimp only [seg]; split_ifs; exact D.hdet_nodup i; exact D.hbase_nodup i)
    (fun i j hij v hvi hvj => by
      have hi : v ∈ D.a i :: (D.baseInt i ++ [D.b i]) ∨ v ∈ D.a i :: (D.detourInt i ++ [D.b i]) := by
        dsimp only [seg] at hvi; split_ifs at hvi
        · exact Or.inr hvi
        · exact Or.inl hvi
      have hj : v ∈ D.a j :: (D.baseInt j ++ [D.b j]) ∨ v ∈ D.a j :: (D.detourInt j ++ [D.b j]) := by
        dsimp only [seg] at hvj; split_ifs at hvj
        · exact Or.inr hvj
        · exact Or.inl hvj
      exact D.hdisj i j hij v hi hj)
  obtain ⟨v, p, hcyc, hplen⟩ := hreal
  have hsum : ∑ i : Fin m, (seg i).length = (∑ i : Fin m, (D.baseInt i).length) + δ * t := by
    have hterm : ∀ i : Fin m, (seg i).length = (D.baseInt i).length + (if i ∈ S then δ else 0) := by
      intro i; dsimp only [seg]; split_ifs
      · exact D.hdelta i
      · omega
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hScard, mul_comm]
  refine ⟨v, p, hcyc, ?_⟩
  unfold IndependentDetourSystem.baseLen
  omega

/-- Theorem 20 (MASTER GRAPH-THEORETIC EAR-DETOUR DYADIC FORCING THEOREM):
Combining `independent_detour_realizes_ap` with Part A's modular AP forcing:
any `SimpleGraph V` containing an independent ear-detour system of step `δ ∈ {1, 2, 3, 5}`
meeting the sharp dyadic span threshold unconditionally contains a `2^k`-cycle (`k ≥ 2`). -/
theorem independent_detours_force_pow2_cycle {V : Type*} {G : SimpleGraph V} {m δ : ℕ}
    (D : IndependentDetourSystem G m δ)
    (hcond :
      (δ = 1 ∧ 3 ≤ D.baseLen ∧ D.baseLen - 1 ≤ m)
      ∨ (δ = 2 ∧ 4 ≤ D.baseLen ∧ D.baseLen % 2 = 0 ∧ D.baseLen ≤ 2 * m)
      ∨ (δ = 3 ∧ 2 ≤ D.baseLen ∧ D.baseLen % 3 ≠ 0 ∧ 3 * D.baseLen ≤ 3 * m)
      ∨ (δ = 5 ∧ 2 ≤ D.baseLen ∧ D.baseLen % 5 ≠ 0 ∧ 15 * D.baseLen ≤ 5 * m)) :
    HasPow2Cycle G := by
  rcases hcond with ⟨rfl, hA, hm⟩ | ⟨rfl, hA, he, hm⟩ | ⟨rfl, hA, hnd, hm⟩ | ⟨rfl, hA, hnd, hm⟩
  · obtain ⟨t, ht, hp2⟩ := ap_step1_dyadic_forcing D.baseLen m hA hm
    obtain ⟨v, p, hcyc, hlen⟩ := independent_detour_realizes_ap D t ht
    exact ⟨v, p, hcyc, by simpa [hlen] using hp2⟩
  · obtain ⟨t, ht, hp2⟩ := ap_step2_dyadic_forcing D.baseLen m hA he hm
    obtain ⟨v, p, hcyc, hlen⟩ := independent_detour_realizes_ap D t ht
    exact ⟨v, p, hcyc, by simpa [hlen] using hp2⟩
  · obtain ⟨t, ht, hp2⟩ := ap_step3_dyadic_forcing D.baseLen m hA hnd hm
    obtain ⟨v, p, hcyc, hlen⟩ := independent_detour_realizes_ap D t ht
    exact ⟨v, p, hcyc, by simpa [hlen] using hp2⟩
  · obtain ⟨t, ht, hp2⟩ := ap_step5_dyadic_forcing D.baseLen m hA hnd hm
    obtain ⟨v, p, hcyc, hlen⟩ := independent_detour_realizes_ap D t ht
    exact ⟨v, p, hcyc, by simpa [hlen] using hp2⟩

end E64Wave9Agent6
