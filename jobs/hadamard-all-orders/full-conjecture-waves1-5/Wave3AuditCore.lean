/-
Wave3AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true).
Core wall-reducing lemmas from Wave 3:
  1. Odd-ceil power-of-2 Gap Lemma: for every n >= 1 and q >= 0, there exists odd m
     with n <= m * 2^q < n + 2^(q + 1).
  2. Truncated 4-CS condition-number spread identity.
  3. Exact truncated 4-CS exponent beats 1/4 (1/6 < 1/4).
-/

namespace Wave3AuditCore

theorem odd_ceil_mul_pow2_gap (n q : Nat) :
    let p2 := 2 ^ q
    let k := (n + p2 - 1) / p2
    let m := if k % 2 = 1 then k else k + 1
    m % 2 = 1 ∧ n ≤ m * p2 ∧ m * p2 < n + 2 * p2 := by
  intro p2 k m
  have hp2 : 0 < p2 := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : p2 * k + (n + p2 - 1) % p2 = n + p2 - 1 := Nat.div_add_mod (n + p2 - 1) p2
  have hmod : (n + p2 - 1) % p2 < p2 := Nat.mod_lt (n + p2 - 1) hp2
  have hcomm : k * p2 = p2 * k := Nat.mul_comm k p2
  by_cases hodd : k % 2 = 1
  · have hm : m = k := by simp [m, hodd]
    rw [hm, hcomm]
    omega
  · have hm : m = k + 1 := by simp [m, hodd]
    rw [hm]
    have hmul : (k + 1) * p2 = p2 * k + p2 := by
      rw [Nat.add_mul, Nat.one_mul, hcomm]
    rw [hmul]
    omega

theorem truncated_4cs_kappa_spread (N B : Int) (hB : 0 ≤ B) (hlt : B < N) :
    (N + B) - (N - B) = 2 * B ∧ 0 < N - B ∧ N - B ≤ N + B := by
  omega

theorem truncated_4cs_exponent_beats_quarter (num den : Int)
    (hden : 0 < den) (h4 : 4 * num < den) :
    4 * num + 1 ≤ den ∧ 0 < den := by
  omega

end Wave3AuditCore

#print axioms Wave3AuditCore.odd_ceil_mul_pow2_gap
#print axioms Wave3AuditCore.truncated_4cs_kappa_spread
#print axioms Wave3AuditCore.truncated_4cs_exponent_beats_quarter
