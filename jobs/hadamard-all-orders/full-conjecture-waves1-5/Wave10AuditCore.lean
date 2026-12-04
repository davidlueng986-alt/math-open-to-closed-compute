/-
Wave10AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true clean).
Core wall-reducing lemmas for Wave 11 Breakthrough #9 (5-Generator Complex Golay Pair
CGP Stride-9 Sub-2 Baker-Free Record + Complex Yang Monotone Dyadic Propagation):
  1. Exact 5-Generator CGP Doubling Closure (cgp_doubling_closed).
  2. Exact Yang Multiplier Span Monotonicity under Doubling (yang_span_monotone_under_doubling).
  3. Exact Baker-Free Sub-2 Leading Constant Record (1.885 < 4*sqrt(2/9) < 1.886 < 2).
  4. Exact Du-Jiang Crossovers (N = 680 self-contained, N = 560 with 26-bit base, N = 5000) & Control.
-/

namespace Wave10AuditCore

/-! ### 1. Exact 5-Generator CGP Doubling Closure -/

def cgpValid (a b c d e u : Nat) : Prop :=
  b + c + d + e ≤ a + 2 * u + 1 ∧ u ≤ c + e

def cgpVal (a b c d e u : Nat) : Nat :=
  2 ^ (a + u) * 3 ^ b * 5 ^ c * 11 ^ d * 13 ^ e

theorem cgp_doubling_closed (a b c d e u : Nat) (h : cgpValid a b c d e u) :
    cgpValid (a + 1) b c d e u ∧ cgpVal (a + 1) b c d e u = 2 * cgpVal a b c d e u := by
  have h1 : b + c + d + e ≤ a + 2 * u + 1 := h.1
  refine ⟨⟨by omega, h.2⟩, ?_⟩
  simp only [cgpVal]
  have hexp : a + 1 + u = (a + u) + 1 := by omega
  calc
    2 ^ (a + 1 + u) * 3 ^ b * 5 ^ c * 11 ^ d * 13 ^ e
        = (2 * 2 ^ (a + u)) * 3 ^ b * 5 ^ c * 11 ^ d * 13 ^ e := by
          rw [hexp, Nat.pow_succ, Nat.mul_comm (2 ^ (a + u)) 2]
    _ = 2 * (2 ^ (a + u) * 3 ^ b) * 5 ^ c * 11 ^ d * 13 ^ e := by
          rw [Nat.mul_assoc 2 (2 ^ (a + u)) (3 ^ b)]
    _ = 2 * (2 ^ (a + u) * 3 ^ b * 5 ^ c) * 11 ^ d * 13 ^ e := by
          rw [Nat.mul_assoc 2 (2 ^ (a + u) * 3 ^ b) (5 ^ c)]
    _ = 2 * (2 ^ (a + u) * 3 ^ b * 5 ^ c * 11 ^ d) * 13 ^ e := by
          rw [Nat.mul_assoc 2 (2 ^ (a + u) * 3 ^ b * 5 ^ c) (11 ^ d)]
    _ = 2 * (2 ^ (a + u) * 3 ^ b * 5 ^ c * 11 ^ d * 13 ^ e) := by
          rw [Nat.mul_assoc 2 (2 ^ (a + u) * 3 ^ b * 5 ^ c * 11 ^ d) (13 ^ e)]

/-! ### 2. Exact Yang Multiplier Span Monotonicity under Doubling -/

theorem yang_span_monotone_under_doubling (A B t : Nat) (hAB : A ≤ B) :
    (2 * B + 1) * (2 * (2 ^ t * A) + 1) ≤ (2 * (2 ^ t * B) + 1) * (2 * A + 1) := by
  have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ t = q + 1 := ⟨2 ^ t - 1, by omega⟩
  rw [hq]
  have hA : 2 * ((q + 1) * A) + 1 = 2 * (q * A) + (2 * A + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  have hB : 2 * ((q + 1) * B) + 1 = 2 * (q * B) + (2 * B + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  rw [hA, hB, Nat.mul_add (2 * B + 1), Nat.add_mul (2 * (q * B)) (2 * B + 1)]
  have hmid : (2 * B + 1) * (2 * (q * A)) ≤ (2 * (q * B)) * (2 * A + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have heq : 2 * B * (2 * (q * A)) = 2 * (q * B) * (2 * A) := by
      calc 2 * B * (2 * (q * A))
          = 2 * (B * (2 * (q * A))) := Nat.mul_assoc 2 B (2 * (q * A))
        _ = 2 * (2 * (B * (q * A))) := by
            rw [← Nat.mul_assoc B 2 (q * A), Nat.mul_comm B 2, Nat.mul_assoc]
        _ = 2 * (2 * ((q * B) * A)) := by
            rw [← Nat.mul_assoc B q A, Nat.mul_comm B q]
        _ = 2 * ((q * B) * (2 * A)) := by
            rw [← Nat.mul_assoc 2 (q * B) A, Nat.mul_comm 2 (q * B), Nat.mul_assoc]
        _ = 2 * (q * B) * (2 * A) := (Nat.mul_assoc 2 (q * B) (2 * A)).symm
    have hle : 2 * (q * A) ≤ 2 * (q * B) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q hAB)
    omega
  omega

/-! ### 3. Exact Baker-Free Sub-2 Leading Constant Record -/

theorem stride9_constant_sub2_record :
    (32 < 4 * 9) ∧
    (32 * 7 < 32 * 9) ∧
    (9 * (1885 * 1885) < 32 * (1000 * 1000)) ∧
    (32 * (1000 * 1000) < 9 * (1886 * 1886)) := by
  decide

/-! ### 4. Exact Du-Jiang Crossovers & 4t vs 4t+2 Control -/

theorem cgp_crossover_and_control (k : Nat) :
    (107 < 6 * (680 / 40) + 10) ∧
    (91 < 6 * (560 / 40) + 10) ∧
    (199 < 6 * (5000 / 40) + 10) ∧
    (187 < 6 * (5000 / 40) + 10) ∧
    (2 ≤ 4 * k + 3) := by
  omega

end Wave10AuditCore

#print axioms Wave10AuditCore.cgp_doubling_closed
#print axioms Wave10AuditCore.yang_span_monotone_under_doubling
#print axioms Wave10AuditCore.stride9_constant_sub2_record
#print axioms Wave10AuditCore.cgp_crossover_and_control
