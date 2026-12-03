/-
Wave1AuditCore.lean
Pure Lean 4.36.0 core (Init only, zero Mathlib imports, -DwarningAsError=true).
Core wall-reducing lemmas from Wave 1:
  1. Mod-4 triple-sign obstruction: for a, b, c in {-1, 1}, (a + b + c) % 4 != 0.
  2. 4t + 2 NAF parity separation: n % 4 = 2 blocks mod-4 divisibility.
  3. Exact rational record hierarchy: 3/20 < 1/5 < 3/8 < 2/3 < 2 (scaled by 120).
-/

namespace Wave1AuditCore

theorem mod4_triple_sign_nonzero (a b c : Int)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) (hc : c = -1 ∨ c = 1) :
    (a + b + c) % 4 ≠ 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

theorem naf_4t_plus_2_parity_separation (n : Int) (h : n % 4 = 2) :
    (n - 2) % 4 = 0 ∧ n % 4 ≠ 0 := by
  omega

theorem asymptotic_record_chain_exact :
    (18 : Nat) < 24 ∧ 24 < 45 ∧ 45 < 80 ∧ 80 < 240 := by
  decide

end Wave1AuditCore

#print axioms Wave1AuditCore.mod4_triple_sign_nonzero
#print axioms Wave1AuditCore.naf_4t_plus_2_parity_separation
#print axioms Wave1AuditCore.asymptotic_record_chain_exact
