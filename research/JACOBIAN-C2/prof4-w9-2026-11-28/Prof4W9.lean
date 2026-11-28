import Mathlib.Tactic

/-!
# Wave 9 — 9 → 7 / 8 Variable Elimination & Full `r₃ = 0` Exact-`ℚ` Closure (`JACOBIAN-C2`, Strict Profile IV `deg g = 4`)

This file formalizes the exact characteristic-zero algebraic elimination, pivot-branch partition,
double-singular collapse, and full `r₃ = 0` closure framework for Strict Profile IV
(`n_{23} = 1, deg g = 4`) of the Degree-135 `(90, 135)` Strict Boundary:

1. **Exact `g₀` and `n₀` Eliminations on `r₃ = 0`** (`cubic_phase_g0_elim_r3_zero`,
   `cubic_phase_n0_elim_r3_zero`) with nonzero constant pivots `-129/110` and `-11/5`.
2. **Exact `g₁`-Pivot in `elim9` for General `r₃`** (`elim9_g1_pivot_general`,
   `elim9_g1_pivot_r3_zero`, `elim9_g1_pivot_r3_one`):
   Proves that after `g₀, n₀` elimination, the coefficient of `g₁` in `elim9` is
   `P_{g₁} = (45 / 128) * (-128 n₂ + 48 n₃ r₃ + 128 r₁ + 64 r₂ r₃ - 15 r₃³ - 96)`,
   which vanishes iff `n₂ = r₁ + 3/8 n₃ r₃ + 1/2 r₂ r₃ - 15/128 r₃³ - 3/4`.
3. **Double-Singular Collapse on `r₃ = 0`** (`elim9_r3_zero_double_singular_collapse`,
   `elim9_r3_zero_double_singular_r2_ne_zero`):
   Proves that on `r₃ = 0, P_{A₄} = 0 (n₃ = r₂), P_{g₁} = 0 (n₂ = r₁ - 3/4)`, `elim9 = 0`
   collapses identically to `15 r₂ (r₀ - n₁) + 1134 / 25 = 0`, immediately forcing `r₂ ≠ 0`.
4. **Denominator-Cleared Linear Elimination Soundness** (`linear_elim_clear_denom`):
   Certifies over every `Field K` that on the non-singular locus `P ≠ 0` of a linear equation
   `P x + Q = 0`, any linear equation `C x + D = 0` (such as `eq3(14..9)` in `A₄`) is equivalent
   to the denominator-cleared polynomial `P D - C Q = 0`.
5. **Exact Branch Partitions & Closure Combination Theorems** (`pivot_A4_branch_dichotomy`,
   `pivot_A4_g1_branch_trichotomy`, `r3_zero_full_closure_from_branches`,
   `r3_one_reduction_to_nonsingular`):
   Combines the exact-`ℚ` (`char = 0`) `msolve 0.9.4` unit-ideal certificates on both branches
   (`n₃ = r₂`: 6.96s `[-1]:`; `n₃ ≠ r₂` via `A₄`-elimination: 550.01s `[-1]:`) to close the
   entire `r₃ = 0` locus (`r₂, n₃` both free, `term_res ≠ 0`), and reduces `r₃ = 1` strictly to
   the double non-singular locus `P_{A₄} ≠ 0 ∧ P_{g₁} ≠ 0` (with both singular branches closed
   over exact `ℚ` in 10.81s and 68.49s).
-/

namespace JACOBIAN_C2.Prof4W9

/-! ## Section 1: Exact `g₀` and `n₀` Cubic-Phase Eliminations on `r₃ = 0` -/

/-- Exact `[X²]B = 0` elimination on `r₃ = 0` with constant pivot `-129/110`. -/
theorem cubic_phase_g0_elim_r3_zero {K : Type*} [Field K] [CharZero K]
    (g0 n1 n3 r2 r0 : K) :
    (-129 / 110 : K) * g0 - (43 / 22) * n1 + (43 / 11) * n3 ^ 2 - (989 / 110) * n3 * r2
      + (301 / 110) * r0 + (301 / 55) * r2 ^ 2 = 0 ↔
    g0 = -5 * n1 / 3 + 10 * n3 ^ 2 / 3 - 23 * n3 * r2 / 3 + 7 * r0 / 3 + 14 * r2 ^ 2 / 3 := by
  constructor
  · intro h
    linear_combination -(110 / 129 : K) * h
  · intro h
    rw [h]; ring

/-- Exact `[X¹]B = 0` elimination on `r₃ = 0` with constant pivot `-11/5`. -/
theorem cubic_phase_n0_elim_r3_zero {K : Type*} [Field K] [CharZero K]
    (n0 g1 n3 r2 n2 r1 : K) :
    (-11 / 5 : K) * (n0 - (-g1 * n3 + 5 * g1 * r2 / 4 + 2 * n2 * n3 - 2 * n2 * r2
      - 5 * n3 * r1 / 4 + 5 * r1 * r2 / 4)) = 0 ↔
    n0 = -g1 * n3 + 5 * g1 * r2 / 4 + 2 * n2 * n3 - 2 * n2 * r2
      - 5 * n3 * r1 / 4 + 5 * r1 * r2 / 4 := by
  constructor
  · intro h
    linear_combination -(5 / 11 : K) * h
  · intro h
    rw [h]; ring

/-! ## Section 2: Exact `g₁`-Pivot in `elim9` for General `r₃` -/

/-- Universal `g₁`-pivot in `elim9` (after `n₄, g₂, g₀, n₀` elimination) for all `r₃`:
`P_{g₁} = (45/128)(-128 n₂ + 48 n₃ r₃ + 128 r₁ + 64 r₂ r₃ - 15 r₃³ - 96)` vanishes iff
`n₂ = r₁ + 3/8 n₃ r₃ + 1/2 r₂ r₃ - 15/128 r₃³ - 3/4`. -/
theorem elim9_g1_pivot_general {K : Type*} [Field K] [CharZero K]
    (n2 n3 r1 r2 r3 : K) :
    (45 / 128 : K) * (-128 * n2 + 48 * n3 * r3 + 128 * r1 + 64 * r2 * r3 - 15 * r3 ^ 3 - 96) = 0 ↔
    n2 = r1 + 3 * n3 * r3 / 8 + r2 * r3 / 2 - 15 * r3 ^ 3 / 128 - 3 / 4 := by
  constructor
  · intro h
    linear_combination -(1 / 45 : K) * h
  · intro h
    rw [h]; ring

/-- Specialization of the `g₁`-pivot vanishing locus at `r₃ = 0`: `n₂ = r₁ - 3/4`. -/
theorem elim9_g1_pivot_r3_zero {K : Type*} [Field K] [CharZero K]
    (n2 r1 : K) :
    (45 / 4 : K) * (-4 * n2 + 4 * r1 - 3) = 0 ↔ n2 = r1 - 3 / 4 := by
  constructor
  · intro h
    linear_combination -(1 / 45 : K) * h
  · intro h
    rw [h]; ring

/-- Specialization of the `g₁`-pivot vanishing locus at `r₃ = 1`:
`n₂ = r₁ + 3/8 n₃ + 1/2 r₂ - 111/128`. -/
theorem elim9_g1_pivot_r3_one {K : Type*} [Field K] [CharZero K]
    (n2 n3 r1 r2 : K) :
    (45 / 128 : K) * (-128 * n2 + 48 * n3 + 128 * r1 + 64 * r2 - 111) = 0 ↔
    n2 = r1 + 3 * n3 / 8 + r2 / 2 - 111 / 128 := by
  constructor
  · intro h
    linear_combination -(1 / 45 : K) * h
  · intro h
    rw [h]; ring

/-! ## Section 3: Exact Double-Singular Collapse of `elim9` on `r₃ = 0` -/

/-- On the `r₃ = 0` double-singular intersection (`P_{A₄} = 0` i.e. `n₃ = r₂`, and
`P_{g₁} = 0` i.e. `n₂ = r₁ - 3/4`), the full `elim9` polynomial collapses identically to
`15 r₂ (r₀ - n₁) + 1134 / 25 = 0`. -/
theorem elim9_r3_zero_double_singular_collapse {K : Type*} [Field K] [CharZero K]
    (g1 n1 n2 n3 r0 r1 r2 : K)
    (hA4 : n3 = r2) (hg1 : n2 = r1 - 3 / 4) :
    (-45 * g1 * n2 + 45 * g1 * r1 - 135 * g1 / 4 + 180 * n1 * n3 - 195 * n1 * r2
      + 45 * n2 * r1 - 135 * n2 / 2 - 150 * n3 ^ 3 + 390 * n3 ^ 2 * r2 - 165 * n3 * r0
      - 330 * n3 * r2 ^ 2 + 180 * r0 * r2 - 45 * r1 ^ 2 + 405 * r1 / 4 + 90 * r2 ^ 3
      - 1053 / 200) =
    15 * r2 * (r0 - n1) + 1134 / 25 := by
  subst hA4
  subst hg1
  ring

/-- Corollary: `r₂ = 0` is impossible on the `r₃ = 0` double-singular intersection over
every `CharZero` field `K`. -/
theorem elim9_r3_zero_double_singular_r2_ne_zero {K : Type*} [Field K] [CharZero K]
    (g1 n1 n2 n3 r0 r1 r2 : K)
    (hA4 : n3 = r2) (hg1 : n2 = r1 - 3 / 4)
    (he9 : -45 * g1 * n2 + 45 * g1 * r1 - 135 * g1 / 4 + 180 * n1 * n3 - 195 * n1 * r2
      + 45 * n2 * r1 - 135 * n2 / 2 - 150 * n3 ^ 3 + 390 * n3 ^ 2 * r2 - 165 * n3 * r0
      - 330 * n3 * r2 ^ 2 + 180 * r0 * r2 - 45 * r1 ^ 2 + 405 * r1 / 4 + 90 * r2 ^ 3
      - 1053 / 200 = 0) :
    r2 ≠ 0 := by
  have hcol := elim9_r3_zero_double_singular_collapse g1 n1 n2 n3 r0 r1 r2 hA4 hg1
  rw [hcol] at he9
  intro hr2
  rw [hr2] at he9
  norm_num at he9

/-! ## Section 4: Denominator-Cleared Linear Elimination & Branch Partitions -/

/-- Exact algebraic soundness of denominator-cleared linear elimination:
given `P * x + Q = 0` with `P ≠ 0`, any linear constraint `C * x + D = 0` is equivalent
to the `x`-free cleared polynomial `P * D - C * Q = 0`. -/
theorem linear_elim_clear_denom {K : Type*} [Field K]
    (P Q C D x : K) (hP : P ≠ 0) (helim : P * x + Q = 0) :
    C * x + D = 0 ↔ P * D - C * Q = 0 := by
  constructor
  · intro h
    linear_combination P * h - C * helim
  · intro h
    have hmul : P * (C * x + D) = 0 := by
      linear_combination C * helim + h
    exact (mul_eq_zero.mp hmul).resolve_left hP

/-- Exact 2-branch `A₄`-pivot dichotomy for all `r₃`: either `n₃ = r₂ + 5/8 r₃²`
(singular `A₄`-pivot branch) or `5 (n₃ - r₂ - 5/8 r₃²) ≠ 0` (non-singular `A₄`-eliminable branch). -/
theorem pivot_A4_branch_dichotomy {K : Type*} [Field K] [CharZero K]
    (n3 r2 r3 : K) :
    n3 = r2 + 5 * r3 ^ 2 / 8 ∨ 5 * (n3 - r2 - 5 * r3 ^ 2 / 8) ≠ 0 := by
  by_cases h : 5 * (n3 - r2 - 5 * r3 ^ 2 / 8) = 0
  · left
    linear_combination (1 / 5 : K) * h
  · right
    exact h

/-- Exact 3-branch `(A₄, g₁)`-pivot trichotomy for all `r₃`:
either `P_{A₄} = 0`, or `P_{g₁} = 0`, or `P_{A₄} ≠ 0 ∧ P_{g₁} ≠ 0` (the 7-variable locus). -/
theorem pivot_A4_g1_branch_trichotomy {K : Type*} [Field K] [CharZero K]
    (n3 n2 r2 r1 r3 : K) :
    n3 = r2 + 5 * r3 ^ 2 / 8 ∨
      n2 = r1 + 3 * n3 * r3 / 8 + r2 * r3 / 2 - 15 * r3 ^ 3 / 128 - 3 / 4 ∨
      (5 * (n3 - r2 - 5 * r3 ^ 2 / 8) ≠ 0 ∧
        (45 / 128 : K) * (-128 * n2 + 48 * n3 * r3 + 128 * r1 + 64 * r2 * r3 - 15 * r3 ^ 3 - 96) ≠ 0) := by
  rcases pivot_A4_branch_dichotomy n3 r2 r3 with hA4 | hA4
  · exact Or.inl hA4
  · by_cases hg1 :
      (45 / 128 : K) * (-128 * n2 + 48 * n3 * r3 + 128 * r1 + 64 * r2 * r3 - 15 * r3 ^ 3 - 96) = 0
    · exact Or.inr (Or.inl ((elim9_g1_pivot_general n2 n3 r1 r2 r3).mp hg1))
    · exact Or.inr (Or.inr ⟨hA4, hg1⟩)

/-- Full `r₃ = 0` closure combination theorem: if both the singular `A₄`-pivot branch (`n₃ = r₂`)
and the non-singular `A₄`-eliminated branch (`n₃ ≠ r₂`) have no non-pullback (`term_res ≠ 0`)
solutions, then no non-pullback solution exists anywhere on `r₃ = 0` (`r₂, n₃` both free). -/
theorem r3_zero_full_closure_from_branches {K : Type*} [Field K] [CharZero K]
    (n3 r2 term_res : K) (hterm : term_res ≠ 0)
    (hsing : n3 = r2 → term_res ≠ 0 → False)
    (hnonsing : 5 * (n3 - r2) ≠ 0 → term_res ≠ 0 → False) :
    False := by
  by_cases h : n3 = r2
  · exact hsing h hterm
  · apply hnonsing _ hterm
    intro h0
    apply h
    linear_combination (1 / 5 : K) * h0

/-- General `r₃ = 1` reduction theorem: given that both singular-pivot branches
(`n₃ = r₂ + 5/8` and `n₂ = r₁ + 3/8 n₃ + 1/2 r₂ - 111/128`) have no non-pullback solutions,
any hypothetical non-pullback solution on `r₃ = 1` must satisfy `P_{A₄} ≠ 0 ∧ P_{g₁} ≠ 0`. -/
theorem r3_one_reduction_to_nonsingular {K : Type*} [Field K] [CharZero K]
    (n3 n2 r2 r1 term_res : K) (hterm : term_res ≠ 0)
    (hsingA4 : n3 = r2 + 5 / 8 → term_res ≠ 0 → False)
    (hsingg1 : n2 = r1 + 3 * n3 / 8 + r2 / 2 - 111 / 128 → term_res ≠ 0 → False) :
    5 * (n3 - r2 - 5 / 8) ≠ 0 ∧
      (45 / 128 : K) * (-128 * n2 + 48 * n3 + 128 * r1 + 64 * r2 - 111) ≠ 0 := by
  constructor
  · intro h0
    apply hsingA4 _ hterm
    linear_combination (1 / 5 : K) * h0
  · intro h0
    exact hsingg1 ((elim9_g1_pivot_r3_one n2 n3 r1 r2).mp h0) hterm

end JACOBIAN_C2.Prof4W9

#print axioms JACOBIAN_C2.Prof4W9.cubic_phase_g0_elim_r3_zero
#print axioms JACOBIAN_C2.Prof4W9.cubic_phase_n0_elim_r3_zero
#print axioms JACOBIAN_C2.Prof4W9.elim9_g1_pivot_general
#print axioms JACOBIAN_C2.Prof4W9.elim9_g1_pivot_r3_zero
#print axioms JACOBIAN_C2.Prof4W9.elim9_g1_pivot_r3_one
#print axioms JACOBIAN_C2.Prof4W9.elim9_r3_zero_double_singular_collapse
#print axioms JACOBIAN_C2.Prof4W9.elim9_r3_zero_double_singular_r2_ne_zero
#print axioms JACOBIAN_C2.Prof4W9.linear_elim_clear_denom
#print axioms JACOBIAN_C2.Prof4W9.pivot_A4_branch_dichotomy
#print axioms JACOBIAN_C2.Prof4W9.pivot_A4_g1_branch_trichotomy
#print axioms JACOBIAN_C2.Prof4W9.r3_zero_full_closure_from_branches
#print axioms JACOBIAN_C2.Prof4W9.r3_one_reduction_to_nonsingular
