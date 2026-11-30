/-!
# Hadamard Conjecture (JSP-000013) — Wave 6 Machine-Checked Audit

Pure Lean 4.36.0 core formalization (`-DwarningAsError=true`, complete proofs, standard axioms only,
zero Mathlib imports) of the exact integer, modular, and combinatorial theorems established in Wave 8:
1. Exact Diophantine refutation of maximal odd-order Singer subgroups:
   `4*u*(z0^2+z1^2+z2^2+z3^2) + 4*z0 + 2*(z1+z2+z3) = m` has no non-zero integer solution
   whenever `u >= 1` and `4*u - 4 > m` (instantiated for `(r,u,m) = (11,15,8), (19,45,8),
   (19,15,24), (23,33,16)`), plus universal feasibility of the half-line subgroup `u = (r-1)/2`
   via `(z0,z1,z2,z3) = (1,0,0,0)` giving `(4*r)^2 + 2^2 + 2^2 + 2^2 = 16*r^2 + 12`.
2. Minimal-counterexample Gram discrepancy floor: for `n >= 40`, either a graph with vertex cover
   `>= 8` and same-parity non-orthogonal pairs contributing `>= 32` each, or opposite-parity
   bipartite edges contributing `>= 8*k*(n-k)` (`1 <= k <= n-1`), forces `Delta_2 >= 256`.
3. Mod-20 `Q_54` exclusion: any sum of three integers `≡ ±1 (mod 10)` can never be `≡ 5 (mod 10)`.
4. Exact `4t` vs `4t+2` control separations: mod-4 PAF parity (`2*m ≠ -2 (mod 4)` for even `m`),
   symmetric 2-design parameter integrality (`4 ∣ (n-4)`), and dihedral cocycle validity
   (`m` even vs odd).
5. Explicit CRT escape progression: `p ≡ 170039 (mod 485100)` forces `p ≡ 3 (mod 4)`,
   `5 ∣ (4p-1)`, `3 ∣ (2p-1)`, `7 ∣ (p-2)`, `4p-3 ≡ 2 (mod 3)`, and `11 ∣ (p-1)`.
-/

namespace HadamardWave6Audit

/-! ### Part 1: Exact Diophantine Refutation of Maximal Odd-Order Singer Subgroups -/

/-- Helper 1a: Every integer square is non-negative. -/
theorem int_sq_nonneg (z : Int) : z * z ≥ 0 := by
  by_cases h : z ≥ 0
  · exact Int.mul_nonneg h h
  · have hneg : -z ≥ 0 := by omega
    have hmul : (-z) * (-z) ≥ 0 := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Helper 1b: For every integer `z`, `z * z ≥ z`. -/
theorem int_sq_ge_self (z : Int) : z * z ≥ z := by
  by_cases h1 : z ≥ 1
  · have hmul : z * (z - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at hmul
    omega
  · have hsq := int_sq_nonneg z
    omega

/-- Helper 1c: For every integer `z`, `z * z ≥ -z`. -/
theorem int_sq_ge_neg (z : Int) : z * z ≥ -z := by
  have h := int_sq_ge_self (-z)
  rw [Int.neg_mul_neg] at h
  omega

/-- Helper 1d: Every non-zero integer has square at least `1`. -/
theorem int_sq_ge_one_of_ne_zero (z : Int) (hz : z ≠ 0) : z * z ≥ 1 := by
  have h1 := int_sq_ge_self z
  have h2 := int_sq_ge_neg z
  omega

/-- Theorem 1a: Exact Diophantine refutation of maximal odd-order Singer subgroups.
If `u ≥ 1`, `4 * u - 4 > m`, and `(z0, z1, z2, z3) ≠ (0, 0, 0, 0)`, then
`4*u*(z0^2 + z1^2 + z2^2 + z3^2) + 4*z0 + 2*(z1 + z2 + z3) ≠ m`. -/
theorem singer_diophantine_no_nonzero_solution
    (u m z0 z1 z2 z3 : Int)
    (hu : u ≥ 1)
    (hm : 4 * u - 4 > m)
    (h_nz : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) :
    4 * u * (z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3) + 4 * z0 + 2 * (z1 + z2 + z3) ≠ m := by
  have hsq0 := int_sq_nonneg z0
  have hsq1 := int_sq_nonneg z1
  have hsq2 := int_sq_nonneg z2
  have hsq3 := int_sq_nonneg z3
  have hn0 := int_sq_ge_neg z0
  have hn1 := int_sq_ge_neg z1
  have hn2 := int_sq_ge_neg z2
  have hn3 := int_sq_ge_neg z3
  have hS : z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3 ≥ 1 := by
    rcases h_nz with h0 | h1 | h2 | h3
    · have := int_sq_ge_one_of_ne_zero z0 h0; omega
    · have := int_sq_ge_one_of_ne_zero z1 h1; omega
    · have := int_sq_ge_one_of_ne_zero z2 h2; omega
    · have := int_sq_ge_one_of_ne_zero z3 h3; omega
  have hprod : (4 * u - 4) * ((z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3) - 1) ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_sub, Int.mul_one, Int.sub_mul] at hprod
  omega

/-- Theorem 1b: Concrete instantiations for the four maximal odd-order Singer targets
`(r, u, m) ∈ {(11, 15, 8), (19, 45, 8), (19, 15, 24), (23, 33, 16)}`. -/
theorem singer_diophantine_refutation_instances (z0 z1 z2 z3 : Int)
    (h_nz : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) :
    (4 * 15 * (z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3) + 4 * z0 + 2 * (z1 + z2 + z3) ≠ 8) ∧
    (4 * 45 * (z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3) + 4 * z0 + 2 * (z1 + z2 + z3) ≠ 8) ∧
    (4 * 15 * (z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3) + 4 * z0 + 2 * (z1 + z2 + z3) ≠ 24) ∧
    (4 * 33 * (z0 * z0 + z1 * z1 + z2 * z2 + z3 * z3) + 4 * z0 + 2 * (z1 + z2 + z3) ≠ 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact singer_diophantine_no_nonzero_solution 15 8 z0 z1 z2 z3 (by omega) (by omega) h_nz
  · exact singer_diophantine_no_nonzero_solution 45 8 z0 z1 z2 z3 (by omega) (by omega) h_nz
  · exact singer_diophantine_no_nonzero_solution 15 24 z0 z1 z2 z3 (by omega) (by omega) h_nz
  · exact singer_diophantine_no_nonzero_solution 33 16 z0 z1 z2 z3 (by omega) (by omega) h_nz

/-- Theorem 1c: Universal feasibility of the half-line subgroup `u = (r - 1) / 2`
(encoded integrally as `2 * u + 1 = r`) via `(z0, z1, z2, z3) = (1, 0, 0, 0)`,
giving `(4 * r)^2 + 2^2 + 2^2 + 2^2 = 16 * r^2 + 12`. -/
theorem halfline_singer_universal_feasibility (r u : Int) (hu : 2 * u + 1 = r) :
    (8 * u * 1 + 4) * (8 * u * 1 + 4) +
      (8 * u * 0 + 2) * (8 * u * 0 + 2) +
      (8 * u * 0 + 2) * (8 * u * 0 + 2) +
      (8 * u * 0 + 2) * (8 * u * 0 + 2) = 16 * (r * r) + 12 ∧
    (4 * r) * (4 * r) + 2 * 2 + 2 * 2 + 2 * 2 = 16 * (r * r) + 12 := by
  have h4r : 8 * u * 1 + 4 = 4 * r := by omega
  have hsq : (4 * r) * (4 * r) = 16 * (r * r) := by
    calc (4 * r) * (4 * r)
        = 4 * (r * (4 * r)) := Int.mul_assoc 4 r (4 * r)
      _ = 4 * (4 * (r * r)) := by rw [Int.mul_left_comm r 4 r]
      _ = (4 * 4) * (r * r) := (Int.mul_assoc 4 4 (r * r)).symm
      _ = 16 * (r * r) := rfl
  have h0 : (8 * u * 0 + 2) * (8 * u * 0 + 2) = 4 := by omega
  rw [h4r, h0, hsq]
  omega

/-! ### Part 2: Minimal-Counterexample Gram Discrepancy Floor (`Delta_2 ≥ 256`) -/

/-- Theorem 2a: Same-parity branch — any graph with vertex cover `vc ≥ 8` has edge count
`edges ≥ vc`, so if each non-orthogonal same-parity pair contributes `≥ 32`, then `Delta_2 ≥ 256`. -/
theorem gram_discrepancy_same_parity_floor (vc edges delta2 : Int)
    (hvc : vc ≥ 8) (he : edges ≥ vc) (hd : delta2 ≥ 32 * edges) :
    delta2 ≥ 256 := by
  omega

/-- Theorem 2b: Opposite-parity bipartite branch — for `n ≥ 40` and `1 ≤ k ≤ n - 1`,
`8 * k * (n - k) ≥ 312 ≥ 256`. -/
theorem gram_discrepancy_bipartite_floor (n k delta2 : Int)
    (hn : n ≥ 40) (hk1 : k ≥ 1) (hk2 : k ≤ n - 1)
    (hd : delta2 ≥ 8 * (k * (n - k))) :
    delta2 ≥ 256 := by
  have hprod : (k - 1) * (n - 1 - k) ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  have hexp : (k - 1) * (n - 1 - k) = k * (n - k) - (n - 1) := by
    rw [Int.sub_mul, Int.one_mul]
    have h1 : k * (n - 1 - k) = k * (n - k) - k := by
      have hre : n - 1 - k = (n - k) - 1 := by omega
      rw [hre, Int.mul_sub, Int.mul_one]
    rw [h1]
    omega
  rw [hexp] at hprod
  omega

/-- Theorem 2c: Combined minimal-counterexample Gram discrepancy floor (`Delta_2 ≥ 256`). -/
theorem gram_discrepancy_minimal_counterexample_floor
    (n k vc edges delta2 : Int)
    (hn : n ≥ 40)
    (hcase : (vc ≥ 8 ∧ edges ≥ vc ∧ delta2 ≥ 32 * edges) ∨
             (k ≥ 1 ∧ k ≤ n - 1 ∧ delta2 ≥ 8 * (k * (n - k)))) :
    delta2 ≥ 256 := by
  rcases hcase with ⟨hvc, he, hd⟩ | ⟨hk1, hk2, hd⟩
  · exact gram_discrepancy_same_parity_floor vc edges delta2 hvc he hd
  · exact gram_discrepancy_bipartite_floor n k delta2 hn hk1 hk2 hd

/-! ### Part 3: Mod-20 `Q_54` Exclusion -/

/-- Theorem 3: Any sum of three integers congruent to `±1 (mod 10)` can never be `≡ 5 (mod 10)`. -/
theorem mod20_q54_exclusion (a b c : Int)
    (ha : a % 10 = 1 ∨ a % 10 = 9)
    (hb : b % 10 = 1 ∨ b % 10 = 9)
    (hc : c % 10 = 1 ∨ c % 10 = 9) :
    (a + b + c) % 10 ≠ 5 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

/-! ### Part 4: Exact `4t` vs `4t + 2` Control Separations -/

/-- Theorem 4a: Mod-4 PAF parity separation — for even `m`, `2 * m` is never `≡ -2 (mod 4)`
(i.e. `(2 * m) % 4 ≠ 2`), whereas for odd `m`, `(2 * m) % 4 = 2`. -/
theorem control_mod4_paf_parity_separation (m : Int) :
    (m % 2 = 0 → (2 * m) % 4 ≠ 2) ∧
    (m % 2 = 1 → (2 * m) % 4 = 2) := by
  constructor <;> intro hm <;> omega

/-- Theorem 4b: Symmetric 2-design parameter integrality separation —
`4 ∣ (n - 4)` holds for `n = 4 * t` and fails for `n = 4 * t + 2`. -/
theorem control_symmetric_2design_integrality_separation (t : Int) :
    ((4 * t - 4) % 4 = 0) ∧
    ((4 * t + 2 - 4) % 4 ≠ 0) := by
  omega

/-- Theorem 4c: Dihedral cocycle validity separation —
`4 ∣ (2 * m)` holds iff `m` is even, separating `D_{4t}` (`m = 2t` even) from `D_{4t+2}` (`m = 2t + 1` odd). -/
theorem control_dihedral_cocycle_parity_separation (m : Int) :
    ((2 * m) % 4 = 0 ↔ m % 2 = 0) ∧
    ((2 * m) % 4 = 2 ↔ m % 2 = 1) := by
  constructor <;> constructor <;> intro h <;> omega

/-! ### Part 5: Explicit CRT Escape Progression -/

/-- Theorem 5: Every integer `p ≡ 170039 (mod 485100)` simultaneously satisfies
`p ≡ 3 (mod 4)`, `5 ∣ (4p - 1)`, `3 ∣ (2p - 1)`, `7 ∣ (p - 2)`,
`4p - 3 ≡ 2 (mod 3)`, and `11 ∣ (p - 1)`. -/
theorem crt_escape_progression_170039 (p : Int)
    (hp : p % 485100 = 170039) :
    p % 4 = 3 ∧
    (4 * p - 1) % 5 = 0 ∧
    (2 * p - 1) % 3 = 0 ∧
    (p - 2) % 7 = 0 ∧
    (4 * p - 3) % 3 = 2 ∧
    (p - 1) % 11 = 0 := by
  omega

#print axioms int_sq_nonneg
#print axioms int_sq_ge_self
#print axioms int_sq_ge_neg
#print axioms int_sq_ge_one_of_ne_zero
#print axioms singer_diophantine_no_nonzero_solution
#print axioms singer_diophantine_refutation_instances
#print axioms halfline_singer_universal_feasibility
#print axioms gram_discrepancy_same_parity_floor
#print axioms gram_discrepancy_bipartite_floor
#print axioms gram_discrepancy_minimal_counterexample_floor
#print axioms mod20_q54_exclusion
#print axioms control_mod4_paf_parity_separation
#print axioms control_symmetric_2design_integrality_separation
#print axioms control_dihedral_cocycle_parity_separation
#print axioms crt_escape_progression_170039

end HadamardWave6Audit
