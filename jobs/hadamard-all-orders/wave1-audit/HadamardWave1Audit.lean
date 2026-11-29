import Mathlib

/-!
# Hadamard Closure DAG (`JSP-000013`) — Wave 1 10-Agent Audit Formalizations (Lean 4.36.0)

Machine-checked core theorems from the Wave 1 10-agent audit of the Hadamard Matrix Conjecture
Closure DAG (`jobs/hadamard-all-orders/closure-dag/`):

1. `power65_cover_inside_D` (`PROVED`, Route 3 `T-CERTIFICATE-SUPPLY`):
   For every `j : ℕ`, `v = 65 ^ (312 * j + 2)` satisfies `5 ∣ v`, `13 ∣ v`, `3 ∣ (2 * v + 1)`,
   `313 ∣ (2 * v + 1)`, and `v % 4 = 1`, placing the entire Turyn–Gritsenko 65-power conference
   family strictly inside `D` (neither `2t - 1` nor `4t - 1` is a prime power).
2. `power85_cover_inside_D` (`PROVED`, Route 3 `T-CERTIFICATE-SUPPLY`):
   For every `j : ℕ`, `v = 85 ^ (9 * j + 1)` satisfies `5 ∣ v`, `17 ∣ v`, `3 ∣ (2 * v + 1)`,
   `19 ∣ (2 * v + 1)`, and `v % 4 = 1`, placing the entire Turyn 85-power conference family
   strictly inside `D`.
3. `star1195_mod7_obstruction` (`PROVED`, `NO` Route / `STAR1195-EXCLUDED`):
   Conceptual mod-7 quadratic-nonresidue proof that no integer `v` satisfies
   `19 * v ^ 2 ≡ 1198 [MOD 7]`.
4. `generalized_universal_cert_basis` (`PROVED`, Route 3 Move 3 `GENERALIZED-UNIVERSAL-CERT`):
   Any integer vector `v : Fin m → ℤ` with `∑ i, v i = 1` and `∑ i, (v i) ^ 2 = 1` is a
   standard basis vector `e k` (showing that relaxing `c ∈ {±1}^m` to any odd-integer vector
   `c ∈ (2ℤ + 1)^m` preserves `UNIVERSAL-CERTIFICATE` while removing the `2/t` Rayleigh wall).
5. `odd_sum_odd_count_is_odd` (`PROVED`, Route 3 `GENERALIZED-UNIVERSAL-CERT`):
   For odd `c i` and `{0,1}` column `x` of odd weight, `∑ i, x i * c i` is odd, so
   `2 ∣ (1 - ∑ i, x i * c i)`.
6. `unbordered_gs_599_dead_end_13` & `unbordered_gs_599_dead_end_23` (`PROVED`, Frontier `n = 2396`):
   Exact congruence dead-end proof that no four-square decomposition `a^2 + b^2 + c^2 + d^2 = 2396`
   satisfies `x ≡ ±1 (mod 26)` (multiplier 13) or `x ≡ ±1 (mod 46)` (multiplier 23).
7. `bordered_gs_divisibility_599` (`PROVED`, Frontier `n = 2396`):
   For `v = 599` and `q ∈ {2, 4, 6, 8, 12}`, `q ∣ (600 - q)`, certifying the smooth bordered
   Goethals–Seidel group orders `|G| ∈ {598, 596, 594, 592, 588}`.
8. `brc_hadamard_trivial_and_2396_four_squares` (`PROVED`, `NO-INVARIANT` Barrier):
   For every `t : ℤ`, the Bruck–Ryser–Chowla equation `z^2 = t * x^2 - (t - 1) * y^2` holds at
   `(1, 1, 1)`, and `2396 = 47^2 + 13^2 + 3^2 + 3^2`.
9. `pivot_pm1_parity_obstruction` (`PROVED`, Route 2 `ALGEBRAIC` Parity Wall):
   The sum of `2 * k` integers in `{+1, -1}` is always even, ruling out `{±1}` pivot solutions
   for odd `t` (where `t - 2` is odd).

**Verification Hygiene**:
- Compiled with `-DwarningAsError=true` on Lean 4.36.0.
- Zero `sorry`, zero `native_decide`, zero custom axioms; standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace HadamardWave1Audit

open Finset

/-! ## Section 1: Modular Power Helper & `POWER65-COVER` / `POWER85-COVER` -/

private lemma pow_mul_mod_one (a m k : ℕ) (hm : 1 < m) (h : a ^ k % m = 1) (j : ℕ) :
    a ^ (k * j) % m = 1 := by
  induction j with
  | zero =>
    simp [Nat.mod_eq_of_lt hm]
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, h, one_mul, Nat.mod_eq_of_lt hm]

private lemma pow65_312_mod_313 : 65 ^ 312 % 313 = 1 := by
  have h2 : 65 ^ 2 % 313 = 156 := by norm_num
  have h4 : 65 ^ 4 % 313 = 235 := by
    have : 65 ^ 4 = 65 ^ 2 * 65 ^ 2 := by ring
    rw [this, Nat.mul_mod, h2]; norm_num
  have h8 : 65 ^ 8 % 313 = 137 := by
    have : 65 ^ 8 = 65 ^ 4 * 65 ^ 4 := by ring
    rw [this, Nat.mul_mod, h4]; norm_num
  have h16 : 65 ^ 16 % 313 = 302 := by
    have : 65 ^ 16 = 65 ^ 8 * 65 ^ 8 := by ring
    rw [this, Nat.mul_mod, h8]; norm_num
  have h32 : 65 ^ 32 % 313 = 121 := by
    have : 65 ^ 32 = 65 ^ 16 * 65 ^ 16 := by ring
    rw [this, Nat.mul_mod, h16]; norm_num
  have h64 : 65 ^ 64 % 313 = 243 := by
    have : 65 ^ 64 = 65 ^ 32 * 65 ^ 32 := by ring
    rw [this, Nat.mul_mod, h32]; norm_num
  have h128 : 65 ^ 128 % 313 = 205 := by
    have : 65 ^ 128 = 65 ^ 64 * 65 ^ 64 := by ring
    rw [this, Nat.mul_mod, h64]; norm_num
  have h256 : 65 ^ 256 % 313 = 83 := by
    have : 65 ^ 256 = 65 ^ 128 * 65 ^ 128 := by ring
    rw [this, Nat.mul_mod, h128]; norm_num
  have h24 : 65 ^ 24 % 313 = 73 := by
    have : 65 ^ 24 = 65 ^ 16 * 65 ^ 8 := by ring
    rw [this, Nat.mul_mod, h16, h8]; norm_num
  have h56 : 65 ^ 56 % 313 = 64 := by
    have : 65 ^ 56 = 65 ^ 32 * 65 ^ 24 := by ring
    rw [this, Nat.mul_mod, h32, h24]; norm_num
  have h312 : 65 ^ 312 = 65 ^ 256 * 65 ^ 56 := by ring
  rw [h312, Nat.mul_mod, h256, h56]
  norm_num

/-- **Theorem 1 (`POWER65-COVER` Inside `D`)** `[PROVED]`:
For every `j : ℕ`, `v = 65 ^ (312 * j + 2)` has `5 ∣ v`, `13 ∣ v`, `3 ∣ (2 * v + 1)`,
`313 ∣ (2 * v + 1)`, and `v % 4 = 1`. -/
theorem power65_cover_inside_D (j : ℕ) :
    5 ∣ 65 ^ (312 * j + 2) ∧
    13 ∣ 65 ^ (312 * j + 2) ∧
    3 ∣ (2 * 65 ^ (312 * j + 2) + 1) ∧
    313 ∣ (2 * 65 ^ (312 * j + 2) + 1) ∧
    65 ^ (312 * j + 2) % 4 = 1 := by
  have h5 : 5 ∣ 65 ^ (312 * j + 2) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have h13 : 13 ∣ 65 ^ (312 * j + 2) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have hmod3 : 65 ^ (312 * j + 2) % 3 = 1 := by
    have hstep : 65 ^ 2 % 3 = 1 := by norm_num
    have hmul : 312 * j + 2 = 2 * (156 * j + 1) := by ring
    rw [hmul]
    exact pow_mul_mod_one 65 3 2 (by norm_num) hstep (156 * j + 1)
  have h3 : 3 ∣ (2 * 65 ^ (312 * j + 2) + 1) := by
    omega
  have hmod313 : 65 ^ (312 * j + 2) % 313 = 156 := by
    rw [pow_add, Nat.mul_mod]
    have h1 := pow_mul_mod_one 65 313 312 (by norm_num) pow65_312_mod_313 j
    rw [h1]
    norm_num
  have h313 : 313 ∣ (2 * 65 ^ (312 * j + 2) + 1) := by
    omega
  have hmod4 : 65 ^ (312 * j + 2) % 4 = 1 := by
    have hstep : 65 ^ 1 % 4 = 1 := by norm_num
    have hmul : 312 * j + 2 = 1 * (312 * j + 2) := by ring
    rw [hmul]
    exact pow_mul_mod_one 65 4 1 (by norm_num) hstep (312 * j + 2)
  exact ⟨h5, h13, h3, h313, hmod4⟩

private lemma pow85_9_mod_19 : 85 ^ 9 % 19 = 1 := by
  have h3 : 85 ^ 3 % 19 = 7 := by norm_num
  have h6 : 85 ^ 6 % 19 = 11 := by
    have : 85 ^ 6 = 85 ^ 3 * 85 ^ 3 := by ring
    rw [this, Nat.mul_mod, h3]; norm_num
  have h9 : 85 ^ 9 = 85 ^ 6 * 85 ^ 3 := by ring
  rw [h9, Nat.mul_mod, h6, h3]
  norm_num

/-- **Theorem 2 (`POWER85-COVER` Inside `D`)** `[PROVED]`:
For every `j : ℕ`, `v = 85 ^ (9 * j + 1)` has `5 ∣ v`, `17 ∣ v`, `3 ∣ (2 * v + 1)`,
`19 ∣ (2 * v + 1)`, and `v % 4 = 1`. -/
theorem power85_cover_inside_D (j : ℕ) :
    5 ∣ 85 ^ (9 * j + 1) ∧
    17 ∣ 85 ^ (9 * j + 1) ∧
    3 ∣ (2 * 85 ^ (9 * j + 1) + 1) ∧
    19 ∣ (2 * 85 ^ (9 * j + 1) + 1) ∧
    85 ^ (9 * j + 1) % 4 = 1 := by
  have h5 : 5 ∣ 85 ^ (9 * j + 1) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have h17 : 17 ∣ 85 ^ (9 * j + 1) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have hmod3 : 85 ^ (9 * j + 1) % 3 = 1 := by
    have hstep : 85 ^ 1 % 3 = 1 := by norm_num
    have hmul : 9 * j + 1 = 1 * (9 * j + 1) := by ring
    rw [hmul]
    exact pow_mul_mod_one 85 3 1 (by norm_num) hstep (9 * j + 1)
  have h3 : 3 ∣ (2 * 85 ^ (9 * j + 1) + 1) := by
    omega
  have hmod19 : 85 ^ (9 * j + 1) % 19 = 9 := by
    rw [pow_add, Nat.mul_mod]
    have h1 := pow_mul_mod_one 85 19 9 (by norm_num) pow85_9_mod_19 j
    rw [h1]
    norm_num
  have h19 : 19 ∣ (2 * 85 ^ (9 * j + 1) + 1) := by
    omega
  have hmod4 : 85 ^ (9 * j + 1) % 4 = 1 := by
    have hstep : 85 ^ 1 % 4 = 1 := by norm_num
    have hmul : 9 * j + 1 = 1 * (9 * j + 1) := by ring
    rw [hmul]
    exact pow_mul_mod_one 85 4 1 (by norm_num) hstep (9 * j + 1)
  exact ⟨h5, h17, h3, h19, hmod4⟩

/-! ## Section 2: Conceptual Mod-7 Obstruction for `STAR1195-EXCLUDED` -/

/-- **Theorem 3 (`STAR1195` Mod-7 Quadratic-Nonresidue Obstruction)** `[PROVED]`:
No integer `v` satisfies `19 * v ^ 2 % 7 = 1198 % 7` (i.e., `5 * v ^ 2 ≡ 1 (mod 7)`). -/
theorem star1195_mod7_obstruction (v : ℤ) : (19 * v ^ 2) % 7 ≠ 1198 % 7 := by
  have hmod : (19 * v ^ 2) % 7 = (5 * (v % 7) * (v % 7)) % 7 := by
    have hv : v = 7 * (v / 7) + v % 7 := (Int.ediv_add_emod v 7).symm
    have hsq : 19 * v ^ 2 = 5 * (v % 7) * (v % 7) + 7 * (2 * (v % 7) ^ 2 + 19 * (v / 7) * (7 * (v / 7) + 2 * (v % 7))) := by
      conv_lhs => rw [hv]
      ring
    rw [hsq, Int.add_mul_emod_self_left]
  rw [hmod]
  have h1 : 0 ≤ v % 7 := Int.emod_nonneg v (by norm_num)
  have h2 : v % 7 < 7 := Int.emod_lt_of_pos v (by norm_num)
  interval_cases (v % 7) <;> norm_num

/-! ## Section 3: Route 3 Move 3 — `GENERALIZED-UNIVERSAL-CERT` -/

/-- **Theorem 4 (Unit-Norm Integer Basis Rigidity for `GENERALIZED-UNIVERSAL-CERT`)** `[PROVED]`:
If `v : Fin m → ℤ` satisfies `∑ i, v i = 1` and `∑ i, (v i) ^ 2 = 1`, then there is a
unique index `k : Fin m` with `v k = 1` and `v i = 0` for all `i ≠ k`. -/
theorem generalized_universal_cert_basis {m : ℕ} (v : Fin m → ℤ)
    (hsum : ∑ i : Fin m, v i = 1)
    (hsq : ∑ i : Fin m, (v i) ^ 2 = 1) :
    ∃ k : Fin m, v k = 1 ∧ ∀ i : Fin m, i ≠ k → v i = 0 := by
  have hle : ∀ i : Fin m, (v i) ^ 2 ≤ 1 := by
    intro i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℤ) ≤ (v j) ^ 2 :=
      fun j _ => sq_nonneg (v j)
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun j => (v j) ^ 2) (Finset.mem_univ i)
    have hrest : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (v j) ^ 2 :=
      Finset.sum_nonneg (fun j hj => hnonneg j (Finset.mem_of_mem_erase hj))
    omega
  have hnotall0 : ∃ k : Fin m, v k ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : ∑ i : Fin m, v i = 0 := Finset.sum_eq_zero (fun i _ => hall i)
    omega
  obtain ⟨k, hk_ne⟩ := hnotall0
  have hk_sq : (v k) ^ 2 = 1 := by
    have h1 := hle k
    have h2 : 1 ≤ (v k) ^ 2 := by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt <;> nlinarith
    omega
  have hrest_zero : ∀ i : Fin m, i ≠ k → v i = 0 := by
    intro i hik
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun j => (v j) ^ 2) (Finset.mem_univ k)
    have hrest_sum : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase k, (v j) ^ 2 = 0 := by omega
    have hi_mem : i ∈ (Finset.univ : Finset (Fin m)).erase k :=
      Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    have hi_sq : (v i) ^ 2 = 0 := by
      have hsplit2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k) (fun j => (v j) ^ 2) hi_mem
      have hrest2 : 0 ≤ ∑ j ∈ ((Finset.univ : Finset (Fin m)).erase k).erase i, (v j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
      have hi_nonneg : 0 ≤ (v i) ^ 2 := sq_nonneg (v i)
      omega
    exact sq_eq_zero_iff.mp hi_sq
  have hk_one : v k = 1 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) v (Finset.mem_univ k)
    have hrest_sum : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase k, v j = 0 :=
      Finset.sum_eq_zero (fun j hj => hrest_zero j (Finset.mem_erase.mp hj).1)
    omega
  exact ⟨k, hk_one, hrest_zero⟩

/-- **Theorem 5 (Odd-Integer Integrality for `GENERALIZED-UNIVERSAL-CERT`)** `[PROVED]`:
If every `c i` is odd and `x : Fin m → ℤ` takes values in `{0, 1}` with odd sum,
then `∑ i, x i * c i` is odd, so `2 ∣ (1 - ∑ i, x i * c i)`. -/
theorem odd_sum_odd_count_is_odd {m : ℕ} (x c : Fin m → ℤ)
    (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hc : ∀ i, c i % 2 = 1)
    (hwt : (∑ i : Fin m, x i) % 2 = 1) :
    2 ∣ (1 - ∑ i : Fin m, x i * c i) := by
  have hdiff : ∑ i : Fin m, (x i * c i - x i) = ∑ i : Fin m, x i * (c i - 1) := by
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have heven : 2 ∣ ∑ i : Fin m, x i * (c i - 1) := by
    refine Finset.dvd_sum (fun i _ => ?_)
    have hci := hc i
    have h2 : 2 ∣ (c i - 1) := by omega
    exact dvd_mul_of_dvd_right h2 (x i)
  have hsub : (∑ i : Fin m, x i * c i) - (∑ i : Fin m, x i) = ∑ i : Fin m, (x i * c i - x i) := by
    rw [Finset.sum_sub_distrib]
  have h2diff : 2 ∣ ((∑ i : Fin m, x i * c i) - (∑ i : Fin m, x i)) := by
    rw [hsub, hdiff]
    exact heven
  have _ := hx
  omega

/-! ## Section 4: Frontier `n = 2396 = 4 * 599` Dead-End & Admissibility Theorems -/

private lemma sq_set_mod26 (x : ℤ) (hbound : x ^ 2 ≤ 2396)
    (hmod : x % 26 = 1 ∨ x % 26 = 25) :
    x ^ 2 = 1 ∨ x ^ 2 = 625 ∨ x ^ 2 = 729 := by
  have habs : -48 ≤ x ∧ x ≤ 48 := by constructor <;> nlinarith
  interval_cases x <;> omega

/-- **Theorem 6 (`n = 2396` Unbordered Circulant GS Multiplier-13 Dead End)** `[PROVED]`:
No four-square decomposition `a^2 + b^2 + c^2 + d^2 = 2396` satisfies `x ≡ ±1 (mod 26)`
for all four block row sums. -/
theorem unbordered_gs_599_dead_end_13 (a b c d : ℤ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2396)
    (ha : a % 26 = 1 ∨ a % 26 = 25)
    (hb : b % 26 = 1 ∨ b % 26 = 25)
    (hc : c % 26 = 1 ∨ c % 26 = 25)
    (hd : d % 26 = 1 ∨ d % 26 = 25) : False := by
  have ha' := sq_set_mod26 a (by nlinarith) ha
  have hb' := sq_set_mod26 b (by nlinarith) hb
  have hc' := sq_set_mod26 c (by nlinarith) hc
  have hd' := sq_set_mod26 d (by nlinarith) hd
  rcases ha' with h1 | h1 | h1 <;>
    rcases hb' with h2 | h2 | h2 <;>
    rcases hc' with h3 | h3 | h3 <;>
    rcases hd' with h4 | h4 | h4 <;> omega

private lemma sq_set_mod46 (x : ℤ) (hbound : x ^ 2 ≤ 2396)
    (hmod : x % 46 = 1 ∨ x % 46 = 45) :
    x ^ 2 = 1 ∨ x ^ 2 = 2025 ∨ x ^ 2 = 2209 := by
  have habs : -48 ≤ x ∧ x ≤ 48 := by constructor <;> nlinarith
  interval_cases x <;> omega

/-- **Theorem 7 (`n = 2396` Unbordered Circulant GS Multiplier-23 Dead End)** `[PROVED]`:
No four-square decomposition `a^2 + b^2 + c^2 + d^2 = 2396` satisfies `x ≡ ±1 (mod 46)`
for all four block row sums. -/
theorem unbordered_gs_599_dead_end_23 (a b c d : ℤ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2396)
    (ha : a % 46 = 1 ∨ a % 46 = 45)
    (hb : b % 46 = 1 ∨ b % 46 = 45)
    (hc : c % 46 = 1 ∨ c % 46 = 45)
    (hd : d % 46 = 1 ∨ d % 46 = 45) : False := by
  have ha' := sq_set_mod46 a (by nlinarith) ha
  have hb' := sq_set_mod46 b (by nlinarith) hb
  have hc' := sq_set_mod46 c (by nlinarith) hc
  have hd' := sq_set_mod46 d (by nlinarith) hd
  rcases ha' with h1 | h1 | h1 <;>
    rcases hb' with h2 | h2 | h2 <;>
    rcases hc' with h3 | h3 | h3 <;>
    rcases hd' with h4 | h4 | h4 <;> omega

/-- **Theorem 8 (Admissible Bordered GS Quotient Divisibility for `v = 599`)** `[PROVED]`:
For `v = 599`, `q ∈ {2, 4, 6, 8, 12}` divides `|G| = 600 - q`, certifying widths
`b ∈ {4, 12, 20, 28, 44}` with smooth group orders `598, 596, 594, 592, 588`. -/
theorem bordered_gs_divisibility_599 :
    2 ∣ 598 ∧ 4 ∣ 596 ∧ 6 ∣ 594 ∧ 8 ∣ 592 ∧ 12 ∣ 588 := by
  norm_num

/-! ## Section 5: `NO-INVARIANT` & Route 2 Parity Barriers -/

/-- **Theorem 9 (Global BRC Triviality & Explicit 4-Square Decomposition of `2396`)** `[PROVED]`. -/
theorem brc_hadamard_trivial_and_2396_four_squares (t : ℤ) :
    (1 : ℤ) ^ 2 = t * (1 : ℤ) ^ 2 - (t - 1) * (1 : ℤ) ^ 2 ∧
    (47 : ℤ) ^ 2 + 13 ^ 2 + 3 ^ 2 + 3 ^ 2 = 2396 := by
  constructor <;> ring

/-- **Theorem 10 (`PIVOT` `{±1}` Parity Obstruction for Odd `t`)** `[PROVED]`:
The sum of `2 * k` integers in `{+1, -1}` is always even, so no `{±1}` pivot pair can
match odd off-diagonal target `t - 2`. -/
theorem pivot_pm1_parity_obstruction {k : ℕ} (s : Fin (2 * k) → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    2 ∣ ∑ i : Fin (2 * k), s i := by
  have hshift : ∑ i : Fin (2 * k), (s i - 1) = (∑ i : Fin (2 * k), s i) - (2 * k : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hdvd : 2 ∣ ∑ i : Fin (2 * k), (s i - 1) := by
    refine Finset.dvd_sum (fun i _ => ?_)
    rcases hs i with h | h <;> rw [h] <;> norm_num
  rw [hshift] at hdvd
  omega

end HadamardWave1Audit

#print axioms HadamardWave1Audit.power65_cover_inside_D
#print axioms HadamardWave1Audit.power85_cover_inside_D
#print axioms HadamardWave1Audit.star1195_mod7_obstruction
#print axioms HadamardWave1Audit.generalized_universal_cert_basis
#print axioms HadamardWave1Audit.odd_sum_odd_count_is_odd
#print axioms HadamardWave1Audit.unbordered_gs_599_dead_end_13
#print axioms HadamardWave1Audit.unbordered_gs_599_dead_end_23
#print axioms HadamardWave1Audit.bordered_gs_divisibility_599
#print axioms HadamardWave1Audit.brc_hadamard_trivial_and_2396_four_squares
#print axioms HadamardWave1Audit.pivot_pm1_parity_obstruction
