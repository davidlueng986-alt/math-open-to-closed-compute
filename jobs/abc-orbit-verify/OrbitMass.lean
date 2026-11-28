import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Squarefree kernels and the repeated-prime route to an abc disproof -/

open Finset
open scoped BigOperators

namespace ABC.OrbitMass

/-- The product of distinct primes dividing n. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The positive squarefree part left on removing the largest square factor. -/
def squarefreeKernel (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

/-- The mass supplied by one member of the prime factorization. -/
noncomputable def primeMass (n p : ℕ) : ℝ :=
  ((n.factorization p : ℝ) - 1) * Real.log (p : ℝ)

/-- Repeated prime-power mass, with each prime's first occurrence removed. -/
noncomputable def repeatedMass (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, primeMass n p

private theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

private theorem log_radical (n : ℕ) :
    Real.log (radical n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
  simp only [radical, Nat.cast_prod]
  exact Real.log_prod _ _ fun _ hp => by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'

private theorem log_kernel (n : ℕ) :
    Real.log (squarefreeKernel n : ℝ) =
      ∑ p ∈ n.primeFactors, (↑(n.factorization p % 2) : ℝ) * Real.log (p : ℝ) := by
  simp only [squarefreeKernel, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne')

theorem repeatedMass_eq_log_sub (n : ℕ) :
    repeatedMass n = Real.log (n : ℝ) - Real.log (radical n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, log_radical]
  simp only [repeatedMass, primeMass, Finsupp.sum, Nat.support_factorization, sub_mul,
    one_mul, Finset.sum_sub_distrib]

/-- The log gap from removing the largest square controls the repeated-prime mass. -/
theorem squarefreeKernel_mass_bounds (n : ℕ) :
    let gap := Real.log (n : ℝ) - Real.log (squarefreeKernel n : ℝ)
    gap / 2 ≤ repeatedMass n ∧ repeatedMass n ≤ gap := by
  dsimp only
  rw [Real.log_nat_eq_sum_factorization, log_kernel]
  simp only [Finsupp.sum, Nat.support_factorization, ← Finset.sum_sub_distrib,
    ← sub_mul, repeatedMass, primeMass]
  constructor
  · rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    rw [← div_eq_mul_inv]
    have hpLog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    have hfac : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
    have htwice : n.factorization p - (n.factorization p % 2) ≤
        2 * (n.factorization p - 1) := by omega
    have hcast : (↑(n.factorization p - n.factorization p % 2) : ℝ) ≤
        ↑(2 * (n.factorization p - 1)) := by exact_mod_cast htwice
    push_cast [Nat.cast_sub (Nat.mod_le _ _), Nat.cast_sub hfac] at hcast
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [mul_le_mul_of_nonneg_right hcast hpLog]
  · apply Finset.sum_le_sum
    intro p hp
    have hpLog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    have hrem : n.factorization p % 2 ≤ 1 := by omega
    have hremCast : (↑(n.factorization p % 2) : ℝ) ≤ 1 := by exact_mod_cast hrem
    exact mul_le_mul_of_nonneg_right (by linarith) hpLog

/-- A positive primitive abc triple is determined by its two summands. -/
structure Seed where
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  coprime : a.Coprime b
  odd_sum : Odd (a + b)

def height (s : Seed) : ℕ := s.a + s.b

def difference (s : Seed) : ℕ := Nat.dist s.a s.b

def radTriple (s : Seed) : ℕ := radical (s.a * s.b * height s)

private theorem diff_odd (s : Seed) : Odd (difference s) := by
  have h := Nat.odd_iff.mp s.odd_sum
  rw [Nat.odd_iff]
  unfold difference Nat.dist
  omega

private theorem diff_pos (s : Seed) : 0 < difference s := by
  have h := Nat.odd_iff.mp (diff_odd s)
  omega

private theorem height_pos (s : Seed) : 0 < height s := by
  have h := s.a_pos
  unfold height
  omega

private theorem diff_le_height (s : Seed) : difference s ≤ height s := by
  unfold difference height Nat.dist
  omega

private theorem dist_coprime_left {a b : ℕ} (h : a.Coprime b) :
    (Nat.dist a b).Coprime a := by
  rcases le_total a b with hab | hba
  · exact (Nat.coprime_sub_self_left hab).2 h.symm
      |> fun hs => by simpa only [Nat.dist_eq_sub_of_le hab] using hs
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.coprime_comm]
    exact (Nat.coprime_self_sub_right hba).2 h

private theorem diff_coprime_height (s : Seed) : (difference s).Coprime (height s) := by
  have hd2 := (diff_odd s).coprime_two_right
  have hda := dist_coprime_left s.coprime
  have hdb := dist_coprime_left s.coprime.symm
  rw [Nat.dist_comm] at hdb
  unfold difference height at *
  rcases le_total s.a s.b with hab | hba
  · rw [show s.a + s.b = Nat.dist s.a s.b + 2 * s.a by
      rw [Nat.dist_eq_sub_of_le hab]
      omega, Nat.coprime_self_add_right]
    exact hd2.mul_right hda
  · rw [show s.a + s.b = Nat.dist s.a s.b + 2 * s.b by
      rw [Nat.dist_eq_sub_of_le_right hba]
      omega, Nat.coprime_self_add_right]
    exact hd2.mul_right hdb

def next (s : Seed) : Seed where
  a := difference s ^ 2
  b := 4 * (s.a * s.b)
  a_pos := pow_pos (diff_pos s) _
  b_pos := by
    have := s.a_pos
    have := s.b_pos
    positivity
  coprime := by
    have ha := dist_coprime_left s.coprime
    have hb := dist_coprime_left s.coprime.symm
    rw [Nat.dist_comm] at hb
    exact (((diff_odd s).coprime_two_right.pow_right 2).mul_right
      (ha.mul_right hb)).pow_left 2
  odd_sum := by
    have h : Odd (difference s ^ 2) := (diff_odd s).pow
    rw [Nat.odd_iff] at h ⊢
    omega

theorem height_next (s : Seed) : height (next s) = height s ^ 2 := by
  change difference s ^ 2 + 4 * (s.a * s.b) = (s.a + s.b) ^ 2
  have h : s.a ≤ s.b ∨ s.b ≤ s.a := le_total _ _
  rcases h with hab | hba
  · have he : difference s + s.a = s.b := by
      unfold difference
      rw [Nat.dist_eq_sub_of_le hab]
      omega
    rw [← he]
    ring
  · have he : difference s + s.b = s.a := by
      unfold difference
      rw [Nat.dist_eq_sub_of_le_right hba]
      omega
    rw [← he]
    ring

/-- The old and new prime supports are disjoint and 2 is already in the old support. -/
theorem radical_next (s : Seed) :
    radTriple (next s) = radTriple s * radical (difference s) := by
  have hab := mul_pos s.a_pos s.b_pos
  have hD := diff_pos s
  have hC := height_pos s
  have hDabc : (difference s).Coprime (s.a * s.b * height s) := by
    have hb := dist_coprime_left s.coprime.symm
    rw [Nat.dist_comm] at hb
    exact ((dist_coprime_left s.coprime).mul_right hb).mul_right (diff_coprime_height s)
  have hfour : (4 * (s.a * s.b)).primeFactors = (s.a * s.b).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) hab.ne', Finset.union_eq_right]
    intro p hp
    have hp' : (4 : ℕ).primeFactors = {2} :=
      Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
    rw [hp', Finset.mem_singleton] at hp
    subst p
    refine Nat.mem_primeFactors.2 ⟨Nat.prime_two, ?_, hab.ne'⟩
    rw [← even_iff_two_dvd, Nat.even_iff]
    have h := Nat.odd_iff.mp s.odd_sum
    have hz : s.a % 2 = 0 ∨ s.b % 2 = 0 := by omega
    rw [Nat.mul_mod]
    rcases hz with ha | hb
    · simp [ha]
    · simp [hb]
  unfold radTriple
  rw [height_next]
  change (∏ p ∈ (difference s ^ 2 * (4 * (s.a * s.b)) * height s ^ 2).primeFactors, p) =
    radical (s.a * s.b * height s) * radical (difference s)
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero _ hD.ne')
      (mul_ne_zero (by decide : (4 : ℕ) ≠ 0) hab.ne')) (pow_ne_zero _ hC.ne'),
    Nat.primeFactors_mul (pow_ne_zero _ hD.ne')
      (mul_ne_zero (by decide : (4 : ℕ) ≠ 0) hab.ne'),
    Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), hfour,
    Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), Finset.union_assoc,
    ← Nat.primeFactors_mul hab.ne' hC.ne']
  rw [Finset.prod_union hDabc.disjoint_primeFactors]
  exact mul_comm _ _

def iterate (s : Seed) : ℕ → Seed
  | 0 => s
  | j + 1 => next (iterate s j)

theorem log_height_iterate (s : Seed) (j : ℕ) :
    Real.log (height (iterate s j) : ℝ) = (2 : ℝ) ^ j * Real.log (height s : ℝ) := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    rw [iterate, height_next, Nat.cast_pow, Real.log_pow, ih, pow_succ]
    push_cast
    ring

private theorem log_radical_le_log (n : ℕ) (hn : 0 < n) :
    Real.log (radical n : ℝ) ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by exact_mod_cast radical_pos n)
    (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

private theorem log_radTriple_next (s : Seed) :
    Real.log (radTriple (next s) : ℝ) =
      Real.log (radTriple s : ℝ) + Real.log (radical (difference s) : ℝ) := by
  rw [radical_next, Nat.cast_mul, Real.log_mul]
  · exact_mod_cast (radical_pos _).ne'
  · exact_mod_cast (radical_pos _).ne'

private theorem log_height_next (s : Seed) :
    Real.log (height (next s) : ℝ) = 2 * Real.log (height s : ℝ) := by
  rw [height_next, Nat.cast_pow, Real.log_pow]
  norm_num

private theorem log_diff_le_log_height (s : Seed) :
    Real.log (difference s : ℝ) ≤ Real.log (height s : ℝ) :=
  Real.log_le_log (by exact_mod_cast diff_pos s) (by exact_mod_cast diff_le_height s)

private noncomputable def initialDeficit (s : Seed) : ℝ :=
  Real.log (radTriple s : ℝ) - Real.log (height s : ℝ)

private theorem uniform_upper (s : Seed) (j : ℕ) :
    Real.log (radTriple (iterate s j) : ℝ) ≤
      Real.log (height (iterate s j) : ℝ) + initialDeficit s := by
  induction j with
  | zero => simp [iterate, initialDeficit]
  | succ j ih =>
    rw [iterate, log_radTriple_next, log_height_next]
    have u := log_radical_le_log _ (diff_pos (iterate s j))
    have v := log_diff_le_log_height (iterate s j)
    linarith

/-- A one-level mass gain survives in the next primitive triple. -/
theorem next_radical_deficit (s : Seed) (j : ℕ) :
    Real.log (radTriple (iterate s (j + 1)) : ℝ) + repeatedMass (difference (iterate s j)) ≤
      Real.log (height (iterate s (j + 1)) : ℝ) + initialDeficit s := by
  rw [iterate, log_radTriple_next, log_height_next, repeatedMass_eq_log_sub]
  linarith [uniform_upper s j, log_diff_le_log_height (iterate s j)]

/-- The standard positive-epsilon abc bound for positive coprime summands. -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ((a + b : ℕ) : ℝ) ≤ K * (radical (a * b * (a + b)) : ℝ) ^ (1 + ε)

/-- W2-A1-FORWARD with prime-factor mass as the hypothesis. The seed is fixed
outside the unbounded-index quantifier. -/
theorem abc_false_of_frequent_repeatedMass (s : Seed) {κ : ℝ} (hκ : 0 < κ)
    (frequent : ∀ N : ℕ, ∃ j ≥ N, κ * (2 : ℝ) ^ j ≤ repeatedMass (difference (iterate s j))) :
    ¬ ABCConjecture := by
  intro abc
  let L := Real.log (height s : ℝ)
  have hL : 0 < L := by
    apply Real.log_pos
    have ha := s.a_pos
    have hb := s.b_pos
    exact_mod_cast (show 1 < height s by unfold height; omega)
  let ε := κ / (4 * L)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεL : ε * L = κ / 4 := by
    dsimp [ε]
    field_simp [hL.ne']
    ring
  obtain ⟨K, hK, bound⟩ := abc ε hε
  let B := Real.log K + (1 + ε) * initialDeficit s
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / (κ / 2)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨j, hj, hm⟩ := frequent N
  have hjpow : B / (κ / 2) < (2 : ℝ) ^ j :=
    hN.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have hbig : B < (κ / 2) * (2 : ℝ) ^ j := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < κ / 2)).mp hjpow
  let t := iterate s (j + 1)
  have hlogc : Real.log (height t : ℝ) = 2 * (2 : ℝ) ^ j * L := by
    rw [log_height_iterate, pow_succ]
    ring
  have hlogr := next_radical_deficit s j
  change Real.log (radTriple t : ℝ) + repeatedMass (difference (iterate s j)) ≤
    Real.log (height t : ℝ) + initialDeficit s at hlogr
  have hupper : Real.log (radTriple t : ℝ) ≤
      Real.log (height t : ℝ) + initialDeficit s - κ * (2 : ℝ) ^ j := by
    linarith
  have hbound : (height t : ℝ) ≤ K * (radTriple t : ℝ) ^ (1 + ε) :=
    bound t.a t.b t.a_pos t.b_pos t.coprime
  have hr : 0 < (radTriple t : ℝ) := by exact_mod_cast radical_pos _
  have hlogBound := Real.log_le_log (by exact_mod_cast height_pos t) hbound
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at hlogBound
  have hweighted := mul_le_mul_of_nonneg_left hupper (by linarith : 0 ≤ 1 + ε)
  have hcombine : κ * (2 : ℝ) ^ j - ε * (2 * (2 : ℝ) ^ j * L) ≤ B := by
    dsimp only [B]
    rw [hlogc] at hlogBound hweighted
    nlinarith [mul_nonneg hε.le (mul_nonneg hκ.le (by positivity : 0 ≤ (2 : ℝ) ^ j))]
  rw [show ε * (2 * (2 : ℝ) ^ j * L) = (κ / 2) * (2 : ℝ) ^ j by
    calc
      ε * (2 * (2 : ℝ) ^ j * L) = 2 * (ε * L) * (2 : ℝ) ^ j := by ring
      _ = _ := by rw [hεL]; ring] at hcombine
  linarith

/-- The kernel criterion in the orbit report implies the same abc disproof. -/
theorem abc_false_of_frequent_squarefree_gap (s : Seed) {κ : ℝ} (hκ : 0 < κ)
    (frequent : ∀ N : ℕ, ∃ j ≥ N, κ * (2 : ℝ) ^ j ≤
      Real.log (difference (iterate s j) : ℝ) -
        Real.log (squarefreeKernel (difference (iterate s j)) : ℝ)) :
    ¬ ABCConjecture := by
  refine abc_false_of_frequent_repeatedMass s (show 0 < κ / 2 by positivity) ?_
  intro N
  obtain ⟨j, hj, hgap⟩ := frequent N
  refine ⟨j, hj, ?_⟩
  have h := (squarefreeKernel_mass_bounds (difference (iterate s j))).1
  linarith

private theorem primeMass_nonneg {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 ≤ primeMass n p := by
  have hm : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hlog

/-- The prime power remaining after removing the first factor of p. -/
def excessPower (n p : ℕ) : ℕ := p ^ (n.factorization p - 1)

/-- Mass from primes that pass both cutoffs. -/
noncomputable def primeTailMass (n : ℕ) (primeCutoff : ℝ) (excessCutoff : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ => primeCutoff < (p : ℝ) ∧ excessCutoff < excessPower n p),
    primeMass n p

/-- The small-excess cut can discard contributions from exponent-two primes only.
Primes of exponent one have mass zero. -/
theorem smallExcessMass_eq_doublePrimeMass (n minPrime cutoff : ℕ)
    (support : ∀ p ∈ n.primeFactors, minPrime ≤ p) (small : cutoff < minPrime ^ 2) :
    (∑ p ∈ n.primeFactors.filter (fun p => excessPower n p ≤ cutoff), primeMass n p) =
      ∑ p ∈ n.primeFactors.filter (fun p => n.factorization p = 2 ∧ p ≤ cutoff), Real.log (p : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hex : n.factorization p = 2
  · norm_num [hex, excessPower, primeMass]
  · have hno : ¬(n.factorization p = 2 ∧ p ≤ cutoff) := fun h => hex h.1
    rw [if_neg hno]
    by_cases hcut : excessPower n p ≤ cutoff
    · rw [if_pos hcut]
      have he : n.factorization p ≤ 2 := by
        by_contra! hh
        have hp_ge : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
        have hpower : p ^ 2 ≤ excessPower n p :=
          pow_le_pow_right₀ hp_ge (by omega)
        exact (not_le_of_gt small) ((Nat.pow_le_pow_left (support p hp) 2).trans (hpower.trans hcut))
      have hpos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hp))
      have hone : n.factorization p = 1 := by omega
      simp [primeMass, hone]
    · rw [if_neg hcut]

/-- Discarding a union costs at most the sum of the two individual discarded masses. -/
theorem primeTail_loss_bounds (n : ℕ) (B : ℝ) (X : ℕ) :
    0 ≤ repeatedMass n - primeTailMass n B X ∧
      repeatedMass n - primeTailMass n B X ≤
        (∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ B), primeMass n p) +
        (∑ p ∈ n.primeFactors.filter (fun p => excessPower n p ≤ X), primeMass n p) := by
  classical
  simp only [repeatedMass, primeTailMass]
  have hsplit := n.primeFactors.sum_filter_add_sum_filter_not
    (fun p : ℕ => B < (p : ℝ) ∧ X < excessPower n p) (primeMass n)
  rw [← hsplit, add_sub_cancel_left]
  constructor
  · exact Finset.sum_nonneg (fun p hp => primeMass_nonneg (Finset.mem_filter.mp hp).1)
  · rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hnonneg := primeMass_nonneg hp
    by_cases hpB : B < (p : ℝ) <;> by_cases hpX : X < excessPower n p <;>
      simp [hpB, hpX, not_le_of_gt, le_of_not_gt, hnonneg]

def FrequentMass (sequence : ℕ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, ∃ j ≥ N, κ * (2 : ℝ) ^ j ≤ sequence j

/-- An eventual small bound on the omitted mass preserves the unbounded-index witness. -/
theorem frequent_primeTail_iff_repeated (s : Seed) (B : ℕ → ℝ) (X : ℕ → ℕ)
    (small : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
      repeatedMass (difference (iterate s j)) -
        primeTailMass (difference (iterate s j)) (B j) (X j) ≤ η * (2 : ℝ) ^ j) :
    FrequentMass (fun j => primeTailMass (difference (iterate s j)) (B j) (X j)) ↔
      FrequentMass (fun j => repeatedMass (difference (iterate s j))) := by
  constructor
  · rintro ⟨κ, hκ, frequent⟩
    refine ⟨κ, hκ, fun N => ?_⟩
    obtain ⟨j, hj, hm⟩ := frequent N
    have hle := (primeTail_loss_bounds (difference (iterate s j)) (B j) (X j)).1
    exact ⟨j, hj, by linarith⟩
  · rintro ⟨κ, hκ, frequent⟩
    have hh : 0 < κ / 2 := by positivity
    obtain ⟨N₀, hN₀⟩ := small (κ / 2) hh
    refine ⟨κ / 2, hh, fun N => ?_⟩
    obtain ⟨j, hj, hm⟩ := frequent (max N N₀)
    refine ⟨j, (le_max_left N N₀).trans hj, ?_⟩
    have hb := hN₀ j ((le_max_right N N₀).trans hj)
    linarith

/-- Positive mass in the retained primes already suffices for a disproof. -/
theorem abc_false_of_frequent_primeTail (s : Seed) (B : ℕ → ℝ) (X : ℕ → ℕ)
    (frequent : FrequentMass (fun j => primeTailMass (difference (iterate s j)) (B j) (X j))) :
    ¬ ABCConjecture := by
  obtain ⟨κ, hκ, hm⟩ := frequent
  refine abc_false_of_frequent_repeatedMass s hκ (fun N => ?_)
  obtain ⟨j, hj, hb⟩ := hm N
  have hle := (primeTail_loss_bounds (difference (iterate s j)) (B j) (X j)).1
  exact ⟨j, hj, by linarith⟩

/-- The trivial progression count used before applying any prime-distribution bound. -/
theorem plusMinusMod_card_le (s : Finset ℕ) (modulus limit : ℕ)
    (bounded : ∀ p ∈ s, p ≤ limit)
    (classes : ∀ p ∈ s, p % modulus = 1 ∨ p % modulus = modulus - 1) :
    s.card ≤ 2 * (limit / modulus + 1) := by
  let f (p : ℕ) := (p / modulus, p % modulus)
  let residues : Finset ℕ := {1, modulus - 1}
  let grid := Finset.range (limit / modulus + 1) ×ˢ residues
  have hin : ∀ p ∈ s, f p ∈ grid := by
    intro p hp
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bounded p hp)))
    · simpa [f, residues] using classes p hp
  have hinj : (s : Set ℕ).InjOn f := by
    intro a _ b _ he
    have hq : a / modulus = b / modulus := congrArg Prod.fst he
    have hr : a % modulus = b % modulus := congrArg Prod.snd he
    calc a = a % modulus + modulus * (a / modulus) := (Nat.mod_add_div a modulus).symm
      _ = b % modulus + modulus * (b / modulus) := by rw [hq, hr]
      _ = b := Nat.mod_add_div b modulus
  have hcount := Finset.card_le_card_of_injOn f hin hinj
  have htwo : residues.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  calc s.card ≤ grid.card := hcount
    _ = (limit / modulus + 1) * residues.card := by simp [grid]
    _ ≤ 2 * (limit / modulus + 1) := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ htwo


/-- The increased common multiplicity after squaring an evaluated quotient. -/
theorem squareGain_valuation_le (h a g t : ℕ) (ht : t ≤ h + g) :
    min (h + a) (2 * (h + g - t)) - min (h + a) (h + g - t) ≤
      min a (h + 2 * g) + min h t := by
  omega

private theorem natAbs_sub_eq_difference (s : Seed) :
    ((s.a : ℤ) - (s.b : ℤ)).natAbs = difference s := by
  unfold difference
  rcases le_total s.a s.b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    rw [show (s.a : ℤ) - (s.b : ℤ) = -((s.b - s.a : ℕ) : ℤ) by
      rw [Nat.cast_sub h]; ring, Int.natAbs_neg, Int.natAbs_natCast]
  · rw [Nat.dist_eq_sub_of_le_right h]
    rw [← Nat.cast_sub h, Int.natAbs_natCast]

private theorem next_two_square_coordinates (s : Seed) (x y : ℤ)
    (ha : (s.a : ℤ) = x ^ 2) (hb : (s.b : ℤ) = 2 * y ^ 2) :
    ((next s).a : ℤ) = (x ^ 2 - 2 * y ^ 2) ^ 2 ∧
      ((next s).b : ℤ) = 2 * (2 * x * y) ^ 2 := by
  constructor
  · change ((difference s ^ 2 : ℕ) : ℤ) = _
    rw [Nat.cast_pow, ← natAbs_sub_eq_difference, Int.natAbs_sq, ha, hb]
  · change ((4 * (s.a * s.b) : ℕ) : ℤ) = _
    push_cast
    rw [ha, hb]
    ring

private theorem two_square_factors_coprime (s : Seed) (x y : ℤ)
    (ha : (s.a : ℤ) = x ^ 2) (hb : (s.b : ℤ) = 2 * y ^ 2) :
    Nat.Coprime (x ^ 2 + 2 * y ^ 2 + 4 * x * y).natAbs
      (x ^ 2 + 2 * y ^ 2 - 4 * x * y).natAbs := by
  by_contra h
  obtain ⟨p, hp, hplus, hminus⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hplus' := Int.natCast_dvd.mpr hplus
  have hminus' := Int.natCast_dvd.mpr hminus
  have hnot2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h2
    have h2' : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
    have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    subst p
    have hs : (2 : ℤ) ∣ (s.a : ℤ) + (s.b : ℤ) := by
      rw [ha, hb]
      have hf : (x ^ 2 + 2 * y ^ 2 + 4 * x * y) - 4 * (x * y) =
          x ^ 2 + 2 * y ^ 2 := by ring
      rw [← hf]
      exact dvd_sub hplus' ⟨2 * (x * y), by ring⟩
    have hs' : 2 ∣ s.a + s.b := by
      exact_mod_cast hs
    have hodd := Nat.odd_iff.mp s.odd_sum
    have heven := Nat.mod_eq_zero_of_dvd hs'
    omega
  have hsum : (p : ℤ) ∣ 2 * (x ^ 2 + 2 * y ^ 2) := by
    convert dvd_add hplus' hminus' using 1
    ring
  have hs : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 :=
    (hp'.dvd_mul.mp hsum).resolve_left hnot2
  have hdif : (p : ℤ) ∣ 8 * (x * y) := by
    convert dvd_sub hplus' hminus' using 1
    ring
  have hnot8 : ¬ (p : ℤ) ∣ (8 : ℤ) := by
    intro hd
    apply hnot2
    apply hp'.dvd_of_dvd_pow (n := 3)
    convert hd using 1
  have hxy := hp'.dvd_mul.mp ((hp'.dvd_mul.mp hdif).resolve_left hnot8)
  have hpair : (p : ℤ) ∣ x ^ 2 ∧ (p : ℤ) ∣ 2 * y ^ 2 := by
    rcases hxy with hx | hy
    · have hxs := hx.trans (dvd_pow_self x (by decide : (2 : ℕ) ≠ 0))
      refine ⟨hxs, ?_⟩
      convert dvd_sub hs hxs using 1
      ring
    · have hys : (p : ℤ) ∣ 2 * y ^ 2 :=
        (hy.trans (dvd_pow_self y (by decide : (2 : ℕ) ≠ 0))).trans (dvd_mul_left _ _)
      refine ⟨?_, hys⟩
      convert dvd_sub hs hys using 1
      ring
  have ha' : p ∣ s.a := Int.natCast_dvd_natCast.mp (ha ▸ hpair.1)
  have hb' : p ∣ s.b := Int.natCast_dvd_natCast.mp (hb ▸ hpair.2)
  have hone := Nat.dvd_gcd ha' hb'
  rw [s.coprime.gcd_eq_one] at hone
  exact hp.ne_one (Nat.dvd_one.mp hone)

private theorem two_square_split_bounds (s : Seed) (x y : ℤ)
    (ha : (s.a : ℤ) = x ^ 2) (hb : (s.b : ℤ) = 2 * y ^ 2) :
    ∃ l r : ℕ, difference (next s) = l * r ∧ l.Coprime r ∧
      l ≤ 3 * height s ∧ r ≤ 3 * height s := by
  let l := x ^ 2 + 2 * y ^ 2 + 4 * x * y
  let r := x ^ 2 + 2 * y ^ 2 - 4 * x * y
  have hc : (height s : ℤ) = x ^ 2 + 2 * y ^ 2 := by
    simp [height, ha, hb]
  have ⟨hxa, hyb⟩ := next_two_square_coordinates s x y ha hb
  refine ⟨l.natAbs, r.natAbs, ?_, two_square_factors_coprime s x y ha hb, ?_, ?_⟩
  · rw [← natAbs_sub_eq_difference, hxa, hyb, ← Int.natAbs_mul]
    congr 1
    dsimp [l, r]
    ring
  all_goals
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_mul, Nat.cast_ofNat, hc, abs_le]
    dsimp [l, r]
    constructor <;>
      nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

/-- For the family with summands x² and 2y², every prime power of the next difference
lies in a single half-size factor. -/
theorem two_square_orbit_prime_power_bound (s : Seed) (x y : ℤ)
    (ha : (s.a : ℤ) = x ^ 2) (hb : (s.b : ℤ) = 2 * y ^ 2)
    (j : ℕ) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hdiv : p ^ e ∣ difference (iterate s (j + 1))) :
    p ^ e ≤ 3 * height (iterate s j) := by
  have hcoords : ∀ k : ℕ, ∃ u v : ℤ,
      ((iterate s k).a : ℤ) = u ^ 2 ∧ ((iterate s k).b : ℤ) = 2 * v ^ 2 := by
    intro k
    induction k with
    | zero => exact ⟨x, y, ha, hb⟩
    | succ k ih =>
      obtain ⟨u, v, hu, hv⟩ := ih
      exact ⟨u ^ 2 - 2 * v ^ 2, 2 * u * v,
        next_two_square_coordinates (iterate s k) u v hu hv⟩
  obtain ⟨u, v, hu, hv⟩ := hcoords j
  obtain ⟨l, r, hprod, hcop, hl, hr⟩ := two_square_split_bounds (iterate s j) u v hu hv
  change p ^ e ∣ difference (next (iterate s j)) at hdiv
  have hpos := diff_pos (next (iterate s j))
  rw [hprod] at hdiv hpos
  obtain hdl | hdr := (hcop.isPrimePow_dvd_mul (hp.isPrimePow.pow he)).mp hdiv
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)) hdl).trans hl
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)) hdr).trans hr

end ABC.OrbitMass

#print axioms ABC.OrbitMass.squarefreeKernel_mass_bounds
#print axioms ABC.OrbitMass.radical_next
#print axioms ABC.OrbitMass.abc_false_of_frequent_repeatedMass
#print axioms ABC.OrbitMass.abc_false_of_frequent_squarefree_gap

#print axioms ABC.OrbitMass.smallExcessMass_eq_doublePrimeMass
#print axioms ABC.OrbitMass.primeTail_loss_bounds
#print axioms ABC.OrbitMass.frequent_primeTail_iff_repeated
#print axioms ABC.OrbitMass.abc_false_of_frequent_primeTail
#print axioms ABC.OrbitMass.plusMinusMod_card_le

#print axioms ABC.OrbitMass.squareGain_valuation_le
#print axioms ABC.OrbitMass.two_square_orbit_prime_power_bound
