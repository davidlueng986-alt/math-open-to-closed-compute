import Mathlib

/-!
# Erdős Problem 699 (`JSP-000569`) — Structural Obstructions & Partial Closures

Canonical statement (`FormalConjectures/ErdosProblems/699.lean`):
```lean
∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
  ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)
```

In this file we prove (with zero `sorry` and zero custom axioms):
1. `erdos_699_i_le_2`: Unconditional closure for `i ∈ {1, 2}`.
2. `erdos_699_prime_counting_bound`: Every counterexample `(n, i, j)` satisfies
   `n ^ (i - Nat.primeCounting (i - 1)) < j ^ i`, strictly strengthening the
   known `n ≤ j ^ 2` bound (`PALOMAR-2026-10-27-000020`).
3. `erdos_699_of_j_sq_le_n`: Unconditional closure for all `n ≥ j ^ 2`.
4. `erdos_699_i3_of_j_cube_le_n_sq`: Unconditional closure for `i = 3` whenever `n ^ 2 ≥ j ^ 3`.
5. `erdos_699_i5_of_j_pow5_le_n_cube`: Unconditional closure for `i = 5` whenever `n ^ 3 ≥ j ^ 5`.
6. `erdos_699_i7_of_j_pow7_le_n_pow4`: Unconditional closure for `i = 7` whenever `n ^ 4 ≥ j ^ 7`.
7. `erdos_699_prime_in_interval`: Unconditional closure whenever a prime `p > j` lies in `(n - i, n]`.
8. Legendre-Kummer prime-power divisibility obstructions:
   `pow_dvd_j_of_pow_dvd_n_of_not_dvd_choose`,
   `pow_dvd_j_mul_sub_one_of_pow_dvd_n_sub_one`,
   `pow_dvd_j_mul_sub_one_sub_two_of_pow_dvd_n_sub_two`.
9. `erdos_699_i3_odd`: Unconditional closure for `i = 3` and ALL odd `n`.
10. `erdos_699_i3_2adic_bound`: Every counterexample with `i = 3` satisfies
    `2 ∣ n` and `n ≤ 9 * 2 ^ (2 * n.factorization 2 - 2) + 1`.
-/

namespace Erdos699

open Nat Finset BigOperators

/-! ### Section 1: Fundamental Binomial-GCD Identity and `i ≤ 2` Closure -/

lemma choose_mul_choose_eq {n i j : ℕ} (hij : i ≤ j) (_hjn : j ≤ n) :
    n.choose i * (n - i).choose (j - i) = n.choose j * j.choose i := by
  exact (@Nat.choose_mul n j i hij).symm

lemma choose_le_choose_mul_gcd {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    n.choose i ≤ j.choose i * Nat.gcd (n.choose i) (n.choose j) := by
  have hpos : 0 < n.choose i := Nat.choose_pos (le_trans hij hjn)
  have hmul : n.choose i ∣ n.choose j * j.choose i := by
    refine ⟨(n - i).choose (j - i), ?_⟩
    exact (choose_mul_choose_eq hij hjn).symm
  have hdvd : n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
    have h1 : n.choose i ∣ n.choose i * j.choose i := dvd_mul_right _ _
    have h2 : n.choose i ∣ n.choose j * j.choose i := hmul
    have h3 : n.choose i ∣ Nat.gcd (n.choose i * j.choose i) (n.choose j * j.choose i) :=
      Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_right] at h3
  have hpos_rhs : 0 < Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
    apply Nat.mul_pos
    · exact Nat.gcd_pos_of_pos_left _ hpos
    · exact Nat.choose_pos hij
  have hle := Nat.le_of_dvd hpos_rhs hdvd
  simpa [Nat.mul_comm] using hle

lemma choose_lt_choose_of_lt {i j n : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j < n) :
    j.choose i < n.choose i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  induction n, hjn using Nat.le_induction with
  | base =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have hpos : 0 < j.choose k := Nat.choose_pos (by omega)
    omega
  | succ m hm ih =>
    have hstep : m.choose (k + 1) < (m + 1).choose (k + 1) := by
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      have hpos : 0 < m.choose k := Nat.choose_pos (by omega)
      omega
    exact lt_trans ih hstep

lemma gcd_choose_gt_one {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) :
    1 < Nat.gcd (n.choose i) (n.choose j) := by
  have hjn_lt : j < n := by omega
  have hlt : j.choose i < n.choose i := choose_lt_choose_of_lt hi (le_of_lt hij) hjn_lt
  have hle : n.choose i ≤ j.choose i * Nat.gcd (n.choose i) (n.choose j) :=
    choose_le_choose_mul_gcd (le_of_lt hij) (le_of_lt hjn_lt)
  by_contra h
  have hg1 : Nat.gcd (n.choose i) (n.choose j) ≤ 1 := by omega
  have hmul_le : j.choose i * Nat.gcd (n.choose i) (n.choose j) ≤ j.choose i * 1 :=
    Nat.mul_le_mul_left _ hg1
  omega

/-- **Theorem 1**: Erdős Problem 699 holds unconditionally for all `i ∈ {1, 2}`. -/
theorem erdos_699_i_le_2 (n i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hgt : 1 < Nat.gcd (n.choose i) (n.choose j) := gcd_choose_gt_one hi1 hij hjn
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (n.choose i) (n.choose j) ≠ 1)
  exact ⟨p, hp, le_trans hi2 hp.two_le, hdvd⟩

/-! ### Section 2: Strict Ratio Inequality and Sharp Prime-Counting Obstruction -/

lemma pow_mul_choose_lt {n i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hjn : j < n) :
    n ^ i * j.choose i < j ^ i * n.choose i := by
  induction i, hi using Nat.le_induction with
  | base =>
    have hj2 : 2 * j.choose 2 = j * (j - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    have hn2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    suffices h : 2 * (n ^ 2 * j.choose 2) < 2 * (j ^ 2 * n.choose 2) by omega
    have hL : 2 * (n ^ 2 * j.choose 2) = n ^ 2 * (j * (j - 1)) := by
      rw [← hj2]; ring
    have hR : 2 * (j ^ 2 * n.choose 2) = j ^ 2 * (n * (n - 1)) := by
      rw [← hn2]; ring
    rw [hL, hR]
    have h1 : n * (j - 1) < j * (n - 1) := by
      zify [show 1 ≤ j by omega, show 1 ≤ n by omega]
      nlinarith
    have hpos : 0 < n * j := Nat.mul_pos (by omega) (by omega)
    calc n ^ 2 * (j * (j - 1)) = (n * j) * (n * (j - 1)) := by ring
      _ < (n * j) * (j * (n - 1)) := Nat.mul_lt_mul_of_pos_left h1 hpos
      _ = j ^ 2 * (n * (n - 1)) := by ring
  | succ k hk ih =>
    have hkj : k < j := by omega
    have ih' := ih hkj
    have hmul_j : j.choose (k + 1) * (k + 1) = j.choose k * (j - k) := by
      have := Nat.choose_succ_right_eq j k
      linarith
    have hmul_n : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      linarith
    suffices h : n ^ (k + 1) * j.choose (k + 1) * (k + 1) < j ^ (k + 1) * n.choose (k + 1) * (k + 1) by
      exact Nat.lt_of_mul_lt_mul_right h
    have hLHS : n ^ (k + 1) * j.choose (k + 1) * (k + 1) = (n ^ k * j.choose k) * (n * (j - k)) := by
      calc n ^ (k + 1) * j.choose (k + 1) * (k + 1)
          = n ^ (k + 1) * (j.choose (k + 1) * (k + 1)) := by ring
        _ = n ^ (k + 1) * (j.choose k * (j - k)) := by rw [hmul_j]
        _ = (n ^ k * j.choose k) * (n * (j - k)) := by rw [Nat.pow_succ]; ring
    have hRHS : j ^ (k + 1) * n.choose (k + 1) * (k + 1) = (j ^ k * n.choose k) * (j * (n - k)) := by
      calc j ^ (k + 1) * n.choose (k + 1) * (k + 1)
          = j ^ (k + 1) * (n.choose (k + 1) * (k + 1)) := by ring
        _ = j ^ (k + 1) * (n.choose k * (n - k)) := by rw [hmul_n]
        _ = (j ^ k * n.choose k) * (j * (n - k)) := by rw [Nat.pow_succ]; ring
    rw [hLHS, hRHS]
    calc (n ^ k * j.choose k) * (n * (j - k))
        < (j ^ k * n.choose k) * (n * (j - k)) := by
          apply Nat.mul_lt_mul_of_pos_right ih'
          exact Nat.mul_pos (by omega) (by omega)
      _ ≤ (j ^ k * n.choose k) * (j * (n - k)) := by
          apply Nat.mul_le_mul_left
          zify [show k ≤ j by omega, show k ≤ n by omega]
          nlinarith

/-- Legendre-Kummer bound: for any prime `p` and `0 ≤ i ≤ n` with `1 ≤ n`,
`p ^ (n.choose i).factorization p ≤ n`. -/
lemma pow_factorization_choose_le {p n i : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hin : i ≤ n) :
    p ^ (n.choose i).factorization p ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog : (n.choose i).factorization p ≤ Nat.log p n := by
    rw [Nat.factorization_def _ hp]
    have hpos_c : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
    have hfac := Nat.choose_mul_factorial_mul_factorial hin
    have hvn := padicValNat_factorial (p := p) (b := Nat.log p n + 1) (n := n) (Nat.lt_succ_self _)
    have hvi := padicValNat_factorial (p := p) (b := Nat.log p n + 1) (n := i)
      (Nat.lt_succ_of_le (Nat.log_mono_right hin))
    have hvni := padicValNat_factorial (p := p) (b := Nat.log p n + 1) (n := n - i)
      (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le n i)))
    have hadd : padicValNat p (n !) =
        padicValNat p (n.choose i) + padicValNat p (i !) + padicValNat p ((n - i) !) := by
      rw [← hfac, padicValNat.mul (Nat.mul_ne_zero hpos_c (Nat.factorial_ne_zero i)) (Nat.factorial_ne_zero _),
          padicValNat.mul hpos_c (Nat.factorial_ne_zero i)]
    have hterm : ∀ k ∈ Finset.Ico 1 (Nat.log p n + 1),
        n / p ^ k ≤ i / p ^ k + (n - i) / p ^ k + 1 := by
      intro k _
      have hpk : 0 < p ^ k := pow_pos hp.pos k
      have h1 : i = p ^ k * (i / p ^ k) + i % p ^ k := (Nat.div_add_mod i (p ^ k)).symm
      have h2 : n - i = p ^ k * ((n - i) / p ^ k) + (n - i) % p ^ k := (Nat.div_add_mod (n - i) (p ^ k)).symm
      have hr1 : i % p ^ k < p ^ k := Nat.mod_lt i hpk
      have hr2 : (n - i) % p ^ k < p ^ k := Nat.mod_lt (n - i) hpk
      have hsum_lt : n < p ^ k * (i / p ^ k + (n - i) / p ^ k + 2) := by
        have : n = i + (n - i) := (Nat.add_sub_of_le hin).symm
        nlinarith
      have hdiv_lt : n / p ^ k < i / p ^ k + (n - i) / p ^ k + 2 :=
        (Nat.div_lt_iff_lt_mul hpk).mpr (by linarith)
      omega
    have hsum_le :
        ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k ≤
        (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), i / p ^ k) +
        (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), (n - i) / p ^ k) +
        Nat.log p n := by
      calc ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k
          ≤ ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), (i / p ^ k + (n - i) / p ^ k + 1) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), i / p ^ k) +
            (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), (n - i) / p ^ k) +
            ∑ _k ∈ Finset.Ico 1 (Nat.log p n + 1), 1 := by
            simp only [Finset.sum_add_distrib]
        _ = (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), i / p ^ k) +
            (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), (n - i) / p ^ k) +
            Nat.log p n := by
            simp [Nat.card_Ico]
    rw [hvn, hvi, hvni] at hadd
    omega
  calc p ^ (n.choose i).factorization p ≤ p ^ Nat.log p n :=
        Nat.pow_le_pow_right hp.pos hlog
    _ ≤ n := Nat.pow_log_le_self p (by omega)

/-- Product of `p ^ g.factorization p` over `g.primeFactors` equals `g`. -/
lemma eq_prod_primeFactors_pow {g : ℕ} (hg : g ≠ 0) :
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
  have h1 : (g.factorization.prod (· ^ ·)).factorization = g.factorization := by
    apply Nat.factorization_prod_pow_eq_self
    intro p hp
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  have hne : g.factorization.prod (· ^ ·) ≠ 0 := by
    rw [Finsupp.prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    rw [Nat.support_factorization] at hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have heq : g.factorization.prod (· ^ ·) = g :=
    Nat.eq_of_factorization_eq hne hg (fun p => congrFun (congrArg DFunLike.coe h1) p)
  rw [Finsupp.prod, Nat.support_factorization] at heq
  exact heq.symm

/-- **Theorem 2 (Sharp Prime-Counting Obstruction)**:
Every counterexample `(n, i, j)` with `2 ≤ i < j ≤ n / 2` satisfies
`n ^ (i - Nat.primeCounting (i - 1)) < j ^ i`. -/
theorem erdos_699_prime_counting_bound {n i j : ℕ}
    (hi : 2 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n ^ (i - Nat.primeCounting (i - 1)) < j ^ i := by
  set g := Nat.gcd (n.choose i) (n.choose j)
  have hjn_lt : j < n := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))
  have hsub : g.primeFactors ⊆ (Finset.range i).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp.1⟩
    by_contra hge
    exact hno p hp.1 (by omega) hp.2.1
  have hg_le : g ≤ n ^ Nat.primeCounting (i - 1) := by
    rw [eq_prod_primeFactors_pow hg_pos.ne']
    have h1 : ∏ p ∈ g.primeFactors, p ^ g.factorization p ≤ ∏ _p ∈ g.primeFactors, n := by
      apply Finset.prod_le_prod
      · intro _ _; exact Nat.zero_le _
      · intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hfac_le : g.factorization p ≤ (n.choose i).factorization p := by
          exact (Nat.factorization_le_iff_dvd hg_pos.ne' (Nat.choose_pos (by omega)).ne').mpr
            (Nat.gcd_dvd_left _ _) p
        calc p ^ g.factorization p ≤ p ^ (n.choose i).factorization p :=
              Nat.pow_le_pow_right hp_prime.pos hfac_le
          _ ≤ n := pow_factorization_choose_le hp_prime (by omega) (by omega)
    have hcard : ((Finset.range i).filter Nat.Prime).card = Nat.primeCounting (i - 1) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
          show i - 1 + 1 = i by omega]
    have h2 : ∏ _p ∈ g.primeFactors, n ≤ n ^ Nat.primeCounting (i - 1) := by
      rw [Finset.prod_const, ← hcard]
      exact Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
    exact le_trans h1 h2
  have hstrict : n ^ i * j.choose i < j ^ i * n.choose i :=
    pow_mul_choose_lt hi hij hjn_lt
  have hgcd_le : n.choose i ≤ j.choose i * g :=
    choose_le_choose_mul_gcd (le_of_lt hij) (le_of_lt hjn_lt)
  have hcomb : n ^ i * j.choose i < j ^ i * (j.choose i * n ^ Nat.primeCounting (i - 1)) := by
    calc n ^ i * j.choose i < j ^ i * n.choose i := hstrict
      _ ≤ j ^ i * (j.choose i * g) := Nat.mul_le_mul_left _ hgcd_le
      _ ≤ j ^ i * (j.choose i * n ^ Nat.primeCounting (i - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg_le)
  have hcancel : n ^ i < j ^ i * n ^ Nat.primeCounting (i - 1) := by
    have hcomb' : n ^ i * j.choose i < (j ^ i * n ^ Nat.primeCounting (i - 1)) * j.choose i := by
      linarith
    exact Nat.lt_of_mul_lt_mul_right hcomb'
  have hpi_le : Nat.primeCounting (i - 1) ≤ i := by
    rw [Nat.primeCounting, Nat.primeCounting', show i - 1 + 1 = i by omega]
    exact Nat.count_le Nat.Prime
  have hpow_split : n ^ i = n ^ (i - Nat.primeCounting (i - 1)) * n ^ Nat.primeCounting (i - 1) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hpi_le]
  rw [hpow_split] at hcancel
  exact Nat.lt_of_mul_lt_mul_right hcancel

/-- Elementary upper bound `2 * π(k) ≤ k + 1` for all `k : ℕ`. -/
lemma two_mul_primeCounting_le (k : ℕ) : 2 * Nat.primeCounting k ≤ k + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hstep : Nat.primeCounting (m + 4) ≤ Nat.primeCounting (m + 2) + 1 := by
        simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        rw [show m + 4 + 1 = (m + 4) + 1 by rfl, Finset.range_add_one,
            show m + 4 = (m + 3) + 1 by rfl, Finset.range_add_one,
            Finset.filter_insert, Finset.filter_insert]
        by_cases h1p : (m + 4).Prime <;> by_cases h2p : (m + 3).Prime
        · exfalso
          have hodd1 := h1p.odd_of_ne_two (by omega)
          have hodd2 := h2p.odd_of_ne_two (by omega)
          obtain ⟨a, ha⟩ := hodd1
          obtain ⟨b, hb⟩ := hodd2
          omega
        · simp [h1p, h2p]
        · simp [h1p, h2p]
        · simp [h1p, h2p]
      have ihm := ih (m + 2) (by omega)
      omega

/-- **Corollary 2a (Strictly improving Palomar `n > j^2` to `n ≥ j^2`)**:
Erdős Problem 699 holds unconditionally whenever `j ^ 2 ≤ n`. -/
theorem erdos_699_of_j_sq_le_n (n i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hsq : j ^ 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hi2 : i ≤ 2
  · exact erdos_699_i_le_2 n i j hi hi2 hij hjn
  · by_contra hno
    push Not at hno
    have hbound := erdos_699_prime_counting_bound (by omega) hij hjn hno
    have hpi : 2 * Nat.primeCounting (i - 1) ≤ i := by
      have := two_mul_primeCounting_le (i - 1)
      omega
    have hpow : (j ^ 2) ^ i ≤ n ^ i := Nat.pow_le_pow_left hsq i
    have h2 : n ^ i ≤ n ^ (2 * (i - Nat.primeCounting (i - 1))) := by
      apply Nat.pow_le_pow_right (by omega)
      omega
    have hlt2 : n ^ (2 * (i - Nat.primeCounting (i - 1))) < (j ^ i) ^ 2 := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_lt_pow_left hbound (by omega)
    have hjeq : (j ^ i) ^ 2 = (j ^ 2) ^ i := by ring
    omega

/-- **Corollary 2b (`i = 3`, `n ≥ j^{3/2}`)**:
For `i = 3`, Erdős Problem 699 holds whenever `j ^ 3 ≤ n ^ 2`. -/
theorem erdos_699_i3_of_j_cube_le_n_sq (n j : ℕ)
    (hij : 3 < j) (hjn : j ≤ n / 2) (hbd : j ^ 3 ≤ n ^ 2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hno
  push Not at hno
  have hbound := erdos_699_prime_counting_bound (by omega : 2 ≤ 3) hij hjn hno
  have hpi : Nat.primeCounting 2 = 1 := by decide
  rw [show 3 - 1 = 2 by rfl, hpi] at hbound
  norm_num at hbound
  omega

/-- **Corollary 2c (`i = 5`, `n ≥ j^{5/3}`)**:
For `i = 5`, Erdős Problem 699 holds whenever `j ^ 5 ≤ n ^ 3`. -/
theorem erdos_699_i5_of_j_pow5_le_n_cube (n j : ℕ)
    (hij : 5 < j) (hjn : j ≤ n / 2) (hbd : j ^ 5 ≤ n ^ 3) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.gcd (n.choose 5) (n.choose j) := by
  by_contra hno
  push Not at hno
  have hbound := erdos_699_prime_counting_bound (by omega : 2 ≤ 5) hij hjn hno
  have hpi : Nat.primeCounting 4 = 2 := by decide
  rw [show 5 - 1 = 4 by rfl, hpi] at hbound
  norm_num at hbound
  omega

/-- **Corollary 2d (`i = 7`, `n ≥ j^{7/4}`)**:
For `i = 7`, Erdős Problem 699 holds whenever `j ^ 7 ≤ n ^ 4`. -/
theorem erdos_699_i7_of_j_pow7_le_n_pow4 (n j : ℕ)
    (hij : 7 < j) (hjn : j ≤ n / 2) (hbd : j ^ 7 ≤ n ^ 4) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hno
  push Not at hno
  have hbound := erdos_699_prime_counting_bound (by omega : 2 ≤ 7) hij hjn hno
  have hpi : Nat.primeCounting 6 = 3 := by decide
  rw [show 7 - 1 = 6 by rfl, hpi] at hbound
  norm_num at hbound
  omega

/-! ### Section 3: Prime-in-Interval / Prime-Gap Regime -/

/-- **Theorem 3 (Prime-in-Interval Closure)**:
If there is a prime `p` with `n - i < p ≤ n` and `j < p`, then `p ≥ i` and
`p ∣ gcd (n.choose i) (n.choose j)`. -/
theorem erdos_699_prime_in_interval {n i j p : ℕ}
    (_hi : 1 ≤ i) (hij : i < j) (_hjn : j ≤ n / 2)
    (hp : p.Prime) (hp_lo : n - i < p) (hp_hi : p ≤ n) (hjp : j < p) :
    p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hip : i ≤ p := by omega
  have hp_dvd_ni : p ∣ n.choose i := by
    have hfac : n.choose i * i ! * (n - i) ! = n ! := by
      have := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
      linarith
    have hp_n : p ∣ n ! := hp.dvd_factorial.mpr hp_hi
    rw [← hfac] at hp_n
    have hp_not_i : ¬ p ∣ i ! := fun h => by
      have := hp.dvd_factorial.mp h; omega
    have hp_not_ni : ¬ p ∣ (n - i) ! := fun h => by
      have := hp.dvd_factorial.mp h; omega
    rcases hp.dvd_mul.mp hp_n with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hp_not_i
    · exact absurd h2 hp_not_ni
  have hp_dvd_nj : p ∣ n.choose j := by
    have hmul := choose_mul_choose_eq (le_of_lt hij) (by omega : j ≤ n)
    have hdvd : p ∣ n.choose j * j.choose i := by
      rw [← hmul]; exact dvd_mul_of_dvd_left hp_dvd_ni _
    have hp_not_ji : ¬ p ∣ j.choose i := by
      intro h
      have hji_dvd : j.choose i ∣ j ! := by
        have := Nat.choose_mul_factorial_mul_factorial (le_of_lt hij)
        exact ⟨i ! * (j - i) !, by linarith⟩
      have := hp.dvd_factorial.mp (dvd_trans h hji_dvd)
      omega
    exact (hp.dvd_mul.mp hdvd).resolve_right hp_not_ji
  exact ⟨hp, hip, Nat.dvd_gcd hp_dvd_ni hp_dvd_nj⟩

/-! ### Section 4: Elementary Legendre-Kummer Prime-Power Divisibility Obstructions -/

/-- If `p` is prime, `j ≤ n`, and `n / p^e > j / p^e + (n - j) / p^e`, then `p ∣ n.choose j`. -/
lemma prime_dvd_choose_of_div_gt {p n j e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hjn : j ≤ n)
    (hgt : j / p ^ e + (n - j) / p ^ e < n / p ^ e) : p ∣ n.choose j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos_c : n.choose j ≠ 0 := (Nat.choose_pos hjn).ne'
  rw [hp.dvd_iff_one_le_factorization hpos_c, Nat.factorization_def _ hp]
  have hfac := Nat.choose_mul_factorial_mul_factorial hjn
  have hpe_le : p ^ e ≤ n := by
    by_contra hlt
    have hzero : n / p ^ e = 0 := Nat.div_eq_of_lt (by omega)
    rw [hzero] at hgt
    exact Nat.not_lt_zero _ hgt
  have he_lt : e < Nat.log p n + 1 := by
    have : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpe_le
    omega
  have hvn := padicValNat_factorial (p := p) (b := Nat.log p n + 1) (n := n) (Nat.lt_succ_self _)
  have hvj := padicValNat_factorial (p := p) (b := Nat.log p n + 1) (n := j)
    (Nat.lt_succ_of_le (Nat.log_mono_right hjn))
  have hvnj := padicValNat_factorial (p := p) (b := Nat.log p n + 1) (n := n - j)
    (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le n j)))
  have hadd : padicValNat p (n !) =
      padicValNat p (n.choose j) + padicValNat p (j !) + padicValNat p ((n - j) !) := by
    rw [← hfac, padicValNat.mul (Nat.mul_ne_zero hpos_c (Nat.factorial_ne_zero j)) (Nat.factorial_ne_zero _),
        padicValNat.mul hpos_c (Nat.factorial_ne_zero j)]
  have hterm : ∀ k ∈ Finset.Ico 1 (Nat.log p n + 1), j / p ^ k + (n - j) / p ^ k ≤ n / p ^ k := by
    intro k _
    have hpk : 0 < p ^ k := pow_pos hp.pos k
    have h1 : (j / p ^ k + (n - j) / p ^ k) * p ^ k ≤ n := by
      have hj1 := Nat.div_mul_le_self j (p ^ k)
      have hj2 := Nat.div_mul_le_self (n - j) (p ^ k)
      linarith [Nat.add_sub_of_le hjn]
    exact (Nat.le_div_iff_mul_le hpk).mpr h1
  have hsum_lt :
      (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), j / p ^ k) +
      (∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), (n - j) / p ^ k) <
      ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum hterm ⟨e, Finset.mem_Ico.mpr ⟨he, he_lt⟩, hgt⟩
  rw [hvn, hvj, hvnj] at hadd
  omega

/-- **Lemma 4a**: If `p` is prime, `p ^ e ∣ n`, `j ≤ n`, and `¬ p ∣ n.choose j`, then `p ^ e ∣ j`. -/
lemma pow_dvd_j_of_pow_dvd_n_of_not_dvd_choose {p n j e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hdvd : p ^ e ∣ n) (hjn : j ≤ n)
    (hnot : ¬ p ∣ n.choose j) : p ^ e ∣ j := by
  by_contra hnd
  apply hnot
  apply prime_dvd_choose_of_div_gt hp he hjn
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  obtain ⟨q, hq⟩ := hdvd
  have hr_pos : 0 < j % p ^ e := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : j % p ^ e < p ^ e := Nat.mod_lt j hpe_pos
  have hj_eq : j = p ^ e * (j / p ^ e) + j % p ^ e := (Nat.div_add_mod j (p ^ e)).symm
  have hq_gt : j / p ^ e < q := by
    by_contra hge
    have : p ^ e * q ≤ p ^ e * (j / p ^ e) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsub : n - j = p ^ e * (q - j / p ^ e - 1) + (p ^ e - j % p ^ e) := by
    have h1 : p ^ e * (q - j / p ^ e - 1) + p ^ e = p ^ e * (q - j / p ^ e) := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h2 : p ^ e * (q - j / p ^ e) + p ^ e * (j / p ^ e) = p ^ e * q := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hq_gt)]
    omega
  have hdiv_n : n / p ^ e = q := by rw [hq, Nat.mul_div_cancel_left _ hpe_pos]
  have hdiv_nj : (n - j) / p ^ e = q - j / p ^ e - 1 := by
    rw [hsub, Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt (by omega : p ^ e - j % p ^ e < p ^ e), add_zero]
  omega

/-- **Lemma 4b**: If `p` is prime, `p ^ e ∣ (n - 1)`, `1 ≤ j ≤ n`, and `¬ p ∣ n.choose j`,
then `p ^ e ∣ j * (j - 1)`. -/
lemma pow_dvd_j_mul_sub_one_of_pow_dvd_n_sub_one {p n j e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hn1 : 1 ≤ n) (hdvd : p ^ e ∣ n - 1) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hnot : ¬ p ∣ n.choose j) : p ^ e ∣ j * (j - 1) := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_ge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hmod : j % p ^ e = 0 ∨ j % p ^ e = 1 := by
    by_contra hne
    have h0 : j % p ^ e ≠ 0 := fun h => hne (Or.inl h)
    have h1 : j % p ^ e ≠ 1 := fun h => hne (Or.inr h)
    apply hnot
    apply prime_dvd_choose_of_div_gt hp he hjn
    obtain ⟨q, hq⟩ := hdvd
    have hn_eq : n = p ^ e * q + 1 := by omega
    have hr_lt : j % p ^ e < p ^ e := Nat.mod_lt j hpe_pos
    have hr_ge2 : 2 ≤ j % p ^ e := by
      rcases Nat.lt_or_ge (j % p ^ e) 2 with hlt | hge
      · interval_cases (j % p ^ e) <;> contradiction
      · exact hge
    have hj_eq : j = p ^ e * (j / p ^ e) + j % p ^ e := (Nat.div_add_mod j (p ^ e)).symm
    have hq_gt : j / p ^ e < q := by
      by_contra hge
      have : p ^ e * q ≤ p ^ e * (j / p ^ e) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsub : n - j = p ^ e * (q - j / p ^ e - 1) + (p ^ e + 1 - j % p ^ e) := by
      have ha1 : p ^ e * (q - j / p ^ e - 1) + p ^ e = p ^ e * (q - j / p ^ e) := by
        rw [← Nat.mul_succ]; congr 1; omega
      have ha2 : p ^ e * (q - j / p ^ e) + p ^ e * (j / p ^ e) = p ^ e * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hq_gt)]
      omega
    have hdiv_n : n / p ^ e = q := by
      rw [hn_eq, Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt (by omega : 1 < p ^ e), add_zero]
    have hdiv_nj : (n - j) / p ^ e = q - j / p ^ e - 1 := by
      rw [hsub, Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt (by omega : p ^ e + 1 - j % p ^ e < p ^ e), add_zero]
    omega
  rcases hmod with h0 | h1
  · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
  · have hdiv1 : p ^ e ∣ j - 1 := by
      have hj_eq : j = p ^ e * (j / p ^ e) + 1 := by
        have := (Nat.div_add_mod j (p ^ e)).symm; omega
      exact ⟨j / p ^ e, by omega⟩
    exact dvd_mul_of_dvd_right hdiv1 _

/-- **Lemma 4c**: If `p` is prime, `2 < p ^ e`, `p ^ e ∣ (n - 2)`, `2 ≤ j ≤ n`, and `¬ p ∣ n.choose j`,
then `p ^ e ∣ j * (j - 1) * (j - 2)`. -/
lemma pow_dvd_j_mul_sub_one_sub_two_of_pow_dvd_n_sub_two {p n j e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hpe3 : 3 ≤ p ^ e) (hn2 : 2 ≤ n) (hdvd : p ^ e ∣ n - 2)
    (hj2 : 2 ≤ j) (hjn : j ≤ n) (hnot : ¬ p ∣ n.choose j) :
    p ^ e ∣ j * (j - 1) * (j - 2) := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hmod : j % p ^ e = 0 ∨ j % p ^ e = 1 ∨ j % p ^ e = 2 := by
    by_contra hne
    have h0 : j % p ^ e ≠ 0 := fun h => hne (Or.inl h)
    have h1 : j % p ^ e ≠ 1 := fun h => hne (Or.inr (Or.inl h))
    have h2 : j % p ^ e ≠ 2 := fun h => hne (Or.inr (Or.inr h))
    apply hnot
    apply prime_dvd_choose_of_div_gt hp he hjn
    obtain ⟨q, hq⟩ := hdvd
    have hn_eq : n = p ^ e * q + 2 := by omega
    have hr_lt : j % p ^ e < p ^ e := Nat.mod_lt j hpe_pos
    have hr_ge3 : 3 ≤ j % p ^ e := by
      rcases Nat.lt_or_ge (j % p ^ e) 3 with hlt | hge
      · interval_cases (j % p ^ e) <;> contradiction
      · exact hge
    have hj_eq : j = p ^ e * (j / p ^ e) + j % p ^ e := (Nat.div_add_mod j (p ^ e)).symm
    have hq_gt : j / p ^ e < q := by
      by_contra hge
      have : p ^ e * q ≤ p ^ e * (j / p ^ e) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsub : n - j = p ^ e * (q - j / p ^ e - 1) + (p ^ e + 2 - j % p ^ e) := by
      have ha1 : p ^ e * (q - j / p ^ e - 1) + p ^ e = p ^ e * (q - j / p ^ e) := by
        rw [← Nat.mul_succ]; congr 1; omega
      have ha2 : p ^ e * (q - j / p ^ e) + p ^ e * (j / p ^ e) = p ^ e * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hq_gt)]
      omega
    have hdiv_n : n / p ^ e = q := by
      rw [hn_eq, Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt (by omega : 2 < p ^ e), add_zero]
    have hdiv_nj : (n - j) / p ^ e = q - j / p ^ e - 1 := by
      rw [hsub, Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt (by omega : p ^ e + 2 - j % p ^ e < p ^ e), add_zero]
    omega
  rcases hmod with h0 | h1 | h2
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
  · have hdiv1 : p ^ e ∣ j - 1 := by
      have hj_eq : j = p ^ e * (j / p ^ e) + 1 := by
        have := (Nat.div_add_mod j (p ^ e)).symm; omega
      exact ⟨j / p ^ e, by omega⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv1 _) _
  · have hdiv2 : p ^ e ∣ j - 2 := by
      have hj_eq : j = p ^ e * (j / p ^ e) + 2 := by
        have := (Nat.div_add_mod j (p ^ e)).symm; omega
      exact ⟨j / p ^ e, by omega⟩
    exact dvd_mul_of_dvd_right hdiv2 _

/-! ### Section 5: Unconditional `i = 3` Odd-`n` Closure and 2-adic Obstruction -/

/-- Helper: for `n ≥ 3`, `6 * n.choose 3 = n * (n - 1) * (n - 2)`. -/
lemma six_mul_choose_three {n : ℕ} (hn : 3 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ m + 3 by omega)
  have hfac : (m + 3) ! = (m + 3) * (m + 2) * (m + 1) * m ! := by
    simp only [Nat.factorial_succ]; ring
  rw [hfac, show (3 : ℕ) ! = 6 by decide, show m + 3 - 3 = m by omega] at h1
  have hpos : 0 < m ! := Nat.factorial_pos m
  have h2 : (6 * (m + 3).choose 3) * m ! = ((m + 3) * (m + 2) * (m + 1)) * m ! := by linarith
  have h3 := Nat.eq_of_mul_eq_mul_right hpos h2
  simpa [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using h3

/-- Helper: if `p ≥ 5` is prime and `p ∣ n * (n - 1) * (n - 2)`, then `p ∣ n.choose 3`. -/
lemma prime_ge5_dvd_choose_three {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 3 ≤ n)
    (hdvd : p ∣ n * (n - 1) * (n - 2)) : p ∣ n.choose 3 := by
  rw [← six_mul_choose_three hn] at hdvd
  have hcop : Nat.Coprime p 6 := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have h6 : p ∣ 2 * 3 := h
    rcases hp.dvd_mul.mp h6 with h2 | h3
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Helper: if `9 ∣ n * (n - 1) * (n - 2)`, then `3 ∣ n.choose 3`. -/
lemma three_dvd_choose_three_of_nine_dvd {n : ℕ} (hn : 3 ≤ n)
    (hdvd : 9 ∣ n * (n - 1) * (n - 2)) : 3 ∣ n.choose 3 := by
  rw [← six_mul_choose_three hn] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have h2 : 2 * n.choose 3 = 3 * k := by omega
  have h3 : 3 ∣ 2 * n.choose 3 := ⟨k, h2⟩
  exact (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left h3

/-- Strip the factor `2^{v_2(x)}` and an exact single power of `3` (if `3 ∣ x` and `9 ∤ x`). -/
def strip23 (x : ℕ) : ℕ :=
  if (x / 2 ^ x.factorization 2) % 3 = 0 ∧ (x / 2 ^ x.factorization 2) % 9 ≠ 0 then
    (x / 2 ^ x.factorization 2) / 3
  else
    x / 2 ^ x.factorization 2

lemma strip23_dvd (x : ℕ) : strip23 x ∣ x := by
  unfold strip23
  have hu : x / 2 ^ x.factorization 2 ∣ x := Nat.div_dvd_of_dvd (Nat.ordProj_dvd x 2)
  split_ifs with h
  · exact dvd_trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h.1)) hu
  · exact hu

lemma strip23_prime_pow_dvd {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime)
    (hdiv : p ∣ strip23 x) :
    (5 ≤ p ∧ p ^ (strip23 x).factorization p ∣ x) ∨
    (p = 3 ∧ 2 ≤ (strip23 x).factorization 3 ∧ 3 ^ (strip23 x).factorization 3 ∣ x) := by
  set u := x / 2 ^ x.factorization 2
  have hu_ne : u ≠ 0 := by
    have hle : 2 ^ x.factorization 2 ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.ordProj_dvd x 2)
    exact (Nat.div_pos hle (pow_pos (by decide) _)).ne'
  have hu_odd : ¬ 2 ∣ u := by
    intro h2
    have hmul : 2 ^ (x.factorization 2 + 1) ∣ x := by
      have h1 : 2 ^ x.factorization 2 * u = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)
      obtain ⟨k, hk⟩ := h2
      refine ⟨k, ?_⟩
      calc x = 2 ^ x.factorization 2 * u := h1.symm
        _ = 2 ^ x.factorization 2 * (2 * k) := by rw [hk]
        _ = 2 ^ (x.factorization 2 + 1) * k := by rw [Nat.pow_succ]; ring
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp hmul
    omega
  have hp_ne2 : p ≠ 2 := by
    intro hp2; subst hp2
    apply hu_odd
    unfold strip23 at hdiv
    change 2 ∣ (if u % 3 = 0 ∧ u % 9 ≠ 0 then u / 3 else u) at hdiv
    split_ifs at hdiv with h
    · exact dvd_trans hdiv (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h.1))
    · exact hdiv
  by_cases hp3 : p = 3
  · subst hp3
    right
    refine ⟨rfl, ?_, dvd_trans (Nat.ordProj_dvd _ 3) (strip23_dvd x)⟩
    unfold strip23 at hdiv ⊢
    change 3 ∣ (if u % 3 = 0 ∧ u % 9 ≠ 0 then u / 3 else u) at hdiv
    change 2 ≤ (if u % 3 = 0 ∧ u % 9 ≠ 0 then u / 3 else u).factorization 3
    split_ifs at hdiv ⊢ with h
    · exfalso
      have h3u : 3 ∣ u := Nat.dvd_of_mod_eq_zero h.1
      have h9u : 9 ∣ u := by
        obtain ⟨k, hk⟩ := hdiv
        have : u = 3 * (u / 3) := (Nat.mul_div_cancel' h3u).symm
        exact ⟨k, by linarith⟩
      exact h.2 (Nat.mod_eq_zero_of_dvd h9u)
    · have h3u : 3 ∣ u := hdiv
      have h9u : 9 ∣ u := by
        by_contra h9
        exact h ⟨Nat.mod_eq_zero_of_dvd h3u, fun hm => h9 (Nat.dvd_of_mod_eq_zero hm)⟩
      have h32 : 3 ^ 2 ∣ u := by simpa using h9u
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hu_ne).mp h32
  · left
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      omega
    exact ⟨hp5, dvd_trans (Nat.ordProj_dvd _ p) (strip23_dvd x)⟩

/-- For a counterexample `(n, 3, j)` to Erdős #699, `strip23 n ∣ j`. -/
lemma strip23_n_dvd_j {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    strip23 n ∣ j := by
  have hn_ne : n ≠ 0 := by omega
  have hs_ne : strip23 n ≠ 0 := by
    have hd := strip23_dvd n
    intro h0; rw [h0, zero_dvd_iff] at hd; exact hn_ne hd
  rw [← Nat.factorization_le_iff_dvd hs_ne (by omega)]
  intro p
  by_cases hdiv : p ∣ strip23 n
  · by_cases hp : p.Prime
    · have hnot_c : ¬ p ∣ n.choose j := by
        rcases strip23_prime_pow_dvd hn_ne hp hdiv with ⟨hp5, _⟩ | ⟨rfl, he2, hpe⟩
        · have hp_c3 : p ∣ n.choose 3 :=
            prime_ge5_dvd_choose_three hp hp5 (by omega)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hdiv (strip23_dvd n)) _) _)
          exact fun hjc => hno p hp (by omega) (Nat.dvd_gcd hp_c3 hjc)
        · have h9n : 9 ∣ n := dvd_trans (Nat.pow_dvd_pow 3 he2) hpe
          have h3_c3 : 3 ∣ n.choose 3 :=
            three_dvd_choose_three_of_nine_dvd (by omega)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9n _) _)
          exact fun hjc => hno 3 Nat.prime_three le_rfl (Nat.dvd_gcd h3_c3 hjc)
      have he_pos : 1 ≤ (strip23 n).factorization p :=
        (hp.dvd_iff_one_le_factorization hs_ne).mp hdiv
      have hpe_n : p ^ (strip23 n).factorization p ∣ n :=
        dvd_trans (Nat.ordProj_dvd _ p) (strip23_dvd n)
      have hpe_j : p ^ (strip23 n).factorization p ∣ j :=
        pow_dvd_j_of_pow_dvd_n_of_not_dvd_choose hp he_pos hpe_n (by omega) hnot_c
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe_j
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

/-- For a counterexample `(n, 3, j)` to Erdős #699, `strip23 (n - 1) ∣ j * (j - 1)`. -/
lemma strip23_n_sub_one_dvd {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    strip23 (n - 1) ∣ j * (j - 1) := by
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hs_ne : strip23 (n - 1) ≠ 0 := by
    have hd := strip23_dvd (n - 1)
    intro h0; rw [h0, zero_dvd_iff] at hd; exact hn1_ne hd
  rw [← Nat.factorization_le_iff_dvd hs_ne (Nat.mul_ne_zero (by omega) (by omega))]
  intro p
  by_cases hdiv : p ∣ strip23 (n - 1)
  · by_cases hp : p.Prime
    · have hnot_c : ¬ p ∣ n.choose j := by
        rcases strip23_prime_pow_dvd hn1_ne hp hdiv with ⟨hp5, _⟩ | ⟨rfl, he2, hpe⟩
        · have hp_c3 : p ∣ n.choose 3 :=
            prime_ge5_dvd_choose_three hp hp5 (by omega)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hdiv (strip23_dvd (n - 1))) _) _)
          exact fun hjc => hno p hp (by omega) (Nat.dvd_gcd hp_c3 hjc)
        · have h9 : 9 ∣ n - 1 := dvd_trans (Nat.pow_dvd_pow 3 he2) hpe
          have h3_c3 : 3 ∣ n.choose 3 :=
            three_dvd_choose_three_of_nine_dvd (by omega)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h9 _) _)
          exact fun hjc => hno 3 Nat.prime_three le_rfl (Nat.dvd_gcd h3_c3 hjc)
      have he_pos : 1 ≤ (strip23 (n - 1)).factorization p :=
        (hp.dvd_iff_one_le_factorization hs_ne).mp hdiv
      have hpe_n1 : p ^ (strip23 (n - 1)).factorization p ∣ n - 1 :=
        dvd_trans (Nat.ordProj_dvd _ p) (strip23_dvd (n - 1))
      have hpe_j : p ^ (strip23 (n - 1)).factorization p ∣ j * (j - 1) :=
        pow_dvd_j_mul_sub_one_of_pow_dvd_n_sub_one hp he_pos (by omega) hpe_n1 (by omega) (by omega) hnot_c
      exact (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) (by omega))).mp hpe_j
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

/-- For a counterexample `(n, 3, j)` to Erdős #699, `strip23 (n - 2) ∣ j * (j - 1) * (j - 2)`. -/
lemma strip23_n_sub_two_dvd {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    strip23 (n - 2) ∣ j * (j - 1) * (j - 2) := by
  have hn2_ne : n - 2 ≠ 0 := by omega
  have hs_ne : strip23 (n - 2) ≠ 0 := by
    have hd := strip23_dvd (n - 2)
    intro h0; rw [h0, zero_dvd_iff] at hd; exact hn2_ne hd
  have hprod_ne : j * (j - 1) * (j - 2) ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
  rw [← Nat.factorization_le_iff_dvd hs_ne hprod_ne]
  intro p
  by_cases hdiv : p ∣ strip23 (n - 2)
  · by_cases hp : p.Prime
    · have hnot_c : ¬ p ∣ n.choose j := by
        rcases strip23_prime_pow_dvd hn2_ne hp hdiv with ⟨hp5, _⟩ | ⟨rfl, he2, hpe⟩
        · have hp_c3 : p ∣ n.choose 3 :=
            prime_ge5_dvd_choose_three hp hp5 (by omega)
              (dvd_mul_of_dvd_right (dvd_trans hdiv (strip23_dvd (n - 2))) _)
          exact fun hjc => hno p hp (by omega) (Nat.dvd_gcd hp_c3 hjc)
        · have h9 : 9 ∣ n - 2 := dvd_trans (Nat.pow_dvd_pow 3 he2) hpe
          have h3_c3 : 3 ∣ n.choose 3 :=
            three_dvd_choose_three_of_nine_dvd (by omega)
              (dvd_mul_of_dvd_right h9 _)
          exact fun hjc => hno 3 Nat.prime_three le_rfl (Nat.dvd_gcd h3_c3 hjc)
      have he_pos : 1 ≤ (strip23 (n - 2)).factorization p :=
        (hp.dvd_iff_one_le_factorization hs_ne).mp hdiv
      have hp3 : 3 ≤ p := by
        rcases strip23_prime_pow_dvd hn2_ne hp hdiv with ⟨hp5, _⟩ | ⟨rfl, _, _⟩ <;> omega
      have hpe3 : 3 ≤ p ^ (strip23 (n - 2)).factorization p :=
        le_trans hp3 (Nat.le_self_pow (by omega) p)
      have hpe_n2 : p ^ (strip23 (n - 2)).factorization p ∣ n - 2 :=
        dvd_trans (Nat.ordProj_dvd _ p) (strip23_dvd (n - 2))
      have hpe_j : p ^ (strip23 (n - 2)).factorization p ∣ j * (j - 1) * (j - 2) :=
        pow_dvd_j_mul_sub_one_sub_two_of_pow_dvd_n_sub_two hp he_pos hpe3 (by omega) hpe_n2
          (by omega) (by omega) hnot_c
      exact (hp.pow_dvd_iff_le_factorization hprod_ne).mp hpe_j
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

/-- **Theorem 4 (Unconditional `i = 3` Closure for ALL Odd `n`)**:
For every odd `n` and every `3 < j ≤ n / 2`, there is a prime `p ≥ 3` dividing
`gcd (n.choose 3) (n.choose j)`. -/
theorem erdos_699_i3_odd (n j : ℕ) (hodd : Odd n) (hj : 3 < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hno
  push Not at hno
  have hfac2 : n.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨m, rfl⟩ := hodd; omega
  have hdj : strip23 n ∣ j := strip23_n_dvd_j hj hjn hno
  have hsn : strip23 n = if n % 3 = 0 ∧ n % 9 ≠ 0 then n / 3 else n := by
    unfold strip23; rw [hfac2]; simp
  rw [hsn] at hdj
  split_ifs at hdj with h3
  · have hj_eq : j = n / 3 := by
      obtain ⟨k, hk⟩ := hdj
      have hk_pos : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      have hk_le : k ≤ 1 := by
        by_contra hge
        have h1 : 2 * (n / 3) ≤ k * (n / 3) := Nat.mul_le_mul_right _ (by omega)
        have h2 : k * (n / 3) = n / 3 * k := Nat.mul_comm _ _
        omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk; exact hk
    have hn_eq : n = 3 * j := by omega
    have hn2_odd : ¬ 2 ∣ (n - 2) := by obtain ⟨m, rfl⟩ := hodd; omega
    have hfac2_n2 : (n - 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hn2_odd
    have h3_n2 : ¬ (n - 2) % 3 = 0 := by omega
    have hsn2 : strip23 (n - 2) = n - 2 := by
      unfold strip23; rw [hfac2_n2]; simp [h3_n2]
    have hdvd2 := strip23_n_sub_two_dvd hj hjn hno
    rw [hsn2] at hdvd2
    have hcop0 : Nat.Coprime (n - 2) j := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (n - 2) j ∣ 2 := by
        have h1 : Nat.gcd (n - 2) j ∣ 3 * j := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
        have h2 : Nat.gcd (n - 2) j ∣ 3 * j - 2 := by rw [← hn_eq]; exact Nat.gcd_dvd_left _ _
        have h3 := Nat.dvd_sub h1 h2
        simpa [show 3 * j - (3 * j - 2) = 2 by omega] using h3
      have hodd_g : ¬ 2 ∣ Nat.gcd (n - 2) j := fun h => hn2_odd (dvd_trans h (Nat.gcd_dvd_left _ _))
      have hle := Nat.le_of_dvd (by decide) hd1
      have hpos := Nat.gcd_pos_of_pos_right (n - 2) (by omega : 0 < j)
      omega
    have hcop1 : Nat.Coprime (n - 2) (j - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (n - 2) (j - 1) ∣ 1 := by
        have h1 : Nat.gcd (n - 2) (j - 1) ∣ 3 * (j - 1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
        have h2 : Nat.gcd (n - 2) (j - 1) ∣ n - 2 := Nat.gcd_dvd_left _ _
        have h3 := Nat.dvd_sub h2 h1
        simpa [show n - 2 - 3 * (j - 1) = 1 by omega] using h3
      exact Nat.eq_one_of_dvd_one hd1
    have hcop2 : Nat.Coprime (n - 2) (j - 2) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (n - 2) (j - 2) ∣ 4 := by
        have h1 : Nat.gcd (n - 2) (j - 2) ∣ 3 * (j - 2) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 3
        have h2 : Nat.gcd (n - 2) (j - 2) ∣ n - 2 := Nat.gcd_dvd_left _ _
        have h3 := Nat.dvd_sub h2 h1
        simpa [show n - 2 - 3 * (j - 2) = 4 by omega] using h3
      have hodd_g : ¬ 2 ∣ Nat.gcd (n - 2) (j - 2) := fun h => hn2_odd (dvd_trans h (Nat.gcd_dvd_left _ _))
      have hpos := Nat.gcd_pos_of_pos_right (n - 2) (by omega : 0 < j - 2)
      have hle := Nat.le_of_dvd (by decide) hd1
      interval_cases h : Nat.gcd (n - 2) (j - 2)
      · rfl
      · exact absurd (by decide) hodd_g
      · exfalso; omega
      · exact absurd (by decide) hodd_g
    have hcop_all : Nat.Coprime (n - 2) (j * (j - 1) * (j - 2)) :=
      (hcop0.mul_right hcop1).mul_right hcop2
    have h1 : n - 2 ∣ 1 := hcop_all.dvd_of_dvd_mul_right (by simpa using hdvd2)
    have := Nat.le_of_dvd (by decide) h1
    omega
  · have hle := Nat.le_of_dvd (by omega) hdj
    omega

/-- **Theorem 5 (Unconditional 2-adic Obstruction for `i = 3`)**:
Every counterexample `(n, 3, j)` with `3 < j ≤ n / 2` satisfies:
1. `2 ∣ n` (so `a := n.factorization 2 ≥ 1`), and
2. `n ≤ 9 * 2 ^ (2 * n.factorization 2 - 2) + 1`. -/
theorem erdos_699_i3_2adic_bound {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n / 2)
    (hno : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    2 ∣ n ∧ n ≤ 9 * 2 ^ (2 * n.factorization 2 - 2) + 1 := by
  have heven : 2 ∣ n := by
    by_contra hodd
    have : Odd n := Nat.odd_iff.mpr (by omega)
    obtain ⟨p, hp, hp3, hdvd⟩ := erdos_699_i3_odd n j this hj hjn
    exact hno p hp hp3 hdvd
  refine ⟨heven, ?_⟩
  set a := n.factorization 2
  have ha : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp heven
  set R0 := strip23 n
  set R1 := strip23 (n - 1)
  have hR0_dvd_n : R0 ∣ n := strip23_dvd n
  have hR0_dvd_j : R0 ∣ j := strip23_n_dvd_j hj hjn hno
  have hR1_dvd_n1 : R1 ∣ n - 1 := strip23_dvd (n - 1)
  have hR1_dvd_jj : R1 ∣ j * (j - 1) := strip23_n_sub_one_dvd hj hjn hno
  obtain ⟨M, hM⟩ := hR0_dvd_n
  obtain ⟨k, hk⟩ := hR0_dvd_j
  have hR0_pos : 0 < R0 := by
    by_contra h0
    have : R0 = 0 := by omega
    rw [this, zero_mul] at hM; omega
  have hM_le : M ≤ 3 * 2 ^ a := by
    have hM' : n = (if (n / 2 ^ a) % 3 = 0 ∧ (n / 2 ^ a) % 9 ≠ 0 then (n / 2 ^ a) / 3 else n / 2 ^ a) * M := hM
    set u := n / 2 ^ a
    have hnu : 2 ^ a * u = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
    split_ifs at hM' with h3
    · have h3u : 3 * (u / 3) = u := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3.1)
      have hu3_pos : 0 < u / 3 := by
        by_contra h0
        have : u / 3 = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at h3u; rw [← h3u, mul_zero] at hnu; omega
      have hEq : (u / 3) * M = (u / 3) * (3 * 2 ^ a) := by
        calc (u / 3) * M = n := hM'.symm
          _ = 2 ^ a * u := hnu.symm
          _ = 2 ^ a * (3 * (u / 3)) := congrArg (2 ^ a * ·) h3u.symm
          _ = (u / 3) * (3 * 2 ^ a) := by ring
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left hu3_pos hEq)
    · have hu_pos : 0 < u := by
        by_contra h0
        have : u = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnu; omega
      have hEq : u * M = u * (2 ^ a) := by linarith
      have : M = 2 ^ a := Nat.eq_of_mul_eq_mul_left hu_pos hEq
      omega
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hk_le : 2 * k ≤ M := by
    have : R0 * (2 * k) ≤ R0 * M := by
      have : 2 * j ≤ n := by omega
      linarith
    exact Nat.le_of_mul_le_mul_left this hR0_pos
  have hcop_n : Nat.Coprime R1 n := by
    have h1 : Nat.Coprime (n - 1) n := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd (n - 1) n ∣ n - (n - 1) := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      simpa [show n - (n - 1) = 1 by omega] using hd
    exact h1.coprime_dvd_left hR1_dvd_n1
  have hcop_R0 : Nat.Coprime R1 R0 := hcop_n.coprime_dvd_right ⟨M, hM⟩
  have hR1_k : R1 ∣ k * (j - 1) := by
    have : R1 ∣ R0 * (k * (j - 1)) := by
      simpa [hk, Nat.mul_assoc] using hR1_dvd_jj
    exact hcop_R0.dvd_of_dvd_mul_left this
  have hR1_kMk : R1 ∣ k * (M - k) := by
    have h1 : R1 ∣ M * (k * (j - 1)) := dvd_mul_of_dvd_right hR1_k M
    have h2 : R1 ∣ k * (k * (n - 1)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hR1_dvd_n1 k) k
    have hsum : M * (k * (j - 1)) + k * (M - k) = k * (k * (n - 1)) := by
      have hMj : M * j = k * n := by rw [hM, hk]; ring
      zify [show 1 ≤ n by omega, show 1 ≤ j by omega, show k ≤ M by omega]
      have hMjZ : (M : ℤ) * (j : ℤ) = (k : ℤ) * (n : ℤ) := by exact_mod_cast hMj
      nlinarith
    have hdiff : k * (k * (n - 1)) - M * (k * (j - 1)) = k * (M - k) := by omega
    rw [← hdiff]
    exact Nat.dvd_sub h2 h1
  have hkMk_pos : 0 < k * (M - k) := Nat.mul_pos (by omega) (by omega)
  have hR1_le : R1 ≤ k * (M - k) := Nat.le_of_dvd hkMk_pos hR1_kMk
  have h4kMk : 4 * (k * (M - k)) ≤ M ^ 2 := by
    zify [show k ≤ M by omega]
    nlinarith [sq_nonneg ((M : ℤ) - 2 * (k : ℤ))]
  have hn1_odd : ¬ 2 ∣ (n - 1) := by obtain ⟨t, ht⟩ := heven; omega
  have hfac2_n1 : (n - 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hn1_odd
  have hR1_def : R1 = if (n - 1) % 3 = 0 ∧ (n - 1) % 9 ≠ 0 then (n - 1) / 3 else (n - 1) := by
    unfold R1 strip23; rw [hfac2_n1]; simp
  by_cases h3n : 3 ∣ n
  · have hnot3 : ¬ (n - 1) % 3 = 0 := by obtain ⟨t, ht⟩ := h3n; omega
    have hR1_eq : R1 = n - 1 := by rw [hR1_def]; simp [hnot3]
    have hM2 : M ^ 2 ≤ (3 * 2 ^ a) ^ 2 := Nat.pow_le_pow_left hM_le 2
    have hpow_eq : (3 * 2 ^ a) ^ 2 = 4 * (9 * 2 ^ (2 * a - 2)) := by
      have : 2 * a = (2 * a - 2) + 2 := by omega
      calc (3 * 2 ^ a) ^ 2 = 9 * 2 ^ (2 * a) := by ring
        _ = 9 * (2 ^ (2 * a - 2) * 2 ^ 2) := by rw [← Nat.pow_add, ← this]
        _ = 4 * (9 * 2 ^ (2 * a - 2)) := by ring
    omega
  · have hM_eq : M ≤ 2 ^ a := by
      have hM' : n = (if (n / 2 ^ a) % 3 = 0 ∧ (n / 2 ^ a) % 9 ≠ 0 then (n / 2 ^ a) / 3 else n / 2 ^ a) * M := hM
      set u := n / 2 ^ a
      have hnu : 2 ^ a * u = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
      have hnot3u : ¬ u % 3 = 0 := by
        intro h; apply h3n
        exact dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
      simp [hnot3u] at hM'
      have hu_pos : 0 < u := by
        by_contra h0
        have : u = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnu; omega
      have hEq : u * M = u * 2 ^ a := by linarith
      exact le_of_eq (Nat.eq_of_mul_eq_mul_left hu_pos hEq)
    have h3R1 : n - 1 ≤ 3 * R1 := by
      rw [hR1_def]
      split_ifs with h
      · have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1); omega
      · omega
    have hM2 : M ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left hM_eq 2
    have hpow_eq : (2 ^ a) ^ 2 = 4 * 2 ^ (2 * a - 2) := by
      have : 2 * a = (2 * a - 2) + 2 := by omega
      calc (2 ^ a) ^ 2 = 2 ^ (2 * a) := by ring
        _ = 2 ^ (2 * a - 2) * 2 ^ 2 := by rw [← Nat.pow_add, ← this]
        _ = 4 * 2 ^ (2 * a - 2) := by ring
    omega

end Erdos699

#print axioms Erdos699.erdos_699_i_le_2
#print axioms Erdos699.erdos_699_prime_counting_bound
#print axioms Erdos699.erdos_699_of_j_sq_le_n
#print axioms Erdos699.erdos_699_i3_of_j_cube_le_n_sq
#print axioms Erdos699.erdos_699_i5_of_j_pow5_le_n_cube
#print axioms Erdos699.erdos_699_i7_of_j_pow7_le_n_pow4
#print axioms Erdos699.erdos_699_prime_in_interval
#print axioms Erdos699.erdos_699_i3_odd
#print axioms Erdos699.erdos_699_i3_2adic_bound
