import Mathlib

/-!
# Binary Goldbach Frontier: Exact Inclusion-Exclusion, Ramaré Hard-Cover,
  Above-Cutoff Invariance, Positive Quadratic Diagonalization, and BV Obstruction

Machine-checked in Lean 4.36.0 + Mathlib with zero `sorry` and standard axioms only.
This file formalizes the algebraic, structural, positivity-bridge, and obstruction
theorems extending `research/GOLDBACH-BINARY/2026-11-28-pointwise-band-transfer/`.
It does NOT claim an unconditional proof of Binary Goldbach (which remains OPEN).
-/

namespace GoldbachFrontier

open scoped BigOperators

/-! ## 1. Exact Inclusion-Exclusion Remainder Identity -/

/-- For all `m, K : ℕ`, the alternating binomial sum satisfies
    `∑ r ∈ Finset.Icc 1 K, (-1)^(r-1) * C(m, r) = 1_{m>0} - (-1)^K * C(m-1, K) * 1_{m>0}`. -/
theorem ie_alternating_binom_identity (m K : ℕ) :
    (∑ r ∈ Finset.Icc 1 K, ((-1 : ℤ) ^ (r - 1)) * (Nat.choose m r : ℤ)) =
      if m = 0 then 0 else 1 - ((-1 : ℤ) ^ K) * (Nat.choose (m - 1) K : ℤ) := by
  induction K with
  | zero =>
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    by_cases hm : m = 0
    · subst hm
      simp [Nat.choose_zero_succ]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpascal : (Nat.choose (n + 1) (K + 1) : ℤ) =
          (Nat.choose n K : ℤ) + (Nat.choose n (K + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ n K
      rw [hpascal]
      have hpow : (-1 : ℤ) ^ (K + 1) = -((-1 : ℤ) ^ K) := by
        rw [pow_succ]
        ring
      rw [hpow]
      ring

/-! ## 2. Exact BV Level-1/2 and Level-2/3 Exhaustion Obstruction -/

/-- Exact maximum number of primes in `(X^θ₀, X^θ₁]` that can divide an integer `≤ X`. -/
noncomputable def kMax (θ₀ : ℝ) : ℕ :=
  Nat.ceil (1 / θ₀) - 1

/-- For every broad polynomial prime pool `(X^θ₀, X^θ₁]` with `0 < θ₀ < θ₁ < 1/2`
    and any `δ > 0`, the maximum overlap count `kMax θ₀ = ⌈1/θ₀⌉ - 1` satisfies
    `kMax θ₀ ≥ 2` and `kMax θ₀ * θ₁ + δ > 2/3 > 1/2`.
    Hence ordinary Bombieri–Vinogradov (level `< 1/2`), and even level `2/3`,
    can never exhaust all prime-factor overlaps by inclusion-exclusion. -/
theorem bv_exhaustion_obstruction {θ₀ θ₁ δ : ℝ}
    (h0 : 0 < θ₀) (h01 : θ₀ < θ₁) (h1 : θ₁ < 1 / 2) (hδ : 0 < δ) :
    2 ≤ kMax θ₀ ∧
    (kMax θ₀ : ℝ) / ((kMax θ₀ : ℝ) + 1) < (kMax θ₀ : ℝ) * θ₁ ∧
    (2 : ℝ) / 3 ≤ (kMax θ₀ : ℝ) / ((kMax θ₀ : ℝ) + 1) ∧
    (2 : ℝ) / 3 < (kMax θ₀ : ℝ) * θ₁ + δ ∧
    (1 : ℝ) / 2 < (kMax θ₀ : ℝ) * θ₁ + δ := by
  have hinv_gt_two : (2 : ℝ) < 1 / θ₀ := by
    rw [lt_div_iff₀ h0]
    linarith
  have hceil_gt_two : 2 < Nat.ceil (1 / θ₀) := by
    exact Nat.lt_ceil.mpr (by simpa using hinv_gt_two)
  have hk_ge_two : 2 ≤ kMax θ₀ := by
    unfold kMax
    omega
  have hk_pos : (0 : ℝ) < (kMax θ₀ : ℝ) := by
    exact_mod_cast (show 0 < kMax θ₀ by omega)
  have hk1_pos : (0 : ℝ) < (kMax θ₀ : ℝ) + 1 := by linarith
  have hk1_eq : (kMax θ₀ : ℝ) + 1 = (Nat.ceil (1 / θ₀) : ℝ) := by
    unfold kMax
    have hge1 : 1 ≤ Nat.ceil (1 / θ₀) := by omega
    rw [Nat.cast_sub hge1]
    simp
  have hceil_ge : 1 / θ₀ ≤ (kMax θ₀ : ℝ) + 1 := by
    rw [hk1_eq]
    exact Nat.le_ceil (1 / θ₀)
  have hθ₀_ge : 1 / ((kMax θ₀ : ℝ) + 1) ≤ θ₀ := by
    rw [div_le_iff₀ hk1_pos]
    have h1' : 1 ≤ ((kMax θ₀ : ℝ) + 1) * θ₀ := by
      have := (div_le_iff₀ h0).mp hceil_ge
      linarith
    linarith
  have hθ₁_gt : 1 / ((kMax θ₀ : ℝ) + 1) < θ₁ := lt_of_le_of_lt hθ₀_ge h01
  have hprod_gt : (kMax θ₀ : ℝ) / ((kMax θ₀ : ℝ) + 1) < (kMax θ₀ : ℝ) * θ₁ := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hθ₁_gt hk_pos
  have hratio_ge : (2 : ℝ) / 3 ≤ (kMax θ₀ : ℝ) / ((kMax θ₀ : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hk1_pos]
    have hk_real : (2 : ℝ) ≤ (kMax θ₀ : ℝ) := by exact_mod_cast hk_ge_two
    linarith
  refine ⟨hk_ge_two, hprod_gt, hratio_ge, by linarith, by linarith⟩

/-! ## 3. Universal Above-Cutoff Divisor Invariance for r-Tuple Products -/

/-- If `P, q ≠ 0` and every prime factor of `P` exceeds `D`, then the divisors of `P * q`
    that are `≤ D` coincide identically with the divisors of `q` that are `≤ D`. -/
theorem above_cutoff_divisors_eq {P q D : ℕ} (hP0 : P ≠ 0) (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → p ∣ P → D < p) :
    (P * q).divisors.filter (· ≤ D) = q.divisors.filter (· ≤ D) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, mul_ne_zero hP0 hq0, hq0, ne_eq,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨hdPq, hdD⟩
    refine ⟨?_, hdD⟩
    have hcop : Nat.Coprime d P := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdg⟩ := Nat.exists_prime_and_dvd hne
      have hpd : p ∣ d := dvd_trans hpdg (Nat.gcd_dvd_left d P)
      have hpP : p ∣ P := dvd_trans hpdg (Nat.gcd_dvd_right d P)
      have hd0 : d ≠ 0 := by
        intro h0
        subst h0
        have : P * q = 0 := zero_dvd_iff.mp hdPq
        exact mul_ne_zero hP0 hq0 this
      have hp_le_d : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd
      have hD_lt_p : D < p := hP p hp hpP
      omega
    exact hcop.dvd_of_dvd_mul_left hdPq
  · rintro ⟨hdq, hdD⟩
    exact ⟨dvd_mul_of_dvd_right hdq P, hdD⟩

/-- Universal `r`-tuple invariance of truncated divisor sums `Λ_D(P * q) = Λ_D(q)`
    whenever every prime divisor of `P` exceeds `D`. -/
theorem above_cutoff_lamD_invariance {P q D : ℕ} (f : ℕ → ℝ) (hP0 : P ≠ 0) (hq0 : q ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → p ∣ P → D < p) :
    (∑ d ∈ (P * q).divisors.filter (· ≤ D), f d) =
      ∑ d ∈ q.divisors.filter (· ≤ D), f d := by
  rw [above_cutoff_divisors_eq hP0 hq0 hP]

/-! ## 4. Universal Exact Ramaré Hard-Cover Identity -/

/-- Number of distinct primes in `P` dividing `h`. -/
def omegaP (P : Finset ℕ) (h : ℕ) : ℕ :=
  (P.filter (· ∣ h)).card

/-- Möbius sign `(-1)^{ω(h)}` on squarefree integers. -/
def muSF (h : ℕ) : ℝ :=
  (-1 : ℝ) ^ h.primeFactors.card

lemma not_dvd_div_of_squarefree {h p : ℕ} (hsf : Squarefree h) (hp : p.Prime) (hph : p ∣ h) :
    ¬ p ∣ (h / p) := by
  intro hdiv
  have hpp : p * p ∣ h := by
    have hmul : p * p ∣ p * (h / p) := Nat.mul_dvd_mul_left p hdiv
    rwa [Nat.mul_div_cancel' hph] at hmul
  exact hp.not_unit (hsf p hpp)

lemma prime_dvd_div_iff {h p q : ℕ} (hsf : Squarefree h) (hp : p.Prime) (hq : q.Prime)
    (hph : p ∣ h) : q ∣ (h / p) ↔ q ∣ h ∧ q ≠ p := by
  constructor
  · intro hqd
    refine ⟨dvd_trans hqd (Nat.div_dvd_of_dvd hph), ?_⟩
    rintro rfl
    exact not_dvd_div_of_squarefree hsf hp hph hqd
  · rintro ⟨hqh, hqp⟩
    have hcop : Nat.Coprime q p := (hq.coprime_iff_not_dvd).mpr (by
      intro hqp_dvd
      exact hqp ((hp.eq_one_or_self_of_dvd q hqp_dvd).resolve_left hq.ne_one))
    have hmul : q ∣ p * (h / p) := by rwa [Nat.mul_div_cancel' hph]
    exact hcop.dvd_of_dvd_mul_left hmul

lemma primeFactors_div_prime_of_squarefree {h p : ℕ} (hsf : Squarefree h) (hp : p.Prime)
    (hph : p ∣ h) : (h / p).primeFactors = h.primeFactors.erase p := by
  have hh0 : h ≠ 0 := hsf.ne_zero
  have hdiv0 : h / p ≠ 0 := by
    intro h0
    have : h = 0 := by
      have := Nat.mul_div_cancel' hph
      rw [h0, mul_zero] at this
      exact this.symm
    exact hh0 this
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq, hdiv0, hh0, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hq, hqd⟩
    have ⟨hqh, hqp⟩ := (prime_dvd_div_iff hsf hp hq hph).mp hqd
    exact ⟨hqp, hq, hqh⟩
  · rintro ⟨hqp, hq, hqh⟩
    exact ⟨hq, (prime_dvd_div_iff hsf hp hq hph).mpr ⟨hqh, hqp⟩⟩

lemma muSF_div_prime_of_squarefree {h p : ℕ} (hsf : Squarefree h) (hp : p.Prime)
    (hph : p ∣ h) : muSF (h / p) = -muSF h := by
  unfold muSF
  rw [primeFactors_div_prime_of_squarefree hsf hp hph]
  have hmem : p ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hph, hsf.ne_zero⟩
  have hcard : (h.primeFactors.erase p).card + 1 = h.primeFactors.card :=
    Finset.card_erase_add_one hmem
  rw [← hcard, pow_succ]
  ring

lemma omegaP_div_prime_of_squarefree {P : Finset ℕ} {h p : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hsf : Squarefree h) (hpP : p ∈ P) (hph : p ∣ h) :
    omegaP P (h / p) + 1 = omegaP P h := by
  unfold omegaP
  have hEq : P.filter (· ∣ h / p) = (P.filter (· ∣ h)).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hqP, hqd⟩
      have ⟨hqh, hqp⟩ := (prime_dvd_div_iff hsf (hP p hpP) (hP q hqP) hph).mp hqd
      exact ⟨hqp, hqP, hqh⟩
    · rintro ⟨hqp, hqP, hqh⟩
      exact ⟨hqP, (prime_dvd_div_iff hsf (hP p hpP) (hP q hqP) hph).mpr ⟨hqh, hqp⟩⟩
  rw [hEq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpP, hph⟩)

/-- Universal exact Ramaré hard-cover identity: for any squarefree `h` and any
    finite pool `P` of primes,
    `μ(h) * 1_{ω_P(h) > 0} = - ∑_{p ∈ P, p ∣ h} μ(h/p) / (1 + ω_P(h/p))`. -/
theorem ramare_hard_cover_identity {P : Finset ℕ} {h : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hsf : Squarefree h) :
    (if 0 < omegaP P h then muSF h else 0) =
      -(∑ p ∈ P.filter (· ∣ h), muSF (h / p) / (1 + omegaP P (h / p) : ℝ)) := by
  by_cases hpos : 0 < omegaP P h
  · rw [if_pos hpos]
    have hsum :
        (∑ p ∈ P.filter (· ∣ h), muSF (h / p) / (1 + omegaP P (h / p) : ℝ)) =
        ∑ _p ∈ P.filter (· ∣ h), (-muSF h) / (omegaP P h : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hph : p ∣ h := (Finset.mem_filter.mp hp).2
      rw [muSF_div_prime_of_squarefree hsf (hP p hpP) hph]
      have hom : (1 : ℝ) + (omegaP P (h / p) : ℝ) = (omegaP P h : ℝ) := by
        have := omegaP_div_prime_of_squarefree hP hsf hpP hph
        exact_mod_cast (by omega : 1 + omegaP P (h / p) = omegaP P h)
      rw [hom]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((P.filter (· ∣ h)).card : ℝ) = (omegaP P h : ℝ) := rfl
    rw [hcard]
    have hne : (omegaP P h : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    field_simp [hne]
  · rw [if_neg hpos]
    have hempty : P.filter (· ∣ h) = ∅ := by
      unfold omegaP at hpos
      exact Finset.card_eq_zero.mp (by omega)
    simp [hempty]

/-! ## 5. Exact Composite Cancellation, Goldbach Positivity, and Closure Gate -/

/-- Prime indicator weight `log n` on primes and `0` elsewhere (equals `μ²(n) Λ(n)`). -/
noncomputable def lamPrime (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

/-- Exact Goldbach pair predicate. -/
def HasPair (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

/-- Exact composite cancellation `S_{1,F} + T_F = 0` whenever `F` vanishes on primes. -/
theorem composite_cancellation_exact (N : ℕ) (wLam F lamD : ℕ → ℝ)
    (hcomp : ∀ h : ℕ, h.Prime → F h = 0) :
    (∑ h ∈ Finset.Ico 1 N, wLam (N - h) * F h * lamD h) +
    (∑ h ∈ Finset.Ico 1 N, wLam (N - h) * F h * (lamPrime h - lamD h)) = 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro h _
  by_cases hp : h.Prime
  · simp [hcomp h hp]
  · simp [lamPrime, hp]

/-- Exact Goldbach positivity identity and equivalence:
    for even `N ≥ 4` and any `Z < N / 2`,
    `S_{1,Z} + T_Z - P_Z = ∑_{Z < h < N, h prime, N-h prime} log(N-h) * log(h)`,
    and this quantity is `> 0` iff `HasPair N`. -/
theorem goldbach_exact_positivity_iff {N Z : ℕ} (hN : 4 ≤ N) (hZ : Z < N / 2)
    (wLam lamD : ℕ → ℝ)
    (hwLam_prime : ∀ n : ℕ, n.Prime → wLam n = Real.log (n : ℝ)) :
    let roughZ : ℕ → ℝ := fun h => if Z < h then 1 else 0
    let S1 := ∑ h ∈ Finset.Ico 1 N, wLam (N - h) * roughZ h * lamD h
    let TZ := ∑ h ∈ Finset.Ico 1 N, wLam (N - h) * roughZ h * (lamPrime h - lamD h)
    let PZ := ∑ h ∈ Finset.Ico 1 N,
      if Z < h ∧ h.Prime ∧ ¬ (N - h).Prime then wLam (N - h) * Real.log (h : ℝ) else 0
    (S1 + TZ - PZ =
      ∑ h ∈ Finset.Ico 1 N,
        if Z < h ∧ h.Prime ∧ (N - h).Prime then Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ) else 0)
    ∧ (0 < S1 + TZ - PZ ↔ HasPair N) := by
  intro roughZ S1 TZ PZ
  have hsum_eq : S1 + TZ - PZ =
      ∑ h ∈ Finset.Ico 1 N,
        if Z < h ∧ h.Prime ∧ (N - h).Prime then
          Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ)
        else 0 := by
    dsimp only [S1, TZ, PZ]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [roughZ, lamPrime]
    by_cases hZh : Z < h
    · by_cases hhp : h.Prime
      · by_cases hnhp : (N - h).Prime
        · simp [hZh, hhp, hnhp, hwLam_prime (N - h) hnhp]
        · simp [hZh, hhp, hnhp]
      · simp [hZh, hhp]
    · simp [hZh]
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq]
  constructor
  · intro hpos
    by_contra hno
    have hzero :
        (∑ h ∈ Finset.Ico 1 N,
          if Z < h ∧ h.Prime ∧ (N - h).Prime then
            Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      have hlt : h < N := (Finset.mem_Ico.mp hh).2
      split_ifs with hcond
      · exfalso
        exact hno ⟨N - h, h, hcond.2.2, hcond.2.1, Nat.sub_add_cancel (le_of_lt hlt)⟩
      · rfl
    linarith
  · rintro ⟨p, q, hp, hq, hpq⟩
    -- Take h = max p q ≥ N / 2 > Z
    have hmax_mem : max p q ∈ Finset.Ico 1 N := by
      rw [Finset.mem_Ico]
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      omega
    have hterm_pos :
        0 < (if Z < max p q ∧ (max p q).Prime ∧ (N - max p q).Prime then
              Real.log ((N - max p q : ℕ) : ℝ) * Real.log ((max p q : ℕ) : ℝ)
            else 0) := by
      have hZmax : Z < max p q := by omega
      have hmax_prime : (max p q).Prime := by
        rcases le_total p q with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      have hsub_prime : (N - max p q).Prime := by
        rcases le_total p q with h | h
        · rw [max_eq_right h]
          have : N - q = p := by omega
          rwa [this]
        · rw [max_eq_left h]
          have : N - p = q := by omega
          rwa [this]
      rw [if_pos ⟨hZmax, hmax_prime, hsub_prime⟩]
      have h1 : (1 : ℝ) < ((N - max p q : ℕ) : ℝ) := by exact_mod_cast hsub_prime.one_lt
      have h2 : (1 : ℝ) < ((max p q : ℕ) : ℝ) := by exact_mod_cast hmax_prime.one_lt
      exact mul_pos (Real.log_pos h1) (Real.log_pos h2)
    have hnonneg : ∀ h ∈ Finset.Ico 1 N,
        0 ≤ (if Z < h ∧ h.Prime ∧ (N - h).Prime then
              Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ)
            else 0) := by
      intro h _
      split_ifs with hc
      · have h1 : (1 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast hc.2.2.one_lt
        have h2 : (1 : ℝ) < (h : ℝ) := by exact_mod_cast hc.2.1.one_lt
        exact le_of_lt (mul_pos (Real.log_pos h1) (Real.log_pos h2))
      · exact le_rfl
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hmax_mem)

/-- Conditional centered-margin closure gate: finite prefix `[4, B]` plus strict
    centered positivity `S_{1,Z} + T_Z > P_Z` for all even `N > B` proves Binary Goldbach. -/
theorem centered_margin_closure_gate (B : ℕ)
    (hprefix : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ B → HasPair N)
    (htail : ∀ N : ℕ, Even N → B < N → 4 ≤ N →
      ∃ Z : ℕ, Z < N / 2 ∧ ∃ (wLam lamD : ℕ → ℝ),
        (∀ n : ℕ, n.Prime → wLam n = Real.log (n : ℝ)) ∧
        (∑ h ∈ Finset.Ico 1 N,
          if Z < h ∧ h.Prime ∧ ¬ (N - h).Prime then wLam (N - h) * Real.log (h : ℝ) else 0) <
        (∑ h ∈ Finset.Ico 1 N, wLam (N - h) * (if Z < h then 1 else 0) * lamD h) +
        (∑ h ∈ Finset.Ico 1 N, wLam (N - h) * (if Z < h then 1 else 0) * (lamPrime h - lamD h))) :
    ∀ N : ℕ, Even N → 4 ≤ N → HasPair N := by
  intro N hEven hN4
  by_cases hle : N ≤ B
  · exact hprefix N hEven hN4 hle
  · obtain ⟨Z, hZ, wLam, lamD, hwLam, hstrict⟩ := htail N hEven (by omega) hN4
    have hiff := (goldbach_exact_positivity_iff hN4 hZ wLam lamD hwLam).2
    exact hiff.mp (by linarith)

/-! ## 6. Exact Positive Quadratic Form Diagonalization -/

/-- The multiplicative factor `φ₂(r) = ∏_{p ∣ r} (p - 2)`. -/
def phi2 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - 2)

lemma primeFactors_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := ht a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun p hp => (hs_prime p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hprod_ne,
      ha_prime.primeFactors, ih hs_prime]
    ext x
    simp

lemma prod_primeFactors_eq_self_of_squarefree {n : ℕ} (hsf : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hn0 : n ≠ 0 := hsf.ne_zero
  have hfac := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod] at hfac
  have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
  rw [hsupp] at hfac
  calc
    ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hge1 : 1 ≤ n.factorization p := by
        exact Nat.Prime.factorization_pos_of_dvd hp_prime hn0 hpd
      have hle1 : n.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ n.factorization p := by omega
        have hpp : p * p ∣ n := by
          rw [← sq]
          exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
        exact hp_prime.not_unit (hsf p hpp)
      have heq1 : n.factorization p = 1 := by omega
      rw [heq1, pow_one]
    _ = n := hfac

lemma totient_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).totient = ∏ p ∈ t, (p - 1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := ht a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hdvd =>
        hne ((hs_prime p hp).eq_one_or_self_of_dvd a hdvd |>.resolve_left ha_prime.ne_one).symm)
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_prime,
      ih hs_prime, Finset.prod_insert ha]

lemma totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hsf : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  conv_lhs => rw [← prod_primeFactors_eq_self_of_squarefree hsf]
  exact totient_prod_primes n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma primeFactors_lcm {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_ne_zero hd he, hd, he,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hpl⟩
    have hmul : p ∣ d * e := dvd_trans hpl (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
    rcases hp.dvd_mul.mp hmul with hpd | hpe
    · exact Or.inl ⟨hp, hpd⟩
    · exact Or.inr ⟨hp, hpe⟩
  · rintro (⟨hp, hpd⟩ | ⟨hp, hpe⟩)
    · exact ⟨hp, dvd_trans hpd (Nat.dvd_lcm_left d e)⟩
    · exact ⟨hp, dvd_trans hpe (Nat.dvd_lcm_right d e)⟩

lemma primeFactors_gcd {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.gcd d e).primeFactors = d.primeFactors ∩ e.primeFactors := by
  have hg0 : Nat.gcd d e ≠ 0 := by
    intro h0
    exact hd ((Nat.gcd_eq_zero_iff.mp h0).1)
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, hg0, hd, he, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hp, hpg⟩
    exact ⟨⟨hp, dvd_trans hpg (Nat.gcd_dvd_left d e)⟩, ⟨hp, dvd_trans hpg (Nat.gcd_dvd_right d e)⟩⟩
  · rintro ⟨⟨hp, hpd⟩, ⟨_, hpe⟩⟩
    exact ⟨hp, Nat.dvd_gcd hpd hpe⟩

lemma squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  intro x hxx
  by_contra hnu
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by
    intro h1
    exact hnu (by rw [h1]; exact isUnit_one))
  have hpp : p * p ∣ Nat.lcm d e := dvd_trans (Nat.mul_dvd_mul hpx hpx) hxx
  -- p^2 divides lcm(d, e) implies p^2 divides d or p^2 divides e
  have hfac : 2 ≤ (Nat.lcm d e).factorization p := by
    rw [← sq] at hpp
    exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd.ne_zero he.ne_zero)).mp hpp
  rw [Nat.factorization_lcm hd.ne_zero he.ne_zero, Finsupp.sup_apply] at hfac
  rcases le_max_iff.mp hfac with hfd | hfe
  · have hpd2 : p ^ 2 ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne_zero).mpr hfd
    rw [sq] at hpd2
    exact hp.not_unit (hd p hpd2)
  · have hpe2 : p ^ 2 ∣ e := (hp.pow_dvd_iff_le_factorization he.ne_zero).mpr hfe
    rw [sq] at hpe2
    exact hp.not_unit (he p hpe2)

lemma totient_lcm_mul_gcd_of_squarefree {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (Nat.lcm d e).totient * (Nat.gcd d e).totient = d.totient * e.totient := by
  have hlcm_sf : Squarefree (Nat.lcm d e) := squarefree_lcm hd he
  have hgcd_sf : Squarefree (Nat.gcd d e) := hd.squarefree_of_dvd (Nat.gcd_dvd_left d e)
  rw [totient_eq_prod_primeFactors_of_squarefree hlcm_sf,
      totient_eq_prod_primeFactors_of_squarefree hgcd_sf,
      totient_eq_prod_primeFactors_of_squarefree hd,
      totient_eq_prod_primeFactors_of_squarefree he,
      primeFactors_lcm hd.ne_zero he.ne_zero,
      primeFactors_gcd hd.ne_zero he.ne_zero]
  exact Finset.prod_union_inter

lemma totient_eq_sum_divisors_phi2 {g : ℕ} (hsf : Squarefree g) :
    g.totient = ∑ r ∈ g.divisors, phi2 r := by
  rw [totient_eq_prod_primeFactors_of_squarefree hsf]
  have hrewrite : (∏ p ∈ g.primeFactors, (p - 1)) =
      ∏ p ∈ g.primeFactors, ((p - 2) + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  rw [hrewrite, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.sum_nbij (fun t => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    have hsub : t ⊆ g.primeFactors := Finset.mem_powerset.mp ht
    rw [Nat.mem_divisors]
    refine ⟨?_, hsf.ne_zero⟩
    rw [← prod_primeFactors_eq_self_of_squarefree hsf]
    exact Finset.prod_dvd_prod_of_subset t g.primeFactors id hsub
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht₁ hp)
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht₂ hp)
    have hpf1 := primeFactors_prod_primes t₁ h1
    have hpf2 := primeFactors_prod_primes t₂ h2
    rw [← hpf1, heq, hpf2]
  · intro r hr
    rw [Nat.mem_divisors] at hr
    have hrsf : Squarefree r := hsf.squarefree_of_dvd hr.1
    refine ⟨r.primeFactors, ?_, prod_primeFactors_eq_self_of_squarefree hrsf⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hr.1, hsf.ne_zero⟩
  · intro t ht
    have h1 : ∀ p ∈ t, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
    unfold phi2
    rw [primeFactors_prod_primes t h1]

/-- Exact positive quadratic form diagonalization:
    For any divisor-closed finite set `S` of squarefree positive integers and any weights
    `w : ℕ → ℝ`,
    `∑_{d,e ∈ S} w(d) w(e) / φ(lcm(d,e)) = ∑_{r ∈ S} φ₂(r) (∑_{d ∈ S, r ∣ d} w(d)/φ(d))² ≥ 0`. -/
theorem positive_quadratic_diagonalization (S : Finset ℕ) (w : ℕ → ℝ)
    (hsf : ∀ d ∈ S, Squarefree d)
    (hclosed : ∀ d ∈ S, ∀ r, r ∣ d → r ∈ S) :
    (∑ d ∈ S, ∑ e ∈ S, w d * w e / ((Nat.lcm d e).totient : ℝ)) =
      ∑ r ∈ S, (phi2 r : ℝ) * (∑ d ∈ S.filter (r ∣ ·), w d / (d.totient : ℝ)) ^ 2
    ∧ 0 ≤ ∑ d ∈ S, ∑ e ∈ S, w d * w e / ((Nat.lcm d e).totient : ℝ) := by
  have heq :
      (∑ d ∈ S, ∑ e ∈ S, w d * w e / ((Nat.lcm d e).totient : ℝ)) =
      ∑ r ∈ S, (phi2 r : ℝ) * (∑ d ∈ S.filter (r ∣ ·), w d / (d.totient : ℝ)) ^ 2 := by
    have hstep1 :
        (∑ d ∈ S, ∑ e ∈ S, w d * w e / ((Nat.lcm d e).totient : ℝ)) =
        ∑ d ∈ S, ∑ e ∈ S,
          ∑ r ∈ S, if r ∣ d ∧ r ∣ e then
            (phi2 r : ℝ) * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ))
          else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hd_sf := hsf d hd
      have he_sf := hsf e he
      have hd_pos : (0 : ℝ) < (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd_sf.ne_zero)
      have he_pos : (0 : ℝ) < (e.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero he_sf.ne_zero)
      have hlcm_pos : (0 : ℝ) < ((Nat.lcm d e).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr
          (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd_sf.ne_zero he_sf.ne_zero))
      have htot_eq : ((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ) =
          (d.totient : ℝ) * (e.totient : ℝ) := by
        exact_mod_cast totient_lcm_mul_gcd_of_squarefree hd_sf he_sf
      have hgcd_sf : Squarefree (Nat.gcd d e) := hd_sf.squarefree_of_dvd (Nat.gcd_dvd_left d e)
      have hgcd_sum : ((Nat.gcd d e).totient : ℝ) =
          ∑ r ∈ S, if r ∣ d ∧ r ∣ e then (phi2 r : ℝ) else 0 := by
        rw [show ((Nat.gcd d e).totient : ℝ) = ∑ r ∈ (Nat.gcd d e).divisors, (phi2 r : ℝ) by
          exact_mod_cast totient_eq_sum_divisors_phi2 hgcd_sf]
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext r
          simp only [Nat.mem_divisors, Finset.mem_filter, hgcd_sf.ne_zero, ne_eq,
            not_false_eq_true, and_true, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨hrd, hre⟩
            exact ⟨hclosed d hd r hrd, hrd, hre⟩
          · rintro ⟨_, hrd, hre⟩
            exact ⟨hrd, hre⟩
        · intro _ _; rfl
      have hlhs : w d * w e / ((Nat.lcm d e).totient : ℝ) =
          ((Nat.gcd d e).totient : ℝ) * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)) := by
        field_simp [ne_of_gt hd_pos, ne_of_gt he_pos, ne_of_gt hlcm_pos]
        nlinarith [htot_eq]
      rw [hlhs, hgcd_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> ring
    rw [hstep1]
    -- Swap ∑ d ∑ e ∑ r to ∑ r ∑ d ∑ e
    trans (∑ r ∈ S, ∑ d ∈ S, ∑ e ∈ S,
        if r ∣ d ∧ r ∣ e then
          (phi2 r : ℝ) * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ))
        else 0)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl
      intro r _
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_filter]
      trans (∑ d ∈ S.filter (r ∣ ·), ∑ e ∈ S.filter (r ∣ ·),
          (phi2 r : ℝ) * (w d / (d.totient : ℝ)) * (w e / (e.totient : ℝ)))
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hrd : r ∣ d
        · rw [if_pos hrd, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e _
          by_cases hre : r ∣ e
          · simp [hrd, hre]
          · simp [hrd, hre]
        · rw [if_neg hrd]
          apply Finset.sum_eq_zero
          intro e _
          simp [hrd]
      · apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
  refine ⟨heq, ?_⟩
  rw [heq]
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (Nat.cast_nonneg (phi2 r)) (sq_nonneg _)

#print axioms ie_alternating_binom_identity
#print axioms bv_exhaustion_obstruction
#print axioms above_cutoff_divisors_eq
#print axioms above_cutoff_lamD_invariance
#print axioms ramare_hard_cover_identity
#print axioms composite_cancellation_exact
#print axioms goldbach_exact_positivity_iff
#print axioms centered_margin_closure_gate
#print axioms positive_quadratic_diagonalization

end GoldbachFrontier
