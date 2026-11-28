import Mathlib

/-!
# JSP-000569 / Erdős Problem #699 — Wave 10 Unconditional Structural Closure

Erdős Problem #699 (Erdős & Szekeres, 1978):
For every `1 ≤ i < j ≤ n / 2`, does there exist a prime `p ≥ i` such that
`p ∣ Nat.gcd (n.choose i) (n.choose j)`?

In this file we formalize unconditional theorems advancing substantially beyond Wave 8:
1. `erdos_699_prime_gt_j`: Universal smoothness obstruction (`P⁺(C(n,i)) ≤ j` in any counterexample).
2. `kummer_mod_le_of_not_dvd_choose`: Universal Kummer/Legendre residue-floor lemma
   (`¬ p ∣ C(n, j) → j % p^e ≤ n % p^e`).
3. `erdos_699_of_rough_n`: Universal `i`-rough `n` closure for ALL `i ≥ 1`.
4. `erdos_699_of_twice_rough_n`: Universal `n = 2m` rough closure for ALL `i ≥ 3`.
5. `master_D1_dvd_t_mul_sub` & `master_D1_quadratic_bound`: Universal master divisibility
   `D₁ ∣ t * (c - t)` and `4 * D₁ ≤ c²` for ALL `i ≥ 3`.
6. `erdos_699_i3_odd`, `erdos_699_i3_mod4_eq2`, `erdos_699_i3_of_not_dvd16`:
   Complete mod-16 closure for `i = 3` (every counterexample must have `16 ∣ n`).
7. `erdos_699_i3_quadratic_2adic_bound`: Density-1 closure for `i = 3`:
   every counterexample satisfies `4 * (n - 1) ≤ 9 * 2^(2 * v₂(n))`.
8. `erdos_699_i4_coprime6` & `erdos_699_i4_smooth_bound`:
   Complete `gcd(n, 6) = 1` closure and density-1 master 3-smooth bound
   `4 * (n - 1) ≤ S₀² * S₁` for `i = 4`.
-/

namespace Erdos699Wave10

/-- Erdős Problem #699 predicate for a triple `(n, i, j)`. -/
def Erdos699Holds (n i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-! ### Section 1: Universal Smoothness Obstruction (`p > j`) -/

/-- If a prime `p > j` divides `C(n, i)`, then `p` also divides `C(n, j)`,
    so `Erdos699Holds n i j` holds. In any counterexample, `P⁺(C(n, i)) ≤ j`. -/
theorem erdos_699_prime_gt_j {n i j p : ℕ}
    (hij : i < j) (hjn : j ≤ n) (hp : p.Prime) (hjp : j < p) (hpi : p ∣ n.choose i) :
    Erdos699Holds n i j := by
  refine ⟨p, hp, le_of_lt (lt_trans hij hjp), Nat.dvd_gcd hpi ?_⟩
  have hmul : n.choose j * j.choose i = n.choose i * (n - i).choose (j - i) :=
    Nat.choose_mul hjn (le_of_lt hij)
  have hdvd : p ∣ n.choose j * j.choose i := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hpi _
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact h
  · exfalso
    have hfact : j.choose i ∣ j.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hij)
      exact ⟨i.factorial * (j - i).factorial, by rw [← h1]; ring⟩
    have hpf : p ∣ j.factorial := dvd_trans h hfact
    have hle : p ≤ j := hp.dvd_factorial.mp hpf
    omega

/-! ### Section 2: Universal Kummer/Legendre Residue-Floor Lemma -/

private lemma div_add_div_le_div_add (j k m : ℕ) : j / m + k / m ≤ (j + k) / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.le_div_iff_mul_le hm]
    have h1 : j / m * m ≤ j := Nat.div_mul_le_self j m
    have h2 : k / m * m ≤ k := Nat.div_mul_le_self k m
    linarith

/-- Universal Kummer/Legendre residue-floor lemma:
    if a prime `p` does not divide `C(n, j)` (with `j ≤ n`), then for every `e ≥ 1`,
    `j % p ^ e ≤ n % p ^ e`. -/
theorem kummer_mod_le_of_not_dvd_choose {n j p e : ℕ}
    (hjn : j ≤ n) (hp : p.Prime) (he : 1 ≤ e) (hndvd : ¬ p ∣ n.choose j) :
    j % p ^ e ≤ n % p ^ e := by
  haveI : Fact p.Prime := ⟨hp⟩
  set b := max (e + 1) (n + 1) with hb_def
  have hlt_pow : ∀ m ≤ n, m < p ^ b := by
    intro m hm
    have h2 : m < 2 ^ b := by
      calc m ≤ n := hm
        _ < n + 1 := Nat.lt_succ_self n
        _ ≤ b := le_max_right _ _
        _ < 2 ^ b := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp.two_le b)
  have hcho_pos : n.choose j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hjn)
  have hfac_eq : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hjn
  have hv_cho : padicValNat p (n.choose j) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  have hv_sum :
      padicValNat p j.factorial + padicValNat p (n - j).factorial =
        padicValNat p n.factorial := by
    have h1 : padicValNat p (n.choose j * j.factorial * (n - j).factorial) =
        padicValNat p n.factorial := by rw [hfac_eq]
    rw [padicValNat.mul (mul_ne_zero hcho_pos (Nat.factorial_ne_zero j))
          (Nat.factorial_ne_zero (n - j)),
        padicValNat.mul hcho_pos (Nat.factorial_ne_zero j),
        hv_cho, zero_add] at h1
    exact h1
  rw [padicValNat_factorial (hlt_pow j hjn),
      padicValNat_factorial (hlt_pow (n - j) (Nat.sub_le n j)),
      padicValNat_factorial (hlt_pow n le_rfl),
      ← Finset.sum_add_distrib] at hv_sum
  have hle_term : ∀ k ∈ Finset.Ico 1 b,
      j / p ^ k + (n - j) / p ^ k ≤ n / p ^ k := by
    intro k _
    have h := div_add_div_le_div_add j (n - j) (p ^ k)
    rwa [Nat.add_sub_of_le hjn] at h
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle_term).mp hv_sum
  have he_mem : e ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨he, lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_left _ _)⟩
  have hdiv_eq : j / p ^ e + (n - j) / p ^ e = n / p ^ e := heq_all e he_mem
  have hj_dm := Nat.div_add_mod j (p ^ e)
  have hnj_dm := Nat.div_add_mod (n - j) (p ^ e)
  have hn_dm := Nat.div_add_mod n (p ^ e)
  have hsum_mod : j % p ^ e + (n - j) % p ^ e = n % p ^ e := by
    have hadd : p ^ e * (j / p ^ e + (n - j) / p ^ e) + (j % p ^ e + (n - j) % p ^ e) = n := by
      have := congrArg₂ (· + ·) hj_dm hnj_dm
      rw [Nat.add_sub_of_le hjn] at this
      linarith
    rw [hdiv_eq] at hadd
    linarith
  omega

/-! ### Section 3: Divisibility of `C(n, i)` by Primes `p ≥ i` -/

/-- If `p.Prime`, `i < p`, `r < i`, `i ≤ n`, and `p ∣ n - r`, then `p ∣ C(n, i)`. -/
lemma prime_dvd_choose_of_gt {n i r p : ℕ}
    (hin : i ≤ n) (hr : r < i) (hp : p.Prime) (hip : i < p) (hdvd : p ∣ n - r) :
    p ∣ n.choose i := by
  have hdesc : n.descFactorial i = i.factorial * n.choose i :=
    Nat.descFactorial_eq_factorial_mul_choose n i
  have hmem : r ∈ Finset.range i := Finset.mem_range.mpr hr
  have hprod : n - r ∣ n.descFactorial i := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ hmem
  have hp_desc : p ∣ i.factorial * n.choose i := by
    rw [← hdesc]
    exact dvd_trans hdvd hprod
  rcases hp.dvd_mul.mp hp_desc with h | h
  · exfalso
    have hle : p ≤ i := hp.dvd_factorial.mp h
    omega
  · exact h

/-- If `p.Prime`, `r < p`, `p ≤ n`, and `p ^ 2 ∣ n - r`, then `p ∣ C(n, p)`. -/
lemma prime_dvd_choose_self_of_sq_dvd {n r p : ℕ}
    (hpn : p ≤ n) (hr : r < p) (hp : p.Prime) (hdvd : p ^ 2 ∣ n - r) :
    p ∣ n.choose p := by
  have hdesc : n.descFactorial p = p.factorial * n.choose p :=
    Nat.descFactorial_eq_factorial_mul_choose n p
  have hmem : r ∈ Finset.range p := Finset.mem_range.mpr hr
  have hprod : n - r ∣ n.descFactorial p := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ hmem
  have hp2 : p ^ 2 ∣ p.factorial * n.choose p := by
    rw [← hdesc]
    exact dvd_trans hdvd hprod
  have hfac : p.factorial = p * (p - 1).factorial := by
    cases p with
    | zero => exact absurd hp (by decide)
    | succ k => simp [Nat.factorial_succ]
  rw [hfac, sq, mul_assoc] at hp2
  have hp1 : p ∣ (p - 1).factorial * n.choose p :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2
  rcases hp.dvd_mul.mp hp1 with h | h
  · exfalso
    have hle : p ≤ p - 1 := hp.dvd_factorial.mp h
    have := hp.two_le
    omega
  · exact h

/-- Under `¬ Erdos699Holds n i j`, if `p ≥ i` is prime, `p ∣ C(n, i)`, and `p ^ e ∣ n`,
    then `p ^ e ∣ j`. -/
theorem prime_pow_dvd_j_of_dvd_n {n i j p e : ℕ}
    (hjn : j ≤ n) (hp : p.Prime) (hip : i ≤ p) (he : 1 ≤ e)
    (hpi : p ∣ n.choose i) (hpe : p ^ e ∣ n) (hno : ¬ Erdos699Holds n i j) :
    p ^ e ∣ j := by
  have hndvd : ¬ p ∣ n.choose j := fun hpj =>
    hno ⟨p, hp, hip, Nat.dvd_gcd hpi hpj⟩
  have hmod := kummer_mod_le_of_not_dvd_choose hjn hp he hndvd
  have hn0 : n % p ^ e = 0 := Nat.mod_eq_zero_of_dvd hpe
  rw [hn0] at hmod
  exact Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hmod)

/-- Under `¬ Erdos699Holds n i j`, if `p ≥ i` is prime, `p ∣ C(n, i)`, `r < p`, `r ≤ n`,
    and `p ^ e ∣ n - r` (`e ≥ 1`), then `j % p ^ e ≤ r`. -/
theorem prime_pow_mod_le_of_dvd_sub {n i j r p e : ℕ}
    (hjn : j ≤ n) (hrn : r ≤ n) (hp : p.Prime) (hip : i ≤ p) (hrp : r < p) (he : 1 ≤ e)
    (hpi : p ∣ n.choose i) (hpe : p ^ e ∣ n - r) (hno : ¬ Erdos699Holds n i j) :
    j % p ^ e ≤ r := by
  have hndvd : ¬ p ∣ n.choose j := fun hpj =>
    hno ⟨p, hp, hip, Nat.dvd_gcd hpi hpj⟩
  have hmod := kummer_mod_le_of_not_dvd_choose hjn hp he hndvd
  have hr_lt : r < p ^ e :=
    lt_of_lt_of_le hrp (Nat.le_self_pow (by omega) p)
  have hnr : n % p ^ e = r := by
    rcases hpe with ⟨q, hq⟩
    have hn_eq : n = r + p ^ e * q := by omega
    rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
  rwa [hnr] at hmod

/-! ### Section 4: Universal `i`-Rough `n` and `n = 2m` Closures (ALL `i`) -/

/-- Universal `i`-rough `n` closure:
    If every prime factor `p` of `n` satisfies `i < p`, then `Erdos699Holds n i j` holds
    for ALL `1 ≤ i < j ≤ n / 2`. -/
theorem erdos_699_of_rough_n {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjn : 2 * j ≤ n)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n → i < p) :
    Erdos699Holds n i j := by
  by_contra hno
  have hj_pos : 0 < j := by omega
  have hn_pos : 0 < n := by omega
  have hin : i ≤ n := by omega
  have hjn' : j ≤ n := by omega
  have hdvd : n ∣ j := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hn_pos) (Nat.ne_of_gt hj_pos)]
    intro p
    by_cases hfp : n.factorization p = 0
    · rw [hfp]; exact Nat.zero_le _
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hip : i < p := hrough p hp hpn
      have hpi : p ∣ n.choose i := by
        have h0 : p ∣ n - 0 := by simpa using hpn
        exact prime_dvd_choose_of_gt hin hi hp hip h0
      have hpe : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      have hpe_j : p ^ n.factorization p ∣ j :=
        prime_pow_dvd_j_of_dvd_n hjn' hp (le_of_lt hip) (Nat.pos_of_ne_zero hfp) hpi hpe hno
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hj_pos)).mp hpe_j
  have hle : n ≤ j := Nat.le_of_dvd hj_pos hdvd
  omega

/-- Universal `n = 2m` rough closure:
    For `3 ≤ i < j ≤ n / 2`, if `n = 2 * m` where every prime factor of `m` is `> i`
    and `n - 1` has at least one prime factor `p > i`, then `Erdos699Holds n i j` holds. -/
theorem erdos_699_of_twice_rough_n {m i j : ℕ}
    (hi : 3 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (hm_rough : ∀ p : ℕ, p.Prime → p ∣ m → i < p)
    (hnm1 : ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ 2 * m - 1) :
    Erdos699Holds (2 * m) i j := by
  by_contra hno
  set n := 2 * m with hn_def
  have hj_pos : 0 < j := by omega
  have hm_pos : 0 < m := by omega
  have hin : i ≤ n := by omega
  have hjn : j ≤ n := by omega
  have hm_dvd_j : m ∣ j := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hm_pos) (Nat.ne_of_gt hj_pos)]
    intro p
    by_cases hfp : m.factorization p = 0
    · rw [hfp]; exact Nat.zero_le _
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hip : i < p := hm_rough p hp hpm
      have hpn : p ∣ n := dvd_mul_of_dvd_right hpm 2
      have hpi : p ∣ n.choose i := by
        have h0 : p ∣ n - 0 := by simpa using hpn
        exact prime_dvd_choose_of_gt hin (by omega) hp hip h0
      have hpe : p ^ m.factorization p ∣ n :=
        dvd_mul_of_dvd_right (Nat.ordProj_dvd m p) 2
      have hpe_j : p ^ m.factorization p ∣ j :=
        prime_pow_dvd_j_of_dvd_n hjn hp (le_of_lt hip) (Nat.pos_of_ne_zero hfp) hpi hpe hno
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hj_pos)).mp hpe_j
  have hjeq : j = m := le_antisymm hjm (Nat.le_of_dvd hj_pos hm_dvd_j)
  rcases hnm1 with ⟨p, hp, hip, hp_nm1⟩
  have hpi : p ∣ n.choose i :=
    prime_dvd_choose_of_gt hin (by omega) hp hip hp_nm1
  have hmod : j % p ^ 1 ≤ 1 :=
    prime_pow_mod_le_of_dvd_sub hjn (by omega) hp (le_of_lt hip) (by omega) le_rfl hpi
      (by simpa using hp_nm1) hno
  simp only [pow_one, hjeq] at hmod
  have hcases : m % p = 0 ∨ m % p = 1 := by omega
  rcases hcases with h0 | h1
  · have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero h0
    have hp2m : p ∣ 2 * m := dvd_mul_of_dvd_right hpm 2
    have hp1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp2m hp_nm1
      have : 2 * m - (2 * m - 1) = 1 := by omega
      rwa [this] at hsub
    exact hp.not_dvd_one hp1
  · have hpm1 : p ∣ m - 1 := by
      have := Nat.div_add_mod m p
      rw [h1] at this
      exact ⟨m / p, by omega⟩
    have hp2m2 : p ∣ 2 * m - 2 := by
      have : 2 * m - 2 = 2 * (m - 1) := by omega
      rw [this]
      exact dvd_mul_of_dvd_right hpm1 2
    have hp1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_nm1 hp2m2
      have : 2 * m - 1 - (2 * m - 2) = 1 := by omega
      rwa [this] at hsub
    exact hp.not_dvd_one hp1

/-! ### Section 5: Universal Master Divisibility Theorem (`D₁ ∣ t(c - t)`) -/

/-- Universal Master Divisibility Theorem (ALL `i ≥ 3`):
    If `¬ Erdos699Holds n i j` with `3 ≤ i < j ≤ n / 2`, `n = c * D₀`, `j = t * D₀`,
    and `D₁ ∣ n - 1` has all prime factors `p ≥ i` dividing `C(n, i)`,
    then `D₁ ∣ t * (c - t)`. -/
theorem master_D1_dvd_t_mul_sub {n i j c D0 t D1 : ℕ}
    (hi : 3 ≤ i) (hij : i < j) (hjn : 2 * j ≤ n)
    (hn_eq : n = c * D0) (hj_eq : j = t * D0)
    (hD1_dvd : D1 ∣ n - 1)
    (hD1_primes : ∀ p : ℕ, p.Prime → p ∣ D1 → i ≤ p ∧ p ∣ n.choose i)
    (hno : ¬ Erdos699Holds n i j) :
    D1 ∣ t * (c - t) := by
  have hj_pos : 0 < j := by omega
  have hD0_pos : 0 < D0 := by
    by_contra h0
    have : D0 = 0 := by omega
    rw [this, mul_zero] at hj_eq
    omega
  have ht_pos : 0 < t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this, zero_mul] at hj_eq
    omega
  have h2t_le_c : 2 * t ≤ c := by
    rw [hn_eq, hj_eq] at hjn
    have : (2 * t) * D0 ≤ c * D0 := by linarith
    exact Nat.le_of_mul_le_mul_right this hD0_pos
  have hprod_pos : 0 < t * (c - t) := Nat.mul_pos ht_pos (by omega)
  have hD1_pos : 0 < D1 := by
    by_contra h0
    have : D1 = 0 := by omega
    rw [this] at hD1_dvd
    have : n - 1 = 0 := zero_dvd_iff.mp hD1_dvd
    omega
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hD1_pos) (Nat.ne_of_gt hprod_pos)]
  intro p
  by_cases hfp : D1.factorization p = 0
  · rw [hfp]; exact Nat.zero_le _
  · set e := D1.factorization p
    have he : 1 ≤ e := Nat.pos_of_ne_zero hfp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    have hpD1 : p ∣ D1 := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    obtain ⟨hip, hpi⟩ := hD1_primes p hp hpD1
    have hpe_nm1 : p ^ e ∣ n - 1 := dvd_trans (Nat.ordProj_dvd D1 p) hD1_dvd
    have hmod : j % p ^ e ≤ 1 :=
      prime_pow_mod_le_of_dvd_sub (by omega) (by omega) hp hip (by omega) he hpi hpe_nm1 hno
    have hcop : Nat.Coprime (p ^ e) D0 := by
      refine Nat.Coprime.pow_left e ?_
      rw [hp.coprime_iff_not_dvd]
      intro hpD0
      have hpn : p ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right hpD0 c
      have hpnm1 : p ∣ n - 1 := dvd_trans hpD1 hD1_dvd
      have hp1 : p ∣ 1 := by
        have hsub := Nat.dvd_sub hpn hpnm1
        have : n - (n - 1) = 1 := by omega
        rwa [this] at hsub
      exact hp.not_dvd_one hp1
    have hpe_dvd_prod : p ^ e ∣ t * (c - t) := by
      have hcases : j % p ^ e = 0 ∨ j % p ^ e = 1 := by omega
      rcases hcases with h0 | h1
      · have hpe_j : p ^ e ∣ t * D0 := by
          rw [← hj_eq]; exact Nat.dvd_of_mod_eq_zero h0
        exact dvd_mul_of_dvd_left (hcop.dvd_of_dvd_mul_right hpe_j) (c - t)
      · have hpe_jm1 : p ^ e ∣ j - 1 := by
          have := Nat.div_add_mod j (p ^ e)
          rw [h1] at this
          exact ⟨j / p ^ e, by omega⟩
        have hpe_diff : p ^ e ∣ (c - t) * D0 := by
          have hsub := Nat.dvd_sub hpe_nm1 hpe_jm1
          have heq : n - 1 - (j - 1) = (c - t) * D0 := by
            rw [hn_eq, hj_eq, Nat.sub_mul]
            have : t * D0 ≤ c * D0 := Nat.mul_le_mul_right D0 (by omega)
            omega
          rwa [heq] at hsub
        exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_right hpe_diff) t
    exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hprod_pos)).mp hpe_dvd_prod

/-- Quadratic consequence of `master_D1_dvd_t_mul_sub`: `4 * D₁ ≤ c ^ 2`. -/
theorem master_D1_quadratic_bound {n i j c D0 t D1 : ℕ}
    (hi : 3 ≤ i) (hij : i < j) (hjn : 2 * j ≤ n)
    (hn_eq : n = c * D0) (hj_eq : j = t * D0)
    (hD1_dvd : D1 ∣ n - 1)
    (hD1_primes : ∀ p : ℕ, p.Prime → p ∣ D1 → i ≤ p ∧ p ∣ n.choose i)
    (hno : ¬ Erdos699Holds n i j) :
    4 * D1 ≤ c ^ 2 := by
  have hdvd := master_D1_dvd_t_mul_sub hi hij hjn hn_eq hj_eq hD1_dvd hD1_primes hno
  have hD0_pos : 0 < D0 := by
    by_contra h0; have : D0 = 0 := by omega; rw [this, mul_zero] at hj_eq; omega
  have ht_pos : 0 < t := by
    by_contra h0; have : t = 0 := by omega; rw [this, zero_mul] at hj_eq; omega
  have h2t_le_c : 2 * t ≤ c := by
    rw [hn_eq, hj_eq] at hjn
    exact Nat.le_of_mul_le_mul_right (by linarith) hD0_pos
  have hle : D1 ≤ t * (c - t) := Nat.le_of_dvd (Nat.mul_pos ht_pos (by omega)) hdvd
  have hquad : 4 * (t * (c - t)) ≤ c ^ 2 := by
    have hsub : t ≤ c := by omega
    zify [hsub]
    nlinarith
  omega

/-! ### Section 6: Complete Mod-16 Closure & Quadratic 2-adic Bound for `i = 3` -/

/-- Helper: extract the `i = 3` rough decomposition of an integer `m` with `m ∣ n` or `m ∣ n - 1`:
    `S3 m = 2^(v₂(m)) * (if m.factorization 3 = 1 then 3 else 1)`, `R3 m = m / S3 m`. -/
private def S3 (m : ℕ) : ℕ :=
  2 ^ m.factorization 2 * (if m.factorization 3 = 1 then 3 else 1)

private def R3 (m : ℕ) : ℕ := m / S3 m

private lemma S3_dvd (m : ℕ) : S3 m ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero _
  · unfold S3
    split_ifs with h3
    · have hcop : Nat.Coprime (2 ^ m.factorization 2) 3 := by
        refine Nat.Coprime.pow_left _ (by decide)
      refine hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m 2) ?_
      have h3p : 3 ^ m.factorization 3 ∣ m := Nat.ordProj_dvd m 3
      rwa [h3, pow_one] at h3p
    · rw [mul_one]
      exact Nat.ordProj_dvd m 2

private lemma S3_mul_R3 (m : ℕ) : S3 m * R3 m = m :=
  Nat.mul_div_cancel' (S3_dvd m)

private lemma R3_prime_props {n r : ℕ} (hn : 3 ≤ n) (hr : r < 3) {p : ℕ}
    (hp : p.Prime) (hpR : p ∣ R3 (n - r)) :
    3 ≤ p ∧ p ∣ n.choose 3 := by
  set m := n - r with hm_def
  have hm_pos : 0 < m := by omega
  have hS3_pos : 0 < S3 m := by
    unfold S3; positivity
  have hpm : p ∣ m := dvd_trans hpR (Nat.div_dvd_of_dvd (S3_dvd m))
  have hne2 : p ≠ 2 := by
    rintro rfl
    have h2S : 2 ^ m.factorization 2 ∣ S3 m := dvd_mul_right _ _
    have h2mul : 2 ^ (m.factorization 2 + 1) ∣ m := by
      rw [pow_succ, ← S3_mul_R3 m]
      exact mul_dvd_mul h2S hpR
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm_pos)).mp h2mul
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  refine ⟨hp3, ?_⟩
  rcases eq_or_lt_of_le hp3 with rfl | h3lt
  · -- p = 3: show 3 ^ 2 ∣ m
    have hne1 : m.factorization 3 ≠ 1 := by
      intro h1
      have h3S : 3 ∣ S3 m := by
        unfold S3; rw [if_pos h1]; exact dvd_mul_left _ _
      have h9 : 3 ^ 2 ∣ m := by
        rw [sq, ← S3_mul_R3 m]
        exact mul_dvd_mul h3S hpR
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm_pos)).mp h9
      omega
    have hpos : 1 ≤ m.factorization 3 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp, hpm, Nat.ne_of_gt hm_pos⟩))
    have hge2 : 2 ≤ m.factorization 3 := by omega
    have h9 : 3 ^ 2 ∣ m :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm_pos)).mpr hge2
    exact prime_dvd_choose_self_of_sq_dvd hn hr hp h9
  · exact prime_dvd_choose_of_gt hn hr hp h3lt hpm

private lemma R3_n_dvd_j {n j : ℕ}
    (hij : 3 < j) (hjn : 2 * j ≤ n) (hno : ¬ Erdos699Holds n 3 j) :
    R3 n ∣ j := by
  have hj_pos : 0 < j := by omega
  have hn_pos : 0 < n := by omega
  have hR_pos : 0 < R3 n := by
    have := S3_mul_R3 n
    by_contra h0
    have : R3 n = 0 := by omega
    rw [this, mul_zero] at this
    omega
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hR_pos) (Nat.ne_of_gt hj_pos)]
  intro p
  by_cases hfp : (R3 n).factorization p = 0
  · rw [hfp]; exact Nat.zero_le _
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    have hpR : p ∣ R3 n := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    have hsub : n - 0 = n := Nat.sub_zero n
    obtain ⟨h3p, hpi⟩ := R3_prime_props (by omega) (by omega : 0 < 3) hp (by rwa [hsub])
    have hpe : p ^ (R3 n).factorization p ∣ n :=
      dvd_trans (Nat.ordProj_dvd (R3 n) p) (Nat.div_dvd_of_dvd (S3_dvd n))
    have hpe_j : p ^ (R3 n).factorization p ∣ j :=
      prime_pow_dvd_j_of_dvd_n (by omega) hp h3p (Nat.pos_of_ne_zero hfp) hpi hpe hno
    exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hj_pos)).mp hpe_j

/-- Complete odd-`n` closure for `i = 3`. -/
theorem erdos_699_i3_odd {n j : ℕ}
    (hij : 3 < j) (hjn : 2 * j ≤ n) (hodd : n % 2 = 1) :
    Erdos699Holds n 3 j := by
  by_contra hno
  have h20 : n.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by omega)
  have hR_dvd : R3 n ∣ j := R3_n_dvd_j hij hjn hno
  rcases hR_dvd with ⟨t, ht⟩
  have hSn : S3 n = if n.factorization 3 = 1 then 3 else 1 := by
    unfold S3; rw [h20, pow_zero, one_mul]
  have hSR : S3 n * R3 n = n := S3_mul_R3 n
  split_ifs at hSn with h3
  · -- S3 n = 3, so n = 3 * D0, j = D0 (since 2*j <= 3*D0 and j = t*D0, t >= 1)
    rw [hSn] at hSR
    have hR_pos : 0 < R3 n := by omega
    have ht1 : t = 1 := by
      have ht_pos : 0 < t := by
        by_contra h0; have : t = 0 := by omega; rw [this, mul_zero] at ht; omega
      have : 2 * (R3 n * t) ≤ 3 * R3 n := by rw [← ht, hSR]; exact hjn
      nlinarith
    rw [ht1, mul_one] at ht
    -- Now n = 3 * j, j is odd, ¬ 3 ∣ j, and n - 2 = 3 * j - 2 ≥ 10
    have h3_not_j : ¬ 3 ∣ j := by
      intro h3j
      have h9 : 3 ^ 2 ∣ n := by
        rw [← hSR, ht, sq]; exact mul_dvd_mul_left 3 h3j
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h9
      omega
    have hj_odd : j % 2 = 1 := by omega
    have hnm2_ge : 2 ≤ n - 2 := by omega
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n - 2 ≠ 1)
    have hne2 : p ≠ 2 := by
      rintro rfl; omega
    have hne3 : p ≠ 3 := by
      rintro rfl
      have : 3 ∣ n := by omega
      have : 3 ∣ 2 := by
        have hsub := Nat.dvd_sub this hp_dvd
        have : n - (n - 2) = 2 := by omega
        rwa [this] at hsub
      omega
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    have hpi : p ∣ n.choose 3 :=
      prime_dvd_choose_of_gt (by omega) (by omega : 2 < 3) hp (by omega) hp_dvd
    have hmod : j % p ^ 1 ≤ 2 :=
      prime_pow_mod_le_of_dvd_sub (by omega) (by omega) hp (by omega) (by omega) le_rfl hpi
        (by simpa using hp_dvd) hno
    simp only [pow_one] at hmod
    have hcases : j % p = 0 ∨ j % p = 1 ∨ j % p = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hpj : p ∣ j := Nat.dvd_of_mod_eq_zero h0
      have hp3j : p ∣ n := by rw [← hSR, ht]; exact dvd_mul_of_dvd_right hpj 3
      have hp2 : p ∣ 2 := by
        have hsub := Nat.dvd_sub hp3j hp_dvd
        have : n - (n - 2) = 2 := by omega
        rwa [this] at hsub
      have := Nat.le_of_dvd (by decide) hp2; omega
    · have hpjm1 : p ∣ j - 1 := by
        have := Nat.div_add_mod j p; rw [h1] at this; exact ⟨j / p, by omega⟩
      have hp3jm3 : p ∣ n - 3 := by
        have : n - 3 = 3 * (j - 1) := by omega
        rw [this]; exact dvd_mul_of_dvd_right hpjm1 3
      have hp1 : p ∣ 1 := by
        have hsub := Nat.dvd_sub hp_dvd hp3jm3
        have : n - 2 - (n - 3) = 1 := by omega
        rwa [this] at hsub
      exact hp.not_dvd_one hp1
    · have hpjm2 : p ∣ j - 2 := by
        have := Nat.div_add_mod j p; rw [h2] at this; exact ⟨j / p, by omega⟩
      have hp3jm6 : p ∣ n - 6 := by
        have : n - 6 = 3 * (j - 2) := by omega
        rw [this]; exact dvd_mul_of_dvd_right hpjm2 3
      have hp4 : p ∣ 4 := by
        have hsub := Nat.dvd_sub hp_dvd hp3jm6
        have : n - 2 - (n - 6) = 4 := by omega
        rwa [this] at hsub
      have := Nat.le_of_dvd (by decide) hp4; omega
  · -- S3 n = 1, so R3 n = n ∣ j, contradiction!
    rw [hSn, one_mul] at hSR
    have hle : n ≤ j := Nat.le_of_dvd (by omega) (by rw [← hSR]; exact ⟨t, ht⟩)
    omega

/-- Complete `n ≡ 2 (mod 4)` closure for `i = 3` (BRAND NEW vs Wave 8!). -/
theorem erdos_699_i3_mod4_eq2 {n j : ℕ}
    (hij : 3 < j) (hjn : 2 * j ≤ n) (hmod4 : n % 4 = 2) :
    Erdos699Holds n 3 j := by
  by_contra hno
  have h21 : n.factorization 2 = 1 := by
    have h2 : 2 ^ 1 ∣ n := by omega
    have h4 : ¬ 2 ^ 2 ∣ n := by omega
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2
    have hlt : ¬ 2 ≤ n.factorization 2 := fun h =>
      h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    omega
  have hR_dvd : R3 n ∣ j := R3_n_dvd_j hij hjn hno
  rcases hR_dvd with ⟨t, ht⟩
  have hnm1_odd : (n - 1) % 2 = 1 := by omega
  have h2_nm1 : (n - 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by omega)
  have hD1_bound : 4 * R3 (n - 1) ≤ (S3 n) ^ 2 :=
    master_D1_quadratic_bound le_rfl hij hjn (S3_mul_R3 n).symm (by rw [ht, mul_comm])
      (Nat.div_dvd_of_dvd (S3_dvd (n - 1)))
      (fun p hp hpR => R3_prime_props (by omega) (by omega : 1 < 3) hp hpR) hno
  have hS3_nm1 : S3 (n - 1) = if (n - 1).factorization 3 = 1 then 3 else 1 := by
    unfold S3; rw [h2_nm1, pow_zero, one_mul]
  have hSR_nm1 : S3 (n - 1) * R3 (n - 1) = n - 1 := S3_mul_R3 (n - 1)
  have hSn : S3 n = 2 * (if n.factorization 3 = 1 then 3 else 1) := by
    unfold S3; rw [h21, pow_one]
  split_ifs at hSn with h3n
  · -- S3 n = 6, so 3 ∣ n, hence ¬ 3 ∣ n - 1, so S3 (n - 1) = 1, R3 (n - 1) = n - 1
    have h3_dvd_n : 3 ∣ n := by
      have := Nat.ordProj_dvd n 3
      rwa [h3n, pow_one] at this
    have h3_not_nm1 : ¬ 3 ∣ n - 1 := by omega
    have h3f_nm1 : (n - 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd h3_not_nm1
    rw [h3f_nm1] at hS3_nm1
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte] at hS3_nm1
    rw [hS3_nm1, one_mul] at hSR_nm1
    rw [hSn, hSR_nm1] at hD1_bound
    -- Now 4 * (n - 1) ≤ 36, n ≥ 8, 6 ∣ n => impossible!
    omega
  · -- S3 n = 2, so 4 * R3 (n - 1) ≤ 4 => R3 (n - 1) ≤ 1 => n - 1 ≤ 3 => n ≤ 4!
    rw [hSn] at hD1_bound
    have hS3_le : S3 (n - 1) ≤ 3 := by
      rw [hS3_nm1]; split_ifs <;> omega
    have : n - 1 ≤ 3 * R3 (n - 1) := by
      rw [← hSR_nm1]; exact Nat.mul_le_mul_right _ hS3_le
    omega

/-- Helper: under `¬ Erdos699Holds n 3 j`, `C(n, 3) ≤ 2^(v₂(C(n,3))) * C(j, 3)`. -/
private lemma choose3_le_two_pow_mul_choose3 {n j : ℕ}
    (hij : 3 < j) (hjn : 2 * j ≤ n) (hno : ¬ Erdos699Holds n 3 j) :
    n.choose 3 ≤ 2 ^ (n.choose 3).factorization 2 * j.choose 3 := by
  have hc3_pos : 0 < n.choose 3 := Nat.choose_pos (by omega)
  have hcj3_pos : 0 < j.choose 3 := Nat.choose_pos (by omega)
  have hdvd : n.choose 3 / 2 ^ (n.choose 3).factorization 2 ∣ j.choose 3 := by
    set A := n.choose 3 / 2 ^ (n.choose 3).factorization 2
    have h2dvd : 2 ^ (n.choose 3).factorization 2 ∣ n.choose 3 := Nat.ordProj_dvd _ 2
    have hmulA : 2 ^ (n.choose 3).factorization 2 * A = n.choose 3 := Nat.mul_div_cancel' h2dvd
    have hA_pos : 0 < A := by
      by_contra h0; have : A = 0 := by omega; rw [this, mul_zero] at hmulA; omega
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hA_pos) (Nat.ne_of_gt hcj3_pos)]
    intro p
    by_cases hfp : A.factorization p = 0
    · rw [hfp]; exact Nat.zero_le _
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hpA : p ∣ A := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hne2 : p ≠ 2 := by
        rintro rfl
        have h2p : 2 ^ ((n.choose 3).factorization 2 + 1) ∣ n.choose 3 := by
          rw [pow_succ, ← hmulA]
          exact mul_dvd_mul_left _ hpA
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hc3_pos)).mp h2p
        omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpe_c3 : p ^ A.factorization p ∣ n.choose 3 :=
        dvd_trans (Nat.ordProj_dvd A p) (Nat.div_dvd_of_dvd h2dvd)
      have hp_c3 : p ∣ n.choose 3 := dvd_trans hpA (Nat.div_dvd_of_dvd h2dvd)
      have hndvd_j : ¬ p ∣ n.choose j := fun hpj =>
        hno ⟨p, hp, hp3, Nat.dvd_gcd hp_c3 hpj⟩
      have hcop : Nat.Coprime (p ^ A.factorization p) (n.choose j) :=
        Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hndvd_j)
      have hmul : n.choose j * j.choose 3 = n.choose 3 * (n - 3).choose (j - 3) :=
        Nat.choose_mul (by omega) (le_of_lt hij)
      have hpe_prod : p ^ A.factorization p ∣ n.choose j * j.choose 3 := by
        rw [hmul]; exact dvd_mul_of_dvd_left hpe_c3 _
      have hpe_cj3 : p ^ A.factorization p ∣ j.choose 3 := hcop.dvd_of_dvd_mul_left hpe_prod
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hcj3_pos)).mp hpe_cj3
  have hle : n.choose 3 / 2 ^ (n.choose 3).factorization 2 ≤ j.choose 3 :=
    Nat.le_of_dvd hcj3_pos hdvd
  calc n.choose 3
      = 2 ^ (n.choose 3).factorization 2 * (n.choose 3 / 2 ^ (n.choose 3).factorization 2) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)).symm
    _ ≤ 2 ^ (n.choose 3).factorization 2 * j.choose 3 := Nat.mul_le_mul_left _ hle

/-- Complete Mod-16 Closure for `i = 3`:
    For ALL `n` with `¬ 16 ∣ n` and ALL `3 < j ≤ n / 2`, `Erdos699Holds n 3 j` holds! -/
theorem erdos_699_i3_of_not_dvd16 {n j : ℕ}
    (hij : 3 < j) (hjn : 2 * j ≤ n) (h16 : ¬ 16 ∣ n) :
    Erdos699Holds n 3 j := by
  by_cases hodd : n % 2 = 1
  · exact erdos_699_i3_odd hij hjn hodd
  · by_cases hmod4 : n % 4 = 2
    · exact erdos_699_i3_mod4_eq2 hij hjn hmod4
    · -- Now 4 ∣ n and ¬ 16 ∣ n, so v₂(n) ≤ 3 and v₂(n - 2) = 1, hence v₂(C(n, 3)) ≤ 3
      by_contra hno
      have h4 : 4 ∣ n := by omega
      have hle_c3 := choose3_le_two_pow_mul_choose3 hij hjn hno
      -- Show (n.choose 3).factorization 2 ≤ 3, i.e., ¬ 16 ∣ n.choose 3
      have hnot16_c3 : ¬ 2 ^ 4 ∣ n.choose 3 := by
        intro h16c3
        have hdesc : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
          have h := Nat.descFactorial_eq_factorial_mul_choose n 3
          simp [Nat.descFactorial_succ, Nat.factorial] at h
          linarith
        have h32 : 32 ∣ n * (n - 1) * (n - 2) := by
          rw [← hdesc]
          rcases h16c3 with ⟨q, hq⟩
          exact ⟨3 * q, by rw [hq]; ring⟩
        -- Since 4 ∣ n, n - 1 is odd and (n - 2) % 4 = 2, so 16 ∣ n!
        have hcop1 : Nat.Coprime 32 (n - 1) := by
          have : (n - 1) % 2 = 1 := by omega
          have h2 : Nat.Coprime 2 (n - 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using h2.pow_left 5
        have h32' : 32 ∣ n * (n - 2) := by
          have : n * (n - 1) * (n - 2) = (n - 1) * (n * (n - 2)) := by ring
          rw [this] at h32
          exact hcop1.dvd_of_dvd_mul_left h32
        have hm_odd : ((n - 2) / 2) % 2 = 1 := by omega
        have h16_mul : 16 ∣ n * ((n - 2) / 2) := by
          have heq : n * (n - 2) = 2 * (n * ((n - 2) / 2)) := by omega
          rw [heq] at h32'
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h32'
        have hcop2 : Nat.Coprime 16 ((n - 2) / 2) := by
          have h2 : Nat.Coprime 2 ((n - 2) / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using h2.pow_left 4
        exact h16 (hcop2.dvd_of_dvd_mul_right h16_mul)
      have hv_le3 : (n.choose 3).factorization 2 ≤ 3 := by
        by_contra hgt
        have h4le : 4 ≤ (n.choose 3).factorization 2 := by omega
        have hc3_pos : n.choose 3 ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
        exact hnot16_c3 ((Nat.prime_two.pow_dvd_iff_le_factorization hc3_pos).mpr h4le)
      have hpow_le8 : 2 ^ (n.choose 3).factorization 2 ≤ 8 :=
        le_trans (Nat.pow_le_pow_right (by decide) hv_le3) (by norm_num)
      have hle8 : n.choose 3 ≤ 8 * j.choose 3 :=
        le_trans hle_c3 (Nat.mul_le_mul_right _ hpow_le8)
      -- Now 6 * n.choose 3 = n*(n-1)*(n-2) and 6 * j.choose 3 = j*(j-1)*(j-2)
      have hn3 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose n 3
        simp [Nat.descFactorial_succ, Nat.factorial] at h; linarith
      have hj3 : 6 * j.choose 3 = j * (j - 1) * (j - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose j 3
        simp [Nat.descFactorial_succ, Nat.factorial] at h; linarith
      have hineq : n * (n - 1) * (n - 2) ≤ 8 * (j * (j - 1) * (j - 2)) := by
        linarith [Nat.mul_le_mul_left 6 hle8]
      -- Contradiction: 8 * j*(j-1)*(j-2) = (2j)*(2j-2)*(2j-4) ≤ n*(n-2)*(n-4) < n*(n-1)*(n-2)!
      have h1 : 8 * (j * (j - 1) * (j - 2)) = (2 * j) * (2 * j - 2) * (2 * j - 4) := by
        have hj2 : 2 ≤ j := by omega
        zify [hj2]
        ring
      have h2 : (2 * j) * (2 * j - 2) * (2 * j - 4) ≤ n * (n - 2) * (n - 4) := by
        gcongr <;> omega
      have h3 : n * (n - 2) * (n - 4) < n * (n - 1) * (n - 2) := by
        have h4lt : n - 4 < n - 1 := by omega
        have hpos : 0 < n * (n - 2) := Nat.mul_pos (by omega) (by omega)
        have := Nat.mul_lt_mul_of_pos_left h4lt hpos
        linarith
      omega

/-- Density-1 Quadratic 2-adic Upper Bound for `i = 3`:
    If `¬ Erdos699Holds n 3 j` (with `3 < j ≤ n / 2`), then
    `4 * (n - 1) ≤ 9 * 2 ^ (2 * n.factorization 2)`.
    Equivalently, whenever `9 * 2 ^ (2 * v₂(n)) < 4 * (n - 1)`, Erdős #699 holds for `i = 3`! -/
theorem erdos_699_i3_quadratic_2adic_bound {n j : ℕ}
    (hij : 3 < j) (hjn : 2 * j ≤ n) (hno : ¬ Erdos699Holds n 3 j) :
    4 * (n - 1) ≤ 9 * 2 ^ (2 * n.factorization 2) := by
  have h16 : 16 ∣ n := by
    by_contra h
    exact hno (erdos_699_i3_of_not_dvd16 hij hjn h)
  have hnm1_odd : (n - 1) % 2 = 1 := by omega
  have h2_nm1 : (n - 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by omega)
  have hR_dvd : R3 n ∣ j := R3_n_dvd_j hij hjn hno
  rcases hR_dvd with ⟨t, ht⟩
  have hD1_bound : 4 * R3 (n - 1) ≤ (S3 n) ^ 2 :=
    master_D1_quadratic_bound le_rfl hij hjn (S3_mul_R3 n).symm (by rw [ht, mul_comm])
      (Nat.div_dvd_of_dvd (S3_dvd (n - 1)))
      (fun p hp hpR => R3_prime_props (by omega) (by omega : 1 < 3) hp hpR) hno
  have hS3_nm1 : S3 (n - 1) = if (n - 1).factorization 3 = 1 then 3 else 1 := by
    unfold S3; rw [h2_nm1, pow_zero, one_mul]
  have hSR_nm1 : S3 (n - 1) * R3 (n - 1) = n - 1 := S3_mul_R3 (n - 1)
  have hpow : (2 ^ n.factorization 2) ^ 2 = 2 ^ (2 * n.factorization 2) := by
    rw [← pow_mul, mul_comm]
  unfold S3 at hD1_bound
  split_ifs at hD1_bound with h3n
  · -- 3 || n => ¬ 3 ∣ n - 1 => S3 (n - 1) = 1 => R3 (n - 1) = n - 1
    have h3_dvd_n : 3 ∣ n := by
      have := Nat.ordProj_dvd n 3; rwa [h3n, pow_one] at this
    have h3f_nm1 : (n - 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [h3f_nm1] at hS3_nm1
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte] at hS3_nm1
    rw [hS3_nm1, one_mul] at hSR_nm1
    rw [hSR_nm1] at hD1_bound
    calc 4 * (n - 1) ≤ (2 ^ n.factorization 2 * 3) ^ 2 := hD1_bound
      _ = 9 * (2 ^ n.factorization 2) ^ 2 := by ring
      _ = 9 * 2 ^ (2 * n.factorization 2) := by rw [hpow]
  · -- S3 n = 2 ^ a, and n - 1 ≤ 3 * R3 (n - 1)
    rw [mul_one] at hD1_bound
    have hS3_le : S3 (n - 1) ≤ 3 := by rw [hS3_nm1]; split_ifs <;> omega
    have hle_nm1 : n - 1 ≤ 3 * R3 (n - 1) := by
      rw [← hSR_nm1]; exact Nat.mul_le_mul_right _ hS3_le
    calc 4 * (n - 1) ≤ 3 * (4 * R3 (n - 1)) := by omega
      _ ≤ 3 * (2 ^ n.factorization 2) ^ 2 := Nat.mul_le_mul_left 3 hD1_bound
      _ ≤ 9 * (2 ^ n.factorization 2) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 9 * 2 ^ (2 * n.factorization 2) := by rw [hpow]

/-! ### Section 7: `i = 4` Coprime-6 Closure & Master 3-Smooth Bound -/

/-- 3-smooth part `S4 m = 2^(v₂(m)) * 3^(v₃(m))` and 5-rough part `R4 m = m / S4 m`. -/
def S4 (m : ℕ) : ℕ := 2 ^ m.factorization 2 * 3 ^ m.factorization 3
def R4 (m : ℕ) : ℕ := m / S4 m

private lemma S4_dvd (m : ℕ) : S4 m ∣ m := by
  unfold S4
  have hcop : Nat.Coprime (2 ^ m.factorization 2) (3 ^ m.factorization 3) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m 2) (Nat.ordProj_dvd m 3)

private lemma S4_mul_R4 (m : ℕ) : S4 m * R4 m = m :=
  Nat.mul_div_cancel' (S4_dvd m)

private lemma R4_prime_ge5 {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpR : p ∣ R4 m) :
    5 ≤ p := by
  have hne2 : p ≠ 2 := by
    rintro rfl
    have h2S : 2 ^ m.factorization 2 ∣ S4 m := dvd_mul_right _ _
    have h2mul : 2 ^ (m.factorization 2 + 1) ∣ m := by
      rw [pow_succ, ← S4_mul_R4 m]
      exact mul_dvd_mul h2S hpR
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp h2mul
    omega
  have hne3 : p ≠ 3 := by
    rintro rfl
    have h3S : 3 ^ m.factorization 3 ∣ S4 m := dvd_mul_left _ _
    have h3mul : 3 ^ (m.factorization 3 + 1) ∣ m := by
      rw [pow_succ, ← S4_mul_R4 m]
      exact mul_dvd_mul h3S hpR
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp h3mul
    omega
  have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  have := hp.two_le
  omega

/-- Universal `i = 4`, `gcd(n, 6) = 1` closure. -/
theorem erdos_699_i4_coprime6 {n j : ℕ}
    (hij : 4 < j) (hjn : 2 * j ≤ n) (hcop6 : Nat.Coprime n 6) :
    Erdos699Holds n 4 j := by
  refine erdos_699_of_rough_n (by omega) hij hjn ?_
  intro p hp hpn
  have hne2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ Nat.gcd n 6 := Nat.dvd_gcd hpn (by decide)
    rw [hcop6.gcd_eq_one] at this; omega
  have hne3 : p ≠ 3 := by
    rintro rfl
    have : 3 ∣ Nat.gcd n 6 := Nat.dvd_gcd hpn (by decide)
    rw [hcop6.gcd_eq_one] at this; omega
  have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  have := hp.two_le
  omega

/-- Density-1 Master 3-Smooth Quadratic Bound for `i = 4`:
    If `¬ Erdos699Holds n 4 j` (with `4 < j ≤ n / 2`), then
    `4 * (n - 1) ≤ (S4 n) ^ 2 * S4 (n - 1)`. -/
theorem erdos_699_i4_smooth_bound {n j : ℕ}
    (hij : 4 < j) (hjn : 2 * j ≤ n) (hno : ¬ Erdos699Holds n 4 j) :
    4 * (n - 1) ≤ (S4 n) ^ 2 * S4 (n - 1) := by
  have hj_pos : 0 < j := by omega
  have hn_pos : 0 < n := by omega
  have hR_pos : 0 < R4 n := by
    have := S4_mul_R4 n
    by_contra h0; have : R4 n = 0 := by omega; rw [this, mul_zero] at this; omega
  have hR_dvd_j : R4 n ∣ j := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hR_pos) (Nat.ne_of_gt hj_pos)]
    intro p
    by_cases hfp : (R4 n).factorization p = 0
    · rw [hfp]; exact Nat.zero_le _
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hpR : p ∣ R4 n := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
      have hp5 : 5 ≤ p := R4_prime_ge5 hn_pos hp hpR
      have hpn : p ∣ n := dvd_trans hpR (Nat.div_dvd_of_dvd (S4_dvd n))
      have hpi : p ∣ n.choose 4 :=
        prime_dvd_choose_of_gt (by omega) (by omega : 0 < 4) hp (by omega) (by simpa using hpn)
      have hpe : p ^ (R4 n).factorization p ∣ n :=
        dvd_trans (Nat.ordProj_dvd (R4 n) p) (Nat.div_dvd_of_dvd (S4_dvd n))
      have hpe_j : p ^ (R4 n).factorization p ∣ j :=
        prime_pow_dvd_j_of_dvd_n (by omega) hp (by omega) (Nat.pos_of_ne_zero hfp) hpi hpe hno
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hj_pos)).mp hpe_j
  rcases hR_dvd_j with ⟨t, ht⟩
  have hD1_bound : 4 * R4 (n - 1) ≤ (S4 n) ^ 2 :=
    master_D1_quadratic_bound (by omega) hij hjn (S4_mul_R4 n).symm (by rw [ht, mul_comm])
      (Nat.div_dvd_of_dvd (S4_dvd (n - 1)))
      (fun p hp hpR => by
        have hp5 : 5 ≤ p := R4_prime_ge5 (by omega) hp hpR
        have hpnm1 : p ∣ n - 1 := dvd_trans hpR (Nat.div_dvd_of_dvd (S4_dvd (n - 1)))
        exact ⟨by omega, prime_dvd_choose_of_gt (by omega) (by omega : 1 < 4) hp (by omega) hpnm1⟩)
      hno
  calc 4 * (n - 1)
      = 4 * (S4 (n - 1) * R4 (n - 1)) := by rw [S4_mul_R4 (n - 1)]
    _ = (4 * R4 (n - 1)) * S4 (n - 1) := by ring
    _ ≤ (S4 n) ^ 2 * S4 (n - 1) := Nat.mul_le_mul_right _ hD1_bound

end Erdos699Wave10

#print axioms Erdos699Wave10.erdos_699_prime_gt_j
#print axioms Erdos699Wave10.kummer_mod_le_of_not_dvd_choose
#print axioms Erdos699Wave10.prime_pow_dvd_j_of_dvd_n
#print axioms Erdos699Wave10.prime_pow_mod_le_of_dvd_sub
#print axioms Erdos699Wave10.erdos_699_of_rough_n
#print axioms Erdos699Wave10.erdos_699_of_twice_rough_n
#print axioms Erdos699Wave10.master_D1_dvd_t_mul_sub
#print axioms Erdos699Wave10.master_D1_quadratic_bound
#print axioms Erdos699Wave10.erdos_699_i3_odd
#print axioms Erdos699Wave10.erdos_699_i3_mod4_eq2
#print axioms Erdos699Wave10.erdos_699_i3_of_not_dvd16
#print axioms Erdos699Wave10.erdos_699_i3_quadratic_2adic_bound
#print axioms Erdos699Wave10.erdos_699_i4_coprime6
#print axioms Erdos699Wave10.erdos_699_i4_smooth_bound
