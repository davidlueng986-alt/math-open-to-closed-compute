import Mathlib

/-!
# Binary Goldbach Counterexample & Obstruction Analysis (GOLDBACH-BINARY / JSP-000008)

This file formalizes four unconditional structural pillars governing potential counterexamples
and proof obstructions for the Binary (Strong) Goldbach Conjecture:

1. **CRT / Covering-System Impossibility**: Exact evaluation and CRT multiplicativity of the
   local Goldbach survivor count `phi2 N M`, proving `0 < phi2 N M` for every even `N` and every
   modulus `M ≥ 1` (and `phi2 N M = 0` for odd `N`, even `M`).
2. **Unconditional Singular-Series Telescoping Bound**: Every finite partial product of the
   Goldbach singular series over any finite set `S` of odd primes is strictly greater than `1`.
3. **Landau–Siegel Local `(-1, -1)` Annihilation & Jacobsthal Classification**: Exact closed-form
   character sum `4 * S_{-,-}(N; p) = p - 2 + 2 χ_p(N) - χ_p(-1)` for `p ∤ N`, universal
   positivity for `p ≥ 7` with `p ∤ N`, exact annihilation for `p ∣ N` with `p ≡ 3 (mod 4)`,
   exact doubling for `p ∣ N` with `p ≡ 1 (mod 4)`, composite **real** quadratic annihilation
   (`q = 3p`, `p ≡ 3 (mod 4)`, `p ∣ N`, `3 ∤ N`), and exact 2-adic mod-4 and mod-8 character sums.
4. **Discrete Liouville Parity-Barrier Obstruction**: Any weight supported on Liouville-antisymmetric
   pairs `λ(a) λ(N - a) = -1` assigns identically zero mass to all Goldbach prime pairs.
-/

open scoped BigOperators

namespace GoldbachObstructions

/-! ## Pillar 1: CRT Local Goldbach Factor `phi2` & Covering-System Impossibility -/

/-- The finite set of residue classes `a mod M` such that both `a` and `N - a` are units. -/
noncomputable def goldbachResidues (N M : ℕ) [NeZero M] : Finset (ZMod M) :=
  Finset.univ.filter (fun a : ZMod M => IsUnit a ∧ IsUnit ((N : ZMod M) - a))

/-- The exact count `Φ₂(N; M)` of Goldbach-admissible residue classes modulo `M`. -/
noncomputable def phi2 (N M : ℕ) [NeZero M] : ℕ :=
  (goldbachResidues N M).card

theorem phi2_prime_dvd (p N : ℕ) [Fact p.Prime] (h : p ∣ N) : phi2 N p = p - 1 := by
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr h
  have hset : goldbachResidues N p = Finset.univ.erase (0 : ZMod p) := by
    ext a
    simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, hN0, zero_sub, isUnit_neg, and_self, isUnit_iff_ne_zero]
  rw [phi2, hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

theorem phi2_prime_not_dvd (p N : ℕ) [Fact p.Prime] (h : ¬ p ∣ N) : phi2 N p = p - 2 := by
  have hN0 : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp h
  have hset : goldbachResidues N p = (Finset.univ.erase (0 : ZMod p)).erase (N : ZMod p) := by
    ext a
    simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, isUnit_iff_ne_zero, sub_ne_zero]
    constructor
    · rintro ⟨ha0, hNa⟩
      exact ⟨Ne.symm hNa, ha0⟩
    · rintro ⟨hNa, ha0⟩
      exact ⟨ha0, Ne.symm hNa⟩
  rw [phi2, hset]
  have hmem : (N : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨hN0, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]
  omega

theorem phi2_mul_coprime (N m n : ℕ) [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) :
    phi2 N (m * n) = phi2 N m * phi2 N n := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  rw [phi2, phi2, phi2, ← Finset.card_product]
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_product, goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : IsUnit (e a) := (RingEquiv.isUnit_iff e).mpr ha.1
    have h2 : IsUnit (e ((N : ZMod (m * n)) - a)) := (RingEquiv.isUnit_iff e).mpr ha.2
    rw [map_sub, map_natCast] at h2
    rw [Prod.isUnit_iff] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · intro a₁ _ a₂ _ h
    exact e.injective h
  · intro b hb
    simp only [Finset.mem_product, goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : IsUnit (e (e.symm b)) := by
      rw [e.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨hb.1.1, hb.2.1⟩
    have h2 : IsUnit (e ((N : ZMod (m * n)) - e.symm b)) := by
      rw [map_sub, map_natCast, e.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨hb.1.2, hb.2.2⟩
    exact ⟨(RingEquiv.isUnit_iff e).mp h1, (RingEquiv.isUnit_iff e).mp h2⟩

private lemma isUnit_zmod_prime_pow_of_ne_zero {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) (hx : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right k ?_
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  apply hx
  have hcast : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x = (x.val : ZMod p) := by
    have hxval : (x.val : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
    conv_lhs => rw [← hxval]
    exact map_natCast _ _
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact hdvd

theorem phi2_prime_pow_pos_of_even (N p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hN : Even N) :
    0 < phi2 N (p ^ k) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpos_p : 0 < phi2 N p := by
    by_cases hdiv : p ∣ N
    · rw [phi2_prime_dvd p N hdiv]
      exact Nat.sub_pos_of_lt hp.one_lt
    · have hp3 : 3 ≤ p := by
        have h2 : p ≠ 2 := by
          intro h2
          subst h2
          exact hdiv (even_iff_two_dvd.mp hN)
        have := hp.two_le
        omega
      rw [phi2_prime_not_dvd p N hdiv]
      omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos_p
  simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and,
    isUnit_iff_ne_zero] at hb
  let f := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  refine Finset.card_pos.mpr ⟨(b.val : ZMod (p ^ k)), ?_⟩
  simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfa : f (b.val : ZMod (p ^ k)) = b := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨isUnit_zmod_prime_pow_of_ne_zero hk _ ?_, isUnit_zmod_prime_pow_of_ne_zero hk _ ?_⟩
  · rw [hfa]; exact hb.1
  · rw [map_sub, map_natCast, hfa]; exact hb.2

/-- **CRT / Covering-System Impossibility**: For every even `N` and every modulus `M ≥ 1`,
there exists at least one Goldbach-admissible residue class modulo `M`. -/
theorem phi2_pos_of_even (N M : ℕ) [NeZero M] (hN : Even N) : 0 < phi2 N M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1
      refine Finset.card_pos.mpr ⟨(1 : ZMod 1), ?_⟩
      simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : (N : ZMod 1) - 1 = 1 := Subsingleton.elim _ _
      rw [hsub]
      exact ⟨isUnit_one, isUnit_one⟩
    · have hM2 : 2 ≤ M := by omega
      let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      haveI : Fact p.Prime := ⟨hp⟩
      let k := M.factorization p
      have hk : 1 ≤ k := by
        have hdvd : p ∣ M := Nat.minFac_dvd M
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
          ((Nat.Prime.mem_factorization_iff (by omega)).mpr ⟨hp, hdvd⟩))
      have hpk_dvd : p ^ k ∣ M := Nat.ordProj_dvd M p
      let m := M / p ^ k
      have hm_eq : p ^ k * m = M := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndvd : ¬ p ∣ m := by
          intro hpm
          have : p ^ (k + 1) ∣ M := by
            rw [← hm_eq, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpm
          have hle := Nat.Prime.pow_dvd_iff_le_factorization hp (by omega : M ≠ 0) |>.mp this
          omega
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd |>.pow_left k
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_zero : m = 0 := by omega
        rw [hm_zero, mul_zero] at hm_eq
        omega
      haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      haveI : NeZero m := ⟨by omega⟩
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < M := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = M := hm_eq
      have h1 : 0 < phi2 N (p ^ k) := phi2_prime_pow_pos_of_even N p k hk hN
      have h2 : 0 < phi2 N m := ih m hm_lt hm_pos
      have hmul : phi2 N (p ^ k * m) = phi2 N (p ^ k) * phi2 N m := phi2_mul_coprime N (p ^ k) m hcop
      have hrewrite : phi2 N M = phi2 N (p ^ k * m) := by
        congr 1
        exact hm_eq.symm
      rw [hrewrite, hmul]
      exact Nat.mul_pos h1 h2

/-- Evenness of `N` is the unique local congruence obstruction: for odd `N` and even `M`, `Φ₂(N; M) = 0`. -/
theorem phi2_zero_of_odd_even (N M : ℕ) [NeZero M] (hN : Odd N) (hM : Even M) :
    phi2 N M = 0 := by
  rw [phi2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  simp only [goldbachResidues, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  let f := ZMod.castHom (even_iff_two_dvd.mp hM) (ZMod 2)
  have h1 : IsUnit (f a) := ha.1.map f
  have h2 : IsUnit (f ((N : ZMod M) - a)) := ha.2.map f
  rw [map_sub, map_natCast] at h2
  have hN2 : (N : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hN
    subst ht
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul, zero_add]
  rw [hN2] at h2
  have hfa : f a = 1 := by
    have : f a = 0 ∨ f a = 1 := by fin_cases (f a) <;> simp
    rcases this with h0 | h1'
    · rw [h0] at h1
      exact absurd h1 not_isUnit_zero
    · exact h1'
  rw [hfa, sub_self] at h2
  exact not_isUnit_zero h2

/-! ## Pillar 2: Unconditional Singular-Series Telescoping Lower Bound (`S_S(N) > 1`) -/

/-- The finite partial product of the Goldbach singular series over a finite set `S` of odd primes. -/
noncomputable def singularSeriesPartial (N : ℕ) (S : Finset ℕ) : ℝ :=
  2 * (∏ p ∈ S.filter (· ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2))

theorem telescoping_prod_Icc (m : ℕ) (hm : 2 ≤ m) :
    ∏ k ∈ Finset.Icc 2 m, (1 - 1 / (k : ℝ) ^ 2) = ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton]
    norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **Unconditional Singular-Series Positivity**: For every `N` and every finite set `S` of odd primes,
the Goldbach singular-series partial product satisfies `singularSeriesPartial N S > 1`. -/
theorem singularSeriesPartial_gt_one (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    1 < singularSeriesPartial N S := by
  unfold singularSeriesPartial
  have hfirst : 1 ≤ ∏ p ∈ S.filter (· ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod ?_
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p (Finset.mem_of_mem_filter p hp)).2
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2)]
    linarith
  let M : ℕ := max 2 (S.sup id)
  have hM2 : 2 ≤ M := le_max_left _ _
  let T : Finset ℕ := S.image (fun p => p - 1)
  have hsub : T ⊆ Finset.Icc 2 M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hpS, rfl⟩
    have hp3 : 3 ≤ p := (hS p hpS).2
    have hple : p ≤ S.sup id := Finset.le_sup (f := id) hpS
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    exact le_trans (Nat.sub_le p 1) (le_trans hple (le_max_right _ _))
  have hprod_eq : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ k ∈ T, (1 - 1 / (k : ℝ) ^ 2) := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl ?_
      intro p hp
      have hp1 : 1 ≤ p := by have := (hS p hp).2; omega
      rw [Nat.cast_sub hp1, Nat.cast_one]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (hS p₁ hp₁).2
      have h2 := (hS p₂ hp₂).2
      omega
  have hfactor_nonneg : ∀ k ∈ Finset.Icc 2 M, 0 ≤ 1 - 1 / (k : ℝ) ^ 2 := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hdiv : 1 / (k : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
    linarith
  have hfactor_le_one : ∀ k ∈ Finset.Icc 2 M, 1 - 1 / (k : ℝ) ^ 2 ≤ 1 := by
    intro k hk
    have : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  have hT_ge : ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) ≤ ∏ k ∈ T, (1 - 1 / (k : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hsub]
    have hsdiff_le : ∏ k ∈ Finset.Icc 2 M \ T, (1 - 1 / (k : ℝ) ^ 2) ≤ 1 :=
      Finset.prod_le_one (fun k hk => hfactor_nonneg k (Finset.mem_sdiff.mp hk).1)
        (fun k hk => hfactor_le_one k (Finset.mem_sdiff.mp hk).1)
    have hT_nonneg : 0 ≤ ∏ k ∈ T, (1 - 1 / (k : ℝ) ^ 2) :=
      Finset.prod_nonneg (fun k hk => hfactor_nonneg k (hsub hk))
    nlinarith
  have htele : (1 : ℝ) / 2 < ∏ k ∈ Finset.Icc 2 M, (1 - 1 / (k : ℝ) ^ 2) := by
    rw [telescoping_prod_Icc M hM2]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    linarith
  have hsecond : (1 : ℝ) / 2 < ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [hprod_eq]
    exact lt_of_lt_of_le htele hT_ge
  nlinarith

/-! ## Pillar 3: Landau–Siegel Local `(-1, -1)` Annihilation & Jacobsthal Classification -/

/-- Exact count `S_{-,-}(N; p)` of residues `a mod p` with `χ_p(a) = -1` and `χ_p(N - a) = -1`. -/
noncomputable def siegelMinusMinus (N p : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ.filter (fun a : ZMod p =>
    quadraticChar (ZMod p) a = -1 ∧ quadraticChar (ZMod p) ((N : ZMod p) - a) = -1)).card

private lemma quadraticChar_neg_one_of_mod4_eq_3 {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rw [quadraticChar_neg_one hp2, ZMod.card p]
  simp [hp3]

private lemma quadraticChar_neg_one_of_mod4_eq_1 {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1) = 1 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rw [quadraticChar_neg_one hp2, ZMod.card p]
  simp [hp1]

/-- **Prime Odd-Character Annihilation**: If `p ≡ 3 (mod 4)` and `p ∣ N`, then `χ_p(N - a) = -χ_p(a)`
for all `a`, so `S_{-,-}(N; p) = 0`. -/
theorem siegel_annihilation_prime_dvd_mod3 (p N : ℕ) [Fact p.Prime]
    (hp3 : p % 4 = 3) (hdiv : p ∣ N) : siegelMinusMinus N p = 0 := by
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdiv
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := quadraticChar_neg_one_of_mod4_eq_3 hp3
  rw [siegelMinusMinus, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hN0, zero_sub] at ha
  have hmul : quadraticChar (ZMod p) (-a) = -quadraticChar (ZMod p) a := by
    rw [show -a = (-1) * a by ring, map_mul, hneg1]
    ring
  rw [hmul, ha.1] at ha
  norm_num at ha

/-- **Prime Even-Character Doubling**: If `p ≡ 1 (mod 4)` and `p ∣ N`, then `2 * S_{-,-}(N; p) = p - 1`. -/
theorem siegel_doubling_prime_dvd_mod1 (p N : ℕ) [Fact p.Prime]
    (hp1 : p % 4 = 1) (hdiv : p ∣ N) : 2 * siegelMinusMinus N p = p - 1 := by
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdiv
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 := quadraticChar_neg_one_of_mod4_eq_1 hp1
  have hp2 : p ≠ 2 := by omega
  have hset : Finset.univ.filter (fun a : ZMod p =>
      quadraticChar (ZMod p) a = -1 ∧ quadraticChar (ZMod p) ((N : ZMod p) - a) = -1) =
      Finset.univ.filter (fun a : ZMod p => quadraticChar (ZMod p) a = -1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hN0, zero_sub]
    have hmul : quadraticChar (ZMod p) (-a) = quadraticChar (ZMod p) a := by
      rw [show -a = (-1) * a by ring, map_mul, hneg1, one_mul]
    rw [hmul, and_self]
  rw [siegelMinusMinus, hset]
  have hsum0 : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := by
    refine MulChar.sum_eq_zero_of_ne_one ?_
    exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hsplit : ∑ a ∈ Finset.univ.erase (0 : ZMod p), (1 - quadraticChar (ZMod p) a) =
      2 * ((Finset.univ.filter (fun a : ZMod p => quadraticChar (ZMod p) a = -1)).card : ℤ) := by
    have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
        1 - quadraticChar (ZMod p) a =
          if quadraticChar (ZMod p) a = -1 then (2 : ℤ) else 0 := by
      intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      rcases quadraticChar_dichotomy a with h0 | h1 | hm1
      · exact absurd ((quadraticChar_eq_zero_iff).mp h0) ha0
      · simp [h1]
      · simp [hm1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, smul_eq_mul]
    have hfilt : (Finset.univ.erase (0 : ZMod p)).filter (fun a : ZMod p => quadraticChar (ZMod p) a = -1) =
        Finset.univ.filter (fun a : ZMod p => quadraticChar (ZMod p) a = -1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        intro h0
        rw [h0, map_zero] at h
        norm_num at h
    rw [hfilt, mul_comm]
  have hsum_erase : ∑ a ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) a = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun a : ZMod p => quadraticChar (ZMod p) a) (Finset.mem_univ 0)
    rw [map_zero, zero_add, hsum0] at this
    exact this
  have hcalc : (2 : ℤ) * ((Finset.univ.filter (fun a : ZMod p => quadraticChar (ZMod p) a = -1)).card : ℤ) =
      (p : ℤ) - 1 := by
    rw [← hsplit, Finset.sum_sub_distrib, hsum_erase, sub_zero, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hp1' : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    omega
  omega

/-- **Jacobsthal Goldbach Character Sum**: For any odd prime `p` and `p ∤ N`,
`∑_{a mod p} χ_p(a) χ_p(N - a) = -χ_p(-1)`. -/
theorem jacobsthal_goldbach_sum (p N : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hndiv : ¬ p ∣ N) :
    ∑ a : ZMod p, quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a) =
      -quadraticChar (ZMod p) (-1) := by
  have hN0 : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp hndiv
  let S : Finset (ZMod p) := (Finset.univ.erase 0).erase (N : ZMod p)
  let T : Finset (ZMod p) := (Finset.univ.erase 0).erase (-1 : ZMod p)
  have hS : ∑ a : ZMod p, quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a) =
      ∑ a ∈ S, quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro a _ haS
    by_cases h0 : a = 0
    · simp [h0]
    · have hN : a = (N : ZMod p) := by
        by_contra hne
        exact haS (Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩)
      simp [hN]
  rw [hS]
  have hbij : ∑ a ∈ S, quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a) =
      ∑ t ∈ T, quadraticChar (ZMod p) t := by
    refine Finset.sum_bij (fun a _ => ((N : ZMod p) - a) * a⁻¹) ?_ ?_ ?_ ?_
    · intro a ha
      have haN : a ≠ (N : ZMod p) := (Finset.mem_erase.mp ha).1
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro hneg1
        have h1 : (N : ZMod p) - a = -a := by
          have := congrArg (· * a) hneg1
          simp only [inv_mul_cancel_right₀ ha0, neg_one_mul] at this
          exact this
        exact hN0 (by linear_combination h1)
      · exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm haN)) (inv_ne_zero ha0)
    · intro a₁ ha₁ a₂ ha₂ heq
      have ha₁0 : a₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1
      have ha₂0 : a₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1
      have h1 : (N : ZMod p) * a₁⁻¹ = (N : ZMod p) * a₂⁻¹ := by
        have hsub : (N : ZMod p) * a₁⁻¹ - 1 = (N : ZMod p) * a₂⁻¹ - 1 := by
          calc (N : ZMod p) * a₁⁻¹ - 1 = ((N : ZMod p) - a₁) * a₁⁻¹ := by
                rw [sub_mul, mul_inv_cancel₀ ha₁0]
            _ = ((N : ZMod p) - a₂) * a₂⁻¹ := heq
            _ = (N : ZMod p) * a₂⁻¹ - 1 := by rw [sub_mul, mul_inv_cancel₀ ha₂0]
        exact sub_left_inj.mp hsub
      exact inv_injective (mul_left_cancel₀ hN0 h1)
    · intro t ht
      have htm1 : t ≠ -1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have h1t : (1 : ZMod p) + t ≠ 0 := by
        intro h
        exact htm1 (by linear_combination h)
      let a : ZMod p := (N : ZMod p) * (1 + t)⁻¹
      have ha0 : a ≠ 0 := mul_ne_zero hN0 (inv_ne_zero h1t)
      have haN : a ≠ (N : ZMod p) := by
        intro h
        have hinv : (1 + t)⁻¹ = 1 := mul_left_cancel₀ hN0 (by simpa [a] using h)
        have : 1 + t = 1 := inv_injective (by simpa using hinv)
        exact ht0 (by linear_combination this)
      refine ⟨a, Finset.mem_erase.mpr ⟨haN, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩, ?_⟩
      dsimp only [a]
      field_simp [hN0, h1t]
      ring
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      rw [← map_mul]
      have hsq : a * ((N : ZMod p) - a) = (a * a) * (((N : ZMod p) - a) * a⁻¹) := by
        field_simp [ha0]
      rw [hsq, map_mul, quadraticChar_sq_eq_one ha0, one_mul]
  rw [hbij]
  have hsum0 : ∑ t : ZMod p, quadraticChar (ZMod p) t = 0 :=
    MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))
  have hm1_ne0 : (-1 : ZMod p) ≠ 0 := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by linear_combination -h
    exact one_ne_zero h10
  have hmemT : (-1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨hm1_ne0, Finset.mem_univ _⟩
  have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
    (fun t : ZMod p => quadraticChar (ZMod p) t) hmemT
  have h2 := Finset.add_sum_erase Finset.univ
    (fun t : ZMod p => quadraticChar (ZMod p) t) (Finset.mem_univ (0 : ZMod p))
  rw [map_zero, zero_add, hsum0] at h2
  rw [h2] at h1
  linarith

/-- **Exact Closed-Form Siegel-Zero Local Formula**: For any odd prime `p` with `p ∤ N`,
`4 * S_{-,-}(N; p) = p - 2 + 2 χ_p(N) - χ_p(-1)`. -/
theorem siegel_exact_formula_not_dvd (p N : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hndiv : ¬ p ∣ N) :
    (4 * siegelMinusMinus N p : ℤ) =
      (p : ℤ) - 2 + 2 * quadraticChar (ZMod p) (N : ZMod p) - quadraticChar (ZMod p) (-1) := by
  have hN0 : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp hndiv
  let S : Finset (ZMod p) := (Finset.univ.erase 0).erase (N : ZMod p)
  have hcardS : (S.card : ℤ) = (p : ℤ) - 2 := by
    have hmem : (N : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨hN0, Finset.mem_univ _⟩
    have hc : S.card = p - 2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      omega
    have hp2' : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hlhs : ∑ a ∈ S, (1 - quadraticChar (ZMod p) a) * (1 - quadraticChar (ZMod p) ((N : ZMod p) - a)) =
      (4 * siegelMinusMinus N p : ℤ) := by
    have hterm : ∀ a ∈ S,
        (1 - quadraticChar (ZMod p) a) * (1 - quadraticChar (ZMod p) ((N : ZMod p) - a)) =
          if (quadraticChar (ZMod p) a = -1 ∧ quadraticChar (ZMod p) ((N : ZMod p) - a) = -1)
          then (4 : ℤ) else 0 := by
      intro a ha
      have haN : a ≠ (N : ZMod p) := (Finset.mem_erase.mp ha).1
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hNa0 : (N : ZMod p) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haN)
      rcases quadraticChar_dichotomy a with h0 | h1 | hm1
      · exact absurd ((quadraticChar_eq_zero_iff).mp h0) ha0
      · simp [h1]
      · rcases quadraticChar_dichotomy ((N : ZMod p) - a) with h0' | h1' | hm1'
        · exact absurd ((quadraticChar_eq_zero_iff).mp h0') hNa0
        · simp [hm1, h1']
        · simp [hm1, hm1']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, smul_eq_mul]
    have hfilt : S.filter (fun a : ZMod p =>
        quadraticChar (ZMod p) a = -1 ∧ quadraticChar (ZMod p) ((N : ZMod p) - a) = -1) =
        Finset.univ.filter (fun a : ZMod p =>
        quadraticChar (ZMod p) a = -1 ∧ quadraticChar (ZMod p) ((N : ZMod p) - a) = -1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_erase, and_true]
      constructor
      · exact fun h => h.2
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, ?_⟩, h1, h2⟩
        · intro hEq; rw [hEq, sub_self, map_zero] at h2; norm_num at h2
        · intro hEq; rw [hEq, map_zero] at h1; norm_num at h1
    rw [hfilt, siegelMinusMinus]
    push_cast
    ring
  have hsum0 : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 :=
    MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))
  have hsum_a : ∑ a ∈ S, quadraticChar (ZMod p) a = -quadraticChar (ZMod p) (N : ZMod p) := by
    have hmem : (N : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨hN0, Finset.mem_univ _⟩
    have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
      (fun a : ZMod p => quadraticChar (ZMod p) a) hmem
    have h2 := Finset.add_sum_erase Finset.univ
      (fun a : ZMod p => quadraticChar (ZMod p) a) (Finset.mem_univ (0 : ZMod p))
    rw [map_zero, zero_add, hsum0] at h2
    rw [h2] at h1
    linarith
  have hsum_Na : ∑ a ∈ S, quadraticChar (ZMod p) ((N : ZMod p) - a) =
      -quadraticChar (ZMod p) (N : ZMod p) := by
    have hbij : ∑ a ∈ S, quadraticChar (ZMod p) ((N : ZMod p) - a) =
        ∑ b ∈ S, quadraticChar (ZMod p) b := by
      refine Finset.sum_bij (fun a _ => (N : ZMod p) - a) ?_ ?_ ?_ ?_
      · intro a ha
        have haN : a ≠ (N : ZMod p) := (Finset.mem_erase.mp ha).1
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm haN), Finset.mem_univ _⟩⟩
        intro hEq
        exact ha0 (by linear_combination -hEq)
      · intro a₁ _ a₂ _ hEq; linear_combination -hEq
      · intro b hb
        have hbN : b ≠ (N : ZMod p) := (Finset.mem_erase.mp hb).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        refine ⟨(N : ZMod p) - b, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hbN), Finset.mem_univ _⟩⟩, by ring⟩
        intro hEq
        exact hb0 (by linear_combination -hEq)
      · intro _ _; rfl
    rw [hbij, hsum_a]
  have hsum_prod : ∑ a ∈ S, quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a) =
      -quadraticChar (ZMod p) (-1) := by
    rw [← jacobsthal_goldbach_sum p N hp2 hndiv]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro a _ haS
    by_cases h0 : a = 0
    · simp [h0]
    · have hN : a = (N : ZMod p) := by
        by_contra hne
        exact haS (Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩)
      simp [hN]
  have hexpand : ∑ a ∈ S, (1 - quadraticChar (ZMod p) a) * (1 - quadraticChar (ZMod p) ((N : ZMod p) - a)) =
      (S.card : ℤ) - (∑ a ∈ S, quadraticChar (ZMod p) a) -
      (∑ a ∈ S, quadraticChar (ZMod p) ((N : ZMod p) - a)) +
      (∑ a ∈ S, quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a)) := by
    have hpt : ∀ a ∈ S,
        (1 - quadraticChar (ZMod p) a) * (1 - quadraticChar (ZMod p) ((N : ZMod p) - a)) =
          1 - quadraticChar (ZMod p) a - quadraticChar (ZMod p) ((N : ZMod p) - a) +
            quadraticChar (ZMod p) a * quadraticChar (ZMod p) ((N : ZMod p) - a) := by
      intro a _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  linarith

/-- **Universal Positivity for Prime Siegel Conductors `p ≥ 7` Not Dividing `N`**:
Whenever `p ≥ 7` is prime and `p ∤ N`, at least one `(-1, -1)` Goldbach residue class survives. -/
theorem siegel_pos_of_ge_seven_not_dvd (p N : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hndiv : ¬ p ∣ N) :
    0 < siegelMinusMinus N p := by
  have hp2 : p ≠ 2 := by omega
  have hform := siegel_exact_formula_not_dvd p N hp2 hndiv
  have h1 : -1 ≤ quadraticChar (ZMod p) (N : ZMod p) := by
    rcases quadraticChar_dichotomy (N : ZMod p) with h | h | h <;> omega
  have h2 : quadraticChar (ZMod p) (-1) ≤ 1 := by
    rcases quadraticChar_dichotomy (-1 : ZMod p) with h | h | h <;> omega
  omega

/-- **Composite Real-Quadratic Siegel-Zero Annihilation**:
For any prime `p ≡ 3 (mod 4)` with `p ≠ 3`, the composite conductor `q = 3 * p` satisfies `q ≡ 1 (mod 4)`
(an EVEN/real quadratic character with `χ_q(-1) = +1`), yet for EVERY `N` with `p ∣ N` and `3 ∤ N`,
the character `χ_3 · χ_p` is identically antisymmetric (`χ_q(N - a) = -χ_q(a)`) on all Goldbach-admissible
residues `a mod (3 * p)`! -/
theorem composite_real_quadratic_annihilation (p N : ℕ) [Fact p.Prime]
    (hp3 : p % 4 = 3) (hdivp : p ∣ N) (hndiv3 : ¬ 3 ∣ N)
    (a : ZMod (3 * p)) (ha : IsUnit a) (hNa : IsUnit ((N : ZMod (3 * p)) - a)) :
    quadraticChar (ZMod 3) (ZMod.castHom (dvd_mul_right 3 p) (ZMod 3) ((N : ZMod (3 * p)) - a)) *
      quadraticChar (ZMod p) (ZMod.castHom (dvd_mul_left p 3) (ZMod p) ((N : ZMod (3 * p)) - a)) =
    -(quadraticChar (ZMod 3) (ZMod.castHom (dvd_mul_right 3 p) (ZMod 3) a) *
      quadraticChar (ZMod p) (ZMod.castHom (dvd_mul_left p 3) (ZMod p) a)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f3 := ZMod.castHom (dvd_mul_right 3 p) (ZMod 3)
  let fp := ZMod.castHom (dvd_mul_left p 3) (ZMod p)
  -- Mod p: N ≡ 0, so fp(N - a) = -fp(a), and χ_p(-1) = -1 since p ≡ 3 mod 4
  have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdivp
  have hfp_sub : fp ((N : ZMod (3 * p)) - a) = -fp a := by
    rw [map_sub, map_natCast, hNp, zero_sub]
  have hchip : quadraticChar (ZMod p) (fp ((N : ZMod (3 * p)) - a)) = -quadraticChar (ZMod p) (fp a) := by
    rw [hfp_sub, show -fp a = (-1) * fp a by ring, map_mul,
      quadraticChar_neg_one_of_mod4_eq_3 hp3]
    ring
  -- Mod 3: N ≢ 0, and both f3(a) and f3(N - a) are nonzero in ZMod 3, so f3(N - a) = f3(a)!
  have hN3 : (N : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N 3).mp hndiv3
  have ha3 : f3 a ≠ 0 := isUnit_iff_ne_zero.mp (ha.map f3)
  have hNa3 : (N : ZMod 3) - f3 a ≠ 0 := by
    have h := isUnit_iff_ne_zero.mp (hNa.map f3)
    rwa [map_sub, map_natCast] at h
  have hf3_eq : f3 ((N : ZMod (3 * p)) - a) = f3 a := by
    rw [map_sub, map_natCast]
    generalize (N : ZMod 3) = n3 at hN3 hNa3 ⊢
    generalize f3 a = x3 at ha3 hNa3 ⊢
    fin_cases n3 <;> fin_cases x3 <;> simp_all
  rw [hf3_eq, hchip]
  ring

/-- **2-adic Mod-4 Exact Character Sum**: For `χ_{-4}` on odd residues `{1, 3} mod 4`,
`χ_{-4}(N - a) = -χ_{-4}(a)` for `N ≡ 0 (mod 4)` and `+χ_{-4}(a)` for `N ≡ 2 (mod 4)`. -/
def chiNeg4 (a : ZMod 4) : ℤ :=
  if a = 1 then 1 else if a = 3 then -1 else 0

theorem two_adic_mod4_antisymmetry (N : ZMod 4) (hN : N = 0) (a : ZMod 4) (ha : a = 1 ∨ a = 3) :
    chiNeg4 (N - a) = -chiNeg4 a := by
  subst hN
  rcases ha with rfl | rfl <;> decide

theorem two_adic_mod4_symmetry (N : ZMod 4) (hN : N = 2) (a : ZMod 4) (ha : a = 1 ∨ a = 3) :
    chiNeg4 (N - a) = chiNeg4 a := by
  subst hN
  rcases ha with rfl | rfl <;> decide

/-- **2-adic Mod-8 Exact Cancellation**: For `χ_8` on odd residues `{1, 3, 5, 7} mod 8`,
the character sum `∑_{a odd} χ_8(a) χ_8(N - a)` equals `+4` (`N ≡ 0`), `-4` (`N ≡ 4`),
and `0` (`N ≡ 2, 6`), so `N ≡ 2, 6 (mod 8)` can NEVER suffer 2-adic annihilation. -/
def chi8 (a : ZMod 8) : ℤ :=
  if a = 1 ∨ a = 7 then 1 else if a = 3 ∨ a = 5 then -1 else 0

theorem two_adic_mod8_sums :
    (∑ a : ZMod 8, chi8 a * chi8 (0 - a) = 4) ∧
    (∑ a : ZMod 8, chi8 a * chi8 (4 - a) = -4) ∧
    (∑ a : ZMod 8, chi8 a * chi8 (2 - a) = 0) ∧
    (∑ a : ZMod 8, chi8 a * chi8 (6 - a) = 0) := by
  decide

/-! ## Pillar 4: Exact Discrete Liouville Parity-Barrier Obstruction -/

/-- The Liouville function `λ(n) = (-1)^{Ω(n)}`. -/
def liouville (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n.primeFactorsList.length)

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville, Nat.primeFactorsList_prime hp]

/-- Every Goldbach prime pair `(a, b)` satisfies `λ(a) λ(b) = +1`. -/
theorem goldbach_pair_liouville_pos {N a b : ℕ} (_hab : a + b = N) (ha : a.Prime) (hb : b.Prime) :
    liouville a * liouville b = 1 := by
  rw [liouville_prime ha, liouville_prime hb]
  norm_num

/-- **Discrete Parity-Barrier Zero-Prime Obstruction**: Any weight `W` supported on
Liouville-antisymmetric pairs `λ(a) λ(N - a) = -1` assigns identically zero mass to all
Goldbach prime pairs `(a, N - a)`. -/
theorem parity_antisymmetric_weight_zero_goldbach (N : ℕ) (W : ℕ → ℤ)
    (hW : ∀ a < N, liouville a * liouville (N - a) ≠ -1 → W a = 0) :
    ∑ a ∈ (Finset.range N).filter (fun a => a.Prime ∧ (N - a).Prime), W a = 0 := by
  refine Finset.sum_eq_zero ?_
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  refine hW a ha.1 ?_
  have hpos : liouville a * liouville (N - a) = 1 := by
    rw [liouville_prime ha.2.1, liouville_prime ha.2.2]
    norm_num
  omega

end GoldbachObstructions

#print axioms GoldbachObstructions.phi2_prime_dvd
#print axioms GoldbachObstructions.phi2_prime_not_dvd
#print axioms GoldbachObstructions.phi2_mul_coprime
#print axioms GoldbachObstructions.phi2_prime_pow_pos_of_even
#print axioms GoldbachObstructions.phi2_pos_of_even
#print axioms GoldbachObstructions.phi2_zero_of_odd_even
#print axioms GoldbachObstructions.telescoping_prod_Icc
#print axioms GoldbachObstructions.singularSeriesPartial_gt_one
#print axioms GoldbachObstructions.siegel_annihilation_prime_dvd_mod3
#print axioms GoldbachObstructions.siegel_doubling_prime_dvd_mod1
#print axioms GoldbachObstructions.jacobsthal_goldbach_sum
#print axioms GoldbachObstructions.siegel_exact_formula_not_dvd
#print axioms GoldbachObstructions.siegel_pos_of_ge_seven_not_dvd
#print axioms GoldbachObstructions.composite_real_quadratic_annihilation
#print axioms GoldbachObstructions.two_adic_mod4_antisymmetry
#print axioms GoldbachObstructions.two_adic_mod4_symmetry
#print axioms GoldbachObstructions.two_adic_mod8_sums
#print axioms GoldbachObstructions.liouville_prime
#print axioms GoldbachObstructions.goldbach_pair_liouville_pos
#print axioms GoldbachObstructions.parity_antisymmetric_weight_zero_goldbach
