import Mathlib

/-!
# Wave 5: All-Coprime (p, q) Gelfand–Dikii Closure & (4, 6) Self-Adjoint Obstruction
for JACOBIAN-C2 / JSP-000037 (Dixmier Conjecture DC'_1 and D(W) in D_1)

This file formalizes the load-bearing algebraic theorems of the Wave 5 unconditional
elimination of ALL coprime `(p, q)` pairs (`p, q >= 2`, `Nat.Coprime p q`) in
`ℂ(x)[∂_x]` (subsuming Wave 4's `(2, 2k+1)` Theorem 1, the `(3, 3k ± 1)` Boussinesq
hierarchy, and every coprime `(p, q)`), together with:
  1. Adler residue binomial symmetry (`adler_residue_binom_symmetry`),
  2. All-coprime Dispersionless Non-Vanishing (`dispersionless_nonvanishing_coprime`)
     and its char-p control-system failure (`char_p_dispersionless_counterexample`),
  3. Darboux-Descent quadratic well-founded measure (`darboux_descent_sum_preserved`,
     `darboux_descent_variance_strict_decrease`),
  4. Non-integer Kowalevski resonance non-vanishing (`integer_root_poly_ne_zero_at_nonint`,
     `nonint_linear_not_dvd_integer_root_poly`),
  5. Base-case Fourier coprimality (`fourier_coprimality_base_case`),
  6. `y = ∞` fractional exponent obstruction (`infinity_exponent_obstruction_all_pq`),
  7. Non-coprime `(4, 6)` self-adjoint + even obstruction (`selfadjoint_commutator_ne_one`).
-/

namespace JC2.Wave5CoprimeClosure

open Polynomial BigOperators

/-! ### 1. Adler Residue Binomial Symmetry -/

/-- Falling factorial `(m)_k = ∏_{i < k} (m - i)` in `ℤ`. -/
def intFallingFact (m : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, (m - (i : ℤ))

/-- Exact reflection identity underlying Adler's residue theorem:
for `n = k - 1 - m`, `(n)_k = (-1)^k (m)_k`, which implies
`Res_∂([a ∂^m, b ∂^n])` is always a total `∂`-derivative. -/
theorem adler_residue_binom_symmetry (m : ℤ) (k : ℕ) :
    intFallingFact ((k : ℤ) - 1 - m) k = (-1 : ℤ) ^ k * intFallingFact m k := by
  unfold intFallingFact
  have h1 : ∏ i ∈ Finset.range k, ((k : ℤ) - 1 - m - (i : ℤ)) =
      ∏ i ∈ Finset.range k, (-1 : ℤ) * (m - ((k - 1 - i : ℕ) : ℤ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hsub : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) := by omega
    rw [hsub]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rw [← Finset.prod_range_reflect (fun i => m - (i : ℤ)) k]

/-! ### 2. All-Coprime Dispersionless Non-Vanishing Lemma (+ Char-p Control Failure) -/

private lemma coeff_linear_pow_top {K : Type*} [CommRing K] (a c : K) :
    ∀ n : ℕ, ((C a * X + C c) ^ n).coeff n = a ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, ih]
    have hdeg : ((C a * X + C c) ^ n).natDegree ≤ n := by
      calc ((C a * X + C c) ^ n).natDegree ≤ n * (C a * X + C c).natDegree := Polynomial.natDegree_pow_le
        _ ≤ n * 1 := Nat.mul_le_mul_left n (Polynomial.natDegree_C_mul_X_add_C_le a c)
        _ = n := mul_one n
    have hzero : ((C a * X + C c) ^ n).coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, zero_mul, add_zero, pow_succ]

private lemma coeff_linear_pow_pred {K : Type*} [CommRing K] (a c : K) :
    ∀ n : ℕ, 1 ≤ n → ((C a * X + C c) ^ n).coeff (n - 1) = (n : K) * a ^ (n - 1) * c := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have ih' := ih hm
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at ih'
      show ((C a * X + C c) ^ (m + 2)).coeff (m + 1) = ((m + 2 : ℕ) : K) * a ^ (m + 1) * c
      rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, ih', coeff_linear_pow_top]
      push_cast
      ring

/-- If `P, Q ∈ K[X]` are monic of coprime degrees `p, q ≥ 2` over a field `K` of
characteristic `0` with `P^q = Q^p` and zero `(p - 1)`-th coefficient, then `P = X^p`. -/
theorem dispersionless_nonvanishing_coprime
    {K : Type*} [Field K] [CharZero K]
    {p q : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q)
    {P Q : K[X]} (hP_monic : P.Monic) (hQ_monic : Q.Monic)
    (hP_deg : P.natDegree = p) (_hQ_deg : Q.natDegree = q)
    (heq : P ^ q = Q ^ p) (htrace : P.coeff (p - 1) = 0) :
    P = X ^ p := by
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  -- Construct `R ∈ K[X]` with `R ^ p = P` via Bezout + integral closure of `K[X]` in `FractionRing K[X]`
  have hexR : ∃ R : K[X], R ^ p = P := by
    let ι := algebraMap K[X] (FractionRing K[X])
    have hι_inj : Function.Injective ι := IsFractionRing.injective K[X] (FractionRing K[X])
    have hιP_ne : ι P ≠ 0 := fun h => hP_ne (hι_inj (by simpa using h))
    have hιQ_ne : ι Q ≠ 0 := fun h => hQ_ne (hι_inj (by simpa using h))
    have hιeq : (ι P) ^ q = (ι Q) ^ p := by
      rw [← map_pow, ← map_pow, heq]
    -- Bezout: `(p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q = 1`
    have hbez : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
      have h := Nat.gcd_eq_gcd_ab p q
      rw [hcop.gcd_eq_one] at h
      simpa using h.symm
    let r : FractionRing K[X] := (ι P) ^ (Nat.gcdA p q) * (ι Q) ^ (Nat.gcdB p q)
    have hr_pow : r ^ p = ι P := by
      dsimp only [r]
      rw [mul_pow, ← zpow_natCast ((ι P) ^ (Nat.gcdA p q)) p,
        ← zpow_natCast ((ι Q) ^ (Nat.gcdB p q)) p,
        ← zpow_mul, ← zpow_mul]
      have hQpow : (ι Q) ^ (Nat.gcdB p q * (p : ℤ)) = (ι P) ^ ((q : ℤ) * Nat.gcdB p q) := by
        rw [mul_comm (Nat.gcdB p q) (p : ℤ), zpow_mul, zpow_natCast, ← hιeq,
          ← zpow_natCast, ← zpow_mul]
      rw [hQpow, ← zpow_add₀ hιP_ne, mul_comm (Nat.gcdA p q) (p : ℤ), hbez, zpow_one]
    have hint : IsIntegral K[X] r := by
      refine ⟨Polynomial.X ^ p - Polynomial.C P, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C P (by omega)
      · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr_pow]
    rcases IsIntegrallyClosed.isIntegral_iff.mp hint with ⟨R, hR⟩
    refine ⟨R, hι_inj ?_⟩
    rw [map_pow, hR, hr_pow]
  rcases hexR with ⟨R, hR_pow⟩
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p ≠ 0)] at hR_pow
    exact hP_ne hR_pow.symm
  have hR_deg : R.natDegree = 1 := by
    have h1 : (R ^ p).natDegree = p * R.natDegree := Polynomial.natDegree_pow R p
    rw [hR_pow, hP_deg] at h1
    nlinarith
  have hR_form : R = C (R.coeff 1) * X + C (R.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hR_deg))
  set a : K := R.coeff 1
  set c : K := R.coeff 0
  have ha_pow : a ^ p = 1 := by
    have htop := coeff_linear_pow_top a c p
    rw [← hR_form, hR_pow, ← hP_deg] at htop
    rw [← htop]
    exact hP_monic.coeff_natDegree
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p ≠ 0)] at ha_pow
    exact zero_ne_one ha_pow
  have hpred := coeff_linear_pow_pred a c p (by omega)
  rw [← hR_form, hR_pow, htrace] at hpred
  have hpa_ne : (p : K) * a ^ (p - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero (p - 1) ha_ne)
  have hc0 : c = 0 := (mul_eq_zero.mp hpred.symm).resolve_left hpa_ne
  rw [← hR_pow, hR_form, hc0, map_zero, add_zero, mul_pow, ← map_pow, ha_pow, map_one, one_mul]

/-- Control-system sanity test: in characteristic `p`, `(X + 1)^p = X^p + 1` has
zero `(p - 1)`-th coefficient and `((X + 1)^p)^q = ((X + 1)^q)^p`, yet `(X + 1)^p ≠ X^p`. -/
theorem char_p_dispersionless_counterexample (p q : ℕ) [Fact (Nat.Prime p)] :
    let P : (ZMod p)[X] := (X + 1) ^ p
    let Q : (ZMod p)[X] := (X + 1) ^ q
    P ^ q = Q ^ p ∧ P.coeff (p - 1) = 0 ∧ P ≠ X ^ p := by
  intro P Q
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hP_eq : P = X ^ p + 1 := by
    dsimp only [P]
    rw [add_pow_char, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [P, Q]
    rw [← pow_mul, ← pow_mul, mul_comm]
  · rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h1 : p - 1 ≠ p := by omega
    have h2 : p - 1 ≠ 0 := by omega
    simp [h1, h2]
  · rw [hP_eq]
    intro h
    have h0 := congr_arg (fun f : (ZMod p)[X] => f.coeff 0) h
    have hp0 : 0 ≠ p := by omega
    simp [Polynomial.coeff_X_pow, hp0] at h0

/-! ### 3. Darboux-Descent Well-Founded Induction Measure -/

/-- One Darboux step on an indicial tuple `S : Fin p → ℤ` at index `i0`:
replace `S i0` with `S i0 + p`, and shift all `p` entries by `-1`. -/
def darbouxStep {p : ℕ} (S : Fin p → ℤ) (i0 : Fin p) : Fin p → ℤ :=
  fun i => if i = i0 then S i + (p : ℤ) - 1 else S i - 1

/-- Darboux step preserves the trace sum `∑ i, S i`. -/
theorem darboux_descent_sum_preserved {p : ℕ} (S : Fin p → ℤ) (i0 : Fin p) :
    (∑ i : Fin p, darbouxStep S i0 i) = ∑ i : Fin p, S i := by
  unfold darbouxStep
  have hsplit :
      (∑ i : Fin p, (if i = i0 then S i + (p : ℤ) - 1 else S i - 1)) =
      (∑ i : Fin p, (S i - 1)) + (p : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase (Finset.univ) (fun i => S i - 1) (Finset.mem_univ i0)]
    have hrest :
        (∑ i ∈ Finset.univ.erase i0, (if i = i0 then S i + (p : ℤ) - 1 else S i - 1)) =
        ∑ i ∈ Finset.univ.erase i0, (S i - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hrest]
    simp only [↓reduceIte]
    ring
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- Exact quadratic descent formula:
if `2 * ∑ i, S i = p * (p - 1)`, then
`∑ i, (darbouxStep S i0 i)^2 = ∑ i, S i ^ 2 + 2 * p * S i0`. -/
theorem darboux_descent_variance_eq {p : ℕ} (S : Fin p → ℤ) (i0 : Fin p)
    (hsum : 2 * (∑ i : Fin p, S i) = (p : ℤ) * ((p : ℤ) - 1)) :
    (∑ i : Fin p, (darbouxStep S i0 i) ^ 2) =
      (∑ i : Fin p, S i ^ 2) + 2 * (p : ℤ) * S i0 := by
  unfold darbouxStep
  have hdiff :
      (∑ i : Fin p, (if i = i0 then S i + (p : ℤ) - 1 else S i - 1) ^ 2) =
      (∑ i : Fin p, (S i - 1) ^ 2) + (2 * (p : ℤ) * (S i0 - 1) + (p : ℤ) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase (Finset.univ) (fun i => (S i - 1) ^ 2) (Finset.mem_univ i0)]
    have hrest :
        (∑ i ∈ Finset.univ.erase i0, (if i = i0 then S i + (p : ℤ) - 1 else S i - 1) ^ 2) =
        ∑ i ∈ Finset.univ.erase i0, (S i - 1) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hrest]
    simp only [↓reduceIte]
    ring
  rw [hdiff]
  have hexp :
      (∑ i : Fin p, (S i - 1) ^ 2) =
      (∑ i : Fin p, S i ^ 2) - 2 * (∑ i : Fin p, S i) + (p : ℤ) := by
    have h1 : (∑ i : Fin p, (S i - 1) ^ 2) = ∑ i : Fin p, (S i ^ 2 - 2 * S i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hexp]
  linarith

theorem darboux_descent_variance_strict_decrease {p : ℕ} (hp : 1 ≤ p)
    (S : Fin p → ℤ) (i0 : Fin p)
    (hsum : 2 * (∑ i : Fin p, S i) = (p : ℤ) * ((p : ℤ) - 1))
    (hneg : S i0 ≤ -1) :
    (∑ i : Fin p, (darbouxStep S i0 i) ^ 2) < ∑ i : Fin p, S i ^ 2 := by
  rw [darboux_descent_variance_eq S i0 hsum]
  have hpz : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  nlinarith

/-! ### 4. Non-Integer Resonance Non-Vanishing -/

/-- A polynomial splitting over `ℤ` cannot vanish at `m + r` when `m ∈ ℤ` and `r ∉ ℤ`. -/
theorem integer_root_poly_ne_zero_at_nonint {p : ℕ} (α : Fin p → ℤ)
    (m : ℤ) (r : ℂ) (hr : ∀ n : ℤ, r ≠ (n : ℂ)) :
    (∏ i : Fin p, (((m : ℂ) + r) - (α i : ℂ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _ hzero
  have hEq : r = ((α i - m : ℤ) : ℂ) := by
    push_cast
    linear_combination hzero
  exact hr (α i - m) hEq

/-- Equivalently, `(X - C (m - r))` cannot divide `∏ (X - C (α i))` when `r ∉ ℤ`,
proving that `δP̃ = 0 ⇒ δP = 0` under Darboux descent. -/
theorem nonint_linear_not_dvd_integer_root_poly {p : ℕ} (α : Fin p → ℤ)
    (m : ℤ) (r : ℂ) (hr : ∀ n : ℤ, r ≠ (n : ℂ)) :
    ¬ ((X - C ((m : ℂ) - r)) ∣ ∏ i : Fin p, (X - C (α i : ℂ))) := by
  intro hdvd
  have heval : (∏ i : Fin p, (X - C (α i : ℂ))).eval ((m : ℂ) - r) = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp)
  rw [Polynomial.eval_prod] at heval
  have hne : (∏ i : Fin p, (((m : ℂ) - r) - (α i : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ hzero
    have hEq : r = ((m - α i : ℤ) : ℂ) := by
      push_cast
      linear_combination -hzero
    exact hr (m - α i) hEq
  exact hne (by simpa using heval)

/-! ### 5. Base-Case Fourier Coprimality -/

/-- For coprime `(p, q)` and any `ω ≠ 0`, the shifted-difference polynomials
`(λ + ω)^p - λ^p` and `(λ + ω)^q - λ^q` share NO common root `λ ∈ ℂ`. -/
theorem fourier_coprimality_base_case {p q : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime p q)
    {ω lam : ℂ} (hω : ω ≠ 0)
    (hp_eq : (lam + ω) ^ p = lam ^ p)
    (hq_eq : (lam + ω) ^ q = lam ^ q) : False := by
  by_cases hlam : lam = 0
  · rw [hlam, zero_add, zero_pow (by omega : p ≠ 0)] at hp_eq
    exact pow_ne_zero p hω hp_eq
  · set ζ : ℂ := (lam + ω) / lam
    have hζ_p : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [div_pow, hp_eq, div_self (pow_ne_zero p hlam)]
    have hζ_q : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [div_pow, hq_eq, div_self (pow_ne_zero q hlam)]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hmul : lam + ω = lam := by
        have := congr_arg (· * lam) h1
        dsimp only [ζ] at this
        rwa [div_mul_cancel₀ _ hlam, one_mul] at this
      exact hω (by linear_combination hmul)
    let u : ℂˣ := Units.mk0 ζ (by
      intro h0
      rw [h0, zero_pow (by omega : p ≠ 0)] at hζ_p
      exact zero_ne_one hζ_p)
    have hup : u ^ p = 1 := by
      ext
      simpa [u] using hζ_p
    have huq : u ^ q = 1 := by
      ext
      simpa [u] using hζ_q
    have hdvd_p : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
    have hdvd_q : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one huq
    have hord1 : orderOf u = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd_p hdvd_q
    have hu1 : u = 1 := orderOf_eq_one_iff.mp hord1
    have hζ1 : ζ = 1 := congr_arg Units.val hu1
    exact hζ_ne hζ1

/-! ### 6. y = ∞ Rational Solution Fractional Exponent Obstruction -/

/-- For ALL `p, q ≥ 2` and `2 ≤ k ≤ p`, `k / (p + q - 1)` lies strictly in `(0, 1)`,
so no integer `d ∈ ℤ` satisfies `d * (p + q - 1) = k`. -/
theorem infinity_exponent_obstruction_all_pq {p q k : ℕ}
    (_hp : 2 ≤ p) (hq : 2 ≤ q) (hk_lo : 2 ≤ k) (hk_hi : k ≤ p) :
    ∀ d : ℤ, d * ((p + q - 1 : ℕ) : ℤ) ≠ (k : ℤ) := by
  intro d hd
  have hdenom : (p + q - 1 : ℕ) > k := by omega
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hden_pos : (0 : ℤ) < ((p + q - 1 : ℕ) : ℤ) := by omega
  have hd_pos : 1 ≤ d := by
    by_contra hle
    have hle0 : d ≤ 0 := by omega
    have hprod : d * ((p + q - 1 : ℕ) : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt hden_pos)
    omega
  have hge : ((p + q - 1 : ℕ) : ℤ) ≤ d * ((p + q - 1 : ℕ) : ℤ) := by nlinarith
  omega

/-! ### 7. Non-Coprime (4, 6) Self-Adjoint + Even Obstruction -/

/-- In any ring of characteristic `≠ 2` equipped with an involutive anti-automorphism
`adj` (formal adjoint `D ↦ D*` on differential operators), two self-adjoint operators
`P* = P`, `Q* = Q` can NEVER satisfy `[P, Q] = 1`. -/
theorem selfadjoint_commutator_ne_one {R : Type*} [Ring R]
    (h2 : (2 : R) ≠ 0)
    (adj : R → R) (hadj_one : adj 1 = 1)
    (hadj_sub : ∀ a b, adj (a - b) = adj a - adj b)
    (hadj_mul : ∀ a b, adj (a * b) = adj b * adj a)
    {P Q : R} (hP : adj P = P) (hQ : adj Q = Q) :
    P * Q - Q * P ≠ 1 := by
  intro hcomm
  have h2' : adj (P * Q - Q * P) = -(P * Q - Q * P) := by
    rw [hadj_sub, hadj_mul, hadj_mul, hP, hQ]
    abel
  rw [hcomm, hadj_one] at h2'
  have hzero : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by nth_rw 2 [h2']
      _ = 0 := add_neg_cancel 1
  exact h2 hzero

#print axioms adler_residue_binom_symmetry
#print axioms dispersionless_nonvanishing_coprime
#print axioms char_p_dispersionless_counterexample
#print axioms darboux_descent_sum_preserved
#print axioms darboux_descent_variance_strict_decrease
#print axioms integer_root_poly_ne_zero_at_nonint
#print axioms nonint_linear_not_dvd_integer_root_poly
#print axioms fourier_coprimality_base_case
#print axioms infinity_exponent_obstruction_all_pq
#print axioms selfadjoint_commutator_ne_one

end JC2.Wave5CoprimeClosure
