import Mathlib

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachSieveBarrier

/-!
# Exact Fourth-Root Liouville Reduction and Parity-Barrier Obstruction for Binary Goldbach

This module formalizes four exact finite-`N` theorems targeting the
`S_{1,Z} + T_Z - P_Z = G_Z(N)` positivity interface and the fourth-root cutoff
(`Z^4 ≥ N`, `D = Z^2`) for the Binary Goldbach Conjecture:

1. `exact_positivity_identity` and `GZ_pos_iff_goldbach`:
   For every `N, Z` and any weight `w : ℕ → ℝ`,
   `S1Z (fun h => Λ (N - h)) w N Z + TZ (fun h => Λ (N - h)) w N Z - PZ N Z = GZ N Z`,
   and for `4 ≤ N` and `2 * Z < N`, `0 < GZ N Z ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = N`.

2. `fourth_root_factor_bound`, `lambdaD_prime`, `lambdaD_prime_pos`, and `lambdaD_triple_prime_eq_neg`:
   At the fourth-root cutoff (`2 ≤ Z`, `N ≤ Z^4`, `D = Z^2`), every squarefree `Z`-rough
   `h ∈ (1, N)` has `Ω(h) ∈ {1, 2, 3}`; primes have `lambdaD D q = min (log q) (log D) > 0`;
   and every triple-prime `h = p₁ p₂ p₃` satisfies the exact negative-weight law
   `lambdaD (Z^2) h = Real.log ((h : ℝ) / (Z^4 : ℝ)) < 0`.

3. `fourth_root_liouville_reduction`, `R3_surplus_nonneg`, and `goldbach_from_liouville_gap`:
   At `D = Z^2` (`2 ≤ Z`, `N ≤ Z^4`), the exact identity
   `GZ_D N Z (Z^2) + PZ_D N Z (Z^2) = (1/2) * (S1Z_star N Z (Z^2) - L1Z_star N Z (Z^2)) + R3_surplus N Z`
   holds with `0 ≤ R3_surplus N Z`, yielding the exact sufficient condition
   `2 * PZ_D N Z (Z^2) < S1Z_star N Z (Z^2) - L1Z_star N Z (Z^2) → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = N`.

4. `parityEven_nonneg`, `parityEven_prime`, `parity_even_obstruction`, and `parity_even_liouville_vanishing`:
   For any nonnegative sequence `a : ℕ → ℝ`, its parity-even projection
   `parityEven a h = a h * (1 + liouville h)` is nonnegative, vanishes on all primes,
   and satisfies `S1Z (parityEven a) w N Z + TZ (parityEven a) w N Z = 0` and
   `S1Z_star_seq (parityEven a) N Z D - L1Z_star_seq (parityEven a) N Z D = 0` identically.
-/

/-- `Z`-roughness predicate on positive integers: `h ≠ 0` and every prime factor exceeds `Z`. -/
def isZRough (Z h : ℕ) : Prop :=
  h ≠ 0 ∧ ∀ p ∈ h.primeFactors, Z < p

instance (Z h : ℕ) : Decidable (isZRough Z h) :=
  inferInstanceAs (Decidable (h ≠ 0 ∧ ∀ p ∈ h.primeFactors, Z < p))

/-- The real-valued Liouville function `λ(h) = (-1)^{Ω(h)}`. -/
noncomputable def liouville (h : ℕ) : ℝ :=
  (-1 : ℝ) ^ h.primeFactorsList.length

/-- The Selberg–Goldston–Pintz–Yildirim truncated von Mangoldt weight `Λ_D(h)`. -/
noncomputable def lambdaD (D h : ℕ) : ℝ :=
  ∑ d ∈ h.divisors.filter (· ≤ D), (μ d : ℝ) * Real.log ((D : ℝ) / (d : ℝ))

/-- Generalized small-side sum `S_{1,Z}(a, w; N, Z)`. -/
noncomputable def S1Z (a w : ℕ → ℝ) (N Z : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 N, a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * w h

/-- Generalized tail sum `T_Z(a, w; N, Z)`. -/
noncomputable def TZ (a w : ℕ → ℝ) (N Z : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 N, a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * (Λ h - w h)

/-- Proper prime-power contamination `P_Z(N)`. -/
noncomputable def PZ (N Z : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 N,
    if h.Prime ∧ Z < h ∧ ¬ (N - h).Prime then Λ (N - h) * Real.log (h : ℝ) else 0

/-- Goldbach prime-pair sum `G_Z(N)` with `q > Z`. -/
noncomputable def GZ (N Z : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 N,
    if h.Prime ∧ Z < h ∧ (N - h).Prime then Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ) else 0

/-- `S*_{1,Z}` restricted to `1 < h < N` for a general sequence `a`. -/
noncomputable def S1Z_star_seq (a : ℕ → ℝ) (N Z D : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 2 N, a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * lambdaD D h

/-- Liouville-twisted sum `L*_{1,Z}` on `1 < h < N` for a general sequence `a`. -/
noncomputable def L1Z_star_seq (a : ℕ → ℝ) (N Z D : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 2 N,
    a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * lambdaD D h * liouville h

/-- Goldbach specialization of `S*_{1,Z}`. -/
noncomputable def S1Z_star (N Z D : ℕ) : ℝ :=
  S1Z_star_seq (fun h => Λ (N - h)) N Z D

/-- Goldbach specialization of `L*_{1,Z}`. -/
noncomputable def L1Z_star (N Z D : ℕ) : ℝ :=
  L1Z_star_seq (fun h => Λ (N - h)) N Z D

/-- Nonnegative triple-prime surplus `R_3(N, Z)` at `D = Z^2`. -/
noncomputable def R3_surplus (N Z : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 2 N,
    if Squarefree h ∧ isZRough Z h ∧ h.primeFactorsList.length = 3 then
      Λ (N - h) * (-lambdaD (Z ^ 2) h)
    else 0

/-- `Λ_D`-weighted prime-power contamination `P*_Z(N, D)`. -/
noncomputable def PZ_D (N Z D : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 2 N,
    if h.Prime ∧ Z < h ∧ ¬ (N - h).Prime then Λ (N - h) * lambdaD D h else 0

/-- `Λ_D`-weighted Goldbach prime-pair sum `G_{Z,D}(N)`. -/
noncomputable def GZ_D (N Z D : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 2 N,
    if h.Prime ∧ Z < h ∧ (N - h).Prime then Real.log ((N - h : ℕ) : ℝ) * lambdaD D h else 0

/-- Parity-even projection `a^+(h) = a(h) (1 + λ(h))`. -/
noncomputable def parityEven (a : ℕ → ℝ) (h : ℕ) : ℝ :=
  a h * (1 + liouville h)

/-! ### Helper Lemmas -/

lemma isZRough_prime {Z q : ℕ} (hq : q.Prime) : isZRough Z q ↔ Z < q := by
  constructor
  · intro ⟨_, hR⟩
    exact hR q (Nat.mem_primeFactors.mpr ⟨hq, dvd_rfl, hq.ne_zero⟩)
  · intro hZq
    refine ⟨hq.ne_zero, ?_⟩
    intro p hp
    have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq).mp hp_dvd
    omega

lemma squarefree_vonMangoldt_eq_zero_of_not_prime {h : ℕ} (hsq : Squarefree h) (hnp : ¬ h.Prime) :
    Λ h = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpp
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨p, k, hp, hk, rfl⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [pow_one] at hnp
    exact hnp hp
  have hdvd : p * p ∣ p ^ k := by
    have : p * p = p ^ 2 := by ring
    rw [this]
    exact Nat.pow_dvd_pow p hk2
  have hu : IsUnit p := hsq p hdvd
  exact hp.not_unit hu

lemma squarefree_isZRough_vonMangoldt (Z h : ℕ) :
    (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * Λ h =
      if h.Prime ∧ Z < h then Real.log (h : ℝ) else 0 := by
  by_cases hq : h.Prime ∧ Z < h
  · have hsq : Squarefree h := hq.1.squarefree
    have hR : isZRough Z h := (isZRough_prime hq.1).mpr hq.2
    simp only [hsq, hR, and_self, ↓reduceIte, hq, one_mul,
      ArithmeticFunction.vonMangoldt_apply_prime hq.1]
  · simp only [hq, ↓reduceIte]
    by_cases hsr : Squarefree h ∧ isZRough Z h
    · simp only [hsr, and_self, ↓reduceIte, one_mul]
      by_cases hp : h.Prime
      · exfalso
        exact hq ⟨hp, (isZRough_prime hp).mp hsr.2⟩
      · exact squarefree_vonMangoldt_eq_zero_of_not_prime hsr.1 hp
    · simp only [hsr, ↓reduceIte, zero_mul]

lemma liouville_prime {q : ℕ} (hq : q.Prime) : liouville q = -1 := by
  unfold liouville
  rw [Nat.primeFactorsList_prime hq]
  norm_num

lemma liouville_sq (h : ℕ) : liouville h ^ 2 = 1 := by
  unfold liouville
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma one_add_liouville_nonneg (h : ℕ) : 0 ≤ 1 + liouville h := by
  unfold liouville
  rcases Nat.even_or_odd h.primeFactorsList.length with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul]
    norm_num
  · rw [hk, pow_succ, pow_mul]
    norm_num

lemma list_prod_gt_pow {Z : ℕ} :
    ∀ l : List ℕ, l ≠ [] → (∀ p ∈ l, Z < p) → Z ^ l.length < l.prod
  | [], hne, _ => absurd rfl hne
  | [p], _, hall => by
      simp only [List.length_singleton, pow_one, List.prod_singleton]
      exact hall p (List.mem_singleton_self p)
  | p :: q :: t, _, hall => by
      have hp : Z < p := hall p (List.mem_cons_self _ _)
      have htail : Z ^ (q :: t).length < (q :: t).prod :=
        list_prod_gt_pow (q :: t) (List.cons_ne_nil q t)
          (fun x hx => hall x (List.mem_cons_of_mem p hx))
      simp only [List.length_cons, List.prod_cons, pow_succ']
      nlinarith

lemma dvd_prod_of_mem {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ∣ l.prod
  | [], h => absurd h (List.not_mem_nil _)
  | x :: t, h => by
      simp only [List.prod_cons]
      rcases List.mem_cons.mp h with rfl | ht
      · exact dvd_mul_right a t.prod
      · exact dvd_mul_of_dvd_right (dvd_prod_of_mem ht) x

lemma mul_dvd_prod_of_not_nodup :
    ∀ {l : List ℕ}, ¬ l.Nodup → ∃ a ∈ l, a * a ∣ l.prod
  | [], h => absurd List.nodup_nil h
  | x :: t, h => by
      rw [List.nodup_cons] at h
      by_cases hxt : x ∈ t
      · refine ⟨x, List.mem_cons_self _ _, ?_⟩
        rw [List.prod_cons]
        exact mul_dvd_mul_left x (dvd_prod_of_mem hxt)
      · have ht : ¬ t.Nodup := fun hnd => h ⟨hxt, hnd⟩
        rcases mul_dvd_prod_of_not_nodup ht with ⟨a, ha, hdvd⟩
        refine ⟨a, List.mem_cons_of_mem x ha, ?_⟩
        rw [List.prod_cons]
        exact dvd_mul_of_dvd_right hdvd x

lemma nodup_primeFactorsList_of_squarefree {h : ℕ} (hsq : Squarefree h) :
    h.primeFactorsList.Nodup := by
  by_contra hnd
  rcases mul_dvd_prod_of_not_nodup hnd with ⟨p, hp_mem, hpp⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have h0 : h ≠ 0 := by
    intro hz
    subst hz
    simp at hp_mem
  rw [Nat.prod_primeFactorsList h0] at hpp
  exact hp.not_unit (hsq p hpp)

lemma prime_iff_primeFactorsList_length_one {h : ℕ} (h2 : 2 ≤ h) :
    h.Prime ↔ h.primeFactorsList.length = 1 := by
  constructor
  · intro hp
    rw [Nat.primeFactorsList_prime hp]
    rfl
  · intro hlen
    have hne0 : h ≠ 0 := by omega
    cases hl : h.primeFactorsList with
    | nil => simp [hl] at hlen
    | cons p t =>
      cases t with
      | nil =>
        have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by simp [hl])
        have hprod : h.primeFactorsList.prod = h := Nat.prod_primeFactorsList hne0
        rw [hl, List.prod_singleton] at hprod
        exact hprod ▸ hp
      | cons q t' =>
        simp [hl] at hlen

/-! ### Theorem 1: Exact Positivity Identity & Goldbach Equivalence -/

theorem exact_positivity_identity (N Z : ℕ) (w : ℕ → ℝ) :
    S1Z (fun h => Λ (N - h)) w N Z + TZ (fun h => Λ (N - h)) w N Z - PZ N Z = GZ N Z := by
  unfold S1Z TZ PZ GZ
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro h _
  have hcomb :
      Λ (N - h) * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * w h +
        Λ (N - h) * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * (Λ h - w h) =
      Λ (N - h) * ((if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * Λ h) := by
    ring
  rw [hcomb, squarefree_isZRough_vonMangoldt]
  by_cases hq : h.Prime ∧ Z < h
  · simp only [hq, ↓reduceIte]
    by_cases hp : (N - h).Prime
    · simp only [hq.1, hq.2, hp, not_true_eq_false, and_false, ↓reduceIte, and_self, sub_zero,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp only [hq.1, hq.2, hp, not_false_eq_true, and_self, ↓reduceIte, and_false, sub_self]
  · simp only [hq, ↓reduceIte, mul_zero]
    have h1 : ¬ (h.Prime ∧ Z < h ∧ ¬ (N - h).Prime) := fun h' => hq ⟨h'.1, h'.2.1⟩
    have h2 : ¬ (h.Prime ∧ Z < h ∧ (N - h).Prime) := fun h' => hq ⟨h'.1, h'.2.1⟩
    simp only [h1, h2, ↓reduceIte, sub_self]

theorem GZ_pos_iff_goldbach {N Z : ℕ} (hN : 4 ≤ N) (hZ : 2 * Z < N) :
    0 < GZ N Z ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = N := by
  constructor
  · intro hpos
    unfold GZ at hpos
    by_contra hnone
    have hzero :
        ∑ h ∈ Finset.Ico 1 N,
          (if h.Prime ∧ Z < h ∧ (N - h).Prime then Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro h hh
      have hlt : h < N := (Finset.mem_Ico.mp hh).2
      have hneg : ¬ (h.Prime ∧ Z < h ∧ (N - h).Prime) := by
        rintro ⟨hq, _, hp⟩
        exact hnone ⟨N - h, h, hp, hq, Nat.sub_add_cancel (le_of_lt hlt)⟩
      simp only [hneg, ↓reduceIte]
    linarith
  · rintro ⟨p, q, hp, hq, hpq⟩
    obtain ⟨a, b, ha, hb, hab, hZb⟩ :
        ∃ a b, a.Prime ∧ b.Prime ∧ a + b = N ∧ Z < b := by
      by_cases hle : p ≤ q
      · exact ⟨p, q, hp, hq, hpq, by omega⟩
      · exact ⟨q, p, hq, hp, by omega, by omega⟩
    have hb_mem : b ∈ Finset.Ico 1 N := by
      rw [Finset.mem_Ico]
      have ha2 : 2 ≤ a := ha.two_le
      have hb2 : 2 ≤ b := hb.two_le
      omega
    have hsub : N - b = a := by omega
    have hterm_pos :
        0 < (if b.Prime ∧ Z < b ∧ (N - b).Prime then Real.log ((N - b : ℕ) : ℝ) * Real.log (b : ℝ) else 0) := by
      have hcond : b.Prime ∧ Z < b ∧ (N - b).Prime := ⟨hb, hZb, hsub ▸ ha⟩
      simp only [hcond, ↓reduceIte, hsub]
      have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha.one_lt
      have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb.one_lt
      exact mul_pos (Real.log_pos ha1) (Real.log_pos hb1)
    have hnonneg :
        ∀ h ∈ Finset.Ico 1 N,
          0 ≤ (if h.Prime ∧ Z < h ∧ (N - h).Prime then Real.log ((N - h : ℕ) : ℝ) * Real.log (h : ℝ) else 0) := by
      intro h _
      split_ifs with hc
      · have h1 : (1 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast hc.2.2.one_lt
        have h2 : (1 : ℝ) < (h : ℝ) := by exact_mod_cast hc.1.one_lt
        exact mul_nonneg (le_of_lt (Real.log_pos h1)) (le_of_lt (Real.log_pos h2))
      · exact le_rfl
    unfold GZ
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hb_mem)

/-! ### Theorem 2: Exact Fourth-Root Structural Sign Law (`Z^4 ≥ N`, `D = Z^2`) -/

theorem fourth_root_factor_bound {N Z h : ℕ}
    (hNZ : N ≤ Z ^ 4) (hh : h < N) (hR : isZRough Z h) :
    h.primeFactorsList.length ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ h.primeFactorsList.length := by omega
  have hne : h.primeFactorsList ≠ [] := by
    intro hemp
    rw [hemp] at h4
    simp at h4
  have hall : ∀ p ∈ h.primeFactorsList, Z < p := by
    intro p hp
    exact hR.2 p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hR.1⟩)
  have hprod_gt : Z ^ h.primeFactorsList.length < h.primeFactorsList.prod :=
    list_prod_gt_pow h.primeFactorsList hne hall
  rw [Nat.prod_primeFactorsList hR.1] at hprod_gt
  have hpow_le : Z ^ 4 ≤ Z ^ h.primeFactorsList.length := by
    by_cases hZ0 : Z = 0
    · subst hZ0; omega
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hZ0) h4
  omega

theorem lambdaD_prime {D q : ℕ} (hq : q.Prime) (hD : 1 ≤ D) :
    lambdaD D q = min (Real.log (q : ℝ)) (Real.log (D : ℝ)) := by
  unfold lambdaD
  rw [Nat.Prime.divisors hq]
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  by_cases hqD : q ≤ D
  · have hfilt : ({1, q} : Finset ℕ).filter (· ≤ D) = {1, q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · intro hx
        refine ⟨hx, ?_⟩
        rcases hx with rfl | rfl
        · exact hD
        · exact hqD
    rw [hfilt, Finset.sum_pair hq.ne_one.symm]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one,
      ArithmeticFunction.moebius_apply_prime hq, Int.cast_neg, neg_one_mul]
    rw [Real.log_div hDpos.ne' hqpos.ne']
    have hlog_le : Real.log (q : ℝ) ≤ Real.log (D : ℝ) :=
      Real.log_le_log hqpos (by exact_mod_cast hqD)
    rw [min_eq_left hlog_le]
    ring
  · have hfilt : ({1, q} : Finset ℕ).filter (· ≤ D) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hxD⟩
        · rfl
        · omega
      · rintro rfl
        exact ⟨Or.inl rfl, hD⟩
    rw [hfilt, Finset.sum_singleton]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one]
    have hlog_le : Real.log (D : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hDpos (by exact_mod_cast (by omega : D ≤ q))
    rw [min_eq_right hlog_le]

theorem lambdaD_prime_pos {D q : ℕ} (hq : q.Prime) (hD : 2 ≤ D) :
    0 < lambdaD D q := by
  rw [lambdaD_prime hq (by omega)]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  exact lt_min (Real.log_pos hq1) (Real.log_pos hD1)

lemma divisors_triple_prime {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) :
    (p₁ * p₂ * p₃).divisors =
      {1, p₁, p₂, p₃, p₁ * p₂, p₁ * p₃, p₂ * p₃, p₁ * p₂ * p₃} := by
  have hne : p₁ * p₂ * p₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero
  ext d
  rw [Nat.mem_divisors]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have hd1 : d ∣ p₁ * (p₂ * p₃) := by simpa [mul_assoc] using hd
    rcases Nat.dvd_mul.mp hd1 with ⟨a, b, ha, hb, rfl⟩
    rcases Nat.dvd_mul.mp hb with ⟨c, e, hc, he, rfl⟩
    rcases (Nat.dvd_prime hp₁).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp₂).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime hp₃).mp he with rfl | rfl <;>
    simp [mul_assoc]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨?_, hne⟩
    · exact one_dvd _
    · exact ⟨p₂ * p₃, by ring⟩
    · exact ⟨p₁ * p₃, by ring⟩
    · exact ⟨p₁ * p₂, by ring⟩
    · exact ⟨p₃, by ring⟩
    · exact ⟨p₂, by ring⟩
    · exact ⟨p₁, by ring⟩
    · exact dvd_rfl

theorem lambdaD_triple_prime_eq_neg {N Z h : ℕ}
    (hZ : 2 ≤ Z) (hNZ : N ≤ Z ^ 4) (hh : h < N)
    (hsq : Squarefree h) (hR : isZRough Z h) (hlen : h.primeFactorsList.length = 3) :
    lambdaD (Z ^ 2) h = Real.log ((h : ℝ) / ((Z ^ 4 : ℕ) : ℝ)) ∧ lambdaD (Z ^ 2) h < 0 := by
  have hnd : h.primeFactorsList.Nodup := nodup_primeFactorsList_of_squarefree hsq
  cases hl : h.primeFactorsList with
  | nil => simp [hl] at hlen
  | cons p₁ t₁ =>
    cases t₁ with
    | nil => simp [hl] at hlen
    | cons p₂ t₂ =>
      cases t₂ with
      | nil => simp [hl] at hlen
      | cons p₃ t₃ =>
        cases t₃ with
        | cons _ _ => simp [hl] at hlen
        | nil =>
          have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactorsList (by simp [hl])
          have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactorsList (by simp [hl])
          have hp₃ : p₃.Prime := Nat.prime_of_mem_primeFactorsList (by simp [hl])
          rw [hl] at hnd
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          have h12 : p₁ ≠ p₂ := hnd.1.1
          have h13 : p₁ ≠ p₃ := hnd.1.2
          have h23 : p₂ ≠ p₃ := hnd.2.1
          have hprod : p₁ * p₂ * p₃ = h := by
            have hpr := Nat.prod_primeFactorsList hR.1
            rw [hl] at hpr
            simp only [List.prod_cons, List.prod_nil, mul_one] at hpr
            rw [← mul_assoc] at hpr
            exact hpr
          have hZp₁ : Z < p₁ := hR.2 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁, hprod ▸ ⟨p₂ * p₃, by ring⟩, hR.1⟩)
          have hZp₂ : Z < p₂ := hR.2 p₂ (Nat.mem_primeFactors.mpr ⟨hp₂, hprod ▸ ⟨p₁ * p₃, by ring⟩, hR.1⟩)
          have hZp₃ : Z < p₃ := hR.2 p₃ (Nat.mem_primeFactors.mpr ⟨hp₃, hprod ▸ ⟨p₁ * p₂, by ring⟩, hR.1⟩)
          have hltZ4 : p₁ * p₂ * p₃ < Z ^ 4 := by omega
          have hZ2_pos : 0 < Z ^ 2 := by positivity
          have hp12 : Z ^ 2 < p₁ * p₂ := by nlinarith
          have hp13 : Z ^ 2 < p₁ * p₃ := by nlinarith
          have hp23 : Z ^ 2 < p₂ * p₃ := by nlinarith
          have hp123 : Z ^ 2 < p₁ * p₂ * p₃ := by nlinarith
          have hp₁_le : p₁ ≤ Z ^ 2 := by nlinarith
          have hp₂_le : p₂ ≤ Z ^ 2 := by nlinarith
          have hp₃_le : p₃ ≤ Z ^ 2 := by nlinarith
          have h1_le : 1 ≤ Z ^ 2 := by nlinarith
          have hfilt : h.divisors.filter (· ≤ Z ^ 2) = {1, p₁, p₂, p₃} := by
            rw [← hprod, divisors_triple_prime hp₁ hp₂ hp₃]
            ext d
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hdle⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
              · omega
              · omega
              · omega
              · omega
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, h1_le⟩
              · exact ⟨Or.inr (Or.inl rfl), hp₁_le⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hp₂_le⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hp₃_le⟩
          have hval : lambdaD (Z ^ 2) h = Real.log ((h : ℝ) / ((Z ^ 4 : ℕ) : ℝ)) := by
            unfold lambdaD
            rw [hfilt]
            have h1_ne_p₁ : (1 : ℕ) ≠ p₁ := hp₁.ne_one.symm
            have h1_ne_p₂ : (1 : ℕ) ≠ p₂ := hp₂.ne_one.symm
            have h1_ne_p₃ : (1 : ℕ) ≠ p₃ := hp₃.ne_one.symm
            rw [Finset.sum_insert (by simp [h1_ne_p₁, h1_ne_p₂, h1_ne_p₃]),
                Finset.sum_insert (by simp [h12, h13]),
                Finset.sum_pair h23]
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one,
              div_one, ArithmeticFunction.moebius_apply_prime hp₁,
              ArithmeticFunction.moebius_apply_prime hp₂,
              ArithmeticFunction.moebius_apply_prime hp₃, Int.cast_neg, neg_one_mul]
            have hDpos : (0 : ℝ) < ((Z ^ 2 : ℕ) : ℝ) := by exact_mod_cast hZ2_pos
            have hp₁pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
            have hp₂pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp₂.pos
            have hp₃pos : (0 : ℝ) < (p₃ : ℝ) := by exact_mod_cast hp₃.pos
            have hZ4pos : (0 : ℝ) < ((Z ^ 4 : ℕ) : ℝ) := by positivity
            have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hR.1)
            rw [Real.log_div hDpos.ne' hp₁pos.ne',
                Real.log_div hDpos.ne' hp₂pos.ne',
                Real.log_div hDpos.ne' hp₃pos.ne',
                Real.log_div hhpos.ne' hZ4pos.ne']
            have hlog_h : Real.log (h : ℝ) = Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ) + Real.log (p₃ : ℝ) := by
              have hcast : (h : ℝ) = (p₁ : ℝ) * (p₂ : ℝ) * (p₃ : ℝ) := by exact_mod_cast hprod.symm
              rw [hcast, Real.log_mul (mul_pos hp₁pos hp₂pos).ne' hp₃pos.ne',
                  Real.log_mul hp₁pos.ne' hp₂pos.ne']
            have hlog_Z4 : Real.log ((Z ^ 4 : ℕ) : ℝ) = 2 * Real.log ((Z ^ 2 : ℕ) : ℝ) := by
              have hcast : ((Z ^ 4 : ℕ) : ℝ) = ((Z ^ 2 : ℕ) : ℝ) ^ 2 := by push_cast; ring
              rw [hcast, Real.log_pow]
              ring
            rw [hlog_h, hlog_Z4]
            ring
          refine ⟨hval, ?_⟩
          rw [hval]
          have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hR.1)
          have hZ4pos : (0 : ℝ) < ((Z ^ 4 : ℕ) : ℝ) := by positivity
          have hlt1 : (h : ℝ) / ((Z ^ 4 : ℕ) : ℝ) < 1 := by
            rw [div_lt_one hZ4pos]
            exact_mod_cast (by omega : h < Z ^ 4)
          exact Real.log_neg (div_pos hhpos hZ4pos) hlt1

/-! ### Theorem 3: Exact Fourth-Root Liouville-Reduction & Conditional Goldbach Closure -/

theorem R3_surplus_nonneg {N Z : ℕ} (hZ : 2 ≤ Z) (hNZ : N ≤ Z ^ 4) :
    0 ≤ R3_surplus N Z := by
  unfold R3_surplus
  refine Finset.sum_nonneg ?_
  intro h hh
  have hlt : h < N := (Finset.mem_Ico.mp hh).2
  split_ifs with hc
  · have hneg : lambdaD (Z ^ 2) h < 0 :=
      (lambdaD_triple_prime_eq_neg hZ hNZ hlt hc.1 hc.2.1 hc.2.2).2
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  · exact le_rfl

theorem fourth_root_liouville_reduction {N Z : ℕ} (hNZ : N ≤ Z ^ 4) :
    GZ_D N Z (Z ^ 2) + PZ_D N Z (Z ^ 2) =
      (1 / 2 : ℝ) * (S1Z_star N Z (Z ^ 2) - L1Z_star N Z (Z ^ 2)) + R3_surplus N Z := by
  unfold GZ_D PZ_D S1Z_star L1Z_star S1Z_star_seq L1Z_star_seq R3_surplus
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro h hh
  have h2 : 2 ≤ h := (Finset.mem_Ico.mp hh).1
  have hlt : h < N := (Finset.mem_Ico.mp hh).2
  by_cases hsr : Squarefree h ∧ isZRough Z h
  · have hlen_le : h.primeFactorsList.length ≤ 3 := fourth_root_factor_bound hNZ hlt hsr.2
    have hlen_pos : 1 ≤ h.primeFactorsList.length := by
      have hne : h.primeFactorsList ≠ [] := by
        intro hemp
        have hprod := Nat.prod_primeFactorsList (by omega : h ≠ 0)
        rw [hemp, List.prod_nil] at hprod
        omega
      exact List.length_pos_of_ne_nil hne
    have hcases : h.primeFactorsList.length = 1 ∨ h.primeFactorsList.length = 2 ∨
        h.primeFactorsList.length = 3 := by omega
    rcases hcases with h1 | h2len | h3
    · have hp : h.Prime := (prime_iff_primeFactorsList_length_one h2).mpr h1
      have hZh : Z < h := (isZRough_prime hp).mp hsr.2
      have hliouv : liouville h = -1 := liouville_prime hp
      have hnot3 : ¬ (Squarefree h ∧ isZRough Z h ∧ h.primeFactorsList.length = 3) :=
        fun h' => by have := h'.2.2; omega
      simp only [hsr, and_self, ↓reduceIte, hnot3, hliouv, add_zero]
      by_cases hNh : (N - h).Prime
      · simp only [hp, hZh, hNh, not_true_eq_false, and_false, and_self, ↓reduceIte, add_zero,
          ArithmeticFunction.vonMangoldt_apply_prime hNh]
        ring
      · simp only [hp, hZh, hNh, not_false_eq_true, and_false, and_self, ↓reduceIte, zero_add]
        ring
    · have hnp : ¬ h.Prime := by
        intro hp
        have := (prime_iff_primeFactorsList_length_one h2).mp hp
        omega
      have hliouv : liouville h = 1 := by
        unfold liouville
        rw [h2len]
        norm_num
      have hnot3 : ¬ (Squarefree h ∧ isZRough Z h ∧ h.primeFactorsList.length = 3) :=
        fun h' => by have := h'.2.2; omega
      simp only [hsr, and_self, ↓reduceIte, hnp, false_and, hnot3, hliouv, add_zero]
      ring
    · have hnp : ¬ h.Prime := by
        intro hp
        have := (prime_iff_primeFactorsList_length_one h2).mp hp
        omega
      have hliouv : liouville h = -1 := by
        unfold liouville
        rw [h3]
        norm_num
      have his3 : Squarefree h ∧ isZRough Z h ∧ h.primeFactorsList.length = 3 := ⟨hsr.1, hsr.2, h3⟩
      simp only [hsr, and_self, ↓reduceIte, hnp, false_and, his3, hliouv, add_zero]
      ring
  · have hnotprime : ¬ (h.Prime ∧ Z < h) := by
      rintro ⟨hp, hZh⟩
      exact hsr ⟨hp.squarefree, (isZRough_prime hp).mpr hZh⟩
    have h1 : ¬ (h.Prime ∧ Z < h ∧ (N - h).Prime) := fun h' => hnotprime ⟨h'.1, h'.2.1⟩
    have h2' : ¬ (h.Prime ∧ Z < h ∧ ¬ (N - h).Prime) := fun h' => hnotprime ⟨h'.1, h'.2.1⟩
    have h3' : ¬ (Squarefree h ∧ isZRough Z h ∧ h.primeFactorsList.length = 3) :=
      fun h' => hsr ⟨h'.1, h'.2.1⟩
    simp only [hsr, h1, h2', h3', ↓reduceIte, mul_zero, zero_mul, sub_self, add_zero]

theorem goldbach_from_liouville_gap {N Z : ℕ}
    (hZ : 2 ≤ Z) (hNZ : N ≤ Z ^ 4)
    (hgap : 2 * PZ_D N Z (Z ^ 2) < S1Z_star N Z (Z ^ 2) - L1Z_star N Z (Z ^ 2)) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p + q = N := by
  have hred := fourth_root_liouville_reduction (N := N) (Z := Z) hNZ
  have hR3 : 0 ≤ R3_surplus N Z := R3_surplus_nonneg hZ hNZ
  have hGZ_pos : 0 < GZ_D N Z (Z ^ 2) := by linarith
  unfold GZ_D at hGZ_pos
  by_contra hnone
  have hzero :
      ∑ h ∈ Finset.Ico 2 N,
        (if h.Prime ∧ Z < h ∧ (N - h).Prime then Real.log ((N - h : ℕ) : ℝ) * lambdaD (Z ^ 2) h else 0) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro h hh
    have hlt : h < N := (Finset.mem_Ico.mp hh).2
    have hneg : ¬ (h.Prime ∧ Z < h ∧ (N - h).Prime) := by
      rintro ⟨hq, _, hp⟩
      exact hnone ⟨N - h, h, hp, hq, Nat.sub_add_cancel (le_of_lt hlt)⟩
    simp only [hneg, ↓reduceIte]
  linarith

/-! ### Theorem 4: Exact Finite-`N` Parity-Barrier Obstruction -/

theorem parityEven_nonneg {a : ℕ → ℝ} (ha : ∀ h, 0 ≤ a h) (h : ℕ) :
    0 ≤ parityEven a h :=
  mul_nonneg (ha h) (one_add_liouville_nonneg h)

theorem parityEven_prime (a : ℕ → ℝ) {q : ℕ} (hq : q.Prime) :
    parityEven a q = 0 := by
  unfold parityEven
  rw [liouville_prime hq]
  ring

theorem parity_even_obstruction (a w : ℕ → ℝ) (N Z : ℕ) :
    S1Z (parityEven a) w N Z + TZ (parityEven a) w N Z = 0 := by
  unfold S1Z TZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro h _
  have hcomb :
      parityEven a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * w h +
        parityEven a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * (Λ h - w h) =
      parityEven a h * ((if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * Λ h) := by
    ring
  rw [hcomb, squarefree_isZRough_vonMangoldt]
  by_cases hq : h.Prime ∧ Z < h
  · simp only [hq, ↓reduceIte, parityEven_prime a hq.1, zero_mul]
  · simp only [hq, ↓reduceIte, mul_zero]

theorem parity_even_liouville_vanishing (a : ℕ → ℝ) (N Z D : ℕ) :
    S1Z_star_seq (parityEven a) N Z D - L1Z_star_seq (parityEven a) N Z D = 0 := by
  unfold S1Z_star_seq L1Z_star_seq parityEven
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero ?_
  intro h _
  have hsq : liouville h ^ 2 = 1 := liouville_sq h
  have hzero : (1 + liouville h) * (1 - liouville h) = 0 := by
    nlinarith
  calc
    a h * (1 + liouville h) * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * lambdaD D h -
        a h * (1 + liouville h) * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) *
          lambdaD D h * liouville h
      = a h * (if Squarefree h ∧ isZRough Z h then (1 : ℝ) else 0) * lambdaD D h *
          ((1 + liouville h) * (1 - liouville h)) := by ring
    _ = 0 := by rw [hzero, mul_zero]

end GoldbachSieveBarrier

#print axioms GoldbachSieveBarrier.exact_positivity_identity
#print axioms GoldbachSieveBarrier.GZ_pos_iff_goldbach
#print axioms GoldbachSieveBarrier.fourth_root_factor_bound
#print axioms GoldbachSieveBarrier.lambdaD_prime
#print axioms GoldbachSieveBarrier.lambdaD_triple_prime_eq_neg
#print axioms GoldbachSieveBarrier.R3_surplus_nonneg
#print axioms GoldbachSieveBarrier.fourth_root_liouville_reduction
#print axioms GoldbachSieveBarrier.goldbach_from_liouville_gap
#print axioms GoldbachSieveBarrier.parity_even_obstruction
#print axioms GoldbachSieveBarrier.parity_even_liouville_vanishing
