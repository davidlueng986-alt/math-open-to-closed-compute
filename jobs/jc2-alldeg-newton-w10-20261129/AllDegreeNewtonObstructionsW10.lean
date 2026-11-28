import Mathlib

/-!
# Wave 10: All-Degree Global Newton-Polygon & Dicritical-Divisor Obstructions for `JC2`

This module formalizes genuine **all-degree** global polynomiality obstructions for the
2D Jacobian Conjecture (`JC2`) over any field `K` of characteristic `0`, strictly generalizing
Wave 9's half-plane obstruction to arbitrary weighted faces, dicritical (mixed-sign) weights,
and two-edge shared-vertex Newton polygons.

## Main Theorems (All Degrees, Zero `sorry`)
1. `weighted_homog_power_proportional` (**Theorem 1a**):
   For any integer weight `w = (u, v) : ℤ × ℤ` and nonzero `w`-homogeneous `f, g ∈ K[x, y]`
   of positive weights `d, e ≥ 1`, `jac f g = 0` implies `C c₁ * f ^ e = C c₂ * g ^ d`
   for some nonzero constants `c₁, c₂ ∈ K`.
2. `weighted_homog_opposite_sign_impossible` & `alldeg_opposite_sign_wDeg_obstruction` (**Theorem 1b**):
   In `K[x, y]`, it is **impossible** for nonzero `w`-homogeneous polynomials of opposite-sign
   weights `d > 0` and `-e < 0` to have `jac f g = 0` (fails in Laurent polynomials!).
   Consequently, no Keller pair `(P, Q)` with `wDeg u v P + wDeg u v Q > u + v` can have
   opposite-sign weighted degrees.
3. `alldeg_positive_weight_non_proper_power_obstruction` (**Theorem 2**):
   For any positive weights `u, v ≥ 1` and any `P ∈ K[x, y]` with `wDeg u v P ≥ u + v`
   whose `w`-leading form `wLead u v P` is **not** a proper power up to a constant in `K[x, y]`,
   no `Q ∈ K[x, y]` can satisfy `jac P Q = C α` (`α ≠ 0`).
4. `alldeg_coprime_corner_obstruction` (**Corollary 2B**, strictly generalizing Wave 9):
   If `wLead u v P = κ * x^a * y^b` with `u, v, a, b ≥ 1`, `Nat.Coprime a b`, `κ ≠ 0`,
   then `P` cannot belong to any polynomial Keller pair of any degree.
5. `alldeg_dicritical_mixed_weight_obstruction` (**Theorem 3**):
   For any mixed-sign dicritical weight `(u, -v')` (`u, v' ≥ 1`) and any `P ∈ K[x, y]` with
   `wDeg u (-v') P > max(0, u - v')`, `wLead u (-v') P` not a proper power up to a constant,
   and `∂_x P(x, 0)` not a nonzero constant, no `Q ∈ K[x, y]` can satisfy `jac P Q = C α` (`α ≠ 0`).
6. `alldeg_shared_vertex_homothety_ratio` & `alldeg_two_edge_coprime_power_obstruction` (**Theorem 4**):
   For any two positive weights `w₁, w₂` whose faces on `NP(P)` share a vertex `m ∈ P.support`
   with `wDeg wᵢ P ≥ uᵢ + vᵢ`, every Keller partner `Q` satisfies the exact homothety ratio
   `wDeg w₁ Q * wDeg w₂ P = wDeg w₂ Q * wDeg w₁ P`. If `wLead w₁ P` and `wLead w₂ P` share
   no common power exponent `r ≥ 2`, then no polynomial `Q` can satisfy `jac P Q = C α` (`α ≠ 0`).
-/

namespace JC2AllDegW10

open MvPolynomial

/-- Bivariate polynomials `K[x, y]` represented as `MvPolynomial (Fin 2) K`. -/
abbrev Poly2 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

/-- The 2D Jacobian / Poisson bracket `[P, Q] = P_x Q_y - P_y Q_x`. -/
noncomputable def jac {K : Type*} [CommRing K] (P Q : Poly2 K) : Poly2 K :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

/-- Integer `(u, v)`-weight of a bivariate monomial exponent `m : Fin 2 →₀ ℕ`. -/
def wWeight (u v : ℤ) (m : Fin 2 →₀ ℕ) : ℤ :=
  u * (m 0 : ℤ) + v * (m 1 : ℤ)

/-- `f` is `(u, v)`-weighted homogeneous of weight `d`. -/
def IsWeightedHomog {K : Type*} [CommSemiring K] (u v d : ℤ) (f : Poly2 K) : Prop :=
  ∀ m ∈ f.support, wWeight u v m = d

/-- The `(u, v)`-weighted degree of `f` (defined as `0` for `f = 0`). -/
noncomputable def wDeg {K : Type*} [CommSemiring K] (u v : ℤ) (f : Poly2 K) : ℤ :=
  if h : f.support.Nonempty then (f.support.image (wWeight u v)).max' (h.image _) else 0

/-- The `(u, v)`-leading form (top face polynomial) of `f`. -/
noncomputable def wLead {K : Type*} [CommSemiring K] (u v : ℤ) (f : Poly2 K) : Poly2 K :=
  ∑ m ∈ f.support.filter (fun m => wWeight u v m = wDeg u v f), monomial m (f.coeff m)

/-- `f` is an `r`-th power up to a nonzero scalar constant in `K[x, y]`. -/
def IsPowerUpToConst {K : Type*} [CommSemiring K] (r : ℕ) (f : Poly2 K) : Prop :=
  ∃ (c : K) (H : Poly2 K), c ≠ 0 ∧ f = C c * H ^ r

/-- `f` is a proper power (`r ≥ 2`) up to a nonzero scalar constant in `K[x, y]`. -/
def IsProperPowerUpToConst {K : Type*} [CommSemiring K] (f : Poly2 K) : Prop :=
  ∃ r : ℕ, 2 ≤ r ∧ IsPowerUpToConst r f

/-- Evaluation at `y = 0`, mapping `K[x, y] →ₐ[K] K[x]`. -/
noncomputable def evalY0 (K : Type*) [CommSemiring K] : Poly2 K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)

section BasicWeightLemmas

variable {K : Type*} [Field K]

lemma wWeight_zero (u v : ℤ) : wWeight u v 0 = 0 := by
  simp [wWeight]

lemma wWeight_add (u v : ℤ) (m n : Fin 2 →₀ ℕ) :
    wWeight u v (m + n) = wWeight u v m + wWeight u v n := by
  simp only [wWeight, Finsupp.add_apply, Nat.cast_add]
  ring

lemma wWeight_single_zero (u v : ℤ) (a : ℕ) :
    wWeight u v (Finsupp.single 0 a) = u * (a : ℤ) := by
  simp [wWeight]

lemma wWeight_single_one (u v : ℤ) (b : ℕ) :
    wWeight u v (Finsupp.single 1 b) = v * (b : ℤ) := by
  simp [wWeight]

lemma wWeight_le_wDeg {u v : ℤ} {f : Poly2 K} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    wWeight u v m ≤ wDeg u v f := by
  have hne : f.support.Nonempty := ⟨m, hm⟩
  simp only [wDeg, dif_pos hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm)

lemma exists_mem_support_wDeg {u v : ℤ} {f : Poly2 K} (hf : f ≠ 0) :
    ∃ m ∈ f.support, wWeight u v m = wDeg u v f := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hmem := Finset.max'_mem (f.support.image (wWeight u v)) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨m, hm, hwm⟩
  exact ⟨m, hm, by simpa [wDeg, dif_pos hne] using hwm⟩

lemma wDeg_le_of_forall {u v d : ℤ} {f : Poly2 K} (hf : f ≠ 0)
    (h : ∀ m ∈ f.support, wWeight u v m ≤ d) : wDeg u v f ≤ d := by
  rcases exists_mem_support_wDeg (u := u) (v := v) hf with ⟨m, hm, hwm⟩
  rw [← hwm]
  exact h m hm

lemma wDeg_eq_of_isWeightedHomog {u v d : ℤ} {f : Poly2 K} (hf : f ≠ 0)
    (h : IsWeightedHomog u v d f) : wDeg u v f = d := by
  rcases exists_mem_support_wDeg (u := u) (v := v) hf with ⟨m, hm, hwm⟩
  rw [← hwm]
  exact h m hm

lemma coeff_wLead (u v : ℤ) (f : Poly2 K) (m : Fin 2 →₀ ℕ) :
    (wLead u v f).coeff m = if wWeight u v m = wDeg u v f then f.coeff m else 0 := by
  classical
  simp only [wLead, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : wWeight u v m = wDeg u v f
  · rw [if_pos hm]
    by_cases hsup : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        simp [hbm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hsup, hm⟩)
    · have h0 : f.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hsup
      rw [h0]
      apply Finset.sum_eq_zero
      intro b hb
      by_cases hbm : b = m
      · subst hbm
        exact False.elim (hsup (Finset.mem_filter.mp hb).1)
      · simp [hbm]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro b hb
    have hbm : b ≠ m := by
      intro heq
      subst heq
      exact hm (Finset.mem_filter.mp hb).2
    simp [hbm]

lemma wLead_ne_zero {u v : ℤ} {f : Poly2 K} (hf : f ≠ 0) : wLead u v f ≠ 0 := by
  rcases exists_mem_support_wDeg (u := u) (v := v) hf with ⟨m, hm, hwm⟩
  intro h0
  have hc : (wLead u v f).coeff m = 0 := by rw [h0]; simp
  rw [coeff_wLead, if_pos hwm] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

lemma wLead_isWeightedHomog (u v : ℤ) (f : Poly2 K) :
    IsWeightedHomog u v (wDeg u v f) (wLead u v f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_wLead] at hm
  by_contra hne
  rw [if_neg hne] at hm
  exact hm rfl

lemma wLead_support_subset (u v : ℤ) (f : Poly2 K) :
    (wLead u v f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_wLead] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact False.elim (hm rfl)

lemma wDeg_wLead {u v : ℤ} {f : Poly2 K} (hf : f ≠ 0) :
    wDeg u v (wLead u v f) = wDeg u v f :=
  wDeg_eq_of_isWeightedHomog (wLead_ne_zero hf) (wLead_isWeightedHomog u v f)

lemma isWeightedHomog_mul {u v d₁ d₂ : ℤ} {f g : Poly2 K}
    (hf : IsWeightedHomog u v d₁ f) (hg : IsWeightedHomog u v d₂ g) :
    IsWeightedHomog u v (d₁ + d₂) (f * g) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hx1 : f.coeff x.1 ≠ 0 := left_ne_zero_of_mul hterm
  have hx2 : g.coeff x.2 ≠ 0 := right_ne_zero_of_mul hterm
  have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  rw [← hadd, wWeight_add, hf x.1 (MvPolynomial.mem_support_iff.mpr hx1),
    hg x.2 (MvPolynomial.mem_support_iff.mpr hx2)]

lemma isWeightedHomog_pow {u v d : ℤ} {f : Poly2 K} (hf : IsWeightedHomog u v d f) :
    ∀ k : ℕ, IsWeightedHomog u v ((k : ℤ) * d) (f ^ k)
  | 0 => by
    intro m hm
    have hm0 : m = 0 := by
      rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hm
      exact hm rfl
    subst hm0
    simp [wWeight_zero]
  | k + 1 => by
    rw [pow_succ]
    have hmul := isWeightedHomog_mul (isWeightedHomog_pow hf k) hf
    have heq : (k : ℤ) * d + d = ((k + 1 : ℕ) : ℤ) * d := by push_cast; ring
    simpa [heq] using hmul

lemma coeff_mul_eq_coeff_wLead_mul {u v : ℤ} {f g : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : wWeight u v m = wDeg u v f + wDeg u v g) :
    (f * g).coeff m = (wLead u v f * wLead u v g).coeff m := by
  simp only [MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hsum : wWeight u v x.1 + wWeight u v x.2 = wDeg u v f + wDeg u v g := by
    rw [← wWeight_add, hadd, hm]
  rw [coeff_wLead, coeff_wLead]
  by_cases hf0 : f.coeff x.1 = 0
  · simp [hf0]
  · by_cases hg0 : g.coeff x.2 = 0
    · simp [hg0]
    · have h1 : wWeight u v x.1 ≤ wDeg u v f :=
        wWeight_le_wDeg (MvPolynomial.mem_support_iff.mpr hf0)
      have h2 : wWeight u v x.2 ≤ wDeg u v g :=
        wWeight_le_wDeg (MvPolynomial.mem_support_iff.mpr hg0)
      have heq1 : wWeight u v x.1 = wDeg u v f := by linarith
      have heq2 : wWeight u v x.2 = wDeg u v g := by linarith
      simp [heq1, heq2]

lemma wDeg_mul_le (u v : ℤ) {f g : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (f * g).support) : wWeight u v m ≤ wDeg u v f + wDeg u v g := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h1 := wWeight_le_wDeg (u := u) (v := v)
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm))
  have h2 := wWeight_le_wDeg (u := u) (v := v)
    (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm))
  have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  rw [← hadd, wWeight_add]
  linarith

lemma wDeg_mul {u v : ℤ} {f g : Poly2 K} (hf : f ≠ 0) (hg : g ≠ 0) :
    wDeg u v (f * g) = wDeg u v f + wDeg u v g := by
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hle : wDeg u v (f * g) ≤ wDeg u v f + wDeg u v g :=
    wDeg_le_of_forall hfg (fun m hm => wDeg_mul_le u v hm)
  have hlead : wLead u v f * wLead u v g ≠ 0 :=
    mul_ne_zero (wLead_ne_zero hf) (wLead_ne_zero hg)
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hlead
  have hwm : wWeight u v m = wDeg u v f + wDeg u v g :=
    isWeightedHomog_mul (wLead_isWeightedHomog u v f) (wLead_isWeightedHomog u v g) m hm
  have hcm : (f * g).coeff m ≠ 0 := by
    rw [coeff_mul_eq_coeff_wLead_mul hwm]
    exact MvPolynomial.mem_support_iff.mp hm
  have hge : wDeg u v f + wDeg u v g ≤ wDeg u v (f * g) := by
    rw [← hwm]
    exact wWeight_le_wDeg (MvPolynomial.mem_support_iff.mpr hcm)
  linarith

lemma wLead_mul {u v : ℤ} {f g : Poly2 K} (hf : f ≠ 0) (hg : g ≠ 0) :
    wLead u v (f * g) = wLead u v f * wLead u v g := by
  ext m
  rw [coeff_wLead, wDeg_mul hf hg]
  by_cases hwm : wWeight u v m = wDeg u v f + wDeg u v g
  · rw [if_pos hwm, coeff_mul_eq_coeff_wLead_mul hwm]
  · rw [if_neg hwm]
    symm
    by_contra hne
    have hm : m ∈ (wLead u v f * wLead u v g).support := MvPolynomial.mem_support_iff.mpr hne
    exact hwm (isWeightedHomog_mul (wLead_isWeightedHomog u v f)
      (wLead_isWeightedHomog u v g) m hm)

lemma wDeg_C_mul {u v : ℤ} {c : K} {f : Poly2 K} (hc : c ≠ 0) (hf : f ≠ 0) :
    wDeg u v (C c * f) = wDeg u v f := by
  have hC : (C c : Poly2 K) ≠ 0 := by simp [hc]
  have hwC : wDeg u v (C c : Poly2 K) = 0 := by
    apply wDeg_eq_of_isWeightedHomog hC
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    by_contra hne
    have hm0 : m ≠ 0 := by
      intro h0; subst h0; exact hne (wWeight_zero u v)
    rw [if_neg (Ne.symm hm0)] at hm
    exact hm rfl
  rw [wDeg_mul hC hf, hwC, zero_add]

lemma wLead_C {u v : ℤ} (c : K) : wLead u v (C c : Poly2 K) = C c := by
  by_cases hc : c = 0
  · subst hc; simp [wLead]
  · have hC : (C c : Poly2 K) ≠ 0 := by simp [hc]
    have hwC : wDeg u v (C c : Poly2 K) = 0 := by
      apply wDeg_eq_of_isWeightedHomog hC
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
      by_contra hne
      have hm0 : m ≠ 0 := by
        intro h0; subst h0; exact hne (wWeight_zero u v)
      rw [if_neg (Ne.symm hm0)] at hm
      exact hm rfl
    ext m
    rw [coeff_wLead, hwC, MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp [wWeight_zero]
    · simp [Ne.symm hm]

lemma wLead_C_mul {u v : ℤ} {c : K} {f : Poly2 K} (hc : c ≠ 0) (hf : f ≠ 0) :
    wLead u v (C c * f) = C c * wLead u v f := by
  have hC : (C c : Poly2 K) ≠ 0 := by simp [hc]
  rw [wLead_mul hC hf, wLead_C]

lemma wDeg_pow {u v : ℤ} {f : Poly2 K} (hf : f ≠ 0) :
    ∀ k : ℕ, wDeg u v (f ^ k) = (k : ℤ) * wDeg u v f
  | 0 => by
    have h1 : (1 : Poly2 K) ≠ 0 := one_ne_zero
    simpa using (wDeg_eq_of_isWeightedHomog h1 (isWeightedHomog_pow (wLead_isWeightedHomog u v f) 0))
  | k + 1 => by
    rw [pow_succ, wDeg_mul (pow_ne_zero k hf) hf, wDeg_pow hf k]
    push_cast; ring

lemma wLead_pow {u v : ℤ} {f : Poly2 K} (hf : f ≠ 0) :
    ∀ k : ℕ, wLead u v (f ^ k) = (wLead u v f) ^ k
  | 0 => by simpa [C_1] using wLead_C (u := u) (v := v) (1 : K)
  | k + 1 => by
    rw [pow_succ, wLead_mul (pow_ne_zero k hf) hf, wLead_pow hf k, pow_succ]

lemma wDeg_sub_lt_of_wLead_eq {u v : ℤ} {f g : Poly2 K}
    (hd : wDeg u v f = wDeg u v g) (hl : wLead u v f = wLead u v g) (hfg : f - g ≠ 0) :
    wDeg u v (f - g) < wDeg u v f := by
  rcases exists_mem_support_wDeg (u := u) (v := v) hfg with ⟨m, hm, hwm⟩
  rw [← hwm]
  have hcm : (f - g).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hle : wWeight u v m ≤ wDeg u v f := by
    by_cases hfm : f.coeff m = 0
    · have hgm : g.coeff m ≠ 0 := by
        intro h0; exact hcm (by simp [hfm, h0])
      rw [hd]
      exact wWeight_le_wDeg (MvPolynomial.mem_support_iff.mpr hgm)
    · exact wWeight_le_wDeg (MvPolynomial.mem_support_iff.mpr hfm)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 : (wLead u v f).coeff m = f.coeff m := by rw [coeff_wLead, if_pos heq]
  have h2 : (wLead u v g).coeff m = g.coeff m := by rw [coeff_wLead, if_pos (heq.trans hd)]
  have h3 : f.coeff m = g.coeff m := by rw [← h1, ← h2, hl]
  exact hcm (by simp [h3])

lemma wDeg_nonneg_of_nonneg {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (f : Poly2 K) :
    0 ≤ wDeg u v f := by
  by_cases hf : f = 0
  · subst hf; simp [wDeg]
  · rcases exists_mem_support_wDeg (u := u) (v := v) hf with ⟨m, _, hwm⟩
    rw [← hwm, wWeight]
    positivity

lemma wDeg_pos_of_nonconst {u v : ℤ} (hu : 0 < u) (hv : 0 < v) {f : Poly2 K}
    (hnc : ∀ c : K, f ≠ C c) : 0 < wDeg u v f := by
  have hex : ∃ m ∈ f.support, m ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hnc (f.coeff 0)
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · have h0 : f.coeff m = 0 := by
        by_contra hc
        exact hm (hall m (MvPolynomial.mem_support_iff.mpr hc))
      simp [h0, MvPolynomial.coeff_C, Ne.symm hm]
  rcases hex with ⟨m, hm, hm0⟩
  have hle := wWeight_le_wDeg (u := u) (v := v) hm
  have hpos : 0 < wWeight u v m := by
    have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      apply hm0
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    rcases h01 with h0 | h1
    · have h0' : (1 : ℤ) ≤ (m 0 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h1' : (0 : ℤ) ≤ (m 1 : ℤ) := Nat.cast_nonneg _
      unfold wWeight; nlinarith
    · have h1' : (1 : ℤ) ≤ (m 1 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h1
      have h0' : (0 : ℤ) ≤ (m 0 : ℤ) := Nat.cast_nonneg _
      unfold wWeight; nlinarith
  linarith

end BasicWeightLemmas

section PDerivAndJacLemmas

variable {K : Type*} [Field K]

lemma coeff_pderiv_eq (i : Fin 2) (f : Poly2 K) (m : Fin 2 →₀ ℕ) :
    (pderiv i f).coeff m = ((m i + 1 : ℕ) : K) * f.coeff (m + Finsupp.single i 1) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : n = m + Finsupp.single i 1
    · subst h
      have hsub : m + Finsupp.single i 1 - Finsupp.single i 1 = m := add_tsub_cancel_right _ _
      rw [hsub, if_pos rfl, if_pos rfl]
      simp [mul_comm]
    · rw [if_neg h]
      by_cases h0 : n i = 0
      · simp [h0]
      · have hne : n - Finsupp.single i 1 ≠ m := by
          intro heq
          apply h
          rw [← heq]
          ext j
          by_cases hj : j = i
          · subst hj
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [hj]
        rw [if_neg hne, mul_zero]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]
    ring

lemma wWeight_pderiv_zero_le {u v : ℤ} {f : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (pderiv 0 f).support) : wWeight u v m ≤ wDeg u v f - u := by
  rw [MvPolynomial.mem_support_iff, coeff_pderiv_eq] at hm
  have h1 : f.coeff (m + Finsupp.single 0 1) ≠ 0 := right_ne_zero_of_mul hm
  have hle := wWeight_le_wDeg (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr h1)
  rw [wWeight_add, wWeight_single_zero] at hle
  linarith

lemma wWeight_pderiv_one_le {u v : ℤ} {f : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (pderiv 1 f).support) : wWeight u v m ≤ wDeg u v f - v := by
  rw [MvPolynomial.mem_support_iff, coeff_pderiv_eq] at hm
  have h1 : f.coeff (m + Finsupp.single 1 1) ≠ 0 := right_ne_zero_of_mul hm
  have hle := wWeight_le_wDeg (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr h1)
  rw [wWeight_add, wWeight_single_one] at hle
  linarith

lemma isWeightedHomog_pderiv_zero {u v d : ℤ} {f : Poly2 K} (hf : IsWeightedHomog u v d f) :
    IsWeightedHomog u v (d - u) (pderiv 0 f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderiv_eq] at hm
  have h1 : m + Finsupp.single 0 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw := hf _ h1
  rw [wWeight_add, wWeight_single_zero] at hw
  linarith

lemma isWeightedHomog_pderiv_one {u v d : ℤ} {f : Poly2 K} (hf : IsWeightedHomog u v d f) :
    IsWeightedHomog u v (d - v) (pderiv 1 f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderiv_eq] at hm
  have h1 : m + Finsupp.single 1 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw := hf _ h1
  rw [wWeight_add, wWeight_single_one] at hw
  linarith

lemma isWeightedHomog_jac {u v d e : ℤ} {f g : Poly2 K}
    (hf : IsWeightedHomog u v d f) (hg : IsWeightedHomog u v e g) :
    IsWeightedHomog u v (d + e - (u + v)) (jac f g) := by
  intro m hm
  unfold jac at hm
  have h1 : IsWeightedHomog u v (d + e - (u + v)) (pderiv 0 f * pderiv 1 g) := by
    have hmul := isWeightedHomog_mul (isWeightedHomog_pderiv_zero hf) (isWeightedHomog_pderiv_one hg)
    have heq : d - u + (e - v) = d + e - (u + v) := by ring
    simpa [heq] using hmul
  have h2 : IsWeightedHomog u v (d + e - (u + v)) (pderiv 1 f * pderiv 0 g) := by
    have hmul := isWeightedHomog_mul (isWeightedHomog_pderiv_one hf) (isWeightedHomog_pderiv_zero hg)
    have heq : d - v + (e - u) = d + e - (u + v) := by ring
    simpa [heq] using hmul
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hm
  by_cases ha : (pderiv 0 f * pderiv 1 g).coeff m = 0
  · have hb : (pderiv 1 f * pderiv 0 g).coeff m ≠ 0 := by
      intro h0; exact hm (by simp [ha, h0])
    exact h2 m (MvPolynomial.mem_support_iff.mpr hb)
  · exact h1 m (MvPolynomial.mem_support_iff.mpr ha)

lemma coeff_pderiv_zero_wLead {u v : ℤ} {f : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : wWeight u v m = wDeg u v f - u) :
    (pderiv 0 f).coeff m = (pderiv 0 (wLead u v f)).coeff m := by
  rw [coeff_pderiv_eq, coeff_pderiv_eq, coeff_wLead]
  have hw : wWeight u v (m + Finsupp.single 0 1) = wDeg u v f := by
    rw [wWeight_add, wWeight_single_zero, hm]; ring
  rw [if_pos hw]

lemma coeff_pderiv_one_wLead {u v : ℤ} {f : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : wWeight u v m = wDeg u v f - v) :
    (pderiv 1 f).coeff m = (pderiv 1 (wLead u v f)).coeff m := by
  rw [coeff_pderiv_eq, coeff_pderiv_eq, coeff_wLead]
  have hw : wWeight u v (m + Finsupp.single 1 1) = wDeg u v f := by
    rw [wWeight_add, wWeight_single_one, hm]; ring
  rw [if_pos hw]

lemma coeff_jac_top_eq {u v : ℤ} {P Q : Poly2 K} {m : Fin 2 →₀ ℕ}
    (hm : wWeight u v m = wDeg u v P + wDeg u v Q - (u + v)) :
    (jac P Q).coeff m = (jac (wLead u v P) (wLead u v Q)).coeff m := by
  simp only [jac, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hsum : wWeight u v x.1 + wWeight u v x.2 = wDeg u v P + wDeg u v Q - (u + v) := by
      rw [← wWeight_add, hadd, hm]
    by_cases h1 : (pderiv 0 P).coeff x.1 = 0
    · by_cases h1' : (pderiv 0 (wLead u v P)).coeff x.1 = 0
      · simp [h1, h1']
      · exfalso
        have hw1 : wWeight u v x.1 = wDeg u v P - u :=
          isWeightedHomog_pderiv_zero (wLead_isWeightedHomog u v P) x.1
            (MvPolynomial.mem_support_iff.mpr h1')
        rw [← coeff_pderiv_zero_wLead hw1] at h1'
        exact h1' h1
    · by_cases h2 : (pderiv 1 Q).coeff x.2 = 0
      · by_cases h2' : (pderiv 1 (wLead u v Q)).coeff x.2 = 0
        · simp [h2, h2']
        · exfalso
          have hw2 : wWeight u v x.2 = wDeg u v Q - v :=
            isWeightedHomog_pderiv_one (wLead_isWeightedHomog u v Q) x.2
              (MvPolynomial.mem_support_iff.mpr h2')
          rw [← coeff_pderiv_one_wLead hw2] at h2'
          exact h2' h2
      · have hle1 := wWeight_pderiv_zero_le (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr h1)
        have hle2 := wWeight_pderiv_one_le (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr h2)
        have heq1 : wWeight u v x.1 = wDeg u v P - u := by linarith
        have heq2 : wWeight u v x.2 = wDeg u v Q - v := by linarith
        rw [coeff_pderiv_zero_wLead heq1, coeff_pderiv_one_wLead heq2]
  · apply Finset.sum_congr rfl
    intro x hx
    have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hsum : wWeight u v x.1 + wWeight u v x.2 = wDeg u v P + wDeg u v Q - (u + v) := by
      rw [← wWeight_add, hadd, hm]
    by_cases h1 : (pderiv 1 P).coeff x.1 = 0
    · by_cases h1' : (pderiv 1 (wLead u v P)).coeff x.1 = 0
      · simp [h1, h1']
      · exfalso
        have hw1 : wWeight u v x.1 = wDeg u v P - v :=
          isWeightedHomog_pderiv_one (wLead_isWeightedHomog u v P) x.1
            (MvPolynomial.mem_support_iff.mpr h1')
        rw [← coeff_pderiv_one_wLead hw1] at h1'
        exact h1' h1
    · by_cases h2 : (pderiv 0 Q).coeff x.2 = 0
      · by_cases h2' : (pderiv 0 (wLead u v Q)).coeff x.2 = 0
        · simp [h2, h2']
        · exfalso
          have hw2 : wWeight u v x.2 = wDeg u v Q - u :=
            isWeightedHomog_pderiv_zero (wLead_isWeightedHomog u v Q) x.2
              (MvPolynomial.mem_support_iff.mpr h2')
          rw [← coeff_pderiv_zero_wLead hw2] at h2'
          exact h2' h2
      · have hle1 := wWeight_pderiv_one_le (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr h1)
        have hle2 := wWeight_pderiv_zero_le (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr h2)
        have heq1 : wWeight u v x.1 = wDeg u v P - v := by linarith
        have heq2 : wWeight u v x.2 = wDeg u v Q - u := by linarith
        rw [coeff_pderiv_one_wLead heq1, coeff_pderiv_zero_wLead heq2]

/-- **Fundamental Face-Vanishing Lemma**: If `[P, Q] = C α` and `wDeg P + wDeg Q > u + v`,
then the `(u, v)`-leading forms have vanishing Jacobian `[P_w, Q_w] = 0`. -/
theorem jac_wLead_eq_zero {u v : ℤ} {P Q : Poly2 K} {α : K}
    (hjac : jac P Q = C α) (hgt : u + v < wDeg u v P + wDeg u v Q) :
    jac (wLead u v P) (wLead u v Q) = 0 := by
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : wWeight u v m = wDeg u v P + wDeg u v Q - (u + v)
  · rw [← coeff_jac_top_eq hm, hjac, MvPolynomial.coeff_C]
    have hm0 : m ≠ 0 := by
      intro h0
      subst h0
      rw [wWeight_zero] at hm
      linarith
    rw [if_neg (Ne.symm hm0)]
  · by_contra hne
    have hsup : m ∈ (jac (wLead u v P) (wLead u v Q)).support :=
      MvPolynomial.mem_support_iff.mpr hne
    exact hm (isWeightedHomog_jac (wLead_isWeightedHomog u v P)
      (wLead_isWeightedHomog u v Q) m hsup)

lemma pderiv_pow_eq (i : Fin 2) (f : Poly2 K) :
    ∀ k : ℕ, pderiv i (f ^ k) = (k : Poly2 K) * f ^ (k - 1) * pderiv i f
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, Derivation.leibniz, pderiv_pow_eq i f (k + 1)]
    simp only [Nat.add_sub_cancel, smul_eq_mul]
    push_cast
    ring

lemma jac_sub_C_mul_pow (P Q : Poly2 K) (lam : K) (k : ℕ) :
    jac P (Q - C lam * P ^ k) = jac P Q := by
  unfold jac
  simp only [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, zero_mul,
    zero_add, pderiv_pow_eq]
  ring

lemma jac_sub_C (P Q : Poly2 K) (c : K) :
    jac P (Q - C c) = jac P Q := by
  unfold jac
  simp

lemma jac_C_right (P : Poly2 K) (c : K) : jac P (C c) = 0 := by
  unfold jac; simp

end PDerivAndJacLemmas

section WeightedEulerAndProportionality

variable {K : Type*} [Field K] [CharZero K]

lemma X_mul_pderiv_monomial (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : K) :
    (X i : Poly2 K) * pderiv i (monomial m c) = ((m i : ℕ) : Poly2 K) * monomial m c := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul]
  by_cases h0 : m i = 0
  · simp [h0]
  · have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [hj]
    rw [hadd, one_mul, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial, mul_comm]

/-- **Weighted Euler Identity**: For any `(u, v)`-weighted homogeneous `f` of weight `d`,
`u * x * f_x + v * y * f_y = d * f`. -/
theorem weighted_euler {u v d : ℤ} {f : Poly2 K} (hf : IsWeightedHomog u v d f) :
    (u : Poly2 K) * X 0 * pderiv 0 f + (v : Poly2 K) * X 1 * pderiv 1 f = (d : Poly2 K) * f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h0 := X_mul_pderiv_monomial (K := K) 0 m (f.coeff m)
  have h1 := X_mul_pderiv_monomial (K := K) 1 m (f.coeff m)
  have hwm : wWeight u v m = d := hf m hm
  have hcast : (u : Poly2 K) * ((m 0 : ℕ) : Poly2 K) + (v : Poly2 K) * ((m 1 : ℕ) : Poly2 K) =
      (d : Poly2 K) := by
    have : ((u * (m 0 : ℤ) + v * (m 1 : ℤ) : ℤ) : Poly2 K) = (d : Poly2 K) := by rw [← hwm]; rfl
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
  calc
    (u : Poly2 K) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (v : Poly2 K) * X 1 * pderiv 1 (monomial m (f.coeff m))
      = (u : Poly2 K) * (X 0 * pderiv 0 (monomial m (f.coeff m))) +
          (v : Poly2 K) * (X 1 * pderiv 1 (monomial m (f.coeff m))) := by ring
    _ = (u : Poly2 K) * (((m 0 : ℕ) : Poly2 K) * monomial m (f.coeff m)) +
          (v : Poly2 K) * (((m 1 : ℕ) : Poly2 K) * monomial m (f.coeff m)) := by rw [h0, h1]
    _ = ((u : Poly2 K) * ((m 0 : ℕ) : Poly2 K) + (v : Poly2 K) * ((m 1 : ℕ) : Poly2 K)) *
          monomial m (f.coeff m) := by ring
    _ = (d : Poly2 K) * monomial m (f.coeff m) := by rw [hcast]

/-- **Weighted-Homogeneous Derivative Proportionality**:
If `f, g` are `(u, v)`-homogeneous of weights `d, e` and `[f, g] = 0`, then
`d * f * g_x = e * g * f_x` and `d * f * g_y = e * g * f_y` for ALL `(u, v) : ℤ × ℤ`. -/
theorem pderiv_relation_of_jac_eq_zero {u v d e : ℤ} {f g : Poly2 K}
    (hf : IsWeightedHomog u v d f) (hg : IsWeightedHomog u v e g) (hjac : jac f g = 0) :
    (d : Poly2 K) * f * pderiv 0 g = (e : Poly2 K) * g * pderiv 0 f ∧
    (d : Poly2 K) * f * pderiv 1 g = (e : Poly2 K) * g * pderiv 1 f := by
  have hef := weighted_euler hf
  have heg := weighted_euler hg
  unfold jac at hjac
  constructor
  · have h1 : (d : Poly2 K) * f * pderiv 0 g - (e : Poly2 K) * g * pderiv 0 f =
        -(v : Poly2 K) * X 1 * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g) := by
      rw [← hef, ← heg]; ring
    rw [hjac, mul_zero] at h1
    exact sub_eq_zero.mp h1
  · have h2 : (d : Poly2 K) * f * pderiv 1 g - (e : Poly2 K) * g * pderiv 1 f =
        (u : Poly2 K) * X 0 * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g) := by
      rw [← hef, ← heg]; ring
    rw [hjac, mul_zero] at h2
    exact sub_eq_zero.mp h2

lemma poly_natDegree_eq_zero_of_deriv_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : Polynomial R} (hp : p.derivative = 0) : p.natDegree = 0 := by
  by_contra hne
  have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
  have hc : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : R) * p.leadingCoeff := by
    rw [Polynomial.coeff_derivative]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hpos
    rw [hsub, Polynomial.leadingCoeff, mul_comm]
  rw [hp, Polynomial.coeff_zero] at hc
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h0
    have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    subst hp0; simp at hne
  have hd0 : (p.natDegree : R) = 0 := (mul_eq_zero.mp hc.symm).resolve_right hlc
  exact hne (Nat.cast_eq_zero.mp hd0)

lemma poly_natDegree_eq_of_deriv_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p q : Polynomial R} (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : p * q.derivative = p.derivative * q) : p.natDegree = q.natDegree := by
  by_cases hpd : p.natDegree = 0
  · have hpd0 : p.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hpd, Polynomial.derivative_C]
    rw [hpd0, zero_mul] at heq
    have hqd0 : q.derivative = 0 := (mul_eq_zero.mp heq).resolve_left hp
    rw [hpd, poly_natDegree_eq_zero_of_deriv_eq_zero hqd0]
  · by_cases hqd : q.natDegree = 0
    · have hqd0 : q.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqd, Polynomial.derivative_C]
      rw [hqd0, mul_zero] at heq
      have hpd0 : p.derivative = 0 := (mul_eq_zero.mp heq.symm).resolve_right hq
      exact False.elim (hpd (poly_natDegree_eq_zero_of_deriv_eq_zero hpd0))
    · have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hpd
      have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero hqd
      have hdeg_pd : p.derivative.natDegree = p.natDegree - 1 := by
        apply le_antisymm Polynomial.natDegree_derivative_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp_pos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hpd)
      have hdeg_qd : q.derivative.natDegree = q.natDegree - 1 := by
        apply le_antisymm Polynomial.natDegree_derivative_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hq_pos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr hqd)
      have hlc_pd : p.derivative.leadingCoeff = p.leadingCoeff * (p.natDegree : R) := by
        rw [Polynomial.leadingCoeff, hdeg_pd, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hp_pos, Polynomial.leadingCoeff]
      have hlc_qd : q.derivative.leadingCoeff = q.leadingCoeff * (q.natDegree : R) := by
        rw [Polynomial.leadingCoeff, hdeg_qd, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hq_pos, Polynomial.leadingCoeff]
      have hlc := congrArg Polynomial.leadingCoeff heq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_pd, hlc_qd] at hlc
      have hmul : p.leadingCoeff * q.leadingCoeff * (q.natDegree : R) =
          p.leadingCoeff * q.leadingCoeff * (p.natDegree : R) := by
        linear_combination hlc
      have hne : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
        mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
          (Polynomial.leadingCoeff_ne_zero.mpr hq)
      have hcast : (q.natDegree : R) = (p.natDegree : R) := mul_left_cancel₀ hne hmul
      exact (Nat.cast_injective hcast).symm

lemma poly_proportional_of_deriv_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p q : Polynomial R} (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : p * q.derivative = p.derivative * q) :
    Polynomial.C q.leadingCoeff * p = Polynomial.C p.leadingCoeff * q := by
  have hdeg := poly_natDegree_eq_of_deriv_eq hp hq heq
  set h := Polynomial.C q.leadingCoeff * p - Polynomial.C p.leadingCoeff * q
  suffices h0 : h = 0 from sub_eq_zero.mp h0
  by_contra hne
  have hderiv : h * q.derivative = h.derivative * q := by
    simp only [h, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
    linear_combination Polynomial.C q.leadingCoeff * heq
  have hdegh : h.natDegree = q.natDegree := poly_natDegree_eq_of_deriv_eq hne hq hderiv
  have hcoeff : h.coeff q.natDegree = 0 := by
    simp only [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hdeg, Polynomial.leadingCoeff]
    rw [hdeg]
    ring
  have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.leadingCoeff, hdegh] at hlc_ne
  exact hlc_ne hcoeff

lemma finSuccEquiv_one_pderiv_zero (f : Poly2 K) :
    Polynomial.derivative (MvPolynomial.finSuccEquiv K 1 f) =
      MvPolynomial.finSuccEquiv K 1 (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, map_mul, map_mul, Polynomial.derivative_mul, hp]
    fin_cases i
    · simp only [Fin.zero_eta, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
        MvPolynomial.finSuccEquiv_X_zero, Polynomial.derivative_X, map_one, mul_one]
      ring
    · simp only [Fin.mk_one, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_eq_mul, mul_zero, add_zero, MvPolynomial.finSuccEquiv_X_succ,
        Polynomial.derivative_C, mul_zero, add_zero]
      ring

lemma finSuccEquiv_zero_pderiv_zero (g : MvPolynomial (Fin 1) K) :
    Polynomial.derivative
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0))
          (MvPolynomial.finSuccEquiv K 0 g)) =
      Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0))
        (MvPolynomial.finSuccEquiv K 0 (pderiv 0 g)) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    rw [Derivation.leibniz, map_add, map_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    simp only [Fin.zero_eta, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
      MvPolynomial.finSuccEquiv_X_zero, Polynomial.mapAlgEquiv_apply, Polynomial.map_X,
      Polynomial.derivative_X, map_one, mul_one]
    ring

lemma pderiv_one_finSuccEquiv_symm_C (g : MvPolynomial (Fin 1) K) :
    pderiv 1 ((MvPolynomial.finSuccEquiv K 1).symm (Polynomial.C g)) =
      (MvPolynomial.finSuccEquiv K 1).symm (Polynomial.C (pderiv 0 g)) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    have hC : (MvPolynomial.finSuccEquiv K 1).symm (Polynomial.C (C a)) = C a := by
      apply (MvPolynomial.finSuccEquiv K 1).injective
      simp
    simp [hC]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    have hX : (MvPolynomial.finSuccEquiv K 1).symm (Polynomial.C (X 0)) = X 1 := by
      apply (MvPolynomial.finSuccEquiv K 1).injective
      simp [MvPolynomial.finSuccEquiv_X_succ]
    rw [Derivation.leibniz, map_mul, map_mul, map_add, map_mul, map_mul, Derivation.leibniz,
      hp, hX]
    simp only [Fin.zero_eta, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, map_one, mul_one]
    ring

/-- **Bivariate Derivative Proportionality**:
If `A, B ∈ K[x, y]` are nonzero and satisfy `A * B_x = A_x * B` and `A * B_y = A_y * B`,
then `C c₁ * A = C c₂ * B` for some nonzero constants `c₁, c₂ ∈ K`. -/
theorem poly2_proportional_of_pderiv_eq {A B : Poly2 K} (hA : A ≠ 0) (hB : B ≠ 0)
    (hx : A * pderiv 0 B = pderiv 0 A * B) (hy : A * pderiv 1 B = pderiv 1 A * B) :
    ∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ C c₁ * A = C c₂ * B := by
  let e1 := MvPolynomial.finSuccEquiv K 1
  have hAe : e1 A ≠ 0 := by intro h; exact hA (e1.injective (by simpa using h))
  have hBe : e1 B ≠ 0 := by intro h; exact hB (e1.injective (by simpa using h))
  have hdx : e1 A * (e1 B).derivative = (e1 A).derivative * e1 B := by
    rw [finSuccEquiv_one_pderiv_zero, finSuccEquiv_one_pderiv_zero, ← map_mul, ← map_mul, hx]
  have hprop1 := poly_proportional_of_deriv_eq hAe hBe hdx
  set a : MvPolynomial (Fin 1) K := (e1 B).leadingCoeff
  set b : MvPolynomial (Fin 1) K := (e1 A).leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBe
  have hb0 : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAe
  set a' : Poly2 K := e1.symm (Polynomial.C a)
  set b' : Poly2 K := e1.symm (Polynomial.C b)
  have hb'0 : b' ≠ 0 := by
    intro h
    apply hb0
    have := congrArg e1 h
    simp only [b', AlgEquiv.apply_symm_apply, map_zero] at this
    exact Polynomial.C_eq_zero.mp this
  have hab : a' * A = b' * B := by
    apply e1.injective
    simpa [a', b', map_mul] using hprop1
  have hdy : pderiv 1 (a' * A) = pderiv 1 (b' * B) := congrArg (pderiv 1) hab
  simp only [Derivation.leibniz, smul_eq_mul] at hdy
  have hstep1 : pderiv 1 a' * A * A = pderiv 1 b' * B * A := by
    have hcancel : a' * pderiv 1 A * A = b' * pderiv 1 B * A := by
      calc a' * pderiv 1 A * A = (a' * A) * pderiv 1 A := by ring
        _ = (b' * B) * pderiv 1 A := by rw [hab]
        _ = b' * (pderiv 1 A * B) := by ring
        _ = b' * (A * pderiv 1 B) := by rw [← hy]
        _ = b' * pderiv 1 B * A := by ring
    linear_combination A * hdy - hcancel
  have hstep2 : pderiv 1 a' * A = pderiv 1 b' * B := mul_right_cancel₀ hA hstep1
  have hstep3 : pderiv 1 a' * b' * B = pderiv 1 b' * a' * B := by
    calc pderiv 1 a' * b' * B = pderiv 1 a' * (b' * B) := by ring
      _ = pderiv 1 a' * (a' * A) := by rw [← hab]
      _ = a' * (pderiv 1 a' * A) := by ring
      _ = a' * (pderiv 1 b' * B) := by rw [hstep2]
      _ = pderiv 1 b' * a' * B := by ring
  have hstep4 : pderiv 1 a' * b' = pderiv 1 b' * a' := mul_right_cancel₀ hB hstep3
  have hab_pderiv : pderiv 0 a * b = pderiv 0 b * a := by
    have h1 := congrArg e1 hstep4
    simp only [a', b', pderiv_one_finSuccEquiv_symm_C, map_mul, AlgEquiv.apply_symm_apply,
      ← Polynomial.C_mul] at h1
    exact Polynomial.C_injective h1
  let e0 := (MvPolynomial.finSuccEquiv K 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))
  have hae0 : e0 a ≠ 0 := by intro h; exact ha0 (e0.injective (by simpa using h))
  have hbe0 : e0 b ≠ 0 := by intro h; exact hb0 (e0.injective (by simpa using h))
  have hda0 : e0 a * (e0 b).derivative = (e0 a).derivative * e0 b := by
    have h' : a * pderiv 0 b = pderiv 0 a * b := by linear_combination -hab_pderiv
    simpa only [e0, AlgEquiv.trans_apply, finSuccEquiv_zero_pderiv_zero, ← map_mul] using
      congrArg e0 h'
  have hprop2 := poly_proportional_of_deriv_eq hae0 hbe0 hda0
  set c₁ : K := (e0 b).leadingCoeff
  set c₂ : K := (e0 a).leadingCoeff
  have hc₁ : c₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hbe0
  have hc₂ : c₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hae0
  have hab_const : C c₁ * a = C c₂ * b := by
    apply e0.injective
    have he0C : ∀ c : K, e0 (C c) = Polynomial.C c := fun c => by
      simp [e0, Polynomial.mapAlgEquiv_apply]
    simpa [map_mul, he0C] using hprop2
  have hab'_const : C c₁ * a' = C c₂ * b' := by
    apply e1.injective
    have he1C : ∀ c : K, e1 (C c) = Polynomial.C (C c) := fun c => by simp [e1]
    simp only [a', b', map_mul, AlgEquiv.apply_symm_apply, he1C, ← Polynomial.C_mul, hab_const]
  have hfinal : b' * (C c₂ * A) = b' * (C c₁ * B) := by
    calc b' * (C c₂ * A) = (C c₂ * b') * A := by ring
      _ = (C c₁ * a') * A := by rw [← hab'_const]
      _ = C c₁ * (a' * A) := by ring
      _ = C c₁ * (b' * B) := by rw [hab]
      _ = b' * (C c₁ * B) := by ring
  exact ⟨c₂, c₁, hc₂, hc₁, mul_left_cancel₀ hb'0 hfinal⟩

/-- **Theorem 1a (All-Degree Weighted-Homogeneous Exact Power-Proportionality)**:
For any integer weight `(u, v) : ℤ × ℤ` and nonzero `(u, v)`-homogeneous polynomials
`f, g ∈ K[x, y]` of positive weights `d, e ≥ 1`, `jac f g = 0` implies
`C c₁ * f ^ e = C c₂ * g ^ d` for nonzero `c₁, c₂ ∈ K`. -/
theorem weighted_homog_power_proportional {u v : ℤ} {d e : ℕ} {f g : Poly2 K}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : IsWeightedHomog u v (d : ℤ) f) (hg : IsWeightedHomog u v (e : ℤ) g)
    (hjac : jac f g = 0) :
    ∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ C c₁ * f ^ e = C c₂ * g ^ d := by
  have ⟨hx, hy⟩ := pderiv_relation_of_jac_eq_zero hf hg hjac
  have hfe : f ^ e ≠ 0 := pow_ne_zero e hf0
  have hgd : g ^ d ≠ 0 := pow_ne_zero d hg0
  have hpx : f ^ e * pderiv 0 (g ^ d) = pderiv 0 (f ^ e) * g ^ d := by
    rw [pderiv_pow_eq, pderiv_pow_eq]
    have hpowf : f ^ e = f ^ (e - 1) * f := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hpowg : g ^ d = g ^ (d - 1) * g := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    calc f ^ e * ((d : Poly2 K) * g ^ (d - 1) * pderiv 0 g)
        = f ^ (e - 1) * g ^ (d - 1) * (((d : ℤ) : Poly2 K) * f * pderiv 0 g) := by
            rw [hpowf]; push_cast; ring
      _ = f ^ (e - 1) * g ^ (d - 1) * (((e : ℤ) : Poly2 K) * g * pderiv 0 f) := by rw [hx]
      _ = (e : Poly2 K) * f ^ (e - 1) * pderiv 0 f * g ^ d := by
            rw [hpowg]; push_cast; ring
  have hpy : f ^ e * pderiv 1 (g ^ d) = pderiv 1 (f ^ e) * g ^ d := by
    rw [pderiv_pow_eq, pderiv_pow_eq]
    have hpowf : f ^ e = f ^ (e - 1) * f := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hpowg : g ^ d = g ^ (d - 1) * g := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    calc f ^ e * ((d : Poly2 K) * g ^ (d - 1) * pderiv 1 g)
        = f ^ (e - 1) * g ^ (d - 1) * (((d : ℤ) : Poly2 K) * f * pderiv 1 g) := by
            rw [hpowf]; push_cast; ring
      _ = f ^ (e - 1) * g ^ (d - 1) * (((e : ℤ) : Poly2 K) * g * pderiv 1 f) := by rw [hy]
      _ = (e : Poly2 K) * f ^ (e - 1) * pderiv 1 f * g ^ d := by
            rw [hpowg]; push_cast; ring
  exact poly2_proportional_of_pderiv_eq hfe hgd hpx hpy

lemma eq_C_of_pderiv_eq_zero {f : Poly2 K} (hx : pderiv 0 f = 0) (hy : pderiv 1 f = 0) :
    f = C (f.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      apply hm
      ext i; fin_cases i
      · exact hboth.1
      · exact hboth.2
    rcases h01 with h0 | h1
    · let m' := m - Finsupp.single 0 1
      have hadd : m' + Finsupp.single 0 1 = m := by
        ext i; fin_cases i
        · simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [m']
      have hc := congrArg (fun p => MvPolynomial.coeff m' p) hx
      rw [coeff_pderiv_eq, hadd, MvPolynomial.coeff_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    · let m' := m - Finsupp.single 1 1
      have hadd : m' + Finsupp.single 1 1 = m := by
        ext i; fin_cases i
        · simp [m']
        · simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have hc := congrArg (fun p => MvPolynomial.coeff m' p) hy
      rw [coeff_pderiv_eq, hadd, MvPolynomial.coeff_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- **Theorem 1b (Opposite-Sign Global Polynomiality Obstruction)**:
In `K[x, y]`, nonzero `(u, v)`-homogeneous polynomials `f, g` of opposite-sign weights
`d > 0` and `-e < 0` can NEVER satisfy `[f, g] = 0`.
(This fails in Laurent polynomials `K[x^±1, y^±1]`.) -/
theorem weighted_homog_opposite_sign_impossible {u v : ℤ} {d e : ℕ} {f g : Poly2 K}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : IsWeightedHomog u v (d : ℤ) f) (hg : IsWeightedHomog u v (-(e : ℤ)) g) :
    jac f g ≠ 0 := by
  intro hjac
  have ⟨hx, hy⟩ := pderiv_relation_of_jac_eq_zero hf hg hjac
  have hprod_x : pderiv 0 (f ^ e * g ^ d) = 0 := by
    rw [Derivation.leibniz, pderiv_pow_eq, pderiv_pow_eq]
    have hpowf : f ^ e = f ^ (e - 1) * f := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hpowg : g ^ d = g ^ (d - 1) * g := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    have hsum : ((d : ℤ) : Poly2 K) * f * pderiv 0 g + ((e : ℤ) : Poly2 K) * g * pderiv 0 f = 0 := by
      have : ((d : ℤ) : Poly2 K) * f * pderiv 0 g = -((e : ℤ) : Poly2 K) * g * pderiv 0 f := by
        simpa [Int.cast_neg] using hx
      linear_combination this
    calc f ^ e • ((d : Poly2 K) * g ^ (d - 1) * pderiv 0 g) +
          g ^ d • ((e : Poly2 K) * f ^ (e - 1) * pderiv 0 f)
        = f ^ (e - 1) * g ^ (d - 1) *
            (((d : ℤ) : Poly2 K) * f * pderiv 0 g + ((e : ℤ) : Poly2 K) * g * pderiv 0 f) := by
          simp only [smul_eq_mul]; rw [hpowf, hpowg]; push_cast; ring
      _ = 0 := by rw [hsum, mul_zero]
  have hprod_y : pderiv 1 (f ^ e * g ^ d) = 0 := by
    rw [Derivation.leibniz, pderiv_pow_eq, pderiv_pow_eq]
    have hpowf : f ^ e = f ^ (e - 1) * f := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hpowg : g ^ d = g ^ (d - 1) * g := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    have hsum : ((d : ℤ) : Poly2 K) * f * pderiv 1 g + ((e : ℤ) : Poly2 K) * g * pderiv 1 f = 0 := by
      have : ((d : ℤ) : Poly2 K) * f * pderiv 1 g = -((e : ℤ) : Poly2 K) * g * pderiv 1 f := by
        simpa [Int.cast_neg] using hy
      linear_combination this
    calc f ^ e • ((d : Poly2 K) * g ^ (d - 1) * pderiv 1 g) +
          g ^ d • ((e : Poly2 K) * f ^ (e - 1) * pderiv 1 f)
        = f ^ (e - 1) * g ^ (d - 1) *
            (((d : ℤ) : Poly2 K) * f * pderiv 1 g + ((e : ℤ) : Poly2 K) * g * pderiv 1 f) := by
          simp only [smul_eq_mul]; rw [hpowf, hpowg]; push_cast; ring
      _ = 0 := by rw [hsum, mul_zero]
  have hconst : f ^ e * g ^ d = C ((f ^ e * g ^ d).coeff 0) :=
    eq_C_of_pderiv_eq_zero hprod_x hprod_y
  have hprod_ne : f ^ e * g ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e hf0) (pow_ne_zero d hg0)
  have hc0 : (f ^ e * g ^ d).coeff 0 ≠ 0 := by
    intro h0; apply hprod_ne; rw [hconst, h0, map_zero]
  have hdeg0 : wDeg 1 1 (f ^ e * g ^ d) = 0 := by
    rw [hconst]
    have h := wDeg_C_mul (u := 1) (v := 1) hc0 (one_ne_zero : (1 : Poly2 K) ≠ 0)
    have h1 : wDeg 1 1 (1 : Poly2 K) = 0 := by
      apply wDeg_eq_of_isWeightedHomog one_ne_zero
      intro m hm
      have hm0 : m = 0 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
        by_contra hne; rw [if_neg (Ne.symm hne)] at hm; exact hm rfl
      subst hm0; simp [wWeight_zero]
    simpa [mul_one, h1] using h
  rw [wDeg_mul (pow_ne_zero e hf0) (pow_ne_zero d hg0), wDeg_pow hf0 e, wDeg_pow hg0 d] at hdeg0
  have hnnf : 0 ≤ wDeg 1 1 f := wDeg_nonneg_of_nonneg (by norm_num) (by norm_num) f
  have hnng : 0 ≤ wDeg 1 1 g := wDeg_nonneg_of_nonneg (by norm_num) (by norm_num) g
  have hdegf0 : wDeg 1 1 f = 0 := by
    have he' : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
    have hd' : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith
  have hfC : f = C (f.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      by_contra hmc
      have hle := wWeight_le_wDeg (u := 1) (v := 1) (MvPolynomial.mem_support_iff.mpr hmc)
      rw [hdegf0] at hle
      have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
        by_contra hb; push_neg at hb; apply hm; ext i; fin_cases i <;> [exact hb.1; exact hb.2]
      rcases h01 with h0 | h1
      · unfold wWeight at hle; omega
      · unfold wWeight at hle; omega
  have hwf0 : wDeg u v f = 0 := by
    apply wDeg_eq_of_isWeightedHomog hf0
    intro m hm
    rw [hfC, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    by_contra hne
    have hm0 : m ≠ 0 := fun h0 => hne (by subst h0; exact wWeight_zero u v)
    rw [if_neg (Ne.symm hm0)] at hm
    exact hm rfl
  have hwf_d : wDeg u v f = (d : ℤ) := wDeg_eq_of_isWeightedHomog hf0 hf
  omega

/-- **Corollary (All-Degree Opposite-Sign Weighted-Degree Obstruction for Keller Pairs)**:
No polynomial Keller pair `(P, Q)` with `wDeg u v P + wDeg u v Q > u + v` can have
`wDeg u v P > 0` and `wDeg u v Q < 0`. -/
theorem alldeg_opposite_sign_wDeg_obstruction {u v : ℤ} {P Q : Poly2 K} {α : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hjac : jac P Q = C α)
    (hgt : u + v < wDeg u v P + wDeg u v Q)
    (hdP : 0 < wDeg u v P) (hdQ : wDeg u v Q < 0) : False := by
  have hlead0 := jac_wLead_eq_zero hjac hgt
  set d : ℕ := (wDeg u v P).toNat
  set e : ℕ := (-wDeg u v Q).toNat
  have hd : 1 ≤ d := by omega
  have he : 1 ≤ e := by omega
  have hdeq : (d : ℤ) = wDeg u v P := Int.toNat_of_nonneg (le_of_lt hdP)
  have heeq : -(e : ℤ) = wDeg u v Q := by
    have : (e : ℤ) = -wDeg u v Q := Int.toNat_of_nonneg (by linarith)
    linarith
  have hLP := wLead_isWeightedHomog u v P
  have hLQ := wLead_isWeightedHomog u v Q
  rw [← hdeq] at hLP
  rw [← heeq] at hLQ
  exact weighted_homog_opposite_sign_impossible hd he (wLead_ne_zero hP) (wLead_ne_zero hQ)
    hLP hLQ hlead0

end WeightedEulerAndProportionality

section UFDAndDescent

variable {K : Type*} [Field K] [CharZero K]

lemma isUnit_iff_exists_C {u : Poly2 K} : IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = C c := by
  constructor
  · intro hu
    rcases hu.exists_right_inv with ⟨v, hv⟩
    have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at hv; exact zero_ne_one hv
    have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at hv; exact zero_ne_one hv
    have h1 : wDeg 1 1 (u * v) = 0 := by
      rw [hv]
      apply wDeg_eq_of_isWeightedHomog one_ne_zero
      intro m hm
      have hm0 : m = 0 := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
        by_contra hne; rw [if_neg (Ne.symm hne)] at hm; exact hm rfl
      subst hm0; simp [wWeight_zero]
    rw [wDeg_mul hu0 hv0] at h1
    have hnu : 0 ≤ wDeg 1 1 u := wDeg_nonneg_of_nonneg (by norm_num) (by norm_num) u
    have hnv : 0 ≤ wDeg 1 1 v := wDeg_nonneg_of_nonneg (by norm_num) (by norm_num) v
    have hdu : wDeg 1 1 u = 0 := by linarith
    have huC : u = C (u.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hmc
        have hle := wWeight_le_wDeg (u := 1) (v := 1) (MvPolynomial.mem_support_iff.mpr hmc)
        rw [hdu] at hle
        have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
          by_contra hb; push_neg at hb; apply hm; ext i; fin_cases i <;> [exact hb.1; exact hb.2]
        rcases h01 with h0 | h1
        · unfold wWeight at hle; omega
        · unfold wWeight at hle; omega
    have hc0 : u.coeff 0 ≠ 0 := by
      intro h0; apply hu0; rw [huC, h0, map_zero]
    exact ⟨u.coeff 0, hc0, huC⟩
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map C

/-- **UFD Power-Extraction Lemma**: If `C c₁ * a ^ e = C c₂ * b ^ d` in `K[x, y]` with
`a, b ≠ 0`, `c₁, c₂ ≠ 0`, `d, e ≥ 1`, then letting `r = d / gcd(d, e)`, `a` is an `r`-th
power up to a nonzero scalar constant in `K[x, y]`. -/
theorem exists_const_mul_pow_of_pow_proportional {a b : Poly2 K} {c₁ c₂ : K} {d e : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hd : 1 ≤ d) (_he : 1 ≤ e)
    (heq : C c₁ * a ^ e = C c₂ * b ^ d) :
    IsPowerUpToConst (d / Nat.gcd d e) a := by
  classical
  letI : NormalizationMonoid (Poly2 K) := UniqueFactorizationMonoid.normalizationMonoid
  have hassoc : Associated (a ^ e) (b ^ d) := by
    refine ⟨(Units.mk0 (c₁ / c₂) (div_ne_zero hc₁ hc₂)).map C.toMonoidHom, ?_⟩
    change a ^ e * C (c₁ / c₂) = b ^ d
    have hdiv : C (c₁ / c₂) = C c₂⁻¹ * C c₁ := by rw [div_eq_inv_mul, map_mul]
    rw [hdiv]
    calc a ^ e * (C c₂⁻¹ * C c₁) = C c₂⁻¹ * (C c₁ * a ^ e) := by ring
      _ = C c₂⁻¹ * (C c₂ * b ^ d) := by rw [heq]
      _ = (C c₂⁻¹ * C c₂) * b ^ d := by ring
      _ = C (c₂⁻¹ * c₂) * b ^ d := by rw [← map_mul]
      _ = b ^ d := by rw [inv_mul_cancel₀ hc₂, map_one, one_mul]
  have hfac : UniqueFactorizationMonoid.normalizedFactors (a ^ e) =
      UniqueFactorizationMonoid.normalizedFactors (b ^ d) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      (pow_ne_zero e ha) (pow_ne_zero d hb)).mp hassoc
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at hfac
  set F := UniqueFactorizationMonoid.normalizedFactors a
  set G := UniqueFactorizationMonoid.normalizedFactors b
  set g := Nat.gcd d e
  set r := d / g
  set s := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e (by omega)
  have hcop : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hg
  have hdvd : ∀ p : Poly2 K, r ∣ F.count p := by
    intro p
    have hc := congrArg (Multiset.count p) hfac
    simp only [Multiset.count_nsmul] at hc
    have hdr : r * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
    have hes : s * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
    have hsc : s * F.count p = r * G.count p := by
      have hmul : g * (s * F.count p) = g * (r * G.count p) := by
        calc g * (s * F.count p) = (s * g) * F.count p := by ring
          _ = e * F.count p := by rw [hes]
          _ = d * G.count p := hc
          _ = (r * g) * G.count p := by rw [← hdr]
          _ = g * (r * G.count p) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg hmul
    have hr_dvd : r ∣ s * F.count p := ⟨G.count p, hsc⟩
    exact hcop.dvd_of_dvd_mul_left hr_dvd
  set F' : Multiset (Poly2 K) :=
    F.toFinset.sum (fun p => Multiset.replicate (F.count p / r) p)
  have hnsmul : r • F' = F := by
    ext q
    rw [Multiset.count_nsmul]
    have hcountF' : F'.count q = ∑ p ∈ F.toFinset, (Multiset.replicate (F.count p / r) p).count q := by
      simp only [F', Multiset.count_sum']
    rw [hcountF']
    by_cases hq : q ∈ F.toFinset
    · rw [Finset.sum_eq_single q]
      · simp only [Multiset.count_replicate_self]
        exact Nat.mul_div_cancel' (hdvd q)
      · intro p _ hpq
        rw [Multiset.count_replicate, if_neg (Ne.symm hpq)]
      · intro hnot
        exact False.elim (hnot hq)
    · have hq0 : F.count q = 0 := Multiset.count_eq_zero.mpr (by simpa using hq)
      rw [hq0]
      have hsum0 : ∑ p ∈ F.toFinset, (Multiset.replicate (F.count p / r) p).count q = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hpq : p ≠ q := fun heq => hq (heq ▸ hp)
        rw [Multiset.count_replicate, if_neg (Ne.symm hpq)]
      rw [hsum0, mul_zero]
  set H : Poly2 K := F'.prod
  have hHr : H ^ r = F.prod := by
    rw [← hnsmul, Multiset.prod_nsmul]
  have hassoc_a : Associated (H ^ r) a := by
    rw [hHr]
    exact UniqueFactorizationMonoid.normalizedFactors_prod ha
  rcases hassoc_a with ⟨u, hu⟩
  rcases isUnit_iff_exists_C.mp u.isUnit with ⟨c, hc, huc⟩
  refine ⟨c, H, hc, ?_⟩
  rw [← hu, huc, mul_comm]

lemma wLead_eq_C_mul_pow_of_dvd {u v : ℤ} {d k : ℕ} {f g : Poly2 K}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf : IsWeightedHomog u v (d : ℤ) f) (hg : IsWeightedHomog u v ((k * d : ℕ) : ℤ) g)
    (hjac : jac f g = 0) :
    ∃ lam : K, lam ≠ 0 ∧ g = C lam * f ^ k := by
  have ⟨hx, hy⟩ := pderiv_relation_of_jac_eq_zero hf hg hjac
  have hd0 : ((d : ℤ) : Poly2 K) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hx' : f * pderiv 0 g = (k : Poly2 K) * g * pderiv 0 f := by
    apply mul_left_cancel₀ hd0
    calc ((d : ℤ) : Poly2 K) * (f * pderiv 0 g)
        = ((d : ℤ) : Poly2 K) * f * pderiv 0 g := by ring
      _ = (((k * d : ℕ) : ℤ) : Poly2 K) * g * pderiv 0 f := hx
      _ = ((d : ℤ) : Poly2 K) * ((k : Poly2 K) * g * pderiv 0 f) := by push_cast; ring
  have hy' : f * pderiv 1 g = (k : Poly2 K) * g * pderiv 1 f := by
    apply mul_left_cancel₀ hd0
    calc ((d : ℤ) : Poly2 K) * (f * pderiv 1 g)
        = ((d : ℤ) : Poly2 K) * f * pderiv 1 g := by ring
      _ = (((k * d : ℕ) : ℤ) : Poly2 K) * g * pderiv 1 f := hy
      _ = ((d : ℤ) : Poly2 K) * ((k : Poly2 K) * g * pderiv 1 f) := by push_cast; ring
  have hpowf : f ^ k = f ^ (k - 1) * f := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hpx : f ^ k * pderiv 0 g = pderiv 0 (f ^ k) * g := by
    rw [pderiv_pow_eq]
    calc f ^ k * pderiv 0 g = f ^ (k - 1) * (f * pderiv 0 g) := by rw [hpowf]; ring
      _ = f ^ (k - 1) * ((k : Poly2 K) * g * pderiv 0 f) := by rw [hx']
      _ = (k : Poly2 K) * f ^ (k - 1) * pderiv 0 f * g := by ring
  have hpy : f ^ k * pderiv 1 g = pderiv 1 (f ^ k) * g := by
    rw [pderiv_pow_eq]
    calc f ^ k * pderiv 1 g = f ^ (k - 1) * (f * pderiv 1 g) := by rw [hpowf]; ring
      _ = f ^ (k - 1) * ((k : Poly2 K) * g * pderiv 1 f) := by rw [hy']
      _ = (k : Poly2 K) * f ^ (k - 1) * pderiv 1 f * g := by ring
  rcases poly2_proportional_of_pderiv_eq (pow_ne_zero k hf0) hg0 hpx hpy with
    ⟨c₁, c₂, hc₁, hc₂, hprop⟩
  refine ⟨c₁ / c₂, div_ne_zero hc₁ hc₂, ?_⟩
  have hdiv : C (c₁ / c₂) = C c₂⁻¹ * C c₁ := by rw [div_eq_inv_mul, map_mul]
  rw [hdiv]
  calc g = C (c₂⁻¹ * c₂) * g := by rw [inv_mul_cancel₀ hc₂, map_one, one_mul]
    _ = C c₂⁻¹ * (C c₂ * g) := by rw [map_mul]; ring
    _ = C c₂⁻¹ * (C c₁ * f ^ k) := by rw [← hprop]
    _ = C c₂⁻¹ * C c₁ * f ^ k := by ring

end UFDAndDescent

section MainAllDegreeObstructions

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 2 (All-Degree Positive-Weight Non-Proper-Power Face Obstruction)**:
Let `u, v ≥ 1` and `P ∈ K[x, y]` be nonzero with `wDeg u v P ≥ u + v`.
If the `(u, v)`-leading form `wLead u v P` is NOT a proper power up to a scalar constant
in `K[x, y]`, then NO polynomial `Q ∈ K[x, y]` can satisfy `[P, Q] = C α` (`α ≠ 0`). -/
theorem alldeg_positive_weight_non_proper_power_obstruction
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) {P : Poly2 K}
    (hP : P ≠ 0) (hdP : (u : ℤ) + (v : ℤ) ≤ wDeg u v P)
    (hnpp : ¬ IsProperPowerUpToConst (wLead u v P)) :
    ∀ (Q : Poly2 K) (α : K), α ≠ 0 → jac P Q ≠ C α := by
  intro Q α hα hjac
  suffices h : ∀ n : ℕ, ∀ Q : Poly2 K, wDeg u v Q = (n : ℤ) → jac P Q ≠ C α by
    have hnn : 0 ≤ wDeg u v Q := wDeg_nonneg_of_nonneg (by positivity) (by positivity) Q
    exact h (wDeg u v Q).toNat Q (Int.toNat_of_nonneg hnn).symm hjac
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hn hjacQ
    have hQnc : ∀ c : K, Q ≠ C c := by
      intro c hc
      rw [hc, jac_C_right] at hjacQ
      exact hα (MvPolynomial.C_injective hjacQ.symm)
    have hQ0 : Q ≠ 0 := by simpa using hQnc 0
    have hQpos : 0 < wDeg u v Q := wDeg_pos_of_nonconst (by positivity) (by positivity) hQnc
    have hPpos : 0 < wDeg u v P := by omega
    set d : ℕ := (wDeg u v P).toNat
    have hd_eq : (d : ℤ) = wDeg u v P := Int.toNat_of_nonneg (le_of_lt hPpos)
    have hd1 : 1 ≤ d := by omega
    have hn1 : 1 ≤ n := by omega
    have hgt : (u : ℤ) + (v : ℤ) < wDeg u v P + wDeg u v Q := by omega
    have hlead0 := jac_wLead_eq_zero hjacQ hgt
    have hLP := wLead_isWeightedHomog (u : ℤ) (v : ℤ) P
    have hLQ := wLead_isWeightedHomog (u : ℤ) (v : ℤ) Q
    rw [← hd_eq] at hLP
    rw [hn] at hLQ
    rcases weighted_homog_power_proportional hd1 hn1 (wLead_ne_zero hP) (wLead_ne_zero hQ0)
      hLP hLQ hlead0 with ⟨c₁, c₂, hc₁, hc₂, hprop⟩
    have hpow := exists_const_mul_pow_of_pow_proportional (wLead_ne_zero hP) (wLead_ne_zero hQ0)
      hc₁ hc₂ hd1 hn1 hprop
    set r := d / Nat.gcd d n
    have hr1 : r = 1 := by
      by_contra hne
      have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d n))
        (Nat.gcd_pos_of_pos_left n (by omega))
      exact hnpp ⟨r, by omega, hpow⟩
    have hdvd_n : d ∣ n := by
      have hmul : r * Nat.gcd d n = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d n)
      rw [hr1, one_mul] at hmul
      rw [← hmul]
      exact Nat.gcd_dvd_right d n
    rcases hdvd_n with ⟨k, hk_eq⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hk_eq; omega
    have hLQ' : IsWeightedHomog (u : ℤ) (v : ℤ) ((k * d : ℕ) : ℤ) (wLead u v Q) := by
      have : k * d = n := by rw [mul_comm, ← hk_eq]
      simpa [this] using hLQ
    rcases wLead_eq_C_mul_pow_of_dvd hd1 hk1 (wLead_ne_zero hP) (wLead_ne_zero hQ0)
      hLP hLQ' hlead0 with ⟨lam, hlam, hlead_eq⟩
    set Q' : Poly2 K := Q - C lam * P ^ k
    have hjacQ' : jac P Q' = C α := by
      simpa [Q', jac_sub_C_mul_pow] using hjacQ
    have hQ'0 : Q' ≠ 0 := by
      intro h0
      rw [h0] at hjacQ'
      unfold jac at hjacQ'
      simp only [map_zero, mul_zero, sub_self] at hjacQ'
      exact hα (MvPolynomial.C_injective hjacQ'.symm)
    have hdeg_eq : wDeg u v Q = wDeg u v (C lam * P ^ k) := by
      rw [wDeg_C_mul hlam (pow_ne_zero k hP), wDeg_pow hP k, ← hd_eq, hn]
      have : n = k * d := by rw [hk_eq, mul_comm]
      rw [this]; push_cast; ring
    have hlead_eq' : wLead u v Q = wLead u v (C lam * P ^ k) := by
      rw [wLead_C_mul hlam (pow_ne_zero k hP), wLead_pow hP k, hlead_eq]
    have hlt : wDeg u v Q' < wDeg u v Q :=
      wDeg_sub_lt_of_wLead_eq hdeg_eq hlead_eq' hQ'0
    have hnn' : 0 ≤ wDeg u v Q' := wDeg_nonneg_of_nonneg (by positivity) (by positivity) Q'
    set n' := (wDeg u v Q').toNat
    have hn'_eq : wDeg u v Q' = (n' : ℤ) := (Int.toNat_of_nonneg hnn').symm
    have hn'_lt : n' < n := by omega
    exact ih n' hn'_lt Q' hn'_eq hjacQ'

/-- **Corollary 2B (All-Degree Coprime Positive-Weight Corner Obstruction)**:
Strictly generalizes Wave 9's half-plane obstruction to ARBITRARY lower-weight terms on
BOTH sides of the ray through `(a, b)`: if `wLead u v P = κ * x^a * y^b` with `u, v, a, b ≥ 1`,
`Nat.Coprime a b`, and `κ ≠ 0`, then `P` cannot belong to ANY polynomial Keller pair. -/
theorem alldeg_coprime_corner_obstruction
    {u v a b : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) {κ : K} (hκ : κ ≠ 0) {P : Poly2 K}
    (hlead : wLead u v P = monomial (Finsupp.single 0 a + Finsupp.single 1 b) κ) :
    ∀ (Q : Poly2 K) (α : K), α ≠ 0 → jac P Q ≠ C α := by
  set m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hP0 : P ≠ 0 := by
    intro h0
    subst h0
    have hlead0 : wLead u v (0 : Poly2 K) = 0 := by simp [wLead]
    rw [hlead0] at hlead
    have hc := congrArg (MvPolynomial.coeff m₀) hlead
    simp [MvPolynomial.coeff_monomial] at hc
    exact hκ hc.symm
  have hm₀_mem : m₀ ∈ (wLead u v P).support := by
    rw [hlead, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, if_pos rfl]
    exact hκ
  have hdP_eq : wDeg u v P = wWeight u v m₀ :=
    (wLead_isWeightedHomog (u : ℤ) (v : ℤ) P m₀ hm₀_mem).symm
  have hdP : (u : ℤ) + (v : ℤ) ≤ wDeg u v P := by
    rw [hdP_eq, wWeight]
    have hm0 : m₀ 0 = a := by simp [m₀]
    have hm1 : m₀ 1 = b := by simp [m₀]
    rw [hm0, hm1]
    have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hb' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hu' : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    have hv' : (1 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
    nlinarith
  have hnpp : ¬ IsProperPowerUpToConst (wLead u v P) := by
    rintro ⟨r, hr2, c, H, hc, hEq⟩
    have hH0 : H ≠ 0 := by
      intro h0
      subst h0
      have hpow0 : (0 : Poly2 K) ^ r = 0 := zero_pow (by omega)
      rw [hpow0, mul_zero] at hEq
      exact wLead_ne_zero hP0 hEq
    have hwx := congrArg (wDeg 1 0) hEq
    rw [wDeg_C_mul hc (pow_ne_zero r hH0), wDeg_pow hH0 r] at hwx
    have hwy := congrArg (wDeg 0 1) hEq
    rw [wDeg_C_mul hc (pow_ne_zero r hH0), wDeg_pow hH0 r] at hwy
    have hwx_m : wDeg 1 0 (wLead u v P) = (a : ℤ) := by
      rw [hlead]
      apply wDeg_eq_of_isWeightedHomog (by rw [← hlead]; exact wLead_ne_zero hP0)
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
      have hmm : m = m₀ := by by_contra hne; rw [if_neg (Ne.symm hne)] at hm; exact hm rfl
      subst hmm; simp [wWeight, m₀]
    have hwy_m : wDeg 0 1 (wLead u v P) = (b : ℤ) := by
      rw [hlead]
      apply wDeg_eq_of_isWeightedHomog (by rw [← hlead]; exact wLead_ne_zero hP0)
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
      have hmm : m = m₀ := by by_contra hne; rw [if_neg (Ne.symm hne)] at hm; exact hm rfl
      subst hmm; simp [wWeight, m₀]
    have hnnx : 0 ≤ wDeg 1 0 H := wDeg_nonneg_of_nonneg (by norm_num) (by norm_num) H
    have hnny : 0 ≤ wDeg 0 1 H := wDeg_nonneg_of_nonneg (by norm_num) (by norm_num) H
    have hr_dvd_a : r ∣ a := by
      refine ⟨(wDeg 1 0 H).toNat, ?_⟩
      have h1 : (a : ℤ) = (r : ℤ) * ((wDeg 1 0 H).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hnnx, ← hwx, hwx_m]
      exact_mod_cast h1
    have hr_dvd_b : r ∣ b := by
      refine ⟨(wDeg 0 1 H).toNat, ?_⟩
      have h1 : (b : ℤ) = (r : ℤ) * ((wDeg 0 1 H).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hnny, ← hwy, hwy_m]
      exact_mod_cast h1
    have hr_dvd_1 : r ∣ 1 := by
      have := Nat.dvd_gcd hr_dvd_a hr_dvd_b
      rwa [hcop.gcd_eq_one] at this
    have hr1 : r = 1 := Nat.dvd_one.mp hr_dvd_1
    omega
  exact alldeg_positive_weight_non_proper_power_obstruction hu hv hP0 hdP hnpp

lemma evalY0_eq_zero_of_forall_y_pos {f : Poly2 K}
    (h : ∀ m ∈ f.support, 1 ≤ m 1) : evalY0 K f = 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hm1 : 1 ≤ m 1 := h m hm
  simp only [evalY0, MvPolynomial.aeval_monomial, Finsupp.prod]
  have h1mem : (1 : Fin 2) ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
  have hprod0 : (∏ x ∈ m.support, ((if x = 0 then (Polynomial.X : Polynomial K) else 0) ^ m x)) = 0 := by
    apply Finset.prod_eq_zero h1mem
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact zero_pow (by omega)
  rw [hprod0, mul_zero]

/-- **Theorem 3 (All-Degree Dicritical / Mixed-Sign Weight `(u, -v')` Face Obstruction)**:
For any mixed-sign dicritical weight `w = (u, -v')` (`u, v' ≥ 1`) and any `P ∈ K[x, y]` with:
1. `wDeg u (-v') P > 0` and `wDeg u (-v') P > u - v'`,
2. `wLead u (-v') P` is NOT a proper power up to a constant,
3. `∂_x P(x, 0)` is NOT a nonzero constant in `K[x]` (e.g. `deg_x P(x, 0) ≥ 2` or `∂_x P(x, 0) = 0`),
NO polynomial `Q ∈ K[x, y]` can satisfy `[P, Q] = C α` (`α ≠ 0`). -/
theorem alldeg_dicritical_mixed_weight_obstruction
    {u v' : ℕ} (hu : 1 ≤ u) (hv' : 1 ≤ v') {P : Poly2 K}
    (hP : P ≠ 0) (hdP_pos : 0 < wDeg u (-(v' : ℤ)) P)
    (hdP_gt : (u : ℤ) + (-(v' : ℤ)) < wDeg u (-(v' : ℤ)) P)
    (hnpp : ¬ IsProperPowerUpToConst (wLead u (-(v' : ℤ)) P))
    (hPx0 : ¬ ∃ c : K, c ≠ 0 ∧ evalY0 K (pderiv 0 P) = Polynomial.C c) :
    ∀ (Q : Poly2 K) (α : K), α ≠ 0 → jac P Q ≠ C α := by
  intro Q α hα hjac
  set v : ℤ := -(v' : ℤ)
  have hdesc : ∀ n : ℕ, ∀ Q : Poly2 K, (wDeg u v Q).toNat = n → jac P Q = C α →
      ∃ Q₁ : Poly2 K, jac P Q₁ = C α ∧ wDeg u v Q₁ ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hn hjacQ
      by_cases hle0 : wDeg u v Q ≤ 0
      · exact ⟨Q, hjacQ, hle0⟩
      · have hQpos : 0 < wDeg u v Q := by linarith
        have hQ0 : Q ≠ 0 := by intro h0; subst h0; simp [wDeg] at hQpos
        set d : ℕ := (wDeg u v P).toNat
        have hd_eq : (d : ℤ) = wDeg u v P := Int.toNat_of_nonneg (le_of_lt hdP_pos)
        have hn_eq : (n : ℤ) = wDeg u v Q := by rw [← hn]; exact Int.toNat_of_nonneg (le_of_lt hQpos)
        have hd1 : 1 ≤ d := by omega
        have hn1 : 1 ≤ n := by omega
        have hgt : (u : ℤ) + v < wDeg u v P + wDeg u v Q := by omega
        have hlead0 := jac_wLead_eq_zero hjacQ hgt
        have hLP := wLead_isWeightedHomog (u : ℤ) v P
        have hLQ := wLead_isWeightedHomog (u : ℤ) v Q
        rw [← hd_eq] at hLP
        rw [← hn_eq] at hLQ
        rcases weighted_homog_power_proportional hd1 hn1 (wLead_ne_zero hP) (wLead_ne_zero hQ0)
          hLP hLQ hlead0 with ⟨c₁, c₂, hc₁, hc₂, hprop⟩
        have hpow := exists_const_mul_pow_of_pow_proportional (wLead_ne_zero hP) (wLead_ne_zero hQ0)
          hc₁ hc₂ hd1 hn1 hprop
        set r := d / Nat.gcd d n
        have hr1 : r = 1 := by
          by_contra hne
          have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d n))
            (Nat.gcd_pos_of_pos_left n (by omega))
          exact hnpp ⟨r, by omega, hpow⟩
        have hdvd_n : d ∣ n := by
          have hmul : r * Nat.gcd d n = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d n)
          rw [hr1, one_mul] at hmul
          rw [← hmul]
          exact Nat.gcd_dvd_right d n
        rcases hdvd_n with ⟨k, hk_eq⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hk_eq; omega
        have hLQ' : IsWeightedHomog (u : ℤ) v ((k * d : ℕ) : ℤ) (wLead u v Q) := by
          have : k * d = n := by rw [mul_comm, ← hk_eq]
          simpa [this] using hLQ
        rcases wLead_eq_C_mul_pow_of_dvd hd1 hk1 (wLead_ne_zero hP) (wLead_ne_zero hQ0)
          hLP hLQ' hlead0 with ⟨lam, hlam, hlead_eq⟩
        set Q' : Poly2 K := Q - C lam * P ^ k
        have hjacQ' : jac P Q' = C α := by simpa [Q', jac_sub_C_mul_pow] using hjacQ
        have hQ'0 : Q' ≠ 0 := by
          intro h0; rw [h0] at hjacQ'; unfold jac at hjacQ'
          simp only [map_zero, mul_zero, sub_self] at hjacQ'
          exact hα (MvPolynomial.C_injective hjacQ'.symm)
        have hdeg_eq : wDeg u v Q = wDeg u v (C lam * P ^ k) := by
          rw [wDeg_C_mul hlam (pow_ne_zero k hP), wDeg_pow hP k, ← hd_eq, ← hn_eq]
          have : n = k * d := by rw [hk_eq, mul_comm]
          rw [this]; push_cast; ring
        have hlead_eq' : wLead u v Q = wLead u v (C lam * P ^ k) := by
          rw [wLead_C_mul hlam (pow_ne_zero k hP), wLead_pow hP k, hlead_eq]
        have hlt : wDeg u v Q' < wDeg u v Q :=
          wDeg_sub_lt_of_wLead_eq hdeg_eq hlead_eq' hQ'0
        have hn'_lt : (wDeg u v Q').toNat < n := by omega
        exact ih (wDeg u v Q').toNat hn'_lt Q' rfl hjacQ'
  rcases hdesc (wDeg u v Q).toNat Q rfl hjac with ⟨Q₁, hjac1, hdeg1⟩
  set Q₂ : Poly2 K := Q₁ - C (Q₁.coeff 0)
  have hjac2 : jac P Q₂ = C α := by simpa [Q₂, jac_sub_C] using hjac1
  have hQ₂0 : Q₂ ≠ 0 := by
    intro h0; rw [h0] at hjac2; unfold jac at hjac2
    simp only [map_zero, mul_zero, sub_self] at hjac2
    exact hα (MvPolynomial.C_injective hjac2.symm)
  have hQ₂c0 : Q₂.coeff 0 = 0 := by simp [Q₂]
  have hdeg2_le : wDeg u v Q₂ ≤ 0 := by
    apply wDeg_le_of_forall hQ₂0
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; exact False.elim ((MvPolynomial.mem_support_iff.mp hm) hQ₂c0)
    · have hcm : Q₁.coeff m ≠ 0 := by
        have := MvPolynomial.mem_support_iff.mp hm
        simpa [Q₂, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, Ne.symm hm0] using this
      exact le_trans (wWeight_le_wDeg (u := u) (v := v) (MvPolynomial.mem_support_iff.mpr hcm)) hdeg1
  have hdeg2_lt : wDeg u v Q₂ < 0 := by
    refine lt_of_le_of_ne hdeg2_le ?_
    intro hdeg0
    have hgt : (u : ℤ) + v < wDeg u v P + wDeg u v Q₂ := by omega
    have hlead0 := jac_wLead_eq_zero hjac2 hgt
    have hLP := wLead_isWeightedHomog (u : ℤ) v P
    have hLQ := wLead_isWeightedHomog (u : ℤ) v Q₂
    rw [hdeg0] at hLQ
    have ⟨hx, hy⟩ := pderiv_relation_of_jac_eq_zero hLP hLQ hlead0
    simp only [Int.cast_zero, zero_mul] at hx hy
    have hdP0 : (wDeg u v P : Poly2 K) ≠ 0 := by exact_mod_cast (ne_of_gt hdP_pos)
    have hdP_lead : (wDeg u v P : Poly2 K) * wLead u v P ≠ 0 :=
      mul_ne_zero hdP0 (wLead_ne_zero hP)
    have hpx0 : pderiv 0 (wLead u v Q₂) = 0 := (mul_eq_zero.mp hx).resolve_left hdP_lead
    have hpy0 : pderiv 1 (wLead u v Q₂) = 0 := (mul_eq_zero.mp hy).resolve_left hdP_lead
    have hconst := eq_C_of_pderiv_eq_zero hpx0 hpy0
    have hc0 : (wLead u v Q₂).coeff 0 = 0 := by
      rw [coeff_wLead, wWeight_zero, hdeg0, if_pos rfl, hQ₂c0]
    rw [hc0, map_zero] at hconst
    exact wLead_ne_zero hQ₂0 hconst
  have hy_pos_Q₂ : ∀ m ∈ Q₂.support, 1 ≤ m 1 := by
    intro m hm
    have hlt : wWeight u v m < 0 := lt_of_le_of_lt (wWeight_le_wDeg (u := u) (v := v) hm) hdeg2_lt
    unfold wWeight at hlt
    have hu' : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    have hv'' : (1 : ℤ) ≤ (v' : ℤ) := by exact_mod_cast hv'
    have hm0 : (0 : ℤ) ≤ (m 0 : ℤ) := Nat.cast_nonneg _
    by_contra h0
    have hm1 : m 1 = 0 := by omega
    rw [hm1] at hlt
    simp only [Nat.cast_zero, mul_zero, add_zero] at hlt
    nlinarith
  have hy_pos_dxQ₂ : ∀ m ∈ (pderiv 0 Q₂).support, 1 ≤ m 1 := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv_eq] at hm
    have hsup : m + Finsupp.single 0 1 ∈ Q₂.support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
    have h1 := hy_pos_Q₂ _ hsup
    simpa using h1
  have heval_dxQ₂ : evalY0 K (pderiv 0 Q₂) = 0 := evalY0_eq_zero_of_forall_y_pos hy_pos_dxQ₂
  have heval_jac := congrArg (evalY0 K) hjac2
  unfold jac at heval_jac
  rw [map_sub, map_mul, map_mul, heval_dxQ₂, mul_zero, sub_zero] at heval_jac
  have heval_C : evalY0 K (C α) = Polynomial.C α := by simp [evalY0]
  rw [heval_C] at heval_jac
  have hunit : IsUnit (evalY0 K (pderiv 0 P)) := by
    have hCunit : IsUnit (Polynomial.C α) := (IsUnit.mk0 α hα).map Polynomial.C
    rw [← heval_jac] at hCunit
    exact isUnit_of_mul_isUnit_left hCunit
  rcases Polynomial.isUnit_iff.mp hunit with ⟨c, hc_unit, hc_eq⟩
  exact hPx0 ⟨c, hc_unit.ne_zero, hc_eq.symm⟩

/-- **Theorem 4a (All-Degree Shared-Vertex Homothety Ratio Equality)**:
For any two positive weights `w₁ = (u₁, v₁)` and `w₂ = (u₂, v₂)` with `wDeg wᵢ P ≥ uᵢ + vᵢ`
whose faces on `NP(P)` share a vertex `m ∈ P.support`, every Keller partner `Q` satisfies
`wDeg w₁ Q * wDeg w₂ P = wDeg w₂ Q * wDeg w₁ P`. -/
theorem alldeg_shared_vertex_homothety_ratio
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : 1 ≤ u₁) (hv₁ : 1 ≤ v₁) (hu₂ : 1 ≤ u₂) (hv₂ : 1 ≤ v₂)
    {P Q : Poly2 K} {α : K} (hα : α ≠ 0) (hjac : jac P Q = C α)
    (hdP₁ : (u₁ : ℤ) + (v₁ : ℤ) ≤ wDeg u₁ v₁ P)
    (hdP₂ : (u₂ : ℤ) + (v₂ : ℤ) ≤ wDeg u₂ v₂ P)
    {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ P.support)
    (hm₁ : wWeight u₁ v₁ m₀ = wDeg u₁ v₁ P)
    (hm₂ : wWeight u₂ v₂ m₀ = wDeg u₂ v₂ P) :
    wDeg u₁ v₁ Q * wDeg u₂ v₂ P = wDeg u₂ v₂ Q * wDeg u₁ v₁ P := by
  have hP0 : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, hm₀⟩
  have hQnc : ∀ c : K, Q ≠ C c := by
    intro c hc; rw [hc, jac_C_right] at hjac; exact hα (MvPolynomial.C_injective hjac.symm)
  have hQ0 : Q ≠ 0 := by simpa using hQnc 0
  have hQ₁_pos : 0 < wDeg u₁ v₁ Q := wDeg_pos_of_nonconst (by positivity) (by positivity) hQnc
  have hQ₂_pos : 0 < wDeg u₂ v₂ Q := wDeg_pos_of_nonconst (by positivity) (by positivity) hQnc
  have hP₁_pos : 0 < wDeg u₁ v₁ P := by omega
  have hP₂_pos : 0 < wDeg u₂ v₂ P := by omega
  have hgt₁ : (u₁ : ℤ) + (v₁ : ℤ) < wDeg u₁ v₁ P + wDeg u₁ v₁ Q := by omega
  have hlead₁ := jac_wLead_eq_zero hjac hgt₁
  set d₁ : ℕ := (wDeg u₁ v₁ P).toNat
  set e₁ : ℕ := (wDeg u₁ v₁ Q).toNat
  have hd₁_eq : (d₁ : ℤ) = wDeg u₁ v₁ P := Int.toNat_of_nonneg (le_of_lt hP₁_pos)
  have he₁_eq : (e₁ : ℤ) = wDeg u₁ v₁ Q := Int.toNat_of_nonneg (le_of_lt hQ₁_pos)
  have hLP₁ := wLead_isWeightedHomog (u₁ : ℤ) (v₁ : ℤ) P
  have hLQ₁ := wLead_isWeightedHomog (u₁ : ℤ) (v₁ : ℤ) Q
  rw [← hd₁_eq] at hLP₁; rw [← he₁_eq] at hLQ₁
  rcases weighted_homog_power_proportional (by omega) (by omega)
    (wLead_ne_zero hP0) (wLead_ne_zero hQ0) hLP₁ hLQ₁ hlead₁ with ⟨c₁, c₂, hc₁, hc₂, hprop₁⟩
  have hw₂_eq := congrArg (wDeg u₂ v₂) hprop₁
  rw [wDeg_C_mul hc₁ (pow_ne_zero e₁ (wLead_ne_zero hP0)),
    wDeg_C_mul hc₂ (pow_ne_zero d₁ (wLead_ne_zero hQ0)),
    wDeg_pow (wLead_ne_zero hP0) e₁, wDeg_pow (wLead_ne_zero hQ0) d₁] at hw₂_eq
  have hdeg₂_LP₁ : wDeg u₂ v₂ (wLead u₁ v₁ P) = wDeg u₂ v₂ P := by
    apply le_antisymm
    · exact wDeg_le_of_forall (wLead_ne_zero hP0)
        (fun m hm => wWeight_le_wDeg (wLead_support_subset u₁ v₁ P hm))
    · have hm₀_L₁ : m₀ ∈ (wLead u₁ v₁ P).support := by
        rw [MvPolynomial.mem_support_iff, coeff_wLead, if_pos hm₁]
        exact MvPolynomial.mem_support_iff.mp hm₀
      rw [← hm₂]
      exact wWeight_le_wDeg hm₀_L₁
  have hdeg₂_LQ₁ : wDeg u₂ v₂ (wLead u₁ v₁ Q) ≤ wDeg u₂ v₂ Q :=
    wDeg_le_of_forall (wLead_ne_zero hQ0)
      (fun m hm => wWeight_le_wDeg (wLead_support_subset u₁ v₁ Q hm))
  have hineq₁ : wDeg u₁ v₁ Q * wDeg u₂ v₂ P ≤ wDeg u₂ v₂ Q * wDeg u₁ v₁ P := by
    rw [← he₁_eq, ← hd₁_eq, ← hdeg₂_LP₁, hw₂_eq]
    have hd₁_nn : (0 : ℤ) ≤ (d₁ : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hgt₂ : (u₂ : ℤ) + (v₂ : ℤ) < wDeg u₂ v₂ P + wDeg u₂ v₂ Q := by omega
  have hlead₂ := jac_wLead_eq_zero hjac hgt₂
  set d₂ : ℕ := (wDeg u₂ v₂ P).toNat
  set e₂ : ℕ := (wDeg u₂ v₂ Q).toNat
  have hd₂_eq : (d₂ : ℤ) = wDeg u₂ v₂ P := Int.toNat_of_nonneg (le_of_lt hP₂_pos)
  have he₂_eq : (e₂ : ℤ) = wDeg u₂ v₂ Q := Int.toNat_of_nonneg (le_of_lt hQ₂_pos)
  have hLP₂ := wLead_isWeightedHomog (u₂ : ℤ) (v₂ : ℤ) P
  have hLQ₂ := wLead_isWeightedHomog (u₂ : ℤ) (v₂ : ℤ) Q
  rw [← hd₂_eq] at hLP₂; rw [← he₂_eq] at hLQ₂
  rcases weighted_homog_power_proportional (by omega) (by omega)
    (wLead_ne_zero hP0) (wLead_ne_zero hQ0) hLP₂ hLQ₂ hlead₂ with ⟨c₁', c₂', hc₁', hc₂', hprop₂⟩
  have hw₁_eq := congrArg (wDeg u₁ v₁) hprop₂
  rw [wDeg_C_mul hc₁' (pow_ne_zero e₂ (wLead_ne_zero hP0)),
    wDeg_C_mul hc₂' (pow_ne_zero d₂ (wLead_ne_zero hQ0)),
    wDeg_pow (wLead_ne_zero hP0) e₂, wDeg_pow (wLead_ne_zero hQ0) d₂] at hw₁_eq
  have hdeg₁_LP₂ : wDeg u₁ v₁ (wLead u₂ v₂ P) = wDeg u₁ v₁ P := by
    apply le_antisymm
    · exact wDeg_le_of_forall (wLead_ne_zero hP0)
        (fun m hm => wWeight_le_wDeg (wLead_support_subset u₂ v₂ P hm))
    · have hm₀_L₂ : m₀ ∈ (wLead u₂ v₂ P).support := by
        rw [MvPolynomial.mem_support_iff, coeff_wLead, if_pos hm₂]
        exact MvPolynomial.mem_support_iff.mp hm₀
      rw [← hm₁]
      exact wWeight_le_wDeg hm₀_L₂
  have hdeg₁_LQ₂ : wDeg u₁ v₁ (wLead u₂ v₂ Q) ≤ wDeg u₁ v₁ Q :=
    wDeg_le_of_forall (wLead_ne_zero hQ0)
      (fun m hm => wWeight_le_wDeg (wLead_support_subset u₂ v₂ Q hm))
  have hineq₂ : wDeg u₂ v₂ Q * wDeg u₁ v₁ P ≤ wDeg u₁ v₁ Q * wDeg u₂ v₂ P := by
    rw [← he₂_eq, ← hd₂_eq, ← hdeg₁_LP₂, hw₁_eq]
    have hd₂_nn : (0 : ℤ) ≤ (d₂ : ℤ) := Nat.cast_nonneg _
    nlinarith
  exact le_antisymm hineq₁ hineq₂

lemma div_gcd_eq_of_mul_eq {d₁ e₁ d₂ e₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq : e₁ * d₂ = e₂ * d₁) : d₁ / Nat.gcd d₁ e₁ = d₂ / Nat.gcd d₂ e₂ := by
  set r₁ := d₁ / Nat.gcd d₁ e₁
  set s₁ := e₁ / Nat.gcd d₁ e₁
  set r₂ := d₂ / Nat.gcd d₂ e₂
  set s₂ := e₂ / Nat.gcd d₂ e₂
  have hg₁ : 0 < Nat.gcd d₁ e₁ := Nat.gcd_pos_of_pos_left e₁ hd₁
  have hg₂ : 0 < Nat.gcd d₂ e₂ := Nat.gcd_pos_of_pos_left e₂ hd₂
  have hcop₁ : Nat.Coprime r₁ s₁ := Nat.coprime_div_gcd_div_gcd hg₁
  have hcop₂ : Nat.Coprime r₂ s₂ := Nat.coprime_div_gcd_div_gcd hg₂
  have hmul : s₁ * r₂ = s₂ * r₁ := by
    have hg12 : 0 < Nat.gcd d₁ e₁ * Nat.gcd d₂ e₂ := Nat.mul_pos hg₁ hg₂
    apply Nat.eq_of_mul_eq_mul_left hg12
    have h1 : r₁ * Nat.gcd d₁ e₁ = d₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ e₁)
    have h2 : s₁ * Nat.gcd d₁ e₁ = e₁ := Nat.div_mul_cancel (Nat.gcd_dvd_right d₁ e₁)
    have h3 : r₂ * Nat.gcd d₂ e₂ = d₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left d₂ e₂)
    have h4 : s₂ * Nat.gcd d₂ e₂ = e₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right d₂ e₂)
    calc Nat.gcd d₁ e₁ * Nat.gcd d₂ e₂ * (s₁ * r₂)
        = (s₁ * Nat.gcd d₁ e₁) * (r₂ * Nat.gcd d₂ e₂) := by ring
      _ = e₁ * d₂ := by rw [h2, h3]
      _ = e₂ * d₁ := heq
      _ = (s₂ * Nat.gcd d₂ e₂) * (r₁ * Nat.gcd d₁ e₁) := by rw [← h4, ← h1]
      _ = Nat.gcd d₁ e₁ * Nat.gcd d₂ e₂ * (s₂ * r₁) := by ring
  have hdvd₁ : r₁ ∣ r₂ := hcop₁.dvd_of_dvd_mul_left ⟨s₂, hmul⟩
  have hdvd₂ : r₂ ∣ r₁ := hcop₂.dvd_of_dvd_mul_left ⟨s₁, hmul.symm⟩
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- **Theorem 4b (All-Degree Two-Edge Shared-Vertex Coprime-Power Obstruction)**:
If two positive-weight faces `wLead w₁ P` and `wLead w₂ P` of `NP(P)` share a vertex `m₀ ∈ P.support`
with `wDeg wᵢ P ≥ uᵢ + vᵢ`, and share NO common power exponent `r ≥ 2` (for instance, Edge 1 is
a square and Edge 2 is a cube, so neither edge alone is killed by Theorem 2!), then NO polynomial
`Q ∈ K[x, y]` can satisfy `[P, Q] = C α` (`α ≠ 0`). -/
theorem alldeg_two_edge_coprime_power_obstruction
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : 1 ≤ u₁) (hv₁ : 1 ≤ v₁) (hu₂ : 1 ≤ u₂) (hv₂ : 1 ≤ v₂)
    {P : Poly2 K}
    (hdP₁ : (u₁ : ℤ) + (v₁ : ℤ) ≤ wDeg u₁ v₁ P)
    (hdP₂ : (u₂ : ℤ) + (v₂ : ℤ) ≤ wDeg u₂ v₂ P)
    {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ P.support)
    (hm₁ : wWeight u₁ v₁ m₀ = wDeg u₁ v₁ P)
    (hm₂ : wWeight u₂ v₂ m₀ = wDeg u₂ v₂ P)
    (hcop_pow : ∀ r : ℕ, 2 ≤ r → ¬ (IsPowerUpToConst r (wLead u₁ v₁ P) ∧ IsPowerUpToConst r (wLead u₂ v₂ P))) :
    ∀ (Q : Poly2 K) (α : K), α ≠ 0 → jac P Q ≠ C α := by
  have hP0 : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, hm₀⟩
  intro Q α hα hjac
  suffices h : ∀ n : ℕ, ∀ Q : Poly2 K, wDeg u₁ v₁ Q = (n : ℤ) → jac P Q ≠ C α by
    have hnn : 0 ≤ wDeg u₁ v₁ Q := wDeg_nonneg_of_nonneg (by positivity) (by positivity) Q
    exact h (wDeg u₁ v₁ Q).toNat Q (Int.toNat_of_nonneg hnn).symm hjac
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hn hjacQ
    have hQnc : ∀ c : K, Q ≠ C c := by
      intro c hc; rw [hc, jac_C_right] at hjacQ; exact hα (MvPolynomial.C_injective hjacQ.symm)
    have hQ0 : Q ≠ 0 := by simpa using hQnc 0
    have hQ₁_pos : 0 < wDeg u₁ v₁ Q := wDeg_pos_of_nonconst (by positivity) (by positivity) hQnc
    have hQ₂_pos : 0 < wDeg u₂ v₂ Q := wDeg_pos_of_nonconst (by positivity) (by positivity) hQnc
    have hP₁_pos : 0 < wDeg u₁ v₁ P := by omega
    have hP₂_pos : 0 < wDeg u₂ v₂ P := by omega
    have hratio := alldeg_shared_vertex_homothety_ratio hu₁ hv₁ hu₂ hv₂ hα hjacQ
      hdP₁ hdP₂ hm₀ hm₁ hm₂
    set d₁ : ℕ := (wDeg u₁ v₁ P).toNat
    set d₂ : ℕ := (wDeg u₂ v₂ P).toNat
    set e₂ : ℕ := (wDeg u₂ v₂ Q).toNat
    have hd₁_eq : (d₁ : ℤ) = wDeg u₁ v₁ P := Int.toNat_of_nonneg (le_of_lt hP₁_pos)
    have hd₂_eq : (d₂ : ℤ) = wDeg u₂ v₂ P := Int.toNat_of_nonneg (le_of_lt hP₂_pos)
    have he₂_eq : (e₂ : ℤ) = wDeg u₂ v₂ Q := Int.toNat_of_nonneg (le_of_lt hQ₂_pos)
    have hratio_nat : n * d₂ = e₂ * d₁ := by
      have h1 : (n : ℤ) * (d₂ : ℤ) = (e₂ : ℤ) * (d₁ : ℤ) := by
        rw [← hn, hd₂_eq, he₂_eq, hd₁_eq]; exact hratio
      exact_mod_cast h1
    have hgt₁ : (u₁ : ℤ) + (v₁ : ℤ) < wDeg u₁ v₁ P + wDeg u₁ v₁ Q := by omega
    have hlead₁ := jac_wLead_eq_zero hjacQ hgt₁
    have hLP₁ := wLead_isWeightedHomog (u₁ : ℤ) (v₁ : ℤ) P
    have hLQ₁ := wLead_isWeightedHomog (u₁ : ℤ) (v₁ : ℤ) Q
    rw [← hd₁_eq] at hLP₁; rw [hn] at hLQ₁
    rcases weighted_homog_power_proportional (by omega) (by omega)
      (wLead_ne_zero hP0) (wLead_ne_zero hQ0) hLP₁ hLQ₁ hlead₁ with ⟨c₁, c₂, hc₁, hc₂, hprop₁⟩
    have hpow₁ := exists_const_mul_pow_of_pow_proportional (wLead_ne_zero hP0) (wLead_ne_zero hQ0)
      hc₁ hc₂ (by omega) (by omega) hprop₁
    have hgt₂ : (u₂ : ℤ) + (v₂ : ℤ) < wDeg u₂ v₂ P + wDeg u₂ v₂ Q := by omega
    have hlead₂ := jac_wLead_eq_zero hjacQ hgt₂
    have hLP₂ := wLead_isWeightedHomog (u₂ : ℤ) (v₂ : ℤ) P
    have hLQ₂ := wLead_isWeightedHomog (u₂ : ℤ) (v₂ : ℤ) Q
    rw [← hd₂_eq] at hLP₂; rw [← he₂_eq] at hLQ₂
    rcases weighted_homog_power_proportional (by omega) (by omega)
      (wLead_ne_zero hP0) (wLead_ne_zero hQ0) hLP₂ hLQ₂ hlead₂ with ⟨c₁', c₂', hc₁', hc₂', hprop₂⟩
    have hpow₂ := exists_const_mul_pow_of_pow_proportional (wLead_ne_zero hP0) (wLead_ne_zero hQ0)
      hc₁' hc₂' (by omega) (by omega) hprop₂
    have hr_eq : d₁ / Nat.gcd d₁ n = d₂ / Nat.gcd d₂ e₂ :=
      div_gcd_eq_of_mul_eq (by omega) (by omega) hratio_nat
    set r := d₁ / Nat.gcd d₁ n
    rw [← hr_eq] at hpow₂
    have hr1 : r = 1 := by
      by_contra hne
      have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ n))
        (Nat.gcd_pos_of_pos_left n (by omega))
      exact hcop_pow r (by omega) ⟨hpow₁, hpow₂⟩
    have hdvd_n : d₁ ∣ n := by
      have hmul : r * Nat.gcd d₁ n = d₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ n)
      rw [hr1, one_mul] at hmul
      rw [← hmul]
      exact Nat.gcd_dvd_right d₁ n
    rcases hdvd_n with ⟨k, hk_eq⟩
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hk_eq; omega
    have hLQ₁' : IsWeightedHomog (u₁ : ℤ) (v₁ : ℤ) ((k * d₁ : ℕ) : ℤ) (wLead u₁ v₁ Q) := by
      have : k * d₁ = n := by rw [mul_comm, ← hk_eq]
      simpa [this] using hLQ₁
    rcases wLead_eq_C_mul_pow_of_dvd (by omega) hk1 (wLead_ne_zero hP0) (wLead_ne_zero hQ0)
      hLP₁ hLQ₁' hlead₁ with ⟨lam, hlam, hlead_eq⟩
    set Q' : Poly2 K := Q - C lam * P ^ k
    have hjacQ' : jac P Q' = C α := by simpa [Q', jac_sub_C_mul_pow] using hjacQ
    have hQ'0 : Q' ≠ 0 := by
      intro h0; rw [h0] at hjacQ'; unfold jac at hjacQ'
      simp only [map_zero, mul_zero, sub_self] at hjacQ'
      exact hα (MvPolynomial.C_injective hjacQ'.symm)
    have hdeg_eq : wDeg u₁ v₁ Q = wDeg u₁ v₁ (C lam * P ^ k) := by
      rw [wDeg_C_mul hlam (pow_ne_zero k hP0), wDeg_pow hP0 k, ← hd₁_eq, hn]
      have : n = k * d₁ := by rw [hk_eq, mul_comm]
      rw [this]; push_cast; ring
    have hlead_eq' : wLead u₁ v₁ Q = wLead u₁ v₁ (C lam * P ^ k) := by
      rw [wLead_C_mul hlam (pow_ne_zero k hP0), wLead_pow hP0 k, hlead_eq]
    have hlt : wDeg u₁ v₁ Q' < wDeg u₁ v₁ Q :=
      wDeg_sub_lt_of_wLead_eq hdeg_eq hlead_eq' hQ'0
    have hnn' : 0 ≤ wDeg u₁ v₁ Q' := wDeg_nonneg_of_nonneg (by positivity) (by positivity) Q'
    set n' := (wDeg u₁ v₁ Q').toNat
    have hn'_eq : wDeg u₁ v₁ Q' = (n' : ℤ) := (Int.toNat_of_nonneg hnn').symm
    have hn'_lt : n' < n := by omega
    exact ih n' hn'_lt Q' hn'_eq hjacQ'

end MainAllDegreeObstructions

end JC2AllDegW10

#print axioms JC2AllDegW10.weighted_homog_power_proportional
#print axioms JC2AllDegW10.weighted_homog_opposite_sign_impossible
#print axioms JC2AllDegW10.alldeg_opposite_sign_wDeg_obstruction
#print axioms JC2AllDegW10.alldeg_positive_weight_non_proper_power_obstruction
#print axioms JC2AllDegW10.alldeg_coprime_corner_obstruction
#print axioms JC2AllDegW10.alldeg_dicritical_mixed_weight_obstruction
#print axioms JC2AllDegW10.alldeg_shared_vertex_homothety_ratio
#print axioms JC2AllDegW10.alldeg_two_edge_coprime_power_obstruction
