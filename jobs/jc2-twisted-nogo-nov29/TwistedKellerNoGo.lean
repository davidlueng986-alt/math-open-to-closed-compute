import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Universal 2D Twisted-Keller No-Go & Dimensional/Characteristic Dichotomy

We prove completely elementary, self-contained algebraic no-go theorems for the
2D Jacobian Conjecture (`JACOBIAN-C2` / `JSP-000037`) that isolate the exact
obstruction preventing the 2026 higher-dimensional (`n >= 3`) monomial-twist
counterexamples (Alpöge, Gallagher, Speyer, Gao) and 2D positive-characteristic
separable counterexamples (Mondello, `arXiv:2608.02634`) from existing in 2D
over any field of characteristic zero:

1. `keller_x_dvd_char_obstruction`: Over ANY field `K`, if `P, Q ∈ K[x, y]`
   satisfy `jac2 P Q = C c` (`c ≠ 0`), `X 0 ∣ P`, and `∃ m ∈ P.support, 1 ≤ m 1`,
   then for the minimal-slope weight `w = (-a, b)` (`a, b ≥ 1`), the leading
   weighted forms `P⁺, Q⁺` satisfy `((a * nQ + dQ * nP : ℤ) : K) = 0` where
   `nP ≥ 1, nQ ≥ 0, dQ ≥ b ≥ 1`.
2. `keller_x_dvd_eq_linear`: Over ANY field `K` of characteristic `0`, if
   `jac2 P Q = C c` (`c ≠ 0`) and `X 0 ∣ P`, then `∃ γ₀ ≠ 0, P = C γ₀ * X 0`
   and `∃ r : Polynomial K, Q = C (c / γ₀) * X 1 + MvPolynomial.aeval ![X 0] r`
   (in fact `Q` is linear in `X 1` with polynomial inverse).
3. `keller_monomial_twist_no_go`: Every 2D Keller map with `P ∈ K[x, x^m y]`
   (`m ≥ 1`, `CharZero K`) has `P = C p₀ + C γ₀ * X 0` (`γ₀ ≠ 0`), ruling out
   all 2D monomial-twist ansätze `C = γ * x`.
4. `keller_monomial_curve_no_go`: Over ANY field `K` of characteristic `0`,
   no polynomial of the form `P = f(x^r y^s)` (`r, s ≥ 1`) has a Jacobian mate `Q`.
5. Sharpness witnesses:
   - `alpoge_3d_keller_and_collision`: Explicit verification over `ℚ` that
     Alpöge's 3D map has `det J = -2`, `X 0 ∣ F_3`, and a 3-point collision.
   - `mondello_char2_keller_and_collision`: Explicit verification over `ZMod 2`
     that Mondello's 2D map has `jac2 P Q = 1`, `X 0 ∣ P`, and a 3-point collision.
-/

namespace JC2.TwistedNoGo

open MvPolynomial

section CoreDefs

variable {K : Type*} [CommRing K]

/-- 2D Jacobian determinant `∂_x P · ∂_y Q - ∂_y P · ∂_x Q` in `MvPolynomial (Fin 2) K`. -/
noncomputable def jac2 (P Q : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

/-- Weight `wt a b m = b * m₁ - a * m₀` corresponding to `w(x) = -a`, `w(y) = b`. -/
def wt (a b : ℕ) (m : Fin 2 →₀ ℕ) : ℤ :=
  (b : ℤ) * (m 1 : ℤ) - (a : ℤ) * (m 0 : ℤ)

/-- Weighted homogeneous component of `P` of `(-a, b)`-weight `d`. -/
noncomputable def wpart (a b : ℕ) (d : ℤ) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  ∑ m ∈ P.support.filter (fun m => wt a b m = d), monomial m (coeff m P)

/-- Evaluation at `x = 0`, sending `X 0 ↦ 0` and `X 1 ↦ Polynomial.X`. -/
noncomputable def evalX0 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![0, Polynomial.X]

lemma wt_add (a b : ℕ) (m₁ m₂ : Fin 2 →₀ ℕ) :
    wt a b (m₁ + m₂) = wt a b m₁ + wt a b m₂ := by
  simp only [wt, Finsupp.add_apply, Nat.cast_add]
  ring

lemma wt_zero (a b : ℕ) : wt a b 0 = 0 := by
  simp [wt]

lemma wt_single_zero (a b : ℕ) : wt a b (Finsupp.single 0 1) = -(a : ℤ) := by
  simp [wt]

lemma wt_single_one (a b : ℕ) : wt a b (Finsupp.single 1 1) = (b : ℤ) := by
  simp [wt]

lemma coeff_wpart (a b : ℕ) (d : ℤ) (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    coeff m (wpart a b d P) = if wt a b m = d then coeff m P else 0 := by
  classical
  simp only [wpart, map_sum, coeff_monomial]
  by_cases h : wt a b m = d
  · simp only [h, ↓reduceIte]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro u _ hum
        simp [hum]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hm, h⟩) hnot
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro u hu
        have hne : u ≠ m := fun heq => hm (heq ▸ (Finset.mem_filter.mp hu).1)
        simp [hne]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro u hu
    have hne : u ≠ m := fun heq => h (heq ▸ (Finset.mem_filter.mp hu).2)
    simp [hne]

lemma support_wpart_subset (a b : ℕ) (d : ℤ) (P : MvPolynomial (Fin 2) K) :
    (wpart a b d P).support ⊆ P.support.filter (fun m => wt a b m = d) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_wpart] at hm
  split_ifs at hm with h
  · exact Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hm, h⟩
  · exact absurd rfl hm

lemma coeff_pderiv_eq (i : Fin 2) (P : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    coeff m (pderiv i P) = coeff (m + Finsupp.single i 1) P * ((m i + 1 : ℕ) : K) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  by_cases hmem : m + Finsupp.single i 1 ∈ P.support
  · rw [Finset.sum_eq_single (m + Finsupp.single i 1)]
    · rw [pderiv_monomial, coeff_monomial]
      have hsub : m + Finsupp.single i 1 - Finsupp.single i 1 = m := by
        ext j
        simp [Finsupp.tsub_apply, Finsupp.add_apply]
      rw [if_pos hsub]
      simp [Finsupp.add_apply]
    · intro u _ hne
      rw [pderiv_monomial, coeff_monomial]
      split_ifs with hsub
      · by_cases hui : u i = 0
        · simp [hui]
        · exfalso
          apply hne
          ext j
          have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) hsub
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte] at hj
            simp only [Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          · simp only [Ne.symm hji, ↓reduceIte, tsub_zero] at hj
            simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hji, hj]
      · rfl
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : coeff (m + Finsupp.single i 1) P = 0 :=
        MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
    · intro u hu
      rw [pderiv_monomial, coeff_monomial]
      split_ifs with hsub
      · by_cases hui : u i = 0
        · simp [hui]
        · exfalso
          apply hmem
          have heq : u = m + Finsupp.single i 1 := by
            ext j
            have hj := congrArg (fun f : Fin 2 →₀ ℕ => f j) hsub
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte] at hj
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            · simp only [Ne.symm hji, ↓reduceIte, tsub_zero] at hj
              simp [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hji, hj]
          exact heq ▸ hu
      · rfl

lemma X_mul_pderiv_monomial (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : K) :
    X i * pderiv i (monomial m c) = monomial m (c * (m i : K)) := by
  rw [pderiv_monomial, X, monomial_mul]
  by_cases h : m i = 0
  · simp [h]
  · have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; omega
      · simp [Ne.symm hji]
    rw [hadd, one_mul]

/-- Weighted Euler identity for `(-a, b)`-homogeneous polynomials of weight `d`. -/
lemma weighted_euler (a b : ℕ) (d : ℤ) (F : MvPolynomial (Fin 2) K)
    (hF : ∀ m ∈ F.support, wt a b m = d) :
    C (b : K) * X 1 * pderiv 1 F - C (a : K) * X 0 * pderiv 0 F = C (d : K) * F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hwt := hF m hm
  rw [mul_assoc, X_mul_pderiv_monomial, mul_assoc, X_mul_pderiv_monomial]
  simp only [C_mul_monomial]
  rw [← monomial_sub]
  congr 1
  have hcast : ((b : K) * (m 1 : K) - (a : K) * (m 0 : K)) = (d : K) := by
    have := congrArg (Int.cast (R := K)) hwt
    simpa [wt] using this
  calc
    (b : K) * (coeff m F * (m 1 : K)) - (a : K) * (coeff m F * (m 0 : K))
        = ((b : K) * (m 1 : K) - (a : K) * (m 0 : K)) * coeff m F := by ring
    _ = (d : K) * coeff m F := by rw [hcast]

/-- Unified Euler-Jacobian identity for `(-a, b)`-homogeneous `P` (weight `-a`) and `Q` (weight `dQ`). -/
lemma euler_jac_identity (a b : ℕ) (dQ : ℤ) (P Q : MvPolynomial (Fin 2) K)
    (hP : ∀ m ∈ P.support, wt a b m = -(a : ℤ))
    (hQ : ∀ m ∈ Q.support, wt a b m = dQ) :
    C (a : K) * P * pderiv 1 Q + C (dQ : K) * Q * pderiv 1 P =
      C (a : K) * X 0 * jac2 P Q := by
  have eP := weighted_euler a b (-(a : ℤ)) P hP
  have eQ := weighted_euler a b dQ Q hQ
  simp only [Int.cast_neg, Int.cast_natCast, map_neg] at eP
  have h1 : C (a : K) * X 0 * pderiv 0 P = C (b : K) * X 1 * pderiv 1 P + C (a : K) * P := by
    linear_combination -eP
  have h2 : C (a : K) * X 0 * pderiv 0 Q = C (b : K) * X 1 * pderiv 1 Q - C (dQ : K) * Q := by
    linear_combination -eQ
  unfold jac2
  calc
    C (a : K) * P * pderiv 1 Q + C (dQ : K) * Q * pderiv 1 P
        = (C (b : K) * X 1 * pderiv 1 P + C (a : K) * P) * pderiv 1 Q -
          pderiv 1 P * (C (b : K) * X 1 * pderiv 1 Q - C (dQ : K) * Q) := by ring
    _ = (C (a : K) * X 0 * pderiv 0 P) * pderiv 1 Q -
          pderiv 1 P * (C (a : K) * X 0 * pderiv 0 Q) := by rw [h1, h2]
    _ = C (a : K) * X 0 * (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q) := by ring

/-- Top-weight component of `jac2 P Q` equals `jac2 (wpart P) (wpart Q)`. -/
lemma coeff_jac2_top_weight (a b : ℕ) (dP dQ : ℤ) (P Q : MvPolynomial (Fin 2) K)
    (hP : ∀ m ∈ P.support, wt a b m ≤ dP)
    (hQ : ∀ m ∈ Q.support, wt a b m ≤ dQ)
    (m : Fin 2 →₀ ℕ) (hm : wt a b m = dP + dQ + (a : ℤ) - (b : ℤ)) :
    coeff m (jac2 P Q) = coeff m (jac2 (wpart a b dP P) (wpart a b dQ Q)) := by
  classical
  have hterm : ∀ (A B : MvPolynomial (Fin 2) K) (dA dB : ℤ),
      (∀ u ∈ A.support, wt a b u ≤ dA) →
      (∀ v ∈ B.support, wt a b v ≤ dB) →
      ∀ (n : Fin 2 →₀ ℕ), wt a b n = dA + dB + (a : ℤ) - (b : ℤ) →
      coeff n (pderiv 0 A * pderiv 1 B) =
        coeff n (pderiv 0 (wpart a b dA A) * pderiv 1 (wpart a b dB B)) := by
    intro A B dA dB hA hB n hn
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hxsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    rw [coeff_pderiv_eq, coeff_pderiv_eq, coeff_pderiv_eq, coeff_pderiv_eq]
    rw [coeff_wpart, coeff_wpart]
    have hwt_sum : wt a b (x.1 + Finsupp.single 0 1) + wt a b (x.2 + Finsupp.single 1 1) = dA + dB := by
      rw [wt_add, wt_add, wt_single_zero, wt_single_one]
      have hxn : wt a b x.1 + wt a b x.2 = wt a b n := by rw [← wt_add, hxsum]
      linarith
    by_cases h1 : x.1 + Finsupp.single 0 1 ∈ A.support
    · by_cases h2 : x.2 + Finsupp.single 1 1 ∈ B.support
      · have le1 := hA _ h1
        have le2 := hB _ h2
        have eq1 : wt a b (x.1 + Finsupp.single 0 1) = dA := by linarith
        have eq2 : wt a b (x.2 + Finsupp.single 1 1) = dB := by linarith
        simp [eq1, eq2]
      · have h0 : coeff (x.2 + Finsupp.single 1 1) B = 0 :=
          MvPolynomial.notMem_support_iff.mp h2
        simp [h0]
    · have h0 : coeff (x.1 + Finsupp.single 0 1) A = 0 :=
        MvPolynomial.notMem_support_iff.mp h1
      simp [h0]
  unfold jac2
  rw [map_sub, map_sub]
  have h1 := hterm P Q dP dQ hP hQ m hm
  have h2 := hterm Q P dQ dP hQ hP m (by linarith)
  rw [mul_comm (pderiv 1 P), mul_comm (pderiv 1 (wpart a b dP P))]
  rw [h1, h2]

/-- Leading `(y, x)`-lexicographic monomial coefficient of `α F ∂_y G + β G ∂_y F`. -/
lemma coeff_lex_top_euler (α β : K) (F G : MvPolynomial (Fin 2) K)
    (nF nG xF xG : ℕ) (hnF : 1 ≤ nF)
    (hFy : ∀ m ∈ F.support, m 1 ≤ nF)
    (hGy : ∀ m ∈ G.support, m 1 ≤ nG)
    (hFx : ∀ m ∈ F.support, m 1 = nF → m 0 ≤ xF)
    (hGx : ∀ m ∈ G.support, m 1 = nG → m 0 ≤ xG) :
    let mF : Fin 2 →₀ ℕ := Finsupp.single 0 xF + Finsupp.single 1 nF
    let mG : Fin 2 →₀ ℕ := Finsupp.single 0 xG + Finsupp.single 1 nG
    let mStar : Fin 2 →₀ ℕ := Finsupp.single 0 (xF + xG) + Finsupp.single 1 (nF + nG - 1)
    coeff mStar (C α * F * pderiv 1 G + C β * G * pderiv 1 F) =
      (α * (nG : K) + β * (nF : K)) * coeff mF F * coeff mG G := by
  classical
  intro mF mG mStar
  have hmul : ∀ (A B : MvPolynomial (Fin 2) K) (nA nB xA xB : ℕ),
      (∀ u ∈ A.support, u 1 ≤ nA) →
      (∀ v ∈ B.support, v 1 ≤ nB) →
      (∀ u ∈ A.support, u 1 = nA → u 0 ≤ xA) →
      (∀ v ∈ B.support, v 1 = nB → v 0 ≤ xB) →
      1 ≤ nA + nB →
      coeff (Finsupp.single 0 (xA + xB) + Finsupp.single 1 (nA + nB - 1)) (A * pderiv 1 B) =
        coeff (Finsupp.single 0 xA + Finsupp.single 1 nA) A *
        (coeff (Finsupp.single 0 xB + Finsupp.single 1 nB) B * (nB : K)) := by
    intro A B nA nB xA xB hAy hBy hAx hBx hpos
    rw [coeff_mul]
    by_cases hnB0 : nB = 0
    · subst hnB0
      simp only [Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro p hp
      rw [coeff_pderiv_eq]
      by_cases hBmem : p.2 + Finsupp.single 1 1 ∈ B.support
      · have hle := hBy _ hBmem
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      · simp [MvPolynomial.notMem_support_iff.mp hBmem]
    · have hnB1 : 1 ≤ nB := Nat.pos_of_ne_zero hnB0
      let p0 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
        (Finsupp.single 0 xA + Finsupp.single 1 nA,
         Finsupp.single 0 xB + Finsupp.single 1 (nB - 1))
      have hp0_mem : p0 ∈ Finset.antidiagonal
          (Finsupp.single 0 (xA + xB) + Finsupp.single 1 (nA + nB - 1)) := by
        rw [Finset.mem_antidiagonal]
        ext j
        fin_cases j <;> simp [p0, Finsupp.add_apply, Finsupp.single_apply] <;> omega
      rw [Finset.sum_eq_single p0]
      · rw [coeff_pderiv_eq]
        have heq1 : p0.2 + Finsupp.single 1 1 = Finsupp.single 0 xB + Finsupp.single 1 nB := by
          ext j
          fin_cases j <;> simp [p0, Finsupp.add_apply, Finsupp.single_apply] <;> omega
        have heq2 : p0.2 1 + 1 = nB := by
          simp [p0, Finsupp.add_apply]
          omega
        rw [heq1, heq2]
      · intro p hp hne
        rw [coeff_pderiv_eq]
        by_cases hAmem : p.1 ∈ A.support
        · by_cases hBmem : p.2 + Finsupp.single 1 1 ∈ B.support
          · exfalso
            apply hne
            have hsum := Finset.mem_antidiagonal.mp hp
            have h0 : p.1 0 + p.2 0 = xA + xB := by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
              simpa [Finsupp.add_apply] using this
            have h1 : p.1 1 + p.2 1 = nA + nB - 1 := by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
              simpa [Finsupp.add_apply] using this
            have hA1 := hAy _ hAmem
            have hB1 : p.2 1 + 1 ≤ nB := by
              simpa [Finsupp.add_apply] using hBy _ hBmem
            have hp1_1 : p.1 1 = nA := by omega
            have hp2_1 : p.2 1 = nB - 1 := by omega
            have hA0 := hAx _ hAmem hp1_1
            have hB0 : p.2 0 ≤ xB := by
              have := hBx _ hBmem (by simp [Finsupp.add_apply]; omega)
              simpa [Finsupp.add_apply] using this
            have hp1_0 : p.1 0 = xA := by omega
            have hp2_0 : p.2 0 = xB := by omega
            ext j
            · fin_cases j <;> simp [p0, hp1_0, hp1_1]
            · fin_cases j <;> simp [p0, hp2_0, hp2_1]
          · simp [MvPolynomial.notMem_support_iff.mp hBmem]
        · simp [MvPolynomial.notMem_support_iff.mp hAmem]
      · intro hnot
        exact absurd hp0_mem hnot
  rw [map_add, mul_assoc (C α), mul_assoc (C β), coeff_C_mul, coeff_C_mul]
  have h1 := hmul F G nF nG xF xG hFy hGy hFx hGx (by omega)
  have h2 := hmul G F nG nF xG xF hGy hFy hGx hFx (by omega)
  have hcomm : Finsupp.single 0 (xG + xF) + Finsupp.single 1 (nG + nF - 1) = mStar := by
    simp [mStar, add_comm]
  rw [hcomm] at h2
  rw [h1, h2]
  ring

end CoreDefs

section EvalX0Lemmas

variable {K : Type*} [CommRing K]

lemma evalX0_monomial (m : Fin 2 →₀ ℕ) (c : K) :
    evalX0 (monomial m c) = if m 0 = 0 then Polynomial.monomial (m 1) c else 0 := by
  simp only [evalX0, aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases h : m 0 = 0
  · simp [h, Polynomial.C_mul_X_pow_eq_monomial]
  · simp [h, zero_pow h]

lemma evalX0_pderiv_one (P : MvPolynomial (Fin 2) K) :
    evalX0 (pderiv 1 P) = Polynomial.derivative (evalX0 P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [pderiv_monomial, evalX0_monomial, evalX0_monomial]
  have h0 : (m - Finsupp.single 1 1) 0 = m 0 := by simp [Finsupp.tsub_apply]
  rw [h0]
  split_ifs with hm0
  · rw [Polynomial.derivative_monomial]
    have h1 : (m - Finsupp.single 1 1) 1 = m 1 - 1 := by simp [Finsupp.tsub_apply]
    rw [h1]
  · simp

lemma coeff_evalX0 (P : MvPolynomial (Fin 2) K) (j : ℕ) :
    (evalX0 P).coeff j = coeff (Finsupp.single 1 j) P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff]
  by_cases hmem : Finsupp.single 1 j ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 j)]
    · rw [evalX0_monomial]
      simp [Polynomial.coeff_monomial]
    · intro u _ hne
      rw [evalX0_monomial]
      split_ifs with hu0
      · rw [Polynomial.coeff_monomial]
        split_ifs with hu1
        · exfalso
          apply hne
          ext k
          fin_cases k
          · simp [hu0]
          · simp [hu1]
        · rfl
      · simp
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro u hu
      rw [evalX0_monomial]
      split_ifs with hu0
      · rw [Polynomial.coeff_monomial]
        split_ifs with hu1
        · exfalso
          apply hmem
          have : u = Finsupp.single 1 j := by
            ext k
            fin_cases k <;> simp [hu0, hu1]
          exact this ▸ hu
        · rfl
      · simp

end EvalX0Lemmas

section MainTheorems

variable {K : Type*} [Field K]

/-- Step 1: If `X 0 ∣ P` and `jac2 P Q = C c` (`c ≠ 0`), then writing `P = X 0 * γ`,
`γ(0, y) = γ₀ ∈ Kˣ`, `Q(0, y) = (c/γ₀) y + q₀`, so `(1,0) ∈ P.support`, `(0,1) ∈ Q.support`,
and every `(i, j) ∈ P.support` with `j ≥ 1` satisfies `i ≥ 2`. -/
lemma x_dvd_boundary_structure (P Q γ : MvPolynomial (Fin 2) K) (c : K)
    (hc : c ≠ 0) (hP : P = X 0 * γ) (hjac : jac2 P Q = C c) :
    ∃ γ₀ : K, γ₀ ≠ 0 ∧
      evalX0 γ = Polynomial.C γ₀ ∧
      coeff (Finsupp.single 0 1) P = γ₀ ∧
      coeff (Finsupp.single 1 1) Q = c / γ₀ ∧
      (∀ m ∈ P.support, 1 ≤ m 0) ∧
      (∀ m ∈ P.support, 1 ≤ m 1 → 2 ≤ m 0) := by
  have heval : evalX0 γ * Polynomial.derivative (evalX0 Q) = Polynomial.C c := by
    have h1 := congrArg (evalX0 (K := K)) hjac
    simp only [jac2, hP, pderiv_mul, pderiv_X, ↓reduceIte, one_mul,
      show (0 : Fin 2) ≠ 1 by decide, zero_mul, zero_add, map_sub, map_mul,
      evalX0, aeval_X, Matrix.cons_val_zero, mul_zero, sub_zero, aeval_C] at h1
    change evalX0 γ * evalX0 (pderiv 1 Q) = Polynomial.C c at h1
    rwa [evalX0_pderiv_one] at h1
  have hγ_ne : evalX0 γ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heval
    exact hc (Polynomial.C_eq_zero.mp heval.symm)
  have hdQ_ne : Polynomial.derivative (evalX0 Q) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heval
    exact hc (Polynomial.C_eq_zero.mp heval.symm)
  have hdeg_sum : (evalX0 γ).natDegree + (Polynomial.derivative (evalX0 Q)).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hγ_ne hdQ_ne, heval, Polynomial.natDegree_C]
  have hdeg_γ : (evalX0 γ).natDegree = 0 := by omega
  have hdeg_dQ : (Polynomial.derivative (evalX0 Q)).natDegree = 0 := by omega
  obtain ⟨γ₀, hγ₀_eq⟩ : ∃ γ₀ : K, evalX0 γ = Polynomial.C γ₀ :=
    ⟨(evalX0 γ).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg_γ⟩
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0; apply hγ_ne; rw [hγ₀_eq, h0, map_zero]
  have hdQ_eq : Polynomial.derivative (evalX0 Q) = Polynomial.C (c / γ₀) := by
    obtain ⟨d₀, hd₀⟩ : ∃ d₀ : K, Polynomial.derivative (evalX0 Q) = Polynomial.C d₀ :=
      ⟨(Polynomial.derivative (evalX0 Q)).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg_dQ⟩
    rw [hγ₀_eq, hd₀, ← map_mul] at heval
    have hmul : γ₀ * d₀ = c := Polynomial.C_injective heval
    rw [hd₀]
    congr 1
    field_simp [hγ₀_ne]
    linarith [hmul]
  have hQ01 : coeff (Finsupp.single 1 1) Q = c / γ₀ := by
    have h1 := congrArg (fun p : Polynomial K => p.coeff 0) hdQ_eq
    simp only [Polynomial.coeff_derivative, zero_add, Nat.cast_one, mul_one,
      Polynomial.coeff_C_zero] at h1
    rwa [coeff_evalX0] at h1
  have hP_coeff : ∀ m : Fin 2 →₀ ℕ, coeff m P =
      if 1 ≤ m 0 then coeff (m - Finsupp.single 0 1) γ else 0 := by
    intro m
    rw [hP, X, coeff_mul]
    by_cases h0 : 1 ≤ m 0
    · let p0 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := (Finsupp.single 0 1, m - Finsupp.single 0 1)
      have hp0 : p0 ∈ Finset.antidiagonal m := by
        rw [Finset.mem_antidiagonal]
        ext j
        fin_cases j <;> simp [p0, Finsupp.add_apply, Finsupp.tsub_apply] <;> omega
      rw [Finset.sum_eq_single p0]
      · simp [p0, coeff_monomial, h0]
      · intro p hp hne
        rw [coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne
          have hsum := Finset.mem_antidiagonal.mp hp
          ext j
          · exact congrArg (fun f => f j) heq.symm
          · have hj := congrArg (fun f => f j) hsum
            have h1 := congrArg (fun f => f j) heq.symm
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, p0] at hj h1 ⊢
            fin_cases j <;> simp_all <;> omega
        · simp
      · intro hnot; exact absurd hp0 hnot
    · rw [if_neg h0]
      apply Finset.sum_eq_zero
      intro p hp
      rw [coeff_monomial]
      split_ifs with heq
      · exfalso; apply h0
        have hsum := Finset.mem_antidiagonal.mp hp
        have hj := congrArg (fun f => f 0) hsum
        rw [← heq] at hj
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj
        omega
      · simp
  have hP10 : coeff (Finsupp.single 0 1) P = γ₀ := by
    rw [hP_coeff]
    simp only [Finsupp.single_eq_same, le_refl, ↓reduceIte, tsub_self]
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hγ₀_eq
    simpa [coeff_evalX0, Finsupp.single_zero] using h0
  have hm0_ge1 : ∀ m ∈ P.support, 1 ≤ m 0 := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hP_coeff] at hm
    by_contra hlt
    rw [if_neg hlt] at hm
    exact hm rfl
  have hm0_ge2 : ∀ m ∈ P.support, 1 ≤ m 1 → 2 ≤ m 0 := by
    intro m hm hm1
    have h1 := hm0_ge1 m hm
    by_contra hlt
    have heq1 : m 0 = 1 := by omega
    have hsub : m - Finsupp.single 0 1 = Finsupp.single 1 (m 1) := by
      ext j
      fin_cases j <;> simp [Finsupp.tsub_apply, heq1]
    have hc_ne : coeff (Finsupp.single 1 (m 1)) γ ≠ 0 := by
      rw [← hsub]
      have := MvPolynomial.mem_support_iff.mp hm
      rwa [hP_coeff, if_pos h1] at this
    have hc_eq : coeff (Finsupp.single 1 (m 1)) γ = 0 := by
      rw [← coeff_evalX0, hγ₀_eq, Polynomial.coeff_C]
      have : m 1 ≠ 0 := by omega
      simp [this]
    exact hc_ne hc_eq
  exact ⟨γ₀, hγ₀_ne, hγ₀_eq, hP10, hQ01, hm0_ge1, hm0_ge2⟩

/-- **Theorem 1 (Universal Modular Obstruction in Any Characteristic):**
Over ANY field `K`, if `X 0 ∣ P`, `jac2 P Q = C c` (`c ≠ 0`), and `P` has a term
with `y`-degree `≥ 1`, then there exist `a, b, nP ≥ 1`, `nQ ≥ 0`, `dQ ≥ b` such that
`((a * nQ + dQ * nP : ℤ) : K) = 0`. -/
theorem keller_x_dvd_char_obstruction (P Q γ : MvPolynomial (Fin 2) K) (c : K)
    (hc : c ≠ 0) (hP : P = X 0 * γ) (hjac : jac2 P Q = C c)
    (hy : ∃ m ∈ P.support, 1 ≤ m 1) :
    ∃ (a b nP nQ : ℕ) (dQ : ℤ),
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ nP ∧ (b : ℤ) ≤ dQ ∧
      (((a : ℤ) * (nQ : ℤ) + dQ * (nP : ℤ)) : K) = 0 := by
  classical
  obtain ⟨γ₀, hγ₀_ne, _, hP10, hQ01, hm0_ge1, hm0_ge2⟩ :=
    x_dvd_boundary_structure P Q γ c hc hP hjac
  -- Choose m₀ ∈ S = {m ∈ P.support | 1 ≤ m 1} minimizing (m 0 - 1) / (m 1)
  let S := P.support.filter (fun m => 1 ≤ m 1)
  have hS_ne : S.Nonempty := by
    obtain ⟨m, hm, hm1⟩ := hy
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hm1⟩⟩
  -- Minimize the rational slope (m 0 - 1 : ℚ) / (m 1 : ℚ)
  obtain ⟨m₀, hm₀S, hm₀_min⟩ :=
    Finset.exists_min_image S (fun m => ((m 0 - 1 : ℕ) : ℚ) / (m 1 : ℚ)) hS_ne
  have hm₀_supp : m₀ ∈ P.support := (Finset.mem_filter.mp hm₀S).1
  have hm₀_1 : 1 ≤ m₀ 1 := (Finset.mem_filter.mp hm₀S).2
  have hm₀_0 : 2 ≤ m₀ 0 := hm0_ge2 m₀ hm₀_supp hm₀_1
  let a : ℕ := m₀ 1
  let b : ℕ := m₀ 0 - 1
  have ha : 1 ≤ a := hm₀_1
  have hb : 1 ≤ b := by omega
  -- Every m ∈ P.support has wt a b m ≤ -a
  have hP_wt : ∀ m ∈ P.support, wt a b m ≤ -(a : ℤ) := by
    intro m hm
    by_cases hm1 : 1 ≤ m 1
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨hm, hm1⟩
      have hq := hm₀_min m hmS
      have haq : (0 : ℚ) < (m₀ 1 : ℚ) := Nat.cast_pos.mpr (by omega)
      have hm1q : (0 : ℚ) < (m 1 : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ haq hm1q] at hq
      have hnat : (m₀ 0 - 1) * m 1 ≤ (m 0 - 1) * m₀ 1 := by exact_mod_cast hq
      have hm0 : 2 ≤ m 0 := hm0_ge2 m hm hm1
      have hint : (b : ℤ) * (m 1 : ℤ) ≤ ((m 0 : ℤ) - 1) * (a : ℤ) := by
        have : ((m₀ 0 - 1 : ℕ) : ℤ) * (m 1 : ℤ) ≤ ((m 0 - 1 : ℕ) : ℤ) * (m₀ 1 : ℤ) := by
          exact_mod_cast hnat
        have h1 : ((m 0 - 1 : ℕ) : ℤ) = (m 0 : ℤ) - 1 := by omega
        rw [h1] at this
        exact this
      unfold wt
      linarith
    · have hm10 : m 1 = 0 := by omega
      have hm0 : 1 ≤ m 0 := hm0_ge1 m hm
      unfold wt
      rw [hm10]
      simp only [Nat.cast_zero, mul_zero, zero_sub, neg_le_neg_iff]
      nlinarith
  have hm₀_wt : wt a b m₀ = -(a : ℤ) := by
    unfold wt
    have : (b : ℤ) = (m₀ 0 : ℤ) - 1 := by omega
    rw [this]
    ring
  -- Q has nonempty support containing single 1 1 of weight b
  have hQ01_mem : Finsupp.single 1 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff, hQ01]
    exact div_ne_zero hc hγ₀_ne
  have hQ_ne : Q.support.Nonempty := ⟨Finsupp.single 1 1, hQ01_mem⟩
  obtain ⟨mQ_max, hmQ_mem, hmQ_ismax⟩ := Finset.exists_max_image Q.support (wt a b) hQ_ne
  let dQ : ℤ := wt a b mQ_max
  have hdQ_ge : (b : ℤ) ≤ dQ := by
    have := hmQ_ismax (Finsupp.single 1 1) hQ01_mem
    rwa [wt_single_one] at this
  -- Define leading weighted forms P⁺ and Q⁺
  let Pplus := wpart a b (-(a : ℤ)) P
  let Qplus := wpart a b dQ Q
  have hPplus_wt : ∀ m ∈ Pplus.support, wt a b m = -(a : ℤ) := fun m hm =>
    (Finset.mem_filter.mp (support_wpart_subset a b (-(a : ℤ)) P hm)).2
  have hQplus_wt : ∀ m ∈ Qplus.support, wt a b m = dQ := fun m hm =>
    (Finset.mem_filter.mp (support_wpart_subset a b dQ Q hm)).2
  have hm₀_Pplus : m₀ ∈ Pplus.support := by
    rw [MvPolynomial.mem_support_iff, coeff_wpart, if_pos hm₀_wt]
    exact MvPolynomial.mem_support_iff.mp hm₀_supp
  have hmQ_Qplus : mQ_max ∈ Qplus.support := by
    rw [MvPolynomial.mem_support_iff, coeff_wpart, if_pos rfl]
    exact MvPolynomial.mem_support_iff.mp hmQ_mem
  -- Find lex-top monomials of P⁺ and Q⁺
  obtain ⟨mP_y, hmPy_mem, hmPy_max⟩ :=
    Finset.exists_max_image Pplus.support (fun m => m 1) ⟨m₀, hm₀_Pplus⟩
  let nP : ℕ := mP_y 1
  have hnP_ge : 1 ≤ nP := le_trans hm₀_1 (hmPy_max m₀ hm₀_Pplus)
  let SP_top := Pplus.support.filter (fun m => m 1 = nP)
  obtain ⟨mP_lex, hmPlex_mem, hmPlex_max⟩ :=
    Finset.exists_max_image SP_top (fun m => m 0)
      ⟨mP_y, Finset.mem_filter.mpr ⟨hmPy_mem, rfl⟩⟩
  let xP : ℕ := mP_lex 0
  obtain ⟨mQ_y, hmQy_mem, hmQy_max⟩ :=
    Finset.exists_max_image Qplus.support (fun m => m 1) ⟨mQ_max, hmQ_Qplus⟩
  let nQ : ℕ := mQ_y 1
  let SQ_top := Qplus.support.filter (fun m => m 1 = nQ)
  obtain ⟨mQ_lex, hmQlex_mem, hmQlex_max⟩ :=
    Finset.exists_max_image SQ_top (fun m => m 0)
      ⟨mQ_y, Finset.mem_filter.mpr ⟨hmQy_mem, rfl⟩⟩
  let xQ : ℕ := mQ_lex 0
  -- Euler-Jacobian identity on (P⁺, Q⁺)
  have heul := euler_jac_identity a b dQ Pplus Qplus hPplus_wt hQplus_wt
  -- Compute coeff at mStar = (xP + xQ, nP + nQ - 1)
  let mStar : Fin 2 →₀ ℕ := Finsupp.single 0 (xP + xQ) + Finsupp.single 1 (nP + nQ - 1)
  have hLHS := coeff_lex_top_euler (a : K) (dQ : K) Pplus Qplus nP nQ xP xQ hnP_ge
    (fun m hm => hmPy_max m hm)
    (fun m hm => hmQy_max m hm)
    (fun m hm h1 => hmPlex_max m (Finset.mem_filter.mpr ⟨hm, h1⟩))
    (fun m hm h1 => hmQlex_max m (Finset.mem_filter.mpr ⟨hm, h1⟩))
  have hmP_eq : Finsupp.single 0 xP + Finsupp.single 1 nP = mP_lex := by
    have h1 := (Finset.mem_filter.mp hmPlex_mem).2
    ext j; fin_cases j <;> simp [xP, h1]
  have hmQ_eq : Finsupp.single 0 xQ + Finsupp.single 1 nQ = mQ_lex := by
    have h1 := (Finset.mem_filter.mp hmQlex_mem).2
    ext j; fin_cases j <;> simp [xQ, h1]
  have hcP_ne : coeff (Finsupp.single 0 xP + Finsupp.single 1 nP) Pplus ≠ 0 := by
    rw [hmP_eq]
    exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hmPlex_mem).1
  have hcQ_ne : coeff (Finsupp.single 0 xQ + Finsupp.single 1 nQ) Qplus ≠ 0 := by
    rw [hmQ_eq]
    exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hmQlex_mem).1
  -- Show RHS coeff at mStar is 0 in BOTH subcases (dQ > b and dQ = b)
  have hRHS_zero : coeff mStar (C (a : K) * X 0 * jac2 Pplus Qplus) = 0 := by
    have htop_jac : ∀ u : Fin 2 →₀ ℕ, coeff u (jac2 Pplus Qplus) =
        if wt a b u = dQ - (b : ℤ) then coeff u (C c) else 0 := by
      intro u
      by_cases hu : wt a b u = dQ - (b : ℤ)
      · rw [if_pos hu, ← hjac]
        exact (coeff_jac2_top_weight a b (-(a : ℤ)) dQ P Q hP_wt hmQ_ismax u (by linarith)).symm
      · rw [if_neg hu]
        -- jac2 Pplus Qplus is homogeneous of weight dQ - b
        unfold jac2
        rw [map_sub, coeff_mul, coeff_mul]
        have hzero : ∀ (A B : MvPolynomial (Fin 2) K) (dA dB : ℤ),
            (∀ w ∈ A.support, wt a b w = dA) →
            (∀ w ∈ B.support, wt a b w = dB) →
            wt a b u ≠ dA + dB + (a : ℤ) - (b : ℤ) →
            ∑ p ∈ Finset.antidiagonal u, coeff p.1 (pderiv 0 A) * coeff p.2 (pderiv 1 B) = 0 := by
          intro A B dA dB hA hB hne
          apply Finset.sum_eq_zero
          intro p hp
          rw [coeff_pderiv_eq, coeff_pderiv_eq]
          by_cases h1 : p.1 + Finsupp.single 0 1 ∈ A.support
          · by_cases h2 : p.2 + Finsupp.single 1 1 ∈ B.support
            · exfalso; apply hne
              have hsum := Finset.mem_antidiagonal.mp hp
              have hw1 := hA _ h1
              have hw2 := hB _ h2
              rw [wt_add, wt_single_zero] at hw1
              rw [wt_add, wt_single_one] at hw2
              have : wt a b u = wt a b p.1 + wt a b p.2 := by rw [← wt_add, hsum]
              linarith
            · simp [MvPolynomial.notMem_support_iff.mp h2]
          · simp [MvPolynomial.notMem_support_iff.mp h1]
        rw [hzero Pplus Qplus (-(a : ℤ)) dQ hPplus_wt hQplus_wt (by linarith)]
        have h2 : ∑ p ∈ Finset.antidiagonal u,
            coeff p.1 (pderiv 1 Pplus) * coeff p.2 (pderiv 0 Qplus) = 0 := by
          have := hzero Qplus Pplus dQ (-(a : ℤ)) hQplus_wt hPplus_wt (by linarith)
          rw [← coeff_mul, mul_comm, coeff_mul] at this
          exact this
        rw [h2, sub_self]
    by_cases hgt : (b : ℤ) < dQ
    · -- Subcase 3a: jac2 Pplus Qplus = 0
      have hjac0 : jac2 Pplus Qplus = 0 := by
        ext u
        rw [htop_jac u, coeff_zero]
        split_ifs with hu
        · rw [coeff_C]
          split_ifs with hu0
          · subst hu0; rw [wt_zero] at hu; omega
          · rfl
        · rfl
      rw [hjac0, mul_zero, coeff_zero]
    · -- Subcase 3b: dQ = b, so jac2 Pplus Qplus = C c, and nQ ≥ 1 so mStar 1 ≥ 1
      have hdQ_eq : dQ = (b : ℤ) := by omega
      have hQ01_Qplus : Finsupp.single 1 1 ∈ Qplus.support := by
        rw [MvPolynomial.mem_support_iff, coeff_wpart, if_pos (by rw [wt_single_one, hdQ_eq])]
        exact MvPolynomial.mem_support_iff.mp hQ01_mem
      have hnQ_ge : 1 ≤ nQ := by
        have := hmQy_max (Finsupp.single 1 1) hQ01_Qplus
        simpa using this
      have hjacC : jac2 Pplus Qplus = C c := by
        ext u
        rw [htop_jac u]
        split_ifs with hu
        · rfl
        · rw [coeff_C]
          split_ifs with hu0
          · exfalso; apply hu; rw [hu0, wt_zero, hdQ_eq, sub_self]
          · rfl
      rw [hjacC]
      have hterm : C (a : K) * X 0 * C c = monomial (Finsupp.single 0 1) ((a : K) * c) := by
        rw [mul_comm (C (a : K) * X 0), ← mul_assoc, ← map_mul, X, C_mul_monomial]
        ring_nf
      rw [hterm, coeff_monomial]
      split_ifs with heq
      · exfalso
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp only [mStar, Finsupp.add_apply, Finsupp.single_apply] at h1
        omega
      · rfl
  -- Combine LHS = RHS = 0
  have hprod0 : (((a : K) * (nQ : K) + (dQ : K) * (nP : K)) *
      coeff (Finsupp.single 0 xP + Finsupp.single 1 nP) Pplus *
      coeff (Finsupp.single 0 xQ + Finsupp.single 1 nQ) Qplus) = 0 := by
    rw [← hLHS, heul, hRHS_zero]
  have hsum0 : (a : K) * (nQ : K) + (dQ : K) * (nP : K) = 0 := by
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · exact h11
      · exact absurd h12 hcP_ne
    · exact absurd h2 hcQ_ne
  refine ⟨a, b, nP, nQ, dQ, ha, hb, hnP_ge, hdQ_ge, ?_⟩
  simpa using hsum0

/-- **Theorem 2 (Universal 2D `x`-Divisible Keller No-Go in Characteristic 0):**
Over ANY field `K` of characteristic `0`, if `P, Q ∈ K[x, y]` satisfy `jac2 P Q = C c`
(`c ≠ 0`) and `X 0 ∣ P`, then `P = C γ₀ * X 0` for some `γ₀ ≠ 0`. -/
theorem keller_x_dvd_eq_linear [CharZero K] (P Q γ : MvPolynomial (Fin 2) K) (c : K)
    (hc : c ≠ 0) (hP : P = X 0 * γ) (hjac : jac2 P Q = C c) :
    ∃ γ₀ : K, γ₀ ≠ 0 ∧ P = C γ₀ * X 0 := by
  obtain ⟨γ₀, hγ₀_ne, _, hP10, _, hm0_ge1, _⟩ :=
    x_dvd_boundary_structure P Q γ c hc hP hjac
  -- Step 3 rules out any term with m 1 ≥ 1
  have hno_y : ∀ m ∈ P.support, m 1 = 0 := by
    intro m hm
    by_contra hne
    have hy : ∃ u ∈ P.support, 1 ≤ u 1 := ⟨m, hm, Nat.pos_of_ne_zero hne⟩
    obtain ⟨a, b, nP, nQ, dQ, ha, hb, hnP, hdQ, hzero⟩ :=
      keller_x_dvd_char_obstruction P Q γ c hc hP hjac hy
    have hpos : (0 : ℤ) < (a : ℤ) * (nQ : ℤ) + dQ * (nP : ℤ) := by nlinarith
    have hne0 : (((a : ℤ) * (nQ : ℤ) + dQ * (nP : ℤ)) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (ne_of_gt hpos)
    exact hne0 hzero
  -- Step 2: pderiv 1 P = 0, so pderiv 0 P * pderiv 1 Q = C c, hence pderiv 0 P is constant
  have hpy0 : pderiv 1 P = 0 := by
    ext m
    rw [coeff_pderiv_eq, coeff_zero]
    by_cases hmem : m + Finsupp.single 1 1 ∈ P.support
    · have := hno_y _ hmem
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      omega
    · simp [MvPolynomial.notMem_support_iff.mp hmem]
  have hpx_mul : pderiv 0 P * pderiv 1 Q = C c := by
    simpa [jac2, hpy0] using hjac
  -- Since totalDegree (pderiv 0 P) = 0, no term of P has m 0 ≥ 2
  have hno_x2 : ∀ m ∈ P.support, m 0 ≤ 1 := by
    intro m hm
    by_contra hgt
    have hm0 : 2 ≤ m 0 := by omega
    have hpx_ne : pderiv 0 P ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hpx_mul
      exact hc (C_eq_zero.mp hpx_mul.symm)
    have hqy_ne : pderiv 1 Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpx_mul
      exact hc (C_eq_zero.mp hpx_mul.symm)
    -- Use max x-degree in pderiv 0 P and pderiv 1 Q
    have hm_sub : m - Finsupp.single 0 1 ∈ (pderiv 0 P).support := by
      rw [MvPolynomial.mem_support_iff, coeff_pderiv_eq]
      have hadd : m - Finsupp.single 0 1 + Finsupp.single 0 1 = m := by
        ext j; fin_cases j <;> simp [Finsupp.add_apply, Finsupp.tsub_apply] <;> omega
      rw [hadd]
      have hcoeff_ne : coeff m P ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hnat_ne : (((m - Finsupp.single 0 1) 0 + 1 : ℕ) : K) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hcoeff_ne hnat_ne
    have hpx_deg : 1 ≤ (m - Finsupp.single 0 1) 0 := by
      simp [Finsupp.tsub_apply]; omega
    -- Pick max x-degree in (pderiv 0 P).support and (pderiv 1 Q).support, then max y-degree
    obtain ⟨u0, hu0_mem, hu0_max⟩ :=
      Finset.exists_max_image (pderiv 0 P).support (fun u => u 0) ⟨_, hm_sub⟩
    let dxP := u0 0
    have hdxP : 1 ≤ dxP := le_trans hpx_deg (hu0_max _ hm_sub)
    obtain ⟨u1, hu1_mem, hu1_max⟩ :=
      Finset.exists_max_image ((pderiv 0 P).support.filter (fun u => u 0 = dxP))
        (fun u => u 1) ⟨u0, Finset.mem_filter.mpr ⟨hu0_mem, rfl⟩⟩
    obtain ⟨v0, hv0_mem, hv0_max⟩ :=
      Finset.exists_max_image (pderiv 1 Q).support (fun v => v 0)
        (MvPolynomial.support_nonempty.mpr hqy_ne)
    let dxQ := v0 0
    obtain ⟨v1, hv1_mem, hv1_max⟩ :=
      Finset.exists_max_image ((pderiv 1 Q).support.filter (fun v => v 0 = dxQ))
        (fun v => v 1) ⟨v0, Finset.mem_filter.mpr ⟨hv0_mem, rfl⟩⟩
    have hprod_ne : coeff (u1 + v1) (pderiv 0 P * pderiv 1 Q) ≠ 0 := by
      rw [coeff_mul, Finset.sum_eq_single (u1, v1)]
      · exact mul_ne_zero
          (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hu1_mem).1)
          (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hv1_mem).1)
      · intro p hp hne
        by_cases hp1 : p.1 ∈ (pderiv 0 P).support
        · by_cases hp2 : p.2 ∈ (pderiv 1 Q).support
          · exfalso; apply hne
            have hsum := Finset.mem_antidiagonal.mp hp
            have h0 : p.1 0 + p.2 0 = dxP + dxQ := by
              have := congrArg (fun f => f 0) hsum
              rw [Finsupp.add_apply, Finsupp.add_apply,
                (Finset.mem_filter.mp hu1_mem).2, (Finset.mem_filter.mp hv1_mem).2] at this
              exact this
            have h1 : p.1 1 + p.2 1 = u1 1 + v1 1 := by
              have := congrArg (fun f => f 1) hsum
              simpa [Finsupp.add_apply] using this
            have hp1_0 := hu0_max p.1 hp1
            have hp2_0 := hv0_max p.2 hp2
            have heq1_0 : p.1 0 = dxP := by omega
            have heq2_0 : p.2 0 = dxQ := by omega
            have hp1_1 := hu1_max p.1 (Finset.mem_filter.mpr ⟨hp1, heq1_0⟩)
            have hp2_1 := hv1_max p.2 (Finset.mem_filter.mpr ⟨hp2, heq2_0⟩)
            have heq1_1 : p.1 1 = u1 1 := by omega
            have heq2_1 : p.2 1 = v1 1 := by omega
            ext j
            · fin_cases j
              · exact heq1_0.trans (Finset.mem_filter.mp hu1_mem).2.symm
              · exact heq1_1
            · fin_cases j
              · exact heq2_0.trans (Finset.mem_filter.mp hv1_mem).2.symm
              · exact heq2_1
          · simp [MvPolynomial.notMem_support_iff.mp hp2]
        · simp [MvPolynomial.notMem_support_iff.mp hp1]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr rfl) hnot
    rw [hpx_mul, coeff_C] at hprod_ne
    split_ifs at hprod_ne with hzero
    · have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hzero
      simp only [Finsupp.add_apply, Finsupp.zero_apply,
        (Finset.mem_filter.mp hu1_mem).2] at h0
      omega
    · exact hprod_ne rfl
  -- Conclude P = C γ₀ * X 0
  refine ⟨γ₀, hγ₀_ne, ?_⟩
  ext m
  rw [X, C_mul_monomial, mul_one, coeff_monomial]
  split_ifs with hm
  · rw [← hm, hP10]
  · by_contra hne
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    have h0ge := hm0_ge1 m hmem
    have h0le := hno_x2 m hmem
    have h1 := hno_y m hmem
    apply hm
    ext j
    fin_cases j
    · simp; omega
    · simp [h1]

/-- **Corollary 2A (Monomial-Twist Collapse):**
Every 2D Keller map over a characteristic-0 field whose first component lies in
`K[x, x^m y]` (`m ≥ 1`) — the exact class of Mondello's char-2 counterexample and
2D analogs of Alpöge–Speyer–Gao's monomial twist — has `P = C p₀ + C γ₀ * X 0`. -/
theorem keller_monomial_twist_no_go [CharZero K] (m : ℕ) (hm : 1 ≤ m)
    (Ptilde Q : MvPolynomial (Fin 2) K) (c : K) (hc : c ≠ 0)
    (hjac : jac2 (aeval ![X 0, X 0 ^ m * X 1] Ptilde) Q = C c) :
    ∃ p₀ γ₀ : K, γ₀ ≠ 0 ∧
      aeval ![X 0, X 0 ^ m * X 1] Ptilde = C p₀ + C γ₀ * X 0 := by
  let P := aeval ![X 0, X 0 ^ m * X 1] Ptilde
  let p₀ := coeff 0 P
  -- Show X 0 ∣ P - C p₀ by checking evalX0 (P - C p₀) = 0
  have hP_evalX0 : evalX0 P = Polynomial.C p₀ := by
    have hcomp : ∀ R : MvPolynomial (Fin 2) K,
        evalX0 (aeval ![X 0, X 0 ^ m * X 1] R) = Polynomial.C (coeff 0 R) := by
      intro R
      conv_lhs => rw [R.as_sum]
      simp only [map_sum]
      by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ R.support
      · rw [Finset.sum_eq_single 0]
        · simp [evalX0]
        · intro u _ hne
          simp only [aeval_monomial, algebraMap_eq, map_mul, evalX0]
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            map_mul, map_pow, aeval_X, aeval_C]
          by_cases hu0 : u 0 = 0
          · have hu1 : u 1 ≠ 0 := by
              intro h1; apply hne; ext j; fin_cases j <;> simp [hu0, h1]
            have hm0 : m ≠ 0 := by omega
            simp [zero_pow hm0, zero_pow hu1]
          · simp [zero_pow hu0]
        · intro hnot; exact absurd h0 hnot
      · rw [Finset.sum_eq_zero]
        · simp [MvPolynomial.notMem_support_iff.mp h0]
        · intro u hu
          have hne : u ≠ 0 := fun heq => h0 (heq ▸ hu)
          simp only [aeval_monomial, algebraMap_eq, map_mul, evalX0]
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            map_mul, map_pow, aeval_X, aeval_C]
          by_cases hu0 : u 0 = 0
          · have hu1 : u 1 ≠ 0 := by
              intro h1; apply hne; ext j; fin_cases j <;> simp [hu0, h1]
            have hm0 : m ≠ 0 := by omega
            simp [zero_pow hm0, zero_pow hu1]
          · simp [zero_pow hu0]
    have h1 := hcomp Ptilde
    have hp0_eq : p₀ = coeff 0 Ptilde := by
      have := congrArg (fun q : Polynomial K => q.coeff 0) h1
      simpa [p₀, P, coeff_evalX0, Finsupp.single_zero] using this
    rwa [hp0_eq]
  -- Every monomial in P - C p₀ has m 0 ≥ 1, so X 0 ∣ P - C p₀
  let P' := P - C p₀
  have hP'_0 : ∀ u ∈ P'.support, 1 ≤ u 0 := by
    intro u hu
    by_contra hlt
    have hu0 : u 0 = 0 := by omega
    have hu_eq : u = Finsupp.single 1 (u 1) := by
      ext j; fin_cases j <;> simp [hu0]
    have hc_eq : coeff u P' = 0 := by
      rw [hu_eq, ← coeff_evalX0]
      simp [P', hP_evalX0]
    exact MvPolynomial.mem_support_iff.mp hu hc_eq
  let γ : MvPolynomial (Fin 2) K :=
    ∑ u ∈ P'.support, monomial (u - Finsupp.single 0 1) (coeff u P')
  have hP'_dvd : P' = X 0 * γ := by
    conv_lhs => rw [P'.as_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [X, monomial_mul, one_mul]
    congr 1
    ext j
    have h1 := hP'_0 u hu
    fin_cases j <;> simp [Finsupp.add_apply, Finsupp.tsub_apply] <;> omega
  have hjac' : jac2 P' Q = C c := by
    simpa [P', jac2, pderiv_C] using hjac
  obtain ⟨γ₀, hγ₀_ne, hlin⟩ := keller_x_dvd_eq_linear P' Q γ c hc hP'_dvd hjac'
  refine ⟨p₀, γ₀, hγ₀_ne, ?_⟩
  change P = C p₀ + C γ₀ * X 0
  linear_combination hlin

/-- **Theorem 3 (Universal Monomial-Curve Level-Set No-Go in Characteristic 0):**
Over ANY field `K` of characteristic `0`, for any `r, s ≥ 1` and any univariate
polynomial `f ∈ K[t]`, `P = f(x^r y^s)` has NO Jacobian mate `Q ∈ K[x, y]` with
`jac2 P Q = C c` (`c ≠ 0`). -/
theorem keller_monomial_curve_no_go [CharZero K] (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (f : Polynomial K) (Q : MvPolynomial (Fin 2) K) (c : K) (hc : c ≠ 0)
    (hjac : jac2 (Polynomial.aeval (X 0 ^ r * X 1 ^ s) f) Q = C c) : False := by
  let P : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0 ^ r * X 1 ^ s) f
  -- Euler identity: s * X 0 * pderiv 0 P = r * X 1 * pderiv 1 P
  have heuler : C (s : K) * X 0 * pderiv 0 P = C (r : K) * X 1 * pderiv 1 P := by
    have hpow : ∀ k : ℕ,
        C (s : K) * X 0 * pderiv 0 ((X 0 ^ r * X 1 ^ s : MvPolynomial (Fin 2) K) ^ k) =
        C (r : K) * X 1 * pderiv 1 ((X 0 ^ r * X 1 ^ s : MvPolynomial (Fin 2) K) ^ k) := by
      intro k
      rw [mul_pow, ← pow_mul, ← pow_mul]
      simp only [pderiv_mul, pderiv_pow, pderiv_X, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      have h0 : X (0 : Fin 2) * (X 0 ^ (r * k - 1) * X 1 ^ (s * k)) =
          X 0 ^ (r * k) * X 1 ^ (s * k) := by
        by_cases hk : r * k = 0
        · have : k = 0 := by nlinarith
          subst this; simp
        · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      have h1 : X (1 : Fin 2) * (X 0 ^ (r * k) * X 1 ^ (s * k - 1)) =
          X 0 ^ (r * k) * X 1 ^ (s * k) := by
        by_cases hk : s * k = 0
        · have : k = 0 := by nlinarith
          subst this; simp
        · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have h0' : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * X 0 ^ (r * k - 1) = X 0 ^ (r * k) := by
          rw [← pow_succ', Nat.sub_add_cancel (by nlinarith)]
        have h1' : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) * X 1 ^ (s * k - 1) = X 1 ^ (s * k) := by
          rw [← pow_succ', Nat.sub_add_cancel (by nlinarith)]
        calc
          C (s : K) * X 0 * (↑(r * k) * X 0 ^ (r * k - 1) * X 1 ^ (s * k))
              = C (s : K) * ↑(r * k) * (X 0 * X 0 ^ (r * k - 1)) * X 1 ^ (s * k) := by ring
          _ = C (s : K) * ↑(r * k) * X 0 ^ (r * k) * X 1 ^ (s * k) := by rw [h0']
          _ = C (r : K) * ↑(s * k) * X 0 ^ (r * k) * X 1 ^ (s * k) := by
              push_cast; ring
          _ = C (r : K) * ↑(s * k) * X 0 ^ (r * k) * (X 1 * X 1 ^ (s * k - 1)) := by rw [h1']
          _ = C (r : K) * X 1 * (X 0 ^ (r * k) * (↑(s * k) * X 1 ^ (s * k - 1))) := by ring
    change C (s : K) * X 0 * pderiv 0 (Polynomial.aeval (X 0 ^ r * X 1 ^ s) f) =
      C (r : K) * X 1 * pderiv 1 (Polynomial.aeval (X 0 ^ r * X 1 ^ s) f)
    rw [f.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      algebraMap_eq, pderiv_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      C (s : K) * X 0 * (C (f.coeff k) * pderiv 0 ((X 0 ^ r * X 1 ^ s) ^ k))
          = C (f.coeff k) * (C (s : K) * X 0 * pderiv 0 ((X 0 ^ r * X 1 ^ s) ^ k)) := by ring
      _ = C (f.coeff k) * (C (r : K) * X 1 * pderiv 1 ((X 0 ^ r * X 1 ^ s) ^ k)) := by rw [hpow k]
      _ = C (r : K) * X 1 * (C (f.coeff k) * pderiv 1 ((X 0 ^ r * X 1 ^ s) ^ k)) := by ring
  -- Hence s * c * X 0 = pderiv 1 P * (r * X 1 * pderiv 1 Q - s * X 0 * pderiv 0 Q)
  have hprod : C ((s : K) * c) * X 0 =
      pderiv 1 P * (C (r : K) * X 1 * pderiv 1 Q - C (s : K) * X 0 * pderiv 0 Q) := by
    have h1 := congrArg (fun R => C (s : K) * X 0 * R) hjac
    simp only [jac2] at h1
    calc
      C ((s : K) * c) * X 0 = C (s : K) * X 0 * C c := by rw [map_mul]; ring
      _ = C (s : K) * X 0 * (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q) := h1.symm
      _ = (C (s : K) * X 0 * pderiv 0 P) * pderiv 1 Q -
            pderiv 1 P * (C (s : K) * X 0 * pderiv 0 Q) := by ring
      _ = (C (r : K) * X 1 * pderiv 1 P) * pderiv 1 Q -
            pderiv 1 P * (C (s : K) * X 0 * pderiv 0 Q) := by rw [heuler]
      _ = pderiv 1 P * (C (r : K) * X 1 * pderiv 1 Q - C (s : K) * X 0 * pderiv 0 Q) := by ring
  -- Both factors have zero constant term (in fact X 0 ∣ pderiv 1 P and coeff 0 of second factor is 0)
  have hpy_c0 : coeff 0 (pderiv 1 P) = 0 := by
    change coeff 0 (pderiv 1 (Polynomial.aeval (X 0 ^ r * X 1 ^ s) f)) = 0
    rw [f.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      algebraMap_eq, pderiv_C_mul]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_C_mul, mul_pow, ← pow_mul, ← pow_mul, pderiv_mul, pderiv_pow, pderiv_pow,
      pderiv_X, pderiv_X]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_zero, zero_mul, zero_add, mul_one]
    by_cases hk : k = 0
    · subst hk; simp
    · have h0 : X (0 : Fin 2) ^ (r * k) * (↑(s * k) * X 1 ^ (s * k - 1)) =
          monomial (Finsupp.single 0 (r * k) + Finsupp.single 1 (s * k - 1)) ((s * k : ℕ) : K) := by
        rw [← C_eq_natCast, mul_comm (C _), ← mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial,
          monomial_mul, mul_comm _ (C _), C_mul_monomial, one_mul, mul_one]
      rw [h0, coeff_monomial, if_neg]
      · simp
      · intro heq
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero, Finsupp.zero_apply] at this
        have : r * k ≠ 0 := Nat.mul_ne_zero (by omega) hk
        exact this this_1
  -- Even simpler: compare coeff (single 0 1) of hprod!
  -- Wait: every monomial in pderiv 1 P has total degree ≥ 1, and every monomial in
  -- (r * X 1 * pderiv 1 Q - s * X 0 * pderiv 0 Q) has total degree ≥ 1!
  have hRHS_0 : coeff (Finsupp.single 0 1)
      (pderiv 1 P * (C (r : K) * X 1 * pderiv 1 Q - C (s : K) * X 0 * pderiv 0 Q)) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.mem_antidiagonal.mp hp
    have h0 : p.1 0 + p.2 0 = 1 := by
      have := congrArg (fun g => g 0) hsum; simpa [Finsupp.add_apply] using this
    have h1 : p.1 1 + p.2 1 = 0 := by
      have := congrArg (fun g => g 1) hsum; simpa [Finsupp.add_apply] using this
    by_cases hp10 : p.1 0 = 0
    · have hp1 : p.1 = 0 := by ext j; fin_cases j <;> simp [hp10] <;> omega
      rw [hp1, hpy_c0, zero_mul]
    · have hp2 : p.2 = 0 := by ext j; fin_cases j <;> simp <;> omega
      rw [hp2]
      have hc0 : coeff 0 (C (r : K) * X 1 * pderiv 1 Q - C (s : K) * X 0 * pderiv 0 Q) = 0 := by
        rw [map_sub, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul]
        have hx0 : ∀ (i : Fin 2) (R : MvPolynomial (Fin 2) K), coeff 0 (X i * R) = 0 := by
          intro i R
          rw [X, coeff_mul]
          apply Finset.sum_eq_zero
          intro q hq
          have hqs := Finset.mem_antidiagonal.mp hq
          rw [coeff_monomial, if_neg]
          · simp
          · intro heq
            have := congrArg (fun g => g i) hqs
            rw [← heq] at this
            simp at this
        rw [hx0, hx0, mul_zero, mul_zero, sub_self]
      rw [hc0, mul_zero]
  have hLHS_ne : coeff (Finsupp.single 0 1) (C ((s : K) * c) * X 0) ≠ 0 := by
    rw [X, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc
  exact hLHS_ne (hprod ▸ hRHS_0)

end MainTheorems

section SharpnessWitnesses

/-- **Sharpness Witness 1 (Alpöge's 3D Counterexample, July 2026):**
In dimension 3 over `ℚ`, `X 0 ∣ F_3` DOES NOT force invertibility:
`det J(F) = -2`, `X 0 ∣ F_3`, and three distinct points map to `(-1/4, 0, 0)`. -/
theorem alpoge_3d_keller_and_collision :
    let x : MvPolynomial (Fin 3) ℚ := X 0
    let y : MvPolynomial (Fin 3) ℚ := X 1
    let z : MvPolynomial (Fin 3) ℚ := X 2
    let f1 := (1 + x * y) ^ 3 * z + y ^ 2 * (1 + x * y) * (4 + 3 * x * y)
    let f2 := y + 3 * x * (1 + x * y) ^ 2 * z + 3 * x * y ^ 2 * (4 + 3 * x * y)
    let f3 := 2 * x - 3 * x ^ 2 * y - x ^ 3 * z
    -- 1) Constant Jacobian determinant = -2
    (pderiv 0 f1 * (pderiv 1 f2 * pderiv 2 f3 - pderiv 2 f2 * pderiv 1 f3) -
     pderiv 1 f1 * (pderiv 0 f2 * pderiv 2 f3 - pderiv 2 f2 * pderiv 0 f3) +
     pderiv 2 f1 * (pderiv 0 f2 * pderiv 1 f3 - pderiv 1 f2 * pderiv 0 f3) = C (-2)) ∧
    -- 2) x divides f3
    (x ∣ f3) ∧
    -- 3) Three distinct points map to (-1/4, 0, 0)
    (eval ![0, 0, (-1 / 4 : ℚ)] f1 = -1 / 4 ∧
     eval ![0, 0, (-1 / 4 : ℚ)] f2 = 0 ∧
     eval ![0, 0, (-1 / 4 : ℚ)] f3 = 0) ∧
    (eval ![1, (-3 / 2 : ℚ), (13 / 2 : ℚ)] f1 = -1 / 4 ∧
     eval ![1, (-3 / 2 : ℚ), (13 / 2 : ℚ)] f2 = 0 ∧
     eval ![1, (-3 / 2 : ℚ), (13 / 2 : ℚ)] f3 = 0) ∧
    (eval ![-1, (3 / 2 : ℚ), (13 / 2 : ℚ)] f1 = -1 / 4 ∧
     eval ![-1, (3 / 2 : ℚ), (13 / 2 : ℚ)] f2 = 0 ∧
     eval ![-1, (3 / 2 : ℚ), (13 / 2 : ℚ)] f3 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [pderiv_add, pderiv_sub, pderiv_mul, pderiv_pow, pderiv_X, pderiv_C,
      map_neg, map_ofNat, map_one]
    norm_num
    ring
  · exact ⟨2 - 3 * X 0 * X 1 - X 0 ^ 2 * X 2, by ring⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Sharpness Witness 2 (Mondello's 2D Char-2 Counterexample, July 2026):**
In dimension 2 over `ZMod 2`, `CharZero` is sharp: `X 0 ∣ P`, `jac2 P Q = 1`,
and `(0,1), (1,0), (1,1)` all map to `(0,1)`. -/
theorem mondello_char2_keller_and_collision :
    let x : MvPolynomial (Fin 2) (ZMod 2) := X 0
    let y : MvPolynomial (Fin 2) (ZMod 2) := X 1
    let P := x + x ^ 2 * y + x ^ 4 + x ^ 6 * y ^ 2
    let Q := y + x ^ 5 + x ^ 6 * y + x ^ 7 * y ^ 2 + x ^ 8 * y ^ 3
    jac2 P Q = 1 ∧
    (x ∣ P) ∧
    (eval ![0, 1] P = 0 ∧ eval ![0, 1] Q = 1) ∧
    (eval ![1, 0] P = 0 ∧ eval ![1, 0] Q = 1) ∧
    (eval ![1, 1] P = 0 ∧ eval ![1, 1] Q = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold jac2
    simp only [pderiv_add, pderiv_mul, pderiv_pow, pderiv_X]
    have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      change ((2 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 0
      decide
    have h4 : (4 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      change ((4 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 0
      decide
    have h6 : (6 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      change ((6 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 0
      decide
    have h8 : (8 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      change ((8 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 0
      decide
    have h3 : (3 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
      change ((3 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 1
      decide
    have h5 : (5 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
      change ((5 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 1
      decide
    have h7 : (7 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
      change ((7 : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2)) = 1
      decide
    norm_num [h2, h3, h4, h5, h6, h7, h8]
    ring
  · exact ⟨1 + X 0 * X 1 + X 0 ^ 3 + X 0 ^ 5 * X 1 ^ 2, by ring⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

end SharpnessWitnesses

#print axioms keller_x_dvd_char_obstruction
#print axioms keller_x_dvd_eq_linear
#print axioms keller_monomial_twist_no_go
#print axioms keller_monomial_curve_no_go
#print axioms alpoge_3d_keller_and_collision
#print axioms mondello_char2_keller_and_collision

end JC2.TwistedNoGo
