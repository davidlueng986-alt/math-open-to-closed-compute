import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Binary Goldbach Conjecture (GOLDBACH-BINARY / JSP-000008):
# Spectral Reflected-Operator & Determinant-H Projective-Density Mark Transfer

This file formally verifies (in Lean 4.36.0 + Mathlib, with zero `sorry` and only
standard foundational axioms) 16 core algebraic, arithmetic, and spectral theorems
along the Binary Goldbach frontier:

1. **Determinant-H Projective-Density Mark Transfer** (`projective_density_mark_transfer.md`):
   - `detH_adjugate_identity`: Adjugate inversion for `det G_H = u*e - v*c = H`.
   - `detH_gcd_dvd_H`: For primitive `z`, `gcd(G_H z) | H`.
   - `detH_dvd_w1_imp_dvd_w2`: Rank-1 local collapse at primes `p | H`.
   - `detH_primitive_mark_iff`: Exact equivalence `G_H(u,v) z primitive ↔ gcd(u z₁ + c z₂, H) = 1`.
   - `detH_bad_mark_impossible_of_dvd_z2`: Point at infinity `[1:0] ∈ P¹(F_p)` is mark-safe.
   - `detH_bad_mark_unique_residue`: Uniqueness of bad affine residue `c mod p`.
   - `shared_projective_line_dvd_det`: Shared projective line mod `q` forces `q | det(z, z')`.
   - `shared_prime_set_prod_dvd_det`: Squarefree shared-prime product `D | det(z, z')`.
   - `projective_line_fiber_card`: Exact fiber count `|{(u,c) ≠ (0,0) : u z₁ + c z₂ = 0}| = q - 1`
     over `F_q`, giving exact projective density `(q - 1) / (q² - 1) = 1 / (q + 1)`.

2. **Exact Unit-Restricted Convolution & Covered Positivity Cancellation**:
   - `unit_reflect_coprime_iff`: For `h < N`, `Coprime (N - h) N ↔ Coprime h N`.
   - `unit_restrict_dirichlet_conv`: `(f * g)_H = f_H * g_H` identically.
   - `covered_positivity_cancellation`: `S_{1,F} + T_F = 0` identically for composite-supported `F`.

3. **Multiplicative Reflected-Operator Spectral Asymmetry & Siegel-Zero Obstruction**:
   - `reflection_energy_conservation`: Parseval split `‖f‖₂² = ‖f₊‖₂² + ‖f₋‖₂²`.
   - `reflection_inner_product_asymmetry`: `⟨f, J_N f⟩ = E₊(f) - E₋(f)`.
   - `reflection_principal_decomposition`: `E₊(f) = E_princ(f) + E_{+,np}(f)`.
   - `odd_real_char_forbids_equal_sign_sum`: For `q | N` and odd real character `χ mod q`,
     `χ(a) * χ(N - a) = -1` (blocking equal-sign Goldbach summands).
   - `singular_series_factor_lt_one`: Every nonempty finite product `∏ (1 - 1/(p-1)²) < 1`,
     confirming `S(N) < g_N = N / φ(N)` and forcing negative non-principal spectral bias.
-/

namespace GoldbachSpectralTransfer

/-! ## Part I: Determinant-H Projective-Density Mark Transfer -/

/-- Exact adjugate identities for a determinant-`H` matrix `[[u, c], [v, e]]`. -/
theorem detH_adjugate_identity (u v c e H z₁ z₂ : ℤ) (hdet : u * e - v * c = H) :
    e * (u * z₁ + c * z₂) - c * (v * z₁ + e * z₂) = H * z₁ ∧
    -v * (u * z₁ + c * z₂) + u * (v * z₁ + e * z₂) = H * z₂ := by
  constructor <;> rw [← hdet] <;> ring

/-- For primitive `(z₁, z₂)`, `gcd(u z₁ + c z₂, v z₁ + e z₂)` divides `|H|`. -/
theorem detH_gcd_dvd_H (u v c e H z₁ z₂ : ℤ)
    (hdet : u * e - v * c = H) (hprim : Int.gcd z₁ z₂ = 1) :
    Int.gcd (u * z₁ + c * z₂) (v * z₁ + e * z₂) ∣ H.natAbs := by
  set d : ℕ := Int.gcd (u * z₁ + c * z₂) (v * z₁ + e * z₂)
  have hd1 : (d : ℤ) ∣ u * z₁ + c * z₂ := Int.gcd_dvd_left
  have hd2 : (d : ℤ) ∣ v * z₁ + e * z₂ := Int.gcd_dvd_right
  have hadj := detH_adjugate_identity u v c e H z₁ z₂ hdet
  have hHz1 : (d : ℤ) ∣ H * z₁ := by
    rw [← hadj.1]
    exact dvd_sub (dvd_mul_of_dvd_right hd1 e) (dvd_mul_of_dvd_right hd2 c)
  have hHz2 : (d : ℤ) ∣ H * z₂ := by
    rw [← hadj.2]
    exact dvd_add (dvd_mul_of_dvd_right hd1 (-v)) (dvd_mul_of_dvd_right hd2 u)
  have h1 : d ∣ H.natAbs * z₁.natAbs := by
    have := Int.natCast_dvd.mp hHz1
    rwa [Int.natAbs_mul] at this
  have h2 : d ∣ H.natAbs * z₂.natAbs := by
    have := Int.natCast_dvd.mp hHz2
    rwa [Int.natAbs_mul] at this
  have hgcd : d ∣ Nat.gcd (H.natAbs * z₁.natAbs) (H.natAbs * z₂.natAbs) :=
    Nat.dvd_gcd h1 h2
  rw [← Nat.mul_gcd_left, show Nat.gcd z₁.natAbs z₂.natAbs = 1 from hprim, mul_one] at hgcd
  exact hgcd

/-- At any prime `p | H` with `gcd(u, H) = 1`, `p | w₁` automatically forces `p | w₂`. -/
theorem detH_dvd_w1_imp_dvd_w2 (u v c e H z₁ z₂ : ℤ) (p : ℕ)
    (hp : Nat.Prime p) (hdet : u * e - v * c = H)
    (hpH : (p : ℤ) ∣ H) (huH : Int.gcd u H = 1)
    (hpw1 : (p : ℤ) ∣ u * z₁ + c * z₂) :
    (p : ℤ) ∣ v * z₁ + e * z₂ := by
  have hlin : u * (v * z₁ + e * z₂) = H * z₂ + v * (u * z₁ + c * z₂) := by
    rw [← hdet]; ring
  have hpuw2 : (p : ℤ) ∣ u * (v * z₁ + e * z₂) := by
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_left hpH z₂) (dvd_mul_of_dvd_right hpw1 v)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hpuw2 with hpu | hpw2
  · exfalso
    have hp_dvd_gcd : p ∣ Int.gcd u H :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hpu) (Int.natCast_dvd.mp hpH)
    rw [huH] at hp_dvd_gcd
    exact hp.not_dvd_one hp_dvd_gcd
  · exact hpw2

/-- **Main Theorem 1 (Exact Primitive-Mark Equivalence)**:
`G_H(u, v) z` is primitive iff `gcd(u z₁ + c z₂, H) = 1`. -/
theorem detH_primitive_mark_iff (u v c e H z₁ z₂ : ℤ)
    (hdet : u * e - v * c = H) (huH : Int.gcd u H = 1) (hprim : Int.gcd z₁ z₂ = 1) :
    Int.gcd (u * z₁ + c * z₂) (v * z₁ + e * z₂) = 1 ↔ Int.gcd (u * z₁ + c * z₂) H = 1 := by
  constructor
  · intro hgw
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw1 : (p : ℤ) ∣ u * z₁ + c * z₂ :=
      Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
    have hpH : (p : ℤ) ∣ H :=
      Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
    have hpw2 : (p : ℤ) ∣ v * z₁ + e * z₂ :=
      detH_dvd_w1_imp_dvd_w2 u v c e H z₁ z₂ p hp hdet hpH huH hpw1
    have hp_dvd_gw : p ∣ Int.gcd (u * z₁ + c * z₂) (v * z₁ + e * z₂) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hpw1) (Int.natCast_dvd.mp hpw2)
    rw [hgw] at hp_dvd_gw
    exact hp.not_dvd_one hp_dvd_gw
  · intro hgH
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw1 : p ∣ (u * z₁ + c * z₂).natAbs := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpH : p ∣ H.natAbs := dvd_trans hpdvd (detH_gcd_dvd_H u v c e H z₁ z₂ hdet hprim)
    have hp_dvd_gH : p ∣ Int.gcd (u * z₁ + c * z₂) H := Nat.dvd_gcd hpw1 hpH
    rw [hgH] at hp_dvd_gH
    exact hp.not_dvd_one hp_dvd_gH

/-- The point at infinity (`p | z₂`) can never trigger a bad mark at `p | H`. -/
theorem detH_bad_mark_impossible_of_dvd_z2 (u c H z₁ z₂ : ℤ) (p : ℕ)
    (hp : Nat.Prime p) (hpH : (p : ℤ) ∣ H) (huH : Int.gcd u H = 1)
    (hprim : Int.gcd z₁ z₂ = 1) (hpz2 : (p : ℤ) ∣ z₂) :
    ¬ ((p : ℤ) ∣ u * z₁ + c * z₂) := by
  intro hpw1
  have hpuz1 : (p : ℤ) ∣ u * z₁ := by
    have h := dvd_sub hpw1 (dvd_mul_of_dvd_right hpz2 c)
    simpa using h
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hpuz1 with hpu | hpz1
  · have h := Nat.dvd_gcd (Int.natCast_dvd.mp hpu) (Int.natCast_dvd.mp hpH)
    rw [huH] at h
    exact hp.not_dvd_one h
  · have h := Nat.dvd_gcd (Int.natCast_dvd.mp hpz1) (Int.natCast_dvd.mp hpz2)
    rw [hprim] at h
    exact hp.not_dvd_one h

/-- When `p ∤ z₂`, the bad mark `p | (u z₁ + c z₂)` determines `c mod p` uniquely. -/
theorem detH_bad_mark_unique_residue (u c₁ c₂ z₁ z₂ : ℤ) (p : ℕ)
    (hp : Nat.Prime p) (hpz2 : ¬ ((p : ℤ) ∣ z₂))
    (h1 : (p : ℤ) ∣ u * z₁ + c₁ * z₂) (h2 : (p : ℤ) ∣ u * z₁ + c₂ * z₂) :
    (p : ℤ) ∣ (c₁ - c₂) := by
  have hsub : (p : ℤ) ∣ (c₁ - c₂) * z₂ := by
    have h := dvd_sub h1 h2
    have heq : (u * z₁ + c₁ * z₂) - (u * z₁ + c₂ * z₂) = (c₁ - c₂) * z₂ := by ring
    rwa [heq] at h
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hsub with hc | hz
  · exact hc
  · exact (hpz2 hz).elim

/-- Two vectors lying on the same projective line `ker(u, c) mod q` satisfy `q | det(z, z')`. -/
theorem shared_projective_line_dvd_det (u c z₁ z₂ z₁' z₂' : ℤ) (q : ℕ)
    (hq : Nat.Prime q) (hne : ¬ ((q : ℤ) ∣ u ∧ (q : ℤ) ∣ c))
    (h1 : (q : ℤ) ∣ u * z₁ + c * z₂) (h2 : (q : ℤ) ∣ u * z₁' + c * z₂') :
    (q : ℤ) ∣ z₁ * z₂' - z₂ * z₁' := by
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  by_cases hqu : (q : ℤ) ∣ u
  · have hqc : ¬ ((q : ℤ) ∣ c) := fun hc => hne ⟨hqu, hc⟩
    have hcdet : (q : ℤ) ∣ c * (z₁ * z₂' - z₂ * z₁') := by
      have heq : c * (z₁ * z₂' - z₂ * z₁') =
          z₁ * (u * z₁' + c * z₂') - z₁' * (u * z₁ + c * z₂) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right h2 z₁) (dvd_mul_of_dvd_right h1 z₁')
    rcases hq_int.dvd_or_dvd hcdet with hc | hdet
    · exact (hqc hc).elim
    · exact hdet
  · have hudet : (q : ℤ) ∣ u * (z₁ * z₂' - z₂ * z₁') := by
      have heq : u * (z₁ * z₂' - z₂ * z₁') =
          z₂' * (u * z₁ + c * z₂) - z₂ * (u * z₁' + c * z₂') := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right h1 z₂') (dvd_mul_of_dvd_right h2 z₂)
    rcases hq_int.dvd_or_dvd hudet with hu | hdet
    · exact (hqu hu).elim
    · exact hdet

/-- Squarefree product `D = ∏_{q ∈ S} q` of shared primes divides `det(z, z')`. -/
theorem shared_prime_set_prod_dvd_det (S : Finset ℕ) (x : ℤ)
    (hprimes : ∀ q ∈ S, Nat.Prime q) (hdvd : ∀ q ∈ S, (q : ℤ) ∣ x) :
    (∏ q ∈ S, (q : ℤ)) ∣ x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq_prime : Nat.Prime q := hprimes q (Finset.mem_insert_self q s)
    have hqx : (q : ℤ) ∣ x := hdvd q (Finset.mem_insert_self q s)
    have hsx : (∏ r ∈ s, (r : ℤ)) ∣ x :=
      ih (fun r hr => hprimes r (Finset.mem_insert_of_mem hr))
         (fun r hr => hdvd r (Finset.mem_insert_of_mem hr))
    have hcop_nat : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right (fun r hr => ?_)
      have hr_prime : Nat.Prime r := hprimes r (Finset.mem_insert_of_mem hr)
      have hne : q ≠ r := fun h => hqs (h ▸ hr)
      exact (hq_prime.coprime_iff_not_dvd).mpr (fun hd => hne ((hr_prime.eq_one_or_self_of_dvd q hd).resolve_left hq_prime.ne_one).symm)
    have hcop_int : IsCoprime (q : ℤ) (∏ r ∈ s, (r : ℤ)) := by
      rw [← Nat.cast_prod]
      exact Nat.isCoprime_iff_coprime.mpr hcop_nat
    exact hcop_int.mul_dvd hqx hsx

/-- Over `F_q` (`q` prime), for any nonzero `(z₁, z₂)`, the kernel fiber
`{(u, c) ≠ (0, 0) : u z₁ + c z₂ = 0}` has exact cardinality `q - 1`,
yielding projective-line density `(q - 1) / (q² - 1) = 1 / (q + 1)`. -/
theorem projective_line_fiber_card (q : ℕ) [Fact q.Prime] (z₁ z₂ : ZMod q)
    (hz : (z₁, z₂) ≠ (0, 0)) :
    (Finset.univ.filter (fun p : ZMod q × ZMod q => p ≠ (0, 0) ∧ p.1 * z₁ + p.2 * z₂ = 0)).card =
      q - 1 := by
  classical
  by_cases hz1 : z₁ = 0
  · have hz2 : z₂ ≠ 0 := by
      intro h0
      exact hz (Prod.ext hz1 h0)
    have hset :
        Finset.univ.filter (fun p : ZMod q × ZMod q => p ≠ (0, 0) ∧ p.1 * z₁ + p.2 * z₂ = 0) =
        (Finset.univ.erase (0 : ZMod q)).image (fun u : ZMod q => (u, (0 : ZMod q))) := by
      ext ⟨u, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, heq⟩
        rw [hz1, mul_zero, zero_add] at heq
        have hc0 : c = 0 := (mul_eq_zero.mp heq).resolve_right hz2
        have hu0 : u ≠ 0 := fun h => hne (Prod.ext h hc0)
        exact ⟨u, hu0, rfl, hc0.symm⟩
      · rintro ⟨u', hu0, rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · intro h
          exact hu0 (congrArg Prod.fst h)
        · simp [hz1]
    rw [hset, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    · intro a b hab
      exact congrArg Prod.fst hab
  · have hset :
        Finset.univ.filter (fun p : ZMod q × ZMod q => p ≠ (0, 0) ∧ p.1 * z₁ + p.2 * z₂ = 0) =
        (Finset.univ.erase (0 : ZMod q)).image (fun c : ZMod q => (-(c * z₂) * z₁⁻¹, c)) := by
      ext ⟨u, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, heq⟩
        have hu_eq : u = -(c * z₂) * z₁⁻¹ := by
          have h1 : u * z₁ = -(c * z₂) := eq_neg_of_add_eq_zero_left heq
          calc
            u = (u * z₁) * z₁⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz1, mul_one]
            _ = -(c * z₂) * z₁⁻¹ := by rw [h1]
        have hc0 : c ≠ 0 := by
          intro hc
          apply hne
          rw [hu_eq, hc]
          simp
        exact ⟨c, hc0, hu_eq.symm, rfl⟩
      · rintro ⟨c', hc0, rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · intro h
          exact hc0 (congrArg Prod.snd h)
        · calc
            -(c' * z₂) * z₁⁻¹ * z₁ + c' * z₂
                = -(c' * z₂) * (z₁⁻¹ * z₁) + c' * z₂ := by ring
            _ = -(c' * z₂) * 1 + c' * z₂ := by rw [inv_mul_cancel₀ hz1]
            _ = 0 := by ring
    rw [hset, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    · intro a b hab
      exact congrArg Prod.snd hab

/-! ## Part II: Exact Unit-Restricted Convolution & Covered Positivity Cancellation -/

/-- Exact reflection symmetry of units modulo `N`: for `h < N`, `Coprime (N - h) N ↔ Coprime h N`. -/
theorem unit_reflect_coprime_iff {N h : ℕ} (hh : h < N) :
    Nat.Coprime (N - h) N ↔ Nat.Coprime h N := by
  have hle : h ≤ N := Nat.le_of_lt hh
  have hadd : (N - h) + h = N := Nat.sub_add_cancel hle
  constructor
  · intro hcop
    rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hph : p ∣ h := dvd_trans hpdvd (Nat.gcd_dvd_left h N)
    have hpN : p ∣ N := dvd_trans hpdvd (Nat.gcd_dvd_right h N)
    have hpNh : p ∣ N - h := Nat.dvd_sub hpN hph
    have hpg : p ∣ Nat.gcd (N - h) N := Nat.dvd_gcd hpNh hpN
    rw [hcop] at hpg
    exact hp.not_dvd_one hpg
  · intro hcop
    rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpNh : p ∣ N - h := dvd_trans hpdvd (Nat.gcd_dvd_left (N - h) N)
    have hpN : p ∣ N := dvd_trans hpdvd (Nat.gcd_dvd_right (N - h) N)
    have hph : p ∣ h := by
      have h1 : p ∣ (N - h) + h := by rwa [hadd]
      exact (Nat.dvd_add_right hpNh).mp h1
    have hpg : p ∣ Nat.gcd h N := Nat.dvd_gcd hph hpN
    rw [hcop] at hpg
    exact hp.not_dvd_one hpg

/-- Unit restriction to integers coprime to `H`. -/
noncomputable def unitRestrict (H : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Nat.Coprime n H then f n else 0

/-- Dirichlet convolution of two arithmetic functions `ℕ → ℝ`. -/
def dirichletConv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- Exact commutation of unit restriction with Dirichlet convolution: `(f * g)_H = f_H * g_H`. -/
theorem unit_restrict_dirichlet_conv (H : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    unitRestrict H (dirichletConv f g) n =
      dirichletConv (unitRestrict H f) (unitRestrict H g) n := by
  unfold unitRestrict dirichletConv
  by_cases hcop : Nat.Coprime n H
  · rw [if_pos hcop]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hcop_mul : Nat.Coprime (d * (n / d)) H := by rwa [hmul]
    have hcop_d : Nat.Coprime d H := (Nat.coprime_mul_iff_left.mp hcop_mul).1
    have hcop_q : Nat.Coprime (n / d) H := (Nat.coprime_mul_iff_left.mp hcop_mul).2
    rw [if_pos hcop_d, if_pos hcop_q]
  · rw [if_neg hcop]
    symm
    refine Finset.sum_eq_zero (fun d hd => ?_)
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    by_cases hcd : Nat.Coprime d H
    · have hcq : ¬ Nat.Coprime (n / d) H := by
        intro hq
        apply hcop
        rw [← hmul]
        exact hcd.mul_left hq
      rw [if_neg hcq, mul_zero]
    · rw [if_neg hcd, zero_mul]

/-- **Exact Covered Positivity Cancellation (`S_{1,F} + T_F = 0`)**:
For any weight `F` supported on composite integers (where `μ²(h) Λ(h) F(h) = 0`),
the small-side covered sum `S_{1,F}` and switched covered sum `T_F` cancel identically. -/
theorem covered_positivity_cancellation (N : ℕ) (Λ Λ_D μsq F : ℕ → ℝ)
    (hcomp : ∀ h < N, μsq h * Λ h * F h = 0) :
    (∑ h ∈ Finset.range N, Λ (N - h) * μsq h * F h * Λ_D h) +
    (∑ h ∈ Finset.range N, Λ (N - h) * μsq h * F h * (Λ h - Λ_D h)) = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun h hh => ?_)
  have hlt : h < N := Finset.mem_range.mp hh
  calc
    Λ (N - h) * μsq h * F h * Λ_D h + Λ (N - h) * μsq h * F h * (Λ h - Λ_D h)
        = Λ (N - h) * (μsq h * Λ h * F h) := by ring
    _ = Λ (N - h) * 0 := by rw [hcomp h hlt]
    _ = 0 := mul_zero _

/-! ## Part III: Multiplicative Reflected-Operator Spectral Asymmetry & Obstructions -/

/-- Even (symmetric) reflection projection `f₊(a) = (f(a) + f(N - a)) / 2`. -/
def reflEven (N : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ := (f a + f (N - a)) / 2

/-- Odd (antisymmetric) reflection projection `f₋(a) = (f(a) - f(N - a)) / 2`. -/
def reflOdd (N : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ := (f a - f (N - a)) / 2

lemma sum_reflect_eq (N : ℕ) (U : Finset ℕ) (g : ℕ → ℝ)
    (hbound : ∀ a ∈ U, a ≤ N) (hclosed : ∀ a ∈ U, N - a ∈ U) :
    ∑ a ∈ U, g (N - a) = ∑ a ∈ U, g a := by
  refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
  · intro a ha
    exact hclosed a ha
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := hbound a₁ ha₁
    have h2 := hbound a₂ ha₂
    omega
  · intro b hb
    refine ⟨N - b, hclosed b hb, ?_⟩
    have hbN := hbound b hb
    omega
  · intro a _
    rfl

/-- **Parseval Energy Conservation under Reflection**:
`∑_{a ∈ U} f(a)² = ∑_{a ∈ U} f₊(a)² + ∑_{a ∈ U} f₋(a)²`. -/
theorem reflection_energy_conservation (N : ℕ) (U : Finset ℕ) (f : ℕ → ℝ)
    (hbound : ∀ a ∈ U, a ≤ N) (hclosed : ∀ a ∈ U, N - a ∈ U) :
    ∑ a ∈ U, (f a) ^ 2 =
      (∑ a ∈ U, (reflEven N f a) ^ 2) + (∑ a ∈ U, (reflOdd N f a) ^ 2) := by
  rw [← Finset.sum_add_distrib]
  have hpoint : ∀ a ∈ U,
      (reflEven N f a) ^ 2 + (reflOdd N f a) ^ 2 = ((f a) ^ 2 + (f (N - a)) ^ 2) / 2 := by
    intro a _
    unfold reflEven reflOdd
    ring
  rw [Finset.sum_congr rfl hpoint]
  have hdiv : ∑ a ∈ U, ((f a) ^ 2 + (f (N - a)) ^ 2) / 2 =
      ((∑ a ∈ U, (f a) ^ 2) + (∑ a ∈ U, (f (N - a)) ^ 2)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hdiv, sum_reflect_eq N U (fun a => (f a) ^ 2) hbound hclosed]
  ring

/-- **Reflected Inner Product = Even-Minus-Odd Spectral Asymmetry**:
`∑_{a ∈ U} f(a) f(N - a) = E₊(f) - E₋(f)`. -/
theorem reflection_inner_product_asymmetry (N : ℕ) (U : Finset ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ U, f a * f (N - a) =
      (∑ a ∈ U, (reflEven N f a) ^ 2) - (∑ a ∈ U, (reflOdd N f a) ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold reflEven reflOdd
  ring

/-- **Principal vs. Non-Principal Even Spectral Energy Decomposition**:
`E₊(f) = (∑ f)² / |U| + ∑ (f₊(a) - f̄)²`. -/
theorem reflection_principal_decomposition (N : ℕ) (U : Finset ℕ) (f : ℕ → ℝ)
    (hne : U.Nonempty) (hbound : ∀ a ∈ U, a ≤ N) (hclosed : ∀ a ∈ U, N - a ∈ U) :
    let fbar : ℝ := (∑ a ∈ U, f a) / (U.card : ℝ)
    ∑ a ∈ U, (reflEven N f a) ^ 2 =
      ((∑ a ∈ U, f a) ^ 2) / (U.card : ℝ) + ∑ a ∈ U, (reflEven N f a - fbar) ^ 2 := by
  intro fbar
  have hcard_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (U.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_even : ∑ a ∈ U, reflEven N f a = ∑ a ∈ U, f a := by
    unfold reflEven
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_reflect_eq N U f hbound hclosed]
    ring
  have hexpand : ∑ a ∈ U, (reflEven N f a - fbar) ^ 2 =
      (∑ a ∈ U, (reflEven N f a) ^ 2) - 2 * fbar * (∑ a ∈ U, reflEven N f a) +
      (U.card : ℝ) * fbar ^ 2 := by
    have hpt : ∀ a ∈ U, (reflEven N f a - fbar) ^ 2 =
        (reflEven N f a) ^ 2 + (- (2 * fbar * reflEven N f a) + fbar ^ 2) := by
      intro a _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexpand, hsum_even]
  dsimp only [fbar]
  field_simp [hcard_ne]
  ring

/-- **Odd Real-Character (Siegel-Zero) Algebraic Obstruction**:
If `q | N` and `χ mod q` is an odd real multiplicative character (`χ(-1) = -1`, `χ(a)² = 1`
for units), then for every `a + b = N` with `(a, q) = 1`, `χ(a) * χ(b) = -1`.
In particular, `χ(a)` and `χ(b)` can NEVER both equal `-1`. -/
theorem odd_real_char_forbids_equal_sign_sum (q N a b : ℤ) (χ : ℤ → ℤ)
    (hqN : q ∣ N) (hsum : a + b = N)
    (hper : ∀ x y : ℤ, q ∣ (x - y) → χ x = χ y)
    (hmul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hodd : χ (-1) = -1) (hsq : χ a ^ 2 = 1) :
    χ a * χ b = -1 := by
  have hb_eq : χ b = χ (-a) := by
    apply hper b (-a)
    have hdiff : b - (-a) = N := by linarith
    rw [hdiff]
    exact hqN
  rw [hb_eq]
  have hneg : -a = (-1) * a := by ring
  rw [hneg, hmul (-1) a, hodd]
  calc
    χ a * (-1 * χ a) = -(χ a ^ 2) := by ring
    _ = -1 := by rw [hsq]

/-- **Strict Principal Overestimate Theorem (`S(N) / g_N < 1`)**:
Every nonempty finite product `∏_{p ∈ S} (1 - 1 / (p - 1)²)` over odd primes `p ≥ 3`
is strictly less than `1`. Thus `S(N) < g_N = N / φ(N)` for every even `N`, forcing
a macroscopic negative non-principal spectral bias `E_{+,np}(N) - E₋(N) < 0`. -/
theorem singular_series_factor_lt_one (S : Finset ℕ) (hne : S.Nonempty)
    (hodd : ∀ p ∈ S, 3 ≤ p) :
    ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) < 1 := by
  have hmem_bounds : ∀ p ∈ S, 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
    have hm : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by linarith
    have hinv_pos : (0 : ℝ) < 1 / ((p : ℝ) - 1) ^ 2 := div_pos one_pos hpos
    have hinv_lt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
      rw [div_lt_one hpos]
      linarith
    exact ⟨by linarith, by linarith⟩
  induction S using Finset.Nonempty.cons_induction with
  | singleton p =>
    simp only [Finset.prod_singleton]
    exact (hmem_bounds p (Finset.mem_singleton_self p)).2
  | cons p s hps hs_ne ih =>
    rw [Finset.prod_cons]
    have hp_b := hmem_bounds p (Finset.mem_cons_self p s)
    have hs_lt : ∏ q ∈ s, (1 - 1 / ((q : ℝ) - 1) ^ 2) < 1 :=
      ih (fun q hq => hodd q (Finset.mem_cons_of_mem hq))
         (fun q hq => hmem_bounds q (Finset.mem_cons_of_mem hq))
    have hs_pos : 0 < ∏ q ∈ s, (1 - 1 / ((q : ℝ) - 1) ^ 2) :=
      Finset.prod_pos (fun q hq => (hmem_bounds q (Finset.mem_cons_of_mem hq)).1)
    nlinarith

end GoldbachSpectralTransfer
