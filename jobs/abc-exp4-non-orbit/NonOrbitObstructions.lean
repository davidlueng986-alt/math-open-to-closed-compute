import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Orbit Obstructions to Disproving the ABC Conjecture

This file formalizes four unconditional structural obstructions for non-orbit
constructions attempting to disprove the ABC conjecture:

1. **Fixed-Lattice 3-Modulus Obstruction**: For any triple `a = M₁ u`, `b = M₂ v`,
   `c = M₃ w`, the exact cofactor identity `c * (a * b) = (M₁ * M₂ * M₃) * (u * v * w)`
   forces Minkowski-generic lattice vectors (`a * b ≥ γ * M₁ M₂ M₃`) with bounded
   cofactor repeated-prime excess to satisfy the ABC bound.
2. **Universal `S`-Smooth Pigeonhole (Rankin–Euler) Obstruction**: For every
   `η > 0`, there is an explicit finite constant `C(η)` independent of both
   the finite prime set `S` and threshold `Y` such that
   `Ψ(Y, S) ≤ C(η) * rad(S) * Y^η`. Consequently, for every `ε > 0`, the worst-case
   guaranteed ABC ratio of any `S`-smooth pigeonhole / congruence-lattice construction
   is uniformly bounded by `C(ε/(1+ε))^(1+ε)`.
3. **Pell Family Exact Excess Obstruction**: For `x^2 = 1 + D * y^2` (`x ≥ 2`),
   `D * (x^2)^2 ≤ 2 * (rad(1 * D * y^2 * x^2) * excess(x) * excess(D * y))^2`.
4. **Cyclotomic Power Family Exact Excess Obstruction**: For `x ≥ 2`, `n ≥ 1`,
   `x^n * rad(x) ≤ 2 * rad(1 * (x^n - 1) * x^n) * excess(x^n - 1)`.
-/

open Finset
open scoped BigOperators

namespace ABC.NonOrbitObstructions

/-! ### Core arithmetic definitions -/

/-- The radical (product of distinct prime divisors) of a natural number. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The repeated-prime excess `n / radical n`. -/
def excess (n : ℕ) : ℕ := n / radical n

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem radical_dvd (n : ℕ) : radical n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem radical_mul_excess (n : ℕ) : radical n * excess n = n :=
  Nat.mul_div_cancel' (radical_dvd n)

theorem radical_dvd_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    radical m ∣ radical n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

theorem radical_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    radical m ≤ radical n :=
  Nat.le_of_dvd (radical_pos n) (radical_dvd_of_dvd hn h)

theorem radical_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    radical (m * n) = radical m * radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union h.disjoint_primeFactors]

theorem radical_pow {n k : ℕ} (hk : k ≠ 0) : radical (n ^ k) = radical n := by
  unfold radical
  rw [Nat.primeFactors_pow n hk]

/-! ### Part I: 3-Modulus Fixed-Lattice Cofactor Identity & Minkowski Obstruction -/

/-- Exact cofactor identity for a 3-modulus congruence lattice triple. -/
theorem fixed_lattice_cofactor_identity {a b c M₁ M₂ M₃ u v w : ℕ}
    (ha : a = M₁ * u) (hb : b = M₂ * v) (hc : c = M₃ * w) :
    c * (a * b) = (M₁ * M₂ * M₃) * (u * v * w) := by
  rw [ha, hb, hc]
  ring

/-- Any Minkowski-generic lattice vector (`a * b ≥ M₁ * M₂ * M₃`) has cofactor `u * v * w ≥ c`. -/
theorem minkowski_generic_cofactor_ge_c {a b c M₁ M₂ M₃ u v w : ℕ}
    (ha : a = M₁ * u) (hb : b = M₂ * v) (hc : c = M₃ * w)
    (hM : 0 < M₁ * M₂ * M₃) (hgen : M₁ * M₂ * M₃ ≤ a * b) :
    c ≤ u * v * w := by
  have hid := fixed_lattice_cofactor_identity ha hb hc
  nlinarith

/-- Exact integer radical inequality for any 3-modulus lattice triple. -/
theorem fixed_lattice_radical_inequality {a b c M₁ M₂ M₃ u v w : ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (ha : a = M₁ * u) (hb : b = M₂ * v) (hc : c = M₃ * w) :
    c * (a * b) * radical (u * v * w) ≤
      (M₁ * M₂ * M₃) * (u * v * w) * radical (a * b * c) := by
  have hdvd : u * v * w ∣ a * b * c := ⟨M₁ * M₂ * M₃, by rw [ha, hb, hc]; ring⟩
  have habc_ne : a * b * c ≠ 0 := by positivity
  have hrad : radical (u * v * w) ≤ radical (a * b * c) := radical_le_of_dvd habc_ne hdvd
  rw [fixed_lattice_cofactor_identity ha hb hc]
  exact Nat.mul_le_mul_left _ hrad

/-- Minkowski-generic fixed-lattice obstruction: if `a * b ≥ γ * M` and the cofactor
`W = u * v * w` satisfies `W ≤ B * rad(W)^(1 + ε)`, then `c ≤ (B / γ) * rad(abc)^(1 + ε)`. -/
theorem minkowski_generic_abc_obstruction {a b c M₁ M₂ M₃ u v w : ℕ}
    {γ B ε : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (ha : a = M₁ * u) (hb : b = M₂ * v) (hc : c = M₃ * w)
    (hγ : 0 < γ) (hB : 0 < B) (hε : 0 ≤ ε)
    (hgen : γ * ((M₁ * M₂ * M₃ : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ))
    (hexcess : ((u * v * w : ℕ) : ℝ) ≤ B * (radical (u * v * w) : ℝ) ^ (1 + ε)) :
    (c : ℝ) ≤ (B / γ) * (radical (a * b * c) : ℝ) ^ (1 + ε) := by
  have hM_pos_nat : 0 < M₁ * M₂ * M₃ := by
    have hM1 : 0 < M₁ := Nat.pos_of_ne_zero (by intro h; simp [h] at ha; omega)
    have hM2 : 0 < M₂ := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
    have hM3 : 0 < M₃ := Nat.pos_of_ne_zero (by intro h; simp [h] at hc; omega)
    positivity
  have hM_pos : (0 : ℝ) < ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by exact_mod_cast hM_pos_nat
  have hid_nat := fixed_lattice_cofactor_identity ha hb hc
  have hid : (c : ℝ) * ((a * b : ℕ) : ℝ) =
      ((M₁ * M₂ * M₃ : ℕ) : ℝ) * ((u * v * w : ℕ) : ℝ) := by
    exact_mod_cast hid_nat
  have h1 : γ * ((M₁ * M₂ * M₃ : ℕ) : ℝ) * (c : ℝ) ≤
      ((M₁ * M₂ * M₃ : ℕ) : ℝ) * ((u * v * w : ℕ) : ℝ) := by
    calc γ * ((M₁ * M₂ * M₃ : ℕ) : ℝ) * (c : ℝ)
        ≤ ((a * b : ℕ) : ℝ) * (c : ℝ) :=
          mul_le_mul_of_nonneg_right hgen (Nat.cast_nonneg c)
      _ = (c : ℝ) * ((a * b : ℕ) : ℝ) := by ring
      _ = ((M₁ * M₂ * M₃ : ℕ) : ℝ) * ((u * v * w : ℕ) : ℝ) := hid
  have h2 : γ * (c : ℝ) ≤ ((u * v * w : ℕ) : ℝ) := by
    have h1' : ((M₁ * M₂ * M₃ : ℕ) : ℝ) * (γ * (c : ℝ)) ≤
        ((M₁ * M₂ * M₃ : ℕ) : ℝ) * ((u * v * w : ℕ) : ℝ) := by linarith
    exact le_of_mul_le_mul_left h1' hM_pos
  have hdvd : u * v * w ∣ a * b * c := ⟨M₁ * M₂ * M₃, by rw [ha, hb, hc]; ring⟩
  have hrad_nat : radical (u * v * w) ≤ radical (a * b * c) :=
    radical_le_of_dvd (by positivity) hdvd
  have hrad_rpow : (radical (u * v * w) : ℝ) ^ (1 + ε) ≤ (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_nat) (by linarith)
  have h3 : γ * (c : ℝ) ≤ B * (radical (a * b * c) : ℝ) ^ (1 + ε) :=
    h2.trans (hexcess.trans (mul_le_mul_of_nonneg_left hrad_rpow hB.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith

/-! ### Part II: Universal `S`-Smooth Pigeonhole (Rankin–Euler) Obstruction -/

/-- Positive `S`-smooth integers up to `Y`. -/
def smoothSet (S : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S)

/-- Radical of a finite set of primes `S`. -/
def radSet (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

private theorem smoothSet_empty_subset (Y : ℕ) : smoothSet ∅ Y ⊆ {1} := by
  intro n hn
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Finset.not_mem_empty,
    imp_false] at hn
  rw [Finset.mem_singleton]
  by_contra hne
  have hge2 : 2 ≤ n := by omega
  have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hmin, hdvd, by omega⟩
  exact hn.2 n.minFac hmem

private theorem sum_image_le_real {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → ℕ) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg (f a)]
    · rw [Finset.sum_insert hmem]
      linarith

private theorem one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [← neg_sub 1 (r ^ N), ← neg_sub 1 r, neg_div_neg_eq]
  rw [hrew, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

private theorem smooth_inv_rpow_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Y : ℕ) {η : ℝ} (hη : 0 < η) :
    ∑ n ∈ smoothSet S Y, ((n : ℝ) ^ η)⁻¹ ≤ ∏ p ∈ S, (1 - ((p : ℝ) ^ η)⁻¹)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub := smoothSet_empty_subset Y
    calc ∑ n ∈ smoothSet ∅ Y, ((n : ℝ) ^ η)⁻¹
        ≤ ∑ n ∈ ({1} : Finset ℕ), ((n : ℝ) ^ η)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro x _ _; positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let f : ℕ × ℕ → ℕ := fun km => p ^ km.1 * km.2
    let dom := Finset.range (Y + 1) ×ˢ smoothSet S Y
    have hsub : smoothSet (insert p S) Y ⊆ dom.image f := by
      intro n hn
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnY⟩, hfac⟩
      have hn_ne : n ≠ 0 := by omega
      let k := n.factorization p
      let m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
      have hk_lt : k < Y + 1 := by
        have h2p : 2 ≤ p := hp.two_le
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left h2p k
        have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq, mul_zero] at hn_eq
        omega
      have hm_le : m ≤ Y := by
        have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hm_le_n : m ≤ n := by
          calc m = 1 * m := (one_mul m).symm
            _ ≤ p ^ k * m := Nat.mul_le_mul_right m hpk_pos
            _ = n := hn_eq
        exact hm_le_n.trans hnY
      have hm_smooth : m ∈ smoothSet S Y := by
        simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hm_pos, hm_le⟩, fun q hq => ?_⟩
        have hq_mem : q ∈ n.primeFactors :=
          Nat.primeFactors_mono ⟨p ^ k, by rw [mul_comm, hn_eq]⟩ hn_ne hq
        have hq_ins := hfac q hq_mem
        rcases Finset.mem_insert.mp hq_ins with rfl | hqS
        · exfalso
          have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hq
          rcases hp_dvd_m with ⟨t, ht⟩
          have hsucc : p ^ (k + 1) ∣ n := by
            refine ⟨t, ?_⟩
            calc n = p ^ k * m := hn_eq.symm
              _ = p ^ k * (p * t) := by rw [ht]
              _ = p ^ (k + 1) * t := by rw [pow_succ]; ring
          exact Nat.pow_succ_factorization_not_dvd hn_ne hp hsucc
        · exact hqS
      exact Finset.mem_image.mpr
        ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, hm_smooth⟩, hn_eq⟩
    have hstep1 : ∑ n ∈ smoothSet (insert p S) Y, ((n : ℝ) ^ η)⁻¹ ≤
        ∑ km ∈ dom, ((f km : ℝ) ^ η)⁻¹ := by
      calc ∑ n ∈ smoothSet (insert p S) Y, ((n : ℝ) ^ η)⁻¹
          ≤ ∑ n ∈ dom.image f, ((n : ℝ) ^ η)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ∑ km ∈ dom, ((f km : ℝ) ^ η)⁻¹ :=
            sum_image_le_real f (fun x => ((x : ℝ) ^ η)⁻¹) (fun _ => by positivity)
    have hstep2 : ∑ km ∈ dom, ((f km : ℝ) ^ η)⁻¹ =
        (∑ k ∈ Finset.range (Y + 1), (((p : ℝ) ^ η)⁻¹) ^ k) *
          ∑ m ∈ smoothSet S Y, ((m : ℝ) ^ η)⁻¹ := by
      dsimp only [dom, f]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
        mul_inv, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
        mul_comm (k : ℝ) η, Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_rpow_gt1 : (1 : ℝ) < (p : ℝ) ^ η := Real.one_lt_rpow hp_gt1 hη
    have hr_lt1 : ((p : ℝ) ^ η)⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one (by linarith)]
      exact hp_rpow_gt1
    have hgeom := geom_sum_le_inv_one_sub (by positivity : 0 ≤ ((p : ℝ) ^ η)⁻¹) hr_lt1 (Y + 1)
    have hih := ih hS'
    have hsum_nonneg : 0 ≤ ∑ m ∈ smoothSet S Y, ((m : ℝ) ^ η)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hinv_nonneg : 0 ≤ (1 - ((p : ℝ) ^ η)⁻¹)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr hr_lt1.le)
    rw [Finset.prod_insert hpS]
    exact hstep1.trans (hstep2.le.trans (mul_le_mul hgeom hih hsum_nonneg hinv_nonneg))

/-- Rankin's bound for `S`-smooth integers up to `Y`. -/
theorem rankin_smooth_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Y : ℕ) {η : ℝ} (hη : 0 < η) :
    ((smoothSet S Y).card : ℝ) ≤
      (Y : ℝ) ^ η * ∏ p ∈ S, (1 - ((p : ℝ) ^ η)⁻¹)⁻¹ := by
  have hcard : ((smoothSet S Y).card : ℝ) ≤
      (Y : ℝ) ^ η * ∑ n ∈ smoothSet S Y, ((n : ℝ) ^ η)⁻¹ := by
    rw [Finset.mul_sum]
    calc ((smoothSet S Y).card : ℝ)
        = ∑ _n ∈ smoothSet S Y, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ smoothSet S Y, (Y : ℝ) ^ η * ((n : ℝ) ^ η)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hnr_pos : (0 : ℝ) < (n : ℝ) ^ η := Real.rpow_pos_of_pos hn_pos η
          have hle : (n : ℝ) ^ η ≤ (Y : ℝ) ^ η :=
            Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn.1.2) hη.le
          rw [← div_eq_mul_inv, one_le_div hnr_pos]
          exact hle
  exact hcard.trans (mul_le_mul_of_nonneg_left (smooth_inv_rpow_sum_le S hS Y hη) (by positivity))

private noncomputable def eulerRatio (η : ℝ) (p : ℕ) : ℝ :=
  ((p : ℝ) * (1 - ((p : ℝ) ^ η)⁻¹))⁻¹

private noncomputable def badFactor (η : ℝ) (p : ℕ) : ℝ :=
  max 1 (eulerRatio η p)

/-- Universal Rankin–Euler obstruction: for any `η > 0`, there is a constant `C(η) > 0`
independent of `S` and `Y` such that `Ψ(Y, S) ≤ C(η) * rad(S) * Y^η`. -/
theorem rankin_euler_uniform_obstruction {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ Y : ℕ,
      ((smoothSet S Y).card : ℝ) ≤ C * (radSet S : ℝ) * (Y : ℝ) ^ η := by
  classical
  let P₀ : Finset ℕ := (Finset.range (Nat.ceil ((2 : ℝ) ^ (1 / η)) + 1)).filter Nat.Prime
  refine ⟨∏ p ∈ P₀, badFactor η p, ?_, ?_⟩
  · exact Finset.prod_pos fun p _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · intro S hS Y
    have hrankin := rankin_smooth_bound S hS Y hη
    have hrad_pos : (0 : ℝ) < (radSet S : ℝ) := by
      unfold radSet
      exact_mod_cast Finset.prod_pos (fun p hp => (hS p hp).pos)
    have hprod_eq : (∏ p ∈ S, (1 - ((p : ℝ) ^ η)⁻¹)⁻¹) =
        (radSet S : ℝ) * ∏ p ∈ S, eulerRatio η p := by
      unfold radSet eulerRatio
      rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
    have hprod_le : (∏ p ∈ S, eulerRatio η p) ≤ ∏ p ∈ P₀, badFactor η p := by
      have h1 : (∏ p ∈ S, eulerRatio η p) ≤ ∏ p ∈ S, badFactor η p := by
        apply Finset.prod_le_prod
        · intro p hp
          unfold eulerRatio
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
          have hp_rpow_gt1 : (1 : ℝ) < (p : ℝ) ^ η := Real.one_lt_rpow hp_gt1 hη
          have hr_lt1 : ((p : ℝ) ^ η)⁻¹ < 1 := by
            rw [inv_eq_one_div, div_lt_one (by linarith)]
            exact hp_rpow_gt1
          exact inv_nonneg.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hr_lt1.le))
        · intro p _
          exact le_max_right _ _
      have h2 : (∏ p ∈ S, badFactor η p) ≤ ∏ p ∈ S ∪ P₀, badFactor η p := by
        rw [← Finset.prod_sdiff Finset.subset_union_left]
        have hone : 1 ≤ ∏ p ∈ (S ∪ P₀) \ S, badFactor η p :=
          one_le_prod_real fun p _ => le_max_left _ _
        have hnonneg : 0 ≤ ∏ p ∈ S, badFactor η p :=
          Finset.prod_nonneg fun p _ => le_trans zero_le_one (le_max_left _ _)
        nlinarith
      have h3 : (∏ p ∈ S ∪ P₀, badFactor η p) = ∏ p ∈ P₀, badFactor η p := by
        symm
        apply Finset.prod_subset Finset.subset_union_right
        intro p hpU hpNot
        have hpS : p ∈ S := (Finset.mem_union.mp hpU).resolve_right hpNot
        have hp : p.Prime := hS p hpS
        have hp_ge_nat : Nat.ceil ((2 : ℝ) ^ (1 / η)) + 1 ≤ p := by
          by_contra hlt
          push_neg at hlt
          exact hpNot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)
        have hp_ge : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
          have hceil := Nat.le_ceil ((2 : ℝ) ^ (1 / η))
          have hcast : (Nat.ceil ((2 : ℝ) ^ (1 / η)) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (show Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ p by omega)
          exact hceil.trans hcast
        have hp_rpow : (2 : ℝ) ≤ (p : ℝ) ^ η := by
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne',
                  Real.rpow_one]
            _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hp_ge hη.le
        have hsub_ge : (1 / 2 : ℝ) ≤ 1 - ((p : ℝ) ^ η)⁻¹ := by
          have hinv : ((p : ℝ) ^ η)⁻¹ ≤ (1 / 2 : ℝ) := by
            rw [inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hp_rpow
          linarith
        have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hdenom : (1 : ℝ) ≤ (p : ℝ) * (1 - ((p : ℝ) ^ η)⁻¹) := by nlinarith
        have hrat : eulerRatio η p ≤ 1 := by
          unfold eulerRatio
          rw [inv_eq_one_div, div_le_one (by linarith)]
          exact hdenom
        exact max_eq_left hrat
      exact h1.trans (h2.trans h3.le)
    calc ((smoothSet S Y).card : ℝ)
        ≤ (Y : ℝ) ^ η * ((radSet S : ℝ) * ∏ p ∈ S, eulerRatio η p) := by
          rw [← hprod_eq]; exact hrankin
      _ ≤ (Y : ℝ) ^ η * ((radSet S : ℝ) * ∏ p ∈ P₀, badFactor η p) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hprod_le hrad_pos.le
      _ = (∏ p ∈ P₀, badFactor η p) * (radSet S : ℝ) * (Y : ℝ) ^ η := by ring

/-- Universal barrier to `S`-smooth pigeonhole ABC disproofs: for any fixed `ε > 0`,
there is `K(ε) > 0` such that any pigeonhole choice `(S, Y, Δ, M)` with `1 ≤ Δ ≤ Y`
and `M * (Y / Δ) ≤ Ψ(Y, S)` satisfies `M^(1+ε) ≤ K(ε) * rad(S)^(1+ε) * Δ^ε`. -/
theorem pigeonhole_abc_barrier {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ (Y Δ M : ℕ), 1 ≤ Δ → Δ ≤ Y →
        (M : ℝ) * ((Y : ℝ) / (Δ : ℝ)) ≤ ((smoothSet S Y).card : ℝ) →
        (M : ℝ) ^ (1 + ε) ≤ K * (radSet S : ℝ) ^ (1 + ε) * (Δ : ℝ) ^ ε := by
  let η : ℝ := ε / (1 + ε)
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hη : 0 < η := div_pos hε h1ε
  obtain ⟨C, hC, hbound⟩ := rankin_euler_uniform_obstruction hη
  refine ⟨C ^ (1 + ε), Real.rpow_pos_of_pos hC _, ?_⟩
  intro S hS Y Δ M hΔ1 hΔY hpigeon
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hΔY_r : (Δ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hΔY
  have hM_le : (M : ℝ) ≤ (Δ : ℝ) / (Y : ℝ) * (C * (radSet S : ℝ) * (Y : ℝ) ^ η) := by
    have h1 := hpigeon.trans (hbound S hS Y)
    have hdiv : (0 : ℝ) < (Y : ℝ) / (Δ : ℝ) := div_pos hY_pos hΔ_pos
    have h2 : (M : ℝ) ≤ (C * (radSet S : ℝ) * (Y : ℝ) ^ η) / ((Y : ℝ) / (Δ : ℝ)) :=
      (le_div_iff₀ hdiv).mpr h1
    have heq : (C * (radSet S : ℝ) * (Y : ℝ) ^ η) / ((Y : ℝ) / (Δ : ℝ)) =
        (Δ : ℝ) / (Y : ℝ) * (C * (radSet S : ℝ) * (Y : ℝ) ^ η) := by
      field_simp [hY_pos.ne', hΔ_pos.ne']
    rwa [← heq]
  have hpow : (M : ℝ) ^ (1 + ε) ≤
      ((Δ : ℝ) / (Y : ℝ) * (C * (radSet S : ℝ) * (Y : ℝ) ^ η)) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le h1ε.le
  have hη_mul : η * (1 + ε) = ε := by
    dsimp [η]
    field_simp [h1ε.ne']
  have hrad_nonneg : (0 : ℝ) ≤ (radSet S : ℝ) := Nat.cast_nonneg _
  have hrhs : ((Δ : ℝ) / (Y : ℝ) * (C * (radSet S : ℝ) * (Y : ℝ) ^ η)) ^ (1 + ε) =
      C ^ (1 + ε) * (radSet S : ℝ) ^ (1 + ε) * (((Δ : ℝ) / (Y : ℝ)) ^ (1 + ε) * (Y : ℝ) ^ ε) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC.le hrad_nonneg,
      ← Real.rpow_mul hY_pos.le, hη_mul]
    ring
  have hgap : ((Δ : ℝ) / (Y : ℝ)) ^ (1 + ε) * (Y : ℝ) ^ ε ≤ (Δ : ℝ) ^ ε := by
    rw [Real.div_rpow hΔ_pos.le hY_pos.le, Real.rpow_add hΔ_pos, Real.rpow_one,
      Real.rpow_add hY_pos, Real.rpow_one]
    have hYε : (Y : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hY_pos ε).ne'
    have hsimp : (Δ : ℝ) * (Δ : ℝ) ^ ε / ((Y : ℝ) * (Y : ℝ) ^ ε) * (Y : ℝ) ^ ε =
        ((Δ : ℝ) / (Y : ℝ)) * (Δ : ℝ) ^ ε := by
      field_simp [hY_pos.ne', hYε]
    rw [hsimp]
    have hratio : (Δ : ℝ) / (Y : ℝ) ≤ 1 := (div_le_one hY_pos).mpr hΔY_r
    calc ((Δ : ℝ) / (Y : ℝ)) * (Δ : ℝ) ^ ε
        ≤ 1 * (Δ : ℝ) ^ ε := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (Δ : ℝ) ^ ε := one_mul _
  calc (M : ℝ) ^ (1 + ε)
      ≤ C ^ (1 + ε) * (radSet S : ℝ) ^ (1 + ε) *
          (((Δ : ℝ) / (Y : ℝ)) ^ (1 + ε) * (Y : ℝ) ^ ε) := by
        rw [← hrhs]; exact hpow
    _ ≤ C ^ (1 + ε) * (radSet S : ℝ) ^ (1 + ε) * (Δ : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hgap (by positivity)

/-! ### Part III: Pell Family Exact Excess Obstruction -/

theorem pell_coprime {D x y : ℕ} (h : x ^ 2 = 1 + D * y ^ 2) : x.Coprime (D * y) := by
  by_contra hnc
  obtain ⟨p, hp, hpx, hpDy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpx2 : p ∣ x ^ 2 := hpx.trans (dvd_pow_self x (by decide))
  have hpDy2 : p ∣ D * y ^ 2 := by
    rcases hp.dvd_mul.mp hpDy with hpD | hpy
    · exact dvd_mul_of_dvd_left hpD (y ^ 2)
    · exact dvd_mul_of_dvd_right (hpy.trans (dvd_pow_self y (by decide))) D
  rcases hpx2 with ⟨k₁, hk₁⟩
  rcases hpDy2 with ⟨k₂, hk₂⟩
  have hp1 : p ∣ 1 := ⟨k₁ - k₂, by rw [Nat.mul_sub_left_distrib, ← hk₁, ← hk₂]; omega⟩
  exact hp.ne_one (Nat.dvd_one.mp hp1)

theorem pell_radical_eq {D x y : ℕ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 2 = 1 + D * y ^ 2) :
    radical (1 * (D * y ^ 2) * x ^ 2) = radical x * radical (D * y) := by
  have hcop := pell_coprime h
  have hDy2_ne : D * y ^ 2 ≠ 0 := by positivity
  have hx2_ne : x ^ 2 ≠ 0 := by positivity
  have hpf_Dy2 : (D * y ^ 2).primeFactors = (D * y).primeFactors := by
    rw [Nat.primeFactors_mul hD.ne' (pow_ne_zero 2 hy.ne'),
      Nat.primeFactors_pow y (by decide : (2 : ℕ) ≠ 0),
      ← Nat.primeFactors_mul hD.ne' hy.ne']
  have hrad_Dy2 : radical (D * y ^ 2) = radical (D * y) := by
    unfold radical; rw [hpf_Dy2]
  have hcop2 : (D * y ^ 2).Coprime (x ^ 2) := by
    have h1 : x.Coprime D := hcop.coprime_dvd_right (dvd_mul_right D y)
    have h2 : x.Coprime y := hcop.coprime_dvd_right (dvd_mul_left y D)
    exact ((h1.mul_right (h2.pow_right 2)).pow_left 2).symm
  rw [one_mul, radical_mul_of_coprime hDy2_ne hx2_ne hcop2, hrad_Dy2,
    radical_pow (by decide : (2 : ℕ) ≠ 0), mul_comm]

/-- Exact integer excess identity for a Pell triple `(1, D*y^2, x^2)`. -/
theorem pell_exact_excess_identity {D x y : ℕ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 2 = 1 + D * y ^ 2) :
    x ^ 2 * (D * y) = x * radical (1 * (D * y ^ 2) * x ^ 2) * excess x * excess (D * y) := by
  rw [pell_radical_eq hD hx hy h]
  have hx_eq := radical_mul_excess x
  have hDy_eq := radical_mul_excess (D * y)
  calc x ^ 2 * (D * y)
      = x * (x * (D * y)) := by ring
    _ = x * ((radical x * excess x) * (radical (D * y) * excess (D * y))) := by
        rw [hx_eq, hDy_eq]
    _ = x * (radical x * radical (D * y)) * excess x * excess (D * y) := by ring

/-- Sharp Pell obstruction: for `x ≥ 2`, `D * (x^2)^2 ≤ 2 * (rad * excess(x) * excess(D*y))^2`. -/
theorem pell_squared_obstruction {D x y : ℕ} (hD : 0 < D) (hx : 2 ≤ x) (hy : 0 < y)
    (h : x ^ 2 = 1 + D * y ^ 2) :
    D * (x ^ 2) ^ 2 ≤
      2 * (radical (1 * (D * y ^ 2) * x ^ 2) * excess x * excess (D * y)) ^ 2 := by
  have hx_pos : 0 < x := by omega
  have hid := pell_exact_excess_identity hD hx_pos hy h
  have hprod : radical (1 * (D * y ^ 2) * x ^ 2) * excess x * excess (D * y) = x * (D * y) := by
    have hmul : x * (radical (1 * (D * y ^ 2) * x ^ 2) * excess x * excess (D * y)) =
        x * (x * (D * y)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hx_pos hmul
  rw [hprod]
  have hx2_le : x ^ 2 ≤ 2 * (D * y ^ 2) := by nlinarith
  have hmul_le : D * x ^ 2 * x ^ 2 ≤ D * x ^ 2 * (2 * (D * y ^ 2)) :=
    Nat.mul_le_mul_left (D * x ^ 2) hx2_le
  nlinarith

/-! ### Part IV: Cyclotomic Power Family Exact Excess Obstruction -/

theorem cyclotomic_coprime {x n : ℕ} (hx : 2 ≤ x) (hn : 1 ≤ n) :
    x.Coprime (x ^ n - 1) := by
  have hxn_ge : 1 ≤ x ^ n := Nat.one_le_pow n x (by omega)
  by_contra hnc
  obtain ⟨p, hp, hpx, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpxn : p ∣ x ^ n := hpx.trans (dvd_pow_self x (by omega))
  rcases hpxn with ⟨k₁, hk₁⟩
  rcases hpb with ⟨k₂, hk₂⟩
  have hp1 : p ∣ 1 := ⟨k₁ - k₂, by rw [Nat.mul_sub_left_distrib, ← hk₁, ← hk₂]; omega⟩
  exact hp.ne_one (Nat.dvd_one.mp hp1)

theorem cyclotomic_radical_eq {x n : ℕ} (hx : 2 ≤ x) (hn : 1 ≤ n) :
    radical (1 * (x ^ n - 1) * x ^ n) = radical x * radical (x ^ n - 1) := by
  have hxn_ge2 : 2 ≤ x ^ n := by
    calc 2 ≤ x := hx
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ n := Nat.pow_le_pow_right (by omega) hn
  have hb_ne : x ^ n - 1 ≠ 0 := by omega
  have hxn_ne : x ^ n ≠ 0 := by omega
  have hcop : (x ^ n - 1).Coprime (x ^ n) :=
    ((cyclotomic_coprime hx hn).pow_left n).symm
  rw [one_mul, radical_mul_of_coprime hb_ne hxn_ne hcop,
    radical_pow (by omega : n ≠ 0), mul_comm]

/-- Exact integer excess identity for a cyclotomic triple `(1, x^n - 1, x^n)`. -/
theorem cyclotomic_exact_excess_identity {x n : ℕ} (hx : 2 ≤ x) (hn : 1 ≤ n) :
    (x ^ n - 1) * radical x =
      radical (1 * (x ^ n - 1) * x ^ n) * excess (x ^ n - 1) := by
  rw [cyclotomic_radical_eq hx hn]
  have hb_eq := radical_mul_excess (x ^ n - 1)
  calc (x ^ n - 1) * radical x
      = (radical (x ^ n - 1) * excess (x ^ n - 1)) * radical x := by rw [hb_eq]
    _ = radical x * radical (x ^ n - 1) * excess (x ^ n - 1) := by ring

/-- Exact cyclotomic ABC obstruction: `x^n * rad(x) ≤ 2 * rad(1*(x^n-1)*x^n) * excess(x^n - 1)`. -/
theorem cyclotomic_abc_obstruction {x n : ℕ} (hx : 2 ≤ x) (hn : 1 ≤ n) :
    x ^ n * radical x ≤
      2 * radical (1 * (x ^ n - 1) * x ^ n) * excess (x ^ n - 1) := by
  have hxn_ge2 : 2 ≤ x ^ n := by
    calc 2 ≤ x := hx
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ n := Nat.pow_le_pow_right (by omega) hn
  have hle : x ^ n ≤ 2 * (x ^ n - 1) := by omega
  have hid := cyclotomic_exact_excess_identity hx hn
  calc x ^ n * radical x
      ≤ (2 * (x ^ n - 1)) * radical x := Nat.mul_le_mul_right (radical x) hle
    _ = 2 * ((x ^ n - 1) * radical x) := by ring
    _ = 2 * (radical (1 * (x ^ n - 1) * x ^ n) * excess (x ^ n - 1)) := by rw [hid]
    _ = 2 * radical (1 * (x ^ n - 1) * x ^ n) * excess (x ^ n - 1) := by ring

end ABC.NonOrbitObstructions

#print axioms ABC.NonOrbitObstructions.fixed_lattice_cofactor_identity
#print axioms ABC.NonOrbitObstructions.minkowski_generic_cofactor_ge_c
#print axioms ABC.NonOrbitObstructions.fixed_lattice_radical_inequality
#print axioms ABC.NonOrbitObstructions.minkowski_generic_abc_obstruction
#print axioms ABC.NonOrbitObstructions.rankin_smooth_bound
#print axioms ABC.NonOrbitObstructions.rankin_euler_uniform_obstruction
#print axioms ABC.NonOrbitObstructions.pigeonhole_abc_barrier
#print axioms ABC.NonOrbitObstructions.pell_exact_excess_identity
#print axioms ABC.NonOrbitObstructions.pell_squared_obstruction
#print axioms ABC.NonOrbitObstructions.cyclotomic_exact_excess_identity
#print axioms ABC.NonOrbitObstructions.cyclotomic_abc_obstruction
