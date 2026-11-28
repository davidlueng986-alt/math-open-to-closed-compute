import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Powerful-Excess Lattice Equivalence of the ABC Conjecture and Arithmetic-Derivative Bounds

This file formalizes the wildcard proof architecture of ABC Explorer 5:
1. Exact two-sided bounds on the second successive minimum of the powerful-excess lattice
   `Λ(a, b, c) = {(x, y) ∈ ℤ² | exc(a) ∣ x ∧ exc(b) ∣ y ∧ exc(c) ∣ (x + y)}`:
     `c / (2 * rad(a*b*c)) ≤ λ₂(a, b, c) ≤ c / (2 * rad(a*b*c)) + 1/2`.
2. Exact logical equivalence (`↔`) between the entire Oesterlé–Masser ABC Conjecture and
   the sub-polynomial lattice-skewness bound `λ₂(a, b, c) ≤ K_ε · rad(a*b*c)^ε`.
3. Uniqueness of `(a, b)` (up to sign) as the shortest nonzero vector of `Λ(a, b, c)` whenever
   `2 * rad(a*b*c) < c`.
4. Exact No-Go theorem: every additive Leibniz map `D : ℤ → ℤ` is identically zero.
5. Lagarias arithmetic derivative: unconditional power-divisibility `exc(n) ∣ n'`,
   sharp `Ω`-bound `2 * n' ≤ n * Ω(n)` with `2 ^ Ω(n) ≤ n`, unconditional logarithmic ABC
   bound `2 * c ≤ max (Ω a) (Ω b) * rad(a*b*c)` for zero-defect triples `exc(c) ∣ (a' + b')`,
   and exact tightness at `(1, 8, 9)`.
-/

namespace ABC.WildcardLattice

/-- The radical `rad(n)` is the product of the distinct prime factors of `n`. -/
def rad (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- The powerful excess `exc(n) = n / rad(n)`. -/
def exc (n : ℕ) : ℕ :=
  n / rad n

/-- The powerful-excess lattice `Λ(a, b, c) ⊆ ℤ²`. -/
def InExcessLattice (a b c : ℕ) (x y : ℤ) : Prop :=
  (exc a : ℤ) ∣ x ∧ (exc b : ℤ) ∣ y ∧ (exc c : ℤ) ∣ (x + y)

/-- The Lagarias arithmetic derivative `n' = ∑_{p^e ∥ n} (n / p) * e`. -/
def arithDeriv (n : ℕ) : ℕ :=
  n.factorization.sum fun p e => (n / p) * e

/-- The prime-factor multiplicity count `Ω(n) = ∑_{p^e ∥ n} e`. -/
def bigOmega (n : ℕ) : ℕ :=
  n.factorization.sum fun _ e => e

/-! ### Basic properties of `rad` and `exc` -/

lemma coprime_add_left_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime a (a + b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd a (a + b) ∣ a := Nat.gcd_dvd_left a (a + b)
  have h2 : Nat.gcd a (a + b) ∣ a + b := Nat.gcd_dvd_right a (a + b)
  have h3 : Nat.gcd a (a + b) ∣ b := (Nat.dvd_add_right h1).mp h2
  exact h.gcd_eq_one ▸ Nat.dvd_gcd h1 h3

lemma coprime_add_right_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime b (a + b) := by
  rw [add_comm]
  exact coprime_add_left_of_coprime h.symm

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd (hn : n ≠ 0) : rad n ∣ n := by
  unfold rad
  exact Nat.prod_primeFactors_dvd n

lemma rad_mul_exc (hn : n ≠ 0) : rad n * exc n = n :=
  Nat.mul_div_cancel' (rad_dvd hn)

lemma exc_dvd (hn : n ≠ 0) : exc n ∣ n :=
  ⟨rad n, by rw [mul_comm, rad_mul_exc hn]⟩

lemma exc_pos (hn : 0 < n) : 0 < exc n := by
  have hne : n ≠ 0 := hn.ne'
  have hmul : rad n * exc n = n := rad_mul_exc hne
  by_contra h
  push_neg at h
  have h0 : exc n = 0 := Nat.le_zero.mp h
  rw [h0, mul_zero] at hmul
  exact hne hmul.symm

lemma rad_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.prod_union hcop.disjoint_primeFactors

lemma rad_triple_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a + b = c)
    (hcop : Nat.Coprime a b) :
    rad (a * b * c) = rad a * rad b * rad c := by
  have hcpos : 0 < c := by omega
  have hcop_ac : Nat.Coprime a c := hc ▸ coprime_add_left_of_coprime hcop
  have hcop_bc : Nat.Coprime b c := hc ▸ coprime_add_right_of_coprime hcop
  have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
  rw [rad_mul_of_coprime (Nat.mul_ne_zero ha.ne' hb.ne') hcpos.ne' hcop_abc,
      rad_mul_of_coprime ha.ne' hb.ne' hcop]

lemma self_mem_excessLattice {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) :
    InExcessLattice a b c (a : ℤ) (b : ℤ) := by
  have hcpos : 0 < c := by omega
  refine ⟨Int.ofNat_dvd.mpr (exc_dvd ha.ne'), Int.ofNat_dvd.mpr (exc_dvd hb.ne'), ?_⟩
  have hsum : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hc
  rw [hsum]
  exact Int.ofNat_dvd.mpr (exc_dvd hcpos.ne')

/-! ### Part 1: Exact Two-Sided Lattice-Skewness Theorem -/

/-- Every vector `(x, y)` in the powerful-excess lattice has Wronskian `a*y - b*x`
divisible by `exc(a) * exc(b) * exc(c)`. -/
theorem wronskian_dvd_of_mem_excessLattice {a b c : ℕ} {x y : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hmem : InExcessLattice a b c x y) :
    ((exc a * exc b * exc c : ℕ) : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
  have hcpos : 0 < c := by omega
  rcases hmem with ⟨hx, hy, hxy⟩
  have hda : (exc a : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    have ha' : (exc a : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (exc_dvd ha.ne')
    exact dvd_sub (dvd_mul_of_dvd_left ha' y) (dvd_mul_of_dvd_right hx (b : ℤ))
  have hdb : (exc b : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    have hb' : (exc b : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr (exc_dvd hb.ne')
    exact dvd_sub (dvd_mul_of_dvd_right hy (a : ℤ)) (dvd_mul_of_dvd_left hb' x)
  have hdc : (exc c : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    have hc' : (exc c : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr (exc_dvd hcpos.ne')
    have hrew : (a : ℤ) * y - (b : ℤ) * x = (a : ℤ) * (x + y) - (c : ℤ) * x := by
      have hcz : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hc.symm
      rw [hcz]; ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hxy (a : ℤ)) (dvd_mul_of_dvd_left hc' x)
  have hcop_ab : Nat.Coprime (exc a) (exc b) :=
    hcop.coprime_dvd_left (exc_dvd ha.ne') |>.coprime_dvd_right (exc_dvd hb.ne')
  have hcop_ac : Nat.Coprime a c := hc ▸ coprime_add_left_of_coprime hcop
  have hcop_bc : Nat.Coprime b c := hc ▸ coprime_add_right_of_coprime hcop
  have hcop_ab_c : Nat.Coprime (exc a * exc b) (exc c) := by
    have h1 : Nat.Coprime (exc a) (exc c) :=
      hcop_ac.coprime_dvd_left (exc_dvd ha.ne') |>.coprime_dvd_right (exc_dvd hcpos.ne')
    have h2 : Nat.Coprime (exc b) (exc c) :=
      hcop_bc.coprime_dvd_left (exc_dvd hb.ne') |>.coprime_dvd_right (exc_dvd hcpos.ne')
    exact h1.mul_left h2
  have hdab : ((exc a * exc b : ℕ) : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop_ab) hda hdb
  push_cast
  exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop_ab_c) hdab hdc

/-- Exact lower bound: every non-collinear vector `(x, y) ∈ Λ(a, b, c)` satisfies
`c / (2 * rad(a*b*c)) ≤ max (|x|/a) (|y|/b)`. -/
theorem excessLattice_lower_bound {a b c : ℕ} {x y : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hmem : InExcessLattice a b c x y) (hne : (a : ℤ) * y ≠ (b : ℤ) * x) :
    (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) ≤ max (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ)) := by
  have hcpos : 0 < c := by omega
  have hdvd := wronskian_dvd_of_mem_excessLattice ha hb hc hcop hmem
  have hsub_ne : (a : ℤ) * y - (b : ℤ) * x ≠ 0 := sub_ne_zero.mpr hne
  have hle_int : ((exc a * exc b * exc c : ℕ) : ℤ) ≤ |(a : ℤ) * y - (b : ℤ) * x| :=
    Int.le_of_dvd (abs_pos.mpr hsub_ne) (dvd_abs.mpr hdvd)
  have hle_real : ((exc a * exc b * exc c : ℕ) : ℝ) ≤ |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| := by
    exact_mod_cast hle_int
  have hrad_eq : rad (a * b * c) = rad a * rad b * rad c := rad_triple_eq ha hb hc hcop
  have hprod : (rad (a * b * c) : ℝ) * ((exc a * exc b * exc c : ℕ) : ℝ) =
      (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    rw [hrad_eq]
    have hnat : rad a * rad b * rad c * (exc a * exc b * exc c) = a * b * c := by
      calc rad a * rad b * rad c * (exc a * exc b * exc c)
          = (rad a * exc a) * (rad b * exc b) * (rad c * exc c) := by ring
        _ = a * b * c := by rw [rad_mul_exc ha.ne', rad_mul_exc hb.ne', rad_mul_exc hcpos.ne']
    exact_mod_cast hnat
  set M := max (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ))
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hrR : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
  have hxM : |(x : ℝ)| ≤ (a : ℝ) * M := by
    have := le_max_left (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ))
    exact (div_le_iff₀ haR).mp this |>.trans (by rw [mul_comm])
  have hyM : |(y : ℝ)| ≤ (b : ℝ) * M := by
    have := le_max_right (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ))
    exact (div_le_iff₀ hbR).mp this |>.trans (by rw [mul_comm])
  have htri : |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| ≤ 2 * ((a : ℝ) * (b : ℝ)) * M := by
    calc |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)|
        ≤ |(a : ℝ) * (y : ℝ)| + |(b : ℝ) * (x : ℝ)| := abs_sub _ _
      _ = (a : ℝ) * |(y : ℝ)| + (b : ℝ) * |(x : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos haR, abs_of_pos hbR]
      _ ≤ (a : ℝ) * ((b : ℝ) * M) + (b : ℝ) * ((a : ℝ) * M) := by
          gcongr
      _ = 2 * ((a : ℝ) * (b : ℝ)) * M := by ring
  have hcomb : ((exc a * exc b * exc c : ℕ) : ℝ) ≤ 2 * ((a : ℝ) * (b : ℝ)) * M :=
    hle_real.trans htri
  rw [div_le_iff₀ (by positivity)]
  have hmul : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤
      (a : ℝ) * (b : ℝ) * (M * (2 * (rad (a * b * c) : ℝ))) := by
    calc (a : ℝ) * (b : ℝ) * (c : ℝ)
        = (rad (a * b * c) : ℝ) * ((exc a * exc b * exc c : ℕ) : ℝ) := hprod.symm
      _ ≤ (rad (a * b * c) : ℝ) * (2 * ((a : ℝ) * (b : ℝ)) * M) := by
          exact mul_le_mul_of_nonneg_left hcomb hrR.le
      _ = (a : ℝ) * (b : ℝ) * (M * (2 * (rad (a * b * c) : ℝ))) := by ring
  exact le_of_mul_le_mul_left hmul (mul_pos haR hbR)

/-- Factor-of-2 sharper lower bound for non-negative lattice vectors (`x ≥ 0, y ≥ 0`). -/
theorem excessLattice_lower_bound_nonneg {a b c : ℕ} {x y : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hmem : InExcessLattice a b c x y) (hne : (a : ℤ) * y ≠ (b : ℤ) * x)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (c : ℝ) / (rad (a * b * c) : ℝ) ≤ max ((x : ℝ) / (a : ℝ)) ((y : ℝ) / (b : ℝ)) := by
  have hcpos : 0 < c := by omega
  have hdvd := wronskian_dvd_of_mem_excessLattice ha hb hc hcop hmem
  have hsub_ne : (a : ℤ) * y - (b : ℤ) * x ≠ 0 := sub_ne_zero.mpr hne
  have hle_int : ((exc a * exc b * exc c : ℕ) : ℤ) ≤ |(a : ℤ) * y - (b : ℤ) * x| :=
    Int.le_of_dvd (abs_pos.mpr hsub_ne) (dvd_abs.mpr hdvd)
  have hle_real : ((exc a * exc b * exc c : ℕ) : ℝ) ≤ |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| := by
    exact_mod_cast hle_int
  have hrad_eq : rad (a * b * c) = rad a * rad b * rad c := rad_triple_eq ha hb hc hcop
  have hprod : (rad (a * b * c) : ℝ) * ((exc a * exc b * exc c : ℕ) : ℝ) =
      (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    rw [hrad_eq]
    have hnat : rad a * rad b * rad c * (exc a * exc b * exc c) = a * b * c := by
      calc rad a * rad b * rad c * (exc a * exc b * exc c)
          = (rad a * exc a) * (rad b * exc b) * (rad c * exc c) := by ring
        _ = a * b * c := by rw [rad_mul_exc ha.ne', rad_mul_exc hb.ne', rad_mul_exc hcpos.ne']
    exact_mod_cast hnat
  set M := max ((x : ℝ) / (a : ℝ)) ((y : ℝ) / (b : ℝ))
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hrR : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
  have hxR : (0 : ℝ) ≤ x := Int.cast_nonneg.mpr hx0
  have hyR : (0 : ℝ) ≤ y := Int.cast_nonneg.mpr hy0
  have hxM : (x : ℝ) ≤ (a : ℝ) * M := by
    have := le_max_left ((x : ℝ) / (a : ℝ)) ((y : ℝ) / (b : ℝ))
    exact (div_le_iff₀ haR).mp this |>.trans (by rw [mul_comm])
  have hyM : (y : ℝ) ≤ (b : ℝ) * M := by
    have := le_max_right ((x : ℝ) / (a : ℝ)) ((y : ℝ) / (b : ℝ))
    exact (div_le_iff₀ hbR).mp this |>.trans (by rw [mul_comm])
  have htri : |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| ≤ (a : ℝ) * (b : ℝ) * M := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg haR.le hyR]
    · nlinarith [mul_nonneg hbR.le hxR]
  have hcomb : ((exc a * exc b * exc c : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) * M :=
    hle_real.trans htri
  rw [div_le_iff₀ hrR]
  have hmul : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (a : ℝ) * (b : ℝ) * (M * (rad (a * b * c) : ℝ)) := by
    calc (a : ℝ) * (b : ℝ) * (c : ℝ)
        = (rad (a * b * c) : ℝ) * ((exc a * exc b * exc c : ℕ) : ℝ) := hprod.symm
      _ ≤ (rad (a * b * c) : ℝ) * ((a : ℝ) * (b : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hcomb hrR.le
      _ = (a : ℝ) * (b : ℝ) * (M * (rad (a * b * c) : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul (mul_pos haR hbR)

/-- Exact upper bound via Bézout's identity: every coprime triple `a + b = c` admits a
non-collinear vector `(x, y) ∈ Λ(a, b, c)` with
`max (|x|/a) (|y|/b) ≤ c / (2 * rad(a*b*c)) + 1/2`. -/
theorem excessLattice_upper_bound_exists {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b) :
    ∃ x y : ℤ, InExcessLattice a b c x y ∧ (a : ℤ) * y ≠ (b : ℤ) * x ∧
      max (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ)) ≤
        (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) + 1 / 2 := by
  have hcpos : 0 < c := by omega
  have hcop_rad : Nat.Coprime (rad a) (rad b) :=
    hcop.coprime_dvd_left (rad_dvd ha.ne') |>.coprime_dvd_right (rad_dvd hb.ne')
  have hbez : (rad a : ℤ) * Nat.gcdA (rad a) (rad b) + (rad b : ℤ) * Nat.gcdB (rad a) (rad b) = 1 := by
    have h := Nat.gcd_eq_gcd_ab (rad a) (rad b)
    rw [hcop_rad.gcd_eq_one] at h
    exact h.symm
  set t : ℤ := (exc c : ℤ) * Nat.gcdA (rad a) (rad b)
  set s : ℤ := -(exc c : ℤ) * Nat.gcdB (rad a) (rad b)
  have hst : (rad a : ℤ) * t - (rad b : ℤ) * s = (exc c : ℤ) := by
    calc (rad a : ℤ) * t - (rad b : ℤ) * s
        = (exc c : ℤ) * ((rad a : ℤ) * Nat.gcdA (rad a) (rad b) +
            (rad b : ℤ) * Nat.gcdB (rad a) (rad b)) := by ring
      _ = (exc c : ℤ) * 1 := by rw [hbez]
      _ = (exc c : ℤ) := mul_one _
  set x0 : ℤ := (exc a : ℤ) * s
  set y0 : ℤ := (exc b : ℤ) * t
  have hdet0 : (a : ℤ) * y0 - (b : ℤ) * x0 = ((exc a * exc b * exc c : ℕ) : ℤ) := by
    have ha_eq : (a : ℤ) = (rad a : ℤ) * (exc a : ℤ) := by exact_mod_cast (rad_mul_exc ha.ne').symm
    have hb_eq : (b : ℤ) = (rad b : ℤ) * (exc b : ℤ) := by exact_mod_cast (rad_mul_exc hb.ne').symm
    push_cast
    calc (a : ℤ) * y0 - (b : ℤ) * x0
        = (exc a : ℤ) * (exc b : ℤ) * ((rad a : ℤ) * t - (rad b : ℤ) * s) := by
            rw [ha_eq, hb_eq]; ring
      _ = (exc a : ℤ) * (exc b : ℤ) * (exc c : ℤ) := by rw [hst]
  have hmem0 : InExcessLattice a b c x0 y0 := by
    refine ⟨⟨s, rfl⟩, ⟨t, rfl⟩, ?_⟩
    have ha_sum : (a : ℤ) * (x0 + y0) =
        (exc c : ℤ) * ((exc a : ℤ) * (exc b : ℤ) + (rad c : ℤ) * x0) := by
      have hc_eq : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hc.symm
      have hcr : (rad c : ℤ) * (exc c : ℤ) = (c : ℤ) := by exact_mod_cast rad_mul_exc hcpos.ne'
      have hdet' : (a : ℤ) * y0 - (b : ℤ) * x0 = (exc a : ℤ) * (exc b : ℤ) * (exc c : ℤ) := by
        simpa [Nat.cast_mul] using hdet0
      calc (a : ℤ) * (x0 + y0)
          = ((a : ℤ) * y0 - (b : ℤ) * x0) + ((a : ℤ) + (b : ℤ)) * x0 := by ring
        _ = (exc a : ℤ) * (exc b : ℤ) * (exc c : ℤ) + (c : ℤ) * x0 := by rw [hdet', ← hc_eq]
        _ = (exc a : ℤ) * (exc b : ℤ) * (exc c : ℤ) + (rad c : ℤ) * (exc c : ℤ) * x0 := by
            rw [hcr]
        _ = (exc c : ℤ) * ((exc a : ℤ) * (exc b : ℤ) + (rad c : ℤ) * x0) := by ring
    have hcop_ac : Nat.Coprime a c := hc ▸ coprime_add_left_of_coprime hcop
    have hcop_a_ec : Nat.Coprime (exc c) a :=
      (hcop_ac.coprime_dvd_right (exc_dvd hcpos.ne')).symm
    exact (Nat.isCoprime_iff_coprime.mpr hcop_a_ec).dvd_of_dvd_mul_left ⟨_, ha_sum⟩
  set α : ℝ := (x0 : ℝ) / (a : ℝ)
  set β : ℝ := (y0 : ℝ) / (b : ℝ)
  set k : ℤ := -⌊(α + β) / 2 + 1 / 2⌋
  refine ⟨x0 + k * (a : ℤ), y0 + k * (b : ℤ), ?_, ?_, ?_⟩
  · have hself := self_mem_excessLattice ha hb hc
    refine ⟨dvd_add hmem0.1 (dvd_mul_of_dvd_right hself.1 k),
            dvd_add hmem0.2.1 (dvd_mul_of_dvd_right hself.2.1 k), ?_⟩
    have hrew : x0 + k * (a : ℤ) + (y0 + k * (b : ℤ)) = (x0 + y0) + k * ((a : ℤ) + (b : ℤ)) := by
      ring
    rw [hrew]
    exact dvd_add hmem0.2.2 (dvd_mul_of_dvd_right hself.2.2 k)
  · have hdet_k : (a : ℤ) * (y0 + k * (b : ℤ)) - (b : ℤ) * (x0 + k * (a : ℤ)) =
        ((exc a * exc b * exc c : ℕ) : ℤ) := by
      calc (a : ℤ) * (y0 + k * (b : ℤ)) - (b : ℤ) * (x0 + k * (a : ℤ))
          = (a : ℤ) * y0 - (b : ℤ) * x0 := by ring
        _ = ((exc a * exc b * exc c : ℕ) : ℤ) := hdet0
    have hpos : 0 < exc a * exc b * exc c :=
      Nat.mul_pos (Nat.mul_pos (exc_pos ha) (exc_pos hb)) (exc_pos hcpos)
    intro heq
    have h0 : (a : ℤ) * (y0 + k * (b : ℤ)) - (b : ℤ) * (x0 + k * (a : ℤ)) = 0 :=
      sub_eq_zero.mpr heq
    rw [hdet_k] at h0
    exact (Nat.cast_pos.mpr hpos).ne' h0
  · have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hrR : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
    have hrad_eq : rad (a * b * c) = rad a * rad b * rad c := rad_triple_eq ha hb hc hcop
    have hdiff : β - α = (c : ℝ) / (rad (a * b * c) : ℝ) := by
      have hdetR : (a : ℝ) * (y0 : ℝ) - (b : ℝ) * (x0 : ℝ) = ((exc a * exc b * exc c : ℕ) : ℝ) := by
        exact_mod_cast hdet0
      have hprod : (rad (a * b * c) : ℝ) * ((exc a * exc b * exc c : ℕ) : ℝ) =
          (a : ℝ) * (b : ℝ) * (c : ℝ) := by
        rw [hrad_eq]
        have hnat : rad a * rad b * rad c * (exc a * exc b * exc c) = a * b * c := by
          calc rad a * rad b * rad c * (exc a * exc b * exc c)
              = (rad a * exc a) * (rad b * exc b) * (rad c * exc c) := by ring
            _ = a * b * c := by rw [rad_mul_exc ha.ne', rad_mul_exc hb.ne', rad_mul_exc hcpos.ne']
        exact_mod_cast hnat
      have hba : β - α = ((a : ℝ) * (y0 : ℝ) - (b : ℝ) * (x0 : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
        dsimp [α, β]; field_simp
      rw [hba, hdetR, div_eq_div_iff (mul_pos haR hbR).ne' hrR.ne']
      linarith
    have hfloor_le : (⌊(α + β) / 2 + 1 / 2⌋ : ℝ) ≤ (α + β) / 2 + 1 / 2 := Int.floor_le _
    have hlt_floor : (α + β) / 2 + 1 / 2 - 1 < (⌊(α + β) / 2 + 1 / 2⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hmid : |(α + β) / 2 + (k : ℝ)| ≤ 1 / 2 := by
      have hkR : (k : ℝ) = -(⌊(α + β) / 2 + 1 / 2⌋ : ℝ) := by
        dsimp [k]; push_cast; rfl
      rw [hkR, abs_le]
      constructor <;> linarith
    have hx_eq : |((x0 + k * (a : ℤ) : ℤ) : ℝ)| / (a : ℝ) = |α + (k : ℝ)| := by
      push_cast
      rw [← abs_of_pos haR, ← abs_div]
      congr 1
      dsimp [α]; field_simp
    have hy_eq : |((y0 + k * (b : ℤ) : ℤ) : ℝ)| / (b : ℝ) = |β + (k : ℝ)| := by
      push_cast
      rw [← abs_of_pos hbR, ← abs_div]
      congr 1
      dsimp [β]; field_simp
    rw [hx_eq, hy_eq, max_le_iff]
    have hhalf_diff : (β - α) / 2 = (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) := by
      rw [hdiff]; ring
    have hdiff_nonneg : 0 ≤ (β - α) / 2 := by
      rw [hhalf_diff]; positivity
    constructor
    · have h1 : α + (k : ℝ) = ((α + β) / 2 + (k : ℝ)) - (β - α) / 2 := by ring
      rw [h1]
      calc |((α + β) / 2 + (k : ℝ)) - (β - α) / 2|
          ≤ |(α + β) / 2 + (k : ℝ)| + |(β - α) / 2| := abs_sub _ _
        _ = |(α + β) / 2 + (k : ℝ)| + (β - α) / 2 := by rw [abs_of_nonneg hdiff_nonneg]
        _ ≤ 1 / 2 + (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) := by linarith [hhalf_diff]
        _ = (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) + 1 / 2 := by ring
    · have h2 : β + (k : ℝ) = ((α + β) / 2 + (k : ℝ)) + (β - α) / 2 := by ring
      rw [h2]
      calc |((α + β) / 2 + (k : ℝ)) + (β - α) / 2|
          ≤ |(α + β) / 2 + (k : ℝ)| + |(β - α) / 2| := abs_add_le _ _
        _ = |(α + β) / 2 + (k : ℝ)| + (β - α) / 2 := by rw [abs_of_nonneg hdiff_nonneg]
        _ ≤ 1 / 2 + (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) := by linarith [hhalf_diff]
        _ = (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) + 1 / 2 := by ring

/-- Whenever `2 * rad(a*b*c) < c`, any vector in `Λ(a, b, c)` of norm `≤ 1` is collinear
with `(a, b)`. -/
theorem unique_shortest_vector_of_quality_gt_two {a b c : ℕ} {x y : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hbig : 2 * rad (a * b * c) < c)
    (hmem : InExcessLattice a b c x y)
    (hnorm : max (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ)) ≤ 1) :
    (a : ℤ) * y = (b : ℤ) * x := by
  by_contra hne
  have hlb := excessLattice_lower_bound ha hb hc hcop hmem hne
  have hgt : (1 : ℝ) < (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) := by
    have hrR : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
    rw [one_lt_div (by positivity)]
    exact_mod_cast hbig
  linarith

/-! ### Part 2: Exact Equivalence to the Entire ABC Conjecture -/

/-- The Oesterlé–Masser ABC Conjecture over `ℕ`. -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- The Lattice-Skewness Conjecture for the powerful-excess lattice `Λ(a, b, c)`. -/
def LatticeSkewnessConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      ∃ x y : ℤ, InExcessLattice a b c x y ∧ (a : ℤ) * y ≠ (b : ℤ) * x ∧
        max (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ)) ≤ K * (rad (a * b * c) : ℝ) ^ ε

/-- The entire ABC Conjecture is logically equivalent to the Lattice-Skewness Conjecture. -/
theorem abc_iff_lattice_skewness : ABCConjecture ↔ LatticeSkewnessConjecture := by
  constructor
  · intro habc ε hε
    rcases habc ε hε with ⟨C, hCpos, hC⟩
    refine ⟨C / 2 + 1 / 2, by positivity, ?_⟩
    intro a b c ha hb hc hcop
    rcases excessLattice_upper_bound_exists ha hb hc hcop with ⟨x, y, hmem, hne, hub⟩
    refine ⟨x, y, hmem, hne, ?_⟩
    have hc_le := hC a b c ha hb hc hcop
    have hr_pos : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
    have hr_ge1 : (1 : ℝ) ≤ rad (a * b * c) := by exact_mod_cast rad_pos (a * b * c)
    have hpow_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ ε :=
      Real.one_le_rpow hr_ge1 hε.le
    have hpow_split : (rad (a * b * c) : ℝ) ^ (1 + ε) =
        (rad (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) ^ ε := by
      rw [Real.rpow_add hr_pos, Real.rpow_one]
    have hdiv : (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) ≤
        (C / 2) * (rad (a * b * c) : ℝ) ^ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [hpow_split] at hc_le
      linarith
    calc max (|(x : ℝ)| / (a : ℝ)) (|(y : ℝ)| / (b : ℝ))
        ≤ (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) + 1 / 2 := hub
      _ ≤ (C / 2) * (rad (a * b * c) : ℝ) ^ ε + (1 / 2) * (rad (a * b * c) : ℝ) ^ ε := by
          linarith
      _ = (C / 2 + 1 / 2) * (rad (a * b * c) : ℝ) ^ ε := by ring
  · intro hlat ε hε
    rcases hlat ε hε with ⟨K, hKpos, hK⟩
    refine ⟨2 * K, by positivity, ?_⟩
    intro a b c ha hb hc hcop
    rcases hK a b c ha hb hc hcop with ⟨x, y, hmem, hne, hnorm⟩
    have hlb := excessLattice_lower_bound ha hb hc hcop hmem hne
    have hr_pos : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
    have hcomb : (c : ℝ) / (2 * (rad (a * b * c) : ℝ)) ≤ K * (rad (a * b * c) : ℝ) ^ ε :=
      hlb.trans hnorm
    have hmul : (c : ℝ) ≤ (K * (rad (a * b * c) : ℝ) ^ ε) * (2 * (rad (a * b * c) : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hcomb
    have hpow_split : (rad (a * b * c) : ℝ) ^ (1 + ε) =
        (rad (a * b * c) : ℝ) * (rad (a * b * c) : ℝ) ^ ε := by
      rw [Real.rpow_add hr_pos, Real.rpow_one]
    rw [hpow_split]
    linarith

/-! ### Part 3: No-Go Theorem for Additive Leibniz Derivations on `ℤ` -/

/-- No nonzero additive Leibniz derivation exists on `ℤ`. -/
theorem additive_leibniz_int_eq_zero (D : ℤ → ℤ)
    (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) :
    ∀ n : ℤ, D n = 0 := by
  have h0 : D 0 = 0 := by
    have := hadd 0 0
    linarith
  have h1 : D 1 = 0 := by
    have := hmul 1 1
    linarith
  have hnat : ∀ k : ℕ, D (k : ℤ) = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      push_cast
      rw [hadd, ih, h1, add_zero]
  intro n
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hneg : D (Int.negSucc k) + D ((k + 1 : ℕ) : ℤ) = 0 := by
      rw [← hadd]
      have hz : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
      rw [hz, h0]
    have hpos := hnat (k + 1)
    linarith

/-! ### Part 4: Lagarias Arithmetic Derivative & Unconditional Zero-Defect ABC Sub-Theorem -/

lemma exc_dvd_div_prime {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    exc n ∣ n / p := by
  have hpdvd : p ∣ rad n := Finset.dvd_prod_of_mem id hp
  rcases hpdvd with ⟨m, hm⟩
  have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨m, ?_⟩
  have hmul : p * (n / p) = p * (exc n * m) := by
    calc p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      _ = rad n * exc n := (rad_mul_exc hn).symm
      _ = (p * m) * exc n := by rw [hm]
      _ = p * (exc n * m) := by ring
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul

/-- Power-divisibility holds unconditionally for the Lagarias arithmetic derivative:
`exc(n) ∣ n'` for all `n > 0`. -/
theorem exc_dvd_arithDeriv {n : ℕ} (hn : 0 < n) : exc n ∣ arithDeriv n := by
  unfold arithDeriv
  rw [Finsupp.sum]
  apply Finset.dvd_sum
  intro p hp
  have hp' : p ∈ n.primeFactors := by
    rwa [Nat.support_factorization] at hp
  exact dvd_mul_of_dvd_left (exc_dvd_div_prime hn.ne' hp') _

/-- Sharp `Ω`-bound for the Lagarias arithmetic derivative: `2 * n' ≤ n * Ω(n)`. -/
theorem two_mul_arithDeriv_le {n : ℕ} (hn : 0 < n) : 2 * arithDeriv n ≤ n * bigOmega n := by
  unfold arithDeriv bigOmega
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp_prime : Nat.Prime p := by
    have : p ∈ n.primeFactors := by rwa [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors this
  have h2le : 2 ≤ p := hp_prime.two_le
  have hdiv : 2 * (n / p) ≤ n := by
    calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ h2le
      _ ≤ n := Nat.mul_div_le n p
  calc 2 * ((n / p) * n.factorization p)
      = (2 * (n / p)) * n.factorization p := by ring
    _ ≤ n * n.factorization p := Nat.mul_le_mul_right _ hdiv

/-- Exponential lower bound `2 ^ Ω(n) ≤ n` for all `n > 0`. -/
theorem two_pow_bigOmega_le {n : ℕ} (hn : 0 < n) : 2 ^ bigOmega n ≤ n := by
  unfold bigOmega
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  calc ∏ p ∈ n.factorization.support, 2 ^ n.factorization p
      ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hp_prime : Nat.Prime p := by
          have : p ∈ n.primeFactors := by rwa [Nat.support_factorization] at hp
          exact Nat.prime_of_mem_primeFactors this
        exact Nat.pow_le_pow_left hp_prime.two_le _
    _ = n := by
        simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self hn.ne'

/-- Unconditional logarithmic ABC bound for zero-defect triples:
whenever `exc(c) ∣ (a' + b')` and `a * b' ≠ b * a'`, we have
`2 * c ≤ max (Ω a) (Ω b) * rad(a*b*c)`. -/
theorem zero_defect_abc_bound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hdef : exc c ∣ (arithDeriv a + arithDeriv b))
    (hne : a * arithDeriv b ≠ b * arithDeriv a) :
    2 * c ≤ max (bigOmega a) (bigOmega b) * rad (a * b * c) := by
  have hmem : InExcessLattice a b c (arithDeriv a : ℤ) (arithDeriv b : ℤ) := by
    refine ⟨Int.ofNat_dvd.mpr (exc_dvd_arithDeriv ha),
            Int.ofNat_dvd.mpr (exc_dvd_arithDeriv hb), ?_⟩
    exact_mod_cast hdef
  have hneZ : (a : ℤ) * (arithDeriv b : ℤ) ≠ (b : ℤ) * (arithDeriv a : ℤ) := by
    exact_mod_cast hne
  have hlb := excessLattice_lower_bound_nonneg ha hb hc hcop hmem hneZ
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hrR : (0 : ℝ) < rad (a * b * c) := Nat.cast_pos.mpr (rad_pos _)
  have hba_le : (arithDeriv a : ℝ) / (a : ℝ) ≤ (max (bigOmega a) (bigOmega b) : ℝ) / 2 := by
    rw [div_le_div_iff₀ haR (by norm_num : (0 : ℝ) < 2)]
    have h1 : (2 : ℝ) * (arithDeriv a : ℝ) ≤ (a : ℝ) * (bigOmega a : ℝ) := by
      exact_mod_cast two_mul_arithDeriv_le ha
    have h2 : (bigOmega a : ℝ) ≤ (max (bigOmega a) (bigOmega b) : ℝ) := by
      exact_mod_cast le_max_left (bigOmega a) (bigOmega b)
    nlinarith
  have hbb_le : (arithDeriv b : ℝ) / (b : ℝ) ≤ (max (bigOmega a) (bigOmega b) : ℝ) / 2 := by
    rw [div_le_div_iff₀ hbR (by norm_num : (0 : ℝ) < 2)]
    have h1 : (2 : ℝ) * (arithDeriv b : ℝ) ≤ (b : ℝ) * (bigOmega b : ℝ) := by
      exact_mod_cast two_mul_arithDeriv_le hb
    have h2 : (bigOmega b : ℝ) ≤ (max (bigOmega a) (bigOmega b) : ℝ) := by
      exact_mod_cast le_max_right (bigOmega a) (bigOmega b)
    nlinarith
  have hmax : max ((arithDeriv a : ℝ) / (a : ℝ)) ((arithDeriv b : ℝ) / (b : ℝ)) ≤
      (max (bigOmega a) (bigOmega b) : ℝ) / 2 :=
    max_le hba_le hbb_le
  have hcomb : (c : ℝ) / (rad (a * b * c) : ℝ) ≤ (max (bigOmega a) (bigOmega b) : ℝ) / 2 :=
    hlb.trans hmax
  have hR : (2 : ℝ) * (c : ℝ) ≤ (max (bigOmega a) (bigOmega b) : ℝ) * (rad (a * b * c) : ℝ) := by
    have := (div_le_iff₀ hrR).mp hcomb
    linarith
  exact_mod_cast hR

/-- Exact tightness witness at `(1, 8, 9)`: `2 * 9 = max (Ω 1) (Ω 8) * rad (1 * 8 * 9)`. -/
theorem zero_defect_bound_tight_1_8_9 :
    2 * 9 = max (bigOmega 1) (bigOmega 8) * rad (1 * 8 * 9) := by
  have hOm1 : bigOmega 1 = 0 := by
    simp [bigOmega]
  have hOm8 : bigOmega 8 = 3 := by
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8]
    unfold bigOmega
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hrad72 : rad (1 * 8 * 9) = 6 := by
    have hcop : Nat.Coprime 8 9 := by norm_num
    have h1 : rad (1 * 8 * 9) = rad 8 * rad 9 := by
      simpa using rad_mul_of_coprime (by norm_num : (8 : ℕ) ≠ 0) (by norm_num : (9 : ℕ) ≠ 0) hcop
    have hr8 : rad 8 = 2 := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]; unfold rad
      rw [Nat.primeFactors_pow 2 (by norm_num : 3 ≠ 0), Nat.Prime.primeFactors Nat.prime_two]
      simp
    have hr9 : rad 9 = 3 := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9]; unfold rad
      rw [Nat.primeFactors_pow 3 (by norm_num : 2 ≠ 0), Nat.Prime.primeFactors Nat.prime_three]
      simp
    rw [h1, hr8, hr9]
  rw [hOm1, hOm8, hrad72]

end ABC.WildcardLattice

#print axioms ABC.WildcardLattice.wronskian_dvd_of_mem_excessLattice
#print axioms ABC.WildcardLattice.excessLattice_lower_bound
#print axioms ABC.WildcardLattice.excessLattice_lower_bound_nonneg
#print axioms ABC.WildcardLattice.excessLattice_upper_bound_exists
#print axioms ABC.WildcardLattice.unique_shortest_vector_of_quality_gt_two
#print axioms ABC.WildcardLattice.abc_iff_lattice_skewness
#print axioms ABC.WildcardLattice.additive_leibniz_int_eq_zero
#print axioms ABC.WildcardLattice.exc_dvd_arithDeriv
#print axioms ABC.WildcardLattice.two_mul_arithDeriv_le
#print axioms ABC.WildcardLattice.two_pow_bigOmega_le
#print axioms ABC.WildcardLattice.zero_defect_abc_bound
#print axioms ABC.WildcardLattice.zero_defect_bound_tight_1_8_9
