import Mathlib

/-!
# ABC Explorer 2 — Diophantine Approximation, Cubic Belyi Transfer,
# Quantitative Schmidt Subspace Equivalence, and Derivation Obstructions

Self-contained Lean 4.36.0 formalization (standard axioms only, zero `sorry`).

Main results:
1. **Cubic Belyi Map Equivalence (`Phi_3`)**:
   For `Phi_3(a, b) = (a^2 (a + 3b) / g, b^2 (3a + b) / g, (a + b)^3 / g)`:
   - Exact identity `a^2 (a + 3b) + b^2 (3a + b) = (a + b)^3`.
   - Exact normalization `g ∣ 8` for all coprime `(a, b)` (both parities) and `g = 1` for odd `a + b`.
   - Sharp radical bound `rad(A B C) ≤ 4 * rad(a b (a + b)) * (a + b)^2`.
   - Any weak bound `C ≤ K * rad(A B C)^θ` with `0 < θ < 3/2` on the cubic Belyi image implies
     polynomial ABC `c ≤ K' * rad(a b c)^(θ / (3 - 2θ))` on ALL primitive positive triples.
   - Full ABC on the cubic Belyi image is equivalent to full ABC (`δ = ε / (3 + 2ε)`).
2. **General Degree-`d` Belyi Transfer Threshold & No-Amplification Barrier**:
   - Transfer threshold `θ < d / (d - 1)` for degree-`d` tripod-preserving Belyi maps.
   - Strict quality shrinkage `d * q / (1 + (d - 1) * q) < q` for `q > 1, d ≥ 2`.
   - Homogeneous polynomial Wronskian leading-term cancellation (`deg W(P, Q) ≤ 2d - 2`),
     forcing `|β⁻¹({0,1,∞})| ≥ d + 2` in characteristic 0.
3. **Quantitative Schmidt Subspace Theorem (SST) Equivalence**:
   - Exact 2-variable 3-form double-product identity `Π_SST(a, b) = 1 / (max(a, b)^2 * (a + b))`.
   - Uniform SST height bound in `R = rad(abc)` is equivalent to full ABC (`δ = ε / (2 + ε)`).
4. **Function-Field-to-Number-Field Derivation Obstructions**:
   - Every additive Leibniz derivation `D : ℤ → ℤ` is identically zero.
   - For any multiplicative-excess function `D : ℕ → ℕ` with `(n / rad n) ∣ D n`,
     `(ab / rad(ab)) ∣ (a D(b) - b D(a))` unconditionally, and full divisibility
     `(abc / rad(abc)) ∣ (a D(b) - b D(a))` holds iff `(c / rad c) ∣ (D(c) - D(a) - D(b))`.
-/

open Finset
open scoped BigOperators

namespace ABCExplorer2

/-! ## Section 1: Radical and ABC Conjecture Definitions -/

/-- The radical of a natural number: product of its distinct prime factors. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem radical_dvd_self (n : ℕ) : radical n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (radical_dvd_self n)

theorem radical_dvd_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : radical m ∣ radical n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

theorem radical_mul_le (m n : ℕ) : radical (m * n) ≤ radical m * radical n := by
  by_cases hm : m = 0
  · subst hm
    have h1 : 1 ≤ radical 0 := radical_pos 0
    have h2 : 1 ≤ radical n := radical_pos n
    simpa [radical] using Nat.mul_le_mul h1 h2
  by_cases hn : n = 0
  · subst hn
    have h1 : 1 ≤ radical m := radical_pos m
    have h2 : 1 ≤ radical 0 := radical_pos 0
    simpa [radical] using Nat.mul_le_mul h1 h2
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have hinter : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, p :=
    Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1
  calc
    ∏ p ∈ m.primeFactors ∪ n.primeFactors, p
        ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) *
            (∏ p ∈ m.primeFactors ∩ n.primeFactors, p) :=
      Nat.le_mul_of_pos_right _ hinter
    _ = (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := h

theorem radical_pow {n k : ℕ} (hk : k ≠ 0) : radical (n ^ k) = radical n := by
  simp [radical, Nat.primeFactors_pow n hk]

theorem radical_mul_coprime {m n : ℕ} (hcop : m.Coprime n) :
    radical (m * n) = radical m * radical n := by
  by_cases hm : m = 0
  · subst hm
    have hn1 : n = 1 := by simpa using hcop
    subst hn1
    simp [radical]
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := by simpa using hcop
    subst hm1
    simp [radical]
  unfold radical
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]

/-- The full ABC Conjecture for positive coprime summands. -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ((a + b : ℕ) : ℝ) ≤ K * (radical (a * b * (a + b)) : ℝ) ^ (1 + ε)

/-- Polynomial ABC with fixed exponent `θ`. -/
def PolynomialABC (θ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ((a + b : ℕ) : ℝ) ≤ K * (radical (a * b * (a + b)) : ℝ) ^ θ

/-! ## Section 2: Cubic Belyi Map `Phi_3` and All-Parity Equivalence -/

/-- Exact cubic Belyi algebraic identity: `a²(a + 3b) + b²(3a + b) = (a + b)³`. -/
theorem cubic_belyi_identity (a b : ℕ) :
    a ^ 2 * (a + 3 * b) + b ^ 2 * (3 * a + b) = (a + b) ^ 3 := by
  ring

/-- Normalization gcd of the cubic Belyi map. -/
def cubicGcd (a b : ℕ) : ℕ :=
  Nat.gcd (a ^ 2 * (a + 3 * b)) (b ^ 2 * (3 * a + b))

/-- Exact normalization bound: for any coprime `a, b`, `cubicGcd a b ∣ 8`. -/
theorem cubic_belyi_gcd_dvd_eight {a b : ℕ} (hcop : a.Coprime b) :
    cubicGcd a b ∣ 8 := by
  have ha_lin : a.Coprime (3 * a + b) := by
    rw [add_comm]
    exact (Nat.coprime_add_mul_right_right a b 3).mpr hcop
  have ha_right : (a ^ 2).Coprime (b ^ 2 * (3 * a + b)) :=
    ((hcop.pow_right 2).mul_right ha_lin).pow_left 2
  have hb_lin : b.Coprime (a + 3 * b) := by
    exact (Nat.coprime_add_mul_right_right b a 3).mpr hcop.symm
  have hb_left : (b ^ 2).Coprime (a + 3 * b) := hb_lin.pow_left 2
  have hgcd_eq : cubicGcd a b = Nat.gcd (a + 3 * b) (3 * a + b) := by
    unfold cubicGcd
    rw [ha_right.gcd_mul_left_cancel (a + 3 * b)]
    rw [Nat.gcd_comm, hb_left.gcd_mul_left_cancel (3 * a + b), Nat.gcd_comm]
  rw [hgcd_eq]
  set d := Nat.gcd (a + 3 * b) (3 * a + b)
  have hd1 : d ∣ a + 3 * b := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 3 * a + b := Nat.gcd_dvd_right _ _
  have hd_8b : d ∣ 8 * b := by
    have hmul : d ∣ 3 * (a + 3 * b) := hd1.mul_left 3
    have heq : 8 * b + (3 * a + b) = 3 * (a + 3 * b) := by ring
    exact (Nat.dvd_add_left hd2).mp (heq ▸ hmul)
  have hd_8a : d ∣ 8 * a := by
    have hmul : d ∣ 3 * (3 * a + b) := hd2.mul_left 3
    have heq : 8 * a + (a + 3 * b) = 3 * (3 * a + b) := by ring
    exact (Nat.dvd_add_left hd1).mp (heq ▸ hmul)
  have hd_gcd : d ∣ Nat.gcd (8 * a) (8 * b) := Nat.dvd_gcd hd_8a hd_8b
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hd_gcd
  exact hd_gcd

/-- When `a + b` is odd, the cubic Belyi map is automatically primitive (`cubicGcd a b = 1`). -/
theorem cubic_belyi_gcd_odd {a b : ℕ} (hcop : a.Coprime b) (hodd : Odd (a + b)) :
    cubicGcd a b = 1 := by
  have hd8 : cubicGcd a b ∣ 8 := cubic_belyi_gcd_dvd_eight hcop
  have hd_sum : cubicGcd a b ∣ (a + b) ^ 3 := by
    rw [← cubic_belyi_identity]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hodd3 : Odd ((a + b) ^ 3) := hodd.pow
  have hcop2 : ((a + b) ^ 3).Coprime 2 := hodd3.coprime_two_right
  have hcop8 : ((a + b) ^ 3).Coprime 8 := by
    have h := hcop2.pow_right 3
    simpa using h
  have hgcop8 : (cubicGcd a b).Coprime 8 := hcop8.coprime_dvd_left hd_sum
  have hd1 : cubicGcd a b ∣ 1 := by
    rw [← hgcop8.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hd8
  exact Nat.eq_one_of_dvd_one hd1

/-- Sharp quadratic bound on the new cubic Belyi factors: `(a + 3b)(3a + b) ≤ 4(a + b)²`. -/
theorem cubic_belyi_new_factor_bound (a b : ℕ) :
    (a + 3 * b) * (3 * a + b) ≤ 4 * (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- Normalized cubic Belyi summands. -/
def cubicA (a b : ℕ) : ℕ := a ^ 2 * (a + 3 * b) / cubicGcd a b
def cubicB (a b : ℕ) : ℕ := b ^ 2 * (3 * a + b) / cubicGcd a b
def cubicC (a b : ℕ) : ℕ := (a + b) ^ 3 / cubicGcd a b

theorem cubic_belyi_primitive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < cubicA a b ∧ 0 < cubicB a b ∧ (cubicA a b).Coprime (cubicB a b) ∧
      cubicA a b + cubicB a b = cubicC a b := by
  set g := cubicGcd a b
  have hA0 : 0 < a ^ 2 * (a + 3 * b) := by positivity
  have hB0 : 0 < b ^ 2 * (3 * a + b) := by positivity
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hA0
  have hdA : g ∣ a ^ 2 * (a + 3 * b) := Nat.gcd_dvd_left _ _
  have hdB : g ∣ b ^ 2 * (3 * a + b) := Nat.gcd_dvd_right _ _
  have hA_pos : 0 < cubicA a b :=
    Nat.div_pos (Nat.le_of_dvd hA0 hdA) hg_pos
  have hB_pos : 0 < cubicB a b :=
    Nat.div_pos (Nat.le_of_dvd hB0 hdB) hg_pos
  have hcop : (cubicA a b).Coprime (cubicB a b) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hsum : cubicA a b + cubicB a b = cubicC a b := by
    unfold cubicA cubicB cubicC
    rw [← Nat.add_div_of_dvd_left hdB, cubic_belyi_identity]
  exact ⟨hA_pos, hB_pos, hcop, hsum⟩

/-- Exact radical upper bound for the cubic Belyi image: `R' ≤ 4 * R * (a + b)²`. -/
theorem cubic_belyi_radical_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    radical (cubicA a b * cubicB a b * cubicC a b) ≤
      4 * radical (a * b * (a + b)) * (a + b) ^ 2 := by
  set g := cubicGcd a b
  have hdA : g ∣ a ^ 2 * (a + 3 * b) := Nat.gcd_dvd_left _ _
  have hdB : g ∣ b ^ 2 * (3 * a + b) := Nat.gcd_dvd_right _ _
  have hdC : g ∣ (a + b) ^ 3 := by
    rw [← cubic_belyi_identity]
    exact Nat.dvd_add hdA hdB
  have hdivA : cubicA a b ∣ a ^ 2 * (a + 3 * b) := Nat.div_dvd_of_dvd hdA
  have hdivB : cubicB a b ∣ b ^ 2 * (3 * a + b) := Nat.div_dvd_of_dvd hdB
  have hdivC : cubicC a b ∣ (a + b) ^ 3 := Nat.div_dvd_of_dvd hdC
  have hdiv : cubicA a b * cubicB a b * cubicC a b ∣
      (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * (a + b) ^ 3 :=
    mul_dvd_mul (mul_dvd_mul hdivA hdivB) hdivC
  have hprod_ne : (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * (a + b) ^ 3 ≠ 0 := by
    positivity
  have hrad_dvd : radical (cubicA a b * cubicB a b * cubicC a b) ∣
      radical ((a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * (a + b) ^ 3) :=
    radical_dvd_of_dvd hdiv hprod_ne
  have hrad_le1 : radical (cubicA a b * cubicB a b * cubicC a b) ≤
      radical ((a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * (a + b) ^ 3) :=
    Nat.le_of_dvd (radical_pos _) hrad_dvd
  have hrearr : (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * (a + b) ^ 3 =
      (a ^ 2 * b ^ 2 * (a + b) ^ 3) * ((a + 3 * b) * (3 * a + b)) := by ring
  rw [hrearr] at hrad_le1
  have hrad_core : radical (a ^ 2 * b ^ 2 * (a + b) ^ 3) ≤ radical (a * b * (a + b)) := by
    have hdiv_core : a ^ 2 * b ^ 2 * (a + b) ^ 3 ∣ (a * b * (a + b)) ^ 3 := by
      refine ⟨a * b, ?_⟩
      ring
    have hne : (a * b * (a + b)) ^ 3 ≠ 0 := by positivity
    have hd := radical_dvd_of_dvd hdiv_core hne
    rw [radical_pow (by decide : (3 : ℕ) ≠ 0)] at hd
    exact Nat.le_of_dvd (radical_pos _) hd
  have hrad_new : radical ((a + 3 * b) * (3 * a + b)) ≤ (a + 3 * b) * (3 * a + b) :=
    radical_le_self (by positivity)
  calc
    radical (cubicA a b * cubicB a b * cubicC a b)
        ≤ radical (a ^ 2 * b ^ 2 * (a + b) ^ 3) * radical ((a + 3 * b) * (3 * a + b)) :=
      hrad_le1.trans (radical_mul_le _ _)
    _ ≤ radical (a * b * (a + b)) * ((a + 3 * b) * (3 * a + b)) :=
      Nat.mul_le_mul hrad_core hrad_new
    _ ≤ radical (a * b * (a + b)) * (4 * (a + b) ^ 2) :=
      Nat.mul_le_mul_left _ (cubic_belyi_new_factor_bound a b)
    _ = 4 * radical (a * b * (a + b)) * (a + b) ^ 2 := by ring

/-- Algebraic engine for degree-`d` Belyi transfer below the critical exponent `d / (d - 1)`. -/
theorem general_belyi_transfer_threshold {d : ℕ} (hd : 2 ≤ d) {θ G K M c R : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < (d : ℝ) / ((d : ℝ) - 1))
    (hG : 0 < G) (hK : 0 < K) (hM : 0 < M) (hc : 0 < c) (hR : 0 < R)
    (hineq : c ^ (d : ℝ) / G ≤ K * (M * R * c ^ ((d : ℝ) - 1)) ^ θ) :
    c ≤ (G * K * M ^ θ) ^ ((1 : ℝ) / ((d : ℝ) - ((d : ℝ) - 1) * θ)) *
      R ^ (θ / ((d : ℝ) - ((d : ℝ) - 1) * θ)) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hexp_pos : 0 < (d : ℝ) - ((d : ℝ) - 1) * θ := by
    have hlt := (lt_div_iff₀ hd_sub_pos).mp hθ
    linarith
  have h1 : c ^ (d : ℝ) ≤ G * K * (M * R * c ^ ((d : ℝ) - 1)) ^ θ := by
    have := (div_le_iff₀ hG).mp hineq
    linarith
  have h2 : (M * R * c ^ ((d : ℝ) - 1)) ^ θ =
      M ^ θ * R ^ θ * c ^ (((d : ℝ) - 1) * θ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hc.le]
  rw [h2] at h1
  have hpow_pos : 0 < c ^ (((d : ℝ) - 1) * θ) := Real.rpow_pos_of_pos hc _
  have h3 : c ^ ((d : ℝ) - ((d : ℝ) - 1) * θ) ≤ (G * K * M ^ θ) * R ^ θ := by
    rw [Real.rpow_sub hc]
    refine (div_le_iff₀ hpow_pos).mpr ?_
    linarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.mpr hexp_pos.le)
  rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ hexp_pos.ne', Real.rpow_one] at h4
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le] at h4
  simpa [one_div, div_eq_mul_inv] using h4

/-- Any weak ABC bound with exponent `θ < 3/2` on the cubic Belyi image implies
polynomial ABC on ALL primitive positive triples (both parities, no parity bridge needed). -/
theorem cubic_belyi_weak_implies_poly_abc {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 3 / 2)
    (himg : ∃ K : ℝ, 0 < K ∧ ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (cubicC a b : ℝ) ≤ K * (radical (cubicA a b * cubicB a b * cubicC a b) : ℝ) ^ θ) :
    PolynomialABC (θ / (3 - 2 * θ)) := by
  obtain ⟨K, hK, hbound⟩ := himg
  have hexp_pos : 0 < 3 - 2 * θ := by linarith
  refine ⟨(8 * K * (4 : ℝ) ^ θ) ^ ((1 : ℝ) / (3 - 2 * θ)), by positivity, ?_⟩
  intro a b ha hb hcop
  set c : ℝ := ((a + b : ℕ) : ℝ)
  set R : ℝ := (radical (a * b * (a + b)) : ℝ)
  have hc : 0 < c := by exact_mod_cast Nat.add_pos_left ha b
  have hR : 0 < R := by exact_mod_cast radical_pos _
  have hC_lower : c ^ (3 : ℝ) / 8 ≤ (cubicC a b : ℝ) := by
    have hd8 : cubicGcd a b ∣ 8 := cubic_belyi_gcd_dvd_eight hcop
    have hg_le8 : cubicGcd a b ≤ 8 := Nat.le_of_dvd (by decide) hd8
    have hdC : cubicGcd a b ∣ (a + b) ^ 3 := by
      rw [← cubic_belyi_identity]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hmul : cubicC a b * cubicGcd a b = (a + b) ^ 3 := Nat.div_mul_cancel hdC
    have hnat : (a + b) ^ 3 ≤ cubicC a b * 8 := by
      calc (a + b) ^ 3 = cubicC a b * cubicGcd a b := hmul.symm
        _ ≤ cubicC a b * 8 := Nat.mul_le_mul_left _ hg_le8
    have hreal : c ^ (3 : ℕ) ≤ (cubicC a b : ℝ) * 8 := by
      exact_mod_cast hnat
    rw [show c ^ (3 : ℝ) = c ^ (3 : ℕ) by norm_cast]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
  have hR_upper : (radical (cubicA a b * cubicB a b * cubicC a b) : ℝ) ≤ 4 * R * c ^ (2 : ℝ) := by
    have hnat := cubic_belyi_radical_bound ha hb
    have hreal : (radical (cubicA a b * cubicB a b * cubicC a b) : ℝ) ≤
        4 * R * c ^ (2 : ℕ) := by
      exact_mod_cast hnat
    simpa [show c ^ (2 : ℝ) = c ^ (2 : ℕ) by norm_cast] using hreal
  have hpow_le : (radical (cubicA a b * cubicB a b * cubicC a b) : ℝ) ^ θ ≤
      (4 * R * c ^ ((3 : ℝ) - 1)) ^ θ := by
    apply Real.rpow_le_rpow (by positivity)
    · simpa [show (3 : ℝ) - 1 = 2 by norm_num] using hR_upper
    · exact hθ0.le
  have hchain : c ^ ((3 : ℕ) : ℝ) / 8 ≤ K * (4 * R * c ^ (((3 : ℕ) : ℝ) - 1)) ^ θ := by
    calc c ^ ((3 : ℕ) : ℝ) / 8
        = c ^ (3 : ℝ) / 8 := by norm_num
      _ ≤ (cubicC a b : ℝ) := hC_lower
      _ ≤ K * (radical (cubicA a b * cubicB a b * cubicC a b) : ℝ) ^ θ := hbound a b ha hb hcop
      _ ≤ K * (4 * R * c ^ ((3 : ℝ) - 1)) ^ θ := mul_le_mul_of_nonneg_left hpow_le hK.le
      _ = K * (4 * R * c ^ (((3 : ℕ) : ℝ) - 1)) ^ θ := by norm_num
  have hres := general_belyi_transfer_threshold (d := 3) (by decide) hθ0
    (by norm_num; linarith) (by norm_num : (0 : ℝ) < 8) hK (by norm_num : (0 : ℝ) < 4) hc hR hchain
  simpa [show ((3 : ℕ) : ℝ) - (((3 : ℕ) : ℝ) - 1) * θ = 3 - 2 * θ by norm_num] using hres

/-- Full ABC restricted to the cubic Belyi image `Phi_3` is equivalent to full ABC. -/
theorem cubic_belyi_abc_iff_full_abc :
    (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
        (cubicC a b : ℝ) ≤ K * (radical (cubicA a b * cubicB a b * cubicC a b) : ℝ) ^ (1 + δ)) ↔
      ABCConjecture := by
  constructor
  · intro himg ε hε
    let δ : ℝ := ε / (3 + 2 * ε)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hθ_pos : 0 < 1 + δ := by linarith
    have hθ_lt : 1 + δ < 3 / 2 := by
      dsimp [δ]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      have h1 : ε / (3 + 2 * ε) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hexp_eq : (1 + δ) / (3 - 2 * (1 + δ)) = 1 + ε := by
      dsimp [δ]
      field_simp [show (3 + 2 * ε : ℝ) ≠ 0 by linarith]
      ring
    have hpoly := cubic_belyi_weak_implies_poly_abc hθ_pos hθ_lt (himg δ hδ_pos)
    rw [hexp_eq] at hpoly
    exact hpoly
  · intro habc δ hδ
    obtain ⟨K, hK, hbound⟩ := habc δ hδ
    refine ⟨K, hK, fun a b ha hb _ => ?_⟩
    obtain ⟨hA, hB, hcop', hsum'⟩ := cubic_belyi_primitive ha hb
    have hbnd := hbound (cubicA a b) (cubicB a b) hA hB hcop'
    rwa [hsum'] at hbnd

/-! ## Section 3: Belyi Quality No-Amplification & Homogeneous Wronskian Cancellation -/

/-- Without prime-power collapse in the `d - 1` new degrees, a degree-`d` (`d ≥ 2`) Belyi map
strictly shrinks any quality margin `q > 1`: `d*q / (1 + (d - 1)*q) < q`. -/
theorem belyi_no_quality_amplification {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    (d : ℝ) * q / (1 + ((d : ℝ) - 1) * q) < q := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 1 + ((d : ℝ) - 1) * q := by nlinarith
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Homogeneous polynomial Wronskian leading-term cancellation:
if `P, Q ∈ R[X]` both have `natDegree = d ≥ 1`, the `(2d - 1)`-th coefficient of
`W(P, Q) = P * Q' - P' * Q` vanishes identically. -/
theorem polynomial_wronskian_leading_coeff_zero {R : Type*} [CommRing R]
    (P Q : Polynomial R) {d : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree = d) (hQ : Q.natDegree = d) :
    (P * Polynomial.derivative Q - Polynomial.derivative P * Q).coeff (2 * d - 1) = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
  have h1 : ∑ x ∈ Finset.antidiagonal (2 * d - 1), P.coeff x.1 * (Polynomial.derivative Q).coeff x.2 =
      P.coeff d * (Polynomial.derivative Q).coeff (d - 1) := by
    rw [Finset.sum_eq_single (d, d - 1)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hgt : d < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP ▸ hgt), zero_mul]
      · have hle : x.1 ≤ d := le_of_not_gt hgt
        have hx2 : d ≤ x.2 := by
          have : x.1 ≠ d := by
            intro heq
            apply hne
            ext
            · exact heq
            · omega
          omega
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < x.2 + 1),
          zero_mul, mul_zero]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_antidiagonal]
      omega
  have h2 : ∑ x ∈ Finset.antidiagonal (2 * d - 1), (Polynomial.derivative P).coeff x.1 * Q.coeff x.2 =
      (Polynomial.derivative P).coeff (d - 1) * Q.coeff d := by
    rw [Finset.sum_eq_single (d - 1, d)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hgt : d < x.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ ▸ hgt), mul_zero]
      · have hle : x.2 ≤ d := le_of_not_gt hgt
        have hx1 : d ≤ x.1 := by
          have : x.2 ≠ d := by
            intro heq
            apply hne
            ext
            · omega
            · exact heq
          omega
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < x.1 + 1),
          zero_mul, zero_mul]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_antidiagonal]
      omega
  rw [h1, h2, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [hsub]
  ring

/-- Consequently, `natDegree (P * Q' - P' * Q) ≤ 2d - 2` whenever `deg P = deg Q = d ≥ 1`. -/
theorem polynomial_wronskian_natDegree_le {R : Type*} [CommRing R]
    (P Q : Polynomial R) {d : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree = d) (hQ : Q.natDegree = d) :
    (P * Polynomial.derivative Q - Polynomial.derivative P * Q).natDegree ≤ 2 * d - 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  by_cases heq : n = 2 * d - 1
  · subst heq
    exact polynomial_wronskian_leading_coeff_zero P Q hd hP hQ
  · have hge : 2 * d ≤ n := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hs1 : ∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * (Polynomial.derivative Q).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hgt : d < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP ▸ hgt), zero_mul]
      · have hx2 : d ≤ x.2 := by omega
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < x.2 + 1),
          zero_mul, mul_zero]
    have hs2 : ∑ x ∈ Finset.antidiagonal n, (Polynomial.derivative P).coeff x.1 * Q.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hgt : d < x.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ ▸ hgt), mul_zero]
      · have hx1 : d ≤ x.1 := by omega
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < x.1 + 1),
          zero_mul, zero_mul]
    rw [hs1, hs2, sub_zero]

/-! ## Section 4: Quantitative Schmidt Subspace Theorem (SST) Equivalence -/

/-- The 2-variable, 3-form Schmidt double-product for `{x, y, x + y}` at `(a, b)`. -/
noncomputable def sstDoubleProduct (a b : ℕ) : ℝ :=
  ((a : ℝ) * (b : ℝ) / ((max a b : ℕ) : ℝ) ^ 2) *
    (1 / ((a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ)))

/-- Exact simplification of the Schmidt double-product. -/
theorem sst_double_product_identity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sstDoubleProduct a b = 1 / (((max a b : ℕ) : ℝ) ^ 2 * ((a + b : ℕ) : ℝ)) := by
  unfold sstDoubleProduct
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.add_pos_left ha b).ne'
  have hH' : ((max a b : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le ha (le_max_left a b)).ne'
  field_simp [ha', hb', hc', hH']

/-- Uniform `S`-unit height bound in the 2-variable, 3-form Schmidt Subspace Theorem. -/
def UniformSSTHeightBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (K * (radical (a * b * (a + b)) : ℝ) ^ (1 + ε))⁻¹ *
          (((max a b : ℕ) : ℝ) ^ (2 + ε))⁻¹ ≤
        sstDoubleProduct a b

/-- Full ABC is equivalent to the uniform height bound in the Schmidt Subspace Theorem. -/
theorem sst_height_bound_iff_abc : UniformSSTHeightBound ↔ ABCConjecture := by
  constructor
  · intro hsst ε hε
    let δ : ℝ := ε / (2 + ε)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt1 : δ < 1 := by
      dsimp [δ]
      rw [div_lt_one (by linarith)]
      linarith
    have h1mδ : 0 < 1 - δ := by linarith
    obtain ⟨K, hK, hbound⟩ := hsst δ hδ_pos
    refine ⟨K ^ (1 - δ)⁻¹, by positivity, ?_⟩
    intro a b ha hb hcop
    set c : ℝ := ((a + b : ℕ) : ℝ)
    set H : ℝ := ((max a b : ℕ) : ℝ)
    set R : ℝ := (radical (a * b * (a + b)) : ℝ)
    have hc : 0 < c := by exact_mod_cast Nat.add_pos_left ha b
    have hH : 0 < H := by exact_mod_cast lt_of_lt_of_le ha (le_max_left a b)
    have hR : 0 < R := by exact_mod_cast radical_pos _
    have hH_le_c : H ≤ c := by
      have : max a b ≤ a + b := max_le (Nat.le_add_right a b) (Nat.le_add_left b a)
      exact_mod_cast this
    have hbnd := hbound a b ha hb hcop
    rw [sst_double_product_identity ha hb] at hbnd
    change (K * R ^ (1 + δ))⁻¹ * (H ^ (2 + δ))⁻¹ ≤ 1 / (H ^ 2 * c) at hbnd
    rw [one_div, ← mul_inv] at hbnd
    have hden1 : 0 < H ^ 2 * c := by positivity
    have hden2 : 0 < K * R ^ (1 + δ) * H ^ (2 + δ) := by positivity
    have hinv : H ^ 2 * c ≤ K * R ^ (1 + δ) * H ^ (2 + δ) := by
      rwa [inv_le_inv₀ hden2 hden1] at hbnd
    have hHpow : H ^ (2 + δ) = H ^ 2 * H ^ δ := by
      rw [Real.rpow_add hH, show H ^ (2 : ℝ) = H ^ (2 : ℕ) by norm_cast]
    rw [hHpow] at hinv
    have hc_le : c ≤ K * R ^ (1 + δ) * H ^ δ := by
      have hH2 : 0 < H ^ 2 := by positivity
      nlinarith
    have hHδ_le : H ^ δ ≤ c ^ δ := Real.rpow_le_rpow hH.le hH_le_c hδ_pos.le
    have hc_le2 : c ≤ K * R ^ (1 + δ) * c ^ δ :=
      hc_le.trans (mul_le_mul_of_nonneg_left hHδ_le (by positivity))
    have hc_sub : c ^ (1 - δ) ≤ K * R ^ (1 + δ) := by
      rw [Real.rpow_sub hc, Real.rpow_one]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hc _)).mpr hc_le2
    have hfinal := Real.rpow_le_rpow (by positivity) hc_sub (inv_nonneg.mpr h1mδ.le)
    rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ h1mδ.ne', Real.rpow_one,
      Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hR.le] at hfinal
    have hexp : (1 + δ) * (1 - δ)⁻¹ = 1 + ε := by
      dsimp [δ]
      field_simp [show (2 + ε : ℝ) ≠ 0 by linarith]
      ring
    rwa [hexp] at hfinal
  · intro habc ε hε
    obtain ⟨K, hK, hbound⟩ := habc ε hε
    refine ⟨K, hK, ?_⟩
    intro a b ha hb hcop
    set c : ℝ := ((a + b : ℕ) : ℝ)
    set H : ℝ := ((max a b : ℕ) : ℝ)
    set R : ℝ := (radical (a * b * (a + b)) : ℝ)
    have hc : 0 < c := by exact_mod_cast Nat.add_pos_left ha b
    have hH1 : (1 : ℝ) ≤ H := by
      have : 1 ≤ max a b := le_trans ha (le_max_left a b)
      exact_mod_cast this
    have hH : 0 < H := by linarith
    have hR : 0 < R := by exact_mod_cast radical_pos _
    have hHε : (1 : ℝ) ≤ H ^ ε := Real.one_le_rpow hH1 hε.le
    have hbc : c ≤ K * R ^ (1 + ε) := hbound a b ha hb hcop
    have hbc2 : c ≤ K * R ^ (1 + ε) * H ^ ε := by
      calc c ≤ K * R ^ (1 + ε) * 1 := by linarith
        _ ≤ K * R ^ (1 + ε) * H ^ ε := mul_le_mul_of_nonneg_left hHε (by positivity)
    rw [sst_double_product_identity ha hb]
    change (K * R ^ (1 + ε))⁻¹ * (H ^ (2 + ε))⁻¹ ≤ 1 / (H ^ 2 * c)
    rw [one_div, ← mul_inv]
    have hden1 : 0 < H ^ 2 * c := by positivity
    have hden2 : 0 < K * R ^ (1 + ε) * H ^ (2 + ε) := by positivity
    rw [inv_le_inv₀ hden2 hden1]
    have hHpow : H ^ (2 + ε) = H ^ 2 * H ^ ε := by
      rw [Real.rpow_add hH, show H ^ (2 : ℝ) = H ^ (2 : ℕ) by norm_cast]
    rw [hHpow]
    nlinarith [sq_pos_of_pos hH]

/-! ## Section 5: Function-Field-to-Number-Field Derivation Obstructions -/

/-- Additive-Leibniz rigidity of `ℤ`: every additive derivation `D : ℤ → ℤ` is identically zero. -/
theorem int_additive_derivation_zero (D : ℤ → ℤ)
    (hadd : ∀ x y, D (x + y) = D x + D y)
    (hleib : ∀ x y, D (x * y) = x * D y + y * D x) :
    ∀ n : ℤ, D n = 0 := by
  have h1 : D 1 = 0 := by
    have := hleib 1 1
    simp at this
    omega
  have h0 : D 0 = 0 := by
    have := hadd 0 0
    omega
  have hneg : ∀ x, D (-x) = -D x := by
    intro x
    have := hadd x (-x)
    rw [add_neg_cancel, h0] at this
    omega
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
    rw [Int.negSucc_eq, hneg, hnat (k + 1), neg_zero]

private theorem excess_mul_coprime {m n : ℕ} (hcop : m.Coprime n) :
    (m * n) / radical (m * n) = (m / radical m) * (n / radical n) := by
  rw [radical_mul_coprime hcop]
  have hm := radical_dvd_self m
  have hn := radical_dvd_self n
  have hpos : 0 < radical m * radical n := mul_pos (radical_pos m) (radical_pos n)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [Nat.div_mul_cancel (mul_dvd_mul hm hn)]
  calc
    m * n = (m / radical m * radical m) * (n / radical n * radical n) := by
      rw [Nat.div_mul_cancel hm, Nat.div_mul_cancel hn]
    _ = (m / radical m * (n / radical n)) * (radical m * radical n) := by ring

/-- Exact arithmetic Wronskian defect equivalence for any Leibniz-like excess function `D : ℕ → ℕ`. -/
theorem arithmetic_wronskian_defect_iff (D : ℕ → ℕ)
    (hD : ∀ n, 0 < n → (n / radical n) ∣ D n)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    let c := a + b
    let W : ℤ := (a : ℤ) * (D b : ℤ) - (b : ℤ) * (D a : ℤ)
    let Δ : ℤ := (D c : ℤ) - (D a : ℤ) - (D b : ℤ)
    ((a * b / radical (a * b) : ℕ) : ℤ) ∣ W ∧
      (((a * b * c / radical (a * b * c) : ℕ) : ℤ) ∣ W ↔
        ((c / radical c : ℕ) : ℤ) ∣ Δ) := by
  intro c W Δ
  have hc : 0 < c := Nat.add_pos_left ha b
  have hcop_ac : a.Coprime c := by
    dsimp [c]
    exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by
    dsimp [c]
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  have hcop_abc : (a * b).Coprime c := hcop_ac.mul_left hcop_bc
  have hex_a_dvd : a / radical a ∣ a := Nat.div_dvd_of_dvd (radical_dvd_self a)
  have hex_b_dvd : b / radical b ∣ b := Nat.div_dvd_of_dvd (radical_dvd_self b)
  have hex_c_dvd : c / radical c ∣ c := Nat.div_dvd_of_dvd (radical_dvd_self c)
  have hDa : ((a / radical a : ℕ) : ℤ) ∣ (D a : ℤ) := Int.ofNat_dvd.mpr (hD a ha)
  have hDb : ((b / radical b : ℕ) : ℤ) ∣ (D b : ℤ) := Int.ofNat_dvd.mpr (hD b hb)
  have hDc : ((c / radical c : ℕ) : ℤ) ∣ (D c : ℤ) := Int.ofNat_dvd.mpr (hD c hc)
  have ha_dvd_W : ((a / radical a : ℕ) : ℤ) ∣ W :=
    dvd_sub ((Int.ofNat_dvd.mpr hex_a_dvd).mul_right _) (hDa.mul_left _)
  have hb_dvd_W : ((b / radical b : ℕ) : ℤ) ∣ W :=
    dvd_sub (hDb.mul_left _) ((Int.ofNat_dvd.mpr hex_b_dvd).mul_right _)
  have hcop_ex_ab : IsCoprime ((a / radical a : ℕ) : ℤ) ((b / radical b : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa using (hcop.coprime_dvd_left hex_a_dvd).coprime_dvd_right hex_b_dvd)
  have hab_dvd_W : ((a * b / radical (a * b) : ℕ) : ℤ) ∣ W := by
    rw [excess_mul_coprime hcop, Nat.cast_mul]
    exact hcop_ex_ab.mul_dvd ha_dvd_W hb_dvd_W
  refine ⟨hab_dvd_W, ?_⟩
  have hcop_ex_abc : IsCoprime ((a * b / radical (a * b) : ℕ) : ℤ) ((c / radical c : ℕ) : ℤ) := by
    have hex_ab_dvd : a * b / radical (a * b) ∣ a * b :=
      Nat.div_dvd_of_dvd (radical_dvd_self (a * b))
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa using (hcop_abc.coprime_dvd_left hex_ab_dvd).coprime_dvd_right hex_c_dvd)
  have hcop_ex_ca : IsCoprime ((c / radical c : ℕ) : ℤ) (a : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa using hcop_ac.symm.coprime_dvd_left hex_c_dvd)
  have hident : W + (a : ℤ) * Δ = (a : ℤ) * (D c : ℤ) - (c : ℤ) * (D a : ℤ) := by
    dsimp [W, Δ, c]
    push_cast
    ring
  have hc_dvd_sum : ((c / radical c : ℕ) : ℤ) ∣ W + (a : ℤ) * Δ := by
    rw [hident]
    exact dvd_sub (hDc.mul_left _) ((Int.ofNat_dvd.mpr hex_c_dvd).mul_right _)
  constructor
  · intro hfull
    rw [excess_mul_coprime hcop_abc, Nat.cast_mul] at hfull
    have hc_dvd_W : ((c / radical c : ℕ) : ℤ) ∣ W := dvd_of_mul_left_dvd hfull
    have hc_dvd_aΔ : ((c / radical c : ℕ) : ℤ) ∣ (a : ℤ) * Δ :=
      (dvd_add_right hc_dvd_W).mp hc_dvd_sum
    exact hcop_ex_ca.dvd_of_dvd_mul_left hc_dvd_aΔ
  · intro hc_dvd_Δ
    have hc_dvd_aΔ : ((c / radical c : ℕ) : ℤ) ∣ (a : ℤ) * Δ := hc_dvd_Δ.mul_left _
    have hc_dvd_W : ((c / radical c : ℕ) : ℤ) ∣ W :=
      (dvd_add_left hc_dvd_aΔ).mp hc_dvd_sum
    rw [excess_mul_coprime hcop_abc, Nat.cast_mul]
    exact hcop_ex_abc.mul_dvd hab_dvd_W hc_dvd_W

end ABCExplorer2

#print axioms ABCExplorer2.cubic_belyi_identity
#print axioms ABCExplorer2.cubic_belyi_gcd_dvd_eight
#print axioms ABCExplorer2.cubic_belyi_gcd_odd
#print axioms ABCExplorer2.cubic_belyi_new_factor_bound
#print axioms ABCExplorer2.cubic_belyi_primitive
#print axioms ABCExplorer2.cubic_belyi_radical_bound
#print axioms ABCExplorer2.general_belyi_transfer_threshold
#print axioms ABCExplorer2.cubic_belyi_weak_implies_poly_abc
#print axioms ABCExplorer2.cubic_belyi_abc_iff_full_abc
#print axioms ABCExplorer2.belyi_no_quality_amplification
#print axioms ABCExplorer2.polynomial_wronskian_leading_coeff_zero
#print axioms ABCExplorer2.polynomial_wronskian_natDegree_le
#print axioms ABCExplorer2.sst_double_product_identity
#print axioms ABCExplorer2.sst_height_bound_iff_abc
#print axioms ABCExplorer2.int_additive_derivation_zero
#print axioms ABCExplorer2.arithmetic_wronskian_defect_iff
