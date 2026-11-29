import Mathlib

/-!
# ABC Wave 13 — Control-System Frobenius Contrast, Integer Wronskian Rigidity,
# Unconditional Defect-ABC Bound, and Weighted-Leibniz Lift-Obstruction No-Go

Target: Lean 4.36.0 + Mathlib, `-DwarningAsError=true`, complete kernel proofs, standard axioms only.

Main theorems:
1. **Control-System Counterexample in `𝔽_p[t]`**:
   - `fp_frobenius_sum_identity`: `1 + X^(2*p^k) = (1 + X^2)^(p^k)` in `(ZMod p)[X]`.
   - `fp_frobenius_derivatives_zero`: for `k ≥ 1`, `A' = B' = C' = 0`, Wronskian `W = 0`, defect `Δ = 0`.
   - `fp_frobenius_refutes_poly_abc`: for every prime `p` and `M, K : ℕ`, there exists `k ≥ 1`
     with coprime `A + B = C`, `natDegree C = 2 * p^k`, radical dividing `X * (1 + X^2)` (deg `≤ 3`),
     and `M * deg(X * (1 + X^2)) + K < deg C`.
2. **Analogous-World Contrast in `ℤ`**:
   - `int_archimedean_frobenius_obstruction`: for all `x, y : ℕ` and prime `p`,
     `p ∣ ((x + y)^p - (x^p + y^p))` and `p * x * y * (max x y)^(p - 2) ≤ (x + y)^p - (x^p + y^p)`.
   - `arithDeriv_pos_of_two_le` & `wronskian_ne_zero_of_a_eq_one`: for all `b ≥ 2`,
     `1 * arithDeriv b ≠ b * arithDeriv 1`.
   - `wronskian_zero_iff_self_power`: for coprime `a, b > 0`, `a * b' = b * a'` iff every prime
     `p ∣ a` satisfies `p ∣ v_p(a)`, every `q ∣ b` satisfies `q ∣ v_q(b)`, and
     `∑_{p|a} v_p(a)/p = ∑_{q|b} v_q(b)/q`.
3. **Unconditional Quantitative Defect-ABC Bound & Weighted-Leibniz No-Go**:
   - `defect_gcd_eq_additive_defect`: `gcd(exc c, a' + b') = Int.gcd(exc c, c' - a' - b')`.
   - `unconditional_defect_abc_bound`: for EVERY positive coprime triple `a + b = c` with
     `a * b' ≠ b * a'`, `2 * c ≤ max (Ω a) (Ω b) * rad (a * b * c) * defectResidual a b c`,
     where `defectResidual a b c = exc c / Nat.gcd (exc c) (a' + b')`.
   - `weighted_leibniz_zero_defect_no_go`: for ANY signed integer-weighted Leibniz derivation `D_w`
     with `|w p| ≤ B` on primes dividing `a * b`, if `a * D_w b ≠ b * D_w a` and
     `(exc c : ℤ) ∣ (D_w a + D_w b)`, then `(c : ℤ) ≤ B * max (Ω a) (Ω b) * rad (a * b * c)`.
-/

open Finset
open scoped BigOperators

namespace ABCWave13

/-! ## Section 1: Control-System Counterexample in `𝔽_p[t]` -/

private lemma natCast_prime_eq_zero_poly (p : ℕ) :
    ((p : ℕ) : Polynomial (ZMod p)) = 0 := by
  rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]

private lemma add_pow_prime_zmod (p : ℕ) [hp : Fact p.Prime] (f g : Polynomial (ZMod p)) :
    (f + g) ^ p = f ^ p + g ^ p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  let F : ℕ → Polynomial (ZMod p) := fun k => f ^ k * g ^ (p - k) * (p.choose k : Polynomial (ZMod p))
  have hsplit : ∑ k ∈ Finset.range p, F k = (∑ k ∈ Finset.range (p - 1), F (k + 1)) + F 0 := by
    rw [← Finset.sum_range_succ' F (p - 1), Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [add_pow]
  change ∑ k ∈ Finset.range (p + 1), F k = f ^ p + g ^ p
  rw [Finset.sum_range_succ, hsplit]
  have hlast : F p = f ^ p := by simp [F]
  have hfirst : F 0 = g ^ p := by simp [F]
  have hmid : ∑ k ∈ Finset.range (p - 1), F (k + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    have hdvd : p ∣ p.choose (k + 1) :=
      hp.out.dvd_choose_self (by omega) (by omega)
    rcases hdvd with ⟨t, ht⟩
    have hcast : (p.choose (k + 1) : Polynomial (ZMod p)) = 0 := by
      rw [ht, Nat.cast_mul, natCast_prime_eq_zero_poly, zero_mul]
    simp [F, hcast]
  rw [hmid, hfirst, hlast, zero_add, add_comm]

private lemma add_pow_prime_pow_zmod (p : ℕ) [Fact p.Prime] (f g : Polynomial (ZMod p)) (k : ℕ) :
    (f + g) ^ (p ^ k) = f ^ (p ^ k) + g ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_prime_zmod, ← pow_mul, ← pow_mul]

/-- Exact Frobenius identity in `𝔽_p[t]`: `1 + X^(2*p^k) = (1 + X^2)^(p^k)`. -/
theorem fp_frobenius_sum_identity (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (1 : Polynomial (ZMod p)) + Polynomial.X ^ (2 * p ^ k) =
      (1 + Polynomial.X ^ 2) ^ (p ^ k) := by
  rw [add_pow_prime_pow_zmod, one_pow, ← pow_mul]

private lemma derivative_pow_eq {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ) :
    Polynomial.derivative (f ^ n) = (n : Polynomial R) * f ^ (n - 1) * Polynomial.derivative f := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, Polynomial.derivative_mul, ih]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

private lemma derivative_pow_eq_zero_of_dvd (p : ℕ) (f : Polynomial (ZMod p))
    {m : ℕ} (hm : p ∣ m) : Polynomial.derivative (f ^ m) = 0 := by
  rw [derivative_pow_eq]
  rcases hm with ⟨t, rfl⟩
  rw [Nat.cast_mul, natCast_prime_eq_zero_poly, zero_mul, zero_mul, zero_mul]

/-- In `𝔽_p[t]`, the Frobenius triple `(1, X^(2*p^k), (1+X^2)^(p^k))` has vanishing derivatives,
vanishing Wronskian, and vanishing additive defect for every `k ≥ 1`. -/
theorem fp_frobenius_derivatives_zero (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let A : Polynomial (ZMod p) := 1
    let B : Polynomial (ZMod p) := Polynomial.X ^ (2 * p ^ k)
    let C : Polynomial (ZMod p) := (1 + Polynomial.X ^ 2) ^ (p ^ k)
    Polynomial.derivative A = 0 ∧
    Polynomial.derivative B = 0 ∧
    Polynomial.derivative C = 0 ∧
    A * Polynomial.derivative B - B * Polynomial.derivative A = 0 ∧
    Polynomial.derivative C - Polynomial.derivative A - Polynomial.derivative B = 0 := by
  intro A B C
  have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
  have h2pk : p ∣ 2 * p ^ k := dvd_mul_of_dvd_right hpk 2
  have hA : Polynomial.derivative A = 0 := by simp [A]
  have hB : Polynomial.derivative B = 0 := derivative_pow_eq_zero_of_dvd p Polynomial.X h2pk
  have hC : Polynomial.derivative C = 0 :=
    derivative_pow_eq_zero_of_dvd p (1 + Polynomial.X ^ 2) hpk
  refine ⟨hA, hB, hC, ?_, ?_⟩
  · rw [hA, hB]; ring
  · rw [hA, hB, hC]; ring

/-- Refutation of polynomial ABC (Mason–Stothers) in `𝔽_p[t]` for every prime `p`:
for any linear slope `M` and offset `K`, there exists `k ≥ 1` such that `(1, X^(2*p^k), (1+X^2)^(p^k))`
is coprime, satisfies `A + B = C`, has `natDegree C = 2 * p^k`, radical dividing `X*(1+X^2)`,
and exceeds `M * deg(X*(1+X^2)) + K`. -/
theorem fp_frobenius_refutes_poly_abc (p : ℕ) [hp : Fact p.Prime] (M K : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      let A : Polynomial (ZMod p) := 1
      let B : Polynomial (ZMod p) := Polynomial.X ^ (2 * p ^ k)
      let C : Polynomial (ZMod p) := (1 + Polynomial.X ^ 2) ^ (p ^ k)
      A + B = C ∧
      IsCoprime A B ∧
      C.natDegree = 2 * p ^ k ∧
      M * (Polynomial.X * (1 + Polynomial.X ^ 2) : Polynomial (ZMod p)).natDegree + K <
        C.natDegree := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hX2_deg : (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree = 2 :=
    Polynomial.natDegree_X_pow 2
  have h1_deg : (1 : Polynomial (ZMod p)).natDegree = 0 := Polynomial.natDegree_one
  have hbase_deg : (1 + Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree = 2 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hX2_deg, h1_deg]; decide),
      hX2_deg]
  have hbase_monic : (1 + Polynomial.X ^ 2 : Polynomial (ZMod p)).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hbase_deg, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
    simp
  have hrad_deg : (Polynomial.X * (1 + Polynomial.X ^ 2) : Polynomial (ZMod p)).natDegree ≤ 3 := by
    calc (Polynomial.X * (1 + Polynomial.X ^ 2) : Polynomial (ZMod p)).natDegree
        ≤ (Polynomial.X : Polynomial (ZMod p)).natDegree +
            (1 + Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_mul_le
      _ = 1 + 2 := by rw [Polynomial.natDegree_X, hbase_deg]
      _ = 3 := by norm_num
  refine ⟨M * 3 + K + 1, by omega, ?_, isCoprime_one_left, ?_, ?_⟩
  · exact fp_frobenius_sum_identity p (M * 3 + K + 1)
  · rw [hbase_monic.natDegree_pow, hbase_deg, mul_comm]
  · rw [hbase_monic.natDegree_pow, hbase_deg, mul_comm]
    have hlt : M * 3 + K + 1 < 2 ^ (M * 3 + K + 1) := Nat.lt_two_pow_self
    have hpow : 2 ^ (M * 3 + K + 1) ≤ p ^ (M * 3 + K + 1) :=
      Nat.pow_le_pow_left hp2 _
    have hM : M * (Polynomial.X * (1 + Polynomial.X ^ 2) : Polynomial (ZMod p)).natDegree ≤ M * 3 :=
      Nat.mul_le_mul_left M hrad_deg
    omega

/-! ## Section 2: Analogous-World Contrast in `ℤ` -/

/-- Archimedean Binomial Carry Obstruction: in `ℤ`, the Frobenius cross-term
`(x + y)^p - (x^p + y^p)` is divisible by `p` (as in `𝔽_p[t]`), yet bounded below by
`p * x * y * (max x y)^(p - 2)` (strictly positive whenever `x, y ≥ 1`). -/
theorem int_archimedean_frobenius_obstruction {x y p : ℕ} (hp : p.Prime) :
    x ^ p + y ^ p ≤ (x + y) ^ p ∧
    p ∣ ((x + y) ^ p - (x ^ p + y ^ p)) ∧
    p * x * y * (max x y) ^ (p - 2) ≤ (x + y) ^ p - (x ^ p + y ^ p) := by
  have hp2 : 2 ≤ p := hp.two_le
  let F : ℕ → ℕ := fun k => x ^ k * y ^ (p - k) * p.choose k
  set S : ℕ := ∑ k ∈ Finset.range (p - 1), F (k + 1)
  have hsplit : ∑ k ∈ Finset.range p, F k = S + F 0 := by
    dsimp [S]
    rw [← Finset.sum_range_succ' F (p - 1), Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hexpand : (x + y) ^ p = x ^ p + y ^ p + S := by
    rw [add_pow]
    change ∑ k ∈ Finset.range (p + 1), F k = x ^ p + y ^ p + S
    rw [Finset.sum_range_succ, hsplit]
    have hlast : F p = x ^ p := by simp [F]
    have hfirst : F 0 = y ^ p := by simp [F]
    rw [hlast, hfirst]
    omega
  have hle : x ^ p + y ^ p ≤ (x + y) ^ p := by omega
  have hsub : (x + y) ^ p - (x ^ p + y ^ p) = S := by omega
  refine ⟨hle, ?_, ?_⟩
  · rw [hsub]
    apply Finset.dvd_sum
    intro k hk
    have hk_lt : k < p - 1 := Finset.mem_range.mp hk
    exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) (by omega)) _
  · rw [hsub]
    have hterm_y : p * x * y * y ^ (p - 2) ≤ S := by
      have hmem : 0 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun k => F (k + 1))
        (fun _ _ => Nat.zero_le _) hmem
      have hval : F (0 + 1) = p * x * y * y ^ (p - 2) := by
        dsimp [F]
        have hpy : y ^ (p - 1) = y * y ^ (p - 2) := by
          rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
        simp only [Nat.zero_add, pow_one, Nat.choose_one_right, hpy]
        ring
      exact le_trans (le_of_eq hval.symm) hsingle
    have hterm_x : p * x * y * x ^ (p - 2) ≤ S := by
      have hmem : p - 2 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun k => F (k + 1))
        (fun _ _ => Nat.zero_le _) hmem
      have hch : p.choose (p - 1) = p := by
        rw [← Nat.choose_symm (by omega : 1 ≤ p), Nat.sub_sub_self (by omega : 1 ≤ p),
          Nat.choose_one_right]
      have hval : F ((p - 2) + 1) = p * x * y * x ^ (p - 2) := by
        dsimp [F]
        have hidx1 : (p - 2) + 1 = p - 1 := by omega
        have hidx2 : p - (p - 1) = 1 := by omega
        rw [hidx1, hidx2, hch, pow_one, show p - 1 = (p - 2) + 1 by omega, pow_succ']
        ring
      exact le_trans (le_of_eq hval.symm) hsingle
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; exact hterm_y
    · rw [max_eq_left hyx]; exact hterm_x

/-! ### Arithmetic definitions for `ℤ` -/

/-- Radical `rad(n) = ∏_{p | n} p`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Powerful excess `exc(n) = n / rad(n)`. -/
def exc (n : ℕ) : ℕ := n / rad n

/-- Total prime multiplicity `Ω(n) = ∑_{p^e ∥ n} e`. -/
def bigOmega (n : ℕ) : ℕ := n.factorization.sum fun _ e => e

/-- Lagarias arithmetic derivative `n' = ∑_{p^e ∥ n} (n / p) * e`. -/
def arithDeriv (n : ℕ) : ℕ := n.factorization.sum fun p e => (n / p) * e

/-- Signed integer-weighted Leibniz derivation `D_w(n) = ∑_{p^e ∥ n} w(p) * (n / p) * e`. -/
def weightedArithDeriv (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  n.factorization.sum fun p e => w p * (((n / p) * e : ℕ) : ℤ)

/-- Unexplained `c`-excess (arithmetic-derivative defect residual). -/
def defectResidual (a b c : ℕ) : ℕ :=
  exc c / Nat.gcd (exc c) (arithDeriv a + arithDeriv b)

private lemma coprime_add_left_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime a (a + b) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd a (a + b) ∣ a := Nat.gcd_dvd_left a (a + b)
  have h2 : Nat.gcd a (a + b) ∣ a + b := Nat.gcd_dvd_right a (a + b)
  have h3 : Nat.gcd a (a + b) ∣ b := (Nat.dvd_add_right h1).mp h2
  exact h.gcd_eq_one ▸ Nat.dvd_gcd h1 h3

private lemma coprime_add_right_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime b (a + b) := by
  rw [add_comm]
  exact coprime_add_left_of_coprime h.symm

private lemma rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

private lemma rad_mul_exc (n : ℕ) : rad n * exc n = n :=
  Nat.mul_div_cancel' (rad_dvd n)

private lemma exc_dvd (n : ℕ) : exc n ∣ n :=
  ⟨rad n, by rw [mul_comm, rad_mul_exc n]⟩

private lemma rad_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha hb]
  exact Finset.prod_union hcop.disjoint_primeFactors

private lemma rad_triple_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a + b = c)
    (hcop : Nat.Coprime a b) :
    rad (a * b * c) = rad a * rad b * rad c := by
  have hcpos : 0 < c := by omega
  have hcop_ac : Nat.Coprime a c := hc ▸ coprime_add_left_of_coprime hcop
  have hcop_bc : Nat.Coprime b c := hc ▸ coprime_add_right_of_coprime hcop
  have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
  rw [rad_mul_of_coprime (Nat.mul_ne_zero ha.ne' hb.ne') hcpos.ne' hcop_abc,
    rad_mul_of_coprime ha.ne' hb.ne' hcop]

private lemma exc_dvd_div_prime {n p : ℕ} (hp : p ∈ n.primeFactors) :
    exc n ∣ n / p := by
  have hpdvd : p ∣ rad n := Finset.dvd_prod_of_mem (fun q => q) hp
  rcases hpdvd with ⟨m, hm⟩
  have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨m, ?_⟩
  have hmul : p * (n / p) = p * (exc n * m) := by
    calc p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      _ = rad n * exc n := (rad_mul_exc n).symm
      _ = (p * m) * exc n := by rw [hm]
      _ = p * (exc n * m) := by ring
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul

/-- Every integer `n ≥ 2` has strictly positive Lagarias arithmetic derivative `n' > 0`. -/
theorem arithDeriv_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < arithDeriv n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, hdvd, by omega⟩
  have hsupp : n.minFac ∈ n.factorization.support := by
    rwa [Nat.support_factorization]
  have he_pos : 0 < n.factorization n.minFac :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hdiv_pos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
  have hterm : 0 < (n / n.minFac) * n.factorization n.minFac := Nat.mul_pos hdiv_pos he_pos
  unfold arithDeriv
  rw [Finsupp.sum]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hsupp)

/-- Direct contrast with `𝔽_p[t]`'s `(1, t^(2p^k), (1+t^2)^(p^k))`:
in `ℤ`, the Wronskian `1 * b' - b * 1'` NEVER vanishes for any `b ≥ 2`. -/
theorem wronskian_ne_zero_of_a_eq_one {b : ℕ} (hb : 2 ≤ b) :
    1 * arithDeriv b ≠ b * arithDeriv 1 := by
  have h1 : arithDeriv 1 = 0 := by simp [arithDeriv]
  have hpos : 0 < arithDeriv b := arithDeriv_pos_of_two_le hb
  rw [h1, mul_zero, one_mul]
  exact hpos.ne'

private lemma arithDeriv_eq_mul_sum_of_self_power {a : ℕ}
    (hsp : ∀ p ∈ a.primeFactors, p ∣ a.factorization p) :
    arithDeriv a = a * ∑ p ∈ a.primeFactors, a.factorization p / p := by
  unfold arithDeriv
  rw [Finsupp.sum, Nat.support_factorization, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_dvd_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  have hp_dvd_e : p ∣ a.factorization p := hsp p hp
  calc (a / p) * a.factorization p
      = (a / p) * (p * (a.factorization p / p)) := by rw [Nat.mul_div_cancel' hp_dvd_e]
    _ = ((a / p) * p) * (a.factorization p / p) := by ring
    _ = a * (a.factorization p / p) := by rw [Nat.div_mul_cancel hp_dvd_a]

private lemma prime_dvd_factorization_of_wronskian_zero {a b : ℕ}
    (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hw : a * arithDeriv b = b * arithDeriv a) :
    ∀ p ∈ a.primeFactors, p ∣ a.factorization p := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  set e := a.factorization p
  have he_pos : 1 ≤ e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hpe_dvd_a : p ^ e ∣ a := Nat.ordProj_dvd a p
  have hpe_dvd_ba : p ^ e ∣ b * arithDeriv a := by
    rw [← hw]
    exact dvd_mul_of_dvd_left hpe_dvd_a (arithDeriv b)
  have hcop_pb : p.Coprime b := hcop.coprime_dvd_left hp_dvd_a
  have hpe_dvd_da : p ^ e ∣ arithDeriv a :=
    (hcop_pb.pow_left e).dvd_of_dvd_mul_left hpe_dvd_ba
  have hsplit : arithDeriv a = (a / p) * e +
      ∑ r ∈ a.primeFactors.erase p, (a / r) * a.factorization r := by
    unfold arithDeriv
    rw [Finsupp.sum, Nat.support_factorization, ← Finset.add_sum_erase _ _ hp]
  have hsum_dvd : p ^ e ∣ ∑ r ∈ a.primeFactors.erase p, (a / r) * a.factorization r := by
    apply Finset.dvd_sum
    intro r hr
    have hr_ne : r ≠ p := (Finset.mem_erase.mp hr).1
    have hr_mem : r ∈ a.primeFactors := (Finset.mem_erase.mp hr).2
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_a : r ∣ a := Nat.dvd_of_mem_primeFactors hr_mem
    have hcop_pr : p.Coprime r := (Nat.coprime_primes hp_prime hr_prime).mpr hr_ne.symm
    have hpe_dvd_div : p ^ e ∣ a / r := by
      have hmul : p ^ e ∣ r * (a / r) := by rwa [Nat.mul_div_cancel' hr_dvd_a]
      exact (hcop_pr.pow_left e).dvd_of_dvd_mul_left hmul
    exact dvd_mul_of_dvd_left hpe_dvd_div _
  rw [hsplit] at hpe_dvd_da
  have hterm_dvd : p ^ e ∣ (a / p) * e := (Nat.dvd_add_left hsum_dvd).mp hpe_dvd_da
  set m := a / p ^ e
  have ham : p ^ e * m = a := Nat.mul_div_cancel' hpe_dvd_a
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    rcases hpm with ⟨t, ht⟩
    have hsucc : p ^ (e + 1) ∣ a := ⟨t, by rw [← ham, ht, pow_succ]; ring⟩
    exact Nat.pow_succ_factorization_not_dvd ha.ne' hp_prime hsucc
  have hadiv : a / p = p ^ (e - 1) * m := by
    have hmul : p * (a / p) = p * (p ^ (e - 1) * m) := by
      rw [Nat.mul_div_cancel' hp_dvd_a, ← ham, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel he_pos]
    exact Nat.eq_of_mul_eq_mul_left hp_prime.pos hmul
  rw [hadiv] at hterm_dvd
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel he_pos]
  rw [hpe_eq, mul_assoc] at hterm_dvd
  have hp_dvd_me : p ∣ m * e := by
    rcases hterm_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hpos : 0 < p ^ (e - 1) := pow_pos hp_prime.pos _
    have hmul : p ^ (e - 1) * (m * e) = p ^ (e - 1) * (p * t) := by
      calc p ^ (e - 1) * (m * e) = p ^ (e - 1) * p * t := ht
        _ = p ^ (e - 1) * (p * t) := by ring
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  exact (hp_prime.dvd_mul.mp hp_dvd_me).resolve_left hp_ndvd_m

/-- Exact Characterization of Integer Wronskian Vanishing (`ℤ`-Frobenius Rigidity):
for coprime positive integers `a, b`, `a * b' = b * a'` holds iff both `a` and `b` are
self-powers (`p ∣ v_p(a)` for all `p ∣ a` and `q ∣ v_q(b)` for all `q ∣ b`) with equal
integer logarithmic-derivative ratio `∑ v_p(a)/p = ∑ v_q(b)/q`. -/
theorem wronskian_zero_iff_self_power {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    a * arithDeriv b = b * arithDeriv a ↔
      (∀ p ∈ a.primeFactors, p ∣ a.factorization p) ∧
      (∀ q ∈ b.primeFactors, q ∣ b.factorization q) ∧
      (∑ p ∈ a.primeFactors, a.factorization p / p =
       ∑ q ∈ b.primeFactors, b.factorization q / q) := by
  constructor
  · intro hw
    have hspa := prime_dvd_factorization_of_wronskian_zero ha hcop hw
    have hspb := prime_dvd_factorization_of_wronskian_zero hb hcop.symm hw.symm
    refine ⟨hspa, hspb, ?_⟩
    rw [arithDeriv_eq_mul_sum_of_self_power hspa,
      arithDeriv_eq_mul_sum_of_self_power hspb] at hw
    have hmul : (a * b) * (∑ q ∈ b.primeFactors, b.factorization q / q) =
        (a * b) * (∑ p ∈ a.primeFactors, a.factorization p / p) := by
      calc (a * b) * (∑ q ∈ b.primeFactors, b.factorization q / q)
          = a * (b * ∑ q ∈ b.primeFactors, b.factorization q / q) := by ring
        _ = b * (a * ∑ p ∈ a.primeFactors, a.factorization p / p) := hw
        _ = (a * b) * (∑ p ∈ a.primeFactors, a.factorization p / p) := by ring
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) hmul).symm
  · rintro ⟨hspa, hspb, hsum⟩
    rw [arithDeriv_eq_mul_sum_of_self_power hspa,
      arithDeriv_eq_mul_sum_of_self_power hspb, hsum]
    ring

/-! ## Section 3: Unconditional Quantitative Defect-ABC Bound & Weighted-Leibniz No-Go -/

/-- Power-divisibility holds unconditionally for every integer-weighted Leibniz derivation `D_w`. -/
theorem weighted_arithDeriv_exc_dvd (w : ℕ → ℤ) (n : ℕ) :
    (exc n : ℤ) ∣ weightedArithDeriv w n := by
  unfold weightedArithDeriv
  rw [Finsupp.sum]
  apply Finset.dvd_sum
  intro p hp
  have hp' : p ∈ n.primeFactors := by rwa [Nat.support_factorization] at hp
  have hdvd : (exc n : ℤ) ∣ (((n / p) * n.factorization p : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left (exc_dvd_div_prime hp') _)
  exact dvd_mul_of_dvd_right hdvd _

/-- Exact `Ω`-bound for any bounded-weight Leibniz derivation `D_w`. -/
theorem weighted_arithDeriv_abs_le (w : ℕ → ℤ) {B : ℤ} (hB : 0 ≤ B) {n : ℕ}
    (hw : ∀ p ∈ n.primeFactors, |w p| ≤ B) :
    2 * |weightedArithDeriv w n| ≤ B * (n : ℤ) * (bigOmega n : ℤ) := by
  unfold weightedArithDeriv bigOmega
  rw [Finsupp.sum, Finsupp.sum]
  have htri : |∑ p ∈ n.factorization.support, w p * (((n / p) * n.factorization p : ℕ) : ℤ)| ≤
      ∑ p ∈ n.factorization.support, |w p * (((n / p) * n.factorization p : ℕ) : ℤ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2tri : 2 * |∑ p ∈ n.factorization.support, w p * (((n / p) * n.factorization p : ℕ) : ℤ)| ≤
      ∑ p ∈ n.factorization.support, 2 * |w p * (((n / p) * n.factorization p : ℕ) : ℤ)| := by
    rw [← Finset.mul_sum]
    linarith
  have hrhs : B * (n : ℤ) * ((∑ p ∈ n.factorization.support, n.factorization p : ℕ) : ℤ) =
      ∑ p ∈ n.factorization.support, B * (n : ℤ) * (n.factorization p : ℤ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
  rw [hrhs]
  refine h2tri.trans (Finset.sum_le_sum fun p hp => ?_)
  have hp' : p ∈ n.primeFactors := by rwa [Nat.support_factorization] at hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp'
  have hdiv_nat : 2 * (n / p) ≤ n := by
    calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp_prime.two_le
      _ ≤ n := Nat.mul_div_le n p
  have hdiv : (2 : ℤ) * ((n / p : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hdiv_nat
  have hwp : |w p| ≤ B := hw p hp'
  have hpos_term : (0 : ℤ) ≤ (((n / p) * n.factorization p : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hpos_term, Nat.cast_mul]
  have hnonneg : (0 : ℤ) ≤ ((n / p : ℕ) : ℤ) * (n.factorization p : ℤ) := by positivity
  have hBe : (0 : ℤ) ≤ B * (n.factorization p : ℤ) := mul_nonneg hB (Nat.cast_nonneg _)
  have h1 : 2 * (|w p| * (((n / p : ℕ) : ℤ) * (n.factorization p : ℤ))) ≤
      2 * (B * (((n / p : ℕ) : ℤ) * (n.factorization p : ℤ))) := by
    have := mul_le_mul_of_nonneg_right hwp hnonneg
    linarith
  have h2 : 2 * (B * (((n / p : ℕ) : ℤ) * (n.factorization p : ℤ))) ≤
      B * (n : ℤ) * (n.factorization p : ℤ) := by
    have := mul_le_mul_of_nonneg_right hdiv hBe
    linarith
  exact h1.trans h2

private lemma two_mul_arithDeriv_le {n : ℕ} : 2 * arithDeriv n ≤ n * bigOmega n := by
  unfold arithDeriv bigOmega
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp_prime : p.Prime :=
    Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
  have hdiv : 2 * (n / p) ≤ n :=
    (Nat.mul_le_mul_right _ hp_prime.two_le).trans (Nat.mul_div_le n p)
  calc 2 * ((n / p) * n.factorization p)
      = (2 * (n / p)) * n.factorization p := by ring
    _ ≤ n * n.factorization p := Nat.mul_le_mul_right _ hdiv

private lemma exc_dvd_arithDeriv {n : ℕ} : exc n ∣ arithDeriv n := by
  unfold arithDeriv
  rw [Finsupp.sum]
  apply Finset.dvd_sum
  intro p hp
  exact dvd_mul_of_dvd_left (exc_dvd_div_prime (by rwa [Nat.support_factorization] at hp)) _

/-- Exact equality between `gcd(exc(c), a' + b')` and `gcd(exc(c), c' - a' - b')`. -/
theorem defect_gcd_eq_additive_defect {a b c : ℕ} :
    Nat.gcd (exc c) (arithDeriv a + arithDeriv b) =
      Int.gcd (exc c : ℤ) ((arithDeriv c : ℤ) - (arithDeriv a : ℤ) - (arithDeriv b : ℤ)) := by
  have hdc : (exc c : ℤ) ∣ (arithDeriv c : ℤ) := Int.ofNat_dvd.mpr exc_dvd_arithDeriv
  set Δ : ℤ := (arithDeriv c : ℤ) - (arithDeriv a : ℤ) - (arithDeriv b : ℤ)
  set S : ℕ := arithDeriv a + arithDeriv b
  apply Nat.dvd_antisymm
  · have h1 : (Nat.gcd (exc c) S : ℤ) ∣ (exc c : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (exc c) S)
    have h2 : (Nat.gcd (exc c) S : ℤ) ∣ (S : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (exc c) S)
    have h3 : (Nat.gcd (exc c) S : ℤ) ∣ Δ := by
      have hΔ : Δ = (arithDeriv c : ℤ) - (S : ℤ) := by dsimp [Δ, S]; push_cast; ring
      rw [hΔ]
      exact dvd_sub (dvd_trans h1 hdc) h2
    exact Int.ofNat_dvd.mp (Int.dvd_gcd h1 h3)
  · have h1 : (Int.gcd (exc c : ℤ) Δ : ℤ) ∣ (exc c : ℤ) := Int.gcd_dvd_left (exc c : ℤ) Δ
    have h2 : (Int.gcd (exc c : ℤ) Δ : ℤ) ∣ Δ := Int.gcd_dvd_right (exc c : ℤ) Δ
    have h3 : (Int.gcd (exc c : ℤ) Δ : ℤ) ∣ (S : ℤ) := by
      have hS : (S : ℤ) = (arithDeriv c : ℤ) - Δ := by dsimp [Δ, S]; push_cast; ring
      rw [hS]
      exact dvd_sub (dvd_trans h1 hdc) h2
    exact Nat.dvd_gcd (Int.ofNat_dvd.mp h1) (Int.ofNat_dvd.mp h3)

/-- Unconditional Quantitative Defect-ABC Bound (ALL positive coprime triples with `a * b' ≠ b * a'`):
`2 * c ≤ max (Ω a) (Ω b) * rad (a * b * c) * defectResidual a b c`,
strictly generalizing Explorer 5's zero-defect sub-theorem (`defectResidual = 1`). -/
theorem unconditional_defect_abc_bound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hne : a * arithDeriv b ≠ b * arithDeriv a) :
    2 * c ≤ max (bigOmega a) (bigOmega b) * rad (a * b * c) * defectResidual a b c := by
  set g := Nat.gcd (exc c) (arithDeriv a + arithDeriv b)
  set W : ℤ := (a : ℤ) * (arithDeriv b : ℤ) - (b : ℤ) * (arithDeriv a : ℤ)
  have hg_dvd_ec : g ∣ exc c := Nat.gcd_dvd_left _ _
  have hg_dvd_sum : g ∣ arithDeriv a + arithDeriv b := Nat.gcd_dvd_right _ _
  have hda : (exc a : ℤ) ∣ W := by
    refine dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (exc_dvd a)) _
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr exc_dvd_arithDeriv) _
  have hdb : (exc b : ℤ) ∣ W := by
    refine dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr exc_dvd_arithDeriv) _
    · exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (exc_dvd b)) _
  have hdg : (g : ℤ) ∣ W := by
    have hW_rew : W = (a : ℤ) * ((arithDeriv a + arithDeriv b : ℕ) : ℤ) -
        (c : ℤ) * (arithDeriv a : ℤ) := by
      have hcz : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hc.symm
      dsimp [W]; push_cast; rw [hcz]; ring
    rw [hW_rew]
    refine dvd_sub ?_ ?_
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hg_dvd_sum) _
    · exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (dvd_trans hg_dvd_ec (exc_dvd c))) _
  have hcop_ab : Nat.Coprime (exc a) (exc b) :=
    (hcop.coprime_dvd_left (exc_dvd a)).coprime_dvd_right (exc_dvd b)
  have hcop_ac : Nat.Coprime a c := hc ▸ coprime_add_left_of_coprime hcop
  have hcop_bc : Nat.Coprime b c := hc ▸ coprime_add_right_of_coprime hcop
  have hcop_ab_g : Nat.Coprime (exc a * exc b) g := by
    have h1 : Nat.Coprime (exc a) g :=
      (hcop_ac.coprime_dvd_left (exc_dvd a)).coprime_dvd_right (dvd_trans hg_dvd_ec (exc_dvd c))
    have h2 : Nat.Coprime (exc b) g :=
      (hcop_bc.coprime_dvd_left (exc_dvd b)).coprime_dvd_right (dvd_trans hg_dvd_ec (exc_dvd c))
    exact h1.mul_left h2
  have hdvd_W : ((exc a * exc b * g : ℕ) : ℤ) ∣ W := by
    have hdab : ((exc a * exc b : ℕ) : ℤ) ∣ W := by
      push_cast
      exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop_ab) hda hdb
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop_ab_g) hdab hdg
  have hW_ne : W ≠ 0 := by
    intro h0
    apply hne
    have : (a : ℤ) * (arithDeriv b : ℤ) = (b : ℤ) * (arithDeriv a : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hle_W : ((exc a * exc b * g : ℕ) : ℤ) ≤ |W| :=
    Int.le_of_dvd (abs_pos.mpr hW_ne) (dvd_abs.mpr hdvd_W)
  have hW_upper : 2 * |W| ≤ (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by
    have h2a_nat : 2 * (b * arithDeriv a) ≤ a * b * max (bigOmega a) (bigOmega b) := by
      calc 2 * (b * arithDeriv a) = b * (2 * arithDeriv a) := by ring
        _ ≤ b * (a * bigOmega a) := Nat.mul_le_mul_left b two_mul_arithDeriv_le
        _ ≤ b * (a * max (bigOmega a) (bigOmega b)) :=
            Nat.mul_le_mul_left b (Nat.mul_le_mul_left a (le_max_left _ _))
        _ = a * b * max (bigOmega a) (bigOmega b) := by ring
    have h2b_nat : 2 * (a * arithDeriv b) ≤ a * b * max (bigOmega a) (bigOmega b) := by
      calc 2 * (a * arithDeriv b) = a * (2 * arithDeriv b) := by ring
        _ ≤ a * (b * bigOmega b) := Nat.mul_le_mul_left a two_mul_arithDeriv_le
        _ ≤ a * (b * max (bigOmega a) (bigOmega b)) :=
            Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (le_max_right _ _))
        _ = a * b * max (bigOmega a) (bigOmega b) := by ring
    have h2a : (2 : ℤ) * ((b : ℤ) * (arithDeriv a : ℤ)) ≤
        (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by exact_mod_cast h2a_nat
    have h2b : (2 : ℤ) * ((a : ℤ) * (arithDeriv b : ℤ)) ≤
        (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by exact_mod_cast h2b_nat
    have hpos1 : (0 : ℤ) ≤ (a : ℤ) * (arithDeriv b : ℤ) := by positivity
    have hpos2 : (0 : ℤ) ≤ (b : ℤ) * (arithDeriv a : ℤ) := by positivity
    have h2W : |2 * W| ≤ (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by
      rw [abs_le]
      dsimp [W]
      constructor <;> linarith
    have h2abs : |2 * W| = 2 * |W| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith
  have hnat_W : 2 * (exc a * exc b * g) ≤ a * b * max (bigOmega a) (bigOmega b) := by
    have : (2 : ℤ) * ((exc a * exc b * g : ℕ) : ℤ) ≤
        (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by linarith
    exact_mod_cast this
  have hrad_eq : rad (a * b * c) = rad a * rad b * rad c := rad_triple_eq ha hb hc hcop
  have hg_mul : g * defectResidual a b c = exc c := Nat.mul_div_cancel' hg_dvd_ec
  have hprod_abc : rad (a * b * c) * (exc a * exc b * g) * defectResidual a b c = a * b * c := by
    rw [hrad_eq]
    calc (rad a * rad b * rad c) * (exc a * exc b * g) * defectResidual a b c
        = (rad a * exc a) * (rad b * exc b) * (rad c * (g * defectResidual a b c)) := by ring
      _ = a * b * (rad c * exc c) := by rw [rad_mul_exc a, rad_mul_exc b, hg_mul]
      _ = a * b * c := by rw [rad_mul_exc c]
  have hmul_ineq : (a * b) * (2 * c) ≤
      (a * b) * (max (bigOmega a) (bigOmega b) * rad (a * b * c) * defectResidual a b c) := by
    calc (a * b) * (2 * c)
        = 2 * (a * b * c) := by ring
      _ = 2 * (rad (a * b * c) * (exc a * exc b * g) * defectResidual a b c) := by
          rw [hprod_abc]
      _ = (2 * (exc a * exc b * g)) * (rad (a * b * c) * defectResidual a b c) := by ring
      _ ≤ (a * b * max (bigOmega a) (bigOmega b)) * (rad (a * b * c) * defectResidual a b c) :=
          Nat.mul_le_mul_right _ hnat_W
      _ = (a * b) * (max (bigOmega a) (bigOmega b) * rad (a * b * c) * defectResidual a b c) := by
          ring
  exact Nat.le_of_mul_le_mul_left hmul_ineq (Nat.mul_pos ha hb)

/-- Unconditional Weighted-Leibniz Zero-Defect No-Go Theorem (Lift-Obstruction):
if ANY integer-weighted Leibniz derivation `D_w` with `|w p| ≤ B` on primes dividing `a * b`
achieves zero defect `(exc c : ℤ) ∣ (D_w a + D_w b)` with non-vanishing Wronskian
`a * D_w b ≠ b * D_w a`, then its weight norm must satisfy
`(c : ℤ) ≤ B * max (Ω a) (Ω b) * rad (a * b * c)`. -/
theorem weighted_leibniz_zero_defect_no_go (w : ℕ → ℤ) {B : ℤ} (hB : 0 ≤ B)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) (hcop : Nat.Coprime a b)
    (hwa : ∀ p ∈ a.primeFactors, |w p| ≤ B) (hwb : ∀ q ∈ b.primeFactors, |w q| ≤ B)
    (hdef : (exc c : ℤ) ∣ (weightedArithDeriv w a + weightedArithDeriv w b))
    (hne : (a : ℤ) * weightedArithDeriv w b ≠ (b : ℤ) * weightedArithDeriv w a) :
    (c : ℤ) ≤ B * (max (bigOmega a) (bigOmega b) : ℤ) * (rad (a * b * c) : ℤ) := by
  set Da := weightedArithDeriv w a
  set Db := weightedArithDeriv w b
  set W : ℤ := (a : ℤ) * Db - (b : ℤ) * Da
  have hda : (exc a : ℤ) ∣ W :=
    dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (exc_dvd a)) _)
      (dvd_mul_of_dvd_right (weighted_arithDeriv_exc_dvd w a) _)
  have hdb : (exc b : ℤ) ∣ W :=
    dvd_sub (dvd_mul_of_dvd_right (weighted_arithDeriv_exc_dvd w b) _)
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (exc_dvd b)) _)
  have hdc : (exc c : ℤ) ∣ W := by
    have hW_rew : W = (a : ℤ) * (Da + Db) - (c : ℤ) * Da := by
      have hcz : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast hc.symm
      dsimp [W]; rw [hcz]; ring
    rw [hW_rew]
    exact dvd_sub (dvd_mul_of_dvd_right hdef _)
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (exc_dvd c)) _)
  have hcop_ab : Nat.Coprime (exc a) (exc b) :=
    (hcop.coprime_dvd_left (exc_dvd a)).coprime_dvd_right (exc_dvd b)
  have hcop_ac : Nat.Coprime a c := hc ▸ coprime_add_left_of_coprime hcop
  have hcop_bc : Nat.Coprime b c := hc ▸ coprime_add_right_of_coprime hcop
  have hcop_ab_c : Nat.Coprime (exc a * exc b) (exc c) := by
    have h1 : Nat.Coprime (exc a) (exc c) :=
      (hcop_ac.coprime_dvd_left (exc_dvd a)).coprime_dvd_right (exc_dvd c)
    have h2 : Nat.Coprime (exc b) (exc c) :=
      (hcop_bc.coprime_dvd_left (exc_dvd b)).coprime_dvd_right (exc_dvd c)
    exact h1.mul_left h2
  have hdvd_W : ((exc a * exc b * exc c : ℕ) : ℤ) ∣ W := by
    have hdab : ((exc a * exc b : ℕ) : ℤ) ∣ W := by
      push_cast
      exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop_ab) hda hdb
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop_ab_c) hdab hdc
  have hW_ne : W ≠ 0 := sub_ne_zero.mpr hne
  have hle_W : ((exc a * exc b * exc c : ℕ) : ℤ) ≤ |W| :=
    Int.le_of_dvd (abs_pos.mpr hW_ne) (dvd_abs.mpr hdvd_W)
  have hDa_le : 2 * |Da| ≤ B * (a : ℤ) * (bigOmega a : ℤ) :=
    weighted_arithDeriv_abs_le w hB hwa
  have hDb_le : 2 * |Db| ≤ B * (b : ℤ) * (bigOmega b : ℤ) :=
    weighted_arithDeriv_abs_le w hB hwb
  have hma : (bigOmega a : ℤ) ≤ (max (bigOmega a) (bigOmega b) : ℤ) := by
    exact_mod_cast le_max_left (bigOmega a) (bigOmega b)
  have hmb : (bigOmega b : ℤ) ≤ (max (bigOmega a) (bigOmega b) : ℤ) := by
    exact_mod_cast le_max_right (bigOmega a) (bigOmega b)
  have htri : |W| ≤ (a : ℤ) * |Db| + (b : ℤ) * |Da| := by
    calc |W| = |(a : ℤ) * Db - (b : ℤ) * Da| := rfl
      _ ≤ |(a : ℤ) * Db| + |(b : ℤ) * Da| := abs_sub _ _
      _ = (a : ℤ) * |Db| + (b : ℤ) * |Da| := by
          rw [abs_mul, abs_mul, abs_of_pos (Int.natCast_pos.mpr ha),
            abs_of_pos (Int.natCast_pos.mpr hb)]
  have hW_upper : |W| ≤ B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by
    have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    have hb0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
    have hBab : 0 ≤ B * (a : ℤ) * (b : ℤ) := mul_nonneg (mul_nonneg hB ha0) hb0
    have h1 : 2 * ((a : ℤ) * |Db|) ≤ B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by
      have h1a : (a : ℤ) * (2 * |Db|) ≤ (a : ℤ) * (B * (b : ℤ) * (bigOmega b : ℤ)) :=
        mul_le_mul_of_nonneg_left hDb_le ha0
      have h1b : B * (a : ℤ) * (b : ℤ) * (bigOmega b : ℤ) ≤
          B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) :=
        mul_le_mul_of_nonneg_left hmb hBab
      linarith
    have h2 : 2 * ((b : ℤ) * |Da|) ≤ B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := by
      have h2a : (b : ℤ) * (2 * |Da|) ≤ (b : ℤ) * (B * (a : ℤ) * (bigOmega a : ℤ)) :=
        mul_le_mul_of_nonneg_left hDa_le hb0
      have h2b : B * (a : ℤ) * (b : ℤ) * (bigOmega a : ℤ) ≤
          B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) :=
        mul_le_mul_of_nonneg_left hma hBab
      linarith
    linarith
  have hcomb : ((exc a * exc b * exc c : ℕ) : ℤ) ≤
      B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ) := hle_W.trans hW_upper
  have hrad_eq : rad (a * b * c) = rad a * rad b * rad c := rad_triple_eq ha hb hc hcop
  have hprod_nat : rad (a * b * c) * (exc a * exc b * exc c) = a * b * c := by
    rw [hrad_eq]
    calc (rad a * rad b * rad c) * (exc a * exc b * exc c)
        = (rad a * exc a) * (rad b * exc b) * (rad c * exc c) := by ring
      _ = a * b * c := by rw [rad_mul_exc a, rad_mul_exc b, rad_mul_exc c]
  have hprod_int : (rad (a * b * c) : ℤ) * ((exc a * exc b * exc c : ℕ) : ℤ) =
      (a : ℤ) * (b : ℤ) * (c : ℤ) := by exact_mod_cast hprod_nat
  have hrpos : (0 : ℤ) ≤ (rad (a * b * c) : ℤ) := Nat.cast_nonneg _
  have hmul : ((a : ℤ) * (b : ℤ)) * (c : ℤ) ≤
      ((a : ℤ) * (b : ℤ)) * (B * (max (bigOmega a) (bigOmega b) : ℤ) * (rad (a * b * c) : ℤ)) := by
    calc ((a : ℤ) * (b : ℤ)) * (c : ℤ)
        = (rad (a * b * c) : ℤ) * ((exc a * exc b * exc c : ℕ) : ℤ) := by linarith
      _ ≤ (rad (a * b * c) : ℤ) * (B * (a : ℤ) * (b : ℤ) * (max (bigOmega a) (bigOmega b) : ℤ)) :=
          mul_le_mul_of_nonneg_left hcomb hrpos
      _ = ((a : ℤ) * (b : ℤ)) * (B * (max (bigOmega a) (bigOmega b) : ℤ) * (rad (a * b * c) : ℤ)) := by
          ring
  exact le_of_mul_le_mul_left hmul (mul_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb))

end ABCWave13

#print axioms ABCWave13.fp_frobenius_sum_identity
#print axioms ABCWave13.fp_frobenius_derivatives_zero
#print axioms ABCWave13.fp_frobenius_refutes_poly_abc
#print axioms ABCWave13.int_archimedean_frobenius_obstruction
#print axioms ABCWave13.arithDeriv_pos_of_two_le
#print axioms ABCWave13.wronskian_ne_zero_of_a_eq_one
#print axioms ABCWave13.wronskian_zero_iff_self_power
#print axioms ABCWave13.weighted_arithDeriv_exc_dvd
#print axioms ABCWave13.weighted_arithDeriv_abs_le
#print axioms ABCWave13.defect_gcd_eq_additive_defect
#print axioms ABCWave13.unconditional_defect_abc_bound
#print axioms ABCWave13.weighted_leibniz_zero_defect_no_go
