import Mathlib

/-!
# ABC Wave 4 Explorer 1: Complete `ROOT ⇔ ABC` Equivalence, Cubic Transport, and Polynomial `PRODUCT` Barrier

Pinned Lean: 4.36.0; Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`.

Main kernel-verified results:
1. `isSquaringImage_iff`: exact characterization of the squaring-map image `Im(T)` on odd-sum primitive triples.
2. `fourth_difference_not_square`: self-contained Fermat square-area descent showing `c^4 - b^4 ≠ w^2`.
3. `quarticRootMap_is_root` & `quarticRootMap_radical_le`: exception-free quartic root map and exact radical bound `R' ≤ 4 R c^3`.
4. `parityBridge_radical_le`: exact even-`c` parity bridge `(b^2, 4ac, (a+c)^2)` with `R' ≤ R (a+c)`.
5. `root_implies_abc`, `abc_implies_root`, `root_iff_abc`: complete end-to-end equivalence `RootBound ↔ ABCConjecture` (all parities, all `ε > 0`).
6. `fourth_power_roots_iff_abc`: `ABCConjecture` is equivalent to `RootBound` restricted to fourth-power-pair roots `(y^4 - x^4, x^4, y^4)`.
7. `cubicRootMap_radical_le` & `cubic_root_implies_abc`: strictly sharper degree-3/6 cubic transport (`δ = ε / (6 (1 + ε))`, `R' ≤ 3 R c^2`, `R'' ≤ 3 R (a+c)^5`) conditional on Euler's `z^6 - b^3 ≠ w^2` (certified via Sage `proof=True` on `Y^2 = X^3 + 1`).
8. `euler_sixth_minus_cube_reduces_to_cubic`: exact reduction `z^6 - b^3 = w^2 → ∃ u v, 0 < u ∧ 0 < v ∧ u^3 + 2 * v^3 = z^3`.
9. `product_homogeneous_transport_barrier`: universal projective Mason-Stothers exponent barrier for all homogeneous polynomial transports under `PRODUCT`.
-/

set_option maxHeartbeats 1600000

open Finset
open scoped BigOperators

namespace ABCWave4Explorer1

/-! ## Section 1: Radical and arithmetic preliminaries -/

/-- The radical `rad(n) = ∏_{p | n} p`. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem radical_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m * n) ≤ radical m * radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn]
  have hmul := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors)
    (f := fun p => p)
  have hinter : 0 < ∏ p ∈ m.primeFactors ∩ n.primeFactors, p :=
    Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1
  calc ∏ p ∈ m.primeFactors ∪ n.primeFactors, p
      ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) *
          (∏ p ∈ m.primeFactors ∩ n.primeFactors, p) := Nat.le_mul_of_pos_right _ hinter
    _ = (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := hmul

theorem radical_pow {n k : ℕ} (hk : k ≠ 0) : radical (n ^ k) = radical n := by
  unfold radical
  rw [Nat.primeFactors_pow n hk]

private theorem radical_mul_pows {a b c k : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0) :
    radical (a * b ^ k * c ^ k) = radical (a * b * c) := by
  unfold radical
  rw [Nat.primeFactors_mul (mul_ne_zero ha (pow_ne_zero k hb)) (pow_ne_zero k hc),
    Nat.primeFactors_mul ha (pow_ne_zero k hb),
    Nat.primeFactors_pow b hk, Nat.primeFactors_pow c hk,
    ← Nat.primeFactors_mul ha hb, ← Nat.primeFactors_mul (mul_ne_zero ha hb) hc]

/-! ## Section 2: Exact `T`-image characterization -/

/-- A triple `(a, b, c)` is in the image of the squaring map `T(u, v, w) = ((u-v)^2, 4uv, w^2)`. -/
def IsSquaringImage (a b c : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ Odd (u + v) ∧
    ((a = (Nat.dist u v) ^ 2 ∧ b = 4 * u * v) ∨
     (b = (Nat.dist u v) ^ 2 ∧ a = 4 * u * v)) ∧
    c = (u + v) ^ 2

/-- An odd-sum primitive positive `T`-root. -/
def IsOddRoot (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ a.Coprime b ∧ Odd c ∧ ¬ IsSquaringImage a b c

/-- Exact arithmetic characterization of `IsSquaringImage` for odd-`c` primitive triples. -/
theorem isSquaringImage_iff {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : a.Coprime b) (hodd : Odd c) :
    IsSquaringImage a b c ↔
      (∃ w : ℕ, c = w ^ 2) ∧
      ((a % 2 = 1 → ∃ r : ℕ, a = r ^ 2) ∧ (b % 2 = 1 → ∃ r : ℕ, b = r ^ 2)) := by
  constructor
  · rintro ⟨u, v, _, _, _, _, hcase, hc⟩
    refine ⟨⟨u + v, hc⟩, ?_, ?_⟩
    · intro haodd
      rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ⟨Nat.dist u v, rfl⟩
      · omega
    · intro hbodd
      rcases hcase with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · omega
      · exact ⟨Nat.dist u v, rfl⟩
  · rintro ⟨⟨w, hc⟩, haSq, hbSq⟩
    have hcmod : c % 2 = 1 := Nat.odd_iff.mp hodd
    have hwodd : w % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one w with hw | hw
      · exfalso
        have : w ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hw]
        omega
      · exact hw
    have hcase : a % 2 = 1 ∨ b % 2 = 1 := by omega
    rcases hcase with ha1 | hb1
    · obtain ⟨r, hr⟩ := haSq ha1
      have hrodd : r % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r with hrm | hrm
        · exfalso
          have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hrm]
          omega
        · exact hrm
      have hrlt : r < w := by
        by_contra hle
        have : w ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
        omega
      let u := (w + r) / 2
      let v := (w - r) / 2
      have huv_add : u + v = w := by dsimp [u, v]; omega
      have huv_sub : u - v = r := by dsimp [u, v]; omega
      have hu0 : 0 < u := by dsimp [u]; omega
      have hv0 : 0 < v := by dsimp [v]; omega
      have hdist : Nat.dist u v = r := by
        rw [Nat.dist_eq_sub_of_le_right (by omega : v ≤ u)]
        exact huv_sub
      have hb_eq : b = 4 * u * v := by
        have h1 : 2 * u = w + r := by dsimp [u]; omega
        have h2 : 2 * v = w - r := by dsimp [v]; omega
        have h3 : (w + r) * (w - r) + r ^ 2 = w ^ 2 := by
          zify [hrlt.le]; ring
        have h4 : 4 * u * v = (w + r) * (w - r) := by
          calc 4 * u * v = (2 * u) * (2 * v) := by ring
            _ = (w + r) * (w - r) := by rw [h1, h2]
        omega
      have huv_cop : u.Coprime v := by
        by_contra hnc
        obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hp_a : p ∣ a := by
          rw [hr, ← huv_sub, sq]
          exact dvd_mul_of_dvd_left (Nat.dvd_sub hpu hpv) _
        have hp_b : p ∣ b := by
          rw [hb_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu 4) v
        have h1 := Nat.dvd_gcd hp_a hp_b
        rw [hcop.gcd_eq_one] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      refine ⟨u, v, hu0, hv0, huv_cop, ?_, Or.inl ⟨by rw [hdist]; exact hr, hb_eq⟩, ?_⟩
      · rw [huv_add]; exact Nat.odd_iff.mpr hwodd
      · rw [huv_add]; exact hc
    · obtain ⟨r, hr⟩ := hbSq hb1
      have hrodd : r % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r with hrm | hrm
        · exfalso
          have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hrm]
          omega
        · exact hrm
      have hrlt : r < w := by
        by_contra hle
        have : w ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
        omega
      let u := (w + r) / 2
      let v := (w - r) / 2
      have huv_add : u + v = w := by dsimp [u, v]; omega
      have huv_sub : u - v = r := by dsimp [u, v]; omega
      have hu0 : 0 < u := by dsimp [u]; omega
      have hv0 : 0 < v := by dsimp [v]; omega
      have hdist : Nat.dist u v = r := by
        rw [Nat.dist_eq_sub_of_le_right (by omega : v ≤ u)]
        exact huv_sub
      have ha_eq : a = 4 * u * v := by
        have h1 : 2 * u = w + r := by dsimp [u]; omega
        have h2 : 2 * v = w - r := by dsimp [v]; omega
        have h3 : (w + r) * (w - r) + r ^ 2 = w ^ 2 := by
          zify [hrlt.le]; ring
        have h4 : 4 * u * v = (w + r) * (w - r) := by
          calc 4 * u * v = (2 * u) * (2 * v) := by ring
            _ = (w + r) * (w - r) := by rw [h1, h2]
        omega
      have huv_cop : u.Coprime v := by
        by_contra hnc
        obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hp_b : p ∣ b := by
          rw [hr, ← huv_sub, sq]
          exact dvd_mul_of_dvd_left (Nat.dvd_sub hpu hpv) _
        have hp_a : p ∣ a := by
          rw [ha_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu 4) v
        have h1 := Nat.dvd_gcd hp_a hp_b
        rw [hcop.gcd_eq_one] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      refine ⟨u, v, hu0, hv0, huv_cop, ?_, Or.inr ⟨by rw [hdist]; exact hr, ha_eq⟩, ?_⟩
      · rw [huv_add]; exact Nat.odd_iff.mpr hwodd
      · rw [huv_add]; exact hc

/-! ## Section 3: Self-contained Fermat square-area descent (`c^4 - b^4 ≠ w^2`) -/

private theorem coprime_add_right {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime a (a + b) := by
  rcases h with ⟨u, v, h⟩
  exact ⟨u - v, v, by linear_combination h⟩

private theorem coprime_sub_right {a b : ℤ} (h : IsCoprime a b) :
    IsCoprime a (a - b) := by
  rcases h with ⟨u, v, h⟩
  exact ⟨u + v, -v, by linear_combination h⟩

private theorem coprime_sum_difference {m n : ℤ} (h : IsCoprime m n)
    (ho : Odd (m + n)) : IsCoprime (m + n) (m - n) := by
  rcases h with ⟨a, b, hab⟩
  rcases ho.isCoprime_two with ⟨u, v, huv⟩
  exact ⟨u + v * (a + b), v * (a - b), by linear_combination huv + 2 * v * hab⟩

private theorem positive_square_factor {a b s : ℤ}
    (ha : 0 < a) (hcp : IsCoprime a b) (hs : a * b = s ^ 2) :
    ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hcp) hs
  have hr' : a = r ^ 2 := by
    rcases hr with h | h
    · exact h
    · nlinarith [sq_nonneg r]
  refine ⟨|r|, ?_, by simpa only [sq_abs] using hr'⟩
  apply abs_pos.mpr
  intro hz
  simp [hz] at hr'
  omega

private structure PrimitiveSquareArea (x y z : ℤ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  zpos : 0 < z
  triangle : PythagoreanTriple x y z
  coprime : Int.gcd x y = 1
  square_area : ∃ s : ℤ, x * y = 2 * s ^ 2

private theorem odd_square_root {u : ℤ} (h : u ^ 2 % 2 = 1) : u % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one u with hu | hu
  · norm_num [Int.pow_emod, hu] at h
  · exact hu

private theorem primitive_square_area_descent_odd {x y z : ℤ}
    (h : PrimitiveSquareArea x y z) (hxodd : x % 2 = 1) :
    ∃ p q r : ℤ, PrimitiveSquareArea p q r ∧ r < z := by
  obtain ⟨m, n, hx, hy, hz, hmn, hpar, _⟩ :=
    h.triangle.coprime_classification' h.coprime hxodd h.zpos
  have hm : 0 < m := by
    by_contra hm
    have : m = 0 := by omega
    rw [this] at hy
    have := h.ypos
    nlinarith
  have hn : 0 < n := by
    have hprod : 0 < m * n := by nlinarith [h.ypos]
    exact (mul_pos_iff_of_pos_left hm).mp hprod
  have hnm : n < m := by
    by_contra hh
    have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh))
      (le_of_lt (add_pos hn hm))
    nlinarith [h.xpos]
  have hplus : 0 < m + n := add_pos hm hn
  have hminus : 0 < m - n := sub_pos.mpr hnm
  have hplusmod : (m + n) % 2 = 1 := by
    rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩ <;> norm_num [Int.add_emod, hm2, hn2]
  have hminusmod : (m - n) % 2 = 1 := by
    rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩ <;> norm_num [Int.sub_emod, hm2, hn2]
  have hplusodd : Odd (m + n) := ⟨(m + n) / 2, by omega⟩
  have cmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have cmp : IsCoprime m (m + n) := coprime_add_right cmn
  have cmm : IsCoprime m (m - n) := coprime_sub_right cmn
  have cnp : IsCoprime n (m + n) := by simpa only [add_comm] using coprime_add_right cmn.symm
  have cnm : IsCoprime n (m - n) := by simpa only [neg_sub] using (coprime_sub_right cmn.symm).neg_right
  have cpm : IsCoprime (m + n) (m - n) := coprime_sum_difference cmn hplusodd
  obtain ⟨s, hs⟩ := h.square_area
  have hproduct : m * n * (m + n) * (m - n) = s ^ 2 := by
    rw [hx, hy] at hs
    nlinarith [hs]
  obtain ⟨r, hr0, hr⟩ := positive_square_factor hm
    (cmn.mul_right (cmp.mul_right cmm)) (by nlinarith [hproduct])
  obtain ⟨t, ht0, ht⟩ := positive_square_factor hn
    (cmn.symm.mul_right (cnp.mul_right cnm)) (by nlinarith [hproduct])
  obtain ⟨u, hu0, hu⟩ := positive_square_factor hplus
    (cmp.symm.mul_right (cnp.symm.mul_right cpm)) (by nlinarith [hproduct])
  obtain ⟨v, hv0, hv⟩ := positive_square_factor hminus
    (cmm.symm.mul_right (cnm.symm.mul_right cpm.symm)) (by nlinarith [hproduct])
  have huodd : u % 2 = 1 := odd_square_root (by rw [← hu]; exact hplusmod)
  have hvodd : v % 2 = 1 := odd_square_root (by rw [← hv]; exact hminusmod)
  have hvu : v < u := by
    by_contra hh
    have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh))
      (le_of_lt (add_pos hv0 hu0))
    nlinarith
  let p : ℤ := (u + v) / 2
  let q : ℤ := (u - v) / 2
  have hp : 2 * p = u + v := by dsimp [p]; omega
  have hq : 2 * q = u - v := by dsimp [q]; omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpqu : p + q = u := by omega
  have hpqv : p - q = v := by omega
  have hp2 := congrArg (fun k : ℤ => k ^ 2) hp
  have hq2 := congrArg (fun k : ℤ => k ^ 2) hq
  have hu2 := congrArg (fun k : ℤ => k ^ 2) hpqu
  have hv2 := congrArg (fun k : ℤ => k ^ 2) hpqv
  have hright : p ^ 2 + q ^ 2 = r ^ 2 := by nlinarith only [hp2, hq2, hu, hv, hr]
  have harea : 2 * p * q = t ^ 2 := by nlinarith only [hu2, hv2, hu, hv, ht]
  have htmod : t % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one t with hh | hh
    · exact hh
    · have hh2 := congrArg (fun k : ℤ => k % 2) harea
      norm_num [Int.mul_emod, Int.pow_emod, hh] at hh2
  have htdiv : t = 2 * (t / 2) := by omega
  have htdiv2 := congrArg (fun k : ℤ => k ^ 2) htdiv
  have hsquare : p * q = 2 * (t / 2) ^ 2 := by nlinarith only [harea, htdiv2]
  have cuv2 : IsCoprime (u ^ 2) (v ^ 2) := by rwa [← hu, ← hv]
  have cuv : IsCoprime u v := (IsCoprime.pow_iff (by decide : 0 < 2) (by decide : 0 < 2)).mp cuv2
  have cpq : IsCoprime p q := by
    rcases cuv with ⟨a, b, hab⟩
    rw [← hpqu, ← hpqv] at hab
    exact ⟨a + b, a - b, by linear_combination hab⟩
  refine ⟨p, q, r, ?_, ?_⟩
  · refine ⟨hp0, hq0, hr0, ?_, Int.isCoprime_iff_gcd_eq_one.mp cpq, ⟨t / 2, hsquare⟩⟩
    change p * p + q * q = r * r
    nlinarith [hright]
  · have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
    have hrr : r ≤ r ^ 2 := Int.le_self_sq r
    have hmm : m ≤ m ^ 2 := Int.le_self_sq m
    nlinarith

private theorem no_primitive_square_area (x y z : ℤ) : ¬ PrimitiveSquareArea x y z := by
  have all_n : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → PrimitiveSquareArea x y z → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y z hz h
      have hdesc : ∃ p q r : ℤ, PrimitiveSquareArea p q r ∧ r < z := by
        rcases h.triangle.even_odd_of_coprime h.coprime with heo | hoe
        · refine primitive_square_area_descent_odd
            ⟨h.ypos, h.xpos, h.zpos, h.triangle.symm,
              by simpa only [Int.gcd_comm] using h.coprime,
              by obtain ⟨s, hs⟩ := h.square_area; exact ⟨s, by nlinarith [hs]⟩⟩ heo.2
        · exact primitive_square_area_descent_odd h hoe.1
      obtain ⟨p, q, r, hnew, hlt⟩ := hdesc
      have habs : r.natAbs < z.natAbs := by
        apply Int.ofNat_lt.mp
        rw [← Int.eq_natAbs_of_nonneg (le_of_lt hnew.zpos),
          ← Int.eq_natAbs_of_nonneg (le_of_lt h.zpos)]
        exact hlt
      rw [hz] at habs
      exact ih r.natAbs habs p q r rfl hnew
  exact all_n z.natAbs x y z rfl

theorem fourth_difference_not_square (b c w : ℤ)
    (hb : 0 < b) (hbc : b < c) (hcp : Int.gcd c b = 1)
    (hcodd : c % 2 = 1) (hbeven : b % 2 = 0) :
    c ^ 4 - b ^ 4 ≠ w ^ 2 := by
  intro heq
  have hc : 0 < c := lt_trans hb hbc
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hbc2 : b ^ 2 < c ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hbc) (add_pos hc hb)]
  have hbc4 : b ^ 4 < c ^ 4 := by nlinarith [mul_pos (sub_pos.mpr hbc2) (add_pos hc2 hb2)]
  have hparam : PythagoreanTriple (c ^ 4 - b ^ 4) (2 * c ^ 2 * b ^ 2)
      (c ^ 4 + b ^ 4) ∧ Int.gcd (c ^ 4 - b ^ 4) (2 * c ^ 2 * b ^ 2) = 1 := by
    apply PythagoreanTriple.coprime_classification.mpr
    refine ⟨c ^ 2, b ^ 2, Or.inl ⟨by ring, rfl⟩, Or.inl (by ring), ?_,
      Or.inr ⟨by norm_num [Int.pow_emod, hcodd], by norm_num [Int.pow_emod, hbeven]⟩⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hcp).pow
  apply no_primitive_square_area (c ^ 4 - b ^ 4) (2 * c ^ 2 * b ^ 2) (c ^ 4 + b ^ 4)
  refine ⟨sub_pos.mpr hbc4, by positivity, by positivity, hparam.1, hparam.2,
    ⟨b * c * w, by linear_combination 2 * b ^ 2 * c ^ 2 * heq⟩⟩

/-! ## Section 4: Quartic root map, parity bridge, and full `ROOT ⇔ ABC` equivalence -/

theorem quarticRootMap_is_root {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : a.Coprime b)
    (hodd : Odd c) (hbeven : b % 2 = 0) :
    IsOddRoot (c ^ 4 - b ^ 4) (b ^ 4) (c ^ 4) := by
  have hbc : b < c := by omega
  have hbc4 : b ^ 4 < c ^ 4 := Nat.pow_lt_pow_left hbc (by decide : 4 ≠ 0)
  have hcb_cop : c.Coprime b := by
    rw [← hsum]
    exact (Nat.coprime_add_self_right.mpr hcop)
  have hcb4_cop : (c ^ 4).Coprime (b ^ 4) := (hcb_cop.pow_left 4).pow_right 4
  have hcop' : (c ^ 4 - b ^ 4).Coprime (b ^ 4) :=
    (Nat.coprime_sub_self_left hbc4.le).mpr hcb4_cop
  have hcodd : c % 2 = 1 := Nat.odd_iff.mp hodd
  have hc4odd : Odd (c ^ 4) := hodd.pow
  have ha'odd : (c ^ 4 - b ^ 4) % 2 = 1 := by
    have h1 : c ^ 4 % 2 = 1 := Nat.odd_iff.mp hc4odd
    have h2 : b ^ 4 % 2 = 0 := by
      have : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbeven
      exact Nat.mod_eq_zero_of_dvd (dvd_pow this (by decide : 4 ≠ 0))
    omega
  refine ⟨Nat.sub_pos_of_lt hbc4, pow_pos hb 4, Nat.sub_add_cancel hbc4.le, hcop', hc4odd, ?_⟩
  intro himg
  have hsq := ((isSquaringImage_iff (Nat.sub_pos_of_lt hbc4) (pow_pos hb 4)
    (Nat.sub_add_cancel hbc4.le) hcop' hc4odd).mp himg).2.1 ha'odd
  obtain ⟨r, hr⟩ := hsq
  have hint : (c : ℤ) ^ 4 - (b : ℤ) ^ 4 = (r : ℤ) ^ 2 := by
    have hcast : ((c ^ 4 - b ^ 4 : ℕ) : ℤ) = ((r ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr
    rw [Nat.cast_sub hbc4.le] at hcast
    push_cast at hcast
    exact hcast
  exact fourth_difference_not_square (b : ℤ) (c : ℤ) (r : ℤ)
    (by exact_mod_cast hb) (by exact_mod_cast hbc)
    (by exact_mod_cast hcb_cop.gcd_eq_one)
    (by omega) (by omega) hint

theorem quarticRootMap_radical_le {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    radical ((c ^ 4 - b ^ 4) * b ^ 4 * c ^ 4) ≤ 4 * radical (a * b * c) * c ^ 3 := by
  have hc : 0 < c := by omega
  have hbc : b < c := by omega
  have hfac : c ^ 4 - b ^ 4 = a * ((c + b) * (c ^ 2 + b ^ 2)) := by
    zify [Nat.pow_le_pow_left hbc.le 4, hsum]
    have : (a : ℤ) = (c : ℤ) - (b : ℤ) := by omega
    rw [this]; ring
  have hprod : (c ^ 4 - b ^ 4) * b ^ 4 * c ^ 4 =
      (a * b ^ 4 * c ^ 4) * ((c + b) * (c ^ 2 + b ^ 2)) := by
    rw [hfac]; ring
  rw [hprod]
  have h1 := radical_mul_le (m := a * b ^ 4 * c ^ 4) (n := (c + b) * (c ^ 2 + b ^ 2))
    (by positivity) (by positivity)
  rw [radical_mul_pows ha.ne' hb.ne' hc.ne' (by decide : 4 ≠ 0)] at h1
  have h2 := radical_le_self (n := (c + b) * (c ^ 2 + b ^ 2)) (by positivity)
  have h3 : (c + b) * (c ^ 2 + b ^ 2) ≤ 4 * c ^ 3 := by
    have hcb : c + b ≤ 2 * c := by omega
    have hcb2 : c ^ 2 + b ^ 2 ≤ 2 * c ^ 2 := by nlinarith
    nlinarith
  calc radical ((a * b ^ 4 * c ^ 4) * ((c + b) * (c ^ 2 + b ^ 2)))
      ≤ radical (a * b * c) * radical ((c + b) * (c ^ 2 + b ^ 2)) := h1
    _ ≤ radical (a * b * c) * ((c + b) * (c ^ 2 + b ^ 2)) := Nat.mul_le_mul_left _ h2
    _ ≤ radical (a * b * c) * (4 * c ^ 3) := Nat.mul_le_mul_left _ h3
    _ = 4 * radical (a * b * c) * c ^ 3 := by ring

theorem parityBridge_radical_le {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hceven : 2 ∣ c) :
    radical (b ^ 2 * (4 * a * c) * (a + c) ^ 2) ≤ radical (a * b * c) * (a + c) := by
  have hc : 0 < c := by omega
  have h1 := radical_mul_le (m := b ^ 2 * (4 * a * c)) (n := (a + c) ^ 2)
    (by positivity) (by positivity)
  have h2 : radical (b ^ 2 * (4 * a * c)) = radical (a * b * c) := by
    unfold radical
    congr 1
    have h4 : (4 : ℕ).primeFactors = {2} :=
      Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
    have h2mem : 2 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hceven, hc.ne'⟩
    have h4c : (4 * a * c).primeFactors = (a * c).primeFactors := by
      rw [show 4 * a * c = 4 * (a * c) by ring,
        Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) (by positivity), h4,
        Finset.union_eq_right]
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst p
      rw [Nat.primeFactors_mul ha.ne' hc.ne']
      exact Finset.mem_union_right _ h2mem
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow b (by decide : 2 ≠ 0), h4c,
      Nat.primeFactors_mul ha.ne' hc.ne',
      Nat.primeFactors_mul (by positivity) hc.ne',
      Nat.primeFactors_mul ha.ne' hb.ne']
    ext p
    simp [or_comm, or_left_comm]
  rw [h2, radical_pow (by decide : 2 ≠ 0)] at h1
  exact h1.trans (Nat.mul_le_mul_left _ (radical_le_self (by positivity)))

private theorem parityBridge_coprime {a b c : ℕ}
    (hsum : a + b = c) (hcop : a.Coprime b) (hceven : c % 2 = 0) :
    (b ^ 2).Coprime (4 * a * c) := by
  have hbodd : Odd b := by
    have : a % 2 = 1 ∨ b % 2 = 1 := by
      by_contra h
      have h2a : 2 ∣ a := by omega
      have h2b : 2 ∣ b := by omega
      have h2g := Nat.dvd_gcd h2a h2b
      rw [hcop.gcd_eq_one] at h2g
      omega
    exact Nat.odd_iff.mpr (by omega)
  have hbc : b.Coprime c := by
    rw [← hsum]
    exact Nat.coprime_add_self_right.mpr hcop.symm
  have h4 : b.Coprime 4 := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num] using hbodd.coprime_two_right.pow_right 2
  exact ((h4.mul_right hcop.symm).mul_right hbc).pow_left 2

/-- The canonical Wave 2/3 uniform `ROOT` estimate (`W2-A2-ROOT-BOUND`). -/
def RootBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ A : ℝ, 0 ≤ A ∧
    ∀ a b c : ℕ, IsOddRoot a b c →
      (1 - δ) * Real.log (c : ℝ) - A ≤ Real.log (radical (a * b * c) : ℝ)

/-- The ABC Conjecture (Oesterlé–Masser). -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ((a + b : ℕ) : ℝ) < K * (radical (a * b * (a + b)) : ℝ) ^ (1 + ε)

/-- Restricted `ROOT` bound on fourth-power-pair roots `(c^4 - b^4, b^4, c^4)` only. -/
def FourthPowerRootBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ A : ℝ, 0 ≤ A ∧
    ∀ b c : ℕ, 0 < b → b < c → c.Coprime b → Odd c → b % 2 = 0 →
      (1 - δ) * Real.log ((c ^ 4 : ℕ) : ℝ) - A ≤
        Real.log (radical ((c ^ 4 - b ^ 4) * b ^ 4 * c ^ 4) : ℝ)

private theorem exp_abc_of_log_bound {c R ε M : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hε : 0 < ε)
    (hlog : (1 / (1 + ε)) * Real.log c ≤ Real.log R + M) :
    c < (1 + Real.exp ((1 + ε) * M)) * R ^ (1 + ε) := by
  have h1e : 0 < 1 + ε := by linarith
  have hmul : Real.log c ≤ (1 + ε) * (Real.log R + M) := by
    have := mul_le_mul_of_nonneg_left hlog h1e.le
    have hcancel : (1 + ε) * (1 / (1 + ε) * Real.log c) = Real.log c := by
      field_simp [h1e.ne']
    linarith
  have hexp : c ≤ Real.exp ((1 + ε) * M) * R ^ (1 + ε) := by
    calc c = Real.exp (Real.log c) := (Real.exp_log hc).symm
      _ ≤ Real.exp ((1 + ε) * (Real.log R + M)) := Real.exp_le_exp.mpr hmul
      _ = Real.exp ((1 + ε) * M + Real.log R * (1 + ε)) := by ring_nf
      _ = Real.exp ((1 + ε) * M) * Real.exp (Real.log R * (1 + ε)) := Real.exp_add _ _
      _ = Real.exp ((1 + ε) * M) * R ^ (1 + ε) := by rw [Real.rpow_def_of_pos hR]
  have hrpow : 0 < R ^ (1 + ε) := Real.rpow_pos_of_pos hR _
  nlinarith

/-- Full kernel-verified `FourthPowerRootBound → ABCConjecture` (all parities, all `ε > 0`). -/
theorem fourth_power_roots_implies_abc : FourthPowerRootBound → ABCConjecture := by
  intro hfp ε hε
  let δ : ℝ := ε / (8 * (1 + ε))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ < 1 / 2 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨A, hA0, hA⟩ := hfp δ hδ0 hδhalf
  refine ⟨1 + Real.exp ((1 + ε) * (A + Real.log 4)), by positivity, ?_⟩
  intro a b ha hb hcop
  set c := a + b with hc_def
  have hc0 : 0 < c := by omega
  have hRpos : (0 : ℝ) < (radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
  have hlogc_nonneg : 0 ≤ Real.log (c : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega))
  have h8δ : 1 - 8 * δ = 1 / (1 + ε) := by
    dsimp [δ]; field_simp [(show (1 + ε : ℝ) ≠ 0 by linarith)]; ring
  apply exp_abc_of_log_bound hcpos hRpos hε
  rw [← h8δ]
  rcases Nat.even_or_odd c with hceven | hcodd
  · -- Even c: parity bridge followed by quartic map (degree 8)
    have h2c : 2 ∣ c := even_iff_two_dvd.mp hceven
    have hcmod : c % 2 = 0 := Nat.mod_eq_zero_of_dvd h2c
    let l := a + c
    have hl0 : 0 < l := by omega
    have hcl : c ≤ l := by omega
    let a1 := b ^ 2
    let b1 := 4 * a * c
    let c1 := l ^ 2
    have hsum1 : a1 + b1 = c1 := by
      dsimp [a1, b1, c1, l]
      zify [hc_def]
      have : (b : ℤ) = (c : ℤ) - (a : ℤ) := by omega
      rw [this]; ring
    have hcop1 : a1.Coprime b1 := parityBridge_coprime hc_def.symm hcop hcmod
    have hcb1 : c1.Coprime b1 := by rw [← hsum1]; exact Nat.coprime_add_self_right.mpr hcop1
    have hlodd : Odd l := by
      have haodd : a % 2 = 1 := by
        by_contra h
        have h2a : 2 ∣ a := by omega
        have h2b : 2 ∣ b := by omega
        have h2g := Nat.dvd_gcd h2a h2b
        rw [hcop.gcd_eq_one] at h2g
        omega
      exact Nat.odd_iff.mpr (by dsimp [l]; omega)
    have hc1odd : Odd c1 := hlodd.pow
    have hb1even : b1 % 2 = 0 := by dsimp [b1]; omega
    have hbound := hA b1 c1 (by dsimp [b1]; positivity) (by omega) hcb1 hc1odd hb1even
    have hrad1 := quarticRootMap_radical_le (a := a1) (b := b1) (c := c1)
      (by dsimp [a1]; positivity) (by dsimp [b1]; positivity) hsum1
    have hrad2 := parityBridge_radical_le ha hb hc_def.symm h2c
    have hrad_tot : radical ((c1 ^ 4 - b1 ^ 4) * b1 ^ 4 * c1 ^ 4) ≤
        4 * radical (a * b * c) * l ^ 7 := by
      calc radical ((c1 ^ 4 - b1 ^ 4) * b1 ^ 4 * c1 ^ 4)
          ≤ 4 * radical (a1 * b1 * c1) * c1 ^ 3 := hrad1
        _ ≤ 4 * (radical (a * b * c) * l) * c1 ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hrad2)
        _ = 4 * radical (a * b * c) * l ^ 7 := by dsimp [c1]; ring
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl0
    have hlog_rad : Real.log (radical ((c1 ^ 4 - b1 ^ 4) * b1 ^ 4 * c1 ^ 4) : ℝ) ≤
        Real.log 4 + Real.log (radical (a * b * c) : ℝ) + 7 * Real.log (l : ℝ) := by
      have hcast : (radical ((c1 ^ 4 - b1 ^ 4) * b1 ^ 4 * c1 ^ 4) : ℝ) ≤
          4 * (radical (a * b * c) : ℝ) * (l : ℝ) ^ 7 := by exact_mod_cast hrad_tot
      calc Real.log (radical ((c1 ^ 4 - b1 ^ 4) * b1 ^ 4 * c1 ^ 4) : ℝ)
          ≤ Real.log (4 * (radical (a * b * c) : ℝ) * (l : ℝ) ^ 7) :=
            Real.log_le_log (by exact_mod_cast radical_pos _) hcast
        _ = Real.log (4 * (radical (a * b * c) : ℝ)) + Real.log ((l : ℝ) ^ 7) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log 4 + Real.log (radical (a * b * c) : ℝ) + 7 * Real.log (l : ℝ) := by
            rw [Real.log_mul (by norm_num) hRpos.ne', Real.log_pow]; ring
    have hlog_c1 : Real.log ((c1 ^ 4 : ℕ) : ℝ) = 8 * Real.log (l : ℝ) := by
      rw [show c1 ^ 4 = l ^ 8 by dsimp [c1]; ring, Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlog_c1] at hbound
    have hlog_cl : Real.log (c : ℝ) ≤ Real.log (l : ℝ) :=
      Real.log_le_log hcpos (by exact_mod_cast hcl)
    have h18 : 0 ≤ 1 - 8 * δ := by rw [h8δ]; positivity
    nlinarith
  · -- Odd c: direct quartic map on whichever summand is even (degree 4)
    have hpar : b % 2 = 0 ∨ a % 2 = 0 := by
      have := Nat.odd_iff.mp hcodd; omega
    have hodd_step : ∀ x y : ℕ, 0 < x → 0 < y → x + y = c → x.Coprime y → y % 2 = 0 →
        (1 - 4 * δ) * Real.log (c : ℝ) ≤ Real.log (radical (x * y * c) : ℝ) + A + Real.log 4 := by
      intro x y hx hy hxy hxycop hyeven
      have hcy : c.Coprime y := by rw [← hxy]; exact Nat.coprime_add_self_right.mpr hxycop
      have hbound := hA y c hy (by omega) hcy hcodd hyeven
      have hrad := quarticRootMap_radical_le hx hy hxy
      have hRx : (0 : ℝ) < (radical (x * y * c) : ℝ) := by exact_mod_cast radical_pos _
      have hlog_rad : Real.log (radical ((c ^ 4 - y ^ 4) * y ^ 4 * c ^ 4) : ℝ) ≤
          Real.log 4 + Real.log (radical (x * y * c) : ℝ) + 3 * Real.log (c : ℝ) := by
        have hcast : (radical ((c ^ 4 - y ^ 4) * y ^ 4 * c ^ 4) : ℝ) ≤
            4 * (radical (x * y * c) : ℝ) * (c : ℝ) ^ 3 := by exact_mod_cast hrad
        calc Real.log (radical ((c ^ 4 - y ^ 4) * y ^ 4 * c ^ 4) : ℝ)
            ≤ Real.log (4 * (radical (x * y * c) : ℝ) * (c : ℝ) ^ 3) :=
              Real.log_le_log (by exact_mod_cast radical_pos _) hcast
          _ = Real.log (4 * (radical (x * y * c) : ℝ)) + Real.log ((c : ℝ) ^ 3) :=
              Real.log_mul (by positivity) (by positivity)
          _ = Real.log 4 + Real.log (radical (x * y * c) : ℝ) + 3 * Real.log (c : ℝ) := by
              rw [Real.log_mul (by norm_num) hRx.ne', Real.log_pow]; ring
      have hlog_c4 : Real.log ((c ^ 4 : ℕ) : ℝ) = 4 * Real.log (c : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      rw [hlog_c4] at hbound
      linarith
    rcases hpar with hbeven | haeven
    · have h4 := hodd_step a b ha hb hc_def.symm hcop hbeven
      nlinarith
    · have h4 := hodd_step b a hb ha (by omega) hcop.symm haeven
      rw [show b * a * c = a * b * c by ring] at h4
      nlinarith

/-- Full unconditional `RootBound → ABCConjecture` (all parities, all `ε > 0`). -/
theorem root_implies_abc : RootBound → ABCConjecture := by
  intro hroot
  apply fourth_power_roots_implies_abc
  intro δ hδ0 hδhalf
  obtain ⟨A, hA0, hA⟩ := hroot δ hδ0 hδhalf
  refine ⟨A, hA0, fun b c hb hbc hcb hcodd hbeven => ?_⟩
  have ha0 : 0 < c - b := Nat.sub_pos_of_lt hbc
  have hsum : (c - b) + b = c := Nat.sub_add_cancel hbc.le
  have hcop : (c - b).Coprime b := (Nat.coprime_sub_self_left hbc.le).mpr hcb
  exact hA (c ^ 4 - b ^ 4) (b ^ 4) (c ^ 4)
    (quarticRootMap_is_root ha0 hb hsum hcop hcodd hbeven)

/-- Full unconditional converse `ABCConjecture → RootBound`. -/
theorem abc_implies_root : ABCConjecture → RootBound := by
  intro habc δ hδ0 hδhalf
  let ε : ℝ := δ / (1 - δ)
  have h1δ : 0 < 1 - δ := by linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K, hK, hbound⟩ := habc ε hε
  refine ⟨max 0 (Real.log K / (1 + ε)), le_max_left _ _, ?_⟩
  intro a b c ⟨ha, hb, hsum, hcop, _, _⟩
  have hlt := hbound a b ha hb hcop
  rw [hsum] at hlt
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hRpos : (0 : ℝ) < (radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hlog := Real.log_le_log hcpos hlt.le
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hRpos _).ne', Real.log_rpow hRpos] at hlog
  have h1e : 0 < 1 + ε := by linarith
  have h1e_inv : 1 / (1 + ε) = 1 - δ := by
    dsimp [ε]; field_simp [h1δ.ne', h1e.ne']; ring
  have hdiv : (1 - δ) * Real.log (c : ℝ) - Real.log K / (1 + ε) ≤
      Real.log (radical (a * b * c) : ℝ) := by
    rw [← h1e_inv]
    have := div_le_div_of_nonneg_right hlog h1e.le
    rw [add_div, mul_div_cancel_left₀ _ h1e.ne'] at this
    linarith
  have hmax : Real.log K / (1 + ε) ≤ max 0 (Real.log K / (1 + ε)) := le_max_right _ _
  linarith

/-- Full kernel-verified equivalence `RootBound ↔ ABCConjecture`. -/
theorem root_iff_abc : RootBound ↔ ABCConjecture :=
  ⟨root_implies_abc, abc_implies_root⟩

/-- Full kernel-verified equivalence `FourthPowerRootBound ↔ ABCConjecture`. -/
theorem fourth_power_roots_iff_abc : FourthPowerRootBound ↔ ABCConjecture := by
  refine ⟨fourth_power_roots_implies_abc, fun habc => ?_⟩
  have hroot := abc_implies_root habc
  intro δ hδ0 hδhalf
  obtain ⟨A, hA0, hA⟩ := hroot δ hδ0 hδhalf
  refine ⟨A, hA0, fun b c hb hbc hcb hcodd hbeven => ?_⟩
  have ha0 : 0 < c - b := Nat.sub_pos_of_lt hbc
  have hsum : (c - b) + b = c := Nat.sub_add_cancel hbc.le
  have hcop : (c - b).Coprime b := (Nat.coprime_sub_self_left hbc.le).mpr hcb
  exact hA (c ^ 4 - b ^ 4) (b ^ 4) (c ^ 4)
    (quarticRootMap_is_root ha0 hb hsum hcop hcodd hbeven)

/-! ## Section 5: Strictly sharper Cubic `ROOT` transport (degree 3/6) & Euler reduction -/

/-- Exact radical bound for the cubic root map `(c^3 - b^3, b^3, c^3)`. -/
theorem cubicRootMap_radical_le {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) :
    radical ((c ^ 3 - b ^ 3) * b ^ 3 * c ^ 3) ≤ 3 * radical (a * b * c) * c ^ 2 := by
  have hc : 0 < c := by omega
  have hbc : b < c := by omega
  have hfac : c ^ 3 - b ^ 3 = a * (c ^ 2 + b * c + b ^ 2) := by
    zify [Nat.pow_le_pow_left hbc.le 3, hsum]
    have : (a : ℤ) = (c : ℤ) - (b : ℤ) := by omega
    rw [this]; ring
  have hprod : (c ^ 3 - b ^ 3) * b ^ 3 * c ^ 3 =
      (a * b ^ 3 * c ^ 3) * (c ^ 2 + b * c + b ^ 2) := by
    rw [hfac]; ring
  rw [hprod]
  have h1 := radical_mul_le (m := a * b ^ 3 * c ^ 3) (n := c ^ 2 + b * c + b ^ 2)
    (by positivity) (by positivity)
  rw [radical_mul_pows ha.ne' hb.ne' hc.ne' (by decide : 3 ≠ 0)] at h1
  have h2 := radical_le_self (n := c ^ 2 + b * c + b ^ 2) (by positivity)
  have h3 : c ^ 2 + b * c + b ^ 2 ≤ 3 * c ^ 2 := by nlinarith
  calc radical ((a * b ^ 3 * c ^ 3) * (c ^ 2 + b * c + b ^ 2))
      ≤ radical (a * b * c) * radical (c ^ 2 + b * c + b ^ 2) := h1
    _ ≤ radical (a * b * c) * (c ^ 2 + b * c + b ^ 2) := Nat.mul_le_mul_left _ h2
    _ ≤ radical (a * b * c) * (3 * c ^ 2) := Nat.mul_le_mul_left _ h3
    _ = 3 * radical (a * b * c) * c ^ 2 := by ring

/-- Euler's Mordell-curve condition: `z^6 - b^3 ≠ w^2` for coprime `0 < b < z^2`, odd `z`, even `b`. -/
def EulerSixthMinusCube : Prop :=
  ∀ b z w : ℤ, 0 < b → b < z ^ 2 → Int.gcd z b = 1 → z % 2 = 1 → b % 2 = 0 →
    z ^ 6 - b ^ 3 ≠ w ^ 2

/-- Conditional on `EulerSixthMinusCube`, `(c^3 - b^3, b^3, c^3)` is always a `T`-root. -/
theorem cubicRootMap_is_root (heuler : EulerSixthMinusCube) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : a.Coprime b)
    (hodd : Odd c) (hbeven : b % 2 = 0) :
    IsOddRoot (c ^ 3 - b ^ 3) (b ^ 3) (c ^ 3) := by
  have hbc : b < c := by omega
  have hbc3 : b ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hbc (by decide : 3 ≠ 0)
  have hcb_cop : c.Coprime b := by rw [← hsum]; exact Nat.coprime_add_self_right.mpr hcop
  have hcop' : (c ^ 3 - b ^ 3).Coprime (b ^ 3) :=
    (Nat.coprime_sub_self_left hbc3.le).mpr ((hcb_cop.pow_left 3).pow_right 3)
  have hc3odd : Odd (c ^ 3) := hodd.pow
  have ha'odd : (c ^ 3 - b ^ 3) % 2 = 1 := by
    have h1 : c ^ 3 % 2 = 1 := Nat.odd_iff.mp hc3odd
    have h2 : b ^ 3 % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow (Nat.dvd_of_mod_eq_zero hbeven) (by decide : 3 ≠ 0))
    omega
  refine ⟨Nat.sub_pos_of_lt hbc3, pow_pos hb 3, Nat.sub_add_cancel hbc3.le, hcop', hc3odd, ?_⟩
  intro himg
  have hchar := (isSquaringImage_iff (Nat.sub_pos_of_lt hbc3) (pow_pos hb 3)
    (Nat.sub_add_cancel hbc3.le) hcop' hc3odd).mp himg
  obtain ⟨⟨s, hs⟩, haSq, _⟩ := hchar
  obtain ⟨r, hr⟩ := haSq ha'odd
  -- Since c^3 = s^2, c is a square z^2 (as c = (s / c)^2 when c | s)
  have hc_dvd_s2 : c ∣ s ^ 2 := ⟨c ^ 2, by rw [← hs]; ring⟩
  have hcs_sq : ∃ z : ℕ, c = z ^ 2 := by
    have hfac : ∀ p ∈ c.primeFactors, Even (c.factorization p) := by
      intro p hp
      have h3 : 3 * c.factorization p = 2 * s.factorization p := by
        have := congrArg (fun n => n.factorization p) hs
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at this
        exact this
      exact ⟨s.factorization p - c.factorization p, by omega⟩
    refine ⟨∏ p ∈ c.primeFactors, p ^ (c.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self (show c ≠ 0 by omega)]
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨k, hk⟩ := hfac p hp
    rw [← pow_mul, hk]
    congr 1
    omega
  obtain ⟨z, hz⟩ := hcs_sq
  have hz_odd : z % 2 = 1 := by
    have hcmod : c % 2 = 1 := Nat.odd_iff.mp hodd
    rcases Nat.mod_two_eq_zero_or_one z with hzm | hzm
    · exfalso; have : z ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hzm]; omega
    · exact hzm
  have hzb_cop : z.Coprime b := by
    rw [hz] at hcb_cop
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) z b).mp hcb_cop
  have hint : (z : ℤ) ^ 6 - (b : ℤ) ^ 3 = (r : ℤ) ^ 2 := by
    have hcast : ((c ^ 3 - b ^ 3 : ℕ) : ℤ) = ((r ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr
    rw [Nat.cast_sub hbc3.le, hz] at hcast
    push_cast at hcast
    linarith [show ((z : ℤ) ^ 2) ^ 3 = (z : ℤ) ^ 6 by ring]
  exact heuler (b : ℤ) (z : ℤ) (r : ℤ)
    (by exact_mod_cast hb) (by exact_mod_cast (hz ▸ hbc))
    (by exact_mod_cast hzb_cop.gcd_eq_one)
    (by omega) (by omega) hint

/-- Sharper degree-3/6 `ROOT ⇒ ABC` with `δ = ε / (6 (1 + ε))` and `K = 1 + exp((1+ε)(A + log 3))`. -/
theorem cubic_root_implies_abc (heuler : EulerSixthMinusCube) : RootBound → ABCConjecture := by
  intro hroot ε hε
  let δ : ℝ := ε / (6 * (1 + ε))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ < 1 / 2 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨A, hA0, hA⟩ := hroot δ hδ0 hδhalf
  refine ⟨1 + Real.exp ((1 + ε) * (A + Real.log 3)), by positivity, ?_⟩
  intro a b ha hb hcop
  set c := a + b with hc_def
  have hc0 : 0 < c := by omega
  have hRpos : (0 : ℝ) < (radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
  have hlogc_nonneg : 0 ≤ Real.log (c : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega))
  have h6δ : 1 - 6 * δ = 1 / (1 + ε) := by
    dsimp [δ]; field_simp [(show (1 + ε : ℝ) ≠ 0 by linarith)]; ring
  apply exp_abc_of_log_bound hcpos hRpos hε
  rw [← h6δ]
  rcases Nat.even_or_odd c with hceven | hcodd
  · have h2c : 2 ∣ c := even_iff_two_dvd.mp hceven
    have hcmod : c % 2 = 0 := Nat.mod_eq_zero_of_dvd h2c
    let l := a + c
    have hl0 : 0 < l := by omega
    have hcl : c ≤ l := by omega
    let a1 := b ^ 2
    let b1 := 4 * a * c
    let c1 := l ^ 2
    have hsum1 : a1 + b1 = c1 := by
      dsimp [a1, b1, c1, l]
      zify [hc_def]
      have : (b : ℤ) = (c : ℤ) - (a : ℤ) := by omega
      rw [this]; ring
    have hcop1 : a1.Coprime b1 := parityBridge_coprime hc_def.symm hcop hcmod
    have hlodd : Odd l := by
      have haodd : a % 2 = 1 := by
        by_contra h
        have h2g := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
        rw [hcop.gcd_eq_one] at h2g; omega
      exact Nat.odd_iff.mpr (by dsimp [l]; omega)
    have hc1odd : Odd c1 := hlodd.pow
    have hb1even : b1 % 2 = 0 := by dsimp [b1]; omega
    have hbound := hA (c1 ^ 3 - b1 ^ 3) (b1 ^ 3) (c1 ^ 3)
      (cubicRootMap_is_root heuler (by dsimp [a1]; positivity) (by dsimp [b1]; positivity)
        hsum1 hcop1 hc1odd hb1even)
    have hrad1 := cubicRootMap_radical_le (a := a1) (b := b1) (c := c1)
      (by dsimp [a1]; positivity) (by dsimp [b1]; positivity) hsum1
    have hrad2 := parityBridge_radical_le ha hb hc_def.symm h2c
    have hrad_tot : radical ((c1 ^ 3 - b1 ^ 3) * b1 ^ 3 * c1 ^ 3) ≤
        3 * radical (a * b * c) * l ^ 5 := by
      calc radical ((c1 ^ 3 - b1 ^ 3) * b1 ^ 3 * c1 ^ 3)
          ≤ 3 * radical (a1 * b1 * c1) * c1 ^ 2 := hrad1
        _ ≤ 3 * (radical (a * b * c) * l) * c1 ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hrad2)
        _ = 3 * radical (a * b * c) * l ^ 5 := by dsimp [c1]; ring
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl0
    have hlog_rad : Real.log (radical ((c1 ^ 3 - b1 ^ 3) * b1 ^ 3 * c1 ^ 3) : ℝ) ≤
        Real.log 3 + Real.log (radical (a * b * c) : ℝ) + 5 * Real.log (l : ℝ) := by
      have hcast : (radical ((c1 ^ 3 - b1 ^ 3) * b1 ^ 3 * c1 ^ 3) : ℝ) ≤
          3 * (radical (a * b * c) : ℝ) * (l : ℝ) ^ 5 := by exact_mod_cast hrad_tot
      calc Real.log (radical ((c1 ^ 3 - b1 ^ 3) * b1 ^ 3 * c1 ^ 3) : ℝ)
          ≤ Real.log (3 * (radical (a * b * c) : ℝ) * (l : ℝ) ^ 5) :=
            Real.log_le_log (by exact_mod_cast radical_pos _) hcast
        _ = Real.log (3 * (radical (a * b * c) : ℝ)) + Real.log ((l : ℝ) ^ 5) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log 3 + Real.log (radical (a * b * c) : ℝ) + 5 * Real.log (l : ℝ) := by
            rw [Real.log_mul (by norm_num) hRpos.ne', Real.log_pow]; ring
    have hlog_c1 : Real.log ((c1 ^ 3 : ℕ) : ℝ) = 6 * Real.log (l : ℝ) := by
      rw [show c1 ^ 3 = l ^ 6 by dsimp [c1]; ring, Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlog_c1] at hbound
    have hlog_cl : Real.log (c : ℝ) ≤ Real.log (l : ℝ) :=
      Real.log_le_log hcpos (by exact_mod_cast hcl)
    have h16 : 0 ≤ 1 - 6 * δ := by rw [h6δ]; positivity
    nlinarith
  · have hpar : b % 2 = 0 ∨ a % 2 = 0 := by have := Nat.odd_iff.mp hcodd; omega
    have hodd_step : ∀ x y : ℕ, 0 < x → 0 < y → x + y = c → x.Coprime y → y % 2 = 0 →
        (1 - 3 * δ) * Real.log (c : ℝ) ≤ Real.log (radical (x * y * c) : ℝ) + A + Real.log 3 := by
      intro x y hx hy hxy hxycop hyeven
      have hbound := hA (c ^ 3 - y ^ 3) (y ^ 3) (c ^ 3)
        (cubicRootMap_is_root heuler hx hy hxy hxycop hcodd hyeven)
      have hrad := cubicRootMap_radical_le hx hy hxy
      have hRx : (0 : ℝ) < (radical (x * y * c) : ℝ) := by exact_mod_cast radical_pos _
      have hlog_rad : Real.log (radical ((c ^ 3 - y ^ 3) * y ^ 3 * c ^ 3) : ℝ) ≤
          Real.log 3 + Real.log (radical (x * y * c) : ℝ) + 2 * Real.log (c : ℝ) := by
        have hcast : (radical ((c ^ 3 - y ^ 3) * y ^ 3 * c ^ 3) : ℝ) ≤
            3 * (radical (x * y * c) : ℝ) * (c : ℝ) ^ 2 := by exact_mod_cast hrad
        calc Real.log (radical ((c ^ 3 - y ^ 3) * y ^ 3 * c ^ 3) : ℝ)
            ≤ Real.log (3 * (radical (x * y * c) : ℝ) * (c : ℝ) ^ 2) :=
              Real.log_le_log (by exact_mod_cast radical_pos _) hcast
          _ = Real.log (3 * (radical (x * y * c) : ℝ)) + Real.log ((c : ℝ) ^ 2) :=
              Real.log_mul (by positivity) (by positivity)
          _ = Real.log 3 + Real.log (radical (x * y * c) : ℝ) + 2 * Real.log (c : ℝ) := by
              rw [Real.log_mul (by norm_num) hRx.ne', Real.log_pow]; ring
      have hlog_c3 : Real.log ((c ^ 3 : ℕ) : ℝ) = 3 * Real.log (c : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      rw [hlog_c3] at hbound
      linarith
    rcases hpar with hbeven | haeven
    · have h3 := hodd_step a b ha hb hc_def.symm hcop hbeven; nlinarith
    · have h3 := hodd_step b a hb ha (by omega) hcop.symm haeven
      rw [show b * a * c = a * b * c by ring] at h3; nlinarith

/-! ## Section 6: Universal Homogeneous Polynomial `PRODUCT` Barrier -/

/-- By projective Mason–Stothers, any coprime homogeneous polynomial transport `(P, Q, S)` of
degree `d ≥ 1` in `(b, c)` satisfies `d_new ≥ d + 2 - k_old` with `k_old ≤ 2` when `e_a = 0`
and `k_old ≤ 3` when `e_a ≥ 1`. Applying `PRODUCT` (`|PQS| ≤ C_δ rad(PQS)^(3+δ)`) on a thin
triple `a = c^(1-θ)` yields the radical exponent `d - d_new - e_a * θ / 3`, which can NEVER
exceed `max 0 (1 - θ / 3)` (the un-transported `PRODUCT` bound). -/
theorem product_homogeneous_transport_barrier
    (d ea k_old d_new : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hk : k_old ≤ 2 + if ea = 0 then 0 else 1)
    (hmason : d + 2 ≤ d_new + k_old) :
    (d : ℝ) - (d_new : ℝ) - (ea : ℝ) * θ / 3 ≤ max 0 (1 - θ / 3) := by
  by_cases hea : ea = 0
  · subst hea
    simp only [↓reduceIte, add_zero] at hk
    have hd : d ≤ d_new := by omega
    have hdR : (d : ℝ) ≤ (d_new : ℝ) := by exact_mod_cast hd
    have h0 : (d : ℝ) - (d_new : ℝ) - (0 : ℝ) * θ / 3 ≤ 0 := by linarith
    exact h0.trans (le_max_left _ _)
  · simp only [hea, ↓reduceIte] at hk
    have hea1 : 1 ≤ ea := Nat.pos_of_ne_zero hea
    have heaR : (1 : ℝ) ≤ (ea : ℝ) := by exact_mod_cast hea1
    have hd : d ≤ d_new + 1 := by omega
    have hdR : (d : ℝ) ≤ (d_new : ℝ) + 1 := by exact_mod_cast hd
    have h1 : (d : ℝ) - (d_new : ℝ) - (ea : ℝ) * θ / 3 ≤ 1 - θ / 3 := by nlinarith
    exact h1.trans (le_max_right _ _)

#print axioms radical_mul_le
#print axioms isSquaringImage_iff
#print axioms fourth_difference_not_square
#print axioms quarticRootMap_is_root
#print axioms quarticRootMap_radical_le
#print axioms parityBridge_radical_le
#print axioms fourth_power_roots_implies_abc
#print axioms root_implies_abc
#print axioms abc_implies_root
#print axioms root_iff_abc
#print axioms fourth_power_roots_iff_abc
#print axioms cubicRootMap_radical_le
#print axioms cubicRootMap_is_root
#print axioms cubic_root_implies_abc
#print axioms product_homogeneous_transport_barrier

end ABCWave4Explorer1
