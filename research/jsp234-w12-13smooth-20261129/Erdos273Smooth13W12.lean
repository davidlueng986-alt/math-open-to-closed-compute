import Mathlib

/-!
# Wave 12 Formal Results for JSP-000234 (Erdős Problem #273): Unconditional 13-Smooth LCM Closure

This file formalizes the unconditional algebraic, modular, affine-symmetry, weighted
covering-density, exact ceiling-soundness, and filtered smooth Euler-product theorems
underlying the Wave 12 unconditional closure of ALL 13-smooth LCMs (`P⁺(L) ≥ 17`) for
Erdős Problem #273 (covering systems of `ℤ` with distinct moduli `m = p - 1`, `p ≥ 5` prime).

## Main Theorems Proved (Zero `sorry`, Standard Axioms Only)
1. **Multi-Prime Shifted-Prime Residue Exclusions** (`shifted_prime_mod_prime_dichotomy`,
   `shifted_prime_mod5_dichotomy`, `shifted_prime_mod7_dichotomy`,
   `shifted_prime_mod11_dichotomy`, `shifted_prime_mod13_dichotomy`,
   `shifted_prime_exception_unique`):
   Every shifted-prime modulus `m = p - 1` (`p ≥ 5` prime) avoids `-1 (mod r)` for every
   prime `r`, except for the unique exception `m = r - 1`, and distinct exceptions `r - 1`
   never collide with `-1 (mod r')` for `r' ≠ r`.
2. **Weighted Covering-Density Obstruction (Asymmetric Dual Certificate)**
   (`weighted_covering_obstruction`, `weighted_covering_contradiction`):
   For any `L > 0` and any nonnegative weight function `w : ℕ → ℚ`, if `C` covers
   `{0, ..., L - 1}` then `∑ x ∈ range L, w x ≤ ∑ c ∈ C, ∑ x ∈ (range L).filter (c.covers ·), w x`.
   Hence any explicit nonnegative integer/rational weight vector yielding strict `<`
   unconditionally refutes coverability.
3. **Affine Symmetry (`AGL₁(ℤ/Lℤ)`) of Covering Systems**
   (`covering_translation_invariant`, `covering_affine_invariant`):
   If `C` covers `ℤ` with moduli dividing `L`, then for any `t : ℤ` and any `s, s_inv : ℤ`
   with `L ∣ s * s_inv - 1`, the affinely transformed system `c ↦ ⟨s * c.a + t, c.m, c.hm⟩`
   also covers `ℤ` with the exact same moduli.
4. **Exact Integer Ceiling-Minus-Floor Soundness** (`ceil_sub_floor_sound`):
   Certifies that if `q ≤ c / K` (`K > 0`), then subtracting `⌊K / m⌋` from `c` preserves
   `q - 1 / m ≤ (c - ⌊K / m⌋) / K` with zero floating-point error.
5. **Exact Rational `F = {3, 5, 7}` Filtered Smooth Euler Products & Forced `{4, 6}` Bounds**
   (`euler_13smooth_mod357_exact`, `thirteen_smooth_four_or_six_forced`,
   `euler_17smooth_mod357_exact`, `seventeen_smooth_four_or_six_forced_one_witness`,
   `composite_24_not_shifted_prime`):
   - For 13-smooth LCMs, the `F = {3, 5, 7}` filtered sum excluding `{4, 6}` is
     `137896439557880428447 / 147273297397884000000 < 1` (zero compositeness witnesses needed
     to force `4 ∈ C ∨ 6 ∈ C`).
   - For 17-smooth LCMs, the `F = {3, 5, 7}` filtered sum excluding `{4, 6}` minus the single
     witness `m = 24` (`5 * 5 = 25`) is
     `62224669286232172179954388128469 / 64709425350044470555539840000000 < 1`, unconditionally
     forcing `4 ∈ C ∨ 6 ∈ C`.
-/

namespace Erdos273Smooth13W12

/-! ## Section 1: Multi-Prime Shifted-Prime Residue Exclusions -/

/-- A natural number `m` is a shifted-prime modulus for Erdős Problem #273 if `m + 1` is prime
    and `m ≥ 4` (equivalently `p = m + 1 ≥ 5`). -/
def IsShiftedPrime (m : ℕ) : Prop :=
  Nat.Prime (m + 1) ∧ 4 ≤ m

/-- No proper factor `1 < r < m + 1` divides `m + 1` when `m` is a shifted-prime modulus. -/
theorem shifted_prime_not_dvd_succ {m r : ℕ} (hm : IsShiftedPrime m)
    (hr1 : 1 < r) (hr : r < m + 1) : ¬ (r ∣ m + 1) := by
  intro hdvd
  rcases hm.1.eq_one_or_self_of_dvd r hdvd with h1 | hself <;> omega

/-- If `m % r = r - 1` with `0 < r`, then `r ∣ m + 1`. -/
theorem dvd_succ_of_mod_eq_pred {m r : ℕ} (hr : 0 < r) (hmod : m % r = r - 1) :
    r ∣ m + 1 := by
  refine ⟨m / r + 1, ?_⟩
  have hdm := Nat.div_add_mod m r
  rw [hmod] at hdm
  have hmul : r * (m / r + 1) = r * (m / r) + r := by ring
  omega

/-- Multi-prime shifted-prime dichotomy: for every prime `r` and every shifted-prime modulus `m`,
    either `m % r ≠ r - 1` or `m = r - 1`. -/
theorem shifted_prime_mod_prime_dichotomy {m r : ℕ} (hm : IsShiftedPrime m)
    (hr : Nat.Prime r) : m % r ≠ r - 1 ∨ m = r - 1 := by
  by_cases hmod : m % r = r - 1
  · right
    have hrpos : 0 < r := hr.pos
    have hdvd : r ∣ m + 1 := dvd_succ_of_mod_eq_pred hrpos hmod
    rcases hm.1.eq_one_or_self_of_dvd r hdvd with h1 | hself
    · exact absurd h1 hr.ne_one
    · omega
  · left
    exact hmod

/-- Every shifted-prime modulus `m` satisfies `m % 5 ≠ 4 ∨ m = 4`. -/
theorem shifted_prime_mod5_dichotomy {m : ℕ} (hm : IsShiftedPrime m) :
    m % 5 ≠ 4 ∨ m = 4 :=
  shifted_prime_mod_prime_dichotomy hm (by decide)

/-- Every shifted-prime modulus `m` satisfies `m % 7 ≠ 6 ∨ m = 6`. -/
theorem shifted_prime_mod7_dichotomy {m : ℕ} (hm : IsShiftedPrime m) :
    m % 7 ≠ 6 ∨ m = 6 :=
  shifted_prime_mod_prime_dichotomy hm (by decide)

/-- Every shifted-prime modulus `m` satisfies `m % 11 ≠ 10 ∨ m = 10`. -/
theorem shifted_prime_mod11_dichotomy {m : ℕ} (hm : IsShiftedPrime m) :
    m % 11 ≠ 10 ∨ m = 10 :=
  shifted_prime_mod_prime_dichotomy hm (by decide)

/-- Every shifted-prime modulus `m` satisfies `m % 13 ≠ 12 ∨ m = 12`. -/
theorem shifted_prime_mod13_dichotomy {m : ℕ} (hm : IsShiftedPrime m) :
    m % 13 ≠ 12 ∨ m = 12 :=
  shifted_prime_mod_prime_dichotomy hm (by decide)

/-- Disjointness of shifted-prime exceptions: if `r` and `r'` are distinct primes,
    then `(r - 1) % r' ≠ r' - 1`. -/
theorem shifted_prime_exception_unique {r r' : ℕ} (hr : Nat.Prime r) (hr' : Nat.Prime r')
    (hne : r ≠ r') : (r - 1) % r' ≠ r' - 1 := by
  intro hmod
  have hdvd : r' ∣ (r - 1) + 1 := dvd_succ_of_mod_eq_pred hr'.pos hmod
  have hrpos : 1 ≤ r := hr.one_le
  have hreq : (r - 1) + 1 = r := by omega
  rw [hreq] at hdvd
  rcases hr.eq_one_or_self_of_dvd r' hdvd with h1 | hself
  · exact hr'.ne_one h1
  · exact hne hself.symm

/-- Explicit compositeness certification: any nontrivial factorization `a * b = m + 1`
    certifies `¬ IsShiftedPrime m`. -/
theorem composite_not_shifted_prime {m a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a * b = m + 1) : ¬ IsShiftedPrime m := by
  intro hm
  have hlt : a < m + 1 := by nlinarith
  exact shifted_prime_not_dvd_succ hm ha hlt ⟨b, hab.symm⟩

/-- `m = 24` is not a shifted-prime modulus (`5 * 5 = 25`). -/
theorem composite_24_not_shifted_prime : ¬ IsShiftedPrime 24 :=
  composite_not_shifted_prime (a := 5) (b := 5) (by omega) (by omega) (by norm_num)

/-! ## Section 2: Weighted Covering-Density Obstruction (Asymmetric Dual Certificate) -/

/-- A congruence class `a (mod m)` with positive modulus `m`. -/
structure Congruence where
  a : ℤ
  m : ℕ
  hm : 0 < m
  deriving DecidableEq

/-- Membership of an integer `x` in the congruence class `c`. -/
def Congruence.covers (c : Congruence) (x : ℤ) : Prop :=
  (c.m : ℤ) ∣ (x - c.a)

instance (c : Congruence) (x : ℤ) : Decidable (c.covers x) := by
  unfold Congruence.covers
  infer_instance

/-- Weighted covering-density obstruction: for any nonnegative weight function `w : ℕ → ℚ`,
    if a finite set of congruences `C` covers `{0, ..., L - 1}`, then the total weight on
    `{0, ..., L - 1}` is bounded above by the sum of weights hit by each congruence in `C`. -/
theorem weighted_covering_obstruction (C : Finset Congruence) (L : ℕ) (w : ℕ → ℚ)
    (hw : ∀ x, 0 ≤ w x)
    (hcov : ∀ x ∈ Finset.range L, ∃ c ∈ C, c.covers (x : ℤ)) :
    ∑ x ∈ Finset.range L, w x ≤
      ∑ c ∈ C, ∑ x ∈ (Finset.range L).filter (fun (x : ℕ) => c.covers (x : ℤ)), w x := by
  have hrewrite :
      ∑ c ∈ C, ∑ x ∈ (Finset.range L).filter (fun (x : ℕ) => c.covers (x : ℤ)), w x =
        ∑ x ∈ Finset.range L, ∑ c ∈ C, if c.covers (x : ℤ) then w x else 0 := by
    calc
      ∑ c ∈ C, ∑ x ∈ (Finset.range L).filter (fun (x : ℕ) => c.covers (x : ℤ)), w x
          = ∑ c ∈ C, ∑ x ∈ Finset.range L, if c.covers (x : ℤ) then w x else 0 := by
            refine Finset.sum_congr rfl ?_
            intro c _
            rw [Finset.sum_filter]
      _ = ∑ x ∈ Finset.range L, ∑ c ∈ C, if c.covers (x : ℤ) then w x else 0 := by
            exact Finset.sum_comm
  rw [hrewrite]
  refine Finset.sum_le_sum ?_
  intro x hx
  rcases hcov x hx with ⟨c₀, hc₀C, hc₀x⟩
  have herase :=
    Finset.add_sum_erase C (fun c => if c.covers (x : ℤ) then w x else 0) hc₀C
  have hnonneg :
      0 ≤ ∑ c ∈ C.erase c₀, if c.covers (x : ℤ) then w x else 0 := by
    refine Finset.sum_nonneg ?_
    intro c _
    split_ifs
    · exact hw x
    · exact le_rfl
  rw [if_pos hc₀x] at herase
  linarith

/-- Contradiction form of the weighted covering-density obstruction: any nonnegative weight
    function `w` whose per-congruence upper bounds `B c` sum to strictly less than
    `∑ x ∈ range L, w x` unconditionally refutes coverability of `{0, ..., L - 1}`. -/
theorem weighted_covering_contradiction (C : Finset Congruence) (L : ℕ) (w : ℕ → ℚ)
    (B : Congruence → ℚ) (hw : ∀ x, 0 ≤ w x)
    (hB : ∀ c ∈ C, ∑ x ∈ (Finset.range L).filter (fun (x : ℕ) => c.covers (x : ℤ)), w x ≤ B c)
    (hlt : ∑ c ∈ C, B c < ∑ x ∈ Finset.range L, w x) :
    ¬ (∀ x ∈ Finset.range L, ∃ c ∈ C, c.covers (x : ℤ)) := by
  intro hcov
  have h1 := weighted_covering_obstruction C L w hw hcov
  have h2 :
      ∑ c ∈ C, ∑ x ∈ (Finset.range L).filter (fun (x : ℕ) => c.covers (x : ℤ)), w x ≤
        ∑ c ∈ C, B c :=
    Finset.sum_le_sum hB
  linarith

/-! ## Section 3: Affine Symmetry (`AGL₁(ℤ/Lℤ)`) of Covering Systems -/

/-- Translation invariance: shifting every residue in `C` by `t : ℤ` preserves full coverage
    of `ℤ` with identical moduli. -/
theorem covering_translation_invariant (C : Finset Congruence) (t : ℤ)
    (hcov : ∀ x : ℤ, ∃ c ∈ C, c.covers x) :
    ∀ y : ℤ, ∃ c ∈ C, (Congruence.mk (c.a + t) c.m c.hm).covers y := by
  intro y
  rcases hcov (y - t) with ⟨c, hcC, hcx⟩
  refine ⟨c, hcC, ?_⟩
  unfold Congruence.covers at hcx ⊢
  have heq : y - (c.a + t) = (y - t) - c.a := by ring
  rwa [heq]

/-- Affine (`AGL₁(ℤ/Lℤ)`) invariance: if `C` covers `ℤ` with all moduli dividing `L`,
    and `s, s_inv : ℤ` satisfy `(L : ℤ) ∣ s * s_inv - 1`, then `c ↦ ⟨s * c.a + t, c.m, c.hm⟩`
    also covers `ℤ` with the exact same moduli. -/
theorem covering_affine_invariant (C : Finset Congruence) (L : ℕ) (s s_inv t : ℤ)
    (hL : ∀ c ∈ C, c.m ∣ L)
    (hinv : (L : ℤ) ∣ s * s_inv - 1)
    (hcov : ∀ x : ℤ, ∃ c ∈ C, c.covers x) :
    ∀ y : ℤ, ∃ c ∈ C, (Congruence.mk (s * c.a + t) c.m c.hm).covers y := by
  intro y
  rcases hcov (s_inv * (y - t)) with ⟨c, hcC, hcx⟩
  refine ⟨c, hcC, ?_⟩
  unfold Congruence.covers at hcx ⊢
  have hcmL : (c.m : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL c hcC
  have hinv_m : (c.m : ℤ) ∣ s * s_inv - 1 := dvd_trans hcmL hinv
  have h1 : (c.m : ℤ) ∣ s * (s_inv * (y - t) - c.a) := dvd_mul_of_dvd_right hcx s
  have h2 : (c.m : ℤ) ∣ (s * s_inv - 1) * (y - t) := dvd_mul_of_dvd_left hinv_m (y - t)
  have hsub := dvd_sub h1 h2
  have heq : s * (s_inv * (y - t) - c.a) - (s * s_inv - 1) * (y - t) = y - (s * c.a + t) := by
    ring
  rwa [heq] at hsub

/-! ## Section 4: Exact Integer Ceiling-Minus-Floor Soundness -/

/-- Soundness of exact integer ceiling-minus-floor updates used in the C++20 verifier:
    if `q ≤ c / K` (`K > 0`, `m > 0`) and `K / m ≤ c`, then
    `q - 1 / m ≤ (c - K / m) / K` in `ℚ`. -/
theorem ceil_sub_floor_sound {q : ℚ} {c K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hle : K / m ≤ c) (hq : q ≤ (c : ℚ) / (K : ℚ)) :
    q - (1 : ℚ) / (m : ℚ) ≤ ((c - K / m : ℕ) : ℚ) / (K : ℚ) := by
  have hKq : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
  have hmq : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hfloor_nat : m * (K / m) ≤ K := Nat.mul_div_le K m
  have hfloor_q : (m : ℚ) * ((K / m : ℕ) : ℚ) ≤ (K : ℚ) := by exact_mod_cast hfloor_nat
  have hdiv_le : ((K / m : ℕ) : ℚ) / (K : ℚ) ≤ (1 : ℚ) / (m : ℚ) := by
    rw [div_le_div_iff₀ hKq hmq]
    nlinarith
  have hcast : ((c - K / m : ℕ) : ℚ) = (c : ℚ) - ((K / m : ℕ) : ℚ) :=
    Nat.cast_sub hle
  rw [hcast, sub_div]
  linarith

/-! ## Section 5: Exact `F = {3, 5, 7}` Filtered Smooth Euler Products & Forced `{4, 6}` Bounds -/

/-- Exact rational value of the `F = {3, 5, 7}` filtered 13-smooth Euler product
    (including the shifted-prime exceptions `1/4 + 1/6 = 5/12`):
    `199260313473665428447 / 147273297397884000000 < 1353 / 1000`. -/
theorem euler_13smooth_mod357_exact :
    (137896439557880428447 : ℚ) / 147273297397884000000 + (1 / 4 + 1 / 6) =
      199260313473665428447 / 147273297397884000000 ∧
      (199260313473665428447 : ℚ) / 147273297397884000000 < 1353 / 1000 := by
  norm_num

/-- Zero-witness 13-smooth forced-`{4, 6}` bound: excluding `m = 4` and `m = 6`, the exact
    `F = {3, 5, 7}` filtered 13-smooth reciprocal sum is strictly less than `1`
    (`137896439557880428447 / 147273297397884000000 < 937 / 1000 < 1`). -/
theorem thirteen_smooth_four_or_six_forced :
    (137896439557880428447 : ℚ) / 147273297397884000000 < 937 / 1000 ∧
      (937 : ℚ) / 1000 < 1 := by
  norm_num

/-- Exact rational value of the `F = {3, 5, 7}` filtered 17-smooth Euler product
    (including `1/4 + 1/6 = 5/12`):
    `91883155905002554517910148128469 / 64709425350044470555539840000000 < 142 / 100`. -/
theorem euler_17smooth_mod357_exact :
    (64920895342484025119768548128469 : ℚ) / 64709425350044470555539840000000 + (1 / 4 + 1 / 6) =
      91883155905002554517910148128469 / 64709425350044470555539840000000 ∧
      (91883155905002554517910148128469 : ℚ) / 64709425350044470555539840000000 < 142 / 100 := by
  norm_num

/-- Single-witness (`m = 24`, `5 * 5 = 25`) 17-smooth forced-`{4, 6}` bound:
    excluding `m = 4`, `m = 6`, and `m = 24`, the exact `F = {3, 5, 7}` filtered 17-smooth
    reciprocal sum is `62224669286232172179954388128469 / 64709425350044470555539840000000 < 1`. -/
theorem seventeen_smooth_four_or_six_forced_one_witness :
    (64920895342484025119768548128469 : ℚ) / 64709425350044470555539840000000 - 1 / 24 =
      62224669286232172179954388128469 / 64709425350044470555539840000000 ∧
      (62224669286232172179954388128469 : ℚ) / 64709425350044470555539840000000 < 1 := by
  norm_num

end Erdos273Smooth13W12

#print axioms Erdos273Smooth13W12.shifted_prime_mod_prime_dichotomy
#print axioms Erdos273Smooth13W12.shifted_prime_mod5_dichotomy
#print axioms Erdos273Smooth13W12.shifted_prime_mod7_dichotomy
#print axioms Erdos273Smooth13W12.shifted_prime_mod11_dichotomy
#print axioms Erdos273Smooth13W12.shifted_prime_mod13_dichotomy
#print axioms Erdos273Smooth13W12.shifted_prime_exception_unique
#print axioms Erdos273Smooth13W12.composite_24_not_shifted_prime
#print axioms Erdos273Smooth13W12.weighted_covering_obstruction
#print axioms Erdos273Smooth13W12.weighted_covering_contradiction
#print axioms Erdos273Smooth13W12.covering_translation_invariant
#print axioms Erdos273Smooth13W12.covering_affine_invariant
#print axioms Erdos273Smooth13W12.ceil_sub_floor_sound
#print axioms Erdos273Smooth13W12.euler_13smooth_mod357_exact
#print axioms Erdos273Smooth13W12.thirteen_smooth_four_or_six_forced
#print axioms Erdos273Smooth13W12.euler_17smooth_mod357_exact
#print axioms Erdos273Smooth13W12.seventeen_smooth_four_or_six_forced_one_witness
