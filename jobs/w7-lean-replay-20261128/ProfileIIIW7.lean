import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# JC2 Wave-7: Unconditional Closure of Degree-135 Strict Profile III

This file proves a purely polynomial, Laurent-free, characteristic-0 **Wronskian-saturation
bound** for all `(6k, 9k, 5k)` Weierstrass curves `(p, Y)` over any field `K` of
characteristic `0`, for every `k ≥ 1` and arbitrary `α, β ∈ K` (covering both `α ≠ 0`
and `α = 0`):

- `weighted_wronskian_identity`:
  For `S = Y^2 - (p^3 + C α * p + C β)` and `R = 2 * p * Y' - 3 * Y * p'`,
  `Y * R = p * S' - 3 * p' * S - (2 * C α * p + 3 * C β) * p'`.
- `sixk_ninek_fivek_wronskian_ne_zero_and_deg`:
  If `deg p = 6k`, `deg Y = 9k`, `deg S = 5k` (`k ≥ 1`), then `R ≠ 0`,
  `deg R = 2k - 1` when `α = 0`, and `deg R = 3k - 1` with
  `Y.leadingCoeff * R.leadingCoeff = -(12 * k * α * p.leadingCoeff ^ 2)` when `α ≠ 0`.
- `sixk_ninek_fivek_no_saturation`:
  When `α ≠ 0`, `R` cannot divide both `p'` and `Y'` in `K[X]`.
- `sixk_ninek_fivek_common_divisor_deg_le`:
  Every common divisor `g ∈ K[X]` of `p'` and `Y'` satisfies `g.natDegree ≤ 3 * k - 2`.
- `twelve_eighteen_ten_common_divisor_deg_le_four` (`k = 2`):
  Every `(12, 18, 10)` curve satisfies `g.natDegree ≤ 4` for every common divisor `g` of `p'` and `Y'`.
- `six_nine_five_common_divisor_deg_le_one` (`k = 1`):
  Every `(6, 9, 5)` curve satisfies `g.natDegree ≤ 1` for every common divisor `g` of `p'` and `Y'`.
- `strict_profile_III_closed`:
  Combining `4 * n29 + degGcdL = 5`, `n29 = 0` (Wave 6), and `degGcdL ≤ 4` (`k = 2`)
  yields `False`, unconditionally closing Strict Profile III of the Degree-135 `(90, 135)` chain.

Scope: These are exact algebraic and combinatorial certificates closing Strict Profile III
of the specified `(90, 135)` chain; the full 2D Jacobian Conjecture (`JC2`) remains OPEN.
-/

open Polynomial

namespace JC2.ProfileIIIW7

section Helpers

variable {K : Type*} [Field K] [CharZero K]

private lemma eq_C_of_derivative_eq_zero (q : K[X]) (hq : derivative q = 0) :
    q = C (q.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have h0 : (derivative q).coeff m = 0 := by rw [hq]; simp
    rw [coeff_derivative] at h0
    have hm : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hcoeff : q.coeff (m + 1) = 0 := (mul_eq_zero.mp h0).resolve_right hm
    simp [hcoeff]

private lemma natDegree_derivative_eq_of_pos (q : K[X]) (hpos : 0 < q.natDegree) :
    (derivative q).natDegree = q.natDegree - 1 ∧
      (derivative q).coeff (q.natDegree - 1) = q.leadingCoeff * (q.natDegree : K) := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hsub : q.natDegree - 1 + 1 = q.natDegree := Nat.sub_add_cancel hpos
  have hcast : (((q.natDegree - 1 : ℕ) : K) + 1) = (q.natDegree : K) := by
    have h : ((q.natDegree - 1 + 1 : ℕ) : K) = (q.natDegree : K) := by rw [hsub]
    simpa [Nat.cast_add] using h
  have hcoeff : (derivative q).coeff (q.natDegree - 1) = q.leadingCoeff * (q.natDegree : K) := by
    rw [coeff_derivative, hsub, coeff_natDegree, hcast]
  have hne : (derivative q).coeff (q.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq0)
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos))
  have hge : q.natDegree - 1 ≤ (derivative q).natDegree := le_natDegree_of_ne_zero hne
  have hle : (derivative q).natDegree ≤ q.natDegree - 1 := natDegree_derivative_le q
  exact ⟨le_antisymm hle hge, hcoeff⟩

omit [CharZero K] in
private lemma coeff_mul_top (a b : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).coeff (a.natDegree + b.natDegree) = a.leadingCoeff * b.leadingCoeff := by
  rw [← natDegree_mul ha hb, coeff_natDegree, leadingCoeff_mul]

omit [CharZero K] in
private lemma ne_zero_of_natDegree_pos (q : K[X]) (hpos : 0 < q.natDegree) : q ≠ 0 := by
  intro h
  rw [h, natDegree_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

omit [CharZero K] in
private lemma derivative_sq (q : K[X]) : derivative (q ^ 2) = 2 * q * derivative q := by
  have hsq : q ^ 2 = q * q := sq q
  rw [hsq, derivative_mul]
  ring

omit [CharZero K] in
private lemma my_natDegree_C_mul_le (a : K) (q : K[X]) : (C a * q).natDegree ≤ q.natDegree := by
  have h := natDegree_mul_le (p := C a) (q := q)
  rw [natDegree_C, zero_add] at h
  exact h

omit [CharZero K] in
private lemma my_natDegree_C_mul {a : K} (ha : a ≠ 0) (q : K[X]) : (C a * q).natDegree = q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [natDegree_mul (C_ne_zero.mpr ha) hq, natDegree_C, zero_add]

end Helpers

section WeightedWronskian

/-- Theorem 1 (Weighted Wronskian Identity):
    For any commutative ring `K`, `p, Y ∈ K[X]`, and `α, β ∈ K`, setting
    `S = Y^2 - (p^3 + C α * p + C β)` and `R = 2 * p * Y' - 3 * Y * p'`, we have
    `Y * R = p * S' - 3 * p' * S - (2 * C α * p + 3 * C β) * p'`. -/
theorem weighted_wronskian_identity {K : Type*} [CommRing K]
    (p Y : K[X]) (α β : K) :
    let S := Y ^ 2 - (p ^ 3 + C α * p + C β)
    let R := 2 * p * derivative Y - 3 * Y * derivative p
    Y * R = p * derivative S - 3 * derivative p * S - (2 * C α * p + 3 * C β) * derivative p := by
  intro S R
  have hY2 : derivative (Y ^ 2) = 2 * Y * derivative Y := by
    have h : Y ^ 2 = Y * Y := sq Y
    rw [h, derivative_mul]; ring
  have hp3 : derivative (p ^ 3) = 3 * p ^ 2 * derivative p := by
    have h : p ^ 3 = p * (p * p) := by ring
    rw [h, derivative_mul, derivative_mul]; ring
  have hS : derivative S = 2 * Y * derivative Y - (3 * p ^ 2 * derivative p + C α * derivative p) := by
    dsimp [S]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, add_zero]
    rw [hY2, hp3]
  dsimp [R]
  rw [hS]
  dsimp [S]
  ring

variable {K : Type*} [Field K] [CharZero K]

/-- Theorem 2 (Non-vanishing and Exact Degree of the Weighted Wronskian):
    For any `(6k, 9k, 5k)` curve `(p, Y)` (`k ≥ 1`) over a field `K` of characteristic `0`
    and arbitrary `α, β ∈ K`, the weighted Wronskian `R = 2 p Y' - 3 Y p'` is nonzero,
    has degree `2k - 1` if `α = 0`, and has degree `3k - 1` with
    `Y.leadingCoeff * R.leadingCoeff = -(12 * k * α * p.leadingCoeff ^ 2)` if `α ≠ 0`. -/
theorem sixk_ninek_fivek_wronskian_ne_zero_and_deg
    (k : ℕ) (hk : 0 < k) (p Y : K[X]) (α β : K)
    (hp : p.natDegree = 6 * k)
    (hY : Y.natDegree = 9 * k)
    (hS : (Y ^ 2 - (p ^ 3 + C α * p + C β)).natDegree = 5 * k) :
    let R := 2 * p * derivative Y - 3 * Y * derivative p
    R ≠ 0 ∧
      (α = 0 → R.natDegree = 2 * k - 1) ∧
      (α ≠ 0 →
        R.natDegree = 3 * k - 1 ∧
        Y.leadingCoeff * R.leadingCoeff = -(12 * (k : K) * α * p.leadingCoeff ^ 2)) := by
  intro R
  set S := Y ^ 2 - (p ^ 3 + C α * p + C β)
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_pos p (by omega)
  have hY0 : Y ≠ 0 := ne_zero_of_natDegree_pos Y (by omega)
  have hS0 : S ≠ 0 := ne_zero_of_natDegree_pos S (by omega)
  have hdp := natDegree_derivative_eq_of_pos p (by omega)
  have hdS := natDegree_derivative_eq_of_pos S (by omega)
  have hdp_deg : (derivative p).natDegree = 6 * k - 1 := by rw [hdp.1, hp]
  have hdS_deg : (derivative S).natDegree = 5 * k - 1 := by rw [hdS.1, hS]
  have hdp_lc : (derivative p).leadingCoeff = p.leadingCoeff * (6 * k : K) := by
    rw [← coeff_natDegree, hdp.1, hdp.2, hp]; push_cast; ring
  have hdS_lc : (derivative S).leadingCoeff = S.leadingCoeff * (5 * k : K) := by
    rw [← coeff_natDegree, hdS.1, hdS.2, hS]; push_cast; ring
  have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hdp0 : derivative p ≠ 0 := by
    intro h
    have hlc : (derivative p).leadingCoeff = 0 := by rw [h]; simp
    rw [hdp_lc] at hlc
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (mul_ne_zero (by norm_num) hkK) hlc
  have hdS0 : derivative S ≠ 0 := by
    intro h
    have hlc : (derivative S).leadingCoeff = 0 := by rw [h]; simp
    rw [hdS_lc] at hlc
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hS0) (mul_ne_zero (by norm_num) hkK) hlc
  have hid : Y * R = p * derivative S - 3 * derivative p * S - (2 * C α * p + 3 * C β) * derivative p :=
    weighted_wronskian_identity p Y α β
  set A := p * derivative S - 3 * derivative p * S
  have h11 : p.natDegree + (derivative S).natDegree = 11 * k - 1 := by omega
  have h11' : (derivative p).natDegree + S.natDegree = 11 * k - 1 := by omega
  have hA_le : A.natDegree ≤ 11 * k - 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans natDegree_mul_le (by omega)
    · have h3 : (3 : K[X]) * derivative p * S = C (3 : K) * (derivative p * S) := by
        simp only [map_ofNat]; ring
      rw [h3]
      exact le_trans (my_natDegree_C_mul_le _ _) (le_trans natDegree_mul_le (by omega))
  have hA_coeff : A.coeff (11 * k - 1) = -13 * (k : K) * p.leadingCoeff * S.leadingCoeff := by
    dsimp [A]
    have hc1 : (p * derivative S).coeff (11 * k - 1) = p.leadingCoeff * (S.leadingCoeff * (5 * (k : K))) := by
      rw [← h11, coeff_mul_top p (derivative S) hp0 hdS0, hdS_lc]
    have hc2 : (3 * derivative p * S).coeff (11 * k - 1) = 3 * (p.leadingCoeff * (6 * (k : K)) * S.leadingCoeff) := by
      have hrew : (3 : K[X]) * derivative p * S = C (3 : K) * (derivative p * S) := by
        simp only [map_ofNat]; ring
      rw [hrew, coeff_C_mul, ← h11', coeff_mul_top (derivative p) S hdp0 hS0, hdp_lc]
    rw [hc1, hc2]; ring
  have hA_ne : A.coeff (11 * k - 1) ≠ 0 := by
    rw [hA_coeff]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hkK) (leadingCoeff_ne_zero.mpr hp0))
      (leadingCoeff_ne_zero.mpr hS0)
  have hA_deg : A.natDegree = 11 * k - 1 :=
    le_antisymm hA_le (le_natDegree_of_ne_zero hA_ne)
  set B := 3 * C β * derivative p
  have hB_le : B.natDegree ≤ 6 * k - 1 := by
    have hrew : B = C (3 * β) * derivative p := by dsimp [B]; rw [map_mul, map_ofNat]
    rw [hrew]
    exact le_trans (my_natDegree_C_mul_le _ _) (by omega)
  have h_alpha0 : α = 0 → R ≠ 0 ∧ R.natDegree = 2 * k - 1 := by
    intro hα0
    have hYR_eq : Y * R = A - B := by
      rw [hid, hα0]; dsimp [A, B]; simp
    have hYR_le : (Y * R).natDegree ≤ 11 * k - 1 := by
      rw [hYR_eq]
      exact le_trans (natDegree_sub_le _ _) (max_le (by omega) (by omega))
    have hB_zero : B.coeff (11 * k - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hYR_coeff : (Y * R).coeff (11 * k - 1) ≠ 0 := by
      rw [hYR_eq, coeff_sub, hB_zero, sub_zero]
      exact hA_ne
    have hYR_deg : (Y * R).natDegree = 11 * k - 1 :=
      le_antisymm hYR_le (le_natDegree_of_ne_zero hYR_coeff)
    have hR0 : R ≠ 0 := by
      intro hR; rw [hR, mul_zero, coeff_zero] at hYR_coeff; exact hYR_coeff rfl
    have hmul := natDegree_mul hY0 hR0
    exact ⟨hR0, by omega⟩
  have h_alphaNe : α ≠ 0 →
      R ≠ 0 ∧ R.natDegree = 3 * k - 1 ∧
      Y.leadingCoeff * R.leadingCoeff = -(12 * (k : K) * α * p.leadingCoeff ^ 2) := by
    intro hα
    set Q := 2 * C α * p * derivative p
    have hYR_eq : Y * R = (A - B) - Q := by
      rw [hid]; dsimp [A, B, Q]; ring
    have hAB_le : (A - B).natDegree ≤ 11 * k - 1 :=
      le_trans (natDegree_sub_le _ _) (max_le (by omega) (by omega))
    have hQ_rew : Q = C (2 * α) * (p * derivative p) := by
      dsimp [Q]; simp only [map_mul, map_ofNat]; ring
    have h2α : (2 * α : K) ≠ 0 := mul_ne_zero (by norm_num) hα
    have hQ_deg : Q.natDegree = 12 * k - 1 := by
      rw [hQ_rew, my_natDegree_C_mul h2α, natDegree_mul hp0 hdp0]
      omega
    have h12 : p.natDegree + (derivative p).natDegree = 12 * k - 1 := by omega
    have hQ_coeff : Q.coeff (12 * k - 1) = 12 * (k : K) * α * p.leadingCoeff ^ 2 := by
      rw [hQ_rew, coeff_C_mul, ← h12, coeff_mul_top p (derivative p) hp0 hdp0, hdp_lc]
      ring
    have hAB_zero : (A - B).coeff (12 * k - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hYR_coeff : (Y * R).coeff (12 * k - 1) = -(12 * (k : K) * α * p.leadingCoeff ^ 2) := by
      rw [hYR_eq, coeff_sub, hAB_zero, zero_sub, hQ_coeff]
    have hYR_coeff_ne : (Y * R).coeff (12 * k - 1) ≠ 0 := by
      rw [hYR_coeff]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hkK) hα)
        (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hp0)))
    have hYR_le : (Y * R).natDegree ≤ 12 * k - 1 := by
      rw [hYR_eq]
      exact le_trans (natDegree_sub_le _ _) (max_le (by omega) (by omega))
    have hYR_deg : (Y * R).natDegree = 12 * k - 1 :=
      le_antisymm hYR_le (le_natDegree_of_ne_zero hYR_coeff_ne)
    have hR0 : R ≠ 0 := by
      intro hR; rw [hR, mul_zero, coeff_zero] at hYR_coeff_ne; exact hYR_coeff_ne rfl
    have hmul := natDegree_mul hY0 hR0
    have hR_deg : R.natDegree = 3 * k - 1 := by omega
    have hlc : Y.leadingCoeff * R.leadingCoeff = -(12 * (k : K) * α * p.leadingCoeff ^ 2) := by
      rw [← leadingCoeff_mul, ← coeff_natDegree, hYR_deg, hYR_coeff]
    exact ⟨hR0, hR_deg, hlc⟩
  refine ⟨?_, fun h => (h_alpha0 h).2, fun h => (h_alphaNe h).2⟩
  by_cases hα : α = 0
  · exact (h_alpha0 hα).1
  · exact (h_alphaNe hα).1

/-- Theorem 3 (No Wronskian Saturation):
    For any `(6k, 9k, 5k)` curve `(p, Y)` (`k ≥ 1`) with `α ≠ 0` over a field `K` of
    characteristic `0`, the weighted Wronskian `R = 2 p Y' - 3 Y p'` cannot divide both
    `p'` and `Y'` in `K[X]`. -/
theorem sixk_ninek_fivek_no_saturation
    (k : ℕ) (hk : 0 < k) (p Y : K[X]) (α β : K) (hα : α ≠ 0)
    (hp : p.natDegree = 6 * k)
    (hY : Y.natDegree = 9 * k)
    (hS : (Y ^ 2 - (p ^ 3 + C α * p + C β)).natDegree = 5 * k)
    (V W : K[X])
    (hV : derivative p = V * (2 * p * derivative Y - 3 * Y * derivative p))
    (hW : derivative Y = W * (2 * p * derivative Y - 3 * Y * derivative p)) :
    False := by
  set S := Y ^ 2 - (p ^ 3 + C α * p + C β)
  set R := 2 * p * derivative Y - 3 * Y * derivative p
  have hWron := sixk_ninek_fivek_wronskian_ne_zero_and_deg k hk p Y α β hp hY hS
  have hR0 : R ≠ 0 := hWron.1
  have hR_deg : R.natDegree = 3 * k - 1 := (hWron.2.2 hα).1
  have hYR_lc : Y.leadingCoeff * R.leadingCoeff = -(12 * (k : K) * α * p.leadingCoeff ^ 2) :=
    (hWron.2.2 hα).2
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_pos p (by omega)
  have hY0 : Y ≠ 0 := ne_zero_of_natDegree_pos Y (by omega)
  have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  -- Step 1: p * T - 3 * Y * V = 1 where T = 2 * W
  set T := 2 * W
  have h2dY : 2 * derivative Y = T * R := by
    dsimp [T]; rw [hW]; ring
  have hR_fac : R * (p * T - 3 * Y * V - 1) = 0 := by
    calc
      R * (p * T - 3 * Y * V - 1)
          = p * (T * R) - 3 * Y * (V * R) - R := by ring
      _ = p * (2 * derivative Y) - 3 * Y * derivative p - R := by rw [← h2dY, ← hV]
      _ = 0 := by dsimp [R]; ring
  have hpT_sub : p * T - 3 * Y * V - 1 = 0 := (mul_eq_zero.mp hR_fac).resolve_left hR0
  have hpT : p * T - 3 * Y * V = 1 := sub_eq_zero.mp hpT_sub
  -- Step 2: Degree and leading coefficient of V
  have hdp := natDegree_derivative_eq_of_pos p (by omega)
  have hdp_deg : (derivative p).natDegree = 6 * k - 1 := by rw [hdp.1, hp]
  have hdp_lc : (derivative p).leadingCoeff = p.leadingCoeff * (6 * (k : K)) := by
    rw [← coeff_natDegree, hdp.1, hdp.2, hp]; push_cast; ring
  have hdp0 : derivative p ≠ 0 := by
    intro h
    have hlc : (derivative p).leadingCoeff = 0 := by rw [h]; simp
    rw [hdp_lc] at hlc
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (mul_ne_zero (by norm_num) hkK) hlc
  have hV0 : V ≠ 0 := by
    intro hVzero; rw [hVzero, zero_mul] at hV; exact hdp0 hV
  have hV_deg : V.natDegree = 3 * k := by
    have hmul := natDegree_mul hV0 hR0
    rw [← hV] at hmul
    omega
  have hVR_lc : V.leadingCoeff * R.leadingCoeff = p.leadingCoeff * (6 * (k : K)) := by
    rw [← leadingCoeff_mul, ← hV, hdp_lc]
  -- Step 3: Norm identity p^2 * (T^2 - 9 * p * V^2) = 9 * (C α * p + C β + S) * V^2 + 6 * Y * V + 1
  set D := T ^ 2 - 9 * p * V ^ 2
  have hnorm : p ^ 2 * D = 9 * (C α * p + C β + S) * V ^ 2 + 6 * Y * V + 1 := by
    have h1 : p * T = 3 * Y * V + 1 := by
      calc
        p * T = (p * T - 3 * Y * V) + 3 * Y * V := by ring
        _ = 1 + 3 * Y * V := by rw [hpT]
        _ = 3 * Y * V + 1 := by ring
    have h2 : Y ^ 2 - p ^ 3 = C α * p + C β + S := by dsimp [S]; ring
    calc
      p ^ 2 * D = (p * T) ^ 2 - 9 * p ^ 3 * V ^ 2 := by dsimp [D]; ring
      _ = (3 * Y * V + 1) ^ 2 - 9 * p ^ 3 * V ^ 2 := by rw [h1]
      _ = 9 * (Y ^ 2 - p ^ 3) * V ^ 2 + 6 * Y * V + 1 := by ring
      _ = 9 * (C α * p + C β + S) * V ^ 2 + 6 * Y * V + 1 := by rw [h2]
  -- Step 4: D is a constant C C0
  have hp2_0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hp2_deg : (p ^ 2).natDegree = 12 * k := by
    rw [sq, natDegree_mul hp0 hp0]; omega
  have hV2_0 : V ^ 2 ≠ 0 := pow_ne_zero 2 hV0
  have hV2_deg : (V ^ 2).natDegree = 6 * k := by
    rw [sq, natDegree_mul hV0 hV0]; omega
  have hterm1_le : (9 * C α * p * V ^ 2).natDegree ≤ 12 * k := by
    have hrew : 9 * C α * p * V ^ 2 = C (9 * α) * (p * V ^ 2) := by
      simp only [map_mul, map_ofNat]; ring
    rw [hrew]
    exact le_trans (my_natDegree_C_mul_le _ _) (le_trans natDegree_mul_le (by omega))
  have hterm2_le : (9 * C β * V ^ 2).natDegree ≤ 6 * k := by
    have hrew : 9 * C β * V ^ 2 = C (9 * β) * V ^ 2 := by
      simp only [map_mul, map_ofNat]
    rw [hrew]
    exact le_trans (my_natDegree_C_mul_le _ _) (by omega)
  have hterm3_le : (9 * S * V ^ 2).natDegree ≤ 11 * k := by
    have hrew : 9 * S * V ^ 2 = C (9 : K) * (S * V ^ 2) := by
      simp only [map_ofNat]; ring
    rw [hrew]
    exact le_trans (my_natDegree_C_mul_le _ _) (le_trans natDegree_mul_le (by omega))
  have hterm4_le : (6 * Y * V).natDegree ≤ 12 * k := by
    have hrew : 6 * Y * V = C (6 : K) * (Y * V) := by
      simp only [map_ofNat]; ring
    rw [hrew]
    exact le_trans (my_natDegree_C_mul_le _ _) (le_trans natDegree_mul_le (by omega))
  have hrhs_rew :
      9 * (C α * p + C β + S) * V ^ 2 + 6 * Y * V + 1 =
        (9 * C α * p * V ^ 2 + 6 * Y * V) + (9 * C β * V ^ 2 + 9 * S * V ^ 2 + 1) := by ring
  have hlow_le : (9 * C β * V ^ 2 + 9 * S * V ^ 2 + 1).natDegree ≤ 11 * k := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (natDegree_add_le _ _) (max_le (by omega) (by omega))
  have hp2D_le : (p ^ 2 * D).natDegree ≤ 12 * k := by
    rw [hnorm, hrhs_rew]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by omega))
    exact le_trans (natDegree_add_le _ _) (max_le hterm1_le hterm4_le)
  have hD_deg : D.natDegree = 0 := by
    by_cases hD0 : D = 0
    · rw [hD0, natDegree_zero]
    · have hmul := natDegree_mul hp2_0 hD0
      omega
  set C0 : K := D.coeff 0
  have hD_eq : D = C C0 := eq_C_of_natDegree_eq_zero hD_deg
  -- Step 5: Compute 4 * α * C0 = -3 via the 12k-th coefficient
  have hY2_eq_p3 : Y.leadingCoeff ^ 2 = p.leadingCoeff ^ 3 := by
    have hS18 : S.coeff (18 * k) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hlin_le : (C α * p + C β).natDegree ≤ 6 * k := by
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (my_natDegree_C_mul_le _ _) (by omega)
    have hlin18 : (C α * p + C β).coeff (18 * k) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hY2_18 : (Y ^ 2).coeff (18 * k) = Y.leadingCoeff ^ 2 := by
      have h18 : Y.natDegree + Y.natDegree = 18 * k := by omega
      rw [sq, ← h18, coeff_mul_top Y Y hY0 hY0, sq]
    have hp3_18 : (p ^ 3).coeff (18 * k) = p.leadingCoeff ^ 3 := by
      have h18 : p.natDegree + (p ^ 2).natDegree = 18 * k := by omega
      have hcu : p ^ 3 = p * p ^ 2 := by ring
      rw [hcu, ← h18, coeff_mul_top p (p ^ 2) hp0 hp2_0, sq, leadingCoeff_mul]; ring
    have hS_rew : S = Y ^ 2 - p ^ 3 - (C α * p + C β) := by dsimp [S]; ring
    rw [hS_rew, coeff_sub, coeff_sub, hlin18, sub_zero, hY2_18, hp3_18] at hS18
    exact sub_eq_zero.mp hS18
  have h12_eq :
      p.leadingCoeff ^ 2 * C0 =
        9 * α * p.leadingCoeff * V.leadingCoeff ^ 2 + 6 * Y.leadingCoeff * V.leadingCoeff := by
    have hcoeff := congrArg (fun f : K[X] => f.coeff (12 * k)) hnorm
    rw [hD_eq, hrhs_rew] at hcoeff
    have hlhs : (p ^ 2 * C C0).coeff (12 * k) = p.leadingCoeff ^ 2 * C0 := by
      rw [coeff_mul_C, ← hp2_deg, coeff_natDegree, sq, leadingCoeff_mul, sq]
    have hlow0 : (9 * C β * V ^ 2 + 9 * S * V ^ 2 + 1).coeff (12 * k) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have ht1 : (9 * C α * p * V ^ 2).coeff (12 * k) = 9 * α * p.leadingCoeff * V.leadingCoeff ^ 2 := by
      have hrew : 9 * C α * p * V ^ 2 = C (9 * α) * (p * V ^ 2) := by
        simp only [map_mul, map_ofNat]; ring
      have h12 : p.natDegree + (V ^ 2).natDegree = 12 * k := by omega
      rw [hrew, coeff_C_mul, ← h12, coeff_mul_top p (V ^ 2) hp0 hV2_0, sq, leadingCoeff_mul, sq]
      ring
    have ht4 : (6 * Y * V).coeff (12 * k) = 6 * Y.leadingCoeff * V.leadingCoeff := by
      have hrew : 6 * Y * V = C (6 : K) * (Y * V) := by
        simp only [map_ofNat]; ring
      have h12 : Y.natDegree + V.natDegree = 12 * k := by omega
      rw [hrew, coeff_C_mul, ← h12, coeff_mul_top Y V hY0 hV0]
      ring
    rw [hlhs, coeff_add, coeff_add, hlow0, add_zero, ht1, ht4] at hcoeff
    exact hcoeff
  have hR_lc0 : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hR0
  have hp_lc0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hrelV : 2 * α * p.leadingCoeff * V.leadingCoeff = -Y.leadingCoeff := by
    have hmul0 : (2 * α * p.leadingCoeff * V.leadingCoeff + Y.leadingCoeff) * R.leadingCoeff = 0 := by
      calc
        (2 * α * p.leadingCoeff * V.leadingCoeff + Y.leadingCoeff) * R.leadingCoeff
            = 2 * α * p.leadingCoeff * (V.leadingCoeff * R.leadingCoeff) +
                Y.leadingCoeff * R.leadingCoeff := by ring
        _ = 2 * α * p.leadingCoeff * (p.leadingCoeff * (6 * (k : K))) +
              -(12 * (k : K) * α * p.leadingCoeff ^ 2) := by rw [hVR_lc, hYR_lc]
        _ = 0 := by ring
    have hsum0 : 2 * α * p.leadingCoeff * V.leadingCoeff + Y.leadingCoeff = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hR_lc0
    calc
      2 * α * p.leadingCoeff * V.leadingCoeff
          = (2 * α * p.leadingCoeff * V.leadingCoeff + Y.leadingCoeff) - Y.leadingCoeff := by ring
      _ = -Y.leadingCoeff := by rw [hsum0]; ring
  have h4αC0 : 4 * α * C0 = -3 := by
    have hmul0 : (4 * α * C0 + 3) * p.leadingCoeff ^ 3 = 0 := by
      calc
        (4 * α * C0 + 3) * p.leadingCoeff ^ 3
            = 4 * α * p.leadingCoeff * (p.leadingCoeff ^ 2 * C0) + 3 * p.leadingCoeff ^ 3 := by ring
        _ = 4 * α * p.leadingCoeff *
              (9 * α * p.leadingCoeff * V.leadingCoeff ^ 2 + 6 * Y.leadingCoeff * V.leadingCoeff) +
              3 * Y.leadingCoeff ^ 2 := by rw [h12_eq, ← hY2_eq_p3]
        _ = 9 * (2 * α * p.leadingCoeff * V.leadingCoeff) ^ 2 +
              12 * Y.leadingCoeff * (2 * α * p.leadingCoeff * V.leadingCoeff) +
              3 * Y.leadingCoeff ^ 2 := by ring
        _ = 9 * (-Y.leadingCoeff) ^ 2 + 12 * Y.leadingCoeff * (-Y.leadingCoeff) +
              3 * Y.leadingCoeff ^ 2 := by rw [hrelV]
        _ = 0 := by ring
    have hsum0 : 4 * α * C0 + 3 = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero 3 hp_lc0)
    calc
      4 * α * C0 = (4 * α * C0 + 3) - 3 := by ring
      _ = -3 := by rw [hsum0]; ring
  have hC0_ne : C0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h4αC0; norm_num at h4αC0
  -- Step 6: Differentiate p*T - 3*Y*V = 1 and T^2 - 9*p*V^2 = C C0 to eliminate R
  have hd3 : derivative (3 : K[X]) = 0 := by rw [← map_ofNat C 3, derivative_C]
  have hd9 : derivative (9 : K[X]) = 0 := by rw [← map_ofNat C 9, derivative_C]
  have hd1 : derivative p * T + p * derivative T - 3 * derivative Y * V - 3 * Y * derivative V = 0 := by
    have h := congrArg derivative hpT
    simp only [derivative_sub, derivative_mul, derivative_one, hd3, zero_mul, zero_add] at h
    calc
      derivative p * T + p * derivative T - 3 * derivative Y * V - 3 * Y * derivative V
          = derivative p * T + p * derivative T - (3 * derivative Y * V + 3 * Y * derivative V) := by ring
      _ = 0 := by simpa [mul_assoc] using h
  have hd2 : 2 * T * derivative T - 9 * derivative p * V ^ 2 - 18 * p * V * derivative V = 0 := by
    have h := congrArg derivative hD_eq
    dsimp [D] at h
    simp only [derivative_sub, derivative_mul, derivative_C, hd9, zero_mul, zero_add] at h
    rw [derivative_sq T, derivative_sq V] at h
    calc
      2 * T * derivative T - 9 * derivative p * V ^ 2 - 18 * p * V * derivative V
          = 2 * T * derivative T - (9 * derivative p * V ^ 2 + 9 * p * (2 * V * derivative V)) := by ring
      _ = 0 := by simpa [mul_assoc] using h
  have hElim : 2 * C C0 * derivative T - 18 * V * derivative V = 0 := by
    calc
      2 * C C0 * derivative T - 18 * V * derivative V
          = 2 * D * derivative T - 18 * (p * T - 3 * Y * V) * V * derivative V := by
              rw [hD_eq, hpT]; ring
      _ = T * (2 * T * derivative T - 9 * (V * R) * V ^ 2 - 18 * p * V * derivative V) -
            9 * V ^ 2 * (2 * ((V * R) * T + p * derivative T) - 3 * (T * R) * V - 6 * Y * derivative V) := by
              dsimp [D]; ring
      _ = T * (2 * T * derivative T - 9 * derivative p * V ^ 2 - 18 * p * V * derivative V) -
            18 * V ^ 2 * (derivative p * T + p * derivative T - 3 * derivative Y * V - 3 * Y * derivative V) := by
              rw [← hV, ← h2dY]; ring
      _ = 0 := by rw [hd2, hd1]; ring
  have hInt_deriv : derivative (C (2 * C0) * T - 9 * V ^ 2) = 0 := by
    simp only [derivative_sub, derivative_mul, derivative_C, hd9, zero_mul, zero_add]
    rw [derivative_sq V]
    have hrew : C (2 * C0) = 2 * C C0 := by rw [map_mul, map_ofNat]
    rw [hrew]
    calc
      2 * C C0 * derivative T - 9 * (2 * V * derivative V)
          = 2 * C C0 * derivative T - 18 * V * derivative V := by ring
      _ = 0 := hElim
  set d0 : K := (C (2 * C0) * T - 9 * V ^ 2).coeff 0
  have hInt : C (2 * C0) * T - 9 * V ^ 2 = C d0 := eq_C_of_derivative_eq_zero _ hInt_deriv
  set a : K := -6 * α
  set d : K := d0 / (2 * C0)
  have h2aC0 : 2 * a * C0 = 9 := by
    dsimp [a]
    calc
      2 * (-6 * α) * C0 = -3 * (4 * α * C0) := by ring
      _ = -3 * (-3) := by rw [h4αC0]
      _ = 9 := by ring
  have h2C0_ne : (2 * C0 : K) ≠ 0 := mul_ne_zero (by norm_num) hC0_ne
  have hT_form : T = C a * V ^ 2 + C d := by
    have hmul0 : C (2 * C0) * (T - (C a * V ^ 2 + C d)) = 0 := by
      have hc1 : C (2 * C0) * C a = 9 := by
        rw [← map_mul, show 2 * C0 * a = 9 by rw [← h2aC0]; ring, map_ofNat]
      have hc2 : C (2 * C0) * C d = C d0 := by
        rw [← map_mul]
        congr 1
        dsimp [d]
        rw [mul_comm, div_mul_cancel₀ d0 h2C0_ne]
      calc
        C (2 * C0) * (T - (C a * V ^ 2 + C d))
            = C (2 * C0) * T - (C (2 * C0) * C a) * V ^ 2 - C (2 * C0) * C d := by ring
        _ = (C (2 * C0) * T - 9 * V ^ 2) - C d0 := by rw [hc1, hc2]
        _ = 0 := by rw [hInt]; ring
    have hCne : (C (2 * C0) : K[X]) ≠ 0 := by
      intro h; exact h2C0_ne (C_injective (by simpa using h))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hCne)
  -- Step 7: Substitute T = C a * V^2 + C d into T^2 - 9 * p * V^2 = C C0
  have hsubD : (C (a ^ 2) * V ^ 2 + C (2 * a * d) - 9 * p) * V ^ 2 = C (C0 - d ^ 2) := by
    have h1 : (C a * V ^ 2 + C d) ^ 2 - 9 * p * V ^ 2 = C C0 := by
      rw [← hT_form]; exact hD_eq
    calc
      (C (a ^ 2) * V ^ 2 + C (2 * a * d) - 9 * p) * V ^ 2
          = ((C a * V ^ 2 + C d) ^ 2 - 9 * p * V ^ 2) - C (d ^ 2) := by
              simp only [map_pow, map_mul, map_ofNat]; ring
      _ = C C0 - C (d ^ 2) := by rw [h1]
      _ = C (C0 - d ^ 2) := by rw [map_sub]
  have hp9_sub : C (a ^ 2) * V ^ 2 + C (2 * a * d) - 9 * p = 0 := by
    by_contra hne
    have hdeg_lhs : ((C (a ^ 2) * V ^ 2 + C (2 * a * d) - 9 * p) * V ^ 2).natDegree ≥ 6 * k := by
      rw [natDegree_mul hne hV2_0, hV2_deg]; omega
    have hdeg_rhs : (C (C0 - d ^ 2) : K[X]).natDegree = 0 := natDegree_C _
    rw [hsubD, hdeg_rhs] at hdeg_lhs
    omega
  have hp9 : 9 * p = C (a ^ 2) * V ^ 2 + C (2 * a * d) := (sub_eq_zero.mp hp9_sub).symm
  have hd2_eq_C0 : d ^ 2 = C0 := by
    rw [hp9_sub, zero_mul] at hsubD
    have h0 : (0 : K) = C0 - d ^ 2 := C_injective (by simpa using hsubD)
    exact (sub_eq_zero.mp h0.symm).symm
  -- Step 8: Substitute 9*p and T into 27*Y*V = (9*p)*T - 9
  have hY27_mul : V * (27 * Y - (C (a ^ 3) * V ^ 3 + C (3 * a ^ 2 * d) * V)) = 0 := by
    have h2ad2 : 2 * a * d ^ 2 = 9 := by rw [hd2_eq_C0]; exact h2aC0
    have hc9 : C (2 * a * d ^ 2) = (9 : K[X]) := by rw [h2ad2, map_ofNat]
    calc
      V * (27 * Y - (C (a ^ 3) * V ^ 3 + C (3 * a ^ 2 * d) * V))
          = 9 * (3 * Y * V) - (C (a ^ 2) * V ^ 2 + C (2 * a * d)) * (C a * V ^ 2 + C d) +
              C (2 * a * d ^ 2) := by
              simp only [map_pow, map_mul, map_ofNat]; ring
      _ = 9 * (3 * Y * V) - (9 * p) * T + 9 := by rw [← hp9, ← hT_form, hc9]
      _ = -9 * (p * T - 3 * Y * V - 1) := by ring
      _ = 0 := by rw [hpT_sub]; ring
  have hY27 : 27 * Y = C (a ^ 3) * V ^ 3 + C (3 * a ^ 2 * d) * V :=
    sub_eq_zero.mp ((mul_eq_zero.mp hY27_mul).resolve_left hV0)
  -- Step 9: Compute 729 * S = C const, contradicting S.natDegree = 5 * k
  have h4αd2 : 4 * α * d ^ 2 + 3 = 0 := by rw [hd2_eq_C0, h4αC0]; ring
  have h729S : 729 * S = C (-8 * a ^ 3 * d ^ 3 - 162 * α * a * d - 729 * β) := by
    have ha2d2 : a ^ 2 * d ^ 2 + 27 * α = 0 := by
      dsimp [a]
      calc
        (-6 * α) ^ 2 * d ^ 2 + 27 * α = 9 * α * (4 * α * d ^ 2 + 3) := by ring
        _ = 0 := by rw [h4αd2]; ring
    calc
      729 * S = (27 * Y) ^ 2 - (9 * p) ^ 3 - 81 * C α * (9 * p) - 729 * C β := by
        dsimp [S]; ring
      _ = (C (a ^ 3) * V ^ 3 + C (3 * a ^ 2 * d) * V) ^ 2 -
            (C (a ^ 2) * V ^ 2 + C (2 * a * d)) ^ 3 -
            81 * C α * (C (a ^ 2) * V ^ 2 + C (2 * a * d)) - 729 * C β := by
              rw [hY27, hp9]
      _ = C (-3 * a ^ 2 * (a ^ 2 * d ^ 2 + 27 * α)) * V ^ 2 +
            C (-8 * a ^ 3 * d ^ 3 - 162 * α * a * d - 729 * β) := by
              simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]; ring
      _ = C (-8 * a ^ 3 * d ^ 3 - 162 * α * a * d - 729 * β) := by
              rw [ha2d2]; simp
  have hS_deg0 : S.natDegree = 0 := by
    have h729ne : (729 : K) ≠ 0 := by norm_num
    have hrew : (729 : K[X]) * S = C (729 : K) * S := by rw [map_ofNat]
    have h1 : (C (729 : K) * S).natDegree = 0 := by
      rw [← hrew, h729S, natDegree_C]
    rw [my_natDegree_C_mul h729ne] at h1
    exact h1
  omega

/-- Theorem 4 (Unconditional Common-Divisor Bound for All `(6k, 9k, 5k)` Curves):
    For any field `K` of characteristic `0`, any `k ≥ 1`, arbitrary `α, β ∈ K`
    (both `α = 0` and `α ≠ 0`), any `(6k, 9k, 5k)` curve `(p, Y)`, and any common
    divisor `g ∈ K[X]` of `p'` and `Y'`, we have `g.natDegree ≤ 3 * k - 2`. -/
theorem sixk_ninek_fivek_common_divisor_deg_le
    (k : ℕ) (hk : 0 < k) (p Y g : K[X]) (α β : K)
    (hp : p.natDegree = 6 * k)
    (hY : Y.natDegree = 9 * k)
    (hS : (Y ^ 2 - (p ^ 3 + C α * p + C β)).natDegree = 5 * k)
    (hgp : g ∣ derivative p)
    (hgY : g ∣ derivative Y) :
    g.natDegree ≤ 3 * k - 2 := by
  set R := 2 * p * derivative Y - 3 * Y * derivative p
  have hWron := sixk_ninek_fivek_wronskian_ne_zero_and_deg k hk p Y α β hp hY hS
  have hR0 : R ≠ 0 := hWron.1
  have hgR : g ∣ R := by
    rcases hgp with ⟨up, hup⟩
    rcases hgY with ⟨uY, huY⟩
    refine ⟨2 * p * uY - 3 * Y * up, ?_⟩
    dsimp [R]
    rw [hup, huY]
    ring
  have hgle : g.natDegree ≤ R.natDegree := natDegree_le_of_dvd hgR hR0
  by_cases hα : α = 0
  · have hRdeg : R.natDegree = 2 * k - 1 := hWron.2.1 hα
    omega
  · have hRdeg : R.natDegree = 3 * k - 1 := (hWron.2.2 hα).1
    by_contra hgt
    have hg_eq : g.natDegree = 3 * k - 1 := by omega
    rcases hgR with ⟨h, hRh⟩
    have hg0 : g ≠ 0 := by
      intro hg; rw [hg, zero_mul] at hRh; exact hR0 hRh
    have hh0 : h ≠ 0 := by
      intro hh; rw [hh, mul_zero] at hRh; exact hR0 hRh
    have hh_deg : h.natDegree = 0 := by
      have hmul := natDegree_mul hg0 hh0
      rw [← hRh] at hmul
      omega
    set c : K := h.coeff 0
    have hh_eq : h = C c := eq_C_of_natDegree_eq_zero hh_deg
    have hc0 : c ≠ 0 := by
      intro hc; rw [hc, map_zero] at hh_eq; exact hh0 hh_eq
    have hg_from_R : g = C c⁻¹ * R := by
      rw [hRh, hh_eq]
      have hcc : C c⁻¹ * C c = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      calc
        g = 1 * g := (one_mul g).symm
        _ = (C c⁻¹ * C c) * g := by rw [hcc]
        _ = C c⁻¹ * (g * C c) := by ring
    rcases hgp with ⟨up, hup⟩
    rcases hgY with ⟨uY, huY⟩
    have hV : derivative p = (C c⁻¹ * up) * R := by
      rw [hup, hg_from_R]; ring
    have hW : derivative Y = (C c⁻¹ * uY) * R := by
      rw [huY, hg_from_R]; ring
    exact sixk_ninek_fivek_no_saturation k hk p Y α β hα hp hY hS (C c⁻¹ * up) (C c⁻¹ * uY) hV hW

/-- Corollary 5 (`k = 2`): Every `(12, 18, 10)` curve over a field of characteristic `0`
    satisfies `g.natDegree ≤ 4` for every common divisor `g` of `p'` and `Y'`. -/
theorem twelve_eighteen_ten_common_divisor_deg_le_four
    (p Y g : K[X]) (α β : K)
    (hp : p.natDegree = 12)
    (hY : Y.natDegree = 18)
    (hS : (Y ^ 2 - (p ^ 3 + C α * p + C β)).natDegree = 10)
    (hgp : g ∣ derivative p)
    (hgY : g ∣ derivative Y) :
    g.natDegree ≤ 4 :=
  sixk_ninek_fivek_common_divisor_deg_le 2 (by norm_num) p Y g α β hp hY hS hgp hgY

/-- Corollary 6 (`k = 1`): Every `(6, 9, 5)` curve over a field of characteristic `0`
    satisfies `g.natDegree ≤ 1` for every common divisor `g` of `p'` and `Y'`. -/
theorem six_nine_five_common_divisor_deg_le_one
    (p Y g : K[X]) (α β : K)
    (hp : p.natDegree = 6)
    (hY : Y.natDegree = 9)
    (hS : (Y ^ 2 - (p ^ 3 + C α * p + C β)).natDegree = 5)
    (hgp : g ∣ derivative p)
    (hgY : g ∣ derivative Y) :
    g.natDegree ≤ 1 :=
  sixk_ninek_fivek_common_divisor_deg_le 1 (by norm_num) p Y g α β hp hY hS hgp hgY

/-- Theorem 7 (Closure of Degree-135 Strict Profile III):
    Combining Wave-6's small-curve exclusion (`n29 = 0`) and exact cusp-excess budget
    (`4 * n29 + g.natDegree = 5`) with Corollary 5 (`g.natDegree ≤ 4` for any `(12, 18, 10)`
    curve) yields a direct contradiction, closing Strict Profile III. -/
theorem strict_profile_III_closed
    (pL YL gL : K[X]) (α β : K) (n29 : ℕ)
    (hpL : pL.natDegree = 12)
    (hYL : YL.natDegree = 18)
    (hSL : (YL ^ 2 - (pL ^ 3 + C α * pL + C β)).natDegree = 10)
    (hgpL : gL ∣ derivative pL)
    (hgYL : gL ∣ derivative YL)
    (hbudget : 4 * n29 + gL.natDegree = 5)
    (hno29 : n29 = 0) :
    False := by
  have hle : gL.natDegree ≤ 4 :=
    twelve_eighteen_ten_common_divisor_deg_le_four pL YL gL α β hpL hYL hSL hgpL hgYL
  omega

end WeightedWronskian

#print axioms weighted_wronskian_identity
#print axioms sixk_ninek_fivek_wronskian_ne_zero_and_deg
#print axioms sixk_ninek_fivek_no_saturation
#print axioms sixk_ninek_fivek_common_divisor_deg_le
#print axioms twelve_eighteen_ten_common_divisor_deg_le_four
#print axioms six_nine_five_common_divisor_deg_le_one
#print axioms strict_profile_III_closed

end JC2.ProfileIIIW7
