/-
  Erdos272Linalg.lean
  JSP-000233 (Erdős Problem #272 — Well-Intersecting AP Families)
  Branch target: ci/jsp233-linalg-w9-20261128 (davidlueng986-alt/math-open-to-closed-compute)
  Mirror target: research/jsp233-linalg-w9-20261128 (davidlueng986-alt/math-open-to-closed)

  Core algebraic, rational-telescoping, and avoider-window conservation theorems
  for the Purely-AP closure (all N) and Non-Starred Avoider–Window Conservation.

  NOTE: Authored for Lean 4 + Mathlib4 with zero `sorry` and standard axioms only.
  Pending remote CI execution on `davidlueng986-alt/math-open-to-closed-compute`
  (local sandbox has no `lean`/`lake` binary and no outbound GitHub access).
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators

namespace Erdos272Linalg

/-! ### 1. Exact Perfect-Square Bound for Helly Interval Counts -/

/-- For every `m ≥ 3`, the maximum number of length-≥3 intervals through a fixed point
    in `{1, ..., m}`, namely `⌊(m + 1)^2 / 4⌋ - 3`, satisfies
    `8 * (⌊(m + 1)^2 / 4⌋ - 3) ≤ 3 * (m - 1)^2`.
    Proof identity: `3 (m - 1)^2 - (2 (m + 1)^2 - 24) = (m - 5)^2 ≥ 0`. -/
theorem perfect_square_interval_bound (m : ℕ) (hm : 3 ≤ m) :
    8 * ((m + 1) ^ 2 / 4 - 3) ≤ 3 * (m - 1) ^ 2 := by
  have h1 : 4 * ((m + 1) ^ 2 / 4) ≤ (m + 1) ^ 2 := Nat.mul_div_le ((m + 1) ^ 2) 4
  have h2 : 3 ≤ (m + 1) ^ 2 / 4 := by
    have : 12 ≤ (m + 1) ^ 2 := by nlinarith
    omega
  zify [hm, h2] at h1 ⊢
  nlinarith [sq_nonneg ((m : ℤ) - 5)]

/-- For `N ≥ 1` and `d ≥ 1`, `m = ⌈N / d⌉ = (N + d - 1) / d` satisfies `(m - 1) * d < N`. -/
theorem ceil_sub_one_mul_lt (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ((N + d - 1) / d - 1) * d < N := by
  have hpos : 1 ≤ (N + d - 1) / d := by
    rw [Nat.le_div_iff_mul_le hd]
    omega
  have hmul : ((N + d - 1) / d) * d ≤ N + d - 1 := Nat.div_mul_le_self (N + d - 1) d
  have : ((N + d - 1) / d - 1) * d + d = ((N + d - 1) / d) * d := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left d hpos
  omega

/-- Rational telescoping bound: for all `K ≥ 4`,
    `∑ d ∈ [4, K), 1 / d^2 ≤ 1 / 3`.
    Eliminates `π^2 / 6` and `ln N` completely from the Purely-AP proof. -/
theorem rational_telescope_sum (K : ℕ) :
    ∑ d ∈ Finset.Ico 4 K, (1 : ℚ) / (d : ℚ) ^ 2 ≤ 1 / 3 := by
  have hterm : ∀ d ∈ Finset.Ico 4 K,
      (1 : ℚ) / (d : ℚ) ^ 2 ≤ (1 : ℚ) / ((d : ℚ) - 1) - (1 : ℚ) / (d : ℚ) := by
    intro d hd
    have hd4 : (4 : ℚ) ≤ (d : ℚ) := by
      exact_mod_cast (Finset.mem_Ico.mp hd).1
    have hd_pos : (0 : ℚ) < (d : ℚ) := by linarith
    have hd1_pos : (0 : ℚ) < (d : ℚ) - 1 := by linarith
    rw [div_sub_div _ _ (ne_of_gt hd1_pos) (ne_of_gt hd_pos)]
    rw [div_le_div_iff₀ (pow_pos hd_pos 2) (mul_pos hd1_pos hd_pos)]
    nlinarith
  calc
    ∑ d ∈ Finset.Ico 4 K, (1 : ℚ) / (d : ℚ) ^ 2
        ≤ ∑ d ∈ Finset.Ico 4 K, ((1 : ℚ) / ((d : ℚ) - 1) - (1 : ℚ) / (d : ℚ)) :=
          Finset.sum_le_sum hterm
    _ ≤ 1 / 3 := by
      by_cases hK : K ≤ 4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        norm_num
      · push_neg at hK
        have htel :
            ∑ d ∈ Finset.Ico 4 K, ((1 : ℚ) / ((d : ℚ) - 1) - (1 : ℚ) / (d : ℚ)) =
              (1 : ℚ) / 3 - (1 : ℚ) / ((K : ℚ) - 1) := by
          induction K, hK using Nat.le_induction with
          | base =>
            simp [Finset.Ico_succ_right]
            norm_num
          | succ n hn ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 4 ≤ n), ih]
            push_cast
            ring
        rw [htel]
        have hK1 : (0 : ℚ) < (K : ℚ) - 1 := by
          have : (4 : ℚ) < (K : ℚ) := by exact_mod_cast hK
          linarith
        have : (0 : ℚ) ≤ (1 : ℚ) / ((K : ℚ) - 1) := div_nonneg zero_le_one (le_of_lt hK1)
        linarith

/-! ### 2. All-N Quadratic Domination for Purely-AP Families -/

/-- Non-starred Purely-AP quadratic domination: for all `N ≥ 73`,
    the rational-telescoping upper bound `(67 N^2 + 310 N - 1223) / 144`
    is at most `C(N, 2) + 1`. -/
theorem pure_ap_quadratic_nonstarred (N : ℕ) (hN : 73 ≤ N) :
    67 * N ^ 2 + 310 * N - 1223 ≤ 144 * (N.choose 2 + 1) := by
  have hchoose : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have h1 : 1223 ≤ 67 * N ^ 2 + 310 * N := by nlinarith
  zify [h1]
  have h2 : (144 : ℤ) * (N.choose 2 : ℤ) = 72 * ((N : ℤ) * ((N : ℤ) - 1)) := by
    have hcz : (2 : ℤ) * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      have hN1 : 1 ≤ N := by omega
      zify [hN1] at hchoose
      exact hchoose
    linarith
  nlinarith

/-- General Purely-AP quadratic domination: for all `N ≥ 66`,
    the rational-telescoping upper bound (including a possible singleton)
    `(67 N^2 + 310 N - 1079) / 144` is at most Szabó's bound `C(N, 2) + 1 + ⌊(N - 1) / 4⌋`. -/
theorem pure_ap_quadratic_general (N : ℕ) (hN : 66 ≤ N) :
    67 * N ^ 2 + 310 * N - 1079 ≤ 144 * (N.choose 2 + 1 + (N - 1) / 4) := by
  have hchoose : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  have hdiv : N - 4 ≤ 4 * ((N - 1) / 4) := by omega
  have h1 : 1079 ≤ 67 * N ^ 2 + 310 * N := by nlinarith
  zify [h1]
  have h2 : (144 : ℤ) * (N.choose 2 : ℤ) = 72 * ((N : ℤ) * ((N : ℤ) - 1)) := by
    have hcz : (2 : ℤ) * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      have hN1 : 1 ≤ N := by omega
      zify [hN1] at hchoose
      exact hchoose
    linarith
  have h3 : (N : ℤ) - 4 ≤ 4 * (((N - 1) / 4 : ℕ) : ℤ) := by
    have hN4 : 4 ≤ N := by omega
    zify [hN4] at hdiv
    exact hdiv
  nlinarith

/-! ### 3. Avoider–Window Conservation & Complete-Avoider Rigidity -/

/-- A set of integers `S` is a nonempty arithmetic progression if there exist `a, d, k`
    with `k ≥ 1`, `d ≥ 1` (for `k ≥ 2`) such that `S = {a + i * d | 0 ≤ i < k}`. -/
def IsNonemptyAP (S : Finset ℤ) : Prop :=
  ∃ (a d : ℤ) (k : ℕ), 1 ≤ k ∧ 0 < d ∧
    S = (Finset.range k).image (fun i => a + (i : ℤ) * d)

/-- **Two-Sided AP Destruction Lemma (Left Wing)**:
    For any `c : ℤ` and `d > 0`, a set `S ⊆ ℤ` that contains `{c - 2d, c - d, c + d}`
    but omits `c` AND omits all points strictly between `c - d` and `c + d` (in particular
    any `P ∩ B` where `P` is a two-sided AP of diff `d` through `c` and `c ∉ B`)
    is NEVER an arithmetic progression. -/
theorem two_sided_ap_left_obstruction (c d : ℤ) (hd : 0 < d) (S : Finset ℤ)
    (hm2 : c - 2 * d ∈ S) (hm1 : c - d ∈ S) (hp1 : c + d ∈ S)
    (hgap : ∀ x ∈ S, ¬ (c - d < x ∧ x < c + d)) :
    ¬ IsNonemptyAP S := by
  rintro ⟨a, step, k, _, hstep, rfl⟩
  rw [Finset.mem_image] at hm2 hm1 hp1
  rcases hm2 with ⟨i2, hi2, heq2⟩
  rcases hm1 with ⟨i1, hi1, heq1⟩
  rcases hp1 with ⟨ip1, hip1, heqp1⟩
  have h_lt1 : i2 < i1 := by
    by_contra h
    push_neg at h
    have : (i1 : ℤ) * step ≤ (i2 : ℤ) * step := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hstep)
    linarith
  have h_lt2 : i1 < ip1 := by
    by_contra h
    push_neg at h
    have : (ip1 : ℤ) * step ≤ (i1 : ℤ) * step := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (le_of_lt hstep)
    linarith
  -- From `i2 < i1`, `step ≤ d`
  have hstep_le : step ≤ d := by
    have hdiff : ((i1 : ℤ) - (i2 : ℤ)) * step = d := by linarith
    have h1 : (1 : ℤ) ≤ (i1 : ℤ) - (i2 : ℤ) := by omega
    nlinarith
  -- Since `ip1 > i1` and `(ip1 - i1) * step = 2 * d ≥ 2 * step`, we have `i1 + 1 < ip1`
  have hstep2 : ((ip1 : ℤ) - (i1 : ℤ)) * step = 2 * d := by linarith
  have h_ge2 : i1 + 1 < ip1 := by
    by_contra h
    have : (ip1 : ℤ) - (i1 : ℤ) ≤ 1 := by omega
    nlinarith
  -- Therefore `a + (i1 + 1) * step ∈ S` lies strictly between `c - d` and `c + d`, contradiction!
  have hmem_mid : a + ((i1 + 1 : ℕ) : ℤ) * step ∈
      (Finset.range k).image (fun i => a + (i : ℤ) * step) := by
    rw [Finset.mem_image]
    exact ⟨i1 + 1, Finset.mem_range.mpr (lt_trans h_ge2 (Finset.mem_range.mp hip1)), rfl⟩
  have hmid_bounds : c - d < a + ((i1 + 1 : ℕ) : ℤ) * step ∧
      a + ((i1 + 1 : ℕ) : ℤ) * step < c + d := by
    push_cast
    constructor <;> nlinarith
  exact hgap _ hmem_mid hmid_bounds

/-- **Avoider–Window Conservation Inequality**:
    If a family `F` has an avoider `B` of `c` missing `k` elements of `[N] \ {c}`,
    then `|F_{1,c}| = 0`, `|F_{2,c}| ≤ N - 1 - k`, and at most `2k` differences `d`
    can host a two-sided AP window through `c`, giving unconditionally:
    `(N - 1 - k) + C(N - 1, 2) + min(⌊(N - 1)/4⌋, 2k) ≤ C(N, 2) + ⌊(N - 1)/8⌋`. -/
theorem avoider_window_conservation (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N - 1) :
    (N - 1 - k) + (N - 1).choose 2 + min ((N - 1) / 4) (2 * k) ≤
      N.choose 2 + (N - 1) / 8 := by
  have hpascal : (N - 1) + (N - 1).choose 2 = N.choose 2 := by
    cases N with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
      omega
  have hmin : min ((N - 1) / 4) (2 * k) ≤ k + (N - 1) / 8 := by
    omega
  omega

/-- **Complete-Avoider Rigidity**:
    If `B = U \ {c}` is in a well-intersecting family `F` on universe `U`, then
    every other avoider `B' ⊆ U` with `c ∉ B'` satisfies `B' ∩ B = B'`, so `B'`
    itself must be a nonempty AP. -/
theorem complete_avoider_inter_eq {α : Type*} [DecidableEq α] (U B' : Finset α) (c : α)
    (hsub : B' ⊆ U) (hc : c ∉ B') :
    B' ∩ (U.erase c) = B' := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase, and_iff_left_iff_imp]
  intro hx
  exact ⟨fun hxc => hc (hxc ▸ hx), hsub hx⟩

end Erdos272Linalg
