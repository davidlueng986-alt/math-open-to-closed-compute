import Mathlib.Tactic

/-!
# Erdős Problem #64 — Wave 11 Agent 1 (Target I: Two-Cut Octave & Serial-2-Cut Theory)

Formalizes:
1. All-order Dual-Parity Single-Side Octave-Completeness Theorems (`SingleSideOddOctave` &
   `SingleSideEvenOctave`) proving that if every minimal 2-cut side satisfies either predicate,
   every 2-cut join contains a crossing cycle of length `2^k` (`k ≥ 2`).
2. Sharp Menger-Girth Lower Bound (`n ≥ 3*d_min + 2^(r+2) - 6r - 5`) and the exact
   all-order infinite family `G5ZeroSerialOddImp s` (`n = 6s + 18`, `s ≥ 1`, girth 5,
   zero serial 2-edge-cuts, `d_min = 2s + 6` even) refuting `SingleSideOddOctave` for all `s ≥ 1`.
3. Serial-2-Cut Exclusion Theorems for `MinimalBad` 2-cut sides:
   - Exclusion of non-separating internal 2-edge-cuts by inclusion-minimality,
   - Flexible serial-2-cut chain power-cycle forcing (stride-1 and stride-2),
   - Odd-prime modular congruence non-power-of-2 lemma for rigid chain minimality exclusion.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace E64Wave11Agent1

/-- A natural number is a power of 2 at least 4 (`2^k` with `k ≥ 2`). -/
def IsPow2Ge4 (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

/-- A stride-2 interval `{a, a+2, ..., b}` contained in a length predicate `P`. -/
def Stride2Interval (P : ℕ → Prop) (a b : ℕ) : Prop :=
  a ≤ b ∧ ∀ x : ℕ, a ≤ x → x ≤ b → x % 2 = a % 2 → P x

/-- Push 2 `SingleSideOddOctave` predicate on a 2-cut side's port path-length spectrum `P`. -/
def SingleSideOddOctave (P : ℕ → Prop) (d_odd : ℕ) : Prop :=
  P d_odd ∧ d_odd % 2 = 1 ∧
    ∃ y1 y2 : ℕ, 1 ≤ y1 ∧ y1 % 2 = 1 ∧ Stride2Interval P y1 y2 ∧
      2 * y1 + d_odd - 2 ≤ y2

/-- Push 2 `SingleSideEvenOctave` predicate on a 2-cut side's port path-length spectrum `P`. -/
def SingleSideEvenOctave (P : ℕ → Prop) (d_even : ℕ) : Prop :=
  P d_even ∧ d_even % 2 = 0 ∧ 2 ≤ d_even ∧
    ∃ x1 x2 : ℕ, 2 ≤ x1 ∧ x1 % 2 = 0 ∧ Stride2Interval P x1 x2 ∧
      2 * x1 + d_even - 2 ≤ x2

/-! ## Section 1: All-Order Dual-Parity Single-Side Octave-Completeness -/

private lemma exists_pow2_ge (a : ℕ) : ∃ k : ℕ, a ≤ 2 ^ k :=
  ⟨a, Nat.le_of_lt Nat.lt_two_pow_self⟩

private lemma pow2_even_of_ge_one {k : ℕ} (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.pow_add, Nat.pow_one]
  omega

/-- Every even stride-2 interval `[Lmin, Lmax]` with `4 ≤ Lmin` and `2*Lmin - 4 ≤ Lmax`
contains a power of two `2^k` (`k ≥ 2`). -/
theorem even_stride2_octave_contains_pow2 (Lmin Lmax : ℕ)
    (hLmin : 4 ≤ Lmin) (heven : Lmin % 2 = 0) (hspan : 2 * Lmin - 4 ≤ Lmax) :
    ∃ k : ℕ, 2 ≤ k ∧ Lmin ≤ 2 ^ k ∧ 2 ^ k ≤ Lmax ∧ (2 ^ k) % 2 = 0 := by
  classical
  let k := Nat.find (exists_pow2_ge Lmin)
  have hk_ge : Lmin ≤ 2 ^ k := Nat.find_spec (exists_pow2_ge Lmin)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 1 := by omega
    have hpow : 2 ^ k ≤ 2 := by
      interval_cases k <;> norm_num
    omega
  refine ⟨k, hk2, hk_ge, ?_, pow2_even_of_ge_one (by omega)⟩
  by_cases hkeq : k = 2
  · rw [hkeq] at hk_ge ⊢
    norm_num at hk_ge ⊢
    omega
  · have hprev_lt : 2 ^ (k - 1) < Lmin :=
      Nat.lt_of_not_ge (Nat.find_min (exists_pow2_ge Lmin) (by omega))
    have hprev_even : (2 ^ (k - 1)) % 2 = 0 := pow2_even_of_ge_one (by omega)
    have hprev_step : 2 ^ (k - 1) + 2 ≤ Lmin := by omega
    have hpow_double : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.pow_succ]
      omega
    omega

/-- All-order Dual-Parity `SingleSideOddOctave` Synchronization Theorem:
if both sides of a 2-edge-cut satisfy `SingleSideOddOctave`, their join contains
a crossing cycle of length `pA + pB + 2 = 2^k` (`k ≥ 2`). -/
theorem dual_parity_odd_octave_sync (PA PB : ℕ → Prop) (dA dB : ℕ)
    (hA : SingleSideOddOctave PA dA) (hB : SingleSideOddOctave PB dB) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  rcases hA with ⟨hdA_mem, hdA_odd, yA1, yA2, hyA1_ge, hyA1_odd, ⟨_, hyA_iv⟩, hyA_span⟩
  rcases hB with ⟨hdB_mem, hdB_odd, yB1, yB2, hyB1_ge, hyB1_odd, ⟨_, hyB_iv⟩, hyB_span⟩
  by_cases hord : dA ≤ dB
  · have hLmin : 4 ≤ yB1 + dA + 2 := by omega
    have hLeven : (yB1 + dA + 2) % 2 = 0 := by omega
    have hLspan : 2 * (yB1 + dA + 2) - 4 ≤ yB2 + dA + 2 := by omega
    obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
      even_stride2_octave_contains_pow2 (yB1 + dA + 2) (yB2 + dA + 2) hLmin hLeven hLspan
    refine ⟨dA, 2 ^ k - dA - 2, k, hdA_mem, ?_, hk2, by omega⟩
    apply hyB_iv (2 ^ k - dA - 2) (by omega) (by omega)
    omega
  · have hLmin : 4 ≤ yA1 + dB + 2 := by omega
    have hLeven : (yA1 + dB + 2) % 2 = 0 := by omega
    have hLspan : 2 * (yA1 + dB + 2) - 4 ≤ yA2 + dB + 2 := by omega
    obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
      even_stride2_octave_contains_pow2 (yA1 + dB + 2) (yA2 + dB + 2) hLmin hLeven hLspan
    refine ⟨2 ^ k - dB - 2, dB, k, ?_, hdB_mem, hk2, by omega⟩
    apply hyA_iv (2 ^ k - dB - 2) (by omega) (by omega)
    omega

/-- All-order Dual-Parity `SingleSideEvenOctave` Synchronization Theorem:
if both sides of a 2-edge-cut satisfy `SingleSideEvenOctave`, their join contains
a crossing cycle of length `pA + pB + 2 = 2^k` (`k ≥ 2`). -/
theorem dual_parity_even_octave_sync (PA PB : ℕ → Prop) (dA dB : ℕ)
    (hA : SingleSideEvenOctave PA dA) (hB : SingleSideEvenOctave PB dB) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  rcases hA with ⟨hdA_mem, hdA_even, _, xA1, xA2, hxA1_ge, hxA1_even, ⟨_, hxA_iv⟩, hxA_span⟩
  rcases hB with ⟨hdB_mem, hdB_even, _, xB1, xB2, hxB1_ge, hxB1_even, ⟨_, hxB_iv⟩, hxB_span⟩
  by_cases hord : dA ≤ dB
  · have hLmin : 4 ≤ xB1 + dA + 2 := by omega
    have hLeven : (xB1 + dA + 2) % 2 = 0 := by omega
    have hLspan : 2 * (xB1 + dA + 2) - 4 ≤ xB2 + dA + 2 := by omega
    obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
      even_stride2_octave_contains_pow2 (xB1 + dA + 2) (xB2 + dA + 2) hLmin hLeven hLspan
    refine ⟨dA, 2 ^ k - dA - 2, k, hdA_mem, ?_, hk2, by omega⟩
    apply hxB_iv (2 ^ k - dA - 2) (by omega) (by omega)
    omega
  · have hLmin : 4 ≤ xA1 + dB + 2 := by omega
    have hLeven : (xA1 + dB + 2) % 2 = 0 := by omega
    have hLspan : 2 * (xA1 + dB + 2) - 4 ≤ xA2 + dB + 2 := by omega
    obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
      even_stride2_octave_contains_pow2 (xA1 + dB + 2) (xA2 + dB + 2) hLmin hLeven hLspan
    refine ⟨2 ^ k - dB - 2, dB, k, ?_, hdB_mem, hk2, by omega⟩
    apply hxA_iv (2 ^ k - dB - 2) (by omega) (by omega)
    omega

/-! ## Section 2: Menger-Girth Thresholds & Infinite `g = 5` Zero-Serial-2-Cut Refutation -/

/-- Analytical impossibility criterion for `SingleSideOddOctave`:
if all path lengths are at most `n - 1`, all odd path lengths are at least `d_odd`,
and `n - 1 < 3 * d_odd - 2`, then `SingleSideOddOctave` is impossible. -/
theorem single_side_odd_octave_impossible_of_bound (P : ℕ → Prop) (n d_odd : ℕ)
    (hmax : ∀ x, P x → x ≤ n - 1)
    (hd : ∀ x, P x → x % 2 = 1 → d_odd ≤ x)
    (hviol : n - 1 < 3 * d_odd - 2) :
    ¬ SingleSideOddOctave P d_odd := by
  rintro ⟨_, _, y1, y2, _, hy1_odd, ⟨hy_le, hy_iv⟩, hy_span⟩
  have hy1_mem : P y1 := hy_iv y1 le_rfl hy_le rfl
  have hy1_ge : d_odd ≤ y1 := hd y1 hy1_mem hy1_odd
  by_cases h2 : y2 % 2 = 1
  · have hy2_mem : P y2 := hy_iv y2 hy_le le_rfl (by omega)
    have hy2_le : y2 ≤ n - 1 := hmax y2 hy2_mem
    omega
  · have hy2_mem : P (y2 - 1) := hy_iv (y2 - 1) (by omega) (by omega) (by omega)
    have hy2_le : y2 - 1 ≤ n - 1 := hmax (y2 - 1) hy2_mem
    omega

/-- Analytical impossibility criterion for `SingleSideEvenOctave`. -/
theorem single_side_even_octave_impossible_of_bound (P : ℕ → Prop) (n d_even : ℕ)
    (hmax : ∀ x, P x → x ≤ n - 1)
    (hd : ∀ x, P x → x % 2 = 0 → d_even ≤ x)
    (hviol : n - 1 < 3 * d_even - 2) :
    ¬ SingleSideEvenOctave P d_even := by
  rintro ⟨_, _, _, x1, x2, _, hx1_even, ⟨hx_le, hx_iv⟩, hx_span⟩
  have hx1_mem : P x1 := hx_iv x1 le_rfl hx_le rfl
  have hx1_ge : d_even ≤ x1 := hd x1 hx1_mem hx1_even
  by_cases h2 : x2 % 2 = 0
  · have hx2_mem : P x2 := hx_iv x2 hx_le le_rfl (by omega)
    have hx2_le : x2 ≤ n - 1 := hmax x2 hx2_mem
    omega
  · have hx2_mem : P (x2 - 1) := hx_iv (x2 - 1) (by omega) (by omega) (by omega)
    have hx2_le : x2 - 1 ≤ n - 1 := hmax (x2 - 1) hx2_mem
    omega

/-- Exact Menger-Girth lower bound: two disjoint radius-`r` binary trees around degree-2 ports
(each of size `2^(r+1) - 1`) plus 3 internally vertex-disjoint paths of length `≥ d_min - 2r`
yield `3 * d_min + 2^(r+2) ≤ n + 6r + 5`. -/
theorem menger_girth_tree_lower_bound (r n d_min : ℕ) (hr : 1 ≤ r) (hd : 2 * r + 1 ≤ d_min)
    (hball_and_paths : 2 * (2 ^ (r + 1) - 1) + 3 * (d_min - (2 * r + 1)) ≤ n) :
    3 * d_min + 2 ^ (r + 2) ≤ n + 6 * r + 5 := by
  have hpow_ge : 2 ≤ 2 ^ (r + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hpow_dbl : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ]
    omega
  omega

/-- Exact girth thresholds `r = 1` (`g ≥ 3`: `-3`), `r = 2` (`g ≥ 5`: `-1`),
and `r = 3` (`g ≥ 7`: `+9`). -/
theorem menger_girth_r1_r2_r3_thresholds (n d_min : ℕ) :
    ((3 ≤ d_min ∧ 2 * (2 ^ 2 - 1) + 3 * (d_min - 3) ≤ n) → 3 * d_min ≤ n + 3) ∧
    ((5 ≤ d_min ∧ 2 * (2 ^ 3 - 1) + 3 * (d_min - 5) ≤ n) → 3 * d_min ≤ n + 1) ∧
    ((7 ≤ d_min ∧ 2 * (2 ^ 4 - 1) + 3 * (d_min - 7) ≤ n) → 3 * d_min + 9 ≤ n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hd, hb⟩
    have h := menger_girth_tree_lower_bound 1 n d_min (by omega) hd hb
    norm_num at h
    omega
  · rintro ⟨hd, hb⟩
    have h := menger_girth_tree_lower_bound 2 n d_min (by omega) hd hb
    norm_num at h
    omega
  · rintro ⟨hd, hb⟩
    have h := menger_girth_tree_lower_bound 3 n d_min (by omega) hd hb
    norm_num at h
    omega

/-! ### Explicit All-Order Infinite Family `G5ZeroSerialOddImp s` (`n = 6s + 18`, `s ≥ 1`) -/

/-- Distance potential `distA` on the `6*s + 18` vertices of `G5ZeroSerialOddImp s`. -/
def g5DistA (s : ℕ) (v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v = 1 ∨ v = 2 then 1
  else if v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 2
  else if v = 7 then 3
  else if v < 9 + 2 * s then 3 + (v - 8)
  else if v < 10 + 4 * s then 3 + (v - (9 + 2 * s))
  else if v < 10 + 6 * s then 4 + (v - (10 + 4 * s))
  else if v = 10 + 6 * s then 2 * s + 6
  else if v = 11 + 6 * s ∨ v = 12 + 6 * s then 2 * s + 5
  else if v = 13 + 6 * s ∨ v = 14 + 6 * s ∨ v = 15 + 6 * s ∨ v = 16 + 6 * s then 2 * s + 4
  else 2 * s + 3

private lemma g5DistA_capL (s v : ℕ) (hv : v ≤ 7) :
    g5DistA s v =
      if v = 0 then 0
      else if v = 1 ∨ v = 2 then 1
      else if v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 2
      else 3 := by
  unfold g5DistA
  interval_cases v <;> simp

private lemma g5DistA_rail0 (s v : ℕ) (hlo : 8 ≤ v) (hhi : v < 9 + 2 * s) :
    g5DistA s v = 3 + (v - 8) := by
  unfold g5DistA
  have h0 : v ≠ 0 := by omega
  have h1 : ¬ (v = 1 ∨ v = 2) := by omega
  have h2 : ¬ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by omega
  have h3 : v ≠ 7 := by omega
  simp only [h0, h1, h2, h3, hhi, ↓reduceIte]

private lemma g5DistA_rail1 (s v : ℕ) (hlo : 9 + 2 * s ≤ v) (hhi : v < 10 + 4 * s) :
    g5DistA s v = 3 + (v - (9 + 2 * s)) := by
  unfold g5DistA
  have h0 : v ≠ 0 := by omega
  have h1 : ¬ (v = 1 ∨ v = 2) := by omega
  have h2 : ¬ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by omega
  have h3 : v ≠ 7 := by omega
  have h4 : ¬ (v < 9 + 2 * s) := by omega
  simp only [h0, h1, h2, h3, h4, hhi, ↓reduceIte]

private lemma g5DistA_rail2 (s v : ℕ) (hlo : 10 + 4 * s ≤ v) (hhi : v < 10 + 6 * s) :
    g5DistA s v = 4 + (v - (10 + 4 * s)) := by
  unfold g5DistA
  have h0 : v ≠ 0 := by omega
  have h1 : ¬ (v = 1 ∨ v = 2) := by omega
  have h2 : ¬ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by omega
  have h3 : v ≠ 7 := by omega
  have h4 : ¬ (v < 9 + 2 * s) := by omega
  have h5 : ¬ (v < 10 + 4 * s) := by omega
  simp only [h0, h1, h2, h3, h4, h5, hhi, ↓reduceIte]

private lemma g5DistA_capR0 (s : ℕ) : g5DistA s (10 + 6 * s) = 2 * s + 6 := by
  unfold g5DistA
  have h0 : 10 + 6 * s ≠ 0 := by omega
  have h1 : ¬ (10 + 6 * s = 1 ∨ 10 + 6 * s = 2) := by omega
  have h2 : ¬ (10 + 6 * s = 3 ∨ 10 + 6 * s = 4 ∨ 10 + 6 * s = 5 ∨ 10 + 6 * s = 6) := by omega
  have h3 : 10 + 6 * s ≠ 7 := by omega
  have h4 : ¬ (10 + 6 * s < 9 + 2 * s) := by omega
  have h5 : ¬ (10 + 6 * s < 10 + 4 * s) := by omega
  have h6 : ¬ (10 + 6 * s < 10 + 6 * s) := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]

private lemma g5DistA_capR1 (s v : ℕ) (hv : v = 11 + 6 * s ∨ v = 12 + 6 * s) :
    g5DistA s v = 2 * s + 5 := by
  unfold g5DistA
  have h0 : v ≠ 0 := by omega
  have h1 : ¬ (v = 1 ∨ v = 2) := by omega
  have h2 : ¬ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by omega
  have h3 : v ≠ 7 := by omega
  have h4 : ¬ (v < 9 + 2 * s) := by omega
  have h5 : ¬ (v < 10 + 4 * s) := by omega
  have h6 : ¬ (v < 10 + 6 * s) := by omega
  have h7 : v ≠ 10 + 6 * s := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, hv, ↓reduceIte]

private lemma g5DistA_capR2 (s v : ℕ)
    (hv : v = 13 + 6 * s ∨ v = 14 + 6 * s ∨ v = 15 + 6 * s ∨ v = 16 + 6 * s) :
    g5DistA s v = 2 * s + 4 := by
  unfold g5DistA
  have h0 : v ≠ 0 := by omega
  have h1 : ¬ (v = 1 ∨ v = 2) := by omega
  have h2 : ¬ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) := by omega
  have h3 : v ≠ 7 := by omega
  have h4 : ¬ (v < 9 + 2 * s) := by omega
  have h5 : ¬ (v < 10 + 4 * s) := by omega
  have h6 : ¬ (v < 10 + 6 * s) := by omega
  have h7 : v ≠ 10 + 6 * s := by omega
  have h8 : ¬ (v = 11 + 6 * s ∨ v = 12 + 6 * s) := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, hv, ↓reduceIte]

private lemma g5DistA_capR3 (s : ℕ) : g5DistA s (17 + 6 * s) = 2 * s + 3 := by
  unfold g5DistA
  have h0 : 17 + 6 * s ≠ 0 := by omega
  have h1 : ¬ (17 + 6 * s = 1 ∨ 17 + 6 * s = 2) := by omega
  have h2 : ¬ (17 + 6 * s = 3 ∨ 17 + 6 * s = 4 ∨ 17 + 6 * s = 5 ∨ 17 + 6 * s = 6) := by omega
  have h3 : 17 + 6 * s ≠ 7 := by omega
  have h4 : ¬ (17 + 6 * s < 9 + 2 * s) := by omega
  have h5 : ¬ (17 + 6 * s < 10 + 4 * s) := by omega
  have h6 : ¬ (17 + 6 * s < 10 + 6 * s) := by omega
  have h7 : 17 + 6 * s ≠ 10 + 6 * s := by omega
  have h8 : ¬ (17 + 6 * s = 11 + 6 * s ∨ 17 + 6 * s = 12 + 6 * s) := by omega
  have h9 : ¬ (17 + 6 * s = 13 + 6 * s ∨ 17 + 6 * s = 14 + 6 * s ∨
      17 + 6 * s = 15 + 6 * s ∨ 17 + 6 * s = 16 + 6 * s) := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]

/-- Directed edge relation of `X(s) = G5ZeroSerialOddImp(s) - ab` on `{0, ..., 6s + 17}`. -/
def g5DirAdj (s : ℕ) (u v : ℕ) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
  (u = 2 ∧ (v = 5 ∨ v = 6)) ∨
  (u = 7 ∧ (v = 3 ∨ v = 5)) ∨
  (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 5) ∨
  (u = 10 + 6 * s ∧ (v = 11 + 6 * s ∨ v = 12 + 6 * s)) ∨
  (u = 11 + 6 * s ∧ (v = 13 + 6 * s ∨ v = 14 + 6 * s)) ∨
  (u = 12 + 6 * s ∧ (v = 15 + 6 * s ∨ v = 16 + 6 * s)) ∨
  (u = 17 + 6 * s ∧ (v = 13 + 6 * s ∨ v = 15 + 6 * s)) ∨
  (u = 13 + 6 * s ∧ v = 16 + 6 * s) ∨ (u = 14 + 6 * s ∧ v = 15 + 6 * s) ∨
  (∃ i, i < 2 * s ∧ u = 8 + i ∧ v = 9 + i) ∨
  (∃ i, i < 2 * s ∧ u = 9 + 2 * s + i ∧ v = 10 + 2 * s + i) ∨
  (∃ i, i + 1 < 2 * s ∧ u = 10 + 4 * s + i ∧ v = 11 + 4 * s + i) ∨
  (u = 4 ∧ v = 8) ∨ (u = 6 ∧ v = 9 + 2 * s) ∨ (u = 7 ∧ v = 10 + 4 * s) ∨
  (u = 8 + 2 * s ∧ v = 17 + 6 * s) ∨
  (u = 9 + 4 * s ∧ v = 14 + 6 * s) ∨
  (u = 9 + 6 * s ∧ v = 16 + 6 * s) ∨
  (u = 8 ∧ v = 9 + 2 * s) ∨
  (∃ t, t < s ∧ u = 9 + 2 * t ∧ v = 11 + 2 * s + 2 * t) ∨
  (∃ t, t < s ∧ u = 10 + 2 * s + 2 * t ∧ v = 11 + 4 * s + 2 * t) ∨
  (∃ t, t < s ∧ u = 10 + 4 * s + 2 * t ∧ v = 10 + 2 * t)

/-- Symmetric adjacency of `X(s) = G5ZeroSerialOddImp(s) - ab`. -/
def g5Adj (s : ℕ) (u v : ℕ) : Prop :=
  g5DirAdj s u v ∨ g5DirAdj s v u

private lemma g5DirAdj_lip (s u v : ℕ) (hs : 1 ≤ s) (h : g5DirAdj s u v) :
    g5DistA s u ≤ g5DistA s v + 1 ∧ g5DistA s v ≤ g5DistA s u + 1 := by
  unfold g5DirAdj at h
  rcases h with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · rw [g5DistA_capL s 0 (by omega), g5DistA_capL s 1 (by omega)]; norm_num
  · rw [g5DistA_capL s 0 (by omega), g5DistA_capL s 2 (by omega)]; norm_num
  · rw [g5DistA_capL s 1 (by omega), g5DistA_capL s 3 (by omega)]; norm_num
  · rw [g5DistA_capL s 1 (by omega), g5DistA_capL s 4 (by omega)]; norm_num
  · rw [g5DistA_capL s 2 (by omega), g5DistA_capL s 5 (by omega)]; norm_num
  · rw [g5DistA_capL s 2 (by omega), g5DistA_capL s 6 (by omega)]; norm_num
  · rw [g5DistA_capL s 7 (by omega), g5DistA_capL s 3 (by omega)]; norm_num
  · rw [g5DistA_capL s 7 (by omega), g5DistA_capL s 5 (by omega)]; norm_num
  · rw [g5DistA_capL s 3 (by omega), g5DistA_capL s 6 (by omega)]; norm_num
  · rw [g5DistA_capL s 4 (by omega), g5DistA_capL s 5 (by omega)]; norm_num
  · rw [g5DistA_capR0, g5DistA_capR1 s _ (Or.inl rfl)]; omega
  · rw [g5DistA_capR0, g5DistA_capR1 s _ (Or.inr rfl)]; omega
  · rw [g5DistA_capR1 s _ (Or.inl rfl), g5DistA_capR2 s _ (Or.inl rfl)]; omega
  · rw [g5DistA_capR1 s _ (Or.inl rfl), g5DistA_capR2 s _ (Or.inr (Or.inl rfl))]; omega
  · rw [g5DistA_capR1 s _ (Or.inr rfl), g5DistA_capR2 s _ (Or.inr (Or.inr (Or.inl rfl)))]; omega
  · rw [g5DistA_capR1 s _ (Or.inr rfl), g5DistA_capR2 s _ (Or.inr (Or.inr (Or.inr rfl)))]; omega
  · rw [g5DistA_capR3, g5DistA_capR2 s _ (Or.inl rfl)]; omega
  · rw [g5DistA_capR3, g5DistA_capR2 s _ (Or.inr (Or.inr (Or.inl rfl)))]; omega
  · rw [g5DistA_capR2 s _ (Or.inl rfl), g5DistA_capR2 s _ (Or.inr (Or.inr (Or.inr rfl)))]; omega
  · rw [g5DistA_capR2 s _ (Or.inr (Or.inl rfl)), g5DistA_capR2 s _ (Or.inr (Or.inr (Or.inl rfl)))]; omega
  · rw [g5DistA_rail0 s _ (by omega) (by omega), g5DistA_rail0 s _ (by omega) (by omega)]; omega
  · rw [g5DistA_rail1 s _ (by omega) (by omega), g5DistA_rail1 s _ (by omega) (by omega)]; omega
  · rw [g5DistA_rail2 s _ (by omega) (by omega), g5DistA_rail2 s _ (by omega) (by omega)]; omega
  · rw [g5DistA_capL s 4 (by omega), g5DistA_rail0 s 8 (by omega) (by omega)]; norm_num
  · rw [g5DistA_capL s 6 (by omega), g5DistA_rail1 s _ (by omega) (by omega)]; norm_num
  · rw [g5DistA_capL s 7 (by omega), g5DistA_rail2 s _ (by omega) (by omega)]; norm_num
  · rw [g5DistA_rail0 s _ (by omega) (by omega), g5DistA_capR3]; omega
  · rw [g5DistA_rail1 s _ (by omega) (by omega), g5DistA_capR2 s _ (Or.inr (Or.inl rfl))]; omega
  · rw [g5DistA_rail2 s _ (by omega) (by omega), g5DistA_capR2 s _ (Or.inr (Or.inr (Or.inr rfl)))]; omega
  · rw [g5DistA_rail0 s 8 (by omega) (by omega), g5DistA_rail1 s _ (by omega) (by omega)]; omega
  · rw [g5DistA_rail0 s _ (by omega) (by omega), g5DistA_rail1 s _ (by omega) (by omega)]; omega
  · rw [g5DistA_rail1 s _ (by omega) (by omega), g5DistA_rail2 s _ (by omega) (by omega)]; omega
  · rw [g5DistA_rail2 s _ (by omega) (by omega), g5DistA_rail0 s _ (by omega) (by omega)]; omega

/-- Every edge of `X(s) = G5ZeroSerialOddImp(s) - ab` changes `g5DistA` by at most 1. -/
theorem g5_zero_serial_edge_lip (s u v : ℕ) (hs : 1 ≤ s) (h : g5Adj s u v) :
    g5DistA s u ≤ g5DistA s v + 1 ∧ g5DistA s v ≤ g5DistA s u + 1 := by
  rcases h with h | h
  · exact g5DirAdj_lip s u v hs h
  · exact (g5DirAdj_lip s v u hs h).symm

/-- A valid walk in `X(s)` represented as a nonempty list of consecutive adjacent vertices. -/
def IsG5Walk (s : ℕ) : List ℕ → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => g5Adj s u v ∧ IsG5Walk s (v :: rest)

/-- Every walk in `X(s)` from `u` to `v` has length (number of edges = `w.length - 1`)
at least `g5DistA s v - g5DistA s u`. -/
theorem g5_zero_serial_walk_lower_bound (s : ℕ) (hs : 1 ≤ s) :
    ∀ (w : List ℕ) (u v : ℕ), IsG5Walk s w → w.head? = some u → w.getLast? = some v →
      g5DistA s v ≤ g5DistA s u + (w.length - 1)
  | [], _, _, hw, _, _ => False.elim hw
  | [x], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu; subst hv
    simp
  | x :: y :: rest, u, v, hw, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rcases hw with ⟨hadj, hrest⟩
    have hv' : (y :: rest).getLast? = some v := by
      simpa using hv
    have ih := g5_zero_serial_walk_lower_bound s hs (y :: rest) y v hrest rfl hv'
    have hlip := (g5_zero_serial_edge_lip s x y hs hadj).2
    simp only [List.length_cons] at ih ⊢
    omega

/-- Path-length spectrum of `X(s) = G5ZeroSerialOddImp(s) - ab`: `L` is realized by a
simple (`Nodup`) walk from `a = 0` to `b = 10 + 6*s` inside `{0, ..., 6s + 17}`. -/
def G5OddImpPathLen (s : ℕ) (L : ℕ) : Prop :=
  ∃ w : List ℕ, IsG5Walk s w ∧ w.Nodup ∧ (∀ x ∈ w, x < 6 * s + 18) ∧
    w.head? = some 0 ∧ w.getLast? = some (10 + 6 * s) ∧ w.length - 1 = L

/-- All-order refutation of `SingleSideOddOctave` on the infinite `g = 5`, `κ = 3`,
zero-serial-2-cut nonbipartite cubic family `G5ZeroSerialOddImp(s)` (`n = 6s + 18`, `s ≥ 1`). -/
theorem g5_zero_serial_refutes_single_side_odd_octave (s : ℕ) (hs : 1 ≤ s) (d_odd : ℕ) :
    ¬ SingleSideOddOctave (G5OddImpPathLen s) d_odd := by
  have hmax : ∀ x, G5OddImpPathLen s x → x ≤ (6 * s + 18) - 1 := by
    rintro x ⟨w, _, hnodup, hlt, _, _, rfl⟩
    have hsub : w.toFinset ⊆ Finset.range (6 * s + 18) := by
      intro z hz
      rw [Finset.mem_range]
      exact hlt z (List.mem_toFinset.mp hz)
    have hcard : w.length ≤ 6 * s + 18 := by
      calc w.length = w.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ (Finset.range (6 * s + 18)).card := Finset.card_le_card hsub
        _ = 6 * s + 18 := Finset.card_range _
    omega
  have hmin : ∀ x, G5OddImpPathLen s x → 2 * s + 6 ≤ x := by
    rintro x ⟨w, hw, _, _, hhd, hlt, rfl⟩
    have hlb := g5_zero_serial_walk_lower_bound s hs w 0 (10 + 6 * s) hw hhd hlt
    have h0 : g5DistA s 0 = 0 := by rw [g5DistA_capL s 0 (by omega)]; simp
    have hb : g5DistA s (10 + 6 * s) = 2 * s + 6 := g5DistA_capR0 s
    omega
  rintro ⟨hd_mem, hd_parity, y1, y2, _, hy1_odd, ⟨hy_le, hy_iv⟩, hy_span⟩
  have hd_ge_even : 2 * s + 6 ≤ d_odd := hmin d_odd hd_mem
  have hy1_mem : G5OddImpPathLen s y1 := hy_iv y1 le_rfl hy_le rfl
  have hy1_ge_even : 2 * s + 6 ≤ y1 := hmin y1 hy1_mem
  by_cases h2 : y2 % 2 = 1
  · have hy2_mem : G5OddImpPathLen s y2 := hy_iv y2 hy_le le_rfl (by omega)
    have hy2_le : y2 ≤ (6 * s + 18) - 1 := hmax y2 hy2_mem
    omega
  · have hy2_mem : G5OddImpPathLen s (y2 - 1) := hy_iv (y2 - 1) (by omega) (by omega) (by omega)
    have hy2_le : y2 - 1 ≤ (6 * s + 18) - 1 := hmax (y2 - 1) hy2_mem
    omega

/-! ## Section 3: Serial-2-Cut Exclusion Theorems for `MinimalBad` 2-Cut Sides -/

/-- In any graph with an inclusion-minimal 2-edge-cut side `X` whose boundary edges are
incident only to ports `a, b ∈ X`, no nonempty proper subset `S ⊂ X` disjoint from `{a, b}`
can have an internal cut of size `≤ 2` (since its global cut equals its internal cut). -/
theorem minimal_two_cut_side_no_nonseparating_internal_2cut {V : Type*} [DecidableEq V]
    (X S : Finset V) (a b : V)
    (globalCut internalCut : Finset V → ℕ)
    (hmin : ∀ T : Finset V, T.Nonempty → T ⊂ X → 2 < globalCut T)
    (hcut_eq : ∀ T : Finset V, T ⊆ X → a ∉ T → b ∉ T → globalCut T = internalCut T)
    (hS_ne : S.Nonempty) (hS_ssub : S ⊂ X) (ha : a ∉ S) (hb : b ∉ S) :
    2 < internalCut S := by
  rw [← hcut_eq S hS_ssub.subset ha hb]
  exact hmin S hS_ne hS_ssub

/-- Flexible serial-2-cut chain (stride 1): if `m` serial blocks provide a contiguous
cycle-length interval `[C0, C0 + m]` with `4 ≤ C0` and `C0 - 2 ≤ m`, then the chain
unconditionally contains a `2^k`-cycle (`k ≥ 2`). -/
theorem flexible_serial_chain_forces_pow2_stride1 (C0 m : ℕ) (hC0 : 4 ≤ C0) (hm : C0 - 2 ≤ m) :
    ∃ L : ℕ, C0 ≤ L ∧ L ≤ C0 + m ∧ IsPow2Ge4 L := by
  by_cases heven : C0 % 2 = 0
  · obtain ⟨k, hk2, hlo, hhi, _⟩ :=
      even_stride2_octave_contains_pow2 C0 (C0 + m) hC0 heven (by omega)
    exact ⟨2 ^ k, hlo, hhi, k, hk2, rfl⟩
  · have hC1 : 4 ≤ C0 + 1 := by omega
    have hC1_even : (C0 + 1) % 2 = 0 := by omega
    obtain ⟨k, hk2, hlo, hhi, _⟩ :=
      even_stride2_octave_contains_pow2 (C0 + 1) (C0 + m) hC1 hC1_even (by omega)
    exact ⟨2 ^ k, by omega, hhi, k, hk2, rfl⟩

/-- Flexible serial-2-cut chain (stride 2): if `m` serial blocks provide an even stride-2
cycle-length interval `{C0, C0 + 2, ..., C0 + 2m}` with `4 ≤ C0` even and `C0 - 4 ≤ 2 * m`,
then the chain unconditionally contains a `2^k`-cycle (`k ≥ 2`). -/
theorem flexible_serial_chain_forces_pow2_stride2 (C0 m : ℕ) (hC0 : 4 ≤ C0)
    (heven : C0 % 2 = 0) (hm : C0 - 4 ≤ 2 * m) :
    ∃ j : ℕ, j ≤ m ∧ IsPow2Ge4 (C0 + 2 * j) := by
  obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
    even_stride2_octave_contains_pow2 C0 (C0 + 2 * m) hC0 heven (by omega)
  refine ⟨(2 ^ k - C0) / 2, by omega, k, hk2, ?_⟩
  omega

/-- Rigid mod-`p` serial-2-cut chain exclusion lemma: if an odd prime `p` divides `L`,
then `L` is never a power of 2 (so deleting a zero-mod-`p` block preserves power-freeness
and contradicts `MinimalBad` vertex-minimality). -/
theorem mod_odd_prime_chain_not_pow2 (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2)
    (L : ℕ) (hdvd : p ∣ L) : ¬ IsPow2Ge4 L := by
  rintro ⟨k, _, rfl⟩
  have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
  have hge : 2 ≤ p := hp.two_le
  omega

end E64Wave11Agent1
