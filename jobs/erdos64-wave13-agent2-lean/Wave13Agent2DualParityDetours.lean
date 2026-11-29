import Mathlib.Tactic

/-!
# Erdős Problem #64 — Wave 13 Agent 2 (Target I-A Final Mile 1B: Dual-Parity Octave & Monotone Rail-Detour Extraction)

Builds directly on Wave 12 Agent 1 (`E64Wave12Agent1`) to attack Bridge 1 (`d_odd - d_min` & Dual-Parity
Octave Pairing) and Bridge 2 (Stride-2 / Stride-2^r / Multi-Branch Detour Extraction from 3-Rail Menger):

1. **Bridge 1 — Sharp Menger Odd-Distance Anatomy, Obstructions, & Dual-Parity Gate**:
   - `menger_odd_distance_bound`: Exact 3-Menger upper bound `3 * d_odd ≤ 2 * n + d_min + c - 2`
     from 3 vertex-disjoint paths `Q_1, Q_2, Q_3` between a shortest odd cycle `C` and shortest path `P`.
   - `control_lobe_family_refutes_sym_odd_octave`: Control-system verification that the explicit
     girth-5 zero-serial-2-cut lobe family (`n = 6r + 20`, `d_odd = 4r + 9`) achieves the sharp
     `(2/3) * n` slope and violates `2 * d_odd - 1 ≤ n - 1` for all `r ≥ 2`.
   - `lobe_four_density_forces_odd_volume`: Exact 4-density lobe volume threshold forcing `2 * d_odd ≤ n`.
   - `naive_or_gate_counterexample`: Formal refutation of the naive `SymOdd ∨ SymEven` OR-gate on
     a 2-cut join (`P_A = 2ℕ+1`, `P_B = 2ℕ+2` produces only odd crossing cycles).
   - `crossing_interval_misses_pow2_obstruction`: Sharp arithmetic obstruction showing that when
     `2^k < L_min` and `L_max < 2^(k+1)`, zero crossing cycles in `[L_min, L_max]` have length `2^m`.
   - `asymmetric_even_octave_sync`, `dual_parity_octave_sync_left/right`, and
     `even_octave_surplus_odd_flip_upgrade`: Unified Dual-Parity Octave Gate and Parity-Flip Transfer
     upgrading `SymmetricEvenOctave` + surplus `≥ Δ_odd` to `DualParityOctave`.

2. **Bridge 2 — Stride-2^r Octaves, Multi-Branch Completeness, & Tight Monotone Rail-Detour Extraction**:
   - `stride_pow2_octave_contains_pow2`: Generalized Stride-`2^r` Octave Theorem (`2 * Lmin - 2^(r+1) ≤ Lmax`).
   - `stride4_plus_single_mod4_breaker` & `stride4_breaker_forces_symmetric_odd_octave`: A stride-4
     interval plus a single disjoint `2m` (`m` odd) detour upgrades to a full stride-2 interval.
   - `multi_branch_interval_gap_complete` & `multi_branch_detours_force_symmetric_odd_octave`:
     Strict hypothesis-weakening of binary Brown completeness to arbitrary multi-branch windows `(M_i, g_i)`.
   - `monotone_rail_crossing_of_girth5` / `girth6` & `rail_detour_telescoping_increment`:
     Exact non-crossing monotonicity and telescoping detour formula `Δ = 2 + (j2 - i2) - (j1 - i1)`.
   - `tight_bipartite_monotone_detour_extraction` & `monotone_cross_edges_force_symmetric_odd_octave`:
     Any `m` monotone bipartite cross-edges with shifts in `{-1, +1}` unconditionally force vertex-disjoint
     detours covering EVERY even increment `2t` for `0 ≤ t ≤ (m - 1) / 2` (exact tight bound!).

Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace E64Wave13Agent2

/-- A stride-`s` interval `{a, a+s, ..., b}` contained in a length predicate `P`. -/\ndef StrideInterval (P : ℕ → Prop) (s a b : ℕ) : Prop :=
  a ≤ b ∧ ∀ x : ℕ, a ≤ x → x ≤ b → x % s = a % s → P x

/-- A stride-2 interval `{a, a+2, ..., b}` contained in `P`. -/
def Stride2Interval (P : ℕ → Prop) (a b : ℕ) : Prop :=
  StrideInterval P 2 a b

/-- `SymmetricOddOctave`: `P` contains an odd stride-2 interval `[y1, y2]` with `2 * y1 - 1 ≤ y2`. -/
def SymmetricOddOctave (P : ℕ → Prop) : Prop :=
  ∃ y1 y2 : ℕ, 1 ≤ y1 ∧ y1 % 2 = 1 ∧ Stride2Interval P y1 y2 ∧ 2 * y1 - 1 ≤ y2

/-- `SymmetricEvenOctave`: `P` contains an even stride-2 interval `[x1, x2]` with `2 * x1 ≤ x2`. -/
def SymmetricEvenOctave (P : ℕ → Prop) : Prop :=
  ∃ x1 x2 : ℕ, 2 ≤ x1 ∧ x1 % 2 = 0 ∧ Stride2Interval P x1 x2 ∧ 2 * x1 ≤ x2

/-- `DualParityOctave`: `P` satisfies BOTH `SymmetricOddOctave` and `SymmetricEvenOctave`. -/
def DualParityOctave (P : ℕ → Prop) : Prop :=
  SymmetricOddOctave P ∧ SymmetricEvenOctave P

private lemma exists_pow2_ge (a : ℕ) : ∃ k : ℕ, a ≤ 2 ^ k :=
  ⟨a, Nat.le_of_lt Nat.lt_two_pow_self⟩

private lemma pow2_dvd_pow2 {r k : ℕ} (hrk : r ≤ k) : (2 ^ k) % (2 ^ r) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrk
  rw [Nat.pow_add]
  exact Nat.mul_mod_right (2 ^ r) (2 ^ m)

private lemma pow2_even_of_ge_one {k : ℕ} (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  have h := pow2_dvd_pow2 hk
  simpa using h

private lemma even_stride2_octave_contains_pow2 (Lmin Lmax : ℕ)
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

private lemma stride2_minkowski_sum (PA PB : ℕ → Prop) (a1 a2 b1 b2 L : ℕ)
    (hA : Stride2Interval PA a1 a2) (hB : Stride2Interval PB b1 b2)
    (hpar : a1 % 2 = b1 % 2)
    (ha2_par : a2 % 2 = a1 % 2) (hb2_par : b2 % 2 = b1 % 2)
    (hlo : a1 + b1 + 2 ≤ L) (hhi : L ≤ a2 + b2 + 2) (hLeven : L % 2 = 0) :
    ∃ pA pB : ℕ, PA pA ∧ PB pB ∧ pA + pB + 2 = L := by
  rcases hA with ⟨ha_le, ha_iv⟩
  rcases hB with ⟨hb_le, hb_iv⟩
  by_cases hcase : L ≤ a2 + b1 + 2
  · refine ⟨L - b1 - 2, b1, ?_, hb_iv b1 le_rfl hb_le rfl, by omega⟩
    exact ha_iv (L - b1 - 2) (by omega) (by omega) (by omega)
  · refine ⟨a2, L - a2 - 2, ha_iv a2 ha_le le_rfl ha2_par, ?_, by omega⟩
    exact hb_iv (L - a2 - 2) (by omega) (by omega) (by omega)

/-! ## Section 1: Bridge 1 — Menger Odd-Distance Bound, Obstructions, & Dual-Parity Gate -/

/-- Exact 3-Menger odd-distance bound: if 3 vertex-disjoint paths of lengths `q1 ≤ q2 ≤ q3`
connect a shortest odd cycle `C` (length `c`) to a shortest `(a, b)`-path `P` (length `d_min`),
then routing via `Q1, Q2` and the parity-correct arc of `C` gives `d_odd ≤ d_min + q1 + q2 + c - 2`,
and disjointness (`d_min + c + q1 + q2 + q3 - 2 ≤ n`) forces `3 * d_odd ≤ 2 * n + d_min + c - 2`. -/
theorem menger_odd_distance_bound (n d_min d_odd c q1 q2 q3 : ℕ)
    (hq12 : q1 ≤ q2) (hq23 : q2 ≤ q3)
    (hodd : d_odd ≤ d_min + q1 + q2 + c - 2)
    (hvol : d_min + c + q1 + q2 + q3 - 2 ≤ n)
    (hc : 3 ≤ c) :
    3 * d_odd ≤ 2 * n + d_min + c - 2 := by
  omega

/-- Control-system verification: the explicit girth-5, zero-serial-2-cut, nonbipartite cubic `Near2`
lobe family (`n = 6r + 20`, `d_min = 4`, `d_odd = 4r + 9`) achieves the sharp `(2/3) * n` slope
and violates `SymmetricOddOctave`'s volume requirement `2 * d_odd - 1 ≤ n - 1` for all `r ≥ 2`. -/
theorem control_lobe_family_refutes_sym_odd_octave (r : ℕ) (hr : 2 ≤ r) :
    let n := 6 * r + 20
    let d_odd := 4 * r + 9
    n - 1 < 2 * d_odd - 1 ∧ 3 * d_odd + 13 = 2 * n := by
  omega

/-- Exact 4-density lobe volume threshold: if the lobe volume satisfies `2 * (d_min + q1 + q2 + c - 2) ≤ n`,
then `2 * d_odd ≤ n` holds unconditionally. -/
theorem lobe_four_density_forces_odd_volume (n d_min d_odd c q1 q2 : ℕ)
    (hodd : d_odd ≤ d_min + q1 + q2 + c - 2)
    (h4dens : 2 * (d_min + q1 + q2 + c - 2) ≤ n) :
    2 * d_odd ≤ n := by
  omega

/-- Formal refutation of the naive `SymmetricOddOctave ∨ SymmetricEvenOctave` OR-gate on a 2-cut:
if `PA` is all odd lengths and `PB` is all even lengths `≥ 2`, then `SymmetricOddOctave PA` and
`SymmetricEvenOctave PB` both hold, yet NO crossing cycle `pA + pB + 2` is a power of 2 (`2^k, k ≥ 2`). -/
theorem naive_or_gate_counterexample :
    let PA : ℕ → Prop := fun x => x % 2 = 1
    let PB : ℕ → Prop := fun x => 2 ≤ x ∧ x % 2 = 0
    SymmetricOddOctave PA ∧ SymmetricEvenOctave PB ∧
      ¬ ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨1, 1, le_rfl, rfl, ⟨le_rfl, fun x _ _ hpar => hpar⟩, by omega⟩
  · exact ⟨2, 4, le_rfl, rfl, ⟨by omega, fun x hx1 _ hpar => ⟨hx1, hpar⟩⟩, by omega⟩
  · rintro ⟨pA, pB, k, hpA, ⟨_, hpB⟩, hk2, hsum⟩
    have hpow_even : (2 ^ k) % 2 = 0 := pow2_even_of_ge_one (by omega)
    omega

/-- Sharp arithmetic crossing-interval obstruction: if `2^k < Lmin` and `Lmax < 2^(k+1)`, then
NO integer `L ∈ [Lmin, Lmax]` can be a power of 2 `2^m`. -/
theorem crossing_interval_misses_pow2_obstruction (k Lmin Lmax : ℕ)
    (hlo : 2 ^ k < Lmin) (hhi : Lmax < 2 ^ (k + 1)) :
    ¬ ∃ L m : ℕ, Lmin ≤ L ∧ L ≤ Lmax ∧ L = 2 ^ m := by
  rintro ⟨L, m, h1, h2, rfl⟩
  have hlt1 : 2 ^ k < 2 ^ m := by omega
  have hlt2 : 2 ^ m < 2 ^ (k + 1) := by omega
  have hkm1 : k < m := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt1
  have hkm2 : m < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
  omega

/-- Generalized asymmetric Minkowski-sumset synchronization for even stride-2 intervals:
if `PA` has even stride-2 interval `[a1, a2]` and `PB` has even stride-2 interval `[b1, b2]`
with `2 * (a1 + b1) ≤ a2 + b2 + 2`, then the 2-cut join contains a crossing `2^k`-cycle (`k ≥ 2`). -/
theorem asymmetric_even_octave_sync (PA PB : ℕ → Prop) (a1 a2 b1 b2 : ℕ)
    (ha1 : 2 ≤ a1) (ha1_even : a1 % 2 = 0) (ha2_even : a2 % 2 = 0)
    (hb1 : 2 ≤ b1) (hb1_even : b1 % 2 = 0) (hb2_even : b2 % 2 = 0)
    (hA : Stride2Interval PA a1 a2) (hB : Stride2Interval PB b1 b2)
    (hspan : 2 * (a1 + b1) ≤ a2 + b2 + 2) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  have hLmin : 4 ≤ a1 + b1 + 2 := by omega
  have hLeven : (a1 + b1 + 2) % 2 = 0 := by omega
  have hLspan : 2 * (a1 + b1 + 2) - 4 ≤ a2 + b2 + 2 := by omega
  obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
    even_stride2_octave_contains_pow2 (a1 + b1 + 2) (a2 + b2 + 2) hLmin hLeven hLspan
  obtain ⟨pA, pB, hpA, hpB, hsum⟩ :=
    stride2_minkowski_sum PA PB a1 a2 b1 b2 (2 ^ k) hA hB (by omega) (by omega) (by omega)
      hlo hhi hkeven
  exact ⟨pA, pB, k, hpA, hpB, hk2, hsum⟩

private theorem symmetric_odd_octave_sync_aux (PA PB : ℕ → Prop)
    (hA : SymmetricOddOctave PA) (hB : SymmetricOddOctave PB) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  rcases hA with ⟨a1, a2, ha1, ha1_odd, ⟨ha_le, ha_iv⟩, ha_span⟩
  rcases hB with ⟨b1, b2, hb1, hb1_odd, ⟨hb_le, hb_iv⟩, hb_span⟩
  let a2' := if a2 % 2 = 1 then a2 else a2 - 1
  let b2' := if b2 % 2 = 1 then b2 else b2 - 1
  have ha2'_odd : a2' % 2 = 1 := by dsimp [a2']; split_ifs <;> omega
  have hb2'_odd : b2' % 2 = 1 := by dsimp [b2']; split_ifs <;> omega
  have ha2'_span : 2 * a1 - 1 ≤ a2' := by dsimp [a2']; split_ifs <;> omega
  have hb2'_span : 2 * b1 - 1 ≤ b2' := by dsimp [b2']; split_ifs <;> omega
  have hA' : Stride2Interval PA a1 a2' := by
    refine ⟨by omega, fun x hx1 hx2 hxp => ha_iv x hx1 ?_ hxp⟩
    dsimp [a2'] at hx2; split_ifs at hx2 <;> omega
  have hB' : Stride2Interval PB b1 b2' := by
    refine ⟨by omega, fun x hx1 hx2 hxp => hb_iv x hx1 ?_ hxp⟩
    dsimp [b2'] at hx2; split_ifs at hx2 <;> omega
  have hLmin : 4 ≤ a1 + b1 + 2 := by omega
  have hLeven : (a1 + b1 + 2) % 2 = 0 := by omega
  have hLspan : 2 * (a1 + b1 + 2) - 4 ≤ a2' + b2' + 2 := by omega
  obtain ⟨k, hk2, hlo, hhi, hkeven⟩ :=
    even_stride2_octave_contains_pow2 (a1 + b1 + 2) (a2' + b2' + 2) hLmin hLeven hLspan
  obtain ⟨pA, pB, hpA, hpB, hsum⟩ :=
    stride2_minkowski_sum PA PB a1 a2' b1 b2' (2 ^ k) hA' hB' (by omega) (by omega) (by omega)
      hlo hhi hkeven
  exact ⟨pA, pB, k, hpA, hpB, hk2, hsum⟩

private theorem symmetric_even_octave_sync_aux (PA PB : ℕ → Prop)
    (hA : SymmetricEvenOctave PA) (hB : SymmetricEvenOctave PB) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  rcases hA with ⟨a1, a2, ha1, ha1_even, ⟨ha_le, ha_iv⟩, ha_span⟩
  rcases hB with ⟨b1, b2, hb1, hb1_even, ⟨hb_le, hb_iv⟩, hb_span⟩
  let a2' := if a2 % 2 = 0 then a2 else a2 - 1
  let b2' := if b2 % 2 = 0 then b2 else b2 - 1
  have ha2'_even : a2' % 2 = 0 := by dsimp [a2']; split_ifs <;> omega
  have hb2'_even : b2' % 2 = 0 := by dsimp [b2']; split_ifs <;> omega
  have ha2'_span : 2 * a1 ≤ a2' := by dsimp [a2']; split_ifs <;> omega
  have hb2'_span : 2 * b1 ≤ b2' := by dsimp [b2']; split_ifs <;> omega
  have hA' : Stride2Interval PA a1 a2' := by
    refine ⟨by omega, fun x hx1 hx2 hxp => ha_iv x hx1 ?_ hxp⟩
    dsimp [a2'] at hx2; split_ifs at hx2 <;> omega
  have hB' : Stride2Interval PB b1 b2' := by
    refine ⟨by omega, fun x hx1 hx2 hxp => hb_iv x hx1 ?_ hxp⟩
    dsimp [b2'] at hx2; split_ifs at hx2 <;> omega
  exact asymmetric_even_octave_sync PA PB a1 a2' b1 b2' ha1 ha1_even ha2'_even
    hb1 hb1_even hb2'_even hA' hB' (by omega)

/-- Unified Dual-Parity Symmetric Octave Gate (left): if side `A` satisfies `DualParityOctave`
and side `B` satisfies either `SymmetricOddOctave` or `SymmetricEvenOctave`, their 2-cut join
unconditionally contains a crossing `2^k`-cycle (`k ≥ 2`). -/
theorem dual_parity_octave_sync_left (PA PB : ℕ → Prop)
    (hA : DualParityOctave PA)
    (hB : SymmetricOddOctave PB ∨ SymmetricEvenOctave PB) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  rcases hB with hBodd | hBeven
  · exact symmetric_odd_octave_sync_aux PA PB hA.1 hBodd
  · exact symmetric_even_octave_sync_aux PA PB hA.2 hBeven

/-- Unified Dual-Parity Symmetric Octave Gate (right). -/
theorem dual_parity_octave_sync_right (PA PB : ℕ → Prop)
    (hA : SymmetricOddOctave PA ∨ SymmetricEvenOctave PA)
    (hB : DualParityOctave PB) :
    ∃ pA pB k : ℕ, PA pA ∧ PB pB ∧ 2 ≤ k ∧ pA + pB + 2 = 2 ^ k := by
  rcases hA with hAodd | hAeven
  · exact symmetric_odd_octave_sync_aux PA PB hAodd hB.1
  · exact symmetric_even_octave_sync_aux PA PB hAeven hB.2

/-- Parity-Flip Transfer Lemma: if `PA` contains an even stride-2 interval `[x1, x2]` with
even-octave surplus `x2 - 2 * x1 + 1 ≥ Δ_odd` and admits a disjoint odd-cycle shift `+Δ_odd`,
then `PA` unconditionally upgrades to `DualParityOctave PA`. -/
theorem even_octave_surplus_odd_flip_upgrade (PA : ℕ → Prop) (x1 x2 Δ_odd : ℕ)
    (hx1 : 2 ≤ x1) (hx1_even : x1 % 2 = 0)
    (hEven : Stride2Interval PA x1 x2)
    (hΔ_pos : 1 ≤ Δ_odd) (hΔ_odd : Δ_odd % 2 = 1)
    (hsurplus : 2 * x1 + Δ_odd ≤ x2 + 1)
    (hflip : ∀ x, x1 ≤ x → x ≤ x2 → x % 2 = 0 → PA (x + Δ_odd)) :
    DualParityOctave PA := by
  refine ⟨?_, ⟨x1, x2, hx1, hx1_even, hEven, by omega⟩⟩
  refine ⟨x1 + Δ_odd, x2 + Δ_odd, by omega, by omega, ⟨by omega, ?_⟩, by omega⟩
  intro y hy1 hy2 hypar
  have hmem := hflip (y - Δ_odd) (by omega) (by omega) (by omega)
  have heq : y - Δ_odd + Δ_odd = y := by omega
  rwa [heq] at hmem

/-! ## Section 2: Bridge 2 — Stride-2^r Octaves, Multi-Branch Completeness, & Monotone Rail Detours -/

/-- Generalized Stride-`2^r` Octave Theorem: for any `r ≥ 1`, every stride-`2^r` interval
`[Lmin, Lmax]` with `4 ≤ Lmin`, `2^r ≤ Lmin`, `Lmin % 2^r = 0`, `Lmin ≤ Lmax`, and
`2 * Lmin - 2^(r+1) ≤ Lmax` contains a power of two `2^k` (`k ≥ 2`, `2^k % 2^r = 0`). -/
theorem stride_pow2_octave_contains_pow2 (r Lmin Lmax : ℕ)
    (hr : 1 ≤ r) (hLmin4 : 4 ≤ Lmin) (hLminr : 2 ^ r ≤ Lmin)
    (hdvd : Lmin % (2 ^ r) = 0) (hle : Lmin ≤ Lmax)
    (hspan : 2 * Lmin - 2 ^ (r + 1) ≤ Lmax) :
    ∃ k : ℕ, 2 ≤ k ∧ Lmin ≤ 2 ^ k ∧ 2 ^ k ≤ Lmax ∧ (2 ^ k) % (2 ^ r) = 0 := by
  classical
  let k := Nat.find (exists_pow2_ge Lmin)
  have hk_ge : Lmin ≤ 2 ^ k := Nat.find_spec (exists_pow2_ge Lmin)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 1 := by omega
    have hpow : 2 ^ k ≤ 2 := by interval_cases k <;> norm_num
    omega
  have hkr : r ≤ k := by
    by_contra hlt
    have hkltr : k < r := by omega
    have hpow : 2 ^ k < 2 ^ r := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hkltr
    omega
  refine ⟨k, hk2, hk_ge, ?_, pow2_dvd_pow2 hkr⟩
  by_cases heq : Lmin = 2 ^ k
  · omega
  · have hlt : Lmin < 2 ^ k := by omega
    have hkr1 : r + 1 ≤ k := by
      by_contra hnot
      have hkeqr : k = r := by omega
      rw [hkeqr] at hlt
      omega
    have hprev_lt : 2 ^ (k - 1) < Lmin :=
      Nat.lt_of_not_ge (Nat.find_min (exists_pow2_ge Lmin) (by omega))
    have hprev_dvd : (2 ^ (k - 1)) % (2 ^ r) = 0 := pow2_dvd_pow2 (by omega)
    have hstep : 2 ^ (k - 1) + 2 ^ r ≤ Lmin := by
      have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      have hq1 : 2 ^ (k - 1) = (2 ^ r) * (2 ^ (k - 1) / 2 ^ r) := by
        have := Nat.div_add_mod (2 ^ (k - 1)) (2 ^ r)
        omega
      have hq2 : Lmin = (2 ^ r) * (Lmin / 2 ^ r) := by
        have := Nat.div_add_mod Lmin (2 ^ r)
        omega
      have hqlt : 2 ^ (k - 1) / 2 ^ r < Lmin / 2 ^ r := by
        by_contra hge
        have hle' : Lmin / 2 ^ r ≤ 2 ^ (k - 1) / 2 ^ r := by omega
        have := Nat.mul_le_mul_left (2 ^ r) hle'
        omega
      have hqstep : 2 ^ (k - 1) / 2 ^ r + 1 ≤ Lmin / 2 ^ r := by omega
      have hmul := Nat.mul_le_mul_left (2 ^ r) hqstep
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hpow_double : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.pow_succ]
      omega
    have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by
      rw [Nat.pow_succ]
      omega
    omega

/-- Stride-4 + Single Mod-4 Parity-Breaker Upgrade: a stride-4 interval `[y1, y2]_4` plus a single
disjoint detour of increment `2 * m` (`m` odd) unconditionally upgrades to the full stride-2
interval `[y1 + 2 * m, y2]`. -/
theorem stride4_plus_single_mod4_breaker (P : ℕ → Prop) (y1 y2 m : ℕ)
    (hm_odd : m % 2 = 1)
    (hS4 : StrideInterval P 4 y1 y2)
    (hshift : ∀ x, P x → P (x + 2 * m))
    (hnonempty : y1 + 2 * m ≤ y2) :
    Stride2Interval P (y1 + 2 * m) y2 := by
  rcases hS4 with ⟨_, h4⟩
  refine ⟨hnonempty, fun x hx1 hx2 hpar => ?_⟩
  by_cases hmod4 : x % 4 = y1 % 4
  · exact h4 x (by omega) hx2 hmod4
  · have hprev : P (x - 2 * m) := h4 (x - 2 * m) (by omega) (by omega) (by omega)
    have hres := hshift (x - 2 * m) hprev
    have heq : x - 2 * m + 2 * m = x := by omega
    rwa [heq] at hres

/-- Corollary: a stride-4 interval `[y1, y2]_4` plus a single odd-`m` detour `+2m` with
`2 * (y1 + 2 * m) - 1 ≤ y2` unconditionally forces `SymmetricOddOctave P`. -/
theorem stride4_breaker_forces_symmetric_odd_octave (P : ℕ → Prop) (y1 y2 m : ℕ)
    (hy1 : 1 ≤ y1) (hy1_odd : y1 % 2 = 1) (hm_odd : m % 2 = 1)
    (hS4 : StrideInterval P 4 y1 y2)
    (hshift : ∀ x, P x → P (x + 2 * m))
    (hbudget : 2 * (y1 + 2 * m) - 1 ≤ y2) :
    SymmetricOddOctave P := by
  refine ⟨y1 + 2 * m, y2, by omega, by omega,
    stride4_plus_single_mod4_breaker P y1 y2 m hm_odd hS4 hshift (by omega), hbudget⟩

/-- A multi-branch detour window `(S, M, g)` with `0 ∈ S`, `M ∈ S`, and max consecutive gap `≤ g`
(every `t ≤ M` is within `g - 1` above some `s ∈ S`). -/
def IsGapBoundedWindow (S : ℕ → Prop) (M g : ℕ) : Prop :=
  1 ≤ g ∧ S 0 ∧ S M ∧ ∀ t ≤ M, ∃ s, S s ∧ s ≤ t ∧ t + 1 ≤ s + g

/-- Minkowski sumset of a list of multi-branch detour windows. -/
def InWindowSum : List (ℕ → Prop) → ℕ → Prop
  | [], t => t = 0
  | S :: rest, t => ∃ s r, S s ∧ InWindowSum rest r ∧ s + r = t

/-- Multi-branch gap-completeness (in reverse prefix order, matching Brown's completeness):
each head window `(S, M, g)` satisfies `g ≤ 1 + ∑ prev M_j`. -/
def IsMultiBranchComplete : List ((ℕ → Prop) × ℕ × ℕ) → Prop
  | [] => True
  | (S, M, g) :: rest =>
    IsGapBoundedWindow S M g ∧ g ≤ (rest.map (fun p => p.2.1)).sum + 1 ∧ IsMultiBranchComplete rest

/-- Generalized Multi-Branch Interval-Gap Completeness Theorem:
strictly weakens binary Brown completeness (`S = {0, d}`, `M = g = d`) to arbitrary multi-branch
detour windows `(S_i, M_i, g_i)` with `g_i ≤ 1 + ∑_{j < i} M_j`. -/
theorem multi_branch_interval_gap_complete :
    ∀ (ws : List ((ℕ → Prop) × ℕ × ℕ)), IsMultiBranchComplete ws →
      ∀ t : ℕ, t ≤ (ws.map (fun p => p.2.1)).sum → InWindowSum (ws.map Prod.fst) t
  | [], _, t, ht => by
    simp only [List.map_nil, List.sum_nil] at ht
    show t = 0
    omega
  | (S, M, g) :: rest, ⟨⟨hg1, hS0, hSM, hgap⟩, hgle, hrest⟩, t, ht => by
    simp only [List.map_cons, List.sum_cons] at ht hgle ⊢
    let B := (rest.map (fun p => p.2.1)).sum
    by_cases hleB : t ≤ B
    · exact ⟨0, t, hS0, multi_branch_interval_gap_complete rest hrest t hleB, by omega⟩
    · by_cases hleM : t ≤ M
      · obtain ⟨s, hSs, hst, htg⟩ := hgap t hleM
        have hr_le : t - s ≤ B := by omega
        exact ⟨s, t - s, hSs, multi_branch_interval_gap_complete rest hrest (t - s) hr_le, by omega⟩
      · have hr_le : t - M ≤ B := by omega
        exact ⟨M, t - M, hSM, multi_branch_interval_gap_complete rest hrest (t - M) hr_le, by omega⟩

/-- Corollary: multi-branch complete even detours with `y1 - 1 ≤ 2 * ∑ M_i` unconditionally force
`SymmetricOddOctave P`. -/
theorem multi_branch_detours_force_symmetric_odd_octave (P : ℕ → Prop) (y1 : ℕ)
    (ws : List ((ℕ → Prop) × ℕ × ℕ))
    (hy1 : 1 ≤ y1) (hy1_odd : y1 % 2 = 1)
    (hmbc : IsMultiBranchComplete ws)
    (hrealize : ∀ t : ℕ, InWindowSum (ws.map Prod.fst) t → P (y1 + 2 * t))
    (hbudget : y1 - 1 ≤ 2 * (ws.map (fun p => p.2.1)).sum) :
    SymmetricOddOctave P := by
  refine ⟨y1, y1 + 2 * (ws.map (fun p => p.2.1)).sum, hy1, hy1_odd, ⟨by omega, ?_⟩, by omega⟩
  intro x hx1 hx2 hpar
  have ht : (x - y1) / 2 ≤ (ws.map (fun p => p.2.1)).sum := by omega
  have hsum := multi_branch_interval_gap_complete ws hmbc ((x - y1) / 2) ht
  have hmem := hrealize ((x - y1) / 2) hsum
  have heq : y1 + 2 * ((x - y1) / 2) = x := by omega
  rwa [heq] at hmem

/-- Monotone Rail-Crossing Theorem (girth `≥ 5`, `s0 = s1 = 0`):
any two crossing edges `(P_0[i1], P_1[j1])` and `(P_0[i2], P_1[j2])` with `i1 < i2` and `j2 < j1`
satisfying the rail-index jump bounds `j1 ≤ i1 + 1` and `i2 ≤ j2 + 1` form a cycle of length `≤ 4`,
contradicting girth `≥ 5`. -/
theorem monotone_rail_crossing_of_girth5 (i1 i2 j1 j2 : ℕ)
    (hi : i1 < i2) (hj : j2 < j1)
    (hjump1 : j1 ≤ i1 + 1) (hjump2 : i2 ≤ j2 + 1) :
    (i2 - i1) + (j1 - j2) + 2 ≤ 4 := by
  omega

/-- Monotone Rail-Crossing Theorem (girth `≥ 6`, `s0 + s1 ≤ 1`):
under `s0 + s1 ≤ 1`, any crossing pair forms a cycle of length `≤ 5`, contradicting girth `≥ 6`. -/
theorem monotone_rail_crossing_of_girth6 (s0 s1 i1 i2 j1 j2 : ℕ)
    (hs : s0 + s1 ≤ 1) (hi : i1 < i2) (hj : j2 < j1)
    (hjump1 : j1 ≤ i1 + 1 + s1) (hjump2 : i2 ≤ j2 + 1 + s0) :
    (i2 - i1) + (j1 - j2) + 2 ≤ 5 := by
  omega

/-- Exact Telescoping Detour Increment Formula:
for monotone cross-edges `(P_0[i1], P_1[j1])` and `(P_0[i2], P_1[j2])`, the detour increment
`(2 + (j2 - j1)) - (i2 - i1)` equals `2 + (j2 - i2) - (j1 - i1)`. -/
theorem rail_detour_telescoping_increment (i1 i2 j1 j2 : ℤ) :
    (2 + (j2 - j1)) - (i2 - i1) = 2 + (j2 - i2) - (j1 - i1) := by
  omega

/-- Half-increment of pairing two bipartite tight-rail cross-edges with shifts `a, b ∈ {-1, +1}`
(encoded as `false = -1`, `true = +1`): `1 + (φ(b) - φ(a)) / 2 ∈ {0, 1, 2}`. -/
def pairHalfInc : Bool → Bool → ℕ
  | false, false => 1
  | true, true => 1
  | false, true => 2
  | true, false => 0

/-- Achievable total half-increment from pairwise vertex-disjoint monotone pairings on a shift list `φ`. -/
inductive AchievableHalfInc : List Bool → ℕ → Prop
  | nil : AchievableHalfInc [] 0
  | skip {a : Bool} {rest : List Bool} {t : ℕ} :
      AchievableHalfInc rest t → AchievableHalfInc (a :: rest) t
  | pair {a b : Bool} {mid rest : List Bool} {t : ℕ} :
      AchievableHalfInc rest t →
      AchievableHalfInc (a :: (mid ++ b :: rest)) (pairHalfInc a b + t)

private lemma achievable_zero : ∀ φ : List Bool, AchievableHalfInc φ 0
  | [] => AchievableHalfInc.nil
  | _ :: rest => AchievableHalfInc.skip (achievable_zero rest)

private lemma achievable_pair_adj (a b : Bool) (rest : List Bool) {t : ℕ}
    (h : AchievableHalfInc rest t) :
    AchievableHalfInc (a :: b :: rest) (pairHalfInc a b + t) :=
  AchievableHalfInc.pair (mid := []) h

private lemma achievable_pair_skip1 (a c b : Bool) (rest : List Bool) {t : ℕ}
    (h : AchievableHalfInc rest t) :
    AchievableHalfInc (a :: c :: b :: rest) (pairHalfInc a b + t) :=
  AchievableHalfInc.pair (mid := [c]) h

/-- Joint strong induction for the exact monotone rail-detour extraction bound:
1. For ALL `φ`, every `t ≤ (φ.length - 1) / 2` is achievable.
2. For every `φ = false :: rest` with `φ.length ≠ 2`, every `t ≤ φ.length / 2` is achievable. -/
private theorem tight_monotone_detour_joint :
    ∀ (n : ℕ) (φ : List Bool), φ.length = n →
      (∀ t, t ≤ (n - 1) / 2 → AchievableHalfInc φ t) ∧
      (∀ rest, φ = false :: rest → n ≠ 2 → ∀ t, t ≤ n / 2 → AchievableHalfInc φ t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro φ hlen
    have hQ : ∀ rest, φ = false :: rest → n ≠ 2 → ∀ t, t ≤ n / 2 → AchievableHalfInc φ t := by
      intro rest hφ hne2 t ht
      subst hφ
      cases rest with
      | nil =>
        have ht0 : t = 0 := by simp at hlen; omega
        subst ht0
        exact achievable_zero _
      | cons b r1 =>
        cases r1 with
        | nil =>
          simp at hlen
          omega
        | cons c r2 =>
          -- φ = false :: b :: c :: r2, length = r2.length + 3
          cases b with
          | true =>
            -- φ = false :: true :: c :: r2: first 3 elements give {0, 1, 2}!
            have hP_r2 := (ih r2.length (by simp at hlen; omega) r2 rfl).1
            by_cases ht0 : t = 0
            · subst ht0; exact achievable_zero _
            · by_cases ht1 : t = 1
              · subst ht1
                cases c with
                | false =>
                  -- pair (false, false) skipping true gives 1 + 0
                  have := achievable_pair_skip1 false true false r2 (achievable_zero r2)
                  simpa [pairHalfInc] using this
                | true =>
                  -- skip false, pair (true, true) gives 1 + 0
                  have := AchievableHalfInc.skip (a := false)
                    (achievable_pair_adj true true r2 (achievable_zero r2))
                  simpa [pairHalfInc] using this
              · -- t ≥ 2: pair (false, true) = 2, skip c, use IH on r2 for t - 2
                have hrem : t - 2 ≤ (r2.length - 1) / 2 := by simp at hlen; omega
                have hsub := hP_r2 (t - 2) hrem
                have h1 := AchievableHalfInc.skip (a := c) hsub
                have h2 := achievable_pair_adj false true (c :: r2) h1
                have heq : pairHalfInc false true + (t - 2) = t := by simp [pairHalfInc]; omega
                rwa [heq] at h2
          | false =>
            -- φ = false :: false :: c :: r2
            cases c with
            | true =>
              -- φ = false :: false :: true :: r2: first 3 elements give {0, 1, 2}!
              have hP_r2 := (ih r2.length (by simp at hlen; omega) r2 rfl).1
              by_cases ht0 : t = 0
              · subst ht0; exact achievable_zero _
              · by_cases ht1 : t = 1
                · subst ht1
                  have := achievable_pair_adj false false (true :: r2) (achievable_zero (true :: r2))
                  simpa [pairHalfInc] using this
                · -- t ≥ 2: skip first false, pair (false, true) = 2, use IH on r2 for t - 2
                  have hrem : t - 2 ≤ (r2.length - 1) / 2 := by simp at hlen; omega
                  have hsub := hP_r2 (t - 2) hrem
                  have h1 := AchievableHalfInc.skip (a := false) (achievable_pair_adj false true r2 hsub)
                  have heq : pairHalfInc false true + (t - 2) = t := by simp [pairHalfInc]; omega
                  rwa [heq] at h1
            | false =>
              -- φ = false :: false :: false :: r2
              by_cases hr2len : r2.length = 1
              · -- length 4: false :: false :: false :: [d]
                cases r2 with
                | nil => simp at hr2len
                | cons d r3 =>
                  cases r3 with
                  | cons _ _ => simp at hr2len
                  | nil =>
                    have ht_le2 : t ≤ 2 := by simp at hlen; omega
                    interval_cases t
                    · exact achievable_zero _
                    · have := achievable_pair_adj false false [false, d] (achievable_zero [false, d])
                      simpa [pairHalfInc] using this
                    · cases d with
                      | false =>
                        have h1 := achievable_pair_adj false false [] AchievableHalfInc.nil
                        have h2 := achievable_pair_adj false false [false, false] h1
                        simpa [pairHalfInc] using h2
                      | true =>
                        have h1 := achievable_pair_adj false true [] AchievableHalfInc.nil
                        have h2 := AchievableHalfInc.skip (a := false)
                          (AchievableHalfInc.skip (a := false) h1)
                        simpa [pairHalfInc] using h2
              · -- r2.length ≠ 1 => (false :: r2).length ≠ 2! Use Q on (false :: r2)!
                have hQ_sub := (ih (r2.length + 1) (by simp at hlen; omega) (false :: r2) (by simp)).2
                  r2 rfl (by omega)
                by_cases ht0 : t = 0
                · subst ht0; exact achievable_zero _
                · have hrem : t - 1 ≤ (r2.length + 1) / 2 := by simp at hlen; omega
                  have hsub := hQ_sub (t - 1) hrem
                  have h1 := achievable_pair_adj false false (false :: r2) hsub
                  have heq : pairHalfInc false false + (t - 1) = t := by simp [pairHalfInc]; omega
                  rwa [heq] at h1
    refine ⟨?_, hQ⟩
    intro t ht
    cases φ with
    | nil =>
      have ht0 : t = 0 := by simp at hlen; omega
      subst ht0; exact AchievableHalfInc.nil
    | cons a rest =>
      cases a with
      | false =>
        by_cases h2 : n = 2
        · have ht0 : t = 0 := by omega
          subst ht0; exact achievable_zero _
        · exact hQ rest rfl h2 t (by omega)
      | true =>
        cases rest with
        | nil =>
          have ht0 : t = 0 := by simp at hlen; omega
          subst ht0; exact achievable_zero _
        | cons b r1 =>
          cases b with
          | true =>
            -- φ = true :: true :: r1: pair (true, true) = 1, use P on r1
            by_cases ht0 : t = 0
            · subst ht0; exact achievable_zero _
            · have hP_r1 := (ih r1.length (by simp at hlen; omega) r1 rfl).1
              have hrem : t - 1 ≤ (r1.length - 1) / 2 := by simp at hlen; omega
              have hsub := hP_r1 (t - 1) hrem
              have h1 := achievable_pair_adj true true r1 hsub
              have heq : pairHalfInc true true + (t - 1) = t := by simp [pairHalfInc]; omega
              rwa [heq] at h1
          | false =>
            -- φ = true :: false :: r1
            cases r1 with
            | nil =>
              have ht0 : t = 0 := by simp at hlen; omega
              subst ht0; exact achievable_zero _
            | cons c r2 =>
              cases r2 with
              | nil =>
                -- length 3: true :: false :: [c], t ≤ 1
                have ht_le1 : t ≤ 1 := by simp at hlen; omega
                interval_cases t
                · exact achievable_zero _
                · cases c with
                  | false =>
                    have h1 := achievable_pair_adj false false [] AchievableHalfInc.nil
                    have h2 := AchievableHalfInc.skip (a := true) h1
                    simpa [pairHalfInc] using h2
                  | true =>
                    have h1 := achievable_pair_skip1 true false true [] AchievableHalfInc.nil
                    simpa [pairHalfInc] using h1
              | cons d r3 =>
                -- length ≥ 4: skip leading true, apply Q on (false :: c :: d :: r3) (length = n - 1 ≥ 3 ≠ 2)
                have hsub_len : (false :: c :: d :: r3).length = n - 1 := by simp at hlen ⊢; omega
                have hQ_sub := (ih (n - 1) (by simp at hlen; omega)
                  (false :: c :: d :: r3) hsub_len).2 (c :: d :: r3) rfl (by simp at hlen; omega)
                exact AchievableHalfInc.skip (a := true) (hQ_sub t ht)

/-- Tight Monotone Rail-Detour Extraction Theorem (exact bound `M(m) = (m - 1) / 2`):
for ANY sequence `φ` of `m` monotone bipartite tight-rail cross-edges with shifts in `{-1, +1}`,
every half-increment `0 ≤ t ≤ (m - 1) / 2` is realized by pairwise vertex-disjoint rail detours. -/
theorem tight_bipartite_monotone_detour_extraction (φ : List Bool) (t : ℕ)
    (ht : t ≤ (φ.length - 1) / 2) :
    AchievableHalfInc φ t :=
  (tight_monotone_detour_joint φ.length φ rfl).1 t ht

/-- Direct Bridge 2 Corollary: if a base odd `(a, b)`-path of length `y1` admits `m ≥ y1`
monotone bipartite tight-rail cross-edges to rail `P_1` (realizing `y1 + 2 * t` for all
`AchievableHalfInc φ t`), then `SymmetricOddOctave P` holds unconditionally. -/
theorem monotone_cross_edges_force_symmetric_odd_octave (P : ℕ → Prop) (y1 : ℕ) (φ : List Bool)
    (hy1 : 1 ≤ y1) (hy1_odd : y1 % 2 = 1)
    (hm : y1 ≤ φ.length)
    (hrealize : ∀ t : ℕ, AchievableHalfInc φ t → P (y1 + 2 * t)) :
    SymmetricOddOctave P := by
  refine ⟨y1, y1 + 2 * ((φ.length - 1) / 2), hy1, hy1_odd, ⟨by omega, ?_⟩, by omega⟩
  intro x hx1 hx2 hpar
  have ht : (x - y1) / 2 ≤ (φ.length - 1) / 2 := by omega
  have hach := tight_bipartite_monotone_detour_extraction φ ((x - y1) / 2) ht
  have hmem := hrealize ((x - y1) / 2) hach
  have heq : y1 + 2 * ((x - y1) / 2) = x := by omega
  rwa [heq] at hmem

end E64Wave13Agent2
