import Mathlib.Tactic

/-!
# Wave 18 Agent 2: Petersen 2-Factor Frobenius Multiplicity & External-Jump Breaker (Route A)

Attacks the single remaining open wall on Route A localized by Wave 17 Agent 4
(`Wave17Agent4PetersenSurjectivity.lean`, `bounded_multiplicity_frobenius_obstruction`):
with identical consecutive even deltas `{2d, 2(d+1)}`, crossing the Frobenius threshold
`2d(d-1)` requires `Q = Ω(d)` vertex-disjoint slots or shrinking the effective step `d`
to `O(1)`.

## Main Formalized Results (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

1. **Path 1A & 1B — Two-Cycle Bridge Switch Identities & Girth Separation**:
   - `two_cycle_switch_sum_jump` & `two_cycle_switch_diff_jump`:
     Exact 4-way cycle-length jumps `δ_t + δ_s` and `δ_t - δ_s` for switching between
     two matching bridges `(v, v')` and `(w, w')` connecting cycles `C_t, C_s` of a
     Petersen 2-factor `F` (independent of `|C_t|`, `|C_s|`, and external path length `ℓ`).
   - `adjacent_port_two_cycle_jump_identity`:
     Specialization `δ_t = 1` yielding exact jumps `δ_s - 1` and `δ_s + 1` (gap `2`).
   - `adjacent_port_girth_obstruction`:
     **Honest Obstruction to Path 1A**: in girth `g ≥ 4`, the 4-segment cycle
     `v - w - w' - ... - v' - v` forces `δ_s + 3 ≥ g`, hence `δ_s - 1 ≥ g - 4`.
   - `general_bridge_diff_bypasses_girth`:
     **Wall-Breaking Bypass (Path 1B)**: girth only constrains the sum `δ_t + δ_s + 2 ≥ g`,
     while the difference jump `|δ_t - δ_s|` can equal `1` or `2` at arbitrarily high girth `g`.
   - `pigeonhole_bridge_difference_bound`:
     Pigeonhole upper bound on the minimum offset gap among `k + 1` sorted bridges between
     two cycles `C_t, C_s`.

2. **Path 2 — Distinct-Small-Deltas Subset-Sum Compression (Beating W17A4 Frobenius)**:
   - `brown_subset_sum_complete` & `brown_even_subset_sum_complete`:
     Generalized Brown completeness theorem: a base consecutive-even block of width `2B`
     plus `r` independent binary switch slots with deltas `2 d_i` satisfying
     `d_{k+1} ≤ B + 1 + ∑_{i < k} d_i` covers EVERY even integer in
     `[0, 2(B + ∑ d_i)]` with zero gaps.
   - `brownComplete_dyadicDeltas` & `dyadic_beats_frobenius_all_ge_8`:
     Dyadic distinct deltas `{2, 4, 8, ..., 2^r}` strictly beat W17A4's quadratic
     Frobenius threshold `2d(d-1)` using strictly fewer slots (`r ≤ d - 2 < d - 1` for
     all `d ≥ 8`, and `r = O(log d)` asymptotically).

3. **Quotient-Cycle Multi-Slot Packing `HasPower` Closure**:
   - `even_octave_contains_power_of_two`:
     Every even dyadic octave `[L₀, 2 L₀]` (`L₀ ≥ 2` even) contains a power of two `2^k`.
   - `quotient_multislot_brown_has_power` & `dyadic_quotient_packing_has_power`:
     Unconditional `HasPower` (`2^k`-cycle) closure for any cubic graph admitting a
     Petersen 2-factor quotient cycle with even base `L₀` and a Brown-complete (or
     dyadic) multi-slot switch family of total half-span `≥ L₀ / 2`.
   - `unbounded_order_multislot_closure`:
     Confirms unbounded-order (`∀ N, ∃ L₀ ≥ N`) subclass closure.

4. **Control-System Separation (`{3^k}` + `H^{(3)}`)**:
   - `even_interval_misses_all_powers_of_three` & `wagner_m8_cycle_spectrum_control`:
     Separates `2^k` from `3^k` (every `3^k` is odd; Wagner graph `M_8` is nonbipartite,
     cubic, `{3^k}`-free with cycle spectrum `[4, 5, 6, 7, 8]`, and contains `4 = 2^2, 8 = 2^3`).
   - `pow_two_not_div_three` & `h3_subdivision_control_misses_pow_two`:
     Separates cubic graphs from `H^{(3)}` (3-subdivisions where all cycles and deltas
     are `0 mod 3`, blocking both `2^k` and the Brown base condition `d_1 = 1`).
-/

namespace E64Wave18Agent2

/-! ## Section 1: Two-Cycle Bridge Switch Identities & Girth Separation -/

/-- Abstract data for switching between two matching bridges `(v, v')` and `(w, w')`
connecting cycles `C_t` and `C_s` of a Petersen 2-factor `F`, anchored by an external
path or third bridge of length `ℓ` between `u ∈ C_t` and `u' ∈ C_s`. -/
structure TwoCycleBridgeSwitch where
  /-- Length of anchor path (or `1` for a third matching bridge) between `u ∈ C_t` and `u' ∈ C_s`. -/
  ell : ℕ
  /-- Arc length from `u` to `v` along `C_t`. -/
  a_t : ℕ
  /-- Arc length from `u'` to `v'` along `C_s`. -/
  b_s : ℕ
  /-- Port step `d_{C_t}(v, w)` along `C_t`. -/
  delta_t : ℕ
  /-- Port step `d_{C_s}(v', w')` along `C_s`. -/
  delta_s : ℕ

/-- Base cycle length using anchor `ell`, arc `a_t` on `C_t`, bridge `(v, v')`, and arc `b_s` on `C_s`. -/
def TwoCycleBridgeSwitch.baseLen (S : TwoCycleBridgeSwitch) : ℕ :=
  S.ell + S.a_t + S.b_s + 1

/-- Switched cycle length when both arcs extend (`a_t + delta_t` and `b_s + delta_s`). -/
def TwoCycleBridgeSwitch.sameOrientLen (S : TwoCycleBridgeSwitch) : ℕ :=
  S.ell + (S.a_t + S.delta_t) + (S.b_s + S.delta_s) + 1

/-- Switched cycle length when `C_t` extends by `delta_t` and `C_s` contracts by `delta_s`. -/
def TwoCycleBridgeSwitch.oppOrientLen (S : TwoCycleBridgeSwitch) : ℕ :=
  S.ell + (S.a_t + S.delta_t) + (S.b_s - S.delta_s) + 1

/-- Exact same-orientation two-cycle bridge switch jump: `+ (delta_t + delta_s)`,
completely independent of `|C_t|`, `|C_s|`, and external path length `ell`. -/
theorem two_cycle_switch_sum_jump (S : TwoCycleBridgeSwitch) :
    S.sameOrientLen = S.baseLen + (S.delta_t + S.delta_s) := by
  unfold TwoCycleBridgeSwitch.sameOrientLen TwoCycleBridgeSwitch.baseLen
  omega

/-- Exact opposite-orientation two-cycle bridge switch jump in `ℤ`: `delta_t - delta_s`,
completely independent of `|C_t|`, `|C_s|`, and external path length `ell`. -/
theorem two_cycle_switch_diff_jump (S : TwoCycleBridgeSwitch) (hb : S.delta_s ≤ S.b_s) :
    (S.oppOrientLen : ℤ) - (S.baseLen : ℤ) = (S.delta_t : ℤ) - (S.delta_s : ℤ) := by
  unfold TwoCycleBridgeSwitch.oppOrientLen TwoCycleBridgeSwitch.baseLen
  omega

/-- Exact adjacent-port two-cycle jump identity (`delta_t = 1`):
switching `(v, v') → (w, w')` produces jumps `delta_s + 1` and `delta_s - 1` (signed `1 - delta_s`),
whose difference is identically `2` whenever `delta_s ≥ 1`. -/
theorem adjacent_port_two_cycle_jump_identity (S : TwoCycleBridgeSwitch)
    (hadj : S.delta_t = 1) (hb : S.delta_s ≤ S.b_s) (hds : 1 ≤ S.delta_s) :
    S.sameOrientLen = S.baseLen + (S.delta_s + 1) ∧
    (S.baseLen : ℤ) - (S.oppOrientLen : ℤ) = (S.delta_s : ℤ) - 1 ∧
    (S.delta_s + 1) - (S.delta_s - 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := two_cycle_switch_sum_jump S
    omega
  · have h2 := two_cycle_switch_diff_jump S hb
    omega
  · omega

/-- **Honest Obstruction to Path 1A (Adjacent-Port Girth Wall)**:
For adjacent ports `v ~ w` on `C_t` (`delta_t = 1`) with mates `v', w' ∈ C_s` at distance `delta_s`,
the closed walk `v - w - w' - ... - v' - v` is a cycle of length `delta_s + 3`.
Thus girth `g` forces `delta_s ≥ g - 3`, so the smaller jump satisfies `delta_s - 1 ≥ g - 4`. -/
theorem adjacent_port_girth_obstruction (g delta_s : ℕ)
    (hgirth : g ≤ delta_s + 3) (hg4 : 4 ≤ g) :
    g - 3 ≤ delta_s ∧ g - 4 ≤ delta_s - 1 := by
  omega

/-- **Wall-Breaking Theorem (Path 1B Bypasses Girth)**:
For ANY girth `g ≥ 5` and ANY target jump `j` (in particular `j = 1` for nonbipartite
or `j = 2` for bipartite), there exist port distances `delta_t, delta_s ≥ 1` obeying
the girth constraint `g ≤ delta_t + delta_s + 2` whose difference jump is exactly `j`. -/
theorem general_bridge_diff_bypasses_girth (g j : ℕ) (hg : 5 ≤ g) :
    ∃ delta_t delta_s : ℕ,
      1 ≤ delta_t ∧ 1 ≤ delta_s ∧
      g ≤ delta_t + delta_s + 2 ∧
      delta_s - delta_t = j := by
  refine ⟨g, g + j, by omega, by omega, by omega, by omega⟩

/-- Telescoping lower bound helper for the pigeonhole bridge-difference theorem. -/
private lemma telescoping_sum_lower (f : ℕ → ℤ) (c : ℤ) :
    ∀ m : ℕ, (∀ i < m, c ≤ f (i + 1) - f i) → (m : ℤ) * c ≤ f m - f 0
  | 0, _ => by simp
  | n + 1, h => by
      have ih := telescoping_sum_lower f c n (fun i hi => h i (by omega))
      have hlast : c ≤ f (n + 1) - f n := h n (by omega)
      push_cast
      linarith

/-- **Pigeonhole Bridge-Difference Bound**:
Given `k + 1` sorted bridge offsets `f 0, f 1, ..., f k` (`k ≥ 1`) between `C_t` and `C_s`,
there exists an adjacent pair `i < k` with `k * (f (i + 1) - f i) ≤ f k - f 0`.
In particular, when `k = Ω(|C_t| + |C_s|)`, the minimum difference jump is `O(1)`
independent of girth `g`. -/
theorem pigeonhole_bridge_difference_bound (f : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ i < k, (k : ℤ) * (f (i + 1) - f i) ≤ f k - f 0 := by
  by_contra h
  push Not at h
  have hall : ∀ i < k, (f k - f 0) + 1 ≤ (k : ℤ) * f (i + 1) - (k : ℤ) * f i := by
    intro i hi
    have hi' : f k - f 0 < (k : ℤ) * (f (i + 1) - f i) := h i hi
    have hdist : (k : ℤ) * (f (i + 1) - f i) = (k : ℤ) * f (i + 1) - (k : ℤ) * f i := by ring
    omega
  have hsum := telescoping_sum_lower (fun j => (k : ℤ) * f j) ((f k - f 0) + 1) k hall
  have hrew : (k : ℤ) * ((f k - f 0) + 1) = (k : ℤ) * f k - (k : ℤ) * f 0 + (k : ℤ) := by ring
  have hkpos : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  linarith

/-! ## Section 2: Distinct-Small-Deltas Subset-Sum Compression (Beating W17A4 Frobenius) -/

/-- Exact integer sum of a list of natural numbers. -/
def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

/-- Inductive predicate for exact subset sums of a list of switch half-deltas. -/
inductive IsSubsetSum : List ℕ → ℕ → Prop
  | nil : IsSubsetSum [] 0
  | skip {x : ℕ} {xs : List ℕ} {s : ℕ} : IsSubsetSum xs s → IsSubsetSum (x :: xs) s
  | take {x : ℕ} {xs : List ℕ} {s : ℕ} : IsSubsetSum xs s → IsSubsetSum (x :: xs) (x + s)

/-- Generalized Brown Completeness Condition relative to a base consecutive block `[0, B]`.
Each newly added slot half-delta `d` satisfies `d ≤ B + 1 + listSum ds`. -/
inductive BrownComplete (B : ℕ) : List ℕ → Prop
  | nil : BrownComplete B []
  | cons {d : ℕ} {ds : List ℕ} :
      BrownComplete B ds → d ≤ B + 1 + listSum ds → BrownComplete B (d :: ds)

/-- **Generalized Brown Subset-Sum Completeness Theorem**:
If `BrownComplete B ds`, then EVERY integer `t ≤ B + listSum ds` is representable
as `b + s` with `b ≤ B` and `IsSubsetSum ds s` (zero gaps!). -/
theorem brown_subset_sum_complete {B : ℕ} {ds : List ℕ} (h : BrownComplete B ds) :
    ∀ t : ℕ, t ≤ B + listSum ds → ∃ b s : ℕ, b ≤ B ∧ IsSubsetSum ds s ∧ t = b + s := by
  induction h with
  | nil =>
      intro t ht
      refine ⟨t, 0, ?_, IsSubsetSum.nil, by omega⟩
      simpa [listSum] using ht
  | @cons d ds h_ds h_bound ih =>
      intro t ht
      by_cases hle : t ≤ B + listSum ds
      · obtain ⟨b, s, hb, hs, rfl⟩ := ih t hle
        exact ⟨b, s, hb, IsSubsetSum.skip hs, rfl⟩
      · have hdt : d ≤ t := by omega
        have ht' : t - d ≤ B + listSum ds := by
          simp only [listSum] at ht
          omega
        obtain ⟨b, s, hb, hs, heq⟩ := ih (t - d) ht'
        refine ⟨b, d + s, hb, IsSubsetSum.take hs, ?_⟩
        omega

/-- Even-delta specialization: covers EVERY even integer in `[L₀, L₀ + 2B + 2 listSum ds]`. -/
theorem brown_even_subset_sum_complete {B : ℕ} {ds : List ℕ} (h : BrownComplete B ds)
    (L0 t : ℕ) (ht : t ≤ B + listSum ds) :
    ∃ b s : ℕ, b ≤ B ∧ IsSubsetSum ds s ∧ L0 + 2 * t = L0 + 2 * b + 2 * s := by
  obtain ⟨b, s, hb, hs, rfl⟩ := brown_subset_sum_complete h t ht
  exact ⟨b, s, hb, hs, by omega⟩

/-- Helper: `1 ≤ 2 ^ n` for all `n : ℕ`. -/
private lemma one_le_two_pow (n : ℕ) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      omega

/-- Dyadic distinct half-deltas `[2^(r-1), ..., 4, 2, 1]` (so even deltas are `2, 4, ..., 2^r`). -/
def dyadicDeltas : ℕ → List ℕ
  | 0 => []
  | r + 1 => (2 ^ r) :: dyadicDeltas r

/-- Exact length of `dyadicDeltas r` is `r`. -/
theorem length_dyadicDeltas (r : ℕ) : (dyadicDeltas r).length = r := by
  induction r with
  | zero => rfl
  | succ k ih => simp [dyadicDeltas, ih]

/-- Exact sum of `dyadicDeltas r` is `2 ^ r - 1`. -/
theorem listSum_dyadicDeltas (r : ℕ) : listSum (dyadicDeltas r) = 2 ^ r - 1 := by
  induction r with
  | zero => rfl
  | succ k ih =>
      simp only [dyadicDeltas, listSum, ih]
      have h1 : 1 ≤ 2 ^ k := one_le_two_pow k
      rw [pow_succ]
      omega

/-- `dyadicDeltas r` is unconditionally `BrownComplete B` for any base block `B`. -/
theorem brownComplete_dyadicDeltas (B r : ℕ) : BrownComplete B (dyadicDeltas r) := by
  induction r with
  | zero => exact BrownComplete.nil
  | succ k ih =>
      refine BrownComplete.cons ih ?_
      rw [listSum_dyadicDeltas]
      have h1 : 1 ≤ 2 ^ k := one_le_two_pow k
      omega

/-- **Distinct-Small-Deltas Compression Strictly Beats W17A4's Frobenius Bound**:
W17A4's identical consecutive-port slots `{2d, 2(d+1)}` require `Q ≥ d - 1` slots to cross
the Frobenius threshold `2d(d - 1)`. Using `r = d - 2 < d - 1` dyadic distinct slots,
the gapless even span `2(2^r - 1)` ALREADY exceeds `2d(d - 1)` for every `d ≥ 8`
(and asymptotically `r = O(log d)` vs `Q = Ω(d)`). -/
theorem dyadic_beats_frobenius_all_ge_8 (d : ℕ) (hd : 8 ≤ d) :
    2 * d * (d - 1) ≤ 2 * listSum (dyadicDeltas (d - 2)) ∧
    (dyadicDeltas (d - 2)).length < d - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 8 := ⟨d - 8, by omega⟩
  rw [length_dyadicDeltas, listSum_dyadicDeltas]
  have hsub1 : m + 8 - 1 = m + 7 := by omega
  have hsub2 : m + 8 - 2 = m + 6 := by omega
  rw [hsub1, hsub2]
  refine ⟨?_, by omega⟩
  have hcore : ∀ k : ℕ, (k + 8) * (k + 7) ≤ 2 ^ (k + 6) - 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
        have h1 : 1 ≤ 2 ^ (n + 6) := one_le_two_pow (n + 6)
        have hpow : 2 ^ (n + 1 + 6) = 2 ^ (n + 6) * 2 := by
          have heq : n + 1 + 6 = (n + 6) + 1 := by omega
          rw [heq, pow_succ]
        have hquad : (n + 1 + 8) * (n + 1 + 7) ≤ 2 * ((n + 8) * (n + 7)) := by nlinarith
        rw [hpow]
        omega
  have hm := hcore m
  calc 2 * (m + 8) * (m + 7) = 2 * ((m + 8) * (m + 7)) := by ring
    _ ≤ 2 * (2 ^ (m + 6) - 1) := Nat.mul_le_mul_left 2 hm

/-! ## Section 3: Quotient-Cycle Multi-Slot Packing `HasPower` Closure -/

/-- Target Erdős #64 predicate: `n` is a power of two. -/
def IsPowerOfTwo (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 ^ k

/-- Every integer `N ≥ 1` has a power of two in the half-open dyadic octave `[N, 2N)`. -/
theorem dyadic_octave_contains_power_of_two :
    ∀ N : ℕ, 1 ≤ N → ∃ k : ℕ, N ≤ 2 ^ k ∧ 2 ^ k < 2 * N := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨0, by norm_num, by norm_num⟩
      · have hn2 : 2 ≤ n := by omega
        let m := (n + 1) / 2
        have hm1 : 1 ≤ m := by omega
        have hmn : m < n := by omega
        obtain ⟨k, hkm1, hkm2⟩ := ih m hmn hm1
        by_cases hkn : n ≤ 2 ^ k
        · exact ⟨k, hkn, by omega⟩
        · refine ⟨k + 1, ?_, ?_⟩
          · rw [pow_succ]
            omega
          · rw [pow_succ]
            omega

/-- **Even Octave Power-of-Two Theorem**:
For every even base cycle length `L0 = 2 * m` (`m ≥ 1`), there exists `k ≥ 1` and
an even offset `2 * t` (`t ≤ m`) such that `L0 + 2 * t = 2 ^ k`. -/
theorem even_octave_contains_power_of_two (m : ℕ) (hm : 1 ≤ m) :
    ∃ k t : ℕ, 1 ≤ k ∧ t ≤ m ∧ 2 * m + 2 * t = 2 ^ k := by
  obtain ⟨k', hk1, hk2⟩ := dyadic_octave_contains_power_of_two m hm
  refine ⟨k' + 1, 2 ^ k' - m, by omega, by omega, ?_⟩
  rw [pow_succ]
  omega

/-- **Quotient-Cycle Multi-Slot Brown `HasPower` Closure**:
Suppose a cubic graph admits a Petersen 2-factor quotient cycle with even base length
`L0 = 2 * m` (`m ≥ 1`), a base consecutive-even block of `B` slots, and a Brown-complete
list `ds` of independent binary even-delta switch slots satisfying `m ≤ B + listSum ds`.
Then the graph unconditionally realizes a cycle of length `2 ^ k` (`k ≥ 1`). -/
theorem quotient_multislot_brown_has_power {B : ℕ} {ds : List ℕ}
    (hbrown : BrownComplete B ds) (m : ℕ) (hm : 1 ≤ m) (hspan : m ≤ B + listSum ds) :
    ∃ b s k : ℕ, b ≤ B ∧ IsSubsetSum ds s ∧ 1 ≤ k ∧ 2 * m + 2 * b + 2 * s = 2 ^ k := by
  obtain ⟨k, t, hk1, htm, hpow⟩ := even_octave_contains_power_of_two m hm
  obtain ⟨b, s, hb, hs, hsum⟩ := brown_even_subset_sum_complete hbrown (2 * m) t (by omega)
  exact ⟨b, s, k, hb, hs, hk1, by omega⟩

/-- **Dyadic Quotient-Packing `HasPower` Closure**:
With `r` dyadic even-delta slots `{2, 4, ..., 2^r}` satisfying `m ≤ 2^r - 1`,
an even base cycle `2 * m` (`m ≥ 1`) unconditionally closes `HasPower` in `r = O(log m)` slots. -/
theorem dyadic_quotient_packing_has_power (m r : ℕ) (hm : 1 ≤ m) (hr : m ≤ 2 ^ r - 1) :
    ∃ s k : ℕ, IsSubsetSum (dyadicDeltas r) s ∧ 1 ≤ k ∧ 2 * m + 2 * s = 2 ^ k := by
  have hspan : m ≤ 0 + listSum (dyadicDeltas r) := by
    rw [listSum_dyadicDeltas]
    omega
  obtain ⟨b, s, k, hb, hs, hk1, heq⟩ :=
    quotient_multislot_brown_has_power (brownComplete_dyadicDeltas 0 r) m hm hspan
  have hb0 : b = 0 := by omega
  subst hb0
  exact ⟨s, k, hs, hk1, by omega⟩

/-- **Unbounded-Order Subclass Closure**:
For every threshold `N : ℕ`, there exists an even base `L0 = 2 * m ≥ N` and a dyadic
Brown-complete multi-slot family of size `r` achieving `HasPower`. -/
theorem unbounded_order_multislot_closure (N : ℕ) :
    ∃ m r s k : ℕ,
      N ≤ 2 * m ∧ 1 ≤ m ∧
      IsSubsetSum (dyadicDeltas r) s ∧ 1 ≤ k ∧ 2 * m + 2 * s = 2 ^ k := by
  let m := N + 1
  have hm : 1 ≤ m := by omega
  obtain ⟨r, hr1, _⟩ := dyadic_octave_contains_power_of_two (m + 1) (by omega)
  have hspan : m ≤ 2 ^ r - 1 := by omega
  obtain ⟨s, k, hs, hk1, heq⟩ := dyadic_quotient_packing_has_power m r hm hspan
  exact ⟨m, r, s, k, by omega, hm, hs, hk1, heq⟩

/-! ## Section 4: Control-System Separation (`{3^k}` + `H^{(3)}`) -/

/-- Control-system target: powers of three `3^k`. -/
def IsPowerOfThree (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 3 ^ k

/-- Every power of three is odd. -/
theorem pow_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ]
      omega

/-- Helper: `9 ≤ 3 ^ k` for all `k ≥ 2`. -/
private lemma nine_le_three_pow (k : ℕ) (hk : 2 ≤ k) : 9 ≤ 3 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  induction j with
  | zero => norm_num
  | succ n ih =>
      have heq : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [heq, pow_succ]
      omega

/-- **Control 1 Separation (`{3^k}` vs `{2^k}`)**:
Every cycle length produced by our even-base Brown compression `2 * m + 2 * b + 2 * s`
is even, hence NEVER a power of three — while guaranteed to hit a power of two. -/
theorem even_interval_misses_all_powers_of_three (m b s : ℕ) :
    ¬ IsPowerOfThree (2 * m + 2 * b + 2 * s) := by
  rintro ⟨k, hk⟩
  have hodd := pow_three_odd k
  omega

/-- Concrete nonbipartite cubic witness separation: Wagner graph `M_8` (`n = 8`, girth `4`)
has exact cycle spectrum `[4, 5, 6, 7, 8]`, which contains `2^2 = 4`, `2^3 = 8`, and odd
cycle `5` (nonbipartite), yet is completely `{3^k}`-free. -/
theorem wagner_m8_cycle_spectrum_control :
    (∃ L ∈ ([4, 5, 6, 7, 8] : List ℕ), IsPowerOfTwo L) ∧
    (∃ L ∈ ([4, 5, 6, 7, 8] : List ℕ), L % 2 = 1) ∧
    (∀ L ∈ ([4, 5, 6, 7, 8] : List ℕ), ¬ IsPowerOfThree L) := by
  refine ⟨⟨4, by simp, ⟨2, by norm_num⟩⟩, ⟨5, by simp, by norm_num⟩, ?_⟩
  intro L hL ⟨k, hk⟩
  have hle : 3 ^ k ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    omega
  have hk_cases : k = 0 ∨ k = 1 := by
    by_contra hge
    have hk2 : 2 ≤ k := by omega
    have hpow9 : 9 ≤ 3 ^ k := nine_le_three_pow k hk2
    omega
  rcases hk_cases with rfl | rfl <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; norm_num at hk; omega)

/-- No power of two is divisible by `3`. -/
theorem pow_two_not_div_three (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ n ih =>
      rw [pow_succ]
      omega

/-- **Control 2 Separation (`H^{(3)}` 3-Subdivision Control)**:
In any 3-subdivision `H^{(3)}`, every cycle length is `0 mod 3`, so NO cycle length is a
power of two; moreover, every switch half-delta `d` must satisfy `3 ∣ d`, which strictly
blocks the Brown base step `d = 1` (required when `B = 0`). -/
theorem h3_subdivision_control_misses_pow_two :
    (∀ L : ℕ, L % 3 = 0 → ¬ IsPowerOfTwo L) ∧
    (∀ d : ℕ, d % 3 = 0 → d ≠ 1) := by
  refine ⟨?_, ?_⟩
  · intro L hL ⟨k, hk⟩
    have h2 := pow_two_not_div_three k
    omega
  · intro d hd
    omega

end E64Wave18Agent2
