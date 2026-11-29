import Mathlib.Tactic

/-!
# Erdős Problem #64 — Wave 12 Agent 5 (Target I: General Non-Periodic / Mixed-Scale Rigid Serial-2-Cut Chain Exclusion)

Formalizes general additive-combinatorics, sumset-growth, dyadic-hitting, and
rigid-contraction minimality-exclusion theorems for arbitrary (non-periodic,
mixed-scale) serial-2-cut chains of `K` 4-port blocks `(M_1, ..., M_K)`:

1. **Non-Periodic Subset-Sum Covering**:
   - `subsetSum_bounded_gap`: Any unordered list of steps `Δ_i ≤ M` achieves gap `< M`
     across `[0, ∑ Δ_i]`.
   - `subsetSum_prefix_dominant_complete`: Any non-periodic list satisfying prefix-dominance
     (`d_j ≤ 1 + ∑_{i < j} d_i`) covers the entire integer interval `[0, ∑ d_i]`.
   - `frobenius_two_step_complete_interval`: Mixing `c1 ≥ v - 1` blocks of step `u` and
     `c2 ≥ u - 1` blocks of step `v` (`gcd(u, v) = 1`) covers the complete symmetric
     Frobenius interval `[(u-1)(v-1), c1*u + c2*v - (u-1)(v-1)]`.
2. **All-Scale Dyadic-Hitting Theorems**:
   - `dyadic_stride_octave_contains_pow2`: Sharp power-of-2 stride `2^r` hitting theorem
     (`4 ≤ A`, `2^r ≤ A`, `2^r ∣ A`, `A - 2^(r+1) ≤ S` forces `2^k ∈ [A, A + S]`).
   - `mixed_chain_dyadic_stride_forces_pow2`: Master non-periodic mixed-scale chain
     exclusion theorem for prefix-dominant dyadic-stride steps `Δ_i = 2^r * d_i`.
   - `mixed_two_scale_chain_forces_pow2`: Master non-periodic two-scale mixed chain
     exclusion theorem for coprime-scaled steps `2^r * u` and `2^r * v`.
   - `odd_mod_stride_hits_pow2` (plus `mod3_stride_hits_pow2`, `mod5_stride_hits_pow2`):
     General odd-modulus stride `m` dyadic hitting theorem when `A ≡ 2^j (mod m)` and
     `S ≥ (2^t - 1) * A` with `2^t ≡ 1 (mod m)`.
3. **Exact Rigid-Case Classification & Minimality Contraction Exclusion**:
   - `rigid_chain_pigeonhole_zero_mod_subchain`: Pigeonhole Principle yields a nonempty
     contiguous zero-mod-`m` subchain in any chain of `K ≥ m` blocks.
   - `rigid_odd_prime_contraction_preserves_non_pow2`: Contracting a zero-mod-`p` subchain
     (odd prime `p`) preserves non-power-of-2 cycle lengths, killing long `p ∣ L` chains.
   - `rigid_dyadic_misaligned_not_pow2` & `rigid_dyadic_contraction_preserves_non_pow2`:
     If `2^r ∤ A` and `2^r ∣ Δ_i`, no cycle length `≥ 2^r` is a power of 2, and contracting
     a zero-mod-`2^r` subchain (guaranteed for `K ≥ 2^r`) preserves `2^r ∤ L`.
   - `rigid_octave_slack_contraction_preserves_non_pow2`: Contracting any rigid subchain
     of length `D < L_min - 2^k` inside an octave `(2^k, 2^(k+1))` preserves power-of-2-freeness.

Zero `sorry`, zero `native_decide`, standard axioms only, `-DwarningAsError=true`.
-/

namespace E64Wave12Agent5

/-- A natural number is a power of 2 at least 4 (`2^k` with `k ≥ 2`). -/
def IsPow2Ge4 (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

/-- Subset-sum membership for an arbitrary (non-periodic, unordered) list of step sizes. -/
inductive SubsetSum : List ℕ → ℕ → Prop
  | nil : SubsetSum [] 0
  | skip {d : ℕ} {ds : List ℕ} {s : ℕ} : SubsetSum ds s → SubsetSum (d :: ds) s
  | take {d : ℕ} {ds : List ℕ} {s : ℕ} : SubsetSum ds s → SubsetSum (d :: ds) (d + s)

/-- Prefix-dominance (gap-free) condition on a list `ds` ordered from largest/outermost
step at the head to base step at the tail (`d_j ≤ 1 + ∑_{i < j} d_i`). -/
def PrefixDominant : List ℕ → Prop
  | [] => True
  | d :: rest => d ≤ rest.sum + 1 ∧ PrefixDominant rest

/-! ## Section 1: Basic Subset-Sum Algebra & Non-Periodic Covering Theorems -/

lemma subsetSum_zero : ∀ ds : List ℕ, SubsetSum ds 0
  | [] => .nil
  | _ :: rest => .skip (subsetSum_zero rest)

lemma subsetSum_sum : ∀ ds : List ℕ, SubsetSum ds ds.sum
  | [] => .nil
  | _ :: rest => .take (subsetSum_sum rest)

lemma subsetSum_le_sum {ds : List ℕ} {s : ℕ} (h : SubsetSum ds s) : s ≤ ds.sum := by
  induction h with
  | nil => exact le_rfl
  | skip _ ih => simp only [List.sum_cons]; omega
  | take _ ih => simp only [List.sum_cons]; omega

lemma subsetSum_scale (g : ℕ) {ds : List ℕ} {s : ℕ} (h : SubsetSum ds s) :
    SubsetSum (ds.map (g * ·)) (g * s) := by
  induction h with
  | nil => simp only [List.map_nil, mul_zero]; exact .nil
  | skip _ ih => simp only [List.map_cons]; exact .skip ih
  | take _ ih =>
    simp only [List.map_cons, Nat.mul_add]
    exact .take ih

lemma subsetSum_append {ds1 ds2 : List ℕ} {s1 s2 : ℕ}
    (h1 : SubsetSum ds1 s1) (h2 : SubsetSum ds2 s2) :
    SubsetSum (ds1 ++ ds2) (s1 + s2) := by
  induction h1 with
  | nil => simpa using h2
  | skip _ ih => simp only [List.cons_append]; exact .skip ih
  | take _ ih =>
    simp only [List.cons_append, Nat.add_assoc]
    exact .take ih

lemma subsetSum_replicate (c d : ℕ) :
    ∀ j : ℕ, j ≤ c → SubsetSum (List.replicate c d) (j * d) := by
  induction c with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.replicate_zero, zero_mul]
    exact .nil
  | succ c ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [zero_mul]
      exact subsetSum_zero _
    | succ j' =>
      rw [List.replicate_succ, show (j' + 1) * d = d + j' * d by ring]
      exact .take (ih j' (by omega))

/-- **Bounded-Gap Subset-Sum Density Theorem (Non-Periodic, Arbitrary Order)**:
for any list `ds` of step sizes bounded above by `M ≥ 1` and any target `x ≤ ds.sum`,
there exists a subset sum `s ∈ Σ(ds)` with `x ≤ s < x + M`. -/
theorem subsetSum_bounded_gap (ds : List ℕ) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : ∀ d ∈ ds, d ≤ M) :
    ∀ x : ℕ, x ≤ ds.sum → ∃ s : ℕ, SubsetSum ds s ∧ x ≤ s ∧ s < x + M := by
  induction ds with
  | nil =>
    intro x hx
    simp only [List.sum_nil] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    exact ⟨0, .nil, le_rfl, by omega⟩
  | cons d rest ih =>
    intro x hx
    have hd : d ≤ M := hM d (by simp)
    have hrest : ∀ y ∈ rest, y ≤ M := fun y hy => hM y (by simp [hy])
    simp only [List.sum_cons] at hx
    by_cases h1 : x ≤ rest.sum
    · obtain ⟨s, hs, hlo, hhi⟩ := ih hrest x h1
      exact ⟨s, .skip hs, hlo, hhi⟩
    · by_cases h2 : x < d
      · refine ⟨d, ?_, by omega, by omega⟩
        simpa using SubsetSum.take (d := d) (subsetSum_zero rest)
      · obtain ⟨s, hs, hlo, hhi⟩ := ih hrest (x - d) (by omega)
        exact ⟨d + s, .take hs, by omega, by omega⟩

/-- **Non-Periodic Prefix-Dominant Complete Covering Theorem**:
if `ds` satisfies `PrefixDominant ds`, then `Σ(ds)` contains every integer in `[0, ds.sum]`. -/
theorem subsetSum_prefix_dominant_complete (ds : List ℕ) (hdom : PrefixDominant ds) :
    ∀ x : ℕ, x ≤ ds.sum → SubsetSum ds x := by
  induction ds with
  | nil =>
    intro x hx
    simp only [List.sum_nil] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    exact .nil
  | cons d rest ih =>
    intro x hx
    rcases hdom with ⟨hd, hrest⟩
    simp only [List.sum_cons] at hx
    by_cases h1 : x ≤ rest.sum
    · exact .skip (ih hrest x h1)
    · have hge : d ≤ x := by omega
      have hs := ih hrest (x - d) (by omega)
      rw [show x = d + (x - d) by omega]
      exact .take hs

private lemma exists_mod_inv_of_coprime (v u : ℕ) (hcop : Nat.Coprime v u) (hu : 1 < u) :
    ∃ inv : ℕ, (v * inv) % u = 1 := by
  have hbez : (1 : ℤ) = (v : ℤ) * Int.gcdA (v : ℤ) (u : ℤ) + (u : ℤ) * Int.gcdB (v : ℤ) (u : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (v : ℤ) (u : ℤ)
    have hg : Int.gcd (v : ℤ) (u : ℤ) = 1 := by
      simpa [Int.gcd_natCast_natCast] using hcop
    rw [hg] at h
    simpa using h
  have hu0 : (u : ℤ) ≠ 0 := by omega
  let a_mod : ℤ := Int.gcdA (v : ℤ) (u : ℤ) % (u : ℤ)
  have ha_nonneg : 0 ≤ a_mod := Int.emod_nonneg _ hu0
  let inv : ℕ := a_mod.toNat
  have hinv_cast : (inv : ℤ) = a_mod := Int.toNat_of_nonneg ha_nonneg
  refine ⟨inv, ?_⟩
  have hmod_int : (((v * inv : ℕ) % u : ℕ) : ℤ) = 1 := by
    rw [Int.natCast_emod, Nat.cast_mul, hinv_cast]
    dsimp [a_mod]
    rw [Int.mul_emod_right, ← Int.mul_emod, Int.mul_emod]
    have hmul_mod : ((v : ℤ) * Int.gcdA (v : ℤ) (u : ℤ)) % (u : ℤ) = 1 := by
      have heq : (v : ℤ) * Int.gcdA (v : ℤ) (u : ℤ) = 1 + (u : ℤ) * (-Int.gcdB (v : ℤ) (u : ℤ)) := by
        linarith
      rw [heq, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [← Int.mul_emod, hmul_mod]
  exact Int.ofNat.inj hmod_int

/-- **Symmetric Finite Frobenius Covering Theorem (Two Coprime Scales)**:
given `c1 ≥ v - 1` copies of `u` and `c2 ≥ u - 1` copies of `v` with `gcd(u, v) = 1`,
every integer `m` in `[(u - 1) * (v - 1), c1 * u + c2 * v - (u - 1) * (v - 1)]`
is representable as `x * u + y * v` with `0 ≤ x ≤ c1` and `0 ≤ y ≤ c2`. -/
theorem frobenius_two_step_complete_interval (u v c1 c2 m : ℕ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : Nat.Coprime u v)
    (hc1 : v - 1 ≤ c1) (hc2 : u - 1 ≤ c2)
    (hlo : (u - 1) * (v - 1) ≤ m)
    (hhi : m + (u - 1) * (v - 1) ≤ c1 * u + c2 * v) :
    ∃ x y : ℕ, x ≤ c1 ∧ y ≤ c2 ∧ x * u + y * v = m := by
  by_cases hu1 : u = 1
  · subst hu1
    simp only [tsub_self, zero_mul, mul_one, add_zero] at hlo hhi
    by_cases hdiv : m / v ≤ c2
    · refine ⟨m % v, m / v, ?_, hdiv, ?_⟩
      · have hlt : m % v < v := Nat.mod_lt m (by omega)
        omega
      · have h := Nat.div_add_mod m v
        linarith
    · refine ⟨m - c2 * v, c2, ?_, le_rfl, ?_⟩
      · have hle : c2 * v ≤ m := by
          have : c2 + 1 ≤ m / v := by omega
          have := Nat.mul_le_mul_right v this
          have := Nat.div_mul_le_self m v
          nlinarith
        omega
      · have hle : c2 * v ≤ m := by
          have : c2 + 1 ≤ m / v := by omega
          have := Nat.mul_le_mul_right v this
          have := Nat.div_mul_le_self m v
          nlinarith
        omega
  · have hu2 : 1 < u := by omega
    obtain ⟨inv, hinv⟩ := exists_mod_inv_of_coprime v u (Nat.Coprime.symm hcop) hu2
    let y0 := (m * inv) % u
    have hy0_lt : y0 < u := Nat.mod_lt _ (by omega)
    have hy0_le : y0 ≤ u - 1 := by omega
    have hy0_c2 : y0 ≤ c2 := by omega
    have hmod_eq : (y0 * v) % u = m % u := by
      calc (y0 * v) % u
          = (((m * inv) % u) * v) % u := rfl
        _ = (m * inv * v) % u := by rw [Nat.mod_mul_mod]
        _ = (m * (v * inv)) % u := by ring_nf
        _ = (m * ((v * inv) % u)) % u := by rw [Nat.mul_mod_mod]
        _ = (m * 1) % u := by rw [hinv]
        _ = m % u := by rw [mul_one]
    have hy0v_le : y0 * v ≤ m := by
      by_contra hgt
      push Not at hgt
      have hbound : y0 * v ≤ (u - 1) * v := Nat.mul_le_mul_right v hy0_le
      have hdecomp : (u - 1) * v = (u - 1) * (v - 1) + (u - 1) := by
        have : v = (v - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      have hdiff_lt : y0 * v - m < u := by omega
      have hdiff_pos : 0 < y0 * v - m := by omega
      have hdvd : u ∣ (y0 * v - m) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have h1 := Nat.div_add_mod (y0 * v) u
        have h2 := Nat.div_add_mod m u
        have hsub : y0 * v - m = u * (y0 * v / u - m / u) := by
          have : m / u ≤ y0 * v / u := Nat.div_le_div_right (by omega)
          rw [Nat.mul_sub]
          omega
        rw [hsub, Nat.mul_mod_right]
      have hle_u : u ≤ y0 * v - m := Nat.le_of_dvd hdiff_pos hdvd
      omega
    have hdvd_sub : u ∣ (m - y0 * v) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 := Nat.div_add_mod m u
      have h2 := Nat.div_add_mod (y0 * v) u
      have hsub : m - y0 * v = u * (m / u - y0 * v / u) := by
        have : y0 * v / u ≤ m / u := Nat.div_le_div_right hy0v_le
        rw [Nat.mul_sub]
        omega
      rw [hsub, Nat.mul_mod_right]
    let x0 := (m - y0 * v) / u
    have hx0_mul : x0 * u = m - y0 * v := Nat.div_mul_cancel hdvd_sub
    have hx0_eq : x0 * u + y0 * v = m := by omega
    let q := min ((c2 - y0) / u) (x0 / v)
    let x := x0 - q * v
    let y := y0 + q * u
    have hq_le1 : q ≤ (c2 - y0) / u := Nat.min_le_left _ _
    have hq_le2 : q ≤ x0 / v := Nat.min_le_right _ _
    have hqv_le : q * v ≤ x0 := by
      calc q * v ≤ (x0 / v) * v := Nat.mul_le_mul_right v hq_le2
        _ ≤ x0 := Nat.div_mul_le_self x0 v
    have hqu_le : q * u ≤ c2 - y0 := by
      calc q * u ≤ ((c2 - y0) / u) * u := Nat.mul_le_mul_right u hq_le1
        _ ≤ c2 - y0 := Nat.div_mul_le_self (c2 - y0) u
    have hy_le : y ≤ c2 := by omega
    have hxy_eq : x * u + y * v = m := by
      have h1 : x * u + (q * v) * u = x0 * u := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqv_le]
      have h2 : (q * u) * v = (q * v) * u := by ring
      have h3 : y * v = y0 * v + (q * u) * v := by
        dsimp [y]; ring
      omega
    refine ⟨x, y, ?_, hy_le, hxy_eq⟩
    by_cases hcase : (c2 - y0) / u ≤ x0 / v
    · have hq_eq : q = (c2 - y0) / u := Nat.min_eq_left hcase
      have hrem_lt : c2 - y < u := by
        have h1 : ((c2 - y0) / u) * u + (c2 - y0) % u = c2 - y0 := by
          rw [mul_comm]; exact Nat.div_add_mod (c2 - y0) u
        have h2 : (c2 - y0) % u < u := Nat.mod_lt _ (by omega)
        have h3 : y = y0 + ((c2 - y0) / u) * u := by dsimp [y]; rw [hq_eq]
        omega
      have hrem_le : c2 - y ≤ u - 1 := by omega
      have hremv : (c2 - y) * v ≤ (u - 1) * v := Nat.mul_le_mul_right v hrem_le
      have hdecomp : (u - 1) * v = (u - 1) * (v - 1) + (u - 1) := by
        have : v = (v - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      have hcv : y * v + (c2 - y) * v = c2 * v := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hy_le]
      have hxu_lt : x * u < (c1 + 1) * u := by
        have : (c1 + 1) * u = c1 * u + u := by ring
        omega
      by_contra hx_gt
      push Not at hx_gt
      have : (c1 + 1) * u ≤ x * u := Nat.mul_le_mul_right u hx_gt
      omega
    · have hq_eq : q = x0 / v := Nat.min_eq_right (by omega)
      have hx_lt : x < v := by
        have h1 : (x0 / v) * v + x0 % v = x0 := by
          rw [mul_comm]; exact Nat.div_add_mod x0 v
        have h2 : x0 % v < v := Nat.mod_lt _ (by omega)
        have h3 : x = x0 - (x0 / v) * v := by dsimp [x]; rw [hq_eq]
        omega
      omega

/-! ## Section 2: All-Scale Dyadic-Hitting Theorems (Non-Periodic Chains) -/

private lemma exists_pow2_ge (a : ℕ) : ∃ k : ℕ, a ≤ 2 ^ k :=
  ⟨a, Nat.le_of_lt Nat.lt_two_pow_self⟩

/-- **Sharp All-Scale Dyadic-Stride Hitting Theorem (`g = 2^r`, `r ≥ 0`)**:
if `4 ≤ A`, `2^r ≤ A`, `2^r ∣ A`, and `A - 2^(r + 1) ≤ S`, then the stride-`2^r`
arithmetic progression `{A, A + 2^r, ..., A + S}` unconditionally contains a power of 2
`2^k` with `k ≥ 2`. -/
theorem dyadic_stride_octave_contains_pow2 (r A S : ℕ)
    (hA4 : 4 ≤ A) (hAr : 2 ^ r ≤ A) (hdvd : 2 ^ r ∣ A) (hspan : A - 2 ^ (r + 1) ≤ S) :
    ∃ k t : ℕ, 2 ≤ k ∧ t * 2 ^ r ≤ S ∧ A + t * 2 ^ r = 2 ^ k := by
  classical
  by_cases hAeq : A = 2 ^ r
  · have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr_le : r ≤ 1 := by omega
      have hpow : 2 ^ r ≤ 2 := by interval_cases r <;> norm_num
      omega
    exact ⟨r, 0, hr2, by simp, by simp [hAeq]⟩
  · have hAgt : 2 ^ r < A := by omega
    let k := Nat.find (exists_pow2_ge A)
    have hk_ge : A ≤ 2 ^ k := Nat.find_spec (exists_pow2_ge A)
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_le : k ≤ 1 := by omega
      have hpow : 2 ^ k ≤ 2 := by interval_cases k <;> norm_num
      omega
    have hkr : r < k := by
      by_contra hle
      have hpow : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hprev_lt : 2 ^ (k - 1) < A :=
      Nat.lt_of_not_ge (Nat.find_min (exists_pow2_ge A) (by omega))
    have hprev_dvd : 2 ^ r ∣ 2 ^ (k - 1) := Nat.pow_dvd_pow 2 (by omega)
    have hprev_step : 2 ^ (k - 1) + 2 ^ r ≤ A := by
      rcases hdvd with ⟨qA, hqA⟩
      rcases hprev_dvd with ⟨qP, hqP⟩
      have hpow_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      have hq_lt : qP < qA := by nlinarith
      nlinarith
    have hpow_dbl : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.pow_succ]
      omega
    have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by
      rw [Nat.pow_succ]; omega
    have hhi : 2 ^ k ≤ A + S := by omega
    have hdiff_dvd : 2 ^ r ∣ (2 ^ k - A) :=
      Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) hdvd
    refine ⟨k, (2 ^ k - A) / 2 ^ r, hk2, ?_, ?_⟩
    · have hmul := Nat.div_mul_cancel hdiff_dvd
      omega
    · have hmul := Nat.div_mul_cancel hdiff_dvd
      omega

/-- **Master Non-Periodic Mixed-Scale Chain Exclusion Theorem (Prefix-Dominant Dyadic Stride)**:
if a chain of `K` 4-port blocks has non-uniform steps `Δ_i = 2^r * d_i` whose normalized
steps `ds` satisfy `PrefixDominant ds`, base length `A` with `4 ≤ A`, `2^r ≤ A`, `2^r ∣ A`,
and total flexibility `2^r * ds.sum ≥ A - 2^(r + 1)`, then `A + Σ(Δ)` unconditionally
contains a power of 2 `2^k` (`k ≥ 2`). -/
theorem mixed_chain_dyadic_stride_forces_pow2 (r A : ℕ) (ds : List ℕ)
    (hdom : PrefixDominant ds)
    (hA4 : 4 ≤ A) (hAr : 2 ^ r ≤ A) (hdvd : 2 ^ r ∣ A)
    (hspan : A - 2 ^ (r + 1) ≤ 2 ^ r * ds.sum) :
    ∃ s : ℕ, SubsetSum (ds.map (2 ^ r * ·)) s ∧ IsPow2Ge4 (A + s) := by
  obtain ⟨k, t, hk2, ht_le, hsum_eq⟩ :=
    dyadic_stride_octave_contains_pow2 r A (2 ^ r * ds.sum) hA4 hAr hdvd hspan
  have hpow_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have ht_ds : t ≤ ds.sum := by nlinarith
  have hs_d : SubsetSum ds t := subsetSum_prefix_dominant_complete ds hdom t ht_ds
  have hs_scaled : SubsetSum (ds.map (2 ^ r * ·)) (2 ^ r * t) := subsetSum_scale (2 ^ r) hs_d
  refine ⟨2 ^ r * t, hs_scaled, k, hk2, ?_⟩
  linarith

/-- **Master Non-Periodic Two-Scale Mixed Chain Exclusion Theorem**:
mixing `c1 ≥ v - 1` blocks of step `2^r * u` and `c2 ≥ u - 1` blocks of step `2^r * v`
(`gcd(u, v) = 1`) forces a `2^k`-cycle whenever the effective Frobenius-trimmed span covers
an octave of `A_eff = A + 2^r * (u - 1) * (v - 1)`. -/
theorem mixed_two_scale_chain_forces_pow2 (r u v c1 c2 A : ℕ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : Nat.Coprime u v)
    (hc1 : v - 1 ≤ c1) (hc2 : u - 1 ≤ c2)
    (hA4 : 4 ≤ A) (hAr : 2 ^ r ≤ A) (hdvd : 2 ^ r ∣ A)
    (hspan : A + 2 ^ r * (u - 1) * (v - 1) - 2 ^ (r + 1) ≤
             2 ^ r * (c1 * u + c2 * v - 2 * ((u - 1) * (v - 1))))
    (hnonneg : 2 * ((u - 1) * (v - 1)) ≤ c1 * u + c2 * v) :
    ∃ s : ℕ, SubsetSum (List.replicate c1 (2 ^ r * u) ++ List.replicate c2 (2 ^ r * v)) s ∧
      IsPow2Ge4 (A + s) := by
  let F := (u - 1) * (v - 1)
  let A_eff := A + 2 ^ r * F
  let S_eff := 2 ^ r * (c1 * u + c2 * v - 2 * F)
  have hAeff4 : 4 ≤ A_eff := by omega
  have hAeffr : 2 ^ r ≤ A_eff := by omega
  have hAeff_dvd : 2 ^ r ∣ A_eff := dvd_add hdvd (dvd_mul_right _ _)
  have hspan' : A_eff - 2 ^ (r + 1) ≤ S_eff := by
    dsimp [A_eff, S_eff, F]
    have hmul : 2 ^ r * ((u - 1) * (v - 1)) = 2 ^ r * (u - 1) * (v - 1) := by ring
    omega
  obtain ⟨k, t, hk2, ht_le, hsum_eq⟩ :=
    dyadic_stride_octave_contains_pow2 r A_eff S_eff hAeff4 hAeffr hAeff_dvd hspan'
  have hpow_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have ht_bound : t ≤ c1 * u + c2 * v - 2 * F := by
    dsimp [S_eff] at ht_le
    nlinarith
  let m := F + t
  have hm_lo : (u - 1) * (v - 1) ≤ m := by dsimp [m, F]; omega
  have hm_hi : m + (u - 1) * (v - 1) ≤ c1 * u + c2 * v := by dsimp [m, F]; omega
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    frobenius_two_step_complete_interval u v c1 c2 m hu hv hcop hc1 hc2 hm_lo hm_hi
  have hs1 : SubsetSum (List.replicate c1 (2 ^ r * u)) (x * (2 ^ r * u)) :=
    subsetSum_replicate c1 (2 ^ r * u) x hx
  have hs2 : SubsetSum (List.replicate c2 (2 ^ r * v)) (y * (2 ^ r * v)) :=
    subsetSum_replicate c2 (2 ^ r * v) y hy
  refine ⟨x * (2 ^ r * u) + y * (2 ^ r * v), subsetSum_append hs1 hs2, k, hk2, ?_⟩
  have hs_eq : x * (2 ^ r * u) + y * (2 ^ r * v) = 2 ^ r * (x * u + y * v) := by ring
  rw [hs_eq, hxy]
  have hm_eq : 2 ^ r * m = 2 ^ r * F + t * 2 ^ r := by dsimp [m]; ring
  dsimp [A_eff] at hsum_eq
  linarith

/-! ## Section 3: Odd-Modulus Stride Dyadic-Hitting Theorem -/

private lemma pow2_add_mul_mod (m j t : ℕ) (ht : 2 ^ t % m = 1 % m) :
    ∀ n : ℕ, 2 ^ (j + n * t) % m = 2 ^ j % m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show j + (n + 1) * t = (j + n * t) + t by ring, Nat.pow_add,
        Nat.mul_mod, ih, ht, ← Nat.mul_mod, mul_one]

/-- **Odd-Modulus Stride Dyadic-Hitting Theorem**:
if a chain covers the stride-`m` arithmetic progression `{A, A + m, ..., A + S}` with `A ≥ 4`,
`A ≡ 2^j (mod m)` (`2 ≤ j ≤ t + 1`), `2^t ≡ 1 (mod m)` (`t ≥ 1`), and `S ≥ (2^t - 1) * A`,
then `{A, A + m, ..., A + S}` unconditionally contains a power of 2 `2^k` (`k ≥ 2`). -/
theorem odd_mod_stride_hits_pow2 (m A S j t : ℕ)
    (_hm : 1 ≤ m) (hA4 : 4 ≤ A) (ht1 : 1 ≤ t) (hj2 : 2 ≤ j) (hj_le : j ≤ t + 1)
    (hAmod : 2 ^ j % m = A % m) (htmod : 2 ^ t % m = 1 % m)
    (hspan : (2 ^ t - 1) * A ≤ S) :
    ∃ k q : ℕ, 2 ≤ k ∧ q * m ≤ S ∧ A + q * m = 2 ^ k := by
  classical
  have hex : ∃ n : ℕ, A ≤ 2 ^ (j + n * t) := by
    refine ⟨A, ?_⟩
    have h1 : A ≤ j + A * t := by nlinarith
    exact le_trans h1 (Nat.le_of_lt Nat.lt_two_pow_self)
  let n := Nat.find hex
  have hn_ge : A ≤ 2 ^ (j + n * t) := Nat.find_spec hex
  have hpow_mod : 2 ^ (j + n * t) % m = A % m := by
    rw [pow2_add_mul_mod m j t htmod n, hAmod]
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hupper : 2 ^ (j + n * t) ≤ 2 ^ t * A := by
    by_cases hn0 : n = 0
    · rw [hn0]
      simp only [zero_mul, add_zero]
      have h1 : 2 ^ j ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) hj_le
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
      nlinarith
    · have hprev : 2 ^ (j + (n - 1) * t) < A :=
        Nat.lt_of_not_ge (Nat.find_min hex (by omega : n - 1 < n))
      have hstep : 2 ^ (j + n * t) = 2 ^ t * 2 ^ (j + (n - 1) * t) := by
        have : j + n * t = (j + (n - 1) * t) + t := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        rw [this, Nat.pow_add, mul_comm]
      rw [hstep]
      exact Nat.mul_le_mul_left (2 ^ t) (le_of_lt hprev)
  have hhi : 2 ^ (j + n * t) ≤ A + S := by
    have hmul : (2 ^ t - 1) * A + A = 2 ^ t * A := by
      have : (2 ^ t - 1) + 1 = 2 ^ t := by omega
      calc (2 ^ t - 1) * A + A = ((2 ^ t - 1) + 1) * A := by ring
        _ = 2 ^ t * A := by rw [this]
    omega
  have hdvd : m ∣ (2 ^ (j + n * t) - A) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h1 := Nat.div_add_mod (2 ^ (j + n * t)) m
    have h2 := Nat.div_add_mod A m
    have hsub : 2 ^ (j + n * t) - A = m * (2 ^ (j + n * t) / m - A / m) := by
      have : A / m ≤ 2 ^ (j + n * t) / m := Nat.div_le_div_right hn_ge
      rw [Nat.mul_sub]
      omega
    rw [hsub, Nat.mul_mod_right]
  refine ⟨j + n * t, (2 ^ (j + n * t) - A) / m, by omega, ?_, ?_⟩
  · have hmul := Nat.div_mul_cancel hdvd
    omega
  · have hmul := Nat.div_mul_cancel hdvd
    omega

/-- Explicit corollary for stride `3`: every `A ≥ 4` with `3 ∤ A` hits a `2^k` within span `3 * A`. -/
theorem mod3_stride_hits_pow2 (A S : ℕ) (hA4 : 4 ≤ A) (hndvd : A % 3 ≠ 0) (hspan : 3 * A ≤ S) :
    ∃ k q : ℕ, 2 ≤ k ∧ q * 3 ≤ S ∧ A + q * 3 = 2 ^ k := by
  have hcases : A % 3 = 1 ∨ A % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · exact odd_mod_stride_hits_pow2 3 A S 2 2 (by omega) hA4 (by omega) (by omega) (by omega)
      (by norm_num; omega) (by norm_num) (by norm_num; omega)
  · exact odd_mod_stride_hits_pow2 3 A S 3 2 (by omega) hA4 (by omega) (by omega) (by omega)
      (by norm_num; omega) (by norm_num) (by norm_num; omega)

/-- Explicit corollary for stride `5`: every `A ≥ 4` with `5 ∤ A` hits a `2^k` within span `15 * A`. -/
theorem mod5_stride_hits_pow2 (A S : ℕ) (hA4 : 4 ≤ A) (hndvd : A % 5 ≠ 0) (hspan : 15 * A ≤ S) :
    ∃ k q : ℕ, 2 ≤ k ∧ q * 5 ≤ S ∧ A + q * 5 = 2 ^ k := by
  have hcases : A % 5 = 1 ∨ A % 5 = 2 ∨ A % 5 = 3 ∨ A % 5 = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact odd_mod_stride_hits_pow2 5 A S 4 4 (by omega) hA4 (by omega) (by omega) (by omega)
      (by norm_num; omega) (by norm_num) (by norm_num; omega)
  · exact odd_mod_stride_hits_pow2 5 A S 5 4 (by omega) hA4 (by omega) (by omega) (by omega)
      (by norm_num; omega) (by norm_num) (by norm_num; omega)
  · exact odd_mod_stride_hits_pow2 5 A S 3 4 (by omega) hA4 (by omega) (by omega) (by omega)
      (by norm_num; omega) (by norm_num) (by norm_num; omega)
  · exact odd_mod_stride_hits_pow2 5 A S 2 4 (by omega) hA4 (by omega) (by omega) (by omega)
      (by norm_num; omega) (by norm_num) (by norm_num; omega)

/-! ## Section 4: Exact Rigid-Case Classification & Minimality Contraction Exclusion -/

/-- **Pigeonhole Zero-Mod-`m` Subchain Theorem**:
in any chain of `K ≥ m` blocks (`m ≥ 1`) with arbitrary base lengths `a : ℕ → ℕ`,
there exists a nonempty contiguous subchain `[i, j)` (`0 ≤ i < j ≤ K`) whose length sum
is divisible by `m`. -/
theorem rigid_chain_pigeonhole_zero_mod_subchain (m K : ℕ) (hm : 1 ≤ m) (hK : m ≤ K)
    (a : ℕ → ℕ) :
    ∃ i j : ℕ, i < j ∧ j ≤ K ∧ m ∣ ∑ t ∈ Finset.Ico i j, a t := by
  let pref : ℕ → ℕ := fun r => ∑ t ∈ Finset.range r, a t
  let f : ℕ → ℕ := fun r => pref r % m
  have hmaps : Set.MapsTo f (↑(Finset.range (K + 1))) (↑(Finset.range m)) := by
    intro r _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ (by omega)
  have hcard : (Finset.range m).card < (Finset.range (K + 1)).card := by
    simp only [Finset.card_range]
    omega
  obtain ⟨r1, hr1, r2, hr2, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hr1 hr2
  have hsplit : ∀ p q : ℕ, p < q → q ≤ K → pref p % m = pref q % m →
      ∃ i j : ℕ, i < j ∧ j ≤ K ∧ m ∣ ∑ t ∈ Finset.Ico i j, a t := by
    intro p q hpq hqK hmod
    refine ⟨p, q, hpq, hqK, ?_⟩
    have hsum_add : pref p + ∑ t ∈ Finset.Ico p q, a t = pref q := by
      dsimp [pref]
      rw [Finset.sum_range_add_sum_Ico a (le_of_lt hpq)]
    have hpref_le : pref p ≤ pref q := by omega
    have hico_eq : ∑ t ∈ Finset.Ico p q, a t = pref q - pref p := by omega
    rw [hico_eq, Nat.dvd_iff_mod_eq_zero]
    have h1 := Nat.div_add_mod (pref q) m
    have h2 := Nat.div_add_mod (pref p) m
    have hsub : pref q - pref p = m * (pref q / m - pref p / m) := by
      have : pref p / m ≤ pref q / m := Nat.div_le_div_right hpref_le
      rw [Nat.mul_sub]
      omega
    rw [hsub, Nat.mul_mod_right]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hsplit r1 r2 hlt (by omega) hfeq
  · exact hsplit r2 r1 hgt (by omega) hfeq.symm

/-- **Odd-Prime Rigid Contraction Minimality Exclusion**:
if an odd prime `p` divides `L` and a zero-mod-`p` subchain of length `D ≤ L` is contracted,
the contracted cycle length `L - D` remains divisible by `p` and hence is never `2^k`. -/
theorem rigid_odd_prime_contraction_preserves_non_pow2 (p L D : ℕ)
    (hp : Nat.Prime p) (hodd : p ≠ 2) (hL : p ∣ L) (hD : p ∣ D) :
    ¬ IsPow2Ge4 (L - D) := by
  rintro ⟨k, _, hk⟩
  have hdvd : p ∣ (L - D) := Nat.dvd_sub hL hD
  rw [hk] at hdvd
  have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
  have hge : 2 ≤ p := hp.two_le
  omega

/-- **Dyadic Misaligned Non-Power-of-2 Lemma**:
if `2^r ∤ L` and `2^r ≤ L`, then `L` cannot be a power of 2. -/
theorem rigid_dyadic_misaligned_not_pow2 (r L : ℕ) (hge : 2 ^ r ≤ L) (hndvd : ¬ 2 ^ r ∣ L) :
    ¬ IsPow2Ge4 L := by
  rintro ⟨k, _, rfl⟩
  have hrk : r ≤ k := by
    by_contra hlt
    have : 2 ^ k < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  exact hndvd (Nat.pow_dvd_pow 2 hrk)

/-- **Dyadic Misaligned Rigid Contraction Minimality Exclusion**:
if `2^r ∤ L` (e.g. `2^r ∣ Δ_i` for all blocks while `2^r ∤ A`) and a zero-mod-`2^r` subchain
of length `D` (guaranteed by Pigeonhole for `K ≥ 2^r`) is contracted with `D + 2^r ≤ L`,
the contracted length `L - D` remains non-divisible by `2^r` and `≥ 2^r`, hence never `2^k`. -/
theorem rigid_dyadic_contraction_preserves_non_pow2 (r L D : ℕ)
    (hL_ndvd : ¬ 2 ^ r ∣ L) (hD_dvd : 2 ^ r ∣ D) (hge : D + 2 ^ r ≤ L) :
    ¬ IsPow2Ge4 (L - D) := by
  apply rigid_dyadic_misaligned_not_pow2 r (L - D) (by omega)
  intro hdvd_sub
  have hsum : 2 ^ r ∣ (L - D) + D := dvd_add hdvd_sub hD_dvd
  rw [Nat.sub_add_cancel (by omega)] at hsum
  exact hL_ndvd hsum

/-- **Strict-Octave Slack Contraction Theorem (Strictly Rigid Chains)**:
if a strictly rigid chain's crossing length `L` lies in `(2^k, 2^(k+1))` and a subchain
of length `D < L - 2^k` is contracted, then `L - D ∈ (2^k, 2^(k+1))` is never a power of 2,
contradicting vertex-minimality of `MinimalBad`. -/
theorem rigid_octave_slack_contraction_preserves_non_pow2 (k L D : ℕ)
    (hlo : 2 ^ k < L - D) (hhi : L < 2 ^ (k + 1)) :
    ¬ IsPow2Ge4 (L - D) := by
  rintro ⟨j, _, hj⟩
  have hgt : 2 ^ k < 2 ^ j := by omega
  have hlt : 2 ^ j < 2 ^ (k + 1) := by omega
  have hkj : k < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hgt
  have hjk1 : j < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

end E64Wave12Agent5
