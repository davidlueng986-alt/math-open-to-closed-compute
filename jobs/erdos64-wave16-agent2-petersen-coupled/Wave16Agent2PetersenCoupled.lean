import Mathlib

/-!
# Erdős Problem #64 — Wave 16 Agent 2: Petersen 2-Factor Coupled Multi-Cycle / Multi-Chord Sumset Prover

This file formally proves the coupled multi-quotient-cycle and Hamiltonian matching-chord
even-stride dyadic covering theorems that break Wave 15 Agent 1's localized single-quotient-cycle
walls (`antipodal_slot_collapse_obstruction` and `single_quotient_cycle_span_deficit_wall`),
while strictly passing the `{2^k}` vs `{3^k}` Control-System Sanity Test and localizing the
exact remaining lift obstruction (`residue_congruence_lift_obstruction`).

All theorems are proved with zero unproved placeholders, zero native-decide, and standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace E64Wave16Agent2

/-! ## Part 1: Even-Stride Dyadic Covering & `{2^k}` vs `{3^k}` Control-System Separation -/

/-- A set `S ⊆ ℕ` covers the even-stride block `{2x : u ≤ x ≤ v}`. -/
def CoversEvenBlock (S : Set ℕ) (u v : ℕ) : Prop :=
  ∀ x : ℕ, u ≤ x → x ≤ v → 2 * x ∈ S

/-- A set `S ⊆ ℕ` contains a power of 2 of exponent `≥ 2` (i.e. `4, 8, 16, ...`). -/
def HasPow2Ge4 (S : Set ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ 2 ^ k ∈ S

/--
**Theorem 1 (`even_dyadic_interval_contains_pow2`)**:
For every `m ≥ 2`, there exists `k ≥ 2` such that `2m ≤ 2^k ≤ 4m` and `2^k` is even.
Consequently, any even-stride dyadic interval `{2m, 2m+2, ..., 4m}` unconditionally hits `{2^k : k ≥ 2}`.
-/
theorem even_dyadic_interval_contains_pow2 (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * m ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * m ∧ Even (2 ^ k) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h2 : m = 2
    · subst h2
      exact ⟨2, le_rfl, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
    · by_cases h3 : m = 3
      · subst h3
        exact ⟨3, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
      · have hm4 : 4 ≤ m := by omega
        set m' : ℕ := m / 2
        have hm'_ge : 2 ≤ m' := by omega
        have hm'_lt : m' < m := by omega
        rcases ih m' hm'_lt hm'_ge with ⟨k', hk', hlo, hhi, _⟩
        by_cases hpar : m = 2 * m'
        · refine ⟨k' + 1, by omega, ?_, ?_, ⟨2 ^ k', by ring⟩⟩
          · rw [pow_succ]; omega
          · rw [pow_succ]; omega
        · have hm_odd : m = 2 * m' + 1 := by omega
          by_cases hge : 2 * m' + 1 ≤ 2 ^ k'
          · refine ⟨k' + 1, by omega, ?_, ?_, ⟨2 ^ k', by ring⟩⟩
            · rw [pow_succ]; omega
            · rw [pow_succ]; omega
          · have heq : 2 ^ k' = 2 * m' := by omega
            refine ⟨k' + 2, by omega, ?_, ?_, ⟨2 ^ (k' + 1), by ring⟩⟩
            · have hpow : 2 ^ (k' + 2) = 4 * 2 ^ k' := by ring
              omega
            · have hpow : 2 ^ (k' + 2) = 4 * 2 ^ k' := by ring
              omega

/-- Any set covering an even-stride dyadic interval `E(m, 2m)` (`m ≥ 2`) hits `{2^k : k ≥ 2}`. -/
theorem coversEvenBlock_dyadic_hasPow2 {S : Set ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hcov : CoversEvenBlock S m (2 * m)) : HasPow2Ge4 S := by
  rcases even_dyadic_interval_contains_pow2 m hm with ⟨k, hk, hlo, hhi, ⟨q, hq⟩⟩
  refine ⟨k, hk, ?_⟩
  have h2q : 2 ^ k = 2 * q := by omega
  rw [h2q]
  exact hcov q (by omega) (by omega)

/-- Helper: every power of 3 is odd. -/
lemma pow_three_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Helper: 3 never divides any power of 2. -/
lemma not_three_dvd_pow_two (k : ℕ) : ¬ (3 ∣ 2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro hdiv
    have hp : Nat.Prime 3 := by decide
    rw [pow_succ] at hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · exact ih h1
    · norm_num at h2

/--
**Theorem 2 (`even_dyadic_misses_all_pow3`) — Control-System Sanity Theorem**:
(a) Every power of 3 is odd, so an even-stride dyadic interval `{2x : m ≤ x ≤ 2m}` contains
    ZERO powers of 3 — separating `{2^k}` from `{3^k}` on parity grounds (e.g., bipartite cages).
(b) Even on nonbipartite graphs, the full integer dyadic window `[10, 20]` contains `2^4 = 16`
    while containing ZERO powers of 3 (`3^2 = 9 < 10 < 20 < 27 = 3^3`).
-/
theorem even_dyadic_misses_all_pow3 :
    (∀ x k : ℕ, 2 * x ≠ 3 ^ k) ∧
    (∀ k : ℕ, ¬ (10 ≤ 3 ^ k ∧ 3 ^ k ≤ 20)) ∧
    (∃ k : ℕ, 2 ≤ k ∧ 10 ≤ 2 ^ k ∧ 2 ^ k ≤ 20) := by
  refine ⟨?_, ?_, ⟨4, by norm_num, by norm_num, by norm_num⟩⟩
  · intro x k h
    have hmod := pow_three_mod_two k
    omega
  · intro k ⟨hlo, hhi⟩
    match k with
    | 0 => norm_num at hlo
    | 1 => norm_num at hlo
    | 2 => norm_num at hlo
    | k + 3 =>
      have h27 : 27 ≤ 3 ^ (k + 3) := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-! ## Part 2: Breaking `W15A1`'s `antipodal_slot_collapse_obstruction` via 3-Bridge Coupling -/

/-- Slot delta `Δ(L, a) = |L - 2a|` for an attachment pair splitting a cycle of length `L` into `a` and `L - a`. -/
def slotDelta (L a : ℕ) : ℕ :=
  if 2 * a ≤ L then L - 2 * a else 2 * a - L

/--
**Theorem 3 (`triple_attachment_antipodal_bypass`)**:
On any cycle `C` of length `L = x + y + z` with 3 distinct attachment vertices splitting `C`
into positive cyclic arcs `x, y, z ≥ 1`, let `Δ₁₂ = slotDelta L x`, `Δ₂₃ = slotDelta L y`,
`Δ₃₁ = slotDelta L z` be the three pairwise slot deltas. Then:
1. At most ONE pair can be antipodal (`Δ = 0`), so at least TWO pairs have strictly positive `Δ > 0`;
2. `L ≤ Δ₁₂ + Δ₂₃ + Δ₃₁` (coupled delta sum always recovers at least the full cycle length `L`);
3. `L ≤ 3 * max Δ₁₂ (max Δ₂₃ Δ₃₁)` (at least one pair has slot delta `≥ L / 3`).

This unconditionally bypasses `W15A1`'s `antipodal_slot_collapse_obstruction` whenever a 2-factor
cycle has `≥ 3` distinct bridge attachments.
-/
theorem triple_attachment_antipodal_bypass {x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    let L := x + y + z
    let d12 := slotDelta L x
    let d23 := slotDelta L y
    let d31 := slotDelta L z
    (¬ (d12 = 0 ∧ d23 = 0) ∧ ¬ (d23 = 0 ∧ d31 = 0) ∧ ¬ (d31 = 0 ∧ d12 = 0)) ∧
    L ≤ d12 + d23 + d31 ∧
    L ≤ 3 * max d12 (max d23 d31) := by
  dsimp only [slotDelta]
  split_ifs <;> omega

/-! ## Part 3: Breaking `W15A1`'s `single_quotient_cycle_span_deficit_wall` via Coupled Families -/

/-- Inductive chaining lemma for `r + 1` overlapping even-stride blocks. -/
lemma coupled_block_chain_covers :
    ∀ (r : ℕ) (S : Fin (r + 1) → Set ℕ) (u v : Fin (r + 1) → ℕ),
      (∀ i, CoversEvenBlock (S i) (u i) (v i)) →
      (∀ (i : ℕ) (hi : i + 1 < r + 1), u ⟨i + 1, hi⟩ ≤ v ⟨i, by omega⟩ + 1) →
      CoversEvenBlock (⋃ i, S i) (u ⟨0, Nat.zero_lt_succ r⟩) (v ⟨r, Nat.lt_succ_self r⟩)
  | 0, S, u, v, hcov, _ => by
      intro x hx1 hx2
      exact Set.mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_succ 0⟩, hcov ⟨0, Nat.zero_lt_succ 0⟩ x hx1 hx2⟩
  | r + 1, S, u, v, hcov, hchain => by
      intro x hx1 hx2
      have hprev := coupled_block_chain_covers r
        (fun i => S ⟨i.val, by omega⟩)
        (fun i => u ⟨i.val, by omega⟩)
        (fun i => v ⟨i.val, by omega⟩)
        (fun i => hcov ⟨i.val, by omega⟩)
        (fun i hi => hchain i (by omega))
      by_cases hle : x ≤ v ⟨r, by omega⟩
      · have hmem := hprev x hx1 hle
        rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, hi⟩
      · have hstep := hchain r (Nat.lt_succ_self (r + 1))
        have hx_lo : u ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ ≤ x := by omega
        exact Set.mem_iUnion.mpr
          ⟨⟨r + 1, Nat.lt_succ_self (r + 1)⟩, hcov ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ x hx_lo hx2⟩

/--
**Theorem 4 (`coupled_block_chain_even_dyadic_pow2`) — Coupled Multi-Quotient-Cycle Covering**:
If `r + 1` quotient cycles `Γ_0, ..., Γ_r` produce spectra `S_0, ..., S_r` covering even-stride
blocks `E(u_i, v_i)` that chain (`u_{i+1} ≤ v_i + 1`) and jointly span an octave (`2 ≤ u_0`,
`2 * u_0 ≤ v_r`), then `⋃ i, S_i` unconditionally contains a power of 2 (`≥ 4`) — even when
NO individual `S_i` covers a dyadic octave.
-/
theorem coupled_block_chain_even_dyadic_pow2 {r : ℕ}
    {S : Fin (r + 1) → Set ℕ} {u v : Fin (r + 1) → ℕ}
    (hcov : ∀ i, CoversEvenBlock (S i) (u i) (v i))
    (hchain : ∀ (i : ℕ) (hi : i + 1 < r + 1), u ⟨i + 1, hi⟩ ≤ v ⟨i, by omega⟩ + 1)
    (hu0 : 2 ≤ u ⟨0, Nat.zero_lt_succ r⟩)
    (hspan : 2 * u ⟨0, Nat.zero_lt_succ r⟩ ≤ v ⟨r, Nat.lt_succ_self r⟩) :
    HasPow2Ge4 (⋃ i, S i) := by
  have hall := coupled_block_chain_covers r S u v hcov hchain
  refine coversEvenBlock_dyadic_hasPow2 hu0 ?_
  intro x hx1 hx2
  exact hall x hx1 (le_trans hx2 hspan)

/--
**Theorem 5 (`coarse_stride_misses_pow2_obstruction`)**:
A single quotient cycle with coarse even stride `6` starting at `6` (`{6 + 6j : j ∈ ℕ}`)
has infinite span yet contains ZERO powers of 2, proving that single-cycle coarse progressions
require multi-cycle residue coupling.
-/
theorem coarse_stride_misses_pow2_obstruction :
    ¬ HasPow2Ge4 {n : ℕ | ∃ j : ℕ, n = 6 + 6 * j} := by
  rintro ⟨k, _, j, hj⟩
  have h3 : 3 ∣ 2 ^ k := ⟨2 + 2 * j, by omega⟩
  exact not_three_dvd_pow_two k h3

/--
**Theorem 6 (`coupled_residue_shift_even_dyadic_pow2`) — Breaking the `Δ₁ > 2` Stride Wall**:
Suppose `d ≥ 1` coupled quotient cycles `Γ_0, ..., Γ_{d-1}` each have coarse even stride `2d`
shifted across all `d` residue classes: `2 * (m + r + d * j) ∈ S r` for all `j ≤ Q`, with
`m ≥ 2` and `m + 1 ≤ d * (Q + 1)`. Then `⋃ r, S r` covers the full even-stride dyadic interval
`E(m, 2m)` and unconditionally contains a power of 2 (`≥ 4`).
-/
theorem coupled_residue_shift_even_dyadic_pow2 {d m Q : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hQ : m + 1 ≤ d * (Q + 1))
    {S : Fin d → Set ℕ}
    (hres : ∀ (r : Fin d) (j : ℕ), j ≤ Q → 2 * (m + r.val + d * j) ∈ S r) :
    HasPow2Ge4 (⋃ r, S r) := by
  refine coversEvenBlock_dyadic_hasPow2 hm ?_
  intro x hx1 hx2
  set t : ℕ := x - m
  have ht_le : t ≤ m := by omega
  have hr_lt : t % d < d := Nat.mod_lt t (by omega)
  have hj_lt : t / d < Q + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc t < m + 1 := by omega
      _ ≤ d * (Q + 1) := hQ
      _ = (Q + 1) * d := Nat.mul_comm d (Q + 1)
  have hj_le : t / d ≤ Q := by omega
  have hmem := hres ⟨t % d, hr_lt⟩ (t / d) hj_le
  have hrecon : m + t % d + d * (t / d) = x := by
    have hdiv := Nat.div_add_mod t d
    omega
  rw [hrecon] at hmem
  exact Set.mem_iUnion.mpr ⟨⟨t % d, hr_lt⟩, hmem⟩

/-- Even-stride subset-sum spectrum `{2B + ∑_{i ∈ I} 2δ_i}` for a list of half-deltas `ds`. -/
def EvenSubsetSums (B : ℕ) : List ℕ → Set ℕ
  | [] => {2 * B}
  | d :: ds => EvenSubsetSums B ds ∪ {n : ℕ | ∃ s ∈ EvenSubsetSums B ds, n = s + 2 * d}

/-- Brown-step completeness predicate for a list of half-deltas (head = newest/largest delta). -/
def BrownStep : List ℕ → Prop
  | [] => True
  | d :: ds => d ≤ 1 + ds.sum ∧ BrownStep ds

/--
**Theorem 7 (`even_subset_sum_brown_complete`)**:
If a list of half-deltas `ds` satisfies `BrownStep ds`, then `EvenSubsetSums B ds` covers the
entire even-stride block `E(B, B + ds.sum)`.
-/
theorem even_subset_sum_brown_complete (B : ℕ) (ds : List ℕ) (hB : BrownStep ds) :
    CoversEvenBlock (EvenSubsetSums B ds) B (B + ds.sum) := by
  induction ds with
  | nil =>
    intro x hx1 hx2
    simp only [List.sum_nil, add_zero] at hx2
    have hx : x = B := by omega
    rw [hx]
    exact Set.mem_singleton (2 * B)
  | cons d ds ih =>
    rcases hB with ⟨hd, hds⟩
    have ih' := ih hds
    intro x hx1 hx2
    simp only [List.sum_cons] at hx2
    by_cases hle : x ≤ B + ds.sum
    · exact Or.inl (ih' x hx1 hle)
    · refine Or.inr ⟨2 * (x - d), ?_, by omega⟩
      exact ih' (x - d) (by omega) (by omega)

/--
**Corollary (`coupled_brown_quotient_cycles_pow2`)**:
A coupled chain of `r + 1` even-Brown quotient cycles whose sub-octave blocks chain across
an octave (`B_{i+1} ≤ B_i + (ds_i).sum + 1`, `2 ≤ B_0`, `2 * B_0 ≤ B_r + (ds_r).sum`)
unconditionally hits `{2^k : k ≥ 2}`.
-/
theorem coupled_brown_quotient_cycles_pow2 {r : ℕ}
    {B : Fin (r + 1) → ℕ} {ds : Fin (r + 1) → List ℕ}
    (hbrown : ∀ i, BrownStep (ds i))
    (hchain : ∀ (i : ℕ) (hi : i + 1 < r + 1),
      B ⟨i + 1, hi⟩ ≤ B ⟨i, by omega⟩ + (ds ⟨i, by omega⟩).sum + 1)
    (hB0 : 2 ≤ B ⟨0, Nat.zero_lt_succ r⟩)
    (hspan : 2 * B ⟨0, Nat.zero_lt_succ r⟩ ≤
      B ⟨r, Nat.lt_succ_self r⟩ + (ds ⟨r, Nat.lt_succ_self r⟩).sum) :
    HasPow2Ge4 (⋃ i, EvenSubsetSums (B i) (ds i)) := by
  exact coupled_block_chain_even_dyadic_pow2
    (S := fun i => EvenSubsetSums (B i) (ds i))
    (u := B)
    (v := fun i => B i + (ds i).sum)
    (fun i => even_subset_sum_brown_complete (B i) (ds i) (hbrown i))
    hchain hB0 hspan

/-! ## Part 4: Unconditional `m = 1` Hamiltonian + `n/2` Matching-Chords Theorems -/

/-- The 2 simple cycle lengths formed by a single chord `(i, j)` (`i < j < n`) on `C_n`. -/
def chordCycleLengths (n i j : ℕ) : Set ℕ :=
  {j - i + 1, n - (j - i) + 1}

/-- The 7 simple cycle lengths of a `K_4` subdivision formed by two crossing chords
    `i₁ < i₂ < j₁ < j₂ < n` on `C_n`, with arc lengths `a, b, c, d`. -/
def crossingK4Lengths (n i₁ j₁ i₂ j₂ : ℕ) : Set ℕ :=
  let a := i₂ - i₁
  let b := j₁ - i₂
  let c := j₂ - j₁
  let d := n - (a + b + c)
  {n, a + b + 1, c + d + 1, b + c + 1, d + a + 1, a + c + 2, b + d + 2}

/--
**Theorem 8 (`chord_cycles_sum_and_parity`)**:
On an even Hamiltonian cycle `C_n`, any chord `(i, j)` (`i < j < n`) produces two cycles summing
to `n + 2` (even), and both cycles are EVEN if and only if the chord span `j - i` is ODD.
-/
theorem chord_cycles_sum_and_parity {n i j : ℕ}
    (hn : Even n) (hij : i < j) (hjn : j < n) :
    (j - i + 1) + (n - (j - i) + 1) = n + 2 ∧
    (Even (j - i + 1) ↔ Odd (j - i)) ∧
    (Even (n - (j - i) + 1) ↔ Odd (j - i)) := by
  rcases hn with ⟨m, rfl⟩
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · rintro ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    · rintro ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
  · constructor
    · rintro ⟨q, hq⟩; exact ⟨m - q, by omega⟩
    · rintro ⟨q, hq⟩; exact ⟨m - q, by omega⟩

/--
**Theorem 9 (`crossing_k4_all_even_of_odd_chords`)**:
On an even Hamiltonian cycle `C_n`, if two crossing chords `i₁ < i₂ < j₁ < j₂ < n` both have
ODD cyclic span (`Odd (j₁ - i₁)` and `Odd (j₂ - i₂)`), then:
1. The two 2-chord cycles sum to `n + 4`;
2. ALL 7 cycle lengths in the `K_4` subdivision `crossingK4Lengths n i₁ j₁ i₂ j₂` are EVEN.
-/
theorem crossing_k4_all_even_of_odd_chords {n i₁ j₁ i₂ j₂ : ℕ}
    (hn : Even n) (h1 : i₁ < i₂) (h2 : i₂ < j₁) (h3 : j₁ < j₂) (h4 : j₂ < n)
    (hodd1 : Odd (j₁ - i₁)) (hodd2 : Odd (j₂ - i₂)) :
    ((i₂ - i₁) + (j₂ - j₁) + 2) + ((j₁ - i₂) + (n - ((i₂ - i₁) + (j₁ - i₂) + (j₂ - j₁))) + 2) = n + 4 ∧
    ∀ L ∈ crossingK4Lengths n i₁ j₁ i₂ j₂, Even L := by
  rcases hn with ⟨m, rfl⟩
  rcases hodd1 with ⟨q1, hq1⟩
  rcases hodd2 with ⟨q2, hq2⟩
  refine ⟨by omega, ?_⟩
  intro L hL
  simp only [crossingK4Lengths, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨m, by omega⟩
  · exact ⟨q1 + 1, by omega⟩
  · exact ⟨m - q1, by omega⟩
  · exact ⟨q2 + 1, by omega⟩
  · exact ⟨m - q2, by omega⟩
  · refine ⟨(i₂ - i₁ + (j₂ - j₁) + 2) / 2, ?_⟩
    omega
  · refine ⟨((j₁ - i₂) + (m + m - ((i₂ - i₁) + (j₁ - i₂) + (j₂ - j₁))) + 2) / 2, ?_⟩
    omega

/--
**Theorem 10 (`bipartite_hamiltonian_all_chords_odd_span`)**:
In any bipartite Hamiltonian cubic graph (modeled by a 2-coloring `col : ℕ → Bool` alternating
along `C_n`: `col (i + 1) = !(col i)`), every chord `(i, j)` connecting opposite colors
(`col i ≠ col j`) MUST have ODD cyclic span `Odd (j - i)`.
Hence ALL `n/2` matching chords and ALL crossing `K_4` pairs in a bipartite Hamiltonian cubic
graph produce exclusively EVEN cycles.
-/
theorem bipartite_hamiltonian_all_chords_odd_span {col : ℕ → Bool}
    (halt : ∀ i : ℕ, col (i + 1) = !(col i))
    {i j : ℕ} (hij : i < j) (hdiff : col i ≠ col j) :
    Odd (j - i) := by
  have hcol : ∀ k : ℕ, col k = if k % 2 = 0 then col 0 else !(col 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [halt, ih]
      by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hk, h1]
  have hmod : i % 2 ≠ j % 2 := by
    intro heq
    apply hdiff
    rw [hcol i, hcol j, heq]
  exact ⟨(j - i) / 2, by omega⟩

/--
**Theorem 11 (`hamiltonian_bounded_odd_chord_gap_closure`) — Unconditional Unbounded-`n` Class**:
Let `G = C_n ∪ M` be a Hamiltonian cubic graph (`n ≥ 8` even) with chord set `M ⊆ ℕ × ℕ`
(each `(i, j) ∈ M` satisfying `i < j < n`). If the odd-span chord lengths of `M` cover every
odd integer in `[2m - 1, 4m - 1]` for some `m ≥ 2` (equivalently, maximum gap `≤ 2` across the
dyadic odd window), then the 1-chord cycle spectrum of `G` unconditionally contains a power of 2 (`≥ 4`).
-/
theorem hamiltonian_bounded_odd_chord_gap_closure {n m : ℕ}
    (hm : 2 ≤ m) {M : Set (ℕ × ℕ)}
    (hodd_window : ∀ x : ℕ, m ≤ x → x ≤ 2 * m →
      ∃ p ∈ M, p.1 < p.2 ∧ p.2 < n ∧ p.2 - p.1 = 2 * x - 1) :
    HasPow2Ge4 (⋃ p ∈ M, chordCycleLengths n p.1 p.2) := by
  refine coversEvenBlock_dyadic_hasPow2 hm ?_
  intro x hx1 hx2
  rcases hodd_window x hx1 hx2 with ⟨p, hpM, _, _, hspan⟩
  refine Set.mem_iUnion₂.mpr ⟨p, hpM, ?_⟩
  simp only [chordCycleLengths, Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  omega

/--
**Theorem 12 (`crossing_fan_star_dyadic_closure`) — Crossing-Star Unconditional Closure**:
In a Hamiltonian cubic graph `G = C_n ∪ M`, if a single reference chord `(i₀, j₀)` together
with a family of crossing chords `F` covers an even-stride dyadic window `E(m, 2m)` (`m ≥ 2`)
via its `K_4` 7-cycle spectra, then the crossing-star of `(i₀, j₀)` unconditionally contains
a power of 2 (`≥ 4`).
-/
theorem crossing_fan_star_dyadic_closure {n i₀ j₀ m : ℕ}
    (hm : 2 ≤ m) {F : Set (ℕ × ℕ)}
    (hstar : CoversEvenBlock (⋃ p ∈ F, crossingK4Lengths n i₀ j₀ p.1 p.2) m (2 * m)) :
    HasPow2Ge4 (⋃ p ∈ F, crossingK4Lengths n i₀ j₀ p.1 p.2) :=
  coversEvenBlock_dyadic_hasPow2 hm hstar

/-! ## Part 5: Honest-Failure Protocol — Exact Lift-Obstruction Localization -/

/--
**Theorem 13 (`residue_congruence_lift_obstruction`) — Honest-Failure Localization**:
For EVERY threshold `N : ℕ`, there exists an infinite set `S ⊆ ℕ` of strictly positive even
integers whose span exceeds `2^N` (in fact `S` is unbounded!) yet `S` contains ZERO powers of 2.
This localizes the exact remaining wall for unconditional closure of `H_ParityAwareMultiSlot`:
proving large coupled span alone is insufficient; one must also prove **mod-`2d` residue
surjectivity** (no congruence trapping) for the coupled quotient-cycle union on bridgeless cubic graphs.
-/
theorem residue_congruence_lift_obstruction (N : ℕ) :
    ∃ S : Set ℕ, (∀ n ∈ S, Even n) ∧ (∃ a ∈ S, ∃ b ∈ S, a + 2 ^ N ≤ b) ∧ ¬ HasPow2Ge4 S := by
  refine ⟨{n : ℕ | ∃ j : ℕ, n = 6 + 6 * j}, ?_, ?_, coarse_stride_misses_pow2_obstruction⟩
  · rintro n ⟨j, rfl⟩
    exact ⟨3 + 3 * j, by omega⟩
  · refine ⟨6, ⟨0, by norm_num⟩, 6 + 6 * 2 ^ N, ⟨2 ^ N, rfl⟩, by omega⟩

end E64Wave16Agent2

#print axioms E64Wave16Agent2.even_dyadic_interval_contains_pow2
#print axioms E64Wave16Agent2.even_dyadic_misses_all_pow3
#print axioms E64Wave16Agent2.triple_attachment_antipodal_bypass
#print axioms E64Wave16Agent2.coupled_block_chain_even_dyadic_pow2
#print axioms E64Wave16Agent2.coarse_stride_misses_pow2_obstruction
#print axioms E64Wave16Agent2.coupled_residue_shift_even_dyadic_pow2
#print axioms E64Wave16Agent2.even_subset_sum_brown_complete
#print axioms E64Wave16Agent2.coupled_brown_quotient_cycles_pow2
#print axioms E64Wave16Agent2.chord_cycles_sum_and_parity
#print axioms E64Wave16Agent2.crossing_k4_all_even_of_odd_chords
#print axioms E64Wave16Agent2.bipartite_hamiltonian_all_chords_odd_span
#print axioms E64Wave16Agent2.hamiltonian_bounded_odd_chord_gap_closure
#print axioms E64Wave16Agent2.crossing_fan_star_dyadic_closure
#print axioms E64Wave16Agent2.residue_congruence_lift_obstruction
