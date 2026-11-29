import Mathlib

/-!
# Erdős Problem #64 — Wave 16 Agent 6: Cross-Rail Bridge Alternating-Rerouting Theorem

Breaks Wave 14 Agent 5's sharp `1/3` pure-rail detour barrier (`dual_rail_interleaved_slope_one_third_sharp`)
on Branch 1 Gap B2 (`H_2CutSync`) by formalizing alternating rail switches across `m` vertex-disjoint
cross-rail bridges `B_0, ..., B_{m-1}` linking two internally vertex-disjoint `u`-`v` rails `P_1, P_2`.

Also formalizes:
1. Exact two-block gluing `H_2CutSync` closure under cross-rail switch budget (both slope `1` and bipartite slope `1/2`).
2. Why slope `1/3` fails (`3Z` obstruction avoiding all `2^k`).
3. Control-system sanity separation (`{2^k}` vs `{3^k}`) on both full octaves `[L, 2L]` and even octaves `[2a, 4a]`.
4. Exact Moore-bound dyadic-gap obstruction for the R3 Ihara–Bass / Hashimoto window `2 log_2(2n-2) < 2^k < 2g`
   at every dyadic girth `g = 2^k` (`k >= 3`).
-/

namespace E64Wave16Agent6

/-- A 2-rail cross-bridge ladder with `m` ordered, internally vertex-disjoint cross-rail bridges
    linking upper rail `P_1` (segment lengths `p`) and lower rail `P_2` (segment lengths `q`). -/
structure CrossRailLadder (m : ℕ) where
  p : Fin (m + 1) → ℕ
  q : Fin (m + 1) → ℕ
  b : Fin m → ℕ
  hp : ∀ j, 1 ≤ p j
  hq : ∀ j, 1 ≤ q j
  hb : ∀ i, 1 ≤ b i

/-- Exact simple `u`-`v` path length induced by a rail-state schedule `s : Fin (m + 1) → Bool`
    (`false` = upper rail `P_1`, `true` = lower rail `P_2`), crossing bridge `B_i` whenever
    `s i.castSucc ≠ s i.succ`. -/
def ladderPathLen {m : ℕ} (L : CrossRailLadder m) (s : Fin (m + 1) → Bool) : ℕ :=
  (∑ j : Fin (m + 1), if s j then L.q j else L.p j) +
  (∑ i : Fin m, if s i.castSucc ≠ s i.succ then L.b i else 0)

/-- Number of rail switches executed by schedule `s`. -/
def switchCount {m : ℕ} (s : Fin (m + 1) → Bool) : ℕ :=
  ∑ i : Fin m, if s i.castSucc ≠ s i.succ then 1 else 0

/-- Complementary rail schedule obtained by swapping `P_1` and `P_2` at every segment. -/
def flipSchedule {m : ℕ} (s : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun j => !(s j)

/-- Explicit alternating schedule that switches rails at the first `r` bridges and stays fixed afterwards. -/
def altSchedule (m r : ℕ) : Fin (m + 1) → Bool :=
  fun j => decide ((min j.val r) % 2 = 1)

/-- The finite set of all simple `u`-`v` path lengths realizable on `L`. -/
noncomputable def ladderSpectrum {m : ℕ} (L : CrossRailLadder m) : Finset ℕ :=
  Finset.univ.image (ladderPathLen L)

lemma ladderPathLen_mem_spectrum {m : ℕ} (L : CrossRailLadder m) (s : Fin (m + 1) → Bool) :
    ladderPathLen L s ∈ ladderSpectrum L :=
  Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩

/-- **Theorem 1 (Complementary-Schedule Conservation Law)**:
    Flipping rail assignments preserves every cross-rail switch and satisfies the exact algebraic
    conservation law `len(s) + len(flip s) = sum p + sum q + 2 * sum_{switches} b_i`. -/
theorem complement_schedule_duality {m : ℕ} (L : CrossRailLadder m) (s : Fin (m + 1) → Bool) :
    ladderPathLen L s + ladderPathLen L (flipSchedule s) =
      (∑ j : Fin (m + 1), L.p j) + (∑ j : Fin (m + 1), L.q j) +
      2 * (∑ i : Fin m, if s i.castSucc ≠ s i.succ then L.b i else 0) := by
  unfold ladderPathLen flipSchedule
  have hrails :
      (∑ j : Fin (m + 1), if s j then L.q j else L.p j) +
      (∑ j : Fin (m + 1), if !(s j) then L.q j else L.p j) =
      (∑ j : Fin (m + 1), L.p j) + (∑ j : Fin (m + 1), L.q j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases s j <;> simp [Nat.add_comm]
  have hbridges :
      (∑ i : Fin m, if !(s i.castSucc) ≠ !(s i.succ) then L.b i else 0) =
      (∑ i : Fin m, if s i.castSucc ≠ s i.succ then L.b i else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases s i.castSucc <;> cases s i.succ <;> simp
  omega

lemma altSchedule_switch_iff (m r : ℕ) (i : Fin m) :
    altSchedule m r i.castSucc ≠ altSchedule m r i.succ ↔ i.val < r := by
  unfold altSchedule
  simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]
  by_cases h : i.val < r
  · have h1 : min i.val r = i.val := Nat.min_eq_left (Nat.le_of_lt h)
    have h2 : min (i.val + 1) r = i.val + 1 := Nat.min_eq_left h
    rw [h1, h2]
    constructor
    · intro _; exact h
    · intro _ heq; omega
  · have h1 : min i.val r = r := Nat.min_eq_right (Nat.le_of_not_lt h)
    have h2 : min (i.val + 1) r = r := Nat.min_eq_right (by omega)
    rw [h1, h2]
    simp [h]

lemma sum_indicator_lt (m r : ℕ) (hr : r ≤ m) :
    (∑ i : Fin m, if i.val < r then (1 : ℕ) else 0) = r := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hrm : r = n + 1
    · subst hrm
      have hsub : (∑ i : Fin n, if i.val < n + 1 then (1 : ℕ) else 0) =
          (∑ i : Fin n, if i.val < n then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := i.isLt
        simp [hi, Nat.lt_succ_of_lt hi]
      rw [hsub, ih n (le_refl n)]
      simp
    · have hrn : r ≤ n := by omega
      have hlast : ¬ (n < r) := by omega
      rw [ih r hrn]
      simp [hlast]

/-- **Theorem 2 (Exact Alternating Switch Realizability)**:
    For every `r ≤ m`, `altSchedule m r` executes exactly `r` cross-rail switches. -/
theorem alternating_schedule_switch_count (m r : ℕ) (hr : r ≤ m) :
    switchCount (altSchedule m r) = r := by
  unfold switchCount
  have hcongr : (∑ i : Fin m, if altSchedule m r i.castSucc ≠ altSchedule m r i.succ then 1 else 0) =
      (∑ i : Fin m, if i.val < r then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < r
    · have hsw : altSchedule m r i.castSucc ≠ altSchedule m r i.succ :=
        (altSchedule_switch_iff m r i).mpr h
      simp [h, hsw]
    · have hsw : ¬ (altSchedule m r i.castSucc ≠ altSchedule m r i.succ) := by
        rw [altSchedule_switch_iff]; exact h
      simp [h, hsw]
  rw [hcongr]
  exact sum_indicator_lt m r hr

/-- **Theorem 3 (Symmetric Unit-Bridge Exact Spectrum)**:
    When `P_1, P_2` have equal segment lengths (`p = q`, total rail length `R = sum p`) and unit
    cross-rail bridges (`b_i = 1`), the realizable path-length spectrum is the exact contiguous
    integer interval `[R, R + m]`. -/
theorem symmetric_unit_bridge_exact_spectrum {m : ℕ} (L : CrossRailLadder m)
    (hsym : ∀ j, L.q j = L.p j) (hunit : ∀ i, L.b i = 1) :
    let R := ∑ j : Fin (m + 1), L.p j
    (∀ r ≤ m, R + r ∈ ladderSpectrum L) ∧
    (∀ x ∈ ladderSpectrum L, R ≤ x ∧ x ≤ R + m) := by
  intro R
  constructor
  · intro r hr
    have hlen : ladderPathLen L (altSchedule m r) = R + r := by
      unfold ladderPathLen
      have h1 : (∑ j : Fin (m + 1), if altSchedule m r j then L.q j else L.p j) = R := by
        refine Finset.sum_congr rfl fun j _ => ?_
        cases altSchedule m r j <;> simp [hsym]
      have h2 : (∑ i : Fin m, if altSchedule m r (i.castSucc) ≠ altSchedule m r (i.succ) then L.b i else 0) =
          switchCount (altSchedule m r) := by
        unfold switchCount
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : altSchedule m r i.castSucc ≠ altSchedule m r i.succ <;> simp [h, hunit]
      rw [h1, h2, alternating_schedule_switch_count m r hr]
    rw [← hlen]
    exact ladderPathLen_mem_spectrum L (altSchedule m r)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    unfold ladderPathLen
    have h1 : (∑ j : Fin (m + 1), if s j then L.q j else L.p j) = R := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases s j <;> simp [hsym]
    have h2 : (∑ i : Fin m, if s i.castSucc ≠ s i.succ then L.b i else 0) ≤ m := by
      calc (∑ i : Fin m, if s i.castSucc ≠ s i.succ then L.b i else 0)
          ≤ ∑ _i : Fin m, (1 : ℕ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h : s i.castSucc ≠ s i.succ <;> simp [h, hunit]
        _ = m := by simp
    omega

/-- **Theorem 4 (Breaking W14A5's 1/3 Pure-Rail Barrier — Slope 1)**:
    A symmetric unit-bridge ladder with `m >= 1` cross-rail bridges achieves `|ladderSpectrum L| = m + 1`
    over span `m` (exact slope `1`), strictly surpassing both W14A5's sharp `1/3` pure-rail barrier
    (`3 * (card - 1) > m`) and the `1/2` `H_2CutSync` threshold (`2 * (card - 1) >= m`). -/
theorem symmetric_unit_bridge_breaks_one_third_slope_one {m : ℕ} (hm : 1 ≤ m)
    (L : CrossRailLadder m) (hsym : ∀ j, L.q j = L.p j) (hunit : ∀ i, L.b i = 1) :
    (ladderSpectrum L).card = m + 1 ∧
    3 * ((ladderSpectrum L).card - 1) > m ∧
    2 * ((ladderSpectrum L).card - 1) ≥ m := by
  set R := ∑ j : Fin (m + 1), L.p j
  have hspec := symmetric_unit_bridge_exact_spectrum L hsym hunit
  have hEq : ladderSpectrum L = Finset.Icc R (R + m) := by
    ext x
    simp only [Finset.mem_Icc]
    constructor
    · exact hspec.2 x
    · rintro ⟨hlo, hhi⟩
      have hsub : x - R ≤ m := by omega
      have hx : R + (x - R) = x := by omega
      rw [← hx]
      exact hspec.1 (x - R) hsub
  have hcard : (ladderSpectrum L).card = m + 1 := by
    rw [hEq, Nat.card_Icc]
    omega
  refine ⟨hcard, ?_, ?_⟩ <;> omega

/-- **Theorem 5 (Bipartite Cross-Rail Ladder — Exact Step-2 Spectrum)**:
    In a bipartite ladder where interior segments match (`p_j = q_j` for `1 <= j < m`),
    endpoints balance (`p_0 = q_0` or `altSchedule m (2*k)` starts and ends on `P_1`, since
    `altSchedule m (2*k) 0 = false` and `altSchedule m (2*k) (last) = false`), every even switch
    count `2*k <= m` realizes exact length `R + 2*k` in `ladderSpectrum L`, even when `q_0 != p_0`
    and `q_m != p_m`! -/
theorem bipartite_unit_bridge_exact_even_step_spectrum {m : ℕ} (L : CrossRailLadder m)
    (hint : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → L.q j = L.p j)
    (hunit : ∀ i, L.b i = 1) :
    let R := ∑ j : Fin (m + 1), L.p j
    ∀ k : ℕ, 2 * k ≤ m → R + 2 * k ∈ ladderSpectrum L := by
  intro R k hk
  have hlen : ladderPathLen L (altSchedule m (2 * k)) = R + 2 * k := by
    unfold ladderPathLen
    have h1 : (∑ j : Fin (m + 1), if altSchedule m (2 * k) j then L.q j else L.p j) = R := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : j.val = 0
      · have hs : altSchedule m (2 * k) j = false := by
          unfold altSchedule; simp [h0]
        simp [hs]
      · by_cases hm : j.val = m
        · have hs : altSchedule m (2 * k) j = false := by
            unfold altSchedule
            have hmin : min j.val (2 * k) = 2 * k := Nat.min_eq_right (by omega)
            rw [hmin]
            simp
          simp [hs]
        · have hlt : j.val < m := by omega
          have hpos : 0 < j.val := by omega
          cases altSchedule m (2 * k) j <;> simp [hint j hpos hlt]
    have h2 : (∑ i : Fin m,
        if altSchedule m (2 * k) i.castSucc ≠ altSchedule m (2 * k) i.succ then L.b i else 0) =
        switchCount (altSchedule m (2 * k)) := by
      unfold switchCount
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : altSchedule m (2 * k) i.castSucc ≠ altSchedule m (2 * k) i.succ <;>
        simp [h, hunit]
    rw [h1, h2, alternating_schedule_switch_count m (2 * k) hk]
  rw [← hlen]
  exact ladderPathLen_mem_spectrum L (altSchedule m (2 * k))

/-- **Theorem 6 (Bipartite Cross-Rail Breaks 1/3 and Reaches Exact Slope 1/2)**:
    With `m = 2*t` (`t >= 1`) unit cross-rail bridges, a bipartite ladder realizes at least `t + 1`
    distinct same-parity lengths `{R, R + 2, ..., R + 2*t}` across span `2*t`, achieving exact
    slope `1/2` (`2 * t = 2 * t`) and strictly breaking W14A5's `1/3` barrier (`3 * t > 2 * t`). -/
theorem bipartite_crossrail_breaks_one_third_reaches_half {t : ℕ} (ht : 1 ≤ t)
    (L : CrossRailLadder (2 * t))
    (hint : ∀ j : Fin (2 * t + 1), 0 < j.val → j.val < 2 * t → L.q j = L.p j)
    (hunit : ∀ i, L.b i = 1) :
    t + 1 ≤ (ladderSpectrum L).card ∧
    3 * ((ladderSpectrum L).card - 1) > 2 * t ∧
    2 * ((ladderSpectrum L).card - 1) ≥ 2 * t := by
  set R := ∑ j : Fin (2 * t + 1), L.p j
  let S : Finset ℕ := (Finset.range (t + 1)).image (fun k => R + 2 * k)
  have hsub : S ⊆ ladderSpectrum L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hk' : 2 * k ≤ 2 * t := by
      have := Finset.mem_range.mp hk
      omega
    exact bipartite_unit_bridge_exact_even_step_spectrum L hint hunit k hk'
  have hinj : Function.Injective (fun k : ℕ => R + 2 * k) := by
    intro a b hab; omega
  have hcardS : S.card = t + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard : t + 1 ≤ (ladderSpectrum L).card := by
    rw [← hcardS]
    exact Finset.card_le_card hsub
  refine ⟨hcard, ?_, ?_⟩ <;> omega

lemma prefix_bridge_sum_step {m : ℕ} (b : Fin m → ℕ) (r : ℕ) (hr : r < m) :
    (∑ i : Fin m, if i.val < r + 1 then b i else 0) =
    (∑ i : Fin m, if i.val < r then b i else 0) + b ⟨r, hr⟩ := by
  have hpt : ∀ i : Fin m,
      (if i.val < r + 1 then b i else 0) =
      (if i.val < r then b i else 0) + (if i = ⟨r, hr⟩ then b i else 0) := by
    intro i
    by_cases h1 : i.val < r <;> by_cases h2 : i = ⟨r, hr⟩
    · subst h2; simp at h1
    · have h3 : i.val < r + 1 := by omega
      simp [h1, h2, h3]
    · subst h2; simp
    · have hne : i.val ≠ r := fun heq => h2 (Fin.ext heq)
      have h3 : ¬ (i.val < r + 1) := by omega
      simp [h1, h2, h3]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ => hpt i
  rw [hsum, Finset.sum_add_distrib]
  simp

lemma prefix_bridge_sum_strictMono {m : ℕ} (b : Fin m → ℕ) (hb : ∀ i, 1 ≤ b i)
    {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h2m : r₂ ≤ m) :
    (∑ i : Fin m, if i.val < r₁ then b i else 0) <
    (∑ i : Fin m, if i.val < r₂ then b i else 0) := by
  induction r₂ with
  | zero => omega
  | succ k ih =>
    have hkm : k < m := by omega
    rw [prefix_bridge_sum_step b k hkm]
    have hbk : 1 ≤ b ⟨k, hkm⟩ := hb ⟨k, hkm⟩
    by_cases heq : r₁ = k
    · subst heq; omega
    · have hlt : r₁ < k := by omega
      have hprev := ih hlt (by omega)
      omega

/-- **Theorem 7 (General Positive-Bridge Multi-Slot Cardinality Lower Bound)**:
    For ANY symmetric-rail cross-bridge ladder with arbitrary positive bridge lengths `b_i >= 1`,
    the alternating prefix-switch schedules `altSchedule m r` (`0 <= r <= m`) produce `m + 1`
    strictly increasing simple `u`-`v` path lengths, so `|ladderSpectrum L| >= m + 1`. -/
theorem general_positive_bridge_multi_slot_card {m : ℕ} (L : CrossRailLadder m)
    (hsym : ∀ j, L.q j = L.p j) :
    m + 1 ≤ (ladderSpectrum L).card := by
  let f : Fin (m + 1) → ℕ := fun r => ladderPathLen L (altSchedule m r.val)
  have hf_eq : ∀ r : Fin (m + 1),
      f r = (∑ j : Fin (m + 1), L.p j) + (∑ i : Fin m, if i.val < r.val then L.b i else 0) := by
    intro r
    unfold f ladderPathLen
    have h1 : (∑ j : Fin (m + 1), if altSchedule m r.val j then L.q j else L.p j) =
        ∑ j : Fin (m + 1), L.p j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases altSchedule m r.val j <;> simp [hsym]
    have h2 : (∑ i : Fin m,
        if altSchedule m r.val i.castSucc ≠ altSchedule m r.val i.succ then L.b i else 0) =
        ∑ i : Fin m, if i.val < r.val then L.b i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val < r.val
      · have hsw := (altSchedule_switch_iff m r.val i).mpr h
        simp [h, hsw]
      · have hsw : ¬ (altSchedule m r.val i.castSucc ≠ altSchedule m r.val i.succ) := by
          rw [altSchedule_switch_iff]; exact h
        simp [h, hsw]
    rw [h1, h2]
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hlt_or : a.val < b.val ∨ b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hlt' := prefix_bridge_sum_strictMono L.b L.hb hlt (Nat.le_of_lt_succ b.isLt)
      rw [hf_eq a, hf_eq b] at hab
      omega
    · have hlt' := prefix_bridge_sum_strictMono L.b L.hb hlt (Nat.le_of_lt_succ a.isLt)
      rw [hf_eq a, hf_eq b] at hab
      omega
  have hsub : Finset.univ.image f ⊆ ladderSpectrum L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact ladderPathLen_mem_spectrum L (altSchedule m r.val)
  have hcard : (Finset.univ.image f).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Theorem 8 (Bounded-Bridge Gap Ceiling)**:
    In any symmetric-rail cross-bridge ladder where every bridge has length `b_i <= B`, consecutive
    prefix-switch lengths differ by at most `B` (no spectral gap exceeds `B`). -/
theorem bounded_bridge_consecutive_gap {m B : ℕ} (L : CrossRailLadder m)
    (hsym : ∀ j, L.q j = L.p j) (hB : ∀ i, L.b i ≤ B) (r : ℕ) (hr : r < m) :
    ladderPathLen L (altSchedule m (r + 1)) - ladderPathLen L (altSchedule m r) ≤ B := by
  have hval : ∀ t : ℕ, ladderPathLen L (altSchedule m t) =
      (∑ j : Fin (m + 1), L.p j) + (∑ i : Fin m, if i.val < t then L.b i else 0) := by
    intro t
    unfold ladderPathLen
    have h1 : (∑ j : Fin (m + 1), if altSchedule m t j then L.q j else L.p j) =
        ∑ j : Fin (m + 1), L.p j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases altSchedule m t j <;> simp [hsym]
    have h2 : (∑ i : Fin m,
        if altSchedule m t i.castSucc ≠ altSchedule m t i.succ then L.b i else 0) =
        ∑ i : Fin m, if i.val < t then L.b i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val < t
      · have hsw := (altSchedule_switch_iff m t i).mpr h
        simp [h, hsw]
      · have hsw : ¬ (altSchedule m t i.castSucc ≠ altSchedule m t i.succ) := by
          rw [altSchedule_switch_iff]; exact h
        simp [h, hsw]
    rw [h1, h2]
  rw [hval (r + 1), hval r, prefix_bridge_sum_step L.b r hr]
  have hbr := hB ⟨r, hr⟩
  omega

/-- **Theorem 9 (Octave Power-of-2 Coverage)**:
    Every integer octave `[L, 2*L]` with `L >= 4` contains a power of 2 (`2^k`, `k >= 2`). -/
theorem octave_contains_pow2 (L : ℕ) (hL : 4 ≤ L) :
    ∃ k : ℕ, 2 ≤ k ∧ L ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * L := by
  let d := Nat.log 2 L
  have hd_ge : 2 ≤ d := Nat.le_log_of_pow_le (by omega) hL
  have hlo : 2 ^ d ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hhi : L < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) L
  refine ⟨d + 1, by omega, by omega, ?_⟩
  rw [pow_succ']
  omega

/-- **Theorem 10 (Even-Octave Power-of-2 Coverage — Slope 1/2 Sufficiency)**:
    Every even-spaced octave `{2a, 2a + 2, ..., 4a}` with `a >= 2` contains a power of 2 (`2^k`, `k >= 2`). -/
theorem even_octave_contains_pow2 (a : ℕ) (ha : 2 ≤ a) :
    ∃ k t : ℕ, 2 ≤ k ∧ t ≤ a ∧ 2 * a + 2 * t = 2 ^ k := by
  rcases octave_contains_pow2 (2 * a) (by omega) with ⟨k, hk, hlo, hhi⟩
  have heven : 2 ^ k % 2 = 0 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, pow_succ']
    omega
  refine ⟨k, (2 ^ k - 2 * a) / 2, hk, ?_, ?_⟩ <;> omega

/-- **Theorem 11 (Cross-Rail Two-Block Gluing `H_2CutSync` Closure)**:
    If two 2-cut blocks `L₁` (with `m₁` unit bridges, base rail length `R₁`) and `L₂` (with `m₂`
    unit bridges, base rail length `R₂`) are glued at `{u, v}`:
    (a) Non-bipartite (slope `1`): whenever `4 <= R₁ + R₂ <= m₁ + m₂`, there exist realized paths
        `x ∈ ladderSpectrum L₁` and `y ∈ ladderSpectrum L₂` whose glued cycle length `x + y = 2^k` (`k >= 2`).
    (b) Bipartite (slope `1/2`, `m₁ = 2*t₁, m₂ = 2*t₂`, `R₁ + R₂ = 2*a`, `a >= 2`): whenever
        `a <= t₁ + t₂`, there exist realized paths `x ∈ ladderSpectrum L₁` and `y ∈ ladderSpectrum L₂`
        whose glued cycle length `x + y = 2^k` (`k >= 2`). -/
theorem crossrail_two_block_gluing_H2CutSync_closure_nonbipartite
    {m₁ m₂ : ℕ} (L₁ : CrossRailLadder m₁) (L₂ : CrossRailLadder m₂)
    (hsym₁ : ∀ j, L₁.q j = L₁.p j) (hunit₁ : ∀ i, L₁.b i = 1)
    (hsym₂ : ∀ j, L₂.q j = L₂.p j) (hunit₂ : ∀ i, L₂.b i = 1)
    (hmin : 4 ≤ (∑ j : Fin (m₁ + 1), L₁.p j) + (∑ j : Fin (m₂ + 1), L₂.p j))
    (hbudget : (∑ j : Fin (m₁ + 1), L₁.p j) + (∑ j : Fin (m₂ + 1), L₂.p j) ≤ m₁ + m₂) :
    ∃ x ∈ ladderSpectrum L₁, ∃ y ∈ ladderSpectrum L₂, ∃ k : ℕ, 2 ≤ k ∧ x + y = 2 ^ k := by
  set R₁ := ∑ j : Fin (m₁ + 1), L₁.p j
  set R₂ := ∑ j : Fin (m₂ + 1), L₂.p j
  rcases octave_contains_pow2 (R₁ + R₂) hmin with ⟨k, hk, hlo, hhi⟩
  set δ := 2 ^ k - (R₁ + R₂)
  have hδ : δ ≤ m₁ + m₂ := by omega
  let r₁ := min δ m₁
  let r₂ := δ - r₁
  have hr₁ : r₁ ≤ m₁ := Nat.min_le_right δ m₁
  have hr₂ : r₂ ≤ m₂ := by omega
  have hx : R₁ + r₁ ∈ ladderSpectrum L₁ :=
    (symmetric_unit_bridge_exact_spectrum L₁ hsym₁ hunit₁).1 r₁ hr₁
  have hy : R₂ + r₂ ∈ ladderSpectrum L₂ :=
    (symmetric_unit_bridge_exact_spectrum L₂ hsym₂ hunit₂).1 r₂ hr₂
  refine ⟨R₁ + r₁, hx, R₂ + r₂, hy, k, hk, ?_⟩
  omega

/-- Bipartite slope-`1/2` two-block gluing `H_2CutSync` closure. -/
theorem crossrail_two_block_gluing_H2CutSync_closure_bipartite
    {t₁ t₂ a : ℕ} (L₁ : CrossRailLadder (2 * t₁)) (L₂ : CrossRailLadder (2 * t₂))
    (hint₁ : ∀ j : Fin (2 * t₁ + 1), 0 < j.val → j.val < 2 * t₁ → L₁.q j = L₁.p j)
    (hunit₁ : ∀ i, L₁.b i = 1)
    (hint₂ : ∀ j : Fin (2 * t₂ + 1), 0 < j.val → j.val < 2 * t₂ → L₂.q j = L₂.p j)
    (hunit₂ : ∀ i, L₂.b i = 1)
    (ha : 2 ≤ a)
    (hsum : (∑ j : Fin (2 * t₁ + 1), L₁.p j) + (∑ j : Fin (2 * t₂ + 1), L₂.p j) = 2 * a)
    (hbudget : a ≤ t₁ + t₂) :
    ∃ x ∈ ladderSpectrum L₁, ∃ y ∈ ladderSpectrum L₂, ∃ k : ℕ, 2 ≤ k ∧ x + y = 2 ^ k := by
  set R₁ := ∑ j : Fin (2 * t₁ + 1), L₁.p j
  set R₂ := ∑ j : Fin (2 * t₂ + 1), L₂.p j
  rcases even_octave_contains_pow2 a ha with ⟨k, t, hk, hta, hpow⟩
  let k₁ := min t t₁
  let k₂ := t - k₁
  have hk₁ : 2 * k₁ ≤ 2 * t₁ := by
    have := Nat.min_le_right t t₁; omega
  have hk₂ : 2 * k₂ ≤ 2 * t₂ := by omega
  have hx : R₁ + 2 * k₁ ∈ ladderSpectrum L₁ :=
    bipartite_unit_bridge_exact_even_step_spectrum L₁ hint₁ hunit₁ k₁ hk₁
  have hy : R₂ + 2 * k₂ ∈ ladderSpectrum L₂ :=
    bipartite_unit_bridge_exact_even_step_spectrum L₂ hint₂ hunit₂ k₂ hk₂
  refine ⟨R₁ + 2 * k₁, hx, R₂ + 2 * k₂, hy, k, hk, ?_⟩
  omega

/-- **Theorem 12 (Why Slope `1/3` Pure-Rail Fails `H_2CutSync`)**:
    A step-3 arithmetic progression (slope `1/3`) aligned to `0 mod 3` is closed under two-block
    gluing and contains ZERO powers of 2 for all `k : ℕ`. -/
theorem slope_one_third_barrier_avoids_pow2 (a b t₁ t₂ k : ℕ) :
    (3 * a + 3 * t₁) + (3 * b + 3 * t₂) ≠ 2 ^ k := by
  have hmod : 2 ^ k % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ n ih =>
      rw [pow_succ']
      omega
  omega

/-- **Theorem 13 (Control-System Sanity Test: `{2^k}` vs `{3^k}` Separation)**:
    (a) Full-octave separation: for EVERY `r >= 1`, `L = 3^r + 1` has a power of 2 in `[L, 2*L]`
        and ZERO powers of 3 in `[L, 2*L]`.
    (b) Even-octave (bipartite slope `1/2`) separation: for EVERY `a >= 2`, `{2a + 2t | t <= a}`
        contains a power of 2 and ZERO powers of 3! -/
theorem control_system_pow3_separation_full_and_even :
    (∀ r : ℕ, 1 ≤ r →
      (∃ k : ℕ, 2 ≤ k ∧ 3 ^ r + 1 ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * (3 ^ r + 1)) ∧
      (∀ j : ℕ, ¬ (3 ^ r + 1 ≤ 3 ^ j ∧ 3 ^ j ≤ 2 * (3 ^ r + 1)))) ∧
    (∀ a : ℕ, 2 ≤ a →
      (∃ k t : ℕ, 2 ≤ k ∧ t ≤ a ∧ 2 * a + 2 * t = 2 ^ k) ∧
      (∀ t j : ℕ, 2 * a + 2 * t ≠ 3 ^ j)) := by
  constructor
  · intro r hr
    have h3r : 3 ≤ 3 ^ r := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr
    constructor
    · exact octave_contains_pow2 (3 ^ r + 1) (by omega)
    · intro j ⟨hlo, hhi⟩
      by_cases hj : j ≤ r
      · have hle : 3 ^ j ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hj
        omega
      · have hge : r + 1 ≤ j := by omega
        have hpow : 3 ^ (r + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hge
        rw [pow_succ'] at hpow
        omega
  · intro a ha
    constructor
    · exact even_octave_contains_pow2 a ha
    · intro t j
      have hodd : 3 ^ j % 2 = 1 := by
        induction j with
        | zero => decide
        | succ n ih =>
          rw [pow_succ']
          omega
      omega

/-- **Theorem 14 (Exact Moore-Bound Dyadic-Gap Obstruction for R3 Ihara–Bass Window)**:
    For every dyadic girth `g = 2^k` (`k >= 3`), the cubic Moore bound is `M = 2^(g/2 + 1) - 2`,
    and EVERY power of 2 `L = 2^j < 2*g` satisfies `2^(L/2) <= 2*M - 2`.
    Hence the pure Hashimoto / Ihara–Bass window `2 log_2(2n - 2) < 2^j < 2g` is provably EMPTY
    at every dyadic girth `g = 2^k` (`k >= 3`), even for a hypothetical Moore graph! -/
theorem ihara_bass_dyadic_gap_moore_obstruction (k j : ℕ) (hk : 3 ≤ k)
    (hL : 2 ^ j < 2 * 2 ^ k) :
    let g := 2 ^ k
    let M := 2 ^ (g / 2 + 1) - 2
    2 ^ (2 ^ j / 2) ≤ 2 * M - 2 := by
  intro g M
  have hjk : j ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ j := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge
    rw [pow_succ'] at hpow
    omega
  have hLg : 2 ^ j ≤ g := Nat.pow_le_pow_right (by omega) hjk
  have hhalf : 2 ^ j / 2 ≤ g / 2 := Nat.div_le_div_right hLg
  have hpow_le : 2 ^ (2 ^ j / 2) ≤ 2 ^ (g / 2) := Nat.pow_le_pow_right (by omega) hhalf
  have hg_ge : 8 ≤ g := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hghalf : 4 ≤ g / 2 := by omega
  have hpow_ge : 16 ≤ 2 ^ (g / 2) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (g / 2) := Nat.pow_le_pow_right (by omega) hghalf
  have hM : M = 2 * 2 ^ (g / 2) - 2 := by
    dsimp [M]
    rw [pow_succ']
  rw [hM]
  omega

end E64Wave16Agent6
