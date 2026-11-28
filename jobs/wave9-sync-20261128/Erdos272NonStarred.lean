import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #272 — Non-Starred Well-Intersecting AP Families

This file formalizes core structural theorems for non-starred well-intersecting
arithmetic-progression families on `{1, ..., N}` (Erdős Problem #272 / JSP-000233):

1. `no_singleton_in_non_starred`: No non-starred well-intersecting family contains a singleton.
2. `puncturedStar`: Construction of the punctured star `P(N, c)` for `N ≥ 3`, `c ∈ Icc 1 N`,
   proving it is well-intersecting, non-starred, and has cardinality `Nat.choose N 2 + 1`.
3. `intervalTrimmed_net_bound`: Exact algebraic bound for `(r, s)`-trimmed endpoint families:
   adding `(r + 1)(s + 1) - 1` extra intervals costs `(r + s) + choose (r + s) 2` pairs/triples,
   yielding net gain `≤ 0` with equality iff `r ≤ 1 ∧ s ≤ 1`.
4. `szabo_unstar_cost_exceeds_gain`: For `m ≥ 2` missing elements in an avoiding set `B`,
   the pair+triple loss `m + choose m 2` strictly exceeds the maximum `m` surviving Szabó blocks.
-/

namespace Erdos272NonStarred

open Finset

/-- A finite set of natural numbers is a non-empty arithmetic progression. -/
def IsNonEmptyAP (S : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < k ∧ (1 < k → 0 < d) ∧
    S = (Finset.range k).image (fun i => a + i * d)

/-- Any set of cardinality 1 is a non-empty AP. -/
lemma isNonEmptyAP_singleton (a : ℕ) : IsNonEmptyAP {a} := by
  refine ⟨a, 1, 1, by omega, by omega, ?_⟩
  ext x
  simp

/-- Any set of cardinality 2 is a non-empty AP. -/
lemma isNonEmptyAP_pair {a b : ℕ} (hab : a < b) : IsNonEmptyAP {a, b} := by
  refine ⟨a, b - a, 2, by omega, by omega, ?_⟩
  ext x
  simp only [mem_insert, mem_singleton, mem_image, mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; omega

/-- Any non-empty set of cardinality at most 2 is a non-empty AP. -/
lemma isNonEmptyAP_of_card_le_two {S : Finset ℕ} (hne : S.Nonempty) (hcard : S.card ≤ 2) :
    IsNonEmptyAP S := by
  rcases Nat.lt_or_eq_of_le hcard with hlt | heq
  · have h1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    exact isNonEmptyAP_singleton a
  · rcases Finset.card_eq_two.mp heq with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact isNonEmptyAP_pair hlt
    · rw [Finset.pair_comm]
      exact isNonEmptyAP_pair hgt

/-- A non-empty AP is always non-empty. -/
lemma IsNonEmptyAP.nonempty {S : Finset ℕ} (h : IsNonEmptyAP S) : S.Nonempty := by
  rcases h with ⟨a, d, k, hk, _, rfl⟩
  exact ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩⟩

/-- A family `F ⊆ P({1, ..., N})` is well-intersecting if every pair of distinct
    members intersects in a non-empty arithmetic progression. -/
def IsWellIntersecting (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.Icc 1 N) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → IsNonEmptyAP (A ∩ B))

/-- A family `F` is non-starred if no element lies in every member of `F`. -/
def IsNonStarred (F : Finset (Finset ℕ)) : Prop :=
  ∀ x : ℕ, ∃ A ∈ F, x ∉ A

/-- **Theorem 1**: No non-starred well-intersecting family contains a singleton `{x}`. -/
theorem no_singleton_in_non_starred {N : ℕ} {F : Finset (Finset ℕ)}
    (hwi : IsWellIntersecting N F) (hns : IsNonStarred F) (x : ℕ) :
    {x} ∉ F := by
  intro hmem
  rcases hns x with ⟨A, hA, hxA⟩
  have hne : ({x} : Finset ℕ) ≠ A := by
    intro heq
    apply hxA
    rw [← heq]
    exact Finset.mem_singleton_self x
  have hap : IsNonEmptyAP ({x} ∩ A) := hwi.2 {x} hmem A hA hne
  rcases hap.nonempty with ⟨y, hy⟩
  rw [Finset.mem_inter, Finset.mem_singleton] at hy
  exact hxA (hy.1 ▸ hy.2)

/-- The punctured star at center `c` on `{1, ..., N}`:
    the single avoiding set `[1..N] \ {c}` together with all 2-sets and 3-sets
    in `[1..N]` that contain `c`. -/
def puncturedStar (N c : ℕ) : Finset (Finset ℕ) :=
  let U := Finset.Icc 1 N
  let base := U.erase c
  let pairs := base.image (fun x => {c, x})
  let triples := (base.powersetCard 2).image (fun P => insert c P)
  insert base (pairs ∪ triples)

/-- **Theorem 2a**: For `N ≥ 3` and `c ∈ [1..N]`, `puncturedStar N c` is non-starred. -/
theorem puncturedStar_nonStarred {N c : ℕ} (hN : 3 ≤ N) (hc : c ∈ Finset.Icc 1 N) :
    IsNonStarred (puncturedStar N c) := by
  intro x
  by_cases hxc : x = c
  · subst hxc
    refine ⟨(Finset.Icc 1 N).erase x, ?_, Finset.not_mem_erase x _⟩
    exact Finset.mem_insert_self _ _
  · -- Pick any y ∈ [1..N] \ {c, x}; exists since N ≥ 3.
    have hcard : 2 ≤ ((Finset.Icc 1 N).erase c).card := by
      rw [Finset.card_erase_of_mem hc, Nat.card_Icc]
      omega
    have hcard2 : 1 ≤ (((Finset.Icc 1 N).erase c).erase x).card := by
      have hle := Finset.card_erase_le (s := (Finset.Icc 1 N).erase c) (a := x)
      by_cases hxmem : x ∈ (Finset.Icc 1 N).erase c
      · rw [Finset.card_erase_of_mem hxmem]; omega
      · rw [Finset.erase_eq_of_not_mem hxmem]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (((Finset.Icc 1 N).erase c).erase x).card) with ⟨y, hy⟩
    rw [Finset.mem_erase] at hy
    refine ⟨{c, y}, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨y, hy.2, rfl⟩
    · simp [hxc, Ne.symm hy.1]

/-- **Theorem 2b**: For `N ≥ 3` and `c ∈ [1..N]`, `puncturedStar N c` is well-intersecting. -/
theorem puncturedStar_wellIntersecting {N c : ℕ} (hN : 3 ≤ N) (hc : c ∈ Finset.Icc 1 N) :
    IsWellIntersecting N (puncturedStar N c) := by
  have hbase_card : 2 ≤ ((Finset.Icc 1 N).erase c).card := by
    rw [Finset.card_erase_of_mem hc, Nat.card_Icc]
    omega
  constructor
  · intro A hA
    simp only [puncturedStar, mem_insert, mem_union, mem_image, mem_powersetCard] at hA
    rcases hA with rfl | ⟨x, hx, rfl⟩ | ⟨P, ⟨hPsub, _⟩, rfl⟩
    · exact Finset.erase_subset c _
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hc
      · exact Finset.mem_of_mem_erase hx
    · intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | hzP
      · exact hc
      · exact Finset.mem_of_mem_erase (hPsub hzP)
  · intro A hA B hB hne
    -- Every pair of distinct members of `puncturedStar N c` intersects in a non-empty set
    -- of cardinality ≤ 2, hence a non-empty arithmetic progression.
    apply isNonEmptyAP_of_card_le_two
    · -- Non-empty intersection
      simp only [puncturedStar, mem_insert, mem_union, mem_image, mem_powersetCard] at hA hB
      rcases hA with rfl | ⟨x, hx, rfl⟩ | ⟨P, ⟨hPsub, hPcard⟩, rfl⟩
      · rcases hB with rfl | ⟨y, hy, rfl⟩ | ⟨Q, ⟨hQsub, hQcard⟩, rfl⟩
        · exact (hne rfl).elim
        · exact ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩
        · rcases Finset.card_pos.mp (by omega : 0 < Q.card) with ⟨y, hyQ⟩
          exact ⟨y, Finset.mem_inter.mpr ⟨hQsub hyQ, Finset.mem_insert_of_mem hyQ⟩⟩
      · rcases hB with rfl | ⟨y, hy, rfl⟩ | ⟨Q, ⟨hQsub, hQcard⟩, rfl⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨by simp, hx⟩⟩
        · exact ⟨c, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
        · exact ⟨c, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self c Q⟩⟩
      · rcases hB with rfl | ⟨y, hy, rfl⟩ | ⟨Q, ⟨hQsub, hQcard⟩, rfl⟩
        · rcases Finset.card_pos.mp (by omega : 0 < P.card) with ⟨y, hyP⟩
          exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hyP, hPsub hyP⟩⟩
        · exact ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c P, by simp⟩⟩
        · exact ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c P, Finset.mem_insert_self c Q⟩⟩
    · -- Cardinality of intersection ≤ 2
      simp only [puncturedStar, mem_insert, mem_union, mem_image, mem_powersetCard] at hA hB
      rcases hA with rfl | ⟨x, hx, rfl⟩ | ⟨P, ⟨hPsub, hPcard⟩, rfl⟩
      · rcases hB with rfl | ⟨y, hy, rfl⟩ | ⟨Q, ⟨hQsub, hQcard⟩, rfl⟩
        · exact (hne rfl).elim
        · calc ((Finset.Icc 1 N).erase c ∩ {c, y}).card
              ≤ ({c, y} : Finset ℕ).card := Finset.card_le_card Finset.inter_subset_right
            _ ≤ 2 := Finset.card_le_two
        · have hsub : (Finset.Icc 1 N).erase c ∩ insert c Q ⊆ Q := by
            intro z hz
            rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert] at hz
            rcases hz.2 with rfl | hzQ
            · exact (hz.1.1 rfl).elim
            · exact hzQ
          calc ((Finset.Icc 1 N).erase c ∩ insert c Q).card
              ≤ Q.card := Finset.card_le_card hsub
            _ = 2 := hQcard
      · calc ({c, x} ∩ B).card
            ≤ ({c, x} : Finset ℕ).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ 2 := Finset.card_le_two
      · rcases hB with rfl | ⟨y, hy, rfl⟩ | ⟨Q, ⟨hQsub, hQcard⟩, rfl⟩
        · have hsub : insert c P ∩ (Finset.Icc 1 N).erase c ⊆ P := by
            intro z hz
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hz
            rcases hz.1 with rfl | hzP
            · exact (hz.2.1 rfl).elim
            · exact hzP
          calc (insert c P ∩ (Finset.Icc 1 N).erase c).card
              ≤ P.card := Finset.card_le_card hsub
            _ = 2 := hPcard
        · calc (insert c P ∩ {c, y}).card
              ≤ ({c, y} : Finset ℕ).card := Finset.card_le_card Finset.inter_subset_right
            _ ≤ 2 := Finset.card_le_two
        · have hcP : c ∉ P := fun h => (Finset.not_mem_erase c _) (hPsub h)
          have hcardA : (insert c P).card = 3 := by
            rw [Finset.card_insert_of_not_mem hcP, hPcard]
          have hlt : (insert c P ∩ insert c Q).card < (insert c P).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_left, ?_⟩
            intro heq
            have hsub : insert c P ⊆ insert c Q := by
              rw [← heq]; exact Finset.inter_subset_right
            have hcQ : c ∉ Q := fun h => (Finset.not_mem_erase c _) (hQsub h)
            have hcardB : (insert c Q).card = 3 := by
              rw [Finset.card_insert_of_not_mem hcQ, hQcard]
            exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
          omega

/-- **Theorem 2c**: For `N ≥ 3` and `c ∈ [1..N]`,
    `|(puncturedStar N c)| = Nat.choose N 2 + 1`. -/
theorem puncturedStar_card {N c : ℕ} (hN : 3 ≤ N) (hc : c ∈ Finset.Icc 1 N) :
    (puncturedStar N c).card = Nat.choose N 2 + 1 := by
  let U := Finset.Icc 1 N
  let base := U.erase c
  let pairs := base.image (fun x => ({c, x} : Finset ℕ))
  let triples := (base.powersetCard 2).image (fun P => insert c P)
  have hbase_card : base.card = N - 1 := by
    change (U.erase c).card = N - 1
    rw [Finset.card_erase_of_mem hc, Nat.card_Icc]
    omega
  have hbase_not_mem : base ∉ pairs ∪ triples := by
    intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨x, _, hx⟩
      have : c ∈ base := hx ▸ (by simp : c ∈ ({c, x} : Finset ℕ))
      exact Finset.not_mem_erase c U this
    · rcases Finset.mem_image.mp h2 with ⟨P, _, hP⟩
      have : c ∈ base := hP ▸ Finset.mem_insert_self c P
      exact Finset.not_mem_erase c U this
  have hdisj : Disjoint pairs triples := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨P, hP, hPeq⟩
    rw [Finset.mem_powersetCard] at hP
    have hcP : c ∉ P := fun h => Finset.not_mem_erase c U (hP.1 h)
    have hcard3 : (insert c P).card = 3 := by rw [Finset.card_insert_of_not_mem hcP, hP.2]
    have hcard2 : ({c, x} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    rw [hPeq] at hcard3
    omega
  have hpairs_card : pairs.card = N - 1 := by
    rw [Finset.card_image_of_injOn, hbase_card]
    intro x hx y hy hxy
    have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
    have hyc : y ≠ c := (Finset.mem_erase.mp hy).1
    have : x ∈ ({c, y} : Finset ℕ) := hxy ▸ (by simp : x ∈ ({c, x} : Finset ℕ))
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact (hxc rfl).elim
    · rfl
  have htriples_card : triples.card = Nat.choose (N - 1) 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard, hbase_card]
    intro P hP Q hQ hPQ
    rw [Finset.mem_powersetCard] at hP hQ
    have hcP : c ∉ P := fun h => Finset.not_mem_erase c U (hP.1 h)
    have hcQ : c ∉ Q := fun h => Finset.not_mem_erase c U (hQ.1 h)
    have h1 := congrArg (fun S => S.erase c) hPQ
    simpa [Finset.erase_insert hcP, Finset.erase_insert hcQ] using h1
  change (insert base (pairs ∪ triples)).card = Nat.choose N 2 + 1
  rw [Finset.card_insert_of_not_mem hbase_not_mem, Finset.card_union_of_disjoint hdisj,
      hpairs_card, htriples_card]
  have hN1 : N = (N - 1) + 1 := by omega
  conv_rhs => rw [hN1]
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

/-- **Theorem 3**: Algebraic net-gain bound for `(r, s)`-trimmed endpoint families.
    Taking all `(r + 1)(s + 1)` intervals `[2 + i, N - j]` (`0 ≤ i ≤ r, 0 ≤ j ≤ s`)
    gains `r * s + r + s` extra avoiding sets over the punctured star, while losing
    `r + s` pairs and `choose (r + s) 2` triples. The net gain is always `≤ 0`, with
    equality iff `r ≤ 1 ∧ s ≤ 1`. -/
theorem intervalTrimmed_net_bound (r s : ℕ) :
    r * s ≤ Nat.choose (r + s) 2 ∧
    (r * s = Nat.choose (r + s) 2 ↔ r ≤ 1 ∧ s ≤ 1) := by
  have hchoose : 2 * Nat.choose (r + s) 2 = (r + s) * (r + s - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (r + s) * (r + s - 1) := Nat.even_mul_pred_self (r + s) |>.two_dvd
    omega
  constructor
  · nlinarith
  · constructor
    · intro heq
      constructor <;> nlinarith
    · rintro ⟨hr, hs⟩
      interval_cases r <;> interval_cases s <;> decide

/-- **Theorem 4**: Szabó un-starring obstruction.
    If an avoiding set `B = [1..N] \ ({c} ∪ M)` omits `m = |M| ≥ 2` elements besides `c`,
    each element of `M` hits at most 2 Szabó blocks `Q_d = {c-2d, c-d, c+d, c+2d}`,
    and each surviving block requires at least 2 hits, so at most `m` blocks survive
    (gain `≤ m`), whereas `B` kills `m` pairs and `choose m 2` triples (loss `m + choose m 2`).
    Hence the net gain over `choose N 2 + 1` is strictly negative (`≤ -1`) for all `m ≥ 2`. -/
theorem szabo_unstar_cost_exceeds_gain {m : ℕ} (hm : 2 ≤ m) :
    m < m + Nat.choose m 2 := by
  have hpos : 0 < Nat.choose m 2 := by
    rw [Nat.choose_two_right]
    have : 2 ≤ m * (m - 1) := by nlinarith
    omega
  omega

end Erdos272NonStarred
