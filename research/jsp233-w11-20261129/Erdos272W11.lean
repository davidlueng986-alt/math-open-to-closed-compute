import Mathlib

/-!
# Erdős Problem #272 (JSP-000233) — Wave 11 All-N Theorems for `F_{≥ 4} ≠ ∅`

This file proves unconditional all-`N` upper bounds attacking the remaining `F_{≥ 4} ≠ ∅`
regime of Erdős Problem #272: given `F ⊆ P(Finset.range N)` such that `A ∩ B` is a nonempty
arithmetic progression for all distinct `A, B ∈ F`, how large can `F` be?

## Main All-`N` Theorems Proved Here (Zero `sorry`, Standard Axioms Only)

1. `exists_private_nonAP_triple_through`:
   Every finite set `A ⊂ ℕ` with `|A| ≥ 3` that is not an arithmetic progression, and every
   `u ∈ A`, admits a 3-element subset `T ⊆ A` with `u ∈ T` that is contained in no arithmetic
   progression `P ⊆ A`.
2. `starred_no_AP4_bound`:
   For all `N ≥ 1`, any starred well-intersecting family on `Finset.range N` containing no
   arithmetic progression of size `≥ 4` (allowing arbitrary non-AP sets of any size) satisfies
   `F.card ≤ N.choose 2 + 1` (and `≤ N.choose 2` if `{u} ∉ F`).
3. `starred_max_card_le_4_bound`:
   For all `N ≥ 1`, any starred well-intersecting family on `Finset.range N` with
   `∀ A ∈ F, A.card ≤ 4` (including both AP and non-AP 4-sets) satisfies
   `F.card ≤ N.choose 2 + 1` (and `≤ N.choose 2` if `{u} ∉ F`).
4. `complement_starred_bound` & `hilton_milner_complement_bound`:
   For all `N ≥ 1`, if `(Finset.range N).erase u ∈ F` (with unbounded set sizes and arbitrary
   APs/non-APs of size `≥ 4`), then `(starAt F u).card ≤ N.choose 2`; if additionally
   `F \ starAt F u = {(Finset.range N).erase u}`, then `F.card ≤ N.choose 2 + 1`.
5. `deg_le_linear_of_miss_le_4`, `tau2_max_card_le_4_linear_bound`,
   `tau2_max_card_le_4_bound_N_ge_19`, `non_starred_max_card_le_4_linear_bound`,
   and `non_starred_max_card_le_4_bound_N_ge_35`:
   For all `N ≥ 1`, any non-starred well-intersecting family with `∀ A ∈ F, A.card ≤ 4`
   satisfies `(starAt F u).card ≤ 4 * N + 8` for every `u`, hence `F.card ≤ 16 * N + 32`
   (and `F.card ≤ 8 * N + 16` when `τ(F) = 2`), yielding `F.card ≤ N.choose 2 + 1`
   unconditionally for all `N ≥ 35` (and all `N ≥ 19` when `τ(F) = 2`).
-/

namespace Erdos272W11

open Finset

/-! ### Core Definitions -/

/-- A finite set of natural numbers is a nonempty arithmetic progression
if it equals `{a, a + d, ..., a + (k - 1) * d}` for some `a`, `d > 0`, `k > 0`. -/
def IsNonemptyAP (S : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧ S = (Finset.range k).image (fun i => a + i * d)

/-- A family `F` of subsets of `Finset.range N` is well-intersecting if every pair of
distinct members intersects in a nonempty arithmetic progression. -/
def IsWellIntersecting (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.range N) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → IsNonemptyAP (A ∩ B))

/-- A family is starred if some element belongs to every member. -/
def IsStarred (F : Finset (Finset ℕ)) : Prop :=
  ∃ u : ℕ, ∀ A ∈ F, u ∈ A

/-- A family is non-starred if no single element belongs to every member. -/
def IsNonStarred (F : Finset (Finset ℕ)) : Prop :=
  ¬ IsStarred F

/-- The star of `F` at element `u`: all members of `F` containing `u`. -/
def starAt (F : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∈ A)

/-- A pair `{u, v}` is a hitting pair of `F` if every member of `F` contains `u` or `v`. -/
def HasHittingPair (F : Finset (Finset ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ∀ A ∈ F, u ∈ A ∨ v ∈ A

/-! ### Section 1: Elementary Arithmetic & AP Lemmas -/

lemma exists_mul_add_of_mod_eq {a b d : ℕ} (hab : a ≤ b) (hmod : b % d = a % d) :
    ∃ q : ℕ, b = a + q * d := by
  refine ⟨b / d - a / d, ?_⟩
  have ha := Nat.div_add_mod a d
  have hb := Nat.div_add_mod b d
  have hq : a / d ≤ b / d := Nat.div_le_div_right hab
  have hmul : d * (b / d - a / d) = d * (b / d) - d * (a / d) := Nat.mul_sub d _ _
  have hcomm : (b / d - a / d) * d = d * (b / d - a / d) := Nat.mul_comm _ d
  have hle : d * (a / d) ≤ d * (b / d) := Nat.mul_le_mul_left d hq
  omega

lemma not_between_add_of_mod_eq {p w d : ℕ} (hd : 0 < d) (hmod : w % d = p % d)
    (h1 : p < w) (h2 : w < p + d) : False := by
  have hdiv_w := Nat.div_add_mod w d
  have hdiv_p := Nat.div_add_mod p d
  have hq : p / d < w / d := by
    by_contra hle
    push_neg at hle
    nlinarith
  nlinarith

lemma IsNonemptyAP.nonempty {S : Finset ℕ} (h : IsNonemptyAP S) : S.Nonempty := by
  rcases h with ⟨a, d, k, _, hk, rfl⟩
  exact ⟨a + 0 * d, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩

lemma ap_image_inj {a d : ℕ} (hd : 0 < d) : Function.Injective (fun i => a + i * d) := by
  intro i j hij
  dsimp at hij
  have hmul : i * d = j * d := by omega
  exact Nat.eq_of_mul_eq_mul_right hd hmul

lemma ap_image_card {a d k : ℕ} (hd : 0 < d) :
    ((Finset.range k).image (fun i => a + i * d)).card = k := by
  rw [Finset.card_image_of_injective _ (ap_image_inj hd), Finset.card_range]

lemma ap_mem_mod_eq {a d k x y : ℕ}
    (hx : x ∈ (Finset.range k).image (fun i => a + i * d))
    (hy : y ∈ (Finset.range k).image (fun i => a + i * d)) :
    x % d = y % d := by
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  simp [Nat.add_mul_mod_self_right]

/-- If `x < y` are consecutive elements of `A` and both lie in an AP `P ⊆ A` of step `d`,
then `y - x = d`. -/
lemma ap_step_eq_of_consecutive {A P : Finset ℕ} {a d k x y : ℕ}
    (hPA : P ⊆ A) (hd : 0 < d)
    (hP : P = (Finset.range k).image (fun i => a + i * d))
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x < y)
    (hcons : ∀ w ∈ A, ¬ (x < w ∧ w < y)) :
    y - x = d := by
  rw [hP] at hx hy
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hi hj
  have hij : i < j := by nlinarith
  have hj_eq : j = i + 1 := by
    by_contra hne
    have hij2 : i + 1 < j := by omega
    have hwP : a + (i + 1) * d ∈ P := by
      rw [hP]
      exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hwA : a + (i + 1) * d ∈ A := hPA hwP
    have hlt1 : a + i * d < a + (i + 1) * d := by nlinarith
    have hlt2 : a + (i + 1) * d < a + j * d := by nlinarith
    exact hcons _ hwA ⟨hlt1, hlt2⟩
  subst hj_eq
  have : a + (i + 1) * d = a + i * d + d := by ring
  omega

/-- A strictly ordered triple `{x, y, z}` is an AP iff `x + z = 2 * y`. -/
lemma isNonemptyAP_triple_iff {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    IsNonemptyAP ({x, y, z} : Finset ℕ) ↔ x + z = 2 * y := by
  constructor
  · rintro ⟨a, d, k, hd, _, heq⟩
    have hcard3 : ({x, y, z} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have hk : k = 3 := by
      have := congrArg Finset.card heq
      rw [hcard3, ap_image_card hd] at this
      exact this.symm
    subst hk
    have h0 : a + 0 * d ∈ ({x, y, z} : Finset ℕ) := by
      rw [heq]; exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
    have h1 : a + 1 * d ∈ ({x, y, z} : Finset ℕ) := by
      rw [heq]; exact Finset.mem_image.mpr ⟨1, by simp, rfl⟩
    have h2 : a + 2 * d ∈ ({x, y, z} : Finset ℕ) := by
      rw [heq]; exact Finset.mem_image.mpr ⟨2, by simp, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
    omega
  · intro hsum
    refine ⟨x, y - x, 3, by omega, by omega, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega

/-- The at most 3 candidate integers `w` that can complete `{u, z}` to a 3-term AP. -/
def apCompletions (u z : ℕ) : Finset ℕ :=
  {2 * u - z, 2 * z - u, (u + z) / 2}

lemma apCompletions_card_le_three (u z : ℕ) : (apCompletions u z).card ≤ 3 := by
  unfold apCompletions
  calc
    ({2 * u - z, 2 * z - u, (u + z) / 2} : Finset ℕ).card
      ≤ ({2 * z - u, (u + z) / 2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({(u + z) / 2} : Finset ℕ).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ = 3 := by simp

lemma mem_apCompletions_of_triple_ap {u z w : ℕ}
    (huz : u ≠ z) (hwu : w ≠ u) (hwz : w ≠ z)
    (hap : IsNonemptyAP ({u, z, w} : Finset ℕ)) :
    w ∈ apCompletions u z := by
  unfold apCompletions
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_gt_of_ne huz with h1 | h1
  · rcases lt_or_gt_of_ne hwu with h2 | h2
    · have hset : ({u, z, w} : Finset ℕ) = {w, u, z} := by ext t; simp; tauto
      rw [hset, isNonemptyAP_triple_iff h2 h1] at hap
      omega
    · rcases lt_or_gt_of_ne hwz with h3 | h3
      · have hset : ({u, z, w} : Finset ℕ) = {u, w, z} := by ext t; simp; tauto
        rw [hset, isNonemptyAP_triple_iff h2 h3] at hap
        omega
      · rw [isNonemptyAP_triple_iff h1 h3] at hap
        omega
  · rcases lt_or_gt_of_ne hwz with h2 | h2
    · have hset : ({u, z, w} : Finset ℕ) = {w, z, u} := by ext t; simp; tauto
      rw [hset, isNonemptyAP_triple_iff h2 h1] at hap
      omega
    · rcases lt_or_gt_of_ne hwu with h3 | h3
      · have hset : ({u, z, w} : Finset ℕ) = {z, w, u} := by ext t; simp; tauto
        rw [hset, isNonemptyAP_triple_iff h2 h3] at hap
        omega
      · have hset : ({u, z, w} : Finset ℕ) = {z, u, w} := by ext t; simp; tauto
        rw [hset, isNonemptyAP_triple_iff h1 h3] at hap
        omega

/-- For fixed `u ≠ z`, there are at most 3 four-element sets `A` containing `{u, z}`
such that both triples `{u, z, x}` and `{u, z, y}` (where `A = {u, z, x, y}`) are APs. -/
lemma double_ap_quad_card_le_three (G : Finset (Finset ℕ)) (u z : ℕ) (huz : u ≠ z)
    (hG : ∀ A ∈ G, A.card = 4 ∧ u ∈ A ∧ z ∈ A ∧
      ∀ w ∈ A, w ≠ u → w ≠ z → IsNonemptyAP ({u, z, w} : Finset ℕ)) :
    G.card ≤ 3 := by
  have hsub : ∀ A ∈ G, (A.erase u).erase z ∈ (apCompletions u z).powersetCard 2 := by
    intro A hA
    rcases hG A hA with ⟨hcard, huA, hzA, hap⟩
    rw [Finset.mem_powersetCard]
    constructor
    · intro w hw
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      exact mem_apCompletions_of_triple_ap huz hw.2.1 hw.1 (hap w hw.2.2 hw.2.1 hw.1)
    · have hz_er : z ∈ A.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzA⟩
      rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem huA, hcard]
  have hinj : Set.InjOn (fun A : Finset ℕ => (A.erase u).erase z) (G : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    rcases hG A hA with ⟨_, huA, hzA, _⟩
    rcases hG B hB with ⟨_, huB, hzB, _⟩
    have hzA' : z ∈ A.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzA⟩
    have hzB' : z ∈ B.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzB⟩
    have h1 : A.erase u = B.erase u := by
      rw [← Finset.insert_erase hzA', ← Finset.insert_erase hzB', hEq]
    rw [← Finset.insert_erase huA, ← Finset.insert_erase huB, h1]
  calc
    G.card ≤ ((apCompletions u z).powersetCard 2).card :=
      Finset.card_le_card_of_injOn (fun A => (A.erase u).erase z) hsub hinj
    _ = (apCompletions u z).card.choose 2 := Finset.card_powersetCard _ _
    _ ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (apCompletions_card_le_three u z)
    _ = 3 := by decide

/-! ### Section 2: Universal Private Non-AP Triple Theorem -/

/-- Helper: if all elements of a finite set `A` share the same residue mod `d > 0`, and
`A` is not an AP, then there is a missing element `w ∉ A` with `m < w < M` and `w % d = m % d`. -/
lemma exists_gap_of_same_mod_not_ap {A : Finset ℕ} {d : ℕ}
    (hAne : A.Nonempty) (hd : 0 < d) (hnotAP : ¬ IsNonemptyAP A)
    (hmod : ∀ z ∈ A, z % d = A.min' hAne % d) :
    ∃ w : ℕ, w ∉ A ∧ A.min' hAne < w ∧ w < A.max' hAne ∧ w % d = A.min' hAne % d := by
  set m := A.min' hAne
  set M := A.max' hAne
  have hmA : m ∈ A := Finset.min'_mem A hAne
  have hMA : M ∈ A := Finset.max'_mem A hAne
  have hmM : m ≤ M := Finset.min'_le A M hMA
  rcases exists_mul_add_of_mod_eq hmM (hmod M hMA) with ⟨q, hq⟩
  set P := (Finset.range (q + 1)).image (fun i => m + i * d)
  have hAP_P : IsNonemptyAP P := ⟨m, d, q + 1, hd, by omega, rfl⟩
  have hsub : A ⊆ P := by
    intro z hz
    have hmz : m ≤ z := Finset.min'_le A z hz
    have hzM : z ≤ M := Finset.le_max' A z hz
    rcases exists_mul_add_of_mod_eq hmz (hmod z hz) with ⟨i, hi⟩
    have hi_le : i ≤ q := by nlinarith
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi.symm⟩
  have hne : A ≠ P := fun h => hnotAP (h ▸ hAP_P)
  have hssub : A ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  rcases Finset.exists_of_ssubset hssub with ⟨w, hwP, hwA⟩
  rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  have hi0 : i ≠ 0 := by
    intro h0; subst h0; simp at hwA; exact hwA hmA
  have hiq : i ≠ q := by
    intro h1; subst h1; exact hwA (hq ▸ hMA)
  refine ⟨m + i * d, hwA, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · simp [Nat.add_mul_mod_self_right]

/-- **Theorem 1 (Universal Private Non-AP Triple Theorem)**:
For every finite set `A ⊂ ℕ` with `|A| ≥ 3` that is not an arithmetic progression, and every
`u ∈ A`, there exists a 3-element subset `T ⊆ A` with `u ∈ T` that is contained in no
arithmetic progression `P ⊆ A`. -/
theorem exists_private_nonAP_triple_through {A : Finset ℕ} {u : ℕ}
    (hu : u ∈ A) (hcard : 3 ≤ A.card) (hnotAP : ¬ IsNonemptyAP A) :
    ∃ T ⊆ A, T.card = 3 ∧ u ∈ T ∧ ∀ P ⊆ A, T ⊆ P → ¬ IsNonemptyAP P := by
  have hAne : A.Nonempty := ⟨u, hu⟩
  set L := A.filter (· < u)
  set R := A.filter (u < ·)
  have hpart : A = insert u (L ∪ R) := by
    ext x
    simp only [L, R, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x u with h | rfl | h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · -- Case 1: u is an interior element of A
      set p := L.max' hL
      set q := R.min' hR
      have hpL : p ∈ L := Finset.max'_mem L hL
      have hqR : q ∈ R := Finset.min'_mem R hR
      have hpA : p ∈ A := (Finset.mem_filter.mp hpL).1
      have hpu : p < u := (Finset.mem_filter.mp hpL).2
      have hqA : q ∈ A := (Finset.mem_filter.mp hqR).1
      have huq : u < q := (Finset.mem_filter.mp hqR).2
      have hcons_pu : ∀ w ∈ A, ¬ (p < w ∧ w < u) := by
        intro w hw ⟨h1, h2⟩
        have hwL : w ∈ L := Finset.mem_filter.mpr ⟨hw, h2⟩
        have := Finset.le_max' L w hwL
        omega
      have hcons_uq : ∀ w ∈ A, ¬ (u < w ∧ w < q) := by
        intro w hw ⟨h1, h2⟩
        have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hw, h1⟩
        have := Finset.min'_le R w hwR
        omega
      by_cases hstep : u - p ≠ q - u
      · -- Subcase 1a: consecutive gaps around u differ
        refine ⟨{p, u, q}, ?_, ?_, by simp, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; omega
          · simp; omega
        · rintro P hPA hTP ⟨a, d, k, hd, _, hP⟩
          have hpP : p ∈ P := hTP (by simp)
          have huP : u ∈ P := hTP (by simp)
          have hqP : q ∈ P := hTP (by simp)
          have h1 := ap_step_eq_of_consecutive hPA hd hP hpP huP hpu hcons_pu
          have h2 := ap_step_eq_of_consecutive hPA hd hP huP hqP huq hcons_uq
          omega
      · -- Subcase 1b: u - p = q - u = d
        push_neg at hstep
        set d := u - p
        have hd : 0 < d := by omega
        by_cases hmod : ∃ z ∈ A, z % d ≠ u % d
        · rcases hmod with ⟨z, hzA, hzmod⟩
          have hzp : z ≠ p := by
            intro h; subst h
            have : u = p + d := by omega
            rw [this] at hzmod; simp [Nat.add_mod_right] at hzmod
          have hzu : z ≠ u := fun h => hzmod (h ▸ rfl)
          refine ⟨{p, u, z}, ?_, ?_, by simp, ?_⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp; exact hzu.symm
            · simp; exact ⟨by omega, hzp.symm⟩
          · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
            have hpP : p ∈ P := hTP (by simp)
            have huP : u ∈ P := hTP (by simp)
            have hzP : z ∈ P := hTP (by simp)
            have hd_eq : d = d' := ap_step_eq_of_consecutive hPA hd' hP hpP huP hpu hcons_pu
            subst hd_eq
            rw [hP] at huP hzP
            exact hzmod (ap_mem_mod_eq hzP huP)
        · push_neg at hmod
          have hmod_min : ∀ z ∈ A, z % d = A.min' hAne % d := by
            intro z hz
            rw [hmod z hz, hmod (A.min' hAne) (Finset.min'_mem A hAne)]
          rcases exists_gap_of_same_mod_not_ap hAne hd hnotAP hmod_min with
            ⟨w, hwA, hmw, hwM, hwmod⟩
          have hwu : w ≠ u := fun h => hwA (h ▸ hu)
          rcases lt_or_gt_of_ne hwu with hlt | hgt
          · -- Gap w < u: use T = {min A, u, q}
            set m := A.min' hAne
            have hmA : m ∈ A := Finset.min'_mem A hAne
            refine ⟨{m, u, q}, ?_, ?_, by simp, ?_⟩
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp; omega
              · simp; omega
            · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
              have hmP : m ∈ P := hTP (by simp)
              have huP : u ∈ P := hTP (by simp)
              have hqP : q ∈ P := hTP (by simp)
              have hd_eq : d = d' := by
                have := ap_step_eq_of_consecutive hPA hd' hP huP hqP huq hcons_uq
                omega
              subst hd_eq
              rw [hP] at hmP huP
              rcases Finset.mem_image.mp hmP with ⟨im, him, hmeq⟩
              rcases Finset.mem_image.mp huP with ⟨iu, hiu, hueq⟩
              rw [Finset.mem_range] at him hiu
              rcases exists_mul_add_of_mod_eq (le_of_lt hmw) hwmod with ⟨j, hj⟩
              have hwP : w ∈ P := by
                rw [hP]
                refine Finset.mem_image.mpr ⟨im + j, Finset.mem_range.mpr ?_, ?_⟩
                · nlinarith
                · nlinarith
              exact hwA (hPA hwP)
          · -- Gap w > u: use T = {p, u, max A}
            set M := A.max' hAne
            have hMA : M ∈ A := Finset.max'_mem A hAne
            refine ⟨{p, u, M}, ?_, ?_, by simp, ?_⟩
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp; omega
              · simp; omega
            · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
              have hpP : p ∈ P := hTP (by simp)
              have huP : u ∈ P := hTP (by simp)
              have hMP : M ∈ P := hTP (by simp)
              have hd_eq : d = d' := ap_step_eq_of_consecutive hPA hd' hP hpP huP hpu hcons_pu
              subst hd_eq
              rw [hP] at huP hMP
              rcases Finset.mem_image.mp huP with ⟨iu, hiu, hueq⟩
              rcases Finset.mem_image.mp hMP with ⟨iM, hiM, hMeq⟩
              rw [Finset.mem_range] at hiu hiM
              have hwmod_u : w % d = u % d := by
                rw [hwmod, ← hmod (A.min' hAne) (Finset.min'_mem A hAne)]
              rcases exists_mul_add_of_mod_eq (le_of_lt hgt) hwmod_u with ⟨j, hj⟩
              have hwP : w ∈ P := by
                rw [hP]
                refine Finset.mem_image.mpr ⟨iu + j, Finset.mem_range.mpr ?_, ?_⟩
                · nlinarith
                · nlinarith
              exact hwA (hPA hwP)
    · -- Case 2: R is empty, so u = max A and L has at least 2 elements
      have hR_emp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      set p := L.max' hL
      have hpL : p ∈ L := Finset.max'_mem L hL
      have hpA : p ∈ A := (Finset.mem_filter.mp hpL).1
      have hpu : p < u := (Finset.mem_filter.mp hpL).2
      have hcons_pu : ∀ w ∈ A, ¬ (p < w ∧ w < u) := by
        intro w hw ⟨h1, h2⟩
        have hwL : w ∈ L := Finset.mem_filter.mpr ⟨hw, h2⟩
        have := Finset.le_max' L w hwL
        omega
      set d := u - p
      have hd : 0 < d := by omega
      by_cases hmod : ∃ z ∈ A, z % d ≠ u % d
      · rcases hmod with ⟨z, hzA, hzmod⟩
        have hzp : z ≠ p := by
          intro h; subst h
          have : u = p + d := by omega
          rw [this] at hzmod; simp [Nat.add_mod_right] at hzmod
        have hzu : z ≠ u := fun h => hzmod (h ▸ rfl)
        refine ⟨{p, u, z}, ?_, ?_, by simp, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; exact hzu.symm
          · simp; exact ⟨by omega, hzp.symm⟩
        · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
          have hpP : p ∈ P := hTP (by simp)
          have huP : u ∈ P := hTP (by simp)
          have hzP : z ∈ P := hTP (by simp)
          have hd_eq : d = d' := ap_step_eq_of_consecutive hPA hd' hP hpP huP hpu hcons_pu
          subst hd_eq
          rw [hP] at huP hzP
          exact hzmod (ap_mem_mod_eq hzP huP)
      · push_neg at hmod
        have hmod_min : ∀ z ∈ A, z % d = A.min' hAne % d := by
          intro z hz
          rw [hmod z hz, hmod (A.min' hAne) (Finset.min'_mem A hAne)]
        rcases exists_gap_of_same_mod_not_ap hAne hd hnotAP hmod_min with
          ⟨w, hwA, hmw, hwM, hwmod⟩
        set m := A.min' hAne
        have hmA : m ∈ A := Finset.min'_mem A hAne
        have hMax_le : A.max' hAne ≤ u := by
          by_contra hgt
          push_neg at hgt
          have : A.max' hAne ∈ R := Finset.mem_filter.mpr ⟨Finset.max'_mem A hAne, hgt⟩
          rw [hR_emp] at this; simp at this
        have hwp : w < p := by
          by_contra hge
          push_neg at hge
          have hwp_ne : w ≠ p := fun h => hwA (h ▸ hpA)
          have hwmod_p : w % d = p % d := by
            rw [hwmod, ← hmod_min p hpA]
          exact not_between_add_of_mod_eq hd hwmod_p (by omega) (by omega)
        refine ⟨{m, p, u}, ?_, ?_, by simp, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; omega
          · simp; omega
        · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
          have hmP : m ∈ P := hTP (by simp)
          have hpP : p ∈ P := hTP (by simp)
          have huP : u ∈ P := hTP (by simp)
          have hd_eq : d = d' := ap_step_eq_of_consecutive hPA hd' hP hpP huP hpu hcons_pu
          subst hd_eq
          rw [hP] at hmP huP
          rcases Finset.mem_image.mp hmP with ⟨im, him, hmeq⟩
          rcases Finset.mem_image.mp huP with ⟨iu, hiu, hueq⟩
          rw [Finset.mem_range] at him hiu
          rcases exists_mul_add_of_mod_eq (le_of_lt hmw) hwmod with ⟨j, hj⟩
          have hwP : w ∈ P := by
            rw [hP]
            refine Finset.mem_image.mpr ⟨im + j, Finset.mem_range.mpr ?_, ?_⟩
            · nlinarith
            · nlinarith
          exact hwA (hPA hwP)
  · -- Case 3: L is empty, so u = min A and R has at least 2 elements
    have hL_emp : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    have hR : R.Nonempty := by
      by_contra hRe
      have hR_emp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRe
      rw [hL_emp, hR_emp, Finset.union_empty] at hpart
      have : A.card = 1 := by rw [hpart]; simp
      omega
    set q := R.min' hR
    have hqR : q ∈ R := Finset.min'_mem R hR
    have hqA : q ∈ A := (Finset.mem_filter.mp hqR).1
    have huq : u < q := (Finset.mem_filter.mp hqR).2
    have hcons_uq : ∀ w ∈ A, ¬ (u < w ∧ w < q) := by
      intro w hw ⟨h1, h2⟩
      have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hw, h1⟩
      have := Finset.min'_le R w hwR
      omega
    set d := q - u
    have hd : 0 < d := by omega
    by_cases hmod : ∃ z ∈ A, z % d ≠ u % d
    · rcases hmod with ⟨z, hzA, hzmod⟩
      have hzq : z ≠ q := by
        intro h; subst h
        have : q = u + d := by omega
        rw [this] at hzmod; simp [Nat.add_mod_right] at hzmod
      have hzu : z ≠ u := fun h => hzmod (h ▸ rfl)
      refine ⟨{u, q, z}, ?_, ?_, by simp, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; exact hzq.symm
        · simp; exact ⟨by omega, hzu.symm⟩
      · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
        have huP : u ∈ P := hTP (by simp)
        have hqP : q ∈ P := hTP (by simp)
        have hzP : z ∈ P := hTP (by simp)
        have hd_eq : d = d' := ap_step_eq_of_consecutive hPA hd' hP huP hqP huq hcons_uq
        subst hd_eq
        rw [hP] at huP hzP
        exact hzmod (ap_mem_mod_eq hzP huP)
    · push_neg at hmod
      have hmod_min : ∀ z ∈ A, z % d = A.min' hAne % d := by
        intro z hz
        rw [hmod z hz, hmod (A.min' hAne) (Finset.min'_mem A hAne)]
      rcases exists_gap_of_same_mod_not_ap hAne hd hnotAP hmod_min with
        ⟨w, hwA, hmw, hwM, hwmod⟩
      set M := A.max' hAne
      have hMA : M ∈ A := Finset.max'_mem A hAne
      have hu_le_min : u ≤ A.min' hAne := by
        by_contra hlt
        push_neg at hlt
        have : A.min' hAne ∈ L := Finset.mem_filter.mpr ⟨Finset.min'_mem A hAne, hlt⟩
        rw [hL_emp] at this; simp at this
      have hmin_eq : A.min' hAne = u := le_antisymm (Finset.min'_le A u hu) hu_le_min
      rw [hmin_eq] at hmw hwmod
      have hqw : q < w := by
        by_contra hle
        push_neg at hle
        have hwq_ne : w ≠ q := fun h => hwA (h ▸ hqA)
        exact not_between_add_of_mod_eq hd hwmod hmw (by omega)
      refine ⟨{u, q, M}, ?_, ?_, by simp, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
      · rintro P hPA hTP ⟨a, d', k, hd', _, hP⟩
        have huP : u ∈ P := hTP (by simp)
        have hqP : q ∈ P := hTP (by simp)
        have hMP : M ∈ P := hTP (by simp)
        have hd_eq : d = d' := ap_step_eq_of_consecutive hPA hd' hP huP hqP huq hcons_uq
        subst hd_eq
        rw [hP] at huP hMP
        rcases Finset.mem_image.mp huP with ⟨iu, hiu, hueq⟩
        rcases Finset.mem_image.mp hMP with ⟨iM, hiM, hMeq⟩
        rw [Finset.mem_range] at hiu hiM
        rcases exists_mul_add_of_mod_eq (le_of_lt hmw) hwmod with ⟨j, hj⟩
        have hwP : w ∈ P := by
          rw [hP]
          refine Finset.mem_image.mpr ⟨iu + j, Finset.mem_range.mpr ?_, ?_⟩
          · nlinarith
          · nlinarith
        exact hwA (hPA hwP)

/-! ### Section 3: Starred Bounds (Non-AP, `max |A| ≤ 4`, and Complement-Set) -/

lemma choose_two_decomp {N : ℕ} (hN : 1 ≤ N) :
    (N - 1) + (N - 1).choose 2 = N.choose 2 := by
  cases N with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right m]

lemma two_mul_choose_two (N : ℕ) : 2 * N.choose 2 = N * (N - 1) := by
  rw [Nat.choose_two_right]
  have hev : 2 ∣ N * (N - 1) := by
    cases N with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  exact Nat.mul_div_cancel' hev

/-- Helper: counting `{A ∈ G : A.card = 2}` for a starred family at `u ∈ range N`. -/
lemma card_star_pairs_le {N u : ℕ} {G : Finset (Finset ℕ)}
    (huN : u ∈ Finset.range N)
    (hG : ∀ A ∈ G, A ⊆ Finset.range N ∧ u ∈ A ∧ A.card = 2) :
    G.card ≤ N - 1 := by
  have hmaps : ∀ A ∈ G, A.erase u ∈ ((Finset.range N).erase u).powersetCard 1 := by
    intro A hA
    rcases hG A hA with ⟨hsub, huA, hcard⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase u hsub, by rw [Finset.card_erase_of_mem huA, hcard]⟩
  have hinj : Set.InjOn (fun A : Finset ℕ => A.erase u) (G : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    rw [← Finset.insert_erase (hG A hA).2.1, ← Finset.insert_erase (hG B hB).2.1, hEq]
  calc
    G.card ≤ (((Finset.range N).erase u).powersetCard 1).card :=
      Finset.card_le_card_of_injOn (fun A => A.erase u) hmaps hinj
    _ = ((Finset.range N).erase u).card.choose 1 := Finset.card_powersetCard _ _
    _ = N - 1 := by
      rw [Nat.choose_one_right, Finset.card_erase_of_mem huN, Finset.card_range]

/-- Helper: if `F` is starred at `u`, `{u} ∉ F`, and all sets of size `≥ 3` inject into
`((range N).erase u).powersetCard 2`, then `F.card ≤ N.choose 2`. -/
lemma star_card_le_choose_two_of_inj {N u : ℕ} {F : Finset (Finset ℕ)}
    (huN : u ∈ Finset.range N)
    (hsub : ∀ A ∈ F, A ⊆ Finset.range N)
    (hstar : ∀ A ∈ F, u ∈ A)
    (hnosingle : {u} ∉ F)
    (hge3 : (F.filter (fun A => 3 ≤ A.card)).card ≤ (N - 1).choose 2) :
    F.card ≤ N.choose 2 := by
  have hN : 1 ≤ N := by
    have := Finset.mem_range.mp huN; omega
  have hsplit : F = F.filter (fun A => A.card = 2) ∪ F.filter (fun A => 3 ≤ A.card) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hA
      have huA := hstar A hA
      have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
      have hne1 : A.card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
        have hxu : u = x := Finset.mem_singleton.mp huA
        subst hxu
        exact hnosingle hA
      by_cases hc2 : A.card = 2
      · exact Or.inl ⟨hA, hc2⟩
      · exact Or.inr ⟨hA, by omega⟩
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  have hdisj : Disjoint (F.filter (fun A => A.card = 2)) (F.filter (fun A => 3 ≤ A.card)) := by
    rw [Finset.disjoint_filter]
    intro A _ h2 h3; omega
  have hpairs : (F.filter (fun A => A.card = 2)).card ≤ N - 1 := by
    apply card_star_pairs_le huN
    intro A hA
    rw [Finset.mem_filter] at hA
    exact ⟨hsub A hA.1, hstar A hA.1, hA.2⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have := choose_two_decomp hN
  omega

/-- **Theorem 2 (`starred_no_AP4_bound`)**:
For all `N ≥ 1`, any starred well-intersecting family `F` on `Finset.range N` containing no
AP of size `≥ 4` (with unbounded non-AP sets allowed) satisfies `F.card ≤ N.choose 2`
when `{u} ∉ F`, and `F.card ≤ N.choose 2 + 1` in general. -/
theorem starred_no_AP4_bound_no_singleton {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huN : u ∈ Finset.range N)
    (hstar : ∀ A ∈ F, u ∈ A) (hnosingle : {u} ∉ F)
    (hnoAP4 : ∀ A ∈ F, 4 ≤ A.card → ¬ IsNonemptyAP A) :
    F.card ≤ N.choose 2 := by
  apply star_card_le_choose_two_of_inj huN hF.1 hstar hnosingle
  set G := F.filter (fun A => 3 ≤ A.card)
  have hex : ∀ A : Finset ℕ,
      ∃ P : Finset ℕ,
        (A ∈ G → P ∈ ((Finset.range N).erase u).powersetCard 2 ∧
          insert u P ⊆ A ∧
          (A.card = 3 → insert u P = A) ∧
          (4 ≤ A.card → ∀ Q ⊆ A, insert u P ⊆ Q → ¬ IsNonemptyAP Q)) := by
    intro A
    by_cases hA : A ∈ G
    · rw [Finset.mem_filter] at hA
      by_cases hc3 : A.card = 3
      · refine ⟨A.erase u, fun _ => ?_⟩
        refine ⟨?_, ?_, fun _ => Finset.insert_erase (hstar A hA.1), fun h4 => by omega⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase u (hF.1 A hA.1),
                 by rw [Finset.card_erase_of_mem (hstar A hA.1), hc3]⟩
        · rw [Finset.insert_erase (hstar A hA.1)]
      · have h4 : 4 ≤ A.card := by omega
        have hnotAP := hnoAP4 A hA.1 h4
        rcases exists_private_nonAP_triple_through (hstar A hA.1) hA.2 hnotAP with
          ⟨T, hTA, hTcard, huT, hTpriv⟩
        refine ⟨T.erase u, fun _ => ?_⟩
        refine ⟨?_, ?_, fun h3 => by omega, ?_⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase u (hTA.trans (hF.1 A hA.1)),
                 by rw [Finset.card_erase_of_mem huT, hTcard]⟩
        · rw [Finset.insert_erase huT]; exact hTA
        · intro _ Q hQA hTQ
          rw [Finset.insert_erase huT] at hTQ
          exact hTpriv Q hQA hTQ
    · exact ⟨∅, fun h => absurd h hA⟩
  choose ψ hψ using hex
  have hmaps : ∀ A ∈ G, ψ A ∈ ((Finset.range N).erase u).powersetCard 2 :=
    fun A hA => (hψ A hA).1
  have hinj : Set.InjOn ψ (G : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    by_contra hne
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
    have hAP_AB : IsNonemptyAP (A ∩ B) := hF.2 A hAF B hBF hne
    have hsubA : insert u (ψ A) ⊆ A := (hψ A hA).2.1
    have hsubB : insert u (ψ A) ⊆ B := hEq ▸ (hψ B hB).2.1
    have hsubAB : insert u (ψ A) ⊆ A ∩ B := Finset.subset_inter hsubA hsubB
    by_cases hA4 : 4 ≤ A.card
    · exact (hψ A hA).2.2.2 hA4 (A ∩ B) Finset.inter_subset_left hsubAB hAP_AB
    · have hA3 : A.card = 3 := by have := (Finset.mem_filter.mp hA).2; omega
      have hAeq : insert u (ψ A) = A := (hψ A hA).2.2.1 hA3
      by_cases hB4 : 4 ≤ B.card
      · have hsubAB' : insert u (ψ B) ⊆ A ∩ B := hEq ▸ hsubAB
        exact (hψ B hB).2.2.2 hB4 (A ∩ B) Finset.inter_subset_right hsubAB' hAP_AB
      · have hB3 : B.card = 3 := by have := (Finset.mem_filter.mp hB).2; omega
        have hBeq : insert u (ψ B) = B := (hψ B hB).2.2.1 hB3
        exact hne (by rw [← hAeq, ← hBeq, hEq])
  calc
    G.card ≤ (((Finset.range N).erase u).powersetCard 2).card :=
      Finset.card_le_card_of_injOn ψ hmaps hinj
    _ = ((Finset.range N).erase u).card.choose 2 := Finset.card_powersetCard _ _
    _ = (N - 1).choose 2 := by rw [Finset.card_erase_of_mem huN, Finset.card_range]

theorem starred_no_AP4_bound {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huN : u ∈ Finset.range N)
    (hstar : ∀ A ∈ F, u ∈ A)
    (hnoAP4 : ∀ A ∈ F, 4 ≤ A.card → ¬ IsNonemptyAP A) :
    F.card ≤ N.choose 2 + 1 := by
  have hF' : IsWellIntersecting N (F.erase {u}) :=
    ⟨fun A hA => hF.1 A (Finset.mem_of_mem_erase hA),
     fun A hA B hB hne => hF.2 A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB) hne⟩
  have hle := starred_no_AP4_bound_no_singleton hF' huN
    (fun A hA => hstar A (Finset.mem_of_mem_erase hA))
    (Finset.notMem_erase {u} F)
    (fun A hA h4 => hnoAP4 A (Finset.mem_of_mem_erase hA) h4)
  by_cases hs : {u} ∈ F
  · have := Finset.card_erase_of_mem hs; omega
  · rw [Finset.erase_eq_of_notMem hs] at hle; omega

/-- Helper: every 4-term AP `A` containing `u` has a canonical killed pair `{x, y} ⊆ A \ {u}`
such that `{u, x, y}` is a non-AP triple in `A`, and `{x, y}` uniquely recovers `A`. -/
lemma ap4_killed_pair {A : Finset ℕ} {u : ℕ}
    (hu : u ∈ A) (hcard : A.card = 4) (hAP : IsNonemptyAP A) :
    ∃ x y : ℕ, x < y ∧ x ≠ u ∧ y ≠ u ∧ x ∈ A ∧ y ∈ A ∧
      ¬ IsNonemptyAP ({u, x, y} : Finset ℕ) ∧
      ((u < x ∧ A = {u, x, 2 * x - u, y} ∧ y - u = 3 * (x - u)) ∨
       (x < u ∧ u < y ∧ y - u = 2 * (u - x) ∧ A = {x, u, 2 * u - x, y}) ∨
       (x < u ∧ u < y ∧ u - x = 2 * (y - u) ∧ A = {x, 2 * u - y, u, y}) ∨
       (y < u ∧ A = {x, 2 * y - u, y, u} ∧ u - x = 3 * (u - y))) := by
  rcases hAP with ⟨a, d, k, hd, _, hA⟩
  have hk : k = 4 := by
    have := congrArg Finset.card hA
    rw [hcard, ap_image_card hd] at this
    exact this.symm
  subst hk
  have hA4 : A = {a, a + d, a + 2 * d, a + 3 * d} := by
    rw [hA]
    ext w
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨3, by omega, by omega⟩
  rw [hA4] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · refine ⟨a + d, a + 3 * d, by omega, by omega, by omega, ?_, ?_, ?_, Or.inl ?_⟩
    · rw [hA4]; simp
    · rw [hA4]; simp
    · rw [isNonemptyAP_triple_iff (by omega) (by omega)]; omega
    · refine ⟨by omega, ?_, by omega⟩
      rw [hA4]; ext w; simp; omega
  · refine ⟨a, a + 3 * d, by omega, by omega, by omega, ?_, ?_, ?_, Or.inr (Or.inl ?_)⟩
    · rw [hA4]; simp
    · rw [hA4]; simp
    · have hset : ({a + d, a, a + 3 * d} : Finset ℕ) = {a, a + d, a + 3 * d} := by
        ext w; simp; tauto
      rw [hset, isNonemptyAP_triple_iff (by omega) (by omega)]; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hA4]; ext w; simp; omega
  · refine ⟨a, a + 3 * d, by omega, by omega, by omega, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
    · rw [hA4]; simp
    · rw [hA4]; simp
    · have hset : ({a + 2 * d, a, a + 3 * d} : Finset ℕ) = {a, a + 2 * d, a + 3 * d} := by
        ext w; simp; tauto
      rw [hset, isNonemptyAP_triple_iff (by omega) (by omega)]; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hA4]; ext w; simp; omega
  · refine ⟨a, a + 2 * d, by omega, by omega, by omega, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr ?_))⟩
    · rw [hA4]; simp
    · rw [hA4]; simp
    · have hset : ({a + 3 * d, a, a + 2 * d} : Finset ℕ) = {a, a + 2 * d, a + 3 * d} := by
        ext w; simp; tauto
      rw [hset, isNonemptyAP_triple_iff (by omega) (by omega)]; omega
    · refine ⟨by omega, ?_, by omega⟩
      rw [hA4]; ext w; simp; omega

lemma pair_eq_iff_of_lt {x y x' y' : ℕ} (hxy : x < y) (hxy' : x' < y')
    (heq : ({x, y} : Finset ℕ) = {x', y'}) : x = x' ∧ y = y' := by
  have hx : x ∈ ({x', y'} : Finset ℕ) := heq ▸ by simp
  have hy : y ∈ ({x', y'} : Finset ℕ) := heq ▸ by simp
  have hx' : x' ∈ ({x, y} : Finset ℕ) := heq.symm ▸ by simp
  have hy' : y' ∈ ({x, y} : Finset ℕ) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hx' hy'
  omega

/-- **Theorem 3 (`starred_max_card_le_4_bound`)**:
For all `N ≥ 1`, any starred well-intersecting family `F` on `Finset.range N` with
`∀ A ∈ F, A.card ≤ 4` (allowing both AP and non-AP 4-sets) satisfies `F.card ≤ N.choose 2`
when `{u} ∉ F`, and `F.card ≤ N.choose 2 + 1` in general. -/
theorem starred_max_card_le_4_bound_no_singleton {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huN : u ∈ Finset.range N)
    (hstar : ∀ A ∈ F, u ∈ A) (hnosingle : {u} ∉ F)
    (hmax4 : ∀ A ∈ F, A.card ≤ 4) :
    F.card ≤ N.choose 2 := by
  apply star_card_le_choose_two_of_inj huN hF.1 hstar hnosingle
  set G := F.filter (fun A => 3 ≤ A.card)
  have hex : ∀ A : Finset ℕ,
      ∃ P : Finset ℕ,
        (A ∈ G → P ∈ ((Finset.range N).erase u).powersetCard 2 ∧
          insert u P ⊆ A ∧
          (A.card = 3 → insert u P = A) ∧
          (A.card = 4 → ¬ IsNonemptyAP A → ∀ Q ⊆ A, insert u P ⊆ Q → ¬ IsNonemptyAP Q) ∧
          (A.card = 4 → IsNonemptyAP A →
            ¬ IsNonemptyAP (insert u P) ∧
            ∃ x y : ℕ, P = {x, y} ∧ x < y ∧
              ((u < x ∧ A = {u, x, 2 * x - u, y} ∧ y - u = 3 * (x - u)) ∨
               (x < u ∧ u < y ∧ y - u = 2 * (u - x) ∧ A = {x, u, 2 * u - x, y}) ∨
               (x < u ∧ u < y ∧ u - x = 2 * (y - u) ∧ A = {x, 2 * u - y, u, y}) ∨
               (y < u ∧ A = {x, 2 * y - u, y, u} ∧ u - x = 3 * (u - y))))) := by
    intro A
    by_cases hA : A ∈ G
    · rw [Finset.mem_filter] at hA
      have hc_le4 := hmax4 A hA.1
      by_cases hc3 : A.card = 3
      · refine ⟨A.erase u, fun _ => ?_⟩
        refine ⟨?_, ?_, fun _ => Finset.insert_erase (hstar A hA.1),
                fun h4 => by omega, fun h4 => by omega⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase u (hF.1 A hA.1),
                 by rw [Finset.card_erase_of_mem (hstar A hA.1), hc3]⟩
        · rw [Finset.insert_erase (hstar A hA.1)]
      · have hc4 : A.card = 4 := by omega
        by_cases hAP : IsNonemptyAP A
        · rcases ap4_killed_pair (hstar A hA.1) hc4 hAP with
            ⟨x, y, hxy, hxu, hyu, hxA, hyA, hnonAP, hcases⟩
          refine ⟨{x, y}, fun _ => ?_⟩
          refine ⟨?_, ?_, fun h3 => by omega, fun _ hnot => absurd hAP hnot, fun _ _ => ?_⟩
          · rw [Finset.mem_powersetCard]
            constructor
            · intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_erase.mpr ⟨hxu, hF.1 A hA.1 hxA⟩
              · exact Finset.mem_erase.mpr ⟨hyu, hF.1 A hA.1 hyA⟩
            · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
              simp; omega
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact hstar A hA.1
            · exact hxA
            · exact hyA
          · exact ⟨hnonAP, x, y, rfl, hxy, hcases⟩
        · rcases exists_private_nonAP_triple_through (hstar A hA.1) hA.2 hAP with
            ⟨T, hTA, hTcard, huT, hTpriv⟩
          refine ⟨T.erase u, fun _ => ?_⟩
          refine ⟨?_, ?_, fun h3 => by omega, fun _ _ Q hQA hTQ => ?_, fun _ hA' => absurd hA' hAP⟩
          · rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset_erase u (hTA.trans (hF.1 A hA.1)),
                   by rw [Finset.card_erase_of_mem huT, hTcard]⟩
          · rw [Finset.insert_erase huT]; exact hTA
          · rw [Finset.insert_erase huT] at hTQ; exact hTpriv Q hQA hTQ
    · exact ⟨∅, fun h => absurd h hA⟩
  choose ψ hψ using hex
  have hmaps : ∀ A ∈ G, ψ A ∈ ((Finset.range N).erase u).powersetCard 2 :=
    fun A hA => (hψ A hA).1
  have hinj : Set.InjOn ψ (G : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    by_contra hne
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
    have hAP_AB : IsNonemptyAP (A ∩ B) := hF.2 A hAF B hBF hne
    have hsubA : insert u (ψ A) ⊆ A := (hψ A hA).2.1
    have hsubB : insert u (ψ A) ⊆ B := hEq ▸ (hψ B hB).2.1
    have hsubAB : insert u (ψ A) ⊆ A ∩ B := Finset.subset_inter hsubA hsubB
    have hA_le4 := hmax4 A hAF
    have hB_le4 := hmax4 B hBF
    have hA_ge3 := (Finset.mem_filter.mp hA).2
    have hB_ge3 := (Finset.mem_filter.mp hB).2
    by_cases hAnap : A.card = 4 ∧ ¬ IsNonemptyAP A
    · exact (hψ A hA).2.2.2.1 hAnap.1 hAnap.2 (A ∩ B) Finset.inter_subset_left hsubAB hAP_AB
    · by_cases hBnap : B.card = 4 ∧ ¬ IsNonemptyAP B
      · exact (hψ B hB).2.2.2.1 hBnap.1 hBnap.2 (A ∩ B) Finset.inter_subset_right
          (hEq ▸ hsubAB) hAP_AB
      · by_cases hA3 : A.card = 3
        · have hAeq : insert u (ψ A) = A := (hψ A hA).2.2.1 hA3
          by_cases hB3 : B.card = 3
          · have hBeq : insert u (ψ B) = B := (hψ B hB).2.2.1 hB3
            exact hne (by rw [← hAeq, ← hBeq, hEq])
          · have hB4 : B.card = 4 := by omega
            have hBap : IsNonemptyAP B := by tauto
            have hnonAP : ¬ IsNonemptyAP (insert u (ψ B)) := ((hψ B hB).2.2.2.2 hB4 hBap).1
            have hAB_eq : A ∩ B = A := Finset.inter_eq_left.mpr (hAeq ▸ hsubB)
            rw [hAB_eq, ← hAeq, hEq] at hAP_AB
            exact hnonAP hAP_AB
        · have hA4 : A.card = 4 := by omega
          have hAap : IsNonemptyAP A := by tauto
          by_cases hB3 : B.card = 3
          · have hBeq : insert u (ψ B) = B := (hψ B hB).2.2.1 hB3
            have hnonAP : ¬ IsNonemptyAP (insert u (ψ A)) := ((hψ A hA).2.2.2.2 hA4 hAap).1
            have hAB_eq : A ∩ B = B := Finset.inter_eq_right.mpr (hBeq ▸ (hEq ▸ hsubA))
            rw [hAB_eq, ← hBeq, ← hEq] at hAP_AB
            exact hnonAP hAP_AB
          · have hB4 : B.card = 4 := by omega
            have hBap : IsNonemptyAP B := by tauto
            rcases ((hψ A hA).2.2.2.2 hA4 hAap).2 with ⟨x, y, hPA, hxy, hcasesA⟩
            rcases ((hψ B hB).2.2.2.2 hB4 hBap).2 with ⟨x', y', hPB, hxy', hcasesB⟩
            rcases pair_eq_iff_of_lt hxy hxy' (by rw [← hPA, ← hPB, hEq]) with ⟨rfl, rfl⟩
            rcases hcasesA with ⟨h1, rfl, h1r⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, rfl, h1r⟩ <;>
            rcases hcasesB with ⟨g1, rfl, g1r⟩ | ⟨g1, g2, g3, rfl⟩ | ⟨g1, g2, g3, rfl⟩ | ⟨g1, rfl, g1r⟩ <;>
            first | exact hne rfl | omega
  calc
    G.card ≤ (((Finset.range N).erase u).powersetCard 2).card :=
      Finset.card_le_card_of_injOn ψ hmaps hinj
    _ = ((Finset.range N).erase u).card.choose 2 := Finset.card_powersetCard _ _
    _ = (N - 1).choose 2 := by rw [Finset.card_erase_of_mem huN, Finset.card_range]

theorem starred_max_card_le_4_bound {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huN : u ∈ Finset.range N)
    (hstar : ∀ A ∈ F, u ∈ A) (hmax4 : ∀ A ∈ F, A.card ≤ 4) :
    F.card ≤ N.choose 2 + 1 := by
  have hF' : IsWellIntersecting N (F.erase {u}) :=
    ⟨fun A hA => hF.1 A (Finset.mem_of_mem_erase hA),
     fun A hA B hB hne => hF.2 A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB) hne⟩
  have hle := starred_max_card_le_4_bound_no_singleton hF' huN
    (fun A hA => hstar A (Finset.mem_of_mem_erase hA))
    (Finset.notMem_erase {u} F)
    (fun A hA => hmax4 A (Finset.mem_of_mem_erase hA))
  by_cases hs : {u} ∈ F
  · have := Finset.card_erase_of_mem hs; omega
  · rw [Finset.erase_eq_of_notMem hs] at hle; omega

/-- Helper: if `P` is an AP of size `≥ 4`, `u ∈ P`, and `P.erase u` is still an AP,
then `u` must be either the minimum or maximum element of `P` (endpoint). -/
lemma endpoint_of_erase_ap {P : Finset ℕ} {a d k u : ℕ}
    (hd : 0 < d) (hk : 4 ≤ k)
    (hP : P = (Finset.range k).image (fun i => a + i * d))
    (hu : u ∈ P) (her : IsNonemptyAP (P.erase u)) :
    u = a ∨ u = a + (k - 1) * d := by
  rw [hP] at hu
  rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  by_contra hmid
  push_neg at hmid
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact absurd (by simp) hmid.1
    · exact h
  have hjk : j + 1 < k := by
    by_contra hge
    have hjeq : j = k - 1 := by omega
    exact hmid.2 (by rw [hjeq])
  rcases her with ⟨a', d', k', hd', _, hPer⟩
  have hmem_er : ∀ i < k, i ≠ j → a + i * d ∈ P.erase (a + j * d) := by
    intro i hi hij
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro heq; exact hij (ap_image_inj hd heq)
    · rw [hP]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hcons_gap : ∀ w ∈ P.erase (a + j * d), ¬ (a + (j - 1) * d < w ∧ w < a + (j + 1) * d) := by
    intro w hw ⟨h1, h2⟩
    have hwne : w ≠ a + j * d := (Finset.mem_erase.mp hw).1
    have hwP : w ∈ P := (Finset.mem_erase.mp hw).2
    rw [hP] at hwP
    rcases Finset.mem_image.mp hwP with ⟨i, _, rfl⟩
    have hi1 : j - 1 < i := by nlinarith
    have hi2 : i < j + 1 := by nlinarith
    have : i = j := by omega
    exact hwne (by rw [this])
  have h2d : d' = 2 * d := by
    have h := ap_step_eq_of_consecutive (Finset.Subset.refl _) hd' hPer
      (hmem_er (j - 1) (by omega) (by omega))
      (hmem_er (j + 1) (by omega) (by omega))
      (by
        have h1 : j + 1 = (j - 1) + 2 := by omega
        rw [h1]; nlinarith)
      hcons_gap
    have h1 : a + (j + 1) * d = a + (j - 1) * d + 2 * d := by
      have : j + 1 = (j - 1) + 2 := by omega
      rw [this]; ring
    omega
  by_cases hj2 : 2 ≤ j
  · have hcons_d : ∀ w ∈ P.erase (a + j * d), ¬ (a + (j - 2) * d < w ∧ w < a + (j - 1) * d) := by
      intro w hw ⟨h1, h2⟩
      have hwP : w ∈ P := (Finset.mem_erase.mp hw).2
      rw [hP] at hwP
      rcases Finset.mem_image.mp hwP with ⟨i, _, rfl⟩
      have : j - 2 < i := by nlinarith
      have : i < j - 1 := by nlinarith
      omega
    have hd_eq := ap_step_eq_of_consecutive (Finset.Subset.refl _) hd' hPer
      (hmem_er (j - 2) (by omega) (by omega))
      (hmem_er (j - 1) (by omega) (by omega))
      (by
        have : j - 1 = (j - 2) + 1 := by omega
        rw [this]; nlinarith)
      hcons_d
    have h1 : a + (j - 1) * d = a + (j - 2) * d + d := by
      have : j - 1 = (j - 2) + 1 := by omega
      rw [this]; ring
    omega
  · have hcons_d : ∀ w ∈ P.erase (a + j * d), ¬ (a + (j + 1) * d < w ∧ w < a + (j + 2) * d) := by
      intro w hw ⟨h1, h2⟩
      have hwP : w ∈ P := (Finset.mem_erase.mp hw).2
      rw [hP] at hwP
      rcases Finset.mem_image.mp hwP with ⟨i, _, rfl⟩
      have : j + 1 < i := by nlinarith
      have : i < j + 2 := by nlinarith
      omega
    have hd_eq := ap_step_eq_of_consecutive (Finset.Subset.refl _) hd' hPer
      (hmem_er (j + 1) (by omega) (by omega))
      (hmem_er (j + 2) (by omega) (by omega))
      (by nlinarith)
      hcons_d
    have h1 : a + (j + 2) * d = a + (j + 1) * d + d := by ring
    omega

/-- **Theorem 4 (`complement_starred_bound`) — Unbounded Set Sizes**:
For all `N ≥ 1`, if `F` is a well-intersecting family on `Finset.range N` containing
the complement set `B = (Finset.range N).erase u` (with arbitrary AP and non-AP sets of
unbounded size), then `(starAt F u).card ≤ N.choose 2`. -/
theorem complement_starred_bound {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huN : u ∈ Finset.range N)
    (hcomp : (Finset.range N).erase u ∈ F) :
    (starAt F u).card ≤ N.choose 2 := by
  set B := (Finset.range N).erase u
  set Fu := starAt F u
  have hFu_sub : ∀ A ∈ Fu, A ⊆ Finset.range N :=
    fun A hA => hF.1 A (Finset.mem_filter.mp hA).1
  have hFu_star : ∀ A ∈ Fu, u ∈ A :=
    fun A hA => (Finset.mem_filter.mp hA).2
  have hnosingle : {u} ∉ Fu := by
    intro hs
    have hsF : {u} ∈ F := (Finset.mem_filter.mp hs).1
    have hne : ({u} : Finset ℕ) ≠ B := by
      intro h; have : u ∈ B := h ▸ Finset.mem_singleton_self u
      exact (Finset.mem_erase.mp this).1 rfl
    have hne_inter := (hF.2 {u} hsF B hcomp hne).nonempty
    rcases hne_inter with ⟨w, hw⟩
    rw [Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase] at hw
    exact hw.2.1 hw.1
  apply star_card_le_choose_two_of_inj huN hFu_sub hFu_star hnosingle
  set G := Fu.filter (fun A => 3 ≤ A.card)
  have hex : ∀ A : Finset ℕ,
      ∃ P : Finset ℕ,
        (A ∈ G → P ∈ ((Finset.range N).erase u).powersetCard 2 ∧
          insert u P ⊆ A ∧
          (A.card = 3 → insert u P = A) ∧
          (4 ≤ A.card → ¬ IsNonemptyAP A → ∀ Q ⊆ A, insert u P ⊆ Q → ¬ IsNonemptyAP Q) ∧
          (4 ≤ A.card → IsNonemptyAP A →
            ¬ IsNonemptyAP (insert u P) ∧
            ∃ x y : ℕ, P = {x, y} ∧ x < y ∧
              ((u < x ∧ ∃ k ≥ 4, y = u + (k - 1) * (x - u) ∧
                  A = (Finset.range k).image (fun i => u + i * (x - u))) ∨
               (y < u ∧ ∃ k ≥ 4, u = x + (k - 1) * (u - y) ∧
                  A = (Finset.range k).image (fun i => x + i * (u - y)))))) := by
    intro A
    by_cases hA : A ∈ G
    · have hAFu : A ∈ Fu := (Finset.mem_filter.mp hA).1
      have hAF : A ∈ F := (Finset.mem_filter.mp hAFu).1
      have huA : u ∈ A := (Finset.mem_filter.mp hAFu).2
      have hc3_ge : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
      by_cases hc3 : A.card = 3
      · refine ⟨A.erase u, fun _ => ?_⟩
        refine ⟨?_, ?_, fun _ => Finset.insert_erase huA,
                fun h4 => by omega, fun h4 => by omega⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase u (hF.1 A hAF),
                 by rw [Finset.card_erase_of_mem huA, hc3]⟩
        · rw [Finset.insert_erase huA]
      · have hc4 : 4 ≤ A.card := by omega
        by_cases hAP : IsNonemptyAP A
        · rcases hAP with ⟨a, d, k, hd, _, hAeq⟩
          have hk4 : 4 ≤ k := by
            have := congrArg Finset.card hAeq
            rw [ap_image_card hd] at this; omega
          have hneB : A ≠ B := by
            intro h; have : u ∈ B := h ▸ huA
            exact (Finset.mem_erase.mp this).1 rfl
          have hAB : A ∩ B = A.erase u := by
            ext w
            simp only [B, Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨hwA, hwu, _⟩; exact ⟨hwu, hwA⟩
            · rintro ⟨hwu, hwA⟩; exact ⟨hwA, hwu, hF.1 A hAF hwA⟩
          have herAP : IsNonemptyAP (A.erase u) := hAB ▸ hF.2 A hAF B hcomp hneB
          rcases endpoint_of_erase_ap hd hk4 hAeq huA herAP with rfl | rfl
          · -- Right-going AP starting at u: killed pair {u + d, u + (k - 1)*d}
            refine ⟨{u + d, u + (k - 1) * d}, fun _ => ?_⟩
            have hxA : u + d ∈ A := by
              rw [hAeq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by ring⟩
            have hyA : u + (k - 1) * d ∈ A := by
              rw [hAeq]; exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
            have h2d_lt : 2 * d < (k - 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
            have hlt : u + d < u + (k - 1) * d := by omega
            refine ⟨?_, ?_, fun h3 => by omega,
                    fun _ hnot => absurd ⟨u, d, k, hd, by omega, hAeq⟩ hnot,
                    fun _ _ => ?_⟩
            · rw [Finset.mem_powersetCard]
              constructor
              · intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_erase.mpr ⟨by omega, hF.1 A hAF hxA⟩
                · exact Finset.mem_erase.mpr ⟨by omega, hF.1 A hAF hyA⟩
              · rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; omega
            · intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact huA
              · exact hxA
              · exact hyA
            · refine ⟨?_, u + d, u + (k - 1) * d, rfl, hlt, Or.inl ?_⟩
              · rw [isNonemptyAP_triple_iff (by omega) hlt]; omega
              · refine ⟨by omega, k, hk4, by simp [Nat.add_sub_cancel_left], ?_⟩
                simp only [Nat.add_sub_cancel_left]
                exact hAeq
          · -- Left-going AP ending at a + (k - 1)*d: killed pair {a, a + (k - 2)*d}
            refine ⟨{a, a + (k - 2) * d}, fun _ => ?_⟩
            have hxA : a ∈ A := by
              rw [hAeq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by ring⟩
            have hyA : a + (k - 2) * d ∈ A := by
              rw [hAeq]; exact Finset.mem_image.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), rfl⟩
            have hpos_k2 : 0 < (k - 2) * d := Nat.mul_pos (by omega) hd
            have hlt : a < a + (k - 2) * d := by omega
            have hk_step : (k - 1) * d = (k - 2) * d + d := by
              have : k - 1 = (k - 2) + 1 := by omega
              rw [this]; ring
            have hyu : a + (k - 2) * d < a + (k - 1) * d := by omega
            have hdiff : (a + (k - 1) * d) - (a + (k - 2) * d) = d := by omega
            refine ⟨?_, ?_, fun h3 => by omega,
                    fun _ hnot => absurd ⟨a, d, k, hd, by omega, hAeq⟩ hnot,
                    fun _ _ => ?_⟩
            · rw [Finset.mem_powersetCard]
              constructor
              · intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_erase.mpr ⟨by omega, hF.1 A hAF hxA⟩
                · exact Finset.mem_erase.mpr ⟨by omega, hF.1 A hAF hyA⟩
              · rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; omega
            · intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact huA
              · exact hxA
              · exact hyA
            · refine ⟨?_, a, a + (k - 2) * d, rfl, hlt, Or.inr ?_⟩
              · have hset : ({a + (k - 1) * d, a, a + (k - 2) * d} : Finset ℕ) =
                    {a, a + (k - 2) * d, a + (k - 1) * d} := by ext w; simp; tauto
                rw [hset, isNonemptyAP_triple_iff hlt hyu]
                have hgt_mul : (k - 1) * d < (2 * (k - 2)) * d :=
                  Nat.mul_lt_mul_of_pos_right (by omega) hd
                have : (2 * (k - 2)) * d = 2 * ((k - 2) * d) := by ring
                omega
              · refine ⟨hyu, k, hk4, by rw [hdiff], ?_⟩
                rw [hdiff]; exact hAeq
        · rcases exists_private_nonAP_triple_through huA hc3_ge hAP with
            ⟨T, hTA, hTcard, huT, hTpriv⟩
          refine ⟨T.erase u, fun _ => ?_⟩
          refine ⟨?_, ?_, fun h3 => by omega, fun _ _ Q hQA hTQ => ?_, fun _ hA' => absurd hA' hAP⟩
          · rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset_erase u (hTA.trans (hF.1 A hAF)),
                   by rw [Finset.card_erase_of_mem huT, hTcard]⟩
          · rw [Finset.insert_erase huT]; exact hTA
          · rw [Finset.insert_erase huT] at hTQ; exact hTpriv Q hQA hTQ
    · exact ⟨∅, fun h => absurd h hA⟩
  choose ψ hψ using hex
  have hmaps : ∀ A ∈ G, ψ A ∈ ((Finset.range N).erase u).powersetCard 2 :=
    fun A hA => (hψ A hA).1
  have hinj : Set.InjOn ψ (G : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    by_contra hne
    have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
    have hBF : B ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
    have hAP_AB : IsNonemptyAP (A ∩ B) := hF.2 A hAF B hBF hne
    have hsubA : insert u (ψ A) ⊆ A := (hψ A hA).2.1
    have hsubB : insert u (ψ A) ⊆ B := hEq ▸ (hψ B hB).2.1
    have hsubAB : insert u (ψ A) ⊆ A ∩ B := Finset.subset_inter hsubA hsubB
    have hA_ge3 := (Finset.mem_filter.mp hA).2
    have hB_ge3 := (Finset.mem_filter.mp hB).2
    by_cases hAnap : 4 ≤ A.card ∧ ¬ IsNonemptyAP A
    · exact (hψ A hA).2.2.2.1 hAnap.1 hAnap.2 (A ∩ B) Finset.inter_subset_left hsubAB hAP_AB
    · by_cases hBnap : 4 ≤ B.card ∧ ¬ IsNonemptyAP B
      · exact (hψ B hB).2.2.2.1 hBnap.1 hBnap.2 (A ∩ B) Finset.inter_subset_right
          (hEq ▸ hsubAB) hAP_AB
      · by_cases hA3 : A.card = 3
        · have hAeq : insert u (ψ A) = A := (hψ A hA).2.2.1 hA3
          by_cases hB3 : B.card = 3
          · have hBeq : insert u (ψ B) = B := (hψ B hB).2.2.1 hB3
            exact hne (by rw [← hAeq, ← hBeq, hEq])
          · have hB4 : 4 ≤ B.card := by omega
            have hBap : IsNonemptyAP B := by tauto
            have hnonAP : ¬ IsNonemptyAP (insert u (ψ B)) := ((hψ B hB).2.2.2.2 hB4 hBap).1
            have hAB_eq : A ∩ B = A := Finset.inter_eq_left.mpr (hAeq ▸ hsubB)
            rw [hAB_eq, ← hAeq, hEq] at hAP_AB
            exact hnonAP hAP_AB
        · have hA4 : 4 ≤ A.card := by omega
          have hAap : IsNonemptyAP A := by tauto
          by_cases hB3 : B.card = 3
          · have hBeq : insert u (ψ B) = B := (hψ B hB).2.2.1 hB3
            have hnonAP : ¬ IsNonemptyAP (insert u (ψ A)) := ((hψ A hA).2.2.2.2 hA4 hAap).1
            have hAB_eq : A ∩ B = B := Finset.inter_eq_right.mpr (hBeq ▸ (hEq ▸ hsubA))
            rw [hAB_eq, ← hBeq, ← hEq] at hAP_AB
            exact hnonAP hAP_AB
          · have hB4 : 4 ≤ B.card := by omega
            have hBap : IsNonemptyAP B := by tauto
            rcases ((hψ A hA).2.2.2.2 hA4 hAap).2 with ⟨x, y, hPA, hxy, hcasesA⟩
            rcases ((hψ B hB).2.2.2.2 hB4 hBap).2 with ⟨x', y', hPB, hxy', hcasesB⟩
            rcases pair_eq_iff_of_lt hxy hxy' (by rw [← hPA, ← hPB, hEq]) with ⟨rfl, rfl⟩
            rcases hcasesA with ⟨hux, k1, hk1, hy1, rfl⟩ | ⟨hyu, k1, hk1, hu1, rfl⟩
            · rcases hcasesB with ⟨_, k2, hk2, hy2, rfl⟩ | ⟨hyu', _, _, _, _⟩
              · have hk_eq : k1 = k2 := by
                  have hdpos : 0 < x - u := by omega
                  have hmul : (k1 - 1) * (x - u) = (k2 - 1) * (x - u) := by omega
                  have := Nat.eq_of_mul_eq_mul_right hdpos hmul
                  omega
                exact hne (by rw [hk_eq])
              · omega
            · rcases hcasesB with ⟨hux', _, _, _, _⟩ | ⟨_, k2, hk2, hu2, rfl⟩
              · omega
              · have hk_eq : k1 = k2 := by
                  have hdpos : 0 < u - y := by omega
                  have hmul : (k1 - 1) * (u - y) = (k2 - 1) * (u - y) := by omega
                  have := Nat.eq_of_mul_eq_mul_right hdpos hmul
                  omega
                exact hne (by rw [hk_eq])
  calc
    G.card ≤ (((Finset.range N).erase u).powersetCard 2).card :=
      Finset.card_le_card_of_injOn ψ hmaps hinj
    _ = ((Finset.range N).erase u).card.choose 2 := Finset.card_powersetCard _ _
    _ = (N - 1).choose 2 := by rw [Finset.card_erase_of_mem huN, Finset.card_range]

/-- **Corollary (`hilton_milner_complement_bound`)**:
If `B = (Finset.range N).erase u` is the unique member of `F` missing `u`, then
`F.card ≤ N.choose 2 + 1` for all `N ≥ 1` (with unbounded set sizes). -/
theorem hilton_milner_complement_bound {N u : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huN : u ∈ Finset.range N)
    (hcomp : (Finset.range N).erase u ∈ F)
    (huniq : ∀ A ∈ F, u ∉ A → A = (Finset.range N).erase u) :
    F.card ≤ N.choose 2 + 1 := by
  have hpart : F = insert ((Finset.range N).erase u) (starAt F u) := by
    ext A
    simp only [starAt, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hA
      by_cases huA : u ∈ A
      · exact Or.inr ⟨hA, huA⟩
      · exact Or.inl (huniq A hA huA)
    · rintro (rfl | ⟨hA, _⟩)
      · exact hcomp
      · exact hA
  have hle := complement_starred_bound hF huN hcomp
  rw [hpart]
  exact (Finset.card_insert_le _ _).trans (by omega)

/-! ### Section 4: Non-Starred `max |A| ≤ 4` Linear Bound & Asymptotic Closure -/

/-- **Theorem 5 (`deg_le_linear_of_miss_le_4`)**:
In any well-intersecting family `F` on `Finset.range N` with `∀ A ∈ F, A.card ≤ 4`, if
`B ∈ F` misses `u`, then `(starAt F u).card ≤ B.card * N + 2 * B.card`. -/
theorem deg_le_linear_of_miss_le_4 {N u : ℕ} {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : IsWellIntersecting N F) (hmax4 : ∀ A ∈ F, A.card ≤ 4)
    (hBF : B ∈ F) (huB : u ∉ B) :
    (starAt F u).card ≤ B.card * N + 2 * B.card := by
  set Fu := starAt F u
  by_cases hFu_emp : Fu = ∅
  · rw [hFu_emp, Finset.card_empty]; exact Nat.zero_le _
  have hFu_ne : Fu.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFu_emp
  rcases hFu_ne with ⟨A0, hA0⟩
  have hA0F : A0 ∈ F := (Finset.mem_filter.mp hA0).1
  have huA0 : u ∈ A0 := (Finset.mem_filter.mp hA0).2
  have huN : u ∈ Finset.range N := hF.1 A0 hA0F huA0
  have hN2 : 2 ≤ N := by
    have hne : A0 ≠ B := fun h => huB (h ▸ huA0)
    rcases (hF.2 A0 hA0F B hBF hne).nonempty with ⟨z0, hz0⟩
    have hz0B : z0 ∈ B := (Finset.mem_inter.mp hz0).2
    have hz0N : z0 ∈ Finset.range N := hF.1 B hBF hz0B
    have huz0 : u ≠ z0 := fun h => huB (h ▸ hz0B)
    have hsub : ({u, z0} : Finset ℕ) ⊆ Finset.range N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({u, z0} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; exact huz0
    have hle := Finset.card_le_card hsub
    rw [h2, Finset.card_range] at hle
    exact hle
  set G2 := Fu.filter (fun A => A.card = 2)
  set G4b := Fu.filter (fun A =>
    A.card = 4 ∧ ∃ z ∈ A ∩ B, ∀ w ∈ A, w ≠ u → w ≠ z → IsNonemptyAP ({u, z, w} : Finset ℕ))
  set G34a := Fu.filter (fun A =>
    (A.card = 3) ∨
    (A.card = 4 ∧ ∀ z ∈ A ∩ B, ∃ w ∈ A, w ≠ u ∧ w ≠ z ∧ ¬ IsNonemptyAP ({u, z, w} : Finset ℕ)))
  have hcover : Fu ⊆ G2 ∪ (G34a ∪ G4b) := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have huA : u ∈ A := (Finset.mem_filter.mp hA).2
    have hneB : A ≠ B := fun h => huB (h ▸ huA)
    rcases (hF.2 A hAF B hBF hneB).nonempty with ⟨z0, hz0⟩
    have hz0A : z0 ∈ A := (Finset.mem_inter.mp hz0).1
    have hz0B : z0 ∈ B := (Finset.mem_inter.mp hz0).2
    have hne_uz0 : u ≠ z0 := fun h => huB (h ▸ hz0B)
    have hc_ge2 : 2 ≤ A.card := by
      have hsub : ({u, z0} : Finset ℕ) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc
        2 = ({u, z0} : Finset ℕ).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; exact hne_uz0
        _ ≤ A.card := Finset.card_le_card hsub
    have hc_le4 := hmax4 A hAF
    simp only [Finset.mem_union, G2, G34a, G4b, Finset.mem_filter]
    by_cases hc2 : A.card = 2
    · exact Or.inl ⟨hA, hc2⟩
    · by_cases hc3 : A.card = 3
      · exact Or.inr (Or.inl ⟨hA, Or.inl hc3⟩)
      · have hc4 : A.card = 4 := by omega
        by_cases h4b : ∃ z ∈ A ∩ B, ∀ w ∈ A, w ≠ u → w ≠ z → IsNonemptyAP ({u, z, w} : Finset ℕ)
        · exact Or.inr (Or.inr ⟨hA, hc4, h4b⟩)
        · push_neg at h4b
          exact Or.inr (Or.inl ⟨hA, Or.inr ⟨hc4, h4b⟩⟩)
  -- Bound 1: |G2| ≤ |B|
  have hG2_le : G2.card ≤ B.card := by
    have hex2 : ∀ A : Finset ℕ, ∃ z : ℕ, A ∈ G2 → z ∈ B ∧ A = {u, z} := by
      intro A
      by_cases hA : A ∈ G2
      · have hAFu : A ∈ Fu := (Finset.mem_filter.mp hA).1
        have hAF : A ∈ F := (Finset.mem_filter.mp hAFu).1
        have huA : u ∈ A := (Finset.mem_filter.mp hAFu).2
        have hc2 : A.card = 2 := (Finset.mem_filter.mp hA).2
        have hneB : A ≠ B := fun h => huB (h ▸ huA)
        rcases (hF.2 A hAF B hBF hneB).nonempty with ⟨z, hz⟩
        have hzA : z ∈ A := (Finset.mem_inter.mp hz).1
        have hzB : z ∈ B := (Finset.mem_inter.mp hz).2
        have hne_uz : u ≠ z := fun h => huB (h ▸ hzB)
        refine ⟨z, fun _ => ⟨hzB, ?_⟩⟩
        have hsub : ({u, z} : Finset ℕ) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard_eq : ({u, z} : Finset ℕ).card = A.card := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton, hc2]; simp; exact hne_uz
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · exact ⟨0, fun h => absurd h hA⟩
    choose f2 hf2 using hex2
    exact Finset.card_le_card_of_injOn f2 (fun A hA => (hf2 A hA).1)
      (fun A hA C hC hEq => by rw [(hf2 A hA).2, (hf2 C hC).2, hEq])
  -- Bound 2: |G4b| ≤ 3 * |B|
  have hG4b_le : G4b.card ≤ 3 * B.card := by
    have hsub4b : G4b ⊆ B.biUnion (fun z =>
        G4b.filter (fun A => z ∈ A ∧ ∀ w ∈ A, w ≠ u → w ≠ z → IsNonemptyAP ({u, z, w} : Finset ℕ))) := by
      intro A hA
      rcases (Finset.mem_filter.mp hA).2.2 with ⟨z, hzAB, hzap⟩
      exact Finset.mem_biUnion.mpr ⟨z, (Finset.mem_inter.mp hzAB).2,
        Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hzAB).1, hzap⟩⟩
    calc
      G4b.card ≤ (B.biUnion (fun z =>
          G4b.filter (fun A => z ∈ A ∧ ∀ w ∈ A, w ≠ u → w ≠ z → IsNonemptyAP ({u, z, w} : Finset ℕ)))).card :=
        Finset.card_le_card hsub4b
      _ ≤ ∑ z ∈ B, (G4b.filter (fun A => z ∈ A ∧ ∀ w ∈ A, w ≠ u → w ≠ z → IsNonemptyAP ({u, z, w} : Finset ℕ))).card :=
        Finset.card_biUnion_le
      _ ≤ B.card • 3 := by
        apply Finset.sum_le_card_nsmul
        intro z hzB
        apply double_ap_quad_card_le_three _ u z (fun h => huB (h ▸ hzB))
        intro A hA
        rw [Finset.mem_filter] at hA
        have hAFu : A ∈ Fu := (Finset.mem_filter.mp hA.1).1
        exact ⟨(Finset.mem_filter.mp hA.1).2.1, (Finset.mem_filter.mp hAFu).2, hA.2.1, hA.2.2⟩
      _ = 3 * B.card := by rw [smul_eq_mul, mul_comm]
  -- Bound 3: |G34a| ≤ |B| * (N - 2)
  set Tpool := B.biUnion (fun z => (((Finset.range N).erase u).erase z).image (fun w => ({z, w} : Finset ℕ)))
  have hTpool_le : Tpool.card ≤ B.card * (N - 2) := by
    calc
      Tpool.card ≤ ∑ z ∈ B, ((((Finset.range N).erase u).erase z).image (fun w => ({z, w} : Finset ℕ))).card :=
        Finset.card_biUnion_le
      _ ≤ B.card • (N - 2) := by
        apply Finset.sum_le_card_nsmul
        intro z hzB
        have hzN : z ∈ Finset.range N := hF.1 B hBF hzB
        have hzu : z ≠ u := fun h => huB (h ▸ hzB)
        have hz_er : z ∈ (Finset.range N).erase u := Finset.mem_erase.mpr ⟨hzu, hzN⟩
        calc
          ((((Finset.range N).erase u).erase z).image (fun w => ({z, w} : Finset ℕ))).card
            ≤ (((Finset.range N).erase u).erase z).card := Finset.card_image_le
          _ = N - 2 := by
            rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem huN, Finset.card_range]
      _ = B.card * (N - 2) := by rw [smul_eq_mul]
  have hex34 : ∀ A : Finset ℕ,
      ∃ P : Finset ℕ,
        A ∈ G34a → P ∈ Tpool ∧ insert u P ⊆ A ∧ (insert u P).card = 3 ∧
          (A.card = 3 → insert u P = A) ∧
          (A.card = 4 → ¬ IsNonemptyAP (insert u P)) := by
    intro A
    by_cases hA : A ∈ G34a
    · have hAFu : A ∈ Fu := (Finset.mem_filter.mp hA).1
      have hAF : A ∈ F := (Finset.mem_filter.mp hAFu).1
      have huA : u ∈ A := (Finset.mem_filter.mp hAFu).2
      have hneB : A ≠ B := fun h => huB (h ▸ huA)
      rcases (hF.2 A hAF B hBF hneB).nonempty with ⟨z, hz⟩
      have hzA : z ∈ A := (Finset.mem_inter.mp hz).1
      have hzB : z ∈ B := (Finset.mem_inter.mp hz).2
      have hzu : z ≠ u := fun h => huB (h ▸ hzB)
      rcases (Finset.mem_filter.mp hA).2 with hc3 | ⟨hc4, hnonap⟩
      · have hz_er : z ∈ A.erase u := Finset.mem_erase.mpr ⟨hzu, hzA⟩
        have hc1 : ((A.erase u).erase z).card = 1 := by
          rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem huA, hc3]
        rcases Finset.card_eq_one.mp hc1 with ⟨w, hw_eq⟩
        have hw_mem : w ∈ (A.erase u).erase z := hw_eq ▸ Finset.mem_singleton_self w
        rw [Finset.mem_erase, Finset.mem_erase] at hw_mem
        have hwz : w ≠ z := hw_mem.1
        have hwu : w ≠ u := hw_mem.2.1
        have hwA : w ∈ A := hw_mem.2.2
        have hAeq : ({u, z, w} : Finset ℕ) = A := by
          have hsub : ({u, z, w} : Finset ℕ) ⊆ A := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hc : ({u, z, w} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp; exact hwz.symm
            · simp; exact ⟨hzu.symm, hwu.symm⟩
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        refine ⟨{z, w}, fun _ => ?_⟩
        refine ⟨?_, ?_, ?_, fun _ => hAeq, fun h4 => by omega⟩
        · exact Finset.mem_biUnion.mpr ⟨z, hzB, Finset.mem_image.mpr
            ⟨w, Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, hF.1 A hAF hwA⟩⟩, rfl⟩⟩
        · rw [hAeq]
        · rw [hAeq, hc3]
      · rcases hnonap z hz with ⟨w, hwA, hwu, hwz, hnotAP⟩
        refine ⟨{z, w}, fun _ => ?_⟩
        refine ⟨?_, ?_, ?_, fun h3 => by omega, fun _ => hnotAP⟩
        · exact Finset.mem_biUnion.mpr ⟨z, hzB, Finset.mem_image.mpr
            ⟨w, Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, hF.1 A hAF hwA⟩⟩, rfl⟩⟩
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp; exact hwz.symm
          · simp; exact ⟨hzu.symm, hwu.symm⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose ψ hψ using hex34
  have hG34a_le : G34a.card ≤ Tpool.card := by
    apply Finset.card_le_card_of_injOn ψ (fun A hA => (hψ A hA).1)
    intro A hA C hC hEq
    by_contra hne
    have hAF : A ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
    have hCF : C ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
    have hAP_AC : IsNonemptyAP (A ∩ C) := hF.2 A hAF C hCF hne
    have hsubA : insert u (ψ A) ⊆ A := (hψ A hA).2.1
    have hsubC : insert u (ψ A) ⊆ C := hEq ▸ (hψ C hC).2.1
    have hsubAC : insert u (ψ A) ⊆ A ∩ C := Finset.subset_inter hsubA hsubC
    have hc3_T : (insert u (ψ A)).card = 3 := (hψ A hA).2.2.1
    rcases (Finset.mem_filter.mp hA).2 with hA3 | ⟨hA4, _⟩
    · have hAeq : insert u (ψ A) = A := (hψ A hA).2.2.2.1 hA3
      rcases (Finset.mem_filter.mp hC).2 with hC3 | ⟨hC4, _⟩
      · have hCeq : insert u (ψ C) = C := (hψ C hC).2.2.2.1 hC3
        exact hne (by rw [← hAeq, ← hCeq, hEq])
      · have hnotAP : ¬ IsNonemptyAP (insert u (ψ C)) := (hψ C hC).2.2.2.2 hC4
        have hAC : A ∩ C = A := Finset.inter_eq_left.mpr (hAeq ▸ hsubC)
        rw [hAC, ← hAeq, hEq] at hAP_AC
        exact hnotAP hAP_AC
    · have hnotAP : ¬ IsNonemptyAP (insert u (ψ A)) := (hψ A hA).2.2.2.2 hA4
      rcases (Finset.mem_filter.mp hC).2 with hC3 | ⟨hC4, _⟩
      · have hCeq : insert u (ψ C) = C := (hψ C hC).2.2.2.1 hC3
        have hAC : A ∩ C = C := Finset.inter_eq_right.mpr (hCeq ▸ (hEq ▸ hsubA))
        rw [hAC, ← hCeq, ← hEq] at hAP_AC
        exact hnotAP hAP_AC
      · have hAC_lt : (A ∩ C).card < 4 := by
          by_contra hge
          push_neg at hge
          have h1 : A ∩ C = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : A ∩ C = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hne (h1.symm.trans h2)
        have hAC_eq : insert u (ψ A) = A ∩ C := Finset.eq_of_subset_of_card_le hsubAC (by omega)
        rw [← hAC_eq] at hAP_AC
        exact hnotAP hAP_AC
  have hmul_sub : B.card * (N - 2) = B.card * N - 2 * B.card := by
    rw [Nat.mul_sub, mul_comm B.card 2]
  have h2le : 2 * B.card ≤ B.card * N := by
    have : B.card * 2 ≤ B.card * N := Nat.mul_le_mul_left B.card hN2
    linarith
  calc
    Fu.card ≤ (G2 ∪ (G34a ∪ G4b)).card := Finset.card_le_card hcover
    _ ≤ G2.card + (G34a ∪ G4b).card := Finset.card_union_le _ _
    _ ≤ G2.card + (G34a.card + G4b.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ B.card + (B.card * (N - 2) + 3 * B.card) := by omega
    _ = B.card * N + 2 * B.card := by omega

/-- **Theorem 6 (`tau2_max_card_le_4_linear_bound`)**:
Every non-starred well-intersecting family `F` on `Finset.range N` with hitting pair `{u, v}`
and `∀ A ∈ F, A.card ≤ 4` satisfies `F.card ≤ 8 * N + 16`. -/
theorem tau2_max_card_le_4_linear_bound {N u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hns : IsNonStarred F)
    (hhit : HasHittingPair F u v) (hmax4 : ∀ A ∈ F, A.card ≤ 4) :
    F.card ≤ 8 * N + 16 := by
  have hmiss_u : ∃ Bu ∈ F, u ∉ Bu := by
    by_contra hall; push_neg at hall; exact hns ⟨u, hall⟩
  have hmiss_v : ∃ Bv ∈ F, v ∉ Bv := by
    by_contra hall; push_neg at hall; exact hns ⟨v, hall⟩
  rcases hmiss_u with ⟨Bu, hBuF, huBu⟩
  rcases hmiss_v with ⟨Bv, hBvF, hvBv⟩
  have hdu := deg_le_linear_of_miss_le_4 hF hmax4 hBuF huBu
  have hdv := deg_le_linear_of_miss_le_4 hF hmax4 hBvF hvBv
  have hBu4 : Bu.card ≤ 4 := hmax4 Bu hBuF
  have hBv4 : Bv.card ≤ 4 := hmax4 Bv hBvF
  have hdu4 : (starAt F u).card ≤ 4 * N + 8 := by nlinarith
  have hdv4 : (starAt F v).card ≤ 4 * N + 8 := by nlinarith
  have hcov : F ⊆ starAt F u ∪ starAt F v := by
    intro A hA
    simp only [starAt, Finset.mem_union, Finset.mem_filter]
    rcases hhit.2 A hA with huA | hvA
    · exact Or.inl ⟨hA, huA⟩
    · exact Or.inr ⟨hA, hvA⟩
  calc
    F.card ≤ (starAt F u ∪ starAt F v).card := Finset.card_le_card hcov
    _ ≤ (starAt F u).card + (starAt F v).card := Finset.card_union_le _ _
    _ ≤ 8 * N + 16 := by omega

/-- **Corollary (`tau2_max_card_le_4_bound_N_ge_19`)**:
For all `N ≥ 19`, every non-starred well-intersecting family with `τ(F) = 2` and
`∀ A ∈ F, A.card ≤ 4` satisfies `F.card ≤ N.choose 2 + 1`. -/
theorem tau2_max_card_le_4_bound_N_ge_19 {N u v : ℕ} {F : Finset (Finset ℕ)}
    (hN : 19 ≤ N) (hF : IsWellIntersecting N F) (hns : IsNonStarred F)
    (hhit : HasHittingPair F u v) (hmax4 : ∀ A ∈ F, A.card ≤ 4) :
    F.card ≤ N.choose 2 + 1 := by
  have hlin := tau2_max_card_le_4_linear_bound hF hns hhit hmax4
  cases N with
  | zero => omega
  | succ m =>
    have h2c := two_mul_choose_two (m + 1)
    simp only [Nat.add_sub_cancel] at h2c
    have h2le : 2 * F.card ≤ 2 * ((m + 1).choose 2 + 1) := by nlinarith
    omega

/-- **Theorem 7 (`non_starred_max_card_le_4_linear_bound`)**:
For all `N ≥ 1`, every non-starred well-intersecting family `F` on `Finset.range N` with
`∀ A ∈ F, A.card ≤ 4` (for ANY hitting number `τ(F) ≥ 2`) satisfies `F.card ≤ 16 * N + 32`. -/
theorem non_starred_max_card_le_4_linear_bound {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hns : IsNonStarred F)
    (hmax4 : ∀ A ∈ F, A.card ≤ 4) :
    F.card ≤ 16 * N + 32 := by
  by_cases hle1 : F.card ≤ 1
  · omega
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  rcases hFne with ⟨B0, hB0F⟩
  have hB0_le4 : B0.card ≤ 4 := hmax4 B0 hB0F
  have hcov : F ⊆ B0.biUnion (fun u => starAt F u) := by
    intro A hA
    by_cases hAB0 : A = B0
    · subst hAB0
      have hex_other : ∃ C ∈ F, C ≠ A := by
        by_contra hall
        push_neg at hall
        have hsub : F ⊆ {A} := fun C hC => Finset.mem_singleton.mpr (hall C hC)
        have := Finset.card_le_card hsub
        simp at this
        omega
      rcases hex_other with ⟨C, hCF, hCA⟩
      rcases (hF.2 A hA C hCF hCA.symm).nonempty with ⟨u, hu⟩
      have huA : u ∈ A := (Finset.mem_inter.mp hu).1
      exact Finset.mem_biUnion.mpr ⟨u, huA, Finset.mem_filter.mpr ⟨hA, huA⟩⟩
    · rcases (hF.2 A hA B0 hB0F hAB0).nonempty with ⟨u, hu⟩
      exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).2,
        Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hu).1⟩⟩
  calc
    F.card ≤ (B0.biUnion (fun u => starAt F u)).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ B0, (starAt F u).card := Finset.card_biUnion_le
    _ ≤ B0.card • (4 * N + 8) := by
      apply Finset.sum_le_card_nsmul
      intro u _
      have hmiss : ∃ Bu ∈ F, u ∉ Bu := by
        by_contra hall; push_neg at hall; exact hns ⟨u, hall⟩
      rcases hmiss with ⟨Bu, hBuF, huBu⟩
      have hdu := deg_le_linear_of_miss_le_4 hF hmax4 hBuF huBu
      have hBu4 : Bu.card ≤ 4 := hmax4 Bu hBuF
      nlinarith
    _ = B0.card * (4 * N + 8) := by rw [smul_eq_mul]
    _ ≤ 4 * (4 * N + 8) := Nat.mul_le_mul_right _ hB0_le4
    _ = 16 * N + 32 := by ring

/-- **Corollary (`non_starred_max_card_le_4_bound_N_ge_35`)**:
For all `N ≥ 35`, every non-starred well-intersecting family `F` on `Finset.range N` with
`∀ A ∈ F, A.card ≤ 4` (for ANY hitting number `τ(F) ≥ 2`) satisfies `F.card ≤ N.choose 2 + 1`. -/
theorem non_starred_max_card_le_4_bound_N_ge_35 {N : ℕ} {F : Finset (Finset ℕ)}
    (hN : 35 ≤ N) (hF : IsWellIntersecting N F) (hns : IsNonStarred F)
    (hmax4 : ∀ A ∈ F, A.card ≤ 4) :
    F.card ≤ N.choose 2 + 1 := by
  have hlin := non_starred_max_card_le_4_linear_bound hF hns hmax4
  cases N with
  | zero => omega
  | succ m =>
    have h2c := two_mul_choose_two (m + 1)
    simp only [Nat.add_sub_cancel] at h2c
    have h2le : 2 * F.card ≤ 2 * ((m + 1).choose 2 + 1) := by nlinarith
    omega

#print axioms exists_private_nonAP_triple_through
#print axioms starred_no_AP4_bound
#print axioms starred_max_card_le_4_bound
#print axioms complement_starred_bound
#print axioms hilton_milner_complement_bound
#print axioms deg_le_linear_of_miss_le_4
#print axioms tau2_max_card_le_4_linear_bound
#print axioms tau2_max_card_le_4_bound_N_ge_19
#print axioms non_starred_max_card_le_4_linear_bound
#print axioms non_starred_max_card_le_4_bound_N_ge_35

end Erdos272W11
