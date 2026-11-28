import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #272 (`JSP-000233`): Hitting-Number Decomposition ($\tau(\mathcal{F}) = 2$ and $\tau(\mathcal{F}) \ge 3$)

Draft Lean 4 formalization of the hitting-number decomposition for well-intersecting
arithmetic-progression families on `[1, ..., N]`.
Note: Written offline without local `lean`/`lake`; verify with `lake build` and
`-DwarningAsError=true` on `davidlueng986-alt/math-open-to-closed-compute`.
-/

open Finset

namespace Erdos272Tau

/-- A finite set `S : Finset ℕ` is a nonempty arithmetic progression. -/
def IsNonemptyAP (S : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < k ∧ (0 < d ∨ k = 1) ∧
    S = (Finset.range k).image (fun i => a + i * d)

/-- `F` is a well-intersecting AP family on `{1, ..., N}` if every member is a subset of
`Icc 1 N` and every pair of distinct members intersects in a nonempty arithmetic progression. -/
def IsWellIntersecting (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.Icc 1 N) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → IsNonemptyAP (A ∩ B))

/-- Every nonempty AP is nonempty. -/
lemma IsNonemptyAP.nonempty {S : Finset ℕ} (h : IsNonemptyAP S) : S.Nonempty := by
  rcases h with ⟨a, d, k, hk, _, rfl⟩
  exact ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩⟩

/-- `T` is a hitting set (transversal) of `F` if `T` intersects every `A ∈ F`. -/
def IsHittingSet (F : Finset (Finset ℕ)) (T : Finset ℕ) : Prop :=
  ∀ A ∈ F, (T ∩ A).Nonempty

/-- `F` has hitting number at least `k` (`τ(F) ≥ k`) if no hitting set has size `< k`. -/
def TauGe (F : Finset (Finset ℕ)) (k : ℕ) : Prop :=
  ∀ T : Finset ℕ, IsHittingSet F T → k ≤ T.card

/-- `F` is starred (`τ(F) ≤ 1`) iff some element belongs to all sets in `F`. -/
def IsStarred (F : Finset (Finset ℕ)) : Prop :=
  ∃ u : ℕ, ∀ A ∈ F, u ∈ A

lemma isStarred_iff_exists_hitting_card_one (F : Finset (Finset ℕ)) :
    IsStarred F ↔ ∃ T : Finset ℕ, T.card = 1 ∧ IsHittingSet F T := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨{u}, by simp, ?_⟩
    intro A hA
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hu A hA⟩⟩
  · rintro ⟨T, hT, hhit⟩
    rcases Finset.card_eq_one.mp hT with ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    intro A hA
    rcases hhit A hA with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxT, hxA⟩
    rw [Finset.mem_singleton.mp hxT] at hxA
    exact hxA

/-- Every member of a well-intersecting family of size ≥ 2 is nonempty. -/
lemma mem_nonempty_of_wellIntersecting {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hcard : 2 ≤ F.card) {A : Finset ℕ} (hA : A ∈ F) :
    A.Nonempty := by
  have h1 : 1 < F.card := lt_of_lt_of_le (by decide) hcard
  rcases Finset.exists_ne_of_one_lt_card h1 A with ⟨B, hB, hBA⟩
  rcases (hF.2 A hA B hB hBA.symm).nonempty with ⟨x, hx⟩
  exact ⟨x, (Finset.mem_inter.mp hx).1⟩

/-- Every member `A ∈ F` of a well-intersecting family of size ≥ 2 is itself a hitting set of `F`. -/
lemma mem_isHittingSet {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hcard : 2 ≤ F.card) {A : Finset ℕ} (hA : A ∈ F) :
    IsHittingSet F A := by
  intro B hB
  by_cases hAB : A = B
  · subst hAB
    simpa [Finset.inter_self] using mem_nonempty_of_wellIntersecting hF hcard hA
  · exact (hF.2 A hA B hB hAB).nonempty

/-- **Theorem (No small sets when `τ(F) ≥ k`)**:
In any well-intersecting family `F` with `|F| ≥ 2` and `τ(F) ≥ k`, every `A ∈ F` has `|A| ≥ k`.
In particular:
- `τ(F) ≥ 2` forces `F₁ = ∅` (no singletons).
- `τ(F) ≥ 3` forces `F₁ = ∅` and `F₂ = ∅` (every set has size `≥ 3`). -/
theorem card_ge_of_tauGe {N k : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hcard : 2 ≤ F.card) (htau : TauGe F k)
    {A : Finset ℕ} (hA : A ∈ F) :
    k ≤ A.card :=
  htau A (mem_isHittingSet hF hcard hA)

theorem tau_ge2_no_singletons {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hcard : 2 ≤ F.card) (htau : TauGe F 2)
    {A : Finset ℕ} (hA : A ∈ F) :
    2 ≤ A.card :=
  card_ge_of_tauGe hF hcard htau hA

theorem tau_ge3_no_size_le2 {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hcard : 2 ≤ F.card) (htau : TauGe F 3)
    {A : Finset ℕ} (hA : A ∈ F) :
    3 ≤ A.card :=
  card_ge_of_tauGe hF hcard htau hA

/-- Partition of a `τ(F) = 2` family hit by `{u, v}` into `F_{u,~v}`, `F_{~u,v}`, `F_{u,v}`. -/
def F_u_only (F : Finset (Finset ℕ)) (u v : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∈ A ∧ v ∉ A)

def F_v_only (F : Finset (Finset ℕ)) (u v : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => v ∈ A ∧ u ∉ A)

def F_uv (F : Finset (Finset ℕ)) (u v : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∈ A ∧ v ∈ A)

def F_star (F : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∈ A)

/-- Cardinality decomposition `|F| = |F_u| + |F_{~u,v}|` when `{u, v}` hits `F`. -/
theorem card_eq_star_add_v_only {F : Finset (Finset ℕ)} {u v : ℕ}
    (hhit : IsHittingSet F {u, v}) :
    F.card = (F_star F u).card + (F_v_only F u v).card := by
  have hdisj : Disjoint (F_star F u) (F_v_only F u v) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hunion : F_star F u ∪ F_v_only F u v = F := by
    ext A
    simp only [Finset.mem_union, F_star, F_v_only, Finset.mem_filter]
    constructor
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    · intro hA
      by_cases hu : u ∈ A
      · exact Or.inl ⟨hA, hu⟩
      · right
        refine ⟨hA, ?_, hu⟩
        rcases hhit A hA with ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxuv, hxA⟩
        rcases Finset.mem_insert.mp hxuv with rfl | hxv
        · exact absurd hxA hu
        · rw [Finset.mem_singleton.mp hxv] at hxA
          exact hxA
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Theorem (`tau2_two_sets_dichotomy`)**:
In any well-intersecting family hit by `{u, v}` (`u ≠ v`), if `{u, x} ∈ F_{u,~v}` and
`{v, y} ∈ F_{~u,v}` with `x ∉ {u, v}` and `y ∉ {u, v}`, then `x = y`. -/
theorem tau2_two_sets_dichotomy {N u v x y : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (huv : u ≠ v)
    (hx : ({u, x} : Finset ℕ) ∈ F_u_only F u v)
    (hy : ({v, y} : Finset ℕ) ∈ F_v_only F u v) :
    x = y := by
  have hxF : ({u, x} : Finset ℕ) ∈ F := (Finset.mem_filter.mp hx).1
  have hyF : ({v, y} : Finset ℕ) ∈ F := (Finset.mem_filter.mp hy).1
  have hne : ({u, x} : Finset ℕ) ≠ {v, y} := by
    intro heq
    have hu_in : u ∈ ({v, y} : Finset ℕ) := heq ▸ Finset.mem_insert_self u {x}
    exact (Finset.mem_filter.mp hy).2.2 hu_in
  have hne_inter := (hF.2 _ hxF _ hyF hne).nonempty
  rcases hne_inter with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
  have hzu : z ≠ u := by
    intro rfl
    exact (Finset.mem_filter.mp hy).2.2 hz2
  have hzv : z ≠ v := by
    intro rfl
    exact (Finset.mem_filter.mp hx).2.2 hz1
  have hzx : z = x := by
    rcases Finset.mem_insert.mp hz1 with rfl | h
    · exact absurd rfl hzu
    · exact Finset.mem_singleton.mp h
  have hzy : z = y := by
    rcases Finset.mem_insert.mp hz2 with rfl | h
    · exact absurd rfl hzv
    · exact Finset.mem_singleton.mp h
  exact hzx.symm.trans hzy

/-- **Theorem (`tau2_cross_3sets_intersect`)**:
In any well-intersecting family hit by `{u, v}`, if `{u, x₁, x₂} ∈ F_{u,~v}` and
`{v, y₁, y₂} ∈ F_{~u,v}`, then `{x₁, x₂}` and `{y₁, y₂}` intersect nonemptily. -/
theorem tau2_cross_3sets_intersect {N u v x₁ x₂ y₁ y₂ : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F)
    (hx : ({u, x₁, x₂} : Finset ℕ) ∈ F_u_only F u v)
    (hy : ({v, y₁, y₂} : Finset ℕ) ∈ F_v_only F u v) :
    (({x₁, x₂} : Finset ℕ) ∩ {y₁, y₂}).Nonempty := by
  have hxF : ({u, x₁, x₂} : Finset ℕ) ∈ F := (Finset.mem_filter.mp hx).1
  have hyF : ({v, y₁, y₂} : Finset ℕ) ∈ F := (Finset.mem_filter.mp hy).1
  have hne : ({u, x₁, x₂} : Finset ℕ) ≠ {v, y₁, y₂} := by
    intro heq
    have hu_in : u ∈ ({v, y₁, y₂} : Finset ℕ) := heq ▸ Finset.mem_insert_self u {x₁, x₂}
    exact (Finset.mem_filter.mp hy).2.2 hu_in
  rcases (hF.2 _ hxF _ hyF hne).nonempty with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
  have hzu : z ≠ u := by
    intro rfl
    exact (Finset.mem_filter.mp hy).2.2 hz2
  have hzv : z ≠ v := by
    intro rfl
    exact (Finset.mem_filter.mp hx).2.2 hz1
  refine ⟨z, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rcases Finset.mem_insert.mp hz1 with rfl | h
    · exact absurd rfl hzu
    · exact h
  · rcases Finset.mem_insert.mp hz2 with rfl | h
    · exact absurd rfl hzv
    · exact h

/-- Elements of `Icc 1 N \ {u}` missed by at least one set in `F_{~u,v}`. -/
def missedByVOnly (N u v : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  ((Finset.Icc 1 N).erase u).filter (fun x => ∃ B ∈ F_v_only F u v, x ∉ B)

/-- Every `x ∈ missedByVOnly` prevents `{u, x}` from lying in `F_star F u`. -/
lemma pair_not_mem_star_of_mem_missed {N u v x : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hx : x ∈ missedByVOnly N u v F) :
    ({u, x} : Finset ℕ) ∉ F_star F u := by
  intro hmem
  have huxF : ({u, x} : Finset ℕ) ∈ F := (Finset.mem_filter.mp hmem).1
  rcases (Finset.mem_filter.mp hx).2 with ⟨B, hB, hxB⟩
  have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
  have huB : u ∉ B := (Finset.mem_filter.mp hB).2.2
  have hne : ({u, x} : Finset ℕ) ≠ B := by
    intro heq
    exact huB (heq ▸ Finset.mem_insert_self u {x})
  rcases (hF.2 _ huxF B hBF hne).nonempty with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
  rcases Finset.mem_insert.mp hz1 with rfl | hzx
  · exact huB hz2
  · exact hxB (Finset.mem_singleton.mp hzx ▸ hz2)

/-- Lower bound `|F_{~u,v}| ≤ 2 ^ |missedByVOnly|` (every set in `F_{~u,v}` is determined by
its intersection with `missedByVOnly`). -/
theorem card_v_only_le_two_pow_missed {N u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) :
    (F_v_only F u v).card ≤ 2 ^ (missedByVOnly N u v F).card := by
  have hinj : Set.InjOn (fun B => B ∩ missedByVOnly N u v F) (F_v_only F u v) := by
    intro B₁ hB₁ B₂ hB₂ heq
    ext x
    have hB₁_sub : B₁ ⊆ (Finset.Icc 1 N).erase u := by
      intro z hz
      exact Finset.mem_erase.mpr
        ⟨fun hzu => (Finset.mem_filter.mp hB₁).2.2 (hzu ▸ hz),
         hF.1 B₁ (Finset.mem_filter.mp hB₁).1 hz⟩
    have hB₂_sub : B₂ ⊆ (Finset.Icc 1 N).erase u := by
      intro z hz
      exact Finset.mem_erase.mpr
        ⟨fun hzu => (Finset.mem_filter.mp hB₂).2.2 (hzu ▸ hz),
         hF.1 B₂ (Finset.mem_filter.mp hB₂).1 hz⟩
    by_cases hxm : x ∈ missedByVOnly N u v F
    · have := Finset.ext_iff.mp heq x
      simpa [Finset.mem_inter, hxm] using this
    · by_cases hxe : x ∈ (Finset.Icc 1 N).erase u
      · have hall : ∀ B ∈ F_v_only F u v, x ∈ B := by
          intro B hB
          by_contra hxB
          exact hxm (Finset.mem_filter.mpr ⟨hxe, B, hB, hxB⟩)
        exact ⟨fun _ => hall B₂ hB₂, fun _ => hall B₁ hB₁⟩
      · exact ⟨fun h => absurd (hB₁_sub h) hxe, fun h => absurd (hB₂_sub h) hxe⟩
  have hsub : (F_v_only F u v).image (fun B => B ∩ missedByVOnly N u v F) ⊆
      (missedByVOnly N u v F).powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨B, _, rfl⟩
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  calc (F_v_only F u v).card
      = ((F_v_only F u v).image (fun B => B ∩ missedByVOnly N u v F)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (missedByVOnly N u v F).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ (missedByVOnly N u v F).card := Finset.card_powerset _

/-- Whenever `1 ≤ |F_{~u,v}| ≤ 3`, we automatically have `|F_{~u,v}| ≤ |missedByVOnly| + 1`. -/
theorem card_v_only_le_missed_add_one_of_le_three {N u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F) (hle : (F_v_only F u v).card ≤ 3) :
    (F_v_only F u v).card ≤ (missedByVOnly N u v F).card + 1 := by
  have hpow := card_v_only_le_two_pow_missed (N := N) (u := u) (v := v) hF
  set m := (missedByVOnly N u v F).card
  set k := (F_v_only F u v).card
  interval_cases k
  · omega
  · omega
  · have : m ≠ 0 := by
      intro hm
      rw [hm] at hpow
      norm_num at hpow
    omega
  · have : 2 ≤ m := by
      by_contra hm
      push_neg at hm
      interval_cases m <;> norm_num at hpow
    omega

/-- **Theorem (`tau2_small_side_szabo_bound`)**:
Direct generalization of `punctured_star_upper_bound`:
Given the starred-family upper bound with missing 2-sets (`hstar`), EVERY `τ(F) = 2` family
with `|F_{~u,v}| ≤ 3` (for ANY `B ∈ F_{~u,v}`, not just `[N] \ {u}`) satisfies
`|F| ≤ N.choose 2 + 1 + (N - 1) / 4`. -/
theorem tau2_small_side_szabo_bound {N u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsWellIntersecting N F)
    (hhit : IsHittingSet F {u, v})
    (hle3 : (F_v_only F u v).card ≤ 3)
    (hstar : (F_star F u).card + (missedByVOnly N u v F).card ≤
      N.choose 2 + (N - 1) / 4) :
    F.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  have hsplit := card_eq_star_add_v_only hhit
  have hmiss := card_v_only_le_missed_add_one_of_le_three hF hle3
  omega

end Erdos272Tau
