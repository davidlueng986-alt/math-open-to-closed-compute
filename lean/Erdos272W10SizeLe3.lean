import Mathlib

/-!
# JSP-000233 / Erdős Problem #272 — Wave 10 Complete Non-Starred Size-≤3 Closure (All `N ≥ 5`)

Formalizes the complete all-`N ≥ 5` non-starred size-≤3 closure theorem:
- `tau2_card_le_three_bound`: For all `N ≥ 5`, every non-starred intersecting family `F` on
  `Finset.range N` with a 2-transversal `{u, v}` and `1 ≤ A.card ≤ 3` satisfies `F.card ≤ 3 * N - 5`.
- `tau_ge3_three_uniform_card_le_22`: Every 3-uniform intersecting family `F` with `τ(F) ≥ 3`
  satisfies `F.card ≤ 22` (via the vertex degree bound `deg(x) ≤ 8`).
- `nonstarred_card_le_three_bound`: For all `N ≥ 5`, every non-starred intersecting family `F`
  on `Finset.range N` with `1 ≤ A.card ≤ 3` for all `A ∈ F` satisfies `F.card ≤ N.choose 2 + 1`.
-/

namespace Erdos272W10

open Finset

def PairwiseIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def IsNonStarred (F : Finset (Finset ℕ)) : Prop :=
  ∀ x : ℕ, ∃ A ∈ F, x ∉ A

def TauGeThree (F : Finset (Finset ℕ)) : Prop :=
  ∀ u v : ℕ, ∃ A ∈ F, u ∉ A ∧ v ∉ A

lemma cross_intersecting_le_two_sum {U : Finset ℕ} {G₁ G₂ : Finset (Finset ℕ)}
    (hM : 3 ≤ U.card)
    (hG₁_ne : G₁.Nonempty) (hG₂_ne : G₂.Nonempty)
    (hG₁_sub : ∀ A ∈ G₁, A ⊆ U ∧ 1 ≤ A.card ∧ A.card ≤ 2)
    (hG₂_sub : ∀ B ∈ G₂, B ⊆ U ∧ 1 ≤ B.card ∧ B.card ≤ 2)
    (hcross : ∀ A ∈ G₁, ∀ B ∈ G₂, (A ∩ B).Nonempty) :
    G₁.card + G₂.card ≤ 2 * U.card := by
  classical
  have hstar_le : ∀ (G : Finset (Finset ℕ)) (w : ℕ), w ∈ U →
      (∀ A ∈ G, A ⊆ U ∧ 1 ≤ A.card ∧ A.card ≤ 2) → (∀ A ∈ G, w ∈ A) → G.card ≤ U.card := by
    intro G w hw hG hGw
    let ψ : Finset ℕ → ℕ := fun A =>
      if h : (A.erase w).Nonempty then (A.erase w).min' h else w
    have hmaps : ∀ A ∈ G, ψ A ∈ U := by
      intro A hA; simp only [ψ]
      split_ifs with hne
      · exact (hG A hA).1 (Finset.mem_of_mem_erase (Finset.min'_mem _ hne))
      · exact hw
    have hinj : Set.InjOn ψ (G : Set (Finset ℕ)) := by
      intro A hA B hB heq
      have hwA := hGw A hA; have hwB := hGw B hB
      have hAc := (hG A hA).2.2; have hBc := (hG B hB).2.2
      have hAec : (A.erase w).card ≤ 1 := by have := Finset.card_erase_of_mem hwA; omega
      have hBec : (B.erase w).card ≤ 1 := by have := Finset.card_erase_of_mem hwB; omega
      by_cases hAne : (A.erase w).Nonempty <;> by_cases hBne : (B.erase w).Nonempty
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have hAm := Finset.min'_mem _ hAne
        have hBm := Finset.min'_mem _ hBne
        have hAeq : A.erase w = {(A.erase w).min' hAne} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hAm, fun x hx => ?_⟩
          by_contra hne
          have h2 : ({x, (A.erase w).min' hAne} : Finset ℕ).card ≤ (A.erase w).card :=
            Finset.card_le_card (by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact hx
              · exact hAm)
          rw [Finset.card_pair hne] at h2; omega
        have hBeq : B.erase w = {(B.erase w).min' hBne} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hBm, fun x hx => ?_⟩
          by_contra hne
          have h2 : ({x, (B.erase w).min' hBne} : Finset ℕ).card ≤ (B.erase w).card :=
            Finset.card_le_card (by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact hx
              · exact hBm)
          rw [Finset.card_pair hne] at h2; omega
        rw [← Finset.insert_erase hwA, ← Finset.insert_erase hwB, hAeq, hBeq, heq]
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have := Finset.min'_mem _ hAne; rw [heq] at this
        exact ((Finset.mem_erase.mp this).1 rfl).elim
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have := Finset.min'_mem _ hBne; rw [← heq] at this
        exact ((Finset.mem_erase.mp this).1 rfl).elim
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne hBne
        rw [← Finset.insert_erase hwA, ← Finset.insert_erase hwB, hAne, hBne]
    exact Finset.card_le_card_of_injOn ψ hmaps hinj
  have hhit2_le : ∀ (G : Finset (Finset ℕ)) (x y : ℕ), x ∈ U → y ∈ U → x ≠ y →
      (∀ A ∈ G, A ⊆ U ∧ 1 ≤ A.card ∧ A.card ≤ 2) →
      (∀ A ∈ G, x ∈ A ∨ y ∈ A) → G.card ≤ 2 * U.card - 1 := by
    intro G x y hx hy hxy hG hhit
    let Gx := G.filter (fun A => x ∈ A)
    let Gy := G.filter (fun A => y ∈ A ∧ x ∉ A)
    have hpart : G.card = Gx.card + Gy.card := by
      have hdisj : Disjoint Gx Gy := by
        rw [Finset.disjoint_left]; intro A h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
      have hun : Gx ∪ Gy = G := by
        ext A; simp only [Gx, Gy, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hxA : x ∈ A
          · exact Or.inl ⟨h, hxA⟩
          · exact Or.inr ⟨h, (hhit A h).resolve_left hxA, hxA⟩
      rw [← hun, Finset.card_union_of_disjoint hdisj]
    have hGx : Gx.card ≤ U.card := hstar_le Gx x hx (fun A h => hG A (Finset.mem_filter.mp h).1)
      (fun A h => (Finset.mem_filter.mp h).2)
    have hGy : Gy.card ≤ U.card - 1 := by
      let ψ : Finset ℕ → ℕ := fun A =>
        if h : (A.erase y).Nonempty then (A.erase y).min' h else y
      have hmaps : ∀ A ∈ Gy, ψ A ∈ U.erase x := by
        intro A hA
        have hAG := (Finset.mem_filter.mp hA).1
        have hxnot := (Finset.mem_filter.mp hA).2.2
        simp only [ψ]
        split_ifs with hne
        · have hm := Finset.mem_of_mem_erase (Finset.min'_mem _ hne)
          exact Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ hm), (hG A hAG).1 hm⟩
        · exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hinj : Set.InjOn ψ (Gy : Set (Finset ℕ)) := by
        intro A hA B hB heq
        have hAG := (Finset.mem_filter.mp hA).1; have hBG := (Finset.mem_filter.mp hB).1
        have hyA := (Finset.mem_filter.mp hA).2.1; have hyB := (Finset.mem_filter.mp hB).2.1
        have hAec : (A.erase y).card ≤ 1 := by
          have := (hG A hAG).2.2; have := Finset.card_erase_of_mem hyA; omega
        have hBec : (B.erase y).card ≤ 1 := by
          have := (hG B hBG).2.2; have := Finset.card_erase_of_mem hyB; omega
        by_cases hAne : (A.erase y).Nonempty <;> by_cases hBne : (B.erase y).Nonempty
        · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
          have hAm := Finset.min'_mem _ hAne
          have hBm := Finset.min'_mem _ hBne
          have hAeq : A.erase y = {(A.erase y).min' hAne} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hAm, fun z hz => ?_⟩
            by_contra hne
            have h2 : ({z, (A.erase y).min' hAne} : Finset ℕ).card ≤ (A.erase y).card :=
              Finset.card_le_card (by
                intro t ht; simp at ht; rcases ht with rfl | rfl
                · exact hz
                · exact hAm)
            rw [Finset.card_pair hne] at h2; omega
          have hBeq : B.erase y = {(B.erase y).min' hBne} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hBm, fun z hz => ?_⟩
            by_contra hne
            have h2 : ({z, (B.erase y).min' hBne} : Finset ℕ).card ≤ (B.erase y).card :=
              Finset.card_le_card (by
                intro t ht; simp at ht; rcases ht with rfl | rfl
                · exact hz
                · exact hBm)
            rw [Finset.card_pair hne] at h2; omega
          rw [← Finset.insert_erase hyA, ← Finset.insert_erase hyB, hAeq, hBeq, heq]
        · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
          have := Finset.min'_mem _ hAne; rw [heq] at this
          exact ((Finset.mem_erase.mp this).1 rfl).elim
        · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
          have := Finset.min'_mem _ hBne; rw [← heq] at this
          exact ((Finset.mem_erase.mp this).1 rfl).elim
        · rw [Finset.not_nonempty_iff_eq_empty] at hAne hBne
          rw [← Finset.insert_erase hyA, ← Finset.insert_erase hyB, hAne, hBne]
      calc Gy.card ≤ (U.erase x).card := Finset.card_le_card_of_injOn ψ hmaps hinj
        _ = U.card - 1 := Finset.card_erase_of_mem hx
    omega
  -- Case 1: G₁ has a singleton {w}
  by_cases h1 : ∃ A ∈ G₁, A.card = 1
  · rcases h1 with ⟨A₀, hA₀, hA₀c⟩
    rcases Finset.card_eq_one.mp hA₀c with ⟨w, rfl⟩
    have hwU : w ∈ U := (hG₁_sub {w} hA₀).1 (by simp)
    have hG₂_star : ∀ B ∈ G₂, w ∈ B := by
      intro B hB
      rcases hcross {w} hA₀ B hB with ⟨z, hz⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hz
      exact hz.1 ▸ hz.2
    have hG₂_le : G₂.card ≤ U.card := hstar_le G₂ w hwU hG₂_sub hG₂_star
    by_cases hG₂_card1 : G₂.card = 1
    · rcases Finset.card_eq_one.mp hG₂_card1 with ⟨B₀, hB₀eq⟩
      have hB₀ : B₀ ∈ G₂ := by rw [hB₀eq]; simp
      rcases (by have := (hG₂_sub B₀ hB₀).2; omega : B₀.card = 1 ∨ B₀.card = 2) with hc1 | hc2
      · rcases Finset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        have hvU : v ∈ U := (hG₂_sub {v} hB₀).1 (by simp)
        have hG₁_le : G₁.card ≤ U.card := hstar_le G₁ v hvU hG₁_sub (fun A hA => by
          rcases hcross A hA {v} hB₀ with ⟨z, hz⟩
          rw [Finset.mem_inter, Finset.mem_singleton] at hz; exact hz.2 ▸ hz.1)
        omega
      · rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, rfl⟩
        have hxU : x ∈ U := (hG₂_sub {x, y} hB₀).1 (by simp)
        have hyU : y ∈ U := (hG₂_sub {x, y} hB₀).1 (by simp)
        have hG₁_le : G₁.card ≤ 2 * U.card - 1 := hhit2_le G₁ x y hxU hyU hxy hG₁_sub (fun A hA => by
          rcases hcross A hA {x, y} hB₀ with ⟨z, hz⟩
          rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz.2 with rfl | rfl
          · exact Or.inl hz.1
          · exact Or.inr hz.1)
        omega
    · have hG₂_pos := Finset.Nonempty.card_pos hG₂_ne
      rcases Finset.one_lt_card.mp (by omega : 1 < G₂.card) with ⟨B₁, hB₁, B₂, hB₂, hBne⟩
      by_cases hBw : {w} ∈ G₂
      · have hG₁_le : G₁.card ≤ U.card := hstar_le G₁ w hwU hG₁_sub (fun A hA => by
          rcases hcross A hA {w} hBw with ⟨z, hz⟩
          rw [Finset.mem_inter, Finset.mem_singleton] at hz; exact hz.2 ▸ hz.1)
        omega
      · have hB₁_2 : B₁.card = 2 := by
          have := (hG₂_sub B₁ hB₁).2
          have h1 : B₁.card ≠ 1 := by
            intro hc1; rcases Finset.card_eq_one.mp hc1 with ⟨z, rfl⟩
            have : z = w := by have := hG₂_star {z} hB₁; simp at this; exact this.symm
            subst this; exact hBw hB₁
          omega
        have hB₂_2 : B₂.card = 2 := by
          have := (hG₂_sub B₂ hB₂).2
          have h1 : B₂.card ≠ 1 := by
            intro hc1; rcases Finset.card_eq_one.mp hc1 with ⟨z, rfl⟩
            have : z = w := by have := hG₂_star {z} hB₂; simp at this; exact this.symm
            subst this; exact hBw hB₂
          omega
        have hB₁e : (B₁.erase w).card = 1 := by rw [Finset.card_erase_of_mem (hG₂_star B₁ hB₁), hB₁_2]
        have hB₂e : (B₂.erase w).card = 1 := by rw [Finset.card_erase_of_mem (hG₂_star B₂ hB₂), hB₂_2]
        rcases Finset.card_eq_one.mp hB₁e with ⟨x₁, hx₁eq⟩
        rcases Finset.card_eq_one.mp hB₂e with ⟨x₂, hx₂eq⟩
        have hB₁eq : B₁ = {w, x₁} := by rw [← Finset.insert_erase (hG₂_star B₁ hB₁), hx₁eq]
        have hB₂eq : B₂ = {w, x₂} := by rw [← Finset.insert_erase (hG₂_star B₂ hB₂), hx₂eq]
        have hx₁x₂ : x₁ ≠ x₂ := fun h => hBne (by rw [hB₁eq, hB₂eq, h])
        let G₁w := G₁.filter (fun A => w ∈ A)
        have hG₁w_le : G₁w.card ≤ U.card := hstar_le G₁w w hwU
          (fun A h => hG₁_sub A (Finset.mem_filter.mp h).1) (fun A h => (Finset.mem_filter.mp h).2)
        have hG₁_sub_insert : G₁ ⊆ insert ({x₁, x₂} : Finset ℕ) G₁w := by
          intro A hA
          by_cases hwA : w ∈ A
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA, hwA⟩)
          · apply Finset.mem_insert.mpr (Or.inl ?_)
            have hx₁A : x₁ ∈ A := by
              rcases hcross A hA B₁ hB₁ with ⟨z, hz⟩
              rw [Finset.mem_inter, hB₁eq, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.2 with rfl | rfl
              · exact (hwA hz.1).elim
              · exact hz.1
            have hx₂A : x₂ ∈ A := by
              rcases hcross A hA B₂ hB₂ with ⟨z, hz⟩
              rw [Finset.mem_inter, hB₂eq, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.2 with rfl | rfl
              · exact (hwA hz.1).elim
              · exact hz.1
            have hsub : ({x₁, x₂} : Finset ℕ) ⊆ A := by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
            have hcard_eq : ({x₁, x₂} : Finset ℕ).card = A.card := by
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair hx₁x₂] at hle ⊢
              have := (hG₁_sub A hA).2.2; omega
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hG₁_le : G₁.card ≤ U.card + 1 := by
          have := Finset.card_le_card hG₁_sub_insert
          have := Finset.card_insert_le ({x₁, x₂} : Finset ℕ) G₁w
          omega
        have hG₂_le' : G₂.card ≤ U.card - 1 := by
          have hstar' : (insert ({w} : Finset ℕ) G₂).card ≤ U.card := by
            apply hstar_le (insert {w} G₂) w hwU
            · intro B hB; rw [Finset.mem_insert] at hB
              rcases hB with rfl | hB
              · exact ⟨Finset.singleton_subset_iff.mpr hwU, by simp⟩
              · exact hG₂_sub B hB
            · intro B hB; rw [Finset.mem_insert] at hB
              rcases hB with rfl | hB
              · simp
              · exact hG₂_star B hB
          simp only [Finset.card_insert_of_notMem hBw] at hstar'
          omega
        omega
  -- Case 2: G₂ has a singleton
  by_cases h2 : ∃ B ∈ G₂, B.card = 1
  · rcases h2 with ⟨B₀, hB₀, hB₀c⟩
    rcases Finset.card_eq_one.mp hB₀c with ⟨w, rfl⟩
    have hwU : w ∈ U := (hG₂_sub {w} hB₀).1 (by simp)
    have hG₁_star : ∀ A ∈ G₁, w ∈ A := by
      intro A hA
      rcases hcross A hA {w} hB₀ with ⟨z, hz⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hz
      exact hz.2 ▸ hz.1
    have hGw_not : {w} ∉ G₁ := fun h => h1 ⟨{w}, h, by simp⟩
    have hG₁_le' : G₁.card ≤ U.card - 1 := by
      have hstar' : (insert ({w} : Finset ℕ) G₁).card ≤ U.card := by
        apply hstar_le (insert {w} G₁) w hwU
        · intro A hA; rw [Finset.mem_insert] at hA
          rcases hA with rfl | hA
          · exact ⟨Finset.singleton_subset_iff.mpr hwU, by simp⟩
          · exact hG₁_sub A hA
        · intro A hA; rw [Finset.mem_insert] at hA
          rcases hA with rfl | hA
          · simp
          · exact hG₁_star A hA
      simp only [Finset.card_insert_of_notMem hGw_not] at hstar'
      omega
    by_cases hG₁_card1 : G₁.card = 1
    · rcases Finset.card_eq_one.mp hG₁_card1 with ⟨A₀, hA₀eq⟩
      have hA₀ : A₀ ∈ G₁ := by rw [hA₀eq]; simp
      have hA₀2 : A₀.card = 2 := by
        have := (hG₁_sub A₀ hA₀).2
        have : A₀.card ≠ 1 := fun hc => h1 ⟨A₀, hA₀, hc⟩
        omega
      rcases Finset.card_eq_two.mp hA₀2 with ⟨x, y, hxy, rfl⟩
      have hxU : x ∈ U := (hG₁_sub {x, y} hA₀).1 (by simp)
      have hyU : y ∈ U := (hG₁_sub {x, y} hA₀).1 (by simp)
      have hG₂_le : G₂.card ≤ 2 * U.card - 1 := hhit2_le G₂ x y hxU hyU hxy hG₂_sub (fun B hB => by
        rcases hcross {x, y} hA₀ B hB with ⟨z, hz⟩
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · exact Or.inl hz.2
        · exact Or.inr hz.2)
      omega
    · have hG₁_ge2 : 1 < G₁.card := by
        have := Finset.Nonempty.card_pos hG₁_ne; omega
      rcases Finset.one_lt_card.mp hG₁_ge2 with ⟨A₁, hA₁, A₂, hA₂, hAne⟩
      have hA₁_2 : A₁.card = 2 := by
        have := (hG₁_sub A₁ hA₁).2; have : A₁.card ≠ 1 := fun hc => h1 ⟨A₁, hA₁, hc⟩; omega
      have hA₂_2 : A₂.card = 2 := by
        have := (hG₁_sub A₂ hA₂).2; have : A₂.card ≠ 1 := fun hc => h1 ⟨A₂, hA₂, hc⟩; omega
      have hA₁e : (A₁.erase w).card = 1 := by rw [Finset.card_erase_of_mem (hG₁_star A₁ hA₁), hA₁_2]
      have hA₂e : (A₂.erase w).card = 1 := by rw [Finset.card_erase_of_mem (hG₁_star A₂ hA₂), hA₂_2]
      rcases Finset.card_eq_one.mp hA₁e with ⟨x₁, hx₁eq⟩
      rcases Finset.card_eq_one.mp hA₂e with ⟨x₂, hx₂eq⟩
      have hA₁eq : A₁ = {w, x₁} := by rw [← Finset.insert_erase (hG₁_star A₁ hA₁), hx₁eq]
      have hA₂eq : A₂ = {w, x₂} := by rw [← Finset.insert_erase (hG₁_star A₂ hA₂), hx₂eq]
      have hx₁x₂ : x₁ ≠ x₂ := fun h => hAne (by rw [hA₁eq, hA₂eq, h])
      let G₂w := G₂.filter (fun B => w ∈ B)
      have hG₂w_le : G₂w.card ≤ U.card := hstar_le G₂w w hwU
        (fun B h => hG₂_sub B (Finset.mem_filter.mp h).1) (fun B h => (Finset.mem_filter.mp h).2)
      have hG₂_sub_insert : G₂ ⊆ insert ({x₁, x₂} : Finset ℕ) G₂w := by
        intro B hB
        by_cases hwB : w ∈ B
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hB, hwB⟩)
        · apply Finset.mem_insert.mpr (Or.inl ?_)
          have hx₁B : x₁ ∈ B := by
            rcases hcross A₁ hA₁ B hB with ⟨z, hz⟩
            rw [Finset.mem_inter, hA₁eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.1 with rfl | rfl
            · exact (hwB hz.2).elim
            · exact hz.2
          have hx₂B : x₂ ∈ B := by
            rcases hcross A₂ hA₂ B hB with ⟨z, hz⟩
            rw [Finset.mem_inter, hA₂eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.1 with rfl | rfl
            · exact (hwB hz.2).elim
            · exact hz.2
          have hsub : ({x₁, x₂} : Finset ℕ) ⊆ B := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have hcard_eq : ({x₁, x₂} : Finset ℕ).card = B.card := by
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hx₁x₂] at hle ⊢
            have := (hG₂_sub B hB).2.2; omega
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hG₂_le : G₂.card ≤ U.card + 1 := by
        have := Finset.card_le_card hG₂_sub_insert
        have := Finset.card_insert_le ({x₁, x₂} : Finset ℕ) G₂w
        omega
      omega
  -- Case 3: Neither G₁ nor G₂ has a singleton
  have hG₁_all2 : ∀ A ∈ G₁, A.card = 2 := by
    intro A hA; have := (hG₁_sub A hA).2; have : A.card ≠ 1 := fun hc => h1 ⟨A, hA, hc⟩; omega
  have hG₂_all2 : ∀ B ∈ G₂, B.card = 2 := by
    intro B hB; have := (hG₂_sub B hB).2; have : B.card ≠ 1 := fun hc => h2 ⟨B, hB, hc⟩; omega
  by_cases hG₂_1 : G₂.card = 1
  · rcases Finset.card_eq_one.mp hG₂_1 with ⟨B₀, hB₀eq⟩
    have hB₀ : B₀ ∈ G₂ := by rw [hB₀eq]; simp
    rcases Finset.card_eq_two.mp (hG₂_all2 B₀ hB₀) with ⟨x, y, hxy, rfl⟩
    have hxU : x ∈ U := (hG₂_sub {x, y} hB₀).1 (by simp)
    have hyU : y ∈ U := (hG₂_sub {x, y} hB₀).1 (by simp)
    have hG₁_le : G₁.card ≤ 2 * U.card - 1 := hhit2_le G₁ x y hxU hyU hxy hG₁_sub (fun A hA => by
      rcases hcross A hA {x, y} hB₀ with ⟨z, hz⟩
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact Or.inl hz.1
      · exact Or.inr hz.1)
    omega
  by_cases hG₁_1 : G₁.card = 1
  · rcases Finset.card_eq_one.mp hG₁_1 with ⟨A₀, hA₀eq⟩
    have hA₀ : A₀ ∈ G₁ := by rw [hA₀eq]; simp
    rcases Finset.card_eq_two.mp (hG₁_all2 A₀ hA₀) with ⟨x, y, hxy, rfl⟩
    have hxU : x ∈ U := (hG₁_sub {x, y} hA₀).1 (by simp)
    have hyU : y ∈ U := (hG₁_sub {x, y} hA₀).1 (by simp)
    have hG₂_le : G₂.card ≤ 2 * U.card - 1 := hhit2_le G₂ x y hxU hyU hxy hG₂_sub (fun B hB => by
      rcases hcross {x, y} hA₀ B hB with ⟨z, hz⟩
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl
      · exact Or.inl hz.2
      · exact Or.inr hz.2)
    omega
  have hG₁_ge2 : 1 < G₁.card := by have := Finset.Nonempty.card_pos hG₁_ne; omega
  have hG₂_ge2 : 1 < G₂.card := by have := Finset.Nonempty.card_pos hG₂_ne; omega
  have hle_U : ∀ (G H : Finset (Finset ℕ)), 1 < G.card →
      (∀ A ∈ G, A ⊆ U ∧ A.card = 2) → (∀ B ∈ H, B ⊆ U ∧ 1 ≤ B.card ∧ B.card ≤ 2 ∧ B.card = 2) →
      (∀ A ∈ G, ∀ B ∈ H, (A ∩ B).Nonempty) → H.card ≤ max 4 U.card := by
    intro G H hG2 hG hH hcr
    rcases Finset.one_lt_card.mp hG2 with ⟨A₁, hA₁, A₂, hA₂, hAne⟩
    by_cases hdisj : Disjoint A₁ A₂
    · rcases Finset.card_eq_two.mp (hG A₁ hA₁).2 with ⟨a₁, a₂, _, rfl⟩
      rcases Finset.card_eq_two.mp (hG A₂ hA₂).2 with ⟨b₁, b₂, _, rfl⟩
      have hH_sub : H ⊆ ({({a₁, b₁} : Finset ℕ), {a₁, b₂}, {a₂, b₁}, {a₂, b₂}} : Finset (Finset ℕ)) := by
        intro B hB
        rcases hcr {a₁, a₂} hA₁ B hB with ⟨x, hx⟩
        rcases hcr {b₁, b₂} hA₂ B hB with ⟨y, hy⟩
        rw [Finset.mem_inter] at hx hy
        have hxy : x ≠ y := fun h =>
          Finset.disjoint_left.mp hdisj hx.1 (h ▸ hy.1)
        have hsub : ({x, y} : Finset ℕ) ⊆ B := by
          intro z hz; simp at hz; rcases hz with rfl | rfl
          · exact hx.2
          · exact hy.2
        have hBeq : B = {x, y} := by
          have := (hH B hB).2.2.2
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; omega)).symm
        rw [hBeq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl <;> simp
      have h4 : ({({a₁, b₁} : Finset ℕ), {a₁, b₂}, {a₂, b₁}, {a₂, b₂}} : Finset (Finset ℕ)).card ≤ 4 := by
        calc _ ≤ 1 + ({({a₁, b₂} : Finset ℕ), {a₂, b₁}, {a₂, b₂}} : Finset (Finset ℕ)).card := by
              have := Finset.card_insert_le ({a₁, b₁} : Finset ℕ) {{a₁, b₂}, {a₂, b₁}, {a₂, b₂}}; omega
          _ ≤ 1 + (1 + ({({a₂, b₁} : Finset ℕ), {a₂, b₂}} : Finset (Finset ℕ)).card) := by
              have := Finset.card_insert_le ({a₁, b₂} : Finset ℕ) {{a₂, b₁}, {a₂, b₂}}; omega
          _ ≤ 1 + (1 + (1 + ({({a₂, b₂} : Finset ℕ)} : Finset (Finset ℕ)).card)) := by
              have := Finset.card_insert_le ({a₂, b₁} : Finset ℕ) {{a₂, b₂}}; omega
          _ = 4 := by simp
      exact le_trans (le_trans (Finset.card_le_card hH_sub) h4) (le_max_left _ _)
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨w, hw₁, hw₂⟩
      have hwU : w ∈ U := (hG A₁ hA₁).1 hw₁
      have hA₁e : (A₁.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw₁, (hG A₁ hA₁).2]
      have hA₂e : (A₂.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw₂, (hG A₂ hA₂).2]
      rcases Finset.card_eq_one.mp hA₁e with ⟨x₁, hx₁eq⟩
      rcases Finset.card_eq_one.mp hA₂e with ⟨x₂, hx₂eq⟩
      have hA₁eq : A₁ = {w, x₁} := by rw [← Finset.insert_erase hw₁, hx₁eq]
      have hA₂eq : A₂ = {w, x₂} := by rw [← Finset.insert_erase hw₂, hx₂eq]
      have hx₁x₂ : x₁ ≠ x₂ := fun h => hAne (by rw [hA₁eq, hA₂eq, h])
      let Hw := H.filter (fun B => w ∈ B)
      have hGw_not : {w} ∉ Hw := fun h => by
        have := (hH {w} (Finset.mem_filter.mp h).1).2.2.2; simp at this
      have hHw_le : Hw.card ≤ U.card - 1 := by
        have hstar' : (insert ({w} : Finset ℕ) Hw).card ≤ U.card := by
          apply hstar_le (insert {w} Hw) w hwU
          · intro B hB; rw [Finset.mem_insert] at hB
            rcases hB with rfl | hB
            · exact ⟨Finset.singleton_subset_iff.mpr hwU, by simp⟩
            · have := hH B (Finset.mem_filter.mp hB).1; exact ⟨this.1, this.2.1, this.2.2.1⟩
          · intro B hB; rw [Finset.mem_insert] at hB
            rcases hB with rfl | hB
            · simp
            · exact (Finset.mem_filter.mp hB).2
        simp only [Finset.card_insert_of_notMem hGw_not] at hstar'
        omega
      have hH_sub_insert : H ⊆ insert ({x₁, x₂} : Finset ℕ) Hw := by
        intro B hB
        by_cases hwB : w ∈ B
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hB, hwB⟩)
        · apply Finset.mem_insert.mpr (Or.inl ?_)
          have hx₁B : x₁ ∈ B := by
            rcases hcr A₁ hA₁ B hB with ⟨z, hz⟩
            rw [Finset.mem_inter, hA₁eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.1 with rfl | rfl
            · exact (hwB hz.2).elim
            · exact hz.2
          have hx₂B : x₂ ∈ B := by
            rcases hcr A₂ hA₂ B hB with ⟨z, hz⟩
            rw [Finset.mem_inter, hA₂eq, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz.1 with rfl | rfl
            · exact (hwB hz.2).elim
            · exact hz.2
          have hsub : ({x₁, x₂} : Finset ℕ) ⊆ B := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have := (hH B hB).2.2.2
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hx₁x₂]; omega)).symm
      have hH_le : H.card ≤ U.card := by
        have := Finset.card_le_card hH_sub_insert
        have := Finset.card_insert_le ({x₁, x₂} : Finset ℕ) Hw
        omega
      exact le_trans hH_le (le_max_right _ _)
  by_cases hM3 : U.card = 3
  · have hG₁_3 : G₁.card ≤ 3 := by
      have hsub : G₁ ⊆ U.powersetCard 2 := fun A hA =>
        Finset.mem_powersetCard.mpr ⟨(hG₁_sub A hA).1, hG₁_all2 A hA⟩
      calc G₁.card ≤ (U.powersetCard 2).card := Finset.card_le_card hsub
        _ = 3 := by rw [Finset.card_powersetCard, hM3]; decide
    have hG₂_3 : G₂.card ≤ 3 := by
      have hsub : G₂ ⊆ U.powersetCard 2 := fun B hB =>
        Finset.mem_powersetCard.mpr ⟨(hG₂_sub B hB).1, hG₂_all2 B hB⟩
      calc G₂.card ≤ (U.powersetCard 2).card := Finset.card_le_card hsub
        _ = 3 := by rw [Finset.card_powersetCard, hM3]; decide
    omega
  · have hM4 : 4 ≤ U.card := by omega
    have hG₂_le := hle_U G₁ G₂ hG₁_ge2
      (fun A hA => ⟨(hG₁_sub A hA).1, hG₁_all2 A hA⟩)
      (fun B hB => ⟨(hG₂_sub B hB).1, (hG₂_sub B hB).2.1, (hG₂_sub B hB).2.2, hG₂_all2 B hB⟩)
      hcross
    have hG₁_le := hle_U G₂ G₁ hG₂_ge2
      (fun B hB => ⟨(hG₂_sub B hB).1, hG₂_all2 B hB⟩)
      (fun A hA => ⟨(hG₁_sub A hA).1, (hG₁_sub A hA).2.1, (hG₁_sub A hA).2.2, hG₁_all2 A hA⟩)
      (fun B hB A hA => by rw [Finset.inter_comm]; exact hcross A hA B hB)
    omega

theorem tau2_card_le_three_bound (N : ℕ) (hN : 5 ≤ N) (F : Finset (Finset ℕ))
    (hsub : ∀ A ∈ F, A ⊆ Finset.range N ∧ 1 ≤ A.card ∧ A.card ≤ 3)
    (hint : PairwiseIntersecting F) (hns : IsNonStarred F)
    (u v : ℕ) (huv : u ≠ v) (huN : u < N) (hvN : v < N)
    (htrans : ∀ A ∈ F, u ∈ A ∨ v ∈ A) :
    F.card ≤ 3 * N - 5 := by
  classical
  let F_uv := F.filter (fun A => u ∈ A ∧ v ∈ A)
  let F_u := F.filter (fun A => u ∈ A ∧ v ∉ A)
  let F_v := F.filter (fun A => u ∉ A ∧ v ∈ A)
  have hpart : F.card = F_uv.card + F_u.card + F_v.card := by
    have hd1 : Disjoint F_uv F_u := by
      rw [Finset.disjoint_left]; intro A h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hd2 : Disjoint (F_uv ∪ F_u) F_v := by
      rw [Finset.disjoint_left]; intro A h1 h2
      rw [Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hun : F_uv ∪ F_u ∪ F_v = F := by
      ext A; simp only [F_uv, F_u, F_v, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · exact Or.inl (Or.inl ⟨h, huA, hvA⟩)
        · exact Or.inl (Or.inr ⟨h, huA, hvA⟩)
        · exact Or.inr ⟨h, huA, hvA⟩
        · exact (htrans A h).elim huA hvA
    rw [← hun, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  let U := ((Finset.range N).erase u).erase v
  have hU_card : U.card = N - 2 := by
    have hv_mem : v ∈ (Finset.range N).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_range.mpr hvN⟩
    rw [Finset.card_erase_of_mem hv_mem,
      Finset.card_erase_of_mem (Finset.mem_range.mpr huN), Finset.card_range]
  have hFuv_le : F_uv.card ≤ N - 1 := by
    let ψ : Finset ℕ → ℕ := fun A =>
      if h : ((A.erase u).erase v).Nonempty then ((A.erase u).erase v).min' h else u
    have hmaps : ∀ A ∈ F_uv, ψ A ∈ (Finset.range N).erase v := by
      intro A hA
      have hAF := (Finset.mem_filter.mp hA).1
      simp only [ψ]
      split_ifs with hne
      · have hm := Finset.min'_mem _ hne
        have hnev : ((A.erase u).erase v).min' hne ≠ v := (Finset.mem_erase.mp hm).1
        have hmA : ((A.erase u).erase v).min' hne ∈ A :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
        exact Finset.mem_erase.mpr ⟨hnev, (hsub A hAF).1 hmA⟩
      · exact Finset.mem_erase.mpr ⟨huv, Finset.mem_range.mpr huN⟩
    have hinj : Set.InjOn ψ (F_uv : Set (Finset ℕ)) := by
      intro A hA B hB heq
      have hAF := (Finset.mem_filter.mp hA).1; have hBF := (Finset.mem_filter.mp hB).1
      have ⟨huA, hvA⟩ := (Finset.mem_filter.mp hA).2
      have ⟨huB, hvB⟩ := (Finset.mem_filter.mp hB).2
      have hvAe : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvA⟩
      have hvBe : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvB⟩
      have hAec : ((A.erase u).erase v).card ≤ 1 := by
        have := (hsub A hAF).2.2
        have := Finset.card_erase_of_mem huA
        have := Finset.card_erase_of_mem hvAe; omega
      have hBec : ((B.erase u).erase v).card ≤ 1 := by
        have := (hsub B hBF).2.2
        have := Finset.card_erase_of_mem huB
        have := Finset.card_erase_of_mem hvBe; omega
      by_cases hAne : ((A.erase u).erase v).Nonempty <;> by_cases hBne : ((B.erase u).erase v).Nonempty
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have hAm := Finset.min'_mem _ hAne
        have hBm := Finset.min'_mem _ hBne
        have hAeq : (A.erase u).erase v = {((A.erase u).erase v).min' hAne} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hAm, fun z hz => ?_⟩
          by_contra hne
          have h2 : ({z, ((A.erase u).erase v).min' hAne} : Finset ℕ).card ≤ ((A.erase u).erase v).card :=
            Finset.card_le_card (by
              intro t ht; simp at ht; rcases ht with rfl | rfl
              · exact hz
              · exact hAm)
          rw [Finset.card_pair hne] at h2; omega
        have hBeq : (B.erase u).erase v = {((B.erase u).erase v).min' hBne} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hBm, fun z hz => ?_⟩
          by_contra hne
          have h2 : ({z, ((B.erase u).erase v).min' hBne} : Finset ℕ).card ≤ ((B.erase u).erase v).card :=
            Finset.card_le_card (by
              intro t ht; simp at ht; rcases ht with rfl | rfl
              · exact hz
              · exact hBm)
          rw [Finset.card_pair hne] at h2; omega
        have hA1 : A = insert u (insert v ((A.erase u).erase v)) := by
          rw [Finset.insert_erase hvAe, Finset.insert_erase huA]
        have hB1 : B = insert u (insert v ((B.erase u).erase v)) := by
          rw [Finset.insert_erase hvBe, Finset.insert_erase huB]
        rw [hA1, hB1, hAeq, hBeq, heq]
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have := Finset.min'_mem _ hAne; rw [heq] at this
        exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl).elim
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have := Finset.min'_mem _ hBne; rw [← heq] at this
        exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl).elim
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne hBne
        have hA1 : A = insert u (insert v ((A.erase u).erase v)) := by
          rw [Finset.insert_erase hvAe, Finset.insert_erase huA]
        have hB1 : B = insert u (insert v ((B.erase u).erase v)) := by
          rw [Finset.insert_erase hvBe, Finset.insert_erase huB]
        rw [hA1, hB1, hAne, hBne]
    calc F_uv.card ≤ ((Finset.range N).erase v).card := Finset.card_le_card_of_injOn ψ hmaps hinj
      _ = N - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hvN), Finset.card_range]
  have hFu_ne : F_u.Nonempty := by
    rcases hns v with ⟨A, hAF, hvnot⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨hAF, (htrans A hAF).resolve_right hvnot, hvnot⟩⟩
  have hFv_ne : F_v.Nonempty := by
    rcases hns u with ⟨B, hBF, hunot⟩
    exact ⟨B, Finset.mem_filter.mpr ⟨hBF, hunot, (htrans B hBF).resolve_left hunot⟩⟩
  let G₁ := F_u.image (fun A => A.erase u)
  let G₂ := F_v.image (fun B => B.erase v)
  have hG₁_card : G₁.card = F_u.card := by
    apply Finset.card_image_of_injOn
    intro A hA C hC heq
    dsimp only at heq
    have huA := (Finset.mem_filter.mp hA).2.1
    have huC := (Finset.mem_filter.mp hC).2.1
    rw [← Finset.insert_erase huA, ← Finset.insert_erase huC, heq]
  have hG₂_card : G₂.card = F_v.card := by
    apply Finset.card_image_of_injOn
    intro A hA C hC heq
    dsimp only at heq
    have hvA := (Finset.mem_filter.mp hA).2.2
    have hvC := (Finset.mem_filter.mp hC).2.2
    rw [← Finset.insert_erase hvA, ← Finset.insert_erase hvC, heq]
  have hG₁_sub : ∀ A' ∈ G₁, A' ⊆ U ∧ 1 ≤ A'.card ∧ A'.card ≤ 2 := by
    intro A' hA'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    have hAF := (Finset.mem_filter.mp hA).1
    have ⟨huA, hvA⟩ := (Finset.mem_filter.mp hA).2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxu := (Finset.mem_erase.mp hx).1
      have hxA := (Finset.mem_erase.mp hx).2
      have hxv : x ≠ v := fun h => hvA (h ▸ hxA)
      exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, (hsub A hAF).1 hxA⟩⟩
    · rcases hFv_ne with ⟨B, hB⟩
      rcases hint A hAF B (Finset.mem_filter.mp hB).1 with ⟨z, hz⟩
      rw [Finset.mem_inter] at hz
      have hzu : z ≠ u := fun h => (Finset.mem_filter.mp hB).2.1 (h ▸ hz.2)
      exact Finset.Nonempty.card_pos ⟨z, Finset.mem_erase.mpr ⟨hzu, hz.1⟩⟩
    · have := (hsub A hAF).2.2; have := Finset.card_erase_of_mem huA; omega
  have hG₂_sub : ∀ B' ∈ G₂, B' ⊆ U ∧ 1 ≤ B'.card ∧ B'.card ≤ 2 := by
    intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    have hBF := (Finset.mem_filter.mp hB).1
    have ⟨huB, hvB⟩ := (Finset.mem_filter.mp hB).2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxv := (Finset.mem_erase.mp hx).1
      have hxB := (Finset.mem_erase.mp hx).2
      have hxu : x ≠ u := fun h => huB (h ▸ hxB)
      exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, (hsub B hBF).1 hxB⟩⟩
    · rcases hFu_ne with ⟨A, hA⟩
      rcases hint A (Finset.mem_filter.mp hA).1 B hBF with ⟨z, hz⟩
      rw [Finset.mem_inter] at hz
      have hzv : z ≠ v := fun h => (Finset.mem_filter.mp hA).2.2 (h ▸ hz.1)
      exact Finset.Nonempty.card_pos ⟨z, Finset.mem_erase.mpr ⟨hzv, hz.2⟩⟩
    · have := (hsub B hBF).2.2; have := Finset.card_erase_of_mem hvB; omega
  have hcross : ∀ A' ∈ G₁, ∀ B' ∈ G₂, (A' ∩ B').Nonempty := by
    intro A' hA' B' hB'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rcases hint A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 with ⟨z, hz⟩
    rw [Finset.mem_inter] at hz
    have hzu : z ≠ u := fun h => (Finset.mem_filter.mp hB).2.1 (h ▸ hz.2)
    have hzv : z ≠ v := fun h => (Finset.mem_filter.mp hA).2.2 (h ▸ hz.1)
    exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hz.1⟩, Finset.mem_erase.mpr ⟨hzv, hz.2⟩⟩⟩
  have hsum := cross_intersecting_le_two_sum (by omega : 3 ≤ U.card)
    (Finset.Nonempty.image hFu_ne _) (Finset.Nonempty.image hFv_ne _)
    hG₁_sub hG₂_sub hcross
  omega

theorem tau_ge3_three_uniform_card_le_22 (F : Finset (Finset ℕ))
    (h3 : ∀ A ∈ F, A.card = 3) (hint : PairwiseIntersecting F) (htau : TauGeThree F) :
    F.card ≤ 22 := by
  classical
  have hdeg : ∀ x : ℕ, (F.filter (fun A => x ∈ A)).card ≤ 8 := by
    intro x
    let Fx := F.filter (fun A => x ∈ A)
    let Fbar := F.filter (fun B => x ∉ B)
    have hFbar_ne : Fbar.Nonempty := by
      rcases htau x x with ⟨B, hBF, hxB, _⟩
      exact ⟨B, Finset.mem_filter.mpr ⟨hBF, hxB⟩⟩
    have hpair_deg : ∀ y : ℕ, y ≠ x → (Fx.filter (fun A => y ∈ A)).card ≤ 3 := by
      intro y hyx
      by_contra hgt
      push Not at hgt
      rcases htau x y with ⟨B, hBF, hxB, hyB⟩
      let S := Fx.filter (fun A => y ∈ A)
      have hthird : ∀ A ∈ S, ∃ z ∈ B, A = {x, y, z} := by
        intro A hA
        have hAF := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
        have hxA := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
        have hyA := (Finset.mem_filter.mp hA).2
        rcases hint A hAF B hBF with ⟨z, hz⟩
        rw [Finset.mem_inter] at hz
        have hzx : z ≠ x := fun h => hxB (h ▸ hz.2)
        have hzy : z ≠ y := fun h => hyB (h ▸ hz.2)
        have hsub : ({x, y, z} : Finset ℕ) ⊆ A := by
          intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
          · exact hxA
          · exact hyA
          · exact hz.1
        have hcard3 : ({x, y, z} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
            Finset.card_pair hzy.symm]
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, h3 A hAF])
        exact ⟨z, hz.2, heq.symm⟩
      choose f hfB hfeq using hthird
      have hmaps : ∀ A ∈ S, (if h : A ∈ S then f A h else 0) ∈ B := by
        intro A hA; simp [hA, hfB A hA]
      have hinj : Set.InjOn (fun A => if h : A ∈ S then f A h else 0) (S : Set (Finset ℕ)) := by
        intro A hA C hC heq
        have hA' : A ∈ S := hA
        have hC' : C ∈ S := hC
        simp only [hA', hC', ↓reduceDIte] at heq
        rw [hfeq A hA', hfeq C hC', heq]
      have hle : S.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
      rw [h3 B hBF] at hle
      omega
    rcases hFbar_ne with ⟨B₀, hB₀⟩
    have hB₀F := (Finset.mem_filter.mp hB₀).1
    have hxB₀ := (Finset.mem_filter.mp hB₀).2
    rcases Finset.card_eq_three.mp (h3 B₀ hB₀F) with ⟨p, q, r, _, _, _, hB₀eq⟩
    have hpx : p ≠ x := fun h => hxB₀ (by rw [hB₀eq, ← h]; simp)
    have hqx : q ≠ x := fun h => hxB₀ (by rw [hB₀eq, ← h]; simp)
    have hrx : r ≠ x := fun h => hxB₀ (by rw [hB₀eq, ← h]; simp)
    let Fp := Fx.filter (fun A => p ∈ A)
    let Fq := Fx.filter (fun A => q ∈ A)
    let Fr := Fx.filter (fun A => r ∈ A)
    have hcov : Fx ⊆ Fp ∪ Fq ∪ Fr := by
      intro A hA
      have hAF := (Finset.mem_filter.mp hA).1
      rcases hint A hAF B₀ hB₀F with ⟨z, hz⟩
      rw [Finset.mem_inter, hB₀eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hz.1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hz.1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hz.1⟩)
    have hFp := hpair_deg p hpx
    have hFq := hpair_deg q hqx
    have hFr := hpair_deg r hrx
    by_contra hgt8
    push Not at hgt8
    have hle9 : Fx.card ≤ Fp.card + Fq.card + Fr.card :=
      le_trans (Finset.card_le_card hcov)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hFp3 : Fp.card = 3 := by omega
    have hdisj_pq : Disjoint Fp Fq := by
      by_contra hnd
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨A, hAp, hAq⟩
      have h1 : (Fp ∪ Fq).card + (Fp ∩ Fq).card = Fp.card + Fq.card :=
        Finset.card_union_add_card_inter Fp Fq
      have hpos : 1 ≤ (Fp ∩ Fq).card := Finset.Nonempty.card_pos ⟨A, Finset.mem_inter.mpr ⟨hAp, hAq⟩⟩
      have h2 : Fx.card ≤ (Fp ∪ Fq).card + Fr.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      omega
    have hdisj_pr : Disjoint Fp Fr := by
      by_contra hnd
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨A, hAp, hAr⟩
      have h1 : (Fp ∪ Fr).card + (Fp ∩ Fr).card = Fp.card + Fr.card :=
        Finset.card_union_add_card_inter Fp Fr
      have hpos : 1 ≤ (Fp ∩ Fr).card := Finset.Nonempty.card_pos ⟨A, Finset.mem_inter.mpr ⟨hAp, hAr⟩⟩
      have hcov' : Fx ⊆ (Fp ∪ Fr) ∪ Fq := by
        intro C hC; have := hcov hC
        simp only [Finset.mem_union] at this ⊢; tauto
      have h2 : Fx.card ≤ (Fp ∪ Fr).card + Fq.card :=
        le_trans (Finset.card_le_card hcov') (Finset.card_union_le _ _)
      omega
    rcases htau x p with ⟨Bp, hBpF, hxBp, hpBp⟩
    have hthird : ∀ A ∈ Fp, ∃ z ∈ Bp, A = {x, p, z} ∧ z ≠ q ∧ z ≠ r := by
      intro A hA
      have hAx := (Finset.mem_filter.mp hA).1
      have hAF := (Finset.mem_filter.mp hAx).1
      have hxA := (Finset.mem_filter.mp hAx).2
      have hpA := (Finset.mem_filter.mp hA).2
      rcases hint A hAF Bp hBpF with ⟨z, hz⟩
      rw [Finset.mem_inter] at hz
      have hzx : z ≠ x := fun h => hxBp (h ▸ hz.2)
      have hzp : z ≠ p := fun h => hpBp (h ▸ hz.2)
      have hzq : z ≠ q := fun h =>
        Finset.disjoint_left.mp hdisj_pq hA (Finset.mem_filter.mpr ⟨hAx, h ▸ hz.1⟩)
      have hzr : z ≠ r := fun h =>
        Finset.disjoint_left.mp hdisj_pr hA (Finset.mem_filter.mpr ⟨hAx, h ▸ hz.1⟩)
      have hsub : ({x, p, z} : Finset ℕ) ⊆ A := by
        intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
        · exact hxA
        · exact hpA
        · exact hz.1
      have hcard3 : ({x, p, z} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpx.symm, hzx.symm]),
          Finset.card_pair hzp.symm]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, h3 A hAF])
      exact ⟨z, hz.2, heq.symm, hzq, hzr⟩
    choose f hfBp hfeq hfq hfr using hthird
    have hmaps : ∀ A ∈ Fp, (if h : A ∈ Fp then f A h else 0) ∈ (Bp.erase q).erase r := by
      intro A hA
      simp only [hA, ↓reduceDIte]
      exact Finset.mem_erase.mpr ⟨hfr A hA, Finset.mem_erase.mpr ⟨hfq A hA, hfBp A hA⟩⟩
    have hinj : Set.InjOn (fun A => if h : A ∈ Fp then f A h else 0) (Fp : Set (Finset ℕ)) := by
      intro A hA C hC heq
      have hA' : A ∈ Fp := hA
      have hC' : C ∈ Fp := hC
      simp only [hA', hC', ↓reduceDIte] at heq
      rw [hfeq A hA', hfeq C hC', heq]
    have hle : Fp.card ≤ ((Bp.erase q).erase r).card := Finset.card_le_card_of_injOn _ hmaps hinj
    rcases hint Bp hBpF B₀ hB₀F with ⟨w, hw⟩
    rw [Finset.mem_inter, hB₀eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw.2 with rfl | rfl | rfl
    · exact hpBp hw.1
    · have h1 : (Bp.erase q).card = 2 := by rw [Finset.card_erase_of_mem hw.1, h3 Bp hBpF]
      have h2 : ((Bp.erase q).erase r).card ≤ (Bp.erase q).card := Finset.card_erase_le
      omega
    · have h1 : ((Bp.erase q).erase r).card ≤ (Bp.erase r).card := by
        apply Finset.card_le_card; intro t ht
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1,
          Finset.mem_of_mem_erase (Finset.mem_erase.mp ht).2⟩
      have h2 : (Bp.erase r).card = 2 := by rw [Finset.card_erase_of_mem hw.1, h3 Bp hBpF]
      omega
  rcases htau 0 0 with ⟨A₀, hA₀F, _, _⟩
  rcases Finset.card_eq_three.mp (h3 A₀ hA₀F) with ⟨a, b, c, _, _, _, hA₀eq⟩
  have ha0 : a ∈ A₀ := by rw [hA₀eq]; simp
  have hb0 : b ∈ A₀ := by rw [hA₀eq]; simp
  have hc0 : c ∈ A₀ := by rw [hA₀eq]; simp
  let Fa := (F.filter (fun A => a ∈ A)).erase A₀
  let Fb := (F.filter (fun A => b ∈ A)).erase A₀
  let Fc := (F.filter (fun A => c ∈ A)).erase A₀
  have hcov : F.erase A₀ ⊆ Fa ∪ Fb ∪ Fc := by
    intro B hB
    have hBne := (Finset.mem_erase.mp hB).1
    have hBF := (Finset.mem_erase.mp hB).2
    rcases hint B hBF A₀ hA₀F with ⟨z, hz⟩
    rw [Finset.mem_inter, hA₀eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz.2 with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hBne, Finset.mem_filter.mpr ⟨hBF, hz.1⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hBne, Finset.mem_filter.mpr ⟨hBF, hz.1⟩⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hBne, Finset.mem_filter.mpr ⟨hBF, hz.1⟩⟩)
  have hFa : Fa.card ≤ 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA₀F, ha0⟩)]
    have := hdeg a; omega
  have hFb : Fb.card ≤ 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA₀F, hb0⟩)]
    have := hdeg b; omega
  have hFc : Fc.card ≤ 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA₀F, hc0⟩)]
    have := hdeg c; omega
  have hle : (F.erase A₀).card ≤ Fa.card + Fb.card + Fc.card :=
    le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_erase_of_mem hA₀F] at hle
  omega

theorem nonstarred_card_le_three_bound (N : ℕ) (hN : 5 ≤ N) (F : Finset (Finset ℕ))
    (hsub : ∀ A ∈ F, A ⊆ Finset.range N ∧ 1 ≤ A.card ∧ A.card ≤ 3)
    (hint : PairwiseIntersecting F) (hns : IsNonStarred F) :
    F.card ≤ N.choose 2 + 1 := by
  classical
  by_cases htau2 : ∃ u < N, ∃ v < N, u ≠ v ∧ ∀ A ∈ F, u ∈ A ∨ v ∈ A
  · rcases htau2 with ⟨u, huN, v, hvN, huv, htrans⟩
    have hle := tau2_card_le_three_bound N hN F hsub hint hns u v huv huN hvN htrans
    have hquad : 3 * N - 5 ≤ N.choose 2 + 1 := by
      rw [Nat.choose_two_right]
      set k := N - 5
      have hN_eq : N = k + 5 := by omega
      have hN1_eq : N - 1 = k + 4 := by omega
      have h1 : 2 * (3 * N - 5) ≤ N * (N - 1) + 2 := by
        rw [hN_eq, hN1_eq]; nlinarith
      omega
    omega
  · have htau3 : TauGeThree F := by
      intro u v
      by_contra h
      push Not at h
      by_cases huv : u = v
      · subst huv
        rcases hns u with ⟨A, hAF, huA⟩
        exact (h A hAF).elim huA huA
      · by_cases huN : u < N
        · by_cases hvN : v < N
          · exact htau2 ⟨u, huN, v, hvN, huv, h⟩
          · rcases hns u with ⟨A, hAF, huA⟩
            have hvA : v ∉ A := fun hv => hvN (Finset.mem_range.mp ((hsub A hAF).1 hv))
            exact (h A hAF).elim huA hvA
        · rcases hns v with ⟨A, hAF, hvA⟩
          have huA : u ∉ A := fun hu => huN (Finset.mem_range.mp ((hsub A hAF).1 hu))
          exact (h A hAF).elim huA hvA
    have h3 : ∀ A ∈ F, A.card = 3 := by
      intro A hAF
      have hc := (hsub A hAF).2
      by_contra hne3
      rcases (by omega : A.card = 1 ∨ A.card = 2) with hc1 | hc2
      · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
        rcases hns x with ⟨B, hBF, hxB⟩
        rcases hint {x} hAF B hBF with ⟨z, hz⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hz
        exact hxB (hz.1 ▸ hz.2)
      · rcases Finset.card_eq_two.mp hc2 with ⟨x, y, _, rfl⟩
        rcases htau3 x y with ⟨B, hBF, hxB, hyB⟩
        rcases hint {x, y} hAF B hBF with ⟨z, hz⟩
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · exact hxB hz.2
        · exact hyB hz.2
    by_cases hN5 : N = 5
    · subst hN5
      have hFsub : F ⊆ (Finset.range 5).powersetCard 3 := fun A hA =>
        Finset.mem_powersetCard.mpr ⟨(hsub A hA).1, h3 A hA⟩
      calc F.card ≤ ((Finset.range 5).powersetCard 3).card := Finset.card_le_card hFsub
        _ = (5 : ℕ).choose 3 := by rw [Finset.card_powersetCard, Finset.card_range]
        _ ≤ (5 : ℕ).choose 2 + 1 := by decide
    · by_cases hN6 : N = 6
      · subst hN6
        let Fc := F.image (fun A => Finset.range 6 \ A)
        have hdisj : Disjoint F Fc := by
          rw [Finset.disjoint_left]
          intro A hAF hAFc
          rcases Finset.mem_image.mp hAFc with ⟨B, hBF, hBeq⟩
          rcases hint A hAF B hBF with ⟨z, hz⟩
          rw [Finset.mem_inter, ← hBeq, Finset.mem_sdiff] at hz
          exact hz.1.2 hz.2
        have hFc_card : Fc.card = F.card := by
          apply Finset.card_image_of_injOn
          intro A hA B hB heq
          dsimp only at heq
          have hAsub := (hsub A hA).1; have hBsub := (hsub B hB).1
          ext x
          have h1 : x ∈ Finset.range 6 \ A ↔ x ∈ Finset.range 6 \ B := by rw [heq]
          simp only [Finset.mem_sdiff] at h1
          constructor
          · intro hxA; by_contra hxB
            exact (h1.mpr ⟨hAsub hxA, hxB⟩).2 hxA
          · intro hxB; by_contra hxA
            exact (h1.mp ⟨hBsub hxB, hxA⟩).2 hxB
        have hun_sub : F ∪ Fc ⊆ (Finset.range 6).powersetCard 3 := by
          intro A hA
          rw [Finset.mem_union] at hA
          rcases hA with hAF | hAFc
          · exact Finset.mem_powersetCard.mpr ⟨(hsub A hAF).1, h3 A hAF⟩
          · rcases Finset.mem_image.mp hAFc with ⟨B, hBF, rfl⟩
            refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
            have hcs := Finset.card_sdiff_add_card_inter (Finset.range 6) B
            rw [Finset.inter_eq_right.mpr (hsub B hBF).1, Finset.card_range, h3 B hBF] at hcs
            omega
        have hle20 : F.card + Fc.card ≤ 20 := by
          rw [← Finset.card_union_of_disjoint hdisj]
          calc (F ∪ Fc).card ≤ ((Finset.range 6).powersetCard 3).card := Finset.card_le_card hun_sub
            _ = 20 := by rw [Finset.card_powersetCard, Finset.card_range]; decide
        have h16 : (6 : ℕ).choose 2 + 1 = 16 := by decide
        omega
      · have hN7 : 7 ≤ N := by omega
        have h22 := tau_ge3_three_uniform_card_le_22 F h3 hint htau3
        have hch : 22 ≤ N.choose 2 + 1 := by
          have : (7 : ℕ).choose 2 ≤ N.choose 2 := Nat.choose_le_choose 2 hN7
          have : (7 : ℕ).choose 2 = 21 := by decide
          omega
        omega

end Erdos272W10

#print axioms Erdos272W10.tau2_card_le_three_bound
#print axioms Erdos272W10.tau_ge3_three_uniform_card_le_22
#print axioms Erdos272W10.nonstarred_card_le_three_bound
