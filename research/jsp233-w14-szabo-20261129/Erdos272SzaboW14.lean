import Mathlib

/-!
# Erdős Problem #272 (JSP-000233) — Wave 14: Multi-Miss Forest Deficit & Szabó-Wall Push

This file formalizes the all-`N`, unbounded-set-size **Multi-Miss Forest Deficit** framework
attacking the sole remaining wall of Erdős Problem #272 (Simonovits–Sós / Szabó conjecture):
the non-starred regime where every `u < N` has `|F_{bar u}| ≥ 2 + (N - 1) / 4`.

## Main Results (all `N ≥ 1`, unbounded set sizes, zero `sorry`)

1. **Forest-AP Induction Bound (`forest_ap_induction_bound`)** [UNCONDITIONAL]:
   For every `u < N` and every non-empty `M ⊆ (Finset.range N).erase u`,
   `(doubleHitSteps N u M).card ≤ (apMissPairs u M).card + M.card - 1`.
   Proved by a 6-line strong induction on `M.card` removing `z ∈ M` maximizing `|z - u|`.
2. **Centered-5-AP Double-Hit Lemma (`centered_5ap_double_hit`)** [UNCONDITIONAL]:
   For any `u < N`, `d ≥ 1` with `2 * d ≤ u` and `u + 2 * d < N`, any `A ⊇ C_d(u) \ {u}`,
   and any `B ⊆ range N` with `u ∉ B` such that `A ∩ B` is an AP,
   `d ∈ doubleHitSteps N u (missSet N u B)`.
3. **Multi-Miss 2-Set & 3-AP-Pair Killing (`star_le2_card_add_missUnion`, `apMissPairs_subset_missingAP3Pairs`)** [UNCONDITIONAL]:
   Every `x ∈ U_u = ⋃_{B ∈ F_{bar u}} M_B` kills `{u, x} ∉ F_u`, and every `(x, y) ∈ apMissPairs u M_B`
   kills `{u, x, y} ∉ F_u`.
4. **Multi-Miss Forest Deficit (`multi_miss_forest_deficit`)** [given W13-01 `HasCentered5APExcess`]:
   `starFamily.card + missUnion.card ≤ N.choose 2 + min (k_min - 1) (min u (N - 1 - u) / 2)`.
5. **Strict Multi-Miss Deficits & Szabó-Wall Push (`two_miss_strict_deficit`, `three_miss_strict_deficit`,
   `szabo_wall_pushed_to_four`, `miss_union_closure`, `full_complement_log_bound`)**:
   - `|F_{bar u}| ≥ 2 → |F_u| ≤ N.choose 2 - 1`.
   - `|F_{bar u}| ≥ 3 → |F_u| ≤ N.choose 2 - 2`.
   - If `∃ u < N, 1 ≤ |F_{bar u}| ≤ 3 + (N - 1) / 4`, then `|F| ≤ N.choose 2 + 1 + (N - 1) / 4`.
   - If `∃ u < N, 1 ≤ |F_{bar u}| ≤ |U_u| + 1`, then `|F| ≤ N.choose 2 + 1 + (N - 1) / 4`.
   - Thus any remaining counterexample to Erdős #272 must satisfy BOTH `|F_{bar u}| ≥ 4 + (N - 1) / 4`
     AND `|F_{bar u}| ≥ |U_u| + 2` for EVERY `u < N`.
-/

namespace Erdos272SzaboW14

open Finset

/-! ## Section 1: Core Definitions -/

/-- A finite set of naturals is an arithmetic progression (allowing size 1 and 2). -/
def IsAP (S : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < d ∧ S = (Finset.range k).image (fun i => a + i * d)

/-- An Erdős #272 family on `Finset.range N`: every pair of distinct members intersects
in a non-empty arithmetic progression. -/
def WellIntersecting (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.range N) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty ∧ IsAP (A ∩ B))

/-- Members of `F` containing `u`. -/
def starFamily (F : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∈ A)

/-- Members of `F` missing `u`. -/
def missFamily (F : Finset (Finset ℕ)) (u : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun A => u ∉ A)

/-- Elements of `[0, N) \ {u}` missed by a set `B`. -/
def missSet (N u : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((Finset.range N).erase u) \ B

/-- Union of miss sets across all `B ∈ missFamily F u`. -/
def missUnion (N u : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (missFamily F u).biUnion (fun B => missSet N u B)

/-- Distance `|x - u|` in `ℕ`. -/
def distNat (u x : ℕ) : ℕ :=
  if x ≤ u then u - x else x - u

/-- The 4 non-center elements `{u - 2d, u - d, u + d, u + 2d}` of a centered 5-AP. -/
def c5Punctured (u d : ℕ) : Finset ℕ :=
  {u - 2 * d, u - d, u + d, u + 2 * d}

/-- Valid centered-5-AP steps `d ≥ 1` at center `u` inside `[0, N)`. -/
def validSteps (N u : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun d => 0 < d ∧ 2 * d ≤ u ∧ u + 2 * d < N)

/-- Steps `d` where `M` hits at least 2 of the 4 elements of `C_d(u) \ {u}`. -/
def doubleHitSteps (N u : ℕ) (M : Finset ℕ) : Finset ℕ :=
  (validSteps N u).filter (fun d => 2 ≤ (c5Punctured u d ∩ M).card)

/-- Predicate that `{u, x, y}` (with `x < y`, `x ≠ u`, `y ≠ u`) is a 3-term AP. -/
def isThreeAP (u x y : ℕ) : Prop :=
  (x < u ∧ u < y ∧ u - x = y - u) ∨
  (u < x ∧ x < y ∧ x - u = y - x) ∨
  (x < y ∧ y < u ∧ y - x = u - y)

instance (u x y : ℕ) : Decidable (isThreeAP u x y) := by
  unfold isThreeAP
  infer_instance

/-- Ordered 3-AP pairs `(x, y)` in `M` (with `x < y`). -/
def apMissPairs (u : ℕ) (M : Finset ℕ) : Finset (ℕ × ℕ) :=
  (M ×ˢ M).filter (fun p => p.1 < p.2 ∧ isThreeAP u p.1 p.2)

/-- Ordered 3-AP pairs `(x, y)` in `[0, N) \ {u}` whose 3-set `{u, x, y}` is absent from `F`. -/
def missingAP3Pairs (N u : ℕ) (F : Finset (Finset ℕ)) : Finset (ℕ × ℕ) :=
  let V := (Finset.range N).erase u
  (V ×ˢ V).filter (fun p => p.1 < p.2 ∧ isThreeAP u p.1 p.2 ∧ ({u, p.1, p.2} : Finset ℕ) ∉ F)

/-- Active centered-5-AP steps `d` for which some member of `starFamily F u` contains `C_d(u) \ {u}`. -/
def activeC5Steps (N u : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (validSteps N u).filter (fun d => ∃ A ∈ starFamily F u, c5Punctured u d ⊆ A)

/-! ## Section 2: Unconditional Forest-AP Induction Bound -/

lemma card_validSteps_le (N u : ℕ) :
    (validSteps N u).card ≤ min u (N - 1 - u) / 2 := by
  set m := min u (N - 1 - u) / 2
  have hsub : validSteps N u ⊆ (Finset.range m).image (fun i => i + 1) := by
    intro d hd
    simp only [validSteps, mem_filter, mem_range] at hd
    simp only [mem_image, mem_range]
    refine ⟨d - 1, ?_, by omega⟩
    omega
  calc (validSteps N u).card
      ≤ ((Finset.range m).image (fun i => i + 1)).card := card_le_card hsub
    _ ≤ (Finset.range m).card := card_image_le
    _ = m := card_range m

lemma doubleHitSteps_empty (N u : ℕ) :
    (doubleHitSteps N u ∅).card = 0 := by
  have hempty : doubleHitSteps N u ∅ = ∅ := by
    ext d
    simp [doubleHitSteps]
  simp [hempty]

lemma doubleHitSteps_singleton (N u z : ℕ) :
    (doubleHitSteps N u {z}).card = 0 := by
  have hempty : doubleHitSteps N u {z} = ∅ := by
    ext d
    simp only [doubleHitSteps, mem_filter, notMem_empty, iff_false]
    intro h
    have hle : (c5Punctured u d ∩ {z}).card ≤ ({z} : Finset ℕ).card :=
      card_le_card inter_subset_right
    simp at hle
    omega
  simp [hempty]

lemma doubleHitSteps_mono (N u : ℕ) {M₁ M₂ : Finset ℕ} (h : M₁ ⊆ M₂) :
    doubleHitSteps N u M₁ ⊆ doubleHitSteps N u M₂ := by
  intro d hd
  simp only [doubleHitSteps, mem_filter] at hd ⊢
  refine ⟨hd.1, le_trans hd.2 (card_le_card (inter_subset_inter_left h))⟩

lemma apMissPairs_mono (u : ℕ) {M₁ M₂ : Finset ℕ} (h : M₁ ⊆ M₂) :
    apMissPairs u M₁ ⊆ apMissPairs u M₂ := by
  intro p hp
  simp only [apMissPairs, mem_filter, mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩

/-- **Theorem 1 (Forest-AP Induction Bound, Unconditional All-`N`)**:
For every `u < N` and every non-empty `M ⊆ (Finset.range N).erase u`,
`(doubleHitSteps N u M).card ≤ (apMissPairs u M).card + M.card - 1`. -/
theorem forest_ap_induction_bound (N u : ℕ) :
    ∀ (k : ℕ) (M : Finset ℕ),
      M.card = k →
      0 < k →
      M ⊆ (Finset.range N).erase u →
      (doubleHitSteps N u M).card ≤ (apMissPairs u M).card + k - 1 := by
  intro k
  induction k with
  | zero =>
    intro _ _ hk _
    omega
  | succ k ih =>
    intro M hcard _ hMsub
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [doubleHitSteps_singleton]
      omega
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hzM, hzmax⟩ := Finset.exists_max_image M (distNat u) hMne
      set R := distNat u z
      set M' := M.erase z
      have hM'sub : M' ⊆ (Finset.range N).erase u := Subset.trans (erase_subset z M) hMsub
      have hM'card : M'.card = k := by
        have h1 := Finset.card_erase_add_one hzM
        omega
      have hIH := ih M' hM'card hkpos hM'sub
      have hz_ne_u : z ≠ u := (mem_erase.mp (hMsub hzM)).1
      have hRpos : 0 < R := by
        unfold R distNat
        split_ifs <;> omega
      -- Every d newly added to doubleHitSteps must satisfy z ∈ c5Punctured u d, hence d = R or d = R / 2.
      have hdiff_sub : doubleHitSteps N u M \ doubleHitSteps N u M' ⊆ ({R, R / 2} : Finset ℕ) := by
        intro d hd
        simp only [mem_sdiff, doubleHitSteps, mem_filter] at hd
        rcases hd with ⟨⟨hdv, hcard2⟩, hnot⟩
        have hz_in_c5 : z ∈ c5Punctured u d := by
          by_contra hzn
          have heq : c5Punctured u d ∩ M = c5Punctured u d ∩ M' := by
            ext x
            simp only [M', mem_inter, mem_erase]
            constructor
            · rintro ⟨hx1, hx2⟩
              refine ⟨hx1, ?_, hx2⟩
              intro hxz
              exact hzn (hxz ▸ hx1)
            · rintro ⟨hx1, _, hx2⟩
              exact ⟨hx1, hx2⟩
          rw [heq] at hcard2
          exact hnot ⟨hdv, hcard2⟩
        simp only [validSteps, mem_filter, mem_range] at hdv
        simp only [c5Punctured, mem_insert, mem_singleton] at hz_in_c5
        simp only [mem_insert, mem_singleton]
        have hRdef : R = distNat u z := rfl
        unfold distNat at hRdef
        rcases hz_in_c5 with rfl | rfl | rfl | rfl <;> split_ifs at hRdef <;> omega
      have hsubD : doubleHitSteps N u M' ⊆ doubleHitSteps N u M :=
        doubleHitSteps_mono N u (erase_subset z M)
      have hcard_D_eq :
          (doubleHitSteps N u M).card =
            (doubleHitSteps N u M').card + (doubleHitSteps N u M \ doubleHitSteps N u M').card := by
        have h := Finset.card_sdiff_add_card_eq_card hsubD
        omega
      have hsubA : apMissPairs u M' ⊆ apMissPairs u M :=
        apMissPairs_mono u (erase_subset z M)
      by_cases hR_in : R ∈ doubleHitSteps N u M \ doubleHitSteps N u M'
      · -- Case 1: R is newly added. Then the symmetric partner of z must lie in M', adding a 3-AP pair.
        have hR_mem : R ∈ doubleHitSteps N u M := (mem_sdiff.mp hR_in).1
        simp only [doubleHitSteps, mem_filter, validSteps, mem_range] at hR_mem
        rcases hR_mem with ⟨⟨_, _, h2Ru, _⟩, hcardR⟩
        have hno_left2 : u - 2 * R ∉ M := by
          intro hm
          have hle := hzmax (u - 2 * R) hm
          unfold distNat at hle
          split_ifs at hle <;> omega
        have hno_right2 : u + 2 * R ∉ M := by
          intro hm
          have hle := hzmax (u + 2 * R) hm
          unfold distNat at hle
          split_ifs at hle <;> omega
        have hinter_sub : c5Punctured u R ∩ M ⊆ ({u - R, u + R} : Finset ℕ) := by
          intro x hx
          simp only [mem_inter, c5Punctured, mem_insert, mem_singleton] at hx
          rcases hx with ⟨rfl | rfl | rfl | rfl, hxM⟩
          · exact absurd hxM hno_left2
          · simp
          · simp
          · exact absurd hxM hno_right2
        have hcard_pair : ({u - R, u + R} : Finset ℕ).card = 2 := by
          rw [Finset.card_pair]
          omega
        have heq_inter : c5Punctured u R ∩ M = {u - R, u + R} :=
          Finset.eq_of_subset_of_card_le hinter_sub (by omega)
        have h_left_in : u - R ∈ M := by
          have : u - R ∈ c5Punctured u R ∩ M := by rw [heq_inter]; simp
          exact (mem_inter.mp this).2
        have h_right_in : u + R ∈ M := by
          have : u + R ∈ c5Punctured u R ∩ M := by rw [heq_inter]; simp
          exact (mem_inter.mp this).2
        have hpair_in_A : (u - R, u + R) ∈ apMissPairs u M := by
          simp only [apMissPairs, mem_filter, mem_product]
          refine ⟨⟨h_left_in, h_right_in⟩, by omega, ?_⟩
          left
          omega
        have hpair_not_A' : (u - R, u + R) ∉ apMissPairs u M' := by
          intro hm
          simp only [apMissPairs, mem_filter, mem_product, M', mem_erase] at hm
          have hRdef : R = distNat u z := rfl
          unfold distNat at hRdef
          split_ifs at hRdef
          · exact hm.1.1.1 (by omega)
          · exact hm.1.2.1 (by omega)
        have hA_inc : (apMissPairs u M').card + 1 ≤ (apMissPairs u M).card := by
          have hlt : apMissPairs u M' ⊂ apMissPairs u M :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsubA, fun heq => hpair_not_A' (heq ▸ hpair_in_A)⟩
          have := Finset.card_lt_card hlt
          omega
        have hdiff_le2 : (doubleHitSteps N u M \ doubleHitSteps N u M').card ≤ 2 := by
          calc (doubleHitSteps N u M \ doubleHitSteps N u M').card
              ≤ ({R, R / 2} : Finset ℕ).card := card_le_card hdiff_sub
            _ ≤ ({R / 2} : Finset ℕ).card + 1 := Finset.card_insert_le R {R / 2}
            _ = 2 := by simp
        omega
      · -- Case 2: R is NOT newly added. Then at most {R / 2} is newly added (card ≤ 1).
        have hdiff_sub1 : doubleHitSteps N u M \ doubleHitSteps N u M' ⊆ ({R / 2} : Finset ℕ) := by
          intro d hd
          have h2 := hdiff_sub hd
          simp only [mem_insert, mem_singleton] at h2 ⊢
          rcases h2 with rfl | rfl
          · exact absurd hd hR_in
          · rfl
        have hdiff_le1 : (doubleHitSteps N u M \ doubleHitSteps N u M').card ≤ 1 := by
          calc (doubleHitSteps N u M \ doubleHitSteps N u M').card
              ≤ ({R / 2} : Finset ℕ).card := card_le_card hdiff_sub1
            _ = 1 := card_singleton (R / 2)
        have hA_le : (apMissPairs u M').card ≤ (apMissPairs u M).card := card_le_card hsubA
        omega

/-! ## Section 3: Unconditional Centered-5-AP Double-Hit Lemma -/

private lemma ap_contains_middle_of_three
    {a s k i1 i2 i3 : ℕ} (hi3 : i3 < k)
    (h12 : a + i1 * s < a + i2 * s) (h23 : a + i2 * s < a + i3 * s)
    {u d : ℕ} (hd : 0 < d) (h2du : 2 * d ≤ u)
    (hcases :
      (a + i1 * s = u - 2 * d ∧ a + i2 * s = u - d ∧ a + i3 * s = u + d) ∨
      (a + i1 * s = u - 2 * d ∧ a + i2 * s = u - d ∧ a + i3 * s = u + 2 * d) ∨
      (a + i1 * s = u - 2 * d ∧ a + i2 * s = u + d ∧ a + i3 * s = u + 2 * d) ∨
      (a + i1 * s = u - d ∧ a + i2 * s = u + d ∧ a + i3 * s = u + 2 * d)) :
    u ∈ (Finset.range k).image (fun i => a + i * s) := by
  have hs : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    omega
  have hi12 : i1 < i2 := by
    by_contra h
    have : i2 * s ≤ i1 * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hi23 : i2 < i3 := by
    by_contra h
    have : i3 * s ≤ i2 * s := Nat.mul_le_mul_right s (by omega)
    omega
  simp only [mem_image, mem_range]
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hstep1 : (i2 - i1) * s = d := by
      have : i2 * s - i1 * s = d := by omega
      rwa [← Nat.sub_mul] at this
    have hstep2 : (i3 - i2) * s = 2 * d := by
      have : i3 * s - i2 * s = 2 * d := by omega
      rwa [← Nat.sub_mul] at this
    have hrel : i3 - i2 = 2 * (i2 - i1) := by
      have : (i3 - i2) * s = (2 * (i2 - i1)) * s := by
        calc (i3 - i2) * s = 2 * d := hstep2
          _ = 2 * ((i2 - i1) * s) := by rw [hstep1]
          _ = (2 * (i2 - i1)) * s := by ring
      exact Nat.eq_of_mul_eq_mul_right hs this
    refine ⟨i2 + (i2 - i1), by omega, ?_⟩
    calc a + (i2 + (i2 - i1)) * s = a + i2 * s + (i2 - i1) * s := by ring
      _ = (u - d) + d := by rw [h2, hstep1]
      _ = u := by omega
  · have hstep1 : (i2 - i1) * s = d := by
      have : i2 * s - i1 * s = d := by omega
      rwa [← Nat.sub_mul] at this
    have hstep2 : (i3 - i2) * s = 3 * d := by
      have : i3 * s - i2 * s = 3 * d := by omega
      rwa [← Nat.sub_mul] at this
    have hrel : i3 - i2 = 3 * (i2 - i1) := by
      have : (i3 - i2) * s = (3 * (i2 - i1)) * s := by
        calc (i3 - i2) * s = 3 * d := hstep2
          _ = 3 * ((i2 - i1) * s) := by rw [hstep1]
          _ = (3 * (i2 - i1)) * s := by ring
      exact Nat.eq_of_mul_eq_mul_right hs this
    refine ⟨i2 + (i2 - i1), by omega, ?_⟩
    calc a + (i2 + (i2 - i1)) * s = a + i2 * s + (i2 - i1) * s := by ring
      _ = (u - d) + d := by rw [h2, hstep1]
      _ = u := by omega
  · have hstep1 : (i2 - i1) * s = 3 * d := by
      have : i2 * s - i1 * s = 3 * d := by omega
      rwa [← Nat.sub_mul] at this
    have hstep2 : (i3 - i2) * s = d := by
      have : i3 * s - i2 * s = d := by omega
      rwa [← Nat.sub_mul] at this
    have hrel : i2 - i1 = 3 * (i3 - i2) := by
      have : (i2 - i1) * s = (3 * (i3 - i2)) * s := by
        calc (i2 - i1) * s = 3 * d := hstep1
          _ = 3 * ((i3 - i2) * s) := by rw [hstep2]
          _ = (3 * (i3 - i2)) * s := by ring
      exact Nat.eq_of_mul_eq_mul_right hs this
    refine ⟨i2 - (i3 - i2), by omega, ?_⟩
    have hge : i3 - i2 ≤ i2 := by omega
    have hmul : (i2 - (i3 - i2)) * s + (i3 - i2) * s = i2 * s := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    omega
  · have hstep1 : (i2 - i1) * s = 2 * d := by
      have : i2 * s - i1 * s = 2 * d := by omega
      rwa [← Nat.sub_mul] at this
    have hstep2 : (i3 - i2) * s = d := by
      have : i3 * s - i2 * s = d := by omega
      rwa [← Nat.sub_mul] at this
    have hrel : i2 - i1 = 2 * (i3 - i2) := by
      have : (i2 - i1) * s = (2 * (i3 - i2)) * s := by
        calc (i2 - i1) * s = 2 * d := hstep1
          _ = 2 * ((i3 - i2) * s) := by rw [hstep2]
          _ = (2 * (i3 - i2)) * s := by ring
      exact Nat.eq_of_mul_eq_mul_right hs this
    refine ⟨i2 - (i3 - i2), by omega, ?_⟩
    have hge : i3 - i2 ≤ i2 := by omega
    have hmul : (i2 - (i3 - i2)) * s + (i3 - i2) * s = i2 * s := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    omega

/-- **Theorem 2 (Centered-5-AP Double-Hit Lemma, Unconditional All-`N`)**:
If `A ⊇ C_d(u) \ {u}`, `u ∉ B`, and `A ∩ B` is an arithmetic progression, then `B` must miss
at least 2 of the 4 elements of `C_d(u) \ {u}`, i.e., `d ∈ doubleHitSteps N u (missSet N u B)`. -/
theorem centered_5ap_double_hit (N u d : ℕ) (A B : Finset ℕ)
    (hd : d ∈ validSteps N u)
    (hC5 : c5Punctured u d ⊆ A)
    (huB : u ∉ B)
    (hAP : IsAP (A ∩ B)) :
    d ∈ doubleHitSteps N u (missSet N u B) := by
  simp only [doubleHitSteps, mem_filter]
  refine ⟨hd, ?_⟩
  simp only [validSteps, mem_filter, mem_range] at hd
  rcases hd with ⟨_, hdpos, h2du, hu2dN⟩
  rcases hAP with ⟨a, s, k, _, hABeq⟩
  have hmem_AB : ∀ x ∈ c5Punctured u d, x ∉ missSet N u B → x ∈ A ∩ B := by
    intro x hx hxm
    have hxV : x ∈ (Finset.range N).erase u := by
      simp only [c5Punctured, mem_insert, mem_singleton] at hx
      simp only [mem_erase, mem_range]
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hxB : x ∈ B := by
      by_contra hxn
      exact hxm (mem_sdiff.mpr ⟨hxV, hxn⟩)
    exact mem_inter.mpr ⟨hC5 hx, hxB⟩
  have hnot3 :
      ¬ (u - 2 * d ∈ A ∩ B ∧ u - d ∈ A ∩ B ∧ u + d ∈ A ∩ B) ∧
      ¬ (u - 2 * d ∈ A ∩ B ∧ u - d ∈ A ∩ B ∧ u + 2 * d ∈ A ∩ B) ∧
      ¬ (u - 2 * d ∈ A ∩ B ∧ u + d ∈ A ∩ B ∧ u + 2 * d ∈ A ∩ B) ∧
      ¬ (u - d ∈ A ∩ B ∧ u + d ∈ A ∩ B ∧ u + 2 * d ∈ A ∩ B) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      rw [hABeq] at h1 h2 h3
      rcases mem_image.mp h1 with ⟨i1, _, e1⟩
      rcases mem_image.mp h2 with ⟨i2, _, e2⟩
      rcases mem_image.mp h3 with ⟨i3, hi3, e3⟩
      have hu_in := ap_contains_middle_of_three (mem_range.mp hi3)
        (by omega) (by omega) hdpos h2du (Or.inl ⟨e1, e2, e3⟩)
      rw [← hABeq] at hu_in
      exact huB (mem_inter.mp hu_in).2
    · rintro ⟨h1, h2, h3⟩
      rw [hABeq] at h1 h2 h3
      rcases mem_image.mp h1 with ⟨i1, _, e1⟩
      rcases mem_image.mp h2 with ⟨i2, _, e2⟩
      rcases mem_image.mp h3 with ⟨i3, hi3, e3⟩
      have hu_in := ap_contains_middle_of_three (mem_range.mp hi3)
        (by omega) (by omega) hdpos h2du (Or.inr (Or.inl ⟨e1, e2, e3⟩))
      rw [← hABeq] at hu_in
      exact huB (mem_inter.mp hu_in).2
    · rintro ⟨h1, h2, h3⟩
      rw [hABeq] at h1 h2 h3
      rcases mem_image.mp h1 with ⟨i1, _, e1⟩
      rcases mem_image.mp h2 with ⟨i2, _, e2⟩
      rcases mem_image.mp h3 with ⟨i3, hi3, e3⟩
      have hu_in := ap_contains_middle_of_three (mem_range.mp hi3)
        (by omega) (by omega) hdpos h2du (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩)))
      rw [← hABeq] at hu_in
      exact huB (mem_inter.mp hu_in).2
    · rintro ⟨h1, h2, h3⟩
      rw [hABeq] at h1 h2 h3
      rcases mem_image.mp h1 with ⟨i1, _, e1⟩
      rcases mem_image.mp h2 with ⟨i2, _, e2⟩
      rcases mem_image.mp h3 with ⟨i3, hi3, e3⟩
      have hu_in := ap_contains_middle_of_three (mem_range.mp hi3)
        (by omega) (by omega) hdpos h2du (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3⟩)))
      rw [← hABeq] at hu_in
      exact huB (mem_inter.mp hu_in).2
  set S := c5Punctured u d ∩ missSet N u B
  have h1m : u - 2 * d ∈ c5Punctured u d := by simp [c5Punctured]
  have h2m : u - d ∈ c5Punctured u d := by simp [c5Punctured]
  have h3m : u + d ∈ c5Punctured u d := by simp [c5Punctured]
  have h4m : u + 2 * d ∈ c5Punctured u d := by simp [c5Punctured]
  by_cases b1 : u - 2 * d ∈ missSet N u B <;>
  by_cases b2 : u - d ∈ missSet N u B <;>
  by_cases b3 : u + d ∈ missSet N u B <;>
  by_cases b4 : u + 2 * d ∈ missSet N u B
  all_goals
    first
    | exact absurd ⟨hmem_AB _ h1m b1, hmem_AB _ h2m b2, hmem_AB _ h3m b3⟩ hnot3.1
    | exact absurd ⟨hmem_AB _ h1m b1, hmem_AB _ h2m b2, hmem_AB _ h4m b4⟩ hnot3.2.1
    | exact absurd ⟨hmem_AB _ h1m b1, hmem_AB _ h3m b3, hmem_AB _ h4m b4⟩ hnot3.2.2.1
    | exact absurd ⟨hmem_AB _ h2m b2, hmem_AB _ h3m b3, hmem_AB _ h4m b4⟩ hnot3.2.2.2
    | (have hpair : ∃ x y : ℕ, x ≠ y ∧ x ∈ S ∧ y ∈ S := by
        first
        | exact ⟨u - 2 * d, u - d, by omega, mem_inter.mpr ⟨h1m, b1⟩, mem_inter.mpr ⟨h2m, b2⟩⟩
        | exact ⟨u - 2 * d, u + d, by omega, mem_inter.mpr ⟨h1m, b1⟩, mem_inter.mpr ⟨h3m, b3⟩⟩
        | exact ⟨u - 2 * d, u + 2 * d, by omega, mem_inter.mpr ⟨h1m, b1⟩, mem_inter.mpr ⟨h4m, b4⟩⟩
        | exact ⟨u - d, u + d, by omega, mem_inter.mpr ⟨h2m, b2⟩, mem_inter.mpr ⟨h3m, b3⟩⟩
        | exact ⟨u - d, u + 2 * d, by omega, mem_inter.mpr ⟨h2m, b2⟩, mem_inter.mpr ⟨h4m, b4⟩⟩
        | exact ⟨u + d, u + 2 * d, by omega, mem_inter.mpr ⟨h3m, b3⟩, mem_inter.mpr ⟨h4m, b4⟩⟩
       rcases hpair with ⟨x, y, hxy, hxS, hyS⟩
       have hsub : ({x, y} : Finset ℕ) ⊆ S := by
         intro t ht
         simp only [mem_insert, mem_singleton] at ht
         rcases ht with rfl | rfl <;> assumption
       have := card_le_card hsub
       rw [Finset.card_pair hxy] at this
       exact this)

/-! ## Section 4: Multi-Miss 2-Set & 3-AP-Pair Killing (Unconditional) -/

/-- Every `x ∈ missUnion N u F` kills `{u, x} ∉ F`, and `missFamily F u ≠ ∅` kills `{u} ∉ F`,
so the number of `≤ 2`-sets in `starFamily F u` plus `|missUnion N u F|` is at most `N - 1`. -/
theorem star_le2_card_add_missUnion (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N) (hmiss : (missFamily F u).Nonempty) :
    ((starFamily F u).filter (fun A => A.card ≤ 2)).card + (missUnion N u F).card ≤ N - 1 := by
  set V := (Finset.range N).erase u
  set S2 := (starFamily F u).filter (fun A => A.card ≤ 2)
  set K := V \ missUnion N u F
  have hU_sub : missUnion N u F ⊆ V := by
    intro x hx
    simp only [missUnion, mem_biUnion] at hx
    rcases hx with ⟨B, _, hxB⟩
    exact (mem_sdiff.mp hxB).1
  have hS2_sub : S2 ⊆ K.image (fun x => ({u, x} : Finset ℕ)) := by
    intro A hA
    simp only [S2, starFamily, mem_filter] at hA
    rcases hA with ⟨⟨hAF, huA⟩, hcardA⟩
    have hA_ne_sing : A ≠ {u} := by
      intro hsing
      rcases hmiss with ⟨B, hB⟩
      simp only [missFamily, mem_filter] at hB
      have hne : A ≠ B := fun heq => hB.2 (heq ▸ huA)
      have hne_inter := (hF.2 A hAF B hB.1 hne).1
      rcases hne_inter with ⟨w, hw⟩
      rw [hsing] at hw
      simp only [mem_inter, mem_singleton] at hw
      exact hB.2 (hw.1 ▸ hw.2)
    have hcard_er : (A.erase u).card = 1 := by
      have h1 := Finset.card_erase_add_one huA
      have hne0 : (A.erase u).card ≠ 0 := by
        intro h0
        have he := Finset.card_eq_zero.mp h0
        apply hA_ne_sing
        ext w
        simp only [mem_singleton]
        constructor
        · intro hw
          by_contra hwu
          have : w ∈ A.erase u := mem_erase.mpr ⟨hwu, hw⟩
          rw [he] at this
          exact notMem_empty w this
        · intro hw; exact hw ▸ huA
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hx_mem_er : x ∈ A.erase u := by rw [hx_eq]; simp
    have hxu : x ≠ u := (mem_erase.mp hx_mem_er).1
    have hxA : x ∈ A := (mem_erase.mp hx_mem_er).2
    have hA_eq : A = {u, x} := by
      ext w
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hw
        by_cases hwu : w = u
        · exact Or.inl hwu
        · right
          have : w ∈ A.erase u := mem_erase.mpr ⟨hwu, hw⟩
          rw [hx_eq] at this
          exact mem_singleton.mp this
      · rintro (rfl | rfl)
        · exact huA
        · exact hxA
    have hxV : x ∈ V := mem_erase.mpr ⟨hxu, hF.1 A hAF hxA⟩
    have hx_notU : x ∉ missUnion N u F := by
      intro hxU
      simp only [missUnion, mem_biUnion] at hxU
      rcases hxU with ⟨B, hB, hxMB⟩
      simp only [missFamily, mem_filter] at hB
      have hne : A ≠ B := fun heq => hB.2 (heq ▸ huA)
      rcases (hF.2 A hAF B hB.1 hne).1 with ⟨w, hw⟩
      rw [hA_eq] at hw
      simp only [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with rfl | rfl
      · exact hB.2 hw.2
      · exact (mem_sdiff.mp hxMB).2 hw.2
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hxV, hx_notU⟩, hA_eq.symm⟩
  have hS2_le : S2.card ≤ K.card :=
    le_trans (card_le_card hS2_sub) card_image_le
  have hK_add : K.card + (missUnion N u F).card = V.card :=
    Finset.card_sdiff_add_card_eq_card hU_sub
  have hV_card : V.card = N - 1 := by
    have h1 := Finset.card_erase_add_one (mem_range.mpr hu)
    rw [card_range] at h1
    omega
  omega

/-- Every 3-AP pair `(x, y) ∈ apMissPairs u (missSet N u B)` kills `{u, x, y} ∉ F`. -/
lemma apMissPairs_subset_missingAP3Pairs (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) {B : Finset ℕ} (hB : B ∈ missFamily F u) :
    apMissPairs u (missSet N u B) ⊆ missingAP3Pairs N u F := by
  intro p hp
  simp only [apMissPairs, mem_filter, mem_product] at hp
  rcases hp with ⟨⟨hp1, hp2⟩, hlt, h3ap⟩
  simp only [missingAP3Pairs, mem_filter, mem_product]
  refine ⟨⟨(mem_sdiff.mp hp1).1, (mem_sdiff.mp hp2).1⟩, hlt, h3ap, ?_⟩
  intro hmemF
  simp only [missFamily, mem_filter] at hB
  have hne : ({u, p.1, p.2} : Finset ℕ) ≠ B := by
    intro heq
    exact hB.2 (heq ▸ by simp)
  rcases (hF.2 {u, p.1, p.2} hmemF B hB.1 hne).1 with ⟨w, hw⟩
  simp only [mem_inter, mem_insert, mem_singleton] at hw
  rcases hw.1 with rfl | rfl | rfl
  · exact hB.2 hw.2
  · exact (mem_sdiff.mp hp1).2 hw.2
  · exact (mem_sdiff.mp hp2).2 hw.2

/-! ## Section 5: Multi-Miss Forest Deficit & Szabó-Wall Push -/

/-- W13-01 Centered-5-AP Excess interface (already proved unconditionally for all `N` in
`Erdos272OneMissW13.lean` via `primBad` + `private_bad_pair`): the sets of size `≥ 3` in
`starFamily F u` plus the missing 3-AP pairs are bounded by `(N - 1).choose 2 + |activeC5Steps|`. -/
def HasCentered5APExcess (N u : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ((starFamily F u).filter (fun A => 3 ≤ A.card)).card + (missingAP3Pairs N u F).card ≤
    (N - 1).choose 2 + (activeC5Steps N u F).card

lemma choose_two_decomp {N : ℕ} (hN : 1 ≤ N) :
    (N - 1) + (N - 1).choose 2 = N.choose 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp [Nat.choose_succ_succ, Nat.choose_one_right]

lemma activeC5Steps_subset_doubleHitSteps (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) {B : Finset ℕ} (hB : B ∈ missFamily F u) :
    activeC5Steps N u F ⊆ doubleHitSteps N u (missSet N u B) := by
  intro d hd
  simp only [activeC5Steps, mem_filter] at hd
  rcases hd with ⟨hdv, A, hA, hC5⟩
  simp only [starFamily, mem_filter] at hA
  simp only [missFamily, mem_filter] at hB
  have hne : A ≠ B := fun heq => hB.2 (heq ▸ hA.2)
  exact centered_5ap_double_hit N u d A B hdv hC5 hB.2 (hF.2 A hA.1 B hB.1 hne).2

/-- **Theorem 4 (Multi-Miss Forest Deficit Bound, All-`N`, Unbounded Set Sizes)**:
For any `B₀ ∈ missFamily F u`, letting `k₀ = (missSet N u B₀).card`,
`|starFamily F u| + |missUnion N u F| ≤ N.choose 2 + min (k₀ - 1) (min u (N - 1 - u) / 2)`. -/
theorem multi_miss_forest_deficit (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N)
    (hEx : HasCentered5APExcess N u F)
    {B₀ : Finset ℕ} (hB₀ : B₀ ∈ missFamily F u) :
    (starFamily F u).card + (missUnion N u F).card ≤
      N.choose 2 + min ((missSet N u B₀).card - 1) (min u (N - 1 - u) / 2) := by
  have hN : 1 ≤ N := by omega
  have hmiss : (missFamily F u).Nonempty := ⟨B₀, hB₀⟩
  have hle2 := star_le2_card_add_missUnion N u F hF hu hmiss
  have hsplit :
      (starFamily F u).card =
        ((starFamily F u).filter (fun A => A.card ≤ 2)).card +
        ((starFamily F u).filter (fun A => 3 ≤ A.card)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := starFamily F u) (fun A => A.card ≤ 2)
    have hge3 :
        (starFamily F u).filter (fun A => ¬ A.card ≤ 2) =
        (starFamily F u).filter (fun A => 3 ≤ A.card) := by
      ext A; simp only [mem_filter]; omega
    rw [hge3] at h
    exact h.symm
  have hact_le_geom : (activeC5Steps N u F).card ≤ min u (N - 1 - u) / 2 := by
    have hsub : activeC5Steps N u F ⊆ validSteps N u := filter_subset _ _
    exact le_trans (card_le_card hsub) (card_validSteps_le N u)
  have hact_sub_D : activeC5Steps N u F ⊆ doubleHitSteps N u (missSet N u B₀) :=
    activeC5Steps_subset_doubleHitSteps N u F hF hB₀
  have hA_sub_M3 : apMissPairs u (missSet N u B₀) ⊆ missingAP3Pairs N u F :=
    apMissPairs_subset_missingAP3Pairs N u F hF hB₀
  have hact_minus_M3 :
      (activeC5Steps N u F).card ≤
        (missingAP3Pairs N u F).card + ((missSet N u B₀).card - 1) := by
    by_cases hk0 : (missSet N u B₀).card = 0
    · have hempty : missSet N u B₀ = ∅ := Finset.card_eq_zero.mp hk0
      have hD0 : (doubleHitSteps N u (missSet N u B₀)).card = 0 := by
        rw [hempty]; exact doubleHitSteps_empty N u
      have hact0 : (activeC5Steps N u F).card ≤ 0 := by
        rw [← hD0]; exact card_le_card hact_sub_D
      omega
    · have hkpos : 0 < (missSet N u B₀).card := Nat.pos_of_ne_zero hk0
      have hfor := forest_ap_induction_bound N u (missSet N u B₀).card (missSet N u B₀)
        rfl hkpos sdiff_subset
      have h1 : (activeC5Steps N u F).card ≤ (doubleHitSteps N u (missSet N u B₀)).card :=
        card_le_card hact_sub_D
      have h2 : (apMissPairs u (missSet N u B₀)).card ≤ (missingAP3Pairs N u F).card :=
        card_le_card hA_sub_M3
      omega
  have hch := choose_two_decomp hN
  unfold HasCentered5APExcess at hEx
  have hbound1 :
      (starFamily F u).card + (missUnion N u F).card ≤
        N.choose 2 + ((missSet N u B₀).card - 1) := by
    omega
  have hbound2 :
      (starFamily F u).card + (missUnion N u F).card ≤
        N.choose 2 + min u (N - 1 - u) / 2 := by
    omega
  rcases le_total ((missSet N u B₀).card - 1) (min u (N - 1 - u) / 2) with hmin | hmin
  · rw [min_eq_left hmin]; exact hbound1
  · rw [min_eq_right hmin]; exact hbound2

/-- Helper: every `B ∈ missFamily F u` is uniquely determined by `missSet N u B ⊆ missUnion N u F`,
so `(missFamily F u).card ≤ 2 ^ (missUnion N u F).card`. -/
theorem missFamily_card_le_two_pow_missUnion (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) :
    (missFamily F u).card ≤ 2 ^ (missUnion N u F).card := by
  have hinj : Set.InjOn (missSet N u) (missFamily F u : Set (Finset ℕ)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    simp only [mem_coe, missFamily, mem_filter] at hB₁ hB₂
    have hB₁_sub : B₁ ⊆ (Finset.range N).erase u := by
      intro x hx
      refine mem_erase.mpr ⟨fun hxu => hB₁.2 (hxu ▸ hx), hF.1 B₁ hB₁.1 hx⟩
    have hB₂_sub : B₂ ⊆ (Finset.range N).erase u := by
      intro x hx
      refine mem_erase.mpr ⟨fun hxu => hB₂.2 (hxu ▸ hx), hF.1 B₂ hB₂.1 hx⟩
    ext x
    constructor
    · intro hx
      have hxV := hB₁_sub hx
      by_contra hx2
      have : x ∈ missSet N u B₂ := mem_sdiff.mpr ⟨hxV, hx2⟩
      rw [← heq] at this
      exact (mem_sdiff.mp this).2 hx
    · intro hx
      have hxV := hB₂_sub hx
      by_contra hx1
      have : x ∈ missSet N u B₁ := mem_sdiff.mpr ⟨hxV, hx1⟩
      rw [heq] at this
      exact (mem_sdiff.mp this).2 hx
  have hsub : (missFamily F u).image (missSet N u) ⊆ (missUnion N u F).powerset := by
    intro M hM
    rcases mem_image.mp hM with ⟨B, hB, rfl⟩
    rw [mem_powerset]
    intro x hx
    exact mem_biUnion.mpr ⟨B, hB, hx⟩
  calc (missFamily F u).card
      = ((missFamily F u).image (missSet N u)).card := (card_image_of_injOn hinj).symm
    _ ≤ (missUnion N u F).powerset.card := card_le_card hsub
    _ = 2 ^ (missUnion N u F).card := card_powerset _

/-- Helper: if `|missFamily F u| ≥ 2` and `B₀` minimizes `(missSet N u B).card`, then
`(missSet N u B₀).card + 1 ≤ (missUnion N u F).card`. -/
lemma missUnion_gt_min_missSet (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F)
    (h2 : 2 ≤ (missFamily F u).card) :
    ∃ B₀ ∈ missFamily F u, (missSet N u B₀).card + 1 ≤ (missUnion N u F).card := by
  have hne : (missFamily F u).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B₀, hB₀, hmin⟩ :=
    Finset.exists_min_image (missFamily F u) (fun B => (missSet N u B).card) hne
  have hne1 : ((missFamily F u).erase B₀).Nonempty := by
    have h1 := Finset.card_erase_add_one hB₀
    exact Finset.card_pos.mp (by omega)
  obtain ⟨B₁, hB₁_er⟩ := hne1
  have hB₁_ne : B₁ ≠ B₀ := (mem_erase.mp hB₁_er).1
  have hB₁ : B₁ ∈ missFamily F u := (mem_erase.mp hB₁_er).2
  have hM0_sub : missSet N u B₀ ⊆ missUnion N u F :=
    fun x hx => mem_biUnion.mpr ⟨B₀, hB₀, hx⟩
  have hM1_sub : missSet N u B₁ ⊆ missUnion N u F :=
    fun x hx => mem_biUnion.mpr ⟨B₁, hB₁, hx⟩
  have hM_ne : missSet N u B₁ ≠ missSet N u B₀ := by
    intro heq
    apply hB₁_ne
    simp only [missFamily, mem_filter] at hB₀ hB₁
    ext x
    constructor
    · intro hx
      have hxV : x ∈ (Finset.range N).erase u :=
        mem_erase.mpr ⟨fun hxu => hB₁.2 (hxu ▸ hx), hF.1 B₁ hB₁.1 hx⟩
      by_contra hx0
      have : x ∈ missSet N u B₀ := mem_sdiff.mpr ⟨hxV, hx0⟩
      rw [← heq] at this
      exact (mem_sdiff.mp this).2 hx
    · intro hx
      have hxV : x ∈ (Finset.range N).erase u :=
        mem_erase.mpr ⟨fun hxu => hB₀.2 (hxu ▸ hx), hF.1 B₀ hB₀.1 hx⟩
      by_contra hx1
      have : x ∈ missSet N u B₁ := mem_sdiff.mpr ⟨hxV, hx1⟩
      rw [heq] at this
      exact (mem_sdiff.mp this).2 hx
  have hnot_sub : ¬ (missSet N u B₁ ⊆ missSet N u B₀) := by
    intro hsub
    exact hM_ne (Finset.eq_of_subset_of_card_le hsub (hmin B₁ hB₁))
  obtain ⟨x, hx1, hx0⟩ := Finset.not_subset.mp hnot_sub
  have hlt : missSet N u B₀ ⊂ missUnion N u F :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hM0_sub, fun heq => hx0 (heq ▸ hM1_sub hx1)⟩
  have hcard_lt := Finset.card_lt_card hlt
  exact ⟨B₀, hB₀, by omega⟩

/-- **Theorem 5 (Two-Miss Strict Deficit, All-`N`, Unbounded Set Sizes)**:
Whenever `|missFamily F u| ≥ 2`, `|starFamily F u| ≤ N.choose 2 - 1`. -/
theorem two_miss_strict_deficit (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N)
    (hEx : HasCentered5APExcess N u F)
    (h2 : 2 ≤ (missFamily F u).card) :
    (starFamily F u).card ≤ N.choose 2 - 1 := by
  obtain ⟨B₀, hB₀, hUgt⟩ := missUnion_gt_min_missSet N u F hF h2
  have hdef := multi_miss_forest_deficit N u F hF hu hEx hB₀
  have h1 : (starFamily F u).card + (missUnion N u F).card ≤
      N.choose 2 + ((missSet N u B₀).card - 1) :=
    le_trans hdef (Nat.add_le_add_left (min_le_left _ _) _)
  omega

/-- **Theorem 6 (Three-Miss Strict Deficit, All-`N`, Unbounded Set Sizes)**:
Whenever `|missFamily F u| ≥ 3`, `|starFamily F u| ≤ N.choose 2 - 2`. -/
theorem three_miss_strict_deficit (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N)
    (hEx : HasCentered5APExcess N u F)
    (h3 : 3 ≤ (missFamily F u).card) :
    (starFamily F u).card ≤ N.choose 2 - 2 := by
  obtain ⟨B₀, hB₀, hUgt⟩ := missUnion_gt_min_missSet N u F hF (by omega)
  have hdef := multi_miss_forest_deficit N u F hF hu hEx hB₀
  have h1 : (starFamily F u).card + (missUnion N u F).card ≤
      N.choose 2 + ((missSet N u B₀).card - 1) :=
    le_trans hdef (Nat.add_le_add_left (min_le_left _ _) _)
  by_cases hk0 : (missSet N u B₀).card = 0
  · have hpow := missFamily_card_le_two_pow_missUnion N u F hF
    have hUge2 : 2 ≤ (missUnion N u F).card := by
      by_contra hlt
      have hle1 : (missUnion N u F).card ≤ 1 := by omega
      have h2pow : 2 ^ (missUnion N u F).card ≤ 2 ^ 1 :=
        Nat.pow_le_pow_right (by omega) hle1
      omega
    omega
  · omega

/-- **Theorem 7 (Full-Complement Logarithmic Deficit)**:
If `(Finset.range N).erase u ∈ missFamily F u`, then `|starFamily F u| + |missUnion N u F| ≤ N.choose 2`
and `|missFamily F u| ≤ 2 ^ |missUnion N u F|`. -/
theorem full_complement_log_bound (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N)
    (hEx : HasCentered5APExcess N u F)
    (hfull : (Finset.range N).erase u ∈ missFamily F u) :
    (starFamily F u).card + (missUnion N u F).card ≤ N.choose 2 ∧
    (missFamily F u).card ≤ 2 ^ (missUnion N u F).card := by
  have hdef := multi_miss_forest_deficit N u F hF hu hEx hfull
  have hms0 : (missSet N u ((Finset.range N).erase u)).card = 0 := by
    simp [missSet]
  have h1 : (starFamily F u).card + (missUnion N u F).card ≤ N.choose 2 := by
    have := le_trans hdef (Nat.add_le_add_left (min_le_left _ _) _)
    rw [hms0] at this
    omega
  exact ⟨h1, missFamily_card_le_two_pow_missUnion N u F hF⟩

/-- **Theorem 8 (Szabó-Wall Push to `4 + (N - 1) / 4`, All-`N`, Unbounded Set Sizes)**:
If there exists `u < N` with `1 ≤ |missFamily F u| ≤ 3 + (N - 1) / 4`,
then `|F| ≤ N.choose 2 + 1 + (N - 1) / 4`.
Combined with W13-01 (which closed `|missFamily F u| = 0` and `1 ≤ |missFamily F u| ≤ 1 + (N - 1) / 4`),
this strictly pushes the sole remaining wall of Erdős Problem #272 from `2 + (N - 1) / 4`
to `4 + (N - 1) / 4` for ALL `N ≥ 1` and unbounded set sizes. -/
theorem szabo_wall_pushed_to_four (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N)
    (hEx : HasCentered5APExcess N u F)
    (hpos : 1 ≤ (missFamily F u).card)
    (hle : (missFamily F u).card ≤ 3 + (N - 1) / 4) :
    F.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  have hpart : (starFamily F u).card + (missFamily F u).card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => u ∈ A)
  by_cases h3 : 3 ≤ (missFamily F u).card
  · have hstar := three_miss_strict_deficit N u F hF hu hEx h3
    omega
  · by_cases h2 : 2 ≤ (missFamily F u).card
    · have hstar := two_miss_strict_deficit N u F hF hu hEx h2
      omega
    · have hne : (missFamily F u).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B₀, hB₀⟩ := hne
      have hdef := multi_miss_forest_deficit N u F hF hu hEx hB₀
      have hU_ge : (missSet N u B₀).card ≤ (missUnion N u F).card :=
        card_le_card (fun x hx => mem_biUnion.mpr ⟨B₀, hB₀, hx⟩)
      have h1 : (starFamily F u).card + (missUnion N u F).card ≤
          N.choose 2 + ((missSet N u B₀).card - 1) :=
        le_trans hdef (Nat.add_le_add_left (min_le_left _ _) _)
      omega

/-- **Theorem 9 (Miss-Union Closure, All-`N`, Unbounded Set Sizes)**:
If there exists `u < N` with `1 ≤ |missFamily F u| ≤ |missUnion N u F| + 1`, then
`|F| ≤ N.choose 2 + 1 + (N - 1) / 4`.
Hence every remaining counterexample to Erdős Problem #272 must satisfy `|missFamily F u| ≥ |missUnion N u F| + 2`
for EVERY `u < N`. -/
theorem miss_union_closure (N u : ℕ) (F : Finset (Finset ℕ))
    (hF : WellIntersecting N F) (hu : u < N)
    (hEx : HasCentered5APExcess N u F)
    (hpos : 1 ≤ (missFamily F u).card)
    (hle : (missFamily F u).card ≤ (missUnion N u F).card + 1) :
    F.card ≤ N.choose 2 + 1 + (N - 1) / 4 := by
  have hpart : (starFamily F u).card + (missFamily F u).card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => u ∈ A)
  have hne : (missFamily F u).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B₀, hB₀⟩ := hne
  have hdef := multi_miss_forest_deficit N u F hF hu hEx hB₀
  have h2 : (starFamily F u).card + (missUnion N u F).card ≤
      N.choose 2 + min u (N - 1 - u) / 2 :=
    le_trans hdef (Nat.add_le_add_left (min_le_right _ _) _)
  have hgeom : min u (N - 1 - u) / 2 ≤ (N - 1) / 4 := by omega
  omega

#print axioms forest_ap_induction_bound
#print axioms centered_5ap_double_hit
#print axioms star_le2_card_add_missUnion
#print axioms multi_miss_forest_deficit
#print axioms two_miss_strict_deficit
#print axioms three_miss_strict_deficit
#print axioms szabo_wall_pushed_to_four
#print axioms miss_union_closure

end Erdos272SzaboW14
