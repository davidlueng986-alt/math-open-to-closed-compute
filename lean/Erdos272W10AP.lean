import Mathlib

/-!
# JSP-000233 / Erdős Problem #272 — Wave 10 All-N AP Structure & Deficit Theorems

Formalizes four machine-verified all-`N` theorems on well-intersecting AP families
on `{0, ..., N - 1}`:
1. `exists_private_bad_pair`: Private Bad Pair Theorem (all `N`).
2. `endpoint_starred_bound`: Exact Endpoint Starred Bound `F.card ≤ N.choose 2 + 1` (all `N ≥ 1`).
3. `hole_avoiding_ap_card_le`, `nonstarred_complement_sum_ge`, `tau_ge3_starred_triples_bound`:
   Hole-at-`u` AP Size Bound, Avoider Complement-Sum Lower Bound, and Quadratic Deficit on Starred Triples.
4. `interior_ap_avoider_misses_triple_right`, `interior_ap_avoider_misses_triple_left`:
   Interior-AP Avoider Killing Theorem (all `N`).
-/

namespace Erdos272W10

open Finset

def IsAP (s : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < d ∧ s = (Finset.range k).image (fun i => a + i * d)

def WellIntersectingAP (N : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A ⊆ Finset.range N) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty ∧ IsAP (A ∩ B))

lemma ap_step_injective (a d : ℕ) (hd : 0 < d) :
    Function.Injective (fun i : ℕ => a + i * d) := by
  intro i j h
  dsimp only at h
  have h1 : i * d = j * d := by omega
  exact Nat.eq_of_mul_eq_mul_right hd h1

lemma isAP_card {s : Finset ℕ} {a d k : ℕ} (hd : 0 < d)
    (hs : s = (Finset.range k).image (fun i => a + i * d)) : s.card = k := by
  rw [hs, Finset.card_image_of_injective _ (ap_step_injective a d hd), Finset.card_range]

lemma ap_mem_iff {a d k x : ℕ} :
    x ∈ (Finset.range k).image (fun i => a + i * d) ↔ ∃ i < k, a + i * d = x := by
  simp [Finset.mem_image, Finset.mem_range]

lemma ap_next_mem {a d k x y : ℕ} (hd : 0 < d)
    (hx : x ∈ (Finset.range k).image (fun i => a + i * d))
    (hy : y ∈ (Finset.range k).image (fun i => a + i * d))
    (hxy : x < y) :
    x + d ∈ (Finset.range k).image (fun i => a + i * d) ∧ x + d ≤ y := by
  rw [ap_mem_iff] at hx hy ⊢
  rcases hx with ⟨i, hi, rfl⟩
  rcases hy with ⟨j, hj, rfl⟩
  have hij : i < j := by
    by_contra h
    push Not at h
    have : a + j * d ≤ a + i * d := Nat.add_le_add_left (Nat.mul_le_mul_right d h) a
    omega
  refine ⟨⟨i + 1, by omega, by ring⟩, ?_⟩
  have h1 : i + 1 ≤ j := hij
  have h2 : (i + 1) * d ≤ j * d := Nat.mul_le_mul_right d h1
  nlinarith

lemma ap_prev_mem {a d k x y : ℕ} (hd : 0 < d)
    (hx : x ∈ (Finset.range k).image (fun i => a + i * d))
    (hy : y ∈ (Finset.range k).image (fun i => a + i * d))
    (hxy : x < y) :
    y - d ∈ (Finset.range k).image (fun i => a + i * d) ∧ x ≤ y - d := by
  rw [ap_mem_iff] at hx hy ⊢
  rcases hx with ⟨i, hi, rfl⟩
  rcases hy with ⟨j, hj, rfl⟩
  have hij : i < j := by
    by_contra h
    push Not at h
    have : a + j * d ≤ a + i * d := Nat.add_le_add_left (Nat.mul_le_mul_right d h) a
    omega
  have hjd : (j - 1) * d + d = j * d := by
    have hj1 : j - 1 + 1 = j := by omega
    calc (j - 1) * d + d = (j - 1 + 1) * d := by ring
      _ = j * d := by rw [hj1]
  refine ⟨⟨j - 1, by omega, by omega⟩, ?_⟩
  have h1 : i ≤ j - 1 := by omega
  have h2 : i * d ≤ (j - 1) * d := Nat.mul_le_mul_right d h1
  omega

lemma ap_intermediate_mem {a d k x y : ℕ} (hd : 0 < d)
    (hx : x ∈ (Finset.range k).image (fun i => a + i * d))
    (hy : y ∈ (Finset.range k).image (fun i => a + i * d))
    (hxy : x ≤ y) :
    d ∣ (y - x) ∧ ∀ t : ℕ, x + t * d ≤ y →
      x + t * d ∈ (Finset.range k).image (fun i => a + i * d) := by
  rw [ap_mem_iff] at hx hy
  rcases hx with ⟨i, hi, rfl⟩
  rcases hy with ⟨j, hj, rfl⟩
  have hij : i ≤ j := by
    by_contra h
    push Not at h
    have hlt : j * d < i * d := Nat.mul_lt_mul_of_pos_right h hd
    omega
  constructor
  · refine ⟨j - i, ?_⟩
    have hsub : (j - i) * d + i * d = j * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hij]
    have hcomm : d * (j - i) = (j - i) * d := mul_comm d (j - i)
    omega
  · intro t ht
    rw [ap_mem_iff]
    have htd : (i + t) * d ≤ j * d := by nlinarith
    have hit : i + t ≤ j := Nat.le_of_mul_le_mul_right htd hd
    exact ⟨i + t, by omega, by ring⟩

lemma ap_intermediate_sub_mem {a d k x y : ℕ} (hd : 0 < d)
    (hx : x ∈ (Finset.range k).image (fun i => a + i * d))
    (hy : y ∈ (Finset.range k).image (fun i => a + i * d))
    (hxy : x ≤ y) :
    d ∣ (y - x) ∧ ∀ t : ℕ, t * d ≤ y - x →
      y - t * d ∈ (Finset.range k).image (fun i => a + i * d) := by
  rw [ap_mem_iff] at hx hy
  rcases hx with ⟨i, hi, rfl⟩
  rcases hy with ⟨j, hj, rfl⟩
  have hij : i ≤ j := by
    by_contra h
    push Not at h
    have hlt : j * d < i * d := Nat.mul_lt_mul_of_pos_right h hd
    omega
  have hsub : (j - i) * d + i * d = j * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hij]
  have hcomm : d * (j - i) = (j - i) * d := mul_comm d (j - i)
  constructor
  · exact ⟨j - i, by omega⟩
  · intro t ht
    rw [ap_mem_iff]
    have htd : t * d ≤ (j - i) * d := by omega
    have hti : t ≤ j - i := Nat.le_of_mul_le_mul_right htd hd
    have hjt : (j - t) * d + t * d = j * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : t ≤ j)]
    exact ⟨j - t, by omega, by omega⟩

/-! ## Theorem 1: Private Bad Pair Theorem (All `N`) -/

theorem exists_private_bad_pair (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) (hnot : ¬ IsAP A) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ u ∧ y ≠ u ∧ x < y ∧
      ∀ P : Finset ℕ, IsAP P → P ⊆ A → ¬ (u ∈ P ∧ x ∈ P ∧ y ∈ P) := by
  classical
  let R := A.filter (fun z => u < z)
  let L := A.filter (fun z => z < u)
  by_cases hR_bad : ∃ (hR : R.Nonempty),
      ∃ z ∈ R, ¬ ((R.min' hR - u) ∣ (z - u)) ∨
        ∃ t : ℕ, 1 ≤ t ∧ u + t * (R.min' hR - u) < z ∧ u + t * (R.min' hR - u) ∉ A
  · rcases hR_bad with ⟨hR, z, hzR, hz_bad⟩
    set r₁ := R.min' hR
    set dR := r₁ - u
    have hr₁_mem : r₁ ∈ R := Finset.min'_mem R hR
    have hr₁_A : r₁ ∈ A := (Finset.mem_filter.mp hr₁_mem).1
    have hu_lt_r₁ : u < r₁ := (Finset.mem_filter.mp hr₁_mem).2
    have hz_A : z ∈ A := (Finset.mem_filter.mp hzR).1
    have hu_lt_z : u < z := (Finset.mem_filter.mp hzR).2
    have hr₁_le_z : r₁ ≤ z := Finset.min'_le R z hzR
    have hr₁_lt_z : r₁ < z := by
      rcases lt_or_eq_of_le hr₁_le_z with h | h
      · exact h
      · exfalso
        rw [← h] at hz_bad
        rcases hz_bad with hndiv | ⟨t, ht1, hlt, _⟩
        · exact hndiv (dvd_refl dR)
        · have : u + 1 * dR ≤ u + t * dR := Nat.add_le_add_left (Nat.mul_le_mul_right dR ht1) u
          omega
    refine ⟨r₁, hr₁_A, z, hz_A, by omega, by omega, hr₁_lt_z, ?_⟩
    intro P hP hPA ⟨huP, hr₁P, hzP⟩
    rcases hP with ⟨a, dP, k, hdP, rfl⟩
    have ⟨hnext_mem, hnext_le⟩ := ap_next_mem hdP huP hr₁P hu_lt_r₁
    have hnext_R : u + dP ∈ R := Finset.mem_filter.mpr ⟨hPA hnext_mem, by omega⟩
    have hr₁_le_next : r₁ ≤ u + dP := Finset.min'_le R (u + dP) hnext_R
    have hdP_eq : dP = dR := by omega
    rw [hdP_eq] at *
    have ⟨hdiv, hinter⟩ := ap_intermediate_mem (by omega : 0 < dR) huP hzP (le_of_lt hu_lt_z)
    rcases hz_bad with hndiv | ⟨t, _, hlt, hnotA⟩
    · exact hndiv hdiv
    · exact hnotA (hPA (hinter t (le_of_lt hlt)))
  by_cases hL_bad : ∃ (hL : L.Nonempty),
      ∃ z ∈ L, ¬ ((u - L.max' hL) ∣ (u - z)) ∨
        ∃ t : ℕ, 1 ≤ t ∧ t * (u - L.max' hL) < u - z ∧ u - t * (u - L.max' hL) ∉ A
  · rcases hL_bad with ⟨hL, z, hzL, hz_bad⟩
    set l₁ := L.max' hL
    set dL := u - l₁
    have hl₁_mem : l₁ ∈ L := Finset.max'_mem L hL
    have hl₁_A : l₁ ∈ A := (Finset.mem_filter.mp hl₁_mem).1
    have hl₁_lt_u : l₁ < u := (Finset.mem_filter.mp hl₁_mem).2
    have hz_A : z ∈ A := (Finset.mem_filter.mp hzL).1
    have hz_lt_u : z < u := (Finset.mem_filter.mp hzL).2
    have hz_le_l₁ : z ≤ l₁ := Finset.le_max' L z hzL
    have hz_lt_l₁ : z < l₁ := by
      rcases lt_or_eq_of_le hz_le_l₁ with h | h
      · exact h
      · exfalso
        rw [h] at hz_bad
        rcases hz_bad with hndiv | ⟨t, ht1, hlt, _⟩
        · exact hndiv (dvd_refl dL)
        · have : 1 * dL ≤ t * dL := Nat.mul_le_mul_right dL ht1
          omega
    refine ⟨z, hz_A, l₁, hl₁_A, by omega, by omega, hz_lt_l₁, ?_⟩
    intro P hP hPA ⟨huP, hzP, hl₁P⟩
    rcases hP with ⟨a, dP, k, hdP, rfl⟩
    have ⟨hprev_mem, hprev_ge⟩ := ap_prev_mem hdP hl₁P huP hl₁_lt_u
    have hprev_L : u - dP ∈ L := Finset.mem_filter.mpr ⟨hPA hprev_mem, by omega⟩
    have hprev_le_l₁ : u - dP ≤ l₁ := Finset.le_max' L (u - dP) hprev_L
    have hdP_eq : dP = dL := by omega
    rw [hdP_eq] at *
    have ⟨hdiv, hinter⟩ := ap_intermediate_sub_mem (by omega : 0 < dL) hzP huP (le_of_lt hz_lt_u)
    rcases hz_bad with hndiv | ⟨t, _, hlt, hnotA⟩
    · exact hndiv hdiv
    · exact hnotA (hPA (hinter t (le_of_lt hlt)))
  have hR_struct : ∀ (hR : R.Nonempty),
      ∃ kR : ℕ, 0 < kR ∧ R = (Finset.Icc 1 kR).image (fun t => u + t * (R.min' hR - u)) := by
    intro hR
    set r₁ := R.min' hR
    set dR := r₁ - u
    have hu_lt_r₁ : u < r₁ := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
    have hdR_pos : 0 < dR := by omega
    have hR_clean : ∀ z ∈ R, dR ∣ (z - u) ∧ ∀ t : ℕ, 1 ≤ t → u + t * dR < z → u + t * dR ∈ A := by
      intro z hz
      by_contra hc
      push Not at hc
      apply hR_bad
      exact ⟨hR, z, hz, by tauto⟩
    set M := R.max' hR
    have hM_R : M ∈ R := Finset.max'_mem R hR
    have hu_lt_M : u < M := (Finset.mem_filter.mp hM_R).2
    have ⟨⟨kR, hkR⟩, hM_inter⟩ := hR_clean M hM_R
    have hkR_pos : 0 < kR := by
      by_contra h0
      have h0' : kR = 0 := by omega
      rw [h0', mul_zero] at hkR; omega
    refine ⟨kR, hkR_pos, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hzR
      have hu_lt_z : u < z := (Finset.mem_filter.mp hzR).2
      have hz_le_M : z ≤ M := Finset.le_max' R z hzR
      rcases (hR_clean z hzR).1 with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have h0' : q = 0 := by omega
        rw [h0', mul_zero] at hq; omega
      have hq_le : q ≤ kR := by
        have : dR * q ≤ dR * kR := by omega
        exact Nat.le_of_mul_le_mul_left this hdR_pos
      refine ⟨q, ⟨hq_pos, hq_le⟩, ?_⟩
      have hcomm : q * dR = dR * q := mul_comm q dR
      omega
    · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
      rcases lt_or_eq_of_le htk with hlt | heq
      · have hmul : t * dR < kR * dR := Nat.mul_lt_mul_of_pos_right hlt hdR_pos
        have hcomm : kR * dR = dR * kR := mul_comm kR dR
        have hltM : u + t * dR < M := by omega
        have htd_pos : 0 < t * dR := Nat.mul_pos (by omega) hdR_pos
        exact Finset.mem_filter.mpr ⟨hM_inter t ht1 hltM, by omega⟩
      · rw [heq]
        have hcomm : kR * dR = dR * kR := mul_comm kR dR
        have : u + kR * dR = M := by omega
        rw [this]; exact hM_R
  have hL_struct : ∀ (hL : L.Nonempty),
      ∃ kL : ℕ, 0 < kL ∧ kL * (u - L.max' hL) ≤ u ∧
        L = (Finset.Icc 1 kL).image (fun t => u - t * (u - L.max' hL)) := by
    intro hL
    set l₁ := L.max' hL
    set dL := u - l₁
    have hl₁_lt_u : l₁ < u := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
    have hdL_pos : 0 < dL := by omega
    have hL_clean : ∀ z ∈ L, dL ∣ (u - z) ∧ ∀ t : ℕ, 1 ≤ t → t * dL < u - z → u - t * dL ∈ A := by
      intro z hz
      by_contra hc
      push Not at hc
      apply hL_bad
      exact ⟨hL, z, hz, by tauto⟩
    set m := L.min' hL
    have hm_L : m ∈ L := Finset.min'_mem L hL
    have hm_lt_u : m < u := (Finset.mem_filter.mp hm_L).2
    have ⟨⟨kL, hkL⟩, hm_inter⟩ := hL_clean m hm_L
    have hkL_pos : 0 < kL := by
      by_contra h0
      have h0' : kL = 0 := by omega
      rw [h0', mul_zero] at hkL; omega
    have hkL_comm : kL * dL = dL * kL := mul_comm kL dL
    have hkL_le : kL * dL ≤ u := by omega
    refine ⟨kL, hkL_pos, hkL_le, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hzL
      have hz_lt_u : z < u := (Finset.mem_filter.mp hzL).2
      have hm_le_z : m ≤ z := Finset.min'_le L z hzL
      rcases (hL_clean z hzL).1 with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have h0' : q = 0 := by omega
        rw [h0', mul_zero] at hq; omega
      have hq_le : q ≤ kL := by
        have : dL * q ≤ dL * kL := by omega
        exact Nat.le_of_mul_le_mul_left this hdL_pos
      refine ⟨q, ⟨hq_pos, hq_le⟩, ?_⟩
      have hcomm : q * dL = dL * q := mul_comm q dL
      omega
    · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
      rcases lt_or_eq_of_le htk with hlt | heq
      · have hmul : t * dL < kL * dL := Nat.mul_lt_mul_of_pos_right hlt hdL_pos
        have hltm : t * dL < u - m := by omega
        have htd_pos : 0 < t * dL := Nat.mul_pos (by omega) hdL_pos
        exact Finset.mem_filter.mpr ⟨hm_inter t ht1 hltm, by omega⟩
      · rw [heq]
        have : u - kL * dL = m := by omega
        rw [this]; exact hm_L
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · set l₁ := L.max' hL
      set r₁ := R.min' hR
      set dL := u - l₁
      set dR := r₁ - u
      have hl₁_A : l₁ ∈ A := (Finset.mem_filter.mp (Finset.max'_mem L hL)).1
      have hl₁_lt_u : l₁ < u := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
      have hr₁_A : r₁ ∈ A := (Finset.mem_filter.mp (Finset.min'_mem R hR)).1
      have hu_lt_r₁ : u < r₁ := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
      by_cases hdeq : dL = dR
      · exfalso
        apply hnot
        rcases hL_struct hL with ⟨kL, _, hkL_le, hL_eq⟩
        rcases hR_struct hR with ⟨kR, _, hR_eq⟩
        refine ⟨u - kL * dL, dL, kL + kR + 1, by omega, ?_⟩
        ext z
        rw [ap_mem_iff]
        constructor
        · intro hzA
          rcases lt_trichotomy z u with hlt | rfl | hgt
          · have hzL : z ∈ L := Finset.mem_filter.mpr ⟨hzA, hlt⟩
            rw [hL_eq, Finset.mem_image] at hzL
            rcases hzL with ⟨t, ht, rfl⟩
            rw [Finset.mem_Icc] at ht
            refine ⟨kL - t, by omega, ?_⟩
            have h1 : (kL - t) * dL + t * dL = kL * dL := by
              rw [← Nat.add_mul, Nat.sub_add_cancel ht.2]
            omega
          · exact ⟨kL, by omega, by omega⟩
          · have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hzA, hgt⟩
            rw [hR_eq, Finset.mem_image] at hzR
            rcases hzR with ⟨t, ht, rfl⟩
            rw [Finset.mem_Icc] at ht
            refine ⟨kL + t, by omega, ?_⟩
            have : (kL + t) * dL = kL * dL + t * dR := by rw [← hdeq]; ring
            omega
        · rintro ⟨i, hi, rfl⟩
          rcases lt_trichotomy i kL with hlt | heq | hgt
          · have hmem : u - (kL - i) * dL ∈ L := by
              rw [hL_eq, Finset.mem_image]
              exact ⟨kL - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
            have h1 : (kL - i) * dL + i * dL = kL * dL := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
            have heq' : u - kL * dL + i * dL = u - (kL - i) * dL := by omega
            rw [heq']; exact (Finset.mem_filter.mp hmem).1
          · rw [heq]
            have : u - kL * dL + kL * dL = u := by omega
            rw [this]; exact hu
          · have hmem : u + (i - kL) * dR ∈ R := by
              rw [hR_eq, Finset.mem_image]
              exact ⟨i - kL, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
            have h1 : (i - kL) * dL + kL * dL = i * dL := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgt)]
            have heq' : u - kL * dL + i * dL = u + (i - kL) * dR := by rw [← hdeq]; omega
            rw [heq']; exact (Finset.mem_filter.mp hmem).1
      · refine ⟨l₁, hl₁_A, r₁, hr₁_A, by omega, by omega, by omega, ?_⟩
        intro P hP hPA ⟨huP, hl₁P, hr₁P⟩
        rcases hP with ⟨a, dP, k, hdP, rfl⟩
        have ⟨hprev_mem, hprev_ge⟩ := ap_prev_mem hdP hl₁P huP hl₁_lt_u
        have hprev_L : u - dP ∈ L := Finset.mem_filter.mpr ⟨hPA hprev_mem, by omega⟩
        have hdP_L : dP = dL := by
          have := Finset.le_max' L (u - dP) hprev_L; omega
        have ⟨hnext_mem, hnext_le⟩ := ap_next_mem hdP huP hr₁P hu_lt_r₁
        have hnext_R : u + dP ∈ R := Finset.mem_filter.mpr ⟨hPA hnext_mem, by omega⟩
        have hdP_R : dP = dR := by
          have := Finset.min'_le R (u + dP) hnext_R; omega
        exact hdeq (hdP_L.symm.trans hdP_R)
    · exfalso; apply hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hR
      rcases hL_struct hL with ⟨kL, _, hkL_le, hL_eq⟩
      set dL := u - L.max' hL
      have hl₁_lt_u : L.max' hL < u := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
      refine ⟨u - kL * dL, dL, kL + 1, by omega, ?_⟩
      ext z; rw [ap_mem_iff]
      constructor
      · intro hzA
        rcases lt_trichotomy z u with hlt | rfl | hgt
        · have hzL : z ∈ L := Finset.mem_filter.mpr ⟨hzA, hlt⟩
          rw [hL_eq, Finset.mem_image] at hzL
          rcases hzL with ⟨t, ht, rfl⟩
          rw [Finset.mem_Icc] at ht
          refine ⟨kL - t, by omega, ?_⟩
          have h1 : (kL - t) * dL + t * dL = kL * dL := by
            rw [← Nat.add_mul, Nat.sub_add_cancel ht.2]
          omega
        · exact ⟨kL, by omega, by omega⟩
        · exfalso
          have : z ∈ R := Finset.mem_filter.mpr ⟨hzA, hgt⟩
          rw [hR] at this; simp at this
      · rintro ⟨i, hi, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · have hmem : u - (kL - i) * dL ∈ L := by
            rw [hL_eq, Finset.mem_image]
            exact ⟨kL - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
          have h1 : (kL - i) * dL + i * dL = kL * dL := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
          have heq' : u - kL * dL + i * dL = u - (kL - i) * dL := by omega
          rw [heq']; exact (Finset.mem_filter.mp hmem).1
        · rw [heq]
          have : u - kL * dL + kL * dL = u := by omega
          rw [this]; exact hu
  · exfalso; apply hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hL
    by_cases hR : R.Nonempty
    · rcases hR_struct hR with ⟨kR, _, hR_eq⟩
      set dR := R.min' hR - u
      have hu_lt_r₁ : u < R.min' hR := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
      refine ⟨u, dR, kR + 1, by omega, ?_⟩
      ext z; rw [ap_mem_iff]
      constructor
      · intro hzA
        rcases lt_trichotomy z u with hlt | rfl | hgt
        · exfalso
          have : z ∈ L := Finset.mem_filter.mpr ⟨hzA, hlt⟩
          rw [hL] at this; simp at this
        · exact ⟨0, by omega, by simp⟩
        · have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hzA, hgt⟩
          rw [hR_eq, Finset.mem_image] at hzR
          rcases hzR with ⟨t, ht, rfl⟩
          rw [Finset.mem_Icc] at ht
          exact ⟨t, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simpa using hu
        · have hmem : u + i * dR ∈ R := by
            rw [hR_eq, Finset.mem_image]
            exact ⟨i, Finset.mem_Icc.mpr ⟨hpos, by omega⟩, rfl⟩
          exact (Finset.mem_filter.mp hmem).1
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      refine ⟨u, 1, 1, by omega, ?_⟩
      ext z; rw [ap_mem_iff]
      constructor
      · intro hzA
        rcases lt_trichotomy z u with hlt | rfl | hgt
        · exfalso; have : z ∈ L := Finset.mem_filter.mpr ⟨hzA, hlt⟩
          rw [hL] at this; simp at this
        · exact ⟨0, by omega, by simp⟩
        · exfalso; have : z ∈ R := Finset.mem_filter.mpr ⟨hzA, hgt⟩
          rw [hR] at this; simp at this
      · rintro ⟨i, hi, rfl⟩
        have : i = 0 := by omega
        subst this; simpa using hu

/-! ## Theorem 2: Exact Endpoint Starred Bound (All `N ≥ 1`) -/

lemma zero_d_md_not_ap {d m : ℕ} (hd : 0 < d) (hm : 3 ≤ m) :
    ¬ IsAP ({0, d, m * d} : Finset ℕ) := by
  rintro ⟨a, dP, k, hdP, heq⟩
  have h0 : 0 ∈ ({0, d, m * d} : Finset ℕ) := by simp
  have hd_mem : d ∈ ({0, d, m * d} : Finset ℕ) := by simp
  have hmd_mem : m * d ∈ ({0, d, m * d} : Finset ℕ) := by simp
  rw [heq] at h0 hd_mem hmd_mem
  have ⟨hnext_mem, hnext_le⟩ := ap_next_mem hdP h0 hd_mem hd
  rw [← heq] at hnext_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnext_mem
  have hdP_eq : dP = d := by
    rcases hnext_mem with h1 | h2 | h3
    · omega
    · omega
    · have : 3 * d ≤ m * d := Nat.mul_le_mul_right d hm
      omega
  rw [hdP_eq] at *
  have ⟨_, hinter⟩ := ap_intermediate_mem hd h0 hmd_mem (by omega)
  have h2d : 0 + 2 * d ∈ (Finset.range k).image (fun i => a + i * d) :=
    hinter 2 (by nlinarith)
  rw [← heq] at h2d
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2d
  rcases h2d with h1 | h2 | h3
  · omega
  · omega
  · have : 3 * d ≤ m * d := Nat.mul_le_mul_right d hm
    omega

lemma ap_zero_start {A : Finset ℕ} {a d k : ℕ}
    (hA : A = (Finset.range k).image (fun i => a + i * d)) (h0 : 0 ∈ A) : a = 0 := by
  rw [hA, ap_mem_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  omega

theorem endpoint_starred_bound (N : ℕ) (hN : 1 ≤ N) (F : Finset (Finset ℕ))
    (hF : WellIntersectingAP N F) (h0 : ∀ A ∈ F, 0 ∈ A) :
    F.card ≤ N.choose 2 + 1 := by
  classical
  let F_small := F.filter (fun A => A.card ≤ 2)
  let F_big := F.filter (fun A => 3 ≤ A.card)
  have hpart : F.card = F_small.card + F_big.card := by
    have hdisj : Disjoint F_small F_big := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : F_small ∪ F_big = F := by
      ext A
      simp only [F_small, F_big, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hc : A.card ≤ 2
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall : F_small.card ≤ N := by
    let ψ : Finset ℕ → ℕ := fun A =>
      if h : (A.erase 0).Nonempty then (A.erase 0).min' h else 0
    have hmaps : ∀ A ∈ F_small, ψ A ∈ Finset.range N := by
      intro A hA
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      simp only [ψ]
      split_ifs with hne
      · exact hF.1 A hAF (Finset.mem_of_mem_erase (Finset.min'_mem _ hne))
      · exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn ψ (F_small : Set (Finset ℕ)) := by
      intro A hA B hB heq
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      have hAc : A.card ≤ 2 := (Finset.mem_filter.mp hA).2
      have hBc : B.card ≤ 2 := (Finset.mem_filter.mp hB).2
      have h0A : 0 ∈ A := h0 A hAF
      have h0B : 0 ∈ B := h0 B hBF
      have hA_erase_card : (A.erase 0).card ≤ 1 := by
        have := Finset.card_erase_of_mem h0A; omega
      have hB_erase_card : (B.erase 0).card ≤ 1 := by
        have := Finset.card_erase_of_mem h0B; omega
      by_cases hAne : (A.erase 0).Nonempty <;> by_cases hBne : (B.erase 0).Nonempty
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have hAm := Finset.min'_mem _ hAne
        have hBm := Finset.min'_mem _ hBne
        have hAeq : A.erase 0 = {(A.erase 0).min' hAne} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hAm, fun x hx => ?_⟩
          by_contra hne
          have h2 : ({x, (A.erase 0).min' hAne} : Finset ℕ).card ≤ (A.erase 0).card :=
            Finset.card_le_card (by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact hx
              · exact hAm)
          rw [Finset.card_pair hne] at h2; omega
        have hBeq : B.erase 0 = {(B.erase 0).min' hBne} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hBm, fun x hx => ?_⟩
          by_contra hne
          have h2 : ({x, (B.erase 0).min' hBne} : Finset ℕ).card ≤ (B.erase 0).card :=
            Finset.card_le_card (by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact hx
              · exact hBm)
          rw [Finset.card_pair hne] at h2; omega
        rw [← Finset.insert_erase h0A, ← Finset.insert_erase h0B, hAeq, hBeq, heq]
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have := Finset.min'_mem _ hAne
        rw [heq] at this
        exact ((Finset.mem_erase.mp this).1 rfl).elim
      · simp only [ψ, hAne, hBne, ↓reduceDIte] at heq
        have := Finset.min'_mem _ hBne
        rw [← heq] at this
        exact ((Finset.mem_erase.mp this).1 rfl).elim
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne hBne
        rw [← Finset.insert_erase h0A, ← Finset.insert_erase h0B, hAne, hBne]
    calc F_small.card ≤ (Finset.range N).card := Finset.card_le_card_of_injOn ψ hmaps hinj
      _ = N := Finset.card_range N
  let U := (Finset.range N).erase 0
  have hU_card : U.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  have hφ_exists : ∀ A ∈ F_big, ∃ P : Finset ℕ,
      P ∈ U.powersetCard 2 ∧ P ⊆ A.erase 0 ∧
      (A.card = 3 → P = A.erase 0) ∧
      (4 ≤ A.card → ¬ IsAP A → ∀ Q : Finset ℕ, IsAP Q → Q ⊆ A → ¬ (0 ∈ Q ∧ P ⊆ Q)) ∧
      (4 ≤ A.card → IsAP A → ∃ d : ℕ, 0 < d ∧
        A = (Finset.range A.card).image (fun i => i * d) ∧ P = {d, (A.card - 1) * d}) := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hAc : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
    have h0A : 0 ∈ A := h0 A hAF
    have hAU : A.erase 0 ⊆ U := Finset.erase_subset_erase 0 (hF.1 A hAF)
    by_cases h3 : A.card = 3
    · refine ⟨A.erase 0, ?_, Subset.rfl, fun _ => rfl, fun h4 => by omega, fun h4 => by omega⟩
      rw [Finset.mem_powersetCard]
      refine ⟨hAU, ?_⟩
      rw [Finset.card_erase_of_mem h0A, h3]
    · have h4 : 4 ≤ A.card := by omega
      have hA1 : 3 ≤ A.card - 1 := by omega
      by_cases hap : IsAP A
      · rcases hap with ⟨a, d, k, hd, hAeq⟩
        have ha0 : a = 0 := ap_zero_start hAeq h0A
        subst ha0
        have hk : A.card = k := isAP_card hd hAeq
        have hAeq' : A = (Finset.range A.card).image (fun i => i * d) := by
          rw [hk, hAeq]; simp
        let P : Finset ℕ := {d, (A.card - 1) * d}
        have hd_mem : d ∈ A.erase 0 := by
          refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
          have hmem : d ∈ (Finset.range A.card).image (fun i => i * d) :=
            Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by ring⟩
          rwa [← hAeq'] at hmem
        have hmd_mem : (A.card - 1) * d ∈ A.erase 0 := by
          refine Finset.mem_erase.mpr ⟨by nlinarith, ?_⟩
          have hmem : (A.card - 1) * d ∈ (Finset.range A.card).image (fun i => i * d) :=
            Finset.mem_image.mpr ⟨A.card - 1, Finset.mem_range.mpr (by omega), rfl⟩
          rwa [← hAeq'] at hmem
        have hP_sub : P ⊆ A.erase 0 := by
          intro z hz; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hne : d ≠ (A.card - 1) * d := by nlinarith
        refine ⟨P, ?_, hP_sub, fun h => by omega, fun _ hn => (hn ⟨0, d, k, hd, hAeq⟩).elim,
          fun _ _ => ⟨d, hd, hAeq', rfl⟩⟩
        rw [Finset.mem_powersetCard]
        exact ⟨hP_sub.trans hAU, Finset.card_pair hne⟩
      · rcases exists_private_bad_pair A 0 h0A hap with ⟨x, hxA, y, hyA, hx0, hy0, hxy, hpriv⟩
        let P : Finset ℕ := {x, y}
        have hP_sub : P ⊆ A.erase 0 := by
          intro z hz; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hx0, hxA⟩
          · exact Finset.mem_erase.mpr ⟨hy0, hyA⟩
        refine ⟨P, ?_, hP_sub, fun h => by omega, ?_, fun _ h => (hap h).elim⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨hP_sub.trans hAU, Finset.card_pair (ne_of_lt hxy)⟩
        · intro _ _ Q hQ hQA ⟨h0Q, hPQ⟩
          exact hpriv Q hQ hQA ⟨h0Q, hPQ (by simp [P]), hPQ (by simp [P])⟩
  choose φ hφ_mem hφ_sub hφ_3 hφ_nonap hφ_ap using hφ_exists
  have hbig : F_big.card ≤ (N - 1).choose 2 := by
    have hmaps : ∀ A ∈ F_big, (if h : A ∈ F_big then φ A h else ∅) ∈ U.powersetCard 2 := by
      intro A hA; simp [hA, hφ_mem A hA]
    have hinj : Set.InjOn (fun A => if h : A ∈ F_big then φ A h else ∅) (F_big : Set (Finset ℕ)) := by
      intro A hA B hB heq
      have hA' : A ∈ F_big := hA
      have hB' : B ∈ F_big := hB
      simp only [hA', hB', ↓reduceDIte] at heq
      by_contra hne
      have hAF : A ∈ F := (Finset.mem_filter.mp hA').1
      have hBF : B ∈ F := (Finset.mem_filter.mp hB').1
      have hAc : 3 ≤ A.card := (Finset.mem_filter.mp hA').2
      have hBc : 3 ≤ B.card := (Finset.mem_filter.mp hB').2
      have h0A : 0 ∈ A := h0 A hAF
      have h0B : 0 ∈ B := h0 B hBF
      have hAB_ap : IsAP (A ∩ B) := (hF.2 A hAF B hBF hne).2
      have h0AB : 0 ∈ A ∩ B := Finset.mem_inter.mpr ⟨h0A, h0B⟩
      have hP_AB : φ A hA' ⊆ A ∩ B := by
        intro z hz
        have hzA : z ∈ A := Finset.mem_of_mem_erase (hφ_sub A hA' hz)
        rw [heq] at hz
        have hzB : z ∈ B := Finset.mem_of_mem_erase (hφ_sub B hB' hz)
        exact Finset.mem_inter.mpr ⟨hzA, hzB⟩
      by_cases hA3 : A.card = 3
      · by_cases hB3 : B.card = 3
        · have h1 := hφ_3 A hA' hA3
          have h2 := hφ_3 B hB' hB3
          have hE : A.erase 0 = B.erase 0 := by rw [← h1, ← h2, heq]
          exact hne (by rw [← Finset.insert_erase h0A, ← Finset.insert_erase h0B, hE])
        · have hB4 : 4 ≤ B.card := by omega
          by_cases hBap : IsAP B
          · rcases hφ_ap B hB' hB4 hBap with ⟨d, hd, _, hφB⟩
            have hAeq : A = {0, d, (B.card - 1) * d} := by
              have h1 : A.erase 0 = {d, (B.card - 1) * d} := by
                rw [← hφ_3 A hA' hA3, heq, hφB]
              rw [← Finset.insert_erase h0A, h1]
            have hA_sub_B : A ⊆ B := by
              intro z hz
              rw [hAeq] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact h0B
              · exact Finset.mem_of_mem_erase (hφ_sub B hB' (by rw [hφB]; simp))
              · exact Finset.mem_of_mem_erase (hφ_sub B hB' (by rw [hφB]; simp))
            have hAB_eq : A ∩ B = A := Finset.inter_eq_left.mpr hA_sub_B
            rw [hAB_eq, hAeq] at hAB_ap
            exact zero_d_md_not_ap hd (by omega : 3 ≤ B.card - 1) hAB_ap
          · exact hφ_nonap B hB' hB4 hBap (A ∩ B) hAB_ap Finset.inter_subset_right
              ⟨h0AB, by rw [← heq]; exact hP_AB⟩
      · have hA4 : 4 ≤ A.card := by omega
        by_cases hAap : IsAP A
        · by_cases hB3 : B.card = 3
          · rcases hφ_ap A hA' hA4 hAap with ⟨d, hd, _, hφA⟩
            have hBeq : B = {0, d, (A.card - 1) * d} := by
              have h1 : B.erase 0 = {d, (A.card - 1) * d} := by
                rw [← hφ_3 B hB' hB3, ← heq, hφA]
              rw [← Finset.insert_erase h0B, h1]
            have hB_sub_A : B ⊆ A := by
              intro z hz
              rw [hBeq] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact h0A
              · exact Finset.mem_of_mem_erase (hφ_sub A hA' (by rw [hφA]; simp))
              · exact Finset.mem_of_mem_erase (hφ_sub A hA' (by rw [hφA]; simp))
            have hAB_eq : A ∩ B = B := Finset.inter_eq_right.mpr hB_sub_A
            rw [hAB_eq, hBeq] at hAB_ap
            exact zero_d_md_not_ap hd (by omega : 3 ≤ A.card - 1) hAB_ap
          · have hB4 : 4 ≤ B.card := by omega
            by_cases hBap : IsAP B
            · rcases hφ_ap A hA' hA4 hAap with ⟨dA, hdA, hAeq, hφA⟩
              rcases hφ_ap B hB' hB4 hBap with ⟨dB, hdB, hBeq, hφB⟩
              have hpair : ({dA, (A.card - 1) * dA} : Finset ℕ) = {dB, (B.card - 1) * dB} := by
                rw [← hφA, ← hφB, heq]
              have hA1 : 3 ≤ A.card - 1 := by omega
              have hB1 : 3 ≤ B.card - 1 := by omega
              have hdA_lt : dA < (A.card - 1) * dA := by nlinarith
              have hdB_lt : dB < (B.card - 1) * dB := by nlinarith
              have hminA : ({dA, (A.card - 1) * dA} : Finset ℕ).min' (by simp) = dA := by
                apply le_antisymm
                · exact Finset.min'_le _ dA (by simp)
                · apply Finset.le_min'; intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega
              have hminB : ({dB, (B.card - 1) * dB} : Finset ℕ).min' (by simp) = dB := by
                apply le_antisymm
                · exact Finset.min'_le _ dB (by simp)
                · apply Finset.le_min'; intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega
              have hmaxA : ({dA, (A.card - 1) * dA} : Finset ℕ).max' (by simp) = (A.card - 1) * dA := by
                apply le_antisymm
                · apply Finset.max'_le; intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega
                · exact Finset.le_max' _ _ (by simp)
              have hmaxB : ({dB, (B.card - 1) * dB} : Finset ℕ).max' (by simp) = (B.card - 1) * dB := by
                apply le_antisymm
                · apply Finset.max'_le; intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega
                · exact Finset.le_max' _ _ (by simp)
              have hd_eq : dA = dB := by rw [← hminA, ← hminB]; simp [hpair]
              have hmax_eq : (A.card - 1) * dA = (B.card - 1) * dB := by
                rw [← hmaxA, ← hmaxB]; simp [hpair]
              rw [hd_eq] at hmax_eq
              have hcard_eq : A.card = B.card := by
                have := Nat.eq_of_mul_eq_mul_right hdB hmax_eq; omega
              exact hne (by rw [hAeq, hBeq, hd_eq, hcard_eq])
            · exact hφ_nonap B hB' hB4 hBap (A ∩ B) hAB_ap Finset.inter_subset_right
                ⟨h0AB, by rw [← heq]; exact hP_AB⟩
        · exact hφ_nonap A hA' hA4 hAap (A ∩ B) hAB_ap Finset.inter_subset_left ⟨h0AB, hP_AB⟩
    calc F_big.card ≤ (U.powersetCard 2).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (N - 1).choose 2 := by rw [Finset.card_powersetCard, hU_card]
  have hchoose : N + (N - 1).choose 2 = N.choose 2 + 1 := by
    cases N with
    | zero => omega
    | succ m =>
      have h1 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
      rw [Nat.choose_one_right] at h1
      have h2 : m + 1 - 1 = m := by omega
      rw [h2, h1]
      omega
  omega

/-! ## Theorem 3: Hole-at-`u` AP Size Bound & Avoider Deficit (All `N`) -/

theorem hole_avoiding_ap_card_le (N u : ℕ) (hu : u < N) (P : Finset ℕ)
    (hP_sub : P ⊆ Finset.range N) (hP_ap : IsAP P) (hu_not : u ∉ P) :
    P.card ≤ max (max u (N - 1 - u)) ((N + 1) / 2) := by
  rcases hP_ap with ⟨a, d, k, hd, rfl⟩
  rw [Finset.card_image_of_injective _ (ap_step_injective a d hd), Finset.card_range]
  by_cases hk1 : k ≤ 1
  · have : 1 ≤ (N + 1) / 2 := by omega
    omega
  have hk2 : 2 ≤ k := by omega
  have hlast : a + (k - 1) * d < N := by
    apply Finset.mem_range.mp
    apply hP_sub
    rw [ap_mem_iff]
    exact ⟨k - 1, by omega, rfl⟩
  by_cases hd2 : 2 ≤ d
  · have : (k - 1) * 2 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd2
    have : k ≤ (N + 1) / 2 := by omega
    exact le_trans this (le_max_right _ _)
  · have hd1 : d = 1 := by omega
    subst hd1
    by_cases hlt : a + (k - 1) < u
    · have : k ≤ u := by omega
      exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
    · have ha_gt : u < a := by
        by_contra hle
        push Not at hle
        apply hu_not
        rw [ap_mem_iff]
        exact ⟨u - a, by omega, by omega⟩
      have : k ≤ N - 1 - u := by omega
      exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))

theorem nonstarred_complement_sum_ge (N u : ℕ) (hu : u < N) (B₁ B₂ : Finset ℕ)
    (hB₁ : B₁ ⊆ (Finset.range N).erase u) (hB₂ : B₂ ⊆ (Finset.range N).erase u)
    (hap : IsAP (B₁ ∩ B₂)) :
    (N - 1) - max (max u (N - 1 - u)) ((N + 1) / 2) ≤
      (((Finset.range N).erase u) \ B₁).card + (((Finset.range N).erase u) \ B₂).card := by
  set U := (Finset.range N).erase u
  have hU_card : U.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
  have hinter_sub_U : B₁ ∩ B₂ ⊆ U := Finset.inter_subset_left.trans hB₁
  have hinter_sub_range : B₁ ∩ B₂ ⊆ Finset.range N :=
    hinter_sub_U.trans (Finset.erase_subset u _)
  have hu_not : u ∉ B₁ ∩ B₂ := fun h => (Finset.mem_erase.mp (hinter_sub_U h)).1 rfl
  have hinter_le := hole_avoiding_ap_card_le N u hu (B₁ ∩ B₂) hinter_sub_range hap hu_not
  have hsdiff_eq : U \ (B₁ ∩ B₂) = (U \ B₁) ∪ (U \ B₂) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
  have hcard_sdiff : (U \ (B₁ ∩ B₂)).card + (B₁ ∩ B₂).card = U.card := by
    have := Finset.card_sdiff_add_card_inter U (B₁ ∩ B₂)
    rwa [Finset.inter_eq_right.mpr hinter_sub_U] at this
  have hunion_le : (U \ (B₁ ∩ B₂)).card ≤ (U \ B₁).card + (U \ B₂).card := by
    rw [hsdiff_eq]; exact Finset.card_union_le _ _
  omega

theorem tau_ge3_starred_triples_bound (N u : ℕ) (hu : u < N) (F : Finset (Finset ℕ))
    (hF : WellIntersectingAP N F)
    (B₁ B₂ : Finset ℕ) (hB₁F : B₁ ∈ F) (hB₂F : B₂ ∈ F) (hne : B₁ ≠ B₂)
    (hu₁ : u ∉ B₁) (hu₂ : u ∉ B₂) :
    (F.filter (fun A => u ∈ A ∧ A.card = 3)).card ≤
      (N - 1).choose 2 -
        (((N - 1) - max (max u (N - 1 - u)) ((N + 1) / 2) + 1) / 2).choose 2 := by
  classical
  set U := (Finset.range N).erase u
  have hU_card : U.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hu), Finset.card_range]
  have hB₁U : B₁ ⊆ U := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hu₁ (h ▸ hx), hF.1 B₁ hB₁F hx⟩
  have hB₂U : B₂ ⊆ U := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hu₂ (h ▸ hx), hF.1 B₂ hB₂F hx⟩
  have hsum := nonstarred_complement_sum_ge N u hu B₁ B₂ hB₁U hB₂U (hF.2 B₁ hB₁F B₂ hB₂F hne).2
  change (N - 1) - max (max u (N - 1 - u)) ((N + 1) / 2) ≤ (U \ B₁).card + (U \ B₂).card at hsum
  set m := ((N - 1) - max (max u (N - 1 - u)) ((N + 1) / 2) + 1) / 2
  have hexists : ∃ B ∈ F, u ∉ B ∧ m ≤ (U \ B).card := by
    by_cases h1 : m ≤ (U \ B₁).card
    · exact ⟨B₁, hB₁F, hu₁, h1⟩
    · exact ⟨B₂, hB₂F, hu₂, by omega⟩
  rcases hexists with ⟨B, hBF, huB, hm_le⟩
  set F₃ := F.filter (fun A => u ∈ A ∧ A.card = 3)
  let S := U.powersetCard 2 \ (U \ B).powersetCard 2
  have hmaps : ∀ A ∈ F₃, A.erase u ∈ S := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have huA : u ∈ A := (Finset.mem_filter.mp hA).2.1
    have hAc : A.card = 3 := (Finset.mem_filter.mp hA).2.2
    rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.erase_subset_erase u (hF.1 A hAF), by rw [Finset.card_erase_of_mem huA, hAc]⟩, ?_⟩
    rintro ⟨hsub, _⟩
    have hneAB : A ≠ B := fun h => huB (h ▸ huA)
    rcases (hF.2 A hAF B hBF hneAB).1 with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have hxu : x ≠ u := fun h => huB (h ▸ hx.2)
    have hx_erase : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hx.1⟩
    exact (Finset.mem_sdiff.mp (hsub hx_erase)).2 hx.2
  have hinj : Set.InjOn (fun A : Finset ℕ => A.erase u) (F₃ : Set (Finset ℕ)) := by
    intro A hA C hC heq
    dsimp only at heq
    have huA : u ∈ A := (Finset.mem_filter.mp hA).2.1
    have huC : u ∈ C := (Finset.mem_filter.mp hC).2.1
    rw [← Finset.insert_erase huA, ← Finset.insert_erase huC, heq]
  have hcard_le : F₃.card ≤ S.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hsub_pow : (U \ B).powersetCard 2 ⊆ U.powersetCard 2 :=
    Finset.powersetCard_mono Finset.sdiff_subset
  have hS_card : S.card + ((U \ B).powersetCard 2).card = (U.powersetCard 2).card := by
    have := Finset.card_sdiff_add_card_inter (U.powersetCard 2) ((U \ B).powersetCard 2)
    rwa [Finset.inter_eq_right.mpr hsub_pow] at this
  rw [Finset.card_powersetCard, Finset.card_powersetCard, hU_card] at hS_card
  have hmono : m.choose 2 ≤ (U \ B).card.choose 2 := Nat.choose_le_choose 2 hm_le
  omega

/-! ## Theorem 5: Interior-AP Avoider Killing (All `N`) -/

theorem interior_ap_avoider_misses_triple_right (a d k i : ℕ) (hd : 0 < d)
    (hi1 : 1 ≤ i) (hi2 : i + 2 < k) (B : Finset ℕ)
    (hu_not : a + i * d ∉ B)
    (hap : IsAP (((Finset.range k).image (fun j => a + j * d)) ∩ B)) :
    ¬ (a + (i - 1) * d ∈ B ∧ a + (i + 1) * d ∈ B ∧ a + (i + 2) * d ∈ B) := by
  rintro ⟨hprev, hnext, hnext2⟩
  let A := (Finset.range k).image (fun j => a + j * d)
  have h1 : a + (i - 1) * d ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨ap_mem_iff.mpr ⟨i - 1, by omega, rfl⟩, hprev⟩
  have h2 : a + (i + 1) * d ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨ap_mem_iff.mpr ⟨i + 1, by omega, rfl⟩, hnext⟩
  have h3 : a + (i + 2) * d ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨ap_mem_iff.mpr ⟨i + 2, by omega, rfl⟩, hnext2⟩
  rcases hap with ⟨aP, dP, kP, hdP, hPeq⟩
  rw [hPeq] at h1 h2 h3
  have hdiv_d : dP ∣ d := by
    have ⟨hdvd, _⟩ := ap_intermediate_mem hdP h2 h3
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a)
    have hsub : a + (i + 2) * d - (a + (i + 1) * d) = d := by
      have : (i + 2) * d = (i + 1) * d + d := by ring
      omega
    rwa [hsub] at hdvd
  rcases hdiv_d with ⟨m, hm⟩
  have ⟨_, hinter⟩ := ap_intermediate_mem hdP h1 h2
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a)
  have h1eq : (i - 1) * d + d = i * d := by
    calc (i - 1) * d + d = (i - 1 + 1) * d := by ring
      _ = i * d := by rw [Nat.sub_add_cancel hi1]
  have hu_mem : a + (i - 1) * d + m * dP ∈ (Finset.range kP).image (fun j => aP + j * dP) := by
    apply hinter m
    have h2eq : (i + 1) * d = i * d + d := by ring
    nlinarith
  rw [← hPeq] at hu_mem
  have hu_eq : a + (i - 1) * d + m * dP = a + i * d := by nlinarith
  rw [hu_eq] at hu_mem
  exact hu_not (Finset.mem_inter.mp hu_mem).2

theorem interior_ap_avoider_misses_triple_left (a d k i : ℕ) (hd : 0 < d)
    (hi2 : 2 ≤ i) (hi1 : i + 1 < k) (B : Finset ℕ)
    (hu_not : a + i * d ∉ B)
    (hap : IsAP (((Finset.range k).image (fun j => a + j * d)) ∩ B)) :
    ¬ (a + (i - 2) * d ∈ B ∧ a + (i - 1) * d ∈ B ∧ a + (i + 1) * d ∈ B) := by
  rintro ⟨hprev2, hprev, hnext⟩
  let A := (Finset.range k).image (fun j => a + j * d)
  have h0 : a + (i - 2) * d ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨ap_mem_iff.mpr ⟨i - 2, by omega, rfl⟩, hprev2⟩
  have h1 : a + (i - 1) * d ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨ap_mem_iff.mpr ⟨i - 1, by omega, rfl⟩, hprev⟩
  have h2 : a + (i + 1) * d ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨ap_mem_iff.mpr ⟨i + 1, by omega, rfl⟩, hnext⟩
  rcases hap with ⟨aP, dP, kP, hdP, hPeq⟩
  rw [hPeq] at h0 h1 h2
  have h01 : (i - 2) * d + d = (i - 1) * d := by
    calc (i - 2) * d + d = (i - 2 + 1) * d := by ring
      _ = (i - 1) * d := by congr 1; omega
  have hdiv_d : dP ∣ d := by
    have ⟨hdvd, _⟩ := ap_intermediate_mem hdP h0 h1 (by omega)
    have hsub : a + (i - 1) * d - (a + (i - 2) * d) = d := by omega
    rwa [hsub] at hdvd
  rcases hdiv_d with ⟨m, hm⟩
  have ⟨_, hinter⟩ := ap_intermediate_mem hdP h1 h2
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a)
  have h1eq : (i - 1) * d + d = i * d := by
    calc (i - 1) * d + d = (i - 1 + 1) * d := by ring
      _ = i * d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have hu_mem : a + (i - 1) * d + m * dP ∈ (Finset.range kP).image (fun j => aP + j * dP) := by
    apply hinter m
    have h2eq : (i + 1) * d = i * d + d := by ring
    nlinarith
  rw [← hPeq] at hu_mem
  have hu_eq : a + (i - 1) * d + m * dP = a + i * d := by nlinarith
  rw [hu_eq] at hu_mem
  exact hu_not (Finset.mem_inter.mp hu_mem).2

end Erdos272W10

#print axioms Erdos272W10.exists_private_bad_pair
#print axioms Erdos272W10.endpoint_starred_bound
#print axioms Erdos272W10.hole_avoiding_ap_card_le
#print axioms Erdos272W10.nonstarred_complement_sum_ge
#print axioms Erdos272W10.tau_ge3_starred_triples_bound
#print axioms Erdos272W10.interior_ap_avoider_misses_triple_right
#print axioms Erdos272W10.interior_ap_avoider_misses_triple_left
