import Wave9A2Core

namespace E64Wave9Agent2

/-! ## Section 5: Theorem 3 — Unconditional Abelian Bi-Cayley Theorem & Index-2 Abelian Corollary -/

def evalAB {N : Type*} [AddCommGroup N] (a b : N) (p : ℤ × ℤ) : N :=
  p.1 • a + p.2 • b

lemma evalAB_sub {N : Type*} [AddCommGroup N] (a b : N) (p q : ℤ × ℤ) :
    evalAB a b p - evalAB a b q = evalAB a b (p.1 - q.1, p.2 - q.2) := by
  simp only [evalAB, sub_zsmul]; abel

lemma evalAB_add {N : Type*} [AddCommGroup N] (a b : N) (p q : ℤ × ℤ) :
    evalAB a b p + evalAB a b q = evalAB a b (p.1 + q.1, p.2 + q.2) := by
  simp only [evalAB, add_zsmul]; abel

lemma evalAB_neg {N : Type*} [AddCommGroup N] (a b : N) (p : ℤ × ℤ) :
    -evalAB a b p = evalAB a b (-p.1, -p.2) := by
  simp only [evalAB, neg_zsmul]; abel

lemma bicayley_of_coords {N : Type*} [AddCommGroup N] {a b : N}
    {m : ℕ} (hm : 2 ≤ m)
    (ev od : Fin m → ℤ × ℤ)
    (rel : ℤ × ℤ) (hrel : evalAB a b rel = 0)
    (forb : List (ℤ × ℤ))
    (hforb : ∀ p ∈ forb, evalAB a b p ≠ 0)
    (hinj_ev : ∀ i j : Fin m, i ≠ j → ((ev i).1 - (ev j).1, (ev i).2 - (ev j).2) ∈ forb)
    (hinj_od : ∀ i j : Fin m, i ≠ j → ((od i).1 - (od j).1, (od i).2 - (od j).2) ∈ forb)
    (hstep_f : ∀ i : Fin m,
      ((od i).1 - (ev i).1, (od i).2 - (ev i).2) ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℤ × ℤ)))
    (hstep_b : ∀ i : Fin m,
      let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let d : ℤ × ℤ := ((od i).1 - (ev j).1, (od i).2 - (ev j).2)
      d ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℤ × ℤ)) ∨
      (d.1 - rel.1, d.2 - rel.2) ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℤ × ℤ)) ∨
      (d.1 + rel.1, d.2 + rel.2) ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℤ × ℤ))) :
    HasSimpleCycleOfLen (biCayleyGraph N {0, a, b}) (2 * m) := by
  have hmemT : ∀ p : ℤ × ℤ, p ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℤ × ℤ)) →
      evalAB a b p ∈ ({0, a, b} : Set N) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · left; simp [evalAB]
    · right; left; simp [evalAB]
    · right; right; simp [evalAB]
  let f : Fin (2 * m) → N × Bool := fun i =>
    if i.val % 2 = 0 then (evalAB a b (ev ⟨i.val / 2, by omega⟩), false)
    else (evalAB a b (od ⟨i.val / 2, by omega⟩), true)
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    simp only [f] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, and_true] at hij
      by_contra hne
      have hdiv_ne : (⟨i.val / 2, by omega⟩ : Fin m) ≠ ⟨j.val / 2, by omega⟩ := by
        intro h; apply hne; ext; have hv : i.val / 2 = j.val / 2 := congr_arg Fin.val h; omega
      have hsub : evalAB a b ((ev ⟨i.val / 2, by omega⟩).1 - (ev ⟨j.val / 2, by omega⟩).1,
                              (ev ⟨i.val / 2, by omega⟩).2 - (ev ⟨j.val / 2, by omega⟩).2) = 0 := by
        rw [← evalAB_sub, hij, sub_self]
      exact hforb _ (hinj_ev _ _ hdiv_ne) hsub
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij; cases hij.2
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq] at hij; cases hij.2
    · simp only [hi, hj, ↓reduceIte, Prod.mk.injEq, and_true] at hij
      by_contra hne
      have hdiv_ne : (⟨i.val / 2, by omega⟩ : Fin m) ≠ ⟨j.val / 2, by omega⟩ := by
        intro h; apply hne; ext; have hv : i.val / 2 = j.val / 2 := congr_arg Fin.val h; omega
      have hsub : evalAB a b ((od ⟨i.val / 2, by omega⟩).1 - (od ⟨j.val / 2, by omega⟩).1,
                              (od ⟨i.val / 2, by omega⟩).2 - (od ⟨j.val / 2, by omega⟩).2) = 0 := by
        rw [← evalAB_sub, hij, sub_self]
      exact hforb _ (hinj_od _ _ hdiv_ne) hsub
  · intro i
    by_cases hi : i.val % 2 = 0
    · have hi1 : (i.val + 1) % (2 * m) % 2 ≠ 0 := by
        have hlt : i.val + 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      have hdiv : (i.val + 1) % (2 * m) / 2 = i.val / 2 := by
        have hlt : i.val + 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      simp only [biCayleyGraph, f, hi, hi1, ↓reduceIte]
      left; refine ⟨trivial, trivial, ?_⟩
      simp only [hdiv]; rw [evalAB_sub]
      exact hmemT _ (hstep_f ⟨i.val / 2, by omega⟩)
    · have hi1 : (i.val + 1) % (2 * m) % 2 = 0 := by
        by_cases hlt : i.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : i.val + 1 = 2 * m := by omega
          rw [this, Nat.mod_self]
      have hdiv : (i.val + 1) % (2 * m) / 2 = (i.val / 2 + 1) % m := by
        by_cases hlt : i.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hlt]
          have : i.val / 2 + 1 < m := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have h1 : i.val + 1 = 2 * m := by omega
          have h2 : i.val / 2 + 1 = m := by omega
          rw [h1, h2, Nat.mod_self, Nat.mod_self]
      simp only [biCayleyGraph, f, hi, hi1, ↓reduceIte]
      right; refine ⟨trivial, trivial, ?_⟩
      simp only [hdiv]; rw [evalAB_sub]
      set d : ℤ × ℤ := ((od ⟨i.val / 2, by omega⟩).1 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).1,
                         (od ⟨i.val / 2, by omega⟩).2 - (ev ⟨(i.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩).2)
      rcases hstep_b ⟨i.val / 2, by omega⟩ with h0 | hm | hp
      · exact hmemT _ h0
      · have heq : evalAB a b d = evalAB a b (d.1 - rel.1, d.2 - rel.2) := by
          rw [← evalAB_sub a b d rel, hrel, sub_zero]
        rw [heq]; exact hmemT _ hm
      · have heq : evalAB a b d = evalAB a b (d.1 + rel.1, d.2 + rel.2) := by
          rw [← evalAB_add a b d rel, hrel, add_zero]
        rw [heq]; exact hmemT _ hp

def symList (L : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  L ++ L.map (fun p => (-p.1, -p.2))

lemma evalAB_ne_zero_symList {N : Type*} [AddCommGroup N] {a b : N} {L : List (ℤ × ℤ)}
    (h : ∀ p ∈ L, evalAB a b p ≠ 0) : ∀ p ∈ symList L, evalAB a b p ≠ 0 := by
  intro p hp
  simp only [symList, List.mem_append, List.mem_map] at hp
  rcases hp with h1 | ⟨q, hq, rfl⟩
  · exact h p h1
  · rw [← evalAB_neg]; exact neg_ne_zero.mpr (h q hq)

/-- **Theorem 3a (Normalized Abelian Bi-Cayley Theorem)**. -/
theorem abelian_bicayley_zero_c4_c8_c16
    {N : Type*} [AddCommGroup N] {a b : N}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    HasSimpleCycleOfLen (biCayleyGraph N {0, a, b}) 4 ∨
    HasSimpleCycleOfLen (biCayleyGraph N {0, a, b}) 8 ∨
    HasSimpleCycleOfLen (biCayleyGraph N {0, a, b}) 16 := by
  let triv : List (ℤ × ℤ) := [(1, 0), (0, 1), (1, -1)]
  have htriv : ∀ p ∈ triv, evalAB a b p ≠ 0 := by
    intro p hp
    simp only [triv, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [evalAB] using ha
    · simpa [evalAB] using hb
    · simpa [evalAB, sub_eq_add_neg] using sub_ne_zero.mpr hab
  by_cases h2a : evalAB a b (2, 0) = 0
  · left; exact bicayley_of_coords (by omega) ![(0,0), (-1,0)] ![(0,0), (-1,0)]
      (2, 0) h2a (symList triv) (evalAB_ne_zero_symList htriv)
      (by decide) (by decide) (by decide) (by decide)
  by_cases h2b : evalAB a b (0, 2) = 0
  · left; exact bicayley_of_coords (by omega) ![(0,0), (0,-1)] ![(0,0), (0,-1)]
      (0, 2) h2b (symList triv) (evalAB_ne_zero_symList htriv)
      (by decide) (by decide) (by decide) (by decide)
  by_cases h2ab : evalAB a b (2, -2) = 0
  · left; exact bicayley_of_coords (by omega) ![(0,0), (1,-1)] ![(1,0), (2,-1)]
      (2, -2) h2ab (symList triv) (evalAB_ne_zero_symList htriv)
      (by decide) (by decide) (by decide) (by decide)
  by_cases hapb : evalAB a b (1, 1) = 0
  · left; exact bicayley_of_coords (by omega) ![(0,0), (-1,0)] ![(0,0), (-1,0)]
      (1, 1) hapb (symList triv) (evalAB_ne_zero_symList htriv)
      (by decide) (by decide) (by decide) (by decide)
  by_cases h2amb : evalAB a b (2, -1) = 0
  · left; exact bicayley_of_coords (by omega) ![(0,0), (-1,0)] ![(0,0), (-1,1)]
      (2, -1) h2amb (symList triv) (evalAB_ne_zero_symList htriv)
      (by decide) (by decide) (by decide) (by decide)
  by_cases ha2mb : evalAB a b (1, -2) = 0
  · left; exact bicayley_of_coords (by omega) ![(0,0), (0,-1)] ![(0,0), (1,-1)]
      (1, -2) ha2mb (symList triv) (evalAB_ne_zero_symList htriv)
      (by decide) (by decide) (by decide) (by decide)
  let c4L : List (ℤ × ℤ) := [(2, 0), (0, 2), (2, -2), (1, 1), (2, -1), (1, -2)] ++ triv
  have hc4L : ∀ p ∈ c4L, evalAB a b p ≠ 0 := by
    intro p hp
    simp only [c4L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | ht
    · exact h2a
    · exact h2b
    · exact h2ab
    · exact hapb
    · exact h2amb
    · exact ha2mb
    · exact htriv p ht
  by_cases ha2b : evalAB a b (1, 2) = 0
  · right; left; exact bicayley_of_coords (by omega)
      ![(0,0), (-1,0), (-1,-1), (0,-2)] ![(0,0), (-1,0), (0,-1), (0,-2)]
      (1, 2) ha2b (symList c4L) (evalAB_ne_zero_symList hc4L)
      (by decide) (by decide) (by decide) (by decide)
  by_cases h3a : evalAB a b (3, 0) = 0
  · right; left; exact bicayley_of_coords (by omega)
      ![(0,0), (-1,0), (-2,1), (-2,0)] ![(0,0), (-1,1), (-2,1), (-2,0)]
      (3, 0) h3a (symList c4L) (evalAB_ne_zero_symList hc4L)
      (by decide) (by decide) (by decide) (by decide)
  by_cases h2abp : evalAB a b (2, 1) = 0
  · right; left; exact bicayley_of_coords (by omega)
      ![(0,0), (-1,0), (-2,1), (-2,0)] ![(0,0), (-1,1), (-2,1), (-2,0)]
      (2, 1) h2abp (symList c4L) (evalAB_ne_zero_symList hc4L)
      (by decide) (by decide) (by decide) (by decide)
  by_cases h3amb : evalAB a b (3, -1) = 0
  · right; left; exact bicayley_of_coords (by omega)
      ![(0,0), (0,-1), (-1,-1), (-2,0)] ![(0,0), (0,-1), (-1,0), (-2,1)]
      (3, -1) h3amb (symList c4L) (evalAB_ne_zero_symList hc4L)
      (by decide) (by decide) (by decide) (by decide)
  let c8L : List (ℤ × ℤ) := [(1, 2), (3, 0), (2, 1), (3, -1)] ++ c4L
  have hc8L : ∀ p ∈ c8L, evalAB a b p ≠ 0 := by
    intro p hp
    simp only [c8L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | h4
    · exact ha2b
    · exact h3a
    · exact h2abp
    · exact h3amb
    · exact hc4L p h4
  right; right
  exact bicayley_of_coords (by omega)
    ![(0,0), (-1,0), (-2,0), (-3,0), (-3,1), (-2,1), (-2,2), (-1,1)]
    ![(0,0), (-1,0), (-2,0), (-3,1), (-2,1), (-2,2), (-1,2), (0,1)]
    (0, 0) (by simp [evalAB]) (symList c8L) (evalAB_ne_zero_symList hc8L)
    (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 3 (Unconditional Abelian Bi-Cayley Theorem — Arbitrary `{t₀, t₁, t₂}`)**:
    For EVERY abelian group `N` and ANY 3 distinct `t₀, t₁, t₂ ∈ T`, `BiCay(N, T)` contains
    a simple `C₄`, `C₈`, or `C₁₆`. -/
theorem abelian_bicayley_c4_c8_c16
    {N : Type*} [AddCommGroup N] {T : Set N} {t₀ t₁ t₂ : N}
    (ht0 : t₀ ∈ T) (ht1 : t₁ ∈ T) (ht2 : t₂ ∈ T)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂) :
    HasSimpleCycleOfLen (biCayleyGraph N T) 4 ∨
    HasSimpleCycleOfLen (biCayleyGraph N T) 8 ∨
    HasSimpleCycleOfLen (biCayleyGraph N T) 16 := by
  have ha : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have hb : t₂ - t₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have hab : t₁ - t₀ ≠ t₂ - t₀ := fun h => h12 (sub_left_inj.mp h)
  have hpush : ∀ {L : ℕ},
      HasSimpleCycleOfLen (biCayleyGraph N {0, t₁ - t₀, t₂ - t₀}) L →
      HasSimpleCycleOfLen (biCayleyGraph N T) L := by
    intro L ⟨hL, f, hinj, hadj⟩
    let shift : N × Bool → N × Bool := fun u => if u.2 then (u.1 + t₀, true) else (u.1, false)
    have hshift_inj : Function.Injective shift := by
      intro u v huv
      cases hu : u.2 <;> cases hv : v.2 <;> simp [shift, hu, hv] at huv
      · exact Prod.ext huv (hu.trans hv.symm)
      · exact Prod.ext huv (hu.trans hv.symm)
    refine ⟨hL, shift ∘ f, hshift_inj.comp hinj, fun i => ?_⟩
    have ha' := hadj i
    simp only [biCayleyGraph, Function.comp_apply, shift] at ha' ⊢
    rcases ha' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      left; refine ⟨trivial, trivial, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      rcases h3 with h | h | h
      · have : (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 + t₀ - (f i).1 = t₀ := by
          have := congr_arg (· + t₀) h; abel_nf at this ⊢; exact this
        rw [this]; exact ht0
      · have : (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 + t₀ - (f i).1 = t₁ := by
          have := congr_arg (· + t₀) h; abel_nf at this ⊢; exact this
        rw [this]; exact ht1
      · have : (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 + t₀ - (f i).1 = t₂ := by
          have := congr_arg (· + t₀) h; abel_nf at this ⊢; exact this
        rw [this]; exact ht2
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      right; refine ⟨trivial, trivial, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      rcases h3 with h | h | h
      · have : (f i).1 + t₀ - (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 = t₀ := by
          have := congr_arg (· + t₀) h; abel_nf at this ⊢; exact this
        rw [this]; exact ht0
      · have : (f i).1 + t₀ - (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 = t₁ := by
          have := congr_arg (· + t₀) h; abel_nf at this ⊢; exact this
        rw [this]; exact ht1
      · have : (f i).1 + t₀ - (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).1 = t₂ := by
          have := congr_arg (· + t₀) h; abel_nf at this ⊢; exact this
        rw [this]; exact ht2
  rcases abelian_bicayley_zero_c4_c8_c16 ha hb hab with h4 | h8 | h16
  · exact Or.inl (hpush h4)
  · exact Or.inr (Or.inl (hpush h8))
  · exact Or.inr (Or.inr (hpush h16))

/-- **Corollary 3 (Index-2 Abelian Cayley Theorem)**:
    Every Cayley graph `Cay(Γ, S)` (`|S| ≥ 3`) of any group `Γ` having an abelian subgroup of
    index 2 contains a simple `C₄`, `C₈`, or `C₁₆`. -/
theorem index2_abelian_cayley_c4_c8_c16
    {Γ : Type*} [Group Γ] {S : Set Γ} {hsym : ∀ s ∈ S, s⁻¹ ∈ S}
    (h1 : (1 : Γ) ∉ S) (N : Subgroup Γ)
    (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hidx2 : ∀ x y : Γ, x ∉ N → y ∉ N → x * y ∈ N)
    {s₀ s₁ s₂ : Γ} (hs0 : s₀ ∈ S) (hs1 : s₁ ∈ S) (hs2 : s₂ ∈ S)
    (h01 : s₀ ≠ s₁) (h02 : s₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 4 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 8 ∨
    HasSimpleCycleOfLen (cayleyGraph Γ S hsym) 16 := by
  have hNnorm : N.Normal := by
    constructor
    intro n hn g
    by_cases hg : g ∈ N
    · exact N.mul_mem (N.mul_mem hg hn) (N.inv_mem hg)
    · have hgn : g * n ∉ N := fun h => hg (by
        have := N.mul_mem h (N.inv_mem hn); simpa [mul_assoc] using this)
      have hgi : g⁻¹ ∉ N := fun h => hg (N.inv_mem_iff.mp h)
      exact hidx2 (g * n) g⁻¹ hgn hgi
  by_cases hinter : ∃ a ∈ S, a ∈ N
  · rcases abelian_normal_intersection_c4_or_c8 h1 N hNnorm hNab hs0 hs1 hs2 h01 h02 h12 hinter
      with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  push Not at hinter
  have hs0N : s₀ ∉ N := hinter s₀ hs0
  have hs1N : s₁ ∉ N := hinter s₁ hs1
  have hs2N : s₂ ∉ N := hinter s₂ hs2
  have hs0iN : s₀⁻¹ ∉ N := fun h => hs0N (N.inv_mem_iff.mp h)
  let _ : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun x y => Subtype.ext (hNab x.1 x.2 y.1 y.2) }
  let aN : Additive N := Additive.ofMul ⟨s₁ * s₀⁻¹, hidx2 s₁ s₀⁻¹ hs1N hs0iN⟩
  let bN : Additive N := Additive.ofMul ⟨s₂ * s₀⁻¹, hidx2 s₂ s₀⁻¹ hs2N hs0iN⟩
  have ha0 : aN ≠ 0 := by
    intro h
    have hval : s₁ * s₀⁻¹ = 1 := congr_arg Subtype.val (Additive.ofMul.injective h)
    exact h01 (mul_inv_eq_one.mp hval).symm
  have hb0 : bN ≠ 0 := by
    intro h
    have hval : s₂ * s₀⁻¹ = 1 := congr_arg Subtype.val (Additive.ofMul.injective h)
    exact h02 (mul_inv_eq_one.mp hval).symm
  have hab : aN ≠ bN := by
    intro h
    have hval : s₁ * s₀⁻¹ = s₂ * s₀⁻¹ := congr_arg Subtype.val (Additive.ofMul.injective h)
    exact h12 (mul_right_cancel hval)
  let emb : Additive N × Bool → Γ := fun u =>
    if u.2 then (Additive.toMul u.1).1 * s₀ else (Additive.toMul u.1).1
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    cases hu : u.2 <;> cases hv : v.2 <;> simp only [emb, hu, hv, Bool.false_eq_true, ↓reduceIte] at huv
    · exact Prod.ext (Additive.toMul.injective (Subtype.ext huv)) (hu.trans hv.symm)
    · exfalso; apply hs0N
      have : s₀ = (Additive.toMul v.1).1⁻¹ * (Additive.toMul u.1).1 := by
        have := congr_arg ((Additive.toMul v.1).1⁻¹ * ·) huv.symm
        simpa [mul_assoc] using this
      rw [this]; exact N.mul_mem (N.inv_mem (Additive.toMul v.1).2) (Additive.toMul u.1).2
    · exfalso; apply hs0N
      have : s₀ = (Additive.toMul u.1).1⁻¹ * (Additive.toMul v.1).1 := by
        have := congr_arg ((Additive.toMul u.1).1⁻¹ * ·) huv
        simpa [mul_assoc] using this
      rw [this]; exact N.mul_mem (N.inv_mem (Additive.toMul u.1).2) (Additive.toMul v.1).2
    · exact Prod.ext (Additive.toMul.injective (Subtype.ext (mul_right_cancel huv))) (hu.trans hv.symm)
  have hemb_adj : ∀ u v : Additive N × Bool,
      (biCayleyGraph (Additive N) {0, aN, bN}).Adj u v →
      (cayleyGraph Γ S hsym).Adj (emb u) (emb v) := by
    intro u v hadj
    have hstep_fwd : ∀ x y : Additive N, y - x ∈ ({0, aN, bN} : Set (Additive N)) →
        (cayleyGraph Γ S hsym).Adj (emb (x, false)) (emb (y, true)) := by
      intro x y hmem
      refine ⟨fun h => by have := hemb_inj h; simp at this, ?_⟩
      simp only [emb, Bool.false_eq_true, ↓reduceIte]
      have hmul : (Additive.toMul x).1⁻¹ * ((Additive.toMul y).1 * s₀) =
                  (Additive.toMul (y - x)).1 * s₀ := by
        have : (Additive.toMul (y - x)).1 = (Additive.toMul y).1 * (Additive.toMul x).1⁻¹ := by simp [sub_eq_add_neg]
        rw [this, ← mul_assoc, hNab (Additive.toMul x).1⁻¹ (N.inv_mem (Additive.toMul x).2) (Additive.toMul y).1 (Additive.toMul y).2]
      rw [hmul]
      rcases hmem with h | h | h
      · rw [h]; simpa using hs0
      · rw [h]; simpa [aN, mul_assoc] using hs1
      · rw [h]; simpa [bN, mul_assoc] using hs2
    rcases hadj with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · have hu : u = (u.1, false) := Prod.ext rfl h1'
      have hv : v = (v.1, true) := Prod.ext rfl h2'
      rw [hu, hv]; exact hstep_fwd u.1 v.1 h3'
    · have hu : u = (u.1, true) := Prod.ext rfl h1'
      have hv : v = (v.1, false) := Prod.ext rfl h2'
      rw [hu, hv]; exact (cayleyGraph Γ S hsym).symm.symm _ _ (hstep_fwd v.1 u.1 h3')
  have hpush : ∀ {L : ℕ}, HasSimpleCycleOfLen (biCayleyGraph (Additive N) {0, aN, bN}) L →
      HasSimpleCycleOfLen (cayleyGraph Γ S hsym) L := by
    intro L ⟨hL, f, hinj, hadj⟩
    exact ⟨hL, emb ∘ f, hemb_inj.comp hinj, fun i => hemb_adj _ _ (hadj i)⟩
  rcases abelian_bicayley_zero_c4_c8_c16 ha0 hb0 hab with h4 | h8 | h16
  · exact Or.inl (hpush h4)
  · exact Or.inr (Or.inl (hpush h8))
  · exact Or.inr (Or.inr (hpush h16))


end E64Wave9Agent2
