import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 10 Free Agent #4 (Module 1)

Complete Normal-Abelian Non-Injective Quotient Reduction (`W_8`, `W_16`, `W_16^inv`, `W_16^II`):
for ANY group `G` (finite or infinite, even or odd order, solvable or non-solvable) with a normal
abelian subgroup `A ◁ G`, every non-injective projection `S → G/A` and every `S ∩ A ≠ ∅` case is
unconditionally closed in `{C_4, C_8, C_16}` with zero girth assumptions.
-/

namespace E64Wave10Agent4

def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V,
    Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle G (2 ^ k)

theorem hasPow2Cycle_of_c4 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 4) :
    HasPow2Cycle G := ⟨2, le_rfl, h⟩

theorem hasPow2Cycle_of_c8 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 8) :
    HasPow2Cycle G := ⟨3, by omega, h⟩

theorem hasPow2Cycle_of_c16 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 16) :
    HasPow2Cycle G := ⟨4, by omega, h⟩

theorem hasPow2Cycle_of_c32 {V : Type*} {G : SimpleGraph V} (h : HasSimpleCycle G 32) :
    HasPow2Cycle G := ⟨5, by omega, h⟩

def cayleyGraph (G : Type*) [Group G] (S : Set G)
    (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj x y := ∃ s ∈ S, y = x * s
  symm := by
    rintro x y ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, hS_symm s hs, by group⟩
  loopless := by
    rintro x ⟨s, hs, h⟩
    have hs1 : s = 1 := by
      have h1 : x * 1 = x * s := by simpa using h
      exact (mul_left_cancel h1).symm
    exact hS_one (hs1 ▸ hs)

lemma coset_sep_left {G : Type*} [Group G] {A : Subgroup G} (hAn : A.Normal)
    {x y a₁ a₂ : G} (hxy : x⁻¹ * y ∉ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    a₁ * x ≠ a₂ * y := by
  intro h
  have h1 : x⁻¹ * y = x⁻¹ * (a₂⁻¹ * a₁) * x := by
    calc x⁻¹ * y = x⁻¹ * a₂⁻¹ * (a₂ * y) := by group
      _ = x⁻¹ * a₂⁻¹ * (a₁ * x) := by rw [← h]
      _ = x⁻¹ * (a₂⁻¹ * a₁) * x := by group
  have hm : a₂⁻¹ * a₁ ∈ A := A.mul_mem (A.inv_mem ha₂) ha₁
  have hconj : x⁻¹ * (a₂⁻¹ * a₁) * x ∈ A := by
    simpa [inv_inv] using hAn.conj_mem (a₂⁻¹ * a₁) hm x⁻¹
  exact hxy (h1 ▸ hconj)

lemma cayley_c4_of_verts {G : Type*} [Group G] {S : Set G}
    {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    (v0 v1 v2 v3 : G)
    (h01 : ∃ s ∈ S, v1 = v0 * s) (h12 : ∃ s ∈ S, v2 = v1 * s)
    (h23 : ∃ s ∈ S, v3 = v2 * s) (h30 : ∃ s ∈ S, v0 = v3 * s)
    (d01 : v0 ≠ v1) (d02 : v0 ≠ v2) (d03 : v0 ≠ v3)
    (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 4 := by
  refine ⟨by omega, ![v0, v1, v2, v3], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simpa [cayleyGraph] using
      (by first | exact h01 | exact h12 | exact h23 | exact h30)

lemma cayley_cycle_of_fn {G : Type*} [Group G] {S : Set G}
    {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {L : ℕ} (hL : 3 ≤ L) (f : Fin L → G)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, ∃ s ∈ S, f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f i * s) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) L :=
  ⟨hL, f, hinj, hadj⟩

theorem normal_abelian_intersect_c4_or_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (haA : a ∈ A) (htS : t ∈ S) (htA : t ∉ A) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have ha_ne1 : a ≠ 1 := fun h => hS_one (h ▸ haS)
  have haiS : a⁻¹ ∈ S := hS_symm a haS
  have htiS : t⁻¹ ∈ S := hS_symm t htS
  set a' : G := t * a * t⁻¹ with ha'_def
  have ha'A : a' ∈ A := hAn.conj_mem a haA t
  have ha'_ne1 : a' ≠ 1 := by
    intro h
    have : a = 1 := by
      calc a = t⁻¹ * (t * a * t⁻¹) * t := by group
        _ = t⁻¹ * 1 * t := by rw [h]
        _ = 1 := by group
    exact ha_ne1 this
  have h_sep : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  by_cases h1 : a' = a
  · left
    have hta : t * a = a * t := by
      calc t * a = (t * a * t⁻¹) * t := by group
        _ = a * t := by rw [h1]
    exact cayley_c4_of_verts 1 a (a * t) t
      ⟨a, haS, by group⟩ ⟨t, htS, rfl⟩ ⟨a⁻¹, haiS, by rw [← hta]; group⟩ ⟨t⁻¹, htiS, by group⟩
      (fun h => ha_ne1 h.symm)
      (by simpa using coset_sep_left hAn h_sep A.one_mem haA)
      (by simpa using coset_sep_left hAn h_sep A.one_mem A.one_mem)
      (by simpa using coset_sep_left hAn h_sep haA haA)
      (by simpa using coset_sep_left hAn h_sep haA A.one_mem)
      (fun h => ha_ne1 (mul_right_cancel (by simpa using h)))
  · by_cases h2 : a' = a⁻¹
    · left
      have hta : t * a = a⁻¹ * t := by
        calc t * a = (t * a * t⁻¹) * t := by group
          _ = a⁻¹ * t := by rw [h2]
      exact cayley_c4_of_verts 1 a (a * t) t
        ⟨a, haS, by group⟩ ⟨t, htS, rfl⟩ ⟨a, haS, by rw [mul_assoc, hta]; group⟩ ⟨t⁻¹, htiS, by group⟩
        (fun h => ha_ne1 h.symm)
        (by simpa using coset_sep_left hAn h_sep A.one_mem haA)
        (by simpa using coset_sep_left hAn h_sep A.one_mem A.one_mem)
        (by simpa using coset_sep_left hAn h_sep haA haA)
        (by simpa using coset_sep_left hAn h_sep haA A.one_mem)
        (fun h => ha_ne1 (mul_right_cancel (by simpa using h)))
    · right
      have hcomm : a * a' = a' * a := hAc a haA a' ha'A
      have hta : t * a = a' * t := by simp [ha'_def]
      have htai : t * a⁻¹ = a'⁻¹ * t := by
        calc t * a⁻¹ = (t * a * t⁻¹)⁻¹ * t := by group
          _ = a'⁻¹ * t := rfl
      have h_aa'_ne1 : a * a' ≠ 1 := by
        intro h
        apply h2
        calc a' = a⁻¹ * (a * a') := by group
          _ = a⁻¹ * 1 := by rw [h]
          _ = a⁻¹ := by group
      have haa'A : a * a' ∈ A := A.mul_mem haA ha'A
      let f : Fin 8 → G := ![1, a, a * t, a * a' * t, a * a', a', a' * t, t]
      refine cayley_cycle_of_fn (by omega) f ?_ ?_
      · intro i j hij
        have hsep_pair : ∀ x ∈ A, ∀ y ∈ A, x ≠ y * t := fun x hx y hy => by
          simpa using coset_sep_left hAn h_sep hx hy
        have hsep_pair' : ∀ x ∈ A, ∀ y ∈ A, y * t ≠ x := fun x hx y hy h =>
          hsep_pair x hx y hy h.symm
        fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hij ⊢
        all_goals first
          | rfl
          | exact absurd hij (hsep_pair _ (by first | exact A.one_mem | exact haA | exact haa'A | exact ha'A) _ (by first | exact A.one_mem | exact haA | exact haa'A | exact ha'A))
          | exact absurd hij (hsep_pair' _ (by first | exact A.one_mem | exact haA | exact haa'A | exact ha'A) _ (by first | exact A.one_mem | exact haA | exact haa'A | exact ha'A))
          | (exfalso; have := mul_right_cancel hij; first
              | exact ha_ne1 this | exact ha_ne1 this.symm
              | exact ha'_ne1 this | exact ha'_ne1 this.symm
              | exact h_aa'_ne1 this | exact h_aa'_ne1 this.symm
              | exact h1 this | exact h1 this.symm)
          | (exfalso; first
              | exact ha_ne1 hij | exact ha_ne1 hij.symm
              | exact ha'_ne1 hij | exact ha'_ne1 hij.symm
              | exact h_aa'_ne1 hij | exact h_aa'_ne1 hij.symm
              | exact h1 hij | exact h1 hij.symm
              | (have h' : a' = 1 := by
                   calc a' = a⁻¹ * (a * a') := by group
                     _ = a⁻¹ * a := by rw [hij]
                     _ = 1 := by group
                 exact ha'_ne1 h')
              | (have h' : a' = 1 := by
                   calc a' = a⁻¹ * (a * a') := by group
                     _ = a⁻¹ * a := by rw [← hij]
                     _ = 1 := by group
                 exact ha'_ne1 h')
              | (have h' : a = 1 := by
                   calc a = (a * a') * a'⁻¹ := by group
                     _ = a' * a'⁻¹ := by rw [hij]
                     _ = 1 := by group
                 exact ha_ne1 h')
              | (have h' : a = 1 := by
                   calc a = (a * a') * a'⁻¹ := by group
                     _ = a' * a'⁻¹ := by rw [← hij]
                     _ = 1 := by group
                 exact ha_ne1 h')
              | (have h' : a' = 1 := by
                   have h0 : a * a' = a := mul_right_cancel (by simpa [mul_assoc] using hij)
                   calc a' = a⁻¹ * (a * a') := by group
                     _ = a⁻¹ * a := by rw [h0]
                     _ = 1 := by group
                 exact ha'_ne1 h')
              | (have h' : a' = 1 := by
                   have h0 : a = a * a' := mul_right_cancel (by simpa [mul_assoc] using hij)
                   calc a' = a⁻¹ * (a * a') := by group
                     _ = a⁻¹ * a := by rw [← h0]
                     _ = 1 := by group
                 exact ha'_ne1 h')
              | (have h' : a = 1 := by
                   have h0 : a * a' = a' := mul_right_cancel (by simpa [mul_assoc] using hij)
                   calc a = (a * a') * a'⁻¹ := by group
                     _ = a' * a'⁻¹ := by rw [h0]
                     _ = 1 := by group
                 exact ha_ne1 h')
              | (have h' : a = 1 := by
                   have h0 : a' = a * a' := mul_right_cancel (by simpa [mul_assoc] using hij)
                   calc a = (a * a') * a'⁻¹ := by group
                     _ = a' * a'⁻¹ := by rw [← h0]
                     _ = 1 := by group
                 exact ha_ne1 h'))
      · intro i
        fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.head_cons]
        · exact ⟨a, haS, by group⟩
        · exact ⟨t, htS, rfl⟩
        · exact ⟨a, haS, by rw [mul_assoc, hta, ← mul_assoc]⟩
        · exact ⟨t⁻¹, htiS, by group⟩
        · exact ⟨a⁻¹, haiS, by rw [hcomm]; group⟩
        · exact ⟨t, htS, rfl⟩
        · exact ⟨a⁻¹, haiS, by rw [mul_assoc, htai]; group⟩
        · exact ⟨t⁻¹, htiS, by group⟩

theorem normal_abelian_same_coset_nonsquare_c4_or_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s₁ s₂ : G} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂)
    (hsame : s₁⁻¹ * s₂ ∈ A) (hnsq : s₁ * s₁ ∉ A) (hs₁A : s₁ ∉ A) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have hs₁i : s₁⁻¹ ∈ S := hS_symm s₁ hs₁
  have hs₂i : s₂⁻¹ ∈ S := hS_symm s₂ hs₂
  set x : G := s₁ * s₂⁻¹ with hx_def
  set y : G := s₂⁻¹ * s₁ with hy_def
  have hyA : y ∈ A := by
    have : y = (s₁⁻¹ * s₂)⁻¹ := by simp [hy_def]
    exact this ▸ A.inv_mem hsame
  have hxA : x ∈ A := by
    have : x = s₁ * y * s₁⁻¹ := by simp [hx_def, hy_def, mul_assoc]
    exact this ▸ hAn.conj_mem y hyA s₁
  have hx_ne1 : x ≠ 1 := fun h => hne (by
    calc s₁ = (s₁ * s₂⁻¹) * s₂ := by group
      _ = 1 * s₂ := by rw [h]
      _ = s₂ := by group)
  have hy_ne1 : y ≠ 1 := fun h => hne (by
    calc s₁ = s₂ * (s₂⁻¹ * s₁) := by group
      _ = s₂ * 1 := by rw [h]
      _ = s₂ := by group)
  have hxy_comm : x * y = y * x := hAc x hxA y hyA
  have h_1_s1 : (1 : G)⁻¹ * s₁ ∉ A := by simpa using hs₁A
  have h_1_s1i : (1 : G)⁻¹ * s₁⁻¹ ∉ A := by
    simpa using (fun h : s₁⁻¹ ∈ A => hs₁A (by simpa using A.inv_mem h))
  have h_s1_s1i : s₁⁻¹ * s₁⁻¹ ∉ A := fun h => hnsq (by
    have : s₁ * s₁ = (s₁⁻¹ * s₁⁻¹)⁻¹ := by group
    exact this ▸ A.inv_mem h)
  have hs₂_eq : s₂ = x⁻¹ * s₁ := by simp [hx_def]
  have hs₂i_eq : s₂⁻¹ = y * s₁⁻¹ := by simp [hy_def]
  by_cases h1 : x = y
  · left
    refine cayley_c4_of_verts 1 s₁ x s₂
      ⟨s₁, hs₁, by group⟩ ⟨s₂⁻¹, hs₂i, rfl⟩
      ⟨s₁⁻¹, hs₁i, by rw [h1, hy_def]; group⟩ ⟨s₂⁻¹, hs₂i, by group⟩
      (fun h => hs₁A (by rw [← h]; exact A.one_mem))
      (fun h => hx_ne1 h.symm)
      (fun h => hs₁A (by
        have hs2A : s₂ ∈ A := by rw [← h]; exact A.one_mem
        have : s₁ = s₂ * (s₁⁻¹ * s₂)⁻¹ := by group
        exact this ▸ A.mul_mem hs2A (A.inv_mem hsame)))
      (by simpa using coset_sep_left hAn h_1_s1 A.one_mem hxA |>.symm)
      hne
      (by rw [hs₂_eq]; exact coset_sep_left hAn h_1_s1 hxA (A.inv_mem hxA))
  · by_cases h2 : x = y⁻¹
    · left
      have hsq : s₁ * s₁ = s₂ * s₂ := by
        have h' : s₁ * s₂⁻¹ = s₁⁻¹ * s₂ := by simpa [hx_def, hy_def] using h2
        calc s₁ * s₁ = s₁ * (s₁ * s₂⁻¹) * s₂ := by group
          _ = s₁ * (s₁⁻¹ * s₂) * s₂ := by rw [h']
          _ = s₂ * s₂ := by group
      have h_s1_s1sq : s₁⁻¹ * (s₁ * s₁) ∉ A := by simpa using hs₁A
      refine cayley_c4_of_verts 1 s₁ (s₁ * s₁) s₂
        ⟨s₁, hs₁, by group⟩ ⟨s₁, hs₁, rfl⟩
        ⟨s₂⁻¹, hs₂i, by rw [hsq]; group⟩ ⟨s₂⁻¹, hs₂i, by group⟩
        (fun h => hs₁A (by rw [← h]; exact A.one_mem))
        (fun h => hnsq (by rw [← h]; exact A.one_mem))
        (fun h => hs₁A (by
          have hs2A : s₂ ∈ A := by rw [← h]; exact A.one_mem
          have : s₁ = s₂ * (s₁⁻¹ * s₂)⁻¹ := by group
          exact this ▸ A.mul_mem hs2A (A.inv_mem hsame)))
        (by simpa using coset_sep_left hAn h_s1_s1sq A.one_mem A.one_mem)
        hne
        (by
          rw [hs₂_eq]
          have h' := coset_sep_left hAn h_s1_s1sq (A.inv_mem hxA) A.one_mem
          exact fun h => h' (by simpa using h.symm))
    · right
      have hxy_ne1 : x * y ≠ 1 := by
        intro h
        apply h2
        calc x = (x * y) * y⁻¹ := by group
          _ = 1 * y⁻¹ := by rw [h]
          _ = y⁻¹ := by group
      have hxyA : x * y ∈ A := A.mul_mem hxA hyA
      let f : Fin 8 → G := ![1, s₁, x, x * s₂⁻¹, x * y, x * y * s₂, y, y * s₁⁻¹]
      refine cayley_cycle_of_fn (by omega) f ?_ ?_
      · intro i j hij
        have sep_A_s1 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b * s₁ := fun a ha b hb => by
          simpa using coset_sep_left hAn h_1_s1 ha hb
        have sep_A_s1i : ∀ a ∈ A, ∀ b ∈ A, a ≠ b * s₁⁻¹ := fun a ha b hb => by
          simpa using coset_sep_left hAn h_1_s1i ha hb
        have sep_s1_s1i : ∀ a ∈ A, ∀ b ∈ A, a * s₁ ≠ b * s₁⁻¹ := fun a ha b hb =>
          coset_sep_left hAn h_s1_s1i ha hb
        have hv3 : x * s₂⁻¹ = (x * y) * s₁⁻¹ := by rw [hs₂i_eq, mul_assoc]
        have hv5 : x * y * s₂ = y * s₁ := by rw [hs₂_eq, hxy_comm]; group
        fin_cases i <;> fin_cases j <;>
          simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Matrix.head_cons, Fin.mk.injEq, hv3, hv5] at hij ⊢
        all_goals first
          | rfl
          | exact absurd hij (sep_A_s1 _ (by first | exact A.one_mem | exact hxA | exact hxyA | exact hyA) _ (by first | exact A.one_mem | exact hyA))
          | exact absurd hij.symm (sep_A_s1 _ (by first | exact A.one_mem | exact hxA | exact hxyA | exact hyA) _ (by first | exact A.one_mem | exact hyA))
          | exact absurd hij (sep_A_s1i _ (by first | exact A.one_mem | exact hxA | exact hxyA | exact hyA) _ (by first | exact hxyA | exact hyA))
          | exact absurd hij.symm (sep_A_s1i _ (by first | exact A.one_mem | exact hxA | exact hxyA | exact hyA) _ (by first | exact hxyA | exact hyA))
          | exact absurd hij (sep_s1_s1i _ (by first | exact A.one_mem | exact hyA) _ (by first | exact hxyA | exact hyA))
          | exact absurd hij.symm (sep_s1_s1i _ (by first | exact A.one_mem | exact hyA) _ (by first | exact hxyA | exact hyA))
          | (exfalso; first
              | exact hx_ne1 hij | exact hx_ne1 hij.symm
              | exact hy_ne1 hij | exact hy_ne1 hij.symm
              | exact hxy_ne1 hij | exact hxy_ne1 hij.symm
              | exact h1 hij | exact h1 hij.symm
              | (have h' : y = 1 := (mul_right_cancel (by simpa using hij : (1 : G) * s₁ = y * s₁)).symm; exact hy_ne1 h')
              | (have h' : y = 1 := mul_right_cancel (by simpa using hij : y * s₁ = (1 : G) * s₁); exact hy_ne1 h')
              | (have h' : x = 1 := by
                   have h0 : x * y = y := mul_right_cancel hij
                   calc x = (x * y) * y⁻¹ := by group
                     _ = y * y⁻¹ := by rw [h0]
                     _ = 1 := by group
                 exact hx_ne1 h')
              | (have h' : x = 1 := by
                   have h0 : y = x * y := mul_right_cancel hij
                   calc x = (x * y) * y⁻¹ := by group
                     _ = y * y⁻¹ := by rw [← h0]
                     _ = 1 := by group
                 exact hx_ne1 h')
              | (have h' : y = 1 := by
                   calc y = x⁻¹ * (x * y) := by group
                     _ = x⁻¹ * x := by rw [hij]
                     _ = 1 := by group
                 exact hy_ne1 h')
              | (have h' : y = 1 := by
                   calc y = x⁻¹ * (x * y) := by group
                     _ = x⁻¹ * x := by rw [← hij]
                     _ = 1 := by group
                 exact hy_ne1 h')
              | (have h' : x = 1 := by
                   calc x = (x * y) * y⁻¹ := by group
                     _ = y * y⁻¹ := by rw [hij]
                     _ = 1 := by group
                 exact hx_ne1 h')
              | (have h' : x = 1 := by
                   calc x = (x * y) * y⁻¹ := by group
                     _ = y * y⁻¹ := by rw [← hij]
                     _ = 1 := by group
                 exact hx_ne1 h'))
      · intro i
        fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.head_cons]
        · exact ⟨s₁, hs₁, by group⟩
        · exact ⟨s₂⁻¹, hs₂i, rfl⟩
        · exact ⟨s₂⁻¹, hs₂i, rfl⟩
        · exact ⟨s₁, hs₁, by simp [hy_def, mul_assoc]⟩
        · exact ⟨s₂, hs₂, rfl⟩
        · exact ⟨s₁⁻¹, hs₁i, by rw [hxy_comm]; simp [hx_def, mul_assoc]⟩
        · exact ⟨s₁⁻¹, hs₁i, rfl⟩
        · exact ⟨s₂, hs₂, by simp [hy_def, mul_assoc]⟩

theorem normal_abelian_typeI_general_c16 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (htS : t ∈ S)
    (ha2 : a * a ∈ A) (haA : a ∉ A) (htA : t ∉ A) (htaA : a⁻¹ * t ∉ A)
    (hdist : Function.Injective ![1, a * a, (a * a) * (a * a),
      t * (a * a) * t⁻¹, (a * a) * (t * (a * a) * t⁻¹),
      (a * a) * (a * a) * (t * (a * a) * t⁻¹)]) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 16 := by
  have haiS : a⁻¹ ∈ S := hS_symm a haS
  have htiS : t⁻¹ ∈ S := hS_symm t htS
  set x : G := a * a with hx_def
  set y : G := t * x * t⁻¹ with hy_def
  have hxA : x ∈ A := ha2
  have hyA : y ∈ A := hAn.conj_mem x hxA t
  have hx2A : x * x ∈ A := A.mul_mem hxA hxA
  have hxyA : x * y ∈ A := A.mul_mem hxA hyA
  have hx2yA : x * x * y ∈ A := A.mul_mem hx2A hyA
  have hcomm : x * y = y * x := hAc x hxA y hyA
  have htx : t * x = y * t := by simp [hy_def]
  have htxi : t * x⁻¹ = y⁻¹ * t := by
    calc t * x⁻¹ = (t * x * t⁻¹)⁻¹ * t := by group
      _ = y⁻¹ * t := rfl
  have ha_inv : a⁻¹ = x⁻¹ * a := by simp [hx_def]
  have hta_inv : t * a⁻¹ = y⁻¹ * (t * a) := by
    calc t * a⁻¹ = t * (x⁻¹ * a) := by rw [ha_inv]
      _ = (t * x⁻¹) * a := by group
      _ = y⁻¹ * (t * a) := by rw [htxi, mul_assoc]
  have h_1_a : (1 : G)⁻¹ * a ∉ A := by simpa using haA
  have h_1_t : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  have h_1_ta : (1 : G)⁻¹ * (t * a) ∉ A := by
    intro h
    have hta : t * a ∈ A := by simpa using h
    have h1 : a⁻¹ * (t * a) * a ∈ A := by
      have hc := hAn.conj_mem (t * a) hta a⁻¹
      have : a⁻¹ * (t * a) * a = a⁻¹ * (t * a) * (a⁻¹)⁻¹ := by group
      exact this ▸ hc
    have h2 : a⁻¹ * t = (a⁻¹ * (t * a) * a) * (a * a)⁻¹ := by group
    exact htaA (h2 ▸ A.mul_mem h1 (A.inv_mem ha2))
  have h_a_t : a⁻¹ * t ∉ A := htaA
  have h_a_ta : a⁻¹ * (t * a) ∉ A := by
    intro h
    have h1 : t = a * (a⁻¹ * (t * a)) * a⁻¹ := by group
    exact htA (h1 ▸ hAn.conj_mem _ h a)
  have h_t_ta : t⁻¹ * (t * a) ∉ A := by simpa using haA
  let f : Fin 16 → G := ![
    1, a, x, x * a,
    x * x, x * x * t, x * x * (t * a), x * x * y * t,
    x * x * y, x * y * a, x * y, y * a,
    y, y * t, t * a, t
  ]
  let cId : Fin 16 → Fin 4 := ![0, 1, 0, 1, 0, 2, 3, 2, 0, 1, 0, 1, 0, 2, 3, 2]
  let eId : Fin 16 → Fin 6 := ![0, 0, 1, 1, 2, 2, 2, 5, 5, 4, 4, 3, 3, 3, 0, 0]
  let rep : Fin 4 → G := ![1, a, t, t * a]
  let el : Fin 6 → G := ![1, x, x * x, y, x * y, x * x * y]
  have helA : ∀ k : Fin 6, el k ∈ A := by
    intro k; fin_cases k <;> simp [el, A.one_mem, hxA, hx2A, hyA, hxyA, hx2yA]
  have hf_eq : ∀ i : Fin 16, f i = el (eId i) * rep (cId i) := by
    intro i; fin_cases i <;> simp [f, el, eId, rep, cId]
  have hrep_sep : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
    intro c₁ c₂ hne
    have symm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
      h (by simpa using A.inv_mem hv)
    fin_cases c₁ <;> fin_cases c₂ <;> simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_a | exact symm_not _ _ h_1_a
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ta | exact symm_not _ _ h_1_ta
      | exact h_a_t | exact symm_not _ _ h_a_t
      | exact h_a_ta | exact symm_not _ _ h_a_ta
      | exact h_t_ta | exact symm_not _ _ h_t_ta
  refine cayley_cycle_of_fn (by omega) f ?_ ?_
  · intro i j hij
    rw [hf_eq i, hf_eq j] at hij
    have hc : cId i = cId j := by
      by_contra hne
      exact coset_sep_left hAn (hrep_sep _ _ hne) (helA (eId i)) (helA (eId j)) hij
    rw [hc] at hij
    have he : eId i = eId j := hdist (mul_right_cancel hij)
    fin_cases i <;> fin_cases j <;> simp_all [cId, eId]
  · intro i
    fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    · exact ⟨a, haS, by group⟩
    · exact ⟨a, haS, by simp [hx_def]⟩
    · exact ⟨a, haS, rfl⟩
    · exact ⟨a, haS, by simp [hx_def, mul_assoc]⟩
    · exact ⟨t, htS, rfl⟩
    · exact ⟨a, haS, by group⟩
    · exact ⟨a, haS, by calc x * x * y * t = x * x * (t * x) := by rw [htx]; group
                           _ = x * x * (t * a) * a := by simp [hx_def, mul_assoc]⟩
    · exact ⟨t⁻¹, htiS, by group⟩
    · exact ⟨a⁻¹, haiS, by rw [ha_inv, mul_assoc, hcomm]; group⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨a⁻¹, haiS, by rw [ha_inv, hcomm]; group⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨t, htS, rfl⟩
    · exact ⟨a⁻¹, haiS, by rw [mul_assoc, hta_inv]; group⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨t⁻¹, htiS, by group⟩

theorem normal_abelian_typeI_sq_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (htS : t ∈ S)
    (ha2 : a * a ∈ A) (haA : a ∉ A) (htA : t ∉ A) (htaA : a⁻¹ * t ∉ A)
    (hx_ne1 : a * a ≠ 1) (hx2_ne1 : (a * a) * (a * a) ≠ 1)
    (hrel : t * (a * a) * t⁻¹ = (a * a) * (a * a) ∨
            t * (a * a) * t⁻¹ = ((a * a) * (a * a))⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have haiS : a⁻¹ ∈ S := hS_symm a haS
  have htiS : t⁻¹ ∈ S := hS_symm t htS
  set x : G := a * a with hx_def
  have hxA : x ∈ A := ha2
  have hx2A : x * x ∈ A := A.mul_mem hxA hxA
  have h_1_a : (1 : G)⁻¹ * a ∉ A := by simpa using haA
  have h_1_t : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  have h_1_ta : (1 : G)⁻¹ * (t * a) ∉ A := by
    intro h
    have hta : t * a ∈ A := by simpa using h
    have h1 : a⁻¹ * (t * a) * a ∈ A := by
      have hc := hAn.conj_mem (t * a) hta a⁻¹
      have : a⁻¹ * (t * a) * a = a⁻¹ * (t * a) * (a⁻¹)⁻¹ := by group
      exact this ▸ hc
    have h2 : a⁻¹ * t = (a⁻¹ * (t * a) * a) * (a * a)⁻¹ := by group
    exact htaA (h2 ▸ A.mul_mem h1 (A.inv_mem ha2))
  have h_a_t : a⁻¹ * t ∉ A := htaA
  have h_a_ta : a⁻¹ * (t * a) ∉ A := by
    intro h
    have h1 : t = a * (a⁻¹ * (t * a)) * a⁻¹ := by group
    exact htA (h1 ▸ hAn.conj_mem _ h a)
  have h_t_ta : t⁻¹ * (t * a) ∉ A := by simpa using haA
  have symm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
    h (by simpa using A.inv_mem hv)
  let rep : Fin 4 → G := ![1, a, t, t * a]
  have hrep_sep : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_a | exact symm_not _ _ h_1_a
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ta | exact symm_not _ _ h_1_ta
      | exact h_a_t | exact symm_not _ _ h_a_t
      | exact h_a_ta | exact symm_not _ _ h_a_ta
      | exact h_t_ta | exact symm_not _ _ h_t_ta
  rcases hrel with hpos | hneg
  · have htx : t * x = x * x * t := by
      calc t * x = (t * x * t⁻¹) * t := by group
        _ = x * x * t := by rw [hpos]
    let f : Fin 8 → G := ![1, t, t * a, x * x * t, x * x, x * a, x, a]
    let cId : Fin 8 → Fin 4 := ![0, 2, 3, 2, 0, 1, 0, 1]
    let eId : Fin 8 → G := ![1, 1, 1, x * x, x * x, x, x, 1]
    have heA : ∀ i, eId i ∈ A := fun i => by fin_cases i <;> simp [eId, A.one_mem, hxA, hx2A]
    have hf : ∀ i, f i = eId i * rep (cId i) := fun i => by fin_cases i <;> simp [f, eId, rep, cId]
    refine cayley_cycle_of_fn (by omega) f ?_ ?_
    · intro i j hij
      rw [hf i, hf j] at hij
      have hc : cId i = cId j := by
        by_contra hne
        exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
      rw [hc] at hij
      have he : eId i = eId j := mul_right_cancel hij
      fin_cases i <;> fin_cases j <;> simp only [cId, eId, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc he ⊢
      all_goals first | rfl | exact absurd hc (by decide) | exact absurd he hx_ne1
        | exact absurd he.symm hx_ne1 | exact absurd he hx2_ne1 | exact absurd he.symm hx2_ne1
        | (exfalso; exact hx_ne1 (mul_left_cancel (by simpa using he)))
        | (exfalso; exact hx_ne1 (mul_left_cancel (by simpa using he)).symm)
    · intro i
      fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]
      · exact ⟨t, htS, by group⟩
      · exact ⟨a, haS, rfl⟩
      · exact ⟨a, haS, by calc x * x * t = t * x := htx.symm
                              _ = t * a * a := by simp [hx_def, mul_assoc]⟩
      · exact ⟨t⁻¹, htiS, by group⟩
      · exact ⟨a⁻¹, haiS, by simp [hx_def, mul_assoc]⟩
      · exact ⟨a⁻¹, haiS, by group⟩
      · exact ⟨a⁻¹, haiS, by simp [hx_def]⟩
      · exact ⟨a⁻¹, haiS, by group⟩
  · have htx : t * x = (x * x)⁻¹ * t := by
      calc t * x = (t * x * t⁻¹) * t := by group
        _ = (x * x)⁻¹ * t := by rw [hneg]
    have hx2iA : (x * x)⁻¹ ∈ A := A.inv_mem hx2A
    have hxiA : x⁻¹ ∈ A := A.inv_mem hxA
    have hx2i_ne1 : (x * x)⁻¹ ≠ 1 := fun h => hx2_ne1 (inv_eq_one.mp h)
    have hxi_ne1 : x⁻¹ ≠ 1 := fun h => hx_ne1 (inv_eq_one.mp h)
    let f : Fin 8 → G := ![1, t, t * a, (x * x)⁻¹ * t, (x * x)⁻¹, (x * x)⁻¹ * a, x⁻¹, x⁻¹ * a]
    let cId : Fin 8 → Fin 4 := ![0, 2, 3, 2, 0, 1, 0, 1]
    let eId : Fin 8 → G := ![1, 1, 1, (x * x)⁻¹, (x * x)⁻¹, (x * x)⁻¹, x⁻¹, x⁻¹]
    have heA : ∀ i, eId i ∈ A := fun i => by fin_cases i <;> simp [eId, A.one_mem, hxiA, hx2iA]
    have hf : ∀ i, f i = eId i * rep (cId i) := fun i => by fin_cases i <;> simp [f, eId, rep, cId]
    refine cayley_cycle_of_fn (by omega) f ?_ ?_
    · intro i j hij
      rw [hf i, hf j] at hij
      have hc : cId i = cId j := by
        by_contra hne
        exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
      rw [hc] at hij
      have he : eId i = eId j := mul_right_cancel hij
      fin_cases i <;> fin_cases j <;> simp only [cId, eId, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc he ⊢
      all_goals first | rfl | exact absurd hc (by decide) | exact absurd he hxi_ne1
        | exact absurd he.symm hxi_ne1 | exact absurd he hx2i_ne1 | exact absurd he.symm hx2i_ne1
        | (exfalso; apply hx_ne1; calc x = (x * x) * x⁻¹ := by group
            _ = (x * x) * (x * x)⁻¹ := by rw [← he]
            _ = 1 := by group)
        | (exfalso; apply hx_ne1; calc x = (x * x) * x⁻¹ := by group
            _ = (x * x) * (x * x)⁻¹ := by rw [he]
            _ = 1 := by group)
    · intro i
      fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]
      · exact ⟨t, htS, by group⟩
      · exact ⟨a, haS, rfl⟩
      · exact ⟨a, haS, by calc (x * x)⁻¹ * t = t * x := htx.symm
                              _ = t * a * a := by simp [hx_def, mul_assoc]⟩
      · exact ⟨t⁻¹, htiS, by group⟩
      · exact ⟨a, haS, rfl⟩
      · exact ⟨a, haS, by calc x⁻¹ = (x * x)⁻¹ * x := by group
                              _ = (x * x)⁻¹ * a * a := by simp [hx_def, mul_assoc]⟩
      · exact ⟨a, haS, rfl⟩
      · exact ⟨a, haS, by calc (1 : G) = x⁻¹ * x := by group
                              _ = x⁻¹ * a * a := by simp [hx_def, mul_assoc]⟩

theorem normal_abelian_typeI_comm_sq_identity {G : Type*} [Group G]
    {a t : G} (hconj : t * (a * a) * t⁻¹ = a * a ∨ t * (a * a) * t⁻¹ = (a * a)⁻¹) :
    (a * a) * (t * t) * (a * a)⁻¹ * (t * t)⁻¹ = 1 := by
  rcases hconj with h | h
  · have h2 : (t * t) * (a * a) * (t * t)⁻¹ = a * a := by
      calc (t * t) * (a * a) * (t * t)⁻¹ = t * (t * (a * a) * t⁻¹) * t⁻¹ := by group
        _ = t * (a * a) * t⁻¹ := by rw [h]
        _ = a * a := h
    calc (a * a) * (t * t) * (a * a)⁻¹ * (t * t)⁻¹
        = (a * a) * ((t * t) * (a * a) * (t * t)⁻¹)⁻¹ := by group
      _ = (a * a) * (a * a)⁻¹ := by rw [h2]
      _ = 1 := by group
  · have h2 : (t * t) * (a * a) * (t * t)⁻¹ = a * a := by
      calc (t * t) * (a * a) * (t * t)⁻¹ = t * (t * (a * a) * t⁻¹) * t⁻¹ := by group
        _ = t * (a * a)⁻¹ * t⁻¹ := by rw [h]
        _ = (t * (a * a) * t⁻¹)⁻¹ := by group
        _ = ((a * a)⁻¹)⁻¹ := by rw [h]
        _ = a * a := by group
    calc (a * a) * (t * t) * (a * a)⁻¹ * (t * t)⁻¹
        = (a * a) * ((t * t) * (a * a) * (t * t)⁻¹)⁻¹ := by group
      _ = (a * a) * (a * a)⁻¹ := by rw [h2]
      _ = 1 := by group

theorem normal_abelian_typeI_inv_order3_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (htS : t ∈ S)
    (ha2 : a * a ∈ A) (haA : a ∉ A) (htA : t ∉ A) (htaA : a⁻¹ * t ∉ A)
    (ht2 : t * t = 1) (hinv : t * (a * a) * t = (a * a)⁻¹)
    (ha2_ne1 : a * a ≠ 1) (ha6 : (a * a) * (a * a) * (a * a) = 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have haiS : a⁻¹ ∈ S := hS_symm a haS
  set x : G := a * a with hx_def
  have hxA : x ∈ A := ha2
  have hx2A : x * x ∈ A := A.mul_mem hxA hxA
  have hx2_ne1 : x * x ≠ 1 := by
    intro h
    apply ha2_ne1
    calc x = (x * x)⁻¹ * (x * x * x) := by group
      _ = 1⁻¹ * 1 := by rw [h, ha6]
      _ = 1 := by group
  have htx : t * x = x⁻¹ * t := by
    calc t * x = (t * x * t) * t := by rw [mul_assoc, ht2, mul_one]
      _ = x⁻¹ * t := by rw [hinv]
  have hx2_eq_xi : x * x = x⁻¹ := by
    calc x * x = (x * x * x) * x⁻¹ := by group
      _ = 1 * x⁻¹ := by rw [ha6]
      _ = x⁻¹ := by group
  have h_1_a : (1 : G)⁻¹ * a ∉ A := by simpa using haA
  have h_1_t : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  have h_1_ta : (1 : G)⁻¹ * (t * a) ∉ A := by
    intro h
    have hta : t * a ∈ A := by simpa using h
    have h1 : a⁻¹ * (t * a) * a ∈ A := by
      have hc := hAn.conj_mem (t * a) hta a⁻¹
      have : a⁻¹ * (t * a) * a = a⁻¹ * (t * a) * (a⁻¹)⁻¹ := by group
      exact this ▸ hc
    have h2 : a⁻¹ * t = (a⁻¹ * (t * a) * a) * (a * a)⁻¹ := by group
    exact htaA (h2 ▸ A.mul_mem h1 (A.inv_mem ha2))
  have h_a_t : a⁻¹ * t ∉ A := htaA
  have h_a_ta : a⁻¹ * (t * a) ∉ A := by
    intro h
    have h1 : t = a * (a⁻¹ * (t * a)) * a⁻¹ := by group
    exact htA (h1 ▸ hAn.conj_mem _ h a)
  have h_t_ta : t⁻¹ * (t * a) ∉ A := by simpa using haA
  have symm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
    h (by simpa using A.inv_mem hv)
  let rep : Fin 4 → G := ![1, a, t, t * a]
  have hrep_sep : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_a | exact symm_not _ _ h_1_a
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ta | exact symm_not _ _ h_1_ta
      | exact h_a_t | exact symm_not _ _ h_a_t
      | exact h_a_ta | exact symm_not _ _ h_a_ta
      | exact h_t_ta | exact symm_not _ _ h_t_ta
  let f : Fin 8 → G := ![1, a, x, x * a, x * x, x * x * t, t * a, t]
  let cId : Fin 8 → Fin 4 := ![0, 1, 0, 1, 0, 2, 3, 2]
  let eId : Fin 8 → G := ![1, 1, x, x, x * x, x * x, 1, 1]
  have heA : ∀ i, eId i ∈ A := fun i => by fin_cases i <;> simp [eId, A.one_mem, hxA, hx2A]
  have hf : ∀ i, f i = eId i * rep (cId i) := fun i => by fin_cases i <;> simp [f, eId, rep, cId]
  refine cayley_cycle_of_fn (by omega) f ?_ ?_
  · intro i j hij
    rw [hf i, hf j] at hij
    have hc : cId i = cId j := by
      by_contra hne
      exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
    rw [hc] at hij
    have he : eId i = eId j := mul_right_cancel hij
    fin_cases i <;> fin_cases j <;> simp only [cId, eId, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc he ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | exact absurd he ha2_ne1 | exact absurd he.symm ha2_ne1
      | exact absurd he hx2_ne1 | exact absurd he.symm hx2_ne1
      | (exfalso; exact ha2_ne1 (mul_left_cancel (by simpa using he)))
      | (exfalso; exact ha2_ne1 (mul_left_cancel (by simpa using he)).symm)
  · intro i
    fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    · exact ⟨a, haS, by group⟩
    · exact ⟨a, haS, by simp [hx_def]⟩
    · exact ⟨a, haS, rfl⟩
    · exact ⟨a, haS, by simp [hx_def, mul_assoc]⟩
    · exact ⟨t, htS, rfl⟩
    · exact ⟨a⁻¹, haiS, by
        calc t * a = t * x * a⁻¹ := by simp [hx_def, mul_assoc]
          _ = x⁻¹ * t * a⁻¹ := by rw [htx]
          _ = x * x * t * a⁻¹ := by rw [hx2_eq_xi]⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨t, htS, by simpa using ht2.symm⟩

theorem normal_abelian_typeI_inv_m2_c4_or_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (htS : t ∈ S)
    (ha2 : a * a ∈ A) (haA : a ∉ A) (htA : t ∉ A) (htaA : a⁻¹ * t ∉ A)
    (ht2 : t * t = 1)
    {z : G} (hzA : z ∈ A) (hat2 : (a * t) * (a * t) = z)
    (hconj_z : (a * t) * z * (a * t)⁻¹ = z⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have hz2 : z * z = 1 := by
    have hcomm : (a * t) * z * (a * t)⁻¹ = z := by rw [← hat2]; group
    have hzeq : z = z⁻¹ := hcomm.symm.trans hconj_z
    calc z * z = z * z⁻¹ := by rw [← hzeq]
      _ = 1 := by group
  have h_1_a : (1 : G)⁻¹ * a ∉ A := by simpa using haA
  have h_1_t : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  have h_1_at : (1 : G)⁻¹ * (a * t) ∉ A := by
    intro h
    have hat : a * t ∈ A := by simpa using h
    have h2 : a⁻¹ * t = (a * a)⁻¹ * (a * t) := by group
    exact htaA (h2 ▸ A.mul_mem (A.inv_mem ha2) hat)
  have h_a_t : a⁻¹ * t ∉ A := htaA
  have h_a_at : a⁻¹ * (a * t) ∉ A := by simpa using htA
  have h_t_at : t⁻¹ * (a * t) ∉ A := by
    intro h
    have h1 : a = t * (t⁻¹ * (a * t)) * t⁻¹ := by group
    exact haA (h1 ▸ hAn.conj_mem _ h t)
  have symm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
    h (by simpa using A.inv_mem hv)
  let rep : Fin 4 → G := ![1, a, a * t, t]
  have hrep_sep : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_a | exact symm_not _ _ h_1_a
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_at | exact symm_not _ _ h_1_at
      | exact h_a_t | exact symm_not _ _ h_a_t
      | exact h_a_at | exact symm_not _ _ h_a_at
      | exact h_t_at | exact symm_not _ _ h_t_at
  by_cases hz1 : z = 1
  · left
    have hat1 : a * t * a * t = 1 := by simpa [hz1, mul_assoc] using hat2
    have hata : a * t * a = t := by
      calc a * t * a = (a * t * a * t) * t := by rw [mul_assoc, ht2, mul_one]
        _ = 1 * t := by rw [hat1]
        _ = t := by group
    exact cayley_c4_of_verts 1 a (a * t) t
      ⟨a, haS, by group⟩ ⟨t, htS, rfl⟩ ⟨a, haS, hata.symm⟩ ⟨t, htS, by simpa using ht2.symm⟩
      (by simpa using coset_sep_left hAn h_1_a A.one_mem A.one_mem)
      (by simpa using coset_sep_left hAn h_1_at A.one_mem A.one_mem)
      (by simpa using coset_sep_left hAn h_1_t A.one_mem A.one_mem)
      (by simpa using coset_sep_left hAn h_a_at A.one_mem A.one_mem)
      (by simpa using coset_sep_left hAn h_a_t A.one_mem A.one_mem)
      (by simpa using coset_sep_left hAn (symm_not _ _ h_t_at) A.one_mem A.one_mem)
  · right
    have hata : a * t * a = z * t := by
      calc a * t * a = ((a * t) * (a * t)) * t := by rw [mul_assoc, mul_assoc, ht2, mul_one]
        _ = z * t := by rw [hat2]
    let f : Fin 8 → G := ![1, a, a * t, z * t, z, z * a, z * (a * t), t]
    let cId : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 1, 2, 3]
    let eId : Fin 8 → G := ![1, 1, 1, z, z, z, z, 1]
    have heA : ∀ i, eId i ∈ A := fun i => by fin_cases i <;> simp [eId, A.one_mem, hzA]
    have hf : ∀ i, f i = eId i * rep (cId i) := fun i => by fin_cases i <;> simp [f, eId, rep, cId]
    refine cayley_cycle_of_fn (by omega) f ?_ ?_
    · intro i j hij
      rw [hf i, hf j] at hij
      have hc : cId i = cId j := by
        by_contra hne
        exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
      rw [hc] at hij
      have he : eId i = eId j := mul_right_cancel hij
      fin_cases i <;> fin_cases j <;> simp only [cId, eId, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc he ⊢
      all_goals first | rfl | exact absurd hc (by decide) | exact absurd he hz1 | exact absurd he.symm hz1
    · intro i
      fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons]
      · exact ⟨a, haS, by group⟩
      · exact ⟨t, htS, rfl⟩
      · exact ⟨a, haS, hata.symm⟩
      · exact ⟨t, htS, by rw [mul_assoc, ht2, mul_one]⟩
      · exact ⟨a, haS, rfl⟩
      · exact ⟨t, htS, by group⟩
      · exact ⟨a, haS, by calc t = (z * z) * t := by rw [hz2, one_mul]
                              _ = z * (z * t) := by group
                              _ = z * (a * t * a) := by rw [hata]
                              _ = z * (a * t) * a := by group⟩
      · exact ⟨t, htS, by simpa using ht2.symm⟩

theorem normal_abelian_typeI_inv_w16 {G : Type*} [Group G]
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (htS : t ∈ S)
    (ht2 : t * t = 1) (hinv : t * (a * a) * t = (a * a)⁻¹)
    (hcoset : ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ →
      ∀ k : ℤ, (![1, a, t, t * a, t * a * t, t * a * t * a] c₁)⁻¹ *
               (![1, a, t, t * a, t * a * t, t * a * t * a] c₂) ≠ (a * a) ^ k)
    (ha2 : a * a ≠ 1) (ha4 : (a * a) ^ (2 : ℤ) ≠ 1) (ha6 : (a * a) ^ (3 : ℤ) ≠ 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 16 := by
  have haiS : a⁻¹ ∈ S := hS_symm a haS
  set x : G := a * a with hx_def
  have htx : ∀ k : ℤ, x ^ k * t = t * x ^ (-k) := by
    intro k
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
    have h2 : t * x * t⁻¹ = x⁻¹ := by rw [hti]; exact hinv
    have h3 : t * x ^ k * t⁻¹ = (x⁻¹) ^ k := by
      calc t * x ^ k * t⁻¹ = (t * x * t⁻¹) ^ k := by rw [conj_zpow]
        _ = (x⁻¹) ^ k := by rw [h2]
    calc x ^ k * t = t * (t⁻¹ * x ^ k * t) := by group
      _ = t * (t * x ^ k * t⁻¹) := by rw [hti]
      _ = t * (x⁻¹) ^ k := by rw [h3]
      _ = t * x ^ (-k) := by rw [inv_zpow, zpow_neg]
  have hax : ∀ k : ℤ, x ^ k * a = a * x ^ k := by
    intro k
    have hcomm : Commute x a := by simp [Commute, SemiconjBy, hx_def, mul_assoc]
    exact hcomm.zpow_left k
  let rep : Fin 6 → G := ![1, a, t, t * a, t * a * t, t * a * t * a]
  let cId : Fin 16 → Fin 6 := ![0, 1, 0, 1, 0, 1, 0, 2, 3, 2, 3, 4, 5, 4, 3, 2]
  let kId : Fin 16 → ℤ := ![0, 0, 1, 1, 2, 2, 3, -3, -3, -2, -2, 2, 1, 1, -1, 0]
  let f : Fin 16 → G := fun i => rep (cId i) * x ^ (kId i)
  refine cayley_cycle_of_fn (by omega) f ?_ ?_
  · intro i j hij
    have hc : cId i = cId j := by
      by_contra hne
      have h1 : (rep (cId i))⁻¹ * rep (cId j) = x ^ (kId i - kId j) := by
        calc (rep (cId i))⁻¹ * rep (cId j)
            = (rep (cId i))⁻¹ * (rep (cId j) * x ^ (kId j)) * x ^ (-kId j) := by group
          _ = (rep (cId i))⁻¹ * (rep (cId i) * x ^ (kId i)) * x ^ (-kId j) := by rw [← hij]
          _ = x ^ (kId i) * x ^ (-kId j) := by group
          _ = x ^ (kId i - kId j) := by rw [← zpow_add]; ring_nf
      exact hcoset (cId i) (cId j) hne (kId i - kId j) h1
    rw [hc] at hij
    have hk : x ^ (kId i - kId j) = 1 := by
      have h1 : x ^ (kId i) = x ^ (kId j) := mul_left_cancel hij
      calc x ^ (kId i - kId j) = x ^ (kId i) * x ^ (-kId j) := by rw [← zpow_add]; ring_nf
        _ = x ^ (kId j) * x ^ (-kId j) := by rw [h1]
        _ = 1 := by rw [← zpow_add]; simp
    have hpow_ne : ∀ d : ℤ, d ∈ ({1, 2, 3, -1, -2, -3} : Finset ℤ) → x ^ d ≠ 1 := by
      intro d hd h
      have hneg_eq : ∀ n : ℤ, x ^ (-n) = 1 → x ^ n = 1 := fun n hn => by
        rw [zpow_neg, inv_eq_one] at hn; exact hn
      fin_cases hd
      · exact ha2 (by simpa using h)
      · exact ha4 h
      · exact ha6 h
      · exact ha2 (by simpa using hneg_eq 1 h)
      · exact ha4 (hneg_eq 2 h)
      · exact ha6 (hneg_eq 3 h)
    fin_cases i <;> fin_cases j <;> simp only [cId, kId, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc hk ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | (exfalso; exact hpow_ne _ (by decide) (by norm_num at hk; exact hk))
  · intro i
    fin_cases i <;> simp only [f, rep, cId, kId, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    · exact ⟨a, haS, by simp⟩
    · exact ⟨a, haS, by simp [hx_def]⟩
    · exact ⟨a, haS, by rw [one_mul, hax]; group⟩
    · exact ⟨a, haS, by
        calc (1 : G) * x ^ (2 : ℤ) = x * x := by rw [one_mul, show (2 : ℤ) = 1 + 1 by rfl, zpow_add]; simp
          _ = a * x * a := by rw [← hax 1]; simp [hx_def, mul_assoc]
          _ = a * x ^ (1 : ℤ) * a := by simp⟩
    · exact ⟨a, haS, by rw [one_mul, hax]⟩
    · exact ⟨a, haS, by
        calc (1 : G) * x ^ (3 : ℤ) = x ^ (2 : ℤ) * x := by rw [one_mul, show (3 : ℤ) = 2 + 1 by rfl, zpow_add]; simp
          _ = a * x ^ (2 : ℤ) * a := by rw [← hax 2]; simp [hx_def, mul_assoc]⟩
    · exact ⟨t, htS, by rw [one_mul, htx 3]⟩
    · exact ⟨a, haS, by rw [mul_assoc, hax, ← mul_assoc]⟩
    · exact ⟨a, haS, by
        calc t * x ^ (-2 : ℤ) = t * (x ^ (-3 : ℤ) * x) := by rw [← zpow_add_one]; norm_num
          _ = t * (a * x ^ (-3 : ℤ) * a) := by rw [← hax (-3)]; simp [hx_def, mul_assoc]
          _ = t * a * x ^ (-3 : ℤ) * a := by group⟩
    · exact ⟨a, haS, by rw [mul_assoc, hax, ← mul_assoc]⟩
    · exact ⟨t, htS, by rw [mul_assoc, htx (-2)]; norm_num; group⟩
    · exact ⟨a⁻¹, haiS, by
        have hai : a⁻¹ = a * x⁻¹ := by simp [hx_def]
        calc t * a * t * a * x ^ (1 : ℤ) = t * a * t * (a * x ^ (1 : ℤ)) := by group
          _ = t * a * t * (x ^ (2 : ℤ) * (a * x⁻¹)) := by
              rw [← hax 2, mul_assoc, ← mul_assoc (x ^ (2 : ℤ)) a x⁻¹, hax 2, mul_assoc,
                  ← zpow_sub_one]; norm_num
          _ = t * a * t * x ^ (2 : ℤ) * a⁻¹ := by rw [← hai]; group⟩
    · exact ⟨a⁻¹, haiS, by
        calc t * a * t * x ^ (1 : ℤ) = t * a * t * (a * x ^ (1 : ℤ) * a⁻¹) := by rw [← hax 1]; group
          _ = t * a * t * a * x ^ (1 : ℤ) * a⁻¹ := by group⟩
    · exact ⟨t, htS, by rw [mul_assoc, htx 1]; rw [← mul_assoc (t * a) t t, ht2, mul_one]⟩
    · exact ⟨a, haS, by
        calc t * x ^ (0 : ℤ) = t * (x ^ (-1 : ℤ) * x) := by simp
          _ = t * (a * x ^ (-1 : ℤ) * a) := by rw [← hax (-1)]; simp [hx_def, mul_assoc]
          _ = t * a * x ^ (-1 : ℤ) * a := by group⟩
    · exact ⟨t, htS, by simp [ht2]⟩

theorem normal_abelian_typeII_general_c16 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal) (hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s₁ s₂ t : G} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (htS : t ∈ S)
    (h1sq : s₁ * s₁ = 1) (h2sq : s₂ * s₂ = 1)
    (huA : s₁ * s₂ ∈ A) (hs₁A : s₁ ∉ A) (htA : t ∉ A) (hts₁A : s₁⁻¹ * t ∉ A)
    (hdist : Function.Injective ![1, s₁ * s₂, (s₁ * s₂) * (s₁ * s₂),
      t * (s₁ * s₂) * t⁻¹, (s₁ * s₂) * (t * (s₁ * s₂) * t⁻¹),
      (s₁ * s₂) * (s₁ * s₂) * (t * (s₁ * s₂) * t⁻¹)]) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 16 := by
  have htiS : t⁻¹ ∈ S := hS_symm t htS
  set u : G := s₁ * s₂ with hu_def
  set v : G := t * u * t⁻¹ with hv_def
  have hvA : v ∈ A := hAn.conj_mem u huA t
  have hu2A : u * u ∈ A := A.mul_mem huA huA
  have huvA : u * v ∈ A := A.mul_mem huA hvA
  have hu2vA : u * u * v ∈ A := A.mul_mem hu2A hvA
  have hcomm : u * v = v * u := hAc u huA v hvA
  have hs₁i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1sq
  have hs₂i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2sq
  have hs₂_eq : s₂ = u⁻¹ * s₁ := by
    calc s₂ = s₂ * (s₁ * s₁) := by rw [h1sq, mul_one]
      _ = (s₂ * s₁) * s₁ := by group
      _ = u⁻¹ * s₁ := by simp [hu_def, hs₁i, hs₂i]
  have htu : t * u = v * t := by simp [hv_def]
  have htui : t * u⁻¹ = v⁻¹ * t := by
    calc t * u⁻¹ = (t * u * t⁻¹)⁻¹ * t := by group
      _ = v⁻¹ * t := rfl
  have h_1_s1 : (1 : G)⁻¹ * s₁ ∉ A := by simpa using hs₁A
  have h_1_t : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  have h_1_ts1 : (1 : G)⁻¹ * (t * s₁) ∉ A := by
    intro h
    have hts1 : t * s₁ ∈ A := by simpa using h
    have h1 : s₁⁻¹ * (t * s₁) * s₁ ∈ A := by
      have hc := hAn.conj_mem (t * s₁) hts1 s₁⁻¹
      have : s₁⁻¹ * (t * s₁) * s₁ = s₁⁻¹ * (t * s₁) * (s₁⁻¹)⁻¹ := by group
      exact this ▸ hc
    have h2 : s₁⁻¹ * t = s₁⁻¹ * (t * s₁) * s₁ := by rw [mul_assoc, mul_assoc, h1sq, mul_one]
    exact hts₁A (h2 ▸ h1)
  have h_s1_t : s₁⁻¹ * t ∉ A := hts₁A
  have h_s1_ts1 : s₁⁻¹ * (t * s₁) ∉ A := by
    intro h
    have h1 : t = s₁ * (s₁⁻¹ * (t * s₁)) * s₁⁻¹ := by group
    exact htA (h1 ▸ hAn.conj_mem _ h s₁)
  have h_t_ts1 : t⁻¹ * (t * s₁) ∉ A := by simpa using hs₁A
  have symm_not : ∀ x y : G, x⁻¹ * y ∉ A → y⁻¹ * x ∉ A := fun x y h hy =>
    h (by simpa using A.inv_mem hy)
  let rep : Fin 4 → G := ![1, s₁, t, t * s₁]
  let el : Fin 6 → G := ![1, u, u * u, v, u * v, u * u * v]
  let cId : Fin 16 → Fin 4 := ![0, 1, 0, 1, 0, 2, 3, 2, 0, 1, 0, 1, 0, 2, 3, 2]
  let eId : Fin 16 → Fin 6 := ![0, 0, 1, 1, 2, 2, 2, 5, 5, 4, 4, 3, 3, 3, 0, 0]
  let f : Fin 16 → G := fun i => el (eId i) * rep (cId i)
  have helA : ∀ k : Fin 6, el k ∈ A := fun k => by
    fin_cases k <;> simp [el, A.one_mem, huA, hu2A, hvA, huvA, hu2vA]
  have hrep_sep : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_s1 | exact symm_not _ _ h_1_s1
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ts1 | exact symm_not _ _ h_1_ts1
      | exact h_s1_t | exact symm_not _ _ h_s1_t
      | exact h_s1_ts1 | exact symm_not _ _ h_s1_ts1
      | exact h_t_ts1 | exact symm_not _ _ h_t_ts1
  refine cayley_cycle_of_fn (by omega) f ?_ ?_
  · intro i j hij
    have hc : cId i = cId j := by
      by_contra hne
      exact coset_sep_left hAn (hrep_sep _ _ hne) (helA (eId i)) (helA (eId j)) hij
    rw [hc] at hij
    have he : eId i = eId j := hdist (mul_right_cancel hij)
    fin_cases i <;> fin_cases j <;> simp_all [cId, eId]
  · intro i
    fin_cases i <;> simp only [f, el, rep, cId, eId, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by simp [hu_def]⟩
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by simp [hu_def, mul_assoc]⟩
    · exact ⟨t, htS, by group⟩
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by calc u * u * v * t = u * u * (t * u) := by rw [htu]; group
                             _ = u * u * (t * s₁) * s₂ := by simp [hu_def, mul_assoc]⟩
    · exact ⟨t⁻¹, htiS, by group⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, mul_assoc, hcomm]; group⟩
    · exact ⟨s₁, hs₁, by rw [mul_assoc, h1sq, mul_one]⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, hcomm]; group⟩
    · exact ⟨s₁, hs₁, by rw [mul_assoc, h1sq, mul_one]⟩
    · exact ⟨t, htS, by group⟩
    · exact ⟨s₂, hs₂, by calc (1 : G) * (t * s₁) = v * (v⁻¹ * t) * s₁ := by group
                             _ = v * (t * u⁻¹) * s₁ := by rw [htui]
                             _ = v * t * (u⁻¹ * s₁) := by group
                             _ = v * t * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨s₁, hs₁, by rw [one_mul, one_mul, mul_assoc, h1sq, mul_one]⟩
    · exact ⟨t⁻¹, htiS, by group⟩

theorem normal_abelian_typeII_comm_order3_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s₁ s₂ t : G} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (htS : t ∈ S)
    (h1sq : s₁ * s₁ = 1) (ht2 : t * t = 1)
    (huA : s₁ * s₂ ∈ A) (hs₁A : s₁ ∉ A) (htA : t ∉ A) (hts₁A : s₁⁻¹ * t ∉ A)
    (hcomm_t : t * (s₁ * s₂) * t = s₁ * s₂)
    (hu_ne1 : s₁ * s₂ ≠ 1) (hu3 : (s₁ * s₂) * (s₁ * s₂) * (s₁ * s₂) = 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  set u : G := s₁ * s₂ with hu_def
  have hu2A : u * u ∈ A := A.mul_mem huA huA
  have hu2_ne1 : u * u ≠ 1 := by
    intro h
    apply hu_ne1
    calc u = (u * u)⁻¹ * (u * u * u) := by group
      _ = 1⁻¹ * 1 := by rw [h, hu3]
      _ = 1 := by group
  have htu : t * u = u * t := by
    calc t * u = (t * u * t) * t := by rw [mul_assoc, ht2, mul_one]
      _ = u * t := by rw [hcomm_t]
  have h_1_s1 : (1 : G)⁻¹ * s₁ ∉ A := by simpa using hs₁A
  have h_1_t : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  have h_1_ts1 : (1 : G)⁻¹ * (t * s₁) ∉ A := by
    intro h
    have hts1 : t * s₁ ∈ A := by simpa using h
    have h1 : s₁⁻¹ * (t * s₁) * s₁ ∈ A := by
      have hc := hAn.conj_mem (t * s₁) hts1 s₁⁻¹
      have : s₁⁻¹ * (t * s₁) * s₁ = s₁⁻¹ * (t * s₁) * (s₁⁻¹)⁻¹ := by group
      exact this ▸ hc
    have h2 : s₁⁻¹ * t = s₁⁻¹ * (t * s₁) * s₁ := by rw [mul_assoc, mul_assoc, h1sq, mul_one]
    exact hts₁A (h2 ▸ h1)
  have h_s1_t : s₁⁻¹ * t ∉ A := hts₁A
  have h_s1_ts1 : s₁⁻¹ * (t * s₁) ∉ A := by
    intro h
    have h1 : t = s₁ * (s₁⁻¹ * (t * s₁)) * s₁⁻¹ := by group
    exact htA (h1 ▸ hAn.conj_mem _ h s₁)
  have h_t_ts1 : t⁻¹ * (t * s₁) ∉ A := by simpa using hs₁A
  have symm_not : ∀ x y : G, x⁻¹ * y ∉ A → y⁻¹ * x ∉ A := fun x y h hy =>
    h (by simpa using A.inv_mem hy)
  let rep : Fin 4 → G := ![1, s₁, t, t * s₁]
  have hrep_sep : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> simp only [rep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_s1 | exact symm_not _ _ h_1_s1
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ts1 | exact symm_not _ _ h_1_ts1
      | exact h_s1_t | exact symm_not _ _ h_s1_t
      | exact h_s1_ts1 | exact symm_not _ _ h_s1_ts1
      | exact h_t_ts1 | exact symm_not _ _ h_t_ts1
  let f : Fin 8 → G := ![1, s₁, u, u * s₁, u * u, u * u * t, u * u * (t * s₁), t]
  let cId : Fin 8 → Fin 4 := ![0, 1, 0, 1, 0, 2, 3, 2]
  let eId : Fin 8 → G := ![1, 1, u, u, u * u, u * u, u * u, 1]
  have heA : ∀ i, eId i ∈ A := fun i => by fin_cases i <;> simp [eId, A.one_mem, huA, hu2A]
  have hf : ∀ i, f i = eId i * rep (cId i) := fun i => by fin_cases i <;> simp [f, eId, rep, cId]
  refine cayley_cycle_of_fn (by omega) f ?_ ?_
  · intro i j hij
    rw [hf i, hf j] at hij
    have hc : cId i = cId j := by
      by_contra hne
      exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
    rw [hc] at hij
    have he : eId i = eId j := mul_right_cancel hij
    fin_cases i <;> fin_cases j <;> simp only [cId, eId, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc he ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | exact absurd he hu_ne1 | exact absurd he.symm hu_ne1
      | exact absurd he hu2_ne1 | exact absurd he.symm hu2_ne1
      | (exfalso; exact hu_ne1 (mul_left_cancel (by simpa using he)))
      | (exfalso; exact hu_ne1 (mul_left_cancel (by simpa using he)).symm)
  · intro i
    fin_cases i <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by simp [hu_def]⟩
    · exact ⟨s₁, hs₁, rfl⟩
    · exact ⟨s₂, hs₂, by simp [hu_def, mul_assoc]⟩
    · exact ⟨t, htS, rfl⟩
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by
        calc t = (u * u * u) * t := by rw [hu3, one_mul]
          _ = u * u * (u * t) := by group
          _ = u * u * (t * u) := by rw [htu]
          _ = u * u * (t * s₁) * s₂ := by simp [hu_def, mul_assoc]⟩
    · exact ⟨t, htS, by simpa using ht2.symm⟩

theorem normal_abelian_typeII_comm_w16 {G : Type*} [Group G]
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s₁ s₂ t : G} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (htS : t ∈ S)
    (h1sq : s₁ * s₁ = 1) (h2sq : s₂ * s₂ = 1) (ht2 : t * t = 1)
    (hcomm_t : t * (s₁ * s₂) * t = s₁ * s₂)
    (hcoset : ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ →
      ∀ k : ℤ, (![1, s₁, t, t * s₁, t * s₁ * t, t * s₁ * t * s₁] c₁)⁻¹ *
               (![1, s₁, t, t * s₁, t * s₁ * t, t * s₁ * t * s₁] c₂) ≠ (s₁ * s₂) ^ k)
    (hu1 : s₁ * s₂ ≠ 1) (hu2 : (s₁ * s₂) ^ (2 : ℤ) ≠ 1) (hu3 : (s₁ * s₂) ^ (3 : ℤ) ≠ 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 16 := by
  set u : G := s₁ * s₂ with hu_def
  have hs₁i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1sq
  have hs₂i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2sq
  have hs₁u : ∀ k : ℤ, u ^ k * s₁ = s₁ * u ^ (-k) := by
    intro k
    have h1 : s₁ * u * s₁⁻¹ = u⁻¹ := by
      rw [hs₁i]; simp [hu_def, hs₁i, hs₂i, mul_assoc, h1sq]
    calc u ^ k * s₁ = s₁ * (s₁⁻¹ * u ^ k * s₁) := by group
      _ = s₁ * (s₁ * u ^ k * s₁⁻¹) := by rw [hs₁i]
      _ = s₁ * (s₁ * u * s₁⁻¹) ^ k := by rw [conj_zpow]
      _ = s₁ * (u⁻¹) ^ k := by rw [h1]
      _ = s₁ * u ^ (-k) := by rw [inv_zpow, zpow_neg]
  have htu : ∀ k : ℤ, u ^ k * t = t * u ^ k := by
    intro k
    have h1 : Commute u t := by
      show u * t = t * u
      calc u * t = (t * u * t) * t := by rw [hcomm_t]
        _ = t * u := by rw [mul_assoc, ht2, mul_one]
    exact h1.zpow_left k
  have hs₂_eq : s₂ = s₁ * u := by simp [hu_def, ← mul_assoc, h1sq]
  let rep : Fin 6 → G := ![1, s₁, t, t * s₁, t * s₁ * t, t * s₁ * t * s₁]
  let cId : Fin 16 → Fin 6 := ![0, 1, 0, 1, 0, 1, 0, 2, 3, 2, 3, 4, 5, 4, 3, 2]
  let kId : Fin 16 → ℤ := ![0, 0, 1, -1, 2, -2, 3, 3, -2, 2, -1, -1, 1, 0, 0, 0]
  let f : Fin 16 → G := fun i => rep (cId i) * u ^ (kId i)
  refine cayley_cycle_of_fn (by omega) f ?_ ?_
  · intro i j hij
    have hc : cId i = cId j := by
      by_contra hne
      have h1 : (rep (cId i))⁻¹ * rep (cId j) = u ^ (kId i - kId j) := by
        calc (rep (cId i))⁻¹ * rep (cId j)
            = (rep (cId i))⁻¹ * (rep (cId j) * u ^ (kId j)) * u ^ (-kId j) := by group
          _ = (rep (cId i))⁻¹ * (rep (cId i) * u ^ (kId i)) * u ^ (-kId j) := by rw [← hij]
          _ = u ^ (kId i) * u ^ (-kId j) := by group
          _ = u ^ (kId i - kId j) := by rw [← zpow_add]; ring_nf
      exact hcoset (cId i) (cId j) hne (kId i - kId j) h1
    rw [hc] at hij
    have hk : u ^ (kId i - kId j) = 1 := by
      have h1 : u ^ (kId i) = u ^ (kId j) := mul_left_cancel hij
      calc u ^ (kId i - kId j) = u ^ (kId i) * u ^ (-kId j) := by rw [← zpow_add]; ring_nf
        _ = u ^ (kId j) * u ^ (-kId j) := by rw [h1]
        _ = 1 := by rw [← zpow_add]; simp
    have hpow_ne : ∀ d : ℤ, d ∈ ({1, 2, 3, -1, -2, -3} : Finset ℤ) → u ^ d ≠ 1 := by
      intro d hd h
      have hneg_eq : ∀ n : ℤ, u ^ (-n) = 1 → u ^ n = 1 := fun n hn => by
        rw [zpow_neg, inv_eq_one] at hn; exact hn
      fin_cases hd
      · exact hu1 (by simpa using h)
      · exact hu2 h
      · exact hu3 h
      · exact hu1 (by simpa using hneg_eq 1 h)
      · exact hu2 (hneg_eq 2 h)
      · exact hu3 (hneg_eq 3 h)
    fin_cases i <;> fin_cases j <;> simp only [cId, kId, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Fin.mk.injEq] at hc hk ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | (exfalso; exact hpow_ne _ (by decide) (by norm_num at hk; exact hk))
  · intro i
    fin_cases i <;> simp only [f, rep, cId, kId, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    · exact ⟨s₁, hs₁, by simp⟩
    · exact ⟨s₂, hs₂, by simp [hu_def]⟩
    · exact ⟨s₁, hs₁, by rw [one_mul, hs₁u 1]⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, mul_assoc, hs₁u (-1), ← mul_assoc, h1sq, one_mul, ← zpow_add_one]; norm_num⟩
    · exact ⟨s₁, hs₁, by rw [one_mul, hs₁u 2]⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, mul_assoc, hs₁u (-2), ← mul_assoc, h1sq, one_mul, ← zpow_add_one]; norm_num⟩
    · exact ⟨t, htS, by rw [one_mul, htu 3]⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, mul_assoc, ← mul_assoc (u ^ (3 : ℤ)) s₁ u, hs₁u 3,
                             mul_assoc, ← zpow_add_one]; norm_num; group⟩
    · exact ⟨s₁, hs₁, by rw [mul_assoc, hs₁u (-2), ← mul_assoc, mul_assoc t s₁ s₁, h1sq, mul_one]; norm_num⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, mul_assoc, ← mul_assoc (u ^ (2 : ℤ)) s₁ u, hs₁u 2,
                             mul_assoc, ← zpow_add_one]; norm_num; group⟩
    · exact ⟨t, htS, by rw [mul_assoc, htu (-1)]; group⟩
    · exact ⟨s₁, hs₁, by rw [mul_assoc, hs₁u (-1)]; norm_num; group⟩
    · exact ⟨s₂, hs₂, by rw [hs₂_eq, mul_assoc, ← mul_assoc (u ^ (1 : ℤ)) s₁ u, hs₁u 1,
                             mul_assoc, ← zpow_add_one, ← mul_assoc (t * s₁ * t) s₁ s₁, h1sq, mul_one]; norm_num⟩
    · exact ⟨t, htS, by simp [mul_assoc, ht2]⟩
    · exact ⟨s₁, hs₁, by simp [mul_assoc, h1sq]⟩
    · exact ⟨t, htS, by simp [ht2]⟩

end E64Wave10Agent4
