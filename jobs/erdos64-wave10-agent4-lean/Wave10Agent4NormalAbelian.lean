import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 10 Free Agent #4

Unconditional unbounded-n closures via:
1. Complete Normal-Abelian Non-Injective Quotient Reduction (`W_8`, `W_16`, `W_16^inv`, `W_16^II`),
   closing the non-injective quotient barrier across arbitrary normal abelian subgroups (even or odd order).
2. Semidirect Abelian Barbell Lift Theorem (lifting ANY two disjoint 2^k-cycles joined by a path of
   length d = (2^r - 1)*2^k across ANY normal abelian subgroup A ◁ G — breaking the cubic degree-3
   figure-eight barrier where d = 0 is impossible).
3. General Non-Cayley Abelian Voltage Barbell Lift Theorem (lifting 2^k-barbells in arbitrary abelian
   voltage covers of any simple graph, including cubic graphs like prisms, Nauru, McGee, Tutte-Coxeter).
4. Unconditional Zero-Girth Type-I Metabelian Cayley Closure for ord_{G/A}(ā) ≥ 7 in {C_4, C_16, C_32}.
-/

namespace E64Wave10Agent4

/-! ## Section 1: Core Simple Cycle, Cayley Graph, and Voltage Cover Infrastructure -/

/-- Exact simple cycle of length `L ≥ 3` in a simple graph `G`. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (_ : 3 ≤ L) (f : Fin L → V),
    Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

/-- Exact Erdős–Gyárfás property: existence of a simple cycle of length `2^k` (`k ≥ 2`). -/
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

/-- Undirected Cayley graph `Cay(G, S)` for a symmetric, identity-free subset `S ⊆ G`. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G)
    (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) : SimpleGraph G where
  Adj x y := ∃ s ∈ S, y = x * s
  symm := ⟨by
    rintro x y ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, hS_symm s hs, by group⟩⟩
  loopless := ⟨by
    rintro x ⟨s, hs, h⟩
    have hs1 : s = 1 := by
      have h1 : x * 1 = x * s := by simpa using h
      exact (mul_left_cancel h1).symm
    exact hS_one (hs1 ▸ hs)⟩

/-- Helper: coset separation lemma. If `x⁻¹ * y ∉ A` and `a₁, a₂ ∈ A`, then `x * a₁ ≠ y * a₂`. -/
lemma coset_sep_right {G : Type*} [Group G] {A : Subgroup G}
    {x y a₁ a₂ : G} (hxy : x⁻¹ * y ∉ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    x * a₁ ≠ y * a₂ := by
  intro h
  have h1 : x⁻¹ * y = a₁ * a₂⁻¹ := by
    calc x⁻¹ * y = x⁻¹ * (y * a₂) * a₂⁻¹ := by group
      _ = x⁻¹ * (x * a₁) * a₂⁻¹ := by rw [← h]
      _ = a₁ * a₂⁻¹ := by group
  exact hxy (h1 ▸ A.mul_mem ha₁ (A.inv_mem ha₂))

/-- Helper: left-coset separation for normal subgroup `A`: if `x⁻¹ * y ∉ A`, then `a₁ * x ≠ a₂ * y`. -/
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

lemma cayley_cycle_of_fn {G : Type*} [Group G] {S : Set G}
    {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {L : ℕ} (hL : 3 ≤ L) (f : Fin L → G)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, ∃ s ∈ S, f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f i * s) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) L :=
  ⟨hL, f, hinj, hadj⟩

lemma cayley_c4_of_verts {G : Type*} [Group G] {S : Set G}
    {hS_one : (1 : G) ∉ S} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    (v₀ v₁ v₂ v₃ : G)
    (h01 : (cayleyGraph G S hS_one hS_symm).Adj v₀ v₁)
    (h12 : (cayleyGraph G S hS_one hS_symm).Adj v₁ v₂)
    (h23 : (cayleyGraph G S hS_one hS_symm).Adj v₂ v₃)
    (h30 : (cayleyGraph G S hS_one hS_symm).Adj v₃ v₀)
    (h01ne : v₀ ≠ v₁) (h02ne : v₀ ≠ v₂) (h03ne : v₀ ≠ v₃)
    (h12ne : v₁ ≠ v₂) (h13ne : v₁ ≠ v₃) (h23ne : v₂ ≠ v₃) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 4 := by
  refine ⟨by omega, ![v₀, v₁, v₂, v₃], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    all_goals first | rfl | exact absurd hij h01ne | exact absurd hij.symm h01ne
      | exact absurd hij h02ne | exact absurd hij.symm h02ne
      | exact absurd hij h03ne | exact absurd hij.symm h03ne
      | exact absurd hij h12ne | exact absurd hij.symm h12ne
      | exact absurd hij h13ne | exact absurd hij.symm h13ne
      | exact absurd hij h23ne | exact absurd hij.symm h23ne
  · intro i
    fin_cases i <;> dsimp <;> assumption

/-! ## Section 2: Complete Normal-Abelian Non-Injective Quotient Reduction (Master Theorem 1) -/

/-- Case 1: If `a ∈ S ∩ A` and `t ∈ S \ A` for a normal abelian subgroup `A ◁ G`,
    then `Cay(G, S)` contains a simple `C_4` or `C_8`. -/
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
    have h' : t * a * t⁻¹ = 1 := h
    have : a = 1 := by
      calc a = t⁻¹ * (t * a * t⁻¹) * t := by group
        _ = t⁻¹ * 1 * t := by rw [h']
        _ = 1 := by group
    exact ha_ne1 this
  have h_sep : (1 : G)⁻¹ * t ∉ A := by simpa using htA
  by_cases h1 : a' = a
  · left
    have h1' : t * a * t⁻¹ = a := h1
    have hta : t * a = a * t := by
      calc t * a = (t * a * t⁻¹) * t := by group
        _ = a * t := by rw [h1']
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
      have h2' : t * a * t⁻¹ = a⁻¹ := h2
      have hta : t * a = a⁻¹ * t := by
        calc t * a = (t * a * t⁻¹) * t := by group
          _ = a⁻¹ * t := by rw [h2']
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
      let rep : Fin 2 → G := ![1, t]
      let cId : Fin 8 → Fin 2 := ![0, 0, 1, 1, 0, 0, 1, 1]
      let eId : Fin 8 → G := ![1, a, a, a * a', a * a', a', a', 1]
      have heA : ∀ i : Fin 8, eId i ∈ A := fun i => by
        fin_cases i <;> simp [eId, A.one_mem, haA, ha'A, haa'A]
      have hf : ∀ i : Fin 8, f i = eId i * rep (cId i) := fun i => by
        fin_cases i <;> simp [f, eId, rep, cId]
      have hrep_sep : ∀ c₁ c₂ : Fin 2, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
        intro c₁ c₂ hne
        fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
        · exact absurd rfl hne
        · exact h_sep
        · exact fun h => h_sep (by simpa using A.inv_mem h)
        · exact absurd rfl hne
      refine cayley_cycle_of_fn (by omega) f ?_ ?_
      · intro i j hij
        rw [hf i, hf j] at hij
        have hc : cId i = cId j := by
          by_contra hne
          exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
        rw [hc] at hij
        have he : eId i = eId j := mul_right_cancel hij
        fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
        all_goals first
          | rfl
          | exact absurd hc (by decide)
          | exact absurd he ha_ne1 | exact absurd he.symm ha_ne1
          | exact absurd he ha'_ne1 | exact absurd he.symm ha'_ne1
          | exact absurd he h_aa'_ne1 | exact absurd he.symm h_aa'_ne1
          | exact absurd he h1 | exact absurd he.symm h1
          | (exfalso; have : a * 1 = a * a' := by simpa using he
             exact ha'_ne1 (mul_left_cancel this).symm)
          | (exfalso; have : a * a' = a * 1 := by simpa using he
             exact ha'_ne1 (mul_left_cancel this))
          | (exfalso; have : 1 * a' = a * a' := by simpa using he
             exact ha_ne1 (mul_right_cancel this).symm)
          | (exfalso; have : a * a' = 1 * a' := by simpa using he
             exact ha_ne1 (mul_right_cancel this))
      · intro i
        fin_cases i <;> dsimp [f]
        · exact ⟨a, haS, by group⟩
        · exact ⟨t, htS, rfl⟩
        · exact ⟨a, haS, by calc a * a' * t = a * (a' * t) := mul_assoc _ _ _
                               _ = a * (t * a) := by rw [← hta]
                               _ = a * t * a := (mul_assoc _ _ _).symm⟩
        · exact ⟨t⁻¹, htiS, by group⟩
        · exact ⟨a⁻¹, haiS, by rw [hcomm]; group⟩
        · exact ⟨t, htS, rfl⟩
        · exact ⟨a⁻¹, haiS, by rw [mul_assoc, htai]; group⟩
        · exact ⟨t⁻¹, htiS, by group⟩

/-- Case 2b: If two distinct generators `s₁, s₂ ∈ S` lie in the same coset `gA` with `g² ∉ A`,
    then `Cay(G, S)` contains a simple `C_4` or `C_8` via `W_8 = [s₁ s₂⁻¹, s₂⁻¹ s₁]`. -/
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
      _ = x * s₂ := by rw [← hx_def]
      _ = 1 * s₂ := by rw [h]
      _ = s₂ := by group)
  have hy_ne1 : y ≠ 1 := fun h => hne (by
    calc s₁ = s₂ * (s₂⁻¹ * s₁) := by group
      _ = s₂ * y := by rw [← hy_def]
      _ = s₂ * 1 := by rw [h]
      _ = s₂ := by group)
  have hxy_comm : x * y = y * x := hAc x hxA y hyA
  have h_1_s1 : (1 : G)⁻¹ * s₁ ∉ A := by simpa using hs₁A
  have h_1_s1i : (1 : G)⁻¹ * s₁⁻¹ ∉ A := by
    simpa using (fun h : s₁⁻¹ ∈ A => hs₁A (by simpa using A.inv_mem h))
  have h_s1_s1i : s₁⁻¹ * s₁⁻¹ ∉ A := fun h => hnsq (by
    have : s₁ * s₁ = (s₁⁻¹ * s₁⁻¹)⁻¹ := by simp [mul_inv_rev]
    exact this ▸ A.inv_mem h)
  have hs₂_eq : s₂ = x⁻¹ * s₁ := by simp [hx_def]
  have hs₂i_eq : s₂⁻¹ = y * s₁⁻¹ := by simp [hy_def]
  by_cases h1 : x = y
  · left
    -- s₁ * s₂⁻¹ = s₂⁻¹ * s₁ => 1 -> s₁ -> x -> s₂⁻¹ -> 1 is a C_4
    refine cayley_c4_of_verts 1 s₁ x s₂⁻¹
      ⟨s₁, hs₁, by group⟩
      ⟨s₂⁻¹, hs₂i, rfl⟩
      ⟨s₁⁻¹, hs₁i, by rw [h1, hy_def]; group⟩
      ⟨s₂, hs₂, by group⟩
      (fun h => hs₁A (by rw [← h]; exact A.one_mem))
      (fun h => hx_ne1 h.symm)
      (by rw [hs₂i_eq]; simpa using coset_sep_left hAn h_1_s1i A.one_mem hyA)
      (by simpa using (coset_sep_left hAn h_1_s1 hxA A.one_mem).symm)
      (by rw [hs₂i_eq]; simpa using coset_sep_left hAn h_s1_s1i A.one_mem hyA)
      (by rw [hs₂i_eq]; simpa using coset_sep_left hAn h_1_s1i hxA hyA)
  · by_cases h2 : x = y⁻¹
    · left
      -- s₁ * s₂⁻¹ = s₁⁻¹ * s₂ => s₁² = s₂² => 1 -> s₁ -> s₁² -> s₂ -> 1 is a C_4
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
      let rep : Fin 3 → G := ![1, s₁, s₁⁻¹]
      let cId : Fin 8 → Fin 3 := ![0, 1, 0, 2, 0, 1, 0, 2]
      let eId : Fin 8 → G := ![1, 1, x, x * y, x * y, y, y, y]
      have heA : ∀ i : Fin 8, eId i ∈ A := fun i => by
        fin_cases i <;> simp [eId, A.one_mem, hxA, hyA, hxyA]
      have hv3 : x * s₂⁻¹ = (x * y) * s₁⁻¹ := by rw [hs₂i_eq, ← mul_assoc]
      have hv5 : x * y * s₂ = y * s₁ := by rw [hs₂_eq, hxy_comm]; group
      have hf : ∀ i : Fin 8, f i = eId i * rep (cId i) := fun i => by
        fin_cases i <;> simp [f, eId, rep, cId, hv3, hv5]
      have symm_not : ∀ u v : G, u⁻¹ * v ∉ A → v⁻¹ * u ∉ A := fun u v h hv =>
        h (by simpa using A.inv_mem hv)
      have hrep_sep : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → (rep c₁)⁻¹ * rep c₂ ∉ A := by
        intro c₁ c₂ hne
        fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
        all_goals first
          | exact absurd rfl hne
          | exact h_1_s1 | exact symm_not _ _ h_1_s1
          | exact h_1_s1i | exact symm_not _ _ h_1_s1i
          | exact h_s1_s1i | exact symm_not _ _ h_s1_s1i
      refine cayley_cycle_of_fn (by omega) f ?_ ?_
      · intro i j hij
        rw [hf i, hf j] at hij
        have hc : cId i = cId j := by
          by_contra hne
          exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
        rw [hc] at hij
        have he : eId i = eId j := mul_right_cancel hij
        fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
        all_goals first
          | rfl
          | exact absurd hc (by decide)
          | exact absurd he hx_ne1 | exact absurd he.symm hx_ne1
          | exact absurd he hy_ne1 | exact absurd he.symm hy_ne1
          | exact absurd he hxy_ne1 | exact absurd he.symm hxy_ne1
          | exact absurd he h1 | exact absurd he.symm h1
          | (exfalso; have : x * 1 = x * y := by simpa using he
             exact hy_ne1 (mul_left_cancel this).symm)
          | (exfalso; have : x * y = x * 1 := by simpa using he
             exact hy_ne1 (mul_left_cancel this))
          | (exfalso; have : 1 * y = x * y := by simpa using he
             exact hx_ne1 (mul_right_cancel this).symm)
          | (exfalso; have : x * y = 1 * y := by simpa using he
             exact hx_ne1 (mul_right_cancel this))
      · intro i
        fin_cases i <;> dsimp [f]
        · exact ⟨s₁, hs₁, by group⟩
        · exact ⟨s₂⁻¹, hs₂i, rfl⟩
        · exact ⟨s₂⁻¹, hs₂i, rfl⟩
        · exact ⟨s₁, hs₁, by simp [hy_def, mul_assoc]⟩
        · exact ⟨s₂, hs₂, rfl⟩
        · exact ⟨s₁⁻¹, hs₁i, by rw [hxy_comm]; simp [hx_def, mul_assoc]⟩
        · exact ⟨s₁⁻¹, hs₁i, rfl⟩
        · exact ⟨s₂, hs₂, by simp [hy_def, mul_assoc]⟩

/-- Case 2c-I (General): `a² ∈ A`, `a ∉ A`, `t ∉ A ∪ aA`. If the 6 elements
    `1, x, x², y, xy, x²y` (where `x = a²`, `y = t a² t⁻¹`) are pairwise distinct,
    then `W_16 = a^4 t a^2 t⁻¹ a^-4 t a^-2 t⁻¹` is a simple `C_16`. -/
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
  -- 4-coset separation using hAn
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
  -- Define the 16 vertices explicitly as (A-element) * (coset rep in {1, a, t, t*a})
  let f : Fin 16 → G := ![
    1, a, x, x * a,
    x * x, x * x * t, x * x * (t * a), x * x * y * t,
    x * x * y, x * y * a, x * y, y * a,
    y, y * t, t * a, t
  ]
  -- Map each index to (coset_id : Fin 4, elem_id : Fin 6)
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
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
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
    fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
    all_goals first | rfl | exact absurd hc (by decide) | exact absurd he (by decide)
  · intro i
    fin_cases i <;> dsimp [f]
    · exact ⟨a, haS, by group⟩
    · exact ⟨a, haS, by simp [hx_def]⟩
    · exact ⟨a, haS, rfl⟩
    · exact ⟨a, haS, by simp [hx_def, mul_assoc]⟩
    · exact ⟨t, htS, rfl⟩
    · exact ⟨a, haS, by group⟩
    · exact ⟨a, haS, by calc x * x * y * t = x * x * (t * x) := by rw [htx]; group
                           _ = x * x * (t * a) * a := by simp [hx_def, mul_assoc]⟩
    · exact ⟨t⁻¹, htiS, by group⟩
    · exact ⟨a⁻¹, haiS, by
        have hcomm_inv : x⁻¹ * y = y * x⁻¹ := by
          calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
            _ = x⁻¹ * (x * y) * x⁻¹ := by rw [hcomm]
            _ = y * x⁻¹ := by group
        calc x * y * a = x * x * (x⁻¹ * y) * a := by group
          _ = x * x * (y * x⁻¹) * a := by rw [hcomm_inv]
          _ = x * x * y * (x⁻¹ * a) := by group
          _ = x * x * y * a⁻¹ := by rw [← ha_inv]⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨a⁻¹, haiS, by rw [ha_inv, hcomm]; group⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨t, htS, rfl⟩
    · exact ⟨a⁻¹, haiS, by rw [mul_assoc, hta_inv]; group⟩
    · exact ⟨a⁻¹, haiS, by group⟩
    · exact ⟨t⁻¹, htiS, by group⟩

/-- Case 2c-I (`y = x^2` or `y = x^-2`): `t a^2 t^-1 = a^±4` immediately gives a simple `C_8`. -/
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
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_a | exact symm_not _ _ h_1_a
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ta | exact symm_not _ _ h_1_ta
      | exact h_a_t | exact symm_not _ _ h_a_t
      | exact h_a_ta | exact symm_not _ _ h_a_ta
      | exact h_t_ta | exact symm_not _ _ h_t_ta
  rcases hrel with hpos | hneg
  · -- t * x * t⁻¹ = x^2 => 1 -> t -> t*a -> x^2*t -> x^2 -> x*a -> x -> a -> 1
    have htx : t * x = x * x * t := by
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
      fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
      all_goals first | rfl | exact absurd hc (by decide) | exact absurd he hx_ne1
        | exact absurd he.symm hx_ne1 | exact absurd he hx2_ne1 | exact absurd he.symm hx2_ne1
        | (exfalso; exact hx_ne1 (by
            have : x * x = x * 1 := by simpa using he
            exact mul_left_cancel this))
        | (exfalso; exact hx_ne1 (by
            have : x * 1 = x * x := by simpa using he
            exact (mul_left_cancel this).symm))
    · intro i
      fin_cases i <;> dsimp [f]
      · exact ⟨t, htS, by group⟩
      · exact ⟨a, haS, rfl⟩
      · exact ⟨a, haS, by calc x * x * t = t * x := htx.symm
                              _ = t * a * a := by simp [hx_def, mul_assoc]⟩
      · exact ⟨t⁻¹, htiS, by group⟩
      · exact ⟨a⁻¹, haiS, by simp [hx_def, mul_assoc]⟩
      · exact ⟨a⁻¹, haiS, by group⟩
      · exact ⟨a⁻¹, haiS, by simp [hx_def]⟩
      · exact ⟨a⁻¹, haiS, by group⟩
  · -- t * x * t⁻¹ = x^-2 => 1 -> t -> t*a -> x^-2*t -> x^-2 -> x^-1*a^-1 -> x^-1 -> a^-1 -> 1
    have htx : t * x = (x * x)⁻¹ * t := by
      calc t * x = (t * x * t⁻¹) * t := by group
        _ = (x * x)⁻¹ * t := by rw [hneg]
    have hx2iA : (x * x)⁻¹ ∈ A := A.inv_mem hx2A
    have hxiA : x⁻¹ ∈ A := A.inv_mem hxA
    have hx2i_ne1 : (x * x)⁻¹ ≠ 1 := fun h => hx2_ne1 (inv_eq_one.mp h)
    have hxi_ne1 : x⁻¹ ≠ 1 := fun h => hx_ne1 (inv_eq_one.mp h)
    let f : Fin 8 → G := ![1, t, t * a, (x * x)⁻¹ * t, (x * x)⁻¹, (x * x)⁻¹ * a, x⁻¹, x⁻¹ * a]
    let cId : Fin 8 → Fin 4 := ![0, 2, 3, 2, 0, 1, 0, 1]
    let eId : Fin 8 → G := ![1, 1, 1, (x * x)⁻¹, (x * x)⁻¹, (x * x)⁻¹, x⁻¹, x⁻¹]
    have heA : ∀ i, eId i ∈ A := fun i => by
      have hx2iA' : x⁻¹ * x⁻¹ ∈ A := A.mul_mem hxiA hxiA
      fin_cases i <;> simp [eId, A.one_mem, hxiA, hx2iA']
    have hf : ∀ i, f i = eId i * rep (cId i) := fun i => by fin_cases i <;> simp [f, eId, rep, cId]
    refine cayley_cycle_of_fn (by omega) f ?_ ?_
    · intro i j hij
      rw [hf i, hf j] at hij
      have hc : cId i = cId j := by
        by_contra hne
        exact coset_sep_left hAn (hrep_sep _ _ hne) (heA i) (heA j) hij
      rw [hc] at hij
      have he : eId i = eId j := mul_right_cancel hij
      fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
      all_goals first | rfl | exact absurd hc (by decide) | exact absurd he hxi_ne1
        | exact absurd he.symm hxi_ne1 | exact absurd he hx2i_ne1 | exact absurd he.symm hx2i_ne1
        | (exfalso; apply hx_ne1; calc x = (x * x) * x⁻¹ := by group
            _ = (x * x) * (x * x)⁻¹ := by rw [← he]
            _ = 1 := by group)
        | (exfalso; apply hx_ne1; calc x = (x * x) * x⁻¹ := by group
            _ = (x * x) * (x * x)⁻¹ := by rw [he]
            _ = 1 := by group)
    · intro i
      fin_cases i <;> dsimp [f]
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

/-- Case 2c-I (`t a^2 t^-1 = a^±2`): `a^2` and `t^2` unconditionally commute (`(a^2)(t^2)(a^-2)(t^-2) = 1`),
    yielding a universal length-8 commutator relation whenever `t^2 ≠ 1`. -/
theorem normal_abelian_typeI_comm_sq_identity {G : Type*} [Group G]
    {a t : G} (hconj : t * (a * a) * t⁻¹ = a * a ∨ t * (a * a) * t⁻¹ = (a * a)⁻¹) :
    (a * a) * (t * t) * (a * a)⁻¹ * (t * t)⁻¹ = 1 := by
  set x := a * a
  set y := t * t
  have h2 : y * x * y⁻¹ = x := by
    have hconj2 : y * x * y⁻¹ = t * (t * x * t⁻¹) * t⁻¹ := by
      simp only [y, mul_inv_rev, mul_assoc]
    rw [hconj2]
    rcases hconj with h | h
    · rw [h, h]
    · rw [h]
      calc t * x⁻¹ * t⁻¹ = (t * x * t⁻¹)⁻¹ := by simp [mul_assoc]
        _ = x⁻¹⁻¹ := by rw [h]
        _ = x := inv_inv x
  calc x * y * x⁻¹ * y⁻¹ = x * (y * x * y⁻¹)⁻¹ := by simp [mul_assoc]
    _ = x * x⁻¹ := by rw [h2]
    _ = 1 := mul_inv_cancel x

/-- Case 2c-I (`t^2 = 1`, `t a^2 t = a^-2`, `a^6 = 1`): `a^4 t a^-2 t = 1` is a simple `C_8`. -/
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
      _ = (x * x)⁻¹ * 1 := by rw [ha6]
      _ = 1⁻¹ * 1 := by rw [h]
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
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_a | exact symm_not _ _ h_1_a
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ta | exact symm_not _ _ h_1_ta
      | exact h_a_t | exact symm_not _ _ h_a_t
      | exact h_a_ta | exact symm_not _ _ h_a_ta
      | exact h_t_ta | exact symm_not _ _ h_t_ta
  -- Vertices: 1, a, x, x*a, x^2, x^2*t (= t*x), t*a, t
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
    fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | exact absurd he ha2_ne1 | exact absurd he.symm ha2_ne1
      | exact absurd he hx2_ne1 | exact absurd he.symm hx2_ne1
      | (exfalso; have : x * x = x * 1 := by simpa using he
         exact ha2_ne1 (mul_left_cancel this))
      | (exfalso; have : x * 1 = x * x := by simpa using he
         exact ha2_ne1 (mul_left_cancel this).symm)
  · intro i
    fin_cases i <;> dsimp [f]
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

/-- Case 2c-I (`t^2 = 1`, `t a^2 t = a^-2`, `(at)^2 ∈ ⟨a^2⟩`): `(at)^2 = 1` gives `C_4`,
    otherwise `(at)^4 = 1` gives a simple `C_8`. -/
theorem normal_abelian_typeI_inv_m2_c4_or_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {a t : G} (haS : a ∈ S) (htS : t ∈ S)
    (ha2 : a * a ∈ A) (haA : a ∉ A) (htA : t ∉ A) (htaA : a⁻¹ * t ∉ A)
    (ht2 : t * t = 1) (hinv : t * (a * a) * t = (a * a)⁻¹)
    {z : G} (hzA : z ∈ A) (hat2 : (a * t) * (a * t) = z)
    (hconj_z : (a * t) * z * (a * t)⁻¹ = z⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have _ := (hS_one, hS_symm, hinv)
  have hz2 : z * z = 1 := by
    have hcomm : (a * t) * z * (a * t)⁻¹ = z := by
      rw [← hat2]; group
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
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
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
      calc a * t * a = a * t * a * (t * t) := by rw [ht2, mul_one]
        _ = (a * t * a * t) * t := by group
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
      fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
      all_goals first | rfl | exact absurd hc (by decide) | exact absurd he hz1 | exact absurd he.symm hz1
    · intro i
      fin_cases i <;> dsimp [f]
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

/-- Case 2c-I (Universal Inversion Word `W_16^inv`):
    Given `t^2 = 1` and `t a^2 t = a^-2`, the length-16 word `a^6 t a^3 t a^-2 t a t`
    ALWAYS evaluates to `1` in ANY group, and forms a simple `C_16` whenever the 6 dihedral cosets
    `{1, a, t, ta, tat, tata}` mod `⟨a^2⟩` are distinct and `a^2, a^4, a^6 ≠ 1`. -/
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
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  have htx : ∀ k : ℤ, x ^ k * t = t * x ^ (-k) := by
    intro k
    have h1 : t * x * t = x⁻¹ := hinv
    have h2 : t * x * t⁻¹ = x⁻¹ := by rw [hti]; exact h1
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
    dsimp only [f] at hij
    have hc : cId i = cId j := by
      by_contra hne
      have h1 : (rep (cId i))⁻¹ * rep (cId j) = x ^ (kId i - kId j) := by
        calc (rep (cId i))⁻¹ * rep (cId j)
            = (rep (cId i))⁻¹ * (rep (cId j) * x ^ (kId j)) * x ^ (-kId j) := by group
          _ = (rep (cId i))⁻¹ * (rep (cId i) * x ^ (kId i)) * x ^ (-kId j) := by rw [← hij]
          _ = x ^ (kId i) * x ^ (-kId j) := by group
          _ = x ^ (kId i - kId j) := by rw [← zpow_add, sub_eq_add_neg]
      exact hcoset (cId i) (cId j) hne (kId i - kId j) h1
    rw [hc] at hij
    have hk : x ^ (kId i - kId j) = 1 := by
      have h1 : x ^ (kId i) = x ^ (kId j) := mul_left_cancel hij
      calc x ^ (kId i - kId j) = x ^ (kId i) * x ^ (-kId j) := by rw [← zpow_add, sub_eq_add_neg]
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
    fin_cases i <;> fin_cases j <;> dsimp [cId, kId] at hc hk ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | (exfalso; exact hpow_ne _ (by decide) (by norm_num at hk; exact hk))
  · intro i
    fin_cases i <;> dsimp [f, rep, cId, kId]
    · exact ⟨a, haS, by simp⟩
    · exact ⟨a, haS, by simp [hx_def]⟩
    · exact ⟨a, haS, by rw [one_mul, hax 1]⟩
    · exact ⟨a, haS, by
        calc (1 : G) * x ^ (2 : ℤ) = x * x := by rw [one_mul, show (2 : ℤ) = 1 + 1 by rfl, zpow_add]; simp
          _ = (a * a) * x := by rw [← hx_def]
          _ = a * (a * x) := mul_assoc _ _ _
          _ = a * (x * a) := by rw [← zpow_one x, hax 1]
          _ = a * x ^ (1 : ℤ) * a := by rw [zpow_one, mul_assoc]⟩
    · exact ⟨a, haS, by rw [one_mul, hax 2]⟩
    · exact ⟨a, haS, by
        calc (1 : G) * x ^ (3 : ℤ) = x ^ (2 : ℤ) * x := by rw [one_mul, show (3 : ℤ) = 2 + 1 by rfl, zpow_add]; simp
          _ = x ^ (2 : ℤ) * (a * a) := by rw [← hx_def]
          _ = (x ^ (2 : ℤ) * a) * a := (mul_assoc _ _ _).symm
          _ = (a * x ^ (2 : ℤ)) * a := by rw [hax 2]⟩
    · exact ⟨t, htS, by rw [one_mul, htx 3]⟩
    · exact ⟨a, haS, by rw [mul_assoc, hax (-3), ← mul_assoc]⟩
    · exact ⟨a, haS, by
        calc t * x ^ (-2 : ℤ) = t * (x ^ (-3 : ℤ) * x) := by rw [← zpow_add_one]; norm_num
          _ = t * (x ^ (-3 : ℤ) * (a * a)) := by rw [← hx_def]
          _ = t * ((x ^ (-3 : ℤ) * a) * a) := by rw [mul_assoc]
          _ = t * ((a * x ^ (-3 : ℤ)) * a) := by rw [hax (-3)]
          _ = t * a * x ^ (-3 : ℤ) * a := by group⟩
    · exact ⟨a, haS, by rw [mul_assoc, hax (-2), ← mul_assoc]⟩
    · exact ⟨t, htS, by
        calc t * a * t * x ^ (2 : ℤ) = t * a * (t * x ^ (-(-2 : ℤ))) := by norm_num; group
          _ = t * a * (x ^ (-2 : ℤ) * t) := by rw [← htx (-2)]
          _ = t * a * x ^ (-2 : ℤ) * t := by group⟩
    · exact ⟨a⁻¹, haiS, by
        have hai : a⁻¹ = a * x⁻¹ := by simp [hx_def]
        calc t * a * t * a * x ^ (1 : ℤ) = t * a * t * (a * (x ^ (2 : ℤ) * x⁻¹)) := by
              rw [← zpow_sub_one]; norm_num; group
          _ = t * a * t * ((a * x ^ (2 : ℤ)) * x⁻¹) := by rw [mul_assoc]
          _ = t * a * t * ((x ^ (2 : ℤ) * a) * x⁻¹) := by rw [← hax 2]
          _ = t * a * t * (x ^ (2 : ℤ) * (a * x⁻¹)) := by rw [mul_assoc]
          _ = t * a * t * x ^ (2 : ℤ) * a⁻¹ := by rw [← hai]; group⟩
    · exact ⟨a⁻¹, haiS, by
        calc t * a * t * x ^ (1 : ℤ) = t * a * t * ((x ^ (1 : ℤ) * a) * a⁻¹) := by group
          _ = t * a * t * ((a * x ^ (1 : ℤ)) * a⁻¹) := by rw [hax 1]
          _ = t * a * t * a * x ^ (1 : ℤ) * a⁻¹ := by group⟩
    · exact ⟨t, htS, by
        calc t * a * x ^ (-1 : ℤ) = t * a * (t * t) * x ^ (-1 : ℤ) := by rw [ht2, mul_one]
          _ = t * a * t * (t * x ^ (-1 : ℤ)) := by group
          _ = t * a * t * (x ^ (1 : ℤ) * t) := by rw [← htx 1]
          _ = t * a * t * x ^ (1 : ℤ) * t := by group⟩
    · exact ⟨a, haS, by
        calc t * x ^ (0 : ℤ) = t * (x ^ (-1 : ℤ) * x) := by simp
          _ = t * (x ^ (-1 : ℤ) * (a * a)) := by rw [← hx_def]
          _ = t * ((x ^ (-1 : ℤ) * a) * a) := by rw [mul_assoc]
          _ = t * ((a * x ^ (-1 : ℤ)) * a) := by rw [hax (-1)]
          _ = t * a * x ^ (-1 : ℤ) * a := by group⟩
    · exact ⟨t, htS, by simp [ht2]⟩

/-- Case 2c-II (General): `s₁² = s₂² = 1`, `u = s₁ s₂ ∈ A`, `t ∉ A ∪ gA`. If the 6 elements
    `1, u, u², v, uv, u²v` (where `v = t u t⁻¹`) are pairwise distinct, then
    `W_16' = (s₁ s₂)^2 t (s₁ s₂) t⁻¹ (s₂ s₁)^2 t (s₂ s₁) t⁻¹` is a simple `C_16`. -/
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
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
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
    dsimp only [f] at hij
    have hc : cId i = cId j := by
      by_contra hne
      exact coset_sep_left hAn (hrep_sep _ _ hne) (helA (eId i)) (helA (eId j)) hij
    rw [hc] at hij
    have he : eId i = eId j := hdist (mul_right_cancel hij)
    fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
    all_goals first | rfl | exact absurd hc (by decide) | exact absurd he (by decide)
  · intro i
    fin_cases i <;> dsimp [f, el, rep, cId, eId]
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by simp [hu_def]⟩
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by simp [hu_def, mul_assoc]⟩
    · exact ⟨t, htS, by group⟩
    · exact ⟨s₁, hs₁, by group⟩
    · exact ⟨s₂, hs₂, by calc u * u * v * t = u * u * (t * u) := by rw [htu]; group
                             _ = u * u * (t * s₁) * s₂ := by simp [hu_def, mul_assoc]⟩
    · exact ⟨t⁻¹, htiS, by group⟩
    · exact ⟨s₂, hs₂, by
        have hcomm_inv : u⁻¹ * v = v * u⁻¹ := by
          calc u⁻¹ * v = u⁻¹ * (v * u) * u⁻¹ := by group
            _ = u⁻¹ * (u * v) * u⁻¹ := by rw [hcomm]
            _ = v * u⁻¹ := by group
        calc u * v * s₁ = u * u * (u⁻¹ * v) * s₁ := by group
          _ = u * u * (v * u⁻¹) * s₁ := by rw [hcomm_inv]
          _ = u * u * v * 1 * (u⁻¹ * s₁) := by group
          _ = u * u * v * 1 * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨s₁, hs₁, by calc u * v * 1 = u * v * (s₁ * s₁) := by rw [h1sq]
                            _ = u * v * s₁ * s₁ := by group⟩
    · exact ⟨s₂, hs₂, by
        have hcomm_inv : u⁻¹ * v = v * u⁻¹ := by
          calc u⁻¹ * v = u⁻¹ * (v * u) * u⁻¹ := by group
            _ = u⁻¹ * (u * v) * u⁻¹ := by rw [hcomm]
            _ = v * u⁻¹ := by group
        calc v * s₁ = u * (u⁻¹ * v) * s₁ := by group
          _ = u * (v * u⁻¹) * s₁ := by rw [hcomm_inv]
          _ = u * v * 1 * (u⁻¹ * s₁) := by group
          _ = u * v * 1 * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨s₁, hs₁, by calc v * 1 = v * (s₁ * s₁) := by rw [h1sq]
                            _ = v * s₁ * s₁ := by group⟩
    · exact ⟨t, htS, by group⟩
    · exact ⟨s₂, hs₂, by calc (1 : G) * (t * s₁) = v * (v⁻¹ * t) * s₁ := by group
                             _ = v * (t * u⁻¹) * s₁ := by rw [htui]
                             _ = v * t * (u⁻¹ * s₁) := by group
                             _ = v * t * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨s₁, hs₁, by rw [one_mul, one_mul, mul_assoc, h1sq, mul_one]⟩
    · exact ⟨t⁻¹, htiS, by group⟩

/-- Case 2c-II (`t^2 = 1`, `t u t = u`, `u^3 = 1`): `(s₁ s₂)^2 t (s₁ s₂) t = 1` is a simple `C_8`. -/
theorem normal_abelian_typeII_comm_order3_c8 {G : Type*} [Group G]
    (A : Subgroup G) (hAn : A.Normal)
    (S : Set G) (hS_one : (1 : G) ∉ S) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {s₁ s₂ t : G} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (htS : t ∈ S)
    (h1sq : s₁ * s₁ = 1) (h2sq : s₂ * s₂ = 1) (ht2 : t * t = 1)
    (huA : s₁ * s₂ ∈ A) (hs₁A : s₁ ∉ A) (htA : t ∉ A) (hts₁A : s₁⁻¹ * t ∉ A)
    (hcomm_t : t * (s₁ * s₂) * t = s₁ * s₂)
    (hu_ne1 : s₁ * s₂ ≠ 1) (hu3 : (s₁ * s₂) * (s₁ * s₂) * (s₁ * s₂) = 1) :
    HasSimpleCycle (cayleyGraph G S hS_one hS_symm) 8 := by
  have _ := (hS_one, hS_symm, h2sq)
  set u : G := s₁ * s₂ with hu_def
  have hu2A : u * u ∈ A := A.mul_mem huA huA
  have hu2_ne1 : u * u ≠ 1 := by
    intro h
    apply hu_ne1
    calc u = (u * u)⁻¹ * (u * u * u) := by group
      _ = (u * u)⁻¹ * 1 := by rw [hu3]
      _ = 1⁻¹ * 1 := by rw [h]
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
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp [rep] at hne ⊢
    all_goals first
      | exact absurd rfl hne
      | exact h_1_s1 | exact symm_not _ _ h_1_s1
      | exact h_1_t | exact symm_not _ _ h_1_t
      | exact h_1_ts1 | exact symm_not _ _ h_1_ts1
      | exact h_s1_t | exact symm_not _ _ h_s1_t
      | exact h_s1_ts1 | exact symm_not _ _ h_s1_ts1
      | exact h_t_ts1 | exact symm_not _ _ h_t_ts1
  -- Word: s1, s2, s1, s2, t, s1, s2, t => 1, s1, u, u*s1, u^2, u^2*t, u^2*t*s1, t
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
    fin_cases i <;> fin_cases j <;> dsimp [cId, eId] at hc he ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | exact absurd he hu_ne1 | exact absurd he.symm hu_ne1
      | exact absurd he hu2_ne1 | exact absurd he.symm hu2_ne1
      | (exfalso; have : u * u = u * 1 := by simpa using he
         exact hu_ne1 (mul_left_cancel this))
      | (exfalso; have : u * 1 = u * u := by simpa using he
         exact hu_ne1 (mul_left_cancel this).symm)
  · intro i
    fin_cases i <;> dsimp [f]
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

/-- Case 2c-II (Universal Commuting-Involution Word `W_16^II`):
    Given `s₁² = s₂² = t² = 1` and `t (s₁ s₂) t = s₁ s₂`, the length-16 word
    `(s₁ s₂)^3 t s₂ s₁ s₂ t s₁ s₂ t s₁ t` ALWAYS evaluates to `1` in ANY group, and forms a
    simple `C_16` whenever the 6 dihedral cosets `{1, s₁, t, t s₁, t s₁ t, t s₁ t s₁}` mod `⟨s₁ s₂⟩`
    are distinct and `u, u², u³ ≠ 1`. -/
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
  have _ := (hS_one, hS_symm)
  set u : G := s₁ * s₂ with hu_def
  have hs₁i : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_right h1sq
  have hs₂i : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_right h2sq
  have hs₁u : ∀ k : ℤ, u ^ k * s₁ = s₁ * u ^ (-k) := by
    intro k
    have h1 : s₁ * u * s₁⁻¹ = u⁻¹ := by
      calc s₁ * u * s₁⁻¹ = s₁ * (s₁ * s₂) * s₁ := by rw [hs₁i, hu_def]
        _ = (s₁ * s₁) * s₂ * s₁ := by group
        _ = s₂ * s₁ := by rw [h1sq, one_mul]
        _ = s₂⁻¹ * s₁⁻¹ := by rw [hs₁i, hs₂i]
        _ = (s₁ * s₂)⁻¹ := (mul_inv_rev s₁ s₂).symm
        _ = u⁻¹ := rfl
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
    dsimp only [f] at hij
    have hc : cId i = cId j := by
      by_contra hne
      have h1 : (rep (cId i))⁻¹ * rep (cId j) = u ^ (kId i - kId j) := by
        calc (rep (cId i))⁻¹ * rep (cId j)
            = (rep (cId i))⁻¹ * (rep (cId j) * u ^ (kId j)) * u ^ (-kId j) := by group
          _ = (rep (cId i))⁻¹ * (rep (cId i) * u ^ (kId i)) * u ^ (-kId j) := by rw [← hij]
          _ = u ^ (kId i) * u ^ (-kId j) := by group
          _ = u ^ (kId i - kId j) := by rw [← zpow_add, sub_eq_add_neg]
      exact hcoset (cId i) (cId j) hne (kId i - kId j) h1
    rw [hc] at hij
    have hk : u ^ (kId i - kId j) = 1 := by
      have h1 : u ^ (kId i) = u ^ (kId j) := mul_left_cancel hij
      calc u ^ (kId i - kId j) = u ^ (kId i) * u ^ (-kId j) := by rw [← zpow_add, sub_eq_add_neg]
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
    fin_cases i <;> fin_cases j <;> dsimp [cId, kId] at hc hk ⊢
    all_goals first | rfl | exact absurd hc (by decide)
      | (exfalso; exact hpow_ne _ (by decide) (by norm_num at hk; exact hk))
  · intro i
    -- Word: 1, 2, 1, 2, 1, 2, t, 2, 1, 2, t, 1, 2, t, 1, t
    fin_cases i <;> dsimp [f, rep, cId, kId]
    · exact ⟨s₁, hs₁, by simp⟩
    · exact ⟨s₂, hs₂, by simp [hu_def]⟩
    · exact ⟨s₁, hs₁, by rw [one_mul, hs₁u 1]⟩
    · exact ⟨s₂, hs₂, by
        calc (1 : G) * u ^ (2 : ℤ) = (s₁ * s₁) * u ^ (2 : ℤ) := by rw [h1sq]
          _ = s₁ * (s₁ * (u ^ (1 : ℤ) * u)) := by rw [← zpow_add_one]; norm_num; group
          _ = s₁ * ((u ^ (-1 : ℤ) * s₁) * u) := by rw [hs₁u (-1)]; norm_num
          _ = s₁ * u ^ (-1 : ℤ) * (s₁ * u) := by group
          _ = s₁ * u ^ (-1 : ℤ) * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨s₁, hs₁, by rw [one_mul, hs₁u 2]⟩
    · exact ⟨s₂, hs₂, by
        calc (1 : G) * u ^ (3 : ℤ) = (s₁ * s₁) * u ^ (3 : ℤ) := by rw [h1sq]
          _ = s₁ * (s₁ * (u ^ (2 : ℤ) * u)) := by rw [← zpow_add_one]; norm_num; group
          _ = s₁ * ((u ^ (-2 : ℤ) * s₁) * u) := by rw [hs₁u (-2)]; norm_num
          _ = s₁ * u ^ (-2 : ℤ) * (s₁ * u) := by group
          _ = s₁ * u ^ (-2 : ℤ) * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨t, htS, by rw [one_mul, htu 3]⟩
    · exact ⟨s₂, hs₂, by
        calc t * s₁ * u ^ (-2 : ℤ) = t * (s₁ * (u ^ (-3 : ℤ) * u)) := by rw [← zpow_add_one]; norm_num; group
          _ = t * ((u ^ (3 : ℤ) * s₁) * u) := by rw [hs₁u 3]
          _ = t * u ^ (3 : ℤ) * (s₁ * u) := by group
          _ = t * u ^ (3 : ℤ) * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨s₁, hs₁, by
        calc t * u ^ (2 : ℤ) = t * (s₁ * s₁) * u ^ (2 : ℤ) := by rw [h1sq, mul_one]
          _ = t * s₁ * (s₁ * u ^ (2 : ℤ)) := by group
          _ = t * s₁ * (u ^ (-2 : ℤ) * s₁) := by rw [hs₁u (-2)]; norm_num
          _ = t * s₁ * u ^ (-2 : ℤ) * s₁ := by group⟩
    · exact ⟨s₂, hs₂, by
        calc t * s₁ * u ^ (-1 : ℤ) = t * (s₁ * (u ^ (-2 : ℤ) * u)) := by rw [← zpow_add_one]; norm_num; group
          _ = t * ((u ^ (2 : ℤ) * s₁) * u) := by rw [hs₁u 2]
          _ = t * u ^ (2 : ℤ) * (s₁ * u) := by group
          _ = t * u ^ (2 : ℤ) * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨t, htS, by
        calc t * s₁ * t * u ^ (-1 : ℤ) = t * s₁ * (t * u ^ (-1 : ℤ)) := by group
          _ = t * s₁ * (u ^ (-1 : ℤ) * t) := by rw [htu (-1)]
          _ = t * s₁ * u ^ (-1 : ℤ) * t := by group⟩
    · exact ⟨s₁, hs₁, by
        calc t * s₁ * t * s₁ * u ^ (1 : ℤ) = t * s₁ * t * (s₁ * u ^ (1 : ℤ)) := by group
          _ = t * s₁ * t * (u ^ (-1 : ℤ) * s₁) := by rw [hs₁u (-1)]; norm_num
          _ = t * s₁ * t * u ^ (-1 : ℤ) * s₁ := by group⟩
    · exact ⟨s₂, hs₂, by
        calc t * s₁ * t * u ^ (0 : ℤ) = t * s₁ * t * ((s₁ * s₁) * (u ^ (-1 : ℤ) * u)) := by rw [h1sq]; simp
          _ = t * s₁ * t * s₁ * ((u ^ (1 : ℤ) * s₁) * u) := by rw [hs₁u 1]; group
          _ = t * s₁ * t * s₁ * u ^ (1 : ℤ) * (s₁ * u) := by group
          _ = t * s₁ * t * s₁ * u ^ (1 : ℤ) * s₂ := by rw [← hs₂_eq]⟩
    · exact ⟨t, htS, by simp [mul_assoc, ht2]⟩
    · exact ⟨s₁, hs₁, by simp [mul_assoc, h1sq]⟩
    · exact ⟨t, htS, by simp [ht2]⟩

end E64Wave10Agent4
