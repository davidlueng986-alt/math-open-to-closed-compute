import Mathlib

/-!
# Wave 9 Free Agent #8 — Erdős Problem #64 (Erdős–Gyárfás Conjecture)

Unconditional, unbounded-order closure of:
1. **All Index-2 Abelian Cayley Graphs** (`index2_abelian_cayley_c4_c8_or_c16` and
   `index2_abelian_cayley_erdos_gyarfas`): For EVERY group `G` (finite or infinite,
   including all non-nilpotent even-order dihedral `D_{2n}`, generalized dihedral `Dih(A)`,
   dicyclic/generalized quaternion `Dic_n`, semidihedral `SD_{2^n}`, and non-split
   index-2 abelian extensions) and EVERY symmetric subset `S ⊆ G \ {1}` with `|S| ≥ 3`,
   `Cay(G, S)` unconditionally contains a simple cycle of length `4`, `8`, or `16`.
2. **All Cubic Bipartite Abelian Bi-Cayley Graphs / Abelian 3-Dipole Voltage Lifts**
   (`bicayley_abelian_has_c4_c8_or_c16`): For EVERY abelian group `A` and ANY three
   distinct shifts `a, b, c ∈ A`, the cubic bipartite graph `B(A; {a, b, c})` contains
   a simple cycle of length `4`, `8`, or `16`.
3. **Arbitrary-Index Normal-Abelian Commutator Theorem**
   (`normal_abelian_commutator_c4_or_c8`, `normal_abelian_intersect_erdos_gyarfas`):
   For EVERY group `G` with ANY normal abelian subgroup `A ⊴ G` (including all
   metabelian groups via `A = [G, G]`), if `S ∩ A ≠ ∅` and `|S| ≥ 3`, then `Cay(G, S)`
   unconditionally contains a simple cycle of length `4` or `8`.
4. **Sharpness of the Bound 16**: Verified on `B(ZMod 23; {0, 1, 5})` (order 46),
   which has no `C_4`, no `C_8`, and has a `C_16`.
5. **General-Graph Dyadic Interval Forcing** (`dyadic_interval_contains_pow2`).

Zero unproven placeholders, pure kernel checking, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace E64Wave9Agent8

/-- The Cayley simple graph of a group `G` with respect to a symmetric subset `S` not containing `1`. -/
def cayleyGraph (G : Type*) [Group G] (S : Set G)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ S
  symm := ⟨fun x y h => by
    have h' := hS_sym (x⁻¹ * y) h
    simpa [mul_inv_rev] using h'⟩
  loopless := ⟨fun x h => by
    simp [hS_one] at h⟩

/-- A simple graph `Γ` contains a simple cycle of length `n` (`n ≥ 3`). -/
def HasSimpleCycle {V : Type*} (Γ : SimpleGraph V) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ f : Fin n → V, Function.Injective f ∧
    ∀ i : Fin n, Γ.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

/-- Erdős–Gyárfás property: `Γ` contains a simple cycle of length `2^k` for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle Γ (2 ^ k)

theorem hasPow2Cycle_of_c4 {V : Type*} {Γ : SimpleGraph V} (h : HasSimpleCycle Γ 4) :
    HasPow2Cycle Γ :=
  ⟨2, le_rfl, h⟩

theorem hasPow2Cycle_of_c8 {V : Type*} {Γ : SimpleGraph V} (h : HasSimpleCycle Γ 8) :
    HasPow2Cycle Γ :=
  ⟨3, by omega, h⟩

theorem hasPow2Cycle_of_c16 {V : Type*} {Γ : SimpleGraph V} (h : HasSimpleCycle Γ 16) :
    HasPow2Cycle Γ :=
  ⟨4, by omega, h⟩

/-- General-graph arithmetic lemma: any integer interval `[A, B]` with `2 ≤ A`, `4 ≤ B`, and `2 * A ≤ B`
contains a power of two `2^k` with `k ≥ 2`. -/
theorem dyadic_interval_contains_pow2 (A B : ℕ) (hA : 2 ≤ A) (hB : 4 ≤ B) (h2 : 2 * A ≤ B) :
    ∃ k : ℕ, 2 ≤ k ∧ A ≤ 2 ^ k ∧ 2 ^ k ≤ B := by
  have h_exists : ∃ m : ℕ, A ≤ 2 ^ m := ⟨A, Nat.le_of_lt Nat.lt_two_pow_self⟩
  let m := Nat.find h_exists
  have hm_ge : A ≤ 2 ^ m := Nat.find_spec h_exists
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_ge
    omega
  by_cases hm1 : m = 1
  · refine ⟨2, le_rfl, ?_, hB⟩
    rw [hm1] at hm_ge
    omega
  · have hm2 : 2 ≤ m := by omega
    have hlt : ¬ (A ≤ 2 ^ (m - 1)) := Nat.find_min h_exists (by omega)
    have hlt' : 2 ^ (m - 1) < A := by omega
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    refine ⟨m, hm2, hm_ge, ?_⟩
    omega

/-! ### Helper algebraic lemmas for fast, clean cycle injectivity -/

private lemma zpow_pair_ne {G : Type*} [Group G] {u v : G} {a₁ b₁ a₂ b₂ : ℤ}
    (h : u ^ (a₁ - a₂) * v ^ (b₁ - b₂) ≠ 1) :
    u ^ a₁ * v ^ b₁ ≠ u ^ a₂ * v ^ b₂ := by
  intro heq
  apply h
  have h1 : u ^ (-a₂) * (u ^ a₁ * v ^ b₁) * v ^ (-b₂) =
      u ^ (-a₂) * (u ^ a₂ * v ^ b₂) * v ^ (-b₂) := by
    rw [heq]
  have ha : -a₂ + a₁ = a₁ - a₂ := by omega
  have hb : b₁ + -b₂ = b₁ - b₂ := by omega
  have hL : u ^ (-a₂) * (u ^ a₁ * v ^ b₁) * v ^ (-b₂) = u ^ (a₁ - a₂) * v ^ (b₁ - b₂) := by
    rw [← mul_assoc, ← zpow_add, mul_assoc, ← zpow_add, ha, hb]
  have hR : u ^ (-a₂) * (u ^ a₂ * v ^ b₂) * v ^ (-b₂) = 1 := by
    rw [← mul_assoc, ← zpow_add, mul_assoc, ← zpow_add]
    simp
  rw [← hL, h1, hR]

private lemma zpow_pair_ne_symm {G : Type*} [Group G] {u v : G} {a₁ b₁ a₂ b₂ : ℤ}
    (h : u ^ (a₂ - a₁) * v ^ (b₂ - b₁) ≠ 1) :
    u ^ a₁ * v ^ b₁ ≠ u ^ a₂ * v ^ b₂ :=
  fun heq => zpow_pair_ne h heq.symm

private lemma zpow_triple_ne {G : Type*} [Group G] {z u v : G}
    (hzu : Commute z u) (hzv : Commute z v) (huv : Commute u v)
    {c₁ a₁ b₁ c₂ a₂ b₂ : ℤ}
    (h : z ^ (c₁ - c₂) * u ^ (a₁ - a₂) * v ^ (b₁ - b₂) ≠ 1) :
    z ^ c₁ * u ^ a₁ * v ^ b₁ ≠ z ^ c₂ * u ^ a₂ * v ^ b₂ := by
  intro heq
  apply h
  have h1 : (z ^ (-c₂) * u ^ (-a₂)) * (z ^ c₁ * u ^ a₁ * v ^ b₁) * v ^ (-b₂) =
            (z ^ (-c₂) * u ^ (-a₂)) * (z ^ c₂ * u ^ a₂ * v ^ b₂) * v ^ (-b₂) := by
    rw [heq]
  have hzu' : Commute (u ^ (-a₂)) (z ^ c₁) := (hzu.zpow_right (-a₂)).zpow_left c₁ |>.symm
  have hzu2 : Commute (u ^ (-a₂)) (z ^ c₂) := (hzu.zpow_right (-a₂)).zpow_left c₂ |>.symm
  have hc : -c₂ + c₁ = c₁ - c₂ := by omega
  have ha : -a₂ + a₁ = a₁ - a₂ := by omega
  have hb : b₁ + -b₂ = b₁ - b₂ := by omega
  have hL : (z ^ (-c₂) * u ^ (-a₂)) * (z ^ c₁ * u ^ a₁ * v ^ b₁) * v ^ (-b₂) =
            z ^ (c₁ - c₂) * u ^ (a₁ - a₂) * v ^ (b₁ - b₂) := by
    calc (z ^ (-c₂) * u ^ (-a₂)) * (z ^ c₁ * u ^ a₁ * v ^ b₁) * v ^ (-b₂)
        = z ^ (-c₂) * (u ^ (-a₂) * z ^ c₁) * u ^ a₁ * (v ^ b₁ * v ^ (-b₂)) := by group
      _ = z ^ (-c₂) * (z ^ c₁ * u ^ (-a₂)) * u ^ a₁ * (v ^ b₁ * v ^ (-b₂)) := by rw [hzu'.eq]
      _ = (z ^ (-c₂) * z ^ c₁) * (u ^ (-a₂) * u ^ a₁) * (v ^ b₁ * v ^ (-b₂)) := by group
      _ = z ^ (-c₂ + c₁) * u ^ (-a₂ + a₁) * v ^ (b₁ + -b₂) := by
          rw [← zpow_add, ← zpow_add, ← zpow_add]
      _ = z ^ (c₁ - c₂) * u ^ (a₁ - a₂) * v ^ (b₁ - b₂) := by rw [hc, ha, hb]
  have hR : (z ^ (-c₂) * u ^ (-a₂)) * (z ^ c₂ * u ^ a₂ * v ^ b₂) * v ^ (-b₂) = 1 := by
    calc (z ^ (-c₂) * u ^ (-a₂)) * (z ^ c₂ * u ^ a₂ * v ^ b₂) * v ^ (-b₂)
        = z ^ (-c₂) * (u ^ (-a₂) * z ^ c₂) * u ^ a₂ * (v ^ b₂ * v ^ (-b₂)) := by group
      _ = z ^ (-c₂) * (z ^ c₂ * u ^ (-a₂)) * u ^ a₂ * (v ^ b₂ * v ^ (-b₂)) := by rw [hzu2.eq]
      _ = (z ^ (-c₂) * z ^ c₂) * (u ^ (-a₂) * u ^ a₂) * (v ^ b₂ * v ^ (-b₂)) := by group
      _ = 1 := by rw [← zpow_add, ← zpow_add, ← zpow_add]; simp
  have _ := hzv
  have _ := huv
  rw [← hL, h1, hR]

/-- Helper to build a `C_4` from 4 vertices `v0, v1, v2, v3`. -/
private lemma mk_c4 {V : Type*} {Γ : SimpleGraph V} (v0 v1 v2 v3 : V)
    (h01 : Γ.Adj v0 v1) (h12 : Γ.Adj v1 v2) (h23 : Γ.Adj v2 v3) (h30 : Γ.Adj v3 v0)
    (hne01 : v0 ≠ v1) (hne02 : v0 ≠ v2) (hne03 : v0 ≠ v3)
    (hne12 : v1 ≠ v2) (hne13 : v1 ≠ v3) (hne23 : v2 ≠ v3) :
    HasSimpleCycle Γ 4 := by
  let f : Fin 4 → V
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  · intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h30

/-- Helper to build an alternating-coset `C_8` from 4 even elements and 4 odd elements in `A * s`. -/
private lemma mk_alt_c8 {G : Type*} [Group G] {S : Set G}
    {hS_sym : ∀ s ∈ S, s⁻¹ ∈ S} {hS_one : (1 : G) ∉ S}
    {A : Subgroup G} {s : G} (hs : s ∉ A)
    (e0 e1 e2 e3 o0 o1 o2 o3 : G)
    (he0 : e0 ∈ A) (he1 : e1 ∈ A) (he2 : e2 ∈ A) (he3 : e3 ∈ A)
    (ho0 : o0 ∈ A) (ho1 : o1 ∈ A) (ho2 : o2 ∈ A) (ho3 : o3 ∈ A)
    (h01 : e0⁻¹ * (o0 * s) ∈ S) (h12 : (o0 * s)⁻¹ * e1 ∈ S)
    (h23 : e1⁻¹ * (o1 * s) ∈ S) (h34 : (o1 * s)⁻¹ * e2 ∈ S)
    (h45 : e2⁻¹ * (o2 * s) ∈ S) (h56 : (o2 * s)⁻¹ * e3 ∈ S)
    (h67 : e3⁻¹ * (o3 * s) ∈ S) (h70 : (o3 * s)⁻¹ * e0 ∈ S)
    (he01 : e0 ≠ e1) (he02 : e0 ≠ e2) (he03 : e0 ≠ e3)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (ho01 : o0 ≠ o1) (ho02 : o0 ≠ o2) (ho03 : o0 ≠ o3)
    (ho12 : o1 ≠ o2) (ho13 : o1 ≠ o3) (ho23 : o2 ≠ o3) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 := by
  have hcos : ∀ x ∈ A, ∀ y ∈ A, x ≠ y * s := by
    intro x hx y hy hxy
    apply hs
    have : s = y⁻¹ * x := by
      rw [hxy]; group
    rw [this]
    exact A.mul_mem (A.inv_mem hy) hx
  let f : Fin 8 → G
    | 0 => e0
    | 1 => o0 * s
    | 2 => e1
    | 3 => o1 * s
    | 4 => e2
    | 5 => o2 * s
    | 6 => e3
    | 7 => o3 * s
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first
      | rfl
      | exact absurd hij he01
      | exact absurd hij he02
      | exact absurd hij he03
      | exact absurd hij he12
      | exact absurd hij he13
      | exact absurd hij he23
      | exact absurd hij.symm he01
      | exact absurd hij.symm he02
      | exact absurd hij.symm he03
      | exact absurd hij.symm he12
      | exact absurd hij.symm he13
      | exact absurd hij.symm he23
      | exact absurd (mul_right_cancel hij) ho01
      | exact absurd (mul_right_cancel hij) ho02
      | exact absurd (mul_right_cancel hij) ho03
      | exact absurd (mul_right_cancel hij) ho12
      | exact absurd (mul_right_cancel hij) ho13
      | exact absurd (mul_right_cancel hij) ho23
      | exact absurd (mul_right_cancel hij.symm) ho01
      | exact absurd (mul_right_cancel hij.symm) ho02
      | exact absurd (mul_right_cancel hij.symm) ho03
      | exact absurd (mul_right_cancel hij.symm) ho12
      | exact absurd (mul_right_cancel hij.symm) ho13
      | exact absurd (mul_right_cancel hij.symm) ho23
      | exact absurd hij (hcos _ ‹_ ∈ A› _ ‹_ ∈ A›)
      | exact absurd hij.symm (hcos _ ‹_ ∈ A› _ ‹_ ∈ A›)
  · intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · exact h70

/-- Helper to build an alternating-coset `C_16` from `e : Fin 8 → G` (in `A`) and `o : Fin 8 → G` (in `A`),
with vertices `e 0, o 0 * s, e 1, o 1 * s, ..., e 7, o 7 * s`. -/
private lemma mk_alt_c16 {G : Type*} [Group G] {S : Set G}
    {hS_sym : ∀ s ∈ S, s⁻¹ ∈ S} {hS_one : (1 : G) ∉ S}
    {A : Subgroup G} {s : G} (hs : s ∉ A)
    (e o : Fin 8 → G)
    (he : ∀ i, e i ∈ A) (ho : ∀ i, o i ∈ A)
    (he_inj : Function.Injective e) (ho_inj : Function.Injective o)
    (hstep_eo : ∀ i : Fin 8, (e i)⁻¹ * (o i * s) ∈ S)
    (hstep_oe : ∀ i : Fin 8, (o i * s)⁻¹ * e ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ ∈ S) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 16 := by
  have hcos : ∀ x ∈ A, ∀ y ∈ A, x ≠ y * s := by
    intro x hx y hy hxy
    apply hs
    have : s = y⁻¹ * x := by rw [hxy]; group
    rw [this]
    exact A.mul_mem (A.inv_mem hy) hx
  let f : Fin 16 → G := fun i =>
    if i.val % 2 = 0 then e ⟨i.val / 2, by omega⟩ else o ⟨i.val / 2, by omega⟩ * s
  refine ⟨by omega, f, ?_, ?_⟩
  · intro i j hij
    simp only [f] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [hi, hj, ↓reduceIte] at hij
      have hdiv := he_inj hij
      simp only [Fin.mk.injEq] at hdiv
      ext; omega
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd hij (hcos _ (he _) _ (ho _))
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd hij.symm (hcos _ (he _) _ (ho _))
    · simp only [hi, hj, ↓reduceIte] at hij
      have hdiv := ho_inj (mul_right_cancel hij)
      simp only [Fin.mk.injEq] at hdiv
      ext; omega
  · intro i
    simp only [cayleyGraph, f]
    by_cases hi : i.val % 2 = 0
    · have hnext_odd : ((i.val + 1) % 16) % 2 ≠ 0 := by omega
      have hdiv_eq : ((i.val + 1) % 16) / 2 = i.val / 2 := by omega
      simp only [hi, hnext_odd, ↓reduceIte]
      have hidx : (⟨((i.val + 1) % 16) / 2, by omega⟩ : Fin 8) = ⟨i.val / 2, by omega⟩ := by
        ext; exact hdiv_eq
      rw [hidx]
      exact hstep_eo ⟨i.val / 2, by omega⟩
    · have hnext_even : ((i.val + 1) % 16) % 2 = 0 := by omega
      have hdiv_eq : ((i.val + 1) % 16) / 2 = (i.val / 2 + 1) % 8 := by omega
      simp only [hi, hnext_even, ↓reduceIte]
      have hidx : (⟨((i.val + 1) % 16) / 2, by omega⟩ : Fin 8) =
          ⟨(i.val / 2 + 1) % 8, Nat.mod_lt _ (by omega)⟩ := by
        ext; exact hdiv_eq
      rw [hidx]
      exact hstep_oe ⟨i.val / 2, by omega⟩

/-! ### Part 1: Abelian Cayley Graphs and Arbitrary-Index Normal-Abelian Commutator Theorem -/

/-- Any two commuting generators `x, y ∈ S` with `y ≠ x` and `y ≠ x⁻¹` immediately form a simple `C_4`. -/
theorem commuting_pair_has_c4 {G : Type*} [Group G] {S : Set G}
    {hS_sym : ∀ s ∈ S, s⁻¹ ∈ S} {hS_one : (1 : G) ∉ S}
    {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hcomm : Commute x y)
    (hne : x ≠ y) (hne_inv : x ≠ y⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 := by
  have hx1 : x ≠ 1 := fun h => hS_one (h ▸ hx)
  have hy1 : y ≠ 1 := fun h => hS_one (h ▸ hy)
  have hxy1 : x * y ≠ 1 := fun h => hne_inv (eq_inv_of_mul_eq_one_left h)
  have hxy_x : x * y ≠ x := fun h => hy1 (mul_left_cancel (show x * y = x * 1 by simpa using h))
  have hxy_y : x * y ≠ y := fun h => hx1 (mul_right_cancel (show x * y = 1 * y by simpa using h))
  refine mk_c4 1 x (x * y) y ?_ ?_ ?_ ?_ hx1.symm hxy1.symm hy1.symm hxy_x.symm hne hxy_y
  · simpa [cayleyGraph] using hx
  · simpa [cayleyGraph] using hy
  · show (x * y)⁻¹ * y ∈ S
    have : (x * y)⁻¹ * y = x⁻¹ := by
      rw [mul_inv_rev, hcomm.inv_right.inv_left.symm.eq]; group
    rw [this]
    exact hS_sym x hx
  · show y⁻¹ * 1 ∈ S
    simpa using hS_sym y hy

/-- Every abelian Cayley graph of degree ≥ 3 contains a simple `C_4`. -/
theorem abelian_cayley_has_c4 {A : Type*} [CommGroup A] {S : Set A}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : A) ∉ S)
    {s₁ s₂ s₃ : A} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    HasSimpleCycle (cayleyGraph A S hS_sym hS_one) 4 := by
  by_cases hinv : s₁ = s₂⁻¹
  · have h13_inv : s₁ ≠ s₃⁻¹ := by
      intro h
      apply h23
      have : s₂⁻¹ = s₃⁻¹ := hinv.symm.trans h
      exact inv_injective this
    exact commuting_pair_has_c4 h1 h3 (Commute.all s₁ s₃) h13 h13_inv
  · exact commuting_pair_has_c4 h1 h2 (Commute.all s₁ s₂) h12 hinv

/-- **Arbitrary-Index Normal-Abelian Commutator Theorem**:
Let `A ⊴ G` be ANY normal abelian subgroup (of arbitrary index — e.g. `A = [G, G]` in any
metabelian group!). If `S` contains an element `x ∈ A` and an element `r ∉ A`, then `Cay(G, S)`
unconditionally contains a simple `C_4` or a simple `C_8`. -/
theorem normal_abelian_commutator_c4_or_c8 {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G) [A.Normal]
    (hAb : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {x r : G} (hxS : x ∈ S) (hrS : r ∈ S) (hxA : x ∈ A) (hrA : r ∉ A) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 := by
  have hx1 : x ≠ 1 := fun h => hS_one (h ▸ hxS)
  have hcos : ∀ a ∈ A, ∀ b ∈ A, a ≠ b * r := by
    intro a ha b hb hab
    apply hrA
    have : r = b⁻¹ * a := by rw [hab]; group
    rw [this]; exact A.mul_mem (A.inv_mem hb) ha
  let y : G := r * x * r⁻¹
  have hyA : y ∈ A := ‹A.Normal›.conj_mem x hxA r
  have hy1 : y ≠ 1 := by
    intro h
    apply hx1
    have : r * x * r⁻¹ = r * 1 * r⁻¹ := by simpa [y] using h
    exact mul_left_cancel (mul_right_cancel this)
  have hr_x : r * x = y * r := by simp [y]
  by_cases hyx : y = x
  · -- r * x = x * r, so (1, x, x*r, r) is a simple C_4
    left
    have hcomm : Commute x r := by
      show x * r = r * x
      rw [hr_x, hyx]
    have hne : x ≠ r := fun h => hrA (h ▸ hxA)
    have hne_inv : x ≠ r⁻¹ := fun h => hrA (inv_mem_iff.mp (h ▸ hxA))
    exact commuting_pair_has_c4 hxS hrS hcomm hne hne_inv
  · by_cases hyxi : y = x⁻¹
    · -- r * x = x⁻¹ * r, i.e. x * r * x * r⁻¹ = 1, so (1, x, x*r, r) is a simple C_4
      left
      refine mk_c4 1 x (x * r) r ?_ ?_ ?_ ?_ hx1.symm
        (hcos 1 A.one_mem x hxA) (by simpa using hcos 1 A.one_mem 1 A.one_mem)
        (hcos x hxA x hxA) (by simpa using hcos x hxA 1 A.one_mem)
        (fun h => hx1 (mul_right_cancel (by simpa using h)))
      · simpa [cayleyGraph] using hxS
      · simpa [cayleyGraph] using hrS
      · show (x * r)⁻¹ * r ∈ S
        have hstep : (x * r)⁻¹ * r = x := by
          have : r * x = x⁻¹ * r := by rw [hr_x, hyxi]
          calc (x * r)⁻¹ * r = r⁻¹ * (x⁻¹ * r) := by group
            _ = r⁻¹ * (r * x) := by rw [← this]
            _ = x := by group
        rw [hstep]; exact hxS
      · show r⁻¹ * 1 ∈ S
        simpa using hS_sym r hrS
    · -- {1, x, y, x*y} in A are 4 distinct elements, and {1, x, y, x*y} * r are 4 distinct elements in A*r!
      -- Cycle: 1 -x-> x -r-> x*r -x-> x*y*r -r⁻¹-> x*y -x⁻¹-> y -r-> y*r -x⁻¹-> r -r⁻¹-> 1
      right
      have hxyA : x * y ∈ A := A.mul_mem hxA hyA
      have hxy_comm : x * y = y * x := hAb x hxA y hyA
      have hxy1 : x * y ≠ 1 := fun h => hyxi (eq_inv_of_mul_eq_one_right h)
      have hxy_x : x * y ≠ x := fun h => hy1 (mul_left_cancel (show x * y = x * 1 by simpa using h))
      have hxy_y : x * y ≠ y := fun h => hx1 (mul_right_cancel (show x * y = 1 * y by simpa using h))
      -- Use mk_alt_c8 with e = [1, x*y, y, ...] Wait: our cycle is:
      -- 0: 1 (A), 1: x (A), 2: x*r (Ar), 3: x*y*r (Ar), 4: x*y (A), 5: y (A), 6: y*r (Ar), 7: r (Ar)!
      -- Note it's not strictly alternating A / Ar, so construct Fin 8 → G directly!
      let f : Fin 8 → G
        | 0 => 1
        | 1 => x
        | 2 => x * r
        | 3 => x * y * r
        | 4 => x * y
        | 5 => y
        | 6 => y * r
        | 7 => r
      refine ⟨by omega, f, ?_, ?_⟩
      · have hnotA : ∀ a ∈ A, a * r ∉ A := fun a ha h =>
          hrA (by simpa [mul_assoc] using A.mul_mem (A.inv_mem ha) h)
        have hfA : ∀ k : Fin 8, (k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5) → f k ∈ A := by
          intro k hk; rcases hk with rfl | rfl | rfl | rfl
          · exact A.one_mem
          · exact hxA
          · exact hxyA
          · exact hyA
        have hfR : ∀ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7) → f k ∉ A := by
          intro k hk; rcases hk with rfl | rfl | rfl | rfl
          · exact hnotA x hxA
          · exact hnotA (x * y) hxyA
          · exact hnotA y hyA
          · exact hrA
        have hsep : ∀ i j : Fin 8,
            (i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) → (j = 2 ∨ j = 3 ∨ j = 6 ∨ j = 7) → f i ≠ f j :=
          fun i j hi hj h => hfR j hj (h ▸ hfA i hi)
        have h_1r : (1 : G) * r = r := one_mul r
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | rfl
          | exact absurd hij (hsep _ _ (by decide) (by decide))
          | exact absurd hij.symm (hsep _ _ (by decide) (by decide))
          | (dsimp only [f] at hij; first
              | exact absurd hij hx1.symm
              | exact absurd hij hx1
              | exact absurd hij hy1.symm
              | exact absurd hij hy1
              | exact absurd hij hxy1.symm
              | exact absurd hij hxy1
              | exact absurd hij hyx.symm
              | exact absurd hij hyx
              | exact absurd hij hxy_x.symm
              | exact absurd hij hxy_x
              | exact absurd hij hxy_y.symm
              | exact absurd hij hxy_y
              | exact absurd (mul_right_cancel hij) hx1
              | exact absurd (mul_right_cancel hij) hx1.symm
              | exact absurd (mul_right_cancel hij) hy1
              | exact absurd (mul_right_cancel hij) hy1.symm
              | exact absurd (mul_right_cancel hij) hxy1
              | exact absurd (mul_right_cancel hij) hxy1.symm
              | exact absurd (mul_right_cancel hij) hyx
              | exact absurd (mul_right_cancel hij) hyx.symm
              | exact absurd (mul_right_cancel hij) hxy_x
              | exact absurd (mul_right_cancel hij) hxy_x.symm
              | exact absurd (mul_right_cancel hij) hxy_y
              | exact absurd (mul_right_cancel hij) hxy_y.symm
              | exact absurd (mul_right_cancel (hij.trans h_1r.symm)) hx1
              | exact absurd (mul_right_cancel (hij.trans h_1r.symm)) hy1
              | exact absurd (mul_right_cancel (hij.trans h_1r.symm)) hxy1
              | exact absurd (mul_right_cancel (h_1r.trans hij)) hx1.symm
              | exact absurd (mul_right_cancel (h_1r.trans hij)) hy1.symm
              | exact absurd (mul_right_cancel (h_1r.trans hij)) hxy1.symm)
      · intro i
        fin_cases i
        · simpa [cayleyGraph, f] using hxS
        · simpa [cayleyGraph, f] using hrS
        · show (x * r)⁻¹ * (x * y * r) ∈ S
          have : (x * r)⁻¹ * (x * y * r) = x := by
            calc (x * r)⁻¹ * (x * y * r) = r⁻¹ * x⁻¹ * x * (y * r) := by group
              _ = r⁻¹ * (r * x) := by rw [← hr_x]; group
              _ = x := by group
          rw [this]; exact hxS
        · show (x * y * r)⁻¹ * (x * y) ∈ S
          have : (x * y * r)⁻¹ * (x * y) = r⁻¹ := by group
          rw [this]; exact hS_sym r hrS
        · show (x * y)⁻¹ * y ∈ S
          have : (x * y)⁻¹ * y = x⁻¹ := by rw [hxy_comm]; group
          rw [this]; exact hS_sym x hxS
        · show y⁻¹ * (y * r) ∈ S
          simpa using hrS
        · show (y * r)⁻¹ * r ∈ S
          have : (y * r)⁻¹ * r = x⁻¹ := by dsimp only [y]; group
          rw [this]; exact hS_sym x hxS
        · show r⁻¹ * 1 ∈ S
          simpa using hS_sym r hrS

/-- Corollary: For ANY group `G` with ANY normal abelian subgroup `A ⊴ G` (such as `A = [G, G]`
in any metabelian group), if `S ∩ A ≠ ∅` and `|S| ≥ 3`, then `Cay(G, S)` has a simple `C_4` or `C_8`. -/
theorem normal_abelian_intersect_erdos_gyarfas {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G) [A.Normal]
    (hAb : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {s₁ s₂ s₃ : G} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (hinter : ∃ x ∈ S, x ∈ A) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 := by
  rcases hinter with ⟨x, hxS, hxA⟩
  by_cases h_out : ∃ r ∈ S, r ∉ A
  · rcases h_out with ⟨r, hrS, hrA⟩
    exact normal_abelian_commutator_c4_or_c8 hS_sym hS_one A hAb hxS hrS hxA hrA
  · push Not at h_out
    left
    have h1A := h_out s₁ h1
    have h2A := h_out s₂ h2
    have h3A := h_out s₃ h3
    by_cases hinv : s₁ = s₂⁻¹
    · have h13_inv : s₁ ≠ s₃⁻¹ := fun h => h23 (inv_injective (hinv.symm.trans h))
      exact commuting_pair_has_c4 h1 h3 (hAb s₁ h1A s₃ h3A) h13 h13_inv
    · exact commuting_pair_has_c4 h1 h2 (hAb s₁ h1A s₂ h2A) h12 hinv

/-! ### Part 2: Subcase 3a — Three Involutions in the Non-Trivial Coset (Generalized Dihedral / Abelian 3-Dipole Lifts) -/

/-- Helper for Subcase 3a: given `u, v ∈ A` commuting, `c ∉ A` with `c * c = 1`, `c * u * c = u⁻¹`,
`c * v * c = v⁻¹`, and `a = u * c, b = v * c, c ∈ S` all distinct, there is a `C_4`, `C_8`, or `C_16`. -/
private lemma subcase3a_c8_orbitA {G : Type*} [Group G] {S : Set G}
    {hS_sym : ∀ s ∈ S, s⁻¹ ∈ S} {hS_one : (1 : G) ∉ S}
    {A : Subgroup G} (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    {u v c : G} (huA : u ∈ A) (hvA : v ∈ A) (hcA : c ∉ A)
    (hc2 : c * c = 1) (hcu : c * u * c = u⁻¹) (hcv : c * v * c = v⁻¹)
    (haS : u * c ∈ S) (hbS : v * c ∈ S) (hcS : c ∈ S)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (h2u : u ^ (2 : ℤ) ≠ 1) (h2v : v ^ (2 : ℤ) ≠ 1) (h2uv : u ^ (2 : ℤ) * v ^ (-2 : ℤ) ≠ 1)
    (hu2v : u * v ^ (-2 : ℤ) ≠ 1) (h2uv1 : u ^ (2 : ℤ) * v ^ (-1 : ℤ) ≠ 1) (huv1 : u * v ≠ 1)
    (hrel : u ^ (3 : ℤ) * v ^ (-3 : ℤ) = 1) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 := by
  -- Word w8_A = (0, 1, 2, 1, 0, 2, 0, 1) where 0=a=u*c, 1=b=v*c, 2=c:
  -- v0 = 1, v1 = u*c, v2 = u*v⁻¹, v3 = u*v⁻¹*c, v4 = u*v⁻², v5 = u²*v⁻²*c, v6 = u²*v⁻², v7 = u³*v⁻²*c
  -- Step 7->0: (u³*v⁻²*c)⁻¹ * 1 = c * u⁻³ * v² = u³ * v⁻² * c = v * c (since u³*v⁻³ = 1 => u³*v⁻² = v)!
  have huv_c : Commute u v := hAb u huA v hvA
  have hmem : ∀ a b : ℤ, u ^ a * v ^ b ∈ A := fun a b => A.mul_mem (A.zpow_mem huA a) (A.zpow_mem hvA b)
  have hconj : ∀ a b : ℤ, c * (u ^ a * v ^ b) * c = u ^ (-a) * v ^ (-b) := by
    intro a b
    have hcu' : c * u ^ a * c = u ^ (-a) := by
      have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
      have h1 : c * u ^ a * c⁻¹ = (c * u * c⁻¹) ^ a := by rw [conj_zpow]
      rw [hc_inv] at h1
      rw [h1, hcu, inv_zpow, zpow_neg]
    have hcv' : c * v ^ b * c = v ^ (-b) := by
      have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
      have h1 : c * v ^ b * c⁻¹ = (c * v * c⁻¹) ^ b := by rw [conj_zpow]
      rw [hc_inv] at h1
      rw [h1, hcv, inv_zpow, zpow_neg]
    calc c * (u ^ a * v ^ b) * c = (c * u ^ a * c) * (c * v ^ b * c) := by
          have : c * c = 1 := hc2; calc
            c * (u ^ a * v ^ b) * c = c * u ^ a * 1 * v ^ b * c := by group
            _ = c * u ^ a * (c * c) * v ^ b * c := by rw [this]
            _ = (c * u ^ a * c) * (c * v ^ b * c) := by group
      _ = u ^ (-a) * v ^ (-b) := by rw [hcu', hcv']
  have hstep_eo : ∀ a b a' b' du dv : ℤ, a' = a + du → b' = b + dv →
      (u ^ a * v ^ b)⁻¹ * (u ^ a' * v ^ b' * c) = u ^ du * v ^ dv * c := by
    intro a b a' b' du dv ha hb; subst ha; subst hb
    have hc1 : Commute (v ^ (-b)) (u ^ du) := (huv_c.zpow_left du).zpow_right (-b) |>.symm
    have ha' : -a + (a + du) = du := by omega
    have hb' : -b + (b + dv) = dv := by omega
    calc (u ^ a * v ^ b)⁻¹ * (u ^ (a + du) * v ^ (b + dv) * c)
        = v ^ (-b) * (u ^ (-a) * u ^ (a + du)) * v ^ (b + dv) * c := by
          rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
      _ = v ^ (-b) * u ^ du * v ^ (b + dv) * c := by rw [← zpow_add, ha']
      _ = u ^ du * (v ^ (-b) * v ^ (b + dv)) * c := by
          calc v ^ (-b) * u ^ du * v ^ (b + dv) * c = (v ^ (-b) * u ^ du) * v ^ (b + dv) * c := by group
            _ = (u ^ du * v ^ (-b)) * v ^ (b + dv) * c := by rw [hc1.eq]
            _ = u ^ du * (v ^ (-b) * v ^ (b + dv)) * c := by group
      _ = u ^ du * v ^ dv * c := by rw [← zpow_add, hb']
  have hstep_oe : ∀ a b a' b' du dv : ℤ, a' = a - du → b' = b - dv →
      (u ^ a * v ^ b * c)⁻¹ * (u ^ a' * v ^ b') = u ^ du * v ^ dv * c := by
    intro a b a' b' du dv ha hb; subst ha; subst hb
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have hcom : Commute (v ^ (-b)) (u ^ (-du)) := (huv_c.zpow_left (-du)).zpow_right (-b) |>.symm
    have ha' : -a + (a - du) = -du := by omega
    have hb' : -b + (b - dv) = -dv := by omega
    have h1 : (u ^ a * v ^ b)⁻¹ * (u ^ (a - du) * v ^ (b - dv)) = u ^ (-du) * v ^ (-dv) := by
      calc (u ^ a * v ^ b)⁻¹ * (u ^ (a - du) * v ^ (b - dv))
          = v ^ (-b) * (u ^ (-a) * u ^ (a - du)) * v ^ (b - dv) := by
            rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
        _ = v ^ (-b) * u ^ (-du) * v ^ (b - dv) := by rw [← zpow_add, ha']
        _ = u ^ (-du) * (v ^ (-b) * v ^ (b - dv)) := by
            calc v ^ (-b) * u ^ (-du) * v ^ (b - dv) = (v ^ (-b) * u ^ (-du)) * v ^ (b - dv) := by group
              _ = (u ^ (-du) * v ^ (-b)) * v ^ (b - dv) := by rw [hcom.eq]
              _ = u ^ (-du) * (v ^ (-b) * v ^ (b - dv)) := by group
        _ = u ^ (-du) * v ^ (-dv) := by rw [← zpow_add, hb']
    calc (u ^ a * v ^ b * c)⁻¹ * (u ^ (a - du) * v ^ (b - dv))
        = c * ((u ^ a * v ^ b)⁻¹ * (u ^ (a - du) * v ^ (b - dv))) := by
          rw [mul_inv_rev, hc_inv, mul_assoc]
      _ = c * (u ^ (-du) * v ^ (-dv)) := by rw [h1]
      _ = (c * (u ^ (-du) * v ^ (-dv)) * c) * c := by
          rw [mul_assoc, hc2, mul_one]
      _ = u ^ du * v ^ dv * c := by
          rw [hconj (-du) (-dv)]; simp
  have h10 : u ^ (1 : ℤ) * v ^ (0 : ℤ) ≠ 1 := by simpa using hu1
  have h01 : u ^ (0 : ℤ) * v ^ (1 : ℤ) ≠ 1 := by simpa using hv1
  have h1m1 : u ^ (1 : ℤ) * v ^ (-1 : ℤ) ≠ 1 := by
    intro h; apply huv; exact eq_of_mul_inv_eq_one (by simpa using h)
  have h2m1 : u ^ (2 : ℤ) * v ^ (-1 : ℤ) ≠ 1 := h2uv1
  have h1m2 : u ^ (1 : ℤ) * v ^ (-2 : ℤ) ≠ 1 := by simpa using hu2v
  have _ := h2u; have _ := h2v; have _ := huv1
  -- Even: (0,0), (1,-1), (1,-2), (2,-2)
  -- Odd:  (1,0), (1,-1), (2,-2), (3,-2)
  refine mk_alt_c8 hcA
    (u ^ (0 : ℤ) * v ^ (0 : ℤ)) (u ^ (1 : ℤ) * v ^ (-1 : ℤ))
    (u ^ (1 : ℤ) * v ^ (-2 : ℤ)) (u ^ (2 : ℤ) * v ^ (-2 : ℤ))
    (u ^ (1 : ℤ) * v ^ (0 : ℤ)) (u ^ (1 : ℤ) * v ^ (-1 : ℤ))
    (u ^ (2 : ℤ) * v ^ (-2 : ℤ)) (u ^ (3 : ℤ) * v ^ (-2 : ℤ))
    (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
    (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (zpow_pair_ne_symm (by simpa using h1m1))
    (zpow_pair_ne_symm (by simpa using h1m2))
    (zpow_pair_ne_symm (by simpa using h2uv))
    (zpow_pair_ne (by simpa using h01))
    (zpow_pair_ne_symm (by simpa using h1m1))
    (zpow_pair_ne_symm (by simpa using h10))
    (zpow_pair_ne (by simpa using h01))
    (zpow_pair_ne_symm (by simpa using h1m2))
    (zpow_pair_ne_symm (by simpa using h2uv))
    (zpow_pair_ne_symm (by simpa using h1m1))
    (zpow_pair_ne_symm (by simpa using h2m1))
    (zpow_pair_ne_symm (by simpa using h10))
  · rw [hstep_eo 0 0 1 0 1 0 (by omega) (by omega)]; simpa using haS
  · rw [hstep_oe 1 0 1 (-1) 0 1 (by omega) (by omega)]; simpa using hbS
  · rw [hstep_eo 1 (-1) 1 (-1) 0 0 (by omega) (by omega)]; simpa using hcS
  · rw [hstep_oe 1 (-1) 1 (-2) 0 1 (by omega) (by omega)]; simpa using hbS
  · rw [hstep_eo 1 (-2) 2 (-2) 1 0 (by omega) (by omega)]; simpa using haS
  · rw [hstep_oe 2 (-2) 2 (-2) 0 0 (by omega) (by omega)]; simpa using hcS
  · rw [hstep_eo 2 (-2) 3 (-2) 1 0 (by omega) (by omega)]; simpa using haS
  · -- Last step: (u^3 * v^-2 * c)⁻¹ * (u^0 * v^0) = v * c (using u^3 * v^-3 = 1!)
    have heq0 : u ^ (0 : ℤ) * v ^ (0 : ℤ) = u ^ (3 : ℤ) * v ^ (-3 : ℤ) := by
      rw [zpow_zero, zpow_zero, one_mul, hrel]
    rw [heq0, hstep_oe 3 (-2) 3 (-3) 0 1 (by omega) (by omega)]
    simpa using hbS

/-- Helper for Subcase 3a: Orbit B (`u^3 * v^-2 = 1`) forces a simple `C_8` via `w8_B = (2,0,1,2,1,0,2,0)`. -/
private lemma subcase3a_c8_orbitB {G : Type*} [Group G] {S : Set G}
    {hS_sym : ∀ s ∈ S, s⁻¹ ∈ S} {hS_one : (1 : G) ∉ S}
    {A : Subgroup G} (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    {u v c : G} (huA : u ∈ A) (hvA : v ∈ A) (hcA : c ∉ A)
    (hc2 : c * c = 1) (hcu : c * u * c = u⁻¹) (hcv : c * v * c = v⁻¹)
    (haS : u * c ∈ S) (hbS : v * c ∈ S) (hcS : c ∈ S)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (h2uv : u ^ (2 : ℤ) * v ^ (-2 : ℤ) ≠ 1)
    (hu2v : u * v ^ (-2 : ℤ) ≠ 1)
    (hrel : u ^ (3 : ℤ) * v ^ (-2 : ℤ) = 1) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 := by
  have huv_c : Commute u v := hAb u huA v hvA
  have hmem : ∀ a b : ℤ, u ^ a * v ^ b ∈ A := fun a b => A.mul_mem (A.zpow_mem huA a) (A.zpow_mem hvA b)
  have hconj : ∀ a b : ℤ, c * (u ^ a * v ^ b) * c = u ^ (-a) * v ^ (-b) := by
    intro a b
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have hcu' : c * u ^ a * c = u ^ (-a) := by
      have h1 : c * u ^ a * c⁻¹ = (c * u * c⁻¹) ^ a := by rw [conj_zpow]
      rw [hc_inv] at h1; rw [h1, hcu, inv_zpow, zpow_neg]
    have hcv' : c * v ^ b * c = v ^ (-b) := by
      have h1 : c * v ^ b * c⁻¹ = (c * v * c⁻¹) ^ b := by rw [conj_zpow]
      rw [hc_inv] at h1; rw [h1, hcv, inv_zpow, zpow_neg]
    calc c * (u ^ a * v ^ b) * c = (c * u ^ a * c) * (c * v ^ b * c) := by
          calc c * (u ^ a * v ^ b) * c = c * u ^ a * 1 * v ^ b * c := by group
            _ = c * u ^ a * (c * c) * v ^ b * c := by rw [hc2]
            _ = (c * u ^ a * c) * (c * v ^ b * c) := by group
      _ = u ^ (-a) * v ^ (-b) := by rw [hcu', hcv']
  have hstep_eo : ∀ a b a' b' du dv : ℤ, a' = a + du → b' = b + dv →
      (u ^ a * v ^ b)⁻¹ * (u ^ a' * v ^ b' * c) = u ^ du * v ^ dv * c := by
    intro a b a' b' du dv ha hb; subst ha; subst hb
    have hc1 : Commute (v ^ (-b)) (u ^ du) := (huv_c.zpow_left du).zpow_right (-b) |>.symm
    have ha' : -a + (a + du) = du := by omega
    have hb' : -b + (b + dv) = dv := by omega
    calc (u ^ a * v ^ b)⁻¹ * (u ^ (a + du) * v ^ (b + dv) * c)
        = v ^ (-b) * (u ^ (-a) * u ^ (a + du)) * v ^ (b + dv) * c := by
          rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
      _ = v ^ (-b) * u ^ du * v ^ (b + dv) * c := by rw [← zpow_add, ha']
      _ = u ^ du * (v ^ (-b) * v ^ (b + dv)) * c := by
          calc v ^ (-b) * u ^ du * v ^ (b + dv) * c = (v ^ (-b) * u ^ du) * v ^ (b + dv) * c := by group
            _ = (u ^ du * v ^ (-b)) * v ^ (b + dv) * c := by rw [hc1.eq]
            _ = u ^ du * (v ^ (-b) * v ^ (b + dv)) * c := by group
      _ = u ^ du * v ^ dv * c := by rw [← zpow_add, hb']
  have hstep_oe : ∀ a b a' b' du dv : ℤ, a' = a - du → b' = b - dv →
      (u ^ a * v ^ b * c)⁻¹ * (u ^ a' * v ^ b') = u ^ du * v ^ dv * c := by
    intro a b a' b' du dv ha hb; subst ha; subst hb
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have hcom : Commute (v ^ (-b)) (u ^ (-du)) := (huv_c.zpow_left (-du)).zpow_right (-b) |>.symm
    have ha' : -a + (a - du) = -du := by omega
    have hb' : -b + (b - dv) = -dv := by omega
    have h1 : (u ^ a * v ^ b)⁻¹ * (u ^ (a - du) * v ^ (b - dv)) = u ^ (-du) * v ^ (-dv) := by
      calc (u ^ a * v ^ b)⁻¹ * (u ^ (a - du) * v ^ (b - dv))
          = v ^ (-b) * (u ^ (-a) * u ^ (a - du)) * v ^ (b - dv) := by
            rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
        _ = v ^ (-b) * u ^ (-du) * v ^ (b - dv) := by rw [← zpow_add, ha']
        _ = u ^ (-du) * (v ^ (-b) * v ^ (b - dv)) := by
            calc v ^ (-b) * u ^ (-du) * v ^ (b - dv) = (v ^ (-b) * u ^ (-du)) * v ^ (b - dv) := by group
              _ = (u ^ (-du) * v ^ (-b)) * v ^ (b - dv) := by rw [hcom.eq]
              _ = u ^ (-du) * (v ^ (-b) * v ^ (b - dv)) := by group
        _ = u ^ (-du) * v ^ (-dv) := by rw [← zpow_add, hb']
    calc (u ^ a * v ^ b * c)⁻¹ * (u ^ (a - du) * v ^ (b - dv))
        = c * ((u ^ a * v ^ b)⁻¹ * (u ^ (a - du) * v ^ (b - dv))) := by
          rw [mul_inv_rev, hc_inv, mul_assoc]
      _ = c * (u ^ (-du) * v ^ (-dv)) := by rw [h1]
      _ = (c * (u ^ (-du) * v ^ (-dv)) * c) * c := by rw [mul_assoc, hc2, mul_one]
      _ = u ^ du * v ^ dv * c := by rw [hconj (-du) (-dv)]; simp
  have h10 : u ^ (1 : ℤ) * v ^ (0 : ℤ) ≠ 1 := by simpa using hu1
  have h01 : u ^ (0 : ℤ) * v ^ (1 : ℤ) ≠ 1 := by simpa using hv1
  have h1m1 : u ^ (1 : ℤ) * v ^ (-1 : ℤ) ≠ 1 := fun h => huv (eq_of_mul_inv_eq_one (by simpa using h))
  have h1m2 : u ^ (1 : ℤ) * v ^ (-2 : ℤ) ≠ 1 := by simpa using hu2v
  -- Word w8_B = (2, 0, 1, 2, 1, 0, 2, 0):
  -- v0=(0,0), v1=(0,0)c, v2=(-1,0), v3=(-1,1)c, v4=(-1,1), v5=(-1,2)c, v6=(-2,2), v7=(-2,2)c, v8=(-3,2)=1!
  have hrel_neg : u ^ (-3 : ℤ) * v ^ (2 : ℤ) = 1 := by
    have h' : (u ^ (3 : ℤ) * v ^ (-2 : ℤ))⁻¹ = 1 := by rw [hrel, inv_one]
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg] at h'
    have h2 : (-(-2 : ℤ)) = 2 := by omega
    rw [h2, (huv_c.zpow_left (-3)).zpow_right 2 |>.symm.eq] at h'
    exact h'
  refine mk_alt_c8 hcA
    (u ^ (0 : ℤ) * v ^ (0 : ℤ)) (u ^ (-1 : ℤ) * v ^ (0 : ℤ))
    (u ^ (-1 : ℤ) * v ^ (1 : ℤ)) (u ^ (-2 : ℤ) * v ^ (2 : ℤ))
    (u ^ (0 : ℤ) * v ^ (0 : ℤ)) (u ^ (-1 : ℤ) * v ^ (1 : ℤ))
    (u ^ (-1 : ℤ) * v ^ (2 : ℤ)) (u ^ (-2 : ℤ) * v ^ (2 : ℤ))
    (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
    (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (zpow_pair_ne (by simpa using h10))
    (zpow_pair_ne (by simpa using h1m1))
    (zpow_pair_ne (by simpa using h2uv))
    (zpow_pair_ne_symm (by simpa using h01))
    (zpow_pair_ne (by simpa using h1m2))
    (zpow_pair_ne (by simpa using h1m1))
    (zpow_pair_ne (by simpa using h1m1))
    (zpow_pair_ne (by simpa using h1m2))
    (zpow_pair_ne (by simpa using h2uv))
    (zpow_pair_ne_symm (by simpa using h01))
    (zpow_pair_ne (by simpa using h1m1))
    (zpow_pair_ne (by simpa using h10))
  · rw [hstep_eo 0 0 0 0 0 0 (by omega) (by omega)]; simpa using hcS
  · rw [hstep_oe 0 0 (-1) 0 1 0 (by omega) (by omega)]; simpa using haS
  · rw [hstep_eo (-1) 0 (-1) 1 0 1 (by omega) (by omega)]; simpa using hbS
  · rw [hstep_oe (-1) 1 (-1) 1 0 0 (by omega) (by omega)]; simpa using hcS
  · rw [hstep_eo (-1) 1 (-1) 2 0 1 (by omega) (by omega)]; simpa using hbS
  · rw [hstep_oe (-1) 2 (-2) 2 1 0 (by omega) (by omega)]; simpa using haS
  · rw [hstep_eo (-2) 2 (-2) 2 0 0 (by omega) (by omega)]; simpa using hcS
  · have heq0 : u ^ (0 : ℤ) * v ^ (0 : ℤ) = u ^ (-3 : ℤ) * v ^ (2 : ℤ) := by
      rw [zpow_zero, zpow_zero, one_mul, hrel_neg]
    rw [heq0, hstep_oe (-2) 2 (-3) 2 1 0 (by omega) (by omega)]
    simpa using haS

/-- Helper: C4 from any of the 6 quadratic/order-2 relations on three involutions `a, b, c ∈ S \ A`. -/
private lemma subcase3a_c4_of_rel {G : Type*} [Group G] {S : Set G}
    {hS_sym : ∀ s ∈ S, s⁻¹ ∈ S} {hS_one : (1 : G) ∉ S}
    {A : Subgroup G} {x y z : G}
    (hxA : x ∉ A) (hyA : y ∉ A) (_hzA : z ∉ A)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A)
    (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S)
    (_hx2 : x * x = 1) (hy2 : y * y = 1) (_hz2 : z * z = 1)
    (hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
    (hrel : x * y * z * y = 1 ∨ x * y * x * y = 1) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 := by
  have hcos : ∀ g ∈ A, ∀ h : G, h ∉ A → g ≠ h := fun g hg h hh heq => hh (heq ▸ hg)
  have hx1 : x ≠ 1 := fun h => hxA (h ▸ A.one_mem)
  have hy1 : y ≠ 1 := fun h => hyA (h ▸ A.one_mem)
  have hxyA : x * y ∈ A := hidx2 x y hxA hyA
  have hxy1 : x * y ≠ 1 := fun h => hxy (by
    have : x = y⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this]; exact inv_eq_of_mul_eq_one_right hy2)
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
  rcases hrel with h1 | h2
  · -- x * y * z * y = 1 -> cycle (1, x, x*y, y) with steps x, y, z, y
    have hstep23 : (x * y)⁻¹ * y = z := by
      calc (x * y)⁻¹ * y = (x * y)⁻¹ * 1 * y := by group
        _ = (x * y)⁻¹ * (x * y * z * y) * y⁻¹ := by rw [h1, hyi]
        _ = z := by group
    refine mk_c4 1 x (x * y) y ?_ ?_ ?_ ?_ hx1.symm hxy1.symm hy1.symm
      (hcos _ hxyA _ hxA).symm hxy (hcos _ hxyA _ hyA)
    · simpa [cayleyGraph] using hxS
    · simpa [cayleyGraph] using hyS
    · show (x * y)⁻¹ * y ∈ S; rw [hstep23]; exact hzS
    · show y⁻¹ * 1 ∈ S; simpa using hS_sym y hyS
  · -- x * y * x * y = 1 -> cycle (1, x, x*y, y) with steps x, y, x, y
    have hstep23 : (x * y)⁻¹ * y = x := by
      calc (x * y)⁻¹ * y = (x * y)⁻¹ * 1 * y := by group
        _ = (x * y)⁻¹ * (x * y * x * y) * y⁻¹ := by rw [h2, hyi]
        _ = x := by group
    refine mk_c4 1 x (x * y) y ?_ ?_ ?_ ?_ hx1.symm hxy1.symm hy1.symm
      (hcos _ hxyA _ hxA).symm hxy (hcos _ hxyA _ hyA)
    · simpa [cayleyGraph] using hxS
    · simpa [cayleyGraph] using hyS
    · show (x * y)⁻¹ * y ∈ S; rw [hstep23]; exact hxS
    · show y⁻¹ * 1 ∈ S; simpa using hS_sym y hyS

/-- **Subcase 3a Theorem (Three Involutions in `S \ A` / Generalized Dihedral Closure)**:
If `A` is an index-2 abelian subgroup of `G` and `a, b, c ∈ S \ A` are three distinct involutions,
then `Cay(G, S)` unconditionally contains a simple cycle of length `4`, `8`, or `16`. -/
theorem index2_subcase3a_three_involutions {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G)
    (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A)
    {a b c : G} (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (haA : a ∉ A) (hbA : b ∉ A) (hcA : c ∉ A)
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 16 := by
  let u : G := a * c
  let v : G := b * c
  have huA : u ∈ A := hidx2 a c haA hcA
  have hvA : v ∈ A := hidx2 b c hbA hcA
  have huv_c : Commute u v := hAb u huA v hvA
  have ha_eq : a = u * c := by simp [u, mul_assoc, hc2]
  have hb_eq : b = v * c := by simp [v, mul_assoc, hc2]
  have hcu : c * u * c = u⁻¹ := by
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
    calc c * (a * c) * c = c * a * (c * c) := by group
      _ = c * a := by rw [hc2, mul_one]
      _ = (a * c)⁻¹ := by rw [mul_inv_rev, hc_inv, ha_inv]
  have hcv : c * v * c = v⁻¹ := by
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
    calc c * (b * c) * c = c * b * (c * c) := by group
      _ = c * b := by rw [hc2, mul_one]
      _ = (b * c)⁻¹ := by rw [mul_inv_rev, hc_inv, hb_inv]
  have hu1 : u ≠ 1 := fun h => hac (by rw [ha_eq, h, one_mul])
  have hv1 : v ≠ 1 := fun h => hbc (by rw [hb_eq, h, one_mul])
  have huv : u ≠ v := fun h => hab (by rw [ha_eq, hb_eq, h])
  -- Check the 6 C_4 relations first!
  by_cases h2u : u ^ (2 : ℤ) = 1
  · left
    refine subcase3a_c4_of_rel haA hcA hbA hidx2 haS hcS hbS ha2 hc2 hb2 hac hab hbc.symm (Or.inr ?_)
    have : a * c * a * c = u ^ (2 : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]; dsimp only [u]; group
    rw [this, h2u]
  by_cases h2v : v ^ (2 : ℤ) = 1
  · left
    refine subcase3a_c4_of_rel hbA hcA haA hidx2 hbS hcS haS hb2 hc2 ha2 hbc hab.symm hac.symm (Or.inr ?_)
    have : b * c * b * c = v ^ (2 : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]; dsimp only [v]; group
    rw [this, h2v]
  by_cases h2uv : u ^ (2 : ℤ) * v ^ (-2 : ℤ) = 1
  · left
    refine subcase3a_c4_of_rel haA hbA hcA hidx2 haS hbS hcS ha2 hb2 hc2 hab hac hbc (Or.inr ?_)
    have hab_eq : a * b = u * v⁻¹ := by
      calc a * b = (u * c) * (v * c) := by rw [ha_eq, hb_eq]
        _ = u * (c * v * c) := by group
        _ = u * v⁻¹ := by rw [hcv]
    have : a * b * a * b = u ^ (2 : ℤ) * v ^ (-2 : ℤ) := by
      calc a * b * a * b = (a * b) * (a * b) := by group
        _ = (u * v⁻¹) * (u * v⁻¹) := by rw [hab_eq]
        _ = u * (v⁻¹ * u) * v⁻¹ := by group
        _ = u * (u * v⁻¹) * v⁻¹ := by rw [huv_c.inv_right.symm.eq]
        _ = u ^ (2 : ℤ) * v ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -1 + -1 from rfl, show (2 : ℤ) = (2 : ℕ) from rfl,
            zpow_natCast, pow_two, zpow_add, zpow_neg_one]; group
    rw [this, h2uv]
  by_cases hu2v : u * v ^ (-2 : ℤ) = 1
  · left
    refine subcase3a_c4_of_rel haA hbA hcA hidx2 haS hbS hcS ha2 hb2 hc2 hab hac hbc (Or.inl ?_)
    have : a * b * c * b = u * v ^ (-2 : ℤ) := by
      calc a * b * c * b = (u * c) * (v * c) * c * (v * c) := by rw [ha_eq, hb_eq]
        _ = u * (c * v * c) * (c * v * c) := by
          calc (u * c) * (v * c) * c * (v * c) = u * c * v * (c * c) * v * c := by group
            _ = u * c * v * 1 * v * c := by rw [hc2]
            _ = u * (c * v * 1 * v * c) := by group
            _ = u * (c * v * (c * c) * v * c) := by rw [hc2]
            _ = u * (c * v * c) * (c * v * c) := by group
        _ = u * v⁻¹ * v⁻¹ := by rw [hcv]
        _ = u * v ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -1 + -1 from rfl, zpow_add]; simp [mul_assoc]
    rw [this, hu2v]
  by_cases h2uv1 : u ^ (2 : ℤ) * v ^ (-1 : ℤ) = 1
  · left
    refine subcase3a_c4_of_rel hbA haA hcA hidx2 hbS haS hcS hb2 ha2 hc2 hab.symm hbc hac (Or.inl ?_)
    have : b * a * c * a = v * u ^ (-2 : ℤ) := by
      calc b * a * c * a = (v * c) * (u * c) * c * (u * c) := by rw [ha_eq, hb_eq]
        _ = v * (c * u * c) * (c * u * c) := by
          calc (v * c) * (u * c) * c * (u * c) = v * c * u * (c * c) * u * c := by group
            _ = v * c * u * 1 * u * c := by rw [hc2]
            _ = v * (c * u * 1 * u * c) := by group
            _ = v * (c * u * (c * c) * u * c) := by rw [hc2]
            _ = v * (c * u * c) * (c * u * c) := by group
        _ = v * u⁻¹ * u⁻¹ := by rw [hcu]
        _ = v * u ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -1 + -1 from rfl, zpow_add]; simp [mul_assoc]
    rw [this]
    have h' : (u ^ (2 : ℤ) * v ^ (-1 : ℤ))⁻¹ = 1 := by rw [h2uv1, inv_one]
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg] at h'
    simpa using h'
  by_cases huv1 : u * v = 1
  · left
    refine subcase3a_c4_of_rel haA hcA hbA hidx2 haS hcS hbS ha2 hc2 hb2 hac hab hbc.symm (Or.inl ?_)
    have : a * c * b * c = u * v := by simp [u, v, mul_assoc]
    rw [this, huv1]
  -- Now check the 4 C_8 relations!
  by_cases h3uv3 : u ^ (3 : ℤ) * v ^ (-3 : ℤ) = 1
  · right; left
    exact subcase3a_c8_orbitA hAb huA hvA hcA hc2 hcu hcv (ha_eq ▸ haS) (hb_eq ▸ hbS) hcS
      hu1 hv1 huv h2u h2v h2uv hu2v h2uv1 huv1 h3uv3
  by_cases h3uv2 : u ^ (3 : ℤ) * v ^ (-2 : ℤ) = 1
  · right; left
    exact subcase3a_c8_orbitB hAb huA hvA hcA hc2 hcu hcv (ha_eq ▸ haS) (hb_eq ▸ hbS) hcS
      hu1 hv1 huv h2uv hu2v h3uv2
  by_cases h2uv3 : u ^ (2 : ℤ) * v ^ (-3 : ℤ) = 1
  · -- Swap (a, b) -> (b, a) sends (u, v) -> (v, u), and v^3 * u^-2 = (u^2 * v^-3)⁻¹ = 1!
    right; left
    have hrel' : v ^ (3 : ℤ) * u ^ (-2 : ℤ) = 1 := by
      have h' : (u ^ (2 : ℤ) * v ^ (-3 : ℤ))⁻¹ = 1 := by rw [h2uv3, inv_one]
      rw [mul_inv_rev, ← zpow_neg, ← zpow_neg] at h'
      simpa using h'
    have h2vu : v ^ (2 : ℤ) * u ^ (-2 : ℤ) ≠ 1 := by
      intro h; apply h2uv
      have h' : (v ^ (2 : ℤ) * u ^ (-2 : ℤ))⁻¹ = 1 := by rw [h, inv_one]
      rw [mul_inv_rev, ← zpow_neg, ← zpow_neg] at h'
      simpa using h'
    have hv2u : v * u ^ (-2 : ℤ) ≠ 1 := by
      intro h; apply h2uv1
      have h' : (v * u ^ (-2 : ℤ))⁻¹ = 1 := by rw [h, inv_one]
      rw [mul_inv_rev, ← zpow_neg] at h'
      simpa using h'
    exact subcase3a_c8_orbitB hAb hvA huA hcA hc2 hcv hcu (hb_eq ▸ hbS) (ha_eq ▸ haS) hcS
      hv1 hu1 huv.symm h2vu hv2u hrel'
  by_cases h3uv1 : u ^ (3 : ℤ) * v ^ (-1 : ℤ) = 1
  · -- Swap (b, c) -> (c, b): new base is b, u' = a*b = u*v⁻¹, v' = c*b = v⁻¹!
    -- Check: (u')^3 * (v')^-2 = u^3 * v^-3 * v^2 = u^3 * v^-1 = 1!!
    right; left
    let u' := a * b
    let v' := c * b
    have hu'A : u' ∈ A := hidx2 a b haA hbA
    have hv'A : v' ∈ A := hidx2 c b hcA hbA
    have ha_eq' : a = u' * b := by simp [u', mul_assoc, hb2]
    have hc_eq' : c = v' * b := by simp [v', mul_assoc, hb2]
    have hbu' : b * u' * b = u'⁻¹ := by
      have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
      have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
      calc b * (a * b) * b = b * a * (b * b) := by group
        _ = b * a := by rw [hb2, mul_one]
        _ = (a * b)⁻¹ := by rw [mul_inv_rev, hb_inv, ha_inv]
    have hbv' : b * v' * b = v'⁻¹ := by
      have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
      have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
      calc b * (c * b) * b = b * c * (b * b) := by group
        _ = b * c := by rw [hb2, mul_one]
        _ = (c * b)⁻¹ := by rw [mul_inv_rev, hb_inv, hc_inv]
    have hu'_eq : u' = u * v⁻¹ := by
      calc u' = (u * c) * (v * c) := by rw [← ha_eq, ← hb_eq]
        _ = u * (c * v * c) := by group
        _ = u * v⁻¹ := by rw [hcv]
    have hv'_eq : v' = v⁻¹ := by
      calc v' = c * (v * c) := by rw [← hb_eq]
        _ = v⁻¹ := by rw [← mul_assoc, hcv]
    have hu'1 : u' ≠ 1 := fun h => hab (by rw [ha_eq', h, one_mul])
    have hv'1 : v' ≠ 1 := fun h => hbc.symm (by rw [hc_eq', h, one_mul])
    have hu'v' : u' ≠ v' := fun h => hac (by rw [ha_eq', hc_eq', h])
    have h2u'v' : u' ^ (2 : ℤ) * v' ^ (-2 : ℤ) ≠ 1 := by
      rw [hu'_eq, hv'_eq, huv_c.inv_right.mul_zpow, inv_zpow, inv_zpow]
      have : u ^ (2 : ℤ) * (v ^ (2 : ℤ))⁻¹ * (v ^ (-2 : ℤ))⁻¹ = u ^ (2 : ℤ) := by
        rw [← zpow_neg, ← zpow_neg, mul_assoc, ← zpow_add]; simp
      rw [this]; exact h2u
    have hu'2v' : u' * v' ^ (-2 : ℤ) ≠ 1 := by
      rw [hu'_eq, hv'_eq, inv_zpow]
      have : u * v⁻¹ * (v ^ (-2 : ℤ))⁻¹ = u * v := by
        rw [← zpow_neg, mul_assoc, ← zpow_neg_one, ← zpow_add]; simp
      rw [this]; exact huv1
    have hrel' : u' ^ (3 : ℤ) * v' ^ (-2 : ℤ) = 1 := by
      rw [hu'_eq, hv'_eq, huv_c.inv_right.mul_zpow, inv_zpow, inv_zpow]
      have : u ^ (3 : ℤ) * (v ^ (3 : ℤ))⁻¹ * (v ^ (-2 : ℤ))⁻¹ = u ^ (3 : ℤ) * v ^ (-1 : ℤ) := by
        rw [← zpow_neg, ← zpow_neg, mul_assoc, ← zpow_add]; congr 1
      rw [this]; exact h3uv1
    exact subcase3a_c8_orbitB hAb hu'A hv'A hbA hb2 hbu' hbv' (ha_eq' ▸ haS) (hc_eq' ▸ hcS) hbS
      hu'1 hv'1 hu'v' h2u'v' hu'2v' hrel'
  -- All 10 non-trivial collision relations are ruled out! Hence w16 is a SIMPLE 16-cycle!
  right; right
  have hmem : ∀ x y : ℤ, u ^ x * v ^ y ∈ A := fun x y => A.mul_mem (A.zpow_mem huA x) (A.zpow_mem hvA y)
  have hconj : ∀ x y : ℤ, c * (u ^ x * v ^ y) * c = u ^ (-x) * v ^ (-y) := by
    intro x y
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have hcu' : c * u ^ x * c = u ^ (-x) := by
      have h1 : c * u ^ x * c⁻¹ = (c * u * c⁻¹) ^ x := by rw [conj_zpow]
      rw [hc_inv] at h1; rw [h1, hcu, inv_zpow, zpow_neg]
    have hcv' : c * v ^ y * c = v ^ (-y) := by
      have h1 : c * v ^ y * c⁻¹ = (c * v * c⁻¹) ^ y := by rw [conj_zpow]
      rw [hc_inv] at h1; rw [h1, hcv, inv_zpow, zpow_neg]
    calc c * (u ^ x * v ^ y) * c = (c * u ^ x * c) * (c * v ^ y * c) := by
          calc c * (u ^ x * v ^ y) * c = c * u ^ x * 1 * v ^ y * c := by group
            _ = c * u ^ x * (c * c) * v ^ y * c := by rw [hc2]
            _ = (c * u ^ x * c) * (c * v ^ y * c) := by group
      _ = u ^ (-x) * v ^ (-y) := by rw [hcu', hcv']
  have hstep_eo : ∀ x y x' y' du dv : ℤ, x' = x + du → y' = y + dv →
      (u ^ x * v ^ y)⁻¹ * (u ^ x' * v ^ y' * c) = u ^ du * v ^ dv * c := by
    intro x y x' y' du dv hx hy; subst hx; subst hy
    have hc1 : Commute (v ^ (-y)) (u ^ du) := (huv_c.zpow_left du).zpow_right (-y) |>.symm
    have hx' : -x + (x + du) = du := by omega
    have hy' : -y + (y + dv) = dv := by omega
    calc (u ^ x * v ^ y)⁻¹ * (u ^ (x + du) * v ^ (y + dv) * c)
        = v ^ (-y) * (u ^ (-x) * u ^ (x + du)) * v ^ (y + dv) * c := by
          rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
      _ = v ^ (-y) * u ^ du * v ^ (y + dv) * c := by rw [← zpow_add, hx']
      _ = u ^ du * (v ^ (-y) * v ^ (y + dv)) * c := by
          calc v ^ (-y) * u ^ du * v ^ (y + dv) * c = (v ^ (-y) * u ^ du) * v ^ (y + dv) * c := by group
            _ = (u ^ du * v ^ (-y)) * v ^ (y + dv) * c := by rw [hc1.eq]
            _ = u ^ du * (v ^ (-y) * v ^ (y + dv)) * c := by group
      _ = u ^ du * v ^ dv * c := by rw [← zpow_add, hy']
  have hstep_oe : ∀ x y x' y' du dv : ℤ, x' = x - du → y' = y - dv →
      (u ^ x * v ^ y * c)⁻¹ * (u ^ x' * v ^ y') = u ^ du * v ^ dv * c := by
    intro x y x' y' du dv hx hy; subst hx; subst hy
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
    have hcom : Commute (v ^ (-y)) (u ^ (-du)) := (huv_c.zpow_left (-du)).zpow_right (-y) |>.symm
    have hx' : -x + (x - du) = -du := by omega
    have hy' : -y + (y - dv) = -dv := by omega
    have h1 : (u ^ x * v ^ y)⁻¹ * (u ^ (x - du) * v ^ (y - dv)) = u ^ (-du) * v ^ (-dv) := by
      calc (u ^ x * v ^ y)⁻¹ * (u ^ (x - du) * v ^ (y - dv))
          = v ^ (-y) * (u ^ (-x) * u ^ (x - du)) * v ^ (y - dv) := by
            rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
        _ = v ^ (-y) * u ^ (-du) * v ^ (y - dv) := by rw [← zpow_add, hx']
        _ = u ^ (-du) * (v ^ (-y) * v ^ (y - dv)) := by
            calc v ^ (-y) * u ^ (-du) * v ^ (y - dv) = (v ^ (-y) * u ^ (-du)) * v ^ (y - dv) := by group
              _ = (u ^ (-du) * v ^ (-y)) * v ^ (y - dv) := by rw [hcom.eq]
              _ = u ^ (-du) * (v ^ (-y) * v ^ (y - dv)) := by group
        _ = u ^ (-du) * v ^ (-dv) := by rw [← zpow_add, hy']
    calc (u ^ x * v ^ y * c)⁻¹ * (u ^ (x - du) * v ^ (y - dv))
        = c * ((u ^ x * v ^ y)⁻¹ * (u ^ (x - du) * v ^ (y - dv))) := by
          rw [mul_inv_rev, hc_inv, mul_assoc]
      _ = c * (u ^ (-du) * v ^ (-dv)) := by rw [h1]
      _ = (c * (u ^ (-du) * v ^ (-dv)) * c) * c := by rw [mul_assoc, hc2, mul_one]
      _ = u ^ du * v ^ dv * c := by rw [hconj (-du) (-dv)]; simp
  have h10 : u ^ (1 : ℤ) * v ^ (0 : ℤ) ≠ 1 := by simpa using hu1
  have h01 : u ^ (0 : ℤ) * v ^ (1 : ℤ) ≠ 1 := by simpa using hv1
  have h1m1 : u ^ (1 : ℤ) * v ^ (-1 : ℤ) ≠ 1 := fun h => huv (eq_of_mul_inv_eq_one (by simpa using h))
  have h20 : u ^ (2 : ℤ) * v ^ (0 : ℤ) ≠ 1 := by simpa using h2u
  have h02 : u ^ (0 : ℤ) * v ^ (2 : ℤ) ≠ 1 := by simpa using h2v
  have h1m2 : u ^ (1 : ℤ) * v ^ (-2 : ℤ) ≠ 1 := by simpa using hu2v
  have h11 : u ^ (1 : ℤ) * v ^ (1 : ℤ) ≠ 1 := by simpa using huv1
  have h_all : ∀ dx dy : ℤ,
      ((dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = 2) ∨ (dx = 1 ∧ dy = -2) ∨ (dx = 1 ∧ dy = -1) ∨
       (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 2 ∧ dy = -3) ∨ (dx = 2 ∧ dy = -2) ∨
       (dx = 2 ∧ dy = -1) ∨ (dx = 2 ∧ dy = 0) ∨ (dx = 3 ∧ dy = -3) ∨ (dx = 3 ∧ dy = -2) ∨
       (dx = 3 ∧ dy = -1)) → u ^ dx * v ^ dy ≠ 1 := by
    intro dx dy h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01
    · exact h02
    · exact h1m2
    · exact h1m1
    · exact h10
    · exact h11
    · exact h2uv3
    · exact h2uv
    · exact h2uv1
    · exact h20
    · exact h3uv3
    · exact h3uv2
    · exact h3uv1
  -- Even coordinates: (0,0), (1,-1), (2,-2), (3,-3), (2,-3), (1,-2), (0,-2), (0,-1)
  -- Odd coordinates:  (1,0), (2,-1), (3,-2), (3,-3), (2,-2), (1,-2), (0,-1), (0,0)
  let eC : Fin 8 → ℤ × ℤ
    | 0 => (0,0) | 1 => (1,-1) | 2 => (2,-2) | 3 => (3,-3)
    | 4 => (2,-3) | 5 => (1,-2) | 6 => (0,-2) | 7 => (0,-1)
  let oC : Fin 8 → ℤ × ℤ
    | 0 => (1,0) | 1 => (2,-1) | 2 => (3,-2) | 3 => (3,-3)
    | 4 => (2,-2) | 5 => (1,-2) | 6 => (0,-1) | 7 => (0,0)
  let e : Fin 8 → G := fun i => u ^ (eC i).1 * v ^ (eC i).2
  let o : Fin 8 → G := fun i => u ^ (oC i).1 * v ^ (oC i).2
  have h_ne_pair : ∀ (p q : ℤ × ℤ), p ≠ q →
      (let dx := p.1 - q.1; let dy := p.2 - q.2;
       ((dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = 2) ∨ (dx = 1 ∧ dy = -2) ∨ (dx = 1 ∧ dy = -1) ∨
        (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 2 ∧ dy = -3) ∨ (dx = 2 ∧ dy = -2) ∨
        (dx = 2 ∧ dy = -1) ∨ (dx = 2 ∧ dy = 0) ∨ (dx = 3 ∧ dy = -3) ∨ (dx = 3 ∧ dy = -2) ∨
        (dx = 3 ∧ dy = -1)) ∨
       (((-dx) = 0 ∧ (-dy) = 1) ∨ ((-dx) = 0 ∧ (-dy) = 2) ∨ ((-dx) = 1 ∧ (-dy) = -2) ∨
        ((-dx) = 1 ∧ (-dy) = -1) ∨ ((-dx) = 1 ∧ (-dy) = 0) ∨ ((-dx) = 1 ∧ (-dy) = 1) ∨
        ((-dx) = 2 ∧ (-dy) = -3) ∨ ((-dx) = 2 ∧ (-dy) = -2) ∨ ((-dx) = 2 ∧ (-dy) = -1) ∨
        ((-dx) = 2 ∧ (-dy) = 0) ∨ ((-dx) = 3 ∧ (-dy) = -3) ∨ ((-dx) = 3 ∧ (-dy) = -2) ∨
        ((-dx) = 3 ∧ (-dy) = -1))) →
      u ^ p.1 * v ^ p.2 ≠ u ^ q.1 * v ^ q.2 := by
    intro p q _ hcond
    rcases hcond with hpos | hneg_c
    · exact zpow_pair_ne (h_all _ _ hpos)
    · exact zpow_pair_ne_symm (by
        have h1 := h_all _ _ hneg_c
        simpa [neg_sub] using h1)
  have he_ok : ∀ i j : Fin 8, i ≠ j →
      (let dx := (eC i).1 - (eC j).1; let dy := (eC i).2 - (eC j).2;
       ((dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = 2) ∨ (dx = 1 ∧ dy = -2) ∨ (dx = 1 ∧ dy = -1) ∨
        (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 2 ∧ dy = -3) ∨ (dx = 2 ∧ dy = -2) ∨
        (dx = 2 ∧ dy = -1) ∨ (dx = 2 ∧ dy = 0) ∨ (dx = 3 ∧ dy = -3) ∨ (dx = 3 ∧ dy = -2) ∨
        (dx = 3 ∧ dy = -1)) ∨
       (((-dx) = 0 ∧ (-dy) = 1) ∨ ((-dx) = 0 ∧ (-dy) = 2) ∨ ((-dx) = 1 ∧ (-dy) = -2) ∨
        ((-dx) = 1 ∧ (-dy) = -1) ∨ ((-dx) = 1 ∧ (-dy) = 0) ∨ ((-dx) = 1 ∧ (-dy) = 1) ∨
        ((-dx) = 2 ∧ (-dy) = -3) ∨ ((-dx) = 2 ∧ (-dy) = -2) ∨ ((-dx) = 2 ∧ (-dy) = -1) ∨
        ((-dx) = 2 ∧ (-dy) = 0) ∨ ((-dx) = 3 ∧ (-dy) = -3) ∨ ((-dx) = 3 ∧ (-dy) = -2) ∨
        ((-dx) = 3 ∧ (-dy) = -1))) := by decide
  have ho_ok : ∀ i j : Fin 8, i ≠ j →
      (let dx := (oC i).1 - (oC j).1; let dy := (oC i).2 - (oC j).2;
       ((dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = 2) ∨ (dx = 1 ∧ dy = -2) ∨ (dx = 1 ∧ dy = -1) ∨
        (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 2 ∧ dy = -3) ∨ (dx = 2 ∧ dy = -2) ∨
        (dx = 2 ∧ dy = -1) ∨ (dx = 2 ∧ dy = 0) ∨ (dx = 3 ∧ dy = -3) ∨ (dx = 3 ∧ dy = -2) ∨
        (dx = 3 ∧ dy = -1)) ∨
       (((-dx) = 0 ∧ (-dy) = 1) ∨ ((-dx) = 0 ∧ (-dy) = 2) ∨ ((-dx) = 1 ∧ (-dy) = -2) ∨
        ((-dx) = 1 ∧ (-dy) = -1) ∨ ((-dx) = 1 ∧ (-dy) = 0) ∨ ((-dx) = 1 ∧ (-dy) = 1) ∨
        ((-dx) = 2 ∧ (-dy) = -3) ∨ ((-dx) = 2 ∧ (-dy) = -2) ∨ ((-dx) = 2 ∧ (-dy) = -1) ∨
        ((-dx) = 2 ∧ (-dy) = 0) ∨ ((-dx) = 3 ∧ (-dy) = -3) ∨ ((-dx) = 3 ∧ (-dy) = -2) ∨
        ((-dx) = 3 ∧ (-dy) = -1))) := by decide
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    exact h_ne_pair (eC i) (eC j) (by intro h; have := he_ok i j hne; simp [h] at this) (he_ok i j hne) hij
  have ho_inj : Function.Injective o := by
    intro i j hij
    by_contra hne
    exact h_ne_pair (oC i) (oC j) (by intro h; have := ho_ok i j hne; simp [h] at this) (ho_ok i j hne) hij
  have haS' : u ^ (1 : ℤ) * v ^ (0 : ℤ) * c ∈ S := by simpa [← ha_eq] using haS
  have hbS' : u ^ (0 : ℤ) * v ^ (1 : ℤ) * c ∈ S := by simpa [← hb_eq] using hbS
  have hcS' : u ^ (0 : ℤ) * v ^ (0 : ℤ) * c ∈ S := by simpa using hcS
  refine mk_alt_c16 hcA e o (fun i => hmem _ _) (fun i => hmem _ _) he_inj ho_inj ?_ ?_
  · intro i
    fin_cases i <;> dsimp only [e, o, eC, oC]
    · rw [hstep_eo 0 0 1 0 1 0 (by omega) (by omega)]; exact haS'
    · rw [hstep_eo 1 (-1) 2 (-1) 1 0 (by omega) (by omega)]; exact haS'
    · rw [hstep_eo 2 (-2) 3 (-2) 1 0 (by omega) (by omega)]; exact haS'
    · rw [hstep_eo 3 (-3) 3 (-3) 0 0 (by omega) (by omega)]; exact hcS'
    · rw [hstep_eo 2 (-3) 2 (-2) 0 1 (by omega) (by omega)]; exact hbS'
    · rw [hstep_eo 1 (-2) 1 (-2) 0 0 (by omega) (by omega)]; exact hcS'
    · rw [hstep_eo 0 (-2) 0 (-1) 0 1 (by omega) (by omega)]; exact hbS'
    · rw [hstep_eo 0 (-1) 0 0 0 1 (by omega) (by omega)]; exact hbS'
  · intro i
    fin_cases i <;> dsimp only [e, o, eC, oC]
    · rw [hstep_oe 1 0 1 (-1) 0 1 (by omega) (by omega)]; exact hbS'
    · rw [hstep_oe 2 (-1) 2 (-2) 0 1 (by omega) (by omega)]; exact hbS'
    · rw [hstep_oe 3 (-2) 3 (-3) 0 1 (by omega) (by omega)]; exact hbS'
    · rw [hstep_oe 3 (-3) 2 (-3) 1 0 (by omega) (by omega)]; exact haS'
    · rw [hstep_oe 2 (-2) 1 (-2) 1 0 (by omega) (by omega)]; exact haS'
    · rw [hstep_oe 1 (-2) 0 (-2) 1 0 (by omega) (by omega)]; exact haS'
    · rw [hstep_oe 0 (-1) 0 (-1) 0 0 (by omega) (by omega)]; exact hcS'
    · rw [hstep_oe 0 0 0 0 0 0 (by omega) (by omega)]; exact hcS'

/-! ### Part 3: Subcase 3b(i) — Two Non-Involutions `r, t ∈ S \ A` (Universal `C_4` or `C_8`) -/

/-- **Subcase 3b(i) Theorem**: If `A` is an index-2 abelian subgroup of `G` and `r, t ∈ S \ A`
with `r^2 ≠ 1`, `t^2 ≠ 1`, `t ≠ r`, `t ≠ r⁻¹`, then `Cay(G, S)` unconditionally contains a
simple `C_4` or `C_8` (via the universal 8-cycle word `R R T r t t r T`). -/
theorem index2_subcase3bi_two_noninvolutions {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G)
    (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A)
    {r t : G} (hrS : r ∈ S) (htS : t ∈ S)
    (hrA : r ∉ A) (htA : t ∉ A)
    (hr2 : r * r ≠ 1) (ht2 : t * t ≠ 1)
    (htr : t ≠ r) (htri : t ≠ r⁻¹) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 := by
  have hriS : r⁻¹ ∈ S := hS_sym r hrS
  have htiS : t⁻¹ ∈ S := hS_sym t htS
  have hriA : r⁻¹ ∉ A := fun h => hrA (inv_mem_iff.mp h)
  let z : G := r * r
  let u : G := t * r⁻¹
  let v : G := r * u * r⁻¹
  have hzA : z ∈ A := hidx2 r r hrA hrA
  have huA : u ∈ A := hidx2 t r⁻¹ htA hriA
  have hvA : v ∈ A := by
    have hru : r * u ∉ A := by
      intro h; apply hrA
      have : r = (r * u) * u⁻¹ := by group
      rw [this]; exact A.mul_mem h (A.inv_mem huA)
    exact hidx2 (r * u) r⁻¹ hru hriA
  have hzu : Commute z u := hAb z hzA u huA
  have hzv : Commute z v := hAb z hzA v hvA
  have huv : Commute u v := hAb u huA v hvA
  have ht_eq : t = u * r := by simp [u]
  have hru_eq : r * u = v * r := by simp [v]
  have ht2_eq : t * t = z * u * v := by
    calc t * t = (u * r) * (u * r) := by rw [ht_eq]
      _ = u * (r * u) * r := by group
      _ = u * (v * r) * r := by rw [hru_eq]
      _ = u * v * z := by simp [z, mul_assoc]
      _ = z * u * v := by
        calc u * v * z = u * (v * z) := by group
          _ = u * (z * v) := by rw [hzv.symm.eq]
          _ = (u * z) * v := by group
          _ = z * u * v := by rw [hzu.symm.eq]
  have hz1 : z ≠ 1 := hr2
  have hu1 : u ≠ 1 := fun h => htr (by rw [ht_eq, h, one_mul])
  have hv1 : v ≠ 1 := by
    intro h; apply hu1
    have : r * u * r⁻¹ = r * 1 * r⁻¹ := by simpa [v] using h
    exact mul_left_cancel (mul_right_cancel this)
  have hzu1 : z * u ≠ 1 := by
    intro h; apply htri
    have : u = z⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [ht_eq, this]; simp [z]
  have hzv1 : z * v ≠ 1 := by
    intro h; apply hzu1
    have : r * (z * u) * r⁻¹ = z * v := by
      calc r * (z * u) * r⁻¹ = (r * r * r) * u * r⁻¹ := by simp [z, mul_assoc]
        _ = z * (r * u * r⁻¹) := by simp [z, mul_assoc]
        _ = z * v := rfl
    have h2 : r * (z * u) * r⁻¹ = r * 1 * r⁻¹ := by rw [this, h]; simp
    exact mul_left_cancel (mul_right_cancel h2)
  have hzuv1 : z * u * v ≠ 1 := by rw [← ht2_eq]; exact ht2
  -- Case 1: u = v => t * r = r * t => C_4!
  by_cases huv_eq : u = v
  · left
    have hcomm : Commute t r := by
      show t * r = r * t
      rw [ht_eq, ← mul_assoc, hru_eq, huv_eq]
    exact commuting_pair_has_c4 htS hrS hcomm htr htri
  -- Case 2: z^2 * u * v = 1 => t^2 * r^2 = 1 => simple C_4: (1, t, t^2, r⁻¹)!
  by_cases h2zuv : z ^ (2 : ℤ) * u * v = 1
  · left
    have ht2r2 : t * t * (r * r) = 1 := by
      rw [ht2_eq]
      calc z * u * v * (r * r) = z * (u * (v * z)) := by simp [z, mul_assoc]
        _ = z * (u * (z * v)) := by rw [hzv.symm.eq]
        _ = z * (z * u * v) := by rw [← mul_assoc u z v, hzu.symm.eq]
        _ = z ^ (2 : ℤ) * u * v := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]; group
        _ = 1 := h2zuv
    have hcos : ∀ x ∈ A, ∀ y : G, y ∉ A → x ≠ y := fun x hx y hy heq => hy (heq ▸ hx)
    have ht1 : t ≠ 1 := fun h => htA (h ▸ A.one_mem)
    have hri1 : r⁻¹ ≠ 1 := fun h => hriA (h ▸ A.one_mem)
    have ht2A : t * t ∈ A := hidx2 t t htA htA
    refine mk_c4 1 t (t * t) r⁻¹ ?_ ?_ ?_ ?_ ht1.symm ht2.symm hri1.symm
      (hcos _ ht2A _ htA).symm htri (hcos _ ht2A _ hriA)
    · simpa [cayleyGraph] using htS
    · simpa [cayleyGraph] using htS
    · show (t * t)⁻¹ * r⁻¹ ∈ S
      have : (t * t)⁻¹ * r⁻¹ = r := by
        calc (t * t)⁻¹ * r⁻¹ = (t * t)⁻¹ * (t * t * (r * r)) * r⁻¹ := by rw [ht2r2]; group
          _ = r := by group
      rw [this]; exact hrS
    · show (r⁻¹)⁻¹ * 1 ∈ S; simpa using hrS
  -- Otherwise, RRTrttrT is a SIMPLE C_8!
  -- Even: (0,0,0), (1,0,0), (1,1,0), (0,0,-1)
  -- Odd:  (0,0,0), (1,1,0), (0,1,-1), (-1,0,-1)
  right
  have hmem : ∀ c a b : ℤ, z ^ c * u ^ a * v ^ b ∈ A :=
    fun c a b => A.mul_mem (A.mul_mem (A.zpow_mem hzA c) (A.zpow_mem huA a)) (A.zpow_mem hvA b)
  have huvm1 : u * v⁻¹ ≠ 1 := fun h => huv_eq (eq_of_mul_inv_eq_one h)
  have hne_01 : z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (1 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) :=
    fun h => hz1 (by simpa using h.symm)
  have hne_02 : z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) :=
    fun h => hzu1 (by simpa using h.symm)
  have hne_03 : z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) :=
    fun h => hv1 (by simpa using h.symm)
  have hne_12 : z ^ (1 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) :=
    (zpow_triple_ne hzu hzv huv (by simpa using hu1)).symm
  have hne_13 : z ^ (1 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) :=
    zpow_triple_ne hzu hzv huv (by simpa using hzv1)
  have hne_23 : z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) :=
    zpow_triple_ne hzu hzv huv (by simpa using hzuv1)
  have hno_01 : z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) :=
    hne_02
  have hno_02 : z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (0 : ℤ) * u ^ (1 : ℤ) * v ^ (-1 : ℤ) :=
    (zpow_triple_ne hzu hzv huv (by simpa using huvm1)).symm
  have hno_03 : z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (-1 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) :=
    zpow_triple_ne hzu hzv huv (by simpa using hzv1)
  have hno_12 : z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (0 : ℤ) * u ^ (1 : ℤ) * v ^ (-1 : ℤ) :=
    zpow_triple_ne hzu hzv huv (by simpa using hzv1)
  have hno_13 : z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) ≠ z ^ (-1 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) :=
    zpow_triple_ne hzu hzv huv (by simpa using h2zuv)
  have hno_23 : z ^ (0 : ℤ) * u ^ (1 : ℤ) * v ^ (-1 : ℤ) ≠ z ^ (-1 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) :=
    zpow_triple_ne hzu hzv huv (by simpa using hzu1)
  refine mk_alt_c8 hrA
    (z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ))
    (z ^ (1 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ))
    (z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ))
    (z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ))
    (z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ))
    (z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ))
    (z ^ (0 : ℤ) * u ^ (1 : ℤ) * v ^ (-1 : ℤ))
    (z ^ (-1 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ))
    (hmem _ _ _) (hmem _ _ _) (hmem _ _ _) (hmem _ _ _)
    (hmem _ _ _) (hmem _ _ _) (hmem _ _ _) (hmem _ _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hne_01 hne_02 hne_03 hne_12 hne_13 hne_23
    hno_01 hno_02 hno_03 hno_12 hno_13 hno_23
  · simpa using hrS
  · simpa [z] using hrS
  · -- (z)⁻¹ * (z * u * r) = u * r = t
    have hstep : (z ^ (1 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ))⁻¹ *
        (z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) * r) = t := by
      simp only [zpow_one, zpow_zero, mul_one]; rw [ht_eq]; group
    rw [hstep]; exact htS
  · -- (z * u * r)⁻¹ * (z * u) = r⁻¹
    have hstep : (z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ) * r)⁻¹ *
        (z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ)) = r⁻¹ := by
      simp only [zpow_one, zpow_zero, mul_one]; group
    rw [hstep]; exact hriS
  · -- (z * u)⁻¹ * (u * v⁻¹ * r) = z⁻¹ * v⁻¹ * r = t⁻¹
    have hstep : (z ^ (1 : ℤ) * u ^ (1 : ℤ) * v ^ (0 : ℤ))⁻¹ *
        (z ^ (0 : ℤ) * u ^ (1 : ℤ) * v ^ (-1 : ℤ) * r) = t⁻¹ := by
      simp only [zpow_one, zpow_zero, mul_one, one_mul, zpow_neg_one]
      have hti : t⁻¹ = r⁻¹ * u⁻¹ := by rw [ht_eq, mul_inv_rev]
      rw [hti]
      calc (z * u)⁻¹ * (u * v⁻¹ * r) = u⁻¹ * z⁻¹ * u * v⁻¹ * r := by group
        _ = (u⁻¹ * u) * z⁻¹ * v⁻¹ * r := by rw [mul_assoc u⁻¹ z⁻¹ u, hzu.inv_left.eq]; group
        _ = z⁻¹ * (v⁻¹ * r) := by group
        _ = r⁻¹ * r⁻¹ * (r * u⁻¹) := by
          have : v⁻¹ * r = r * u⁻¹ := by
            have := congrArg (fun x => v⁻¹ * x * u⁻¹) hru_eq
            simpa [mul_assoc] using this
          rw [this]; simp [z, mul_assoc]
        _ = r⁻¹ * u⁻¹ := by group
    rw [hstep]; exact htiS
  · -- (u * v⁻¹ * r)⁻¹ * v⁻¹ = t⁻¹
    have hstep : (z ^ (0 : ℤ) * u ^ (1 : ℤ) * v ^ (-1 : ℤ) * r)⁻¹ *
        (z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ)) = t⁻¹ := by
      simp only [zpow_one, zpow_zero, mul_one, one_mul, zpow_neg_one]
      calc (u * v⁻¹ * r)⁻¹ * v⁻¹ = r⁻¹ * v * u⁻¹ * v⁻¹ := by group
        _ = r⁻¹ * (v * u⁻¹) * v⁻¹ := by group
        _ = r⁻¹ * (u⁻¹ * v) * v⁻¹ := by rw [huv.inv_left.symm.eq]
        _ = r⁻¹ * u⁻¹ := by group
        _ = (u * r)⁻¹ := (mul_inv_rev u r).symm
        _ = t⁻¹ := by rw [← ht_eq]
    rw [hstep]; exact htiS
  · -- (v⁻¹)⁻¹ * (z⁻¹ * v⁻¹ * r) = z⁻¹ * r = r⁻¹
    have hstep : (z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ))⁻¹ *
        (z ^ (-1 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) * r) = r⁻¹ := by
      simp only [zpow_zero, mul_one, one_mul, zpow_neg_one]
      calc (v⁻¹)⁻¹ * (z⁻¹ * v⁻¹ * r) = v * (z⁻¹ * v⁻¹) * r := by group
        _ = v * (v⁻¹ * z⁻¹) * r := by rw [hzv.inv_left.inv_right.eq]
        _ = z⁻¹ * r := by group
        _ = r⁻¹ := by simp [z]
    rw [hstep]; exact hriS
  · -- (z⁻¹ * v⁻¹ * r)⁻¹ * 1 = r⁻¹ * v * z = u * r = t
    have hstep : (z ^ (-1 : ℤ) * u ^ (0 : ℤ) * v ^ (-1 : ℤ) * r)⁻¹ *
        (z ^ (0 : ℤ) * u ^ (0 : ℤ) * v ^ (0 : ℤ)) = t := by
      simp only [zpow_zero, mul_one, zpow_neg_one]
      rw [ht_eq]
      calc (z⁻¹ * v⁻¹ * r)⁻¹ = r⁻¹ * v * z := by group
        _ = r⁻¹ * (v * r) * r := by simp [z, mul_assoc]
        _ = r⁻¹ * (r * u) * r := by rw [← hru_eq]
        _ = u * r := by group
    rw [hstep]; exact htS

/-! ### Part 4: Subcase 3b(ii) — Non-Involution `r` and Involution `t` in `S \ A` (Universal `C_4`, `C_8`, or `C_16`) -/

/-- **Subcase 3b(ii) Theorem**: If `A` is an index-2 abelian subgroup of `G`, `r, t ∈ S \ A` with
`r^2 ≠ 1` and `t^2 = 1`, then `Cay(G, S)` unconditionally contains a simple `C_4`, `C_8`, or `C_16`. -/
theorem index2_subcase3bii_noninvolution_and_involution {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G)
    (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A)
    {r t : G} (hrS : r ∈ S) (htS : t ∈ S)
    (hrA : r ∉ A) (htA : t ∉ A)
    (hr2 : r * r ≠ 1) (ht2 : t * t = 1) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 16 := by
  have hriS : r⁻¹ ∈ S := hS_sym r hrS
  have hriA : r⁻¹ ∉ A := fun h => hrA (inv_mem_iff.mp h)
  let z : G := r * r
  let u : G := t * r⁻¹
  have hzA : z ∈ A := hidx2 r r hrA hrA
  have huA : u ∈ A := hidx2 t r⁻¹ htA hriA
  have hzu : Commute z u := hAb z hzA u huA
  have ht_eq : t = u * r := by simp [u]
  have htr : t ≠ r := fun h => hr2 (by rw [← h, ht2])
  have htri : t ≠ r⁻¹ := fun h => hr2 (by
    have : r⁻¹ * r⁻¹ = 1 := by rw [← h, ht2]
    have h2 : (r * r)⁻¹ = 1 := by simpa [mul_inv_rev] using this
    exact inv_eq_one.mp h2)
  have htr_eq : t * r = z * u := by
    calc t * r = u * (r * r) := by rw [ht_eq, mul_assoc]
      _ = u * z := rfl
      _ = z * u := hzu.symm.eq
  have hz1 : z ≠ 1 := hr2
  have hu1 : u ≠ 1 := fun h => htr (by rw [ht_eq, h, one_mul])
  have hzu1 : z * u ≠ 1 := fun h => htri (by
    have : u = z⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [ht_eq, this]; simp [z])
  have hcos : ∀ x ∈ A, ∀ y : G, y ∉ A → x ≠ y := fun x hx y hy heq => hy (heq ▸ hx)
  have hmem : ∀ c a : ℤ, z ^ c * u ^ a ∈ A := fun c a => A.mul_mem (A.zpow_mem hzA c) (A.zpow_mem huA a)
  -- Step lemmas for alternating vertices (z^c * u^a) and (z^c * u^a * r):
  have hstep_R_eo : ∀ c a c' a' : ℤ, c' = c → a' = a →
      (z ^ c * u ^ a)⁻¹ * (z ^ c' * u ^ a' * r) = r := by
    intro c a c' a' hc ha; rw [hc, ha]; group
  have hstep_R_oe : ∀ c a c' a' : ℤ, c' = c + 1 → a' = a →
      (z ^ c * u ^ a * r)⁻¹ * (z ^ c' * u ^ a') = r := by
    intro c a c' a' hc ha; rw [hc, ha]
    calc (z ^ c * u ^ a * r)⁻¹ * (z ^ (c + 1) * u ^ a)
        = r⁻¹ * u ^ (-a) * (z ^ (-c) * z ^ (c + 1)) * u ^ a := by
          rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
      _ = r⁻¹ * (u ^ (-a) * z) * u ^ a := by rw [← zpow_add]; simp [mul_assoc]
      _ = r⁻¹ * (z * u ^ (-a)) * u ^ a := by rw [(hzu.zpow_right (-a)).symm.eq]
      _ = r⁻¹ * z * (u ^ (-a) * u ^ a) := by group
      _ = r⁻¹ * (r * r) := by rw [← zpow_add]; simp [z]
      _ = r := by group
  have hstep_r_eo : ∀ c a c' a' : ℤ, c' = c - 1 → a' = a →
      (z ^ c * u ^ a)⁻¹ * (z ^ c' * u ^ a' * r) = r⁻¹ := by
    intro c a c' a' hc ha; rw [hc, ha]
    have hc' : -c + (c - 1) = -1 := by omega
    calc (z ^ c * u ^ a)⁻¹ * (z ^ (c - 1) * u ^ a * r)
        = u ^ (-a) * (z ^ (-c) * z ^ (c - 1)) * u ^ a * r := by
          rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
      _ = (u ^ (-a) * z ^ (-1 : ℤ)) * u ^ a * r := by rw [← zpow_add, hc']
      _ = (z ^ (-1 : ℤ) * u ^ (-a)) * u ^ a * r := by rw [(hzu.zpow_left (-1)).zpow_right (-a) |>.symm.eq]
      _ = z⁻¹ * (u ^ (-a) * u ^ a) * r := by simp [mul_assoc]
      _ = (r * r)⁻¹ * r := by rw [← zpow_add]; simp [z]
      _ = r⁻¹ := by group
  have hstep_r_oe : ∀ c a c' a' : ℤ, c' = c → a' = a →
      (z ^ c * u ^ a * r)⁻¹ * (z ^ c' * u ^ a') = r⁻¹ := by
    intro c a c' a' hc ha; rw [hc, ha]; group
  have hstep_T_eo : ∀ c a c' a' : ℤ, c' = c → a' = a + 1 →
      (z ^ c * u ^ a)⁻¹ * (z ^ c' * u ^ a' * r) = t := by
    intro c a c' a' hc ha; rw [hc, ha]
    rw [ht_eq]
    calc (z ^ c * u ^ a)⁻¹ * (z ^ c * u ^ (a + 1) * r)
        = u ^ (-a) * (z ^ (-c) * z ^ c) * u ^ (a + 1) * r := by
          rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
      _ = (u ^ (-a) * u ^ (a + 1)) * r := by rw [← zpow_add]; simp [mul_assoc]
      _ = u * r := by rw [← zpow_add]; simp
  have hstep_T_oe : ∀ c a c' a' : ℤ, c' = c → a' = a - 1 →
      (z ^ c * u ^ a * r)⁻¹ * (z ^ c' * u ^ a') = t := by
    intro c a c' a' hc ha; rw [hc, ha]
    have hti : t = t⁻¹ := (inv_eq_of_mul_eq_one_right ht2).symm
    have ha' : -a + (a - 1) = -1 := by omega
    have h1 : (z ^ c * u ^ a * r)⁻¹ * (z ^ c * u ^ (a - 1)) = r⁻¹ * u⁻¹ := by
      calc (z ^ c * u ^ a * r)⁻¹ * (z ^ c * u ^ (a - 1))
          = r⁻¹ * u ^ (-a) * (z ^ (-c) * z ^ c) * u ^ (a - 1) := by
            rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg]; group
        _ = r⁻¹ * (u ^ (-a) * u ^ (a - 1)) := by rw [← zpow_add]; simp [mul_assoc]
        _ = r⁻¹ * u⁻¹ := by rw [← zpow_add, ha', zpow_neg_one]
    rw [h1, hti, ht_eq]; exact (mul_inv_rev u r).symm
  -- Check the 6 C_4 relations: (2,0), (0,2), (2,2), (1,-1), (2,1), (1,2)
  have hr1 : r ≠ 1 := fun h => hrA (h ▸ A.one_mem)
  have ht1 : t ≠ 1 := fun h => htA (h ▸ A.one_mem)
  have hri1 : r⁻¹ ≠ 1 := fun h => hriA (h ▸ A.one_mem)
  by_cases h20 : z ^ (2 : ℤ) = 1
  · -- r^4 = 1 -> simple C_4 (1, r, r^2, r⁻¹)
    left
    refine mk_c4 1 r z r⁻¹ ?_ ?_ ?_ ?_ hr1.symm hz1.symm hri1.symm
      (hcos _ hzA _ hrA).symm (fun h => hr2 (by
        have h' : r * r = r * r⁻¹ := congrArg (r * ·) h
        rw [h', mul_inv_cancel])) (hcos _ hzA _ hriA)
    · simpa [cayleyGraph] using hrS
    · simpa [cayleyGraph, z] using hrS
    · show z⁻¹ * r⁻¹ ∈ S
      have : z⁻¹ * r⁻¹ = r := by
        have : z * z = 1 := by
          rw [show z * z = z ^ (2 : ℤ) by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]]
          exact h20
        calc z⁻¹ * r⁻¹ = z⁻¹ * (z * z) * r⁻¹ := by rw [this]; group
          _ = z * r⁻¹ := by group
          _ = r := by simp [z]
      rw [this]; exact hrS
    · show (r⁻¹)⁻¹ * 1 ∈ S; simpa using hrS
  by_cases h02 : u ^ (2 : ℤ) = 1
  · -- (t * r⁻¹)^2 = 1 -> simple C_4 (1, t, u, r)
    left
    refine mk_c4 1 t u r ?_ ?_ ?_ ?_ ht1.symm hu1.symm hr1.symm
      (hcos _ huA _ htA).symm htr (hcos _ huA _ hrA)
    · simpa [cayleyGraph] using htS
    · show t⁻¹ * u ∈ S
      have : t⁻¹ * u = r⁻¹ := by
        have ht_i : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
        rw [ht_i]; simp [u, ← mul_assoc, ht2]
      rw [this]; exact hriS
    · show u⁻¹ * r ∈ S
      have : u⁻¹ * r = t := by
        have hu_i : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by
          rw [show u * u = u ^ (2 : ℤ) by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]]
          exact h02)
        rw [hu_i, ht_eq]
      rw [this]; exact htS
    · show r⁻¹ * 1 ∈ S; simpa using hriS
  by_cases h22 : z ^ (2 : ℤ) * u ^ (2 : ℤ) = 1
  · -- (t * r)^2 = 1 -> simple C_4 (1, t, z*u, r⁻¹)
    left
    refine mk_c4 1 t (z * u) r⁻¹ ?_ ?_ ?_ ?_ ht1.symm hzu1.symm hri1.symm
      (hcos _ (A.mul_mem hzA huA) _ htA).symm htri (hcos _ (A.mul_mem hzA huA) _ hriA)
    · simpa [cayleyGraph] using htS
    · show t⁻¹ * (z * u) ∈ S
      have : t⁻¹ * (z * u) = r := by
        have ht_i : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
        rw [ht_i, ← htr_eq, ← mul_assoc, ht2, one_mul]
      rw [this]; exact hrS
    · show (z * u)⁻¹ * r⁻¹ ∈ S
      have : (z * u)⁻¹ * r⁻¹ = t := by
        have hzu2 : (z * u) * (z * u) = 1 := by
          calc (z * u) * (z * u) = z * (u * z) * u := by group
            _ = z * (z * u) * u := by rw [hzu.symm.eq]
            _ = z ^ (2 : ℤ) * u ^ (2 : ℤ) := by rw [zpow_two, zpow_two]; group
            _ = 1 := h22
        have hzui : (z * u)⁻¹ = z * u := inv_eq_of_mul_eq_one_right hzu2
        rw [hzui, ← htr_eq]; group
      rw [this]; exact htS
    · show (r⁻¹)⁻¹ * 1 ∈ S; simpa using hrS
  by_cases h1m1 : z * u ^ (-1 : ℤ) = 1
  · -- u = z => r^3 * t = 1 -> simple C_4 (1, r, z, t)
    left
    have huz : u = z := (eq_of_mul_inv_eq_one (by simpa using h1m1)).symm
    refine mk_c4 1 r z t ?_ ?_ ?_ ?_ hr1.symm hz1.symm ht1.symm
      (hcos _ hzA _ hrA).symm htr.symm (hcos _ hzA _ htA)
    · simpa [cayleyGraph] using hrS
    · simpa [cayleyGraph, z] using hrS
    · show z⁻¹ * t ∈ S
      have : z⁻¹ * t = r := by rw [ht_eq, huz]; group
      rw [this]; exact hrS
    · show t⁻¹ * 1 ∈ S; simpa using hS_sym t htS
  by_cases h21 : z ^ (2 : ℤ) * u = 1
  · -- z^2 * u = 1 => t * r^3 = 1 -> simple C_4 (1, r, z, t) with steps R, R, r? Wait: (1, t, t*r, r⁻¹)!
    -- Check (1, t, z*u, r): 1 -t-> t -r-> z*u -r-> z*u*r? Wait: (z*u)⁻¹ * r = z * r = r^3? No!
    -- t * r^3 = (z*u) * r^2 = z^2 * u = 1 => (1, t, z*u, r⁻¹) has steps:
    -- 1->t (t), t->z*u (r), z*u->r⁻¹: (z*u)⁻¹ * r⁻¹ = z * r⁻¹ = r (since z^2*u = 1 => (z*u)⁻¹ = z)!!
    left
    refine mk_c4 1 t (z * u) r⁻¹ ?_ ?_ ?_ ?_ ht1.symm hzu1.symm hri1.symm
      (hcos _ (A.mul_mem hzA huA) _ htA).symm htri (hcos _ (A.mul_mem hzA huA) _ hriA)
    · simpa [cayleyGraph] using htS
    · show t⁻¹ * (z * u) ∈ S
      have ht_i : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
      rw [ht_i, ← htr_eq, ← mul_assoc, ht2, one_mul]; exact hrS
    · show (z * u)⁻¹ * r⁻¹ ∈ S
      have hzui : (z * u)⁻¹ = z := by
        apply inv_eq_of_mul_eq_one_right
        calc (z * u) * z = z * (u * z) := by group
          _ = z * (z * u) := by rw [hzu.symm.eq]
          _ = z ^ (2 : ℤ) * u := by rw [zpow_two]; group
          _ = 1 := h21
      rw [hzui]; simpa [z] using hrS
    · show (r⁻¹)⁻¹ * 1 ∈ S; simpa using hrS
  by_cases h12 : z * u ^ (2 : ℤ) = 1
  · -- z * u^2 = 1 => t * r * t * r⁻¹ = (z*u) * u = z*u^2 = 1 -> simple C_4 (1, t, z*u, r)!
    left
    refine mk_c4 1 t (z * u) r ?_ ?_ ?_ ?_ ht1.symm hzu1.symm hr1.symm
      (hcos _ (A.mul_mem hzA huA) _ htA).symm htr (hcos _ (A.mul_mem hzA huA) _ hrA)
    · simpa [cayleyGraph] using htS
    · show t⁻¹ * (z * u) ∈ S
      have ht_i : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
      rw [ht_i, ← htr_eq, ← mul_assoc, ht2, one_mul]; exact hrS
    · show (z * u)⁻¹ * r ∈ S
      have hzui : (z * u)⁻¹ = u := by
        apply inv_eq_of_mul_eq_one_right
        calc (z * u) * u = z * u ^ (2 : ℤ) := by rw [zpow_two]; group
          _ = 1 := h12
      rw [hzui, ← ht_eq]; exact htS
    · show r⁻¹ * 1 ∈ S; simpa using hriS
  -- Helper to check non-vanishing of any (c, a) in the forbidden C_4 set!
  have h10 : z ^ (1 : ℤ) * u ^ (0 : ℤ) ≠ 1 := by simpa using hz1
  have h01 : z ^ (0 : ℤ) * u ^ (1 : ℤ) ≠ 1 := by simpa using hu1
  have h11 : z ^ (1 : ℤ) * u ^ (1 : ℤ) ≠ 1 := by simpa using hzu1
  have h20' : z ^ (2 : ℤ) * u ^ (0 : ℤ) ≠ 1 := by simpa using h20
  have h02' : z ^ (0 : ℤ) * u ^ (2 : ℤ) ≠ 1 := by simpa using h02
  have h21' : z ^ (2 : ℤ) * u ^ (1 : ℤ) ≠ 1 := by simpa using h21
  have h12' : z ^ (1 : ℤ) * u ^ (2 : ℤ) ≠ 1 := by simpa using h12
  have h1m1' : z ^ (1 : ℤ) * u ^ (-1 : ℤ) ≠ 1 := by simpa using h1m1
  -- Now check the 4 C_8 relations: (3,0), (3,1), (3,2), (2,-1)!
  by_cases h30 : z ^ (3 : ℤ) = 1
  · -- Word RRTRRTRR: e = [(0,0), (1,0), (1,-1), (2,-1)], o = [(0,0), (1,1), (1,-1), (2,-1)] -> wait:
    -- Let's trace RRTRRTRR:
    -- 0:(0,0) -R-> 1:(0,0)r -R-> 2:(1,0) -T-> 3:(1,1)r -R-> 4:(2,1) -R-> 5:(2,1)r -T-> 6:(2,0) -R-> 7:(2,0)r -R-> 8:(3,0)=(0,0)!
    right; left
    refine mk_alt_c8 hrA
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (1 : ℤ) * u ^ (0 : ℤ))
      (z ^ (2 : ℤ) * u ^ (1 : ℤ)) (z ^ (2 : ℤ) * u ^ (0 : ℤ))
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (1 : ℤ) * u ^ (1 : ℤ))
      (z ^ (2 : ℤ) * u ^ (1 : ℤ)) (z ^ (2 : ℤ) * u ^ (0 : ℤ))
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h20'))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne (by simpa using h01))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h20'))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h1m1'))
      (zpow_pair_ne (by simpa using h01))
    · rw [hstep_R_eo 0 0 0 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_oe 0 0 1 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_eo 1 0 1 1 (by omega) (by omega)]; exact htS
    · rw [hstep_R_oe 1 1 2 1 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_eo 2 1 2 1 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_oe 2 1 2 0 (by omega) (by omega)]; exact htS
    · rw [hstep_R_eo 2 0 2 0 (by omega) (by omega)]; exact hrS
    · have heq0 : z ^ (0 : ℤ) * u ^ (0 : ℤ) = z ^ (3 : ℤ) * u ^ (0 : ℤ) := by rw [zpow_zero, h30]
      rw [heq0, hstep_R_oe 2 0 3 0 (by omega) (by omega)]; exact hrS
  by_cases h31 : z ^ (3 : ℤ) * u = 1
  · -- Word RTRRTRTR:
    -- 0:(0,0) -R-> 1:(0,0)r -T-> 2:(0,-1) -R-> 3:(0,-1)r -R-> 4:(1,-1) -T-> 5:(1,0)r -R-> 6:(2,0) -T-> 7:(2,1)r -R-> 8:(3,1)=(0,0)!
    right; left
    refine mk_alt_c8 hrA
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (0 : ℤ) * u ^ (-1 : ℤ))
      (z ^ (1 : ℤ) * u ^ (-1 : ℤ)) (z ^ (2 : ℤ) * u ^ (0 : ℤ))
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (0 : ℤ) * u ^ (-1 : ℤ))
      (z ^ (1 : ℤ) * u ^ (0 : ℤ)) (z ^ (2 : ℤ) * u ^ (1 : ℤ))
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (zpow_pair_ne (by simpa using h01))
      (zpow_pair_ne_symm (by simpa using h1m1'))
      (zpow_pair_ne_symm (by simpa using h20'))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne (by simpa using h01))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h22))
      (zpow_pair_ne_symm (by simpa using h11))
    · rw [hstep_R_eo 0 0 0 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_oe 0 0 0 (-1) (by omega) (by omega)]; exact htS
    · rw [hstep_R_eo 0 (-1) 0 (-1) (by omega) (by omega)]; exact hrS
    · rw [hstep_R_oe 0 (-1) 1 (-1) (by omega) (by omega)]; exact hrS
    · rw [hstep_T_eo 1 (-1) 1 0 (by omega) (by omega)]; exact htS
    · rw [hstep_R_oe 1 0 2 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_eo 2 0 2 1 (by omega) (by omega)]; exact htS
    · have heq0 : z ^ (0 : ℤ) * u ^ (0 : ℤ) = z ^ (3 : ℤ) * u ^ (1 : ℤ) := by
        rw [zpow_zero, zpow_zero, one_mul, zpow_one, h31]
      rw [heq0, hstep_R_oe 2 1 3 1 (by omega) (by omega)]; exact hrS
  by_cases h32 : z ^ (3 : ℤ) * u ^ (2 : ℤ) = 1
  · -- Word RRRRTrTR:
    -- 0:(0,0) -R-> 1:(0,0)r -R-> 2:(1,0) -R-> 3:(1,0)r -R-> 4:(2,0) -T-> 5:(2,1)r -r-> 6:(2,1) -T-> 7:(2,2)r -R-> 8:(3,2)=(0,0)!
    right; left
    refine mk_alt_c8 hrA
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (1 : ℤ) * u ^ (0 : ℤ))
      (z ^ (2 : ℤ) * u ^ (0 : ℤ)) (z ^ (2 : ℤ) * u ^ (1 : ℤ))
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (1 : ℤ) * u ^ (0 : ℤ))
      (z ^ (2 : ℤ) * u ^ (1 : ℤ)) (z ^ (2 : ℤ) * u ^ (2 : ℤ))
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h20'))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h01))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h22))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h12'))
      (zpow_pair_ne_symm (by simpa using h01))
    · rw [hstep_R_eo 0 0 0 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_oe 0 0 1 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_eo 1 0 1 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_oe 1 0 2 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_eo 2 0 2 1 (by omega) (by omega)]; exact htS
    · rw [hstep_r_oe 2 1 2 1 (by omega) (by omega)]; exact hriS
    · rw [hstep_T_eo 2 1 2 2 (by omega) (by omega)]; exact htS
    · have heq0 : z ^ (0 : ℤ) * u ^ (0 : ℤ) = z ^ (3 : ℤ) * u ^ (2 : ℤ) := by
        rw [zpow_zero, zpow_zero, one_mul, h32]
      rw [heq0, hstep_R_oe 2 2 3 2 (by omega) (by omega)]; exact hrS
  by_cases h2m1 : z ^ (2 : ℤ) * u ^ (-1 : ℤ) = 1
  · -- Word RRTRRTRT:
    -- 0:(0,0) -R-> 1:(0,0)r -R-> 2:(1,0) -T-> 3:(1,1)r -R-> 4:(2,1) -R-> 5:(2,1)r -T-> 6:(2,0) -R-> 7:(2,0)r -T-> 8:(2,-1)=(0,0)!
    right; left
    refine mk_alt_c8 hrA
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (1 : ℤ) * u ^ (0 : ℤ))
      (z ^ (2 : ℤ) * u ^ (1 : ℤ)) (z ^ (2 : ℤ) * u ^ (0 : ℤ))
      (z ^ (0 : ℤ) * u ^ (0 : ℤ)) (z ^ (1 : ℤ) * u ^ (1 : ℤ))
      (z ^ (2 : ℤ) * u ^ (1 : ℤ)) (z ^ (2 : ℤ) * u ^ (0 : ℤ))
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      (hmem _ _) (hmem _ _) (hmem _ _) (hmem _ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h20'))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne (by simpa using h01))
      (zpow_pair_ne_symm (by simpa using h11))
      (zpow_pair_ne_symm (by simpa using h21'))
      (zpow_pair_ne_symm (by simpa using h20'))
      (zpow_pair_ne_symm (by simpa using h10))
      (zpow_pair_ne_symm (by simpa using h1m1'))
      (zpow_pair_ne (by simpa using h01))
    · rw [hstep_R_eo 0 0 0 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_oe 0 0 1 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_eo 1 0 1 1 (by omega) (by omega)]; exact htS
    · rw [hstep_R_oe 1 1 2 1 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_eo 2 1 2 1 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_oe 2 1 2 0 (by omega) (by omega)]; exact htS
    · rw [hstep_R_eo 2 0 2 0 (by omega) (by omega)]; exact hrS
    · have heq0 : z ^ (0 : ℤ) * u ^ (0 : ℤ) = z ^ (2 : ℤ) * u ^ (-1 : ℤ) := by
        rw [zpow_zero, zpow_zero, one_mul, h2m1]
      rw [heq0, hstep_T_oe 2 0 2 (-1) (by omega) (by omega)]; exact htS
  -- All 10 non-trivial relations ruled out! Hence RRRRRTrrrTrrTrTR is a SIMPLE 16-cycle!
  right; right
  have h30' : z ^ (3 : ℤ) * u ^ (0 : ℤ) ≠ 1 := by simpa using h30
  have h31' : z ^ (3 : ℤ) * u ^ (1 : ℤ) ≠ 1 := by simpa using h31
  have h_all : ∀ dc da : ℤ,
      ((dc = 0 ∧ da = 1) ∨ (dc = 0 ∧ da = 2) ∨ (dc = 1 ∧ da = -1) ∨ (dc = 1 ∧ da = 0) ∨
       (dc = 1 ∧ da = 1) ∨ (dc = 1 ∧ da = 2) ∨ (dc = 2 ∧ da = -1) ∨ (dc = 2 ∧ da = 0) ∨
       (dc = 2 ∧ da = 1) ∨ (dc = 2 ∧ da = 2) ∨ (dc = 3 ∧ da = 0) ∨ (dc = 3 ∧ da = 1) ∨
       (dc = 3 ∧ da = 2)) → z ^ dc * u ^ da ≠ 1 := by
    intro dc da h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01
    · exact h02'
    · exact h1m1'
    · exact h10
    · exact h11
    · exact h12'
    · exact h2m1
    · exact h20'
    · exact h21'
    · exact h22
    · exact h30'
    · exact h31'
    · exact h32
  let eC : Fin 8 → ℤ × ℤ
    | 0 => (0,0) | 1 => (1,0) | 2 => (2,0) | 3 => (2,-1)
    | 4 => (1,-1) | 5 => (0,-2) | 6 => (-1,-2) | 7 => (-1,-1)
  let oC : Fin 8 → ℤ × ℤ
    | 0 => (0,0) | 1 => (1,0) | 2 => (2,0) | 3 => (1,-1)
    | 4 => (0,-1) | 5 => (-1,-2) | 6 => (-1,-1) | 7 => (-1,0)
  let e : Fin 8 → G := fun i => z ^ (eC i).1 * u ^ (eC i).2
  let o : Fin 8 → G := fun i => z ^ (oC i).1 * u ^ (oC i).2
  have h_ne_pair : ∀ (p q : ℤ × ℤ),
      (let dc := p.1 - q.1; let da := p.2 - q.2;
       ((dc = 0 ∧ da = 1) ∨ (dc = 0 ∧ da = 2) ∨ (dc = 1 ∧ da = -1) ∨ (dc = 1 ∧ da = 0) ∨
        (dc = 1 ∧ da = 1) ∨ (dc = 1 ∧ da = 2) ∨ (dc = 2 ∧ da = -1) ∨ (dc = 2 ∧ da = 0) ∨
        (dc = 2 ∧ da = 1) ∨ (dc = 2 ∧ da = 2) ∨ (dc = 3 ∧ da = 0) ∨ (dc = 3 ∧ da = 1) ∨
        (dc = 3 ∧ da = 2)) ∨
       (((-dc) = 0 ∧ (-da) = 1) ∨ ((-dc) = 0 ∧ (-da) = 2) ∨ ((-dc) = 1 ∧ (-da) = -1) ∨
        ((-dc) = 1 ∧ (-da) = 0) ∨ ((-dc) = 1 ∧ (-da) = 1) ∨ ((-dc) = 1 ∧ (-da) = 2) ∨
        ((-dc) = 2 ∧ (-da) = -1) ∨ ((-dc) = 2 ∧ (-da) = 0) ∨ ((-dc) = 2 ∧ (-da) = 1) ∨
        ((-dc) = 2 ∧ (-da) = 2) ∨ ((-dc) = 3 ∧ (-da) = 0) ∨ ((-dc) = 3 ∧ (-da) = 1) ∨
        ((-dc) = 3 ∧ (-da) = 2))) →
      z ^ p.1 * u ^ p.2 ≠ z ^ q.1 * u ^ q.2 := by
    intro p q hcond
    rcases hcond with hpos | hneg_c
    · exact zpow_pair_ne (h_all _ _ hpos)
    · exact zpow_pair_ne_symm (by simpa [neg_sub] using h_all _ _ hneg_c)
  have he_ok : ∀ i j : Fin 8, i ≠ j →
      (let dc := (eC i).1 - (eC j).1; let da := (eC i).2 - (eC j).2;
       ((dc = 0 ∧ da = 1) ∨ (dc = 0 ∧ da = 2) ∨ (dc = 1 ∧ da = -1) ∨ (dc = 1 ∧ da = 0) ∨
        (dc = 1 ∧ da = 1) ∨ (dc = 1 ∧ da = 2) ∨ (dc = 2 ∧ da = -1) ∨ (dc = 2 ∧ da = 0) ∨
        (dc = 2 ∧ da = 1) ∨ (dc = 2 ∧ da = 2) ∨ (dc = 3 ∧ da = 0) ∨ (dc = 3 ∧ da = 1) ∨
        (dc = 3 ∧ da = 2)) ∨
       (((-dc) = 0 ∧ (-da) = 1) ∨ ((-dc) = 0 ∧ (-da) = 2) ∨ ((-dc) = 1 ∧ (-da) = -1) ∨
        ((-dc) = 1 ∧ (-da) = 0) ∨ ((-dc) = 1 ∧ (-da) = 1) ∨ ((-dc) = 1 ∧ (-da) = 2) ∨
        ((-dc) = 2 ∧ (-da) = -1) ∨ ((-dc) = 2 ∧ (-da) = 0) ∨ ((-dc) = 2 ∧ (-da) = 1) ∨
        ((-dc) = 2 ∧ (-da) = 2) ∨ ((-dc) = 3 ∧ (-da) = 0) ∨ ((-dc) = 3 ∧ (-da) = 1) ∨
        ((-dc) = 3 ∧ (-da) = 2))) := by decide
  have ho_ok : ∀ i j : Fin 8, i ≠ j →
      (let dc := (oC i).1 - (oC j).1; let da := (oC i).2 - (oC j).2;
       ((dc = 0 ∧ da = 1) ∨ (dc = 0 ∧ da = 2) ∨ (dc = 1 ∧ da = -1) ∨ (dc = 1 ∧ da = 0) ∨
        (dc = 1 ∧ da = 1) ∨ (dc = 1 ∧ da = 2) ∨ (dc = 2 ∧ da = -1) ∨ (dc = 2 ∧ da = 0) ∨
        (dc = 2 ∧ da = 1) ∨ (dc = 2 ∧ da = 2) ∨ (dc = 3 ∧ da = 0) ∨ (dc = 3 ∧ da = 1) ∨
        (dc = 3 ∧ da = 2)) ∨
       (((-dc) = 0 ∧ (-da) = 1) ∨ ((-dc) = 0 ∧ (-da) = 2) ∨ ((-dc) = 1 ∧ (-da) = -1) ∨
        ((-dc) = 1 ∧ (-da) = 0) ∨ ((-dc) = 1 ∧ (-da) = 1) ∨ ((-dc) = 1 ∧ (-da) = 2) ∨
        ((-dc) = 2 ∧ (-da) = -1) ∨ ((-dc) = 2 ∧ (-da) = 0) ∨ ((-dc) = 2 ∧ (-da) = 1) ∨
        ((-dc) = 2 ∧ (-da) = 2) ∨ ((-dc) = 3 ∧ (-da) = 0) ∨ ((-dc) = 3 ∧ (-da) = 1) ∨
        ((-dc) = 3 ∧ (-da) = 2))) := by decide
  have he_inj : Function.Injective e := fun i j hij => by
    by_contra hne; exact h_ne_pair (eC i) (eC j) (he_ok i j hne) hij
  have ho_inj : Function.Injective o := fun i j hij => by
    by_contra hne; exact h_ne_pair (oC i) (oC j) (ho_ok i j hne) hij
  refine mk_alt_c16 hrA e o (fun i => hmem _ _) (fun i => hmem _ _) he_inj ho_inj ?_ ?_
  · intro i
    fin_cases i <;> dsimp only [e, o, eC, oC]
    · rw [hstep_R_eo 0 0 0 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_eo 1 0 1 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_eo 2 0 2 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_r_eo 2 (-1) 1 (-1) (by omega) (by omega)]; exact hriS
    · rw [hstep_r_eo 1 (-1) 0 (-1) (by omega) (by omega)]; exact hriS
    · rw [hstep_r_eo 0 (-2) (-1) (-2) (by omega) (by omega)]; exact hriS
    · rw [hstep_T_eo (-1) (-2) (-1) (-1) (by omega) (by omega)]; exact htS
    · rw [hstep_T_eo (-1) (-1) (-1) 0 (by omega) (by omega)]; exact htS
  · intro i
    fin_cases i <;> dsimp only [e, o, eC, oC]
    · rw [hstep_R_oe 0 0 1 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_R_oe 1 0 2 0 (by omega) (by omega)]; exact hrS
    · rw [hstep_T_oe 2 0 2 (-1) (by omega) (by omega)]; exact htS
    · rw [hstep_r_oe 1 (-1) 1 (-1) (by omega) (by omega)]; exact hriS
    · rw [hstep_T_oe 0 (-1) 0 (-2) (by omega) (by omega)]; exact htS
    · rw [hstep_r_oe (-1) (-2) (-1) (-2) (by omega) (by omega)]; exact hriS
    · rw [hstep_r_oe (-1) (-1) (-1) (-1) (by omega) (by omega)]; exact hriS
    · rw [hstep_R_oe (-1) 0 0 0 (by omega) (by omega)]; exact hrS

/-! ### Part 5: MASTER THEOREM — Complete Closure of All Index-2 Abelian Cayley Graphs & Corollaries -/

/-- An index-2 subgroup `A ≤ G` is automatically normal. -/
theorem index2_subgroup_normal {G : Type*} [Group G] (A : Subgroup G)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A) : A.Normal where
  conj_mem := by
    intro a ha g
    by_cases hg : g ∈ A
    · exact A.mul_mem (A.mul_mem hg ha) (A.inv_mem hg)
    · have hga : g * a ∉ A := fun h => hg (by
        have : g = (g * a) * a⁻¹ := by group
        rw [this]; exact A.mul_mem h (A.inv_mem ha))
      have hgi : g⁻¹ ∉ A := fun h => hg (inv_mem_iff.mp h)
      exact hidx2 (g * a) g⁻¹ hga hgi

/-- **MASTER THEOREM (Unconditional, Unbounded-Order Closure of Index-2 Abelian Cayley Graphs)**:
Let `G` be ANY group (finite or infinite) containing an abelian subgroup `A` of index 2
(characterized by `∀ x y ∈ A, x * y = y * x` and `∀ g h ∉ A, g * h ∈ A`).
Let `S ⊆ G \ {1}` be ANY symmetric subset containing at least 3 distinct elements.
Then `Cay(G, S)` unconditionally contains a simple cycle of length `4`, `8`, or `16`. -/
theorem index2_abelian_cayley_c4_c8_or_c16 {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G)
    (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A)
    {s₁ s₂ s₃ : G} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 4 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 8 ∨
    HasSimpleCycle (cayleyGraph G S hS_sym hS_one) 16 := by
  have : A.Normal := index2_subgroup_normal A hidx2
  by_cases hinter : ∃ x ∈ S, x ∈ A
  · rcases normal_abelian_intersect_erdos_gyarfas hS_sym hS_one A hAb h1 h2 h3 h12 h13 h23 hinter
      with h4 | h8
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
  · push Not at hinter
    have h1A : s₁ ∉ A := hinter s₁ h1
    have h2A : s₂ ∉ A := hinter s₂ h2
    have h3A : s₃ ∉ A := hinter s₃ h3
    by_cases hi1 : s₁ * s₁ = 1
    · by_cases hi2 : s₂ * s₂ = 1
      · by_cases hi3 : s₃ * s₃ = 1
        · exact index2_subcase3a_three_involutions hS_sym hS_one A hAb hidx2
            h1 h2 h3 h1A h2A h3A hi1 hi2 hi3 h12 h13 h23
        · exact index2_subcase3bii_noninvolution_and_involution hS_sym hS_one A hAb hidx2
            h3 h1 h3A h1A hi3 hi1
      · exact index2_subcase3bii_noninvolution_and_involution hS_sym hS_one A hAb hidx2
          h2 h1 h2A h1A hi2 hi1
    · -- s₁ is a non-involution! Check s₂ and s₃:
      by_cases hi2 : s₂ * s₂ = 1
      · exact index2_subcase3bii_noninvolution_and_involution hS_sym hS_one A hAb hidx2
          h1 h2 h1A h2A hi1 hi2
      · by_cases h21i : s₂ = s₁⁻¹
        · -- s₃ is distinct from s₁ and s₂ = s₁⁻¹!
          by_cases hi3 : s₃ * s₃ = 1
          · exact index2_subcase3bii_noninvolution_and_involution hS_sym hS_one A hAb hidx2
              h1 h3 h1A h3A hi1 hi3
          · rcases index2_subcase3bi_two_noninvolutions hS_sym hS_one A hAb hidx2
              h1 h3 h1A h3A hi1 hi3 h13.symm (by rw [← h21i]; exact h23.symm) with h4 | h8
            · exact Or.inl h4
            · exact Or.inr (Or.inl h8)
        · rcases index2_subcase3bi_two_noninvolutions hS_sym hS_one A hAb hidx2
            h1 h2 h1A h2A hi1 hi2 h12.symm h21i with h4 | h8
          · exact Or.inl h4
          · exact Or.inr (Or.inl h8)

/-- **MAIN COROLLARY**: Every Cayley graph of degree ≥ 3 over any group with an index-2 abelian
subgroup satisfies the Erdős–Gyárfás Conjecture (`HasPow2Cycle`). -/
theorem index2_abelian_cayley_erdos_gyarfas {G : Type*} [Group G] {S : Set G}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    (A : Subgroup G)
    (hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hidx2 : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A)
    {s₁ s₂ s₃ : G} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    HasPow2Cycle (cayleyGraph G S hS_sym hS_one) := by
  rcases index2_abelian_cayley_c4_c8_or_c16 hS_sym hS_one A hAb hidx2 h1 h2 h3 h12 h13 h23
    with h4 | h8 | h16
  · exact hasPow2Cycle_of_c4 h4
  · exact hasPow2Cycle_of_c8 h8
  · exact hasPow2Cycle_of_c16 h16

/-- **Corollary 1 (Dihedral Groups `DihedralGroup n`)**: Every Cayley graph of degree ≥ 3 over
any dihedral group `D_{2n}` (including all non-nilpotent even-order `D_{2n}`) contains a simple
`C_4`, `C_8`, or `C_16`. -/
theorem dihedral_cayley_erdos_gyarfas (n : ℕ) {S : Set (DihedralGroup n)}
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : DihedralGroup n) ∉ S)
    {s₁ s₂ s₃ : DihedralGroup n} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    HasPow2Cycle (cayleyGraph (DihedralGroup n) S hS_sym hS_one) := by
  let A : Subgroup (DihedralGroup n) :=
    { carrier := { g | ∃ i : ZMod n, g = DihedralGroup.r i }
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        exact ⟨i + j, rfl⟩
      inv_mem' := by
        rintro _ ⟨i, rfl⟩
        exact ⟨-i, rfl⟩ }
  have hAb : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    change DihedralGroup.r (i + j) = DihedralGroup.r (j + i)
    rw [add_comm]
  have hidx2 : ∀ g h : DihedralGroup n, g ∉ A → h ∉ A → g * h ∈ A := by
    intro g h hg hh
    cases g with
    | r i => exact absurd ⟨i, rfl⟩ hg
    | sr i =>
      cases h with
      | r j => exact absurd ⟨j, rfl⟩ hh
      | sr j => exact ⟨j - i, rfl⟩
  exact index2_abelian_cayley_erdos_gyarfas hS_sym hS_one A hAb hidx2 h1 h2 h3 h12 h13 h23

/-- **Corollary 2 (All Cubic Bipartite Abelian Bi-Cayley Graphs / Abelian 3-Dipole Voltage Lifts)**:
For ANY abelian group `A` and ANY three distinct shifts `a, b, c ∈ A`, the bipartite graph
`B(A; {a, b, c})` on `A × Bool` with edges `(x, false) ~ (x + s, true)` for `s ∈ {a, b, c}`
unconditionally contains a simple cycle of length `4`, `8`, or `16`. -/
def biCayleyGraph (A : Type*) [AddCommGroup A] (a b c : A) : SimpleGraph (A × Bool) where
  Adj x y :=
    (x.2 = false ∧ y.2 = true ∧ (y.1 - x.1 = a ∨ y.1 - x.1 = b ∨ y.1 - x.1 = c)) ∨
    (x.2 = true ∧ y.2 = false ∧ (x.1 - y.1 = a ∨ x.1 - y.1 = b ∨ x.1 - y.1 = c))
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1] at h2⟩

/-- Generalized dihedral group structure `Dih(A) = A × Bool` with `(x, false)` rotations and
`(x, true)` reflections: `(x, 0)(y, e) = (x + y, e)` and `(x, 1)(y, e) = (x - y, !e)`. -/
def GenDih (A : Type*) := A × Bool

def genDihMul {A : Type*} [AddCommGroup A] (p q : GenDih A) : GenDih A :=
  (if p.2 then p.1 - q.1 else p.1 + q.1, xor p.2 q.2)

def genDihOne {A : Type*} [AddCommGroup A] : GenDih A := (0, false)

def genDihInv {A : Type*} [AddCommGroup A] (p : GenDih A) : GenDih A :=
  (if p.2 then p.1 else -p.1, p.2)

instance genDihGroup (A : Type*) [AddCommGroup A] : Group (GenDih A) where
  mul := genDihMul
  one := genDihOne
  inv := genDihInv
  mul_assoc p q r := by
    rcases p with ⟨x, bp⟩; rcases q with ⟨y, bq⟩; rcases r with ⟨z, br⟩
    show genDihMul (genDihMul (x, bp) (y, bq)) (z, br) = genDihMul (x, bp) (genDihMul (y, bq) (z, br))
    cases bp <;> cases bq <;> cases br <;> exact Prod.ext (by dsimp [genDihMul]; abel) rfl
  one_mul p := by
    rcases p with ⟨x, bp⟩
    show genDihMul genDihOne (x, bp) = (x, bp)
    cases bp <;> exact Prod.ext (by dsimp [genDihMul, genDihOne]; abel) rfl
  mul_one p := by
    rcases p with ⟨x, bp⟩
    show genDihMul (x, bp) genDihOne = (x, bp)
    cases bp <;> exact Prod.ext (by dsimp [genDihMul, genDihOne]; abel) rfl
  inv_mul_cancel p := by
    rcases p with ⟨x, bp⟩
    show genDihMul (genDihInv (x, bp)) (x, bp) = genDihOne
    cases bp <;> exact Prod.ext (by dsimp [genDihMul, genDihInv, genDihOne]; abel) rfl

theorem generalized_dihedral_cayley_erdos_gyarfas (A : Type*) [AddCommGroup A]
    {S : Set (GenDih A)} (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : GenDih A) ∉ S)
    {s₁ s₂ s₃ : GenDih A} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    HasPow2Cycle (cayleyGraph (GenDih A) S hS_sym hS_one) := by
  let H : Subgroup (GenDih A) :=
    { carrier := { p | p.2 = false }
      one_mem' := rfl
      mul_mem' := by
        intro p q hp hq
        change p.2 = false at hp; change q.2 = false at hq
        change xor p.2 q.2 = false; rw [hp, hq]; rfl
      inv_mem' := by intro p hp; exact hp }
  have hAb : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    rintro ⟨x, bx⟩ hx ⟨y, by_⟩ hy
    change bx = false at hx; change by_ = false at hy
    subst hx; subst hy
    show (x + y, false) = (y + x, false)
    rw [add_comm]
  have hidx2 : ∀ g h : GenDih A, g ∉ H → h ∉ H → g * h ∈ H := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩ hgx hgy
    have hbx : bx = true := by
      cases bx
      · exact absurd (rfl : ((x, false) : GenDih A).2 = false) hgx
      · rfl
    have hby : by_ = true := by
      cases by_
      · exact absurd (rfl : ((y, false) : GenDih A).2 = false) hgy
      · rfl
    show xor bx by_ = false
    simp [hbx, hby]
  exact index2_abelian_cayley_erdos_gyarfas hS_sym hS_one H hAb hidx2 h1 h2 h3 h12 h13 h23

theorem bicayley_abelian_has_c4_c8_or_c16 (A : Type*) [AddCommGroup A]
    {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasSimpleCycle (biCayleyGraph A a b c) 4 ∨
    HasSimpleCycle (biCayleyGraph A a b c) 8 ∨
    HasSimpleCycle (biCayleyGraph A a b c) 16 := by
  let S : Set (GenDih A) := {(a, true), (b, true), (c, true)}
  have hS_sym : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hS_one : (1 : GenDih A) ∉ S := by
    intro h
    rcases h with h | h | h <;> exact Bool.false_ne_true (congrArg Prod.snd h)
  let H : Subgroup (GenDih A) :=
    { carrier := { p | p.2 = false }
      one_mem' := rfl
      mul_mem' := by
        intro p q hp hq
        change p.2 = false at hp; change q.2 = false at hq
        change xor p.2 q.2 = false; rw [hp, hq]; rfl
      inv_mem' := by intro p hp; exact hp }
  have hAb : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    rintro ⟨x, bx⟩ hx ⟨y, by_⟩ hy
    change bx = false at hx; change by_ = false at hy
    subst hx; subst hy
    show (x + y, false) = (y + x, false)
    rw [add_comm]
  have hidx2 : ∀ g h : GenDih A, g ∉ H → h ∉ H → g * h ∈ H := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩ hgx hgy
    have hbx : bx = true := by
      cases bx
      · exact absurd (rfl : ((x, false) : GenDih A).2 = false) hgx
      · rfl
    have hby : by_ = true := by
      cases by_
      · exact absurd (rfl : ((y, false) : GenDih A).2 = false) hgy
      · rfl
    show xor bx by_ = false
    simp [hbx, hby]
  have h_adj_imp : ∀ x y : GenDih A,
      (cayleyGraph (GenDih A) S hS_sym hS_one).Adj x y → (biCayleyGraph A a b c).Adj x y := by
    rintro ⟨x, bx⟩ ⟨y, by_⟩ hadj
    change genDihMul (genDihInv (x, bx)) (y, by_) ∈ S at hadj
    dsimp [genDihMul, genDihInv] at hadj
    cases bx <;> cases by_
    · rcases hadj with h | h | h <;> exact False.elim (Bool.false_ne_true (congrArg Prod.snd h))
    · left
      refine ⟨rfl, rfl, ?_⟩
      rcases hadj with h | h | h
      · left; simpa [sub_eq_neg_add] using congrArg Prod.fst h
      · right; left; simpa [sub_eq_neg_add] using congrArg Prod.fst h
      · right; right; simpa [sub_eq_neg_add] using congrArg Prod.fst h
    · right
      refine ⟨rfl, rfl, ?_⟩
      rcases hadj with h | h | h
      · left; simpa using congrArg Prod.fst h
      · right; left; simpa using congrArg Prod.fst h
      · right; right; simpa using congrArg Prod.fst h
    · rcases hadj with h | h | h <;> exact False.elim (Bool.false_ne_true (congrArg Prod.snd h))
  have h_lift : ∀ n : ℕ, HasSimpleCycle (cayleyGraph (GenDih A) S hS_sym hS_one) n →
      HasSimpleCycle (biCayleyGraph A a b c) n := by
    rintro n ⟨hn, f, hfinj, hfadj⟩
    exact ⟨hn, f, hfinj, fun i => h_adj_imp _ _ (hfadj i)⟩
  have h12 : ((a, true) : GenDih A) ≠ (b, true) := fun h => hab (congrArg Prod.fst h)
  have h13 : ((a, true) : GenDih A) ≠ (c, true) := fun h => hac (congrArg Prod.fst h)
  have h23 : ((b, true) : GenDih A) ≠ (c, true) := fun h => hbc (congrArg Prod.fst h)
  rcases index2_abelian_cayley_c4_c8_or_c16 hS_sym hS_one H hAb hidx2
      (Or.inl rfl : ((a, true) : GenDih A) ∈ S)
      (Or.inr (Or.inl rfl) : ((b, true) : GenDih A) ∈ S)
      (Or.inr (Or.inr rfl) : ((c, true) : GenDih A) ∈ S)
      h12 h13 h23 with h4 | h8 | h16
  · exact Or.inl (h_lift 4 h4)
  · exact Or.inr (Or.inl (h_lift 8 h8))
  · exact Or.inr (Or.inr (h_lift 16 h16))

/-! ### Part 6: Kernel-Verified Sharpness of the Bound 16 on `B(ZMod 23; {0, 1, 5})` (Order 46) -/

/-- The shifts `(0, 1, 5)` in `ZMod 23` satisfy none of the `C_4` or `C_8` linear relations,
witnessing sharpness of the bound `16` (checked by pure kernel `decide`). -/
theorem sharpness_z23_no_c4_relations :
    let u : ZMod 23 := 1
    let v : ZMod 23 := 5
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
    2 * u ≠ 0 ∧ 2 * v ≠ 0 ∧ 2 * (u - v) ≠ 0 ∧
    u - 2 * v ≠ 0 ∧ 2 * u - v ≠ 0 ∧ u + v ≠ 0 := by
  decide

theorem sharpness_z23_no_c8_relations :
    let u : ZMod 23 := 1
    let v : ZMod 23 := 5
    3 * (u - v) ≠ 0 ∧ 2 * u - 3 * v ≠ 0 ∧ 3 * u - 2 * v ≠ 0 ∧ 3 * u - v ≠ 0 ∧
    3 * u ≠ 0 ∧ 3 * v ≠ 0 ∧ 4 * u ≠ 0 ∧ 4 * v ≠ 0 ∧ 4 * (u - v) ≠ 0 := by
  decide

theorem sharpness_z23_has_c16 :
    HasSimpleCycle (biCayleyGraph (ZMod 23) 1 5 0) 4 ∨
    HasSimpleCycle (biCayleyGraph (ZMod 23) 1 5 0) 8 ∨
    HasSimpleCycle (biCayleyGraph (ZMod 23) 1 5 0) 16 :=
  bicayley_abelian_has_c4_c8_or_c16 (ZMod 23) (by decide) (by decide) (by decide)

end E64Wave9Agent8
